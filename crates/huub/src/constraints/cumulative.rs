//! Structures and algorithms for the `cumulative` constraint, which
//! ensures that the sum of resource usages of all tasks
//! running at any time does not exceed the resource capacity.

mod edge_finding;
mod time_table;

use std::cmp;

use itertools::Itertools;

use crate::{
	DeepClone, IntVal,
	actions::{
		InitActions, IntAnalyzeActions, IntInspectionActions, IntPropCond, PostingActions,
		ReasoningContext, ReasoningEngine,
	},
	constraints::{
		Constraint, IntModelActions, IntSolverActions, Propagator, SimplificationStatus,
		meta_implied::{Implied, ImpliedConstraint, ImpliedPropagator},
	},
	lower::{LoweringContext, LoweringError},
	model::{self},
	solver::{Polarity, engine::Engine, queue::PriorityLevel},
};

/// The largest capacity for which a strengthening knapsack is built.
const MAX_KNAPSACK_CAPACITY: IntVal = 10_000;

/// The largest number of dynamic-programming steps the strengthening rules may
/// spend on a single constraint.
const MAX_STRENGTHENING_WORK: IntVal = 10_000_000;

/// Representation of the `cumulative` constraint within a model.
///
/// This constraint enforces that the given a set of tasks, each with a start
/// time, duration, and resource usage, do not exceed the specified resource
/// capacity at any point in time. The constraint can optionally apply
/// edge finding propagation to strengthen the reasoning about
/// the tasks' scheduling.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct Cumulative {
	/// Inner propagator, used to simplify the constraint within the model.
	///
	/// Its phases are all enabled regardless of the flags below, which apply
	/// only to the lowered [`Solver`](crate::solver::Solver). Simplification is
	/// paid for once while the model is built, so it is worth reasoning as
	/// strongly as possible there; the flags trade strength against the cost of
	/// repeating that reasoning at every node of the search.
	pub(crate) propagator: CumulativePropagator<
		model::View<IntVal>,
		model::View<IntVal>,
		model::View<IntVal>,
		model::View<IntVal>,
	>,
	/// Whether to apply the edge-finding consistency check during
	/// propagation.
	///
	/// Defaults to `true`.
	pub(crate) energy_overload_checking: Option<bool>,
	/// Whether to apply the edge-finding bounds-filtering during
	/// propagation.
	///
	/// Defaults to `true`.
	pub(crate) edge_finding_propagation: Option<bool>,
	/// Whether to apply the edge-finding opportunistic
	/// extended-edge-finding during propagation.
	///
	/// Only takes effect when the bounds-filtering phase is enabled.
	///
	/// Defaults to `true`.
	pub(crate) opportunistic_edge_finding_propagation: Option<bool>,
	/// Whether the coefficient strengthening rules have already run.
	///
	/// They depend only on the fixed usages, the fixed capacity, and the task
	/// windows, so re-running them in every simplification round would repeat
	/// the same knapsacks for a diminishing gain.
	pub(crate) strengthened: bool,
}

/// The propagation rules for the `cumulative` constraint. This enum is
/// used to identify the type of propagation that is being applied. Values:
///
/// - `ForwardShift`: Propagates the earliest start times of tasks forward.
/// - `BackwardShift`: Propagates the latest start times of tasks backward.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum CumulativePropagationRule {
	/// The forward shifting propagation rule.
	ForwardShift,
	/// The backward shifting propagation rule.
	BackwardShift,
}

/// A propagator for the `cumulative` constraint using time-table propagation
/// and optionally edge finding algorithms.
///
/// **References**
///
/// - A. Schutt, T. Feydy, P.J. Stuckey, and M. Wallace. Explaining the
///   cumulative propagator. Constraints, 16(3):173-194, 2011.
/// - Gay, Steven, Renaud Hartert, and Pierre Schaus. "Simple and scalable
///   time-table filtering for the cumulative constraint." CP 2015.
/// - P. Vilím. Timetable edge finding filtering algorithm for discrete
///   cumulative resources. CPAIOR 2011.
/// - A. Schutt, T. Feydy, and P.J. Stuckey. Explaining time-table-edge-finding
///   propagation for the cumulative resource constraint. CPAIOR 2013.
/// - J. Schulz, "Hybrid Solving Techniques for Project Scheduling Problems", TU
///   Berlin, 2012
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct CumulativePropagator<I1, I2, I3, I4> {
	/// Start time variables of each task.
	start_times: Vec<I1>,
	/// Durations of each task.
	durations: Vec<I2>,
	/// Resource usages of each task.
	usages: Vec<I3>,
	/// Resource capacity.
	capacity: I4,
	/// Whether to run the edge-finding consistency check on top of the
	/// time-table propagation.
	energy_overload_check_enabled: bool,
	/// Whether to run the edge-finding bounds-filtering phase.
	edge_finding_propagation_enabled: bool,
	/// Whether to run the opportunistic extended-edge-finding phase.
	opportunistic_edge_finding_propagation_enabled: bool,
	/// Bounds of the time intervals where tasks are active.
	bounds: Vec<IntVal>,
	/// Heights of the time intervals, representing the total resource usage at
	/// that time.
	heights: Vec<IntVal>,
	/// Scratch buffer for the compulsory part events used to build the
	/// profile, kept to avoid an allocation on every propagation.
	events: Vec<(IntVal, IntVal)>,
}

impl Cumulative {
	/// Returns whether the edge-finding bounds-filtering is used when
	/// creating a [`Solver`](crate::solver::Solver) object.
	pub fn edge_finding_propagation_enabled(&self) -> bool {
		self.edge_finding_propagation.unwrap_or(true)
	}

	/// Returns whether the edge-finding consistency check is used when
	/// creating a [`Solver`](crate::solver::Solver) object.
	pub fn energy_overload_checking_enabled(&self) -> bool {
		self.energy_overload_checking.unwrap_or(true)
	}

	/// Read the fixed usages, or return `None` when any of them is still
	/// unfixed, in which case no strengthening is attempted.
	fn fixed_usages<E>(&self, ctx: &mut E::PropagationContext<'_>) -> Option<Vec<IntVal>>
	where
		E: ReasoningEngine,
		model::View<IntVal>: IntModelActions<E>,
	{
		let mut usages = Vec::with_capacity(self.propagator.usages.len());
		for usage in &self.propagator.usages {
			usages.push(usage.val(ctx)?);
		}
		Some(usages)
	}

	/// Read each task's `[est, lct)` window from the current start-time bounds
	/// and the durations, or return `None` when any duration is still unfixed.
	fn fixed_windows<E>(&self, ctx: &mut E::PropagationContext<'_>) -> Option<Vec<(IntVal, IntVal)>>
	where
		E: ReasoningEngine,
		model::View<IntVal>: IntModelActions<E>,
	{
		let mut windows = Vec::with_capacity(self.propagator.start_times.len());
		for (start, duration) in self
			.propagator
			.start_times
			.iter()
			.zip(&self.propagator.durations)
		{
			let (earliest_start, latest_start) = start.bounds(ctx);
			windows.push((earliest_start, latest_start + duration.val(ctx)?));
		}
		Some(windows)
	}

	/// The largest total that some subset of `weights` can reach without
	/// exceeding `capacity`, a bounded max-subset-sum solved by dynamic
	/// programming.
	fn max_reachable_load(weights: &[IntVal], capacity: IntVal) -> IntVal {
		if capacity <= 0 {
			return 0;
		}
		let cap = capacity as usize;
		let mut reachable = vec![false; cap + 1];
		reachable[0] = true;
		let mut best = 0;
		for &w in weights {
			if w <= 0 || w > capacity {
				continue;
			}
			let w = w as usize;
			// Iterate downward so that each item contributes at most once.
			for s in (0..=cap - w).rev() {
				if reachable[s] && !reachable[s + w] {
					reachable[s + w] = true;
					best = cmp::max(best, (s + w) as IntVal);
					if best == capacity {
						return best;
					}
				}
			}
		}
		best
	}

	/// Returns whether the edge-finding opportunistic
	/// extended-edge-finding is used when creating a
	/// [`Solver`](crate::solver::Solver) object.
	pub fn opportunistic_edge_finding_propagation_enabled(&self) -> bool {
		self.opportunistic_edge_finding_propagation.unwrap_or(true)
	}

	/// Raise the usage of every task that cannot run in parallel with any other
	/// resource-using task up to the capacity (Schulz Corollary 3.1). Such a
	/// task already occupies the whole resource, so saturating its usage
	/// removes no solution and strengthens the energy arguments.
	fn saturate_usages(usages: &mut [IntVal], capacity: IntVal) {
		// The smallest usage that any other resource-using task could run
		// alongside; a task using more than the capacity left by it cannot
		// share the resource with any other task.
		let Some(r_min) = usages
			.iter()
			.copied()
			.filter(|&r| 0 < r && r < capacity)
			.min()
		else {
			return;
		};
		for usage in usages.iter_mut() {
			if *usage < capacity && *usage > capacity - r_min {
				*usage = capacity;
			}
		}
	}

	/// Inflate each task's usage to fill the gap left by the tasks that can run
	/// concurrently with it.
	///
	/// Requires constant durations for all tasks.
	fn strengthen_usages(usages: &mut [IntVal], capacity: IntVal, windows: &[(IntVal, IntVal)]) {
		let n = usages.len();
		// Strengthen usages sequentially since each update changes the
		// knapsacks of later tasks.
		for j in 0..n {
			let r_j = usages[j];
			let (est_j, lct_j) = windows[j];
			if r_j == 0 || r_j >= capacity || est_j >= lct_j {
				continue;
			}
			// The most the tasks that can overlap task `j` use together is a
			// knapsack over their usages bounded by the capacity left for them,
			// so task `j` can claim whatever remains.
			let others: Vec<IntVal> = (0..n)
				.filter(|&i| i != j)
				.filter_map(|i| {
					let (est_i, lct_i) = windows[i];
					// The windows `[est_i, lct_i)` and `[est_j, lct_j)`
					// overlap.
					(est_i < lct_j && est_j < lct_i && usages[i] > 0).then_some(usages[i])
				})
				.collect();
			let others_max = Self::max_reachable_load(&others, capacity - r_j);
			if capacity - others_max > r_j {
				usages[j] = capacity - others_max;
			}
		}
	}

	/// Whether the knapsack-based strengthening rules are worth running for
	/// `n` tasks and the given capacity.
	///
	/// [`Self::strengthen_usages`] and [`Self::tighten_capacity`] each solve
	/// one knapsack per task, over a table of `capacity` entries, so together
	/// they take `O(capacity)` memory and `O(n^2 * capacity)` time. Neither is
	/// needed for correctness, so where that outgrows what they can save they
	/// are skipped rather than slowed down; the cheap
	/// [`Self::saturate_usages`] rule always runs.
	fn strengthening_affordable(n: usize, capacity: IntVal) -> bool {
		if capacity > MAX_KNAPSACK_CAPACITY {
			return false;
		}
		let n = n as IntVal;
		n.checked_mul(n)
			.and_then(|work| work.checked_mul(capacity))
			.is_some_and(|work| work <= MAX_STRENGTHENING_WORK)
	}

	/// Lower the capacity to the largest load that any set of
	/// concurrently-runnable tasks can actually reach.
	///
	/// Requires constant durations for all tasks.
	fn tighten_capacity(
		usages: &mut [IntVal],
		capacity: &mut IntVal,
		windows: &[(IntVal, IntVal)],
	) {
		// The new capacity must stay at least as large as every non-saturating
		// usage (each is reachable on its own), and at least one.
		let mut best = usages
			.iter()
			.copied()
			.filter(|&u| 0 < u && u < *capacity)
			.max()
			.unwrap_or(1);

		// The reachable load at each time point is a knapsack over the tasks
		// whose window covers it.
		let starts: Vec<IntVal> = windows
			.iter()
			.map(|&(est, _)| est)
			.sorted()
			.dedup()
			.collect();
		for t in starts {
			let active: Vec<IntVal> = usages
				.iter()
				.zip(windows)
				.filter_map(|(&r, &(est, lct))| {
					(est <= t && t < lct && 0 < r && r < *capacity).then_some(r)
				})
				.collect();
			let reachable = Self::max_reachable_load(&active, *capacity);
			// If the reachable load is already at least the current capacity,
			// no strengthening is possible.
			if reachable >= *capacity {
				return;
			}
			best = cmp::max(best, reachable);
		}

		// Tasks that used the old capacity are lowered to the new one.
		for usage in usages.iter_mut() {
			if *usage == *capacity {
				*usage = best;
			}
		}
		*capacity = best;
	}
}

impl<E> Constraint<E> for Cumulative
where
	E: ReasoningEngine,
	model::View<IntVal>: IntModelActions<E>,
{
	fn analyze(&self, ctx: &mut E::InitializationContext<'_>) {
		// The constraint is easier to satisfy with a larger resource capacity,
		// and with tasks that use less of the resource for a shorter time.
		self.propagator.capacity.polarity(ctx, Polarity::Positive);
		for usage in &self.propagator.usages {
			usage.polarity(ctx, Polarity::Negative);
		}
		for duration in &self.propagator.durations {
			duration.polarity(ctx, Polarity::Negative);
		}
	}

	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		// Perform coefficient strengthening on a single working copy of the
		// fixed coefficients, then rewrite the changed usages and capacity in
		// one pass so that the usages and capacity can never fall out of
		// sync.
		if !self.strengthened
			&& let Some(mut capacity) = self.propagator.capacity.val(ctx)
			&& let Some(mut usages) = self.fixed_usages(ctx)
		{
			self.strengthened = true;
			let before_usages = usages.clone();
			let before_capacity = capacity;
			Self::saturate_usages(&mut usages, capacity);
			if Self::strengthening_affordable(usages.len(), capacity)
				&& let Some(windows) = self.fixed_windows(ctx)
			{
				Self::tighten_capacity(&mut usages, &mut capacity, &windows);
				Self::strengthen_usages(&mut usages, capacity, &windows);
			}
			for (view, (&before, &after)) in self
				.propagator
				.usages
				.iter_mut()
				.zip(before_usages.iter().zip(&usages))
			{
				if before != after {
					*view = after.into();
				}
			}
			if capacity != before_capacity {
				self.propagator.capacity = capacity.into();
			}
		}

		self.propagator.propagate(ctx)?;

		if self.propagator.capacity.val(ctx).is_some()
			&& self
				.propagator
				.start_times
				.iter()
				.all(|v| v.val(ctx).is_some())
			&& self
				.propagator
				.durations
				.iter()
				.all(|v| v.val(ctx).is_some())
			&& self.propagator.usages.iter().all(|v| v.val(ctx).is_some())
		{
			Ok(SimplificationStatus::Subsumed)
		} else {
			Ok(SimplificationStatus::NoFixpoint)
		}
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let start_times = self
			.propagator
			.start_times
			.iter()
			.map(|v| slv.solver_view(*v))
			.collect_vec();
		let durations = self
			.propagator
			.durations
			.iter()
			.map(|v| slv.solver_view(*v))
			.collect_vec();
		let usages = self
			.propagator
			.usages
			.iter()
			.map(|v| slv.solver_view(*v))
			.collect_vec();
		let capacity = slv.solver_view(self.propagator.capacity);
		CumulativePropagator::post(
			slv,
			start_times,
			durations,
			usages,
			capacity,
			self.energy_overload_checking_enabled(),
			self.edge_finding_propagation_enabled(),
			self.opportunistic_edge_finding_propagation_enabled(),
		);
		Ok(())
	}
}

impl ImpliedConstraint for Cumulative {
	fn to_solver(
		&self,
		slv: &mut LoweringContext<'_>,
		implication: model::View<bool>,
	) -> Result<(), LoweringError> {
		let implication = slv.solver_view(implication);
		let constraint = &self;
		let propagator = CumulativePropagator::new(
			constraint
				.propagator
				.start_times
				.iter()
				.map(|&v| slv.solver_view(v))
				.collect_vec(),
			constraint
				.propagator
				.durations
				.iter()
				.map(|&v| slv.solver_view(v))
				.collect_vec(),
			constraint
				.propagator
				.usages
				.iter()
				.map(|&v| slv.solver_view(v))
				.collect_vec(),
			slv.solver_view(constraint.propagator.capacity),
			constraint.energy_overload_checking_enabled(),
			constraint.edge_finding_propagation_enabled(),
			constraint.opportunistic_edge_finding_propagation_enabled(),
		);
		Implied::post(slv, implication, propagator);
		Ok(())
	}
}

impl<E> Propagator<E> for Cumulative
where
	E: ReasoningEngine,
	model::View<IntVal>: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		self.propagator.initialize(ctx);
	}

	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		self.propagator.propagate(ctx)
	}
}

impl<I1, I2, I3, I4> CumulativePropagator<I1, I2, I3, I4> {
	/// Get the earliest completion time of the task `i`.
	#[inline]
	fn earliest_completion_time<C>(&self, ctx: &mut C, i: usize) -> i64
	where
		C: ReasoningContext + ?Sized,
		I1: IntInspectionActions<C>,
		I2: IntInspectionActions<C>,
	{
		self.start_times[i].min(ctx) + self.durations[i].min(ctx)
	}

	/// Get the earliest start time of the task `i`.
	#[inline]
	fn earliest_start_time<C>(&self, ctx: &mut C, i: usize) -> i64
	where
		C: ReasoningContext + ?Sized,
		I1: IntInspectionActions<C>,
	{
		self.start_times[i].min(ctx)
	}

	/// Whether any edge-finding phase is enabled on top of the
	/// time-table propagation.
	#[inline]
	fn edge_finding_enabled(&self) -> bool {
		self.energy_overload_check_enabled
			|| self.edge_finding_propagation_enabled
			|| self.opportunistic_edge_finding_propagation_enabled
	}

	/// Get the latest completion time of the task `i`.
	#[inline]
	fn latest_completion_time<C>(&self, ctx: &mut C, i: usize) -> i64
	where
		C: ReasoningContext + ?Sized,
		I1: IntInspectionActions<C>,
		I2: IntInspectionActions<C>,
	{
		self.start_times[i].max(ctx) + self.durations[i].max(ctx)
	}

	/// Get the latest start time of the task `i`.
	#[inline]
	fn latest_start_time<C>(&self, ctx: &mut C, i: usize) -> i64
	where
		C: ReasoningContext + ?Sized,
		I1: IntInspectionActions<C>,
	{
		self.start_times[i].max(ctx)
	}

	/// Creates a new `CumulativePropagator` running the edge-finding
	/// phases selected by the `*_enabled` phase flags on top of the time-table
	/// propagation.
	pub(crate) fn new(
		start_times: Vec<I1>,
		durations: Vec<I2>,
		usages: Vec<I3>,
		capacity: I4,
		energy_overload_check_enabled: bool,
		edge_finding_propagation_enabled: bool,
		opportunistic_edge_finding_propagation_enabled: bool,
	) -> Self {
		let events = Vec::with_capacity(2 * start_times.len());
		Self {
			start_times,
			durations,
			usages,
			capacity,
			energy_overload_check_enabled,
			edge_finding_propagation_enabled,
			opportunistic_edge_finding_propagation_enabled,
			bounds: Vec::new(),
			heights: Vec::new(),
			events,
		}
	}

	/// Creates a new `CumulativePropagator` with the given edge-finding
	/// flags and posts it in the solver.
	#[expect(
		clippy::too_many_arguments,
		reason = "the `cumulative` constraint takes four decision arguments plus the three edge-finding phase toggles"
	)]
	pub fn post<E>(
		solver: &mut E,
		start_times: Vec<I1>,
		durations: Vec<I2>,
		usages: Vec<I3>,
		capacity: I4,
		energy_overload_check_enabled: bool,
		edge_finding_propagation_enabled: bool,
		opportunistic_edge_finding_propagation_enabled: bool,
	) where
		E: PostingActions + ?Sized,
		I1: IntSolverActions<Engine>,
		I2: IntSolverActions<Engine>,
		I3: IntSolverActions<Engine>,
		I4: IntSolverActions<Engine>,
	{
		solver.add_propagator(Box::new(CumulativePropagator::new(
			start_times,
			durations,
			usages,
			capacity,
			energy_overload_check_enabled,
			edge_finding_propagation_enabled,
			opportunistic_edge_finding_propagation_enabled,
		)));
	}
}

impl<I1, I2, I3, I4> ImpliedPropagator for CumulativePropagator<I1, I2, I3, I4> {
	// The propagator can rely on its own changes, which only speculative check
	// mode allows.
	const SPECULATE: bool = true;
}

impl<E, I1, I2, I3, I4> Propagator<E> for CumulativePropagator<I1, I2, I3, I4>
where
	E: ReasoningEngine,
	I1: IntSolverActions<E>,
	I2: IntSolverActions<E>,
	I3: IntSolverActions<E>,
	I4: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Low);
		for v in &self.start_times {
			v.enqueue_when(ctx, IntPropCond::Bounds);
		}
		for d in &self.durations {
			d.enqueue_when(ctx, IntPropCond::LowerBound);
		}
		for u in &self.usages {
			u.enqueue_when(ctx, IntPropCond::LowerBound);
		}
		self.capacity.enqueue_when(ctx, IntPropCond::UpperBound);
	}

	#[tracing::instrument(
		name = "cumulative",
		target = "solver",
		level = "trace",
		skip(self, ctx)
	)]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		let profile_empty = self.build_profile_and_check_overload(ctx)?;

		if !profile_empty {
			let mut bounds_updated = false;
			for i in 0..self.start_times.len() {
				let (lb, ub) = self.start_times[i].bounds(ctx);
				if lb < ub {
					bounds_updated |= self.sweep_forward(ctx, i)?;
					bounds_updated |= self.sweep_backward(ctx, i)?;
				}
			}

			// Defer further propagation until the engine has applied the bound
			// changes, so that the profile (and the edge finding below)
			// operate on up-to-date bounds.
			if bounds_updated {
				return Ok(());
			}
		}

		// Time-table-edge-finding phases run once the time-table propagation
		// has reached its fixpoint. Unlike the time-table phase, edge-finding
		// can also propagate when there are no compulsory parts, so it runs
		// regardless of whether the profile is empty.
		//
		// Tightening a start time can only grow a compulsory part, so a profile
		// left over from before an edge-finding update understates the resource
		// usage; defer the usage propagation below until the engine has applied
		// the update and the profile has been rebuilt.
		if self.edge_finding_enabled() && self.propagate_edge_finding(ctx)? {
			return Ok(());
		}

		if !profile_empty {
			for i in 0..self.start_times.len() {
				let (req_lb, req_ub) = self.usages[i].bounds(ctx);
				if req_lb < req_ub
					&& self.latest_start_time(ctx, i) < self.earliest_completion_time(ctx, i)
				{
					self.limit_usage(ctx, i)?;
				}
			}
		}

		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use itertools::Itertools;
	use tracing_test::traced_test;

	use crate::{
		IntVal,
		actions::IntInspectionActions,
		constraints::cumulative::Cumulative,
		model::{ConstraintId, Model},
		solver::Solver,
		tests::assert_implied_constraint,
	};

	/// Every edge-finding configuration `(check, filtering,
	/// opportunistic)`; the model applies them all during full propagation,
	/// and each must preserve the solution set.
	const ALL_CONFIGS: [EdgeFindingConfig; 4] = [
		(false, false, false),
		(true, false, false),
		(true, true, false),
		(true, true, true),
	];

	/// An edge-finding configuration as `(check, filtering,
	/// opportunistic)`.
	type EdgeFindingConfig = (bool, bool, bool);

	/// Whether the tasks with start times `s`, durations `d`, and usages `u`
	/// never use more than `cap` of the resource at the same time.
	fn fits(s: &[IntVal], d: &[IntVal], u: &[IntVal], cap: IntVal) -> bool {
		s.iter().all(|&t| {
			let used: IntVal = (0..s.len())
				.filter(|&j| s[j] <= t && t < s[j] + d[j])
				.map(|j| u[j])
				.sum();
			used <= cap
		})
	}

	/// The bounded max-subset-sum underlying the strengthening rules.
	#[test]
	fn test_cumulative_max_reachable_load() {
		// `{5, 2}` fills the capacity exactly, where `{3, 5}` would overshoot
		// it.
		assert_eq!(Cumulative::max_reachable_load(&[3, 5, 2], 7), 7);
		// Without the 2 no subset reaches 7, since `3 + 5` no longer fits.
		assert_eq!(Cumulative::max_reachable_load(&[3, 5], 7), 5);
		assert_eq!(Cumulative::max_reachable_load(&[4], 3), 0);
		assert_eq!(Cumulative::max_reachable_load(&[0, 3], 5), 3);
		assert_eq!(Cumulative::max_reachable_load(&[], 5), 0);
		assert_eq!(Cumulative::max_reachable_load(&[2], 0), 0);
		assert_eq!(Cumulative::max_reachable_load(&[2], -1), 0);
	}

	/// The model runs full edge finding during simplification, so an
	/// energy overload is detected when the constraint is posted regardless
	/// of the configured edge-finding phases (the phases only govern the
	/// lowered solver).
	#[test]
	#[traced_test]
	fn test_cumulative_model_check_detects_unsat() {
		let post_overload = |(check, filtering, opportunistic): EdgeFindingConfig| {
			let mut prb = Model::default();
			let starts = prb.new_int_decisions(3, 0..=2);
			prb.cumulative()
				.start_times(starts)
				.durations(vec![2, 2, 2])
				.usages(vec![1, 1, 1])
				.capacity(1)
				.maybe_energy_overload_checking(Some(check))
				.maybe_edge_finding_propagation(Some(filtering))
				.maybe_opportunistic_edge_finding_propagation(Some(opportunistic))
				.post()
		};

		// Full model propagation detects the energy overload under every
		// configuration, including pure time-tabling.
		for config in ALL_CONFIGS {
			assert!(post_overload(config).is_err());
		}
	}

	/// Soundness across every edge-finding configuration selected
	/// through the model builder (model -> solver): each configuration must
	/// lower to a propagator that enumerates the shared four-task solution
	/// set, so choosing a configuration through the `maybe_*` phase toggles
	/// and carrying it through lowering never drops a solution.
	#[test]
	#[traced_test]
	fn test_cumulative_model_config_solution_set() {
		for (check, filtering, opportunistic) in ALL_CONFIGS {
			let mut prb = Model::default();
			let starts = prb.new_int_decisions(4, 0..=2);
			prb.cumulative()
				.start_times(starts.clone())
				.durations(vec![2, 1, 2, 1])
				.usages(vec![1, 2, 1, 1])
				.capacity(2)
				.maybe_energy_overload_checking(Some(check))
				.maybe_edge_finding_propagation(Some(filtering))
				.maybe_opportunistic_edge_finding_propagation(Some(opportunistic))
				.post()
				.unwrap();
			let (mut slv, map) = prb.lower().to_solver().unwrap();
			let starts = starts
				.into_iter()
				.map(|x| map.get(&mut slv, x))
				.collect_vec();
			slv.expect_solutions(
				&starts,
				expect![[r#"
    1, 0, 2, 1
    2, 0, 1, 1
    2, 0, 2, 1
    2, 1, 2, 0"#]],
			);
		}
	}

	/// The model runs full edge finding during simplification, so
	/// its bounds filtering lifts an earliest start that pure time-tabling
	/// cannot, regardless of the configured phases.
	#[test]
	#[traced_test]
	fn test_cumulative_model_filtering_lifts_earliest_start() {
		let make = |(check, filtering, opportunistic): EdgeFindingConfig| {
			let mut prb = Model::default();
			let a = prb.new_int_decision(0..=2);
			let b = prb.new_int_decision(0..=2);
			let u = prb.new_int_decision(0..=8);
			prb.cumulative()
				.start_times(vec![a, b, u])
				.durations(vec![2, 2, 2])
				.usages(vec![2, 2, 2])
				.capacity(2)
				.maybe_energy_overload_checking(Some(check))
				.maybe_edge_finding_propagation(Some(filtering))
				.maybe_opportunistic_edge_finding_propagation(Some(opportunistic))
				.post()
				.unwrap();
			let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
			let u = map.get(&mut slv, u);
			(slv, u)
		};

		for config in ALL_CONFIGS {
			let (slv, u) = make(config);
			assert!(!u.in_domain(&slv, 3));
			assert!(u.in_domain(&slv, 4));
		}
	}

	/// Full model propagation (time-tabling plus edge-finding) reaches the
	/// fixpoint in a single round.
	#[test]
	#[traced_test]
	fn test_cumulative_propagate() {
		let mut prb = Model::default();
		// Tasks A and B (start [0, 2], duration 3) each have a compulsory part
		// in [0, 2]; task C (start [0, 4], duration 3) has none.
		let start_time_a = prb.new_int_decision(0..=2);
		let start_time_b = prb.new_int_decision(0..=2);
		let start_time_c = prb.new_int_decision(0..=4);
		let usages = prb.new_int_decisions(3, 1..=2);
		prb.cumulative()
			.start_times(vec![start_time_a, start_time_b, start_time_c])
			.durations(vec![3, 3, 3])
			.usages(usages.clone())
			.capacity(2)
			.post()
			.unwrap();

		let _ = prb.propagate_single(ConstraintId::from_raw(0));
		assert_eq!(start_time_a.bounds(&prb), (0, 2));
		assert_eq!(usages[0].bounds(&prb), (1, 1));
		assert_eq!(start_time_b.bounds(&prb), (0, 2));
		assert_eq!(usages[1].bounds(&prb), (1, 1));
		assert_eq!(start_time_c.bounds(&prb), (3, 4));
		assert_eq!(usages[2].bounds(&prb), (1, 2));
	}

	/// A task that cannot share the resource with any other task is raised to
	/// the capacity, which it already occupies in full.
	#[test]
	fn test_cumulative_saturate_usages() {
		// The smallest other usage is 2, so the task using 3 of the 4 available
		// leaves too little for any other task to join it.
		let mut usages = vec![3, 2];
		Cumulative::saturate_usages(&mut usages, 4);
		assert_eq!(usages, vec![4, 2]);

		// With a task using only 1, the task using 3 can still be joined.
		let mut usages = vec![3, 2, 1];
		Cumulative::saturate_usages(&mut usages, 4);
		assert_eq!(usages, vec![3, 2, 1]);

		// The only resource-using task uses more than half of the capacity, so
		// not even a second task like it could join.
		let mut usages = vec![0, 3];
		Cumulative::saturate_usages(&mut usages, 4);
		assert_eq!(usages, vec![0, 4]);

		// Two tasks using half of the capacity each still fit together.
		let mut usages = vec![0, 2];
		Cumulative::saturate_usages(&mut usages, 4);
		assert_eq!(usages, vec![0, 2]);
	}

	/// A task claims the capacity that the tasks able to run alongside it can
	/// never take up.
	#[test]
	fn test_cumulative_strengthen_usages() {
		// Tasks whose windows do not overlap never share the resource, so each
		// can claim all of it.
		let mut usages = vec![1, 1];
		Cumulative::strengthen_usages(&mut usages, 4, &[(0, 1), (5, 6)]);
		assert_eq!(usages, vec![4, 4]);

		// Overlapping tasks: at most two of the three fit, so the first can
		// claim the 1 unit that the other two leave unused.
		let mut usages = vec![2, 2, 2];
		Cumulative::strengthen_usages(&mut usages, 5, &[(0, 2), (0, 2), (0, 2)]);
		assert_eq!(usages, vec![3, 2, 2]);

		// A task already using the whole capacity, or none of it, is left
		// alone.
		let mut usages = vec![4, 0];
		Cumulative::strengthen_usages(&mut usages, 4, &[(0, 2), (0, 2)]);
		assert_eq!(usages, vec![4, 0]);
	}

	/// The strengthening rules are skipped once their knapsacks would cost more
	/// than they can save.
	#[test]
	fn test_cumulative_strengthening_affordable() {
		assert!(Cumulative::strengthening_affordable(100, 1_000));
		assert!(!Cumulative::strengthening_affordable(101, 1_000));
		// A capacity beyond the table size is rejected however few the tasks.
		assert!(!Cumulative::strengthening_affordable(1, 10_001));
		// The work estimate must not overflow into an affordable value.
		assert!(!Cumulative::strengthening_affordable(
			usize::MAX,
			IntVal::MAX
		));
	}

	/// The capacity drops to the largest load that concurrently-runnable tasks
	/// can actually reach, taking the tasks that saturated it along.
	#[test]
	fn test_cumulative_tighten_capacity() {
		// Two tasks using 2 of a capacity of 3 can never run together, so the
		// resource never carries more than 2.
		let (mut usages, mut capacity) = (vec![2, 2], 3);
		Cumulative::tighten_capacity(&mut usages, &mut capacity, &[(0, 2), (0, 2)]);
		assert_eq!((usages, capacity), (vec![2, 2], 2));

		// A task using the full capacity is rewritten alongside it, so that it
		// keeps excluding the task using 1.
		let (mut usages, mut capacity) = (vec![3, 1], 3);
		Cumulative::tighten_capacity(&mut usages, &mut capacity, &[(0, 2), (0, 2)]);
		assert_eq!((usages, capacity), (vec![1, 1], 1));

		// Tasks using 2 and 1 together reach the capacity of 3, which therefore
		// cannot be lowered.
		let (mut usages, mut capacity) = (vec![2, 1], 3);
		Cumulative::tighten_capacity(&mut usages, &mut capacity, &[(0, 2), (0, 2)]);
		assert_eq!((usages, capacity), (vec![2, 1], 3));
	}

	#[test]
	fn test_implied_cumulative() {
		// Fixed durations, usages, and capacity.
		assert_implied_constraint(
			&[0..=3, 0..=3, 0..=3],
			|prb, r, x| {
				prb.cumulative()
					.start_times(x.to_vec())
					.durations(vec![2_i64, 1, 2])
					.usages(vec![1_i64, 2, 1])
					.capacity(2_i64)
					.implied_by(r)
					.post()
			},
			|x| fits(x, &[2, 1, 2], &[1, 2, 1], 2),
		);
		// Durations, usages, and capacity that are decisions.
		assert_implied_constraint(
			&[0..=2, 0..=2, 0..=2, 0..=2, 1..=2, 1..=2, 1..=2],
			|prb, r, x| {
				prb.cumulative()
					.start_times(x[0..2].to_vec())
					.durations(x[2..4].to_vec())
					.usages(x[4..6].to_vec())
					.capacity(x[6])
					.implied_by(r)
					.post()
			},
			|x| fits(&x[0..2], &x[2..4], &x[4..6], x[6]),
		);
	}
}
