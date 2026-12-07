//! Module containing the central solving infrastructure.

pub(crate) mod activation_list;
pub(crate) mod bool_to_int;
pub mod branchers;
pub(crate) mod decision;
pub(crate) mod engine;
pub(crate) mod initialization_context;
pub(crate) mod queue;
pub(crate) mod solution;
pub(crate) mod solving_context;
pub(crate) mod trail;
pub(crate) mod view;

use std::{
	any::Any,
	cell::{Ref, RefCell, RefMut},
	fmt::Debug,
	hash::Hash,
	mem,
	num::NonZero,
	ops::{Add, AddAssign, Not},
	rc::Rc,
};

use bon::{Builder, bon};
use itertools::Itertools;
pub use pindakaas::solver::cadical::Cadical;
use pindakaas::{
	ClauseDatabase, ClauseDatabaseTools, Lit as RawLit, Unsatisfiable, Var as RawVar, VarRange,
	solver::{
		Assumptions, FailedAssumptions, LearnCallback, SolveResult as SatSolveResult,
		TerminateCallback,
		propagation::{ExternalPropagation, SolvingActions},
	},
};
use rangelist::IntervalIterator;
use rustc_hash::{FxHashMap, FxHashSet};
use tracing::{debug, warn};

pub use crate::solver::{
	decision::{Decision, DecisionReference},
	engine::{Engine, PropagatorId},
	solution::{AnyView, Solution, Valuation, Value},
	view::{DefaultView, View, boolean::BoolView, integer::IntView},
};
use crate::{
	Clause, IntSet, IntVal,
	actions::{
		BrancherInitActions, ConstructionActions, DecisionActions, IntDecisionActions,
		IntInspectionActions, PostingActions, PropagationActions, PropagationContext,
		ReasoningContext, ReasoningEngine, Trailed, TrailingActions,
	},
	constraints::{BoxedPropagator, Nogood, Propagator, int_linear::IntLinearLessEqBounds},
	helpers::bytes::Bytes,
	model::expressions::linear::IntLinearExp,
	solver::{
		branchers::BoxedBrancher,
		decision::integer::{DirectStorage, IntDecision, LazyOrderStorage, OrderStorage},
		initialization_context::InitializationContext,
		queue::PropagatorInfo,
	},
	views::LinearBoolView,
};

/// Trait implemented by the object given to the callback when assumption
/// solving detects unsatisfiability.
pub trait AssumptionChecker {
	/// Check if the given assumption literal was used to prove the
	/// unsatisfiability of the formula under the assumptions used for the last
	/// SAT search.
	///
	/// Note that for Boolean views that are not assumption literals, the
	/// behavior is unspecified.
	fn fail(&self, bv: View<bool>) -> bool;
}

/// Helper method for collecting solution values.
#[derive(Debug, Eq, PartialEq)]
pub struct CollectSolutionsIn<'a, View: Valuation> {
	/// Decision variables to track.
	vars: Vec<View>,
	/// Mutable reference to storage for collected solutions.
	store: &'a mut Vec<Vec<View::Val>>,
}

/// An objective term that is tracked during core-guided optimization.
#[derive(Clone, Copy, Debug)]
struct CoreTerm {
	/// The view of which the value is to be minimized.
	view: View<IntVal>,
	/// The (strictly positive) weight of the view in the objective.
	weight: IntVal,
	/// The greatest value of the view that is not yet proven to be exceeded.
	///
	/// Every solution (under the assumptions of the solve call) gives the view
	/// a value of at least this threshold.
	threshold: IntVal,
	/// The greatest value in the root domain of the view.
	max: IntVal,
}

/// Type used for the intermediate values of objective computations, which
/// might not fit in an [`IntVal`].
type DoubleIntVal = i128;

/// Statistics related to the initialization of the solver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InitStatistics {
	/// Number of (non-view) Boolean decision variables present in the solver.
	pub bool_decisions: usize,
	/// Number of (non-view) integer decision variables present in the solver.
	pub int_decisions: usize,
	/// Number of propagators in the solver.
	pub propagators: usize,
}

/// The meaning of a literal in the context of an integer decision variable `x`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IntLitMeaning {
	/// Literal representing the condition `x = i`.
	Eq(IntVal),
	/// Literal representing the condition `x ≠ i`.
	NotEq(IntVal),
	/// Literal representing the condition `x ≥ i`.
	GreaterEq(IntVal),
	/// Literal representing the condition `x < i`.
	Less(IntVal),
}

/// A linear objective in a normal form: a list of unscaled views with non-zero
/// coefficients, and a constant.
#[derive(Clone, Debug)]
struct LinearObjective {
	/// The views that are summed, each with its non-zero coefficient.
	terms: Vec<(View<IntVal>, IntVal)>,
	/// The constant that is added to the sum.
	offset: IntVal,
}

/// Strategy used to create SAT literals for complex decision variables.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum LiteralStrategy {
	/// All literals are created before solving starts.
	Eager,
	/// Literals are created the first time they are requested.
	#[default]
	Lazy,
}

/// An assumption checker that can be used when no assumptions are used.
///
/// Note that this checker will always return false.
pub(crate) struct NoAssumptions;

/// The algorithm used to find an optimal solution.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum OptimizationStrategy {
	/// Search for a solution, and then repeatedly search for a solution with a
	/// better objective value, until no better solution exists.
	#[default]
	BranchAndBound,
	/// Search for a first solution, and then repeatedly search under the
	/// assumption that no term of the objective exceeds its current threshold.
	///
	/// Each failed search gives a core: a set of terms of which at least one
	/// must exceed its threshold. The core raises the lower bound of the
	/// objective, and it is replaced in the objective by a new decision
	/// variable that bounds the combined excess of its terms. The search stops
	/// when the lower bound reaches the value of the best solution.
	///
	/// The new decision variables and their defining propagators stay in the
	/// solver after the solve call. They do not remove any solution.
	CoreGuided,
}

/// Preferred search direction for an integer decision variable.
///
/// The polarity is used to set the phase of the underlying Boolean literals so
/// that the SAT solver tries the preferred direction first, and to decide to
/// which bound an unfixed integer variable is fixed during solution checking.
///
/// The absence of a preferred direction is represented by `Option<Polarity>`'s
/// `None`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Polarity {
	/// Prefer larger values (push the variable toward its upper bound).
	Positive,
	/// Prefer smaller values (push the variable toward its lower bound).
	Negative,
}

/// An [`AssumptionChecker`] that reports the assumptions that were recorded
/// as failed during a search that consists of multiple SAT searches.
struct RecordedFailures(FxHashSet<RawLit>);

/// The overarching search strategy used by the solver.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub enum SearchStrategy {
	/// Use the user provided [`Brancher`](crate::solver::branchers::Brancher)s
	/// until they are all exhausted, and only then defer to the SAT solver to
	/// make search decisions.
	#[default]
	Branchers,
	/// Always defer to the SAT solver to make search decisions, ignoring any
	/// user provided [`Brancher`](crate::solver::branchers::Brancher)s.
	Sat,
	/// Transition from [`SearchStrategy::Branchers`] to [`SearchStrategy::Sat`]
	/// when the given trigger condition is met.
	Transition(SwitchTrigger),
	/// Interleave [`SearchStrategy::Branchers`] and [`SearchStrategy::Sat`]
	/// search strategies, switching between them each time the trigger
	/// condition is met.
	Interleaved(SwitchTrigger),
}

/// Callback invoked each time a solution is found.
///
/// Implement this trait or use a closure to react to discovered solutions.
/// The callback receives a [`Solution`] reference for querying decision
/// variable values.
pub trait SolutionCallback {
	/// Handle a newly found solution.
	///
	/// This method receives a reference to the current solution. Use the
	/// [`Valuation`] trait to extract decision variable values.
	fn on_solution(&mut self, sol: Solution<'_>);
}

/// Internal struct representing complete solve arguments.
///
/// Users interact with this through the public [`SolveArgs`] builder type
/// returned by [`Solver::solve`].
#[derive(Builder)]
#[builder(
	builder_type(
		name = SolveArgs,
		vis = "pub",
		doc {
			/// Builder to configure and execute a solve operation.
			///
			/// Obtained by calling [`Solver::solve()`]. The builder uses type-state
			/// parameters to enforce that each option is set at most once and that
			/// terminal methods are only callable on a fully configured instance.
			///
			/// # Terminal methods
			///
			/// Call one of the following to execute the solve and consume the builder:
			///
			/// - **[`.satisfy()`][SolveArgs::satisfy]**: search for any satisfying
			///   assignment.
			/// - **[`.minimize(obj)`][SolveArgs::minimize]**: find the assignment
			///   minimizing `obj`.
			/// - **[`.maximize(obj)`][SolveArgs::maximize]**: find the assignment
			///   maximizing `obj`.
			///
			/// The optimization algorithm is selected using
			/// [`.optimization_strategy(...)`][SolveArgs::optimization_strategy].
		}
	),
  generics(setters(name = "with_{}", vis = "")),
  start_fn(vis = "", name = builder_internal),
  finish_fn(vis = "", name = finalize_internal),
)]
struct SolveArgsComplete<'a, Sat, S, F>
where
	S: SolutionCallback,
	F: FnOnce(&dyn AssumptionChecker),
{
	/// Reference to the solver being used for the search.
	/// This field is set directly by [`Solver::solve`].
	#[builder(setters(name = solver_internal, vis = ""))]
	solver: &'a mut Solver<Sat>,
	/// Boolean assumptions to pass to the underlying SAT solver.
	///
	/// Assumptions are used to restrict the SAT solver to consider the search
	/// space where all assumptions are satisfied. Assumptions are temporary:
	/// they are only used for the current solve call.
	#[builder(default = Vec::new(), with = FromIterator::from_iter)]
	assuming: Vec<View<bool>>,
	/// Optional callback invoked each time a solution is found.
	///
	/// The callback receives a reference to the current solution context,
	/// allowing inspection of decision variable values via the [`Valuation`]
	/// trait.
	///
	/// Behavior:
	/// - For satisfiability checks (`.satisfy()`): called at most once.
	/// - For optimization (`.minimize()`, `.maximize()`): called for each
	///   improving solution.
	/// - For all-solutions enumeration: called for each distinct solution
	///   found.
	/// - If not set, solutions are accepted silently.
	#[builder(setters(name = on_solution_internal, vis = ""))]
	on_solution: Option<S>,
	/// Optional callback invoked when the SAT solver reports unsatisfiability.
	///
	/// The callback receives an [`AssumptionChecker`], which allows analyzing
	/// which assumptions (if any) contributed to the conflict. This is useful
	/// for debugging infeasible problems or implementing iterative relaxation
	/// strategies.
	#[builder(setters(name = on_failure_internal, vis = ""))]
	on_failure: Option<F>,
	/// Optional list of decision variable views for exhaustive solution
	/// enumeration.
	///
	/// When set in combination with `.minimize()` or `.maximize()`, the solver
	/// will continue to search for all other solutions with the same optimal
	/// objective value after the first optimum is found.
	///
	/// Behavior:
	/// - If unset, then standard search is performed, stopping at the first
	///   solution or once optimality is proven.
	/// - If set with `.satisfy()`: enumerate all feasible solutions
	/// - If set with `.minimize()`/`.maximize()`: find all optimal solutions
	///
	///
	/// # Warning
	///
	/// No-good clauses are added internally to prevent re-visiting
	/// solutions. This tightens the search space permanently and cannot be
	/// undone.
	#[builder(setters(name = all_solutions_internal, vis = ""))]
	all_solutions: Option<Vec<AnyView>>,
	/// Controls whether to use clauses to communicate objective bounds to the
	/// SAT solver during optimization.
	///
	/// Two strategies are supported:
	///
	/// - **False (default)**: Objective bounds are passed as assumptions to the
	///   SAT solver. Assumptions are released after each solve attempt. This is
	///   useful when exploring multiple scenarios or performing incremental
	///   solving.
	///
	/// - **True**: Objective bounds are added as permanent clauses to the
	///   solver. **warning**: this tightens the search space permanently and
	///   cannot be undone. Use this when performing standalone optimization
	///   where the solver instance is not needed later.
	///
	/// Note: This setting is ignored if `all_solutions` is set, in which case
	/// assumptions are always used to ensure no-good clauses work correctly.
	/// It is also ignored by [`OptimizationStrategy::CoreGuided`], which never
	/// restricts the search space permanently.
	bind_using_clauses: Option<bool>,
	/// The algorithm used by `.minimize()` and `.maximize()` to find an optimal
	/// solution.
	///
	/// This setting has no effect on `.satisfy()`.
	#[builder(default)]
	optimization_strategy: OptimizationStrategy,
}

/// The main solver object that is used to interact with the LCG solver.
#[derive(Debug)]
pub struct Solver<Sat = Cadical> {
	/// The SAT solver that has been connected to [`Self::engine`] to perform
	/// external propagation.
	pub(crate) sat: Sat,
	/// A reference to the [`Engine`] instance that is connected to
	/// [`Self::sat`].
	pub(crate) engine: Rc<RefCell<Engine>>,
}

/// Structure capturing statistical information about the solver instance and
/// the search it has performed.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub struct SolverStatistics {
	/// Number of conflicts encountered during the search.
	pub conflicts: u64,
	/// Number of search directives made by the SAT solver.
	pub sat_search_directives: u64,
	/// Peak depth of the search tree.
	pub peak_depth: u32,
	/// Number of times a [`Propagator`]
	/// instance was called.
	pub cp_propagator_calls: u64,
	/// Number of times the search was restarted from the root (as signalled by
	/// the SAT solver).
	pub restarts: u32,
	/// Number of search directives made by the user-specified search
	/// heuristics
	pub user_search_directives: u64,
	/// Number of eagerly created SAT literals to represent decisions variables
	pub eager_literals: u64,
	/// Number of lazily created SAT literals to represent decision variables
	pub lazy_literals: u64,
}

/// Result of a solving attempt.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
	/// The solver has found a solution.
	Satisfied,
	/// The solver has proven that the problem is unsatisfiable.
	Unsatisfiable,
	/// The solver has proven that no more or better solutions can be found.
	Complete,
	/// The solver was interrupted before a result could be reached.
	Unknown,
}

/// Trigger for switching between search strategies.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SwitchTrigger {
	/// Switch after the given number of conflicts have been encountered.
	Conflicts(u64),
	/// Switch after the given number of restarts have been encountered.
	Restarts(u64),
}

/// Type alias for a signal given by callbacks to the [`Solver`] to indicate
/// whether it should terminate.
pub type TerminationSignal = pindakaas::solver::TermSignal;

/// Find a solution that minimizes `objective` using branch-and-bound search:
/// each solution adds the requirement that the next solution is strictly
/// better.
///
/// The view `bound` must be at least the value of `objective` in every
/// solution, and it must be able to take the value of `objective`.
#[expect(clippy::too_many_arguments, reason = "internal search procedure")]
fn minimize_branch_and_bound<Sat, S, F>(
	solver: &mut Solver<Sat>,
	objective: &LinearObjective,
	bound: View<IntVal>,
	assumptions: &[RawLit],
	on_solution: &mut Option<S>,
	on_failure: Option<F>,
	all_solutions: Option<&[AnyView]>,
	vals: &mut [Value],
	bind_using_clauses: bool,
) -> (Status, Option<IntVal>)
where
	Sat: ExternalPropagation + Assumptions,
	S: SolutionCallback,
	F: FnOnce(&dyn AssumptionChecker),
{
	use Status::*;

	// The lower bound of the objective must come from the root state, and not
	// from the final state of an earlier search.
	solver.unwind_to_root();
	let mut obj_curr = None;
	let obj_bound = bound.min(solver);
	let mut obj_assump = None;

	debug!(target: "solver", obj_bound, "start branch and bound");
	loop {
		solver.rewind_to_search();
		let result = solver
			.sat
			.solve_assuming(assumptions.iter().cloned().chain(obj_assump));
		match result {
			SatSolveResult::Satisfied(ref sol) => {
				let sol = Solution {
					sat: sol,
					state: &solver.engine.borrow().state,
				};
				obj_curr = Some(report_solution(
					sol,
					objective,
					on_solution,
					all_solutions,
					vals,
				));
				debug!(
					target: "solver",
					?obj_curr,
					obj_bound,
					"sat solve result"
				);
			}
			// Latest SAT solve was unsatisfiable:
			// - If no previous solution was found, then the problem doesn't
			//   have any feasible solutions.
			// - If a previous solution was found, then the current bound is the
			//   best solution under the current constraints and assumptions.
			SatSolveResult::Unsatisfiable(fail) => {
				if let Some(on_failure) = on_failure {
					on_failure(&fail);
				}
				return if obj_curr.is_none() {
					(Unsatisfiable, None)
				} else {
					(Complete, obj_curr)
				};
			}
			// Latest SAT solve returned unknown: this indicates that the
			// solver reached a search limit.
			// We return `Satisfied` if we found at least one solution,
			// and `Unknown` if we didn't find any solutions yet.
			SatSolveResult::Unknown => {
				return if obj_curr.is_none() {
					(Unknown, None)
				} else {
					(Satisfied, obj_curr)
				};
			}
		}
		drop(result);

		if obj_curr == Some(obj_bound) {
			if let Some(on_failure) = on_failure {
				on_failure(&NoAssumptions);
			}
			return (Complete, obj_curr);
		}
		let bound_lit = bound.lit(solver, IntLitMeaning::Less(obj_curr.unwrap()));
		debug!(
			target: "solver",
			clause = bind_using_clauses,
			lit = i32::from({
				let BoolView::Lit(l) = bound_lit.0 else {
					unreachable!()
				};
				l.0
			}),
			"add objective bound"
		);
		if bind_using_clauses {
			solver.add_clause([bound_lit]).unwrap();
		} else {
			let BoolView::Lit(l) = bound_lit.0 else {
				unreachable!()
			};
			obj_assump = Some(l.0);
		}
	}
}

/// Find a solution that minimizes `objective` using core-guided search.
///
/// See [`OptimizationStrategy::CoreGuided`] for a description of the
/// algorithm, which follows the integer variant of the OLL algorithm described
/// by Gange, Berg, Demirović, and Stuckey in "Core-Guided and Core-Boosted
/// Search for CP" (CPAIOR 2020).
fn minimize_core_guided<Sat, S, F>(
	solver: &mut Solver<Sat>,
	objective: &LinearObjective,
	assumptions: &[RawLit],
	on_solution: &mut Option<S>,
	on_failure: Option<F>,
	all_solutions: Option<&[AnyView]>,
	vals: &mut [Value],
) -> (Status, Option<IntVal>)
where
	Sat: ExternalPropagation + Assumptions,
	S: SolutionCallback,
	F: FnOnce(&dyn AssumptionChecker),
{
	use Status::*;

	// Rewrite the objective to `offset + sum(weight * view)` with strictly
	// positive weights. The thresholds start at the root lower bounds, so
	// `offset + sum(weight * threshold)` is a lower bound of the objective.
	solver.unwind_to_root();
	let mut offset = DoubleIntVal::from(objective.offset);
	let mut terms = Vec::with_capacity(objective.terms.len());
	for &(view, coeff) in &objective.terms {
		let (view, weight) = if coeff < 0 {
			let weight = coeff
				.checked_neg()
				.expect("the coefficients of the objective fit in an `IntVal`");
			(-view, weight)
		} else {
			(view, coeff)
		};
		let (min, max) = view.bounds(solver);
		if min == max {
			offset += DoubleIntVal::from(weight) * DoubleIntVal::from(min);
		} else {
			terms.push(CoreTerm {
				view,
				weight,
				threshold: min,
				max,
			});
		}
	}

	// Only terms with at least the weight `stratum` are assumed to stay at
	// their threshold. This finds the cores of the heaviest terms first.
	let mut stratum = terms.iter().map(|t| t.weight).max().unwrap_or(0);
	// The assumptions of the caller that occurred in any core.
	let mut failed = FxHashSet::default();
	// Whether a threshold depends on the assumptions of the caller. From that
	// point on, the excess of a core is not known to be globally positive.
	let mut conditional = false;
	let mut best: Option<IntVal> = None;

	debug!(target: "solver", "start core-guided search");
	let status = loop {
		let lower_bound = terms.iter().fold(offset, |acc, t| {
			acc + DoubleIntVal::from(t.weight) * DoubleIntVal::from(t.threshold)
		});
		if best.is_some_and(|b| DoubleIntVal::from(b) <= lower_bound) {
			break Complete;
		}

		// The first search finds a solution without any objective assumptions.
		let mut active: Vec<(usize, RawLit)> = Vec::new();
		let mut exceeded = None;
		if best.is_some() {
			for (i, t) in terms.iter().enumerate() {
				if t.weight < stratum || t.threshold >= t.max {
					continue;
				}
				match t.view.lit(solver, IntLitMeaning::Less(t.threshold + 1)).0 {
					BoolView::Lit(l) => active.push((i, l.0)),
					// The view can no longer exceed its threshold.
					BoolView::Const(true) => {}
					BoolView::Const(false) => {
						exceeded = Some(i);
						break;
					}
				}
			}
		}
		if let Some(i) = exceeded {
			// The view exceeds its threshold in the root domain, which is a
			// core of a single term.
			terms[i].threshold += 1;
			continue;
		}

		solver.rewind_to_search();
		let result = solver.sat.solve_assuming(
			assumptions
				.iter()
				.copied()
				.chain(active.iter().map(|&(_, lit)| lit)),
		);
		let (core, failed_now): (Vec<usize>, Vec<RawLit>) = match result {
			SatSolveResult::Satisfied(ref sol) => {
				let sol = Solution {
					sat: sol,
					state: &solver.engine.borrow().state,
				};
				let obj = objective.val(sol);
				debug_assert!(DoubleIntVal::from(obj) >= lower_bound);
				debug!(
					target: "solver",
					obj,
					lower_bound = lower_bound as i64,
					"sat solve result"
				);
				let first = best.is_none();
				if best.is_none_or(|b| obj < b) {
					best = Some(report_solution(
						sol,
						objective,
						on_solution,
						all_solutions,
						vals,
					));
				}
				if DoubleIntVal::from(obj) <= lower_bound {
					break Complete;
				}
				if !first {
					// The solution exceeds the threshold of a term that was not
					// assumed, so include the terms of the next stratum.
					stratum = terms
						.iter()
						.filter(|t| t.weight < stratum && t.threshold < t.max)
						.map(|t| t.weight)
						.max()
						.expect(
							"a solution that exceeds no threshold has the lower bound as its objective value",
						);
				}
				continue;
			}
			SatSolveResult::Unsatisfiable(ref fail) => {
				if best.is_none() {
					if let Some(on_failure) = on_failure {
						on_failure(fail);
					}
					return (Unsatisfiable, None);
				}
				(
					active
						.iter()
						.filter(|&&(_, lit)| FailedAssumptions::fail(fail, lit))
						.map(|&(i, _)| i)
						.collect(),
					assumptions
						.iter()
						.copied()
						.filter(|&lit| FailedAssumptions::fail(fail, lit))
						.collect(),
				)
			}
			SatSolveResult::Unknown => {
				break if best.is_none() { Unknown } else { Satisfied };
			}
		};
		drop(result);
		debug!(
			target: "solver",
			size = core.len(),
			lower_bound = lower_bound as i64,
			"core found"
		);
		let global = failed_now.is_empty();
		conditional |= !global;
		failed.extend(failed_now);

		match core[..] {
			// The best solution satisfies the assumptions of the caller, and
			// the search added only definitions and implied clauses.
			[] => unreachable!("a failed search has a core while a solution is known"),
			[i] => {
				let term = &mut terms[i];
				term.threshold += 1;
				if global {
					// The view exceeds its old threshold in every solution.
					let lit = term
						.view
						.lit(solver, IntLitMeaning::GreaterEq(term.threshold));
					let res = solver.add_clause([lit]);
					debug_assert!(res.is_ok());
				}
			}
			_ => {
				// At least one view of the core exceeds its threshold. Move the
				// smallest weight of the core to a new decision that bounds the
				// combined excess of the views, which is at least one.
				let weight = core.iter().map(|&i| terms[i].weight).min().unwrap();
				let mut sum_thresholds: DoubleIntVal = 0;
				let mut max_excess: DoubleIntVal = 0;
				let mut views = Vec::with_capacity(core.len() + 1);
				for &i in &core {
					let term = &mut terms[i];
					term.weight -= weight;
					sum_thresholds += DoubleIntVal::from(term.threshold);
					max_excess += DoubleIntVal::from(term.max) - DoubleIntVal::from(term.threshold);
					views.push(term.view);
				}
				offset += DoubleIntVal::from(weight) * sum_thresholds;
				let max = IntVal::try_from(max_excess).unwrap_or(IntVal::MAX);

				// The propagator must subscribe to the root state of the views.
				solver.unwind_to_root();
				let excess = solver
					.new_int_decision(0..=max)
					.polarity(Polarity::Negative)
					.view();
				views.push(-excess);
				IntLinearLessEqBounds::post(solver, views, sum_thresholds);
				if !conditional {
					let lit = excess.lit(solver, IntLitMeaning::GreaterEq(1));
					let res = solver.add_clause([lit]);
					debug_assert!(res.is_ok());
				}
				terms.push(CoreTerm {
					view: excess,
					weight,
					threshold: 1,
					max,
				});
				terms.retain(|t| t.weight > 0);
			}
		}
	};

	if status == Complete
		&& let Some(on_failure) = on_failure
	{
		on_failure(&RecordedFailures(failed));
	}
	(status, best)
}

/// Give the solution to the solution callback, store the values of the
/// `all_solutions` views in `vals`, and return the objective value.
fn report_solution<S: SolutionCallback>(
	sol: Solution<'_>,
	objective: &LinearObjective,
	on_solution: &mut Option<S>,
	all_solutions: Option<&[AnyView]>,
	vals: &mut [Value],
) -> IntVal {
	if let Some(callback) = on_solution {
		callback.on_solution(sol);
	}
	if let Some(vars) = all_solutions {
		for (i, v) in vars.iter().enumerate() {
			vals[i] = Valuation::val(v, sol);
		}
	}
	objective.val(sol)
}

/// Helper function that calls [`tracing::debug!`] on learned clauses.
///
/// This function is used as part of the callback given to the SAT solver.
fn trace_learned_clause(clause: &mut dyn Iterator<Item = RawLit>) {
	debug!(
		target: "solver",
		clause = ?clause.map(i32::from).collect::<Vec<i32>>(),
		"learn clause"
	);
}

impl<A: FailedAssumptions> AssumptionChecker for A {
	fn fail(&self, bv: View<bool>) -> bool {
		match bv.0 {
			BoolView::Lit(lit) => self.fail(lit.0),
			BoolView::Const(false) => true,
			BoolView::Const(true) => false,
		}
	}
}

/// Implementation of solution collection callback.
impl<'a, View: Valuation> SolutionCallback for CollectSolutionsIn<'a, View> {
	fn on_solution(&mut self, sol: Solution<'_>) {
		self.store
			.push(self.vars.iter().map(|v| Valuation::val(v, sol)).collect());
	}
}

/// Blanket implementation for closures and function pointers.
impl<F> SolutionCallback for F
where
	F: for<'a> FnMut(Solution<'a>),
{
	fn on_solution(&mut self, sol: Solution<'_>) {
		self(sol);
	}
}

impl IntLitMeaning {
	/// Returns the clauses that can be used to define the given literal
	/// according to the meaning `self`.
	///
	/// Note this method is only intended to be used to define positive
	/// literals, and it is thus assumed to be unreachable to be called on
	/// [`LitMeaning::NotEq`] or [`LitMeaning::GreaterEq`].
	pub(crate) fn defining_clauses(
		&self,
		lit: RawLit,
		prev: Option<RawLit>,
		next: Option<RawLit>,
	) -> Vec<Clause<RawLit>> {
		let mut ret = Vec::<Clause<RawLit>>::new();
		match self {
			IntLitMeaning::Eq(_) => {
				let prev = prev.expect("prev should contain the GreaterEq literal for the value"); // x≥i
				let next =
					next.expect("next should contain the GreaterEq literal for the next value"); // x≥i+n

				ret.push(vec![!lit, !prev]); // x=i -> x≥i
				ret.push(vec![!lit, next]); // x=i -> x<i+n
				ret.push(vec![lit, prev, !next]); // x!=i -> x<i \/ x>i+n
			}
			IntLitMeaning::Less(_) => {
				if let Some(prev) = prev {
					ret.push(vec![!prev, lit]); // x<(i-n) -> x<i
				}
				if let Some(next) = next {
					ret.push(vec![!lit, next]); // x<i -> x<(i+n)
				}
			}
			_ => unreachable!(),
		}
		ret
	}
}

impl Not for IntLitMeaning {
	type Output = IntLitMeaning;

	fn not(self) -> Self::Output {
		match self {
			IntLitMeaning::Eq(i) => IntLitMeaning::NotEq(i),
			IntLitMeaning::NotEq(i) => IntLitMeaning::Eq(i),
			IntLitMeaning::GreaterEq(i) => IntLitMeaning::Less(i),
			IntLitMeaning::Less(i) => IntLitMeaning::GreaterEq(i),
		}
	}
}

impl LinearObjective {
	/// Return a view that is at least the value of the objective in every
	/// solution, and that can take the value of the objective.
	///
	/// If the objective has more than one term, then this adds a new decision
	/// variable and its defining propagator to the solver.
	fn bound_view<Sat: ExternalPropagation>(&self, solver: &mut Solver<Sat>) -> View<IntVal> {
		match self.terms[..] {
			[] => self.offset.into(),
			[(view, coeff)] => view * NonZero::new(coeff).unwrap() + self.offset,
			_ => {
				// The bounds and the propagator must use the root state.
				solver.unwind_to_root();
				let mut min = DoubleIntVal::from(self.offset);
				let mut max = min;
				for &(view, coeff) in &self.terms {
					let (lb, ub) = view.bounds(solver);
					let a = DoubleIntVal::from(coeff) * DoubleIntVal::from(lb);
					let b = DoubleIntVal::from(coeff) * DoubleIntVal::from(ub);
					min += a.min(b);
					max += a.max(b);
				}
				let min = IntVal::try_from(min)
					.expect("the lower bound of the objective fits in an `IntVal`");
				let max = IntVal::try_from(max)
					.expect("the upper bound of the objective fits in an `IntVal`");
				if min == max {
					return min.into();
				}
				let bound = solver
					.new_int_decision(min..=max)
					.polarity(Polarity::Negative)
					.view();
				IntLinearLessEqBounds::post(
					solver,
					self.terms
						.iter()
						.map(|&(view, coeff)| view * NonZero::new(coeff).unwrap())
						.chain([-bound]),
					-DoubleIntVal::from(self.offset),
				);
				bound
			}
		}
	}

	/// Return the value of the objective in the given solution.
	fn val(&self, sol: Solution<'_>) -> IntVal {
		let val = self
			.terms
			.iter()
			.fold(DoubleIntVal::from(self.offset), |acc, (view, coeff)| {
				acc + DoubleIntVal::from(*coeff) * DoubleIntVal::from(Valuation::val(view, sol))
			});
		IntVal::try_from(val).expect("the objective value fits in an `IntVal`")
	}
}

impl From<IntLinearExp<View<IntVal>>> for LinearObjective {
	fn from(exp: IntLinearExp<View<IntVal>>) -> Self {
		Self {
			terms: exp
				.terms
				.into_iter()
				.filter(|&(_, coeff)| coeff != 0)
				.collect(),
			offset: exp.offset,
		}
	}
}

impl AssumptionChecker for NoAssumptions {
	fn fail(&self, bv: View<bool>) -> bool {
		matches!(bv.0, BoolView::Const(false))
	}
}

impl Not for Polarity {
	type Output = Self;

	fn not(self) -> Self {
		match self {
			Polarity::Positive => Polarity::Negative,
			Polarity::Negative => Polarity::Positive,
		}
	}
}

impl AssumptionChecker for RecordedFailures {
	fn fail(&self, bv: View<bool>) -> bool {
		match bv.0 {
			BoolView::Lit(lit) => self.0.contains(&lit.0),
			BoolView::Const(false) => true,
			BoolView::Const(true) => false,
		}
	}
}

impl<'a, Sat, S, F, State: solve_args::State> SolveArgs<'a, Sat, S, F, State>
where
	S: SolutionCallback,
	F: FnOnce(&dyn AssumptionChecker),
{
	/// Enable exhaustive solution enumeration for selected decision variable
	/// views.
	///
	/// When set, the solver will continue searching after finding the requested
	/// solution, collecting all distinct solutions for the given views. In case
	/// of:
	/// - **Satisfiability checks**: It finds all feasible solutions
	/// - **Optimization**: If finds all solutions with the same optimal
	///   objective value
	pub fn all_solutions<T: Into<AnyView>>(
		self,
		views: impl IntoIterator<Item = T>,
	) -> SolveArgs<'a, Sat, S, F, solve_args::SetAllSolutions<State>>
	where
		State::AllSolutions: solve_args::IsUnset,
	{
		self.maybe_all_solutions(Some(views))
	}

	/// Collect solution values into a vector for later inspection.
	///
	/// Convenience method that creates a [`SolutionCallback`] implementation
	/// to automatically gather variable values from each solution found.
	/// Solutions are stored in row-major order (one solution per row).
	///
	/// # Arguments
	///
	/// - `vars`: List of decision variable views to track
	/// - `store`: Mutable vector where solutions will be appended
	///
	/// # Important
	///
	/// This method only sets up the callback to collect solutions. To actually
	/// enumerate all solutions, you must also call `.all_solutions(vars)` with
	/// the same (or related) variables, or the search will terminate after
	/// finding the first solution.
	///
	/// # Examples
	///
	/// Collect all satisfying assignments:
	/// ```
	/// # use huub::solver::{Solver, Status};
	/// # let mut solver: Solver = Solver::default();
	/// # let x = solver.new_int_decision(1..=3).view();
	/// # let y = solver.new_int_decision(1..=3).view();
	/// let mut solutions = Vec::new();
	/// let status = solver
	/// 	.solve()
	/// 	.all_solutions([x, y])
	/// 	.collect_solutions_in(vec![x, y], &mut solutions)
	/// 	.satisfy();
	/// assert_eq!(status, Status::Complete);
	/// // solutions now contains all feasible (x, y) pairs
	/// # Ok::<(), Box<dyn std::error::Error>>(())
	/// ```
	pub fn collect_solutions_in<'b, View: Valuation>(
		self,
		vars: Vec<View>,
		store: &'b mut Vec<Vec<View::Val>>,
	) -> SolveArgs<'a, Sat, CollectSolutionsIn<'b, View>, F, solve_args::SetOnSolution<State>>
	where
		State::OnSolution: solve_args::IsUnset,
	{
		// Note: Unfortunately due to Rust's type system limitations, we cannot
		// automatically convert the View variables to AnyView here for the
		// all_solutions field. The caller must explicitly use
		// .all_solutions() if they need it.
		self.with_s::<CollectSolutionsIn<'b, View>>()
			.on_solution_internal(CollectSolutionsIn { vars, store })
	}

	/// Find a solution that maximizes the given objective expression.
	///
	/// See [`minimize`](Self::minimize) for the details of the search.
	pub fn maximize(
		self,
		objective: impl Into<IntLinearExp<View<IntVal>>>,
	) -> (Status, Option<IntVal>)
	where
		Sat: ExternalPropagation + Assumptions,
		State::Solver: solve_args::IsSet,
	{
		let (status, opt) = self.minimize(-objective.into());
		(status, opt.map(|v| -v))
	}

	/// Enable exhaustive solution enumeration for selected decision variable
	/// views.
	///
	/// When set, the solver will continue searching after finding the requested
	/// solution, collecting all distinct solutions for the given views. In case
	/// of:
	/// - **Satisfiability checks**: It finds all feasible solutions
	/// - **Optimization**: If finds all solutions with the same optimal
	///   objective value
	pub fn maybe_all_solutions<T: Into<AnyView>>(
		self,
		views: Option<impl IntoIterator<Item = T>>,
	) -> SolveArgs<'a, Sat, S, F, solve_args::SetAllSolutions<State>>
	where
		State::AllSolutions: solve_args::IsUnset,
	{
		self.maybe_all_solutions_internal(views.map(|v| v.into_iter().map(|v| v.into()).collect()))
	}

	/// Conditionally register a failure callback.
	///
	/// Behaves like [`on_failure`](Self::on_failure) when given `Some`, and
	/// leaves the callback unset when given `None`.
	pub fn maybe_on_failure<NewF>(
		self,
		on_failure: Option<NewF>,
	) -> SolveArgs<'a, Sat, S, NewF, solve_args::SetOnFailure<State>>
	where
		State::OnFailure: solve_args::IsUnset,
		NewF: FnOnce(&dyn AssumptionChecker),
	{
		self.with_f::<NewF>().maybe_on_failure_internal(on_failure)
	}

	/// Conditionally register a solution callback.
	///
	/// Behaves like [`on_solution`](Self::on_solution) when given `Some`, and
	/// leaves the callback unset when given `None`.
	pub fn maybe_on_solution<NewS>(
		self,
		on_solution: Option<NewS>,
	) -> SolveArgs<'a, Sat, NewS, F, solve_args::SetOnSolution<State>>
	where
		State::OnSolution: solve_args::IsUnset,
		NewS: for<'b> FnMut(Solution<'b>),
	{
		self.with_s::<NewS>()
			.maybe_on_solution_internal(on_solution)
	}

	/// Find a solution that minimizes the given objective expression.
	///
	/// The objective is a linear expression over integer views. A single
	/// [`View<IntVal>`] is also accepted. The search algorithm is selected
	/// using [`optimization_strategy`](Self::optimization_strategy), and
	/// defaults to [`OptimizationStrategy::BranchAndBound`].
	///
	/// If the objective has more than one term, then branch-and-bound search
	/// (and the enumeration of all optimal solutions) adds a decision variable
	/// to the solver that bounds the value of the objective. This decision
	/// variable stays in the solver after the solve call.
	///
	/// # Panics
	///
	/// Panics if a bound of the objective, or the objective value of a
	/// solution, does not fit in an `i64`.
	pub fn minimize(
		self,
		objective: impl Into<IntLinearExp<View<IntVal>>>,
	) -> (Status, Option<IntVal>)
	where
		Sat: ExternalPropagation + Assumptions,
		State::Solver: solve_args::IsSet,
	{
		use Status::*;

		// Process arguments
		let SolveArgsComplete {
			solver,
			assuming,
			mut on_solution,
			on_failure,
			all_solutions,
			bind_using_clauses,
			optimization_strategy,
		} = self.finalize_internal();
		let mut bind_using_clauses = bind_using_clauses.unwrap_or(false);
		if bind_using_clauses && all_solutions.is_some() {
			warn!("bind_using_clauses option ignored because all_solutions is enabled");
			bind_using_clauses = false;
		}

		// Process assumptions
		let Ok(mut assumptions): Result<Vec<RawLit>, _> = assuming
			.into_iter()
			.filter_map(|bv| match bv.0 {
				BoolView::Lit(lit) => Some(Ok(lit.0)),
				BoolView::Const(true) => None,
				BoolView::Const(false) => Some(Err(())),
			})
			.collect()
		else {
			if let Some(on_failure) = on_failure {
				on_failure(&NoAssumptions);
			}
			return (Unsatisfiable, None);
		};

		let objective = LinearObjective::from(objective.into());
		let mut vals: Vec<Value> = vec![Value::Int(0); all_solutions.as_ref().map_or(0, Vec::len)];
		let (status, obj_curr, bound) = match optimization_strategy {
			OptimizationStrategy::BranchAndBound => {
				let bound = objective.bound_view(solver);
				let (status, obj) = minimize_branch_and_bound(
					solver,
					&objective,
					bound,
					&assumptions,
					&mut on_solution,
					on_failure,
					all_solutions.as_deref(),
					&mut vals,
					bind_using_clauses,
				);
				(status, obj, Some(bound))
			}
			OptimizationStrategy::CoreGuided => {
				let (status, obj) = minimize_core_guided(
					solver,
					&objective,
					&assumptions,
					&mut on_solution,
					on_failure,
					all_solutions.as_deref(),
					&mut vals,
				);
				(status, obj, None)
			}
		};
		// The search can end without a use of the SAT solver after the engine
		// was shown its root state.
		solver.rewind_to_search();
		let Some(vars) = all_solutions else {
			return (status, obj_curr);
		};
		if status != Complete {
			return (status, obj_curr);
		}

		// Continue to look for all other solutions with the same objective
		// value. Solutions already visited are added as (permanent) no-good
		// clauses.
		let bound = bound.unwrap_or_else(|| objective.bound_view(solver));
		match bound.lit(solver, IntLitMeaning::Eq(obj_curr.unwrap())).0 {
			BoolView::Lit(opt_lit) => assumptions.push(opt_lit.0),
			// The objective can only take the optimal value.
			BoolView::Const(true) => {}
			BoolView::Const(false) => {
				unreachable!("the optimal value is in the domain of the objective")
			}
		}
		loop {
			solver.add_solution_nogood(&vars, &vals).unwrap();

			solver.rewind_to_search();
			let result = solver.sat.solve_assuming(assumptions.clone());
			match result {
				SatSolveResult::Satisfied(ref sol) => {
					let sol = Solution {
						sat: sol,
						state: &solver.engine.borrow().state,
					};
					let obj = report_solution(
						sol,
						&objective,
						&mut on_solution,
						Some(vars.as_slice()),
						&mut vals,
					);
					debug!(
						target: "solver",
						obj,
						"sat solve result"
					);
				}
				SatSolveResult::Unsatisfiable(_) => break (Complete, obj_curr),
				SatSolveResult::Unknown => break (Satisfied, obj_curr),
			}
		}
	}

	/// Register a failure callback for assumption analysis.
	///
	/// The callback is invoked when the SAT solver reports unsatisfiability.
	/// It receives an [`AssumptionChecker`] object that can determine which
	/// assumptions contributed to the conflict.
	pub fn on_failure<NewF>(
		self,
		on_failure: NewF,
	) -> SolveArgs<'a, Sat, S, NewF, solve_args::SetOnFailure<State>>
	where
		State::OnFailure: solve_args::IsUnset,
		NewF: FnOnce(&dyn AssumptionChecker),
	{
		self.with_f::<NewF>().on_failure_internal(on_failure)
	}

	/// Register a solution callback.
	///
	/// The callback is invoked each time a solution is found:
	/// - For satisfiability checks: called at most once
	/// - For optimization: called each time a better solution is found
	/// - For all-solutions: called for each distinct solution
	pub fn on_solution<NewS>(
		self,
		on_solution: NewS,
	) -> SolveArgs<'a, Sat, NewS, F, solve_args::SetOnSolution<State>>
	where
		State::OnSolution: solve_args::IsUnset,
		NewS: for<'b> FnMut(Solution<'b>),
	{
		self.with_s::<NewS>().on_solution_internal(on_solution)
	}

	/// Execute a satisfiability check.
	///
	/// Searches for any assignment satisfying all constraints and assumptions.
	/// The search generally terminates as soon as a solution is found (or when
	/// we determine no solution is possible). However, if `all_solutions` is
	/// set, the search will continue to enumerate all feasible solutions.
	pub fn satisfy(self) -> Status
	where
		Sat: ExternalPropagation + Assumptions,
		State: solve_args::IsComplete,
	{
		let SolveArgsComplete {
			solver,
			assuming,
			mut on_solution,
			on_failure,
			all_solutions,
			..
		} = self.finalize_internal();

		// Process assumptions
		let Ok(assumptions): Result<Vec<RawLit>, _> = assuming
			.into_iter()
			.filter_map(|bv| match bv.0 {
				BoolView::Lit(lit) => Some(Ok(lit.0)),
				BoolView::Const(true) => None,
				BoolView::Const(false) => Some(Err(())),
			})
			.collect()
		else {
			if let Some(on_failure) = on_failure {
				on_failure(&NoAssumptions);
			}
			return Status::Unsatisfiable;
		};

		let mut has_solution = false;
		loop {
			solver.rewind_to_search();
			let result = solver.sat.solve_assuming(assumptions.clone());
			let vals: Vec<_> = match result {
				SatSolveResult::Satisfied(ref sol) => {
					let sol = Solution {
						sat: sol,
						state: &solver.engine.borrow().state,
					};
					has_solution = true;
					if let Some(callback) = &mut on_solution {
						callback.on_solution(sol);
					}
					if let Some(vars) = &all_solutions {
						vars.iter().map(|v| v.val(sol)).collect()
					} else {
						break Status::Satisfied;
					}
				}
				SatSolveResult::Unsatisfiable(fail) => {
					if let Some(on_failure) = on_failure {
						on_failure(&fail);
					}
					break if has_solution {
						Status::Complete
					} else {
						Status::Unsatisfiable
					};
				}
				SatSolveResult::Unknown => {
					break if has_solution {
						Status::Satisfied
					} else {
						Status::Unknown
					};
				}
			};
			drop(result);

			let vars = all_solutions.as_ref().unwrap();
			if solver.add_solution_nogood(vars, &vals).is_err() {
				break Status::Complete;
			}
		}
	}
}

impl<Sat: ExternalPropagation + ClauseDatabase> Solver<Sat> {
	/// Add a clause to the solver, returning the resolved conflict [`Nogood`]
	/// if the clause makes the problem unsatisfiable.
	///
	/// A clause that is empty (or reduces to one) makes the problem
	/// unconditionally infeasible, reported as an unconditional [`Nogood`] (see
	/// [`Nogood::is_unconditional`]).
	pub fn add_clause<Iter>(&mut self, clause: Iter) -> Result<(), Nogood<Decision<bool>>>
	where
		Iter: IntoIterator,
		Iter::Item: Into<View<bool>>,
	{
		let clause = clause.into_iter().map(Into::into).collect_vec();
		match ClauseDatabaseTools::add_clause(&mut self.sat, clause.iter().cloned()) {
			Ok(()) => Ok(()),
			Err(Unsatisfiable) => Err(Nogood::from_solver_views(clause.into_iter().map(Not::not))),
		}
	}
}

impl<Sat: ExternalPropagation + Assumptions> Solver<Sat> {
	/// Solve the problem given the current state.
	///
	/// This is the main entry point for all solving operations. It returns a
	/// fluent builder API that allows configuring solve options and callbacks
	/// before execution.
	///
	/// # Examples
	///
	/// Simple satisfiability solving:
	/// ```
	/// # use huub::solver::{Solver, Status};
	/// # let mut solver: Solver = Solver::default();
	/// let status = solver.solve().satisfy();
	/// assert_eq!(status, Status::Satisfied);
	/// # Ok::<(), Box<dyn std::error::Error>>(())
	/// ```
	///
	/// Satisfiability with callback to inspect solution:
	/// ```
	/// # use huub::solver::{Solver, Status, Valuation};
	/// # let mut solver: Solver = Solver::default();
	/// # let x = solver.new_int_decision(1..=4).view();
	/// let mut value = None;
	/// let status = solver
	/// 	.solve()
	/// 	.on_solution(|solution| {
	/// 		value = Some(x.val(solution));
	/// 	})
	/// 	.satisfy();
	/// assert_eq!(status, Status::Satisfied);
	/// assert!(value.is_some());
	/// # Ok::<(), Box<dyn std::error::Error>>(())
	/// ```
	///
	/// Optimization with callbacks:
	/// ```
	/// # use huub::solver::{Solver, Status};
	/// # let mut solver: Solver = Solver::default();
	/// # let x = solver.new_int_decision(1..=4).view();
	/// let (status, optimum) = solver.solve().on_solution(|_| {}).minimize(x);
	/// assert_eq!(status, Status::Complete);
	/// assert_eq!(optimum, Some(1));
	/// # Ok::<(), Box<dyn std::error::Error>>(())
	/// ```
	///
	/// With assumptions for incremental solving:
	/// ```
	/// # use huub::solver::{Solver, Status};
	/// # let mut solver: Solver = Solver::default();
	/// # let b = solver.new_bool_decision();
	/// let status = solver
	/// 	.solve()
	/// 	.assuming([b.into()])
	/// 	.on_failure(|_| {})
	/// 	.satisfy();
	/// assert_eq!(status, Status::Satisfied);
	/// # Ok::<(), Box<dyn std::error::Error>>(())
	/// ```
	///
	/// Enumerating all solutions:
	/// ```
	/// # use huub::solver::{Solver, Status};
	/// # let mut solver: Solver = Solver::default();
	/// # let x = solver.new_int_decision(1..=3).view();
	/// let mut count = 0;
	/// let status = solver
	/// 	.solve()
	/// 	.all_solutions([x])
	/// 	.on_solution(|_| count += 1)
	/// 	.satisfy();
	/// assert_eq!(status, Status::Complete);
	/// assert_eq!(count, 3);
	/// # Ok::<(), Box<dyn std::error::Error>>(())
	/// ```
	pub fn solve<'a>(
		&'a mut self,
	) -> SolveArgs<
		'a,
		Sat,
		for<'b> fn(Solution<'b>),
		for<'b> fn(&'b dyn AssumptionChecker),
		solve_args::SetSolver,
	> {
		SolveArgsComplete::builder_internal().solver_internal(self)
	}

	/// Try to find a solution to the problem for which the [`Solver`] was
	/// initialized, using the given Boolean assumptions.
	pub fn solve_assuming(
		&mut self,
		assumptions: impl IntoIterator<Item = View<bool>>,
		mut on_sol: impl FnMut(Solution<'_>),
		on_fail: impl FnOnce(&dyn AssumptionChecker),
	) -> Status {
		// Process assumptions
		let Ok(assumptions): Result<Vec<RawLit>, _> = assumptions
			.into_iter()
			.filter_map(|bv| match bv.0 {
				BoolView::Lit(lit) => Some(Ok(lit.0)),
				BoolView::Const(true) => None,
				BoolView::Const(false) => Some(Err(())),
			})
			.collect()
		else {
			on_fail(&NoAssumptions);
			return Status::Unsatisfiable;
		};

		self.rewind_to_search();
		let result = self.sat.solve_assuming(assumptions);
		match result {
			SatSolveResult::Satisfied(value) => {
				let sol = Solution {
					sat: &value,
					state: &self.engine.borrow().state,
				};
				on_sol(sol);
				Status::Satisfied
			}
			SatSolveResult::Unsatisfiable(fail) => {
				on_fail(&fail);
				Status::Unsatisfiable
			}
			SatSolveResult::Unknown => Status::Unknown,
		}
	}
}

#[bon]
impl<Sat: ExternalPropagation> Solver<Sat> {
	/// Add a constraint propagator to the solver to enforce a constraint.
	pub(crate) fn add_propagator(
		&mut self,
		propagator: BoxedPropagator,
		from_model: bool,
	) -> PropagatorId {
		let mut handle = self.engine.borrow_mut();
		let engine = &mut *handle;
		engine.propagators.push(propagator);
		let propagator_id = PropagatorId::new(engine.propagators.len() - 1);
		let mut ctx = InitializationContext::new(&mut engine.state, propagator_id);
		engine.propagators[propagator_id.index()].initialize(&mut ctx);
		let priority = ctx.priority();
		let enqueue = ctx.enqueue(from_model);
		let new_observed = mem::take(&mut ctx.observed_variables);
		engine.state.propagator_queue.info.push(PropagatorInfo {
			enqueued: false,
			priority,
		});
		debug_assert_eq!(
			propagator_id.index(),
			engine.state.propagator_queue.info.len() - 1
		);
		if enqueue {
			engine
				.state
				.propagator_queue
				.enqueue_propagator(propagator_id.raw());
		}
		drop(handle);
		self.observe_variables(new_observed);
		propagator_id
	}

	/// Method used to add a no-good clause from a solution. This clause can be
	/// used to ensure that the same solution is not found again.
	///
	/// ## Warning
	/// This method will panic if the number of variables and values do not
	/// match.
	#[doc(hidden)]
	pub fn add_solution_nogood(
		&mut self,
		vars: &[AnyView],
		vals: &[Value],
	) -> Result<(), Nogood<Decision<bool>>> {
		let clause = vars
			.iter()
			.zip_eq(vals)
			.map(|(var, val)| match *var {
				AnyView::Bool(bv) => match val {
					Value::Bool(true) => !bv,
					Value::Bool(false) => bv,
					_ => unreachable!(),
				},
				AnyView::Int(iv) => {
					let Value::Int(val) = val.clone() else {
						unreachable!()
					};
					iv.lit(self, IntLitMeaning::NotEq(val))
				}
			})
			.collect_vec();
		debug!(
			target: "solver",
			clause = ?clause
				.iter()
				.filter_map(|&x| if let BoolView::Lit(x) = x.0 {
					Some(i32::from(x.0))
				} else {
					None
				})
				.collect::<Vec<i32>>(),
			"add solution nogood"
		);
		self.add_clause(clause)
	}

	/// Split the solver into a solving actions object that limits interaction
	/// with the SAT solver, and the dynamic engine reference.
	pub(crate) fn as_parts_mut(&mut self) -> (impl SolvingActions + '_, RefMut<'_, Engine>) {
		struct SA<'a, O>(&'a mut O);
		impl<O: ExternalPropagation> SolvingActions for SA<'_, O> {
			fn is_decision(&mut self, _: RawLit) -> bool {
				false
			}
			fn new_observed_var(&mut self) -> pindakaas::Var {
				self.0.new_observed_var()
			}
			fn phase(&mut self, lit: RawLit) {
				self.0.phase(lit);
			}
			fn unphase(&mut self, lit: RawLit) {
				self.0.unphase(lit);
			}
		}

		(SA(&mut self.sat), self.engine.borrow_mut())
	}

	/// Access the initialization statistics of the [`Solver`] object.
	pub fn init_statistics(&self) -> InitStatistics {
		InitStatistics {
			bool_decisions: self.engine.borrow().state.statistics.eager_literals as usize
				+ self.engine.borrow().state.statistics.lazy_literals as usize,
			int_decisions: self.engine.borrow().state.int_vars.len(),
			propagators: self.engine.borrow().propagators.len(),
		}
	}

	/// Create a new Boolean decision variable in the solver.
	pub fn new_bool_decision(&mut self) -> Decision<bool> {
		let lit = self.sat.new_lit();
		self.engine.borrow_mut().state.statistics.eager_literals += 1;
		Decision(lit)
	}

	/// Create a new integer decision variable with the given `domain`.
	///
	/// Use the optional `order_literals` and `direct_literals` setters to
	/// choose whether order and direct literals are created eagerly or lazily.
	/// Direct literal can only be eager when the order literals are also
	/// eager. Both default to lazy.
	///
	/// Finalize the builder with `.view()` to always get a [`View<IntVal>`], or
	/// with `.decision()` to get a [`Decision<IntVal>`] when the domain has at
	/// least three values.
	#[builder(finish_fn(name = view, doc {
		/// Finalize the builder and return a [`View`] of the new integer decision.
		///
		/// This always succeeds, even for domains with one or two values, which
		/// are represented more compactly than a full integer decision.
	}))]
	pub fn new_int_decision(
		&mut self,
		#[builder(start_fn, into)] domain: IntSet,
		#[builder(default)] mut order_literals: LiteralStrategy,
		#[builder(default)] direct_literals: LiteralStrategy,
		polarity: Option<Polarity>,
	) -> View<IntVal> {
		let orig_domain_len = domain.card();
		assert_ne!(
			orig_domain_len,
			Some(0),
			"Unable to create integer variable empty domain"
		);
		if orig_domain_len == Some(1) {
			return (*domain.min().unwrap()).into();
		}
		let lb = *domain.min().unwrap();
		let ub = *domain.max().unwrap();
		if orig_domain_len == Some(2) {
			let lit = self.new_bool_decision();
			return LinearBoolView::new(NonZero::new(ub - lb).unwrap(), lb, lit).into();
		}
		if (direct_literals, order_literals) == (LiteralStrategy::Eager, LiteralStrategy::Lazy) {
			warn!(
				target: "solver",
				"coercing order_literals to eager because direct_literals is eager"
			);
			order_literals = LiteralStrategy::Eager;
		};

		let mut engine = self.engine.borrow_mut();
		let upper_bound = engine.state.trail.track(ub);
		let order_encoding = match order_literals {
			LiteralStrategy::Eager => {
				let card = orig_domain_len
					.expect("unable to create literals eagerly for domains that exceed usize::MAX");
				engine.state.statistics.eager_literals += (card - 1) as u64;
				OrderStorage::Eager {
					lower_bound: engine.state.trail.track(lb),
					storage: self.sat.new_var_range(card - 1),
				}
			}
			LiteralStrategy::Lazy => {
				OrderStorage::Lazy(LazyOrderStorage::new_in(&mut engine.state.trail))
			}
		};
		let direct_encoding = match direct_literals {
			LiteralStrategy::Eager => {
				let card = orig_domain_len
					.expect("unable to create literals eagerly for domains that exceed usize::MAX");
				engine.state.statistics.eager_literals += (card - 2) as u64;
				DirectStorage::Eager(self.sat.new_var_range(card - 2))
			}
			LiteralStrategy::Lazy => DirectStorage::Lazy(FxHashMap::default()),
		};
		// Drop engine to allow SAT interaction
		drop(engine);

		// Register the eager literals for tracing.
		if tracing::enabled!(target: "reverse_map", tracing::Level::TRACE) {
			let int_var = self.engine.borrow().state.int_vars.len() as u64;
			let order = match &order_encoding {
				OrderStorage::Eager { storage, .. } => i32::from(storage.start()),
				OrderStorage::Lazy(_) => 0,
			};
			let eq = match &direct_encoding {
				DirectStorage::Eager(vars) => i32::from(vars.start()),
				DirectStorage::Lazy(_) => 0,
			};
			let dom: Vec<IntVal> = domain
				.intervals()
				.flat_map(|r| [*r.start(), *r.end()])
				.collect();
			tracing::trace!(
				target: "reverse_map",
				int_var,
				order,
				eq,
				dom = ?dom,
				"register solver int eager lits"
			);
		}

		// Enforce consistency constraints for eager literals
		if let OrderStorage::Eager { storage, .. } = &order_encoding {
			let mut direct_enc_iter = if let DirectStorage::Eager(vars) = &direct_encoding {
				Some(*vars)
			} else {
				None
			}
			.into_iter()
			.flatten();
			for (ord_i, ord_j) in (*storage).tuple_windows() {
				let ord_i: RawLit = ord_i.into(); // x<i
				let ord_j: RawLit = ord_j.into(); // x<j, where j = i + n and n≥1
				self.sat.add_clause([!ord_i, ord_j]).unwrap(); // x<i -> x<(i+n)
				if matches!(direct_encoding, DirectStorage::Eager(_)) {
					let eq_i: RawLit = direct_enc_iter.next().unwrap().into();
					self.sat.add_clause([!eq_i, !ord_i]).unwrap(); // x=i -> x≥i
					self.sat.add_clause([!eq_i, ord_j]).unwrap(); // x=i -> x<(i+n)
					self.sat.add_clause([eq_i, ord_i, !ord_j]).unwrap(); // x≠i -> (x<i \/
					// x≥(i+n))
				}
			}
			debug_assert!(direct_enc_iter.next().is_none());
		}

		// Create the resulting integer variable
		let mut engine = self.engine.borrow_mut();
		engine.state.int_vars.push(IntDecision {
			direct_encoding,
			domain,
			order_encoding,
			upper_bound,
			polarity,
		});
		let iv = Decision((engine.state.int_vars.len() - 1) as u32);
		// Create propagator activation list
		engine.state.int_activation.push(Default::default());
		debug_assert_eq!(
			engine.state.int_vars.len(),
			engine.state.int_activation.len()
		);

		// Setup the boolean to integer mapping
		if let OrderStorage::Eager { storage, .. } = engine.state.int_vars[iv.idx()].order_encoding
		{
			// Apply phase hints to the (eager) order literals according to the
			// polarity. Note that the positive literal represents `x < val`, so
			// a positive polarity (prefer large values) phases the negation.
			match polarity {
				Some(Polarity::Positive) => {
					for l in storage {
						self.sat.phase(!Into::<RawLit>::into(l));
					}
				}
				Some(Polarity::Negative) => {
					for l in storage {
						self.sat.phase(Into::<RawLit>::into(l));
					}
				}
				None => {}
			}
			let mut vars = storage;
			if let DirectStorage::Eager(vars2) = &engine.state.int_vars[iv.idx()].direct_encoding {
				debug_assert_eq!(Into::<i32>::into(vars.end()) + 1, vars2.start().into());
				vars = VarRange::new(vars.start(), vars2.end());
			}
			engine.state.bool_to_int.insert_eager(vars, iv);
			engine
				.state
				.trail
				.grow_to_boolvar(vars.clone().next_back().unwrap());
			for l in vars {
				self.sat.add_observed_var(l);
			}
		}

		iv.into()
	}

	/// Ensure that the trail and the SAT solver track the Boolean variables
	/// that a propagator has just subscribed to.
	fn observe_variables(&mut self, variables: Vec<RawVar>) {
		for v in variables {
			// Ensure that the trail has a space to track the literal
			{
				self.engine.borrow_mut().state.trail.grow_to_boolvar(v);
			}
			// Ensure the SAT solver knows the literal is observed.
			self.sat.add_observed_var(v);
		}
	}

	/// Returns the propagator with the given identifier, if it is of type `P`.
	pub fn propagator<P: Propagator<Engine>>(&self, prop: PropagatorId) -> Option<Ref<'_, P>> {
		Ref::filter_map(self.engine.borrow(), |engine| {
			let propagator: &dyn Any = &*engine.propagators[prop.index()];
			propagator.downcast_ref()
		})
		.ok()
	}

	/// Returns the propagator with the given identifier, if it is of type `P`,
	/// allowing it to be given additional information about the problem.
	///
	/// Any decision variables that the propagator acquires this way are only
	/// subscribed to once [`Solver::update_initialization`] is called.
	///
	/// # Warning
	///
	/// The returned guard borrows the propagation engine. It must be dropped
	/// before any other method of the solver is called, or the solver will
	/// panic.
	///
	/// ```
	/// # use huub::{
	/// # 	DeepClone,
	/// # 	actions::{IntInitActions, IntPropCond, PostingActions, ReasoningEngine},
	/// # 	constraints::Propagator,
	/// # 	solver::{Engine, Solver, View},
	/// # };
	/// /// A propagator that is told which decisions to watch after it is posted.
	/// #[derive(Clone, Debug, DeepClone)]
	/// struct Watcher {
	/// 	decisions: Vec<View<i64>>,
	/// 	subscribed: usize,
	/// }
	///
	/// impl Propagator<Engine> for Watcher {
	/// 	fn initialize(
	/// 		&mut self,
	/// 		_ctx: &mut <Engine as ReasoningEngine>::InitializationContext<'_>,
	/// 	) {
	/// 	}
	///
	/// 	fn propagate(
	/// 		&mut self,
	/// 		_ctx: &mut <Engine as ReasoningEngine>::PropagationContext<'_>,
	/// 	) -> Result<(), <Engine as ReasoningEngine>::Conflict> {
	/// 		Ok(())
	/// 	}
	///
	/// 	fn update_initialization(
	/// 		&mut self,
	/// 		ctx: &mut <Engine as ReasoningEngine>::InitializationContext<'_>,
	/// 	) {
	/// 		// Only the decisions that have not been subscribed to yet.
	/// 		for dec in self.decisions.iter().skip(self.subscribed) {
	/// 			dec.enqueue_when(ctx, IntPropCond::Bounds);
	/// 		}
	/// 		self.subscribed = self.decisions.len();
	/// 	}
	/// }
	///
	/// let mut solver: Solver = Solver::default();
	/// let x = solver.new_int_decision(1..=10).view();
	/// let watcher = solver.add_propagator(Box::new(Watcher {
	/// 	decisions: Vec::new(),
	/// 	subscribed: 0,
	/// }));
	///
	/// // The guard is dropped at the end of the statement, so the solver can be
	/// // asked to update the initialization on the next one.
	/// solver
	/// 	.propagator_mut::<Watcher>(watcher)
	/// 	.unwrap()
	/// 	.decisions
	/// 	.push(x);
	/// solver.update_initialization(watcher);
	/// ```
	pub fn propagator_mut<P: Propagator<Engine>>(
		&mut self,
		prop: PropagatorId,
	) -> Option<RefMut<'_, P>> {
		RefMut::filter_map(self.engine.borrow_mut(), |engine| {
			let propagator: &mut dyn Any = &mut *engine.propagators[prop.index()];
			propagator.downcast_mut()
		})
		.ok()
	}

	/// Return the engine to the state of the last search, after a call to
	/// [`Self::unwind_to_root`].
	///
	/// The SAT solver continues from the state of the last search, so the
	/// engine must be in that state before the SAT solver is used again.
	pub(crate) fn rewind_to_search(&mut self) {
		self.engine.borrow_mut().state.trail.reset_to_trail_head();
	}

	/// Set the overarching search strategy to use during solving.
	pub fn set_search_strategy(&mut self, strategy: SearchStrategy) {
		self.engine.borrow_mut().state.set_search_strategy(strategy);
	}

	/// Access the solver statistics for the search process up to this point.
	pub fn solver_statistics(&self) -> SolverStatistics {
		let cp_stats = &self.engine.borrow().state.statistics;
		SolverStatistics {
			conflicts: cp_stats.conflicts,
			sat_search_directives: cp_stats.sat_search_directives,
			peak_depth: cp_stats.peak_depth,
			cp_propagator_calls: cp_stats.propagations,
			restarts: cp_stats.restarts,
			user_search_directives: cp_stats.user_search_directives,
			eager_literals: cp_stats.eager_literals,
			lazy_literals: cp_stats.lazy_literals,
		}
	}

	/// Show the root state, in which no search decision is in effect, in the
	/// engine.
	///
	/// After a search, the solver stays in its final search state. A
	/// propagator must not be added in that state, because it would subscribe
	/// to (and compute bounds from) the decisions of that search.
	///
	/// The SAT solver is not changed, and the changes of the search are kept
	/// so that [`Self::rewind_to_search`] can redo them. No change may be
	/// trailed until then.
	pub(crate) fn unwind_to_root(&mut self) {
		self.engine.borrow_mut().state.trail.goto_root();
	}

	/// Ask the propagator to subscribe to the decision variables it has
	/// acquired since it was posted.
	pub fn update_initialization(&mut self, prop: PropagatorId) {
		let mut handle = self.engine.borrow_mut();
		let engine = &mut *handle;
		let mut ctx = InitializationContext::update(&mut engine.state, prop);
		engine.propagators[prop.index()].update_initialization(&mut ctx);
		let priority = ctx.priority();
		let enqueue = ctx.enqueue(false);
		let new_observed = mem::take(&mut ctx.observed_variables);
		engine.state.propagator_queue.info[prop.index()].priority = priority;
		if enqueue {
			engine.state.propagator_queue.enqueue_propagator(prop.raw());
		}
		drop(handle);
		self.observe_variables(new_observed);
	}
}

impl<Sat: TerminateCallback> Solver<Sat> {
	/// Set a callback function used to indicate a termination requirement to
	/// the solver.
	///
	/// The solver will periodically call this function and check its return
	/// value during the search. Subsequent calls to this method override the
	/// previously set callback function.
	///
	/// # Warning
	///
	/// Subsequent calls to this method override the previously set
	/// callback function.
	pub fn set_terminate_callback<F: FnMut() -> TerminationSignal + Send + 'static>(
		&mut self,
		cb: Option<F>,
	) {
		self.sat.set_terminate_callback(cb);
	}
}

impl<Sat: LearnCallback> Solver<Sat> {
	/// Set a callback function used to extract learned clauses up to a given
	/// length from the solver.
	///
	/// # Warning
	///
	/// Subsequent calls to this method override the previously set
	/// callback function.
	pub fn set_learn_callback<
		F: FnMut(&mut dyn Iterator<Item = Decision<bool>>) + Send + 'static,
	>(
		&mut self,
		cb: Option<F>,
	) {
		if let Some(mut f) = cb {
			self.sat
				.set_learn_callback(Some(move |clause: &mut dyn Iterator<Item = RawLit>| {
					trace_learned_clause(clause);
					let mut clause = clause.map(Decision);
					f(&mut clause);
				}));
		} else {
			self.sat.set_learn_callback(Some(trace_learned_clause));
		}
	}
}

impl<Sat: ExternalPropagation> BrancherInitActions for Solver<Sat> {
	fn ensure_decidable<T: DefaultView>(&mut self, view: impl Into<View<T>>) {
		let view: View<T> = view.into();
		let any: &dyn Any = &view;
		if let Some(view) = any.downcast_ref::<View<bool>>() {
			match view.0 {
				BoolView::Lit(var) => {
					let var = var.0.var();
					self.engine.borrow_mut().state.trail.grow_to_boolvar(var);
					self.sat.add_observed_var(var);
				}
				BoolView::Const(_) => {}
			}
		} else if let Some(view) = any.downcast_ref::<View<IntVal>>() {
			match view.0 {
				IntView::Bool(LinearBoolView { var, .. }) => {
					let var = var.0.var();
					self.engine.borrow_mut().state.trail.grow_to_boolvar(var);
					self.sat.add_observed_var(var);
				}
				_ => {
					// Nothing has to happened for constants and all literals
					// for integer variables are already marked as
					// observed.
				}
			}
		} else {
			unreachable!()
		}
	}

	fn num_subscribers<T: DefaultView>(&self, view: View<T>) -> u32 {
		let any: &dyn Any = &view;
		let bool_props = |slv: &Solver<Sat>, bd: Decision<bool>| {
			slv.engine
				.borrow()
				.state
				.bool_activation
				.get(&bd.0.var())
				.map_or(0, Vec::len) as u32
		};
		if let Some(view) = any.downcast_ref::<View<bool>>() {
			match view.0 {
				// The activation list only holds propagators, not the clauses
				// of the SAT solver.
				BoolView::Lit(lit) => bool_props(self, lit),
				BoolView::Const(_) => 0,
			}
		} else if let Some(view) = any.downcast_ref::<View<IntVal>>() {
			match view.0 {
				IntView::Linear(view) => self.engine.borrow().state.int_activation
					[view.var.0 as usize]
					.subscription_count(),
				IntView::Bool(view) => bool_props(self, view.var),
				IntView::Const(_) => 0,
			}
		} else {
			unreachable!()
		}
	}

	fn push_brancher(&mut self, brancher: BoxedBrancher) {
		self.engine.borrow_mut().branchers.push(brancher);
	}
}

impl Clone for Solver<Cadical> {
	fn clone(&self) -> Self {
		let engine: Engine = self.engine.borrow().clone();
		let engine = Rc::new(RefCell::new(engine));
		let sat = self.sat.shallow_clone_with_propagator(Rc::clone(&engine));
		Solver { sat, engine }
	}
}

impl<Sat: ExternalPropagation> ConstructionActions for Solver<Sat> {
	fn new_trailed<T: Bytes>(&mut self, init: T) -> Trailed<T> {
		self.engine.borrow_mut().state.trail.track(init)
	}
}

impl<Sat: ExternalPropagation> DecisionActions for Solver<Sat> {
	fn num_conflicts(&self) -> u64 {
		self.engine.borrow().state.statistics.conflicts
	}
}

impl<Sat: Default + ExternalPropagation + LearnCallback> Default for Solver<Sat> {
	fn default() -> Self {
		let mut sat = Sat::default();
		let engine = Rc::default();
		sat.set_learn_callback(Some(trace_learned_clause));
		sat.connect_propagator(Rc::clone(&engine));
		Self { sat, engine }
	}
}

impl<Sat: ExternalPropagation> PostingActions for Solver<Sat> {
	type PropagatorId = PropagatorId;

	fn add_clause(
		&mut self,
		clause: impl IntoIterator<Item = Self::Atom>,
	) -> Result<(), Self::Conflict> {
		self.add_clause(clause)
	}

	fn add_propagator(&mut self, propagator: BoxedPropagator) -> PropagatorId {
		self.add_propagator(propagator, false)
	}

	fn update_initialization(&mut self, prop: PropagatorId) {
		Solver::update_initialization(self, prop);
	}
}

impl<Sat: ExternalPropagation> PropagationActions for Solver<Sat> {
	fn declare_conflict(
		&mut self,
		reason: impl FnOnce(&mut Self, &mut Self::ReasonSink<'_>),
	) -> Self::Conflict {
		let mut sink = Vec::new();
		reason(self, &mut sink);
		Nogood::from_solver_views(sink)
	}
}

impl<Sat> PropagationContext for Solver<Sat> {
	type Conflict = Nogood<Decision<bool>>;
	type ReasonSink<'a> = Vec<Self::Atom>;
}

impl<Sat> ReasoningContext for Solver<Sat> {
	type Atom = <Engine as ReasoningEngine>::Atom;
}

impl<Sat> TrailingActions for Solver<Sat> {
	fn set_trailed<T: Bytes>(&mut self, i: Trailed<T>, v: T) -> T {
		self.engine.borrow_mut().state.set_trailed(i, v)
	}

	fn trailed<T: Bytes>(&self, i: Trailed<T>) -> T {
		self.engine.borrow().state.trailed(i)
	}
}

impl<'a, Sat, State> SolverNewIntDecisionBuilder<'a, Sat, State>
where
	Sat: ExternalPropagation,
	State: solver_new_int_decision_builder::State,
{
	/// Finalize the builder and return the [`Decision<IntVal>`] for the new
	/// integer variable.
	///
	/// # Panics
	///
	/// Panics if the domain has fewer than three values, because those domains
	/// are represented as constants or linear Boolean views instead of a full
	/// integer decision.
	pub fn decision(self) -> Decision<IntVal>
	where
		State: solver_new_int_decision_builder::IsComplete,
	{
		let IntView::Linear(lin_view) = self.view().0 else {
			panic!("domain did not contain at least three values");
		};
		debug_assert_eq!(lin_view.offset, 0);
		debug_assert_eq!(lin_view.scale.get(), 1);
		lin_view.var
	}
}

impl Add for SolverStatistics {
	type Output = SolverStatistics;

	fn add(mut self, other: SolverStatistics) -> SolverStatistics {
		self += other;
		self
	}
}

impl AddAssign for SolverStatistics {
	fn add_assign(&mut self, other: SolverStatistics) {
		self.conflicts += other.conflicts;
		self.sat_search_directives += other.sat_search_directives;
		self.peak_depth = self.peak_depth.max(other.peak_depth);
		self.cp_propagator_calls += other.cp_propagator_calls;
		self.restarts += other.restarts;
		self.user_search_directives += other.user_search_directives;
		self.eager_literals = self.eager_literals.max(other.eager_literals);
		self.lazy_literals = self.lazy_literals.max(other.lazy_literals);
	}
}

#[cfg(test)]
mod tests {
	use std::{cell::RefCell, num::NonZero, rc::Rc};

	use crate::{
		DeepClone, IntVal,
		actions::{
			BrancherInitActions, IntDecisionActions, IntEvent, IntInitActions, IntPropCond,
			ReasoningEngine,
		},
		constraints::{
			Propagator,
			int_linear::{IntLinearLessEqBounds, IntLinearLessEqImpBounds},
		},
		helpers::overflow::OverflowPossible,
		model::expressions::linear::IntLinearExp,
		solver::{
			Decision, IntLitMeaning, OptimizationStrategy, Solver, Status, Valuation,
			engine::{Engine, PropagatorId},
			view::View,
		},
	};

	/// The optimization strategies that are expected to give the same optimal
	/// objective value.
	const STRATEGIES: [OptimizationStrategy; 2] = [
		OptimizationStrategy::BranchAndBound,
		OptimizationStrategy::CoreGuided,
	];

	/// A propagator that acquires the decisions it constrains after it has been
	/// posted, and only ever subscribes to the ones it has not seen before.
	#[derive(Clone, Debug, DeepClone)]
	struct GrowingPropagator {
		/// The decisions the propagator has been given so far.
		decisions: Vec<View<IntVal>>,
		/// The number of decisions that have already been subscribed to.
		subscribed: usize,
		/// Whether the next subscription update should cancel every
		/// subscription instead of adding the missing ones.
		cancel: bool,
		/// Counts how often the propagator has been advised.
		advised: Rc<RefCell<usize>>,
	}

	/// A small optimization problem over integer decisions with the domain
	/// `0..=max`.
	struct LinearCase {
		/// The number of integer decisions.
		decisions: usize,
		/// The greatest value in the domain of each decision.
		max: IntVal,
		/// Constraints `sum(coeff * decision) >= rhs`, as coefficients and
		/// `rhs`.
		constraints: &'static [(&'static [IntVal], IntVal)],
		/// The coefficients of the objective.
		objective: &'static [IntVal],
		/// The constant of the objective.
		offset: IntVal,
	}

	/// Give the propagator an additional decision to constrain.
	fn grow(slv: &mut Solver, prop: PropagatorId, dec: View<IntVal>) {
		slv.propagator_mut::<GrowingPropagator>(prop)
			.expect("propagator is a GrowingPropagator")
			.decisions
			.push(dec);
	}

	/// Create a solver with a single integer decision that is forced to take a
	/// value above its lower bound, alongside a propagator watching nothing.
	fn growing_solver() -> (Solver, View<IntVal>, PropagatorId, Rc<RefCell<usize>>) {
		let mut slv: Solver = Solver::default();
		let x = slv.new_int_decision(0..=10).view();
		let advised = Rc::new(RefCell::new(0));
		let prop = slv.add_propagator(
			Box::new(GrowingPropagator {
				decisions: Vec::new(),
				subscribed: 0,
				cancel: false,
				advised: Rc::clone(&advised),
			}),
			false,
		);
		let above = x.lit(&mut slv, IntLitMeaning::GreaterEq(5));
		slv.add_clause([above]).expect("add_clause failed");
		(slv, x, prop, advised)
	}

	#[test]
	fn optimization_over_boolean_terms() {
		for strategy in STRATEGIES {
			let mut slv: Solver = Solver::default();
			let lits: Vec<View<bool>> = (0..4).map(|_| slv.new_bool_decision().into()).collect();
			// At least one of every two consecutive literals holds.
			for pair in lits.windows(2) {
				slv.add_clause([pair[0], pair[1]]).unwrap();
			}
			slv.add_clause([lits[3], lits[0]]).unwrap();
			// The negation of a literal shares its term with the literal.
			let objective =
				IntLinearExp::from(lits[0] * 3) + lits[1] * 2 + lits[2] * 3 + lits[3] * 2
					- (!lits[1]) * 1;
			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.minimize(objective);
			// The literals 1 and 3 hold: `2 + 2 - 0`.
			assert_eq!(result, (Status::Complete, Some(4)), "{strategy:?}");
		}
	}

	#[test]
	fn optimization_reports_all_optimal_solutions() {
		for strategy in STRATEGIES {
			let mut slv: Solver = Solver::default();
			let x = slv.new_int_decision(0..=3).view();
			let y = slv.new_int_decision(0..=3).view();
			IntLinearLessEqBounds::post(&mut slv, [-x, -y], -2);

			let mut optimal = Vec::new();
			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.all_solutions([x, y])
				.on_solution(|sol| {
					let (x, y) = (x.val(sol), y.val(sol));
					if x + y == 2 {
						optimal.push((x, y));
					}
				})
				.minimize(IntLinearExp::from(x) + y);
			assert_eq!(result, (Status::Complete, Some(2)), "{strategy:?}");
			optimal.sort_unstable();
			assert_eq!(optimal, [(0, 2), (1, 1), (2, 0)], "{strategy:?}");
		}
	}

	#[test]
	fn optimization_reports_only_improving_solutions() {
		for strategy in STRATEGIES {
			let mut slv: Solver = Solver::default();
			let x = slv.new_int_decision(0..=9).view();
			let y = slv.new_int_decision(0..=9).view();
			let z = slv.new_int_decision(0..=9).view();
			IntLinearLessEqBounds::post(&mut slv, [-x, -y], -7);
			IntLinearLessEqBounds::post(&mut slv, [-y, -z], -7);
			IntLinearLessEqBounds::post(&mut slv, [-x, -z], -7);

			let mut values = Vec::new();
			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.on_solution(|sol| values.push(2 * x.val(sol) + y.val(sol) + z.val(sol)))
				.minimize(IntLinearExp::from(x) * 2 + y + z);
			assert_eq!(result, (Status::Complete, Some(14)), "{strategy:?}");
			assert!(
				values.is_sorted_by(|a, b| a > b),
				"{strategy:?}: {values:?}"
			);
			assert_eq!(values.last(), Some(&14), "{strategy:?}");
		}
	}

	#[test]
	fn optimization_strategies_find_optimum() {
		let cases = [
			// Every pair of decisions has a minimal sum, which gives cores of
			// multiple terms with equal weights.
			LinearCase {
				decisions: 3,
				max: 5,
				constraints: &[(&[1, 1, 0], 3), (&[0, 1, 1], 3), (&[1, 0, 1], 3)],
				objective: &[1, 1, 1],
				offset: 0,
			},
			// Different weights, which requires the weight of a core to be
			// split.
			LinearCase {
				decisions: 3,
				max: 5,
				constraints: &[(&[1, 1, 0], 3), (&[0, 1, 1], 3), (&[1, 0, 1], 3)],
				objective: &[3, 2, 1],
				offset: 4,
			},
			// Negative coefficients and a negative constant.
			LinearCase {
				decisions: 3,
				max: 4,
				constraints: &[(&[1, -1, 0], -2), (&[0, 1, 1], 3), (&[-1, 0, 2], 1)],
				objective: &[2, -3, 1],
				offset: -7,
			},
			// Cores that overlap, so that a new decision occurs in a later
			// core.
			LinearCase {
				decisions: 4,
				max: 3,
				constraints: &[
					(&[1, 1, 0, 0], 2),
					(&[0, 1, 1, 0], 2),
					(&[0, 0, 1, 1], 2),
					(&[1, 0, 0, 1], 2),
					(&[1, 1, 1, 1], 5),
				],
				objective: &[2, 2, 3, 1],
				offset: 0,
			},
			// Thresholds that rise several times, both through cores of a
			// single term and through the excess of an earlier core.
			LinearCase {
				decisions: 2,
				max: 5,
				constraints: &[(&[1, 1], 4), (&[2, 1], 7), (&[1, -1], 1)],
				objective: &[1, 1],
				offset: 0,
			},
			// An objective with a single term.
			LinearCase {
				decisions: 2,
				max: 6,
				constraints: &[(&[1, 1], 4), (&[-1, 1], 0)],
				objective: &[0, 5],
				offset: 1,
			},
			// A constant objective.
			LinearCase {
				decisions: 2,
				max: 2,
				constraints: &[(&[1, 1], 1)],
				objective: &[0, 0],
				offset: 3,
			},
			// A problem without solutions.
			LinearCase {
				decisions: 2,
				max: 2,
				constraints: &[(&[1, 1], 5)],
				objective: &[1, 2],
				offset: 0,
			},
		];
		for (i, case) in cases.iter().enumerate() {
			let expected = case.brute_force();
			for strategy in STRATEGIES {
				let (mut slv, objective) = case.build();
				let result = slv
					.solve()
					.optimization_strategy(strategy)
					.minimize(objective);
				match expected {
					Some((min, _)) => {
						assert_eq!(
							result,
							(Status::Complete, Some(min)),
							"case {i}, {strategy:?}"
						);
					}
					None => {
						assert_eq!(
							result,
							(Status::Unsatisfiable, None),
							"case {i}, {strategy:?}"
						);
					}
				}

				let (mut slv, objective) = case.build();
				let result = slv
					.solve()
					.optimization_strategy(strategy)
					.maximize(objective);
				match expected {
					Some((_, max)) => {
						assert_eq!(
							result,
							(Status::Complete, Some(max)),
							"case {i}, {strategy:?}"
						);
					}
					None => {
						assert_eq!(
							result,
							(Status::Unsatisfiable, None),
							"case {i}, {strategy:?}"
						);
					}
				}
			}
		}
	}

	#[test]
	fn optimization_under_assumptions_is_not_permanent() {
		for strategy in STRATEGIES {
			let mut slv: Solver = Solver::default();
			let x = slv.new_int_decision(0..=5).view();
			let y = slv.new_int_decision(0..=5).view();
			let z = slv.new_int_decision(0..=5).view();
			let a = slv.new_bool_decision();
			let b = slv.new_bool_decision();
			// `a` implies `x + y >= 4` and `y + z >= 4`.
			IntLinearLessEqImpBounds::<OverflowPossible, View<IntVal>, Decision<bool>>::post(
				&mut slv,
				[-x, -y],
				-4,
				a.into(),
			);
			IntLinearLessEqImpBounds::<OverflowPossible, View<IntVal>, Decision<bool>>::post(
				&mut slv,
				[-y, -z],
				-4,
				a.into(),
			);
			let objective = || IntLinearExp::from(x) + y + z;

			// The optimal value under the assumption `a` depends on `a` only.
			let mut core = None;
			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.assuming([a.into(), b.into()])
				.on_failure(|checker| core = Some((checker.fail(a.into()), checker.fail(b.into()))))
				.minimize(objective());
			assert_eq!(result, (Status::Complete, Some(4)), "{strategy:?}");
			assert_eq!(core, Some((true, false)), "{strategy:?}");

			// The bounds found under the assumption do not restrict later
			// searches.
			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.minimize(objective());
			assert_eq!(result, (Status::Complete, Some(0)), "{strategy:?}");

			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.maximize(objective());
			assert_eq!(result, (Status::Complete, Some(15)), "{strategy:?}");

			// A different strategy can continue on the same solver.
			for other in STRATEGIES {
				let result = slv
					.solve()
					.optimization_strategy(other)
					.assuming([a.into()])
					.minimize(objective());
				assert_eq!(
					result,
					(Status::Complete, Some(4)),
					"{strategy:?}, {other:?}"
				);
			}
		}
	}

	#[test]
	fn optimization_uses_root_bounds_after_search() {
		for strategy in STRATEGIES {
			let mut slv: Solver = Solver::default();
			let x = slv.new_int_decision(0..=5).view();
			// The search ends in a solution, in which `x` is fixed to 5.
			let result = slv.solve().optimization_strategy(strategy).maximize(x);
			assert_eq!(result, (Status::Complete, Some(5)), "{strategy:?}");
			let result = slv.solve().optimization_strategy(strategy).minimize(x);
			assert_eq!(result, (Status::Complete, Some(0)), "{strategy:?}");
		}
	}

	#[test]
	fn optimization_with_false_assumption_is_unsatisfiable() {
		for strategy in STRATEGIES {
			let mut slv: Solver = Solver::default();
			let x = slv.new_int_decision(0..=5).view();
			let y = slv.new_int_decision(0..=5).view();
			let mut failed = false;
			let result = slv
				.solve()
				.optimization_strategy(strategy)
				.assuming([false.into()])
				.on_failure(|checker| failed = checker.fail(false.into()))
				.minimize(IntLinearExp::from(x) + y);
			assert_eq!(result, (Status::Unsatisfiable, None), "{strategy:?}");
			assert!(failed, "{strategy:?}");
		}
	}

	/// The empty clause is unconditionally unsatisfiable, reported as an
	/// unconditional nogood.
	#[test]
	fn test_add_clause_empty_is_unconditional() {
		let mut slv: Solver = Solver::default();
		let nogood = slv
			.add_clause(std::iter::empty::<View<bool>>())
			.unwrap_err();
		assert!(nogood.is_unconditional());
		assert_eq!(nogood.len(), 0);
	}

	/// A propagator that gains a decision after it was posted is only advised
	/// of that decision once its subscriptions have been refreshed.
	#[test]
	fn test_solver_acquired_decision_subscription() {
		let (mut slv, x, prop, advised) = growing_solver();
		assert_eq!(slv.num_subscribers(x), 0);

		grow(&mut slv, prop, x);
		assert_eq!(slv.num_subscribers(x), 0);

		slv.update_initialization(prop);
		assert_eq!(slv.num_subscribers(x), 1);

		let _ = slv.solve().satisfy();
		assert!(*advised.borrow() > 0);
	}

	/// A propagator that has not refreshed its subscriptions is never advised
	/// of the decisions it acquired.
	#[test]
	fn test_solver_acquired_decision_without_update() {
		let (mut slv, x, prop, advised) = growing_solver();
		grow(&mut slv, prop, x);

		let _ = slv.solve().satisfy();
		assert_eq!(*advised.borrow(), 0);
	}

	/// A propagator that cancels its subscriptions is no longer advised.
	#[test]
	fn test_solver_cancelled_subscription() {
		let (mut slv, x, prop, advised) = growing_solver();
		grow(&mut slv, prop, x);
		slv.update_initialization(prop);
		assert_eq!(slv.num_subscribers(x), 1);

		slv.propagator_mut::<GrowingPropagator>(prop)
			.expect("propagator is a GrowingPropagator")
			.cancel = true;
		slv.update_initialization(prop);
		assert_eq!(slv.num_subscribers(x), 0);

		let _ = slv.solve().satisfy();
		assert_eq!(*advised.borrow(), 0);
	}

	/// Two propagators that share one object must still share one object after
	/// the solver is cloned, and it must be a copy rather than the original.
	#[test]
	fn test_solver_clone_shares_one_copy_of_shared_state() {
		let mut slv: Solver = Solver::default();
		let advised = Rc::new(RefCell::new(0));
		let props: Vec<PropagatorId> = (0..2)
			.map(|_| {
				slv.add_propagator(
					Box::new(GrowingPropagator {
						decisions: Vec::new(),
						subscribed: 0,
						cancel: false,
						advised: Rc::clone(&advised),
					}),
					false,
				)
			})
			.collect();

		let mut copy = slv.clone();
		let first = Rc::clone(
			&copy
				.propagator_mut::<GrowingPropagator>(props[0])
				.expect("propagator is a GrowingPropagator")
				.advised,
		);
		let second = Rc::clone(
			&copy
				.propagator_mut::<GrowingPropagator>(props[1])
				.expect("propagator is a GrowingPropagator")
				.advised,
		);

		assert!(Rc::ptr_eq(&first, &second));
		assert!(!Rc::ptr_eq(&first, &advised));

		*first.borrow_mut() = 7;
		assert_eq!(*advised.borrow(), 0);
		assert_eq!(*second.borrow(), 7);
	}

	impl Propagator<Engine> for GrowingPropagator {
		fn advise_of_int_change(
			&mut self,
			_context: &mut <Engine as ReasoningEngine>::NotificationContext<'_>,
			_data: u64,
			_event: IntEvent,
		) -> bool {
			*self.advised.borrow_mut() += 1;
			false
		}

		fn initialize(
			&mut self,
			_context: &mut <Engine as ReasoningEngine>::InitializationContext<'_>,
		) {
			// All subscriptions are made in `update_initialization`, which the
			// code that grows this propagator is expected to trigger.
		}

		fn propagate(
			&mut self,
			_context: &mut <Engine as ReasoningEngine>::PropagationContext<'_>,
		) -> Result<(), <Engine as ReasoningEngine>::Conflict> {
			Ok(())
		}

		fn update_initialization(
			&mut self,
			context: &mut <Engine as ReasoningEngine>::InitializationContext<'_>,
		) {
			if self.cancel {
				for (i, dec) in self.decisions.iter().enumerate().take(self.subscribed) {
					dec.cancel_advise_when(context, IntPropCond::Bounds, i as u64);
				}
				self.subscribed = 0;
				self.cancel = false;
				return;
			}
			for (i, dec) in self.decisions.iter().enumerate().skip(self.subscribed) {
				dec.advise_when(context, IntPropCond::Bounds, i as u64);
			}
			self.subscribed = self.decisions.len();
		}
	}

	impl LinearCase {
		/// Compute the least and greatest objective value over all solutions by
		/// enumeration.
		fn brute_force(&self) -> Option<(IntVal, IntVal)> {
			let mut best: Option<(IntVal, IntVal)> = None;
			let mut vals = vec![0; self.decisions];
			loop {
				let dot = |coeffs: &[IntVal]| -> IntVal {
					coeffs.iter().zip(&vals).map(|(c, v)| c * v).sum()
				};
				if self.constraints.iter().all(|(c, rhs)| dot(c) >= *rhs) {
					let obj = dot(self.objective) + self.offset;
					best = Some(best.map_or((obj, obj), |(lo, hi)| (lo.min(obj), hi.max(obj))));
				}
				let Some(i) = vals.iter().position(|&v| v < self.max) else {
					return best;
				};
				vals[..i].fill(0);
				vals[i] += 1;
			}
		}

		/// Create a solver for the problem, and return it with its objective.
		fn build(&self) -> (Solver, IntLinearExp<View<IntVal>>) {
			let mut slv: Solver = Solver::default();
			let decisions: Vec<View<IntVal>> = (0..self.decisions)
				.map(|_| slv.new_int_decision(0..=self.max).view())
				.collect();
			for (coeffs, rhs) in self.constraints {
				let terms: Vec<View<IntVal>> = decisions
					.iter()
					.zip(*coeffs)
					.filter(|&(_, &c)| c != 0)
					.map(|(&d, &c)| d * NonZero::new(-c).unwrap())
					.collect();
				IntLinearLessEqBounds::post(&mut slv, terms, -rhs);
			}
			let mut objective = IntLinearExp::from(self.offset);
			for (&d, &c) in decisions.iter().zip(self.objective) {
				objective += IntLinearExp::from(d) * c;
			}
			(slv, objective)
		}
	}
}
