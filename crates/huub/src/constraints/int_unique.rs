//! Structure and algorithms for the integer unique constraint, which
//! enforces that a list of integer variables each take a different value.
//!
//! This module exposes the [`IntUnique`] model constraint together with the
//! three propagator strengths it can be lowered to: [`IntUniqueValue`] (value
//! consistency), [`IntUniqueBounds`] (bounds consistency), and
//! [`IntUniqueDomain`] (domain consistency). Each propagator lives in a
//! private submodule with its dedicated helpers; the propagator types
//! themselves are re-exported here.

mod bounds;
mod domain;
mod value;

use itertools::{Either, Itertools};
use rangelist::IntervalIterator;
use tracing::warn;

pub use crate::constraints::int_unique::{
	bounds::IntUniqueBounds, domain::IntUniqueDomain, value::IntUniqueValue,
};
use crate::{
	DeepClone, IntVal,
	actions::{IntAnalyzeActions, IntEvent, IntInspectionActions, ReasoningEngine},
	constraints::{
		Conflict, Constraint, IntModelActions, IntSolverActions, Propagator, SimplificationStatus,
		meta_implied::{Implied, ImpliedConstraint, refute},
	},
	lower::{LoweringContext, LoweringError},
	model::{SimplificationContext, View},
};

/// Representation of the integer `unique` constraint within a model.
///
/// This constraint enforces that all the given integer decisions take different
/// values.
///
/// A clone is a new constraint on the same decisions, with the same
/// configuration, but without the state of its propagators. The value
/// consistent propagator records events in its advisors, which must not be
/// copied into a constraint that is posted anew (e.g., by [`Implied`] when its
/// implication becomes `true`). [`DeepClone`] copies the state.
#[derive(Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntUnique {
	/// Instance of the [`IntUniqueBounds`] propagator.
	pub(crate) bounds_prop: IntUniqueBounds<View<IntVal>>,
	/// Instance of the [`IntUniqueValue`] propagator.
	pub(crate) value_prop: IntUniqueValue<View<IntVal>>,
	/// Whether to enable the bounds consistent propagator.
	///
	/// Defaults to `true`.
	pub(crate) bounds_propagation: Option<bool>,
	/// Whether to enable the value consistent propagator.
	///
	/// Defaults to `false`.
	pub(crate) value_propagation: Option<bool>,
	/// Whether to enable the domain consistent propagator.
	///
	/// Defaults to `false`.
	pub(crate) domain_propagation: Option<bool>,
}

impl IntUnique {
	/// Returns whether a bounds consistent propagator will be posted when
	/// creating a [`Solver`](crate::solver::Solver) object.
	pub fn bounds_propagation(&self) -> bool {
		self.bounds_propagation.unwrap_or(true)
	}

	/// Returns whether a domain consistent propagator will be posted when
	/// creating a [`Solver`](crate::solver::Solver) object.
	pub fn domain_propagation(&self) -> bool {
		self.domain_propagation.unwrap_or(false)
	}

	/// Returns whether a value consistent propagator will be posted when
	/// creating a [`Solver`](crate::solver::Solver) object.
	pub fn value_propagation(&self) -> bool {
		self.value_propagation.unwrap_or(false)
	}
}

impl Clone for IntUnique {
	fn clone(&self) -> Self {
		let vars = self.bounds_prop.vars.clone();
		IntUnique {
			bounds_prop: IntUniqueBounds::new(vars.clone()),
			value_prop: IntUniqueValue::new(vars),
			bounds_propagation: self.bounds_propagation,
			value_propagation: self.value_propagation,
			domain_propagation: self.domain_propagation,
		}
	}
}

impl<E> Constraint<E> for IntUnique
where
	E: ReasoningEngine,
	View<IntVal>: IntModelActions<E>,
{
	fn analyze(&self, ctx: &mut E::InitializationContext<'_>) {
		// The direct encoding is only used by the value- and domain-consistency
		// propagators.
		if !(self.value_propagation() || self.domain_propagation()) {
			return;
		}

		// The eager value encoding pays off when the decisions jointly range
		// over few values relative to their number. Use the cardinality of
		// the union of all the decision variable domains.
		let dcns = &self.bounds_prop.vars;
		let tight = dcns
			.iter()
			.map(|d| d.domain(ctx))
			.reduce(|u, dom| u.union(&dom))
			.and_then(|u| u.card())
			.is_some_and(|card| card <= dcns.len() * 100 / 80);
		if tight {
			for d in dcns {
				d.request_direct_eager(ctx);
			}
		}
	}

	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		self.propagate(ctx)?;
		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let (vals, vars): (Vec<_>, Vec<_>) = self.bounds_prop.vars.iter().partition_map(|&var| {
			let var = slv.solver_view(var);
			if let Some(val) = var.val(slv) {
				Either::Left(val)
			} else {
				Either::Right(var)
			}
		});
		// Propagation should have detected any duplicate fixed values and
		// removed them from the domains of other decision variables.
		debug_assert!(vals.iter().all_unique());
		debug_assert!(
			vals.iter()
				.all(|&val| vars.iter().all(|var| !var.in_domain(slv, val)))
		);

		// If the number of non-fixed decision variables is less than or equal
		// to 1, there is no need to post any propagators.
		if vars.len() <= 1 {
			return Ok(());
		}

		let value_propagation = self.value_propagation();
		if value_propagation {
			IntUniqueValue::post(slv, vars.clone());
		}
		let domain_propagation = self.domain_propagation();
		let mut bounds_propagation = self.bounds_propagation();
		if !value_propagation && !bounds_propagation && !domain_propagation {
			warn!(
				"all propagation algorithms are disabled for `int_unique` constraint, override with bounds propagation to ensure consistency"
			);
			bounds_propagation = true;
		}
		if bounds_propagation {
			// The bounds consistent propagator sees only the bounds of the
			// decisions, not the holes that the removal of the fixed values
			// left behind, so the fixed values within the remaining range are
			// added back to restore the Hall intervals they are part of.
			let min = vars.iter().map(|var| var.min(slv)).min().unwrap();
			let max = vars.iter().map(|var| var.max(slv)).max().unwrap();
			let bounds_dcns: Vec<_> = vars
				.iter()
				.copied()
				.chain(
					vals.iter()
						.copied()
						.filter(|val| (min..=max).contains(val))
						.map(Into::into),
				)
				.collect();
			IntUniqueBounds::post(slv, bounds_dcns);
		}
		if domain_propagation {
			IntUniqueDomain::post(slv, vars);
		}
		Ok(())
	}
}

impl ImpliedConstraint for IntUnique {
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: View<bool>,
	) -> Result<SimplificationStatus, Conflict<View<bool>>> {
		let vars = &self.bounds_prop.vars;
		if !vars.iter().all_unique() {
			return refute(ctx, implication);
		}
		let fixed = vars.iter().filter_map(|v| v.val(ctx)).collect_vec();
		if !fixed.iter().all_unique() {
			return refute(ctx, implication);
		}
		Ok(if fixed.len() == vars.len() {
			SimplificationStatus::Subsumed
		} else {
			SimplificationStatus::NoFixpoint
		})
	}

	fn to_solver(
		&self,
		slv: &mut LoweringContext<'_>,
		implication: View<bool>,
	) -> Result<(), LoweringError> {
		let implication = slv.solver_view(implication);
		// Only the bounds consistent propagator is used. The value and domain
		// consistent propagators record events in their advisors, which
		// [`Implied`] does not support.
		let vars = self
			.bounds_prop
			.vars
			.iter()
			.map(|&v| slv.solver_view(v))
			.collect_vec();
		if vars.len() <= 1 {
			return Ok(());
		}
		Implied::post(slv, implication, IntUniqueBounds::new(vars));
		Ok(())
	}
}

impl<E> Propagator<E> for IntUnique
where
	E: ReasoningEngine,
	View<IntVal>: IntSolverActions<E>,
{
	fn advise_of_backtrack(&mut self, ctx: &mut E::NotificationContext<'_>) {
		self.value_prop.advise_of_backtrack(ctx);
	}

	fn advise_of_int_change(
		&mut self,
		ctx: &mut E::NotificationContext<'_>,
		data: u64,
		event: IntEvent,
	) -> bool {
		match event {
			IntEvent::Fixed => self.value_prop.advise_of_int_change(ctx, data, event),
			IntEvent::Bounds => self.bounds_prop.advise_of_int_change(ctx, data, event),
			_ => unreachable!("IntUnique should only be advised of Fixed and Bounds events"),
		}
	}

	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		self.value_prop.initialize(ctx);
		self.bounds_prop.initialize(ctx);
	}

	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		if self.value_prop.has_pending_actions() {
			self.value_prop.propagate(ctx)?;
		}
		self.bounds_prop.propagate(ctx)
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use itertools::Itertools;
	use tracing_test::traced_test;

	use crate::{IntSet, model::Model, tests::assert_implied_constraint};

	#[test]
	#[traced_test]
	fn test_gapped_domain_regression() {
		let mut prb = Model::default();
		let prev: Vec<_> = [
			IntSet::from_iter([15..=15, 20..=20]),
			(20..=20).into(),
			IntSet::from_iter([15..=15, 20..=20]),
		]
		.into_iter()
		.map(|domain| prb.new_int_decision(domain))
		.collect();

		assert!(prb.unique(prev.iter().copied()).post().is_err());
	}

	#[test]
	fn test_implied_unique() {
		assert_implied_constraint(
			&[0..=2, 1..=3, 0..=3],
			|prb, r, x| prb.unique(x.iter().copied()).implied_by(r).post(),
			|x| x.iter().all_unique(),
		);
		// The propagation options do not disable the implied constraint.
		for (bounds, value, domain) in [(false, true, false), (false, false, true)] {
			assert_implied_constraint(
				&[0..=2, 1..=3, 0..=3],
				|prb, r, x| {
					prb.unique(x.iter().copied())
						.bounds_propagation(bounds)
						.value_propagation(value)
						.domain_propagation(domain)
						.implied_by(r)
						.post()
				},
				|x| x.iter().all_unique(),
			);
		}
		// More decisions than values, and a decision that is fixed.
		assert_implied_constraint(
			&[0..=1, 0..=1, 0..=1, 1..=1],
			|prb, r, x| prb.unique(x.iter().copied()).implied_by(r).post(),
			|x| x.iter().all_unique(),
		);
		// A repeated decision, and a constant view.
		assert_implied_constraint(
			&[0..=2, 0..=2],
			|prb, r, x| prb.unique([x[0], x[1], x[0]]).implied_by(r).post(),
			|_| false,
		);
		assert_implied_constraint(
			&[0..=2, 0..=2],
			|prb, r, x| prb.unique([x[0], 1.into(), x[1]]).implied_by(r).post(),
			|x| [x[0], 1, x[1]].iter().all_unique(),
		);
	}

	#[test]
	fn test_implied_unique_fixed_implication() {
		// The implication is fixed to `true` during simplification, after the
		// constraint is initialized with a fixed decision.
		for value_propagation in [false, true] {
			let mut prb = Model::default();
			let x = prb.new_int_decisions(3, 0..=2);
			let r = prb.new_bool_decision();
			prb.unique(x.clone())
				.value_propagation(value_propagation)
				.implied_by(r)
				.post()
				.unwrap();
			prb.linear(x[0]).eq(1).post().unwrap();
			prb.proposition(r).post().unwrap();
			prb.expect_solutions(
				&x,
				expect![[r#"
    1, 0, 2
    1, 2, 0"#]],
			);
		}
	}

	/// The bounds consistent propagator keeps the decisions that were fixed
	/// during simplification, so it must handle the constant views that those
	/// decisions lower to.
	#[test]
	#[traced_test]
	fn test_lowering_gapped_fixed_sound() {
		use itertools::Itertools;

		use crate::solver::Solver;

		let mut prb = Model::default();
		let vars: Vec<_> = [
			IntSet::from_iter([1..=2, 4..=6]),
			IntSet::from_iter([1..=1, 3..=4, 6..=6]),
			IntSet::from_iter([2..=2, 5..=5]),
			IntSet::from_iter([3..=3, 5..=5]),
			IntSet::from(3..=6),
			(2..=2).into(),
		]
		.into_iter()
		.map(|domain| prb.new_int_decision(domain))
		.collect();
		prb.unique(vars.iter().copied())
			.post()
			.expect("post failed");

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().expect("to_solver failed");
		let views: Vec<_> = vars.iter().map(|&v| map.get(&mut slv, v)).collect();
		slv.assert_all_solutions(&views, |sol| sol.iter().all_unique());
	}
}
