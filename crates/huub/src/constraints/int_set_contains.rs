//! Structures and algorithms for the integer in set constraint, which enforces
//! that an integer decision variable is assigned to a member of a given set
//! if-and-only-if a given Boolean decision variable is assigned to `true`.

use pindakaas::constraint::propositional_logic::Formula;
use rangelist::IntervalIterator;

use crate::{
	DeepClone, IntSet, IntVal,
	actions::{
		BoolInitActions, BoolInspectionActions, BoolPropagationActions, BoolSimplificationActions,
		IntInitActions, IntInspectionActions, IntPropCond, IntSimplificationActions, ReasonActions,
		ReasoningEngine, SimplificationActions,
	},
	constraints::{
		BoolModelActions, BoolSolverActions, Conflict, Constraint, IntModelActions,
		IntSolverActions, NO_REASON, Propagator, SimplificationStatus,
		meta_implied::{ImpliedConstraint, refute},
	},
	lower::{LoweringContext, LoweringError},
	model::{
		Model, SimplificationContext, expressions::proposition::PropositionConstraint, view::View,
	},
};

/// Representation of the integer `contains` constraint within a model.
///
/// This constraint enforces that the given Boolean variable takes the value
/// `true` if-and-only-if an integer variable is in a given set.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntSetContainsReif {
	/// The integer decision variable monitored.
	pub(crate) var: View<IntVal>,
	/// The set of considered values for the integer decision variable.
	#[deepclone(clone)]
	pub(crate) set: IntSet,
	/// The Boolean variable that indicates if the integer decision variable is
	/// in the set.
	pub(crate) reif: View<bool>,
}

impl IntSetContainsReif {
	/// The propositional logic formula that is equivalent to the constraint,
	/// in terms of the literals of `var`.
	fn formula(&self) -> Formula<View<bool>> {
		let membership = if self.set.iter().len() == 1 {
			let lb = *self.set.min().unwrap();
			let ub = *self.set.max().unwrap();
			Formula::And(vec![self.var.geq(lb).into(), self.var.leq(ub).into()])
		} else {
			Formula::Or(
				self.set
					.iter()
					.flatten()
					.map(|v| self.var.eq(v).into())
					.collect(),
			)
		};
		Formula::Equiv(vec![membership, self.reif.into()])
	}
}

impl<E> Constraint<E> for IntSetContainsReif
where
	E: ReasoningEngine,
	for<'a> E::PropagationContext<'a>: SimplificationActions<Target = E>,
	View<IntVal>: IntModelActions<E>,
	View<bool>: BoolModelActions<E>,
{
	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		// Check whether `reif` is set, then just enforce the domain.
		match self.reif.val(ctx) {
			Some(true) => {
				self.var.restrict_domain(ctx, &self.set, |_, reason| {
					let atom: E::Atom = self.reif.into();
					reason.push(atom);
				})?;
				return Ok(SimplificationStatus::Subsumed);
			}
			Some(false) => {
				self.var.exclude(ctx, &self.set, |_, reason| {
					let atom: E::Atom = (!self.reif).into();
					reason.push(atom);
				})?;
				return Ok(SimplificationStatus::Subsumed);
			}
			None => {}
		}
		// Compute the overlap between the set and the domain of `var`.
		let domain = self.var.domain(ctx);
		self.set = self.set.intersect(&domain);
		// If the intersection is empty, then `reif` must be false.
		if self.set.is_empty() {
			self.reif.fix(ctx, false, |_, reason| {
				reason.extend(
					self.set
						.iter()
						.flatten()
						.map(|v| -> E::Atom { self.var.ne(v).into() }),
				);
			})?;
			return Ok(SimplificationStatus::Subsumed);
		}
		// If `set` is a superset of domain, then it is known that `reif` is
		// true. (After intersection, we can just check equality)
		if domain == self.set {
			self.reif.require(ctx, NO_REASON)?;
			return Ok(SimplificationStatus::Subsumed);
		}
		// Otherwise, we check whether we can rewrite the constraint into a
		// simpler form.
		if self.set.iter().len() == 1 {
			let lb = self.set.min().unwrap();
			let ub = self.set.max().unwrap();
			if lb == ub {
				self.reif.unify(ctx, self.var.eq(*lb))?;
				return Ok(SimplificationStatus::Subsumed);
			}
			if lb == domain.min().unwrap() {
				self.reif.unify(ctx, self.var.leq(*ub))?;
				return Ok(SimplificationStatus::Subsumed);
			}
			if ub == domain.max().unwrap() {
				self.reif.unify(ctx, self.var.geq(*lb))?;
				return Ok(SimplificationStatus::Subsumed);
			}
		}
		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		<PropositionConstraint as Constraint<E>>::to_solver(
			&PropositionConstraint(self.formula()),
			slv,
		)
	}
}

impl ImpliedConstraint for IntSetContainsReif {
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: View<bool>,
	) -> Result<SimplificationStatus, Conflict<View<bool>>> {
		// Values outside of the domain of `var` cannot be taken, so they are
		// removed from the set. The domain of `var` is not changed, because the
		// constraint is not enforced if the implication is `false`.
		let domain = self.var.domain(ctx);
		self.set = self.set.intersect(&domain);
		let member = if self.set.is_empty() {
			false
		} else if domain == self.set {
			true
		} else {
			return Ok(SimplificationStatus::NoFixpoint);
		};
		// The membership is known, so the constraint is `implication ->
		// (reif = member)`.
		let reif = if member { self.reif } else { !self.reif };
		match reif.val(ctx) {
			Some(true) => Ok(SimplificationStatus::Subsumed),
			Some(false) => refute(ctx, implication),
			None => {
				let _ = ctx.post_constraint(PropositionConstraint(Formula::Or(vec![
					(!implication).into(),
					reif.into(),
				])));
				Ok(SimplificationStatus::Subsumed)
			}
		}
	}

	fn to_solver(
		&self,
		slv: &mut LoweringContext<'_>,
		implication: View<bool>,
	) -> Result<(), LoweringError> {
		let formula = Formula::Implies(Box::new(implication.into()), Box::new(self.formula()));
		<PropositionConstraint as Constraint<Model>>::to_solver(
			&PropositionConstraint(formula),
			slv,
		)
	}
}

impl<E> Propagator<E> for IntSetContainsReif
where
	E: ReasoningEngine,
	View<IntVal>: IntSolverActions<E>,
	View<bool>: BoolSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		self.var.enqueue_when(ctx, IntPropCond::Domain);
		self.reif.enqueue_when_fixed(ctx);
	}

	fn propagate(&mut self, _: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		unreachable!()
	}
}

#[cfg(test)]
mod tests {
	use crate::{IntSet, IntVal, tests::assert_implied_constraint};

	#[test]
	#[expect(
		clippy::single_range_in_vec_init,
		reason = "the arrays are lists of domains or sets, some with one element"
	)]
	fn test_implied_contains() {
		// The sets are one interval, several intervals, disjoint from the
		// domain, and a superset of the domain.
		let sets: [&[_]; 4] = [&[1..=3], &[-2..=-2, 0..=1, 3..=3], &[5..=6], &[-5..=5]];
		for set in sets {
			let collection: IntSet = set.iter().cloned().collect();
			let member = |v: IntVal| set.iter().any(|r| r.contains(&v));
			assert_implied_constraint(
				&[-3..=3, 0..=1],
				|prb, r, x| {
					prb.contains(collection.clone())
						.member(x[0])
						.result(x[1].eq(1))
						.implied_by(r)
						.post()
				},
				|x| member(x[0]) == (x[1] == 1),
			);
			for result in [true, false] {
				assert_implied_constraint(
					&[-3..=3],
					|prb, r, x| {
						prb.contains(collection.clone())
							.member(x[0])
							.result(result)
							.implied_by(r)
							.post()
					},
					|x| member(x[0]) == result,
				);
			}
			// The result is the implication, or its negation.
			for negate in [false, true] {
				assert_implied_constraint(
					&[-3..=3],
					|prb, r, x| {
						prb.contains(collection.clone())
							.member(x[0])
							.result(if negate { !r } else { r })
							.implied_by(r)
							.post()
					},
					|x| member(x[0]) != negate,
				);
			}
		}
	}
}
