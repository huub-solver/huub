//! Structures and algorithms for the integer times constraint, which enforces
//! that the product of two integer variables is equal to a third integer
//! variable.

use std::{marker::PhantomData, num::NonZero, ops::Mul};

use itertools::{Itertools, MinMaxResult, iproduct};

use crate::{
	DeepClone, IntVal,
	actions::{
		InitActions, IntInspectionActions, IntPropCond, IntSimplificationActions, PostingActions,
		ReasoningContext, ReasoningEngine,
	},
	constraints::{
		Conflict, Constraint, IntModelActions, IntSolverActions, Propagator, SimplificationStatus,
		int_linear::IntLinear,
		meta_implied::{Implied, ImpliedConstraint, ImpliedPropagator, refute},
		reason_ty,
	},
	helpers::{
		div_ceil, div_floor,
		overflow::{OverflowImpossible, OverflowMode, OverflowPossible},
	},
	lower::{LoweringContext, LoweringError},
	model::{SimplificationContext, View},
	solver::{engine::Engine, queue::PriorityLevel},
};

/// This propagator enforces that the product of the two integer decision
/// variables is equal to a third, i.e.`x * y = z`.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntMulBounds<OM: OverflowMode, I1, I2, I3> {
	/// First factor variable
	pub(crate) factor1: I1,
	/// Second factor variable
	pub(crate) factor2: I2,
	/// Product variable
	pub(crate) product: I3,
	/// Overflow mode
	pub(crate) overflow_mode: PhantomData<OM>,
}

impl<OM, I1, I2, I3> IntMulBounds<OM, I1, I2, I3>
where
	OM: OverflowMode,
{
	/// Internal multiplication function that if `OVERFLOW` is `true`, it will
	/// saturate the result when it overflows.
	fn mul(x: IntVal, y: IntVal) -> IntVal {
		if OM::HANDLE_OVERFLOW {
			x.saturating_mul(y)
		} else {
			x * y
		}
	}
}

impl<I1, I2, I3> IntMulBounds<OverflowPossible, I1, I2, I3> {
	/// Returns whether given the bounds of the factors, the result can
	/// overflow.
	///
	/// If this method returns `true`, then the propagator used should have
	/// `OVERFLOW` set to `true`.
	pub(crate) fn can_overflow<E>(ctx: &E, f1: &I1, f2: &I2) -> bool
	where
		E: ReasoningContext + ?Sized,
		I1: IntInspectionActions<E>,
		I2: IntInspectionActions<E>,
	{
		let (f1_lb, f1_ub) = f1.bounds(ctx);
		let (f2_lb, f2_ub) = f2.bounds(ctx);
		iproduct!([f1_lb, f1_ub], [f2_lb, f2_ub]).any(|(f1, f2)| f1.checked_mul(f2).is_none())
	}

	/// Create a new [`IntMulBounds`] propagator and post it in the solver.
	pub fn post<E>(solver: &mut E, factor1: I1, factor2: I2, product: I3)
	where
		E: PostingActions + ?Sized,
		I1: IntInspectionActions<E> + IntSolverActions<Engine>,
		I2: IntInspectionActions<E> + IntSolverActions<Engine>,
		I3: IntSolverActions<Engine>,
	{
		if Self::can_overflow(solver, &factor1, &factor2) {
			solver.add_propagator(Box::new(IntMulBounds::<OverflowPossible, _, _, _> {
				factor1,
				factor2,
				product,
				overflow_mode: PhantomData,
			}));
		} else {
			solver.add_propagator(Box::new(IntMulBounds::<OverflowImpossible, _, _, _> {
				factor1,
				factor2,
				product,
				overflow_mode: PhantomData,
			}));
		}
	}
}

impl<OM, E, I1, I2, I3> Constraint<E> for IntMulBounds<OM, I1, I2, I3>
where
	E: ReasoningEngine,
	I1: IntModelActions<E> + Mul<IntVal, Output = View<IntVal>>,
	I2: IntModelActions<E> + Mul<IntVal, Output = View<IntVal>>,
	I3: IntModelActions<E>,
	View<IntVal>: IntModelActions<E>,
	OM: OverflowMode,
{
	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		self.propagate(ctx)?;
		if let Some(f1) = self.factor1.val(ctx) {
			(self.factor2.clone() * f1).unify(ctx, self.product.clone())?;
			return Ok(SimplificationStatus::Subsumed);
		}
		if let Some(f2) = self.factor2.val(ctx) {
			(self.factor1.clone() * f2).unify(ctx, self.product.clone())?;
			return Ok(SimplificationStatus::Subsumed);
		}
		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, ctx: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let f1 = ctx.solver_view(self.factor1.clone().into());
		let f2 = ctx.solver_view(self.factor2.clone().into());
		let p = ctx.solver_view(self.product.clone().into());
		IntMulBounds::post(ctx, f1, f2, p);
		Ok(())
	}
}

impl<OM: OverflowMode> ImpliedConstraint
	for IntMulBounds<OM, View<IntVal>, View<IntVal>, View<IntVal>>
{
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: View<bool>,
	) -> Result<SimplificationStatus, Conflict<View<bool>>> {
		let IntMulBounds {
			factor1,
			factor2,
			product,
			..
		} = *self;
		let rewritten = match (factor1.val(ctx), factor2.val(ctx), product.val(ctx)) {
			(Some(f1), Some(f2), Some(p)) => {
				return if f1.checked_mul(f2) == Some(p) {
					Ok(SimplificationStatus::Subsumed)
				} else {
					refute(ctx, implication)
				};
			}
			(Some(f1), _, _) => {
				IntLinear::post_implied_eq(ctx, &[(factor2, f1), (product, -1)], 0, implication)
			}
			(_, Some(f2), _) => {
				IntLinear::post_implied_eq(ctx, &[(factor1, f2), (product, -1)], 0, implication)
			}
			_ => false,
		};
		Ok(if rewritten {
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
		let IntMulBounds {
			factor1,
			factor2,
			product,
			..
		} = *self;
		let propagator = IntMulBounds::<OM, _, _, _> {
			factor1: slv.solver_view(factor1),
			factor2: slv.solver_view(factor2),
			product: slv.solver_view(product),
			overflow_mode: PhantomData,
		};
		Implied::post(slv, implication, propagator);
		Ok(())
	}
}

impl<OM: OverflowMode, I1, I2, I3> ImpliedPropagator for IntMulBounds<OM, I1, I2, I3> {
	// The propagator can rely on its own changes, which only speculative check
	// mode allows.
	const SPECULATE: bool = true;
}

impl<OM, E, I1, I2, I3> Propagator<E> for IntMulBounds<OM, I1, I2, I3>
where
	E: ReasoningEngine,
	I1: IntSolverActions<E>,
	I2: IntSolverActions<E>,
	I3: IntSolverActions<E>,
	OM: OverflowMode,
{
	fn initialize(&mut self, ctx: &mut <E as ReasoningEngine>::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Highest);
		self.factor1.enqueue_when(ctx, IntPropCond::Bounds);
		self.factor2.enqueue_when(ctx, IntPropCond::Bounds);
		self.product.enqueue_when(ctx, IntPropCond::Bounds);
	}

	#[tracing::instrument(
		name = "int_mul_bounds",
		target = "solver",
		level = "trace",
		skip(self, ctx)
	)]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		let (f1_min, f1_max) = self.factor1.bounds(ctx);
		let (f2_min, f2_max) = self.factor2.bounds(ctx);
		let (pr_min, pr_max) = self.product.bounds(ctx);

		// TODO: Filter possibilities based on whether variables can be both
		// positive and negative.

		// Calculate possible bounds for the product
		let minmax = iproduct!([f1_min, f1_max], [f2_min, f2_max])
			.map(|(a, b)| Self::mul(a, b))
			.minmax();
		let (min, max) = match minmax {
			MinMaxResult::NoElements => unreachable!(),
			MinMaxResult::OneElement(b) => (b, b),
			MinMaxResult::MinMax(min, max) => (min, max),
		};

		let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
			reason.extend([
				self.factor1.min_lit(ctx),
				self.factor1.max_lit(ctx),
				self.factor2.min_lit(ctx),
				self.factor2.max_lit(ctx),
			]);
		});
		// z >= x * y
		self.product.tighten_min(ctx, min, reason)?;
		// z <= x * y
		self.product.tighten_max(ctx, max, reason)?;

		// Propagate the bounds of the first factor if the second factor is
		// known positive or known negative.
		if f2_min > 0 || f2_max < 0 {
			let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
				reason.extend([
					self.product.min_lit(ctx),
					self.product.max_lit(ctx),
					self.factor2.min_lit(ctx),
					self.factor2.max_lit(ctx),
				]);
			});
			// factor1 >= product / factor2
			let min = iproduct!([pr_min, pr_max], [f2_min, f2_max])
				.map(|(pr, f2)| div_ceil(pr, NonZero::new(f2).unwrap()))
				.min()
				.unwrap();
			self.factor1.tighten_min(ctx, min, reason)?;
			// factor1 <= product / factor2
			let max = iproduct!([pr_min, pr_max], [f2_min, f2_max])
				.map(|(pr, f2)| div_floor(pr, NonZero::new(f2).unwrap()))
				.max()
				.unwrap();
			self.factor1.tighten_max(ctx, max, reason)?;
		}

		// Propagate the bounds of the second factor if the first factor is
		// known positive or known negative.
		if f1_min > 0 || f1_max < 0 {
			let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
				reason.extend([
					self.product.min_lit(ctx),
					self.product.max_lit(ctx),
					self.factor1.min_lit(ctx),
					self.factor1.max_lit(ctx),
				]);
			});
			// factor2 >= product / factor1
			let min = iproduct!([pr_min, pr_max], [f1_min, f1_max])
				.map(|(pr, f1)| div_ceil(pr, NonZero::new(f1).unwrap()))
				.min()
				.unwrap();
			self.factor2.tighten_min(ctx, min, reason)?;
			// factor2 <= product / factor1
			let max = iproduct!([pr_min, pr_max], [f1_min, f1_max])
				.map(|(pr, f1)| div_floor(pr, NonZero::new(f1).unwrap()))
				.max()
				.unwrap();
			self.factor2.tighten_max(ctx, max, reason)?;
		}
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use tracing_test::traced_test;

	use crate::{
		IntVal,
		constraints::int_mul::IntMulBounds,
		model::Model,
		solver::{LiteralStrategy, Solver},
		tests::assert_implied_constraint,
	};

	#[test]
	#[traced_test]
	fn overflow_intermediate_sat() {
		let mut slv = Solver::default();
		let a = slv.new_int_decision(IntVal::MIN..=IntVal::MAX).view();
		let b = slv.new_int_decision(IntVal::MIN..=IntVal::MAX).view();

		IntMulBounds::post(&mut slv, a, b, 2);
		slv.expect_solutions(
			&[a, b],
			expect![[r#"
		-2, -1
		-1, -2
		1, 2
		2, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn overflow_unsat() {
		let mut slv = Solver::default();
		let a = slv.new_int_decision(2..=IntVal::MAX).view();
		let b = slv.new_int_decision(IntVal::MIN..=IntVal::MAX).view();

		IntMulBounds::post(&mut slv, IntVal::MAX, a, b);
		slv.assert_unsatisfiable();
	}

	#[test]
	#[traced_test]
	fn simple_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(-2..=1)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(-1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(-4..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();

		IntMulBounds::post(&mut slv, a, b, c);
		slv.expect_solutions(
			&[a, b, c],
			expect![[r#"
		-2, -1, 2
		-2, 0, 0
		-2, 1, -2
		-2, 2, -4
		-1, -1, 1
		-1, 0, 0
		-1, 1, -1
		-1, 2, -2
		0, -1, 0
		0, 0, 0
		0, 1, 0
		0, 2, 0
		1, -1, -1
		1, 0, 0
		1, 1, 1
		1, 2, 2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_implied_int_mul() {
		// The factors are undecided, the first factor is fixed, the second
		// factor is fixed to zero, and all decisions are fixed.
		for [f1, f2, p] in [
			[-2..=2, -2..=2, -3..=3],
			[2..=2, -2..=2, -3..=3],
			[-2..=2, 0..=0, -1..=1],
			[2..=2, -1..=-1, -2..=-2],
			[2..=2, -1..=-1, 2..=2],
		] {
			assert_implied_constraint(
				&[f1, f2, p],
				|prb, r, x| prb.mul(x[0], x[1]).result(x[2]).implied_by(r).post(),
				|x| x[0] * x[1] == x[2],
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_int_mul_aliased() {
		// The fixed factor gives a rewrite with a repeated decision, and a
		// constant view as a factor gives the same rewrite.
		for c in [-1..=-1, 0..=0, 1..=1, 2..=2] {
			assert_implied_constraint(
				&[-2..=2, c],
				|prb, r, x| prb.mul(x[0], x[1]).result(x[0]).implied_by(r).post(),
				|x| x[0] * x[1] == x[0],
			);
		}
		assert_implied_constraint(
			&[-2..=2, -4..=4],
			|prb, r, x| prb.mul(x[0], 2.into()).result(x[1]).implied_by(r).post(),
			|x| x[0] * 2 == x[1],
		);
	}

	#[test]
	fn test_int_mul_aliased() {
		// A product that is also a factor is unified with a multiple of
		// itself, which must not create an alias cycle.
		let mut prb = Model::default();
		let x = prb.new_int_decisions(4, -2..=2);
		for (&x, c) in x.iter().zip([-1, 0, 1, 2]) {
			prb.mul(x, c.into()).result(x).post().unwrap();
		}
		prb.expect_solutions(
			&x,
			expect![[r#"
    0, 0, -2, 0
    0, 0, -1, 0
    0, 0, 0, 0
    0, 0, 1, 0
    0, 0, 2, 0"#]],
		);
	}

	#[test]
	#[traced_test]
	fn underflow_unsat() {
		let mut slv = Solver::default();
		let a = slv.new_int_decision(2..=IntVal::MAX).view();
		let b = slv.new_int_decision(IntVal::MIN..=IntVal::MAX).view();

		IntMulBounds::post(&mut slv, IntVal::MIN, a, b);
		slv.assert_unsatisfiable();
	}
}
