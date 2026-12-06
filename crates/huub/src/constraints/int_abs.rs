//! Structures and algorithms for the integer absolute value constraint, which
//! enforces that one variable is takes absolute value of another.

use std::{
	cmp,
	ops::{Neg, Not},
};

use crate::{
	DeepClone, IntVal,
	actions::{
		BoolInspectionActions, InitActions, IntDecisionActions, IntInspectionActions, IntPropCond,
		PostingActions, ReasonActions, ReasoningContext, ReasoningEngine,
	},
	constraints::{
		BoolModelActions, BoolSolverActions, Conflict, Constraint, IntModelActions,
		IntSolverActions, Propagator, SimplificationStatus,
		int_linear::IntLinear,
		meta_implied::{Implied, ImpliedConstraint, ImpliedPropagator, refute},
	},
	lower::{LoweringContext, LoweringError},
	model::{self, SimplificationContext},
	solver::{
		Decision, IntLitMeaning, View, engine::Engine, queue::PriorityLevel,
		view::boolean::BoolView,
	},
};

/// Representation of the `int_abs` constraint within a model.
///
/// This constraint enforces that the second integer decision variable takes the
/// absolute value of the first integer decision variable.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntAbsBounds<I1, I2, B> {
	/// The integer decision variable whose absolute value is being taken
	pub(crate) origin: I1,
	/// The integer decision variable representing the absolute value
	pub(crate) abs: I2,
	/// Boolean condition that is true if the origin is zero or positive, and
	/// false otherwise.
	pub(crate) origin_positive: B,
}

impl<I1, I2> IntAbsBounds<I1, I2, Decision<bool>> {
	/// Create a new [`IntAbsBounds`] propagator and post it in the solver.
	pub(crate) fn post<E, I2Neg>(solver: &mut E, origin: I1, abs: I2)
	where
		E: PostingActions + ReasoningContext<Atom = View<bool>> + ?Sized,
		I1: IntDecisionActions<E> + IntSolverActions<Engine>,
		I2: IntSolverActions<Engine> + Neg<Output = I2Neg> + Into<I1>,
		I2Neg: Into<I1>,
	{
		let BoolView::Lit(origin_positive) = origin.lit(solver, IntLitMeaning::GreaterEq(0)).0
		else {
			panic!("origin variable in absolute value constraint is known positive or negative");
		};
		solver.add_propagator(Box::new(Self {
			origin,
			abs,
			origin_positive,
		}));
	}
}

impl<B, E, I1, I2, I2Neg> Constraint<E> for IntAbsBounds<I1, I2, B>
where
	E: ReasoningEngine,
	I1: IntModelActions<E>,
	I2: IntModelActions<E> + Neg<Output = I2Neg> + Into<I1>,
	I2Neg: Into<I1>,
	B: BoolModelActions<E> + Not<Output = B>,
{
	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		match self.origin_positive.val(ctx) {
			Some(true) => {
				self.origin.unify(ctx, self.abs.clone())?;
				Ok(SimplificationStatus::Subsumed)
			}
			Some(false) => {
				self.origin.unify(ctx, -self.abs.clone())?;
				Ok(SimplificationStatus::Subsumed)
			}
			None => {
				<Self as Propagator<E>>::propagate(self, ctx)?;
				Ok(SimplificationStatus::NoFixpoint)
			}
		}
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let origin = slv.solver_view(self.origin.clone().into());
		let abs = slv.solver_view(self.abs.clone().into());
		IntAbsBounds::post(slv, origin, abs);
		Ok(())
	}
}

impl ImpliedConstraint
	for IntAbsBounds<model::View<IntVal>, model::View<IntVal>, model::View<bool>>
{
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: model::View<bool>,
	) -> Result<SimplificationStatus, Conflict<model::View<bool>>> {
		let IntAbsBounds {
			origin,
			abs,
			origin_positive,
		} = *self;
		if let (Some(o), Some(a)) = (origin.val(ctx), abs.val(ctx)) {
			return if o.checked_abs() == Some(a) {
				Ok(SimplificationStatus::Subsumed)
			} else {
				refute(ctx, implication)
			};
		}
		let rewritten = match origin_positive.val(ctx) {
			Some(true) => {
				IntLinear::post_implied_eq(ctx, &[(origin, 1), (abs, -1)], 0, implication)
			}
			Some(false) => {
				IntLinear::post_implied_eq(ctx, &[(origin, 1), (abs, 1)], 0, implication)
			}
			None => false,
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
		implication: model::View<bool>,
	) -> Result<(), LoweringError> {
		let implication = slv.solver_view(implication);
		let IntAbsBounds {
			origin,
			abs,
			origin_positive,
		} = *self;
		// The sign of the origin is only known to be undecided if the
		// implication is `true`, so it is kept as a view.
		let propagator = IntAbsBounds {
			origin: slv.solver_view(origin),
			abs: slv.solver_view(abs),
			origin_positive: slv.solver_view(origin_positive),
		};
		Implied::post(slv, implication, propagator);
		Ok(())
	}
}

impl<B, I1, I2> ImpliedPropagator for IntAbsBounds<I1, I2, B> {
	// The propagator can rely on its own changes, which only speculative check
	// mode allows.
	const SPECULATE: bool = true;
}

impl<B, E, I1, I2> Propagator<E> for IntAbsBounds<I1, I2, B>
where
	B: BoolSolverActions<E> + Not<Output = B>,
	E: ReasoningEngine,
	I1: IntSolverActions<E>,
	I2: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Highest);
		self.origin.enqueue_when(ctx, IntPropCond::Bounds);
		self.abs.enqueue_when(ctx, IntPropCond::Bounds);
	}

	#[tracing::instrument(
		name = "int_abs_bounds",
		target = "solver",
		level = "trace",
		skip(self, ctx)
	)]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		let (lb, ub) = self.origin.bounds(ctx);

		match self.origin_positive.val(ctx) {
			Some(false) => {
				// If we know that the origin is negative, then just negate the
				// bounds
				self.abs.tighten_min(ctx, -ub, |ctx, reason| {
					reason.push(self.origin.max_lit(ctx));
				})?;
				self.abs.tighten_max(ctx, -lb, |ctx, reason| {
					reason.extend([
						self.origin.min_lit(ctx),
						(!self.origin_positive.clone()).into(),
					]);
				})?;

				let (lb, ub) = self.abs.bounds(ctx);
				self.origin.tighten_min(ctx, -ub, |ctx, reason| {
					reason.push(self.abs.max_lit(ctx));
				})?;
				self.origin.tighten_max(ctx, -lb, |ctx, reason| {
					reason.extend([
						self.abs.min_lit(ctx),
						(!self.origin_positive.clone()).into(),
					]);
				})?;
			}
			Some(true) => {
				// If we know that the origin is positive, then the bounds
				// are the same.
				self.abs.tighten_min(ctx, lb, |ctx, reason| {
					reason.push(self.origin.min_lit(ctx));
				})?;
				self.abs.tighten_max(ctx, ub, |ctx, reason| {
					reason.extend([
						self.origin.max_lit(ctx),
						self.origin_positive.clone().into(),
					]);
				})?;

				let (lb, ub) = self.abs.bounds(ctx);
				self.origin.tighten_min(ctx, lb, |ctx, reason| {
					reason.extend([self.abs.min_lit(ctx), self.origin_positive.clone().into()]);
				})?;
				self.origin.tighten_max(ctx, ub, |ctx, reason| {
					reason.push(self.abs.max_lit(ctx));
				})?;
			}
			None => {
				// If the origin can be either positive or negative, then the
				// bounds are The maximum absolute value bounds the absolute
				// value variable.
				let abs_max = cmp::max(ub, -lb);
				self.abs.tighten_max(ctx, abs_max, |ctx, reason| {
					reason.extend([
						self.origin.lit(ctx, IntLitMeaning::GreaterEq(-abs_max)),
						self.origin.lit(ctx, IntLitMeaning::Less(abs_max + 1)),
					]);
				})?;

				// If the upper bound of the absolute value variable has
				// changed, we propagate bounds of the origin variable.
				let abs_ub = self.abs.max(ctx);
				self.origin.tighten_min(ctx, -abs_ub, |ctx, reason| {
					reason.push(self.abs.max_lit(ctx));
				})?;
				self.origin.tighten_max(ctx, abs_ub, |ctx, reason| {
					reason.push(self.abs.max_lit(ctx));
				})?;
			}
		}

		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use tracing_test::traced_test;

	use crate::{
		constraints::int_abs::IntAbsBounds,
		model::Model,
		solver::{LiteralStrategy, Solver},
		tests::assert_implied_constraint,
	};

	#[test]
	#[traced_test]
	fn test_implied_int_abs() {
		// The sign of the origin is undecided, known to be non-negative, and
		// known to be negative. The absolute value can be negative, and it
		// cannot always be the absolute value of the origin.
		for origin in [-3..=3, 0..=3, -3..=-1] {
			assert_implied_constraint(
				&[origin, -2..=2],
				|prb, r, x| prb.abs(x[0]).result(x[1]).implied_by(r).post(),
				|x| x[0].abs() == x[1],
			);
		}
	}

	#[test]
	#[traced_test]
	#[expect(
		clippy::single_range_in_vec_init,
		reason = "the array is the list of domains, which has one element"
	)]
	fn test_implied_int_abs_const() {
		// The origin is a constant view, so the rewrite has a constant term.
		for origin in [-2_i64, 0, 2] {
			assert_implied_constraint(
				&[-3..=3],
				|prb, r, x| prb.abs(origin).result(x[0]).implied_by(r).post(),
				|x| origin.abs() == x[0],
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_int_abs_reified() {
		// The implication is also reified by another constraint: `r <-> x <=
		// 0`.
		let mut prb = Model::default();
		let x = prb.new_int_decision(-2..=2);
		let y = prb.new_int_decision(-2..=2);
		let r = prb.linear(x).le(0).reify();
		prb.abs(x).result(y).implied_by(r).post().unwrap();
		prb.expect_solutions(
			&[x, y],
			expect![[r#"
    -2, 2
    -1, 1
    0, 0
    1, -2
    1, -1
    1, 0
    1, 1
    1, 2
    2, -2
    2, -1
    2, 0
    2, 1
    2, 2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_int_abs_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(-3..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(-3..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();

		IntAbsBounds::post(&mut slv, a, b);

		slv.expect_solutions(
			&[a, b],
			expect![[r#"
    -3, 3
    -2, 2
    -1, 1
    0, 0
    1, 1
    2, 2
    3, 3"#]],
		);
	}
}
