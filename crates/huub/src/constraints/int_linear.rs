//! Structures and algorithms  for the integer linear constraint, including
//! `int_lin_eq`, `int_lin_le`, `int_lin_ne` and their reification. These
//! constraint enforce a condition on the sum of (linear transformations of)
//! integer decision variables.

use std::{any::TypeId, num::NonZero};

use itertools::{Either, Itertools};
use pindakaas::{
	Lit as RawLit, Unsatisfiable,
	constraint::{
		linear::{Comparator, LimitComp, LinAggregator, LinExp, LinVariant, Linear},
		propositional_logic::Formula,
	},
};

use crate::{
	DeepClone, IntVal,
	actions::{
		BoolAnalyzeActions, BoolInitActions, BoolInspectionActions, BoolPropagationActions,
		BoolSimplificationActions, DeferReasonActions, InitActions, IntAnalyzeActions,
		IntDecisionActions, IntEvent, IntInitActions, IntInspectionActions, IntPropCond,
		IntPropagationActions, IntSimplificationActions, PostingActions, PropagationActions,
		PropagationContext, ReasonActions, ReasoningContext, ReasoningEngine,
		SimplificationActions, Trailed, TrailingActions,
	},
	constraints::{
		BoolModelActions, BoolSolverActions, Constraint, IntModelActions, IntSolverActions,
		NO_REASON, Propagator, SimplificationStatus,
		meta_implied::{Implied, ImpliedPropagator},
		reason_ty,
	},
	helpers::{
		overflow::{OverflowImpossible, OverflowMode, OverflowPossible},
		true_type::True,
	},
	lower::{LoweringContext, LoweringError},
	model::{self, SimplificationContext, expressions::proposition::PropositionConstraint},
	solver::{
		self, BoolView, Decision, IntLitMeaning, Polarity, queue::PriorityLevel,
		view::integer::IntView,
	},
	views::LinearBoolView,
};

/// A type with twice the bit width of [`IntVal`], allowing for large
/// intermediate value computation.
type DoubleIntVal = i128;

/// Representation of an integer equality constraint that cannot be unified.
///
/// This constraint enforces that two integer decisions take the same value.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub(crate) struct IntEq {
	/// The two integer decisions that must be equal.
	pub(crate) vars: [model::View<IntVal>; 2],
}

/// Representation of an integer linear constraint within a model.
///
/// This constraint enforces that a sum of (linear transformations of) integer
/// decision variables is less than, equal, or not equal to a constant value, or
/// the implication or reification or whether this is so.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntLinear<OF: OverflowMode> {
	/// The integer linear terms that are being summed.
	pub(crate) terms: Vec<model::View<IntVal>>,
	/// The operator that is used to compare the sum to the right-hand side.
	pub(crate) comparator: LinComparator,
	/// The constant right-hand side value.
	pub(crate) rhs: OF::Accumulator,
	/// Boolean decision variable that (half-)reifies the constraint, if any.
	pub(crate) reif: Option<Reification>,
}

/// Bounds consistent propagator for the `int_lin_le` constraint.
///
/// The implied form, `int_lin_le_imp`, wraps this propagator in
/// [`Implied`].
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntLinearLessEqBounds<OV: OverflowMode, IV> {
	/// Variables that are being summed
	terms: Vec<IV>,
	/// Maximum value of the sum can take
	max: OV::Accumulator,
}

/// Type alias for the reified version of the [`IntLinearNotEqValueImpl`]
/// propagator.
pub type IntLinearNotEqImpValue<OF, IV, BV> = IntLinearNotEqValueImpl<OF, IV, BV>;

/// Type alias for the non-reified version of the [`IntLinearNotEqValueImpl`]
/// propagator.
pub type IntLinearNotEqValue<OF, IV> = IntLinearNotEqValueImpl<OF, IV, True>;

/// Value consistent propagator for the `int_lin_ne` or `int_lin_ne_imp`
/// constraint.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntLinearNotEqValueImpl<OF: OverflowMode, IV, BV> {
	/// Decision variables in the summation
	terms: Vec<IV>,
	/// Number of decision variables that have been not yet been fixed to a
	/// single value
	num_free: Trailed<usize>,
	/// The value the summation should not equal
	violation: OF::Accumulator,
	/// Reified variable, if any
	reification: BV,
}

/// Possible operators that can be used for in a linear constraint.
#[derive(Clone, Copy, Debug, DeepClone, Eq, Hash, PartialEq)]
pub(crate) enum LinComparator {
	/// Sum is equal to the constant
	Equal,
	/// Sum is less than or equal to the constant
	LessEq,
	/// Sum is not equal to the constant
	NotEqual,
}

/// Reification possibilities for a linear constraint.
#[derive(Clone, Copy, Debug, DeepClone, Eq, Hash, PartialEq)]
pub(crate) enum Reification {
	/// The constraint is half-reified by the given [`BoolDecision`].
	ImpliedBy(model::View<bool>),
	/// The constraint is reified by the given [`BoolDecision`].
	ReifiedBy(model::View<bool>),
}

impl<E> Constraint<E> for IntEq
where
	E: ReasoningEngine,
	for<'a> E::PropagationContext<'a>: SimplificationActions<Target = E>,
	model::View<IntVal>: IntModelActions<E>,
	model::View<bool>: BoolModelActions<E>,
{
	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		self.propagate(ctx)?;
		// Note that one variable might be fixed and not the other one. Gaps in
		// domains or linear view might require multiple rounds of propagation
		// to reach a fixpoint.
		if self.vars.iter().all(|v| v.val(ctx).is_some()) {
			Ok(SimplificationStatus::Subsumed)
		} else {
			Ok(SimplificationStatus::NoFixpoint)
		}
	}

	fn to_solver(&self, actions: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let lin = IntLinear::<OverflowPossible> {
			terms: vec![self.vars[0], -self.vars[1]],
			comparator: LinComparator::Equal,
			rhs: 0,
			reif: None,
		};
		<_ as Constraint<E>>::to_solver(&lin, actions)
	}
}

impl<E> Propagator<E> for IntEq
where
	E: ReasoningEngine,
	model::View<IntVal>: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Highest);

		for iv in self.vars {
			iv.enqueue_when(ctx, IntPropCond::Bounds);
		}
	}

	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		// Channel bounds of self.vars[0] to self.vars[1]
		self.vars[0].tighten_min(ctx, self.vars[1].min(ctx), |ctx, reason| {
			reason.push(self.vars[1].min_lit(ctx));
		})?;
		self.vars[0].tighten_max(ctx, self.vars[1].max(ctx), |ctx, reason| {
			reason.push(self.vars[1].max_lit(ctx));
		})?;

		// Channel bounds of self.vars[1] to self.vars[0]
		self.vars[1].tighten_min(ctx, self.vars[0].min(ctx), |ctx, reason| {
			reason.push(self.vars[0].min_lit(ctx));
		})?;
		self.vars[1].tighten_max(ctx, self.vars[0].max(ctx), |ctx, reason| {
			reason.push(self.vars[0].max_lit(ctx));
		})?;
		Ok(())
	}
}

impl<OF: OverflowMode> IntLinear<OF> {
	/// Internal method to negate the linear constraint.
	fn negate<Ctx>(self, ctx: &mut Ctx) -> Result<Self, Ctx::Conflict>
	where
		Ctx: PropagationContext + ?Sized,
		model::View<IntVal>: IntPropagationActions<Ctx>,
	{
		Ok(match self.comparator {
			LinComparator::Equal => Self {
				comparator: LinComparator::NotEqual,
				..self
			},
			LinComparator::LessEq => Self {
				terms: self
					.terms
					.into_iter()
					.map(|v| v.bounding_neg(ctx))
					.try_collect()?,
				rhs: -self.rhs - 1.into(),
				..self
			},
			LinComparator::NotEqual => Self {
				comparator: LinComparator::Equal,
				..self
			},
		})
	}

	/// Try to convert the integer linear constraint into a [`BoolLinear`]
	/// constraint, where the given terms are the [`IntView`] representations of
	/// the [`IntDecision`] terms in `self`.
	///
	/// This only succeeds if the linear constraint is not implied, all terms
	/// are [`BoolLinView`]s, and the comparator is not
	/// [`LinOperator::NotEqual`].
	fn try_bool_lin(&self, terms: &[solver::View<IntVal>]) -> Option<Linear> {
		if self.reif.is_some() || self.comparator == LinComparator::NotEqual {
			return None;
		}

		let mut offset = OF::Accumulator::from(0);
		let terms: Vec<(RawLit, IntVal)> = terms
			.iter()
			.map(|&v| {
				if let IntView::Bool(lin) = v.0 {
					offset += lin.offset.into();
					Ok((lin.var.0, lin.scale.into()))
				} else {
					Err(())
				}
			})
			.collect::<Result<_, ()>>()
			.ok()?;
		let rhs = (self.rhs - offset).try_into().ok()?;

		Some(Linear::new(
			LinExp::from_terms(&terms),
			match self.comparator {
				LinComparator::Equal => Comparator::Equal,
				LinComparator::LessEq => Comparator::LessEq,
				LinComparator::NotEqual => unreachable!(),
			},
			rhs,
		))
	}
}

impl IntLinear<OverflowPossible> {
	/// Returns whether the arithmetic of an integer linear constraint over
	/// `terms` with right-hand side `rhs` can overflow [`IntVal`].
	///
	/// Note that the order of the terms matters. If the terms are reordered,
	/// then the result of this method may change.
	pub(crate) fn can_overflow<Ctx, IV>(ctx: &Ctx, terms: &[IV], rhs: DoubleIntVal) -> bool
	where
		Ctx: ReasoningContext + ?Sized,
		IV: IntInspectionActions<Ctx>,
	{
		let mut neg: DoubleIntVal = 0;
		let mut pos: DoubleIntVal = 0;
		for iv in terms {
			let (lb, ub) = iv.bounds(ctx);
			neg += DoubleIntVal::from(lb.min(0));
			pos += DoubleIntVal::from(ub.max(0));
		}
		[neg, pos, rhs, rhs - pos, rhs - neg]
			.into_iter()
			.any(|x| IntVal::try_from(x).is_err())
	}

	/// Post the constraint `implication -> sum(c * v) = rhs`, for each term
	/// `(v, c)` in `terms`, to replace a constraint in
	/// [`Constraint::simplify`].
	///
	/// If a term, or its negation, can take a value that does not fit in
	/// [`IntVal`], then nothing is posted and the result is `false`. Otherwise,
	/// the result is `true`. [`Model::linear`](model::Model::linear) would
	/// restrict the domain of such a term, regardless of `implication`.
	pub(crate) fn post_implied_eq(
		ctx: &mut SimplificationContext<'_>,
		terms: &[(model::View<IntVal>, IntVal)],
		rhs: IntVal,
		implication: model::View<bool>,
	) -> bool {
		let fits = |&(v, c): &(model::View<IntVal>, IntVal)| {
			let (lb, ub) = v.bounds(ctx);
			[lb, ub].into_iter().all(|b| {
				let t = DoubleIntVal::from(b) * DoubleIntVal::from(c);
				IntVal::try_from(t).is_ok() && IntVal::try_from(-t).is_ok()
			})
		};
		if !terms.iter().all(fits) {
			return false;
		}
		let terms = terms
			.iter()
			.filter(|&&(_, c)| c != 0)
			.map(|&(v, c)| v * c)
			.collect_vec();
		let reif = Some(Reification::ImpliedBy(implication));
		let comparator = LinComparator::Equal;
		if Self::can_overflow(ctx, &terms, rhs.into()) {
			let _ = ctx.post_constraint(IntLinear::<OverflowPossible> {
				terms,
				comparator,
				rhs: rhs.into(),
				reif,
			});
		} else {
			let _ = ctx.post_constraint(IntLinear::<OverflowImpossible> {
				terms,
				comparator,
				rhs,
				reif,
			});
		}
		true
	}
}

impl<E, OF> Constraint<E> for IntLinear<OF>
where
	E: ReasoningEngine,
	for<'a> E::PropagationContext<'a>: SimplificationActions<Target = E>,
	model::View<IntVal>: IntModelActions<E>,
	model::View<bool>: BoolModelActions<E>,
	OF: OverflowMode,
{
	fn analyze(&self, ctx: &mut E::InitializationContext<'_>) {
		match self.reif {
			// A half-reified constraint is vacuously satisfied when the
			// implication literal is false.
			Some(Reification::ImpliedBy(r)) => r.polarity(ctx, Polarity::Negative),
			// For an `int_lin_le` constraint (sum <= rhs), making each term
			// smaller makes the constraint easier to satisfy.
			None if self.comparator == LinComparator::LessEq => {
				for t in &self.terms {
					t.polarity(ctx, Polarity::Negative);
				}
			}
			_ => {}
		}
	}

	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		// If the reification of the constraint is known, simplify to
		// non-reified version
		if let Some(Reification::ImpliedBy(r) | Reification::ReifiedBy(r)) = self.reif {
			match r.val(ctx) {
				Some(true) => {
					let mut lin = self.clone();
					lin.reif = None;
					ctx.post_constraint(lin);
					return Ok(SimplificationStatus::Subsumed);
				}
				Some(false) => {
					if matches!(self.reif.unwrap(), Reification::ReifiedBy(_)) {
						let mut lin = self.clone().negate(ctx)?;
						lin.reif = None;
						ctx.post_constraint(lin);
					}
					return Ok(SimplificationStatus::Subsumed);
				}
				None => {}
			}
		}

		// Filter known values from the terms
		let (vals, terms): (Vec<_>, _) =
			self.terms.iter().partition_map(|&var| match var.val(ctx) {
				Some(val) => Either::Left(val),
				None => Either::Right(var),
			});
		self.terms = terms;
		self.rhs -= vals.into_iter().map(OF::Accumulator::from).sum();

		// Perform single-term domain changes and any possible unification
		match *self.terms.as_slice() {
			[var] if self.reif.is_none() => {
				match (self.comparator, self.rhs.try_into()) {
					(LinComparator::Equal, Ok(rhs)) => var.fix(ctx, rhs, NO_REASON)?,
					(LinComparator::Equal, Err(_)) => {
						return Err(ctx.declare_conflict(NO_REASON));
					}
					(LinComparator::LessEq, Ok(rhs)) => {
						var.tighten_max(ctx, rhs, NO_REASON)?;
					}
					(LinComparator::LessEq, Err(_)) if self.rhs < IntVal::MIN.into() => {
						return Err(ctx.declare_conflict(NO_REASON));
					}
					(LinComparator::LessEq, Err(_)) => {
						debug_assert!(self.rhs > IntVal::MAX.into());
					}
					(LinComparator::NotEqual, Ok(rhs)) => {
						var.remove_val(ctx, rhs, NO_REASON)?;
					}
					(LinComparator::NotEqual, Err(_)) => {}
				}
				return Ok(SimplificationStatus::Subsumed);
			}
			[var] => {
				let lit = match (self.comparator, self.rhs.try_into()) {
					(LinComparator::Equal, Ok(rhs)) => var.eq(rhs),
					(LinComparator::Equal, Err(_)) => false.into(),
					(LinComparator::LessEq, Ok(rhs)) => var.leq(rhs),
					(LinComparator::LessEq, Err(_)) if self.rhs < IntVal::MIN.into() => {
						false.into()
					}
					(LinComparator::LessEq, Err(_)) => {
						debug_assert!(self.rhs > IntVal::MAX.into());
						true.into()
					}
					(LinComparator::NotEqual, Ok(rhs)) => var.ne(rhs),
					(LinComparator::NotEqual, Err(_)) => false.into(),
				};
				match self.reif.unwrap() {
					Reification::ImpliedBy(r) => {
						let _ = ctx.post_constraint(PropositionConstraint(Formula::Implies(
							Box::new(r.into()),
							Box::new(lit.into()),
						)));
					}
					Reification::ReifiedBy(r) => r.unify(ctx, lit)?,
				}
				return Ok(SimplificationStatus::Subsumed);
			}
			[a, b] if self.comparator == LinComparator::Equal && self.reif.is_none() => {
				match self.rhs.try_into() {
					Ok(rhs) => {
						let b = b.bounding_neg(ctx)?.bounding_add(ctx, rhs)?;
						a.unify(ctx, b)?;
					}
					Err(_) => {
						// TODO: might be incorrect
						return Err(ctx.declare_conflict(NO_REASON));
					}
				}
				return Ok(SimplificationStatus::Subsumed);
			}
			_ => {}
		}

		// Collect variable bounds and create their sums
		let lb = self.terms.iter().map(|v| v.min(ctx)).collect_vec();
		let ub = self.terms.iter().map(|v| v.max(ctx)).collect_vec();

		let lb_sum: OF::Accumulator = lb.iter().copied().map(OF::Accumulator::from).sum();
		let ub_sum: OF::Accumulator = ub.iter().copied().map(OF::Accumulator::from).sum();

		// Check if the constraint is already known to be true or false
		let known_result = match self.comparator {
			LinComparator::Equal if lb_sum > self.rhs || ub_sum < self.rhs => Some(false),
			LinComparator::Equal if lb_sum == ub_sum => {
				debug_assert_eq!(lb_sum, self.rhs);
				Some(true)
			}
			LinComparator::LessEq if ub_sum <= self.rhs => Some(true),
			LinComparator::LessEq if lb_sum > self.rhs => Some(false),
			LinComparator::NotEqual if lb_sum > self.rhs || ub_sum < self.rhs => Some(true),
			LinComparator::NotEqual if lb_sum == ub_sum => {
				debug_assert_eq!(lb_sum, self.rhs);
				Some(false)
			}
			_ => None,
		};
		let fail_reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
			reason.extend(self.terms.iter().map(|v| match self.comparator {
				LinComparator::Equal if lb_sum > self.rhs => v.min_lit(ctx),
				LinComparator::Equal if ub_sum < self.rhs => v.max_lit(ctx),
				LinComparator::LessEq => v.min_lit(ctx),
				LinComparator::NotEqual => v.val_lit(ctx).unwrap(),
				_ => unreachable!(),
			}));
		});

		if let Some(satisfied) = known_result {
			return match self.reif {
				Some(Reification::ImpliedBy(r)) => {
					if !satisfied {
						r.fix(ctx, false, fail_reason)?;
					}
					Ok(SimplificationStatus::Subsumed)
				}
				Some(Reification::ReifiedBy(r)) if satisfied => {
					r.require(ctx, |ctx, reason| {
						reason.extend(self.terms.iter().flat_map(|v| match self.comparator {
							LinComparator::NotEqual if lb_sum > self.rhs => {
								vec![v.min_lit(ctx)]
							}
							LinComparator::NotEqual if ub_sum < self.rhs => {
								vec![v.max_lit(ctx)]
							}
							LinComparator::LessEq => vec![v.max_lit(ctx)],
							LinComparator::NotEqual => {
								vec![v.min_lit(ctx), v.max_lit(ctx)]
							}
							_ => unreachable!(),
						}));
					})?;
					Ok(SimplificationStatus::Subsumed)
				}
				Some(Reification::ReifiedBy(r)) => {
					debug_assert!(!satisfied);
					r.fix(ctx, false, fail_reason)?;
					Ok(SimplificationStatus::Subsumed)
				}
				None if !satisfied => Err(ctx.declare_conflict(fail_reason)),
				None => Ok(SimplificationStatus::Subsumed),
			};
		} else if self.comparator == LinComparator::NotEqual {
			// No further bounds propagation possible
			return Ok(SimplificationStatus::NoFixpoint);
		}

		// The difference between the right-hand-side value and the sum of the
		// lower bounds. The current lower bound plus this difference is an
		// upper bound for each variable.
		let lb_diff = self.rhs - lb_sum;
		// Propagate the upper bounds of the variables
		for (i, v) in self.terms.iter().enumerate() {
			let lb_i = lb[i].into();
			let new_ub = lb_diff + lb_i;
			let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
				reason.extend(
					self.terms
						.iter()
						.enumerate()
						.filter(|&(j, _)| j != i)
						.map(|(_, w)| w.min_lit(ctx)),
				);
			});
			if let Some(Reification::ReifiedBy(r) | Reification::ImpliedBy(r)) = self.reif {
				if lb_i > new_ub {
					r.fix(ctx, false, reason)?;
					return Ok(SimplificationStatus::Subsumed);
				}
			} else {
				match new_ub.try_into() {
					Ok(new_ub) => v.tighten_max(ctx, new_ub, reason)?,
					Err(_) if new_ub < IntVal::MIN.into() => {
						return Err(ctx.declare_conflict(NO_REASON));
					}
					Err(_) => {
						debug_assert!(new_ub > IntVal::MAX.into());
					}
				}
			}
		}

		// For equality constraints, propagate the lower bounds of the variables
		if self.comparator == LinComparator::Equal {
			if lb_sum == ub_sum {
				assert_eq!(lb_sum, self.rhs);
				return Ok(SimplificationStatus::Subsumed);
			}

			// The amount the sum of the upper bounds exceeds the
			// right-hand-side value (negated). Used to propagate lower
			// bounds of each variable.
			let ub_diff = self.rhs - ub_sum;
			for (i, v) in self.terms.iter().enumerate() {
				let ub_i = ub[i].into();
				let new_lb = ub_diff + ub_i;
				let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
					reason.extend(
						self.terms
							.iter()
							.enumerate()
							.filter(|&(j, _)| j != i)
							.map(|(_, &w)| w.max_lit(ctx)),
					);
				});
				if let Some(Reification::ReifiedBy(r) | Reification::ImpliedBy(r)) = self.reif {
					if ub_i < new_lb {
						r.fix(ctx, false, reason)?;
						return Ok(SimplificationStatus::Subsumed);
					}
				} else {
					match new_lb.try_into() {
						Ok(new_lb) => v.tighten_min(ctx, new_lb, reason)?,
						Err(_) if new_lb > IntVal::MAX.into() => {
							return Err(ctx.declare_conflict(NO_REASON));
						}
						Err(_) => {
							debug_assert!(new_lb < IntVal::MAX.into());
						}
					}
				}

				// We create a negated view in [`Self::to_solver`], ensure that
				// it is correctly bounded.
				let _ = v.bounding_neg(ctx)?;
			}
		}
		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		use Reification::*;

		// Linear constraints should otherwise have been simplified.
		debug_assert!(
			self.terms.len() > 1,
			"`IntLinear` must have at least two terms"
		);

		let terms = self.terms.iter().map(|&v| slv.solver_view(v)).collect_vec();
		let r = self.reif.as_ref().map(|&r| {
			slv.solver_view(match r {
				ImpliedBy(r) | ReifiedBy(r) => r,
			})
		});
		let full_reif = matches!(self.reif, Some(ReifiedBy(_)));

		// Detect Pseudo-Boolean constraints, and simplify them if possible.
		let (terms, operator, rhs) = if let Some(bool_lin) = self.try_bool_lin(&terms) {
			let map_cmp = |cmp| match cmp {
				Comparator::Equal => LinComparator::Equal,
				Comparator::LessEq => LinComparator::LessEq,
				Comparator::GreaterEq => unreachable!(),
			};
			let unit = |lit| (lit, 1);

			let (op, terms, rhs) = match LinAggregator::default().aggregate(slv, &bool_lin) {
				Err(Unsatisfiable) => return Err(slv.error.take().unwrap()),
				Ok(LinVariant::Cardinality(card)) => (
					map_cmp(card.comparator()),
					card.iter_lits().map(unit).collect_vec(),
					card.rhs(),
				),
				Ok(LinVariant::CardinalityOne(card)) => {
					if card.comparator() == Comparator::Equal {
						slv.add_clause(card.iter_lits().map(Decision))?;
					}
					(
						LinComparator::LessEq,
						card.iter_lits().map(unit).collect_vec(),
						1,
					)
				}
				Ok(LinVariant::BoolLinear(lin)) => (
					match lin.cmp() {
						LimitComp::Equal => LinComparator::Equal,
						LimitComp::LessEq => LinComparator::LessEq,
					},
					lin.terms()
						.iter()
						.map(|&(lit, coeff)| (lit, coeff.into()))
						.collect_vec(),
					lin.k(),
				),
				Ok(LinVariant::Trivial) => return Ok(()),
				// These variants require integer terms or a non-default
				// aggregator configuration.
				Ok(LinVariant::Count(_) | LinVariant::Linear(_)) => {
					unreachable!("aggregated Boolean linear constraint contains integer terms")
				}
			};
			(
				terms
					.into_iter()
					.map(|(lit, coeff)| {
						LinearBoolView::new(NonZero::new(coeff).unwrap(), 0, Decision(lit)).into()
					})
					.collect_vec(),
				op,
				rhs.into(),
			)
		} else {
			(terms, self.comparator, self.rhs)
		};

		let negate_terms = |terms: &[solver::View<IntVal>]| terms.iter().map(|&v| -v).collect_vec();

		match (operator, r) {
			(LinComparator::Equal, None) => {
				// coeffs * vars >= c <=> -coeffs * vars <= -c
				IntLinearLessEqBounds::post(slv, negate_terms(&terms), -rhs);
				// coeffs * vars <= c
				IntLinearLessEqBounds::post(slv, terms.clone(), rhs);
			}
			(LinComparator::Equal, Some(r)) => {
				if full_reif {
					IntLinearNotEqImpValue::<_, _, Decision<bool>>::post(
						slv,
						terms.clone(),
						rhs,
						!r,
					);
				}
				IntLinearLessEqBounds::post_implied(slv, negate_terms(&terms), -rhs, r);
				IntLinearLessEqBounds::post_implied(slv, terms, rhs, r);
			}
			(LinComparator::LessEq, None) => {
				IntLinearLessEqBounds::post(slv, terms, rhs);
			}
			(LinComparator::LessEq, Some(r)) => {
				if full_reif {
					IntLinearLessEqBounds::post_implied(
						slv,
						negate_terms(&terms),
						-(rhs + 1.into()),
						!r,
					);
				}
				IntLinearLessEqBounds::post_implied(slv, terms, rhs, r);
			}
			(LinComparator::NotEqual, None) => {
				IntLinearNotEqValue::post(slv, terms, rhs);
			}
			(LinComparator::NotEqual, Some(r)) => {
				if full_reif {
					IntLinearLessEqBounds::post_implied(slv, terms.clone(), rhs, !r);
					IntLinearLessEqBounds::post_implied(slv, negate_terms(&terms), -rhs, !r);
				}
				IntLinearNotEqImpValue::<_, _, Decision<bool>>::post(slv, terms, rhs, r);
			}
		}
		Ok(())
	}
}

impl<E, OF> Propagator<E> for IntLinear<OF>
where
	E: ReasoningEngine,
	model::View<IntVal>: IntSolverActions<E>,
	model::View<bool>: BoolSolverActions<E>,
	OF: OverflowMode,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		for &iv in &self.terms {
			iv.enqueue_when(ctx, IntPropCond::Bounds);
		}
		if let Some(Reification::ImpliedBy(r) | Reification::ReifiedBy(r)) = self.reif {
			r.enqueue_when_fixed(ctx);
		}
	}

	fn propagate(&mut self, _: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		unreachable!()
	}
}

impl<OV: OverflowMode, IV> IntLinearLessEqBounds<OV, IV> {
	/// Create a new [`IntLinearLessEqBounds`] propagator that enforces that the
	/// sum of `terms` is at most `max`, without posting it.
	///
	/// The caller is responsible for choosing an [`OverflowMode`] that is
	/// valid for the domains of `terms`.
	pub(crate) fn new(terms: Vec<IV>, max: OV::Accumulator) -> Self {
		Self { terms, max }
	}
}

impl IntLinearLessEqBounds<OverflowPossible, solver::View<IntVal>> {
	/// Create a new [`IntLinearLessEqBounds`] propagator and post it in the
	/// solver.
	///
	/// # Panics
	///
	/// Panics if no terms are given. An empty linear constraint is a constant
	/// comparison rather than a propagation problem, so the caller must
	/// evaluate it directly instead of posting a propagator.
	pub fn post<E>(
		solver: &mut E,
		vars: impl IntoIterator<Item = solver::View<IntVal>>,
		max: impl Into<DoubleIntVal>,
	) where
		E: PostingActions + ?Sized,
		solver::View<IntVal>: IntInspectionActions<E>,
	{
		Self::post_implied(solver, vars, max, true.into());
	}

	/// Create a new [`IntLinearLessEqBounds`] propagator that is enforced
	/// only when `implication` holds, and post it in the solver.
	///
	/// # Panics
	///
	/// Panics if `implication` is not `false` and no terms are given. An empty
	/// linear constraint is a constant comparison rather than a propagation
	/// problem, so the caller must evaluate it directly instead of posting a
	/// propagator.
	pub(crate) fn post_implied<E>(
		solver: &mut E,
		vars: impl IntoIterator<Item = solver::View<IntVal>>,
		max: impl Into<DoubleIntVal>,
		implication: solver::View<bool>,
	) where
		E: PostingActions + ?Sized,
		solver::View<IntVal>: IntInspectionActions<E>,
	{
		if implication.0 == BoolView::Const(false) {
			return;
		}
		let mut max = max.into();
		let vars: Vec<solver::View<IntVal>> = vars
			.into_iter()
			.filter(|v| {
				if let Some(c) = v.val(solver) {
					max -= DoubleIntVal::from(c);
					false
				} else {
					true
				}
			})
			.collect();
		assert!(
			!vars.is_empty(),
			"`IntLinearLessEqBounds::post` must be given at least one term"
		);

		if IntLinear::can_overflow(solver, &vars, max) {
			Implied::post(solver, implication, Self::new(vars, max));
		} else {
			Implied::post(
				solver,
				implication,
				IntLinearLessEqBounds::<OverflowImpossible, _>::new(vars, max as IntVal),
			);
		}
	}
}

impl<OF: OverflowMode, IV> ImpliedPropagator for IntLinearLessEqBounds<OF, IV> {
	// The propagator does not rely on its own changes, and it does not change
	// trailed state in `propagate`, so the cheaper test check mode is sound.
	const SPECULATE: bool = false;
}

impl<OF, E, IV> Propagator<E> for IntLinearLessEqBounds<OF, IV>
where
	OF: OverflowMode,
	E: ReasoningEngine,
	IV: IntSolverActions<E>,
	E::Atom: BoolSolverActions<E>,
{
	#[tracing::instrument(
		name = "int_linear_less_eq_bounds",
		target = "solver",
		level = "trace",
		skip(self, ctx, reason)
	)]
	fn explain(
		&mut self,
		ctx: &mut E::ExplanationContext<'_>,
		_: E::Atom,
		data: u64,
		reason: &mut E::ReasonSink<'_>,
	) {
		let i = data as usize;
		debug_assert!(i < self.terms.len());

		reason.reserve(self.terms.len() - 1);
		for (j, t) in self.terms.iter().enumerate() {
			if j != i {
				reason.push(t.min_lit(ctx));
			}
		}
	}

	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Low);
		for v in self.terms.iter() {
			v.enqueue_when(ctx, IntPropCond::LowerBound);
		}
	}

	// propagation rule: x[i] <= rhs - sum_{j != i} x[j].min
	#[tracing::instrument(
		name = "int_linear_less_eq_bounds",
		target = "solver",
		level = "trace",
		skip(self, ctx)
	)]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		// Compute the sum of the lower bounds of all terms
		let lb_sum = self
			.terms
			.iter()
			.map(|v| OF::Accumulator::from(v.min(ctx)))
			.sum();

		// propagate the upper bound of the variables
		for (j, v) in self.terms.iter().enumerate() {
			let ub = (self.max - lb_sum) + v.min(ctx).into();
			match ub.try_into() {
				Ok(ub) => v.tighten_max(ctx, ub, |_, rsn| rsn.defer(j as u64))?,
				Err(_) if ub < IntVal::MIN.into() => v
					.lit(ctx, IntLitMeaning::Less(IntVal::MIN))
					.require(ctx, |_, rsn| rsn.defer(j as u64))?,
				Err(_) => {
					debug_assert!(ub > v.max(ctx).into());
				}
			}
		}
		Ok(())
	}
}

impl IntLinearNotEqImpValue<OverflowPossible, solver::View<IntVal>, Decision<bool>> {
	/// Create a new [`IntLinearNotEqImpValue`] propagator and post it in the
	/// solver.
	///
	/// # Panics
	///
	/// Panics if no terms are given. An empty linear constraint is a constant
	/// comparison rather than a propagation problem, so the caller must
	/// evaluate it directly instead of posting a propagator.
	pub fn post<E>(
		solver: &mut E,
		vars: impl IntoIterator<Item = solver::View<IntVal>>,
		violation: impl Into<DoubleIntVal>,
		reification: solver::View<bool>,
	) where
		E: PostingActions + ?Sized,
		solver::View<IntVal>: IntInspectionActions<E>,
		solver::View<bool>: BoolInspectionActions<E>,
	{
		let mut violation = violation.into();
		let reification = match reification.val(solver) {
			None => {
				let BoolView::Lit(r) = reification.0 else {
					unreachable!()
				};
				r
			}
			Some(true) => {
				return IntLinearNotEqValue::<OverflowPossible, _>::post(solver, vars, violation);
			}
			Some(false) => return,
		};

		let vars: Vec<_> = vars
			.into_iter()
			.filter(|&v| {
				if let Some(c) = v.val(solver) {
					violation -= DoubleIntVal::from(c);
					false
				} else {
					true
				}
			})
			.collect();
		assert!(
			!vars.is_empty(),
			"`IntLinearNotEqImpValue::post` must be given at least one term"
		);

		let num_free = solver.new_trailed(vars.len() + 1);

		if IntLinear::can_overflow(solver, &vars, violation) {
			solver.add_propagator(Box::new(IntLinearNotEqImpValue::<OverflowPossible, _, _> {
				terms: vars.clone(),
				violation,
				num_free,
				reification,
			}));
		} else {
			solver.add_propagator(Box::new(
				IntLinearNotEqImpValue::<OverflowImpossible, _, _> {
					terms: vars.clone(),
					violation: violation as IntVal,
					num_free,
					reification,
				},
			));
		}
	}
}

impl IntLinearNotEqValue<OverflowPossible, solver::View<IntVal>> {
	/// Create a new [`IntLinearNotEqImpValue`] propagator and post it in the
	/// solver.
	///
	/// # Panics
	///
	/// Panics if no terms are given. An empty linear constraint is a constant
	/// comparison rather than a propagation problem, so the caller must
	/// evaluate it directly instead of posting a propagator.
	pub fn post<E>(
		solver: &mut E,
		vars: impl IntoIterator<Item = solver::View<IntVal>>,
		violation: impl Into<DoubleIntVal>,
	) where
		E: PostingActions + ?Sized,
		solver::View<IntVal>: IntInspectionActions<E>,
	{
		let mut violation = violation.into();
		let vars: Vec<_> = vars
			.into_iter()
			.filter(|&v| {
				if let Some(c) = v.val(solver) {
					violation -= DoubleIntVal::from(c);
					false
				} else {
					true
				}
			})
			.collect();
		assert!(
			!vars.is_empty(),
			"`IntLinearNotEqValue::post` must be given at least one term"
		);

		let num_free = solver.new_trailed(vars.len());

		if IntLinear::can_overflow(solver, &vars, violation) {
			solver.add_propagator(Box::new(IntLinearNotEqValue::<OverflowPossible, _> {
				terms: vars.clone(),
				violation,
				num_free,
				reification: True,
			}));
		} else {
			solver.add_propagator(Box::new(IntLinearNotEqValue::<OverflowImpossible, _> {
				terms: vars.clone(),
				violation: violation as IntVal,
				num_free,
				reification: True,
			}));
		}
	}
}

impl<OF, IV, BV> IntLinearNotEqValueImpl<OF, IV, BV>
where
	OF: OverflowMode,
{
	/// Increment the number of decision variables that are fixed, returning
	/// whether the propagator should now be enqueued.
	fn decrement_num_free<Ctx>(&self, ctx: &mut Ctx) -> bool
	where
		Ctx: TrailingActions,
	{
		let num_free = ctx.trailed(self.num_free);
		debug_assert!(num_free >= 1);
		let num_free = num_free - 1;
		ctx.set_trailed(self.num_free, num_free);
		num_free <= 1
	}

	/// Helper function to construct the reason for propagation given the index
	/// of the variable in the list of variables to sum or the length of the
	/// list, if explaining the reification.
	fn reason<Ctx>(&self, data: usize) -> impl FnOnce(&mut Ctx, &mut Ctx::ReasonSink<'_>) + '_
	where
		Ctx: PropagationContext + ?Sized,
		IV: IntDecisionActions<Ctx>,
		BV: Clone + Into<Ctx::Atom> + 'static,
	{
		move |ctx, reason| {
			reason.extend(self.terms.iter().enumerate().filter_map(|(i, v)| {
				if data != i {
					Some(v.val_lit(ctx).unwrap())
				} else {
					None
				}
			}));
			if TypeId::of::<BV>() != TypeId::of::<True>() && data != self.terms.len() {
				reason.push(self.reification.clone().into());
			}
		}
	}
}

impl<OF, BV, IV, E> Propagator<E> for IntLinearNotEqValueImpl<OF, IV, BV>
where
	OF: OverflowMode,
	E: ReasoningEngine,
	E::Atom: BoolSolverActions<E> + From<bool>,
	IV: IntSolverActions<E>,
	BV: BoolSolverActions<E>,
{
	fn advise_of_bool_change(&mut self, ctx: &mut E::NotificationContext<'_>, _data: u64) -> bool {
		debug_assert_ne!(TypeId::of::<BV>(), TypeId::of::<True>());
		debug_assert_eq!(_data, self.terms.len() as u64);
		debug_assert!(self.reification.val(ctx).is_some());

		self.decrement_num_free(ctx)
	}

	fn advise_of_int_change(
		&mut self,
		ctx: &mut E::NotificationContext<'_>,
		_data: u64,
		_event: IntEvent,
	) -> bool {
		debug_assert!(self.terms[_data as usize].val(ctx).is_some());
		debug_assert_eq!(_event, IntEvent::Fixed);
		self.decrement_num_free(ctx)
	}
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::High);
		for (i, v) in self.terms.iter().enumerate() {
			v.advise_when(ctx, IntPropCond::Fixed, i as u64);
		}
		self.reification
			.advise_when_fixed(ctx, self.terms.len() as u64);
	}

	#[tracing::instrument(
		name = "int_linear_not_eq_value",
		target = "solver",
		level = "trace",
		skip(self, ctx)
	)]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		let r_fixed = match self.reification.val(ctx) {
			Some(false) => return Ok(()),
			Some(true) => true,
			None => false,
		};

		let mut sum = OF::Accumulator::from(0);
		let mut unfixed = None;
		for (i, v) in self.terms.iter().enumerate() {
			if let Some(val) = v.val(ctx) {
				sum += val.into();
			} else if unfixed.is_some() {
				debug_assert!(false, "propagator shouldn't have been scheduled");
				return Ok(());
			} else {
				unfixed = Some((i, v));
			}
		}
		if let Some((i, v)) = unfixed {
			if !r_fixed {
				debug_assert!(false, "propagator shouldn't have been scheduled");
				return Ok(());
			}
			let val = self.violation - sum;
			if let Ok(val) = val.try_into() {
				v.remove_val(ctx, val, self.reason(i))?;
			}
			Ok(())
		} else if sum == self.violation {
			self.reification
				.fix(ctx, false, self.reason(self.terms.len()))
		} else {
			Ok(())
		}
	}
}

#[cfg(test)]
mod tests {
	use std::num::NonZero;

	use expect_test::expect;
	use tracing_test::traced_test;

	use crate::{
		IntVal,
		constraints::int_linear::{
			DoubleIntVal, IntLinear, IntLinearLessEqBounds, IntLinearNotEqValue,
		},
		model::{Model, view::View},
		solver::{LiteralStrategy, Solver},
	};

	#[test]
	fn double_int_val() {
		assert_eq!(size_of::<DoubleIntVal>(), 2 * size_of::<IntVal>());
	}

	#[test]
	fn test_can_overflow() {
		let mut prb = Model::default();
		let small = prb.new_int_decision(0..=10);
		let neg = prb.new_int_decision(-10..=0);
		let half = prb.new_int_decision(0..=IntVal::MAX / 2 + 1);
		let max = DoubleIntVal::from(IntVal::MAX);
		let min = DoubleIntVal::from(IntVal::MIN);

		assert!(!IntLinear::can_overflow(&prb, &[small, neg], 5));
		// `rhs - (-10)` is exactly `IntVal::MAX`.
		assert!(!IntLinear::can_overflow(&prb, &[small, neg], max - 10));
		// The terms fit, but `rhs - (-10)` does not.
		assert!(IntLinear::can_overflow(&prb, &[small, neg], max - 5));
		// `rhs - 10` is exactly `IntVal::MIN`.
		assert!(!IntLinear::can_overflow(&prb, &[small, neg], min + 10));
		assert!(IntLinear::can_overflow(&prb, &[small, neg], min + 5));
		// The right-hand side itself does not fit.
		assert!(IntLinear::can_overflow(&prb, &[small], max + 1));
		// The sum of the upper bounds does not fit, in either order.
		assert!(IntLinear::can_overflow(&prb, &[half, half], 0));
		assert!(IntLinear::can_overflow(&prb, &[small, half, half], 0));
		assert!(IntLinear::can_overflow(&prb, &[half, small, half], 0));
	}

	#[test]
	fn test_constraint_rewriting() {
		// Regression test for GitHub issue 233, where a `int_lin_le_reif` known
		// to be false was rewritten incorrectly. It allowed `a` to be 2.
		let mut prb = Model::default();
		let a = prb.new_int_decision(1..=2);
		let r: View<bool> = false.into();

		prb.linear(-a).le(-2).reified_by(r).post().unwrap();

		prb.expect_solutions(&[a], expect![[r#"1"#]]);
	}

	#[test]
	#[traced_test]
	fn test_linear_ge_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();

		IntLinearLessEqBounds::post(&mut slv, vec![a * NonZero::new(-2).unwrap(), -b, -c], -6);

		slv.expect_solutions(
			&[a, b, c],
			expect![[r#"
			1, 2, 2
			2, 1, 1
			2, 1, 2
			2, 2, 1
			2, 2, 2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_linear_ge_unsat() {
		let mut prb = Model::default();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		assert!(prb.linear(a * 2 + b + c).ge(10).post().is_err());
	}

	#[test]
	#[traced_test]
	fn test_linear_le_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();

		IntLinearLessEqBounds::post(&mut slv, vec![a * NonZero::new(2).unwrap(), b, c], 6);

		slv.expect_solutions(
			&[a, b, c],
			expect![[r#"
			1, 1, 1
			1, 1, 2
			1, 2, 1
			1, 2, 2
			2, 1, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_linear_le_unsat() {
		let mut prb = Model::default();
		let a = prb.new_int_decision(1..=4);
		let b = prb.new_int_decision(1..=4);
		let c = prb.new_int_decision(1..=4);

		assert!(prb.linear(a * 2 + b + c).le(3).post().is_err());
	}

	#[test]
	#[traced_test]
	fn test_linear_ne_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.direct_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.direct_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(1..=2)
			.order_literals(LiteralStrategy::Eager)
			.direct_literals(LiteralStrategy::Eager)
			.view();

		IntLinearNotEqValue::post(&mut slv, vec![a * NonZero::new(2).unwrap(), b, c], 6);

		slv.expect_solutions(
			&[a, b, c],
			expect![[r#"
		1, 1, 1
		1, 1, 2
		1, 2, 1
		2, 1, 2
		2, 2, 1
		2, 2, 2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_post_implied_const() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(1..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();

		// A false implication posts nothing, even without terms.
		IntLinearLessEqBounds::post_implied(&mut slv, [], 0, false.into());
		// A true implication posts the plain propagator.
		IntLinearLessEqBounds::post_implied(&mut slv, [a], 2, true.into());

		slv.expect_solutions(
			&[a],
			expect![[r#"
    1
    2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_post_implied_fixed_terms() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let a = slv
			.new_int_decision(1..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();

		// The fixed term `2` is moved to the right-hand side: `r -> a <= 1`.
		IntLinearLessEqBounds::post_implied(&mut slv, [a, 2.into()], 3, r.into());

		slv.expect_solutions(
			&[r.into(), a],
			expect![[r#"
    0, 1
    0, 2
    0, 3
    1, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_reified_by_linear_eq_sat() {
		let mut prb = Model::default();
		let r = prb.new_bool_decision();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		prb.linear(a * 2 + b + c)
			.eq(6)
			.reified_by(r)
			.post()
			.unwrap();

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
		let a = map.get_any(&mut slv, a.into());
		let b = map.get_any(&mut slv, b.into());
		let c = map.get_any(&mut slv, c.into());
		let r = map.get_any(&mut slv, r.into());
		slv.expect_solutions(
			&[r, a, b, c],
			expect![[r#"
    false, 1, 1, 1
    false, 1, 1, 2
    false, 1, 2, 1
    false, 2, 1, 2
    false, 2, 2, 1
    false, 2, 2, 2
    true, 1, 2, 2
    true, 2, 1, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_reified_by_linear_le_sat() {
		let mut prb = Model::default();
		let r = prb.new_bool_decision();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		prb.linear(a * 2 + b + c)
			.le(5)
			.reified_by(r)
			.post()
			.unwrap();

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
		let a = map.get_any(&mut slv, a.into());
		let b = map.get_any(&mut slv, b.into());
		let c = map.get_any(&mut slv, c.into());
		let r = map.get_any(&mut slv, r.into());
		slv.expect_solutions(
			&[r, a, b, c],
			expect![[r#"
    false, 1, 2, 2
    false, 2, 1, 1
    false, 2, 1, 2
    false, 2, 2, 1
    false, 2, 2, 2
    true, 1, 1, 1
    true, 1, 1, 2
    true, 1, 2, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_reified_by_linear_ne_sat() {
		let mut prb = Model::default();
		let r = prb.new_bool_decision();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		prb.linear(a * 2 + b + c)
			.ne(6)
			.reified_by(r)
			.post()
			.unwrap();

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
		let a = map.get_any(&mut slv, a.into());
		let b = map.get_any(&mut slv, b.into());
		let c = map.get_any(&mut slv, c.into());
		let r = map.get_any(&mut slv, r.into());
		slv.expect_solutions(
			&[r, a, b, c],
			expect![[r#"
    false, 1, 2, 2
    false, 2, 1, 1
    true, 1, 1, 1
    true, 1, 1, 2
    true, 1, 2, 1
    true, 2, 1, 2
    true, 2, 2, 1
    true, 2, 2, 2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_reified_linear_ge_sat() {
		let mut prb = Model::default();
		let r = prb.new_bool_decision();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		prb.linear(a * 2 + b + c)
			.ge(7)
			.implied_by(r)
			.post()
			.unwrap();

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
		let a = map.get_any(&mut slv, a.into());
		let b = map.get_any(&mut slv, b.into());
		let c = map.get_any(&mut slv, c.into());
		let r = map.get_any(&mut slv, r.into());
		slv.expect_solutions(
			&[r, a, b, c],
			expect![[r#"
		false, 1, 1, 1
		false, 1, 1, 2
		false, 1, 2, 1
		false, 1, 2, 2
		false, 2, 1, 1
		false, 2, 1, 2
		false, 2, 2, 1
		false, 2, 2, 2
		true, 2, 1, 2
		true, 2, 2, 1
		true, 2, 2, 2"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_reified_linear_le_sat() {
		let mut prb = Model::default();
		let r = prb.new_bool_decision();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		prb.linear(a * 2 + b + c)
			.le(5)
			.implied_by(r)
			.post()
			.unwrap();

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
		let a = map.get_any(&mut slv, a.into());
		let b = map.get_any(&mut slv, b.into());
		let c = map.get_any(&mut slv, c.into());
		let r = map.get_any(&mut slv, r.into());
		slv.expect_solutions(
			&[r, a, b, c],
			expect![[r#"
		false, 1, 1, 1
		false, 1, 1, 2
		false, 1, 2, 1
		false, 1, 2, 2
		false, 2, 1, 1
		false, 2, 1, 2
		false, 2, 2, 1
		false, 2, 2, 2
		true, 1, 1, 1
		true, 1, 1, 2
		true, 1, 2, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_reified_linear_ne_sat() {
		let mut prb = Model::default();
		let r = prb.new_bool_decision();
		let a = prb.new_int_decision(1..=2);
		let b = prb.new_int_decision(1..=2);
		let c = prb.new_int_decision(1..=2);

		prb.linear(a * 2 + b + c)
			.ne(6)
			.implied_by(r)
			.post()
			.unwrap();

		let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
		let a = map.get_any(&mut slv, a.into());
		let b = map.get_any(&mut slv, b.into());
		let c = map.get_any(&mut slv, c.into());
		let r = map.get_any(&mut slv, r.into());
		slv.expect_solutions(
			&[r, a, b, c],
			expect![[r#"
		false, 1, 1, 1
		false, 1, 1, 2
		false, 1, 2, 1
		false, 1, 2, 2
		false, 2, 1, 1
		false, 2, 1, 2
		false, 2, 2, 1
		false, 2, 2, 2
		true, 1, 1, 1
		true, 1, 1, 2
		true, 1, 2, 1
		true, 2, 1, 2
		true, 2, 2, 1
		true, 2, 2, 2"#]],
		);
	}
}
