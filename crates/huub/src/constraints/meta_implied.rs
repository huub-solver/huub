//! A meta propagator that enforces the half reification of the constraint
//! enforced by another propagator.
//!
//! [`Implied`] wraps a propagator `P` for a constraint `c`, and enforces `r ->
//! c` for a Boolean decision `r`:
//!
//! - If `r` is `true`, then `P` propagates as normal. Every change that `P`
//!   makes includes `r` in its reason.
//! - If `r` is `false`, then the constraint is trivially satisfied and nothing
//!   happens.
//! - If `r` is undecided, then `P` runs in "check" mode. If `P` finds a
//!   conflict, then `r` is set to `false`, with the conditions of the conflict
//!   as its reason.
//!
//! The wrapped propagator is run against [`ImpliedEngine`], a reasoning engine
//! that shares its initialization, notification, and explanation contexts with
//! the reasoning engine `E` that it wraps, which is always [`Engine`] when
//! [`Implied`] runs. Only its propagation context,
//! [`ImpliedContext`], differs: it forwards every change to the propagation
//! context of `E`, and adds `r` to the reasons in enforce mode. As a result,
//! any propagator that is generic over its reasoning engine can be wrapped
//! without any changes.
//!
//! # Check mode
//!
//! The constant [`ImpliedPropagator::SPECULATE`] of the wrapped propagator
//! selects one of two check modes. Speculative check mode finds more
//! conflicts, and test check mode is cheaper. The choice is made by the
//! propagator, because only test check mode requires that the propagator
//! does not rely on its own changes (see the requirements below).
//!
//! ## Speculative check mode
//!
//! If `SPECULATE` is `true`, then the changes of the propagator are made
//! speculatively. The propagator sees the effects of its own changes, but other
//! propagators and the SAT solver do not. After the propagator returns, all
//! speculative changes are undone. Only new literals (e.g., lazily created
//! order literals) and the clauses that define them remain.
//!
//! If the propagator returns a conflict, then the conflict is first resolved:
//! in reverse order, each speculatively propagated literal in the conflict is
//! replaced by its reason. A literal that was not propagated, but that is
//! implied by speculatively propagated literals (e.g., `x >= 2` after a
//! speculative `x >= 3`, or `x = 3` after a speculative `x >= 3` and `x <=
//! 3`), is first replaced by those literals. The result only contains literals
//! that held before the speculation, and it is the reason for `!r`.
//!
//! The SAT solver does not run during speculation, so the literal of a change
//! that contradicts the speculative domains is not always `false`. The
//! conflict of such a change contains this literal (e.g., `x >= 4` after a
//! speculative `x <= 2`), which is resolved like any other literal.
//!
//! Speculative check mode is not complete: a change that the SAT solver would
//! find to be a conflict is not always found to be one (e.g., the removal of
//! the only value left in a domain). In such a case, `!r` is not propagated.
//!
//! ## Test check mode
//!
//! If `SPECULATE` is `false`, then the changes of the propagator are tested
//! against the current domains, but they are not made. A change that does not
//! fail has no effect, so the propagator does not see its own changes. The
//! reason of a change is only collected if the change fails.
//!
//! The first change that fails gives the conflict. The reason for `!r` is the
//! reason of the change and the conditions that contradict the change (e.g.,
//! `x <= 2` for a failed `x >= 4`). These conditions hold in the current
//! state, so no resolution is needed. A conflict that only follows from the
//! changes of the propagator itself is not found (see the requirements below).
//!
//! # Requirements on the wrapped propagator
//!
//! In check mode, the changes of the propagator never trigger the advisors of
//! any propagator, including its own. Changes to trailed state are undone, and
//! the propagator is advised of a backtrack if it asked to be (see
//! [`InitActions::advise_on_backtrack`]). Its
//! [`Propagator::propagate`] method is also run when no advisor asked for it.
//! As a result, a wrapped propagator must find all its changes from the
//! current domains and its trailed state. Its advisors can only decide whether
//! it is enqueued, and must not record events in untrailed state for use in
//! [`Propagator::propagate`] (e.g., a list of fixed decisions).
//!
//! In test check mode, a wrapped propagator must also not rely on its own
//! changes. Its reasons must hold in the current domains, which do not
//! contain its changes. This requirement is not checked: a reason that uses a
//! bound literal of a decision that the propagator changed (e.g., the result
//! of `x.min_lit(ctx)` after `x >= 1`) gives the current, weaker bound, and
//! the propagation of `!r` is then unsound. The propagator must also not
//! change its trailed state in [`Propagator::propagate`], because the change
//! is not undone. A debug assertion checks this requirement.
//!
//! A conflict in check mode is discarded, and `!r` is not propagated, if its
//! resolved reason does not hold after the speculative changes are undone.
//! This happens if a reason of the propagator relies on more than the literals
//! it contains, or if a condition cannot be resolved.
//!
//! Some constraints post clauses next to their propagator (e.g., that the
//! denominator of a division is not zero). The implied version of such a
//! constraint adds `!r` to each of these clauses. In check mode, the domains
//! can thus contain values that these clauses would remove, and the wrapped
//! propagator must stay correct for these values.
//!
//! # Model constraints
//!
//! In the model layer, [`Implied`] is a [`Constraint`] for every model
//! constraint that implements [`ImpliedConstraint`]. [`Implied`] handles the
//! analysis of `r` and the cases where `r` is fixed: if `r` is `true`, then a
//! clone of the constraint is posted. The clone of a constraint must
//! therefore be a valid new constraint. Otherwise, the simplification and the
//! lowering are given by [`ImpliedConstraint`], which allows them to be
//! specific to the constraint (e.g., the rewrite of an implied absolute value
//! with a known sign to an implied linear equality).
//!
//! [`InitActions::advise_on_backtrack`]: crate::actions::InitActions::advise_on_backtrack

use std::{fmt, marker::PhantomData, mem, ops::Not, ptr::NonNull};

use pindakaas::{Lit as RawLit, solver::propagation::ClauseBuilder};
use rangelist::RangeList;
use rustc_hash::FxHashSet;

use crate::{
	DeepClone, IntSet, IntVal,
	actions::{
		BoolAnalyzeActions, BoolInitActions, BoolInspectionActions, BoolPropagationActions,
		DecisionActions, DeferReasonActions, InitActions, IntDecisionActions, IntEvent,
		IntInspectionActions, IntPropagationActions, PostingActions, PropagationActions,
		PropagationContext, ReasonActions, ReasoningContext, ReasoningEngine,
		SimplificationActions, Trailed, TrailingActions,
	},
	constraints::{
		BoolSolverActions, Conflict, Constraint, NO_REASON, Propagator, SimplificationStatus,
	},
	helpers::bytes::Bytes,
	lower::{LoweringContext, LoweringError},
	model::{self, Model, SimplificationContext},
	solver::{
		Decision, IntLitMeaning, Polarity, View,
		engine::{Engine, EngineReason, EngineReasonSink, State},
		initialization_context::InitializationContext,
		solving_context::SolvingContext,
		view::boolean::BoolView,
	},
};

/// A change that failed in test check mode.
#[derive(Debug)]
struct FailedChange<A> {
	/// The reason of the change.
	reason: ImpliedReasonSink<A>,
	/// The literal that the change requires, as given to
	/// [`Propagator::explain`] if the reason is deferred.
	subject: Option<A>,
	/// Conditions that hold and that contradict the change.
	failure: Vec<A>,
}

/// A propagator that enforces the half reification of the constraint enforced
/// by the wrapped propagator.
///
/// The check mode of the propagator is selected by
/// [`ImpliedPropagator::SPECULATE`] of the wrapped propagator.
///
/// See the [module documentation](self) for details.
#[derive(Clone, Debug, DeepClone)]
pub struct Implied<P, B> {
	/// The Boolean decision that implies the constraint.
	pub(crate) implication: B,
	/// The propagator enforcing the constraint when `implication` is `true`.
	pub(crate) propagator: P,
}

/// A model constraint whose half reification is given by [`Implied`].
///
/// [`Implied`] is a [`Constraint`] for every type that implements this trait.
/// It handles the analysis of the implication and the cases where the
/// implication is fixed. If the implication becomes `true`, then a clone of the
/// constraint is posted, so the clone must be a valid new constraint.
///
/// See the [module documentation](self) for details.
pub trait ImpliedConstraint: Clone + Constraint<Model> + DeepClone {
	/// Simplify the model constraint `implication -> c`, where `c` is this
	/// constraint, if `implication` is undecided.
	///
	/// The default implementation does nothing.
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: model::View<bool>,
	) -> Result<SimplificationStatus, Conflict<model::View<bool>>> {
		let _ = (ctx, implication);
		Ok(SimplificationStatus::NoFixpoint)
	}

	/// Encode the constraint `implication -> c`, where `c` is this
	/// constraint, in the [`Solver`](crate::solver::Solver).
	fn to_solver(
		&self,
		slv: &mut LoweringContext<'_>,
		implication: model::View<bool>,
	) -> Result<(), LoweringError>;
}

/// The propagation context given to a propagator wrapped by [`Implied`].
///
/// The context exclusively borrows the propagation context of `E`, with
/// lifetime `'l`, for the lifetime `'a`. The borrow is stored as a pointer,
/// because [`ImpliedEngine`] cannot declare that `E::PropagationContext<'l>`
/// outlives `'a`, as the generic associated type of [`ReasoningEngine`] does
/// not have this bound.
///
/// See the [module documentation](self) for details.
pub struct ImpliedContext<'a, 'l, E: ReasoningEngine + 'static> {
	/// The borrowed propagation context of `E`.
	///
	/// This pointer is created from a `&'a mut E::PropagationContext<'l>` in
	/// [`ImpliedContext::new`], and is never copied out of the context.
	inner: NonNull<E::PropagationContext<'l>>,
	/// Marker for the lifetime of the borrow of `inner`.
	borrow: PhantomData<&'a mut ()>,
	/// The mode in which the wrapped propagator runs.
	mode: Mode<E::Atom>,
	/// Reusable storage for the collected reasons.
	buffer: Vec<E::Atom>,
}

/// The reasoning engine against which propagators wrapped by [`Implied`] are
/// run.
///
/// The lifetime `'l` is the lifetime of the propagation context of `E` that the
/// [`ImpliedContext`] borrows.
///
/// See the [module documentation](self) for details.
#[derive(Debug)]
pub struct ImpliedEngine<'l, E>(PhantomData<&'l E>);

/// A propagator that can be wrapped by [`Implied`].
///
/// See the [module documentation](self) for the requirements on the wrapped
/// propagator.
pub trait ImpliedPropagator {
	/// Whether [`Implied`] checks the propagator in speculative check mode
	/// (`true`), or in test check mode (`false`).
	const SPECULATE: bool;
}

/// The reason sink of an [`ImpliedContext`].
///
/// The reason is collected before it is written to the engine context, because
/// the reason closure is given the [`ImpliedContext`], which the engine context
/// cannot provide.
#[derive(Debug)]
pub struct ImpliedReasonSink<A> {
	/// The atoms of the reason.
	atoms: Vec<A>,
	/// The data given to [`DeferReasonActions::defer`], if the reason has been
	/// deferred.
	deferred: Option<u64>,
}

/// The mode in which an [`ImpliedContext`] runs the wrapped propagator.
#[derive(Debug)]
enum Mode<A> {
	/// The implication is `true`: changes are made, and the implication is
	/// added to their reasons.
	Enforce(A),
	/// The implication is undecided, and changes are made speculatively.
	Speculate,
	/// The implication is undecided, and changes are tested against the
	/// current domains, but not made. The first change that fails is recorded.
	Test(Option<FailedChange<A>>),
}

/// A reason collected by an [`ImpliedContext`], to be written to the reason
/// sink of the engine context.
struct Replay<'s, A> {
	/// The collected reason.
	reason: &'s ImpliedReasonSink<A>,
	/// The implication to add to a non-deferred reason, if any.
	implication: Option<A>,
}

/// A literal propagated during speculation.
#[derive(Clone, Copy, Debug)]
struct SpeculativeLit {
	/// The propagated literal.
	lit: RawLit,
	/// The integer decision and meaning of `lit`, if any.
	meaning: Option<(Decision<IntVal>, IntLitMeaning)>,
	/// The reason for `lit`, if any.
	reason: Option<EngineReason>,
}

/// The literals propagated during speculation, in the order in which they were
/// propagated.
#[derive(Debug)]
struct SpeculativeLits {
	/// The propagated literals.
	entries: Vec<SpeculativeLit>,
}

/// The conditions that contradict a change that requires `lit`, if `lit` is
/// `false` in the current state.
fn falsified<C>(ctx: &C, lit: Option<View<bool>>) -> Option<Vec<View<bool>>>
where
	View<bool>: BoolInspectionActions<C>,
{
	let lit = lit?;
	(lit.val(ctx) == Some(false)).then(|| vec![!lit])
}

/// Whether a literal with meaning `lhs` implies a literal with meaning `rhs`
/// (for the same integer decision).
fn implies(lhs: IntLitMeaning, rhs: IntLitMeaning) -> bool {
	use IntLitMeaning::*;

	match (lhs, rhs) {
		(Eq(i), Eq(j)) | (NotEq(i), NotEq(j)) => i == j,
		(Eq(i), NotEq(j)) => i != j,
		(Eq(i), GreaterEq(j)) | (GreaterEq(i), GreaterEq(j)) => i >= j,
		(Eq(i), Less(j)) => i < j,
		(GreaterEq(i), NotEq(j)) => j < i,
		(Less(i), Less(j)) => i <= j,
		(Less(i), NotEq(j)) => j >= i,
		_ => false,
	}
}

/// The least value in `domain` that is at least `val`, if any.
fn next_value(domain: &RangeList<IntVal>, val: IntVal) -> Option<IntVal> {
	domain
		.iter()
		.find(|r| *r.end() >= val)
		.map(|r| val.max(*r.start()))
}

/// The greatest value in `domain` that is at most `val`, if any.
fn prev_value(domain: &RangeList<IntVal>, val: IntVal) -> Option<IntVal> {
	domain
		.iter()
		.rev()
		.find(|r| *r.start() <= val)
		.map(|r| val.min(*r.end()))
}

/// Fix `implication` to `false`, because the constraint that it implies is
/// violated, and return [`SimplificationStatus::Subsumed`].
pub(crate) fn refute(
	ctx: &mut SimplificationContext<'_>,
	implication: model::View<bool>,
) -> Result<SimplificationStatus, Conflict<model::View<bool>>> {
	implication.fix(ctx, false, NO_REASON)?;
	Ok(SimplificationStatus::Subsumed)
}

/// The literal given to [`Propagator::explain`] for a failed change that
/// requires `lit`, as the engine does for a conflict.
///
/// The engine gives `true` for a change that is always false.
fn subject(lit: View<bool>) -> View<bool> {
	if lit == false.into() {
		true.into()
	} else {
		lit
	}
}

impl<'a, 'l, E> BoolInspectionActions<ImpliedContext<'a, 'l, E>> for Decision<bool>
where
	E: ReasoningEngine + 'static,
	Self: BoolInspectionActions<E::PropagationContext<'l>>,
{
	fn val(&self, ctx: &ImpliedContext<'a, 'l, E>) -> Option<bool> {
		self.val(ctx.inner())
	}
}

impl<'a, 'l, E> BoolPropagationActions<ImpliedContext<'a, 'l, E>> for Decision<bool>
where
	E: ReasoningEngine<Atom = View<bool>> + 'static,
	Self: BoolPropagationActions<E::PropagationContext<'l>>,
	View<bool>: BoolInspectionActions<E::PropagationContext<'l>>,
{
	fn fix(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: bool,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = BoolInspectionActions::val(self, ctx.inner()) == Some(val);
		let lit = View::from(if val { *self } else { !*self });
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.fix(inner, val, |_, sink| replay.write(sink)),
			|inner| falsified(inner, Some(lit)),
			|_| lit,
		)
	}
}

impl<'a, 'l, E> IntDecisionActions<ImpliedContext<'a, 'l, E>> for Decision<IntVal>
where
	E: ReasoningEngine + 'static,
	Self: IntDecisionActions<E::PropagationContext<'l>>,
{
	fn lit(&self, ctx: &mut ImpliedContext<'a, 'l, E>, meaning: IntLitMeaning) -> E::Atom {
		self.lit(ctx.inner_mut(), meaning)
	}
}

impl<'a, 'l, E> IntInspectionActions<ImpliedContext<'a, 'l, E>> for Decision<IntVal>
where
	E: ReasoningEngine + 'static,
	Self: IntInspectionActions<E::PropagationContext<'l>>,
{
	fn bounds(&self, ctx: &ImpliedContext<'a, 'l, E>) -> (IntVal, IntVal) {
		self.bounds(ctx.inner())
	}

	fn domain(&self, ctx: &ImpliedContext<'a, 'l, E>) -> IntSet {
		self.domain(ctx.inner())
	}

	fn in_domain(&self, ctx: &ImpliedContext<'a, 'l, E>, val: IntVal) -> bool {
		self.in_domain(ctx.inner(), val)
	}

	fn lit_meaning(&self, ctx: &ImpliedContext<'a, 'l, E>, lit: E::Atom) -> Option<IntLitMeaning> {
		self.lit_meaning(ctx.inner(), lit)
	}

	fn max(&self, ctx: &ImpliedContext<'a, 'l, E>) -> IntVal {
		self.max(ctx.inner())
	}

	fn max_lit(&self, ctx: &ImpliedContext<'a, 'l, E>) -> E::Atom {
		self.max_lit(ctx.inner())
	}

	fn min(&self, ctx: &ImpliedContext<'a, 'l, E>) -> IntVal {
		self.min(ctx.inner())
	}

	fn min_lit(&self, ctx: &ImpliedContext<'a, 'l, E>) -> E::Atom {
		self.min_lit(ctx.inner())
	}

	fn try_lit(&self, ctx: &ImpliedContext<'a, 'l, E>, meaning: IntLitMeaning) -> Option<E::Atom> {
		self.try_lit(ctx.inner(), meaning)
	}

	fn val(&self, ctx: &ImpliedContext<'a, 'l, E>) -> Option<IntVal> {
		self.val(ctx.inner())
	}
}

impl<'a, 'l, E> IntPropagationActions<ImpliedContext<'a, 'l, E>> for Decision<IntVal>
where
	E: ReasoningEngine<Atom = View<bool>> + 'static,
	Self: IntPropagationActions<E::PropagationContext<'l>>,
	View<bool>: BoolInspectionActions<E::PropagationContext<'l>>,
{
	fn fix(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let (min, max) = IntInspectionActions::bounds(self, ctx.inner());
		let meaning = IntLitMeaning::Eq(val);
		ctx.apply(
			min == val && max == val,
			reason,
			|inner, replay| self.fix(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				if val > max {
					Some(vec![self.max_lit(inner)])
				} else if val < min {
					Some(vec![self.min_lit(inner)])
				} else {
					falsified(inner, self.try_lit(inner, meaning))
				}
			},
			|inner| subject(self.lit(inner, meaning)),
		)
	}

	fn remove_val(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = !IntInspectionActions::in_domain(self, ctx.inner(), val);
		let meaning = IntLitMeaning::NotEq(val);
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.remove_val(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				// The change is not redundant, so `val` is in the domain.
				if IntInspectionActions::val(self, inner) == Some(val) {
					Some(vec![self.min_lit(inner), self.max_lit(inner)])
				} else {
					falsified(inner, self.try_lit(inner, meaning))
				}
			},
			|inner| subject(self.lit(inner, meaning)),
		)
	}

	fn tighten_max(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = val >= IntInspectionActions::max(self, ctx.inner());
		// The change is not redundant if it is tested, so `val` is less than
		// the upper bound, and adding one cannot overflow.
		let meaning = || IntLitMeaning::Less(val + 1);
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.tighten_max(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				if val < IntInspectionActions::min(self, inner) {
					Some(vec![self.min_lit(inner)])
				} else {
					falsified(inner, self.try_lit(inner, meaning()))
				}
			},
			|inner| subject(self.lit(inner, meaning())),
		)
	}

	fn tighten_min(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = val <= IntInspectionActions::min(self, ctx.inner());
		let meaning = IntLitMeaning::GreaterEq(val);
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.tighten_min(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				if val > IntInspectionActions::max(self, inner) {
					Some(vec![self.max_lit(inner)])
				} else {
					falsified(inner, self.try_lit(inner, meaning))
				}
			},
			|inner| subject(self.lit(inner, meaning)),
		)
	}
}

impl<P, B> Implied<P, B> {
	/// Create a new [`Implied`] propagator that enforces the constraint of
	/// `propagator` when `implication` is `true`.
	pub fn new(implication: B, propagator: P) -> Self {
		Self {
			implication,
			propagator,
		}
	}
}

impl<P> Implied<P, Decision<bool>> {
	/// Create a new [`Implied`] propagator and post it in the solver.
	///
	/// If `implication` is known to be `true`, then `propagator` is posted
	/// directly, and if it is known to be `false`, then nothing is posted.
	pub fn post<S>(solver: &mut S, implication: View<bool>, propagator: P)
	where
		S: PostingActions + ?Sized,
		P: DeepClone
			+ ImpliedPropagator
			+ Propagator<Engine>
			+ for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		match implication.0 {
			BoolView::Lit(implication) => {
				let _ = solver.add_propagator(Box::new(Self::new(implication, propagator)));
			}
			BoolView::Const(true) => {
				let _ = solver.add_propagator(Box::new(propagator));
			}
			BoolView::Const(false) => {}
		}
	}
}

impl<C: ImpliedConstraint> Constraint<Model> for Implied<C, model::View<bool>> {
	fn analyze(&self, ctx: &mut <Model as ReasoningEngine>::InitializationContext<'_>) {
		// The constraint is satisfied if the implication is `false`, so it
		// contributes negative polarity evidence for the implication. The
		// analysis of the constraint is used as it is, because it declares the
		// literal encoding that the constraint requires.
		self.implication.polarity(ctx, Polarity::Negative);
		Constraint::analyze(&self.propagator, ctx);
	}

	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
	) -> Result<SimplificationStatus, Conflict<model::View<bool>>> {
		match self.implication.val(ctx) {
			Some(true) => {
				let _ = ctx.post_constraint(self.propagator.clone());
				Ok(SimplificationStatus::Subsumed)
			}
			Some(false) => Ok(SimplificationStatus::Subsumed),
			None => ImpliedConstraint::simplify(&mut self.propagator, ctx, self.implication),
		}
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		ImpliedConstraint::to_solver(&self.propagator, slv, self.implication)
	}
}

impl<B, P> Propagator<Engine> for Implied<P, B>
where
	B: BoolSolverActions<Engine> + Not<Output = B>,
	P: DeepClone + ImpliedPropagator + for<'l> Propagator<ImpliedEngine<'l, Engine>>,
{
	fn advise_of_backtrack(&mut self, ctx: &mut State) {
		Propagator::<ImpliedEngine<'_, Engine>>::advise_of_backtrack(&mut self.propagator, ctx);
	}

	fn advise_of_bool_change(&mut self, ctx: &mut State, data: u64) -> bool {
		Propagator::<ImpliedEngine<'_, Engine>>::advise_of_bool_change(
			&mut self.propagator,
			ctx,
			data,
		)
	}

	fn advise_of_int_change(&mut self, ctx: &mut State, data: u64, event: IntEvent) -> bool {
		Propagator::<ImpliedEngine<'_, Engine>>::advise_of_int_change(
			&mut self.propagator,
			ctx,
			data,
			event,
		)
	}

	fn explain(
		&mut self,
		ctx: &mut State,
		lit: View<bool>,
		data: u64,
		reason: &mut EngineReasonSink<'_>,
	) {
		// Reasons are only deferred to this propagator in enforce mode, where
		// every reason must include the implication. Deferred reasons in check
		// mode are explained during propagation.
		Propagator::<ImpliedEngine<'_, Engine>>::explain(
			&mut self.propagator,
			ctx,
			lit,
			data,
			reason,
		);
		reason.push(self.implication.clone().into());
	}

	fn initialize(&mut self, ctx: &mut InitializationContext<'_>) {
		Propagator::<ImpliedEngine<'_, Engine>>::initialize(&mut self.propagator, ctx);
		self.implication.enqueue_when_fixed(ctx);
		// The check is run at the root, so that a conflict that follows from
		// the root alone propagates `!r` at the root, where it needs no
		// reason.
		ctx.enqueue_now(true);
	}

	#[tracing::instrument(name = "implied", target = "solver", level = "trace", skip(self, ctx))]
	fn propagate(&mut self, ctx: &mut SolvingContext<'_>) -> Result<(), Conflict<Decision<bool>>> {
		match self.implication.val(ctx) {
			Some(false) => return Ok(()),
			Some(true) => {
				let mode = Mode::Enforce(self.implication.clone().into());
				return Propagator::<ImpliedEngine<'_, Engine>>::propagate(
					&mut self.propagator,
					&mut ImpliedContext::new(ctx, mode),
				);
			}
			None => {}
		}
		let conditions = if P::SPECULATE {
			ImpliedEngine::speculate(ctx, &mut self.propagator)
		} else {
			ImpliedEngine::test(ctx, &mut self.propagator)
		};
		let Some(conditions) = conditions else {
			return Ok(());
		};
		// Conditions that do not hold can only result from reasons that rely on
		// more than the literals they contain, or from conditions that cannot
		// be resolved. Such a conflict cannot be explained, and is discarded.
		if !conditions.iter().all(|c| c.val(ctx) == Some(true)) {
			tracing::debug!(
				target: "solver",
				?conditions,
				"discarded implied conflict with conditions that do not hold"
			);
			return Ok(());
		}
		// A literal without a reason can only be propagated at the root. An
		// empty reason means that the conflict follows from the root alone,
		// which the check at the root missed (e.g., because check mode is not
		// complete). The constraint is then still enforced if `r` becomes
		// `true`, so the conflict is discarded.
		if conditions.is_empty() && ctx.state.trail.decision_level() > 0 {
			tracing::debug!(
				target: "solver",
				"discarded implied conflict with an empty reason above the root"
			);
			return Ok(());
		}
		(!self.implication.clone()).require(ctx, |_, reason| reason.extend(conditions))
	}

	fn update_initialization(&mut self, ctx: &mut InitializationContext<'_>) {
		Propagator::<ImpliedEngine<'_, Engine>>::update_initialization(&mut self.propagator, ctx);
	}
}

impl<P> Propagator<Model> for Implied<P, model::View<bool>>
where
	P: DeepClone + Propagator<Model>,
{
	// The advisors that `propagator` registers in its initialization are
	// forwarded to it.

	fn advise_of_backtrack(
		&mut self,
		ctx: &mut <Model as ReasoningEngine>::NotificationContext<'_>,
	) {
		self.propagator.advise_of_backtrack(ctx);
	}

	fn advise_of_bool_change(
		&mut self,
		ctx: &mut <Model as ReasoningEngine>::NotificationContext<'_>,
		data: u64,
	) -> bool {
		self.propagator.advise_of_bool_change(ctx, data)
	}

	fn advise_of_int_change(
		&mut self,
		ctx: &mut <Model as ReasoningEngine>::NotificationContext<'_>,
		data: u64,
		event: IntEvent,
	) -> bool {
		self.propagator.advise_of_int_change(ctx, data, event)
	}

	fn initialize(&mut self, ctx: &mut <Model as ReasoningEngine>::InitializationContext<'_>) {
		self.implication.enqueue_when_fixed(ctx);
		self.propagator.initialize(ctx);
	}

	fn propagate(
		&mut self,
		_: &mut <Model as ReasoningEngine>::PropagationContext<'_>,
	) -> Result<(), <Model as ReasoningEngine>::Conflict> {
		unreachable!("an implied model constraint is simplified, and is not propagated")
	}
}

impl<'a, 'l, E> ImpliedContext<'a, 'l, E>
where
	E: ReasoningEngine + 'static,
{
	/// Apply a change requested by the wrapped propagator.
	///
	/// If the change is not `redundant`, then the reason is collected and the
	/// change is made by `make`, with the collected reason.
	///
	/// In test check mode, the change is not made. Instead, `test` returns the
	/// conditions that contradict the change if it fails, and `None`
	/// otherwise. The reason is only collected if the change fails. The
	/// literal that the change requires is then given by `subject`, which is
	/// only called if the reason is deferred.
	fn apply(
		&mut self,
		redundant: bool,
		reason: impl FnOnce(&mut Self, &mut ImpliedReasonSink<E::Atom>),
		make: impl FnOnce(
			&mut E::PropagationContext<'l>,
			Replay<'_, E::Atom>,
		) -> Result<(), E::Conflict>,
		test: impl FnOnce(&mut E::PropagationContext<'l>) -> Option<Vec<E::Atom>>,
		subject: impl FnOnce(&mut E::PropagationContext<'l>) -> E::Atom,
	) -> Result<(), E::Conflict> {
		if redundant {
			return Ok(());
		}
		let failure = match self.mode {
			Mode::Test(_) => match test(self.inner_mut()) {
				Some(failure) => Some(failure),
				None => return Ok(()),
			},
			Mode::Enforce(_) | Mode::Speculate => None,
		};
		let mut sink = ImpliedReasonSink {
			atoms: mem::take(&mut self.buffer),
			deferred: None,
		};
		reason(self, &mut sink);
		if let Some(failure) = failure {
			// The conflict returned to the propagator only ends its
			// propagation: `!r` is propagated from the recorded change.
			let conflict = self.inner_mut().declare_conflict(|_, conflict| {
				Replay {
					reason: &sink,
					implication: None,
				}
				.write(conflict);
				conflict.extend(failure.iter().cloned());
			});
			let subject = sink.deferred.map(|_| subject(self.inner_mut()));
			if let Mode::Test(failed @ None) = &mut self.mode {
				*failed = Some(FailedChange {
					reason: sink,
					subject,
					failure,
				});
			}
			return Err(conflict);
		}
		let implication = match &self.mode {
			Mode::Enforce(implication) => Some(implication.clone()),
			Mode::Speculate | Mode::Test(_) => None,
		};
		let result = make(
			self.inner_mut(),
			Replay {
				reason: &sink,
				implication,
			},
		);
		self.buffer = sink.atoms;
		self.buffer.clear();
		result
	}

	/// Access the borrowed propagation context of `E`.
	fn inner(&self) -> &E::PropagationContext<'l> {
		// SAFETY: `inner` was created from a `&'a mut` borrow in `Self::new`,
		// which is valid and exclusive for `'a`. `Self` cannot outlive `'a`,
		// and the returned borrow is bound to the borrow of `self`.
		unsafe { self.inner.as_ref() }
	}

	/// Mutably access the borrowed propagation context of `E`.
	fn inner_mut(&mut self) -> &mut E::PropagationContext<'l> {
		// SAFETY: See `Self::inner`. The returned borrow is bound to the
		// exclusive borrow of `self`.
		unsafe { self.inner.as_mut() }
	}

	/// Create a new context in the given `mode` that borrows the propagation
	/// context of `E`.
	fn new(ctx: &'a mut E::PropagationContext<'l>, mode: Mode<E::Atom>) -> Self {
		Self {
			inner: NonNull::from(ctx),
			borrow: PhantomData,
			mode,
			buffer: Vec::new(),
		}
	}
}

impl<E> DecisionActions for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	fn num_conflicts(&self) -> u64 {
		self.inner().num_conflicts()
	}
}

impl<E> PropagationActions for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
	E::Atom: From<bool>,
{
	fn declare_conflict(
		&mut self,
		reason: impl FnOnce(&mut Self, &mut ImpliedReasonSink<E::Atom>),
	) -> E::Conflict {
		let result = self.apply(
			false,
			reason,
			|inner, replay| Err(inner.declare_conflict(|_, sink| replay.write(sink))),
			|_| Some(Vec::new()),
			// The engine gives `true` for a conflict without a subject.
			|_| true.into(),
		);
		match result {
			Ok(()) => unreachable!("a declared conflict is never redundant"),
			Err(conflict) => conflict,
		}
	}
}

impl<E> PropagationContext for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	type Conflict = E::Conflict;
	type ReasonSink<'b> = ImpliedReasonSink<E::Atom>;
}

impl<E> ReasoningContext for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	type Atom = E::Atom;
}

impl<E> TrailingActions for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	fn set_trailed<T: Bytes>(&mut self, i: Trailed<T>, v: T) -> T {
		debug_assert!(
			!matches!(self.mode, Mode::Test(_)),
			"a propagator wrapped by `Implied` must not change trailed state in test check mode"
		);
		self.inner_mut().set_trailed(i, v)
	}

	fn trailed<T: Bytes>(&self, i: Trailed<T>) -> T {
		self.inner().trailed(i)
	}
}

impl<E> fmt::Debug for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
	for<'b> E::PropagationContext<'b>: fmt::Debug,
{
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.debug_struct("ImpliedContext")
			.field("inner", self.inner())
			.field("mode", &self.mode)
			.finish()
	}
}

impl ImpliedEngine<'_, Engine> {
	/// Resolve the `conflict` returned by `propagator` in check mode into
	/// conditions that held before speculation began, when the propagation
	/// queue had length `queue_len`.
	///
	/// Each speculatively propagated literal in the conflict is replaced by its
	/// reason. A deferred reason is explained by `propagator` in the state just
	/// before the literal was propagated, or in the current state for the
	/// conflict itself. A condition that was not propagated, but that is
	/// implied by speculatively propagated literals, is first replaced by
	/// those literals.
	///
	/// The resulting conditions might not hold after the speculative changes
	/// are undone, if a reason is not sound or if a condition cannot be
	/// resolved.
	fn resolve<P>(
		ctx: &mut SolvingContext<'_>,
		queue_len: usize,
		conflict: Conflict<Decision<bool>>,
		propagator: &mut P,
	) -> Vec<View<bool>>
	where
		P: for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		let speculative = SpeculativeLits::new(ctx.state, queue_len);

		// The conflict is collected as a clause of literals that are `false`.
		let mut clause: Vec<RawLit> = Vec::new();
		if let Some((head, prop, data)) = conflict.extend_clause(&mut clause) {
			debug_assert_eq!(prop as usize, ctx.current_prop.index());
			Propagator::<ImpliedEngine<'_, Engine>>::explain(
				propagator,
				ctx.state,
				head,
				data,
				&mut EngineReasonSink(ClauseBuilder::new(&mut clause)),
			);
		}
		let mut causes: Vec<RawLit> = Vec::new();
		for lit in clause {
			speculative.causes(ctx.state, speculative.entries.len(), lit, &mut causes);
		}
		let mut pending: FxHashSet<RawLit> = causes.drain(..).collect();

		let mut reason: Vec<RawLit> = Vec::new();
		for (i, entry) in speculative.entries.iter().enumerate().rev() {
			if !pending.remove(&!entry.lit) {
				continue;
			}
			// Move the trail to the state just before `entry.lit` was
			// propagated, in which its reason holds. Literals assigned later
			// are then unassigned, and are resolved from the domains.
			ctx.state.trail.goto_assign_lit(entry.lit);
			reason.clear();
			if let Some((prop, data)) = entry
				.reason
				.and_then(|r| r.extend_clause(&ctx.state.trail.reason_trail, &mut reason))
			{
				debug_assert_eq!(prop as usize, ctx.current_prop.index());
				Propagator::<ImpliedEngine<'_, Engine>>::explain(
					propagator,
					ctx.state,
					Decision(entry.lit).into(),
					data,
					&mut EngineReasonSink(ClauseBuilder::new(&mut reason)),
				);
			}
			for &lit in &reason {
				speculative.causes(ctx.state, i, lit, &mut causes);
			}
			pending.extend(causes.drain(..));
		}
		// Restore the trail, which `goto_assign_lit` moved, before the
		// speculative changes are undone.
		ctx.state.trail.reset_to_trail_head();

		let mut pending: Vec<RawLit> = pending.into_iter().collect();
		pending.sort_unstable_by_key(|&lit| i32::from(lit));
		pending
			.into_iter()
			.map(|lit| !View::from(Decision(lit)))
			.collect()
	}

	/// Run `propagator` in speculative check mode, and undo all its changes
	/// before returning.
	///
	/// The changes are made as usual, except that they are not communicated
	/// to other propagators or to the SAT solver. New literals, and the
	/// clauses that define them, are not undone. If `propagator` asked to be
	/// advised of backtracking, then it is advised after the changes are
	/// undone.
	///
	/// Returns the resolved conditions of the conflict (see [`Self::resolve`])
	/// if `propagator` returns a conflict.
	fn speculate<P>(ctx: &mut SolvingContext<'_>, propagator: &mut P) -> Option<Vec<View<bool>>>
	where
		P: for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		let level = ctx.state.trail.decision_level() as usize;
		let queue_len = ctx.state.propagation_queue.len();
		// The temporary decision level is only known to the trail, so that
		// backtracking does not affect the queues of the engine.
		ctx.state.trail.notify_new_decision_level();
		let result = Propagator::<ImpliedEngine<'_, Engine>>::propagate(
			propagator,
			&mut ImpliedContext::new(ctx, Mode::Speculate),
		);
		let conditions = result
			.err()
			.map(|conflict| Self::resolve(ctx, queue_len, conflict, propagator));
		// Speculative propagations are never communicated: removing them from
		// the propagation queue ensures that no advisor is notified.
		ctx.state.propagation_queue.truncate(queue_len);
		ctx.state.trail.notify_backtrack(level);
		if ctx.state.notify_of_backtrack.contains(&ctx.current_prop) {
			Propagator::<ImpliedEngine<'_, Engine>>::advise_of_backtrack(propagator, ctx.state);
		}
		conditions
	}

	/// Run `propagator` in test check mode, where its changes are not made.
	///
	/// Returns the conditions of the first change that fails, if any: its
	/// reason, and the conditions that contradict it.
	fn test<P>(ctx: &mut SolvingContext<'_>, propagator: &mut P) -> Option<Vec<View<bool>>>
	where
		P: for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		let mut implied_ctx = ImpliedContext::new(ctx, Mode::Test(None));
		// The first failed change is recorded, so the result is not needed.
		let _ = Propagator::<ImpliedEngine<'_, Engine>>::propagate(propagator, &mut implied_ctx);
		let Mode::Test(failed) = implied_ctx.mode else {
			unreachable!("the mode of the context does not change")
		};
		let FailedChange {
			reason,
			subject,
			failure,
		} = failed?;
		let mut conditions = reason.atoms;
		conditions.extend(failure);
		if let Some(data) = reason.deferred {
			let subject = subject.expect("the subject is recorded for a deferred reason");
			let mut clause: Vec<RawLit> = Vec::new();
			Propagator::<ImpliedEngine<'_, Engine>>::explain(
				propagator,
				ctx.state,
				subject,
				data,
				&mut EngineReasonSink(ClauseBuilder::new(&mut clause)),
			);
			conditions.extend(clause.into_iter().map(|lit| !View::from(Decision(lit))));
		}
		Some(conditions)
	}
}

impl<'l, E> ReasoningEngine for ImpliedEngine<'l, E>
where
	E: ReasoningEngine + 'static,
	E::Atom: From<bool>,
{
	type Atom = E::Atom;
	type Conflict = E::Conflict;
	type ExplanationContext<'a> = E::ExplanationContext<'a>;
	type InitializationContext<'a> = E::InitializationContext<'a>;
	type NotificationContext<'a> = E::NotificationContext<'a>;
	type PropagationContext<'a> = ImpliedContext<'a, 'l, E>;

	type ReasonSink<'a> = E::ReasonSink<'a>;
}

impl<A> DeferReasonActions<A> for ImpliedReasonSink<A> {
	fn defer(&mut self, data: u64) {
		self.deferred = Some(data);
	}
}

impl<A> Extend<A> for ImpliedReasonSink<A> {
	fn extend<T: IntoIterator<Item = A>>(&mut self, iter: T) {
		self.atoms.extend(iter);
	}
}

impl<A> ReasonActions<A> for ImpliedReasonSink<A> {
	fn push(&mut self, atom: A) {
		self.atoms.push(atom);
	}

	fn reserve(&mut self, additional: usize) {
		self.atoms.reserve(additional);
	}
}

impl<A: Clone> Replay<'_, A> {
	/// Write the collected reason to the reason sink of the engine context.
	fn write(self, sink: &mut impl DeferReasonActions<A>) {
		match self.reason.deferred {
			// `Implied::explain` adds the implication to a deferred reason.
			Some(data) => sink.defer(data),
			None => {
				sink.extend(self.reason.atoms.iter().cloned());
				if let Some(implication) = self.implication {
					sink.push(implication);
				}
			}
		}
	}
}

impl SpeculativeLits {
	/// Find the literals that caused the condition of `clause_lit` (its
	/// negation) to hold just before the entry at index `before` was
	/// propagated, and push them (negated) to `causes`.
	///
	/// The trail must be in the state just before the entry at index `before`
	/// was propagated.
	///
	/// A condition that is not assigned on the trail can still hold, because
	/// it is implied by speculative changes to an integer decision (e.g., `x >=
	/// 2` after a speculative `x >= 3`). During normal search, the SAT solver
	/// assigns such literals, but it does not run during speculation. Such a
	/// condition is replaced by literals that imply it (see
	/// [`Self::resolve`]). Any other condition, or a condition that cannot be
	/// resolved, is pushed unchanged.
	fn causes(&self, state: &State, before: usize, clause_lit: RawLit, causes: &mut Vec<RawLit>) {
		let condition = !clause_lit;
		if state.trail.sat_value(condition).is_none()
			&& let Some((iv, meaning)) = state.get_int_lit_meaning(Decision(condition))
			&& self.resolve(state, before, iv, meaning, causes)
		{
			return;
		}
		causes.push(clause_lit);
	}

	/// Find a single literal that shows that `iv` satisfies `meaning` just
	/// before the entry at index `before` was propagated.
	///
	/// Returns `Some(None)` if `meaning` holds for the domain of `iv`,
	/// `Some(Some(lit))` for the negation `lit` of such a literal, and `None`
	/// if no such literal is found. The literal is the literal for `meaning`,
	/// the literal for a bound of `iv`, or the latest entry before `before`
	/// that implies `meaning`. The trail must be as described in
	/// [`Self::causes`].
	fn direct(
		&self,
		state: &State,
		before: usize,
		iv: Decision<IntVal>,
		meaning: IntLitMeaning,
	) -> Option<Option<RawLit>> {
		let assigned = |bv: View<bool>| match bv.0 {
			BoolView::Const(b) => b.then_some(None),
			BoolView::Lit(lit) => {
				(state.trail.sat_value(lit.0) == Some(true)).then_some(Some(!lit.0))
			}
		};
		let decision = &state.int_vars[iv.idx()];
		if let Some(cause) = decision.try_lit(meaning).and_then(|(bv, _)| assigned(bv)) {
			return Some(cause);
		}
		// A literal for `meaning` might not be assigned, but be implied by a
		// bound that was assigned before speculation, e.g., `x >= 3` by `x >=
		// 5`.
		let (min, max) = decision.bounds(&state.trail);
		if implies(IntLitMeaning::GreaterEq(min), meaning)
			&& let Some(cause) = assigned(decision.lower_bound_lit(&state.trail))
		{
			return Some(cause);
		}
		if max
			.checked_add(1)
			.is_some_and(|v| implies(IntLitMeaning::Less(v), meaning))
			&& let Some(cause) = assigned(decision.upper_bound_lit(&state.trail))
		{
			return Some(cause);
		}
		self.entries[..before]
			.iter()
			.rev()
			.find(|e| matches!(e.meaning, Some((jv, m)) if jv == iv && implies(m, meaning)))
			.map(|e| Some(!e.lit))
	}

	/// Create the list of the literals propagated since the propagation queue
	/// had length `queue_len`.
	fn new(state: &State, queue_len: usize) -> Self {
		let entries: Vec<SpeculativeLit> = state
			.propagation_queue
			.iter()
			.skip(queue_len)
			.map(|p| SpeculativeLit {
				lit: p.lit,
				meaning: state.get_int_lit_meaning(Decision(p.lit)),
				reason: p.reason,
			})
			.collect();
		Self { entries }
	}

	/// Push (negated) literals to `causes` that show that `iv` satisfies
	/// `meaning` just before the entry at index `before` was propagated.
	/// Returns `false`, and leaves `causes` unchanged, if no such literals are
	/// found.
	///
	/// A literal is first found by [`Self::direct`]. Otherwise, the bounds are
	/// resolved using the clauses that define `[x = v]` in terms of the order
	/// literals `[x >= v]` and `[x < v + 1]`, which the SAT solver uses to
	/// propagate in normal search. The rules are as follows.
	///
	/// - `x = v` holds if `x >= v` and `x < v + 1` hold.
	/// - `x < v` holds if `x != w` and `x < w + 1` hold, where `w` is the least
	///   value in the domain of `x` that is at least `v`.
	/// - `x >= v` holds if `x != w` and `x >= w` hold, where `w` is the
	///   greatest value in the domain of `x` that is less than `v`.
	///
	/// The bounds are resolved by iteration over the values in the domain, so
	/// that the cost does not depend on the size of holes in the domain.
	fn resolve(
		&self,
		state: &State,
		before: usize,
		iv: Decision<IntVal>,
		meaning: IntLitMeaning,
		causes: &mut Vec<RawLit>,
	) -> bool {
		let len = causes.len();
		let resolved = match meaning {
			IntLitMeaning::Eq(v) => {
				if let Some(cause) = self.direct(state, before, iv, meaning) {
					causes.extend(cause);
					true
				} else {
					self.resolve_bound(state, before, iv, IntLitMeaning::GreaterEq(v), causes)
						&& v.checked_add(1).is_none_or(|u| {
							self.resolve_bound(state, before, iv, IntLitMeaning::Less(u), causes)
						})
				}
			}
			IntLitMeaning::NotEq(_) => self
				.direct(state, before, iv, meaning)
				.map(|cause| causes.extend(cause))
				.is_some(),
			IntLitMeaning::GreaterEq(_) | IntLitMeaning::Less(_) => {
				self.resolve_bound(state, before, iv, meaning, causes)
			}
		};
		if !resolved {
			causes.truncate(len);
		}
		resolved
	}

	/// Push (negated) literals to `causes` that show that `iv` satisfies the
	/// `GreaterEq` or `Less` meaning `bound`. See [`Self::resolve`].
	///
	/// Returns `false` if no such literals are found, possibly after it pushed
	/// some literals to `causes`.
	fn resolve_bound(
		&self,
		state: &State,
		before: usize,
		iv: Decision<IntVal>,
		mut bound: IntLitMeaning,
		causes: &mut Vec<RawLit>,
	) -> bool {
		let domain = &state.int_vars[iv.idx()].domain;
		// Every iteration moves `bound` strictly towards the far end of the
		// domain, where it holds trivially.
		loop {
			if let Some(cause) = self.direct(state, before, iv, bound) {
				causes.extend(cause);
				return true;
			}
			// The bound does not hold trivially (see `direct`), so `v` is
			// within the domain, and `w` exists. The value `w` is the domain
			// value next to the bound, so the bound holds if `x != w` and the
			// bound past `w` hold. No bound past `w` is needed if `w` is the
			// greatest value that an integer can take.
			let (w, next) = match bound {
				IntLitMeaning::GreaterEq(v) => {
					let w =
						prev_value(domain, v - 1).expect("`v` is greater than the domain minimum");
					(w, Some(IntLitMeaning::GreaterEq(w)))
				}
				IntLitMeaning::Less(v) => {
					let w = next_value(domain, v).expect("`v` is at most the domain maximum");
					(w, w.checked_add(1).map(IntLitMeaning::Less))
				}
				_ => unreachable!("only bounds are resolved"),
			};
			let Some(cause) = self.direct(state, before, iv, IntLitMeaning::NotEq(w)) else {
				return false;
			};
			causes.extend(cause);
			let Some(next) = next else {
				return true;
			};
			bound = next;
		}
	}
}

impl<'a, 'l, E> BoolPropagationActions<ImpliedContext<'a, 'l, E>> for View<bool>
where
	E: ReasoningEngine<Atom = View<bool>> + 'static,
	Decision<bool>: BoolPropagationActions<ImpliedContext<'a, 'l, E>>,
{
	fn fix(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: bool,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		match self.0 {
			BoolView::Lit(lit) => lit.fix(ctx, val, reason),
			BoolView::Const(b) => b.fix(ctx, val, reason),
		}
	}
}

#[cfg(test)]
mod tests {
	use std::{cell::Cell, rc::Rc};

	use expect_test::expect;
	use pindakaas::Lit as RawLit;
	use rangelist::RangeList;
	use rustc_hash::FxHashSet;
	use tracing_test::traced_test;

	use crate::{
		DeepClone, IntSet, IntVal,
		actions::{
			BoolPropagationActions, ConstructionActions, DeferReasonActions, InitActions,
			IntDecisionActions, IntEvent, IntInspectionActions, IntPropCond, PostingActions,
			PropagationActions, ReasonActions, ReasoningEngine, Trailed, TrailingActions,
		},
		constraints::{
			BoolSolverActions, IntSolverActions, NO_REASON, Propagator,
			int_abs::IntAbsBounds,
			int_linear::IntLinearLessEqBounds,
			meta_implied::{
				Implied, ImpliedEngine, ImpliedPropagator, implies, next_value, prev_value,
			},
			reason_ty,
		},
		helpers::overflow::OverflowImpossible,
		solver::{
			AnyView, Decision, IntLitMeaning, LiteralStrategy, Solver, Value, View, engine::Engine,
			queue::PriorityLevel, solving_context::SolvingContext, view::boolean::BoolView,
		},
	};

	/// A sound propagator for `(z >= 1 -> x >= 4) /\ (y >= 1 -> x <= 2)`. Its
	/// second change fails against the speculative lower bound of `x`, while
	/// the literal of the change is not assigned.
	#[derive(Clone, Debug, DeepClone)]
	struct BoundConflict<I> {
		/// Whether `x` is fixed to 2, or its upper bound is tightened to 2.
		fix: bool,
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that triggers the second change.
		y: I,
		/// The decision variable that triggers the first change.
		z: I,
	}

	/// A sound propagator for the conjunction of `z >= 1 -> x >= 3`, `x >= 2
	/// -> w >= 1`, `w >= 1 -> x >= 4`, and `w >= 1 -> y <= 0`. The reason of
	/// its change to `w` uses a literal that holds after its first change to
	/// `x`, but that is not the literal that the change propagated. Its second
	/// change to `x` also implies that literal.
	#[derive(Clone, Debug, DeepClone)]
	struct ChainOfChanges<I> {
		/// The decision variable that is changed by the conditions on `x`.
		w: I,
		/// The decision variable that is changed twice.
		x: I,
		/// The decision variable that conflicts once `w >= 1`.
		y: I,
		/// The decision variable that triggers the first change of `x`.
		z: I,
	}

	/// A wrapper that selects the check mode of the wrapped propagator, so that
	/// the same propagator can be tested in both check modes.
	#[derive(Clone, Debug, DeepClone)]
	struct CheckMode<P, const SPECULATE: bool>(P);

	/// A propagator for `x <= 0` that counts the times it is advised of a
	/// backtrack.
	#[derive(Clone, Debug, DeepClone)]
	struct CountBacktracks<I> {
		/// The number of times the propagator was advised of a backtrack.
		count: Rc<Cell<usize>>,
		/// The decision variable that is tightened.
		x: I,
	}

	/// A sound propagator for `y >= 1 -> x <= 0` that counts the number of
	/// times that the reason of its change is collected.
	#[derive(Clone, Debug, DeepClone)]
	struct CountReasons<I> {
		/// The number of times that the reason is collected.
		count: Rc<Cell<usize>>,
		/// The decision variable that is changed.
		x: I,
	}

	/// A sound propagator for `y >= 1 -> x >= 4`, with a deferred reason. Its
	/// explanation checks that it is given the literal `x >= 4`.
	#[derive(Clone, Debug, DeepClone)]
	struct DeferredFailure<I> {
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that triggers the change.
		y: I,
	}

	/// A sound propagator for `(z >= 1 -> x = 3) /\ (x = 3 -> y <= 0)` that
	/// fixes `x` by tightening its bounds to 3, or (if `remove`) to 2 and 4
	/// before it removes 2 and 4. Its conflict uses the literal `x = 3`, which
	/// is only implied by the changes together.
	#[derive(Clone, Debug, DeepClone)]
	struct EqFromBounds<I> {
		/// Whether the bounds of `x` are tightened to 2 and 4, and 2 and 4 are
		/// removed.
		remove: bool,
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that conflicts once `x = 3`.
		y: I,
		/// The decision variable that triggers the change of `x`.
		z: I,
	}

	/// A sound propagator for `(z >= 1 -> x = 3) /\ (x = 3 -> w >= 1) /\ (w >=
	/// 1 -> y <= 0)`. It fixes `x` by its bounds and removals as
	/// [`EqFromBounds`], changes `w` with the reason `x = 3`, and only then
	/// fixes `x` to 3. The reason of the change to `w` must be resolved in the
	/// state before `x` is fixed.
	#[derive(Clone, Debug, DeepClone)]
	struct FixAfterUse<I> {
		/// The decision variable that is changed with the reason `x = 3`.
		w: I,
		/// The decision variable that is fixed to 3.
		x: I,
		/// The decision variable that conflicts once `w >= 1`.
		y: I,
		/// The decision variable that triggers the changes of `x`.
		z: I,
	}

	/// A sound propagator for `y >= 1 -> b`.
	#[derive(Clone, Debug, DeepClone)]
	struct FixBool<B, I> {
		/// The Boolean decision that is fixed.
		b: B,
		/// The decision variable that triggers the change.
		y: I,
	}

	/// A sound propagator for `(z >= 1 -> x = 3) /\ (y >= 1 -> x != 3)` (if
	/// `remove`), or `(z >= 1 -> x >= 3) /\ (y >= 1 -> x <= 2)`. It fixes the
	/// literal for `x = 3` or `x >= 3`, which does not change the bounds of
	/// `x`, before it changes `x`.
	#[derive(Clone, Debug, DeepClone)]
	struct FixLitThenChange<I> {
		/// Whether the literal `x = 3` is fixed, and 3 is then removed.
		remove: bool,
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that triggers the change of `x`.
		y: I,
		/// The decision variable that triggers the fixed literal.
		z: I,
	}

	/// A sound propagator for `(z >= 1 -> x >= 2) /\ (y >= 1 -> x < 2)` (if
	/// `up`), or `(z >= 1 -> x < 2) /\ (y >= 1 -> x >= 2)`, where the domain of
	/// `x` is `{0, 1, h, h + 1}`. It removes the values of `x` one at a time,
	/// and its conflict uses the literal `x >= 2` or `x < 2`.
	#[derive(Clone, Debug, DeepClone)]
	struct HoleConflict<I> {
		/// The start of the second range in the domain of `x`.
		h: IntVal,
		/// Whether the conflict uses `x >= 2`, or `x < 2`.
		up: bool,
		/// The decision variable with a hole in its domain.
		x: I,
		/// The decision variable that conflicts once the values are removed.
		y: I,
		/// The decision variable that triggers the removal of the values.
		z: I,
	}

	/// A sound propagator for `(z >= 1 -> x = 3) /\ (x >= 3 -> y <= 0)` (if
	/// `fix`), or `(z >= 1 -> x >= 3) /\ (x >= 2 -> y <= 0)`. Its conflict
	/// uses literals that hold after its change to `x`, but that are not the
	/// literal that the change propagated.
	#[derive(Clone, Debug, DeepClone)]
	struct ImpliedByOwnChange<I> {
		/// Whether `x` is fixed to 3, or its lower bound is tightened to 3.
		fix: bool,
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that conflicts once `x` is changed.
		y: I,
		/// The decision variable that triggers the change of `x`.
		z: I,
	}

	/// An unsound propagator that raises a conflict when `y >= 1`, with the
	/// reason `y >= 1 /\ x >= 1`, also if `x >= 1` does not hold.
	#[derive(Clone, Debug, DeepClone)]
	struct InvalidReason<I> {
		/// The decision variable in the reason that does not hold.
		x: I,
		/// The decision variable that triggers the conflict.
		y: I,
	}

	/// A sound propagator for `(y >= 1 /\ z >= 1) -> false` that tightens the
	/// lower bound of `x` to a value outside its domain, with a deferred
	/// reason. Its explanation checks that it is given `true` as the literal,
	/// as the engine does for a change that is always false.
	#[derive(Clone, Debug, DeepClone)]
	struct OutOfDomain<I> {
		/// The decision variable that is changed.
		x: I,
		/// The first decision variable of the conflict.
		y: I,
		/// The second decision variable of the conflict.
		z: I,
	}

	/// A sound propagator for `(z >= 1 -> x >= 1) /\ (x >= 1 -> y <= 0)` that,
	/// after it has tightened `x` (with a deferred reason), relies on that
	/// change when it explains a conflict.
	#[derive(Clone, Debug, DeepClone)]
	struct RelyOnOwnChange<I> {
		/// The decision variable that is tightened.
		x: I,
		/// The decision variable that conflicts once `x >= 1`.
		y: I,
		/// The decision variable that triggers the tightening of `x`.
		z: I,
	}

	/// A sound propagator for `y >= 1 -> x != 3`.
	#[derive(Clone, Debug, DeepClone)]
	struct RemoveThree<I> {
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that triggers the change.
		y: I,
	}

	/// A propagator that changes trailed state when it propagates.
	#[derive(Clone, Debug, DeepClone)]
	struct SetTrailed {
		/// The trailed state that is changed.
		state: Trailed<i64>,
	}

	/// A propagator that enforces `x <= max` at the highest priority.
	#[derive(Clone, Debug, DeepClone)]
	struct TightenMax<I> {
		/// The decision variable whose upper bound is tightened.
		x: I,
		/// The upper bound enforced on `x`.
		max: IntVal,
	}

	/// A sound propagator for `(x >= 3 /\ y >= 1) -> false`. Its conflict uses
	/// the literal `x >= 3`, which is not assigned, while a stronger bound of
	/// `x` holds before speculation.
	#[derive(Clone, Debug, DeepClone)]
	struct WeakBound<I> {
		/// The decision variable of the weak literal.
		x: I,
		/// The decision variable that triggers the conflict.
		y: I,
	}

	/// Enumerate all solutions and check that each satisfies `r -> c`, where
	/// `c` is given by `pred`, and that their number is `expected`.
	fn assert_half_reified(
		slv: Solver,
		decisions: &[View<IntVal>],
		r: View<bool>,
		pred: impl Fn(&[IntVal]) -> bool,
		expected: usize,
	) {
		let count = Cell::new(0);
		let mut all = vec![AnyView::from(r)];
		all.extend(decisions.iter().map(|&v| AnyView::from(v)));
		slv.assert_all_solutions(&all, |sol| {
			count.set(count.get() + 1);
			let Value::Bool(r) = sol[0] else {
				unreachable!()
			};
			let vals: Vec<IntVal> = sol[1..]
				.iter()
				.map(|v| match v {
					Value::Int(i) => *i,
					Value::Bool(_) => unreachable!(),
				})
				.collect();
			!r || pred(&vals)
		});
		assert_eq!(count.get(), expected);
	}

	/// Post [`Implied`] for the propagator created by `make` from `y` and `z`,
	/// where `y >= 1` and `z >= 1` hold at the root. Check that check mode
	/// propagates `!r` with the reason `y >= 1 /\ z >= 1`.
	fn assert_resolved<P>(make: impl FnOnce(&mut Solver, View<IntVal>, View<IntVal>) -> P)
	where
		P: DeepClone + Propagator<Engine> + for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		assert_resolved_with(true, make);
	}

	/// As [`assert_resolved`], in speculative check mode if `speculate`, and in
	/// test check mode otherwise.
	fn assert_resolved_with<P>(
		speculate: bool,
		make: impl FnOnce(&mut Solver, View<IntVal>, View<IntVal>) -> P,
	) where
		P: DeepClone + Propagator<Engine> + for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		// Domains of size two would be represented by Boolean decisions.
		let y = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		let propagator = make(&mut slv, y, z);
		post_implied(&mut slv, speculate, r.into(), propagator);
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let z_ge_1 = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([y_ge_1, z_ge_1]));
	}

	/// Create a new integer decision with eager order literals.
	fn int_decision(slv: &mut Solver, min: IntVal, max: IntVal) -> View<IntVal> {
		int_decision_with(slv, min..=max, LiteralStrategy::Eager)
	}

	/// Create a new integer decision with the given order literal strategy.
	fn int_decision_with(
		slv: &mut Solver,
		domain: impl Into<IntSet>,
		strategy: LiteralStrategy,
	) -> View<IntVal> {
		slv.new_int_decision(domain.into())
			.order_literals(strategy)
			.view()
	}

	/// Create a linear propagator enforcing `sum(terms) <= max`.
	fn linear_le(
		terms: Vec<View<IntVal>>,
		max: IntVal,
	) -> IntLinearLessEqBounds<OverflowImpossible, View<IntVal>> {
		IntLinearLessEqBounds::new(terms, max)
	}

	/// Post [`Implied`] in speculative check mode if `speculate`, and in test
	/// check mode otherwise.
	fn post_implied<P>(slv: &mut Solver, speculate: bool, r: View<bool>, propagator: P)
	where
		P: DeepClone + Propagator<Engine> + for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		if speculate {
			Implied::post(slv, r, CheckMode::<_, true>(propagator));
		} else {
			Implied::post(slv, r, CheckMode::<_, false>(propagator));
		}
	}

	/// Run the next propagator at the root, and return the literals it
	/// propagated together with their (non-deferred) reasons.
	fn propagate_next_with_reasons(slv: &mut Solver) -> Vec<(View<bool>, Vec<View<bool>>)> {
		let (mut actions, mut engine) = slv.as_parts_mut();
		let engine = &mut *engine;
		SolvingContext::new(&mut actions, &mut engine.state)
			.run_next_propagator(&mut engine.propagators)
			.unwrap();
		let state = &mut engine.state;
		state
			.propagation_queue
			.drain(..)
			.map(|p| {
				// Reasons are stored as clauses, i.e., negated.
				let mut clause: Vec<RawLit> = Vec::new();
				if let Some(reason) = p.reason {
					let lazy = reason.extend_clause(&state.trail.reason_trail, &mut clause);
					assert!(lazy.is_none(), "unexpected deferred reason");
				}
				let reason = clause
					.into_iter()
					.map(|l| !View::from(Decision(l)))
					.collect();
				(View::from(Decision(p.lit)), reason)
			})
			.collect()
	}
	#[test]
	#[traced_test]
	fn test_implied_abs_sat() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let a = int_decision(&mut slv, -2, 2);
			let b = int_decision(&mut slv, -2, 2);
			let BoolView::Lit(origin_positive) = a.lit(&mut slv, IntLitMeaning::GreaterEq(0)).0
			else {
				unreachable!()
			};
			let abs = IntAbsBounds {
				origin: a,
				abs: b,
				origin_positive,
			};
			post_implied(&mut slv, speculate, r.into(), abs);

			// 25 solutions with `r = false`, and 5 with `r = true`.
			assert_half_reified(slv, &[a, b], r.into(), |v| v[0].abs() == v[1], 30);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_chain_sat() {
		for speculate in [false, true] {
			for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
				let mut slv = Solver::default();
				let r = slv.new_bool_decision();
				let w = int_decision_with(&mut slv, 0..=2, strategy);
				let x = int_decision_with(&mut slv, 0..=5, strategy);
				let y = int_decision_with(&mut slv, 0..=2, strategy);
				let z = int_decision_with(&mut slv, 0..=2, strategy);
				post_implied(&mut slv, speculate, r.into(), ChainOfChanges { w, x, y, z });

				// 162 solutions with `r = false`, and 18 with `r = true`.
				assert_half_reified(
					slv,
					&[w, x, y, z],
					r.into(),
					|v| {
						let [w, x, y, z] = [v[0], v[1], v[2], v[3]];
						(z < 1 || x >= 3)
							&& (x < 2 || w >= 1)
							&& (w < 1 || x >= 4)
							&& (w < 1 || y <= 0)
					},
					180,
				);
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_advise_of_backtrack() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 2);
		let count = Rc::new(Cell::new(0));
		post_implied(
			&mut slv,
			true,
			r.into(),
			CountBacktracks {
				count: Rc::clone(&count),
				x,
			},
		);

		// The speculative `x <= 0` is undone, and the propagator is advised.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, Vec::new());
		assert_eq!(x.bounds(&slv), (0, 2));
		assert_eq!(count.get(), 1);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_bound_conflict() {
		// The failed change of the upper bound, or the failed fix, is resolved
		// using the speculative lower bound `x >= 4`.
		for fix in [false, true] {
			assert_resolved(|slv, y, z| {
				let x = int_decision(slv, 0, 5);
				BoundConflict { fix, x, y, z }
			});
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_chain() {
		// The `x >= 2` in the reason for `w >= 1` is resolved using `x >= 3`,
		// the change made before `w >= 1`, and not `x >= 4`.
		assert_resolved(|slv, y, z| {
			let w = int_decision(slv, 0, 2);
			let x = int_decision(slv, 0, 5);
			ChainOfChanges { w, x, y, z }
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_conflict() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = int_decision(&mut slv, 2, 3);
			let y = int_decision(&mut slv, 2, 3);
			post_implied(&mut slv, speculate, r.into(), linear_le(vec![x, y], 3));

			// The linear propagator defers the reason for its conflict, which
			// is resolved eagerly to propagate `!r`. All conditions hold at the
			// root, so the reason is empty.
			let propagated = propagate_next_with_reasons(&mut slv);
			assert_eq!(propagated, vec![(View::from(!r), Vec::new())]);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_conflict_lazy() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = slv
				.new_int_decision(0..=5)
				.order_literals(LiteralStrategy::Lazy)
				.view();
			let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x, max: 2 }));
			post_implied(&mut slv, speculate, r.into(), linear_le(vec![-x], -4));

			let propagated = slv.propagate_next().unwrap();
			assert_eq!(propagated, vec![x.lit(&mut slv, IntLitMeaning::Less(3))]);
			// The literal for the conflicting `x >= 4` is not assigned, because
			// the SAT solver does not propagate it from `x <= 2` during
			// speculation. In both modes, the conflict is explained using `x <=
			// 2` instead.
			let x_le_2 = x.lit(&mut slv, IntLitMeaning::Less(3));
			let propagated = propagate_next_with_reasons(&mut slv);
			assert_eq!(propagated, vec![(View::from(!r), vec![x_le_2])]);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_deferred_failure() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = int_decision(&mut slv, 0, 5);
			let y = int_decision(&mut slv, 0, 2);
			let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x, max: 2 }));
			let _ =
				PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
			post_implied(&mut slv, speculate, r.into(), DeferredFailure { x, y });
			let x_le_2 = x.lit(&mut slv, IntLitMeaning::Less(3));
			let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
			let _ = slv.propagate_next().unwrap();
			let _ = slv.propagate_next().unwrap();

			let propagated = propagate_next_with_reasons(&mut slv);
			assert_eq!(propagated.len(), 1);
			assert_eq!(propagated[0].0, View::from(!r));
			let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
			assert_eq!(reason, FxHashSet::from_iter([x_le_2, y_ge_1]));
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_eq_from_bounds() {
		// No single speculative change implies `x = 3`. It is resolved using
		// `x >= 3` and `x < 4`.
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 5);
			EqFromBounds {
				remove: false,
				x,
				y,
				z,
			}
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_eq_from_removal() {
		// As `test_implied_check_eq_from_bounds`, where `x >= 3` is resolved
		// using `x != 2` and `x >= 2`, and `x < 4` using `x != 4` and `x < 5`.
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 5);
			EqFromBounds {
				remove: true,
				x,
				y,
				z,
			}
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_fix_after_use() {
		assert_resolved(|slv, y, z| {
			let w = int_decision(slv, 0, 2);
			let x = int_decision(slv, 0, 5);
			FixAfterUse { w, x, y, z }
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_fix_lit_then_remove() {
		// The removal of 3 fails because `x = 3` is false on the trail, while
		// the bounds of `x` do not change.
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 5);
			FixLitThenChange {
				remove: true,
				x,
				y,
				z,
			}
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_fix_lit_then_tighten() {
		// The change `x <= 2` fails because `x >= 3` is true on the trail,
		// while the bounds of `x` do not change.
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 5);
			FixLitThenChange {
				remove: false,
				x,
				y,
				z,
			}
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_holes() {
		// The resolution of `x >= 2` or `x < 2` does not depend on the size of
		// the hole in the domain of `x`.
		let h = 1_000_000;
		for up in [false, true] {
			assert_resolved(|slv, y, z| {
				let x = int_decision_with(
					slv,
					IntSet::from_iter([0..=1, h..=h + 1]),
					LiteralStrategy::Eager,
				);
				HoleConflict { h, up, x, y, z }
			});
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_implied_by_fix() {
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 5);
			ImpliedByOwnChange { fix: true, x, y, z }
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_implied_by_tighten() {
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 5);
			ImpliedByOwnChange {
				fix: false,
				x,
				y,
				z,
			}
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_invalid_reason() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = int_decision(&mut slv, 0, 2);
			let y = int_decision(&mut slv, 1, 2);
			post_implied(&mut slv, speculate, r.into(), InvalidReason { x, y });

			// The reason contains `x >= 1`, which does not hold, so the
			// conflict is discarded.
			let propagated = propagate_next_with_reasons(&mut slv);
			assert_eq!(propagated, Vec::new());
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_out_of_domain() {
		for speculate in [false, true] {
			assert_resolved_with(speculate, |slv, y, z| {
				let x = int_decision(slv, 0, 5);
				OutOfDomain { x, y, z }
			});
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_resolve() {
		// The conflict uses the speculative `x >= 1`, which is replaced by its
		// (deferred) reason `z >= 1`.
		assert_resolved(|slv, y, z| {
			let x = int_decision(slv, 0, 2);
			RelyOnOwnChange { x, y, z }
		});
	}

	#[test]
	#[traced_test]
	fn test_implied_check_undone() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 1);
		let y = int_decision(&mut slv, 0, 1);
		let z = int_decision(&mut slv, 0, 1);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		post_implied(&mut slv, true, r.into(), RelyOnOwnChange { x, y, z });
		let _ = slv.propagate_next().unwrap();

		// `x >= 1` and `y <= 0` are propagated speculatively, without a
		// conflict, so both are undone.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, Vec::new());
		assert_eq!(x.bounds(&slv), (0, 1));
		assert_eq!(y.bounds(&slv), (0, 1));
	}

	#[test]
	#[traced_test]
	fn test_implied_check_weak_bound() {
		for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = int_decision_with(&mut slv, 0..=9, strategy);
			let y = int_decision(&mut slv, 0, 2);
			let _ =
				PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -x, max: -5 }));
			let _ =
				PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
			post_implied(&mut slv, true, r.into(), WeakBound { x, y });
			let x_ge_5 = x.lit(&mut slv, IntLitMeaning::GreaterEq(5));
			let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
			let _ = slv.propagate_next().unwrap();
			let _ = slv.propagate_next().unwrap();

			// The literal `x >= 3` is resolved by `x >= 5`.
			let propagated = propagate_next_with_reasons(&mut slv);
			assert_eq!(propagated.len(), 1);
			assert_eq!(propagated[0].0, View::from(!r));
			let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
			assert_eq!(reason, FxHashSet::from_iter([x_ge_5, y_ge_1]));
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_const() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let x = int_decision(&mut slv, 0, 2);
			let y = int_decision(&mut slv, 0, 2);
			post_implied(&mut slv, speculate, true.into(), linear_le(vec![x, y], 2));
			post_implied(&mut slv, speculate, false.into(), linear_le(vec![x, y], 0));

			slv.expect_solutions(
				&[x, y],
				expect![[r#"
	    0, 0
	    0, 1
	    0, 2
	    1, 0
	    1, 1
	    2, 0"#]],
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_enforce_no_backtrack() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let x = int_decision(&mut slv, 0, 2);
			let z = int_decision(&mut slv, 0, 2);
			let r = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
			let _ =
				PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
			let count = Rc::new(Cell::new(0));
			post_implied(
				&mut slv,
				speculate,
				r,
				CountBacktracks {
					count: Rc::clone(&count),
					x,
				},
			);
			let _ = slv.propagate_next().unwrap();

			// In enforce mode, `x <= 0` is kept, and nothing is undone.
			let _ = slv.propagate_next().unwrap();
			assert_eq!(x.bounds(&slv), (0, 0));
			assert_eq!(count.get(), 0);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_eq_from_bounds_sat() {
		for speculate in [false, true] {
			for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
				for remove in [false, true] {
					let mut slv = Solver::default();
					let r = slv.new_bool_decision();
					let x = int_decision_with(&mut slv, 0..=5, strategy);
					let y = int_decision_with(&mut slv, 0..=2, strategy);
					let z = int_decision_with(&mut slv, 0..=2, strategy);
					post_implied(
						&mut slv,
						speculate,
						r.into(),
						EqFromBounds { remove, x, y, z },
					);

					// 54 solutions with `r = false`. With `r = true`, `z = 0`
					// and not both `x = 3` and `y >= 1` (16), or `z >= 1`, `x =
					// 3`, and `y = 0` (2).
					assert_half_reified(
						slv,
						&[x, y, z],
						r.into(),
						|v| (v[2] < 1 || v[0] == 3) && (v[0] != 3 || v[1] <= 0),
						72,
					);
				}
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_fix_lit_then_change_sat() {
		for speculate in [false, true] {
			for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
				for remove in [false, true] {
					let mut slv = Solver::default();
					let r = slv.new_bool_decision();
					let x = int_decision_with(&mut slv, 0..=5, strategy);
					let y = int_decision_with(&mut slv, 0..=2, strategy);
					let z = int_decision_with(&mut slv, 0..=2, strategy);
					post_implied(
						&mut slv,
						speculate,
						r.into(),
						FixLitThenChange { remove, x, y, z },
					);

					// 54 solutions with `r = false`, and 18 with `r = true`.
					assert_half_reified(
						slv,
						&[x, y, z],
						r.into(),
						|v| {
							if remove {
								(v[2] < 1 || v[0] == 3) && (v[1] < 1 || v[0] != 3)
							} else {
								(v[2] < 1 || v[0] >= 3) && (v[1] < 1 || v[0] <= 2)
							}
						},
						72,
					);
				}
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_holes_sat() {
		for speculate in [false, true] {
			let h = 10;
			for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
				for up in [false, true] {
					let mut slv = Solver::default();
					let r = slv.new_bool_decision();
					let x = int_decision_with(
						&mut slv,
						IntSet::from_iter([0..=1, h..=h + 1]),
						strategy,
					);
					let y = int_decision_with(&mut slv, 0..=2, strategy);
					let z = int_decision_with(&mut slv, 0..=2, strategy);
					post_implied(
						&mut slv,
						speculate,
						r.into(),
						HoleConflict { h, up, x, y, z },
					);

					// 36 solutions with `r = false`, and 12 with `r = true`.
					assert_half_reified(
						slv,
						&[x, y, z],
						r.into(),
						|v| (v[2] < 1 || (v[0] >= 2) == up) && (v[1] < 1 || (v[0] < 2) == up),
						48,
					);
				}
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_implied_by_own_change_sat() {
		for speculate in [false, true] {
			for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
				for fix in [false, true] {
					let mut slv = Solver::default();
					let r = slv.new_bool_decision();
					let x = int_decision_with(&mut slv, 0..=5, strategy);
					let y = int_decision_with(&mut slv, 0..=2, strategy);
					let z = int_decision_with(&mut slv, 0..=2, strategy);
					post_implied(
						&mut slv,
						speculate,
						r.into(),
						ImpliedByOwnChange { fix, x, y, z },
					);

					// 54 solutions with `r = false`. With `r = true` and `z =
					// 0`, all 18 except those with `y >= 1` and `x >= 3` (6) or
					// `x >= 2` (8). With `r = true` and `z >= 1`, `y = 0` and
					// `x = 3` (2) or `x >= 3` (6).
					let threshold = if fix { 3 } else { 2 };
					assert_half_reified(
						slv,
						&[x, y, z],
						r.into(),
						|v| {
							(v[2] < 1 || if fix { v[0] == 3 } else { v[0] >= 3 })
								&& (v[0] < threshold || v[1] < 1)
						},
						if fix { 68 } else { 70 },
					);
				}
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_linear_sat() {
		for speculate in [false, true] {
			for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
				let mut slv = Solver::default();
				let r = slv.new_bool_decision();
				let x = int_decision_with(&mut slv, 0..=3, strategy);
				let y = int_decision_with(&mut slv, 0..=3, strategy);
				let z = int_decision_with(&mut slv, 0..=3, strategy);
				post_implied(&mut slv, speculate, r.into(), linear_le(vec![x, y, z], 4));

				// 64 solutions with `r = false`, and 32 with `r = true`.
				assert_half_reified(
					slv,
					&[x, y, z],
					r.into(),
					|v| v.iter().sum::<IntVal>() <= 4,
					96,
				);
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_rely_on_own_change_sat() {
		// Only in speculative check mode: in test check mode, the conflict
		// relies on the change `x >= 1`, which is not made, and is unsound.
		for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = int_decision_with(&mut slv, 0..=2, strategy);
			let y = int_decision_with(&mut slv, 0..=2, strategy);
			let z = int_decision_with(&mut slv, 0..=2, strategy);
			post_implied(&mut slv, true, r.into(), RelyOnOwnChange { x, y, z });

			// 27 solutions with `r = false`. With `r = true`, `z = 0` and `x =
			// 0` (3), or `x >= 1` and `y = 0` (6).
			assert_half_reified(
				slv,
				&[x, y, z],
				r.into(),
				|v| (v[2] < 1 || v[0] >= 1) && (v[0] < 1 || v[1] <= 0),
				36,
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_test_count_reasons() {
		for speculate in [false, true] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let x = int_decision(&mut slv, 0, 2);
			let count = Rc::new(Cell::new(0));
			post_implied(
				&mut slv,
				speculate,
				r.into(),
				CountReasons {
					count: Rc::clone(&count),
					x,
				},
			);

			// The change does not fail, so its reason is only collected when
			// it is made speculatively.
			let propagated = propagate_next_with_reasons(&mut slv);
			assert_eq!(propagated, Vec::new());
			assert_eq!(count.get(), usize::from(speculate));
			assert_eq!(x.bounds(&slv), (0, 2));
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_test_fix_bool() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let b_int = int_decision(&mut slv, 0, 2);
		let y = int_decision(&mut slv, 0, 2);
		let b = b_int.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: b_int, max: 0 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		post_implied(&mut slv, false, r.into(), FixBool { b, y });
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		// Fixing `b` fails, because `b` is `false`.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([!b, y_ge_1]));
	}

	#[test]
	#[traced_test]
	fn test_implied_test_own_changes() {
		// The conflict only follows from the changes of the propagator itself,
		// so it is not found in test check mode.
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let w = int_decision(&mut slv, 0, 2);
		let x = int_decision(&mut slv, 0, 5);
		let y = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		post_implied(&mut slv, false, r.into(), ChainOfChanges { w, x, y, z });
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, Vec::new());
		assert_eq!(x.bounds(&slv), (0, 5));
	}

	#[test]
	#[traced_test]
	fn test_implied_test_remove_last() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 5);
		let y = int_decision(&mut slv, 0, 2);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x, max: 3 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -x, max: -3 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		post_implied(&mut slv, false, r.into(), RemoveThree { x, y });
		let x_ge_3 = x.lit(&mut slv, IntLitMeaning::GreaterEq(3));
		let x_le_3 = x.lit(&mut slv, IntLitMeaning::Less(4));
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		for _ in 0..3 {
			let _ = slv.propagate_next().unwrap();
		}

		// The removal of the only value left in the domain fails.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([x_ge_3, x_le_3, y_ge_1]));
	}

	#[cfg(debug_assertions)]
	#[test]
	#[should_panic(expected = "must not change trailed state in test check mode")]
	fn test_implied_test_set_trailed() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let state = ConstructionActions::new_trailed(&mut slv, 0);
		post_implied(&mut slv, false, r.into(), SetTrailed { state });
		let _ = slv.propagate_next();
	}

	#[test]
	fn test_implies() {
		use IntLitMeaning::*;

		let meanings = |v| [Eq(v), NotEq(v), GreaterEq(v), Less(v)];
		let holds = |m: IntLitMeaning, x: IntVal| match m {
			Eq(v) => x == v,
			NotEq(v) => x != v,
			GreaterEq(v) => x >= v,
			Less(v) => x < v,
		};
		for i in 0..4 {
			for j in 0..4 {
				for lhs in meanings(i) {
					for rhs in meanings(j) {
						// Compare against implication over a range of values
						// that includes all relevant cases.
						let expected = (-2..6).all(|x| !holds(lhs, x) || holds(rhs, x));
						assert_eq!(implies(lhs, rhs), expected, "{lhs:?} -> {rhs:?}");
					}
				}
			}
		}
	}

	#[test]
	fn test_next_prev_value() {
		let domain = RangeList::from_iter([0..=1, 5..=6]);
		let next: Vec<_> = (-1..=8).map(|v| next_value(&domain, v)).collect();
		assert_eq!(
			next,
			[0, 0, 1, 5, 5, 5, 5, 6]
				.into_iter()
				.map(Some)
				.chain([None, None])
				.collect::<Vec<_>>()
		);
		let prev: Vec<_> = (-1..=8).map(|v| prev_value(&domain, v)).collect();
		assert_eq!(
			prev,
			[
				None,
				Some(0),
				Some(1),
				Some(1),
				Some(1),
				Some(1),
				Some(5),
				Some(6),
				Some(6),
				Some(6)
			]
		);
	}

	impl<E, I> Propagator<E> for BoundConflict<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 4, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
			}
			if self.y.min(ctx) >= 1 {
				if self.fix {
					self.x.fix(ctx, 2, |ctx, reason| {
						reason.push(self.y.min_lit(ctx));
					})?;
				} else {
					self.x.tighten_max(ctx, 2, |ctx, reason| {
						reason.push(self.y.min_lit(ctx));
					})?;
				}
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for ChainOfChanges<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.w.enqueue_when(ctx, IntPropCond::LowerBound);
			self.x.enqueue_when(ctx, IntPropCond::LowerBound);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 3, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
			}
			if self.x.min(ctx) >= 2 {
				self.w.tighten_min(ctx, 1, |ctx, reason| {
					reason.push(self.x.lit(ctx, IntLitMeaning::GreaterEq(2)));
				})?;
			}
			if self.w.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 4, |ctx, reason| {
					reason.push(self.w.min_lit(ctx));
				})?;
				self.y.tighten_max(ctx, 0, |ctx, reason| {
					reason.push(self.w.min_lit(ctx));
				})?;
			}
			Ok(())
		}
	}

	impl<P, const SPECULATE: bool> ImpliedPropagator for CheckMode<P, SPECULATE> {
		const SPECULATE: bool = SPECULATE;
	}

	impl<E, P, const SPECULATE: bool> Propagator<E> for CheckMode<P, SPECULATE>
	where
		E: ReasoningEngine,
		P: DeepClone + Propagator<E>,
	{
		fn advise_of_backtrack(&mut self, ctx: &mut E::NotificationContext<'_>) {
			self.0.advise_of_backtrack(ctx);
		}

		fn advise_of_bool_change(
			&mut self,
			ctx: &mut E::NotificationContext<'_>,
			data: u64,
		) -> bool {
			self.0.advise_of_bool_change(ctx, data)
		}

		fn advise_of_int_change(
			&mut self,
			ctx: &mut E::NotificationContext<'_>,
			data: u64,
			event: IntEvent,
		) -> bool {
			self.0.advise_of_int_change(ctx, data, event)
		}

		fn explain(
			&mut self,
			ctx: &mut E::ExplanationContext<'_>,
			lit: E::Atom,
			data: u64,
			reason: &mut E::ReasonSink<'_>,
		) {
			self.0.explain(ctx, lit, data, reason);
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			self.0.initialize(ctx);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			self.0.propagate(ctx)
		}

		fn update_initialization(&mut self, ctx: &mut E::InitializationContext<'_>) {
			self.0.update_initialization(ctx);
		}
	}

	impl<E, I> Propagator<E> for CountBacktracks<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn advise_of_backtrack(&mut self, _: &mut E::NotificationContext<'_>) {
			self.count.set(self.count.get() + 1);
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.advise_on_backtrack();
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			self.x.tighten_max(ctx, 0, NO_REASON)
		}
	}

	impl<E, I> Propagator<E> for CountReasons<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			self.x.tighten_max(ctx, 0, |_, _| {
				self.count.set(self.count.get() + 1);
			})
		}
	}

	impl<E, I> Propagator<E> for DeferredFailure<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn explain(
			&mut self,
			ctx: &mut E::ExplanationContext<'_>,
			lit: E::Atom,
			_: u64,
			reason: &mut E::ReasonSink<'_>,
		) {
			assert_eq!(
				self.x.lit_meaning(ctx, lit),
				Some(IntLitMeaning::GreaterEq(4)),
				"expected `x >= 4` as the literal"
			);
			reason.push(self.y.min_lit(ctx));
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.y.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 4, |_, reason| reason.defer(0))?;
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for EqFromBounds<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::Domain);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				let (min, max) = if self.remove { (2, 4) } else { (3, 3) };
				self.x.tighten_min(ctx, min, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
				self.x.tighten_max(ctx, max, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
				if self.remove {
					for v in [2, 4] {
						self.x.remove_val(ctx, v, |ctx, reason| {
							reason.push(self.z.min_lit(ctx));
						})?;
					}
				}
			}
			// Without the SAT solver, the bounds of `x` stay 2 and 4 after 2
			// and 4 are removed.
			let (min, max) = self.x.bounds(ctx);
			let fixed = (min..=max).filter(|&v| self.x.in_domain(ctx, v)).eq([3]);
			if self.y.min(ctx) >= 1 && fixed {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.x.lit(ctx, IntLitMeaning::Eq(3)));
				}));
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for FixAfterUse<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 2, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
				self.x.tighten_max(ctx, 4, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
				for v in [2, 4] {
					self.x.remove_val(ctx, v, |ctx, reason| {
						reason.push(self.z.min_lit(ctx));
					})?;
				}
				self.w.tighten_min(ctx, 1, |ctx, reason| {
					reason.push(self.x.lit(ctx, IntLitMeaning::Eq(3)));
				})?;
				self.x.fix(ctx, 3, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
			}
			if self.y.min(ctx) >= 1 && self.w.min(ctx) >= 1 {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.w.min_lit(ctx));
				}));
			}
			Ok(())
		}
	}

	impl<B, E, I> Propagator<E> for FixBool<B, I>
	where
		B: BoolSolverActions<E>,
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.y.min(ctx) >= 1 {
				self.b.fix(ctx, true, |ctx, reason| {
					reason.push(self.y.min_lit(ctx));
				})?;
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for FixLitThenChange<I>
	where
		E: ReasoningEngine,
		E::Atom: BoolSolverActions<E>,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			self.x.enqueue_when(ctx, IntPropCond::Domain);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				let meaning = if self.remove {
					IntLitMeaning::Eq(3)
				} else {
					IntLitMeaning::GreaterEq(3)
				};
				self.x.lit(ctx, meaning).fix(ctx, true, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
			}
			if self.y.min(ctx) >= 1 {
				let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
				});
				if self.remove {
					self.x.remove_val(ctx, 3, reason)?;
				} else {
					self.x.tighten_max(ctx, 2, reason)?;
				}
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for HoleConflict<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			self.x.enqueue_when(ctx, IntPropCond::Domain);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			let (removed, meaning) = if self.up {
				([0, 1], IntLitMeaning::GreaterEq(2))
			} else {
				([self.h, self.h + 1], IntLitMeaning::Less(2))
			};
			if self.z.min(ctx) >= 1 {
				for v in removed {
					self.x.remove_val(ctx, v, |ctx, reason| {
						reason.push(self.z.min_lit(ctx));
					})?;
				}
			}
			if self.y.min(ctx) >= 1 && removed.iter().all(|&v| !self.x.in_domain(ctx, v)) {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.x.lit(ctx, meaning));
				}));
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for ImpliedByOwnChange<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::Bounds);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				});
				if self.fix {
					self.x.fix(ctx, 3, reason)?;
				} else {
					self.x.tighten_min(ctx, 3, reason)?;
				}
			}
			// After a speculative `x = 3` (if `fix`) or `x >= 3`, the literal
			// `x >= 3` or `x >= 2` (respectively) was not propagated directly.
			let threshold = if self.fix { 3 } else { 2 };
			if self.y.min(ctx) >= 1 && self.x.min(ctx) >= threshold {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.x.lit(ctx, IntLitMeaning::GreaterEq(threshold)));
				}));
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for InvalidReason<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.y.min(ctx) >= 1 {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.x.lit(ctx, IntLitMeaning::GreaterEq(1)));
				}));
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for OutOfDomain<I>
	where
		E: ReasoningEngine,
		E::Atom: From<bool> + PartialEq,
		I: IntSolverActions<E>,
	{
		fn explain(
			&mut self,
			ctx: &mut E::ExplanationContext<'_>,
			lit: E::Atom,
			_: u64,
			reason: &mut E::ReasonSink<'_>,
		) {
			assert!(lit == true.into(), "expected `true` as the literal");
			reason.push(self.y.min_lit(ctx));
			reason.push(self.z.min_lit(ctx));
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.y.min(ctx) >= 1 && self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 10, |_, reason| reason.defer(0))?;
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for RelyOnOwnChange<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn explain(
			&mut self,
			ctx: &mut E::ExplanationContext<'_>,
			_: E::Atom,
			_: u64,
			reason: &mut E::ReasonSink<'_>,
		) {
			// The engine explains in the state before `x >= 1` was propagated.
			assert_eq!(self.x.min(ctx), 0);
			reason.push(self.z.min_lit(ctx));
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::LowerBound);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 1, |_, reason| reason.defer(0))?;
				if self.y.min(ctx) >= 1 {
					// Sound only because `x >= 1` was propagated above.
					return Err(ctx.declare_conflict(|ctx, reason| {
						reason.push(self.y.min_lit(ctx));
						reason.push(self.x.min_lit(ctx));
					}));
				}
			}
			if self.x.min(ctx) >= 1 {
				self.y.tighten_max(ctx, 0, |ctx, reason| {
					reason.push(self.x.min_lit(ctx));
				})?;
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for RemoveThree<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.y.min(ctx) >= 1 {
				self.x.remove_val(ctx, 3, |ctx, reason| {
					reason.push(self.y.min_lit(ctx));
				})?;
			}
			Ok(())
		}
	}

	impl<E: ReasoningEngine> Propagator<E> for SetTrailed {
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			let _ = ctx.set_trailed(self.state, 1);
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for TightenMax<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Highest);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			self.x.tighten_max(ctx, self.max, NO_REASON)
		}
	}

	impl<E, I> Propagator<E> for WeakBound<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::LowerBound);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.x.min(ctx) >= 3 && self.y.min(ctx) >= 1 {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.x.lit(ctx, IntLitMeaning::GreaterEq(3)));
					reason.push(self.y.min_lit(ctx));
				}));
			}
			Ok(())
		}
	}
}
