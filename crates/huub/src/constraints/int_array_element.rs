//! Structures and algorithms for the integer array element constraint, which
//! enforces that a resulting variable equals an element of an array of integer
//! values or decision variables, chosen by an index variable.

use std::iter::once;

use itertools::Itertools;
use rustc_hash::FxHashMap;

use crate::{
	DeepClone, IntSet, IntVal,
	actions::{
		ConstructionActions, InitActions, IntAnalyzeActions, IntDecisionActions,
		IntInspectionActions, IntPropCond, IntSimplificationActions, PostingActions, ReasonActions,
		ReasoningContext, ReasoningEngine, SimplificationActions, Trailed, TrailingActions,
	},
	constraints::{
		Conflict, Constraint, IntModelActions, IntSolverActions, NO_REASON, Propagator,
		SimplificationStatus,
		int_linear::IntLinear,
		meta_implied::{Implied, ImpliedConstraint, ImpliedPropagator, refute},
	},
	lower::{LoweringContext, LoweringError},
	model::{SimplificationContext, View},
	solver::{self, BoolView, IntLitMeaning, engine::Engine, queue::PriorityLevel},
};

/// Bounds consistent propagator for the `array_element` constraint with an
/// array of integer decision variables.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntArrayElementBounds<I1, I2, I3> {
	/// Array of variables from which the element is selected
	vars: Vec<I1>,
	/// Variable that represent the index of the selected variable
	pub(crate) index: I2,
	/// Variable that represent the result of the selection
	result: I3,
	/// The index of the variable that supports the lower bound of the result
	min_support: Trailed<usize>,
	/// The index of the variable that supports the upper bound of the result
	max_support: Trailed<usize>,
}

/// Representation of the `array_element` constraint with an array of integer
/// values within a model.
///
/// This constraint enforces that a result integer decision variable takes the
/// value equal the element of the given array of integer values at the given
/// index decision variable.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntValArrayElement<I1, I2>(pub(crate) IntArrayElementBounds<IntVal, I1, I2>);

impl<I1, I2, I3> IntArrayElementBounds<I1, I2, I3> {
	/// Create a new [`ArrayVarIntElementBounds`] propagator and post it in the
	/// solver.
	pub(crate) fn new<E>(engine: &mut E, collection: Vec<I1>, index: I2, result: I3) -> Self
	where
		E: ConstructionActions + ReasoningContext + ?Sized,
		I1: IntInspectionActions<E>,
		I2: IntInspectionActions<E>,
	{
		// Initialize the min_support and max_support variables
		let mut min_support = None;
		let mut max_support = None;
		let mut min_lb = IntVal::MAX;
		let mut max_ub = IntVal::MIN;
		for i in index
			.domain(engine)
			.iter()
			.flatten()
			.filter(|&v| v >= 0 && v < collection.len() as IntVal)
		{
			let i = i as usize;
			let (lb, ub) = collection[i].bounds(engine);
			if min_support.is_none() || lb < min_lb {
				min_support = Some(i);
				min_lb = lb;
			}
			if max_support.is_none() || ub > max_ub {
				max_support = Some(i);
				max_ub = ub;
			}
		}
		let min_support = engine.new_trailed(min_support.unwrap());
		let max_support = engine.new_trailed(max_support.unwrap());

		Self {
			vars: collection.clone(),
			result,
			index,
			min_support,
			max_support,
		}
	}

	/// Create a new [`IntArrayElementBounds`] propagator and post it in the
	/// solver.
	pub fn post<E>(
		solver: &mut E,
		collection: Vec<I1>,
		index: I2,
		result: I3,
	) -> Result<(), E::Conflict>
	where
		E: PostingActions + ?Sized,
		I1: IntSolverActions<Engine> + IntDecisionActions<E>,
		I2: IntSolverActions<Engine> + IntDecisionActions<E>,
		I3: IntSolverActions<Engine>,
	{
		Self::post_clauses(solver, &collection, &index, None)?;

		let me = Self::new(solver, collection, index, result);
		solver.add_propagator(Box::new(me));

		Ok(())
	}

	/// Post the clauses that restrict the index to the bounds of the array.
	///
	/// If `guard` is given, then it is added to each clause, so the clauses are
	/// only enforced if `guard` is `false`.
	fn post_clauses<E>(
		solver: &mut E,
		collection: &[I1],
		index: &I2,
		guard: Option<E::Atom>,
	) -> Result<(), E::Conflict>
	where
		E: PostingActions + ?Sized,
		I2: IntDecisionActions<E>,
	{
		let index_ub = index.lit(solver, IntLitMeaning::Less(collection.len() as IntVal));
		let index_lb = index.lit(solver, IntLitMeaning::GreaterEq(0));
		solver.add_clause(guard.iter().cloned().chain([index_ub]))?;
		solver.add_clause(guard.into_iter().chain([index_lb]))?;
		Ok(())
	}
}

impl<E, I1, I2, I3> Constraint<E> for IntArrayElementBounds<I1, I2, I3>
where
	E: ReasoningEngine,
	for<'a> E::PropagationContext<'a>: SimplificationActions<Target = E>,
	I1: IntModelActions<E>,
	I2: IntModelActions<E>,
	I3: IntModelActions<E>,
	View<IntVal>: IntModelActions<E>,
	IntVal: IntModelActions<E>,
{
	fn analyze(&self, ctx: &mut E::InitializationContext<'_>) {
		// The element propagator requires the direct encoding of the index. A
		// constant index resolves to no decision and is a no-op.
		let index: View<IntVal> = self.index.clone().into();
		index.request_direct_eager(ctx);
	}

	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		// Constrain the index to be within the bounds of the array
		self.index.tighten_min(ctx, 0, NO_REASON)?;
		self.index
			.tighten_max(ctx, self.vars.len() as IntVal - 1, NO_REASON)?;

		self.propagate(ctx)?;

		// Unify if every possible index selects the same element (e.g. if the
		// index is fixed).
		let first = self.index.min(ctx) as usize;
		if self
			.index
			.domain(ctx)
			.iter()
			.flatten()
			.all(|i| self.vars[i as usize] == self.vars[first])
		{
			self.vars[first]
				.clone()
				.into()
				.unify(ctx, self.result.clone())?;
			return Ok(SimplificationStatus::Subsumed);
		} else if self.vars.iter().all(|v| v.val(ctx).is_some()) {
			let vars = self.vars.iter().map(|v| v.val(ctx).unwrap()).collect_vec();
			let rewrite = IntValArrayElement(IntArrayElementBounds {
				vars,
				index: self.index.clone(),
				result: self.result.clone(),
				min_support: self.min_support,
				max_support: self.max_support,
			});
			ctx.post_constraint(rewrite);
			return Ok(SimplificationStatus::Subsumed);
		}

		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, ctx: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let array = self
			.vars
			.iter()
			.map(|v| ctx.solver_view(v.clone().into()))
			.collect();
		let result = ctx.solver_view(self.result.clone().into());
		let index = ctx.solver_view(self.index.clone().into());
		IntArrayElementBounds::post(ctx, array, index, result).unwrap();
		Ok(())
	}
}

impl ImpliedConstraint for IntArrayElementBounds<View<IntVal>, View<IntVal>, View<IntVal>> {
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: View<bool>,
	) -> Result<SimplificationStatus, Conflict<View<bool>>> {
		let IntArrayElementBounds {
			vars,
			index,
			result,
			..
		} = &self;
		let in_bounds = |i: IntVal| i >= 0 && i < vars.len() as IntVal;
		if !index.domain(ctx).iter().flatten().any(in_bounds) {
			// No index selects an element.
			return refute(ctx, implication);
		}
		let rewritten = match index.val(ctx) {
			Some(i) => IntLinear::post_implied_eq(
				ctx,
				&[(vars[i as usize], 1), (*result, -1)],
				0,
				implication,
			),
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
		implication: View<bool>,
	) -> Result<(), LoweringError> {
		let implication = slv.solver_view(implication);
		let guard = match implication.0 {
			BoolView::Const(false) => return Ok(()),
			BoolView::Const(true) => None,
			BoolView::Lit(_) => Some(!implication),
		};
		let vars: Vec<_> = self.vars.iter().map(|&v| slv.solver_view(v)).collect();
		let index = slv.solver_view(self.index);
		let result = slv.solver_view(self.result);
		IntArrayElementBounds::<_, _, solver::View<IntVal>>::post_clauses(
			slv, &vars, &index, guard,
		)?;
		let propagator = IntArrayElementBounds::new(slv, vars, index, result);
		Implied::post(slv, implication, propagator);
		Ok(())
	}
}

impl<I1, I2, I3> ImpliedPropagator for IntArrayElementBounds<I1, I2, I3> {
	// The propagator can rely on its own changes, which only speculative check
	// mode allows.
	const SPECULATE: bool = true;
}

impl<E, I1, I2, I3> Propagator<E> for IntArrayElementBounds<I1, I2, I3>
where
	E: ReasoningEngine,
	I1: IntSolverActions<E>,
	I2: IntSolverActions<E>,
	I3: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Low);

		self.result.enqueue_when(ctx, IntPropCond::Bounds);
		self.index.enqueue_when(ctx, IntPropCond::Domain);
		for i in self
			.index
			.domain(ctx)
			.iter()
			.flatten()
			.filter(|&v| v >= 0 && v < self.vars.len() as IntVal)
		{
			self.vars[i as usize].enqueue_when(ctx, IntPropCond::Bounds);
		}
	}

	#[tracing::instrument(
		name = "int_array_element_bounds",
		target = "solver",
		level = "trace",
		skip(self, ctx)
	)]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		// The index is within the bounds of the array. A clause enforces this,
		// but it does not hold in check mode of [`Implied`].
		self.index.tighten_min(ctx, 0, NO_REASON)?;
		self.index
			.tighten_max(ctx, self.vars.len() as IntVal - 1, NO_REASON)?;

		// ensure bounds of result and self.vars[self.index] are consistent when
		// self.index is fixed only trigger when self.index is fixed and (1) y
		// is updated or (2) self.vars[self.index] is updated
		if let Some(fixed_index) = self.index.val(ctx) {
			let index_val_lit = self.index.val_lit(ctx).unwrap();
			let fixed_var = &self.vars[fixed_index as usize];
			self.result
				.tighten_min(ctx, fixed_var.min(ctx), |ctx, reason| {
					reason.extend([index_val_lit.clone(), fixed_var.min_lit(ctx)]);
				})?;
			fixed_var.tighten_min(ctx, self.result.min(ctx), |ctx, reason| {
				reason.extend([index_val_lit.clone(), self.result.min_lit(ctx)]);
			})?;
			self.result
				.tighten_max(ctx, fixed_var.max(ctx), |ctx, reason| {
					reason.extend([index_val_lit.clone(), fixed_var.max_lit(ctx)]);
				})?;
			fixed_var.tighten_max(ctx, self.result.max(ctx), |ctx, reason| {
				reason.extend([index_val_lit.clone(), self.result.max_lit(ctx)]);
			})?;
			return Ok(());
		}

		let (result_lb, result_ub) = self.result.bounds(ctx);
		let idx_dom: IntSet = self.index.domain(ctx);
		let min_support = ctx.trailed(self.min_support);
		let max_support = ctx.trailed(self.max_support);
		let old_min = self.vars[min_support].min(ctx);
		let old_max = self.vars[max_support].max(ctx);
		let mut need_min_support =
			old_min > result_lb || !idx_dom.contains(&(min_support as IntVal));
		let mut need_max_support =
			old_max < result_ub || !idx_dom.contains(&(max_support as IntVal));
		let mut new_min_support = min_support;
		let mut new_max_support = max_support;
		let mut new_min = if need_min_support {
			IntVal::MAX
		} else {
			old_min
		};
		let mut new_max = if need_max_support {
			IntVal::MIN
		} else {
			old_max
		};

		// Iterate through all variables:
		// 1. remove values from the index variable when:
		// 	(1) result.max < self.vars[i].min -> index != i
		//  (2) result.min > self.vars[i].max -> index != i
		// 2. update min_support and max_support if necessary
		// only trigger when result variable is updated or self.vars[i] is
		// updated
		for i in idx_dom.iter().flatten() {
			debug_assert!(i >= 0 && i <= self.vars.len() as IntVal);
			let i = i as usize;
			let v = &self.vars[i];

			let (v_lb, v_ub) = v.bounds(ctx);
			if result_ub < v_lb {
				self.index.remove_val(ctx, i as IntVal, |ctx, reason| {
					reason.extend([
						self.result.lit(ctx, IntLitMeaning::Less(v_lb)),
						v.min_lit(ctx),
					]);
				})?;
			}

			if v_ub < result_lb {
				self.index.remove_val(ctx, i as IntVal, |ctx, reason| {
					reason.extend([
						self.result.lit(ctx, IntLitMeaning::GreaterEq(v_ub + 1)),
						v.max_lit(ctx),
					]);
				})?;
			}

			// update min_support if i is in the domain of self.index and the
			// lower bound of // v is less than the current min
			if need_min_support && v_lb < new_min {
				new_min_support = i;
				new_min = v_lb;
				// stop finding min_support if new_min ≤ y_lb
				need_min_support = new_min > result_lb;
			}

			// update max_support if i is in the domain of self.index and the
			// upper bound of v is greater than the current max
			if need_max_support && v_ub > new_max {
				new_max_support = i;
				new_max = v_ub;
				// stop finding max_support if new_max ≥ y_ub
				need_max_support = new_max < result_ub;
			}
		}

		ctx.set_trailed(self.min_support, new_min_support);
		ctx.set_trailed(self.max_support, new_max_support);

		// propagate the lower bound of the selected variable y if min_support
		// is not valid anymore:
		//
		//   result.min >= min(i in domain(x))(self.vars[i].min)
		//
		// only trigger when self.vars[min_support] is changed or
		// self.vars[min_support] is out of domain
		if new_min > result_lb {
			self.result.tighten_min(ctx, new_min, |ctx, reason| {
				let dom = self.index.domain(ctx);
				let mut dom = dom.iter().flatten().peekable();
				for (i, v) in self.vars.iter().enumerate() {
					debug_assert!(dom.peek().is_none() || *dom.peek().unwrap() >= i as IntVal);
					if dom.peek() == Some(&(i as IntVal)) {
						reason.push(v.lit(ctx, IntLitMeaning::GreaterEq(new_min)));
						dom.next();
					} else {
						reason.push(self.index.lit(ctx, IntLitMeaning::NotEq(i as IntVal)));
					}
				}
			})?;
		}

		// propagate the upper bound of the selected variable y if max_support
		// is not valid anymore:
		//
		//   result.max <= max(i in domain(x))(self.vars[i].max)
		//
		// only trigger when self.vars[max_support] is changed or
		// self.vars[max_support] is out of domain
		if new_max < result_ub {
			self.result.tighten_max(ctx, new_max, |ctx, reason| {
				let dom = self.index.domain(ctx);
				let mut dom = dom.iter().flatten().peekable();
				for (i, v) in self.vars.iter().enumerate() {
					debug_assert!(dom.peek().is_none() || *dom.peek().unwrap() >= i as IntVal);
					if dom.peek() == Some(&(i as IntVal)) {
						reason.push(v.lit(ctx, IntLitMeaning::Less(new_max + 1)));
						dom.next();
					} else {
						reason.push(self.index.lit(ctx, IntLitMeaning::NotEq(i as IntVal)));
					}
				}
			})?;
		}

		Ok(())
	}
}

impl<E, I1, I2> Constraint<E> for IntValArrayElement<I1, I2>
where
	E: ReasoningEngine,
	for<'a> E::PropagationContext<'a>: SimplificationActions<Target = E>,
	I1: IntModelActions<E>,
	I2: IntModelActions<E>,
	IntVal: IntModelActions<E>,
	View<IntVal>: IntModelActions<E>,
{
	fn analyze(&self, ctx: &mut E::InitializationContext<'_>) {
		// The element propagator requires the direct encoding of the index. A
		// constant index resolves to no decision and is a no-op.
		let index: View<IntVal> = self.0.index.clone().into();
		index.request_direct_eager(ctx);
	}

	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		// Constrain the index to be within the bounds of the array
		self.0.index.tighten_min(ctx, 0, NO_REASON)?;
		self.0
			.index
			.tighten_max(ctx, self.0.vars.len() as IntVal - 1, NO_REASON)?;

		self.0.propagate(ctx)?;

		if let Some(i) = self.0.index.val(ctx) {
			self.0
				.result
				.clone()
				.into()
				.unify(ctx, self.0.vars[i as usize])?;
			return Ok(SimplificationStatus::Subsumed);
		}

		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		let index = slv.solver_view(self.0.index.clone().into());
		let result = slv.solver_view(self.0.result.clone().into());

		// Make a map from the values of the array to the indexes at which they
		// occur (follows [`Itertools::into_group_map`])
		let mut idx_map = FxHashMap::default();
		self.0.vars.iter().enumerate().for_each(|(idx, &val)| {
			idx_map
				.entry(val)
				.or_insert_with(Vec::new)
				.push(idx as IntVal);
		});

		#[expect(clippy::iter_over_hash_type, reason = "FxHashMap::iter is stable")]
		for (val, idxs) in idx_map {
			let val_eq = result.lit(slv, IntLitMeaning::Eq(val));
			let idxs: Vec<_> = idxs
				.iter()
				.map(|&i| index.lit(slv, IntLitMeaning::Eq(i)))
				.collect();

			for &i in idxs.iter() {
				// (idx = i) -> (val = arr[i])
				slv.add_clause([!i, val_eq])?;
			}
			// (idx not in idxs) -> (val != arr[i])
			slv.add_clause(idxs.into_iter().chain(once(!val_eq)))?;
		}
		Ok(())
	}
}

impl<E, I1, I2> Propagator<E> for IntValArrayElement<I1, I2>
where
	E: ReasoningEngine,
	I1: IntSolverActions<E>,
	I2: IntSolverActions<E>,
	IntVal: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		self.0.initialize(ctx);
	}

	fn propagate(&mut self, _: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		unreachable!()
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use tracing_test::traced_test;

	use crate::{
		IntSet, IntVal,
		actions::{IntInspectionActions, IntPropagationActions},
		constraints::{NO_REASON, int_array_element::IntArrayElementBounds},
		model::Model,
		solver::{LiteralStrategy, Solver},
		tests::assert_implied_constraint,
	};

	#[test]
	fn recompute_max_support_after_index_pruning() {
		let mut prb = Model::default();
		let a = prb.new_int_decision(1..=1);
		let b = prb.new_int_decision(3..=3);
		let c = prb.new_int_decision(4..=4);
		let result = prb.new_int_decision(1..=4);
		let index = prb.new_int_decision(0..=2);

		prb.element(vec![a, b, c])
			.index(index)
			.result(result)
			.post()
			.unwrap();
		index.remove_val(&mut prb, 2, NO_REASON).unwrap();
		let _: (Solver, _) = prb.lower().to_solver().unwrap();

		assert_eq!(index.domain(&prb), (0..=1).into());
		assert_eq!(result.bounds(&prb), (1, 3));
	}

	#[test]
	fn recompute_min_support_after_index_pruning() {
		let mut prb = Model::default();
		let a = prb.new_int_decision(1..=1);
		let b = prb.new_int_decision(3..=3);
		let c = prb.new_int_decision(4..=4);
		let result = prb.new_int_decision(2..=4);
		let index = prb.new_int_decision(0..=2);

		prb.element(vec![a, b, c])
			.index(index)
			.result(result)
			.post()
			.unwrap();
		index.remove_val(&mut prb, 0, NO_REASON).unwrap();
		let _: (Solver, _) = prb.lower().to_solver().unwrap();

		assert_eq!(index.domain(&prb), (1..=2).into());
		assert_eq!(result.bounds(&prb), (3, 4));
	}

	/// Whether `index` selects an element of `array` that is equal to
	/// `result`.
	fn selects(array: &[IntVal], index: IntVal, result: IntVal) -> bool {
		usize::try_from(index)
			.ok()
			.and_then(|i| array.get(i))
			.is_some_and(|&v| v == result)
	}

	#[test]
	#[traced_test]
	fn test_element_bounds_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(3..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(2..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(4..=5)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let y = slv
			.new_int_decision(3..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let index = slv
			.new_int_decision(0..=2)
			.order_literals(LiteralStrategy::Eager)
			.view();

		IntArrayElementBounds::post(&mut slv, vec![a, b, c], index, y).unwrap();

		slv.expect_solutions(
			&[index, y, a, b, c],
			expect![[r#"
		0, 3, 3, 2, 4
		0, 3, 3, 2, 5
		0, 3, 3, 3, 4
		0, 3, 3, 3, 5
		0, 4, 4, 2, 4
		0, 4, 4, 2, 5
		0, 4, 4, 3, 4
		0, 4, 4, 3, 5
		1, 3, 3, 3, 4
		1, 3, 3, 3, 5
		1, 3, 4, 3, 4
		1, 3, 4, 3, 5
		2, 4, 3, 2, 4
		2, 4, 3, 3, 4
		2, 4, 4, 2, 4
		2, 4, 4, 3, 4"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_element_holes() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(1..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(1..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let y = slv
			.new_int_decision(3..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let index = slv
			.new_int_decision(IntSet::from_iter([0..=0, 3..=3]))
			.order_literals(LiteralStrategy::Eager)
			.view();

		IntArrayElementBounds::post(&mut slv, vec![a, b], index, y).unwrap();

		slv.expect_solutions(
			&[index, y, a, b],
			expect![[r#"
    0, 3, 3, 1
    0, 3, 3, 2
    0, 3, 3, 3"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_element_unsat() {
		let mut prb = Model::default();
		let a = prb.new_int_decision(3..=5);
		let b = prb.new_int_decision(4..=5);
		let c = prb.new_int_decision(4..=10);
		let result = prb.new_int_decision(1..=2);
		let index = prb.new_int_decision(0..=2);

		assert!(
			prb.element(vec![a, b, c])
				.index(index)
				.result(result)
				.post()
				.is_err()
		);
	}

	#[test]
	#[traced_test]
	fn test_implied_bool_decision_element() {
		// The Boolean decisions are represented by integer decisions with
		// domain `0..=1`.
		for index in [-1..=2, 1..=1, 2..=2] {
			assert_implied_constraint(
				&[index, 0..=1, 0..=1, 0..=1],
				|prb, r, x| {
					prb.element(vec![x[1].eq(1), x[2].eq(1)])
						.index(x[0])
						.result(x[3].eq(1))
						.implied_by(r)
						.post()
				},
				|x| selects(&x[1..3], x[0], x[3]),
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_bool_value_element() {
		for index in [-1..=3, 1..=1, 3..=3] {
			assert_implied_constraint(
				&[index, 0..=1],
				|prb, r, x| {
					prb.element(vec![true, false, true])
						.index(x[0])
						.result(x[1].eq(1))
						.implied_by(r)
						.post()
				},
				|x| selects(&[1, 0, 1], x[0], x[1]),
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_int_decision_element() {
		// The index is undecided, fixed within the bounds of the array, and
		// fixed outside the bounds of the array, and all decisions are fixed.
		for [i, a, b, c, r] in [
			[-1..=3, 0..=1, 0..=1, 1..=2, 0..=2],
			[1..=1, 0..=1, 0..=2, 1..=2, 0..=2],
			[3..=3, 0..=1, 0..=1, 1..=2, 0..=2],
			[2..=2, 0..=0, 1..=1, 2..=2, 2..=2],
		] {
			assert_implied_constraint(
				&[i, a, b, c, r],
				|prb, r, x| {
					prb.element(vec![x[1], x[2], x[3]])
						.index(x[0])
						.result(x[4])
						.implied_by(r)
						.post()
				},
				|x| selects(&x[1..4], x[0], x[4]),
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_int_value_element() {
		for index in [-1..=3, 1..=1, 3..=3] {
			assert_implied_constraint(
				&[index, 0..=4],
				|prb, r, x| {
					prb.element(vec![3, 1, 3])
						.index(x[0])
						.result(x[1])
						.implied_by(r)
						.post()
				},
				|x| selects(&[3, 1, 3], x[0], x[1]),
			);
		}
	}
}
