use std::{
	any::{Any, TypeId},
	fmt::Debug,
	iter::once,
	num::NonZero,
	ops::RangeInclusive,
};

use expect_test::{Expect, expect};
use itertools::{Itertools, iproduct};
use pindakaas::constraint::propositional_logic::Formula;
use tracing_test::traced_test;

use crate::{
	IntSet, IntVal,
	constraints::{
		Conflict, Nogood,
		int_linear::{IntLinearLessEqBounds, IntLinearNotEqValue},
	},
	lower::LoweringError,
	model::{Model, View as ModelViewOf, deserialize::AnyView as ModelView},
	solver::{
		AnyView as SolverView, LiteralStrategy, Solver, Status, Valuation, Value,
		branchers::{BoolBrancher, DecisionSelection, DomainSelection, IntBrancher},
		decision::Decision,
		solving_context::SolvingContext,
		view::View,
	},
};

/// Assert that the constraint posted by `post` enforces `r -> c`, where `c`
/// holds for the values of the integer decisions if `pred` is `true`.
///
/// The integer decisions have the domains `domains`. The check is run with
/// `r` as a Boolean decision, and with `r` fixed to `true` and to `false`.
/// The solutions found must be exactly the assignments that satisfy `r -> c`.
/// Each check is run with three searches: the default search, a search that
/// fixes the integer decisions before `r`, and a search that fixes the first
/// half of the integer decisions, then `r`, and then the other integer
/// decisions. The second search runs the check mode of
/// [`Implied`](crate::constraints::meta_implied::Implied) for every partial
/// assignment of the integer decisions. The third search also enforces the
/// constraint after the check mode has seen changes.
pub(crate) fn assert_implied_constraint(
	domains: &[RangeInclusive<IntVal>],
	post: impl Fn(
		&mut Model,
		ModelViewOf<bool>,
		&[ModelViewOf<IntVal>],
	) -> Result<(), Nogood<ModelViewOf<bool>>>,
	pred: impl Fn(&[IntVal]) -> bool,
) {
	for (r_val, search) in iproduct!([None, Some(true), Some(false)], 0..3) {
		let mut prb = Model::default();
		let r: ModelViewOf<bool> = match r_val {
			None => prb.new_bool_decision(),
			Some(b) => b.into(),
		};
		let vars = domains
			.iter()
			.map(|d| prb.new_int_decision(d.clone()))
			.collect_vec();
		let posted = post(&mut prb, r, &vars);

		let mut expected = domains
			.iter()
			.cloned()
			.multi_cartesian_product()
			.flat_map(|vals| {
				let holds = pred(&vals);
				[false, true]
					.into_iter()
					.filter(move |&b| r_val.is_none_or(|r| r == b) && (!b || holds))
					.map(move |b| (b, vals.clone()))
			})
			.collect_vec();
		expected.sort();

		let mut found = Vec::new();
		let lowered: Result<Result<(Solver, _), _>, _> = posted.map(|()| prb.lower().to_solver());
		match lowered {
			Ok(Ok((mut slv, map))) => {
				let r_lit = map.get(&mut slv, r);
				let r = map.get_any(&mut slv, r.into());
				let vars = vars.iter().map(|&v| map.get(&mut slv, v)).collect_vec();
				let split = match search {
					0 => 0,
					1 => vars.len(),
					_ => vars.len().div_ceil(2),
				};
				if search != 0 {
					IntBrancher::new_in(
						&mut slv,
						vars[..split].to_vec(),
						DecisionSelection::InputOrder,
						DomainSelection::IndomainMin,
					);
					BoolBrancher::new_in(
						&mut slv,
						vec![r_lit],
						DecisionSelection::InputOrder,
						DomainSelection::IndomainMax,
					);
					IntBrancher::new_in(
						&mut slv,
						vars[split..].to_vec(),
						DecisionSelection::InputOrder,
						DomainSelection::IndomainMin,
					);
				}
				let all = once(r).chain(vars.iter().map(|&v| v.into())).collect_vec();
				let mut solns: Vec<Vec<Value>> = Vec::new();
				let status = slv
					.solve()
					.all_solutions(all.clone())
					.collect_solutions_in(all, &mut solns)
					.satisfy();
				assert!(matches!(status, Status::Complete | Status::Unsatisfiable));
				for sol in solns {
					let Value::Bool(b) = sol[0] else {
						unreachable!()
					};
					let vals = sol[1..]
						.iter()
						.map(|v| {
							let Value::Int(i) = v else { unreachable!() };
							*i
						})
						.collect_vec();
					found.push((b, vals));
				}
			}
			Ok(Err(LoweringError::Simplification(_))) | Err(_) => {}
			Ok(Err(e)) => panic!("unexpected lowering error: {e}"),
		}
		found.sort();
		let missing = expected.iter().filter(|s| !found.contains(s)).collect_vec();
		let extra = found.iter().filter(|s| !expected.contains(s)).collect_vec();
		assert!(
			missing.is_empty() && extra.is_empty() && found.len() == expected.len(),
			"implication {r_val:?}, search {search}: missing solutions \
			 {missing:?}, wrong solutions {extra:?}, {} solutions found, {} expected",
			found.len(),
			expected.len(),
		);
	}
}

#[test]
fn it_works() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	prb.proposition(Formula::Or(vec![(!a).into(), (!b).into()]))
		.post()
		.unwrap();
	prb.proposition(Formula::Or(vec![a.into(), b.into()]))
		.post()
		.unwrap();

	let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
	let a = map.get(&mut slv, a);
	let b = map.get(&mut slv, b);

	assert_eq!(
		slv.solve()
			.on_solution(|sol| {
				assert_ne!(a.val(sol), b.val(sol));
			})
			.satisfy(),
		Status::Satisfied
	);
}

/// Test case to check if resolving a multi-step linear alias works properly.
#[test]
fn lin_multi_alias() {
	use crate::actions::{IntInspectionActions, IntSimplificationActions};

	let mut prb = Model::default();
	let x = prb.new_int_decision(1..=10);
	let y = prb.new_int_decision(1..=10);
	let z = prb.new_int_decision(1..=10);
	let x_trans = x * -1 - 1;
	let y_trans = y + 1;
	let z_trans = z + 1;
	assert!(x.unify(&mut prb, y_trans).is_ok());
	assert!(y.unify(&mut prb, z_trans).is_ok());
	assert_eq!(x_trans.min(&prb), -11);
	assert_eq!(x_trans.max(&prb), -4);
}

#[test]
fn test_bounding_add() {
	use crate::actions::IntInspectionActions;

	let mut prb = Model::default();
	let x = prb.new_int_decision(IntVal::MIN..=IntVal::MAX);

	let y = x.bounding_add(&mut prb, 100).unwrap();

	// Check underlying domain
	assert_eq!(x.bounds(&prb), (IntVal::MIN, IntVal::MAX - 100));
	// Check view domain
	assert_eq!(y.bounds(&prb), (IntVal::MIN + 100, IntVal::MAX));
}

#[test]
fn test_bounding_mul() {
	use crate::actions::IntInspectionActions;

	let mut prb = Model::default();
	let x = prb.new_int_decision(IntVal::MIN..=IntVal::MAX);

	let y = x.bounding_mul(&mut prb, 2).unwrap();

	// Check underlying domain
	assert_eq!(x.bounds(&prb), (IntVal::MIN / 2, IntVal::MAX / 2));
	// Check view domain
	assert_eq!(y.bounds(&prb), (IntVal::MIN, IntVal::MAX - 1));
}

#[test]
fn test_bounding_neg() {
	use crate::actions::IntInspectionActions;

	let mut prb = Model::default();
	let x = prb.new_int_decision(IntVal::MIN..=IntVal::MAX);

	let y = x.bounding_neg(&mut prb).unwrap();

	// Check underlying domain
	assert_eq!(x.bounds(&prb), (IntVal::MIN + 1, IntVal::MAX));
	// Check view domain
	assert_eq!(y.bounds(&prb), (IntVal::MIN + 1, IntVal::MAX));
}

#[test]
fn test_bounding_sub() {
	use crate::actions::IntInspectionActions;

	let mut prb = Model::default();
	let x = prb.new_int_decision(IntVal::MIN..=IntVal::MAX);

	let y = x.bounding_sub(&mut prb, 255).unwrap();

	// Check underlying domain
	assert_eq!(x.bounds(&prb), (IntVal::MIN + 255, IntVal::MAX));

	// Check view domain
	assert_eq!(y.bounds(&prb), (IntVal::MIN, IntVal::MAX - 255));
}

/// Tests for when a propagator propagates the same literal twice within the
/// same call.
#[test]
fn test_duplicate_propagation() {
	let mut slv = Solver::default();
	let a = slv
		.new_int_decision(0..=1)
		.order_literals(LiteralStrategy::Eager)
		.view();
	let b = slv
		.new_int_decision(0..=1)
		.order_literals(LiteralStrategy::Eager)
		.view();
	IntLinearLessEqBounds::post(
		&mut slv,
		[
			a * NonZero::new(3).unwrap(),
			b,
			b * NonZero::new(2).unwrap(),
		],
		3,
	);
	IntLinearNotEqValue::post(&mut slv, [a * NonZero::new(3).unwrap(), b], 3);
	IntBrancher::new_in(
		&mut slv,
		vec![a, b],
		DecisionSelection::InputOrder,
		DomainSelection::IndomainMax,
	);
	slv.expect_solutions(
		&[a, b],
		expect![[r#"
		0, 0
		0, 1"#]],
	);
}

#[test]
fn test_require_bool_view_over_aliased_int_decision() {
	use crate::actions::IntSimplificationActions;

	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let x = prb.new_int_decision(1..=2);

	assert!(x.unify(&mut prb, a + 1).is_ok());
	prb.proposition(Formula::Atom(x.eq(1))).post().unwrap();

	let vars = [ModelView::from(a), ModelView::from(x)];
	prb.expect_solutions(
		&vars,
		expect![[r#"
		false, 1"#]],
	);
}

#[traced_test]
#[test]
fn test_unify_int_alias_to_aliased_bool() {
	use crate::{
		actions::{BoolSimplificationActions, IntSimplificationActions},
		model::expressions::linear::IntLinearExp,
	};

	let mut prb = Model::default();
	let y = prb.new_int_decision(1..=3);
	// Both Boolean decisions become aliases for a view on `y`.
	let b = prb.new_bool_decision();
	b.unify(&mut prb, y.eq(2)).unwrap();
	let c = prb.new_bool_decision();
	c.unify(&mut prb, y.eq(3)).unwrap();

	let terms = (0..6).map(|_| prb.new_int_decision(0..=1)).collect_vec();
	let sum = terms.iter().fold(IntLinearExp::from(0), |acc, &t| acc + t);
	prb.linear(sum).eq(3).post().unwrap();

	// Only alias the terms now, so the constraint has already subscribed to
	// the integer decisions that are being replaced.
	for (i, t) in terms.iter().enumerate() {
		t.unify(&mut prb, if i < 3 { b } else { c }).unwrap();
	}
	// Fixing `y` fixes every term of the linear constraint.
	prb.linear(y).eq(2).post().unwrap();

	let (mut slv, _): (Solver, _) = prb.lower().to_solver().unwrap();
	assert_eq!(slv.solve().satisfy(), Status::Satisfied);
}

#[traced_test]
#[test]
fn test_unify_int_impossible() {
	let mut prb = Model::default();
	let a = prb.new_int_decision(1..=5);
	let b = prb.new_int_decision(1..=2);

	prb.linear(a * 2).eq(b * 5).post().unwrap();

	let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
	let a = map.get(&mut slv, a);
	let b = map.get(&mut slv, b);

	assert_eq!(
		slv.solve()
			.on_solution(|sol| {
				assert_eq!(a.val(sol), 5);
				assert_eq!(b.val(sol), 2);
			})
			.satisfy(),
		Status::Satisfied
	);
}

#[test]
fn test_unify_int_lin_view_domains() {
	let mut prb = Model::default();
	let a = prb.new_int_decision(IntSet::from_iter([1..=1, 3..=3, 5..=5]));
	let b = prb.new_int_decision(1..=3);

	prb.linear(a * 6).eq(b * 2).post().unwrap();

	let (mut slv, map): (Solver, _) = prb.lower().to_solver().unwrap();
	let a = map.get(&mut slv, a);
	let b = map.get(&mut slv, b);
	let vars = vec![a, b];

	let mut solns: Vec<Vec<i64>> = Vec::new();
	let res = slv
		.solve()
		.all_solutions(vars.clone())
		.collect_solutions_in(vars, &mut solns)
		.satisfy();
	assert_eq!(res, Status::Complete);
	assert_eq!(solns, vec![vec![1, 3]]);
}

#[test]
fn test_unify_int_view_for_bool_1() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	prb.linear(a * 2).eq(b * 2).post().unwrap();

	prb.expect_solutions(
		&[a, b],
		expect![[r#"
		false, false
		true, true"#]],
	);
}

#[test]
fn test_unify_int_view_for_bool_2() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	prb.linear(a * -2).eq(b * -3).post().unwrap();

	prb.expect_solutions(
		&[a, b],
		expect![[r#"
		false, false"#]],
	);
}

#[test]
fn test_unify_int_view_for_bool_3() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	prb.linear(a * -2).eq(b * 3).post().unwrap();

	prb.expect_solutions(
		&[a, b],
		expect![[r#"
		false, false"#]],
	);
}

#[test]
fn test_unify_int_view_for_bool_4() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	prb.linear(a * 2 + b * 3).eq(0).post().unwrap();

	prb.expect_solutions(
		&[a, b],
		expect![[r#"
		false, false"#]],
	);
}

#[test]
fn test_unify_int_view_for_bool_5() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	prb.linear(a * 2).eq(b * 3).post().unwrap();

	prb.expect_solutions(
		&[a, b],
		expect![[r#"
		false, false"#]],
	);
}

#[test]
fn test_unify_int_view_for_bool_6() {
	let mut prb = Model::default();
	let a = prb.new_bool_decision();
	let b = prb.new_bool_decision();

	assert!(prb.linear(a * 2 + 2).eq(b * 3).post().is_err());
}

impl Model {
	pub(crate) fn expect_solutions<V: Into<ModelView> + Clone>(
		mut self,
		vars: &[V],
		expected: Expect,
	) {
		let (mut slv, map) = self.lower().to_solver().unwrap();
		let vars = vars
			.iter()
			.map(|v| map.get_any(&mut slv, v.clone().into()))
			.collect_vec();
		slv.expect_solutions(&vars, expected);
	}
}

impl Solver {
	pub(crate) fn assert_all_solutions<V: Into<SolverView> + Clone>(
		mut self,
		vars: &[V],
		pred: impl Fn(&[Value]) -> bool,
	) {
		let vars: Vec<_> = vars.iter().map(|v| v.clone().into()).collect();
		let status = self
			.solve()
			.all_solutions(vars.clone())
			.on_solution(|sol| {
				let mut soln = Vec::with_capacity(vars.len());
				for var in &vars {
					soln.push(var.val(sol));
				}
				assert!(pred(&soln));
			})
			.satisfy();
		assert_eq!(status, Status::Complete);
	}

	pub(crate) fn assert_unsatisfiable(&mut self) {
		assert_eq!(
			self.solve().on_solution(|_| unreachable!()).satisfy(),
			Status::Unsatisfiable
		);
	}

	pub(crate) fn expect_solutions<V>(mut self, vars: &[V], expected: Expect)
	where
		V: Clone + Into<SolverView> + Valuation,
		V::Val: Any + Debug + Ord,
	{
		let mut solns: Vec<Vec<V::Val>> = Vec::new();
		let status = self
			.solve()
			.all_solutions(vars.iter().map(|v| v.clone().into()))
			.collect_solutions_in(vars.to_vec(), &mut solns)
			.satisfy();
		assert_eq!(status, Status::Complete);
		solns.sort();
		let solns = format!(
			"{}",
			solns.iter().format_with("\n", |sol, f| {
				f(&format_args!(
					"{}",
					sol.iter().format_with(", ", |elt, g| {
						if TypeId::of::<V::Val>() == TypeId::of::<Value>() {
							let elt_any: &dyn Any = elt;
							match elt_any.downcast_ref::<Value>().unwrap() {
								Value::Bool(b) => g(&format_args!("{b}")),
								Value::Int(i) => g(&format_args!("{i}")),
							}
						} else {
							g(&format_args!("{elt:?}"))
						}
					})
				))
			})
		);
		expected.assert_eq(&solns);
	}

	/// Pop the next propagator from the queue and run it exactly once at the
	/// current (root) decision level, without invoking the SAT solver or
	/// search. Returns the literals the propagator propagated, in order, or the
	/// conflict it detected.
	///
	/// Integer propagation updates the engine [`State`](crate::solver::engine)
	/// synchronously (bound moves via `notify_*_bound`, value removals by
	/// assigning the corresponding `NotEq` literal), so the variable domains
	/// reflect everything the propagator inferred as soon as this returns. The
	/// returned literal list lets a test additionally assert *which* literals
	/// were propagated. This method is intended to observe a propagator's
	/// strength (which values it prunes) instead of the final solution set.
	///
	/// Panics if the propagator queue is empty.
	pub(crate) fn propagate_next(&mut self) -> Result<Vec<View<bool>>, Conflict<Decision<bool>>> {
		let (mut actions, mut engine) = self.as_parts_mut();
		let engine = &mut *engine;
		{
			let mut ctx = SolvingContext::new(&mut actions, &mut engine.state);
			ctx.run_next_propagator(&mut engine.propagators)?;
		}
		Ok(engine
			.state
			.propagation_queue
			.drain(..)
			.map(|p| Decision(p.lit).into())
			.collect())
	}
}
