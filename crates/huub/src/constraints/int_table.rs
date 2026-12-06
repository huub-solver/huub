//! Structures and algorithms for the integer table constraint, which
//! constraints a sequence of integer decision variable to be assigned to a set
//! of possible sequences of integer values.

use std::mem;

use itertools::Itertools;
use pindakaas::constraint::propositional_logic::Formula;

use crate::{
	DeepClone, IntVal,
	actions::{
		InitActions, IntAnalyzeActions, IntDecisionActions, IntInitActions, IntInspectionActions,
		IntPropCond, IntPropagationActions, IntSimplificationActions, PropagationActions,
		ReasoningEngine, SimplificationActions,
	},
	constraints::{
		Conflict, Constraint, IntModelActions, IntSolverActions, NO_REASON, Propagator,
		SimplificationStatus,
		int_set_contains::IntSetContainsReif,
		meta_implied::{Implied, ImpliedConstraint, refute},
	},
	lower::{LoweringContext, LoweringError},
	model::{SimplificationContext, View, expressions::proposition::PropositionConstraint},
	solver::{self, IntLitMeaning, queue::PriorityLevel},
};

/// Representation of the `table_int` constraint within a model.
///
/// This constraint enforces that the given list of integer views take their
/// values according to one of the given lists of integer values.
#[derive(Clone, Debug, DeepClone, Eq, Hash, PartialEq)]
pub struct IntTable {
	/// List of variables that must take the values of a row in the table.
	pub(crate) vars: Vec<View<IntVal>>,
	/// The table of possible values for the variables.
	pub(crate) table: Vec<Vec<IntVal>>,
}

impl IntTable {
	/// Add the clauses that encode the constraint to the solver.
	///
	/// If `guard` is given, then it is added to each clause that requires a
	/// row to be selected, so that the constraint is only enforced if `guard`
	/// is `false`.
	fn post_clauses(
		&self,
		slv: &mut LoweringContext<'_>,
		guard: Option<solver::View<bool>>,
	) -> Result<(), LoweringError> {
		assert!(self.vars.len() >= 2);

		let selector = if self.vars.len() != 2 {
			(0..self.table.len())
				.map(|_| slv.new_bool_decision())
				.collect()
		} else {
			Vec::new()
		};
		let vars = self
			.vars
			.iter()
			.map(|&iv| slv.solver_view(iv))
			.collect_vec();

		// Create clauses that say foreach tuple i, if `selector[i]` is true,
		// then the variable `j` equals `vals[i][j]`.
		if vars.len() != 2 {
			for (i, tup) in self.table.iter().enumerate() {
				assert!(tup.len() == vars.len());
				for (j, var) in vars.iter().enumerate() {
					let clause = [!selector[i], var.lit(slv, IntLitMeaning::Eq(tup[j]))];
					slv.add_clause(clause)?;
				}
			}
		}

		// Create clauses that map from the value taken by the variables back to
		// the possible selectors that can be active.
		for (j, var) in vars.iter().enumerate() {
			let (lb, ub) = var.bounds(slv);
			let mut support_clauses: Vec<Vec<_>> = vec![Vec::new(); (ub - lb + 1) as usize];
			for (i, tup) in self.table.iter().enumerate() {
				let k = tup[j] - lb;
				if !(0..support_clauses.len() as IntVal).contains(&k) {
					// Value is not in the domain of the variable, so this tuple
					// should not be considered.
					continue;
				}
				// Add tuple i to be in support of value `k`.
				if vars.len() == 2 {
					// Special case where we can use the values of the other
					// variables as the selection variables directly.
					support_clauses[k as usize]
						.push(vars[1 - j].lit(slv, IntLitMeaning::Eq(tup[1 - j])));
				} else {
					support_clauses[k as usize].push(selector[i]);
				}
			}
			for (i, mut clause) in support_clauses.into_iter().enumerate() {
				if var.in_domain(slv, lb + i as IntVal) {
					clause.push(vars[j].lit(slv, IntLitMeaning::NotEq(lb + i as IntVal)));
					clause.extend(guard);
					slv.add_clause(clause)?;
				}
			}
		}

		Ok(())
	}
}

impl<E> Constraint<E> for IntTable
where
	E: ReasoningEngine,
	View<IntVal>: IntModelActions<E>,
{
	fn analyze(&self, ctx: &mut E::InitializationContext<'_>) {
		// The table constraint is encoded using the direct encoding of all its
		// variables.
		for v in &self.vars {
			v.request_direct_eager(ctx);
		}
	}

	fn simplify(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<SimplificationStatus, E::Conflict> {
		match self.vars.len() {
			0 => return Ok(SimplificationStatus::Subsumed),
			1 => {
				let dom = self.table.iter().map(|v| v[0]..=v[0]).collect();
				self.vars[0].restrict_domain(ctx, &dom, NO_REASON)?;
				return Ok(SimplificationStatus::Subsumed);
			}
			_ => {}
		}

		// Remove any tuples that contain values outside of the domain of the
		// variables.
		self.table = mem::take(&mut self.table)
			.into_iter()
			.filter(|tup| {
				tup.iter()
					.enumerate()
					.all(|(j, val)| self.vars[j].in_domain(ctx, *val))
			})
			.collect_vec();

		// If no tuples remain, then the problem is trivially unsatisfiable.
		if self.table.is_empty() {
			return Err(ctx.declare_conflict(NO_REASON));
		}

		// Restrict the domain of the variables to the values it can take in the
		// tuple.
		if self.table.len() == 1 {
			for (j, &var) in self.vars.iter().enumerate() {
				var.fix(ctx, self.table[0][j], NO_REASON)?;
			}
			return Ok(SimplificationStatus::Subsumed);
		}

		for (j, &var) in self.vars.iter().enumerate() {
			let dom = (0..self.table.len())
				.map(|i| self.table[i][j]..=self.table[i][j])
				.collect();
			var.restrict_domain(ctx, &dom, NO_REASON)?;
		}

		Ok(SimplificationStatus::NoFixpoint)
	}

	fn to_solver(&self, slv: &mut LoweringContext<'_>) -> Result<(), LoweringError> {
		self.post_clauses(slv, None)
	}
}

impl ImpliedConstraint for IntTable {
	fn simplify(
		&mut self,
		ctx: &mut SimplificationContext<'_>,
		implication: View<bool>,
	) -> Result<SimplificationStatus, Conflict<View<bool>>> {
		// Rows with a value outside of a domain cannot be selected. The domains
		// are not changed, because the constraint is not enforced if the
		// implication is `false`.
		let IntTable { vars, table } = self;
		table.retain(|tup| {
			tup.iter()
				.enumerate()
				.all(|(j, &val)| vars[j].in_domain(ctx, val))
		});
		table.sort_unstable();
		table.dedup();
		match (vars.len(), table.len()) {
			(_, 0) => refute(ctx, implication),
			(0, _) => Ok(SimplificationStatus::Subsumed),
			(1, _) => {
				let set = table.iter().map(|tup| tup[0]..=tup[0]).collect();
				let _ = ctx.post_constraint(Implied::new(
					implication,
					IntSetContainsReif {
						var: vars[0],
						set,
						reif: true.into(),
					},
				));
				Ok(SimplificationStatus::Subsumed)
			}
			(_, 1) => {
				let row = vars
					.iter()
					.zip(&table[0])
					.map(|(&var, &val)| var.eq(val).into())
					.collect();
				let _ = ctx.post_constraint(PropositionConstraint(Formula::Or(vec![
					(!implication).into(),
					Formula::And(row),
				])));
				Ok(SimplificationStatus::Subsumed)
			}
			_ => Ok(SimplificationStatus::NoFixpoint),
		}
	}

	fn to_solver(
		&self,
		slv: &mut LoweringContext<'_>,
		implication: View<bool>,
	) -> Result<(), LoweringError> {
		let guard = !slv.solver_view(implication);
		self.post_clauses(slv, Some(guard))
	}
}

impl<E> Propagator<E> for IntTable
where
	E: ReasoningEngine,
	View<IntVal>: IntSolverActions<E>,
{
	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		ctx.set_priority(PriorityLevel::Low);
		for var in &self.vars {
			var.enqueue_when(ctx, IntPropCond::Domain);
		}
	}

	fn propagate(&mut self, _: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		unreachable!()
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use itertools::Itertools;

	use crate::{IntVal, model::Model, tests::assert_implied_constraint};

	/// Check the implied table constraint against a brute-force evaluation.
	fn check_implied_table(domains: &[std::ops::RangeInclusive<IntVal>], table: &[Vec<IntVal>]) {
		assert_implied_constraint(
			domains,
			|prb, r, x| {
				prb.table(x.iter().copied())
					.values(table.to_vec())
					.implied_by(r)
					.post()
			},
			|x| table.iter().any(|tup| tup == x),
		);
	}

	#[test]
	fn test_binary_table_sat() {
		let mut prb = Model::default();
		let vars = prb.new_int_decisions(3, 1..=5);
		let table = vec![
			vec![1, 3],
			vec![1, 4],
			vec![2, 4],
			vec![2, 5],
			vec![3, 1],
			vec![3, 5],
			vec![4, 1],
			vec![4, 2],
			vec![5, 2],
			vec![5, 3],
		];
		prb.table(vec![vars[0], vars[1]])
			.values(table.clone())
			.post()
			.unwrap();
		prb.table(vec![vars[1], vars[2]])
			.values(table.clone())
			.post()
			.unwrap();

		let (mut slv, map) = prb.lower().to_solver().unwrap();
		let vars = vars.into_iter().map(|x| map.get(&mut slv, x)).collect_vec();
		slv.expect_solutions(
			&vars,
			expect![[r#"
    1, 3, 1
    1, 3, 5
    1, 4, 1
    1, 4, 2
    2, 4, 1
    2, 4, 2
    2, 5, 2
    2, 5, 3
    3, 1, 3
    3, 1, 4
    3, 5, 2
    3, 5, 3
    4, 1, 3
    4, 1, 4
    4, 2, 4
    4, 2, 5
    5, 2, 4
    5, 2, 5
    5, 3, 1
    5, 3, 5"#]],
		);
	}

	#[test]
	#[expect(
		clippy::single_range_in_vec_init,
		reason = "the arrays are lists of domains or sets, some with one element"
	)]
	fn test_implied_table() {
		// One row, and a table without rows.
		check_implied_table(&[-1..=1, 0..=2], &[vec![1, 2]]);
		check_implied_table(&[-1..=1, 0..=2], &[]);
		// One decision, with a row outside of the domain.
		check_implied_table(&[-1..=2], &[vec![-1], vec![1], vec![5]]);
		// Two decisions, with duplicate rows and rows outside of the domains.
		check_implied_table(
			&[0..=2, 0..=3],
			&[
				vec![0, 1],
				vec![1, 3],
				vec![1, 3],
				vec![2, 0],
				vec![2, 9],
				vec![-1, 1],
			],
		);
		// Three decisions.
		check_implied_table(
			&[0..=2, 0..=2, 1..=2],
			&[
				vec![0, 1, 2],
				vec![1, 1, 1],
				vec![2, 0, 1],
				vec![2, 2, 2],
				vec![0, 0, 0],
			],
		);
	}

	#[test]
	fn test_implied_table_aliased() {
		// A decision repeats in the list, or is a constant view.
		for vars in [[0, 0, 1], [0, 1, 0]] {
			assert_implied_constraint(
				&[0..=2, 0..=2],
				|prb, r, x| {
					prb.table(vars.iter().map(|&i| x[i]))
						.values([vec![0, 0, 1], vec![1, 2, 1], vec![2, 1, 2], vec![1, 1, 0]])
						.implied_by(r)
						.post()
				},
				|x| {
					let tup = vars.map(|i| x[i]);
					[[0, 0, 1], [1, 2, 1], [2, 1, 2], [1, 1, 0]].contains(&tup)
				},
			);
		}
		assert_implied_constraint(
			&[0..=2, 0..=2],
			|prb, r, x| {
				prb.table([x[0], 1.into(), x[1]])
					.values([vec![0, 1, 2], vec![1, 0, 1], vec![2, 1, 0]])
					.implied_by(r)
					.post()
			},
			|x| [[0, 2], [2, 0]].contains(&[x[0], x[1]]),
		);
	}

	#[test]
	fn test_tertiary_table_sat() {
		let mut prb = Model::default();
		let vars = prb.new_int_decisions(5, 1..=5);
		let table = vec![
			vec![1, 3, 1],
			vec![1, 3, 5],
			vec![2, 4, 2],
			vec![3, 1, 3],
			vec![3, 5, 3],
			vec![4, 2, 4],
			vec![5, 3, 1],
			vec![5, 3, 5],
		];
		prb.table(vars[0..3].iter().cloned())
			.values(table.clone())
			.post()
			.unwrap();
		prb.table(vars[2..5].iter().cloned())
			.values(table.clone())
			.post()
			.unwrap();

		let (mut slv, map) = prb.lower().to_solver().unwrap();
		let vars = vars.into_iter().map(|x| map.get(&mut slv, x)).collect_vec();
		slv.expect_solutions(
			&vars,
			expect![[r#"
    1, 3, 1, 3, 1
    1, 3, 1, 3, 5
    1, 3, 5, 3, 1
    1, 3, 5, 3, 5
    2, 4, 2, 4, 2
    3, 1, 3, 1, 3
    3, 1, 3, 5, 3
    3, 5, 3, 1, 3
    3, 5, 3, 5, 3
    4, 2, 4, 2, 4
    5, 3, 1, 3, 1
    5, 3, 1, 3, 5
    5, 3, 5, 3, 1
    5, 3, 5, 3, 5"#]],
		);
	}
}
