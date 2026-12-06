//! Helper trait that allows the definition of [`Model`] level array element
//! constraints in a more generic way.

use itertools::{Itertools, MinMaxResult};

use crate::{
	IntSet, IntVal,
	actions::IntInspectionActions,
	constraints::{
		Nogood,
		bool_array_element::BoolDecisionArrayElement,
		int_array_element::{IntArrayElementBounds, IntValArrayElement},
		int_set_contains::IntSetContainsReif,
	},
	model::{Model, expressions::Proposition, view::View},
};

/// Helper trait used to create array element constraints for on collections of
/// different types.
pub trait ElementConstraint: Sized {
	/// The constraint type created and to be added to a [`Model`].
	type Constraint;
	/// The decision variable type to contain the selected element.
	type Result: Clone;

	/// Create a new decision variable that can contain the resulting element of
	/// the element constraint.
	fn define_result(prb: &mut Model, array: &[Self], index: View<IntVal>) -> Self::Result;

	/// Create and post a constraint that enforces that the `result` decision
	/// variables takes the same value as `array[index]`.
	///
	/// If `implied_by` is given, then the constraint, including that `index`
	/// is within the bounds of `array`, is only enforced if `implied_by` is
	/// `true`. Otherwise, the domain of `index` is already restricted to the
	/// bounds of `array`.
	fn element_constraint(
		prb: &mut Model,
		array: Vec<Self>,
		index: View<IntVal>,
		result: Self::Result,
		implied_by: Option<View<bool>>,
	) -> Result<(), Nogood<View<bool>>>;
}

/// Post the constraint `implication -> (0 <= index < len /\ s1 /\ s2 /\
/// ...)`, where `s1, s2, ...` are the propositions in `selections`.
fn post_implied_selections(
	prb: &mut Model,
	len: usize,
	index: View<IntVal>,
	selections: impl IntoIterator<Item = Proposition<View<bool>>>,
	implication: View<bool>,
) -> Result<(), Nogood<View<bool>>> {
	let bounds = [index.geq(0).into(), index.leq(len as IntVal - 1).into()];
	let formula = Proposition::And(bounds.into_iter().chain(selections).collect());
	prb.proposition(formula).implied_by(implication).post()
}

impl ElementConstraint for IntVal {
	type Constraint = IntValArrayElement<View<IntVal>, View<IntVal>>;
	type Result = View<IntVal>;

	fn define_result(prb: &mut Model, array: &[Self], _: View<IntVal>) -> Self::Result {
		let range = match array.iter().minmax() {
			MinMaxResult::NoElements => IntVal::MIN..=IntVal::MAX,
			MinMaxResult::OneElement(&v) => v..=v,
			MinMaxResult::MinMax(&min, &max) => min..=max,
		};
		prb.new_int_decision(range)
	}

	fn element_constraint(
		prb: &mut Model,
		array: Vec<Self>,
		index: View<IntVal>,
		result: Self::Result,
		implied_by: Option<View<bool>>,
	) -> Result<(), Nogood<View<bool>>> {
		if let Some(r) = implied_by {
			// (index = i) -> (result = array[i])
			let selections = array.iter().enumerate().map(|(i, &v)| {
				Proposition::Implies(
					Box::new(index.eq(i as IntVal).into()),
					Box::new(result.eq(v).into()),
				)
			});
			return post_implied_selections(prb, array.len(), index, selections, r);
		}
		let con = IntValArrayElement(IntArrayElementBounds::new(prb, array, index, result));
		prb.post_constraint(con).map(|_| ())
	}
}

impl ElementConstraint for View<IntVal> {
	type Constraint = IntArrayElementBounds<View<IntVal>, View<IntVal>, View<IntVal>>;
	type Result = View<IntVal>;

	fn define_result(prb: &mut Model, array: &[Self], _: View<IntVal>) -> Self::Result {
		let min = array
			.iter()
			.map(|v| v.min(prb))
			.min()
			.unwrap_or(IntVal::MIN);
		let max = array
			.iter()
			.map(|v| v.max(prb))
			.max()
			.unwrap_or(IntVal::MAX);
		prb.new_int_decision(min..=max)
	}

	fn element_constraint(
		prb: &mut Model,
		array: Vec<Self>,
		index: View<IntVal>,
		result: Self::Result,
		implied_by: Option<View<bool>>,
	) -> Result<(), Nogood<View<bool>>> {
		let con = IntArrayElementBounds::new(prb, array, index, result);
		prb.post_implied(implied_by, con)
	}
}

impl ElementConstraint for View<bool> {
	type Constraint = BoolDecisionArrayElement;
	type Result = View<bool>;

	fn define_result(prb: &mut Model, _: &[Self], _: View<IntVal>) -> Self::Result {
		prb.new_bool_decision()
	}

	fn element_constraint(
		prb: &mut Model,
		array: Vec<Self>,
		index: View<IntVal>,
		result: Self::Result,
		implied_by: Option<View<bool>>,
	) -> Result<(), Nogood<View<bool>>> {
		if let Some(r) = implied_by {
			// (index = i) -> (result <-> array[i])
			let selections = array.iter().enumerate().map(|(i, &b)| {
				Proposition::Implies(
					Box::new(index.eq(i as IntVal).into()),
					Box::new(Proposition::Equiv(vec![result.into(), b.into()])),
				)
			});
			return post_implied_selections(prb, array.len(), index, selections, r);
		}
		prb.post_constraint(Self::Constraint {
			index,
			array,
			result,
		})
		.map(|_| ())
	}
}

impl ElementConstraint for bool {
	type Constraint = IntSetContainsReif;
	type Result = View<bool>;

	fn define_result(prb: &mut Model, _: &[Self], _: View<IntVal>) -> Self::Result {
		prb.new_bool_decision()
	}

	fn element_constraint(
		prb: &mut Model,
		array: Vec<Self>,
		index: View<IntVal>,
		result: Self::Result,
		implied_by: Option<View<bool>>,
	) -> Result<(), Nogood<View<bool>>> {
		if let Some(r) = implied_by {
			// (index = i) -> (result <-> array[i])
			let selections = array.iter().enumerate().map(|(i, &b)| {
				let selected: Proposition<View<bool>> = index.eq(i as IntVal).into();
				let result: Proposition<View<bool>> = if b { result } else { !result }.into();
				Proposition::Implies(Box::new(selected), Box::new(result))
			});
			return post_implied_selections(prb, array.len(), index, selections, r);
		}
		// Convert array of boolean values to a set literals of the indices
		// where the value is true
		let mut ranges = Vec::new();
		let mut start = None;
		for (i, b) in array.iter().enumerate() {
			match (b, start) {
				(true, None) => start = Some(i as IntVal),
				(false, Some(s)) => {
					ranges.push(s..=(i - 1) as IntVal);
					start = None;
				}
				(false, None) | (true, Some(_)) => {}
			}
		}
		if let Some(s) = start {
			ranges.push(s..=array.len() as IntVal - 1);
		}

		prb.post_constraint(Self::Constraint {
			var: index,
			set: IntSet::from_iter(ranges),
			reif: result,
		})
		.map(|_| ())
	}
}
