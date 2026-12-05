//! Types and methods used to build integer linear constraints.

use std::{
	hash::Hash,
	iter::Sum,
	mem,
	ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};

use rustc_hash::FxHashMap;

use crate::{
	IntVal,
	model::{
		View,
		view::{boolean::BoolView, integer::IntView},
	},
	solver,
};

/// Representation of a comparison operator.
pub(crate) enum Comparator {
	/// `<`, i.e. Less then
	Less,
	/// `<=`, i.e. Less than or equal to
	LessEqual,
	/// `==`, i.e. Equal to
	Equal,
	/// `>=`, i.e. Greater than or equal to
	GreaterEqual,
	/// `>`, i.e. Greater than
	Greater,
	/// `!=`, i.e. Not equal to
	NotEqual,
}

/// Object that represents a sum of (linear transformations of) integer
/// decision variables and a constant.
///
/// This object is generally created when [`View<IntVal>`] objects are added
/// together. Using the [`Model::linear`](crate::model::Model::linear) method,
/// these expressions can be used to create
/// [`IntLinear`](crate::constraints::int_linear::IntLinear) constraints and add
/// them to the [`Model`](crate::model::Model).
///
/// The expression is generic over the view type `V` of its terms. The default
/// is the view of the [`Model`](crate::model::Model) layer. An expression over
/// [`solver::View<IntVal>`] describes a linear objective for
/// [`Solver::solve`](crate::solver::Solver::solve).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntLinearExp<V = View<IntVal>>
where
	V: LinearTerm,
{
	/// The (linear transformation of) integer decision variables that are added
	/// together.
	pub(crate) terms: FxHashMap<V, IntVal>,
	/// Additional constant offset to add to the linear expression.
	pub(crate) offset: IntVal,
}

/// An integer view type that can be a term of an [`IntLinearExp`].
///
/// This trait is sealed: it is implemented only for the integer views of the
/// model and solver layers.
pub trait LinearTerm: Copy + Eq + Hash + private::Sealed {
	/// Split the view into its underlying unscaled view (if it is not
	/// constant), the scale applied to it, and the constant offset.
	///
	/// The underlying view is normalized, so that two views of the same
	/// decision variable give the same underlying view.
	#[doc(hidden)]
	fn into_term(self) -> (Option<Self>, IntVal, IntVal);
}

impl<V: LinearTerm> IntLinearExp<V> {
	/// Add `mult` times the given view to the expression.
	pub(crate) fn add_scaled(&mut self, view: V, mult: IntVal) {
		let (base, scale, offset) = view.into_term();
		if let Some(base) = base {
			*self.terms.entry(base).or_default() += scale * mult;
		}
		self.offset += offset * mult;
	}
}

impl<V: LinearTerm> Add<IntLinearExp<V>> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn add(mut self, rhs: IntLinearExp<V>) -> Self::Output {
		self += rhs;
		self
	}
}

impl<V: LinearTerm> Add<IntVal> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn add(mut self, rhs: IntVal) -> Self::Output {
		self += rhs;
		self
	}
}

impl<V: LinearTerm> Add<V> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn add(mut self, rhs: V) -> Self::Output {
		self += rhs;
		self
	}
}

impl Add<View<bool>> for IntLinearExp {
	type Output = IntLinearExp;

	fn add(mut self, rhs: View<bool>) -> Self::Output {
		self += rhs;
		self
	}
}

impl<V: LinearTerm> AddAssign<IntLinearExp<V>> for IntLinearExp<V> {
	fn add_assign(&mut self, mut rhs: IntLinearExp<V>) {
		if rhs.terms.len() > self.terms.len() {
			mem::swap(&mut self.terms, &mut rhs.terms);
		}
		for (var, scale) in rhs.terms {
			*self.terms.entry(var).or_default() += scale;
		}
		self.offset += rhs.offset;
	}
}

impl<V: LinearTerm> AddAssign<IntVal> for IntLinearExp<V> {
	fn add_assign(&mut self, rhs: IntVal) {
		self.offset += rhs;
	}
}

impl<V: LinearTerm> AddAssign<V> for IntLinearExp<V> {
	fn add_assign(&mut self, rhs: V) {
		self.add_scaled(rhs, 1);
	}
}

impl AddAssign<View<bool>> for IntLinearExp {
	fn add_assign(&mut self, rhs: View<bool>) {
		let rhs: View<IntVal> = rhs.into();
		*self += rhs;
	}
}

impl<V: LinearTerm> From<IntVal> for IntLinearExp<V> {
	fn from(offset: IntVal) -> Self {
		IntLinearExp {
			terms: FxHashMap::default(),
			offset,
		}
	}
}

impl<V: LinearTerm> From<V> for IntLinearExp<V> {
	fn from(decision: V) -> Self {
		IntLinearExp::from(0) + decision
	}
}

impl<V: LinearTerm> Mul<IntVal> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn mul(mut self, rhs: IntVal) -> Self::Output {
		self *= rhs;
		self
	}
}

impl<V: LinearTerm> MulAssign<IntVal> for IntLinearExp<V> {
	fn mul_assign(&mut self, rhs: IntVal) {
		self.terms.iter_mut().for_each(|(_, mult)| *mult *= rhs);
		self.offset *= rhs;
	}
}

impl<V: LinearTerm> Neg for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn neg(mut self) -> Self::Output {
		self *= -1;
		self
	}
}

impl<V: LinearTerm> Sub<IntLinearExp<V>> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn sub(mut self, rhs: IntLinearExp<V>) -> Self::Output {
		self -= rhs;
		self
	}
}

impl<V: LinearTerm> Sub<IntVal> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn sub(mut self, rhs: IntVal) -> Self::Output {
		self -= rhs;
		self
	}
}

impl<V: LinearTerm> Sub<V> for IntLinearExp<V> {
	type Output = IntLinearExp<V>;

	fn sub(mut self, rhs: V) -> Self::Output {
		self -= rhs;
		self
	}
}

impl Sub<View<bool>> for IntLinearExp {
	type Output = IntLinearExp;

	fn sub(mut self, rhs: View<bool>) -> Self::Output {
		self -= rhs;
		self
	}
}

impl<V: LinearTerm> SubAssign<IntLinearExp<V>> for IntLinearExp<V> {
	fn sub_assign(&mut self, rhs: IntLinearExp<V>) {
		self.add_assign(-rhs);
	}
}

impl<V: LinearTerm> SubAssign<IntVal> for IntLinearExp<V> {
	fn sub_assign(&mut self, rhs: IntVal) {
		self.offset -= rhs;
	}
}

impl<V: LinearTerm> SubAssign<V> for IntLinearExp<V> {
	fn sub_assign(&mut self, rhs: V) {
		self.add_scaled(rhs, -1);
	}
}

impl SubAssign<View<bool>> for IntLinearExp {
	fn sub_assign(&mut self, rhs: View<bool>) {
		self.add_assign(rhs * -1);
	}
}

impl<V: LinearTerm> Sum<IntLinearExp<V>> for IntLinearExp<V> {
	fn sum<I: Iterator<Item = IntLinearExp<V>>>(iter: I) -> Self {
		let mut result = IntLinearExp::from(0);
		for item in iter {
			result += item;
		}
		result
	}
}

impl<V: LinearTerm> Sum<V> for IntLinearExp<V> {
	fn sum<I: Iterator<Item = V>>(iter: I) -> Self {
		let mut result = IntLinearExp::from(0);
		for item in iter {
			result += item;
		}
		result
	}
}

impl Sum<View<bool>> for IntLinearExp {
	fn sum<I: Iterator<Item = View<bool>>>(iter: I) -> Self {
		let mut result = IntLinearExp::from(0);
		for item in iter {
			result += item;
		}
		result
	}
}

impl LinearTerm for View<IntVal> {
	fn into_term(self) -> (Option<Self>, IntVal, IntVal) {
		match self.0 {
			IntView::Const(c) => (None, 0, c),
			IntView::Linear(lin) => (Some(lin.var.into()), lin.scale.get(), lin.offset),
			IntView::Bool(lin) => {
				if let BoolView::Const(c) = lin.var.0 {
					return (None, 0, lin.transform_val(c as IntVal));
				}
				let (mut var, mut scale, mut offset) = (lin.var, lin.scale.get(), lin.offset);
				// Use the positive form of the Boolean view, so that a view and
				// its negation share one term.
				if matches!(var.0, BoolView::Decision(v) if v.is_negated())
					|| matches!(
						var.0,
						BoolView::IntNotEq(_, _) | BoolView::IntGreaterEq(_, _)
					) {
					var = !var;
					offset += scale;
					scale = -scale;
				}
				(Some(var.into()), scale, offset)
			}
		}
	}
}

impl private::Sealed for View<IntVal> {}

impl LinearTerm for solver::View<IntVal> {
	fn into_term(self) -> (Option<Self>, IntVal, IntVal) {
		use solver::view::integer::IntView;

		match self.0 {
			IntView::Const(c) => (None, 0, c),
			IntView::Linear(lin) => (Some(lin.var.into()), lin.scale.get(), lin.offset),
			IntView::Bool(lin) => {
				let (mut var, mut scale, mut offset) = (lin.var, lin.scale.get(), lin.offset);
				// Use the positive literal, so that a literal and its negation
				// share one term.
				if var.is_negated() {
					var = !var;
					offset += scale;
					scale = -scale;
				}
				(Some(var.into()), scale, offset)
			}
		}
	}
}

impl private::Sealed for solver::View<IntVal> {}

/// Sealing helpers for [`LinearTerm`].
mod private {
	/// Helper trait that ensures that the [`LinearTerm`](crate::model::expressions::linear::LinearTerm)
	/// trait cannot be implemented outside of this crate.
	pub trait Sealed {}
}

#[cfg(test)]
mod tests {
	use std::num::NonZero;

	use crate::{
		IntVal,
		model::expressions::linear::IntLinearExp,
		solver::{Solver, View},
	};

	#[test]
	fn solver_views_share_terms() {
		let mut slv: Solver = Solver::default();
		let x = slv.new_int_decision(0..=5).view();
		let b: View<bool> = slv.new_bool_decision().into();
		let b_int: View<IntVal> = b.into();

		// `(3x + 2) - x + 2 * (1 - b) + 4b - 1`
		let mut exp = IntLinearExp::from(x * NonZero::new(3).unwrap() + 2);
		exp -= x;
		exp += (!b) * 2;
		exp = exp + b * 4 - 1;

		assert_eq!(exp.offset, 3);
		assert_eq!(exp.terms.len(), 2);
		assert_eq!(exp.terms[&x], 2);
		assert_eq!(exp.terms[&b_int], 2);

		// Constant views only change the offset.
		let exp = exp + View::<IntVal>::from(7);
		assert_eq!(exp.offset, 10);
		assert_eq!(exp.terms.len(), 2);
	}
}
