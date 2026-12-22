import Arithmetic.Replay

namespace Caffeine.Arithmetic

-- Expansion of (x + 1)^2 is checked by exact sparse normalization.
example (values : Valuation) :
    let x := Expr.atom 0
    let y := x.add (.literal 1)
    (y.mul y).eval values = ((x.mul x).add ((Expr.literal 2).mul x) |>.add (.literal 1)).eval values := by
  dsimp only
  exact Expr.norm_zero_sub values (by decide)

-- Exact ceiling for negative multiples, negative nonmultiples, and positive nonmultiples.
example : ceilDiv (-2) 2 = -1 := by decide
example : ceilDiv (-3) 2 = -1 := by decide
example : ceilDiv 3 2 = 2 := by decide

-- Negating 0 = 0 gives two strict alternatives. Both close by a negative
-- constant, and the only returned proposition is the original equality.
example (values : Valuation) : Comparison.eq.holds ((Expr.literal 0).eval values)
    ((Expr.literal 0).eval values) := by
  refine close_target (context := []) (relation := .eq) (a := .literal 0) (b := .literal 0) ?_ values ?_
  · change Refutation [.split (.nonnegative (Polynomial.constant (-1)))
      (.nonnegative (Polynomial.constant (-1)))]
    exact .split List.mem_cons_self
      (.negativeConstant (by decide) List.mem_cons_self)
      (.negativeConstant (by decide) List.mem_cons_self)
  · intro _ mem
    cases mem

#print axioms Expr.norm_correct
#print axioms Expr.norm_zero_sub
#print axioms normalizeLiteral_correct
#print axioms equality_to_bound
#print axioms equality_to_opposite_bound
#print axioms opposite_bounds_to_equality
#print axioms constant_bound
#print axioms bound_weaken
#print axioms linear_bound_with_residual
#print axioms linear_equality
#print axioms ceiling_le_iff
#print axioms round_bound
#print axioms round_residual
#print axioms square_bound
#print axioms nonnegative_product
#print axioms equality_product
#print axioms Step.sound
#print axioms Refutation.sound
#print axioms close_target
#print axioms close_with_ground

end Caffeine.Arithmetic
