import Arithmetic.Sparse

namespace Caffeine.Arithmetic

inductive Comparison where
  | le | lt | ge | gt | eq | ne

def Comparison.holds : Comparison → Int → Int → Prop
  | .le, a, b => a ≤ b
  | .lt, a, b => a < b
  | .ge, a, b => b ≤ a
  | .gt, a, b => b < a
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b

def Comparison.negate : Comparison → Comparison
  | .le => .gt
  | .lt => .ge
  | .ge => .lt
  | .gt => .le
  | .eq => .ne
  | .ne => .eq

inductive Row where
  | nonnegative (p : Polynomial)
  | zero (p : Polynomial)

def Row.polynomial : Row → Polynomial
  | .nonnegative p | .zero p => p

def Row.holds (values : Valuation) : Row → Prop
  | .nonnegative p => 0 ≤ p.eval values
  | .zero p => p.eval values = 0

inductive NormalizedLiteral where
  | row (fact : Row)
  | split (left right : Row)

def NormalizedLiteral.holds (values : Valuation) : NormalizedLiteral → Prop
  | .row fact => fact.holds values
  | .split left right => left.holds values ∨ right.holds values

def positiveBound (p : Polynomial) : Row := .nonnegative (p.subtract (Polynomial.constant 1))

def normalizeComparison (relation : Comparison) (a b : Expr) : NormalizedLiteral :=
  let forward := (a.sub b).normalize
  let backward := (b.sub a).normalize
  match relation with
  | .le => .row (.nonnegative backward)
  | .lt => .row (positiveBound backward)
  | .ge => .row (.nonnegative forward)
  | .gt => .row (positiveBound forward)
  | .eq => .row (.zero forward)
  | .ne => .split (positiveBound forward) (positiveBound backward)

def normalizeLiteral (relation : Comparison) (positive : Bool) (a b : Expr) : NormalizedLiteral :=
  normalizeComparison (if positive then relation else relation.negate) a b

private theorem strict_int {a b : Int} : 1 ≤ a - b ↔ b < a := by
  rw [← Int.add_le_iff_le_sub, Int.add_comm 1 b, ← Int.lt_iff_add_one_le]

private theorem disequality_split {a b : Int} : (b < a ∨ a < b) ↔ a ≠ b :=
  ⟨fun h => h.elim Int.ne_of_gt Int.ne_of_lt, fun h => (Int.lt_or_gt_of_ne h).symm⟩

private theorem negate_correct (relation : Comparison) (a b : Int) :
    relation.negate.holds a b ↔ ¬relation.holds a b := by
  cases relation with
  | le | ge => exact Int.not_le.symm
  | lt | gt => exact Int.not_lt.symm
  | eq => exact Iff.rfl
  | ne =>
    constructor
    · exact fun eq ne => ne eq
    · intro notNe
      by_cases eq : a = b
      · exact eq
      · exact (notNe eq).elim

private theorem normalizeComparison_correct (values : Valuation) (relation : Comparison) (a b : Expr) :
    (normalizeComparison relation a b).holds values ↔ relation.holds (a.eval values) (b.eval values) := by
  cases relation <;>
    simp only [normalizeComparison, Comparison.holds, NormalizedLiteral.holds, Row.holds,
      positiveBound, Polynomial.eval_subtract, Polynomial.eval_constant, Expr.norm_correct,
      Expr.eval, strict_int, Int.sub_nonneg, Int.sub_eq_zero, disequality_split]

-- AR-REL. Strictness has an exact one-unit offset. Disequality is a disjunction.
theorem normalizeLiteral_correct (values : Valuation) (relation : Comparison)
    (positive : Bool) (a b : Expr) :
    (normalizeLiteral relation positive a b).holds values ↔
      (if positive then relation.holds (a.eval values) (b.eval values)
        else ¬relation.holds (a.eval values) (b.eval values)) := by
  cases positive with
  | false => exact (normalizeComparison_correct values relation.negate a b).trans (negate_correct ..)
  | true => exact normalizeComparison_correct values relation a b

theorem equality_to_bound (values : Valuation) {p : Polynomial}
    (h : (Row.zero p).holds values) : (Row.nonnegative p).holds values := by
  change p.eval values = 0 at h
  change 0 ≤ p.eval values
  rw [h]
  exact Int.le_refl _

theorem equality_to_opposite_bound (values : Valuation) {p : Polynomial}
    (h : (Row.zero p).holds values) : (Row.nonnegative (p.scale (-1))).holds values := by
  change p.eval values = 0 at h
  change 0 ≤ (p.scale (-1)).eval values
  rw [Polynomial.eval_scale, h, Int.mul_zero]
  exact Int.le_refl _

theorem opposite_bounds_to_equality (values : Valuation) {p : Polynomial}
    (positive : (Row.nonnegative p).holds values)
    (negative : (Row.nonnegative (p.scale (-1))).holds values) : (Row.zero p).holds values := by
  change 0 ≤ p.eval values at positive
  change 0 ≤ (p.scale (-1)).eval values at negative
  change p.eval values = 0
  rw [Polynomial.eval_scale, Int.neg_mul, Int.one_mul] at negative
  exact Int.le_antisymm (Int.le_of_neg_le_neg negative) positive

theorem constant_bound (values : Valuation) {c : Int} (h : 0 ≤ c) :
    (Row.nonnegative (Polynomial.constant c)).holds values := by
  change 0 ≤ (Polynomial.constant c).eval values
  rw [Polynomial.eval_constant]
  exact h

theorem bound_weaken (values : Valuation) {p : Polynomial} {residual : Int}
    (bound : (Row.nonnegative p).holds values) (sign : 0 ≤ residual) :
    (Row.nonnegative (p.add (Polynomial.constant residual))).holds values := by
  change 0 ≤ (p.add (Polynomial.constant residual)).eval values
  rw [Polynomial.eval_add, Polynomial.eval_constant]
  exact Int.add_nonneg bound sign

structure WeightedRow where
  weight : Int
  row : Row

def WeightedRow.hasValidSign (weighted : WeightedRow) : Prop :=
  match weighted.row with
  | .zero _ => True
  | .nonnegative _ => 0 ≤ weighted.weight

def WeightedRow.hasZeroContribution (weighted : WeightedRow) : Prop :=
  match weighted.row with
  | .zero _ => True
  | .nonnegative _ => weighted.weight = 0

def weightedSum (rows : List WeightedRow) : Polynomial :=
  rows.foldr (fun entry rest => (entry.row.polynomial.scale entry.weight).add rest) []

private theorem weight_nonnegative (values : Valuation) (r : WeightedRow)
    (proof : r.row.holds values) (sign : r.hasValidSign) :
    0 ≤ r.weight * r.row.polynomial.eval values := by
  rcases r with ⟨weight, row⟩
  cases row with
  | zero p =>
    change p.eval values = 0 at proof
    change 0 ≤ weight * p.eval values
    rw [proof, Int.mul_zero]
    exact Int.le_refl _
  | nonnegative p => exact Int.mul_nonneg sign proof

private theorem weight_zero (values : Valuation) (r : WeightedRow)
    (proof : r.row.holds values) (eligibility : r.hasZeroContribution) :
    r.weight * r.row.polynomial.eval values = 0 := by
  rcases r with ⟨weight, row⟩
  cases row with
  | zero p =>
    change p.eval values = 0 at proof
    change weight * p.eval values = 0
    rw [proof, Int.mul_zero]
  | nonnegative p =>
    change weight = 0 at eligibility
    change weight * p.eval values = 0
    rw [eligibility, Int.zero_mul]

-- AR-LIN. Weighted equality inputs may have either sign. Only the bound
-- conclusion may be weakened by a nonnegative constant residual.
theorem linear_bound (values : Valuation) (rows : List WeightedRow)
    (premises : ∀ entry ∈ rows, entry.row.holds values ∧ entry.hasValidSign) :
    (Row.nonnegative (weightedSum rows)).holds values := by
  induction rows with
  | nil => exact Int.le_refl _
  | cons head tail ih =>
    have valid := premises head List.mem_cons_self
    have rest := ih (fun entry mem => premises entry (List.mem_cons_of_mem _ mem))
    change 0 ≤ ((head.row.polynomial.scale head.weight).add (weightedSum tail)).eval values
    rw [Polynomial.eval_add, Polynomial.eval_scale]
    exact Int.add_nonneg (weight_nonnegative _ _ valid.1 valid.2) rest

-- [BrockschmidtEtAl2017], Brockschmidt et al., CADE 2017, §5.1.
-- Extend the nonnegative combination to equalities and constant slack.
theorem linear_bound_with_residual (values : Valuation) (rows : List WeightedRow)
    (premises : ∀ entry ∈ rows, entry.row.holds values ∧ entry.hasValidSign)
    {residual : Int} (sign : 0 ≤ residual) :
    (Row.nonnegative ((weightedSum rows).add (Polynomial.constant residual))).holds values :=
  bound_weaken values (linear_bound values rows premises) sign

theorem linear_equality (values : Valuation) (rows : List WeightedRow)
    (premises : ∀ entry ∈ rows, entry.row.holds values ∧ entry.hasZeroContribution) :
    (Row.zero (weightedSum rows)).holds values := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    have valid := premises head List.mem_cons_self
    have rest := ih (fun entry mem => premises entry (List.mem_cons_of_mem _ mem))
    change (weightedSum tail).eval values = 0 at rest
    change ((head.row.polynomial.scale head.weight).add (weightedSum tail)).eval values = 0
    rw [Polynomial.eval_add, Polynomial.eval_scale, weight_zero _ _ valid.1 valid.2, rest,
      Int.add_zero]

-- AR-ROUND. Euclidean division by positive d floors, including negative c.
def ceilDiv (c d : Int) : Int := -((-c) / d)

theorem ceiling_le_iff {c d p : Int} (positive : 0 < d) :
    ceilDiv c d ≤ p ↔ c ≤ d * p := by
  change -((-c) / d) ≤ p ↔ c ≤ d * p
  have floor := Int.le_ediv_iff_mul_le (a := -p) (b := -c) positive
  rw [Int.neg_mul, Int.mul_comm p d] at floor
  constructor
  · intro h
    exact Int.le_of_neg_le_neg (floor.mp (Int.neg_le_iff.mp h))
  · intro h
    exact Int.neg_le_iff.mpr (floor.mpr (Int.neg_le_neg h))

theorem round_bound (values : Valuation) {source p : Polynomial} {c d : Int}
    (positive : 0 < d) (checked : source = (p.scale d).subtract (Polynomial.constant c))
    (premise : (Row.nonnegative source).holds values) :
    (Row.nonnegative (p.subtract (Polynomial.constant (ceilDiv c d)))).holds values := by
  subst source
  change 0 ≤ ((p.scale d).subtract (Polynomial.constant c)).eval values at premise
  rw [Polynomial.eval_subtract, Polynomial.eval_scale, Polynomial.eval_constant] at premise
  have rounded := (ceiling_le_iff positive).mpr (Int.sub_nonneg.mp premise)
  change 0 ≤ (p.subtract (Polynomial.constant (ceilDiv c d))).eval values
  rw [Polynomial.eval_subtract, Polynomial.eval_constant]
  exact Int.sub_nonneg.mpr rounded

-- The same rule stated in the kernel's residual orientation.
theorem round_residual (values : Valuation) {source p : Polynomial} {r d : Int}
    (positive : 0 < d) (checked : source = (p.scale d).add (Polynomial.constant r))
    (premise : (Row.nonnegative source).holds values) :
    (Row.nonnegative (p.add (Polynomial.constant (r / d)))).holds values := by
  subst source
  change 0 ≤ ((p.scale d).add (Polynomial.constant r)).eval values at premise
  rw [Polynomial.eval_add, Polynomial.eval_scale, Polynomial.eval_constant] at premise
  have floor := Int.le_ediv_iff_mul_le (a := -(p.eval values)) (b := r) positive
  rw [Int.neg_mul, Int.mul_comm (p.eval values) d] at floor
  have lower : -(d * p.eval values) ≤ r := by
    apply Int.sub_nonneg.mp
    rw [Int.sub_eq_add_neg, Int.neg_neg, Int.add_comm]
    exact premise
  have rounded := floor.mpr lower
  change 0 ≤ (p.add (Polynomial.constant (r / d))).eval values
  rw [Polynomial.eval_add, Polynomial.eval_constant]
  rw [Int.add_comm, ← Int.neg_neg (p.eval values), ← Int.sub_eq_add_neg]
  exact Int.sub_nonneg.mpr rounded

-- AR-POLY. Every product uses a checked sign or zero premise, except squares.
theorem square_bound (values : Valuation) (p : Polynomial) :
    (Row.nonnegative (p.multiply p)).holds values := by
  change 0 ≤ (p.multiply p).eval values
  rw [Polynomial.eval_multiply]
  by_cases sign : 0 ≤ p.eval values
  · exact Int.mul_nonneg sign sign
  · have nonpositive := Int.le_of_lt (Int.not_le.mp sign)
    exact Int.mul_nonneg_of_nonpos_of_nonpos nonpositive nonpositive

theorem nonnegative_product (values : Valuation) {p q : Polynomial}
    (left : (Row.nonnegative p).holds values) (right : (Row.nonnegative q).holds values) :
    (Row.nonnegative (p.multiply q)).holds values := by
  change 0 ≤ (p.multiply q).eval values
  rw [Polynomial.eval_multiply]
  exact Int.mul_nonneg left right

theorem equality_product (values : Valuation) {p q : Polynomial}
    (left : (Row.zero p).holds values) : (Row.zero (p.multiply q)).holds values := by
  change p.eval values = 0 at left
  change (p.multiply q).eval values = 0
  rw [Polynomial.eval_multiply, left, Int.zero_mul]

end Caffeine.Arithmetic
