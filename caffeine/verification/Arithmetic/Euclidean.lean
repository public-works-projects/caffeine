import Arithmetic.Replay

namespace Caffeine.Arithmetic.Euclidean

-- [SMTLIBInts27] Ints 2.7, :definition and final :notes. At zero,
-- each symbol is a shared total function with its own arbitrary values.
structure Model where
  divZero : Int → Int
  modZero : Int → Int

def Model.quotient (model : Model) (n d : Int) : Int :=
  if d = 0 then model.divZero n else n / d

def Model.remainder (model : Model) (n d : Int) : Int :=
  if d = 0 then model.modZero n else n % d

theorem Model.zero_values (model : Model) (n : Int) :
    model.quotient n 0 = model.divZero n ∧ model.remainder n 0 = model.modZero n := by
  simp [Model.quotient, Model.remainder]

theorem arbitrary_zero_values (n q r : Int) :
    ∃ model : Model, model.quotient n 0 = q ∧ model.remainder n 0 = r :=
  ⟨⟨fun _ => q, fun _ => r⟩, rfl, rfl⟩

theorem Model.zero_congruent (model : Model) {n m : Int} (equal : n = m) :
    model.quotient n 0 = model.quotient m 0 ∧ model.remainder n 0 = model.remainder m 0 :=
  ⟨congrArg (fun x => model.quotient x 0) equal, congrArg (fun x => model.remainder x 0) equal⟩

theorem Model.recompose (model : Model) (n : Int) {d : Int} (nonzero : d ≠ 0) :
    n = model.quotient n d * d + model.remainder n d := by
  simpa only [Model.quotient, Model.remainder, ite_eq_right nonzero] using
    (Int.ediv_mul_add_emod n d).symm

theorem Model.lower (model : Model) (n : Int) {d : Int} (nonzero : d ≠ 0) :
    0 ≤ model.remainder n d := by
  simpa only [Model.remainder, ite_eq_right nonzero] using Int.emod_nonneg n nonzero

theorem Model.upper_pos (model : Model) (n : Int) {d : Int} (positive : 0 < d) :
    model.remainder n d < d := by
  simpa only [Model.remainder, ite_eq_right (Int.ne_of_gt positive)] using
    Int.emod_lt_of_pos n positive

theorem Model.upper_neg (model : Model) (n : Int) {d : Int} (negative : d < 0) :
    model.remainder n d < -d := by
  have bound := Int.emod_lt_of_pos n (Int.neg_pos.mpr negative)
  simpa only [Model.remainder, ite_eq_right (Int.ne_of_lt negative), Int.emod_neg] using bound

private theorem quotient_interval {n d q r upper : Int} (parts : n = q * d + r)
    (lowerBound : 0 ≤ r) (upperBound : r < upper) : q * d ≤ n ∧ n < q * d + upper := by
  exact ⟨parts ▸ Int.le_add_of_nonneg_right lowerBound,
    parts ▸ Int.add_lt_add_left upperBound (q * d)⟩

-- Signed quotient intervals, expressed without rational coercions.
theorem Model.quotient_pos (model : Model) (n : Int) {d : Int} (positive : 0 < d) :
    model.quotient n d * d ≤ n ∧ n < (model.quotient n d + 1) * d := by
  have nonzero := Int.ne_of_gt positive
  simpa only [Int.add_mul, Int.one_mul] using
    quotient_interval (model.recompose n nonzero) (model.lower n nonzero) (model.upper_pos n positive)

theorem Model.quotient_neg (model : Model) (n : Int) {d : Int} (negative : d < 0) :
    model.quotient n d * d ≤ n ∧ n < (model.quotient n d - 1) * d := by
  have nonzero := Int.ne_of_lt negative
  rw [Int.sub_mul, Int.one_mul]
  simpa only [Int.sub_eq_add_neg] using
    quotient_interval (model.recompose n nonzero) (model.lower n nonzero) (model.upper_neg n negative)

-- [Boute1992] §2.4, pp. 132–134. The quotient and nonnegative remainder
-- are the unique pair satisfying the division identity and magnitude bound.
def ExactPair (n d q r : Int) : Prop :=
  n = q * d + r ∧ 0 ≤ r ∧ r < (d.natAbs : Int)

theorem Model.exact_pair (model : Model) (n : Int) {d : Int} (nonzero : d ≠ 0) :
    ExactPair n d (model.quotient n d) (model.remainder n d) := by
  refine ⟨model.recompose n nonzero, model.lower n nonzero, ?_⟩
  rcases Int.lt_or_gt_of_ne nonzero with negative | positive
  · rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)]
    exact model.upper_neg n negative
  · rw [Int.natAbs_of_nonneg (Int.le_of_lt positive)]
    exact model.upper_pos n positive

private theorem unique_positive {n d q r q' r' : Int} (positive : 0 < d)
    (left : n = q * d + r) (leftLower : 0 ≤ r) (leftUpper : r < d)
    (right : n = q' * d + r') (rightLower : 0 ≤ r') (rightUpper : r' < d) :
    q = q' ∧ r = r' := by
  have impossible {a b s t : Int} (less : a < b) (first : n = a * d + s) (upper : s < d)
      (second : n = b * d + t) (lower : 0 ≤ t) : False := by
    have step := Int.mul_le_mul_of_nonneg_right (Int.lt_iff_add_one_le.mp less) (Int.le_of_lt positive)
    have gap : a * d + d ≤ b * d := by simpa only [Int.add_mul, Int.one_mul] using step
    apply Int.lt_irrefl n
    calc
      n = a * d + s := first
      _ < a * d + d := Int.add_lt_add_left upper (a * d)
      _ ≤ b * d := gap
      _ ≤ b * d + t := Int.le_add_of_nonneg_right lower
      _ = n := second.symm
  have same : q = q' := by
    rcases Int.lt_trichotomy q q' with less | equal | greater
    · exact (impossible less left leftUpper right rightLower).elim
    · exact equal
    · exact (impossible greater right rightUpper left leftLower).elim
  refine ⟨same, ?_⟩
  rw [same] at left
  exact Int.add_left_cancel (left.symm.trans right)

theorem ExactPair.unique {n d q r q' r' : Int} (nonzero : d ≠ 0)
    (left : ExactPair n d q r) (right : ExactPair n d q' r') : q = q' ∧ r = r' := by
  obtain ⟨left, leftLower, leftUpper⟩ := left
  obtain ⟨right, rightLower, rightUpper⟩ := right
  rcases Int.lt_or_gt_of_ne nonzero with negative | positive
  · rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)] at leftUpper rightUpper
    have pos := Int.neg_pos.mpr negative
    have leftNeg : n = (-q) * (-d) + r := by simpa only [Int.neg_mul_neg] using left
    have rightNeg : n = (-q') * (-d) + r' := by simpa only [Int.neg_mul_neg] using right
    obtain ⟨quotient, remainder⟩ :=
      unique_positive pos leftNeg leftLower leftUpper rightNeg rightLower rightUpper
    exact ⟨Int.neg_inj.mp quotient, remainder⟩
  · rw [Int.natAbs_of_nonneg (Int.le_of_lt positive)] at leftUpper rightUpper
    exact unique_positive positive left leftLower leftUpper right rightLower rightUpper

theorem Model.exact_values (model : Model) {n d q r : Int} (nonzero : d ≠ 0)
    (certificate : ExactPair n d q r) : model.quotient n d = q ∧ model.remainder n d = r :=
  ExactPair.unique nonzero (model.exact_pair n nonzero) certificate

theorem Model.quotient_value (model : Model) {n d q r : Int} (nonzero : d ≠ 0)
    (certificate : ExactPair n d q r) : model.quotient n d = q :=
  (model.exact_values nonzero certificate).1

theorem Model.remainder_value (model : Model) {n d q r : Int} (nonzero : d ≠ 0)
    (certificate : ExactPair n d q r) : model.remainder n d = r :=
  (model.exact_values nonzero certificate).2

-- [Why3IntEuclidean] int.EuclideanDivision, Div_mod and Mod_bound.
-- R-ARITH-06 projects one exact row at a time, with a sign-specific upper bound.
inductive Law where
  | identity | lower | upperPositive | upperNegative

def Law.guard : Law → Comparison
  | .identity | .lower => .ne
  | .upperPositive => .gt
  | .upperNegative => .lt

def Law.conclusion (law : Law) (n d q r : Expr) : NormalizedLiteral :=
  match law with
  | .identity => normalizeLiteral .eq true n ((q.mul d).add r)
  | .lower => normalizeLiteral .le true (.literal 0) r
  | .upperPositive => normalizeLiteral .lt true r d
  | .upperNegative => normalizeLiteral .lt true r ((Expr.literal 0).sub d)

-- The adapter binds the quotient and remainder to the same typed operands.
-- Exact normalization then gives the stated row without introducing weakening.
theorem Law.conclusion_sound (law : Law) (model : Model) (values : Valuation) (n d q r : Expr)
    (quotient : q.eval values = model.quotient (n.eval values) (d.eval values))
    (remainder : r.eval values = model.remainder (n.eval values) (d.eval values))
    (guard : law.guard.holds (d.eval values) 0) : (law.conclusion n d q r).holds values := by
  cases law
  · apply (normalizeLiteral_correct values .eq true n ((q.mul d).add r)).mpr
    change n.eval values = q.eval values * d.eval values + r.eval values
    rw [quotient, remainder]
    exact model.recompose (n.eval values) guard
  · apply (normalizeLiteral_correct values .le true (.literal 0) r).mpr
    change 0 ≤ r.eval values
    rw [remainder]
    exact model.lower (n.eval values) guard
  · apply (normalizeLiteral_correct values .lt true r d).mpr
    change r.eval values < d.eval values
    rw [remainder]
    exact model.upper_pos (n.eval values) guard
  · apply (normalizeLiteral_correct values .lt true r ((Expr.literal 0).sub d)).mpr
    change r.eval values < 0 - d.eval values
    rw [remainder, Int.zero_sub]
    exact model.upper_neg (n.eval values) guard

-- This lemma uses membership in a valid context. Replay must separately
-- match the typed divisor and require an earlier public whole fact.
theorem scoped_guard {context : Context} {values : Valuation} {guard : Comparison} {d : Expr}
    (earlier : context.holds values)
    (source : normalizeLiteral guard true d (.literal 0) ∈ context) :
    guard.holds (d.eval values) 0 :=
  (normalizeLiteral_correct values guard true d (.literal 0)).mp (earlier _ source)

theorem Law.checked_row (law : Law) (model : Model) (values : Valuation) {n d q r : Expr}
    {row : Row} (exactRow : law.conclusion n d q r = .row row)
    (quotient : q.eval values = model.quotient (n.eval values) (d.eval values))
    (remainder : r.eval values = model.remainder (n.eval values) (d.eval values))
    (guard : law.guard.holds (d.eval values) 0) : row.holds values := by
  have sound := law.conclusion_sound model values n d q r quotient remainder guard
  rw [exactRow] at sound
  exact sound

theorem Law.checked_scoped_row (law : Law) (model : Model) (values : Valuation) {n d q r : Expr}
    {context : Context} {row : Row} (earlier : context.holds values)
    (source : normalizeLiteral law.guard true d (.literal 0) ∈ context)
    (exactRow : law.conclusion n d q r = .row row)
    (quotient : q.eval values = model.quotient (n.eval values) (d.eval values))
    (remainder : r.eval values = model.remainder (n.eval values) (d.eval values)) :
    row.holds values :=
  law.checked_row model values exactRow quotient remainder (scoped_guard earlier source)

theorem zero_not_idempotent :
    ∃ model : Model, ∀ n,
      model.quotient (model.quotient n 0) 0 ≠ model.quotient n 0 ∧
      model.remainder (model.remainder n 0) 0 ≠ model.remainder n 0 := by
  refine ⟨⟨fun n => n - 1, fun n => n + 1⟩, fun n => ⟨?_, ?_⟩⟩
  · exact Int.ne_of_lt (Int.sub_lt_self (n - 1) (by decide))
  · exact Int.ne_of_gt (Int.lt_add_of_pos_right (n + 1) (by decide))

example (model : Model) : model.quotient (-17) 5 = -4 ∧ model.remainder (-17) 5 = 3 :=
  model.exact_values (by decide) (by unfold ExactPair; decide)

example (model : Model) : model.quotient (-17) (-5) = 4 ∧ model.remainder (-17) (-5) = 3 :=
  model.exact_values (by decide) (by unfold ExactPair; decide)

example : ¬ExactPair (-17) (-5) 3 (-2) := by
  unfold ExactPair
  decide

#print axioms Model.zero_values
#print axioms arbitrary_zero_values
#print axioms Model.zero_congruent
#print axioms Model.recompose
#print axioms Model.lower
#print axioms Model.upper_pos
#print axioms Model.upper_neg
#print axioms Model.quotient_pos
#print axioms Model.quotient_neg
#print axioms Model.exact_pair
#print axioms ExactPair.unique
#print axioms Model.exact_values
#print axioms Model.quotient_value
#print axioms Model.remainder_value
#print axioms Law.conclusion_sound
#print axioms scoped_guard
#print axioms Law.checked_row
#print axioms Law.checked_scoped_row
#print axioms zero_not_idempotent

end Caffeine.Arithmetic.Euclidean
