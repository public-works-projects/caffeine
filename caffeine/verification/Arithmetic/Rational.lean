import Init.Data.Rat.Lemmas

namespace Caffeine.Arithmetic.Rational

-- RR-LITERAL. SMT-LIB Reals 2.7 [SMTLIBReals27], :values and :definition.
-- Coefficients require positive denominators. Lean Rat [LeanRat435],
-- Init.Data.Rat.Basic and Lemmas, supplies the gcd and cross-product formulas.
-- These proofs use the project's pinned Lean 4.35.
structure Fraction where
  num : Int
  den : Nat
  den_pos : 0 < den

def Fraction.value (x : Fraction) : Rat := mkRat x.num x.den

def Fraction.add (x y : Fraction) : Fraction :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Fraction.mul (x y : Fraction) : Fraction :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Fraction.neg (x : Fraction) : Fraction := ⟨-x.num, x.den, x.den_pos⟩

def Fraction.decimal (digits : Int) (places : Nat) : Fraction :=
  ⟨digits, 10 ^ places, Nat.pow_pos (by decide)⟩

theorem Fraction.reduced_coordinates (x : Fraction) :
    let g := x.num.natAbs.gcd x.den
    x.value.num = x.num / (g : Int) ∧ x.value.den = x.den / g ∧
      (g : Int) ∣ x.num ∧ g ∣ x.den ∧ x.value.num.natAbs.Coprime x.value.den := by
  refine ⟨?_, ?_, Rat.normalize.dvd_num rfl, Rat.normalize.dvd_den rfl, x.value.reduced⟩
  · simp [value, ← Rat.normalize_eq_mkRat (Nat.ne_of_gt x.den_pos)]
  · simp [value, ← Rat.normalize_eq_mkRat (Nat.ne_of_gt x.den_pos)]

theorem Fraction.reduction_exact (x : Fraction) :
    let g := x.num.natAbs.gcd x.den
    x.value.num * (g : Int) = x.num ∧ x.value.den * g = x.den := by
  obtain ⟨num, den, dvd_num, dvd_den, _⟩ := x.reduced_coordinates
  dsimp
  rw [num, den]
  exact ⟨Int.ediv_mul_cancel dvd_num, Nat.div_mul_cancel dvd_den⟩

theorem Fraction.cancel_correct {x y : Fraction} {factor : Nat} (positive : 0 < factor)
    (num : x.num = y.num * (factor : Int)) (den : x.den = y.den * factor) :
    x.value = y.value := by
  unfold value
  rw [num, den]
  exact Rat.mkRat_mul_right (Nat.ne_of_gt positive)

theorem Fraction.add_correct (x y : Fraction) : (x.add y).value = x.value + y.value :=
  (Rat.mkRat_add_mkRat x.num y.num (Nat.ne_of_gt x.den_pos) (Nat.ne_of_gt y.den_pos)).symm

theorem Fraction.mul_correct (x y : Fraction) : (x.mul y).value = x.value * y.value :=
  (Rat.mkRat_mul_mkRat x.num y.num x.den y.den).symm

theorem Fraction.neg_correct (x : Fraction) : x.neg.value = -x.value :=
  (Rat.neg_mkRat x.num x.den).symm

theorem Fraction.decimal_correct (digits : Int) (places : Nat) :
    (decimal digits places).value = (digits : Rat) / ((10 ^ places : Nat) : Rat) :=
  Rat.mkRat_eq_div digits (10 ^ places)

theorem Fraction.eq_correct (x y : Fraction) :
    x.value = y.value ↔ x.num * y.den = y.num * x.den :=
  Rat.mkRat_eq_iff (Nat.ne_of_gt x.den_pos) (Nat.ne_of_gt y.den_pos)

theorem Fraction.reduced_pair_unique (x y : Fraction)
    (hx : x.num.natAbs.Coprime x.den) (hy : y.num.natAbs.Coprime y.den) :
    x.value = y.value ↔ x.num = y.num ∧ x.den = y.den := by
  unfold value
  rw [← Rat.mk_eq_mkRat x.num x.den (Nat.ne_of_gt x.den_pos) hx,
    ← Rat.mk_eq_mkRat y.num y.den (Nat.ne_of_gt y.den_pos) hy]
  exact ⟨fun h => ⟨congrArg Rat.num h, congrArg Rat.den h⟩, fun h => Rat.ext h.1 h.2⟩

theorem Fraction.zero_correct (x : Fraction) : x.value = 0 ↔ x.num = 0 :=
  Rat.mkRat_eq_zero (Nat.ne_of_gt x.den_pos)

theorem Fraction.canonical_zero (x : Fraction) (zero : x.num = 0) :
    x.value.num = 0 ∧ x.value.den = 1 := by
  rw [(x.zero_correct).2 zero]
  exact ⟨rfl, rfl⟩

theorem Fraction.nonneg_correct (x : Fraction) : 0 ≤ x.value ↔ 0 ≤ x.num := by
  rw [value, ← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr x.den_pos)

theorem Fraction.le_correct (x y : Fraction) :
    x.value ≤ y.value ↔ x.num * y.den ≤ y.num * x.den := by
  have diff : (y.add x.neg).value = y.value - x.value := by
    rw [add_correct, neg_correct, Rat.sub_eq_add_neg]
  rw [Rat.le_iff_sub_nonneg, ← diff, nonneg_correct]
  simpa only [add, neg, Int.neg_mul, Int.sub_eq_add_neg] using
    (Int.sub_nonneg (a := y.num * x.den) (b := x.num * y.den))

theorem Fraction.lt_correct (x y : Fraction) :
    x.value < y.value ↔ x.num * y.den < y.num * x.den := by
  simpa only [Rat.not_le, Int.not_le] using not_congr (le_correct y x)

theorem Fraction.pos_correct (x : Fraction) : 0 < x.value ↔ 0 < x.num := by
  have h := lt_correct ⟨0, 1, by decide⟩ x
  simpa [value] using h

theorem Fraction.negative_correct (x : Fraction) : x.value < 0 ↔ x.num < 0 := by
  simpa only [Rat.not_le, Int.not_le] using not_congr (nonneg_correct x)

/-- An unsigned denominator and the magnitude of a signed numerator fit in bits. -/
def Fits (bits : Nat) (num : Int) (den : Nat) : Prop :=
  num.natAbs < 2 ^ bits ∧ den < 2 ^ bits

instance (bits : Nat) (num : Int) (den : Nat) : Decidable (Fits bits num den) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Pure width and denominator model. Replay's cumulative work costs are separate. -/
def checked (num : Int) (den : Nat) : Option Rat :=
  if den ≠ 0 ∧ Fits 8193 num den then
    let reduced := mkRat num den
    if Fits 4096 reduced.num reduced.den then some reduced else none
  else none

theorem checked_iff (num : Int) (den : Nat) (r : Rat) :
    checked num den = some r ↔
      den ≠ 0 ∧ Fits 8193 num den ∧ Fits 4096 r.num r.den ∧ r = mkRat num den := by
  by_cases raw : den ≠ 0 ∧ Fits 8193 num den
  · by_cases bounded : Fits 4096 (mkRat num den).num (mkRat num den).den
    · rw [checked, ite_eq_left raw, ite_eq_left bounded, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨raw.1, raw.2, bounded, rfl⟩
      · exact fun h => h.2.2.2.symm
    · rw [checked, ite_eq_left raw, ite_eq_right bounded]
      constructor
      · intro impossible
        contradiction
      · rintro ⟨_, _, width, rfl⟩
        exact (bounded width).elim
  · rw [checked, ite_eq_right raw]
    constructor
    · intro impossible
      contradiction
    · exact fun h => (raw ⟨h.1, h.2.1⟩).elim

theorem checked_zero_denominator (num : Int) : checked num 0 = none := by
  simp [checked]

abbrev Fraction.publish (x : Fraction) : Option Rat := checked x.num x.den

theorem Fraction.publish_iff {x : Fraction} {r : Rat} (raw : Fits 8193 x.num x.den) :
    x.publish = some r ↔ Fits 4096 r.num r.den ∧ r = x.value :=
  ⟨fun h => ((checked_iff ..).1 h).2.2,
    fun h => (checked_iff ..).2 ⟨Nat.ne_of_gt x.den_pos, raw, h⟩⟩

theorem Fraction.publish_add {x y : Fraction} {r : Rat} (accepted : (x.add y).publish = some r) :
    r = x.value + y.value :=
  ((checked_iff ..).1 accepted).2.2.2.trans (add_correct x y)

theorem Fraction.publish_mul {x y : Fraction} {r : Rat} (accepted : (x.mul y).publish = some r) :
    r = x.value * y.value :=
  ((checked_iff ..).1 accepted).2.2.2.trans (mul_correct x y)

theorem Fraction.publish_neg {x : Fraction} {r : Rat} (accepted : x.neg.publish = some r) :
    r = -x.value :=
  ((checked_iff ..).1 accepted).2.2.2.trans (neg_correct x)

theorem Fraction.publish_decimal {digits : Int} {places : Nat} {r : Rat}
    (accepted : (decimal digits places).publish = some r) :
    r = (digits : Rat) / ((10 ^ places : Nat) : Rat) :=
  ((checked_iff ..).1 accepted).2.2.2.trans (decimal_correct digits places)

private theorem product_fits {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    a * b < 2 ^ (w + w) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

private theorem room_for_sum (w : Nat) : 2 ^ (w + w) < (2 : Nat) ^ (w + w + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem Fraction.add_fits {w : Nat} {x y : Fraction}
    (a : Fits w x.num x.den) (b : Fits w y.num y.den) :
    Fits (w + w + 1) (x.add y).num (x.add y).den := by
  have left := product_fits a.1 b.2
  have right := product_fits b.1 a.2
  constructor
  · calc
      _ ≤ x.num.natAbs * y.den + y.num.natAbs * x.den := by
        simpa only [add, Int.natAbs_mul, Int.natAbs_natCast] using
          Int.natAbs_add_le (x.num * y.den) (y.num * x.den)
      _ < 2 ^ (w + w) * 2 := by
        rw [Nat.mul_two]
        exact Nat.add_lt_add left right
      _ = _ := (Nat.pow_succ 2 (w + w)).symm
  · exact Nat.lt_trans (product_fits a.2 b.2) (room_for_sum w)

theorem Fraction.mul_fits {w : Nat} {x y : Fraction}
    (a : Fits w x.num x.den) (b : Fits w y.num y.den) :
    Fits (w + w) (x.mul y).num (x.mul y).den := by
  exact ⟨by simpa only [mul, Int.natAbs_mul] using product_fits a.1 b.1,
    product_fits a.2 b.2⟩

theorem Fraction.neg_fits {w : Nat} {x : Fraction} (a : Fits w x.num x.den) :
    Fits w x.neg.num x.neg.den := by
  simpa only [Fits, neg, Int.natAbs_neg] using a

section
set_option exponentiation.threshold 8193

example : checked 0 0 = none ∧ checked 1 0 = none :=
  ⟨checked_zero_denominator _, checked_zero_denominator _⟩
example : checked (-2) 6 = some (mkRat (-1) 3) := by decide
example : ((Fraction.decimal 1 1).add (Fraction.decimal 2 1)).publish =
    some (Fraction.decimal 3 1).value := by decide
example : (Fraction.decimal (-5) 1).value < (Fraction.decimal (-4) 1).value := by decide

example : checked (2 ^ 4095) (2 ^ 4095 + 1) =
    some (mkRat (2 ^ 4095) (2 ^ 4095 + 1)) := by decide
example : checked (2 ^ 4096) 1 = none := by decide
example : checked 1 (2 ^ 4096) = none := by decide
-- Cancellation can salvage fields wider than the published limit.
example : checked (2 ^ 8192) (2 ^ 8192) = some 1 := by decide
example : checked (2 ^ 8193) (2 ^ 8193) = none := by decide
end

#print axioms Fraction.reduced_coordinates
#print axioms Fraction.reduction_exact
#print axioms Fraction.cancel_correct
#print axioms Fraction.add_correct
#print axioms Fraction.mul_correct
#print axioms Fraction.neg_correct
#print axioms Fraction.decimal_correct
#print axioms Fraction.eq_correct
#print axioms Fraction.reduced_pair_unique
#print axioms Fraction.zero_correct
#print axioms Fraction.canonical_zero
#print axioms Fraction.nonneg_correct
#print axioms Fraction.le_correct
#print axioms Fraction.lt_correct
#print axioms Fraction.pos_correct
#print axioms Fraction.negative_correct
#print axioms checked_iff
#print axioms checked_zero_denominator
#print axioms Fraction.publish_iff
#print axioms Fraction.publish_add
#print axioms Fraction.publish_mul
#print axioms Fraction.publish_neg
#print axioms Fraction.publish_decimal
#print axioms Fraction.add_fits
#print axioms Fraction.mul_fits
#print axioms Fraction.neg_fits

end Caffeine.Arithmetic.Rational
