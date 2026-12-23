import Arithmetic.Rational
import Arithmetic.RealRules.Order

namespace Caffeine.Arithmetic.Mixed

open RealRules

variable {A : Type u} {R : OrderedRing A}

-- MR-CAST. SMT-LIB Reals_Ints 2.7 [SMTLIBRealsInts27], :funs and
-- :definition. The Int interpretation is the restriction of the ordered
-- rational embedding to integral values, so the two casts agree there.
def intValue (E : RatEmbedding R) (n : Int) : A := E.value (n : Rat)

theorem int_eq (E : RatEmbedding R) {n m : Int} : intValue E n = intValue E m ↔ n = m :=
  ⟨fun h => Rat.intCast_inj.mp (E.injective h), congrArg (intValue E)⟩

theorem int_le (E : RatEmbedding R) {n m : Int} : R.le (intValue E n) (intValue E m) ↔ n ≤ m :=
  E.map_le.trans Rat.intCast_le_intCast

theorem int_lt (E : RatEmbedding R) {n m : Int} : R.lt (intValue E n) (intValue E m) ↔ n < m :=
  E.map_lt.trans Rat.intCast_lt_intCast

theorem int_zero (E : RatEmbedding R) : intValue E 0 = R.zero := by
  rw [intValue, Rat.intCast_zero, E.map_zero]

theorem int_one (E : RatEmbedding R) : intValue E 1 = R.one := by
  rw [intValue, Rat.intCast_one, E.map_one]

theorem int_add (E : RatEmbedding R) (n m : Int) :
    intValue E (n + m) = R.add (intValue E n) (intValue E m) := by
  unfold intValue
  rw [Rat.intCast_add, E.map_add]

theorem int_neg (E : RatEmbedding R) (n : Int) : intValue E (-n) = R.neg (intValue E n) := by
  unfold intValue
  rw [Rat.intCast_neg, E.map_neg]

theorem int_sub (E : RatEmbedding R) (n m : Int) :
    intValue E (n - m) = R.sub (intValue E n) (intValue E m) := by
  rw [Int.sub_eq_add_neg, int_add, int_neg, OrderedRing.sub]

theorem int_mul (E : RatEmbedding R) (n m : Int) :
    intValue E (n * m) = R.mul (intValue E n) (intValue E m) := by
  unfold intValue
  rw [Rat.intCast_mul, E.map_mul]

-- MR-FLOOR. [MathlibFloorDefs], FloorRing.gc_coe_floor and Int.le_floor.
-- Assume existence using the SMT-LIB floor interval and derive uniqueness
-- and order transfer. No floor operation is assumed for an unaided ring.
def FloorInterval (E : RatEmbedding R) (x : A) (q : Int) : Prop :=
  R.le (intValue E q) x ∧ R.lt x (intValue E (q + 1))

structure FloorModel (E : RatEmbedding R) where
  floor : A → Int
  interval : ∀ x, FloorInterval E x (floor x)

private theorem FloorInterval.cast_le {E : RatEmbedding R} {x : A} {q t : Int}
    (h : FloorInterval E x q) : R.le (intValue E t) x ↔ t ≤ q := by
  constructor
  · intro below
    apply Int.le_of_not_gt
    intro gap
    have next := (int_le E).mpr (Int.add_one_le_iff.mpr gap)
    exact h.2 (R.le_trans next below)
  · intro below
    exact R.le_trans ((int_le E).mpr below) h.1

theorem FloorInterval.unique {E : RatEmbedding R} {x : A} {q p : Int}
    (first : FloorInterval E x q) (second : FloorInterval E x p) : q = p :=
  Int.le_antisymm (second.cast_le.mp first.1) (first.cast_le.mp second.1)

namespace FloorModel

variable {E : RatEmbedding R} (M : FloorModel E)

theorem floor_eq_iff {x : A} {q : Int} : M.floor x = q ↔ FloorInterval E x q :=
  ⟨fun h => h ▸ M.interval x, (M.interval x).unique⟩

theorem floor_of_int (n : Int) : M.floor (intValue E n) = n := by
  apply M.floor_eq_iff.mpr
  exact ⟨R.le_refl _, (int_lt E).mpr (Int.lt_add_one_iff.mpr (Int.le_refl n))⟩

def ceil (x : A) : Int :=
  letI := R.decideEq x (intValue E (M.floor x))
  if x = intValue E (M.floor x) then M.floor x else M.floor x + 1

private theorem ceil_of_exact {x : A} (exactFloor : x = intValue E (M.floor x)) :
    M.ceil x = M.floor x := by
  unfold ceil
  exact ite_eq_left exactFloor

private theorem ceil_of_gap {x : A} (gap : x ≠ intValue E (M.floor x)) :
    M.ceil x = M.floor x + 1 := by
  unfold ceil
  exact ite_eq_right gap

-- MR-ROUND. The four comparisons transfer only when the displayed integer
-- operand is explicitly embedded. The threshold can be any valued carrier element.
theorem round_le (t : Int) (x : A) : R.le (intValue E t) x ↔ t ≤ M.floor x :=
  (M.interval x).cast_le

theorem round_gt (t : Int) (x : A) : R.lt x (intValue E t) ↔ M.floor x + 1 ≤ t := by
  rw [OrderedRing.lt, M.round_le, Int.not_le, Int.lt_iff_add_one_le]

theorem round_ge (t : Int) (x : A) : R.le x (intValue E t) ↔ M.ceil x ≤ t := by
  by_cases atFloor : x = intValue E (M.floor x)
  · rw [M.ceil_of_exact atFloor]
    have rewrite : R.le x (intValue E t) = R.le (intValue E (M.floor x)) (intValue E t) :=
      congrArg (fun r => R.le r (intValue E t)) atFloor
    rw [rewrite, int_le]
  · rw [M.ceil_of_gap atFloor, Int.add_one_le_iff]
    constructor
    · intro h
      have weak := (int_le E).mp (R.le_trans (M.interval x).1 h)
      refine (Int.le_iff_lt_or_eq.mp weak).resolve_right ?_
      intro same
      have opposite : R.le x (intValue E (M.floor x)) := by simpa only [same] using h
      exact atFloor (R.le_antisymm opposite (M.interval x).1)
    · intro h
      have step := (int_le E).mpr (Int.add_one_le_iff.mpr h)
      exact R.le_trans (R.le_of_lt (M.interval x).2) step

theorem round_lt (t : Int) (x : A) : R.lt (intValue E t) x ↔ t ≤ M.ceil x - 1 := by
  rw [OrderedRing.lt, M.round_ge, Int.not_le, Int.le_sub_one_iff]

end FloorModel

-- MR-FLOOR. Lean Rat [LeanRat436], Init.Data.Rat.Lemmas and floor_def.
-- Cross multiplication uses the checked Rat reference from RR-LITERAL.
-- The Euclidean residual has the same strict upper endpoint in every sign.
private theorem literal_bounds {p q s : Int} {d : Nat} (positive : 0 < d)
    (parts : p = q * (d : Int) + s) (lower : 0 ≤ s) (upper : s < (d : Int)) :
    (q : Rat) ≤ mkRat p d ∧ mkRat p d < ((q + 1 : Int) : Rat) := by
  constructor
  · rw [← Rat.mkRat_one q]
    apply (Rational.Fraction.le_correct ⟨q, 1, by decide⟩ ⟨p, d, positive⟩).mpr
    change q * (d : Int) ≤ p * 1
    rw [Int.mul_one, parts]
    exact Int.le_add_of_nonneg_right lower
  · rw [← Rat.mkRat_one (q + 1)]
    apply (Rational.Fraction.lt_correct ⟨p, d, positive⟩ ⟨q + 1, 1, by decide⟩).mpr
    change p * 1 < (q + 1) * (d : Int)
    rw [Int.mul_one, parts, Int.add_mul, Int.one_mul]
    exact Int.add_lt_add_left upper _

private theorem literal_at_lower {p q s : Int} {d : Nat} (positive : 0 < d)
    (parts : p = q * (d : Int) + s) : mkRat p d = (q : Rat) ↔ s = 0 := by
  rw [← Rat.mkRat_one q, Rat.mkRat_eq_iff (Nat.ne_of_gt positive) Nat.one_ne_zero]
  change p * 1 = q * (d : Int) ↔ s = 0
  rw [Int.mul_one, parts]
  exact ⟨fun h => Int.add_left_cancel (h.trans (Int.add_zero _).symm), fun h => by rw [h, Int.add_zero]⟩

namespace FloorModel

variable {E : RatEmbedding R} (M : FloorModel E)

theorem floor_pair {p q s : Int} {d : Nat} (positive : 0 < d)
    (parts : p = q * (d : Int) + s) (lower : 0 ≤ s) (upper : s < (d : Int)) :
    M.floor (E.value (mkRat p d)) = q := by
  obtain ⟨lo, hi⟩ := literal_bounds positive parts lower upper
  exact M.floor_eq_iff.mpr ⟨E.map_le.mpr lo, E.map_lt.mpr hi⟩

theorem ceil_pair {p q s : Int} {d : Nat} (positive : 0 < d)
    (parts : p = q * (d : Int) + s) (lower : 0 ≤ s) (upper : s < (d : Int)) :
    M.ceil (E.value (mkRat p d)) = q + (if s = 0 then 0 else 1) := by
  have floor := M.floor_pair positive parts lower upper
  have exactFloor : E.value (mkRat p d) = intValue E (M.floor (E.value (mkRat p d))) ↔ s = 0 := by
    rw [floor]
    exact (Iff.intro E.injective (congrArg E.value)).trans (literal_at_lower positive parts)
  by_cases zero : s = 0
  · rw [M.ceil_of_exact (exactFloor.mpr zero), floor, ite_eq_left zero, Int.add_zero]
  · rw [M.ceil_of_gap (fun equal => zero (exactFloor.mp equal)), floor, ite_eq_right zero]

private theorem euclidean_parts (p : Int) {d : Nat} (positive : 0 < d) :
    p = p / (d : Int) * (d : Int) + p % (d : Int) ∧
      0 ≤ p % (d : Int) ∧ p % (d : Int) < (d : Int) := by
  have pos : 0 < (d : Int) := Int.natCast_pos.mpr positive
  exact ⟨(Int.ediv_mul_add_emod p _).symm, Int.emod_nonneg p (Int.ne_of_gt pos),
    Int.emod_lt_of_pos p pos⟩

theorem floor_literal (p : Int) {d : Nat} (positive : 0 < d) :
    M.floor (E.value (mkRat p d)) = p / (d : Int) := by
  obtain ⟨parts, lo, hi⟩ := euclidean_parts p positive
  exact M.floor_pair positive parts lo hi

theorem ceil_literal (p : Int) {d : Nat} (positive : 0 < d) :
    M.ceil (E.value (mkRat p d)) = p / (d : Int) + (if p % (d : Int) = 0 then 0 else 1) := by
  obtain ⟨parts, lo, hi⟩ := euclidean_parts p positive
  exact M.ceil_pair positive parts lo hi

include M

theorem round_literal_le (t p : Int) {d : Nat} (positive : 0 < d) :
    R.le (intValue E t) (E.value (mkRat p d)) ↔ t ≤ p / (d : Int) := by
  rw [M.round_le, M.floor_literal p positive]

theorem round_literal_gt (t p : Int) {d : Nat} (positive : 0 < d) :
    R.lt (E.value (mkRat p d)) (intValue E t) ↔ p / (d : Int) + 1 ≤ t := by
  rw [M.round_gt, M.floor_literal p positive]

theorem round_literal_ge (t p : Int) {d : Nat} (positive : 0 < d) :
    R.le (E.value (mkRat p d)) (intValue E t) ↔
      p / (d : Int) + (if p % (d : Int) = 0 then 0 else 1) ≤ t := by
  rw [M.round_ge, M.ceil_literal p positive]

theorem round_literal_lt (t p : Int) {d : Nat} (positive : 0 < d) :
    R.lt (intValue E t) (E.value (mkRat p d)) ↔
      t ≤ p / (d : Int) + (if p % (d : Int) = 0 then 0 else 1) - 1 := by
  rw [M.round_lt, M.ceil_literal p positive]

end FloorModel

section
variable {E : RatEmbedding R} (M : FloorModel E)

-- Negative nonintegral input distinguishes floor from truncation.
example : M.floor (E.value (mkRat (-13) 10)) = -2 ∧ M.ceil (E.value (mkRat (-13) 10)) = -1 :=
  ⟨M.floor_literal (-13) (by decide), M.ceil_literal (-13) (by decide)⟩

example : M.floor (E.value (mkRat 13 10)) = 1 ∧ M.ceil (E.value (mkRat 13 10)) = 2 :=
  ⟨M.floor_literal 13 (by decide), M.ceil_literal 13 (by decide)⟩

example : M.floor (E.value (mkRat 0 5)) = 0 ∧ M.ceil (E.value (mkRat 0 5)) = 0 :=
  ⟨M.floor_literal 0 (by decide), M.ceil_literal 0 (by decide)⟩

-- At an exact threshold, strict and weak comparisons differ by one.
example (t : Int) :
    (R.le (E.value (mkRat (-20) 10)) (intValue E t) ↔ -2 ≤ t) ∧
    (R.lt (E.value (mkRat (-20) 10)) (intValue E t) ↔ -1 ≤ t) ∧
    (R.le (intValue E t) (E.value (mkRat (-20) 10)) ↔ t ≤ -2) ∧
    (R.lt (intValue E t) (E.value (mkRat (-20) 10)) ↔ t ≤ -3) :=
  ⟨M.round_literal_ge t (-20) (by decide), M.round_literal_gt t (-20) (by decide),
    M.round_literal_le t (-20) (by decide), M.round_literal_lt t (-20) (by decide)⟩

example (t : Int) :
    (R.lt (E.value (mkRat (-13) 10)) (intValue E t) ↔ -1 ≤ t) ∧
    (R.lt (intValue E t) (E.value (mkRat (-13) 10)) ↔ t ≤ -2) :=
  ⟨M.round_literal_gt t (-13) (by decide), M.round_literal_lt t (-13) (by decide)⟩

example (q : Int) : ¬ FloorInterval E (intValue E (q + 1)) q :=
  fun interval => interval.2 (R.le_refl _)

end

#print axioms int_eq
#print axioms int_le
#print axioms int_lt
#print axioms int_zero
#print axioms int_one
#print axioms int_add
#print axioms int_neg
#print axioms int_sub
#print axioms int_mul
#print axioms FloorInterval.unique
#print axioms FloorModel.floor_eq_iff
#print axioms FloorModel.floor_of_int
#print axioms FloorModel.round_le
#print axioms FloorModel.round_gt
#print axioms FloorModel.round_ge
#print axioms FloorModel.round_lt
#print axioms FloorModel.floor_pair
#print axioms FloorModel.ceil_pair
#print axioms FloorModel.floor_literal
#print axioms FloorModel.ceil_literal
#print axioms FloorModel.round_literal_le
#print axioms FloorModel.round_literal_gt
#print axioms FloorModel.round_literal_ge
#print axioms FloorModel.round_literal_lt

end Caffeine.Arithmetic.Mixed
