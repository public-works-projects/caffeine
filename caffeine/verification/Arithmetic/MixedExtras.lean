import Arithmetic.Mixed
import Arithmetic.RealRules

namespace Caffeine.Arithmetic.Mixed

open RealRules

variable {A : Type u} {R : OrderedRing A}

-- MR-ISINT. SMT-LIB Reals_Ints 2.7 [SMTLIBRealsInts27], :definition
-- and :notes. An element is integral exactly when it is in the image of Int.
def isInteger (E : RatEmbedding R) (x : A) : Prop := ∃ n : Int, x = intValue E n

theorem isInteger_int (E : RatEmbedding R) (n : Int) : isInteger E (intValue E n) :=
  ⟨n, rfl⟩

theorem isInteger_iff_floor_eq {E : RatEmbedding R} (M : FloorModel E) (x : A) :
    isInteger E x ↔ x = intValue E (M.floor x) := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [M.floor_of_int]
  · intro exactFloor
    exact ⟨M.floor x, exactFloor⟩

theorem not_isInteger_iff_floor_ne {E : RatEmbedding R} (M : FloorModel E) (x : A) :
    ¬isInteger E x ↔ x ≠ intValue E (M.floor x) :=
  not_congr (isInteger_iff_floor_eq M x)

theorem isInteger_pair {E : RatEmbedding R} (M : FloorModel E) {p q s : Int} {d : Nat}
    (positive : 0 < d) (parts : p = q * (d : Int) + s)
    (lower : 0 ≤ s) (upper : s < (d : Int)) : isInteger E (E.value (mkRat p d)) ↔ s = 0 := by
  rw [isInteger_iff_floor_eq M, M.floor_pair positive parts lower upper, intValue]
  have faithful : E.value (mkRat p d) = E.value (q : Rat) ↔ mkRat p d = (q : Rat) :=
    ⟨E.injective, congrArg E.value⟩
  rw [faithful, ← Rat.mkRat_one q, Rat.mkRat_eq_iff (Nat.ne_of_gt positive) Nat.one_ne_zero]
  change p * 1 = q * (d : Int) ↔ s = 0
  rw [Int.mul_one, parts]
  exact ⟨fun h => Int.add_left_cancel (h.trans (Int.add_zero _).symm), fun h => by rw [h, Int.add_zero]⟩

theorem isInteger_literal {E : RatEmbedding R} (M : FloorModel E) (p : Int) {d : Nat}
    (positive : 0 < d) : isInteger E (E.value (mkRat p d)) ↔ p % (d : Int) = 0 := by
  have denPositive : 0 < (d : Int) := Int.natCast_pos.mpr positive
  exact isInteger_pair M positive (Int.ediv_mul_add_emod p _).symm
    (Int.emod_nonneg p (Int.ne_of_gt denPositive)) (Int.emod_lt_of_pos p denPositive)

-- MR-SPLIT. VIPR [CheungGleixnerSteffy2017], manuscript §4,
-- Example 5 and Remark 6. Generate adjacent Int halfspaces, transport
-- their guards to Real rows, and discharge each guard at the join.
theorem integer_split (t k : Int) : t ≤ k ∨ k + 1 ≤ t := by
  by_cases left : t ≤ k
  · exact .inl left
  · exact .inr (Int.add_one_le_iff.mpr (Int.not_le.mp left))

def leftGuard (E : RatEmbedding R) (t k : Int) : Row A :=
  ⟨.ge, R.sub (intValue E k) (intValue E t)⟩

def rightGuard (E : RatEmbedding R) (t k : Int) : Row A :=
  ⟨.ge, R.sub (intValue E t) (intValue E (k + 1))⟩

theorem split_guards (E : RatEmbedding R) (t k : Int) :
    (leftGuard E t k).holds R ∨ (rightGuard E t k).holds R :=
  (integer_split t k).imp
    (fun lo => R.sub_nonneg.mpr ((int_le E).mpr lo))
    (fun hi => R.sub_nonneg.mpr ((int_le E).mpr hi))

inductive ArmReference (Fact : Type v) where
  | outer (fact : Fact)
  | guard

def armContext (outer : Context Fact) : Context (ArmReference Fact) :=
  .guard :: outer.map .outer

theorem outer_mem_arm_iff {outer : Context Fact} {key : Fact} :
    ArmReference.outer key ∈ armContext outer ↔ key ∈ outer := by
  simp [armContext, List.mem_map]

def armLiteral (interpret : Fact → V → Literal A) (guard : Row A) : ArmReference Fact → V → Literal A
  | .outer fact, value => interpret fact value
  | .guard, _ => .row guard

structure SplitArm (interpret : Fact → V → Literal A) (outer : Context Fact) (v : V) (guard : Row A) where
  entries : List (ArmReference Fact × WeightedRow A)
  admitted : ∀ entry ∈ entries, entry.1 ∈ armContext outer ∧
    armLiteral interpret guard entry.1 v = .row entry.2.row ∧ entry.2.validSign

def SplitArm.sum (E : RatEmbedding R) {interpret : Fact → V → Literal A}
    {outer : Context Fact} {v : V} {guard : Row A} (arm : SplitArm interpret outer v guard) : Row A :=
  weightedSum E (arm.entries.map Prod.snd)

theorem SplitArm.sound (E : RatEmbedding R) {interpret : Fact → V → Literal A}
    {outer : Context Fact} {v : V} {guard : Row A} (arm : SplitArm interpret outer v guard)
    (earlier : outer.holds (fun fact value => (interpret fact value).holds R) v)
    (localGuard : guard.holds R) : (arm.sum E).holds R := by
  apply scoped_weighted_sum E (armLiteral interpret guard) (armContext outer) v _ arm.entries arm.admitted
  intro reference member
  cases reference with
  | guard => exact localGuard
  | outer nominated => exact earlier nominated (outer_mem_arm_iff.mp member)

-- Both guards evaluate the same Int term in the outer valuation. Both result
-- obligations mention one conclusion. The returned proof includes neither
-- arm's context, so a local guard cannot become an outer row.
theorem split_working_sound (E : RatEmbedding R) {interpret : Fact → V → Literal A}
    {outer : Context Fact} {v : V} (term : V → Int) (k : Int) {conclusion : Prop}
    (earlier : outer.holds (fun fact value => (interpret fact value).holds R) v)
    (left : SplitArm interpret outer v (leftGuard E (term v) k))
    (right : SplitArm interpret outer v (rightGuard E (term v) k))
    (leftResult : (left.sum E).holds R → conclusion)
    (rightResult : (right.sum E).holds R → conclusion) : conclusion :=
  (split_guards E (term v) k).elim
    (fun guard => leftResult (left.sound E earlier guard))
    (fun guard => rightResult (right.sound E earlier guard))

private inductive UnitsFact where
  | needed | adjust

private def unitsRow (E : RatEmbedding R) (n : Int) (x : A) : UnitsFact → Row A
  | .needed => ⟨.ge, R.sub (R.add (intValue E n) x) (E.value (mkRat 1 2))⟩
  | .adjust => ⟨.ge, x⟩

private def unitsLiteral (E : RatEmbedding R) (n : Int) (x : A) (fact : UnitsFact) (_ : Unit) :
    Literal A := .row (unitsRow E n x fact)

private def unitsContext : Context UnitsFact := [.needed, .adjust]

private def unitsLeft (E : RatEmbedding R) (n : Int) (x : A) :
    SplitArm (unitsLiteral E n x) unitsContext () (leftGuard E n 0) where
  entries := [(.outer .needed, ⟨2, unitsRow E n x .needed⟩), (.guard, ⟨1, leftGuard E n 0⟩)]
  admitted := by
    intro entry present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact ⟨by simp [armContext, unitsContext], rfl, Or.inr (show 0 ≤ (2 : Rat) by decide +kernel)⟩
    · exact ⟨List.mem_cons_self, rfl, Or.inr (show 0 ≤ (1 : Rat) by decide +kernel)⟩

private def unitsRight (E : RatEmbedding R) (n : Int) (x : A) :
    SplitArm (unitsLiteral E n x) unitsContext () (rightGuard E n 0) where
  entries := [(.guard, ⟨1, rightGuard E n 0⟩), (.outer .adjust, ⟨2, unitsRow E n x .adjust⟩)]
  admitted := by
    intro entry present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact ⟨List.mem_cons_self, rfl, Or.inr (show 0 ≤ (1 : Rat) by decide +kernel)⟩
    · exact ⟨by simp [armContext, unitsContext], rfl, Or.inr (show 0 ≤ (2 : Rat) by decide +kernel)⟩

theorem whole_units_left_value (E : RatEmbedding R) (a x : A) :
    R.add (R.mul (E.value 2) (R.sub (R.add a x) (E.value (mkRat 1 2)))) (R.sub R.zero a) =
      R.sub (R.add a (R.mul (E.value 2) x)) R.one := by
  have half : R.mul (E.value 2) (E.value (mkRat 1 2)) = R.one := by
    rw [← E.map_mul, show (2 : Rat) * mkRat 1 2 = 1 from by decide +kernel, E.map_one]
  have twice : R.mul (E.value 2) a = R.add a a := by
    rw [show E.value (2 : Rat) = R.add R.one R.one by
      rw [← E.map_one, ← E.map_add, show (1 : Rat) + 1 = 2 from by decide +kernel],
      R.add_mul, R.mul_comm R.one a, R.mul_one]
  simp only [OrderedRing.sub, R.zero_add, R.mul_add, R.mul_neg, half, twice]
  letI : Std.Associative R.add := ⟨R.add_assoc⟩
  letI : Std.Commutative R.add := ⟨R.add_comm⟩
  calc
    _ = R.add (R.add a (R.neg a)) (R.add (R.add a (R.mul (E.value 2) x)) (R.neg R.one)) := by ac_rfl
    _ = _ := by rw [R.add_neg, R.zero_add]

-- The left fold is twice the needed row plus its guard. The right fold
-- is its guard plus twice the adjustment. Both yield the exact same row.
theorem whole_units (E : RatEmbedding R) (n : Int) (x : A)
    (needed : R.le (E.value (mkRat 1 2)) (R.add (intValue E n) x))
    (adjust : R.le R.zero x) : R.le R.one (R.add (intValue E n) (R.mul (E.value 2) x)) := by
  have earlier : unitsContext.holds (fun fact value => (unitsLiteral E n x fact value).holds R) () := by
    intro fact _
    cases fact
    · exact R.sub_nonneg.mpr needed
    · exact adjust
  refine split_working_sound E (fun _ => n) 0 earlier (unitsLeft E n x) (unitsRight E n x) ?_ ?_
  · intro h
    change R.le R.zero
      (R.add (R.mul (E.value 2) (R.sub (R.add (intValue E n) x) (E.value (mkRat 1 2))))
        (R.add (R.mul (E.value 1) (R.sub (intValue E 0) (intValue E n))) R.zero)) at h
    rw [R.add_zero, E.map_one, R.mul_comm R.one, R.mul_one, int_zero, whole_units_left_value E] at h
    exact R.sub_nonneg.mp h
  · intro h
    change R.le R.zero
      (R.add (R.mul (E.value 1) (R.sub (intValue E n) (intValue E 1)))
        (R.add (R.mul (E.value 2) x) R.zero)) at h
    rw [R.add_zero, E.map_one, R.mul_comm R.one, R.mul_one, int_one, OrderedRing.sub,
      R.add_assoc, R.add_comm (R.neg R.one), ← R.add_assoc] at h
    exact R.sub_nonneg.mp h

section
variable {E : RatEmbedding R} (M : FloorModel E)

example : isInteger E (E.value (mkRat (-20) 10)) :=
  (isInteger_literal M (-20) (by decide)).mpr (by decide)

example : ¬isInteger E (E.value (mkRat (-13) 10)) :=
  fun h => (by decide : (-13 : Int) % 10 ≠ 0) ((isInteger_literal M (-13) (by decide)).mp h)

example : isInteger E (E.value (mkRat 0 3)) :=
  (isInteger_literal M 0 (by decide)).mpr (by decide)

example : intValue E 2 ≠ intValue E 1 ∧ isInteger E (intValue E 2) :=
  ⟨fun h => (by decide : (2 : Int) ≠ 1) ((int_eq E).mp h), isInteger_int E 2⟩

end

#print axioms isInteger_int
#print axioms isInteger_iff_floor_eq
#print axioms not_isInteger_iff_floor_ne
#print axioms isInteger_pair
#print axioms isInteger_literal
#print axioms integer_split
#print axioms split_guards
#print axioms outer_mem_arm_iff
#print axioms SplitArm.sound
#print axioms split_working_sound
#print axioms whole_units_left_value
#print axioms whole_units

end Caffeine.Arithmetic.Mixed
