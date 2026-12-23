import Arithmetic.Euclidean

namespace Caffeine.Arithmetic.Division

abbrev Pair := Int × Int

inductive Convention where
  | euclid | trunc | floor

inductive Transform where
  | unchanged | negateDividend | negateBoth

-- [Boute1992], §§2.1, 2.3 and 2.4. A sign transform selects the inputs
-- to Euclidean division and transports its quotient and remainder together.
def Convention.transform (convention : Convention) (n d : Int) : Transform :=
  match convention with
  | .euclid => .unchanged
  | .trunc => if n < 0 then .negateDividend else .unchanged
  | .floor => if d < 0 then .negateBoth else .unchanged

def Transform.input : Transform → Int → Int → Pair
  | .unchanged, n, d => (n, d)
  | .negateDividend, n, d => (-n, d)
  | .negateBoth, n, d => (-n, -d)

def Transform.output : Transform → Pair → Pair
  | .unchanged, pair => pair
  | .negateDividend, (q, r) => (-q, -r)
  | .negateBoth, (q, r) => (q, -r)

def Transform.range (t : Transform) (d r : Int) : Prop :=
  match t with
  | .unchanged => 0 ≤ r ∧ r < (d.natAbs : Int)
  | .negateDividend | .negateBoth => -(d.natAbs : Int) < r ∧ r ≤ 0

def Convention.ExactPair (c : Convention) (n d : Int) (pair : Pair) : Prop :=
  n = pair.1 * d + pair.2 ∧ (c.transform n d).range d pair.2

-- Both completions are arbitrary and shared at zero. This branch is taken
-- before either input is transformed, including a negative dividend.
def Convention.pair (c : Convention) (model : Euclidean.Model) (n d : Int) : Pair :=
  if d = 0 then (model.divZero n, model.modZero n)
  else
    let t := c.transform n d
    let inputs := t.input n d
    t.output (model.quotient inputs.1 inputs.2, model.remainder inputs.1 inputs.2)

theorem Convention.zero_values (c : Convention) (model : Euclidean.Model) (n : Int) :
    c.pair model n 0 = (model.divZero n, model.modZero n) := rfl

theorem zero_shared (c c' : Convention) (model : Euclidean.Model) (n : Int) :
    c.pair model n 0 = c'.pair model n 0 := rfl

theorem arbitrary_zero_values (n q r : Int) :
    ∃ model : Euclidean.Model, ∀ c : Convention, c.pair model n 0 = (q, r) :=
  ⟨⟨fun _ => q, fun _ => r⟩, fun _ => rfl⟩

theorem zero_identity_can_fail (c : Convention) (n : Int) :
    ∃ model : Euclidean.Model, n ≠ (c.pair model n 0).1 * 0 + (c.pair model n 0).2 := by
  refine ⟨⟨fun _ => 1, fun x => x + 1⟩, ?_⟩
  rw [c.zero_values]
  simpa only [Int.mul_zero, Int.zero_add] using Int.ne_of_lt (Int.lt_add_of_pos_right n (by decide))

theorem zero_pair_is_not_a_certificate (c : Convention) (n : Int) (p : Pair) :
    ¬ c.ExactPair n 0 p := by
  intro certificate
  have bound := certificate.2
  cases branch : c.transform n 0 with
  | unchanged =>
    rw [branch] at bound
    exact Int.not_lt_of_ge bound.1 bound.2
  | negateDividend | negateBoth =>
    rw [branch] at bound
    exact Int.not_lt_of_ge bound.2 bound.1

theorem Transform.nonzero (t : Transform) (n : Int) {d : Int} (h : d ≠ 0) :
    (t.input n d).2 ≠ 0 := by
  cases t
  · exact h
  · exact h
  · exact Int.neg_ne_zero.mpr h

theorem Transform.output_twice (t : Transform) (p : Pair) : t.output (t.output p) = p := by
  cases p
  cases t <;> simp only [Transform.output, Int.neg_neg]

private theorem negate_identity {n p r : Int} : -n = p + r ↔ n = -p + -r := by
  constructor <;> intro h
  · simpa only [Int.neg_neg, Int.neg_add] using congrArg (fun x : Int => -x) h
  · simpa only [Int.neg_neg, Int.neg_add] using congrArg (fun x : Int => -x) h

private theorem negate_range {a r : Int} : (0 ≤ r ∧ r < a) ↔ (-a < -r ∧ -r ≤ 0) := by
  constructor
  · rintro ⟨lower, upper⟩
    exact ⟨Int.neg_lt_neg upper, by simpa only [Int.neg_zero] using Int.neg_le_neg lower⟩
  · rintro ⟨lower, upper⟩
    exact ⟨by simpa only [Int.neg_neg, Int.neg_zero] using Int.neg_le_neg upper,
      by simpa only [Int.neg_neg] using Int.neg_lt_neg lower⟩

theorem Transform.convert_exact (t : Transform) (n d : Int) (p : Pair) :
    Euclidean.ExactPair (t.input n d).1 (t.input n d).2 p.1 p.2 ↔
      n = (t.output p).1 * d + (t.output p).2 ∧ t.range d (t.output p).2 := by
  obtain ⟨q, r⟩ := p
  cases t with
  | unchanged => rfl
  | negateDividend =>
    simpa only [Euclidean.ExactPair, input, output, range, Int.neg_mul] using
      and_congr (negate_identity (n := n) (p := q * d) (r := r)) (negate_range (a := d.natAbs) (r := r))
  | negateBoth =>
    simpa only [Euclidean.ExactPair, input, output, range, Int.natAbs_neg, Int.mul_neg, Int.neg_neg] using
      and_congr (negate_identity (n := n) (p := q * -d) (r := r)) (negate_range (a := d.natAbs) (r := r))

theorem Convention.pair_nonzero (c : Convention) (model : Euclidean.Model) (n : Int) {d : Int}
    (nonzero : d ≠ 0) :
    c.pair model n d =
      let t := c.transform n d
      let inputs := t.input n d
      t.output (model.quotient inputs.1 inputs.2, model.remainder inputs.1 inputs.2) := by
  rw [pair, ite_eq_right nonzero]

theorem euclid_agrees (model : Euclidean.Model) (n d : Int) :
    Convention.euclid.pair model n d = (model.quotient n d, model.remainder n d) := by
  by_cases zero : d = 0
  · subst d
    rfl
  · exact Convention.euclid.pair_nonzero model n zero

theorem Convention.pair_exact (c : Convention) (model : Euclidean.Model) (n : Int) {d : Int}
    (nonzero : d ≠ 0) : c.ExactPair n d (c.pair model n d) := by
  let t := c.transform n d
  rw [c.pair_nonzero model n nonzero]
  exact (t.convert_exact n d _).mp (model.exact_pair (t.input n d).1 (t.nonzero n nonzero))

theorem Convention.recompose (c : Convention) (model : Euclidean.Model) (n : Int) {d : Int}
    (nonzero : d ≠ 0) : n = (c.pair model n d).1 * d + (c.pair model n d).2 :=
  (c.pair_exact model n nonzero).1

theorem Convention.pair_unique (c : Convention) {n d : Int} {p q : Pair}
    (nonzero : d ≠ 0) (first : c.ExactPair n d p) (second : c.ExactPair n d q) : p = q := by
  let t := c.transform n d
  change n = p.1 * d + p.2 ∧ t.range d p.2 at first
  change n = q.1 * d + q.2 ∧ t.range d q.2 at second
  have left := (t.convert_exact n d (t.output p)).mpr (by
    simpa only [t.output_twice] using first)
  have right := (t.convert_exact n d (t.output q)).mpr (by
    simpa only [t.output_twice] using second)
  obtain ⟨sameQ, sameR⟩ := Euclidean.ExactPair.unique (t.nonzero n nonzero) left right
  simpa only [t.output_twice] using congrArg t.output (Prod.ext sameQ sameR)

theorem Convention.exact_values (c : Convention) (model : Euclidean.Model) {n d : Int} {p : Pair}
    (nonzero : d ≠ 0) (certificate : c.ExactPair n d p) : c.pair model n d = p :=
  c.pair_unique nonzero (c.pair_exact model n nonzero) certificate

-- E-06 `Trial.div_rem_spec` identifies the decoded signed quotient and
-- unsigned remainder with ediv and emod of the actual evaluator inputs.
-- This theorem applies that postcondition after selecting the signed inputs.
theorem Convention.evaluator_pair (c : Convention) (model : Euclidean.Model) {n d : Int} {raw : Pair}
    (nonzero : d ≠ 0)
    (quotient : raw.1 = ((c.transform n d).input n d).1 / ((c.transform n d).input n d).2)
    (remainder : raw.2 = ((c.transform n d).input n d).1 % ((c.transform n d).input n d).2) :
    (c.transform n d).output raw = c.pair model n d := by
  have divisor := (c.transform n d).nonzero n nonzero
  rw [c.pair_nonzero model n nonzero]
  apply congrArg (c.transform n d).output
  apply Prod.ext
  · simpa only [Euclidean.Model.quotient, ite_eq_right divisor] using quotient
  · simpa only [Euclidean.Model.remainder, ite_eq_right divisor] using remainder

-- [LeanIntDivision], Int.tdiv/tmod and Int.fdiv/fmod. Compare quotients
-- by sign, then recover the remainder from both division identities.
private theorem trunc_quotient_agrees (model : Euclidean.Model) (n : Int) {d : Int}
    (nonzero : d ≠ 0) : (Convention.trunc.pair model n d).1 = n.tdiv d := by
  rw [Convention.pair_nonzero _ model n nonzero]
  by_cases negative : n < 0
  · have nonneg : 0 ≤ -n := by simpa only [Int.neg_zero] using Int.neg_le_neg (Int.le_of_lt negative)
    have same : (-n).tdiv d = (-n) / d := Int.tdiv_eq_ediv_of_nonneg nonneg
    simp only [Convention.transform, ite_eq_left negative, Transform.input, Transform.output,
      Euclidean.Model.quotient, ite_eq_right nonzero]
    rw [← same, Int.neg_tdiv, Int.neg_neg]
  · simpa only [Convention.transform, ite_eq_right negative, Transform.input, Transform.output,
      Euclidean.Model.quotient, ite_eq_right nonzero] using
      (Int.tdiv_eq_ediv_of_nonneg (a := n) (b := d) (Int.le_of_not_gt negative)).symm

private theorem floor_quotient_agrees (model : Euclidean.Model) (n : Int) {d : Int}
    (nonzero : d ≠ 0) : (Convention.floor.pair model n d).1 = n.fdiv d := by
  rw [Convention.pair_nonzero _ model n nonzero]
  by_cases negative : d < 0
  · have nonneg : 0 ≤ -d := by simpa only [Int.neg_zero] using Int.neg_le_neg (Int.le_of_lt negative)
    have same : (-n).fdiv (-d) = (-n) / (-d) := Int.fdiv_eq_ediv_of_nonneg _ nonneg
    simp only [Convention.transform, ite_eq_left negative, Transform.input, Transform.output,
      Euclidean.Model.quotient, ite_eq_right (Int.neg_ne_zero.mpr nonzero)]
    rw [← same, Int.neg_fdiv_neg]
  · simpa only [Convention.transform, ite_eq_right negative, Transform.input, Transform.output,
      Euclidean.Model.quotient, ite_eq_right nonzero] using
      (Int.fdiv_eq_ediv_of_nonneg n (Int.le_of_not_gt negative)).symm

theorem trunc_agrees (model : Euclidean.Model) (n : Int) {d : Int} (nonzero : d ≠ 0) :
    Convention.trunc.pair model n d = (n.tdiv d, n.tmod d) := by
  have quotient := trunc_quotient_agrees model n nonzero
  have parts := Convention.trunc.recompose model n nonzero
  rw [quotient] at parts
  exact Prod.ext quotient (Int.add_left_cancel (parts.symm.trans (Int.tdiv_mul_add_tmod n d).symm))

theorem floor_agrees (model : Euclidean.Model) (n : Int) {d : Int} (nonzero : d ≠ 0) :
    Convention.floor.pair model n d = (n.fdiv d, n.fmod d) := by
  have quotient := floor_quotient_agrees model n nonzero
  have parts := Convention.floor.recompose model n nonzero
  rw [quotient] at parts
  exact Prod.ext quotient (Int.add_left_cancel (parts.symm.trans (Int.fdiv_mul_add_fmod n d).symm))

theorem trunc_range_of_nonneg (model : Euclidean.Model) {n d : Int} (nonzero : d ≠ 0) (sign : 0 ≤ n) :
    0 ≤ (Convention.trunc.pair model n d).2 ∧ (Convention.trunc.pair model n d).2 < (d.natAbs : Int) := by
  simpa only [Convention.transform, ite_eq_right (Int.not_lt.mpr sign), Transform.range] using
    (Convention.trunc.pair_exact model n nonzero).2

theorem trunc_range_of_neg (model : Euclidean.Model) {n d : Int} (nonzero : d ≠ 0) (sign : n < 0) :
    -(d.natAbs : Int) < (Convention.trunc.pair model n d).2 ∧ (Convention.trunc.pair model n d).2 ≤ 0 := by
  simpa only [Convention.transform, ite_eq_left sign, Transform.range] using
    (Convention.trunc.pair_exact model n nonzero).2

theorem floor_range_of_pos (model : Euclidean.Model) (n : Int) {d : Int} (sign : 0 < d) :
    0 ≤ (Convention.floor.pair model n d).2 ∧ (Convention.floor.pair model n d).2 < d := by
  simpa only [Convention.transform, ite_eq_right (Int.not_lt.mpr (Int.le_of_lt sign)), Transform.range,
    Int.natAbs_of_nonneg (Int.le_of_lt sign)] using
    (Convention.floor.pair_exact model n (Int.ne_of_gt sign)).2

theorem floor_range_of_neg (model : Euclidean.Model) (n : Int) {d : Int} (sign : d < 0) :
    d < (Convention.floor.pair model n d).2 ∧ (Convention.floor.pair model n d).2 ≤ 0 := by
  simpa only [Convention.transform, ite_eq_left sign, Transform.range,
    Int.ofNat_natAbs_of_nonpos (Int.le_of_lt sign), Int.neg_neg] using
    (Convention.floor.pair_exact model n (Int.ne_of_lt sign)).2

theorem sign_quadrants (model : Euclidean.Model) :
    Convention.trunc.pair model 17 5 = (3, 2) ∧ Convention.floor.pair model 17 5 = (3, 2) ∧
    Convention.trunc.pair model (-17) 5 = (-3, -2) ∧ Convention.floor.pair model (-17) 5 = (-4, 3) ∧
    Convention.trunc.pair model 17 (-5) = (-3, 2) ∧ Convention.floor.pair model 17 (-5) = (-4, -3) ∧
    Convention.trunc.pair model (-17) (-5) = (3, -2) ∧ Convention.floor.pair model (-17) (-5) = (3, -2) := by
  have tp (n : Int) := trunc_agrees model n (d := 5) (by decide)
  have tn (n : Int) := trunc_agrees model n (d := -5) (by decide)
  have fp (n : Int) := floor_agrees model n (d := 5) (by decide)
  have fn (n : Int) := floor_agrees model n (d := -5) (by decide)
  simp only [tp, tn, fp, fn] <;> decide +kernel

theorem exact_multiples (model : Euclidean.Model) :
    Convention.trunc.pair model 0 (-5) = (0, 0) ∧ Convention.floor.pair model 0 (-5) = (0, 0) ∧
    Convention.trunc.pair model (-15) (-5) = (3, 0) ∧ Convention.floor.pair model (-15) (-5) = (3, 0) ∧
    Convention.trunc.pair model (-17) 1 = (-17, 0) ∧ Convention.floor.pair model (-17) (-1) = (17, 0) := by
  have tn (n : Int) := trunc_agrees model n (d := -5) (by decide)
  have fn (n : Int) := floor_agrees model n (d := -5) (by decide)
  simp only [tn, fn, trunc_agrees model (-17) (d := 1) (by decide),
    floor_agrees model (-17) (d := -1) (by decide)] <;> decide +kernel

private def widest : Int := 2 ^ (4096 : Nat) - 1

theorem wide_values (model : Euclidean.Model) :
    Convention.trunc.pair model (-widest) (widest - 1) = (-1, -1) ∧
    Convention.floor.pair model widest (-(widest - 1)) = (-2, -(widest - 2)) := by
  constructor
  · apply Convention.trunc.exact_values model (by decide +kernel)
    simp only [Convention.ExactPair, Convention.transform, ite_eq_left (by decide +kernel : -widest < 0),
      Transform.range] <;> decide +kernel
  · apply Convention.floor.exact_values model (by decide +kernel)
    simp only [Convention.ExactPair, Convention.transform,
      ite_eq_left (by decide +kernel : -(widest - 1) < 0), Transform.range] <;> decide +kernel

theorem tampered_remainder_rejected : ¬ Convention.trunc.ExactPair (-17) 5 (-3, -1) := by
  have mismatch : (-17 : Int) ≠ -3 * 5 + -1 := by decide
  exact fun certificate => mismatch certificate.1

theorem tampered_quotient_rejected : ¬ Convention.floor.ExactPair 17 (-5) (-3, -3) := by
  have mismatch : (17 : Int) ≠ -3 * -5 + -3 := by decide
  exact fun certificate => mismatch certificate.1

theorem negative_dividend_zero_branch :
    Convention.trunc.pair ⟨fun n => n, fun n => n + 1⟩ (-17) 0 = (-17, -16) := rfl

#print axioms Convention.zero_values
#print axioms zero_shared
#print axioms arbitrary_zero_values
#print axioms zero_identity_can_fail
#print axioms zero_pair_is_not_a_certificate
#print axioms Transform.nonzero
#print axioms Transform.output_twice
#print axioms Transform.convert_exact
#print axioms Convention.pair_nonzero
#print axioms euclid_agrees
#print axioms Convention.pair_exact
#print axioms Convention.recompose
#print axioms Convention.pair_unique
#print axioms Convention.exact_values
#print axioms Convention.evaluator_pair
#print axioms trunc_agrees
#print axioms floor_agrees
#print axioms trunc_range_of_nonneg
#print axioms trunc_range_of_neg
#print axioms floor_range_of_pos
#print axioms floor_range_of_neg
#print axioms sign_quadrants
#print axioms exact_multiples
#print axioms wide_values
#print axioms tampered_remainder_rejected
#print axioms tampered_quotient_rejected
#print axioms negative_dividend_zero_branch

end Caffeine.Arithmetic.Division
