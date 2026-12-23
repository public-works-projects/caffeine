import Init.Data.BitVec.Bitblast

namespace Caffeine.Arithmetic.Word

-- FW-RANK / FW-EVAL. FixedSizeBitVectors 2.7 [SMTLIBBitVectors27],
-- :sorts-description and :definition. Use the pinned Fin-backed BitVec
-- reference [LeanBitVec435], Basic and Lemmas, at supported widths only.
structure Width where
  bits : Nat
  positive : 0 < bits
  bounded : bits ≤ 64

abbrev Value (w : Width) := BitVec w.bits

def Width.modulus (w : Width) : Nat := 2 ^ w.bits
def Width.half (w : Width) : Int := 2 ^ (w.bits - 1)

def UnsignedFits (w : Width) (z : Int) : Prop := 0 ≤ z ∧ z < (w.modulus : Int)
def SignedFits (w : Width) (z : Int) : Prop := -w.half ≤ z ∧ z < w.half

def wrap (w : Width) (z : Int) : Value w := BitVec.ofInt w.bits z

variable {w : Width}

theorem unsigned_range (x : Value w) : UnsignedFits w (x.toNat : Int) :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.isLt⟩

theorem signed_range (x : Value w) : SignedFits w x.toInt :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem signed_view (x : Value w) :
    x.toInt = if x.toNat < 2 ^ (w.bits - 1) then (x.toNat : Int)
      else (x.toNat : Int) - (w.modulus : Int) := by
  have modulus := Nat.two_pow_pred_add_two_pow_pred w.positive
  have threshold : (2 * x.toNat < 2 ^ w.bits) ↔ x.toNat < 2 ^ (w.bits - 1) := by omega
  simp only [BitVec.toInt_eq_toNat_cond, Width.modulus, threshold]

theorem wrap_residue (z : Int) : ((wrap w z).toNat : Int) = z % (w.modulus : Int) := by
  rw [wrap, BitVec.toNat_ofInt]
  exact Int.natCast_toNat_eq_self.mpr
    (Int.emod_nonneg z (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos w.bits))))

theorem wrap_unique (x : Value w) (z : Int) :
    x = wrap w z ↔ (x.toNat : Int) = z % (w.modulus : Int) := by
  rw [← wrap_residue (w := w) z, Int.ofNat_inj, BitVec.toNat_inj]

theorem wrap_unsigned_exact {z : Int} (fit : UnsignedFits w z) :
    ((wrap w z).toNat : Int) = z :=
  (wrap_residue z).trans (Int.emod_eq_of_lt fit.1 fit.2)

theorem wrap_signed_exact {z : Int} (fit : SignedFits w z) : (wrap w z).toInt = z :=
  BitVec.toInt_ofInt_eq_self w.positive fit.1 fit.2

theorem signed_representative_unique (x : Value w) {z : Int} (fit : SignedFits w z) :
    x = wrap w z ↔ x.toInt = z :=
  ⟨fun eq => (congrArg BitVec.toInt eq).trans (wrap_signed_exact fit),
    fun eq => BitVec.eq_of_toInt_eq (eq.trans (wrap_signed_exact fit).symm)⟩

theorem signed_residue (x : Value w) : x.toInt % (w.modulus : Int) = (x.toNat : Int) := by
  have decoded : wrap w x.toInt = x := BitVec.ofInt_toInt
  rw [← wrap_residue (w := w), decoded]

-- The unsigned evaluator can use a nonnegative subtraction intermediate.
-- Adding the modulus before subtracting preserves the Euclidean residue.
theorem unsigned_add_residue (x y : Value w) :
    (x + y).toNat = (x.toNat + y.toNat) % w.modulus :=
  BitVec.toNat_add x y

theorem unsigned_sub_residue (x y : Value w) :
    (x - y).toNat = (x.toNat + w.modulus - y.toNat) % w.modulus := by
  unfold Width.modulus
  rw [Nat.add_sub_assoc (Nat.le_of_lt y.isLt), Nat.add_comm x.toNat]
  exact BitVec.toNat_sub x y

theorem unsigned_add_euclid (x y : Value w) :
    ((x + y).toNat : Int) = ((x.toNat : Int) + y.toNat) % (w.modulus : Int) := by
  rw [unsigned_add_residue, Int.natCast_emod, Int.natCast_add]

theorem unsigned_sub_euclid (x y : Value w) :
    ((x - y).toNat : Int) = ((x.toNat : Int) - y.toNat) % (w.modulus : Int) := by
  have yBound : y.toNat < w.modulus := y.isLt
  have biased : y.toNat ≤ x.toNat + w.modulus := by omega
  rw [unsigned_sub_residue, Int.natCast_emod, Int.ofNat_sub biased, Int.natCast_add]
  have shift : (x.toNat : Int) + w.modulus - y.toNat =
      ((x.toNat : Int) - y.toNat) + w.modulus := by omega
  rw [shift, Int.add_emod_right]

theorem signed_add_wrap (x y : Value w) : x + y = wrap w (x.toInt + y.toInt) := by
  simp only [wrap, BitVec.ofInt_add, BitVec.ofInt_toInt]

theorem signed_sub_wrap (x y : Value w) : x - y = wrap w (x.toInt - y.toInt) := by
  simp only [wrap, BitVec.sub_eq_add_neg, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.ofInt_toInt]

theorem signed_neg_wrap (x : Value w) : -x = wrap w (-x.toInt) := by
  simp only [wrap, BitVec.ofInt_neg, BitVec.ofInt_toInt]

-- FW-OV. [SMTLIBBitVectors27], :definition, and [SMTLIBQFBV27], :extensions.
-- Overflow complements range membership for the exact mathematical expression
-- on the original typed operands.
theorem unsigned_add_fits (x y : Value w) :
    (¬ x.uaddOverflow y) ↔ UnsignedFits w ((x.toNat : Int) + y.toNat) := by
  simp only [BitVec.uaddOverflow, decide_eq_true_eq, Nat.not_le, ge_iff_le, UnsignedFits,
    Width.modulus, ← Int.natCast_add, Int.natCast_nonneg, true_and, Int.ofNat_lt]

theorem unsigned_sub_fits (x y : Value w) :
    (¬ x.usubOverflow y) ↔ UnsignedFits w ((x.toNat : Int) - y.toNat) := by
  simp only [BitVec.usubOverflow, decide_eq_true_eq, Nat.not_lt, UnsignedFits, Int.sub_nonneg, Int.ofNat_le]
  exact ⟨fun le => ⟨le, by have := (unsigned_range x).2; omega⟩, And.left⟩

theorem signed_add_fits (x y : Value w) :
    (¬ x.saddOverflow y) ↔ SignedFits w (x.toInt + y.toInt) := by
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_le,
    Int.not_lt, ge_iff_le, SignedFits, Width.half, and_comm]

theorem signed_sub_fits (x y : Value w) :
    (¬ x.ssubOverflow y) ↔ SignedFits w (x.toInt - y.toInt) := by
  simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_le,
    Int.not_lt, ge_iff_le, SignedFits, Width.half, and_comm]

theorem unsigned_add_exact (x y : Value w) :
    ((x + y).toNat : Int) = (x.toNat : Int) + y.toNat ↔ ¬ x.uaddOverflow y := by
  refine ⟨fun eq => (unsigned_add_fits x y).mpr (eq ▸ unsigned_range (x + y)), ?_⟩
  intro fit
  rw [BitVec.toNat_add_of_not_uaddOverflow fit, Int.natCast_add]

theorem unsigned_sub_exact (x y : Value w) :
    ((x - y).toNat : Int) = (x.toNat : Int) - y.toNat ↔ ¬ x.usubOverflow y := by
  refine ⟨fun eq => (unsigned_sub_fits x y).mpr (eq ▸ unsigned_range (x - y)), ?_⟩
  intro fit
  have noBorrow : y.toNat ≤ x.toNat := by
    simpa only [BitVec.usubOverflow, decide_eq_true_eq, Nat.not_lt] using fit
  rw [BitVec.toNat_sub_of_not_usubOverflow fit, Int.ofNat_sub noBorrow]

theorem signed_add_exact (x y : Value w) :
    (x + y).toInt = x.toInt + y.toInt ↔ ¬ x.saddOverflow y :=
  ⟨fun eq => (signed_add_fits x y).mpr (eq ▸ signed_range (x + y)), BitVec.toInt_add_of_not_saddOverflow⟩

theorem signed_sub_exact (x y : Value w) :
    (x - y).toInt = x.toInt - y.toInt ↔ ¬ x.ssubOverflow y :=
  ⟨fun eq => (signed_sub_fits x y).mpr (eq ▸ signed_range (x - y)), BitVec.toInt_sub_of_not_ssubOverflow⟩

theorem unsigned_add_carry (x y : Value w) :
    x.uaddOverflow y ↔ (x + y).toNat < x.toNat := by
  simp only [BitVec.uaddOverflow, decide_eq_true_eq, ge_iff_le, unsigned_add_residue]
  change w.modulus ≤ x.toNat + y.toNat ↔ (x.toNat + y.toNat) % w.modulus < x.toNat
  have xBound : x.toNat < w.modulus := x.isLt
  have yBound : y.toNat < w.modulus := y.isLt
  by_cases carry : w.modulus ≤ x.toNat + y.toNat
  · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge carry)]
    omega

theorem unsigned_sub_borrow (x y : Value w) : x.usubOverflow y ↔ x.toNat < y.toNat := by
  simp only [BitVec.usubOverflow, decide_eq_true_eq]

theorem signed_add_sign (x y : Value w) :
    x.saddOverflow y = (x.msb == y.msb && !((x + y).msb == x.msb)) :=
  BitVec.saddOverflow_eq x y

theorem signed_sub_sign (x y : Value w) :
    x.ssubOverflow y = ((!x.msb && y.msb && (x - y).msb) || (x.msb && !y.msb && !(x - y).msb)) :=
  BitVec.ssubOverflow_eq x y

theorem add_sub_inverse (x y : Value w) : x + y - y = x := BitVec.add_sub_cancel x y
theorem sub_add_inverse (x y : Value w) : x - y + y = x := BitVec.sub_add_cancel x y
theorem additive_inverse (x : Value w) : x + -x = 0 := BitVec.add_right_neg x

theorem add_cancel_right (x y c : Value w) : x + c = y + c ↔ x = y := by
  constructor
  · intro eq
    exact (add_sub_inverse x c).symm.trans ((congrArg (fun z : Value w => z - c) eq).trans
      (add_sub_inverse y c))
  · exact fun eq => congrArg (fun z : Value w => z + c) eq

theorem unsigned_lt (x y : Value w) : x.ult y ↔ x.toNat < y.toNat := BitVec.ult_iff_toNat_lt
theorem unsigned_le (x y : Value w) : x.ule y ↔ x.toNat ≤ y.toNat := BitVec.ule_iff_toNat_le
theorem signed_lt (x y : Value w) : x.slt y ↔ x.toInt < y.toInt := BitVec.slt_iff_toInt_lt
theorem signed_le (x y : Value w) : x.sle y ↔ x.toInt ≤ y.toInt := BitVec.sle_iff_toInt_le

-- Mathematical headroom for the proposed widened evaluator. These
-- inequalities do not model Rust casts, machine execution or work debits.
theorem modulus_bound (w : Width) : w.modulus ≤ 2 ^ 64 :=
  Nat.pow_le_pow_right (by decide) w.bounded

theorem half_bound (w : Width) : w.half ≤ 2 ^ 63 := by
  have exponent : w.bits - 1 ≤ 63 := by have := w.bounded; omega
  have bound : (2 : Nat) ^ (w.bits - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) exponent
  unfold Width.half
  exact_mod_cast bound

theorem unsigned_intermediates (x y : Value w) :
    x.toNat + y.toNat < 2 ^ 128 ∧ x.toNat + w.modulus < 2 ^ 128 ∧
      y.toNat ≤ x.toNat + w.modulus ∧ x.toNat + w.modulus - y.toNat < 2 ^ 128 := by
  have xBound : x.toNat < w.modulus := x.isLt
  have yBound : y.toNat < w.modulus := y.isLt
  have modulus := modulus_bound w
  have space : (2 : Nat) ^ 64 + 2 ^ 64 < 2 ^ 128 := by decide
  omega

def FitsI128 (z : Int) : Prop := -(2 ^ 127) ≤ z ∧ z < 2 ^ 127

theorem signed_intermediates (x y : Value w) :
    FitsI128 (x.toInt + y.toInt) ∧ FitsI128 (x.toInt - y.toInt) ∧ FitsI128 (-x.toInt) := by
  have ⟨xl, xu⟩ := signed_range x
  have ⟨yl, yu⟩ := signed_range y
  have limit := half_bound w
  simp only [FitsI128]
  omega

theorem decode_intermediates (x : Value w) :
    FitsI128 (w.modulus : Int) ∧ FitsI128 (x.toNat : Int) ∧
      FitsI128 ((x.toNat : Int) - (w.modulus : Int)) := by
  have ⟨xl, xu⟩ := unsigned_range x
  have modulus : (w.modulus : Int) ≤ 2 ^ 64 := by
    exact_mod_cast modulus_bound w
  simp only [FitsI128]
  omega

example : let w : Width := ⟨1, by decide, by decide⟩
    let bit : Value w := 1
    bit.toInt = -1 ∧ -bit = bit := by decide +kernel

example : let w : Width := ⟨8, by decide, by decide⟩
    let top : Value w := 255
    top + 1 = 0 ∧ top.uaddOverflow 1 ∧ ¬top.saddOverflow 1 := by decide +kernel

example : let w : Width := ⟨8, by decide, by decide⟩
    let top : Value w := 127
    (top + 1).toInt = -128 ∧ ¬top.uaddOverflow 1 ∧ top.saddOverflow 1 := by decide +kernel

example : let w : Width := ⟨8, by decide, by decide⟩
    let high : Value w := 128
    high.slt 1 ∧ ¬high.ult 1 ∧ (0 : Value w).usubOverflow high ∧
      (0 : Value w).ssubOverflow high ∧ ¬(0 : Value w).saddOverflow (-high) := by decide +kernel

example (x : Value ⟨32, by decide, by decide⟩) : x + 1 - 1 = x := add_sub_inverse x 1

example : let w : Width := ⟨64, by decide, by decide⟩
    let top : Value w := 18446744073709551615
    top.toNat = 18446744073709551615 ∧ top + 1 = 0 ∧ top.uaddOverflow 1 := by decide +kernel

example : let w : Width := ⟨8, by decide, by decide⟩
    let high : Value w := 128
    high ≠ 0 ∧ high * 2 = 0 := by decide +kernel

example : let w : Width := ⟨8, by decide, by decide⟩
    ¬UnsignedFits w 256 ∧ wrap w 256 = 0 := by
  dsimp [UnsignedFits, Width.modulus]
  decide +kernel

#print axioms unsigned_range
#print axioms signed_range
#print axioms signed_view
#print axioms wrap_residue
#print axioms wrap_unique
#print axioms wrap_unsigned_exact
#print axioms wrap_signed_exact
#print axioms signed_representative_unique
#print axioms signed_residue
#print axioms unsigned_add_residue
#print axioms unsigned_sub_residue
#print axioms unsigned_add_euclid
#print axioms unsigned_sub_euclid
#print axioms signed_add_wrap
#print axioms signed_sub_wrap
#print axioms signed_neg_wrap
#print axioms unsigned_add_fits
#print axioms unsigned_sub_fits
#print axioms signed_add_fits
#print axioms signed_sub_fits
#print axioms unsigned_add_exact
#print axioms unsigned_sub_exact
#print axioms signed_add_exact
#print axioms signed_sub_exact
#print axioms unsigned_add_carry
#print axioms unsigned_sub_borrow
#print axioms signed_add_sign
#print axioms signed_sub_sign
#print axioms add_sub_inverse
#print axioms sub_add_inverse
#print axioms additive_inverse
#print axioms add_cancel_right
#print axioms unsigned_lt
#print axioms unsigned_le
#print axioms signed_lt
#print axioms signed_le
#print axioms modulus_bound
#print axioms half_bound
#print axioms unsigned_intermediates
#print axioms signed_intermediates
#print axioms decode_intermediates

end Caffeine.Arithmetic.Word
