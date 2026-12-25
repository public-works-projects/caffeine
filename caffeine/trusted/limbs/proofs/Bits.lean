import Canonical

open Aeneas Aeneas.Std Result
open replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial

/-- Number of bits in the binary representation of a natural magnitude. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

@[simp] theorem bitLength_eq_zero (n : Nat) : bitLength n = 0 ↔ n = 0 := by
  by_cases h : n = 0 <;> simp [bitLength, h]

theorem bitLength_bounds (n : Nat) (nonzero : n ≠ 0) :
    2 ^ (bitLength n - 1) ≤ n ∧ n < 2 ^ bitLength n := by
  simpa [bitLength, nonzero] using And.intro (Nat.log2_self_le nonzero) (Nat.lt_log2_self (n := n))

private abbrev limbBits : Nat := UScalarTy.U32.numBits

private theorem bits_of_last (xs : List U32) (i : Nat) (h : i < xs.length)
    (top : xs[i].val ≠ 0) :
    bitLength (low xs (i + 1)) = i * limbBits + bitLength xs[i].val := by
  have add := extend xs i xs[i] h
  rw [List.set_getElem_self] at add
  let p := low xs i
  let word := xs[i].val
  let base := radix ^ i
  have p_lt : p < base := by
    simpa [p, base, low, Nat.min_eq_left (by omega : i ≤ xs.length)] using value_bound (xs.take i)
  have base_eq : base = 2 ^ (i * limbBits) := by
    rw [Nat.mul_comm i limbBits, pow_mul]
    rfl
  have base_pos : 0 < base := by simp [base]
  have l₀ : base * 2 ^ word.log2 ≤ base * word :=
    Nat.mul_le_mul_left _ (Nat.log2_self_le top)
  have h₀ : base * word + base ≤ base * 2 ^ (word.log2 + 1) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.lt_log2_self)
  have positive : 0 < low xs (i + 1) := by
    rw [add]
    exact Nat.add_pos_right _ (Nat.mul_pos base_pos (Nat.pos_of_ne_zero top))
  have logs : (low xs (i + 1)).log2 = i * limbBits + word.log2 := by
    apply (Nat.log2_eq_iff (Nat.ne_of_gt positive)).2
    rw [add, pow_add, Nat.add_assoc, pow_add, ← base_eq]
    change base * 2 ^ word.log2 ≤ p + base * word ∧
      p + base * word < base * 2 ^ (word.log2 + 1)
    omega
  simp [bitLength, Nat.ne_of_gt positive, top, logs, word, Nat.add_assoc]

private theorem val_ofNat_of_lt {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    (⟨ n ⟩ : UScalar ty).val = n := by
  change (BitVec.ofNat ty.numBits n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem leading_zeros_exact (w : U32) (nonzero : w.val ≠ 0) :
    (core.num.U32.leading_zeros w).val + bitLength w.val = limbBits := by
  have bounded : w.val < 2 ^ limbBits := by scalar_tac
  have logBound := (Nat.log2_lt nonzero).2 bounded
  have bvNonzero : w.bv ≠ 0 := by
    intro equal
    have v := congrArg BitVec.toNat equal
    exact nonzero v
  unfold core.num.U32.leading_zeros
  rw [val_ofNat_of_lt]
  · simp only [Std.BitVec.leadingZeros, ite_eq_right bvNonzero, U32.bv_toNat,
      bitLength, ite_eq_right nonzero, ← Nat.log2_eq_log_two, limbBits, UScalarTy.numBits] at logBound ⊢
    omega
  · simp only [Std.BitVec.leadingZeros, ite_eq_right bvNonzero, UScalarTy.numBits]
    omega

@[step]
theorem bits_spec (x : Slice U32) :
    bits.bits x ⦃ result => match result with
      | some n => n.val = bitLength (value x.val)
      | none => Usize.max < bitLength (value x.val) ⦄ := by
  unfold bits.bits
  step as ⟨used, bound, form, padding⟩
  have same := value_prefix x.val used.val padding
  split
  · have empty : used.val = 0 := by scalar_tac
    have zero : value x.val = 0 := by simpa [empty, value] using same.symm
    simp [zero, bitLength]
  · have nonempty : 0 < used.val := by scalar_tac
    change used.val ≤ x.val.length at bound
    have last : x.val[used.val - 1].val ≠ 0 := by
      unfold Canonical at form
      rw [List.getLast?_take, ite_eq_right (by omega), List.getElem?_eq_getElem (by omega)] at form
      exact form
    step as ⟨index, index_post⟩
    step as ⟨width, width_post⟩
    step as ⟨word, word_post⟩
    step as ⟨zeros, zeros_post⟩
    step as ⟨count, count_post⟩
    have word_nonzero : word.val ≠ 0 := by scalar_tac
    have width_eq : width.val = limbBits := by
      have width_value : (core.num.U32.BITS).val = limbBits := rfl
      rw [width_post, UScalar.cast_val_mod_pow_of_inBounds_eq, width_value]
      rw [width_value]
      simp [UScalarTy.numBits]; scalar_tac
    have count_exact : count.val + bitLength word.val = width.val := by
      have hz := leading_zeros_exact word word_nonzero
      rw [width_eq, count_post, UScalar.cast_val_mod_pow_of_inBounds_eq, zeros_post]
      · exact hz
      · rw [zeros_post]
        have small : (core.num.U32.leading_zeros word).val ≤ limbBits := by omega
        simp only [limbBits, UScalarTy.numBits] at small
        scalar_tac
    step as ⟨high, high_post⟩
    have exact_length : bitLength (value x.val) = index.val * width.val + high.val := by
      have high_eq : high.val = bitLength word.val := by omega
      have index_eq : index.val + 1 = used.val := by scalar_tac
      have at_index : index.val < x.val.length := by scalar_tac
      have top : x.val[index.val].val ≠ 0 := by scalar_tac
      have exact_top := bits_of_last x.val index.val at_index top
      rw [low, index_eq, same] at exact_top
      simpa [width_eq, high_eq, word_post] using exact_top
    step as ⟨lower, lower_post⟩
    cases lower with
    | none => simp at lower_post ⊢; rw [exact_length]; omega
    | some lower =>
      simp at lower_post ⊢
      rw [exact_length, ← lower_post.2.1]
      have added := Usize.checked_add_bv_spec lower high
      cases addResult : Usize.checked_add lower high <;> rw [addResult] at added
      · exact added
      · exact added.2.1

theorem bits_overflow (x : Slice U32) :
    bits.bits x ⦃ result => result = none ↔ Usize.max < bitLength (value x.val) ⦄ := by
  step as ⟨result, exactLength⟩
  cases result with
  | none => simp_all
  | some n =>
    simp only at exactLength
    have bound : n.val ≤ Usize.max := by scalar_tac
    simp [← exactLength, Nat.not_lt.mpr bound]

#print axioms bitLength_bounds
#print axioms bits_spec
#print axioms bits_overflow

end Trial
