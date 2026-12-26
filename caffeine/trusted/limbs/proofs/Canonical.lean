import Division

open Aeneas Aeneas.Std Result
open replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial

/-- Canonical signed magnitude has a nonzero high word or an unsigned empty slice. -/
def Canonical (xs : List U32) (negative : Bool) : Prop :=
  match xs.getLast? with
  | none => negative = false
  | some word => word.val ≠ 0

private theorem value_zero_of_words (xs : List U32)
    (zero : ∀ word ∈ xs, word.val = 0) : value xs = 0 := by
  induction xs with
  | nil => rfl
  | cons word tail ih =>
    rw [value, zero word (by simp), ih (fun w hw => zero w (by simp [hw]))]
    simp

private theorem words_zero_of_value (xs : List U32) (zero : value xs = 0) :
    ∀ word ∈ xs, word.val = 0 := by
  induction xs with
  | nil => simp
  | cons word tail ih =>
    unfold value at zero
    have headZero : word.val = 0 := by omega
    have tailZero : value tail = 0 := by unfold radix at zero; omega
    simp only [List.mem_cons]
    rintro w (rfl | hw)
    · exact headZero
    · exact ih tailZero w hw

theorem canonical_zero (xs : List U32) (negative : Bool)
    (form : Canonical xs negative) (zero : value xs = 0) :
    xs = [] ∧ negative = false := by
  cases last : xs.getLast? with
  | none => exact ⟨List.getLast?_eq_none_iff.mp last, by simpa [Canonical, last] using form⟩
  | some word =>
    have nonzero : word.val ≠ 0 := by simpa [Canonical, last] using form
    exact (nonzero (words_zero_of_value xs zero word (List.mem_of_getLast? last))).elim

theorem value_prefix (xs : List U32) (n : Nat)
    (zero : ∀ word ∈ xs.drop n, word.val = 0) : value (xs.take n) = value xs := by
  induction xs generalizing n with
  | nil => simp [value]
  | cons w ws ih =>
    cases n with
    | zero => simpa [value] using (value_zero_of_words (w :: ws) zero).symm
    | succ n => simp [value, ih n (by simpa using zero)]

theorem canonical_last (xs : List U32) (n : Nat) (negative : Bool)
    (pos : 0 < n) (bound : n ≤ xs.length) :
    Canonical (xs.take n) negative ↔ xs[n - 1].val ≠ 0 := by
  rw [Canonical, List.getLast?_take, ite_eq_right (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

-- WhyMP §2.3 uses the same decreasing length. The dropped limbs are zero,
-- which lets the public theorem compare the signed values directly.
@[step]
private theorem used_len_loop_spec (x : Slice U32) (n : Usize) (bound : n.val ≤ x.length)
    (zero : ∀ word ∈ x.val.drop n.val, word.val = 0) :
    canonical.used_len_loop x n ⦃ used =>
      used.val ≤ n.val ∧ Canonical (x.val.take used.val) false ∧
        (∀ word ∈ x.val.drop used.val, word.val = 0) ⦄ := by
  unfold canonical.used_len_loop
  simp
  split
  · have empty : n.val = 0 := by scalar_tac
    simpa [empty, Canonical] using zero
  · have pos : 0 < n.val := by scalar_tac
    step as ⟨i, i_post⟩
    step as ⟨word, word_post⟩
    split
    · have izero : x.val[i.val].val = 0 := by scalar_tac
      have next : i.val + 1 = n.val := by scalar_tac
      have index : i.val < x.length := by omega
      have suffix : ∀ w ∈ x.val.drop i.val, w.val = 0 := by
        rw [List.drop_eq_getElem_cons index, next]
        simp only [List.mem_cons]
        rintro w (rfl | hw)
        · exact izero
        · exact zero w hw
      have ibound : i.val ≤ x.length := by omega
      step as ⟨used, shorter, form, padding⟩
      exact ⟨by omega, form, padding⟩
    · have nonzero : x.val[n.val - 1].val ≠ 0 := by scalar_tac
      simpa using And.intro ((canonical_last _ _ _ pos bound).2 nonzero) zero
termination_by n.val
decreasing_by scalar_decr_tac

@[step]
theorem used_len_spec (x : Slice U32) :
    canonical.used_len x ⦃ used =>
      used.val ≤ x.length ∧ Canonical (x.val.take used.val) false ∧
        (∀ word ∈ x.val.drop used.val, word.val = 0) ⦄ := by
  unfold canonical.used_len
  simpa using used_len_loop_spec x x.len (by simp) (by simp)

-- What a result is: its used prefix is canonical and denotes z, and every
-- word above it is zero.
structure Digits (x : Slice U32) (n : Usize) (neg : Bool) (z : Int) : Prop where
  used : n.val ≤ x.length
  form : Canonical (x.val.take n.val) neg
  padding : ∀ word ∈ x.val.drop n.val, word.val = 0
  amount : signed neg (value (x.val.take n.val)) = z

@[step]
theorem canonical_spec (x : Slice U32) (negative : Bool) :
    canonical.canonical x negative ⦃ result =>
      Digits x result.2 result.1 (signed negative (value x.val)) ⦄ := by
  suffices spec : canonical.canonical x negative ⦃ result =>
      result.2.val ≤ x.length ∧ Canonical (x.val.take result.2.val) result.1 ∧
        (∀ word ∈ x.val.drop result.2.val, word.val = 0) ∧
        signed result.1 (value (x.val.take result.2.val)) = signed negative (value x.val) ⦄ from
    WP.spec_mono spec fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
  unfold canonical.canonical
  step as ⟨used, bound, form, padding⟩
  have same := value_prefix x.val used.val padding
  cases negative
  · simpa [same] using And.intro bound (And.intro form padding)
  · by_cases empty : used.val = 0
    · have scalar : used = 0#usize := by scalar_tac
      have zero : value x.val = 0 := by simpa [empty, value] using same.symm
      simp [scalar, Canonical, value, signed, zero]
      simpa [scalar] using padding
    · have flag : (used != 0#usize) = true := by scalar_tac
      have pos : 0 < used.val := by omega
      have form' := (canonical_last x.val used.val true pos bound).2
        ((canonical_last x.val used.val false pos bound).1 form)
      simpa [flag, same] using And.intro bound (And.intro form' padding)

@[step]
theorem valid_spec (x : Slice U32) (negative : Bool) :
    canonical.valid x negative ⦃ ok => ok = true ↔ Canonical x.val negative ⦄ := by
  unfold canonical.valid
  simp
  split
  · have empty : x.val = [] := by
      apply List.length_eq_zero_iff.mp
      scalar_tac
    simp [Canonical, empty]
  · have pos : 0 < x.val.length := by scalar_tac
    step*
    have word : i1.val = x.val[x.val.length - 1].val := by scalar_tac
    rw [← List.take_length (l := x.val), canonical_last _ _ _ pos (Nat.le_refl _)]
    simp [word]

private theorem value_cons_inj (a b : U32) (xs ys : List U32)
    (same : value (a :: xs) = value (b :: ys)) : a = b ∧ value xs = value ys := by
  have aBound : a.val < radix := by unfold radix; scalar_tac
  have bBound : b.val < radix := by unfold radix; scalar_tac
  have digit (w : U32) (zs : List U32) (bound : w.val < radix) :
      value (w :: zs) % radix = w.val := by
    rw [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  have head := congrArg (· % radix) same
  rw [digit a xs aBound, digit b ys bBound] at head
  have eq : a = b := by scalar_tac
  refine ⟨eq, ?_⟩
  simp only [eq, value, Nat.add_right_inj] at same
  unfold radix at same
  omega

private theorem canonical_tail (x : U32) (xs : List U32)
    (form : Canonical (x :: xs) false) : Canonical xs false := by
  cases xs with
  | nil => simp [Canonical]
  | cons w ws => simpa [Canonical] using form

private theorem magnitude_unique (xs ys : List U32) (left : Canonical xs false)
    (right : Canonical ys false) (same : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact ((canonical_zero ys false right same.symm).1).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (canonical_zero (x :: xs) false left same).1
    | cons y ys =>
      obtain ⟨rfl, tail⟩ := value_cons_inj x y xs ys same
      rw [ih ys (canonical_tail x xs left) (canonical_tail x ys right) tail]

private theorem canonical_unsigned (xs : List U32) (negative : Bool)
    (form : Canonical xs negative) : Canonical xs false := by
  cases last : xs.getLast? <;> simp_all [Canonical]

/-- Equality of represented integers fixes both the used words and the sign. -/
theorem canonical_unique (xs ys : List U32) (leftNeg rightNeg : Bool)
    (left : Canonical xs leftNeg) (right : Canonical ys rightNeg)
    (same : signed leftNeg (value xs) = signed rightNeg (value ys)) :
    xs = ys ∧ leftNeg = rightNeg := by
  by_cases signs : leftNeg = rightNeg
  · have magnitudes : value xs = value ys := by
      rw [← signs] at same
      cases leftNeg <;> simp [signed] at same <;> exact same
    exact ⟨magnitude_unique xs ys (canonical_unsigned xs leftNeg left)
      (canonical_unsigned ys rightNeg right) magnitudes, signs⟩
  · have zero : value xs = 0 ∧ value ys = 0 := by
      cases leftNeg <;> cases rightNeg <;> simp [signed] at same signs ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := canonical_zero xs leftNeg left zero.1
    obtain ⟨rfl, rfl⟩ := canonical_zero ys rightNeg right zero.2
    exact ⟨rfl, rfl⟩

#print axioms canonical_spec
#print axioms valid_spec
#print axioms canonical_unique

end Trial
