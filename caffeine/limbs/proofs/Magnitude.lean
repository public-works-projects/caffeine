import Multi

open Aeneas Aeneas.Std Result
open replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial
set_option maxHeartbeats 1000000

private def digit (xs : List U32) (i : Nat) : U32 :=
  xs[i]?.getD 0#u32

private theorem digit_bound (xs : List U32) (i : Nat) :
    (digit xs i).val < radix := by
  unfold radix
  scalar_tac

private theorem low_digit (xs : List U32) (i : Nat) :
    low xs (i + 1) = low xs i + radix ^ i * (digit xs i).val := by
  induction xs generalizing i with
  | nil => simp [low, value, digit]
  | cons x xs ih =>
    cases i with
    | zero => simp [low, value, digit]
    | succ i =>
      simp only [low, List.take_succ_cons, digit, List.getElem?_cons_succ, value, pow_succ'] at *
      rw [ih]
      ring

private theorem low_bound (xs : List U32) (i : Nat) :
    low xs i < radix ^ i :=
  lt_of_lt_of_le (value_bound (xs.take i))
    (Nat.pow_le_pow_right (by decide) (by simp))

@[step]
private theorem word_spec (xs : Slice U32) (i : Usize) :
    magnitude.word xs i ⦃ word => word = digit xs.val i.val ⦄ := by
  unfold magnitude.word
  simp
  split
  · rename_i inRange
    step
    simp [digit, *]
  · rename_i outside
    simp [digit, List.getElem?_eq_none (by scalar_tac : xs.val.length ≤ i.val)]

private theorem compare_prefix (x y : List U32) (i : Nat) :
    low y (i + 1) ≤ low x (i + 1) ↔
      (digit y i).val < (digit x i).val ∨
      ((digit x i).val = (digit y i).val ∧ low y i ≤ low x i) := by
  rw [low_digit, low_digit]
  have hx := low_bound x i
  have hy := low_bound y i
  rcases lt_trichotomy (digit x i).val (digit y i).val with h | h | h
  · have high := Nat.mul_le_mul_left (radix ^ i)
      (by omega : (digit x i).val + 1 ≤ (digit y i).val)
    rw [Nat.mul_add, Nat.mul_one] at high
    omega
  · rw [h]
    omega
  · have high := Nat.mul_le_mul_left (radix ^ i)
      (by omega : (digit y i).val + 1 ≤ (digit x i).val)
    rw [Nat.mul_add, Nat.mul_one] at high
    omega

@[step]
private theorem ge_loop_spec (x y : Slice U32) (i : Usize) :
    magnitude.ge_loop x y i ⦃ b => b = true ↔ low y.val i.val ≤ low x.val i.val ⦄ := by
  unfold magnitude.ge_loop
  simp
  split
  · step*
    all_goals
      rw [show i.val = i1.val + 1 by omega, compare_prefix]
      grind
  · have iz : i.val = 0 := by scalar_tac
    simp [iz, low, value]
termination_by i.val
decreasing_by scalar_decr_tac

@[step]
theorem ge_spec (x y : Slice U32) :
    magnitude.ge x y ⦃ b => b = true ↔ value y.val ≤ value x.val ⦄ := by
  unfold magnitude.ge
  simp
  split <;> step*
  · simpa [low, List.take_of_length_le (l := y.val) (by scalar_tac : y.length ≤ x.length)]
      using b_post
  · simpa [low, List.take_of_length_le (l := x.val) (by scalar_tac : x.length ≤ y.length)]
      using b_post

private def digitComplement (b : U32) (complement : Bool) : Nat :=
  if complement then radix - 1 - b.val else b.val

private theorem digitComplement_bound (b : U32) (complement : Bool) :
    digitComplement b complement < radix := by
  cases complement <;> simp [digitComplement] <;> (unfold radix; scalar_tac)

@[step]
private theorem complemented_spec (b : U32) (complement : Bool) :
    magnitude.complemented b complement ⦃ c => c.val = digitComplement b complement ⦄ := by
  unfold magnitude.complemented
  split
  · step* <;> simp_all [digitComplement, core.num.U32.MAX, U32.rMax, radix]
    scalar_tac
  · simp_all [digitComplement]

private def operand (xs : List U32) (i n : Nat) (complement : Bool) : Nat :=
  if complement then radix ^ (n-i) - 1 - value (xs.drop i) else value (xs.drop i)

private theorem tail_peel (xs : List U32) (i : Nat) :
    value (xs.drop i) = (digit xs i).val + radix * value (xs.drop (i+1)) := by
  induction xs generalizing i with
  | nil => simp [digit, value]
  | cons x xs ih =>
    cases i with
    | zero => simp [digit, value]
    | succ i => simpa [digit] using ih i

private theorem tail_bound (xs : List U32) (i n : Nat) (h : xs.length ≤ n) :
    value (xs.drop i) < radix ^ (n-i) :=
  lt_of_lt_of_le (value_bound (xs.drop i))
    (Nat.pow_le_pow_right (by decide) (by simp; omega))

private theorem operand_peel (xs : List U32) (i n : Nat) (complement : Bool)
    (hlen : xs.length ≤ n) (hi : i < n) :
    operand xs i n complement =
      digitComplement (digit xs i) complement + radix * operand xs (i+1) n complement := by
  cases complement
  · simp only [operand, digitComplement, Bool.false_eq_true, ite_false]
    exact tail_peel xs i
  · have small := tail_bound xs (i+1) n hlen
    have head := digit_bound xs i
    simp only [operand, digitComplement, ite_true]
    rw [show n-i = (n-(i+1))+1 by omega, pow_succ', tail_peel]
    unfold radix at *
    omega

@[step]
private theorem sum_loop_spec (out x y : Slice U32) (complement : Bool) (carry : U64)
    (i : Usize) (hx : x.length ≤ out.length) (hy : y.length ≤ out.length)
    (hi : i.val ≤ out.length) (hc : carry.val ≤ 1) :
    magnitude.sum_loop out x y complement carry i ⦃ last res =>
      res.length = out.length ∧ last.val ≤ 1 ∧
      value res.val + radix ^ out.length * last.val =
        low out.val i.val + radix ^ i.val *
          (value (x.val.drop i.val) + operand y.val i.val out.length complement + carry.val) ⦄ := by
  unfold magnitude.sum_loop
  simp
  split
  · step*
    have decomposed : i6.val + radix * carry1.val =
        (digit x.val i.val).val + digitComplement (digit y.val i.val) complement + carry.val := by
      rw [i2_post] at b_post
      rw [← a_post, ← b_post]
      have vd := Nat.mod_add_div v.val radix
      unfold radix at *
      scalar_tac
    have append := extend out.val i.val i6 (by scalar_tac)
    have left := tail_peel x.val i.val
    have right := operand_peel y.val i.val out.length complement hy (by scalar_tac)
    simp [s_post, i7_post] at last_post last_post2
    refine ⟨last_post, last_post1, ?_⟩
    rw [last_post2, append, left, right, pow_succ']
    calc
      _ = low out.val i.val + radix ^ i.val *
          (i6.val + radix * carry1.val +
            radix * value (x.val.drop (i.val+1)) +
            radix * operand y.val (i.val+1) out.length complement) := by ring
      _ = _ := by rw [decomposed]; ring
  · have rest : i.val = out.val.length := by scalar_tac
    have xnil : value (x.val.drop out.length) = 0 := by rw [List.drop_eq_nil_of_le hx]; rfl
    have ynil : value (y.val.drop out.length) = 0 := by rw [List.drop_eq_nil_of_le hy]; rfl
    cases complement <;> simp [low, operand, value, *]
termination_by out.length - i.val
decreasing_by scalar_decr_tac

@[step]
private theorem sum_spec (out x y : Slice U32) (complement : Bool) (carry : U64)
    (hx : x.length ≤ out.length) (hy : y.length ≤ out.length) (hc : carry.val ≤ 1) :
    magnitude.sum out x y complement carry ⦃ last res =>
      res.length = out.length ∧ last.val ≤ 1 ∧
      value res.val + radix ^ out.length * last.val =
        value x.val + operand y.val 0 out.length complement + carry.val ⦄ := by
  unfold magnitude.sum
  step*
  exact ⟨last_post, last_post1, by simpa [low, value] using last_post2⟩

private theorem carry_zero {part capacity carry total : Nat} (small : part < capacity)
    (eq : part + capacity * carry = total) : carry = 0 ↔ total < capacity := by
  by_cases zero : carry = 0
  · simp_all
  · have bound := Nat.le_mul_of_pos_right capacity (Nat.pos_of_ne_zero zero)
    omega

private theorem low_result {part capacity carry total : Nat} (small : part < capacity)
    (eq : part + capacity * carry = total) : part = total % capacity := by
  rw [← eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

private theorem zero_val (carry : U64) : carry = 0#u64 ↔ carry.val = 0 := by
  refine ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq ?_⟩
  simpa using h

@[step]
theorem plus_spec (out x y : Slice U32) :
    magnitude.plus out x y ⦃ success res =>
      if x.length ≤ out.length ∧ y.length ≤ out.length then
        res.length = out.length ∧
        value res.val = (value x.val + value y.val) % radix ^ out.length ∧
        (success = true ↔ value x.val + value y.val < radix ^ out.length)
      else success = false ∧ res = out ⦄ := by
  unfold magnitude.plus
  simp
  split
  · simp_all
  · split
    · simp_all
    · step*
      have fit : x.length ≤ out.length ∧ y.length ≤ out.length := by scalar_tac
      rw [ite_eq_left fit]
      have small := value_bound out1.val
      change value out1.val < radix ^ out1.length at small
      rw [i4_post] at small
      have eq : value out1.val + radix ^ out.length * i4.val = value x.val + value y.val := by
        simpa [operand] using i4_post2
      refine ⟨i4_post, low_result small eq, ?_⟩
      simpa [zero_val] using carry_zero small eq

@[step]
theorem minus_spec (out x y : Slice U32) :
    magnitude.minus out x y ⦃ success res =>
      if x.length ≤ out.length ∧ y.length ≤ out.length then
        res.length = out.length ∧
        value res.val = (radix ^ out.length + value x.val - value y.val) % radix ^ out.length ∧
        (success = true ↔ value y.val ≤ value x.val)
      else success = false ∧ res = out ⦄ := by
  unfold magnitude.minus
  simp
  split
  · simp_all
  · split
    · simp_all
    · step*
      have fit : x.length ≤ out.length ∧ y.length ≤ out.length := by scalar_tac
      rw [ite_eq_left fit]
      have small := value_bound out1.val
      change value out1.val < radix ^ out1.length at small
      rw [i4_post] at small
      have yBound : value y.val < radix ^ out.length := by
        simpa using tail_bound y.val 0 out.length fit.2
      have eq : value out1.val + radix ^ out.length * i4.val =
          radix ^ out.length + value x.val - value y.val := by
        change value out1.val + radix ^ out.length * i4.val =
          value x.val + (radix ^ out.length - 1 - value y.val) + 1 at i4_post2
        omega
      refine ⟨i4_post, low_result small eq, ?_⟩
      have zero := carry_zero small eq
      simp [zero_val]
      omega

theorem plus_exact (out x y : Slice U32)
    (hx : x.length ≤ out.length) (hy : y.length ≤ out.length) :
    magnitude.plus out x y ⦃ success res =>
      res.length = out.length ∧
      (success = true ↔ value x.val + value y.val < radix ^ out.length) ∧
      (success = true → value res.val = value x.val + value y.val) ⦄ := by
  step as ⟨success, res, result⟩
  obtain ⟨length, low, flag⟩ := ite_eq_left (And.intro hx hy) ▸ result
  exact ⟨length, flag, fun ok => low.trans (Nat.mod_eq_of_lt (flag.mp ok))⟩

theorem minus_exact (out x y : Slice U32)
    (hx : x.length ≤ out.length) (hy : y.length ≤ out.length) :
    magnitude.minus out x y ⦃ success res =>
      res.length = out.length ∧
      (success = true ↔ value y.val ≤ value x.val) ∧
      (success = true → value res.val = value x.val - value y.val) ⦄ := by
  step as ⟨success, res, result⟩
  obtain ⟨length, low, flag⟩ := ite_eq_left (And.intro hx hy) ▸ result
  refine ⟨length, flag, fun ok => ?_⟩
  have order := flag.mp ok
  have xBound : value x.val < radix ^ out.length := by
    simpa using tail_bound x.val 0 out.length hx
  rw [low, Nat.add_sub_assoc order, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

#print axioms ge_spec
#print axioms plus_spec
#print axioms minus_spec
#print axioms plus_exact
#print axioms minus_exact

end Trial
