import Multi

open Aeneas Aeneas.Std Result
open replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial
set_option maxHeartbeats 1000000

private def complement (xs : List U32) (i : Nat) : Nat :=
  radix ^ (xs.length - i) - 1 - value (xs.drop i)

private theorem complement_peel (xs : List U32) (i : Nat) (hi : i < xs.length) :
    complement xs i = radix - 1 - xs[i].val + radix * complement xs (i + 1) := by
  have small := value_bound (xs.drop (i + 1))
  rw [List.length_drop] at small
  have head : xs[i].val < radix := by unfold radix; scalar_tac
  unfold complement
  rw [show xs.length - i = (xs.length - (i + 1)) + 1 by omega, pow_succ', peel xs i hi]
  unfold radix at *
  omega

-- The prefix contributes (B^(d.length - i) - 1 - value(d.drop i)) * q.
-- The full-width carry is at most q, including when q is zero.
@[step]
private theorem subtract_digits_loop_spec (r d : Slice U32) (q : U32) (carry : U64)
    (i : Usize) (hl : d.length ≤ r.length) (hi : i.val ≤ d.length) (hc : carry.val ≤ q.val) :
    reduce.subtract_digits_loop r d q carry i ⦃ last out =>
      out.length = r.length ∧ last.val ≤ q.val ∧
      value out.val + radix ^ d.length * last.val =
        value r.val + radix ^ i.val * (complement d.val i.val * q.val + carry.val) ⦄ := by
  unfold reduce.subtract_digits_loop
  simp
  split
  · rename_i lt
    have maxWord : core.num.U32.MAX.val = radix - 1 := by decide
    have mulBound := Nat.mul_le_mul_right q.val
      (Nat.sub_le (radix - 1) d.val[i.val].val)
    have cap := Nat.mul_le_mul_left (radix - 1)
      (show q.val ≤ radix - 1 by unfold radix; scalar_tac)
    simp only [radix] at maxWord mulBound cap
    step*
    have decomposed : i9.val + radix * carry1.val =
        (radix - 1 - d.val[i.val].val) * q.val + r.val[i.val].val + carry.val := by
      have splitWord := Nat.mod_add_div t.val radix
      unfold U32.rMax at i3_post
      unfold radix at *
      scalar_tac
    have update := replace r.val i.val i9 (by scalar_tac)
    simp [s_post, i10_post] at last_post last_post2
    refine ⟨last_post, last_post1, ?_⟩
    rw [last_post2, complement_peel d.val i.val lt]
    apply Nat.add_right_cancel (m := radix ^ i.val * r.val[i.val].val)
    rw [Nat.add_right_comm (value _) _ (radix ^ i.val * r.val[i.val].val), update]
    calc
      _ = value r.val + radix ^ i.val * (i9.val + radix * carry1.val +
          radix * complement d.val (i.val + 1) * q.val) := by rw [pow_succ']; ring
      _ = _ := by rw [decomposed]; ring
  · have atEnd : i.val = d.val.length := by scalar_tac
    simp [atEnd, complement, value, hc]
termination_by d.length - i.val
decreasing_by scalar_decr_tac

@[step]
private theorem subtract_digits_spec (r d : Slice U32) (q : U32) (hl : d.length ≤ r.length) :
    reduce.subtract_digits r d q ⦃ last out =>
      out.length = r.length ∧ last.val ≤ q.val ∧
      value out.val + radix ^ d.length * last.val + value d.val * q.val =
        value r.val + radix ^ d.length * q.val ⦄ := by
  unfold reduce.subtract_digits
  step*
  have spare : complement d.val 0 + value d.val + 1 = radix ^ d.length := by
    have small := value_bound d.val
    simp [complement]
    omega
  refine ⟨last_post, last_post1, ?_⟩
  calc
    _ = value r.val + (complement d.val 0 * q.val + q.val) + value d.val * q.val := by
      simp [carry_post] at last_post2
      rw [last_post2]
    _ = value r.val + (complement d.val 0 + value d.val + 1) * q.val := by ring
    _ = _ := by rw [spare]

private theorem value_split (xs : List U32) (i : Nat) (h : i ≤ xs.length) :
    value xs = low xs i + radix ^ i * value (xs.drop i) := by
  induction xs generalizing i with
  | nil =>
    have hz : i = 0 := by simpa using h
    simp [hz, low, value]
  | cons x xs ih =>
    cases i with
    | zero => simp [low, value]
    | succ i =>
      have hp := ih i (by simpa using h)
      simp only [low, List.drop_succ_cons, List.take_succ_cons, value, pow_succ'] at *
      rw [hp]
      ring

private theorem tail_sufficient (xs : List U32) (i borrow : Nat) (hl : i ≤ xs.length)
    (enough : radix ^ i * borrow ≤ value xs) : borrow ≤ value (xs.drop i) := by
  rw [value_split xs i hl] at enough
  have lowSmall := value_bound (xs.take i)
  rw [List.length_take, Nat.min_eq_left hl] at lowSmall
  by_contra! h
  have cap := Nat.mul_le_mul_left (radix ^ i)
    (show value (xs.drop i) + 1 ≤ borrow by omega)
  rw [Nat.mul_add, Nat.mul_one] at cap
  exact (Nat.not_lt_of_ge enough) (by unfold low; omega)

-- The next suffix covers the borrow from the word just written.
private theorem next_sufficient {digit written borrow next suffix : Nat}
    (small : written < radix)
    (balance : written + borrow = digit + radix * next)
    (enough : borrow ≤ digit + radix * suffix) : next ≤ suffix := by
  unfold radix at *
  omega

@[step]
private theorem subtract_tail_loop_spec (r : Slice U32) (i : Usize) (borrow : U64)
    (hi : i.val ≤ r.length) (small : borrow.val < radix)
    (enough : borrow.val ≤ value (r.val.drop i.val)) :
    reduce.subtract_tail_loop r i borrow ⦃ out =>
      out.length = r.length ∧
      value out.val + radix ^ i.val * borrow.val = value r.val ⦄ := by
  unfold reduce.subtract_tail_loop
  simp
  split
  · simp_all
  · have positive : 0 < borrow.val := by scalar_tac
    have inside : i.val < r.length := by
      by_contra! h
      rw [List.drop_eq_nil_of_le h, value] at enough
      omega
    step*
    all_goals
      have balance : i5.val + borrow.val = r.val[i.val].val + radix * borrow1.val := by
        have splitWord := Nat.mod_add_div t.val radix
        unfold radix at *
        scalar_tac
    case enough =>
      simp only [s_post, i7_post, Slice.set_val_eq, List.drop_set_of_lt (Nat.lt_succ_self i.val)]
      rw [peel r.val i.val inside] at enough
      exact next_sufficient (by unfold radix; scalar_tac) balance enough
    · have update := replace r.val i.val i5 (by scalar_tac)
      simp [s_post, i7_post] at out_post out_post1
      refine ⟨out_post, ?_⟩
      apply Nat.add_right_cancel (m := radix ^ i.val * i5.val)
      calc
        _ = value out.val + radix ^ i.val * (i5.val + borrow.val) := by ring
        _ = (value out.val + radix ^ (i.val+1) * borrow1.val) +
            radix ^ i.val * r.val[i.val].val := by rw [balance, pow_succ']; ring
        _ = _ := by rw [out_post1]; exact update
termination_by r.length - i.val
decreasing_by scalar_decr_tac

private theorem sub_mul_finish (r d : Slice U32) (q : U32) (carry : U64) (r1 : Slice U32)
    (borrow : U64) (hl : d.length ≤ r.length) (enough : value d.val * q.val ≤ value r.val)
    (len : r1.length = r.length) (big : carry.val ≤ q.val) (b : borrow.val = q.val - carry.val)
    (eq : value r1.val + radix ^ d.length * carry.val + value d.val * q.val =
      value r.val + radix ^ d.length * q.val) :
    borrow.val ≤ value (r1.val.drop d.length) ∧
    value r1.val + value d.val * q.val = value r.val + radix ^ d.length * borrow.val := by
  have add : carry.val + borrow.val = q.val := by omega
  have carrySum : radix ^ d.length * q.val =
      radix ^ d.length * carry.val + radix ^ d.length * borrow.val := by
    rw [← Nat.mul_add, add]
  rw [carrySum] at eq
  have balance : value r1.val + value d.val * q.val =
      value r.val + radix ^ d.length * borrow.val := by omega
  exact ⟨tail_sufficient _ _ _ (by scalar_tac) (by omega), balance⟩

@[step]
theorem sub_mul_spec (r d : Slice U32) (q : U32) (hl : d.length ≤ r.length)
    (enough : value d.val * q.val ≤ value r.val) :
    reduce.sub_mul r d q ⦃ out =>
      out.length = r.length ∧ value out.val + value d.val * q.val = value r.val ⦄ := by
  unfold reduce.sub_mul
  simp
  split
  · simp_all
  · step*
    all_goals
      have bVal : i2.val = q.val - carry.val := by scalar_tac
      have finish := sub_mul_finish r d q carry r1 i2 hl enough carry_post carry_post1 bVal carry_post2
    case enough => exact finish.1
    · refine ⟨by scalar_tac, ?_⟩
      change value out.val + radix ^ d.length * i2.val = value r1.val at out_post1
      omega

#print axioms sub_mul_spec

end Trial
