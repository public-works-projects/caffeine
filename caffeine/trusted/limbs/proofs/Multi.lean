import Probe.Funs

open Aeneas Aeneas.Std Result
open replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)
namespace Trial
set_option maxHeartbeats 1000000

-- Adapted from the Aeneas Lean Tutorial add_with_carry_loop_spec
-- (6aaefc2). A multiply-add needs a full limb of carry.
abbrev radix : Nat := 4294967296

def value : List U32 → Nat
  | [] => 0
  | x :: xs => x.val + radix * value xs

theorem value_bound (xs : List U32) : value xs < radix ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have hx : x.val < radix := by unfold radix; scalar_tac
    rw [value, List.length_cons, pow_succ']
    unfold radix at *
    omega

theorem peel (xs : List U32) (i : Nat) (h : i < xs.length) :
    value (xs.drop i) = xs[i].val + radix * value (xs.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons h, value]

theorem replace (xs : List U32) (i : Nat) (x : U32) (h : i < xs.length) :
    value (xs.set i x) + radix ^ i * xs[i].val = value xs + radix ^ i * x.val := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, value, List.getElem_cons_zero, pow_zero, one_mul]; omega
    | succ i =>
      have recStep := ih i (by simpa using h)
      simp only [List.set_cons_succ, value, List.getElem_cons_succ, pow_succ']
      rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add,
          ← Nat.mul_add, recStep]


-- Only the consumed prefix is meaningful until the next carry is stored.
def low (xs : List U32) (n : Nat) := value (xs.take n)

theorem low_replace (xs : List U32) (n i : Nat) (x : U32)
    (hi : i < n) (hn : n ≤ xs.length) :
    low (xs.set i x) n + radix ^ i * xs[i].val = low xs n + radix ^ i * x.val := by
  have h := replace (xs.take n) i x (by simp; omega)
  simpa [low, List.take_set] using h

@[step]
theorem loop_spec (acc x : Slice U32) (y : U32) (offset : Usize) (carry : U64) (i : Usize)
    (hl : offset.val + x.length ≤ acc.length) (hi : i.val ≤ x.length) (hc : carry.val < radix) :
    row_loop acc x y offset carry i ⦃ last out =>
      out.length = acc.length ∧ last.val < radix ∧
      low out.val (offset.val + x.length) + radix ^ (offset.val + x.length) * last.val =
        low acc.val (offset.val + x.length) +
          radix ^ (offset.val + i.val) * (value (x.val.drop i.val) * y.val + carry.val) ⦄ := by
  unfold row_loop
  simp
  split
  · rename_i lt
    step*
    have decomposed : i9.val + radix * carry1.val =
        x.val[i.val].val * y.val + acc.val[offset.val+i.val].val + carry.val := by
      have vd := Nat.mod_add_div v.val radix
      unfold radix at *
      scalar_tac
    have upd := low_replace acc.val (offset.val+x.length) (offset.val+i.val) i9 (by scalar_tac) hl
    have next := peel x.val i.val lt
    simp [s_post, j_post, i10_post] at last_post last_post1
    refine ⟨last_post, by assumption, ?_⟩
    rw [last_post1, next]
    apply Nat.add_right_cancel (m := radix ^ (offset.val+i.val) * acc.val[offset.val+i.val].val)
    rw [Nat.add_right_comm (low _ _), upd]
    calc
      _ = low acc.val (offset.val+x.length) +
          radix ^ (offset.val+i.val) * (i9.val + radix * carry1.val) +
          radix ^ (offset.val+i.val+1) * value (x.val.drop (i.val+1)) * y.val := by ring
      _ = _ := by rw [decomposed]; ring
  · rename_i stop
    have eq : i.val = x.val.length := by scalar_tac
    simp_all [value]
termination_by x.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem row_spec (acc x : Slice U32) (y : U32) (offset : Usize)
    (hl : offset.val + x.length ≤ acc.length) :
    row acc x y offset ⦃ last out =>
      out.length = acc.length ∧ last.val < radix ∧
      low out.val (offset.val + x.length) + radix ^ (offset.val + x.length) * last.val =
        low acc.val (offset.val + x.length) + radix ^ offset.val * (value x.val * y.val) ⦄ := by
  unfold row
  step as ⟨last, out, length, bound, arithmetic⟩
  simpa using And.intro length (And.intro bound arithmetic)
-- A mismatched destination is untouched. Overflow writes the low limbs and
-- reports failure. Only a successful call gives an exact result in the slice.
theorem add_mul_spec (acc x : Slice U32) (y : U32) :
    replay_probe.add_mul acc x y ⦃ success out =>
      if acc.length = x.length then
        let total := value acc.val + value x.val * y.val
        let capacity := radix ^ acc.length
        out.length = acc.length ∧
          value out.val = total % capacity ∧
          (success = true ↔ total < capacity)
      else success = false ∧ out = acc ⦄ := by
  unfold replay_probe.add_mul
  simp
  split
  · rename_i sameSize
    have equal : acc.val.length = x.val.length := by scalar_tac
    step as ⟨last, out, length, bound, arithmetic⟩
    simp [equal] at length
    have lowOut : low out.val x.val.length = value out.val := by rw [← length]; simp [low]
    have lowAcc : low acc.val x.val.length = value acc.val := by rw [← equal]; simp [low]
    simp [lowOut, lowAcc] at arithmetic
    simp only [equal]
    have small := value_bound out.val
    rw [length] at small
    rw [← arithmetic, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    refine ⟨length, rfl, ?_⟩
    by_cases zero : last.val = 0
    · simp [zero, small]
      scalar_tac
    · have big := Nat.le_mul_of_pos_right (radix ^ x.val.length) (Nat.pos_of_ne_zero zero)
      scalar_tac
  · simp_all
#print axioms add_mul_spec

theorem extend (xs : List U32) (k : Nat) (word : U32) (lt : k < xs.length) :
    low (xs.set k word) (k+1) = low xs k + radix ^ k * word.val := by
  induction xs generalizing k with
  | nil => simp at lt
  | cons a xs ih =>
    cases k with
    | zero => simp [low, value]
    | succ k =>
      have recStep := ih k (by simpa using lt)
      simp only [low, List.set_cons_succ, List.take_succ_cons, value, pow_succ'] at *
      rw [recStep]
      ring

@[step]
-- Each iteration appends the returned carry and shortens the remaining multiplier.
theorem multiply_loop_spec (out x y : Slice U32) (j : Usize)
    (hl : out.length = x.length + y.length) (hj : j.val ≤ y.length) :
    multiply_loop out x y j ⦃ res =>
      res.length = out.length ∧
      value res.val = low out.val (j.val + x.length) +
        radix ^ j.val * (value x.val * value (y.val.drop j.val)) ⦄ := by
  unfold multiply_loop
  simp
  split
  · rename_i lt
    step*
    have cast : i4.val = carry.val := by unfold radix at *; scalar_tac
    have append := extend out1.val (j.val+x.val.length) i4 (by scalar_tac)
    simp [s_post, i3_post, j1_post, i1_post] at res_post res_post1 carry_post1
    refine ⟨by scalar_tac, ?_⟩
    rw [res_post1, Nat.add_right_comm j.val 1, append, cast, carry_post1, peel y.val j.val lt]
    ring
  · rename_i stop
    have eq : j.val = y.val.length := by scalar_tac
    simp [low, eq, value, Nat.add_comm y.val.length, ← hl]
termination_by y.length - j.val
decreasing_by scalar_decr_tac

theorem zeros (n : Nat) : value (List.replicate n 0#u32) = 0 := by
  induction n with
  | zero => rfl
  | succ n h => simp [List.replicate_succ, value, h]

theorem multiply_spec (out x y : Slice U32) :
    multiply out x y ⦃ ok res =>
      if out.length = x.length + y.length then
        ok = true ∧ res.length = out.length ∧ value res.val = value x.val * value y.val
      else ok = false ∧ res = out ⦄ := by
  unfold multiply
  step*
  have size : out.length = x.length + y.length := by scalar_tac
  rw [ite_eq_left size]
  refine ⟨by scalar_tac, ?_⟩
  simpa [low, out1_post1, List.take_replicate, zeros] using out2_post1
#print axioms multiply_spec
end Trial
