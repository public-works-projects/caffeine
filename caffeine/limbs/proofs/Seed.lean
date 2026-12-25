import Canonical
import Long

open Aeneas Aeneas.Std Result replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)
namespace Trial
set_option maxHeartbeats 1500000

-- The untouched prefix of the remainder is zero. Transfer one high
-- dividend digit at a time without changing the combined value.
@[step]
theorem seed_loop_spec (q r : Slice U32) (cut i : Usize)
    (hi : i.val ≤ q.length) (lo : cut.val ≤ i.val)
    (room : i.val - cut.val ≤ r.length)
    (hq : low q.val i.val = value q.val)
    (hr : low r.val (i.val - cut.val) = 0) :
    euclidean.seed_loop q r cut i ⦃ out rem =>
      out.length = q.length ∧ rem.length = r.length ∧ low out.val cut.val = value out.val ∧
      value out.val + radix ^ cut.val * value rem.val =
        value q.val + radix ^ cut.val * value r.val ⦄ := by
  unfold euclidean.seed_loop
  simp
  split
  · step*
    all_goals
      have lt : i1.val < q.val.length := by scalar_tac
      have space : i3.val < r.val.length := by scalar_tac
      have transfer := replace q.val i1.val 0#u32 lt
      simp at transfer
      have empty := extend r.val i3.val r.val[i3.val] space
      rw [List.set_getElem_self, show i3.val + 1 = i.val - cut.val by omega, hr] at empty
    · have prev := extend q.val i1.val q.val[i1.val] lt
      rw [List.set_getElem_self, show i1.val + 1 = i.val by omega, hq] at prev
      simp [s1_post]
      rw [low, List.take_set_of_le (Nat.le_refl _)]
      unfold low at prev
      omega
    · simp [s_post, ← i3_post, low, List.take_set_of_le (Nat.le_refl i3.val)]
      unfold low at empty
      omega
    · simp [s1_post, s_post, i2_post] at out_post out_post1 out_post3
      refine ⟨out_post, out_post1, out_post2, ?_⟩
      have old := replace r.val i3.val q.val[i1.val] space
      have zero : radix ^ i3.val * r.val[i3.val].val = 0 := by omega
      rw [zero, Nat.add_zero] at old
      rw [out_post3, old, Nat.mul_add, ← Nat.mul_assoc, ← pow_add,
        show cut.val + i3.val = i1.val by omega]
      omega
  · have eq : i.val = cut.val := by scalar_tac
    simpa [eq] using hq
termination_by i.val
decreasing_by scalar_decr_tac

@[step]
theorem seed_spec (q r : Slice U32) (cut : Usize)
    (hi : cut.val ≤ q.length) (room : q.length - cut.val ≤ r.length)
    (zero : r.val = List.replicate r.length 0#u32) :
    euclidean.seed q r cut ⦃ out rem =>
      out.length = q.length ∧ rem.length = r.length ∧ low out.val cut.val = value out.val ∧
      value out.val + radix ^ cut.val * value rem.val = value q.val ∧
      value rem.val < radix ^ (q.length - cut.val) ⦄ := by
  unfold euclidean.seed
  step*
  · simp [low]
  · rw [low, zero, List.take_replicate, zeros]
  · rw [zero, zeros, Nat.mul_zero, Nat.add_zero] at out_post3
    refine ⟨out_post, out_post1, out_post2, out_post3, ?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := radix ^ cut.val)
    rw [← pow_add, Nat.add_sub_of_le hi]
    have h : value q.val < radix ^ q.length := value_bound _
    omega

private theorem normalized_bound (d : Slice U32) (n : Nat) (pos : 0 < n)
    (bound : n ≤ d.length) (form : Canonical (d.val.take n) false)
    (pad : ∀ word ∈ d.val.drop n, word.val = 0) :
    radix ^ (n-1) ≤ value d.val := by
  have nonzero := (canonical_last _ _ _ pos bound).mp form
  have h := extend d.val (n-1) d.val[n-1] (by scalar_tac)
  rw [List.set_getElem_self, Nat.sub_add_cancel pos, low, value_prefix _ _ pad] at h
  have le := Nat.le_mul_of_pos_right (radix ^ (n-1)) (Nat.pos_of_ne_zero nonzero)
  omega

@[step]
theorem divide_spec (q r d : Slice U32) (n : Usize)
    (hl : r.length = d.length + 1) (pos : 0 < n.val) (bound : n.val ≤ d.length)
    (form : Canonical (d.val.take n.val) false)
    (pad : ∀ word ∈ d.val.drop n.val, word.val = 0) :
    euclidean.divide q r d n ⦃ out rem =>
      out.length = q.length ∧ rem.length = r.length ∧ value rem.val < value d.val ∧
      value out.val * value d.val + value rem.val = value q.val ⦄ := by
  have le := normalized_bound d n.val pos bound form pad
  have trimmed : value d.val < radix ^ n.val := by
    have h := value_bound (d.val.take n.val)
    rwa [List.length_take, Nat.min_eq_left bound, value_prefix _ _ pad] at h
  have first (one : n = 1#usize) : value d.val = d.val[0].val := by
    have h := extend d.val 0 d.val[0] (by scalar_tac)
    rw [List.set_getElem_self, show 0 + 1 = n.val by scalar_tac, low, value_prefix _ _ pad] at h
    simpa [low, value] using h
  unfold euclidean.divide
  step*
  · have h := first (by assumption)
    have rem : value r2.val = i1.val := by
      simp [r2_post, r1_post1, hl, List.replicate_succ, value, zeros]
    rw [← i_post] at h
    exact ⟨i1_post, by scalar_tac, by rwa [rem, h], by rwa [rem, h]⟩
  · split <;> step*
    · have len : q.len.val = q.length := by simp
      omega
    all_goals
      apply q1_post4.trans_le
      apply le_trans _ le
      apply Nat.pow_le_pow_right (by decide)
      simp at *
      omega
end Trial
