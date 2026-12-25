import Multi

open Aeneas Aeneas.Std Result replay_probe
namespace Trial

-- The written prefix keeps its value. The incoming word and shifted,
-- unprocessed suffix fill the positions from i onward.
private def pending (r : List U32) (word : U32) (i : Nat) : Nat :=
  low r i + radix ^ i * (word.val + radix * value (r.drop i))

private theorem pending_step (r : List U32) (word : U32) (i : Nat) (lt : i < r.length) :
    pending (r.set i word) r[i] (i + 1) = pending r word i := by
  unfold pending
  rw [extend r i word lt, List.drop_set_of_lt (by omega), peel r i lt, pow_succ]
  ring

private theorem pending_done (r : List U32) (word : U32)
    (fits : pending r word r.length < radix ^ r.length) :
    value r = pending r word r.length := by
  simp [pending, low, value] at fits ⊢
  by_contra h
  have nz : 0 < word.val := by
    by_contra eq
    simp [show word.val = 0 by omega] at h
  have bound := Nat.le_mul_of_pos_right (radix ^ r.length) nz
  omega

@[step]
private theorem bring_loop_spec (r : Slice U32) (word : U32) (i : Usize)
    (hi : i.val ≤ r.length) (fits : pending r.val word i.val < radix ^ r.length) :
    bring.bring_loop r word i ⦃ out =>
      out.length = r.length ∧ value out.val = pending r.val word i.val ⦄ := by
  unfold bring.bring_loop
  simp
  split
  · rename_i lt
    step as ⟨next, back, indexed, update⟩
    let s := back word
    have updated : s = r.set i word := by simp [s, update]
    step as ⟨i2, next_index⟩
    have length : s.length = r.length := by simp [updated]
    have same : pending s.val next i2.val = pending r.val word i.val := by
      simpa [updated, indexed, next_index] using pending_step r.val word i.val lt
    have inside : i2.val ≤ s.length := by rw [next_index, length]; exact lt
    have capacity : pending s.val next i2.val < radix ^ s.length := by
      rwa [same, length]
    step with (bring_loop_spec s next i2 inside capacity) as ⟨out, len, eq⟩
    exact ⟨len.trans length, eq.trans same⟩
  · rename_i stop
    have end_index : i.val = r.length := by scalar_tac
    simp only [end_index] at fits ⊢
    simp [pending_done r.val word fits]
termination_by r.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem bring_spec (r : Slice U32) (word : U32)
    (fits : value r.val * radix + word.val < radix ^ r.length) :
    bring.bring r word ⦃ out =>
      out.length = r.length ∧ value out.val = value r.val * radix + word.val ⦄ := by
  have initial : pending r.val word 0 = value r.val * radix + word.val := by
    simp [pending, low, value]
    ring
  have capacity : pending r.val word (0#usize).val < radix ^ r.length := by
    simpa [initial] using fits
  unfold bring.bring
  simpa [initial] using bring_loop_spec r word 0#usize (by simp) capacity

#print axioms bring_spec
end Trial
