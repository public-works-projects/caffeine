import Magnitude
import Digit

open Aeneas Aeneas.Std Result replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)
namespace Trial
set_option maxHeartbeats 1200000

-- The low i limbs of q are still input. The higher limbs already hold
-- quotient digits. Use addition on both sides to avoid truncated subtraction.
@[step]
theorem divide_loop_spec (q r d : Slice U32) (used i : Usize)
    (pos : 0 < used.val) (bound : used.val ≤ d.length)
    (trimmed : value d.val < radix ^ used.val) (sig : radix ^ (used.val - 1) ≤ value d.val)
    (hl : r.length = d.length + 1) (hr : value r.val < value d.val) (hi : i.val ≤ q.length) :
    euclidean.divide_loop q r d used i ⦃ out rem =>
      out.length = q.length ∧ rem.length = r.length ∧ value rem.val < value d.val ∧
      value out.val * value d.val + value rem.val + low q.val i.val * value d.val =
        value q.val * value d.val + radix ^ i.val * value r.val + low q.val i.val ⦄ := by
  unfold euclidean.divide_loop
  simp
  split
  · step*
    have lt : i1.val < q.val.length := by scalar_tac
    have old := replace q.val i1.val i3 lt
    have lowStep := extend q.val i1.val q.val[i1.val] lt
    rw [List.set_getElem_self] at lowStep
    simp [s_post] at out_post out_post3
    refine ⟨out_post, out_post1.trans i3_post, out_post2, ?_⟩
    have same : low (q.val.set i1.val i3) i1.val = low q.val i1.val := by
      simp only [low, List.take_set_of_le (Nat.le_refl i1.val)]
    rw [same] at out_post3
    have isucc : i.val = i1.val + 1 := by scalar_tac
    rw [isucc, lowStep, pow_succ]
    simp [i2_post] at i3_post2
    linarith only [out_post3, congrArg (· * value d.val) old, congrArg (radix ^ i1.val * ·) i3_post2]
  · have eq : i.val = 0 := by scalar_tac
    simp [eq, low, value, hr]
termination_by i.val
decreasing_by scalar_decr_tac

end Trial
