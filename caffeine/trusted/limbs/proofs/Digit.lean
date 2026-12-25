import Magnitude
import Estimate
import Bring
import Reduce

open Aeneas Aeneas.Std Result replay_probe
namespace Trial
set_option maxHeartbeats 1200000

-- Proof-only upper bound on remaining multiply-subtract passes. Once n is
-- zero, r < d. Each pass removes over one quarter of r and lowers n.
private def fitsSteps (r d n : Nat) : Prop := r * 3 ^ n < d * 4 ^ n

open Classical in
noncomputable def passes (r d : Nat) :=
  if h : ∃ n, fitsSteps r d n then Nat.find h else 0

private theorem initial (r d : Nat) (small : r < d * radix) :
    fitsSteps r d (3 * U32.numBits) := by
  have factor : radix * 3 ^ (3 * U32.numBits) ≤ 4 ^ (3 * U32.numBits) := by norm_num [radix, U32.numBits]
  have less := Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < 3 ^ (3 * U32.numBits))
  rw [Nat.mul_assoc] at less
  exact lt_of_lt_of_le less (Nat.mul_le_mul_left _ factor)

theorem passes_bound (r d : Nat) (small : r < d * radix) :
    passes r d ≤ 3 * U32.numBits := by
  classical
  have h : ∃ n, fitsSteps r d n := ⟨_, initial r d small⟩
  unfold passes
  rw [dite_eq_left h]
  exact Nat.find_min' h (initial r d small)

private theorem fewer (r d next : Nat) (small : r < d * radix)
    (active : d ≤ r) (progress : 4 * next < 3 * r) :
    passes next d < passes r d := by
  classical
  have h : ∃ n, fitsSteps r d n := ⟨_, initial r d small⟩
  have least : fitsSteps r d (Nat.find h) := Nat.find_spec h
  unfold passes
  rw [dite_eq_left h]
  cases eq : Nat.find h with
  | zero =>
    simp [fitsSteps, eq] at least
    omega
  | succ n =>
    have less : fitsSteps next d n := by
      unfold fitsSteps at *
      rw [eq, pow_succ, pow_succ] at least
      have mul := Nat.mul_lt_mul_of_pos_right progress (by positivity : 0 < 3 ^ n)
      linarith only [least, mul]
    have ok : ∃ k, fitsSteps next d k := ⟨n, less⟩
    rw [dite_eq_left ok]
    exact Nat.lt_succ_of_le (Nat.find_min' ok less)
#print axioms passes_bound

-- At entry the combined quotient digit and residual still represent
-- strictly less than one radix times the divisor. Every subtraction
-- preserves that sum and decreases the residual.
@[step]
theorem digit_loop_spec (r d : Slice U32) (used : Usize) (q : U32)
    (hl : r.length = d.length + 1) (pos : 0 < used.val) (bound : used.val ≤ d.length)
    (trimmed : value d.val < radix ^ used.val)
    (sig : radix ^ (used.val - 1) ≤ value d.val)
    (fit : q.val * value d.val + value r.val < value d.val * radix) :
    euclidean.digit_loop r d used q ⦃ digit out =>
      out.length = r.length ∧ value out.val < value d.val ∧
      digit.val * value d.val + value out.val = q.val * value d.val + value r.val ⦄ := by
  unfold euclidean.digit_loop
  step*
  · have small : q.val + part.val < radix := by
      apply Nat.lt_of_mul_lt_mul_left (a := value d.val)
      rw [Nat.mul_add, Nat.mul_comm (value d.val) q.val]
      omega
    unfold radix at small
    scalar_tac
  · rw [q1_post, Nat.add_mul, Nat.mul_comm part.val]
    omega
termination_by passes (value r.val) (value d.val)
decreasing_by
  apply fewer
  · omega
  · exact b_post.mp (by assumption)
  · omega

@[step]
theorem digit_spec (r d : Slice U32) (used : Usize) (word : U32)
    (hl : r.length = d.length + 1) (pos : 0 < used.val) (bound : used.val ≤ d.length)
    (trimmed : value d.val < radix ^ used.val)
    (sig : radix ^ (used.val - 1) ≤ value d.val)
    (hr : value r.val < value d.val) :
    euclidean.digit r d used word ⦃ digit out =>
      out.length = r.length ∧ value out.val < value d.val ∧
      digit.val * value d.val + value out.val = value r.val * radix + word.val ⦄ := by
  have fit : value r.val * radix + word.val < value d.val * radix := by
    unfold radix
    scalar_tac
  have room : value r.val * radix + word.val < radix ^ r.length := by
    rw [hl, pow_succ]
    exact fit.trans_le (Nat.mul_le_mul_right _ (value_bound d.val).le)
  unfold euclidean.digit
  step*
end Trial
