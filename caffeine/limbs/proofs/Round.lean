import Probe.Funs
import Arithmetic
open Aeneas Aeneas.Std Result
open Caffeine.Arithmetic
namespace Trial
private theorem wide_product (x y : I32) :
    -4611686018427387904 ≤ x.val * y.val ∧ x.val * y.val ≤ 4611686018427387904 := by
  have a : -2147483648 ≤ x.val := by scalar_tac
  have b : x.val ≤ 2147483648 := by scalar_tac
  have c : -2147483648 ≤ y.val := by scalar_tac
  have e : y.val ≤ 2147483648 := by scalar_tac
  constructor <;> nlinarith

theorem exact_check (a b c bound d q r : I32) :
    replay_probe.round.round a b c bound d q r ⦃ yes =>
      yes = true ↔ 0 < d.val ∧ 0 ≤ r.val ∧ r.val < d.val ∧
        d.val * c.val = a.val ∧ d.val * q.val + r.val = b.val ∧ q.val ≤ bound.val ⦄ := by
  unfold replay_probe.round.round
  step*
  all_goals
    have h₁ := wide_product d c
    have h₂ := wide_product d q
    scalar_tac
#print axioms exact_check

-- The indeterminate x ranges over mathematical integers, even when the
-- certificate fields and the intermediate products use machine integers.
theorem round_sound (a b c bound d q r : I32) :
    replay_probe.round.round a b c bound d q r ⦃ yes =>
      yes = true → ∀ x : Int, 0 ≤ a.val * x + b.val → 0 ≤ c.val * x + bound.val ⦄ := by
  apply WP.spec_mono
  · exact exact_check a b c bound d q r
  intro yes h accepted x premise
  obtain ⟨pos, lo, hi, scaled, constant, weak⟩ := h.mp accepted
  let v : Valuation := fun _ => x
  let p := (Polynomial.atom 0).scale c.val
  have value : p.eval v = c.val * x := by
    simp only [p, v, Polynomial.eval_scale, Polynomial.eval_atom]
  have source : (Row.nonnegative ((p.scale d.val).add (Polynomial.constant b.val))).holds v := by
    simp only [Row.holds]
    rw [Polynomial.eval_add, Polynomial.eval_scale, value, ← Int.mul_assoc,
        scaled, Polynomial.eval_constant]
    exact premise
  have result := round_residual v pos rfl source
  have floor : b.val / d.val = q.val := by
    rw [← constant, Int.add_comm, Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos),
        Int.ediv_eq_zero_of_lt lo hi, Int.zero_add]
  simp only [Row.holds] at result
  rw [Polynomial.eval_add, value, Polynomial.eval_constant, floor] at result
  exact Int.le_trans result (Int.add_le_add_left weak _)

#print axioms round_sound
end Trial
