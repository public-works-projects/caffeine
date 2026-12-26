import Euclidean
import Arithmetic

open Aeneas Aeneas.Std Result replay_probe
open Caffeine.Arithmetic
namespace Trial

-- AR-ROUND consumes the actual returned prefix, including its sign.
-- The caller still establishes the polynomial decomposition and premise.
theorem wide_round_sound (x : Slice U32) (negative : Bool) (d r : Slice U32)
    (width : r.length = d.length + 1) (positive : 0 < value d.val) :
    euclidean.div_rem x negative d false r ⦃ answer out _ =>
      ∃ sign n m, answer = some (sign, n, m) ∧
        ∀ (v : Valuation) (p : Polynomial),
          (Row.nonnegative ((p.scale (value d.val)).add
            (Polynomial.constant (signed negative (value x.val))))).holds v →
          (Row.nonnegative (p.add
            (Polynomial.constant (signed sign (value (out.val.take n.val)))))).holds v ⦄ := by
  apply WP.spec_mono
  · exact div_rem_spec x negative d false r
  intro result post
  rcases result with ⟨ans, out, rem⟩
  simp only [WP.uncurry'] at post ⊢
  rw [ite_eq_left ⟨width, positive⟩] at post
  obtain ⟨_, _, sign, n, m, answer, digits, _⟩ := post
  refine ⟨sign, n, m, answer, ?_⟩
  intro v p premise
  rw [digits.amount]
  exact round_residual v (by exact_mod_cast positive : (0 : Int) < value d.val) rfl premise

#print axioms wide_round_sound
end Trial
