import Merge
import Union
open Aeneas Aeneas.Std Result ordered
namespace Trial
variable {V : Type} {N : Usize}
set_option maxHeartbeats 800000

-- Exact capacity is measured on the union, counting a shared key once.
-- When both operands bind a key, the right operand supplies its payload.
theorem merge_spec (c : core.marker.Copy V) (x y : Map V N) (filler : V)
    (hx : Valid x) (hy : Valid y) :
    Map.merge c x y filler ⦃ result =>
      let zs := unite (entries x) (entries y)
      (result = none ↔ N.val < zs.length) ∧
      ∀ m, result = some m →
        Valid m ∧ entries m = zs ∧
        ∀ k, lookup k (entries m) = prefer (lookup k (entries y)) (lookup k (entries x)) ⦄ := by
  apply WP.spec_mono
  · exact merge_raw c x y filler hx hy
  intro result raw
  dsimp only at *
  split at raw
  · rename_i fits
    obtain ⟨out, rfl, bound, eq⟩ := raw
    refine ⟨iff_of_false (by simp) (by omega), ?_⟩
    intro m same
    cases same
    refine ⟨⟨bound, by rw [eq]; exact sorted_unite _ _ hx.sorted hy.sorted⟩, eq, ?_⟩
    intro k
    rw [eq]
    exact lookup_unite _ _ hx.sorted hy.sorted k
  · rename_i full
    subst result
    simp [Nat.lt_of_not_ge full]
end Trial
