import Splice
import Insert
import Remove
open Aeneas Aeneas.Std Result ordered
namespace Trial
variable {V : Type} {N : Usize}
set_option maxHeartbeats 800000

-- The model binds arbitrary values. There is no reserved key or payload.
def Binds (m : Map V N) (k : U32) := ∃ v, (k, v) ∈ entries m

-- A full map can still replace a value. On a failed insertion even the
-- storage outside the live prefix is preserved.
theorem insert_spec (c : core.marker.Copy V) (m : Map V N) (k : U32) (v : V) (h : Valid m) :
    Map.insert c m k v ⦃ ok out =>
      Valid out ∧
      (ok = false ↔ ¬ Binds m k ∧ m.len = N) ∧
      (ok = false → out = m) ∧
      (ok = true → ∀ p, p ∈ entries out ↔
        p = (k,v) ∨ (p.1 ≠ k ∧ p ∈ entries m)) ⦄ := by
  apply WP.spec_mono
  · exact insert_raw c m k v h
  rintro ⟨ok, out⟩ raw
  simp only [WP.uncurry'] at *
  obtain ⟨i, b, loc, raw⟩ := raw
  have eq : (¬ Binds m k) ↔ b = false := by simp [Binds, ← present loc]
  rw [eq]
  split at raw
  · rename_i failed
    obtain ⟨rfl,rfl⟩ := raw
    simp [h, failed]
  · rename_i room
    obtain ⟨rfl, bound, vals⟩ := raw
    have valid : Valid out := ⟨bound, vals.symm ▸ sorted_put loc h.sorted v⟩
    simp only [valid, Bool.true_eq_false, room, iff_self, true_and, false_implies, true_implies]
    intro p
    rw [vals, put_mem loc]

theorem remove_spec (c : core.marker.Copy V) (m : Map V N) (k : U32) (h : Valid m) :
    Map.remove c m k ⦃ ok out =>
      Valid out ∧ (ok = true ↔ Binds m k) ∧ (ok = false → out = m) ∧
      ∀ p, p ∈ entries out ↔ p.1 ≠ k ∧ p ∈ entries m ⦄ := by
  apply WP.spec_mono
  · exact remove_raw c m k h
  rintro ⟨ok, out⟩ raw
  simp only [WP.uncurry'] at *
  obtain ⟨i, b, loc, raw⟩ := raw
  have eq := present loc
  change b = true ↔ Binds m k at eq
  rw [← eq]
  split at raw
  · rename_i hit
    obtain ⟨rfl, bound, vals⟩ := raw
    subst b
    exact ⟨⟨bound, by rw [vals]; exact sorted_cut loc h.sorted⟩,
      by simp, by simp, fun p => by rw [vals]; exact cut_mem loc p⟩
  · rename_i miss
    obtain ⟨rfl,rfl⟩ := raw
    refine ⟨h, by simp [miss], fun _ => rfl, ?_⟩
    rintro ⟨j,v⟩
    constructor
    · intro mem
      refine ⟨?_, mem⟩
      intro same
      change j = k at same
      subst j
      exact miss (eq.mpr ⟨v,mem⟩)
    · exact And.right
end Trial
