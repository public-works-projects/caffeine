import GroundSound

namespace Caffeine.GroundReplay
open Aeneas Aeneas.Std Result
open caffeine_kernel.core.ground.search

private theorem unset_index {a : List (Option Bool)} {l : Lit}
    (unset : Unassigned a l) : l.1.val < a.length :=
  (List.getElem?_eq_some_iff.mp unset).choose

theorem write_preserves_extensions (a : List (Option Bool)) (l : Lit)
    (unset : Unassigned a l) (m : Nat → Bool) :
    Extends (a.set l.1.val (some l.2)) m ↔ Extends a m ∧ Holds m l := by
  have bound := unset_index unset
  have updated := List.getElem?_set_self (a := some l.2) bound
  constructor
  · intro next
    refine ⟨?_, next l.1.val l.2 updated⟩
    intro id value read
    by_cases which : l.1.val = id
    · subst id
      rw [unset] at read
      cases Option.some.inj read
    · exact next id value ((List.getElem?_set_ne which).trans read)
  · rintro ⟨prior, holds⟩ id value read
    by_cases which : l.1.val = id
    · subst id
      rw [updated] at read
      exact (show m l.1.val = l.2 from holds).trans (Option.some.inj (Option.some.inj read))
    · exact prior id value ((List.getElem?_set_ne which).symm.trans read)

theorem assign_inspected_unit (clause : Slice Lit) (a : Slice (Option Bool))
    (valid : Indexed a.val clause.val) (lit : Lit) (found : inspect clause a = ok (.Unit lit)) :
    assign_unit a lit ⦃ out => out.length = a.length ∧
      ∀ m, Satisfies m clause.val → (Extends out.val m ↔ Extends a.val m) ⦄ := by
  have evidence := inspect_sound clause a valid
  rw [found] at evidence
  have sound : Evidence a.val clause.val (.Unit lit) := by simpa using evidence
  obtain ⟨_, unset, forced⟩ := sound
  have bound := unset_index unset
  cases lit with
  | mk id sign =>
    unfold assign_unit
    have write := Slice.update_spec a id (some sign) bound
    apply Aeneas.Std.WP.spec_mono write
    intro out after
    subst out
    simp only [Slice.length, Slice.set_val_eq, List.length_set]
    refine ⟨True.intro, fun m sat => ?_⟩
    rw [write_preserves_extensions a.val (id, sign) unset]
    exact ⟨And.left, fun prior => ⟨prior, forced m prior sat⟩⟩

#print axioms write_preserves_extensions
#print axioms assign_inspected_unit

end Caffeine.GroundReplay
