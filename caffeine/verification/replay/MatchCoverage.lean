import Kernel.Funs

namespace Caffeine.MatchCoverage

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open caffeine_kernel.replay.close.guards.matching.coverage

/-- Duplicate slot claims are rejected without changing the seen table. A new
    claim writes exactly its own slot. -/
theorem claim_refines (seen : Slice Bool) (i : Usize) (bound : i.val < seen.length) :
    claim seen i ⦃ out =>
      out = if seen.val[i.val]? = some true
            then (false, seen)
            else (true, seen.set i true) ⦄ := by
  unfold claim
  step as ⟨prior, read⟩
  have read' : seen.val[i.val]? = some prior := by
    rw [List.getElem?_eq_getElem bound, read]
  cases prior with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, read', Option.some.injEq]
    step as ⟨out, updated⟩
    exact updated
  | true =>
    simp [read']

/-- The returned index skips only seen slots, and is either the first unset
    slot in the suffix or the end. -/
def FirstMissing (seen : List Bool) (start result : Nat) : Prop :=
  start ≤ result ∧ result ≤ seen.length ∧
    (∀ j, start ≤ j → j < result → seen[j]? = some true) ∧
    (result < seen.length → seen[result]? = some false)

@[step]
private theorem first_missing_loop_refines (seen : Slice Bool) (i : Usize)
    (bound : i.val ≤ seen.length) :
    first_missing_loop seen i ⦃ result => FirstMissing seen.val i.val result.val ⦄ := by
  unfold first_missing_loop
  simp only [Slice.len]
  split
  · rename_i more
    have hi : i.val < seen.length := by scalar_tac
    step as ⟨prior, read⟩
    have read' : seen.val[i.val]? = some prior := by
      rw [List.getElem?_eq_getElem hi, read]
    cases prior with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have sentinel : FirstMissing seen.val i.val i.val :=
        ⟨Nat.le_refl _, bound, fun j lower upper => False.elim (Nat.not_lt_of_ge lower upper),
          fun _ => read'⟩
      simpa using sentinel
    | true =>
      simp only [↓reduceIte]
      step as ⟨next, next_eq⟩
      have next_bound : next.val ≤ seen.length := by scalar_tac
      apply spec_mono (first_missing_loop_refines seen next next_bound)
      intro result tail
      have tail_start := tail.1
      refine ⟨by omega, tail.2.1, ?_, tail.2.2.2⟩
      intro j lower upper
      by_cases same : j = i.val
      · simpa [same] using read'
      · exact tail.2.2.1 j (by omega) upper
  · have done : i.val = seen.length := by scalar_tac
    have sentinel : FirstMissing seen.val i.val i.val :=
      ⟨Nat.le_refl _, bound, fun j lower upper => False.elim (Nat.not_lt_of_ge lower upper),
        fun more => False.elim (Nat.not_lt_of_ge done.ge more)⟩
    simpa using sentinel
termination_by seen.length - i.val
decreasing_by scalar_decr_tac

theorem first_missing_refines (seen : Slice Bool) :
    first_missing seen ⦃ result => FirstMissing seen.val 0 result.val ⦄ := by
  unfold first_missing
  simpa using first_missing_loop_refines seen (0#usize) (by scalar_tac)

def Tracks (seen : List Bool) (claims : List Nat) : Prop :=
  claims.Nodup ∧ ∀ j, seen[j]? = some true ↔ j ∈ claims

theorem claim_extends (seen after : Slice Bool) (i : Usize) (claims : List Nat)
    (bound : i.val < seen.length) (tracked : Tracks seen.val claims)
    (accepted : claim seen i = ok (true, after)) :
    after.length = seen.length ∧ Tracks after.val (i.val :: claims) := by
  have model := claim_refines seen i bound
  rw [accepted] at model
  have result : (true, after) = if seen.val[i.val]? = some true
      then (false, seen) else (true, seen.set i true) := by simpa using model
  have vacant : seen.val[i.val]? ≠ some true := by
    intro prior
    simp [prior] at result
  have updated : after = seen.set i true := by simpa [vacant] using result
  subst after
  simp only [Slice.length, Slice.set_val_eq, List.length_set]
  refine ⟨True.intro, List.nodup_cons.mpr ⟨?_, tracked.1⟩, ?_⟩
  · exact fun previous => vacant ((tracked.2 i.val).2 previous)
  · intro j
    by_cases same : i.val = j
    · subst j
      simp [List.getElem?_set_self (a := true) bound]
    · rw [List.getElem?_set_ne same, tracked.2]
      simp [Ne.symm same]

/-- The caller adds a slot only after a successful extracted claim. Slots
    are accumulated in reverse source order, which preserves occurrences. -/
inductive ClaimTrace : Slice Bool → List Nat → Slice Bool → Prop
  | start (seen : Slice Bool) : ClaimTrace seen [] seen
  | next {initial seen after : Slice Bool} {claims : List Nat}
      (prior : ClaimTrace initial claims seen)
      (slot : Usize) (bound : slot.val < seen.length)
      (accepted : claim seen slot = ok (true, after)) :
      ClaimTrace initial (slot.val :: claims) after

private theorem trace_tracks {initial seen : Slice Bool} {claims : List Nat}
    (trace : ClaimTrace initial claims seen) (empty : Tracks initial.val []) :
    seen.length = initial.length ∧ Tracks seen.val claims := by
  induction trace with
  | start => exact ⟨rfl, empty⟩
  | next _ slot bound accepted ih =>
    have extended := claim_extends _ _ slot _ bound ih.2 accepted
    exact ⟨extended.1.trans ih.1, extended.2⟩

theorem complete_slots {initial seen : Slice Bool} {claims : List Nat}
    (trace : ClaimTrace initial claims seen)
    (initialized : initial.val = List.replicate initial.length false)
    (result : Usize) (scanned : first_missing seen = ok result)
    (complete : result.val = seen.length) :
    claims.Nodup ∧ (∀ j, j ∈ claims ↔ j < initial.length) := by
  have empty : Tracks initial.val [] := by
    refine ⟨List.nodup_nil, ?_⟩
    intro j
    rw [initialized]
    by_cases bound : j < initial.length <;> simp [bound]
  obtain ⟨size, tracked⟩ := trace_tracks trace empty
  have model := first_missing_refines seen
  rw [scanned] at model
  have exact_scan : FirstMissing seen.val 0 result.val := by simpa using model
  refine ⟨tracked.1, fun j => ⟨?_, ?_⟩⟩
  · intro claimed
    have marked := (tracked.2 j).2 claimed
    exact (List.getElem?_eq_some_iff.mp marked).choose.trans_eq size
  · intro bound
    have marked := exact_scan.2.2.1 j (Nat.zero_le _) (by simpa [complete, size] using bound)
    exact (tracked.2 j).1 marked

#print axioms claim_refines
#print axioms first_missing_refines
#print axioms claim_extends
#print axioms complete_slots

end Caffeine.MatchCoverage
