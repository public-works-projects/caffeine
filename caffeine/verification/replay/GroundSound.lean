import GroundInspect

namespace Caffeine.GroundReplay
open Aeneas Aeneas.Std Result
open caffeine_kernel.core.ground.search

-- [DavisEtAl1962], Rule I. A partial assignment consists of per-id
-- Boolean choices. A clause is satisfied when one signed occurrence holds.
def Extends (a : List (Option Bool)) (valuation : Nat → Bool) : Prop :=
  ∀ id value, a[id]? = some (some value) → valuation id = value

def Holds (valuation : Nat → Bool) (lit : Lit) : Prop :=
  valuation lit.1.val = lit.2

def Satisfies (valuation : Nat → Bool) (clause : List Lit) : Prop :=
  ∃ lit ∈ clause, Holds valuation lit

def Unassigned (a : List (Option Bool)) (lit : Lit) : Prop :=
  a[lit.1.val]? = some none

def Evidence (a : List (Option Bool)) (clause : List Lit) (result : Clause) : Prop :=
  match result with
  | .Conflict => ∀ m, Extends a m → ¬ Satisfies m clause
  | .Unit lit => lit ∈ clause ∧ Unassigned a lit ∧
      ∀ m, Extends a m → Satisfies m clause → Holds m lit
  | .NoAction => True

private theorem add_falsified (a : List (Option Bool)) (pending : Option Lit)
    (lit : Lit) (tail : List Lit) (result : Clause)
    (never : ∀ m, Extends a m → ¬ Holds m lit)
    (prior : Evidence a (pending.toList ++ tail) result) :
    Evidence a (pending.toList ++ lit :: tail) result := by
  have shrink (m : Nat → Bool) (extends' : Extends a m)
      (sat : Satisfies m (pending.toList ++ lit :: tail)) :
      Satisfies m (pending.toList ++ tail) := by
    obtain ⟨found, member, holds⟩ := sat
    simp only [List.mem_append, List.mem_cons] at member
    rcases member with saved | same | rest
    · exact ⟨found, List.mem_append_left _ saved, holds⟩
    · exact False.elim (never m extends' (same ▸ holds))
    · exact ⟨found, List.mem_append_right _ rest, holds⟩
  cases result with
  | Conflict =>
    exact fun m extends' sat => prior m extends' (shrink m extends' sat)
  | Unit result =>
    refine ⟨?_, prior.2.1, fun m extends' sat => prior.2.2 m extends' (shrink m extends' sat)⟩
    rcases List.mem_append.mp prior.1 with saved | rest
    · exact List.mem_append_left _ saved
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ rest)
  | NoAction => trivial

theorem classify_sound (a : List (Option Bool)) (ls : List Lit) (pending : Option Lit)
    (unassigned : ∀ lit, pending = some lit → Unassigned a lit) :
    Evidence a (pending.toList ++ ls) (classify a ls pending) := by
  induction ls generalizing pending with
  | nil =>
    cases pending with
    | none =>
      simp [classify, finish, Evidence, Satisfies]
    | some lit =>
      refine ⟨by simp, unassigned lit rfl, ?_⟩
      intro m _ sat
      simpa [Satisfies] using sat
  | cons lit tail ih =>
    cases read : a[lit.1.val]? with
    | none => simp [classify, read, Evidence]
    | some slot =>
      cases slot with
      | none =>
        cases pending with
        | none =>
          simpa [classify, read] using
            ih (some lit) (by intro l eq; cases eq; exact read)
        | some saved => simp [classify, read, Evidence]
      | some value =>
        by_cases same : value = lit.2
        · simp [classify, read, same, Evidence]
        · simp only [classify, read, ite_eq_right same]
          apply add_falsified a pending lit tail _ _ (ih pending unassigned)
          intro m extends' holds
          exact same ((extends' lit.1.val value read).symm.trans holds)

theorem inspect_sound (clause : Slice Lit) (a : Slice (Option Bool))
    (valid : Indexed a.val clause.val) :
    inspect clause a ⦃ result => Evidence a.val clause.val result ⦄ := by
  apply Aeneas.Std.WP.spec_mono (inspect_refines clause a valid)
  intro result eq
  subst result
  simpa using classify_sound a.val clause.val none (by simp)

#print axioms classify_sound
#print axioms inspect_sound

end Caffeine.GroundReplay
