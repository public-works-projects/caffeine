import Kernel.Funs

namespace Caffeine.GroundReplay
open Aeneas Aeneas.Std Result caffeine_kernel
open Aeneas.Std.WP
open caffeine_kernel.core.ground.search

abbrev Lit := caffeine_kernel.core.ground.Lit
abbrev Clause := caffeine_kernel.core.ground.search.Clause

def finish (unit : Option Lit) : Clause :=
  match unit with
  | none => .Conflict
  | some lit => .Unit lit

def classify (a : List (Option Bool)) (remaining : List Lit) (unit : Option Lit) : Clause :=
  match remaining with
  | [] => finish unit
  | lit :: tail =>
    match a[lit.1.val]? with
    | some (some value) =>
      if value = lit.2 then .NoAction else classify a tail unit
    | some none =>
      match unit with
      | none => classify a tail (some lit)
      | some _ => .NoAction
    | none => .NoAction

def Indexed (a : List (Option Bool)) (clause : List Lit) : Prop :=
  ∀ l ∈ clause, l.1.val < a.length

@[step]
private theorem inspect_loop_refines
    (clause : Slice Lit) (a : Slice (Option Bool)) (unit : Option Lit) (i : Usize)
    (valid : Indexed a.val clause.val) (i_bound : i.val ≤ clause.length) :
    inspect_loop clause a unit i ⦃ r => r = classify a.val (clause.val.drop i.val) unit ⦄ := by
  unfold inspect_loop
  simp only [Slice.len]
  split
  · rename_i more
    have hi : i.val < clause.val.length := by scalar_tac
    have lmem : clause.val[i.val] ∈ clause.val := List.getElem_mem hi
    have id_bound : clause.val[i.val].1.val < a.length := valid _ lmem
    step as ⟨lit, lit_eq⟩
    subst lit
    rw [← (show (clause.val[i.val].1, clause.val[i.val].2) = clause.val[i.val] from rfl)]
    step as ⟨value, value_eq⟩
    have peel : clause.val.drop i.val = clause.val[i.val] :: clause.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hi
    rw [peel]
    have read_eq : a.val[clause.val[i.val].1.val]? = some value := by
      rw [List.getElem?_eq_getElem id_bound, value_eq]
    simp only [classify, read_eq]
    split
    · cases unit with
      | none =>
        step as ⟨next, hn⟩
        change inspect_loop clause a (some clause.val[i.val]) next ⦃ r =>
          r = classify a.val (clause.val.drop (i.val + 1)) (some clause.val[i.val]) ⦄
        simpa [hn] using inspect_loop_refines clause a (some clause.val[i.val]) next valid (by scalar_tac)
      | some saved => simp
    · split
      · rename_i same
        simp [same]
      · rename_i disagree
        step as ⟨next, hn⟩
        simpa [hn, disagree] using inspect_loop_refines clause a unit next valid (by scalar_tac)
  · rename_i done
    have complete : i.val = clause.val.length := by scalar_tac
    cases unit <;> simp [classify, finish, complete]
termination_by clause.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem inspect_refines (clause : Slice Lit) (a : Slice (Option Bool))
    (valid : Indexed a.val clause.val) :
    inspect clause a ⦃ r => r = classify a.val clause.val none ⦄ := by
  unfold inspect
  simpa using inspect_loop_refines clause a none (0#usize) valid (by scalar_tac)

#print axioms inspect_refines

end Caffeine.GroundReplay
