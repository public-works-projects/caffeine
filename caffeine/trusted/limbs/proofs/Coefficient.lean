import Probe.Funs

open Aeneas Aeneas.Std Result replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial
set_option maxHeartbeats 750000

abbrev CoefficientEntry := U32 × I32

def ValidCoefficients (entries : List CoefficientEntry) : Prop :=
  (entries.Pairwise (fun a b => a.1.val < b.1.val)) ∧
    ∀ entry ∈ entries, entry.2 ≠ 0#i32

private def firstOr (key : U32) (fallback : I32) : List CoefficientEntry → I32
  | [] => fallback
  | (k, c) :: tail => if k = key then c else firstOr key fallback tail

def coefficientValue (key : U32) (entries : List CoefficientEntry) : I32 :=
  firstOr key 0#i32 entries

private def previousKey (entries : List CoefficientEntry) (i : Nat) : Option U32 :=
  if i = 0 then none else (entries[i - 1]?).map Prod.fst

private def badOrder (previous : Option U32) (key : U32) : Bool :=
  match previous with
  | none => false
  | some prev => decide (key.val ≤ prev.val)

private def scan (key : U32) (previous : Option U32) (found : I32) :
    List CoefficientEntry → Option I32
  | [] => some found
  | (k, c) :: tail =>
    if c = 0#i32 then none
    else if badOrder previous k then none
    else scan key (some k) (if k = key then c else found) tail

private theorem previous_next (entries : List CoefficientEntry) (i : Nat)
    (h : i < entries.length) :
    previousKey entries (i+1) = some entries[i].1 := by
  simp [previousKey, List.getElem?_eq_getElem h]

-- The loop validates the whole suffix regardless of whether it previously
-- encountered the requested key. Its state is the last collected value.
@[step]
private theorem coefficient_loop_spec (sorted : Slice CoefficientEntry) (key : U32)
    (i : Usize) (found : I32) (hi : i.val ≤ sorted.length) :
    coefficient_loop sorted key i found ⦃ result =>
      result = scan key (previousKey sorted.val i.val) found (sorted.val.drop i.val) ⦄ := by
  unfold coefficient_loop
  simp
  split
  · rename_i lt
    step as ⟨entry, readEntry⟩
    obtain ⟨k, c⟩ := entry
    have rest : sorted.val.drop i.val = (k, c) :: sorted.val.drop (i.val+1) := by
      rw [List.drop_eq_getElem_cons lt, ← readEntry]
    have following : previousKey sorted.val (i.val+1) = some k := by
      rw [previous_next sorted.val i.val lt, ← readEntry]
    by_cases zero : c = 0#i32
    · simp [rest, scan, zero]
    · simp [zero]
      split
      · rename_i pos
        step as ⟨j, j_eq, j_pos⟩
        step
        have prev : previousKey sorted.val i.val = some i3 := by
          have index : i.val - 1 < sorted.val.length := by omega
          have same : sorted.val[i.val - 1].1 = i3 := by
            simpa [j_eq] using (congrArg Prod.fst i3_post).symm
          simp [previousKey, Nat.ne_of_gt pos, List.getElem?_eq_getElem index, same]
        split
        · rename_i unordered
          simp [rest, scan, zero, prev, badOrder, unordered]
        · rename_i increasing
          have order : badOrder (previousKey sorted.val i.val) k = false := by
            simp [prev, badOrder, increasing]
          by_cases hit : k = key <;> simp [hit]
          all_goals
            step as ⟨next, next_eq⟩
            step as ⟨result, result_eq⟩
            simp [rest, scan, zero, order]
            simp [result_eq, next_eq, following, hit]
      · rename_i start
        have idx : i.val = 0 := by omega
        have order : badOrder (previousKey sorted.val i.val) k = false := by
          simp [idx, previousKey, badOrder]
        by_cases hit : k = key <;> simp [hit]
        all_goals
          step as ⟨next, next_eq⟩
          step as ⟨result, result_eq⟩
          simp [rest, scan, zero, order]
          simp [result_eq, next_eq, following, hit]
  · rename_i stop
    have eq : i.val = sorted.val.length := by scalar_tac
    simp [eq, scan]
termination_by sorted.length - i.val
decreasing_by all_goals scalar_decr_tac

private def validAfter (previous : Option U32) : List CoefficientEntry → Prop
  | [] => True
  | (k, c) :: tail => c ≠ 0#i32 ∧ badOrder previous k = false ∧ validAfter (some k) tail

-- Strict order on adjacent keys gives strict order with all later keys.
private theorem validAbove (previous : U32) (rows : List CoefficientEntry)
    (v : validAfter (some previous) rows) : ∀ row ∈ rows, previous.val < row.1.val := by
  induction rows generalizing previous with
  | nil => simp
  | cons entry tail ih =>
    obtain ⟨k, c⟩ := entry
    have head : previous.val < k.val := by
      simpa [badOrder] using v.2.1
    intro row member
    rcases List.mem_cons.mp member with equal | inTail
    · simpa [equal] using head
    · exact head.trans (ih k v.2.2 row inTail)

private theorem validOfAfter (rows : List CoefficientEntry) (previous : Option U32)
    (v : validAfter previous rows) : ValidCoefficients rows := by
  induction rows generalizing previous with
  | nil => simp [ValidCoefficients]
  | cons entry tail ih =>
    obtain ⟨k, c⟩ := entry
    have sub := ih (some k) v.2.2
    refine ⟨List.pairwise_cons.mpr ⟨validAbove k tail v.2.2, sub.1⟩, ?_⟩
    intro row member
    rcases List.mem_cons.mp member with equal | inTail
    · simpa [equal] using v.1
    · exact sub.2 row inTail

private theorem afterOfValid (rows : List CoefficientEntry) (previous : Option U32)
    (v : ValidCoefficients rows)
    (lower : ∀ p, previous = some p → ∀ entry ∈ rows, p.val < entry.1.val) :
    validAfter previous rows := by
  induction rows generalizing previous with
  | nil => exact True.intro
  | cons entry tail ih =>
    obtain ⟨k, c⟩ := entry
    obtain ⟨above, ordered⟩ := List.pairwise_cons.mp v.1
    refine ⟨v.2 (k, c) (by simp), ?_, ?_⟩
    · cases previous with
      | none => rfl
      | some p =>
        have lt : p.val < k.val := lower p rfl (k, c) (by simp)
        simpa [badOrder] using lt
    · apply ih (some k) ⟨ordered, fun e he => v.2 e (List.mem_cons_of_mem _ he)⟩
      intro p eq
      cases eq
      exact above

private theorem firstOr_miss (key : U32) (value : I32) (rows : List CoefficientEntry)
    (different : ∀ entry ∈ rows, entry.1 ≠ key) : firstOr key value rows = value := by
  induction rows with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨k, c⟩ := entry
    have head := different (k, c) (by simp)
    have rest := ih (fun e he => different e (List.mem_cons_of_mem _ he))
    simpa [firstOr, head] using rest

private theorem scan_spec (key : U32) (previous : Option U32) (found : I32)
    (rows : List CoefficientEntry) :
    ((scan key previous found rows).isSome = true ↔ validAfter previous rows) ∧
    (validAfter previous rows → scan key previous found rows = some (firstOr key found rows)) := by
  induction rows generalizing previous found with
  | nil => simp [scan, validAfter, firstOr]
  | cons item tail ih =>
    obtain ⟨k, c⟩ := item
    by_cases zero : c = 0#i32
    · simp [scan, validAfter, zero]
    by_cases order : badOrder previous k = false
    · have successor := ih (some k) (if k = key then c else found)
      simp [scan, validAfter, zero, order]
      refine ⟨successor.1, fun tailValid => ?_⟩
      rw [successor.2 tailValid]
      by_cases hit : k = key
      · have different : ∀ row ∈ tail, row.1 ≠ key := by
          intro row mem same
          have lt := validAbove k tail tailValid row mem
          rw [same, hit] at lt
          omega
        simp [hit, firstOr, firstOr_miss key c tail different]
      · simp [hit, firstOr]
    · have bad : badOrder previous k = true := Bool.eq_true_of_not_eq_false order
      simp [scan, validAfter, zero, bad]

-- A discriminator checks success for every input. A successful lookup
-- returns the first match, with zero as the default for a missing key.
@[step]
theorem coefficient_spec (sorted : Slice CoefficientEntry) (key : U32) :
    coefficient sorted key ⦃ result =>
      (result.isSome = true ↔ ValidCoefficients sorted.val) ∧
      (ValidCoefficients sorted.val → result = some (coefficientValue key sorted.val)) ⦄ := by
  unfold coefficient
  step as ⟨result, eq⟩
  simp [previousKey] at eq
  have model := scan_spec key none 0#i32 sorted.val
  have valid : validAfter none sorted.val ↔ ValidCoefficients sorted.val :=
    ⟨validOfAfter sorted.val none, fun v => afterOfValid sorted.val none v (by simp)⟩
  rw [eq]
  exact ⟨model.1.trans valid, fun v => model.2 (valid.mpr v)⟩

#print axioms coefficient_spec
end Trial
