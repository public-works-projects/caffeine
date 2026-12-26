import Search

open Aeneas Aeneas.Std Result ordered
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial
variable {V : Type} {N : Usize}

-- Descending copy preserves every source that still has to be read.
@[step]
private theorem insert_loop_spec (a : Array (U32 × V) N) (i j : Usize)
    (lo : i.val ≤ j.val) (hi : j.val < N.val) :
    Map.insert_loop a i j ⦃ out => ∀ t : Nat,
      out.val[t]? = if i.val < t ∧ t ≤ j.val then a.val[t - 1]? else a.val[t]? ⦄ := by
  unfold Map.insert_loop
  simp
  split
  · rename_i move
    step as ⟨prev, prev_post⟩
    step as ⟨row, row_post⟩
    step as ⟨updated, update_post⟩
    step as ⟨out, shift⟩
    rename_i t
    have changed : updated.val = a.val.set j.val row := by simp [update_post]
    rw [shift t, changed]
    by_cases at_j : t = j.val
    · subst t
      have source : a.val[prev.val]? = some row := by
        rw [List.getElem?_eq_getElem, row_post]
      have dest : j.val < a.val.length := by simpa
      rw [ite_eq_right (by omega : ¬(i.val < j.val ∧ j.val ≤ prev.val)),
        ite_eq_left (by omega : i.val < j.val ∧ j.val ≤ j.val), List.getElem?_set_self dest]
      simpa only [prev_post] using source.symm
    · have same : (i.val < t ∧ t ≤ prev.val) ↔ (i.val < t ∧ t ≤ j.val) := by omega
      by_cases shifted : i.val < t ∧ t ≤ j.val
      · rw [ite_eq_left (same.mpr shifted), ite_eq_left shifted, List.getElem?_set_ne (by omega)]
      · rw [ite_eq_right (fun h => shifted (same.mp h)), ite_eq_right shifted,
          List.getElem?_set_ne (Ne.symm at_j)]
  · rw [WP.spec_ok]
    intro t
    rw [ite_eq_right (by omega : ¬(i.val < t ∧ t ≤ j.val))]
termination_by j.val
decreasing_by scalar_decr_tac

private theorem inserted_prefix {α : Type} (a shifted : List α) (i len : Nat) (new : α)
    (lo : i ≤ len) (hi : len < a.length) (same_len : shifted.length = a.length)
    (shift : ∀ t : Nat, shifted[t]? = if i < t ∧ t ≤ len then a[t - 1]? else a[t]?) :
    (shifted.set i new).take (len + 1) = (a.take len).take i ++ [new] ++ (a.take len).drop i := by
  have prefix_len : ((a.take len).take i).length = i := by simp [lo, Nat.le_of_lt hi]
  have output_len : ((a.take len).take i ++ [new] ++ (a.take len).drop i).length = len + 1 := by
    simp [prefix_len, Nat.min_eq_left (Nat.le_of_lt hi)]
    omega
  apply List.ext_getElem?
  intro t
  by_cases outside : len < t
  · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [List.getElem?_take_of_lt (by omega)]
  rw [List.append_assoc, List.getElem?_append, prefix_len]
  by_cases before : t < i
  · rw [ite_eq_left before, List.getElem?_set_ne (by omega), shift,
      ite_eq_right (by omega : ¬(i < t ∧ t ≤ len)),
      List.getElem?_take_of_lt before, List.getElem?_take_of_lt (by omega)]
  · rw [ite_eq_right before]
    by_cases current : t = i
    · subst t
      simp [List.getElem?_set_self (by omega : i < shifted.length)]
    · have after : i < t := by omega
      rw [List.getElem?_set_ne (Ne.symm current), shift, ite_eq_left (by omega : i < t ∧ t ≤ len),
        show t - i = (t - i - 1) + 1 by omega]
      simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_drop]
      rw [show i + (t - i - 1) = t - 1 by omega, List.getElem?_take_of_lt (by omega)]

@[step]
theorem insert_raw (c : core.marker.Copy V) (m : Map V N) (k : U32) (v : V) (h : Valid m) :
    Map.insert c m k v ⦃ ok out => ∃ i b, Located (entries m) k i b ∧
      (if b = false ∧ m.len = N then ok = false ∧ out = m
       else ok = true ∧ out.len.val ≤ N.val ∧
         entries out = (entries m).take i ++ [(k, v)] ++ (entries m).drop (if b then i + 1 else i)) ⦄ := by
  unfold Map.insert
  step as ⟨i, found, found_post⟩
  have capacity := h.fits
  have at_most : i.val ≤ m.len.val := by
    rw [← entries_length m h.fits]
    exact found_post.within
  cases found with
  | true =>
    simp only [ite_true]
    have live : i.val < m.len.val := by
      rw [← entries_length m h.fits]
      exact found_post.live rfl
    step as ⟨a, a_post⟩
    refine ⟨i.val, true, found_post, ?_⟩
    simp only [Bool.true_eq, entries]
    refine ⟨h.fits, ?_⟩
    have index : i.val < (m.data.val.take m.len.val).length := by
      change i.val < (entries m).length
      rwa [entries_length m h.fits]
    rw [a_post, Array.set_val_eq, List.take_set, List.set_eq_take_append_cons_drop,
      ite_eq_left index, List.append_assoc, List.singleton_append, ite_true]
  | false =>
    simp only [ite_eq_right (show false ≠ true by decide)]
    split
    · rename_i full
      rw [WP.spec_ok]
      exact ⟨i.val, false, found_post, by simp [full]⟩
    · rename_i space
      have strict : m.len.val < N.val :=
        Nat.lt_of_le_of_ne h.fits (fun eq => space (UScalar.eq_of_val_eq eq))
      step as ⟨a, shift⟩
      step as ⟨len, len_post⟩
      step as ⟨out, out_post⟩
      refine ⟨i.val, false, found_post, ?_⟩
      simp only [Bool.false_eq_true, ite_false, ite_eq_right space, true_and]
      use (by omega : len.val ≤ N.val)
      simp only [entries, out_post, Array.set_val_eq, len_post]
      apply inserted_prefix m.data.val a.val i.val m.len.val (k, v) at_most
      · simpa using strict
      · simp
      · exact shift

#print axioms insert_raw

end Trial
