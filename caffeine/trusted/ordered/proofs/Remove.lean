import Search

open Aeneas Aeneas.Std Result ordered
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial
variable {V : Type} {N : Usize}
set_option maxHeartbeats 750000

-- Moving the next row fixes one more entry of the retained prefix.
private theorem shift_one {α : Type} (xs : List α) (i last : Nat)
    (lt : i < last) (bound : last < xs.length) :
    let ys := xs.set i xs[i+1]
    ys.take (i+1) ++ (ys.take (last+1)).drop (i+1+1) =
      xs.take i ++ (xs.take (last+1)).drop (i+1) := by
  let row := xs[i+1]
  let ys := xs.set i row
  change ys.take (i+1) ++ (ys.take (last+1)).drop (i+1+1) = _
  have within : i < ys.length := by simp [ys]; omega
  have above : i+1 < (xs.take (last+1)).length := by
    simp only [List.length_take]
    omega
  rw [List.take_succ_eq_append_getElem within]
  have leading : ys.take i = xs.take i := List.take_set_of_le (Nat.le_refl _)
  have cell : ys[i] = row := List.getElem_set_self within
  have tail : (ys.take (last+1)).drop (i+1+1) = (xs.take (last+1)).drop (i+1+1) := by
    rw [List.drop_take, List.drop_take, show ys.drop (i+1+1) = xs.drop (i+1+1) from
      List.drop_set_of_lt (by omega)]
  rw [leading, cell, tail, List.drop_eq_getElem_cons above, List.getElem_take,
    List.append_assoc, List.singleton_append]

-- Only the live prefix contributes to the map. The untouched suffix
-- starts just past the row that the shift discards.
@[step]
private theorem remove_loop_spec (a : Array (U32 × V) N) (last i : Usize)
    (hi : i.val ≤ last.val) (bound : last.val < N.val) :
    Map.remove_loop a last i ⦃ out =>
      out.val.take last.val = a.val.take i.val ++ (a.val.take (last.val+1)).drop (i.val+1) ⦄ := by
  unfold Map.remove_loop
  simp
  split
  · rename_i move
    step as ⟨next, nextVal⟩
    step as ⟨row, rowVal⟩
    step as ⟨updated, same⟩
    step as ⟨out, outVal⟩
    have rowAt : row = a.val[i.val+1] := by simpa only [nextVal] using rowVal
    rw [outVal, nextVal, same, Array.set_val_eq, rowAt]
    exact shift_one a.val i.val last.val move (by scalar_tac)
  · rename_i stop
    have eq : i.val = last.val := by scalar_tac
    simp [eq]
termination_by last.val - i.val
decreasing_by scalar_decr_tac

@[step]
theorem remove_raw (c : core.marker.Copy V) (m : Map V N) (k : U32) (h : Valid m) :
    Map.remove c m k ⦃ ok out =>
      ∃ i b, Located (entries m) k i b ∧
        (if b = true then ok = true ∧ out.len.val ≤ N.val ∧
          entries out = (entries m).take i ++ (entries m).drop (i+1)
        else ok = false ∧ out = m) ⦄ := by
  unfold Map.remove
  step as ⟨i, found, located⟩
  have live := entries_length m h.fits
  split
  · rename_i yes
    have index : i.val < m.len.val := by rw [← live]; exact located.live yes
    have bound := h.fits
    step as ⟨last, lastVal, lastPos⟩
    step as ⟨data, shifted⟩
    have size : last.val + 1 = m.len.val := by scalar_tac
    have leading : (entries m).take i.val = m.data.val.take i.val := by
      simp [entries, List.take_take, Nat.min_eq_left (Nat.le_of_lt index)]
    refine ⟨i.val, found, located, ?_⟩
    simp only [yes, ite_true]
    refine ⟨by scalar_tac, ?_⟩
    change data.val.take last.val = (entries m).take i.val ++ (entries m).drop (i.val+1)
    rw [leading]
    simpa only [entries, size] using shifted
  · rename_i no
    simp only [WP.spec_ok]
    exact ⟨i.val, found, located, by simp [no]⟩

#print axioms remove_raw
end Trial
