import Model

open Aeneas Aeneas.Std Result ordered
namespace Trial
variable {V : Type} {N : Usize}

private def MergeResult (zs : Rows V) (result : Option (Map V N)) : Prop :=
  if zs.length ≤ N.val then
    ∃ m, result = some m ∧ m.len.val ≤ N.val ∧ entries m = zs
  else result = none

private def rest (m : Map V N) (i : Usize) : Rows V :=
  (entries m).drop i.val

private theorem rest_end (m : Map V N) (i : Usize) (hm : m.len.val ≤ N.val)
    (hi : i.val = m.len.val) : rest m i = [] := by
  simp [rest, hi, ← entries_length m hm]

local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

private theorem rest_cons (m : Map V N) (i : Usize) (hm : m.len.val ≤ N.val)
    (hi : i.val < m.len.val) :
    rest m i = m.data.val[i.val] :: (entries m).drop (i.val + 1) := by
  have bound : i.val < (entries m).length := by rwa [entries_length m hm]
  rw [rest, List.drop_eq_getElem_cons bound]
  simp [entries]

private theorem rest_head (m : Map V N) (i next : Usize) (hm : m.len.val ≤ N.val)
    (hi : i.val < m.len.val) (next_index : next.val = i.val + 1) :
    rest m i = m.data.val[i.val] :: rest m next := by
  have bound : i.val < (entries m).length := by rwa [entries_length m hm]
  rw [rest, List.drop_eq_getElem_cons bound]
  simp [rest, next_index, entries]

private theorem unite_right_nil (xs : Rows V) : unite xs [] = xs := by
  cases xs <;> simp [unite]

private theorem rest_ne_empty (m : Map V N) (i : Usize) (hm : m.len.val ≤ N.val)
    (hi : i < m.len) : rest m i ≠ [] := by
  intro empty
  have len := congrArg List.length empty
  simp [rest, entries_length m hm] at len
  scalar_tac

private theorem unite_present (xs ys : Rows V) (h : xs ≠ [] ∨ ys ≠ []) :
    unite xs ys ≠ [] := by
  cases xs <;> cases ys <;> simp_all [unite]
  split
  · simp
  · split <;> simp

private theorem merge_full (out : Map V N) (xs ys : Rows V)
    (full : out.len = N) (present : xs ≠ [] ∨ ys ≠ []) :
    MergeResult (N := N) (entries out ++ unite xs ys) none := by
  have width := congrArg UScalar.val full
  have len := entries_length out (by omega)
  have size : 0 < (unite xs ys).length := List.length_pos_iff.mpr (unite_present xs ys present)
  have longer : ¬ (entries out ++ unite xs ys).length ≤ N.val := by
    rw [List.length_append, len, width]
    omega
  rw [MergeResult, ite_eq_right longer]

private theorem entries_push (out : Map V N) (entry : U32 × V) (len : Usize)
    (room : out.len.val < N.val) (grown : len.val = out.len.val + 1) :
    entries ({ data := out.data.set out.len entry, len } : Map V N) =
      entries out ++ [entry] := by
  have bound : out.len.val < (out.data.val.set out.len.val entry).length := by simp; exact room
  simp only [entries, grown, Array.set_val_eq]
  rw [List.take_succ_eq_append_getElem bound, List.take_set_of_le (Nat.le_refl _),
      List.getElem_set_self]

-- The written prefix and union of the unconsumed suffixes determine the
-- same final list at every iteration. A full prefix rejects only while
-- some suffix still contributes an entry.
private theorem merge_loop_raw (x y out : Map V N) (i j : Usize)
    (hx : x.len.val ≤ N.val) (hy : y.len.val ≤ N.val) (ho : out.len.val ≤ N.val)
    (hi : i.val ≤ x.len.val) (hj : j.val ≤ y.len.val) :
    Map.merge_loop x y out i j ⦃ result =>
      MergeResult (entries out ++ unite (rest x i) (rest y j)) result ⦄ := by
  -- Each branch selects its head before the common append and recursive call.
  have advance (i' j' : Usize) (entry : U32 × V) (room : out.len.val < N.val)
      (hi' : i'.val ≤ x.len.val) (hj' : j'.val ≤ y.len.val)
      (peel : unite (rest x i) (rest y j) = entry :: unite (rest x i') (rest y j')) :
      (do
        let data ← out.data.update out.len entry
        let len ← out.len + 1#usize
        Map.merge_loop x y { data, len } i' j') ⦃ result =>
          MergeResult (entries out ++ unite (rest x i) (rest y j)) result ⦄ := by
    step as ⟨data, updated⟩
    step as ⟨len, grown⟩
    have capacity : len.val ≤ N.val := by omega
    step with (merge_loop_raw x y { data, len } i' j' hx hy capacity hi' hj') as ⟨res, result⟩
    rw [updated, entries_push out entry len room grown] at result
    simpa only [peel, List.append_assoc, List.singleton_append] using result
  unfold Map.merge_loop
  by_cases ilt : i < x.len
  · by_cases jlt : j < y.len
    · have jne : j ≠ y.len := by scalar_tac
      by_cases full : out.len = N
      · simpa [ilt, full] using merge_full out (rest x i) (rest y j) full
          (Or.inl (rest_ne_empty x i hx ilt))
      · have room : out.len.val < N.val := by scalar_tac
        simp [ilt, jne, full]
        step as ⟨a, ha⟩
        rcases a with ⟨ka, va⟩
        simp
        step as ⟨b, hb⟩
        rcases b with ⟨kb, vb⟩
        by_cases less : ka.val < kb.val
        · simp [less]
          step as ⟨i', next_i⟩
          refine advance i' j (ka, va) room (by scalar_tac) hj ?_
          rw [rest_head x i i' hx ilt next_i, rest_cons y j hy jlt,
            ← ha, ← hb, unite, ite_eq_left less]
        · by_cases same : ka = kb
          · simp [same]
            step as ⟨i', next_i⟩
            step as ⟨j', next_j⟩
            refine advance i' j' (kb, vb) room (by scalar_tac) (by scalar_tac) ?_
            rw [rest_head x i i' hx ilt next_i, rest_head y j j' hy jlt next_j, ← ha, ← hb, unite]
            simp [same]
          · simp [less, same]
            step as ⟨j', next_j⟩
            refine advance i j' (kb, vb) room hi (by scalar_tac) ?_
            rw [rest_cons x i hx ilt, rest_head y j j' hy jlt next_j, ← ha, ← hb, unite]
            simp [less, same]
    · have jeq : j = y.len := by scalar_tac
      by_cases full : out.len = N
      · simp [ilt, full]
        exact merge_full out (rest x i) (rest y j) full (Or.inl (rest_ne_empty x i hx ilt))
      · have room : out.len.val < N.val := by scalar_tac
        simp [ilt, jeq, full]
        step as ⟨entry, found⟩
        step as ⟨i', next_i⟩
        rw [← jeq]
        refine advance i' j entry room (by scalar_tac) hj ?_
        rw [rest_end y j hy (congrArg UScalar.val jeq), unite_right_nil, unite_right_nil,
          rest_head x i i' hx ilt next_i, found]
  · by_cases jlt : j < y.len
    · have jne : j ≠ y.len := by scalar_tac
      have ieq : i.val = x.len.val := by scalar_tac
      by_cases full : out.len = N
      · simp [ilt, jlt, full]
        exact merge_full out (rest x i) (rest y j) full (Or.inr (rest_ne_empty y j hy jlt))
      · have room : out.len.val < N.val := by scalar_tac
        simp [ilt, jlt, jne, full]
        step as ⟨entry, found⟩
        step as ⟨j', next_j⟩
        refine advance i j' entry room hi (by scalar_tac) ?_
        rw [rest_end x i hx ieq, unite, unite, rest_head y j j' hy jlt next_j, found]
    · have ieq : i.val = x.len.val := by scalar_tac
      have jeq : j.val = y.len.val := by scalar_tac
      simp [ilt, jlt, MergeResult, rest_end x i hx ieq, rest_end y j hy jeq,
        unite, entries_length out ho, ho]
termination_by N.val - out.len.val
decreasing_by scalar_decr_tac


@[step]
theorem merge_raw (c : core.marker.Copy V) (x y : Map V N) (filler : V)
    (hx : Valid x) (hy : Valid y) :
    Map.merge c x y filler ⦃ result =>
      let zs := unite (entries x) (entries y)
      if zs.length ≤ N.val then
        ∃ m, result = some m ∧ m.len.val ≤ N.val ∧ entries m = zs
      else result = none ⦄ := by
  let empty : Map V N := { data := Array.repeat N (0#u32, filler), len := 0#usize }
  have length : empty.len.val ≤ N.val := by simp [empty]
  have nil : entries empty = [] := by simp [empty, entries]
  have initial := merge_loop_raw x y empty 0#usize 0#usize hx.fits hy.fits length (by simp) (by simp)
  unfold Map.merge Map.new
  simpa [MergeResult, rest, nil, empty] using initial

#print axioms merge_raw
end Trial
