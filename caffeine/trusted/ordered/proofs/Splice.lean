import Union
open Aeneas Aeneas.Std Result ordered
namespace Trial
variable {V : Type} {N : Usize}
set_option maxHeartbeats 800000

variable {xs : Rows V} {i : Nat} {k : U32} {b : Bool}

theorem present (h : Located xs k i b) : b = true ↔ ∃ v, (k, v) ∈ xs := by
  constructor
  · intro yes
    have hi := h.2.1 yes
    have key := (h.2.2.2 i hi).mpr ⟨rfl, yes⟩
    exact ⟨xs[i].2, List.mem_iff_getElem.mpr ⟨i, hi, by simp [← key]⟩⟩
  · rintro ⟨v, mem⟩
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    exact ((h.2.2.2 j hj).mp (by rw [eq])).2

private theorem left_lt (h : Located xs k i b) :
    ∀ p ∈ xs.take i, p.1.val < k.val := by
  intro p mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
  have len := List.length_take (i := i) (l := xs)
  rw [List.getElem_take]
  exact (h.2.2.1 _ _).mpr (by omega)

private theorem right_gt (h : Located xs k i b) :
    ∀ p ∈ xs.drop (if b then i+1 else i), k.val < p.1.val := by
  intro p mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
  generalize e : (if b then i+1 else i) = n at *
  have lb : i ≤ n := by split at e <;> omega
  rw [List.getElem_drop]
  have live : n+j < xs.length := by simp only [List.length_drop] at hj; omega
  have ge := mt (h.2.2.1 (n+j) live).mp (by omega)
  have ne : xs[n+j].1 ≠ k := by
    intro eq
    obtain ⟨atIndex, yes⟩ := (h.2.2.2 _ live).mp eq
    rw [ite_eq_left yes] at e
    omega
  exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt ge) (fun same => ne (UScalar.eq_of_val_eq same.symm))

theorem sorted_cut (h : Located xs k i b) (hs : Sorted xs) :
    Sorted (xs.take i ++ xs.drop (if b then i+1 else i)) := by
  exact List.pairwise_append.mpr ⟨List.Pairwise.take hs, List.Pairwise.drop hs,
    fun p hp q hq => (left_lt h p hp).trans (right_gt h q hq)⟩

theorem sorted_put (h : Located xs k i b) (hs : Sorted xs) (v : V) :
    Sorted (xs.take i ++ [(k,v)] ++ xs.drop (if b then i+1 else i)) := by
  rw [List.append_assoc, List.singleton_append]
  refine List.pairwise_append.mpr ⟨List.Pairwise.take hs,
    List.pairwise_cons.mpr ⟨right_gt h, List.Pairwise.drop hs⟩, ?_⟩
  intro p hp q hq
  rcases List.mem_cons.mp hq with rfl | rest
  · exact left_lt h p hp
  · exact (left_lt h p hp).trans (right_gt h q rest)

theorem cut_mem (h : Located xs k i b) (p : U32 × V) :
    p ∈ xs.take i ++ xs.drop (if b then i+1 else i) ↔ p.1 ≠ k ∧ p ∈ xs := by
  rw [List.mem_append]
  constructor
  · intro mem
    have rest : p.1 ≠ k := by
      intro eq
      rcases mem with hl | hr
      · have bad := left_lt h p hl
        rw [eq] at bad
        omega
      · have bad := right_gt h p hr
        rw [eq] at bad
        omega
    exact ⟨rest, mem.elim List.mem_of_mem_take List.mem_of_mem_drop⟩
  · rintro ⟨ne, mem⟩
    have whole : p ∈ xs.take i ++ xs.drop i := by simpa using mem
    rcases List.mem_append.mp whole with left | right
    · exact .inl left
    · right
      split
      · rename_i yes
        have lt := h.2.1 yes
        rw [List.drop_eq_getElem_cons lt] at right
        rcases List.mem_cons.mp right with rfl | tail
        · exact (ne ((h.2.2.2 i lt).mpr ⟨rfl,yes⟩)).elim
        · exact tail
      · exact right

theorem put_mem (h : Located xs k i b) (v : V) (p : U32 × V) :
    p ∈ xs.take i ++ [(k,v)] ++ xs.drop (if b then i+1 else i) ↔
      p = (k,v) ∨ (p.1 ≠ k ∧ p ∈ xs) := by
  rw [← cut_mem h]
  simp only [List.mem_append, List.mem_singleton]
  tauto
end Trial
