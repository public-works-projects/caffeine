import Model
open Aeneas Aeneas.Std Result ordered
namespace Trial
variable {V : Type} {N : Usize}
set_option maxHeartbeats 800000

@[step] theorem new_spec (c : core.marker.Copy V) (n : Usize) (v : V) :
    Map.new n c v ⦃ m => Valid m ∧ entries m = [] ⦄ := by
  unfold Map.new
  simp [entries]
  exact ⟨by simp, by simp [entries, Sorted]⟩

@[step] theorem len_spec (c : core.marker.Copy V) (m : Map V N) (h : Valid m) :
    Map.impl.len c m ⦃ n => n.val = (entries m).length ⦄ := by
  simp [Map.impl.len, entries_length m h.fits]

@[step] theorem empty_spec (c : core.marker.Copy V) (m : Map V N) (h : Valid m) :
    Map.is_empty c m ⦃ b => b = true ↔ entries m = [] ⦄ := by
  have eq : m.len = 0#usize ↔ m.len.val = 0 :=
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  simp [Map.is_empty, ← List.length_eq_zero_iff, entries_length m h.fits, eq]

-- Reading the successive indices enumerates the entire live prefix.
-- This contract includes the first end marker and every later read.
@[step] theorem at_spec (c : core.marker.Copy V) (m : Map V N) (i : Usize) (h : Valid m) :
    Map.at c m i ⦃ result => result = (entries m)[i.val]? ⦄ := by
  have bound := h.fits
  unfold Map.at
  simp [entries, List.getElem?_take]
  split
  · step
    simp [*]
  · simp [*]

theorem unique_binding {xs : Rows V} (h : Sorted xs) {k : U32} {v w : V}
    (hv : (k,v) ∈ xs) (hw : (k,w) ∈ xs) : v = w := by
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hw
  rcases lt_trichotomy i j with lt|eq|gt
  · have bad := List.pairwise_iff_getElem.mp h _ _ hi hj lt
    simp [ei, ej] at bad
  · subst j
    exact congrArg Prod.snd (ei.symm.trans ej)
  · have bad := List.pairwise_iff_getElem.mp h _ _ hj hi gt
    simp [ei, ej] at bad

-- Canonicality concerns the live prefix. Fillers and erased suffixes are hidden.
theorem canonical {xs ys : Rows V} (hx : Sorted xs) (hy : Sorted ys)
    (same : ∀ p, p ∈ xs ↔ p ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => simpa using (same b).mpr (by simp)
  | cons a tail ih =>
    cases ys with
    | nil => simpa using (same a).mp (by simp)
    | cons b bs =>
      obtain ⟨ha, ta⟩ := List.pairwise_cons.mp hx
      obtain ⟨hb, tb⟩ := List.pairwise_cons.mp hy
      have head : a = b := by
        by_contra ne
        have ab := (same a).mp (by simp)
        have ba := (same b).mpr (by simp)
        exact Nat.lt_asymm (ha b (by simpa [Ne.symm ne] using ba))
          (hb a (by simpa [ne] using ab))
      subst b
      congr 1
      apply ih ta tb
      intro p
      by_cases eq : p = a
      · subst p
        exact iff_of_false (fun m => (Nat.lt_irrefl _) (ha _ m))
          (fun m => (Nat.lt_irrefl _) (hb _ m))
      · simpa [eq] using same p

theorem slice_spec (c : core.marker.Copy V) (m : Map V N) (h : Valid m) :
    Map.as_slice c m ⦃ s => s.val = entries m ∧ Sorted s.val ⦄ := by
  have bound := h.fits
  unfold Map.as_slice
  step as ⟨s, same, _⟩
  have eq : s.val = entries m := by simp [same, entries, List.slice]
  exact ⟨eq, eq.symm ▸ h.2⟩
end Trial
