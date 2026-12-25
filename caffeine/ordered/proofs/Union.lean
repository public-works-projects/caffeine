import Read
open Aeneas Aeneas.Std Result ordered
namespace Trial
variable {V : Type} {N : Usize}
set_option maxHeartbeats 800000

def lookup (k : U32) : Rows V → Option V
  | [] => none
  | a :: xs => if a.1 = k then some a.2 else lookup k xs

theorem lookup_mem (k : U32) (v : V) (xs : Rows V) (h : Sorted xs) :
    lookup k xs = some v ↔ (k,v) ∈ xs := by
  induction xs with
  | nil => simp [lookup]
  | cons a xs ih =>
    obtain ⟨j,w⟩ := a
    by_cases eq : j = k
    · subst j
      constructor
      · intro val
        have same : w = v := by simpa [lookup] using val
        simp [same]
      · intro mem
        have same := unique_binding h (k := k) (v := w) (by simp) mem
        simp [lookup, same]
    · simpa [lookup, eq, Ne.symm eq] using ih (List.pairwise_cons.mp h).2

private theorem origin (xs ys : Rows V) (p : U32 × V) :
    p ∈ unite xs ys → p ∈ xs ∨ p ∈ ys := by
  induction xs, ys using unite.induct with
  | case1 => simp [unite]
  | case2 xs ne => simp [unite]
  | case3 a xs b ys lt ih =>
    simp only [unite, ite_eq_left lt, List.mem_cons] at *
    tauto
  | case4 a xs b ys ge eq ih =>
    rw [unite, ite_eq_right ge, ite_eq_left eq]
    simp only [List.mem_cons] at *
    tauto
  | case5 a xs b ys ge ne ih =>
    rw [unite, ite_eq_right ge, ite_eq_right ne]
    simp only [List.mem_cons] at *
    tauto

private def Above (k : U32) (xs : Rows V) := ∀ p ∈ xs, k.val < p.1.val

private theorem above_cons {k : U32} {a : U32 × V} {xs : Rows V}
    (lt : k.val < a.1.val) (h : Sorted (a :: xs)) : Above k (a :: xs) := by
  intro p mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact lt
  · exact lt.trans ((List.pairwise_cons.mp h).1 _ tail)

private theorem push_sorted {a : U32 × V} {xs ys : Rows V}
    (left : Above a.1 xs) (right : Above a.1 ys) (h : Sorted (unite xs ys)) :
    Sorted (a :: unite xs ys) := by
  refine List.pairwise_cons.mpr ⟨fun p mem => ?_, h⟩
  exact (origin xs ys p mem).elim (left p) (right p)

theorem sorted_unite (xs ys : Rows V) (hx : Sorted xs) (hy : Sorted ys) :
    Sorted (unite xs ys) := by
  induction xs, ys using unite.induct with
  | case1 => simpa [unite] using hy
  | case2 xs ne => simpa [unite,ne] using hx
  | case3 a xs b ys lt ih =>
    rw [unite, ite_eq_left lt]
    obtain ⟨ha, ta⟩ := List.pairwise_cons.mp hx
    exact push_sorted ha (above_cons lt hy) (ih ta hy)
  | case4 a xs b ys ge eq ih =>
    rw [unite, ite_eq_right ge, ite_eq_left eq]
    obtain ⟨ha, ta⟩ := List.pairwise_cons.mp hx
    obtain ⟨hb, tb⟩ := List.pairwise_cons.mp hy
    rw [eq] at ha
    exact push_sorted ha hb (ih ta tb)
  | case5 a xs b ys ge ne ih =>
    rw [unite, ite_eq_right ge, ite_eq_right ne]
    have lt : b.1.val < a.1.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt ge) (fun e => ne (UScalar.eq_of_val_eq e.symm))
    obtain ⟨hb, tb⟩ := List.pairwise_cons.mp hy
    exact push_sorted (above_cons lt hx) hb (ih hx tb)

def prefer (right left : Option V) := match right with
  | some v => some v
  | none => left

private theorem lookup_below {k : U32} {xs : Rows V} (h : Sorted xs) (lt : Above k xs) :
    lookup k xs = none := by
  cases e : lookup k xs with
  | none => rfl
  | some v => exact ((Nat.lt_irrefl _) (lt _ ((lookup_mem k v _ h).mp e))).elim

theorem lookup_unite (xs ys : Rows V) (hx : Sorted xs) (hy : Sorted ys) (k : U32) :
    lookup k (unite xs ys) = prefer (lookup k ys) (lookup k xs) := by
  induction xs, ys using unite.induct with
  | case1 ys => rw [unite, lookup]; cases lookup k ys <;> rfl
  | case2 xs ne => simp [unite, lookup, prefer]
  | case3 a xs b ys lt ih =>
    rw [unite, ite_eq_left lt, lookup, lookup.eq_2 k a xs]
    by_cases eq : a.1 = k
    · subst k
      rw [lookup_below hy (above_cons lt hy)]
      simp [prefer]
    · simp only [ite_eq_right eq]
      exact ih (List.pairwise_cons.mp hx).2 hy
  | case4 a xs b ys ge eq ih =>
    rw [unite, ite_eq_right ge, ite_eq_left eq, lookup, lookup.eq_2 k b ys, lookup.eq_2 k a xs, eq]
    by_cases hit : b.1 = k
    · simp [hit, prefer]
    · simp only [ite_eq_right hit]
      exact ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
  | case5 a xs b ys ge ne ih =>
    rw [unite, ite_eq_right ge, ite_eq_right ne, lookup, lookup.eq_2 k b ys]
    by_cases hit : b.1 = k
    · simp [hit, prefer]
    · simp only [ite_eq_right hit]
      exact ih hx (List.pairwise_cons.mp hy).2
end Trial
