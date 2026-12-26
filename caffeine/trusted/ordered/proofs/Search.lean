import Model

open Aeneas Aeneas.Std Result ordered
namespace Trial

variable {V : Type} {N : Usize}
set_option maxHeartbeats 1000000

private def Below (xs : Rows V) (k : U32) (lo : Nat) : Prop :=
  ∀ j (hj : j < xs.length), j < lo → xs[j].1.val < k.val

private def Above (xs : Rows V) (k : U32) (hi : Nat) : Prop :=
  ∀ j (hj : j < xs.length), hi ≤ j → k.val ≤ xs[j].1.val

private def LowerBound (xs : Rows V) (k : U32) (i : Nat) : Prop :=
  i ≤ xs.length ∧ ∀ j (hj : j < xs.length), xs[j].1.val < k.val ↔ j < i

private theorem below_mid {xs : Rows V} {k : U32} (sorted : Sorted xs)
    (mid : Nat) (hm : mid < xs.length) (lt : xs[mid].1.val < k.val) :
    Below xs k (mid + 1) := by
  intro j hj before
  by_cases eq : j = mid
  · subst j; exact lt
  · exact Nat.lt_trans (List.Pairwise.rel_getElem_of_lt hj hm sorted (by omega)) lt

private theorem above_mid {xs : Rows V} {k : U32} (sorted : Sorted xs)
    (mid : Nat) (hm : mid < xs.length) (ge : k.val ≤ xs[mid].1.val) :
    Above xs k mid := by
  intro j hj after
  by_cases eq : j = mid
  · subst j; exact ge
  · exact Nat.le_trans ge (Nat.le_of_lt (List.Pairwise.rel_getElem_of_lt hm hj sorted (by omega)))

private theorem live_entry (m : Map V N) (j : Nat) (hj : j < (entries m).length) :
    (entries m)[j] = m.data.val[j]'(by
      unfold entries at hj
      exact Nat.lt_of_lt_of_le hj (List.length_take_le' _ _)) := by
  simp [entries]

-- [lo, hi) contains the undecided positions in the live prefix. Capacity
-- only supplies the bounds for Rust indexing, including when len is zero.
@[step]
private theorem locate_loop_spec (m : Map V N) (k : U32) (lo hi : Usize) (h : Valid m)
    (ordered : lo.val ≤ hi.val) (live : hi.val ≤ (entries m).length)
    (below : Below (entries m) k lo.val) (above : Above (entries m) k hi.val) :
    Map.locate_loop m.data k lo hi ⦃ found => LowerBound (entries m) k found.val ⦄ := by
  have len := entries_length m h.fits
  have capacity := h.fits
  unfold Map.locate_loop
  simp
  split
  · step*
    case below =>
      have hm : mid.val < (entries m).length := by scalar_tac
      have key : (entries m)[mid.val].1 = i2 := by rw [live_entry m mid.val hm, ← i2_post]
      rw [lo1_post]
      apply below_mid h.sorted mid.val hm
      rw [key]
      scalar_tac
    case above =>
      have hm : mid.val < (entries m).length := by scalar_tac
      have key : (entries m)[mid.val].1 = i2 := by rw [live_entry m mid.val hm, ← i2_post]
      apply above_mid h.sorted mid.val hm
      rw [key]
      scalar_tac
  · simp
    refine ⟨by scalar_tac, fun j hj => ⟨?_, below j hj⟩⟩
    intro smaller
    by_contra! notBelow
    exact (Nat.not_lt.mpr (above j hj (by omega))) smaller
termination_by hi.val - lo.val
decreasing_by all_goals scalar_tac

private theorem only_at_lower_bound {xs : Rows V} {k : U32} {i : Nat}
    (sorted : Sorted xs) (lower : LowerBound xs k i)
    (j : Nat) (hj : j < xs.length) (key : xs[j].1 = k) : j = i := by
  have after : i ≤ j := by
    apply Nat.le_of_not_gt
    intro lt
    have smaller := (lower.2 j hj).mpr lt
    rw [key] at smaller
    exact (Nat.lt_irrefl _) smaller
  by_contra! different
  have lt : i < j := by omega
  have hi : i < xs.length := Nat.lt_trans lt hj
  have smaller : xs[i].1.val < xs[j].1.val := List.Pairwise.rel_getElem_of_lt hi hj sorted lt
  rw [key] at smaller
  have impossible := (lower.2 i hi).mp smaller
  exact (Nat.lt_irrefl _) impossible

private theorem locate_finish {xs : Rows V} {k : U32} {i : Nat} {found : Bool}
    (sorted : Sorted xs) (lower : LowerBound xs k i)
    (present : found = true → i < xs.length)
    (atPos : ∀ hi : i < xs.length, found = true ↔ xs[i].1 = k) :
    Located xs k i found := by
  refine ⟨lower.1, present, lower.2, ?_⟩
  intro j hj
  constructor
  · intro key
    have eq := only_at_lower_bound sorted lower j hj key
    subst j
    exact ⟨rfl, (atPos hj).mpr key⟩
  · rintro ⟨rfl, yes⟩
    exact (atPos hj).mp yes

@[step]
theorem locate_spec (c : core.marker.Copy V) (m : Map V N) (k : U32) (h : Valid m) :
    Map.locate c m k ⦃ i b => Located (entries m) k i.val b ⦄ := by
  have len := entries_length m h.fits
  have cap := h.fits
  unfold Map.locate
  step*
  case below => intro j _ hj; scalar_tac
  case above => intro j _ hj; omega
  · have inside : lo.val < (entries m).length := by scalar_tac
    refine locate_finish h.sorted lo_post (fun _ => inside) ?_
    intro _
    rw [live_entry m lo.val inside, ← i_post]
    simp
  · refine locate_finish h.sorted lo_post (by simp) ?_
    intro inside
    scalar_tac

@[step]
theorem get_spec (c : core.marker.Copy V) (m : Map V N) (k : U32) (h : Valid m) :
    Map.get c m k ⦃ res => ∀ v, res = some v ↔ (k, v) ∈ entries m ⦄ := by
  have len := entries_length m h.fits
  have cap := h.fits
  unfold Map.get
  step*
  · have inside := i_post.live (by assumption)
    scalar_tac
  · have yes : found = true := by assumption
    have inside := i_post.live yes
    have row : (entries m)[i.val] = (k, t) := by
      refine Prod.ext ((i_post.here i.val inside).mpr ⟨rfl, yes⟩) ?_
      rw [live_entry m i.val inside, ← __post]
    intro v
    constructor
    · intro eq
      have value := Option.some.inj eq
      subst v
      exact List.mem_iff_getElem.mpr ⟨i.val, inside, row⟩
    · intro mem
      obtain ⟨j, hj, other⟩ := List.mem_iff_getElem.mp mem
      have atIndex := ((i_post.here j hj).mp (congrArg Prod.fst other)).1
      subst j
      exact congrArg some (congrArg Prod.snd (row.symm.trans other))
  · intro v
    constructor
    · simp
    · intro mem
      obtain ⟨j, hj, row⟩ := List.mem_iff_getElem.mp mem
      have yes := ((i_post.here j hj).mp (congrArg Prod.fst row)).2
      contradiction

#print axioms locate_spec
#print axioms get_spec

end Trial
