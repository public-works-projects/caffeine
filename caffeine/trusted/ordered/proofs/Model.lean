import Ordered.Funs

open Aeneas Aeneas.Std Result ordered
namespace Trial

abbrev Rows (V : Type) := List (U32 × V)
variable {V : Type} {N : Usize}

def entries (m : Map V N) : Rows V := m.data.val.take m.len.val

def Sorted (xs : Rows V) : Prop :=
  xs.Pairwise (fun a b => a.1.val < b.1.val)

structure Valid (m : Map V N) : Prop where
  fits : m.len.val ≤ N.val
  sorted : Sorted (entries m)

structure Located (xs : Rows V) (k : U32) (i : Nat) (found : Bool) : Prop where
  within : i ≤ xs.length
  live : found = true → i < xs.length
  before : ∀ j (h : j < xs.length), xs[j].1.val < k.val ↔ j < i
  here : ∀ j (h : j < xs.length), xs[j].1 = k ↔ j = i ∧ found = true

def unite : Rows V → Rows V → Rows V
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys =>
    if a.1.val < b.1.val then a :: unite xs (b :: ys)
    else if a.1 = b.1 then b :: unite xs ys
    else b :: unite (a :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem entries_length (m : Map V N) (h : m.len.val ≤ N.val) :
    (entries m).length = m.len.val := by
  simp [entries, List.length_take, Nat.min_eq_left h]

end Trial
