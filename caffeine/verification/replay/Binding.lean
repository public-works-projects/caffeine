import Kernel.Funs

namespace Caffeine.ReplayBinding
open Aeneas Aeneas.Std Aeneas.Std.WP
open caffeine_kernel.core.binding.indices

-- [deBruijn1972] §§3 and 6. Here indices start at zero and named locals
-- remain outside the index stack. The visitor supplies the count of inner
-- binders. These contracts concern one occurrence at that cutoff.
def Shifted (index cutoff amount : Nat) (result : Option Usize) : Prop :=
  match result with
  | none => index < cutoff
  | some next => cutoff ≤ index ∧ next.val = index + amount

def Opened (index cutoff : Nat) (result : Opening) : Prop :=
  match result with
  | .Keep => index < cutoff
  | .Replace => index = cutoff
  | .Reindex next => cutoff < index ∧ next.val = index - 1

@[step]
theorem shift_exact (index cutoff amount : Usize)
    (fits : cutoff.val ≤ index.val → index.val + amount.val ≤ Usize.max) :
    shift_index index cutoff amount ⦃ r => Shifted index.val cutoff.val amount.val r ⦄ := by
  unfold shift_index
  split
  · rename_i inner
    simpa [Shifted] using inner
  · rename_i outer
    have reached : cutoff.val ≤ index.val := by scalar_tac
    have safe := fits reached
    step as ⟨next, hnext⟩
    simp [Shifted, reached, hnext]

-- For a bounded Core term and a bounded insertion depth, the sum fits on
-- either supported machine width. Scope and those depth bounds are premises
-- of the call. Traversal and its callers lie outside this occurrence contract.
theorem shift_at_expression_bound (index cutoff amount : Usize)
    (indexBound : index.val < caffeine_kernel.core.EXPRESSION_DEPTH.val)
    (amountBound : amount.val < caffeine_kernel.core.EXPRESSION_DEPTH.val) :
    shift_index index cutoff amount ⦃ r => Shifted index.val cutoff.val amount.val r ⦄ := by
  have platform : 2 * caffeine_kernel.core.EXPRESSION_DEPTH.val ≤ Usize.max := by
    rcases Usize.bounds_eq with bits | bits <;>
      simp [bits, U32.max_eq, U64.max_eq, caffeine_kernel.core.EXPRESSION_DEPTH]
  exact shift_exact index cutoff amount (fun _ => by omega)

@[step]
theorem open_exact (index cutoff : Usize) :
    open_index index cutoff ⦃ r => Opened index.val cutoff.val r ⦄ := by
  unfold open_index
  split
  · rename_i inner
    simpa [Opened] using inner
  · rename_i outer
    split
    · rename_i target
      simp [Opened, target]
    · rename_i other
      have past : cutoff.val < index.val := by scalar_tac
      step as ⟨next, hnext⟩
      simp [Opened, past, hnext]

theorem shift_preserves_binding {α : Type u} (index cutoff amount : Usize)
    (inner added ambient : List α)
    (depth : inner.length = cutoff.val) (count : added.length = amount.val)
    (fits : cutoff.val ≤ index.val → index.val + amount.val ≤ Usize.max) :
    shift_index index cutoff amount ⦃ r =>
      let newIndex := (r.map (fun i => i.val)).getD index.val
      (inner ++ (added ++ ambient))[newIndex]? = (inner ++ ambient)[index.val]? ⦄ := by
  step as ⟨out, verified⟩
  cases out with
  | none =>
    have here : index.val < inner.length := by simpa [Shifted, depth] using verified
    simp only [Option.map_none, Option.getD_none]
    rw [List.getElem?_append_left here, List.getElem?_append_left here]
  | some next =>
    obtain ⟨reached, shifted⟩ := verified
    have original : inner.length ≤ index.val := by omega
    have moved : inner.length ≤ next.val := by omega
    have beyond : added.length ≤ next.val - inner.length := by omega
    have same : next.val - inner.length - added.length = index.val - inner.length := by omega
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem?_append_right moved, List.getElem?_append_right beyond,
      List.getElem?_append_right original, same]

theorem open_preserves_binding {α : Type u} (index cutoff : Usize)
    (inner ambient : List α) (removed : α) (depth : inner.length = cutoff.val) :
    open_index index cutoff ⦃ r =>
      let old := (inner ++ (removed :: ambient))[index.val]?
      match r with
      | .Keep => (inner ++ ambient)[index.val]? = old
      | .Replace => old = some removed
      | .Reindex next => (inner ++ ambient)[next.val]? = old ⦄ := by
  step as ⟨out, verified⟩
  cases out with
  | Keep =>
    change (inner ++ ambient)[index.val]? = (inner ++ (removed :: ambient))[index.val]?
    have here : index.val < inner.length := by simpa [Opened, depth] using verified
    rw [List.getElem?_append_left here, List.getElem?_append_left here]
  | Replace =>
    change (inner ++ (removed :: ambient))[index.val]? = some removed
    have here : index.val = inner.length := by simpa [Opened, depth] using verified
    rw [List.getElem?_append_right (Nat.le_of_eq here.symm), here, Nat.sub_self]
    simp only [List.getElem?_cons_zero]
  | Reindex next =>
    change (inner ++ ambient)[next.val]? = (inner ++ (removed :: ambient))[index.val]?
    obtain ⟨past, shifted⟩ := verified
    have reaches : inner.length ≤ index.val := by omega
    have remains : inner.length ≤ next.val := by omega
    have across : index.val - inner.length = (next.val - inner.length) + 1 := by omega
    rw [List.getElem?_append_right remains, List.getElem?_append_right reaches, across]
    simp only [List.getElem?_cons_succ]

#print axioms shift_exact
#print axioms shift_at_expression_bound
#print axioms open_exact
#print axioms shift_preserves_binding
#print axioms open_preserves_binding

end Caffeine.ReplayBinding
