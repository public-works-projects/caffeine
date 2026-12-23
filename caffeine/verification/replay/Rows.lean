import Kernel.Funs

open Aeneas
open caffeine_kernel.replay.close.arithmetic.checked_row

namespace Caffeine.ReplayRows

/-- Classify every lookup result. A missing, ordinary, suspended or retired
    row returns false. Only a current private row returns true. -/
theorem classification {T : Type u} (row : Option (CheckedRow T)) :
    ∃ answer, depends_on_goal row = .ok answer ∧
      (answer = true ↔ ∃ term, row = some (.Private term)) := by
  cases row with
  | none => exact ⟨false, rfl, by simp⟩
  | some row =>
    cases row with
    | Ordinary _ => exact ⟨false, rfl, by simp⟩
    | Private term => exact ⟨true, rfl, by simp⟩
    | Suspended _ => exact ⟨false, rfl, by simp⟩
    | Retired => exact ⟨false, rfl, by simp⟩

/-- The result of the mutable Rust replacement retains no payload. -/
theorem retire_exact {T : Type u} (row : CheckedRow T) :
    retire row = .ok .Retired := by
  rfl

theorem retire_then_classify {T : Type u} (row : CheckedRow T) :
    Std.bind (retire row) (fun state => depends_on_goal (some state)) = .ok false := by
  rw [retire_exact, Std.bind_ok]
  rfl

/-- The current checked row controls both the borrowed payload and its taint.
    Only a missing row permits the caller to look for a premise of that name. -/
theorem lookup_exact {T : Type u} (row : Option (CheckedRow T)) :
    lookup row = .ok (match row with
      | none => .Missing
      | some (.Ordinary term) => .Visible term false
      | some (.Private term) => .Visible term true
      | some (.Suspended _) => .Hidden
      | some .Retired => .Hidden) := by
  cases row with
  | none => rfl
  | some row => cases row <;> rfl

theorem retire_then_lookup {T : Type u} (row : CheckedRow T) :
    Std.bind (retire row) (fun state => lookup (some state)) = .ok .Hidden := by
  rw [retire_exact, Std.bind_ok]
  rfl

#print axioms classification
#print axioms retire_exact
#print axioms retire_then_classify
#print axioms lookup_exact
#print axioms retire_then_lookup

end Caffeine.ReplayRows
