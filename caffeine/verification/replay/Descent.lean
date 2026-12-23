import Kernel.Funs

open Aeneas
open caffeine_kernel.groups.measure.numeric

namespace Caffeine.DescendingRecipe

def holds (x y : Int) : Bound → Prop
  | .CallerFloor => 0 ≤ x
  | .Strict => y < x
  | .Weak => y ≤ x

def interpret (x y : Int) : Recipe Prop → Prop
  | .Check h => holds x y h
  | .Both a b => holds x y a ∧ holds x y b
  | .Either direct keep suffix =>
    (holds x y direct.1 ∧ holds x y direct.2) ∨ (holds x y keep ∧ suffix)

-- A failed suffix disables that path in the certificate.
def suffixHolds : Residual Prop → Prop
  | .Solved => True
  | .Failed => False
  | .Claim suffix => suffix

theorem recipe_exact (x y : Int) (suffix : Residual Prop) :
    ∃ result, prepend suffix = .ok result ∧
      (interpret x y result ↔ (0 ≤ x ∧ y < x) ∨ (y ≤ x ∧ suffixHolds suffix)) := by
  cases suffix with
  | Solved =>
    refine ⟨.Check .Weak, rfl, ?_⟩
    change y ≤ x ↔ (0 ≤ x ∧ y < x) ∨ (y ≤ x ∧ True)
    exact ⟨fun h => .inr ⟨h, trivial⟩, fun h => h.elim (fun k => Int.le_of_lt k.2) And.left⟩
  | Failed => exact ⟨.Both .CallerFloor .Strict, rfl, by simp [interpret, holds, suffixHolds]⟩
  | Claim fact =>
    exact ⟨.Either (.CallerFloor, .Strict) .Weak fact, rfl, Iff.rfl⟩

def height (x : Int) : Nat := (x + 1).toNat

def edge (e : S → Int) (tail : S → S → Prop) :=
  InvImage (Prod.Lex Nat.lt tail) (fun s => (height (e s), s))

theorem edge_wf (e : S → Int) {tail : S → S → Prop} (wf : WellFounded tail) :
    WellFounded (edge e tail) :=
  InvImage.wf _ (Prod.lex ⟨Nat.lt, Nat.lt_wfRel.wf⟩ ⟨tail, wf⟩).wf

-- R-TERM-03. e is fixed on the tagged states of the group. The caller
-- supplies the typed Term interpretation and commits an earlier whole
-- claim before making the recursive result available.
theorem emitted_descends (e : S → Int) (tail : S → S → Prop) (t s : S)
    (suffix : Residual Prop) (recipe : Recipe Prop)
    (translated : prepend suffix = .ok recipe)
    (emitted : Prop) (bridge : emitted → interpret (e s) (e t) recipe)
    (checked : emitted) (tail_correct : suffixHolds suffix → tail t s) :
    edge e tail t s := by
  obtain ⟨expected, fixed, exactRecipe⟩ := recipe_exact (e s) (e t) suffix
  have re : recipe = expected := Aeneas.Std.Result.ok_injective (translated.symm.trans fixed)
  have valid := exactRecipe.mp (re ▸ bridge checked)
  change Prod.Lex Nat.lt tail (height (e t), t) (height (e s), s)
  apply Prod.lex_def.mpr
  rcases valid with strict | ⟨weak, cert⟩
  · have smaller : height (e t) < height (e s) := by unfold height; omega
    exact .inl smaller
  · have heights : height (e t) ≤ height (e s) := by unfold height; omega
    exact (Nat.lt_or_eq_of_le heights).imp_right fun h => ⟨h, tail_correct cert⟩

theorem missing_floor_equal_score : (-2 : Int) < -1 ∧ ¬ height (-2) < height (-1) := by
  decide

#print axioms recipe_exact
#print axioms edge_wf
#print axioms emitted_descends
#print axioms missing_floor_equal_score

end Caffeine.DescendingRecipe
