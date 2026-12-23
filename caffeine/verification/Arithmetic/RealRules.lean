import Arithmetic.RealRules.Linear

namespace Caffeine.Arithmetic.RealRules

abbrev Context (Fact : Type u) := List Fact

def Context.holds (interpret : Fact → Valuation → Prop) (context : Context Fact) (values : Valuation) : Prop :=
  ∀ fact ∈ context, interpret fact values

theorem Context.extend {interpret : Fact → Valuation → Prop} {context : Context Fact} {values : Valuation}
    {fact : Fact} (earlier : context.holds interpret values) (latest : interpret fact values) :
    Context.holds interpret (fact :: context) values := by
  intro entry member
  cases member with
  | head => exact latest
  | tail _ previous => exact earlier entry previous

-- RR-CLOSE assumes that the caller already admitted the statement identifiers
-- at this program point. Interpretation connects the exact syntax to a whole
-- row. It grants no premise for a split, a solver event, or an absent entry.
-- The Rust scope and typed atom tables still need independent conformance.
theorem scoped_weighted_sum {A : Type u} {R : OrderedRing A} (E : RatEmbedding R)
    (interpret : Fact → Valuation → Literal A) (context : Context Fact) (v : Valuation)
    (earlier : context.holds (fun f v => (interpret f v).holds R) v)
    (entries : List (Fact × WeightedRow A))
    (admitted : ∀ entry ∈ entries, entry.1 ∈ context ∧
      interpret entry.1 v = .row entry.2.row ∧ entry.2.validSign) :
    (weightedSum E (entries.map Prod.snd)).holds R := by
  apply weighted_sum_sound E
  intro entry member
  obtain ⟨reference, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨inScope, whole, sign⟩ := admitted reference present
  have proof := earlier reference.1 inScope
  change (interpret reference.1 v).holds R at proof
  rw [whole] at proof
  exact ⟨proof, sign⟩

-- Each new fact may use only the prefix before its introduction. A full
-- extension has the scope of the context on which it was checked.
inductive Context.Extension (interpret : Fact → Valuation → Prop) : Context Fact → Context Fact → Prop
  | done : Extension interpret context context
  | step (line : ∀ v, Context.holds interpret before v → interpret fact v)
      (rest : Extension interpret (fact :: before) result) : Extension interpret before result

theorem Context.Extension.sound {interpret : Fact → Valuation → Prop} {before result : Context Fact}
    (checked : Extension interpret before result) (v : Valuation) (given : before.holds interpret v) :
    result.holds interpret v := by
  induction checked with
  | done => exact given
  | step line _ ih => exact ih (Context.extend given (line v given))

-- As in R-POINT-02, the countermodel branch gets the exact negated owning
-- goal. The result of closing is the goal, and the extended context is local.
theorem close_with_local_rows {interpret : Fact → Valuation → Prop} {context result : Context Fact}
    {goal negated : Fact} (complement : ∀ v, interpret negated v ↔ ¬ interpret goal v)
    (arithmetic : Context.Extension interpret (negated :: context) result)
    (refute : ∀ v, result.holds interpret v → False) (v : Valuation) [Decidable (interpret goal v)]
    (given : context.holds interpret v) : interpret goal v := by
  by_cases g : interpret goal v
  · exact g
  · have negative := (complement v).mpr g
    have branch := arithmetic.sound v (Context.extend given negative)
    exact (refute v branch).elim

-- Bridge to ordinary ground replay when arithmetic only supplies rows.
theorem close_with_ground {Premises Rows Goal : Prop} [Decidable Goal]
    (arithmetic : Premises → ¬ Goal → Rows) (ground : Premises → Rows → ¬ Goal → False) : Premises → Goal := by
  intro given
  by_cases goal : Goal
  · exact goal
  · exact (ground given (arithmetic given goal) goal).elim

theorem close_comparison {A : Type u} (R : OrderedRing A) {cmp : Comparison} {a b : A}
    {Premises Rows : Prop}
    (arithmetic : Premises → (normalizeLiteral R cmp false a b).holds R → Rows)
    (ground : Premises → Rows → ¬ cmp.holds R a b → False) : Premises → cmp.holds R a b := by
  letI := cmp.decideHolds R a b
  exact close_with_ground (fun given negative =>
    arithmetic given ((normalize_literal_correct R cmp false a b).mpr negative)) ground

-- Controls for boundaries that distinguish Real replay from Int replay.
theorem zero_weight_drops_strictness {A : Type u} {R : OrderedRing A} (E : RatEmbedding R) (p : A) :
    (weightedSum E [⟨0, ⟨.gt, p⟩⟩]).relation = .eq := by
  apply (weighted_sum_eq_iff E _).mpr
  simp

theorem zero_residual_cannot_strengthen_weak {A : Type u} {R : OrderedRing A} (E : RatEmbedding R) :
    ¬ Relation.allowsResidual .ge .gt 0 := by
  intro certificate
  rcases certificate with positive | ⟨_, impossible⟩
  · have contradiction := E.positive.mpr positive
    rw [E.map_zero] at contradiction
    exact contradiction (R.le_refl _)
  · cases impossible

theorem strict_zero_contradicts {A : Type u} {R : OrderedRing A} (E : RatEmbedding R) :
    ¬ Relation.gt.holds R (E.value 0) := by
  intro impossible
  apply constant_contradiction E impossible
  apply E.nonpositive.mp
  rw [E.map_zero]
  exact R.le_refl _

theorem weak_zero_consistent {A : Type u} {R : OrderedRing A} (E : RatEmbedding R) :
    Relation.ge.holds R (E.value 0) := by
  change R.le R.zero (E.value 0)
  rw [E.map_zero]
  exact R.le_refl _

theorem product_with_zero_cannot_be_strict {A : Type u} (R : OrderedRing A) (p : A) :
    ¬ Relation.gt.holds R (R.mul p R.zero) := by
  intro positive
  change R.lt R.zero (R.mul p R.zero) at positive
  rw [R.mul_zero] at positive
  exact positive (R.le_refl _)

-- The motivating certificate uses 1/2 for each checked source bound.
theorem two_half_weights {A : Type u} {R : OrderedRing A} (E : RatEmbedding R) (x y : A)
    (sum : R.le R.one (R.add x y)) (difference : R.lt R.one (R.sub x y)) : R.lt R.one x := by
  let half : Rat := (1 : Rat) / 2
  let p := R.sub (R.add x y) R.one
  let q := R.sub (R.sub x y) R.one
  let t := R.sub x R.one
  let first : WeightedRow A := ⟨half, ⟨.ge, p⟩⟩
  let second : WeightedRow A := ⟨half, ⟨.gt, q⟩⟩
  have halfNonnegative : 0 ≤ half := by decide +kernel
  have halfNonzero : half ≠ 0 := by decide +kernel
  have halves : half + half = 1 := by decide +kernel
  have combined : R.add p q = R.add t t := by
    have commute (b : A) : R.add (R.add x b) (R.neg R.one) = R.add t b := by
      rw [R.add_assoc, R.add_comm b (R.neg R.one), ← R.add_assoc]
      rfl
    have pValue : p = R.add t y := commute y
    have qValue : q = R.add t (R.neg y) := commute (R.neg y)
    rw [pValue, qValue, R.add_assoc, ← R.add_assoc y t (R.neg y), R.add_comm y t,
      R.add_neg_cancel_right]
  have proof := weighted_sum_sound E [first, second] (fun entry member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨R.sub_nonneg.mpr sum, Or.inr halfNonnegative⟩
    · exact ⟨R.sub_pos.mpr difference, Or.inr halfNonnegative⟩)
  have tag : (weightedSum E [first, second]).relation = .gt := by
    simp [weightedSum, Row.add, WeightedRow.contribution, first, second, halfNonzero, Relation.sum]
  change (weightedSum E [first, second]).relation.holds R _ at proof
  rw [tag] at proof
  change R.lt R.zero (R.add (R.mul (E.value half) p) (R.add (R.mul (E.value half) q) R.zero)) at proof
  rw [R.add_zero, ← R.mul_add, combined, R.mul_add, ← R.add_mul, ← E.map_add, halves, E.map_one,
    R.mul_comm R.one t, R.mul_one] at proof
  exact R.sub_pos.mp proof

#print axioms RatEmbedding.map_lt
#print axioms RatEmbedding.eq_zero
#print axioms complement_correct
#print axioms normalize_comparison_correct
#print axioms normalize_literal_correct
#print axioms complement_weak
#print axioms complement_strict
#print axioms disequality_split
#print axioms WeightedRow.contribution_sound
#print axioms weighted_sum_sound
#print axioms weighted_sum_eq_iff
#print axioms weighted_sum_gt_iff
#print axioms weighted_sum_ge_iff
#print axioms equality_opposite
#print axioms residual_sound
#print axioms constant_row_correct
#print axioms constant_contradiction
#print axioms square_bound
#print axioms nonnegative_product
#print axioms positive_product
#print axioms equality_product
#print axioms antisymmetry
#print axioms scoped_weighted_sum
#print axioms Context.Extension.sound
#print axioms close_with_local_rows
#print axioms close_with_ground
#print axioms close_comparison
#print axioms zero_weight_drops_strictness
#print axioms zero_residual_cannot_strengthen_weak
#print axioms strict_zero_contradicts
#print axioms weak_zero_consistent
#print axioms product_with_zero_cannot_be_strict
#print axioms two_half_weights

end Caffeine.Arithmetic.RealRules
