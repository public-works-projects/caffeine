import Arithmetic.RealRules.Relations

namespace Caffeine.Arithmetic.RealRules

variable {A : Type u} {R : OrderedRing A} (E : RatEmbedding R)

def Relation.sum : Relation → Relation → Relation
  | .gt, _ | _, .gt => .gt
  | .ge, _ | _, .ge => .ge
  | .eq, .eq => .eq

theorem Relation.sum_eq_iff (p q : Relation) : p.sum q = .eq ↔ p = .eq ∧ q = .eq := by
  cases p <;> cases q <;> simp [sum]

theorem Relation.sum_gt_iff (p q : Relation) : p.sum q = .gt ↔ p = .gt ∨ q = .gt := by
  cases p <;> cases q <;> simp [sum]

def Row.add (p q : Row A) : Row A := ⟨p.relation.sum q.relation, R.add p.value q.value⟩

theorem Row.add_sound {p q : Row A} (hp : p.holds R) (hq : q.holds R) :
    (p.add q (R := R)).holds R := by
  rcases p with ⟨p, a⟩
  rcases q with ⟨q, b⟩
  cases p <;> cases q <;> simp only [Row.add, Relation.sum, Row.holds, Relation.holds] at *
  · rw [hp, hq, R.zero_add]
  · rwa [hp, R.zero_add]
  · rwa [hp, R.zero_add]
  · rwa [hq, R.add_zero]
  · exact R.add_nonneg hp hq
  · exact R.add_pos_of_nonneg_of_pos hp hq
  · rwa [hq, R.add_zero]
  · exact R.add_pos_of_pos_of_nonneg hp hq
  · exact R.add_pos_of_pos_of_nonneg hp (R.le_of_lt hq)

structure WeightedRow (A : Type u) where
  weight : Rat
  row : Row A

def WeightedRow.validSign (entry : WeightedRow A) : Prop :=
  entry.row.relation = .eq ∨ 0 ≤ entry.weight

def WeightedRow.contribution (entry : WeightedRow A) : Row A :=
  ⟨if entry.weight = 0 then .eq else entry.row.relation,
    R.mul (E.value entry.weight) entry.row.value⟩

private theorem positive_weight {w : Rat} (nonneg : 0 ≤ w) (nonzero : w ≠ 0) :
    R.lt R.zero (E.value w) :=
  R.lt_of_le_of_ne (E.nonnegative.mpr nonneg) (fun eq => nonzero (E.eq_zero.mp eq.symm))

theorem WeightedRow.contribution_sound {entry : WeightedRow A}
    (proof : entry.row.holds R) (sign : entry.validSign) : (entry.contribution E).holds R := by
  unfold contribution Row.holds
  by_cases weightZero : entry.weight = 0
  · simp only [weightZero, ite_eq_left, E.map_zero, R.zero_mul, Relation.holds]
  rw [ite_eq_right weightZero]
  change entry.row.relation.holds R entry.row.value at proof
  cases kind : entry.row.relation with
  | eq =>
    rw [kind] at proof
    change entry.row.value = R.zero at proof
    change R.mul (E.value entry.weight) entry.row.value = R.zero
    rw [proof, R.mul_zero]
  | ge =>
    have nonneg := sign.resolve_left (by rw [kind]; intro eq; cases eq)
    rw [kind] at proof
    exact R.mul_nonneg (E.nonnegative.mpr nonneg) proof
  | gt =>
    have nonneg := sign.resolve_left (by rw [kind]; intro eq; cases eq)
    rw [kind] at proof
    exact R.pos_mul_pos (positive_weight E nonneg weightZero) proof

theorem WeightedRow.contribution_eq_iff (entry : WeightedRow A) :
    (entry.contribution E).relation = .eq ↔ entry.row.relation = .eq ∨ entry.weight = 0 := by
  by_cases zero : entry.weight = 0 <;> simp [contribution, zero]

theorem WeightedRow.contribution_gt_iff (entry : WeightedRow A) (valid : entry.validSign) :
    (entry.contribution E).relation = .gt ↔ entry.row.relation = .gt ∧ 0 < entry.weight := by
  by_cases zero : entry.weight = 0
  · simp only [contribution, ite_eq_left zero]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨_, positive⟩
      have impossible := E.positive.mpr positive
      rw [zero, E.map_zero] at impossible
      exact (impossible (R.le_refl _)).elim
  simp only [contribution, ite_eq_right zero]
  refine ⟨fun strict => ⟨strict, ?_⟩, And.left⟩
  have nonneg := valid.resolve_left (by rw [strict]; intro eq; cases eq)
  exact E.positive.mp (positive_weight E nonneg zero)

def weightedSum (entries : List (WeightedRow A)) : Row A :=
  entries.foldr (fun entry rest => (entry.contribution E).add rest (R := R)) ⟨.eq, R.zero⟩

-- RR-LIN. [AletheSpec], Rule 11, steps 3–5. Each entry must be valid,
-- including entries at weight zero. Zero weights contribute the zero tag.
theorem weighted_sum_sound (entries : List (WeightedRow A))
    (premises : ∀ entry ∈ entries, entry.row.holds R ∧ entry.validSign) :
    (weightedSum E entries).holds R := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    have h := premises head List.mem_cons_self
    have tailProof := ih (fun entry mem => premises entry (List.mem_cons_of_mem _ mem))
    exact Row.add_sound (WeightedRow.contribution_sound E h.1 h.2) tailProof

theorem weighted_sum_eq_iff (entries : List (WeightedRow A)) :
    (weightedSum E entries).relation = .eq ↔
      ∀ entry ∈ entries, entry.row.relation = .eq ∨ entry.weight = 0 := by
  induction entries with
  | nil => simp [weightedSum]
  | cons head tail ih =>
    change ((head.contribution E).relation.sum (weightedSum E tail).relation = .eq) ↔ _
    simp only [Relation.sum_eq_iff, WeightedRow.contribution_eq_iff, ih, List.forall_mem_cons]

theorem weighted_sum_gt_iff (entries : List (WeightedRow A))
    (valid : ∀ entry ∈ entries, entry.validSign) :
    (weightedSum E entries).relation = .gt ↔
      ∃ entry ∈ entries, entry.row.relation = .gt ∧ 0 < entry.weight := by
  induction entries with
  | nil => simp [weightedSum]
  | cons head tail ih =>
    have headValid := valid head List.mem_cons_self
    have tailValid := fun entry mem => valid entry (List.mem_cons_of_mem _ mem)
    change ((head.contribution E).relation.sum (weightedSum E tail).relation = .gt) ↔ _
    rw [Relation.sum_gt_iff, WeightedRow.contribution_gt_iff E head headValid, ih tailValid]
    constructor
    · rintro (headProof | ⟨entry, mem, proof⟩)
      · exact ⟨head, List.mem_cons_self, headProof⟩
      · exact ⟨entry, List.mem_cons_of_mem _ mem, proof⟩
    · rintro ⟨entry, mem, proof⟩
      cases mem with
      | head => exact .inl proof
      | tail _ inTail => exact .inr ⟨entry, inTail, proof⟩

theorem weighted_sum_ge_iff (entries : List (WeightedRow A))
    (valid : ∀ entry ∈ entries, entry.validSign) :
    (weightedSum E entries).relation = .ge ↔
      (¬ ∀ entry ∈ entries, entry.row.relation = .eq ∨ entry.weight = 0) ∧
      (¬ ∃ entry ∈ entries, entry.row.relation = .gt ∧ 0 < entry.weight) := by
  rw [← weighted_sum_eq_iff E entries, ← weighted_sum_gt_iff E entries valid]
  cases (weightedSum E entries).relation <;> simp

def Relation.allowsResidual (derived target : Relation) (c : Rat) : Prop :=
  match target with
  | .eq => derived = .eq ∧ c = 0
  | .ge => 0 ≤ c
  | .gt => 0 < c ∨ (c = 0 ∧ derived = .gt)

theorem Relation.impliesWeak {relation : Relation} {a : A} (h : relation.holds R a) :
    Relation.ge.holds R a := by
  cases relation with
  | eq =>
    change a = R.zero at h
    rw [h]
    exact R.le_refl _
  | ge => exact h
  | gt => exact R.le_of_lt h

theorem equality_opposite {a : A} (h : Relation.eq.holds R a) : Relation.eq.holds R (R.neg a) := by
  change a = R.zero at h
  change R.neg a = R.zero
  rw [h, R.neg_zero]

theorem residual_sound {source : Row A} {target : Relation} {c : Rat} (derived : source.holds R)
    (allowed : source.relation.allowsResidual target c) : target.holds R (R.add source.value (E.value c)) := by
  cases target with
  | eq =>
    obtain ⟨isEq, zero⟩ := allowed
    change source.relation.holds R source.value at derived
    rw [isEq] at derived
    change R.add source.value (E.value c) = R.zero
    rwa [zero, E.map_zero, R.add_zero]
  | ge => exact R.add_nonneg (Relation.impliesWeak derived) (E.nonnegative.mpr allowed)
  | gt =>
    rcases allowed with positive | ⟨zero, strict⟩
    · exact R.add_pos_of_nonneg_of_pos (Relation.impliesWeak derived) (E.positive.mpr positive)
    · change source.relation.holds R source.value at derived
      rw [strict] at derived
      rwa [zero, E.map_zero, R.add_zero]

theorem constant_row_correct (relation : Relation) (c : Rat) :
    relation.holds R (E.value c) ↔
      (match relation with | .eq => c = 0 | .ge => 0 ≤ c | .gt => 0 < c) := by
  cases relation with
  | eq => exact E.eq_zero
  | ge => exact E.nonnegative
  | gt => exact E.positive

def Relation.constantContradiction (relation : Relation) (c : Rat) : Prop :=
  match relation with
  | .eq => c ≠ 0
  | .ge => c < 0
  | .gt => c ≤ 0

theorem constant_contradiction {relation : Relation} {c : Rat} (h : relation.holds R (E.value c))
    (impossible : relation.constantContradiction c) : False := by
  cases relation with
  | eq => exact impossible (E.eq_zero.mp h)
  | ge => exact (E.negative.mpr impossible) h
  | gt => exact h (E.nonpositive.mpr impossible)

end Caffeine.Arithmetic.RealRules
