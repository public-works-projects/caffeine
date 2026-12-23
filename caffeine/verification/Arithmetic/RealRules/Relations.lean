import Arithmetic.RealRules.Order

namespace Caffeine.Arithmetic.RealRules

inductive Relation where
  | eq
  | ge
  | gt
  deriving DecidableEq

def Relation.holds (R : OrderedRing A) : Relation → A → Prop
  | .eq, p => p = R.zero
  | .ge, p => R.le R.zero p
  | .gt, p => R.lt R.zero p

structure Row (A : Type u) where
  relation : Relation
  value : A

def Row.holds (R : OrderedRing A) (r : Row A) : Prop := r.relation.holds R r.value

inductive Literal (A : Type u) where
  | row (r : Row A)
  | split (left right : Row A)

def Literal.holds (R : OrderedRing A) : Literal A → Prop
  | .row r => r.holds R
  | .split l r => l.holds R ∨ r.holds R

inductive Comparison where
  | le | lt | ge | gt | eq | ne

def Comparison.holds (R : OrderedRing A) : Comparison → A → A → Prop
  | .le, a, b => R.le a b
  | .lt, a, b => R.lt a b
  | .ge, a, b => R.le b a
  | .gt, a, b => R.lt b a
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b

def Comparison.complement : Comparison → Comparison
  | .le => .gt
  | .lt => .ge
  | .ge => .lt
  | .gt => .le
  | .eq => .ne
  | .ne => .eq

variable {A : Type u} (R : OrderedRing A)

def Comparison.decideHolds (cmp : Comparison) (a b : A) : Decidable (cmp.holds R a b) := by
  letI : Decidable (a = b) := R.decideEq a b
  cases cmp <;> unfold Comparison.holds <;> infer_instance

theorem complement_correct (c : Comparison) (a b : A) :
    c.complement.holds R a b ↔ ¬ c.holds R a b := by
  cases c with
  | le | ge | eq => rfl
  | lt | gt => exact R.not_lt.symm
  | ne =>
    refine ⟨fun eq ne => ne eq, fun notNe => ?_⟩
    letI : Decidable (a = b) := R.decideEq a b
    by_cases eq : a = b
    · exact eq
    · exact (notNe eq).elim

def Comparison.normalize (cmp : Comparison) (a b : A) : Literal A :=
  match cmp with
  | .le => .row ⟨.ge, R.sub b a⟩
  | .lt => .row ⟨.gt, R.sub b a⟩
  | .ge => .row ⟨.ge, R.sub a b⟩
  | .gt => .row ⟨.gt, R.sub a b⟩
  | .eq => .row ⟨.eq, R.sub a b⟩
  | .ne => .split ⟨.gt, R.sub a b⟩ ⟨.gt, R.sub b a⟩

theorem disequality_split {a b : A} : (R.lt b a ∨ R.lt a b) ↔ a ≠ b := by
  refine ⟨fun h => h.elim (fun lt => (R.ne_of_lt lt).symm) (R.ne_of_lt), fun ne => ?_⟩
  rcases R.le_total a b with ab | ba
  · exact .inr (R.lt_of_le_of_ne ab ne)
  · exact .inl (R.lt_of_le_of_ne ba ne.symm)

-- RR-REL. Order orientation and polarity use translation in the carrier.
-- No integer shift enters a strict row. A disequality stays disjunctive.
-- [AletheSpec], Rule 11, steps 1–2.
theorem normalize_comparison_correct (cmp : Comparison) (a b : A) :
    (cmp.normalize R a b).holds R ↔ cmp.holds R a b := by
  cases cmp <;>
    simp only [Comparison.normalize, Literal.holds, Row.holds, Relation.holds,
      Comparison.holds, R.sub_nonneg, R.sub_pos, R.sub_eq_zero, disequality_split R]

def normalizeLiteral (cmp : Comparison) (polarity : Bool) (a b : A) : Literal A :=
  (if polarity then cmp else cmp.complement).normalize R a b

theorem normalize_literal_correct (cmp : Comparison) (polarity : Bool) (a b : A) :
    (normalizeLiteral R cmp polarity a b).holds R ↔
      (if polarity then cmp.holds R a b else ¬ cmp.holds R a b) := by
  cases polarity with
  | false => exact (normalize_comparison_correct R cmp.complement a b).trans (complement_correct R cmp a b)
  | true => exact normalize_comparison_correct R cmp a b

theorem complement_weak {p : A} : ¬ Relation.ge.holds R p ↔ Relation.gt.holds R (R.neg p) :=
  R.neg_pos.symm

theorem complement_strict {p : A} : ¬ Relation.gt.holds R p ↔ Relation.ge.holds R (R.neg p) :=
  R.not_lt.trans R.neg_nonneg.symm

-- RR-POLY. Cone operations on evaluated real polynomials.
-- [RocqMicromega91], Positivstellensatz refutations.
theorem square_bound (p : A) : Relation.ge.holds R (R.mul p p) := R.square_nonneg p

theorem nonnegative_product {p q : A} (pNonneg : Relation.ge.holds R p)
    (qNonneg : Relation.ge.holds R q) : Relation.ge.holds R (R.mul p q) :=
  R.mul_nonneg pNonneg qNonneg

theorem positive_product {p q : A} (pPos : Relation.gt.holds R p)
    (qPos : Relation.gt.holds R q) : Relation.gt.holds R (R.mul p q) :=
  R.pos_mul_pos pPos qPos

theorem equality_product {p q : A} (pZero : Relation.eq.holds R p) :
    Relation.eq.holds R (R.mul p q) := by
  change p = R.zero at pZero
  change R.mul p q = R.zero
  rw [pZero, R.zero_mul]

theorem antisymmetry {p : A} (first : Relation.ge.holds R p)
    (opposite : Relation.ge.holds R (R.neg p)) : Relation.eq.holds R p :=
  R.le_antisymm (R.neg_nonneg.mp opposite) first

end Caffeine.Arithmetic.RealRules
