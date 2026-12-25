import Arithmetic.Rules

namespace Caffeine.Arithmetic

abbrev Context := List NormalizedLiteral

def Context.holds (context : Context) (values : Valuation) : Prop :=
  ∀ fact ∈ context, fact.holds values

theorem Context.extend {context : Context} {values : Valuation} {fact : NormalizedLiteral}
    (earlier : context.holds values) (latest : fact.holds values) :
    Context.holds (fact :: context) values := by
  intro entry mem
  cases mem with
  | head => exact latest
  | tail _ earlierMem => exact earlier entry earlierMem

abbrev InScope (context : Context) (row : Row) : Prop := NormalizedLiteral.row row ∈ context

-- This judgment represents checked steps. Membership refers to the current
-- scope, and the result index specifies the exact recomputed conclusion.
inductive Step (context : Context) : Row → Prop where
  | input {r : Row} (source : InScope context r) : Step context r
  | identity (a b : Expr) (normalized : (a.sub b).normalize = []) :
      Step context (.zero (a.sub b).normalize)
  | constant (c : Int) (sign : 0 ≤ c) : Step context (.nonnegative (Polynomial.constant c))
  | equalityBound {p : Polynomial} (source : InScope context (.zero p)) :
      Step context (.nonnegative p)
  | equalityOpposite {p : Polynomial} (source : InScope context (.zero p)) :
      Step context (.nonnegative (p.scale (-1)))
  | antisymmetry {p : Polynomial} (first : InScope context (.nonnegative p))
      (second : InScope context (.nonnegative (p.scale (-1)))) : Step context (.zero p)
  | linearBound (entries : List WeightedRow) (residual : Int) (sign : 0 ≤ residual)
      (sources : ∀ entry ∈ entries, InScope context entry.row ∧ entry.hasValidSign) :
      Step context (.nonnegative ((weightedSum entries).add (Polynomial.constant residual)))
  | linearEquality (entries : List WeightedRow)
      (sources : ∀ entry ∈ entries, InScope context entry.row ∧ entry.hasZeroContribution) :
      Step context (.zero (weightedSum entries))
  | round {source p : Polynomial} {r d : Int}
      (positive : 0 < d) (checked : source = (p.scale d).add (Polynomial.constant r))
      (premise : InScope context (.nonnegative source)) :
      Step context (.nonnegative (p.add (Polynomial.constant (r / d))))
  | square (p : Polynomial) : Step context (.nonnegative (p.multiply p))
  | nonnegativeProduct {p q : Polynomial} (left : InScope context (.nonnegative p))
      (right : InScope context (.nonnegative q)) : Step context (.nonnegative (p.multiply q))
  | equalityProduct {p : Polynomial} (q : Polynomial) (source : InScope context (.zero p)) :
      Step context (.zero (p.multiply q))

theorem Step.sound {context : Context} {result : Row} (checked : Step context result)
    (values : Valuation) (earlier : context.holds values) : result.holds values := by
  have premise (r : Row) (source : InScope context r) : r.holds values := earlier _ source
  cases checked with
  | input source => exact premise _ source
  | identity a b normalized =>
    change (a.sub b).normalize.eval values = 0
    rw [normalized]
    rfl
  | constant c sign => exact constant_bound values sign
  | equalityBound source => exact equality_to_bound values (premise _ source)
  | equalityOpposite source => exact equality_to_opposite_bound values (premise _ source)
  | antisymmetry left right => exact opposite_bounds_to_equality values (premise _ left) (premise _ right)
  | linearBound entries residual sign sources =>
    refine linear_bound_with_residual values entries (fun entry mem => ?_) sign
    have input := sources entry mem
    exact ⟨premise _ input.1, input.2⟩
  | linearEquality entries sources =>
    refine linear_equality values entries (fun entry mem => ?_)
    have input := sources entry mem
    exact ⟨premise _ input.1, input.2⟩
  | round positive coefficients source => exact round_residual values positive coefficients (premise _ source)
  | square p => exact square_bound values p
  | nonnegativeProduct left right => exact nonnegative_product values (premise _ left) (premise _ right)
  | equalityProduct q source => exact equality_product values (premise _ source)

-- A step extends only its own branch. A split requires one refutation for
-- each alternative of a disjunction already available in that branch.
inductive Refutation : Context → Prop where
  | negativeConstant {context : Context} {c : Int} (sign : c < 0)
      (source : InScope context (.nonnegative (Polynomial.constant c))) : Refutation context
  | nonzeroConstant {context : Context} {c : Int} (nonzero : c ≠ 0)
      (source : InScope context (.zero (Polynomial.constant c))) : Refutation context
  | step {context : Context} {row : Row} (step : Step context row)
      (next : Refutation (.row row :: context)) : Refutation context
  | split {context : Context} {left right : Row}
      (source : .split left right ∈ context) (first : Refutation (.row left :: context))
      (second : Refutation (.row right :: context)) : Refutation context

theorem Refutation.sound {context : Context} (checked : Refutation context) :
    ∀ values, context.holds values → False := by
  induction checked with
  | negativeConstant sign source =>
    intro values earlier
    have bound := earlier _ source
    change 0 ≤ (Polynomial.constant _).eval values at bound
    rw [Polynomial.eval_constant] at bound
    exact Int.not_lt_of_ge bound sign
  | nonzeroConstant nonzero source =>
    intro values earlier
    have equality := earlier _ source
    change (Polynomial.constant _).eval values = 0 at equality
    rw [Polynomial.eval_constant] at equality
    exact nonzero equality
  | step step _ next =>
    intro values earlier
    exact next values (Context.extend earlier (step.sound values earlier))
  | split source _ _ left right =>
    intro values earlier
    rcases earlier _ source with branch | branch
    · exact left values (Context.extend earlier branch)
    · exact right values (Context.extend earlier branch)

instance (relation : Comparison) (a b : Int) : Decidable (relation.holds a b) := by
  cases relation <;> unfold Comparison.holds <;> infer_instance

-- AR-CLOSE. The only discharged assumption is the checked negation of the
-- exact target. The refutation cannot export any of its branch-local rows.
theorem close_target {context : Context} {relation : Comparison} {a b : Expr}
    (refutation : Refutation (normalizeLiteral relation false a b :: context))
    (values : Valuation) (premises : context.holds values) : relation.holds (a.eval values) (b.eval values) := by
  by_cases result : relation.holds (a.eval values) (b.eval values)
  · exact result
  · have negative := (normalizeLiteral_correct values relation false a b).mpr result
    exact (refutation.sound values (Context.extend premises negative)).elim

-- The ordinary ground refuter can instead close the case after receiving
-- local rows. A countermodel would satisfy all its inputs and the negated goal.
theorem close_with_ground {Premises Goal Rows : Prop} [Decidable Goal]
    (arithmetic : Premises → ¬Goal → Rows)
    (ground : Premises → Rows → ¬Goal → False) : Premises → Goal := by
  intro premises
  by_cases goal : Goal
  · exact goal
  · exact (ground premises (arithmetic premises goal) goal).elim

end Caffeine.Arithmetic
