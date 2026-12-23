import Arithmetic.RealSparse

namespace Caffeine.Arithmetic.RealDivision

open RealRules

-- RR-DIV. [SMTLIBReals27], Reals 2.7, :definition and :notes for /.
-- The field inverse law fixes ordinary division away from zero. Caffeine
-- selects zero at a zero divisor, including in literal certificate weights.
structure Inverses {A : Type u} (R : OrderedRing A) where
  inv : A → A
  is_inverse : ∀ {d}, d ≠ R.zero → R.mul d (inv d) = R.one

namespace Inverses

variable {A : Type u} {R : OrderedRing A} (I : Inverses R)

def reciprocal (d : A) : A :=
  letI := R.decideEq d R.zero
  if d = R.zero then R.zero else I.inv d

def divReal (n d : A) : A := R.mul n (I.reciprocal d)

theorem reciprocal_zero : I.reciprocal R.zero = R.zero := by
  simp [reciprocal]

theorem div_zero (n : A) : I.divReal n R.zero = R.zero := by
  rw [divReal, I.reciprocal_zero, R.mul_zero]

private theorem mul_reciprocal {d : A} (nonzero : d ≠ R.zero) :
    R.mul d (I.reciprocal d) = R.one := by
  simpa only [reciprocal, ite_eq_right nonzero] using I.is_inverse nonzero

theorem recompose (n : A) {d : A} (nonzero : d ≠ R.zero) :
    R.mul (I.divReal n d) d = n := by
  rw [divReal, R.mul_assoc, R.mul_comm (I.reciprocal d) d, I.mul_reciprocal nonzero, R.mul_one]

-- At a known nonzero divisor the native Real quotient is the unique value
-- satisfying recomposition. A guard supplies the chosen value elsewhere.
theorem quotient_unique {n d q : A} (nonzero : d ≠ R.zero) (equation : R.mul q d = n) :
    q = I.divReal n d := by
  calc
    q = R.mul q R.one := (R.mul_one q).symm
    _ = R.mul q (R.mul d (I.reciprocal d)) := by rw [I.mul_reciprocal nonzero]
    _ = I.divReal n d := by rw [← R.mul_assoc, equation, divReal]

-- [LeanRat435], Init.Data.Rat.Lemmas, inv_zero and inv_mul_cancel. A rational
-- inverse is a valid inverse of the embedded value, via the embedding laws.
theorem reciprocal_rat (E : RatEmbedding R) (d : Rat) :
    I.reciprocal (E.value d) = E.value (d⁻¹) := by
  by_cases zero : d = 0
  · subst d
    rw [Rat.inv_zero, E.map_zero, I.reciprocal_zero]
  · have nonzero : E.value d ≠ R.zero := fun h => zero (E.eq_zero.mp h)
    have unit : R.mul (E.value (d⁻¹)) (E.value d) = R.one := by
      rw [← E.map_mul, Rat.inv_mul_cancel d zero, E.map_one]
    simpa only [divReal, R.mul_comm R.one, R.mul_one] using (I.quotient_unique nonzero unit).symm

theorem literal_weight (E : RatEmbedding R) (n d : Rat) :
    I.divReal (E.value n) (E.value d) = E.value (n / d) := by
  rw [divReal, I.reciprocal_rat, Rat.div_def, E.map_mul]

theorem literal_weight_zero (n : Rat) : n / 0 = 0 := by
  rw [Rat.div_def, Rat.inv_zero, Rat.mul_zero]

-- The checked normalizer may scale by the reciprocal of either sign.
-- For a zero denominator it can directly use the empty polynomial.
theorem eval_scale (E : RatEmbedding R) (v : RealSparse.Valuation A)
    (p : RealSparse.Polynomial) (d : Rat) :
    RealSparse.Polynomial.eval E v (RealSparse.Polynomial.scale (d⁻¹) p) =
      I.divReal (RealSparse.Polynomial.eval E v p) (E.value d) := by
  rw [RealSparse.Polynomial.eval_scale, divReal, I.reciprocal_rat, R.mul_comm]

theorem eval_zero (E : RatEmbedding R) (v : RealSparse.Valuation A) (p : RealSparse.Polynomial) :
    RealSparse.Polynomial.eval E v [] = I.divReal (RealSparse.Polynomial.eval E v p) (E.value 0) := by
  rw [E.map_zero, I.div_zero]
  rfl

#print axioms reciprocal_zero
#print axioms div_zero
#print axioms recompose
#print axioms quotient_unique
#print axioms reciprocal_rat
#print axioms literal_weight
#print axioms literal_weight_zero
#print axioms eval_scale
#print axioms eval_zero

end Inverses

end Caffeine.Arithmetic.RealDivision
