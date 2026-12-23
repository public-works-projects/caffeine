import Arithmetic.Division

namespace Caffeine.Arithmetic.DivisionZero

open Division

-- [LeanIntDivision], Int.ediv/emod, Int.tdiv/tmod and Int.fdiv/fmod.
-- R-ARITH-06c chooses the same completion for all three pairs.
-- [SMTLIBInts27] leaves divisor zero unspecified; this is a specialization
-- of the existing model, independent of native SMT division at zero.
def model : Euclidean.Model where
  divZero := fun _ => 0
  modZero := id

theorem zero_values (c : Convention) (n : Int) : c.pair model n 0 = (0, n) := rfl

theorem zero_values_iff (c : Convention) (n q r : Int) :
    c.pair model n 0 = (q, r) ↔ q = 0 ∧ r = n := by
  rw [zero_values]
  constructor
  · intro equal
    exact ⟨(congrArg Prod.fst equal).symm, (congrArg Prod.snd equal).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem euclid_agrees (n d : Int) : Convention.euclid.pair model n d = (n / d, n % d) := by
  by_cases zero : d = 0
  · subst d
    simp [zero_values]
  · simpa only [Euclidean.Model.quotient, Euclidean.Model.remainder, ite_eq_right zero] using
      Division.euclid_agrees model n d

theorem trunc_agrees (n d : Int) :
    Convention.trunc.pair model n d = (n.tdiv d, n.tmod d) := by
  by_cases zero : d = 0
  · subst d
    simp [zero_values]
  · exact Division.trunc_agrees model n zero

theorem floor_agrees (n d : Int) :
    Convention.floor.pair model n d = (n.fdiv d, n.fmod d) := by
  by_cases zero : d = 0
  · subst d
    simp [zero_values]
  · exact Division.floor_agrees model n zero

theorem recompose (c : Convention) (n d : Int) :
    n = (c.pair model n d).1 * d + (c.pair model n d).2 := by
  cases c with
  | euclid =>
    rw [euclid_agrees]
    exact (Int.ediv_mul_add_emod n d).symm
  | trunc =>
    rw [trunc_agrees]
    exact (Int.tdiv_mul_add_tmod n d).symm
  | floor =>
    rw [floor_agrees]
    exact (Int.fdiv_mul_add_fmod n d).symm

-- Recomposition is unconditional. The old certificate with a strict
-- remainder interval still applies exactly when the divisor is nonzero.
theorem exact_pair_iff_nonzero (c : Convention) (n d : Int) :
    c.ExactPair n d (c.pair model n d) ↔ d ≠ 0 := by
  constructor
  · intro exactPair zero
    subst d
    exact zero_pair_is_not_a_certificate c n _ exactPair
  · exact c.pair_exact model n

#print axioms zero_values
#print axioms zero_values_iff
#print axioms euclid_agrees
#print axioms trunc_agrees
#print axioms floor_agrees
#print axioms recompose
#print axioms exact_pair_iff_nonzero

end Caffeine.Arithmetic.DivisionZero
