import Arithmetic.Sparse
import Arithmetic.RealRules.Linear

namespace Caffeine.Arithmetic.RealSparse

open RealRules

-- RR-NORM. [GregoireMahboubi2005], Grégoire and Mahboubi, TPHOLs 2005,
-- §3.2. Adapt reflection to sparse monomials with rational coefficients.
-- Reuse the integer model's monomial operations. Evaluation instead assigns
-- arbitrary carrier values to the same opaque atom IDs throughout a proof.
abbrev Monomial := Caffeine.Arithmetic.Monomial
abbrev Valuation (A : Type u) := Nat → A

private theorem one_mul {A : Type u} (R : OrderedRing A) (a : A) :
    R.mul R.one a = a := by
  rw [R.mul_comm, R.mul_one]

private theorem mul_left_comm {A : Type u} (R : OrderedRing A) (a b c : A) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

namespace Monomial

variable {A : Type u} (R : OrderedRing A)

abbrev insertAtom := Caffeine.Arithmetic.Monomial.insertAtom
abbrev multiply := Caffeine.Arithmetic.Monomial.multiply

def eval (values : Valuation A) : Monomial → A
  | [] => R.one
  | atom :: rest => R.mul (values atom) (eval values rest)

theorem eval_insertAtom (values : Valuation A) (atom : Nat) (m : Monomial) :
    eval R values (insertAtom atom m) = R.mul (values atom) (eval R values m) := by
  induction m with
  | nil => rfl
  | cons head rest ih =>
    change eval R values (if atom ≤ head then atom :: head :: rest else head :: insertAtom atom rest) = _
    by_cases first : atom ≤ head
    · rw [ite_eq_left first]
      rfl
    · rw [ite_eq_right first]
      change R.mul (values head) (eval R values (insertAtom atom rest)) =
        R.mul (values atom) (R.mul (values head) (eval R values rest))
      rw [ih, mul_left_comm R]

theorem eval_multiply (values : Valuation A) (a b : Monomial) :
    eval R values (multiply a b) = R.mul (eval R values a) (eval R values b) := by
  induction a with
  | nil => exact (one_mul R _).symm
  | cons atom rest ih =>
    change eval R values (insertAtom atom (multiply rest b)) =
      R.mul (R.mul (values atom) (eval R values rest)) (eval R values b)
    rw [eval_insertAtom, ih, R.mul_assoc]

end Monomial

abbrev Polynomial := List (Monomial × Rat)

namespace Polynomial

variable {A : Type u} {R : OrderedRing A} (E : RatEmbedding R)

def eval (values : Valuation A) : Polynomial → A
  | [] => R.zero
  | (m, c) :: rest => R.add (R.mul (E.value c) (Monomial.eval R values m)) (eval values rest)

def insert (m : Monomial) (c : Rat) : Polynomial → Polynomial
  | [] => if c = 0 then [] else [(m, c)]
  | (n, d) :: rest =>
    if c = 0 then (n, d) :: rest
    else if m = n then
      if c + d = 0 then rest else (m, c + d) :: rest
    else if compare m n = .lt then (m, c) :: (n, d) :: rest
    else (n, d) :: insert m c rest

def constant (c : Rat) : Polynomial := insert [] c []
def atom (i : Nat) : Polynomial := insert [i] 1 []
def add (a b : Polynomial) : Polynomial := a.foldr (fun (m, c) acc => insert m c acc) b
def scale (s : Rat) (p : Polynomial) : Polynomial :=
  p.foldr (fun (m, c) acc => insert m (s * c) acc) []
def subtract (a b : Polynomial) : Polynomial := add a (scale (-1) b)
def mulTerm (m : Monomial) (c : Rat) (p : Polynomial) : Polynomial :=
  p.foldr (fun (n, d) acc => insert (Monomial.multiply m n) (c * d) acc) []
def multiply (a b : Polynomial) : Polynomial :=
  a.foldr (fun (m, c) acc => add (mulTerm m c b) acc) []

theorem insert_cancel_head (m : Monomial) (c : Rat) (p : Polynomial) (nonzero : c ≠ 0) :
    insert m c ((m, -c) :: p) = p := by
  simp [insert, nonzero, Rat.add_neg_cancel]

theorem eval_insert (v : Valuation A) (m : Monomial) (c : Rat) (p : Polynomial) :
    eval E v (insert m c p) = R.add (R.mul (E.value c) (Monomial.eval R v m)) (eval E v p) := by
  induction p with
  | nil =>
    by_cases zero : c = 0 <;> simp [insert, eval, zero, E.map_zero, R.zero_mul, R.zero_add]
  | cons head rest ih =>
    rcases head with ⟨n, d⟩
    by_cases zero : c = 0
    · simp [insert, zero, E.map_zero, R.zero_mul, R.zero_add]
    by_cases same : m = n
    · subst n
      by_cases cancel : c + d = 0
      · rw [insert, ite_eq_right zero, ite_eq_left (rfl : m = m), ite_eq_left cancel]
        change eval E v rest =
          R.add (R.mul (E.value c) (Monomial.eval R v m))
            (R.add (R.mul (E.value d) (Monomial.eval R v m)) (eval E v rest))
        rw [← R.add_assoc, ← R.add_mul, ← E.map_add, cancel, E.map_zero, R.zero_mul, R.zero_add]
      · rw [insert, ite_eq_right zero, ite_eq_left (rfl : m = m), ite_eq_right cancel]
        change R.add (R.mul (E.value (c + d)) (Monomial.eval R v m)) (eval E v rest) =
          R.add (R.mul (E.value c) (Monomial.eval R v m))
            (R.add (R.mul (E.value d) (Monomial.eval R v m)) (eval E v rest))
        rw [E.map_add, R.add_mul, R.add_assoc]
    · by_cases first : compare m n = .lt
      · rw [insert, ite_eq_right zero, ite_eq_right same, ite_eq_left first]
        rfl
      · rw [insert, ite_eq_right zero, ite_eq_right same, ite_eq_right first]
        change R.add (R.mul (E.value d) (Monomial.eval R v n)) (eval E v (insert m c rest)) =
          R.add (R.mul (E.value c) (Monomial.eval R v m))
            (R.add (R.mul (E.value d) (Monomial.eval R v n)) (eval E v rest))
        rw [ih, ← R.add_assoc, R.add_comm (R.mul (E.value d) (Monomial.eval R v n)), R.add_assoc]

theorem eval_constant (v : Valuation A) (c : Rat) : eval E v (constant c) = E.value c := by
  rw [constant, eval_insert]
  change R.add (R.mul (E.value c) R.one) R.zero = E.value c
  rw [R.mul_one, R.add_zero]

theorem eval_atom (v : Valuation A) (i : Nat) : eval E v (atom i) = v i := by
  rw [atom, eval_insert]
  change R.add (R.mul (E.value 1) (R.mul (v i) R.one)) R.zero = v i
  rw [E.map_one, R.mul_one, one_mul R, R.add_zero]

theorem eval_add (v : Valuation A) (a b : Polynomial) :
    eval E v (add a b) = R.add (eval E v a) (eval E v b) := by
  induction a with
  | nil => exact (R.zero_add _).symm
  | cons head rest ih =>
    rcases head with ⟨m, c⟩
    change eval E v (insert m c (add rest b)) =
      R.add (R.add (R.mul (E.value c) (Monomial.eval R v m)) (eval E v rest)) (eval E v b)
    rw [eval_insert, ih, R.add_assoc]

theorem eval_scale (v : Valuation A) (s : Rat) (p : Polynomial) :
    eval E v (scale s p) = R.mul (E.value s) (eval E v p) := by
  induction p with
  | nil => exact (R.mul_zero _).symm
  | cons head rest ih =>
    rcases head with ⟨m, c⟩
    change eval E v (insert m (s * c) (scale s rest)) =
      R.mul (E.value s) (R.add (R.mul (E.value c) (Monomial.eval R v m)) (eval E v rest))
    rw [eval_insert, ih, E.map_mul, R.mul_add, R.mul_assoc]

theorem eval_subtract (v : Valuation A) (a b : Polynomial) :
    eval E v (subtract a b) = R.sub (eval E v a) (eval E v b) := by
  rw [subtract, eval_add, eval_scale, E.map_neg, E.map_one, R.neg_mul, one_mul R, OrderedRing.sub]

private theorem mul_swap_middle (a b c d : A) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := calc
  _ = R.mul a (R.mul b (R.mul c d)) := R.mul_assoc ..
  _ = R.mul a (R.mul c (R.mul b d)) := congrArg (R.mul a) (mul_left_comm R b c d)
  _ = _ := (R.mul_assoc ..).symm

theorem eval_mulTerm (v : Valuation A) (m : Monomial) (c : Rat) (p : Polynomial) :
    eval E v (mulTerm m c p) = R.mul (R.mul (E.value c) (Monomial.eval R v m)) (eval E v p) := by
  induction p with
  | nil => exact (R.mul_zero _).symm
  | cons head rest ih =>
    rcases head with ⟨n, d⟩
    change eval E v (insert (Monomial.multiply m n) (c * d) (mulTerm m c rest)) =
      R.mul (R.mul (E.value c) (Monomial.eval R v m))
        (R.add (R.mul (E.value d) (Monomial.eval R v n)) (eval E v rest))
    rw [eval_insert, ih, Monomial.eval_multiply, E.map_mul, R.mul_add]
    rw [mul_swap_middle (E.value c) (E.value d) (Monomial.eval R v m) (Monomial.eval R v n)]

theorem eval_multiply (v : Valuation A) (a b : Polynomial) :
    eval E v (multiply a b) = R.mul (eval E v a) (eval E v b) := by
  induction a with
  | nil => exact (R.zero_mul _).symm
  | cons head rest ih =>
    rcases head with ⟨m, c⟩
    change eval E v (add (mulTerm m c b) (multiply rest b)) =
      R.mul (R.add (R.mul (E.value c) (Monomial.eval R v m)) (eval E v rest)) (eval E v b)
    rw [eval_add, eval_mulTerm, ih, R.add_mul]

-- RR-LIN. A checked polynomial difference supplies the scalar shift
-- consumed by the ordered carrier's residual rule.
theorem eval_constant_residual (v : Valuation A) {target source : Polynomial} {delta : Rat}
    (checked : subtract target source = constant delta) :
    eval E v target = R.add (eval E v source) (E.value delta) := by
  have residual := eval_subtract E v target source
  rw [checked, eval_constant] at residual
  calc
    eval E v target = R.add (R.sub (eval E v target) (eval E v source)) (eval E v source) := by
      rw [OrderedRing.sub, R.add_assoc, R.neg_add, R.add_zero]
    _ = _ := by rw [← residual, R.add_comm]

theorem eval_residual_sound (v : Valuation A) {target source : Polynomial}
    {wanted proved : Relation} {delta : Rat} (checked : subtract target source = constant delta)
    (derived : proved.holds R (eval E v source)) (allowed : proved.allowsResidual wanted delta) :
    wanted.holds R (eval E v target) := by
  rw [eval_constant_residual E v checked]
  exact RealRules.residual_sound E (source := ⟨proved, eval E v source⟩) derived allowed

end Polynomial

inductive Expr where
  | literal (value : Rat)
  | atom (index : Nat)
  | add (left right : Expr)
  | neg (value : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)

namespace Expr

variable {A : Type u} {R : OrderedRing A} (E : RatEmbedding R)

def eval (v : Valuation A) : Expr → A
  | .literal c => E.value c
  | .atom i => v i
  | .add a b => R.add (eval v a) (eval v b)
  | .neg a => R.neg (eval v a)
  | .sub a b => R.sub (eval v a) (eval v b)
  | .mul a b => R.mul (eval v a) (eval v b)

def normalize : Expr → Polynomial
  | .literal c => Polynomial.constant c
  | .atom i => Polynomial.atom i
  | .add a b => a.normalize.add b.normalize
  | .neg a => a.normalize.scale (-1)
  | .sub a b => a.normalize.subtract b.normalize
  | .mul a b => a.normalize.multiply b.normalize

theorem norm_correct (v : Valuation A) (e : Expr) :
    e.normalize.eval E v = e.eval E v := by
  induction e with
  | literal c => exact Polynomial.eval_constant E v c
  | atom i => exact Polynomial.eval_atom E v i
  | add a b left right =>
    change (a.normalize.add b.normalize).eval E v = R.add (a.eval E v) (b.eval E v)
    rw [Polynomial.eval_add, left, right]
  | neg a ih =>
    change (a.normalize.scale (-1)).eval E v = R.neg (a.eval E v)
    rw [Polynomial.eval_scale, ih, E.map_neg, E.map_one, R.neg_mul, one_mul R]
  | sub a b left right =>
    change (a.normalize.subtract b.normalize).eval E v = R.sub (a.eval E v) (b.eval E v)
    rw [Polynomial.eval_subtract, left, right]
  | mul a b left right =>
    change (a.normalize.multiply b.normalize).eval E v = R.mul (a.eval E v) (b.eval E v)
    rw [Polynomial.eval_multiply, left, right]

theorem norm_zero_sub (v : Valuation A) {a b : Expr} (checked : (a.sub b).normalize = []) :
    a.eval E v = b.eval E v := by
  have identity := norm_correct E v (a.sub b)
  rw [checked] at identity
  exact R.sub_eq_zero.mp identity.symm

end Expr

theorem fractional_coefficients_cancel :
    (Expr.sub (.add (.mul (.literal (1 / 2)) (.atom 0)) (.mul (.literal (1 / 3)) (.atom 0)))
      (.mul (.literal (5 / 6)) (.atom 0))).normalize = [] := by decide +kernel

theorem repeated_factors_are_retained :
    (Expr.mul (.atom 1) (.mul (.atom 0) (.atom 1))).normalize = [([0, 1, 1], 1)] := by decide +kernel

theorem different_fractions_do_not_cancel :
    (Expr.sub (.literal (1 / 3)) (.literal (1 / 4))).normalize = [([], 1 / 12)] := by decide +kernel

#print axioms Monomial.eval_insertAtom
#print axioms Monomial.eval_multiply
#print axioms Polynomial.insert_cancel_head
#print axioms Polynomial.eval_insert
#print axioms Polynomial.eval_constant
#print axioms Polynomial.eval_atom
#print axioms Polynomial.eval_add
#print axioms Polynomial.eval_scale
#print axioms Polynomial.eval_subtract
#print axioms Polynomial.eval_mulTerm
#print axioms Polynomial.eval_multiply
#print axioms Polynomial.eval_constant_residual
#print axioms Polynomial.eval_residual_sound
#print axioms Expr.norm_correct
#print axioms Expr.norm_zero_sub
#print axioms fractional_coefficients_cancel
#print axioms repeated_factors_are_retained
#print axioms different_fractions_do_not_cancel

end Caffeine.Arithmetic.RealSparse
