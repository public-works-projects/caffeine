import Std

namespace Caffeine.Arithmetic

abbrev Valuation := Nat → Int
abbrev Monomial := List Nat

namespace Monomial

def eval (values : Valuation) : Monomial → Int
  | [] => 1
  | atom :: rest => values atom * eval values rest

def insertAtom (atom : Nat) : Monomial → Monomial
  | [] => [atom]
  | head :: rest =>
    if atom ≤ head then atom :: head :: rest else head :: insertAtom atom rest

def multiply (a b : Monomial) : Monomial := a.foldr insertAtom b

theorem eval_insertAtom (values : Valuation) (atom : Nat) (m : Monomial) :
    eval values (insertAtom atom m) = values atom * eval values m := by
  induction m with
  | nil => rfl
  | cons head rest ih =>
    by_cases first : atom ≤ head
    · rw [insertAtom, ite_eq_left first]
      rfl
    · rw [insertAtom, ite_eq_right first]
      change values head * eval values (insertAtom atom rest) =
        values atom * (values head * eval values rest)
      rw [ih, Int.mul_left_comm]

theorem eval_multiply (values : Valuation) (a b : Monomial) :
    eval values (multiply a b) = eval values a * eval values b := by
  induction a with
  | nil => exact (Int.one_mul _).symm
  | cons atom rest ih =>
    change eval values (insertAtom atom (multiply rest b)) =
      (values atom * eval values rest) * eval values b
    rw [eval_insertAtom, ih, Int.mul_assoc]

end Monomial

abbrev Polynomial := List (Monomial × Int)

namespace Polynomial

def eval (values : Valuation) : Polynomial → Int
  | [] => 0
  | (m, c) :: rest => c * Monomial.eval values m + eval values rest

def insert (m : Monomial) (c : Int) : Polynomial → Polynomial
  | [] => if c = 0 then [] else [(m, c)]
  | (n, d) :: rest =>
    if c = 0 then (n, d) :: rest
    else if m = n then
      if c + d = 0 then rest else (m, c + d) :: rest
    else if compare m n = .lt then (m, c) :: (n, d) :: rest
    else (n, d) :: insert m c rest

def constant (c : Int) : Polynomial := insert [] c []
def atom (i : Nat) : Polynomial := insert [i] 1 []
def add (a b : Polynomial) : Polynomial := a.foldr (fun (m, c) acc => insert m c acc) b
def scale (s : Int) (p : Polynomial) : Polynomial :=
  p.foldr (fun (m, c) acc => insert m (s * c) acc) []
def subtract (a b : Polynomial) : Polynomial := add a (scale (-1) b)
def mulTerm (m : Monomial) (c : Int) (p : Polynomial) : Polynomial :=
  p.foldr (fun (n, d) acc => insert (Monomial.multiply m n) (c * d) acc) []
def multiply (a b : Polynomial) : Polynomial :=
  a.foldr (fun (m, c) acc => add (mulTerm m c b) acc) []

theorem eval_insert (values : Valuation) (m : Monomial) (c : Int) (p : Polynomial) :
    eval values (insert m c p) = c * Monomial.eval values m + eval values p := by
  induction p with
  | nil =>
    by_cases zero : c = 0
    · simp [insert, eval, zero]
    · simp [insert, eval, zero]
  | cons head rest ih =>
    rcases head with ⟨n, d⟩
    by_cases zero : c = 0
    · simp [insert, zero]
    by_cases same : m = n
    · subst n
      by_cases cancel : c + d = 0
      · rw [insert, ite_eq_right zero, ite_eq_left (rfl : m = m), ite_eq_left cancel]
        change eval values rest = c * Monomial.eval values m + (d * Monomial.eval values m + eval values rest)
        rw [← Int.add_assoc, ← Int.add_mul, cancel, Int.zero_mul, Int.zero_add]
      · rw [insert, ite_eq_right zero, ite_eq_left (rfl : m = m), ite_eq_right cancel]
        change (c + d) * Monomial.eval values m + eval values rest =
          c * Monomial.eval values m + (d * Monomial.eval values m + eval values rest)
        rw [Int.add_mul, Int.add_assoc]
    · by_cases first : compare m n = .lt
      · rw [insert, ite_eq_right zero, ite_eq_right same, ite_eq_left first]
        rfl
      · rw [insert, ite_eq_right zero, ite_eq_right same, ite_eq_right first]
        change d * Monomial.eval values n + eval values (insert m c rest) =
          c * Monomial.eval values m + (d * Monomial.eval values n + eval values rest)
        rw [ih]
        rw [Int.add_left_comm]

theorem eval_constant (values : Valuation) (c : Int) : eval values (constant c) = c := by
  rw [constant, eval_insert]
  exact (Int.add_zero _).trans (Int.mul_one _)

theorem eval_atom (values : Valuation) (i : Nat) : eval values (atom i) = values i := by
  rw [atom, eval_insert]
  change 1 * (values i * 1) + 0 = values i
  rw [Int.one_mul, Int.mul_one, Int.add_zero]

theorem eval_add (values : Valuation) (a b : Polynomial) :
    eval values (add a b) = eval values a + eval values b := by
  induction a with
  | nil => exact (Int.zero_add _).symm
  | cons head rest ih =>
    rcases head with ⟨m, c⟩
    change eval values (insert m c (add rest b)) =
      (c * Monomial.eval values m + eval values rest) + eval values b
    rw [eval_insert, ih, Int.add_assoc]

theorem eval_scale (values : Valuation) (s : Int) (p : Polynomial) :
    eval values (scale s p) = s * eval values p := by
  induction p with
  | nil => exact (Int.mul_zero _).symm
  | cons head rest ih =>
    rcases head with ⟨m, c⟩
    change eval values (insert m (s * c) (scale s rest)) =
      s * (c * Monomial.eval values m + eval values rest)
    rw [eval_insert, ih, Int.mul_add, Int.mul_assoc]

theorem eval_subtract (values : Valuation) (a b : Polynomial) :
    eval values (subtract a b) = eval values a - eval values b := by
  rw [subtract, eval_add, eval_scale, Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg]

theorem eval_mulTerm (values : Valuation) (m : Monomial) (c : Int) (p : Polynomial) :
    eval values (mulTerm m c p) = (c * Monomial.eval values m) * eval values p := by
  induction p with
  | nil => exact (Int.mul_zero _).symm
  | cons head rest ih =>
    rcases head with ⟨n, d⟩
    change eval values (insert (Monomial.multiply m n) (c * d) (mulTerm m c rest)) =
      (c * Monomial.eval values m) * (d * Monomial.eval values n + eval values rest)
    rw [eval_insert, ih, Monomial.eval_multiply, Int.mul_add]
    have swapMiddle (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := calc
      a * b * (c * d) = a * (b * (c * d)) := Int.mul_assoc ..
      _ = a * (c * (b * d)) := congrArg (a * ·) (Int.mul_left_comm ..)
      _ = a * c * (b * d) := (Int.mul_assoc ..).symm
    rw [swapMiddle c d (Monomial.eval values m) (Monomial.eval values n)]

theorem eval_multiply (values : Valuation) (a b : Polynomial) :
    eval values (multiply a b) = eval values a * eval values b := by
  induction a with
  | nil => exact (Int.zero_mul _).symm
  | cons head rest ih =>
    rcases head with ⟨m, c⟩
    change eval values (add (mulTerm m c b) (multiply rest b)) =
      (c * Monomial.eval values m + eval values rest) * eval values b
    rw [eval_add, eval_mulTerm, ih, Int.add_mul]

end Polynomial

inductive Expr where
  | literal (value : Int)
  | atom (index : Nat)
  | add (left right : Expr)
  | neg (value : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)

namespace Expr

def eval (values : Valuation) : Expr → Int
  | .literal c => c
  | .atom i => values i
  | .add a b => eval values a + eval values b
  | .neg a => -eval values a
  | .sub a b => eval values a - eval values b
  | .mul a b => eval values a * eval values b

def normalize : Expr → Polynomial
  | .literal c => Polynomial.constant c
  | .atom i => Polynomial.atom i
  | .add a b => a.normalize.add b.normalize
  | .neg a => a.normalize.scale (-1)
  | .sub a b => a.normalize.subtract b.normalize
  | .mul a b => a.normalize.multiply b.normalize

-- [GregoireMahboubi2005], Grégoire and Mahboubi, TPHOLs 2005, §3.2.
-- We prove the reflection invariant using a list of sparse monomials.
-- AR-NORM. The shared valuation interprets each opaque Core atom by its ID.
-- Soundness does not require distinct atoms to have different values.
theorem norm_correct (values : Valuation) (e : Expr) :
    e.normalize.eval values = e.eval values := by
  induction e with
  | literal c => exact Polynomial.eval_constant _ _
  | atom i => exact Polynomial.eval_atom _ _
  | add a b left right =>
    change (a.normalize.add b.normalize).eval values = a.eval values + b.eval values
    rw [Polynomial.eval_add, left, right]
  | neg a ih =>
    change (a.normalize.scale (-1)).eval values = -a.eval values
    rw [Polynomial.eval_scale, ih, Int.neg_mul, Int.one_mul]
  | sub a b left right =>
    change (a.normalize.subtract b.normalize).eval values = a.eval values - b.eval values
    rw [Polynomial.eval_subtract, left, right]
  | mul a b left right =>
    change (a.normalize.multiply b.normalize).eval values = a.eval values * b.eval values
    rw [Polynomial.eval_multiply, left, right]

theorem norm_zero_sub (values : Valuation) {a b : Expr}
    (checked : (a.sub b).normalize = []) : a.eval values = b.eval values := by
  have identity := norm_correct values (a.sub b)
  rw [checked] at identity
  exact Int.sub_eq_zero.mp identity.symm

end Expr
end Caffeine.Arithmetic
