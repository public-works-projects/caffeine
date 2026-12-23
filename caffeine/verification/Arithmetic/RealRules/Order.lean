import Init.Data.Rat.Lemmas

namespace Caffeine.Arithmetic.RealRules

-- R-ARITH-07 uses the ordered-ring fragment of the Real interpretation in
-- [SMTLIBReals27]. This interface gives ordinary ring and order laws as
-- parameters. The rules do not need division, completeness, or Archimedeanness.
structure OrderedRing (A : Type u) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  le : A → A → Prop
  decideLe : (a b : A) → Decidable (le a b)
  zero_ne_one : zero ≠ one
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  neg_add : ∀ a, add (neg a) a = zero
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_right : ∀ {a b}, le a b → ∀ c, le (add a c) (add b c)
  mul_lt_mul_right_of_pos : ∀ {a b c}, (¬le b a) → (¬le c zero) → ¬le (mul b c) (mul a c)

namespace OrderedRing

variable {A : Type u} (R : OrderedRing A)

def lt (a b : A) : Prop := ¬ R.le b a

def sub (a b : A) : A := R.add a (R.neg b)

instance (a b : A) : Decidable (R.le a b) := R.decideLe a b

instance (a b : A) : Decidable (R.lt a b) := by
  unfold lt
  infer_instance

theorem not_lt {a b : A} : ¬ R.lt a b ↔ R.le b a := by
  unfold lt
  refine ⟨fun h => ?_, fun h notLe => notLe h⟩
  by_cases le : R.le b a
  · exact le
  · exact (h le).elim

theorem le_of_lt {a b : A} (h : R.lt a b) : R.le a b :=
  (R.le_total a b).resolve_right h

theorem ne_of_lt {a b : A} (h : R.lt a b) : a ≠ b := by
  rintro rfl
  exact h (R.le_refl a)

theorem lt_of_le_of_ne {a b : A} (h : R.le a b) (ne : a ≠ b) : R.lt a b :=
  fun opposite => ne (R.le_antisymm h opposite)

def decideEq (a b : A) : Decidable (a = b) :=
  if h : R.le a b then
    if h' : R.le b a then isTrue (R.le_antisymm h h')
    else isFalse (fun e => h' (e ▸ R.le_refl a))
  else isFalse (fun e => h (e ▸ R.le_refl a))

theorem zero_add (a : A) : R.add R.zero a = a := by
  rw [R.add_comm, R.add_zero]

theorem add_neg (a : A) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add]

theorem add_neg_cancel_right (a b : A) : R.add (R.add a b) (R.neg b) = a := by
  rw [R.add_assoc, R.add_neg, R.add_zero]

theorem add_right_cancel {a b : A} (c : A) (h : R.add a c = R.add b c) : a = b := by
  simpa only [R.add_neg_cancel_right] using congrArg (fun d => R.add d (R.neg c)) h

theorem neg_neg (a : A) : R.neg (R.neg a) = a :=
  R.add_right_cancel (R.neg a) ((R.neg_add (R.neg a)).trans (R.add_neg a).symm)

theorem neg_zero : R.neg R.zero = R.zero := by
  simpa only [R.add_zero] using R.neg_add R.zero

theorem le_add_right_iff {a b : A} (c : A) : R.le (R.add a c) (R.add b c) ↔ R.le a b := by
  refine ⟨fun h => ?_, fun h => R.add_le_add_right h c⟩
  simpa only [R.add_neg_cancel_right] using R.add_le_add_right h (R.neg c)

theorem sub_nonneg {a b : A} : R.le R.zero (R.sub a b) ↔ R.le b a := by
  rw [sub, ← R.add_neg b, R.le_add_right_iff]

theorem sub_pos {a b : A} : R.lt R.zero (R.sub a b) ↔ R.lt b a := by
  rw [lt, lt, sub, ← R.add_neg b, R.le_add_right_iff]

theorem sub_eq_zero {a b : A} : R.sub a b = R.zero ↔ a = b := by
  refine ⟨fun h => R.add_right_cancel (R.neg b) (h.trans (R.add_neg b).symm), ?_⟩
  rintro rfl
  exact R.add_neg a

theorem neg_nonneg {a : A} : R.le R.zero (R.neg a) ↔ R.le a R.zero := by
  simpa only [sub, R.zero_add] using (R.sub_nonneg (a := R.zero) (b := a))

theorem neg_pos {a : A} : R.lt R.zero (R.neg a) ↔ R.lt a R.zero := by
  simpa only [sub, R.zero_add] using (R.sub_pos (a := R.zero) (b := a))

theorem le_add_of_nonneg_right {a b : A} (hb : R.le R.zero b) : R.le a (R.add a b) := by
  have h := R.add_le_add_right hb a
  rwa [R.zero_add, R.add_comm b a] at h

theorem add_nonneg {a b : A} (ha : R.le R.zero a) (hb : R.le R.zero b) : R.le R.zero (R.add a b) :=
  R.le_trans ha (R.le_add_of_nonneg_right hb)

theorem add_pos_of_pos_of_nonneg {a b : A} (ha : R.lt R.zero a) (hb : R.le R.zero b) :
    R.lt R.zero (R.add a b) :=
  fun opposite => ha (R.le_trans (R.le_add_of_nonneg_right hb) opposite)

theorem add_pos_of_nonneg_of_pos {a b : A} (ha : R.le R.zero a) (hb : R.lt R.zero b) :
    R.lt R.zero (R.add a b) := by
  rw [R.add_comm]
  exact R.add_pos_of_pos_of_nonneg hb ha

theorem mul_zero (a : A) : R.mul a R.zero = R.zero := by
  apply R.add_right_cancel (R.mul a R.zero)
  rw [← R.mul_add, R.add_zero, R.zero_add]

theorem zero_mul (a : A) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

theorem pos_mul_pos {a b : A} (ha : R.lt R.zero a) (hb : R.lt R.zero b) : R.lt R.zero (R.mul a b) := by
  have positive := R.mul_lt_mul_right_of_pos (a := R.zero) ha hb
  rwa [R.zero_mul] at positive

theorem add_mul (a b c : A) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm (R.add a b), R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem neg_mul (a b : A) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply R.add_right_cancel (R.mul a b)
  rw [← R.add_mul, R.neg_add a, R.zero_mul, R.neg_add]

theorem mul_neg (a b : A) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm a (R.neg b), R.neg_mul, R.mul_comm b a]

theorem mul_nonneg {a b : A} (ha : R.le R.zero a) (hb : R.le R.zero b) : R.le R.zero (R.mul a b) := by
  by_cases ap : R.le a R.zero
  · rw [R.le_antisymm ap ha, R.zero_mul]
    exact R.le_refl _
  by_cases bp : R.le b R.zero
  · rw [R.le_antisymm bp hb, R.mul_zero]
    exact R.le_refl _
  exact R.le_of_lt (R.pos_mul_pos ap bp)

theorem square_nonneg (a : A) : R.le R.zero (R.mul a a) := by
  rcases R.le_total R.zero a with nonneg | nonpos
  · exact R.mul_nonneg nonneg nonneg
  · have nonneg := R.neg_nonneg.mpr nonpos
    have bound := R.mul_nonneg nonneg nonneg
    rwa [R.neg_mul, R.mul_neg, R.neg_neg] at bound

end OrderedRing

-- This is the coefficient interpretation, distinct from the valuation of
-- arbitrary real atoms. Order reflection states that the map is faithful on
-- rational comparisons. Injectivity records faithfulness on equality.
structure RatEmbedding {A : Type u} (R : OrderedRing A) where
  value : Rat → A
  map_zero : value 0 = R.zero
  map_one : value 1 = R.one
  map_add : ∀ a b, value (a + b) = R.add (value a) (value b)
  map_neg : ∀ a, value (-a) = R.neg (value a)
  map_mul : ∀ a b, value (a * b) = R.mul (value a) (value b)
  injective : ∀ {a b}, value a = value b → a = b
  map_le : ∀ {a b}, R.le (value a) (value b) ↔ a ≤ b

namespace RatEmbedding

variable {A : Type u} {R : OrderedRing A} (E : RatEmbedding R)

theorem map_lt {a b : Rat} : R.lt (E.value a) (E.value b) ↔ a < b := by
  rw [OrderedRing.lt, E.map_le, Rat.not_le]

theorem nonnegative {a : Rat} : R.le R.zero (E.value a) ↔ 0 ≤ a := by
  rw [← E.map_zero, E.map_le]

theorem positive {a : Rat} : R.lt R.zero (E.value a) ↔ 0 < a := by
  rw [← E.map_zero, E.map_lt]

theorem nonpositive {a : Rat} : R.le (E.value a) R.zero ↔ a ≤ 0 := by
  rw [← E.map_zero, E.map_le]

theorem negative {a : Rat} : R.lt (E.value a) R.zero ↔ a < 0 := by
  rw [← E.map_zero, E.map_lt]

theorem eq_zero {a : Rat} : E.value a = R.zero ↔ a = 0 := by
  rw [← E.map_zero]
  exact ⟨E.injective, congrArg E.value⟩

end RatEmbedding

end Caffeine.Arithmetic.RealRules
