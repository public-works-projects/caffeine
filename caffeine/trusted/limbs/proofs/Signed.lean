import Magnitude
import Canonical

open Aeneas Aeneas.Std Result replay_probe
namespace Trial
set_option maxHeartbeats 1500000
attribute [local step] multiply_spec

-- The canonical prefix is the returned integer. The rest of the destination
-- contains only zero padding.
def signedResult (p : Bool × Usize) (res out : Slice U32) (target : Int) : Prop :=
  res.length = out.length ∧ p.2.val ≤ res.length ∧
    Canonical (res.val.take p.2.val) p.1 ∧
    (∀ word ∈ res.val.drop p.2.val, word.val = 0) ∧
    signed p.1 (value (res.val.take p.2.val)) = target

def signedOutput (valid : Prop) [Decidable valid] (p : Option (Bool × Usize))
    (res out : Slice U32) (target : Int) : Prop :=
  if valid then
    match p with
    | none => False
    | some pair => signedResult pair res out target
  else p = none ∧ res = out

private theorem sum_fits (x y : List U32) (n : Nat)
    (hx : x.length ≤ n) (hy : y.length ≤ n) :
    value x + value y < radix ^ (n + 1) := by
  have rb : 0 < radix := by decide
  have bx := (value_bound x).trans_le (Nat.pow_le_pow_right rb hx)
  have by' := (value_bound y).trans_le (Nat.pow_le_pow_right rb hy)
  have b := Nat.mul_le_mul_left (radix ^ n) (by decide : 2 ≤ radix)
  rw [pow_succ]
  omega

-- Local signed-integer identities over the magnitude interpretation in Multi
-- and the external sign convention in Division.
private theorem signed_sum (s : Bool) (x y : Nat) :
    signed s (x + y) = signed s x + signed s y := by
  cases s <;> simp [signed, Int.add_comm]

private theorem signed_difference (s t : Bool) (x y : Nat) (hst : s ≠ t) (hyx : y ≤ x) :
    signed s (x - y) = signed s x + signed t y := by
  cases s <;> cases t <;> simp_all [signed, Nat.cast_sub hyx] <;> ring

private theorem signed_product (s t : Bool) (x y : Nat) :
    signed (s != t) (x * y) = signed s x * signed t y := by
  cases s <;> cases t <;> simp [signed]


@[step]
private theorem sum_length_spec (out x y : Usize) :
    replay_probe.signed.sum_length out x y ⦃ b =>
      b = true ↔ out.val = max x.val y.val + 1 ⦄ := by
  unfold replay_probe.signed.sum_length
  by_cases h : x < y
  · have hv : x.val ≤ y.val := by scalar_tac
    simp [h]
    step*
    all_goals simp only [Nat.max_eq_right hv]
    all_goals scalar_tac
  · have hv : y.val ≤ x.val := by scalar_tac
    simp [h]
    step*
    all_goals simp only [Nat.max_eq_left hv]
    all_goals scalar_tac

@[step]
private theorem write_sum_spec (out x : Slice U32) (nx : Bool) (y : Slice U32) (ny : Bool)
    (h : out.length = max x.length y.length + 1) :
    replay_probe.signed.write_sum out x nx y ny ⦃ negative res =>
      res.length = out.length ∧
      signed negative (value res.val) = signed nx (value x.val) + signed ny (value y.val) ⦄ := by
  have hx : x.length ≤ out.length := by rw [h]; exact (Nat.le_max_left _ _).step
  have hy : y.length ≤ out.length := by rw [h]; exact (Nat.le_max_right _ _).step
  have fits : value x.val + value y.val < radix ^ out.length := by
    rw [h]
    exact sum_fits x.val y.val _ (Nat.le_max_left ..) (Nat.le_max_right ..)
  unfold replay_probe.signed.write_sum
  simp
  split
  · rename_i same
    subst nx
    step with (plus_exact out x y hx hy) as ⟨ok, res, length, flag, exact_value⟩
    exact ⟨length, by rw [exact_value (flag.mpr fits), signed_sum]⟩
  · rename_i signs
    step with ge_spec as ⟨larger, comparison⟩
    split
    · rename_i yes
      have order := comparison.mp yes
      step with (minus_exact out x y hx hy) as ⟨ok, res, length, flag, exact_value⟩
      exact ⟨length, by rw [exact_value (flag.mpr order), signed_difference nx ny _ _ signs order]⟩
    · rename_i no
      have order := (Nat.lt_of_not_ge (fun h => no (comparison.mpr h))).le
      step with (minus_exact out y x hy hx) as ⟨ok, res, length, flag, exact_value⟩
      exact ⟨length, by
        rw [exact_value (flag.mpr order), signed_difference ny nx _ _ (Ne.symm signs) order, Int.add_comm]⟩

@[step]
theorem signed_add_spec (out x : Slice U32) (nx : Bool) (y : Slice U32) (ny : Bool) :
    replay_probe.signed.add out x nx y ny ⦃ result res =>
      signedOutput (out.length = max x.length y.length + 1) result res out
        (signed nx (value x.val) + signed ny (value y.val)) ⦄ := by
  unfold replay_probe.signed.add
  step*
  · have size : out.length = max x.length y.length + 1 := b_post.mp (by assumption)
    rw [signedOutput, ite_eq_left size]
    exact ⟨negative_post, p_post, p_post1, p_post2, p_post3.trans negative_post1⟩
  · have wrong : out.length ≠ max x.length y.length + 1 := by
      intro size
      have yes := b_post.mpr size
      simp_all
    simp [signedOutput, wrong]

@[step]
theorem signed_sub_spec (out x : Slice U32) (nx : Bool) (y : Slice U32) (ny : Bool) :
    replay_probe.signed.sub out x nx y ny ⦃ result res =>
      signedOutput (out.length = max x.length y.length + 1) result res out
        (signed nx (value x.val) - signed ny (value y.val)) ⦄ := by
  have flip : signed (!ny) (value y.val) = - signed ny (value y.val) := by
    cases ny <;> simp [signed]
  unfold replay_probe.signed.sub
  exact (by simpa [flip, sub_eq_add_neg] using signed_add_spec out x nx y (!ny))

@[step]
theorem signed_less_spec (x y : Slice U32) (nx ny : Bool) :
    replay_probe.signed.less x nx y ny ⦃ b =>
      b = true ↔ signed nx (value x.val) < signed ny (value y.val) ⦄ := by
  unfold replay_probe.signed.less
  step*
  all_goals simp_all [signed]
  all_goals have empty_value : value (Std.Array.empty U32).val = 0 := rfl
  all_goals omega

@[step]
theorem signed_mul_spec (out x : Slice U32) (nx : Bool) (y : Slice U32) (ny : Bool) :
    replay_probe.signed.mul out x nx y ny ⦃ result res =>
      signedOutput (out.length = x.length + y.length) result res out
        (signed nx (value x.val) * signed ny (value y.val)) ⦄ := by
  unfold replay_probe.signed.mul
  step*
  · have size : out.length = x.length + y.length := by split at b_post <;> simp_all
    rw [ite_eq_left size] at b_post
    rw [signedOutput, ite_eq_left size]
    refine ⟨b_post.2.1, p_post, p_post1, p_post2, ?_⟩
    rw [p_post3, b_post.2.2, signed_product]
  · have size : out.length ≠ x.length + y.length := by split at b_post <;> simp_all
    rw [ite_eq_right size] at b_post
    simp [signedOutput, size, b_post.2]
end Trial

#print axioms Trial.signed_add_spec
#print axioms Trial.signed_sub_spec
#print axioms Trial.signed_less_spec
#print axioms Trial.signed_mul_spec
