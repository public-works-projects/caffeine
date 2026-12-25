import Multi

open Aeneas Aeneas.Std Result replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)
namespace Trial
set_option maxHeartbeats 1000000

-- A one-radix bias keeps the widened subtraction nonnegative. The high
-- word distinguishes whether the low digit consumed the bias.
@[step]
private theorem word_spec (a b : U32) (borrow : U64)
    (hb : borrow.val ≤ 1) :
    complement.difference_word a b borrow ⦃ digit next =>
      next.val ≤ 1 ∧
      digit.val + a.val + borrow.val =
        b.val + radix * next.val ⦄ := by
  unfold complement.difference_word
  step*
  have splitValue := Nat.mod_add_div v.val radix
  unfold radix at *
  scalar_tac

@[step]
private theorem padded_spec (d : Slice U32) (i : Usize) :
    complement.padded d i ⦃ word =>
      value (d.val.drop i.val) = word.val + radix * value (d.val.drop (i.val+1)) ⦄ := by
  unfold complement.padded
  simp
  split
  · rename_i lt
    step
    simpa [word_post] using peel d.val i.val lt
  · rename_i ge
    have stop : d.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le stop,
      List.drop_eq_nil_of_le (Nat.le_trans stop (Nat.le_succ _)), value]

@[step]
private theorem difference_loop_spec (r d : Slice U32) (borrow : U64)
    (i : Usize) (hd : d.length ≤ r.length) (hi : i.val ≤ r.length) (hb : borrow.val ≤ 1) :
    complement.carry_difference_loop r d borrow i ⦃ last out =>
      out.length = r.length ∧ last.val ≤ 1 ∧
      value out.val + radix ^ i.val *
          (value (r.val.drop i.val) + borrow.val) =
        low r.val i.val + radix ^ i.val *
          value (d.val.drop i.val) +
        radix ^ r.length * last.val ⦄ := by
  unfold complement.carry_difference_loop
  simp
  split
  · rename_i lt
    step*
    simp [s_post, i4_post] at last_post last_post2
    rw [extend r.val i.val digit lt, List.drop_set_of_lt (Nat.lt_succ_self i.val)] at last_post2
    refine ⟨last_post, last_post1, ?_⟩
    rw [peel r.val i.val lt, i3_post]
    simp [i2_post] at digit_post1 last_post2 ⊢
    rw [pow_succ] at last_post2
    linarith only [last_post2, congrArg (radix ^ i.val * ·) digit_post1]
  · rename_i stop
    have eq : i.val = r.val.length := by scalar_tac
    have empty : d.val.drop r.val.length = [] := List.drop_eq_nil_of_le hd
    simp [eq, empty, low, value, hb]
termination_by r.length - i.val
decreasing_by scalar_decr_tac

private theorem exact_difference (out r : Slice U32) (last : U64) (a b : Nat)
    (length : out.length = r.length) (order : b ≤ a)
    (eq : value out.val + b = a + radix ^ r.length * last.val) :
    value out.val = a - b := by
  by_cases zero : last.val = 0
  · simp [zero] at eq
    omega
  · have large := Nat.le_mul_of_pos_right (radix ^ r.val.length) (Nat.pos_of_ne_zero zero)
    have bound := value_bound out.val
    change out.val.length = r.val.length at length
    rw [length] at bound
    change value out.val + b = a + radix ^ r.val.length * last.val at eq
    omega

@[step]
theorem complement_spec (r d : Slice U32)
    (hl : d.length ≤ r.length) (hv : value r.val ≤ value d.val) :
    complement.complement r d ⦃ out =>
      out.length = r.length ∧ value out.val = value d.val - value r.val ⦄ := by
  unfold complement.complement complement.carry_difference
  step as ⟨last, out, length, bound, eq⟩
  exact ⟨length, exact_difference out r last _ _ length hv (by simpa [low, value] using eq)⟩

#print axioms complement_spec
end Trial
