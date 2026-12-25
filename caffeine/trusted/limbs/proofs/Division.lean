import Multi

open Aeneas Aeneas.Std Result replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)
namespace Trial
set_option maxHeartbeats 1200000

-- At position i, the lower i words remain to divide. Higher words are
-- quotient digits. The invariant moves the subtracted low part to the left.
@[step]
theorem div_loop_spec (mag : Slice U32) (d : U32) (r : U64) (i : Usize)
    (hi : i.val ≤ mag.length) (hr : r.val < d.val) :
    by_word_loop mag d r i ⦃ out rem =>
      out.length = mag.length ∧ rem.val < d.val ∧
      value out.val * d.val + rem.val + low mag.val i.val * d.val =
        value mag.val * d.val + radix ^ i.val * r.val + low mag.val i.val ⦄ := by
  unfold by_word_loop
  simp
  split
  · rename_i pos
    step*
    have lt : i1.val < mag.val.length := by scalar_tac
    have vmax : v.val < radix * d.val := by unfold radix; scalar_tac
    have quotient : i6.val < radix := by
      rw [i6_post, show i5.val = d.val by scalar_tac]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d.val)).mpr vmax
    have digit : i7.val * d.val + r1.val =
        r.val * radix + mag.val[i1.val].val := by
      have h := Nat.div_add_mod v.val d.val
      rw [Nat.mul_comm d.val] at h
      unfold radix at *
      have cast : i7.val = i6.val := by scalar_tac
      rw [cast, i6_post, r1_post, show i5.val = d.val by scalar_tac,
          show i8.val = d.val by scalar_tac, h]
      scalar_tac
    have old := replace mag.val i1.val i7 lt
    have lowStep := extend mag.val i1.val mag.val[i1.val] lt
    rw [List.set_getElem_self] at lowStep
    simp [s_post] at out_post out_post2
    refine ⟨out_post, out_post1, ?_⟩
    have same : low (mag.val.set i1.val i7) i1.val = low mag.val i1.val := by
      simp only [low, List.take_set_of_le (Nat.le_refl i1.val)]
    rw [same] at out_post2
    have isucc : i.val = i1.val + 1 := by scalar_tac
    rw [isucc, lowStep, pow_succ]
    linarith only [out_post2, congrArg (· * d.val) old, congrArg (radix ^ i1.val * ·) digit]
  · rename_i stop
    have eq : i.val = 0 := by scalar_tac
    simp [eq, low, value, hr]
termination_by i.val
decreasing_by scalar_decr_tac


private theorem propagate (xs : List U32) (i : Nat) (lt : i < xs.length)
    (full : xs[i].val = U32.rMax) :
    value (xs.set i 0#u32) + radix ^ (i+1) = value xs + radix ^ i := by
  have old := replace xs i 0#u32 lt
  simp [full] at old
  have stepEq : radix ^ i * radix = radix ^ i * U32.rMax + radix ^ i := Nat.mul_succ _ U32.rMax
  rw [pow_succ, stepEq]
  rw [← Nat.add_assoc, old]

-- If incrementing the remaining high part fits, this loop cannot fail.
@[step]
theorem inc_spec (mag : Slice U32) (i : Usize)
    (fits : value mag.val + radix ^ i.val < radix ^ mag.length) :
    increment_loop mag i ⦃ ok out =>
      ok = true ∧ out.length = mag.length ∧ value out.val = value mag.val + radix ^ i.val ⦄ := by
  unfold increment_loop
  simp
  split
  · rename_i lt
    step*
    · have full : mag.val[i.val].val = U32.rMax := by scalar_tac
      simp [s_post, i3_post, propagate mag.val i.val lt full]
      exact fits
    · refine ⟨ok_post, by scalar_tac, ?_⟩
      have full : mag.val[i.val].val = U32.rMax := by scalar_tac
      simp [ok_post2, s_post, i3_post, propagate mag.val i.val lt full]
    · unfold U32.rMax at *
      scalar_tac
    · refine ⟨by scalar_tac, ?_⟩
      have old := replace mag.val i.val i3 lt
      simp [i3_post, i2_post, Nat.mul_add] at old
      simp [mag1_post]
      omega
  · rename_i h
    have ge := Nat.pow_le_pow_right (by decide : 0 < radix) (Nat.le_of_not_gt h)
    simp at fits
    omega
termination_by mag.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem increment_spec (mag : Slice U32) (fits : value mag.val + 1 < radix ^ mag.length) :
    replay_probe.increment mag ⦃ ok out =>
      ok = true ∧ out.length = mag.length ∧ value out.val = value mag.val + 1 ⦄ := by
  unfold replay_probe.increment
  simpa using inc_spec mag 0#usize (by simpa using fits)

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n
@[step]
theorem word_div_spec (mag : Slice U32) (d : U32) (pos : 0 < d.val) :
    by_word mag d ⦃ rem out => out.length = mag.length ∧ rem.val < d.val ∧
      value out.val * d.val + rem.val = value mag.val ⦄ := by
  unfold by_word
  step*
  have cast : i1.val = r.val := by scalar_tac
  simp [low] at mag1_post2
  exact ⟨mag1_post, by omega, by omega⟩


-- A negative nonmultiple rounds away from zero. The flag stays external,
-- so both encodings of zero denote the same mathematical integer.
theorem floor_div_spec (mag : Slice U32) (neg : Bool) (d : U32) :
    floor_div mag neg d ⦃ ok out =>
      if d.val = 0 then ok = false ∧ out = mag
      else ok = true ∧ out.length = mag.length ∧
        signed neg (value out.val) = signed neg (value mag.val) / (d.val : Int) ⦄ := by
  unfold floor_div
  step*
  all_goals
    have pos : 0 < d.val := by omega
    have equation : value mag1.val * d.val + r.val = value mag.val := by
      exact r_post2
  · have bound := value_bound mag.val
    have smaller := Nat.le_mul_of_pos_right (value mag1.val) pos
    have nz : 0 < r.val := by scalar_tac
    rw [r_post]
    exact lt_of_le_of_lt (by omega) bound
  all_goals
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    have eq : (value mag.val : Int) = (value mag1.val : Int) * d.val + r.val := by
      exact_mod_cast equation.symm
    have small : (r.val : Int) < d.val := by exact_mod_cast r_post1
    have dp : (0 : Int) < d.val := by omega
  · have nz : 0 < r.val := by scalar_tac
    refine ⟨ok_post, ok_post1.trans r_post, ?_⟩
    simp only [signed, ok_post2, Nat.cast_add, Nat.cast_one, ite_true]
    symm
    apply (Int.ediv_eq_iff_of_pos dp).mpr
    rw [eq]
    constructor <;> linarith
  · have zero : r.val = 0 := by scalar_tac
    refine ⟨r_post, ?_⟩
    simp only [signed, ite_true]
    symm
    apply (Int.ediv_eq_iff_of_pos dp).mpr
    rw [eq, zero, Nat.cast_zero]
    constructor <;> linarith
  · refine ⟨r_post, ?_⟩
    simp only [signed, Bool.false_eq_true, ite_false]
    symm
    apply (Int.ediv_eq_iff_of_pos dp).mpr
    rw [eq]
    constructor <;> linarith

#print axioms floor_div_spec
end Trial
