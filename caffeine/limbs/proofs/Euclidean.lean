import Complement
import Canonical
import Seed

open Aeneas Aeneas.Std Result replay_probe
namespace Trial
set_option maxHeartbeats 1200000

private theorem empty_iff (x : Slice U32) (i : Usize)
    (bound : i.val ≤ x.length) (form : Canonical (x.val.take i.val) false)
    (padding : ∀ word ∈ x.val.drop i.val, word.val = 0) :
    i.val = 0 ↔ value x.val = 0 := by
  rw [← value_prefix _ _ padding]
  constructor
  · intro h; simp [h, value]
  · intro h
    have empty := (canonical_zero _ _ form h).1
    have length := congrArg List.length empty
    simpa [List.length_take, Nat.min_eq_left bound] using length

-- For negative input the Euclidean remainder is nonnegative. The single
-- increment is possible even when every stored low digit carries.
@[step]
theorem adjust_spec (q : Slice U32) (neg : Bool) (r d : Slice U32)
    (hl : r.length = d.length + 1) (hr : value r.val < value d.val)
    (fit : value q.val * value d.val + value r.val < radix ^ q.length) :
    euclidean.adjust q neg r d ⦃ ok out rem =>
      ok = true ∧ out.length = q.length ∧ rem.length = r.length ∧
      value rem.val < value d.val ∧
      signed neg (value out.val) * value d.val + (value rem.val : Int) =
        signed neg (value q.val * value d.val + value r.val) ⦄ := by
  unfold euclidean.adjust
  step*
  · have nz := (empty_iff r i i_post i_post1 i_post2).not.mp (by scalar_tac)
    have le := Nat.le_mul_of_pos_right (value q.val) (show 0 < value d.val by omega)
    omega
  · have nz := (empty_iff r i i_post i_post1 i_post2).not.mp (by scalar_tac)
    refine ⟨b_post, b_post1, r1_post, by omega, ?_⟩
    simp [signed, b_post2, r1_post1, Nat.cast_sub hr.le]
    ring
  · have zero := (empty_iff r i i_post i_post1 i_post2).mp (by scalar_tac)
    exact ⟨hr, by simp [signed, zero]⟩
  · exact ⟨hr, by simp [signed]⟩

private theorem euclidean_unique (x : Int) (d r q : Nat) (neg dn : Bool)
    (small : r < d) (eq : signed neg q * d + (r : Int) = x) :
    x / signed dn d = signed (neg != dn) q ∧ x % signed dn d = (r : Int) := by
  have h := (Int.ediv_emod_unique (by omega : (0:Int) < d)
    (a := x) (q := signed neg q) (r := r)).mpr ⟨by linarith, by omega, by omega⟩
  cases dn
  · simpa [signed] using h
  · cases neg <;> simp [signed, Int.ediv_neg, Int.emod_neg] at h ⊢ <;> omega

-- Result lengths refer to canonical prefixes. Every unused word is zero.
def Digits (x : Slice U32) (n : Usize) (neg : Bool) (z : Int) : Prop :=
  n.val ≤ x.length ∧ Canonical (x.val.take n.val) neg ∧
  (∀ word ∈ x.val.drop n.val, word.val = 0) ∧ signed neg (value (x.val.take n.val)) = z

theorem div_rem_spec (q : Slice U32) (neg : Bool) (d : Slice U32) (dn : Bool) (r : Slice U32) :
    euclidean.div_rem q neg d dn r ⦃ result out rem =>
      if r.length = d.length + 1 ∧ 0 < value d.val then
        let x := signed neg (value q.val)
        let y := signed dn (value d.val)
        out.length = q.length ∧ rem.length = r.length ∧
        ∃ s n m, result = some (s, n, m) ∧ Digits out n s (x / y) ∧ Digits rem m false (x % y)
      else result = none ∧ out = q ∧ rem = r ⦄ := by
  unfold euclidean.div_rem
  step*
  · have zero := (empty_iff d used used_post used_post1 used_post2).mp (by scalar_tac)
    simp [zero]
  · rw [q1_post, q1_post3]
    exact value_bound _
  · rw [ite_eq_left (And.intro (by scalar_tac : r.length = d.length + 1) (by omega : 0 < value d.val))]
    rw [q1_post3] at b_post4
    obtain ⟨quotient, residual⟩ := euclidean_unique _ _ _ _ neg dn b_post3 b_post4
    refine ⟨b_post1.trans q1_post, b_post2.trans q1_post1, sign, used1, i5, rfl,
      ⟨sign_post, sign_post1, sign_post2, sign_post3.trans quotient.symm⟩,
      i5_post, i5_post1, i5_post2, ?_⟩
    rw [residual, value_prefix _ _ i5_post2]
    rfl
#print axioms div_rem_spec
end Trial
