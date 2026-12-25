import Canonical

open Aeneas Aeneas.Std Result replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial
set_option maxHeartbeats 1000000

def DecimalDigit (byte : U8) : Prop := 48 ≤ byte.val ∧ byte.val ≤ 57

def DecimalDigits (bytes : List U8) : Prop := ∀ byte ∈ bytes, DecimalDigit byte

def decimalValue (acc : Nat) : List U8 → Nat
  | [] => acc
  | byte :: rest => decimalValue (10 * acc + (byte.val - 48)) rest

private theorem digits_cons (byte : U8) (rest : List U8) :
    DecimalDigits (byte :: rest) ↔ DecimalDigit byte ∧ DecimalDigits rest := by
  simp [DecimalDigits]

-- On any suffix the Horner fold is at least its initial accumulator.
-- Thus overflow at a valid prefix cannot be reversed by more bytes.
private theorem decimal_lower (bytes : List U8) (acc : Nat) :
    acc ≤ decimalValue acc bytes := by
  induction bytes generalizing acc with
  | nil => rfl
  | cons byte rest ih =>
    exact (show acc ≤ 10 * acc + (byte.val - 48) by omega).trans (ih _)

@[step]
private theorem carry_loop_spec (out : Slice U32) (carry : U64) (i : Usize)
    (hi : i.val ≤ out.length) (hc : carry.val ≤ 9) :
    decimal.carry_decimal_loop out carry i ⦃ last res =>
      res.length = out.length ∧ last.val ≤ 9 ∧
      value res.val + radix ^ out.length * last.val =
        low out.val i.val + radix ^ i.val * (10 * value (out.val.drop i.val) + carry.val) ⦄ := by
  unfold decimal.carry_decimal_loop
  simp
  split
  · rename_i lt
    step*
    have digit : i5.val + radix * carry1.val = 10 * out.val[i.val].val + carry.val := by
      have splitValue := Nat.mod_add_div word.val radix
      unfold radix at *
      scalar_tac
    simp [s_post, i6_post] at last_post last_post2
    refine ⟨last_post, last_post1, ?_⟩
    rw [last_post2, extend out.val i.val i5 lt,
      List.drop_set_of_lt (Nat.lt_succ_self i.val), peel out.val i.val lt]
    calc
      _ = low out.val i.val +
          radix ^ i.val * (i5.val + radix * carry1.val +
            10 * radix * value (out.val.drop (i.val+1))) := by ring
      _ = _ := by rw [digit]; ring
  · rename_i stop
    have eq : i.val = out.val.length := by scalar_tac
    simp [eq, low, value, hc]
termination_by out.length - i.val
decreasing_by scalar_decr_tac

@[step]
private theorem push_byte_spec (out : Slice U32) (byte : U8) :
    decimal.push_byte out byte ⦃ ok res =>
      res.length = out.length ∧
      (ok = true ↔ DecimalDigit byte ∧ 10 * value out.val + (byte.val - 48) < radix ^ out.length) ∧
      (ok = true → value res.val = 10 * value out.val + (byte.val - 48)) ⦄ := by
  unfold decimal.push_byte decimal.carry_decimal
  simp
  split
  · rename_i lowByte
    have bad : ¬ DecimalDigit byte := by unfold DecimalDigit; scalar_tac
    simp [bad]
  · rename_i lo
    split
    · rename_i highByte
      have bad : ¬ DecimalDigit byte := by unfold DecimalDigit; scalar_tac
      simp [bad]
    · rename_i hi
      have good : DecimalDigit byte := by unfold DecimalDigit; scalar_tac
      step as ⟨offset, offset_eq, offset_le⟩
      step as ⟨carry, cast⟩
      step as ⟨last, res, length, bound, eq⟩
      have same : carry.val = byte.val - 48 := by scalar_tac
      have small := value_bound res.val
      simp [low, value, same] at eq
      simp [length] at small
      have test : (last = 0#u64) ↔ last.val = 0 := by scalar_tac
      simp only [decide_eq_true_eq, test, good, true_and]
      refine ⟨length, ?_, ?_⟩
      · constructor
        · intro zero
          simp [zero] at eq
          simpa [eq] using small
        · intro fits
          by_contra nz
          have big := Nat.le_mul_of_pos_right (radix ^ out.val.length) (Nat.pos_of_ne_zero nz)
          change 10 * value out.val + (byte.val - 48) < radix ^ out.val.length at fits
          omega
      · intro zero
        simpa [zero] using eq

@[step]
private theorem digits_loop_spec (out : Slice U32) (digits : Slice U8) (i : Usize)
    (hi : i.val ≤ digits.length) :
    decimal.parse_digits_loop out digits i ⦃ ok res =>
      res.length = out.length ∧
      (ok = true ↔ DecimalDigits (digits.val.drop i.val) ∧
        decimalValue (value out.val) (digits.val.drop i.val) < radix ^ out.length) ∧
      (ok = true → value res.val = decimalValue (value out.val) (digits.val.drop i.val)) ⦄ := by
  unfold decimal.parse_digits_loop
  simp
  split
  · rename_i lt
    step as ⟨byte, byte_eq⟩
    step as ⟨one, after, length, accepts, arithmetic⟩
    have bytes : digits.val.drop i.val = byte :: digits.val.drop (i.val+1) := by
      rw [List.drop_eq_getElem_cons lt, byte_eq]
    split
    · rename_i yes
      have good := accepts.mp yes
      step as ⟨j, next⟩
      step as ⟨ok, res, res_length, res_accepts, res_value⟩
      have nextValue := arithmetic yes
      have same : DecimalDigits (digits.val.drop i.val) ↔ DecimalDigits (digits.val.drop j.val) := by
        rw [bytes, digits_cons, and_iff_right good.1, next]
      have update : decimalValue (value out.val) (digits.val.drop i.val) =
          decimalValue (value after.val) (digits.val.drop j.val) :=
        calc
          _ = decimalValue (value out.val) (byte :: digits.val.drop (i.val+1)) :=
            congrArg (decimalValue (value out.val)) bytes
          _ = decimalValue (10 * value out.val + (byte.val - 48)) (digits.val.drop (i.val+1)) := rfl
          _ = decimalValue (value after.val) (digits.val.drop (i.val+1)) :=
            congrArg (decimalValue · (digits.val.drop (i.val+1))) nextValue.symm
          _ = _ := congrArg (fun n => decimalValue (value after.val) (digits.val.drop n)) next.symm
      refine ⟨res_length.trans length, ?_, fun success => (res_value success).trans update.symm⟩
      rw [same, update, show out.val.length = after.val.length from length.symm]
      exact res_accepts
    · rename_i no
      simp only [WP.spec_ok]
      refine ⟨length, Iff.intro ?_ ?_, ?_⟩
      · intro bogus
        cases bogus
      · intro possible
        have all := (Iff.of_eq (congrArg DecimalDigits bytes)).mp possible.1
        have valid := ((digits_cons byte _).mp all).1
        have expanded := congrArg (decimalValue (value out.val)) bytes
        have fits := (Iff.of_eq (congrArg (· < radix ^ out.val.length) expanded)).mp possible.2
        have lower := decimal_lower (digits.val.drop (i.val+1)) (10 * value out.val + (byte.val - 48))
        exact (no (accepts.mpr ⟨valid, lt_of_le_of_lt lower fits⟩)).elim
      · intro bogus
        cases bogus
  · rename_i stop
    have eq : i.val = digits.val.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨rfl, Iff.intro ?_ (fun _ => rfl), ?_⟩
    · intro _
      rw [eq, List.drop_length]
      exact ⟨by simp [DecimalDigits], value_bound out.val⟩
    · intro _
      rw [eq, List.drop_length]
      rfl
termination_by digits.length - i.val
decreasing_by scalar_decr_tac

@[step]
private theorem digits_spec (out : Slice U32) (digits : Slice U8) :
    decimal.parse_digits out digits ⦃ ok res =>
      res.length = out.length ∧
      (ok = true ↔ DecimalDigits digits.val ∧
        decimalValue (value out.val) digits.val < radix ^ out.length) ∧
      (ok = true → value res.val = decimalValue (value out.val) digits.val) ⦄ := by
  unfold decimal.parse_digits
  simpa using digits_loop_spec out digits 0#usize (by simp)

@[step]
theorem parse_decimal_spec (out : Slice U32) (digits : Slice U8) (negative : Bool) :
    decimal.parse out digits negative ⦃ result res =>
      res.length = out.length ∧
      (result.isSome = true ↔ digits.val ≠ [] ∧ DecimalDigits digits.val ∧
        decimalValue 0 digits.val < radix ^ out.length) ∧
      match result with
      | none => res.val = List.replicate out.length 0#u32
      | some (sign, used) =>
        used.val ≤ res.length ∧ Canonical (res.val.take used.val) sign ∧
        value res.val = decimalValue 0 digits.val ∧
        (∀ word ∈ res.val.drop used.val, word.val = 0) ∧
        signed sign (value (res.val.take used.val)) = signed negative (decimalValue 0 digits.val) ⦄ := by
  unfold decimal.parse
  step as ⟨zeroed, length, padding⟩
  have start : value zeroed.val = 0 := by simp [padding, zeros]
  simp
  split
  · rename_i empty
    have none : digits.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    simp [none, padding]
  · rename_i nonempty
    have bytes : digits.val ≠ [] := by
      intro nil
      have len : digits.val.length = 0 := by simp [nil]
      scalar_tac
    step as ⟨ok, res, res_length, res_success, res_value⟩
    simp [start, length] at res_success res_value
    split
    · rename_i good
      have accepted := res_success.mp good
      have magnitude := res_value good
      step as ⟨pair, bound, form, zero, signed_value⟩
      exact ⟨res_length.trans length, by simp [bytes, accepted], bound, form, magnitude, zero,
        by simpa [magnitude] using signed_value⟩
    · rename_i bad
      step as ⟨cleared, final_length, all_zero⟩
      exact ⟨final_length.trans (res_length.trans length), by simpa [bytes, ← res_success] using bad,
        by simpa [res_length, length] using all_zero⟩

#print axioms parse_decimal_spec
end Trial
