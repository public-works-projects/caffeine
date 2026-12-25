import Multi
import Canonical

open Aeneas Aeneas.Std Result
open replay_probe
local macro_rules | `(tactic| get_elem_tactic) => `(tactic| grind)

namespace Trial

private theorem word_lt_radix (word : U32) : word.val < radix := word.bv.isLt

private theorem value_split (xs : List U32) (n : Nat) :
    value xs = low xs n + radix ^ n * value (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp [low, value]
  | cons w ws ih =>
    cases n with
    | zero => simp [low, value]
    | succ n =>
      simp only [low, List.take_succ_cons, value, List.drop_succ_cons, pow_succ'] at ih ⊢
      rw [ih n]
      ring

private theorem prefix_bounded (xs : List U32) {n : Nat} (h : n ≤ xs.length) :
    low xs n < radix ^ n := by
  simpa [low, Nat.min_eq_left h] using value_bound (xs.take n)

private theorem prefix_exact (xs : List U32) (n : Nat) (small : value xs < radix ^ n) :
    value xs = low xs n := by
  have split := value_split xs n
  by_cases tail : value (xs.drop n) = 0
  · simpa [tail] using split
  · have power_le := Nat.le_mul_of_pos_right (radix ^ n) (Nat.pos_of_ne_zero tail)
    omega

private theorem prefix_extend (xs : List U32) (i : Nat) (h : i < xs.length) :
    low xs (i + 1) = low xs i + radix ^ i * xs[i].val := by
  have extend_word := extend xs i xs[i] h
  rw [List.set_getElem_self] at extend_word
  exact extend_word

private theorem divisor_bounds (d : List U32) (k : Nat) (h : k < d.length)
    (trimmed : value d < radix ^ (k + 1)) :
    radix ^ k * d[k].val ≤ value d ∧ value d < radix ^ k * (d[k].val + 1) := by
  have low_bound := prefix_bounded d (Nat.le_of_lt h)
  rw [prefix_exact d (k + 1) trimmed, prefix_extend d k h, Nat.mul_succ]
  exact ⟨Nat.le_add_left _ _, by omega⟩

private theorem remainder_bounds (r : List U32) (k : Nat) (h : k + 1 < r.length)
    (trimmed : value r < radix ^ (k + 2)) :
    let top := r[k + 1].val * radix + r[k].val
    radix ^ k * top ≤ value r ∧ value r < radix ^ k * (top + 1) := by
  have low_bound := prefix_bounded r (show k ≤ r.length by omega)
  have split : value r = low r k + radix ^ k * (r[k + 1].val * radix + r[k].val) := by
    rw [prefix_exact r (k + 2) trimmed, prefix_extend r (k + 1) h,
      prefix_extend r k (show k < r.length by omega), pow_succ]
    ring
  dsimp only
  constructor
  · rw [split]; exact Nat.le_add_left _ _
  · calc
      _ = low r k + radix ^ k * (r[k + 1].val * radix + r[k].val) := split
      _ < radix ^ k + radix ^ k * (r[k + 1].val * radix + r[k].val) :=
        Nat.add_lt_add_right low_bound _
      _ = _ := by ring

-- The scaled divisor bounds the complete interval represented by its first
-- two words, including every possible lower word.
private theorem rounded_bounds (next scale : Nat) (hn : next < radix) (hs : 0 < scale) :
    let carry := ((next + 1) * scale - 1) / radix + 1
    0 < carry ∧ carry ≤ scale ∧ (next + 1) * scale ≤ carry * radix := by
  let n := (next + 1) * scale
  let q := (n - 1) / radix
  have n_pos : 0 < n := Nat.mul_pos (by omega) hs
  have n_bound : n ≤ scale * radix := by
    rw [Nat.mul_comm scale radix]
    exact Nat.mul_le_mul_right _ (by omega)
  have pos_radix : 0 < radix := by decide
  have small : q < scale := (Nat.div_lt_iff_lt_mul pos_radix).2 (by omega)
  have ceil : n - 1 < (q + 1) * radix := (Nat.div_lt_iff_lt_mul pos_radix).1 (by omega)
  change 0 < q + 1 ∧ q + 1 ≤ scale ∧ n ≤ (q + 1) * radix
  refine ⟨Nat.succ_pos q, Nat.succ_le_of_lt small, ?_⟩
  exact Nat.succ_pred_eq_of_pos n_pos ▸ Nat.succ_le_of_lt ceil

private theorem divisor_scaled (d : List U32) (k : Nat) (h : k < d.length) (pos : 0 < k)
    (trimmed : value d < radix ^ (k + 1)) (scale carry : Nat)
    (round : (d[k - 1].val + 1) * scale ≤ carry * radix) :
    value d * scale ≤ radix ^ k * (d[k].val * scale + carry) := by
  let j := k - 1
  let p := radix ^ j
  have j_succ : j + 1 = k := by dsimp [j]; omega
  have pow : radix ^ k = p * radix := by rw [← j_succ, pow_succ]
  have low_bound := prefix_bounded d (show j ≤ d.length by dsimp [j]; omega)
  have low_eq : low d k = low d j + p * d[j].val := calc
    low d k = low d (j + 1) := congrArg (low d) j_succ.symm
    _ = _ := prefix_extend d j (by dsimp [j]; omega)
  have cap : low d k ≤ p * (d[j].val + 1) := by rw [low_eq, Nat.mul_succ]; omega
  calc
    _ = (low d k + radix ^ k * d[k].val) * scale := by
      rw [prefix_exact d (k + 1) trimmed, prefix_extend d k h]
    _ ≤ (p * (d[j].val + 1) + radix ^ k * d[k].val) * scale :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right cap _)
    _ = p * ((d[j].val + 1) * scale) + radix ^ k * (d[k].val * scale) := by ring
    _ ≤ p * (carry * radix) + radix ^ k * (d[k].val * scale) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ round) _
    _ = _ := by rw [pow]; ring

-- Scaling the lower remainder prefix and using an upper divisor prefix
-- preserves safety. The upper bound on m gives at least the original digit.
private theorem digit_bounds (r d p top head scale m : Nat)
    (scale_pos : 0 < scale) (m_pos : 0 < m) (scaled_d : d * scale ≤ p * m)
    (m_bound : m ≤ (head + 1) * scale)
    (div_lo : p * head ≤ d) (rem_lo : p * top ≤ r) (rem_hi : r < p * (top + 1))
    (lower : d ≤ r) (upper : r < d * radix) :
    let q := top * scale / m
    let g := max 1 q
    q < radix ∧ 0 < g ∧ d * g ≤ r ∧ (p ≤ d → r < 4 * (d * g)) := by
  let q := top * scale / m
  let g := max 1 q
  change q < radix ∧ 0 < g ∧ d * g ≤ r ∧ (p ≤ d → r < 4 * (d * g))
  have mul_le : q * m ≤ top * scale := Nat.div_mul_le_self _ _
  have qr : d * q ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ scale_pos
    calc
      _ = (d * scale) * q := by ring
      _ ≤ (p * m) * q := Nat.mul_le_mul_right q scaled_d
      _ = p * (q * m) := by ring
      _ ≤ p * (top * scale) := Nat.mul_le_mul_left p mul_le
      _ = (p * top) * scale := by ring
      _ ≤ r * scale := Nat.mul_le_mul_right scale rem_lo
  have fits : q < radix := by
    by_contra! no
    have lower_bound := Nat.mul_le_mul_left d no
    omega
  have one_le : 1 ≤ g := le_max_left ..
  have q_le : q ≤ g := le_max_right ..
  refine ⟨fits, by omega, ?_, ?_⟩
  · by_cases zero : q = 0
    · simpa [g, zero] using lower
    · simpa only [g, max_eq_right (show 1 ≤ q from Nat.pos_of_ne_zero zero)] using qr
  · intro scale_bound
    let old := top / (head + 1)
    have improved : old ≤ q := (Nat.le_div_iff_mul_le m_pos).2 (calc
      old * m ≤ old * ((head + 1) * scale) := Nat.mul_le_mul_left _ m_bound
      _ = (old * (head + 1)) * scale := by ring
      _ ≤ top * scale := Nat.mul_le_mul_right scale (Nat.div_mul_le_self _ _))
    have old_d : p * (head + 1) ≤ 2 * d := by rw [Nat.mul_succ]; omega
    have top_bound : top + 1 ≤ (q + 1) * (head + 1) := by
      have lt := (Nat.div_lt_iff_lt_mul (by omega : 0 < head + 1)).1
        (show old < q + 1 by omega)
      omega
    calc
      r < p * (top + 1) := rem_hi
      _ ≤ p * ((q + 1) * (head + 1)) := Nat.mul_le_mul_left p top_bound
      _ = (q + 1) * (p * (head + 1)) := by ring
      _ ≤ (2 * g) * (2 * d) := Nat.mul_le_mul (by omega) old_d
      _ = 4 * (d * g) := by ring

@[step]
private theorem quotient_spec (top divisor : U64) (pos : 0 < divisor.val)
    (fits : top.val / divisor.val < radix) :
    estimate.quotient top divisor ⦃ guess => guess.val = max 1 (top.val / divisor.val) ⦄ := by
  unfold estimate.quotient
  step as ⟨q, q_post⟩
  rw [← q_post] at fits ⊢
  split
  · rename_i eq
    have zero : q.val = 0 := congrArg UScalar.val eq
    rw [WP.spec_ok, zero]
    rfl
  · rename_i ne
    have nonzero : 0 < q.val := Nat.pos_of_ne_zero (fun zero => ne (UScalar.eq_of_val_eq zero))
    have cast : (UScalar.cast .U32 q).val = q.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ fits
    rw [WP.spec_ok, cast, max_eq_right (show 1 ≤ q.val from nonzero)]

private theorem quotient_bounded (top divisor : U64) (r d p : Nat) (pos : 0 < divisor.val)
    (bounds : let q := top.val / divisor.val; let g := max 1 q
      q < radix ∧ 0 < g ∧ d * g ≤ r ∧ (p ≤ d → r < 4 * (d * g))) :
    estimate.quotient top divisor ⦃ guess =>
      0 < guess.val ∧ d * guess.val ≤ r ∧ (p ≤ d → r < 4 * (d * guess.val)) ⦄ := by
  dsimp only at bounds
  obtain ⟨fits, positive, safe, progress⟩ := bounds
  step as ⟨guess, guess_post⟩
  rw [guess_post]
  exact ⟨positive, safe, progress⟩

private theorem scaled_quotient_spec (top head next base divisor : U64) (r d p : Nat)
    (base_eq : base.val = radix) (head_pos : 0 < head.val) (head_lt : head.val < radix)
    (next_lt : next.val < radix) (divisor_eq : divisor.val = head.val + 1)
    (div_lo : p * head.val ≤ d) (div_hi : d < p * divisor.val)
    (rem_lo : p * top.val ≤ r) (rem_hi : r < p * (top.val + 1))
    (lower : d ≤ r) (upper : r < d * radix)
    (round_upper : ∀ scale carry, (next.val + 1) * scale ≤ carry * radix →
      d * scale ≤ p * (head.val * scale + carry)) :
    estimate.scaled_quotient top head next base divisor ⦃ guess =>
      0 < guess.val ∧ d * guess.val ≤ r ∧ (p ≤ d → r < 4 * (d * guess.val)) ⦄ := by
  unfold estimate.scaled_quotient
  have div_pos : 0 < divisor.val := by omega
  have base_pos : 0 < base.val := by rw [base_eq]; decide
  have divisor_fits : divisor.val ≤ radix := by omega
  have top_bound : top.val < divisor.val * radix := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    calc
      _ ≤ r := rem_lo
      _ < d * radix := upper
      _ < (p * divisor.val) * radix := Nat.mul_lt_mul_of_pos_right div_hi (by decide)
      _ = _ := by ring
  step as ⟨scale, scale_post⟩
  have scale_formula : scale.val = radix / divisor.val := by rw [scale_post, base_eq]
  have scale_pos : 0 < scale.val := by rw [scale_formula]; exact Nat.div_pos divisor_fits div_pos
  have scale_limit : divisor.val * scale.val ≤ radix := by
    rw [Nat.mul_comm, scale_formula]
    exact Nat.div_mul_le_self _ _
  have scale_lt : scale.val < radix := by
    have twice := Nat.mul_le_mul_right scale.val (show 2 ≤ divisor.val by omega)
    omega
  have wide : radix * radix = U64.max + 1 := by rw [U64.max_eq]; rfl
  step as ⟨nextPlus, nextPlus_post⟩
  have product_bound : nextPlus.val * scale.val < radix * radix :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show nextPlus.val ≤ radix by omega))
      (Nat.mul_lt_mul_of_pos_left scale_lt (by decide))
  have product_pos : 0 < nextPlus.val * scale.val := Nat.mul_pos (by omega) scale_pos
  rw [wide] at product_bound
  step as ⟨product, product_post⟩
  step as ⟨below, below_post⟩
  step as ⟨rounded, rounded_post⟩
  have rounded_eq : rounded.val + 1 = ((next.val + 1) * scale.val - 1) / radix + 1 := by
    rw [rounded_post, below_post, product_post, nextPlus_post, base_eq]
  obtain ⟨carry_pos, carry_limit, carry_bound⟩ := rounded_bounds next.val scale.val next_lt scale_pos
  rw [← rounded_eq] at carry_pos carry_limit carry_bound
  step as ⟨carry, carry_post⟩
  have num_bound : top.val * scale.val < U64.max + 1 := calc
    _ < (divisor.val * radix) * scale.val := Nat.mul_lt_mul_of_pos_right top_bound scale_pos
    _ = (divisor.val * scale.val) * radix := by ring
    _ ≤ radix * radix := Nat.mul_le_mul_right _ scale_limit
    _ = _ := wide
  step as ⟨numerator, numerator_post⟩
  have den_bound : head.val * scale.val + carry.val ≤ divisor.val * scale.val := by
    rw [divisor_eq, Nat.succ_mul, carry_post]
    exact Nat.add_le_add_left carry_limit _
  have head_scaled_bound : head.val * scale.val ≤ radix := by omega
  step as ⟨headScaled, headScaled_post⟩
  step as ⟨denominator, denominator_post⟩
  have denominator_eq : denominator.val = head.val * scale.val + carry.val := by
    rw [denominator_post, headScaled_post]
  have denominator_pos : 0 < denominator.val := by omega
  have d_scaled : d * scale.val ≤ p * denominator.val := by
    rw [denominator_eq, carry_post]
    exact round_upper _ _ carry_bound
  have result := digit_bounds r d p top.val head.val scale.val denominator.val
    scale_pos denominator_pos d_scaled (by rwa [← divisor_eq, denominator_eq])
    div_lo rem_lo rem_hi lower upper
  exact quotient_bounded numerator denominator r d p denominator_pos (by rwa [numerator_post])

private theorem estimate_full (r d : Slice U32) (used : Usize)
    (capacity : r.length = d.length + 1) (pos : 0 < used.val) (bound : used.val ≤ d.length)
    (trimmed : value d.val < radix ^ used.val)
    (lower : value d.val ≤ value r.val) (upper : value r.val < value d.val * radix) :
    estimate.estimate r d used ⦃ guess =>
      0 < guess.val ∧ value d.val * guess.val ≤ value r.val ∧
        (radix ^ (used.val - 1) ≤ value d.val → value r.val < 4 * (value d.val * guess.val)) ⦄ := by
  unfold estimate.estimate
  step as ⟨k, k_post⟩
  have k_succ : k.val + 1 = used.val := by scalar_tac
  have rsmall : value r.val < radix ^ (k.val + 2) := by
    rw [show k.val + 2 = used.val + 1 by omega, pow_succ]
    exact Nat.lt_trans upper (Nat.mul_lt_mul_of_pos_right trimmed (by decide))
  have dsmall : value d.val < radix ^ (k.val + 1) := by rwa [k_succ]
  have dk : k.val < d.val.length := by scalar_tac
  have rk : k.val + 1 < r.val.length := by scalar_tac
  obtain ⟨div_lo, div_hi⟩ := divisor_bounds d.val k.val dk dsmall
  obtain ⟨rem_lo, rem_hi⟩ := remainder_bounds r.val k.val rk rsmall
  step as ⟨largest, largest_post⟩
  have largest_eq : largest.val = radix - 1 := by
    rw [largest_post, U32.cast_U64_val_eq]
    rfl
  step as ⟨base, base_post⟩
  have base_eq : base.val = radix := by rw [base_post, largest_eq]; rfl
  step as ⟨hi, hi_post⟩
  step as ⟨wideHi, wideHi_post⟩
  step as ⟨scaled, scaled_post⟩
  step as ⟨lo, lo_post⟩
  step as ⟨wideLo, wideLo_post⟩
  step as ⟨top, top_post⟩
  step as ⟨digit, digit_post⟩
  step as ⟨head, head_post⟩
  step as ⟨divisor, divisor_post⟩
  have top_eq : top.val = r.val[k.val + 1].val * radix + r.val[k.val].val := by
    rw [top_post, scaled_post, base_eq]
    have headWord : hi.val = r.val[k.val + 1].val := by simp only [hi_post, k_succ]
    rw [wideHi_post, wideLo_post, U32.cast_U64_val_eq, U32.cast_U64_val_eq, lo_post, headWord]
  have head_eq : head.val = d.val[k.val].val := by
    rw [head_post, U32.cast_U64_val_eq, digit_post]
  have divisor_eq : divisor.val = head.val + 1 := by rw [divisor_post]
  have div_pos : 0 < divisor.val := by omega
  have single := digit_bounds (value r.val) (value d.val) (radix ^ k.val)
    top.val head.val 1 divisor.val (by decide) div_pos
    (by simp only [Nat.mul_one, divisor_eq, head_eq]; exact Nat.le_of_lt div_hi)
    (by simp only [Nat.mul_one, divisor_eq, Nat.le_refl])
    (by rwa [head_eq]) (by rwa [top_eq]) (by rwa [top_eq]) lower upper
  have plain := quotient_bounded top divisor (value r.val) (value d.val) (radix ^ k.val)
    div_pos (by simpa only [Nat.mul_one] using single)
  simp only [k_post] at plain
  split <;> try exact plain
  split <;> try exact plain
  step as ⟨half, half_post⟩
  split <;> try exact plain
  rename_i k_nz head_nz head_lt
  have k_pos : 0 < k.val := by
    apply Nat.pos_of_ne_zero
    intro zero
    have equal : k = 0#usize := UScalar.eq_of_val_eq zero
    rw [equal] at k_nz
    contradiction
  have head_pos : 0 < head.val := by
    apply Nat.pos_of_ne_zero
    intro zero
    have equal : head = 0#u64 := UScalar.eq_of_val_eq zero
    rw [equal] at head_nz
    contradiction
  step as ⟨j, j_post⟩
  step as ⟨nextWord, nextWord_post⟩
  step as ⟨next, next_post⟩
  have next_eq : next.val = d.val[k.val - 1].val := by
    simp only [next_post, U32.cast_U64_val_eq, nextWord_post, j_post]
  have next_lt : next.val < radix := by rw [next_eq]; exact word_lt_radix _
  have head_lt : head.val < radix := by rw [head_eq]; exact word_lt_radix _
  have result := scaled_quotient_spec top head next base divisor
    (value r.val) (value d.val) (radix ^ k.val) base_eq head_pos head_lt next_lt divisor_eq
    (by rwa [head_eq]) (by rwa [divisor_eq, head_eq]) (by rwa [top_eq]) (by rwa [top_eq]) lower upper
    (fun scale carry rounded => by
      rw [head_eq]
      apply divisor_scaled d.val k.val dk k_pos dsmall
      rwa [← next_eq])
  simpa only [k_post] using result

theorem estimate_spec (r d : Slice U32) (used : Usize)
    (capacity : r.length = d.length + 1) (pos : 0 < used.val) (bound : used.val ≤ d.length)
    (trimmed : value d.val < radix ^ used.val)
    (lower : value d.val ≤ value r.val) (upper : value r.val < value d.val * radix) :
    estimate.estimate r d used ⦃ guess => 0 < guess.val ∧ value d.val * guess.val ≤ value r.val ⦄ := by
  apply WP.spec_mono (estimate_full r d used capacity pos bound trimmed lower upper)
  exact fun _ h => ⟨h.1, h.2.1⟩

@[step]
theorem estimate_progress (r d : Slice U32) (used : Usize)
    (capacity : r.length = d.length + 1) (pos : 0 < used.val) (bound : used.val ≤ d.length)
    (trimmed : value d.val < radix ^ used.val)
    (lower : value d.val ≤ value r.val) (upper : value r.val < value d.val * radix)
    (normalized : radix ^ (used.val - 1) ≤ value d.val) :
    estimate.estimate r d used ⦃ guess =>
      0 < guess.val ∧ value d.val * guess.val ≤ value r.val ∧ value r.val < 4 * (value d.val * guess.val) ⦄ := by
  apply WP.spec_mono (estimate_full r d used capacity pos bound trimmed lower upper)
  exact fun _ h => ⟨h.1, h.2.1, h.2.2 normalized⟩

#print axioms estimate_spec
#print axioms estimate_progress

end Trial
