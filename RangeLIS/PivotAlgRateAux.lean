import RangeLIS.PivotAlgRateDefs

/-!
# The structure of R2 with stored pivots: from the bounds in `n, τ, B, R, s` to powers of `n`

Elementary inequalities for `PivotAlgRate.lean`, for `τ = ⌊n^t⌋` and `B = ⌈n^β⌉`: the bounds of `r2_time` and
`r2Memory_le`, with the bounds of a √N structure for `P`, are at most a constant times a power of `n` and of `lg n`.
-/

namespace RangeLIS.PivotAlg

open Adaptive Headline Finset

/-! ### Powers of `n`, and the sizes of `τ`, `B` and the sample -/

section
variable {n : ℕ} (h0 : 1 ≤ n)
include h0

theorem one_le_cast : (1 : ℝ) ≤ n := by exact_mod_cast h0

theorem one_le_pow {e : ℝ} (he : 0 ≤ e) : (1 : ℝ) ≤ (n : ℝ) ^ e := Real.one_le_rpow (one_le_cast h0) he

theorem pow_mono {e f : ℝ} (h : e ≤ f) : (n : ℝ) ^ e ≤ (n : ℝ) ^ f :=
  Real.rpow_le_rpow_of_exponent_le (one_le_cast h0) h

theorem pow_mul (e f : ℝ) : (n : ℝ) ^ e * (n : ℝ) ^ f = (n : ℝ) ^ (e + f) :=
  (Real.rpow_add (lt_of_lt_of_le one_pos (one_le_cast h0)) e f).symm

theorem pow_le_self {e : ℝ} (he : e ≤ 1) : (n : ℝ) ^ e ≤ n := by
  simpa using pow_mono h0 he

theorem cap_le {t : ℝ} (ht : t ≤ 1) : ⌊(n : ℝ) ^ t⌋₊ ≤ n := by
  have h := (Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ t)).trans (pow_le_self h0 ht)
  exact_mod_cast h

theorem block_le {β : ℝ} (hβ : β ≤ 1) : ⌈(n : ℝ) ^ β⌉₊ ≤ n := Nat.ceil_le.2 (pow_le_self h0 hβ)

theorem block_pos (β : ℝ) : 1 ≤ ⌈(n : ℝ) ^ β⌉₊ :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_cast h0)) β)

theorem block_le_two {β : ℝ} (hβ : 0 ≤ β) : (⌈(n : ℝ) ^ β⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ β := by
  have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ β)
  have h2 := one_le_pow h0 hβ
  linarith

theorem one_le_lgK {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (n * T / δ) ∧ 1 ≤ lgK n T δ := by
  have h : 0 ≤ Real.log (n * T / δ) := by
    refine Real.log_nonneg ((le_div_iff₀ hδ).2 ?_)
    have h1 : (1 : ℝ) ≤ n * T := by exact_mod_cast Nat.mul_le_mul h0 hT
    linarith
  exact ⟨h, by unfold lgK; linarith⟩

/-- The number of pivots is at most `n^(1 − t) · lgK`. -/
theorem sampleSize_le_pow {t : ℝ} (ht : t ≤ 1) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (sampleSize n ⌊(n : ℝ) ^ t⌋₊ (n * T / δ) : ℝ) ≤ (n : ℝ) ^ (1 - t) * lgK n T δ := by
  have hn : (0 : ℝ) < n := lt_of_lt_of_le one_pos (one_le_cast h0)
  obtain ⟨hl, -⟩ := one_le_lgK h0 hT hδ hδ1
  have h1 : (n : ℝ) / (⌊(n : ℝ) ^ t⌋₊ + 1) ≤ (n : ℝ) ^ (1 - t) := by
    rw [Real.rpow_sub hn, Real.rpow_one]
    exact div_le_div_of_nonneg_left hn.le (Real.rpow_pos_of_pos hn t) (Nat.lt_floor_add_one _).le
  have h2 : (sampleSize n ⌊(n : ℝ) ^ t⌋₊ (n * T / δ) : ℝ) ≤
      (⌈(n : ℝ) / (⌊(n : ℝ) ^ t⌋₊ + 1) * Real.log (n * T / δ)⌉₊ : ℝ) :=
    Nat.cast_le.2 (min_le_right _ _)
  have h3 := (Nat.ceil_lt_add_one (mul_nonneg (by positivity : (0 : ℝ) ≤ n / (⌊(n : ℝ) ^ t⌋₊ + 1)) hl)).le
  have h4 := one_le_pow h0 (sub_nonneg.2 ht)
  calc _ ≤ _ := h2.trans h3
    _ ≤ (n : ℝ) ^ (1 - t) * Real.log (n * T / δ) + (n : ℝ) ^ (1 - t) := by gcongr
    _ = _ := by unfold lgK; ring

theorem sqrt_le_pow : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h1 : (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
  have h2 := one_le_pow h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  push_cast
  linarith

end

theorem log_le_lg {n m : ℕ} (h : m ≤ n + 2) : Nat.log 2 m + 1 ≤ lg n :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem one_le_lg_pow (n k : ℕ) : (1 : ℝ) ≤ (lg n : ℝ) ^ k :=
  one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)

theorem lg_pow_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : (lg n : ℝ) ^ j ≤ (lg n : ℝ) ^ k :=
  pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) h

/-! ### The bounds of `r2_time` and `r2Memory_le` as powers of `n`

`b = n^β`, `p = n^(1 − t)`, `Λ = lgK`; `s + 1 ≤ 2 p Λ`; an operation of `P` costs `c m lg^k` with `m ≤ 2 q`. -/

section
variable {n B τ s c k m : ℕ} {b p q w Λ : ℝ}

theorem op_le (hq : (m : ℝ) ≤ 2 * q) (hq1 : 1 ≤ q) (hc : 1 ≤ c) :
    (c : ℝ) * m * lg n ^ k + 1 ≤ 3 * (c * q * lg n ^ k) := by
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hk1 := one_le_lg_pow n k
  have h1 : (1 : ℝ) ≤ c * q * lg n ^ k := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h2 : (c : ℝ) * m * lg n ^ k ≤ c * (2 * q) * lg n ^ k := by gcongr
  linarith

theorem assignBound_le (hB : (B : ℝ) ≤ 2 * b) (hlB : Nat.log 2 B + 1 ≤ lg n) (hs : (s : ℝ) + 1 ≤ 2 * p * Λ)
    (hq : (m : ℝ) ≤ 2 * q) (hb0 : 0 ≤ b) (hp0 : 0 ≤ p) (hq1 : 1 ≤ q) (hΛ : 1 ≤ Λ) (hc : 1 ≤ c) :
    (assignBound B s (c * m * lg n ^ k) : ℝ) ≤
      (558 + 24 * c) * (b + p * q) * lg n ^ max 3 k * Λ := by
  have hlR : (Nat.log 2 B : ℝ) + 1 ≤ lg n := by exact_mod_cast hlB
  set e := max 3 k
  have hm3 := lg_pow_mono n (le_max_left 3 k)
  have hmk := lg_pow_mono n (le_max_right 3 k)
  have h1 : (279 : ℝ) * B * (Nat.log 2 B + 1) ^ 3 ≤ 558 * b * lg n ^ e * Λ := by
    calc _ ≤ 279 * (2 * b) * (lg n : ℝ) ^ 3 := by gcongr
      _ ≤ 279 * (2 * b) * (lg n : ℝ) ^ e := by gcongr
      _ = 558 * b * (lg n : ℝ) ^ e * 1 := by ring
      _ ≤ _ := by gcongr
  have h2 := op_le (n := n) (k := k) hq hq1 hc
  have h3 : (4 : ℝ) * (s + 1) * (c * m * lg n ^ k + 1) ≤ 24 * c * (p * q) * lg n ^ e * Λ := by
    calc _ ≤ 4 * (2 * p * Λ) * (3 * (c * q * (lg n : ℝ) ^ k)) := by gcongr
      _ ≤ 4 * (2 * p * Λ) * (3 * (c * q * (lg n : ℝ) ^ e)) := by gcongr
      _ = _ := by ring
  have h4 : (0 : ℝ) ≤ 558 * (p * q) * lg n ^ e * Λ + 24 * c * b * lg n ^ e * Λ := by positivity
  rw [assignBound]
  push_cast
  linarith

theorem queryBound_le (hdiv : ((n / B : ℕ) : ℝ) ≤ w) (hlB : Nat.log 2 B + 1 ≤ lg n)
    (hlτ : Nat.log 2 (τ + 1) + 1 ≤ lg n) {v : ℝ} (hτ : (τ : ℝ) + 1 ≤ 2 * v) (hs : (s : ℝ) + 1 ≤ 2 * p * Λ)
    (hq : (m : ℝ) ≤ 2 * q) (hw : 1 ≤ w) (hv : 0 ≤ v) (hp0 : 0 ≤ p) (hq1 : 1 ≤ q) (hΛ : 1 ≤ Λ)
    (hc : 1 ≤ c) :
    (queryBound n B τ s (c * m * lg n ^ k) : ℝ) ≤
      (640 + 12 * c) * (w * v + p * q) * lg n ^ max 5 k * Λ := by
  have hl1 : (1 : ℝ) ≤ lg n := by simpa using one_le_lg_pow n 1
  have hlR : (Nat.log 2 B : ℝ) + 1 ≤ lg n := by exact_mod_cast hlB
  have hlR' : (Nat.log 2 (τ + 1) : ℝ) + 1 ≤ lg n := by exact_mod_cast hlτ
  set e := max 5 k
  have hm5 := lg_pow_mono n (le_max_left 5 k)
  have hmk := lg_pow_mono n (le_max_right 5 k)
  have h0 : ((n / B : ℕ) : ℝ) + Nat.log 2 B + 1 ≤ 2 * (w * lg n) := by nlinarith
  have h1 : (160 : ℝ) * ((n / B : ℕ) + Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) *
      (Nat.log 2 B + 1) ^ 3 ≤ 640 * (w * v) * lg n ^ e * Λ := by
    calc _ ≤ 160 * (2 * (w * lg n)) * ((2 * v) * lg n) * (lg n : ℝ) ^ 3 := by gcongr
      _ = 640 * (w * v) * (lg n : ℝ) ^ 5 * 1 := by ring
      _ ≤ _ := by gcongr
  have h2 := op_le (n := n) (k := k) hq hq1 hc
  have h3 : (2 : ℝ) * (s + 1) * (c * m * lg n ^ k + 1) ≤ 12 * c * (p * q) * lg n ^ e * Λ := by
    calc _ ≤ 2 * (2 * p * Λ) * (3 * (c * q * (lg n : ℝ) ^ k)) := by gcongr
      _ ≤ 2 * (2 * p * Λ) * (3 * (c * q * (lg n : ℝ) ^ e)) := by gcongr
      _ = _ := by ring
  have h4 : (0 : ℝ) ≤ 640 * (p * q) * lg n ^ e * Λ + 12 * c * (w * v) * lg n ^ e * Λ := by positivity
  rw [queryBound]
  push_cast at h1 ⊢
  linarith

theorem instance_le (h0 : 1 ≤ n) (hc : 1 ≤ c) :
    (c : ℝ) * (n + 1) * lg n ^ k + n + 1 ≤ 4 * (c * n * lg n ^ k) := by
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hn := one_le_cast h0
  have hk1 := one_le_lg_pow n k
  have h1 : (n : ℝ) ≤ c * n * lg n ^ k := by
    calc (n : ℝ) = 1 * n * 1 := by ring
      _ ≤ _ := by gcongr
  have h2 : (c : ℝ) * (n + 1) * lg n ^ k ≤ c * (2 * n) * lg n ^ k := by gcongr; linarith
  linarith

theorem rebuildBound_le (h0 : 1 ≤ n) (hc : 1 ≤ c) :
    (rebuildBound n (c * (n + 1) * lg n ^ k) : ℝ) ≤ 12 * c * n * lg n ^ k := by
  have := instance_le (k := k) h0 hc
  rw [rebuildBound]
  push_cast
  linarith

theorem buildBound_le (h0 : 1 ≤ n) (hlB : Nat.log 2 B + 1 ≤ lg n) (hs : (s : ℝ) + 1 ≤ 2 * p * Λ) (hp : 1 ≤ p)
    (hΛ : 1 ≤ Λ) (hc : 1 ≤ c) :
    (buildBound n B s (c * (n + 1) * lg n ^ k) : ℝ) ≤ (560 + 32 * c) * (p * n) * lg n ^ max 3 k * Λ := by
  have hn := one_le_cast h0
  have hlR : (Nat.log 2 B : ℝ) + 1 ≤ lg n := by exact_mod_cast hlB
  set m := max 3 k
  have hm3 := lg_pow_mono n (le_max_left 3 k)
  have hmk := lg_pow_mono n (le_max_right 3 k)
  have h1 : (280 : ℝ) * (n + 1) * (Nat.log 2 B + 1) ^ 3 ≤ 560 * (p * n) * lg n ^ m * Λ := by
    calc _ ≤ 280 * (2 * n) * (lg n : ℝ) ^ 3 := by gcongr; linarith
      _ = 560 * (1 * n) * (lg n : ℝ) ^ 3 * 1 := by ring
      _ ≤ _ := by gcongr
  have h2 : (4 : ℝ) * (s + 1) * (c * (n + 1) * lg n ^ k + n + 1) ≤ 32 * c * (p * n) * lg n ^ m * Λ := by
    calc _ ≤ 4 * (2 * p * Λ) * (4 * (c * n * (lg n : ℝ) ^ k)) := by gcongr; exact instance_le h0 hc
      _ ≤ 4 * (2 * p * Λ) * (4 * (c * n * (lg n : ℝ) ^ m)) := by gcongr
      _ = _ := by ring
  rw [buildBound]
  push_cast
  linarith

/-- The pivots built again, on average: `(n/R + 2 + δ) s/n ≤ 4 q p Λ / n`, and one costs at most `12 c n lg^k`. -/
theorem average_rebuild_le (h0 : 1 ≤ n) (hc : 1 ≤ c) {R : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    (hR : (n : ℝ) / R ≤ q) (hq1 : 1 ≤ q) (hs : (s : ℝ) ≤ p * Λ) :
    ((n : ℝ) / R + 2 + δ) * s / n * rebuildBound n (c * (n + 1) * lg n ^ k) ≤ 48 * c * (p * q) * lg n ^ k * Λ := by
  have hn : (0 : ℝ) < n := lt_of_lt_of_le one_pos (one_le_cast h0)
  have h1 : (n : ℝ) / R + 2 + δ ≤ 4 * q := by linarith
  have h2 : 0 ≤ p * Λ := (Nat.cast_nonneg s).trans hs
  have h3 : 0 ≤ (4 * q) * (p * Λ) / n := by positivity
  calc _ ≤ (4 * q) * (p * Λ) / n * (12 * c * n * (lg n : ℝ) ^ k) := by
        exact mul_le_mul (by gcongr) (rebuildBound_le h0 hc) (Nat.cast_nonneg _) h3
    _ = _ := by field_simp; ring

/-- The memory: `R` assignments to an instance cost no more than `Õ(n)`. -/
theorem memoryBound_le (h0 : 1 ≤ n) (hlB : Nat.log 2 B + 1 ≤ lg n) (hs : (s : ℝ) + 1 ≤ 2 * p * Λ) (hp : 1 ≤ p)
    (hΛ : 1 ≤ Λ) (hc : 1 ≤ c) {R c' k' : ℕ} (hc' : 1 ≤ c') (hm1 : 1 ≤ m) (hR : R * m ≤ 6 * n) :
    (memoryBound n B R s (c * (n + 1) * lg n ^ k) (c' * m * lg n ^ k') : ℝ) ≤
      (560 + 32 * c + 96 * c') * (p * n) * lg n ^ max 3 (max k k') * Λ := by
  have h1 := buildBound_le (k := k) h0 hlB hs hp hΛ hc
  set e := max 3 (max k k')
  have h2 : (560 + 32 * (c : ℝ)) * (p * n) * lg n ^ max 3 k * Λ ≤ (560 + 32 * c) * (p * n) * lg n ^ e * Λ := by
    have := lg_pow_mono n (max_le_max_left 3 (le_max_left k k'))
    gcongr
  have h3 : ((R * (c' * m * lg n ^ k' + 1) : ℕ) : ℝ) ≤ 12 * (c' * n * lg n ^ k') := by
    have hR' : (R : ℝ) * m ≤ 6 * n := by exact_mod_cast hR
    have hc'' : (1 : ℝ) ≤ c' := by exact_mod_cast hc'
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hk1 := one_le_lg_pow n k'
    have h4 : (R : ℝ) ≤ c' * (R * m) * lg n ^ k' := by
      calc (R : ℝ) = 1 * (R * 1) * 1 := by ring
        _ ≤ _ := by gcongr
    have h5 : (c' : ℝ) * (R * m) * lg n ^ k' ≤ c' * (6 * n) * lg n ^ k' := by gcongr
    push_cast
    calc _ = (c' : ℝ) * (R * m) * lg n ^ k' + R := by ring
      _ ≤ _ := by linarith
  have h6 : (4 : ℝ) * (s + 1) * (R * (c' * m * lg n ^ k' + 1) : ℕ) ≤ 96 * c' * (p * n) * lg n ^ e * Λ := by
    have hk := lg_pow_mono n ((le_max_right k k').trans (le_max_right 3 (max k k')))
    calc _ ≤ 4 * (2 * p * Λ) * (12 * (c' * n * (lg n : ℝ) ^ k')) := by gcongr
      _ ≤ 4 * (2 * p * Λ) * (12 * (c' * n * (lg n : ℝ) ^ e)) := by gcongr
      _ = _ := by ring
  have h7 : memoryBound n B R s (c * (n + 1) * lg n ^ k) (c' * m * lg n ^ k') =
      buildBound n B s (c * (n + 1) * lg n ^ k) + 4 * (s + 1) * (R * (c' * m * lg n ^ k' + 1)) := by
    rw [memoryBound, buildBound]
    ring
  rw [h7]
  push_cast at h1 h6 ⊢
  linarith

end

end RangeLIS.PivotAlg
