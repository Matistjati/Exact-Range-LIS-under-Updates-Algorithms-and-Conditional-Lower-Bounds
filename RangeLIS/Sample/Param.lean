import RangeLIS.Sample.ParamDefs
import RangeLIS.PivotAlgRateAux

/-!
# The computed parameters are right, and cheap

`params_spec`, for `n ≥ 1`, `3/4 ≤ p/q ≤ 1` and `δ = dn/dd ≤ 1`: the cap, the block length and the number of pivots are within constant
factors of `n^a`, `n^(2 − 2a)` and `n^(1 − a) (1 + ln(nT/δ))`, and the number of pivots is large enough for the error `δ`.
`params_cost`: at most `10 lg n (1 + ln(nT/δ))` steps.
-/

namespace RangeLIS.Sample

open Steps PivotAlg

theorem bitsS_spec (n : ℕ) : (bitsS n).cost = (bitsS n).val + 1 ∧ n < 2 ^ (bitsS n).val ∧
    (1 ≤ n → 1 ≤ (bitsS n).val ∧ 2 ^ ((bitsS n).val - 1) ≤ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bitsS]
    by_cases h : n = 0
    · simp [h]
    · obtain ⟨h1, h2, h3⟩ := ih (n / 2) (by omega)
      simp only [h, ite_false, val_bind, cost_bind, cost_tick, cost_pure, val_pure, h1]
      refine ⟨by omega, ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rw [pow_succ]; omega
      · rw [Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
        · have : (bitsS (n / 2)).val = 0 := by rw [h0, bitsS]; simp
          rw [this]; simp; omega
        · obtain ⟨h4, h5⟩ := h3 h0
          obtain ⟨e, he⟩ : ∃ e, (bitsS (n / 2)).val = e + 1 := ⟨_, (Nat.sub_add_cancel h4).symm⟩
          rw [he, Nat.add_sub_cancel] at h5
          rw [he, pow_succ]; omega

theorem pow2S_spec (k : ℕ) : (pow2S k).val = 2 ^ k ∧ (pow2S k).cost = k + 1 := by
  induction k with
  | zero => simp [pow2S]
  | succ k ih => simp [pow2S, ih.1, ih.2, pow_succ, mul_comm, add_comm]

/-- `2^⌊(u/v) k⌋` against `n^(u/v)`, for `2^k ≤ n < 2^(k+1)` and `u ≤ v`. -/
theorem pow2_floor {n k u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    ((2 ^ (u * k / v) : ℕ) : ℝ) ≤ (n : ℝ) ^ ((u : ℝ) / v) ∧ (n : ℝ) ^ ((u : ℝ) / v) ≤ 4 * ((2 ^ (u * k / v) : ℕ) : ℝ) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have he0 : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have he1 : (u : ℝ) / v ≤ 1 := by rw [div_le_one hvR]; exact_mod_cast huv
  have h1' : (2 : ℝ) ^ (k : ℝ) ≤ n := by rw [Real.rpow_natCast]; exact_mod_cast h1
  have h2' : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h2.le
    rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this
  have e : ((u * k : ℕ) : ℝ) / v = k * ((u : ℝ) / v) := by push_cast; ring
  have f1 : ((u * k / v : ℕ) : ℝ) ≤ k * ((u : ℝ) / v) := e ▸ Nat.cast_div_le
  have f2 : k * ((u : ℝ) / v) ≤ ((u * k / v : ℕ) : ℝ) + 1 := by
    rw [← e, div_le_iff₀ hvR]
    have := Nat.lt_div_mul_add (a := u * k) hv
    have h : u * k ≤ (u * k / v + 1) * v := by rw [Nat.add_mul, Nat.one_mul]; exact this.le
    exact_mod_cast h
  have g : ((2 ^ (u * k / v) : ℕ) : ℝ) = (2 : ℝ) ^ ((u * k / v : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  rw [g]
  constructor
  · calc _ ≤ (2 : ℝ) ^ (k * ((u : ℝ) / v)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) f1
      _ = ((2 : ℝ) ^ (k : ℝ)) ^ ((u : ℝ) / v) := Real.rpow_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1' he0
  · calc _ ≤ ((2 : ℝ) ^ ((k : ℝ) + 1)) ^ ((u : ℝ) / v) := Real.rpow_le_rpow (Nat.cast_nonneg _) h2' he0
      _ = (2 : ℝ) ^ (((k : ℝ) + 1) * ((u : ℝ) / v)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (((u * k / v : ℕ) : ℝ) + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num; ring

/-- The number of digits `e` of `⌊x⌋ + 1`: `ln x ≤ e ≤ 2 (1 + ln x)` for `x ≥ 1`. -/
theorem bits_log {x : ℝ} {N e : ℕ} (hx : 1 ≤ x) (h1 : x ≤ N) (h2 : (N : ℝ) ≤ x + 1) (h3 : N < 2 ^ e) (h4 : 2 ^ (e - 1) ≤ N)
    (h5 : 1 ≤ e) : Real.log x ≤ e ∧ (e : ℝ) ≤ 2 + 2 * Real.log x := by
  have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlx := Real.log_nonneg hx
  constructor
  · have : x ≤ (2 : ℝ) ^ e := h1.trans (by exact_mod_cast h3.le)
    have h := Real.log_le_log (by linarith) this
    rw [Real.log_pow] at h
    have h0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h4
    have h6 : (2 : ℝ) ^ d ≤ N := by exact_mod_cast h4
    have h7 : (2 : ℝ) ^ d ≤ 2 * x := by linarith
    have h := Real.log_le_log (by positivity) h7
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h
    push_cast
    by_contra hc
    have h8 : 1 + 2 * Real.log x < d := by linarith
    nlinarith

section
variable {p q T dn dd n : ℕ} (hq : 0 < q) (hp : 3 * q ≤ 4 * p) (hpq : p ≤ q) (hT : 1 ≤ T) (hdn : 0 < dn) (hdd : dn ≤ dd)
  (hn : 1 ≤ n)
include hdn hdd hn hT

omit hdd hn hT in
theorem floor_succ (m : ℕ) : (m : ℝ) / dn ≤ ((m / dn + 1 : ℕ) : ℝ) ∧ ((m / dn + 1 : ℕ) : ℝ) ≤ m / dn + 1 := by
  have h : (0 : ℝ) < dn := by exact_mod_cast hdn
  constructor
  · rw [div_le_iff₀ h]
    have := Nat.lt_div_mul_add (a := m) hdn
    have h : m ≤ (m / dn + 1) * dn := by rw [Nat.add_mul, Nat.one_mul]; exact this.le
    exact_mod_cast h
  · push_cast
    linarith [Nat.cast_div_le (α := ℝ) (m := m) (n := dn)]

theorem digits : let e := (bitsS (n * T * dd / dn + 1)).val
    Real.log (n * T / ((dn : ℝ) / dd)) ≤ e ∧ (e : ℝ) ≤ 2 * lgK n T ((dn : ℝ) / dd) := by
  intro e
  have hd : (0 : ℝ) < dn := by exact_mod_cast hdn
  have hd' : (0 : ℝ) < dd := by exact_mod_cast hdn.trans_le hdd
  obtain ⟨-, h1, h2⟩ := bitsS_spec (n * T * dd / dn + 1)
  obtain ⟨h3, h4⟩ := h2 (Nat.le_add_left 1 _)
  obtain ⟨h5, h6⟩ := floor_succ hdn (n * T * dd)
  have ex : ((n * T * dd : ℕ) : ℝ) / dn = n * T / ((dn : ℝ) / dd) := by push_cast; field_simp
  rw [ex] at h5 h6
  have hx : (1 : ℝ) ≤ n * T / ((dn : ℝ) / dd) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h7 : (dn : ℝ) / dd ≤ 1 := by rw [div_le_one hd']; exact_mod_cast hdd
    have h8 : (1 : ℝ) ≤ n * T := by exact_mod_cast Nat.mul_le_mul hn hT
    linarith
  obtain ⟨h7, h8⟩ := bits_log hx h5 h6 h1 h4 h3
  exact ⟨h7, by unfold lgK; linarith⟩

include hq hp hpq

/-- **The parameters are right.** -/
theorem params_spec : let P := (paramsS p q T dn dd n).val; let a : ℝ := (p : ℝ) / q; let δ : ℝ := (dn : ℝ) / dd
    ((P.τ : ℝ) ≤ (n : ℝ) ^ a ∧ (n : ℝ) ^ a ≤ 4 * P.τ) ∧
    (1 ≤ P.b ∧ (P.b : ℝ) ≤ (n : ℝ) ^ (2 - 2 * a) ∧ (n : ℝ) ^ (2 - 2 * a) ≤ 4 * P.b) ∧
    P.s ≤ n ∧ (P.s = n ∨ (n : ℝ) / (P.τ + 1) * Real.log (n * T / δ) ≤ P.s) ∧
      (P.s : ℝ) ≤ 9 * ((n : ℝ) ^ (1 - a) * lgK n T δ) := by
  intro P a δ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨-, h1, h2⟩ := bitsS_spec n
  obtain ⟨h3, h4⟩ := h2 hn
  obtain ⟨k, hk⟩ : ∃ k, (bitsS n).val = k + 1 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
  rw [hk, Nat.add_sub_cancel] at h4
  rw [hk] at h1
  obtain ⟨h5, h6⟩ := digits hT hdn hdd hn
  set e := (bitsS (n * T * dd / dn + 1)).val with he
  have eτ : P.τ = 2 ^ (p * k / q) := by simp [P, paramsS, hk, (pow2S_spec _).1]
  have eb : P.b = 2 ^ ((2 * q - 2 * p) * k / q) := by simp [P, paramsS, hk, (pow2S_spec _).1]
  have es : P.s = min n (n * e / (P.τ + 1) + 1) := by rw [eτ]; simp [P, paramsS, hk, (pow2S_spec _).1, he]
  have ha : ((2 * q - 2 * p : ℕ) : ℝ) / q = 2 - 2 * a := by
    rw [Nat.cast_sub (by omega)]; push_cast; simp only [a]; field_simp
  have H1 := pow2_floor hq hpq h4 h1
  have H2 := pow2_floor (u := 2 * q - 2 * p) hq (by omega) h4 h1
  rw [← eτ] at H1
  rw [← eb, ha] at H2
  have ha1 : a ≤ 1 := by simp only [a]; rw [div_le_one hqR]; exact_mod_cast hpq
  have hd : (0 : ℝ) < dn := by exact_mod_cast hdn
  have hd' : (0 : ℝ) < dd := by exact_mod_cast hdn.trans_le hdd
  have hδ : 0 < δ := div_pos hd hd'
  have hδ1 : δ ≤ 1 := by simp only [δ]; rw [div_le_one hd']; exact_mod_cast hdd
  have hΛ := (one_le_lgK hn hT hδ hδ1).2
  refine ⟨H1, ⟨by rw [eb]; exact Nat.one_le_two_pow, H2⟩, by rw [es]; exact min_le_left _ _, ?_, ?_⟩
  all_goals obtain ⟨f1, f2⟩ := floor_succ (dn := P.τ + 1) (Nat.succ_pos _) (n * e)
  · rcases le_total n (n * e / (P.τ + 1) + 1) with h | h
    · left; rw [es, min_eq_left h]
    · right
      rw [es, min_eq_right h]
      refine le_trans ?_ f1
      push_cast
      rw [div_mul_eq_mul_div]
      gcongr
  · have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have h7 : (n : ℝ) / (P.τ + 1) ≤ 4 * (n : ℝ) ^ (1 - a) := by
      rw [div_le_iff₀ (by positivity), Real.rpow_sub hx, Real.rpow_one]
      have h8 : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos hx a
      have h9 : (n : ℝ) ^ a ≤ 4 * (P.τ + 1) := H1.2.trans (by linarith)
      calc (n : ℝ) = n / (n : ℝ) ^ a * (n : ℝ) ^ a := by field_simp
        _ ≤ n / (n : ℝ) ^ a * (4 * (P.τ + 1)) := by gcongr
        _ = _ := by ring
    have h8 := one_le_pow hn (sub_nonneg.2 ha1)
    have h10 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - a) * lgK n T δ := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ _ := by gcongr
    calc (P.s : ℝ) ≤ ((n * e / (P.τ + 1) + 1 : ℕ) : ℝ) := by rw [es]; exact_mod_cast min_le_right _ _
      _ ≤ _ := f2
      _ = (n : ℝ) / (P.τ + 1) * e + 1 := by push_cast; ring
      _ ≤ 4 * (n : ℝ) ^ (1 - a) * (2 * lgK n T δ) + (n : ℝ) ^ (1 - a) * lgK n T δ := by gcongr
      _ = _ := by ring

omit hq in
/-- **The parameters are cheap.** -/
theorem params_cost : ((paramsS p q T dn dd n).cost : ℝ) ≤ 10 * lg n * lgK n T ((dn : ℝ) / dd) := by
  obtain ⟨c1, h1, h2⟩ := bitsS_spec n
  obtain ⟨h3, h4⟩ := h2 hn
  obtain ⟨-, h6⟩ := digits hT hdn hdd hn
  have c2 := (bitsS_spec (n * T * dd / dn + 1)).1
  set e := (bitsS (n * T * dd / dn + 1)).val
  have h5 : (bitsS n).val ≤ lg n := by
    have : (bitsS n).val - 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (h4.trans (by omega))
    unfold lg; omega
  have d1 : p * ((bitsS n).val - 1) / q ≤ (bitsS n).val - 1 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hpq)
  have d2 : (2 * q - 2 * p) * ((bitsS n).val - 1) / q ≤ (bitsS n).val - 1 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
  have h7 : (paramsS p q T dn dd n).cost ≤ 3 * lg n + e + 3 := by
    simp only [paramsS, cost_bind, cost_tick, cost_pure, (pow2S_spec _).2, c1, c2]
    omega
  have hd : (0 : ℝ) < dn := by exact_mod_cast hdn
  have hd' : (0 : ℝ) < dd := by exact_mod_cast hdn.trans_le hdd
  have hΛ := (one_le_lgK hn hT (div_pos hd hd') (by rw [div_le_one hd']; exact_mod_cast hdd)).2
  have hl : (1 : ℝ) ≤ lg n := by simpa using one_le_lg_pow n 1
  have h8 : ((paramsS p q T dn dd n).cost : ℝ) ≤ 3 * lg n + e + 3 := by exact_mod_cast h7
  set Λ := lgK n T ((dn : ℝ) / dd)
  have h9 : (0 : ℝ) ≤ (lg n - 1) * (Λ - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

end

end RangeLIS.Sample
