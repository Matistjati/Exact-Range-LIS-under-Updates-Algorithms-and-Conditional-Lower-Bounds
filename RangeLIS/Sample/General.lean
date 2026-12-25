import RangeLIS.TreePivot
import RangeLIS.TreePivotRate
import RangeLIS.SqrtAlg

/-!
# The pivot structure for other caps, block lengths and sample sizes

`R6` is stated for `τ = ⌊n^a⌋`, `b = ⌈n^(2 − 2a)⌉` and one sample size. Here:
* `gen_time`: `tp_time` for every sample size `s ≤ n` that is `n` or at least `n/(τ + 1) ln(nT/δ)`. No new probability argument: such an `s` is the
  sample size of `tp_time` for an error `δ' ≤ δ`.
* `gen_rate`: the bounds as powers of `n`, for `τ`, `b` and `s` that are right up to constant factors.
-/

namespace RangeLIS.Sample

open Adaptive Headline Finset PivotAlg TreeAlg TreePivot SqrtAlg

/-- **Every large enough sample size is the one of `tp_time`, for a smaller error.** -/
theorem exists_error {n T τ s : ℕ} (h0 : 1 ≤ n) (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hs : s ≤ n)
    (hs' : s = n ∨ (n : ℝ) / (τ + 1) * Real.log (n * T / δ) ≤ s) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ s = sampleSize n τ (n * T / δ') := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h0
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hnT : (0 : ℝ) < n * T := by positivity
  have hτ : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
  set y : ℝ := s * (τ + 1) / n with hy
  have ey : (n : ℝ) / (τ + 1) * y = s := by rw [hy]; field_simp
  rcases le_total (n * T * Real.exp (-y)) δ with h | h
  · refine ⟨_, by positivity, h, ?_⟩
    have e : (n : ℝ) * T / (n * T * Real.exp (-y)) = Real.exp y := by
      rw [Real.exp_neg]; field_simp
    rw [sampleSize, e, Real.log_exp, ey, Nat.ceil_natCast, min_eq_right hs]
  · refine ⟨δ, hδ, le_rfl, ?_⟩
    have h1 : y ≤ Real.log (n * T / δ) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
      calc Real.exp y * δ ≤ Real.exp y * (n * T * Real.exp (-y)) := by gcongr
        _ = n * T * (Real.exp y * Real.exp (-y)) := by ring
        _ = _ := by rw [← Real.exp_add]; simp
    have h2 : (s : ℝ) ≤ (n : ℝ) / (τ + 1) * Real.log (n * T / δ) := by rw [← ey]; gcongr
    have h3 : s ≤ ⌈(n : ℝ) / (τ + 1) * Real.log (n * T / δ)⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil _)
    rcases hs' with rfl | h4
    · exact (min_eq_left h3).symm
    · rw [sampleSize, le_antisymm (Nat.ceil_le.2 h4) h3, min_eq_right hs]

theorem gen_time (P : PrefixAlg) (hP : P.toOneSided.Exact) (a₀ : Arr) {n cb ca cq : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n)
    (hb : P.Bounds n cb ca cq) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (τ R : ℕ) (hR : 1 ≤ R) {s : ℕ} (hs : s ≤ n)
    (hs' : s = n ∨ (n : ℝ) / (τ + 1) * Real.log (n * T / δ) ≤ s) :
    MonteCarlo a₀ T δ (samples n s) (tpAns P τ R a₀) ∧
    (∀ S ∈ samples n s,
      (tpBuild P τ R (S.sort (· ≤ ·)) a₀).cost ≤ cBuild * (n + 1) * lgn n ^ 4 + 4 * (s + 1) * (cb + n + 1) ∧
      ∀ h : List AOp,
        (∀ l r, (tpQuery P (tpState P τ R a₀ S h) l r).cost ≤ (cWin + 1) * lgn n ^ 2 + 2 * (s + 1) * (cq + 1)) ∧
        (∀ x v, (tpAssign P τ (tpState P τ R a₀ S h) x v).cost ≤
          cAssign * (n + 1) * lgn n ^ 4 + (4 * (s + 1) * (ca + 1) + s * rebuildBound n cb)) ∧
        tpMemory P τ R a₀ S h ≤
          cMemory * (n + 1) * lgn n ^ 5 + 4 * (s + 1) * (cb + n + 1 + R * (ca + 1))) ∧
    (∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ t ≤ T,
      average (samples n s) (fun S => tpAssignTotal P τ R a₀ adv S t) ≤
        numAssign a₀ adv t * ((cTotal * (τ + 1) * lgn n ^ 5 + 4 * (s + 1) * (ca + 1) : ℕ) +
            ((n : ℝ) / R + 2) * s / n * rebuildBound n cb) +
          t * (δ / n * ((cTotal * (τ + 1) * lgn n ^ 5 + 4 * (s + 1) * (ca + 1) : ℕ) + s * rebuildBound n cb))) := by
  obtain ⟨δ', h1, h2, h3⟩ := exists_error h0 hT hδ hs hs'
  have H := tp_time P hP a₀ hn hb T δ' h1 τ R hR h3
  have e : pivotSpace n τ T δ' = samples n s := by rw [pivotSpace, ← h3]
  rw [e] at H
  refine ⟨⟨H.1.1, fun adv hadv => (H.1.2 adv hadv).trans h2⟩, fun S hS => ⟨(H.2.1 S hS).1, fun h => ?_⟩,
    fun adv hadv t ht => (H.2.2 h0 adv hadv t ht).trans (by gcongr)⟩
  obtain ⟨h4, h5, h6⟩ := (H.2.1 S hS).2 h
  refine ⟨h4, fun x v => (h5 x v).trans ?_, h6⟩
  have h7 : (rebuilt R S h x).card ≤ s := (card_filter_le _ _).trans (mem_samples.1 hS).2.le
  gcongr

/-- **The bounds as powers of `n`**, for a cap `τ ≤ n^a`, a block length `b` between `n^(2 − 2a)/4` and `n^(2 − 2a)`, and at most
`9 n^(1 − a) (1 + ln(nT/δ))` pivots. -/
theorem gen_rate (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) {τ b s : ℕ} (hτ : (τ : ℝ) ≤ (n : ℝ) ^ a) (hb1 : 1 ≤ b)
    (hb : (b : ℝ) ≤ (n : ℝ) ^ (2 - 2 * a)) (hb' : (n : ℝ) ^ (2 - 2 * a) ≤ 4 * b) (hs : s ≤ n)
    (hs' : s = n ∨ (n : ℝ) / (τ + 1) * Real.log (n * T / δ) ≤ s) (hs9 : (s : ℝ) ≤ 9 * ((n : ℝ) ^ (1 - a) * lgK n T δ)) :
    MonteCarlo a₀ T δ (samples n s) (tpAns (sqrtAlgB b) τ b a₀) ∧
    (∀ S ∈ samples n s,
      ((tpBuild (sqrtAlgB b) τ b (S.sort (· ≤ ·)) a₀).cost : ℝ) ≤ 20000000 * (n : ℝ) ^ (2 - a) * lg n ^ 4 * lgK n T δ ∧
      ∀ h : List AOp,
        (∀ l r, ((tpQuery (sqrtAlgB b) (tpState (sqrtAlgB b) τ b a₀ S h) l r).cost : ℝ) ≤
          20000000 * (n : ℝ) ^ (3 - 3 * a) * lg n ^ 2 * lgK n T δ) ∧
        (∀ x v, ((tpAssign (sqrtAlgB b) τ (tpState (sqrtAlgB b) τ b a₀ S h) x v).cost : ℝ) ≤
          20000000 * (n : ℝ) ^ (2 - a) * lg n ^ 4 * lgK n T δ) ∧
        (tpMemory (sqrtAlgB b) τ b a₀ S h : ℝ) ≤ 20000000 * (n : ℝ) ^ (2 - a) * lg n ^ 5 * lgK n T δ) ∧
    (∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ t ≤ T,
      average (samples n s) (fun S => tpAssignTotal (sqrtAlgB b) τ b a₀ adv S t) ≤
        25000000 * (numAssign a₀ adv t * (n : ℝ) ^ a + t * (δ * (n : ℝ) ^ (3 - 3 * a))) * lg n ^ 5 * lgK n T δ) := by
  have hx : (0 : ℝ) < n := lt_of_lt_of_le one_pos (one_le_cast h0)
  have hn1 := one_le_cast h0
  have hbn : b ≤ n := by exact_mod_cast hb.trans (pow_le_self h0 (by linarith))
  have hbP := sqrtAlgB_bounds hb1 (hbn.trans (Nat.le_succ n))
  rw [show Nat.log 2 (n + 2) + 1 = lg n from rfl] at hbP
  have H := gen_time _ (sqrtAlgB_exact hb1) a₀ hn h0 hbP hT hδ τ b hb1 hs hs'
  simp only [lgn_eq] at H
  have hΛ := (one_le_lgK h0 hT hδ hδ1).2
  set Λ := lgK n T δ with hΛdef
  set L : ℝ := (lg n : ℝ) with hL
  have hp := one_le_pow h0 (sub_nonneg.2 ha1)
  have hpΛ : (1 : ℝ) ≤ (n : ℝ) ^ (1 - a) * Λ := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hs1 : (s : ℝ) + 1 ≤ 10 * ((n : ℝ) ^ (1 - a) * Λ) := by linarith
  have hL1 : 1 ≤ L := by have := one_le_lg_pow n 1; rwa [pow_one] at this
  have hLp : ∀ k, 1 ≤ L ^ k := fun k => one_le_lg_pow n k
  have hLm : ∀ {j k : ℕ}, j ≤ k → L ^ j ≤ L ^ k := fun h => lg_pow_mono n h
  -- the exponents
  have hU := one_le_pow h0 (show 0 ≤ a by linarith)
  have hQ := one_le_pow h0 (show 0 ≤ 3 - 3 * a by linarith)
  have hq := one_le_pow h0 (show 0 ≤ 2 * a - 1 by linarith)
  have hβ := one_le_pow h0 (show 0 ≤ 2 - 2 * a by linarith)
  have hUW := pow_mono h0 (show a ≤ 2 - a by linarith)
  have hnW : (n : ℝ) ≤ (n : ℝ) ^ (2 - a) := by simpa using pow_mono h0 (show 1 ≤ 2 - a by linarith)
  have eQ : (n : ℝ) ^ (1 - a) * (n : ℝ) ^ (2 - 2 * a) = (n : ℝ) ^ (3 - 3 * a) := by
    rw [pow_mul h0]; congr 1; ring
  have eU : (n : ℝ) ^ (1 - a) * (n : ℝ) ^ (2 * a - 1) = (n : ℝ) ^ a := by
    rw [pow_mul h0]; congr 1; ring
  have eW : (n : ℝ) ^ (1 - a) * n = (n : ℝ) ^ (2 - a) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [pow_mul h0]; congr 1; ring
  have hβq : (n : ℝ) ^ (2 - 2 * a) ≤ (n : ℝ) ^ (2 * a - 1) := pow_mono h0 (by linarith)
  have hββ : (n : ℝ) ^ (2 - 2 * a) * (n : ℝ) ^ (2 - 2 * a) ≤ n := by
    rw [pow_mul h0]; exact pow_le_self h0 (by linarith)
  -- the blocks
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
  have hnb : (n : ℝ) / b ≤ 4 * (n : ℝ) ^ (2 * a - 1) := by
    have e : (n : ℝ) ^ (2 * a - 1) * (n : ℝ) ^ (2 - 2 * a) = n := by
      rw [pow_mul h0]; nth_rewrite 2 [← Real.rpow_one (n : ℝ)]; congr 1; ring
    rw [div_le_iff₀ hbR]
    calc (n : ℝ) = (n : ℝ) ^ (2 * a - 1) * (n : ℝ) ^ (2 - 2 * a) := e.symm
      _ ≤ (n : ℝ) ^ (2 * a - 1) * (4 * b) := by gcongr
      _ = _ := by ring
  have hdiv : ((n / b : ℕ) : ℝ) ≤ (n : ℝ) / b := Nat.cast_div_le
  have hm : ((n / b : ℕ) : ℝ) + b + 1 ≤ 6 * (n : ℝ) ^ (2 * a - 1) := by linarith
  have hbm : (b : ℝ) * (((n / b : ℕ) : ℝ) + b + 1) ≤ 3 * n := by
    have h1 : (b : ℝ) * ((n / b : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n b
    have h2 : (b : ℝ) * b ≤ n := le_trans (by gcongr) hββ
    have h3 : (b : ℝ) ≤ n := by exact_mod_cast hbn
    linarith
  set p := (n : ℝ) ^ (1 - a)
  set U := (n : ℝ) ^ a
  set Q := (n : ℝ) ^ (3 - 3 * a)
  set W := (n : ℝ) ^ (2 - a)
  set r := (n : ℝ) ^ (2 * a - 1)
  set β := (n : ℝ) ^ (2 - 2 * a)
  set m : ℝ := ((n / b : ℕ) : ℝ) + b + 1 with hmdef
  have hm0 : 0 ≤ m := by positivity
  -- the terms of the tree
  have tree : ∀ {c k : ℕ} {y Y : ℝ}, c ≤ 300000 → y ≤ 2 * Y → 0 ≤ y → 0 ≤ Y → (c : ℝ) * y * L ^ k ≤ 600000 * Y * L ^ k * Λ :=
    fun {c k y Y} hc hy hy0 hY => by
      have hc' : (c : ℝ) ≤ 300000 := by exact_mod_cast hc
      calc (c : ℝ) * y * L ^ k ≤ 300000 * (2 * Y) * L ^ k := by gcongr
        _ = 600000 * Y * L ^ k * 1 := by ring
        _ ≤ _ := by gcongr
  have hn2 : (n : ℝ) + 1 ≤ 2 * W := by linarith
  have hτ2 : (τ : ℝ) + 1 ≤ 2 * U := by linarith
  -- the terms of the pivots
  have hop : ∀ k : ℕ, 3 ≤ k → 4 * ((s : ℝ) + 1) * (45000 * m * L ^ 3 + 1) ≤ 12600000 * U * L ^ k * Λ := fun k hk => by
    have h1 : 45000 * m * L ^ 3 + 1 ≤ 315000 * (r * L ^ k) := by
      have h2 : m * L ^ 3 ≤ 6 * r * L ^ k := by gcongr
      have h3 : 1 ≤ r * L ^ k := one_le_mul_of_one_le_of_one_le hq (hLp k)
      linarith
    calc _ ≤ 4 * (10 * (p * Λ)) * (315000 * (r * L ^ k)) := by gcongr
      _ = 12600000 * (p * r) * L ^ k * Λ := by ring
      _ = _ := by rw [eU]
  have hcb : ∀ k : ℕ, 2 ≤ k → 5490 * ((n : ℝ) + 1) * L ^ 2 + n + 1 ≤ 10982 * (n * L ^ k) := fun k hk => by
    have h2 : ((n : ℝ) + 1) * L ^ 2 ≤ (2 * n) * L ^ k := by gcongr; linarith
    have h3 : (n : ℝ) ≤ n * L ^ k := le_mul_of_one_le_right hx.le (hLp k)
    linarith
  have hbu : ∀ k : ℕ, 2 ≤ k → 4 * ((s : ℝ) + 1) * (5490 * ((n : ℝ) + 1) * L ^ 2 + n + 1) ≤ 439280 * W * L ^ k * Λ :=
    fun k hk => by
      calc _ ≤ 4 * (10 * (p * Λ)) * (10982 * (n * L ^ k)) := by gcongr; exact hcb k hk
        _ = 439280 * (p * n) * L ^ k * Λ := by ring
        _ = _ := by rw [eW]
  have hrb : ∀ k : ℕ, 2 ≤ k → (rebuildBound n (5490 * (n + 1) * lg n ^ 2) : ℝ) ≤ 32946 * (n * L ^ k) := fun k hk => by
    have := hcb k hk
    rw [rebuildBound]; push_cast; linarith
  have hsr : ∀ k : ℕ, 2 ≤ k → (s : ℝ) * rebuildBound n (5490 * (n + 1) * lg n ^ 2) ≤ 296514 * W * L ^ k * Λ := fun k hk => by
    calc _ ≤ 9 * (p * Λ) * (32946 * (n * L ^ k)) := by gcongr; exact hrb k hk
      _ = 296514 * (p * n) * L ^ k * Λ := by ring
      _ = _ := by rw [eW]
  have mono : ∀ {C Y : ℝ} (k : ℕ), 0 ≤ Y → C ≤ 20000000 → C * Y * L ^ k * Λ ≤ 20000000 * Y * L ^ k * Λ :=
    fun k hY hC => by gcongr
  have hW0 : 0 ≤ W := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨H.1, fun S hS => ⟨?_, fun h => ⟨fun l r => ?_, fun x v => ?_, ?_⟩⟩, fun adv hadv t ht => ?_⟩
  · refine (Nat.cast_le.2 (H.2.1 S hS).1).trans ?_
    have h1 := tree (c := cBuild) (k := 4) (by decide) hn2 (by positivity) hW0
    have h2 := hbu 4 (by norm_num)
    refine le_trans ?_ (mono (C := 1039280) 4 hW0 (by norm_num))
    push_cast
    linarith
  · refine (Nat.cast_le.2 (((H.2.1 S hS).2 h).1 l r)).trans ?_
    have h1 := tree (c := cWin + 1) (k := 2) (y := 1) (Y := Q) (by decide) (by linarith) zero_le_one hQ0
    have h2 : 2 * ((s : ℝ) + 1) * (152 * b * L + 1) ≤ 3060 * Q * L ^ 2 * Λ := by
      have h3 : L ≤ L ^ 2 := by simpa using hLm (show 1 ≤ 2 by norm_num)
      have h4 : (b : ℝ) * L ≤ β * L ^ 2 := by gcongr
      have h5 : 1 ≤ β * L ^ 2 := one_le_mul_of_one_le_of_one_le hβ (hLp 2)
      calc _ ≤ 2 * (10 * (p * Λ)) * (153 * (β * L ^ 2)) := by gcongr; linarith
        _ = 3060 * (p * β) * L ^ 2 * Λ := by ring
        _ = _ := by rw [eQ]
    refine le_trans ?_ (mono (C := 603060) 2 hQ0 (by norm_num))
    push_cast at h1 ⊢
    linarith
  · refine (Nat.cast_le.2 (((H.2.1 S hS).2 h).2.1 x v)).trans ?_
    have h1 := tree (c := cAssign) (k := 4) (by decide) hn2 (by positivity) hW0
    have h2 := hop 4 (by norm_num)
    have h3 := hsr 4 (by norm_num)
    have h4 : 12600000 * U * L ^ 4 * Λ ≤ 12600000 * W * L ^ 4 * Λ := by gcongr
    refine le_trans ?_ (mono (C := 13496514) 4 hW0 (by norm_num))
    rw [hmdef] at h2
    push_cast
    linarith
  · refine (Nat.cast_le.2 (((H.2.1 S hS).2 h).2.2)).trans ?_
    have h1 := tree (c := cMemory) (k := 5) (by decide) hn2 (by positivity) hW0
    have h2 := hcb 5 (by norm_num)
    have h3 : (b : ℝ) * (45000 * m * L ^ 3 + 1) ≤ 135001 * (n * L ^ 5) := by
      have h4 : (b : ℝ) * m * L ^ 3 ≤ 3 * n * L ^ 5 := by
        have := hLm (show 3 ≤ 5 by norm_num)
        gcongr
      have h5 : (b : ℝ) ≤ n * L ^ 5 := le_trans (by exact_mod_cast hbn) (le_mul_of_one_le_right hx.le (hLp 5))
      linarith
    have h6 : 4 * ((s : ℝ) + 1) * (5490 * ((n : ℝ) + 1) * L ^ 2 + n + 1 + b * (45000 * m * L ^ 3 + 1)) ≤
        5839320 * W * L ^ 5 * Λ := by
      calc _ ≤ 4 * (10 * (p * Λ)) * (145983 * (n * L ^ 5)) := by gcongr; linarith
        _ = 5839320 * (p * n) * L ^ 5 * Λ := by ring
        _ = _ := by rw [eW]
    refine le_trans ?_ (mono (C := 6439320) 5 hW0 (by norm_num))
    rw [hmdef] at h6
    push_cast
    linarith
  · have h1 := tree (c := cTotal) (k := 5) (by decide) hτ2 (by positivity) hU0
    have h2 := hop 5 (by norm_num)
    have h3 := hsr 5 (by norm_num)
    have h4 : ((n : ℝ) / b + 2) * s / n * rebuildBound n (5490 * (n + 1) * lg n ^ 2) ≤ 1779084 * U * L ^ 5 * Λ := by
      calc _ ≤ (6 * r) * (9 * (p * Λ)) / n * (32946 * (n * L ^ 5)) := by
            gcongr
            · linarith
            · exact hrb 5 (by norm_num)
        _ = 1779084 * (p * r) * L ^ 5 * Λ := by field_simp; ring
        _ = _ := by rw [eU]
    have hX : ((cTotal * (τ + 1) * lg n ^ 5 + 4 * (s + 1) * (45000 * (n / b + b + 1) * lg n ^ 3 + 1) : ℕ) : ℝ) ≤
        13200000 * U * L ^ 5 * Λ := by
      rw [hmdef] at h2
      push_cast
      linarith
    have hq1 : U ≤ n * Q := (pow_le_self h0 ha1).trans (le_mul_of_one_le_right hx.le hQ)
    have hq2 : W ≤ n * Q := by
      rw [← eW, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_mono h0 (by linarith)) hx.le
    exact run_rate hx hδ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by linarith) hU0 hQ0
      (H.2.2 adv hadv t ht) hX h4 h3 (by norm_num) (by norm_num) hq1 hq2 (by norm_num) (by norm_num)

end RangeLIS.Sample
