import RangeLIS.LowerRand.Cost

/-!
# The asymptotics of the chain, for arbitrary per-block bounds

Proof file (no trusted definitions). `chain_core` is the real-number part of
`omvChain_fast_aux` (`RangeLIS/Lower/ChainFast.lean`, copied because it is not exposed there),
stated for arbitrary per-run bounds `T ≤ K'·k1^{1−ε0}·k2·n` and preprocessing bounds
`Kp ≤ K'·(k1k2+1)^{c'}`, with the explicit `θ = 1/(4(1+γ)·max c' 2)` and
`ε' = θ·min γ 1·ε0`. `copies_le`: the number of copies is `O(n^s)` for every `s > 0`.
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-- The constant of `chain_core`. -/
noncomputable def coreK (kb : ℕ) (γ c' K' ε0 : ℝ) : ℝ :=
  4 * (K' * 2 ^ c') + 24 * kb + 8 * kb * (2 : ℝ) ^ (γ + 1) + 12 * kb * 2 +
    12 * K' * ((2 : ℝ) ^ (γ + 1)) ^ ε0 + 4 * K'

theorem chain_core (kb : ℕ) {γ c' K' ε0 θ ε' : ℝ} (hγ : 0 < γ) (hc1 : 1 ≤ c') (hK0 : 0 ≤ K')
    (hε0 : 0 < ε0) (hε01 : ε0 ≤ 1) (hθdef : θ = 1 / (4 * (1 + γ) * max c' 2))
    (hε'def : ε' = θ * min γ 1 * ε0) (n : ℕ) (hn : 1 ≤ n) (T Kp : ℝ) (hTT0 : 0 ≤ T)
    (hTle : T ≤ K' * (dimN1 γ (chainK2 θ n) : ℝ) ^ (1 - ε0) * chainK2 θ n * n)
    (hKple : Kp ≤ K' * ((dimN1 γ (chainK2 θ n) : ℝ) * chainK2 θ n + 1) ^ c') :
    chainBound kb n (dimN1 γ (chainK2 θ n)) (chainK2 θ n) T Kp ≤
      coreK kb γ c' K' ε0 * (n : ℝ) ^ (3 - ε') := by
  have hm1 : (1 : ℝ) ≤ max c' 2 := le_trans hc1 (le_max_left _ _)
  have hcm : c' ≤ max c' 2 := le_max_left _ _
  have hκm : (2 : ℝ) ≤ max c' 2 := le_max_right _ _
  set m := max c' 2
  have hm0 : (0 : ℝ) < m := by linarith
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hu : θ * (1 + γ) * m = 1 / 4 := by
    rw [hθdef]; field_simp
  have hu0 : 0 ≤ θ * (1 + γ) := by positivity
  have hθκ : (1 + γ) * θ * (2 : ℝ) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hκm hu0]
  have hθc : θ * (γ + 1) * c' ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcm hu0]
  have hθs : θ * (γ + γ + 1) ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hm1 hu0]
  have hθ4 : θ ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hm1 hu0]
  
  have hmin0 : 0 < min γ 1 := lt_min hγ one_pos
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  have hε'1 : ε' ≤ θ * γ * ε0 := by
    have := min_le_left γ 1
    have : θ * min γ 1 ≤ θ * γ := mul_le_mul_of_nonneg_left this hθ.le
    rw [hε'def]; exact mul_le_mul_of_nonneg_right this hε0.le
  have hε'2 : ε' ≤ θ := by
    have : min γ 1 * ε0 ≤ 1 := by
      have := min_le_right γ 1
      nlinarith
    rw [hε'def]; nlinarith
  have hε'3 : ε' ≤ θ * γ := by nlinarith
  have hε'4 : ε' ≤ 1 / 2 := by linarith
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := chain_sizes hγ.le hθ.le hn
  set k2 := chainK2 θ n with hk2
  set k1 := dimN1 γ k2 with hk1
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hp : (1 : ℝ) ≤ k1 := by exact_mod_cast b1
  have hr : (1 : ℝ) ≤ k2 := by exact_mod_cast a1
  rw [chainBound_eq]
  have hk1pos : (0 : ℝ) < k1 := by linarith
  have hk2pos : (0 : ℝ) < k2 := by linarith
  have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ n := by
    calc (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) := npow_mono hN (by norm_num)
      _ = n := Real.rpow_one _
  have hprs : (k1 : ℝ) * k1 * k2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (k1 : ℝ) * k1 * k2 ≤ (k2 : ℝ) ^ γ * (k2 : ℝ) ^ γ * k2 := by
          have := mul_le_mul b2 b2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (k2 : ℝ) ^ (γ + γ + 1) := by
          rw [Real.rpow_add_one hk2pos.ne', Real.rpow_add hk2pos]
      _ ≤ (n : ℝ) ^ (θ * (γ + γ + 1)) := pow_le_of_le_npow hk2pos.le hN0.le a2 (by positivity)
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := npow_mono hN hθs
  have hkk1 : (1 : ℝ) ≤ (k1 : ℝ) * k1 := one_le_mul_of_one_le_of_one_le hp hp
  have hk1n : k1 ≤ n := by
    have h1 : (k1 : ℝ) ≤ k1 * k1 * k2 := by
      calc (k1 : ℝ) = k1 * 1 := by ring
        _ ≤ k1 * k1 := mul_le_mul_of_nonneg_left hp hk1pos.le
        _ = k1 * k1 * 1 := by ring
        _ ≤ k1 * k1 * k2 := mul_le_mul_of_nonneg_left hr (by positivity)
    have : (k1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hk2n : k2 ≤ n := by
    have h1 : (k2 : ℝ) ≤ k1 * k1 * k2 := by
      calc (k2 : ℝ) = 1 * k2 := by ring
        _ ≤ k1 * k1 * k2 := mul_le_mul_of_nonneg_right hkk1 hk2pos.le
    have : (k2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hap : (nBlk n k1 : ℝ) * k1 ≤ 2 * n := by exact_mod_cast nBlk_mul_le b1 hk1n
  have hbr : (nBlk n k2 : ℝ) * k2 ≤ 2 * n := by exact_mod_cast nBlk_mul_le a1 hk2n
  have hpW : 1 ≤ (2 : ℝ) ^ (γ + 1) * k1 * (n : ℝ) ^ (-ε') :=
    one_le_mul_npow_neg hN0 (le_trans (npow_mono hN hε'3) (k1_lower hγ.le hθ.le hn))
  have hrW : 1 ≤ 2 * (k2 : ℝ) * (n : ℝ) ^ (-ε') :=
    one_le_mul_npow_neg hN0 (le_trans (npow_mono hN hε'2) a3)
  have hk1e : (n : ℝ) ^ ε' ≤ ((2 : ℝ) ^ (γ + 1)) ^ ε0 * (k1 : ℝ) ^ ε0 := by
    calc (n : ℝ) ^ ε' ≤ (n : ℝ) ^ (θ * γ * ε0) := npow_mono hN hε'1
      _ = ((n : ℝ) ^ (θ * γ)) ^ ε0 := Real.rpow_mul hN0.le _ _
      _ ≤ ((2 : ℝ) ^ (γ + 1) * k1) ^ ε0 :=
          Real.rpow_le_rpow (by positivity) (k1_lower hγ.le hθ.le hn) hε0.le
      _ = ((2 : ℝ) ^ (γ + 1)) ^ ε0 * (k1 : ℝ) ^ ε0 := Real.mul_rpow (by positivity) hk1pos.le
  have hW1 := one_le_mul_npow_neg hN0 hk1e
  have hpe : 0 < (k1 : ℝ) ^ ε0 := Real.rpow_pos_of_pos hk1pos _
  have hinv : ((k1 : ℝ) ^ ε0)⁻¹ ≤ ((2 : ℝ) ^ (γ + 1)) ^ ε0 * (n : ℝ) ^ (-ε') := by
    calc ((k1 : ℝ) ^ ε0)⁻¹ = ((k1 : ℝ) ^ ε0)⁻¹ * 1 := by ring
      _ ≤ ((k1 : ℝ) ^ ε0)⁻¹ * ((((2 : ℝ) ^ (γ + 1)) ^ ε0 * (k1 : ℝ) ^ ε0) * (n : ℝ) ^ (-ε')) :=
          mul_le_mul_of_nonneg_left hW1 (inv_nonneg.mpr hpe.le)
      _ = ((2 : ℝ) ^ (γ + 1)) ^ ε0 * (n : ℝ) ^ (-ε') := by field_simp
  have hpow1 : (k1 : ℝ) ^ (1 - ε0) ≤ ((2 : ℝ) ^ (γ + 1)) ^ ε0 * (n : ℝ) ^ (-ε') * k1 := by
    have e : (k1 : ℝ) ^ (1 - ε0) = k1 * ((k1 : ℝ) ^ ε0)⁻¹ := by
      rw [Real.rpow_sub hk1pos, Real.rpow_one, div_eq_mul_inv]
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv hk1pos.le
    linarith
  have hpow2 : (k1 : ℝ) ^ (1 - ε0) ≤ k1 := by
    calc (k1 : ℝ) ^ (1 - ε0) ≤ (k1 : ℝ) ^ (1 : ℝ) := npow_mono hp (by linarith)
      _ = k1 := Real.rpow_one _
  have hkn : (0 : ℝ) ≤ (k2 : ℝ) * n := by positivity
  have hT1 : K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n ≤
      K' * ((2 : ℝ) ^ (γ + 1)) ^ ε0 * (n : ℝ) ^ (-ε') * k1 * k2 * n := by
    calc K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n = K' * (k1 : ℝ) ^ (1 - ε0) * (k2 * n) := by ring
      _ ≤ K' * (((2 : ℝ) ^ (γ + 1)) ^ ε0 * (n : ℝ) ^ (-ε') * k1) * (k2 * n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hK0) hkn
      _ = _ := by ring
  have hT2 : K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n ≤ K' * k1 * k2 * n := by
    calc K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n = K' * (k1 : ℝ) ^ (1 - ε0) * (k2 * n) := by ring
      _ ≤ K' * k1 * (k2 * n) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hK0) hkn
      _ = _ := by ring
  have hT0 : 0 ≤ K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n := by
    have : 0 ≤ (k1 : ℝ) ^ (1 - ε0) := by positivity
    have := mul_nonneg (mul_nonneg hK0 this) hkn
    linarith [show K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n = K' * (k1 : ℝ) ^ (1 - ε0) * (k2 * n) by ring]
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN (by norm_num)
  have hKp : K' * ((k1 : ℝ) * k2 + 1) ^ c' ≤ (K' * 2 ^ c') * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hkk : (1 : ℝ) ≤ (k1 : ℝ) * k2 := one_le_mul_of_one_le_of_one_le hp hr
    have hc0 : 0 ≤ c' := by linarith
    have h : ((k1 : ℝ) * k2 + 1) ^ c' ≤ 2 ^ c' * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc ((k1 : ℝ) * k2 + 1) ^ c' ≤ (2 * ((k1 : ℝ) * k2)) ^ c' :=
            Real.rpow_le_rpow (by positivity) (by linarith) hc0
        _ = 2 ^ c' * ((k1 : ℝ) * k2) ^ c' := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ c' * (n : ℝ) ^ (θ * (γ + 1) * c') := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_of_le_npow (by positivity) hN0.le (k12_le hγ.le hθ.le hn) hc0
        _ ≤ 2 ^ c' * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (npow_mono hN hθc) (by positivity)
    calc K' * ((k1 : ℝ) * k2 + 1) ^ c' ≤ K' * (2 ^ c' * (n : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h hK0
      _ = _ := by ring
  have hE : (n : ℝ) ^ (3 - ε') = n * n * n * (n : ℝ) ^ (-ε') := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  have hsE : (n : ℝ) * n * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (3 - ε') := by
    have e : (n : ℝ) * n * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((2 : ℝ) + 1 / 2) := by
      rw [Real.rpow_add hN0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e]
    exact npow_mono hN (by linarith)
  have hKq : (0 : ℝ) ≤ K' * 2 ^ c' := mul_nonneg hK0 (by positivity)
  exact cbR_le kb n k1 k2 (nBlk n k1) (nBlk n k2) T Kp (K' * 2 ^ c') K' ((2 : ℝ) ^ (γ + 1)) 2
    (((2 : ℝ) ^ (γ + 1)) ^ ε0) ((n : ℝ) ^ (-ε')) ((n : ℝ) ^ ((1 : ℝ) / 2)) ((n : ℝ) ^ (3 - ε'))
    hN hp hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hap hbr (Nat.cast_nonneg _) hK0 hKq
    (by positivity) (by norm_num) (by positivity) (by positivity) hpW hrW hTT0 (hTle.trans hT1)
    (hTle.trans hT2) hs1 hprs (hKple.trans hKp) hE hsE

end RangeLIS.Lower.Rand
