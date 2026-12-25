import RangeLIS.Lower.ChainParam

/-!
# HKNS15's chain: the time bound `O(n^{3−ε'})` (no correctness of `A` assumed)

Proof file for `Chain.lean` (`omvChain_fast_aux`). Constants: see `ChainParam.lean`.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- `n^e ≤ n^f` for `n ≥ 1`, `e ≤ f`. -/
theorem npow_mono {n e f : ℝ} (hn : 1 ≤ n) (h : e ≤ f) : n ^ e ≤ n ^ f :=
  Real.rpow_le_rpow_of_exponent_le hn h

/-- The lower bound on `k1`: `n^{θγ} ≤ 2^{γ+1}·k1`. -/
theorem k1_lower {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (θ * γ) ≤ (2 : ℝ) ^ (γ + 1) * dimN1 γ (chainK2 θ n) := by
  obtain ⟨a1, _, a3, _, _, b3⟩ := chain_sizes hγ hθ hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ chainK2 θ n := Nat.cast_nonneg _
  calc (n : ℝ) ^ (θ * γ) = ((n : ℝ) ^ θ) ^ γ := Real.rpow_mul hn0 θ γ
    _ ≤ (2 * (chainK2 θ n : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity) a3 hγ
    _ = (2 : ℝ) ^ γ * (chainK2 θ n : ℝ) ^ γ := Real.mul_rpow (by norm_num) hk
    _ ≤ (2 : ℝ) ^ γ * (2 * (dimN1 γ (chainK2 θ n) : ℝ)) :=
        mul_le_mul_of_nonneg_left b3 (by positivity)
    _ = (2 : ℝ) ^ (γ + 1) * dimN1 γ (chainK2 θ n) := by
        rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring

theorem omvChain_fast_aux (kb : ℕ) {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (A : OuMvAlg)
    (hA : OuMvFast A γ κ) :
    ∃ θ : ℝ, 0 < θ ∧ (1 + γ) * θ * κ ≤ 1 ∧
      ∃ ε' : ℝ, 0 < ε' ∧ OMvFast ε' (omvChain kb γ θ A) := by
  obtain ⟨c, K, ε, hε, hF⟩ := hA
  -- normalised constants
  have hc1 : (1 : ℝ) ≤ max c 1 := le_max_right _ _
  have hK0 : (0 : ℝ) ≤ max K 0 := le_max_right _ _
  have hε0 : 0 < min ε 1 := lt_min hε one_pos
  have hε01 : min ε 1 ≤ 1 := min_le_right _ _
  have hm1 : (1 : ℝ) ≤ max (max c 1) κ := le_trans hc1 (le_max_left _ _)
  have hcm : max c 1 ≤ max (max c 1) κ := le_max_left _ _
  have hκm : κ ≤ max (max c 1) κ := le_max_right _ _
  set c' := max c 1
  set K' := max K 0
  set ε0 := min ε 1
  set m := max c' κ
  set θ : ℝ := 1 / (4 * (1 + γ) * m) with hθdef
  have hθ : 0 < θ := by positivity
  have hu : θ * (1 + γ) * m = 1 / 4 := by
    rw [hθdef]; field_simp
  have hu0 : 0 ≤ θ * (1 + γ) := by positivity
  have hθκ : (1 + γ) * θ * κ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hκm hu0]
  have hθc : θ * (γ + 1) * c' ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcm hu0]
  have hθs : θ * (γ + γ + 1) ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hm1 hu0]
  have hθ4 : θ ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hm1 hu0]
  set ε' := θ * min γ 1 * ε0 with hε'def
  have hmin0 : 0 < min γ 1 := lt_min hγ one_pos
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' ≤ θ * γ * ε0 := by
    have := min_le_left γ 1
    have : θ * min γ 1 ≤ θ * γ := mul_le_mul_of_nonneg_left this hθ.le
    exact mul_le_mul_of_nonneg_right this hε0.le
  have hε'2 : ε' ≤ θ := by
    have : min γ 1 * ε0 ≤ 1 := by
      have := min_le_right γ 1
      nlinarith
    nlinarith
  have hε'3 : ε' ≤ θ * γ := by nlinarith
  have hε'4 : ε' ≤ 1 / 2 := by linarith
  refine ⟨θ, hθ, hθκ, ε', hε', ?_⟩
  refine ⟨4 * (K' * 2 ^ c') + 24 * kb + 8 * kb * (2 : ℝ) ^ (γ + 1) + 12 * kb * 2 +
    12 * K' * ((2 : ℝ) ^ (γ + 1)) ^ ε0 + 4 * K', ?_⟩
  intro n M vs hn hvs
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := chain_sizes hγ.le hθ.le hn
  set k2 := chainK2 θ n with hk2
  set k1 := dimN1 γ k2 with hk1
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hp : (1 : ℝ) ≤ k1 := by exact_mod_cast b1
  have hr : (1 : ℝ) ≤ k2 := by exact_mod_cast a1
  -- the instance bounds of A
  have hinst : ∀ ps : List Pair, ps.length = n → OuMvInst γ κ k2 n ps :=
    fun ps hps => ⟨a1, chain_inst hγ hκ hθ hθκ hn, hps⟩
  have hT : ∀ (Mb : ℕ → ℕ → Bool) (ps : List Pair), ps.length = n →
      ((A.run k1 k2 n Mb ps).2 : ℝ) ≤ K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n := by
    intro Mb ps hps
    have h := (hF k2 n Mb ps (hinst ps hps)).2
    have e1 : (k1 : ℝ) ^ (1 - ε) ≤ (k1 : ℝ) ^ (1 - ε0) :=
      npow_mono hp (by have := min_le_left ε 1; linarith)
    have hX : (0 : ℝ) ≤ (k1 : ℝ) ^ (1 - ε) * k2 * n := by positivity
    calc ((A.run k1 k2 n Mb ps).2 : ℝ) ≤ K * (k1 : ℝ) ^ (1 - ε) * k2 * n := h
      _ = K * ((k1 : ℝ) ^ (1 - ε) * k2 * n) := by ring
      _ ≤ K' * ((k1 : ℝ) ^ (1 - ε) * k2 * n) := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      _ ≤ K' * ((k1 : ℝ) ^ (1 - ε0) * k2 * n) := by
          apply mul_le_mul_of_nonneg_left _ hK0
          have : (0 : ℝ) ≤ k2 * n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right e1 this]
      _ = K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n := by ring
  have hP : ∀ Mb : ℕ → ℕ → Bool,
      ((A.pre k1 k2 n Mb).2 : ℝ) ≤ K' * ((k1 : ℝ) * k2 + 1) ^ c' := by
    intro Mb
    have h := (hF k2 n Mb (List.replicate n padPair) (hinst _ (by simp))).1
    have hx : (1 : ℝ) ≤ (k1 : ℝ) * k2 + 1 := by nlinarith
    have e1 : ((k1 : ℝ) * k2 + 1) ^ c ≤ ((k1 : ℝ) * k2 + 1) ^ c' := npow_mono hx (le_max_left _ _)
    have hX : (0 : ℝ) ≤ ((k1 : ℝ) * k2 + 1) ^ c := by positivity
    calc ((A.pre k1 k2 n Mb).2 : ℝ) ≤ K * ((k1 : ℝ) * k2 + 1) ^ c := h
      _ ≤ K' * ((k1 : ℝ) * k2 + 1) ^ c := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      _ ≤ K' * ((k1 : ℝ) * k2 + 1) ^ c' := mul_le_mul_of_nonneg_left e1 hK0
  have hcost := chainAlg_cost kb (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) A n hn _ _ hT hP
    M vs hvs
  refine le_trans hcost ?_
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
  exact cbR_le kb n k1 k2 (nBlk n k1) (nBlk n k2) _ _ (K' * 2 ^ c') K' ((2 : ℝ) ^ (γ + 1)) 2
    (((2 : ℝ) ^ (γ + 1)) ^ ε0) ((n : ℝ) ^ (-ε')) ((n : ℝ) ^ ((1 : ℝ) / 2)) ((n : ℝ) ^ (3 - ε'))
    hN hp hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hap hbr (Nat.cast_nonneg _) hK0 hKq
    (by positivity) (by norm_num) (by positivity) (by positivity) hpW hrW hT0 hT1 hT2 hs1 hprs
    hKp hE hsE

end RangeLIS.Lower.Infer
