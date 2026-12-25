import RangeLIS.LowerFinal.Roots

/-!
# HKNS15's chain with a rational `θ`

`chainQ_of_fast`: a correct and fast γ-OuMv algorithm (threshold `n3 ≥ (n1n2)²`) with **rational**
`γ > 0` gives, for the **rational** `θ = 1/(4(1+γ)·max c' 2)` with `c' = ⌈max c 1⌉` (`c` the
preprocessing exponent), a correct OMv algorithm `chainQ kc γ θ A` with total cost
`O(n^{3−ε'})`. The asymptotics are `chain_core` (`LowerRand/Fast.lean`).
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Rand

theorem chainQ_of_fast (kc : ℕ) (γ : ℚ) (hγ : 0 < γ) (A : OuMvAlg)
    (hc : OuMvCorrect A (γ : ℝ) 2) (hf : OuMvFast A (γ : ℝ) 2) :
    ∃ θ : ℚ, 0 < θ ∧ OMvCorrect (chainQ kc γ θ A) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (chainQ kc γ θ A) := by
  obtain ⟨c, K, ε, hε, hF⟩ := hf
  set c' : ℕ := ⌈max c 1⌉₊ with hc'
  have hcc : max c 1 ≤ (c' : ℝ) := Nat.le_ceil _
  have hc1 : (1 : ℝ) ≤ c' := le_trans (le_max_right c 1) hcc
  have hcle : c ≤ (c' : ℝ) := le_trans (le_max_left c 1) hcc
  set θ : ℚ := 1 / (4 * (1 + γ) * max (c' : ℚ) 2) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hγr : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hθr : ((θ : ℚ) : ℝ) = 1 / (4 * (1 + (γ : ℝ)) * max (c' : ℝ) 2) := by
    rw [hθdef]; push_cast; rfl
  have hθr0 : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hm : (2 : ℝ) ≤ max (c' : ℝ) 2 := le_max_right _ _
  have hθκ : (1 + (γ : ℝ)) * θ * 2 ≤ 1 := by
    rw [hθr]
    have h0 : (0 : ℝ) < 4 * (1 + (γ : ℝ)) * max (c' : ℝ) 2 := by positivity
    rw [show (1 + (γ : ℝ)) * (1 / (4 * (1 + γ) * max (c' : ℝ) 2)) * 2 =
      (2 * (1 + γ)) / (4 * (1 + γ) * max (c' : ℝ) 2) by ring, div_le_one h0]
    nlinarith
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [chainQ_eq kc γ θ hγ hθ]
    exact omvChain_correct kc hγr two_pos hθr0 hθκ A hc
  rw [chainQ_eq kc γ θ hγ hθ]
  set ε0 := min ε 1
  set K' := max K 0
  have hK0 : (0 : ℝ) ≤ K' := le_max_right _ _
  have hε0 : 0 < ε0 := lt_min hε one_pos
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  have hmin0 : 0 < min (γ : ℝ) 1 := lt_min hγr one_pos
  refine ⟨(θ : ℝ) * min (γ : ℝ) 1 * ε0, by positivity, coreK kc (γ : ℝ) (c' : ℝ) K' ε0, ?_⟩
  intro n M vs hn hvs
  obtain ⟨a1, a2, a3, b1, b2, b3⟩ := chain_sizes hγr.le hθr0.le hn
  set k2 := chainK2 (θ : ℝ) n with hk2
  set k1 := dimN1 (γ : ℝ) k2 with hk1
  have hp : (1 : ℝ) ≤ k1 := by exact_mod_cast b1
  have hr : (1 : ℝ) ≤ k2 := by exact_mod_cast a1
  have hinst : ∀ ps : List Pair, ps.length = n → OuMvInst (γ : ℝ) 2 k2 n ps :=
    fun ps hps => ⟨a1, chain_inst hγr two_pos hθr0 hθκ hn, hps⟩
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
      ((A.pre k1 k2 n Mb).2 : ℝ) ≤ K' * ((k1 : ℝ) * k2 + 1) ^ (c' : ℝ) := by
    intro Mb
    have h := (hF k2 n Mb (List.replicate n padPair) (hinst _ (by simp))).1
    have hx : (1 : ℝ) ≤ (k1 : ℝ) * k2 + 1 := by nlinarith
    have e1 : ((k1 : ℝ) * k2 + 1) ^ c ≤ ((k1 : ℝ) * k2 + 1) ^ (c' : ℝ) := npow_mono hx hcle
    have hX : (0 : ℝ) ≤ ((k1 : ℝ) * k2 + 1) ^ c := by positivity
    calc ((A.pre k1 k2 n Mb).2 : ℝ) ≤ K * ((k1 : ℝ) * k2 + 1) ^ c := h
      _ ≤ K' * ((k1 : ℝ) * k2 + 1) ^ c := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      _ ≤ K' * ((k1 : ℝ) * k2 + 1) ^ (c' : ℝ) := mul_le_mul_of_nonneg_left e1 hK0
  have hcost := chainAlg_cost kc (fun n => dimN1 (γ : ℝ) (chainK2 (θ : ℝ) n)) (chainK2 (θ : ℝ)) A
    n hn _ _ hT hP M vs hvs
  have hT0 : 0 ≤ K' * (k1 : ℝ) ^ (1 - ε0) * k2 * n := by positivity
  exact hcost.trans (chain_core kc hγr hc1 hK0 hε0 hε01 hθr rfl n hn _ _ hT0 le_rfl le_rfl)

end RangeLIS.Lower.Final
