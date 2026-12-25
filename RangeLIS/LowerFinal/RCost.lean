import RangeLIS.LowerFinal.RCorrect

/-!
# The cost of one block of `asmRS minFam` on every coin outcome

* `run_boundF`: per run at most `k·24·Kcomp'·k1^{1−ε}·k2·n`, with `Kcomp'` the constant of
  `comp_le` for `2cU` and `kb + 1` (the budget rounds `N^a` up, `⌈N^a⌉ ≤ 2N^a`, and adds 1).
* `pre_boundF`: preprocessing at most `k·Kp'·(k1k2+1)^{2cP+4}` (budget, bookkeeping, ranks).
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand

theorem rpow_add_one_le {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    (N : ℝ) ^ a + 1 ≤ 2 * (N : ℝ) ^ a := by
  have : (1 : ℝ) ≤ (N : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hN) ha
  linarith

section Blocks

variable (kb : ℕ) (D : RRLStruct) (H k : ℕ) (ω : Fin k → D.Coin H)
  {cP : ℕ} {KP cU a b : ℚ} {ε : ℝ}

theorem run_boundF (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) {γ : ℝ} (hγ : 0 ≤ γ)
    (hpq : ∃ p q : ℝ, 0 ≤ q ∧ (1 + p * (a : ℝ)) + γ * (q * a) ≤ 1 + γ * (1 - ε) ∧
      p * (b : ℝ) + γ * (1 + q * b) ≤ 1 + γ * (1 - ε) ∧
      ∀ R C M, 1 ≤ R → 1 ≤ C →
        ((minFam.init R C M).length : ℝ) ≤ 13 * ((R : ℝ) ^ p * (C : ℝ) ^ q))
    (h3 : γ ≤ 1 + γ * (1 - ε)) (h4 : 0 ≤ 1 - ε)
    (n k1 k2 : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hCR : (k1 : ℝ) ≤ (k2 : ℝ) ^ γ)
    (hRC : (k2 : ℝ) ^ γ ≤ 2 * k1) (hthr : ((k2 : ℝ) * k1) ^ 2 ≤ n)
    (Mb : ℕ → ℕ → Bool) (ps : List Pair) (hps : ps.length = n) :
    (((asmRS minFam kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)).run k1 k2 n Mb ps).2 : ℝ) ≤
      k * (24 * (kComp 13 (2 * cU) a b ε (kb + 1) * (k1 : ℝ) ^ (1 - ε) * k2 * n)) := by
  obtain ⟨p, q, hq, e1, e2, hsz⟩ := hpq
  rw [asmRS_run]
  have hc := asmR_run_cost (rankFam minFam) kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)
    k1 k2 n Mb ps
  rw [hps] at hc
  set N := ((rankFam minFam).init k2 k1 Mb).length
  have hNe : N = (minFam.init k2 k1 Mb).length := by simp only [N, rankFam, List.length_map]
  have hcr : ((((asmR (rankFam minFam) kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)).run
      k1 k2 n Mb ps).2 : ℕ) : ℝ) ≤
      k * (budRunQ cU a b n N k2 k1 : ℝ) + n * (kb * k * ((k2 : ℝ) + k1 + 1)) := by
    exact_mod_cast hc
  have hR : (1 : ℝ) ≤ k2 := by exact_mod_cast hk2
  have hC : (1 : ℝ) ≤ k1 := by exact_mod_cast hk1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 := hsz k2 k1 Mb hk2 hk1
  have hs2 : ((minFam.init k2 k1 Mb).length : ℝ) ≤ 13 * ((k2 : ℝ) * k1) ^ 2 := by
    obtain ⟨s, -⟩ := minFam_size k2 k1 Mb hk2 hk1
    have : (k2 : ℝ) * k1 ^ 2 ≤ (k2 * k1) ^ 2 := by nlinarith
    linarith
  rw [← hNe] at hs1 hs2
  have hN1 : 1 ≤ N := by
    rw [hNe]
    have := minFam_tpos k2 k1 Mb 0 hk2
    omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNn : (N : ℝ) ≤ 13 * n := hs2.trans (mul_le_mul_of_nonneg_left hthr (by norm_num))
  have hcU' : (0 : ℝ) ≤ cU := by exact_mod_cast hcU
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hcomp := comp_le (kb := ((kb : ℝ) + 1)) (cU := 2 * (cU : ℝ)) (Kn := 13) (p := p) (q := q)
    hR hC hCR hRC hN0 hNn hs1 (by norm_num) (Nat.cast_nonneg n) ha' hb' (by linarith)
    (add_nonneg (Nat.cast_nonneg kb) zero_le_one) hq e1 e2 h3 h4 hγ
  have hfl := budRunQ_le hcU ha hb n N k2 k1
  have pa := rpow_add_one_le hN1 ha'
  have pb := rpow_add_one_le hN1 hb'
  have hX1 : ((N : ℝ) + n * k2) * ((cU : ℝ) * ((N : ℝ) ^ (a : ℝ) + 1)) ≤
      ((N : ℝ) + n * k2) * (2 * (cU : ℝ) * (N : ℝ) ^ (a : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  have hX2 : ((N : ℝ) + n * k1) * ((cU : ℝ) * ((N : ℝ) ^ (b : ℝ) + 1)) ≤
      ((N : ℝ) + n * k1) * (2 * (cU : ℝ) * (N : ℝ) ^ (b : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hS : (1 : ℝ) ≤ (k2 : ℝ) + k1 + 1 := by linarith
  have hnS : (1 : ℝ) ≤ n * ((k2 : ℝ) + k1 + 1) := one_le_mul_of_one_le_of_one_le hnr hS
  have hnkS : (0 : ℝ) ≤ n * (kb * ((k2 : ℝ) + k1 + 1)) := by positivity
  have hbig : (budRunQ cU a b n N k2 k1 : ℝ) + n * (kb * ((k2 : ℝ) + k1 + 1)) ≤
      24 * (kComp 13 (2 * cU) a b ε (kb + 1) * (k1 : ℝ) ^ (1 - ε) * k2 * n) := by
    unfold kComp; push_cast
    push_cast at hcomp
    linarith [hcomp, hfl, hX1, hX2, hnS, hnkS]
  have hfin := mul_le_mul_of_nonneg_left hbig hk0
  have he : (k : ℝ) * (budRunQ cU a b n N k2 k1 : ℝ) + n * (kb * k * ((k2 : ℝ) + k1 + 1)) =
      k * ((budRunQ cU a b n N k2 k1 : ℝ) + n * (kb * ((k2 : ℝ) + k1 + 1))) := by ring
  rw [he] at hcr
  exact hcr.trans hfin

theorem pre_boundF (hKP : 0 ≤ KP) (n k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk : 1 ≤ k)
    (Mb : ℕ → ℕ → Bool) :
    (((asmRS minFam kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)).pre k1 k2 n Mb).2 : ℝ) ≤
      k * ((24 * kPre 13 KP cP (kb + 1) + kb * (2 * 13 + 1) ^ 2) *
        ((k1 : ℝ) * k2 + 1) ^ (2 * (cP : ℝ) + 4)) := by
  have hc := asmR_pre_cost (rankFam minFam) kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)
    k1 k2 n Mb
  rw [asmRS_pre_cost]
  set N := ((rankFam minFam).init k2 k1 Mb).length
  have hNe : N = (minFam.init k2 k1 Mb).length := by simp only [N, rankFam, List.length_map]
  have hV : (famVals minFam k2 k1 Mb).length ≤ 2 * N := hNe ▸ minFam_vals_le k2 k1 Mb
  have hcr : ((((asmR (rankFam minFam) kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)).pre
      k1 k2 n Mb).2 + kb * ((famVals minFam k2 k1 Mb).length + 1) ^ 2 : ℕ) : ℝ) ≤
      k * (budPreQ cP KP N : ℝ) + kb * k * ((N : ℝ) + k2 + k1 + 1) +
        kb * (2 * (N : ℝ) + 1) ^ 2 := by
    have hV' : ((famVals minFam k2 k1 Mb).length : ℝ) + 1 ≤ 2 * (N : ℝ) + 1 := by
      have : ((famVals minFam k2 k1 Mb).length : ℝ) ≤ 2 * N := by exact_mod_cast hV
      linarith
    have hsq : (((famVals minFam k2 k1 Mb).length : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV' 2
    have hc' : ((((asmR (rankFam minFam) kb D H k ω (budPreQ cP KP) (budRunQ cU a b n)).pre
        k1 k2 n Mb).2 : ℕ) : ℝ) ≤ k * (budPreQ cP KP N : ℝ) + kb * k * ((N : ℝ) + k2 + k1 + 1) := by
      exact_mod_cast hc
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg kb : (0 : ℝ) ≤ kb)]
  refine hcr.trans ?_
  have hR : (1 : ℝ) ≤ k2 := by exact_mod_cast hk2
  have hC : (1 : ℝ) ≤ k1 := by exact_mod_cast hk1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPr : (0 : ℝ) ≤ KP := by exact_mod_cast hKP
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs2 : (N : ℝ) ≤ 13 * ((k2 : ℝ) * k1) ^ 2 := by
    obtain ⟨s, -⟩ := minFam_size k2 k1 Mb hk2 hk1
    have : (k2 : ℝ) * k1 ^ 2 ≤ (k2 * k1) ^ 2 := by nlinarith
    rw [hNe]; linarith
  have hfl := budPreQ_le (cP := cP) hKP N
  have hP := pre_le (cP := (cP : ℝ)) (KP := (KP : ℝ)) (kb := (kb : ℝ) + 1) hR hC hN0 hs2
    (by norm_num) hKPr (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg kb) zero_le_one)
  rw [mul_comm (k2 : ℝ) k1] at hP
  set X : ℝ := (k1 : ℝ) * k2 + 1 with hXd
  have hX1 : 1 ≤ X := by rw [hXd]; nlinarith
  have hNX : (N : ℝ) ≤ 13 * X ^ 2 := by
    refine hs2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [hXd, mul_comm (k2 : ℝ) k1]; nlinarith
  have hX2 : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have hsq : (2 * (N : ℝ) + 1) ^ 2 ≤ (2 * 13 + 1) ^ 2 * X ^ 4 := by
    have : 2 * (N : ℝ) + 1 ≤ (2 * 13 + 1) * X ^ 2 := by linarith
    calc (2 * (N : ℝ) + 1) ^ 2 ≤ ((2 * 13 + 1) * X ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = (2 * 13 + 1) ^ 2 * X ^ 4 := by ring
  have hX4 : X ^ 4 ≤ X ^ (2 * (cP : ℝ) + 4) := by
    have := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 2 * (cP : ℝ) + 4 by have := (Nat.cast_nonneg cP : (0 : ℝ) ≤ cP); linarith)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hX22 : X ^ (2 * (cP : ℝ) + 2) ≤ X ^ (2 * (cP : ℝ) + 4) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hNpow : (N : ℝ) ^ (cP : ℝ) ≤ ((N : ℝ) + 1) ^ (cP : ℝ) :=
    Real.rpow_le_rpow hN0 (by linarith) (Nat.cast_nonneg _)
  have hKpre : 0 ≤ kPre 13 KP cP (kb + 1) := by unfold kPre; positivity
  have hXc : 0 ≤ X ^ (2 * (cP : ℝ) + 4) := Real.rpow_nonneg (by linarith) _
  have hmain : (budPreQ cP KP N : ℝ) + kb * ((N : ℝ) + k2 + k1 + 1) ≤
      24 * kPre 13 KP cP (kb + 1) * X ^ (2 * (cP : ℝ) + 4) := by
    have hP' : (KP : ℝ) * ((N : ℝ) + 1) ^ (cP : ℝ) + ((kb : ℝ) + 1) * ((N : ℝ) + k2 + k1 + 1) ≤
        kPre 13 KP cP (kb + 1) * X ^ (2 * (cP : ℝ) + 2) := by
      unfold kPre; push_cast; exact hP
    have h1 : (1 : ℝ) ≤ (N : ℝ) + k2 + k1 + 1 := by linarith
    have hkb : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hNpow hKPr, mul_le_mul_of_nonneg_left hX22 hKpre]
  have hrk : (kb : ℝ) * (2 * (N : ℝ) + 1) ^ 2 ≤ k * (kb * (2 * 13 + 1) ^ 2 * X ^ (2 * (cP : ℝ) + 4)) := by
    have hkb : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
    calc (kb : ℝ) * (2 * (N : ℝ) + 1) ^ 2 ≤ kb * ((2 * 13 + 1) ^ 2 * X ^ (2 * (cP : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hX4 (by norm_num))) hkb
      _ ≤ k * (kb * (2 * 13 + 1) ^ 2 * X ^ (2 * (cP : ℝ) + 4)) := by
          have : (0 : ℝ) ≤ kb * (2 * 13 + 1) ^ 2 * X ^ (2 * (cP : ℝ) + 4) := by positivity
          nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) * (budPreQ cP KP N : ℝ) + kb * k * ((N : ℝ) + k2 + k1 + 1) + kb * (2 * (N : ℝ) + 1) ^ 2
      = k * ((budPreQ cP KP N : ℝ) + kb * ((N : ℝ) + k2 + k1 + 1)) + kb * (2 * (N : ℝ) + 1) ^ 2 := by
        ring
    _ ≤ k * (24 * kPre 13 KP cP (kb + 1) * X ^ (2 * (cP : ℝ) + 4)) +
          k * (kb * (2 * 13 + 1) ^ 2 * X ^ (2 * (cP : ℝ) + 4)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmain hk0) hrk
    _ = _ := by ring

end Blocks

end RangeLIS.Lower.Final
