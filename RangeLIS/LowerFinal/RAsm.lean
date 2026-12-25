import RangeLIS.LowerFinal.RCost
import RangeLIS.LowerFinal.Params

/-!
# `romvQ` is correct and fast (rational parameters given)

* `min_exps`: the exponent conditions of the min gadget for `γ = minGamma a b`.
* `romvQ_core`: for rational `a, b ≥ 0` with `2a + b < 1` or `a + 2b < 1`, rational `KP, cU ≥ 0`
  and natural `cP`, the algorithm `romvQ` with `γ = gammaQ a b` and the rational
  `θ = 1/(4(1+γ)·max (2cP+4) 2)` errs with probability at most `1/3` and costs `O(n^{3−ε})` on
  every execution.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand

theorem min_exps (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    ∃ ε p q : ℝ, 0 < minGamma a b ∧ 0 < ε ∧ 0 ≤ q ∧
      (1 + p * a) + minGamma a b * (q * a) ≤ 1 + minGamma a b * (1 - ε) ∧
      p * b + minGamma a b * (1 + q * b) ≤ 1 + minGamma a b * (1 - ε) ∧
      minGamma a b ≤ 1 + minGamma a b * (1 - ε) ∧ 0 ≤ 1 - ε ∧
      ∀ R C M, 1 ≤ R → 1 ≤ C →
        ((minFam.init R C M).length : ℝ) ≤ 13 * ((R : ℝ) ^ p * (C : ℝ) ^ q) := by
  by_cases h1 : 2 * a + b < 1
  · have hγd : minGamma a b = l1Gamma a b := by simp [minGamma, h1]
    rw [hγd]
    obtain ⟨hγ, hε, e1, e2, e3, e4⟩ := l1_exps a b ha hb h1
    refine ⟨_, 1, 2, hγ, hε, by norm_num, e1, e2, e3, e4, ?_⟩
    intro R C M hR hC
    rw [Real.rpow_one, Real.rpow_two]
    exact (minFam_size R C M hR hC).1
  · have h2 : a + 2 * b < 1 := hab.resolve_left h1
    have hγd : minGamma a b = l2Gamma a b := by simp [minGamma, h1]
    rw [hγd]
    obtain ⟨hγ, hε, e1, e2, e3, e4⟩ := l2_exps a b ha hb h2
    refine ⟨_, 2, 1, hγ, hε, by norm_num, e1, e2, e3, e4, ?_⟩
    intro R C M hR hC
    rw [Real.rpow_one, Real.rpow_two]
    exact (minFam_size R C M hR hC).2

theorem romvQ_core (kb kc : ℕ) (D : RRLStruct) (hD : D.RCorrectF) {cP : ℕ} {KP cU a b : ℚ}
    (hpre : D.RPreBoundF (cP : ℝ) (KP : ℝ))
    (hcost : D.RAmortBoundF (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ))
      (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ)))
    (hKP : 0 ≤ KP) (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 2 * (a : ℝ) + b < 1 ∨ (a : ℝ) + 2 * b < 1) :
    0 < gammaQ a b ∧ ∃ θ : ℚ, 0 < θ ∧ ROMvCorrect (romvQ kb kc D (gammaQ a b) θ cP KP cU a b) ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (romvQ kb kc D (gammaQ a b) θ cP KP cU a b) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hcU' : (0 : ℝ) ≤ cU := by exact_mod_cast hcU
  have hKP' : (0 : ℝ) ≤ KP := by exact_mod_cast hKP
  obtain ⟨ε, p, q, hγ0, hε, hq, e1, e2, e3, e4, hsz⟩ := min_exps (a : ℝ) (b : ℝ) ha' hb' hab
  rw [← gammaQ_cast] at hγ0 e1 e2 e3
  set γ := gammaQ a b with hγd
  have hγQ : 0 < γ := by exact_mod_cast hγ0
  refine ⟨hγQ, ?_⟩
  set cR : ℝ := 2 * (cP : ℝ) + 4 with hcR
  have hcR1 : 1 ≤ cR := by have := (Nat.cast_nonneg cP : (0 : ℝ) ≤ cP); linarith
  set θ : ℚ := 1 / (4 * (1 + γ) * max (2 * (cP : ℚ) + 4) 2) with hθd
  have hθ : 0 < θ := by rw [hθd]; positivity
  have hθr : ((θ : ℚ) : ℝ) = 1 / (4 * (1 + (γ : ℝ)) * max cR 2) := by
    rw [hθd, hcR]; push_cast; rfl
  have hθr0 : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hm : (2 : ℝ) ≤ max cR 2 := le_max_right _ _
  have hθκ : (1 + (γ : ℝ)) * θ * 2 ≤ 1 := by
    rw [hθr]
    have h0 : (0 : ℝ) < 4 * (1 + (γ : ℝ)) * max cR 2 := by positivity
    rw [show (1 + (γ : ℝ)) * (1 / (4 * (1 + γ) * max cR 2)) * 2 =
      (2 * (1 + γ)) / (4 * (1 + γ) * max cR 2) by ring, div_le_one h0]
    nlinarith
  have facts : ∀ n : ℕ, 1 ≤ n →
      1 ≤ k2Q θ n ∧ 1 ≤ k1Q γ (k2Q θ n) ∧
      (k1Q γ (k2Q θ n) : ℝ) ≤ (k2Q θ n : ℝ) ^ (γ : ℝ) ∧
      (k2Q θ n : ℝ) ^ (γ : ℝ) ≤ 2 * (k1Q γ (k2Q θ n) : ℝ) ∧
      ((k2Q θ n : ℝ) * k1Q γ (k2Q θ n)) ^ 2 ≤ n ∧ k1Q γ (k2Q θ n) ≤ n := by
    intro n hn
    rw [k2Q_eq θ hθ, k1Q_eq γ hγQ]
    obtain ⟨a1, -, -, b1, b2, b3⟩ := chain_sizes hγ0.le hθr0.le hn
    have hi := chain_inst hγ0 two_pos hθr0 hθκ hn
    rw [Real.rpow_two, mul_comm] at hi
    refine ⟨a1, b1, b2, b3, hi, ?_⟩
    have hp : (1 : ℝ) ≤ dimN1 γ (chainK2 θ n) := by exact_mod_cast b1
    have hr : (1 : ℝ) ≤ chainK2 θ n := by exact_mod_cast a1
    have e1 : (dimN1 γ (chainK2 θ n) : ℝ) ≤ (chainK2 θ n : ℝ) * dimN1 γ (chainK2 θ n) := by
      nlinarith
    have e2 : (chainK2 θ n : ℝ) * dimN1 γ (chainK2 θ n) ≤
        ((chainK2 θ n : ℝ) * dimN1 γ (chainK2 θ n)) ^ 2 := by
      have : (1 : ℝ) ≤ (chainK2 θ n : ℝ) * dimN1 γ (chainK2 θ n) := by nlinarith
      nlinarith
    have : (dimN1 γ (chainK2 θ n) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine ⟨θ, hθ, ?_, ?_⟩
  · -- error probability
    intro n M vs hn hvs
    obtain ⟨a1, b1, -, -, hi, hk1n⟩ := facts n hn
    refine chain_correct_gen (X := D.Coin (horizonQ γ θ n)) kc n (copiesHalf n) rfl
      (fun n => k1Q γ (k2Q θ n)) (k2Q θ) _ hn b1 a1 hk1n ?_ M vs hvs
    intro Mb seg u v hs
    refine step_boundF D kb hD hpre hcost hcU ha hb n (copiesHalf n) (horizonQ γ θ n) _ _ n Mb
      (by omega) ?_ ?_ seg hs u v
    · have hs1 := (minFam_size (k2Q θ n) (k1Q γ (k2Q θ n)) Mb a1 b1).1
      have hR : (1 : ℝ) ≤ k2Q θ n := by exact_mod_cast a1
      have hC : (1 : ℝ) ≤ k1Q γ (k2Q θ n) := by exact_mod_cast b1
      have h' : ((minFam.init (k2Q θ n) (k1Q γ (k2Q θ n)) Mb).length : ℝ) ≤
          ((14 * (k1Q γ (k2Q θ n) * k2Q θ n) ^ 2 : ℕ) : ℝ) := by
        push_cast
        have : (k2Q θ n : ℝ) * (k1Q γ (k2Q θ n) : ℝ) ^ 2 ≤
            ((k1Q γ (k2Q θ n) : ℝ) * k2Q θ n) ^ 2 := by nlinarith
        nlinarith
      have h'' := (show (minFam.init (k2Q θ n) (k1Q γ (k2Q θ n)) Mb).length ≤
        14 * (k1Q γ (k2Q θ n) * k2Q θ n) ^ 2 by exact_mod_cast h')
      unfold horizonQ; omega
    · unfold horizonQ
      calc n * (k2Q θ n + k1Q γ (k2Q θ n)) = n * (k1Q γ (k2Q θ n) + k2Q θ n) := by ring
        _ ≤ _ := Nat.le_add_left _ _
  · -- cost on every execution
    set ε1 := (θ : ℝ) * min (γ : ℝ) 1 * ε with hε1
    have hε1p : 0 < ε1 := by rw [hε1]; have := lt_min hγ0 one_pos; positivity
    have hε01 : ε ≤ 1 := by linarith
    set Kc := kComp 13 (2 * (cU : ℝ)) a b ε (kb + 1) with hKc
    set Kq := 24 * kPre 13 KP cP (kb + 1) + kb * (2 * 13 + 1) ^ 2 with hKq
    have hKc0 : 0 ≤ Kc := by rw [hKc]; unfold kComp; positivity
    have hKq0 : 0 ≤ Kq := by rw [hKq]; unfold kPre; positivity
    set K' := 24 * Kc + Kq with hK'
    have hK0 : 0 ≤ K' := by positivity
    have hcore0 : 0 ≤ coreK kc γ cR K' ε := by unfold coreK; positivity
    refine ⟨ε1 / 2, by positivity, 72 * (96 + 8 / (ε1 / 2)) * coreK kc γ cR K' ε, ?_⟩
    intro n M vs ω hn hvs
    obtain ⟨a1, b1, b2, b3, hi, hk1n⟩ := facts n hn
    set k2 := k2Q θ n
    set k1 := k1Q γ k2
    set k := 2 * copiesHalf n
    have hk1' : 1 ≤ k := by simp only [k, copiesHalf]; omega
    have hL : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1'
    set T0 := 24 * (Kc * (k1 : ℝ) ^ (1 - ε) * k2 * n)
    set Kp0 := Kq * ((k1 : ℝ) * k2 + 1) ^ (2 * (cP : ℝ) + 4)
    have hT := fun Mb ps hps => run_boundF kb D (horizonQ γ θ n) k ω (cP := cP) (KP := KP)
      hcU ha hb hγ0.le ⟨p, q, hq, e1, e2, hsz⟩ e3 e4 n k1 k2 hn b1 a1 b2 b3 hi Mb ps hps
    have hP := fun Mb => pre_boundF kb D (horizonQ γ θ n) k ω (cU := cU) (a := a) (b := b)
      (cP := cP) hKP n k1 k2 b1 a1 hk1' Mb
    have hcost' := chainAlg_cost kc (fun n => k1Q γ (k2Q θ n)) (k2Q θ)
      (asmRS minFam kb D (horizonQ γ θ n) k ω (budPreQ cP KP) (budRunQ cU a b n)) n hn
      ((k : ℝ) * T0) ((k : ℝ) * Kp0) hT hP M vs hvs
    refine hcost'.trans ?_
    have hT0 : 0 ≤ T0 := by positivity
    have hX : 0 ≤ (k1 : ℝ) ^ (1 - ε) * k2 * n := by positivity
    have hY : 0 ≤ ((k1 : ℝ) * k2 + 1) ^ (2 * (cP : ℝ) + 4) := by positivity
    have hTle : T0 ≤ K' * (k1 : ℝ) ^ (1 - ε) * k2 * n := by
      have : T0 = 24 * Kc * ((k1 : ℝ) ^ (1 - ε) * k2 * n) := by ring
      rw [this, show K' * (k1 : ℝ) ^ (1 - ε) * k2 * n = K' * ((k1 : ℝ) ^ (1 - ε) * k2 * n) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hX
    have hKple : Kp0 ≤ K' * ((k1 : ℝ) * k2 + 1) ^ cR :=
      mul_le_mul_of_nonneg_right (by linarith) hY
    have hk2e : k2 = chainK2 (θ : ℝ) n := k2Q_eq θ hθ n
    have hk1e : k1 = dimN1 (γ : ℝ) (chainK2 (θ : ℝ) n) := by rw [← hk2e]; exact k1Q_eq γ hγQ k2
    rw [hk1e, hk2e] at hTle hKple
    have hcore := chain_core kc hγ0 hcR1 hK0 hε hε01 hθr rfl n hn T0 Kp0 hT0 hTle hKple
    rw [← hk1e, ← hk2e] at hcore
    have hscale : chainBound kc n k1 k2 ((k : ℝ) * T0) ((k : ℝ) * Kp0) ≤
        (k : ℝ) * chainBound kc n k1 k2 T0 Kp0 := by
      rw [chainBound_eq, chainBound_eq]
      exact cbR_scale kc n k1 k2 (nBlk n k1) (nBlk n k2) T0 Kp0 k (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hL
    have hcop := copies_le (half_pos hε1p) n hn
    have hk : (k : ℝ) = 2 * copiesHalf n := by simp only [k]; push_cast; ring
    have hN0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpw : (n : ℝ) ^ (ε1 / 2) * (n : ℝ) ^ (3 - ε1) = (n : ℝ) ^ (3 - ε1 / 2) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have hP0 : 0 ≤ (n : ℝ) ^ (3 - ε1) := by positivity
    calc chainBound kc n k1 k2 ((k : ℝ) * T0) ((k : ℝ) * Kp0)
        ≤ (k : ℝ) * chainBound kc n k1 k2 T0 Kp0 := hscale
      _ ≤ (k : ℝ) * (coreK kc γ cR K' ε * (n : ℝ) ^ (3 - ε1)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ ≤ (72 * (96 + 8 / (ε1 / 2)) * (n : ℝ) ^ (ε1 / 2)) *
            (coreK kc γ cR K' ε * (n : ℝ) ^ (3 - ε1)) :=
          mul_le_mul_of_nonneg_right (by rw [hk]; exact hcop) (by positivity)
      _ = 72 * (96 + 8 / (ε1 / 2)) * coreK kc γ cR K' ε * (n : ℝ) ^ (3 - ε1 / 2) := by
          rw [← hpw]; ring

end RangeLIS.Lower.Final
