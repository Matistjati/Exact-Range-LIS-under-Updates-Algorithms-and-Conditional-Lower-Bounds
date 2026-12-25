import RangeLIS.LowerRand.Fast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Assembly: the cost of `romvChain` on every execution

Proof file (no trusted definitions).
* `copies_le`: `2·copiesHalf n ≤ Cl·n^s` for every `s > 0`.
* `run_bound`, `pre_bound`: on every coin outcome one block of `asmR` costs at most
  `k·24·Kcomp·k1^{1−ε}·k2·n` per run and `k·24·Kpre·(k1k2+1)^{2cP+2}` in preprocessing
  (`comp_le`, `pre_le` of the deterministic proof applied to the budgets).
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

theorem copies_le {s : ℝ} (hs : 0 < s) :
    ∀ n : ℕ, 1 ≤ n → (2 * copiesHalf n : ℝ) ≤ 72 * (96 + 8 / s) * (n : ℝ) ^ s := by
  intro n hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Nat.log 2 (48 * n ^ 4)
  have hpow : 2 ^ L ≤ 48 * n ^ 4 := Nat.pow_log_le_self 2 (by positivity)
  have hpowr : (2 : ℝ) ^ L ≤ 48 * (n : ℝ) ^ 4 := by exact_mod_cast hpow
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log 48 + 4 * Real.log n := by
    have e1 : Real.log (48 * (n : ℝ) ^ 4) = Real.log 48 + 4 * Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [← e1, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowr
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl48 : Real.log 48 ≤ 47 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 48 by norm_num); linarith
  have hln : Real.log n ≤ (n : ℝ) ^ s / s := Real.log_le_rpow_div (by positivity) hs
  have hns : (1 : ℝ) ≤ (n : ℝ) ^ s := Real.one_le_rpow hN hs.le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL : (L : ℝ) ≤ 2 * (47 + 4 * ((n : ℝ) ^ s / s)) := by nlinarith
  have e : (2 * copiesHalf n : ℝ) = 72 * ((L : ℝ) + 1) := by
    simp only [copiesHalf]; push_cast; ring
  rw [e]
  have h8 : 8 * ((n : ℝ) ^ s / s) = 8 / s * (n : ℝ) ^ s := by ring
  have h8' : 0 ≤ 8 / s := by positivity
  nlinarith

section Blocks

variable (fam : GFam) (kb : ℕ) (D : RRLStruct) (H k : ℕ) (ω : Fin k → D.Coin H)
  {cP KP cU a b ε Kn p q : ℝ}

/-- `Kcomp` of `asm_fast`. -/
noncomputable def kComp (Kn cU a b ε : ℝ) (kb : ℕ) : ℝ :=
  2 ^ (1 - ε) * ((Kn + 1) * cU * (Kn ^ a + Kn ^ b) + 3 * kb)

/-- `Kpre` of `asm_fast`. -/
noncomputable def kPre (Kn KP cP : ℝ) (kb : ℕ) : ℝ := KP * (Kn + 1) ^ cP + kb * (Kn + 3)

theorem run_bound (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) (hKn : 0 ≤ Kn) (hq : 0 ≤ q)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (h1 : (1 + p * a) + γ * (q * a) ≤ 1 + γ * (1 - ε))
    (h2 : p * b + γ * (1 + q * b) ≤ 1 + γ * (1 - ε))
    (h3 : γ ≤ 1 + γ * (1 - ε)) (h4 : 0 ≤ 1 - ε)
    (hsize : ∀ R C M, 1 ≤ R → 1 ≤ C →
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) ^ p * (C : ℝ) ^ q) ∧
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) * C) ^ 2)
    (n k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hCR : (k1 : ℝ) ≤ (k2 : ℝ) ^ γ)
    (hRC : (k2 : ℝ) ^ γ ≤ 2 * k1) (hthr : ((k2 : ℝ) * k1) ^ 2 ≤ n)
    (Mb : ℕ → ℕ → Bool) (ps : List Pair) (hps : ps.length = n) :
    (((asmR fam kb D H k ω (budPre cP KP) (budRun cU a b n)).run k1 k2 n Mb ps).2 : ℝ) ≤
      k * (24 * (kComp Kn cU a b ε kb * (k1 : ℝ) ^ (1 - ε) * k2 * n)) := by
  have hc := asmR_run_cost fam kb D H k ω (budPre cP KP) (budRun cU a b n) k1 k2 n Mb ps
  rw [hps] at hc
  set N := (fam.init k2 k1 Mb).length
  have hcr : ((((asmR fam kb D H k ω (budPre cP KP) (budRun cU a b n)).run k1 k2 n Mb ps).2 : ℕ)
      : ℝ) ≤ k * (budRun cU a b n N k2 k1 : ℝ) + n * (kb * k * ((k2 : ℝ) + k1 + 1)) := by
    exact_mod_cast hc
  have hR : (1 : ℝ) ≤ k2 := by exact_mod_cast hk2
  have hC : (1 : ℝ) ≤ k1 := by exact_mod_cast hk1
  obtain ⟨hs1, hs2⟩ := hsize k2 k1 Mb hk2 hk1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNn : (N : ℝ) ≤ Kn * n := hs2.trans (mul_le_mul_of_nonneg_left hthr hKn)
  have hcomp := comp_le (kb := (kb : ℝ)) (cU := cU) hR hC hCR hRC hN0 hNn hs1 hKn
    (Nat.cast_nonneg n) ha hb hcU (Nat.cast_nonneg kb) hq h1 h2 h3 h4 hγ
  have hX : 0 ≤ ((N : ℝ) + n * k2) * (cU * (N : ℝ) ^ a) + ((N : ℝ) + n * k1) * (cU * (N : ℝ) ^ b) :=
    by positivity
  have hfl : (budRun cU a b n N k2 k1 : ℝ) ≤ 24 * (((N : ℝ) + n * k2) * (cU * (N : ℝ) ^ a) +
      ((N : ℝ) + n * k1) * (cU * (N : ℝ) ^ b)) := Nat.floor_le (by positivity)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ n * (kb * ((k2 : ℝ) + k1 + 1)) := by positivity
  calc _ ≤ k * (budRun cU a b n N k2 k1 : ℝ) + n * (kb * k * ((k2 : ℝ) + k1 + 1)) := hcr
    _ ≤ k * (24 * ((((N : ℝ) + n * k2) * (cU * (N : ℝ) ^ a) +
          ((N : ℝ) + n * k1) * (cU * (N : ℝ) ^ b)) + n * (kb * ((k2 : ℝ) + k1 + 1)))) := by
        nlinarith [mul_le_mul_of_nonneg_left hfl hk0, mul_nonneg hk0 hY]
    _ ≤ k * (24 * (kComp Kn cU a b ε kb * (k1 : ℝ) ^ (1 - ε) * k2 * n)) := by
        apply mul_le_mul_of_nonneg_left _ hk0
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold kComp; exact hcomp

theorem pre_bound {cP0 : ℝ} (hcP0 : cP0 ≤ cP) (hcP : 0 ≤ cP) (hpre : D.RPreBound cP0 KP)
    (hKn : 0 ≤ Kn)
    (hsize : ∀ R C M, 1 ≤ R → 1 ≤ C →
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) * C) ^ 2)
    (n k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (Mb : ℕ → ℕ → Bool) :
    (((asmR fam kb D H k ω (budPre cP0 KP) (budRun cU a b n)).pre k1 k2 n Mb).2 : ℝ) ≤
      k * (24 * (kPre Kn KP cP kb * ((k1 : ℝ) * k2 + 1) ^ (2 * cP + 2))) := by
  have hc := asmR_pre_cost fam kb D H k ω (budPre cP0 KP) (budRun cU a b n) k1 k2 n Mb
  set N := (fam.init k2 k1 Mb).length
  have hcr : ((((asmR fam kb D H k ω (budPre cP0 KP) (budRun cU a b n)).pre k1 k2 n Mb).2 : ℕ)
      : ℝ) ≤ k * (budPre cP0 KP N : ℝ) + kb * k * ((N : ℝ) + k2 + k1 + 1) := by
    exact_mod_cast hc
  have hR : (1 : ℝ) ≤ k2 := by exact_mod_cast hk2
  have hC : (1 : ℝ) ≤ k1 := by exact_mod_cast hk1
  have hKP := rpre_nonneg D hpre
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hfl0 : (budPre cP0 KP N : ℝ) ≤ 24 * (KP * ((N : ℝ) + 1) ^ cP0) :=
    Nat.floor_le (by positivity)
  have hfl : (budPre cP0 KP N : ℝ) ≤ 24 * (KP * ((N : ℝ) + 1) ^ cP) := by
    refine hfl0.trans ?_
    have : ((N : ℝ) + 1) ^ cP0 ≤ ((N : ℝ) + 1) ^ cP :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hcP0
    nlinarith
  have hP := pre_le (cP := cP) (KP := KP) (kb := (kb : ℝ)) hR hC hN0 (hsize k2 k1 Mb hk2 hk1) hKn
    hKP hcP (Nat.cast_nonneg kb)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ kb * ((N : ℝ) + k2 + k1 + 1) := by positivity
  calc _ ≤ k * (budPre cP0 KP N : ℝ) + kb * k * ((N : ℝ) + k2 + k1 + 1) := hcr
    _ ≤ k * (24 * (KP * ((N : ℝ) + 1) ^ cP + kb * ((N : ℝ) + k2 + k1 + 1))) := by
        nlinarith [mul_le_mul_of_nonneg_left hfl hk0, mul_nonneg hk0 hY]
    _ ≤ k * (24 * (kPre Kn KP cP kb * ((k1 : ℝ) * k2 + 1) ^ (2 * cP + 2))) := by
        apply mul_le_mul_of_nonneg_left _ hk0
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold kPre; rw [mul_comm (k1 : ℝ) k2]; exact hP

end Blocks

end RangeLIS.Lower.Rand
