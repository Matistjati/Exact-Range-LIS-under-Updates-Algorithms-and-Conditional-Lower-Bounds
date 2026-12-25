import RangeLIS.LowerFinal.Fast

/-!
# Rational parameters (`lower:params`: "we may increase `a` and `b` slightly and assume that they
are rational")

* `round_ab`: rationals `a' ≥ a`, `b' ≥ b` that keep the strict inequality.
* `gammaQ`: `γ = α/β` over `ℚ`; `gammaQ_cast`: it is `minGamma` of the casts.
* `amortF_mono`: the amortised bound only grows with `a` and `b` (non-empty arrays, `N ≥ 1`).
* `preF_nonneg`, `amortF_nonneg`, `preF_succ`: constants.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

theorem round_ab (a b : ℝ) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    ∃ a' b' : ℚ, a ≤ a' ∧ b ≤ b' ∧ (2 * (a' : ℝ) + b' < 1 ∨ (a' : ℝ) + 2 * b' < 1) := by
  rcases hab with h | h
  · set η := (1 - 2 * a - b) / 4
    have hη : 0 < η := by simp only [η]; linarith
    obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show a < a + η by linarith)
    obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show b < b + η by linarith)
    exact ⟨a', b', ha1.le, hb1.le, Or.inl (by simp only [η] at ha2 hb2; linarith)⟩
  · set η := (1 - a - 2 * b) / 4
    have hη : 0 < η := by simp only [η]; linarith
    obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show a < a + η by linarith)
    obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show b < b + η by linarith)
    exact ⟨a', b', ha1.le, hb1.le, Or.inr (by simp only [η] at ha2 hb2; linarith)⟩

/-- `γ = α/β` of `lower:params`, over `ℚ`. -/
def gammaQ (a b : ℚ) : ℚ :=
  if 2 * a + b < 1 then (a + (1 - 2 * a - b) / 4) / (1 - 2 * (a + (1 - 2 * a - b) / 4))
  else (1 - 2 * (b + (1 - a - 2 * b) / 4)) / (b + (1 - a - 2 * b) / 4)

theorem gammaQ_cast (a b : ℚ) : ((gammaQ a b : ℚ) : ℝ) = minGamma (a : ℝ) (b : ℝ) := by
  unfold gammaQ minGamma l1Gamma l2Gamma
  by_cases h : 2 * a + b < 1
  · have h' : 2 * (a : ℝ) + b < 1 := by exact_mod_cast h
    rw [if_pos h, if_pos h']; push_cast; ring
  · have h' : ¬ 2 * (a : ℝ) + b < 1 := by exact_mod_cast h
    rw [if_neg h, if_neg h']; push_cast; ring

theorem smallArr_one : SmallArr [1] := by
  intro y hy; simp at hy; subst hy; exact ⟨le_refl _, by norm_num⟩

theorem preF_nonneg (D : RLStruct) {cP KP : ℝ} (h : D.PreBoundF cP KP) : 0 ≤ KP := by
  have := h [1] (by simp) smallArr_one
  simp only [List.length_singleton, Nat.cast_one, Real.one_rpow, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

theorem preF_succ (D : RLStruct) {cP KP : ℝ} (h : D.PreBoundF cP KP) :
    ∀ a : List ℤ, a ≠ [] → SmallArr a →
      ((D.build a).2 : ℝ) ≤ KP * ((a.length : ℝ) + 1) ^ (max cP 0) := by
  intro a hne ha
  have hK := preF_nonneg D h
  have hN : (1 : ℝ) ≤ a.length := by
    have : 1 ≤ a.length := List.length_pos_iff.2 hne
    exact_mod_cast this
  refine (h a hne ha).trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc (a.length : ℝ) ^ cP ≤ (a.length : ℝ) ^ (max cP 0) :=
        Real.rpow_le_rpow_of_exponent_le hN (le_max_left _ _)
    _ ≤ ((a.length : ℝ) + 1) ^ (max cP 0) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _)

theorem finOps_query : FinOps 1 [Op.query 0 0] := by
  refine ⟨?_, ?_⟩
  · intro o ho p y hpy; rw [List.mem_singleton] at ho; subst ho; cases hpy
  · intro o ho l r hlr; rw [List.mem_singleton] at ho; subst ho
    simp only [Op.query.injEq] at hlr; obtain ⟨rfl, rfl⟩ := hlr; omega

theorem amortF_nonneg (D : RLStruct) {cU a b : ℝ}
    (h : D.AmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) : 0 ≤ cU := by
  have := h [1] [Op.query 0 0] (by simp) smallArr_one finOps_query
  simp only [numAssign, numQuery, List.length_singleton, Nat.cast_one, Real.one_rpow] at this
  norm_num at this
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((D.exec (D.build [1]).1 [Op.query 0 0]).2.2 : ℝ))]

theorem amortF_mono (D : RLStruct) {cU a b a' b' : ℝ}
    (h : D.AmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (haa : a ≤ a') (hbb : b ≤ b') :
    D.AmortBoundF (fun N => cU * (N : ℝ) ^ a') (fun N => cU * (N : ℝ) ^ b') := by
  have hcU := amortF_nonneg D h
  intro arr ops hne hs hops
  have hN : (1 : ℝ) ≤ arr.length := by
    have : 1 ≤ arr.length := List.length_pos_iff.2 hne
    exact_mod_cast this
  refine (h arr ops hne hs hops).trans ?_
  have e1 : cU * (arr.length : ℝ) ^ a ≤ cU * (arr.length : ℝ) ^ a' :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN haa) hcU
  have e2 : cU * (arr.length : ℝ) ^ b ≤ cU * (arr.length : ℝ) ^ b' :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hbb) hcU
  have h1 : (0 : ℝ) ≤ (arr.length : ℝ) + numAssign ops := by positivity
  have h2 : (0 : ℝ) ≤ (arr.length : ℝ) + numQuery ops := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left e1 h1) (mul_le_mul_of_nonneg_left e2 h2)

end RangeLIS.Lower.Final
