import RangeLIS.LowerFinal.Params

/-!
# `thm:lower` as stated (final statements)

Definitions: `Defs.lean`. The structure is used only on non-empty arrays with values in
`{1, …, 2N}`, assignments inside the array with such values, and queries `l ≤ r < N`. The OMv
algorithm is `chainQ kc γ θ (asmMin kb D)` with rational `γ, θ > 0` and computable block sizes;
the class hypothesis of `lower` is only about these algorithms.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

/-- The paper's algorithm is a correct and fast γ-OuMv algorithm for `γ = minGamma a b`, under
the restricted hypotheses. -/
theorem asmMin_reductionF (kb : ℕ) (D : RLStruct) (hD : D.CorrectF) {cP KP cU a b : ℝ}
    (hpre : D.PreBoundF cP KP)
    (hT : D.AmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    0 < minGamma a b ∧ OuMvCorrect (asmMin kb D) (minGamma a b) 2 ∧
      OuMvFast (asmMin kb D) (minGamma a b) 2 := by
  have hKP := preF_nonneg D hpre
  have hcU := amortF_nonneg D hT
  have hP := preF_succ D hpre
  have hcP : (0 : ℝ) ≤ max cP 0 := le_max_right _ _
  have hne : ∀ R C M, 1 ≤ R → minFam.init R C M ≠ [] := by
    intro R C M hR h0
    have := minFam_tpos R C M 0 hR
    rw [h0] at this; exact absurd this (by simp)
  have hcorr : ∀ γ : ℝ, OuMvCorrect (asmMin kb D) γ 2 := by
    rintro γ n2 n3 M ps ⟨h2', -, -⟩
    obtain ⟨hd, hi⟩ := minFam_gadget n2 (dimN1 γ n2) M (by omega)
    exact asmS_correctF minFam kb D hD n2 _ n3 M (minGadget _ n2 M (by omega)) hd hi
      (hne _ _ M h2') (minFam_query n2 _ M) (minFam_vals_le _ _ M) ps
  have hG : ∀ R C M, 1 ≤ R → ∀ i, i < R → (minFam.data R C M).tpos i < (minFam.init R C M).length :=
    fun R C M _ i hi => minFam_tpos R C M i hi
  have hV := fun R C M (hR : 1 ≤ R) => minFam_tval R C M hR
  have hL : ∀ R C M, 1 ≤ R → (famVals minFam R C M).length ≤ 2 * (minFam.init R C M).length :=
    fun R C M _ => minFam_vals_le R C M
  have hQ : ∀ R C M, 1 ≤ R → ∀ j, j < C → (minFam.data R C M).ql j ≤ (minFam.data R C M).qr j ∧
      (minFam.data R C M).qr j < (minFam.init R C M).length :=
    fun R C M _ j hj => minFam_query R C M j hj
  by_cases h1 : 2 * a + b < 1
  · have hγd : minGamma a b = l1Gamma a b := by simp [minGamma, h1]
    rw [hγd]
    obtain ⟨hγ, hε, e1, e2, e3, e4⟩ := l1_exps a b ha hb h1
    refine ⟨hγ, hcorr _, ?_⟩
    refine asmS_fastF minFam kb D (Kn := 13) (p := 1) (q := 2) hγ hε hcP hKP hcU ha hb
      (by norm_num) (by norm_num) e1 e2 e3 e4 ?_ hG hV hL hQ hP hT
    intro R C M hR hC
    obtain ⟨s1, -⟩ := minFam_size R C M hR hC
    have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
    rw [Real.rpow_one, Real.rpow_two]
    refine ⟨s1, s1.trans ?_⟩
    have : (R : ℝ) * C ^ 2 ≤ (R * C) ^ 2 := by nlinarith
    linarith
  · have h2 : a + 2 * b < 1 := hab.resolve_left h1
    have hγd : minGamma a b = l2Gamma a b := by simp [minGamma, h1]
    rw [hγd]
    obtain ⟨hγ, hε, e1, e2, e3, e4⟩ := l2_exps a b ha hb h2
    refine ⟨hγ, hcorr _, ?_⟩
    refine asmS_fastF minFam kb D (Kn := 13) (p := 2) (q := 1) hγ hε hcP hKP hcU ha hb
      (by norm_num) (by norm_num) e1 e2 e3 e4 ?_ hG hV hL hQ hP hT
    intro R C M hR hC
    obtain ⟨-, s2⟩ := minFam_size R C M hR hC
    have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
    rw [Real.rpow_one, Real.rpow_two]
    refine ⟨s2, s2.trans ?_⟩
    have : (R : ℝ) ^ 2 * C ≤ (R * C) ^ 2 := by nlinarith
    linarith

/-- **`thm:lower`, the reduction.** -/
theorem lower_reduction (kb kc : ℕ) (D : RLStruct) (hD : D.CorrectF) (cP KP cU a b : ℝ)
    (hpre : D.PreBoundF cP KP)
    (hcost : D.AmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    ∃ γ θ : ℚ, 0 < γ ∧ 0 < θ ∧ OMvCorrect (chainQ kc γ θ (asmMin kb D)) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (chainQ kc γ θ (asmMin kb D)) := by
  obtain ⟨a', b', haa, hbb, hab'⟩ := round_ab a b hab
  have ha' : (0 : ℝ) ≤ a' := ha.trans haa
  have hb' : (0 : ℝ) ≤ b' := hb.trans hbb
  obtain ⟨hγ, hc, hf⟩ := asmMin_reductionF kb D hD hpre (amortF_mono D hcost haa hbb) ha' hb' hab'
  rw [← gammaQ_cast] at hγ hc hf
  have hγQ : 0 < gammaQ a' b' := by exact_mod_cast hγ
  obtain ⟨θ, hθ, hC, ε, hε, hF⟩ := chainQ_of_fast kc (gammaQ a' b') hγQ (asmMin kb D) hc hf
  exact ⟨gammaQ a' b', θ, hγQ, hθ, hC, ε, hε, hF⟩

/-- **`thm:lower`.** -/
theorem lower (𝒜' : OMvAlg → Prop) (kb kc : ℕ) (D : RLStruct) (a b : ℝ)
    (hclass : ∀ γ θ : ℚ, 0 < γ → 0 < θ → 𝒜' (chainQ kc γ θ (asmMin kb D)))
    (hOMv : OMvConj 𝒜') (hD : D.CorrectF) (cP KP cU : ℝ) (hpre : D.PreBoundF cP KP)
    (hcost : D.AmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b ∧ 1 ≤ a + 2 * b := by
  by_contra h
  have hab : 2 * a + b < 1 ∨ a + 2 * b < 1 := by
    by_contra h'
    exact h ⟨le_of_not_gt (fun h1 => h' (Or.inl h1)), le_of_not_gt (fun h2 => h' (Or.inr h2))⟩
  obtain ⟨γ, θ, hγ, hθ, hC, ε, hε, hF⟩ :=
    lower_reduction kb kc D hD cP KP cU a b hpre hcost ha hb hab
  exact hOMv ε hε _ (hclass γ θ hγ hθ) ⟨hC, hF⟩

end RangeLIS.Lower.Final
