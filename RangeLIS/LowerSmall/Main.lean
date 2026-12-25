import RangeLIS.LowerSmall.Fast

/-!
# Theorem `thm:lower` of the paper: small values, the min gadget (final statements)

Definitions: `Defs.lean`.
-/

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### Constants -/

theorem preBoundSmall_nonneg' (D : RLStruct) {cP KP : ℝ} (h : D.PreBoundSmall cP KP) :
    0 ≤ max cP 0 ∧ 0 ≤ KP := by
  refine ⟨le_max_right _ _, ?_⟩
  have := h [] (fun y hy => by cases hy)
  simp only [List.length_nil, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

theorem preBoundSmall_max (D : RLStruct) {cP KP : ℝ} (h : D.PreBoundSmall cP KP) :
    D.PreBoundSmall (max cP 0) KP := by
  intro a ha
  have hK := (preBoundSmall_nonneg' D h).2
  refine (h a ha).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg a.length : (0:ℝ) ≤ _)])
    (le_max_left _ _)

/-- `cU ≥ 0`, from the run `[1]`, one query. -/
theorem amortBoundSmall_nonneg (D : RLStruct) {cU a b : ℝ}
    (h : D.AmortBoundSmall (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) : 0 ≤ cU := by
  have := h [1] [Op.query 0 0] (by simp)
    (by intro y hy; simp at hy; subst hy; exact ⟨le_refl _, by norm_num⟩)
    (by intro o ho p y hpy; rw [List.mem_singleton] at ho; subst ho; cases hpy)
  simp only [numAssign, numQuery, List.length_singleton, Nat.cast_one, Real.one_rpow] at this
  norm_num at this
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((D.exec (D.build [1]).1 [Op.query 0 0]).2.2 : ℝ))]

/-- **The reduction** (`lower:alg`): small-value hypotheses, `2a+b < 1` or `a+2b < 1` ⇒ the paper's algorithm
(min gadget, ranks) is a correct and fast γ-OuMv algorithm above `n3 ≥ (n1n2)²`. -/
theorem asmMin_reduction (kb : ℕ) (D : RLStruct) (hD : D.CorrectSmall) {cP KP cU a b : ℝ}
    (hpre : D.PreBoundSmall cP KP)
    (hT : D.AmortBoundSmall (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    0 < minGamma a b ∧ OuMvCorrect (asmMin kb D) (minGamma a b) 2 ∧
      OuMvFast (asmMin kb D) (minGamma a b) 2 := by
  have hcP := preBoundSmall_nonneg' D hpre
  have hcU := amortBoundSmall_nonneg D hT
  have hcorr : ∀ γ : ℝ, OuMvCorrect (asmMin kb D) γ 2 := by
    rintro γ n2 n3 M ps ⟨h2', -, -⟩
    obtain ⟨hd, hi⟩ := minFam_gadget n2 (dimN1 γ n2) M (by omega)
    exact asmS_correct minFam kb D hD n2 _ n3 M (minGadget _ n2 M (by omega)) hd hi
      (minFam_vals_le _ _ M) ps
  have hG : ∀ R C M, 1 ≤ R → ∀ i, i < R → (minFam.data R C M).tpos i < (minFam.init R C M).length :=
    fun R C M _ i hi => minFam_tpos R C M i hi
  have hV := fun R C M (hR : 1 ≤ R) => minFam_tval R C M hR
  have hL : ∀ R C M, 1 ≤ R → (famVals minFam R C M).length ≤ 2 * (minFam.init R C M).length :=
    fun R C M _ => minFam_vals_le R C M
  by_cases h1 : 2 * a + b < 1
  · have hγd : minGamma a b = l1Gamma a b := by simp [minGamma, h1]
    rw [hγd]
    obtain ⟨hγ, hε, e1, e2, e3, e4⟩ := l1_exps a b ha hb h1
    refine ⟨hγ, hcorr _, ?_⟩
    refine asmS_fast minFam kb D (Kn := 13) (p := 1) (q := 2) hγ hε hcP.1 hcP.2 hcU ha hb
      (by norm_num) (by norm_num) e1 e2 e3 e4 ?_ hG hV hL (preBoundSmall_max D hpre) hT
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
    refine asmS_fast minFam kb D (Kn := 13) (p := 2) (q := 1) hγ hε hcP.1 hcP.2 hcU ha hb
      (by norm_num) (by norm_num) e1 e2 e3 e4 ?_ hG hV hL (preBoundSmall_max D hpre) hT
    intro R C M hR hC
    obtain ⟨-, s2⟩ := minFam_size R C M hR hC
    have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
    rw [Real.rpow_one, Real.rpow_two]
    refine ⟨s2, s2.trans ?_⟩
    have : (R : ℝ) ^ 2 * C ≤ (R * C) ^ 2 := by nlinarith
    linarith

/-- **`thm:lower`, the reduction to OMv.** -/
theorem lower_small_reduction (kb kc : ℕ) (D : RLStruct) (hD : D.CorrectSmall) (cP KP cU a b : ℝ)
    (hpre : D.PreBoundSmall cP KP)
    (hcost : D.AmortBoundSmall (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kc (minGamma a b) θ (asmMin kb D)) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (omvChain kc (minGamma a b) θ (asmMin kb D)) := by
  obtain ⟨hγ, hc, hf⟩ := asmMin_reduction kb D hD hpre hcost ha hb hab
  exact hkns15_chain kc hγ two_pos _ hc hf

/-- **`thm:lower`** under the OMv conjecture for a class `𝒜'` containing the paper's composite. -/
theorem lower_small (𝒜' : OMvAlg → Prop) (kb kc : ℕ) (D : RLStruct) (a b : ℝ)
    (hclass : ∀ θ : ℝ, 𝒜' (omvChain kc (minGamma a b) θ (asmMin kb D))) (hOMv : OMvConj 𝒜')
    (hD : D.CorrectSmall) (cP KP cU : ℝ) (hpre : D.PreBoundSmall cP KP)
    (hcost : D.AmortBoundSmall (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b ∧ 1 ≤ a + 2 * b := by
  by_contra h
  have hab : 2 * a + b < 1 ∨ a + 2 * b < 1 := by
    by_contra h'
    exact h ⟨le_of_not_gt (fun h1 => h' (Or.inl h1)), le_of_not_gt (fun h2 => h' (Or.inr h2))⟩
  obtain ⟨θ, -, hC, ε, hε, hF⟩ :=
    lower_small_reduction kb kc D hD cP KP cU a b hpre hcost ha hb hab
  exact hOMv ε hε _ (hclass θ) ⟨hC, hF⟩

/-! ### The restricted hypotheses are implied by the old ones -/

theorem smallOps_valid {N : ℕ} {ops : List Op} (h : SmallOps N ops) : ValidOps N ops :=
  fun o ho p y he => (h o ho p y he).1

theorem correctSmall_of_correct (D : RLStruct) (h : D.Correct) : D.CorrectSmall :=
  fun a ops _ hops => h a ops (smallOps_valid hops)

theorem preBoundSmall_of_preBound (D : RLStruct) {cP KP : ℝ} (h : D.PreBound cP KP) :
    D.PreBoundSmall cP KP :=
  fun a _ => h a

theorem amortBoundSmall_of_amortBound (D : RLStruct) {U Q : ℕ → ℝ} (h : D.AmortBound U Q) :
    D.AmortBoundSmall U Q :=
  fun a ops hne _ hops => h a ops hne (smallOps_valid hops)

end RangeLIS.Lower.Small
