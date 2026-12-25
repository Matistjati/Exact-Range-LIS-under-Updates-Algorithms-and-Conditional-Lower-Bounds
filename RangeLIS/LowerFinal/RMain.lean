import RangeLIS.LowerFinal.RAsm

/-!
# `thm:lower-rand` as stated (final statements)

Definitions: `RDefs.lean` (hypotheses `RCorrectF`, `RPreBoundF`, `RAmortBoundF`; the algorithm
`romvQ`) on top of `LowerRand/Defs.lean` (probability model, `ROMvCorrect`, `ROMvFast`,
`ROMvConj`). Inside the proof `a, b` are rounded up to rationals, `cU, KP` to rationals and `cP`
to a natural number (`lower:params`); the class hypothesis of `lower_rand` is only about
`romvQ` with such parameters.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand

/-! ### Rounding the constants (`lower:params`) -/

theorem rpreF_nonneg (D : RRLStruct) {cP KP : ℝ} (h : D.RPreBoundF cP KP) : 0 ≤ KP := by
  have := h 1 [1] (by simp) smallArr_one (by simp)
  simp only [List.length_singleton, Nat.cast_one, Real.one_rpow, mul_one] at this
  exact (ex_nonneg _ (fun _ => Nat.cast_nonneg _)).trans this

theorem rpreF_mono (D : RRLStruct) {cP KP cP' KP' : ℝ} (h : D.RPreBoundF cP KP)
    (hc : cP ≤ cP') (hK : KP ≤ KP') : D.RPreBoundF cP' KP' := by
  have hK0 := rpreF_nonneg D h
  intro hh a hne hs hah
  have hN : (1 : ℝ) ≤ a.length := by
    have : 1 ≤ a.length := List.length_pos_iff.2 hne
    exact_mod_cast this
  refine (h hh a hne hs hah).trans ?_
  have e1 : (a.length : ℝ) ^ cP ≤ (a.length : ℝ) ^ cP' := Real.rpow_le_rpow_of_exponent_le hN hc
  have e2 : (0 : ℝ) ≤ (a.length : ℝ) ^ cP' := by positivity
  calc KP * (a.length : ℝ) ^ cP ≤ KP * (a.length : ℝ) ^ cP' := mul_le_mul_of_nonneg_left e1 hK0
    _ ≤ KP' * (a.length : ℝ) ^ cP' := mul_le_mul_of_nonneg_right hK e2

theorem ramortF_nonneg (D : RRLStruct) {cU a b : ℝ}
    (h : D.RAmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) : 0 ≤ cU := by
  have := h 1 [1] [Op.query 0 0] (by simp) smallArr_one (by simp) (by simp) finOps_query
  simp only [numAssign, numQuery, List.length_singleton, Nat.cast_one, Real.one_rpow] at this
  norm_num at this
  linarith [ex_nonneg _ (fun ω : D.Coin 1 => (Nat.cast_nonneg
    (((D.inst 1 ω).exec ((D.inst 1 ω).build [1]).1 [Op.query 0 0]).2.2) : (0 : ℝ) ≤ _))]

theorem ramortF_mono (D : RRLStruct) {cU a b cU' a' b' : ℝ}
    (h : D.RAmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (hc : cU ≤ cU') (haa : a ≤ a') (hbb : b ≤ b') :
    D.RAmortBoundF (fun N => cU' * (N : ℝ) ^ a') (fun N => cU' * (N : ℝ) ^ b') := by
  have hcU := ramortF_nonneg D h
  intro hh arr ops hne hs hah hoh hops
  have hN : (1 : ℝ) ≤ arr.length := by
    have : 1 ≤ arr.length := List.length_pos_iff.2 hne
    exact_mod_cast this
  refine (h hh arr ops hne hs hah hoh hops).trans ?_
  have hpa : (0 : ℝ) ≤ (arr.length : ℝ) ^ a' := by positivity
  have hpb : (0 : ℝ) ≤ (arr.length : ℝ) ^ b' := by positivity
  have e1 : cU * (arr.length : ℝ) ^ a ≤ cU' * (arr.length : ℝ) ^ a' :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN haa) hcU).trans
      (mul_le_mul_of_nonneg_right hc hpa)
  have e2 : cU * (arr.length : ℝ) ^ b ≤ cU' * (arr.length : ℝ) ^ b' :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hbb) hcU).trans
      (mul_le_mul_of_nonneg_right hc hpb)
  have h1 : (0 : ℝ) ≤ (arr.length : ℝ) + numAssign ops := by positivity
  have h2 : (0 : ℝ) ≤ (arr.length : ℝ) + numQuery ops := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left e1 h1) (mul_le_mul_of_nonneg_left e2 h2)

/-- **`thm:lower-rand`, the reduction.** -/
theorem lower_rand_reduction (kb kc : ℕ) (D : RRLStruct) (hD : D.RCorrectF) (cP KP cU a b : ℝ)
    (hpre : D.RPreBoundF cP KP)
    (hcost : D.RAmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1 ∨ a + 2 * b < 1) :
    ∃ (γ θ : ℚ) (cP' : ℕ) (KP' cU' a' b' : ℚ), 0 < γ ∧ 0 < θ ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      0 ≤ b' ∧ ROMvCorrect (romvQ kb kc D γ θ cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (romvQ kb kc D γ θ cP' KP' cU' a' b') := by
  obtain ⟨a', b', haa, hbb, hab'⟩ := round_ab a b hab
  have ha' : (0 : ℝ) ≤ a' := ha.trans haa
  have hb' : (0 : ℝ) ≤ b' := hb.trans hbb
  obtain ⟨cU', hcU'⟩ := exists_rat_gt (max cU 0)
  obtain ⟨KP', hKP'⟩ := exists_rat_gt (max KP 0)
  set cP' : ℕ := ⌈max cP 0⌉₊
  have hcP' : cP ≤ (cP' : ℝ) := (le_max_left cP 0).trans (Nat.le_ceil _)
  have hcU0 : (0 : ℝ) ≤ cU' := ((le_max_right cU 0).trans hcU'.le)
  have hKP0 : (0 : ℝ) ≤ KP' := ((le_max_right KP 0).trans hKP'.le)
  have hpre' := rpreF_mono D hpre hcP' ((le_max_left KP 0).trans hKP'.le)
  have hcost' := ramortF_mono D hcost ((le_max_left cU 0).trans hcU'.le) haa hbb
  obtain ⟨hγ, θ, hθ, hC, ε, hε, hF⟩ := romvQ_core kb kc D hD hpre' hcost'
    (by exact_mod_cast hKP0) (by exact_mod_cast hcU0) (by exact_mod_cast ha')
    (by exact_mod_cast hb') hab'
  exact ⟨gammaQ a' b', θ, cP', KP', cU', a', b', hγ, hθ, by exact_mod_cast hKP0,
    by exact_mod_cast hcU0, by exact_mod_cast ha', by exact_mod_cast hb', hC, ε, hε, hF⟩

/-- **`thm:lower-rand`.** -/
theorem lower_rand (𝒜' : ROMvAlg → Prop) (kb kc : ℕ) (D : RRLStruct) (a b : ℝ)
    (hclass : ∀ (γ θ : ℚ) (cP' : ℕ) (KP' cU' a' b' : ℚ), 0 < γ → 0 < θ → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (romvQ kb kc D γ θ cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectF) (cP KP cU : ℝ) (hpre : D.RPreBoundF cP KP)
    (hcost : D.RAmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b ∧ 1 ≤ a + 2 * b := by
  by_contra h
  have hab : 2 * a + b < 1 ∨ a + 2 * b < 1 := by
    by_contra h'
    exact h ⟨le_of_not_gt (fun h1 => h' (Or.inl h1)), le_of_not_gt (fun h2 => h' (Or.inr h2))⟩
  obtain ⟨γ, θ, cP', KP', cU', a', b', hγ, hθ, hK, hc, ha', hb', hC, ε, hε, hF⟩ :=
    lower_rand_reduction kb kc D hD cP KP cU a b hpre hcost ha hb hab
  exact hOMv ε hε _ (hclass γ θ cP' KP' cU' a' b' hγ hθ hK hc ha' hb') ⟨hC, hF⟩

end RangeLIS.Lower.Final
