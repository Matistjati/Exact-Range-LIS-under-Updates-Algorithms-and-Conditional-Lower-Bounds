import RangeLIS.Lower.InferAsym

/-!
# L1 and L2 from γ-OuMv hardness in the light model (LOWER.md Theorems 1, 2, Corollary)

Deterministic case. Definitions: `InferDefs.lean`; the pieces: `InferRun.lean` (correctness and
exact cost of the assembled algorithm), `InferAsym.lean` (real inequalities).

* `l1_exps`, `l2_exps`: the exponent conditions of `comp_le` at `γ = l1Gamma a b`,
  `ε = δ/α` (L1) and `γ = l2Gamma a b`, `ε = δ/(1−2ρ)` (L2). (LOWER.md uses the saving
  `δ'/2` with `δ' = δ/(α+β)` (L1), `δ/(1−ρ)` (L2); any positive saving serves.)
* `asm_fast`: generic: size bounds of the family ⇒ the assembled algorithm is `OuMvFast` at
  threshold `λ = 2`.
* `l1_reduction`, `l2_reduction`: correct structure, polynomial preprocessing, amortised
  `cU·N^a` / `cU·N^b`, `2a+b < 1` (resp. `a+2b < 1`) ⇒ a correct and fast γ-OuMv algorithm.
* `l1_lower`, `l2_lower`, `l1_lower_eta`, `l2_lower_eta`: the inference, from the hypothesis
  `OuMvHard 𝒜 γ 2` for every `γ > 0` and a class `𝒜` that contains the assembled algorithm.
* `not_hard_all`: the hypothesis over *all* algorithms (declared costs) is false; more classes for
  which it is false, and what `𝒜` contributes, in `InferClass.lean`.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-! ### Exponents -/

/-- L1's exponent conditions (S0, S6), with `ε = δ/α`. -/
theorem l1_exps (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 2 * a + b < 1) :
    let ε := ((1 - 2 * a - b) / 4) / (a + (1 - 2 * a - b) / 4)
    0 < l1Gamma a b ∧ 0 < ε ∧
      (1 + 1 * a) + l1Gamma a b * (2 * a) ≤ 1 + l1Gamma a b * (1 - ε) ∧
      1 * b + l1Gamma a b * (1 + 2 * b) ≤ 1 + l1Gamma a b * (1 - ε) ∧
      l1Gamma a b ≤ 1 + l1Gamma a b * (1 - ε) ∧ 0 ≤ 1 - ε := by
  intro ε
  set δ := (1 - 2 * a - b) / 4 with hδd
  set α := a + δ with hαd
  set β := 1 - 2 * α with hβd
  have hγd : l1Gamma a b = α / β := rfl
  rw [hγd]
  set γ := α / β
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hα : 0 < α := by rw [hαd]; linarith
  have hβ : 0 < β := by rw [hβd, hαd, hδd]; linarith
  have e1 : γ * β = α := div_mul_cancel₀ α hβ.ne'
  have e2 : γ * ε * β = δ := by
    change α / β * (δ / α) * β = δ
    field_simp
  have hγ : 0 < γ := div_pos hα hβ
  have hε : 0 < ε := div_pos hδ hα
  have hεle : ε ≤ 1 := by
    change δ / α ≤ 1
    rw [div_le_one hα, hαd]; linarith
  have h' : (1 + γ * (1 - ε)) * β = β + γ * β - γ * ε * β := by ring
  refine ⟨hγ, hε, ?_, ?_, ?_, by linarith⟩
  · refine le_of_mul_le_mul_right ?_ hβ
    have : ((1 + 1 * a) + γ * (2 * a)) * β = β + a * β + 2 * a * (γ * β) := by ring
    rw [this, h', e1, e2, hβd, hαd]; linarith
  · refine le_of_mul_le_mul_right ?_ hβ
    have : (1 * b + γ * (1 + 2 * b)) * β = b * β + (γ * β) + 2 * b * (γ * β) := by ring
    rw [this, h', e1, e2]
    have h2 : β + 2 * α = 1 := by rw [hβd]; ring
    have h3 : β = b + 2 * δ := by rw [hβd, hαd, hδd]; ring
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hβ
    rw [h', e1, e2]
    have h3 : β = b + 2 * δ := by rw [hβd, hαd, hδd]; ring
    nlinarith

/-- L2's exponent conditions (§3.1), with `ε = δ/(1−2ρ)`. -/
theorem l2_exps (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + 2 * b < 1) :
    let ε := ((1 - a - 2 * b) / 4) / (1 - 2 * (b + (1 - a - 2 * b) / 4))
    0 < l2Gamma a b ∧ 0 < ε ∧
      (1 + 2 * a) + l2Gamma a b * (1 * a) ≤ 1 + l2Gamma a b * (1 - ε) ∧
      2 * b + l2Gamma a b * (1 + 1 * b) ≤ 1 + l2Gamma a b * (1 - ε) ∧
      l2Gamma a b ≤ 1 + l2Gamma a b * (1 - ε) ∧ 0 ≤ 1 - ε := by
  intro ε
  set δ := (1 - a - 2 * b) / 4 with hδd
  set ρ := b + δ with hρd
  set σ := 1 - 2 * ρ with hσd
  have hγd : l2Gamma a b = σ / ρ := rfl
  rw [hγd]
  set γ := σ / ρ
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hρ : 0 < ρ := by rw [hρd]; linarith
  have hσe : σ = a + 2 * δ := by rw [hσd, hρd, hδd]; ring
  have hσ : 0 < σ := by rw [hσd, hρd, hδd]; linarith
  have e1 : γ * ρ = σ := div_mul_cancel₀ σ hρ.ne'
  have e2 : γ * ε * ρ = δ := by
    change σ / ρ * (δ / σ) * ρ = δ
    field_simp
  have hγ : 0 < γ := div_pos hσ hρ
  have hε : 0 < ε := div_pos hδ hσ
  have hεle : ε ≤ 1 := by
    change δ / σ ≤ 1
    rw [div_le_one hσ, hσe]; linarith
  have h' : (1 + γ * (1 - ε)) * ρ = ρ + γ * ρ - γ * ε * ρ := by ring
  have h2 : 2 * ρ + σ = 1 := by rw [hσd]; ring
  refine ⟨hγ, hε, ?_, ?_, ?_, by linarith⟩
  · refine le_of_mul_le_mul_right ?_ hρ
    have : ((1 + 2 * a) + γ * (1 * a)) * ρ = ρ + 2 * a * ρ + a * (γ * ρ) := by ring
    rw [this, h', e1, e2]
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hρ
    have : (2 * b + γ * (1 + 1 * b)) * ρ = 2 * b * ρ + (γ * ρ) + b * (γ * ρ) := by ring
    rw [this, h', e1, e2]
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hρ
    rw [h', e1, e2]
    nlinarith

/-! ### The assembled algorithm is fast -/

/-- **Generic speed.** If the family's initial array has length `N ≤ Kn·R^p·C^q` and
`N ≤ Kn·(RC)²` (for `R, C ≥ 1`), its toggle positions are in range, and the exponent conditions
hold, then the assembled algorithm is `OuMvFast` at threshold `λ = 2`. -/
theorem asm_fast (fam : GFam) (kb : ℕ) (D : RLStruct) {γ ε cP KP cU a b Kn p q : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hcP : 0 ≤ cP) (hKP : 0 ≤ KP) (hcU : 0 ≤ cU) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hKn : 0 ≤ Kn) (hq : 0 ≤ q)
    (h1 : (1 + p * a) + γ * (q * a) ≤ 1 + γ * (1 - ε))
    (h2 : p * b + γ * (1 + q * b) ≤ 1 + γ * (1 - ε))
    (h3 : γ ≤ 1 + γ * (1 - ε)) (h4 : 0 ≤ 1 - ε)
    (hsize : ∀ R C M, 1 ≤ R → 1 ≤ C →
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) ^ p * (C : ℝ) ^ q) ∧
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) * C) ^ 2)
    (hG : ∀ R C M, 1 ≤ R → ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length)
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) :
    OuMvFast (asm fam kb D) γ 2 := by
  set Kpre := KP * (Kn + 1) ^ cP + (kb : ℝ) * (Kn + 3)
  set Kcomp := 2 ^ (1 - ε) * ((Kn + 1) * cU * (Kn ^ a + Kn ^ b) + 3 * (kb : ℝ))
  have hKpre : 0 ≤ Kpre := by positivity
  have hKcomp : 0 ≤ Kcomp := by positivity
  refine ⟨2 * cP + 2, Kpre + Kcomp, ε, hε, ?_⟩
  rintro n2 n3 M ps ⟨h2', hthr, hlen⟩
  obtain ⟨hC1, hCR, hRC⟩ := dimN1_bounds hγ.le h2'
  set C := dimN1 γ n2
  have hRr : (1 : ℝ) ≤ n2 := by exact_mod_cast h2'
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  obtain ⟨hs1, hs2⟩ := hsize n2 C M h2' hC1
  set N := (fam.init n2 C M).length
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hn3 : ((n2 : ℝ) * C) ^ 2 ≤ n3 := by
    rw [← Real.rpow_two, mul_comm]; exact hthr
  have hNn : (N : ℝ) ≤ Kn * n3 := hs2.trans (mul_le_mul_of_nonneg_left hn3 hKn)
  constructor
  · -- preprocessing
    rw [asm_pre_cost, Nat.cast_add, Nat.cast_mul]
    have hb1 := hpre (fam.init n2 C M)
    have hP := pre_le (cP := cP) (KP := KP) (kb := (kb : ℝ)) hRr hCr hN0 hs2 hKn hKP hcP
      (Nat.cast_nonneg kb)
    have hX : (1 : ℝ) ≤ (C : ℝ) * n2 + 1 := by nlinarith
    have hXc : 0 ≤ ((C : ℝ) * n2 + 1) ^ (2 * cP + 2) := Real.rpow_nonneg (by linarith) _
    rw [mul_comm (n2 : ℝ) C] at hP
    push_cast
    calc ((D.build (fam.init n2 C M)).2 : ℝ) + kb * ((N : ℝ) + n2 + C + 1)
        ≤ KP * ((N : ℝ) + 1) ^ cP + kb * ((N : ℝ) + n2 + C + 1) := by linarith
      _ ≤ Kpre * ((C : ℝ) * n2 + 1) ^ (2 * cP + 2) := hP
      _ ≤ (Kpre + Kcomp) * ((C : ℝ) * n2 + 1) ^ (2 * cP + 2) := by nlinarith
  · -- computation
    have hU0 : 0 ≤ cU * (N : ℝ) ^ a := mul_nonneg hcU (Real.rpow_nonneg hN0 _)
    have hQ0 : 0 ≤ cU * (N : ℝ) ^ b := mul_nonneg hcU (Real.rpow_nonneg hN0 _)
    have hne : fam.init n2 C M ≠ [] := by
      intro h0; have := hG n2 C M h2' 0 h2'; rw [h0] at this; exact absurd this (by simp)
    have hrun := asm_run_cost_le fam kb D _ _ hT n2 C n3 M (hG n2 C M h2') hU0 hQ0 hne ps hlen
    have hc := comp_le (kb := (kb : ℝ)) (n3 := (n3 : ℝ)) hRr hCr hCR hRC hN0 hNn hs1 hKn
      (Nat.cast_nonneg _) ha hb hcU (Nat.cast_nonneg _) hq h1 h2 h3 h4 hγ.le
    have hT0 : 0 ≤ (C : ℝ) ^ (1 - ε) * n2 * n3 := by positivity
    calc (((asm fam kb D).run C n2 n3 M ps).2 : ℝ)
        ≤ Kcomp * (C : ℝ) ^ (1 - ε) * n2 * n3 := by
          refine hrun.trans (le_of_eq_of_le ?_ hc)
          ring
      _ ≤ (Kpre + Kcomp) * (C : ℝ) ^ (1 - ε) * n2 * n3 := by nlinarith

/-! ### The constants of a structure -/

theorem preBound_nonneg (D : RLStruct) {cP KP : ℝ} (h : D.PreBound cP KP) : 0 ≤ KP := by
  have := h []
  simp only [List.length_nil, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

theorem preBound_max (D : RLStruct) {cP KP : ℝ} (h : D.PreBound cP KP) :
    D.PreBound (max cP 0) KP := by
  intro a
  have hK := preBound_nonneg D h
  refine (h a).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg a.length : (0:ℝ) ≤ _)])
    (le_max_left _ _)

theorem amort_nonneg (D : RLStruct) {cU a b : ℝ}
    (h : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) : 0 ≤ cU := by
  have := h [0] [Op.query 0 0] (by simp) (by
    intro o ho p y hpy; rw [List.mem_singleton] at ho; subst ho; cases hpy)
  simp only [numAssign, numQuery, List.length_singleton, Nat.cast_one, Real.one_rpow] at this
  norm_num at this
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((D.exec (D.build [0]).1 [Op.query 0 0]).2.2 : ℝ))]

/-! ### L1 and L2 -/

/-- **L1, the reduction** (LOWER.md Theorem 1, deterministic): a correct structure with
polynomial preprocessing and amortised update `cU·N^a`, query `cU·N^b`, `2a + b < 1`, gives,
through the GJ gadget, a correct γ-OuMv algorithm for `γ = l1Gamma a b > 0` with polynomial
preprocessing and computation `K·n1^{1−ε}·n2·n3` on every instance with `n3 ≥ (n1n2)²`. -/
theorem l1_reduction (kb : ℕ) (D : RLStruct) (hD : D.Correct) {cP KP cU a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1) :
    0 < l1Gamma a b ∧ OuMvCorrect (asmL1 kb D) (l1Gamma a b) 2 ∧
      OuMvFast (asmL1 kb D) (l1Gamma a b) 2 := by
  obtain ⟨hγ, hε, h1, h2, h3, h4⟩ := l1_exps a b ha hb hab
  refine ⟨hγ, ?_, ?_⟩
  · rintro n2 n3 M ps ⟨h2', -, -⟩
    exact asm_correct gjFam kb D hD n2 (dimN1 (l1Gamma a b) n2) n3 M
      (gjGadget n2 _ M (by omega)) rfl rfl ps
  · refine asm_fast gjFam kb D (Kn := 14) (p := 1) (q := 2) hγ hε (le_max_right cP 0)
      (preBound_nonneg D hpre) (amort_nonneg D hT) ha hb (by norm_num) (by norm_num)
      h1 h2 h3 h4 ?_ ?_ (preBound_max D hpre) hT
    · intro R C M hR hC
      have hl := l1_size R C M (fun _ => false)
      simp only [gjArr, List.length_map] at hl
      have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have hl' : 2 * ((gjFam.init R C M).length : ℝ) ≤
          4 * C + 4 * R + 9 * (R * (C * (C + 1))) + 2 * (R * C) := by exact_mod_cast hl
      rw [Real.rpow_one, Real.rpow_two]
      have hRC : (1 : ℝ) ≤ R * C := by nlinarith
      have e1 : (C : ℝ) ≤ R * C ^ 2 := by nlinarith
      have e2 : (R : ℝ) ≤ R * C ^ 2 := by nlinarith
      have e3 : (R : ℝ) * C ≤ R * C ^ 2 := by nlinarith
      have e4 : (R : ℝ) * C ^ 2 ≤ (R * C) ^ 2 := by nlinarith
      constructor <;> nlinarith
    · intro R C M hR i hi
      simpa [gjFam, gjData, gjArr] using gj_tpos_lt R C (3 * C + 3) M (fun _ => false) i hi

/-- **L2, the reduction** (LOWER.md Theorem 2, deterministic), through the band gadget. -/
theorem l2_reduction (kb : ℕ) (D : RLStruct) (hD : D.Correct) {cP KP cU a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b < 1) :
    0 < l2Gamma a b ∧ OuMvCorrect (asmL2 kb D) (l2Gamma a b) 2 ∧
      OuMvFast (asmL2 kb D) (l2Gamma a b) 2 := by
  obtain ⟨hγ, hε, h1, h2, h3, h4⟩ := l2_exps a b ha hb hab
  refine ⟨hγ, ?_, ?_⟩
  · rintro n2 n3 M ps ⟨h2', -, -⟩
    exact asm_correct bandFam kb D hD n2 (dimN1 (l2Gamma a b) n2) n3 M
      (bandGadget n2 _ M (by omega)) rfl rfl ps
  · refine asm_fast bandFam kb D (Kn := 10) (p := 2) (q := 1) hγ hε (le_max_right cP 0)
      (preBound_nonneg D hpre) (amort_nonneg D hT) ha hb (by norm_num) (by norm_num)
      h1 h2 h3 h4 ?_ ?_ (preBound_max D hpre) hT
    · intro R C M hR hC
      have hl := l2_size_band R C M (fun _ => false)
      simp only [bandArr, List.length_map] at hl
      have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have hl' : ((bandFam.init R C M).length : ℝ) ≤ C * R * (3 * R + 4) + 3 * R := by
        exact_mod_cast hl
      rw [Real.rpow_one, Real.rpow_two]
      have hRC : (1 : ℝ) ≤ R * C := by nlinarith
      have e1 : (C : ℝ) * R ≤ R ^ 2 * C := by nlinarith
      have e2 : (R : ℝ) ≤ R ^ 2 * C := by nlinarith
      have e4 : (R : ℝ) ^ 2 * C ≤ (R * C) ^ 2 := by nlinarith
      constructor <;> nlinarith
    · intro R C M hR i hi
      simpa [bandFam, bandData, bandArr] using
        band_tpos_lt R C (3 * R + 1) (bandLb C M) (bandRb C M) (fun _ => false) i hi

/-- **L1** (LOWER.md Corollary, deterministic case): if no algorithm of the class `𝒜` is a
correct and fast γ-OuMv algorithm above the threshold `n3 ≥ (n1n2)²`, for any `γ > 0`, and `𝒜`
contains the algorithm assembled from `D`, then a correct structure `D` with polynomial
preprocessing and amortised update `cU·N^a`, query `cU·N^b` has `2a + b ≥ 1`. -/
theorem l1_lower (𝒜 : OuMvAlg → Prop) (kb : ℕ) (D : RLStruct) (hA : 𝒜 (asmL1 kb D))
    (hH : ∀ γ, 0 < γ → OuMvHard 𝒜 γ 2) (hD : D.Correct) {cP KP cU a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b := by
  by_contra h
  obtain ⟨hγ, hc, hf⟩ := l1_reduction kb D hD hpre hT ha hb (lt_of_not_ge h)
  exact hH _ hγ _ hA ⟨hc, hf⟩

/-- **L2** (LOWER.md Corollary, deterministic case): the same with `a + 2b ≥ 1`. -/
theorem l2_lower (𝒜 : OuMvAlg → Prop) (kb : ℕ) (D : RLStruct) (hA : 𝒜 (asmL2 kb D))
    (hH : ∀ γ, 0 < γ → OuMvHard 𝒜 γ 2) (hD : D.Correct) {cP KP cU a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b := by
  by_contra h
  obtain ⟨hγ, hc, hf⟩ := l2_reduction kb D hD hpre hT ha hb (lt_of_not_ge h)
  exact hH _ hγ _ hA ⟨hc, hf⟩

/-- **L1 with `o(1)` exponents** (S8): update `N^{a+o(1)}`, query `N^{b+o(1)}`, i.e. for every
`η > 0` some constant `cU` with amortised bounds `cU·N^{a+η}`, `cU·N^{b+η}`. -/
theorem l1_lower_eta (𝒜 : OuMvAlg → Prop) (kb : ℕ) (D : RLStruct) (hA : 𝒜 (asmL1 kb D))
    (hH : ∀ γ, 0 < γ → OuMvHard 𝒜 γ 2) (hD : D.Correct) {cP KP a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : ∀ η : ℝ, 0 < η → ∃ cU : ℝ,
      D.AmortBound (fun N => cU * (N : ℝ) ^ (a + η)) (fun N => cU * (N : ℝ) ^ (b + η)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b := by
  by_contra h
  have hη : 0 < (1 - 2 * a - b) / 6 := by linarith
  obtain ⟨cU, hcU⟩ := hT _ hη
  have := l1_lower 𝒜 kb D hA hH hD hpre hcU (by linarith) (by linarith)
  linarith

/-- **L2 with `o(1)` exponents** (S8). -/
theorem l2_lower_eta (𝒜 : OuMvAlg → Prop) (kb : ℕ) (D : RLStruct) (hA : 𝒜 (asmL2 kb D))
    (hH : ∀ γ, 0 < γ → OuMvHard 𝒜 γ 2) (hD : D.Correct) {cP KP a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : ∀ η : ℝ, 0 < η → ∃ cU : ℝ,
      D.AmortBound (fun N => cU * (N : ℝ) ^ (a + η)) (fun N => cU * (N : ℝ) ^ (b + η)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b := by
  by_contra h
  have hη : 0 < (1 - a - 2 * b) / 6 := by linarith
  obtain ⟨cU, hcU⟩ := hT _ hη
  have := l2_lower 𝒜 kb D hA hH hD hpre hcU (by linarith) (by linarith)
  linarith

/-! ### The class matters -/

/-- Computes `uᵀMv` directly and declares cost 0. -/
def zeroAlg : OuMvAlg where
  State := ℕ × ℕ × (ℕ → ℕ → Bool)
  pre n1 n2 _ M := ((n1, n2, M), 0)
  step s u v := ((uMv s.1 s.2.1 s.2.2 u v, s), 0)

theorem zeroAlg_runFrom (n1 n2 : ℕ) (M : ℕ → ℕ → Bool) (ps : List Pair) :
    zeroAlg.runFrom (n1, n2, M) ps = (ps.map (fun p => uMv n1 n2 M p.1 p.2), 0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [OuMvAlg.runFrom, List.map_cons]
    change (_ :: (zeroAlg.runFrom (n1, n2, M) ps).1, 0 + (zeroAlg.runFrom (n1, n2, M) ps).2) = _
    rw [ih]
    rfl

/-- **The hypothesis over all algorithms is false**: costs are declared, so `OuMvHard` is only
meaningful for a class `𝒜` of algorithms whose declared costs are honest (LOWER.md §6 item 3). -/
theorem not_hard_all (γ lam : ℝ) : ¬ OuMvHard (fun _ => True) γ lam := by
  intro h
  refine h zeroAlg trivial ⟨?_, ?_⟩
  · intro n2 n3 M ps _
    exact congrArg Prod.fst (zeroAlg_runFrom _ _ M ps)
  · refine ⟨0, 0, 1, one_pos, fun n2 n3 M ps _ => ⟨?_, ?_⟩⟩
    · change ((0 : ℕ) : ℝ) ≤ _; simp
    · change ((zeroAlg.runFrom (dimN1 γ n2, n2, M) ps).2 : ℝ) ≤ _
      rw [zeroAlg_runFrom]; simp

end RangeLIS.Lower.Infer
