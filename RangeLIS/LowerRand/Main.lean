import RangeLIS.LowerRand.Asm

/-!
# The randomised lower bound (thm:lower-rand): final statements

Trusted surface: the statements of `LR1_reduction`, `LR2_reduction`, `LR1`, `LR2` (definitions in
`LowerRand/Defs.lean`). `romv_reduction` is the gadget-generic version.

Paper deviations and the probability model: see `LowerRand/HANDOFF.md`. In the proof every run
and every block reuse the coins drawn once per copy (the paper draws fresh coins); the union
bound over the at most `n1·P` queries of the ideal execution needs no independence
(`Couple.lean`, `couple_bound`).
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-- **Generic reduction**: any gadget family with the size bounds of `asm_fast`. -/
theorem romv_reduction (fam : GFam) (kb kc : ℕ) (D : RRLStruct) (hD : D.RCorrect)
    {cP KP cU a b γ ε Kn p q : ℝ} (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γ) (hε : 0 < ε) (hKn : 0 ≤ Kn) (hKn14 : Kn ≤ 14)
    (hq : 0 ≤ q)
    (h1 : (1 + p * a) + γ * (q * a) ≤ 1 + γ * (1 - ε))
    (h2 : p * b + γ * (1 + q * b) ≤ 1 + γ * (1 - ε))
    (h3 : γ ≤ 1 + γ * (1 - ε)) (h4 : 0 ≤ 1 - ε)
    (hsize : ∀ R C M, 1 ≤ R → 1 ≤ C →
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) ^ p * (C : ℝ) ^ q) ∧
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) * C) ^ 2)
    (hgad : ∀ R C M, 0 < R → ∃ G : Gadget C R M, G.toGadgetData = fam.data R C M ∧
      (fam.init R C M).map some = G.arr (fun _ => false)) :
    ∃ θ : ℝ, 0 < θ ∧ ROMvCorrect (romvChain fam kb kc 14 D γ θ cP KP cU a b) ∧
      ∃ ε' : ℝ, 0 < ε' ∧ ROMvFast ε' (romvChain fam kb kc 14 D γ θ cP KP cU a b) := by
  have hcU := ramort_nonneg D hcost
  have hKP := rpre_nonneg D hpre
  set cP' := max cP 0 with hcP'
  have hcP0 : 0 ≤ cP' := le_max_right _ _
  set c' := 2 * cP' + 2 with hc'
  have hc1 : 1 ≤ c' := by linarith
  set θ : ℝ := 1 / (4 * (1 + γ) * max c' 2) with hθdef
  have hm : (2 : ℝ) ≤ max c' 2 := le_max_right _ _
  have hθ : 0 < θ := by rw [hθdef]; have : (0 : ℝ) < max c' 2 := by linarith
                        positivity
  have hθκ : (1 + γ) * θ * 2 ≤ 1 := by
    rw [hθdef]
    have h0 : (0 : ℝ) < 4 * (1 + γ) * max c' 2 := by positivity
    rw [show (1 + γ) * (1 / (4 * (1 + γ) * max c' 2)) * 2 = (2 * (1 + γ)) / (4 * (1 + γ) * max c' 2)
      by ring, div_le_one h0]
    nlinarith
  -- facts at dimension `n`
  have facts : ∀ n : ℕ, 1 ≤ n →
      1 ≤ chainK2 θ n ∧ 1 ≤ dimN1 γ (chainK2 θ n) ∧
      (dimN1 γ (chainK2 θ n) : ℝ) ≤ (chainK2 θ n : ℝ) ^ γ ∧
      (chainK2 θ n : ℝ) ^ γ ≤ 2 * (dimN1 γ (chainK2 θ n) : ℝ) ∧
      ((chainK2 θ n : ℝ) * dimN1 γ (chainK2 θ n)) ^ 2 ≤ n ∧ dimN1 γ (chainK2 θ n) ≤ n := by
    intro n hn
    obtain ⟨a1, -, -, b1, b2, b3⟩ := chain_sizes hγ.le hθ.le hn
    have hi := chain_inst hγ two_pos hθ hθκ hn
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
    refine romv_correct_at fam kb kc 14 D hD hpre hcost hcU hgad n hn b1 a1 hk1n ?_ M vs hvs
    intro Mb
    have h := (hsize _ _ Mb a1 b1).2
    have h' : ((fam.init (chainK2 θ n) (dimN1 γ (chainK2 θ n)) Mb).length : ℝ) ≤
        14 * ((dimN1 γ (chainK2 θ n) : ℝ) * chainK2 θ n) ^ 2 := by
      rw [mul_comm (dimN1 γ (chainK2 θ n) : ℝ)]
      exact h.trans (mul_le_mul_of_nonneg_right hKn14 (by positivity))
    exact_mod_cast h'
  · -- cost on every execution
    set ε1 := θ * min γ 1 * ε with hε1
    have hε1p : 0 < ε1 := by rw [hε1]; have := lt_min hγ one_pos; positivity
    set K' := 24 * (kPre Kn KP cP' kb + kComp Kn cU a b ε kb) with hK'
    have hKpre : 0 ≤ kPre Kn KP cP' kb := by unfold kPre; positivity
    have hKcomp : 0 ≤ kComp Kn cU a b ε kb := by unfold kComp; positivity
    have hK0 : 0 ≤ K' := by positivity
    have hcore0 : 0 ≤ coreK kc γ c' K' ε := by unfold coreK; positivity
    refine ⟨ε1 / 2, by positivity, 72 * (96 + 8 / (ε1 / 2)) * coreK kc γ c' K' ε, ?_⟩
    intro n M vs ω hn hvs
    obtain ⟨a1, b1, b2, b3, hi, hk1n⟩ := facts n hn
    set k1 := dimN1 γ (chainK2 θ n)
    set k2 := chainK2 θ n
    set k := 2 * copiesHalf n
    have hL : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by simp only [k, copiesHalf]; omega
      exact_mod_cast this
    set T0 := 24 * (kComp Kn cU a b ε kb * (k1 : ℝ) ^ (1 - ε) * k2 * n)
    set Kp0 := 24 * (kPre Kn KP cP' kb * ((k1 : ℝ) * k2 + 1) ^ (2 * cP' + 2))
    have hT := fun Mb ps hps => run_bound fam kb D (horizon 14 γ θ n) k ω (cP := cP) (KP := KP)
      hcU ha hb hKn hq hγ.le h1 h2 h3 h4 hsize n k1 k2 b1 a1 b2 b3 hi Mb ps hps
    have hP := fun Mb => pre_bound fam kb D (horizon 14 γ θ n) k ω (cU := cU) (a := a) (b := b)
      (le_max_left cP 0) hcP0 hpre hKn (fun R C M hR hC => (hsize R C M hR hC).2) n k1 k2 b1 a1 Mb
    have hcost' := chainAlg_cost kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ)
      (asmR fam kb D (horizon 14 γ θ n) k ω (budPre cP KP) (budRun cU a b n)) n hn
      ((k : ℝ) * T0) ((k : ℝ) * Kp0) hT hP M vs hvs
    refine hcost'.trans ?_
    have hT0 : 0 ≤ T0 := by positivity
    have hX : 0 ≤ (k1 : ℝ) ^ (1 - ε) * k2 * n := by positivity
    have hY : 0 ≤ ((k1 : ℝ) * k2 + 1) ^ (2 * cP' + 2) := by positivity
    have hTle : T0 ≤ K' * (k1 : ℝ) ^ (1 - ε) * k2 * n := by
      have : T0 = 24 * kComp Kn cU a b ε kb * ((k1 : ℝ) ^ (1 - ε) * k2 * n) := by ring
      rw [this, show K' * (k1 : ℝ) ^ (1 - ε) * k2 * n = K' * ((k1 : ℝ) ^ (1 - ε) * k2 * n) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hX
    have hKple : Kp0 ≤ K' * ((k1 : ℝ) * k2 + 1) ^ c' := by
      have : Kp0 = 24 * kPre Kn KP cP' kb * ((k1 : ℝ) * k2 + 1) ^ (2 * cP' + 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hY
    have hcore := chain_core kc hγ hc1 hK0 hε (by linarith) rfl rfl n hn T0 Kp0 hT0 hTle hKple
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
      _ ≤ (k : ℝ) * (coreK kc γ c' K' ε * (n : ℝ) ^ (3 - ε1)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ ≤ (72 * (96 + 8 / (ε1 / 2)) * (n : ℝ) ^ (ε1 / 2)) * (coreK kc γ c' K' ε * (n : ℝ) ^ (3 - ε1)) :=
          mul_le_mul_of_nonneg_right (by rw [hk]; exact hcop) (by positivity)
      _ = 72 * (96 + 8 / (ε1 / 2)) * coreK kc γ c' K' ε * (n : ℝ) ^ (3 - ε1 / 2) := by
          rw [← hpw]; ring

/-- **thm:lower-rand, case `2a + b < 1`** (unconditional reduction): from a randomised
structure (fixed-sequence hypotheses in expectation / per query), a randomised OMv algorithm
with error at most `1/3` on every input and total cost `O(n^{3−ε})` on every execution. -/
theorem LR1_reduction (kb kc : ℕ) (D : RRLStruct) (hD : D.RCorrect) (cP KP cU a b : ℝ)
    (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ROMvCorrect (romvL1 kb kc D θ cP KP cU a b) ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (romvL1 kb kc D θ cP KP cU a b) := by
  obtain ⟨hγ, hε, h1, h2, h3, h4⟩ := l1_exps a b ha hb hab
  refine romv_reduction gjFam kb kc D hD (Kn := 14) (p := 1) (q := 2) hpre hcost ha hb hγ hε
    (by norm_num) le_rfl (by norm_num) h1 h2 h3 h4 ?_
    (fun R C M hR => ⟨gjGadget R C M hR, rfl, rfl⟩)
  intro R C M hR hC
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

/-- **thm:lower-rand, case `a + 2b < 1`** (unconditional reduction), through the band gadget. -/
theorem LR2_reduction (kb kc : ℕ) (D : RRLStruct) (hD : D.RCorrect) (cP KP cU a b : ℝ)
    (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ROMvCorrect (romvL2 kb kc D θ cP KP cU a b) ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (romvL2 kb kc D θ cP KP cU a b) := by
  obtain ⟨hγ, hε, h1, h2, h3, h4⟩ := l2_exps a b ha hb hab
  refine romv_reduction bandFam kb kc D hD (Kn := 10) (p := 2) (q := 1) hpre hcost ha hb hγ hε
    (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4 ?_
    (fun R C M hR => ⟨bandGadget R C M hR, rfl, rfl⟩)
  intro R C M hR hC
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

/-- **thm:lower-rand, `2a + b ≥ 1`**, under the OMv conjecture for randomised algorithms of a
class `𝒜'` that contains the assembled algorithms. -/
theorem LR1 (𝒜' : ROMvAlg → Prop) (kb kc : ℕ) (D : RRLStruct) (a b : ℝ)
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrect) (cP KP cU : ℝ)
    (hclass : ∀ θ : ℝ, 𝒜' (romvL1 kb kc D θ cP KP cU a b))
    (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b := by
  by_contra h
  obtain ⟨θ, -, hC, ε, hε, hF⟩ :=
    LR1_reduction kb kc D hD cP KP cU a b hpre hcost ha hb (by linarith)
  exact hOMv ε hε _ (hclass θ) ⟨hC, hF⟩

/-- **thm:lower-rand, `a + 2b ≥ 1`**, under the OMv conjecture for randomised algorithms. -/
theorem LR2 (𝒜' : ROMvAlg → Prop) (kb kc : ℕ) (D : RRLStruct) (a b : ℝ)
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrect) (cP KP cU : ℝ)
    (hclass : ∀ θ : ℝ, 𝒜' (romvL2 kb kc D θ cP KP cU a b))
    (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b := by
  by_contra h
  obtain ⟨θ, -, hC, ε, hε, hF⟩ :=
    LR2_reduction kb kc D hD cP KP cU a b hpre hcost ha hb (by linarith)
  exact hOMv ε hε _ (hclass θ) ⟨hC, hF⟩

end RangeLIS.Lower.Rand
