import RangeLIS.Lower.ChainFast

/-!
# HKNS15 Theorem 2.7 (deterministic, threshold reading) as a theorem about `omvChain`

Registry `lemma-hkns15-oumv-polynomial-n3`. Definitions and charges: `ChainDefs.lean`.

Proofs: `ChainRun` (runs, restore invariant, one pair), `ChainSearch` (Lemma 2.10),
`ChainLoops` (Lemma 2.11), `ChainCorrect` (block identity, `chainAlg_correct`), `ChainCost`
(amortised time at `n`, `chainAlg_cost`), `ChainAsym`, `ChainParam`, `ChainFast` (real algebra).

* `omvChain_correct`: a γ-OuMv algorithm correct above the threshold `n3 ≥ (n1n2)^κ` gives a
  correct OMv algorithm, when `(1+γ)·θ·κ ≤ 1` (every block instance is above the threshold).
* `omvChain_fast`: a γ-OuMv algorithm fast above the threshold gives, for some `θ` satisfying
  that condition, an OMv algorithm with total time `O(n^{3−ε'})`, `ε' > 0`. **No correctness
  is assumed**: the number of pairs is bounded on every run (LOWER.md T5).
* `hkns15_chain`: both.
* `chainClosed_of_class`: a pair of classes closed under the chain is `ChainClosed`.
* `hard_of_omv_chain`, `l1_lower_chain`, `l2_lower_chain`: L1 and L2 from `OMvConj 𝒜'` and
  that closure, with no `ChainClosed` hypothesis.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- **Correctness of the chain.** -/
theorem omvChain_correct (kb : ℕ) {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hθκ : (1 + γ) * θ * κ ≤ 1) (A : OuMvAlg) (hA : OuMvCorrect A γ κ) :
    OMvCorrect (omvChain kb γ θ A) :=
  omvChain_correct_aux kb hγ hκ hθ hθκ A hA

/-- **Time of the chain** (without correctness of `A`). -/
theorem omvChain_fast (kb : ℕ) {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (A : OuMvAlg)
    (hA : OuMvFast A γ κ) :
    ∃ θ : ℝ, 0 < θ ∧ (1 + γ) * θ * κ ≤ 1 ∧
      ∃ ε' : ℝ, 0 < ε' ∧ OMvFast ε' (omvChain kb γ θ A) :=
  omvChain_fast_aux kb hγ hκ A hA

/-- **HKNS15 Theorem 2.7, deterministic, threshold reading, as a construction**: a correct and
fast γ-OuMv algorithm above `n3 ≥ (n1n2)^κ` gives the correct OMv algorithm `omvChain kb γ θ A`
with total time `O(n^{3−ε'})`. -/
theorem hkns15_chain (kb : ℕ) {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (A : OuMvAlg)
    (hc : OuMvCorrect A γ κ) (hf : OuMvFast A γ κ) :
    ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kb γ θ A) ∧
      ∃ ε' : ℝ, 0 < ε' ∧ OMvFast ε' (omvChain kb γ θ A) := by
  obtain ⟨θ, hθ, hθκ, ε', hε', hF⟩ := omvChain_fast kb hγ hκ A hf
  exact ⟨θ, hθ, omvChain_correct kb hγ hκ hθ hθκ A hc, ε', hε', hF⟩

/-- A pair of classes closed under the chain satisfies `ChainClosed`. -/
theorem chainClosed_of_class (kb : ℕ) (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) {γ κ : ℝ}
    (hγ : 0 < γ) (hκ : 0 < κ) (h : ∀ A θ, 𝒜 A → 𝒜' (omvChain kb γ θ A)) :
    ChainClosed 𝒜 𝒜' γ κ := by
  intro A hA hc hf
  obtain ⟨θ, hθ, hC, ε', hε', hF⟩ := hkns15_chain kb hγ hκ A hc hf
  exact ⟨_, h A θ hA, hC, ε', hε', hF⟩

/-- OMv hardness for `𝒜'` gives γ-OuMv hardness above `(n1n2)^κ` for every class `𝒜` whose
chains lie in `𝒜'`. -/
theorem hard_of_omv_chain (kb : ℕ) (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) {γ κ : ℝ}
    (hγ : 0 < γ) (hκ : 0 < κ) (h : ∀ A θ, 𝒜 A → 𝒜' (omvChain kb γ θ A)) (hO : OMvConj 𝒜') :
    OuMvHard 𝒜 γ κ :=
  hard_of_omv 𝒜 𝒜' γ κ (chainClosed_of_class kb 𝒜 𝒜' hγ hκ h) hO

/-- **L1 from OMv** (deterministic): `2a + b ≥ 1`, assuming `OMvConj 𝒜'` and that the chains
(bookkeeping constant `kc`) of the algorithms of `𝒜` lie in `𝒜'`. -/
theorem l1_lower_chain (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) (kc : ℕ)
    (hcl : ∀ γ : ℝ, 0 < γ → ∀ A θ, 𝒜 A → 𝒜' (omvChain kc γ θ A)) (hO : OMvConj 𝒜') (kb : ℕ)
    (D : RLStruct) (hA : 𝒜 (asmL1 kb D)) (hD : D.Correct) {cP KP cU a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b :=
  l1_lower 𝒜 kb D hA (fun γ hγ => hard_of_omv_chain kc 𝒜 𝒜' hγ two_pos (hcl γ hγ) hO)
    hD hpre hT ha hb

/-- **L2 from OMv** (deterministic): `a + 2b ≥ 1`, as `l1_lower_chain`. -/
theorem l2_lower_chain (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) (kc : ℕ)
    (hcl : ∀ γ : ℝ, 0 < γ → ∀ A θ, 𝒜 A → 𝒜' (omvChain kc γ θ A)) (hO : OMvConj 𝒜') (kb : ℕ)
    (D : RLStruct) (hA : 𝒜 (asmL2 kb D)) (hD : D.Correct) {cP KP cU a b : ℝ}
    (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b :=
  l2_lower 𝒜 kb D hA (fun γ hγ => hard_of_omv_chain kc 𝒜 𝒜' hγ two_pos (hcl γ hγ) hO)
    hD hpre hT ha hb

end RangeLIS.Lower.Infer
