import RangeLIS.Lower.InferMain
import RangeLIS.Lower.Chain

/-!
# L2, final theorem: `a + 2 * b ≥ 1` for deterministic exact range LIS under point assignments, from OMv

**OMv:** preprocess a Boolean `n × n` matrix `M`; then, for `n` vectors `v` given one at a time, output `Mv` before the
next vector. **γ-OuMv:** preprocess a Boolean `n₁ × n₂` matrix `M`, `n₁ = ⌊n₂^γ⌋`; then, for `n₃` pairs of vectors
`(u, v)` given one at a time, output `uᵀMv` before the next pair.

`L2_reduction` is unconditional; all its hypotheses are about the structure `D`. If `D` is correct, has
polynomial preprocessing, and `t_u` assignments and `t_q` queries on an array of length `N` cost at most
`(N + t_u)·cU·N^a + (N + t_q)·cU·N^b` in total, with `a, b ≥ 0` and `a + 2 * b < 1`, then for some `θ > 0` the OMv
algorithm `omvChain kc γ θ (asmL2 kb D)`, `γ = l2Gamma a b`, is correct and takes at most `K·n^(3−ε)` steps in all
(preprocessing and the `n` vectors) for some `ε > 0`, for every `n ≥ 1`. It is built in two explicit steps:
`asmL2 kb D` solves γ-OuMv on every instance with `n₃ ≥ (n₁n₂)²` (`LOWER.md` §3.1; `RangeLIS/Lower/InferDefs.lean`), and
`omvChain` makes an OMv algorithm of any such algorithm (HKNS15's chain, their Lemmas 2.10 and 2.11, with the
OMv matrix cut directly into blocks: `RangeLIS/Lower/ChainDefs.lean`). `L2` is its contrapositive.

**Assumed in `L2`:** the OMv conjecture for a class `𝒜'` of OMv algorithms (`OMvConj 𝒜'`: no algorithm of `𝒜'` is
correct with total time `O(n^(3−ε))`, `ε > 0`), and that `𝒜'` contains `omvChain kc (l2Gamma a b) θ (asmL2 kb D)` for
every `θ`. For a class of algorithms whose declared costs are honest running times this is the OMv conjecture of
Henzinger, Krinninger, Nanongkai and Saranurak (2015), for deterministic algorithms. For the class of all
algorithms with declared costs it is false, and `L2` then says nothing.
**Costs are declared** by `D` and by the two steps: no machine model, so whether `asmL2` and `omvChain` charge
honestly has to be read (their charges are listed in the headers of `InferDefs.lean` and `ChainDefs.lean`). `kb`
and `kc` are the charges per unit of their own bookkeeping; `0` is allowed, so a class with honest costs contains
the composite only for `kb` and `kc` large enough. `D` is deterministic and must handle arbitrary integers;
randomised structures and algorithms are not covered.
-/

namespace RangeLIS.Headline

open RangeLIS.Lower.Infer

theorem L2_reduction (kb kc : ℕ) (D : RLStruct) (hD : D.Correct) (cP KP cU a b : ℝ)
    (hpre : D.PreBound cP KP)
    (hcost : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b < 1) :
    ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kc (l2Gamma a b) θ (asmL2 kb D)) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (omvChain kc (l2Gamma a b) θ (asmL2 kb D)) := by
  obtain ⟨hγ, hc, hf⟩ := l2_reduction kb D hD hpre hcost ha hb hab
  exact hkns15_chain kc hγ two_pos _ hc hf

theorem L2 (𝒜' : OMvAlg → Prop) (kb kc : ℕ) (D : RLStruct) (a b : ℝ)
    (hclass : ∀ θ : ℝ, 𝒜' (omvChain kc (l2Gamma a b) θ (asmL2 kb D))) (hOMv : OMvConj 𝒜')
    (hD : D.Correct) (cP KP cU : ℝ) (hpre : D.PreBound cP KP)
    (hcost : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b := by
  by_contra h
  obtain ⟨θ, -, hC, ε, hε, hF⟩ := L2_reduction kb kc D hD cP KP cU a b hpre hcost ha hb (by linarith)
  exact hOMv ε hε _ (hclass θ) ⟨hC, hF⟩

end RangeLIS.Headline
