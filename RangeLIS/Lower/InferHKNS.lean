import RangeLIS.Lower.InferMain

/-!
# OMv in the light model, and why no link to `OuMvHard` is proved (registry `OMv`,
`lemma-hkns15-oumv-polynomial-n3`)

Added 2026-11-22 (agent `lowerinfer`), relabelled 2026-12-22 (AGENT_REVIEW32 D3). **This file proves
no step of HKNS15's chain.** Since 2026-12-23 the chain is an explicit algorithm with proved correctness and
time in `Chain.lean` (`omvChain`, `hkns15_chain`; `chainClosed_of_class` proves `ChainClosed` for every pair of
classes closed under it), the registry entry `lemma-hkns15-oumv-polynomial-n3` lists those theorems, and the
final theorems `Headline.L1`, `Headline.L2` assume `OMvConj` directly. This file keeps the model of OMv and the
reason why a class hypothesis is needed. `ChainClosed` is logically equivalent to the implication it is used
for (`chainClosed_iff`), so `hard_of_omv` is modus ponens and `l1_lower_omv`, `l2_lower_omv` add nothing
to `l1_lower`, `l2_lower`; none of these is listed in the registry. Nothing here is `sorry`ed; see "Why not a sorry'd
`OMv → OuMvHard`" below. HKNS15's chain is adaptive (finding LR1); that is harmless for the
deterministic algorithms modelled here, because `OuMvCorrect` and `OuMvFast` quantify over all pair
sequences, but randomised ones need the coupling of LOWER.md T5.

* `OMvAlg`, `OMvCorrect`, `OMvFast`: online Boolean matrix–vector multiplication (HKNS15
  Conjecture 1.1), deterministic: an `n × n` matrix, then `n` vectors online, each answered
  by the `n` bits of `Mv` before the next arrives; `OMvFast ε`: total time (preprocessing plus
  computation) `≤ K·n^{3−ε}` for every `n ≥ 1`.
* `OMvConj 𝒜'`: no algorithm of the class `𝒜'` is correct and `OMvFast ε` for any `ε > 0`.
  (Deterministic only: randomised algorithms with error 1/3 are not modelled.)
* `ChainClosed 𝒜 𝒜' γ κ`: every correct and fast γ-OuMv algorithm of `𝒜` (threshold
  `n3 ≥ (n1n2)^κ`) yields a correct and fast OMv algorithm of `𝒜'`. **This is the content of
  HKNS15's proof of Theorem 2.7 in the threshold reading** (Lemmas 2.10, 2.11, Theorem 2.2,
  Lemma 2.3; LOWER.md §4 T1–T4, `lemma-hkns15-oumv-polynomial-n3`), stated as a property of the
  pair of classes. Proved for classes closed under `omvChain` (`chainClosed_of_class`, `Chain.lean`); that the
  word-RAM classes are closed under it is by reading (its charges, `ChainDefs.lean`).
* `chainClosed_iff`: `ChainClosed 𝒜 𝒜' γ κ ↔ (OMvConj 𝒜' → OuMvHard 𝒜 γ κ)`.
* `hard_of_omv`: one direction of it.
* `l1_lower_omv`, `l2_lower_omv`: L1 and L2 with the hypothesis written in that form.
* `omv_link_needs_classes`: the bare statement "`OMvConj 𝒜' → OuMvHard 𝒜 γ κ` for all classes"
  is **false** (proved).

## Why not a sorry'd `OMv → OuMvHard`

Costs in this model are declared by the algorithms, so hardness statements are about classes
of algorithms whose declared costs are honest. A statement linking two problems, quantified
over arbitrary classes, is false (`omv_link_needs_classes`: take `𝒜'` empty and `𝒜` all
algorithms), and a `sorry` on it would let every downstream theorem prove `False`. A true
version needs the classes to be related by the HKNS15 chain, i.e. either the chain as an
explicit construction (since 2026-12-23: `omvChain`, `Chain.lean`, with declared costs) or the closure
property `ChainClosed`, which is what this file uses. With `ChainClosed` as a hypothesis the implication is
a two-line proof, so no `sorry` is needed.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- An online algorithm for OMv: preprocessing of `(n, M)`, one step per vector returning the
`n` output bits; both return their cost. -/
structure OMvAlg where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  pre : ℕ → (ℕ → ℕ → Bool) → State × ℕ
  /-- one vector: (output bits, next state) and cost -/
  step : State → (ℕ → Bool) → (List Bool × State) × ℕ

/-- Feed the vectors one by one: outputs and total computation cost. -/
def OMvAlg.runFrom (B : OMvAlg) : B.State → List (ℕ → Bool) → List (List Bool) × ℕ
  | _, [] => ([], 0)
  | s, v :: vs =>
    let r := B.step s v
    let t := B.runFrom r.1.2 vs
    (r.1.1 :: t.1, r.2 + t.2)

/-- The `n` bits of `Mv`. -/
def mv (n : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List Bool :=
  (List.range n).map (fun i => (List.range n).any (fun j => M i j && v j))

/-- Correct on every instance: `n ≥ 1`, any matrix, exactly `n` vectors. -/
def OMvCorrect (B : OMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    (B.runFrom (B.pre n M).1 vs).1 = vs.map (mv n M)

/-- Total time (preprocessing plus computation) at most `K·n^{3−ε}` on every instance. -/
def OMvFast (ε : ℝ) (B : OMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    ((B.pre n M).2 : ℝ) + ((B.runFrom (B.pre n M).1 vs).2 : ℝ) ≤ K * (n : ℝ) ^ (3 - ε)

/-- The OMv conjecture for the class `𝒜'` (deterministic algorithms). -/
def OMvConj (𝒜' : OMvAlg → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, 𝒜' B → ¬ (OMvCorrect B ∧ OMvFast ε B)

/-- The pair of classes is closed under HKNS15's chain (the proof of Theorem 2.7, threshold
reading): a correct and fast γ-OuMv algorithm of `𝒜` above `n3 ≥ (n1n2)^κ` gives a correct
OMv algorithm of `𝒜'` with total time `O(n^{3−ε})` for some `ε > 0`. -/
def ChainClosed (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) (γ κ : ℝ) : Prop :=
  ∀ A, 𝒜 A → OuMvCorrect A γ κ → OuMvFast A γ κ →
    ∃ B, 𝒜' B ∧ OMvCorrect B ∧ ∃ ε : ℝ, 0 < ε ∧ OMvFast ε B

/-- Modus ponens: `ChainClosed` is the implication `OMvConj 𝒜' → OuMvHard 𝒜 γ κ`
(`chainClosed_iff`). Not a proof of HKNS15 Theorem 2.7. -/
theorem hard_of_omv (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) (γ κ : ℝ)
    (hc : ChainClosed 𝒜 𝒜' γ κ) (hO : OMvConj 𝒜') : OuMvHard 𝒜 γ κ := by
  rintro A hA ⟨hcor, hfast⟩
  obtain ⟨B, hB, hBc, ε, hε, hBf⟩ := hc A hA hcor hfast
  exact hO ε hε B hB ⟨hBc, hBf⟩

/-- `ChainClosed` is, by propositional logic alone, the implication `hard_of_omv` concludes. -/
theorem chainClosed_iff (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop) (γ κ : ℝ) :
    ChainClosed 𝒜 𝒜' γ κ ↔ (OMvConj 𝒜' → OuMvHard 𝒜 γ κ) := by
  constructor
  · exact fun hc hO => hard_of_omv 𝒜 𝒜' γ κ hc hO
  · intro h A hA hcor hfast
    by_contra hno
    refine h ?_ A hA ⟨hcor, hfast⟩
    rintro ε hε B hB ⟨hBc, hBf⟩
    exact hno ⟨B, hB, hBc, ε, hε, hBf⟩

/-- L1 (deterministic) with `OuMvHard` replaced by `OMvConj 𝒜'` and the quoted implication
`ChainClosed` at `κ = 2` for every `γ > 0`. -/
theorem l1_lower_omv (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop)
    (hc : ∀ γ, 0 < γ → ChainClosed 𝒜 𝒜' γ 2) (hO : OMvConj 𝒜') (kb : ℕ) (D : RLStruct)
    (hA : 𝒜 (asmL1 kb D)) (hD : D.Correct) {cP KP cU a b : ℝ} (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b :=
  l1_lower 𝒜 kb D hA (fun γ hγ => hard_of_omv 𝒜 𝒜' γ 2 (hc γ hγ) hO) hD hpre hT ha hb

/-- L2 (deterministic), as `l1_lower_omv`. -/
theorem l2_lower_omv (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop)
    (hc : ∀ γ, 0 < γ → ChainClosed 𝒜 𝒜' γ 2) (hO : OMvConj 𝒜') (kb : ℕ) (D : RLStruct)
    (hA : 𝒜 (asmL2 kb D)) (hD : D.Correct) {cP KP cU a b : ℝ} (hpre : D.PreBound cP KP)
    (hT : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b :=
  l2_lower 𝒜 kb D hA (fun γ hγ => hard_of_omv 𝒜 𝒜' γ 2 (hc γ hγ) hO) hD hpre hT ha hb

/-- **The link needs related classes**: "`OMvConj 𝒜' → OuMvHard 𝒜 γ κ` for all classes" is
false (empty `𝒜'`, all of `𝒜`). So `hard_of_omv` keeps `ChainClosed` as a hypothesis instead of
a `sorry`'d unconditional statement. -/
theorem omv_link_needs_classes (γ κ : ℝ) :
    ¬ ∀ (𝒜 : OuMvAlg → Prop) (𝒜' : OMvAlg → Prop), OMvConj 𝒜' → OuMvHard 𝒜 γ κ := by
  intro h
  exact not_hard_all γ κ (h (fun _ => True) (fun _ => False) (fun _ _ _ hB => hB.elim))

end RangeLIS.Lower.Infer
