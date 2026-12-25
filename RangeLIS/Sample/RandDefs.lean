import RangeLIS.TreePivotRateDefs
import Mathlib.Probability.Distributions.Uniform

/-!
# Randomised adversaries (definitions only)

A randomised adversary draws its coins `i` from any discrete distribution `coins : PMF I` and then plays the deterministic strategy
`adv i`. The structure draws its randomness `ω` from `q : PMF Ω`. The two draws are independent (`indep`). Probabilities and expected
values are in `[0, ∞]`, so no sum has to be shown to converge.
-/

namespace RangeLIS.Sample

open Adaptive Headline
open scoped ENNReal

/-- The expected value of `f`. -/
noncomputable def expect {Ω : Type} (p : PMF Ω) (f : Ω → ℕ) : ℝ≥0∞ := ∑' ω, p ω * f ω

/-- The probability of the event `A`. -/
noncomputable def Pr {Ω : Type} (p : PMF Ω) (A : Ω → Prop) : ℝ≥0∞ := p.toOuterMeasure {ω | A ω}

/-- Two independent draws: the pair `(a, b)` has probability `p a * q b` (`indep_apply`). -/
noncomputable def indep {α β : Type} (p : PMF α) (q : PMF β) : PMF (α × β) := p.bind fun a => q.map (Prod.mk a)

/-- **Guarantees against every randomised adversary** that sees the answers only and asks for ranges `l ≤ r < n`. `q` is the
randomness of the structure, `ans` its answers, `total adv ω t` the steps of the assignments among the first `t` operations.
* The probability that one of the first `T` answers is wrong is at most `δ`.
* For `t ≤ T`, the assignments among the first `t` operations take at most `(m U + t V) F` steps in expectation, where `m` is the expected
  number of them when all answers are exact.
Both are over the coins of the adversary and the randomness of the structure. -/
structure AgainstRandom {Ω : Type} (a₀ : Arr) (T : ℕ) (δ : ℝ) (q : PMF Ω) (ans : Ω → List AOp → AOp → ℕ)
    (total : (List ℕ → AOp) → Ω → ℕ → ℕ) (U V F : ℝ) : Prop where
  correct : ∀ {I : Type} (coins : PMF I) (adv : I → List ℕ → AOp), (∀ i seen, Valid5 a₀ (adv i seen)) →
    Pr (indep coins q) (fun x => Wrong (adv x.1) ans (oracle a₀) x.2 T) ≤ ENNReal.ofReal δ
  assign_total : ∀ {I : Type} (coins : PMF I) (adv : I → List ℕ → AOp), (∀ i seen, Valid5 a₀ (adv i seen)) → ∀ t ≤ T,
    expect (indep coins q) (fun x => total (adv x.1) x.2 t) ≤
      ENNReal.ofReal (((expect coins fun i => TreePivot.numAssign a₀ (adv i) t).toReal * U + t * V) * F)

end RangeLIS.Sample
