import RangeLIS.TreePivotDefs
import RangeLIS.PivotAlgRateDefs

/-!
# The structure of R4 and R6 with everything stored: what the theorems with exponents say (definitions only)

`TreeRates` collects what is proved about ONE structure: the same cap `τ`, period `R` and sample for the correctness, for all
running times and for the memory. The theorem is in `TreePivotRate.lean`.

**The factors hidden by `Õ`** are written out: a constant `K`, the same for every bound, a power of
`lg n = ⌊log₂(n + 2)⌋ + 1` for each bound (`kB` preprocessing, `kQ` a query, `kA` one assignment in the worst case, `kU` the
assignments amortised, `kM` the memory), and `lgK n T δ = 1 + ln(nT/δ)`, which grows with the number of operations and with `1/δ`. It is
a power of `log n` only if `T/δ` is polynomial in `n`.
-/

namespace RangeLIS.TreePivot

open Adaptive Headline Finset PivotAlg

/-- The structure with cap `τ` and period `R` is correct; the assignments take `U` steps each, over the whole run and on average
over the sample, plus `δ Q` for each operation (what the runs with a wrong answer add); a query takes `Q` steps in the worst case;
preprocessing, one assignment in the worst case, and the memory are at most `W`; all up to `K`, `lgK` and
the powers of `lg`. `S` is the sample
of pivots, `h` the operations so far. -/
structure TreeRates (P : PrefixAlg) (K kB kQ kA kU kM : ℕ) (a₀ : Arr) (T : ℕ) (δ : ℝ) (τ R : ℕ) (U Q W : ℝ) : Prop where
  /-- All of the first `T` answers are exact with probability at least `1 − δ`. -/
  correct : MonteCarlo a₀ T δ (pivotSpace a₀.length τ T δ) (tpAns P τ R a₀)
  /-- Preprocessing, for every sample. -/
  build : ∀ S ∈ pivotSpace a₀.length τ T δ, ((tpBuild P τ R (S.sort (· ≤ ·)) a₀).cost : ℝ) ≤
    K * W * lg a₀.length ^ kB * lgK a₀.length T δ
  /-- A query, for every sample, after any operations. -/
  query : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) (l r : ℕ),
    ((tpQuery P (tpState P τ R a₀ S h) l r).cost : ℝ) ≤ K * Q * lg a₀.length ^ kQ * lgK a₀.length T δ
  /-- One assignment, for every sample, after any operations: it may make the tree and every pivot anew. -/
  assign : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) (x : ℕ) (v : Option ℤ),
    ((tpAssign P τ (tpState P τ R a₀ S h) x v).cost : ℝ) ≤ K * W * lg a₀.length ^ kA * lgK a₀.length T δ
  /-- All assignments among the first `t` operations together, for every `t ≤ T`: on average over the sample, against every
  adversary that sees only the answers. `numAssign` is the number of these assignments; `t` counts the queries too. -/
  assign_total : ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ t ≤ T,
    average (pivotSpace a₀.length τ T δ) (fun S => tpAssignTotal P τ R a₀ adv S t) ≤
      K * (numAssign a₀ adv t * U + t * (δ * Q)) * lg a₀.length ^ kU * lgK a₀.length T δ
  /-- The memory (`tpMemory`: the steps spent on what is stored; the cells are at most a constant times as many), for every
  sample, after any operations. -/
  space : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ h : List AOp,
    (tpMemory P τ R a₀ S h : ℝ) ≤ K * W * lg a₀.length ^ kM * lgK a₀.length T δ

end RangeLIS.TreePivot
