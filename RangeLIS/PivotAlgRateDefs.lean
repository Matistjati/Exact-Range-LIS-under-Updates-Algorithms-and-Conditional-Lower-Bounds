import RangeLIS.PivotAlgMem
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The structure of R2 with stored pivots: what the theorems with exponents say (definitions only)

`Rates` collects what is proved about ONE structure: the same cap `τ`, block length `B`, period `R` and sample for the
correctness, for all running times and for the memory. The theorems are in `PivotAlgRate.lean` and `PivotAlgRateB.lean`.

**The factors hidden by `Õ`** are written out: a constant that depends only on the constants of `P`, a power of
`lg n = ⌊log₂(n + 2)⌋ + 1`, and `lgK n T δ = 1 + ln(nT/δ)`, which grows with the number of operations and with
`1/δ`. It is a power of `log n` only if `T/δ` is polynomial in `n`.
-/

namespace RangeLIS.PivotAlg

open Adaptive Headline Finset

/-- `⌊log₂(n + 2)⌋ + 1`, at least `2`. -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- `1 + ln(nT/δ)`: what the error `δ` over `T` operations costs, through the number of pivots. -/
noncomputable def lgK (n T : ℕ) (δ : ℝ) : ℝ := 1 + Real.log (n * T / δ)

/-- The bounds of a √N structure on arrays of `n` cells, with constants `c` and powers `k` of `lg n`:
`Õ(n)` for preprocessing, `Õ(√n)` for an assignment and for a prefix query, in the worst case. -/
def SqrtBounds (P : PrefixAlg) (n c₁ c₂ c₃ k₁ k₂ k₃ : ℕ) : Prop :=
  P.Bounds n (c₁ * (n + 1) * lg n ^ k₁) (c₂ * (Nat.sqrt n + 1) * lg n ^ k₂) (c₃ * (Nat.sqrt n + 1) * lg n ^ k₃)

/-- The bounds of a √N structure with blocks of `b` cells, on arrays of `n` cells, with constants `c` and powers `k` of
`lg n`: `n` for preprocessing, `n/b + b` for an assignment and `b` for a prefix query, in the worst case. -/
def BlockBounds (P : PrefixAlg) (n b c₁ c₂ c₃ k₁ k₂ k₃ : ℕ) : Prop :=
  P.Bounds n (c₁ * (n + 1) * lg n ^ k₁) (c₂ * (n / b + b + 1) * lg n ^ k₂) (c₃ * b * lg n ^ k₃)

/-- The structure with cap `τ`, blocks of `B` cells and period `R` is correct; an assignment takes `U` steps on average
over the sample and a query `Q` steps in the worst case; preprocessing, one assignment in the worst case, and the memory
are at most `W`; all up to the constants and logarithms written here. `S` is the sample of pivots, `h` the operations so
far. -/
structure Rates (P : PrefixAlg) (c₁ c₂ c₃ k₁ k₂ k₃ : ℕ) (a₀ : Arr) (T : ℕ) (δ : ℝ) (τ B R : ℕ) (U Q W : ℝ) :
    Prop where
  /-- All of the first `T` answers are exact with probability at least `1 − δ`. -/
  correct : MonteCarlo a₀ T δ (pivotSpace a₀.length τ T δ) (r2Ans P τ B R a₀)
  /-- Preprocessing, for every sample. -/
  build : ∀ S ∈ pivotSpace a₀.length τ T δ, ((r2Build P B R (S.sort (· ≤ ·)) a₀).cost : ℝ) ≤
    (560 + 32 * c₁) * W * lg a₀.length ^ max 3 k₁ * lgK a₀.length T δ
  /-- A query, for every sample, after any operations. -/
  query : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) (l r : ℕ),
    ((r2Query P τ (r2State P B R a₀ S h) l r).cost : ℝ) ≤
      (640 + 12 * c₃) * Q * lg a₀.length ^ max 5 k₃ * lgK a₀.length T δ
  /-- One assignment, for every sample, after any operations: it may build every pivot again. -/
  assign : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) (x : ℕ) (v : Option ℤ),
    ((r2Assign P (r2State P B R a₀ S h) x v).cost : ℝ) ≤
      (1674 + 12 * c₁ + 72 * c₂) * W * lg a₀.length ^ max 3 (max k₁ k₂) * lgK a₀.length T δ
  /-- Operation number `i`, if it is an assignment: on average over the sample, against every adversary that sees only
  the answers. -/
  assign_average : ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ i < T,
    average (pivotSpace a₀.length τ T δ) (fun S => assignStepsAt P τ B R a₀ adv S i) ≤
      (558 + 48 * c₁ + 24 * c₂) * U * lg a₀.length ^ max 3 (max k₁ k₂) * lgK a₀.length T δ
  /-- The memory (`r2Memory`: the steps spent on what is stored; the cells are at most a constant times as many), for
  every sample, after any operations. -/
  space : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ h : List AOp,
    (r2Memory P B R a₀ S h : ℝ) ≤
      (560 + 32 * c₁ + 96 * c₂) * W * lg a₀.length ^ max 3 (max k₁ k₂) * lgK a₀.length T δ

end RangeLIS.PivotAlg
