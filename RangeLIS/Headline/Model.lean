import RangeLIS.AdaptiveOps
import RangeLIS.BlockCapDefs
import RangeLIS.Link

/-!
# Headline theorems: the shared vocabulary

Each file `RangeLIS/Headline/<ID>.lean` states the final theorem of one claim of
`statements.toml`. This file has the definitions that more than one of them uses. Every other
definition a statement depends on is listed, with the file it is in, by `Smoke/Surface.lean`
(saved in `Smoke/surface.ref`). What a theorem does **not** cover is in the registry:
`tools/landscape.py show <ID>`, `lean_gaps`. Designs that current claims cover are in `RangeLIS/Superseded/`.

**The problem.** An array of `n` cells, numbered from 0, each an integer or absent (`none`). An assignment
`A[x] := v` changes one cell (`v = none` empties it; `x ≥ n` has no effect). A query `(l, r)` asks for the
length of a longest strictly increasing subsequence of the values present in `A[l], …, A[r]`, both ends
included: `rangeLis` in `RangeLIS/Spec.lean`, defined by brute force.

**How to read a randomised claim** (R2, R4, R6 and their variants). The structure is a function `ans ω h o`: its answer
to operation `o` after the operations `h`, with hidden randomness `ω`. The adversary picks each
operation from the answers it has seen. `MonteCarlo` says that, for every such adversary, the
probability over `ω` that any of the first `T` answers is wrong is at most `δ`. The adversary is a
function, so deterministic; a randomised one is an average of such, which is not stated here.

**A correctness statement says nothing about speed**: recomputing every answer satisfies `MonteCarlo` too.
The definitions behind `ans` have to be read to see *which* algorithm is proved correct, and a bound
on a count has to be read together with the place where the definition counts.
-/

namespace RangeLIS.Headline

open RangeLIS RangeLIS.Adaptive Finset

variable {Ω : Type*}

/-! ### Correctness of a randomised structure -/

open Classical in
/-- The probability of `p ω` for `ω` uniform in the finite set `space`. -/
noncomputable def prob (space : Finset Ω) (p : Ω → Prop) : ℝ :=
  ((space.filter p).card : ℝ) / space.card

/-- **Monte Carlo correctness** from the initial array `a₀`, over `T` operations, with error `δ`:
the sample space is not empty, and against every adversary that sees the answers only and asks only
for ranges `l ≤ r < |a₀|`, some answer among the first `T` is wrong with probability at most `δ`.
(`Wrong` compares with `oracle`, the brute-force `rangeLis` of the current array.) -/
def MonteCarlo (a₀ : Arr) (T : ℕ) (δ : ℝ) (space : Finset Ω) (ans : Ω → List AOp → AOp → ℕ) :
    Prop :=
  space.Nonempty ∧ ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) →
    prob space (fun ω => Wrong adv ans (oracle a₀) ω T) ≤ δ

/-- The number of sampled pivot positions: `min(n, ⌈n/(τ+1) · ln K⌉)`. -/
noncomputable def sampleSize (n τ : ℕ) (K : ℝ) : ℕ := min n ⌈(n : ℝ) / (τ + 1) * Real.log K⌉₊

/-! ### Short answers: the capped structure -/

/-- What a capped structure answers to the query `(l, r)` after the operations `h`. -/
abbrev Capped := List AOp → ℕ → ℕ → ℕ

/-- The capped structure is exact with cap `τ`: it answers every query `l ≤ r < n` with
`min(LIS(A[l..r]), τ)`, `A` the current array. -/
def Capped.Exact (C : Capped) (τ : ℕ) (a₀ : Arr) : Prop :=
  ∀ h l r, l ≤ r → r < a₀.length → C h l r = min (rangeLis (cur a₀ h) l r) τ

/-- The capped structure of R2 (stored as part of `PivotAlg.r2Build`): static blocks of `B` cells (`RangeLIS/BlockCapDefs.lean`). Its answers and
its running time are the theorem `CF`. -/
def blockCapped (τ B : ℕ) (a₀ : Arr) : Capped := fun h l r => (bcQuery τ (blockCap B a₀ (ups h)) l r).val

/-! ### Long answers: the sampled pivots -/

/-- The answers of R2, R4 and R6 without their costs (`PivotAlg.r2Ans_eq`, `TreePivot.tpAns_eq`: the counted structures give the same
answers): the capped answer `C`, combined with the estimates `LIS through z` of the sampled present positions `z ∈ [l, r]`, each from
two instances of the prefix structure `O`. An assignment to `z` rebuilds its instances (`pivBase`). Assignments answer `0`. -/
def answerPivots (O : OneSided) (C : Capped) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => combine (C h l r) S (cur a₀ h) l r
      (fun z => pivotEst O (pivBase a₀ (ups h) z).1 (pivBase a₀ (ups h) z).2 l r z)

/-- The randomness of `answerPivots`: a uniform set of `sampleSize` positions. -/
noncomputable def pivotSpace (n τ T : ℕ) (δ : ℝ) : Finset (Finset ℕ) :=
  samples n (sampleSize n τ (n * T / δ))

end RangeLIS.Headline
