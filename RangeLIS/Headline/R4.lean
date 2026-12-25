import RangeLIS.Headline.R6

/-!
# R4, final theorem: exact range LIS with assignments and queries in `n^(3/4)`

The case `a = 3/4` of R6 (`RangeLIS/Headline/R6.lean`, where the structure, the bounds and what is by reading are explained): cap
`τ = ⌊n^(3/4)⌋`, √N structures with blocks of `⌈n^(1/2)⌉` cells at the pivots. Against every adversary that sees the answers only,
all of the first `T` answers are exact with probability at least `1 − δ`. Times `6000000 Λ` and a power of `L`:
* the assignments take `n^(3/4)` steps each, over the whole run and on average over the sample, plus `δ n^(3/4)` for each operation
  (what the runs with a wrong answer add), times `L⁵`; a query `n^(3/4)` in the worst case, times `L²`;
* preprocessing and one assignment in the worst case `n^(5/4)`, times `L⁴`; the memory (up to a constant factor) `n^(5/4)`, times `L⁵`.

**Nothing is assumed.** The first design of R4 has a kernel tree over the positions instead: `RangeLIS/Superseded/R4b.lean`.
-/

namespace RangeLIS.Headline

open PivotAlg TreePivot

theorem R4 (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    TreeRates (SqrtAlg.sqrtAlgB ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊) 6000000 4 2 4 5 5 a₀ T δ ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊
      ((n : ℝ) ^ (3 / 4 : ℝ)) ((n : ℝ) ^ (3 / 4 : ℝ)) ((n : ℝ) ^ (5 / 4 : ℝ)) := by
  have h := R6 a₀ hn h0 hT hδ hδ1 (a := 3 / 4) le_rfl (by norm_num)
  rwa [show (2 : ℝ) - 2 * (3 / 4) = 1 / 2 by norm_num, show (3 : ℝ) - 3 * (3 / 4) = 3 / 4 by norm_num,
    show (2 : ℝ) - 3 / 4 = 5 / 4 by norm_num] at h

end RangeLIS.Headline
