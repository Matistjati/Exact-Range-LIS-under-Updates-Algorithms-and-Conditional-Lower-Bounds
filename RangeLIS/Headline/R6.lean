import RangeLIS.TreePivotRate
import RangeLIS.SqrtAlg

/-!
# R6, final theorem: exact range LIS with the transposed kernel tree and √N pivots, with running times and memory

**The problem.** An array of `n ≥ 1` cells, each an integer or empty; assignments and queries `LIS(A[l..r])` in any order
(`RangeLIS/Headline/Model.lean`). `T ≥ 1` is the number of operations and `0 < δ ≤ 1` the error; both are fixed in advance, and
the number of pivots depends on them.

**The structure** (`RangeLIS/TreePivotDefs.lean`), for a parameter `3/4 ≤ a ≤ 1`. Answers up to `τ = ⌊n^a⌋` come from the transposed
kernel tree (theorem `TT`). For longer ones a random set of positions is drawn, the pivots, about `(n/τ) ln(nT/δ)` of them; each
has two instances of the √N structure with blocks of `b = ⌈n^(2 − 2a)⌉` cells (`sqrtAlgB b`, `RangeLIS/SqrtAlgDefs.lean`). As in R2, an
assignment builds the instances of some pivots again from the current array: those of the pivot that is assigned, and those of
the pivots whose position is congruent to the number of assignments modulo `b`.

**What is proved**, for one and the same structure (`TreeRates`, `RangeLIS/TreePivotRateDefs.lean`):
* against every adversary that sees the answers only and asks for ranges `l ≤ r < n`, all of the first `T` answers are
  exact with probability at least `1 − δ`;
* steps and memory, each times `6000000 Λ` and a power of `L`, with `L = ⌊log₂(n + 2)⌋ + 1` and `Λ = 1 + ln(nT/δ)`:

|  | `3/4 ≤ a ≤ 1` | R4: `a = 3/4` | power of `L` |
|---|---|---|---|
| assignments, amortised, average over the sample | `n^a` | `n^(3/4)` | `L⁵` |
| query, worst case | `n^(3 − 3a)` | `n^(3/4)` | `L²` |
| preprocessing, worst case | `n^(2 − a)` | `n^(5/4)` | `L⁴` |
| memory, worst case, up to a constant factor | `n^(2 − a)` | `n^(5/4)` | `L⁵` |
| one assignment, worst case | `n^(2 − a)` | `n^(5/4)` | `L⁴` |

The first row, exactly: for every `t ≤ T` and against every such adversary, all assignments among the first `t` operations together take, on
average over the sample, at most `m n^a + t δ n^(3 − 3a)` steps (times the same factors). Here `m` is their number when all answers are exact
(`numAssign`; for an adversary that does not react to answers, their number), and `t` counts the queries too. The second term is what the
runs with a wrong answer can add; without the logarithms it is at most the bound for `t` queries. So `m` assignments and `q`
queries together take `O((m n^a + q n^(3 − 3a)) L⁵ Λ)`, since `3 − 3a ≤ a`. Worst case means: for every sample and after any operations.

**Nothing is assumed.** The steps are those of the shared cost model (`results/COST_MODEL.md`); every part of the structure is
counted. The constant is large: the theorem is about growth, not about practical sizes.

**The memory row** is a bound on `tpMemory`: the steps spent on everything that is stored now (the tree since it was last made
from the array, the last building of every pivot and the assignments to it since, and the array). By reading: one step makes at
most a constant number of cells, and what is made anew shares nothing with its old version, which is freed. It is the memory
between two operations, in cells, not in bits.

**Not in the theorem:** drawing the sample; computing the numbers `τ` and `b`, which the structure is given; an adversary that is
randomised or sees running times. For all `τ`, `b ≥ 1`, `δ > 0` and `n ≥ 0`, with bounds that are not simplified: `TreePivot.tp_time`.
-/

namespace RangeLIS.Headline

open PivotAlg TreePivot TreeAlg

theorem R6 (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    TreeRates (SqrtAlg.sqrtAlgB ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊) 6000000 4 2 4 5 5 a₀ T δ ⌊(n : ℝ) ^ a⌋₊ ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊
      ((n : ℝ) ^ a) ((n : ℝ) ^ (3 - 3 * a)) ((n : ℝ) ^ (2 - a)) :=
  have hb1 := block_pos h0 (2 - 2 * a)
  have hb2 : ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊ ≤ n + 1 := (block_le h0 (by linarith)).trans (Nat.le_succ n)
  tree_rate _ (sqrtAlgB_exact hb1) (c₁ := 5490) (c₂ := 45000) (c₃ := 152) (k₁ := 2) (k₂ := 3) (k₃ := 1) (by norm_num)
    (by norm_num) (by norm_num) a₀ hn h0 ha ha1 (by simpa [BlockBounds, lg] using sqrtAlgB_bounds hb1 hb2) hT hδ hδ1
    (cT := 300000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num)

end RangeLIS.Headline
