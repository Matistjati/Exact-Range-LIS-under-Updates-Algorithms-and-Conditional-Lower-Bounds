import RangeLIS.NlognIndelRun
import RangeLIS.NlognNodes

/-!
# B (`sqrt-lis`) in `O(n log n)` memory, final theorem: exact dynamic LIS under insertions and deletions, amortised

**The problem** is that of Theorem B (`Headline/B.lean`): a list of integers, where an operation inserts a value at any position or
deletes the element at any position; report the length of a longest strictly increasing subsequence of the current list or of
its first `r` elements.

**One structure**, `buildR`, `stepR` (`RangeLIS/NlognIndelDefs.lean`): the structure of Theorem B, built again from its own list after a
period of operations. If `m` was the length at the last rebuild, the period is `⌊m / b⌋ + 1` operations, `b ≈ √(m log m)`; the length changes
by at most half of `m` before the next rebuild (`two_div_balLen`), also for the shortest lists. With `n` the current length and
`L = ⌊log₂(n + 2)⌋ + 1`, for every initial list and every sequence of operations:
(1) preprocessing takes at most `230010 (n + 1) L²` steps;
(2) **the memory is at most `1600000 (n + 1) L`** after any operations, in the current length, whatever the LIS is;
(3) **for every `m`, the first `m` operations together take at most the sum of `16400000 (√nᵢ + 1) Lᵢ^(5/2)` steps**, `nᵢ` the length of the list before
operation `i`: amortised;
(4) a single one takes at most `14000000 (n + 1) L²`, `n` the length before it;
(5) the exact length for the whole list takes one step, and (6) for a prefix `6200 (⌊√(n L)⌋ + 1) L` steps.
Deterministic, nothing is assumed.

**The measure of memory** (`memoryB`) is that of `Headline/ANlogn.lean`, with the same parts by reading: the exact cells of
everything that is not shared, and four nodes for every step since the last rebuild of an operation that makes trees of tails, the
rebuild included: the replays of the block that changes, of splits and of merges, and the changes in the later blocks. The operation
that ends with a rebuild counts too. The count is carried along by the same operations; (7) states that the state of the counted
run is the state of the structure, and `stepRT_forget`, `buildRT_forget` that the steps are the same.
The constants are not optimised; `Smoke/Nlogn.lean` has measured values.
-/

namespace RangeLIS.Headline

open SqrtIndel

theorem B_nlogn (l₀ : List ℤ) :
    (buildR l₀).cost ≤ 230010 * (l₀.length + 1) * (Nat.log 2 (l₀.length + 2) + 1) ^ 2 ∧
    ∀ ops : List Op,
      memoryB l₀ ops ≤
        1600000 * ((applyAll l₀ ops).length + 1) * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1) ∧
      (totalR l₀ ops : ℝ) ≤ ∑ i ∈ Finset.range ops.length,
        16400000 * (√(applyAll l₀ (ops.take i)).length + 1) *
          (Nat.log 2 ((applyAll l₀ (ops.take i)).length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ) ∧
      (∀ o, (stepR (runR l₀ ops) o).cost ≤
        14000000 * ((applyAll l₀ ops).length + 1) * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1) ^ 2) ∧
      (reportR (runR l₀ ops)).val = lis (applyAll l₀ ops) ∧
      (reportR (runR l₀ ops)).cost = 1 ∧
      (∀ r, (prefixR (runR l₀ ops) r).val = lis ((applyAll l₀ ops).take r) ∧
        (prefixR (runR l₀ ops) r).cost ≤
          6200 * (Nat.sqrt ((applyAll l₀ ops).length * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1)) + 1) *
            (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1)) ∧
      (rRunT l₀ ops).1 = runR l₀ ops :=
  ⟨buildR_cost l₀, fun ops => ⟨memoryB_le l₀ ops, totalR_real l₀ ops, stepR_cost l₀ ops, reportR_exact l₀ ops, rfl,
    prefixR_spec l₀ ops, rRunT_fst l₀ ops⟩⟩

end RangeLIS.Headline
