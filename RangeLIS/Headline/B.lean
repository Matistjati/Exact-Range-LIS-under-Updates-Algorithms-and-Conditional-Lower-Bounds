import RangeLIS.SqrtIndel

/-!
# B (`sqrt-lis`), final theorem: exact dynamic LIS under insertions and deletions in `O(√n log^(5/2) n)` per operation

**The problem.** A list of `n` integers, numbered from 0. An operation (`Op`) inserts a value in front of any element or at
the end, or deletes any element; the later elements move by one place. Operations at positions that do not exist have no
effect. After any operations, report the length of a longest strictly increasing subsequence of the current list (`lis` in
`RangeLIS/Spec.lean`, defined by brute force) or of its first `r` elements. This is the model of Kociumaka and Seddighin's
dynamic LIS, where `n` changes too. Replacing a value is a deletion and an insertion.

For every initial list and every sequence of operations, the structure of `RangeLIS/SqrtIndelDefs.lean` takes at most the
stated numbers of steps. Every bound is for the worst case, and **`n` is the current length**, not the greatest one so far;
`L = ⌊log₂(n + 2)⌋ + 1`:
(1) `230000 (n + 1) L²` for preprocessing, (2) **`9300000 (√n + 1) L^(5/2)` for one operation**, (3) one step for the exact
length for the whole list, (4) `6200 (⌊√(n L)⌋ + 1) L` for the exact length for a prefix; and (5) after any operations the
state has at most `45 (n + 1) L + 4 ⌊√n⌋ · LIS` memory cells. Deterministic.

**Nothing is assumed and nothing is amortised.** The steps are those of the shared cost model
(`results/COST_MODEL.md`), as for Theorem A (`Headline/A.lean`), whose searches and trees this structure uses. What is
new is that the blocks have different lengths, which change. Theorem 13.1 of `SOLUTION.md` proves an amortised bound
only: a split needs the tails at the new boundary, up to `n` values, and the block length has to follow `√n`. Here
* the trees of tails are persistent, so the tails at a new boundary come from those before the block by replaying the elements
  in between, at most one block;
* there is no rebuilding of the whole structure: at most one split and three merges after each operation keep at most
  `2 k + 3` blocks, `k ≈ √(n / log n)`, each with at most `2 q + 1` elements, `q ≈ √(n log n)` (`SqrtIndelSize.lean`).

**By reading:** a step takes `O(1)` time and a cell `O(1)` words, if the values, the greatest length so far and the number of
operations fit in `O(1)` words.
**Freeing memory is not in the steps,** and (5) counts the cells that can still be reached. An operation can drop whole trees of
tails, about `LIS` nodes, so freeing them at once is `O(√n log^(5/2) n)` time only in the amortised sense. A worst-case bound that
includes it needs delayed freeing (some cells per step), and then the occupied memory follows the greatest length so far
and not the current one. Neither is proved.
-/

namespace RangeLIS.Headline

open SqrtIndel

theorem B (l₀ : List ℤ) :
    (buildI l₀).cost ≤ 230000 * (l₀.length + 1) * (Nat.log 2 (l₀.length + 2) + 1) ^ 2 ∧
    ∀ ops : List Op,
      (∀ o, ((stepI (runI l₀ ops) o).cost : ℝ) ≤ 9300000 * (√(applyAll l₀ ops).length + 1) *
        (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ)) ∧
      (reportI (runI l₀ ops)).val = lis (applyAll l₀ ops) ∧
      (reportI (runI l₀ ops)).cost = 1 ∧
      (∀ r, (prefixI (runI l₀ ops) r).val = lis ((applyAll l₀ ops).take r) ∧
        (prefixI (runI l₀ ops) r).cost ≤
          6200 * (Nat.sqrt ((applyAll l₀ ops).length * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1)) + 1) *
            (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1)) ∧
      (runI l₀ ops).cells ≤ 45 * ((applyAll l₀ ops).length + 1) * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1) +
        4 * Nat.sqrt (applyAll l₀ ops).length * lis (applyAll l₀ ops) :=
  ⟨buildI_cost l₀, fun ops => ⟨stepI_real l₀ ops, reportI_exact l₀ ops, reportI_cost _, prefixI_spec l₀ ops,
    runI_cells l₀ ops⟩⟩

end RangeLIS.Headline
