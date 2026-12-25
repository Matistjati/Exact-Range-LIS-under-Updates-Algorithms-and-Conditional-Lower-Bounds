import RangeLIS.TreeAlg

/-!
# TT, final theorem: the transposed capped kernel tree, with running times and memory (deterministic)

**The problem.** An array of `n` cells, each an integer or empty; assignments `A[x] := v` (`v = none` empties a cell; no effect
for `x ≥ n`) and queries `min(LIS(A[l..r]), τ)`, both ends included, in any order, for a fixed cap `τ`.

**The structure** (`RangeLIS/TreeAlgDefs.lean`): a binary tree over the cells in the order of their keys `(value, −position)`.
Every node stores the capped position kernel of its cells: for each position `l` the first end `r` for which the cell `l` adds
nothing to the capped LIS of `l..r`; as points in a fixed halving tree over the positions, with search trees at its nodes. An assignment
passes two root paths, one for the old value and one for the new, and at each node changes `O(τ)` points (Theorem U). A node with `m` cells
that has seen more than about `m/4` such phases is made anew from its cells, and the whole structure every `⌊n/(τ + 1)⌋ + 1` assignments.

**What is proved**, for every initial array, every cap, and after any assignments `ops`, with `L = ⌊log₂(n + 2)⌋ + 1`:
1. every query is exact, for all `l` and `r` (`0` for `l > r`), and takes at most `101 L²` steps;
2. preprocessing takes at most `300000 (n + 1) L⁴` steps;
3. all assignments `ops` together take at most `300000 (τ + 1) L⁵` steps each (`tcTotal`: the sum over the run);
4. one assignment takes at most `300000 (n + 1) L⁴` steps;
5. the memory is at most `300000 (n + 1) L⁵`, up to a constant factor (`tcMemory`: the steps spent since everything was last made from the
   array; the array is included, since a rebuild reads every cell). That one step makes at most a constant number of cells, and that a
   new structure shares nothing with the old one, is by reading (`results/COST_MODEL.md`). This is the memory between two operations.

**Nothing is assumed.** The steps are those of the shared cost model; every part is counted.
**Not in the theorem:** the size of the numbers in a cell; the claim's smaller powers of the logarithm for the memory.
-/

namespace RangeLIS.Headline

open TreeAlg

theorem TT (τ : ℕ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (ops : List (ℕ × Option ℤ)) :
    (∀ l r, (tcQuery (treeCap τ a₀ ops) l r).val = min (rangeLis (opsApply a₀ ops) l r) τ ∧
      (tcQuery (treeCap τ a₀ ops) l r).cost ≤ 101 * (Nat.log 2 (n + 2) + 1) ^ 2) ∧
    (tcBuild τ a₀).cost ≤ 300000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 4 ∧
    tcTotal τ a₀ ops ≤ ops.length * (300000 * (τ + 1) * (Nat.log 2 (n + 2) + 1) ^ 5) ∧
    (∀ x v, (tcAssign τ (treeCap τ a₀ ops) x v).cost ≤ 300000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 4) ∧
    tcMemory τ a₀ ops ≤ 300000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 5 := by
  subst hn
  have c1 : cBuild ≤ 300000 := by decide
  have c2 : cAssign ≤ 300000 := by decide
  have c3 : cTotal ≤ 300000 := by decide
  have c4 : cMemory ≤ 300000 := by decide
  refine ⟨fun l r => ⟨treeCap_exact τ a₀ ops l r, treeCap_query_cost τ a₀ ops l r⟩, ?_, ?_, fun x v => ?_, ?_⟩
  · exact (treeCap_build_cost τ a₀).trans (by unfold lgn; gcongr)
  · exact (treeCap_total τ a₀ ops).trans (by unfold lgn; gcongr)
  · exact (treeCap_assign_cost4 τ a₀ ops x v).trans (by unfold lgn; gcongr)
  · exact (treeCap_memory τ a₀ ops).trans (by unfold lgn; gcongr)

end RangeLIS.Headline
