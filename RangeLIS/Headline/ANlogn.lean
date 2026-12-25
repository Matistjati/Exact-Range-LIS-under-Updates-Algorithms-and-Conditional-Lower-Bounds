import RangeLIS.NlognANum
import RangeLIS.NlognNodes

/-!
# A (`sqrt-lis`) in `O(N log N)` memory, final theorem: exact dynamic LIS under point assignments, amortised

**The problem** is that of Theorem A (`Headline/A.lean`): an array of `N` cells, each an integer or empty, under assignments;
report the length of a longest strictly increasing subsequence of the whole array or of the cells `0, …, r`.

**One structure**, `balAlgLean` (`RangeLIS/Renew.lean`): the structure of Theorem A with blocks of `b ≈ √(N L)` cells, built again from
the current array at every `(⌊N / b⌋ + 1)`-th assignment; `L = ⌊log₂(N + 2)⌋ + 1`. For every initial array and every sequence of
assignments:
(1) preprocessing takes at most `5520 (N + 1) L²` steps;
(2) **the memory is at most `10700 (N + 1) L`** after any assignments, whatever the LIS is;
(3) **the first `m` assignments together take at most `175520 m (√N + 1) L^(5/2)` steps**, for every `m`: amortised;
(4) a single one takes at most `170002 (N + 1) L²`;
(5) the exact length for the whole array takes one step, and (6) for a prefix `152 (⌊√(N L)⌋ + 1) L` steps.
Deterministic, nothing is assumed. It is the structure of `A_linear`, whose measure (all steps since the last rebuild) gives `L²`.

**The measure of memory** (`memoryA`, `RangeLIS/NlognDefs.lean`). Only the trees of tails share nodes. For them **every node
that is created counts**, from the last rebuild on and the rebuild included, also nodes that are no longer used and those of trees
made only for a comparison: four for every step of an operation that makes such trees. The count is
carried along by the same operations, written in a monad that has it beside the steps; (7) states that the state of this
counted run is the state of the structure, and `leanAssignT_forget`, `leanBuildT_forget` that the steps are the same. That four
nodes for a step are enough is proved for the result of one call of `insertS` or `eraseS` (`insertS_built`, `eraseS_built`): it can be put together
from subtrees of the old tree with so many new nodes. All trees of tails are made by such calls; that their nodes add up is by reading. To this come the exact cells of everything else (`SqState.own`, one for each array entry, tree node, empty tree and leaf),
the copy of the array, and one cell for the counters. Nothing is assumed about sharing.

**By reading:**
* a cell and a node are `O(1)` words;
* trees of tails are made only by `insertS` and `eraseS`, called one after the other, so their nodes add up;
* the compiled code creates no nodes but those the definitions write down, and `plain` in `NlognDefs.lean` marks only
  computations that create no node of a tree of tails;
* a rebuild uses only the array, so all older nodes are freed as a whole; parts that are not shared are freed when they are
  replaced, and what a query makes when it ends; freeing is not in the steps (`results/COST_MODEL.md`);
* the bound is for the memory between two operations: during a rebuild the old structure still exists, and the static
  structures of a block need working memory while they are built.
-/

namespace RangeLIS.Headline

open SqrtAlg

theorem A_nlogn (a₀ : Arr) :
    (balAlgLean.build a₀).cost ≤ 5520 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 ∧
    ∀ ops : List (ℕ × Option ℤ),
      memoryA a₀ ops ≤ 10700 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ∧
      (Renew.total balAlg balPeriod a₀ ops : ℝ) ≤
        ops.length * (175520 * (√a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ)) ∧
      (∀ x v, (balAlgLean.assign (balAlgLean.run a₀ ops) x v).cost ≤
        170002 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2) ∧
      (leanReport (balAlgLean.run a₀ ops)).val = lis (vals (opsApply a₀ ops)) ∧
      (leanReport (balAlgLean.run a₀ ops)).cost = 1 ∧
      (∀ r, (balAlgLean.ask (balAlgLean.run a₀ ops) r).val = rangeLis (opsApply a₀ ops) 0 r ∧
        (balAlgLean.ask (balAlgLean.run a₀ ops) r).cost ≤
          152 * (Nat.sqrt (a₀.length * (Nat.log 2 (a₀.length + 2) + 1)) + 1) * (Nat.log 2 (a₀.length + 2) + 1)) ∧
      (leanRunT a₀ ops).1 = balAlgLean.run a₀ ops :=
  ⟨balAlgLean_build_cost a₀, fun ops => ⟨memoryA_le a₀ ops, balAlgLean_total_real a₀ ops,
    balAlgLean_assign_cost a₀ ops, leanReport_exact a₀ ops, leanReport_cost _,
    fun r => ⟨balAlgLean_exact a₀ ops r, balAlgLean_ask_cost a₀ ops r⟩, leanRunT_fst a₀ ops⟩⟩

end RangeLIS.Headline
