import RangeLIS.Renew
import RangeLIS.SqrtAlgSpace

/-!
# A (`sqrt-lis`), final theorems without an assumed cost: exact dynamic LIS in `O(√N log^(5/2) N)` per assignment

**The problem.** An array of `N` cells, numbered from 0, each an integer or empty (`none`). An assignment `A[x] := v`
changes one cell (`v = none` empties it; `x ≥ N` has no effect). After any assignments, report the length of a longest
strictly increasing subsequence of the whole array (`lis` in `RangeLIS/Spec.lean`, defined by brute force) or of the
cells `0, …, r`.

For every initial array and every sequence of assignments, the structure `balAlg` (`RangeLIS/SqrtAlgDefs.lean`: the
algorithm of `sqrt-lis`, `SOLUTION.md` §6, §8, §9, with blocks of `b = ⌊√(N L)⌋ + 1` cells, `L = ⌊log₂(N + 2)⌋ + 1`) takes at
most the stated numbers of steps, every bound in the worst case:
(1) `5510 (N + 1) L²` for preprocessing, (2) **`170000 (√N + 1) L^(5/2)` for one assignment**, (3) one step for the exact
length for the whole array, (4) `152 b L` for the exact length for a prefix; and (5) **after any assignments the state has at
most `90 (N + 1) L + 2 ⌊√N⌋ · LIS` memory cells**, `LIS` the length for the current array. Deterministic.

**Nothing is assumed.** The steps are those of the shared cost model (`results/COST_MODEL.md`); sorting, binary search and
the kernel of the static oracle return their own counts (`RangeLIS/StaticDefs.lean`). A window query of a block takes
`O(log N)` steps (`SOLUTION.md`, Corollary 4.5): two binary searches and two paths in a wavelet tree over the kernel of the
block's positions in the order (value, −position) (`RangeLIS/WaveletDefs.lean`, `wQuery_cost`; built in `O(b log² b)`,
`wBuild_cost`).

**The logarithms.** An assignment passes at most `N / b + 1` blocks for `O(L³)` steps each and builds one again for `O(b L²)`
steps (`assign_two`). §9 has `b ≈ √N`, which gives `O(√N L³)` (Theorem 11.1; here `sqrtAlg_bounds`); the longer blocks
balance the two. The price: a prefix query takes `√N L^(3/2)` steps instead of `√N L`. The gain is in the proved bound: in tests
with 256 and 4096 cells an assignment takes fewer steps with the shorter blocks (`review45_witnesses/Growth.lean`).

**The space (5)** is Theorem 11.1's `O(N + √N · LIS)`, with one logarithm more in the first term, for the wavelet trees. The
number of cells is a function of the state (`SqState.cells`, `RangeLIS/SqrtAlgSpaceDefs.lean`); nodes shared by two trees are
counted twice. By reading: cells that cannot be reached any more are freed, and during an operation there are in addition at
most a constant times as many cells as it takes steps.
**One difference from §9:** the trees of tails share nodes, so preprocessing is `Õ(N)`; the claim has `Õ(N^(3/2))`.

`A_linear` is about the same structure, built again from the current array at every `(⌊N / b⌋ + 1)`-th assignment
(`balAlgLean`, `RangeLIS/Renew.lean`; Lemma G of `solution/IMPROVEMENT_2.md`, which does this for the trees of tails
only). Its answers are exact with the same steps for a report and a prefix, and
(1) preprocessing takes at most `5520 (N + 1) L²` steps, (2) **what is stored takes `Õ(N)` memory**, after any
assignments: at most `345530 (N + 1) L²` steps were spent on it since it was last built from an array, (3) the first `m`
assignments together take at most `175520 m (√N + 1) L^(5/2)` steps, for every `m`, (4) a single one at most
`170002 (N + 1) L²`: here the time is amortised.
**By reading,** for (2): one step creates at most a constant number of memory cells, and a rebuilt structure shares
nothing with the old one, whose cells are freed at once (`results/COST_MODEL.md`). This is the memory between two
operations; what a query makes is freed when it ends.
**More logarithms than Lemma G:** memory has `L²` where Lemma G counts `O(N log N)` nodes. The measure counts every step,
also those that only read or make garbage. With a measure that counts
created nodes, `Headline/ANlogn.lean` has `O(N L)` for the same structure.
-/

namespace RangeLIS.Headline

open SqrtAlg

theorem A (a₀ : Arr) :
    (balAlg.build a₀).cost ≤ 5510 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 ∧
    ∀ ops : List (ℕ × Option ℤ),
      (∀ x v, ((balAlg.assign (balAlg.run a₀ ops) x v).cost : ℝ) ≤
        170000 * (√a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ)) ∧
      (balReport (balAlg.run a₀ ops)).val = lis (vals (opsApply a₀ ops)) ∧
      (balReport (balAlg.run a₀ ops)).cost = 1 ∧
      (∀ r, (balAlg.ask (balAlg.run a₀ ops) r).val = rangeLis (opsApply a₀ ops) 0 r ∧
        (balAlg.ask (balAlg.run a₀ ops) r).cost ≤
          152 * (Nat.sqrt (a₀.length * (Nat.log 2 (a₀.length + 2) + 1)) + 1) * (Nat.log 2 (a₀.length + 2) + 1)) ∧
      SqState.cells (balAlg.run a₀ ops) ≤
        90 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) +
          2 * Nat.sqrt a₀.length * lis (vals (opsApply a₀ ops)) :=
  have H := balAlg_bounds a₀.length
  ⟨H.build_le a₀ rfl, fun ops => ⟨balAlg_assign_real a₀ ops, balReport_exact a₀ ops, balReport_cost _,
    fun r => ⟨balAlg_exact a₀ ops r, H.ask_le a₀ rfl ops r⟩, balAlg_cells a₀ ops⟩⟩

theorem A_linear (a₀ : Arr) :
    (balAlgLean.build a₀).cost ≤ 5520 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 ∧
    ∀ ops : List (ℕ × Option ℤ),
      Renew.memory balAlg balPeriod a₀ ops ≤ 345530 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 ∧
      (Renew.total balAlg balPeriod a₀ ops : ℝ) ≤
        ops.length * (175520 * (√a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ)) ∧
      (∀ x v, (balAlgLean.assign (balAlgLean.run a₀ ops) x v).cost ≤
        170002 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2) ∧
      (leanReport (balAlgLean.run a₀ ops)).val = lis (vals (opsApply a₀ ops)) ∧
      (leanReport (balAlgLean.run a₀ ops)).cost = 1 ∧
      ∀ r, (balAlgLean.ask (balAlgLean.run a₀ ops) r).val = rangeLis (opsApply a₀ ops) 0 r ∧
        (balAlgLean.ask (balAlgLean.run a₀ ops) r).cost ≤
          152 * (Nat.sqrt (a₀.length * (Nat.log 2 (a₀.length + 2) + 1)) + 1) * (Nat.log 2 (a₀.length + 2) + 1) :=
  ⟨balAlgLean_build_cost a₀, fun ops => ⟨balAlgLean_memory a₀ ops, balAlgLean_total_real a₀ ops,
    balAlgLean_assign_cost a₀ ops, leanReport_exact a₀ ops, leanReport_cost _,
    fun r => ⟨balAlgLean_exact a₀ ops r, balAlgLean_ask_cost a₀ ops r⟩⟩⟩

end RangeLIS.Headline
