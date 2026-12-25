import RangeLIS.PivotAlgCost
import RangeLIS.PivotAlgExp

/-!
# The structure of R2 with stored pivots: correctness and running time

Definitions: `PivotAlgDefs.lean`. The theorem holds for every counted prefix structure `P` whose answers are exact and
whose steps have the bounds `cb` (preprocessing), `ca` (assignment), `cq` (query) on arrays of `n` cells. `T` is the
number of operations, `δ` the error, `τ` the cap, `B` the block length, `R` the period of the rebuilds, `s` the number
of pivots. The sample `S` is
uniform among the sets of `s` positions. The steps are those of `RangeLIS/CostModel.lean`.

`r2_time`:
1. against every adversary that sees only the answers, all of the first `T` answers are exact with probability at
   least `1 − δ`;
2. for **every** sample: the steps of preprocessing;
3. for every sample and after any operations: the steps of a query, and of an assignment to `x`: more for each pivot
   that it builds again (`rebuilt`). These are the pivot `x` and the pivots due by the clock; it can be all of them;
4. for `n ≥ 1`, against every such adversary: the steps of operation number `t`, if it is an assignment, on average
   over the sample, for each `t < T`; and of all assignments among the first `T` operations together. On average
   at most `(n/R + 2) s/n` pivots are built again in the runs without a wrong answer. It is not assumed that the answers are
   right: the runs with a wrong answer are in the average (the `δ`).
For `n = 0` the sample is empty, so in 3 no pivot is ever built again.

`r2_total` is about all of the first `T` operations, queries included.

The memory is in `PivotAlgMem.lean`. Not here: the steps of drawing the sample.
-/

namespace RangeLIS.PivotAlg

open Adaptive Headline Finset

/-- Preprocessing: the capped structure, and two instances for each pivot. -/
def buildBound (n B s cb : ℕ) : ℕ := 280 * (n + 1) * (Nat.log 2 B + 1) ^ 3 + 4 * (s + 1) * (cb + n + 1)

/-- A query: the capped structure, and two prefix queries for each pivot. -/
def queryBound (n B τ s cq : ℕ) : ℕ :=
  160 * (n / B + Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) * (Nat.log 2 B + 1) ^ 3 +
    2 * (s + 1) * (cq + 1)

/-- An assignment that builds no pivot again: the capped structure, and two assignments for each pivot. -/
def assignBound (B s ca : ℕ) : ℕ := 279 * B * (Nat.log 2 B + 1) ^ 3 + 4 * (s + 1) * (ca + 1)

/-- Building the two instances of one pivot. -/
def rebuildBound (n cb : ℕ) : ℕ := 3 * (cb + n + 1)

/-- Counting in the sorted sample is counting in the sample. -/
theorem countP_sort (S : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (S.sort (· ≤ ·)).countP (fun z => q z) = (S.filter q).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((Finset.sort_nodup S (· ≤ ·)).filter _)]
  exact congrArg card (Finset.ext fun z => by simp)

theorem r2_time (P : PrefixAlg) (hP : P.toOneSided.Exact) (a₀ : Arr) {n cb ca cq : ℕ} (hn : a₀.length = n)
    (hb : P.Bounds n cb ca cq) (T : ℕ) (δ : ℝ) (hδ : 0 < δ) (τ B R : ℕ) (hB : 1 ≤ B) (hR : 1 ≤ R) {s : ℕ}
    (hs : s = sampleSize n τ (n * T / δ)) :
    MonteCarlo a₀ T δ (pivotSpace n τ T δ) (r2Ans P τ B R a₀) ∧
    (∀ S ∈ pivotSpace n τ T δ,
      (r2Build P B R (S.sort (· ≤ ·)) a₀).cost ≤ buildBound n B s cb ∧
      ∀ h : List AOp,
        (∀ l r, (r2Query P τ (r2State P B R a₀ S h) l r).cost ≤ queryBound n B τ s cq) ∧
        ∀ x v, (r2Assign P (r2State P B R a₀ S h) x v).cost ≤
          assignBound B s ca + (rebuilt R S h x).card * rebuildBound n cb) ∧
    (0 < n → ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) →
      (∀ t < T, average (pivotSpace n τ T δ) (fun S => assignStepsAt P τ B R a₀ adv S t) ≤
        assignBound B s ca + ((n : ℝ) / R + 2 + δ) * s / n * rebuildBound n cb) ∧
      average (pivotSpace n τ T δ) (fun S => ∑ t ∈ range T, assignStepsAt P τ B R a₀ adv S t) ≤
        T * (assignBound B s ca + ((n : ℝ) / R + 2 + δ) * s / n * rebuildBound n cb)) := by
  subst hn hs
  have hcard : ∀ S ∈ pivotSpace a₀.length τ T δ,
      (S.sort (· ≤ ·)).length = sampleSize a₀.length τ (a₀.length * T / δ) := fun S hS => by
    rw [Finset.length_sort]; exact (mem_samples.1 hS).2
  have hassign : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) x v,
      (r2Assign P (r2State P B R a₀ S h) x v).cost ≤
        assignBound B (sampleSize a₀.length τ (a₀.length * T / δ)) ca +
          (rebuilt R S h x).card * rebuildBound a₀.length cb := fun S hS h x v => by
    have := r2Assign_cost hB hb hR (S.sort (· ≤ ·)) (ups h) x v
    rw [hcard S hS, countP_sort] at this
    exact this
  refine ⟨?_, fun S hS => ⟨?_, fun h => ⟨fun l r => ?_, hassign S hS h⟩⟩, fun hn adv hadv => ?_⟩
  · rw [r2Ans_eq hP τ B hR]
    exact mc_pivots _ hP a₀ T hδ τ (blockCapped_exact τ hB a₀)
  · have := r2Build_cost hB hb R (S.sort (· ≤ ·))
    rwa [hcard S hS] at this
  · have := r2Query_cost hB hb τ hR (S.sort (· ≤ ·)) (ups h) l r
    rwa [hcard S hS] at this
  · have key : ∀ t < T, average (pivotSpace a₀.length τ T δ) (fun S => assignStepsAt P τ B R a₀ adv S t) ≤
        assignBound B (sampleSize a₀.length τ (a₀.length * T / δ)) ca +
          ((a₀.length : ℝ) / R + 2 + δ) * sampleSize a₀.length τ (a₀.length * T / δ) / a₀.length *
            rebuildBound a₀.length cb := by
      intro t ht
      refine average_le hP (blockCapped_exact τ hB a₀) hn hδ adv hadv ht R _ _ _ fun S hS => ?_
      rw [assignStepsAt, r2Ans_eq hP τ B hR]
      cases ho : opAt adv (answerPivots P.toOneSided (blockCapped τ B a₀) a₀ S) t with
      | qry l r => exact Nat.zero_le _
      | upd x v => exact hassign S hS _ x v
    exact ⟨key, average_sum_le _ _ T _ key⟩

/-- **All operations.** On average over the sample, the first `T` operations (queries and assignments, in any mixture
chosen by the adversary) take at most `T` times the larger of the two bounds without rebuilds, plus the rebuilds. -/
theorem r2_total (P : PrefixAlg) (hP : P.toOneSided.Exact) (a₀ : Arr) {n cb ca cq : ℕ} (hn : a₀.length = n)
    (hb : P.Bounds n cb ca cq) (T : ℕ) (δ : ℝ) (hδ : 0 < δ) (τ B R : ℕ) (hB : 1 ≤ B) (hR : 1 ≤ R) {s : ℕ}
    (hs : s = sampleSize n τ (n * T / δ)) (h0 : 0 < n) (adv : List ℕ → AOp)
    (hadv : ∀ seen, Valid5 a₀ (adv seen)) :
    average (pivotSpace n τ T δ)
      (fun S => ∑ t ∈ range T, (assignStepsAt P τ B R a₀ adv S t + queryStepsAt P τ B R a₀ adv S t)) ≤
      T * ((max (assignBound B s ca) (queryBound n B τ s cq) : ℕ) + ((n : ℝ) / R + 2 + δ) * s / n * rebuildBound n cb) := by
  have H := (r2_time P hP a₀ hn hb T δ hδ τ B R hB hR hs).2.1
  subst hn hs
  refine average_sum_le _ _ T _ fun t ht => ?_
  refine average_le hP (blockCapped_exact τ hB a₀) h0 hδ adv hadv ht R _ _ _ fun S hS => ?_
  rw [assignStepsAt, queryStepsAt, r2Ans_eq hP τ B hR]
  cases ho : opAt adv (answerPivots P.toOneSided (blockCapped τ B a₀) a₀ S) t with
  | qry l r =>
    have := ((H S hS).2 (hist adv (answerPivots P.toOneSided (blockCapped τ B a₀) a₀ S) t)).1 l r
    simp only [assignSteps, querySteps, Nat.zero_add]
    exact (this.trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
  | upd x v =>
    have := ((H S hS).2 (hist adv (answerPivots P.toOneSided (blockCapped τ B a₀) a₀ S) t)).2 x v
    simp only [assignSteps, querySteps, Nat.add_zero]
    exact this.trans (Nat.add_le_add_right (le_max_left _ _) _)

end RangeLIS.PivotAlg
