import RangeLIS.TTreeRun
import RangeLIS.KTreeQuery
import RangeLIS.EndToEnd

/-!
# R6, R7: the transposed capped tree in the pivot design, end to end (goal 3)

The designs of R4 (√N instances at the pivots, `r4_end_to_end`) and R5 (KS21 copies,
`tk_end_to_end`) with the capped answer taken from the transposed tree's root, one count
(`ttQuery` after `ttRun`), instead of R4's fold over canonical nodes (`kQuery`). Pivots,
combination and the premise ("the answer is at most `τ`, or the sample meets a maximum chain")
are unchanged; the one-sided structure enters through `OneSided.Exact` (for the √N structure:
`sqrtPrefix_exact`, `RangeLIS/Link.lean`), resp. the KS21 basket model with its edit budget.

As in R4, the structure starts from the true kernels of `a₀` (`kBuild`; preprocessing is not
modelled), every key of every intermediate array must lie in the universe `ks` (`hall`), and
`ksB` covers `B` (`TTCover`). Not modelled: probability, the adversary, time, the shape changes
of the weight-balanced tree (see `TTreeDefs.lean`).

* `tt_capped_promise`: the capped structure alone with `τ = T + 1` answers every query whose
  LIS is at most `T` exactly and reports every other query as `T + 1` (PROOF.md §4 Corollary).
* `tt_end_to_end`, `tt_le`: R6's design (any exact one-sided structure); `tt_r6_correct`: for a
  family exact at every block size (shape of `r4b_correct`).
* `tt_ks21_end_to_end`: R7's design (KS21 copies, maximum over residues, `2g < w`).
-/

namespace RangeLIS

open RangeLIS.Basket

/-- The transposed structure started from `a₀`'s true kernels, after the run `ops`. -/
abbrev ttState (τ : ℕ) (ks ksB : List Key) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : STree :=
  ttRun τ ks ksB a₀ ops (kBuild τ ksB (posTree (ttArr ks a₀) 0 ks.length))

theorem tt_query_state (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (l r : ℕ) (hr : r < a₀.length) :
    ttQuery (ttState τ ks ksB a₀ ops) ksB l r = min (rangeLis (opsApply a₀ ops) l r) τ :=
  tt_query_run τ hks hksB hcov a₀ ops hall (by rw [← ttArr_length ks a₀]; exact kBuild_true _ _ _)
    l r hr

/-- **Capped answers** (PROOF.md §4, Corollary): with cap `T + 1`, a query whose LIS is at most
`T` is answered exactly, and every other query is answered `T + 1` (i.e. "more than `T`"). -/
theorem tt_capped_promise (T : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (l r : ℕ) (hr : r < a₀.length) :
    (rangeLis (opsApply a₀ ops) l r ≤ T →
        ttQuery (ttState (T + 1) ks ksB a₀ ops) ksB l r = rangeLis (opsApply a₀ ops) l r) ∧
      (T < rangeLis (opsApply a₀ ops) l r →
        ttQuery (ttState (T + 1) ks ksB a₀ ops) ksB l r = T + 1) := by
  rw [tt_query_state (T + 1) hks hksB hcov a₀ ops hall l r hr]
  constructor <;> intro h <;> omega

/-- **R6 end to end** (`tt_end_to_end`): the pivot design with the transposed capped tree is
exact for every cap `τ`, every exact one-sided structure and every sample meeting the premise
(pivots possibly rebuilt: `base z`, `opz z` as in `r4_end_to_end`). -/
theorem tt_end_to_end (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks ksB : List Key}
    (hks : ks.Pairwise (· < ·)) (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB)
    (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (ttQuery (ttState τ ks ksB a₀ ops) ksB l r) S (opsApply a₀ ops) l r
        (fun z => pivotEst O (base z) (opz z) l r z) =
      rangeLis (opsApply a₀ ops) l r := by
  rw [tt_query_state τ hks hksB hcov a₀ ops hall l r hr]
  exact r2_end_to_end_rebuild O hO (opsApply a₀ ops) base opz τ l r S
    (by rw [length_opsApply]; omega) hcur havoid h

/-- **R6, soundness**: whatever the sample and the cap, the answer never exceeds the range LIS
(pivots built on `a₀` that no assignment touched). -/
theorem tt_le (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks ksB : List Key}
    (hks : ks.Pairwise (· < ·)) (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB)
    (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (l r : ℕ) (S : Finset ℕ) (hlr : l ≤ r) (hr : r < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z) :
    combine (ttQuery (ttState τ ks ksB a₀ ops) ksB l r) S (opsApply a₀ ops) l r
        (pivotEst O a₀ ops l r) ≤ rangeLis (opsApply a₀ ops) l r := by
  rw [tt_query_state τ hks hksB hcov a₀ ops hall l r hr]
  exact r2_le O hO a₀ ops τ l r S (by omega) havoid

/-- **R6 at its block size** (shape of `r4b_correct`): for a family of one-sided structures exact
at every positive block size (for the √N structure with Lemma G: `DynLIS.prefixV_exactCore`),
the answer is exact at every block size `bs > 0`, in particular `⌈n^{2−2a}⌉`, and every cap. -/
theorem tt_r6_correct (O : ℕ → OneSided) (hO : ∀ bs, 0 < bs → (O bs).Exact) (bs : ℕ)
    (hbs : 0 < bs) (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (ttQuery (ttState τ ks ksB a₀ ops) ksB l r) S (opsApply a₀ ops) l r
        (fun z => pivotEst (O bs) (base z) (opz z) l r z) =
      rangeLis (opsApply a₀ ops) l r :=
  tt_end_to_end (O bs) (hO bs hbs) τ hks hksB hcov a₀ ops hall base opz l r S hlr hr hcur havoid h

/-- **R7 end to end** (`tt_ks21_end_to_end`, shape of `tk_end_to_end`): KS21 copies at the
pivots (maximum over residues, edit budget `2g < w`), the transposed capped tree. -/
theorem tt_ks21_end_to_end (τ w : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (hwR : ∀ z ∈ S, 2 * (runI ⟨maskR (base z) z (pv (base z) z), w, 0⟩
      ((opz z).map (maskOpR z (pv (base z) z)))).2 < w)
    (hwL : ∀ z ∈ S, 2 * (runI ⟨revNeg (maskL (base z) z (pv (base z) z)), w, 0⟩
      (opsL (base z).length z (pv (base z) z) (opz z))).2 < w)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (ttQuery (ttState τ ks ksB a₀ ops) ksB l r) S (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) =
      rangeLis (opsApply a₀ ops) l r := by
  rw [tt_query_state τ hks hksB hcov a₀ ops hall l r hr]
  exact end_to_end_rebuild (opsApply a₀ ops) base opz w τ l r S
    (by rw [length_opsApply]; omega) hcur havoid hwR hwL h

end RangeLIS
