import RangeLIS.KTreeQuery
import RangeLIS.EndToEnd

/-!
# R5: the capped kernel tree in R1's design (KS21 copies at the pivots)

`solution/kernel_tree/DESIGN.md` §6. The capped part is the tree of R4 (`kQuery` after `kRun`);
the pivots are R1's (`end_to_end_rebuild`, `RangeLIS/EndToEnd.lean`: the KS21 basket model,
maximum over residues, edit budget `2g < w`). Not conditional on `results/sqrt-lis`.
-/

namespace RangeLIS

open RangeLIS.Basket

/-- **R5, end to end.** The tree built for `a₀` and run through `ops`, queried at `[l, r]`,
combined with R1's pivot estimates (copies within their edit budget, pivots untouched since their
instances were built), returns the exact range LIS under RESULT's premise. -/
theorem tk_end_to_end (τ w : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ))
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
    combine (kQuery τ ks.length (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length)))
        a₀.length l r) S (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) =
      rangeLis (opsApply a₀ ops) l r := by
  rw [kQuery_run τ hks a₀ ops hall hlr hr]
  exact end_to_end_rebuild (opsApply a₀ ops) base opz w τ l r S
    (by rw [length_opsApply]; omega) hcur havoid hwR hwL h

end RangeLIS
