import RangeLIS.KTreeUnivRun
import RangeLIS.KTreeR1

/-!
# R5 with keys arriving online, and R5's soundness

R5 (`solution/kernel_tree/DESIGN.md` §6) is the capped kernel tree of R4 with R1's pivots (KS21
basket copies of the two one-sided instances of each sampled pivot, `RangeLIS/EndToEnd.lean`).
`tk_end_to_end` (`RangeLIS/KTreeR1.lean`) states it over a key universe `ks` fixed in advance
(hypotheses `hks`, `hall`). Here the capped part is the online structure of
`RangeLIS/KTreeUnivDefs.lean` (`kOnline` from `kOnInit`: each assignment moves the stored tree to
the local universe of that step and runs `kStep` there), so no universe and no hypothesis on the
keys of the run appear. The pivot side is unchanged: it is R1's deterministic shadow (the
maximum `maxRes` over **all** `w` residues, each pivot with its own base array and op suffix,
budgets `hwR`, `hwL` per instance). The random residues are in `RangeLIS/AdaptiveR5.lean`.

* `tk_end_to_end_online`: `tk_end_to_end` for the online structure (glue: `kOnline_query` and
  `end_to_end_rebuild`).
* `tk_le_online`, `tk_le`: **soundness** (AGENT_REVIEW11 S2): with the same pivot bookkeeping
  (`hcur`, `havoid`) but **no edit budget and no premise**, the combined answer never exceeds the
  range LIS. Every basket copy answers a lower bound (`answer_le` through the instances), whatever
  its residue, failed or not; so does `maxRes`, and `combine_le` closes it. Unlike `r4_le`, the
  pivot bookkeeping may include rebuilds (`base z` need not be `a₀`), which covers finding MC5's
  case for R5.

Nothing here is new trusted surface: no new definitions; the statements use `kOnline`,
`kOnInit` (KTreeUnivDefs), `maxRes`, `pv`, `opsL` (EndToEnd) and `combine` (Pivot).
-/

namespace RangeLIS

open RangeLIS.Basket

/-- Every residue's left copy, hence `maxRes`, is at most `P_z(l)` of the current array. -/
theorem maxRes_left_le (b : Arr) (z : ℕ) (v : ℤ) (w l : ℕ) (p : List (ℕ × Option ℤ))
    (hl : l < b.length) :
    maxRes (revNeg (maskL b z v)) w (opsL b.length z v p) (b.length - 1 - l) ≤
      leftLis (opsApply b p) v l z := by
  apply foldr_max_le
  intro x hx
  obtain ⟨res, -, rfl⟩ := List.mem_map.1 hx
  exact left_instance_le b z v w res l p hl

/-- Every residue's right copy, hence `maxRes`, is at most `R_z(r)` of the current array. -/
theorem maxRes_right_le (b : Arr) (z : ℕ) (v : ℤ) (w r : ℕ) (p : List (ℕ × Option ℤ)) :
    maxRes (maskR b z v) w (p.map (maskOpR z v)) r ≤ rightLis (opsApply b p) v z r := by
  apply foldr_max_le
  intro x hx
  obtain ⟨res, -, rfl⟩ := List.mem_map.1 hx
  exact right_instance_le b z v w res r p

/-- R1's pivot side is sound for any capped lower bound: with per-pivot bases replaying to the
current array and op suffixes avoiding their pivot, no budget, no premise. -/
theorem r1_pivots_le (cur : Arr) (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (w capped l r : ℕ)
    (S : Finset ℕ) (hl : l < cur.length) (hcap : capped ≤ rangeLis cur l r)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = cur)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z) :
    combine capped S cur l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) ≤
      rangeLis cur l r := by
  have hpv : ∀ z ∈ S, ∀ v, get cur z = some v → pv (base z) z = v := by
    intro z hz v hv
    rw [← hcur z hz, get_opsApply_avoid z (opz z) (base z) (havoid z hz)] at hv
    simp [pv, hv]
  refine combine_le capped cur l r S _ _ (fun z hz v _ _ hv => ?_) (fun z hz v _ _ hv => ?_) hcap
  · have hlb : l < (base z).length := by
      rw [← length_opsApply (base z) (opz z), hcur z hz]; exact hl
    have := maxRes_left_le (base z) z (pv (base z) z) w l (opz z) hlb
    rw [hcur z hz] at this
    rw [← hpv z hz v hv]; exact this
  · have := maxRes_right_le (base z) z (pv (base z) z) w r (opz z)
    rw [hcur z hz] at this
    rw [← hpv z hz v hv]; exact this

/-- **R5 end to end, keys online.** As `tk_end_to_end`, for the online capped structure: no key
universe and no hypothesis on the keys of the run. The pivot side is R1's (maximum over all `w`
residues, per-instance budgets `2g < w`, per-pivot base arrays). -/
theorem tk_end_to_end_online (τ w : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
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
    combine (kQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r) S
        (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) =
      rangeLis (opsApply a₀ ops) l r := by
  rw [(kOnline_query τ a₀ ops hlr hr).1]
  exact end_to_end_rebuild (opsApply a₀ ops) base opz w τ l r S
    (by rw [length_opsApply]; omega) hcur havoid hwR hwL h

/-- **R5 soundness, keys online.** With the pivot bookkeeping of `tk_end_to_end_online` but no edit
budget and no premise, the answer never exceeds the range LIS. -/
theorem tk_le_online (τ w : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z) :
    combine (kQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r) S
        (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) ≤
      rangeLis (opsApply a₀ ops) l r := by
  rw [(kOnline_query τ a₀ ops hlr hr).1]
  exact r1_pivots_le (opsApply a₀ ops) base opz w _ l r S (by rw [length_opsApply]; omega)
    (min_le_left _ _) hcur havoid

/-- **R5 soundness, fixed universe.** As `tk_le_online`, for the tree of `tk_end_to_end`. -/
theorem tk_le (τ w : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z) :
    combine (kQuery τ ks.length (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length)))
        a₀.length l r) S (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) ≤
      rangeLis (opsApply a₀ ops) l r := by
  rw [kQuery_run τ hks a₀ ops hall hlr hr]
  exact r1_pivots_le (opsApply a₀ ops) base opz w _ l r S (by rw [length_opsApply]; omega)
    (min_le_left _ _) hcur havoid

end RangeLIS
