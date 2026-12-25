import RangeLIS.SharedCapPass
import RangeLIS.StaticCapCost
import RangeLIS.StaticCapKer

/-!
# The two-pointer pass on SO's views of a TT node

Added 2026-11-18 (agent "sharedcap"), NEEDS REVIEW. Definitions: `SharedCapDefs.lean`.

* `view_deaths_grid`: SO's row view of a correct uncapped kernel (`NodeInv τ' D`, `τ' ≥ |D|`)
  over the node's own grid labels `p.1 + 1` (sparse; positions `< n`) carries
  `kPhi (posC τ' D) n` with `none ↦ n + 1`.
* **`tpPass_nodeInv`**: on those views the pass returns TT's capped node rows
  `(p.1 + 1, kPhi (posC τ D) n (p.1 + 1))`, for every `τ`, i.e. `scNode`'s output.
* **`tpNode_eq_scNode`** (no hypotheses): the node build with the pass returns exactly
  `scNode`'s output; `tpNode_correct`, `tpNode_kerOK` follow.
* `tpNode_capExtract`: the capped compact deaths of the pass are what `capExtract` returns.
* **`tpPass_cost_so`**: on SO's views of a node of `m` elements the pass costs `≤ 5m + 2`.
* `tpNode_cost`: `≤ (sKernel …).2 + 12m + 3`; `tpNode_cost_le`: `≤ 84 (m+1) (⌊log₂ m⌋+1)²`.
-/

namespace RangeLIS

open SC

namespace SH

theorem cntP_one {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) {q : Pt} (hq : q ∈ D) :
    cntP D q.1 (q.1 + 1) = 1 := by
  have hf : D.filter (inPos q.1 (q.1 + 1)) = [q] := by
    rw [← filter_label_eq (nodup_fst hD) hq]
    exact List.filter_congr fun x _ => by simp only [inPos]; congr 1; apply propext; omega
  simp [cntP, hf]

theorem posC_uncap {τ' : ℕ} (τ : ℕ) {D : List Pt} (hτ' : D.length ≤ τ') (a b : ℕ) :
    min (posC τ' D a b) τ = posC τ D a b := by
  unfold posC
  rw [min_eq_left ((SD.lis_le_length _).trans (by
    rw [List.length_map]; exact (List.length_filter_le _ _).trans hτ'))]

end SH

open SH in
/-- **SO's row view over grid labels.** -/
theorem view_deaths_grid {τ' n : ℕ} {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) {RK : View × View} (h : NodeInv τ' D RK) :
    ∀ e ∈ RK.1, e.2.getD (n + 1) = kPhi (posC τ' D) n e.1 := by
  set C := posC τ' D with hC
  have hkw : KWin n C := posC_kwin τ' hD n
  have hnd : (RK.1.map Prod.fst).Nodup := by rw [h.rows]; exact SD.nodup_of_lt (SD.labs_pairwise hD)
  intro e he
  have hs : e.1 ∈ labs D := h.rows ▸ List.mem_map_of_mem he
  obtain ⟨q, hq, hqs⟩ := List.mem_map.1 hs
  have hqn := hn q hq
  obtain ⟨s, o⟩ := e
  simp only at hqs ⊢
  subst hqs
  have hrow := rsum_row hnd he
  simp only at hrow
  have hone := cntP_one hD hq
  have hd : ∀ b, q.1 + 1 ≤ b → b ≤ n →
      (oLt o (b + 1) = true ↔ C (q.1 + 1 - 1) b ≤ C (q.1 + 1) b) := by
    intro b hsb hbm
    have r1 := h.rsum_eq q.1 b
    have r2 := h.rsum_eq (q.1 + 1) b
    have h1 := hrow (b + 1)
    have c1 := SD.cntP_split D (show q.1 ≤ q.1 + 1 by omega) hsb
    have k1 : C q.1 b ≤ cntP D q.1 b := posC_le_cntP τ' D q.1 b
    have k2 : C (q.1 + 1) b ≤ cntP D (q.1 + 1) b := posC_le_cntP τ' D (q.1 + 1) b
    have st := hkw.stepL q.1 b (by omega) hbm
    simp only [Nat.add_sub_cancel]
    unfold dfc at r1 r2
    rw [← hC] at r1 r2
    rw [hone] at c1
    obtain ⟨st1, st2⟩ := st
    generalize C q.1 b = X at *
    generalize C (q.1 + 1) b = Y at *
    generalize rsum RK.1 (q.1 + 1 + 1) (b + 1) = Z at *
    generalize rsum RK.1 (q.1 + 1) (b + 1) = W at *
    generalize cntP D q.1 b = P at *
    generalize cntP D (q.1 + 1) b = Q at *
    by_cases ho : oLt o (b + 1) <;>
      simp only [ho, ite_true, ite_false, true_iff, false_iff, Bool.false_eq_true] at h1 ⊢ <;>
      omega
  have hge : oLt o (q.1 + 1) = false := by
    have r1 := h.rsum_eq q.1 q.1
    have r2 := h.rsum_eq (q.1 + 1) q.1
    rw [dfc_diag _ _ le_rfl] at r1
    rw [dfc_diag _ _ (by omega)] at r2
    have h1 := hrow (q.1 + 1)
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    simp only [hc, ↓reduceIte] at h1
    omega
  rcases o with _ | c
  · refine (kPhi_eq_of (Or.inl rfl) fun b h1 _ h3 hP => ?_).symm
    have := (hd b h1 h3).2 hP
    simp [oLt] at this
  · have hcm : c ≤ n := by
      have h1 := (h.transp _ c).1 he
      have h2 : c ∈ labs D := by rw [← h.cols]; exact List.mem_map_of_mem h1
      obtain ⟨p, hp, hpc⟩ := List.mem_map.1 h2
      have := hn p hp; omega
    have hsc : q.1 + 1 ≤ c := by simp [oLt] at hge; omega
    simp only [Option.getD_some]
    refine (kPhi_eq_of (Or.inr ⟨hsc, hcm, (hd c hsc hcm).1 (by simp [oLt])⟩)
      fun b h1 h2 h3 hP => ?_).symm
    have := (hd b h1 h3).2 hP
    simp [oLt] at this; omega

/-- **The pass on SO's views of a node.** For `D` in position order with positions `< n` and
any correct uncapped kernel `RK` of `D` (`NodeInv τ' D RK`, `τ' ≥ |D|`, as SO's `kern` and
`ant` produce it), the pass returns TT's τ-capped node rows, for every `τ`. -/
theorem tpPass_nodeInv (τ : ℕ) {τ' n : ℕ} {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) (hτ' : D.length ≤ τ') {RK : View × View} (h : NodeInv τ' D RK) :
    (tpPass τ n RK.1 RK.2).1 = D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1))) := by
  have hlab : ∀ e ∈ RK.1, 1 ≤ e.1 ∧ e.1 ≤ n := fun e he => by
    have hs : e.1 ∈ labs D := h.rows ▸ List.mem_map_of_mem he
    obtain ⟨q, hq, hqs⟩ := List.mem_map.1 hs
    have := hn q hq; omega
  have habs : ∀ b, 1 ≤ b → b ≤ n → b ∉ RK.1.map Prod.fst → ∀ a, a < b →
      posC τ' D a b = posC τ' D a (b - 1) := by
    intro b _ _ hb a _
    rw [h.rows] at hb
    exact (posC_absent_col τ' D (fun p hp he => hb (List.mem_map.2 ⟨p, hp, he⟩)) a).symm
  rw [tpPass_capped (posC_kwin τ' hD n) τ (by rw [h.rows]; exact SD.labs_pairwise hD)
    (h.cols.trans h.rows.symm) hlab habs (view_deaths_grid hD hn h) h.transp]
  have e1 : RK.1.map (fun e => (e.1, kPhi (fun a b => min (posC τ' D a b) τ) n e.1)) =
      (RK.1.map Prod.fst).map (fun s => (s, kPhi (posC τ D) n s)) := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, SH.posC_uncap τ hτ']
  rw [e1, h.rows, labs, List.map_map]
  rfl

theorem tpPass_nodeInv_scNode (τ : ℕ) {τ' n : ℕ} {D : List Pt}
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hn : ∀ p ∈ D, p.1 < n) (hτ' : D.length ≤ τ')
    {RK : View × View} (h : NodeInv τ' D RK) :
    (tpPass τ n RK.1 RK.2).1 = (scNode τ n D).1 := by
  rw [tpPass_nodeInv τ hD hn hτ' h, scNode_correct τ n hD hn]

/-- SO's kernel of the compact array is a correct kernel of the compact points. -/
theorem sKernel_cpts (D : List Pt) : NodeInv D.length (cpts D) (sKernel (scArr D)).1 := by
  have hinv := sKernel_inv (scArr D)
  rw [pts_scArr, scArr_length] at hinv
  exact hinv

theorem cpts_pos (D : List Pt) : ∀ p ∈ cpts D, p.1 < D.length := by
  intro p hp
  have : p.1 ∈ (cpts D).map Prod.fst := List.mem_map_of_mem hp
  rw [cpts_map_fst] at this
  simpa using this

/-- The compact capped deaths of the pass (the analogue of `scCompact`). -/
theorem tpNode_compact (τ : ℕ) (D : List Pt) :
    (tpPass τ D.length (sKernel (scArr D)).1.1 (sKernel (scArr D)).1.2).1.map Prod.snd =
      scCompact τ D := by
  rw [tpPass_nodeInv τ (cpts_pairwise D) (cpts_pos D) (cpts_length D).le (sKernel_cpts D),
    scCompact_eq, List.map_map]
  apply List.ext_getElem
  · simp [cpts_length]
  · intro j h1 _
    have hj : j < D.length := by simpa [cpts_length] using h1
    have hjc : j < (cpts D).length := by rw [cpts_length]; exact hj
    have : (cpts D)[j].1 = j := by
      have := congrArg (fun l => l[j]?) (cpts_map_fst D)
      simpa [List.getElem?_eq_getElem hjc, hj] using this
    simp [this, Nat.add_comm]

/-- The pass's compact deaths are `capExtract`'s output on SO's window function. -/
theorem tpNode_capExtract (τ : ℕ) (D : List Pt) :
    (tpPass τ D.length (sKernel (scArr D)).1.1 (sKernel (scArr D)).1.2).1.map Prod.snd =
      (capExtract (soH (sBuild (scArr D)).1) (kPhi (soH (sBuild (scArr D)).1) D.length)
        D.length τ).1 := by
  rw [tpNode_compact, scCompact_eq_capExtract]

/-- **The node build with the pass is `scNode`** (same output, for every `τ`, `n`, `D`). -/
theorem tpNode_eq_scNode (τ n : ℕ) (D : List Pt) : (tpNode τ n D).1 = (scNode τ n D).1 := by
  have hs : (scNode τ n D).1 = (D.map (fun p => p.1 + 1)).zip ((scCompact τ D).map
      (scTr (D.map (fun p => p.1 + 1)).toArray D.length n)) := rfl
  rw [hs, ← tpNode_compact, List.map_map]
  rfl

theorem tpNode_correct (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) :
    (tpNode τ n D).1 = D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1))) := by
  rw [tpNode_eq_scNode, scNode_correct τ n hD hn]

theorem tpNode_kerOK (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) :
    KerOK τ n D (rowPhi (tpNode τ n D).1) (colLam (tpNode τ n D).1) := by
  rw [tpNode_eq_scNode]; exact scNode_kerOK τ n hD hn

/-! ### Counts -/

theorem sKernel_cpts_len (D : List Pt) :
    (sKernel (scArr D)).1.1.length = D.length ∧ (sKernel (scArr D)).1.2.length = D.length := by
  have h := sKernel_cpts D
  have e1 := congrArg List.length h.rows
  have e2 := congrArg List.length h.cols
  simp only [List.length_map, labs, cpts_length] at e1 e2
  exact ⟨e1, e2⟩

/-- **The capping pass on SO's views of a node of `m` elements: `≤ 5m + 2` steps.** -/
theorem tpPass_cost_so (τ : ℕ) (D : List Pt) :
    (tpPass τ D.length (sKernel (scArr D)).1.1 (sKernel (scArr D)).1.2).2 ≤ 5 * D.length + 2 := by
  have := tpPass_cost τ D.length (sKernel (scArr D)).1.1 (sKernel (scArr D)).1.2
  rw [(sKernel_cpts_len D).1, (sKernel_cpts_len D).2] at this
  omega

theorem tpNode_cost (τ n : ℕ) (D : List Pt) :
    (tpNode τ n D).2 ≤ (sKernel (scArr D)).2 + 12 * D.length + 3 := by
  have := tpPass_cost_so τ D
  simp only [tpNode]
  omega

/-- The whole node with the pass: `≤ 84 (m+1)(⌊log₂ m⌋+1)²` (SO's kernel dominates). -/
theorem tpNode_cost_le (τ n : ℕ) (D : List Pt) :
    (tpNode τ n D).2 ≤ 84 * (D.length + 1) * (Nat.log 2 D.length + 1) ^ 2 := by
  have h1 := tpNode_cost τ n D
  obtain ⟨hk, _, hP⟩ := sKernel_cost (scArr D)
  rw [scArr_length] at hk hP
  have hL : 1 ≤ Nat.log 2 D.length + 1 := by omega
  generalize (sPts (scArr D)).1.length = P at hk hP
  generalize Nat.log 2 D.length + 1 = L at hk h1 hL ⊢
  generalize (sKernel (scArr D)).2 = k at hk h1
  generalize (tpNode τ n D).2 = t at h1 ⊢
  generalize D.length = m at hk hP h1 ⊢
  have b0 : L ≤ L ^ 2 := by nlinarith
  have b1 : P * L ≤ m * L := Nat.mul_le_mul_right L hP
  have b2 : m * L ≤ m * L ^ 2 := Nat.mul_le_mul_left m b0
  have a1 : P * L ≤ m * L ^ 2 := b1.trans b2
  have b3 : P * (L + 1) * L ≤ m * (2 * L) * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul hP (by omega))
  have a2 : P * (L + 1) * L ≤ 2 * m * L ^ 2 := by
    calc P * (L + 1) * L ≤ m * (2 * L) * L := b3
      _ = 2 * m * L ^ 2 := by ring
  have a3 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  nlinarith

end RangeLIS
