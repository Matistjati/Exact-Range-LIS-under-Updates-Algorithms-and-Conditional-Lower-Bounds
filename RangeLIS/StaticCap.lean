import RangeLIS.StaticCapBasic

/-!
# A transposed-tree node's capped kernel from SO and the saturation sweep: correctness

Added 2026-11-18 (agent "staticcap"), NEEDS REVIEW. Definitions: `StaticCapDefs.lean`;
coordinate lemmas: `StaticCapBasic.lean`.

* `scIndex_idx`, `scIndex_cost`: `scIndex` is `sBuild` (same index; count `+ m`).
* `view_deaths` (**SO's representation**): the row view of a correct kernel (`NodeInv`, SO's
  invariant, as `sKernel_inv` proves it) of the compact points, read with `none ↦ m + 1`, is
  the list of uncapped deaths `kPhi (posC m (cpts D)) m s`, `s = 1..m`.
* `soH_eq`: the window function the sweep queries (one `sQuery` per non-empty window) is the
  uncapped compact position matrix on the grid `0..m`.
* `cSeek_fst`, `cSweep_fst`: the costed sweep returns exactly `capSeek`/`capSweep`'s values.
* `scCompact_eq_capExtract` (**the connection**): the capped compact deaths `scNode` computes
  are `capExtract` run on SO's window function and SO's own uncapped kernel, and equal the
  capped compact kernel.
* `scNode_correct` (**main**): for `D` in position order with positions `< n`, every `τ`
  (also `0` and `> m`), the output is `(p.1 + 1, kPhi (posC τ D) n (p.1 + 1))` for every
  element `p` of `D`, in order: the row part of `KerOK τ n D` (`TTreeRealDefs.lean`) at the
  present rows. `scNode_rowPhi`: read as a function (`rowPhi`, absent rows die at once) it is
  `kPhi (posC τ D) n` on the whole grid `1..n`.
-/

namespace RangeLIS

open SC

/-! ### `scIndex` is `sBuild` -/

theorem scIndex_idx (a : Arr) : (scIndex a).1.1 = (sBuild a).1 := rfl

theorem scIndex_deaths (a : Arr) :
    (scIndex a).1.2 = (sKernel a).1.1.map (fun e => e.2.getD (a.length + 1)) := by
  simp [scIndex]

theorem scIndex_cost (a : Arr) : (scIndex a).2 = (sBuild a).2 + (sKernel a).1.1.length := by
  simp [scIndex, sBuild]

/-! ### SO's row view is the uncapped death list -/

namespace SC

/-- In a list with distinct labels, the entries with the label of `e` are `[e]`. -/
theorem filter_label_eq {α : Type} {R : List (ℕ × α)} (hR : (R.map Prod.fst).Nodup) {e : ℕ × α}
    (he : e ∈ R) : R.filter (fun x => decide (x.1 = e.1)) = [e] := by
  induction R with
  | nil => simp at he
  | cons x R ih =>
    rw [List.map_cons, List.nodup_cons] at hR
    rcases List.mem_cons.1 he with rfl | he'
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro y hy hy'
      simp only [decide_eq_true_eq] at hy'
      exact hR.1 (hy' ▸ List.mem_map_of_mem hy)
    · have hne : x.1 ≠ e.1 := fun h => hR.1 (h ▸ List.mem_map_of_mem he')
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih hR.2 he'

/-- One row of a row view. -/
theorem rsum_row {R : View} (hR : (R.map Prod.fst).Nodup) {e : ℕ × Option ℕ} (he : e ∈ R)
    (k : ℕ) : rsum R e.1 k = rsum R (e.1 + 1) k + (if oLt e.2 k then 1 else 0) := by
  unfold rsum
  rw [len_filter_split R _ (fun x => decide (x.1 = e.1) && oLt x.2 k)
    (fun x => decide (e.1 + 1 ≤ x.1) && oLt x.2 k)
    (fun x _ => by
      by_cases h1 : x.1 = e.1 <;> by_cases h2 : e.1 + 1 ≤ x.1 <;> simp [h1, h2] <;> omega)
    (fun x _ => by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  have : R.filter (fun x => decide (x.1 = e.1) && oLt x.2 k) =
      (R.filter (fun x => decide (x.1 = e.1))).filter (fun x => oLt x.2 k) := by
    rw [List.filter_filter]; exact List.filter_congr fun x _ => Bool.and_comm _ _
  rw [this, filter_label_eq hR he]
  by_cases h : oLt e.2 k <;> simp [h, Nat.add_comm]

theorem labs_cpts (D : List Pt) : labs (cpts D) = List.range' 1 D.length := by
  unfold labs
  rw [show (fun p : Pt => p.1 + 1) = (fun x => 1 + x) ∘ Prod.fst from
    funext fun p => Nat.add_comm _ _, ← List.map_map, cpts_map_fst, List.map_add_range']

theorem cntP_cpts (D : List Pt) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.length) :
    cntP (cpts D) a b = b - a := by
  unfold cntP inPos
  have hf := len_filter_fst (cpts D) (fun i => decide (a ≤ i ∧ i < b))
  rw [hf, cpts_map_fst]
  have e : List.range' 0 D.length =
      List.range' 0 a ++ List.range' a (b - a) ++ List.range' b (D.length - b) := by
    have e1 : List.range' 0 a ++ List.range' a (b - a) = List.range' 0 b := by
      have := List.range'_append_1 (s := 0) (m := a) (n := b - a)
      rwa [Nat.zero_add, Nat.add_sub_cancel' hab] at this
    have e2 : List.range' 0 b ++ List.range' b (D.length - b) = List.range' 0 D.length := by
      have := List.range'_append_1 (s := 0) (m := b) (n := D.length - b)
      rwa [Nat.zero_add, Nat.add_sub_cancel' hb] at this
    rw [e1, e2]
  rw [e, List.filter_append, List.filter_append,
    List.filter_eq_nil_iff.2 (fun i hi => by simp [List.mem_range'] at hi ⊢; omega),
    List.filter_eq_self.2 (fun i hi => by simp [List.mem_range'] at hi ⊢; omega),
    List.filter_eq_nil_iff.2 (fun i hi => by simp [List.mem_range'] at hi ⊢; omega)]
  simp

end SC

/-- **SO's representation.** The row view of a correct uncapped kernel of the compact points
(SO's invariant `NodeInv`), read with `none ↦ m + 1`, is the uncapped death list. -/
theorem view_deaths (D : List Pt) {RK : View × View}
    (h : NodeInv D.length (cpts D) RK) :
    RK.1.map (fun e => e.2.getD (D.length + 1)) =
      (List.range' 1 D.length).map (kPhi (posC D.length (cpts D)) D.length) := by
  set m := D.length with hm
  set C := posC m (cpts D) with hC
  have hkw : KWin m C := posC_kwin m (cpts_pairwise D) m
  have hrows : RK.1.map Prod.fst = List.range' 1 m := by rw [h.rows, labs_cpts]
  have hnd : (RK.1.map Prod.fst).Nodup := by rw [hrows]; exact List.nodup_range'
  rw [show (List.range' 1 m).map (kPhi C m) = (RK.1.map Prod.fst).map (kPhi C m) by rw [hrows],
    List.map_map]
  apply List.map_congr_left
  intro e he
  have hs : e.1 ∈ List.range' 1 m := hrows ▸ List.mem_map_of_mem he
  rw [List.mem_range'_1] at hs
  obtain ⟨s, o⟩ := e
  simp only at hs ⊢
  have hrow := rsum_row hnd he
  simp only at hrow
  -- the row difference against the deficiency
  have hd : ∀ b, s ≤ b → b ≤ m → (oLt o (b + 1) = true ↔ C (s - 1) b ≤ C s b) := by
    intro b hsb hbm
    have r1 := h.rsum_eq (s - 1) b
    have r2 := h.rsum_eq s b
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at r1
    have h1 := hrow (b + 1)
    have c1 := cntP_cpts D (by omega : s - 1 ≤ b) hbm
    have c2 := cntP_cpts D hsb hbm
    have k1 : C (s - 1) b ≤ cntP (cpts D) (s - 1) b := posC_le_cntP m (cpts D) (s - 1) b
    have k2 : C s b ≤ cntP (cpts D) s b := posC_le_cntP m (cpts D) s b
    have st := hkw.stepL (s - 1) b (by omega) hbm
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at st
    unfold dfc at r1 r2
    change rsum RK.1 s (b + 1) = cntP (cpts D) (s - 1) b - C (s - 1) b at r1
    change rsum RK.1 (s + 1) (b + 1) = cntP (cpts D) s b - C s b at r2
    clear_value C m
    rw [c1] at r1 k1
    rw [c2] at r2 k2
    obtain ⟨st1, st2⟩ := st
    obtain ⟨hs1, -⟩ := hs
    generalize C (s - 1) b = X at *
    generalize C s b = Y at *
    generalize rsum RK.1 (s + 1) (b + 1) = Z at *
    generalize rsum RK.1 s (b + 1) = W at *
    clear * - k1 k2 st1 st2 h1 r1 r2 hs1 hsb
    by_cases ho : oLt o (b + 1) <;>
      simp only [ho, ite_true, ite_false, true_iff, false_iff, Bool.false_eq_true] at h1 ⊢ <;>
      omega
  -- the partner is not left of the row
  have hge : oLt o s = false := by
    have r1 := h.rsum_eq (s - 1) (s - 1)
    have r2 := h.rsum_eq s (s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s), dfc_diag _ _ le_rfl] at r1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s), dfc_diag _ _ (by omega)] at r2
    have h1 := hrow s
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    simp only [hc, ↓reduceIte] at h1
    omega
  rcases o with _ | c
  · apply (kPhi_eq_of (Or.inl rfl) fun b h1 _ h3 hP => ?_).symm
    have := (hd b h1 h3).2 hP
    simp [oLt] at this
  · have hcm : c ≤ m := by
      have h1 := (h.transp s c).1 he
      have h2 : c ∈ List.range' 1 m := by
        rw [← labs_cpts, ← h.cols]; exact List.mem_map_of_mem h1
      rw [List.mem_range'_1] at h2; omega
    have hsc : s ≤ c := by simp [oLt] at hge; omega
    simp only [Option.getD_some]
    refine (kPhi_eq_of (Or.inr ⟨hsc, hcm, (hd c hsc hcm).1 (by simp [oLt])⟩)
      fun b h1 h2 h3 hP => ?_).symm
    have := (hd b h1 h3).2 hP
    simp [oLt] at this; omega

/-! ### The window function of the sweep -/

namespace SC

theorem rangeLis_le_length (a : Arr) (l r : ℕ) : rangeLis a l r ≤ a.length := by
  unfold rangeLis vals seg
  refine (lis_le_length _).trans ((List.length_filterMap_le _ _).trans ?_)
  simp only [List.length_drop, List.length_take]; omega

theorem lis_filter_cpts_le (D : List Pt) (a b : ℕ) :
    lis (((cpts D).filter (inPos a b)).map Prod.snd) ≤ D.length := by
  refine (lis_le_length _).trans ?_
  rw [List.length_map, ← cpts_length D]; exact List.length_filter_le _ _

/-- The uncapped compact matrix capped at `τ` is the capped compact matrix. -/
theorem posC_min_cap (τ : ℕ) (D : List Pt) (a b : ℕ) :
    min (posC D.length (cpts D) a b) τ = posC τ (cpts D) a b := by
  unfold posC
  rw [min_eq_left (lis_filter_cpts_le D a b)]

end SC

theorem soH_eq (D : List Pt) {x b : ℕ} (hb : b ≤ D.length) :
    soH (sBuild (scArr D)).1 x b = posC D.length (cpts D) x b := by
  unfold soH soQ
  split_ifs with h
  · have : (cpts D).filter (inPos x b) = [] := List.filter_eq_nil_iff.2 fun p _ => by
      simp only [inPos, decide_eq_true_eq]; omega
    simp [posC, this, lis_nil]
  · simp only
    rw [static_query_correct]
    have hl := scArr_length D
    have := posC_root D.length (scArr D) (l := x) (r := b - 1) (by omega) (by omega)
    rw [pts_scArr, Nat.sub_add_cancel (by omega)] at this
    rw [this, min_eq_left]
    exact hl ▸ rangeLis_le_length _ _ _

theorem soH_kwin (D : List Pt) : KWin D.length (soH (sBuild (scArr D)).1) :=
  kwin_congr_le (posC_kwin D.length (cpts_pairwise D) D.length) fun _ _ hb => soH_eq D hb

/-! ### The costed sweep returns the sweep's values -/

theorem cSeek_fst (Q : ℕ → ℕ → ℕ × ℕ) (τ s fuel b : ℕ) :
    (cSeek Q τ s fuel b).1 = (capSeek (fun x y => (Q x y).1) τ s fuel b).1 := by
  induction fuel generalizing b with
  | zero => rfl
  | succ fuel ih =>
    simp only [cSeek, capSeek]
    split_ifs
    · rfl
    · exact ih (b + 1)

theorem cSweep_fst (Q : ℕ → ℕ → ℕ × ℕ) (N τ rows s b : ℕ) :
    (cSweep Q N τ rows s b).1 = (capSweep (fun x y => (Q x y).1) N τ rows s b).1 ∧
      (cSweep Q N τ rows s b).2.1 = (capSweep (fun x y => (Q x y).1) N τ rows s b).2.1 := by
  induction rows generalizing s b with
  | zero => exact ⟨rfl, rfl⟩
  | succ rows ih =>
    simp only [cSweep, capSweep, cSeek_fst]
    exact ⟨congrArg _ (ih _ _).1, (ih _ _).2⟩

/-! ### The node -/

/-- The capped compact deaths `scNode` computes (its `cap`). -/
def scCompact (τ : ℕ) (D : List Pt) : List ℕ :=
  List.zipWith min (scIndex (scArr D)).1.2
    (cSweep (soQ (scIndex (scArr D)).1.1) D.length τ D.length 1 1).1

theorem scCompact_eq (τ : ℕ) (D : List Pt) :
    scCompact τ D = (List.range' 1 D.length).map (kPhi (posC τ (cpts D)) D.length) := by
  set H := soH (sBuild (scArr D)).1 with hH
  have hKW : KWin D.length H := soH_kwin D
  have hsw : (cSweep (soQ (scIndex (scArr D)).1.1) D.length τ D.length 1 1).1 =
      (List.range' 1 D.length).map (kSat H D.length τ) :=
    (cSweep_fst _ _ _ _ _ _).1.trans
      (capSweep_correct hKW τ D.length 1 1 (by omega) (kSat_ge H (by omega)))
  have hinv := sKernel_inv (scArr D)
  rw [pts_scArr, scArr_length] at hinv
  have hinf : (scIndex (scArr D)).1.2 = (List.range' 1 D.length).map (kPhi H D.length) := by
    rw [scIndex_deaths, scArr_length, view_deaths D hinv]
    exact List.map_congr_left fun s _ => kPhi_congr_le (fun _ _ hb => (soH_eq D hb).symm) s
  unfold scCompact
  rw [hsw, hinf, List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro s _
  rw [← kPhi_cap_eq_min]
  exact kPhi_congr_le (fun x b hb => by
    show min (H x b) τ = _
    rw [hH, soH_eq D hb, posC_min_cap]) s

/-- **The connection to `capExtract`.** The capped compact deaths are what `capExtract`
returns when run on SO's window function with SO's uncapped deaths. -/
theorem scCompact_eq_capExtract (τ : ℕ) (D : List Pt) :
    scCompact τ D =
      (capExtract (soH (sBuild (scArr D)).1) (kPhi (soH (sBuild (scArr D)).1) D.length)
        D.length τ).1 := by
  rw [capExtract_correct (soH_kwin D), scCompact_eq]
  exact List.map_congr_left fun s _ => kPhi_congr_le (fun x b hb => by
    rw [soH_eq D hb, posC_min_cap]) s |>.symm

/-- **Main.** `scNode` returns, for every element of `D` in position order, its grid label and
its death in the τ-capped position kernel of `D` on the grid `0..n`. -/
theorem scNode_correct (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) :
    (scNode τ n D).1 = D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1))) := by
  have hc := scCompact_eq τ D
  unfold scCompact at hc
  simp only [scNode]
  rw [hc]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < D.length := by simpa using h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range']
    rw [kPhi_transport τ hD hn hj]
    simp only [scTr, Nat.one_mul, Nat.add_comm 1 j]
    split_ifs
    · simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    · rfl

/-- Read as a function on the grid `1..n` (absent rows die at once), the output is the
τ-capped position kernel's death function: the `φ` part of `KerOK τ n D`. -/
theorem scNode_rowPhi (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    rowPhi (scNode τ n D).1 i = kPhi (posC τ D) n i := by
  rw [scNode_correct τ n hD hn]
  unfold rowPhi
  cases hf : (D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1)))).find?
      (fun e => decide (e.1 = i)) with
  | none =>
    rw [List.find?_eq_none] at hf
    simp only [Option.map_none, Option.getD_none]
    refine (kPhi_absent τ D hi1 hin fun p hp he => hf _ (List.mem_map_of_mem hp) ?_).symm
    simpa using he
  | some x =>
    have h1 := List.find?_some hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    simp only [decide_eq_true_eq] at h1
    simp [h1]

end RangeLIS
