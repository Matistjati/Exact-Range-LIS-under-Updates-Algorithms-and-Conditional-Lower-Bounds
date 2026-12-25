import RangeLIS.TreeAlgNodeWin
import RangeLIS.TreeAlgNodeRows
import RangeLIS.BlockCapFold

/-!
# One node of a phase: correctness

`nodeStep_ker`: from stores of the kernels of a node before the phase (`Cold`) and of its two children after it (`Cc`,
`Cu`), `nodeStep` (`TreeAlgDefs.lean`) makes a store of the kernel of the node after the phase (`Cnew`).

Here: which rows are searched (`rowsS`) and why the others keep their deaths (`mixD_eq`); which columns are tested
(`cand`), that each is there once (`cand_nodup`) and that no unmatched column is missing (`mem_cand`); the parts of
`nodeStep` put together (`nodeStep_val`).
-/

namespace RangeLIS.TreeAlg.Node

open Steps SqrtAlg DynLIS

variable {τ n k q : ℕ} {Cold Cnew Cc Cu : ℕ → ℕ → ℕ} {old c u : KS}

/-! ### The searched rows -/

/-- The rows that are searched: `k`, and the rows `s < k` with old death `≥ k`. -/
def rowsS (φ : ℕ → ℕ) (k : ℕ) : List ℕ := k :: xrows φ (k - 1)

theorem mem_rowsS {φ : ℕ → ℕ} {s : ℕ} (hk : 1 ≤ k) : s ∈ rowsS φ k ↔ s = k ∨ (1 ≤ s ∧ s < k ∧ k ≤ φ s) := by
  rw [rowsS, List.mem_cons, mem_xrows]; omega

theorem rowsS_nodup (φ : ℕ → ℕ) (hk : 1 ≤ k) : (rowsS φ k).Nodup :=
  List.nodup_cons.2 ⟨fun h => by have := mem_xrows.1 h; omega, xrows_nodup _ _⟩

/-- The new death of a searched row is at least `k`. -/
theorem rowsS_new (h : NodePhase τ n k Cold Cnew Cc Cu) : ∀ s ∈ rowsS (kPhi Cold n) k,
    1 ≤ s ∧ s ≤ k ∧ k ≤ kPhi Cnew n s := fun s hs => by
  have hk1 := h.hk1
  have hkN := h.hkN
  rcases (mem_rowsS hk1).1 hs with rfl | ⟨h1, h2, h3⟩
  · exact ⟨hk1, le_rfl, kPhi_ge _ (by omega)⟩
  · refine ⟨h1, h2.le, ?_⟩
    by_cases he : kPhi Cold n s = kPhi Cnew n s
    · omega
    · exact (phase_cross_rows h h1 (by omega) (by omega) he).2.2

/-- The rows that are not searched keep their deaths. -/
theorem mixD_eq (h : NodePhase τ n k Cold Cnew Cc Cu) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ n) :
    mixD (rowsS (kPhi Cold n) k) (kPhi Cnew n) (kPhi Cold n) s = kPhi Cnew n s := by
  unfold mixD
  split_ifs with hm
  · rfl
  · by_contra hne
    have hsk : s ≠ k := fun e => hm ((mem_rowsS h.hk1).2 (Or.inl e))
    have := phase_cross_rows h h1 hs hsk hne
    exact hm ((mem_rowsS h.hk1).2 (Or.inr ⟨h1, this.1, this.2.1⟩))

/-- The list of rows with their old deaths, as `nodeStep` makes it. -/
theorem rowsS_list (φ : ℕ → ℕ) (k : ℕ) :
    (k, optD φ k) :: ((xrows φ (k - 1)).map (fun s => (s, φ s))).map (fun e : ℕ × ℕ => (e.1, some e.2)) =
      (rowsS φ k).map (fun s => (s, optD φ s)) := by
  rw [rowsS, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨_, h2, h3⟩ := mem_xrows.1 hs
  simp only [Function.comp_apply, optD]
  rw [ite_eq_left (by omega)]

/-! ### The tested columns -/

/-- The columns that are tested: `k`, the old deaths of the searched rows, the old unmatched columns. -/
def cand (n k : ℕ) (φ : ℕ → ℕ) (unm : List ℕ) : List ℕ :=
  k :: ((rowsS φ k).map φ ++ unm).filter (fun r => decide (r ≤ n ∧ r ≠ k))

theorem cand_le {φ : ℕ → ℕ} {unm : List ℕ} (hk : k ≤ n) : ∀ r ∈ cand n k φ unm, r ≤ n := fun r hr => by
  simp only [cand, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hr
  omega

theorem cand_length {S : KS} (hC : KWin n Cold) (h : KerOf n Cold S) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hq : ∀ a b, a ≤ b → b ≤ n → Cold a b ≤ q) :
    ((rowsS (kPhi Cold n) k).map (kPhi Cold n) ++ S.unm).length ≤ 2 * q + 1 ∧
      (cand n k (kPhi Cold n) S.unm).length ≤ 2 * q + 2 := by
  have h1 := xrows_length (K := k - 1) hC (by omega)
  have h2 := unm_length hC h
  have h3 := hq 0 (k - 1) (by omega) (by omega)
  have h4 := hq 0 n (by omega) le_rfl
  have h5 : ((rowsS (kPhi Cold n) k).map (kPhi Cold n) ++ S.unm).length ≤ 2 * q + 1 := by
    rw [List.length_append, List.length_map, rowsS, List.length_cons]; omega
  refine ⟨h5, ?_⟩
  rw [cand, List.length_cons]
  exact Nat.succ_le_succ ((List.length_filter_le _ _).trans h5)

/-- The match of the death of a searched row, if this death is a column other than `k`. -/
theorem rowsS_match (hC : KWin n Cold) (hk : 1 ≤ k) {s : ℕ} (hs : s ∈ rowsS (kPhi Cold n) k)
    (hr : kPhi Cold n s ≤ n ∧ kPhi Cold n s ≠ k) : 1 ≤ s ∧ kLam Cold (kPhi Cold n s) = s := by
  have h1 : 1 ≤ s ∧ s < kPhi Cold n s := by
    rcases (mem_rowsS hk).1 hs with rfl | ⟨h1, h2, h3⟩
    · have : s ≤ n ∨ n < s := le_or_gt _ _
      rcases this with h | h
      · have := kPhi_ge Cold (N := n) (s := s) (by omega); omega
      · have : ¬ kPhi Cold n s < s := fun hlt => by
          rcases kPhi_spec' Cold n s with h' | h' <;> omega
        omega
    · omega
  exact ⟨h1.1, (kernel_match hC h1.1 h1.2 hr.1).1 rfl⟩

/-- Every tested column is there once. -/
theorem cand_nodup {S : KS} (hC : KWin n Cold) (h : KerOf n Cold S) (hk : 1 ≤ k) :
    (cand n k (kPhi Cold n) S.unm).Nodup := by
  refine List.nodup_cons.2 ⟨fun hm => by simp at hm, ?_⟩
  rw [List.filter_append, List.filter_map]
  have hm : ∀ s ∈ (rowsS (kPhi Cold n) k).filter ((fun r => decide (r ≤ n ∧ r ≠ k)) ∘ kPhi Cold n),
      1 ≤ s ∧ kLam Cold (kPhi Cold n s) = s := fun s hs => by
    rw [List.mem_filter, Function.comp_apply, decide_eq_true_eq] at hs
    exact rowsS_match hC hk hs.1 hs.2
  have hu : S.unm.Nodup := h.sorted.imp ne_of_lt
  refine List.Nodup.append ?_ (hu.filter _) ?_
  · refine ((rowsS_nodup _ hk).filter _).map_on fun a ha b hb e => ?_
    rw [← (hm a ha).2, ← (hm b hb).2, e]
  · intro r h1 h2
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h1
    have h3 := ((mem_unm hC h).1 (List.mem_filter.1 h2).1).2.2
    have := hm s hs
    omega

/-- **No unmatched column is missing.** -/
theorem mem_cand {S : KS} (hp : NodePhase τ n k Cold Cnew Cc Cu) (h : KerOf n Cold S) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ n)
    (h0 : kLam Cnew r = 0) : r ∈ cand n k (kPhi Cold n) S.unm := by
  have hk1 := hp.hk1
  by_cases hrk : r = k
  · subst hrk; exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_filter.2 ⟨List.mem_append.2 ?_, by simp [hr, hrk]⟩)
    by_cases he : kLam Cold r = 0
    · exact Or.inr ((mem_unm hp.hold h).2 ⟨h1, hr, he⟩)
    · have hc := phase_cross_cols hp h1 hr hrk (by omega)
      have hm := (kernel_match hp.hold (s := kLam Cold r) (by omega) (by omega) hr).2 rfl
      exact Or.inl (List.mem_map.2 ⟨kLam Cold r, (mem_rowsS hk1).2 (by omega), hm⟩)

/-! ### The node -/

theorem sideI_val (h : NodePhase τ n k Cold Cnew Cc Cu) (hc : KerOf n Cc c) (hu : KerOf n Cu u) :
    (mkSide n (k - 1) (win n u) (colsLow n (k - 1) c).val).val = idxI n k Cc Cu :=
  have hk := h.hkN
  mkSide_val (fun _ _ => win_val h.hu hu) (colsLow_isCols h.hc hc (by omega))

theorem sideJ_val (h : NodePhase τ n k Cold Cnew Cc Cu) (hc : KerOf n Cc c) (hu : KerOf n Cu u) :
    (mkSide n (n - (k - 1)) (fun a b => win n c (n - b) (n - a)) (colsUp n (k - 1) u).val).val = idxJ n k Cc Cu :=
  have hk := h.hkN
  mkSide_val (win_rev h.hc hc).1 (colsUp_isCols h.hu hu (by omega))

theorem optD_getD (hk : k ≤ n) : (optD (kPhi Cold n) k).getD k = kPhi Cold n k := by
  have := kPhi_ge Cold (N := n) (s := k) (by omega)
  unfold optD
  split_ifs
  · rfl
  · simp; omega

/-- The store `nodeStep` makes, with the parts named. -/
theorem nodeStep_val (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) : (nodeStep τ n k old c u).val =
    ⟨(newRows n k (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u)
      ((rowsS (kPhi Cold n) k).map (fun s => (s, optD (kPhi Cold n) s)))
        old.pts).val,
      (msort (fun x y => decide (x ≤ y))
        (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).val.length
        (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).val).1⟩ := by
  have hk1 := h.hk1
  have hk := h.hkN
  have e1 := (getX_spec ho.pts hk1 hk).1
  have e2 := optD_getD (Cold := Cold) hk
  simp only [nodeStep, val_bind, val_pure, val_mapL, val_appendL, val_filterL, val_lenL, val_ofPair, sideI_val h hc hu,
    sideJ_val h hc hu, (cross_store ho (show k - 1 ≤ n by omega)).1, e1]
  rw [← optD, rowsS_list, e2, List.map_map]
  rfl

theorem newUnm_node (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) :
    (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).val =
    (cand n k (kPhi Cold n) old.unm).filter (fun r => decide (Cnew 0 (r - 1) < Cnew 0 r)) :=
  newUnm_val (fun _ _ => newWin_val h ho hc hu) _ (cand_le h.hkN)

/-- **Correctness of one node.** -/
theorem nodeStep_ker (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) : KerOf n Cnew (nodeStep τ n k old c u).val := by
  have hk1 := h.hk1
  have hk := h.hkN
  rw [nodeStep_val h ho hc hu, newUnm_node h ho hc hu]
  set l := (cand n k (kPhi Cold n) old.unm).filter (fun r => decide (Cnew 0 (r - 1) < Cnew 0 r)) with hl
  have hp := msort_perm (fun x y => decide (x ≤ y)) l.length l
  have hnd : l.Nodup := (cand_nodup h.hold ho hk1).filter _
  refine ⟨?_, ?_, fun r => ?_⟩
  · exact XOK_congr (newRows_val h.hnew (fun _ _ => newWin_val h ho hc hu) hk _ _ _ (rowsS_nodup _ hk1) (rowsS_new h)
      ho.pts fun s _ _ => kPhi_le_succ _ _ _) fun s h1 h2 => mixD_eq h h1 (by omega)
  · exact ((msort_le_pairwise l.length l le_rfl).and (hp.nodup_iff.2 hnd)).imp fun h => lt_of_le_of_ne h.1 h.2
  · rw [hp.mem_iff, hl, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, cand_le hk r h1, h2⟩
      by_contra h0
      have : r = 0 := by omega
      subst this
      exact lt_irrefl _ h2
    · rintro ⟨h1, h2, h3⟩
      exact ⟨mem_cand h ho h1 h2 ((kLam_zero_iff h.hnew h1 h2).2 h3), h3⟩

end RangeLIS.TreeAlg.Node
