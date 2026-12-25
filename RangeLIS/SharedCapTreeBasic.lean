import RangeLIS.SharedCapTreeDefs
import RangeLIS.SharedCapNode
import RangeLIS.StaticSort
import RangeLIS.BSearch
import RangeLIS.TTreeRealBasic
import RangeLIS.Transpose

/-!
# The shared build: ranks, the product step, coordinate transport (proof-only)

Added 2026-11-18 (agent "sharedcap"). Namespace `SH`.

* `msort_posLe_pairwise`, `shRank_idx`, `rankOK_root`: the subtree's sorted positions `PA` and
  the binary-search rank `rk p = (shRank PA p.1).1` (`PA[rk p] = p.1`, strictly monotone).
* `node_step`: the product of the children's uncapped views (exactly `kern`'s step) is a correct
  uncapped kernel of the union, for any split of a key-sorted set into low and high keys.
* `out_transport`: the pass's compact rows, translated by `shTr`, are TT's node rows on `0..n`.
-/

namespace RangeLIS

namespace SH

/-- `msort posLe` sorts by position (enough fuel). -/
theorem msort_posLe_pairwise (fuel : ℕ) (L : List Pt) (hf : L.length ≤ fuel) :
    (msort posLe fuel L).1.Pairwise (fun p q => p.1 ≤ q.1) := by
  suffices h : (msort posLe fuel L).1.Pairwise (fun p q => posLe p q = true) from
    h.imp (fun h' => by simpa [posLe] using h')
  induction fuel generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort]
  | succ f ih =>
    unfold msort
    dsimp only
    split_ifs with h1
    · match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [posLe, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
      · intro a b
        simp only [posLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
      · exact ih _ (by simp; omega)
      · exact ih _ (by simp; omega)

/-- The binary search finds the index of a present position. -/
theorem shRank_idx {PS : List ℕ} (h : PS.Pairwise (· < ·)) {i : ℕ} (hi : i < PS.length) :
    (shRank PS.toArray PS[i]).1 = i := by
  unfold shRank
  have hg : ∀ j (hj : j < PS.length), PS.toArray.getD j 0 = PS[j] := fun j hj => by
    rw [toArray_getD, getD_eq PS hj]
  have hlt : ∀ a b (ha : a < PS.length) (hb : b < PS.length), a < b → PS[a] < PS[b] :=
    fun a b ha hb hab => List.pairwise_iff_getElem.1 h a b ha hb hab
  obtain ⟨_, h2, h3, h4⟩ := bsearch_spec (fun j => decide (PS[i] ≤ PS.toArray.getD j 0))
    (lo := 0) (hi := PS.toArray.size) (Nat.zero_le _) (by
      intro x y _ hxy hy hx
      simp only [List.size_toArray] at hy
      simp only [decide_eq_true_eq] at hx ⊢
      rw [hg x (by omega)] at hx
      rw [hg y hy]
      rcases Nat.lt_or_ge x y with h' | h'
      · exact le_trans hx (hlt x y (by omega) hy h').le
      · have : y = x := by omega
        subst this; exact hx)
  simp only [List.size_toArray] at h2 h3 h4 ⊢
  set b := (bsearch (fun j => decide (PS[i] ≤ PS.toArray.getD j 0)) 0 PS.length).1
  rcases Nat.lt_trichotomy b i with hb | hb | hb
  · have := h3 (by omega)
    have hb' : b < PS.length := by omega
    simp only [decide_eq_true_eq] at this
    rw [hg b hb'] at this
    have := hlt b i hb' hi hb; omega
  · exact hb
  · have := h4 i (Nat.zero_le _) hb
    simp [hg i hi] at this

/-- What the build needs of the ranks of the subtree's elements `Lr`. -/
structure RankOK (PA : Array ℕ) (Lr : List Pt) : Prop where
  lt : ∀ p ∈ Lr, (shRank PA p.1).1 < PA.size
  get : ∀ p ∈ Lr, PA.getD (shRank PA p.1).1 0 = p.1
  mono : ∀ p ∈ Lr, ∀ q ∈ Lr, (shRank PA p.1).1 < (shRank PA q.1).1 ↔ p.1 < q.1

/-- The root's sorted positions and their binary-search ranks satisfy `RankOK`. -/
theorem rankOK_root {L : List Pt} (hnd : (L.map Prod.fst).Nodup) :
    RankOK ((msort posLe L.length L).1.map Prod.fst).toArray L ∧
      ((msort posLe L.length L).1.map Prod.fst).toArray.size = L.length := by
  set S := (msort posLe L.length L).1 with hS
  have hperm : S.Perm L := msort_perm _ _ _
  have hle : S.Pairwise (fun p q => p.1 ≤ q.1) := msort_posLe_pairwise _ _ le_rfl
  have hndS : (S.map Prod.fst).Nodup := (hperm.map _).nodup_iff.2 hnd
  have hPS : (S.map Prod.fst).Pairwise (· < ·) := by
    have h1 : (S.map Prod.fst).Pairwise (· ≤ ·) := List.pairwise_map.2 hle
    exact (h1.and hndS).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
  have hsz : (S.map Prod.fst).toArray.size = L.length := by
    simp [hperm.length_eq]
  -- every position of `L` is some `PS[i]`
  have hidx : ∀ p ∈ L, ∃ i, ∃ hi : i < (S.map Prod.fst).length, (S.map Prod.fst)[i] = p.1 := by
    intro p hp
    have : p.1 ∈ S.map Prod.fst := List.mem_map_of_mem (hperm.mem_iff.2 hp)
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem this
    exact ⟨i, hi, he⟩
  have hrk : ∀ p ∈ L, ∃ i, ∃ hi : i < (S.map Prod.fst).length,
      (shRank (S.map Prod.fst).toArray p.1).1 = i ∧ (S.map Prod.fst)[i] = p.1 := by
    intro p hp
    obtain ⟨i, hi, he⟩ := hidx p hp
    exact ⟨i, hi, by rw [← he]; exact shRank_idx hPS hi, he⟩
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq => ?_⟩, hsz⟩
  · obtain ⟨i, hi, e1, _⟩ := hrk p hp
    rw [e1]; simpa using hi
  · obtain ⟨i, hi, e1, e2⟩ := hrk p hp
    rw [e1, toArray_getD, getD_eq _ hi, e2]
  · obtain ⟨i, hi, e1, e2⟩ := hrk p hp
    obtain ⟨j, hj, f1, f2⟩ := hrk q hq
    rw [e1, f1, ← e2, ← f2]
    constructor
    · exact fun h => List.pairwise_iff_getElem.1 hPS i j hi hj h
    · intro h
      by_contra hn
      rcases Nat.lt_or_ge j i with h' | h'
      · have := List.pairwise_iff_getElem.1 hPS j i hj hi h'; omega
      · have : i = j := by omega
        subst this; omega

/-- The compact version of an element. -/
def cmp (PA : Array ℕ) (p : Pt) : Pt := ((shRank PA p.1).1, p.2)

variable {PA : Array ℕ} {Lr : List Pt}

theorem RankOK.cmp_lt (hR : RankOK PA Lr) {p q : Pt} (hp : p ∈ Lr) (hq : q ∈ Lr) :
    (cmp PA p).1 < (cmp PA q).1 ↔ p.1 < q.1 := hR.mono p hp q hq

theorem RankOK.key_lt (hR : RankOK PA Lr) {p q : Pt} (hp : p ∈ Lr) (hq : q ∈ Lr) :
    key (cmp PA p) < key (cmp PA q) ↔ key p < key q := by
  rw [key_lt_iff, key_lt_iff, hR.cmp_lt hq hp]
  simp [cmp]

/-- A strictly position-sorted list of elements stays sorted after compaction. -/
theorem RankOK.sorted (hR : RankOK PA Lr) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hsub : ∀ p ∈ D, p ∈ Lr) : (D.map (cmp PA)).Pairwise (fun x y => x.1 < y.1) := by
  rw [List.pairwise_map]
  exact hD.imp_of_mem fun hp hq h => (hR.cmp_lt (hsub _ hp) (hsub _ hq)).2 h

/-! ### The product step (`kern`'s step, for any low/high key split) -/

theorem node_step (τ d : ℕ) {c u D : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q) (hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u)
    (hdis : ∀ p ∈ c, ∀ q ∈ u, p.1 ≠ q.1) (hd : ∀ p ∈ c ++ u, p.1 + 1 < 2 ^ d)
    (hτ : D.length ≤ τ) {RKc RKu : View × View} (ic : NodeInv τ c RKc) (iu : NodeInv τ u RKu) :
    NodeInv τ D (ant d 0 (mergeL RKc.1 (diagV RKu.1)) (mergeL RKu.2 (diagV RKc.2))).1 := by
  have hA := kern_antHyp τ d hc hu hdis hd ic iu
  obtain ⟨h1, h2, h3⟩ := ant_correct hA
  have ht := ant_transp hA
  have hDcu := SD.perm_of_split hc hu hD hcu hmem
  have hlab : (labs c ++ labs u).Perm (labs D) := by
    unfold labs; rw [← List.map_append]; exact (hDcu.map _).symm
  refine ⟨?_, ?_, fun a b => ?_, ht⟩
  · rw [h1]
    refine SD.mergeL_map_fst _ _ _ ?_ ?_ (SD.labs_pairwise hD) ?_
    · rw [ic.rows]; exact (SD.labs_pairwise hc).imp le_of_lt
    · rw [SD.diagV_map_fst, iu.rows]; exact (SD.labs_pairwise hu).imp le_of_lt
    · rw [ic.rows, SD.diagV_map_fst, iu.rows]; exact hlab
  · rw [h2]
    refine SD.mergeL_map_fst _ _ _ ?_ ?_ (SD.labs_pairwise hD) ?_
    · rw [iu.cols]; exact (SD.labs_pairwise hu).imp le_of_lt
    · rw [SD.diagV_map_fst, ic.cols]; exact (SD.labs_pairwise hc).imp le_of_lt
    · rw [iu.cols, SD.diagV_map_fst, ic.cols]; exact List.perm_append_comm.trans hlab
  · exact minPlusAt_unique (h3 (a + 1) (b + 1)).1 (dfc_minplus τ hc hu hD hcu hmem hτ ic iu a b)

/-! ### Coordinate transport of a node's rows -/

theorem cpts_map_cmp (D : List Pt) : SC.cpts (D.map (cmp PA)) = SC.cpts D := by
  unfold SC.cpts
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getElem_zipIdx, cmp]

/-- The pass's compact rows of a node, translated back, are TT's node rows on the grid `0..n`. -/
theorem out_transport (hR : RankOK PA Lr) (τ n : ℕ) {D : List Pt}
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hsub : ∀ p ∈ D, p ∈ Lr) (hn : ∀ p ∈ D, p.1 < n) :
    ((D.map (cmp PA)).map
        (fun p => (p.1 + 1, kPhi (posC τ (D.map (cmp PA))) PA.size (p.1 + 1)))).map
        (fun e => (shTr PA n e.1, shTr PA n e.2)) =
      D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1))) := by
  have hD' := hR.sorted hD hsub
  have hn' : ∀ p ∈ D.map (cmp PA), p.1 < PA.size := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hR.lt q (hsub q hq)
  have htr : ∀ q ∈ D, shTr PA n ((cmp PA q).1 + 1) = q.1 + 1 := by
    intro q hq
    have h1 := hR.lt q (hsub q hq)
    simp only [shTr, cmp, Nat.add_sub_cancel]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hR.get q (hsub q hq)]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < D.length := by simpa using h2
    have hj' : j < (D.map (cmp PA)).length := by simpa using hj
    simp only [List.getElem_map]
    have t1 := SC.kPhi_transport τ hD' hn' hj'
    have t2 := SC.kPhi_transport τ hD hn hj
    rw [cpts_map_cmp, List.length_map] at t1
    simp only [List.getElem_map] at t1
    rw [t1, t2, htr _ (List.getElem_mem _)]
    congr 1
    split_ifs with hc
    · have hc1 : kPhi (posC τ (SC.cpts D)) D.length (j + 1) - 1 < D.length := by omega
      rw [getD_eq _ (by simpa using hc1), getD_eq _ (by simpa using hc1)]
      simp only [List.getElem_map]
      exact htr _ (List.getElem_mem _)
    · have : PA.size < PA.size + 1 := by omega
      simp [shTr]

end SH

end RangeLIS
