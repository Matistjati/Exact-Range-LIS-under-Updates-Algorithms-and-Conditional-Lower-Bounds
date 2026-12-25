import RangeLIS.StaticPassCol
import RangeLIS.StaticAntA

/-!
# The (min,+) product of sub-permutations is computed by `ant`

Blueprint: `BLUEPRINT_1.md` §P9. Proof package **D** (uses the statements of A, B, C only).
`ant_correct` is the standalone product theorem: the dominance sums of the output are the
(min,+) product of the dominance sums of the inputs.
-/

namespace RangeLIS

/-- The hypotheses of the product: labels increase, the middle indices are distinct and lie in
`[lo, lo + 2^d)`. Entries without a middle index are allowed. -/
structure AntHyp (d lo : ℕ) (A B : View) : Prop where
  rowsA : (A.map Prod.fst).Pairwise (· < ·)
  colsB : (B.map Prod.fst).Pairwise (· < ·)
  midsA : (A.filterMap Prod.snd).Nodup
  midsB : (B.filterMap Prod.snd).Nodup
  rangeA : ∀ x ∈ A.filterMap Prod.snd, lo ≤ x ∧ x < lo + 2 ^ d
  rangeB : ∀ x ∈ B.filterMap Prod.snd, lo ≤ x ∧ x < lo + 2 ^ d

/-! ### Auxiliary facts (proof-only, namespace `SD`) -/

namespace SD

/-- The two (min,+) values of `MinPlusAt` give equal sums, hence a transposition. -/
theorem transp_of_minPlus {A B R K : View} (hR : (R.map Prod.fst).Pairwise (· < ·))
    (hK : (K.map Prod.fst).Pairwise (· < ·))
    (h : ∀ i k, MinPlusAt A B i k (rsum R i k) ∧ MinPlusAt A B i k (csum K i k)) :
    Transp R K :=
  transp_of_sums hR hK fun i k => minPlusAt_unique (h i k).1 (h i k).2

end SD

/-- P9a. The hypotheses pass to the two halves. -/
theorem antHyp_split {d lo : ℕ} {A B : View} (h : AntHyp (d + 1) lo A B) :
    AntHyp d lo (A.filter (fun e => oLt e.2 (lo + 2 ^ d)))
      (B.filter (fun e => !oGe e.2 (lo + 2 ^ d))) ∧
    AntHyp d (lo + 2 ^ d) (A.filter (fun e => !oLt e.2 (lo + 2 ^ d)))
      (B.filter (fun e => oGe e.2 (lo + 2 ^ d))) := by
  have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
  have nd : ∀ {V : View} (p : ℕ × Option ℕ → Bool), (V.filterMap Prod.snd).Nodup →
      ((V.filter p).filterMap Prod.snd).Nodup :=
    fun p hn => hn.sublist (List.filter_sublist.filterMap _)
  refine ⟨⟨SD.pairwise_fst_filter _ h.rowsA, SD.pairwise_fst_filter _ h.colsB, nd _ h.midsA,
    nd _ h.midsB, ?_, ?_⟩, ⟨SD.pairwise_fst_filter _ h.rowsA, SD.pairwise_fst_filter _ h.colsB,
    nd _ h.midsA, nd _ h.midsB, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨hx1, e, _, hpe, hex⟩ := SD.mem_filterMap_filter hx
    have := h.rangeA x hx1
    rw [hex] at hpe; simp only [oLt, decide_eq_true_eq] at hpe; omega
  · intro x hx
    obtain ⟨hx1, e, _, hpe, hex⟩ := SD.mem_filterMap_filter hx
    have := h.rangeB x hx1
    rw [hex] at hpe; simp only [oGe, Bool.not_eq_true', decide_eq_false_iff_not] at hpe; omega
  · intro x hx
    obtain ⟨hx1, e, _, hpe, hex⟩ := SD.mem_filterMap_filter hx
    have := h.rangeA x hx1
    rw [hex] at hpe; simp only [oLt, Bool.not_eq_true', decide_eq_false_iff_not] at hpe; omega
  · intro x hx
    obtain ⟨hx1, e, _, hpe, hex⟩ := SD.mem_filterMap_filter hx
    have := h.rangeB x hx1
    rw [hex] at hpe; simp only [oGe, decide_eq_true_eq] at hpe; omega

namespace SD

/-- The recursive step of `ant`, values only. -/
theorem ant_succ_fst (d lo : ℕ) (A B : View) (h : ¬ (A.isEmpty || B.isEmpty) = true) :
    (ant (d+1) lo A B).1 =
      let pl := ant d lo (A.filter (fun e => oLt e.2 (lo + 2 ^ d)))
        (B.filter (fun e => !oGe e.2 (lo + 2 ^ d)))
      let ph := ant d (lo + 2 ^ d) (A.filter (fun e => !oLt e.2 (lo + 2 ^ d)))
        (B.filter (fun e => oGe e.2 (lo + 2 ^ d)))
      let X := mergeL (tagV false pl.1.1) (tagV true ph.1.1)
      let Y := mergeL (tagV false pl.1.2) (tagV true ph.1.2)
      ((rowPass X Y).1, (colPass X Y).1) := by
  rw [ant, ite_eq_right h]

/-- An empty factor. -/
theorem ant_empty (d lo : ℕ) (A B : View) (h : (A.isEmpty || B.isEmpty) = true) :
    (ant d lo A B).1 = (blank A, blank B) := by
  cases d <;> rw [ant, ite_eq_left h]

theorem ant_correct_empty {A B : View} (h : (A.isEmpty || B.isEmpty) = true) (i k : ℕ) :
    MinPlusAt A B i k 0 := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [List.isEmpty_iff.1 h]; exact mp_nil_left B i k
  · rw [List.isEmpty_iff.1 h]; exact mp_nil_right A i k

end SD

/-- **P9 (`ant_correct`), the product theorem.** The output views carry the rows of `A` and
the columns of `B`, and both have the (min,+) product as their dominance sums:
`C^Σ(i,k) = min_j A^Σ(i,j) + B^Σ(j,k)` for all `i`, `k`. -/
theorem ant_correct {d lo : ℕ} {A B : View} (h : AntHyp d lo A B) :
    (ant d lo A B).1.1.map Prod.fst = A.map Prod.fst ∧
    (ant d lo A B).1.2.map Prod.fst = B.map Prod.fst ∧
    ∀ i k, MinPlusAt A B i k (rsum (ant d lo A B).1.1 i k) ∧
      MinPlusAt A B i k (csum (ant d lo A B).1.2 i k) := by
  induction d generalizing lo A B with
  | zero =>
    by_cases he : (A.isEmpty || B.isEmpty) = true
    · rw [SD.ant_empty _ _ _ _ he]
      refine ⟨SD.blank_map_fst A, SD.blank_map_fst B, fun i k => ?_⟩
      rw [(rsum_blank A i k).1, (rsum_blank B i k).2]
      exact ⟨SD.ant_correct_empty he i k, SD.ant_correct_empty he i k⟩
    · have e : (ant 0 lo A B).1 = (A.map (fun e => (e.1, e.2.bind (fun _ => firstSome B))),
          B.map (fun e => (e.1, e.2.bind (fun _ => firstSome A)))) := by
        rw [ant, ite_eq_right he]
      rw [e]
      have hA : ∀ x ∈ A.filterMap Prod.snd, x = lo := fun x hx => by
        have := h.rangeA x hx; simp at this; omega
      have hB : ∀ x ∈ B.filterMap Prod.snd, x = lo := fun x hx => by
        have := h.rangeB x hx; simp at this; omega
      refine ⟨by simp, by simp, fun i k => mp_base A B lo i k hA hB h.midsA h.midsB⟩
  | succ d ih =>
    by_cases he : (A.isEmpty || B.isEmpty) = true
    · rw [SD.ant_empty _ _ _ _ he]
      refine ⟨SD.blank_map_fst A, SD.blank_map_fst B, fun i k => ?_⟩
      rw [(rsum_blank A i k).1, (rsum_blank B i k).2]
      exact ⟨SD.ant_correct_empty he i k, SD.ant_correct_empty he i k⟩
    rw [SD.ant_succ_fst d lo A B he]
    obtain ⟨hlo, hhi⟩ := antHyp_split h
    set Al := A.filter (fun e => oLt e.2 (lo + 2 ^ d)) with hAl
    set Bl := B.filter (fun e => !oGe e.2 (lo + 2 ^ d)) with hBl
    set Ah := A.filter (fun e => !oLt e.2 (lo + 2 ^ d)) with hAh
    set Bh := B.filter (fun e => oGe e.2 (lo + 2 ^ d)) with hBh
    obtain ⟨rl, kl, sl⟩ := ih hlo
    obtain ⟨rh, kh, sh⟩ := ih hhi
    set Rl := (ant d lo Al Bl).1.1
    set Kl := (ant d lo Al Bl).1.2
    set Rh := (ant d (lo + 2 ^ d) Ah Bh).1.1
    set Kh := (ant d (lo + 2 ^ d) Ah Bh).1.2
    set X := mergeL (tagV false Rl) (tagV true Rh) with hX
    set Y := mergeL (tagV false Kl) (tagV true Kh) with hY
    -- labels
    have pRl : (Rl.map Prod.fst).Pairwise (· < ·) := rl ▸ SD.pairwise_fst_filter _ h.rowsA
    have pRh : (Rh.map Prod.fst).Pairwise (· < ·) := rh ▸ SD.pairwise_fst_filter _ h.rowsA
    have pKl : (Kl.map Prod.fst).Pairwise (· < ·) := kl ▸ SD.pairwise_fst_filter _ h.colsB
    have pKh : (Kh.map Prod.fst).Pairwise (· < ·) := kh ▸ SD.pairwise_fst_filter _ h.colsB
    have lX : X.map Prod.fst = A.map Prod.fst := by
      refine SD.mergeL_map_fst _ _ _ ?_ ?_ h.rowsA ?_
      · rw [SD.tagV_map_fst]; exact pRl.imp le_of_lt
      · rw [SD.tagV_map_fst]; exact pRh.imp le_of_lt
      · rw [SD.tagV_map_fst, SD.tagV_map_fst, rl, rh, ← List.map_append]
        exact (List.filter_append_perm _ A).map _
    have lY : Y.map Prod.fst = B.map Prod.fst := by
      refine SD.mergeL_map_fst _ _ _ ?_ ?_ h.colsB ?_
      · rw [SD.tagV_map_fst]; exact pKl.imp le_of_lt
      · rw [SD.tagV_map_fst]; exact pKh.imp le_of_lt
      · rw [SD.tagV_map_fst, SD.tagV_map_fst, kl, kh, ← List.map_append]
        refine List.Perm.trans ?_ ((List.filter_append_perm (fun e => oGe e.2 (lo + 2 ^ d)) B).map _)
        rw [List.map_append, List.map_append]
        exact List.perm_append_comm
    -- consistency
    have tl : Transp Rl Kl := SD.transp_of_minPlus pRl pKl sl
    have th : Transp Rh Kh := SD.transp_of_minPlus pRh pKh sh
    have hc : TCons X Y := by
      intro r c b
      rw [hX, hY, SD.mem_mergeL_tag, SD.mem_mergeL_tag, tl, th]
    -- the combined matrix is the product
    have hpX : (X.map Prod.fst).Pairwise (· < ·) := lX ▸ h.rowsA
    have hpY : (Y.map Prod.fst).Pairwise (· < ·) := lY ▸ h.colsB
    have hM : ∀ i k, MinPlusAt A B i k (antM X Y i k) := by
      intro i k
      have e1 : mLo X i k = rsum Rl i k := by
        unfold mLo rsum
        rw [hX, SD.length_filter_mergeL]
        simp [tagV, List.filter_map, Function.comp_def]
      have e2 : mHi X i k = rsum Rh i k := by
        unfold mHi rsum
        rw [hX, SD.length_filter_mergeL]
        simp [tagV, List.filter_map, Function.comp_def]
      have e3 : mLr X i = (Al.filter (fun e => decide (i ≤ e.1))).length := by
        unfold mLr
        rw [hX, SD.length_filter_mergeL]
        simp only [tagV, List.filter_map, List.length_map, Function.comp_def, Bool.not_false,
          Bool.true_and, Bool.not_true, Bool.false_and, List.filter_false, List.length_nil,
          Nat.add_zero]
        exact SD.length_filter_fst rl (fun x => decide (i ≤ x))
      have e4 : mHc Y k = (Bh.filter (fun e => decide (e.1 < k))).length := by
        unfold mHc
        rw [hY, SD.length_filter_mergeL]
        simp only [tagV, List.filter_map, List.length_map, Function.comp_def,
          Bool.true_and, Bool.false_and, List.filter_false, List.length_nil, Nat.zero_add]
        exact SD.length_filter_fst kh (fun x => decide (x < k))
      have := mp_split A B (lo + 2 ^ d) i k _ _ (sl i k).1 (sh i k).1
      unfold antM
      rw [e1, e2, e3, e4]
      exact this
    obtain ⟨rp1, rp2⟩ := rowPass_spec hpX hpY hc
    obtain ⟨cp1, cp2⟩ := colPass_spec hpX hpY hc
    refine ⟨rp1.trans lX, cp1.trans lY, fun i k => ?_⟩
    simp only
    rw [rp2, cp2]
    exact ⟨hM i k, hM i k⟩

/-- P9b. The two output views list the same points; hence the product is a sub-permutation
whose columns are columns of `B` and whose rows are rows of `A`. -/
theorem ant_transp {d lo : ℕ} {A B : View} (h : AntHyp d lo A B) :
    Transp (ant d lo A B).1.1 (ant d lo A B).1.2 := by
  obtain ⟨h1, h2, h3⟩ := ant_correct h
  exact SD.transp_of_minPlus (h1 ▸ h.rowsA) (h2 ▸ h.colsB) h3

end RangeLIS
