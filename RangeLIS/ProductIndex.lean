import RangeLIS.ProductIndexDefs

/-!
# The product index answers Theorem Z's entries exactly

Definitions in `RangeLIS/ProductIndexDefs.lean`. Main results: `pQuery_correct` (the index of
two lists answers `KP.entry` at every `(a, b)`), `zoneEntry_index` (specialised to the node's
`zoneEntry`), `nodeFI_eq` (a node evaluated through its two indices is `nodeF`, for all
matrices, no hypotheses).
-/

namespace RangeLIS
namespace KP

/-! ### Sorting with `msort` -/

/-- `msort` sorts for any total transitive Boolean order, given enough fuel. -/
theorem msort_pairwise {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (fuel : ℕ) (L : List α) (hf : L.length ≤ fuel) :
    (msort le fuel L).1.Pairwise (fun a b => le a b = true) := by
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
    · apply List.pairwise_merge htrans htotal
      · exact ih _ (by simp; omega)
      · exact ih _ (by simp; omega)

theorem rawL_eq (vs : List ℕ) : rawL vs.length vs = raw vs.length (fun i => vs.getD i 0) := by
  apply List.ext_getElem
  · simp [rawL, raw]
  · intro i h1 h2
    simp only [rawL, raw, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
    have hi : i < vs.length := by simpa [rawL] using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- A sorted permutation of a raw view has strictly increasing labels. -/
theorem sorted_labels {q : ℕ} {v : ℕ → ℕ} {A : View} (hA : A.Perm (raw q v))
    (hs : A.Pairwise (fun x y => fstLe x y = true)) : (A.map Prod.fst).Pairwise (· < ·) := by
  have hle : (A.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]; exact hs.imp (fun h => by simpa [fstLe] using h)
  have hn : (A.map Prod.fst).Nodup := (hA.map Prod.fst).nodup_iff.mpr (raw_labels_nodup q v)
  exact (hle.and hn).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem sorted_antHyp {q d : ℕ} {L D : ℕ → ℕ} {A B : View}
    (hA : A.Perm (raw q L)) (hB : B.Perm (raw q D))
    (hsA : A.Pairwise (fun x y => fstLe x y = true))
    (hsB : B.Pairwise (fun x y => fstLe x y = true)) (hq : q ≤ 2 ^ d) : AntHyp d 0 A B := by
  have mA : (A.filterMap Prod.snd).Perm (List.range q) := by
    simpa [raw_mids] using hA.filterMap Prod.snd
  have mB : (B.filterMap Prod.snd).Perm (List.range q) := by
    simpa [raw_mids] using hB.filterMap Prod.snd
  refine ⟨sorted_labels hA hsA, sorted_labels hB hsB, mA.nodup_iff.mpr List.nodup_range,
    mB.nodup_iff.mpr List.nodup_range, ?_, ?_⟩
  · intro x hx
    have := List.mem_range.mp (mA.mem_iff.mp hx)
    simp only [Nat.zero_add]; omega
  · intro x hx
    have := List.mem_range.mp (mB.mem_iff.mp hx)
    simp only [Nat.zero_add]; omega

theorem fstLe_trans : ∀ a b c : ℕ × Option ℕ, fstLe a b = true → fstLe b c = true →
    fstLe a c = true := by
  intro a b c h1 h2; simp only [fstLe, decide_eq_true_eq] at *; omega

theorem fstLe_total : ∀ a b : ℕ × Option ℕ, (fstLe a b || fstLe b a) = true := by
  intro a b; simp only [fstLe, Bool.or_eq_true, decide_eq_true_eq]; omega

/-! ### Congruence of the entry -/

theorem entry_congr {q : ℕ} {L L' D D' : ℕ → ℕ} (hL : ∀ i, i < q → L i = L' i)
    (hD : ∀ i, i < q → D i = D' i) (a b : ℕ) : entry q L D a b = entry q L' D' a b := by
  unfold entry
  apply Finset.sup'_congr _ rfl
  intro j _
  unfold score
  have h1 : count q (fun i => decide (i < j ∧ D i ≤ b)) =
      count q (fun i => decide (i < j ∧ D' i ≤ b)) := count_congr (fun i hi => by rw [hD i hi])
  have h2 : count q (fun i => decide (i < j ∧ a < L i)) =
      count q (fun i => decide (i < j ∧ a < L' i)) := count_congr (fun i hi => by rw [hL i hi])
  rw [h1, h2]

/-! ### The two reads -/

/-- Per point: the two tree counts differ by exactly the dominance indicator. -/
theorem tree_split (P : View) (i k : ℕ) :
    (P.filter (fun e => decide (i ≤ e.1) && decide (0 < (treePt e).2))).length =
      (P.filter (fun e => decide (i ≤ e.1) && decide (k < (treePt e).2))).length +
      rsum P i k := by
  induction P with
  | nil => simp [rsum]
  | cons e P ih =>
    unfold rsum at ih ⊢
    simp only [← List.countP_eq_length_filter] at ih ⊢
    simp only [List.countP_cons]
    have key : (if (decide (i ≤ e.1) && decide (0 < (treePt e).2)) = true then 1 else 0) =
        (if (decide (i ≤ e.1) && decide (k < (treePt e).2)) = true then 1 else 0) +
        (if (decide (i ≤ e.1) && oLt e.2 k) = true then 1 else 0) := by
      obtain ⟨r, o⟩ := e
      rcases o with _ | c
      · simp [treePt, oLt]
      · by_cases hr : i ≤ r
        · by_cases hc : c < k
          · simp [treePt, oLt, hr, hc, show ¬ k < c + 1 by omega]
          · simp [treePt, oLt, hr, hc, show k < c + 1 by omega]
        · simp [treePt, oLt, hr]
    omega

/-- The product's dominance sum from two tree counts (`i ≥ 1`). -/
theorem tree_rsum (P : View) (hP : (P.map Prod.fst).Pairwise (· < ·)) {i : ℕ} (hi : 1 ≤ i)
    (k : ℕ) :
    (mtQuery (mtBuild (P.map treePt).length (P.map treePt)).1.1 (i - 1) 0).1 -
      (mtQuery (mtBuild (P.map treePt).length (P.map treePt)).1.1 (i - 1) k).1 = rsum P i k := by
  have hV : ((P.map treePt).map Prod.fst).Pairwise (· < ·) := by
    simpa [List.map_map, Function.comp_def, treePt] using hP
  rw [mtQuery_spec _ _ hV le_rfl, mtQuery_spec _ _ hV le_rfl, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  have h := tree_split P i k
  have e : ∀ t : ℕ, ((fun p : ℕ × ℕ => decide (i - 1 < p.1) && decide (t < p.2)) ∘ treePt) =
      (fun e => decide (i ≤ e.1) && decide (t < (treePt e).2)) := by
    intro t; funext e; simp only [Function.comp_def, treePt]
    congr 1; exact decide_eq_decide.mpr (by omega)
  rw [e 0, e k]
  omega

theorem bsearch_le_hi (P : ℕ → Bool) (lo hi : ℕ) (h : lo ≤ hi) : (bsearch P lo hi).1 ≤ hi := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [bsearch]
    split_ifs with h1 h2
    · exact (ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl).trans
        (by omega)
    · exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) _ hi (by omega) rfl
    · exact le_rfl

theorem filter_range_getD (vs : List ℕ) (p : ℕ → Bool) :
    (vs.filter p).length = count vs.length (fun i => p (vs.getD i 0)) := by
  have hv : vs = (List.range vs.length).map (fun i => vs.getD i 0) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  unfold count
  conv_lhs => rw [hv]
  rw [List.filter_map, List.length_map]
  rfl

/-- The binary search on the sorted `Ds` returns `#{i : D_i ≤ b}` (any fuel `≥ |Ds|`). -/
theorem dv_count (Ds : List ℕ) (f : ℕ) (hf : Ds.length ≤ f) (b : ℕ) :
    let S := (msort (fun x y => decide (x ≤ y)) f Ds).1
    (bsearch (fun j => decide (b < S.toArray.getD j 0)) 0 S.toArray.size).1 =
      count Ds.length (fun i => decide (Ds.getD i 0 ≤ b)) := by
  intro S
  have hperm : S.Perm Ds := msort_perm _ _ _
  have hs : S.Pairwise (· ≤ ·) := by
    have := msort_pairwise (fun x y : ℕ => decide (x ≤ y))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) f Ds hf
    exact this.imp (fun h => by simpa using h)
  have hc := bsearch_count_arr S hs b
  have hle := bsearch_le_hi (fun j => decide (b < S.toArray.getD j 0)) 0 S.toArray.size
    (Nat.zero_le _)
  have hlen : S.toArray.size = Ds.length := by simp [hperm.length_eq]
  have hgt : (S.filter (fun v => decide (b < v))).length =
      (Ds.filter (fun v => decide (b < v))).length := (hperm.filter _).length_eq
  have hsplit := SV.filter_len_split Ds (fun _ => true) (fun v => decide (b < v))
  simp only [List.filter_true, List.filter_filter, Bool.true_and] at hsplit
  rw [filter_range_getD Ds (fun v => !decide (b < v))] at hsplit
  have e : count Ds.length (fun i => !decide (b < Ds.getD i 0)) =
      count Ds.length (fun i => decide (Ds.getD i 0 ≤ b)) :=
    count_congr (fun i _ => by rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; omega)
  omega

/-! ### Correctness of the index -/

/-- **The index answers every entry.** -/
theorem pQuery_correct (Ls Ds : List ℕ) (h : Ds.length = Ls.length) (a b : ℕ) :
    (pQuery (pBuild Ls Ds).1 a b).1 =
      entry Ls.length (fun i => Ls.getD i 0) (fun i => Ds.getD i 0) a b := by
  have hA : (msort fstLe Ls.length (rawL Ls.length Ls)).1.Perm
      (raw Ls.length (fun i => Ls.getD i 0)) :=
    (msort_perm fstLe _ _).trans (List.Perm.of_eq (rawL_eq Ls))
  have hB : (msort fstLe Ls.length (rawL Ls.length Ds)).1.Perm
      (raw Ls.length (fun i => Ds.getD i 0)) :=
    (msort_perm fstLe _ _).trans (List.Perm.of_eq (by rw [← h]; exact rawL_eq Ds))
  have hsA := msort_pairwise fstLe fstLe_trans fstLe_total Ls.length (rawL Ls.length Ls)
    (by simp [rawL])
  have hsB := msort_pairwise fstLe fstLe_trans fstLe_total Ls.length (rawL Ls.length Ds)
    (by simp [rawL, h])
  have hq : Ls.length ≤ 2 ^ (Nat.log 2 Ls.length + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hH := sorted_antHyp hA hB hsA hsB hq
  rw [entry_ant _ _ _ _ a b hA hB hH]
  have hrows : ((ant (Nat.log 2 Ls.length + 1) 0 (msort fstLe Ls.length (rawL Ls.length Ls)).1
      (msort fstLe Ls.length (rawL Ls.length Ds)).1).1.1.map Prod.fst).Pairwise (· < ·) := by
    rw [(ant_correct hH).1]; exact hH.rowsA
  have hr := tree_rsum _ hrows (i := (a + 1) * (Ls.length + 1))
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ((b + 1) * (Ls.length + 1))
  have hc := dv_count Ds Ls.length h.le b
  dsimp only at hc
  rw [h] at hc
  simp only [pBuild, pQuery]
  rw [← hr]
  congr 2

end KP

/-! ### One node -/

theorem foldl_append_length {α : Type} (g c : List ℕ × ℕ → α → ℕ) (l : List α)
    (acc : List ℕ × ℕ) :
    (l.foldl (fun acc x => (acc.1 ++ [g acc x], acc.2 + c acc x)) acc).1.length =
      acc.1.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp; omega

theorem zoneDs_length (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) :
    (zoneDs Cc Cu N K).1.length = (zcols Cc N K).length := by
  unfold zoneDs
  exact (foldl_append_length _ _ _ _).trans (by simp)

/-- **Theorem Z's entry from the index**, for all matrices. -/
theorem zoneEntry_index (Cc Cu : ℕ → ℕ → ℕ) (N K a b : ℕ) :
    zoneEntry Cc Cu N K a b = (KP.pQuery (zIdx Cc Cu N K).1 a b).1 := by
  rw [zIdx, KP.pQuery_correct _ _ (by simp [zLs, zoneDs_length]), KP.zoneEntry_eq]
  have hl : (zLs Cc N K).length = (zcols Cc N K).length := by simp [zLs]
  rw [hl]
  apply KP.entry_congr
  · intro i hi
    simp [zLs, zr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · intro i hi
    have hi' : i < (zoneDs Cc Cu N K).1.length := by rwa [zoneDs_length]
    simp [zD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- **A node evaluated through its two indices is `nodeF`**, for all matrices. -/
theorem nodeFI_eq (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k a b : ℕ) :
    nodeFI τ (zIdx Cc Cu N (k - 1)).1 (zIdx (krev N Cu) (krev N Cc) N (N - (k - 1))).1
      Cold Cc Cu N k a b = nodeF τ Cold Cc Cu N k a b := by
  simp only [nodeFI, nodeF, zoneValI, zoneValMirror, zoneVal, ← zoneEntry_index]

end RangeLIS

namespace RangeLIS

/-- **Same result, same probes**: the row search through the indices is `nodeRowSearch`. -/
theorem nodeRowSearchI_eq (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k s : ℕ) :
    nodeRowSearchI τ Cold Cc Cu N k s = nodeRowSearch τ Cold Cc Cu N k s := by
  simp only [nodeRowSearchI, nodeRowSearch, nodeFI_eq]

/-- **Same result, same probes**: the column search through the indices is `nodeColSearch`. -/
theorem nodeColSearchI_eq (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k r : ℕ) :
    nodeColSearchI τ Cold Cc Cu N k r = nodeColSearch τ Cold Cc Cu N k r := by
  simp only [nodeColSearchI, nodeColSearch, nodeFI_eq]

end RangeLIS
