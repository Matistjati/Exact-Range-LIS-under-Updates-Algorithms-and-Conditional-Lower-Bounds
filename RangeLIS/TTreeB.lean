import RangeLIS.TTreeKernel

/-!
# Lemma T: the transposed tree's nodes are R4's nodes of the array `B`

Definitions in `RangeLIS/TTreeDefs.lean` (layer 2). Prose: PROOF.md §1 (Lemma T, the map).

* `pts_ttArr`: the points of `B = ttArr ks A` are the elements of `A` in key order, each as
  `(slot of its key, its position)`.
* `inWin_pIdx`: R4's key window `(kAt ksB (pIdx a), kAt ksB (pIdx b)]` holds a point of `B`
  iff its position (its value in `B`) lies in `a .. b−1`.
* `tt_node_kernel` (**goal 2, Lemma T at a node**): for every universe-slot interval `lo .. hi`
  of `B` (= the key interval `(kAt ks lo, kAt ks (hi+1)]` of `A`), R4's capped window matrix of
  that node of `B`, read on R4's grid `ksB` at the position thresholds, is the τ-capped LIS of
  `A` restricted to positions `l .. r` and to that key interval. So a node of R4's tree over
  `B` stores exactly the transposed node's kernel, sampled on `ksB`.
* `tt_root_kernel`: the same at the root (all slots), which is `min(LIS(A[l..r]), τ)`.
* `tt_tiebreak_counterexample`: the opposite tie-break `(A[p], +p)` is wrong on `A = [0, 0]`.
-/

namespace RangeLIS

/-! ### Sorted universes -/

theorem getElem_inj_of_sorted {ks : List Key} (hks : ks.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < ks.length) (hj : j < ks.length) (h : ks[i] = ks[j]) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.1 hks i j hi hj hij))
  · exact hij
  · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.1 hks j i hj hi hij))

theorem idxOf_getElem_sorted {ks : List Key} (hks : ks.Pairwise (· < ·)) {j : ℕ}
    (hj : j < ks.length) : ks.idxOf ks[j] = j :=
  getElem_inj_of_sorted hks (List.idxOf_lt_length_of_mem (List.getElem_mem hj)) hj
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem hj)))

theorem idxOf_lt_idxOf {ks : List Key} (hks : ks.Pairwise (· < ·)) {k k' : Key} (hk : k ∈ ks)
    (hk' : k' ∈ ks) (h : k < k') : ks.idxOf k < ks.idxOf k' := by
  have hi := List.idxOf_lt_length_of_mem hk
  have hj := List.idxOf_lt_length_of_mem hk'
  by_contra hc
  rcases lt_or_eq_of_le (not_lt.1 hc) with hc | hc
  · have := List.pairwise_iff_getElem.1 hks _ _ hj hi hc
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    exact lt_asymm h this
  · have := congrArg (fun i => ks[i]?) hc
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem_idxOf,
      Option.some.injEq] at this
    exact ne_of_lt h this.symm

/-! ### The array `B` -/

theorem ttArr_length (ks : List Key) (A : Arr) : (ttArr ks A).length = ks.length := by
  simp [ttArr]

theorem get_ttArr (ks : List Key) (A : Arr) (j : ℕ) : get (ttArr ks A) j = ttSlot ks A j := by
  unfold get ttArr
  rcases Nat.lt_or_ge j ks.length with hj | hj
  · simp [hj]
  · have : ks[j]? = none := List.getElem?_eq_none hj
    simp [ttSlot, this,
      List.getElem?_eq_none (by simpa using hj : (List.range ks.length).length ≤ j)]

/-- The slot of a present element `(p, v)` of `A` (its key in `ks`) holds `p`. -/
theorem ttSlot_of_mem {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr} {q : Pt}
    (hq : get A q.1 = some q.2) (hk : key q ∈ ks) : ttSlot ks A (ks.idxOf (key q)) = some q.1 := by
  have hi := List.idxOf_lt_length_of_mem hk
  unfold ttSlot
  rw [List.getElem?_eq_getElem hi, List.getElem_idxOf]
  simp only [key, ofLex_toLex, neg_neg, Int.toNat_natCast]
  rw [if_pos ⟨by omega, hq⟩]
  rfl

/-- A slot holds `p` only if `A` holds the slot's key at `p`. -/
theorem ttSlot_eq_some {ks : List Key} {A : Arr} {j : ℕ} {p : ℤ} (h : ttSlot ks A j = some p) :
    ∃ (hj : j < ks.length), 0 ≤ p ∧ get A p.toNat = some (ofLex ks[j]).1 ∧
      ks[j] = key (p.toNat, (ofLex ks[j]).1) := by
  unfold ttSlot at h
  rcases Nat.lt_or_ge j ks.length with hj | hj
  · rw [List.getElem?_eq_getElem hj] at h
    simp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨hj, by omega, hc.2, ?_⟩
      unfold key
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
      rfl
  · rw [List.getElem?_eq_none hj] at h; simp at h

theorem mem_pts_iff {A : Arr} {n : ℕ} (hn : A.length = n) {q : Pt} :
    q ∈ pts A 0 (n - 1) ↔ get A q.1 = some q.2 := by
  rw [kt_mem_pts]
  constructor
  · exact fun h => h.2.2
  · intro h
    refine ⟨Nat.zero_le _, ?_, h⟩
    have : q.1 < A.length := by
      by_contra hc
      simp [get, List.getElem?_eq_none (not_lt.1 hc)] at h
    omega

/-- The slot map of `B`. -/
def bPt (ks : List Key) (q : Pt) : Pt := (ks.idxOf (key q), (q.1 : ℤ))

/-- **The points of `B`**: the elements of `A` in key order, as `(slot, position)`. -/
theorem pts_ttArr {ks : List Key} (hks : ks.Pairwise (· < ·)) (A : Arr)
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks) :
    pts (ttArr ks A) 0 (ks.length - 1) = (keySort (pts A 0 (A.length - 1))).map (bPt ks) := by
  have hmemK : ∀ q, q ∈ keySort (pts A 0 (A.length - 1)) ↔ q ∈ pts A 0 (A.length - 1) :=
    fun q => (List.perm_insertionSort _ _).mem_iff
  refine pos_eq_of_mem_iff (pts_pairwise _ _ _) ?_ fun x => ?_
  · have hnd : (keySort (pts A 0 (A.length - 1))).Nodup :=
      (List.perm_insertionSort _ _).nodup_iff.2
        ((pts_pairwise A 0 (A.length - 1)).imp fun h e => by subst e; exact lt_irrefl _ h)
    rw [List.pairwise_map]
    refine ((keySort_sorted _).and hnd).imp_of_mem fun {a b} ha hb h => ?_
    have hlt : key a < key b := lt_of_le_of_ne h.1 (fun e => h.2 (key_inj e))
    exact idxOf_lt_idxOf hks (hA _ ((hmemK _).1 ha)) (hA _ ((hmemK _).1 hb)) hlt
  · rw [mem_pts_iff (ttArr_length ks A), get_ttArr, List.mem_map]
    constructor
    · intro h
      obtain ⟨hj, hp, hv, hk⟩ := ttSlot_eq_some h
      refine ⟨(x.2.toNat, (ofLex ks[x.1]).1), (hmemK _).2 ((mem_pts_iff rfl).2 hv), ?_⟩
      unfold bPt
      rw [← hk, idxOf_getElem_sorted hks hj, Int.toNat_of_nonneg hp]
    · rintro ⟨q, hq, rfl⟩
      have hq' := (hmemK q).1 hq
      exact ttSlot_of_mem hks ((mem_pts_iff rfl).1 hq') (hA q hq')

/-! ### The position thresholds on R4's grid of `B` -/

theorem pIdx_le (ksB : List Key) (a : ℕ) : pIdx ksB a ≤ ksB.length := List.length_filter_le _ _

theorem pIdx_mono (ksB : List Key) {a b : ℕ} (h : a ≤ b) : pIdx ksB a ≤ pIdx ksB b :=
  (filter_sublist_of_imp ksB (fun k hk => by
    simp only [decide_eq_true_eq] at hk ⊢; omega)).length_le

theorem fst_le_of_lt {k k' : Key} (h : k < k') : (ofLex k).1 ≤ (ofLex k').1 := by
  rw [← toLex_ofLex k, ← toLex_ofLex k', Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- In a sorted universe, the slot `m` lies below the threshold `pIdx a` iff its position is
`< a`. -/
theorem lt_pIdx_iff {ksB : List Key} (hksB : ksB.Pairwise (· < ·)) (a : ℕ) {m : ℕ}
    (hm : m < ksB.length) : m < pIdx ksB a ↔ (ofLex ksB[m]).1 < a := by
  obtain ⟨t, ht⟩ := filter_prefix (· < ·) (fun k : Key => decide ((ofLex k).1 < (a : ℤ)))
    (fun x y hxy hy => by
      simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt (fst_le_of_lt hxy) hy) ksB hksB
  unfold pIdx
  rw [ht, List.length_take]
  constructor
  · intro hlt
    have hmem : (ksB.take t)[m]'(by rw [List.length_take]; exact hlt) ∈
        ksB.filter (fun k : Key => decide ((ofLex k).1 < (a : ℤ))) := by
      rw [ht]; exact List.getElem_mem _
    rw [List.getElem_take] at hmem
    simpa using (List.mem_filter.1 hmem).2
  · intro h
    have hmem : ksB[m] ∈ ksB.filter (fun k : Key => decide ((ofLex k).1 < (a : ℤ))) :=
      List.mem_filter.2 ⟨List.getElem_mem _, by simpa using h⟩
    rw [ht] at hmem
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
    rw [List.getElem_take] at he
    have := getElem_inj_of_sorted hksB (by rw [List.length_take] at hi; omega) hm he
    rw [List.length_take] at hi
    omega

/-- R4's key window `(kAt ksB (pIdx a), kAt ksB (pIdx b)]` holds a point of `B` (key in `ksB`)
iff its value (a position of `A`) is in `a .. b−1`. -/
theorem inWin_pIdx {ksB : List Key} (hksB : ksB.Pairwise (· < ·)) (a b : ℕ) {x : Pt}
    (hx : key x ∈ ksB) :
    inWin (kAt ksB (pIdx ksB a)) (kAt ksB (pIdx ksB b)) x = decide ((a : ℤ) ≤ x.2 ∧ x.2 < b) := by
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hx
  have hk : (key x : WithBot Key) = kAt ksB (m + 1) := by rw [kAt_succ ksB hm, he]
  have h := inWin_kAt_iff hksB (pIdx_le ksB a) (pIdx_le ksB b) (by omega : m + 1 ≤ ksB.length) hk
  have ha := lt_pIdx_iff hksB a hm
  have hb := lt_pIdx_iff hksB b hm
  rw [he] at ha hb
  simp only [key, ofLex_toLex] at ha hb
  by_cases hc : (a : ℤ) ≤ x.2 ∧ x.2 < b
  · rw [decide_eq_true hc]; exact h.2 ⟨by omega, by omega⟩
  · rw [decide_eq_false hc]
    cases hw : inWin (kAt ksB (pIdx ksB a)) (kAt ksB (pIdx ksB b)) x
    · rfl
    · exact absurd ⟨by have := (h.1 hw).1; omega, by have := (h.1 hw).2; omega⟩ hc

/-- The key of a point of `B` is in a covering universe. -/
theorem key_bPt_mem {ks ksB : List Key} (hcov : TTCover ks ksB) {q : Pt} (hk : key q ∈ ks) :
    key (bPt ks q) ∈ ksB := by
  have hi := List.idxOf_lt_length_of_mem hk
  have h := hcov _ hi
  rw [List.getElem_idxOf] at h
  simp only [key, ofLex_toLex, neg_neg] at h
  exact h (by omega)

/-- The common step: a key-filtered piece of `B`, read in R4's position window. -/
theorem winD_bPt {ks ksB : List Key} (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB)
    {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (hDk : ∀ q ∈ D, key q ∈ ks)
    (P : Pt → Bool) (l r : ℕ) :
    winD (((keySort D).filter P).map (bPt ks)) (kAt ksB (pIdx ksB l)) (kAt ksB (pIdx ksB (r + 1))) =
      lis ((D.filter (fun q => P q && inPos l (r + 1) q)).map Prod.snd) := by
  unfold winD
  rw [List.filter_congr (q := fun x : Pt => decide ((l : ℤ) ≤ x.2 ∧ x.2 < ((r + 1 : ℕ) : ℤ)))
      (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hq' : q ∈ D := (List.perm_insertionSort _ D).subset (List.mem_of_mem_filter hq)
      exact inWin_pIdx hksB l (r + 1) (key_bPt_mem hcov (hDk q hq'))),
    List.filter_map, List.map_map, List.filter_filter, ← lis_keySort_filter hD]
  congr 2
  · exact List.filter_congr fun q _ => by
      simp only [Function.comp_apply, bPt, inPos, Bool.and_comm]
      congr 1
      simp only [Nat.cast_le, decide_eq_decide]
      omega

/-- **Lemma T at the root** (`tt_root_kernel`): R4's root window matrix of `B`, read on `ksB` at
the position thresholds of `[l, r]`, is `min(LIS(A[l..r]), τ)`. -/
theorem tt_root_kernel (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (A : Arr)
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks) {l r : ℕ} (hlr : l ≤ r) (hr : r < A.length) :
    gridC τ (pts (ttArr ks A) 0 (ks.length - 1)) ksB (pIdx ksB l) (pIdx ksB (r + 1)) =
      min (rangeLis A l r) τ := by
  rw [gridC_eq, ← posC_root τ A hlr hr, pts_ttArr hks A hA]
  have h := winD_bPt hksB hcov (pts_pairwise A 0 (A.length - 1)) hA (fun _ => true) l r
  rw [List.filter_true] at h
  rw [h]
  rfl

/-- The points of a node of `B` (slots `lo .. hi`) are the elements of `A` in the key interval
`(kAt ks lo, kAt ks (hi+1)]`, in key order. -/
theorem pts_ttArr_node {ks : List Key} (hks : ks.Pairwise (· < ·)) (A : Arr)
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < ks.length) :
    pts (ttArr ks A) lo hi =
      ((keySort (pts A 0 (A.length - 1))).filter (inWin (kAt ks lo) (kAt ks (hi + 1)))).map
        (bPt ks) := by
  have hsplit : pts (ttArr ks A) lo hi =
      (pts (ttArr ks A) 0 (ks.length - 1)).filter (fun x => decide (lo ≤ x.1 ∧ x.1 ≤ hi)) := by
    refine pos_eq_of_mem_iff (pts_pairwise _ _ _) ((pts_pairwise _ _ _).filter _) fun x => ?_
    rw [List.mem_filter, kt_mem_pts, kt_mem_pts]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨Nat.zero_le _, by omega, h3⟩, h1, h2⟩
    · rintro ⟨⟨-, -, h3⟩, h1, h2⟩; exact ⟨h1, h2, h3⟩
  rw [hsplit, pts_ttArr hks A hA, List.filter_map]
  congr 1
  refine List.filter_congr fun q hq => ?_
  have hk := hA q ((List.perm_insertionSort _ _).subset hq)
  have hiq := List.idxOf_lt_length_of_mem hk
  have hkey : (key q : WithBot Key) = kAt ks (ks.idxOf (key q) + 1) := by
    rw [kAt_succ ks hiq, List.getElem_idxOf]
  have h := inWin_kAt_iff hks (by omega : lo ≤ ks.length) (by omega : hi + 1 ≤ ks.length)
    (by omega : ks.idxOf (key q) + 1 ≤ ks.length) hkey
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, h, decide_eq_true_iff]
  simp only [bPt]
  omega

/-- **Goal 2, Lemma T at a node** (`tt_node_kernel`). For every node of R4's tree over `B`, i.e.
every slot interval `lo .. hi` (the key interval `(kAt ks lo, kAt ks (hi+1)]` of `A`), R4's capped
window matrix of the node on the grid of `ksB`, at the position thresholds of `[l, r]`, is the
τ-capped LIS of the elements of `A` at positions `l .. r` with keys in that interval. -/
theorem tt_node_kernel (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (A : Arr)
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks) {lo hi l r : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < ks.length) (hr : r < A.length) :
    gridC τ (pts (ttArr ks A) lo hi) ksB (pIdx ksB l) (pIdx ksB (r + 1)) =
      min (winD (pts A l r) (kAt ks lo) (kAt ks (hi + 1))) τ := by
  rw [gridC_eq, pts_ttArr_node hks A hA hlo hhi,
    winD_bPt hksB hcov (pts_pairwise A 0 (A.length - 1)) hA _ l r, ← filter_inPos_pts A hr]
  unfold winD
  rw [List.filter_filter]

/-! ### The tie-break -/

/-- **The opposite tie-break is wrong** (REVIEW_proof.md §1, M2): ordering the elements of
`A = [0, 0]` by `(A[p], +p)` lists the positions `0, 1`, whose LIS is 2, while `LIS(A) = 1`;
ordering by the key `(A[p], −p)` lists `1, 0`, LIS 1. -/
theorem tt_tiebreak_counterexample :
    lis (((pts [some 0, some 0] 0 1).insertionSort
        (fun p q => toLex (p.2, (p.1 : ℤ)) ≤ toLex (q.2, (q.1 : ℤ)))).map
          (fun q => (q.1 : ℤ))) = 2 ∧
      rangeLis [some 0, some 0] 0 1 = 1 ∧
      lis ((keySort (pts [some 0, some 0] 0 1)).map (fun q => (q.1 : ℤ))) = 1 := by
  decide

end RangeLIS
