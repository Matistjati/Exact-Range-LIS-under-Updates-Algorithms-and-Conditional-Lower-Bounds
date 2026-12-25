import RangeLIS.BSearch
import RangeLIS.ZoneGrid
import RangeLIS.KernelGrid

/-!
# Theorem U, correctness: one node of the capped kernel tree

Prose: `research/2026-11-10-delete-phase-product/PROOF.md` §3, steps 1–3. Definitions in
`RangeLIS/UpdateDefs.lean`. The parent's new kernel (`φ` of every row, `λ` of every column) is
computed from the old one and the updated children by `nodePhi` and `nodeLam`: only the rows
and columns of `nodeRowSet`/`nodeColSet` (at most `τ + 1` each, F4) are searched, and a
searched window that contains `k` is evaluated by Theorems Z and Z′ (`nodeF`). Both phases
(insert and delete) are the hypothesis `NodePhase.phase`.
-/

namespace RangeLIS

variable {τ N k : ℕ} {Cold Cnew Cc Cu : ℕ → ℕ → ℕ}

/-! ### Binary search with a threshold predicate -/

/-- If `P x ↔ v ≤ x` on `[lo, hi)` and `lo ≤ v ≤ hi`, `bsearch` returns `v`. -/
theorem bsearch_eq_of_iff (P : ℕ → Bool) {lo hi v : ℕ} (hv1 : lo ≤ v) (hv2 : v ≤ hi)
    (hP : ∀ x, lo ≤ x → x < hi → (P x = true ↔ v ≤ x)) : (bsearch P lo hi).1 = v := by
  obtain ⟨h1, h2, h3, h4⟩ := bsearch_spec P (lo := lo) (hi := hi) (by omega)
    (fun x y hx hxy hy hPx => (hP y (by omega) hy).2 (((hP x hx (by omega)).1 hPx).trans hxy))
  apply le_antisymm
  · by_contra hc
    have hf := h4 v hv1 (by omega)
    have ht := (hP v hv1 (by omega)).2 le_rfl
    rw [hf] at ht
    exact Bool.false_ne_true ht
  · rcases Nat.lt_or_ge (bsearch P lo hi).1 hi with hlt | hge
    · exact (hP _ h1 hlt).1 (h3 hlt)
    · omega

/-! ### The sequential LOCATE -/

/-- The predicate of `IsZoneD` at `j` for a sequence `D`. -/
def zq (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) (D : ℕ → ℕ) (j b : ℕ) : Prop :=
  Cu K b + ((Finset.Ico 1 j).filter (fun i => D i ≤ b)).card < j + Cu (zr Cc N K j) b

/-- Under the recursion, the predicate at `j` is monotone in `b ≥ r_j` (via `zone_step` and the
thresholds of `zone_threshold_exists`, as in `zoneD_bridge`). -/
theorem zq_mono (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) {D : ℕ → ℕ} (hD : IsZoneD Cc Cu N K D)
    {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ (zcols Cc N K).length) {b b' : ℕ}
    (hrb : zr Cc N K j ≤ b) (hbb : b ≤ b') (hb' : b' ≤ N) (hP : zq Cc Cu N K D j b) :
    zq Cc Cu N K D j b' := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  unfold zq at *
  have H := zoneHyp_grid (Cc := Cc) hu hK
  obtain ⟨D', hD'⟩ := zone_threshold_exists H
  have br := zoneD_bridge hu hK hD hD'
  have hcount : ∀ c : ℕ, K ≤ c → c ≤ N →
      zoneG (zrz Cc N K) (zQ Cc Cu N K) j' c =
        (Cu K c : ℤ) + (((Finset.Ico 1 (j' + 1)).filter (fun i => D i ≤ c)).card : ℤ) := by
    intro c h1 h2
    rw [zone_count H D' (fun j hj b _ => hD' j hj b) (by omega) (zrz_zero_le h1), zQ_nat Cc Cu h2,
      zr_zero]
    have hset : Finset.Icc 1 j' = Finset.Ico 1 (j' + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hset, Finset.filter_congr (fun i hi => br i (by simp at hi; omega) (by simp at hi; omega)
      c h1 h2)]
  have hstep : ∀ c : ℕ, zr Cc N K (j' + 1) ≤ c → c ≤ N →
      (zoneG (zrz Cc N K) (zQ Cc Cu N K) (j' + 1) c =
          zoneG (zrz Cc N K) (zQ Cc Cu N K) j' c + 1 ↔
        Cu K c + ((Finset.Ico 1 (j' + 1)).filter (fun i => D i ≤ c)).card <
          (j' + 1) + Cu (zr Cc N K (j' + 1)) c) := by
    intro c h1 h2
    have hKc : K ≤ c := (zr_le (C := Cc) hK hjq).1.trans h1
    have up := (zone_step H (show j' < (zcols Cc N K).length by omega) c).2
    rw [zoneG_succ_of_le (show zrz Cc N K (j' + 1) ≤ c by simp only [zrz]; exact_mod_cast h1)]
      at up ⊢
    rw [hcount c hKc h2, zQ_nat Cc Cu h2] at up ⊢
    rcases le_total ((Cu K c : ℤ) + (((Finset.Ico 1 (j' + 1)).filter (fun i => D i ≤ c)).card : ℤ))
      (((j' + 1 : ℕ) : ℤ) + (Cu (zr Cc N K (j' + 1)) c : ℤ)) with h | h
    · rw [max_eq_right h] at up ⊢; push_cast at up h ⊢; omega
    · rw [max_eq_left h]; push_cast at h ⊢; omega
  have d1 := (hD' j' (by omega) b).1 ((hstep b hrb (hbb.trans hb')).2 hP)
  have d2 : D' (j' + 1) ≤ ((b' : ℤ) : WithTop ℤ) :=
    d1.trans (WithTop.coe_le_coe.2 (by exact_mod_cast hbb))
  exact (hstep b' (hrb.trans hbb) hb').1 ((hD' j' (by omega) b').2 d2)

/-- Under the recursion, the predicate at `j` holds on `[r_j, N]` exactly from `D j` on. -/
theorem zq_iff (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) {D : ℕ → ℕ} (hD : IsZoneD Cc Cu N K D)
    {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ (zcols Cc N K).length) {b : ℕ}
    (hrb : zr Cc N K j ≤ b) (hb : b ≤ N) : zq Cc Cu N K D j b ↔ D j ≤ b := by
  obtain ⟨h1, -, h3, h4⟩ := hD j hj1 hjq
  constructor
  · intro hP
    by_contra hc
    exact h4 b hrb (not_le.1 hc) hb hP
  · intro hle
    exact zq_mono hu hK hD hj1 hjq h1 hle hb (h3 (hle.trans hb))

/-- The accumulator of `zoneDs` after `n` steps. -/
def zacc (Cc Cu : ℕ → ℕ → ℕ) (N K n : ℕ) : List ℕ × ℕ :=
  (List.range n).foldl
    (fun acc j0 =>
      let r := bsearch
        (fun b => decide (Cu K b + (acc.1.filter (fun d => d ≤ b)).length <
          (j0 + 1) + Cu (zr Cc N K (j0 + 1)) b))
        (zr Cc N K (j0 + 1)) (N + 1)
      (acc.1 ++ [r.1], acc.2 + r.2))
    ([], 0)

/-- The value found at step `n` (`D_{n+1}`). -/
def zx (Cc Cu : ℕ → ℕ → ℕ) (N K n : ℕ) : ℕ :=
  (bsearch
    (fun b => decide (Cu K b + ((zacc Cc Cu N K n).1.filter (fun d => d ≤ b)).length <
      (n + 1) + Cu (zr Cc N K (n + 1)) b))
    (zr Cc N K (n + 1)) (N + 1)).1

theorem zoneDs_eq (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) :
    zoneDs Cc Cu N K = zacc Cc Cu N K (zcols Cc N K).length := rfl

theorem zacc_succ (Cc Cu : ℕ → ℕ → ℕ) (N K n : ℕ) :
    (zacc Cc Cu N K (n + 1)).1 = (zacc Cc Cu N K n).1 ++ [zx Cc Cu N K n] := by
  simp only [zacc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem zacc_length (Cc Cu : ℕ → ℕ → ℕ) (N K n : ℕ) : (zacc Cc Cu N K n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zacc_succ, List.length_append, ih]; rfl

theorem zacc_getD (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) {n m i : ℕ} (hnm : n ≤ m) (hi : i < n) (d : ℕ) :
    (zacc Cc Cu N K m).1.getD i d = (zacc Cc Cu N K n).1.getD i d := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [zacc_succ, ← ih]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [zacc_length]; omega)]

theorem zD_eq_zx (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ (zcols Cc N K).length) : zD Cc Cu N K i = zx Cc Cu N K (i - 1) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [zD, zoneDs_eq, zacc_getD Cc Cu N K hi (by omega), zacc_succ]
  simp [List.getD_eq_getElem?_getD, zacc_length]

theorem zacc_count (Cc Cu : ℕ → ℕ → ℕ) (N K b : ℕ) :
    ∀ n, n ≤ (zcols Cc N K).length →
      ((zacc Cc Cu N K n).1.filter (fun d => d ≤ b)).length =
        ((Finset.Ico 1 (n + 1)).filter (fun i => zD Cc Cu N K i ≤ b)).card := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hs : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [zacc_succ, List.filter_append, List.length_append, ih (by omega), hs, Finset.filter_insert,
      zD_eq_zx Cc Cu N K (by omega) hn, Nat.add_sub_cancel]
    by_cases hx : zx Cc Cu N K n ≤ b
    · simp only [hx, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      simp [hx]
    · simp [hx]

/-- The sequential LOCATE (`zoneDs`) solves the recursion of Theorem Z. -/
theorem zoneDs_isZoneD (Cc : ℕ → ℕ → ℕ) (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) :
    IsZoneD Cc Cu N K (zD Cc Cu N K) := by
  obtain ⟨D0, hD0⟩ := zoneD_exists Cc Cu N K
  have heq : ∀ j, 1 ≤ j → j ≤ (zcols Cc N K).length → zD Cc Cu N K j = D0 j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj1 hjq
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hr := zr_le (C := Cc) hK hjq
    have hDj := (hD0 (j' + 1) hj1 hjq).2.1
    rw [zD_eq_zx Cc Cu N K hj1 hjq, Nat.add_sub_cancel, zx]
    refine bsearch_eq_of_iff _ (hD0 (j' + 1) hj1 hjq).1 hDj (fun x hx1 hx2 => ?_)
    rw [decide_eq_true_iff, zacc_count Cc Cu N K x j' (by omega),
      Finset.filter_congr (q := fun i => D0 i ≤ x) (fun i hi => by
        simp only [Finset.mem_Ico] at hi; rw [ih i hi.2 hi.1 (by omega)])]
    exact zq_iff hu hK hD0 hj1 hjq hx1 (by omega)
  intro j hj1 hjq
  have hf : ∀ b, (Finset.Ico 1 j).filter (fun i => zD Cc Cu N K i ≤ b) =
      (Finset.Ico 1 j).filter (fun i => D0 i ≤ b) := fun b =>
    Finset.filter_congr (fun i hi => by
      simp only [Finset.mem_Ico] at hi; rw [heq i hi.1 (by omega)])
  simp only [hf, heq j hj1 hjq]
  exact hD0 j hj1 hjq

/-! ### Step 1: windows of the parent -/

/-- **Step 1 of Theorem U.** Every window of the parent after the phase is `nodeF`. -/
theorem nodeF_eq (h : NodePhase τ N k Cold Cnew Cc Cu) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    nodeF τ Cold Cc Cu N k a b = Cnew a b := by
  unfold nodeF
  split_ifs with hk
  · obtain ⟨hak, hkb⟩ := hk
    have hK : k - 1 ≤ N := by omega
    have haK : a ≤ k - 1 := by omega
    have hKb : k - 1 ≤ b := by omega
    have hZ := zone_identity_grid h.hc h.hu hK (zoneDs_isZoneD Cc h.hu hK) haK hKb hb
    have hZ' := zone_mirror_grid h.hc h.hu hK
      (zoneDs_isZoneD (krev N Cu) (krev_kwin h.hc) (show N - (k - 1) ≤ N by omega)) haK hKb hb
    have e2 : zoneVal Cc Cu N (k - 1) a b =
        (((Finset.Icc (k - 1) b).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) := by
      rw [hZ]; rfl
    have e3 : krev N Cu (N - b) (N - (k - 1)) = Cu (k - 1) b := by
      simp only [krev, Nat.sub_sub_self hK, Nat.sub_sub_self hb]
    have e4 : krev N Cc (N - (k - 1)) (N - a) = Cc a (k - 1) := by
      simp only [krev, Nat.sub_sub_self hK, Nat.sub_sub_self (haK.trans hK)]
    have e1 : zoneValMirror Cc Cu N (k - 1) a b =
        (((Finset.Icc a (k - 1)).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) := by
      rw [zoneValMirror, zoneVal, e3, e4, hZ', zoneEntry]
      ring
    have hI : Finset.Icc a b = Finset.Icc a (k - 1) ∪ Finset.Icc (k - 1) b := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [h.prod a b hab hb, hI, Finset.sup_union, e1, e2, ← Nat.cast_max, Int.toNat_natCast,
      max_comm]
  · exact h.agree a b hab hb (by omega)

/-! ### F4 in both phases -/

theorem phase_cross_rows (h : NodePhase τ N k Cold Cnew Cc Cu) {s : ℕ} (hs1 : 1 ≤ s)
    (hsN : s ≤ N) (hsk : s ≠ k) (hne : kPhi Cold N s ≠ kPhi Cnew N s) :
    s < k ∧ k ≤ kPhi Cold N s ∧ k ≤ kPhi Cnew N s := by
  rcases h.phase with hp | hp
  · have := kernel_cross_rows h.hnew h.hold h.hk1 h.hkN
      (fun a b hab hb hout => (h.agree a b hab hb hout).symm) hp hs1 hsN hsk (Ne.symm hne)
    omega
  · have := kernel_cross_rows h.hold h.hnew h.hk1 h.hkN h.agree hp hs1 hsN hsk hne
    omega

theorem phase_cross_cols (h : NodePhase τ N k Cold Cnew Cc Cu) {r : ℕ} (hr1 : 1 ≤ r)
    (hrN : r ≤ N) (hrk : r ≠ k) (hne : kLam Cold r ≠ kLam Cnew r) :
    k < r ∧ kLam Cold r ≤ k := by
  rcases h.phase with hp | hp
  · have := kernel_cross_cols h.hnew h.hold h.hk1 h.hkN
      (fun a b hab hb hout => (h.agree a b hab hb hout).symm) hp hr1 hrN hrk (Ne.symm hne)
    omega
  · have := kernel_cross_cols h.hold h.hnew h.hk1 h.hkN h.agree hp hr1 hrN hrk hne
    omega

/-! ### Steps 2 and 3 -/

/-- **Step 2 of Theorem U.** The new death of every row. -/
theorem nodePhi_eq (h : NodePhase τ N k Cold Cnew Cc Cu) {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    nodePhi τ Cold Cc Cu N k s = kPhi Cnew N s := by
  unfold nodePhi
  split_ifs with hmem
  · simp only [nodeRowSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo] at hmem
    have hsk : s ≤ k := by omega
    have hge : k ≤ kPhi Cnew N s := by
      rcases hmem with rfl | ⟨⟨_, hlt⟩, hkp⟩
      · exact kPhi_ge _ (by omega)
      · by_cases he : kPhi Cold N s = kPhi Cnew N s
        · omega
        · exact (phase_cross_rows h hs1 hsN (by omega) he).2.2
    unfold nodeRowSearch
    refine bsearch_eq_of_iff _ hge (kPhi_le_succ _ _ _) (fun x hx1 hx2 => ?_)
    rw [decide_eq_true_iff, nodeF_eq h (by omega) (by omega), nodeF_eq h (by omega) (by omega),
      ← not_lt, ← kPhi_lt_iff h.hnew hs1 (by omega) (by omega), not_lt]
  · have hsk : s ≠ k := fun e => hmem (e ▸ Finset.mem_insert_self _ _)
    by_contra hne
    have hc := phase_cross_rows h hs1 hsN hsk hne
    exact hmem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, hc.1⟩, hc.2.1⟩))

/-- **Step 3 of Theorem U.** The new `λ` of every column (unmatched columns included). -/
theorem nodeLam_eq (h : NodePhase τ N k Cold Cnew Cc Cu) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    nodeLam τ Cold Cc Cu N k r = kLam Cnew r := by
  unfold nodeLam
  split_ifs with hmem
  · unfold nodeColSearch
    refine bsearch_eq_of_iff _ (Nat.zero_le _) (kLam_le_self _ _) (fun x _ hx2 => ?_)
    rw [decide_eq_true_iff, nodeF_eq h (by omega) (by omega), nodeF_eq h (by omega) (by omega),
      kLam_le_iff h.hnew hx2 hrN]
  · have hrk : r ≠ k := fun e => hmem (e ▸ Finset.mem_insert_self _ _)
    by_contra hne
    have hc := phase_cross_cols h hr1 hrN hrk hne
    exact hmem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hc.1, hrN⟩, hc.2⟩))

/-! ### The hypotheses on point lists -/

/-- A phase on point lists is a `NodePhase`: the parent `c ++ u` before, `c' ++ u'` after, the
points off key `kAt ks k` unchanged, and that key absent in one version. -/
theorem nodePhase_gridC (τ : ℕ) {c u c' u' : List Pt} {ks : List Key}
    (hks : ks.Pairwise (· < ·))
    (hold : (c ++ u).Pairwise (fun x y => x.1 < y.1))
    (hnew : (c' ++ u').Pairwise (fun x y => x.1 < y.1))
    (hsub : ∀ p ∈ c ++ u, key p ∈ ks) (hsub' : ∀ p ∈ c' ++ u', key p ∈ ks)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ ks.length)
    (hflt : (c ++ u).filter (fun p => (key p : WithBot Key) ≠ kAt ks k) =
      (c' ++ u').filter (fun p => (key p : WithBot Key) ≠ kAt ks k))
    (hph : (∀ p ∈ c ++ u, (key p : WithBot Key) ≠ kAt ks k) ∨
      (∀ p ∈ c' ++ u', (key p : WithBot Key) ≠ kAt ks k)) :
    NodePhase τ ks.length k (gridC τ (c ++ u) ks) (gridC τ (c' ++ u') ks) (gridC τ c' ks)
      (gridC τ u' ks) := by
  have hc' := (List.pairwise_append.1 hnew).1
  have hu' := (List.pairwise_append.1 hnew).2.1
  refine ⟨gridC_kwin τ hold hks hsub, gridC_kwin τ hnew hks hsub',
    gridC_kwin τ hc' hks (fun p hp => hsub' p (List.mem_append_left _ hp)),
    gridC_kwin τ hu' hks (fun p hp => hsub' p (List.mem_append_right _ hp)), hk1, hkN,
    fun a b hab hb => gridC_product τ hnew hks hsub' hab hb, fun a b hab hb hout => ?_, ?_⟩
  · rw [gridC_agree τ (c ++ u) hks hk1 hkN hab hb hout,
      gridC_agree τ (c' ++ u') hks hk1 hkN hab hb hout, hflt]
  · rcases hph with hp | hp
    · exact Or.inl fun a ha => gridC_absent τ _ hks hsub hk1 hkN hp ha
    · exact Or.inr fun a ha => gridC_absent τ _ hks hsub' hk1 hkN hp ha

end RangeLIS
