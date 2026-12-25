import RangeLIS.NodeUpdate
import RangeLIS.NodeCost
import RangeLIS.Fold

/-!
# Theorem U on the whole tree, and queries by folding nodes

Definitions (`PTree`, `STree`, `KTrue`, `PTree.Phase`, `treeUpdate`, `treeCost`, `cntC`,
`capProd`, `capFold`) in `RangeLIS/UpdateDefs.lean`. Prose:
`research/2026-11-10-delete-phase-product/PROOF.md` §3 (the tree; every ancestor in turn) and
§4 (a query folds `O(log n)` nodes by F3). The tree reads every window value from stored
deaths by one count (`cntC`, F2), so the stored data alone drive the update.

**Proof structure.** The node theorems (`nodePhi_eq`, `nodeLam_eq`, `nodeCost_le`) are stated
for exact window matrices; the tree passes `cntC` of stored deaths instead. `cntC` of true
deaths equals the window matrix on the grid `a ≤ b ≤ N` (`cntC_kPhi`), and every node-level
definition reads its matrices only there (`GridEq` and the `*_congr` lemmas below).
-/

namespace RangeLIS

/-- F2 as the tree uses it: counting stored true deaths gives the window values. -/
theorem cntC_kPhi {N : ℕ} {C : ℕ → ℕ → ℕ} (hC : KWin N C) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    cntC (kPhi C N) a b = C a b := by
  unfold cntC
  exact (kernel_rows hC hab hb).symm

/-! ### The node definitions read their matrices only on the grid -/

/-- Two matrices agree on the grid `a ≤ b ≤ N`. -/
def GridEq (N : ℕ) (C C' : ℕ → ℕ → ℕ) : Prop := ∀ a b, a ≤ b → b ≤ N → C a b = C' a b

section Congr

variable {N : ℕ} {C C' Cold Cc Cu Cold' Cc' Cu' : ℕ → ℕ → ℕ}

theorem kPhi_congr (h : GridEq N C C') (s : ℕ) : kPhi C N s = kPhi C' N s := by
  unfold kPhi
  apply Nat.find_congr'
  intro b
  constructor
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, by rwa [← h _ _ (by omega) h2, ← h _ _ h1 h2]⟩
  · rintro (h1 | ⟨h1, h2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, by rwa [h _ _ (by omega) h2, h _ _ h1 h2]⟩

theorem kLam_congr (h : GridEq N C C') {r : ℕ} (hr : r ≤ N) : kLam C r = kLam C' r := by
  unfold kLam
  apply Nat.find_congr'
  intro a
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by rwa [← h _ _ (by omega) (by omega), ← h _ _ (by omega) hr]⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by rwa [h _ _ (by omega) (by omega), h _ _ (by omega) hr]⟩

theorem krev_congr (h : GridEq N C C') : GridEq N (krev N C) (krev N C') :=
  fun a b hab hb => h _ _ (by omega) (by omega)

theorem zcols_congr (h : GridEq N C C') (K : ℕ) : zcols C N K = zcols C' N K := by
  unfold zcols
  congr 1
  exact Finset.filter_congr fun r hr => by
    rw [kLam_congr h (Finset.mem_Ioc.1 hr).2]

theorem zr_congr (h : GridEq N C C') (K j : ℕ) : zr C N K j = zr C' N K j := by
  unfold zr; rw [zcols_congr h]

/-- `r_j ≤ N` for every `j` (out of range it is `0`). -/
theorem zr_le_N (C : ℕ → ℕ → ℕ) {K : ℕ} (hK : K ≤ N) (j : ℕ) : zr C N K j ≤ N := by
  unfold zr
  split_ifs
  · exact hK
  · rcases Nat.lt_or_ge (j - 1) (zcols C N K).length with hj | hj
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact (mem_zcols.1 (List.getElem_mem hj)).2.1
    · simp [List.getElem?_eq_none hj]

theorem bsearch_congr {P P' : ℕ → Bool} :
    ∀ n lo hi, hi - lo = n → (∀ x, lo ≤ x → x < hi → P x = P' x) →
      bsearch P lo hi = bsearch P' lo hi := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn h
    conv_lhs => rw [bsearch]
    conv_rhs => rw [bsearch]
    by_cases hlt : lo < hi
    · simp only [hlt, dite_true]
      rw [h ((lo + hi) / 2) (by omega) (by omega),
        ih (((lo + hi) / 2) - lo) (by omega) lo ((lo + hi) / 2) rfl
          (fun x h1 h2 => h x h1 (by omega)),
        ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl
          (fun x h1 h2 => h x (by omega) h2)]
    · simp only [hlt, dite_false]

theorem zoneDs_congr (hc : GridEq N Cc Cc') (hu : GridEq N Cu Cu') {K : ℕ} (hK : K ≤ N) :
    zoneDs Cc Cu N K = zoneDs Cc' Cu' N K := by
  unfold zoneDs
  rw [zcols_congr hc]
  apply List.foldl_ext
  intro acc j0 hj0
  have hj := List.mem_range.1 hj0
  have hzr := zr_le (C := Cc') (N := N) (K := K) (i := j0 + 1) hK (by omega)
  rw [zr_congr hc,
    bsearch_congr _ _ _ rfl (P' := fun b => decide (Cu' K b + (acc.1.filter (fun d => d ≤ b)).length <
      (j0 + 1) + Cu' (zr Cc' N K (j0 + 1)) b)) (fun x h1 h2 => by
        rw [hu K x (by omega) (by omega), hu _ x h1 (by omega)])]

theorem zD_congr (hc : GridEq N Cc Cc') (hu : GridEq N Cu Cu') {K : ℕ} (hK : K ≤ N) (i : ℕ) :
    zD Cc Cu N K i = zD Cc' Cu' N K i := by
  unfold zD; rw [zoneDs_congr hc hu hK]

theorem zoneEntry_congr (hc : GridEq N Cc Cc') (hu : GridEq N Cu Cu') {K : ℕ} (hK : K ≤ N)
    (a b : ℕ) : zoneEntry Cc Cu N K a b = zoneEntry Cc' Cu' N K a b := by
  have e1 : ∀ i, kLam Cc (zr Cc N K i) = kLam Cc' (zr Cc' N K i) := fun i => by
    rw [zr_congr hc, kLam_congr hc (zr_le_N Cc' hK i)]
  unfold zoneEntry
  exact Finset.sup'_congr _ (by rw [zcols_congr hc]) fun j _ => by
    simp only [e1, zD_congr hc hu hK]

theorem zoneVal_congr (hc : GridEq N Cc Cc') (hu : GridEq N Cu Cu') {K a b : ℕ} (haK : a ≤ K)
    (hKb : K ≤ b) (hb : b ≤ N) : zoneVal Cc Cu N K a b = zoneVal Cc' Cu' N K a b := by
  unfold zoneVal
  rw [hc a K haK (by omega), hu K b hKb hb, zoneEntry_congr hc hu (by omega)]

theorem nodeF_congr {τ k : ℕ} (ho : GridEq N Cold Cold') (hc : GridEq N Cc Cc')
    (hu : GridEq N Cu Cu') {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    nodeF τ Cold Cc Cu N k a b = nodeF τ Cold' Cc' Cu' N k a b := by
  unfold nodeF zoneValMirror
  split_ifs with h
  · rw [zoneVal_congr hc hu (by omega) (by omega) hb,
      zoneVal_congr (krev_congr hu) (krev_congr hc) (by omega) (by omega) (by omega)]
  · exact ho a b hab hb

theorem nodeRowSet_congr {k : ℕ} (ho : GridEq N Cold Cold') :
    nodeRowSet Cold N k = nodeRowSet Cold' N k := by
  simp only [nodeRowSet, kPhi_congr ho]

theorem nodeColSet_congr {k : ℕ} (ho : GridEq N Cold Cold') :
    nodeColSet Cold N k = nodeColSet Cold' N k := by
  unfold nodeColSet
  congr 1
  exact Finset.filter_congr fun r hr => by rw [kLam_congr ho (Finset.mem_Ioc.1 hr).2]

theorem le_of_mem_nodeRowSet {k s : ℕ} (hs : s ∈ nodeRowSet Cold N k) : s ≤ k := by
  simp only [nodeRowSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo] at hs
  omega

theorem le_of_mem_nodeColSet {k r : ℕ} (hk : k ≤ N) (hr : r ∈ nodeColSet Cold N k) : r ≤ N := by
  simp only [nodeColSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc] at hr
  omega

theorem nodeRowSearch_congr {τ k s : ℕ} (ho : GridEq N Cold Cold') (hc : GridEq N Cc Cc')
    (hu : GridEq N Cu Cu') (hs : s ≤ k) :
    nodeRowSearch τ Cold Cc Cu N k s = nodeRowSearch τ Cold' Cc' Cu' N k s := by
  unfold nodeRowSearch
  exact bsearch_congr _ _ _ rfl fun x h1 h2 => by
    rw [nodeF_congr ho hc hu (by omega) (by omega), nodeF_congr ho hc hu (by omega) (by omega)]

theorem nodeColSearch_congr {τ k r : ℕ} (ho : GridEq N Cold Cold') (hc : GridEq N Cc Cc')
    (hu : GridEq N Cu Cu') (hr : r ≤ N) :
    nodeColSearch τ Cold Cc Cu N k r = nodeColSearch τ Cold' Cc' Cu' N k r := by
  unfold nodeColSearch
  exact bsearch_congr _ _ _ rfl fun x h1 h2 => by
    rw [nodeF_congr ho hc hu (by omega) (by omega), nodeF_congr ho hc hu (by omega) hr]

theorem nodePhi_congr {τ k : ℕ} (ho : GridEq N Cold Cold') (hc : GridEq N Cc Cc')
    (hu : GridEq N Cu Cu') (s : ℕ) :
    nodePhi τ Cold Cc Cu N k s = nodePhi τ Cold' Cc' Cu' N k s := by
  unfold nodePhi
  rw [nodeRowSet_congr ho]
  split_ifs with hs
  · rw [nodeRowSearch_congr ho hc hu (le_of_mem_nodeRowSet hs)]
  · exact kPhi_congr ho s

theorem nodeLam_congr {τ k : ℕ} (ho : GridEq N Cold Cold') (hc : GridEq N Cc Cc')
    (hu : GridEq N Cu Cu') {r : ℕ} (hr : r ≤ N) :
    nodeLam τ Cold Cc Cu N k r = nodeLam τ Cold' Cc' Cu' N k r := by
  unfold nodeLam
  rw [nodeColSet_congr ho]
  split_ifs with hs
  · rw [nodeColSearch_congr ho hc hu hr]
  · exact kLam_congr ho hr

theorem nodeCost_congr {τ k : ℕ} (hk : k ≤ N) (ho : GridEq N Cold Cold') (hc : GridEq N Cc Cc')
    (hu : GridEq N Cu Cu') :
    nodeCost τ Cold Cc Cu N k = nodeCost τ Cold' Cc' Cu' N k := by
  unfold nodeCost
  rw [zoneDs_congr hc hu (by omega), zoneDs_congr (krev_congr hu) (krev_congr hc) (by omega),
    zcols_congr hc, zcols_congr (krev_congr hu), nodeRowSet_congr ho, nodeColSet_congr ho]
  have e1 : ∑ s ∈ nodeRowSet Cold' N k, 12 * (nodeRowSearch τ Cold Cc Cu N k s).2 =
      ∑ s ∈ nodeRowSet Cold' N k, 12 * (nodeRowSearch τ Cold' Cc' Cu' N k s).2 :=
    Finset.sum_congr rfl fun s hs => by rw [nodeRowSearch_congr ho hc hu (le_of_mem_nodeRowSet hs)]
  have e2 : ∑ r ∈ nodeColSet Cold' N k, 12 * (nodeColSearch τ Cold Cc Cu N k r).2 =
      ∑ r ∈ nodeColSet Cold' N k, 12 * (nodeColSearch τ Cold' Cc' Cu' N k r).2 :=
    Finset.sum_congr rfl fun r hr => by
      rw [nodeColSearch_congr ho hc hu (le_of_mem_nodeColSet hk hr)]
  rw [e1, e2]

/-- Stored true deaths, counted, are the window matrix on the grid. -/
theorem cntC_gridEq {p : ℕ → ℕ} (hC : KWin N C) (hp : ∀ i, 1 ≤ i → i ≤ N → p i = kPhi C N i) :
    GridEq N (cntC p) C := by
  intro a b hab hb
  rw [← cntC_kPhi hC hab hb]
  unfold cntC
  congr 1
  exact Finset.filter_congr fun s hs => by
    rw [hp s (by have := (Finset.mem_Ioc.1 hs).1; omega) (by have := (Finset.mem_Ioc.1 hs).2; omega)]

end Congr

/-! ### Trees: keys, phases, stored kernels -/

theorem hasKey_false {kk : WithBot Key} {l : List Pt} :
    hasKey kk l = false ↔ ∀ p ∈ l, (key p : WithBot Key) ≠ kk := by
  simp [hasKey]

theorem hasKey_append_false {kk : WithBot Key} {l₁ l₂ : List Pt} :
    hasKey kk (l₁ ++ l₂) = false ↔ hasKey kk l₁ = false ∧ hasKey kk l₂ = false := by
  simp only [hasKey_false, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

theorem filter_noKey {kk : WithBot Key} {l : List Pt} (h : hasKey kk l = false) :
    l.filter (fun p => (key p : WithBot Key) ≠ kk) = l := by
  rw [List.filter_eq_self]
  intro p hp
  simpa using hasKey_false.1 h p hp

theorem Phase_filter {kk : WithBot Key} : ∀ {t t' : PTree}, PTree.Phase kk t t' →
    t.pts.filter (fun p => (key p : WithBot Key) ≠ kk) =
      t'.pts.filter (fun p => (key p : WithBot Key) ≠ kk)
  | .leaf _, .leaf _, h => h
  | .node _ _, .node _ _, h => by
      obtain ⟨h1, h2⟩ := h
      simp only [PTree.pts, List.filter_append, Phase_filter h1, Phase_filter h2]
  | .leaf _, .node _ _, h => h.elim
  | .node _ _, .leaf _, h => h.elim

/-- A phase that touches neither version changes nothing. -/
theorem Phase_eq_of_noKey {kk : WithBot Key} : ∀ {t t' : PTree}, PTree.Phase kk t t' →
    hasKey kk t.pts = false → hasKey kk t'.pts = false → t = t'
  | .leaf l, .leaf l', h, h1, h2 => by
      have e : l.filter (fun p => (key p : WithBot Key) ≠ kk) =
          l'.filter (fun p => (key p : WithBot Key) ≠ kk) := h
      rw [filter_noKey (l := l) h1, filter_noKey (l := l') h2] at e
      rw [e]
  | .node a b, .node a' b', h, h1, h2 => by
      obtain ⟨ha, hb⟩ := h
      obtain ⟨h1a, h1b⟩ := hasKey_append_false.1 h1
      obtain ⟨h2a, h2b⟩ := hasKey_append_false.1 h2
      rw [Phase_eq_of_noKey ha h1a h2a, Phase_eq_of_noKey hb h1b h2b]
  | .leaf _, .node _ _, h, _, _ => h.elim
  | .node _ _, .leaf _, h, _, _ => h.elim

theorem KTrue_phi {τ : ℕ} {ks : List Key} : ∀ {t : PTree} {s : STree}, KTrue τ ks t s →
    ∀ i, 1 ≤ i → i ≤ ks.length → s.phi i = kPhi (gridC τ t.pts ks) ks.length i
  | .leaf _, .leaf _ _, h, i, h1, h2 => (h i h1 h2).1
  | .node _ _, .node _ _ _ _, h, i, h1, h2 => (h.1 i h1 h2).1
  | .leaf _, .node _ _ _ _, h, _, _, _ => h.elim
  | .node _ _, .leaf _ _, h, _, _, _ => h.elim

/-- Position-distinct points have distinct keys: `kk` is in at most one of two consecutive
pieces. -/
theorem hasKey_not_both {kk : WithBot Key} {l₁ l₂ : List Pt}
    (h : (l₁ ++ l₂).Pairwise (fun x y => x.1 < y.1)) (h1 : hasKey kk l₁ = true)
    (h2 : hasKey kk l₂ = true) : False := by
  simp only [hasKey, List.any_eq_true, decide_eq_true_eq] at h1 h2
  obtain ⟨p, hp, ep⟩ := h1
  obtain ⟨p', hp', ep'⟩ := h2
  have hlt := (List.pairwise_append.1 h).2.2 p hp p' hp'
  have := key_inj (WithBot.coe_inj.1 (ep.trans ep'.symm))
  rw [this] at hlt
  exact lt_irrefl _ hlt

/-! ### The hypotheses of Theorem U, and their restriction to children -/

/-- The hypotheses of `tree_update_correct` and `tree_cost_le`, for one subtree. -/
structure THyp (τ : ℕ) (ks : List Key) (k : ℕ) (told tnew : PTree) (st : STree) : Prop where
  hold : told.pts.Pairwise (fun x y => x.1 < y.1)
  hnew : tnew.pts.Pairwise (fun x y => x.1 < y.1)
  hsub : ∀ p ∈ told.pts, key p ∈ ks
  hsub' : ∀ p ∈ tnew.pts, key p ∈ ks
  hph : PTree.Phase (kAt ks k) told tnew
  habs : (∀ p ∈ told.pts, (key p : WithBot Key) ≠ kAt ks k) ∨
    (∀ p ∈ tnew.pts, (key p : WithBot Key) ≠ kAt ks k)
  hst : KTrue τ ks told st

section Tree

variable {τ : ℕ} {ks : List Key} {k : ℕ}

theorem THyp.left {a b a' b' : PTree} {p m : ℕ → ℕ} {sa sb : STree}
    (h : THyp τ ks k (.node a b) (.node a' b') (.node p m sa sb)) : THyp τ ks k a a' sa where
  hold := (List.pairwise_append.1 h.hold).1
  hnew := (List.pairwise_append.1 h.hnew).1
  hsub := fun q hq => h.hsub q (List.mem_append_left _ hq)
  hsub' := fun q hq => h.hsub' q (List.mem_append_left _ hq)
  hph := h.hph.1
  habs := h.habs.imp (fun H q hq => H q (List.mem_append_left _ hq))
    (fun H q hq => H q (List.mem_append_left _ hq))
  hst := h.hst.2.1

theorem THyp.right {a b a' b' : PTree} {p m : ℕ → ℕ} {sa sb : STree}
    (h : THyp τ ks k (.node a b) (.node a' b') (.node p m sa sb)) : THyp τ ks k b b' sb where
  hold := (List.pairwise_append.1 h.hold).2.1
  hnew := (List.pairwise_append.1 h.hnew).2.1
  hsub := fun q hq => h.hsub q (List.mem_append_right _ hq)
  hsub' := fun q hq => h.hsub' q (List.mem_append_right _ hq)
  hph := h.hph.2
  habs := h.habs.imp (fun H q hq => H q (List.mem_append_right _ hq))
    (fun H q hq => H q (List.mem_append_right _ hq))
  hst := h.hst.2.2

/-- At a node, the old parent and the updated children form a `NodePhase`. -/
theorem THyp.nodePhase (hks : ks.Pairwise (· < ·)) (hk1 : 1 ≤ k) (hkN : k ≤ ks.length)
    {a b a' b' : PTree} {p m : ℕ → ℕ} {sa sb : STree}
    (h : THyp τ ks k (.node a b) (.node a' b') (.node p m sa sb)) :
    NodePhase τ ks.length k (gridC τ (a.pts ++ b.pts) ks) (gridC τ (a'.pts ++ b'.pts) ks)
      (gridC τ a'.pts ks) (gridC τ b'.pts ks) :=
  nodePhase_gridC τ (c := a.pts) (u := b.pts) (c' := a'.pts) (u' := b'.pts) hks h.hold h.hnew
    h.hsub h.hsub' hk1 hkN (Phase_filter h.hph) h.habs

/-- At a recomputed node at most one child holds the changed key. -/
theorem THyp.one_child {a b a' b' : PTree} {p m : ℕ → ℕ} {sa sb : STree}
    (h : THyp τ ks k (.node a b) (.node a' b') (.node p m sa sb)) :
    (hasKey (kAt ks k) a.pts = false ∧ hasKey (kAt ks k) a'.pts = false) ∨
      (hasKey (kAt ks k) b.pts = false ∧ hasKey (kAt ks k) b'.pts = false) := by
  rcases h.habs with H | H
  · have H' := hasKey_append_false.1 (hasKey_false.2 H)
    by_cases ha : hasKey (kAt ks k) a'.pts = true
    · right
      refine ⟨H'.2, ?_⟩
      by_contra hb
      exact hasKey_not_both h.hnew ha (by simpa using hb)
    · left; exact ⟨H'.1, by simpa using ha⟩
  · have H' := hasKey_append_false.1 (hasKey_false.2 H)
    by_cases ha : hasKey (kAt ks k) a.pts = true
    · right
      refine ⟨?_, H'.2⟩
      by_contra hb
      exact hasKey_not_both h.hold ha (by simpa using hb)
    · left; exact ⟨by simpa using ha, H'.1⟩

theorem treeCost_zero : ∀ {t t' : PTree} {s : STree}, hasKey (kAt ks k) t.pts = false →
    hasKey (kAt ks k) t'.pts = false → treeCost τ ks k t t' s = 0
  | .leaf _, .leaf _, _, h1, h2 => by simp only [treeCost]; simp_all [PTree.pts]
  | .node _ _, .node _ _, .node _ _ _ _, h1, h2 => by
      simp only [treeCost]; simp_all [PTree.pts]
  | .node _ _, .node _ _, .leaf _ _, _, _ => rfl
  | .leaf _, .node _ _, _, _, _ => rfl
  | .node _ _, .leaf _, _, _, _ => rfl

/-- Correctness, by induction on the tree. -/
theorem treeUpdate_true (hks : ks.Pairwise (· < ·)) (hk1 : 1 ≤ k) (hkN : k ≤ ks.length) :
    ∀ {told tnew : PTree} {st : STree}, THyp τ ks k told tnew st →
      KTrue τ ks tnew (treeUpdate τ ks k told tnew st) := by
  intro told
  induction told with
  | leaf l =>
    intro tnew st h
    rcases tnew with l' | ⟨a', b'⟩
    · rcases st with ⟨p, m⟩ | ⟨p, m, sa, sb⟩
      · simp only [treeUpdate]
        split_ifs with hrec
        · intro i _ _; exact ⟨rfl, rfl⟩
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrec
          have e := Phase_eq_of_noKey h.hph hrec.1 hrec.2
          rw [← e]; exact h.hst
      · exact h.hst.elim
    · exact h.hph.elim
  | node a b iha ihb =>
    intro tnew st h
    rcases tnew with l' | ⟨a', b'⟩
    · exact h.hph.elim
    · rcases st with ⟨p, m⟩ | ⟨p, m, sa, sb⟩
      · exact h.hst.elim
      · simp only [treeUpdate]
        split_ifs with hrec
        · have ha := iha h.left
          have hb := ihb h.right
          have hNP := h.nodePhase hks hk1 hkN
          have ho := cntC_gridEq hNP.hold (fun i h1 h2 => (h.hst.1 i h1 h2).1)
          have hc := cntC_gridEq hNP.hc (KTrue_phi ha)
          have hu := cntC_gridEq hNP.hu (KTrue_phi hb)
          refine ⟨fun i hi1 hiN => ⟨?_, ?_⟩, ha, hb⟩
          · rw [nodePhi_congr ho hc hu i, nodePhi_eq hNP hi1 hiN]
          · rw [nodeLam_congr ho hc hu hiN, nodeLam_eq hNP hi1 hiN]
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrec
          have e := Phase_eq_of_noKey h.hph hrec.1 hrec.2
          rw [← e]; exact h.hst

/-- Cost, by induction on the tree. -/
theorem treeCost_bound (hks : ks.Pairwise (· < ·)) (hk1 : 1 ≤ k) (hkN : k ≤ ks.length) :
    ∀ {told tnew : PTree} {st : STree}, THyp τ ks k told tnew st →
      treeCost τ ks k told tnew st ≤
        (told.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1)) := by
  have hB : 0 < 40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1) := by positivity
  intro told
  induction told with
  | leaf l =>
    intro tnew st h
    rcases tnew with l' | ⟨a', b'⟩
    · simp only [treeCost, PTree.depth]
      split_ifs <;> omega
    · exact h.hph.elim
  | node a b iha ihb =>
    intro tnew st h
    rcases tnew with l' | ⟨a', b'⟩
    · exact h.hph.elim
    · rcases st with ⟨p, m⟩ | ⟨p, m, sa, sb⟩
      · exact h.hst.elim
      · simp only [treeCost, PTree.depth]
        split_ifs with hrec
        · set B := 40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1)
          have hNP := h.nodePhase hks hk1 hkN
          have ho := cntC_gridEq hNP.hold (fun i h1 h2 => (h.hst.1 i h1 h2).1)
          have hc := cntC_gridEq hNP.hc (KTrue_phi (treeUpdate_true hks hk1 hkN h.left))
          have hu := cntC_gridEq hNP.hu (KTrue_phi (treeUpdate_true hks hk1 hkN h.right))
          have hnode : nodeCost τ (cntC p) (cntC (treeUpdate τ ks k a a' sa).phi)
              (cntC (treeUpdate τ ks k b b' sb).phi) ks.length k ≤ B := by
            rw [nodeCost_congr hkN ho hc hu]
            exact nodeCost_le hNP.hold hNP.hc hNP.hu
              (fun x y _ _ => ⟨gridC_le _ _ _ _ _, gridC_le _ _ _ _ _, gridC_le _ _ _ _ _⟩) hk1 hkN
          have hA := iha h.left
          have hBb := ihb h.right
          have e1 : (a.depth + 1) * B ≤ (max a.depth b.depth + 1) * B :=
            Nat.mul_le_mul_right _ (by omega)
          have e2 : (b.depth + 1) * B ≤ (max a.depth b.depth + 1) * B :=
            Nat.mul_le_mul_right _ (by omega)
          have e3 : (max a.depth b.depth + 1 + 1) * B = (max a.depth b.depth + 1) * B + B := by
            ring
          rw [e3]
          rcases h.one_child with ⟨z1, z2⟩ | ⟨z1, z2⟩
          · rw [treeCost_zero z1 z2]; omega
          · rw [treeCost_zero z1 z2]; omega
        · exact Nat.zero_le _

end Tree

/-- **Theorem U, correctness, whole tree.** If every node stores its true kernel before a
phase at grid index `k`, then after `treeUpdate` every node stores its true kernel. -/
theorem tree_update_correct (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·))
    {told tnew : PTree} {st : STree}
    (hold : told.pts.Pairwise (fun x y => x.1 < y.1))
    (hnew : tnew.pts.Pairwise (fun x y => x.1 < y.1))
    (hsub : ∀ p ∈ told.pts, key p ∈ ks) (hsub' : ∀ p ∈ tnew.pts, key p ∈ ks)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ ks.length)
    (hph : PTree.Phase (kAt ks k) told tnew)
    (habs : (∀ p ∈ told.pts, (key p : WithBot Key) ≠ kAt ks k) ∨
      (∀ p ∈ tnew.pts, (key p : WithBot Key) ≠ kAt ks k))
    (hst : KTrue τ ks told st) :
    KTrue τ ks tnew (treeUpdate τ ks k told tnew st) := by
  exact treeUpdate_true hks hk1 hkN ⟨hold, hnew, hsub, hsub', hph, habs, hst⟩

/-- **Theorem U, cost, whole tree.** One phase makes at most
`(depth + 1) · 40 (τ + 1) (⌊log₂(N+1)⌋ + 1)` oracle calls: only the nodes on one root-to-leaf
path are recomputed. -/
theorem tree_cost_le (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·))
    {told tnew : PTree} {st : STree}
    (hold : told.pts.Pairwise (fun x y => x.1 < y.1))
    (hnew : tnew.pts.Pairwise (fun x y => x.1 < y.1))
    (hsub : ∀ p ∈ told.pts, key p ∈ ks) (hsub' : ∀ p ∈ tnew.pts, key p ∈ ks)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ ks.length)
    (hph : PTree.Phase (kAt ks k) told tnew)
    (habs : (∀ p ∈ told.pts, (key p : WithBot Key) ≠ kAt ks k) ∨
      (∀ p ∈ tnew.pts, (key p : WithBot Key) ≠ kAt ks k))
    (hst : KTrue τ ks told st) :
    treeCost τ ks k told tnew st ≤
      (told.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1)) := by
  exact treeCost_bound hks hk1 hkN ⟨hold, hnew, hsub, hsub', hph, habs, hst⟩

/-- **Queries.** Folding the pieces of a position-ordered decomposition by F3 gives the window
of their union. -/
theorem capFold_eq (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {Ds : List (List Pt)}
    (hpos : Ds.flatten.Pairwise (fun x y => x.1 < y.1)) (hsub : ∀ p ∈ Ds.flatten, key p ∈ ks)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ks.length) :
    capFold τ ks Ds a b = gridC τ Ds.flatten ks a b := by
  induction Ds generalizing a b with
  | nil => simp [capFold, gridC, capWin, winD, lis]
  | cons D rest ih =>
    rw [List.flatten_cons] at hpos hsub ⊢
    rw [gridC_product τ hpos hks hsub hab hb]
    show capProd τ (gridC τ D ks) (capFold τ ks rest) a b = _
    unfold capProd
    congr 1
    apply Finset.sup_congr rfl
    intro m hm
    rw [ih (List.pairwise_append.1 hpos).2.1 (fun p hp => hsub p (List.mem_append_right _ hp))
      (Finset.mem_Icc.1 hm).2 hb]

/-- The full key window of the points of `A[l..r]` is the capped range LIS. -/
theorem capped_range_query (τ : ℕ) (A : Arr) (l r : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ pts A l r, key p ∈ ks) :
    gridC τ (pts A l r) ks 0 ks.length = min (rangeLis A l r) τ := by
  rw [gridC_eq, rangeLis_eq_pts, show kAt ks 0 = ⊥ by simp [kAt], winD_bot_of_le]
  intro q hq
  obtain ⟨i, _, hiN, hi⟩ := exists_kAt (hsub q hq)
  rw [hi]
  exact (kAt_le_iff hks hiN le_rfl).2 hiN

end RangeLIS
