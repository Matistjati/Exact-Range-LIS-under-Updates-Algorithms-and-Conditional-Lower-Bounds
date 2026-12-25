import RangeLIS.TTreeRealPhase

/-!
# The transposed tree over present elements: rebuilds, assignments, runs, the query

Definitions in `TTreeRealDefs.lean`; the four parts of an assignment in `TTreeRealPhase.lean`.

* `buildBy_true`: a shape with empty leaves and empty kernels, then one insert phase per element
  (in key order): the result holds exactly those elements, has no empty leaf, keeps the shape,
  stores true kernels everywhere, and costs at most `m·(depth sh + 1)·K` calls (`m` elements).
  So **a rebuild by insert phases equals a direct build of true kernels** (trust item (c) of
  AGENT_REVIEW17).
* `rebuild_inv`: a rebuild at any root path into any shape keeps the invariant `DynInv`.
* `ttDynStep_inv`: one assignment keeps `DynInv` for the new array, at most
  `(2·depth + 3)·K` calls (`K = 40(τ+1)(⌊log₂(n+1)⌋+1)`), with each phase bounded separately
  (`ttDyn_phase_cost`).
* `ttDynInit_inv`, **`ttDyn_true`** (after any interleaving of assignments and rebuilds, from the
  initial build), **`ttDyn_query`** (one count at the root is `min(LIS(A[l..r]), τ)`).
-/

namespace RangeLIS

/-! ### Helpers on arrays -/

theorem lt_of_get_some {A : Arr} {i : ℕ} {v : ℤ} (h : get A i = some v) : i < A.length := by
  by_contra hc
  simp [get, List.getElem?_eq_none (by omega : A.length ≤ i)] at h

theorem get_set_same {A : Arr} {x : ℕ} (hx : x < A.length) (o : Option ℤ) :
    get (A.set x o) x = o := by
  simp [get, hx]

theorem get_set_other (A : Arr) {x i : ℕ} (o : Option ℤ) (h : x ≠ i) :
    get (A.set x o) i = get A i := by
  simp [get, List.getElem?_set_ne h]

/-- Membership in `pts` of the whole array after `A[x] := o`. -/
theorem mem_pts_set {A : Arr} {x : ℕ} (hx : x < A.length) (o : Option ℤ) (y : Pt) :
    y ∈ pts (A.set x o) 0 ((A.set x o).length - 1) ↔
      (y ∈ pts A 0 (A.length - 1) ∧ y.1 ≠ x) ∨ o = some y.2 ∧ y.1 = x := by
  rw [List.length_set, kt_mem_pts, kt_mem_pts]
  by_cases hy : y.1 = x
  · rw [hy, get_set_same hx]; simp only [ne_eq, not_true_eq_false, and_false, and_true, false_or]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · intro h; exact ⟨Nat.zero_le _, by omega, h⟩
  · rw [get_set_other A o (Ne.symm hy)]; simp [hy]

theorem keySort_strict {P : List Pt} (hP : P.Pairwise (fun x y => x.1 < y.1)) :
    ((keySort P).map key).Pairwise (· < ·) := by
  have hn : (keySort P).Nodup :=
    (List.perm_insertionSort _ P).nodup_iff.2 (hP.imp fun h e => by subst e; exact lt_irrefl _ h)
  rw [List.pairwise_map]
  exact ((keySort_sorted P).and hn).imp fun h => lt_of_le_of_ne h.1 fun e => h.2 (key_inj e)

/-- What `DynInv` gives: distinct positions, the members of `A`, positions below `n`. -/
theorem dynInv_facts {τ : ℕ} {A : Arr} {ts : TState} (h : DynInv τ A ts) :
    (ts.1.elems.map Prod.fst).Nodup ∧ (∀ y, y ∈ ts.1.elems ↔ y ∈ pts A 0 (A.length - 1)) ∧
      ∀ y ∈ ts.1.elems, y.1 < A.length := by
  obtain ⟨-, -, he, -⟩ := h
  have hperm := List.perm_insertionSort (fun p q : Pt => key p ≤ key q) (pts A 0 (A.length - 1))
  have hmem : ∀ y, y ∈ ts.1.elems ↔ y ∈ pts A 0 (A.length - 1) := fun y => by
    rw [he]; exact hperm.mem_iff
  refine ⟨?_, hmem, fun y hy => ?_⟩
  · rw [he]; exact (hperm.map _).nodup_iff.2 (nodup_fst_of_strict (pts_pairwise _ _ _))
  · exact lt_of_get_some (kt_mem_pts.1 ((hmem y).1 hy)).2.2

/-! ### Building by insert phases -/

/-- Proof-only: the filled leaves precede the empty ones. -/
def ETree.Pre : ETree → Prop
  | .leaf _ => True
  | .node a b => a.Pre ∧ b.Pre ∧ (a.hasNone = true → b.elems = [])

theorem insT_pre (p : Pt) : ∀ t : ETree, t.Pre → t.hasNone = true →
    (insT p t).elems = t.elems ++ [p] ∧ (insT p t).Pre
  | .leaf none, _, _ => ⟨rfl, trivial⟩
  | .leaf (some _), _, h => by simp [ETree.hasNone, ETree.noneCount] at h
  | .node a b, ⟨ha, hb, hab⟩, h => by
    simp only [insT]
    split_ifs with h1 h2
    · obtain ⟨e, hp⟩ := insT_pre p a ha h1
      exact ⟨by simp [e, hab h1], hp, hb, fun _ => hab h1⟩
    · obtain ⟨e, hp⟩ := insT_pre p b hb h2
      exact ⟨by simp [e], ha, hp, fun h' => absurd h' h1⟩
    · rcases hasNone_node.1 h with h' | h' <;> simp_all

theorem emptyE_elems : ∀ sh : WTree, (emptyE sh).elems = []
  | .leaf => rfl
  | .node l r => by simp [emptyE, emptyE_elems l, emptyE_elems r]

theorem emptyE_pre : ∀ sh : WTree, (emptyE sh).Pre
  | .leaf => trivial
  | .node l r => ⟨emptyE_pre l, emptyE_pre r, fun _ => emptyE_elems r⟩

theorem emptyE_noneCount : ∀ sh : WTree, (emptyE sh).noneCount = sh.size
  | .leaf => rfl
  | .node l r => by simp [emptyE, ETree.noneCount, WTree.size, emptyE_noneCount l, emptyE_noneCount r]

theorem emptyE_shape : ∀ sh : WTree, (emptyE sh).shape = sh
  | .leaf => rfl
  | .node l r => by simp [emptyE, ETree.shape, emptyE_shape l, emptyE_shape r]

theorem empty_true (τ n : ℕ) : ∀ sh : WTree, PTrue τ n (emptyE sh) (emptyS τ n sh)
  | .leaf => leafS_true τ n none
  | .node l r => by
    refine ⟨?_, empty_true τ n l, empty_true τ n r⟩
    have e : (ETree.node (emptyE l) (emptyE r)).pos = [] := by
      simp [ETree.pos, emptyE_elems]; rfl
    rw [e]; exact fun _ _ _ => ⟨rfl, rfl⟩

/-- The accumulating fold of `buildCost`, on states. -/
theorem build_fold_fst (τ n : ℕ) : ∀ (L : List Pt) (ts : TState) (c : ℕ),
    (L.foldl (fun (acc : TState × ℕ) p =>
      (insPhase τ n p acc.1, acc.2 + insCost τ n p acc.1.1 acc.1.2)) (ts, c)).1 =
      L.foldl (fun ts p => insPhase τ n p ts) ts
  | [], _, _ => rfl
  | _ :: L, _, _ => build_fold_fst τ n L _ _

theorem build_aux (τ n : ℕ) : ∀ (L : List Pt) (t : ETree) (st : STree) (c : ℕ), t.Pre →
    PTrue τ n t st → t.noneCount = L.length → ((t.elems ++ L).map key).Pairwise (· < ·) →
    ((t.elems ++ L).map Prod.fst).Nodup → (∀ y ∈ L, y.1 < n) →
    (L.foldl (fun ts p => insPhase τ n p ts) (t, st)).1.elems = t.elems ++ L ∧
    (L.foldl (fun ts p => insPhase τ n p ts) (t, st)).1.NoEmpty ∧
    PTrue τ n (L.foldl (fun ts p => insPhase τ n p ts) (t, st)).1
      (L.foldl (fun ts p => insPhase τ n p ts) (t, st)).2 ∧
    (L.foldl (fun ts p => insPhase τ n p ts) (t, st)).1.shape = t.shape ∧
    (L.foldl (fun (acc : TState × ℕ) p =>
      (insPhase τ n p acc.1, acc.2 + insCost τ n p acc.1.1 acc.1.2)) ((t, st), c)).2 ≤
      c + L.length * ((t.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (n + 1) + 1)))
  | [], t, st, c, _, hP, hc, _, _, _ => ⟨by simp, hc, hP, rfl, by simp⟩
  | p :: L, t, st, c, hpre, hP, hc, hord, hnd, hlt => by
    simp only [List.foldl_cons]
    simp only [List.length_cons] at hc
    have hn : t.hasNone = true := hasNone_iff.2 (by omega)
    obtain ⟨e, hpre'⟩ := insT_pre p t hpre hn
    have hsub : (t.elems ++ [p]).Sublist (t.elems ++ p :: L) :=
      (List.Sublist.refl _).append ((List.nil_sublist L).cons_cons p)
    obtain ⟨hT, hC⟩ := ins_true τ (hlt p (by simp)) t st hP hn
      (by rw [e]; exact hnd.sublist (hsub.map _))
      (by unfold ETree.Ordered; rw [e]; exact ordered_of_sublist hsub hord)
    have ih := build_aux τ n L (insT p t) (insS τ n p t st) (c + insCost τ n p t st) hpre' hT
      (by have := insT_noneCount p t hn; omega)
      (by rw [e, List.append_assoc]; exact hord) (by rw [e, List.append_assoc]; exact hnd)
      (fun y hy => hlt y (by simp [hy]))
    rw [e, List.append_assoc, insT_shape, insT_depth] at ih
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨i1, i2, i3, i4, ?_⟩
    refine le_trans i5 ?_
    generalize (t.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (n + 1) + 1)) = X at hC ⊢
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- **A build by insert phases is a true build** (`buildBy_true`): from a shape with empty leaves
and empty kernels, one insert phase per element of a strictly key-sorted list `L` with distinct
positions below `n` (as many as `sh` has leaves) gives exactly `L` as elements, no empty leaf, the
shape `sh`, the true kernel at every node and leaf, and at most `|L|·(depth sh + 1)·K` calls. -/
theorem buildBy_true (τ n : ℕ) (sh : WTree) (L : List Pt) (hsz : sh.size = L.length)
    (hord : (L.map key).Pairwise (· < ·)) (hnd : (L.map Prod.fst).Nodup)
    (hlt : ∀ y ∈ L, y.1 < n) :
    (buildBy τ n sh L).1.elems = L ∧ (buildBy τ n sh L).1.NoEmpty ∧
      PTrue τ n (buildBy τ n sh L).1 (buildBy τ n sh L).2 ∧ (buildBy τ n sh L).1.shape = sh ∧
      buildCost τ n sh L ≤ L.length * ((sh.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (n + 1) + 1))) := by
  have h := build_aux τ n L (emptyE sh) (emptyS τ n sh) 0 (emptyE_pre sh) (empty_true τ n sh)
    (by rw [emptyE_noneCount, hsz]) (by rw [emptyE_elems]; exact hord)
    (by rw [emptyE_elems]; exact hnd) hlt
  rw [emptyE_elems, List.nil_append, emptyE_shape, ← depth_shape, emptyE_shape, Nat.zero_add] at h
  exact h

/-! ### Rebuilds keep the invariant -/

theorem wsize_pos : ∀ s : WTree, 1 ≤ s.size
  | .leaf => le_rfl
  | .node l r => by have := wsize_pos l; simp only [WTree.size]; omega

theorem rebuildAt_true (τ n : ℕ) : ∀ (path : List Bool) (sh : WTree) (t : ETree) (st : STree),
    PTrue τ n t st → (t.elems.map Prod.fst).Nodup → t.Ordered → (∀ y ∈ t.elems, y.1 < n) →
    (rebuildAt τ n path sh t st).1.elems = t.elems ∧
    (rebuildAt τ n path sh t st).1.noneCount ≤ t.noneCount ∧
    (t = .leaf none → (rebuildAt τ n path sh t st).1 = .leaf none) ∧
    PTrue τ n (rebuildAt τ n path sh t st).1 (rebuildAt τ n path sh t st).2
  | [], sh, t, st, hP, hnd, hord, hlt => by
    simp only [rebuildAt]
    split_ifs with hs
    · obtain ⟨e, hne, hT, -, -⟩ := buildBy_true τ n sh t.elems hs hord hnd hlt
      refine ⟨e, by unfold ETree.NoEmpty at hne; omega, fun ht => ?_, hT⟩
      subst ht; have := wsize_pos sh; simp at hs; omega
    · exact ⟨rfl, le_rfl, fun h => h, hP⟩
  | false :: _, _, .leaf _, _, hP, _, _, _ => ⟨rfl, le_rfl, fun h => h, hP⟩
  | true :: _, _, .leaf _, _, hP, _, _, _ => ⟨rfl, le_rfl, fun h => h, hP⟩
  | _ :: _, _, .node _ _, .leaf _ _, hP, _, _, _ => hP.elim
  | false :: p, sh, .node a b, .node φ μ sa sb, ⟨hK, hA, hB⟩, hnd, hord, hlt => by
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    obtain ⟨e, hc, -, hT⟩ := rebuildAt_true τ n p sh a sa hA hnd2.1 (ordered_node.1 hord).1
      (fun y hy => hlt y (by simp [hy]))
    simp only [rebuildAt, ETree.elems_node, ETree.noneCount, reduceCtorEq, false_implies,
      true_and]
    refine ⟨by rw [e], by omega, ?_, hT, hB⟩
    have e' : (ETree.node (rebuildAt τ n p sh a sa).1 b).pos = (ETree.node a b).pos := by
      simp [ETree.pos, e]
    rw [e']; exact hK
  | true :: p, sh, .node a b, .node φ μ sa sb, ⟨hK, hA, hB⟩, hnd, hord, hlt => by
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    obtain ⟨e, hc, -, hT⟩ := rebuildAt_true τ n p sh b sb hB hnd2.2.1 (ordered_node.1 hord).2.1
      (fun y hy => hlt y (by simp [hy]))
    simp only [rebuildAt, ETree.elems_node, ETree.noneCount, reduceCtorEq, false_implies,
      true_and]
    refine ⟨by rw [e], by omega, ?_, hA, hT⟩
    have e' : (ETree.node a (rebuildAt τ n p sh b sb).1).pos = (ETree.node a b).pos := by
      simp [ETree.pos, e]
    rw [e']; exact hK

/-- **A rebuild keeps the invariant** (`rebuild_inv`), at any path, into any shape. -/
theorem rebuild_inv (τ : ℕ) {A : Arr} (p : List Bool) (sh : WTree) {ts : TState}
    (h : DynInv τ A ts) : DynInv τ A (rebuildAt τ A.length p sh ts.1 ts.2) := by
  obtain ⟨hnd, -, hlt⟩ := dynInv_facts h
  obtain ⟨hord, hcl, he, hP⟩ := h
  obtain ⟨e, hc, hl, hT⟩ := rebuildAt_true τ A.length p sh ts.1 ts.2 hP hnd hord hlt
  refine ⟨?_, ?_, by rw [e, he], hT⟩
  · unfold ETree.Ordered; rw [e]; exact hord
  · rcases hcl with h0 | h0
    · exact Or.inl (hl h0)
    · right; unfold ETree.NoEmpty at h0 ⊢; omega

/-! ### One assignment -/

/-- The delete part of an assignment (`ttDynDel`): delete phase and removal. -/
theorem dynDel (τ : ℕ) {A : Arr} {x : ℕ} (hx : x < A.length) {ts : TState}
    (h : DynInv τ A ts) :
    (ttDynDel τ A x ts).1.Ordered ∧ (ttDynDel τ A x ts).1.Clean ∧
    (∀ y, y ∈ (ttDynDel τ A x ts).1.elems ↔ y ∈ ts.1.elems ∧ y.1 ≠ x) ∧
    PTrue τ A.length (ttDynDel τ A x ts).1 (ttDynDel τ A x ts).2 ∧
    (ttDynDel τ A x ts).1.depth ≤ ts.1.depth ∧ (ttDynDel τ A x ts).1.elems.Sublist ts.1.elems ∧
    (match get A x with
      | some v => delCost τ A.length (key (x, v)) x ts.1 ts.2
      | none => 0) ≤ (ts.1.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (A.length + 1) + 1)) := by
  obtain ⟨hnd, hmem, -⟩ := dynInv_facts h
  obtain ⟨hord, hcl, -, hP⟩ := h
  unfold ttDynDel
  rcases hg : get A x with _ | v
  · refine ⟨hord, hcl, fun y => ⟨fun hy => ⟨hy, fun e => ?_⟩, fun hy => hy.1⟩, hP, le_rfl,
      List.Sublist.refl _, Nat.zero_le _⟩
    have := (kt_mem_pts.1 ((hmem y).1 hy)).2.2
    rw [e, hg] at this; exact absurd this (by simp)
  · simp only
    have hq : (x, v) ∈ ts.1.elems := (hmem _).2 (kt_mem_pts.2 ⟨Nat.zero_le _, by omega, hg⟩)
    obtain ⟨hT, hC⟩ := del_true τ hx v ts.1 ts.2 hP hnd hord
    have he := delT_elems (key (x, v)) ts.1 hord
    have hne : ts.1.NoEmpty := by
      rcases hcl with h0 | h0
      · rw [h0] at hq; simp at hq
      · exact h0
    refine ⟨?_, rm_clean ?_, fun y => ?_, rm_true τ _ _ _ hT, ?_, ?_, hC⟩
    · unfold ETree.Ordered removeE delPhase; rw [rmT_elems, he]
      exact ordered_of_sublist List.filter_sublist hord
    · show (delT (key (x, v)) ts.1).noneCount ≤ 1
      have := delT_noneCount (key (x, v)) ts.1; unfold ETree.NoEmpty at hne; omega
    · simp only [removeE, delPhase]
      rw [rmT_elems, he, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hy, hk⟩; exact ⟨hy, fun e => hk (by rw [eq_of_fst_eq hnd hy hq e])⟩
      · rintro ⟨hy, hx'⟩; exact ⟨hy, fun e => hx' (by rw [key_inj e])⟩
    · simp only [removeE, delPhase]
      have := rmT_depth (delT (key (x, v)) ts.1)
      rw [delT_depth] at this; exact this
    · simp only [removeE, delPhase]
      rw [rmT_elems, he]; exact List.filter_sublist

/-- The insert part of an assignment: split and insert phase of `(x, w)` on a clean, ordered,
true state with distinct positions, none at `x`. -/
theorem dynIns (τ : ℕ) {n x : ℕ} (hx : x < n) (w : ℤ) {t : ETree} {st : STree}
    (hord : t.Ordered) (hcl : t.Clean) (hP : PTrue τ n t st) (hnd : (t.elems.map Prod.fst).Nodup)
    (hfree : ∀ y ∈ t.elems, y.1 ≠ x) :
    (insPhase τ n (x, w) (splitE τ n (key (x, w)) (t, st))).1.Ordered ∧
    (insPhase τ n (x, w) (splitE τ n (key (x, w)) (t, st))).1.NoEmpty ∧
    (∀ y, y ∈ (insPhase τ n (x, w) (splitE τ n (key (x, w)) (t, st))).1.elems ↔
      y = (x, w) ∨ y ∈ t.elems) ∧
    PTrue τ n (insPhase τ n (x, w) (splitE τ n (key (x, w)) (t, st))).1
      (insPhase τ n (x, w) (splitE τ n (key (x, w)) (t, st))).2 ∧
    insCost τ n (x, w) (splitE τ n (key (x, w)) (t, st)).1 (splitE τ n (key (x, w)) (t, st)).2 ≤
      (t.depth + 2) * (40 * (τ + 1) * (Nat.log 2 (n + 1) + 1)) := by
  rcases hcl with rfl | hne
  · simp only [insPhase, splitE, splitT, splitS, insT, insS, insCost]
    refine ⟨by simp [ETree.Ordered], rfl, fun y => by simp, leafS_true τ n _, ?_⟩
    have := one_le_K τ n
    simp only [ETree.depth]; omega
  · simp only [insPhase, splitE]
    have hsn : (splitT (key (x, w)) t).hasNone = true :=
      hasNone_iff.2 (by rw [splitT_noneCount _ t hne]; omega)
    have hperm := insT_perm (x, w) _ hsn
    rw [splitT_elems] at hperm
    have hk : ∀ q ∈ t.elems, key q ≠ key (x, w) := fun q hq e =>
      hfree q hq (by rw [key_inj e])
    have hord' := split_ins_ordered (x, w) t hne hord hk
    have hnd' : ((insT (x, w) (splitT (key (x, w)) t)).elems.map Prod.fst).Nodup := by
      refine (hperm.map _).nodup_iff.2 ?_
      rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        exact hfree y hy e, hnd⟩
    obtain ⟨hT, hC⟩ := ins_true τ hx _ _ (split_true τ n _ t st hP) hsn hnd' hord'
    refine ⟨hord', ?_, fun y => by rw [hperm.mem_iff, List.mem_cons], hT, ?_⟩
    · have := insT_noneCount (x, w) _ hsn
      rw [splitT_noneCount _ t hne] at this
      unfold ETree.NoEmpty; omega
    · refine le_trans hC (Nat.mul_le_mul_right _ ?_)
      have := splitT_depth (key (x, w)) t; omega

theorem cost_two {c₁ c₂ d d₁ K : ℕ} (h1 : c₁ ≤ (d + 1) * K) (h2 : c₂ ≤ (d₁ + 2) * K)
    (hd : d₁ ≤ d) : c₁ + c₂ ≤ (2 * d + 3) * K := by
  have h3 := Nat.mul_le_mul_right K (show d₁ + 2 ≤ d + 2 by omega)
  have e : (2 * d + 3) * K = (d + 1) * K + (d + 2) * K := by ring
  omega

/-- **One assignment keeps the invariant** (`ttDynStep_inv`), at most `(2·depth + 3)·K` calls. -/
theorem ttDynStep_inv (τ : ℕ) (A : Arr) (op : ℕ × Option ℤ) (ts : TState) (h : DynInv τ A ts) :
    DynInv τ (A.set op.1 op.2) (ttDynStep τ A op ts) ∧
      ttDynCost τ A op ts ≤ (2 * ts.1.depth + 3) * (40 * (τ + 1) * (Nat.log 2 (A.length + 1) + 1)) := by
  obtain ⟨x, y⟩ := op
  simp only [ttDynStep, ttDynCost]
  by_cases hx : x < A.length
  · simp only [hx, ite_true]
    obtain ⟨hnd, hmem, -⟩ := dynInv_facts h
    obtain ⟨d1, d2, d3, d4, d5, d7, d6⟩ := dynDel τ hx h
    have hlen : (A.set x y).length = A.length := List.length_set ..
    have hnd1 := hnd.sublist (d7.map Prod.fst)
    have hfin : ∀ t : ETree, t.Ordered →
        (∀ z, z ∈ t.elems ↔ z ∈ pts (A.set x y) 0 ((A.set x y).length - 1)) →
        t.elems = keySort (pts (A.set x y) 0 ((A.set x y).length - 1)) :=
      fun t ht hm => eq_keySort_of_mem ht (pts_pairwise _ _ _) hm
    rcases y with _ | w
    · refine ⟨⟨d1, d2, hfin _ d1 fun z => ?_, by rw [hlen]; exact d4⟩, ?_⟩
      · rw [d3, mem_pts_set hx, hmem]; simp
      · have hm := Nat.mul_le_mul_right (40 * (τ + 1) * (Nat.log 2 (A.length + 1) + 1))
          (show ts.1.depth + 1 ≤ 2 * ts.1.depth + 3 by omega)
        rcases hg : get A x with _ | v <;> simp only [hg] at d6 ⊢ <;> omega
    · obtain ⟨i1, i2, i3, i4, i5⟩ := dynIns τ hx w d1 d2 d4 hnd1 (fun z hz => ((d3 z).1 hz).2)
      refine ⟨⟨i1, Or.inr i2, hfin _ i1 fun z => ?_, by rw [hlen]; exact i4⟩, cost_two d6 i5 d5⟩
      rw [i3, d3, mem_pts_set hx, hmem]
      constructor
      · rintro (rfl | hz)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hz
      · rintro (hz | ⟨hw, hz⟩)
        · exact Or.inr hz
        · left
          obtain ⟨z1, z2⟩ := z
          simp only [Option.some.injEq] at hw hz
          rw [hz, hw]
  · simp only [hx, ite_false]
    rw [List.set_eq_of_length_le (by omega)]
    exact ⟨h, Nat.zero_le _⟩

end RangeLIS
