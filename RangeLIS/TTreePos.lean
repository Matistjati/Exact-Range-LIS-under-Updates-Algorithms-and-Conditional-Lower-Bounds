import RangeLIS.TTreeKernel
import RangeLIS.NodeCost
import RangeLIS.NodeTree

/-!
# Theorem U on the transposed tree's own kernels: positions, any element sets, no universe

Added 2026-11-11 after AGENT_REVIEW17 D1, NEEDS REVIEW (delta). No new statement-level definition.

AGENT_REVIEW17 D1: the run of `TTreeRun.lean` pre-allocates every key of the run as a leaf of `B`
and stores kernels on R4's grid `ksB` of (position, −slot) keys, so its logs carry the run length.
This file proves the node step of the REAL structure at the level where it needs no universe:

* `posC_product` (F3 for a key split, on positions): for a node whose elements `D` are split by
  key into `c` (all keys below) and `u`, the τ-capped position matrix is the capped (max,+)
  product `posC D (a, b] = min(τ, max_{a ≤ m ≤ b} posC c (a, m] + posC u (m, b])`. Any element
  sets: no universe, no slots, no tree.
* `tt_pos_nodePhase`: a phase at position `x` (the node's elements before, `D`, and after, `D'`,
  agree off position `x`, and one of them has nothing at `x`; `D'` split by key into `c'`, `u'`)
  is R4's `NodePhase` at grid index `x + 1` on the FIXED position grid `0..n` (PROOF.md §1's
  coordinates `−1..n−1`).
* `tt_pos_node_update` (**the node step**): R4's node procedure (`nodePhi`, `nodeLam`), fed the
  old node's stored deaths and the children's new stored deaths by counting (`cntC`), returns the
  new node's true position kernel, at most `40 (τ + 1) (⌊log₂(n+1)⌋ + 1)` oracle calls: the log is
  in `n`, whatever the run length.

So every node of a transposed tree of ANY shape whose nodes are key intervals of the CURRENT
elements (leaves split and removed online) is updated correctly by Theorem U on position
kernels, per node, with logs in `n`. **Not in this file** (the remaining gap of D1, since closed for
correctness and counts by `ttDyn_true`, `ttDyn_query`, `ttDyn_cost_wb` in `TTreeReal*.lean`): a tree-level run
over such a dynamic leaf set (the bookkeeping that every node on the two root paths sees one
phase and every other node is unchanged, `treeUpdate_true`'s induction redone for `posC` and a
changing leaf set), hence no `tt_end_to_end_online` and no per-assignment count with
`log_{3/2} G` depth. See `HANDOFF_ttree.md`, "Answers to AGENT_REVIEW17", D1.
-/

namespace RangeLIS

/-- The LIS of a sequence of positions restricted to the window `a .. b−1` (proof-only). -/
def vlis (L : List ℤ) (a b : ℕ) : ℕ := lis (L.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < b)))

/-- `posC` through the positions in key order. -/
theorem posC_eq_vlis (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (a b : ℕ) :
    posC τ D a b = min (vlis ((keySort D).map (fun q => (q.1 : ℤ))) a b) τ := by
  unfold posC vlis
  rw [← lis_keySort_filter hD, List.filter_map]
  congr 3
  exact List.filter_congr fun q _ => by simp [inPos]

/-- One side of F3 on sequences: concatenating chains of `L₁` in `[a, m)` and `L₂` in `[m, b)`. -/
theorem vlis_glue (L₁ L₂ : List ℤ) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    vlis L₁ a m + vlis L₂ m b ≤ vlis (L₁ ++ L₂) a b := by
  unfold vlis
  obtain ⟨s₁, hs₁, hi₁, hl₁⟩ := exists_lis (L₁.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < m)))
  obtain ⟨s₂, hs₂, hi₂, hl₂⟩ := exists_lis (L₂.filter (fun p => decide ((m : ℤ) ≤ p ∧ p < b)))
  have w₁ : ∀ x ∈ s₁, (a : ℤ) ≤ x ∧ x < m := fun x hx => by
    simpa using List.of_mem_filter (hs₁.subset hx)
  have w₂ : ∀ x ∈ s₂, (m : ℤ) ≤ x ∧ x < b := fun x hx => by
    simpa using List.of_mem_filter (hs₂.subset hx)
  have hsub : (s₁ ++ s₂).Sublist ((L₁ ++ L₂).filter (fun p => decide ((a : ℤ) ≤ p ∧ p < b))) := by
    rw [List.filter_append]
    refine List.Sublist.append (hs₁.trans (filter_sublist_of_imp L₁ fun p hp => ?_))
      (hs₂.trans (filter_sublist_of_imp L₂ fun p hp => ?_))
    · simp only [decide_eq_true_eq] at hp ⊢; omega
    · simp only [decide_eq_true_eq] at hp ⊢; omega
  have hinc : (s₁ ++ s₂).Pairwise (· < ·) := List.pairwise_append.2
    ⟨hi₁, hi₂, fun x hx y hy => lt_of_lt_of_le (w₁ x hx).2 (w₂ y hy).1⟩
  have := le_lis hsub hinc
  rw [List.length_append, hl₁, hl₂] at this
  exact this

/-- The other side of F3 on sequences: a chain of `L₁ ++ L₂` splits at some `m`. -/
theorem vlis_split (L₁ L₂ : List ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ vlis (L₁ ++ L₂) a b ≤ vlis L₁ a m + vlis L₂ m b := by
  unfold vlis
  obtain ⟨s, hs, hinc, hl⟩ := exists_lis ((L₁ ++ L₂).filter (fun p => decide ((a : ℤ) ≤ p ∧ p < b)))
  rw [List.filter_append] at hs
  obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.1 hs
  have w : ∀ x ∈ s₁ ++ s₂, (a : ℤ) ≤ x ∧ x < b := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · simpa using List.of_mem_filter (hs₁.subset hx)
    · simpa using List.of_mem_filter (hs₂.subset hx)
  set M := s₁.foldr max ((a : ℤ) - 1) with hM
  have hMa : (a : ℤ) - 1 ≤ M := by
    rcases foldr_max_mem_or s₁ ((a : ℤ) - 1) with h | h
    · rw [hM, h]
    · have := (w M (List.mem_append_left _ h)).1; omega
  have hMb : M < b := by
    rcases foldr_max_mem_or s₁ ((a : ℤ) - 1) with h | h
    · rw [hM, h]; omega
    · exact (w M (List.mem_append_left _ h)).2
  have hcross := (List.pairwise_append.1 hinc).2.2
  have hy : ∀ y ∈ s₂, M < y := fun y hy => by
    rcases foldr_max_mem_or s₁ ((a : ℤ) - 1) with h | h
    · rw [hM, h]; have := (w y (List.mem_append_right _ hy)).1; omega
    · exact hcross M h y hy
  refine ⟨(M + 1).toNat, by omega, by omega, ?_⟩
  have hm : (((M + 1).toNat : ℕ) : ℤ) = M + 1 := Int.toNat_of_nonneg (by omega)
  have h₁ :
      s₁.length ≤ lis (L₁.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < ((M + 1).toNat : ℕ)))) := by
    refine le_lis ?_ (List.pairwise_append.1 hinc).1
    have e : s₁ = s₁.filter (fun p => decide ((a : ℤ) ≤ p ∧ p < ((M + 1).toNat : ℕ))) := by
      refine (List.filter_eq_self.2 fun x hx => ?_).symm
      have := le_foldr_max_int (lo := (a : ℤ) - 1) hx
      simp only [decide_eq_true_eq, hm]
      exact ⟨(w x (List.mem_append_left _ hx)).1, by omega⟩
    rw [e]; exact (hs₁.trans List.filter_sublist).filter _
  have h₂ :
      s₂.length ≤ lis (L₂.filter (fun p => decide ((((M + 1).toNat : ℕ) : ℤ) ≤ p ∧ p < b))) := by
    refine le_lis ?_ (List.pairwise_append.1 hinc).2.1
    have e : s₂ = s₂.filter (fun p => decide ((((M + 1).toNat : ℕ) : ℤ) ≤ p ∧ p < b)) := by
      refine (List.filter_eq_self.2 fun y hy' => ?_).symm
      simp only [decide_eq_true_eq, hm]
      exact ⟨by have := hy y hy'; omega, (w y (List.mem_append_right _ hy')).2⟩
    rw [e]; exact (hs₂.trans List.filter_sublist).filter _
  rw [← hl, List.length_append]
  omega

/-- **F3 for a key split, on positions** (`posC_product`): `D`'s elements are those of `c` and
`u`, every key of `c` below every key of `u`; then
`posC D (a, b] = min(τ, max_{a ≤ m ≤ b} posC c (a, m] + posC u (m, b])`. -/
theorem posC_product (τ : ℕ) {c u D : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q) (hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u)
    {a b : ℕ} (hab : a ≤ b) :
    posC τ D a b = min ((Finset.Icc a b).sup (fun m => posC τ c a m + posC τ u m b)) τ := by
  have nd : ∀ {L : List Pt}, L.Pairwise (fun x y => x.1 < y.1) → L.Nodup :=
    fun h => h.imp fun h e => by subst e; exact lt_irrefl _ h
  have hsort : keySort D = keySort c ++ keySort u := by
    have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
      ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
    refine List.Perm.eq_of_pairwise' (keySort_sorted D) (List.pairwise_append.2
      ⟨keySort_sorted c, keySort_sorted u, fun p hp q hq => le_of_lt (hcu p
        ((List.perm_insertionSort _ c).subset hp) q ((List.perm_insertionSort _ u).subset hq))⟩) ?_
    refine (List.perm_insertionSort _ D).trans (List.Perm.trans ?_
      ((List.perm_insertionSort _ c).append (List.perm_insertionSort _ u)).symm)
    have hcu' : (c ++ u).Nodup := List.nodup_append.2 ⟨nd hc, nd hu, fun p hp q hq e => by
      subst e; exact lt_irrefl _ (hcu p hp p hq)⟩
    exact (List.perm_ext_iff_of_nodup (nd hD) hcu').2 fun x => by rw [hmem, List.mem_append]
  simp only [posC_eq_vlis τ hD, posC_eq_vlis τ hc, posC_eq_vlis τ hu, hsort, List.map_append]
  set L₁ := (keySort c).map (fun q => (q.1 : ℤ))
  set L₂ := (keySort u).map (fun q => (q.1 : ℤ))
  apply le_antisymm
  · obtain ⟨m, ham, hmb, hle⟩ := vlis_split L₁ L₂ hab
    have hin : min (vlis L₁ a m) τ + min (vlis L₂ m b) τ ≤
        (Finset.Icc a b).sup (fun m => min (vlis L₁ a m) τ + min (vlis L₂ m b) τ) :=
      Finset.le_sup (f := fun m => min (vlis L₁ a m) τ + min (vlis L₂ m b) τ)
        (Finset.mem_Icc.2 ⟨ham, hmb⟩)
    omega
  · refine min_le_min ?_ le_rfl
    refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have := vlis_glue L₁ L₂ hm.1 hm.2
    omega

/-- Windows that do not contain position `x` see only the elements off `x`. -/
theorem filter_inPos_off (E : List Pt) {a b x : ℕ} (h : b ≤ x ∨ x < a) :
    E.filter (inPos a b) = (E.filter (fun p => decide (p.1 ≠ x))).filter (inPos a b) := by
  rw [List.filter_filter]
  exact List.filter_congr fun q _ => by
    unfold inPos
    by_cases h1 : a ≤ q.1 ∧ q.1 < b
    · have : q.1 ≠ x := by omega
      simp [h1, this]
    · simp [h1]

/-- **A phase of the transposed tree at one node is R4's `NodePhase`** on the position grid
`0..n` at grid index `x + 1` (`tt_pos_nodePhase`): `D`, `D'` the node's elements before and after
(position-sorted), equal off position `x`, one of them empty at `x`; `D'` split by key into `c'`
(all keys below) and `u'`. No universe, no slots, any element sets. -/
theorem tt_pos_nodePhase (τ : ℕ) {n x : ℕ} (hx : x < n) {D D' c' u' : List Pt}
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hD' : D'.Pairwise (fun x y => x.1 < y.1))
    (hc' : c'.Pairwise (fun x y => x.1 < y.1)) (hu' : u'.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c', ∀ q ∈ u', key p < key q) (hmem : ∀ y, y ∈ D' ↔ y ∈ c' ∨ y ∈ u')
    (hoff : D.filter (fun p => decide (p.1 ≠ x)) = D'.filter (fun p => decide (p.1 ≠ x)))
    (habs : (∀ p ∈ D, p.1 ≠ x) ∨ (∀ p ∈ D', p.1 ≠ x)) :
    NodePhase τ n (x + 1) (posC τ D) (posC τ D') (posC τ c') (posC τ u') := by
  have hgap : ∀ {E : List Pt}, (∀ p ∈ E, p.1 ≠ x) → ∀ a, a < x + 1 →
      posC τ E a (x + 1) = posC τ E a (x + 1 - 1) := fun {E} hE a _ => by
    unfold posC
    congr 3
    refine List.filter_congr fun q hq => ?_
    have := hE q hq
    simp only [inPos, Nat.add_sub_cancel, decide_eq_decide]
    omega
  refine ⟨posC_kwin τ hD n, posC_kwin τ hD' n, posC_kwin τ hc' n, posC_kwin τ hu' n, by omega,
    by omega, fun a b hab _ => posC_product τ hc' hu' hD' hcu hmem hab,
    fun a b _ _ hout => ?_, ?_⟩
  · unfold posC
    rw [filter_inPos_off D (by omega : b ≤ x ∨ x < a),
      filter_inPos_off D' (by omega : b ≤ x ∨ x < a), hoff]
  · rcases habs with h | h
    · exact Or.inl (hgap h)
    · exact Or.inr (hgap h)

/-- **The node step of the real structure** (`tt_pos_node_update`): R4's node procedure, fed the
node's old stored deaths and its children's new stored deaths (each true for its element set on
the position grid), read by counting (`cntC`), returns the new node's true position kernel
(every row `φ` and column `λ`), at most `40 (τ + 1) (⌊log₂(n+1)⌋ + 1)` oracle calls. -/
theorem tt_pos_node_update (τ : ℕ) {n x : ℕ} (hx : x < n) {D D' c' u' : List Pt}
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hD' : D'.Pairwise (fun x y => x.1 < y.1))
    (hc' : c'.Pairwise (fun x y => x.1 < y.1)) (hu' : u'.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c', ∀ q ∈ u', key p < key q) (hmem : ∀ y, y ∈ D' ↔ y ∈ c' ∨ y ∈ u')
    (hoff : D.filter (fun p => decide (p.1 ≠ x)) = D'.filter (fun p => decide (p.1 ≠ x)))
    (habs : (∀ p ∈ D, p.1 ≠ x) ∨ (∀ p ∈ D', p.1 ≠ x))
    {φo φc φu : ℕ → ℕ} (ho : ∀ i, 1 ≤ i → i ≤ n → φo i = kPhi (posC τ D) n i)
    (hcφ : ∀ i, 1 ≤ i → i ≤ n → φc i = kPhi (posC τ c') n i)
    (huφ : ∀ i, 1 ≤ i → i ≤ n → φu i = kPhi (posC τ u') n i) :
    (∀ s, 1 ≤ s → s ≤ n →
      nodePhi τ (cntC φo) (cntC φc) (cntC φu) n (x + 1) s = kPhi (posC τ D') n s) ∧
    (∀ r, 1 ≤ r → r ≤ n →
      nodeLam τ (cntC φo) (cntC φc) (cntC φu) n (x + 1) r = kLam (posC τ D') r) ∧
    nodeCost τ (cntC φo) (cntC φc) (cntC φu) n (x + 1) ≤
      40 * (τ + 1) * (Nat.log 2 (n + 1) + 1) := by
  have hP := tt_pos_nodePhase τ hx hD hD' hc' hu' hcu hmem hoff habs
  have go := cntC_gridEq (posC_kwin τ hD n) ho
  have gc := cntC_gridEq (posC_kwin τ hc' n) hcφ
  have gu := cntC_gridEq (posC_kwin τ hu' n) huφ
  refine ⟨fun s h1 h2 => ?_, fun r h1 h2 => ?_, ?_⟩
  · rw [nodePhi_congr go gc gu]; exact nodePhi_eq hP h1 h2
  · rw [nodeLam_congr go gc gu h2]; exact nodeLam_eq hP h1 h2
  · rw [nodeCost_congr (by omega) go gc gu]
    exact nodeCost_le (posC_kwin τ hD n) (posC_kwin τ hc' n) (posC_kwin τ hu' n)
      (fun a b _ _ => ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩) (by omega) (by omega)

end RangeLIS
