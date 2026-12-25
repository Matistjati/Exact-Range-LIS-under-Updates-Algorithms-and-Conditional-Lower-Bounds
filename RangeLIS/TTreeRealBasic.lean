import RangeLIS.TTreeRealDefs

/-!
# The transposed tree over present elements: basic facts and the node step

Proof-only (no statement of the registry). Definitions in `TTreeRealDefs.lean`.

* lists: `posSort` is a position-sorted permutation (`posSort_strict`, `mem_posSort`); a strictly
  key-sorted list with the members of `pts` is `keySort` of it (`eq_keySort_of_mem`);
* trees: `ordered_node`, `hasKey_iff`, `hasNone_iff`, `PTrue_phi`, `leafS_true`;
* `node_step`: **one node of a phase**, from `tt_pos_node_update` (TTreePos.lean): if the node's
  old elements `D` and new elements (its new children's) agree off position `x` and one side has
  nothing at `x`, the node procedure fed the old stored `φ` (true for `D`) and the children's new
  stored kernels (true) stores the new true kernel, at most `40(τ+1)(⌊log₂(n+1)⌋+1)` calls.
-/

namespace RangeLIS

/-! ### Lists -/

theorem posSort_perm (D : List Pt) : (posSort D).Perm D := List.perm_insertionSort _ D

theorem mem_posSort {D : List Pt} {y : Pt} : y ∈ posSort D ↔ y ∈ D := (posSort_perm D).mem_iff

theorem posSort_strict {D : List Pt} (h : (D.map Prod.fst).Nodup) :
    (posSort D).Pairwise (fun x y => x.1 < y.1) := by
  have : Std.Total (fun p q : Pt => p.1 ≤ q.1) := ⟨fun p q => le_total _ _⟩
  have : IsTrans Pt (fun p q : Pt => p.1 ≤ q.1) := ⟨fun _ _ _ => le_trans⟩
  have hs : (posSort D).Pairwise (fun p q : Pt => p.1 ≤ q.1) := List.pairwise_insertionSort _ D
  have hn : ((posSort D).map Prod.fst).Nodup := ((posSort_perm D).map _).nodup_iff.2 h
  unfold List.Nodup at hn
  rw [List.pairwise_map] at hn
  exact (hs.and hn).imp fun h => lt_of_le_of_ne h.1 h.2

/-- A position-strict list has distinct positions. -/
theorem nodup_fst_of_strict {D : List Pt} (h : D.Pairwise (fun x y => x.1 < y.1)) :
    (D.map Prod.fst).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp fun h => ne_of_lt h

/-- Two elements of a list with distinct positions and the same position are equal. -/
theorem eq_of_fst_eq {D : List Pt} (h : (D.map Prod.fst).Nodup) {y z : Pt} (hy : y ∈ D)
    (hz : z ∈ D) (e : y.1 = z.1) : y = z :=
  List.inj_on_of_nodup_map h hy hz e

/-- A strictly key-sorted list with the members of a position-strict list `P` is `keySort P`. -/
theorem eq_keySort_of_mem {L P : List Pt} (hL : (L.map key).Pairwise (· < ·))
    (hP : P.Pairwise (fun x y => x.1 < y.1)) (hmem : ∀ y, y ∈ L ↔ y ∈ P) : L = keySort P := by
  have nd : ∀ {M : List Pt}, M.Pairwise (fun x y => x.1 < y.1) → M.Nodup :=
    fun h => h.imp fun h e => by subst e; exact lt_irrefl _ h
  have hL' : L.Pairwise (fun p q => key p < key q) := List.pairwise_map.1 hL
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  refine List.Perm.eq_of_pairwise' (hL'.imp le_of_lt) (keySort_sorted P) ?_
  have hLn : L.Nodup := hL'.imp fun h e => by subst e; exact lt_irrefl _ h
  have hKn : (keySort P).Nodup := (List.perm_insertionSort _ P).nodup_iff.2 (nd hP)
  exact (List.perm_ext_iff_of_nodup hLn hKn).2 fun y => by
    rw [hmem]; exact (List.perm_insertionSort _ P).mem_iff.symm

/-! ### Trees -/

@[simp] theorem ETree.elems_leaf (o : Option Pt) : (ETree.leaf o).elems = o.toList := rfl

@[simp] theorem ETree.elems_node (a b : ETree) : (ETree.node a b).elems = a.elems ++ b.elems := rfl

theorem ordered_node {a b : ETree} : (ETree.node a b).Ordered ↔
    a.Ordered ∧ b.Ordered ∧ ∀ p ∈ a.elems, ∀ q ∈ b.elems, key p < key q := by
  simp only [ETree.Ordered, ETree.elems, List.map_append, List.pairwise_append, List.mem_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun p hp q hq => h3 _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact h3 p hp q hq

theorem ordered_of_sublist {L L' : List Pt} (h : L'.Sublist L) (hL : (L.map key).Pairwise (· < ·)) :
    (L'.map key).Pairwise (· < ·) :=
  hL.sublist (h.map _)

theorem hasKey_iff {κ : Key} {t : ETree} : t.hasKey κ = true ↔ ∃ p ∈ t.elems, key p = κ := by
  simp [ETree.hasKey, List.any_eq_true]

theorem hasNone_iff {t : ETree} : t.hasNone = true ↔ 0 < t.noneCount := by
  simp [ETree.hasNone]

theorem hasNone_false {t : ETree} : t.hasNone = false ↔ t.noneCount = 0 := by
  simp [ETree.hasNone]

/-- Leaves and elements: `noneCount + |elems| = size`. -/
theorem noneCount_add_length : ∀ t : ETree, t.noneCount + t.elems.length = t.shape.size
  | .leaf none => rfl
  | .leaf (some _) => rfl
  | .node a b => by
    have := noneCount_add_length a
    have := noneCount_add_length b
    simp only [ETree.noneCount, ETree.elems, List.length_append, ETree.shape, WTree.size]
    omega

theorem depth_shape : ∀ t : ETree, t.shape.depth = t.depth
  | .leaf _ => rfl
  | .node a b => by simp [ETree.shape, ETree.depth, WTree.depth, depth_shape a, depth_shape b]

theorem PTrue_phi {τ n : ℕ} : ∀ {t : ETree} {s : STree}, PTrue τ n t s →
    ∀ i, 1 ≤ i → i ≤ n → s.phi i = kPhi (posC τ t.pos) n i
  | .leaf _, .leaf _ _, h, i, h1, h2 => (h i h1 h2).1
  | .node _ _, .node _ _ _ _, h, i, h1, h2 => (h.1 i h1 h2).1
  | .leaf _, .node _ _ _ _, h, _, _, _ => h.elim
  | .node _ _, .leaf _ _, h, _, _, _ => h.elim

theorem posSort_toList (o : Option Pt) : posSort o.toList = o.toList := by
  cases o <;> rfl

theorem leafS_true (τ n : ℕ) (o : Option Pt) : PTrue τ n (.leaf o) (leafS τ n o) := by
  simp [PTrue, leafS, KerOK, ETree.pos, posSort_toList]

/-- The cost bound of one node, `K = 40(τ+1)(⌊log₂(n+1)⌋+1)`, is at least 1. -/
theorem one_le_K (τ n : ℕ) : 1 ≤ 40 * (τ + 1) * (Nat.log 2 (n + 1) + 1) := by
  have : 1 ≤ (τ + 1) * (Nat.log 2 (n + 1) + 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-! ### The node step -/

/-- **One node of a phase at position `x`.** -/
theorem node_step (τ : ℕ) {n x : ℕ} (hx : x < n) {D : List Pt} {a' b' : ETree} {φ μ : ℕ → ℕ}
    {sa sb : STree} (hD : (D.map Prod.fst).Nodup)
    (hnd : ((a'.elems ++ b'.elems).map Prod.fst).Nodup) (hord : (ETree.node a' b').Ordered)
    (hoff : ∀ y : Pt, y.1 ≠ x → (y ∈ D ↔ y ∈ a'.elems ++ b'.elems))
    (habs : (∀ y ∈ D, y.1 ≠ x) ∨ (∀ y ∈ a'.elems ++ b'.elems, y.1 ≠ x))
    (hold : KerOK τ n (posSort D) φ μ) (ha : PTrue τ n a' sa) (hb : PTrue τ n b' sb) :
    PTrue τ n (.node a' b') (nodeUpd τ n x φ sa sb) ∧
      nodeUpdCost τ n x φ sa sb ≤ 40 * (τ + 1) * (Nat.log 2 (n + 1) + 1) := by
  have hcu := (ordered_node.1 hord).2.2
  have hnd' := hnd
  rw [List.map_append, List.nodup_append] at hnd'
  have hD' := posSort_strict hD
  have hN' := posSort_strict hnd
  obtain ⟨h1, h2, h3⟩ := tt_pos_node_update τ hx (D := posSort D)
    (D' := posSort (a'.elems ++ b'.elems)) (c' := a'.pos) (u' := b'.pos) hD' hN'
    (posSort_strict hnd'.1) (posSort_strict hnd'.2.1)
    (fun p hp q hq => hcu p (mem_posSort.1 hp) q (mem_posSort.1 hq))
    (fun y => by simp only [mem_posSort, ETree.pos, List.mem_append])
    (pos_eq_of_mem_iff (hD'.filter _) (hN'.filter _) fun y => by
      simp only [List.mem_filter, mem_posSort, decide_eq_true_eq]
      constructor
      · rintro ⟨hy, hne⟩; exact ⟨(hoff y hne).1 hy, hne⟩
      · rintro ⟨hy, hne⟩; exact ⟨(hoff y hne).2 hy, hne⟩)
    (habs.imp (fun h p hp => h p (mem_posSort.1 hp)) (fun h p hp => h p (mem_posSort.1 hp)))
    (fun i hi1 hi2 => (hold i hi1 hi2).1) (PTrue_phi ha) (PTrue_phi hb)
  refine ⟨?_, h3⟩
  simp only [nodeUpd, PTrue]
  exact ⟨fun i hi1 hi2 => ⟨h1 i hi1 hi2, h2 i hi1 hi2⟩, ha, hb⟩

end RangeLIS
