import RangeLIS.TTreeRealBasic

/-!
# The transposed tree over present elements: the four parts of an assignment

Definitions in `TTreeRealDefs.lean`. Each part keeps every node true (`PTrue`):

* `del_true` (**delete phase**): the leaf of the element `(x, v)` becomes empty and every node of
  its root path is recomputed by `node_step`; at most `(depth + 1)·K` calls,
  `K = 40(τ+1)(⌊log₂(n+1)⌋+1)`. `delT_elems`: the elements lose exactly that key.
* `rm_true` (**removal**): replacing the empty leaf's parent by its sibling changes no element set,
  hence no kernel. `rmT_elems`, `rm_clean` (one empty leaf removed: clean again).
* `split_true` (**split**): the new node copies the leaf's kernel, which is true because its
  element set is the leaf's. `splitT_elems`, `splitT_noneCount` (exactly one empty leaf).
* `ins_true` (**insert phase**): the leftmost empty leaf gets `p` and every node of its path is
  recomputed by `node_step`; at most `(depth + 1)·K` calls. `insT_perm`.
* `split_ins_ordered`: split then insert keeps the keys strictly increasing.
-/

namespace RangeLIS

/-! ### Delete phase -/

theorem delT_elems (κ : Key) :
    ∀ t : ETree, t.Ordered → (delT κ t).elems = t.elems.filter (fun p => decide (key p ≠ κ))
  | .leaf none, _ => rfl
  | .leaf (some q), _ => by by_cases h : key q = κ <;> simp [delT, h]
  | .node a b, h => by
    obtain ⟨ha, hb, hab⟩ := ordered_node.1 h
    simp only [delT]
    split_ifs with h1 h2
    · obtain ⟨q, hq, rfl⟩ := hasKey_iff.1 h1
      rw [ETree.elems_node, ETree.elems_node, List.filter_append, delT_elems _ a ha]
      congr 1
      exact (List.filter_eq_self.2 fun y hy => by simp [(hab q hq y hy).ne']).symm
    · obtain ⟨q, hq, rfl⟩ := hasKey_iff.1 h2
      have h1' : ∀ y ∈ a.elems, key y ≠ key q := by simpa [ETree.hasKey] using h1
      rw [ETree.elems_node, ETree.elems_node, List.filter_append, delT_elems _ b hb]
      congr 1
      exact (List.filter_eq_self.2 fun y hy => by simp [h1' y hy]).symm
    · have h1' : ∀ y ∈ a.elems, key y ≠ κ := by simpa [ETree.hasKey] using h1
      have h2' : ∀ y ∈ b.elems, key y ≠ κ := by simpa [ETree.hasKey] using h2
      rw [ETree.elems_node, List.filter_append, List.filter_eq_self.2 fun y hy => by simp [h1' y hy],
        List.filter_eq_self.2 fun y hy => by simp [h2' y hy]]

theorem delT_depth (κ : Key) : ∀ t : ETree, (delT κ t).depth = t.depth
  | .leaf none => rfl
  | .leaf (some q) => by by_cases h : key q = κ <;> simp [delT, h, ETree.depth]
  | .node a b => by
    simp only [delT]
    split_ifs <;> simp [ETree.depth, delT_depth κ a, delT_depth κ b]

theorem delT_noneCount (κ : Key) : ∀ t : ETree, (delT κ t).noneCount ≤ t.noneCount + 1
  | .leaf none => by simp [delT, ETree.noneCount]
  | .leaf (some q) => by by_cases h : key q = κ <;> simp [delT, h, ETree.noneCount]
  | .node a b => by
    have := delT_noneCount κ a
    have := delT_noneCount κ b
    simp only [delT]
    split_ifs <;> simp only [ETree.noneCount] <;> omega

/-- `(m + 1 + 1)·K` splits off one `K`. -/
theorem succ_mul_split (m K : ℕ) : (m + 1 + 1) * K = (m + 1) * K + K := by ring

/-- The cost of a path: the child's path plus one node. -/
theorem cost_step {c₁ c₂ d₁ d K : ℕ} (h1 : c₁ ≤ (d₁ + 1) * K) (h2 : c₂ ≤ K) (hd : d₁ ≤ d) :
    c₁ + c₂ ≤ (d + 1 + 1) * K := by
  have := Nat.mul_le_mul_right K (show d₁ + 1 ≤ d + 1 by omega)
  rw [succ_mul_split]; omega

/-- **The delete phase keeps every node true** (`del_true`). -/
theorem del_true (τ : ℕ) {n x : ℕ} (hx : x < n) (v : ℤ) :
    ∀ (t : ETree) (st : STree), PTrue τ n t st → (t.elems.map Prod.fst).Nodup → t.Ordered →
      PTrue τ n (delT (key (x, v)) t) (delS τ n (key (x, v)) x t st) ∧
        delCost τ n (key (x, v)) x t st ≤
          (t.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (n + 1) + 1))
  | .leaf none, st, h, _, _ => by
    refine ⟨?_, by simp [delCost]⟩
    simpa [delT, delS] using h
  | .leaf (some q), st, h, _, _ => by
    by_cases hq : key q = key (x, v)
    · simp only [delT, delS, delCost, hq, ite_true, ETree.depth]
      exact ⟨leafS_true τ n none, by have := one_le_K τ n; omega⟩
    · simp only [delT, delS, delCost, hq, ite_false]
      exact ⟨h, Nat.zero_le _⟩
  | .node a b, .leaf _ _, h, _, _ => h.elim
  | .node a b, .node φ μ sa sb, h, hnd, hord => by
    obtain ⟨hK, hA, hB⟩ := h
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    obtain ⟨ha, hb, hab⟩ := ordered_node.1 hord
    have hxv : ∀ y : Pt, key y = key (x, v) → y.1 = x := fun y e => by rw [key_inj e]
    simp only [delT, delS, delCost, ETree.depth]
    split_ifs with h1 h2
    · obtain ⟨q, hq, hqk⟩ := hasKey_iff.1 h1
      obtain ⟨hT, hC⟩ := del_true τ hx v a sa hA hnd2.1 ha
      have hsub : ((delT (key (x, v)) a).elems ++ b.elems).Sublist (a.elems ++ b.elems) := by
        rw [delT_elems _ a ha]; exact List.filter_sublist.append (List.Sublist.refl _)
      obtain ⟨hP, hc⟩ := node_step τ hx (D := a.elems ++ b.elems) (by simpa using hnd)
        ((by simpa using hnd : ((a.elems ++ b.elems).map Prod.fst).Nodup).sublist (hsub.map _))
        (ordered_of_sublist hsub hord)
        (fun y hy => by
          have : key y ≠ key (x, v) := fun e => hy (hxv y e)
          rw [delT_elems _ a ha]; simp [this])
        (Or.inr fun y hy e => by
          have hy' := hsub.subset hy
          have hyq : y = q := eq_of_fst_eq (by simpa using hnd) hy'
            (List.mem_append_left _ hq) (by rw [e, hxv q hqk])
          subst hyq
          rw [delT_elems _ a ha, List.mem_append, List.mem_filter] at hy
          rcases hy with hy | hy
          · simp [hqk] at hy
          · exact lt_irrefl _ (hab y hq y hy))
        hK hT hB
      exact ⟨hP, cost_step hC hc (by omega)⟩
    · obtain ⟨q, hq, hqk⟩ := hasKey_iff.1 h2
      have h1' : ∀ y ∈ a.elems, key y ≠ key (x, v) := by simpa [ETree.hasKey] using h1
      obtain ⟨hT, hC⟩ := del_true τ hx v b sb hB hnd2.2.1 hb
      have hsub : (a.elems ++ (delT (key (x, v)) b).elems).Sublist (a.elems ++ b.elems) := by
        rw [delT_elems _ b hb]; exact (List.Sublist.refl _).append List.filter_sublist
      obtain ⟨hP, hc⟩ := node_step τ hx (D := a.elems ++ b.elems) (by simpa using hnd)
        ((by simpa using hnd : ((a.elems ++ b.elems).map Prod.fst).Nodup).sublist (hsub.map _))
        (ordered_of_sublist hsub hord)
        (fun y hy => by
          have : key y ≠ key (x, v) := fun e => hy (hxv y e)
          rw [delT_elems _ b hb]; simp [this])
        (Or.inr fun y hy e => by
          have hy' := hsub.subset hy
          have hyq : y = q := eq_of_fst_eq (by simpa using hnd) hy'
            (List.mem_append_right _ hq) (by rw [e, hxv q hqk])
          subst hyq
          rw [delT_elems _ b hb, List.mem_append, List.mem_filter] at hy
          rcases hy with hy | hy
          · exact h1' y hy hqk
          · simp [hqk] at hy)
        hK hA hT
      exact ⟨hP, cost_step hC hc (by omega)⟩
    · exact ⟨⟨hK, hA, hB⟩, Nat.zero_le _⟩

/-! ### Removal -/

theorem rmT_elems : ∀ t : ETree, (rmT t).elems = t.elems
  | .leaf _ => rfl
  | .node a b => by
    simp only [rmT]
    split_ifs with h1 h2 h3
    · subst h1; simp
    · subst h2; simp
    · simp [rmT_elems a]
    · simp [rmT_elems b]

theorem rm_true (τ n : ℕ) : ∀ (t : ETree) (st : STree), PTrue τ n t st →
    PTrue τ n (rmT t) (rmS t st)
  | .leaf _, st, h => by simpa [rmT, rmS] using h
  | .node _ _, .leaf _ _, h => h.elim
  | .node a b, .node φ μ sa sb, h => by
    obtain ⟨hK, hA, hB⟩ := h
    simp only [rmT, rmS]
    split_ifs with h1 h2 h3
    · exact hB
    · exact hA
    · refine ⟨?_, rm_true τ n a sa hA, hB⟩
      have e : (ETree.node (rmT a) b).pos = (ETree.node a b).pos := by
        simp [ETree.pos, rmT_elems]
      rw [e]; exact hK
    · refine ⟨?_, hA, rm_true τ n b sb hB⟩
      have e : (ETree.node a (rmT b)).pos = (ETree.node a b).pos := by
        simp [ETree.pos, rmT_elems]
      rw [e]; exact hK

theorem rmT_depth : ∀ t : ETree, (rmT t).depth ≤ t.depth
  | .leaf _ => le_rfl
  | .node a b => by
    have := rmT_depth a
    have := rmT_depth b
    simp only [rmT]
    split_ifs <;> simp only [ETree.depth] <;> omega

theorem rmT_noneCount_le : ∀ t : ETree, (rmT t).noneCount ≤ t.noneCount
  | .leaf _ => le_rfl
  | .node a b => by
    have := rmT_noneCount_le a
    have := rmT_noneCount_le b
    simp only [rmT]
    split_ifs <;> simp only [ETree.noneCount] <;> omega

theorem rmT_noneCount : ∀ t : ETree, t ≠ .leaf none → 1 ≤ t.noneCount →
    (rmT t).noneCount + 1 = t.noneCount
  | .leaf none, h, _ => (h rfl).elim
  | .leaf (some _), _, h => by simp [ETree.noneCount] at h
  | .node a b, _, h => by
    simp only [rmT]
    split_ifs with h1 h2 h3
    · subst h1; simp [ETree.noneCount]; omega
    · subst h2; simp [ETree.noneCount]
    · have h3' := hasNone_iff.1 h3
      have := rmT_noneCount a h1 h3'
      simp only [ETree.noneCount]; omega
    · have h3' := hasNone_false.1 (Bool.eq_false_iff.2 h3)
      simp only [ETree.noneCount] at h
      have := rmT_noneCount b h2 (by omega)
      simp only [ETree.noneCount]; omega

/-- After a delete phase on a tree without empty leaves (at most one empty leaf), the removal
leaves a clean tree. -/
theorem rm_clean {t : ETree} (h : t.noneCount ≤ 1) : (rmT t).Clean := by
  by_cases ht : t = .leaf none
  · subst ht; exact Or.inl rfl
  · right
    unfold ETree.NoEmpty
    rcases Nat.lt_or_ge t.noneCount 1 with h0 | h1
    · have := rmT_noneCount_le t; omega
    · have := rmT_noneCount t ht h1; omega

/-! ### Split -/

theorem splitT_elems (κ : Key) : ∀ t : ETree, (splitT κ t).elems = t.elems
  | .leaf none => rfl
  | .leaf (some z) => by by_cases h : κ < key z <;> simp [splitT, h]
  | .node a b => by
    simp only [splitT]
    split_ifs <;> simp [splitT_elems κ a, splitT_elems κ b]

theorem split_true (τ n : ℕ) (κ : Key) : ∀ (t : ETree) (st : STree), PTrue τ n t st →
    PTrue τ n (splitT κ t) (splitS τ n κ t st)
  | .leaf none, st, h => by simpa [splitT, splitS] using h
  | .leaf (some _), .node _ _ _ _, h => h.elim
  | .leaf (some z), .leaf φ μ, h => by
    have e1 : (ETree.node (.leaf none) (.leaf (some z))).pos = (ETree.leaf (some z)).pos := by
      simp [ETree.pos]
    have e2 : (ETree.node (.leaf (some z)) (.leaf none)).pos = (ETree.leaf (some z)).pos := by
      simp [ETree.pos]
    by_cases hz : κ < key z
    · simp only [splitT, splitS, hz, ite_true, PTrue]
      exact ⟨e1 ▸ h, leafS_true τ n none, h⟩
    · simp only [splitT, splitS, hz, ite_false, PTrue]
      exact ⟨e2 ▸ h, h, leafS_true τ n none⟩
  | .node _ _, .leaf _ _, h => h.elim
  | .node a b, .node φ μ sa sb, h => by
    obtain ⟨hK, hA, hB⟩ := h
    simp only [splitT, splitS]
    split_ifs
    · refine ⟨?_, split_true τ n κ a sa hA, hB⟩
      have e : (ETree.node (splitT κ a) b).pos = (ETree.node a b).pos := by
        simp [ETree.pos, splitT_elems]
      rw [e]; exact hK
    · refine ⟨?_, hA, split_true τ n κ b sb hB⟩
      have e : (ETree.node a (splitT κ b)).pos = (ETree.node a b).pos := by
        simp [ETree.pos, splitT_elems]
      rw [e]; exact hK

theorem splitT_depth (κ : Key) : ∀ t : ETree, (splitT κ t).depth ≤ t.depth + 1
  | .leaf none => by simp [splitT, ETree.depth]
  | .leaf (some z) => by by_cases h : κ < key z <;> simp [splitT, h, ETree.depth]
  | .node a b => by
    have := splitT_depth κ a
    have := splitT_depth κ b
    simp only [splitT]
    split_ifs <;> simp only [ETree.depth] <;> omega

theorem splitT_noneCount (κ : Key) : ∀ t : ETree, t.NoEmpty → (splitT κ t).noneCount = 1
  | .leaf none, h => by simp [ETree.NoEmpty, ETree.noneCount] at h
  | .leaf (some z), _ => by by_cases h : κ < key z <;> simp [splitT, h, ETree.noneCount]
  | .node a b, h => by
    simp only [ETree.NoEmpty, ETree.noneCount] at h
    simp only [splitT]
    split_ifs
    · have := splitT_noneCount κ a (by unfold ETree.NoEmpty; omega)
      simp only [ETree.noneCount]; omega
    · have := splitT_noneCount κ b (by unfold ETree.NoEmpty; omega)
      simp only [ETree.noneCount]; omega

/-! ### Insert phase -/

theorem hasNone_node {a b : ETree} :
    (ETree.node a b).hasNone = true ↔ a.hasNone = true ∨ b.hasNone = true := by
  simp only [hasNone_iff, ETree.noneCount]; omega

theorem insT_perm (p : Pt) : ∀ t : ETree, t.hasNone = true → (insT p t).elems.Perm (p :: t.elems)
  | .leaf none, _ => by simp [insT]
  | .leaf (some _), h => by simp [ETree.hasNone, ETree.noneCount] at h
  | .node a b, h => by
    simp only [insT]
    split_ifs with h1 h2
    · exact (insT_perm p a h1).append_right b.elems
    · exact ((insT_perm p b h2).append_left a.elems).trans List.perm_middle
    · rcases hasNone_node.1 h with h' | h' <;> simp_all

theorem insT_noneCount (p : Pt) : ∀ t : ETree, t.hasNone = true →
    (insT p t).noneCount + 1 = t.noneCount
  | .leaf none, _ => by simp [insT, ETree.noneCount]
  | .leaf (some _), h => by simp [ETree.hasNone, ETree.noneCount] at h
  | .node a b, h => by
    simp only [insT]
    split_ifs with h1 h2
    · have := insT_noneCount p a h1; simp only [ETree.noneCount]; omega
    · have := insT_noneCount p b h2; simp only [ETree.noneCount]; omega
    · rcases hasNone_node.1 h with h' | h' <;> simp_all

theorem insT_shape (p : Pt) : ∀ t : ETree, (insT p t).shape = t.shape
  | .leaf none => rfl
  | .leaf (some _) => rfl
  | .node a b => by
    simp only [insT]
    split_ifs <;> simp [ETree.shape, insT_shape p a, insT_shape p b]

theorem insT_depth (p : Pt) (t : ETree) : (insT p t).depth = t.depth := by
  rw [← depth_shape, ← depth_shape, insT_shape]

/-- The insert phase's node hypotheses from "new elements = `p` :: old, positions distinct". -/
theorem perm_cons_facts {D N : List Pt} {p : Pt} (hP : N.Perm (p :: D))
    (hN : (N.map Prod.fst).Nodup) :
    (D.map Prod.fst).Nodup ∧ (∀ y : Pt, y.1 ≠ p.1 → (y ∈ D ↔ y ∈ N)) ∧ (∀ y ∈ D, y.1 ≠ p.1) := by
  have h0 : ((p :: D).map Prod.fst).Nodup := (hP.map _).nodup_iff.1 hN
  rw [List.map_cons, List.nodup_cons] at h0
  refine ⟨h0.2, fun y hy => ?_, fun y hy e => h0.1 (e ▸ List.mem_map_of_mem hy)⟩
  rw [hP.mem_iff, List.mem_cons]
  constructor
  · exact Or.inr
  · rintro (rfl | h)
    · exact (hy rfl).elim
    · exact h

/-- **The insert phase keeps every node true** (`ins_true`). -/
theorem ins_true (τ : ℕ) {n : ℕ} {p : Pt} (hx : p.1 < n) :
    ∀ (t : ETree) (st : STree), PTrue τ n t st → t.hasNone = true →
      ((insT p t).elems.map Prod.fst).Nodup → (insT p t).Ordered →
      PTrue τ n (insT p t) (insS τ n p t st) ∧
        insCost τ n p t st ≤ (t.depth + 1) * (40 * (τ + 1) * (Nat.log 2 (n + 1) + 1))
  | .leaf none, st, _, _, _, _ => by
    simp only [insT, insS, insCost, ETree.depth]
    exact ⟨leafS_true τ n (some p), by have := one_le_K τ n; omega⟩
  | .leaf (some _), _, _, h, _, _ => by simp [ETree.hasNone, ETree.noneCount] at h
  | .node _ _, .leaf _ _, h, _, _, _ => h.elim
  | .node a b, .node φ μ sa sb, h, hn, hnd, hord => by
    obtain ⟨hK, hA, hB⟩ := h
    simp only [insT, insS, insCost, ETree.depth] at hnd hord ⊢
    split_ifs at hnd hord ⊢ with h1 h2
    · have hP : ((insT p a).elems ++ b.elems).Perm (p :: (a.elems ++ b.elems)) :=
        (insT_perm p a h1).append_right b.elems
      have hnd2 := hnd
      simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
      obtain ⟨hD, hoff, habs⟩ := perm_cons_facts hP (by simpa using hnd)
      obtain ⟨hT, hC⟩ := ins_true τ hx a sa hA h1 hnd2.1 (ordered_node.1 hord).1
      obtain ⟨hPT, hc⟩ := node_step τ hx (D := a.elems ++ b.elems) hD (by simpa using hnd) hord
        hoff (Or.inl habs) hK hT hB
      exact ⟨hPT, cost_step hC hc (by omega)⟩
    · have hP : (a.elems ++ (insT p b).elems).Perm (p :: (a.elems ++ b.elems)) :=
        ((insT_perm p b h2).append_left a.elems).trans List.perm_middle
      have hnd2 := hnd
      simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
      obtain ⟨hD, hoff, habs⟩ := perm_cons_facts hP (by simpa using hnd)
      obtain ⟨hT, hC⟩ := ins_true τ hx b sb hB h2 hnd2.2.1 (ordered_node.1 hord).2.1
      obtain ⟨hPT, hc⟩ := node_step τ hx (D := a.elems ++ b.elems) hD (by simpa using hnd) hord
        hoff (Or.inl habs) hK hA hT
      exact ⟨hPT, cost_step hC hc (by omega)⟩
    · rcases hasNone_node.1 hn with h' | h' <;> simp_all

/-! ### Split, then insert: keys stay ordered -/

theorem shape_size_pos : ∀ t : ETree, 1 ≤ t.shape.size
  | .leaf _ => le_rfl
  | .node a b => by
    have := shape_size_pos a
    simp only [ETree.shape, WTree.size]; omega

theorem elems_ne_nil_of_noEmpty {t : ETree} (h : t.NoEmpty) : t.elems ≠ [] := by
  have h1 := noneCount_add_length t
  have h2 := shape_size_pos t
  unfold ETree.NoEmpty at h
  intro e
  rw [e, h, List.length_nil] at h1
  omega

/-- **Split then insert keeps the keys strictly increasing** (`split_ins_ordered`), for a new key. -/
theorem split_ins_ordered (p : Pt) : ∀ t : ETree, t.NoEmpty → t.Ordered →
    (∀ q ∈ t.elems, key q ≠ key p) → (insT p (splitT (key p) t)).Ordered
  | .leaf none, h, _, _ => by simp [ETree.NoEmpty, ETree.noneCount] at h
  | .leaf (some z), _, _, hk => by
    have hz' : key z ≠ key p := hk z (by simp)
    by_cases hz : key p < key z
    · simp [splitT, hz, insT, ETree.hasNone, ETree.noneCount, ETree.Ordered]
    · have : key z < key p := lt_of_le_of_ne (not_lt.1 hz) hz'
      simp [splitT, hz, insT, ETree.hasNone, ETree.noneCount, ETree.Ordered, this]
  | .node a b, hne, hord, hk => by
    simp only [ETree.NoEmpty, ETree.noneCount] at hne
    have hna : a.NoEmpty := by unfold ETree.NoEmpty; omega
    have hnb : b.NoEmpty := by unfold ETree.NoEmpty; omega
    obtain ⟨ha, hb, hab⟩ := ordered_node.1 hord
    obtain ⟨h, rest, hbe⟩ : ∃ h rest, b.elems = h :: rest := by
      rcases hl : b.elems with _ | ⟨h, rest⟩
      · exact (elems_ne_nil_of_noEmpty hnb hl).elim
      · exact ⟨h, rest, rfl⟩
    have hhb : h ∈ b.elems := by rw [hbe]; exact List.mem_cons_self
    have hmin : ∀ q ∈ b.elems, key h ≤ key q := by
      intro q hq
      have hb' := hb
      unfold ETree.Ordered at hb'
      rw [hbe, List.map_cons, List.pairwise_cons] at hb'
      rw [hbe, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact le_rfl
      · exact le_of_lt (hb'.1 _ (List.mem_map_of_mem hq))
    by_cases hl : key p < key h
    · have hg : goLeft (key p) b = true := by simp [goLeft, hbe, hl]
      have hsa : (splitT (key p) a).hasNone = true :=
        hasNone_iff.2 (by rw [splitT_noneCount _ a hna]; omega)
      simp only [splitT, hg, ite_true, insT, hsa]
      refine ordered_node.2 ⟨split_ins_ordered p a hna ha
        (fun q hq => hk q (by simp [hq])), hb, fun y hy q hq => ?_⟩
      rw [(insT_perm p _ hsa).mem_iff, List.mem_cons, splitT_elems] at hy
      rcases hy with rfl | hy
      · exact lt_of_lt_of_le hl (hmin q hq)
      · exact hab y hy q hq
    · have hg : goLeft (key p) b = false := by simp [goLeft, hbe, hl]
      have hsb : (splitT (key p) b).hasNone = true :=
        hasNone_iff.2 (by rw [splitT_noneCount _ b hnb]; omega)
      have ha0 : a.hasNone = false := hasNone_false.2 hna
      simp only [splitT, hg, Bool.false_eq_true, ite_false, insT, ha0, hsb, ite_true]
      refine ordered_node.2 ⟨ha, split_ins_ordered p b hnb hb
        (fun q hq => hk q (by simp [hq])), fun y hy q hq => ?_⟩
      rw [(insT_perm p _ hsb).mem_iff, List.mem_cons, splitT_elems] at hq
      rcases hq with rfl | hq
      · exact lt_of_lt_of_le (hab y hy h hhb) (not_lt.1 hl)
      · exact hab y hy q hq

end RangeLIS
