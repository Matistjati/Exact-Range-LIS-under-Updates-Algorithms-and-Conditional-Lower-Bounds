import RangeLIS.StaticCapKer
import RangeLIS.StaticCapCost
import RangeLIS.TTreeRealBasic
import RangeLIS.TTreeRealEnd

/-!
# Building a whole transposed subtree from SO, with no insert phases

Added 2026-11-18 (agent "staticcap"), NEEDS REVIEW. Prose: `lead-transposed-static-rebuild`
("all nodes of a balanced tree in O(m log³(m+1))"; "replacing TT's insertion replay rebuild").

`scBuild τ n sh L` builds the tree over the present elements (`TTreeRealDefs.lean`) of shape `sh`
whose leaves are the elements `L` (in key order, left to right) bottom-up: each node merges its
children's position-ordered element lists (one merge) and runs `scNode` on the result; the node
stores `(rowPhi out, colLam out)`. It reads no array, universe or true kernel.

* `scBuild_ok`: for `|L| = sh.size`, distinct positions `< n`: the tree has elements `L` and
  shape `sh`, and **every node and leaf stores its true τ-capped position kernel**
  (`PTrue τ n`, TT's node invariant), for every `τ`. (TT's rebuild `buildBy` reaches `PTrue`
  by one insert phase per element; `PTrue` fixes the stored functions on the grid `1..n`.)
* `scBuild_cost`: `cost + 119 Λ² ≤ 119 Λ² (|L| (depth sh + 1) + 2 sh.size)` for any shape and any
  `Λ ≥ ⌊log₂ |L|⌋ + 1`.
* `balW_depth_le`, `scBuild_balW_cost`: on TT's balanced shape `balW m` (`m ≥ 1`) the whole build
  costs at most `476 m (⌊log₂ m⌋ + 1)³`, independent of `τ`.

Charges of `scBuild`'s own work at an internal node: `6 |L| + 1` (the size of the left shape,
`take`, `drop`, `merge`); at a leaf `1`. The stored functions `rowPhi out`, `colLam out` are the
model's representation (as `STree` everywhere in TT); evaluating them is not charged.
-/

namespace RangeLIS

open SC

/-- **Static subtree build.** Returns the tree, the stored kernels, the elements in position
order, and the steps. -/
def scBuild (τ n : ℕ) : WTree → List Pt → (ETree × STree × List Pt) × ℕ
  | .leaf, L =>
    let r := scNode τ n L
    ((.leaf L.head?, .leaf (rowPhi r.1) (colLam r.1), L), r.2 + 1)
  | .node l r, L =>
    let k := l.size
    let A := scBuild τ n l (L.take k)
    let B := scBuild τ n r (L.drop k)
    let P := List.merge A.1.2.2 B.1.2.2 (fun p q => decide (p.1 ≤ q.1))
    let x := scNode τ n P
    ((.node A.1.1 B.1.1, .node (rowPhi x.1) (colLam x.1) A.1.2.1 B.1.2.1, P),
      A.2 + B.2 + x.2 + 6 * L.length + 1)

theorem scBuild_ok (τ n : ℕ) (sh : WTree) {L : List Pt} (hlen : L.length = sh.size)
    (hpos : (L.map Prod.fst).Nodup) (hn : ∀ p ∈ L, p.1 < n) :
    (scBuild τ n sh L).1.1.elems = L ∧ (scBuild τ n sh L).1.1.shape = sh ∧
      (scBuild τ n sh L).1.2.2.Perm L ∧
      (scBuild τ n sh L).1.2.2.Pairwise (fun x y => x.1 < y.1) ∧
      PTrue τ n (scBuild τ n sh L).1.1 (scBuild τ n sh L).1.2.1 := by
  induction sh generalizing L with
  | leaf =>
    simp only [WTree.size] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    simp only [scBuild, List.head?_cons]
    refine ⟨rfl, rfl, List.Perm.refl _, List.pairwise_singleton _ _, ?_⟩
    simp only [PTrue, ETree.pos, ETree.elems, Option.toList_some]
    rw [show posSort [p] = [p] from rfl]
    exact scNode_kerOK τ n (List.pairwise_singleton _ _) hn
  | node l r ihl ihr =>
    simp only [WTree.size] at hlen
    have h1 := ihl (L := L.take l.size) (by simp; omega)
      (hpos.sublist ((List.take_sublist _ _).map _))
      (fun p hp => hn p (List.mem_of_mem_take hp))
    have h2 := ihr (L := L.drop l.size) (by simp; omega)
      (hpos.sublist ((List.drop_sublist _ _).map _))
      (fun p hp => hn p (List.mem_of_mem_drop hp))
    simp only [scBuild]
    generalize scBuild τ n l (L.take l.size) = A at h1
    generalize scBuild τ n r (L.drop l.size) = B at h2
    obtain ⟨e1, s1, p1, o1, t1⟩ := h1
    obtain ⟨e2, s2, p2, o2, t2⟩ := h2
    set P := List.merge A.1.2.2 B.1.2.2 (fun p q => decide (p.1 ≤ q.1)) with hPdef
    have hperm : P.Perm L := by
      refine (List.merge_perm_append _).trans ?_
      have := p1.append p2
      rwa [List.take_append_drop] at this
    have hle : P.Pairwise (fun x y : Pt => decide (x.1 ≤ y.1) = true) := by
      apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
      · exact o1.imp fun h => by simp only [decide_eq_true_eq]; exact h.le
      · exact o2.imp fun h => by simp only [decide_eq_true_eq]; exact h.le
    have hnd : (P.map Prod.fst).Nodup := (hperm.map _).nodup_iff.2 hpos
    have hP : P.Pairwise (fun x y => x.1 < y.1) := by
      unfold List.Nodup at hnd
      rw [List.pairwise_map] at hnd
      exact (hle.and hnd).imp fun h => lt_of_le_of_ne (by simpa using h.1) h.2
    have helems : (ETree.node A.1.1 B.1.1).elems = L := by
      simp only [ETree.elems, e1, e2, List.take_append_drop]
    have hpsort : (ETree.node A.1.1 B.1.1).pos = P := by
      unfold ETree.pos
      rw [helems]
      refine pos_eq_of_mem_iff (posSort_strict hpos) hP fun x => ?_
      rw [mem_posSort, hperm.mem_iff]
    refine ⟨helems, by simp [ETree.shape, s1, s2], hperm, hP, ?_⟩
    simp only [PTrue]
    refine ⟨?_, t1, t2⟩
    rw [hpsort]
    exact scNode_kerOK τ n hP fun p hp => hn p (hperm.mem_iff.1 hp)

/-- The position list has the length of the input (any shape, any sizes). -/
theorem scBuild_len (τ n : ℕ) (sh : WTree) (L : List Pt) :
    (scBuild τ n sh L).1.2.2.length = L.length := by
  induction sh generalizing L with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [scBuild, List.length_merge, ihl, ihr, List.length_take, List.length_drop]
    omega

/-- The build's count on any shape. -/
theorem scBuild_cost (τ n : ℕ) (sh : WTree) (L : List Pt) {Λ : ℕ}
    (hΛ : Nat.log 2 L.length + 1 ≤ Λ) :
    (scBuild τ n sh L).2 + 119 * Λ ^ 2 ≤
      119 * Λ ^ 2 * (L.length * (sh.depth + 1) + 2 * sh.size) := by
  induction sh generalizing L with
  | leaf =>
    simp only [scBuild, WTree.depth, WTree.size]
    have h := scNode_cost_le τ n L
    have hp : (Nat.log 2 L.length + 1) ^ 2 ≤ Λ ^ 2 := Nat.pow_le_pow_left hΛ 2
    have hm : 112 * (L.length + 1) * (Nat.log 2 L.length + 1) ^ 2 ≤
        112 * (L.length + 1) * Λ ^ 2 := Nat.mul_le_mul_left _ hp
    have hL : 1 ≤ Λ ^ 2 := Nat.one_le_pow _ _ (by omega)
    generalize Λ ^ 2 = Q at *
    generalize L.length = m at *
    nlinarith
  | node l r ihl ihr =>
    simp only [scBuild, WTree.depth, WTree.size]
    have hlog : ∀ k, k ≤ L.length → Nat.log 2 k + 1 ≤ Λ := fun k hk =>
      le_trans (by have := Nat.log_mono_right (b := 2) hk; omega) hΛ
    have h1 := ihl (L.take l.size) (hlog _ (by simp only [List.length_take]; omega))
    have h2 := ihr (L.drop l.size) (hlog _ (by simp only [List.length_drop]; omega))
    have l1 := scBuild_len τ n l (L.take l.size)
    have l2 := scBuild_len τ n r (L.drop l.size)
    have hlt : (L.take l.size).length + (L.drop l.size).length = L.length := by
      simp only [List.length_take, List.length_drop]; omega
    generalize scBuild τ n l (L.take l.size) = A at h1 l1
    generalize scBuild τ n r (L.drop l.size) = B at h2 l2
    have hPm : (List.merge A.1.2.2 B.1.2.2 (fun p q => decide (p.1 ≤ q.1))).length = L.length := by
      rw [List.length_merge]; omega
    have hx := scNode_cost_le τ n (List.merge A.1.2.2 B.1.2.2 (fun p q => decide (p.1 ≤ q.1)))
    rw [hPm] at hx
    generalize (scNode τ n (List.merge A.1.2.2 B.1.2.2 (fun p q => decide (p.1 ≤ q.1)))).2 = x
      at hx ⊢
    have hp : (Nat.log 2 L.length + 1) ^ 2 ≤ Λ ^ 2 := Nat.pow_le_pow_left hΛ 2
    have hm : 112 * (L.length + 1) * (Nat.log 2 L.length + 1) ^ 2 ≤
        112 * (L.length + 1) * Λ ^ 2 := Nat.mul_le_mul_left _ hp
    have hL : 1 ≤ Λ ^ 2 := Nat.one_le_pow _ _ (by omega)
    have d1 : (L.take l.size).length * (l.depth + 1) ≤
        (L.take l.size).length * (max l.depth r.depth + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have d2 : (L.drop l.size).length * (r.depth + 1) ≤
        (L.drop l.size).length * (max l.depth r.depth + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    generalize Λ ^ 2 = Q at *
    generalize max l.depth r.depth = M at *
    generalize (L.take l.size).length = t at *
    generalize (L.drop l.size).length = d at *
    generalize (Nat.log 2 L.length + 1) ^ 2 = W at *
    rw [← hlt] at hx hm ⊢
    clear ihl ihr hPm hlog
    generalize A.2 = a at *
    generalize B.2 = b at *
    have e1 : 119 * Q * (t * (l.depth + 1)) ≤ 119 * Q * (t * (M + 1)) := Nat.mul_le_mul_left _ d1
    have e2 : 119 * Q * (d * (r.depth + 1)) ≤ 119 * Q * (d * (M + 1)) := Nat.mul_le_mul_left _ d2
    nlinarith

theorem balW_depth_le : ∀ m L, m ≤ 2 ^ L → (balW m).depth ≤ L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L hL
    rw [balW]
    split_ifs with h
    · simp [WTree.depth]
    · rcases L with _ | L
      · simp at hL; omega
      · have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        have a1 := ih (m - m / 2) (by omega) L (by omega)
        have a2 := ih (m / 2) (by omega) L (by omega)
        simp only [WTree.depth]
        omega

/-- **The whole balanced subtree** (TT's rebuild shape) of `m ≥ 1` elements:
`≤ 476 m (⌊log₂ m⌋ + 1)³` steps, independent of `τ`. -/
theorem scBuild_balW_cost (τ n : ℕ) (L : List Pt) (hm : 1 ≤ L.length) :
    (scBuild τ n (balW L.length) L).2 ≤ 476 * L.length * (Nat.log 2 L.length + 1) ^ 3 := by
  have h := scBuild_cost τ n (balW L.length) L (Λ := Nat.log 2 L.length + 1) le_rfl
  rw [balW_size _ hm] at h
  have hd := balW_depth_le L.length (Nat.log 2 L.length + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have e : L.length * ((balW L.length).depth + 1) ≤ L.length * (Nat.log 2 L.length + 1 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hΛ : 1 ≤ Nat.log 2 L.length + 1 := by omega
  generalize (balW L.length).depth = D at *
  generalize Nat.log 2 L.length + 1 = Λ at *
  generalize L.length = m at *
  nlinarith

end RangeLIS
