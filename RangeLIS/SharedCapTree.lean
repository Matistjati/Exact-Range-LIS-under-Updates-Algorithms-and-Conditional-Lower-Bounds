import RangeLIS.SharedCapTreeBasic
import RangeLIS.StaticCapTree
import RangeLIS.TTreeRealRun

/-!
# The shared bottom-up build of a TT subtree: correctness and count

Added 2026-11-18 (agent "sharedcap"), NEEDS REVIEW. Definitions: `SharedCapTreeDefs.lean`.

* **`shBuild_ok`**: for leaves `L` in key order (`(L.map key).Pairwise (· < ·)`, TT's order),
  distinct positions `< n`, `|L| = sh.size`: the tree has elements `L` and shape `sh`, and every
  node and leaf stores its true τ-capped position kernel (`PTrue τ n`), for every `τ`. The
  uncapped views each node hands to its parent are a correct kernel (`NodeInv`) of its compact
  elements (`shGo_ok`).
* **`shBuild_eq_scBuild`**: under the same hypotheses the shared build returns exactly
  `scBuild`'s tree and stored kernels (`StaticCapTree.lean`), so `StaticCapRun`'s run theorems
  (`ttDynS_true`, …) hold verbatim with `shBuild` in place of `scBuild`.
* **`shBuild_cost`**: any shape, `m = |L|`, `Λ = ⌊log₂ m⌋ + 1`:
  `≤ 4mΛ + 1 + (24Λ + 39) m (depth sh + 1) + (Λ + 11) m + 3m + 1`.
* **`shBuild_balW_cost`**: TT's balanced shape: `≤ 150 m (⌊log₂ m⌋ + 1)²` (`m ≥ 1`), every `τ`.
-/

namespace RangeLIS

namespace SH

variable {PA : Array ℕ} {Lr : List Pt}

/-- The pass on a node's correct compact views, translated, is `scNode`'s output. -/
theorem out_eq (hR : RankOK PA Lr) (τ n : ℕ) (hn : ∀ p ∈ Lr, p.1 < n) {L : List Pt}
    (hsub : ∀ p ∈ L, p ∈ Lr) (hnd : (L.map Prod.fst).Nodup) (hlen : L.length ≤ PA.size)
    {V : View × View} (h : NodeInv PA.size ((posSort L).map (cmp PA)) V) :
    (tpPass τ PA.size V.1 V.2).1.map (fun e => (shTr PA n e.1, shTr PA n e.2)) =
      (scNode τ n (posSort L)).1 := by
  have hD := posSort_strict hnd
  have hsubD : ∀ p ∈ posSort L, p ∈ Lr := fun p hp => hsub p (mem_posSort.1 hp)
  have hnD : ∀ p ∈ posSort L, p.1 < n := fun p hp => hn p (hsubD p hp)
  have hD' := hR.sorted hD hsubD
  have hn' : ∀ p ∈ (posSort L).map (cmp PA), p.1 < PA.size := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hR.lt q (hsubD q hq)
  have hlen' : ((posSort L).map (cmp PA)).length ≤ PA.size := by
    rw [List.length_map, (posSort_perm L).length_eq]; exact hlen
  have e := tpPass_nodeInv τ hD' hn' hlen' h
  rw [e, out_transport hR τ n hD hsubD hnD, ← scNode_correct τ n hD hnD]

/-- The pass on a node's correct compact views, translated: TT's node kernel. -/
theorem kerOK_out (hR : RankOK PA Lr) (τ n : ℕ) (hn : ∀ p ∈ Lr, p.1 < n) {L : List Pt}
    (hsub : ∀ p ∈ L, p ∈ Lr) (hnd : (L.map Prod.fst).Nodup) (hlen : L.length ≤ PA.size)
    {V : View × View} (h : NodeInv PA.size ((posSort L).map (cmp PA)) V) :
    KerOK τ n (posSort L)
      (rowPhi ((tpPass τ PA.size V.1 V.2).1.map (fun e => (shTr PA n e.1, shTr PA n e.2))))
      (colLam ((tpPass τ PA.size V.1 V.2).1.map (fun e => (shTr PA n e.1, shTr PA n e.2)))) := by
  rw [out_eq hR τ n hn hsub hnd hlen h]
  have hD := posSort_strict hnd
  exact scNode_kerOK τ n hD fun p hp => hn p (hsub p (mem_posSort.1 hp))

/-- **Invariant of the walk.** -/
theorem shGo_ok (τ n d : ℕ) (hR : RankOK PA Lr) (hd : PA.size < 2 ^ d)
    (hn : ∀ p ∈ Lr, p.1 < n) :
    ∀ (sh : WTree) (L : List Pt), L.length = sh.size → L.length ≤ PA.size →
      (∀ p ∈ L, p ∈ Lr) → (L.map Prod.fst).Nodup → (L.map key).Pairwise (· < ·) →
      (shGo τ n d PA sh L).1.1.elems = L ∧ (shGo τ n d PA sh L).1.1.shape = sh ∧
      PTrue τ n (shGo τ n d PA sh L).1.1 (shGo τ n d PA sh L).1.2.1 ∧
      NodeInv PA.size ((posSort L).map (cmp PA)) (shGo τ n d PA sh L).1.2.2 := by
  intro sh
  induction sh with
  | leaf =>
    intro L hlen hle hsub hnd _
    simp only [WTree.size] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hinv : NodeInv PA.size [cmp PA p]
        ([((shRank PA p.1).1 + 1, none)], [((shRank PA p.1).1 + 1, none)]) := by
      have := SD.nodeInv_small PA.size (D := [cmp PA p]) (by simp) (by simpa using hle)
      simpa [labs, cmp] using this
    have hps : posSort [p] = [p] := rfl
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [shGo, PTrue, ETree.pos, ETree.elems, Option.toList_some, List.head?_cons]
      have := kerOK_out hR τ n hn hsub hnd hle (L := [p]) (by rw [hps]; exact hinv)
      simpa using this
    · simp only [shGo]
      rw [hps]; simpa using hinv
  | node l r ihl ihr =>
    intro L hlen hle hsub hnd hkey
    simp only [WTree.size] at hlen
    have hsl := wsize_pos l
    have hsr := wsize_pos r
    have hsplit : L.take l.size ++ L.drop l.size = L := List.take_append_drop _ _
    have sub1 : ∀ p ∈ L.take l.size, p ∈ Lr := fun p hp => hsub p (List.mem_of_mem_take hp)
    have sub2 : ∀ p ∈ L.drop l.size, p ∈ Lr := fun p hp => hsub p (List.mem_of_mem_drop hp)
    have nd1 : ((L.take l.size).map Prod.fst).Nodup :=
      hnd.sublist ((List.take_sublist _ _).map _)
    have nd2 : ((L.drop l.size).map Prod.fst).Nodup :=
      hnd.sublist ((List.drop_sublist _ _).map _)
    have k1 : ((L.take l.size).map key).Pairwise (· < ·) :=
      hkey.sublist ((List.take_sublist _ _).map _)
    have k2 : ((L.drop l.size).map key).Pairwise (· < ·) :=
      hkey.sublist ((List.drop_sublist _ _).map _)
    have h1 := ihl (L.take l.size) (by simp; omega) (by simp; omega) sub1 nd1 k1
    have h2 := ihr (L.drop l.size) (by simp; omega) (by simp; omega) sub2 nd2 k2
    simp only [shGo]
    generalize shGo τ n d PA l (L.take l.size) = A at h1
    generalize shGo τ n d PA r (L.drop l.size) = B at h2
    obtain ⟨e1, s1, t1, i1⟩ := h1
    obtain ⟨e2, s2, t2, i2⟩ := h2
    have helems : (ETree.node A.1.1 B.1.1).elems = L := by
      simp only [ETree.elems, e1, e2, hsplit]
    -- the product step
    have hkey' : ∀ p ∈ L.take l.size, ∀ q ∈ L.drop l.size, key p < key q := by
      have := hkey
      rw [← hsplit, List.map_append, List.pairwise_append] at this
      exact fun p hp q hq => this.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq)
    have hinv := node_step PA.size d (c := (posSort (L.take l.size)).map (cmp PA))
      (u := (posSort (L.drop l.size)).map (cmp PA)) (D := (posSort L).map (cmp PA))
      (hR.sorted (posSort_strict nd1) fun p hp => sub1 p (mem_posSort.1 hp))
      (hR.sorted (posSort_strict nd2) fun p hp => sub2 p (mem_posSort.1 hp))
      (hR.sorted (posSort_strict hnd) fun p hp => hsub p (mem_posSort.1 hp))
      (by
        intro p hp q hq
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
        rw [mem_posSort] at hp0 hq0
        exact (hR.key_lt (sub1 _ hp0) (sub2 _ hq0)).2 (hkey' _ hp0 _ hq0))
      (by
        intro x
        simp only [List.mem_map, mem_posSort]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [← hsplit, List.mem_append] at hy
          rcases hy with hy | hy
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨y, hy, rfl⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact ⟨y, List.mem_of_mem_take hy, rfl⟩
          · exact ⟨y, List.mem_of_mem_drop hy, rfl⟩)
      (by
        intro p hp q hq he
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
        rw [mem_posSort] at hp0 hq0
        have a1 := hR.cmp_lt (sub1 _ hp0) (sub2 _ hq0)
        have a2 := hR.cmp_lt (sub2 _ hq0) (sub1 _ hp0)
        have hpq : p0.1 = q0.1 := by
          rw [he] at a1 a2; simp only [lt_irrefl, false_iff] at a1 a2; omega
        have : p0 = q0 := List.inj_on_of_nodup_map hnd (List.mem_of_mem_take hp0)
          (List.mem_of_mem_drop hq0) hpq
        subst this
        exact lt_irrefl _ (hkey' _ hp0 _ hq0))
      (by
        intro p hp
        rw [← List.map_append] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have hq' : q ∈ Lr := by
          rcases List.mem_append.1 hq with h | h
          · exact sub1 q (mem_posSort.1 h)
          · exact sub2 q (mem_posSort.1 h)
        have := hR.lt q hq'
        simp only [cmp]
        omega)
      (by rw [List.length_map, (posSort_perm L).length_eq]; exact hle) i1 i2
    refine ⟨helems, by simp [ETree.shape, s1, s2], ⟨?_, t1, t2⟩, hinv⟩
    have hpos : (ETree.node A.1.1 B.1.1).pos = posSort L := by
      unfold ETree.pos; rw [helems]
    rw [hpos]
    exact kerOK_out hR τ n hn hsub hnd hle hinv

/-- **The walk emits exactly the per-node SO build's tree** (`scBuild`). -/
theorem shGo_eq (τ n d : ℕ) (hR : RankOK PA Lr) (hd : PA.size < 2 ^ d)
    (hn : ∀ p ∈ Lr, p.1 < n) :
    ∀ (sh : WTree) (L : List Pt), L.length = sh.size → L.length ≤ PA.size →
      (∀ p ∈ L, p ∈ Lr) → (L.map Prod.fst).Nodup → (L.map key).Pairwise (· < ·) →
      (shGo τ n d PA sh L).1.1 = (scBuild τ n sh L).1.1 ∧
        (shGo τ n d PA sh L).1.2.1 = (scBuild τ n sh L).1.2.1 := by
  intro sh
  induction sh with
  | leaf =>
    intro L hlen hle hsub hnd hkey
    have hinv := (shGo_ok τ n d hR hd hn .leaf L hlen hle hsub hnd hkey).2.2.2
    have e := out_eq hR τ n hn hsub hnd hle hinv
    simp only [WTree.size] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hps : posSort [p] = [p] := rfl
    rw [hps] at e
    simp only [shGo, scBuild] at e ⊢
    refine ⟨trivial, ?_⟩
    rw [e]
  | node l r ihl ihr =>
    intro L hlen hle hsub hnd hkey
    have hinv := (shGo_ok τ n d hR hd hn (.node l r) L hlen hle hsub hnd hkey).2.2.2
    have e := out_eq hR τ n hn hsub hnd hle hinv
    have hsc := scBuild_ok τ n (.node l r) hlen hnd fun p hp => hn p (hsub p hp)
    have hP : (scBuild τ n (.node l r) L).1.2.2 = posSort L :=
      pos_eq_of_mem_iff hsc.2.2.2.1 (posSort_strict hnd)
        fun x => by rw [hsc.2.2.1.mem_iff, mem_posSort]
    simp only [WTree.size] at hlen
    have i1 := ihl (L.take l.size) (by simp; omega) (by simp; omega)
      (fun p hp => hsub p (List.mem_of_mem_take hp)) (hnd.sublist ((List.take_sublist _ _).map _))
      (hkey.sublist ((List.take_sublist _ _).map _))
    have i2 := ihr (L.drop l.size) (by simp; omega) (by simp; omega)
      (fun p hp => hsub p (List.mem_of_mem_drop hp)) (hnd.sublist ((List.drop_sublist _ _).map _))
      (hkey.sublist ((List.drop_sublist _ _).map _))
    simp only [scBuild] at hP ⊢
    simp only [shGo] at e ⊢
    rw [hP, ← e, i1.1, i2.1, i1.2, i2.2]
    exact ⟨rfl, rfl⟩

end SH

open SH in
/-- **The shared build is exact.** Leaves in key order, distinct positions `< n`, `|L| = sh.size`:
the tree has elements `L`, shape `sh`, and every node and leaf stores its true τ-capped
position kernel (`PTrue`), for every `τ`. -/
theorem shBuild_ok (τ n : ℕ) (sh : WTree) {L : List Pt} (hlen : L.length = sh.size)
    (hpos : (L.map Prod.fst).Nodup) (hkey : (L.map key).Pairwise (· < ·))
    (hn : ∀ p ∈ L, p.1 < n) :
    (shBuild τ n sh L).1.1.elems = L ∧ (shBuild τ n sh L).1.1.shape = sh ∧
      PTrue τ n (shBuild τ n sh L).1.1 (shBuild τ n sh L).1.2 := by
  obtain ⟨hR, hsz⟩ := rankOK_root hpos
  have hd : ((msort posLe L.length L).1.map Prod.fst).toArray.size <
      2 ^ (Nat.log 2 L.length + 1) := by
    rw [hsz]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨a, b, c, _⟩ := shGo_ok τ n _ hR hd hn sh L hlen (by rw [hsz]) (fun p hp => hp) hpos hkey
  exact ⟨a, b, c⟩

open SH in
/-- **The shared build emits exactly `scBuild`'s tree** (same elements, shape and stored
kernels), so every theorem about `scBuild` (`StaticCapTree.lean`, `StaticCapRun.lean`) holds
for it. Hypotheses as `shBuild_ok`. -/
theorem shBuild_eq_scBuild (τ n : ℕ) (sh : WTree) {L : List Pt} (hlen : L.length = sh.size)
    (hpos : (L.map Prod.fst).Nodup) (hkey : (L.map key).Pairwise (· < ·))
    (hn : ∀ p ∈ L, p.1 < n) :
    (shBuild τ n sh L).1 = ((scBuild τ n sh L).1.1, (scBuild τ n sh L).1.2.1) := by
  obtain ⟨hR, hsz⟩ := rankOK_root hpos
  have hd : ((msort posLe L.length L).1.map Prod.fst).toArray.size <
      2 ^ (Nat.log 2 L.length + 1) := by
    rw [hsz]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨a, b⟩ := shGo_eq τ n _ hR hd hn sh L hlen (by rw [hsz]) (fun p hp => hp) hpos hkey
  simp only [shBuild, a, b]

/-! ### The count -/

namespace SH

/-- The uncapped views a node hands up have one entry per leaf (any lists). -/
theorem shGo_len (τ n d : ℕ) (PA : Array ℕ) :
    ∀ (sh : WTree) (L : List Pt), L.length = sh.size →
      (shGo τ n d PA sh L).1.2.2.1.length = L.length ∧
      (shGo τ n d PA sh L).1.2.2.2.length = L.length := by
  intro sh
  induction sh with
  | leaf => intro L _; simp [shGo]
  | node l r ihl ihr =>
    intro L hlen
    simp only [WTree.size] at hlen
    have h1 := ihl (L.take l.size) (by simp; omega)
    have h2 := ihr (L.drop l.size) (by simp; omega)
    simp only [shGo]
    rw [(ant_length _ _ _ _).1, (ant_length _ _ _ _).2]
    simp only [mergeL, diagV, List.length_merge, List.length_map, h1.1, h1.2, h2.1, h2.2,
      List.length_take, List.length_drop]
    omega

theorem shRank_cost (PA : Array ℕ) (x : ℕ) : (shRank PA x).2 ≤ Nat.log 2 PA.size + 1 := by
  have := bsearch_probes (fun i => decide (x ≤ PA.getD i 0)) 0 PA.size
  simpa [shRank] using this

/-- The walk's count on any shape. -/
theorem shGo_cost (τ n d : ℕ) (PA : Array ℕ) :
    ∀ (sh : WTree) (L : List Pt), L.length = sh.size →
      (shGo τ n d PA sh L).2 ≤
        (24 * d + 39) * L.length * (sh.depth + 1) + (Nat.log 2 PA.size + 1 + 11) * L.length := by
  intro sh
  induction sh with
  | leaf =>
    intro L hlen
    simp only [WTree.size] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hp := shRank_cost PA p.1
    have hc := tpPass_cost τ PA.size [((shRank PA p.1).1 + 1, none)]
      [((shRank PA p.1).1 + 1, none)]
    simp only [List.length_singleton] at hc
    simp only [shGo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_singleton, WTree.depth]
    nlinarith
  | node l r ihl ihr =>
    intro L hlen
    simp only [WTree.size] at hlen
    have hsl := wsize_pos l
    have hsr := wsize_pos r
    have h1 := ihl (L.take l.size) (by simp; omega)
    have h2 := ihr (L.drop l.size) (by simp; omega)
    have l1 := shGo_len τ n d PA l (L.take l.size) (by simp; omega)
    have l2 := shGo_len τ n d PA r (L.drop l.size) (by simp; omega)
    have ht : (L.take l.size).length = l.size := by simp; omega
    have hdr : (L.drop l.size).length = r.size := by simp; omega
    rw [ht] at h1 l1
    rw [hdr] at h2 l2
    simp only [shGo, WTree.depth]
    generalize shGo τ n d PA l (L.take l.size) = A at h1 l1
    generalize shGo τ n d PA r (L.drop l.size) = B at h2 l2
    have hX : (mergeL A.1.2.2.1 (diagV B.1.2.2.1)).length = L.length := by
      simp [mergeL, diagV, l1.1, l2.1]; omega
    have hY : (mergeL B.1.2.2.2 (diagV A.1.2.2.2)).length = L.length := by
      simp [mergeL, diagV, l1.2, l2.2]; omega
    have hP := ant_cost d 0 (mergeL A.1.2.2.1 (diagV B.1.2.2.1))
      (mergeL B.1.2.2.2 (diagV A.1.2.2.2))
    have hPl := ant_length d 0 (mergeL A.1.2.2.1 (diagV B.1.2.2.1))
      (mergeL B.1.2.2.2 (diagV A.1.2.2.2))
    rw [hX, hY] at hP
    rw [hX, hY] at hPl
    generalize ant d 0 (mergeL A.1.2.2.1 (diagV B.1.2.2.1)) (mergeL B.1.2.2.2 (diagV A.1.2.2.2))
      = P at hP hPl
    have hc := tpPass_cost τ PA.size P.1.1 P.1.2
    rw [hPl.1, hPl.2] at hc
    generalize (tpPass τ PA.size P.1.1 P.1.2).2 = c at hc ⊢
    have dl : l.depth + 1 ≤ max l.depth r.depth + 1 := by omega
    have dr : r.depth + 1 ≤ max l.depth r.depth + 1 := by omega
    generalize max l.depth r.depth = M at dl dr ⊢
    generalize Nat.log 2 PA.size + 1 + 11 = Λ at h1 h2 ⊢
    have e1 : (24 * d + 39) * l.size * (l.depth + 1) ≤ (24 * d + 39) * l.size * (M + 1) :=
      Nat.mul_le_mul_left _ dl
    have e2 : (24 * d + 39) * r.size * (r.depth + 1) ≤ (24 * d + 39) * r.size * (M + 1) :=
      Nat.mul_le_mul_left _ dr
    rw [hlen] at hP hc ⊢
    nlinarith

end SH

open SH in
/-- **The count of the shared build**, any shape (`m = |L|`, `Λ = ⌊log₂ m⌋ + 1`). -/
theorem shBuild_cost (τ n : ℕ) (sh : WTree) (L : List Pt) (hlen : L.length = sh.size) :
    (shBuild τ n sh L).2 ≤ 4 * L.length * (Nat.log 2 L.length + 1) + 1 +
      (24 * (Nat.log 2 L.length + 1) + 39) * L.length * (sh.depth + 1) +
      (Nat.log 2 L.length + 1 + 11) * L.length + 3 * L.length + 1 := by
  have hs := msort_cost posLe L.length (Nat.log 2 L.length + 1) L
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hsz : ((msort posLe L.length L).1.map Prod.fst).toArray.size = L.length := by
    simp [msort_length]
  have hg := shGo_cost τ n (Nat.log 2 L.length + 1)
    ((msort posLe L.length L).1.map Prod.fst).toArray sh L hlen
  rw [hsz] at hg
  simp only [shBuild]
  omega

/-- **The whole balanced subtree** (TT's shape) of `m ≥ 1` keys: `≤ 150 m (⌊log₂ m⌋ + 1)²`
SO-model steps, every `τ`. -/
theorem shBuild_balW_cost (τ n : ℕ) (L : List Pt) (hm : 1 ≤ L.length) :
    (shBuild τ n (balW L.length) L).2 ≤ 150 * L.length * (Nat.log 2 L.length + 1) ^ 2 := by
  have h := shBuild_cost τ n (balW L.length) L (balW_size _ hm).symm
  have hd := balW_depth_le L.length (Nat.log 2 L.length + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hΛ : 1 ≤ Nat.log 2 L.length + 1 := by omega
  generalize (balW L.length).depth = D at h hd
  generalize Nat.log 2 L.length + 1 = Λ at h hd hΛ ⊢
  generalize L.length = m at h hm ⊢
  have e : (24 * Λ + 39) * m * (D + 1) ≤ (24 * Λ + 39) * m * (Λ + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (24 * Λ + 39) * m * (Λ + 1) = 24 * (m * Λ ^ 2) + 63 * (m * Λ) + 39 * m := by ring
  have e3 : 4 * m * Λ = 4 * (m * Λ) := by ring
  have e4 : (Λ + 11) * m = m * Λ + 11 * m := by ring
  have e5 : 150 * m * Λ ^ 2 = 150 * (m * Λ ^ 2) := by ring
  have y1 : m ≤ m * Λ := Nat.le_mul_of_pos_right m hΛ
  have y2 : m * Λ ≤ m * Λ ^ 2 := by
    rw [pow_two, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hΛ
  omega

end RangeLIS
