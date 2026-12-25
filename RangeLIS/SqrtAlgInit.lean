import RangeLIS.SqrtAlgAssign

/-!
# The √N structure, counted: preprocessing

Proofs. `initS b a` holds the state `initV a b` of `DynLIS/SpaceRebuild.lean` up to the unused cell `0` of `bt`
(`initS_spec`), and costs at most `initE n b` steps (`initS_cost`): `DynLIS` does not count its preprocessing.
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

/-! ### The tails after every block -/

/-- The tails tree after block `j`, by replaying one block after the other. -/
def tailsT (s : State) : ℕ → Ordnode ℤ
  | 0 => .nil
  | j + 1 => (treeReplay (blk s (j + 1)) (tailsT s j)).t

theorem foldl_buildStep_tailsT (s : State) : ∀ m,
    ((List.range m).foldl (buildStep s) ⟨.nil, [.nil], 0, 0⟩).cur = tailsT s m ∧
      ((List.range m).foldl (buildStep s) ⟨.nil, [.nil], 0, 0⟩).roots = (List.range (m + 1)).map (tailsT s)
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := foldl_buildStep_tailsT s m
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [buildStep]
    refine ⟨by rw [h1]; rfl, ?_⟩
    rw [h2, h1, List.range_succ (n := m + 1), List.map_append]
    rfl

theorem roots_eq (s : State) : (buildVersions s).roots = (List.range (numBlocks s + 1)).map (tailsT s) :=
  (foldl_buildStep_tailsT s _).2

theorem roots_getD (s : State) {j : ℕ} (hj : j ≤ numBlocks s) :
    (buildVersions s).roots.getD j .nil = tailsT s j := by
  rw [roots_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- The tails trees are valid and hold at most `n` values. -/
theorem tailsT_ok (s : State) {j : ℕ} (hj : j ≤ numBlocks s) :
    Ordnode.Valid (tailsT s j) ∧ Ordnode.size (tailsT s j) ≤ s.arr.length := by
  obtain ⟨h1, h2⟩ := (buildVersions_ok s).2.1 j hj
  rw [roots_getD s hj] at h1 h2
  refine ⟨h1, ?_⟩
  rw [size_eq_card h1, h2, ← lis_eq_card_patience]
  refine (lis_le_length _).trans ?_
  unfold DynLIS.vals
  exact (List.length_filterMap_le _ _).trans (List.length_take_le' _ _)

/-- The probe tree that `DynLIS` builds does not depend on the charge `cM`. -/
theorem buildTreeC_free (cM : ℕ) (a : Arr) (b : ℕ) (hb : 0 < b) (k : ℕ) :
    (buildTreeC cM ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.1 =
      (buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.1 ∧
    Ordnode.Valid (buildTreeC cM ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.2 ∧
      tset (buildTreeC cM ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.2 =
        (blk (initSO a b) k).toFinset := by
  have htt : TTRel (buildVersions (initSO a b)).roots (initSO a b).tails := ttRel_buildVersions (inv_initSO a b hb)
  have hbv : buildVersions ⟨b, a, [], ∅, 0⟩ = buildVersions (initSO a b) := buildVersions_congr _ _ rfl rfl
  have h := fun c => buildTreeC_fst c (initSO a b) (buildVersions (initSO a b)).roots k
    (htt.2 (k - 1)).1 (htt.2 (k - 1)).2
  have hc := fun c => buildTreeC_congr c ⟨b, a, [], ∅, 0⟩ (initSO a b) (buildVersions (initSO a b)).roots k rfl rfl
  rw [hbv, hc cM, hc 0]
  exact ⟨(h cM).1.trans (h 0).1.symm, (h cM).2⟩

/-! ### The blocks -/

/-- What preprocessing builds for the block with the cells `j b, …, (j + 1) b − 1`. -/
def builtOf (A : Array (Option ℤ)) (b : ℕ) (s : State) (j : ℕ) : Built :=
  let nd := (mkWin A (j * b) b).val
  let p := (buildTreeS (some nd) (blk s (j + 1)) (tailsT s j)).val
  ⟨nd, p.1, p.2, tailsT s (j + 1)⟩

/-- The steps for one block. -/
def blockE (n b : ℕ) : ℕ :=
  122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 + 3 * buildBound (cW b) b (3 * Nat.log 2 (n + 1) + 8) +
    3 * (b + b * (3 * (3 * Nat.log 2 (n + b + 1) + 9))) + b + 3

section Blocks

variable {A : Array (Option ℤ)} {b : ℕ} {s : State}

theorem cells_blk (hb : s.b = b) (ha : s.arr = A.toList) (j : ℕ) :
    (cellVals A (j * b) b).val = blk s (j + 1) := by
  rw [(cellVals_spec A b (j * b)).1]; unfold blk; rw [hb, ha]; rfl

theorem winOK_blk (hb : s.b = b) (ha : s.arr = A.toList) (j : ℕ) :
    WinOK (some (mkWin A (j * b) b).val) (blk s (j + 1)) (cW b) := by
  have := winOK_mkWin A (j * b) b
  rw [← (cellVals_spec A b (j * b)).1, cells_blk hb ha] at this
  exact this

theorem buildBlocks_val (hb : s.b = b) (ha : s.arr = A.toList) : ∀ cnt k,
    (buildBlocks A b k cnt (tailsT s k)).val = (List.range' k cnt).map (builtOf A b s)
  | 0, _ => rfl
  | cnt + 1, k => by
    have ih := buildBlocks_val hb ha cnt (k + 1)
    have h1 : (replayS (blk s (k + 1)) (tailsT s k) []).val.1 = tailsT s (k + 1) :=
      (replayS_spec (blk s (k + 1)) ⟨tailsT s k, [], 0, 0⟩ []).1
    simp only [buildBlocks, val_bind, val_pure, cells_blk hb ha, h1, ih, List.range'_succ, List.map_cons, builtOf]

theorem buildBlocks_cost (hb : s.b = b) (ha : s.arr = A.toList) : ∀ cnt k, k + cnt ≤ numBlocks s →
    (buildBlocks A b k cnt (tailsT s k)).cost ≤ cnt * blockE A.size b + 1
  | 0, _, _ => by simp [buildBlocks]
  | cnt + 1, k, h => by
    have ih := buildBlocks_cost hb ha cnt (k + 1) (by omega)
    have hn : s.arr.length = A.size := by rw [ha]; simp
    obtain ⟨h1, -, h2⟩ := replayS_spec (blk s (k + 1)) ⟨tailsT s k, [], 0, 0⟩ []
    simp only at h1 h2
    change _ = tailsT s (k + 1) at h1
    change _ ≤ 3 * ((treeReplay (blk s (k + 1)) (tailsT s k)).succs +
      (treeReplay (blk s (k + 1)) (tailsT s k)).work) + 1 at h2
    obtain ⟨v1, v2⟩ := tailsT_ok s (j := k) (by omega)
    rw [hn] at v2
    obtain ⟨-, -, -, -, -, -, -, l1, l2⟩ := lemma81 (blk s (k + 1)) (tailsT s k) v1
    have hl : (blk s (k + 1)).length ≤ b := hb ▸ blk_length_le s (k + 1)
    have l3 : (treeReplay (blk s (k + 1)) (tailsT s k)).work ≤
        b * (3 * (3 * Nat.log 2 (A.size + b + 1) + 9)) := by
      refine l2.trans (Nat.mul_le_mul hl ?_)
      have := Nat.log_mono_right (b := 2) (show Ordnode.size (tailsT s k) + (blk s (k + 1)).length + 1 ≤
        A.size + b + 1 by omega)
      omega
    have hm := mkWin_cost A (k * b) (le_refl b)
    obtain ⟨-, -, -, t4⟩ := buildTreeS_sim (winOK_blk hb ha k) (buildVersions s).roots
    simp only [Nat.add_sub_cancel] at t4
    rw [roots_getD s (by omega : k ≤ numBlocks s)] at t4
    have t5 := buildTreeC_cost (cW b) s (buildVersions s).roots (k + 1) b (3 * Nat.log 2 (A.size + 1) + 8) hl (by
      rw [Nat.add_sub_cancel, roots_getD s (by omega : k ≤ numBlocks s)]
      exact hgt_le_of_size v1 v2)
    simp only [buildBlocks, cost_bind, cost_tick, cost_pure, cells_blk hb ha, h1, (cellVals_spec A b (k * b)).2]
    rw [add_one_mul]
    generalize cnt * blockE A.size b = X at *
    unfold blockE
    generalize b * (3 * (3 * Nat.log 2 (A.size + b + 1) + 9)) = Y at *
    generalize 122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 = Z at *
    omega

end Blocks

/-! ### The keys -/

theorem keysS_val (A : Array (Option ℤ)) : ∀ (cnt i : ℕ) (t : Ordnode ℤ),
    (keysS A i cnt t).val = (List.range' i cnt).foldl (fun t i => match A.toList.getD i none with
      | some z => Ordnode.insert (z * (A.size : ℤ) + (i : ℤ)) t
      | none => t) t
  | 0, _, _ => rfl
  | cnt + 1, i, t => by
    rw [List.range'_succ, List.foldl_cons]
    cases hz : A.toList.getD i none with
    | none =>
      simp only [keysS, getD_toList, hz, val_bind]
      exact keysS_val A cnt (i + 1) t
    | some z =>
      simp only [keysS, getD_toList, hz, val_bind, insertS_eq, val_ofPair, insertC_fst]
      exact keysS_val A cnt (i + 1) _

theorem keysS_cost (A : Array (Option ℤ)) (N : ℕ) : ∀ (cnt i : ℕ) (t : Ordnode ℤ), Ordnode.Valid t →
    Ordnode.size t + cnt ≤ N → (keysS A i cnt t).cost ≤ cnt * (3 * Nat.log 2 (N + 1) + 10) + 1
  | 0, _, _, _, _ => by simp [keysS]
  | cnt + 1, i, t, ht, hs => by
    rw [add_one_mul]
    cases hz : A.toList.getD i none with
    | none =>
      have := keysS_cost A N cnt (i + 1) t ht (by omega)
      simp only [keysS, getD_toList, hz, cost_bind, cost_tick]
      omega
    | some z =>
      have h1 := Ordnode.insert.valid (z * (A.size : ℤ) + (i : ℤ)) ht
      have h2 : Ordnode.size (Ordnode.insert (z * (A.size : ℤ) + (i : ℤ)) t) ≤ Ordnode.size t + 1 := by
        rw [size_eq_card h1, tset_insert ht, size_eq_card ht]
        exact Finset.card_insert_le _ _
      have := keysS_cost A N cnt (i + 1) _ h1 (by omega)
      have h3 := insertC_cost (z * (A.size : ℤ) + (i : ℤ)) t
      have h4 := hgt_le_of_size ht (show Ordnode.size t ≤ N by omega)
      simp only [keysS, getD_toList, hz, cost_bind, cost_tick, insertS_eq, val_ofPair, cost_ofPair,
        insertC_fst]
      omega

/-! ### The state -/

theorem initS_val (b : ℕ) (a : Arr) : (initS b a).val =
    ⟨b, a.toArray,
      (none :: (List.range (blocks a.length b)).map (fun j => some (mkWin a.toArray (j * b) b).val)).toArray,
      (none :: (List.range (blocks a.length b)).map (fun j => (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).tr)).toArray,
      (.nil :: (List.range (blocks a.length b)).map (fun j => tailsT ⟨b, a, [], ∅, 0⟩ (j + 1))).toArray,
      (keysS a.toArray 0 a.length .nil).val,
      (.nil :: (List.range (blocks a.length b)).map
        (fun j => (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).bt)).toArray⟩ := by
  have h := buildBlocks_val (A := a.toArray) (b := b) (s := ⟨b, a, [], ∅, 0⟩) rfl rfl (blocks a.length b) 0
  change (buildBlocks _ _ _ _ .nil).val = _ at h
  rw [← List.range_eq_range'] at h
  simp only [initS, val_bind, val_toArrayL, val_mapL, val_pure, List.size_toArray, h, List.map_map]
  rfl

/-- **The state after preprocessing** holds a state of `DynLIS` with all its invariants. -/
theorem initS_spec {b : ℕ} (hb : 0 < b) (a : Arr) :
    ∃ v, SRel (initS b a).val v ∧ VOK v (initO a b).ts := by
  have hok := ok_initV a b 0 hb
  have hK : blocks a.length b = numBlocks ⟨b, a, [], ∅, 0⟩ := rfl
  have hK' : blocks a.length b = numBlocks (initSO a b) := rfl
  have hts : (initO a b).ts.s = initSO a b := rfl
  -- the trees of block `j + 1`
  have hbt : ∀ j < blocks a.length b,
      (∀ t, (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).tr = some t → t.WF) ∧
      (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).tr.map QTree.toP =
        (buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots (j + 1)).1.1 ∧
      Ordnode.Valid (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).bt ∧
      tset (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).bt = (blk (initSO a b) (j + 1)).toFinset := by
    intro j hj
    obtain ⟨t1, t2, t3, -⟩ := buildTreeS_sim (s := ⟨b, a, [], ∅, 0⟩) (k := j + 1)
      (winOK_blk (A := a.toArray) (b := b) (s := ⟨b, a, [], ∅, 0⟩) rfl rfl j)
      (buildVersions ⟨b, a, [], ∅, 0⟩).roots
    obtain ⟨f1, f2, f3⟩ := buildTreeC_free (cW b) a b hb (j + 1)
    rw [Nat.add_sub_cancel, roots_getD _ (by rw [← hK]; omega)] at t1 t2 t3
    refine ⟨t1, t2.trans f1, ?_, ?_⟩
    · change Ordnode.Valid (buildTreeS _ _ _).val.2
      rw [t3]; exact f2
    · change tset (buildTreeS _ _ _).val.2 = _
      rw [t3]; exact f3
  have hget : ∀ {α : Type} (d : α) (f : ℕ → α) (j : ℕ), j < blocks a.length b →
      (d :: (List.range (blocks a.length b)).map f).getD (j + 1) d = f j := by
    intro α d f j hj
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  refine ⟨{ initV a b 0 with bt := (initS b a).val.bt.toList }, ?_, ?_⟩
  · rw [initS_val]
    refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · change (List.range (blocks a.length b + 1)).map (fun k => if k = 0 then none else
        (buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.1) = _
      unfold treesL
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      refine congrArg (List.cons _) (List.map_congr_left fun j hj => ?_)
      exact ((hbt j (List.mem_range.1 hj)).2.1).symm
    · change (buildVersions ⟨b, a, [], ∅, 0⟩).roots = _
      rw [roots_eq, ← hK, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    · change (List.range a.length).foldl _ _ = (keysS a.toArray 0 a.length .nil).val
      rw [keysS_val, List.range_eq_range']
      rfl
    · intro k t hk
      rw [getD_toList] at hk
      cases k with
      | zero => simp at hk
      | succ j =>
        by_cases hj : j < blocks a.length b
        · rw [hget none _ j hj] at hk
          exact (hbt j hj).1 t hk
        · rw [List.getD_eq_default _ _ (by simp; omega)] at hk
          cases hk
    · intro k h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [getD_toList]
      exact hget none (fun j => some (mkWin a.toArray (j * b) b).val) j (by simpa using h2)
    · simp
  · refine ⟨⟨hok.q.b, hok.q.arr, hok.q.trees, hok.q.inv, hok.q.tree, hok.q.tt⟩, ?_, hok.wkv, hok.wks, hok.hW⟩
    change BTRel (initS b a).val.bt.toList (initSO a b)
    rw [initS_val]
    refine ⟨by simp [← hK'], fun k h1 h2 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < blocks a.length b := by rw [hK']; omega
    have e := hget Ordnode.nil (fun j => (builtOf a.toArray b ⟨b, a, [], ∅, 0⟩ j).bt) j hj
    simp only [e]
    exact (hbt j hj).2.2

/-- The steps of preprocessing. -/
def initE (n b : ℕ) : ℕ :=
  blocks n b * blockE n b + 8 * blocks n b + n * (3 * Nat.log 2 (n + 1) + 11) + 20

theorem initS_cost (b : ℕ) (a : Arr) : (initS b a).cost ≤ initE a.length b := by
  have h := buildBlocks_cost (A := a.toArray) (b := b) (s := ⟨b, a, [], ∅, 0⟩) rfl rfl (blocks a.length b) 0
    (by rw [Nat.zero_add]; exact le_rfl)
  change (buildBlocks _ _ _ _ .nil).cost ≤ _ at h
  have hv := buildBlocks_val (A := a.toArray) (b := b) (s := ⟨b, a, [], ∅, 0⟩) rfl rfl (blocks a.length b) 0
  change (buildBlocks _ _ _ _ .nil).val = _ at hv
  have hl : (buildBlocks a.toArray b 0 (blocks a.length b) .nil).val.length = blocks a.length b := by
    rw [hv]; simp
  have hk := keysS_cost a.toArray a.length a.length 0 .nil Ordnode.valid_nil (by simp)
  simp only [List.size_toArray] at h
  simp only [initS, cost_bind, cost_tick, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, cost_pure,
    List.size_toArray, List.length_cons, List.length_map, hl]
  unfold initE
  have e : a.length * (3 * Nat.log 2 (a.length + 1) + 11) =
      a.length * (3 * Nat.log 2 (a.length + 1) + 10) + a.length := by ring
  rw [e]
  omega

end RangeLIS.SqrtAlg
