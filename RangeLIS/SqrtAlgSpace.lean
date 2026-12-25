import RangeLIS.SqrtAlgSpaceDefs
import RangeLIS.SqrtAlgBal

/-!
# The space of the √N structure in every state: `O(n L + (n / b) · LIS)` cells

Definitions: `RangeLIS/SqrtAlgSpaceDefs.lean`. After any assignments, with no rebuilds, a state with blocks of `b` cells has at
most `C (n + 1) L + 2 (n / b) · LIS(A)` cells, `A` the current array (`sqrtAlgB_cells`): the blocks have `O(b L)` cells each, and the
tree of tails after block `k` has as many nodes as the LIS of the first `k` blocks. This is the space of Theorem 11.1 of
`sqrt-lis`, `O(N + √N · LIS(A))`, up to the logarithm in the first term, which the wavelet trees cost.
-/

namespace RangeLIS

open Steps

/-! ### One block -/

theorem wavBuild_cells : ∀ (d w lo : ℕ) (L : List ℕ), w ≤ 2 ^ d →
    (wavBuild lo w L).val.cells ≤ 4 * L.length * (d + 1) + 1
  | d, w, lo, [], _ => by
    rw [(Wav.wavBuild_nil lo w).1]; simp [WavTree.cells]
  | 0, w, lo, x :: L, hw => by
    rw [wavBuild]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, show w ≤ 1 by simpa using hw, val_bind, val_pure,
      WavTree.cells]
    omega
  | d + 1, w, lo, x :: L, hw => by
    rw [wavBuild]
    by_cases h1 : w ≤ 1
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h1, val_bind, val_pure, WavTree.cells]
      omega
    · rw [pow_succ] at hw
      have a1 := wavBuild_cells d (w / 2) lo ((x :: L).filter fun y => decide (y < lo + w / 2)) (by omega)
      have b1 := wavBuild_cells d (w - w / 2) (lo + w / 2)
        ((x :: L).filter fun y => decide (lo + w / 2 ≤ y)) (by omega)
      have hs := len_filter_split (x :: L) (fun _ => true) (fun y => decide (y < lo + w / 2))
        (fun y => decide (lo + w / 2 ≤ y))
        (fun y _ => by by_cases h : y < lo + w / 2 <;> simp [h]; omega)
        (fun y _ => by simp only [decide_eq_true_eq]; omega)
      rw [List.filter_eq_self.2 (fun _ _ => rfl)] at hs
      have c2 := (Wav.lowS_cost (lo + w / 2) (x :: L) 0).2
      have hp : 1 ≤ (x :: L).length := by simp
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h1, val_bind, val_pure, val_toArrayL, val_filterL,
        WavTree.cells, List.size_toArray, c2]
      generalize (x :: L).length = m at *
      generalize ((x :: L).filter fun y => decide (y < lo + w / 2)).length = m1 at *
      generalize ((x :: L).filter fun y => decide (lo + w / 2 ≤ y)).length = m2 at *
      have e : 4 * m * (d + 1 + 1) = 4 * m1 * (d + 1) + 4 * m2 * (d + 1) + 4 * m := by rw [hs]; ring
      omega

theorem wBuild_cells (a : Arr) : (wBuild a).val.tree.cells ≤ 4 * a.length * (Nat.log 2 a.length + 3) + 1 := by
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  have h := wavBuild_cells (Nat.log 2 a.length + 2) (a.length + 2) 0
    (fillS (a.length + 1) (sKernel a).1.1 0 a.length).val (by
      have h1 := Nat.one_le_two_pow (n := Nat.log 2 a.length)
      rw [Nat.succ_eq_add_one, pow_succ] at hn
      rw [pow_add]; omega)
  rw [(Wav.fillS_cost _ _ _ _).2] at h
  rw [wBuild_val]; exact h

namespace SqrtAlg

open DynLIS

theorem mkWin_cells (A : Array (Option ℤ)) (lo b : ℕ) :
    (mkWin A lo b).val.cells ≤ 13 * b * (Nat.log 2 b + 1) + 2 := by
  have h := mkWin_holds A lo b
  have hl := BlockCapCost.cellPts_length_le A b lo
  have h1 := wBuild_cells ((keySort (cellPts A lo b).val).map fun p => (some (p.1 : ℤ) : Option ℤ))
  rw [← h.idx_eq, List.length_map, (keySort_perm _).length_eq] at h1
  have h2 : (mkWin A lo b).val.keys.size = (cellPts A lo b).val.length := by
    rw [h.keys_eq]; simp [nodeKeys, (keySort_perm _).length_eq]
  unfold WinNode.cells
  rw [h2]
  generalize (cellPts A lo b).val.length = m at *
  have h3 : Nat.log 2 m ≤ Nat.log 2 b := Nat.log_mono_right hl
  have h4 : 4 * m * (Nat.log 2 m + 3) ≤ 4 * b * (Nat.log 2 b + 3) := by gcongr
  have h5 : b ≤ b * (Nat.log 2 b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e1 : 4 * b * (Nat.log 2 b + 3) = 4 * (b * (Nat.log 2 b + 1)) + 8 * b := by ring
  have e2 : 13 * b * (Nat.log 2 b + 1) = 13 * (b * (Nat.log 2 b + 1)) := by ring
  omega

theorem cellsO_eq : ∀ {t : Ordnode ℤ}, t.Sized → cellsO t = 2 * Ordnode.size t + 1
  | .nil, _ => rfl
  | .node s l y r, h => by
    have h1 := cellsO_eq h.2.1
    have h2 := cellsO_eq h.2.2
    have h4 : Ordnode.size (.node s l y r) = Ordnode.size l + Ordnode.size r + 1 := h.1
    simp only [cellsO, h1, h2, h4]; omega

theorem qcells_eq : ∀ t : QTree, t.cells + 1 = 2 * t.toP.leaves.length
  | .leaf _ _ => rfl
  | .node _ _ _ _ l r => by
    have h1 := qcells_eq l
    have h2 := qcells_eq r
    simp only [QTree.cells, QTree.toP, PTree.leaves, List.length_map, List.length_append]; omega

/-! ### The cells number 0, which are never used -/

/-- The unused cells of the arrays are empty. -/
structure Zero (S : SqState) : Prop where
  idx : S.idx.getD 0 none = none
  trees : S.trees.getD 0 none = none
  bt : S.bt.getD 0 .nil = .nil

theorem addRecsS_zero (idx : Array (Option WinNode)) (bt : Array (Ordnode ℤ)) (del : Bool) :
    ∀ (rs : List (ℕ × ℤ × WithTop ℤ)) (ts : Array (Option QTree)),
      (addRecsS idx bt del rs ts).val.getD 0 none = ts.getD 0 none
  | [], _ => rfl
  | r :: rs, ts => by
    simp only [addRecsS, val_bind]
    split
    · exact addRecsS_zero idx bt del rs ts
    · simp only [val_bind, val_writeA]
      rw [addRecsS_zero idx bt del rs, getD_set_ne' _ (Nat.succ_ne_zero _)]

theorem phaseS_zero {S : SqState} (h : Zero S) (x : ℕ) (new : Option ℤ) : Zero (phaseS S x new).val := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [phaseS, val_bind, val_pure, val_writeA]
    rw [getD_set_ne' _ (Nat.succ_ne_zero _)]; exact h.idx
  · simp only [phaseS, val_bind, val_pure, val_writeA]
    rw [getD_set_ne' _ (Nat.succ_ne_zero _), addRecsS_zero]; exact h.trees
  · simp only [phaseS, val_bind, val_pure, val_writeA]
    rw [getD_set_ne' _ (Nat.succ_ne_zero _)]; exact h.bt

theorem half1S_zero {S : SqState} (h : Zero S) (x : ℕ) (y : Option ℤ) : Zero (half1S S x y).val := by
  have h' : ∀ wk, Zero ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩ := fun _ => ⟨h.idx, h.trees, h.bt⟩
  cases y <;> cases ho : (S.arr.getD x none).isSome <;>
    simp only [half1S, ho, val_bind, val_pure, Bool.false_eq_true, ↓reduceIte] <;>
    first
      | exact h' _
      | exact phaseS_zero (h' _) x none

theorem half2S_zero {T : SqState} (h : Zero T) (n : ℤ) (x : ℕ) (old y : Option ℤ) : Zero (half2S n T x old y).val := by
  have key : ∀ {T : SqState}, Zero T → ∀ wk, Zero ⟨T.b, T.arr, T.idx, T.trees, T.vers, wk, T.bt⟩ :=
    fun h _ => ⟨h.idx, h.trees, h.bt⟩
  cases y <;> cases old <;>
    simp only [half2S, Option.isSome_none, Option.isSome_some, val_bind, val_pure, Bool.false_eq_true, ↓reduceIte] <;>
    first
      | exact key h _
      | exact key (phaseS_zero h x _) _
      | (split_ifs <;> exact key (phaseS_zero h x _) _)

theorem assignS_zero {S : SqState} (h : Zero S) (x : ℕ) (y : Option ℤ) : Zero (assignS S x y).val := by
  rw [assignS_eq, val_bind]
  by_cases hx : x < S.arr.size
  · rw [if_pos hx, val_bind]
    exact half2S_zero (half1S_zero h x y) _ x _ y
  · rw [if_neg hx]; exact h

theorem initS_zero (b : ℕ) (a : Arr) : Zero (initS b a).val := by
  rw [initS_val]
  refine ⟨?_, ?_, ?_⟩ <;> simp [getD_toList]

theorem run_zero (b : ℕ) (a : Arr) (ops : List (ℕ × Option ℤ)) : Zero ((sqrtAlgB b).run a ops) := by
  have key : ∀ (ops : List (ℕ × Option ℤ)) {S : SqState}, Zero S →
      Zero (ops.foldl (fun s po => (assignS s po.1 po.2).val) S) := by
    intro ops
    induction ops with
    | nil => exact fun h => h
    | cons o ops ih => exact fun h => ih (assignS_zero h o.1 o.2)
  exact key ops (initS_zero b a)

/-! ### All blocks -/

theorem sum_le {α : Type} (f : α → ℕ) (c : ℕ) (d : α) (A : Array α) (h : ∀ k < A.size, f (A.getD k d) ≤ c) :
    (A.toList.map f).sum ≤ A.size * c := by
  have h1 : ∀ y ∈ A.toList.map f, y ≤ c := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have := h k (by simpa using hk)
    rwa [getD_toList, List.getD_eq_getElem _ _ hk] at this
  have := List.sum_le_card_nsmul _ c h1
  simpa using this

/-- **The cells of a reachable state**, block by block. -/
theorem Reach.cells {S : SqState} {a : Arr} {b : ℕ} (h : Reach S a b) (hz : Zero S) :
    S.cells ≤ 3 * a.length + 2 + (blocks a.length b + 1) *
      (13 * b * (Nat.log 2 b + 1) + 4 * b + 2 * DynLIS.lis (DynLIS.vals a) + 8) := by
  obtain ⟨e1, e2, hb⟩ := h.fields
  obtain ⟨v, ts, h1, h2, h3, h4⟩ := h
  have hK : numBlocks ts.s = blocks a.length b := by unfold numBlocks blocks; rw [h3, h4]
  have hbl : ∀ j, (blk ts.s j).length ≤ b := fun j => h4 ▸ blk_length_le ts.s j
  -- the sizes of the arrays
  have s1 : S.idx.size = blocks a.length b + 1 := by rw [h1.isz, e1, e2]
  have s2 : S.trees.size = blocks a.length b + 1 := by
    have := h2.q.tree.len
    rw [← h2.q.trees, h1.trees, hK] at this
    simpa [treesL] using this
  have s3 : S.vers.size = blocks a.length b + 1 := by
    have := h2.q.tt.1
    rw [h2.q.inv.len, h1.vers, hK] at this
    simpa using this
  have s4 : S.bt.size = blocks a.length b + 1 := by
    have := h2.bt.1
    rw [h1.bt, hK] at this
    simpa using this
  have t1 := sum_le (cellsOpt WinNode.cells) (13 * b * (Nat.log 2 b + 1) + 3) none S.idx (fun k hk => by
    rcases k with _ | k
    · rw [hz.idx]; simp [cellsOpt]
    · rw [h1.idx (k + 1) (by omega) (by rw [e1, e2]; omega), e1]
      have := mkWin_cells S.arr ((k + 1 - 1) * b) b
      simp only [cellsOpt]; omega)
  have t2 := sum_le (cellsOpt QTree.cells) (2 * b + 1) none S.trees (fun k hk => by
    rcases k with _ | k
    · rw [hz.trees]; simp [cellsOpt]
    · have ho := h2.q.tree.ok (k + 1) (by omega) (by omega)
      rw [← h2.q.trees, h1.trees, treesL_getD] at ho
      cases ht : S.trees.getD (k + 1) none with
      | none => simp [cellsOpt]
      | some t =>
        rw [ht] at ho
        have h5 := ho.2.2.1
        have h6 := qcells_eq t
        have h7 : t.toP.leaves.length ≤ b := by
          rw [h5, List.length_map, Finset.length_sort]
          exact Finset.card_image_le.trans ((List.toFinset_card_le _).trans (hbl _))
        simp only [cellsOpt]; omega)
  have t3 := sum_le (fun t => 1 + cellsO t) (2 * DynLIS.lis (DynLIS.vals a) + 2) .nil S.vers (fun k hk => by
    obtain ⟨h5, h6⟩ := h2.q.tt.2 k
    show 1 + cellsO _ ≤ _
    rw [getD_toList, ← h1.vers, cellsO_eq h5.sz, size_eq_card h5, h6, h2.q.inv.tails k (by omega), ← lis_eq_card_patience]
    have h7 : DynLIS.lis (DynLIS.vals (ts.s.arr.take (k * ts.s.b))) ≤ DynLIS.lis (DynLIS.vals a) := by
      rw [h3]; exact lis_mono ((List.take_sublist _ _).filterMap _)
    omega)
  have t4 := sum_le (fun t => 1 + cellsO t) (2 * b + 2) .nil S.bt (fun k hk => by
    rcases k with _ | k
    · rw [hz.bt]; simp [cellsO]
    · obtain ⟨h5, h6⟩ := h2.bt.2 (k + 1) (by omega) (by omega)
      show 1 + cellsO _ ≤ _
      rw [getD_toList, ← h1.bt, cellsO_eq h5.sz, size_eq_card h5, h6]
      have := (List.toFinset_card_le (blk ts.s (k + 1))).trans (hbl _)
      omega)
  have t5 : cellsO S.wk ≤ 2 * a.length + 1 := by
    rw [← h1.wk, cellsO_eq h2.wkv.sz, size_eq_card h2.wkv, h2.wks]
    have := card_keysOf_le ts.s.arr
    rw [congrArg List.length h3] at this
    omega
  rw [s1] at t1; rw [s2] at t2; rw [s3] at t3; rw [s4] at t4
  unfold SqState.cells
  rw [e2]
  generalize blocks a.length b + 1 = K at *
  have e : K * (13 * b * (Nat.log 2 b + 1) + 4 * b + 2 * DynLIS.lis (DynLIS.vals a) + 8) =
      K * (13 * b * (Nat.log 2 b + 1) + 3) + K * (2 * b + 1) + K * (2 * DynLIS.lis (DynLIS.vals a) + 2) +
        K * (2 * b + 2) := by ring
  rw [e]
  omega

end SqrtAlg

open SqrtAlg

/-- **Space for every block length** `1 ≤ b ≤ n + 1`, in every state, for the current array `opsApply a ops`. -/
theorem sqrtAlgB_cells {b : ℕ} (a : Arr) (hb : 1 ≤ b) (hbn : b ≤ a.length + 1) (ops : List (ℕ × Option ℤ)) :
    SqState.cells ((sqrtAlgB b).run a ops) ≤ 90 * (a.length + 1) * (Nat.log 2 (a.length + 2) + 1) +
      2 * (a.length / b) * lis (vals (opsApply a ops)) := by
  have h := (sqrtAlgB_reach hb a ops).cells (run_zero b a ops)
  have hl := logs_of hb hbn
  have h1 := blocks_le a.length hb
  have hlis : DynLIS.lis (DynLIS.vals (opsApply a ops)) ≤ a.length := by
    refine (DynLIS.lis_le_length _).trans ?_
    unfold DynLIS.vals
    exact (List.length_filterMap_le _ _).trans (opsApply_len a ops).le
  change _ ≤ _ + 2 * (a.length / b) * DynLIS.lis (DynLIS.vals (opsApply a ops))
  rw [opsApply_len] at h
  generalize DynLIS.lis (DynLIS.vals (opsApply a ops)) = l at *
  have h6 := hl.l6
  have hL := hl.L1
  have hd := Nat.div_mul_le_self a.length b
  generalize Nat.log 2 (a.length + 2) + 1 = L at *
  generalize a.length = n at *
  refine h.trans ?_
  have hq : n / b ≤ n := Nat.div_le_self _ _
  calc 3 * n + 2 + (blocks n b + 1) * (13 * b * (Nat.log 2 b + 1) + 4 * b + 2 * l + 8)
      ≤ 3 * n + 2 + (n / b + 2) * (13 * b * L + 4 * b + 2 * l + 8) := by
        have h7 : Nat.log 2 b + 1 ≤ L := h6
        have h8 : blocks n b + 1 ≤ n / b + 2 := by omega
        gcongr
    _ = 3 * n + 2 + 13 * ((n / b * b + 2 * b) * L) + 4 * (n / b * b + 2 * b) + 2 * (n / b) * l + 4 * l + 8 * (n / b) +
        16 := by ring
    _ ≤ 3 * n + 2 + 13 * ((3 * (n + 1)) * L) + 4 * (3 * (n + 1)) + 2 * (n / b) * l + 4 * n + 8 * n + 16 := by
        gcongr <;> omega
    _ ≤ 39 * ((n + 1) * L) + 30 * (n + 1) + 2 * (n / b) * l := by
        have : 13 * ((3 * (n + 1)) * L) = 39 * ((n + 1) * L) := by ring
        omega
    _ ≤ _ := by
        have : n + 1 ≤ (n + 1) * L := Nat.le_mul_of_pos_right _ hL
        have e : 90 * (n + 1) * L = 90 * ((n + 1) * L) := by ring
        rw [e]; omega

/-- **Space with balanced blocks**, in every state: `90 (n + 1) L + 2 ⌊√n⌋ · LIS` cells. -/
theorem balAlg_cells (a : Arr) (ops : List (ℕ × Option ℤ)) :
    SqState.cells (balAlg.run a ops) ≤ 90 * (a.length + 1) * (Nat.log 2 (a.length + 2) + 1) +
      2 * Nat.sqrt a.length * lis (vals (opsApply a ops)) := by
  rw [balAlg_run]
  refine (sqrtAlgB_cells a (balLen_pos _) (balLen_le _) ops).trans ?_
  have := div_balLen_sqrt a.length
  gcongr

end RangeLIS
