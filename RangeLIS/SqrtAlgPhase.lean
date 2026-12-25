import RangeLIS.SqrtAlgWave
import RangeLIS.BlockCapInv

/-!
# The √N structure, counted: phases

Proofs. `SRel S v`: the arrays of `S` hold the lists of the state `v` of `DynLIS/SpaceRebuild.lean` (the structure
without ghost fields), and `idx` holds for every block the node over its current cells. One phase keeps this relation
and costs at most three times what `phaseV` charges, when a window query is charged `cW b` and the rebuild of a
block `phaseE n b` steps (`phaseS_spec`).
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

/-- The node of every block is the node over its current cells. -/
def IdxOK (idx : Array (Option WinNode)) (A : Array (Option ℤ)) (b : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ blocks A.size b → idx.getD k none = some (mkWin A ((k - 1) * b) b).val

/-- `S` holds the state `v`. -/
structure SRel (S : SqState) (v : VState) : Prop where
  b : v.b = S.b
  arr : v.arr = S.arr.toList
  trees : v.trees = treesL S.trees
  vers : v.vers = S.vers.toList
  wk : v.wk = S.wk
  bt : v.bt = S.bt.toList
  wf : TreesWF S.trees
  idx : IdxOK S.idx S.arr S.b
  isz : S.idx.size = blocks S.arr.size S.b + 1

theorem winOK_of_idx {idx : Array (Option WinNode)} {A : Array (Option ℤ)} {s : State}
    (ha : s.arr = A.toList) {k : ℕ} (h : idx.getD k none = some (mkWin A ((k - 1) * s.b) s.b).val) :
    WinOK (idx.getD k none) (blk s k) (cW s.b) := by
  rw [h]; unfold blk; rw [ha]; exact winOK_mkWin A _ _

theorem getD_set_ne' {α : Type} (A : Array α) {i j : ℕ} (h : i ≠ j) (a d : α) :
    (A.setIfInBounds i a).getD j d = A.getD j d := by
  rw [getD_toList, getD_toList, Array.toList_setIfInBounds, List.getD_eq_getElem?_getD, List.getElem?_set_ne h,
    ← List.getD_eq_getElem?_getD]

theorem getD_set_eq' {α : Type} (A : Array α) {i : ℕ} (h : i < A.size) (a d : α) :
    (A.setIfInBounds i a).getD i d = a := by
  rw [getD_toList, Array.toList_setIfInBounds, List.getD_eq_getElem?_getD,
    List.getElem?_set_self (by simpa using h)]
  rfl

/-- The node of a block that does not contain the cell `x` stays right when `x` changes. -/
theorem mkWin_set {A : Array (Option ℤ)} {x b j : ℕ} (new : Option ℤ) (h1 : 1 ≤ j)
    (hj : j ≠ x / b + 1) :
    mkWin (A.setIfInBounds x new) ((j - 1) * b) b = mkWin A ((j - 1) * b) b := by
  apply mkWin_congr
  intro i h2 h3
  refine getD_set_ne' A (fun e => hj ?_) new none
  subst e
  have : x / b = j - 1 := by
    apply Nat.div_eq_of_lt_le h2
    calc x < (j - 1) * b + b := h3
      _ = (j - 1).succ * b := (Nat.succ_mul _ _).symm
  omega

/-- What a phase pays beside the steps counted by `phaseV`: the touched values of the two replays are looked up in
two trees (twice), the node of the block is built, its cells are read twice. -/
def phaseE (n b : ℕ) : ℕ :=
  8 * b * (6 * Nat.log 2 (n + b + 1) + 19) + 122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 + 2 * b + 20

/-- **One phase.** -/
theorem phaseS_spec {S : SqState} {v : VState} (h : SRel S v) (hb : 0 < S.b) {x : ℕ} (hx : x < S.arr.size)
    (hT : Ordnode.Valid (v.vers.getD (x / S.b) .nil))
    (hsz : Ordnode.size (v.vers.getD (x / S.b) .nil) ≤ S.arr.size)
    (htl : S.trees.size = blocks S.arr.size S.b + 1) (new : Option ℤ) :
    SRel (phaseS S x new).val (phaseV (cW S.b) (phaseE S.arr.size S.b) v x new).1 ∧
      (phaseS S x new).cost ≤ 3 * (phaseV (cW S.b) (phaseE S.arr.size S.b) v x new).2 := by
  obtain ⟨vb, varr, vtrees, vvers, vwk, vbt, per, sin, alo, pea, rew⟩ := v
  obtain ⟨b, A, idx, trees, vers, vwk, bt⟩ := S
  obtain ⟨h1, h2, h3, h4, h5, h6, hwf, hidx, hisz⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 hwf hidx hisz hb hx hT hsz htl ⊢
  subst h1 h2 h3 h4 h5 h6
  set v : VState := ⟨vb, A.toList, treesL trees, vers.toList, vwk, bt.toList, per, sin, alo, pea, rew⟩ with hv
  set k := x / vb with hk
  set T := vers.toList.getD k Ordnode.nil with hTd
  set A' := A.setIfInBounds x new with hA'
  have hAs : A'.size = A.size := by simp [hA']
  set r : Replayed := (replayR (coreS v) T x new).1 with hr
  have rb : r.s.b = vb := rfl
  have ra : r.s.arr = A'.toList := by rw [hA', Array.toList_setIfInBounds]; rfl
  have rk : r.k₀ = k + 1 := rfl
  have rdel : r.del = new.isNone := rfl
  have hK : blocks A'.size vb = numBlocks r.s := by unfold blocks numBlocks; rw [ra, rb]; simp
  have hkK : k + 1 ≤ blocks A.size vb := by
    exact div_add_one_le_numBlocks hb hx
  -- the cells of the block, before and after
  set lo := blk (coreS v) (k + 1) with hlo
  set ln := blk r.s (k + 1) with hln
  have e1 : (cellVals A (k * vb) vb).val = lo := (cellVals_spec A vb (k * vb)).1
  have e2 : (cellVals A' (k * vb) vb).val = ln := by
    rw [(cellVals_spec A' vb (k * vb)).1, hln]; unfold blk; rw [ra]; rfl
  have llo : lo.length ≤ vb := blk_length_le _ _
  have lln : ln.length ≤ vb := blk_length_le r.s _
  -- the two replays
  obtain ⟨o1, -, o3⟩ := replayS_spec lo ⟨T, [], 0, 0⟩ []
  obtain ⟨n1, -, n3⟩ := replayS_spec ln ⟨T, [], 0, 0⟩ (replayS lo T []).val.2
  simp only at o1 o3 n1 n3
  have ol := replayS_length lo T []
  have nl := replayS_length ln T (replayS lo T []).val.2
  obtain ⟨-, -, ot⟩ := replayS_touched lo T [] hT
  obtain ⟨-, ns, nt⟩ := replayS_touched ln T (replayS lo T []).val.2 hT
  set ev := (replayS ln T (replayS lo T []).val.2).val.2 with hev
  change _ = (treeReplay lo T).t at o1
  change _ = (treeReplay ln T).t at n1
  change _ ≤ 3 * ((treeReplay lo T).succs + (treeReplay lo T).work) + 1 at o3
  change _ ≤ 3 * ((treeReplay ln T).succs + (treeReplay ln T).work) + 1 at n3
  obtain ⟨vo, -, so, -, -, co, -⟩ := lemma81 lo T hT
  obtain ⟨vn, -, sn, -, -, cn, -⟩ := lemma81 ln T hT
  have hgt_of : ∀ {t : Ordnode ℤ} {c d : Finset ℤ}, Ordnode.Valid t → tset t = (tset T \ d) ∪ c → c.card ≤ vb →
      hgt t ≤ 3 * Nat.log 2 (A.size + vb + 1) + 8 := by
    intro t c d ht he hc
    refine hgt_le_of_size ht ?_
    rw [size_eq_card ht, he]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hc)
    refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
    rw [← size_eq_card hT]; exact hsz
  have ho := hgt_of vo so (co.trans llo)
  have hn := hgt_of vn sn (cn.trans lln)
  -- the pair
  obtain ⟨up, dn⟩ := net_diff (netOK_lemma81 lo hT) (netOK_lemma81 ln hT)
  have hall : ∀ z, z ∉ ev → (z ∈ tset (treeReplay ln T).t ↔ z ∈ tset (treeReplay lo T).t) := by
    intro z hz
    have a := nt z hz
    have b := ot z (fun h => hz (ns h))
    rw [n1] at a; rw [o1] at b
    exact a.trans b.symm
  have hud : ∀ {t t' : Ordnode ℤ}, Ordnode.Valid t → Ordnode.Valid t' → (∀ z, z ∉ ev → (z ∈ tset t ↔ z ∈ tset t')) →
      (minDiffS t t' ev).val = (tset t \ tset t').min := by
    intro t t' ht ht' hz
    rw [minDiffS_val ht ht']
    congr 1
    refine Finset.filter_true_of_mem fun z hz' => ?_
    by_contra hc
    rw [Finset.mem_sdiff] at hz'
    exact hz'.2 ((hz z hc).1 hz'.1)
  set α := (minDiffS (if new.isNone then (treeReplay lo T).t else (treeReplay ln T).t)
    (if new.isNone then (treeReplay ln T).t else (treeReplay lo T).t) ev) with hα
  set β := (minDiffS (if new.isNone then (treeReplay ln T).t else (treeReplay lo T).t)
    (if new.isNone then (treeReplay lo T).t else (treeReplay ln T).t) ev) with hβ
  have hαc : α.cost ≤ ev.length * (2 * (3 * Nat.log 2 (A.size + vb + 1) + 8) + 3) + 1 := by
    apply minDiffS_cost <;> split_ifs <;> assumption
  have hβc : β.cost ≤ ev.length * (2 * (3 * Nat.log 2 (A.size + vb + 1) + 8) + 3) + 1 := by
    apply minDiffS_cost <;> split_ifs <;> assumption
  have hpair : r.pair = match α.val with
      | ⊤ => none
      | (a : ℤ) => some (a, β.val) := by
    have hrp : r.pair = match (if new.isNone then tset (treeReplay lo T).t \ tset (treeReplay ln T).t
          else tset (treeReplay ln T).t \ tset (treeReplay lo T).t).min with
        | ⊤ => none
        | (a : ℤ) => some (a, (if new.isNone then tset (treeReplay ln T).t \ tset (treeReplay lo T).t
          else tset (treeReplay lo T).t \ tset (treeReplay ln T).t).min) := by
      rw [← up, ← dn]; rfl
    rw [hrp, hα, hβ]
    cases hd : new.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hud vn vo hall, hud vo vn (fun z hz => (hall z hz).symm)]
    · simp only [↓reduceIte]
      rw [hud vn vo hall, hud vo vn (fun z hz => (hall z hz).symm)]
  -- the wave
  have hmk : ∀ j, 1 ≤ j → j ≠ k + 1 → mkWin A' ((j - 1) * vb) vb = mkWin A ((j - 1) * vb) vb :=
    fun j h1 hj => mkWin_set new h1 hj
  obtain ⟨w1, w2⟩ := waveS_sim (cM := cW vb) (S := ⟨vb, A', idx, trees, vers, vwk, bt⟩) (cs := coreC v) (r := r)
    (α := α.val) (β := β.val) rb ra (fun j h1 h2 => by
      rw [rk] at h1
      refine winOK_of_idx (s := r.s) ra ?_
      change _ = some (mkWin A' ((j - 1) * vb) vb).val
      rw [hmk j (by omega) (by omega)]
      exact hidx j (by omega) (by rw [← hAs, hK]; exact h2)) hwf rfl rfl rfl hpair
  rw [rdel, rk] at w1 w2
  set W := waveC (cW vb) (coreC v) r with hW
  set nd := (mkWin A' (k * vb) vb).val with hnd
  have hndc := mkWin_cost A' (k * vb) (le_refl vb)
  set idx' := idx.setIfInBounds (k + 1) (some nd) with hidx'
  have hidxOK : IdxOK idx' A' vb := by
    intro j h1 h2
    rw [hAs] at h2
    by_cases hj : j = k + 1
    · subst hj
      rw [hidx', getD_set_eq' _ (by omega)]; rfl
    · rw [hidx', getD_set_ne' _ (Ne.symm hj), hmk j h1 hj]
      exact hidx j h1 h2
  -- the changes
  obtain ⟨a1, a2, a3⟩ := addRecsS_spec (cM := cW vb) (idx := idx') (bt := bt) (s := r.s) new.isNone W.1 trees 0 hwf
    (fun c _ hc => winOK_of_idx (s := r.s) ra (hidxOK (c.1 + 1) (by omega) (by rw [hAs]; omega)))
  obtain ⟨c1, c2⟩ := changesS_spec new.isNone W.1 vers 0
  set tt := W.1.foldl (gStep new.isNone) (vers.toList, 0) with htt
  set q := W.1.foldl (addRecC (cW vb) r.s bt.toList new.isNone) (treesL trees, 0) with hq
  obtain ⟨t1, t2, t3, t4⟩ := buildTreeS_sim (nd := some nd) (s := r.s) (k := k + 1) (cM := cW vb)
    (by have := winOK_mkWin A' (k * vb) vb
        rw [← (cellVals_spec A' vb (k * vb)).1, e2] at this
        exact this) tt.1
  rw [← hln] at t1 t2 t3 t4
  simp only [Nat.add_sub_cancel] at t1 t2 t3 t4
  have hver : (changesS new.isNone W.1 vers).val.getD k .nil = tt.1.getD k .nil := by rw [getD_toList, c1]
  have hB : (phaseV (cW vb) (phaseE A.size vb) v x new) =
      ({ v with
          arr := r.s.arr
          trees := q.1.set (k + 1) (buildTreeC (cW vb) r.s tt.1 (k + 1)).1.1
          vers := tt.1
          bt := bt.toList.set (k + 1) (buildTreeC (cW vb) r.s tt.1 (k + 1)).1.2
          alloc := alo + 3 * tt.2
          peak := max pea (alo + 3 * tt.2) },
        ((treeReplay lo T).succs + (treeReplay ln T).succs) + ((treeReplay lo T).work + (treeReplay ln T).work) +
          cancelCost vb + W.2 + q.2 + (tt.2 + W.1.length) + (buildTreeC (cW vb) r.s tt.1 (k + 1)).2 +
          phaseE A.size vb) := rfl
  rw [hB]
  have hval : (phaseS ⟨vb, A, idx, trees, vers, vwk, bt⟩ x new).val =
      ⟨vb, A', idx', (addRecsS idx' bt new.isNone W.1 trees).val.setIfInBounds (k + 1)
          (buildTreeS (some nd) ln (tt.1.getD k .nil)).val.1, (changesS new.isNone W.1 vers).val, vwk,
        bt.setIfInBounds (k + 1) (buildTreeS (some nd) ln (tt.1.getD k .nil)).val.2⟩ := by
    simp only [phaseS, val_bind, val_pure, val_writeA, getD_toList vers, ← hk, ← hTd, ← hA', e1, e2, o1, n1, ← hev,
      ← hα, ← hβ, w1, ← hnd, ← hidx', hver]
  have hcost : (phaseS ⟨vb, A, idx, trees, vers, vwk, bt⟩ x new).cost =
      1 + ((cellVals A (k * vb) vb).cost + (1 + ((cellVals A' (k * vb) vb).cost + ((replayS lo T []).cost +
        ((replayS ln T (replayS lo T []).val.2).cost + (α.cost + (β.cost +
        ((waveS ⟨vb, A', idx, trees, vers, vwk, bt⟩ new.isNone (k + 1) α.val β.val).cost +
        ((mkWin A' (k * vb) vb).cost + (1 + ((addRecsS idx' bt new.isNone W.1 trees).cost +
        ((changesS new.isNone W.1 vers).cost + ((buildTreeS (some nd) ln (tt.1.getD k .nil)).cost +
        (1 + (1 + 0))))))))))))))) := by
    simp only [phaseS, cost_bind, cost_tick, cost_pure, val_writeA, cost_writeA, getD_toList vers, ← hk,
      ← hTd, ← hA', e1, e2, o1, n1, ← hev, ← hα, ← hβ, w1, ← hnd, ← hidx', hver]
  rw [hval, hcost]
  refine ⟨⟨rfl, ra, ?_, c1.symm, rfl, ?_, treesWF_set a1 t1, hidxOK, ?_⟩, ?_⟩
  · change q.1.set _ _ = _
    rw [treesL_set, a2, ← t2]
  · change bt.toList.set _ _ = _
    rw [Array.toList_setIfInBounds, ← t3]
  · simp only [hidx', Array.size_setIfInBounds, hAs]; exact hisz
  · rw [(cellVals_spec A vb _).2, (cellVals_spec A' vb _).2]
    have hev4 : ev.length ≤ 4 * vb := by
      simp only [List.length_nil] at ol; omega
    have hE : ev.length * (2 * (3 * Nat.log 2 (A.size + vb + 1) + 8) + 3) ≤
        4 * vb * (6 * Nat.log 2 (A.size + vb + 1) + 19) := by
      have e : 2 * (3 * Nat.log 2 (A.size + vb + 1) + 8) + 3 = 6 * Nat.log 2 (A.size + vb + 1) + 19 := by ring
      rw [e]; exact Nat.mul_le_mul_right _ hev4
    have hE2 : 8 * vb * (6 * Nat.log 2 (A.size + vb + 1) + 19) =
        2 * (4 * vb * (6 * Nat.log 2 (A.size + vb + 1) + 19)) := by ring
    unfold phaseE
    rw [hE2]
    generalize 4 * vb * (6 * Nat.log 2 (A.size + vb + 1) + 19) = X at *
    generalize 122 * (vb + 1) * (Nat.log 2 vb + 1) ^ 2 = Y at *
    dsimp only
    omega

end RangeLIS.SqrtAlg
