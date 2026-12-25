import RangeLIS.SqrtAlgTree
import RangeLIS.BlockCapValGrid
import RangeLIS.BlockCapCostTree
import RangeLIS.BlockCapInv
import RangeLIS.Wavelet

/-!
# The √N structure, counted: the window oracle of a block

Proofs. The node of a block (`mkWin`, `WaveletDefs.lean`) holds its points sorted by (value, −position) and the
wavelet-tree oracle of their positions in this order (`wQuery_correct`, `wQuery_cost`). The points with values in `(u, v]` are a range of indices
(`rankN_spec`), and because equal values stand in decreasing order of position, an increasing sequence of positions
in this range is a strictly increasing subsequence of the block: `winN` is the window matrix `winZ` of `DynLIS`
(`winN_val`). It costs at most `cW b = 12 (⌊log₂ b⌋ + 1)` steps for a block of `b` cells (`winN_cost`).
-/

namespace RangeLIS.SqrtAlg

open Steps

/-! ### Reading cells -/

theorem getD_toList {α : Type} (A : Array α) (i : ℕ) (d : α) : A.getD i d = A.toList.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem cellVals_spec (A : Array (Option ℤ)) : ∀ (len lo : ℕ),
    (cellVals A lo len).val = DynLIS.vals ((A.toList.drop lo).take len) ∧ (cellVals A lo len).cost = len + 1
  | 0, lo => ⟨by simp [cellVals, DynLIS.vals], rfl⟩
  | len + 1, lo => by
    obtain ⟨h1, h2⟩ := cellVals_spec A len (lo + 1)
    simp only [cellVals, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2]
    refine ⟨?_, by omega⟩
    rw [getD_toList, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge lo A.toList.length with h | h
    · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.getElem?_eq_getElem h, Option.getD_some]
      cases A.toList[lo] <;> simp [DynLIS.vals]
    · rw [List.getElem?_eq_none h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
      simp

/-- The values of the points of a node are the values of its cells. -/
theorem cellPts_snd (A : Array (Option ℤ)) : ∀ (len lo : ℕ),
    (cellPts A lo len).val.map Prod.snd = (cellVals A lo len).val
  | 0, _ => rfl
  | len + 1, lo => by
    simp only [cellPts, cellVals, val_bind, val_pure, ← cellPts_snd A len (lo + 1)]
    cases A.getD lo none <;> rfl

theorem cellPts_ge (A : Array (Option ℤ)) : ∀ (len lo : ℕ), ∀ p ∈ (cellPts A lo len).val, lo ≤ p.1
  | 0, _ => by simp [cellPts]
  | len + 1, lo => by
    have ih := cellPts_ge A len (lo + 1)
    simp only [cellPts, val_bind, val_pure]
    cases A.getD lo none with
    | none => exact fun p hp => by have := ih p hp; omega
    | some v =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact le_rfl
      · have := ih p hp; omega

theorem cellPts_pairwise (A : Array (Option ℤ)) : ∀ (len lo : ℕ),
    (cellPts A lo len).val.Pairwise (fun x y => x.1 < y.1)
  | 0, _ => by simp [cellPts]
  | len + 1, lo => by
    have ih := cellPts_pairwise A len (lo + 1)
    have hg := cellPts_ge A len (lo + 1)
    simp only [cellPts, val_bind, val_pure]
    cases A.getD lo none with
    | none => exact ih
    | some v => exact List.pairwise_cons.2 ⟨fun p hp => by have := hg p hp; simp only; omega, ih⟩

/-! ### The node -/

/-- The node `nd` holds the points `D` (positions increasing). -/
structure WinHolds (nd : WinNode) (D : List Pt) : Prop where
  pw : D.Pairwise (fun x y => x.1 < y.1)
  keys_eq : nd.keys = (nodeKeys D).toArray
  idx_eq : nd.idx = (wBuild ((keySort D).map fun p => (some (p.1 : ℤ) : Option ℤ))).val

/-- The counted sort gives the order (value, −position). -/
theorem msort_eq_keySort (D : List Pt) : (msort keyLe D.length D).1 = keySort D := by
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  exact List.Perm.eq_of_pairwise' (r := fun p q : Pt => key p ≤ key q)
    (msort_keyLe_pairwise _ D le_rfl) (keySort_sorted D) ((msort_perm _ _ _).trans (keySort_perm D).symm)

theorem mkWin_holds (A : Array (Option ℤ)) (lo len : ℕ) :
    WinHolds (mkWin A lo len).val (cellPts A lo len).val := by
  have hs := msort_eq_keySort (cellPts A lo len).val
  refine ⟨cellPts_pairwise A len lo, ?_, ?_⟩
  · change ((msort keyLe (cellPts A lo len).val.length (cellPts A lo len).val).1.map key).toArray = _
    rw [hs]; rfl
  · change (wBuild ((msort keyLe (cellPts A lo len).val.length (cellPts A lo len).val).1.map fun p => (some (p.1 : ℤ) : Option ℤ))).val = _
    rw [hs]

theorem mkWin_congr {A A' : Array (Option ℤ)} {len lo : ℕ}
    (h : ∀ i, lo ≤ i → i < lo + len → A.getD i none = A'.getD i none) : mkWin A lo len = mkWin A' lo len := by
  simp only [mkWin]
  rw [cellPts_congr len lo h]

theorem mkWin_cost {B : ℕ} (A : Array (Option ℤ)) (lo : ℕ) {len : ℕ} (h : len ≤ B) :
    (mkWin A lo len).cost + 1 ≤ 122 * (len + 1) * (Nat.log 2 B + 1) ^ 2 := by
  have hl := BlockCapCost.cellPts_length_le A len lo
  simp only [mkWin, val_lenL, val_ofPair, val_mapL, val_toArrayL, cost_bind, cost_tick,
    cost_lenL, cost_ofPair, cost_mapL, cost_toArrayL, cost_pure, BlockCapCost.cellPts_cost, List.length_map,
    msort_length]
  generalize (cellPts A lo len).val = ps at *
  have hB := Nat.lt_pow_succ_log_self Nat.one_lt_two B
  have hm := msort_cost keyLe ps.length (Nat.log 2 B + 1) ps (by omega)
  have hs := wBuild_cost ((msort keyLe ps.length ps).1.map
    (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)))
  rw [List.length_map, msort_length] at hs
  have hlog : Nat.log 2 ps.length + 1 ≤ Nat.log 2 B + 1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have hs' := hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 110 (Nat.succ_le_succ hl))
    (Nat.pow_le_pow_left hlog 2))
  have hm' := hm.trans (Nat.succ_le_succ (Nat.mul_le_mul_right (Nat.log 2 B + 1)
    (Nat.mul_le_mul_left 4 hl)))
  generalize (msort keyLe ps.length ps).2 = cm at *
  generalize (wBuild ((msort keyLe ps.length ps).1.map
    (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)))).cost = cs at *
  obtain ⟨lam, hlam⟩ : ∃ lam, Nat.log 2 B + 1 = lam := ⟨_, rfl⟩
  have h1 : 1 ≤ lam := by omega
  rw [hlam] at hs' hm' ⊢
  simp only [Nat.succ_eq_add_one] at hs' hm'
  have q1 : lam ≤ lam ^ 2 := Nat.le_self_pow two_ne_zero lam
  have q2 : (len + 1) * 1 ≤ (len + 1) * lam ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have q3 : 4 * len * lam ≤ 4 * ((len + 1) * lam ^ 2) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) q1)
  rw [mul_assoc] at hs' ⊢
  omega

/-! ### Ranks -/

/-- The value of a key. -/
def valK (k : Key) : ℤ := (ofLex k).1

theorem valK_mono {k k' : Key} (h : k ≤ k') : valK k ≤ valK k' := by
  rcases (Prod.Lex.le_iff (x := k) (y := k')).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem rankN_spec {nd : WinNode} {D : List Pt} (h : WinHolds nd D) (v : ℤ) :
    (rankN nd v).val ≤ (nodeKeys D).length ∧
      ∀ q (hq : q < (nodeKeys D).length), q < (rankN nd v).val ↔ valK (nodeKeys D)[q] ≤ v := by
  have hks := nodeKeys_pairwise h.pw
  have hsz : nd.keys.size = (nodeKeys D).length := by rw [h.keys_eq]; simp
  have hget : ∀ q (hq : q < (nodeKeys D).length), nd.keys.getD q (toLex (v, 0)) = (nodeKeys D)[q] :=
    fun q hq => by rw [getD_toList, h.keys_eq, List.getD_eq_getElem _ _ hq]
  have hle : ∀ x y (hx : x < (nodeKeys D).length) (hy : y < (nodeKeys D).length), x ≤ y →
      valK (nodeKeys D)[x] ≤ valK (nodeKeys D)[y] := fun x y hx hy hxy => by
    rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact valK_mono (List.pairwise_iff_getElem.1 hks x y hx hy hlt).le
  obtain ⟨-, b, c, d⟩ := bsearch_spec
    (fun i => decide (v < (ofLex (nd.keys.getD i (toLex (v, 0)))).1)) (Nat.zero_le nd.keys.size)
    (fun x y _ hxy hy hx => by
      rw [hsz] at hy
      simp only [decide_eq_true_eq] at hx ⊢
      rw [hget x (by omega)] at hx
      rw [hget y hy]
      exact lt_of_lt_of_le hx (hle x y (by omega) hy hxy))
  have hval : (rankN nd v).val =
      (bsearch (fun i => decide (v < (ofLex (nd.keys.getD i (toLex (v, 0)))).1)) 0 nd.keys.size).1 := rfl
  rw [hval]
  rw [hsz] at b c d ⊢
  refine ⟨b, fun q hq => ⟨fun hlt => ?_, fun hv => ?_⟩⟩
  · have := d q (Nat.zero_le _) hlt
    simp only [decide_eq_false_iff_not, not_lt] at this
    rw [hget q hq] at this
    exact this
  · by_contra hge
    have hi := lt_of_le_of_lt (Nat.le_of_not_lt hge) hq
    have := c hi
    simp only [decide_eq_true_eq] at this
    rw [hget _ hi] at this
    have h2 := hle _ q hi hq (Nat.le_of_not_lt hge)
    exact absurd (lt_of_lt_of_le this (h2.trans hv)) (lt_irrefl _)

/-! ### The window -/

/-- **Lemma 12.1.** If the points with value `≤ u` and `≤ v` are the first `i` and `j` in the order (value, −position),
the window `(u, v]` is the LIS of the positions of the points `i + 1, …, j` in this order. -/
theorem winZ_ranks {D : List Pt} (pw : D.Pairwise (fun x y => x.1 < y.1)) {u v : ℤ} {i j : ℕ}
    (i1 : i ≤ (nodeKeys D).length) (i2 : ∀ q (hq : q < (nodeKeys D).length), q < i ↔ valK (nodeKeys D)[q] ≤ u)
    (j1 : j ≤ (nodeKeys D).length) (j2 : ∀ q (hq : q < (nodeKeys D).length), q < j ↔ valK (nodeKeys D)[q] ≤ v) :
    DynLIS.winZ (D.map Prod.snd) u v = (lis ((((keySort D).take j).drop i).map fun p => (p.1 : ℤ)) : ℤ) := by
  have hks := nodeKeys_pairwise pw
  have hwin : DynLIS.winZ (D.map Prod.snd) u v = (winD D (kAt (nodeKeys D) i) (kAt (nodeKeys D) j) : ℤ) := by
    unfold DynLIS.winZ DynLIS.win winD
    change ((lis _ : ℕ) : ℤ) = _
    rw [List.filter_map]
    congr 3
    apply List.filter_congr
    intro p hp
    obtain ⟨q, hq, hk⟩ := List.getElem_of_mem (mem_nodeKeys.2 ⟨p, hp, rfl⟩)
    have hw := inWin_kAt_iff hks i1 j1 (by omega : q + 1 ≤ (nodeKeys D).length)
      (p := p) (by rw [kAt_succ _ hq, hk])
    have hv : valK (nodeKeys D)[q] = p.2 := by rw [hk]; rfl
    have a := i2 q hq
    have b := j2 q hq
    rw [hv] at a b
    rw [Bool.eq_iff_iff, hw]
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega
  rw [hwin, winD_nodeKeys pw i1 j1]

theorem winN_val {nd : WinNode} {D : List Pt} (h : WinHolds nd D) (u v : ℤ) :
    (winN (some nd) u v).val = DynLIS.winZ (D.map Prod.snd) u v := by
  obtain ⟨i1, i2⟩ := rankN_spec h u
  obtain ⟨j1, j2⟩ := rankN_spec h v
  rw [winZ_ranks h.pw i1 i2 j1 j2]
  set i := (rankN nd u).val with hi
  set j := (rankN nd v).val with hj
  have hval : (winN (some nd) u v).val = if i < j then ((wQuery nd.idx i (j - 1)).val : ℤ) else 0 := by
    simp only [winN, val_bind, val_ite, val_pure, ← hi, ← hj]
  rw [hval]
  split_ifs with hlt
  · rw [h.idx_eq, wQuery_correct, rangeLis_transposed _ hlt]
  · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    rfl

/-- The steps of a window query for blocks of `b` cells. -/
def cW (b : ℕ) : ℕ := 12 * (Nat.log 2 b + 1)

theorem rankN_cost {nd : WinNode} {D : List Pt} (h : WinHolds nd D) {b : ℕ} (hb : D.length ≤ b) (v : ℤ) :
    (rankN nd v).cost ≤ Nat.log 2 b + 2 := by
  have hsz : nd.keys.size = D.length := by
    rw [h.keys_eq]; simp [nodeKeys, (keySort_perm D).length_eq]
  have := bsearch_probes (fun i => decide (v < (ofLex (nd.keys.getD i (toLex (v, 0)))).1)) 0 nd.keys.size
  have h2 : Nat.log 2 (nd.keys.size - 0) ≤ Nat.log 2 b := Nat.log_mono_right (by omega)
  simp only [rankN, cost_bind, cost_tick, cost_ofPair]
  omega

theorem winN_cost {nd : WinNode} {D : List Pt} (h : WinHolds nd D) {b : ℕ} (hb : D.length ≤ b) (u v : ℤ) :
    (winN (some nd) u v).cost ≤ cW b := by
  have h1 := rankN_cost h hb u
  have h2 := rankN_cost h hb v
  have h3 := wQuery_cost ((keySort D).map fun p => (some (p.1 : ℤ) : Option ℤ)) (rankN nd u).val
    ((rankN nd v).val - 1)
  rw [← h.idx_eq, List.length_map, (keySort_perm D).length_eq] at h3
  have h4 := Nat.log_mono_right (b := 2) hb
  have h5 : (winN (some nd) u v).cost ≤ 1 + ((rankN nd u).cost + ((rankN nd v).cost +
      (wQuery nd.idx (rankN nd u).val ((rankN nd v).val - 1)).cost)) := by
    simp only [winN, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> omega
  unfold cW
  omega

/-! ### The node of a block -/

/-- `nd` answers the window queries of the values `B` in at most `c` steps. -/
def WinOK (nd : Option WinNode) (B : List ℤ) (c : ℕ) : Prop :=
  ∀ u v, (winN nd u v).val = DynLIS.winZ B u v ∧ (winN nd u v).cost ≤ c

/-- The node of the `b` cells from `lo` on answers the window queries of these cells. -/
theorem winOK_mkWin (A : Array (Option ℤ)) (lo b : ℕ) :
    WinOK (some (mkWin A lo b).val) (DynLIS.vals ((A.toList.drop lo).take b)) (cW b) := by
  intro u v
  have h := mkWin_holds A lo b
  rw [winN_val h, cellPts_snd, (cellVals_spec A b lo).1]
  exact ⟨rfl, winN_cost h (BlockCapCost.cellPts_length_le A b lo) u v⟩

end RangeLIS.SqrtAlg
