import RangeLIS.BlockCapInv
import RangeLIS.BlockCapValPiece

/-!
# The canonical nodes of a query, and the exact answer of the static-block structure

Definitions: `RangeLIS/BlockCapDefs.lean` (`treePieces`, `bcPieces`, `bcQuery`). Prose:
`solution/RESULT.md` §2.

`cellList A lo len`: the present points of the `len` cells from `lo` on. The nodes that
`treePieces` puts in front of `acc` hold, in position order, exactly the points of the tree's cells
with positions in `[l, r]` (`treePieces_spec`); `bcPieces` does the same for consecutive blocks
(`bcPieces_spec`, by the state invariant `BCInv`). So a query folds the points of `A[l..r]`, and the
number of step keys at the end is `min(LIS(A[l..r]), τ)` (`blockCap_exact'`).
-/

namespace RangeLIS

open Steps

/-! ### The points of an interval of cells -/

/-- The present points of the cells `lo … lo + len − 1`. -/
def cellList (A : Arr) (lo len : ℕ) : List Pt :=
  (List.range' lo len).filterMap (fun i => (get A i).map (fun v => (i, v)))

theorem cellPts_val (A : Arr) : ∀ (len lo : ℕ),
    (cellPts A.toArray lo len).val = cellList A lo len
  | 0, _ => rfl
  | len + 1, lo => by
    have hget : A.toArray.getD lo none = get A lo := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      unfold get
      cases A[lo]? <;> rfl
    simp only [cellPts, val_bind, val_pure, hget, cellPts_val A len (lo + 1)]
    unfold cellList
    rw [List.range'_succ, List.filterMap_cons]
    cases get A lo <;> rfl

theorem mem_cellList {A : Arr} {lo len : ℕ} {p : Pt} :
    p ∈ cellList A lo len ↔ (lo ≤ p.1 ∧ p.1 < lo + len) ∧ get A p.1 = some p.2 := by
  unfold cellList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hp⟩
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨List.mem_range'_1.1 hi, hv⟩
  · rintro ⟨hi, hp⟩
    exact ⟨p.1, List.mem_range'_1.2 hi, by rw [hp]; rfl⟩

theorem cellList_pw (A : Arr) (lo len : ℕ) :
    (cellList A lo len).Pairwise (fun x y => x.1 < y.1) := by
  have := pts_pairwise A lo (lo + len - 1)
  rcases Nat.eq_zero_or_pos len with rfl | h
  · simp [cellList]
  · unfold pts at this
    rwa [show lo + len - 1 + 1 - lo = len by omega] at this

theorem cellList_append (A : Arr) (lo a b : ℕ) :
    cellList A lo a ++ cellList A (lo + a) b = cellList A lo (a + b) := by
  unfold cellList
  rw [← List.filterMap_append]
  congr 1
  have := List.range'_append (s := lo) (m := a) (n := b) (step := 1)
  rwa [Nat.one_mul] at this

/-- Two lists of points with increasing positions and the same members are equal. -/
theorem pt_ext {L L' : List Pt} (h : L.Pairwise (fun x y => x.1 < y.1))
    (h' : L'.Pairwise (fun x y => x.1 < y.1)) (hm : ∀ p, p ∈ L ↔ p ∈ L') : L = L' := by
  have : Std.Irrefl (fun x y : Pt => x.1 < y.1) := ⟨fun x => lt_irrefl x.1⟩
  have : Std.Antisymm (fun x y : Pt => x.1 < y.1) := ⟨fun _ _ h₁ h₂ => absurd h₁ (lt_asymm h₂)⟩
  exact List.Pairwise.eq_of_mem_iff h h' hm

theorem mkNode_cells (A : Arr) (lo len : ℕ) :
    NodeHolds (mkNode A.toArray lo len).val (cellList A lo len) := by
  have := mkNode_holds (A := A.toArray) (lo := lo) (len := len)
    (by rw [cellPts_val]; exact cellList_pw A lo len)
  rwa [cellPts_val] at this

/-! ### One tree -/

/-- Is the position of `p` in `[l, r]`? -/
def inRange (l r : ℕ) (p : Pt) : Bool := decide (l ≤ p.1 ∧ p.1 ≤ r)

theorem filter_cells_nil {A : Arr} {lo len l r : ℕ} (h : r < lo ∨ lo + len ≤ l) :
    (cellList A lo len).filter (inRange l r) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  have := (mem_cellList.1 hp).1
  simp only [inRange, decide_eq_true_eq]
  omega

theorem filter_cells_all {A : Arr} {lo len l r : ℕ} (h1 : l ≤ lo) (h2 : lo + len ≤ r + 1) :
    (cellList A lo len).filter (inRange l r) = cellList A lo len := by
  rw [List.filter_eq_self]
  intro p hp
  have := (mem_cellList.1 hp).1
  simp only [inRange, decide_eq_true_eq]
  omega

theorem mkTree_val (A : Array (Option ℤ)) (lo len : ℕ) :
    (mkTree A lo len).val = if len ≤ 1 then .leaf (mkNode A lo len).val
      else .node (mkNode A lo len).val (mkTree A lo (len / 2)).val
        (mkTree A (lo + len / 2) (len - len / 2)).val := by
  rw [mkTree]
  simp only [val_bind, val_ite, val_pure]

/-- **One tree.** The nodes put in front of `acc` hold the points of the tree's cells with
positions in `[l, r]`, in position order. -/
theorem treePieces_spec (A : Arr) (l r : ℕ) : ∀ (len lo : ℕ) (acc : List BlockNode),
    ∃ (nds : List BlockNode) (Ds : List (List Pt)),
      (treePieces (mkTree A.toArray lo len).val lo len l r acc).val = nds ++ acc ∧
      List.Forall₂ NodeHolds nds Ds ∧ Ds.flatten = (cellList A lo len).filter (inRange l r) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro lo acc
  have hnode := mkNode_cells A lo len
  have hone : ∀ {x : List BlockNode}, l ≤ lo → lo + len ≤ r + 1 →
      x = (mkNode A.toArray lo len).val :: acc →
      ∃ (nds : List BlockNode) (Ds : List (List Pt)), x = nds ++ acc ∧
        List.Forall₂ NodeHolds nds Ds ∧ Ds.flatten = (cellList A lo len).filter (inRange l r) :=
    fun h1 h2 hx => ⟨[_], [_], hx, List.Forall₂.cons hnode List.Forall₂.nil, by
      rw [filter_cells_all h1 h2]; simp⟩
  rw [mkTree_val]
  by_cases hlen : len ≤ 1
  · simp only [ite_eq_left hlen, treePieces, val_bind, val_pure]
    split_ifs with hout
    · exact ⟨[], [], rfl, List.Forall₂.nil, by rw [filter_cells_nil hout]; rfl⟩
    · exact hone (by omega) (by omega) rfl
  · simp only [ite_eq_right hlen, treePieces, val_bind, val_ite, val_pure]
    split_ifs with hout hin
    · exact ⟨[], [], rfl, List.Forall₂.nil, by rw [filter_cells_nil hout]; rfl⟩
    · exact hone hin.1 hin.2 rfl
    · obtain ⟨n2, D2, e2, F2, f2⟩ := ih (len - len / 2) (by omega) (lo + len / 2) acc
      obtain ⟨n1, D1, e1, F1, f1⟩ := ih (len / 2) (by omega) lo (n2 ++ acc)
      refine ⟨n1 ++ n2, D1 ++ D2, ?_, List.rel_append F1 F2, ?_⟩
      · rw [e2, e1, List.append_assoc]
      · rw [List.flatten_append, f1, f2, ← List.filter_append, cellList_append,
          show len / 2 + (len - len / 2) = len by omega]

/-! ### Consecutive blocks -/

/-- Cells beyond the end of the array hold no points. -/
theorem cellList_blockLen (A : Arr) (B j : ℕ) :
    cellList A (j * B) (blockLen A.length B j) = cellList A (j * B) B := by
  refine pt_ext (cellList_pw _ _ _) (cellList_pw _ _ _) fun p => ?_
  rw [mem_cellList, mem_cellList]
  unfold blockLen
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    have := lt_length_of_get h2
    exact ⟨by omega, h2⟩

/-- **Consecutive blocks.** -/
theorem bcPieces_spec {B : ℕ} {A : Arr} {S : BlockCap} (h : BCInv B A S) (l r k : ℕ) :
    ∀ (cnt : ℕ) (acc : List BlockNode), k + cnt ≤ S.blocks.size →
    ∃ (nds : List BlockNode) (Ds : List (List Pt)),
      (bcPieces S l r k cnt acc).val = nds ++ acc ∧
      List.Forall₂ NodeHolds nds Ds ∧
      Ds.flatten = (cellList A (k * B) (cnt * B)).filter (inRange l r)
  | 0, acc, _ => ⟨[], [], rfl, List.Forall₂.nil, by simp [cellList]⟩
  | cnt + 1, acc, hk => by
    have hT := h.tree_eq (k + cnt) (by omega)
    have hsz : S.arr.size = A.length := by rw [h.arr_eq, List.size_toArray]
    obtain ⟨n2, D2, e2, F2, f2⟩ := treePieces_spec A l r (blockLen A.length B (k + cnt))
      ((k + cnt) * B) acc
    obtain ⟨n1, D1, e1, F1, f1⟩ := bcPieces_spec h l r k cnt (n2 ++ acc) (by omega)
    refine ⟨n1 ++ n2, D1 ++ D2, ?_, List.rel_append F1 F2, ?_⟩
    · simp only [bcPieces, val_bind, hT, h.len_eq, hsz]
      rw [h.arr_eq, e2, e1, List.append_assoc]
    · rw [List.flatten_append, f1, f2, cellList_blockLen, ← List.filter_append, Nat.add_mul k,
        cellList_append, Nat.succ_mul]

/-! ### The answer of a query -/

/-- The pieces of a query hold exactly the points of `A[l..r]`. -/
theorem query_pieces {B : ℕ} (hB : 1 ≤ B) {A : Arr} {S : BlockCap} (h : BCInv B A S) {l r : ℕ}
    (hlr : l ≤ r) :
    ∃ Ds : List (List Pt), List.Forall₂ NodeHolds
      (bcPieces S l r (l / S.B) (min (r / S.B + 1) S.blocks.size - l / S.B) []).val Ds ∧
      Ds.flatten = pts A l r := by
  have hdiv : l / B ≤ r / B := Nat.div_le_div_right hlr
  -- a point of the range lies in one of the blocks that are visited
  have hblock : ∀ p ∈ pts A l r, l ≤ p.1 ∧ p.1 ≤ r ∧ p.1 / B < min (r / B + 1) S.blocks.size := by
    intro p hp
    have hg := get_of_mem_pts hp
    obtain ⟨h1, h2⟩ := mem_pts_bounds hp
    have hn := lt_length_of_get hg
    have e1 : p.1 / B ≤ r / B := Nat.div_le_div_right h2
    have e2 : (p.1 + B) / B ≤ (A.length + B - 1) / B := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega)] at e2
    rw [h.size_eq]
    exact ⟨h1, h2, by omega⟩
  rw [h.len_eq]
  by_cases hs : l / B ≤ S.blocks.size
  · obtain ⟨nds, Ds, e, F, f⟩ := bcPieces_spec h l r (l / B)
      (min (r / B + 1) S.blocks.size - l / B) [] (by omega)
    refine ⟨Ds, by rw [e, List.append_nil]; exact F, ?_⟩
    rw [f]
    refine pt_ext ((cellList_pw _ _ _).filter _) (pts_pairwise _ _ _) fun p => ?_
    rw [List.mem_filter, mem_cellList, ← Nat.add_mul,
      show l / B + (min (r / B + 1) S.blocks.size - l / B) = min (r / B + 1) S.blocks.size by omega]
    simp only [inRange, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      change p ∈ cellList A l (r + 1 - l)
      exact mem_cellList.2 ⟨by omega, h2⟩
    · intro hp
      obtain ⟨h1, h2, h3⟩ := hblock p hp
      exact ⟨⟨⟨le_trans (Nat.div_mul_le_self l B) h1, (Nat.div_lt_iff_lt_mul hB).1 h3⟩,
        get_of_mem_pts hp⟩, h1, h2⟩
  · rw [show min (r / B + 1) S.blocks.size - l / B = 0 by omega]
    refine ⟨[], List.Forall₂.nil, ?_⟩
    rw [List.flatten_nil, eq_comm, List.eq_nil_iff_forall_not_mem]
    intro p hp
    obtain ⟨h1, -, h3⟩ := hblock p hp
    have : l / B ≤ p.1 / B := Nat.div_le_div_right h1
    omega

/-- **One query.** In a state that satisfies the invariant for the array `A`, the answer is
`min(LIS(A[l..r]), τ)`, for all `l`, `r`. -/
theorem bcQuery_val {B : ℕ} (hB : 1 ≤ B) {A : Arr} {S : BlockCap} (h : BCInv B A S)
    (τ l r : ℕ) : (bcQuery τ S l r).val = min (rangeLis A l r) τ := by
  by_cases hlr : r < l
  · simp only [bcQuery, val_bind, ite_eq_left hlr, val_pure]
    rw [rangeLis_empty A hlr, Nat.zero_min]
  · simp only [bcQuery, val_bind, ite_eq_right hlr, val_lenL]
    obtain ⟨Ds, hF, hflat⟩ := query_pieces hB h (l := l) (r := r) (by omega)
    have hrep := foldPieces_rep (τ := τ) hF (P := []) (t := [])
      (by rw [List.nil_append, hflat]; exact pts_pairwise A l r) (KeyRep.nil τ)
    rw [hrep.length, List.nil_append, hflat, ← rangeLis_eq_pts]

/-- **`blockCap_exact`.** After any sequence of assignments every query is answered exactly. -/
theorem blockCap_exact' {B : ℕ} (hB : 1 ≤ B) (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (l r : ℕ) :
    (bcQuery τ (blockCap B a₀ ops) l r).val = min (rangeLis (opsApply a₀ ops) l r) τ :=
  bcQuery_val hB (blockCap_inv hB a₀ ops) τ l r

end RangeLIS
