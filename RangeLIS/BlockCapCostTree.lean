import RangeLIS.BlockCapCostFold

/-!
# Steps of one block (static-block capped structure): build, canonical nodes, fold

Definitions: `RangeLIS/BlockCapDefs.lean`; unit: `RangeLIS/CostModel.lean`. `lam` stands for
`⌊log₂ B⌋ + 1`.
* `NodeOK B nd`: at most `B` keys, and an oracle query costs at most `7 lam²` steps;
  `TreeOK B d T`: every node of `T` is `NodeOK` and `T` has at most `d` edges on a path.
* `mkNode_cost`, `mkTree_cost`: `92 (len + 1) lam²` for a node, `184 len lam² (d + 1)` for a tree
  over `len ≤ 2^d` cells; `mkNode_ok`, `mkTree_ok`: what is built is `NodeOK`, `TreeOK`.
* `treePieces_general`, `_left`, `_right`, `_out`, `_covered`: vertices visited and pieces found.
* `foldPieces_cost`: `p` pieces cost at most `p (pieceC lam · W + 1) + 1`, where
  `W = (τ+1)(⌊log₂(τ+1)⌋+1)`.

Everything here is in the namespace `RangeLIS.BlockCapCost` (other modules use names such as
`NodeOK`).
-/

namespace RangeLIS.BlockCapCost

open Steps

/-! ### Building -/

/-- What the bounds need of a node. -/
def NodeOK (B : ℕ) (nd : BlockNode) : Prop :=
  nd.keys.size ≤ B ∧ ∀ l r, (sQuery nd.idx l r).2 ≤ 7 * (Nat.log 2 B + 1) ^ 2

/-- Every node is `NodeOK`, and the tree has at most `d` edges on a path from the root. -/
def TreeOK (B : ℕ) : ℕ → BlockTree → Prop
  | _, .leaf nd => NodeOK B nd
  | 0, .node _ _ _ => False
  | d + 1, .node nd a b => NodeOK B nd ∧ TreeOK B d a ∧ TreeOK B d b

theorem cellPts_cost (A : Array (Option ℤ)) : ∀ len lo, (cellPts A lo len).cost = len + 1
  | 0, _ => rfl
  | len + 1, lo => by
    simp only [cellPts, cost_bind, cost_tick, cost_pure, cellPts_cost A len (lo + 1)]; omega

theorem cellPts_length_le (A : Array (Option ℤ)) :
    ∀ len lo, (cellPts A lo len).val.length ≤ len
  | 0, _ => by simp [cellPts]
  | len + 1, lo => by
    have ih := cellPts_length_le A len (lo + 1)
    simp only [cellPts, val_bind, val_pure]
    rcases A.getD lo none with _ | v
    · simp only; omega
    · simp only [List.length_cons]; omega

theorem mkNode_ok {B : ℕ} (A : Array (Option ℤ)) (lo : ℕ) {len : ℕ} (h : len ≤ B) :
    NodeOK B (mkNode A lo len).val := by
  have hl := cellPts_length_le A len lo
  simp only [mkNode, val_bind, val_lenL, val_ofPair, val_mapL, val_toArrayL, val_pure]
  generalize (cellPts A lo len).val = ps at *
  refine ⟨by simp only [List.size_toArray, List.length_map, msort_length]; omega, fun l r => ?_⟩
  refine (sQuery_cost _ l r).trans ?_
  rw [List.length_map, msort_length]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.log_mono_right (by omega))) 2)

theorem mkNode_cost {B : ℕ} (A : Array (Option ℤ)) (lo : ℕ) {len : ℕ} (h : len ≤ B) :
    (mkNode A lo len).cost + 1 ≤ 92 * (len + 1) * (Nat.log 2 B + 1) ^ 2 := by
  have hl := cellPts_length_le A len lo
  simp only [mkNode, val_lenL, val_ofPair, val_mapL, val_toArrayL, cost_bind, cost_tick,
    cost_lenL, cost_ofPair, cost_mapL, cost_toArrayL, cost_pure, cellPts_cost, List.length_map,
    msort_length]
  generalize (cellPts A lo len).val = ps at *
  have hB := Nat.lt_pow_succ_log_self Nat.one_lt_two B
  have hm := msort_cost keyLe ps.length (Nat.log 2 B + 1) ps (by omega)
  have hs := sBuild_cost ((msort keyLe ps.length ps).1.map
    (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)))
  rw [List.length_map, msort_length] at hs
  have hlog : Nat.log 2 ps.length + 1 ≤ Nat.log 2 B + 1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have hs' := hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 80 (Nat.succ_le_succ hl))
    (Nat.pow_le_pow_left hlog 2))
  have hm' := hm.trans (Nat.succ_le_succ (Nat.mul_le_mul_right (Nat.log 2 B + 1)
    (Nat.mul_le_mul_left 4 hl)))
  generalize (msort keyLe ps.length ps).2 = cm at *
  generalize (sBuild ((msort keyLe ps.length ps).1.map
    (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)))).2 = cs at *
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

theorem mkTree_ok {B : ℕ} (A : Array (Option ℤ)) :
    ∀ d lo len, len ≤ B → len ≤ 2 ^ d → TreeOK B d (mkTree A lo len).val
  | 0, lo, len, hB, hd => by
    rw [mkTree]
    simp only [val_bind, val_ite, val_pure]
    rw [ite_eq_left (by simpa using hd)]
    exact mkNode_ok A lo hB
  | d + 1, lo, len, hB, hd => by
    rw [mkTree]
    simp only [val_bind, val_ite, val_pure]
    split_ifs with h
    · exact mkNode_ok A lo hB
    · rw [pow_succ] at hd
      exact ⟨mkNode_ok A lo hB, mkTree_ok A d lo _ (by omega) (by omega),
        mkTree_ok A d (lo + len / 2) _ (by omega) (by omega)⟩

theorem mkTree_cost {B : ℕ} (A : Array (Option ℤ)) :
    ∀ d lo len, 1 ≤ len → len ≤ B → len ≤ 2 ^ d →
      (mkTree A lo len).cost ≤ 184 * len * (Nat.log 2 B + 1) ^ 2 * (d + 1)
  | 0, lo, len, h1, hB, hd => by
    have hn := mkNode_cost A lo hB
    have e : len = 1 := by simp at hd; omega
    subst e
    rw [mkTree]
    simp only [cost_bind, cost_tick, cost_ite, cost_pure]
    rw [ite_eq_left le_rfl]
    omega
  | d + 1, lo, len, h1, hB, hd => by
    have hn := mkNode_cost A lo hB
    rw [mkTree]
    simp only [cost_bind, cost_tick, cost_ite, cost_pure]
    have b : 92 * (len + 1) * (Nat.log 2 B + 1) ^ 2 ≤ 184 * len * (Nat.log 2 B + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ _ (d + 1)]
    split_ifs with h
    · omega
    · rw [pow_succ] at hd
      have hl := mkTree_cost (B := B) A d lo (len / 2) (by omega) (by omega) (by omega)
      have hr := mkTree_cost (B := B) A d (lo + len / 2) (len - len / 2) (by omega) (by omega)
        (by omega)
      have s : 184 * (len / 2) * (Nat.log 2 B + 1) ^ 2 * (d + 1) +
          184 * (len - len / 2) * (Nat.log 2 B + 1) ^ 2 * (d + 1) =
          184 * len * (Nat.log 2 B + 1) ^ 2 * (d + 1) := by
        rw [← add_mul, ← add_mul, ← mul_add]; congr 3; omega
      omega

/-! ### The canonical nodes of a range -/

section Pieces

variable {B l r : ℕ}

/-- All nodes of the list are `NodeOK`. -/
def AllOK (B : ℕ) (nds : List BlockNode) : Prop := ∀ nd ∈ nds, NodeOK B nd

theorem AllOK.cons {nd : BlockNode} {acc : List BlockNode} (h : NodeOK B nd) (ha : AllOK B acc) :
    AllOK B (nd :: acc) := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  exacts [h, ha x hx]

/-- The result of a visit: at most `c` steps, at most `p` new pieces, all of them `NodeOK`. -/
def Visit (B c p : ℕ) (acc : List BlockNode) (m : Steps (List BlockNode)) : Prop :=
  m.cost ≤ c ∧ m.val.length ≤ acc.length + p ∧ (AllOK B acc → AllOK B m.val)

theorem treePieces_out (T : BlockTree) {lo len : ℕ} (h : r < lo ∨ lo + len ≤ l)
    (acc : List BlockNode) : Visit B 1 0 acc (treePieces T lo len l r acc) := by
  cases T <;> simp only [treePieces, Visit, cost_bind, val_bind, cost_tick, cost_pure,
    val_pure, ite_eq_left h] <;> exact ⟨le_rfl, le_rfl, id⟩

theorem treePieces_covered {d : ℕ} {T : BlockTree} (hT : TreeOK B d T) {lo len : ℕ}
    (h1 : l ≤ lo) (h2 : lo + len ≤ r + 1) (acc : List BlockNode) :
    Visit B 1 1 acc (treePieces T lo len l r acc) := by
  by_cases h : r < lo ∨ lo + len ≤ l
  · obtain ⟨a, b, c⟩ := treePieces_out (B := B) T h acc
    exact ⟨a, by omega, c⟩
  · cases T with
    | leaf nd =>
      have hn : NodeOK B nd := by cases d <;> exact hT
      simp only [treePieces, Visit, cost_bind, val_bind, cost_tick, cost_pure, val_pure,
        ite_eq_right h]
      exact ⟨le_rfl, by simp, fun ha => ha.cons hn⟩
    | node nd a b =>
      cases d with
      | zero => exact hT.elim
      | succ d =>
        simp only [treePieces, Visit, cost_bind, val_bind, cost_tick, cost_pure, val_pure,
          ite_eq_right h, ite_eq_left (And.intro h1 h2)]
        exact ⟨le_rfl, by simp, fun ha => ha.cons hT.1⟩

/-- Two visits one after the other, and the tick of their parent. -/
theorem treePieces_split {nd : BlockNode} {a b : BlockTree} {lo len : ℕ}
    {acc : List BlockNode} {c₁ c₂ p₁ p₂ : ℕ}
    (h : ¬(r < lo ∨ lo + len ≤ l)) (h' : ¬(l ≤ lo ∧ lo + len ≤ r + 1))
    (hb : Visit B c₁ p₁ acc (treePieces b (lo + len / 2) (len - len / 2) l r acc))
    (ha : ∀ acc', Visit B c₂ p₂ acc' (treePieces a lo (len / 2) l r acc')) :
    Visit B (1 + c₁ + c₂) (p₁ + p₂) acc (treePieces (.node nd a b) lo len l r acc) := by
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨a1, a2, a3⟩ := ha (treePieces b (lo + len / 2) (len - len / 2) l r acc).val
  simp only [treePieces, Visit, cost_bind, val_bind, cost_tick, ite_eq_right h,
    ite_eq_right h']
  exact ⟨by omega, by omega, fun hacc => a3 (b3 hacc)⟩

theorem Visit.mono {c p c' p' : ℕ} {acc : List BlockNode} {m : Steps (List BlockNode)}
    (h : Visit B c p acc m) (hc : c ≤ c') (hp : p ≤ p') : Visit B c' p' acc m :=
  ⟨h.1.trans hc, h.2.1.trans (by omega), h.2.2⟩

theorem treePieces_leaf {nd : BlockNode} (hn : NodeOK B nd) (lo len : ℕ)
    (acc : List BlockNode) : Visit B 1 1 acc (treePieces (.leaf nd) lo len l r acc) := by
  simp only [treePieces, Visit, cost_bind, val_bind, cost_tick, cost_pure, val_pure]
  refine ⟨le_rfl, ?_, fun ha => ?_⟩ <;> split_ifs
  · omega
  · simp
  · exact ha
  · exact ha.cons hn

/-- The range starts at or before the first cell of the tree. -/
theorem treePieces_left : ∀ (d : ℕ) (T : BlockTree) (lo len : ℕ) (acc : List BlockNode),
    TreeOK B d T → l ≤ lo → Visit B (2 * d + 1) (d + 1) acc (treePieces T lo len l r acc)
  | d, .leaf nd, lo, len, acc, hT, _ => by
    have hn : NodeOK B nd := by cases d <;> exact hT
    exact (treePieces_leaf hn lo len acc).mono (by omega) (by omega)
  | 0, .node _ _ _, _, _, _, hT, _ => hT.elim
  | d + 1, .node nd a b, lo, len, acc, hT, hl => by
    by_cases h : r < lo ∨ lo + len ≤ l
    · exact (treePieces_out _ h acc).mono (by omega) (by omega)
    by_cases h' : l ≤ lo ∧ lo + len ≤ r + 1
    · exact (treePieces_covered hT h'.1 h'.2 acc).mono (by omega) (by omega)
    by_cases hm : r < lo + len / 2
    · exact (treePieces_split h h' (treePieces_out b (Or.inl hm) acc)
        (fun acc' => treePieces_left d a lo _ acc' hT.2.1 hl)).mono (by omega) (by omega)
    · exact (treePieces_split h h' (treePieces_left d b _ _ acc hT.2.2 (by omega))
        (fun acc' => treePieces_covered hT.2.1 hl (by omega) acc')).mono (by omega) (by omega)

/-- The range ends at or after the last cell of the tree. -/
theorem treePieces_right : ∀ (d : ℕ) (T : BlockTree) (lo len : ℕ) (acc : List BlockNode),
    TreeOK B d T → lo + len ≤ r + 1 →
      Visit B (2 * d + 1) (d + 1) acc (treePieces T lo len l r acc)
  | d, .leaf nd, lo, len, acc, hT, _ => by
    have hn : NodeOK B nd := by cases d <;> exact hT
    exact (treePieces_leaf hn lo len acc).mono (by omega) (by omega)
  | 0, .node _ _ _, _, _, _, hT, _ => hT.elim
  | d + 1, .node nd a b, lo, len, acc, hT, hr => by
    by_cases h : r < lo ∨ lo + len ≤ l
    · exact (treePieces_out _ h acc).mono (by omega) (by omega)
    by_cases h' : l ≤ lo ∧ lo + len ≤ r + 1
    · exact (treePieces_covered hT h'.1 h'.2 acc).mono (by omega) (by omega)
    by_cases hm : lo + len / 2 ≤ l
    · exact (treePieces_split h h' (treePieces_right d b _ _ acc hT.2.2 (by omega))
        (fun acc' => treePieces_out a (Or.inr hm) acc')).mono (by omega) (by omega)
    · exact (treePieces_split h h' (treePieces_covered hT.2.2 (by omega) (by omega) acc)
        (fun acc' => treePieces_right d a lo _ acc' hT.2.1 (by omega))).mono (by omega) (by omega)

/-- Any range. -/
theorem treePieces_general : ∀ (d : ℕ) (T : BlockTree) (lo len : ℕ) (acc : List BlockNode),
    TreeOK B d T → Visit B (4 * d + 1) (2 * d + 1) acc (treePieces T lo len l r acc)
  | d, .leaf nd, lo, len, acc, hT => by
    have hn : NodeOK B nd := by cases d <;> exact hT
    exact (treePieces_leaf hn lo len acc).mono (by omega) (by omega)
  | 0, .node _ _ _, _, _, _, hT => hT.elim
  | d + 1, .node nd a b, lo, len, acc, hT => by
    by_cases h : r < lo ∨ lo + len ≤ l
    · exact (treePieces_out _ h acc).mono (by omega) (by omega)
    by_cases h' : l ≤ lo ∧ lo + len ≤ r + 1
    · exact (treePieces_covered hT h'.1 h'.2 acc).mono (by omega) (by omega)
    by_cases hm : r < lo + len / 2
    · exact (treePieces_split h h' (treePieces_out b (Or.inl hm) acc)
        (fun acc' => treePieces_general d a lo _ acc' hT.2.1)).mono (by omega) (by omega)
    by_cases hm' : lo + len / 2 ≤ l
    · exact (treePieces_split h h' (treePieces_general d b _ _ acc hT.2.2)
        (fun acc' => treePieces_out a (Or.inr hm') acc')).mono (by omega) (by omega)
    · exact (treePieces_split h h' (treePieces_left d b _ _ acc hT.2.2 (by omega))
        (fun acc' => treePieces_right d a lo _ acc' hT.2.1 (by omega))).mono (by omega) (by omega)

end Pieces

/-! ### The fold over nodes -/

theorem winS_cost {B : ℕ} {nd : BlockNode} (h : NodeOK B nd) (τ a b : ℕ) :
    (winS τ nd a b).cost ≤ 7 * (Nat.log 2 B + 1) ^ 2 + 1 := by
  have := h.2 (a / 2) (b / 2 - 1)
  simp only [winS, cost_bind, cost_tick, cost_ite, cost_ofPair, cost_pure]
  split_ifs <;> omega

theorem gapS_cost {B : ℕ} {nd : BlockNode} (h : NodeOK B nd) (x : Key) :
    (gapS nd x).cost ≤ Nat.log 2 B + 2 := by
  have h1 := bsearch_probes (fun i => decide (x < nd.keys.getD i x)) 0 nd.keys.size
  have h2 : Nat.log 2 (nd.keys.size - 0) ≤ Nat.log 2 B := Nat.log_mono_right h.1
  simp only [gapS, cost_bind, cost_tick, cost_ofPair, cost_pure]
  omega

theorem backS_cost (nd : BlockNode) (old : Array Key) :
    ∀ cs j, (backS nd old j cs).cost = cs.length + 1
  | [], _ => rfl
  | c :: cs, j => by
    simp only [backS, cost_bind, cost_tick, cost_pure, backS_cost nd old cs (j + 1),
      List.length_cons]
    omega

theorem backS_length (nd : BlockNode) (old : Array Key) :
    ∀ cs j, (backS nd old j cs).val.length = cs.length
  | [], _ => rfl
  | c :: cs, j => by
    simp only [backS, val_bind, val_pure, List.length_cons, backS_length nd old cs (j + 1)]

/-- The steps of one piece per unit of `(τ + 1)(⌊log₂(τ + 1)⌋ + 1)`, `lam = ⌊log₂ B⌋ + 1`. -/
def pieceC (lam : ℕ) : ℕ := (lam + 2) * (14 * lam ^ 2 + 29) + lam + 10

/-- **One piece.** -/
theorem foldPiece_cost {B τ : ℕ} {nd : BlockNode} (h : NodeOK B nd) {t : List Key}
    (ht : t.length ≤ τ) :
    (foldPiece τ nd t).cost ≤
        pieceC (Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) ∧
      (foldPiece τ nd t).val.length ≤ τ := by
  have g1 := cost_traverseL_le (gapS nd) t (Nat.log 2 B + 2) (fun x _ => gapS_cost h x)
  simp only [foldPiece, cost_bind, val_bind, cost_tick, cost_toArrayL, val_toArrayL, backS_cost,
    backS_length, val_traverseL, List.length_map]
  have hK : τ < 2 ^ (Nat.log 2 (τ + 1) + 1) :=
    (Nat.lt_succ_self τ).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
  obtain ⟨p1, p2⟩ := sPiece_cost (winS_cost h τ) hK (Nat.succ_pos _) (2 * nd.keys.size + 1)
    (t := (t.map fun x => (gapS nd x).val).toArray) (by simpa using ht)
  refine ⟨?_, p2⟩
  have hB := Nat.lt_pow_succ_log_self Nat.one_lt_two B
  have hN : Nat.log 2 (2 * nd.keys.size + 1 + 1) + 1 ≤ Nat.log 2 B + 1 + 2 := by
    refine log_succ_le_of_lt_pow ?_ (by omega)
    have := h.1
    rw [pow_add]
    omega
  generalize (sPiece τ (2 * nd.keys.size + 1) (winS τ nd)
    (t.map fun x => (gapS nd x).val).toArray) = P at *
  generalize (traverseL (gapS nd) t).cost = cT at *
  have hW : τ + 1 ≤ (τ + 1) * (Nat.log 2 (τ + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  generalize (τ + 1) * (Nat.log 2 (τ + 1) + 1) = W at *
  have g2 : (Nat.log 2 B + 2 + 1) * t.length ≤ (Nat.log 2 B + 2 + 1) * τ :=
    Nat.mul_le_mul_left _ ht
  have g3 : (Nat.log 2 B + 1 + 5) * (τ + 1) ≤ (Nat.log 2 B + 1 + 5) * W :=
    Nat.mul_le_mul_left _ hW
  have p3 := p1.trans (Nat.mul_le_mul_right W (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2 * (7 * (Nat.log 2 B + 1) ^ 2 + 1) + 27) hN) 5))
  have e : pieceC (Nat.log 2 B + 1) * W =
      ((Nat.log 2 B + 1 + 2) * (2 * (7 * (Nat.log 2 B + 1) ^ 2 + 1) + 27) + 5) * W +
        (Nat.log 2 B + 1 + 5) * W := by
    rw [pieceC]; ring
  have e2 : (Nat.log 2 B + 1 + 5) * (τ + 1) =
      (Nat.log 2 B + 2 + 1) * τ + 3 * τ + (Nat.log 2 B + 6) := by ring
  rw [e]
  omega

/-- **The fold.** -/
theorem foldPieces_cost {B τ : ℕ} : ∀ (nds : List BlockNode) (t : List Key), AllOK B nds →
    t.length ≤ τ →
    (foldPieces τ nds t).cost ≤ nds.length *
        (pieceC (Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) + 1) + 1 ∧
      (foldPieces τ nds t).val.length ≤ τ
  | [], t, _, ht => by simpa [foldPieces] using ht
  | nd :: nds, t, h, ht => by
    obtain ⟨a1, a2⟩ := foldPiece_cost (h nd List.mem_cons_self) ht
    obtain ⟨b1, b2⟩ := foldPieces_cost nds (foldPiece τ nd t).val
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) a2
    simp only [foldPieces, cost_bind, val_bind, cost_tick, List.length_cons]
    rw [Nat.succ_mul nds.length]
    exact ⟨by omega, b2⟩

end RangeLIS.BlockCapCost
