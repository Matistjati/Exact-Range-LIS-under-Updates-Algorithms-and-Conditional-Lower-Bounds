import DynLIS.CorrectnessC
import DynLIS.CostWave

/-!
# Costs of step 3 and of the rebuild (P19, C4 part 2)

PLAN.md §9. Explicit bounds on the counted interval-adds, tails-tree changes and the rebuild
of block `k₀`, in terms of the probe-tree height `H`, the tails trees' sizes, the breakpoint
trees' heights, `b` and `cM`.

**The statements below are the interface fixed by PLAN.md §9; do not change them.**
-/

namespace DynLIS

open _root_.Ordnode

/-- Cost of one record's interval-add (`addRecC`): `rangeAddC_cost_sorted` plus one. -/
def addBound (cM H HB : ℕ) : ℕ := 2 * H * ((HB + 2) * (2 * (H + cM + 1) + 1) + 2) + 2

/-- Cost of the rebuild of one block of at most `b` values, with the tails tree of height
`≤ R`. -/
def buildBound (cM b R : ℕ) : ℕ :=
  1 + b * (3 * Nat.log 2 (b + 1) + 10) + (b + 1) + (1 + b * (R + 2)) +
    2 * b * ((3 * Nat.log 2 (b + 1) + 10) * (2 * (Nat.clog 2 b + cM + 1) + 1) + 1) + 1

/-! ### Helpers -/

theorem getD_set_ne_cs {α : Type} (l : List α) {i j : ℕ} (h : i ≠ j) (a d : α) :
    (l.set i a).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

/-- One `addRecC` step costs at most `addBound`. -/
theorem addRecC_cost_le (cM : ℕ) (sF : State) (bt : List (Ordnode ℤ)) (del : Bool) (H HB : ℕ)
    (trees : List (Option PTree)) (c : ℕ) (r : ℕ × ℤ × WithTop ℤ)
    (ht : ∀ t, trees.getD (r.1 + 1) none = some t → t.Sorted ∧ t.height ≤ H)
    (hb : hgt (bt.getD (r.1 + 1) Ordnode.nil) ≤ HB) :
    (addRecC cM sF bt del (trees, c) r).2 ≤ c + addBound cM H HB := by
  unfold addRecC
  dsimp only
  split
  · simp only [addBound]; omega
  · rename_i t h
    obtain ⟨hs, hh⟩ := ht t h
    have h1 : ∀ lo hi δ, (PTree.rangeAddC (winZ (blk sF (r.1 + 1))) cM
        (bt.getD (r.1 + 1) Ordnode.nil) lo hi δ t).2 ≤
        1 + 2 * t.height * (PTree.thrBound cM (bt.getD (r.1 + 1) Ordnode.nil) t.height + 2) :=
      fun lo hi δ => PTree.rangeAddC_cost_sorted _ _ _ t hs lo hi δ
    have h2 : PTree.thrBound cM (bt.getD (r.1 + 1) Ordnode.nil) t.height ≤
        (HB + 2) * (2 * (H + cM + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * t.height * (PTree.thrBound cM (bt.getD (r.1 + 1) Ordnode.nil) t.height + 2) ≤
        2 * H * ((HB + 2) * (2 * (H + cM + 1) + 1) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [addBound]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (h1 _ _ _) c) 1) ?_
    omega

/-- `addRecC` changes only the tree at index `r.1 + 1`. -/
theorem addRecC_getD_ne (cM : ℕ) (sF : State) (bt : List (Ordnode ℤ)) (del : Bool)
    (trees : List (Option PTree)) (c : ℕ) (r : ℕ × ℤ × WithTop ℤ) {j : ℕ} (hj : r.1 + 1 ≠ j) :
    (addRecC cM sF bt del (trees, c) r).1.getD j none = trees.getD j none := by
  unfold addRecC
  dsimp only
  split
  · rfl
  · exact getD_set_ne_cs _ hj _ _

/-- One tails-tree step costs at most `2 (3 log₂ (L+1) + 9) + 1`. -/
theorem ttStepC_cost_le (del : Bool) (L : ℕ) (tt : List (Ordnode ℤ)) (c : ℕ)
    (r : ℕ × ℤ × WithTop ℤ) (hv : Valid (tt.getD r.1 Ordnode.nil))
    (hs : size (tt.getD r.1 Ordnode.nil) ≤ L) :
    (ttStepC del (tt, c) r).2 ≤ c + (2 * (3 * Nat.log 2 (L + 1) + 9) + 1) := by
  have h1 := changeTreeC_cost del r.2.1 r.2.2 hv
  have h2 : Nat.log 2 (size (tt.getD r.1 Ordnode.nil) + 1) ≤ Nat.log 2 (L + 1) :=
    Nat.log_mono_right (by omega)
  show c + (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).2 + 1 ≤ _
  omega

/-- The counted insertion fold: each insertion into a valid tree of size `≤ b` costs
`≤ 3 log₂ (b+1) + 10` (with the step's own unit). -/
theorem foldl_insertC_cost (b : ℕ) :
    ∀ (B : List ℤ) (t : Ordnode ℤ) (c : ℕ), Valid t → size t + B.length ≤ b →
      (B.foldl (fun p z => let i := insertC z p.1; (i.1, p.2 + i.2 + 1)) (t, c)).2 ≤
        c + B.length * (3 * Nat.log 2 (b + 1) + 10)
  | [], _, _, _, _ => by simp
  | z :: B, t, c, hv, hs => by
    rw [List.foldl_cons]
    dsimp only
    rw [insertC_fst]
    have hv' := Ordnode.insert.valid z hv
    have hsz : size (Ordnode.insert z t) ≤ size t + 1 := by
      rw [size_eq_card hv', size_eq_card hv, tset_insert hv]
      exact Finset.card_insert_le _ _
    simp only [List.length_cons] at hs ⊢
    have ih := foldl_insertC_cost b B (Ordnode.insert z t) (c + (insertC z t).2 + 1) hv'
      (by omega)
    dsimp only at ih
    have h1 := insertC_cost z t
    have h2 := hgt_le_log hv
    have h3 : Nat.log 2 (size t + 1) ≤ Nat.log 2 (b + 1) := Nat.log_mono_right (by omega)
    rw [add_one_mul]
    omega

/-- The counted rank fold costs `≤ 1 + |us| (hgt T + 2)`. -/
theorem foldr_rankC_cost (T : Ordnode ℤ) :
    ∀ us : List ℤ,
      (us.foldr (fun u p =>
        let g := rankC u T
        ((u, (g.1 : ℤ)) :: p.1, p.2 + g.2 + 1)) (([] : List (ℤ × ℤ)), 1)).2 ≤
        1 + us.length * (hgt T + 2)
  | [] => by simp
  | u :: us => by
    rw [List.foldr_cons]
    have ih := foldr_rankC_cost T us
    dsimp only at ih ⊢
    have h1 := rankC_cost u T
    simp only [List.length_cons]
    rw [add_one_mul]
    omega

/-! ### The three bounds -/

theorem foldl_addRecC_cost (cM : ℕ) (sF : State) (bt : List (Ordnode ℤ)) (del : Bool)
    (H HB : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (trees : List (Option PTree)) (c : ℕ),
      recs.Pairwise (fun r r' => r.1 < r'.1) →
      (∀ r ∈ recs, ∀ t, trees.getD (r.1 + 1) none = some t → t.Sorted ∧ t.height ≤ H) →
      (∀ r ∈ recs, hgt (bt.getD (r.1 + 1) Ordnode.nil) ≤ HB) →
      (recs.foldl (addRecC cM sF bt del) (trees, c)).2 ≤ c + recs.length * addBound cM H HB := by
  intro recs
  induction recs with
  | nil => intro trees c _ _ _; simp
  | cons r rest ih =>
    intro trees c hp ht hb
    rw [List.foldl_cons]
    obtain ⟨hr, hp'⟩ := List.pairwise_cons.1 hp
    have h1 := addRecC_cost_le cM sF bt del H HB trees c r (ht r List.mem_cons_self)
      (hb r List.mem_cons_self)
    have h2 := ih (addRecC cM sF bt del (trees, c) r).1 (addRecC cM sF bt del (trees, c) r).2 hp'
      (fun r' hr' t h => by
        rw [addRecC_getD_ne cM sF bt del trees c r (by have := hr r' hr'; omega)] at h
        exact ht r' (List.mem_cons_of_mem _ hr') t h)
      (fun r' hr' => hb r' (List.mem_cons_of_mem _ hr'))
    rw [Prod.mk.eta] at h2
    simp only [List.length_cons, add_one_mul]
    omega

theorem foldl_ttStepC_cost (del : Bool) (L : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)) (c : ℕ),
      recs.Pairwise (fun r r' => r.1 < r'.1) →
      (∀ r ∈ recs, Valid (tt.getD r.1 Ordnode.nil) ∧ size (tt.getD r.1 Ordnode.nil) ≤ L) →
      (recs.foldl (ttStepC del) (tt, c)).2 ≤
        c + recs.length * (2 * (3 * Nat.log 2 (L + 1) + 9) + 1) := by
  intro recs
  induction recs with
  | nil => intro tt c _ _; simp
  | cons r rest ih =>
    intro tt c hp ht
    rw [List.foldl_cons]
    obtain ⟨hr, hp'⟩ := List.pairwise_cons.1 hp
    have h1 := ttStepC_cost_le del L tt c r (ht r List.mem_cons_self).1
      (ht r List.mem_cons_self).2
    have h2 := ih (ttStepC del (tt, c) r).1 (ttStepC del (tt, c) r).2 hp'
      (fun r' hr' => by
        have e : (ttStepC del (tt, c) r).1.getD r'.1 Ordnode.nil = tt.getD r'.1 Ordnode.nil :=
          getD_set_ne_cs _ (by have := hr r' hr'; omega) _ _
        rw [e]
        exact ht r' (List.mem_cons_of_mem _ hr'))
    rw [Prod.mk.eta] at h2
    simp only [List.length_cons, add_one_mul]
    omega

theorem buildTreeC_cost (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (k b R : ℕ)
    (hB : (blk s k).length ≤ b) (hR : hgt (tt.getD (k - 1) Ordnode.nil) ≤ R) :
    (buildTreeC cM s tt k).2 ≤ buildBound cM b R := by
  have hw1 := foldl_insertC_fst (blk s k) Ordnode.nil 1
  have hw2 := foldl_insertC_cost b (blk s k) Ordnode.nil 1 Ordnode.valid_nil (by simpa using hB)
  obtain ⟨hwv, hwt⟩ := buildFold_spec (blk s k) Ordnode.nil Ordnode.valid_nil
  rw [tset_nil, Finset.union_empty] at hwt
  unfold buildTreeC
  dsimp only
  dsimp only at hw1 hw2
  rw [hw1]
  generalize (blk s k).foldl (fun t z => Ordnode.insert z t) Ordnode.nil = w at hwv hwt hw2 ⊢
  set X := 3 * Nat.log 2 (b + 1) + 10 with hX
  set T := tt.getD (k - 1) Ordnode.nil with hT
  have hsz : size w ≤ b := by
    rw [size_eq_card hwv, hwt]
    exact (List.toFinset_card_le _).trans hB
  have hus : (w.toList.map (· - 1)).length ≤ b := by
    rw [List.length_map, length_toList hwv.sz]
    exact hsz
  generalize w.toList.map (· - 1) = us at hus ⊢
  have hls := foldr_rankC_cost T us
  dsimp only at hls
  rw [foldr_rankC_fst]
  have hhgt : hgt w + 2 ≤ X := by
    have h1 := hgt_le_log hwv
    have h2 : Nat.log 2 (size w + 1) ≤ Nat.log 2 (b + 1) := Nat.log_mono_right (by omega)
    omega
  have hbuild : (PTree.buildC (winZ (blk s k)) cM w
      (us.map (fun u => (u, ((rankC u T).1 : ℤ))))).2 ≤
      2 * b * (X * (2 * (Nat.clog 2 b + cM + 1) + 1) + 1) + 1 := by
    rcases eq_or_ne (us.map (fun u => (u, ((rankC u T).1 : ℤ)))) [] with h | h
    · rw [h, PTree.buildC]
      omega
    · have h1 := PTree.buildC_cost (winZ (blk s k)) cM w _ h
      rw [List.length_map] at h1
      have h2 : Nat.clog 2 us.length ≤ Nat.clog 2 b := Nat.clog_mono_right 2 hus
      have h3 : PTree.thrBound cM w (Nat.clog 2 us.length) ≤
          X * (2 * (Nat.clog 2 b + cM + 1) + 1) :=
        Nat.mul_le_mul hhgt (by omega)
      have h4 : (2 * us.length - 1) * (PTree.thrBound cM w (Nat.clog 2 us.length) + 1) ≤
          2 * b * (X * (2 * (Nat.clog 2 b + cM + 1) + 1) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  have h5 : (blk s k).length * X ≤ b * X := Nat.mul_le_mul_right _ hB
  have h6 : us.length * (hgt T + 2) ≤ b * (R + 2) := Nat.mul_le_mul hus (by omega)
  unfold buildBound
  rw [← hX]
  omega

end DynLIS
