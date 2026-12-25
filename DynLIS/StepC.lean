import DynLIS.AlgorithmC
import DynLIS.PTreeCost
import DynLIS.CorrectnessPC

/-!
# Counted step 3 and rebuild compute the path-copying model's (P19, C3 part 2)

PLAN.md §9. `changeTreeC`, the counted tails-tree fold, the `addRecC` fold (interval-adds by
`rangeAddC`) and `buildTreeC` compute what `phaseR` computes.

**The statements below are the interface fixed by PLAN.md §9; do not change them.**
Add helper lemmas freely.
-/

namespace DynLIS

open _root_.Ordnode

theorem changeTreeC_fst (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) :
    (changeTreeC del α β t).1 = changeTree del α β t := by
  unfold changeTreeC changeTree
  cases del <;> cases β <;> simp [insertC_fst, eraseC_fst]

/-- `set` at `i` of a function of the old entry is `modify` (also out of range). -/
theorem set_getD_eq_modify {α : Type} (l : List α) (i : ℕ) (f : α → α) (d : α) :
    l.set i (f (l.getD i d)) = l.modify i f := by
  apply List.ext_getElem
  · simp
  · intro m h₁ h₂
    simp only [List.getElem_set, List.getElem_modify]
    split <;> rename_i h
    · subst h
      rw [List.getD_eq_getElem _ _ (by simpa using h₁)]
    · rfl

/-- The counted tails-tree fold of `phaseC` computes the one of `phaseR`. -/
theorem foldl_changeTreeC_fst (del : Bool) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)) (c : ℕ),
      (recs.foldl (fun a r =>
        let u := changeTreeC del r.2.1 r.2.2 (a.1.getD r.1 Ordnode.nil)
        (a.1.set r.1 u.1, a.2 + u.2 + 1)) (tt, c)).1 =
      recs.foldl (fun tt r => tt.modify r.1 (changeTree del r.2.1 r.2.2)) tt := by
  intro recs
  induction recs with
  | nil => intro tt c; rfl
  | cons r rest ih =>
    intro tt c
    rw [List.foldl_cons, List.foldl_cons, ih, changeTreeC_fst, set_getD_eq_modify]

/-- The `addRecC` fold computes the `addRec` fold: records touch distinct blocks, each
touched tree is sorted and valid for its block, and each touched block's breakpoint tree
holds the block's values. -/
theorem foldl_addRecC_fst (cM : ℕ) (sF : State) (bt : List (Ordnode ℤ)) (del : Bool) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (trees : List (Option PTree)) (c c' : ℕ),
      recs.Pairwise (fun r r' => r.1 < r'.1) →
      (∀ r ∈ recs, ∀ t, trees.getD (r.1 + 1) none = some t →
        t.Sorted ∧ PTree.Valid (winZ (blk sF (r.1 + 1))) t) →
      (∀ r ∈ recs, Valid (bt.getD (r.1 + 1) Ordnode.nil) ∧
        tset (bt.getD (r.1 + 1) Ordnode.nil) = (blk sF (r.1 + 1)).toFinset) →
      (recs.foldl (addRecC cM sF bt del) (trees, c)).1 =
        (recs.foldl (addRec sF del) (trees, c')).1 := by
  intro recs
  induction recs with
  | nil => intro trees c c' _ _ _; rfl
  | cons r rest ih =>
    intro trees c c' hp ht hb
    rw [List.pairwise_cons] at hp
    rw [List.foldl_cons, List.foldl_cons]
    rcases hr : trees.getD (r.1 + 1) none with _ | t
    · have e1 : addRecC cM sF bt del (trees, c) r = (trees, c + 1) := by
        simp only [addRecC, hr]
      have e2 : addRec sF del (trees, c') r = (trees, c') := by
        simp only [addRec, hr]
      rw [e1, e2]
      exact ih trees _ _ hp.2 (fun r' hr' => ht r' (List.mem_cons_of_mem _ hr'))
        (fun r' hr' => hb r' (List.mem_cons_of_mem _ hr'))
    · obtain ⟨hs, hv⟩ := ht r List.mem_cons_self t hr
      obtain ⟨hWT, hWTW⟩ := hb r List.mem_cons_self
      have hq := PTree.rangeAddC_fst (winZ (blk sF (r.1 + 1))) cM (blk sF (r.1 + 1)).toFinset
        (bt.getD (r.1 + 1) Ordnode.nil) (mongeTri_winZ _) (pieceConstV_winZ _) hWT hWTW t hs hv
      simp only [addRecC, addRec, hr, hq]
      apply ih _ _ _ hp.2 _ (fun r' hr' => hb r' (List.mem_cons_of_mem _ hr'))
      intro r' hr' t' ht'
      have hne : r.1 + 1 ≠ r'.1 + 1 := by have := hp.1 r' hr'; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
        at ht'
      exact ht r' (List.mem_cons_of_mem _ hr') t' ht'

/-- The counted insertion fold builds the same tree as the plain one. -/
theorem foldl_insertC_fst :
    ∀ (B : List ℤ) (t : Ordnode ℤ) (c : ℕ),
      (B.foldl (fun p z => let i := insertC z p.1; (i.1, p.2 + i.2 + 1)) (t, c)).1 =
        B.foldl (fun t z => Ordnode.insert z t) t
  | [], _, _ => rfl
  | z :: B, t, c => by
    rw [List.foldl_cons, List.foldl_cons, ← foldl_insertC_fst B _ (c + (insertC z t).2 + 1),
      ← insertC_fst]

/-- The counted rank fold lists each candidate with its rank. -/
theorem foldr_rankC_fst (T : Ordnode ℤ) :
    ∀ us : List ℤ,
      (us.foldr (fun u p =>
        let g := rankC u T
        ((u, (g.1 : ℤ)) :: p.1, p.2 + g.2 + 1)) (([] : List (ℤ × ℤ)), 1)).1 =
        us.map (fun u => (u, ((rankC u T).1 : ℤ)))
  | [] => rfl
  | u :: us => by
    rw [List.foldr_cons, List.map_cons, ← foldr_rankC_fst T us]

/-- A strictly increasing list is the sorted list of its elements. -/
theorem sort_toFinset_of_lt {l : List ℤ} (h : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  (List.toFinset_sort _ (h.imp ne_of_lt)).2 (h.imp le_of_lt)

/-- The counted rebuild computes `buildTree`, and a valid breakpoint tree of the block. -/
theorem buildTreeC_fst (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (k : ℕ)
    (hT : Valid (tt.getD (k - 1) Ordnode.nil))
    (hTk : tset (tt.getD (k - 1) Ordnode.nil) = s.tails.getD (k - 1) ∅) :
    (buildTreeC cM s tt k).1.1 = buildTree s k ∧ Valid (buildTreeC cM s tt k).1.2 ∧
      tset (buildTreeC cM s tt k).1.2 = (blk s k).toFinset := by
  set B := blk s k with hB
  set T := tt.getD (k - 1) Ordnode.nil with hTdef
  set w := B.foldl (fun t z => Ordnode.insert z t) Ordnode.nil with hw
  obtain ⟨hwv, hwt⟩ := buildFold_spec B Ordnode.nil Ordnode.valid_nil
  rw [tset_nil, Finset.union_empty] at hwt
  have hw2 : (buildTreeC cM s tt k).1.2 = w := by
    simp only [buildTreeC]
    exact foldl_insertC_fst B _ 1
  refine ⟨?_, hw2 ▸ hwv, hw2 ▸ hwt⟩
  -- the candidates, in order
  have hlt : w.toList.Pairwise (· < ·) := toList_pairwise hwv.ord
  have hcand : w.toList.map (· - 1) = candList s k := by
    have hlt' : (w.toList.map (· - 1)).Pairwise (· < ·) :=
      List.pairwise_map.2 (hlt.imp fun h => by omega)
    have himg : (w.toList.map (· - 1)).toFinset = w.toList.toFinset.image (· - 1) := by
      ext a; simp
    rw [candList, cands, ← sort_toFinset_of_lt hlt', himg]
    congr 2
  have hrank : ∀ u, ((rankC u T).1 : ℤ) = (stored s (k - 1) u : ℤ) := by
    intro u
    rw [rankC_fst hT, hTk]
    rfl
  have hls : (w.toList.map (· - 1)).map (fun u => (u, ((rankC u T).1 : ℤ))) =
      (candList s k).map (fun u => (u, (stored s (k - 1) u : ℤ))) := by
    rw [hcand]
    exact List.map_congr_left (fun u _ => by rw [hrank])
  have hfst : ((candList s k).map (fun u => (u, (stored s (k - 1) u : ℤ)))).map Prod.fst =
      candList s k := by
    rw [List.map_map]
    exact List.map_id' _
  simp only [buildTreeC]
  rw [foldl_insertC_fst, ← hw, foldr_rankC_fst, ← hTdef, hls,
    PTree.buildC_fst (winZ B) cM B.toFinset w (mongeTri_winZ _) (pieceConstV_winZ _) hwv hwt _
      (by rw [hfst]; exact sort_lt _)]
  rfl

end DynLIS
