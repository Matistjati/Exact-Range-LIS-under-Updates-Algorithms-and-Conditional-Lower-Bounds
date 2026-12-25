import DynLIS.CorrectnessTree

/-!
# The tree work of a phase (§6's time content inside the algorithm)

AGENT_REVIEW4.md S1. `phaseT` returns, as its third component, the number of thresholds
that its interval-adds recomputed, summed by `addRec` from the very `rangeAdd` calls whose
trees it stores. **Trusted:** `TreeShape` and the statements of `initT_shape`,
`phaseT_shape`, `updateT_shape`, `runT_shape` and `phaseT_repairs`; also `PTree.rangeAdd`'s
count (CLAUDE.md rule 1, AGENT_REVIEW5.md N2). This bounds the count *of the trees the model
stores* only together with the reviewed text of `addRec`/`phaseT` (rule 1a(d)): a model that
counts one tree and stores another satisfies these statements too (`Smoke/Review/R5_Cheat.lean`).

Together they say that in every phase the model ever executes (including the second phase
of an update), the interval-adds recompute at most `2⌈log₂ b⌉ · (K + 1)` thresholds. No
invariant beyond the trees' shape is needed: `rangeAdd` keeps the shape, and the rebuilt
tree of block `k₀` has height `≤ ⌈log₂ b⌉` (P13f).
-/

namespace DynLIS

/-- Every stored tree of a block `j ≥ 1` is sorted, with height `≤ ⌈log₂ b⌉`. -/
def TreeShape (ts : TState) : Prop :=
  ∀ j t, 1 ≤ j → ts.trees.getD j none = some t → t.Sorted ∧ t.height ≤ Nat.clog 2 ts.s.b

theorem buildTree_shape (s : State) (j : ℕ) (t : PTree) (h : buildTree s j = some t) :
    t.Sorted ∧ t.height ≤ Nat.clog 2 s.b := by
  have := treeOK_buildTree s j
  rw [h] at this
  obtain ⟨hs, -, -, hh⟩ := this
  exact ⟨hs, hh.trans (Nat.clog_mono_right 2 (blk_length_le s j))⟩

theorem foldl_addRec_shape (s : State) (del : Bool) (H : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (p : List (Option PTree) × ℕ),
      (∀ j t, 1 ≤ j → p.1.getD j none = some t → t.Sorted ∧ t.height ≤ H) →
      (∀ j t, 1 ≤ j → (recs.foldl (addRec s del) p).1.getD j none = some t →
        t.Sorted ∧ t.height ≤ H) ∧
      (recs.foldl (addRec s del) p).2 ≤ p.2 + 2 * H * recs.length := by
  intro recs
  induction recs with
  | nil => intro p h; exact ⟨h, by simp⟩
  | cons r rest ih =>
    intro p h
    have hstep1 : ∀ j t, 1 ≤ j → (addRec s del p r).1.getD j none = some t →
        t.Sorted ∧ t.height ≤ H := by
      intro j t hj ht
      rw [addRec_getD] at ht
      by_cases hjr : r.1 + 1 = j
      · rw [ite_eq_left hjr] at ht
        rcases hp : p.1.getD j none with _ | t0
        · rw [hp] at ht
          cases ht
        · rw [hp] at ht
          simp only [Option.map_some, Option.some.injEq] at ht
          subst ht
          obtain ⟨hs, hh⟩ := h j t0 hj hp
          refine ⟨?_, (PTree.height_rangeAdd _ _ _ _ _ t0).trans hh⟩
          unfold PTree.Sorted
          rw [PTree.fst_rangeAdd _ _ _ _ _ t0 hs]
          exact hs
      · rw [ite_eq_right hjr] at ht
        exact h j t hj ht
    have hstep2 : (addRec s del p r).2 ≤ p.2 + 2 * H := by
      unfold addRec
      split
      · omega
      · rename_i t0 hp
        obtain ⟨hs, hh⟩ := h _ t0 (by omega) hp
        apply Nat.add_le_add_left
        exact (PTree.rangeAdd_count _ _ t0 hs _ _ _).trans (by omega)
    obtain ⟨h1, h2⟩ := ih (addRec s del p r) hstep1
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, List.length_cons, Nat.mul_succ]
    omega

theorem length_waveFromT (s : State) (trees : List (Option PTree)) (del : Bool) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ), (waveFromT s trees del fuel k α β).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro k α β; simp [waveFromT]
  | succ fuel ih =>
    intro k α β
    simp only [waveFromT]
    split_ifs
    · simp
    · split
      · simp
      · rename_i L β' _
        simp only [List.length_cons]
        have := ih (k + 1) L β'
        omega

theorem length_recs_waveT (ts : TState) (x : ℕ) (o : Option ℤ) :
    (waveT ts.trees (replay ts.s x o)).recs.length ≤ numBlocks ts.s + 1 := by
  unfold waveT
  split
  · simp
  · rename_i α β _
    simp only [List.length_cons]
    have := length_waveFromT (replay ts.s x o).s ts.trees (replay ts.s x o).del
      (numBlocks (replay ts.s x o).s) ((replay ts.s x o).k₀ + 1) α β
    have e : numBlocks (replay ts.s x o).s = numBlocks ts.s := numBlocks_setArr ts.s x o
    omega

theorem initT_shape (A₀ : List ℤ) (b : ℕ) : TreeShape (initT A₀ b) := by
  intro j t hj ht
  simp only [initT] at ht
  by_cases hjK : j < numBlocks (init A₀ b) + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hjK)] at ht
    simp only [List.getElem_map, List.getElem_range, ite_eq_right (show ¬ j = 0 by omega)] at ht
    exact buildTree_shape _ _ t ht
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hjK)] at ht
    cases ht

theorem phaseT_shape (ts : TState) (x : ℕ) (o : Option ℤ) (h : TreeShape ts) :
    TreeShape (phaseT ts x o).1 := by
  intro j t hj ht
  have hq := (foldl_addRec_shape (apply (waveT ts.trees (replay ts.s x o))).1
    (waveT ts.trees (replay ts.s x o)).del (Nat.clog 2 ts.s.b)
    (waveT ts.trees (replay ts.s x o)).recs (ts.trees, 0) h).1
  change (((waveT ts.trees (replay ts.s x o)).recs.foldl
    (addRec (apply (waveT ts.trees (replay ts.s x o))).1 (waveT ts.trees (replay ts.s x o)).del)
      (ts.trees, 0)).1.set (replay ts.s x o).k₀
        (buildTree (apply (waveT ts.trees (replay ts.s x o))).1 (replay ts.s x o).k₀)).getD j none
      = some t at ht
  change t.Sorted ∧ t.height ≤ Nat.clog 2 ts.s.b
  rw [List.getD_eq_getElem?_getD, List.getElem?_set] at ht
  split_ifs at ht with h1 h2
  · exact buildTree_shape (apply (waveT ts.trees (replay ts.s x o))).1 _ t (by simpa using ht)
  · simp at ht
  · rw [← List.getD_eq_getElem?_getD] at ht
    exact hq j t hj ht

theorem updateT_shape (ts : TState) (x : ℕ) (y : ℤ) (h : TreeShape ts) :
    TreeShape (updateT ts x y) := by
  unfold updateT
  split_ifs
  · have h0 : TreeShape { ts with s := { ts.s with W := insert y ts.s.W } } := h
    have h2 := phaseT_shape _ x (some y) (phaseT_shape _ x none h0)
    exact h2
  · exact h

theorem runT_shape (A₀ : List ℤ) (b : ℕ) (ops : List (ℕ × ℤ)) :
    TreeShape (runT (initT A₀ b) ops) := by
  suffices H : ∀ ts, TreeShape ts → TreeShape (runT ts ops) from H _ (initT_shape A₀ b)
  induction ops with
  | nil => exact fun ts h => h
  | cons o ops ih => exact fun ts h => ih _ (updateT_shape ts o.1 o.2 h)

/-- **Tree work per phase** (§6 + §9 step 3). From any state with well-shaped trees (every
reachable state and every intermediate state of an update, by `initT_shape`,
`phaseT_shape`), the interval-adds of one phase recompute at most `2⌈log₂ b⌉ · (K + 1)`
thresholds, counted by the model itself. -/
theorem phaseT_repairs (ts : TState) (x : ℕ) (o : Option ℤ) (h : TreeShape ts) :
    (phaseT ts x o).2.2 ≤ 2 * Nat.clog 2 ts.s.b * (numBlocks ts.s + 1) := by
  have hq := (foldl_addRec_shape (apply (waveT ts.trees (replay ts.s x o))).1
    (waveT ts.trees (replay ts.s x o)).del (Nat.clog 2 ts.s.b)
    (waveT ts.trees (replay ts.s x o)).recs (ts.trees, 0) h).2
  have hl := length_recs_waveT ts x o
  change ((waveT ts.trees (replay ts.s x o)).recs.foldl
    (addRec (apply (waveT ts.trees (replay ts.s x o))).1 (waveT ts.trees (replay ts.s x o)).del)
      (ts.trees, 0)).2 ≤ _
  exact hq.trans (by simpa using Nat.mul_le_mul_left (2 * Nat.clog 2 ts.s.b) hl)

end DynLIS
