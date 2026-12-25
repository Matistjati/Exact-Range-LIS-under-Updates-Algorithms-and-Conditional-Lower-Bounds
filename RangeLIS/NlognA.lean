import RangeLIS.NlognCost

/-!
# Point assignments: the count of nodes belongs to the structure of Theorem A, and is `O(n log n)`

Proofs. `assignT_forget`, `initT_forget`, `leanAssignT_forget`, `leanBuildT_forget`: the counted operations have the value and the
steps of the original ones. `phaseT_made`, `assignT_made`, `initT_made`: how many nodes a phase, an assignment and
preprocessing create. `Reach.own`: the parts that are not shared.
-/

namespace RangeLIS

namespace SqrtAlg

open Steps DynLIS Tally

/-! ### The same operations -/

theorem phaseT_forget (S : SqState) (x : ℕ) (new : Option ℤ) : forget (phaseT S x new) = phaseS S x new := by
  simp only [phaseT, phaseS, forget_bind, forget_plain, forget_trees, forget_pure]

theorem assignT_forget (S : SqState) (x : ℕ) (y : Option ℤ) : forget (assignT S x y) = assignS S x y := by
  cases y <;> cases ho : S.arr.getD x none <;>
    simp only [assignT, assignS, forget_bind, forget_plain, forget_ite, forget_pure, phaseT_forget, ho]

theorem buildBlocksT_forget (A : Array (Option ℤ)) (b : ℕ) : ∀ (cnt k : ℕ) (T : Ordnode ℤ),
    forget (buildBlocksT A b k cnt T) = buildBlocks A b k cnt T
  | 0, _, _ => rfl
  | cnt + 1, k, T => by
    simp only [buildBlocksT, buildBlocks, forget_bind, forget_plain, forget_trees, forget_pure,
      buildBlocksT_forget A b cnt]

theorem initT_forget (b : ℕ) (a : Arr) : forget (initT b a) = initS b a := by
  simp only [initT, initS, forget_bind, forget_plain, forget_pure, buildBlocksT_forget]

theorem balBuildT_forget (a : Arr) : forget (balBuildT a) = balAlg.build a := by
  simp only [balBuildT, balAlg, forget_bind, forget_plain, initT_forget]

theorem leanBuildT_forget (a : Arr) : forget (leanBuildT a) = balAlgLean.build a := by
  simp only [leanBuildT, balAlgLean, renew, Renew.build, forget_bind, forget_plain, forget_pure, balBuildT_forget]
  rfl

theorem leanAssignT_forget (S : Renew.State balAlg) (x : ℕ) (v : Option ℤ) :
    forget (leanAssignT S x v) = balAlgLean.assign S x v := by
  simp only [leanAssignT, balAlgLean, renew, Renew.assign, forget_bind, forget_plain, forget_ite, forget_pure,
    balBuildT_forget]
  erw [assignT_forget]
  rfl

/-- **The counted run is the run** of `balAlgLean`. -/
theorem leanRunT_fst (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : (leanRunT a₀ ops).1 = balAlgLean.run a₀ ops := by
  induction ops using List.reverseRecOn with
  | nil => exact val_of_forget (leanBuildT_forget a₀)
  | append_singleton ops o ih =>
    have h1 : leanRunT a₀ (ops ++ [o]) = leanStep (leanRunT a₀ ops) o := by simp [leanRunT, List.foldl_append]
    have h2 : balAlgLean.run a₀ (ops ++ [o]) = (balAlgLean.assign (balAlgLean.run a₀ ops) o.1 o.2).val := by
      simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, List.foldl_append]
    rw [h1, h2, ← ih]
    exact val_of_forget (leanAssignT_forget _ _ _)

/-! ### Nodes created -/

/-- What the bounds use about a state. -/
structure Fit (S : SqState) (n b : ℕ) : Prop where
  size : S.arr.size = n
  b : S.b = b
  vers : TreesLe n S.vers

theorem fit_of {S : SqState} {v : VState} {ts : TState} (h : SRel S v) (q : VQ v ts) : Fit S S.arr.size S.b := by
  have hn : ts.s.arr.length = S.arr.size := by rw [← q.arr, h.arr]; simp
  refine ⟨rfl, rfl, fun k => ?_⟩
  have h1 := (q.tt.2 k).1
  have h2 := tt_size_le q.inv q.tt k
  rw [h.vers, ← getD_toList] at h1 h2
  exact ⟨h1, hn ▸ h2⟩

/-- The nodes created by one phase. -/
def phaseM (n b : ℕ) : ℕ := 4 * (2 * replayE b (n + b) + ((blocks n b + 1) * (chgE (n + blocks n b + 1) + 2) + 1))

theorem phaseM_of {n b A B C l : ℕ} (hA : A ≤ replayE b (n + b)) (hB : B ≤ replayE b (n + b))
    (hC : C ≤ l * (chgE (n + blocks n b + 1) + 2) + 1) (hl : l ≤ blocks n b + 1) :
    4 * A + (4 * B + 4 * C) ≤ phaseM n b := by
  have := Nat.mul_le_mul_right (chgE (n + blocks n b + 1) + 2) hl
  unfold phaseM; omega

theorem phaseT_made {S : SqState} {n b : ℕ} (h : Fit S n b) (x : ℕ) (new : Option ℤ) :
    (phaseT S x new).made ≤ phaseM n b := by
  obtain ⟨rfl, rfl, hv⟩ := h
  have hl : ∀ (A : Array (Option ℤ)) lo, (cellVals A lo S.b).val.length ≤ S.b := fun A lo => by
    rw [(cellVals_spec A S.b lo).1]; unfold DynLIS.vals
    exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
  have r1 := fun A lo ev => (replayS_cost (l := (cellVals A lo S.b).val) (hv (x / S.b)).1 ev (hl A lo)
    (Nat.add_le_add_right (hv (x / S.b)).2 _)).2.2
  have w1 : ∀ (nw : Option ℤ) (k : ℕ) (α β : WithTop ℤ),
      (waveS ⟨S.b, S.arr.setIfInBounds x nw, S.idx, S.trees, S.vers, S.wk, S.bt⟩ nw.isNone k α β).val.length ≤
        blocks S.arr.size S.b + 1 := fun nw k α β => by
    have := waveS_length ⟨S.b, S.arr.setIfInBounds x nw, S.idx, S.trees, S.vers, S.wk, S.bt⟩ nw.isNone k α β
    simpa only [Array.size_setIfInBounds] using this
  have key : ∀ (T : Ordnode ℤ) (l l' ev : List ℤ) (R : List (ℕ × ℤ × WithTop ℤ)),
      (replayS l T []).cost ≤ replayE S.b (S.arr.size + S.b) → (replayS l' T ev).cost ≤ replayE S.b (S.arr.size + S.b) →
      R.length ≤ blocks S.arr.size S.b + 1 →
      4 * (replayS l T []).cost + (4 * (replayS l' T ev).cost + 4 * (changesS new.isNone R S.vers).cost) ≤
        phaseM S.arr.size S.b := fun T l l' ev R h1 h2 h3 =>
    phaseM_of h1 h2 (changesS_cost _ R S.vers S.arr.size _ hv (by omega)) h3
  simp only [phaseT, made_bind, made_plain, made_trees, made_pure, val_plain, val_trees, Nat.zero_add, Nat.add_zero]
  exact key _ _ _ _ _ (r1 _ _ _) (r1 _ _ _) (w1 _ _ _ _)

theorem assignT_made {S : SqState} {v : VState} {ts : TState} (h : SRel S v) (hok : VOK v ts) (x : ℕ) (y : Option ℤ) :
    (assignT S x y).made ≤ 2 * phaseM S.arr.size S.b := by
  by_cases hx : x < S.arr.size
  · have hlen : ts.s.arr.length = S.arr.size := by rw [← hok.q.arr, h.arr]; simp
    obtain ⟨hm, -, -⟩ := phase1V_spec (cW S.b) (phaseE S.arr.size S.b) v ts x y hok (hlen.symm ▸ hx)
    obtain ⟨a1, -⟩ := half1S_spec h hok.q hx y
    have hs : (half1S S x y).val.arr.size = S.arr.size := by
      have e1 : (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).1.arr.length = ts.s.arr.length := by
        rw [hm.q.arr, hm.arr, List.length_set]
      rw [a1.arr, hlen] at e1
      simpa using e1
    have hb' : (half1S S x y).val.b = S.b := by rw [← a1.b, phase1V_b, h.b]
    have f0 := fit_of h hok.q
    have f1 := fit_of a1 hm.q
    rw [hs, hb'] at f1
    have g0 : ∀ wk, (phaseT ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩ x none).made ≤ phaseM S.arr.size S.b := by
      intro wk
      have f : Fit ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩ S.arr.size S.b := ⟨rfl, rfl, f0.vers⟩
      exact phaseT_made f x none
    have g1 := phaseT_made f1 x y
    have hp : ∀ T : SqState, (phaseS T x none).val = (phaseT T x none).val := fun T =>
      (val_of_forget (phaseT_forget T x none)).symm
    cases y <;> cases ho : S.arr.getD x none <;>
      simp only [half1S, ho, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Steps.val_bind,
        Steps.val_pure, hp] at g1 <;>
      simp only [assignT, hx, ho, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, made_bind,
        made_plain, val_plain, made_pure, Tally.val_pure, made_ite, ite_self, Nat.zero_add, Nat.add_zero]
    · exact Nat.zero_le _
    · exact (g0 _).trans (by omega)
    · exact g1.trans (by omega)
    · exact (Nat.add_le_add (g0 _) g1).trans (by omega)
  · simp only [assignT, hx, ↓reduceIte, made_bind, made_plain, made_pure]
    omega

theorem buildBlocksT_made {A : Array (Option ℤ)} {b : ℕ} {s : State} (hb : s.b = b) (ha : s.arr = A.toList) :
    ∀ cnt k, k + cnt ≤ numBlocks s → (buildBlocksT A b k cnt (tailsT s k)).made ≤ cnt * (4 * replayE b (A.size + b))
  | 0, _, _ => by simp [buildBlocksT]
  | cnt + 1, k, h => by
    have ih := buildBlocksT_made hb ha cnt (k + 1) (by omega)
    have hn : s.arr.length = A.size := by rw [ha]; simp
    obtain ⟨v1, v2⟩ := tailsT_ok s (j := k) (by omega)
    rw [hn] at v2
    have h1 : (replayS (blk s (k + 1)) (tailsT s k) []).val.1 = tailsT s (k + 1) :=
      (replayS_spec (blk s (k + 1)) ⟨tailsT s k, [], 0, 0⟩ []).1
    have h2 := (replayS_cost (l := blk s (k + 1)) v1 [] (hb ▸ blk_length_le s (k + 1))
      (Nat.add_le_add_right v2 b)).2.2
    simp only [buildBlocksT, made_bind, made_plain, made_trees, made_pure, val_plain, val_trees, cells_blk hb ha, h1,
      add_one_mul]
    omega

theorem initT_made (b : ℕ) (a : Arr) : (initT b a).made ≤ blocks a.length b * (4 * replayE b (a.length + b)) := by
  have h := buildBlocksT_made (A := a.toArray) (b := b) (s := ⟨b, a, [], ∅, 0⟩) rfl rfl (blocks a.length b) 0
    (by rw [Nat.zero_add]; exact le_rfl)
  change (buildBlocksT _ _ _ _ .nil).made ≤ _ at h
  simp only [initT, made_bind, made_plain, made_pure, val_plain, val_toArrayL, List.size_toArray, Nat.zero_add,
    Nat.add_zero] at h ⊢
  exact h

/-! ### The parts that are not shared -/

/-- **The parts that are not shared**, block by block. -/
theorem Reach.own {S : SqState} {a : Arr} {b : ℕ} (h : Reach S a b) (hz : Zero S) :
    S.own ≤ 3 * a.length + 2 + (blocks a.length b + 1) * (13 * b * (Nat.log 2 b + 1) + 4 * b + 7) := by
  obtain ⟨e1, e2, hb⟩ := h.fields
  obtain ⟨v, ts, h1, h2, h3, h4⟩ := h
  have hK : numBlocks ts.s = blocks a.length b := by unfold numBlocks blocks; rw [h3, h4]
  have hbl : ∀ j, (blk ts.s j).length ≤ b := fun j => h4 ▸ blk_length_le ts.s j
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
  rw [s1] at t1; rw [s2] at t2; rw [s4] at t4
  unfold SqState.own
  rw [e2, s3]
  generalize blocks a.length b + 1 = K at *
  have e : K * (13 * b * (Nat.log 2 b + 1) + 4 * b + 7) =
      K * (13 * b * (Nat.log 2 b + 1) + 3) + K * (2 * b + 1) + K + K * (2 * b + 2) := by ring
  rw [e]
  omega

end SqrtAlg

end RangeLIS
