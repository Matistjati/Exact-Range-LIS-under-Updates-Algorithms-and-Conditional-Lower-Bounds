import DynLIS.Correctness
import DynLIS.TreeRefine

/-!
# End-to-end correctness of the tree model

P18 for the model of `AlgorithmTree.lean`. **Trusted:** the statements of `runT_s`,
`algT_correct`, `runT_tails`, `runT_treeOK` and `phaseT_phiCalls`, and the
definitions `TreeOK'`/`TreeOK` in `TreeRefine.lean` (they appear in `runT_treeOK`). Everything else here is proof.

Route: the tree model computes exactly the spec-level model's states (`runT_s`), so
`alg_correct` transfers. The invariant `TreeInv` says that every block's tree agrees with
the stored `T_{j−1}` and the block. It gives `waveFromT = waveFrom` (`TreeRefine.lean`).
It is preserved because every record changes `T_k` by `±1_{[α,β)}` (`shift_of_relPair`),
which is exactly the interval-add on block `k+1`'s tree, and block `k₀`'s tree is rebuilt.
-/

namespace DynLIS

/-! ### Blocks other than `k₀` are unchanged by a phase -/

theorem blk_eq_of_set (s s' : State) (x : ℕ) (new : Option ℤ) (hb : 0 < s.b)
    (hb' : s'.b = s.b) (harr : s'.arr = s.arr.set x new) (j : ℕ) (hj : 1 ≤ j)
    (hne : j ≠ x / s.b + 1) : blk s' j = blk s j := by
  unfold blk
  rw [hb', harr]
  have e : j * s.b = (j - 1) * s.b + s.b := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    ring
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : j * s.b ≤ x := (Nat.le_div_iff_mul_le hb).1 (by omega)
    rw [List.drop_set, ite_eq_right_iff.2 (fun h => absurd h (by omega)), List.take_set_of_le (by omega)]
  · have h1 : x < (j - 1) * s.b := (Nat.div_lt_iff_lt_mul hb).1 (by omega)
    rw [drop_set_of_lt _ _ _ _ h1]

theorem numBlocks_setArr (s : State) (x : ℕ) (new : Option ℤ) :
    numBlocks (setArr s x new) = numBlocks s := by
  simp [numBlocks]

/-- The composition identity holds for a state satisfying `Inv` (P9 via `gmax_profile`). -/
theorem compOK_of_inv {s : State} (h : Inv s) (j : ℕ) (hj : 1 ≤ j) (hjK : j ≤ numBlocks s) :
    CompOK s j := by
  intro v hv
  have hpre : vals (s.arr.take (j * s.b)) = vals (s.arr.take ((j - 1) * s.b)) ++ blk s j := by
    have := vals_take_succ_mul s.arr s.b (j - 1)
    rw [Nat.sub_add_cancel hj] at this
    exact this
  have e1 : (fun u => (stored s (j - 1) u : ℤ)) =
      fun u => (profile (vals (s.arr.take ((j - 1) * s.b))) u : ℤ) := by
    funext u
    simp only [stored]
    rw [h.tails (j - 1) (by omega), profile_eq_card_patience]
  rw [e1, gmax_profile _ _ _ ?_ v hv, ← hpre]
  · simp only [stored]
    rw [h.tails j hjK, profile_eq_card_patience]
  · intro z hz
    rw [← hpre] at hz
    exact loOf_lt (h.hW z (mem_vals_of_mem_take hz))

/-! ### Building a tree -/

theorem treeOK_buildTree (s : State) (j : ℕ) : TreeOK s j (buildTree s j) := by
  unfold buildTree
  by_cases hB : blk s j = []
  · have : candList s j = [] := by
      unfold candList
      rw [cands_eq_empty hB]
      simp
    rw [this]
    simp only [List.map_nil]
    rw [PTree.build.eq_1]
    exact hB
  · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hB
    have hne : (candList s j).map (fun u => (u, (stored s (j - 1) u : ℤ))) ≠ [] := by
      intro h
      rw [List.map_eq_nil_iff] at h
      have : w - 1 ∈ candList s j := by
        unfold candList cands
        rw [Finset.mem_sort]
        exact Finset.mem_image.2 ⟨w, List.mem_toFinset.2 hw, rfl⟩
      rw [h] at this
      exact List.not_mem_nil this
    have hfst : ((candList s j).map (fun u => (u, (stored s (j - 1) u : ℤ)))).map Prod.fst =
        candList s j := by
      rw [List.map_map]
      exact List.map_id' _
    obtain ⟨t, hb, hl, hv, hh⟩ := PTree.build_spec (winZ (blk s j)) (blk s j).toFinset
      (mongeTri_winZ _) (pieceConstV_winZ _) _ (by rw [hfst]; exact sort_lt _) hne
    rw [hb]
    refine ⟨?_, hv, hl, hh.trans (Nat.clog_mono_right 2 ?_)⟩
    · unfold PTree.Sorted
      rw [hl, hfst]
      exact sort_lt _
    · rw [List.length_map]
      unfold candList cands
      rw [Finset.length_sort]
      exact Finset.card_image_le.trans (List.toFinset_card_le _)

/-! ### One record is one interval-add -/

theorem shift_of_relPair (del : Bool) {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ}
    (h : RelPair Th T α β) (u : ℤ) :
    (((changeSet del α β (if del then Th else T)).filter (· ≤ u)).card : ℤ) =
      ((if del then Th else T).filter (· ≤ u)).card + (if del then -1 else 1) * ind α β u := by
  rw [changeSet_spec del h]
  have hc := card_filter_of_relPair h u
  cases del with
  | true =>
    simp only [↓reduceIte, hc, ind]
    split_ifs <;> push_cast <;> ring
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hc, ind]
    split_ifs <;> push_cast <;> ring

/-- Interval-add keeps the tree's shape. -/
theorem PTree.height_rangeAdd (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) (t : PTree) :
    (PTree.rangeAdd M W lo hi δ t).1.height ≤ t.height := by
  induction t with
  | leaf u G =>
    simp only [PTree.rangeAdd]
    split_ifs <;> simp [PTree.height]
  | node thr tag l r ihl ihr =>
    simp only [PTree.rangeAdd]
    split_ifs
    · simp [PTree.height]
    · simp [PTree.height]
    · simp only [PTree.height]
      omega

theorem treeOK'_add_aux (B : List ℤ) (T T' : Finset ℤ) (δ α hi : ℤ) (P : ℤ → Prop)
    [DecidablePred P] (t : PTree) (h : TreeOK' B T (some t))
    (hhi : ∀ u ∈ (cands B).sort (· ≤ ·), (α ≤ u ∧ u ≤ hi ↔ P u))
    (hshift : ∀ u, ((T'.filter (· ≤ u)).card : ℤ) =
      (T.filter (· ≤ u)).card + δ * (if P u then 1 else 0)) :
    TreeOK' B T' (some (PTree.rangeAdd (winZ B) B.toFinset α hi δ t).1) := by
  obtain ⟨hs, hv, hl, hh⟩ := h
  have hspec := PTree.rangeAdd_spec (winZ B) B.toFinset (mongeTri_winZ B) (pieceConstV_winZ B)
    t hs hv α hi δ
  refine ⟨?_, hspec.1, ?_, (PTree.height_rangeAdd _ _ _ _ _ t).trans hh⟩
  · unfold PTree.Sorted
    rw [PTree.fst_rangeAdd _ _ _ _ _ t hs]
    exact hs
  · rw [hspec.2, hl, List.map_map]
    apply List.map_congr_left
    intro u hu
    simp only [Function.comp_apply, hshift u]
    by_cases h1 : P u
    · rw [ite_eq_left ((hhi u hu).2 h1), ite_eq_left h1]
      simp
    · rw [ite_eq_right (mt (hhi u hu).1 h1), ite_eq_right h1]
      simp

theorem treeOK'_add (B : List ℤ) (T T' : Finset ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ)
    (t : Option PTree) (h : TreeOK' B T t)
    (hshift : ∀ u, ((T'.filter (· ≤ u)).card : ℤ) =
      (T.filter (· ≤ u)).card + (if del then -1 else 1) * ind α β u) :
    TreeOK' B T' (t.map (fun t => (PTree.rangeAdd (winZ B) B.toFinset α
      (match β with
        | ⊤ => t.umax
        | (b : ℤ) => b - 1) (if del then -1 else 1) t).1)) := by
  rcases t with _ | t
  · exact h
  have hle : ∀ u ∈ (cands B).sort (· ≤ ·), u ≤ t.umax := by
    obtain ⟨hs, -, hl, -⟩ := h
    intro u hu
    apply PTree.le_umax t hs
    rw [hl, List.map_map]
    simpa using hu
  induction β using WithTop.recTopCoe with
  | top =>
    exact treeOK'_add_aux B T T' _ α t.umax (fun u => α ≤ u ∧ (u : WithTop ℤ) < ⊤) t h
      (fun u hu => by have := hle u hu; simp only [WithTop.coe_lt_top, and_true]; omega)
      (fun u => by rw [hshift u]; rfl)
  | coe b =>
    exact treeOK'_add_aux B T T' _ α (b - 1) (fun u => α ≤ u ∧ (u : WithTop ℤ) < (b : WithTop ℤ)) t h
      (fun u _ => by simp only [WithTop.coe_lt_coe]; omega)
      (fun u => by rw [hshift u]; rfl)

/-- The tree list after one record, read back. -/
theorem addRec_getD (s : State) (del : Bool) (p : List (Option PTree) × ℕ)
    (r : ℕ × ℤ × WithTop ℤ) (j : ℕ) :
    (addRec s del p r).1.getD j none =
      if r.1 + 1 = j then (p.1.getD j none).map (fun t => (PTree.rangeAdd
        (winZ (blk s (r.1 + 1))) (blk s (r.1 + 1)).toFinset r.2.1
        (match r.2.2 with
          | ⊤ => t.umax
          | (b : ℤ) => b - 1) (if del then -1 else 1) t).1)
      else p.1.getD j none := by
  unfold addRec
  split
  · rename_i h
    by_cases hj : r.1 + 1 = j
    · subst hj
      rw [ite_eq_left rfl, h]
      rfl
    · rw [ite_eq_right hj]
  · rename_i t h
    have hlt : r.1 + 1 < p.1.length := by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
      cases h
    simp only
    by_cases hj : r.1 + 1 = j
    · subst hj
      rw [ite_eq_left rfl, h, List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
      rfl
    · rw [ite_eq_right hj, List.getD_eq_getElem?_getD, List.getElem?_set_ne hj,
        ← List.getD_eq_getElem?_getD]

theorem length_addRec (s : State) (del : Bool) (p : List (Option PTree) × ℕ)
    (r : ℕ × ℤ × WithTop ℤ) : (addRec s del p r).1.length = p.1.length := by
  unfold addRec
  split
  · rfl
  · simp

theorem length_foldl_addRec (sF : State) (del : Bool) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (p : List (Option PTree) × ℕ),
      (recs.foldl (addRec sF del) p).1.length = p.1.length := by
  intro recs
  induction recs with
  | nil => intro _; rfl
  | cons r rest ih =>
    intro p
    rw [List.foldl_cons, ih, length_addRec]

/-- The interval-adds keep every tree other than `k₀`'s in step with the applied records. -/
theorem fold_addRec (sF : State) (del : Bool) (k₀ K : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (ts : List (Finset ℤ)) (p : List (Option PTree) × ℕ),
      ts.length = K + 1 →
      recs.Pairwise (fun r r' => r.1 < r'.1) →
      (∀ r ∈ recs, r.1 ≤ K ∧ ∀ u,
        (((changeSet del r.2.1 r.2.2 (ts.getD r.1 ∅)).filter (· ≤ u)).card : ℤ) =
          ((ts.getD r.1 ∅).filter (· ≤ u)).card + (if del then -1 else 1) * ind r.2.1 r.2.2 u) →
      (∀ j, 1 ≤ j → j ≤ K → j ≠ k₀ →
        TreeOK' (blk sF j) (ts.getD (j - 1) ∅) (p.1.getD j none)) →
      ∀ j, 1 ≤ j → j ≤ K → j ≠ k₀ →
        TreeOK' (blk sF j) ((applyRecs del recs ts).getD (j - 1) ∅)
          ((recs.foldl (addRec sF del) p).1.getD j none) := by
  intro recs
  induction recs with
  | nil => intro ts p _ _ _ h; exact h
  | cons r rest ih =>
    intro ts p hlen hpw hrecs h
    obtain ⟨hr, hrest⟩ := List.pairwise_cons.1 hpw
    obtain ⟨hrK, hrs⟩ := hrecs r List.mem_cons_self
    set ts' := ts.modify r.1 (changeSet del r.2.1 r.2.2) with hts'
    have hlen' : ts'.length = K + 1 := by rw [hts', List.length_modify, hlen]
    have hget : ∀ i, i ≤ K → ts'.getD i ∅ =
        if r.1 = i then changeSet del r.2.1 r.2.2 (ts.getD i ∅) else ts.getD i ∅ :=
      fun i hi => getD_modify _ _ _ _ (by omega)
    have e1 : applyRecs del (r :: rest) ts = applyRecs del rest ts' := rfl
    have e2 : (r :: rest).foldl (addRec sF del) p =
        rest.foldl (addRec sF del) (addRec sF del p r) := rfl
    rw [e1, e2]
    apply ih ts' _ hlen' hrest
    · intro r' hr'
      obtain ⟨h1, h2⟩ := hrecs r' (List.mem_cons_of_mem _ hr')
      refine ⟨h1, ?_⟩
      have := hr r' hr'
      rw [hget r'.1 h1, ite_eq_right (by omega)]
      exact h2
    · intro j hj hjK hjk
      rw [addRec_getD, hget (j - 1) (by omega)]
      by_cases hjr : r.1 + 1 = j
      · rw [ite_eq_left hjr, ite_eq_left (by omega)]
        subst hjr
        simp only [Nat.add_sub_cancel]
        exact treeOK'_add _ _ _ del r.2.1 r.2.2 _ (by simpa using h (r.1 + 1) hj hjK hjk) hrs
      · rw [ite_eq_right hjr, ite_eq_right (by omega)]
        exact h j hj hjK hjk

/-! ### The records of a phase -/

/-- Every record of the wave from block `k` on is a block `≥ k` with its true pair, and the
blocks increase. -/
theorem waveFrom_recs (s1 : State) (a : Arr) (x : ℕ) (y : ℤ) (del : Bool)
    (harr : s1.arr = if del then a.set x none else a.set x (some y))
    (hWhi : ∀ v ∈ vals (a.set x (some y)), v ∈ s1.W)
    (hWlo : ∀ v ∈ vals (a.set x none), v ∈ s1.W)
    (hstored : ∀ j ≤ numBlocks s1, s1.tails.getD j ∅ = oldT del a x y (j * s1.b)) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ),
      x < (k - 1) * s1.b → 1 ≤ k →
      RelPair (tHi a x y ((k - 1) * s1.b)) (tLo a x ((k - 1) * s1.b)) α β →
      (∀ r ∈ waveFrom s1 del fuel k α β, k ≤ r.1 ∧ r.1 ≤ numBlocks s1 ∧
        RelPair (tHi a x y (r.1 * s1.b)) (tLo a x (r.1 * s1.b)) r.2.1 r.2.2) ∧
      (waveFrom s1 del fuel k α β).Pairwise (fun r r' => r.1 < r'.1) := by
  intro fuel
  induction fuel with
  | zero => intro k α β _ _ _; simp [waveFrom]
  | succ fuel ih =>
    intro k α β hx hk hpair
    by_cases hK : numBlocks s1 < k
    · simp [waveFrom, hK]
    · have htails : s1.tails.getD (k - 1) ∅ = if del then tHi a x y ((k - 1) * s1.b)
          else tLo a x ((k - 1) * s1.b) := hstored (k - 1) (by omega)
      rcases search_step s1 a x y del k hx hk harr htails hWhi hWlo α β hpair with
        ⟨-, hnone⟩ | ⟨α', β', hrel, hsome⟩
      · simp [waveFrom, hK, hnone]
      · simp only [waveFrom, hK, ↓reduceIte, hsome]
        have hx' : x < (k + 1 - 1) * s1.b := by
          have := lt_of_lt_of_le hx (Nat.mul_le_mul_right s1.b (show k - 1 ≤ k by omega))
          simpa using this
        have hrel'' : RelPair (tHi a x y ((k + 1 - 1) * s1.b)) (tLo a x ((k + 1 - 1) * s1.b))
            α' β' := by simpa using hrel
        obtain ⟨h1, h2⟩ := ih (k + 1) α' β' hx' (by omega) hrel''
        refine ⟨?_, List.pairwise_cons.2 ⟨fun r hr => by have := h1 r hr; omega, h2⟩⟩
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨le_rfl, by omega, hrel⟩
        · have := h1 r hr
          exact ⟨by omega, this.2⟩

/-- What the replay of a phase finds at block `k₀` (as in `phase_spec_aux`). -/
theorem replay_pair (s : State) (x : ℕ) (new : Option ℤ) (y : ℤ) (del : Bool)
    (hinv : Inv s) (hx : x < s.arr.length) (hdel : new.isNone = del)
    (hnew : s.arr.set x new = if del then s.arr.set x none else s.arr.set x (some y))
    (hold : ∀ n, patience (vals (s.arr.take n)) = oldT del s.arr x y n) :
    (replay s x new).pair = none ∨ ∃ α β, (replay s x new).pair = some (α, β) ∧
      RelPair (tHi s.arr x y ((x / s.b + 1) * s.b)) (tLo s.arr x ((x / s.b + 1) * s.b)) α β := by
  have hb := hinv.hb
  have hk₀K : x / s.b + 1 ≤ numBlocks s := div_add_one_le_numBlocks hb hx
  have hprev : (x / s.b + 1 - 1) * s.b ≤ x := by
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_le_self x s.b
  have hTnew : (blk (setArr s x new) (x / s.b + 1)).foldl (fun T z => phi z T)
      (s.tails.getD (x / s.b + 1 - 1) ∅) = newT del s.arr x y ((x / s.b + 1) * s.b) := by
    rw [hinv.tails _ (le_trans (Nat.sub_le _ 1) hk₀K), ← List.take_set_of_le (a := new) hprev,
      ← patience_append]
    have h2 : vals ((s.arr.set x new).take ((x / s.b + 1 - 1) * s.b)) ++
        blk (setArr s x new) (x / s.b + 1) =
        vals ((s.arr.set x new).take ((x / s.b + 1 - 1 + 1) * s.b)) := by
      rw [vals_take_succ_mul]
      rfl
    rw [h2, Nat.sub_add_cancel (Nat.le_add_left 1 _), hnew]
    cases del <;> rfl
  have hTold : s.tails.getD (x / s.b + 1) ∅ = oldT del s.arr x y ((x / s.b + 1) * s.b) := by
    rw [hinv.tails _ hk₀K, hold]
  rcases (interval_lemma s.arr x y ((x / s.b + 1) * s.b)) with heq | ⟨α, β, hrel⟩
  · left
    have heq' : tHi s.arr x y ((x / s.b + 1) * s.b) = tLo s.arr x ((x / s.b + 1) * s.b) := heq
    simp only [replay, hdel, phiFold_eq]
    rw [hTold, hTnew]
    cases del <;> simp [oldT, newT, heq']
  · right
    have hrel' : RelPair (tHi s.arr x y ((x / s.b + 1) * s.b))
      (tLo s.arr x ((x / s.b + 1) * s.b)) α β := hrel
    obtain ⟨hmin1, hmin2⟩ := sdiff_min_of_relPair hrel'
    refine ⟨α, β, ?_, hrel'⟩
    simp only [replay, hdel, phiFold_eq]
    rw [hTold, hTnew]
    cases del
    · simp only [newT, oldT, Bool.false_eq_true, ↓reduceIte, hmin1, hmin2]
    · simp only [newT, oldT, ↓reduceIte, hmin1, hmin2]

/-! ### One phase -/

/-- Every block's tree agrees with the state. -/
structure TreeInv (ts : TState) : Prop where
  len : ts.trees.length = numBlocks ts.s + 1
  ok : ∀ j, 1 ≤ j → j ≤ numBlocks ts.s → TreeOK ts.s j (ts.trees.getD j none)

/-- One phase of the tree model is one phase of the spec model, and keeps the trees exact.
Same hypotheses as `phase_spec_aux`. -/
theorem phaseT_spec (ts : TState) (s : State) (hs : ts.s = s) (x : ℕ) (new : Option ℤ)
    (y : ℤ) (del : Bool) (hinv : Inv s) (htree : TreeInv ts) (hx : x < s.arr.length)
    (hdel : new.isNone = del)
    (hnew : s.arr.set x new = if del then s.arr.set x none else s.arr.set x (some y))
    (hold : ∀ n, patience (vals (s.arr.take n)) = oldT del s.arr x y n)
    (hWhi : ∀ v ∈ vals (s.arr.set x (some y)), v ∈ s.W)
    (hWlo : ∀ v ∈ vals (s.arr.set x none), v ∈ s.W) :
    (phaseT ts x new).1.s = (phase s x new).1 ∧ TreeInv (phaseT ts x new).1 := by
  subst hs
  set s := ts.s with hsdef
  have hb := hinv.hb
  have hq0 := Nat.zero_le (x / s.b)
  have hk₀K : (x / s.b + 1) ≤ numBlocks s := div_add_one_le_numBlocks hb hx
  have hxk0 : x < (x / s.b + 1) * s.b := lt_div_add_one_mul x s.b hb
  have hK1 := numBlocks_setArr s x new
  have hblk1 : ∀ j, 1 ≤ j → j ≠ (x / s.b + 1) → blk (setArr s x new) j = blk s j :=
    fun j hj hne => blk_eq_of_set s (setArr s x new) x new hb rfl rfl j hj hne
  have hstored : ∀ j ≤ numBlocks s, s.tails.getD j ∅ = oldT del s.arr x y (j * s.b) :=
    fun j hj => by rw [hinv.tails j hj, hold]
  -- the recorded waves agree
  have hwave : waveT ts.trees (replay s x new) = wave (replay s x new) := by
    have hrecs : ∀ α β, waveFromT (setArr s x new) ts.trees del (numBlocks (setArr s x new))
        (x / s.b + 1 + 1) α β = waveFrom (setArr s x new) del (numBlocks (setArr s x new)) (x / s.b + 1 + 1) α β := by
      intro α β
      apply waveFromT_eq
      intro j hj hjK
      rw [hK1] at hjK
      refine ⟨?_, ?_⟩
      · show TreeOK' (blk (setArr s x new) j) (s.tails.getD (j - 1) ∅) _
        rw [hblk1 j (by omega) (by omega)]
        exact htree.ok j (by omega) hjK
      · intro v hv
        have := compOK_of_inv hinv j (by omega) hjK v hv
        rw [hblk1 j (by omega) (by omega)]
        exact this
    have hrd : (replay s x new).del = del := hdel
    unfold waveT wave
    rw [hrd]
    congr 1
    rcases (replay s x new).pair with _ | ⟨α, β⟩
    · rfl
    · simp only
      exact congrArg _ (hrecs α β)
  have hphase : (phaseT ts x new).1.s = (phase s x new).1 := by
    show (apply (waveT ts.trees (replay s x new))).1 = (apply (wave (replay s x new))).1
    rw [hwave]
  refine ⟨hphase, ?_⟩
  -- the trees
  obtain ⟨hinvF, harrF, -⟩ := phase_spec_aux s x new y del hinv hx hdel hnew hold hWhi hWlo
  set sF := (phase s x new).1 with hsF
  have hbF : sF.b = s.b := rfl
  have hKF : numBlocks sF = numBlocks s := by simp [numBlocks, harrF, hbF]
  have hwd : (wave (replay s x new)).del = del := hdel
  have hblkF : ∀ j, 1 ≤ j → j ≠ (x / s.b + 1) → blk sF j = blk s j :=
    fun j hj hne => blk_eq_of_set s sF x new hb hbF harrF j hj hne
  set recs := (wave (replay s x new)).recs with hrecs
  have htailsF : sF.tails = applyRecs del recs s.tails := by
    show (wave (replay s x new)).recs.foldl (fun ts r => ts.modify r.1
      (changeSet (wave (replay s x new)).del r.2.1 r.2.2)) s.tails = _
    rw [hwd]
    rfl
  have htreesF : (phaseT ts x new).1.trees =
      (recs.foldl (addRec sF del) (ts.trees, 0)).1.set (x / s.b + 1)
        (buildTree sF (x / s.b + 1)) := by
    show ((waveT ts.trees (replay s x new)).recs.foldl
      (addRec (apply (waveT ts.trees (replay s x new))).1 (waveT ts.trees (replay s x new)).del)
        (ts.trees, 0)).1.set (replay s x new).k₀ _ = _
    rw [hwave, hwd]
    rfl
  have hrk : (replay s x new).k₀ = x / s.b + 1 := rfl
  -- facts about the records
  have hshift : ∀ r ∈ recs, r.1 ≤ numBlocks s ∧ ∀ u,
      (((changeSet del r.2.1 r.2.2 (s.tails.getD r.1 ∅)).filter (· ≤ u)).card : ℤ) =
        ((s.tails.getD r.1 ∅).filter (· ≤ u)).card + (if del then -1 else 1) * ind r.2.1 r.2.2 u
      := by
    have key : ∀ r ∈ recs, r.1 ≤ numBlocks s ∧
        RelPair (tHi s.arr x y (r.1 * s.b)) (tLo s.arr x (r.1 * s.b)) r.2.1 r.2.2 := by
      have hrd : (replay s x new).del = del := hdel
      rcases replay_pair s x new y del hinv hx hdel hnew hold with hp | ⟨α, β, hp, hrel⟩
      · simp [hrecs, wave, hp]
      · intro r hr
        simp only [hrecs, wave, hp, hrd] at hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hk₀K, hrel⟩
        · have := (waveFrom_recs (setArr s x new) s.arr x y del hnew hWhi hWlo
            (by rw [hK1]; exact hstored) _ (x / s.b + 1 + 1) α β (by simpa using hxk0) (by omega)
            (by simpa using hrel)).1 r hr
          rw [hK1] at this
          exact ⟨this.2.1, this.2.2⟩
    intro r hr
    obtain ⟨hrK, hrel⟩ := key r hr
    refine ⟨hrK, fun u => ?_⟩
    rw [hstored r.1 hrK]
    exact shift_of_relPair del hrel u
  have hpw : recs.Pairwise (fun r r' => r.1 < r'.1) := by
    have hrd : (replay s x new).del = del := hdel
    rcases replay_pair s x new y del hinv hx hdel hnew hold with hp | ⟨α, β, hp, hrel⟩
    · simp [hrecs, wave, hp]
    · simp only [hrecs, wave, hp, hrd]
      obtain ⟨h1, h2⟩ := waveFrom_recs (setArr s x new) s.arr x y del hnew hWhi hWlo
        (by rw [hK1]; exact hstored) (numBlocks (setArr s x new)) (x / s.b + 1 + 1) α β
        (by simpa using hxk0) (by omega) (by simpa using hrel)
      exact List.pairwise_cons.2 ⟨fun r hr => by have := h1 r hr; omega, h2⟩
  have hfold := fold_addRec sF del (x / s.b + 1) (numBlocks s) recs s.tails (ts.trees, 0) hinv.len hpw hshift
    (fun j hj hjK hne => by
      rw [hblkF j hj hne]
      exact htree.ok j hj hjK)
  have hlenF : (recs.foldl (addRec sF del) (ts.trees, 0)).1.length = numBlocks s + 1 := by
    rw [length_foldl_addRec, htree.len]
  refine ⟨?_, ?_⟩
  · rw [htreesF, List.length_set, hlenF, hphase, hKF]
  · intro j hj hjK
    rw [hphase, hKF] at hjK
    rw [htreesF, hphase]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hjk : (x / s.b + 1) = j
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_left (by rw [hlenF]; omega)]
      exact treeOK_buildTree sF _
    · rw [ite_eq_right hjk, ← List.getD_eq_getElem?_getD]
      have := hfold j hj hjK (Ne.symm hjk)
      show TreeOK' (blk sF j) (sF.tails.getD (j - 1) ∅) _
      rw [htailsF]
      exact this

/-! ### Updates and runs -/

theorem updateT_spec (ts : TState) (x : ℕ) (y : ℤ) (hinv : Inv ts.s) (htree : TreeInv ts)
    (hpres : ∀ o ∈ ts.s.arr, o ≠ none) :
    (updateT ts x y).s = update ts.s x y ∧ TreeInv (updateT ts x y) := by
  unfold updateT update
  split_ifs with hx
  · set s := ts.s with hsdef
    set ts0 : TState := { ts with s := { s with W := insert y s.W } } with hts0
    set s0 : State := { s with W := insert y s.W } with hs0
    have hinv0 : Inv s0 := inv_insertW hinv y
    have htree0 : TreeInv ts0 := ⟨htree.len, htree.ok⟩
    obtain ⟨y0, hy0⟩ : ∃ y0, s.arr[x]? = some (some y0) := by
      rw [List.getElem?_eq_getElem hx]
      have := hpres _ (List.getElem_mem hx)
      obtain ⟨y0, h⟩ := Option.ne_none_iff_exists'.1 this
      exact ⟨y0, by rw [h]⟩
    have hself : s.arr.set x (some y0) = s.arr := by
      have : s.arr[x] = some y0 := by
        rw [List.getElem?_eq_getElem hx] at hy0
        exact Option.some_inj.1 hy0
      rw [← this, List.set_getElem_self]
    -- phase (i)
    have hold1 : ∀ n, patience (vals (s0.arr.take n)) = oldT true s0.arr x y0 n :=
      fun n => by simp [oldT, tHi, hs0, hself]
    have hWhi1 : ∀ v ∈ vals (s0.arr.set x (some y0)), v ∈ s0.W := fun v hv => by
      rw [hs0, hself] at hv
      exact hinv0.hW v hv
    have hWlo1 : ∀ v ∈ vals (s0.arr.set x none), v ∈ s0.W :=
      fun v hv => hinv0.hW v (mem_vals_set_none hv)
    obtain ⟨e1, htree1⟩ := phaseT_spec ts0 s0 rfl x none y0 true hinv0 htree0 hx rfl (by simp)
      hold1 hWhi1 hWlo1
    obtain ⟨hinv1, harr1, hW1⟩ := phase_spec_aux s0 x none y0 true hinv0 hx rfl (by simp)
      hold1 hWhi1 hWlo1
    set s1 := (phase s0 x none).1 with hs1
    have hx1 : x < s1.arr.length := by rw [harr1]; simpa using hx
    -- phase (ii)
    have hold2 : ∀ n, patience (vals (s1.arr.take n)) = oldT false s1.arr x y n :=
      fun n => by simp [oldT, tLo, harr1, List.set_set]
    have hWhi2 : ∀ v ∈ vals (s1.arr.set x (some y)), v ∈ s1.W := fun v hv => by
      rcases mem_vals_set_some hv with h | rfl
      · exact hinv1.hW v h
      · rw [hW1]
        exact Finset.mem_insert_self _ _
    have hWlo2 : ∀ v ∈ vals (s1.arr.set x none), v ∈ s1.W := fun v hv => by
      rw [harr1, List.set_set] at hv
      rw [← harr1] at hv
      exact hinv1.hW v hv
    obtain ⟨e2, htree2⟩ := phaseT_spec (phaseT ts0 x none).1 s1 e1 x (some y) y false hinv1
      htree1 hx1 rfl (by simp) hold2 hWhi2 hWlo2
    refine ⟨?_, ?_⟩
    · show { (phaseT (phaseT ts0 x none).1 x (some y)).1.s with
          W := (vals (phaseT (phaseT ts0 x none).1 x (some y)).1.s.arr).toFinset } = _
      rw [e2]
    · exact ⟨htree2.len, htree2.ok⟩
  · exact ⟨rfl, htree⟩

theorem runT_spec (ops : List (ℕ × ℤ)) : ∀ ts : TState, Inv ts.s → TreeInv ts →
    (∀ o ∈ ts.s.arr, o ≠ none) → (runT ts ops).s = run ts.s ops ∧ TreeInv (runT ts ops) := by
  induction ops with
  | nil => exact fun ts _ h _ => ⟨rfl, h⟩
  | cons o ops ih =>
    intro ts hinv htree hp
    obtain ⟨e, htree1⟩ := updateT_spec ts o.1 o.2 hinv htree hp
    obtain ⟨hinv1, -, hp1⟩ := update_spec ts.s o.1 o.2 hinv hp
    rw [← e] at hinv1 hp1
    obtain ⟨e', htree'⟩ := ih (updateT ts o.1 o.2) hinv1 htree1 hp1
    refine ⟨?_, htree'⟩
    show (runT (updateT ts o.1 o.2) ops).s = run (update ts.s o.1 o.2) ops
    rw [e', e]

theorem treeInv_initT (A₀ : List ℤ) (b : ℕ) : TreeInv (initT A₀ b) := by
  refine ⟨by simp [initT], ?_⟩
  intro j hj hjK
  simp only [initT] at hjK ⊢
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  rw [ite_eq_right (by omega)]
  exact treeOK_buildTree _ _

/-! ### P18 for the tree model -/

/-- **Refinement.** The tree model computes exactly the states of the spec-level model
(`Algorithm.lean`), for every sequence of assignments. -/
theorem runT_s (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    (runT (initT A₀ b) ops).s = run (init A₀ b) ops :=
  (runT_spec ops (initT A₀ b) (inv_init A₀ b hb) (treeInv_initT A₀ b) (fun o ho => by
    simp only [initT, init, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    simp)).1

/-- **P18** for the tree model (Theorem 10.1 with §6's probe tree). -/
theorem algT_correct (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    reportT (runT (initT A₀ b) ops) = lis (vals (applyOps (A₀.map some) ops)) := by
  rw [reportT, runT_s A₀ b hb ops]
  exact alg_correct A₀ b hb ops

/-- The trees stay exact: in every reachable state, each block's tree is valid, sorted, and
has the leaves `(u_t, g_{j−1}(u_t))` over the block's candidates (`none` iff the block is
empty). -/
theorem runT_treeOK (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) (j : ℕ)
    (hj : 1 ≤ j) (hjK : j ≤ numBlocks (runT (initT A₀ b) ops).s) :
    TreeOK (runT (initT A₀ b) ops).s j ((runT (initT A₀ b) ops).trees.getD j none) :=
  (runT_spec ops (initT A₀ b) (inv_init A₀ b hb) (treeInv_initT A₀ b) (fun o ho => by
    simp only [initT, init, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    simp)).2.ok j hj hjK

theorem run_b (ops : List (ℕ × ℤ)) : ∀ s : State, (run s ops).b = s.b := by
  induction ops with
  | nil => intro s; rfl
  | cons o ops ih =>
    intro s
    show (run (update s o.1 o.2) ops).b = s.b
    rw [ih]
    unfold update
    split_ifs <;> rfl

/-- The stored tails sets stay exact: `T_k` is the tails set of the true array's prefix
through block `k` (AGENT_REVIEW4.md N1; with `runT_treeOK` the trees are exact for the
true profiles). -/
theorem runT_tails (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) (k : ℕ)
    (hk : k ≤ numBlocks (runT (initT A₀ b) ops).s) :
    (runT (initT A₀ b) ops).s.tails.getD k ∅ =
      patience (vals ((applyOps (A₀.map some) ops).take (k * b))) := by
  rw [runT_s A₀ b hb ops] at hk ⊢
  have H := run_spec ops (init A₀ b) (inv_init A₀ b hb) (fun o ho => by
    simp only [init, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    simp)
  rw [H.1.tails k hk, H.2, run_b]
  rfl

/-- Backstop for model honesty (CLAUDE.md rule 1a(c)): one phase replays one block. -/
theorem phaseT_phiCalls (ts : TState) (x : ℕ) (o : Option ℤ) :
    (phaseT ts x o).2.1 ≤ 2 * ts.s.b :=
  phase_phiCalls ts.s x o

end DynLIS
