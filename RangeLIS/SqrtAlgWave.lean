import RangeLIS.SqrtAlgProbe

/-!
# The √N structure, counted: the wave and the changes it makes

Proofs. The searches of a phase (`probeS`, `ghatS`, `predLS`, `predRS`, `searchS`, `waveFromS`, `waveS`) and the
application of the pairs they find (`changesS`, `addRecsS`) simulate `DynLIS/AlgorithmC.lean`, with the window
matrix of each block paid at `cM` steps. `treesL` is the list of probe trees as `DynLIS` stores it.
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

variable {cM : ℕ}

/-! ### One block -/

/-- `B` holds what the search in block `k` of `s` reads. -/
structure BRel (cM : ℕ) (B : Block) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option DynLIS.PTree))
    (k : ℕ) : Prop where
  nd : WinOK B.nd (blk s k) cM
  tr : trees.getD k none = B.tr.map QTree.toP
  wf : ∀ t, B.tr = some t → t.WF
  before : B.before = tt.getD (k - 1) .nil
  after : B.after = tt.getD k .nil

section Block

variable {B : Block} {s : State} {tt : List (Ordnode ℤ)} {trees : List (Option DynLIS.PTree)} {k : ℕ}

theorem probeS_sim (h : BRel cM B s tt trees k) (l r v : ℤ) :
    Sim 2 (probeS B l r v) (probeC cM s tt trees k l r v) := by
  have hg := rankC_pos (min r v) (tt.getD (k - 1) .nil)
  obtain ⟨m1, m2⟩ := h.nd (min r v) v
  unfold probeS probeC
  rw [h.tr]
  cases ht : B.tr with
  | none =>
    simp only [Sim, val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_ite, cost_ite, Option.map_none,
      rankS_eq, val_ofPair, cost_ofPair, h.before, m1]
    split_ifs
    · exact ⟨rfl, by dsimp only; omega⟩
    · exact ⟨rfl, by dsimp only; omega⟩
  | some t =>
    obtain ⟨q1, q2⟩ := queryS_sim (Q := winN B.nd) h.nd l (min r v) v t (h.wf t ht)
    simp only [Sim, val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_ite, cost_ite, Option.map_some,
      rankS_eq, val_ofPair, cost_ofPair, h.before, m1, q1]
    split_ifs
    · exact ⟨rfl, by dsimp only; omega⟩
    · exact ⟨rfl, by dsimp only; omega⟩

theorem ghatS_sim (h : BRel cM B s tt trees k) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    Sim 2 (ghatS B lo del α β v) (ghatC cM s tt trees lo del k α β v) := by
  have hg := rankC_pos v (tt.getD k .nil)
  obtain ⟨p1, p2⟩ := probeS_sim h (max lo α) (rOf β v) v
  have e : ghatS B lo del α β v = (do
      tick
      let g ← rankS v B.after
      if del then return ((g : ℤ) : WithBot ℤ)
      else
        let p ← probeS B (max lo α) (rOf β v) v
        return max ((g : ℤ) : WithBot ℤ) (((1 : ℤ) : WithBot ℤ) + p)) := by
    cases β <;> rfl
  rw [e]
  unfold ghatC
  cases del
  · simp only [Sim, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Bool.false_eq_true, ↓reduceIte,
      rankS_eq, val_ofPair, cost_ofPair, h.after, p1]
    exact ⟨rfl, by omega⟩
  · simp only [Sim, val_bind, cost_bind, cost_tick, val_pure, cost_pure, ↓reduceIte,
      rankS_eq, val_ofPair, cost_ofPair, h.after]
    exact ⟨trivial, by omega⟩

theorem ghatC_pos (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    1 ≤ (ghatC cM s tt trees lo del k α β v).2 := by
  have hg := rankC_pos v (tt.getD k .nil)
  unfold ghatC
  cases del <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem predLS_sim (h : BRel cM B s tt trees k) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    Sim 3 (predLS B lo del α β v) (predLC cM s tt trees lo del k α β v) := by
  obtain ⟨p1, p2⟩ := probeS_sim h lo (α - 1) v
  obtain ⟨g1, g2⟩ := ghatS_sim h lo del α β v
  have hg := ghatC_pos (cM := cM) (s := s) (tt := tt) (trees := trees) (k := k) lo del α β v
  simp only [Sim, predLS, predLC, val_bind, cost_bind, cost_tick, val_pure, cost_pure, p1, g1]
  exact ⟨trivial, by omega⟩

theorem predRS_sim (h : BRel cM B s tt trees k) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    Sim 3 (predRS B lo del α β v) (predRC cM s tt trees lo del k α β v) := by
  obtain ⟨g1, g2⟩ := ghatS_sim h lo del α β v
  have hg := ghatC_pos (cM := cM) (s := s) (tt := tt) (trees := trees) (k := k) lo del α β v
  cases β with
  | top =>
    simp only [Sim, predRS, predRC, val_bind, cost_bind, cost_tick, val_pure, cost_pure, g1]
    exact ⟨trivial, by omega⟩
  | coe t =>
    obtain ⟨p1, p2⟩ := probeS_sim h (max lo t) v v
    simp only [Sim, predRS, predRC, val_bind, cost_bind, cost_tick, val_pure, cost_pure, g1, p1]
    exact ⟨trivial, by omega⟩

end Block

/-! ### The search -/

theorem searchS_spec (n : ℤ) {p q : ℤ → Steps Bool} {p' q' : ℤ → Bool × ℕ} (hp : ∀ y, Sim 3 (p y) (p' y))
    (hq : ∀ y, Sim 3 (q y) (q' y)) (lo top : ℤ) (wk : Ordnode ℤ) :
    (searchS n p q lo top wk).val = (searchC n p' q' lo top wk).1 ∧
      (searchS n p q lo top wk).cost ≤ 3 * (searchC n p' q' lo top wk).2 + 1 := by
  obtain ⟨a1, a2⟩ := firstS_sim (c := 3) (by omega) (p := fun key => p (key / n)) (p' := fun key => p' (key / n))
    (fun y => hp _) (lo * n) wk
  obtain ⟨e1, e2⟩ := hq top
  obtain ⟨c1, c2⟩ := lastS_sim (c := 3) (by omega) (p := fun key => q (key / n - 1))
    (p' := fun key => q' (key / n - 1)) (fun y => hq _) ((lo + 1) * n) wk
  unfold searchS searchC
  simp only [val_bind, cost_bind, cost_tick, a1]
  cases (firstC (fun key => p' (key / n)) (lo * n) wk).1 with
  | top => simp only [val_pure, cost_pure]; exact ⟨trivial, by omega⟩
  | coe i =>
    simp only [val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure, e1, c1]
    by_cases hc : (q' top).1 = true
    · simp only [hc, ↓reduceIte]; exact ⟨trivial, by omega⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases (lastC (fun key => q' (key / n - 1)) ((lo + 1) * n) wk).1 with
      | bot => simp only [val_pure, cost_pure]; exact ⟨trivial, by omega⟩
      | coe j => simp only [val_pure, cost_pure]; exact ⟨trivial, by omega⟩

/-! ### The wave -/

/-- The probe trees as `DynLIS` stores them. -/
def treesL (ts : Array (Option QTree)) : List (Option DynLIS.PTree) := ts.toList.map (Option.map QTree.toP)

theorem treesL_getD (ts : Array (Option QTree)) (k : ℕ) :
    (treesL ts).getD k none = (ts.getD k none).map QTree.toP := by
  rw [treesL, getD_toList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases ts.toList[k]? <;> rfl

/-- All stored first and last candidates are right. -/
def TreesWF (ts : Array (Option QTree)) : Prop := ∀ k t, ts.getD k none = some t → t.WF

/-- The blocks from `k₁` on have window oracles for the array of `s`. -/
def IdxFrom (cM : ℕ) (idx : Array (Option WinNode)) (s : State) (k₁ : ℕ) : Prop :=
  ∀ k, k₁ ≤ k → k ≤ numBlocks s → WinOK (idx.getD k none) (blk s k) cM

theorem waveFromS_sim {S : SqState} {s : State} (hb : s.b = S.b) (ha : s.arr = S.arr.toList) {k₁ : ℕ}
    (hidx : IdxFrom cM S.idx s k₁) (hwf : TreesWF S.trees) (lo top : ℤ) (del : Bool) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ), k₁ ≤ k →
      Sim 3 (waveFromS S lo top del fuel k α β)
        (waveFromC cM s S.vers.toList (treesL S.trees) S.wk lo top del fuel k α β)
  | 0, k, α, β, _ => ⟨rfl, by simp only [waveFromS, waveFromC, cost_bind, cost_tick, cost_pure]; omega⟩
  | fuel + 1, k, α, β, hk => by
    have hK : blocks S.arr.size S.b = numBlocks s := by
      unfold blocks numBlocks; rw [hb, ha]; simp
    have hn : (S.arr.size : ℤ) = (s.arr.length : ℤ) := by rw [ha]; simp
    unfold waveFromS waveFromC
    rw [hK]
    by_cases h : numBlocks s < k
    · simp only [Sim, h, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨trivial, by omega⟩
    · have hB : BRel cM (S.block k) s S.vers.toList (treesL S.trees) k :=
        ⟨hidx k hk (Nat.le_of_not_lt h), treesL_getD _ _, fun t ht => hwf k t ht, getD_toList _ _ _,
          getD_toList _ _ _⟩
      obtain ⟨s1, s2⟩ := searchS_spec (s.arr.length : ℤ) (predLS_sim hB lo del α β)
        (predRS_sim hB lo del α β) lo top S.wk
      simp only [Sim, h, ↓reduceIte, val_bind, cost_bind, cost_tick, hn, s1]
      cases (searchC (s.arr.length : ℤ) (predLC cM s S.vers.toList (treesL S.trees) lo del k α β)
          (predRC cM s S.vers.toList (treesL S.trees) lo del k α β) lo top S.wk).1 with
      | none => simp only [val_pure, cost_pure]; exact ⟨trivial, by omega⟩
      | some r =>
        obtain ⟨α', β'⟩ := r
        obtain ⟨w1, w2⟩ := waveFromS_sim hb ha hidx hwf lo top del fuel (k + 1) α' β' (by omega)
        simp only [val_bind, cost_bind, val_pure, cost_pure, w1]
        exact ⟨trivial, by omega⟩

theorem waveS_sim {S : SqState} {cs : CState} {r : Replayed} {α β : WithTop ℤ} (hb : r.s.b = S.b)
    (ha : r.s.arr = S.arr.toList) (hidx : IdxFrom cM S.idx r.s (r.k₀ + 1)) (hwf : TreesWF S.trees)
    (ht : cs.rs.ts.trees = treesL S.trees) (hv : cs.rs.tt = S.vers.toList) (hw : cs.wk = S.wk)
    (hp : r.pair = match α with
      | ⊤ => none
      | (a : ℤ) => some (a, β)) :
    Sim 3 (waveS S r.del r.k₀ α β) (waveC cM cs r) := by
  have hK : blocks S.arr.size S.b = numBlocks r.s := by
    unfold blocks numBlocks; rw [hb, ha]; simp
  have hn : (S.arr.size : ℤ) = (r.s.arr.length : ℤ) := by rw [ha]; simp
  unfold waveS waveC
  rw [hp]
  cases α with
  | top => simp only [Sim, val_bind, cost_bind, cost_tick, val_pure, cost_pure]; exact ⟨trivial, by omega⟩
  | coe a =>
    have h2 := fun lo top => waveFromS_sim hb ha hidx hwf lo top r.del (numBlocks r.s) (r.k₀ + 1) a β le_rfl
    rcases hm : minC S.wk with ⟨m, c₁⟩
    rcases hM : maxC S.wk with ⟨M, c₂⟩
    simp only [Sim, val_bind, cost_bind, cost_tick, val_pure, cost_pure, minS_eq, maxS_eq, val_ofPair, cost_ofPair,
      hK, ht, hv, hw, hm, hM, loC, vtopC, hn]
    cases m with
    | top => cases M with
      | bot => have h := h2 0 0; exact ⟨congrArg _ h.1, by have := h.2; dsimp only; omega⟩
      | coe M =>
        have h := h2 0 (M / (r.s.arr.length : ℤ) + 1)
        exact ⟨congrArg _ h.1, by have := h.2; dsimp only; omega⟩
    | coe m => cases M with
      | bot =>
        have h := h2 (m / (r.s.arr.length : ℤ) - 1) 0
        exact ⟨congrArg _ h.1, by have := h.2; dsimp only; omega⟩
      | coe M =>
        have h := h2 (m / (r.s.arr.length : ℤ) - 1) (M / (r.s.arr.length : ℤ) + 1)
        exact ⟨congrArg _ h.1, by have := h.2; dsimp only; omega⟩

/-! ### Applying the pairs -/

theorem changeS_sim (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) :
    Sim 3 (changeS del α β t) (changeTreeC del α β t) := by
  cases del <;> cases β with
  | top =>
    first
    | (have h := insertC_pos α t
       simp only [Sim, changeS, changeTreeC, Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, cost_tick,
         val_pure, cost_pure, insertS_eq, val_ofPair, cost_ofPair]
       exact ⟨trivial, by omega⟩)
    | (obtain ⟨h1, h2⟩ := eraseS_sim α t
       have h := eraseC_pos α t
       simp only [Sim, changeS, changeTreeC, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1]
       exact ⟨trivial, by omega⟩)
  | coe u =>
    first
    | (obtain ⟨h1, h2⟩ := eraseS_sim u t
       have h := eraseC_pos u t
       simp only [Sim, changeS, changeTreeC, Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, cost_tick,
         insertS_eq, val_ofPair, cost_ofPair, h1]
       exact ⟨trivial, by omega⟩)
    | (obtain ⟨h1, h2⟩ := eraseS_sim α t
       have h := eraseC_pos α t
       simp only [Sim, changeS, changeTreeC, ↓reduceIte, val_bind, cost_bind, cost_tick,
         insertS_eq, val_ofPair, cost_ofPair, h1]
       exact ⟨trivial, by omega⟩)

theorem changesS_spec (del : Bool) : ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (vs : Array (Ordnode ℤ)) (c : ℕ),
    (changesS del recs vs).val.toList = (recs.foldl (gStep del) (vs.toList, c)).1 ∧
      (changesS del recs vs).cost + 3 * c ≤ 3 * ((recs.foldl (gStep del) (vs.toList, c)).2 + recs.length) + 1
  | [], vs, c => by
    simp only [changesS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.foldl_nil, List.length_nil]
    exact ⟨trivial, by omega⟩
  | r :: rs, vs, c => by
    obtain ⟨u1, u2⟩ := changeS_sim del r.2.1 r.2.2 (vs.toList.getD r.1 .nil)
    have e : gStep del (vs.toList, c) r = ((vs.setIfInBounds r.1
        (changeTreeC del r.2.1 r.2.2 (vs.toList.getD r.1 .nil)).1).toList,
          c + (changeTreeC del r.2.1 r.2.2 (vs.toList.getD r.1 .nil)).2) := by
      simp only [gStep, Array.toList_setIfInBounds]
    obtain ⟨h1, h2⟩ := changesS_spec del rs (vs.setIfInBounds r.1
      (changeTreeC del r.2.1 r.2.2 (vs.toList.getD r.1 .nil)).1)
      (c + (changeTreeC del r.2.1 r.2.2 (vs.toList.getD r.1 .nil)).2)
    rw [List.foldl_cons, e]
    simp only [changesS, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, getD_toList, u1, h1,
      List.length_cons]
    exact ⟨trivial, by omega⟩

theorem treesWF_set {ts : Array (Option QTree)} (h : TreesWF ts) {i : ℕ} {o : Option QTree}
    (ho : ∀ t, o = some t → t.WF) : TreesWF (ts.setIfInBounds i o) := by
  intro k t hk
  rw [getD_toList, Array.toList_setIfInBounds, List.getD_eq_getElem?_getD, List.getElem?_set] at hk
  split_ifs at hk with h1 h2
  · exact ho t (by simpa using hk)
  · simp at hk
  · exact h k t (by rw [getD_toList, List.getD_eq_getElem?_getD]; exact hk)

theorem treesL_set (ts : Array (Option QTree)) (i : ℕ) (o : Option QTree) :
    treesL (ts.setIfInBounds i o) = (treesL ts).set i (o.map QTree.toP) := by
  unfold treesL
  rw [Array.toList_setIfInBounds, List.map_set]

theorem addRecsS_spec {idx : Array (Option WinNode)} {bt : Array (Ordnode ℤ)} {s : State} (del : Bool) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (ts : Array (Option QTree)) (c : ℕ), TreesWF ts →
      (∀ r ∈ recs, r.1 + 1 < ts.size → WinOK (idx.getD (r.1 + 1) none) (blk s (r.1 + 1)) cM) →
      TreesWF (addRecsS idx bt del recs ts).val ∧
      treesL (addRecsS idx bt del recs ts).val = (recs.foldl (addRecC cM s bt.toList del) (treesL ts, c)).1 ∧
      (addRecsS idx bt del recs ts).cost + 3 * c ≤
        3 * (recs.foldl (addRecC cM s bt.toList del) (treesL ts, c)).2 + 1
  | [], ts, c, h, _ => ⟨h, rfl, by simp only [addRecsS, cost_bind, cost_tick, cost_pure, List.foldl_nil]; omega⟩
  | r :: rs, ts, c, h, hw => by
    rw [List.foldl_cons]
    have hg := treesL_getD ts (r.1 + 1)
    cases ht : ts.getD (r.1 + 1) none with
    | none =>
      rw [ht] at hg
      have e : addRecC cM s bt.toList del (treesL ts, c) r = (treesL ts, c + 1) := by
        simp only [addRecC, hg, Option.map_none]
      obtain ⟨h1, h2, h3⟩ := addRecsS_spec del rs ts (c + 1) h (fun r' hr' => hw r' (List.mem_cons_of_mem _ hr'))
      rw [e]
      simp only [addRecsS, ht, val_bind, cost_bind, cost_tick]
      exact ⟨h1, h2, by omega⟩
    | some t =>
      rw [ht] at hg
      have hsz : r.1 + 1 < ts.size := by
        by_contra hc
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hc)] at ht
        cases ht
      have hwt := h _ t ht
      have ehi : (match r.2.2 with
          | ⊤ => t.last
          | (u : ℤ) => u - 1) = (match r.2.2 with
          | ⊤ => t.toP.umax
          | (b : ℤ) => b - 1) := by rw [QTree.last_eq hwt]
      obtain ⟨q1, q2, q3⟩ := rangeAddS_sim (Q := winN (idx.getD (r.1 + 1) none)) (M := winZ (blk s (r.1 + 1)))
        (hw r List.mem_cons_self hsz) (bt.toList.getD (r.1 + 1) .nil) r.2.1 (match r.2.2 with
          | ⊤ => t.toP.umax
          | (b : ℤ) => b - 1) (if del then -1 else 1) t hwt
      obtain ⟨T, hT⟩ : ∃ T, T = rangeAddS (winN (idx.getD (r.1 + 1) none)) (bt.toList.getD (r.1 + 1) .nil) r.2.1
        (match r.2.2 with
          | ⊤ => t.toP.umax
          | (b : ℤ) => b - 1) (if del then -1 else 1) t := ⟨_, rfl⟩
      rw [← hT] at q1 q2 q3
      obtain ⟨q, hq⟩ : ∃ q, q = DynLIS.PTree.rangeAddC (winZ (blk s (r.1 + 1))) cM (bt.toList.getD (r.1 + 1) .nil)
        r.2.1 (match r.2.2 with
          | ⊤ => t.toP.umax
          | (b : ℤ) => b - 1) (if del then -1 else 1) t.toP := ⟨_, rfl⟩
      rw [← hq] at q2 q3
      have e : addRecC cM s bt.toList del (treesL ts, c) r =
          (treesL (ts.setIfInBounds (r.1 + 1) (some T.val)), c + q.2 + 1) := by
        rw [treesL_set, Option.map_some, q2, hq]
        simp only [addRecC, hg, Option.map_some]
        rfl
      have hwf' : TreesWF (ts.setIfInBounds (r.1 + 1) (some T.val)) :=
        treesWF_set h (fun t' ht' => by rw [← Option.some_inj.1 ht']; exact q1)
      obtain ⟨h1, h2, h3⟩ := addRecsS_spec (bt := bt) del rs (ts.setIfInBounds (r.1 + 1) (some T.val))
        (c + q.2 + 1) hwf'
        (fun r' hr' hlt => hw r' (List.mem_cons_of_mem _ hr') (by simpa using hlt))
      have e2 : addRecsS idx bt del (r :: rs) ts = (do
          tick
          let t' ← T
          let ts' ← writeA ts (r.1 + 1) (some t')
          addRecsS idx bt del rs ts') := by
        rw [hT, ← ehi, ← getD_toList]
        simp only [addRecsS, ht]
        rfl
      rw [e, e2]
      simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA]
      exact ⟨h1, h2, by omega⟩

end RangeLIS.SqrtAlg
