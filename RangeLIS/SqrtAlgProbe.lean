import RangeLIS.SqrtAlgWin

/-!
# The √N structure, counted: probe trees

Proofs. `QTree.toP` forgets the stored first and last candidate of every node; `QTree.WF` says that they are right.
Evaluation, range query, threshold repair, range addition and construction simulate `DynLIS/CostPrims.lean` on
the tree without them, for every window oracle `Q` that returns `M u v` in at most `cM` steps (`QOK`). The
construction reads its leaves from an array, where `DynLIS` cuts lists for free (`buildS_sim`).
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

/-- The probe tree of `DynLIS`: without the stored candidates. -/
def QTree.toP : QTree → DynLIS.PTree
  | .leaf u G => .leaf u G
  | .node _ _ thr tag l r => .node thr tag l.toP r.toP

/-- The stored candidates are the first and the last one. -/
def QTree.WF : QTree → Prop
  | .leaf _ _ => True
  | .node a b _ _ l r => a = l.toP.umin ∧ b = r.toP.umax ∧ l.WF ∧ r.WF

theorem QTree.first_eq {t : QTree} (h : t.WF) : t.first = t.toP.umin := by
  cases t with
  | leaf u G => rfl
  | node a b thr tag l r => exact h.1

theorem QTree.last_eq {t : QTree} (h : t.WF) : t.last = t.toP.umax := by
  cases t with
  | leaf u G => rfl
  | node a b thr tag l r => exact h.2.1

theorem mkQ_wf (thr : WithTop ℤ) (tag : ℤ) {l r : QTree} (hl : l.WF) (hr : r.WF) : (mkQ thr tag l r).WF :=
  ⟨QTree.first_eq hl, QTree.last_eq hr, hl, hr⟩

/-- `Q` answers with the matrix `M` in at most `cM` steps. -/
def QOK (Q : ℤ → ℤ → Steps ℤ) (M : ℤ → ℤ → ℤ) (cM : ℕ) : Prop := ∀ u v, (Q u v).val = M u v ∧ (Q u v).cost ≤ cM

variable {Q : ℤ → ℤ → Steps ℤ} {M : ℤ → ℤ → ℤ} {cM : ℕ}

theorem evalC_pos (M : ℤ → ℤ → ℤ) (cM : ℕ) (t : DynLIS.PTree) (v : ℤ) : 1 ≤ (DynLIS.PTree.evalC M cM t v).2 := by
  cases t with
  | leaf u G => exact Nat.le_add_left _ _
  | node thr tag l r => unfold DynLIS.PTree.evalC; split_ifs <;> exact Nat.le_add_left _ _

theorem evalS_sim (hQ : QOK Q M cM) (v : ℤ) : ∀ t : QTree, Sim 1 (evalS Q t v) (DynLIS.PTree.evalC M cM t.toP v)
  | .leaf u G => by
    obtain ⟨h1, h2⟩ := hQ u v
    simp only [Sim, evalS, QTree.toP, DynLIS.PTree.evalC, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1]
    exact ⟨trivial, by omega⟩
  | .node a b thr tag l r => by
    obtain ⟨l1, l2⟩ := evalS_sim hQ v l
    obtain ⟨r1, r2⟩ := evalS_sim hQ v r
    simp only [Sim, evalS, QTree.toP, DynLIS.PTree.evalC, val_bind, cost_bind, cost_tick, val_pure, cost_pure,
      val_ite, cost_ite, l1, r1]
    split_ifs <;> simp only [true_and] <;> omega

theorem queryS_sim (hQ : QOK Q M cM) (lo hi v : ℤ) :
    ∀ t : QTree, t.WF → Sim 2 (queryS Q t lo hi v) (DynLIS.PTree.queryC M cM t.toP lo hi v)
  | .leaf u G, _ => by
    obtain ⟨h1, h2⟩ := hQ u v
    simp only [Sim, queryS, QTree.toP, DynLIS.PTree.queryC, val_bind, cost_bind, cost_tick, val_pure, cost_pure,
      val_ite, cost_ite, h1]
    split_ifs <;> simp only [true_and] <;> omega
  | .node a b thr tag l r, h => by
    obtain ⟨ha, hb, hl, hr⟩ := h
    obtain ⟨l1, l2⟩ := queryS_sim hQ lo hi v l hl
    obtain ⟨r1, r2⟩ := queryS_sim hQ lo hi v r hr
    obtain ⟨e1, e2⟩ := evalS_sim hQ v (.node a b thr tag l r)
    have e3 := evalC_pos M cM (QTree.node a b thr tag l r).toP v
    simp only [Sim, queryS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_ite, cost_ite, l1, r1, e1]
    simp only [QTree.toP, DynLIS.PTree.queryC, ha, hb] at e2 e3 ⊢
    split_ifs <;> simp only [true_and] <;> omega

theorem thrS_sim (hQ : QOK Q M cM) (W : Ordnode ℤ) (l : QTree) {r : QTree} (hr : r.WF) :
    Sim 2 (thrS Q W l r) (DynLIS.PTree.thrC M cM W l.toP r.toP) := by
  have hm := QTree.last_eq hr
  obtain ⟨a1, a2⟩ := evalS_sim hQ r.toP.umax l
  obtain ⟨b1, b2⟩ := evalS_sim hQ r.toP.umax r
  have a3 := evalC_pos M cM l.toP r.toP.umax
  obtain ⟨f1, f2⟩ := firstS_sim (c := 1) le_rfl
    (p := fun c => do
      let a' ← evalS Q l c
      let b' ← evalS Q r c
      return decide (a' ≤ b'))
    (p' := fun c =>
      let a' := DynLIS.PTree.evalC M cM l.toP c
      let b' := DynLIS.PTree.evalC M cM r.toP c
      (decide (a'.1 ≤ b'.1), a'.2 + b'.2))
    (fun c => by
      obtain ⟨c1, c2⟩ := evalS_sim hQ c l
      obtain ⟨d1, d2⟩ := evalS_sim hQ c r
      simp only [Sim, val_bind, cost_bind, val_pure, cost_pure, c1, d1]
      exact ⟨trivial, by omega⟩) (r.toP.umax + 1) W
  simp only [Sim, thrS, DynLIS.PTree.thrC, val_bind, cost_bind, cost_tick, val_pure, cost_pure, val_ite, cost_ite,
    hm, a1, b1]
  dsimp only at f1 f2
  split_ifs
  · exact ⟨rfl, by omega⟩
  · exact ⟨f1, by omega⟩

theorem rangeAddS_sim (hQ : QOK Q M cM) (W : Ordnode ℤ) (lo hi δ : ℤ) : ∀ t : QTree, t.WF →
    (rangeAddS Q W lo hi δ t).val.WF ∧
      (rangeAddS Q W lo hi δ t).val.toP = (DynLIS.PTree.rangeAddC M cM W lo hi δ t.toP).1 ∧
      (rangeAddS Q W lo hi δ t).cost ≤ 2 * (DynLIS.PTree.rangeAddC M cM W lo hi δ t.toP).2
  | .leaf u G, _ => by
    simp only [rangeAddS, QTree.toP, DynLIS.PTree.rangeAddC, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    split_ifs <;> exact ⟨trivial, rfl, by omega⟩
  | .node a b thr tag l r, h => by
    obtain ⟨ha, hb, hl, hr⟩ := h
    obtain ⟨l1, l2, l3⟩ := rangeAddS_sim hQ W lo hi δ l hl
    obtain ⟨r1, r2, r3⟩ := rangeAddS_sim hQ W lo hi δ r hr
    obtain ⟨t1, t2⟩ := thrS_sim hQ W (rangeAddS Q W lo hi δ l).val r1
    rw [l2, r2] at t1 t2
    simp only [rangeAddS, QTree.toP, DynLIS.PTree.rangeAddC, val_bind, cost_bind, cost_tick, val_pure, cost_pure,
      val_ite, cost_ite, ha, hb]
    split_ifs
    · exact ⟨⟨rfl, rfl, hl, hr⟩, rfl, by omega⟩
    · exact ⟨⟨rfl, rfl, hl, hr⟩, rfl, by omega⟩
    · refine ⟨mkQ_wf _ _ l1 r1, ?_, by omega⟩
      simp only [mkQ, QTree.toP, l2, r2, t1]

/-! ### Construction -/

theorem buildC_two (M : ℤ → ℤ → ℤ) (cM : ℕ) (W : Ordnode ℤ) (ps : List (ℤ × ℤ)) (h : 2 ≤ ps.length) {l r : DynLIS.PTree}
    (hl : (DynLIS.PTree.buildC M cM W (ps.take (ps.length / 2))).1 = some l)
    (hr : (DynLIS.PTree.buildC M cM W (ps.drop (ps.length / 2))).1 = some r) :
    DynLIS.PTree.buildC M cM W ps = (some (.node (DynLIS.PTree.thrC M cM W l r).1 0 l r),
      (DynLIS.PTree.buildC M cM W (ps.take (ps.length / 2))).2 +
        (DynLIS.PTree.buildC M cM W (ps.drop (ps.length / 2))).2 +
        (DynLIS.PTree.thrC M cM W l r).2 + 1) := by
  match ps, h with
  | p :: q :: rest, _ =>
    have e : (p :: q :: rest).length / 2 = (rest.length + 2) / 2 := rfl
    rw [e] at hl hr ⊢
    conv_lhs => rw [DynLIS.PTree.buildC]
    simp only [hl, hr]

theorem buildS_sim (hQ : QOK Q M cM) (W : Ordnode ℤ) (A : Array (ℤ × ℤ)) : ∀ (len lo : ℕ), 1 ≤ len →
    lo + len ≤ A.size →
    (buildS Q W A lo len).val.WF ∧
      (DynLIS.PTree.buildC M cM W ((A.toList.drop lo).take len)).1 = some (buildS Q W A lo len).val.toP ∧
      (buildS Q W A lo len).cost ≤ 2 * (DynLIS.PTree.buildC M cM W ((A.toList.drop lo).take len)).2 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo h1 h2
    have hsz : A.toList.length = A.size := by simp
    rw [buildS]
    by_cases hl : len ≤ 1
    · obtain rfl : len = 1 := by omega
      have hlo : lo < A.toList.length := by omega
      have e : (A.toList.drop lo).take 1 = [((A.toList[lo]).1, (A.toList[lo]).2)] := by
        rw [List.drop_eq_getElem_cons hlo]; simp
      have e2 : A.getD lo (0, 0) = A.toList[lo] := by rw [getD_toList, List.getD_eq_getElem _ _ hlo]
      rw [e, DynLIS.PTree.buildC]
      simp only [le_refl, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, e2]
      exact ⟨trivial, rfl, by omega⟩
    · obtain ⟨a1, a2, a3⟩ := ih (len / 2) (by omega) lo (by omega) (by omega)
      obtain ⟨b1, b2, b3⟩ := ih (len - len / 2) (by omega) (lo + len / 2) (by omega) (by omega)
      have hlen : ((A.toList.drop lo).take len).length = len := by
        rw [List.length_take, List.length_drop]; omega
      have e1 : ((A.toList.drop lo).take len).take (len / 2) = (A.toList.drop lo).take (len / 2) := by
        rw [List.take_take, min_eq_left (by omega)]
      have e2 : ((A.toList.drop lo).take len).drop (len / 2) =
          (A.toList.drop (lo + len / 2)).take (len - len / 2) := by
        rw [List.drop_take, List.drop_drop]
      have hC := buildC_two M cM W ((A.toList.drop lo).take len) (by omega)
        (l := (buildS Q W A lo (len / 2)).val.toP) (r := (buildS Q W A (lo + len / 2) (len - len / 2)).val.toP)
        (by rw [hlen, e1]; exact a2) (by rw [hlen, e2]; exact b2)
      rw [hlen, e1, e2] at hC
      obtain ⟨t1, t2⟩ := thrS_sim hQ W (buildS Q W A lo (len / 2)).val b1
      rw [hC]
      simp only [hl, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨mkQ_wf _ _ a1 b1, by simp only [mkQ, QTree.toP, t1], by omega⟩

/-! ### The trees of a block -/

theorem insertAllS_eq : ∀ (l : List ℤ) (t : Ordnode ℤ) (c : ℕ),
    (insertAllS l t).val = (l.foldl (fun p z => let i := insertC z p.1; (i.1, p.2 + i.2 + 1)) (t, c)).1 ∧
      (insertAllS l t).cost + c = (l.foldl (fun p z => let i := insertC z p.1; (i.1, p.2 + i.2 + 1)) (t, c)).2 + 1
  | [], t, c => ⟨rfl, by simp [insertAllS, Nat.add_comm]⟩
  | z :: l, t, c => by
    obtain ⟨h1, h2⟩ := insertAllS_eq l (insertC z t).1 (c + (insertC z t).2 + 1)
    simp only [insertAllS, val_bind, cost_bind, cost_tick, insertS_eq, val_ofPair, cost_ofPair, List.foldl_cons]
    dsimp only at h2 ⊢
    exact ⟨h1, by omega⟩

theorem ranks_eq (T : Ordnode ℤ) : ∀ zs : List ℤ,
    (traverseL (fun z => do let g ← rankS (z - 1) T; return (z - 1, (g : ℤ))) zs) =
      ofPair ((zs.map (· - 1)).foldr (fun u p =>
        let g := rankC u T
        ((u, (g.1 : ℤ)) :: p.1, p.2 + g.2 + 1)) (([] : List (ℤ × ℤ)), 1))
  | [] => rfl
  | z :: zs => by
    rw [traverseL, ranks_eq T zs]
    apply steps_eq_of
    · simp [rankS_eq]
    · simp only [cost_bind, cost_tick, cost_pure, rankS_eq, cost_ofPair, List.map_cons, List.foldr_cons]
      omega

/-- The construction of the trees of block `k`: the probe tree and the tree of its values. -/
theorem buildTreeS_sim {nd : Option WinNode} {s : State} {k : ℕ} (hnd : WinOK nd (blk s k) cM)
    (tt : List (Ordnode ℤ)) :
    (∀ t, (buildTreeS nd (blk s k) (tt.getD (k - 1) .nil)).val.1 = some t → t.WF) ∧
      (buildTreeS nd (blk s k) (tt.getD (k - 1) .nil)).val.1.map QTree.toP = (buildTreeC cM s tt k).1.1 ∧
      (buildTreeS nd (blk s k) (tt.getD (k - 1) .nil)).val.2 = (buildTreeC cM s tt k).1.2 ∧
      (buildTreeS nd (blk s k) (tt.getD (k - 1) .nil)).cost ≤ 3 * (buildTreeC cM s tt k).2 := by
  have hQ : QOK (winN nd) (winZ (blk s k)) cM := hnd
  set T := tt.getD (k - 1) Ordnode.nil with hT
  obtain ⟨w1, w2⟩ := insertAllS_eq (blk s k) .nil 1
  have hv : Ordnode.Valid (insertAllS (blk s k) .nil).val := by
    rw [w1, foldl_insertC_fst]; exact (buildFold_spec _ _ Ordnode.valid_nil).1
  unfold buildTreeC
  dsimp only at w1 w2 ⊢
  rw [← hT]
  set w := (blk s k).foldl (fun p z => ((insertC z p.1).1, p.2 + (insertC z p.1).2 + 1)) (Ordnode.nil, 1) with hw
  rw [w1] at hv
  obtain ⟨z1, z2⟩ := flatS_spec w.1 [] hv.sz
  rw [List.append_nil] at z1
  have hls := ranks_eq T w.1.toList
  dsimp only at hls
  set ls := (w.1.toList.map (· - 1)).foldr (fun u p =>
    ((u, ((rankC u T).1 : ℤ)) :: p.1, p.2 + (rankC u T).2 + 1)) (([] : List (ℤ × ℤ)), 1) with hlsd
  have hlen : ls.1.length = w.1.toList.length := by
    have := foldr_rankC_fst T (w.1.toList.map (· - 1))
    dsimp only at this
    rw [hlsd, this, List.length_map, List.length_map]
  have hsz : w.1.toList.length = Ordnode.size w.1 := Ordnode.length_toList hv.sz
  have hA : ls.1.toArray.size = ls.1.length := by simp
  simp only [buildTreeS, val_bind, cost_bind, cost_tick, w1, z1, z2, hls, val_ofPair, cost_ofPair, val_toArrayL,
    cost_toArrayL, val_ite, cost_ite, val_pure, cost_pure, List.length_map, hlen, hA]
  by_cases h0 : w.1.toList.length = 0
  · have hnil : ls.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [h0, ↓reduceIte, hnil, DynLIS.PTree.buildC]
    exact ⟨fun t ht => by simp at ht, rfl, trivial, by omega⟩
  · obtain ⟨b1, b2, b3⟩ := buildS_sim hQ w.1 ls.1.toArray ls.1.length 0 (by omega) (by omega)
    simp only [List.drop_zero, List.take_length] at b2 b3
    rw [hlen] at b1 b2 b3
    simp only [h0, ↓reduceIte, Option.map_some, b2]
    refine ⟨fun t ht => ?_, trivial, trivial, by omega⟩
    rw [← Option.some_inj.1 ht]; exact b1

end RangeLIS.SqrtAlg
