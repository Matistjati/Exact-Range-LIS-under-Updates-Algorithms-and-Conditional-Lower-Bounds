import RangeLIS.SqrtIndelDefs
import RangeLIS.SqrtAlgSpace

/-!
# Insertions and deletions, counted: one block of the wave

Proofs. `BlkOK L B`: the block `B` is right when the elements before it are `L`. This does not mention positions or the
lengths of other blocks. The searches of one block are those of `DynLIS`, whose theorems are about an array with blocks
of equal length; they are used for an array of two blocks, padded with empty cells: the first has everything before
the block, the second the block (`ghost`). `wave_step`: the search in the block finds the pair by which the tails after it
differ, or finds nothing if they are equal.
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-! ### A block that is right -/

/-- The window oracle of the values `vs`. -/
def nodeOf (vs : List ℤ) : WinNode := (mkWin (vs.map some).toArray 0 vs.length).val

theorem winOK_node (vs : List ℤ) {b : ℕ} (hb : vs.length ≤ b) : WinOK (some (nodeOf vs)) vs (cW b) := by
  have h := winOK_mkWin (vs.map some).toArray 0 vs.length
  have e : DynLIS.vals (((vs.map some).toArray.toList.drop 0).take vs.length) = vs := by
    rw [List.drop_zero, List.take_of_length_le (by simp), vals_map_some]
  rw [e] at h
  intro u v
  exact ⟨(h u v).1, (h u v).2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right hb)))⟩

/-- The block `B` is right behind the elements `L`. -/
structure BlkOK (L : List ℤ) (B : Blk) : Prop where
  len : B.len = B.vals.length
  nd : B.nd = some (nodeOf B.vals)
  wf : ∀ t, B.tr = some t → t.WF
  tr : TreeOK' B.vals (patience L) (B.tr.map QTree.toP)
  btv : Ordnode.Valid B.bt
  bts : tset B.bt = B.vals.toFinset
  av : Ordnode.Valid B.after
  as : tset B.after = patience (L ++ B.vals)

/-- All blocks are right behind the elements `L`. -/
def BlksOK : List ℤ → List Blk → Prop
  | _, [] => True
  | L, B :: Bs => BlkOK L B ∧ BlksOK (L ++ B.vals) Bs

/-- The elements of all blocks. -/
def valsOf (Bs : List Blk) : List ℤ := Bs.flatMap Blk.vals

/-! ### The array with two blocks -/

section Ghost

/-- Everything before the block, with the cell `o`, then the block, both padded to the same length. -/
def ghostArr (P Q M : List ℤ) (o : Option ℤ) : Arr :=
  (P.map some ++ o :: (Q.map some ++ List.replicate M.length none)) ++
    (M.map some ++ List.replicate (P.length + Q.length + 1) none)

/-- The length of its blocks. -/
def ghostB (P Q M : List ℤ) : ℕ := P.length + Q.length + M.length + 1

variable (P Q M : List ℤ)

theorem ghost_set (o o' : Option ℤ) : (ghostArr P Q M o).set P.length o' = ghostArr P Q M o' := by
  unfold ghostArr
  rw [List.set_append_left _ _ (by simp), List.set_append_right _ _ (by simp)]
  simp

theorem ghost_len₁ (o : Option ℤ) :
    (P.map some ++ o :: (Q.map some ++ List.replicate M.length none)).length = ghostB P Q M := by
  simp [ghostB]; omega

theorem vals_append (l l' : Arr) : DynLIS.vals (l ++ l') = DynLIS.vals l ++ DynLIS.vals l' := by
  simp [DynLIS.vals]

theorem vals_none (n : ℕ) : DynLIS.vals (List.replicate n none) = [] := by
  simp [DynLIS.vals]

theorem ghost_take₁ (o : Option ℤ) : DynLIS.vals ((ghostArr P Q M o).take (ghostB P Q M)) = P ++ (o.toList ++ Q) := by
  unfold ghostArr
  rw [← ghost_len₁ P Q M o, List.take_left' rfl, vals_append, vals_map_some]
  cases o <;> simp [DynLIS.vals, List.filterMap_map]

theorem ghost_drop (o : Option ℤ) : (ghostArr P Q M o).drop (ghostB P Q M) =
    M.map some ++ List.replicate (P.length + Q.length + 1) none := by
  unfold ghostArr
  rw [← ghost_len₁ P Q M o, List.drop_left' rfl]

theorem ghost_blk (o : Option ℤ) :
    DynLIS.vals (((ghostArr P Q M o).drop (ghostB P Q M)).take (ghostB P Q M)) = M := by
  rw [ghost_drop, List.take_of_length_le (by simp [ghostB]; omega), vals_append, vals_map_some, vals_none,
    List.append_nil]

theorem ghost_length (o : Option ℤ) : (ghostArr P Q M o).length = 2 * ghostB P Q M := by
  simp [ghostArr, ghostB]; omega

theorem ghost_take₂ (o : Option ℤ) :
    DynLIS.vals ((ghostArr P Q M o).take (2 * ghostB P Q M)) = P ++ (o.toList ++ Q) ++ M := by
  rw [Nat.two_mul, List.take_add, vals_append, ghost_take₁, ghost_blk]

theorem ghost_vals (o : Option ℤ) : DynLIS.vals (ghostArr P Q M o) = P ++ (o.toList ++ Q) ++ M := by
  rw [← ghost_take₂, ← ghost_length P Q M o, List.take_length]

/-- The state of `DynLIS` for this array. -/
def ghost (o : Option ℤ) (o' : Option ℤ) (W : Finset ℤ) : State :=
  ⟨ghostB P Q M, ghostArr P Q M o,
    [∅, patience (P ++ (o'.toList ++ Q)), patience (P ++ (o'.toList ++ Q) ++ M)], W, 0⟩

theorem ghost_numBlocks (o o' : Option ℤ) (W : Finset ℤ) : numBlocks (ghost P Q M o o' W) = 2 := by
  unfold numBlocks ghost
  simp only [ghost_length]
  have h : 0 < ghostB P Q M := Nat.succ_pos _
  apply Nat.div_eq_of_lt_le <;> omega

theorem ghost_blk₂ (o o' : Option ℤ) (W : Finset ℤ) : blk (ghost P Q M o o' W) 2 = M := by
  unfold blk ghost
  simp only [show 2 - 1 = 1 from rfl, Nat.one_mul]
  exact ghost_blk P Q M o

end Ghost

/-! ### One search -/

/-- The least and the greatest value for the searches of a phase, from the values `W`. -/
def loW (W : Finset ℤ) : ℤ := loOf ⟨0, [], [], W, 0⟩
def topW (W : Finset ℤ) : ℤ := vtopOf ⟨0, [], [], W, 0⟩

theorem lo_eq {wk : Ordnode ℤ} (h : Ordnode.Valid wk) : (match (minS wk).val with
      | ⊤ => 0
      | (k : ℤ) => k - 1) = loW (tset wk) := by
  rw [minS_eq, val_ofPair, minC_fst h]
  unfold loW loOf
  by_cases hn : (tset wk).Nonempty
  · simp only [hn, ↓reduceDIte, ← Finset.coe_min' hn]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hn]; simp

theorem top_eq {wk : Ordnode ℤ} (h : Ordnode.Valid wk) : (match (maxS wk).val with
      | ⊥ => 0
      | (k : ℤ) => k + 1) = topW (tset wk) := by
  rw [maxS_eq, val_ofPair, maxC_fst h]
  unfold topW vtopOf
  by_cases hn : (tset wk).Nonempty
  · simp only [hn, ↓reduceDIte, ← Finset.coe_max' hn]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hn]; simp

/-- The steps of the search in one block of at most `b` elements, with at most `N` tails and values. -/
def searchE (b N : ℕ) : ℕ :=
  3 * (2 * ((3 * Nat.log 2 (N + 1) + 9) * (predBound (cW b) (Nat.clog 2 b) (3 * Nat.log 2 (N + 1) + 8) + 1)) +
    predBound (cW b) (Nat.clog 2 b) (3 * Nat.log 2 (N + 1) + 8)) + 1

theorem patience_card_le (l : List ℤ) : (patience l).card ≤ l.length := by
  rw [← lis_eq_card_patience]; exact lis_le_length l

theorem size_le_of {t : Ordnode ℤ} {l : List ℤ} (hv : Ordnode.Valid t) (h : tset t = patience l) :
    Ordnode.size t ≤ l.length := by
  rw [size_eq_card hv, h]; exact patience_card_le l

/-- With the element (`some y`) or without it (`none`). -/
def side (y : ℤ) (present : Bool) : Option ℤ := if present then some y else none

/-- **One block of the wave.** `P ++ y :: Q` and `P ++ Q` are the elements before the block with and without the element that
comes or goes; the stored tails are those of the old side. The search returns the pair of the tails after the block. -/
theorem wave_step {P Q : List ℤ} {y : ℤ} {del : Bool} {B : Blk} {T wk : Ordnode ℤ} {b N : ℕ} {α : ℤ} {β : WithTop ℤ}
    (hB : BlkOK (P ++ ((side y del).toList ++ Q)) B) (hb : B.vals.length ≤ b)
    (hTv : Ordnode.Valid T) (hT : tset T = patience (P ++ ((side y del).toList ++ Q)))
    (hwv : Ordnode.Valid wk) (hw : ∀ v ∈ P ++ y :: Q ++ B.vals, v ∈ tset wk)
    (hN : (P ++ y :: Q ++ B.vals).length ≤ N) (hNw : Ordnode.size wk ≤ N)
    (hpair : RelPair (patience (P ++ y :: Q)) (patience (P ++ Q)) α β) :
    let R : Block := ⟨B.nd, B.tr, T, B.after⟩
    let sr := searchS 1 (predLS R (loW (tset wk)) del α β) (predRS R (loW (tset wk)) del α β) (loW (tset wk))
      (topW (tset wk)) wk
    sr.cost ≤ searchE b N ∧
    ((patience (P ++ y :: Q ++ B.vals) = patience (P ++ Q ++ B.vals) ∧ sr.val = none) ∨
      ∃ α' β', RelPair (patience (P ++ y :: Q ++ B.vals)) (patience (P ++ Q ++ B.vals)) α' β' ∧
        sr.val = some (α', β')) := by
  intro R sr
  obtain ⟨M, hM⟩ : ∃ M, M = B.vals := ⟨_, rfl⟩
  rw [← hM] at hb hw hN ⊢
  set W := tset wk with hW
  -- the state of `DynLIS`: the new array, the old tails
  set s := ghost P Q M (side y (!del)) (side y del) W with hs
  set a := ghostArr P Q M none with ha
  have hsb : s.b = ghostB P Q M := rfl
  have hset : ∀ o, a.set P.length o = ghostArr P Q M o := fun o => ghost_set P Q M none o
  have hblk : blk s 2 = M := ghost_blk₂ _ _ _ _ _ _
  have hK : numBlocks s = 2 := ghost_numBlocks _ _ _ _ _ _
  have hi1 : tHi a P.length y (ghostB P Q M) = patience (P ++ y :: Q) := by
    unfold tHi; rw [hset, ghost_take₁]; rfl
  have lo1 : tLo a P.length (ghostB P Q M) = patience (P ++ Q) := by
    unfold tLo; rw [hset, ghost_take₁]; rfl
  have hi2 : tHi a P.length y (2 * ghostB P Q M) = patience (P ++ y :: Q ++ M) := by
    unfold tHi; rw [hset, ghost_take₂]; rfl
  have lo2 : tLo a P.length (2 * ghostB P Q M) = patience (P ++ Q ++ M) := by
    unfold tLo; rw [hset, ghost_take₂]; rfl
  have hstep := search_step s a P.length y del 2 (by rw [hsb]; unfold ghostB; omega) (by omega)
    (by rw [hset, hset]; cases del <;> rfl)
    (by
      rw [show (2 - 1) * s.b = ghostB P Q M by rw [hsb]; omega, hi1, lo1]
      cases del <;> rfl)
    (by
      intro v hv
      rw [hset, ghost_vals] at hv
      exact hw v hv)
    (by
      intro v hv
      rw [hset, ghost_vals] at hv
      refine hw v ?_
      simp only [Option.toList_none, List.nil_append, List.mem_append, List.mem_cons] at hv ⊢
      tauto) α β (by
      rw [show (2 - 1) * s.b = ghostB P Q M by rw [hsb]; omega, hi1, lo1]; exact hpair)
  rw [show 2 * s.b = 2 * ghostB P Q M from rfl, hi2, lo2] at hstep
  -- the block as `DynLIS` reads it
  set tt : List (Ordnode ℤ) := [.nil, T, B.after] with htt
  set trees : List (Option DynLIS.PTree) := [none, none, B.tr.map QTree.toP] with htr
  have hBR : BRel (cW b) R s tt trees 2 :=
    ⟨by rw [hblk]; change WinOK B.nd M _; rw [hB.nd, hM]; exact winOK_node _ (hM ▸ hb), rfl, hB.wf, rfl, rfl⟩
  have hTT : TTOK tt s.tails := by
    intro k
    match k with
    | 0 => exact ⟨Ordnode.valid_nil, rfl⟩
    | 1 => exact ⟨hTv, hT⟩
    | 2 => exact ⟨hB.av, hB.as.trans (by rw [← hM]; rfl)⟩
    | k + 3 => exact ⟨by simpa [htt] using Ordnode.valid_nil, by simp [htt, hs, ghost, tset_nil]⟩
  have hTr : TreeOK s 2 (trees.getD 2 none) := by
    change TreeOK' (blk s 2) _ _
    rw [hblk, hM]; exact hB.tr
  have hloW : loOf s = loW W := rfl
  have htopW : vtopOf s = topW W := rfl
  have hC : CompOK s 2 := by
    intro v hv
    have e1 : (fun u => (stored s (2 - 1) u : ℤ)) =
        fun u => (profile (P ++ ((side y del).toList ++ Q)) u : ℤ) := by
      funext u; rw [profile_eq_card_patience]; rfl
    rw [e1, hblk, gmax_profile _ _ _ ?_ v hv, profile_eq_card_patience]
    · rfl
    · intro z hz
      refine loOf_lt (hw z ?_)
      cases del <;> simp only [side, Bool.false_eq_true, ↓reduceIte, Option.toList_none, Option.toList_some, List.nil_append,
        List.singleton_append, List.mem_append, List.mem_cons] at hz ⊢ <;> tauto
  have hWK : WKRel 1 wk W := ⟨one_pos, hwv, by simp [hW]⟩
  have hmono := mongeTri_winZ (blk s 2)
  have hS := searchC_fst 1 (predLC (cW b) s tt trees (loOf s) del 2 α β) (predRC (cW b) s tt trees (loOf s) del 2 α β)
    (predL (waveProfile s del 2 α β) (winZ (blk s 2)) (loOf s) α)
    (predR (waveProfile s del 2 α β) (winZ (blk s 2)) (loOf s) β) (loOf s) (vtopOf s) wk W hWK (loOf_le_vtopOf s)
    (fun v hv => (predLC_fst (cW b) s tt trees hTT del 2 α β v).trans
      (predL_iff_predLT s trees del 2 α β hTr hC v hv).symm)
    (fun v hv => (predRC_fst (cW b) s tt trees hTT del 2 α β v).trans
      (predR_iff_predRT s trees del 2 α β hTr hC v hv).symm)
    (fun v v' hv hvv' h => predL_mono _ _ hmono _ α v v' hv hvv' h)
    (fun v v' hv hvv' h => predR_anti _ _ hmono _ β v v' hv hvv' h)
  obtain ⟨c1, c2⟩ := searchS_spec 1 (predLS_sim hBR (loW W) del α β) (predRS_sim hBR (loW W) del α β) (loW W) (topW W) wk
  rw [hloW, htopW] at hS hstep
  refine ⟨?_, ?_⟩
  · -- the steps
    have hh : ∀ k t, 1 ≤ k → trees.getD k none = some t → t.Sorted ∧ t.height ≤ Nat.clog 2 b := by
      intro k t hk ht
      match k, hk with
      | 1, _ => simp [htr] at ht
      | 2, _ =>
        rw [ht] at hTr
        exact ⟨hTr.1, hTr.2.2.2.trans (Nat.clog_mono_right 2 (by rw [hblk]; exact hb))⟩
      | k + 3, _ => simp [htr] at ht
    have hside : (P ++ ((side y del).toList ++ Q)).length ≤ (P ++ y :: Q).length := by
      cases del <;> simp [side]
    have hR : ∀ k, hgt (tt.getD k Ordnode.nil) ≤ 3 * Nat.log 2 (N + 1) + 8 := by
      intro k
      refine hgt_le_of_size (hTT k).1 ?_
      rw [size_eq_card (hTT k).1, (hTT k).2]
      simp only [List.length_append] at hN hside
      match k with
      | 0 => simp [hs, ghost]
      | 1 =>
        refine (patience_card_le _).trans ?_
        simp only [List.length_append]; omega
      | 2 =>
        refine (patience_card_le _).trans ?_
        simp only [List.length_append]; omega
      | k + 3 => simp [hs, ghost]
    have hw' : hgt wk ≤ 3 * Nat.log 2 (N + 1) + 8 := hgt_le_of_size hwv hNw
    have := searchC_cost 1 (predLC (cW b) s tt trees (loW W) del 2 α β) (predRC (cW b) s tt trees (loW W) del 2 α β)
      (loW W) (topW W) wk (predBound (cW b) (Nat.clog 2 b) (3 * Nat.log 2 (N + 1) + 8))
      (fun v => predLC_cost _ _ _ _ _ _ hh hR _ _ 2 (by omega) _ _ _)
      (fun v => predRC_cost _ _ _ _ _ _ hh hR _ _ 2 (by omega) _ _ _)
    have h2 := Nat.mul_le_mul_right (predBound (cW b) (Nat.clog 2 b) (3 * Nat.log 2 (N + 1) + 8) + 1)
      (show hgt wk + 1 ≤ 3 * Nat.log 2 (N + 1) + 9 by omega)
    change (searchS _ _ _ _ _ _).cost ≤ _
    rw [← hW]
    unfold searchE
    omega
  · have e : sr.val = _ := c1.trans hS
    rw [e]
    exact hstep

/-! ### The probe tree and the tails of the block -/

/-- The steps for the probe tree of one block. -/
def shiftE (b : ℕ) : ℕ := 2 * addBound (cW b) (Nat.clog 2 b) (3 * Nat.log 2 (b + 1) + 8) + 2

/-- The end of the candidates that change. -/
def hiOf (β : WithTop ℤ) (l : ℤ) : ℤ := match β with
  | ⊤ => l
  | (u : ℤ) => u - 1

theorem shiftS_some {del : Bool} {α : ℤ} {β : WithTop ℤ} {B : Blk} {t : QTree} (h : B.tr = some t) :
    shiftS del α β B = (do
      tick
      let t' ← rangeAddS (winN B.nd) B.bt α (hiOf β t.last) (if del then -1 else 1) t
      return some t') := by
  unfold shiftS; rw [h]; cases β <;> rfl

theorem shiftS_spec {L L' : List ℤ} {B : Blk} (hB : BlkOK L B) {b : ℕ} (hb : B.vals.length ≤ b) (del : Bool) (α : ℤ)
    (β : WithTop ℤ) (h : ∀ u, (((patience L').filter (· ≤ u)).card : ℤ) =
      ((patience L).filter (· ≤ u)).card + (if del then -1 else 1) * ind α β u) :
    (∀ t, (shiftS del α β B).val = some t → t.WF) ∧
      TreeOK' B.vals (patience L') ((shiftS del α β B).val.map QTree.toP) ∧
      (shiftS del α β B).cost ≤ shiftE b := by
  have key : TreeOK' B.vals (patience L') ((B.tr.map QTree.toP).map fun t => (PTree.rangeAdd (winZ B.vals)
      B.vals.toFinset α (hiOf β t.umax) (if del then -1 else 1) t).1) := by
    have := treeOK'_add B.vals (patience L) (patience L') del α β _ hB.tr h
    cases β <;> exact this
  cases ht : B.tr with
  | none =>
    rw [ht] at key
    have e : shiftS del α β B = (do tick; return none) := by unfold shiftS; rw [ht]
    rw [e]
    refine ⟨fun t h => by simp at h, key, ?_⟩
    simp only [cost_bind, cost_tick, cost_pure, shiftE]; omega
  | some t =>
    have hwt := hB.wf t ht
    have hok := hB.tr
    rw [ht] at hok key
    have hQ : QOK (winN B.nd) (winZ B.vals) (cW b) := by rw [hB.nd]; exact winOK_node _ hb
    obtain ⟨q1, q2, q3⟩ := rangeAddS_sim hQ B.bt α (hiOf β t.toP.umax) (if del then -1 else 1) t hwt
    have hf := PTree.rangeAddC_fst (winZ B.vals) (cW b) B.vals.toFinset B.bt (mongeTri_winZ _) (pieceConstV_winZ _) hB.btv
      hB.bts t.toP hok.1 hok.2.1 α (hiOf β t.toP.umax) (if del then -1 else 1)
    -- the steps, by the bound of `DynLIS` for one block
    have hh := hok.2.2.2.trans (Nat.clog_mono_right 2 hb)
    have hbt : hgt B.bt ≤ 3 * Nat.log 2 (b + 1) + 8 := by
      refine hgt_le_of_size hB.btv ?_
      rw [size_eq_card hB.btv, hB.bts]
      exact (List.toFinset_card_le _).trans hb
    have h1 := PTree.rangeAddC_cost_sorted (winZ B.vals) (cW b) B.bt t.toP hok.1 α (hiOf β t.toP.umax)
      (if del then -1 else 1)
    have h2 : PTree.thrBound (cW b) B.bt t.toP.height ≤
        (3 * Nat.log 2 (b + 1) + 8 + 2) * (2 * (Nat.clog 2 b + cW b + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * t.toP.height * (PTree.thrBound (cW b) B.bt t.toP.height + 2) ≤
        2 * Nat.clog 2 b * ((3 * Nat.log 2 (b + 1) + 8 + 2) * (2 * (Nat.clog 2 b + cW b + 1) + 1) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [shiftS_some ht, QTree.last_eq hwt]
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    refine ⟨fun t' h' => by rw [← Option.some_inj.1 h']; exact q1, ?_, ?_⟩
    · simp only [Option.map_some] at key ⊢
      rw [q2, hf]
      exact key
    · unfold shiftE addBound
      omega

/-- The steps for the tails after one block. -/
def changeE (N : ℕ) : ℕ := 6 * (3 * Nat.log 2 (N + 1) + 9)

theorem changeS_spec {Th Tl : Finset ℤ} {t : Ordnode ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th Tl α β) (del : Bool)
    (hv : Ordnode.Valid t) (ht : tset t = if del then Th else Tl) {N : ℕ} (hN : Ordnode.size t ≤ N) :
    Ordnode.Valid (changeS del α β t).val ∧ tset (changeS del α β t).val = (if del then Tl else Th) ∧
      (changeS del α β t).cost ≤ changeE N := by
  obtain ⟨h1, h2⟩ := changeS_sim del α β t
  obtain ⟨g1, g2⟩ := changeTree_spec del α β hv
  have h3 := changeTreeC_cost del α β hv
  have h4 := Nat.log_mono_right (b := 2) (show Ordnode.size t + 1 ≤ N + 1 by omega)
  rw [changeTreeC_fst] at h1
  rw [h1]
  refine ⟨g1, by rw [g2, ht, changeSet_spec del h], ?_⟩
  unfold changeE
  omega

end RangeLIS.SqrtIndel
