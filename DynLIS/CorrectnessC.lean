import DynLIS.WaveC
import DynLIS.StepC
import DynLIS.KeysC

/-!
# The cost model computes the path-copying model's states (P19, C3)

PLAN.md §9. `phaseC_rs`: one counted phase computes `phaseR`'s state, keeps the key tree and
keeps the breakpoint trees exact. `updateC_rs`, `runC_rs`: the same for updates and runs;
`algC_correct`: the counted model reports the LIS after every sequence of assignments.
-/

namespace DynLIS

open _root_.Ordnode

theorem blk_of_gt {s : State} (hb : 0 < s.b) {j : ℕ} (hj : numBlocks s < j) : blk s j = [] := by
  have h1 := le_numBlocks_mul s.arr.length s.b hb
  have h2 : numBlocks s * s.b ≤ (j - 1) * s.b := Nat.mul_le_mul_right _ (by omega)
  unfold blk
  rw [List.drop_eq_nil_of_le (by unfold numBlocks at h2; omega)]
  simp [vals]

/-- The step of `phaseC`'s tails-tree fold. -/
abbrev ttStepC (del : Bool) (a : List (Ordnode ℤ) × ℕ) (c : ℕ × ℤ × WithTop ℤ) :
    List (Ordnode ℤ) × ℕ :=
  (a.1.set c.1 (changeTreeC del c.2.1 c.2.2 (a.1.getD c.1 Ordnode.nil)).1,
    a.2 + (changeTreeC del c.2.1 c.2.2 (a.1.getD c.1 Ordnode.nil)).2 + 1)

theorem waveFromT_pairwise (s : State) (trees : List (Option PTree)) (del : Bool) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ),
      (waveFromT s trees del fuel k α β).Pairwise (fun r r' => r.1 < r'.1)
  | 0, _, _, _ => by simp [waveFromT]
  | fuel + 1, k, α, β => by
    simp only [waveFromT]
    split_ifs
    · simp
    · split
      · simp
      · rename_i L β' _
        refine List.pairwise_cons.2 ⟨fun c hc => ?_, waveFromT_pairwise s trees del fuel (k + 1) L β'⟩
        have := waveFromT_ge s trees del fuel (k + 1) L β' c hc
        simp only
        omega

theorem waveT_recs (trees : List (Option PTree)) (r : Replayed) :
    (waveT trees r).recs.Pairwise (fun c c' => c.1 < c'.1) ∧
      ∀ c ∈ (waveT trees r).recs, r.k₀ ≤ c.1 := by
  unfold waveT
  rcases r.pair with _ | ⟨α, β⟩
  · simp
  · simp only
    refine ⟨List.pairwise_cons.2 ⟨fun c hc => ?_, waveFromT_pairwise _ _ _ _ _ _ _⟩, ?_⟩
    · have := waveFromT_ge _ _ _ _ _ _ _ c hc
      omega
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact le_rfl
      · have := waveFromT_ge _ _ _ _ _ _ _ c hc
        omega

/-- **One counted phase is one phase of the path-copying model**, with the key tree
unchanged and the breakpoint trees exact for the new state. -/
theorem phaseC_rs (cM cPi : ℕ) (cs : CState) (x : ℕ) (new : Option ℤ)
    (hinv : Inv cs.rs.ts.s) (htree : TreeInv cs.rs.ts) (hx : x < cs.rs.ts.s.arr.length)
    (htt : TTRel cs.rs.tt cs.rs.ts.s.tails)
    (hW : WKRel (cs.rs.ts.s.arr.length : ℤ) cs.wk cs.rs.ts.s.W)
    (hbt : BTRel cs.bt cs.rs.ts.s) :
    (phaseC cM cPi cs x new).1.rs = (phaseR cs.rs x new).1 ∧
      (phaseC cM cPi cs x new).1.wk = cs.wk ∧
      BTRel (phaseC cM cPi cs x new).1.bt (phaseR cs.rs x new).1.ts.s := by
  set s := cs.rs.ts.s with hs
  set T := cs.rs.tt.getD (x / s.b) Ordnode.nil with hT
  set r := (replayR s T x new).1 with hr
  have hb := hinv.hb
  have hrs : r.s = setArr s x new := rfl
  have hrk : r.k₀ = x / s.b + 1 := rfl
  have hK1 : numBlocks r.s = numBlocks s := numBlocks_setArr s x new
  have hk₀K : x / s.b + 1 ≤ numBlocks s := div_add_one_le_numBlocks hb hx
  have hblk1 : ∀ j, 1 ≤ j → j ≠ x / s.b + 1 → blk r.s j = blk s j :=
    fun j hj hne => blk_eq_of_set s r.s x new hb rfl rfl j hj hne
  -- the wave
  have hwave : (waveC cM cs r).1 = (waveT cs.rs.ts.trees r).recs := by
    apply waveC_fst
    · exact fun k => htt.2 k
    · have : r.s.arr.length = s.arr.length := by simp [hrs, setArr]
      rw [this]
      exact hW
    · intro j hj hjK
      rw [hK1] at hjK
      rw [hrk] at hj
      refine ⟨?_, ?_⟩
      · show TreeOK' (blk r.s j) (s.tails.getD (j - 1) ∅) _
        rw [hblk1 j (by omega) (by omega)]
        exact htree.ok j (by omega) hjK
      · intro v hv
        have := compOK_of_inv hinv j (by omega) hjK v hv
        rw [hblk1 j (by omega) (by omega)]
        exact this
  set w := waveT cs.rs.ts.trees r with hw
  have hwe : ({ s := r.s, del := r.del, recs := (waveC cM cs r).1, calls := r.calls } : Waved) =
      w := by rw [hwave]; rfl
  set p := apply w with hp
  have hpa : p.1.arr = s.arr.set x new := rfl
  have hpb : p.1.b = s.b := rfl
  have hKp : numBlocks p.1 = numBlocks s := by simp [numBlocks, hpa, hpb]
  have hblkp : ∀ j, 1 ≤ j → j ≠ x / s.b + 1 → blk p.1 j = blk s j :=
    fun j hj hne => blk_eq_of_set s p.1 x new hb hpb hpa j hj hne
  obtain ⟨hpw, hge⟩ := waveT_recs cs.rs.ts.trees r
  have hlen : cs.rs.ts.trees.length = numBlocks s + 1 := htree.len
  -- step 3 on the probe trees
  have hq : (w.recs.foldl (addRecC cM p.1 cs.bt r.del) (cs.rs.ts.trees, 0)).1 =
      (w.recs.foldl (addRec p.1 w.del) (cs.rs.ts.trees, 0)).1 := by
    apply foldl_addRecC_fst cM p.1 cs.bt r.del w.recs cs.rs.ts.trees 0 0 hpw
    · intro c hc t ht
      have hc1 := hge c hc
      rw [hrk] at hc1
      by_cases hcK : c.1 + 1 ≤ numBlocks s
      · have hok := htree.ok (c.1 + 1) (by omega) hcK
        rw [ht] at hok
        rw [hblkp (c.1 + 1) (by omega) (by omega)]
        exact ⟨hok.1, hok.2.1⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)] at ht
        cases ht
    · intro c hc
      have hc1 := hge c hc
      rw [hrk] at hc1
      by_cases hcK : c.1 + 1 ≤ numBlocks s
      · rw [hblkp (c.1 + 1) (by omega) (by omega)]
        exact hbt.2 (c.1 + 1) (by omega) hcK
      · rw [blk_of_gt (s := p.1) (by rw [hpb]; exact hb) (by rw [hKp]; omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hbt.1]; omega)]
        exact ⟨valid_nil, rfl⟩
  -- step 3 on the tails trees
  have htf := foldl_changeTreeC_fst r.del w.recs cs.rs.tt 0
  -- the phaseR state
  have hR : (phaseR cs.rs x new).1 =
      { ts := { s := p.1, trees := ((w.recs.foldl (addRec p.1 w.del) (cs.rs.ts.trees, 0)).1.set
          r.k₀ (buildTree p.1 r.k₀)) },
        tt := w.recs.foldl (fun tt c => tt.modify c.1 (changeTree w.del c.2.1 c.2.2)) cs.rs.tt } :=
    rfl
  have httR := phaseR_ttRel cs.rs x new htt
  rw [hR] at httR
  obtain ⟨hbe, hbv, hbs⟩ := buildTreeC_fst cM p.1
    (w.recs.foldl (fun tt c => tt.modify c.1 (changeTree w.del c.2.1 c.2.2)) cs.rs.tt) r.k₀
    (httR.2 _).1 (httR.2 _).2
  set TT := (w.recs.foldl (ttStepC r.del) (cs.rs.tt, 0)).1 with hTT
  have hC : (phaseC cM cPi cs x new).1 =
      { rs := { ts := { s := p.1, trees := ((w.recs.foldl (addRecC cM p.1 cs.bt r.del)
          (cs.rs.ts.trees, 0)).1.set r.k₀ (buildTreeC cM p.1 TT r.k₀).1.1) }, tt := TT },
        wk := cs.wk, bt := cs.bt.set r.k₀ (buildTreeC cM p.1 TT r.k₀).1.2 } := by
    simp only [phaseC]
    rw [hwe, hwave]
  have hTT' : TT = w.recs.foldl (fun tt c => tt.modify c.1 (changeTree w.del c.2.1 c.2.2))
      cs.rs.tt := htf
  rw [hC, hR, hTT', hbe, hq]
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨by rw [List.length_set, hbt.1, hKp], fun j hj hjK => ?_⟩
  rw [hKp] at hjK
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hjk : r.k₀ = j
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left (by rw [hbt.1]; omega)]
    exact ⟨hbv, hbs⟩
  · rw [ite_eq_right hjk, ← List.getD_eq_getElem?_getD,
      hblkp j hj (by rw [← hrk]; exact Ne.symm hjk)]
    exact hbt.2 j hj hjK

/-! ### Updates and runs -/

/-- The invariant of the counted model between updates. -/
structure CInv (cs : CState) : Prop where
  inv : Inv cs.rs.ts.s
  tree : TreeInv cs.rs.ts
  tt : TTRel cs.rs.tt cs.rs.ts.s.tails
  pres : ∀ o ∈ cs.rs.ts.s.arr, o ≠ none
  hW : cs.rs.ts.s.W = (vals cs.rs.ts.s.arr).toFinset
  wkv : Valid cs.wk
  wks : tset cs.wk = keysOf cs.rs.ts.s.arr
  bt : BTRel cs.bt cs.rs.ts.s

/-- **One counted update is one update of the path-copying model**, and keeps the invariant. -/
theorem updateC_spec (cM cPi : ℕ) (cs : CState) (x : ℕ) (y : ℤ) (h : CInv cs) :
    (updateC cM cPi cs x y).1.rs = updateR cs.rs x y ∧ CInv (updateC cM cPi cs x y).1 := by
  by_cases hx : x < cs.rs.ts.s.arr.length
  swap
  · have e1 : updateC cM cPi cs x y = (cs, 1) := by simp [updateC, hx]
    have e2 : updateR cs.rs x y = cs.rs := by simp [updateR, hx]
    rw [e1, e2]
    exact ⟨rfl, h⟩
  set s := cs.rs.ts.s with hs
  have hinv := h.inv
  have htree := h.tree
  have htt := h.tt
  obtain ⟨y0, hy0⟩ : ∃ y0, s.arr[x]? = some (some y0) := by
    rw [List.getElem?_eq_getElem hx]
    have := h.pres _ (List.getElem_mem hx)
    obtain ⟨y0, h'⟩ := Option.ne_none_iff_exists'.1 this
    exact ⟨y0, by rw [h']⟩
  have hz : s.arr.getD x none = some y0 := by
    rw [List.getD_eq_getElem?_getD, hy0]
    rfl
  have hself : s.arr.set x (some y0) = s.arr := by
    have : s.arr[x] = some y0 := by
      rw [List.getElem?_eq_getElem hx] at hy0
      exact Option.some_inj.1 hy0
    rw [← this, List.set_getElem_self]
  have hlenpos : 0 < s.arr.length := by omega
  set key := y * (s.arr.length : ℤ) + x with hkey
  set wk1 := Ordnode.insert key cs.wk with hwk1
  set s0 : State := { s with W := insert y s.W } with hs0
  set ts0 : TState := { cs.rs.ts with s := s0 } with hts0
  set rs0 : RState := { cs.rs with ts := ts0 } with hrs0
  set cs1 : CState := { cs with rs := rs0, wk := (insertC key cs.wk).1 } with hcs1
  have hcs1wk : cs1.wk = wk1 := insertC_fst key cs.wk
  have hinv0 : Inv s0 := inv_insertW hinv y
  have htree0 : TreeInv ts0 := ⟨htree.len, htree.ok⟩
  have hkd : key / (s.arr.length : ℤ) = y := key_div _ y x hx
  have hW0 : WKRel (s0.arr.length : ℤ) cs1.wk s0.W := by
    refine ⟨by simp [hs0]; omega, ?_, ?_⟩
    · rw [hcs1wk]
      exact insert.valid _ h.wkv
    · rw [hcs1wk, tset_insert h.wkv, Finset.image_insert, h.wks]
      change insert (key / (s.arr.length : ℤ)) ((keysOf s.arr).image (· / (s.arr.length : ℤ))) =
        insert y s.W
      rw [hkd, image_keysOf, h.hW]
  -- phase (i)
  obtain ⟨e1, hwkc1, hbt1⟩ := phaseC_rs cM cPi cs1 x none hinv0 htree0 hx htt hW0 h.bt
  have hold1 : ∀ n, patience (vals (s0.arr.take n)) = oldT true s0.arr x y0 n :=
    fun n => by simp [oldT, tHi, hs0, hself]
  have hWhi1 : ∀ v ∈ vals (s0.arr.set x (some y0)), v ∈ s0.W := fun v hv => by
    rw [hs0, hself] at hv
    exact hinv0.hW v hv
  have hWlo1 : ∀ v ∈ vals (s0.arr.set x none), v ∈ s0.W :=
    fun v hv => hinv0.hW v (mem_vals_set_none hv)
  obtain ⟨e1s, htree1⟩ := phaseT_spec ts0 s0 rfl x none y0 true hinv0 htree0 hx rfl (by simp)
    hold1 hWhi1 hWlo1
  obtain ⟨hinv1, harr1, hW1⟩ := phase_spec_aux s0 x none y0 true hinv0 hx rfl (by simp)
    hold1 hWhi1 hWlo1
  have eR1 : (phaseR rs0 x none).1.ts = (phaseT ts0 x none).1 :=
    phaseR_ts rs0 x none (htt.2 _).1 (htt.2 _).2 (tails_succ_of_inv hinv0 hx)
  set c1 := (phaseC cM cPi cs1 x none).1 with hc1
  set rs1 := (phaseR rs0 x none).1 with hrs1
  have htt1 : TTRel rs1.tt rs1.ts.s.tails := phaseR_ttRel rs0 x none htt
  have hs1 : rs1.ts.s = (phase s0 x none).1 := by rw [eR1, e1s]
  have hinv1' : Inv rs1.ts.s := hs1 ▸ hinv1
  have htree1' : TreeInv rs1.ts := eR1 ▸ htree1
  have hx1 : x < rs1.ts.s.arr.length := by rw [hs1, harr1]; simpa using hx
  have hW1' : WKRel (rs1.ts.s.arr.length : ℤ) c1.wk rs1.ts.s.W := by
    rw [hwkc1, hs1, harr1, hW1, List.length_set]
    exact hW0
  -- phase (ii)
  obtain ⟨e2, hwkc2, hbt2⟩ := phaseC_rs cM cPi c1 x (some y) (by rw [e1]; exact hinv1')
    (by rw [e1]; exact htree1') (by rw [e1]; exact hx1) (by rw [e1]; exact htt1)
    (by rw [e1]; exact hW1') (by rw [e1]; exact hbt1)
  rw [e1] at e2 hbt2
  -- the final state
  have hU : (updateC cM cPi cs x y).1 =
      { (phaseC cM cPi c1 x (some y)).1 with
          rs := { (phaseC cM cPi c1 x (some y)).1.rs with ts := { (phaseC cM cPi c1 x (some y)).1.rs.ts with
            s := { (phaseC cM cPi c1 x (some y)).1.rs.ts.s with
              W := (vals (phaseC cM cPi c1 x (some y)).1.rs.ts.s.arr).toFinset } } },
          wk := (if y0 = y then ((phaseC cM cPi c1 x (some y)).1.wk, 1)
            else eraseC (y0 * (s.arr.length : ℤ) + x) (phaseC cM cPi c1 x (some y)).1.wk).1 } := by
    have hz' : List.getD cs.rs.ts.s.arr x none = some y0 := hz
    unfold updateC
    rw [ite_eq_left hx]
    simp only [hz']
    split_ifs <;> rfl
  rw [hU]
  set c2 := (phaseC cM cPi c1 x (some y)).1 with hc2
  have hR : updateR cs.rs x y = { (phaseR rs1 x (some y)).1 with
      ts := { (phaseR rs1 x (some y)).1.ts with s := { (phaseR rs1 x (some y)).1.ts.s with
        W := (vals (phaseR rs1 x (some y)).1.ts.s.arr).toFinset } } } := by
    unfold updateR
    rw [ite_eq_left hx]
  have hFr : ({ c2.rs with ts := { c2.rs.ts with s := { c2.rs.ts.s with
      W := (vals c2.rs.ts.s.arr).toFinset } } } : RState) = updateR cs.rs x y := by
    rw [hR, e2]
  refine ⟨hFr, ?_⟩
  have eRT := updateR_spec cs.rs x y hinv htree htt h.pres
  obtain ⟨eT, htreeU⟩ := updateT_spec cs.rs.ts x y hinv htree h.pres
  obtain ⟨hinvU, harrU, hpresU⟩ := update_spec s x y hinv h.pres
  have hsU : (updateR cs.rs x y).ts.s = update s x y := by rw [eRT, eT]
  have hwkc2 : c2.wk = wk1 := by rw [hwkc2, hwkc1, hcs1wk]
  have harrF : c2.rs.ts.s.arr = s.arr.set x (some y) := by
    have : (updateR cs.rs x y).ts.s.arr = c2.rs.ts.s.arr := by rw [← hFr]
    rw [← this, hsU, harrU]
    rfl
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · show Inv ({ c2.rs with ts := { c2.rs.ts with s := { c2.rs.ts.s with
      W := (vals c2.rs.ts.s.arr).toFinset } } } : RState).ts.s
    rw [hFr, hsU]
    exact hinvU
  · show TreeInv ({ c2.rs with ts := { c2.rs.ts with s := { c2.rs.ts.s with
      W := (vals c2.rs.ts.s.arr).toFinset } } } : RState).ts
    rw [hFr, eRT]
    exact htreeU
  · show TTRel ({ c2.rs with ts := { c2.rs.ts with s := { c2.rs.ts.s with
      W := (vals c2.rs.ts.s.arr).toFinset } } } : RState).tt
      ({ c2.rs with ts := { c2.rs.ts with s := { c2.rs.ts.s with
      W := (vals c2.rs.ts.s.arr).toFinset } } } : RState).ts.s.tails
    rw [hFr]
    exact updateR_ttRel cs.rs x y htt
  · show ∀ o ∈ c2.rs.ts.s.arr, o ≠ none
    have : (updateR cs.rs x y).ts.s.arr = c2.rs.ts.s.arr := by rw [← hFr]
    rw [← this, hsU]
    exact hpresU
  · show Valid (if y0 = y then (c2.wk, 1)
      else eraseC (y0 * (s.arr.length : ℤ) + x) c2.wk).1
    split_ifs
    · rw [hwkc2]; exact insert.valid _ h.wkv
    · rw [eraseC_fst, hwkc2]; exact erase.valid _ (insert.valid _ h.wkv)
  · show tset (if y0 = y then (c2.wk, 1)
      else eraseC (y0 * (s.arr.length : ℤ) + x) c2.wk).1 = keysOf c2.rs.ts.s.arr
    rw [harrF, keysOf_set s.arr x y0 y hz]
    split_ifs with hyy
    · subst hyy
      rw [hwkc2, tset_insert h.wkv, h.wks, Finset.insert_erase (mem_keysOf s.arr x y0 hz),
        Finset.insert_eq_of_mem (mem_keysOf s.arr x y0 hz)]
    · rw [eraseC_fst, hwkc2, tset_erase (insert.valid _ h.wkv), tset_insert h.wkv, h.wks,
        Finset.erase_insert_of_ne]
      intro he
      apply hyy
      have := congrArg (· / (s.arr.length : ℤ)) he
      rw [key_div _ y0 x hx, key_div _ y x hx] at this
      exact this.symm
  · exact hbt2

theorem runC_spec (cM cPi : ℕ) (ops : List (ℕ × ℤ)) : ∀ cs : CState, CInv cs →
    (runC cM cPi cs ops).1.rs = runR cs.rs ops ∧ CInv (runC cM cPi cs ops).1 := by
  induction ops with
  | nil => intro cs h; exact ⟨rfl, h⟩
  | cons o ops ih =>
    intro cs h
    obtain ⟨e, h1⟩ := updateC_spec cM cPi cs o.1 o.2 h
    obtain ⟨e', h2⟩ := ih _ h1
    refine ⟨?_, h2⟩
    show (runC cM cPi (updateC cM cPi cs o.1 o.2).1 ops).1.rs = runR (updateR cs.rs o.1 o.2) ops
    rw [e', e]

theorem cInv_initC (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) : CInv (initC A₀ b) where
  inv := inv_init A₀ b hb
  tree := treeInv_initT A₀ b
  tt := initR_ttRel A₀ b
  pres := by
    intro o ho
    simp only [initC, initR, initT, init, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    simp
  hW := by
    simp only [initC, initR, initT, init, vals, List.filterMap_map]
    rw [show (id ∘ some : ℤ → Option ℤ) = some from rfl, List.filterMap_some]
  wkv := (initC_wk A₀ b).1
  wks := (initC_wk A₀ b).2
  bt := initC_bt A₀ b

/-- **Refinement.** The counted model computes exactly the states of the path-copying model
(hence of the probe-tree and spec models), for every sequence of assignments. -/
theorem runC_rs (cM cPi : ℕ) (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    (runC cM cPi (initC A₀ b) ops).1.rs = runR (initR A₀ b) ops :=
  (runC_spec cM cPi ops _ (cInv_initC A₀ b hb)).1

/-- **Correctness of the counted model.** Its answer, the size of the tails tree of `T_K`,
is the LIS after every sequence of assignments. -/
theorem algC_correct (cM cPi : ℕ) (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    reportC (runC cM cPi (initC A₀ b) ops).1 = lis (vals (applyOps (A₀.map some) ops)) := by
  obtain ⟨e, h⟩ := runC_spec cM cPi ops _ (cInv_initC A₀ b hb)
  rw [← algR_correct A₀ b hb ops, show initR A₀ b = (initC A₀ b).rs from rfl, ← e]
  unfold reportC reportR
  obtain ⟨hv, ht⟩ := h.tt.2 (numBlocks (runC cM cPi (initC A₀ b) ops).1.rs.ts.s)
  rw [size_eq_card hv, ht, h.inv.count]

end DynLIS
