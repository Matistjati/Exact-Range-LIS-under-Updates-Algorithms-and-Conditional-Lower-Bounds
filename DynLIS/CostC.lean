import DynLIS.CostStep
import DynLIS.CostProbe
import DynLIS.CostTree

/-!
# The per-phase cost bound (P19, C4)

PLAN.md §9. `phaseC_cost`: in every state satisfying the invariants of a phase, one counted
phase costs at most `phaseBound cM cPi N b`, an explicit expression in the array length `N`,
the block size `b`, the `M`-query cost `cM` and the `Π`-construction cost `cPi`.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Shapes from the invariants -/

theorem card_tails_le {s : State} (h : Inv s) (k : ℕ) :
    (s.tails.getD k ∅).card ≤ s.arr.length := by
  by_cases hk : k ≤ numBlocks s
  · rw [h.tails k hk, ← lis_eq_card_patience]
    refine (lis_le_length _).trans ?_
    unfold vals
    exact (List.length_filterMap_le _ _).trans (List.length_take_le' _ _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len]; omega)]
    simp

theorem hgt_le_of_size {t : Ordnode ℤ} (h : Valid t) {L : ℕ} (hL : size t ≤ L) :
    hgt t ≤ 3 * Nat.log 2 (L + 1) + 8 :=
  (hgt_le_log h).trans (by have := Nat.log_mono_right (b := 2) (show size t + 1 ≤ L + 1 by omega); omega)

theorem tt_size_le {s : State} (h : Inv s) {tt : List (Ordnode ℤ)} (htt : TTRel tt s.tails)
    (k : ℕ) : size (tt.getD k Ordnode.nil) ≤ s.arr.length := by
  rw [size_eq_card (htt.2 k).1, (htt.2 k).2]
  exact card_tails_le h k

theorem tt_hgt_le {s : State} (h : Inv s) {tt : List (Ordnode ℤ)} (htt : TTRel tt s.tails)
    (k : ℕ) : hgt (tt.getD k Ordnode.nil) ≤ 3 * Nat.log 2 (s.arr.length + 1) + 8 :=
  hgt_le_of_size (htt.2 k).1 (tt_size_le h htt k)

theorem trees_shape {ts : TState} (h : TreeInv ts) (k : ℕ) (t : PTree) (hk : 1 ≤ k)
    (ht : ts.trees.getD k none = some t) : t.Sorted ∧ t.height ≤ Nat.clog 2 ts.s.b := by
  by_cases hkK : k ≤ numBlocks ts.s
  · have hok := h.ok k hk hkK
    rw [ht] at hok
    exact ⟨hok.1, hok.2.2.2.trans (Nat.clog_mono_right 2 (blk_length_le ts.s k))⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len]; omega)] at ht
    cases ht

theorem bt_hgt_le {s : State} {bt : List (Ordnode ℤ)} (h : BTRel bt s) (k : ℕ) (hk1 : 1 ≤ k) :
    hgt (bt.getD k Ordnode.nil) ≤ 3 * Nat.log 2 (s.b + 1) + 8 := by
  by_cases hk : k ≤ numBlocks s
  · obtain ⟨hv, ht⟩ := h.2 k hk1 hk
    refine hgt_le_of_size hv ?_
    rw [size_eq_card hv, ht]
    exact (List.toFinset_card_le _).trans (blk_length_le s k)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.1]; omega)]
    simp [hgt]

theorem foldl_ttStepC_getD (del : Bool) (j : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)) (c : ℕ),
      (∀ r ∈ recs, r.1 ≠ j) →
      (recs.foldl (ttStepC del) (tt, c)).1.getD j Ordnode.nil = tt.getD j Ordnode.nil := by
  intro recs
  induction recs with
  | nil => intro tt c _; rfl
  | cons r rest ih =>
    intro tt c h
    rw [List.foldl_cons, ih _ _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (h r List.mem_cons_self)]

theorem length_waveT_recs (trees : List (Option PTree)) (r : Replayed) :
    (waveT trees r).recs.length ≤ numBlocks r.s + 1 := by
  unfold waveT
  rcases r.pair with _ | ⟨α, β⟩
  · simp
  · simp only [List.length_cons]
    have := length_waveFromT r.s trees r.del (numBlocks r.s) (r.k₀ + 1) α β
    omega

/-- The counted wave of a phase is the tree model's (the `hwave` step of `phaseC_rs`). -/
theorem waveC_phase (cM : ℕ) (cs : CState) (x : ℕ) (new : Option ℤ)
    (hinv : Inv cs.rs.ts.s) (htree : TreeInv cs.rs.ts)
    (htt : TTRel cs.rs.tt cs.rs.ts.s.tails)
    (hW : WKRel (cs.rs.ts.s.arr.length : ℤ) cs.wk cs.rs.ts.s.W) :
    (waveC cM cs (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new).1).1 =
      (waveT cs.rs.ts.trees
        (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new).1).recs := by
  set s := cs.rs.ts.s with hs
  set r := (replayR s (cs.rs.tt.getD (x / s.b) Ordnode.nil) x new).1 with hr
  have hb := hinv.hb
  have hrs : r.s = setArr s x new := rfl
  have hrk : r.k₀ = x / s.b + 1 := rfl
  have hK1 : numBlocks r.s = numBlocks s := numBlocks_setArr s x new
  have hblk1 : ∀ j, 1 ≤ j → j ≠ x / s.b + 1 → blk r.s j = blk s j :=
    fun j hj hne => blk_eq_of_set s r.s x new hb rfl rfl j hj hne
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

/-- The cost of one phase, as an explicit function of `N = |A|`, `b`, `cM`, `cPi`. -/
def phaseBound (cM cPi N b : ℕ) : ℕ :=
  2 * b + 2 * b * (3 * (3 * Nat.log 2 (N + b + 1) + 9)) +
  (2 * (3 * Nat.log 2 (N + 2) + 9) +
    (N + b - 1) / b * (2 * ((3 * Nat.log 2 (N + 2) + 9) *
      (predBound cM (Nat.clog 2 b) (3 * Nat.log 2 (N + 1) + 8) + 1)) +
      predBound cM (Nat.clog 2 b) (3 * Nat.log 2 (N + 1) + 8) + 1) + 2) +
  ((N + b - 1) / b + 1) * addBound cM (Nat.clog 2 b) (3 * Nat.log 2 (b + 1) + 8) +
  ((N + b - 1) / b + 1) * (2 * (3 * Nat.log 2 (N + 1) + 9) + 1) +
  buildBound cM b (3 * Nat.log 2 (N + 1) + 8) + cPi + cancelCost b

/-- **Cost of one phase.** In every state with the invariants of a phase (every reachable
state, and the state between the two phases of an update), one counted phase costs at most
`phaseBound cM cPi N b`. -/
theorem phaseC_cost (cM cPi : ℕ) (cs : CState) (x : ℕ) (new : Option ℤ)
    (hinv : Inv cs.rs.ts.s) (htree : TreeInv cs.rs.ts)
    (htt : TTRel cs.rs.tt cs.rs.ts.s.tails)
    (hW : WKRel (cs.rs.ts.s.arr.length : ℤ) cs.wk cs.rs.ts.s.W)
    (hws : size cs.wk ≤ cs.rs.ts.s.arr.length + 1) (hbt : BTRel cs.bt cs.rs.ts.s) :
    (phaseC cM cPi cs x new).2 ≤ phaseBound cM cPi cs.rs.ts.s.arr.length cs.rs.ts.s.b := by
  unfold phaseBound
  set s := cs.rs.ts.s with hs
  set N := s.arr.length with hN
  set T := cs.rs.tt.getD (x / s.b) Ordnode.nil with hT
  set r := (replayR s T x new).1 with hr
  have hb := hinv.hb
  have hrk : r.k₀ = x / s.b + 1 := rfl
  have hKr : numBlocks r.s = (N + s.b - 1) / s.b := by
    simp [numBlocks, hr, replayR, hN]
  set W := (waveC cM cs r).1 with hWdef
  set p := apply { s := r.s, del := r.del, recs := W, calls := r.calls } with hp
  have hcost : (phaseC cM cPi cs x new).2 =
      (replayR s T x new).2.1 + (replayR s T x new).2.2 + cancelCost s.b + (waveC cM cs r).2 +
        (W.foldl (addRecC cM p.1 cs.bt r.del) (cs.rs.ts.trees, 0)).2 +
        (W.foldl (ttStepC r.del) (cs.rs.tt, 0)).2 +
        (buildTreeC cM p.1 (W.foldl (ttStepC r.del) (cs.rs.tt, 0)).1 r.k₀).2 + cPi := rfl
  rw [hcost]
  -- shapes
  have hH : ∀ k t, 1 ≤ k → cs.rs.ts.trees.getD k none = some t →
      t.Sorted ∧ t.height ≤ Nat.clog 2 s.b := fun k t hk ht => trees_shape htree k t hk ht
  have hR : ∀ k, hgt (cs.rs.tt.getD k Ordnode.nil) ≤ 3 * Nat.log 2 (N + 1) + 8 :=
    fun k => tt_hgt_le hinv htt k
  have hHW : hgt cs.wk ≤ 3 * Nat.log 2 (N + 2) + 8 := hgt_le_of_size hW.2.1 hws
  -- step 1
  obtain ⟨-, hr1, hr2⟩ := phaseR_cost cs.rs x new (htt.2 _).1
  have e1 : (phaseR cs.rs x new).2.2.2.1 = (replayR s T x new).2.1 := rfl
  have e2 : (phaseR cs.rs x new).2.2.2.2 = (replayR s T x new).2.2 := rfl
  rw [e1] at hr1
  rw [e2] at hr2
  have hr1' : (replayR s T x new).2.1 ≤ 2 * s.b := hr1
  have hTs : size T ≤ N := tt_size_le hinv htt _
  have hlogT : Nat.log 2 (size T + s.b + 1) ≤ Nat.log 2 (N + s.b + 1) :=
    Nat.log_mono_right (by omega)
  have hr2' : (replayR s T x new).2.2 ≤ 2 * s.b * (3 * (3 * Nat.log 2 (N + s.b + 1) + 9)) :=
    hr2.trans (by gcongr)
  -- step 2
  have hw := waveC_cost cM cs r (Nat.clog 2 s.b) (3 * Nat.log 2 (N + 1) + 8) hH hR
  rw [hKr] at hw
  have hw' : (waveC cM cs r).2 ≤ 2 * (3 * Nat.log 2 (N + 2) + 9) +
      (N + s.b - 1) / s.b * (2 * ((3 * Nat.log 2 (N + 2) + 9) *
        (predBound cM (Nat.clog 2 s.b) (3 * Nat.log 2 (N + 1) + 8) + 1)) +
        predBound cM (Nat.clog 2 s.b) (3 * Nat.log 2 (N + 1) + 8) + 1) + 2 := by
    refine hw.trans ?_
    have : hgt cs.wk + 1 ≤ 3 * Nat.log 2 (N + 2) + 9 := by omega
    gcongr
  -- the records
  have hWe : W = (waveT cs.rs.ts.trees r).recs := waveC_phase cM cs x new hinv htree htt hW
  obtain ⟨hpw, hge⟩ := waveT_recs cs.rs.ts.trees r
  rw [← hWe] at hpw hge
  have hlen : W.length ≤ (N + s.b - 1) / s.b + 1 := by
    rw [hWe, ← hKr]
    exact length_waveT_recs _ _
  -- step 3
  have hq := foldl_addRecC_cost cM p.1 cs.bt r.del (Nat.clog 2 s.b) (3 * Nat.log 2 (s.b + 1) + 8)
    W cs.rs.ts.trees 0 hpw (fun c hc t ht => hH (c.1 + 1) t (by omega) ht)
    (fun c hc => bt_hgt_le hbt (c.1 + 1) (by omega))
  have htf := foldl_ttStepC_cost r.del N W cs.rs.tt 0 hpw
    (fun c _ => ⟨(htt.2 _).1, tt_size_le hinv htt _⟩)
  -- rebuild
  have hk0 : hgt ((W.foldl (ttStepC r.del) (cs.rs.tt, 0)).1.getD (r.k₀ - 1) Ordnode.nil) ≤
      3 * Nat.log 2 (N + 1) + 8 := by
    have hk1 : 1 ≤ r.k₀ := by rw [hrk]; exact Nat.le_add_left 1 _
    have hne : ∀ c ∈ W, c.1 ≠ r.k₀ - 1 := fun c hc => by have h1 := hge c hc; omega
    rw [foldl_ttStepC_getD r.del (r.k₀ - 1) W cs.rs.tt 0 hne]
    exact hR _
  have hnb := buildTreeC_cost cM p.1 (W.foldl (ttStepC r.del) (cs.rs.tt, 0)).1 r.k₀ s.b
    (3 * Nat.log 2 (N + 1) + 8) (blk_length_le p.1 r.k₀) hk0
  have hq' : (W.foldl (addRecC cM p.1 cs.bt r.del) (cs.rs.ts.trees, 0)).2 ≤
      ((N + s.b - 1) / s.b + 1) * addBound cM (Nat.clog 2 s.b) (3 * Nat.log 2 (s.b + 1) + 8) :=
    hq.trans (by rw [zero_add]; exact Nat.mul_le_mul_right _ hlen)
  have htf' : (W.foldl (ttStepC r.del) (cs.rs.tt, 0)).2 ≤
      ((N + s.b - 1) / s.b + 1) * (2 * (3 * Nat.log 2 (N + 1) + 9) + 1) :=
    htf.trans (by rw [zero_add]; exact Nat.mul_le_mul_right _ hlen)
  omega

/-! ### The premise of `cancelCost` -/

theorem rstep_ev_length (p : TRep) (z : ℤ) : (rstep p z).ev.length ≤ p.ev.length + 2 := by
  unfold rstep
  dsimp only
  split <;> simp

theorem foldl_rstep_ev_length (l : List ℤ) :
    ∀ p : TRep, (l.foldl rstep p).ev.length ≤ p.ev.length + 2 * l.length := by
  induction l with
  | nil => intro p; simp
  | cons z l ih =>
    intro p
    rw [List.foldl_cons]
    have h1 := ih (rstep p z)
    have h2 := rstep_ev_length p z
    simp only [List.length_cons]
    omega

/-- **The premise of `cancelCost`.** Step 1's two replays produce at most `4b` change events
(two replays of at most `b` steps, at most two events per step), which is what `cancelCost b`
pays to sort. -/
theorem replay_events_le (s : State) (T : Ordnode ℤ) (x : ℕ) (new : Option ℤ) :
    (treeReplay (blk s (x / s.b + 1)) T).ev.length +
      (treeReplay (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T).ev.length ≤
        4 * s.b := by
  have h1 := foldl_rstep_ev_length (blk s (x / s.b + 1)) ⟨T, [], 0, 0⟩
  have h2 := foldl_rstep_ev_length (blk { s with arr := s.arr.set x new } (x / s.b + 1)) ⟨T, [], 0, 0⟩
  have l1 := blk_length_le s (x / s.b + 1)
  have l2 := blk_length_le { s with arr := s.arr.set x new } (x / s.b + 1)
  simp only [List.length_nil] at h1 h2 l2
  unfold treeReplay
  omega

/-! ### Updates and runs -/

theorem card_keysOf_le (arr : Arr) : (keysOf arr).card ≤ arr.length := by
  unfold keysOf
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i ∈ Finset.range arr.length, (match arr.getD i none with
        | some v => ({v * (arr.length : ℤ) + i} : Finset ℤ)
        | none => ∅).card
      ≤ ∑ _i ∈ Finset.range arr.length, 1 := by
        apply Finset.sum_le_sum
        intro i _
        split <;> simp
    _ = arr.length := by simp

/-- The cost of one update: two phases and two key-tree operations. -/
def updateBound (cM cPi N b : ℕ) : ℕ :=
  (3 * Nat.log 2 (N + 1) + 9) + 2 * phaseBound cM cPi N b + (3 * Nat.log 2 (N + 2) + 9)

/-- **Cost of one update**, in every state with the invariant. -/
theorem updateC_cost (cM cPi : ℕ) (cs : CState) (x : ℕ) (y : ℤ) (h : CInv cs) :
    (updateC cM cPi cs x y).2 ≤ updateBound cM cPi cs.rs.ts.s.arr.length cs.rs.ts.s.b := by
  by_cases hx : x < cs.rs.ts.s.arr.length
  swap
  · have e1 : updateC cM cPi cs x y = (cs, 1) := by simp [updateC, hx]
    rw [e1, updateBound]
    omega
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
  set N := s.arr.length with hN
  set key := y * (N : ℤ) + x with hkey
  set wk1 := Ordnode.insert key cs.wk with hwk1
  set s0 : State := { s with W := insert y s.W } with hs0
  set ts0 : TState := { cs.rs.ts with s := s0 } with hts0
  set rs0 : RState := { cs.rs with ts := ts0 } with hrs0
  set cs1 : CState := { cs with rs := rs0, wk := (insertC key cs.wk).1 } with hcs1
  have hcs1wk : cs1.wk = wk1 := insertC_fst key cs.wk
  have hinv0 : Inv s0 := inv_insertW hinv y
  have htree0 : TreeInv ts0 := ⟨htree.len, htree.ok⟩
  have hkd : key / (N : ℤ) = y := key_div _ y x hx
  have hW0 : WKRel (s0.arr.length : ℤ) cs1.wk s0.W := by
    refine ⟨by simp [hs0]; omega, ?_, ?_⟩
    · rw [hcs1wk]
      exact insert.valid _ h.wkv
    · rw [hcs1wk, tset_insert h.wkv, Finset.image_insert, h.wks]
      change insert (key / (N : ℤ)) ((keysOf s.arr).image (· / (N : ℤ))) = insert y s.W
      rw [hkd, image_keysOf, h.hW]
  have hsz0 : size cs.wk ≤ N := by
    rw [size_eq_card h.wkv, h.wks]
    exact card_keysOf_le _
  have hsz1 : size wk1 ≤ N + 1 := by
    rw [size_eq_card (insert.valid _ h.wkv), tset_insert h.wkv]
    have := Finset.card_insert_le key (tset cs.wk)
    rw [← size_eq_card h.wkv] at this
    omega
  -- phase (i)
  have hc1 := phaseC_cost cM cPi cs1 x none hinv0 htree0 htt hW0 (by rw [hcs1wk]; exact hsz1) h.bt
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
  set c1 := (phaseC cM cPi cs1 x none).1 with hc1def
  set rs1 := (phaseR rs0 x none).1 with hrs1
  have htt1 : TTRel rs1.tt rs1.ts.s.tails := phaseR_ttRel rs0 x none htt
  have hs1 : rs1.ts.s = (phase s0 x none).1 := by rw [eR1, e1s]
  have hinv1' : Inv rs1.ts.s := hs1 ▸ hinv1
  have htree1' : TreeInv rs1.ts := eR1 ▸ htree1
  have hlen1 : rs1.ts.s.arr.length = N := by rw [hs1, harr1, List.length_set]
  have hb1 : rs1.ts.s.b = s.b := by rw [hs1]; rfl
  have hW1' : WKRel (rs1.ts.s.arr.length : ℤ) c1.wk rs1.ts.s.W := by
    rw [hwkc1, hs1, harr1, hW1, List.length_set]
    exact hW0
  -- phase (ii)
  have hc2 := phaseC_cost cM cPi c1 x (some y) (by rw [e1]; exact hinv1')
    (by rw [e1]; exact htree1') (by rw [e1]; exact htt1) (by rw [e1]; exact hW1')
    (by rw [e1, hlen1, hwkc1, hcs1wk]; exact hsz1) (by rw [e1]; exact hbt1)
  rw [e1, hlen1, hb1] at hc2
  have hc1' : (phaseC cM cPi cs1 x none).2 ≤ phaseBound cM cPi N s.b := hc1
  -- the key-tree operations
  have hi := insertC_cost key cs.wk
  have hhw0 : hgt cs.wk ≤ 3 * Nat.log 2 (N + 1) + 8 := hgt_le_of_size h.wkv hsz0
  have hwk2 : (phaseC cM cPi c1 x (some y)).1.wk = wk1 := by
    obtain ⟨-, hw2, -⟩ := phaseC_rs cM cPi c1 x (some y) (by rw [e1]; exact hinv1')
      (by rw [e1]; exact htree1') (by rw [e1]; exact hx.trans_eq hlen1.symm)
      (by rw [e1]; exact htt1) (by rw [e1]; exact hW1') (by rw [e1]; exact hbt1)
    rw [hw2, hwkc1, hcs1wk]
  have hhw1 : hgt wk1 ≤ 3 * Nat.log 2 (N + 2) + 8 :=
    hgt_le_of_size (insert.valid _ h.wkv) (by omega)
  have hcost : (updateC cM cPi cs x y).2 = (insertC key cs.wk).2 + (phaseC cM cPi cs1 x none).2 +
      (phaseC cM cPi c1 x (some y)).2 +
      (if y0 = y then ((phaseC cM cPi c1 x (some y)).1.wk, 1)
        else eraseC (y0 * (N : ℤ) + x) (phaseC cM cPi c1 x (some y)).1.wk).2 := by
    have hz' : List.getD cs.rs.ts.s.arr x none = some y0 := hz
    unfold updateC
    rw [ite_eq_left hx]
    simp only [hz']
    split_ifs <;> rfl
  rw [hcost, updateBound]
  have he : (if y0 = y then ((phaseC cM cPi c1 x (some y)).1.wk, 1)
      else eraseC (y0 * (N : ℤ) + x) (phaseC cM cPi c1 x (some y)).1.wk).2 ≤
      3 * Nat.log 2 (N + 2) + 9 := by
    split_ifs
    · simp only; omega
    · have := eraseC_cost (y0 * (N : ℤ) + x) (phaseC cM cPi c1 x (some y)).1.wk
      rw [hwk2] at this ⊢
      omega
  omega

/-- **Cost of every update of every run** from the initial state: at most
`updateBound cM cPi N b`, `N = |A₀|`. -/
theorem runC_cost (cM cPi : ℕ) (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    ∀ c ∈ (runC cM cPi (initC A₀ b) ops).2, c ≤ updateBound cM cPi A₀.length b := by
  suffices H : ∀ (ops : List (ℕ × ℤ)) (cs : CState), CInv cs →
      cs.rs.ts.s.arr.length = A₀.length → cs.rs.ts.s.b = b →
      ∀ c ∈ (runC cM cPi cs ops).2, c ≤ updateBound cM cPi A₀.length b from
    H ops _ (cInv_initC A₀ b hb) (by simp [initC, initR, initT, init]) rfl
  intro ops
  induction ops with
  | nil => intro cs _ _ _ c hc; simp [runC] at hc
  | cons o ops ih =>
    intro cs h hlen hbb c hc
    simp only [runC, List.mem_cons] at hc
    obtain ⟨e, h1⟩ := updateC_spec cM cPi cs o.1 o.2 h
    rcases hc with rfl | hc
    · have := updateC_cost cM cPi cs o.1 o.2 h
      rwa [hlen, hbb] at this
    · refine ih _ h1 ?_ ?_ c hc
      · rw [e]
        have := (updateR_spec cs.rs o.1 o.2 h.inv h.tree h.tt h.pres)
        rw [this, (updateT_spec cs.rs.ts o.1 o.2 h.inv h.tree h.pres).1,
          (update_spec cs.rs.ts.s o.1 o.2 h.inv h.pres).2.1, assign, List.length_set, hlen]
      · rw [e]
        have := (updateR_spec cs.rs o.1 o.2 h.inv h.tree h.tt h.pres)
        rw [this, (updateT_spec cs.rs.ts o.1 o.2 h.inv h.tree h.pres).1]
        unfold update
        split_ifs <;> exact hbb

end DynLIS
