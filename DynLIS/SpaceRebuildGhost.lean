import DynLIS.SpaceRebuild
import DynLIS.CorrectnessC

/-!
# Lemma G, proof machinery: the counted phase does not read the ghost fields

Not trusted, except that the statements `phaseV_eq_phaseC` and `phaseC_ghost_free` are
restated as top-level theorems in `SpaceRebuildCorrect.lean`.

Every function of `AlgorithmC.lean` that takes a `State` uses only its `b` and `arr`
(`*_congr` below), so `phaseV`, which runs them on a state with empty `tails`, `W`, `count`,
computes the non-ghost fields and the cost of `phaseC` on any state with the same non-ghost
fields.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Functions of a `State` that read only `b` and `arr` -/

theorem replayR_congr (s s' : State) (T T' : Ordnode ℤ) (x : ℕ) (new : Option ℤ)
    (hb : s.b = s'.b) (harr : s.arr = s'.arr) (hT : T = T') :
    (replayR s T x new).1.del = (replayR s' T' x new).1.del ∧
      (replayR s T x new).1.k₀ = (replayR s' T' x new).1.k₀ ∧
      (replayR s T x new).1.pair = (replayR s' T' x new).1.pair ∧
      (replayR s T x new).1.calls = (replayR s' T' x new).1.calls ∧
      (replayR s T x new).2 = (replayR s' T' x new).2 ∧
      (replayR s T x new).1.s.b = (replayR s' T' x new).1.s.b ∧
      (replayR s T x new).1.s.arr = (replayR s' T' x new).1.s.arr := by
  obtain ⟨b, arr, t, W, c⟩ := s
  obtain ⟨b', arr', t', W', c'⟩ := s'
  simp only at hb harr
  subst hb harr hT
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem waveFromC_congr (cM : ℕ) (s s' : State) (tt : List (Ordnode ℤ))
    (trees : List (Option PTree)) (wk : Ordnode ℤ) (lo vtop : ℤ) (del : Bool)
    (hb : s.b = s'.b) (harr : s.arr = s'.arr) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ),
      waveFromC cM s tt trees wk lo vtop del fuel k α β =
        waveFromC cM s' tt trees wk lo vtop del fuel k α β := by
  obtain ⟨b, arr, t, W, c⟩ := s
  obtain ⟨b', arr', t', W', c'⟩ := s'
  simp only at hb harr
  subst hb harr
  intro fuel
  induction fuel with
  | zero => intro k α β; rfl
  | succ n ih =>
    intro k α β
    simp only [waveFromC, ih]
    rfl

theorem waveC_congr (cM : ℕ) (cs cs' : CState) (r r' : Replayed)
    (htt : cs.rs.tt = cs'.rs.tt) (htr : cs.rs.ts.trees = cs'.rs.ts.trees) (hwk : cs.wk = cs'.wk)
    (hb : r.s.b = r'.s.b) (harr : r.s.arr = r'.s.arr) (hdel : r.del = r'.del)
    (hk : r.k₀ = r'.k₀) (hpair : r.pair = r'.pair) :
    waveC cM cs r = waveC cM cs' r' := by
  unfold waveC
  rw [hpair]
  cases r'.pair with
  | none => rfl
  | some ab =>
    obtain ⟨α, β⟩ := ab
    simp only
    rw [waveFromC_congr cM r.s r'.s _ _ _ _ _ _ hb harr, htt, htr, hwk, hdel, hk, harr,
      show numBlocks r.s = numBlocks r'.s by unfold numBlocks; rw [hb, harr]]

theorem addRecC_congr (cM : ℕ) (s s' : State) (bt : List (Ordnode ℤ)) (del : Bool)
    (hb : s.b = s'.b) (harr : s.arr = s'.arr) : addRecC cM s bt del = addRecC cM s' bt del := by
  obtain ⟨b, arr, t, W, c⟩ := s
  obtain ⟨b', arr', t', W', c'⟩ := s'
  simp only at hb harr
  subst hb harr
  rfl

theorem buildTreeC_congr (cM : ℕ) (s s' : State) (tt : List (Ordnode ℤ)) (k : ℕ)
    (hb : s.b = s'.b) (harr : s.arr = s'.arr) : buildTreeC cM s tt k = buildTreeC cM s' tt k := by
  obtain ⟨b, arr, t, W, c⟩ := s
  obtain ⟨b', arr', t', W', c'⟩ := s'
  simp only at hb harr
  subst hb harr
  rfl

theorem prefixQ_congr (rs rs' : RState) (r : ℕ) (hb : rs.ts.s.b = rs'.ts.s.b)
    (harr : rs.ts.s.arr = rs'.ts.s.arr) (htt : rs.tt = rs'.tt) : prefixQ rs r = prefixQ rs' r := by
  obtain ⟨⟨⟨b, arr, t, W, c⟩, trees⟩, tt⟩ := rs
  obtain ⟨⟨⟨b', arr', t', W', c'⟩, trees'⟩, tt'⟩ := rs'
  simp only at hb harr htt
  subst hb harr htt
  rfl

/-! ### The two forms of step 3's fold on the tails trees -/

theorem foldl_ttStepC_gStep (del : Bool) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)) (c d : ℕ),
      recs.foldl (ttStepC del) (tt, c + d) =
        ((recs.foldl (gStep del) (tt, c)).1,
          (recs.foldl (gStep del) (tt, c)).2 + d + recs.length) := by
  intro recs
  induction recs with
  | nil => intro tt c d; rfl
  | cons r rest ih =>
    intro tt c d
    rw [List.foldl_cons, List.foldl_cons]
    have e1 : ttStepC del (tt, c + d) r =
        (tt.set r.1 (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).1,
          (c + (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).2) + (d + 1)) := by
      simp only [ttStepC]
      congr 1
      omega
    have e2 : gStep del (tt, c) r =
        (tt.set r.1 (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).1,
          c + (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).2) := rfl
    rw [e1, e2, ih, List.length_cons]
    congr 1
    omega

/-! ### `phaseV` is `phaseC` outside the ghost fields -/

/-- **The phase on the versions is the counted phase.** If `v` carries the non-ghost fields of
`cs` (whatever `cs` has in `tails`, `W`, `count`), then after a phase `phaseV`'s state carries
the non-ghost fields of `phaseC`'s, and the two costs are equal. -/
theorem phaseV_eq_phaseC (cM cPi : ℕ) (v : VState) (cs : CState) (h : Carries v cs) (x : ℕ)
    (new : Option ℤ) :
    Carries (phaseV cM cPi v x new).1 (phaseC cM cPi cs x new).1 ∧
      (phaseV cM cPi v x new).2 = (phaseC cM cPi cs x new).2 := by
  have hcb : (coreS v).b = cs.rs.ts.s.b := h.b
  have hca : (coreS v).arr = cs.rs.ts.s.arr := h.arr
  have hT : v.vers.getD (x / (coreS v).b) Ordnode.nil =
      cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil := by rw [h.vers, hcb]
  -- step 1
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := replayR_congr (coreS v) cs.rs.ts.s _ _ x new hcb hca hT
  set rr' := replayR (coreS v) (v.vers.getD (x / (coreS v).b) Ordnode.nil) x new with hrr'
  set rr := replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new with hrr
  -- step 2
  have hw : waveC cM (coreC v) rr'.1 = waveC cM cs rr.1 :=
    waveC_congr cM (coreC v) cs rr'.1 rr.1 h.vers h.trees h.wk r6 r7 r1 r2 r3
  set w := waveC cM cs rr.1 with hwdef
  set p := apply { s := rr.1.s, del := rr.1.del, recs := w.1, calls := rr.1.calls } with hp
  have hpb : rr'.1.s.b = p.1.b := r6
  have hpa : rr'.1.s.arr = p.1.arr := r7
  -- step 3
  have hq : w.1.foldl (addRecC cM rr'.1.s v.bt rr'.1.del) (v.trees, 0) =
      w.1.foldl (addRecC cM p.1 cs.bt rr.1.del) (cs.rs.ts.trees, 0) := by
    rw [addRecC_congr cM rr'.1.s p.1 _ _ hpb hpa, h.bt, h.trees, r1]
  have ht := foldl_ttStepC_gStep rr.1.del w.1 cs.rs.tt 0 0
  have hg : w.1.foldl (gStep rr'.1.del) (v.vers, 0) = w.1.foldl (gStep rr.1.del) (cs.rs.tt, 0) := by
    rw [h.vers, r1]
  have hnb : ∀ TT, buildTreeC cM rr'.1.s TT rr'.1.k₀ = buildTreeC cM p.1 TT rr.1.k₀ := fun TT => by
    rw [buildTreeC_congr cM rr'.1.s p.1 _ _ hpb hpa, r2]
  refine ⟨⟨h.b, r7, ?_, ?_, h.wk, ?_⟩, ?_⟩
  · change (((waveC cM (coreC v) rr'.1).1.foldl (addRecC cM rr'.1.s v.bt rr'.1.del)
        (v.trees, 0)).1.set rr'.1.k₀ (buildTreeC cM rr'.1.s
          ((waveC cM (coreC v) rr'.1).1.foldl (gStep rr'.1.del) (v.vers, 0)).1 rr'.1.k₀).1.1) =
      ((w.1.foldl (addRecC cM p.1 cs.bt rr.1.del) (cs.rs.ts.trees, 0)).1.set rr.1.k₀
        (buildTreeC cM p.1 (w.1.foldl (ttStepC rr.1.del) (cs.rs.tt, 0)).1 rr.1.k₀).1.1)
    rw [hw, hq, hg, hnb, ht, r2]
  · change ((waveC cM (coreC v) rr'.1).1.foldl (gStep rr'.1.del) (v.vers, 0)).1 =
      (w.1.foldl (ttStepC rr.1.del) (cs.rs.tt, 0)).1
    rw [hw, hg, ht]
  · change v.bt.set rr'.1.k₀ (buildTreeC cM rr'.1.s
        ((waveC cM (coreC v) rr'.1).1.foldl (gStep rr'.1.del) (v.vers, 0)).1 rr'.1.k₀).1.2 =
      cs.bt.set rr.1.k₀
        (buildTreeC cM p.1 (w.1.foldl (ttStepC rr.1.del) (cs.rs.tt, 0)).1 rr.1.k₀).1.2
    rw [hw, hg, hnb, ht, r2, h.bt]
  · change rr'.2.1 + rr'.2.2 + cancelCost (coreS v).b + (waveC cM (coreC v) rr'.1).2 +
        ((waveC cM (coreC v) rr'.1).1.foldl (addRecC cM rr'.1.s v.bt rr'.1.del) (v.trees, 0)).2 +
        (((waveC cM (coreC v) rr'.1).1.foldl (gStep rr'.1.del) (v.vers, 0)).2 +
          (waveC cM (coreC v) rr'.1).1.length) +
        (buildTreeC cM rr'.1.s
          ((waveC cM (coreC v) rr'.1).1.foldl (gStep rr'.1.del) (v.vers, 0)).1 rr'.1.k₀).2 + cPi =
      rr.2.1 + rr.2.2 + cancelCost cs.rs.ts.s.b + w.2 +
        (w.1.foldl (addRecC cM p.1 cs.bt rr.1.del) (cs.rs.ts.trees, 0)).2 +
        (w.1.foldl (ttStepC rr.1.del) (cs.rs.tt, 0)).2 +
        (buildTreeC cM p.1 (w.1.foldl (ttStepC rr.1.del) (cs.rs.tt, 0)).1 rr.1.k₀).2 + cPi
    rw [hw, hq, hg, hnb, ht, r5, hcb]
    simp only [Nat.add_zero]

/-- What a phase does to the counters, in terms of the counted model's wave. -/
theorem phaseV_counters (cM cPi : ℕ) (v : VState) (cs : CState) (h : Carries v cs) (x : ℕ)
    (new : Option ℤ) :
    (phaseV cM cPi v x new).1.alloc = v.alloc + 3 *
        ((waveC cM cs (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil)
          x new).1).1.foldl
          (gStep (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new).1.del)
          (cs.rs.tt, 0)).2 ∧
      (phaseV cM cPi v x new).1.peak = max v.peak (phaseV cM cPi v x new).1.alloc ∧
      (phaseV cM cPi v x new).1.period = v.period ∧
      (phaseV cM cPi v x new).1.since = v.since ∧
      (phaseV cM cPi v x new).1.rework = v.rework := by
  have hcb : (coreS v).b = cs.rs.ts.s.b := h.b
  have hca : (coreS v).arr = cs.rs.ts.s.arr := h.arr
  have hT : v.vers.getD (x / (coreS v).b) Ordnode.nil =
      cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil := by rw [h.vers, hcb]
  obtain ⟨r1, r2, r3, -, -, r6, r7⟩ := replayR_congr (coreS v) cs.rs.ts.s _ _ x new hcb hca hT
  set rr' := replayR (coreS v) (v.vers.getD (x / (coreS v).b) Ordnode.nil) x new with hrr'
  set rr := replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new with hrr
  have hw : waveC cM (coreC v) rr'.1 = waveC cM cs rr.1 :=
    waveC_congr cM (coreC v) cs rr'.1 rr.1 h.vers h.trees h.wk r6 r7 r1 r2 r3
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change v.alloc + 3 * ((waveC cM (coreC v) rr'.1).1.foldl (gStep rr'.1.del) (v.vers, 0)).2 = _
  rw [hw, h.vers, r1]

/-- The carrier of the non-ghost fields of a counted state (counters zero). -/
def carrierOf (cs : CState) : VState :=
  ⟨cs.rs.ts.s.b, cs.rs.ts.s.arr, cs.rs.ts.trees, cs.rs.tt, cs.wk, cs.bt, 0, 0, 0, 0, 0⟩

/-- **The counted phase does not read `tails`, `W`, `count`**: on two states that agree
outside those fields it returns states that agree outside them, at the same cost. -/
theorem phaseC_ghost_free (cM cPi : ℕ) (cs cs' : CState) (h : SameCore cs cs') (x : ℕ)
    (new : Option ℤ) :
    SameCore (phaseC cM cPi cs x new).1 (phaseC cM cPi cs' x new).1 ∧
      (phaseC cM cPi cs x new).2 = (phaseC cM cPi cs' x new).2 := by
  obtain ⟨c1, e1⟩ := phaseV_eq_phaseC cM cPi (carrierOf cs) cs ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ x new
  obtain ⟨c2, e2⟩ := phaseV_eq_phaseC cM cPi (carrierOf cs) cs'
    ⟨h.b, h.arr, h.trees, h.tt, h.wk, h.bt⟩ x new
  exact ⟨⟨c1.b.symm.trans c2.b, c1.arr.symm.trans c2.arr, c1.trees.symm.trans c2.trees,
    c1.vers.symm.trans c2.vers, c1.wk.symm.trans c2.wk, c1.bt.symm.trans c2.bt⟩, e1.symm.trans e2⟩

end DynLIS
