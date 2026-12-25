import DynLIS.SpaceRebuildAssign

/-!
# Proof machinery for Lemma G (part 4): preprocessing, rebuilds and runs

Not trusted. `ok_initV`: preprocessing establishes `VOK` against the ghost state of `initO`.
`vok_update`: an assignment with its possible rebuild keeps `VOK` (every period) and costs at
most `updateBound`. `VInv` adds the counters' bounds (period ≥ 1).
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Preprocessing -/

theorem initWk_fold (a : Arr) : ∀ (l : List ℕ) (t : Ordnode ℤ), Valid t →
    Valid (l.foldl (fun t i => match a.getD i none with
      | some z => Ordnode.insert (z * (a.length : ℤ) + (i : ℤ)) t
      | none => t) t) ∧
    ∀ k, k ∈ tset (l.foldl (fun t i => match a.getD i none with
      | some z => Ordnode.insert (z * (a.length : ℤ) + (i : ℤ)) t
      | none => t) t) ↔
      k ∈ tset t ∨ ∃ i ∈ l, ∃ z, a.getD i none = some z ∧ k = z * (a.length : ℤ) + (i : ℤ) := by
  intro l
  induction l with
  | nil => intro t ht; exact ⟨ht, fun k => by simp⟩
  | cons i l ih =>
    intro t ht
    rw [List.foldl_cons]
    cases hz : a.getD i none with
    | none =>
      obtain ⟨h1, h2⟩ := ih t ht
      refine ⟨h1, fun k => ?_⟩
      rw [h2]
      constructor
      · rintro (h | ⟨j, hj, z, hjz, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, z, hjz, rfl⟩
      · rintro (h | ⟨j, hj, z, hjz, rfl⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hj with rfl | hj
          · rw [hz] at hjz; cases hjz
          · exact Or.inr ⟨j, hj, z, hjz, rfl⟩
    | some z =>
      obtain ⟨h1, h2⟩ := ih _ (insert.valid (z * (a.length : ℤ) + (i : ℤ)) ht)
      refine ⟨h1, fun k => ?_⟩
      rw [h2, tset_insert ht, Finset.mem_insert]
      constructor
      · rintro ((rfl | h) | ⟨j, hj, z', hjz, rfl⟩)
        · exact Or.inr ⟨i, List.mem_cons_self, z, hz, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, z', hjz, rfl⟩
      · rintro (h | ⟨j, hj, z', hjz, rfl⟩)
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.1 hj with rfl | hj
          · rw [hz] at hjz
            cases hjz
            exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨j, hj, z', hjz, rfl⟩

theorem initV_wk (a : Arr) (b R : ℕ) :
    Valid (initV a b R).wk ∧ tset (initV a b R).wk = keysOf a := by
  obtain ⟨h1, h2⟩ := initWk_fold a (List.range a.length) Ordnode.nil valid_nil
  refine ⟨h1, ?_⟩
  ext k
  refine (h2 k).trans ?_
  rw [mem_keysOf_iff]
  simp only [tset_nil, Finset.notMem_empty, false_or, List.mem_range]

theorem ok_initV (a : Arr) (b R : ℕ) (hb : 0 < b) : VOK (initV a b R) (initO a b).ts := by
  have hinv : Inv (initSO a b) := inv_initSO a b hb
  have hbv : buildVersions ⟨b, a, [], ∅, 0⟩ = buildVersions (initSO a b) :=
    buildVersions_congr _ _ rfl rfl
  have htt : TTRel (buildVersions (initSO a b)).roots (initSO a b).tails :=
    ttRel_buildVersions hinv
  have hbc : ∀ k, buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k =
      buildTreeC 0 (initSO a b) (buildVersions (initSO a b)).roots k := fun k => by
    rw [hbv]; exact buildTreeC_congr 0 _ _ _ k rfl rfl
  have hfst := fun k => buildTreeC_fst 0 (initSO a b) (buildVersions (initSO a b)).roots k
    (htt.2 (k - 1)).1 (htt.2 (k - 1)).2
  refine ⟨⟨rfl, rfl, ?_, hinv, (ok_initO a b hb).tree, ?_⟩, ?_, (initV_wk a b R).1,
    (initV_wk a b R).2, rfl⟩
  · change (List.range (numBlocks (initSO a b) + 1)).map
        (fun k => if k = 0 then none else
          (buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.1) =
      (List.range (numBlocks (initSO a b) + 1)).map
        (fun k => if k = 0 then none else buildTree (initSO a b) k)
    refine List.map_congr_left fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk, hbc, (hfst k).1]
  · change TTRel (buildVersions ⟨b, a, [], ∅, 0⟩).roots (initSO a b).tails
    rw [hbv]
    exact htt
  · refine ⟨by simp [initV, initO, initSO, numBlocks], fun j _ hj => ?_⟩
    change Valid (((List.range (numBlocks (initSO a b) + 1)).map (fun k =>
        (buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.2)).getD j
          Ordnode.nil) ∧
      tset (((List.range (numBlocks (initSO a b) + 1)).map (fun k =>
        (buildTreeC 0 ⟨b, a, [], ∅, 0⟩ (buildVersions ⟨b, a, [], ∅, 0⟩).roots k).1.2)).getD j
          Ordnode.nil) = (blk (initSO a b) j).toFinset
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show j < numBlocks (initSO a b) + 1 from Nat.lt_succ_of_le hj)]
    simp only [Option.map_some, Option.getD_some]
    rw [hbc]
    exact (hfst j).2

/-! ### Rebuild and the period check -/

theorem updateV_eq (cM cPi : ℕ) (v : VState) (x : ℕ) (y : Option ℤ) :
    updateV cM cPi v x y =
      (if (stepV cM cPi v x y).1.period ≤ (stepV cM cPi v x y).1.since + 1 then
          rebuildV { (stepV cM cPi v x y).1 with since := (stepV cM cPi v x y).1.since + 1 }
        else { (stepV cM cPi v x y).1 with since := (stepV cM cPi v x y).1.since + 1 },
        (stepV cM cPi v x y).2) := rfl

theorem vok_since {v : VState} {ts : TState} (h : VOK v ts) (k : ℕ) :
    VOK { v with since := k } ts :=
  ⟨⟨h.q.b, h.q.arr, h.q.trees, h.q.inv, h.q.tree, h.q.tt⟩, h.bt, h.wkv, h.wks, h.hW⟩

theorem buildVersions_core {v : VState} {ts : TState} (h : VOK v ts) :
    buildVersions (coreS v) = buildVersions ts.s :=
  buildVersions_congr _ _ h.q.b h.q.arr

theorem vok_rebuild {v : VState} {ts : TState} (h : VOK v ts) : VOK (rebuildV v) ts := by
  refine ⟨⟨h.q.b, h.q.arr, h.q.trees, h.q.inv, h.q.tree, ?_⟩, h.bt, h.wkv, h.wks, h.hW⟩
  change TTRel (buildVersions (coreS v)).roots ts.s.tails
  rw [buildVersions_core h]
  exact ttRel_buildVersions h.q.inv

/-- An assignment with its possible rebuild: correctness and cost, for every period. -/
theorem vok_update (cM cPi : ℕ) {v : VState} {ts : TState} (h : VOK v ts) (x : ℕ)
    (y : Option ℤ) :
    VOK (updateV cM cPi v x y).1 (updateTO ts x y) ∧
      (updateTO ts x y).s.arr = ts.s.arr.set x y ∧
      (updateV cM cPi v x y).2 ≤ updateBound cM cPi ts.s.arr.length ts.s.b := by
  obtain ⟨hok, harr, -, hc⟩ := stepV_spec cM cPi v ts x y h
  rw [updateV_eq]
  refine ⟨?_, harr, hc⟩
  simp only
  split_ifs
  · exact vok_rebuild (vok_since hok _)
  · exact vok_since hok _

/-- The ghost run. -/
def runTO (ts : TState) (ops : List (ℕ × Option ℤ)) : TState :=
  ops.foldl (fun ts o => updateTO ts o.1 o.2) ts

theorem runO_ts (ops : List (ℕ × Option ℤ)) : ∀ rs : RState, OKState rs →
    (runO rs ops).ts = runTO rs.ts ops := by
  induction ops with
  | nil => intro rs _; rfl
  | cons o ops ih =>
    intro rs h
    change (runO (updateO rs o.1 o.2) ops).ts = runTO (updateTO rs.ts o.1 o.2) ops
    rw [ih _ (updateO_spec rs o.1 o.2 h).1, updateO_ts h]

theorem updateTO_b {v : VState} {ts : TState} (h : VOK v ts) (x : ℕ) (y : Option ℤ) :
    (updateTO ts x y).s.b = ts.s.b := by
  unfold updateTO
  split_ifs with hx
  · obtain ⟨hm, -, -⟩ := phase1V_spec 0 0 v ts x y h hx
    obtain ⟨hok, -, -, -⟩ := phase2V_spec 0 0 _ _ ts.s.arr x y hm hx
    have h1 : (phase2V 0 0 (phase1V 0 0 v x y).1 x (ts.s.arr.getD x none) y).1.b = v.b := by
      unfold phase2V
      split_ifs <;> exact phase1V_b 0 0 v x y
    rw [← hok.q.b, h1, h.q.b]
  · rfl

theorem vok_run (cM cPi : ℕ) (ops : List (ℕ × Option ℤ)) :
    ∀ {v : VState} {ts : TState}, VOK v ts →
      VOK (runV cM cPi v ops).1 (runTO ts ops) ∧
        (runTO ts ops).s.arr = applyOpsO ts.s.arr ops ∧
        ∀ c ∈ (runV cM cPi v ops).2, c ≤ updateBound cM cPi ts.s.arr.length ts.s.b := by
  induction ops with
  | nil => intro v ts h; exact ⟨h, rfl, fun c hc => by simp [runV] at hc⟩
  | cons o ops ih =>
    intro v ts h
    obtain ⟨h1, harr, hc⟩ := vok_update cM cPi h o.1 o.2
    obtain ⟨h2, harr2, hcs⟩ := ih h1
    have hb := updateTO_b h o.1 o.2
    have hl : (updateTO ts o.1 o.2).s.arr.length = ts.s.arr.length := by
      rw [harr, List.length_set]
    rw [hl, hb] at hcs
    refine ⟨h2, ?_, fun c hcm => ?_⟩
    · change (runTO (updateTO ts o.1 o.2) ops).s.arr = applyOpsO (ts.s.arr.set o.1 o.2) ops
      rw [harr2, harr]
    · change c ∈ (updateV cM cPi v o.1 o.2).2 :: (runV cM cPi (updateV cM cPi v o.1 o.2).1 ops).2
        at hcm
      rcases List.mem_cons.1 hcm with rfl | hcm
      · exact hc
      · exact hcs c hcm

/-! ### The counters -/

theorem allocBound_eq (N b R : ℕ) :
    allocBound N b R = 3 * passBound N b + R * (2 * perPhase N ((N + b - 1) / b)) := by
  unfold allocBound passBound perPhase
  ring

/-- The counters of `v` after `m` assignments with period `R`, for array length `N` and block
size `b`. -/
structure VCount (N b R : ℕ) (v : VState) (m : ℕ) : Prop where
  period : v.period = R
  since : v.since = m % R
  alloc : v.alloc ≤ 3 * passBound N b + v.since * (2 * perPhase N ((N + b - 1) / b))
  ap : v.alloc ≤ v.peak
  peak : v.peak ≤ allocBound N b R
  rework : v.rework ≤ m / R * (passBound N b + scanBound N b)

theorem succ_mod_div {m R : ℕ} (hR : 0 < R) :
    (m % R + 1 = R → (m + 1) % R = 0 ∧ (m + 1) / R = m / R + 1) ∧
      (m % R + 1 < R → (m + 1) % R = m % R + 1 ∧ m / R ≤ (m + 1) / R) := by
  have hdm := Nat.div_add_mod m R
  constructor
  · intro h
    have e : m + 1 = R * (m / R + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e]
    exact ⟨Nat.mul_mod_right _ _, Nat.mul_div_cancel_left _ hR⟩
  · intro h
    refine ⟨?_, Nat.div_le_div_right (Nat.le_succ m)⟩
    have e : m + 1 = R * (m / R) + (m % R + 1) := by omega
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem vCount_init (a : Arr) (b R : ℕ) : VCount a.length b R (initV a b R) 0 := by
  have hv := (buildVersions_ok (⟨b, a, [], ∅, 0⟩ : State)).2.2.1
  have hv' : (buildVersions (⟨b, a, [], ∅, 0⟩ : State)).work ≤ passBound a.length b := hv
  refine ⟨rfl, (Nat.zero_mod R).symm, ?_, le_rfl, ?_, Nat.zero_le _⟩
  · change 3 * (buildVersions (⟨b, a, [], ∅, 0⟩ : State)).work ≤ _
    omega
  · change 3 * (buildVersions (⟨b, a, [], ∅, 0⟩ : State)).work ≤ _
    rw [allocBound_eq]
    omega

theorem vCount_update (cM cPi : ℕ) {N b R : ℕ} (hR : 0 < R) {v : VState} {ts : TState} {m : ℕ}
    (hok : VOK v ts) (hlen : ts.s.arr.length = N) (hbb : ts.s.b = b) (h : VCount N b R v m)
    (x : ℕ) (y : Option ℤ) : VCount N b R (updateV cM cPi v x y).1 (m + 1) := by
  obtain ⟨hok', harr, hst, -⟩ := stepV_spec cM cPi v ts x y hok
  have hK : numBlocks ts.s = (N + b - 1) / b := by unfold numBlocks; rw [hlen, hbb]
  rw [hlen, hK] at hst
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * perPhase N ((N + b - 1) / b) := ⟨_, rfl⟩
  rw [← hc] at hst
  have hga : v.alloc ≤ 3 * passBound N b + m % R * c := by
    have h2 := h.alloc
    rwa [h.since, ← hc] at h2
  have hab : allocBound N b R = 3 * passBound N b + R * c := by rw [allocBound_eq, hc]
  have hmodlt : m % R < R := Nat.mod_lt m hR
  have hsince : (stepV cM cPi v x y).1.since = m % R := hst.since.trans h.since
  have hperiod : (stepV cM cPi v x y).1.period = R := hst.period.trans h.period
  have hmul : (m % R + 1) * c ≤ R * c := Nat.mul_le_mul_right _ (by omega)
  have halloc : (stepV cM cPi v x y).1.alloc ≤ 3 * passBound N b + (m % R + 1) * c := by
    have h1 := hst.alloc_le
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpeak : (stepV cM cPi v x y).1.peak ≤ allocBound N b R := by
    have h1 := hst.peak_le
    have h3 := h.peak
    rw [hab] at h3 ⊢
    rw [Nat.add_mul, Nat.one_mul] at hmul
    simp only [le_max_iff] at h1
    omega
  have hap := hst.alloc_peak h.ap
  have hrw : (stepV cM cPi v x y).1.rework ≤ m / R * (passBound N b + scanBound N b) :=
    hst.rework ▸ h.rework
  obtain ⟨hm1, hm2⟩ := succ_mod_div (m := m) hR
  rw [updateV_eq]
  simp only
  split_ifs with hreb
  · rw [hperiod, hsince] at hreb
    obtain ⟨e1, e2⟩ := hm1 (by omega)
    obtain ⟨-, -, hw, hs⟩ := buildVersions_ok (updateTO ts x y).s
    have hl' : (updateTO ts x y).s.arr.length = N := by rw [harr, List.length_set, hlen]
    have hb' : (updateTO ts x y).s.b = b := by rw [updateTO_b hok, hbb]
    rw [hl', hb', ← buildVersions_core (vok_since hok' ((stepV cM cPi v x y).1.since + 1))] at hw hs
    refine ⟨hperiod, e1.symm, ?_, le_max_right _ _, ?_, ?_⟩
    · change 3 * (buildVersions (coreS _)).work ≤ _
      omega
    · change max (stepV cM cPi v x y).1.peak (3 * (buildVersions (coreS _)).work) ≤ _
      refine max_le hpeak ?_
      rw [hab]
      omega
    · change (stepV cM cPi v x y).1.rework + (buildVersions (coreS _)).work +
        (buildVersions (coreS _)).scan ≤ _
      rw [e2, Nat.add_mul, Nat.one_mul]
      omega
  · rw [hperiod, hsince] at hreb
    obtain ⟨e1, e2⟩ := hm2 (by omega)
    refine ⟨hperiod, ?_, ?_, hap, hpeak, hrw.trans (Nat.mul_le_mul_right _ e2)⟩
    · change (stepV cM cPi v x y).1.since + 1 = _
      rw [hsince, e1]
    · change (stepV cM cPi v x y).1.alloc ≤ _ + ((stepV cM cPi v x y).1.since + 1) * _
      rw [hsince, ← hc]
      exact halloc

theorem vCount_run (cM cPi : ℕ) {N b R : ℕ} (hR : 0 < R) (ops : List (ℕ × Option ℤ)) :
    ∀ {v : VState} {ts : TState} {m : ℕ}, VOK v ts → ts.s.arr.length = N → ts.s.b = b →
      VCount N b R v m → VCount N b R (runV cM cPi v ops).1 (m + ops.length) := by
  induction ops with
  | nil => intro v ts m _ _ _ h; exact h
  | cons o ops ih =>
    intro v ts m hok hlen hbb h
    obtain ⟨hok1, harr, -⟩ := vok_update cM cPi hok o.1 o.2
    have := ih hok1 (by rw [harr, List.length_set, hlen]) (by rw [updateTO_b hok, hbb])
      (vCount_update cM cPi hR hok hlen hbb h o.1 o.2)
    rw [List.length_cons, show m + (ops.length + 1) = m + 1 + ops.length by omega]
    exact this

/-! ### `since` alone (no hypothesis on the block size) -/

theorem phaseV_since (cM cPi : ℕ) (v : VState) (x : ℕ) (new : Option ℤ) :
    (phaseV cM cPi v x new).1.since = v.since ∧ (phaseV cM cPi v x new).1.period = v.period :=
  ⟨rfl, rfl⟩

theorem stepV_since (cM cPi : ℕ) (v : VState) (x : ℕ) (y : Option ℤ) :
    (stepV cM cPi v x y).1.since = v.since ∧ (stepV cM cPi v x y).1.period = v.period := by
  unfold stepV phase2V phase1V
  cases y <;> simp only <;> split_ifs <;> exact ⟨rfl, rfl⟩

theorem runV_since_aux (cM cPi : ℕ) {R : ℕ} (hR : 0 < R) (ops : List (ℕ × Option ℤ)) :
    ∀ (v : VState) (m : ℕ), v.period = R → v.since = m % R →
      (runV cM cPi v ops).1.since = (m + ops.length) % R := by
  induction ops with
  | nil => intro v m _ h; exact h
  | cons o ops ih =>
    intro v m hp hs
    obtain ⟨e1, e2⟩ := stepV_since cM cPi v o.1 o.2
    obtain ⟨hm1, hm2⟩ := succ_mod_div (m := m) hR
    have hmodlt : m % R < R := Nat.mod_lt m hR
    have key : (updateV cM cPi v o.1 o.2).1.period = R ∧
        (updateV cM cPi v o.1 o.2).1.since = (m + 1) % R := by
      rw [updateV_eq]
      simp only
      split_ifs with hreb
      · rw [e2, e1, hp, hs] at hreb
        exact ⟨e2.trans hp, (hm1 (by omega)).1.symm⟩
      · rw [e2, e1, hp, hs] at hreb
        refine ⟨e2.trans hp, ?_⟩
        change (stepV cM cPi v o.1 o.2).1.since + 1 = _
        rw [e1, hs, (hm2 (by omega)).1]
    have := ih (updateV cM cPi v o.1 o.2).1 (m + 1) key.1 key.2
    rw [List.length_cons, show m + (ops.length + 1) = m + 1 + ops.length by omega]
    exact this

end DynLIS
