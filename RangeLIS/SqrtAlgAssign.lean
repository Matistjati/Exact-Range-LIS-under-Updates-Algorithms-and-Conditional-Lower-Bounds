import RangeLIS.SqrtAlgPhase

/-!
# The √N structure, counted: assignments

Proofs. One assignment keeps the relation `SRel` to the state of `DynLIS/SpaceRebuild.lean` (without the periodic
rebuild, `stepV`) and costs at most three times `updateBound (cW b) (phaseE n b) n b`, plus one step.
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

/-! ### Assignments -/

/-- What `phaseS_spec` needs, in every state of a run. -/
theorem phase_pre {S : SqState} {v : VState} {ts : TState} (h : SRel S v) (q : VQ v ts) (x : ℕ) :
    0 < S.b ∧ Ordnode.Valid (v.vers.getD (x / S.b) .nil) ∧
      Ordnode.size (v.vers.getD (x / S.b) .nil) ≤ S.arr.size ∧ S.trees.size = blocks S.arr.size S.b + 1 := by
  have hn : ts.s.arr.length = S.arr.size := by rw [← q.arr, h.arr]; simp
  have hb : ts.s.b = S.b := by rw [← q.b, h.b]
  refine ⟨hb ▸ q.inv.hb, (q.tt.2 _).1, hn ▸ tt_size_le q.inv q.tt _, ?_⟩
  have h1 := q.tree.len
  rw [← q.trees, h.trees] at h1
  unfold treesL numBlocks at h1
  rw [hn, hb] at h1
  simpa [blocks] using h1

/-- The first half of an assignment: the key of the new value joins, the first phase runs. -/
def half1S (S : SqState) (x : ℕ) (y : Option ℤ) : Steps SqState := do
  let wk ← match y with
    | some w => insertS (w * (S.arr.size : ℤ) + x) S.wk
    | none => pure S.wk
  if (S.arr.getD x none).isSome then phaseS ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩ x none
  else pure ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩

/-- The second half: the second phase runs, the key of the old value leaves. -/
def half2S (n : ℤ) (S : SqState) (x : ℕ) (old y : Option ℤ) : Steps SqState := do
  let S2 ← if y.isSome then phaseS S x y else pure S
  let wk' ← match old with
    | none => pure S2.wk
    | some z =>
      let same := match y with
        | some w => decide (w = z)
        | none => false
      if same then pure S2.wk else eraseS (z * n + x) S2.wk
  return ⟨S2.b, S2.arr, S2.idx, S2.trees, S2.vers, wk', S2.bt⟩

theorem assignS_eq (S : SqState) (x : ℕ) (y : Option ℤ) : assignS S x y = (do
    tick
    if x < S.arr.size then
      let S1 ← half1S S x y
      half2S S.arr.size S1 x (S.arr.getD x none) y
    else return S) := by
  by_cases hx : x < S.arr.size
  · cases y with
    | none =>
      cases hz : S.arr.getD x none <;> apply steps_eq_of <;>
        simp [assignS, half1S, half2S, hx, hz]
    | some w =>
      cases hz : S.arr.getD x none with
      | none => apply steps_eq_of <;> simp [assignS, half1S, half2S, hx, hz]
      | some z =>
        by_cases hw : w = z <;> apply steps_eq_of <;>
          simp [assignS, half1S, half2S, hx, hz, hw, Nat.add_assoc]
  · apply steps_eq_of <;> simp [assignS, hx]

theorem half1S_spec {S : SqState} {v : VState} {ts : TState} (h : SRel S v) (q : VQ v ts) {x : ℕ}
    (hx : x < S.arr.size) (y : Option ℤ) :
    SRel (half1S S x y).val (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).1 ∧
      (half1S S x y).cost ≤ 3 * (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).2 := by
  obtain ⟨p1, p2, p3, p4⟩ := phase_pre h q x
  have hn : v.arr.length = S.arr.size := by rw [h.arr]; simp
  have hold : v.arr.getD x none = S.arr.getD x none := by rw [h.arr, getD_toList]
  obtain ⟨i, hi⟩ : ∃ i : Ordnode ℤ × ℕ, i = (match y with
      | some w => insertC (w * (S.arr.size : ℤ) + (x : ℤ)) v.wk
      | none => (v.wk, 1)) := ⟨_, rfl⟩
  have e1 : phase1V (cW S.b) (phaseE S.arr.size S.b) v x y = if (S.arr.getD x none).isSome then
      ((phaseV (cW S.b) (phaseE S.arr.size S.b) { v with wk := i.1 } x none).1,
        i.2 + (phaseV (cW S.b) (phaseE S.arr.size S.b) { v with wk := i.1 } x none).2)
      else ({ v with wk := i.1 }, i.2 + 1) := by
    unfold phase1V
    rw [ite_eq_left (hn.symm ▸ hx), hold, hn, hi]
    cases y <;> rfl
  have e2 : ∃ c, c ≤ i.2 ∧ half1S S x y = (do
      let _ ← (⟨(), c⟩ : Steps Unit)
      if (S.arr.getD x none).isSome then phaseS ⟨S.b, S.arr, S.idx, S.trees, S.vers, i.1, S.bt⟩ x none
      else pure ⟨S.b, S.arr, S.idx, S.trees, S.vers, i.1, S.bt⟩) := by
    cases y with
    | none =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      subst hi
      apply steps_eq_of <;> simp [half1S, h.wk]
    | some w =>
      refine ⟨i.2, le_rfl, ?_⟩
      subst hi
      apply steps_eq_of <;> simp [half1S, h.wk, insertS_eq]
  obtain ⟨c, hc, e2⟩ := e2
  have h' : SRel ⟨S.b, S.arr, S.idx, S.trees, S.vers, i.1, S.bt⟩ { v with wk := i.1 } :=
    ⟨h.b, h.arr, h.trees, h.vers, rfl, h.bt, h.wf, h.idx, h.isz⟩
  obtain ⟨s1, s2⟩ := phaseS_spec h' p1 hx p2 p3 p4 none
  rw [e1, e2]
  simp only at s1 s2
  generalize (S.arr.getD x none).isSome = o
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨h', by omega⟩
  · simp only [↓reduceIte, val_bind, cost_bind]
    exact ⟨s1, by omega⟩

theorem half2S_spec {S : SqState} {v : VState} {ts : TState} (h : SRel S v) (q : VQ v ts) {x : ℕ}
    (hx : x < S.arr.size) (old y : Option ℤ) :
    SRel (half2S S.arr.size S x old y).val (phase2V (cW S.b) (phaseE S.arr.size S.b) v x old y).1 ∧
      (half2S S.arr.size S x old y).cost ≤ 3 * (phase2V (cW S.b) (phaseE S.arr.size S.b) v x old y).2 := by
  obtain ⟨p1, p2, p3, p4⟩ := phase_pre h q x
  have hn : v.arr.length = S.arr.size := by rw [h.arr]; simp
  obtain ⟨p, hp⟩ : ∃ p : VState × ℕ, p = (if y.isSome then phaseV (cW S.b) (phaseE S.arr.size S.b) v x y
    else (v, 1)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Steps SqState, m = (if y.isSome then phaseS S x y else pure S) := ⟨_, rfl⟩
  have hmp : SRel m.val p.1 ∧ m.cost ≤ 3 * p.2 ∧ 1 ≤ p.2 := by
    rw [hm, hp]
    split_ifs
    · obtain ⟨s1, s2⟩ := phaseS_spec h p1 hx p2 p3 p4 y
      refine ⟨s1, s2, ?_⟩
      change 1 ≤ _ + phaseE S.arr.size S.b
      unfold phaseE; omega
    · exact ⟨h, by simp only [cost_pure]; omega, le_rfl⟩
  obtain ⟨m1, m2, m3⟩ := hmp
  have e1 : phase2V (cW S.b) (phaseE S.arr.size S.b) v x old y =
      ({ p.1 with wk := (match old with
          | some z => if y = some z then (p.1.wk, 1) else eraseC (z * (S.arr.size : ℤ) + (x : ℤ)) p.1.wk
          | none => (p.1.wk, 1)).1 }, p.2 + (match old with
          | some z => if y = some z then (p.1.wk, 1) else eraseC (z * (S.arr.size : ℤ) + (x : ℤ)) p.1.wk
          | none => (p.1.wk, 1)).2) := by
    unfold phase2V
    rw [ite_eq_left (hn.symm ▸ hx), hn, hp]
    cases old <;> rfl
  have e2 : half2S S.arr.size S x old y = (do
      let S2 ← m
      let wk' ← match old with
        | none => pure S2.wk
        | some z => if y = some z then pure S2.wk else eraseS (z * (S.arr.size : ℤ) + x) S2.wk
      return ⟨S2.b, S2.arr, S2.idx, S2.trees, S2.vers, wk', S2.bt⟩) := by
    rw [hm]
    cases y with
    | none => cases old <;> apply steps_eq_of <;> simp [half2S]
    | some w =>
      cases old with
      | none => apply steps_eq_of <;> simp [half2S]
      | some z => by_cases hw : w = z <;> apply steps_eq_of <;> simp [half2S, hw]
  rw [e1, e2]
  have hset : ∀ wk, SRel ⟨m.val.b, m.val.arr, m.val.idx, m.val.trees, m.val.vers, wk, m.val.bt⟩
      { p.1 with wk := wk } := fun wk =>
    ⟨m1.b, m1.arr, m1.trees, m1.vers, rfl, m1.bt, m1.wf, m1.idx, m1.isz⟩
  cases old with
  | none =>
    simp only [val_bind, cost_bind, val_pure, cost_pure, m1.wk]
    exact ⟨hset _, by omega⟩
  | some z =>
    by_cases hz : y = some z
    · simp only [hz, ↓reduceIte, val_bind, cost_bind, val_pure, cost_pure, m1.wk]
      exact ⟨hset _, by omega⟩
    · obtain ⟨g1, g2⟩ := eraseS_sim (z * (S.arr.size : ℤ) + x) m.val.wk
      simp only [hz, ↓reduceIte, val_bind, cost_bind, val_pure, cost_pure, m1.wk, g1]
      exact ⟨hset _, by omega⟩

/-- **One assignment**: it keeps the relation to a state of `DynLIS` with all its invariants, and its cost is at
most three times the bound of `DynLIS`. -/
theorem assignS_spec {S : SqState} {v : VState} {ts : TState} (h : SRel S v) (hok : VOK v ts) (x : ℕ)
    (y : Option ℤ) :
    SRel (assignS S x y).val (stepV (cW S.b) (phaseE S.arr.size S.b) v x y).1 ∧
      (assignS S x y).cost ≤ 3 * updateBound (cW S.b) (phaseE S.arr.size S.b) S.arr.size S.b + 1 := by
  have hlen : ts.s.arr.length = S.arr.size := by rw [← hok.q.arr, h.arr]; simp
  have hbb : ts.s.b = S.b := by rw [← hok.q.b, h.b]
  have hn : v.arr.length = S.arr.size := by rw [h.arr]; simp
  have hold : v.arr.getD x none = S.arr.getD x none := by rw [h.arr, getD_toList]
  obtain ⟨-, -, -, hc⟩ := stepV_spec (cW S.b) (phaseE S.arr.size S.b) v ts x y hok
  rw [hlen, hbb] at hc
  rw [assignS_eq]
  by_cases hx : x < S.arr.size
  · obtain ⟨hm, -, -⟩ := phase1V_spec (cW S.b) (phaseE S.arr.size S.b) v ts x y hok (hlen.symm ▸ hx)
    obtain ⟨a1, a2⟩ := half1S_spec h hok.q hx y
    have hs : (half1S S x y).val.arr.size = S.arr.size := by
      have e1 : (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).1.arr.length = ts.s.arr.length := by
        rw [hm.q.arr, hm.arr, List.length_set]
      rw [a1.arr, hlen] at e1
      simpa using e1
    have hb' : (half1S S x y).val.b = S.b := by
      rw [← a1.b, phase1V_b, h.b]
    obtain ⟨b1, b2⟩ := half2S_spec a1 hm.q (hs.symm ▸ hx) (S.arr.getD x none) y
    rw [hs, hb'] at b1 b2
    have e : stepV (cW S.b) (phaseE S.arr.size S.b) v x y =
        ((phase2V (cW S.b) (phaseE S.arr.size S.b) (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).1 x
          (S.arr.getD x none) y).1, (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).2 +
          (phase2V (cW S.b) (phaseE S.arr.size S.b) (phase1V (cW S.b) (phaseE S.arr.size S.b) v x y).1 x
          (S.arr.getD x none) y).2) := by
      unfold stepV; rw [hold]
    rw [e] at hc ⊢
    simp only [hx, ↓reduceIte, val_bind, cost_bind, cost_tick]
    exact ⟨b1, by simp only at hc; omega⟩
  · have e : (stepV (cW S.b) (phaseE S.arr.size S.b) v x y).1 = v := by
      unfold stepV phase2V phase1V
      simp only [hn, hx, ↓reduceIte]
    rw [e]
    simp only [hx, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    exact ⟨h, by omega⟩

end RangeLIS.SqrtAlg
