import DynLIS.SpaceRebuildStep

/-!
# Proof machinery for Lemma G (part 3): Lemma P.0's assignment on the versions

Not trusted. `VOK v ts` is the invariant between assignments (`ts` is the ghost `TState` of
the proofs), `VMid` the invariant between the two phases. `stepV_spec`: an assignment keeps
`VOK`, the ghost moves by `updateTO`, at most two phases' worth of nodes are allocated, and
the counted cost is at most `updateBound`.
-/

namespace DynLIS

open _root_.Ordnode

/-- The invariant between assignments. -/
structure VOK (v : VState) (ts : TState) : Prop where
  q : VQ v ts
  bt : BTRel v.bt ts.s
  wkv : Valid v.wk
  wks : tset v.wk = keysOf ts.s.arr
  hW : ts.s.W = (vals ts.s.arr).toFinset

/-- The invariant between the two phases of `A[x] := y` on the array `arr0`. -/
structure VMid (v : VState) (ts : TState) (arr0 : Arr) (x : ℕ) (y : Option ℤ) : Prop where
  q : VQ v ts
  bt : BTRel v.bt ts.s
  arr : ts.s.arr = arr0.set x none
  wkv : Valid v.wk
  wks : tset v.wk = keysOf arr0 ∪ yKey arr0.length x y
  img : (tset v.wk).image (· / (arr0.length : ℤ)) = ts.s.W
  yW : ∀ w, y = some w → w ∈ ts.s.W

theorem numBlocks_congr {s s' : State} (h1 : s'.arr.length = s.arr.length) (h2 : s'.b = s.b) :
    numBlocks s' = numBlocks s := by
  unfold numBlocks
  rw [h1, h2]

theorem one_le_phaseBound (cM cPi N b : ℕ) : 1 ≤ phaseBound cM cPi N b := by
  unfold phaseBound
  omega

theorem phaseV_b (cM cPi : ℕ) (v : VState) (x : ℕ) (new : Option ℤ) :
    (phaseV cM cPi v x new).1.b = v.b := rfl

/-- First half of an assignment. -/
theorem phase1V_spec (cM cPi : ℕ) (v : VState) (ts : TState) (x : ℕ) (y : Option ℤ)
    (h : VOK v ts) (hx : x < ts.s.arr.length) :
    VMid (phase1V cM cPi v x y).1 (phase1T ts x y) ts.s.arr x y ∧
      VStep v (phase1V cM cPi v x y).1 (perPhase ts.s.arr.length (numBlocks ts.s)) ∧
      (phase1V cM cPi v x y).2 ≤ (3 * Nat.log 2 (ts.s.arr.length + 1) + 9) +
        phaseBound cM cPi ts.s.arr.length ts.s.b := by
  have hxv : x < v.arr.length := by rw [h.q.arr]; exact hx
  have hpos : (0 : ℤ) < (ts.s.arr.length : ℤ) := by omega
  have hsz : size v.wk ≤ ts.s.arr.length := by
    rw [size_eq_card h.wkv, h.wks]; exact card_keysOf_le _
  have hpb := one_le_phaseBound cM cPi ts.s.arr.length ts.s.b
  cases y with
  | none =>
    have e1 : phase1V cM cPi v x none = if (ts.s.arr.getD x none).isSome then
        ((phaseV cM cPi v x none).1, 1 + (phaseV cM cPi v x none).2) else (v, 1 + 1) := by
      rw [← h.q.arr]
      unfold phase1V
      rw [ite_eq_left hxv]
    have e2 : phase1T ts x none = if (ts.s.arr.getD x none).isSome then
        (phaseT ts x none).1 else ts := rfl
    rw [e1, e2]
    have hwks : tset v.wk = keysOf ts.s.arr ∪ yKey ts.s.arr.length x none := by
      rw [h.wks]; simp [yKey]
    have himg : (tset v.wk).image (· / (ts.s.arr.length : ℤ)) = ts.s.W := by
      rw [h.wks, image_keysOf, h.hW]
    cases ho : ts.s.arr.getD x none with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨h.q, h.bt, (set_none_of_getD ho).symm, h.wkv, hwks, himg, fun w hw => by simp at hw⟩,
        vStep_refl v _, by omega⟩
    | some z =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hself : ts.s.arr.set x (some z) = ts.s.arr := by
        rw [List.getD_eq_getElem _ _ hx] at ho
        rw [← ho, List.set_getElem_self]
      obtain ⟨hq1, hbt1, hwk1, harr1, hW1, hst, hcost⟩ := phaseV_spec cM cPi v ts x none z true
        h.q h.bt ⟨hpos, h.wkv, himg⟩ hx rfl (by simp)
        (fun n => by simp [oldT, tHi, hself])
        (fun u hu => by rw [hself] at hu; exact h.q.inv.hW u hu)
        (fun u hu => h.q.inv.hW u (mem_vals_set_none hu))
      refine ⟨⟨hq1, hbt1, harr1, hwk1 ▸ h.wkv, by rw [hwk1]; exact hwks,
        by rw [hwk1, hW1]; exact himg, fun w hw => by simp at hw⟩, hst, ?_⟩
      have := hcost (by omega)
      omega
  | some w =>
    obtain ⟨key, hkey'⟩ : ∃ key : ℤ, key = w * (v.arr.length : ℤ) + (x : ℤ) := ⟨_, rfl⟩
    have hkey : key = w * (ts.s.arr.length : ℤ) + (x : ℤ) := by rw [hkey', h.q.arr]
    obtain ⟨v1, hv1⟩ : ∃ v1 : VState, v1 = { v with wk := (insertC key v.wk).1 } := ⟨_, rfl⟩
    obtain ⟨ts0, hts0⟩ : ∃ ts0 : TState,
        ts0 = { ts with s := { ts.s with W := insert w ts.s.W } } := ⟨_, rfl⟩
    have e1 : phase1V cM cPi v x (some w) = if (ts.s.arr.getD x none).isSome then
        ((phaseV cM cPi v1 x none).1, (insertC key v.wk).2 + (phaseV cM cPi v1 x none).2)
        else (v1, (insertC key v.wk).2 + 1) := by
      rw [← h.q.arr, hv1, hkey']
      unfold phase1V
      rw [ite_eq_left hxv]
    have e2 : phase1T ts x (some w) = if (ts.s.arr.getD x none).isSome then
        (phaseT ts0 x none).1 else ts0 := by rw [hts0]; rfl
    rw [e1, e2]
    have hwk1 : v1.wk = Ordnode.insert key v.wk := by rw [hv1]; exact insertC_fst key v.wk
    have hv1v : Valid v1.wk := by rw [hwk1]; exact insert.valid key h.wkv
    have hwks : tset v1.wk = keysOf ts.s.arr ∪ yKey ts.s.arr.length x (some w) := by
      rw [hwk1, tset_insert h.wkv, h.wks, hkey]
      ext k
      simp only [yKey, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have himg : (tset v1.wk).image (· / (ts.s.arr.length : ℤ)) = ts0.s.W := by
      rw [hwk1, tset_insert h.wkv, Finset.image_insert, h.wks, image_keysOf, hkey,
        key_div _ w x hx, hts0, h.hW]
    have hq0 : VQ v1 ts0 := by
      rw [hv1, hts0]
      exact ⟨h.q.b, h.q.arr, h.q.trees, inv_insertW h.q.inv w, ⟨h.q.tree.len, h.q.tree.ok⟩, h.q.tt⟩
    have hbt0 : BTRel v1.bt ts0.s := by rw [hv1, hts0]; exact h.bt
    have harr0 : ts0.s.arr = ts.s.arr := by rw [hts0]
    have hb0 : ts0.s.b = ts.s.b := by rw [hts0]
    have hyW : ∀ w', some w = some w' → w' ∈ ts0.s.W := fun w' hw' => by
      rw [Option.some.injEq] at hw'
      subst hw'
      rw [hts0]
      exact Finset.mem_insert_self _ _
    have hci : (insertC key v.wk).2 ≤ 3 * Nat.log 2 (ts.s.arr.length + 1) + 9 := by
      have h1 := insertC_cost key v.wk
      have h2 := hgt_le_of_size h.wkv hsz
      omega
    have hsz1 : size v1.wk ≤ ts.s.arr.length + 1 := by
      rw [size_eq_card hv1v, hwks]
      have h1 := Finset.card_union_le (keysOf ts.s.arr) (yKey ts.s.arr.length x (some w))
      have h2 := card_keysOf_le ts.s.arr
      have h3 := card_yKey_le ts.s.arr.length x (some w)
      omega
    have hst0 : VStep v v1 0 := by
      rw [hv1]
      exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _, le_max_left _ _, fun h => h⟩
    cases ho : ts.s.arr.getD x none with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨hq0, hbt0, by rw [harr0]; exact (set_none_of_getD ho).symm, hv1v, hwks, himg, hyW⟩,
        vStep_mono hst0 (Nat.zero_le _), by omega⟩
    | some z =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hself : ts0.s.arr.set x (some z) = ts0.s.arr := by
        rw [harr0]
        rw [List.getD_eq_getElem _ _ hx] at ho
        rw [← ho, List.set_getElem_self]
      have hx0 : x < ts0.s.arr.length := by rw [harr0]; exact hx
      obtain ⟨hq1, hbt1, hwk1', harr1, hW1, hst, hcost⟩ := phaseV_spec cM cPi v1 ts0 x none z true
        hq0 hbt0 ⟨by rw [harr0]; exact hpos, hv1v, by rw [harr0]; exact himg⟩ hx0 rfl (by simp)
        (fun n => by simp [oldT, tHi, hself])
        (fun u hu => by rw [hself] at hu; exact hq0.inv.hW u hu)
        (fun u hu => hq0.inv.hW u (mem_vals_set_none hu))
      rw [harr0, numBlocks_congr (by rw [harr0]) hb0] at hst
      rw [harr0, hb0] at hcost
      rw [harr0] at harr1
      refine ⟨⟨hq1, hbt1, harr1, hwk1' ▸ hv1v, by rw [hwk1']; exact hwks,
        by rw [hwk1', hW1]; exact himg, fun w' hw' => by rw [hW1]; exact hyW w' hw'⟩, ?_, ?_⟩
      · have := vStep_trans hst0 hst
        rwa [Nat.zero_add] at this
      · have := hcost hsz1
        omega

/-- The displaced key leaves the key tree. -/
theorem keyLeave_spec {n x : ℕ} (hx : x < n) (wk : Ordnode ℤ) (hv : Valid wk) (K : Finset ℤ)
    (old y : Option ℤ) (hk : tset wk = K ∪ yKey n x y) :
    Valid (match old with
      | some z => if y = some z then (wk, 1) else eraseC (z * (n : ℤ) + (x : ℤ)) wk
      | none => (wk, 1)).1 ∧
    tset (match old with
      | some z => if y = some z then (wk, 1) else eraseC (z * (n : ℤ) + (x : ℤ)) wk
      | none => (wk, 1)).1 = (K \ yKey n x old) ∪ yKey n x y ∧
    (match old with
      | some z => if y = some z then (wk, 1) else eraseC (z * (n : ℤ) + (x : ℤ)) wk
      | none => (wk, 1)).2 ≤ hgt wk + 1 := by
  rw [← keyLeave_tset hx K old y]
  cases old with
  | none => exact ⟨hv, hk, Nat.le_add_left _ _⟩
  | some z =>
    simp only
    split_ifs with hy
    · exact ⟨hv, hk, Nat.le_add_left _ _⟩
    · rw [eraseC_fst]
      exact ⟨erase.valid _ hv, by rw [tset_erase hv, hk], eraseC_cost _ _⟩

/-- Second half of an assignment. -/
theorem phase2V_spec (cM cPi : ℕ) (v : VState) (ts : TState) (arr0 : Arr) (x : ℕ)
    (y : Option ℤ) (h : VMid v ts arr0 x y) (hx : x < arr0.length) :
    VOK (phase2V cM cPi v x (arr0.getD x none) y).1 (phase2T ts x y) ∧
      (phase2T ts x y).s.arr = arr0.set x y ∧
      VStep v (phase2V cM cPi v x (arr0.getD x none) y).1
        (perPhase arr0.length (numBlocks ts.s)) ∧
      (phase2V cM cPi v x (arr0.getD x none) y).2 ≤
        phaseBound cM cPi arr0.length ts.s.b + (3 * Nat.log 2 (arr0.length + 2) + 9) := by
  have hlen : ts.s.arr.length = arr0.length := by rw [h.arr, List.length_set]
  have hvlen : v.arr.length = arr0.length := by rw [h.q.arr, hlen]
  have hxv : x < v.arr.length := by rw [hvlen]; exact hx
  have hx1 : x < ts.s.arr.length := by rw [hlen]; exact hx
  have hpos : (0 : ℤ) < (arr0.length : ℤ) := by omega
  have habs : ts.s.arr.set x none = ts.s.arr := by rw [h.arr, List.set_set]
  have hsz : size v.wk ≤ arr0.length + 1 := by
    rw [size_eq_card h.wkv, h.wks]
    have h1 := Finset.card_union_le (keysOf arr0) (yKey arr0.length x y)
    have h2 := card_keysOf_le arr0
    have h3 := card_yKey_le arr0.length x y
    omega
  have hhg : hgt v.wk + 1 ≤ 3 * Nat.log 2 (arr0.length + 2) + 9 := by
    have : hgt v.wk ≤ 3 * Nat.log 2 (arr0.length + 2) + 8 := hgt_le_of_size h.wkv hsz
    omega
  have hpb := one_le_phaseBound cM cPi arr0.length ts.s.b
  -- the common tail: from a state after the (possible) second phase
  have tail : ∀ (v2 : VState) (ts2 : TState) (c : ℕ), VQ v2 ts2 → BTRel v2.bt ts2.s →
      v2.wk = v.wk → ts2.s.arr = arr0.set x y → VStep v v2 (perPhase arr0.length (numBlocks ts.s)) →
      c ≤ phaseBound cM cPi arr0.length ts.s.b →
      VOK ({ v2 with wk := (match arr0.getD x none with
            | some z => if y = some z then (v2.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) v2.wk
            | none => (v2.wk, 1)).1 })
          { ts2 with s := { ts2.s with W := (vals ts2.s.arr).toFinset } } ∧
        ts2.s.arr = arr0.set x y ∧
        VStep v ({ v2 with wk := (match arr0.getD x none with
            | some z => if y = some z then (v2.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) v2.wk
            | none => (v2.wk, 1)).1 }) (perPhase arr0.length (numBlocks ts.s)) ∧
        c + (match arr0.getD x none with
            | some z => if y = some z then (v2.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) v2.wk
            | none => (v2.wk, 1)).2 ≤
          phaseBound cM cPi arr0.length ts.s.b + (3 * Nat.log 2 (arr0.length + 2) + 9) := by
    intro v2 ts2 c hq2 hbt2 hwk2 harr2 hst2 hc
    obtain ⟨k1, k2, k3⟩ := keyLeave_spec hx v.wk h.wkv (keysOf arr0) (arr0.getD x none) y h.wks
    rw [hwk2]
    refine ⟨⟨⟨hq2.b, hq2.arr, hq2.trees, ⟨hq2.inv.hb, hq2.inv.len, hq2.inv.tails,
      fun u hu => List.mem_toFinset.2 hu, hq2.inv.count⟩, ⟨hq2.tree.len, hq2.tree.ok⟩, hq2.tt⟩,
      hbt2, k1, ?_, rfl⟩, harr2, ⟨hst2.period, hst2.since, hst2.rework, hst2.alloc_le,
      hst2.peak_le, hst2.alloc_peak⟩, by omega⟩
    change tset _ = keysOf ts2.s.arr
    rw [k2, harr2, keysOf_set_gen arr0 x y hx]
  cases y with
  | none =>
    have e1 : phase2V cM cPi v x (arr0.getD x none) none =
        ({ v with wk := (match arr0.getD x none with
            | some z => if (none : Option ℤ) = some z then (v.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) v.wk
            | none => (v.wk, 1)).1 },
          1 + (match arr0.getD x none with
            | some z => if (none : Option ℤ) = some z then (v.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) v.wk
            | none => (v.wk, 1)).2) := by
      unfold phase2V
      rw [ite_eq_left hxv, hvlen]
      rfl
    have e2 : phase2T ts x none =
        { ts with s := { ts.s with W := (vals ts.s.arr).toFinset } } := rfl
    rw [e1, e2]
    have harr : ts.s.arr = arr0.set x none := h.arr
    exact tail v ts 1 h.q h.bt rfl harr (vStep_refl v _) hpb
  | some w =>
    obtain ⟨hq2, hbt2, hwk2, harr2, hW2, hst2, hcost2⟩ := phaseV_spec cM cPi v ts x (some w) w false
      h.q h.bt ⟨by rw [hlen]; exact hpos, h.wkv, by rw [hlen]; exact h.img⟩ hx1 rfl (by simp)
      (fun n => by simp [oldT, tLo, habs])
      (fun u hu => by
        rcases mem_vals_set_some hu with hu | rfl
        · exact h.q.inv.hW u hu
        · exact h.yW u rfl)
      (fun u hu => h.q.inv.hW u (mem_vals_set_none hu))
    have e1 : phase2V cM cPi v x (arr0.getD x none) (some w) =
        ({ (phaseV cM cPi v x (some w)).1 with wk := (match arr0.getD x none with
            | some z => if some w = some z then ((phaseV cM cPi v x (some w)).1.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) (phaseV cM cPi v x (some w)).1.wk
            | none => ((phaseV cM cPi v x (some w)).1.wk, 1)).1 },
          (phaseV cM cPi v x (some w)).2 + (match arr0.getD x none with
            | some z => if some w = some z then ((phaseV cM cPi v x (some w)).1.wk, 1)
              else eraseC (z * (arr0.length : ℤ) + (x : ℤ)) (phaseV cM cPi v x (some w)).1.wk
            | none => ((phaseV cM cPi v x (some w)).1.wk, 1)).2) := by
      unfold phase2V
      rw [ite_eq_left hxv, hvlen]
      rfl
    have e2 : phase2T ts x (some w) =
        { (phaseT ts x (some w)).1 with s := { (phaseT ts x (some w)).1.s with
          W := (vals (phaseT ts x (some w)).1.s.arr).toFinset } } := rfl
    rw [e1, e2]
    rw [hlen] at hst2 hcost2
    have harr2' : (phaseT ts x (some w)).1.s.arr = arr0.set x (some w) := by
      rw [harr2, h.arr, List.set_set]
    exact tail _ _ _ hq2 hbt2 hwk2 harr2' hst2 (hcost2 hsz)

theorem phase1V_b (cM cPi : ℕ) (v : VState) (x : ℕ) (y : Option ℤ) :
    (phase1V cM cPi v x y).1.b = v.b := by
  unfold phase1V
  cases y <;> simp only <;> split_ifs <;> rfl

/-- **One assignment on the versions.** -/
theorem stepV_spec (cM cPi : ℕ) (v : VState) (ts : TState) (x : ℕ) (y : Option ℤ)
    (h : VOK v ts) :
    VOK (stepV cM cPi v x y).1 (updateTO ts x y) ∧
      (updateTO ts x y).s.arr = ts.s.arr.set x y ∧
      VStep v (stepV cM cPi v x y).1 (2 * perPhase ts.s.arr.length (numBlocks ts.s)) ∧
      (stepV cM cPi v x y).2 ≤ updateBound cM cPi ts.s.arr.length ts.s.b := by
  by_cases hx : x < ts.s.arr.length
  · obtain ⟨hm, hst1, hc1⟩ := phase1V_spec cM cPi v ts x y h hx
    obtain ⟨hok, harr, hst2, hc2⟩ := phase2V_spec cM cPi _ _ ts.s.arr x y hm hx
    have hb1 : (phase1T ts x y).s.b = ts.s.b := by
      rw [← hm.q.b, phase1V_b, h.q.b]
    have hl1 : (phase1T ts x y).s.arr.length = ts.s.arr.length := by
      rw [hm.arr, List.length_set]
    rw [numBlocks_congr hl1 hb1] at hst2
    rw [hb1] at hc2
    have e1 : stepV cM cPi v x y =
        ((phase2V cM cPi (phase1V cM cPi v x y).1 x (ts.s.arr.getD x none) y).1,
          (phase1V cM cPi v x y).2 +
            (phase2V cM cPi (phase1V cM cPi v x y).1 x (ts.s.arr.getD x none) y).2) := by
      unfold stepV
      rw [h.q.arr]
    have e2 : updateTO ts x y = phase2T (phase1T ts x y) x y := by
      unfold updateTO
      simp only [hx, ↓reduceIte]
    rw [e1, e2]
    refine ⟨hok, harr, ?_, ?_⟩
    · have := vStep_trans hst1 hst2
      rwa [← two_mul] at this
    · unfold updateBound
      omega
  · have hxv : ¬ x < v.arr.length := by rw [h.q.arr]; exact hx
    have e1 : stepV cM cPi v x y = (v, 1 + 1) := by
      unfold stepV phase1V phase2V
      simp only [hxv, ↓reduceIte]
    have e2 : updateTO ts x y = ts := by
      unfold updateTO
      simp only [hx, ↓reduceIte]
    rw [e1, e2]
    refine ⟨h, (List.set_eq_of_length_le (Nat.le_of_not_lt hx)).symm, vStep_refl v _, ?_⟩
    unfold updateBound
    omega

end DynLIS
