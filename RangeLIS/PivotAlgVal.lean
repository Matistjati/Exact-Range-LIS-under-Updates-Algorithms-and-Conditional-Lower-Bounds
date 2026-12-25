import RangeLIS.PivotAlgDefs
import RangeLIS.Headline.Model

/-!
# The structure of R2 with stored pivots: its state, and its answers

`r2Run_eq`: after any assignments, the state is the capped structure, the current array, the clock, and for each sampled
position `z` the instances `pivOf`: two runs of `P`, from the masked arrays of the last rebuild of `z`, on the
translated assignments since (`baseR`: the array of the last rebuild, and the assignments since). `baseR_spec`: together
they give the current array, none of these assignments is to `z`, and there are fewer than `R`.

`answerPivots` rebuilds a pivot only when it is assigned, so its instances have other states. The answers are the same if
the answers of `P` are exact: `r2Ans_eq`, for every sample.
-/

namespace RangeLIS.PivotAlg

open Steps Adaptive

/-! ### The cells of a new instance -/

theorem above_eq (v : ℤ) (o : Option ℤ) : above v o = o.filter (fun y => decide (v < y)) := by
  cases o with
  | none => rfl
  | some y => simp only [above, Option.filter_some, decide_eq_true_eq]

theorem belowNeg_eq (v : ℤ) (o : Option ℤ) :
    belowNeg v o = (o.filter (fun y => decide (y < v))).map Neg.neg := by
  cases o with
  | none => rfl
  | some y =>
    simp only [belowNeg, Option.filter_some, decide_eq_true_eq]
    split_ifs <;> rfl

theorem getD_toArray (a : Arr) (i : ℕ) : a.toArray.getD i none = get a i := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, get]
  cases a[i]? <;> rfl

theorem val_cellsR (A : Array (Option ℤ)) (z : ℕ) (v : ℤ) (cnt : ℕ) : ∀ i,
    (cellsR A z v i cnt).val =
      (List.range' i cnt).map fun j => if z < j then above v (A.getD j none) else none := by
  induction cnt with
  | zero => intro i; rfl
  | succ cnt ih => intro i; simp [cellsR, ih, List.range'_succ]

theorem val_cellsL (A : Array (Option ℤ)) (z : ℕ) (v : ℤ) (cnt : ℕ) :
    (cellsL A z v cnt).val =
      ((List.range cnt).map fun j => if j < z then belowNeg v (A.getD j none) else none).reverse := by
  induction cnt with
  | zero => rfl
  | succ cnt ih => simp [cellsL, ih, List.range_succ]

theorem get_of_lt (a : Arr) (i : ℕ) (h : i < a.length) : get a i = a[i] := by
  simp [get, List.getElem?_eq_getElem h]

theorem cellsR_eq (a : Arr) (z : ℕ) (v : ℤ) :
    (cellsR a.toArray z v 0 a.length).val = maskR a z v := by
  rw [val_cellsR]
  refine List.ext_getElem (by simp [maskR]) fun i h1 h2 => ?_
  have hi : i < a.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range', maskR, List.getElem_mapIdx, getD_toArray, above_eq,
    Nat.zero_add, Nat.one_mul, get_of_lt a i hi]

theorem cellsL_eq (a : Arr) (z : ℕ) (v : ℤ) :
    (cellsL a.toArray z v a.length).val = revNeg (maskL a z v) := by
  rw [val_cellsL, revNeg, List.map_reverse]
  congr 1
  refine List.ext_getElem (by simp [maskL]) fun i h1 h2 => ?_
  have hi : i < a.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, maskL, List.getElem_mapIdx, getD_toArray, belowNeg_eq,
    get_of_lt a i hi]
  split_ifs <;> rfl

/-! ### The last rebuild of a pivot -/

theorem nextClock_mod {R : ℕ} (hR : 1 ≤ R) (m : ℕ) : nextClock R (m % R) = (m + 1) % R := by
  have h := Nat.mod_lt m hR
  rw [nextClock, Nat.add_mod]
  rcases Nat.lt_or_ge 1 R with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs with h2
    · rw [Nat.mod_eq_of_lt h2]
    · rw [show m % R + 1 = R by omega, Nat.mod_self]
  · obtain rfl : R = 1 := by omega
    simp [Nat.mod_one]

/-- One assignment for the pivot position `z`, on the clock, the array of its last rebuild and the assignments since. -/
def baseStep (R z : ℕ) (b : ℕ × Arr × List (ℕ × Option ℤ)) (po : ℕ × Option ℤ) :
    ℕ × Arr × List (ℕ × Option ℤ) :=
  if z = po.1 ∨ z % R = nextClock R b.1 then (nextClock R b.1, opsApply b.2.1 (b.2.2 ++ [po]), [])
  else (nextClock R b.1, b.2.1, b.2.2 ++ [po])

/-- The clock after the assignments `ops`, the array of the last rebuild of the pivot `z`, the assignments since. -/
def baseR (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) : ℕ × Arr × List (ℕ × Option ℤ) :=
  ops.foldl (baseStep R z) (0, a₀, [])

theorem baseR_append (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (po : ℕ × Option ℤ) (z : ℕ) :
    baseR R a₀ (ops ++ [po]) z = baseStep R z (baseR R a₀ ops z) po := by
  simp [baseR, List.foldl_append]

theorem opsApply_snoc (a : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) :
    opsApply a (ops ++ [(x, y)]) = (opsApply a ops).set x y := by
  simp [opsApply, List.foldl_append]

/-- The last rebuild and the assignments since give the current array; none of them is to `z`. -/
theorem baseR_spec (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) :
    opsApply (baseR R a₀ ops z).2.1 (baseR R a₀ ops z).2.2 = opsApply a₀ ops ∧
      ∀ po ∈ (baseR R a₀ ops z).2.2, po.1 ≠ z := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨rfl, by simp [baseR]⟩
  | append_singleton ops po ih =>
    obtain ⟨x, y⟩ := po
    obtain ⟨h1, h2⟩ := ih
    rw [baseR_append, baseStep]
    split_ifs with h
    · refine ⟨?_, by simp⟩
      change opsApply (baseR R a₀ ops z).2.1 ((baseR R a₀ ops z).2.2 ++ [(x, y)]) = _
      rw [opsApply_snoc, opsApply_snoc, h1]
    · refine ⟨by rw [opsApply_snoc, opsApply_snoc, h1], fun q hq => ?_⟩
      rcases List.mem_append.1 hq with hq | hq
      · exact h2 q hq
      · rw [List.mem_singleton.1 hq]
        exact fun e => h (Or.inl e.symm)

/-- The clock is the number of assignments modulo `R`, and fewer than `R` assignments were made since the last
rebuild of `z`. -/
theorem baseR_clock {R : ℕ} (hR : 1 ≤ R) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) :
    (baseR R a₀ ops z).1 = ops.length % R ∧ (baseR R a₀ ops z).2.2.length + 1 ≤ R := by
  have hz := Nat.mod_lt z hR
  suffices h : (baseR R a₀ ops z).1 = ops.length % R ∧ (baseR R a₀ ops z).2.2.length ≤
      if z % R ≤ (baseR R a₀ ops z).1 then (baseR R a₀ ops z).1 - z % R else (baseR R a₀ ops z).1 + R - z % R by
    obtain ⟨h1, h2⟩ := h
    have := Nat.mod_lt ops.length hR
    refine ⟨h1, ?_⟩
    split_ifs at h2 <;> omega
  induction ops using List.reverseRecOn with
  | nil => exact ⟨by simp [baseR], by simp [baseR]⟩
  | append_singleton ops po ih =>
    obtain ⟨h1, h2⟩ := ih
    have hc := Nat.mod_lt ops.length hR
    rw [baseR_append, baseStep, List.length_append, List.length_singleton, ← nextClock_mod hR, ← h1]
    rw [← h1] at hc
    by_cases h : z = po.1 ∨ z % R = nextClock R (baseR R a₀ ops z).1
    · rw [ite_eq_left h]
      exact ⟨rfl, Nat.zero_le _⟩
    · rw [ite_eq_right h]
      refine ⟨rfl, ?_⟩
      have h3 := (not_or.1 h).2
      simp only [List.length_append, List.length_singleton]
      unfold nextClock at h3 ⊢
      split_ifs at h2 h3 ⊢ <;> omega

theorem length_base (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) :
    (baseR R a₀ ops z).2.1.length = a₀.length := by
  have := congrArg List.length (baseR_spec R a₀ ops z).1
  rwa [length_opsApply, length_opsApply] at this

/-- The value stored with a pivot is the one its instances were built for. -/
theorem pv_base (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) :
    pv (baseR R a₀ ops z).2.1 z = (get (opsApply a₀ ops) z).getD 0 := by
  obtain ⟨h1, h2⟩ := baseR_spec R a₀ ops z
  rw [← h1, get_opsApply_avoid z _ _ h2, pv]

/-! ### The state of one pivot -/

/-- The stored pivot at `z` after the assignments `ops`. -/
def pivOf (P : PrefixAlg) (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) : Piv P :=
  let b := (baseR R a₀ ops z).2.1
  let q := (baseR R a₀ ops z).2.2
  ⟨z, get (opsApply a₀ ops) z, P.run (revNeg (maskL b z (pv b z))) (opsL b.length z (pv b z) q),
    P.run (maskR b z (pv b z)) (q.map (maskOpR z (pv b z)))⟩

theorem val_buildPiv (P : PrefixAlg) (a : Arr) (z : ℕ) :
    (buildPiv P a.toArray z).val =
      ⟨z, get a z, P.run (revNeg (maskL a z (pv a z))) [], P.run (maskR a z (pv a z)) []⟩ := by
  simp only [buildPiv, val_bind, val_pure, List.size_toArray, getD_toArray, cellsL_eq, cellsR_eq]
  rfl

theorem run_snoc (P : PrefixAlg) (a : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) :
    P.run a (ops ++ [(x, y)]) = (P.assign (P.run a ops) x y).val := by
  simp [PrefixAlg.run, OneSided.run, List.foldl_append, PrefixAlg.toOneSided]

theorem opsL_snoc (n z : ℕ) (v : ℤ) (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) :
    opsL n z v (ops ++ [(x, y)]) = opsL n z v ops ++
      if x < n then [(n - 1 - x, if x < z then belowNeg v y else none)] else [] := by
  unfold opsL
  rw [List.map_append, List.filter_append, List.map_append]
  congr 1
  by_cases hx : x < n
  · by_cases hz : x < z <;> simp [maskOpL, revOp, hx, hz, belowNeg_eq]
  · simp [maskOpL, hx]

/-- One assignment keeps the description. -/
theorem pivOf_step (P : PrefixAlg) {R : ℕ} (hR : 1 ≤ R) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ)
    (z : ℕ) :
    (stepPiv P (opsApply a₀ (ops ++ [(x, y)])).toArray R (nextClock R (ops.length % R)) x y (pivOf P R a₀ ops z)).val =
      pivOf P R a₀ (ops ++ [(x, y)]) z := by
  have hz : (pivOf P R a₀ ops z).z = z := rfl
  have hc := (baseR_clock hR a₀ ops z).1
  rw [stepPiv, hz]
  by_cases h : z = x ∨ z % R = nextClock R (ops.length % R)
  · rw [ite_eq_left h, val_buildPiv]
    have hb : baseR R a₀ (ops ++ [(x, y)]) z =
        (nextClock R (ops.length % R), opsApply a₀ (ops ++ [(x, y)]), []) := by
      rw [baseR_append, baseStep, hc, ite_eq_left h, opsApply_snoc, opsApply_snoc, (baseR_spec R a₀ ops z).1]
    simp only [pivOf, hb]
    rfl
  · rw [ite_eq_right h]
    have hzx : z ≠ x := fun e => h (Or.inl e)
    have hb : (baseR R a₀ (ops ++ [(x, y)]) z).2 =
        ((baseR R a₀ ops z).2.1, (baseR R a₀ ops z).2.2 ++ [(x, y)]) := by
      rw [baseR_append, baseStep, hc, ite_eq_right h]
    have hget : get (opsApply a₀ (ops ++ [(x, y)])) z = get (opsApply a₀ ops) z := by
      rw [opsApply_snoc, get, get, List.getElem?_set_ne (fun h => hzx h.symm)]
    have hR' : ((baseR R a₀ ops z).2.2 ++ [(x, y)]).map (maskOpR z (pv (baseR R a₀ ops z).2.1 z)) =
        (baseR R a₀ ops z).2.2.map (maskOpR z (pv (baseR R a₀ ops z).2.1 z)) ++
          [(x, if z < x then above (pv (baseR R a₀ ops z).2.1 z) y else none)] := by
      simp [maskOpR, above_eq]
    simp only [pivOf, hb, hget, hR', opsL_snoc, run_snoc, length_base, List.size_toArray, length_opsApply]
    by_cases hx : x < a₀.length
    · simp only [movePiv, val_bind, val_pure, ite_eq_left hx, run_snoc, pv_base]
    · simp only [movePiv, val_bind, val_pure, ite_eq_right hx, List.append_nil, pv_base]

/-! ### The whole state -/

/-- The pivot part after the assignments `ops`. -/
def pivotsOf (P : PrefixAlg) (R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : Pivots P :=
  ⟨(opsApply a₀ ops).toArray, R, ops.length % R, zs.map (pivOf P R a₀ ops)⟩

theorem val_pvBuild (P : PrefixAlg) (R : ℕ) (zs : List ℕ) (a₀ : Arr) :
    (pvBuild P R zs a₀).val = pivotsOf P R zs a₀ [] := by
  simp only [pvBuild, val_bind, val_pure, val_toArrayL, val_traverseL, val_buildPiv, pivotsOf, List.length_nil,
    Nat.zero_mod]
  rfl

theorem set_toArray' (a : Arr) (x : ℕ) (y : Option ℤ) :
    a.toArray.setIfInBounds x y = (a.set x y).toArray := by simp

theorem val_pvAssign (P : PrefixAlg) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (x : ℕ) (y : Option ℤ) :
    (pvAssign P (pivotsOf P R zs a₀ ops) x y).val = pivotsOf P R zs a₀ (ops ++ [(x, y)]) := by
  simp only [pvAssign, pivotsOf, val_bind, val_pure, val_writeA, val_traverseL, set_toArray',
    List.map_map, ← opsApply_snoc, List.length_append, List.length_singleton]
  congr 1
  · exact nextClock_mod hR _
  · exact List.map_congr_left fun z _ => pivOf_step P hR a₀ ops x y z

/-- **The state after any assignments.** -/
theorem r2Run_eq (P : PrefixAlg) (B : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ)) : r2Run P B R zs a₀ ops = ⟨blockCap B a₀ ops, pivotsOf P R zs a₀ ops⟩ := by
  induction ops using List.reverseRecOn with
  | nil =>
    simp only [r2Run, List.foldl_nil, r2Build, val_bind, val_pure, val_pvBuild]
    rfl
  | append_singleton ops po ih =>
    obtain ⟨x, y⟩ := po
    have h1 : r2Run P B R zs a₀ (ops ++ [(x, y)]) = (r2Assign P (r2Run P B R zs a₀ ops) x y).val := by
      simp [r2Run, List.foldl_append]
    have h2 : blockCap B a₀ (ops ++ [(x, y)]) = (bcAssign (blockCap B a₀ ops) x y).val := by
      simp [blockCap, List.foldl_append]
    rw [h1, ih, h2]
    simp only [r2Assign, val_bind, val_pure, val_pvAssign P hR]

/-! ### Answers -/

theorem val_pvBest (P : PrefixAlg) (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (l r : ℕ) (zs : List ℕ) :
    (pvBest P a₀.length l r (zs.map (pivOf P R a₀ ops))).val =
      (zs.toFinset.filter fun z => l ≤ z ∧ z ≤ r ∧ (get (opsApply a₀ ops) z).isSome).sup fun z =>
        pivotEst P.toOneSided (baseR R a₀ ops z).2.1 (baseR R a₀ ops z).2.2 l r z := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.toFinset_cons, Finset.filter_insert, List.map_cons]
    have hz : (pivOf P R a₀ ops z).z = z := rfl
    have hv : (pivOf P R a₀ ops z).val = get (opsApply a₀ ops) z := rfl
    simp only [pvBest, val_bind, val_ite, val_pure, ih, hz, hv]
    split_ifs with h
    · rw [Finset.sup_insert]
      simp only [pivotEst, pivOf, length_base]
      rfl
    · rfl

/-- With exact answers, an estimate does not depend on when the pivot was last built. -/
theorem est_eq {P : PrefixAlg} (hP : P.toOneSided.Exact) (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (l r z : ℕ)
    (hl : l < a₀.length) :
    pivotEst P.toOneSided (baseR R a₀ ops z).2.1 (baseR R a₀ ops z).2.2 l r z =
      pivotEst P.toOneSided (pivBase a₀ ops z).1 (pivBase a₀ ops z).2 l r z := by
  obtain ⟨h1, h2⟩ := pivBase_spec a₀ ops z
  have hlen := congrArg List.length h1
  rw [length_opsApply, length_opsApply] at hlen
  have hv : pv (pivBase a₀ ops z).1 z = pv (baseR R a₀ ops z).2.1 z := by
    rw [pv_base, ← h1, get_opsApply_avoid z _ _ h2, pv]
  rw [pivotEst_eq _ hP _ _ l r z _ (by rw [length_base]; exact hl) rfl,
    pivotEst_eq _ hP _ _ l r z _ (by rw [hlen]; exact hl) hv, (baseR_spec R a₀ ops z).1, h1]

/-- **The answers of the stored structure are those of `answerPivots`**, for every sample given as a list. -/
theorem val_r2Query {P : PrefixAlg} (hP : P.toOneSided.Exact) (τ B : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ)
    (a₀ : Arr) (h : List AOp) (l r : ℕ) :
    (r2Query P τ (r2Run P B R zs a₀ (ups h)) l r).val =
      Headline.answerPivots P.toOneSided (Headline.blockCapped τ B a₀) a₀ zs.toFinset h (.qry l r) := by
  rw [r2Run_eq P B hR]
  simp only [r2Query, pivotsOf, val_bind, val_pure, List.size_toArray, length_opsApply, val_pvBest]
  refine congrArg (max _) (Finset.sup_congr rfl fun z hz => ?_)
  obtain ⟨-, h1, -, h2⟩ := Finset.mem_filter.1 hz
  refine est_eq hP R a₀ (ups h) l r z (lt_of_le_of_lt h1 ?_)
  by_contra hc
  rw [get_eq_none_of_le (by rw [show (cur a₀ h).length = a₀.length from length_opsApply _ _]; omega)] at h2
  exact absurd h2 (by simp)

/-- The same for the sample as a finite set. -/
theorem r2Ans_eq {P : PrefixAlg} (hP : P.toOneSided.Exact) (τ B : ℕ) {R : ℕ} (hR : 1 ≤ R) (a₀ : Arr) :
    r2Ans P τ B R a₀ = Headline.answerPivots P.toOneSided (Headline.blockCapped τ B a₀) a₀ := by
  funext S h o
  cases o with
  | upd x v => rfl
  | qry l r =>
    have := val_r2Query hP τ B hR (S.sort (· ≤ ·)) a₀ h l r
    rwa [Finset.sort_toFinset] at this

end RangeLIS.PivotAlg
