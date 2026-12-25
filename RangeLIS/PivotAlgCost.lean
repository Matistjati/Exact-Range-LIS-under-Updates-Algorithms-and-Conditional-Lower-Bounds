import RangeLIS.PivotAlgVal
import RangeLIS.BlockCap

/-!
# The structure of R2 with stored pivots: its steps, in the worst case

For an array of `n` cells, `s` pivots at distinct positions, and `P.Bounds n cb ca cq`; the capped structure adds its
own steps, by the theorems of `BlockCap.lean`:
* `pvBuild_cost`: preprocessing of the pivots, `n + 3 + (2 cb + 2 n + 4) s`;
* `pvAssign_cost`: an assignment, `3 + (2 ca + 2) s`, plus `2 cb + 2 n + 3` for each pivot that is built again;
* `pvBest_cost`: a query, `(2 cq + 1) s + 1`.
The bounds of `P` apply because every stored instance is a run of `P` on an array of `n` cells (`pivOf`).
-/

namespace RangeLIS.PivotAlg

open Steps Adaptive

theorem cost_cellsR (A : Array (Option ℤ)) (z : ℕ) (v : ℤ) (cnt : ℕ) : ∀ i,
    (cellsR A z v i cnt).cost = cnt + 1 := by
  induction cnt with
  | zero => intro i; rfl
  | succ cnt ih => intro i; simp only [cellsR, cost_bind, cost_tick, cost_pure, ih]; omega

theorem cost_cellsL (A : Array (Option ℤ)) (z : ℕ) (v : ℤ) (cnt : ℕ) :
    (cellsL A z v cnt).cost = cnt + 1 := by
  induction cnt with
  | zero => rfl
  | succ cnt ih => simp only [cellsL, cost_bind, cost_tick, cost_pure, ih]; omega

variable {P : PrefixAlg} {n cb ca cq : ℕ}

theorem cost_buildPiv (hb : P.Bounds n cb ca cq) (A : Array (Option ℤ)) (hA : A.size = n) (z : ℕ) :
    (buildPiv P A z).cost ≤ 2 * cb + 2 * n + 3 := by
  have h1 := hb.build_le (cellsL A z ((A.getD z none).getD 0) A.size).val (by simp [val_cellsL, hA])
  have h2 := hb.build_le (cellsR A z ((A.getD z none).getD 0) 0 A.size).val (by simp [val_cellsR, hA])
  simp only [buildPiv, cost_bind, cost_tick, cost_pure, cost_cellsL, cost_cellsR]
  omega

theorem length_left (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) (v : ℤ) :
    (revNeg (maskL (baseR R a₀ ops z).2.1 z v)).length = a₀.length := by
  rw [← length_base R a₀ ops z]; simp [revNeg, maskL]

theorem length_right (R : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) (v : ℤ) :
    (maskR (baseR R a₀ ops z).2.1 z v).length = a₀.length := by
  rw [← length_base R a₀ ops z]; simp [maskR]

theorem cost_movePiv {a₀ : Arr} (R : ℕ) (hb : P.Bounds a₀.length cb ca cq) (ops : List (ℕ × Option ℤ)) (x : ℕ)
    (y : Option ℤ) (z m : ℕ) : (movePiv P m x y (pivOf P R a₀ ops z)).cost ≤ 2 * ca + 1 := by
  have hL : ∀ k w, (P.assign (pivOf P R a₀ ops z).left k w).cost ≤ ca := fun k w =>
    hb.assign_le _ (length_left R a₀ ops z _) _ k w
  have hR : ∀ k w, (P.assign (pivOf P R a₀ ops z).right k w).cost ≤ ca := fun k w =>
    hb.assign_le _ (length_right R a₀ ops z _) _ k w
  simp only [movePiv, cost_bind, cost_tick, cost_ite, cost_pure]
  by_cases hx : x < m
  · rw [ite_eq_left hx]
    exact (Nat.add_le_add_left (Nat.add_le_add (hR _ _) (Nat.add_le_add_right (hL _ _) 0)) 1).trans (by omega)
  · rw [ite_eq_right hx]
    exact (Nat.add_le_add_left (Nat.add_le_add_right (hR _ _) 0) 1).trans (by omega)

/-- One pivot at an assignment: the steps of `buildPiv` if it is built again, and of `movePiv` otherwise. -/
theorem cost_stepPiv {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (R : ℕ) (ops : List (ℕ × Option ℤ))
    (A : Array (Option ℤ)) (hA : A.size = a₀.length) (c x : ℕ) (y : Option ℤ) (z : ℕ) :
    (stepPiv P A R c x y (pivOf P R a₀ ops z)).cost ≤
      if z = x ∨ z % R = c then 2 * cb + 2 * a₀.length + 3 else 2 * ca + 1 := by
  have hz : (pivOf P R a₀ ops z).z = z := rfl
  rw [stepPiv, hz]
  split_ifs
  · exact cost_buildPiv hb _ hA z
  · exact cost_movePiv R hb ops x y z _

/-- A sum in which the positions with `q` may cost `d` more. -/
theorem sum_le_countP (f : ℕ → ℕ) (c d : ℕ) (q : ℕ → Prop) [DecidablePred q]
    (hf : ∀ z, f z ≤ c + if q z then d else 0) (zs : List ℕ) :
    (zs.map f).sum ≤ c * zs.length + zs.countP (fun z => q z) * d := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have h := hf z
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, Nat.mul_succ, Nat.add_mul,
      decide_eq_true_eq]
    split_ifs at h ⊢ <;> omega

/-! ### The pivot part -/

theorem pvBuild_cost {a₀ : Arr} (R : ℕ) (hb : P.Bounds a₀.length cb ca cq) (zs : List ℕ) :
    (pvBuild P R zs a₀).cost ≤ a₀.length + 3 + (2 * cb + 2 * a₀.length + 4) * zs.length := by
  have h : (traverseL (buildPiv P a₀.toArray) zs).cost ≤ (2 * cb + 2 * a₀.length + 4) * zs.length + 1 :=
    cost_traverseL_le (buildPiv P a₀.toArray) zs (2 * cb + 2 * a₀.length + 3)
      fun z _ => cost_buildPiv hb _ (by simp) z
  simp only [pvBuild, cost_bind, cost_tick, cost_pure, cost_toArrayL, val_toArrayL]
  omega

theorem pvAssign_cost {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ)
    (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) :
    (pvAssign P (pivotsOf P R zs a₀ ops) x y).cost ≤ 3 + (2 * ca + 2) * zs.length +
      zs.countP (fun z => z = x ∨ z % R = (ops.length + 1) % R) * (2 * cb + 2 * a₀.length + 3) := by
  have h := sum_le_countP (fun z => (stepPiv P ((opsApply a₀ ops).toArray.setIfInBounds x y) R
      ((ops.length + 1) % R) x y (pivOf P R a₀ ops z)).cost)
    (2 * ca + 1) (2 * cb + 2 * a₀.length + 3) (fun z => z = x ∨ z % R = (ops.length + 1) % R) (fun z => by
      have := cost_stepPiv hb R ops ((opsApply a₀ ops).toArray.setIfInBounds x y)
        (by simp [length_opsApply]) ((ops.length + 1) % R) x y z
      split_ifs at this ⊢ <;> omega) zs
  simp only [pvAssign, pivotsOf, cost_bind, cost_tick, cost_pure, cost_writeA, val_writeA, cost_traverseL,
    List.map_map, Function.comp_def, List.length_map, nextClock_mod hR]
  have h' : (2 * ca + 2) * zs.length = (2 * ca + 1) * zs.length + zs.length := by ring
  rw [h']
  omega

theorem pvBest_cost {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (R : ℕ) (ops : List (ℕ × Option ℤ))
    (m l r : ℕ) (zs : List ℕ) :
    (pvBest P m l r (zs.map (pivOf P R a₀ ops))).cost ≤ (2 * cq + 1) * zs.length + 1 := by
  induction zs with
  | nil => simp [pvBest]
  | cons z zs ih =>
    have h1 : (P.ask (pivOf P R a₀ ops z).left (m - 1 - l)).cost ≤ cq :=
      hb.ask_le _ (length_left R a₀ ops z _) _ _
    have h2 : (P.ask (pivOf P R a₀ ops z).right r).cost ≤ cq :=
      hb.ask_le _ (length_right R a₀ ops z _) _ _
    simp only [List.map_cons, pvBest, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons, Nat.mul_succ]
    split_ifs <;> omega

/-! ### The whole structure -/

variable {B : ℕ}

theorem r2Build_cost (hB : 1 ≤ B) {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (R : ℕ) (zs : List ℕ) :
    (r2Build P B R zs a₀).cost ≤ 280 * (a₀.length + 1) * (Nat.log 2 B + 1) ^ 3 +
      4 * (zs.length + 1) * (cb + a₀.length + 1) := by
  have h1 := blockCap_build_cost hB a₀
  have h2 := pvBuild_cost R hb zs
  have h3 : 1 + (a₀.length + 3 + (2 * cb + 2 * a₀.length + 4) * zs.length) ≤
      4 * (zs.length + 1) * (cb + a₀.length + 1) := by nlinarith
  simp only [r2Build, cost_bind, cost_tick, cost_pure]
  omega

theorem r2Assign_cost (hB : 1 ≤ B) {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) {R : ℕ} (hR : 1 ≤ R)
    (zs : List ℕ) (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) :
    (r2Assign P (r2Run P B R zs a₀ ops) x y).cost ≤
      279 * B * (Nat.log 2 B + 1) ^ 3 + 4 * (zs.length + 1) * (ca + 1) +
        zs.countP (fun z => z = x ∨ z % R = (ops.length + 1) % R) * (3 * (cb + a₀.length + 1)) := by
  have h1 := blockCap_assign_cost hB a₀ ops x y
  have h2 := pvAssign_cost hb hR zs ops x y
  have h3 : 1 + (3 + (2 * ca + 2) * zs.length) ≤ 4 * (zs.length + 1) * (ca + 1) := by nlinarith
  have h4 := Nat.mul_le_mul_left (zs.countP fun z => z = x ∨ z % R = (ops.length + 1) % R)
    (show 2 * cb + 2 * a₀.length + 3 ≤ 3 * (cb + a₀.length + 1) by omega)
  rw [r2Run_eq P B hR]
  simp only [r2Assign, cost_bind, cost_tick, cost_pure]
  omega

theorem r2Query_cost (hB : 1 ≤ B) {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (τ : ℕ) {R : ℕ}
    (hR : 1 ≤ R) (zs : List ℕ)
    (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (r2Query P τ (r2Run P B R zs a₀ ops) l r).cost ≤
      160 * (a₀.length / B + Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) *
        (Nat.log 2 B + 1) ^ 3 + 2 * (zs.length + 1) * (cq + 1) := by
  have h1 := blockCap_query_cost hB τ a₀ ops l r
  have h2 := pvBest_cost hb R ops (pivotsOf P R zs a₀ ops).arr.size l r zs
  have h3 : 1 + ((2 * cq + 1) * zs.length + 1) ≤ 2 * (zs.length + 1) * (cq + 1) := by nlinarith
  rw [r2Run_eq P B hR]
  simp only [r2Query, cost_bind, cost_tick, cost_pure]
  change _ + (_ + ((pvBest P _ l r (zs.map (pivOf P R a₀ ops))).cost + 0)) ≤ _
  omega

end RangeLIS.PivotAlg
