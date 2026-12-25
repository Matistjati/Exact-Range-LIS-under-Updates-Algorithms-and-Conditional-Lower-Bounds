import RangeLIS.TreeAlgTreeCost
import RangeLIS.BlockCapTree
import RangeLIS.BlockCapCostTree

/-!
# The transposed kernel tree with stored points: one assignment

* `fresh_spec`: the structure made from an array satisfies the invariant `Inv`, in `O((n + 1) log⁴ n)` steps;
* `leave_spec`, `come_spec`: the two phases of an assignment, with their amortised cost (`≤ phA`) and their worst case
  (`≤ phW`);
* `assign_spec`: an assignment keeps `Inv` for the new array. Either everything is made anew, and then the clock has
  reached the period, or the steps and the potential after are at most the potential before and `2 phA + 2`.
-/

namespace RangeLIS.TreeAlg

open Steps

/-- What is true of the tree at any time: right cells and kernels, and the shape. -/
structure TOK (τ n : ℕ) (t : KT) : Prop where
  ok : KTOK τ n t
  cells : Cells n (cellsT t)
  shape : Shape t
  top : top t ≤ n + 1

/-- The invariant of the structure for the current array `A`. -/
structure Inv (τ : ℕ) (A : Arr) (S : TreeCap) : Prop where
  arr : S.arr = A.toArray
  tree : TOK τ A.length S.tree
  mem : ∀ y : Pt, y ∈ cellsT S.tree ↔ get A y.1 = some y.2
  clock : S.clock < period τ A.length

/-! ### Everything made anew -/

/-- Making everything from an array, for each of `n + 1` cells and `log⁴ n`. -/
def cFresh : ℕ := cMk + 8

theorem fresh_spec (τ : ℕ) (A : Arr) : Inv τ A (fresh τ A.toArray).val ∧ (fresh τ A.toArray).val.clock = 0 ∧
    pot (price A.length) (fresh τ A.toArray).val.tree = 0 ∧
    (fresh τ A.toArray).cost ≤ cFresh * (A.length + 1) * lgn A.length ^ 4 := by
  have hpw := cellList_pw A 0 A.length
  have hnd := nodup_fst_of_strict hpw
  have hmem : ∀ y : Pt, y ∈ cellList A 0 A.length ↔ get A y.1 = some y.2 := fun y => by
    rw [mem_cellList]
    exact ⟨fun h => h.2, fun h => ⟨⟨Nat.zero_le _, by have := lt_of_get_some h; omega⟩, h⟩⟩
  have hlen : (cellList A 0 A.length).length ≤ A.length := by
    rw [← cellPts_val]; exact BlockCapCost.cellPts_length_le _ _ _
  have hperm := msort_perm keyLe (cellList A 0 A.length).length (cellList A 0 A.length)
  have hsort := msort_keyLe_pairwise _ (cellList A 0 A.length) le_rfl
  have hmc := msort_cost keyLe (cellList A 0 A.length).length (lgn A.length) (cellList A 0 A.length)
    (by have := lt_two_pow_lgn A.length; omega)
  have hv : (fresh τ A.toArray).val = ⟨A.toArray, (mkT τ A.length (cellList A 0 A.length).length
      (msort keyLe (cellList A 0 A.length).length (cellList A 0 A.length)).1).val, 0⟩ := by
    simp only [fresh, val_bind, val_lenL, val_ofPair, val_pure, cellPts_val, List.size_toArray]
  have hc : (fresh τ A.toArray).cost = 1 + (A.length + 1 + ((cellList A 0 A.length).length + 1 +
      ((msort keyLe (cellList A 0 A.length).length (cellList A 0 A.length)).2 +
        (mkT τ A.length (cellList A 0 A.length).length
          (msort keyLe (cellList A 0 A.length).length (cellList A 0 A.length)).1).cost))) := by
    simp only [fresh, cost_bind, cost_tick, val_lenL, cost_lenL, val_ofPair, cost_ofPair, cost_pure,
      cellPts_val, BlockCapCost.cellPts_cost, List.size_toArray, Nat.add_zero]
  generalize (msort keyLe (cellList A 0 A.length).length (cellList A 0 A.length)).1 = L at *
  have hL : Cells A.length L := by
    have hp : (L.map Prod.fst).Nodup := (hperm.map _).nodup_iff.2 hnd
    refine ⟨(hsort.and (List.Nodup.of_map _ hp)).imp fun h => lt_of_le_of_ne h.1 fun e => h.2 (key_inj e), hp,
      fun p hp => ?_⟩
    exact lt_of_get_some ((hmem p).1 (hperm.mem_iff.1 hp))
  have hl : L.length = (cellList A 0 A.length).length := hperm.length_eq
  obtain ⟨m1, m2⟩ := mkT_ok τ (cellList A 0 A.length).length L hL hl.le
  obtain ⟨s1, -, s3⟩ := mkT_shape τ A.length (cellList A 0 A.length).length L hl.le
  have hmk := mkT_cost τ hL hl.le
  rw [hv, hc]
  refine ⟨⟨rfl, ⟨m1, by rw [m2]; exact hL, s1, by rw [s3]; omega⟩, fun y => ?_, Nat.succ_pos _⟩, rfl,
    mkT_pot _ _ _ _ _, ?_⟩
  · rw [m2, hperm.mem_iff, hmem]
  · rw [hl] at hmk
    generalize (cellList A 0 A.length).length = k at *
    generalize A.length = n at *
    have h1 : cMk * (k + 1) * lgn n ^ 4 ≤ cMk * (n + 1) * lgn n ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h2 : (n + 1) * 1 ≤ (n + 1) * lgn n ^ 4 := Nat.mul_le_mul_left _ (one_le_lgn_pow n 4)
    have h3 : k * lgn n ≤ (n + 1) * lgn n ^ 4 :=
      Nat.mul_le_mul (by omega) (Nat.le_self_pow (by norm_num) _)
    have h4 : 4 * k * lgn n = 4 * (k * lgn n) := by ring
    have e1 : cFresh * (n + 1) * lgn n ^ 4 = cMk * (n + 1) * lgn n ^ 4 + 8 * ((n + 1) * lgn n ^ 4) := by
      unfold cFresh; ring
    omega

/-! ### The two phases of an assignment -/

/-- One phase, amortised. -/
def phA (τ n : ℕ) : ℕ := 5 * lgn n * (nodeC τ n + price n)

/-- One phase, worst case. -/
def phW (τ n : ℕ) : ℕ := 5 * lgn n * nodeC τ n + 3 * (n + 1) * price n

/-- What a phase does to the tree, whatever it does to the cells. -/
structure PhaseOK (τ n : ℕ) (t : KT) (r : Steps KT) : Prop where
  tree : TOK τ n r.val
  cost : r.cost + pot (price n) r.val ≤ pot (price n) t + phA τ n
  worst : r.cost ≤ phW τ n

theorem phaseOK_pure {τ n : ℕ} {t : KT} (h : TOK τ n t) : PhaseOK τ n t (pure t) :=
  ⟨h, by simp only [cost_pure, val_pure]; omega, Nat.zero_le _⟩

theorem phaseOK {τ n x : ℕ} {κ : Key} {o : Option Pt} {t : KT} (h : TOK τ n t) (e : Edit n x κ o (cellsT t)) :
    PhaseOK τ n t (phase τ n x κ o t) ∧ cellsT (phase τ n x κ o t).val = ed κ o (cellsT t) := by
  obtain ⟨h1, h2⟩ := phase_ok τ t h.ok h.cells e
  obtain ⟨s1, -, s3⟩ := phase_shape τ n x κ o t h.shape
  have hC := h.cells.edit e
  have hl := hC.length_le
  have hd := depth_le h.shape h.top
  have hw := wt_le_top t h.shape
  have ht := h.top
  refine ⟨⟨⟨h1, by rw [h2]; exact hC, s1, by omega⟩, ?_, ?_⟩, h2⟩
  · exact (phase_cost τ t h.ok h.shape h.cells e).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
  · refine (phase_cost_worst τ t h.ok h.shape h.cells e).trans ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

/-- The old value `o` leaves. -/
def leaveT (τ n x : ℕ) (o : Option ℤ) (t : KT) : Steps KT :=
  match o with
  | some w => phase τ n x (key (x, w)) none t
  | none => pure t

/-- The new value `v` comes. -/
def comeT (τ n x : ℕ) (v : Option ℤ) (t : KT) : Steps KT :=
  match v with
  | some w => phase τ n x (key (x, w)) (some (x, w)) t
  | none => pure t

theorem leave_spec {τ x : ℕ} {A : Arr} {t : KT} (hx : x < A.length) (h : TOK τ A.length t)
    (hm : ∀ y : Pt, y ∈ cellsT t ↔ get A y.1 = some y.2) :
    PhaseOK τ A.length t (leaveT τ A.length x (get A x) t) ∧
      ∀ y : Pt, y ∈ cellsT (leaveT τ A.length x (get A x) t).val ↔ get A y.1 = some y.2 ∧ y.1 ≠ x := by
  rcases hg : get A x with _ | w <;> simp only [leaveT]
  · refine ⟨phaseOK_pure h, fun y => ?_⟩
    rw [val_pure, hm]
    refine ⟨fun h => ⟨h, fun e => ?_⟩, fun h => h.1⟩
    rw [e, hg] at h; exact absurd h (by simp)
  · have hold : ∀ y : Pt, get A y.1 = some y.2 → y.1 = x → key y = key (x, w) := fun y hy hyx => by
      rw [hyx, hg, Option.some.injEq] at hy
      rw [show y = (x, w) from Prod.ext hyx hy.symm]
    obtain ⟨h1, h2⟩ := phaseOK h (x := x) (κ := key (x, w)) (o := none)
      ⟨hx, fun p hp => by rw [key_inj hp], fun p hp => by simp at hp, fun p hp hpx => ⟨rfl, hold p ((hm p).1 hp) hpx⟩⟩
    refine ⟨h1, fun y => ?_⟩
    rw [h2, mem_ed h.cells.inc, hm]
    simp only [Option.toList_none, List.not_mem_nil, or_false]
    exact and_congr_right fun hy => ⟨fun h3 h4 => h3 (hold y hy h4), fun h3 h4 => h3 (by rw [key_inj h4])⟩

theorem come_spec {τ x : ℕ} {A : Arr} {t : KT} (v : Option ℤ) (hx : x < A.length) (h : TOK τ A.length t)
    (hm : ∀ y : Pt, y ∈ cellsT t ↔ get A y.1 = some y.2 ∧ y.1 ≠ x) :
    PhaseOK τ A.length t (comeT τ A.length x v t) ∧
      ∀ y : Pt, y ∈ cellsT (comeT τ A.length x v t).val ↔ get (A.set x v) y.1 = some y.2 := by
  have hset : ∀ y : Pt, get (A.set x v) y.1 = some y.2 ↔
      (get A y.1 = some y.2 ∧ y.1 ≠ x) ∨ (v = some y.2 ∧ y.1 = x) := fun y => by
    by_cases hy : y.1 = x
    · rw [hy, get_set_same hx]; simp
    · rw [get_set_other A v (Ne.symm hy)]; simp [hy]
  rcases v with _ | w <;> simp only [comeT]
  · refine ⟨phaseOK_pure h, fun y => ?_⟩
    rw [val_pure, hm, hset]; simp
  · obtain ⟨h1, h2⟩ := phaseOK h (x := x) (κ := key (x, w)) (o := some (x, w))
      ⟨hx, fun p hp => by rw [key_inj hp], fun p hp => by rw [List.mem_singleton.1 hp],
        fun p hp hpx => absurd hpx ((hm p).1 hp).2⟩
    refine ⟨h1, fun y => ?_⟩
    rw [h2, mem_ed h.cells.inc, hm, hset]
    simp only [Option.toList_some, List.mem_singleton, Option.some.injEq]
    constructor
    · rintro (h3 | rfl)
      · exact Or.inl h3.1
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (h3 | ⟨h3, h4⟩)
      · exact Or.inl ⟨h3, fun h5 => h3.2 (by rw [key_inj h5])⟩
      · exact Or.inr (Prod.ext h4 h3.symm)

/-! ### One assignment -/

theorem getD_toArray (A : Arr) (x : ℕ) : A.toArray.getD x none = get A x := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  unfold get
  cases A[x]? <;> rfl

theorem tcAssign_eq (τ : ℕ) (S : TreeCap) (x : ℕ) (v : Option ℤ) : tcAssign τ S x v = (do
    tick
    let A ← writeA S.arr x v
    if period τ A.size ≤ S.clock + 1 then fresh τ A
    else if x < A.size then do
      let t ← leaveT τ A.size x (S.arr.getD x none) S.tree
      let t' ← comeT τ A.size x v t
      return ⟨A, t', S.clock + 1⟩
    else return ⟨A, S.tree, S.clock + 1⟩) := by
  unfold tcAssign leaveT comeT
  cases S.arr.getD x none <;> cases v <;> rfl

/-- **One assignment.** -/
theorem assign_spec {τ : ℕ} {A : Arr} {S : TreeCap} (h : Inv τ A S) (x : ℕ) (v : Option ℤ) :
    Inv τ (A.set x v) (tcAssign τ S x v).val ∧
    ((period τ A.length ≤ S.clock + 1 ∧ (tcAssign τ S x v).val.clock = 0 ∧
        pot (price A.length) (tcAssign τ S x v).val.tree = 0 ∧
        (tcAssign τ S x v).cost ≤ cFresh * (A.length + 1) * lgn A.length ^ 4 + 2) ∨
      ((tcAssign τ S x v).val.clock = S.clock + 1 ∧
        (tcAssign τ S x v).cost + pot (price A.length) (tcAssign τ S x v).val.tree ≤
          pot (price A.length) S.tree + (2 * phA τ A.length + 2) ∧
        (tcAssign τ S x v).cost ≤ 2 * phW τ A.length + 2)) := by
  have hlen : (A.set x v).length = A.length := List.length_set ..
  have hsz : (S.arr.setIfInBounds x v).size = A.length := by rw [h.arr]; simp
  have harr : S.arr.setIfInBounds x v = (A.set x v).toArray := by rw [h.arr]; simp
  have hget : S.arr.getD x none = get A x := by rw [h.arr, getD_toArray]
  rw [tcAssign_eq]
  simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, hsz, hget]
  rw [harr]
  by_cases h1 : period τ A.length ≤ S.clock + 1
  · obtain ⟨f1, f2, f3, f4⟩ := fresh_spec τ (A.set x v)
    rw [hlen] at f3 f4
    simp only [ite_eq_left h1]
    exact ⟨f1, Or.inl ⟨h1, f2, f3, by omega⟩⟩
  · by_cases h2 : x < A.length
    · obtain ⟨p1, m1⟩ := leave_spec h2 h.tree h.mem
      obtain ⟨p2, m2⟩ := come_spec v h2 p1.tree m1
      simp only [ite_eq_right h1, ite_eq_left h2, val_bind, cost_bind, val_pure, cost_pure]
      have := p1.cost
      have := p2.cost
      have := p1.worst
      have := p2.worst
      exact ⟨⟨rfl, by rw [hlen]; exact p2.tree, m2, by rw [hlen]; exact not_le.1 h1⟩,
        Or.inr ⟨trivial, by omega, by omega⟩⟩
    · have hA : A.set x v = A := List.set_eq_of_length_le (by omega)
      simp only [ite_eq_right h1, ite_eq_right h2, val_pure, cost_pure]
      exact ⟨⟨rfl, by rw [hlen]; exact h.tree, by rw [hA]; exact h.mem, by rw [hlen]; exact not_le.1 h1⟩,
        Or.inr ⟨trivial, by omega, by omega⟩⟩

end RangeLIS.TreeAlg
