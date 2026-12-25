import RangeLIS.TreeAlgTreeBal

/-!
# The transposed kernel tree with stored points: steps of a phase

`P = price n` (`O(log⁴ n)`) pays for making anew one cell of a tree, `N = nodeC τ n` (`O(min(τ, n) log³ n)`) for one
node on the way back of a phase.
* `mkT_cost`, `remake_cost`: a tree of `m` cells is made in `O((m + 1) log⁴ n)` steps;
* `phase_cost`: with the potential `pot P t = Σ c P` over the nodes, the steps of a phase and the potential after it
  are at most the potential before it and `(depth + 1)(N + P)`. A node is made anew only if `m < 4 (c + 1)`, so its
  potential pays for it;
* `phase_cost_worst`: a phase takes at most `depth · N + (weight + 1) P` steps.
-/

namespace RangeLIS.TreeAlg

open Steps

/-! ### Making a tree -/

theorem one_le_lgn_pow (n k : ℕ) : 1 ≤ lgn n ^ k := Nat.one_le_pow _ _ (by have := lgn_ge_two n; omega)

/-- If a node of `m` cells costs at most `A (m + 1)`, a tree of `m ≤ 2^e` cells costs at most `A (2 m e + 2 m + 1)`. -/
theorem mkT_cost_aux (τ : ℕ) {n A : ℕ}
    (hA : ∀ L : List Pt, Cells n L → (mkStore τ n L).cost + 2 * L.length + 4 ≤ A * (L.length + 1)) :
    ∀ (f e : ℕ) (L : List Pt), Cells n L → L.length ≤ f → L.length ≤ 2 ^ e →
      (mkT τ n f L).cost ≤ A * (2 * (L.length * e) + 2 * L.length + 1)
  | 0, e, L, hL, hf, _ => by
    have h0 : L.length = 0 := by omega
    have := hA L hL
    simp only [h0, mkT, cost_bind, cost_tick, cost_pure] at this ⊢
    omega
  | f + 1, e, L, hL, hf, he => by
    have hS := hA L hL
    rcases Nat.lt_or_ge L.length 2 with h | h
    · rw [(mkT_leaf τ n f (by omega : L.length ≤ 1)).2]
      have h2 : A * (L.length + 1) ≤ A * (2 * (L.length * e) + 2 * L.length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · obtain _ | e := e
      · rw [pow_zero] at he; omega
      obtain ⟨q, b, -, -, hv⟩ := mkT_node τ n f h
      have la : (L.take (L.length / 2)).length = L.length / 2 := by rw [List.length_take]; omega
      have lb : (L.drop (L.length / 2)).length = L.length - L.length / 2 := List.length_drop ..
      rw [pow_succ] at he
      have ha := mkT_cost_aux τ hA f e _ (hL.sub (List.take_sublist (L.length / 2) L)) (by omega) (by omega)
      have hb := mkT_cost_aux τ hA f e _ (hL.sub (List.drop_sublist (L.length / 2) L)) (by omega) (by omega)
      rw [hv]
      rw [la] at ha
      rw [lb] at hb
      obtain ⟨k, hk⟩ : ∃ k, L.length = L.length / 2 + k := ⟨L.length - L.length / 2, by omega⟩
      have hk' : L.length - L.length / 2 = k := by omega
      have hj : L.length / 2 ≤ k := by omega
      rw [hk'] at hb
      generalize L.length / 2 = j at *
      have h3 : A * (L.length + 1) + A * (2 * (j * e) + 2 * j + 1) + A * (2 * (k * e) + 2 * k + 1) ≤
          A * (2 * (L.length * (e + 1)) + 2 * L.length + 1) := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        have e1 : L.length * (e + 1) = j * e + k * e + L.length := by rw [hk]; ring
        omega
      omega

/-- Making a tree of `m` cells, for each of `m + 1` cells and `log⁴ n`. -/
def cMk : ℕ := 3 * (cStore + 4)

theorem mkT_cost (τ : ℕ) {n f : ℕ} {L : List Pt} (hL : Cells n L) (hf : L.length ≤ f) :
    (mkT τ n f L).cost ≤ cMk * (L.length + 1) * lgn n ^ 4 := by
  have hA : ∀ L : List Pt, Cells n L →
      (mkStore τ n L).cost + 2 * L.length + 4 ≤ (cStore + 4) * lgn n ^ 3 * (L.length + 1) := fun L hL => by
    have hS := (mkStore_spec τ hL.pos hL.lt).2
    have h2 : (L.length + 1) * 1 ≤ (L.length + 1) * lgn n ^ 3 := Nat.mul_le_mul_left _ (one_le_lgn_pow n 3)
    have e1 : (cStore + 4) * lgn n ^ 3 * (L.length + 1) =
        cStore * (L.length + 1) * lgn n ^ 3 + 4 * ((L.length + 1) * lgn n ^ 3) := by ring
    omega
  have h1 := hL.length_le
  have h2 := lt_two_pow_lgn n
  refine (mkT_cost_aux τ hA f (lgn n) L hL hf (by omega)).trans ?_
  have h3 : 2 * (L.length * lgn n) + 2 * L.length + 1 ≤ 3 * ((L.length + 1) * lgn n) := by
    have h4 := Nat.mul_le_mul_left L.length (lgn_ge_two n)
    have h5 := lgn_ge_two n
    have h6 : (L.length + 1) * lgn n = L.length * lgn n + lgn n := Nat.succ_mul _ _
    omega
  calc (cStore + 4) * lgn n ^ 3 * (2 * (L.length * lgn n) + 2 * L.length + 1)
      ≤ (cStore + 4) * lgn n ^ 3 * (3 * ((L.length + 1) * lgn n)) := Nat.mul_le_mul_left _ h3
    _ = cMk * (L.length + 1) * lgn n ^ 4 := by unfold cMk; ring

theorem editL_cost (κ : Key) (o : Option Pt) : ∀ L, (editL κ o L).cost ≤ L.length + 1
  | [] => le_rfl
  | p :: L => by
    have := editL_cost κ o L
    simp only [editL, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
    split_ifs <;> omega

theorem remake_cost (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {L : List Pt} (h : Cells n L) (e : Edit n x κ o L) :
    (remake τ n κ o L).cost ≤ (cMk + 2) * (L.length + 2) * lgn n ^ 4 := by
  have h1 := editL_cost κ o L
  have h2 : (editL κ o L).val.length ≤ L.length + 1 := ed_length κ o L
  have h3 : (mkT τ n (editL κ o L).val.length (editL κ o L).val).cost ≤
      cMk * ((editL κ o L).val.length + 1) * lgn n ^ 4 := mkT_cost τ (h.edit e) le_rfl
  have h4 : cMk * ((editL κ o L).val.length + 1) * lgn n ^ 4 ≤ cMk * (L.length + 2) * lgn n ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h5 : (L.length + 2) * 1 ≤ (L.length + 2) * lgn n ^ 4 := Nat.mul_le_mul_left _ (one_le_lgn_pow n 4)
  have e1 : (cMk + 2) * (L.length + 2) * lgn n ^ 4 =
      cMk * (L.length + 2) * lgn n ^ 4 + 2 * ((L.length + 2) * lgn n ^ 4) := by ring
  have h6 := h3.trans h4
  simp only [remake, cost_bind, cost_tick, val_lenL, cost_lenL]
  omega

/-! ### The potential, and one phase -/

/-- The price of one cell of a tree made anew; it is paid by the phases before. -/
def price (n : ℕ) : ℕ := 5 * (cMk + 4) * lgn n ^ 4

/-- One node on the way back. -/
def nodeC (τ n : ℕ) : ℕ := 1 + cNode * (min τ n + 1) * lgn n ^ 3

/-- What the phases since the nodes were made have paid. -/
def pot (P : ℕ) : KT → ℕ
  | .leaf _ _ => 0
  | .node _ _ c _ l r => c * P + pot P l + pot P r

theorem mkT_pot (P τ n : ℕ) : ∀ (f : ℕ) (L : List Pt), pot P (mkT τ n f L).val = 0
  | 0, _ => rfl
  | f + 1, L => by
    rcases Nat.lt_or_ge L.length 2 with h | h
    · rw [(mkT_leaf τ n f (by omega : L.length ≤ 1)).1]; rfl
    · obtain ⟨q, b, -, hv, -⟩ := mkT_node τ n f h
      rw [hv]
      simp only [pot, mkT_pot P τ n f, Nat.zero_mul, Nat.add_zero]

theorem remake_pot (P τ n : ℕ) (κ : Key) (o : Option Pt) (L : List Pt) : pot P (remake τ n κ o L).val = 0 := by
  simp only [remake, val_bind]
  exact mkT_pot P τ n _ _

/-- A leaf made anew. -/
theorem leaf_cost (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {S : KS} {p : Option Pt}
    (hC : Cells n (cellsT (.leaf S p))) (he : Edit n x κ o (cellsT (.leaf S p))) :
    (phase τ n x κ o (.leaf S p)).cost ≤ price n := by
  have h1 := remake_cost τ hC he
  have h2 : (cellsT (.leaf S p)).length ≤ 1 := cells_le_leaves (.leaf S p)
  have h3 : (cMk + 2) * ((cellsT (.leaf S p)).length + 2) * lgn n ^ 4 ≤ (cMk + 2) * 3 * lgn n ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h4 := one_le_lgn_pow n 4
  have e1 : price n = (cMk + 2) * 3 * lgn n ^ 4 + (2 * cMk + 14) * lgn n ^ 4 := by unfold price; ring
  have h5 : 14 * 1 ≤ (2 * cMk + 14) * lgn n ^ 4 := Nat.mul_le_mul (by omega) h4
  simp only [phase, cost_bind, cost_tick, consO_eq, List.append_nil]
  simp only [cellsT] at h1 h3
  omega

/-- A node made anew after `c` phases. -/
theorem remade_cost (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {S : KS} {m c : ℕ} {q : Key} {l r : KT}
    (hC : Cells n (cellsT (.node S m c q l r))) (he : Edit n x κ o (cellsT (.node S m c q l r)))
    (hs : Shape (.node S m c q l r)) (h : m < 4 * (c + 1)) :
    1 + (flatT (.node S m c q l r) []).cost + (remake τ n κ o (cellsT (.node S m c q l r))).cost ≤
      (c + 1) * price n := by
  have h1 := remake_cost τ hC he
  have h2 := flatT_cost (.node S m c q l r) []
  have h3 := leaves_le _ hs
  have h4 := cells_le_leaves (.node S m c q l r)
  rw [wt_node] at h3
  generalize (cellsT (.node S m c q l r)).length = k at *
  generalize leavesT (.node S m c q l r) = j at *
  have h5 : (cMk + 2) * (k + 2) * lgn n ^ 4 ≤ (cMk + 2) * (5 * (c + 1)) * lgn n ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h6 : (c + 1) * 1 ≤ (c + 1) * lgn n ^ 4 := Nat.mul_le_mul_left _ (one_le_lgn_pow n 4)
  have e1 : (c + 1) * price n = (cMk + 2) * (5 * (c + 1)) * lgn n ^ 4 + 10 * ((c + 1) * lgn n ^ 4) := by
    unfold price; ring
  omega

/-- The kept node of a phase that goes down, in its two forms. -/
theorem kept_left (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {S : KS} {m c : ℕ} {q : Key} {l r : KT}
    (hT : KTOK τ n (.node S m c q l r)) (hC : Cells n (cellsT (.node S m c q l r)))
    (he : Edit n x κ o (cellsT (.node S m c q l r))) (h : κ < q) :
    1 + (nodeStep τ n (x + 1) S (phase τ n x κ o l).val.ker r.ker).cost ≤ nodeC τ n := by
  obtain ⟨hS, hl, hr, hTl, hTr⟩ := hT
  have sl : (cellsT l).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_left _ _
  obtain ⟨i1, i2⟩ := phase_ok τ l hTl (hC.sub sl) (he.sub sl)
  exact Nat.add_le_add_left (node_spec τ hC he (ed_left o h hr _) hS (by rw [← i2]; exact i1.ker) hTr.ker).2 1

theorem kept_right (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {S : KS} {m c : ℕ} {q : Key} {l r : KT}
    (hT : KTOK τ n (.node S m c q l r)) (hC : Cells n (cellsT (.node S m c q l r)))
    (he : Edit n x κ o (cellsT (.node S m c q l r))) (h : ¬ κ < q) :
    1 + (nodeStep τ n (x + 1) S l.ker (phase τ n x κ o r).val.ker).cost ≤ nodeC τ n := by
  obtain ⟨hS, hl, hr, hTl, hTr⟩ := hT
  have sr : (cellsT r).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_right _ _
  obtain ⟨i1, i2⟩ := phase_ok τ r hTr (hC.sub sr) (he.sub sr)
  exact Nat.add_le_add_left
    (node_spec τ hC he (ed_right o (not_lt.1 h) _ _ hl) hS hTl.ker (by rw [← i2]; exact i1.ker)).2 1

/-- **A phase, amortised.** -/
theorem phase_cost (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} : ∀ t : KT, KTOK τ n t → Shape t →
    Cells n (cellsT t) → Edit n x κ o (cellsT t) →
    (phase τ n x κ o t).cost + pot (price n) (phase τ n x κ o t).val ≤
      pot (price n) t + (depthT t + 1) * (nodeC τ n + price n)
  | .leaf S p, _, _, hC, he => by
    have h1 := leaf_cost τ hC he
    have h2 : pot (price n) (phase τ n x κ o (.leaf S p)).val = 0 := by
      simp only [phase, val_bind]; exact remake_pot _ _ _ _ _ _
    rw [h2]
    simp only [depthT, Nat.zero_add, Nat.one_mul]
    omega
  | .node S m c q l r, hT, hs, hC, he => by
    have sl : (cellsT l).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_left _ _
    have sr : (cellsT r).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_right _ _
    by_cases h1 : m < 4 * (c + 1)
    · have h2 := remade_cost τ hC he hs h1
      simp only [phase, val_bind, cost_bind, cost_tick, ite_eq_left h1, flatT_val, List.append_nil,
        remake_pot]
      have h3 : 1 * (nodeC τ n + price n) ≤ (depthT (.node S m c q l r) + 1) * (nodeC τ n + price n) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h2
      simp only [pot]
      omega
    · have hd : ∀ d, d ≤ max (depthT l) (depthT r) → (d + 1) * (nodeC τ n + price n) + (nodeC τ n + price n) ≤
          (depthT (.node S m c q l r) + 1) * (nodeC τ n + price n) := fun d hd => by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by simp only [depthT]; omega)
      have e1 : (c + 1) * price n = c * price n + price n := Nat.succ_mul _ _
      by_cases h2 : κ < q
      · have h3 := kept_left τ hT hC he h2
        have ih := phase_cost τ l hT.2.2.2.1 hs.2.2.2.2.2.1 (hC.sub sl) (he.sub sl)
        have h4 := hd _ (le_max_left _ _)
        simp only [phase, val_bind, cost_bind, cost_tick, ite_eq_right h1, ite_eq_left h2, val_pure,
          cost_pure, pot]
        omega
      · have h3 := kept_right τ hT hC he h2
        have ih := phase_cost τ r hT.2.2.2.2 hs.2.2.2.2.2.2 (hC.sub sr) (he.sub sr)
        have h4 := hd _ (le_max_right _ _)
        simp only [phase, val_bind, cost_bind, cost_tick, ite_eq_right h1, ite_eq_right h2, val_pure,
          cost_pure, pot]
        omega

/-- **A phase, worst case.** -/
theorem phase_cost_worst (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} : ∀ t : KT, KTOK τ n t → Shape t →
    Cells n (cellsT t) → Edit n x κ o (cellsT t) →
    (phase τ n x κ o t).cost ≤ depthT t * nodeC τ n + (wt t + 1) * price n
  | .leaf S p, _, _, hC, he => by
    have h1 := leaf_cost τ hC he
    simp only [depthT, wt_leaf]
    omega
  | .node S m c q l r, hT, hs, hC, he => by
    have sl : (cellsT l).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_left _ _
    have sr : (cellsT r).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_right _ _
    by_cases h1 : m < 4 * (c + 1)
    · have h2 := remade_cost τ hC he hs h1
      have h3 : (c + 1) * price n ≤ (m + c + 1) * price n := Nat.mul_le_mul_right _ (by omega)
      simp only [phase, cost_bind, cost_tick, ite_eq_left h1, flatT_val, List.append_nil, wt_node]
      omega
    · obtain ⟨g1, g2, g3, g4, g5, hl, hr⟩ := hs
      have hd : ∀ d w, d ≤ max (depthT l) (depthT r) → w ≤ m + c →
          nodeC τ n + (d * nodeC τ n + (w + 1) * price n) ≤
          depthT (.node S m c q l r) * nodeC τ n + (m + c + 1) * price n := fun d w hd hw => by
        have h5 : (d + 1) * nodeC τ n ≤ depthT (.node S m c q l r) * nodeC τ n :=
          Nat.mul_le_mul_right _ (by simp only [depthT]; omega)
        have h6 : (w + 1) * price n ≤ (m + c + 1) * price n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h5
        omega
      by_cases h2 : κ < q
      · have h3 := kept_left τ hT hC he h2
        have ih := phase_cost_worst τ l hT.2.2.2.1 hl (hC.sub sl) (he.sub sl)
        have h4 := hd _ (wt l) (le_max_left _ _) (by omega)
        simp only [phase, cost_bind, cost_tick, ite_eq_right h1, ite_eq_left h2, cost_pure, wt_node]
        omega
      · have h3 := kept_right τ hT hC he h2
        have ih := phase_cost_worst τ r hT.2.2.2.2 hr (hC.sub sr) (he.sub sr)
        have h4 := hd _ (wt r) (le_max_right _ _) (by omega)
        simp only [phase, cost_bind, cost_tick, ite_eq_right h1, ite_eq_right h2, cost_pure, wt_node]
        omega

end RangeLIS.TreeAlg
