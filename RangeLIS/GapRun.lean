import RangeLIS.GapStep

/-!
# The list in its slots over a run: invariant, queries, number of moves
-/

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg

/-- The parameters fit: `2^H` leaves with `s` slots hold `n` elements at the density of the root. -/
structure Fits (n s H : ℕ) : Prop where
  cap : n ≤ 2 ^ H * (s - H)
  height : H ≤ s
  pos : 1 ≤ s

/-- `G` holds the list `xs`. -/
structure GInv (n s H : ℕ) (xs : List ℤ) (G : GapSt) : Prop where
  n_eq : G.n = n
  s_eq : G.s = s
  H_eq : G.H = H
  w_eq : G.w = 2 ^ H
  good : Good s H G.lay
  elems_eq : elems G.lay = xs
  len : xs.length ≤ n

theorem GInv.cnt {n s H : ℕ} {xs : List ℤ} {G : GapSt} (h : GInv n s H xs G) : G.lay.cnt = xs.length := by
  rw [h.good.cnt_eq, h.elems_eq]

theorem gapBuild_spec {n s H : ℕ} (hf : Fits n s H) {xs : List ℤ} (hx : xs.length ≤ n) :
    GInv n s H xs (gapBuild n s H xs).val ∧ pot s H (gapBuild n s H xs).val.lay = 0 ∧
      (gapBuild n s H xs).cost ≤ 3 * n + H + 2 + 4 * 2 ^ H := by
  obtain ⟨a1, a2, -, -, a5, a6⟩ := mkLay_spec (s := s) H xs.length xs le_rfl (hx.trans hf.cap)
  obtain ⟨b1, b2⟩ := powS_spec H
  simp only [gapBuild, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_lenL, cost_lenL, b2]
  exact ⟨⟨rfl, rfl, rfl, b1, a1, by rw [a2, List.take_length], hx⟩, a5, by omega⟩

theorem insertIdx_eq (y : ℤ) (l : List ℤ) : ∀ i ≤ l.length, l.insertIdx i y = l.take i ++ y :: l.drop i := by
  induction l with
  | nil => intro i hi; obtain rfl : i = 0 := by simpa using hi
           rfl
  | cons z l ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simpa using ih i (by simpa using hi)

theorem eraseIdx_eq (l : List ℤ) (i : ℕ) : l.eraseIdx i = l.take i ++ l.drop (i + 1) :=
  List.eraseIdx_eq_take_drop_succ l i

theorem length_applyOp {n : ℕ} {l : List ℤ} (h : l.length ≤ n) (o : Op) : (applyOp n l o).length ≤ n := by
  cases o with
  | ins i y =>
    simp only [applyOp]
    split_ifs with h1
    · have := List.length_insertIdx_le_succ (l := l) (i := i) (x := y); omega
    · exact h
  | del i => exact (List.eraseIdx_sublist (l := l) (k := i)).length_le.trans h

/-- **One operation.** -/
theorem gapStep_spec {n s H : ℕ} (hf : Fits n s H) {xs : List ℤ} {G : GapSt} (h : GInv n s H xs G) (o : Op) :
    let R := gapStep G o
    GInv n s H (applyOp n xs o) R.val.1 ∧ opsApply (slots s G.lay) R.val.2 = slots s R.val.1.lay ∧
      R.val.2.length + 2 * s * pot s H R.val.1.lay ≤ 2 * s * pot s H G.lay + (2 * H + 1) * s ∧
      R.cost ≤ 16 * R.val.2.length + H + 1 := by
  intro R
  have hc := h.cnt
  have hl' := length_applyOp h.len o
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have same : GInv n s H xs G := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  cases o with
  | ins i y =>
    have hR : R = gapStep G (.ins i y) := rfl
    simp only [gapStep, h1, h2, h3, h4, hc] at hR
    by_cases hi : xs.length < n ∧ i ≤ xs.length
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := insLay_spec y 0 i h5 (by omega) (by rw [hc]; exact hi.1.trans_le hf.cap)
      rw [if_pos hi] at hR
      rw [hR]
      simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨rfl, rfl, rfl, rfl, a1, ?_, hl'⟩, a4.apply, a5, by omega⟩
      rw [a2, h6, applyOp, if_pos hi.1, insertIdx_eq y xs i hi.2]
    · rw [if_neg hi] at hR
      rw [hR]
      simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]
      refine ⟨?_, rfl, by omega, by omega⟩
      have : applyOp n xs (.ins i y) = xs := by
        simp only [applyOp]
        split_ifs with h8
        · exact List.insertIdx_of_length_lt (by omega)
        · rfl
      rwa [this]
  | del i =>
    have hR : R = gapStep G (.del i) := rfl
    simp only [gapStep, h1, h2, h3, h4, hc] at hR
    by_cases hi : i < xs.length
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := delLay_spec 0 i h5 (by omega)
      rw [if_pos hi] at hR
      rw [hR]
      simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨rfl, rfl, rfl, rfl, a1, ?_, hl'⟩, a4.apply, ?_, by omega⟩
      · rw [a2, h6, applyOp, eraseIdx_eq]
      · have h8 := Nat.mul_le_mul_left (2 * s) a5
        have h9 : (2 * H + 1) * s = 2 * H * s + s := by ring
        omega
    · rw [if_neg hi] at hR
      rw [hR]
      simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]
      refine ⟨?_, rfl, by omega, by omega⟩
      have : applyOp n xs (.del i) = xs := List.eraseIdx_of_length_le (by omega)
      rwa [this]

theorem opsApply_append (a : Arr) (o o' : Moves) : opsApply a (o ++ o') = opsApply (opsApply a o) o' := by
  simp [opsApply]

/-- **All operations**: the list, the array, the number of assignments. -/
theorem gapRun_spec {n s H : ℕ} (hf : Fits n s H) : ∀ (ops : List Op) {xs : List ℤ} {G : GapSt}, GInv n s H xs G →
    GInv n s H (applyOps n xs ops) (gapRun G ops) ∧
      opsApply (slots s G.lay) (gapMoves G ops) = slots s (gapRun G ops).lay ∧
      (gapMoves G ops).length + 2 * s * pot s H (gapRun G ops).lay ≤ 2 * s * pot s H G.lay + ops.length * ((2 * H + 1) * s)
  | [], _, _, h => ⟨h, rfl, by simp [gapMoves, gapRun]⟩
  | o :: ops, xs, G, h => by
    obtain ⟨a1, a2, a3, -⟩ := gapStep_spec hf h o
    obtain ⟨b1, b2, b3⟩ := gapRun_spec hf ops a1
    refine ⟨b1, ?_, ?_⟩
    · rw [gapMoves, opsApply_append, a2]; exact b2
    · rw [gapMoves, List.length_append, List.length_cons, Nat.succ_mul ops.length]
      have : gapRun G (o :: ops) = gapRun (gapStep G o).val.1 ops := rfl
      rw [this]
      generalize 2 * s * pot s H (gapRun (gapStep G o).val.1 ops).lay = z1 at *
      generalize 2 * s * pot s H G.lay = z2 at *
      omega

theorem gapMoves_append (ops ops' : List Op) : ∀ G : GapSt,
    gapMoves G (ops ++ ops') = gapMoves G ops ++ gapMoves (gapRun G ops) ops' := by
  induction ops with
  | nil => intro G; rfl
  | cons o ops ih => intro G; rw [List.cons_append, gapMoves, ih, gapMoves, List.append_assoc]; rfl

/-! ### Queries -/

/-- **The slots of a query**: they are in the array, and between them lie the elements that are asked for. -/
theorem gapRange_spec {n s H : ℕ} {xs : List ℤ} {G : GapSt} (h : GInv n s H xs G) (l r : ℕ) :
    ((gapRange G l r).val = none ∧ listLis xs l r = 0 ∨ ∃ p q, (gapRange G l r).val = some (p, q) ∧ p ≤ q ∧
      q < (slots s G.lay).length ∧ rangeLis (slots s G.lay) p q = listLis xs l r) ∧ (gapRange G l r).cost ≤ 2 * H + 3 := by
  have hc := h.cnt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [gapRange, hc, h2, h4]
  by_cases hl : l ≤ r ∧ l < xs.length
  · rw [if_pos hl]
    obtain ⟨⟨A, x, B, a1, a2, a3⟩, a4⟩ := findLay_spec 0 l h5 (by omega)
    obtain ⟨⟨A', x', B', b1, b2, b3⟩, b4⟩ := findLay_spec 0 (min r (xs.length - 1)) h5 (by omega)
    simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, a3, b3, Nat.zero_add]
    refine ⟨Or.inr ⟨A.length, A'.length, rfl, ?_, by rw [b1]; simp, ?_⟩, by omega⟩
    all_goals
      set S := slots s G.lay
      set r' := min r (xs.length - 1) with hr'
      rw [h6] at a2 b2
      have hS : vals S = xs := by rw [← h6]; exact vals_slots s G.lay
      have e1 : S.take A.length = A := by rw [a1]; simp
      have e2 : S.take (A'.length + 1) = A' ++ [some x'] := by
        rw [b1, List.take_append, List.take_of_length_le (by omega)]; simp
      have e3 : vals (S.take (A'.length + 1)) = xs.take (r' + 1) := by
        have h8 : xs = xs.take r' ++ x' :: vals B' := by
          conv_lhs => rw [← hS, b1, vals_append, b2]
          rfl
        have h9 : (xs.take r').length = r' := by simp; omega
        rw [e2, vals_append, b2]
        conv_rhs => rw [h8, List.take_append, List.take_of_length_le (by omega), h9]
        simp [vals]
      have e4 : xs.take (r' + 1) = xs.take (r + 1) := by
        rcases Nat.lt_or_ge r xs.length with h8 | h8
        · rw [show r' = r by omega]
        · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · by_contra hlt
      have h8 : S.take (A'.length + 1) = (S.take A.length).take (A'.length + 1) := by
        rw [List.take_take, min_eq_left (by omega)]
      have h9 : (vals (S.take (A'.length + 1))).length ≤ (vals A).length := by
        rw [h8, e1]; exact ((List.take_sublist _ _).filterMap id).length_le
      rw [e3, a2, List.length_take, List.length_take] at h9
      omega
    · by_cases hpq : A.length ≤ A'.length + 1
      · have h8 : S.take (A'.length + 1) = A ++ seg S A.length (A'.length + 1) := by
          rw [seg]
          conv_lhs => rw [← List.take_append_drop A.length (S.take (A'.length + 1)), List.take_take, min_eq_left hpq, e1]
        have h9 : xs.take (r + 1) = xs.take l ++ vals (seg S A.length (A'.length + 1)) := by
          rw [← e4, ← e3, h8, vals_append, a2]
        rw [rangeLis, listLis, h9, List.drop_append, List.drop_eq_nil_of_le (by simp)]
        simp [show l - min l xs.length = 0 by omega]
      · exfalso
        have h8 : S.take (A'.length + 1) = (S.take A.length).take (A'.length + 1) := by
          rw [List.take_take, min_eq_left (by omega)]
        have h9 : (vals (S.take (A'.length + 1))).length ≤ (vals A).length := by
          rw [h8, e1]; exact ((List.take_sublist _ _).filterMap id).length_le
        rw [e3, a2, List.length_take, List.length_take] at h9
        omega
  · rw [if_neg hl]
    refine ⟨Or.inl ⟨rfl, ?_⟩, by simp only [cost_bind, cost_tick, cost_pure]; omega⟩
    have : (xs.take (r + 1)).drop l = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [listLis, this]; rfl

/-! ### The numbers -/

theorem two_le_lg (n : ℕ) : 2 ≤ lg n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  unfold lg; omega

theorem lg_le (n : ℕ) : lg n ≤ n + 2 := by
  have := Nat.log_lt_self 2 (x := n + 2) (by omega)
  unfold lg; omega

theorem slotH_le (n : ℕ) : slotH n ≤ lg n := by
  have : Nat.log 2 (n / lg n) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right ((Nat.div_le_self _ _).trans (by omega))
  unfold slotH; unfold lg at this ⊢; omega

theorem fits (n : ℕ) : Fits n (slotS n) (slotH n) := by
  have h1 := two_le_lg n
  have h2 := slotH_le n
  refine ⟨?_, by unfold slotS; omega, by unfold slotS; omega⟩
  have h3 : n / lg n < 2 ^ slotH n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h4 : n < (n / lg n + 1) * lg n := by
    have := Nat.lt_mul_div_succ n (show 0 < lg n by omega)
    rwa [Nat.mul_comm] at this
  calc n ≤ (n / lg n + 1) * lg n := h4.le
    _ ≤ 2 ^ slotH n * (slotS n - slotH n) := Nat.mul_le_mul h3 (by unfold slotS; omega)

theorem slotN_le (n : ℕ) : slotN n ≤ 4 * n + 4 * lg n := by
  have h0 := two_le_lg n
  have h1 : 2 ^ Nat.log 2 (n / lg n) ≤ n / lg n + 1 := by
    rcases Nat.eq_zero_or_pos (n / lg n) with h | h
    · rw [h]; simp
    · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  have h2 : lg n * (n / lg n) ≤ n := Nat.mul_div_le _ _
  calc slotN n = 4 * (lg n * 2 ^ Nat.log 2 (n / lg n)) := by unfold slotN slotS slotH; ring
    _ ≤ 4 * (lg n * (n / lg n + 1)) := by gcongr
    _ ≤ _ := by rw [Nat.mul_succ]; omega

theorem slotN_succ_le (n : ℕ) : slotN n + 1 ≤ 9 * (n + 1) := by
  have := slotN_le n; have := lg_le n; omega

theorem slotN_le' {n : ℕ} (h : 1 ≤ n) : slotN n ≤ 12 * n := by
  have h1 := slotN_le n
  have h2 : lg n ≤ 2 * n := by
    rcases Nat.lt_or_ge n 2 with h3 | h3
    · obtain rfl : n = 1 := by omega
      decide
    · have := lg_le n; omega
  omega

theorem lg_slotN (n : ℕ) : lg (slotN n) ≤ 3 * lg n := by
  have h1 := slotN_succ_le n
  have h2 := two_le_lg n
  have h3 : Nat.log 2 (slotN n + 2) ≤ Nat.log 2 (n + 2) + 4 := by
    have h4 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) ?_)
    calc slotN n + 2 < 16 * (n + 2) := by omega
      _ ≤ 16 * 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
      _ = _ := by rw [Nat.succ_eq_add_one, show Nat.log 2 (n + 2) + 4 + 1 = (Nat.log 2 (n + 2) + 1) + 4 by omega, pow_add]; ring
  unfold lg at h2 ⊢; omega

/-- Moves for one operation, amortised. -/
theorem perOp_le (n : ℕ) : (2 * slotH n + 1) * slotS n ≤ 5 * lg n ^ 2 := by
  have h1 := two_le_lg n
  have h2 := slotH_le n
  calc _ ≤ (2 * lg n + 1) * (2 * lg n) := by unfold slotS; gcongr
    _ ≤ _ := by nlinarith

theorem slotLen {n : ℕ} {xs : List ℤ} {G : GapSt} (h : GInv n (slotS n) (slotH n) xs G) :
    (slots (slotS n) G.lay).length = slotN n := h.good.length_slots

theorem cells_le {s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → t.cells + 4 ≤ t.cnt + 7 * 2 ^ j
  | 0, .leaf m xs, h => by have := h.1; simp only [Lay.cells, Lay.cnt]; omega
  | j + 1, .node m l r, h => by
    have h1 := cells_le h.2.2.1
    have h2 := cells_le h.2.2.2
    have h3 : (Lay.node m l r).cnt = l.cnt + r.cnt := h.1
    have h4 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    simp only [Lay.cells]; omega
  | 0, .node .., h => h.elim
  | j + 1, .leaf .., h => h.elim

end RangeLIS.Gap
