import DynLIS.PrefixQuery
import DynLIS.CorrectnessPC
import DynLIS.CostC

/-!
# Proof machinery for Theorem P and Lemma P.0

Not trusted: every statement here is a step towards the statements of
`PrefixQueryCorrect.lean`. `OKState` is the invariant (I) of PREFIX.md §2 for the path-copying
model: `Inv` (stored `Finset` tails exact), `TreeInv` (probe trees exact) and `TTRel` (tails
trees hold the `Finset` tails).
-/

namespace DynLIS

open _root_.Ordnode

/-- Invariant of the path-copying model between phases. -/
structure OKState (rs : RState) : Prop where
  inv : Inv rs.ts.s
  tree : TreeInv rs.ts
  tt : TTRel rs.tt rs.ts.s.tails

theorem report_eq_lis' {s : State} (h : Inv s) : s.count = lis (vals s.arr) :=
  report_eq_lis h

theorem inv_initSO (a : Arr) (b : ℕ) (hb : 0 < b) : Inv (initSO a b) := by
  refine ⟨hb, by simp [initSO, numBlocks], ?_, ?_, rfl⟩
  · intro k hk
    simp only [initSO, numBlocks] at hk ⊢
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)]
    simp
  · intro v hv
    simp only [initSO] at hv ⊢
    exact List.mem_toFinset.2 hv

theorem ok_initO (a : Arr) (b : ℕ) (hb : 0 < b) : OKState (initO a b) := by
  refine ⟨inv_initSO a b hb, ⟨by simp [initO], ?_⟩, ⟨by simp [initO], fun k => ?_⟩⟩
  · intro j hj hjK
    simp only [initO] at hjK ⊢
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [ite_eq_right (by omega)]
    exact treeOK_buildTree _ _
  · simp only [initO]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases (initSO a b).tails[k]? with
    | none => exact ⟨valid_nil, rfl⟩
    | some T =>
      obtain ⟨h1, h2⟩ := buildFold_spec (T.sort (· ≤ ·)) _ valid_nil
      refine ⟨h1, ?_⟩
      simp only [Option.map_some, Option.getD_some]
      rw [h2, Finset.sort_toFinset, tset_nil, Finset.union_empty]

/-- `W` is ghost bookkeeping: replacing it by any superset of the live values keeps the
invariant. -/
theorem ok_withW {rs : RState} (h : OKState rs) (W : Finset ℤ)
    (hW : ∀ v ∈ vals rs.ts.s.arr, v ∈ W) : OKState (withW rs W) :=
  ⟨⟨h.inv.hb, h.inv.len, h.inv.tails, hW, h.inv.count⟩, ⟨h.tree.len, h.tree.ok⟩, h.tt⟩

/-- One phase of the path-copying model under the hypotheses of `phase_spec_aux`. -/
theorem phaseR_ok (rs : RState) (x : ℕ) (new : Option ℤ) (y : ℤ) (del : Bool) (h : OKState rs)
    (hx : x < rs.ts.s.arr.length) (hdel : new.isNone = del)
    (hnew : rs.ts.s.arr.set x new =
      if del then rs.ts.s.arr.set x none else rs.ts.s.arr.set x (some y))
    (hold : ∀ n, patience (vals (rs.ts.s.arr.take n)) = oldT del rs.ts.s.arr x y n)
    (hWhi : ∀ v ∈ vals (rs.ts.s.arr.set x (some y)), v ∈ rs.ts.s.W)
    (hWlo : ∀ v ∈ vals (rs.ts.s.arr.set x none), v ∈ rs.ts.s.W) :
    OKState (phaseR rs x new).1 ∧ (phaseR rs x new).1.ts.s.arr = rs.ts.s.arr.set x new ∧
      (phaseR rs x new).1.ts.s.W = rs.ts.s.W := by
  have e : (phaseR rs x new).1.ts = (phaseT rs.ts x new).1 :=
    phaseR_ts rs x new (h.tt.2 _).1 (h.tt.2 _).2 (tails_succ_of_inv h.inv hx)
  obtain ⟨e1s, htree'⟩ := phaseT_spec rs.ts rs.ts.s rfl x new y del h.inv h.tree hx hdel hnew
    hold hWhi hWlo
  obtain ⟨hinv', harr, hW⟩ := phase_spec_aux rs.ts.s x new y del h.inv hx hdel hnew hold hWhi hWlo
  have es : (phaseR rs x new).1.ts.s = (phase rs.ts.s x new).1 := by rw [e, e1s]
  refine ⟨⟨es ▸ hinv', e ▸ htree', phaseR_ttRel rs x new h.tt⟩, ?_, ?_⟩
  · rw [es, harr]
  · rw [es, hW]

theorem set_none_of_getD {a : Arr} {x : ℕ} (h : a.getD x none = none) : a.set x none = a := by
  by_cases hx : x < a.length
  · rw [List.getD_eq_getElem _ _ hx] at h
    rw [← h, List.set_getElem_self]
  · exact List.set_eq_of_length_le (Nat.le_of_not_lt hx)

/-- The first half of an assignment keeps the invariant; afterwards slot `x` is absent and a
value `y` is in `W`. -/
theorem phase1O_spec (rs : RState) (x : ℕ) (y : Option ℤ) (h : OKState rs) :
    OKState (phase1O rs x y) ∧ (phase1O rs x y).ts.s.arr = rs.ts.s.arr.set x none ∧
      ∀ v, y = some v → v ∈ (phase1O rs x y).ts.s.W := by
  -- the state after `y` joined `W`
  obtain ⟨rs0, hrs0, h0, harr0, hW0, hy0⟩ : ∃ rs0 : RState,
      rs0 = (match y with
        | some v => withW rs (insert v rs.ts.s.W)
        | none => rs) ∧ OKState rs0 ∧ rs0.ts.s.arr = rs.ts.s.arr ∧
        (∀ v ∈ rs.ts.s.W, v ∈ rs0.ts.s.W) ∧ ∀ v, y = some v → v ∈ rs0.ts.s.W := by
    cases y with
    | none => exact ⟨rs, rfl, h, rfl, fun _ hv => hv, fun _ hv => by simp at hv⟩
    | some v =>
      refine ⟨_, rfl, ok_withW h _ fun u hu => Finset.mem_insert_of_mem (h.inv.hW u hu), rfl,
        fun u hu => Finset.mem_insert_of_mem hu, fun u hu => ?_⟩
      rw [Option.some.injEq] at hu
      subst hu
      exact Finset.mem_insert_self _ _
  have hdef : phase1O rs x y =
      if (rs.ts.s.arr.getD x none).isSome then (phaseR rs0 x none).1 else rs0 := by
    rw [hrs0]; rfl
  rw [hdef]
  cases hold : rs.ts.s.arr.getD x none with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h0, by rw [harr0, set_none_of_getD hold], hy0⟩
  | some y0 =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hx : x < rs.ts.s.arr.length := by
      by_contra hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hx)] at hold
      simp at hold
    have hx0 : x < rs0.ts.s.arr.length := harr0 ▸ hx
    have hself : rs0.ts.s.arr.set x (some y0) = rs0.ts.s.arr := by
      rw [harr0]
      rw [List.getD_eq_getElem _ _ hx] at hold
      rw [← hold, List.set_getElem_self]
    obtain ⟨h1, harr1, hW1⟩ := phaseR_ok rs0 x none y0 true h0 hx0 rfl (by simp)
      (fun n => by simp [oldT, tHi, hself])
      (fun v hv => by rw [hself] at hv; exact h0.inv.hW v hv)
      (fun v hv => h0.inv.hW v (mem_vals_set_none hv))
    exact ⟨h1, by rw [harr1, harr0], fun v hv => by rw [hW1]; exact hy0 v hv⟩

theorem updateO_spec (rs : RState) (x : ℕ) (y : Option ℤ) (h : OKState rs) :
    OKState (updateO rs x y) ∧ (updateO rs x y).ts.s.arr = rs.ts.s.arr.set x y := by
  unfold updateO
  split_ifs with hx
  · obtain ⟨h1, harr1, hy1⟩ := phase1O_spec rs x y h
    set rs1 := phase1O rs x y with hrs1
    have hx1 : x < rs1.ts.s.arr.length := by rw [harr1]; simpa using hx
    unfold phase2O
    cases y with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ok_withW h1 _ fun v hv => List.mem_toFinset.2 hv, harr1⟩
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte]
      obtain ⟨h2, harr2, -⟩ := phaseR_ok rs1 x (some v) v false h1 hx1 rfl (by simp)
        (fun n => by simp [oldT, tLo, harr1, List.set_set])
        (fun u hu => by
          rcases mem_vals_set_some hu with hu | rfl
          · exact h1.inv.hW u hu
          · exact hy1 u rfl)
        (fun u hu => h1.inv.hW u (mem_vals_set_none hu))
      refine ⟨ok_withW h2 _ fun u hu => List.mem_toFinset.2 hu, ?_⟩
      change (phaseR rs1 x (some v)).1.ts.s.arr = _
      rw [harr2, harr1, List.set_set]
  · exact ⟨h, (List.set_eq_of_length_le (Nat.le_of_not_lt hx)).symm⟩

theorem runO_spec (ops : List (ℕ × Option ℤ)) : ∀ rs : RState, OKState rs →
    OKState (runO rs ops) ∧ (runO rs ops).ts.s.arr = applyOpsO rs.ts.s.arr ops := by
  induction ops with
  | nil => exact fun rs h => ⟨h, rfl⟩
  | cons o ops ih =>
    intro rs h
    obtain ⟨h1, h2⟩ := updateO_spec rs o.1 o.2 h
    obtain ⟨h3, h4⟩ := ih (updateO rs o.1 o.2) h1
    refine ⟨h3, ?_⟩
    rw [show runO rs (o :: ops) = runO (updateO rs o.1 o.2) ops from rfl, h4, h2]
    rfl

theorem phaseR_b (rs : RState) (x : ℕ) (new : Option ℤ) :
    (phaseR rs x new).1.ts.s.b = rs.ts.s.b := rfl

theorem phase1O_b (rs : RState) (x : ℕ) (y : Option ℤ) :
    (phase1O rs x y).ts.s.b = rs.ts.s.b := by
  unfold phase1O
  cases y <;> simp only <;> split_ifs <;> rfl

theorem updateO_b (rs : RState) (x : ℕ) (y : Option ℤ) :
    (updateO rs x y).ts.s.b = rs.ts.s.b := by
  unfold updateO
  split_ifs
  · unfold phase2O
    split_ifs
    · exact (phaseR_b _ x y).trans (phase1O_b rs x y)
    · exact phase1O_b rs x y
  · rfl

theorem runO_b (ops : List (ℕ × Option ℤ)) : ∀ rs : RState,
    (runO rs ops).ts.s.b = rs.ts.s.b := by
  induction ops with
  | nil => intro rs; rfl
  | cons o ops ih =>
    intro rs
    change (runO (updateO rs o.1 o.2) ops).ts.s.b = rs.ts.s.b
    rw [ih, updateO_b]

theorem length_applyOpsO (ops : List (ℕ × Option ℤ)) : ∀ a : Arr,
    (applyOpsO a ops).length = a.length := by
  induction ops with
  | nil => intro a; rfl
  | cons o ops ih =>
    intro a
    change (applyOpsO (a.set o.1 o.2) ops).length = a.length
    rw [ih, List.length_set]

/-- The prefix of `r` slots is the prefix through block `k = ⌊r/b⌋` followed by the partial
block. -/
theorem vals_take_split (a : Arr) (b r : ℕ) :
    vals (a.take r) =
      vals (a.take (r / b * b)) ++ vals ((a.drop (r / b * b)).take (r - r / b * b)) := by
  have hle : r / b * b ≤ r := Nat.div_mul_le_self r b
  conv_lhs => rw [show r = r / b * b + (r - r / b * b) by omega, List.take_add]
  unfold vals
  rw [List.filterMap_append]

/-- The replayed tree of a mid-array query holds the tails set of the prefix. -/
theorem prefix_replay {rs : RState} (h : OKState rs) (r : ℕ) (hr : r < rs.ts.s.arr.length) :
    let rp := treeReplay (vals ((rs.ts.s.arr.drop (r / rs.ts.s.b * rs.ts.s.b)).take
      (r - r / rs.ts.s.b * rs.ts.s.b))) (rs.tt.getD (r / rs.ts.s.b) Ordnode.nil)
    Valid rp.t ∧ tset rp.t = patience (vals (rs.ts.s.arr.take r)) := by
  intro rp
  have hk : r / rs.ts.s.b ≤ numBlocks rs.ts.s := by
    exact Nat.le_of_succ_le (div_add_one_le_numBlocks h.inv.hb hr)
  obtain ⟨hT, hTk⟩ := h.tt.2 (r / rs.ts.s.b)
  obtain ⟨h1, h2, -⟩ := lemma81 (vals ((rs.ts.s.arr.drop (r / rs.ts.s.b * rs.ts.s.b)).take
    (r - r / rs.ts.s.b * rs.ts.s.b))) _ hT
  refine ⟨h1, ?_⟩
  rw [h2, phiFold_eq, hTk, h.inv.tails _ hk, ← patience_append, ← vals_take_split]

/-- The query is exact on every state satisfying the invariant. -/
theorem prefixQ_ok {rs : RState} (h : OKState rs) (r : ℕ) :
    (prefixQ rs r).1 = lis (vals (rs.ts.s.arr.take r)) := by
  unfold prefixQ
  simp only
  split_ifs with hr
  · obtain ⟨hT, hTk⟩ := h.tt.2 (numBlocks rs.ts.s)
    change size (rs.tt.getD (numBlocks rs.ts.s) Ordnode.nil) = _
    rw [size_eq_card hT, hTk, ← h.inv.count, report_eq_lis' h.inv, List.take_of_length_le hr]
  · obtain ⟨h1, h2⟩ := prefix_replay h r (Nat.lt_of_not_le hr)
    change size _ = _
    rw [size_eq_card h1, h2, lis_eq_card_patience]

/-- The cost of the query on every state satisfying the invariant. -/
theorem prefixQ_cost_ok {rs : RState} (h : OKState rs) (r : ℕ) :
    (prefixQ rs r).2 ≤ rs.ts.s.b +
      rs.ts.s.b * (3 * (3 * Nat.log 2 (rs.ts.s.arr.length + rs.ts.s.b + 1) + 9)) + 1 := by
  unfold prefixQ
  simp only
  split_ifs with hr
  · change 1 ≤ _
    omega
  · have hT := (h.tt.2 (r / rs.ts.s.b)).1
    have hsz := tt_size_le h.inv h.tt (r / rs.ts.s.b)
    set l := vals ((rs.ts.s.arr.drop (r / rs.ts.s.b * rs.ts.s.b)).take
      (r - r / rs.ts.s.b * rs.ts.s.b)) with hl
    have hw := (lemma81 l _ hT).2.2.2.2.2.2.2.2
    have hmod : r - r / rs.ts.s.b * rs.ts.s.b < rs.ts.s.b := by
      have h1 := Nat.div_add_mod r rs.ts.s.b
      have h2 := Nat.mod_lt r h.inv.hb
      have h3 : rs.ts.s.b * (r / rs.ts.s.b) = r / rs.ts.s.b * rs.ts.s.b := Nat.mul_comm _ _
      omega
    have hll : l.length ≤ rs.ts.s.b := by
      have h1 : l.length ≤ r - r / rs.ts.s.b * rs.ts.s.b := by
        rw [hl]
        unfold vals
        exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
      omega
    have hlog : Nat.log 2 (size (rs.tt.getD (r / rs.ts.s.b) Ordnode.nil) + l.length + 1) ≤
        Nat.log 2 (rs.ts.s.arr.length + rs.ts.s.b + 1) := Nat.log_mono_right (by omega)
    have hmul : l.length * (3 * (3 * Nat.log 2
        (size (rs.tt.getD (r / rs.ts.s.b) Ordnode.nil) + l.length + 1) + 9)) ≤
        rs.ts.s.b * (3 * (3 * Nat.log 2 (rs.ts.s.arr.length + rs.ts.s.b + 1) + 9)) :=
      Nat.mul_le_mul hll (by omega)
    change r - r / rs.ts.s.b * rs.ts.s.b + (treeReplay l _).work + 1 ≤ _
    omega

end DynLIS
