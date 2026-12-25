import RangeLIS.SqrtAlgBounds

/-!
# The √N structure with every step counted: correctness and cost

`sqrtAlg` (`SqrtAlgDefs.lean`) is a dynamic prefix-LIS structure in the interface `PrefixAlg.lean`: blocks of
`⌊√n⌋ + 1` cells; window queries answered in `O(log n)` by the wavelet-tree oracle of each block (`Wavelet.lean`); nothing
is charged by a parameter. With `L = ⌊log₂ (n + 2)⌋ + 1`:

* `sqrtAlg_exact`: every prefix answer is right, after any assignments, absent cells and equal values allowed;
* `sqrtAlg_bounds`: at most `5500 (n + 1) L²` steps for preprocessing, `90000 (⌊√n⌋ + 1) L³` for an assignment and
  `152 (⌊√n⌋ + 1) L` for a query, worst case, for every `n`;
* `sqrtAlgB_exact`, `sqrtAlgB_bounds`: the same structure with blocks of any length `1 ≤ b ≤ n + 1`; an assignment
  then costs at most `45000 (n / b + b + 1) L³` and a query `152 b L`;
* `sqrtReport_exact`, `sqrtReport_cost`: the LIS of the whole array is read in one step.

The proofs compare with `DynLIS` (`results/sqrt-lis/verification/05-lean`), whose state `VState` and invariants `VOK`
they reuse.
-/

namespace RangeLIS

namespace SqrtAlg

open Steps

/-! ### Every state of a run -/

/-- `S` is a correct state for the array `a` with blocks of `b` cells. -/
def Reach (S : SqState) (a : Arr) (b : ℕ) : Prop :=
  ∃ v ts, SRel S v ∧ DynLIS.VOK v ts ∧ ts.s.arr = a ∧ ts.s.b = b

theorem Reach.fields {S : SqState} {a : Arr} {b : ℕ} (h : Reach S a b) : S.b = b ∧ S.arr.size = a.length ∧ 0 < b := by
  obtain ⟨v, ts, h1, h2, rfl, rfl⟩ := h
  refine ⟨by rw [← h1.b, h2.q.b], ?_, h2.q.inv.hb⟩
  rw [← h2.q.arr, h1.arr]; simp

theorem reach_init {b : ℕ} (hb : 0 < b) (a : Arr) : Reach (initS b a).val a b := by
  obtain ⟨v, h1, h2⟩ := initS_spec hb a
  exact ⟨v, _, h1, h2, rfl, rfl⟩

theorem reach_assign {S : SqState} {a : Arr} {b : ℕ} (h : Reach S a b) (x : ℕ) (y : Option ℤ) :
    Reach (assignS S x y).val (a.set x y) b ∧
      (assignS S x y).cost ≤ 3 * DynLIS.updateBound (cW b) (phaseE a.length b) a.length b + 1 := by
  obtain ⟨e1, e2, -⟩ := h.fields
  obtain ⟨v, ts, h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2⟩ := assignS_spec h1 h2 x y
  obtain ⟨k1, k2, -, -⟩ := DynLIS.stepV_spec (cW S.b) (phaseE S.arr.size S.b) v ts x y h2
  rw [e1, e2] at g2
  exact ⟨⟨_, _, g1, k1, by rw [k2, h3], by rw [DynLIS.updateTO_b h2, h4]⟩, g2⟩

theorem reach_run {b : ℕ} : ∀ (ops : List (ℕ × Option ℤ)) {S : SqState} {a : Arr}, Reach S a b →
    Reach (ops.foldl (fun s po => (assignS s po.1 po.2).val) S) (opsApply a ops) b
  | [], _, _, h => h
  | o :: ops, _, _, h => reach_run ops (reach_assign h o.1 o.2).1

/-! ### Queries -/

theorem askS_spec {S : SqState} {a : Arr} {b : ℕ} (h : Reach S a b) (r : ℕ) :
    (askS S r).val = rangeLis a 0 r ∧
      (askS S r).cost ≤ 4 * (b + b * (3 * (3 * Nat.log 2 (a.length + b + 1) + 9)) + 1) := by
  obtain ⟨e1, e2, hb⟩ := h.fields
  obtain ⟨v, ts, h1, h2, h3, h4⟩ := h
  have hst : DynLIS.OKState ⟨ts, v.vers⟩ := ⟨h2.q.inv, h2.q.tree, h2.q.tt⟩
  have q1 := DynLIS.prefixQ_ok hst (r + 1)
  have q2 := DynLIS.prefixQ_cost_ok hst (r + 1)
  simp only [h3, h4] at q1 q2
  have hr : rangeLis a 0 r = DynLIS.lis (DynLIS.vals (a.take (r + 1))) := by
    unfold rangeLis seg; rw [List.drop_zero]; rfl
  rw [hr, ← q1]
  suffices hs : (askS S r).val = (DynLIS.prefixQ ⟨ts, v.vers⟩ (r + 1)).1 ∧
      (askS S r).cost ≤ 4 * (DynLIS.prefixQ ⟨ts, v.vers⟩ (r + 1)).2 from
    ⟨hs.1, hs.2.trans (Nat.mul_le_mul_left _ q2)⟩
  have hv : ∀ k, S.vers.getD k .nil = v.vers.getD k .nil := fun k => by rw [getD_toList, h1.vers]
  have hbl : blocks S.arr.size S.b = DynLIS.numBlocks ts.s := by
    unfold blocks DynLIS.numBlocks; rw [e1, e2, h3, h4]
  unfold askS DynLIS.prefixQ
  simp only [h3, h4, e1, e2]
  by_cases hc : a.length ≤ r + 1
  · rw [← e1, ← e2] at *
    simp only [hc, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, hbl, hv]
    exact ⟨trivial, by omega⟩
  · have hA : S.arr.toList = a := by rw [← h1.arr, h2.q.arr, h3]
    have hl := cellVals_spec S.arr (r + 1 - (r + 1) / b * b) ((r + 1) / b * b)
    rw [hA] at hl
    set l := DynLIS.vals ((a.drop ((r + 1) / b * b)).take (r + 1 - (r + 1) / b * b)) with hld
    obtain ⟨p1, -, p3⟩ := replayS_spec l ⟨v.vers.getD ((r + 1) / b) .nil, [], 0, 0⟩ []
    obtain ⟨-, -, -, -, -, -, -, l1, -⟩ := DynLIS.lemma81 l _ (h2.q.tt.2 ((r + 1) / b)).1
    have hlen : l.length ≤ r + 1 - (r + 1) / b * b := by
      rw [hld]; unfold DynLIS.vals
      exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
    simp only [hc, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, hl.1, hl.2, hv]
    simp only at p1 p3
    change _ ≤ 3 * ((DynLIS.treeReplay l (v.vers.getD ((r + 1) / b) .nil)).succs +
      (DynLIS.treeReplay l (v.vers.getD ((r + 1) / b) .nil)).work) + 1 at p3
    rw [p1]
    exact ⟨rfl, by omega⟩

theorem reportS_spec {S : SqState} {a : Arr} {b : ℕ} (h : Reach S a b) :
    (reportS S).val = lis (vals a) ∧ (reportS S).cost = 1 := by
  refine ⟨?_, rfl⟩
  have h1 := (askS_spec h a.length).1
  obtain ⟨-, e2, -⟩ := h.fields
  have h2 : rangeLis a 0 a.length = lis (vals a) := by
    unfold rangeLis seg; rw [List.drop_zero, List.take_of_length_le (Nat.le_succ _)]
  rw [← h2, ← h1]
  simp only [reportS, askS, e2, Nat.le_succ, ↓reduceIte, val_bind, val_pure]

/-! ### The square root -/

theorem rootS_val (n : ℕ) : (rootS n).val = Nat.sqrt n := by
  obtain ⟨-, h2, h3, h4⟩ := bsearch_spec (fun s => decide (n < (s + 1) * (s + 1))) (Nat.zero_le (n + 1))
    (fun x y _ hxy _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact lt_of_lt_of_le hx (Nat.mul_le_mul (by omega) (by omega)))
  change (bsearch _ 0 (n + 1)).1 = _
  set r := (bsearch (fun s => decide (n < (s + 1) * (s + 1))) 0 (n + 1)).1 with hr
  have hs1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hs2 := Nat.sqrt_le n
  have hs3 := Nat.sqrt_le_self n
  rcases Nat.lt_trichotomy r (Nat.sqrt n) with h | h | h
  · have := h3 (by omega)
    simp only [decide_eq_true_eq] at this
    have h5 : (r + 1) * (r + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h h
    omega
  · exact h
  · have := h4 _ (Nat.zero_le _) h
    simp only [decide_eq_false_iff_not] at this
    exact absurd hs1 this

theorem rootS_cost (n : ℕ) : (rootS n).cost ≤ Nat.log 2 (n + 1) + 2 := by
  have := bsearch_probes (fun s => decide (n < (s + 1) * (s + 1))) 0 (n + 1)
  rw [Nat.sub_zero] at this
  simp only [rootS, cost_bind, cost_tick, cost_ofPair]
  omega

/-! ### Every block length -/

theorem opsApply_len (a : Arr) (ops : List (ℕ × Option ℤ)) : (opsApply a ops).length = a.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons o ops ih => exact (ih _).trans (List.length_set ..)

theorem sqrtAlgB_reach {b : ℕ} (hb : 1 ≤ b) (a : Arr) (ops : List (ℕ × Option ℤ)) :
    Reach ((sqrtAlgB b).run a ops) (opsApply a ops) b := reach_run ops (reach_init hb a)

end SqrtAlg

open Steps SqrtAlg

/-- **Correctness for every block length**: every prefix answer is the brute-force LIS of the current prefix, after
any assignments from any initial array. -/
theorem sqrtAlgB_exact {b : ℕ} (hb : 1 ≤ b) : (sqrtAlgB b).toOneSided.Exact :=
  fun a ops r => (askS_spec (sqrtAlgB_reach hb a ops) r).1

/-- **Cost for every block length** `1 ≤ b ≤ n + 1`, worst case, every step counted. -/
theorem sqrtAlgB_bounds {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1) : (sqrtAlgB b).Bounds n
    (5490 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 2)
    (45000 * (n / b + b + 1) * (Nat.log 2 (n + 2) + 1) ^ 3)
    (152 * b * (Nat.log 2 (n + 2) + 1)) := by
  have hl := logs_of hb hbn
  refine ⟨?_, ?_, ?_⟩
  · rintro a rfl
    rw [Nat.mul_assoc]
    exact (initS_cost b a).trans (initE_num hl)
  · intro a ha ops x v
    have h := (reach_assign (sqrtAlgB_reach hb a ops) x v).2
    rw [opsApply_len, ha] at h
    have := blocks_le n hb
    exact h.trans (assign_num hl (by omega) (by omega))
  · intro a ha ops r
    have h := (askS_spec (sqrtAlgB_reach hb a ops) r).2
    rw [opsApply_len, ha] at h
    exact h.trans (ask_num hl)

/-! ### The structure with blocks of `⌊√n⌋ + 1` cells -/

/-- After preprocessing, `sqrtAlg` is `sqrtAlgB (⌊√n⌋ + 1)`. -/
theorem sqrtAlg_run (a : Arr) (ops : List (ℕ × Option ℤ)) :
    sqrtAlg.run a ops = (sqrtAlgB (Nat.sqrt a.length + 1)).run a ops := by
  have h : (sqrtAlg.build a).val = ((sqrtAlgB (Nat.sqrt a.length + 1)).build a).val := by
    change (initS ((rootS a.length).val + 1) a).val = _
    rw [rootS_val]; rfl
  exact congrArg (fun s => ops.foldl (fun s po => (assignS s po.1 po.2).val) s) h

/-- **Correctness.** -/
theorem sqrtAlg_exact : sqrtAlg.toOneSided.Exact := fun a ops r => by
  have h := sqrtAlgB_exact (Nat.succ_pos (Nat.sqrt a.length)) a ops r
  have e := sqrtAlg_run a ops
  change (askS (sqrtAlg.run a ops) r).val = _
  rw [e]; exact h

/-- **Cost**, worst case, every step counted. -/
theorem sqrtAlg_bounds (n : ℕ) : sqrtAlg.Bounds n
    (5500 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 2)
    (90000 * (Nat.sqrt n + 1) * (Nat.log 2 (n + 2) + 1) ^ 3)
    (152 * (Nat.sqrt n + 1) * (Nat.log 2 (n + 2) + 1)) := by
  have hbn : Nat.sqrt n + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.sqrt_le_self n)
  have hB := sqrtAlgB_bounds (Nat.succ_pos (Nat.sqrt n)) hbn
  refine ⟨?_, ?_, ?_⟩
  · rintro a rfl
    have h1 := hB.build_le a rfl
    have h3 := rootS_cost a.length
    have e : (sqrtAlg.build a).cost = 1 + ((a.length + 1) + ((rootS a.length).cost +
        ((sqrtAlgB (Nat.sqrt a.length + 1)).build a).cost)) := by
      change 1 + ((a.length + 1) + ((rootS a.length).cost + (initS ((rootS a.length).val + 1) a).cost)) = _
      rw [rootS_val]; rfl
    have hl := logs_of (Nat.succ_pos (Nat.sqrt a.length)) hbn
    have h4 := hl.l3
    obtain ⟨p1, -, -⟩ := pows hl.L1
    have hL := hl.L1
    rw [Nat.mul_assoc] at h1 ⊢
    generalize Nat.log 2 (a.length + 2) + 1 = L at *
    have k1 : a.length + 1 ≤ (a.length + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    have k2 : L ^ 2 ≤ (a.length + 1) * L ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [e]
    simp only [Nat.succ_eq_add_one] at h1
    omega
  · rintro a rfl ops x v
    rw [sqrtAlg_run]
    refine (hB.assign_le a rfl ops x v).trans (Nat.mul_le_mul_right _ ?_)
    have h1 : a.length < (Nat.sqrt a.length + 1) * (Nat.sqrt a.length + 1) := Nat.lt_succ_sqrt _
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (Nat.sqrt a.length))).2 h1
    simp only [Nat.succ_eq_add_one] at h2 ⊢
    omega
  · rintro a rfl ops r
    rw [sqrtAlg_run]
    exact hB.ask_le a rfl ops r

/-! ### The report -/

/-- **The report is exact**: the LIS of the whole current array. -/
theorem sqrtReport_exact (a : Arr) (ops : List (ℕ × Option ℤ)) :
    (sqrtReport (sqrtAlg.run a ops)).val = lis (vals (opsApply a ops)) :=
  by rw [sqrtAlg_run]; exact (reportS_spec (sqrtAlgB_reach (Nat.succ_pos _) a ops)).1

/-- The report takes one step, in every state. -/
theorem sqrtReport_cost (S : sqrtAlg.St) : (sqrtReport S).cost = 1 := rfl

end RangeLIS
