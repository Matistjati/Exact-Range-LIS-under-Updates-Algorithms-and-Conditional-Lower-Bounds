import RangeLIS.Layers

/-!
# Facts about the basket model (glue for Q7, Q7b, Q7c, Q7d, Q8, M6)

* `assign_arr`, `run_arr` (review AGENT_REVIEW2 SF-A): the model's array is the plain
  array semantics `A[p] := o`, folded over the ops. `dels_le` : `dels ≤ g`.
* Invariants of reachable states (`Inv`), proved by induction over the ops.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- **SF-A** One assignment does `A[p] := o` to the array (cited by `dels`' docstring). -/
theorem assign_arr (P : Par) (s : St) (p : ℕ) (o : Option ℤ) :
    (assign P s p o).1.arr = s.arr.set p o := by
  by_cases h : (get s.arr p).isSome
  · cases o <;> simp [assign, delete, Basket.insert, h]
  · cases o
    · simp only [assign, h, Bool.false_eq_true, ite_false]
      simp only [get, Option.isSome_iff_exists, not_exists] at h
      rcases hp : s.arr[p]? with _ | x
      · exact (List.set_eq_of_length_le (by simpa using hp)).symm
      · rw [hp] at h
        cases x with
        | some y => exact absurd rfl (h y)
        | none =>
          obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hp
          rw [← he]; simp
    · simp [assign, Basket.insert, h]

/-- **SF-A** A run's array is the plain array semantics folded over the ops. -/
theorem run_arr (P : Par) (ops : List (ℕ × Option ℤ)) : ∀ s : St,
    (run P s ops).1.arr = ops.foldl (fun a po => a.set po.1 po.2) s.arr := by
  induction ops with
  | nil => intro s; rfl
  | cons op ops ih =>
    intro s; obtain ⟨p, o⟩ := op
    simp only [run, List.foldl_cons]
    rw [ih, assign_arr]

/-- Deletions are among the counted edits: `dels ≤ g`. -/
theorem dels_le (P : Par) (ops : List (ℕ × Option ℤ)) : ∀ s : St,
    dels s.arr ops ≤ (run P s ops).2 := by
  induction ops with
  | nil => intro s; simp [dels, run]
  | cons op ops ih =>
    intro s; obtain ⟨p, o⟩ := op
    have h1 := ih (assign P s p o).1
    rw [assign_arr] at h1
    have h2 : (if (get s.arr p).isSome then 1 else 0) ≤ (assign P s p o).2 := by
      by_cases h : (get s.arr p).isSome <;> cases o <;> simp [assign, h]
    simp only [dels, run]
    omega

theorem length_run_arr (P : Par) (ops : List (ℕ × Option ℤ)) (s : St) :
    (run P s ops).1.arr.length = s.arr.length := by
  rw [run_arr]
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons]
    have := ih ⟨s.arr.set op.1 op.2, s.orig, s.nb, s.failed⟩
    simp only at this
    rw [this, List.length_set]

/-! ### Slots after a `set` -/

theorem get_set_of_ne (a : Arr) {p i : ℕ} (o : Option ℤ) (h : p ≠ i) :
    get (a.set p o) i = get a i := by
  simp [get, List.getElem?_set_ne h]

theorem get_set_self_none (a : Arr) (p : ℕ) : get (a.set p none) p = none := by
  by_cases h : p < a.length
  · simp [get, h]
  · simp [get, h]

theorem get_set_self_sub (a : Arr) (p : ℕ) (o : Option ℤ) :
    get (a.set p o) p = o ∨ get (a.set p o) p = none := by
  by_cases h : p < a.length
  · left; simp [get, h]
  · right; simp [get, h]

/-! ### Ranks -/

theorem cntLt_getElem {B : List ℕ} (hB : B.Pairwise (· < ·)) (k : ℕ) (hk : k < B.length) :
    cntLt B B[k] = k := by
  have hs := List.pairwise_iff_getElem.1 hB
  have hle := cntLt_le_length B B[k]
  rcases Nat.lt_trichotomy (cntLt B B[k]) k with h | h | h
  · have h1 := hs _ _ (by omega) hk h
    have h2 := (getElem_lt_iff hB B[k] (cntLt B B[k]) (by omega)).1 h1
    omega
  · exact h
  · have := (getElem_lt_iff hB B[k] k hk).2 h
    exact absurd this (lt_irrefl _)

theorem rank_congr (P : Par) {s s' : St} {j : ℕ} (ho : s'.orig j = s.orig j)
    (hg : get s'.arr j = get s.arr j) : rank P s' j = rank P s j := by
  unfold rank; rw [ho, hg]

theorem rank_le (P : Par) (s : St) (j : ℕ) : rank P s j ≤ (bLayers P.a₀ P.w P.res).length := by
  unfold rank
  split_ifs with h
  · have := List.idxOf_lt_length_iff.2 h.2.2; omega
  · omega

theorem of_rank_eq (P : Par) (s : St) (j k : ℕ) (h : rank P s j = k + 1) :
    s.orig j = true ∧ (get s.arr j).isSome ∧ ∃ hk : k < (bLayers P.a₀ P.w P.res).length,
      layer P.a₀ j = (bLayers P.a₀ P.w P.res)[k] := by
  unfold rank at h
  split_ifs at h with hc
  · obtain ⟨h1, h2, h3⟩ := hc
    have hk : (bLayers P.a₀ P.w P.res).idxOf (layer P.a₀ j) = k := by omega
    have hlt := List.idxOf_lt_length_iff.2 h3
    refine ⟨h1, h2, by omega, ?_⟩
    have := List.getElem_idxOf hlt
    simp only [hk] at this
    exact this.symm

theorem rank_eq_of (P : Par) (s : St) (j k : ℕ) (h1 : s.orig j = true)
    (h2 : (get s.arr j).isSome) (hk : k < (bLayers P.a₀ P.w P.res).length) (h3 : layer P.a₀ j = (bLayers P.a₀ P.w P.res)[k]) :
    rank P s j = k + 1 := by
  have hmem : layer P.a₀ j ∈ bLayers P.a₀ P.w P.res := h3 ▸ List.getElem_mem hk
  unfold rank
  rw [if_pos ⟨h1, h2, hmem⟩, idxOf_eq_cntLt (bLayers_sorted _ _ _) hmem, h3,
    cntLt_getElem (bLayers_sorted _ _ _) k hk]

/-! ### The insertion rule -/

theorem insBasket_le (P : Par) (s : St) (p : ℕ) (v : ℤ) :
    insBasket P s p v ≤ (bLayers P.a₀ P.w P.res).length := by
  unfold insBasket
  cases h : List.find? _ (List.range (bLayers P.a₀ P.w P.res).length) with
  | none => simp
  | some t =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp; omega

/-- The predicate of the insertion rule (true: no element of rank `t + 1` left-below). -/
def insPred (P : Par) (s : St) (p : ℕ) (v : ℤ) (t : ℕ) : Bool :=
  !((List.range p).any (fun j => rank P s j == t + 1 &&
      match get s.arr j with
      | some x => decide (x < v)
      | none => false))

theorem insBasket_eq (P : Par) (s : St) (p : ℕ) (v : ℤ) :
    insBasket P s p v = ((List.range (bLayers P.a₀ P.w P.res).length).find?
      (insPred P s p v)).getD (bLayers P.a₀ P.w P.res).length := rfl

theorem insPred_false_iff (P : Par) (s : St) (p : ℕ) (v : ℤ) (t : ℕ) :
    insPred P s p v t = false ↔
    ∃ j < p, rank P s j = t + 1 ∧ ∃ x, get s.arr j = some x ∧ x < v := by
  unfold insPred
  rw [Bool.not_eq_false', List.any_eq_true]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨j, List.mem_range.1 hj, h.1, ?_⟩
    revert h
    cases hg : get s.arr j with
    | none => simp
    | some x => intro h; exact ⟨x, rfl, by simpa using h.2⟩
  · rintro ⟨j, hj, hr, x, hx, hxv⟩
    refine ⟨j, List.mem_range.2 hj, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    refine ⟨hr, ?_⟩
    rw [hx]
    simpa using hxv

/-- Basket `k + 1` is chosen only above an element of rank `k + 1`. -/
theorem insBasket_witness (P : Par) (s : St) (p : ℕ) (v : ℤ) (k : ℕ)
    (h : insBasket P s p v = k + 1) :
    ∃ j < p, rank P s j = k + 1 ∧ ∃ x, get s.arr j = some x ∧ x < v := by
  rw [← insPred_false_iff]
  rw [insBasket_eq] at h
  cases hf : (List.range (bLayers P.a₀ P.w P.res).length).find? (insPred P s p v) with
  | none =>
    rw [hf, Option.getD_none] at h
    have := List.find?_eq_none.1 hf k (List.mem_range.2 (by omega))
    simpa using this
  | some t =>
    rw [hf, Option.getD_some] at h
    obtain ⟨-, i, hi, hit, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hf
    simp only [List.getElem_range] at hit
    subst hit
    have := hbefore k (by omega)
    simpa using this

/-- No element of rank `t + 1` lies left-below when basket `t < L` is chosen. -/
theorem insBasket_none_below (P : Par) (s : St) (p : ℕ) (v : ℤ)
    (h : insBasket P s p v < (bLayers P.a₀ P.w P.res).length) :
    insPred P s p v (insBasket P s p v) = true := by
  rw [insBasket_eq] at h ⊢
  cases hf : (List.range (bLayers P.a₀ P.w P.res).length).find? (insPred P s p v) with
  | none => rw [hf, Option.getD_none] at h; omega
  | some t =>
    rw [Option.getD_some]
    exact (List.find?_eq_some_iff_getElem.1 hf).1

end RangeLIS.Basket
