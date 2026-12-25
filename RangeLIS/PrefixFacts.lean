import RangeLIS.Invariant

/-!
# Helpers for the proofs of Q7, Q7b, Q7c, Q7d (proof infrastructure)

* `basket`/`need`/`rank` on original and new slots.
* `exists_maxChain`: every range has a maximum chain; `rel_last`: the last element of a
  pairwise list dominates the others.
* `count_reach`: the slots whose original element is gone (`Dl`) and the present new
  elements (`In`) together number at most `g`.
-/

namespace RangeLIS.Basket

open RangeLIS

theorem basket_orig (P : Par) (s : St) (i : ℕ) (h : s.orig i = true) :
    basket P s i = cntLt (bLayers P.a₀ P.w P.res) (layer P.a₀ i) := by
  simp [basket, h, cntLt]

theorem basket_new (P : Par) (s : St) (i : ℕ) (h : s.orig i = false) :
    basket P s i = s.nb i := by
  simp [basket, h]

theorem rank_new (P : Par) (s : St) (i : ℕ) (h : s.orig i = false) : rank P s i = 0 := by
  simp [rank, h]

theorem need_new (P : Par) (s : St) (i : ℕ) (h : s.orig i = false) : need P s i = s.nb i := by
  simp [need, basket_new P s i h, rank_new P s i h]

theorem need_orig (P : Par) (s : St) (i : ℕ) (h : s.orig i = true)
    (hp : (get s.arr i).isSome) :
    need P s i = cntLt (bLayers P.a₀ P.w P.res) (layer P.a₀ i + 1) := by
  rw [cntLt_succ (bLayers_sorted _ _ _), need, basket_orig P s i h]
  congr 1
  by_cases hm : layer P.a₀ i ∈ bLayers P.a₀ P.w P.res
  · rw [if_pos (rank_ne_zero_of P s i h hp hm), if_pos hm]
  · have : rank P s i = 0 := by simp [rank, hm]
    rw [this, if_neg hm]; simp

/-- Every range has a maximum chain. -/
theorem exists_maxChain (a : Arr) (l r : ℕ) :
    ∃ c, IsChain a l r c ∧ c.length = rangeLis a l r := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (vals (seg a l (r + 1)))
  obtain ⟨c, hcp, hcm, hcf⟩ := vals_to_positions hs
  refine ⟨c, ⟨fun i hi => ⟨(hcm i hi).1, by have := (hcm i hi).2.1; omega, (hcm i hi).2.2⟩,
    hcp.and (pairwise_vals_iff.1 (hcf ▸ hinc)) |>.imp fun h => ⟨h.1, h.2⟩⟩, ?_⟩
  rw [rangeLis, ← hlen, ← hcf, length_filterMap_get fun i hi => (hcm i hi).2.2]

/-- In a pairwise-related list ending at `i`, every other element is related to `i`. -/
theorem rel_last {α : Type*} {R : α → α → Prop} {c : List α} {i j : α} (hc : c.Pairwise R)
    (hl : c.getLast? = some i) (hj : j ∈ c) (hji : j ≠ i) : R j i := by
  rcases List.eq_nil_or_concat' c with rfl | ⟨c', b, rfl⟩
  · simp at hl
  · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
    cases hl
    rw [List.pairwise_append] at hc
    rcases List.mem_append.1 hj with hj | hj
    · exact hc.2.2 j hj _ (List.mem_singleton_self _)
    · simp at hj; exact absurd hj hji

/-! ### Counting the edits -/

/-- `Dl` holds every initially present slot whose original element is gone, `In` every slot
holding a new element. -/
def CountOK (P : Par) (s : St) (Dl In : Finset ℕ) : Prop :=
  (∀ i, s.orig i = false → (get P.a₀ i).isSome → i ∈ Dl) ∧
  (∀ i, s.orig i = false → (get s.arr i).isSome → i ∈ In)

theorem assign_count (P : Par) (s : St) (p : ℕ) (o : Option ℤ) (I : Inv P s)
    (Dl In : Finset ℕ) (h : CountOK P s Dl In) :
    ∃ Dl' In', CountOK P (assign P s p o).1 Dl' In' ∧
      Dl'.card + In'.card ≤ Dl.card + In.card + (assign P s p o).2 := by
  have hset : (assign P s p o).1.arr = s.arr.set p o := assign_arr P s p o
  by_cases hpres : (get s.arr p).isSome
  · -- a deletion (`p` goes to `Dl`), then maybe an insertion (`p` goes to `In`)
    have horig : (assign P s p o).1.orig = Function.update s.orig p false := by
      cases o <;> simp [assign, hpres, delete, Basket.insert]
    have hDl : ∀ i, (assign P s p o).1.orig i = false → (get P.a₀ i).isSome →
        i ∈ Insert.insert p Dl := fun i hi ha => by
      by_cases hip : i = p
      · simp [hip]
      · rw [horig, Function.update_of_ne hip] at hi
        exact Finset.mem_insert_of_mem (h.1 i hi ha)
    have h1 := Finset.card_insert_le p Dl
    cases o with
    | none =>
      refine ⟨Insert.insert p Dl, In, ⟨hDl, fun i hi hg => ?_⟩, ?_⟩
      · by_cases hip : i = p
        · subst hip; rw [hset, get_set_self_none] at hg; simp at hg
        · rw [horig, Function.update_of_ne hip] at hi
          rw [hset, get_set_of_ne _ _ (Ne.symm hip)] at hg
          exact h.2 i hi hg
      · have : (assign P s p none).2 = 1 := by simp [assign, hpres]
        omega
    | some v =>
      refine ⟨Insert.insert p Dl, Insert.insert p In, ⟨hDl, fun i hi hg => ?_⟩, ?_⟩
      · by_cases hip : i = p
        · simp [hip]
        · rw [horig, Function.update_of_ne hip] at hi
          rw [hset, get_set_of_ne _ _ (Ne.symm hip)] at hg
          exact Finset.mem_insert_of_mem (h.2 i hi hg)
      · have h2 := Finset.card_insert_le p In
        have : (assign P s p (some v)).2 = 2 := by simp [assign, hpres]
        omega
  · cases o with
    | none =>
      refine ⟨Dl, In, ?_, by simp [assign, hpres]⟩
      simpa [assign, hpres] using h
    | some v =>
      have horig : (assign P s p (some v)).1.orig = Function.update s.orig p false := by
        simp [assign, hpres, Basket.insert]
      refine ⟨Dl, Insert.insert p In, ⟨fun i hi ha => ?_, fun i hi hg => ?_⟩, ?_⟩
      · by_cases hip : i = p
        · subst hip
          by_cases ho : s.orig i = true
          · have := I.orig_get i ho
            rw [← this] at ha; exact absurd ha hpres
          · exact h.1 i (by simpa using ho) ha
        · rw [horig, Function.update_of_ne hip] at hi
          exact h.1 i hi ha
      · by_cases hip : i = p
        · simp [hip]
        · rw [horig, Function.update_of_ne hip] at hi
          rw [hset, get_set_of_ne _ _ (Ne.symm hip)] at hg
          exact Finset.mem_insert_of_mem (h.2 i hi hg)
      · have h2 := Finset.card_insert_le p In
        have : (assign P s p (some v)).2 = 1 := by simp [assign, hpres]
        omega

theorem run_count (P : Par) (ops : List (ℕ × Option ℤ)) : ∀ (s : St) (Dl In : Finset ℕ),
    Inv P s → CountOK P s Dl In →
    ∃ Dl' In', CountOK P (run P s ops).1 Dl' In' ∧
      Dl'.card + In'.card ≤ Dl.card + In.card + (run P s ops).2 := by
  induction ops with
  | nil => intro s Dl In _ h; exact ⟨Dl, In, h, by simp [run]⟩
  | cons op ops ih =>
    intro s Dl In I h
    obtain ⟨p, o⟩ := op
    obtain ⟨Dl₁, In₁, h₁, hc₁⟩ := assign_count P s p o I Dl In h
    obtain ⟨Dl₂, In₂, h₂, hc₂⟩ := ih _ Dl₁ In₁ (assign_inv P s p o I) h₁
    refine ⟨Dl₂, In₂, h₂, ?_⟩
    simp only [run]
    omega

theorem count_reach (P : Par) (ops : List (ℕ × Option ℤ)) :
    ∃ Dl In, CountOK P (run P (init P) ops).1 Dl In ∧
      Dl.card + In.card ≤ (run P (init P) ops).2 := by
  obtain ⟨Dl, In, h, hc⟩ := run_count P ops (init P) ∅ ∅ (inv_init P)
    ⟨fun i h => by simp [init] at h, fun i h => by simp [init] at h⟩
  exact ⟨Dl, In, h, by simpa using hc⟩

/-! ### Deleted slots (for Q7d(b)) -/

/-- The slots of the deletion phases, under the plain array semantics. -/
def delList : Arr → List (ℕ × Option ℤ) → List ℕ
  | _, [] => []
  | a, (p, o) :: ops => (if (get a p).isSome then [p] else []) ++ delList (a.set p o) ops

theorem length_delList (a : Arr) (ops : List (ℕ × Option ℤ)) :
    (delList a ops).length = dels a ops := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨p, o⟩ := op
    simp only [delList, dels, List.length_append, ih]
    split_ifs <;> simp

/-- A copy fails only by deleting an element whose layer is a boundary layer. -/
theorem run_failed (P : Par) (ops : List (ℕ × Option ℤ)) : ∀ s : St,
    (run P s ops).1.failed = true →
      s.failed = true ∨ ∃ p ∈ delList s.arr ops, layer P.a₀ p ∈ bLayers P.a₀ P.w P.res := by
  induction ops with
  | nil => intro s h; exact Or.inl h
  | cons op ops ih =>
    intro s h
    obtain ⟨p, o⟩ := op
    simp only [run] at h
    rcases ih _ h with h' | ⟨q, hq, hl⟩
    · -- the failure happened in this assignment
      by_cases hp : (get s.arr p).isSome
      · have hf : (assign P s p o).1.failed = (s.failed || decide (rank P s p ≠ 0)) := by
          cases o <;> simp [assign, hp, delete, Basket.insert]
        rw [hf, Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · right
          refine ⟨p, by simp [delList, hp], ?_⟩
          have hr : rank P s p ≠ 0 := by simpa using h'
          unfold rank at hr
          split_ifs at hr with hc
          · exact hc.2.2
          · exact absurd rfl hr
      · have hf : (assign P s p o).1.failed = s.failed := by
          cases o <;> simp [assign, hp, Basket.insert]
        exact Or.inl (hf ▸ h')
    · right
      refine ⟨q, ?_, hl⟩
      rw [assign_arr] at hq
      simp only [delList]
      exact List.mem_append_right _ hq

end RangeLIS.Basket
