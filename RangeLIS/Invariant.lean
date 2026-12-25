import RangeLIS.BasketFacts

/-!
# The invariant of reachable basket states (proof infrastructure for Q7, Q7c, M6)

`Inv P s`:
* `orig_get`: an original slot still holds its initial value (or absence);
* `bdry`: while not failed, every boundary element of `a₀` is still original;
* `newb`: a new element's basket is `≤ L`, and basket `k + 1` sits strictly right of and
  above an initial element of layer `B[k]` (the value clause added 2026-11-09, session 4,
  for Q8; proof-only);
* `newr`: while not failed, every original element left-below a new element has rank at
  most the new element's basket (KS21's insertion invariant).
-/

namespace RangeLIS.Basket

open RangeLIS

/-- The invariant of reachable states. -/
structure Inv (P : Par) (s : St) : Prop where
  orig_get : ∀ i, s.orig i = true → get s.arr i = get P.a₀ i
  bdry : s.failed = false → ∀ j, (get P.a₀ j).isSome →
    layer P.a₀ j ∈ bLayers P.a₀ P.w P.res → s.orig j = true
  newb : ∀ i, s.orig i = false → (get s.arr i).isSome →
    s.nb i ≤ (bLayers P.a₀ P.w P.res).length ∧
    ∀ k, s.nb i = k + 1 → ∃ e < i, ∃ y, get P.a₀ e = some y ∧ (∀ v ∈ get s.arr i, y < v) ∧
      ∃ hk : k < (bLayers P.a₀ P.w P.res).length, layer P.a₀ e = (bLayers P.a₀ P.w P.res)[k]
  newr : s.failed = false → ∀ i j, s.orig i = false → (get s.arr i).isSome → j < i →
    s.orig j = true → (∀ x ∈ get s.arr j, ∀ y ∈ get s.arr i, x < y) → rank P s j ≤ s.nb i

theorem inv_init (P : Par) : Inv P (init P) where
  orig_get := fun _ _ => rfl
  bdry := fun _ _ _ _ => rfl
  newb := fun i h => by simp [init] at h
  newr := fun _ i j h => by simp [init] at h

theorem rank_ne_zero_of (P : Par) (s : St) (j : ℕ) (h1 : s.orig j = true)
    (h2 : (get s.arr j).isSome) (h3 : layer P.a₀ j ∈ bLayers P.a₀ P.w P.res) :
    rank P s j ≠ 0 := by
  unfold rank; rw [if_pos ⟨h1, h2, h3⟩]; omega

theorem delete_inv (P : Par) (s : St) (p : ℕ) (I : Inv P s) (hp : (get s.arr p).isSome) :
    Inv P (delete P s p) := by
  unfold delete
  rw [if_pos hp]
  constructor
  · intro i hi
    by_cases hip : i = p
    · subst hip; simp at hi
    · simp only [Function.update_of_ne hip] at hi
      simp only [get_set_of_ne _ _ (Ne.symm hip)]
      exact I.orig_get i hi
  · intro hf j hj hl
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hf
    by_cases hjp : j = p
    · subst hjp
      exact absurd hf.2 (rank_ne_zero_of P s j (I.bdry hf.1 j hj hl) hp hl)
    · simp only [Function.update_of_ne hjp]
      exact I.bdry hf.1 j hj hl
  · intro i hi hpi
    by_cases hip : i = p
    · subst hip; simp [get_set_self_none] at hpi
    · simp only [Function.update_of_ne hip] at hi
      simp only [get_set_of_ne _ _ (Ne.symm hip)] at hpi ⊢
      exact I.newb i hi hpi
  · intro hf i j hi hpi hji hj hv
    simp only [Bool.or_eq_false_iff] at hf
    have hip : i ≠ p := fun h => by subst h; simp [get_set_self_none] at hpi
    have hjp : j ≠ p := fun h => by subst h; simp at hj
    simp only [Function.update_of_ne hip, Function.update_of_ne hjp] at hi hj
    simp only [get_set_of_ne _ _ (Ne.symm hip), get_set_of_ne _ _ (Ne.symm hjp)] at hpi hv
    rw [rank_congr P (s := s) (by simp [Function.update_of_ne hjp])
      (get_set_of_ne _ _ (Ne.symm hjp))]
    exact I.newr hf.1 i j hi hpi hji hj hv

theorem insert_inv (P : Par) (s : St) (p : ℕ) (v : ℤ) (I : Inv P s)
    (hab : get s.arr p = none) : Inv P (Basket.insert P s p v) := by
  unfold Basket.insert
  constructor
  · intro i hi
    by_cases hip : i = p
    · subst hip; simp at hi
    · simp only [Function.update_of_ne hip] at hi
      simp only [get_set_of_ne _ _ (Ne.symm hip)]
      exact I.orig_get i hi
  · intro hf j hj hl
    by_cases hjp : j = p
    · subst hjp
      have h1 := I.orig_get j (I.bdry hf j hj hl)
      rw [hab] at h1
      rw [← h1] at hj
      simp at hj
    · simp only [Function.update_of_ne hjp]
      exact I.bdry hf j hj hl
  · intro i hi hpi
    by_cases hip : i = p
    · subst hip
      simp only [Function.update_self]
      refine ⟨insBasket_le P s i v, fun k hk => ?_⟩
      obtain ⟨j, hj, hr, x, hx, hxv⟩ := insBasket_witness P s i v k hk
      obtain ⟨h1, -, hk', hl⟩ := of_rank_eq P s j k hr
      refine ⟨j, hj, x, (I.orig_get j h1) ▸ hx, fun v' hv' => ?_, hk', hl⟩
      rcases get_set_self_sub s.arr i (some v) with h | h
      · rw [h, Option.mem_some_iff] at hv'; subst hv'; exact hxv
      · rw [h] at hv'; simp at hv'
    · simp only [Function.update_of_ne hip] at hi ⊢
      simp only [get_set_of_ne _ _ (Ne.symm hip)] at hpi ⊢
      exact I.newb i hi hpi
  · intro hf i j hi hpi hji hj hv
    by_cases hip : i = p
    · subst hip
      have hjp : j ≠ i := by omega
      simp only [Function.update_of_ne hjp] at hj
      simp only [Function.update_self]
      have hgi : get (s.arr.set i (some v)) i = some v := by
        rcases get_set_self_sub s.arr i (some v) with h | h
        · exact h
        · rw [h] at hpi; simp at hpi
      simp only [get_set_of_ne _ _ (Ne.symm hjp), hgi] at hv
      rw [rank_congr P (s := s) (by simp [Function.update_of_ne hjp])
        (get_set_of_ne _ _ (Ne.symm hjp))]
      by_contra hlt
      push Not at hlt
      set t := insBasket P s i v with ht
      have htL : t < (bLayers P.a₀ P.w P.res).length := lt_of_lt_of_le hlt (rank_le P s j)
      have hnone := insBasket_none_below P s i v htL
      obtain ⟨k, hk⟩ : ∃ k, rank P s j = k + 1 := ⟨rank P s j - 1, by omega⟩
      obtain ⟨h1, h2, hkL, hl⟩ := of_rank_eq P s j k hk
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
      have hxv : x < v := hv x (by simp [hx]) v (by simp)
      rw [← ht] at hnone
      suffices hfalse : insPred P s i v t = false by
        rw [hfalse] at hnone; exact absurd hnone (by simp)
      rw [insPred_false_iff]
      rcases Nat.lt_or_ge t k with htk | htk
      · -- an element of layer `B[t]` left-below `j`
        have hB := List.pairwise_iff_getElem.1 (bLayers_sorted P.a₀ P.w P.res)
        have hlay : (bLayers P.a₀ P.w P.res)[t] < layer P.a₀ j := hl ▸ hB t k htL hkL htk
        have hx₀ : get P.a₀ j = some x := (I.orig_get j h1) ▸ hx
        have hm1 := (mem_bLayers (List.getElem_mem htL)).1
        obtain ⟨e, hej, y, hy, hyx, hle⟩ := exists_layer_below j x hx₀ _ hm1 hlay
        have heo := I.bdry hf e (by simp [hy]) (hle ▸ List.getElem_mem htL)
        have hey : get s.arr e = some y := (I.orig_get e heo).trans hy
        exact ⟨e, by omega, rank_eq_of P s e t heo (by simp [hey]) htL hle, y, hey,
          hyx.trans hxv⟩
      · have : k = t := by omega
        subst this
        exact ⟨j, hji, hk, x, hx, hxv⟩
    · simp only [Function.update_of_ne hip] at hi ⊢
      have hjp : j ≠ p := fun h => by subst h; simp at hj
      simp only [Function.update_of_ne hjp] at hj
      simp only [get_set_of_ne _ _ (Ne.symm hip), get_set_of_ne _ _ (Ne.symm hjp)] at hpi hv
      rw [rank_congr P (s := s) (by simp [Function.update_of_ne hjp])
        (get_set_of_ne _ _ (Ne.symm hjp))]
      exact I.newr hf i j hi hpi hji hj hv

theorem assign_inv (P : Par) (s : St) (p : ℕ) (o : Option ℤ) (I : Inv P s) :
    Inv P (assign P s p o).1 := by
  by_cases h : (get s.arr p).isSome
  · cases o with
    | none => simpa [assign, h] using delete_inv P s p I h
    | some v =>
      have hd := delete_inv P s p I h
      have hab : get (delete P s p).arr p = none := by
        simp [delete, h, get_set_self_none]
      simpa [assign, h] using insert_inv P _ p v hd hab
  · cases o with
    | none => simpa [assign, h] using I
    | some v =>
      have hab : get s.arr p = none := by simpa using h
      simpa [assign, h] using insert_inv P s p v I hab

theorem run_inv (P : Par) (ops : List (ℕ × Option ℤ)) : ∀ s, Inv P s → Inv P (run P s ops).1 := by
  induction ops with
  | nil => intro s I; exact I
  | cons op ops ih =>
    intro s I
    obtain ⟨p, o⟩ := op
    simp only [run]
    exact ih _ (assign_inv P s p o I)

theorem inv_reach (P : Par) (ops : List (ℕ × Option ℤ)) : Inv P (run P (init P) ops).1 :=
  run_inv P ops _ (inv_init P)

end RangeLIS.Basket
