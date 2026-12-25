import RangeLIS.Sample.DrawDefs
import RangeLIS.Sample.Rand

/-!
# Drawing the sample: exactly uniform, in `O(n)` steps

`drawSample_uniform`: for uniform random numbers the result is uniform over `samples n s`, the sample space of `R6`. `drawSample_cost`: at
most `8 n + 7` steps.
-/

namespace RangeLIS.Sample

open Steps Finset Adaptive
open scoped ENNReal

/-! ### The random input -/

theorem mem_draws {m j : ℕ} {us : List ℕ} : us ∈ draws m j ↔ us.length = j ∧ ∀ i < j, us.getD i 0 < m - i := by
  induction j generalizing m us with
  | zero => simp [draws]
  | succ j ih =>
    simp only [draws, mem_image, mem_product, mem_range, Prod.exists, ih]
    constructor
    · rintro ⟨u, v, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by simp [h2], fun i hi => ?_⟩
      rcases i with _ | i
      · simpa using h1
      · have := h3 i (by omega)
        simp only [List.getD_cons_succ]; omega
    · rintro ⟨h1, h2⟩
      rcases us with _ | ⟨u, v⟩
      · simp at h1
      · refine ⟨u, v, ⟨by simpa using h2 0 (by omega), by simpa using h1, fun i hi => ?_⟩, rfl⟩
        have := h2 (i + 1) (by omega)
        simp only [List.getD_cons_succ] at this; omega

/-- **What the random input is**: `n` numbers, the `i`-th (from `0`) below `n − i`. All such lists are equally likely. -/
theorem mem_randoms {n : ℕ} {us : List ℕ} : us ∈ randoms n ↔ us.length = n ∧ ∀ i < n, us.getD i 0 < n - i := mem_draws

theorem draws_nonempty {m j : ℕ} (h : j ≤ m) : (draws m j).Nonempty :=
  ⟨List.replicate j 0, mem_draws.2 ⟨by simp, fun i hi => by simp [List.getD_eq_getElem?_getD, hi]; omega⟩⟩

theorem randoms_nonempty (n : ℕ) : (randoms n).Nonempty := draws_nonempty le_rfl

theorem sum_draws_succ (m j : ℕ) (f : List ℕ → ℕ) :
    ∑ us ∈ draws m (j + 1), f us = ∑ u ∈ range m, ∑ us ∈ draws (m - 1) j, f (u :: us) := by
  rw [draws, sum_image, sum_product]
  rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
  simpa using h

/-! ### The set that is drawn -/

theorem getD_set {γ : Type} (A : Array γ) (u i : ℕ) (y d : γ) :
    (A.setIfInBounds u y).getD i d = if u = i ∧ u < A.size then y else A.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : u = i
  · subst h
    by_cases h2 : u < A.size <;> simp [h2]
  · simp [h]

/-- What `drawLoop` marks. -/
def pickSet : ℕ → ℕ → List ℕ → Array ℕ → Finset ℕ
  | 0, _, _, _ => ∅
  | _ + 1, _, [], _ => ∅
  | k + 1, m, u :: us, A =>
    insert (A.getD u 0) (pickSet k (m - 1) us (A.setIfInBounds u (A.getD (m - 1) 0)))

theorem drawLoop_spec (k m : ℕ) (us : List ℕ) (A : Array ℕ) (M : Array Bool) :
    (drawLoop k m us A M).cost ≤ 3 * k + 1 ∧ (drawLoop k m us A M).val.size = M.size ∧
      ∀ i < M.size, ((drawLoop k m us A M).val.getD i false = true ↔ M.getD i false = true ∨ i ∈ pickSet k m us A) := by
  induction k generalizing m us A M with
  | zero => simp [drawLoop, pickSet]
  | succ k ih =>
    rcases us with _ | ⟨u, us⟩
    · simp [drawLoop, pickSet]
    · obtain ⟨h1, h2, h3⟩ := ih (m - 1) us (A.setIfInBounds u (A.getD (m - 1) 0)) (M.setIfInBounds (A.getD u 0) true)
      simp only [drawLoop, pickSet, cost_bind, val_bind, cost_tick, cost_writeA, val_writeA]
      refine ⟨by omega, by simpa using h2, fun i hi => ?_⟩
      rw [h3 i (by simpa using hi), getD_set, mem_insert]
      by_cases h : A.getD u 0 = i
      · simp [h, hi]
      · rw [ite_eq_right fun e => h e.1]
        have h' : i ≠ A.getD u 0 := Ne.symm h
        tauto

theorem iotaS_spec (i c : ℕ) : (iotaS i c).val = List.range' i c ∧ (iotaS i c).cost = c + 1 := by
  induction c generalizing i with
  | zero => simp [iotaS]
  | succ c ih =>
    simp only [iotaS, val_bind, cost_bind, val_pure, cost_pure, cost_tick, (ih (i + 1)).1, (ih (i + 1)).2]
    exact ⟨rfl, by omega⟩

theorem marked_spec (M : Array Bool) (i c : ℕ) :
    (marked M i c).val = (List.range' i c).filter (fun x => M.getD x false) ∧ (marked M i c).cost = c + 1 := by
  induction c generalizing i with
  | zero => simp [marked]
  | succ c ih =>
    simp only [marked, val_bind, cost_bind, val_pure, cost_pure, cost_tick, (ih (i + 1)).1, (ih (i + 1)).2,
      List.range'_succ, List.filter_cons]
    exact ⟨trivial, by omega⟩

/-- The set of positions drawn from `0, …, n − 1`. -/
def drawnSet (s n : ℕ) (us : List ℕ) : Finset ℕ := pickSet s n us (List.range' 0 n).toArray

theorem drawSample_cost {s n : ℕ} (hs : s ≤ n) (us : List ℕ) : (drawSample s n us).cost ≤ 8 * n + 7 := by
  have h := (drawLoop_spec s n us (List.range' 0 n).toArray (List.replicate n false).toArray).1
  simp only [drawSample, cost_bind, cost_tick, (iotaS_spec 0 n).1, (iotaS_spec 0 n).2, cost_toArrayL, val_toArrayL,
    cost_replicateL, val_replicateL, (marked_spec _ 0 n).2, List.length_range', List.length_replicate]
  omega

/-! ### Counting -/

/-- Taking the cell `u` away, and moving the last one there. -/
theorem image_step {m u : ℕ} {A : Array ℕ} (hu : u < m) (hA : m ≤ A.size)
    (hinj : Set.InjOn (fun i => A.getD i 0) (range m)) :
    Set.InjOn (fun i => (A.setIfInBounds u (A.getD (m - 1) 0)).getD i 0) (range (m - 1)) ∧
      (range (m - 1)).image (fun i => (A.setIfInBounds u (A.getD (m - 1) 0)).getD i 0) =
        ((range m).image fun i => A.getD i 0).erase (A.getD u 0) := by
  have hu' : u < A.size := by omega
  have key : ∀ i j, i < m → j < m → A.getD i 0 = A.getD j 0 → i = j := fun i j hi hj h =>
    hinj (by simpa using hi) (by simpa using hj) h
  have hg : ∀ i, (A.setIfInBounds u (A.getD (m - 1) 0)).getD i 0 = if u = i then A.getD (m - 1) 0 else A.getD i 0 := by
    intro i
    rw [getD_set]
    by_cases h : u = i
    · rw [ite_eq_left ⟨h, hu'⟩, ite_eq_left h]
    · rw [ite_eq_right fun e => h e.1, ite_eq_right h]
  constructor
  · intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only [hg] at h
    split_ifs at h with h1 h2 h2
    · omega
    · have := key _ _ (by omega) (by omega) h; omega
    · have := key _ _ (by omega) (by omega) h; omega
    · exact key _ _ (by omega) (by omega) h
  · ext x
    simp only [mem_image, mem_erase, mem_range, hg]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : u = i
      · rw [ite_eq_left h]
        exact ⟨fun h2 => by have := key _ _ (by omega) (by omega) h2; omega, m - 1, by omega, rfl⟩
      · rw [ite_eq_right h]
        exact ⟨fun h2 => h (key _ _ (by omega) (by omega) h2).symm, i, by omega, rfl⟩
    · rintro ⟨h1, i, hi, rfl⟩
      have hiu : i ≠ u := fun h => h1 (by rw [h])
      by_cases h : i = m - 1
      · exact ⟨u, by omega, by simp [h]⟩
      · exact ⟨i, by omega, by simp [Ne.symm hiu]⟩

/-- An element and a `k`-set without it, or a `(k + 1)`-set and one of its elements. -/
theorem sum_insert (X : Finset ℕ) (k : ℕ) (F : Finset ℕ → ℕ) :
    ∑ x ∈ X, ∑ S ∈ (X.erase x).powersetCard k, F (insert x S) = (k + 1) * ∑ S ∈ X.powersetCard (k + 1), F S := by
  have h : ∑ S ∈ X.powersetCard (k + 1), ∑ _x ∈ S, F S = (k + 1) * ∑ S ∈ X.powersetCard (k + 1), F S := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_const, (mem_powersetCard.1 hS).2, smul_eq_mul]
  rw [← h, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, S⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_erase] at hp ⊢
    obtain ⟨hx, ⟨h1, h2⟩, h3⟩ := hp
    exact ⟨⟨insert_subset hx h1, by rw [card_insert_of_notMem h2, h3]⟩, mem_insert_self _ _⟩
  · rintro ⟨S, x⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact ⟨h1 h3, erase_subset_erase _ h1, by rw [card_erase_of_mem h3, h2]; rfl⟩
  · rintro ⟨x, S⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_erase] at hp
    simp [erase_insert hp.2.1.2]
  · rintro ⟨S, x⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    simp [insert_erase hp.2]
  · rintro ⟨x, S⟩ _; rfl

/-- **Every set is drawn by the same number `c` of random inputs.** -/
theorem sum_pickSet (k : ℕ) : ∀ m j : ℕ, k ≤ j → j ≤ m → ∃ c, 0 < c ∧ ∀ A : Array ℕ, m ≤ A.size →
    Set.InjOn (fun i => A.getD i 0) (range m) → ∀ F : Finset ℕ → ℕ,
      ∑ us ∈ draws m j, F (pickSet k m us A) = c * ∑ S ∈ ((range m).image fun i => A.getD i 0).powersetCard k, F S := by
  induction k with
  | zero =>
    intro m j _ hj
    exact ⟨(draws m j).card, (draws_nonempty hj).card_pos, fun A _ _ F => by simp [pickSet]⟩
  | succ k ih =>
    intro m j hk hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨c, hc, H⟩ := ih (m - 1) j (by omega) (by omega)
    refine ⟨c * (k + 1), by positivity, fun A hA hinj F => ?_⟩
    rw [sum_draws_succ]
    calc _ = ∑ u ∈ range m, c * ∑ S ∈ (((range m).image fun i => A.getD i 0).erase (A.getD u 0)).powersetCard k,
            F (insert (A.getD u 0) S) := by
          refine sum_congr rfl fun u hu => ?_
          obtain ⟨h1, h2⟩ := image_step (mem_range.1 hu) hA hinj
          rw [← h2, ← H _ (by simp; omega) h1 fun S => F (insert (A.getD u 0) S)]
          rfl
      _ = c * ∑ x ∈ (range m).image fun i => A.getD i 0,
            ∑ S ∈ (((range m).image fun i => A.getD i 0).erase x).powersetCard k, F (insert x S) := by
          rw [← mul_sum, sum_image fun a ha b hb h => hinj ha hb h]
      _ = _ := by rw [sum_insert, mul_assoc]

theorem sum_drawnSet {s n : ℕ} (hs : s ≤ n) : ∃ c, 0 < c ∧ ∀ F : Finset ℕ → ℕ,
    ∑ us ∈ randoms n, F (drawnSet s n us) = c * ∑ S ∈ samples n s, F S := by
  obtain ⟨c, hc, H⟩ := sum_pickSet s n n hs le_rfl
  have e : ∀ i < n, (List.range' 0 n).toArray.getD i 0 = i := fun i hi => by
    simp [Array.getD_eq_getD_getElem?, hi]
  refine ⟨c, hc, fun F => ?_⟩
  have h1 : (range n).image (fun i => (List.range' 0 n).toArray.getD i 0) = range n := by
    rw [image_congr (g := id) fun i hi => e i (by simpa using hi), image_id]
  have := H (List.range' 0 n).toArray (by simp) (fun i hi j hj h => by
    simp only [coe_range, Set.mem_Iio] at hi hj
    change (List.range' 0 n).toArray.getD i 0 = (List.range' 0 n).toArray.getD j 0 at h
    rwa [e i hi, e j hj] at h) F
  rwa [h1] at this

theorem drawnSet_mem {s n : ℕ} (hs : s ≤ n) {us : List ℕ} (hus : us ∈ randoms n) : drawnSet s n us ∈ samples n s := by
  classical
  obtain ⟨c, -, H⟩ := sum_drawnSet hs
  have h := H fun S => if S ∈ samples n s then 0 else 1
  rw [sum_congr (s₂ := samples n s) rfl fun S hS => ite_eq_left hS, sum_const_zero, mul_zero, sum_eq_zero_iff] at h
  by_contra hc
  simpa [hc] using h us hus

/-- **The list that is returned** is the drawn set, in increasing order. -/
theorem drawSample_val {s n : ℕ} (hs : s ≤ n) {us : List ℕ} (hus : us ∈ randoms n) :
    (drawSample s n us).val = (drawnSet s n us).sort (· ≤ ·) := by
  obtain ⟨-, h2, h3⟩ := drawLoop_spec s n us (List.range' 0 n).toArray (List.replicate n false).toArray
  have hsub := (mem_samples.1 (drawnSet_mem hs hus)).1
  simp only [drawSample, val_bind, (iotaS_spec 0 n).1, val_toArrayL, val_replicateL, (marked_spec _ 0 n).1]
  set M := (drawLoop s n us (List.range' 0 n).toArray (List.replicate n false).toArray).val
  set l := (List.range' 0 n).filter fun x => M.getD x false
  have hl : l.Pairwise (· < ·) := (List.pairwise_lt_range' (s := 0) (n := n)).filter _
  have hset : l.toFinset = drawnSet s n us := by
    ext i
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range'_1]
    constructor
    · rintro ⟨hi, h⟩
      rcases (h3 i (by simp; omega)).1 h with h | h
      · exact absurd h (by simp [Array.getD_eq_getD_getElem?, show i < n by omega])
      · exact h
    · intro h
      have hi := mem_range.1 (hsub h)
      exact ⟨by omega, (h3 i (by simpa using hi)).2 (Or.inr h)⟩
  rw [← hset]
  exact ((List.toFinset_sort (· ≤ ·) (hl.imp fun h => h.ne)).2 (hl.imp fun h => h.le)).symm

/-! ### Uniformity -/

theorem map_uniform {α β : Type} (s : Finset α) (hs : s.Nonempty) (t : Finset β) (ht : t.Nonempty) (g : α → β) {c : ℕ}
    (hc : 0 < c) (H : ∀ F : β → ℕ, ∑ a ∈ s, F (g a) = c * ∑ b ∈ t, F b) :
    (PMF.uniformOfFinset s hs).map g = PMF.uniformOfFinset t ht := by
  classical
  ext b
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFinset_apply, PMF.toOuterMeasure_uniformOfFinset_apply]
  have h1 := H fun _ => 1
  have h2 := H fun x => if x = b then 1 else 0
  simp only [sum_const, smul_eq_mul, mul_one, ← card_filter] at h1 h2
  have e1 : (s.filter fun a => a ∈ g ⁻¹' {b}).card = c * (t.filter fun x => x ∈ ({b} : Set β)).card := by
    simpa using h2
  rw [e1, h1, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hc.ne') (ENNReal.natCast_ne_top c)

theorem drawnSet_uniform {s n : ℕ} (hs : s ≤ n) :
    (PMF.uniformOfFinset (randoms n) (randoms_nonempty n)).map (drawnSet s n) =
      PMF.uniformOfFinset (samples n s) (Headline.samples_nonempty hs) := by
  obtain ⟨c, hc, H⟩ := sum_drawnSet hs
  exact map_uniform _ _ _ _ _ hc H

/-- **The drawn sample is exactly uniform**: the procedure, on uniform random numbers, returns the sorted list of a uniform element of
`samples n s`. -/
theorem drawSample_uniform {s n : ℕ} (hs : s ≤ n) :
    (PMF.uniformOfFinset (randoms n) (randoms_nonempty n)).map (fun us => (drawSample s n us).val) =
      (PMF.uniformOfFinset (samples n s) (Headline.samples_nonempty hs)).map (fun S => S.sort (· ≤ ·)) := by
  rw [← drawnSet_uniform hs, PMF.map_comp]
  ext l
  simp only [PMF.map_apply]
  refine tsum_congr fun us => ?_
  by_cases hus : us ∈ randoms n
  · rw [drawSample_val hs hus]; rfl
  · simp [PMF.uniformOfFinset_apply_of_notMem _ hus]

end RangeLIS.Sample
