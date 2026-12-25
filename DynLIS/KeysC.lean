import DynLIS.AlgorithmC
import DynLIS.CorrectnessPC

/-!
# The key tree and the breakpoint trees: bookkeeping (P19, C3 part 3)

PLAN.md §9. `keysOf arr` is the set of keys `v·n + i` of the present positions (`n` the array
length); it decodes to the live values (`image_keysOf`); an assignment replaces one key
(`keysOf_set`). The initial state's key tree and breakpoint trees are exact.

**The statements below are the interface fixed by PLAN.md §9; do not change them.**
-/

namespace DynLIS

open _root_.Ordnode

/-- The keys `v·n + i` of the present positions `i` (value `v`), `n` = array length. -/
def keysOf (arr : Arr) : Finset ℤ :=
  (Finset.range arr.length).biUnion (fun i => match arr.getD i none with
    | some v => {v * (arr.length : ℤ) + i}
    | none => ∅)

/-- The breakpoint trees hold the blocks' values. -/
def BTRel (bt : List (Ordnode ℤ)) (s : State) : Prop :=
  bt.length = numBlocks s + 1 ∧ ∀ j, 1 ≤ j → j ≤ numBlocks s →
    Valid (bt.getD j Ordnode.nil) ∧ tset (bt.getD j Ordnode.nil) = (blk s j).toFinset

theorem key_div (n : ℕ) (v : ℤ) (x : ℕ) (hx : x < n) : (v * n + x) / (n : ℤ) = v := by
  have hn : (n : ℤ) ≠ 0 := by omega
  rw [add_comm, Int.add_mul_ediv_right _ _ hn, Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

theorem key_inj {n : ℕ} {v v' : ℤ} {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (h : v * n + i = v' * n + i') : v = v' ∧ i = i' := by
  have h1 : v = v' := by rw [← key_div n v i hi, ← key_div n v' i' hi', h]
  subst h1
  omega

theorem mem_keysOf_iff (arr : Arr) (k : ℤ) :
    k ∈ keysOf arr ↔ ∃ i < arr.length, ∃ v, arr.getD i none = some v ∧
      k = v * arr.length + i := by
  simp only [keysOf, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, hk⟩
    revert hk
    split
    · rename_i v hv
      intro hk
      exact ⟨i, hi, v, hv, by simpa using hk⟩
    · simp
  · rintro ⟨i, hi, v, hv, rfl⟩
    exact ⟨i, hi, by rw [hv]; simp⟩

theorem mem_vals_iff (arr : Arr) (w : ℤ) :
    w ∈ vals arr ↔ ∃ i < arr.length, arr.getD i none = some w := by
  simp only [vals, List.mem_filterMap, id, exists_eq_right]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi, h]⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by simpa [List.getD_eq_getElem?_getD, hi] using h⟩

theorem lt_of_getD_some {arr : Arr} {x : ℕ} {z : ℤ} (hz : arr.getD x none = some z) :
    x < arr.length := by
  by_contra h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hz
  simp at hz

theorem getD_set_some (arr : Arr) (x i : ℕ) (y : ℤ) (hx : x < arr.length) :
    (arr.set x (some y)).getD i none = if i = x then some y else arr.getD i none := by
  by_cases h : i = x
  · subst h; simp [List.getD_eq_getElem?_getD, hx]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h), h, ↓reduceIte]

theorem image_keysOf (arr : Arr) :
    (keysOf arr).image (· / (arr.length : ℤ)) = (vals arr).toFinset := by
  ext w
  simp only [Finset.mem_image, mem_keysOf_iff, List.mem_toFinset, mem_vals_iff]
  constructor
  · rintro ⟨k, ⟨i, hi, v, hv, rfl⟩, rfl⟩
    exact ⟨i, hi, by rw [key_div _ _ _ hi]; exact hv⟩
  · rintro ⟨i, hi, hw⟩
    exact ⟨_, ⟨i, hi, w, hw, rfl⟩, key_div _ _ _ hi⟩

theorem mem_keysOf (arr : Arr) (x : ℕ) (z : ℤ) (hz : arr.getD x none = some z) :
    z * arr.length + x ∈ keysOf arr := by
  exact (mem_keysOf_iff _ _).2 ⟨x, lt_of_getD_some hz, z, hz, rfl⟩

theorem keysOf_set (arr : Arr) (x : ℕ) (z y : ℤ) (hz : arr.getD x none = some z) :
    keysOf (arr.set x (some y)) =
      insert (y * arr.length + x) ((keysOf arr).erase (z * arr.length + x)) := by
  have hx := lt_of_getD_some hz
  ext k
  simp only [mem_keysOf_iff, Finset.mem_insert, Finset.mem_erase, List.length_set,
    getD_set_some _ _ _ _ hx]
  constructor
  · rintro ⟨i, hi, v, hv, rfl⟩
    split_ifs at hv with h
    · subst h; cases hv; exact Or.inl rfl
    · refine Or.inr ⟨fun he => h (key_inj hi hx he).2, i, hi, v, hv, rfl⟩
  · rintro (rfl | ⟨hne, i, hi, v, hv, rfl⟩)
    · exact ⟨x, hx, y, by simp, rfl⟩
    · refine ⟨i, hi, v, ?_, rfl⟩
      have hix : i ≠ x := by
        rintro rfl
        rw [hz] at hv; cases hv; exact hne rfl
      simpa [hix] using hv

theorem initC_wk (A₀ : List ℤ) (b : ℕ) :
    Valid (initC A₀ b).wk ∧ tset (initC A₀ b).wk = keysOf (A₀.map some) := by
  have hf : (initC A₀ b).wk = ((List.range A₀.length).map
      (fun i : ℕ => (A₀.getD i 0) * (A₀.length : ℤ) + (i : ℤ))).foldl
      (fun t z => Ordnode.insert z t) Ordnode.nil := by
    rw [List.foldl_map]; rfl
  obtain ⟨h1, h2⟩ := buildFold_spec ((List.range A₀.length).map
      (fun i : ℕ => (A₀.getD i 0) * (A₀.length : ℤ) + (i : ℤ))) _ valid_nil
  rw [hf]
  refine ⟨h1, ?_⟩
  rw [h2, tset_nil, Finset.union_empty]
  ext k
  simp only [List.mem_toFinset, List.mem_map, List.mem_range, mem_keysOf_iff, List.length_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, A₀.getD i 0, by simp [List.getD_eq_getElem?_getD, hi], rfl⟩
  · rintro ⟨i, hi, v, hv, rfl⟩
    refine ⟨i, hi, ?_⟩
    simp [List.getD_eq_getElem?_getD, hi] at hv
    simp [List.getD_eq_getElem?_getD, hi, hv]

theorem initC_bt (A₀ : List ℤ) (b : ℕ) : BTRel (initC A₀ b).bt (initC A₀ b).rs.ts.s := by
  refine ⟨by simp [initC], fun j _ hj => ?_⟩
  simp only [initC]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show j < numBlocks (initR A₀ b).ts.s + 1 from Nat.lt_succ_of_le hj)]
  simp only [Option.map_some, Option.getD_some]
  obtain ⟨h1, h2⟩ := buildFold_spec (blk (initR A₀ b).ts.s j) _ valid_nil
  exact ⟨h1, by rw [h2, tset_nil, Finset.union_empty]⟩

end DynLIS
