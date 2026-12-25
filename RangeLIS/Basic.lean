import RangeLIS.Spec
import Mathlib.Data.List.Sublists
import Mathlib.Order.Interval.Finset.Nat

/-!
# Basic facts: `lis`, segments, chains

`le_lis`/`exists_lis` are copied (not imported) from `results/sqrt-lis/verification/05-lean/DynLIS/Basic.lean`.
The segment glue rewrites `vals (seg a l r)` as a `filterMap` over positions, which turns
position chains (`IsChain`) into increasing sublists and back.
-/

namespace RangeLIS

theorem le_foldr_max_nat {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_nat_mem_or_zero (L : List ℕ) : L.foldr max 0 = 0 ∨ L.foldr max 0 ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases le_total a (L.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rw [max_eq_left h]
      exact Or.inr (Or.inl rfl)

/-- Every strictly increasing sublist is at most `lis` long. -/
theorem le_lis {l s : List ℤ} (hs : s.Sublist l) (hinc : s.Pairwise (· < ·)) :
    s.length ≤ lis l :=
  le_foldr_max_nat (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_sublists.2 hs, by simpa⟩, rfl⟩)

/-- Some strictly increasing sublist has length `lis`. -/
theorem exists_lis (l : List ℤ) :
    ∃ s : List ℤ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = lis l := by
  have h0 := foldr_max_nat_mem_or_zero
    ((l.sublists.filter (fun s : List ℤ => decide (s.Pairwise (· < ·)))).map List.length)
  rcases h0 with h | h
  · exact ⟨[], List.nil_sublist _, List.Pairwise.nil, by simp only [lis, h, List.length_nil]⟩
  · obtain ⟨s, hs, hlen⟩ := List.mem_map.1 h
    obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
    exact ⟨s, List.mem_sublists.1 hs1, by simpa using hs2, hlen⟩

theorem lis_mono {l₁ l₂ : List ℤ} (h : l₁.Sublist l₂) : lis l₁ ≤ lis l₂ := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis l₁
  exact hlen ▸ le_lis (hs.trans h) hinc

/-! ### Segments as `filterMap` over positions -/

theorem vals_take (b : Arr) (n : ℕ) : vals (b.take n) = (List.range n).filterMap (get b) := by
  induction n with
  | zero => simp [vals]
  | succ n ih =>
    rw [List.take_add_one, List.range_succ, vals, List.filterMap_append, ← vals, ih,
      List.filterMap_append]
    congr 1
    cases h : b[n]? with
    | none => simp [get, h]
    | some x => cases x <;> simp [get, h]

theorem get_drop (a : Arr) (l i : ℕ) : get (a.drop l) i = get a (l + i) := by
  simp [get, List.getElem?_drop]

theorem vals_seg (a : Arr) (l r : ℕ) :
    vals (seg a l r) = (List.range' l (r - l)).filterMap (get a) := by
  rw [seg, List.drop_take, vals_take, List.range'_eq_map_range, List.filterMap_map]
  congr 1
  funext i
  simp [get_drop]

/-! ### Position lists and value lists -/

theorem length_filterMap_get {a : Arr} {c : List ℕ} (h : ∀ i ∈ c, (get a i).isSome) :
    (c.filterMap (get a)).length = c.length := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i (by simp))
    simp [hv, ih (fun j hj => h j (by simp [hj]))]

theorem filterMap_filter_isSome (f : ℕ → Option ℤ) (c : List ℕ) :
    (c.filter (fun i => (f i).isSome)).filterMap f = c.filterMap f := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    cases h : f i <;> simp [h, ih]

/-- An increasing position list inside `[l', r')` is a sublist of the positions. -/
theorem sublist_range'_of {c : List ℕ} {l' r' : ℕ} (hlt : c.Pairwise (· < ·))
    (hmem : ∀ i ∈ c, l' ≤ i ∧ i < r') : c.Sublist (List.range' l' (r' - l')) := by
  have hsub : c ⊆ List.range' l' (r' - l') := fun i hi => by
    obtain ⟨h1, h2⟩ := hmem i hi
    rw [List.mem_range']; exact ⟨i - l', by omega, by omega⟩
  exact List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    (List.subperm_of_subset hlt.nodup hsub) (hlt.imp le_of_lt)
    ((List.pairwise_lt_range' (s := l') (n := r' - l')).imp le_of_lt)

/-- The value relation of `IsChain` is pairwise increase of the values. -/
theorem pairwise_vals_iff {a : Arr} {c : List ℕ} :
    (c.filterMap (get a)).Pairwise (· < ·) ↔
      c.Pairwise (fun i j => ∀ x ∈ get a i, ∀ y ∈ get a j, x < y) := by
  rw [List.pairwise_filterMap]
  rfl

/-- A position list that is a chain (positions and values increasing, all present) inside
`[l', r')` gives an increasing sublist of the segment's values of the same length. -/
theorem chain_to_vals {a : Arr} {c : List ℕ} {l' r' : ℕ}
    (hc : c.Pairwise (fun i j => i < j ∧ ∀ x ∈ get a i, ∀ y ∈ get a j, x < y))
    (hmem : ∀ i ∈ c, l' ≤ i ∧ i < r' ∧ (get a i).isSome) :
    (c.filterMap (get a)).Sublist (vals (seg a l' r')) ∧
      (c.filterMap (get a)).Pairwise (· < ·) ∧ (c.filterMap (get a)).length = c.length := by
  refine ⟨?_, pairwise_vals_iff.2 (hc.imp fun h => h.2),
    length_filterMap_get fun i hi => (hmem i hi).2.2⟩
  rw [vals_seg]
  exact (sublist_range'_of (hc.imp fun h => h.1)
    fun i hi => ⟨(hmem i hi).1, (hmem i hi).2.1⟩).filterMap _

/-- Conversely, a sublist of the segment's values comes from a list of present positions. -/
theorem vals_to_positions {a : Arr} {s : List ℤ} {l' r' : ℕ}
    (hs : s.Sublist (vals (seg a l' r'))) :
    ∃ c : List ℕ, c.Pairwise (· < ·) ∧ (∀ i ∈ c, l' ≤ i ∧ i < r' ∧ (get a i).isSome) ∧
      c.filterMap (get a) = s := by
  rw [vals_seg, List.sublist_filterMap_iff] at hs
  obtain ⟨c₀, hc₀, rfl⟩ := hs
  refine ⟨c₀.filter (fun i => (get a i).isSome), ?_, ?_, filterMap_filter_isSome _ _⟩
  · exact (List.pairwise_lt_range' (s := l') (n := r' - l')).sublist (List.filter_sublist.trans hc₀)
  · intro i hi
    rw [List.mem_filter] at hi
    have h := List.mem_range'.1 (hc₀.subset hi.1)
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨by omega, by omega, hi.2⟩

/-- Every chain is at most the range LIS long. -/
theorem IsChain.length_le {a : Arr} {l r : ℕ} {c : List ℕ} (h : IsChain a l r c) :
    c.length ≤ rangeLis a l r := by
  obtain ⟨hs, hp, hlen⟩ := chain_to_vals (l' := l) (r' := r + 1) h.2
    fun i hi => ⟨(h.1 i hi).1, by have := (h.1 i hi).2.1; omega, (h.1 i hi).2.2⟩
  exact hlen ▸ le_lis hs hp

/-- The segment's values split around a present position `z`. -/
theorem vals_seg_split (a : Arr) {l z r' : ℕ} {v : ℤ} (hl : l ≤ z) (hr : z < r')
    (hv : get a z = some v) :
    vals (seg a l r') = vals (seg a l z) ++ v :: vals (seg a (z + 1) r') := by
  rw [vals_seg, vals_seg, vals_seg]
  have e1 : r' - l = (z - l) + (r' - z) := by omega
  have e2 : r' - z = (r' - (z + 1)) + 1 := by omega
  have e3 : l + 1 * (z - l) = z := by omega
  rw [e1, ← List.range'_append, e3, e2, List.range'_succ, List.filterMap_append,
    List.filterMap_cons, hv]

/-- A sublist all of whose elements satisfy `p` is a sublist of the filter. -/
theorem sublist_filter_of {s l : List ℤ} {p : ℤ → Bool} (hs : s.Sublist l)
    (hp : ∀ x ∈ s, p x = true) : s.Sublist (l.filter p) := by
  have := hs.filter p
  rwa [List.filter_eq_self.2 hp] at this

theorem foldr_max_le {L : List ℕ} {B : ℕ} (h : ∀ x ∈ L, x ≤ B) : L.foldr max 0 ≤ B := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem IsChain.mono_r {a : Arr} {l i r : ℕ} {c : List ℕ} (h : IsChain a l i c) (hir : i ≤ r) :
    IsChain a l r c :=
  ⟨fun j hj => ⟨(h.1 j hj).1, le_trans (h.1 j hj).2.1 hir, (h.1 j hj).2.2⟩, h.2⟩

end RangeLIS
