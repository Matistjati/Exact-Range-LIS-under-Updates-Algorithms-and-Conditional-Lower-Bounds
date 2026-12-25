import RangeLIS.Pivot

/-!
# M4: the pivot instances of `RESULT.md` §4 (review SF2)

For a sampled pivot `z` with value `v`, RESULT §4 maintains two one-sided instances of the
prefix structure of §3:

* the **right instance**: positions `i > z` with `A[i] > v`, queried by prefix through `r`;
* the **left instance**: positions `i < z` with `A[i] < v`, queried by suffix from `l`, which
  reverse-negation turns into a prefix query.

Here an instance is a *masked array* of the same length (filtered-out slots are absent),
so it can be fed to the basket model of `Basket.lean` unchanged. The filters are strict
(`<`, `>`); R3 shows a non-strict filter breaks Q4a. Statement-level definitions:
`maskR`, `maskL`, `revNeg` (trusted surface, added 2026-11-09).
-/

namespace RangeLIS

/-- Right instance of the pivot `z` with value `v`: slot `i` keeps its value iff `z < i`
and the value is `> v`; every other slot is absent. -/
def maskR (a : Arr) (z : ℕ) (v : ℤ) : Arr :=
  a.mapIdx (fun i o => if z < i then o.filter (fun x => decide (v < x)) else none)

/-- Left instance of the pivot `z` with value `v`: slot `i` keeps its value iff `i < z`
and the value is `< v`. -/
def maskL (a : Arr) (z : ℕ) (v : ℤ) : Arr :=
  a.mapIdx (fun i o => if i < z then o.filter (fun x => decide (x < v)) else none)

/-- Reverse-negation: slot `i` of `revNeg b` is slot `b.length - 1 - i` of `b`, negated. -/
def revNeg (b : Arr) : Arr := b.reverse.map (Option.map Neg.neg)

/-! ### Helpers -/

theorem get_eq_none_of_le {a : Arr} {i : ℕ} (h : a.length ≤ i) : get a i = none := by
  simp [get, List.getElem?_eq_none h]

theorem get_maskR (a : Arr) (z : ℕ) (v : ℤ) (i : ℕ) :
    get (maskR a z v) i = if z < i then (get a i).filter (fun x => decide (v < x)) else none := by
  unfold get maskR
  rw [List.getElem?_mapIdx]
  cases a[i]? <;> split_ifs <;> simp

theorem get_maskL (a : Arr) (z : ℕ) (v : ℤ) (i : ℕ) :
    get (maskL a z v) i = if i < z then (get a i).filter (fun x => decide (x < v)) else none := by
  unfold get maskL
  rw [List.getElem?_mapIdx]
  cases a[i]? <;> split_ifs <;> simp

/-- A `filterMap` over `[s, s+n)` is a `filterMap` over `[0, N)` of the function cut to
`[s, s+n)`. -/
theorem filterMap_range'_eq {β : Type*} (g : ℕ → Option β) (s n N : ℕ) (h : s + n ≤ N) :
    (List.range' s n).filterMap g =
      (List.range' 0 N).filterMap (fun i => if s ≤ i ∧ i < s + n then g i else none) := by
  have e : List.range' 0 s ++ (List.range' s n ++ List.range' (s + n) (N - (s + n))) =
      List.range' 0 N := by
    rw [show List.range' s n ++ List.range' (s + n) (N - (s + n)) =
        List.range' s (n + (N - (s + n))) by simp]
    rw [show List.range' 0 s ++ List.range' s (n + (N - (s + n))) =
        List.range' 0 (s + (n + (N - (s + n)))) by
      simpa using (List.range'_append (s := 0) (m := s) (n := n + (N - (s + n))) (step := 1))]
    congr 1
    omega
  rw [← e, List.filterMap_append, List.filterMap_append]
  have n1 : (List.range' 0 s).filterMap
      (fun i => if s ≤ i ∧ i < s + n then g i else none) = [] :=
    List.filterMap_eq_nil_iff.2 fun i hi => by
      have := List.mem_range'_1.1 hi
      exact if_neg (by omega)
  have n2 : (List.range' (s + n) (N - (s + n))).filterMap
      (fun i => if s ≤ i ∧ i < s + n then g i else none) = [] :=
    List.filterMap_eq_nil_iff.2 fun i hi => by
      have := List.mem_range'_1.1 hi
      exact if_neg (by omega)
  rw [n1, n2, List.nil_append, List.append_nil]
  refine List.filterMap_congr fun j hj => ?_
  have := List.mem_range'_1.1 hj
  exact (if_pos (show s ≤ j ∧ j < s + n by omega)).symm

theorem vals_map_neg (L : Arr) : vals (L.map (Option.map Neg.neg)) = (vals L).map Neg.neg := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    cases o <;> simp_all [vals]

theorem lis_le_revNeg (L : List ℤ) : lis L ≤ lis (L.reverse.map Neg.neg) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis L
  rw [← hlen]
  have := le_lis (s := s.reverse.map Neg.neg) (hs.reverse.map _) (by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hinc.imp fun h => by omega)
  simpa using this

theorem lis_revNeg (L : List ℤ) : lis (L.reverse.map Neg.neg) = lis L := by
  apply le_antisymm
  · have := lis_le_revNeg (L.reverse.map Neg.neg)
    simpa [List.map_reverse, List.map_map] using this
  · exact lis_le_revNeg L

/-- Masks and reverse-negation keep the length (the instance has the same fixed slots). -/
theorem length_masks (a : Arr) (z : ℕ) (v : ℤ) :
    (maskR a z v).length = a.length ∧ (maskL a z v).length = a.length ∧
      (revNeg a).length = a.length := by
  simp [maskR, maskL, revNeg]

/-- **M4a** `R_z(r)` is a prefix query on the right instance. -/
theorem rightLis_eq_mask (a : Arr) (v : ℤ) (z r : ℕ) :
    rightLis a v z r = rangeLis (maskR a z v) 0 r := by
  unfold rightLis rangeLis
  rw [vals_seg, vals_seg, List.filter_filterMap,
    filterMap_range'_eq _ (z + 1) (r + 1 - (z + 1)) (r + z + 2) (by omega),
    filterMap_range'_eq _ 0 (r + 1 - 0) (r + z + 2) (by omega)]
  congr 1
  apply List.filterMap_congr
  intro i hi
  rw [List.mem_range'_1] at hi
  rw [get_maskR]
  have e1 : r + 1 - (z + 1) = r - z := by omega
  have e2 : r + 1 - 0 = r + 1 := by omega
  simp only [e1, e2]
  split_ifs <;> first | rfl | omega

/-- **M4b** `P_z(l)` is a suffix query on the left instance. -/
theorem leftLis_eq_mask (a : Arr) (v : ℤ) (l z : ℕ) :
    leftLis a v l z = rangeLis (maskL a z v) l (a.length - 1) := by
  unfold leftLis rangeLis
  rw [vals_seg, vals_seg, List.filter_filterMap,
    filterMap_range'_eq _ l (z - l) (l + z + a.length + 1) (by omega),
    filterMap_range'_eq _ l (a.length - 1 + 1 - l) (l + z + a.length + 1) (by omega)]
  congr 1
  apply List.filterMap_congr
  intro i hi
  rw [List.mem_range'_1] at hi
  rw [get_maskL]
  by_cases hi : a.length ≤ i
  · rw [get_eq_none_of_le hi]; split_ifs <;> rfl
  · split_ifs <;> first | rfl | omega

/-- **M4c** Reverse-negation turns a suffix query into a prefix query. -/
theorem rangeLis_revNeg (b : Arr) (l : ℕ) (hl : l < b.length) :
    rangeLis b l (b.length - 1) = rangeLis (revNeg b) 0 (b.length - 1 - l) := by
  unfold rangeLis revNeg seg
  rw [List.drop_zero, ← List.map_take, List.take_reverse, vals_map_neg, vals, vals,
    List.filterMap_reverse, lis_revNeg, List.take_of_length_le (by omega)]
  congr 3
  omega

/-- **M4b′** `P_z(l)` is a prefix query on the reverse-negated left instance. -/
theorem leftLis_eq_revNeg (a : Arr) (v : ℤ) (l z : ℕ) (hl : l < a.length) :
    leftLis a v l z = rangeLis (revNeg (maskL a z v)) 0 (a.length - 1 - l) := by
  have h := rangeLis_revNeg (maskL a z v) l (by rw [(length_masks a z v).2.1]; exact hl)
  rw [(length_masks a z v).2.1] at h
  rw [leftLis_eq_mask, h]

/-- **M4d** An assignment at `x ≠ z` keeps the pivot's value (so its instances are not
rebuilt). -/
theorem get_set_ne (a : Arr) (x z : ℕ) (o : Option ℤ) (hx : x ≠ z) :
    get (a.set x o) z = get a z := by
  simp [get, List.getElem?_set_ne hx]

/-- **M4e** An assignment `A[x] := o` is the single assignment `x := (masked o)` on the right
instance (at most one point changes). -/
theorem maskR_set (a : Arr) (z : ℕ) (v : ℤ) (x : ℕ) (o : Option ℤ) :
    maskR (a.set x o) z v =
      (maskR a z v).set x (if z < x then o.filter (fun y => decide (v < y)) else none) := by
  unfold maskR
  rw [List.mapIdx_set]

/-- **M4e** The same for the left instance. -/
theorem maskL_set (a : Arr) (z : ℕ) (v : ℤ) (x : ℕ) (o : Option ℤ) :
    maskL (a.set x o) z v =
      (maskL a z v).set x (if x < z then o.filter (fun y => decide (y < v)) else none) := by
  unfold maskL
  rw [List.mapIdx_set]

/-- **M4e** … and one assignment stays one assignment after reverse-negation. -/
theorem revNeg_set (b : Arr) (x : ℕ) (o : Option ℤ) (hx : x < b.length) :
    revNeg (b.set x o) = (revNeg b).set (b.length - 1 - x) (o.map Neg.neg) := by
  unfold revNeg
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_set, List.length_set,
    List.length_reverse, List.length_map] at h₁ h₂ ⊢
  split_ifs with ha hb hb <;> first | rfl | omega

end RangeLIS
