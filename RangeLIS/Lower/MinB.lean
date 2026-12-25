import RangeLIS.Lower.MinBDefs
import RangeLIS.Lower.GJ
import RangeLIS.Lower.MinBLower

/-!
# `lemma-gadget-b-min`: statements

The definitions and the comparison with the prose are in `MinBDefs.lean`.
`min_toggle`, `min_ext` and `min_length_le` are proved here. The proof of `min_formula` is
in `MinBSums.lean` (the sums `g`, `gR` of `HANDOFF_lower.md` §5.2 and facts G1–G3),
`MinBProof.lean` (the array as a list of weighted points), `MinBUpper.lean` (upper bound by
the potential of §5.2) and `MinBLower.lean` (lower bound by an explicit chain).
-/

namespace RangeLIS.Lower

theorem map_eq_flatMap_singleton {α β : Type} (l : List α) (f : α → β) :
    l.map f = l.flatMap (fun x => [f x]) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem sum_map_le_const_mem (l : List ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    nlinarith

/-! ### Statements -/

/-- **`lemma-gadget-b-min`, the formula** (agentB/REPORT.md §1 "Claim"):
`LIS(slab [a_j, a'_j]) = 2 + 3(Q−j)(T+1) + max_i (M[j][i] + v_i)`. -/
theorem min_formula (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (hT : 0 < T)
    (hS : 3 * min Q T + 1 ≤ S) (j : ℕ) (hj : j < Q) :
    rangeLis (minArr Q T S M v) (minQL Q T S M j) (minQR Q T S M j) =
      minK Q T j + maxPlus T (M j) v :=
  MinB.min_formula_aux hT hS hj

/-- **Toggling `b_i` is one point assignment** (value `(i+1)Y·S` or `−1`). -/
theorem min_toggle (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) (b : Bool)
    (hi : i < T) :
    minArr Q T S M (Function.update v i b) =
      (minArr Q T S M v).set (minTPos Q T S M i) (some (minTVal Q S i b)) := by
  have hmid : minMid Q T S (Function.update v i b) =
      (minMid Q T S v).set (1 * (T - 1 - i) + 0) (minTVal Q S i b) := by
    unfold minMid
    rw [map_eq_flatMap_singleton, map_eq_flatMap_singleton]
    refine revFlatMap_set (m := 1) (fun i => [minTVal Q S i (v i)])
      (fun i' => [minTVal Q S i' (Function.update v i b i')])
      i 0 _ (fun _ => rfl) (fun i' hi' => ?_) ?_ (by omega) T hi
    · simp [Function.update_of_ne hi']
    · simp
  have hlen : (minMid Q T S v).length = T := by simp [minMid]
  simp only [minArr, minVals, hmid, minTPos]
  rw [← List.map_set]
  congr 1
  rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by omega)]
  congr 1
  rw [List.set_append_left _ _ (by omega)]
  congr 2
  omega

/-- The assigned position is a position of the array (AGENT_REVIEW6 F3). -/
theorem min_tpos_lt (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) (hi : i < T) :
    minTPos Q T S M i < (minArr Q T S M v).length := by
  simp only [minArr, minVals, minTPos, minMid, List.length_map, List.length_append,
    List.length_reverse, List.length_range]
  omega

/-- The array reads `v` only below `T`. -/
theorem min_ext (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v v' : ℕ → Bool)
    (h : ∀ i, i < T → v i = v' i) : minArr Q T S M v = minArr Q T S M v' := by
  have hmid : minMid Q T S v = minMid Q T S v' :=
    List.map_congr_left (fun i hi => by
      rw [h i (List.mem_range.1 (List.mem_reverse.1 hi))])
  simp only [minArr, minVals, hmid]

/-- **Size** (agentB/REPORT.md §1: "`N ≤ 9QT·min(Q,T) + O(QT)`"), with the `O(QT)` term
explicit. -/
theorem min_length_le (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) :
    (minArr Q T S M v).length ≤ 9 * (Q * T * min Q T) + (Q * T + 2 * Q + T) := by
  have hcol : ∀ j, (minLeftCol Q T S M j).length ≤ 1 + T * (3 * min Q T) + T * (3 * min Q T + 1) := by
    intro j
    have h1 := sum_map_le_const_mem (List.range T) (fun i => 3 * min (Q - j) (i + 1))
      (3 * min Q T) (fun i hi => by have := List.mem_range.1 hi; omega)
    have h2 := sum_map_le_const_mem (List.range T)
      (fun i => 3 * min (Q - j) (i + 1) + (M j i).toNat) (3 * min Q T + 1) (fun i hi => by
        have := List.mem_range.1 hi; have := toNat_le_one (M j i); omega)
    simp only [List.length_range] at h1 h2
    simp only [minLeftCol, List.length_append, List.length_flatMap, length_run,
      List.map_reverse, List.sum_reverse]
    omega
  have hrc : ∀ j', j' < Q → (minRightCol Q T S j').length ≤ T * (3 * min Q T) + 1 := by
    intro j' hj'
    have h1 := sum_map_le_const_mem (List.range T) (fun i => 3 * min (j' + 1) (T - i))
      (3 * min Q T) (fun i hi => by have := List.mem_range.1 hi; omega)
    simp only [List.length_range] at h1
    simp only [minRightCol, List.length_append, List.length_flatMap, length_run]
    omega
  have hL := sum_map_le_const_mem (List.range Q) (fun j => (minLeftCol Q T S M j).length) _
    (fun j _ => hcol j)
  have hR := sum_map_le_const_mem (List.range Q) (fun j' => (minRightCol Q T S j').length) _
    (fun j' hj' => hrc j' (List.mem_range.1 hj'))
  simp only [List.length_range] at hL hR
  simp only [minArr, minVals, minLeft, List.length_map, List.length_append,
    List.length_flatMap, minMid, List.length_reverse, List.length_range]
  nlinarith

end RangeLIS.Lower
