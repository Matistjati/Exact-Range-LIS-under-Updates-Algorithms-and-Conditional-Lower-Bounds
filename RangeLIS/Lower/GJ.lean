import RangeLIS.Lower.GJLower

/-!
# `lemma-gj-rect-embedding`: statements

The definitions (`gjArr`, `gjQL`, `gjQR`, `gjK`, `gjBPos`, `gjBVal`, `ones`, and the literal
transcription `gjArrRef`) and the comparison with the prose are in `GJDefs.lean`. The proof
of the formula is in `GJProof.lean` (the array as a list of weighted points), `GJUpper.lean`
(upper bound by a potential) and `GJLower.lean` (lower bound by an explicit chain).
-/

namespace RangeLIS.Lower

/-! ### Statements -/

/-- **`lemma-gj-rect-embedding`, the formula** (REPORT.md §2 "Claim (E3, verified
exactly)"): `answer_j = 3(C−j)(R−1) + 3(C−j)(C−j+1) + 3 + max_i (A[j][i] + v_i)`. -/
theorem gj_embedding (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (hR : 0 < R)
    (hW : 3 * C + 1 ≤ W) (j : ℕ) (hj : j < C) :
    rangeLis (gjArr R C W A v) (gjQL R C W A j) (gjQR R C W A j) =
      gjK R C j + maxPlus R (A j) v :=
  GJ.gj_embedding_aux hR hW hj

/-- **Changing `v_i` is one point assignment** (REPORT.md §2: "Each `b_i` is always 2
cells ... so changing `v_i` is one point assignment"). -/
theorem gj_toggle (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) (b : Bool)
    (hi : i < R) :
    gjArr R C W A (Function.update v i b) =
      (gjArr R C W A v).set (gjBPos R C W A i) (some (gjBVal R C W i b)) := by
  have hmid : gjMid R C W (Function.update v i b) =
      (gjMid R C W v).set (2 * (R - 1 - i) + 1) (gjBVal R C W i b) := by
    refine revFlatMap_set (m := 2) (gjBCells R C W v) (gjBCells R C W (Function.update v i b))
      i 1 _ (fun _ => rfl) (fun i' hi' => ?_) ?_ (by omega) R hi
    · simp [gjBCells, Function.update_of_ne hi']
    · simp [gjBCells, gjBVal]
  have hlen : 2 * (R - 1 - i) + 1 < (gjMid R C W v).length := by
    rw [GJ.length_gjMid]; omega
  simp only [gjArr, gjVals, hmid, gjBPos]
  rw [← List.map_set]
  congr 1
  rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by omega)]
  congr 1
  rw [List.set_append_left _ _ (by omega)]
  congr 2
  omega

/-- The assigned position is a position of the array (AGENT_REVIEW6 F3). -/
theorem gj_tpos_lt (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) (hi : i < R) :
    gjBPos R C W A i < (gjArr R C W A v).length := by
  simp only [gjArr, gjVals, gjBPos, List.length_map, List.length_append, GJ.length_gjMid]
  omega

/-- The array reads `v` only below `R`. -/
theorem gj_ext (R C W : ℕ) (A : ℕ → ℕ → Bool) (v v' : ℕ → Bool)
    (h : ∀ i, i < R → v i = v' i) : gjArr R C W A v = gjArr R C W A v' := by
  have hmid : gjMid R C W v = gjMid R C W v' :=
    flatMap_congr_mem (fun i hi => by
      simp [gjBCells, h i (List.mem_range.1 (List.mem_reverse.1 hi))])
  simp only [gjArr, gjVals, hmid]

theorem length_run (W y w : ℕ) : (run W y w).length = w := by simp [run]

theorem tri_closed (k : ℕ) : 2 * tri k = 3 * (k * (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tri]; nlinarith

theorem sum_map_le_const (l : List ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ x, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x
    nlinarith

theorem sum_map_mul_left' (l : List ℕ) (c : ℕ) (f : ℕ → ℕ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem length_gjLeftCol (R C W : ℕ) (A : ℕ → ℕ → Bool) (j : ℕ) :
    (gjLeftCol R C W A j).length =
      1 + 2 * (R * (3 * (C - j))) + ((List.range R).map (fun i => (A j i).toNat)).sum := by
  simp only [gjLeftCol, List.length_append, List.length_flatMap, length_run, List.map_reverse,
    List.sum_reverse, List.sum_map_add, List.map_const', List.length_range,
    List.sum_replicate_nat]
  ring

theorem length_gjRightCol (R C W : ℕ) (j : ℕ) :
    (gjRightCol R C W j).length = R * (3 * (j + 1)) + 1 := by
  simp only [gjRightCol, List.length_append, List.length_flatMap, length_run, List.map_const',
    List.length_range, List.sum_replicate_nat]

/-- **The array length is `Θ(RC²)`** (REPORT.md §2: "`S_l`, `S'_l` and `S_r` each have
total weight `1.5RC(C+1)`"): exactly `N = 2C + 2R + 4.5·RC(C+1) + #ones(A)`. -/
theorem gj_length (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) :
    2 * (gjArr R C W A v).length = 4 * C + 4 * R + 9 * (R * (C * (C + 1))) + 2 * ones R C A := by
  have h1 := GJ.sum_left C C 0 (by omega)
  have h2 := GJ.sum_right C
  have h3 := tri_closed C
  rw [← List.range_eq_range'] at h1
  have hL : (gjLeft R C W A).length = C + 2 * (R * tri C) + ones R C A := by
    have e : ((List.range C).map (fun j => 2 * (R * (3 * (C - j))))).sum = 2 * (R * tri C) := by
      rw [sum_map_mul_left' _ 2 (fun j => R * (3 * (C - j))),
        sum_map_mul_left' _ R (fun j => 3 * (C - j)), h1]
    simp only [gjLeft, List.length_flatMap, length_gjLeftCol, List.sum_map_add,
      List.map_const', List.length_range, List.sum_replicate_nat, e, ones]
    omega
  have hR : ((List.range C).flatMap (gjRightCol R C W)).length = R * tri C + C := by
    have e : ((List.range C).map (fun j => R * (3 * (j + 1)))).sum = R * tri C := by
      rw [sum_map_mul_left' _ R (fun j => 3 * (j + 1)), h2]
    simp only [List.length_flatMap, length_gjRightCol, List.sum_map_add, List.map_const',
      List.length_range, List.sum_replicate_nat, e]
    omega
  simp only [gjArr, gjVals, List.length_map, List.length_append, hL, hR, GJ.length_gjMid]
  nlinarith

/-- `#ones(A) ≤ RC`, so `N ≤ 2C + 2R + 4.5·RC(C+1) + RC`. -/
theorem ones_le (R C : ℕ) (A : ℕ → ℕ → Bool) : ones R C A ≤ R * C := by
  have h := sum_map_le_const (List.range C)
    (fun j => ((List.range R).map (fun i => (A j i).toNat)).sum) R (fun j => by
      have := sum_map_le_const (List.range R) (fun i => (A j i).toNat) 1
        (fun i => toNat_le_one _)
      simpa using this)
  simp only [List.length_range] at h
  rw [Nat.mul_comm]; exact h

end RangeLIS.Lower
