import RangeLIS.Lower.BandALower
import RangeLIS.Lower.GJ

/-!
# `lemma-gadget-a-band`: statements

The definitions and the comparison with the prose are in `BandADefs.lean`. The proof of the
formula is in `BandAProof.lean` (points, levels, row sums), `BandAUpper.lean` (upper bound
by a potential) and `BandALower.lean` (lower bound by an explicit chain).
-/

namespace RangeLIS.Lower

/-! ### Statements -/

/-- The script's split is a split. -/
theorem bandSplit_script (R C : ℕ) (M : ℕ → ℕ → Bool) :
    BandSplit R C M (bandLb C M) (bandRb C M) := by
  intro m i _ _
  simp only [bandLb, bandRb]
  cases M m i <;> cases bandM C M (m + 1) i <;> rfl

/-- **`lemma-gadget-a-band`, the formula** (agentA/REPORT.md §1 "Claim"):
`answer_j = (C−j)(3R+4) + 1 + max_i (M[j][i] + v_i)` with 0-based `j`. -/
theorem band_formula (R C W : ℕ) (M : ℕ → ℕ → Bool) (Lb Rb : ℕ → ℕ → Bool)
    (hs : BandSplit R C M Lb Rb) (v : ℕ → Bool) (hR : 0 < R) (hW : 3 * R + 1 ≤ W)
    (j : ℕ) (hj : j < C) :
    rangeLis (bandArr R C W Lb Rb v) (bandQL R C W Lb j) (bandQR R C W Lb Rb j) =
      bandK R C j + maxPlus R (M j) v :=
  Band.band_formula_aux hs hR hW hj

/-- **Flipping `v_i` is one point assignment** (agentA/REPORT.md §1 "Centre"). -/
theorem band_toggle (R C W : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) (b : Bool)
    (hi : i < R) :
    bandArr R C W Lb Rb (Function.update v i b) =
      (bandArr R C W Lb Rb v).set (bandTPos R C W Lb i) (some (bandTVal C W i b)) := by
  have hmid : bandMid R C W (Function.update v i b) =
      (bandMid R C W v).set (2 * (R - 1 - i) + 1) (bandTVal C W i b) := by
    refine revFlatMap_set (m := 2)
      (fun i => [((bandYc C i * W : ℕ) : ℤ), ((bandYc C i * W + (v i).toNat : ℕ) : ℤ)])
      (fun i' => [((bandYc C i' * W : ℕ) : ℤ),
        ((bandYc C i' * W + (Function.update v i b i').toNat : ℕ) : ℤ)])
      i 1 _ (fun _ => rfl) (fun i' hi' => ?_) ?_ (by omega) R hi
    · simp [Function.update_of_ne hi']
    · simp [bandTVal]
  have hlen : 2 * (R - 1 - i) + 1 < (bandMid R C W v).length := by
    rw [Band.length_bandMid]; omega
  simp only [bandArr, bandVals, hmid, bandTPos]
  rw [← List.map_set]
  congr 1
  rw [List.append_assoc, List.append_assoc, List.set_append_right _ _ (by omega)]
  congr 1
  rw [List.set_append_left _ _ (by omega)]
  congr 2
  omega

/-- The assigned position is a position of the array (AGENT_REVIEW6 F3). -/
theorem band_tpos_lt (R C W : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) (i : ℕ) (hi : i < R) :
    bandTPos R C W Lb i < (bandArr R C W Lb Rb v).length := by
  simp only [bandArr, bandVals, bandTPos, List.length_map, List.length_append,
    Band.length_bandMid]
  omega

/-- The array reads `v` only below `R`. -/
theorem band_ext (R C W : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v v' : ℕ → Bool)
    (h : ∀ i, i < R → v i = v' i) : bandArr R C W Lb Rb v = bandArr R C W Lb Rb v' := by
  have hmid : bandMid R C W v = bandMid R C W v' :=
    flatMap_congr_mem (fun i hi => by
      simp [h i (List.mem_range.1 (List.mem_reverse.1 hi))])
  simp only [bandArr, bandVals, hmid]

/-- `Σ_{i<R} f i` for a 0/1 row. -/
def rowSum (R : ℕ) (f : ℕ → Bool) : ℕ := ((List.range R).map (fun i => (f i).toNat)).sum

theorem sum_congr_mem (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem length_bandLeftRow (R C W : ℕ) (Lb : ℕ → ℕ → Bool) (m : ℕ) :
    (bandLeftRow R C W Lb m).length = tri R + rowSum R (Lb m) := by
  simp only [bandLeftRow, List.length_flatMap, length_run, List.map_reverse, List.sum_reverse,
    List.sum_map_add, GJ.sum_right, rowSum]

theorem length_bandRightRow (R C W : ℕ) (Rb : ℕ → ℕ → Bool) (m : ℕ) :
    (bandRightRow R C W Rb m).length = tri R + rowSum R (Rb m) := by
  have h := GJ.sum_left R R 0 (by omega)
  rw [← List.range_eq_range'] at h
  simp only [bandRightRow, List.length_flatMap, length_run, List.map_reverse, List.sum_reverse,
    List.sum_map_add, h, rowSum]

/-- Summing the split over a row: `ΣLb + ΣRb + ΣM[m+1] = R + ΣM[m]`. -/
theorem rowSum_split {R C : ℕ} {M Lb Rb : ℕ → ℕ → Bool} (hs : BandSplit R C M Lb Rb) {m : ℕ}
    (hm : m < C) :
    rowSum R (Lb m) + rowSum R (Rb m) + rowSum R (bandM C M (m + 1)) = R + rowSum R (M m) := by
  have h := sum_congr_mem (List.range R)
    (fun i => (Lb m i).toNat + (Rb m i).toNat + (bandM C M (m + 1) i).toNat)
    (fun i => 1 + (M m i).toNat) (fun i hi => hs m i hm (List.mem_range.1 hi))
  simp only [List.sum_map_add, List.map_const', List.length_range, List.sum_replicate_nat,
    Nat.mul_one] at h
  exact h

/-- **Size `Θ(C·R²)`** (agentA/REPORT.md §1 "Size"): exactly
`N = C·R·(3R+4) + 2R + #ones(M[0])`; `13,344` for `C = R = 16` and `M = 0`.
The hypothesis `0 < C` is needed: for `C = 0` the array is only the `2R` centre cells,
while the right side still counts the ones of row 0 of `M` (a row the gadget never reads). -/
theorem band_length (R C W : ℕ) (M : ℕ → ℕ → Bool) (Lb Rb : ℕ → ℕ → Bool)
    (hs : BandSplit R C M Lb Rb) (v : ℕ → Bool) (hC : 0 < C) :
    (bandArr R C W Lb Rb v).length =
      C * R * (3 * R + 4) + 2 * R + ((List.range R).map (fun i => (M 0 i).toNat)).sum := by
  have key : ∀ k, k ≤ C →
      ((List.range k).map (fun m => rowSum R (Lb m))).sum +
        ((List.range k).map (fun m => rowSum R (Rb m))).sum + rowSum R (bandM C M k) =
          k * R + rowSum R (M 0) := by
    intro k
    induction k with
    | zero => intro _; simp [rowSum, bandM, hC]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := rowSum_split hs (show k < C by omega)
      have h3 : rowSum R (bandM C M k) = rowSum R (M k) := by
        simp [rowSum, bandM, show k < C by omega]
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_mul]
      omega
  have hk := key C (le_refl _)
  have h0 : rowSum R (bandM C M C) = 0 := by simp [rowSum, bandM]
  have h3 := tri_closed R
  have hL : (bandLeft R C W Lb).length =
      C * tri R + ((List.range C).map (fun m => rowSum R (Lb m))).sum := by
    simp only [bandLeft, List.length_flatMap, length_bandLeftRow, List.sum_map_add,
      List.map_const', List.length_range, List.sum_replicate_nat]
  have hRt : ((List.range C).reverse.flatMap (bandRightRow R C W Rb)).length =
      C * tri R + ((List.range C).map (fun m => rowSum R (Rb m))).sum := by
    simp only [List.length_flatMap, length_bandRightRow, List.map_reverse, List.sum_reverse,
      List.sum_map_add, List.map_const', List.length_range, List.sum_replicate_nat]
  simp only [bandArr, bandVals, List.length_map, List.length_append, hL, hRt,
    Band.length_bandMid]
  simp only [rowSum] at hk h0 ⊢
  nlinarith

end RangeLIS.Lower
