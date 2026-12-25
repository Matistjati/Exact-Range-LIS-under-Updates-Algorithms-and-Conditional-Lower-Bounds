import RangeLIS.Instance
import RangeLIS.Prefix

/-!
# The pivot instances at the level of runs (review AGENT_REVIEW2 SF-B)

`Instance.lean` shows that one assignment is one assignment on each instance. Here the
whole sequence: a basket copy whose initial array is an instance and which is fed the
*translated* ops holds the instance of the current array. With Q7 this gives the
one-sided answers `R_z(r)` and `P_z(l)` that the combiner (Q5) consumes.

The pivot value `v` is a fixed parameter: if an op hits the pivot slot `z` itself, the
current array's pivot value may differ from `v`, and RESULT §4 rebuilds both instances of
`z`; the lemmas below still describe the masks for the *old* `v`.

Statement-level definitions (trusted surface, added 2026-11-09, NEEDS REVIEW):
`opsApply`, `maskOpR`, `maskOpL`, `revOp`.
-/

namespace RangeLIS

open RangeLIS.Basket

/-- The plain array semantics of a sequence of assignments `A[p] := o`. -/
def opsApply (a : Arr) (ops : List (ℕ × Option ℤ)) : Arr :=
  ops.foldl (fun a po => a.set po.1 po.2) a

/-- An assignment translated to the right instance of pivot `(z, v)`. -/
def maskOpR (z : ℕ) (v : ℤ) (po : ℕ × Option ℤ) : ℕ × Option ℤ :=
  (po.1, if z < po.1 then po.2.filter (fun y => decide (v < y)) else none)

/-- An assignment translated to the left instance of pivot `(z, v)`. -/
def maskOpL (z : ℕ) (v : ℤ) (po : ℕ × Option ℤ) : ℕ × Option ℤ :=
  (po.1, if po.1 < z then po.2.filter (fun y => decide (y < v)) else none)

/-- An assignment translated through reverse-negation of an array of length `n`. Only
meaningful for `po.1 < n`: for `po.1 ≥ n` the index `n - 1 - po.1` truncates to `0`, so
out-of-range ops must be dropped first (`revNeg_opsApply`). -/
def revOp (n : ℕ) (po : ℕ × Option ℤ) : ℕ × Option ℤ :=
  (n - 1 - po.1, po.2.map Neg.neg)

theorem length_opsApply (a : Arr) (ops : List (ℕ × Option ℤ)) :
    (opsApply a ops).length = a.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih => simp only [opsApply, List.foldl_cons] at ih ⊢; rw [ih, List.length_set]

/-- **SF-B** The right instance of the current array is the right instance of the initial
array after the translated ops. -/
theorem maskR_opsApply (z : ℕ) (v : ℤ) (ops : List (ℕ × Option ℤ)) (a : Arr) :
    maskR (opsApply a ops) z v = opsApply (maskR a z v) (ops.map (maskOpR z v)) := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    simp only [opsApply, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, maskR_set]; rfl

/-- **SF-B** The same for the left instance. -/
theorem maskL_opsApply (z : ℕ) (v : ℤ) (ops : List (ℕ × Option ℤ)) (a : Arr) :
    maskL (opsApply a ops) z v = opsApply (maskL a z v) (ops.map (maskOpL z v)) := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    simp only [opsApply, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, maskL_set]; rfl

/-- **SF-B** Reverse-negation of the current array, with **out-of-range ops dropped**
(they do not change the array, and `revOp` would misplace them at slot `0`). -/
theorem revNeg_opsApply (ops : List (ℕ × Option ℤ)) (b : Arr) :
    revNeg (opsApply b ops) =
      opsApply (revNeg b) ((ops.filter (fun po => po.1 < b.length)).map (revOp b.length)) := by
  induction ops generalizing b with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨p, o⟩ := op
    simp only [opsApply, List.foldl_cons] at ih ⊢
    by_cases hp : p < b.length
    · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.foldl_cons, ih,
        List.length_set, revNeg_set b p o hp]
      rfl
    · rw [List.filter_cons_of_neg (by simpa using hp), List.set_eq_of_length_le (by omega),
        ih]

/-- **SF-B** A copy started on the right instance and fed the translated ops holds the
right instance of the current array. -/
theorem run_maskR (a₀ : Arr) (z : ℕ) (v : ℤ) (w res : ℕ) (ops : List (ℕ × Option ℤ)) :
    (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1.arr =
      maskR (opsApply a₀ ops) z v := by
  rw [maskR_opsApply, runI, run_arr]; rfl

/-- **SF-B** A copy started on the reverse-negated left instance and fed the translated
in-range ops holds the reverse-negated left instance of the current array. -/
theorem run_maskL (a₀ : Arr) (z : ℕ) (v : ℤ) (w res : ℕ) (ops : List (ℕ × Option ℤ)) :
    (runI ⟨revNeg (maskL a₀ z v), w, res⟩
        (((ops.map (maskOpL z v)).filter (fun po => po.1 < a₀.length)).map
          (revOp a₀.length))).1.arr =
      revNeg (maskL (opsApply a₀ ops) z v) := by
  rw [maskL_opsApply, revNeg_opsApply, runI, run_arr, (length_masks a₀ z v).2.1]; rfl

/-- **SF-B** With Q7's premises on the right-instance copy, its prefix answer is
`R_z(r)` of the current array. -/
theorem right_instance_exact (a₀ : Arr) (z : ℕ) (v : ℤ) (w res r : ℕ)
    (ops : List (ℕ × Option ℤ))
    (hf : (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1.failed = false)
    (U : List ℕ)
    (hU : IsChain (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1.arr 0 r U)
    (hlen : U.length =
      rangeLis (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1.arr 0 r)
    (hhit : ∀ m ∈ bLayers (maskR a₀ z v) w res, m ≤ rangeLis (maskR a₀ z v) 0 r →
      ∃ j ∈ U, (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1.orig j = true ∧
        layer (maskR a₀ z v) j = m) :
    answer ⟨maskR a₀ z v, w, res⟩ (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1 r =
      rightLis (opsApply a₀ ops) v z r := by
  rw [answer_exact _ _ r hf U hU hlen hhit, run_maskR, rightLis_eq_mask]

/-- **SF-B** With Q7's premises on the left-instance copy, its prefix answer at
`n - 1 - l` is `P_z(l)` of the current array (`l < n`). -/
theorem left_instance_exact (a₀ : Arr) (z : ℕ) (v : ℤ) (w res l : ℕ)
    (ops : List (ℕ × Option ℤ)) (hl : l < a₀.length)
    (hf : (runI ⟨revNeg (maskL a₀ z v), w, res⟩ (((ops.map (maskOpL z v)).filter
      (fun po => po.1 < a₀.length)).map (revOp a₀.length))).1.failed = false)
    (U : List ℕ)
    (hU : IsChain (runI ⟨revNeg (maskL a₀ z v), w, res⟩ (((ops.map (maskOpL z v)).filter
      (fun po => po.1 < a₀.length)).map (revOp a₀.length))).1.arr 0 (a₀.length - 1 - l) U)
    (hlen : U.length = rangeLis (runI ⟨revNeg (maskL a₀ z v), w, res⟩
      (((ops.map (maskOpL z v)).filter (fun po => po.1 < a₀.length)).map
        (revOp a₀.length))).1.arr 0 (a₀.length - 1 - l))
    (hhit : ∀ m ∈ bLayers (revNeg (maskL a₀ z v)) w res,
      m ≤ rangeLis (revNeg (maskL a₀ z v)) 0 (a₀.length - 1 - l) →
      ∃ j ∈ U, (runI ⟨revNeg (maskL a₀ z v), w, res⟩ (((ops.map (maskOpL z v)).filter
        (fun po => po.1 < a₀.length)).map (revOp a₀.length))).1.orig j = true ∧
        layer (revNeg (maskL a₀ z v)) j = m) :
    answer ⟨revNeg (maskL a₀ z v), w, res⟩ (runI ⟨revNeg (maskL a₀ z v), w, res⟩
      (((ops.map (maskOpL z v)).filter (fun po => po.1 < a₀.length)).map
        (revOp a₀.length))).1 (a₀.length - 1 - l) =
      leftLis (opsApply a₀ ops) v l z := by
  rw [answer_exact _ _ _ hf U hU hlen hhit, run_maskL,
    leftLis_eq_revNeg _ v l z (by rw [length_opsApply]; exact hl), length_opsApply]

end RangeLIS
