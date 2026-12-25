import RangeLIS.Lower.MinBUpper

/-!
# Min gadget, lower bound: the chain; and the assembled formula

For a row `i < T` (`ω = Q − j`), the chain
`a_j, l_{j,0} … l_{j,i−1}, l'_{j,i}, l_{j+1,i} … l_{Q−1,i}, [b_i if v_i], r_{i,0} … r_{i,ω−2},
 r_{i,ω−1} … r_{T−1,ω−1}, a'` (the last `a'` closes right column `ω−1`) has weight
`2 + 3ω(i+1) + 3ω(T−i) + M[j][i] + v_i = minK + M[j][i] + v_i`: the left part is the sum `g` of
§5.2 at the top column (G3), the right part is `gR` at column 0 (mirrored G3).
-/

namespace RangeLIS.Lower.MinB
open RangeLIS.Lower GP

variable {Q T S : ℕ} {M : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

/-- The chain through row `i`. -/
def chain (Q T j : ℕ) (v : ℕ → Bool) (i : ℕ) : List GP :=
  ((([a j] ++ (List.range i).map (fun i' => l i' j) ++ [t i j]) ++
      (List.range' (j + 1) (Q - j - 1)).map (fun c => l i c)) ++ (if v i then [b i] else [])) ++
    ((List.range (Q - j - 1)).map (fun d => r i d) ++
      ((List.range' i (T - i)).map (fun i' => r i' (Q - j - 1)) ++ [a' (Q - j - 1)]))

theorem chain_sublist {i : ℕ} (hi : i < T) (hj : j < Q) :
    (chain Q T j v i).Sublist (slab T Q j) := by
  have e1 : List.range' j (Q - j) = j :: List.range' (j + 1) (Q - j - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, Q - j = k + 1 := ⟨Q - j - 1, by omega⟩
    rw [hk]; simp [List.range'_succ]
  have e2 : List.range (Q - j) = List.range (Q - j - 1) ++ [Q - j - 1] := by
    obtain ⟨k, hk⟩ : ∃ k, Q - j = k + 1 := ⟨Q - j - 1, by omega⟩
    rw [hk]; simp [List.range_succ]
  have e3 : List.range T = List.range i ++ List.range' i (T - i) := range_split hi.le
  unfold chain slab
  rw [e1, e2, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton]
  refine List.Sublist.append (List.Sublist.append (List.Sublist.append ?_ ?_) ?_)
    (List.Sublist.append ?_ ?_)
  · unfold leftCol
    refine List.Sublist.append (List.Sublist.append (List.Sublist.refl _) ?_) ?_
    · exact (List.range_sublist.2 hi.le).map _
    · exact List.singleton_sublist.2 (List.mem_map.2 ⟨i, by simp [hi], rfl⟩)
  · refine map_sublist_flatMap _ _ _ (fun c _ => ?_)
    simp [leftCol, hi]
  · split_ifs
    · refine List.singleton_sublist.2 ?_
      simp only [mid, List.mem_flatMap, List.mem_reverse, List.mem_range]
      exact ⟨i, hi, by simp⟩
    · exact List.nil_sublist _
  · refine map_sublist_flatMap _ _ _ (fun d _ => ?_)
    simp [rightCol, hi]
  · unfold rightCol
    refine List.Sublist.append ?_ (List.Sublist.refl _)
    rw [e3]
    exact (List.sublist_append_right _ _).map _

/-- Along the chain the levels strictly increase. -/
theorem chain_levels {i : ℕ} (hi : i < T) (hj : j < Q) :
    (chain Q T j v i).Pairwise (fun p q =>
      blk T v p < blk T v q ∨ (blk T v p = blk T v q ∧ off Q p < off Q q)) := by
  cases hv : v i <;>
  simp only [chain, hv, ↓reduceIte, Bool.false_eq_true, List.append_nil,
    List.pairwise_append, List.pairwise_map, pairwise_range_iff,
    pairwise_range'_iff, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_cons, List.mem_range, List.mem_range'_1, blk, off, false_imp_iff, implies_true, and_true, true_and,
    List.mem_nil_iff] <;>
  (repeat' (first | apply And.intro | intro _)) <;>
  omega

/-! ### The weight of the chain -/

theorem sum_left_col (ω : ℕ) : ∀ i, ((List.range i).map (fun i' => 3 * min ω (i' + 1))).sum +
    3 * min ω (i + 1) = 3 * colSum ω i := by
  intro i
  induction i with
  | zero => simp [colSum]
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, colSum]
    omega

theorem sum_left_row (Q j i : ℕ) : ∀ k, j + k < Q →
    ((List.range' (j + 1) k).map (fun c => 3 * min (Q - c) (i + 1))).sum =
      3 * rowSum (Q - j) i k := by
  intro k
  induction k with
  | zero => intro _; simp [rowSum]
  | succ k ih =>
    intro hk
    rw [List.range'_concat, List.map_append, List.sum_append, ih (by omega)]
    simp only [rowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem sum_right_row (ω T i : ℕ) (hi : i < T) : ∀ k, k + 1 ≤ ω →
    ((List.range k).map (fun d => 3 * min (d + 1) (T - i))).sum +
      3 * rowSum ω (T - 1 - i) (ω - 1 - k) = 3 * rowSum ω (T - 1 - i) (ω - 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have e : ω - 1 - k = (ω - 1 - (k + 1)) + 1 := by omega
    have e2 : rowSum ω (T - 1 - i) (ω - 1 - k) =
        rowSum ω (T - 1 - i) (ω - 1 - (k + 1)) + min (k + 1) (T - i) := by
      rw [e, rowSum, show ω - (ω - 1 - (k + 1) + 1) = k + 1 by omega,
        show T - 1 - i + 1 = T - i by omega]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem sum_right_col (ω T : ℕ) : ∀ n i, i + n + 1 = T →
    ((List.range' i (n + 1)).map (fun i' => 3 * min ω (T - i'))).sum = 3 * colSum ω n := by
  intro n
  induction n with
  | zero => intro i hi; simp [colSum]; omega
  | succ n ih =>
    intro i hi
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (i + 1) (by omega)]
    simp only [colSum]
    rw [show T - i = n + 2 by omega]
    omega

/-- The weight of the chain. -/
theorem chain_weight {i : ℕ} (hi : i < T) (hj : j < Q) :
    ((chain Q T j v i).map (wt Q T M)).sum = minK Q T j + ((M j i).toNat + (v i).toNat) := by
  have hω : 1 ≤ Q - j := by omega
  have hK := minK_eq (Q := Q) (T := T) (j := j)
  have h1 := sum_left_col (Q - j) i
  have h2 := sum_left_row Q j i (Q - j - 1) (by omega)
  have h3 := sum_right_row (Q - j) T i hi (Q - j - 1) (by omega)
  rw [Nat.sub_self, rowSum, Nat.mul_zero, Nat.add_zero] at h3
  have h4 := sum_right_col (Q - j) T (T - 1 - i) i (by omega)
  rw [show T - 1 - i + 1 = T - i by omega] at h4
  have g1 := gL_top (Q - j) i hω
  have g2 := gL_top (Q - j) (T - 1 - i) hω
  rw [show T - 1 - i + 1 = T - i by omega] at g2
  simp only [gL] at g1 g2
  have g3 : gmul (Q - j) (i + 1) + gmul (Q - j) (T - i) = gmul (Q - j) (T + 1) := by
    simp only [gmul, ← Nat.mul_add]; congr 1; omega
  have e : Q - j - 1 + 1 = Q - j := by omega
  cases hv : v i <;>
  simp only [chain, hv, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.map_append,
    List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    wt, Function.comp_def, e, Bool.toNat_true, Bool.toNat_false] <;>
  omega

/-- **Lower bound.** -/
theorem min_lower {i : ℕ} (hi : i < T) (hj : j < Q) (hS : 3 * min Q T + 1 ≤ S) :
    minK Q T j + ((M j i).toNat + (v i).toNat) ≤
      lis (expand (base Q T S v) (wt Q T M) (slab T Q j)) := by
  rw [← chain_weight (M := M) (v := v) hi hj]
  have hsub := chain_sublist (v := v) hi hj
  refine le_lis_expand _ _ _ _ hsub ?_
  refine (chain_levels hi hj).imp_of_mem (fun {p q} hp hq h => ?_)
  have hvp := valid_of_mem (hsub.subset hp)
  have hvq := valid_of_mem (hsub.subset hq)
  exact base_le hvp hvq hj (wt_le hvp hj hS) ((lvl_lt hvp hvq).2 h)

/-- **The formula of `lemma-gadget-b-min`**, assembled. -/
theorem min_formula_aux (hT : 0 < T) (hS : 3 * min Q T + 1 ≤ S) (hj : j < Q) :
    rangeLis (minArr Q T S M v) (minQL Q T S M j) (minQR Q T S M j) =
      minK Q T j + maxPlus T (M j) v := by
  rw [rangeLis_slab hT hj]
  obtain ⟨i, hi, hmax⟩ := exists_maxPlus hT (M j) v
  have hlo := min_lower (S := S) (M := M) (v := v) hi hj hS
  have hup := min_upper (S := S) (M := M) (v := v) (T := T) hT hj hS
  rw [← hmax] at hlo
  have : (lis (expand (base Q T S v) (wt Q T M) (slab T Q j)) : ℤ) ≤
      ((minK Q T j + maxPlus T (M j) v : ℕ) : ℤ) := by push_cast; exact hup
  have := Int.ofNat_le.1 this
  omega

end RangeLIS.Lower.MinB
