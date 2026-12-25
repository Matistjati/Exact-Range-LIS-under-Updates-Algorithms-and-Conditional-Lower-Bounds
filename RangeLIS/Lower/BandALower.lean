import RangeLIS.Lower.BandAUpper

/-!
# Band gadget, lower bound: the chain through centre `i`; and the assembled formula

The chain takes band `i` in every left row `j … C−1`, the centre `i`, and band `i` in every
right row `C−1 … j`; its weight is `bandK + M[j][i] + v_i` by `sumRows_split`.
-/

namespace RangeLIS.Lower.Band
open RangeLIS.Lower BP

variable {R C W : ℕ} {M Lb Rb : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

def chain (C j i : ℕ) : List BP :=
  (List.range' j (C - j)).map (fun m => l i m) ++ [c i] ++
    (List.range' j (C - j)).reverse.map (fun m => r i m)

theorem chain_sublist {i : ℕ} (hi : i < R) : (chain C j i).Sublist (slab R C j) := by
  unfold chain slab
  refine List.Sublist.append (List.Sublist.append ?_ ?_) ?_
  · exact map_sublist_flatMap _ _ _ (fun m _ => by simp [hi])
  · refine List.singleton_sublist.2 ?_
    simp only [List.mem_flatMap, List.mem_reverse, List.mem_range]
    exact ⟨i, hi, by simp⟩
  · exact map_sublist_flatMap _ _ _ (fun m _ => by simp [hi])

theorem chain_levels (i : ℕ) :
    (chain C j i).Pairwise (fun p q => blk p < blk q ∨ (blk p = blk q ∧ off C p < off C q)) := by
  simp only [chain, List.pairwise_append, List.pairwise_map, List.pairwise_reverse,
    pairwise_range'_iff, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_cons, List.mem_reverse, List.mem_range'_1,
    List.not_mem_nil, blk, off, false_imp_iff, implies_true, and_true, true_and]
  repeat' (first | apply And.intro | intro _)
  all_goals omega

theorem sum_const (c : ℕ) (l : List ℕ) : (l.map (fun _ => c)).sum = gmul c l.length := by
  induction l with
  | nil => simp [gmul]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, gmul_succ]; omega

theorem chain_weight (hs : BandSplit R C M Lb Rb) {i : ℕ} (hi : i < R) (hj : j < C) :
    ((chain C j i).map (wt R Lb Rb v)).sum = bandK R C j + ((M j i).toNat + (v i).toNat) := by
  have hK := bandK_eq (R := R) (C := C) (j := j)
  have h1 := sumRows_split hs hi hj
  have h2 : gmul (i + 1) (C - j) + gmul (R - i) (C - j) = gmul (R + 1) (C - j) := by
    simp only [gmul]; rw [← Nat.add_mul]; congr 1; omega
  have e1 : ((List.range' j (C - j)).map (fun _ : ℕ => 3 * (i + 1))).sum =
      gmul (3 * (i + 1)) (C - j) := by rw [sum_const]; simp
  have e2 : ((List.range' j (C - j)).map (fun _ : ℕ => 3 * (R - i))).sum =
      gmul (3 * (R - i)) (C - j) := by rw [sum_const]; simp
  have e3 : gmul (3 * (i + 1)) (C - j) = 3 * gmul (i + 1) (C - j) := by
    simp only [gmul, Nat.mul_assoc]
  have e4 : gmul (3 * (R - i)) (C - j) = 3 * gmul (R - i) (C - j) := by
    simp only [gmul, Nat.mul_assoc]
  simp only [chain, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, wt, Function.comp_def, List.map_reverse, List.sum_reverse,
    List.sum_map_add, e1, e2, e3, e4]
  simp only [sumRows] at h1
  omega

theorem band_lower (hs : BandSplit R C M Lb Rb) {i : ℕ} (hi : i < R) (hR : 0 < R) (hj : j < C)
    (hW : 3 * R + 1 ≤ W) :
    bandK R C j + ((M j i).toNat + (v i).toNat) ≤
      lis (expand (base C W) (wt R Lb Rb v) (slab R C j)) := by
  rw [← chain_weight (v := v) hs hi hj]
  have hsub := chain_sublist (R := R) (C := C) (j := j) hi
  refine le_lis_expand _ _ _ _ hsub ?_
  refine (chain_levels i).imp_of_mem (fun {p q} hp hq h => ?_)
  have hvp := valid_of_mem (hsub.subset hp)
  have hvq := valid_of_mem (hsub.subset hq)
  exact lvlbase_le (wt_le hvp hR hW) ((lvl_lt hvp hvq).2 h)

/-- **The band formula**, assembled. -/
theorem band_formula_aux (hs : BandSplit R C M Lb Rb) (hR : 0 < R) (hW : 3 * R + 1 ≤ W)
    (hj : j < C) :
    rangeLis (bandArr R C W Lb Rb v) (bandQL R C W Lb j) (bandQR R C W Lb Rb j) =
      bandK R C j + maxPlus R (M j) v := by
  rw [rangeLis_slab hR hj]
  obtain ⟨i, hi, hmax⟩ := exists_maxPlus hR (M j) v
  have hlo := band_lower (W := W) (v := v) hs hi hR hj hW
  have hup := band_upper (W := W) (v := v) hs hR hj hW
  rw [← hmax] at hlo
  have : (lis (expand (base C W) (wt R Lb Rb v) (slab R C j)) : ℤ) ≤
      ((bandK R C j + maxPlus R (M j) v : ℕ) : ℤ) := by push_cast; exact hup
  have := Int.ofNat_le.1 this
  omega

end RangeLIS.Lower.Band
