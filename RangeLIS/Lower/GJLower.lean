import RangeLIS.Lower.GJUpper

/-!
# GJ embedding, lower bound: the chain; and the assembled formula

For an `i < R`, the chain
`a_j, l_{0,j} … l_{i−1,j}, l'_{i,j}, l_{i,j+1} … l_{i,C−1}, b_i, r_{i,0} … r_{i,ω−2},
 r_{i,ω−1} … r_{R−1,ω−1}, a'` (`ω = C − j`, the last `a'` closes right column `ω−1`)
has weight `gjK + A[j][i] + v_i`.
-/

namespace RangeLIS.Lower.GJ
open RangeLIS.Lower GP

variable {R C W : ℕ} {A : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

/-- The chain through `b_i`. -/
def chain (R C j i : ℕ) : List GP :=
  ((([a j] ++ (List.range i).map (fun i' => l i' j) ++ [t i j]) ++
      (List.range' (j + 1) (C - j - 1)).map (fun c => l i c)) ++ [b i]) ++
    ((List.range (C - j - 1)).map (fun d => r i d) ++
      ((List.range' i (R - i)).map (fun i' => r i' (C - j - 1)) ++ [a' (C - j - 1)]))

theorem chain_sublist {i : ℕ} (hi : i < R) (hj : j < C) : (chain R C j i).Sublist (slab R C j) := by
  have e1 : List.range' j (C - j) = j :: List.range' (j + 1) (C - j - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, C - j = k + 1 := ⟨C - j - 1, by omega⟩
    rw [hk]; simp [List.range'_succ]
  have e2 : List.range (C - j) = List.range (C - j - 1) ++ [C - j - 1] := by
    obtain ⟨k, hk⟩ : ∃ k, C - j = k + 1 := ⟨C - j - 1, by omega⟩
    rw [hk]; simp [List.range_succ]
  have e3 : List.range R = List.range i ++ List.range' i (R - i) := range_split hi.le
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
  · refine List.singleton_sublist.2 ?_
    simp only [mid, List.mem_flatMap, List.mem_reverse, List.mem_range]
    exact ⟨i, hi, by simp⟩
  · refine map_sublist_flatMap _ _ _ (fun d _ => ?_)
    simp [rightCol, hi]
  · unfold rightCol
    refine List.Sublist.append ?_ (List.Sublist.refl _)
    rw [e3]
    exact (List.sublist_append_right _ _).map _

/-- Along the chain the levels strictly increase. -/
theorem chain_levels {i : ℕ} (hi : i < R) (hj : j < C) :
    (chain R C j i).Pairwise (fun p q =>
      blk R C p < blk R C q ∨ (blk R C p = blk R C q ∧ off R C p < off R C q)) := by
  have hn := gjN_ge R C
  simp only [chain, List.pairwise_append, List.pairwise_map, pairwise_range_iff,
    pairwise_range'_iff, List.pairwise_cons, List.Pairwise.nil, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_cons, List.mem_range, List.mem_range'_1,
    List.not_mem_nil, blk, off, false_imp_iff, implies_true, and_true, true_and]
  repeat' (first | apply And.intro | intro _)
  all_goals omega

theorem sum_left (C : ℕ) : ∀ k s, s + k = C →
    ((List.range' s k).map (fun c => 3 * (C - c))).sum = tri k := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s hs
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (s + 1) (by omega)]
    simp only [tri]; omega

theorem sum_right : ∀ k, ((List.range k).map (fun d => 3 * (d + 1))).sum = tri k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [tri]

theorem sum_const (n c : ℕ) (l : List ℕ) (hl : l.length = n) :
    (l.map (fun _ => c)).sum = gmul c n := by
  subst hl
  induction l with
  | nil => simp [gmul]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, gmul_succ]; omega

/-- The weight of the chain. -/
theorem chain_weight {i : ℕ} (hi : i < R) (hj : j < C) :
    ((chain R C j i).map (wt C A v)).sum = gjK R C j + ((A j i).toNat + (v i).toNat) := by
  have hK := gjK_eq (R := R) (by omega) hj
  have hT := tri_top hj
  have h1 : ((List.range i).map (fun _ : ℕ => 3 * (C - j))).sum = gmul (3 * (C - j)) i :=
    sum_const i _ _ (by simp)
  have h2 := sum_left C (C - j - 1) (j + 1) (by omega)
  have h3 := sum_right (C - j - 1)
  have h4 : ((List.range' i (R - i)).map (fun _ : ℕ => 3 * (C - j - 1 + 1))).sum =
      gmul (3 * (C - j - 1 + 1)) (R - i) := sum_const (R - i) _ _ (by simp)
  have e : C - j - 1 + 1 = C - j := by omega
  rw [e] at h4
  have h5 : gmul (3 * (C - j)) i + gmul (3 * (C - j)) (R - i) + 3 * (C - j) =
      3 * gmul (C - j) R + 3 * (C - j) := by
    have : i + (R - i) = R := by omega
    simp only [gmul]
    rw [← Nat.mul_add, this, Nat.mul_assoc]
  simp only [chain, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, wt, Function.comp_def, e, h1, h2, h3, h4]
  omega

/-- **Lower bound.** -/
theorem gj_lower {i : ℕ} (hi : i < R) (hj : j < C) (hW : 3 * C + 1 ≤ W) :
    gjK R C j + ((A j i).toNat + (v i).toNat) ≤
      lis (expand (base R C W) (wt C A v) (slab R C j)) := by
  rw [← chain_weight (A := A) (v := v) hi hj]
  have hsub := chain_sublist (R := R) hi hj
  refine le_lis_expand _ _ _ _ hsub ?_
  refine (chain_levels hi hj).imp_of_mem (fun {p q} hp hq h => ?_)
  have hvp := valid_of_mem (hsub.subset hp)
  have hvq := valid_of_mem (hsub.subset hq)
  exact base_le (wt_le hvp hj hW) ((lvl_lt hvp hvq).2 h)

/-- **The embedding formula**, assembled. -/
theorem gj_embedding_aux (hR : 0 < R) (hW : 3 * C + 1 ≤ W) (hj : j < C) :
    rangeLis (gjArr R C W A v) (gjQL R C W A j) (gjQR R C W A j) =
      gjK R C j + maxPlus R (A j) v := by
  rw [rangeLis_slab hR hj]
  obtain ⟨i, hi, hmax⟩ := exists_maxPlus hR (A j) v
  have hlo := gj_lower (W := W) (A := A) (v := v) hi hj hW
  have hup := gj_upper (W := W) (A := A) (v := v) hR hj hW
  rw [← hmax] at hlo
  have : (lis (expand (base R C W) (wt C A v) (slab R C j)) : ℤ) ≤
      ((gjK R C j + maxPlus R (A j) v : ℕ) : ℤ) := by push_cast; exact hup
  have := Int.ofNat_le.1 this
  omega

end RangeLIS.Lower.GJ
