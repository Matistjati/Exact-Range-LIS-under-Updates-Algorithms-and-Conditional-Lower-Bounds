import RangeLIS.KernelProductBridgeSorted

/-! Direct bridge to `zoneEntry`, hence also the key-reversed mirror in `nodeF`. -/

namespace RangeLIS.KP

theorem count_prefix (q j : ℕ) (p : ℕ → Bool) (hj : j ≤ q) :
    count q (fun i => decide (i < j) && p i) = count j p := by
  induction q with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ q ih =>
    by_cases h : j ≤ q
    · rw [show count (q+1) (fun i => decide (i<j) && p i) =
        count q (fun i => decide (i<j) && p i) by
          simp [count, List.range_succ, List.filter_append, show ¬q < j by omega]]
      exact ih h
    · have hjq : j = q+1 := by omega
      subst j
      apply count_congr
      intro i hi
      simp [hi]

theorem count_sum (q : ℕ) (p : ℕ → Bool) :
    (count q p : ℤ) = ∑ i ∈ Finset.range q, (if p i then 1 else 0 : ℤ) := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    simp only [Finset.sum_range_succ]
    unfold count at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hp : p q <;> simp [hp, ih]

theorem score_sum (q : ℕ) (L D : ℕ → ℕ) (a b j : ℕ) (hj : j ≤ q) :
    score q L D a b j = ∑ i ∈ Finset.range j,
      ((if D i ≤ b then 1 else 0 : ℤ) - (if a < L i then 1 else 0)) := by
  have hD := count_prefix q j (fun i => decide (D i ≤ b)) hj
  have hL := count_prefix q j (fun i => decide (a < L i)) hj
  simp only [← Bool.decide_and] at hD hL
  rw [score, hD, hL, count_sum, count_sum, ← Finset.sum_sub_distrib]
  simp

theorem sum_shift (f : ℕ → ℤ) (j : ℕ) :
    (∑ i ∈ Finset.range j, f (i+1)) = ∑ i ∈ Finset.Icc 1 j, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Finset.sum_range_succ, ih, he, Finset.sum_insert (by simp)]
    omega

/-- The product reads the same one-based indicator sum as the existing update model. -/
theorem zoneEntry_eq (Cc Cu : ℕ → ℕ → ℕ) (N K a b : ℕ) :
    zoneEntry Cc Cu N K a b =
      entry (zcols Cc N K).length
        (fun i => kLam Cc (zr Cc N K (i+1))) (fun i => zD Cc Cu N K (i+1)) a b := by
  unfold zoneEntry entry
  apply Finset.sup'_congr _ rfl
  intro j hj
  rw [score_sum _ _ _ _ _ _ (by simpa [Nat.lt_succ_iff] using hj)]
  exact (sum_shift (fun i =>
    (if zD Cc Cu N K i ≤ b then 1 else 0 : ℤ) -
      (if a < kLam Cc (zr Cc N K i) then 1 else 0)) j).symm

/-- Theorem U's product oracle has a concrete proved implementation.
The same theorem applies to its mirror by replacing the child matrices by `krev`.
This counts product construction only, not the sibling queries that produce `zD`. -/
theorem zoneEntry_product (Cc Cu : ℕ → ℕ → ℕ) (N K a b d : ℕ)
    (hq : (zcols Cc N K).length ≤ 2 ^ d) :
    let q := (zcols Cc N K).length
    let L := fun i => kLam Cc (zr Cc N K (i+1))
    let D := fun i => zD Cc Cu N K (i+1)
    zoneEntry Cc Cu N K a b =
      (count q (fun i => decide (D i ≤ b)) : ℤ) -
      (rsum (product q d L D).1.1 ((a+1)*(q+1)) ((b+1)*(q+1)) : ℤ) := by
  dsimp only
  rw [zoneEntry_eq]
  exact entry_product _ d _ _ a b hq

#print axioms RangeLIS.KP.zoneEntry_product
#print axioms RangeLIS.KP.product_steps

end RangeLIS.KP
