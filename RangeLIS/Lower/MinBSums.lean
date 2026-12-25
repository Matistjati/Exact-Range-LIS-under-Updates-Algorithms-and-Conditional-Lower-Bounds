import RangeLIS.Lower.Grid

/-!
# Min gadget: the row/column sums of the potential (facts G1–G3 of `HANDOFF_lower.md` §5.2)

No registry statement lives here. Fix a query with `ω = Q − j` columns on each side. For a
left point in row `i` and column `j + k` (`k < ω`) the weight is `min(ω − k, i + 1)` (times 3),
and `gL ω i k` is the weight of the heaviest monotone staircase that climbs column `j` up to
row `i`, then runs along row `i` to column `j + k`:

`gL ω i k = Σ_{i' ≤ i} min(ω, i'+1) + Σ_{1 ≤ m ≤ k} min(ω − m, i + 1)`.

The facts: (G1) `gL ω i (k+1) = gL ω i k + min(ω − (k+1), i+1)` (by definition);
(G2) `gL ω (i+1) k = gL ω i k + min(ω − k, i+2) + k` (agent B's inversion identity);
(G3) `gL ω i (ω−1) = ω(i+1)`. The right side is the mirror image: a right point in row `i`,
column `d` has weight `min(d+1, T−i) = min(ω − e, u + 1)` with `u = T−1−i`, `e = ω−1−d`, and
its sum `gR` of §5.2 is `gL ω u e`.
-/

namespace RangeLIS.Lower.MinB
open RangeLIS.Lower

/-- `Σ_{i' ≤ i} min(ω, i'+1)`. -/
def colSum (ω : ℕ) : ℕ → ℕ
  | 0 => min ω 1
  | i + 1 => colSum ω i + min ω (i + 2)

/-- `Σ_{1 ≤ m ≤ k} min(ω − m, i+1)`. -/
def rowSum (ω i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rowSum ω i k + min (ω - (k + 1)) (i + 1)

/-- The staircase sum `g` of §5.2 (left side, column offset `k`). -/
def gL (ω i k : ℕ) : ℕ := colSum ω i + rowSum ω i k

/-- (G1) -/
theorem gL_succ_k (ω i k : ℕ) : gL ω i (k + 1) = gL ω i k + min (ω - (k + 1)) (i + 1) := by
  simp only [gL, rowSum]; omega

theorem rowSum_step (ω i : ℕ) : ∀ k, k ≤ ω →
    min ω (i + 2) + rowSum ω (i + 1) k = rowSum ω i k + min (ω - k) (i + 2) + k := by
  intro k
  induction k with
  | zero => intro _; simp [rowSum]
  | succ k ih =>
    intro hk
    have := ih (by omega)
    simp only [rowSum]
    omega

/-- (G2) -/
theorem gL_succ_i (ω i k : ℕ) (hk : k ≤ ω) :
    gL ω (i + 1) k = gL ω i k + min (ω - k) (i + 2) + k := by
  have := rowSum_step ω i k hk
  simp only [gL, colSum]
  omega

theorem rowSum_zero_row (ω : ℕ) : ∀ k, k < ω → rowSum ω 0 k = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro hk; simp only [rowSum]; have := ih (by omega); omega

/-- (G3) -/
theorem gL_top (ω i : ℕ) (hω : 1 ≤ ω) : gL ω i (ω - 1) = gmul ω (i + 1) := by
  induction i with
  | zero =>
    have := rowSum_zero_row ω (ω - 1) (by omega)
    simp only [gL, colSum, gmul, this]; rw [Nat.mul_one]; omega
  | succ i ih =>
    rw [gL_succ_i ω i _ (by omega), ih]
    have := gmul_succ ω (i + 1)
    omega

theorem gL_mono_k (ω i : ℕ) {k k' : ℕ} (h : k ≤ k') : gL ω i k ≤ gL ω i k' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [gL_succ_k]; omega

theorem gL_mono_i (ω k : ℕ) (hk : k ≤ ω) {i i' : ℕ} (h : i ≤ i') : gL ω i k ≤ gL ω i' k := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [gL_succ_i _ _ _ hk]; omega

theorem gL_mono {ω i i' k k' : ℕ} (hi : i ≤ i') (hk : k ≤ k') (hk' : k' ≤ ω) :
    gL ω i k ≤ gL ω i' k' :=
  (gL_mono_k ω i hk).trans (gL_mono_i ω k' hk' hi)

theorem colSum_ge (ω i : ℕ) : min ω (i + 1) ≤ colSum ω i ∧ min ω 1 ≤ colSum ω i := by
  cases i with
  | zero => simp [colSum]
  | succ i =>
    have : min ω 1 ≤ colSum ω i := by
      induction i with
      | zero => simp [colSum]
      | succ i ih => simp only [colSum] at *; omega
    simp only [colSum]; omega

/-- The weight is below the sum; strictly (by at least 1) away from column `j`. -/
theorem gL_ge (ω i k : ℕ) (hω : 1 ≤ ω) :
    min (ω - k) (i + 1) ≤ gL ω i k ∧ (1 ≤ k → min (ω - k) (i + 1) + 1 ≤ gL ω i k) := by
  have hc := colSum_ge ω i
  cases k with
  | zero => simp only [gL, Nat.sub_zero]; omega
  | succ k =>
    have := gL_mono_k ω i (Nat.zero_le k)
    rw [gL_succ_k]
    simp only [gL, rowSum] at this ⊢
    omega

theorem gL_le_top (ω i k : ℕ) (hω : 1 ≤ ω) (hk : k < ω) : gL ω i k ≤ gmul ω (i + 1) := by
  rw [← gL_top ω i hω]; exact gL_mono_k ω i (by omega)

/-- **Pairs.** For `(i,k) ≤ (i',k')` componentwise and different: the sum at `(i,k)` plus the
weight at `(i',k')` fits below the sum at `(i',k')`, with a bonus `k'` when the row changes. -/
theorem gL_pair_row {ω i i' k k' : ℕ} (hi : i < i') (hk : k ≤ k') (hk' : k' < ω) :
    gL ω i k + min (ω - k') (i' + 1) + k' ≤ gL ω i' k' := by
  obtain ⟨i0, rfl⟩ : ∃ i0, i' = i0 + 1 := ⟨i' - 1, by omega⟩
  rw [gL_succ_i _ _ _ hk'.le]
  have := gL_mono (ω := ω) (show i ≤ i0 by omega) hk hk'.le
  omega

theorem gL_pair_col {ω i k k' : ℕ} (hk : k < k') :
    gL ω i k + min (ω - k') (i + 1) ≤ gL ω i k' := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k' = k0 + 1 := ⟨k' - 1, by omega⟩
  rw [gL_succ_k]
  have := gL_mono_k ω i (show k ≤ k0 by omega)
  omega

end RangeLIS.Lower.MinB
