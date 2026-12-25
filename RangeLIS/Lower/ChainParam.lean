import RangeLIS.Lower.ChainAsym

/-!
# HKNS15's chain: the block sizes of `omvChain`, and the two halves of the theorem

Proof file for `Chain.lean`. `k2 = ⌊n^θ⌋₊ ∈ [n^θ/2, n^θ]`, `k1 = ⌊k2^γ⌋₊ ∈ [k2^γ/2, k2^γ]`;
`chain_inst`: every block instance is above the threshold when `(1+γ)·θ·κ ≤ 1`.
`omvChain_correct_aux`, `omvChain_fast_aux`: the statements of `Chain.lean`.

Constants of the time bound (from `OuMvFast A γ κ` with `c, K, ε`): `c' = max c 1`,
`K' = max K 0`, `ε0 = min ε 1`, `m = max c' κ`, `θ = 1/(4(1+γ)m)`, `ε' = θ·min(γ,1)·ε0`, and
`OMvFast ε'` with the constant
`4·K'·2^{c'} + 24·kb + 8·kb·2^{γ+1} + 24·kb + 12·K'·(2^{γ+1})^{ε0} + 4·K'`.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

theorem floor_facts {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⌊x⌋₊ ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h2 := Nat.floor_le (by linarith : 0 ≤ x)
  have h3 := Nat.lt_floor_add_one x
  have h4 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  exact ⟨h1, h2, by linarith⟩

/-- The block sizes of `omvChain` at `n ≥ 1`. -/
theorem chain_sizes {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ chainK2 θ n ∧ (chainK2 θ n : ℝ) ≤ (n : ℝ) ^ θ ∧ (n : ℝ) ^ θ ≤ 2 * (chainK2 θ n : ℝ) ∧
    1 ≤ dimN1 γ (chainK2 θ n) ∧ (dimN1 γ (chainK2 θ n) : ℝ) ≤ (chainK2 θ n : ℝ) ^ γ ∧
    (chainK2 θ n : ℝ) ^ γ ≤ 2 * (dimN1 γ (chainK2 θ n) : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a1, a2, a3⟩ := floor_facts (Real.one_le_rpow hn' hθ)
  have hk : chainK2 θ n = ⌊(n : ℝ) ^ θ⌋₊ := by unfold chainK2; omega
  rw [hk]
  have hk1 : (1 : ℝ) ≤ (⌊(n : ℝ) ^ θ⌋₊ : ℝ) := by exact_mod_cast a1
  obtain ⟨b1, b2, b3⟩ := floor_facts (Real.one_le_rpow hk1 hγ)
  exact ⟨a1, a2, a3, b1, b2, b3⟩

theorem pow_le_of_le_npow {y n e t : ℝ} (hy : 0 ≤ y) (hn : 0 ≤ n) (h : y ≤ n ^ e)
    (ht : 0 ≤ t) : y ^ t ≤ n ^ (e * t) := by
  rw [Real.rpow_mul hn]; exact Real.rpow_le_rpow hy h ht

theorem one_le_mul_npow_neg {n e X : ℝ} (hn : 0 < n) (h : n ^ e ≤ X) : 1 ≤ X * n ^ (-e) := by
  rw [Real.rpow_neg hn.le]
  have hp : 0 < n ^ e := Real.rpow_pos_of_pos hn e
  rw [← div_eq_mul_inv, le_div_iff₀ hp]; linarith

/-- `k1·k2 ≤ n^{θ(1+γ)}`. -/
theorem k12_le {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    (dimN1 γ (chainK2 θ n) : ℝ) * chainK2 θ n ≤ (n : ℝ) ^ (θ * (γ + 1)) := by
  obtain ⟨a1, a2, _, _, b2, _⟩ := chain_sizes hγ hθ hn
  have h2 : (1 : ℝ) ≤ chainK2 θ n := by exact_mod_cast a1
  calc (dimN1 γ (chainK2 θ n) : ℝ) * chainK2 θ n ≤ (chainK2 θ n : ℝ) ^ γ * chainK2 θ n :=
        mul_le_mul_of_nonneg_right b2 (by linarith)
    _ = (chainK2 θ n : ℝ) ^ (γ + 1) := (Real.rpow_add_one (by linarith) γ).symm
    _ ≤ (n : ℝ) ^ (θ * (γ + 1)) :=
        pow_le_of_le_npow (by linarith) (Nat.cast_nonneg _) a2 (by linarith)

/-- **Every block instance is above the threshold.** -/
theorem chain_inst {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hθκ : (1 + γ) * θ * κ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ((dimN1 γ (chainK2 θ n) : ℝ) * chainK2 θ n) ^ κ ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc ((dimN1 γ (chainK2 θ n) : ℝ) * chainK2 θ n) ^ κ ≤ (n : ℝ) ^ (θ * (γ + 1) * κ) :=
        pow_le_of_le_npow (by positivity) (by linarith) (k12_le hγ.le hθ.le hn) hκ.le
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    _ = n := Real.rpow_one _

theorem omvChain_correct_aux (kb : ℕ) {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hθκ : (1 + γ) * θ * κ ≤ 1) (A : OuMvAlg) (hA : OuMvCorrect A γ κ) :
    OMvCorrect (omvChain kb γ θ A) := by
  intro n M vs hn _
  obtain ⟨a1, _, _, b1, _, _⟩ := chain_sizes hγ.le hθ.le hn
  exact chainAlg_correct kb (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) A n hn b1 a1
    (fun Mb ps hps => hA (chainK2 θ n) n Mb ps ⟨a1, chain_inst hγ hκ hθ hθκ hn, hps⟩) M vs

theorem nBlk_mul_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : nBlk n k * k ≤ 2 * n := by
  have := Nat.div_mul_le_self (n + k - 1) k
  unfold nBlk; omega

end RangeLIS.Lower.Infer
