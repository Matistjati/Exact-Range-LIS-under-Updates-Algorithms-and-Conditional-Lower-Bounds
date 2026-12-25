import RangeLIS.TreePivot
import RangeLIS.TreePivotRateDefs
import RangeLIS.PivotAlgRateAux

/-!
# The structure of R4 and R6 with everything stored: the exponents

`tp_time` (`TreePivot.lean`) bounds the steps and the memory by a formula in `n`, `τ`, the period `R`, the number of pivots and
the bounds of the prefix structure `P`. Here `3/4 ≤ a ≤ 1`, `τ = ⌊n^a⌋`, `P` is a √N structure with blocks of
`b = ⌈n^(2 − 2a)⌉` cells (`BlockBounds`), and `R = b`. `tree_rate`, for `n, T ≥ 1` and `0 < δ ≤ 1`: assignments `n^a` each, over
the whole run and on average over the sample; a query `n^(3 − 3a)`; preprocessing, memory and one assignment in the worst case
`n^(2 − a)`; times the factors in `TreeRates`.

**Where the exponents come from.** There are `s ≈ n^(1 − a)` pivots.
* A query reads one block in each pivot: `n^(1 − a) · b = n^(3 − 3a)`. The tree answers in polylog steps.
* An assignment passes `n/b + b ≤ 2 n^(2a − 1)` blocks and cells in each pivot (`b ≤ n/b` because `a ≥ 3/4`):
  `n^(1 − a) · n^(2a − 1) = n^a`. The tree takes `τ = n^a`, amortised.
* Each pivot is built again once in `R = b` assignments, for `n` steps: `n^(1 − a) · n/b = n^a` for one assignment.
* Between two buildings a pivot has `R` assignments, `b (n/b + b) ≤ 5 n` steps: as much memory as building it.

**Not covered:** that some `P` has the bounds (a hypothesis here).
-/

namespace RangeLIS.TreePivot

open Adaptive Headline Finset PivotAlg TreeAlg

theorem lgn_eq (n : ℕ) : lgn n = lg n := rfl

/-- A term of the tree is at most its power of `n`, with more logarithms. -/
theorem tree_term {n c K j k : ℕ} {m X Λ : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 2 * X) (hX : 0 ≤ X) (hjk : j ≤ k) (hΛ : 1 ≤ Λ) (hc : c ≤ K) :
    (c : ℝ) * m * lg n ^ j ≤ 2 * K * X * lg n ^ k * Λ := by
  have h1 := lg_pow_mono n hjk
  have h2 : (c : ℝ) ≤ K := by exact_mod_cast hc
  calc (c : ℝ) * m * lg n ^ j ≤ K * (2 * X) * lg n ^ k := by gcongr
    _ = 2 * K * X * lg n ^ k * 1 := by ring
    _ ≤ _ := by gcongr

/-- The arithmetic of a whole run with `m` assignments among `t` operations: an assignment costs `X + Y`, and every operation adds
`δ/n` times the worst case `X + V`. -/
theorem run_rate {n δ m t L Λ X Y V U Q W C₁ C₂ C₃ K avg : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hU : 0 ≤ U) (hQ : 0 ≤ Q) (h : avg ≤ m * (X + Y) + t * (δ / n * (X + V)))
    (hX : X ≤ C₁ * U * L * Λ) (hY : Y ≤ C₂ * U * L * Λ) (hV : V ≤ C₃ * W * L * Λ) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hUQ : U ≤ n * Q) (hWQ : W ≤ n * Q) (hK : C₁ + C₂ ≤ K) (hK' : C₁ + C₃ ≤ K) :
    avg ≤ K * (m * U + t * (δ * Q)) * L * Λ := by
  have h1 : X + Y ≤ K * (U * L * Λ) := by
    calc _ ≤ (C₁ + C₂) * (U * L * Λ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have h2 : X + V ≤ K * (n * Q * L * Λ) := by
    have h3 : C₁ * U * L * Λ ≤ C₁ * (n * Q) * L * Λ := by gcongr
    have h4 : C₃ * W * L * Λ ≤ C₃ * (n * Q) * L * Λ := by gcongr
    calc _ ≤ (C₁ + C₃) * (n * Q * L * Λ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' (by positivity)
  calc _ ≤ _ := h
    _ ≤ m * (K * (U * L * Λ)) + t * (δ / n * (K * (n * Q * L * Λ))) := by gcongr
    _ = _ := by field_simp

/-- **The rates**: cap `τ = ⌊n^a⌋`, pivot instances with blocks of `b = ⌈n^(2 − 2a)⌉` cells, period `b`. -/
theorem tree_rate (P : PrefixAlg) (hP : P.toOneSided.Exact) {c₁ c₂ c₃ k₁ k₂ k₃ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hc₃ : 1 ≤ c₃) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n) {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1)
    (hb : BlockBounds P n ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊ c₁ c₂ c₃ k₁ k₂ k₃) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {cT K kB kQ kA kU kM : ℕ}
    (hB4 : max 4 k₁ ≤ kB) (hQ2 : max 2 k₃ ≤ kQ) (hA4 : max 4 (max k₁ k₂) ≤ kA) (hU5 : max 5 (max k₁ k₂) ≤ kU)
    (hM5 : max 5 (max k₁ k₂) ≤ kM) (hcB : cBuild ≤ cT)
    (hcA : cAssign ≤ cT) (hcU : cTotal ≤ cT) (hcM : cMemory ≤ cT) (hcQ : cWin + 1 ≤ cT)
    (hK : 2 * cT + 1700 + 100 * (c₁ + c₂) + 12 * c₃ ≤ K) :
    TreeRates P K kB kQ kA kU kM a₀ T δ ⌊(n : ℝ) ^ a⌋₊ ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊
      ((n : ℝ) ^ a) ((n : ℝ) ^ (3 - 3 * a)) ((n : ℝ) ^ (2 - a)) := by
  subst hn
  set n := a₀.length
  set τ := ⌊(n : ℝ) ^ a⌋₊ with hτ
  set b := ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊ with hbdef
  have hb1 : 1 ≤ b := block_pos h0 _
  have H := tp_time P hP a₀ rfl hb T δ hδ τ b hb1 rfl
  set s := sampleSize n τ (n * T / δ) with hs
  have hx : (0 : ℝ) < n := lt_of_lt_of_le one_pos (one_le_cast h0)
  have hn1 := one_le_cast h0
  obtain ⟨-, hΛ⟩ := one_le_lgK h0 hT hδ hδ1
  set Λ := lgK n T δ with hΛdef
  have hp := one_le_pow h0 (sub_nonneg.2 ha1)
  have hpΛ : (1 : ℝ) ≤ (n : ℝ) ^ (1 - a) * Λ := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hs0 : (s : ℝ) ≤ (n : ℝ) ^ (1 - a) * Λ := sampleSize_le_pow h0 ha1 hT hδ hδ1
  have hs1 : (s : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 - a) * Λ := by linarith
  -- the exponents
  have hU := one_le_pow h0 (show 0 ≤ a by linarith)
  have hQ := one_le_pow h0 (show 0 ≤ 3 - 3 * a by linarith)
  have hq := one_le_pow h0 (show 0 ≤ 2 * a - 1 by linarith)
  have hUW := pow_mono h0 (show a ≤ 2 - a by linarith)
  have hnW : (n : ℝ) ≤ (n : ℝ) ^ (2 - a) := by simpa using pow_mono h0 (show 1 ≤ 2 - a by linarith)
  have eQ : (n : ℝ) ^ (1 - a) * (n : ℝ) ^ (2 - 2 * a) = (n : ℝ) ^ (3 - 3 * a) := by
    rw [pow_mul h0]; congr 1; ring
  have eU : (n : ℝ) ^ (1 - a) * (2 * (n : ℝ) ^ (2 * a - 1)) = 2 * (n : ℝ) ^ a := by
    rw [mul_left_comm, pow_mul h0]; congr 2; ring
  have eW : (n : ℝ) ^ (1 - a) * n = (n : ℝ) ^ (2 - a) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [pow_mul h0]; congr 1; ring
  -- the blocks
  have hb2 := block_le_two h0 (show 0 ≤ 2 - 2 * a by linarith)
  have hnb : (n : ℝ) / b ≤ (n : ℝ) ^ (2 * a - 1) := by
    rw [show 2 * a - 1 = 1 - (2 - 2 * a) by ring, Real.rpow_sub hx, Real.rpow_one]
    exact div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hx _) (Nat.le_ceil _)
  have hm₂ : ((n / b + b + 1 : ℕ) : ℝ) ≤ 2 * (2 * (n : ℝ) ^ (2 * a - 1)) := by
    have h1 : ((n / b : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * a - 1) := Nat.cast_div_le.trans hnb
    have h2 := pow_mono h0 (show 2 - 2 * a ≤ 2 * a - 1 by linarith)
    push_cast at h1 ⊢
    linarith
  have hbm : b * (n / b + b + 1) ≤ 6 * n := by
    have h7 := Nat.mul_div_le n b
    have h8 : b ≤ n := block_le h0 (by linarith)
    have h9 : b * b ≤ 4 * n := by
      have h10 : (b : ℝ) * b ≤ 4 * n := by
        calc (b : ℝ) * b ≤ (2 * (n : ℝ) ^ (2 - 2 * a)) * (2 * (n : ℝ) ^ (2 - 2 * a)) := by gcongr
          _ = 4 * (n : ℝ) ^ ((2 - 2 * a) + (2 - 2 * a)) := by rw [← pow_mul h0]; ring
          _ ≤ _ := by gcongr; exact pow_le_self h0 (by linarith)
      exact_mod_cast h10
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have hq₂ : (1 : ℝ) ≤ 2 * (n : ℝ) ^ (2 * a - 1) := by linarith
  have hl1 : Nat.log 2 1 + 1 ≤ lg n := log_le_lg (Nat.le_add_left 1 (n + 1))
  -- the constant
  have hKR : (2 * cT + 1700 + 100 * (c₁ + c₂) + 12 * c₃ : ℝ) ≤ K := by exact_mod_cast hK
  have hc1' : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have hc2' : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  have hc3' : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have hcT' : (0 : ℝ) ≤ cT := Nat.cast_nonneg _
  have fin : ∀ {k : ℕ} {X C : ℝ}, 0 ≤ X → C ≤ 2 * cT + 1700 + 100 * (c₁ + c₂) + 12 * c₃ →
      C * X * lg n ^ k * Λ ≤ K * X * lg n ^ k * Λ := fun {k X C} hX hC => by
    have := hC.trans hKR
    gcongr
  have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (2 - a) := by push_cast; linarith
  have hτ2 : ((τ + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ a := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ a)
    push_cast; linarith
  have hW0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - a) := by positivity
  have hU0 : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  have hQ0 : (0 : ℝ) ≤ (n : ℝ) ^ (3 - 3 * a) := by positivity
  -- the pivots
  have hlk : ∀ {j k : ℕ}, j ≤ k → (lg n : ℝ) ^ j ≤ (lg n : ℝ) ^ k := fun h => lg_pow_mono n h
  have hA : ∀ {k : ℕ}, k₂ ≤ k → ((4 * (s + 1) * (c₂ * (n / b + b + 1) * lg n ^ k₂ + 1) : ℕ) : ℝ) ≤ 48 * c₂ * (n : ℝ) ^ a * lg n ^ k * Λ := by
    intro k hk₂
    have h1 := op_le (n := n) (k := k₂) hm₂ hq₂ hc₂
    have h2 := hlk hk₂
    calc _ = 4 * ((s : ℝ) + 1) * (c₂ * ((n / b + b + 1 : ℕ) : ℝ) * lg n ^ k₂ + 1) := by push_cast; ring
      _ ≤ 4 * (2 * (n : ℝ) ^ (1 - a) * Λ) * (3 * (c₂ * (2 * (n : ℝ) ^ (2 * a - 1)) * lg n ^ k)) := by
        gcongr
        exact h1.trans (by gcongr)
      _ = 24 * c₂ * ((n : ℝ) ^ (1 - a) * (2 * (n : ℝ) ^ (2 * a - 1))) * lg n ^ k * Λ := by ring
      _ = _ := by rw [eU]; ring
  have hB : ∀ {k : ℕ}, k₁ ≤ k → ((4 * (s + 1) * (c₁ * (n + 1) * lg n ^ k₁ + n + 1) : ℕ) : ℝ) ≤ 32 * c₁ * (n : ℝ) ^ (2 - a) * lg n ^ k * Λ := by
    intro k hk₁
    have h1 := instance_le (k := k₁) h0 hc₁
    have h2 := hlk hk₁
    calc _ = 4 * ((s : ℝ) + 1) * (c₁ * (n + 1) * lg n ^ k₁ + n + 1) := by push_cast; ring
      _ ≤ 4 * (2 * (n : ℝ) ^ (1 - a) * Λ) * (4 * (c₁ * n * lg n ^ k)) := by
        gcongr
        exact h1.trans (by gcongr)
      _ = 32 * c₁ * ((n : ℝ) ^ (1 - a) * n) * lg n ^ k * Λ := by ring
      _ = _ := by rw [eW]
  refine ⟨H.1, fun S hS => ?_, fun S hS h l r => ?_, fun S hS h x v => ?_, fun adv hadv t ht => ?_, fun S hS h => ?_⟩
  · refine (Nat.cast_le.2 (H.2.1 S hS).1).trans ?_
    have h1 := tree_term (n := n) (j := 4) (Nat.cast_nonneg _) hn2 hW0 (show 4 ≤ kB by omega) hΛ hcB
    refine le_trans ?_ (fin (C := 2 * cT + 32 * c₁) hW0 (by linarith))
    rw [lgn_eq, Nat.cast_add]
    have hB := hB (show k₁ ≤ kB by omega)
    push_cast at h1 hB ⊢
    linarith
  · refine (Nat.cast_le.2 (((H.2.1 S hS).2 h).1 l r)).trans ?_
    have h1 := tree_term (n := n) (j := 2) (m := 1) zero_le_one (by linarith) hQ0 (show 2 ≤ kQ by omega) hΛ hcQ
    have h2 := op_le (n := n) (k := k₃) hb2 (one_le_pow h0 (show 0 ≤ 2 - 2 * a by linarith)) hc₃
    have h3 := hlk (show k₃ ≤ kQ by omega)
    have h4 : 2 * ((s : ℝ) + 1) * (c₃ * b * lg n ^ k₃ + 1) ≤ 12 * c₃ * (n : ℝ) ^ (3 - 3 * a) * lg n ^ kQ * Λ := by
      calc _ ≤ 2 * (2 * (n : ℝ) ^ (1 - a) * Λ) * (3 * (c₃ * (n : ℝ) ^ (2 - 2 * a) * lg n ^ kQ)) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = 12 * c₃ * ((n : ℝ) ^ (1 - a) * (n : ℝ) ^ (2 - 2 * a)) * lg n ^ kQ * Λ := by ring
        _ = _ := by rw [eQ]
    refine le_trans ?_ (fin (C := 2 * cT + 12 * c₃) hQ0 (by linarith))
    rw [lgn_eq]
    push_cast at h1 ⊢
    linarith
  · -- all pivots built again
    have h1 : (rebuilt b S h x).card ≤ s := (card_filter_le _ _).trans (mem_samples.1 hS).2.le
    refine (Nat.cast_le.2 ((((H.2.1 S hS).2 h).2.1 x v).trans
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _) _))).trans ?_
    have h2 := tree_term (n := n) (j := 4) (Nat.cast_nonneg _) hn2 hW0 (show 4 ≤ kA by omega) hΛ hcA
    have h3 := rebuildBound_le (k := k₁) h0 hc₁
    have h4 := hlk (show k₁ ≤ kA by omega)
    have h6 : (s : ℝ) * rebuildBound n (c₁ * (n + 1) * lg n ^ k₁) ≤ 12 * c₁ * (n : ℝ) ^ (2 - a) * lg n ^ kA * Λ := by
      calc _ ≤ ((n : ℝ) ^ (1 - a) * Λ) * (12 * c₁ * n * (lg n : ℝ) ^ kA) := by
            gcongr
            exact h3.trans (by gcongr)
        _ = 12 * c₁ * ((n : ℝ) ^ (1 - a) * n) * lg n ^ kA * Λ := by ring
        _ = _ := by rw [eW]
    have hUL := pow_mono h0 (show a ≤ 2 - a by linarith)
    have hA := hA (show k₂ ≤ kA by omega)
    have h7 : 48 * (c₂ : ℝ) * (n : ℝ) ^ a * lg n ^ kA * Λ ≤ 48 * c₂ * (n : ℝ) ^ (2 - a) * lg n ^ kA * Λ := by gcongr
    refine le_trans ?_ (fin (C := 2 * cT + 48 * c₂ + 12 * c₁) hW0 (by linarith))
    rw [lgn_eq]
    push_cast at h2 hA h6 ⊢
    linarith
  · -- one amortised assignment, and `δ/n` times the worst case
    have h1 := tree_term (n := n) (j := 5) (Nat.cast_nonneg _) hτ2 hU0 (show 5 ≤ kU by omega) hΛ hcU
    have h2 := average_rebuild_le (k := k₁) h0 hc₁ hδ1 (hnb.trans (by linarith)) hq₂ hs0
    have h3 := hlk (show k₁ ≤ kU by omega)
    have h4 : ((n : ℝ) / b + 2) * s / n * rebuildBound n (c₁ * (n + 1) * lg n ^ k₁) ≤
        96 * c₁ * (n : ℝ) ^ a * lg n ^ kU * Λ := by
      have h5 : (n : ℝ) / b + 2 ≤ (n : ℝ) / b + 2 + δ := by linarith
      calc _ ≤ ((n : ℝ) / b + 2 + δ) * s / n * rebuildBound n (c₁ * (n + 1) * lg n ^ k₁) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)) hx.le) (Nat.cast_nonneg _)
        _ ≤ _ := h2
        _ = 48 * (c₁ : ℝ) * (2 * (n : ℝ) ^ a) * lg n ^ k₁ * Λ := by rw [eU]
        _ ≤ 48 * (c₁ : ℝ) * (2 * (n : ℝ) ^ a) * lg n ^ kU * Λ := by gcongr
        _ = _ := by ring
    have h6 : (s : ℝ) * rebuildBound n (c₁ * (n + 1) * lg n ^ k₁) ≤ 12 * c₁ * (n : ℝ) ^ (2 - a) * lg n ^ kU * Λ := by
      calc _ ≤ ((n : ℝ) ^ (1 - a) * Λ) * (12 * c₁ * n * (lg n : ℝ) ^ kU) := by
            gcongr
            exact (rebuildBound_le (k := k₁) h0 hc₁).trans (by gcongr)
        _ = 12 * c₁ * ((n : ℝ) ^ (1 - a) * n) * lg n ^ kU * Λ := by ring
        _ = _ := by rw [eW]
    have hA := hA (show k₂ ≤ kU by omega)
    have hX : ((cTotal * (τ + 1) * lgn n ^ 5 + 4 * (s + 1) * (c₂ * (n / b + b + 1) * lg n ^ k₂ + 1) : ℕ) : ℝ) ≤
        (2 * cT + 48 * c₂) * (n : ℝ) ^ a * lg n ^ kU * Λ := by
      rw [lgn_eq, Nat.cast_add]
      push_cast at h1 hA ⊢
      linarith
    have hq1 : (n : ℝ) ^ a ≤ n * (n : ℝ) ^ (3 - 3 * a) := (pow_le_self h0 ha1).trans (le_mul_of_one_le_right hx.le hQ)
    have hq2 : (n : ℝ) ^ (2 - a) ≤ n * (n : ℝ) ^ (3 - 3 * a) := by
      rw [← eW, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_mono h0 (by linarith)) hx.le
    exact run_rate hx hδ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by linarith) hU0 hQ0
      (H.2.2 h0 adv hadv t ht) hX h4 h6 (by positivity) (by positivity) hq1 hq2 (by linarith) (by linarith)
  · refine (Nat.cast_le.2 (((H.2.1 S hS).2 h).2.2)).trans ?_
    have h1 := tree_term (n := n) (j := 5) (Nat.cast_nonneg _) hn2 hW0 (show 5 ≤ kM by omega) hΛ hcM
    have h2 := memoryBound_le (B := 1) (k := k₁) (k' := k₂) h0 hl1 hs1 hp hΛ hc₁ hc₂ (Nat.le_add_left 1 (n / b + b)) hbm
    rw [eW] at h2
    have h3 := hlk (show max 3 (max k₁ k₂) ≤ kM by omega)
    have h4 : (560 + 32 * (c₁ : ℝ) + 96 * c₂) * (n : ℝ) ^ (2 - a) * lg n ^ max 3 (max k₁ k₂) * Λ ≤
        (560 + 32 * c₁ + 96 * c₂) * (n : ℝ) ^ (2 - a) * lg n ^ kM * Λ := by gcongr
    have h6 : ((4 * (s + 1) * (c₁ * (n + 1) * lg n ^ k₁ + n + 1 + b * (c₂ * (n / b + b + 1) * lg n ^ k₂ + 1)) : ℕ) : ℝ) ≤
        (memoryBound n 1 b s (c₁ * (n + 1) * lg n ^ k₁) (c₂ * (n / b + b + 1) * lg n ^ k₂) : ℕ) := by
      exact_mod_cast Nat.le_add_left _ _
    refine le_trans ?_ (fin (C := 2 * cT + (560 + 32 * c₁ + 96 * c₂)) hW0 (by linarith))
    rw [lgn_eq, Nat.cast_add]
    push_cast at h1 ⊢
    push_cast at h6
    linarith [h6.trans (h2.trans h4)]

end RangeLIS.TreePivot
