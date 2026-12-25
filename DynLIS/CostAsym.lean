import DynLIS.CostC

/-!
# The time bound: `O(√N log³ N)` per update (P19, C4 end; Theorem 11.1, update-time clause)

PLAN.md §9. With `b = ⌊√N⌋ + 1`, an `M`-query cost `cM ≤ c₁ (log₂ b + 1)` (Corollary 4.5 by a
dominance-count structure on `Π`) and a `Π`-construction cost `cPi ≤ c₂ b (log₂ b + 1)²`
(Theorem 12.2), every update of every run costs at most
`(4900 c₁³ + 2 c₂) (⌊√N⌋ + 1) (log₂ (N + 2) + 1)³` counted units (`runC_cost_sqrt`).
-/

namespace DynLIS

theorem phaseBound_eq (cM cPi N b : ℕ) : phaseBound cM cPi N b =
    2 * b + 2 * b * (3 * (3 * Nat.log 2 (N + b + 1) + 9)) + (2 * (3 * Nat.log 2 (N + 2) + 9) + ((N + b - 1) / b) * (2 * ((3 * Nat.log 2 (N + 2) + 9) * ((2 * (2 * (Nat.clog 2 b + 1) * (Nat.clog 2 b + cM + 1) + (3 * Nat.log 2 (N + 1) + 8) + cM + 2) + (3 * Nat.log 2 (N + 1) + 8) + 1) + 1)) + (2 * (2 * (Nat.clog 2 b + 1) * (Nat.clog 2 b + cM + 1) + (3 * Nat.log 2 (N + 1) + 8) + cM + 2) + (3 * Nat.log 2 (N + 1) + 8) + 1) + 1) + 2) + (((N + b - 1) / b) + 1) * (2 * Nat.clog 2 b * (((3 * Nat.log 2 (b + 1) + 8) + 2) * (2 * (Nat.clog 2 b + cM + 1) + 1) + 2) + 2) + (((N + b - 1) / b) + 1) * (2 * (3 * Nat.log 2 (N + 1) + 9) + 1) + (1 + b * (3 * Nat.log 2 (b + 1) + 10) + (b + 1) + (1 + b * ((3 * Nat.log 2 (N + 1) + 8) + 2)) + 2 * b * ((3 * Nat.log 2 (b + 1) + 10) * (2 * (Nat.clog 2 b + cM + 1) + 1) + 1) + 1) + cPi + cancelCost b := by
  simp only [phaseBound, predBound, probeBound, addBound, buildBound]

/-- `phaseBound` is monotone in its logarithms: all of them at most `M`, and `K ≤ b`. -/
theorem phaseBound_le (cM cPi N b M : ℕ) (hK : (N + b - 1) / b ≤ b)
    (h1 : Nat.log 2 (N + b + 1) ≤ M) (h2 : Nat.log 2 (N + 2) ≤ M) (h3 : Nat.log 2 (N + 1) ≤ M)
    (h4 : Nat.log 2 (b + 1) ≤ M) (h5 : Nat.clog 2 b ≤ M) (h6 : cM ≤ M) :
    phaseBound cM cPi N b ≤ 2 * b + 2 * b * (3 * (3 * M + 9)) + (2 * (3 * M + 9) + b * (2 * ((3 * M + 9) * ((2 * (2 * (M + 1) * (M + M + 1) + (3 * M + 8) + M + 2) + (3 * M + 8) + 1) + 1)) + (2 * (2 * (M + 1) * (M + M + 1) + (3 * M + 8) + M + 2) + (3 * M + 8) + 1) + 1) + 2) + (b + 1) * (2 * M * (((3 * M + 8) + 2) * (2 * (M + M + 1) + 1) + 2) + 2) + (b + 1) * (2 * (3 * M + 9) + 1) + (1 + b * (3 * M + 10) + (b + 1) + (1 + b * ((3 * M + 8) + 2)) + 2 * b * ((3 * M + 10) * (2 * (M + M + 1) + 1) + 1) + 1) + cPi + 4 * b * (M + 2 + 2) := by
  have h7 : Nat.clog 2 (4 * b) ≤ M + 2 := by
    apply Nat.clog_le_of_le_pow
    have := Nat.le_pow_clog (by norm_num : 1 < 2) b
    calc 4 * b ≤ 4 * 2 ^ Nat.clog 2 b := by omega
      _ = 2 ^ (Nat.clog 2 b + 2) := by ring
      _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [phaseBound_eq]
  unfold cancelCost
  gcongr

theorem phaseBound_poly (b M cPi : ℕ) (hb : 1 ≤ b) (hM : 1 ≤ M) :
    2 * b + 2 * b * (3 * (3 * M + 9)) + (2 * (3 * M + 9) + b * (2 * ((3 * M + 9) * ((2 * (2 * (M + 1) * (M + M + 1) + (3 * M + 8) + M + 2) + (3 * M + 8) + 1) + 1)) + (2 * (2 * (M + 1) * (M + M + 1) + (3 * M + 8) + M + 2) + (3 * M + 8) + 1) + 1) + 2) + (b + 1) * (2 * M * (((3 * M + 8) + 2) * (2 * (M + M + 1) + 1) + 2) + 2) + (b + 1) * (2 * (3 * M + 9) + 1) + (1 + b * (3 * M + 10) + (b + 1) + (1 + b * ((3 * M + 8) + 2)) + 2 * b * ((3 * M + 10) * (2 * (M + M + 1) + 1) + 1) + 1) + cPi + 4 * b * (M + 2 + 2) ≤ 2400 * (b * M ^ 3) + cPi := by
  have h1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have h2 : M ≤ M ^ 2 := by nlinarith
  have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have h4 : 1 ≤ b * M ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h5 : M ^ 3 ≤ b * M ^ 3 := Nat.le_mul_of_pos_left _ hb
  have h6 : b * M ^ 2 ≤ b * M ^ 3 := Nat.mul_le_mul_left _ h3
  have h7 : b * M ≤ b * M ^ 2 := Nat.mul_le_mul_left _ h2
  have h8 : b ≤ b * M := Nat.le_mul_of_pos_right _ hM
  ring_nf
  nlinarith

theorem updateBound_le (cM cPi N b M : ℕ) (hb : 1 ≤ b) (hM : 1 ≤ M) (hK : (N + b - 1) / b ≤ b)
    (h1 : Nat.log 2 (N + b + 1) ≤ M) (h2 : Nat.log 2 (N + 2) ≤ M) (h3 : Nat.log 2 (N + 1) ≤ M)
    (h4 : Nat.log 2 (b + 1) ≤ M) (h5 : Nat.clog 2 b ≤ M) (h6 : cM ≤ M) :
    updateBound cM cPi N b ≤ 4900 * (b * M ^ 3) + 2 * cPi := by
  have hp := (phaseBound_le cM cPi N b M hK h1 h2 h3 h4 h5 h6).trans
    (phaseBound_poly b M cPi hb hM)
  have hM3 : M ≤ b * M ^ 3 := by
    calc M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
      _ ≤ b * M ^ 3 := Nat.le_mul_of_pos_left _ hb
  have h1' : 1 ≤ b * M ^ 3 := le_trans hM hM3
  unfold updateBound
  omega

/-- **Theorem 11.1 in the cost model.** With block size `b = ⌊√N⌋ + 1`, an `M`-query cost
`cM ≤ c₁ (log₂ b + 1)` (Corollary 4.5) and a `Π`-construction cost
`cPi ≤ c₂ b (log₂ b + 1)²` (Theorem 12.2), every update of every run of the counted model
costs at most `(4900 c₁³ + 2 c₂) (⌊√N⌋ + 1) (log₂ (N + 2) + 1)³`: `O(√N log³ N)`. -/
theorem runC_cost_sqrt (A₀ : List ℤ) (ops : List (ℕ × ℤ)) (cM cPi c₁ c₂ : ℕ) (hc₁ : 1 ≤ c₁)
    (hcM : cM ≤ c₁ * (Nat.log 2 (Nat.sqrt A₀.length + 1) + 1))
    (hcPi : cPi ≤ c₂ * (Nat.sqrt A₀.length + 1) * (Nat.log 2 (Nat.sqrt A₀.length + 1) + 1) ^ 2) :
    ∀ c ∈ (runC cM cPi (initC A₀ (Nat.sqrt A₀.length + 1)) ops).2,
      c ≤ (4900 * c₁ ^ 3 + 2 * c₂) * (Nat.sqrt A₀.length + 1) *
        (Nat.log 2 (A₀.length + 2) + 1) ^ 3 := by
  intro c hc
  set N := A₀.length with hN
  set b := Nat.sqrt N + 1 with hb
  set L := Nat.log 2 (N + 2) + 1 with hL
  have hcU := runC_cost cM cPi A₀ b (by omega) ops c hc
  have hb1 : 1 ≤ b := by omega
  have hL1 : 1 ≤ L := by omega
  have hbN : b ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  have hNb : N < b * b := Nat.lt_succ_sqrt N
  have hK : (N + b - 1) / b ≤ b := by
    have e : (b + 1) * b = b * b + b := by ring
    have : N + b - 1 < (b + 1) * b := by rw [e]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 this
    omega
  have hlog : ∀ m, m ≤ N + 2 → Nat.log 2 m ≤ Nat.log 2 (N + 2) := fun m hm =>
    Nat.log_mono_right hm
  have h1 : Nat.log 2 (N + b + 1) ≤ L := by
    have e : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 := Nat.log_mul_base (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show N + b + 1 ≤ (N + 2) * 2 by omega)
    omega
  have h5 : Nat.clog 2 b ≤ L := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 2)
    rw [Nat.succ_eq_add_one, ← hL] at this
    omega
  have hlb : Nat.log 2 b + 1 ≤ L := by have := hlog b (by omega); omega
  have hlL : ∀ m, m ≤ N + 2 → Nat.log 2 m ≤ L := fun m hm => by have := hlog m hm; omega
  -- `M = c₁ L` bounds every logarithm and `cM`
  set M := c₁ * L with hM
  have hLM : L ≤ M := Nat.le_mul_of_pos_left _ hc₁
  have hU := updateBound_le cM cPi N b M hb1 (hL1.trans hLM) hK (h1.trans hLM)
    ((hlL _ le_rfl).trans hLM) ((hlL _ (by omega)).trans hLM) ((hlL _ (by omega)).trans hLM)
    (h5.trans hLM) (hcM.trans (Nat.mul_le_mul_left _ hlb))
  have hPi : cPi ≤ c₂ * b * L ^ 3 := by
    refine hcPi.trans ?_
    calc c₂ * b * (Nat.log 2 b + 1) ^ 2 ≤ c₂ * b * L ^ 2 := by gcongr
      _ ≤ c₂ * b * L ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by norm_num))
  have hM3 : M ^ 3 = c₁ ^ 3 * L ^ 3 := by rw [hM]; ring
  calc c ≤ 4900 * (b * M ^ 3) + 2 * cPi := hcU.trans hU
    _ ≤ 4900 * (b * (c₁ ^ 3 * L ^ 3)) + 2 * (c₂ * b * L ^ 3) := by rw [hM3]; omega
    _ = (4900 * c₁ ^ 3 + 2 * c₂) * b * L ^ 3 := by ring

end DynLIS
