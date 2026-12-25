import RangeLIS.Lower.InferRun

/-!
# The asymptotics of the inference: real inequalities (LOWER.md §3 S4, S6, S7)

* `mono_le`: the one inequality between monomials used throughout: with `C ≤ R^γ ≤ 2C`,
  `R^x·C^y ≤ 2^w·R^z·C^w` whenever `x + γy ≤ z + γw` (`y, w ≥ 0`, `R ≥ 1`).
* `comp_le`: the computation bound `(N + n3R)·cU·N^a + (N + n3C)·cU·N^b + n3·kb·(R+C+1)`
  is at most `K·C^{1−ε}·R·n3` (explicit `K`) under three linear exponent conditions, when
  `N ≤ Kn·n3` and `N ≤ Kn·R^p·C^q`.
* `pre_le`: the preprocessing bound `KP·(N+1)^cP + kb·(N+R+C+1) ≤ K·(RC+1)^{2cP+2}` when
  `N ≤ Kn·(RC)²`.
`asm_fast`, the reductions and the lower bounds built on these are in `InferMain.lean`.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-! ### Real inequalities -/

theorem mono_le {R C γ x y z w : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hCR : C ≤ R ^ γ)
    (hRC : R ^ γ ≤ 2 * C) (hy : 0 ≤ y) (hw : 0 ≤ w) (h : x + γ * y ≤ z + γ * w) :
    R ^ x * C ^ y ≤ 2 ^ w * (R ^ z * C ^ w) := by
  have hR0 : 0 < R := by linarith
  have h1 : C ^ y ≤ R ^ (γ * y) := by
    rw [Real.rpow_mul hR0.le]; exact Real.rpow_le_rpow hC hCR hy
  have h2 : R ^ x * C ^ y ≤ R ^ (x + γ * y) := by
    rw [Real.rpow_add hR0]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR0.le _)
  have h3 : R ^ (x + γ * y) ≤ R ^ (z + γ * w) := Real.rpow_le_rpow_of_exponent_le hR h
  have h4 : R ^ (γ * w) ≤ 2 ^ w * C ^ w := by
    rw [Real.rpow_mul hR0.le, ← Real.mul_rpow (by norm_num) hC]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hR0.le _) hRC hw
  have h5 : R ^ (z + γ * w) ≤ R ^ z * (2 ^ w * C ^ w) := by
    rw [Real.rpow_add hR0]; exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hR0.le _)
  calc R ^ x * C ^ y ≤ R ^ z * (2 ^ w * C ^ w) := h2.trans (h3.trans h5)
    _ = 2 ^ w * (R ^ z * C ^ w) := by ring

/-- `N^a ≤ Kn^a · R^{pa} · C^{qa}` from `N ≤ Kn·R^p·C^q`. -/
theorem pow_size_le {N Kn R C p q a : ℝ} (hN : 0 ≤ N) (hKn : 0 ≤ Kn) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hs : N ≤ Kn * (R ^ p * C ^ q)) :
    N ^ a ≤ Kn ^ a * (R ^ (p * a) * C ^ (q * a)) := by
  calc N ^ a ≤ (Kn * (R ^ p * C ^ q)) ^ a := Real.rpow_le_rpow hN hs ha
    _ = Kn ^ a * (R ^ (p * a) * C ^ (q * a)) := by
      rw [Real.mul_rpow hKn (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hR, ← Real.rpow_mul hC]

/-- **The computation bound** (S4, S6). -/
theorem comp_le {R C γ N n3 a b ε cU kb Kn p q : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    (hCR : C ≤ R ^ γ) (hRC : R ^ γ ≤ 2 * C) (hN : 0 ≤ N) (hNn : N ≤ Kn * n3)
    (hNs : N ≤ Kn * (R ^ p * C ^ q)) (hKn : 0 ≤ Kn) (hn3 : 0 ≤ n3) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcU : 0 ≤ cU) (hkb : 0 ≤ kb) (hq : 0 ≤ q)
    (h1 : (1 + p * a) + γ * (q * a) ≤ 1 + γ * (1 - ε))
    (h2 : p * b + γ * (1 + q * b) ≤ 1 + γ * (1 - ε))
    (h3 : γ ≤ 1 + γ * (1 - ε)) (h4 : 0 ≤ 1 - ε) (hγ : 0 ≤ γ) :
    (N + n3 * R) * (cU * N ^ a) + (N + n3 * C) * (cU * N ^ b) + n3 * (kb * (R + C + 1)) ≤
      2 ^ (1 - ε) * ((Kn + 1) * cU * (Kn ^ a + Kn ^ b) + 3 * kb) * C ^ (1 - ε) * R * n3 := by
  have hR0 : 0 < R := by linarith
  have hC0 : 0 ≤ C := by linarith
  set w := 1 - ε with hw
  set T := 2 ^ w * (R ^ (1 : ℝ) * C ^ w) with hT
  have hT0 : 0 ≤ T := by positivity
  have hR1 : R ^ (1 : ℝ) = R := Real.rpow_one R
  have hC1 : C ^ (1 : ℝ) = C := Real.rpow_one C
  -- update term
  have hu1 : N + n3 * R ≤ (Kn + 1) * n3 * R := by nlinarith
  have hu2 := pow_size_le hN hKn hR0.le hC0 ha hNs
  have hu3 : R ^ (1 + p * a) * C ^ (q * a) ≤ T :=
    mono_le hR hC0 hCR hRC (by positivity) h4 (by linarith)
  have hu4 : R * (R ^ (p * a) * C ^ (q * a)) = R ^ (1 + p * a) * C ^ (q * a) := by
    rw [Real.rpow_add hR0, hR1]; ring
  have hKa : 0 ≤ Kn ^ a := Real.rpow_nonneg hKn _
  have hKb : 0 ≤ Kn ^ b := Real.rpow_nonneg hKn _
  have hU : (N + n3 * R) * (cU * N ^ a) ≤ (Kn + 1) * cU * Kn ^ a * n3 * T := by
    calc (N + n3 * R) * (cU * N ^ a)
        ≤ ((Kn + 1) * n3 * R) * (cU * (Kn ^ a * (R ^ (p * a) * C ^ (q * a)))) :=
          mul_le_mul hu1 (mul_le_mul_of_nonneg_left hu2 hcU)
            (mul_nonneg hcU (Real.rpow_nonneg hN _)) (by positivity)
      _ = (Kn + 1) * cU * Kn ^ a * n3 * (R * (R ^ (p * a) * C ^ (q * a))) := by ring
      _ ≤ (Kn + 1) * cU * Kn ^ a * n3 * T := by
          rw [hu4]; exact mul_le_mul_of_nonneg_left hu3 (by positivity)
  -- query term
  have hq1 : N + n3 * C ≤ (Kn + 1) * n3 * C := by nlinarith
  have hq2 := pow_size_le hN hKn hR0.le hC0 hb hNs
  have hq3 : R ^ (p * b) * C ^ (1 + q * b) ≤ T :=
    mono_le hR hC0 hCR hRC (by positivity) h4 (by linarith)
  have hq4 : C * (R ^ (p * b) * C ^ (q * b)) = R ^ (p * b) * C ^ (1 + q * b) := by
    rcases hC0.lt_or_eq with hCp | hCe
    · rw [Real.rpow_add hCp, hC1]; ring
    · linarith
  have hQ : (N + n3 * C) * (cU * N ^ b) ≤ (Kn + 1) * cU * Kn ^ b * n3 * T := by
    calc (N + n3 * C) * (cU * N ^ b)
        ≤ ((Kn + 1) * n3 * C) * (cU * (Kn ^ b * (R ^ (p * b) * C ^ (q * b)))) :=
          mul_le_mul hq1 (mul_le_mul_of_nonneg_left hq2 hcU)
            (mul_nonneg hcU (Real.rpow_nonneg hN _)) (by positivity)
      _ = (Kn + 1) * cU * Kn ^ b * n3 * (C * (R ^ (p * b) * C ^ (q * b))) := by ring
      _ ≤ (Kn + 1) * cU * Kn ^ b * n3 * T := by
          rw [hq4]; exact mul_le_mul_of_nonneg_left hq3 (by positivity)
  -- bookkeeping
  have hb1 : R ^ (1 : ℝ) * C ^ (0 : ℝ) ≤ T :=
    mono_le hR hC0 hCR hRC (le_refl _) h4 (by have := mul_nonneg hγ h4; linarith)
  have hb2 : R ^ (0 : ℝ) * C ^ (1 : ℝ) ≤ T :=
    mono_le hR hC0 hCR hRC (by norm_num) h4 (by linarith)
  have hb3 : R ^ (0 : ℝ) * C ^ (0 : ℝ) ≤ T :=
    mono_le hR hC0 hCR hRC (le_refl _) h4 (by have := mul_nonneg hγ h4; linarith)
  simp only [Real.rpow_zero, hR1, hC1, mul_one, one_mul] at hb1 hb2 hb3
  have hB : n3 * (kb * (R + C + 1)) ≤ 3 * kb * n3 * T := by
    have : R + C + 1 ≤ 3 * T := by linarith
    calc n3 * (kb * (R + C + 1)) ≤ n3 * (kb * (3 * T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hkb) hn3
      _ = 3 * kb * n3 * T := by ring
  have hfin : 2 ^ w * ((Kn + 1) * cU * (Kn ^ a + Kn ^ b) + 3 * kb) * C ^ w * R * n3 =
      ((Kn + 1) * cU * Kn ^ a + (Kn + 1) * cU * Kn ^ b + 3 * kb) * n3 * T := by
    rw [hT, hR1]; ring
  rw [hfin]
  calc _ ≤ (Kn + 1) * cU * Kn ^ a * n3 * T + (Kn + 1) * cU * Kn ^ b * n3 * T +
        3 * kb * n3 * T := add_le_add (add_le_add hU hQ) hB
    _ = _ := by ring

/-- **The preprocessing bound** (S2, S7). -/
theorem pre_le {R C N KP cP kb Kn : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) (hN : 0 ≤ N)
    (hNs : N ≤ Kn * (R * C) ^ 2) (hKn : 0 ≤ Kn) (hKP : 0 ≤ KP) (hcP : 0 ≤ cP) (hkb : 0 ≤ kb) :
    KP * (N + 1) ^ cP + kb * (N + R + C + 1) ≤
      (KP * (Kn + 1) ^ cP + kb * (Kn + 3)) * (R * C + 1) ^ (2 * cP + 2) := by
  have hRC1 : 1 ≤ R * C := by nlinarith
  generalize hX : R * C + 1 = X
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hX2 : X ^ (2 : ℝ) = X ^ 2 := Real.rpow_two X
  have hsq : (R * C) ^ 2 ≤ X ^ 2 := by nlinarith
  have h1 : N + 1 ≤ (Kn + 1) * X ^ (2 : ℝ) := by rw [hX2]; nlinarith
  have h2 : (N + 1) ^ cP ≤ (Kn + 1) ^ cP * X ^ (2 * cP) := by
    calc (N + 1) ^ cP ≤ ((Kn + 1) * X ^ (2 : ℝ)) ^ cP := Real.rpow_le_rpow (by linarith) h1 hcP
      _ = (Kn + 1) ^ cP * X ^ (2 * cP) := by
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hX0.le]
  have h3 : X ^ (2 * cP) ≤ X ^ (2 * cP + 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h4 : X ^ (2 : ℝ) ≤ X ^ (2 * cP + 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h5 : N + R + C + 1 ≤ (Kn + 3) * X ^ (2 : ℝ) := by
    rw [hX2, add_mul]
    have hXX : X ≤ X ^ 2 := by nlinarith
    have hRle : R ≤ X := by nlinarith
    have hCle : C ≤ X := by nlinarith
    have hNX : N ≤ Kn * X ^ 2 := hNs.trans (mul_le_mul_of_nonneg_left hsq hKn)
    linarith
  have hKc : 0 ≤ (Kn + 1) ^ cP := Real.rpow_nonneg (by linarith) _
  have hXc : 0 ≤ X ^ (2 * cP) := Real.rpow_nonneg hX0.le _
  have e1 : KP * (N + 1) ^ cP ≤ KP * (Kn + 1) ^ cP * X ^ (2 * cP + 2) := by
    calc KP * (N + 1) ^ cP ≤ KP * ((Kn + 1) ^ cP * X ^ (2 * cP)) :=
          mul_le_mul_of_nonneg_left h2 hKP
      _ ≤ KP * ((Kn + 1) ^ cP * X ^ (2 * cP + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hKc) hKP
      _ = KP * (Kn + 1) ^ cP * X ^ (2 * cP + 2) := by ring
  have e2 : kb * (N + R + C + 1) ≤ kb * (Kn + 3) * X ^ (2 * cP + 2) := by
    calc kb * (N + R + C + 1) ≤ kb * ((Kn + 3) * X ^ (2 : ℝ)) := mul_le_mul_of_nonneg_left h5 hkb
      _ ≤ kb * ((Kn + 3) * X ^ (2 * cP + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by linarith)) hkb
      _ = kb * (Kn + 3) * X ^ (2 * cP + 2) := by ring
  nlinarith [e1, e2]

/-! ### The dimensions `n1 = ⌊n2^γ⌋` -/

theorem dimN1_bounds {γ : ℝ} (hγ : 0 ≤ γ) {n2 : ℕ} (h2 : 1 ≤ n2) :
    1 ≤ dimN1 γ n2 ∧ (dimN1 γ n2 : ℝ) ≤ (n2 : ℝ) ^ γ ∧ (n2 : ℝ) ^ γ ≤ 2 * (dimN1 γ n2 : ℝ) := by
  have hx : (1 : ℝ) ≤ (n2 : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast h2) hγ
  have h1 : 1 ≤ dimN1 γ n2 := Nat.le_floor (by simpa using hx)
  refine ⟨h1, Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one ((n2 : ℝ) ^ γ)
  have h1' : (1 : ℝ) ≤ dimN1 γ n2 := by exact_mod_cast h1
  unfold dimN1 at h1' ⊢
  linarith

end RangeLIS.Lower.Infer
