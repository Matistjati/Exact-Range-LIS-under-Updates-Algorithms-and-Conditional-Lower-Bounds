import RangeLIS.LowerSmall.Run
import RangeLIS.Lower.InferMain

/-!
# The algorithm with ranks is fast; the min gadget's facts

* `asmS_fast`: the analogue of `asm_fast` (`InferMain.lean`) for `asmS` and small-value bounds. The preprocessing
  exponent grows from `2cP + 2` to `2cP + 4` for the rank charge `kb·(|V|+1)²`.
* `minFam_size`, `minFam_vals_le`, `minFam_tpos`, `minFam_tval`: the min gadget as a family.
-/

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

theorem asmS_fast (fam : GFam) (kb : ℕ) (D : RLStruct) {γ ε cP KP cU a b Kn p q : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hcP : 0 ≤ cP) (hKP : 0 ≤ KP) (hcU : 0 ≤ cU) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hKn : 0 ≤ Kn) (hq : 0 ≤ q)
    (h1 : (1 + p * a) + γ * (q * a) ≤ 1 + γ * (1 - ε))
    (h2 : p * b + γ * (1 + q * b) ≤ 1 + γ * (1 - ε))
    (h3 : γ ≤ 1 + γ * (1 - ε)) (h4 : 0 ≤ 1 - ε)
    (hsize : ∀ R C M, 1 ≤ R → 1 ≤ C →
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) ^ p * (C : ℝ) ^ q) ∧
      ((fam.init R C M).length : ℝ) ≤ Kn * ((R : ℝ) * C) ^ 2)
    (hG : ∀ R C M, 1 ≤ R → ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length)
    (hV : ∀ R C M, 1 ≤ R → ∀ i, i < R → ∀ b,
      (fam.data R C M).tval i b ∈ {x | x ∈ famVals fam R C M})
    (hlenV : ∀ R C M, 1 ≤ R → (famVals fam R C M).length ≤ 2 * (fam.init R C M).length)
    (hpre : D.PreBoundSmall cP KP)
    (hT : D.AmortBoundSmall (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) :
    OuMvFast (asmS fam kb D) γ 2 := by
  set Kpre := KP * (Kn + 1) ^ cP + (kb : ℝ) * (Kn + 3)
  set Krk := (kb : ℝ) * (2 * Kn + 1) ^ 2
  set Kcomp := 2 ^ (1 - ε) * ((Kn + 1) * cU * (Kn ^ a + Kn ^ b) + 3 * (kb : ℝ))
  have hKpre : 0 ≤ Kpre := by positivity
  have hKrk : 0 ≤ Krk := by positivity
  have hKcomp : 0 ≤ Kcomp := by positivity
  refine ⟨2 * cP + 4, Kpre + Krk + Kcomp, ε, hε, ?_⟩
  rintro n2 n3 M ps ⟨h2', hthr, hlen⟩
  obtain ⟨hC1, hCR, hRC⟩ := dimN1_bounds hγ.le h2'
  set C := dimN1 γ n2
  have hRr : (1 : ℝ) ≤ n2 := by exact_mod_cast h2'
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  obtain ⟨hs1, hs2⟩ := hsize n2 C M h2' hC1
  set N := (fam.init n2 C M).length
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hn3 : ((n2 : ℝ) * C) ^ 2 ≤ n3 := by
    rw [← Real.rpow_two, mul_comm]; exact hthr
  have hNn : (N : ℝ) ≤ Kn * n3 := hs2.trans (mul_le_mul_of_nonneg_left hn3 hKn)
  have hsub : ∀ x ∈ fam.init n2 C M, x ∈ famVals fam n2 C M :=
    fun x hx => List.mem_append_left _ hx
  have hlV := hlenV n2 C M h2'
  constructor
  · -- preprocessing
    rw [asmS_pre_cost]
    have hb1 := hpre _ (smallArr_map _ _ hsub hlV)
    rw [List.length_map] at hb1
    have hP := pre_le (cP := cP) (KP := KP) (kb := (kb : ℝ)) hRr hCr hN0 hs2 hKn hKP hcP
      (Nat.cast_nonneg kb)
    rw [mul_comm (n2 : ℝ) C] at hP
    have hVr : ((famVals fam n2 C M).length : ℝ) ≤ 2 * N := by exact_mod_cast hlV
    set X : ℝ := (C : ℝ) * n2 + 1 with hXd
    have hX1 : 1 ≤ X := by rw [hXd]; nlinarith
    have hXsq : ((n2 : ℝ) * C) ^ 2 ≤ X ^ 2 := by
      rw [hXd]; nlinarith
    have hNX : (N : ℝ) ≤ Kn * X ^ 2 := hs2.trans (mul_le_mul_of_nonneg_left hXsq hKn)
    have hX2 : (1 : ℝ) ≤ X ^ 2 := by nlinarith
    have hlin : ((famVals fam n2 C M).length : ℝ) + 1 ≤ (2 * Kn + 1) * X ^ 2 := by
      linarith
    have hsq : (((famVals fam n2 C M).length : ℝ) + 1) ^ 2 ≤ (2 * Kn + 1) ^ 2 * X ^ 4 := by
      calc (((famVals fam n2 C M).length : ℝ) + 1) ^ 2 ≤ ((2 * Kn + 1) * X ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlin 2
        _ = (2 * Kn + 1) ^ 2 * X ^ 4 := by ring
    have hX4 : X ^ 4 ≤ X ^ (2 * cP + 4) := by
      have := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 2 * cP + 4 by linarith)
      rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hX22 : X ^ (2 * cP + 2) ≤ X ^ (2 * cP + 4) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXc : 0 ≤ X ^ (2 * cP + 4) := Real.rpow_nonneg (by linarith) _
    push_cast
    have hrk : (kb : ℝ) * (((famVals fam n2 C M).length : ℝ) + 1) ^ 2 ≤ Krk * X ^ (2 * cP + 4) := by
      calc (kb : ℝ) * (((famVals fam n2 C M).length : ℝ) + 1) ^ 2
          ≤ (kb : ℝ) * ((2 * Kn + 1) ^ 2 * X ^ 4) := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
        _ ≤ (kb : ℝ) * ((2 * Kn + 1) ^ 2 * X ^ (2 * cP + 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX4 (by positivity))
              (Nat.cast_nonneg _)
        _ = Krk * X ^ (2 * cP + 4) := by ring
    have hpp : Kpre * X ^ (2 * cP + 2) ≤ Kpre * X ^ (2 * cP + 4) :=
      mul_le_mul_of_nonneg_left hX22 hKpre
    have hKc : 0 ≤ Kcomp * X ^ (2 * cP + 4) := mul_nonneg hKcomp hXc
    linarith
  · -- computation
    have hU0 : 0 ≤ cU * (N : ℝ) ^ a := mul_nonneg hcU (Real.rpow_nonneg hN0 _)
    have hQ0 : 0 ≤ cU * (N : ℝ) ^ b := mul_nonneg hcU (Real.rpow_nonneg hN0 _)
    have hne : fam.init n2 C M ≠ [] := by
      intro h0; have := hG n2 C M h2' 0 h2'; rw [h0] at this; exact absurd this (by simp)
    have hrun := asmS_run_cost_le fam kb D _ _ hT n2 C n3 M (hG n2 C M h2') (hV n2 C M h2') hlV
      hU0 hQ0 hne ps hlen
    have hc := comp_le (kb := (kb : ℝ)) (n3 := (n3 : ℝ)) hRr hCr hCR hRC hN0 hNn hs1 hKn
      (Nat.cast_nonneg _) ha hb hcU (Nat.cast_nonneg _) hq h1 h2 h3 h4 hγ.le
    have hT0 : 0 ≤ (C : ℝ) ^ (1 - ε) * n2 * n3 := by positivity
    calc (((asmS fam kb D).run C n2 n3 M ps).2 : ℝ)
        ≤ Kcomp * (C : ℝ) ^ (1 - ε) * n2 * n3 := by
          refine hrun.trans (le_of_eq_of_le ?_ hc)
          ring
      _ ≤ (Kpre + Krk + Kcomp) * (C : ℝ) ^ (1 - ε) * n2 * n3 := by
          have := mul_nonneg (add_nonneg hKpre hKrk) hT0
          linarith

/-! ### The min gadget as a family -/

theorem minFam_gadget (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 0 < R) :
    (minGadget C R M hR).toGadgetData = minFam.data R C M ∧
      (minFam.init R C M).map some = (minGadget C R M hR).arr (fun _ => false) :=
  ⟨rfl, rfl⟩

theorem minFam_length_le (R C : ℕ) (M : ℕ → ℕ → Bool) :
    (minFam.init R C M).length ≤ 9 * (C * R * min C R) + (C * R + 2 * C + R) := by
  have h := min_length_le C R (3 * min C R + 1) M (fun _ => false)
  change (minVals C R (3 * min C R + 1) M (fun _ => false)).length ≤ _
  simpa [minArr] using h

theorem minFam_R_le (R C : ℕ) (M : ℕ → ℕ → Bool) : R ≤ (minFam.init R C M).length := by
  change R ≤ (minVals C R (3 * min C R + 1) M (fun _ => false)).length
  simp only [minVals, minMid, List.length_append, List.length_map, List.length_reverse,
    List.length_range]
  omega

theorem minFam_vals_le (R C : ℕ) (M : ℕ → ℕ → Bool) :
    (famVals minFam R C M).length ≤ 2 * (minFam.init R C M).length := by
  have := minFam_R_le R C M
  simp only [famVals, List.length_append, List.length_map, List.length_range]
  omega

theorem minFam_tpos (R C : ℕ) (M : ℕ → ℕ → Bool) (i : ℕ) (hi : i < R) :
    (minFam.data R C M).tpos i < (minFam.init R C M).length := by
  have := min_tpos_lt C R (3 * min C R + 1) M (fun _ => false) i hi
  change minTPos C R (3 * min C R + 1) M i < (minVals C R (3 * min C R + 1) M (fun _ => false)).length
  simpa [minArr] using this

theorem minFam_tval (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 1 ≤ R) (i : ℕ) (hi : i < R) (b : Bool) :
    (minFam.data R C M).tval i b ∈ {x | x ∈ famVals minFam R C M} :=
  tval_mem_famVals minFam R C M (minGadget C R M hR) rfl rfl i hi b

/-- Size of the min gadget, `N ≤ 13·CR·min(C,R)`, in the two forms `asmS_fast` uses. -/
theorem minFam_size (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 1 ≤ R) (hC : 1 ≤ C) :
    ((minFam.init R C M).length : ℝ) ≤ 13 * ((R : ℝ) * C ^ 2) ∧
      ((minFam.init R C M).length : ℝ) ≤ 13 * ((R : ℝ) ^ 2 * C) := by
  have h := minFam_length_le R C M
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hm1 : ((min C R : ℕ) : ℝ) ≤ C := by exact_mod_cast min_le_left C R
  have hm2 : ((min C R : ℕ) : ℝ) ≤ R := by exact_mod_cast min_le_right C R
  have hm0 : (0 : ℝ) ≤ ((min C R : ℕ) : ℝ) := Nat.cast_nonneg _
  have h' : ((minFam.init R C M).length : ℝ) ≤
      9 * ((C : ℝ) * R * ((min C R : ℕ) : ℝ)) + ((C : ℝ) * R + 2 * C + R) := by exact_mod_cast h
  have hCR : (0 : ℝ) ≤ (C : ℝ) * R := by positivity
  have e1 : (C : ℝ) * R * ((min C R : ℕ) : ℝ) ≤ C * R * C := mul_le_mul_of_nonneg_left hm1 hCR
  have e2 : (C : ℝ) * R * ((min C R : ℕ) : ℝ) ≤ C * R * R := mul_le_mul_of_nonneg_left hm2 hCR
  constructor <;> nlinarith

end RangeLIS.Lower.Small
