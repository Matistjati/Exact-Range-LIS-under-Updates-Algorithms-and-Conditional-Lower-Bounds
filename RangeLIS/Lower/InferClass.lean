import RangeLIS.Lower.InferMain

/-!
# What the class of algorithms contributes to `l1_lower` and `l2_lower`

Costs in the light model are declared, so the
hypothesis `OuMvHard 𝒜 γ 2` means something only for a class `𝒜` of honest algorithms.
* `lower_iff_reduction`: L1 quantified over all classes is equivalent to the reduction itself.
* `not_hard_read`: the hypothesis is false for every class containing an algorithm that charges
  for reading all input bits but not for computing.
* `unitD`, `unitD_correct`, `unitD_worst_one`, `unit_within`: a correct structure with unit declared
  costs satisfies the cost hypotheses of `l1_lower_eta` and `l2_lower_eta` for all `a, b ≥ 0`.
* `not_hard_assembled`: the hypothesis is false for every class containing the algorithm assembled
  from `unitD`. So `𝒜 (asmL1 kb D)` is where "the declared costs of `D` are honest" is assumed.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-! ### The class adds no content -/

/-- For the one-element class `𝒜 = {A}`, `OuMvHard` is the negated conclusion of the reduction. -/
theorem hard_singleton (A : OuMvAlg) (γ lam : ℝ) :
    OuMvHard (fun B => B = A) γ lam ↔ ¬ (OuMvCorrect A γ lam ∧ OuMvFast A γ lam) :=
  ⟨fun h => h A rfl, fun h _ hB => hB ▸ h⟩

/-- The class-quantified form of L1 is equivalent to the reduction: `𝒜` adds no content. -/
theorem lower_iff_reduction (kb : ℕ) (D : RLStruct) (P : Prop) :
    (∀ 𝒜 : OuMvAlg → Prop, 𝒜 (asmL1 kb D) → (∀ γ, 0 < γ → OuMvHard 𝒜 γ 2) → P) ↔
      (¬ P → ∃ γ, 0 < γ ∧ OuMvCorrect (asmL1 kb D) γ 2 ∧ OuMvFast (asmL1 kb D) γ 2) := by
  constructor
  · intro h hP
    by_contra hno
    refine hP (h (fun B => B = asmL1 kb D) rfl fun γ hγ => ?_)
    rw [hard_singleton]
    exact fun hcf => hno ⟨γ, hγ, hcf⟩
  · intro h 𝒜 hA hH
    by_contra hP
    obtain ⟨γ, hγ, hcf⟩ := h hP
    exact hH γ hγ _ hA hcf

/-! ### Charging for the input only -/

/-- Computes `uᵀMv` directly and charges the number of input bits. -/
def readAlg : OuMvAlg where
  State := ℕ × ℕ × (ℕ → ℕ → Bool)
  pre n1 n2 _ M := ((n1, n2, M), n1 * n2)
  step s u v := ((uMv s.1 s.2.1 s.2.2 u v, s), s.1 + s.2.1)

theorem readAlg_runFrom (n1 n2 : ℕ) (M : ℕ → ℕ → Bool) (ps : List Pair) :
    readAlg.runFrom (n1, n2, M) ps =
      (ps.map (fun p => uMv n1 n2 M p.1 p.2), ps.length * (n1 + n2)) := by
  induction ps with
  | nil => simp [OuMvAlg.runFrom]
  | cons p ps ih =>
    simp only [OuMvAlg.runFrom, List.map_cons]
    change (_ :: (readAlg.runFrom (n1, n2, M) ps).1,
      (n1 + n2) + (readAlg.runFrom (n1, n2, M) ps).2) = _
    rw [ih]; simp only [List.length_cons]; congr 1; ring

/-- `readAlg` is correct and fast for every `γ > 0`, so `OuMvHard` is false for every class that
contains it: charging honestly for input and output, but not for computation, is not enough. -/
theorem not_hard_read (𝒜 : OuMvAlg → Prop) (hA : 𝒜 readAlg) (γ lam : ℝ) (hγ : 0 < γ) :
    ¬ OuMvHard 𝒜 γ lam := by
  intro h
  refine h readAlg hA ⟨fun n2 n3 M ps _ => congrArg Prod.fst (readAlg_runFrom _ _ M ps), ?_⟩
  set ε := min 1 (1 / γ) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεγ : γ * ε ≤ 1 := by
    calc γ * ε ≤ γ * (1 / γ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hγ.le
      _ = 1 := by field_simp
  refine ⟨1, 2, ε, hε0, ?_⟩
  rintro n2 n3 M ps ⟨h2, -, hlen⟩
  obtain ⟨hC1, hCR, -⟩ := dimN1_bounds hγ.le h2
  set C := dimN1 γ n2
  have hRr : (1 : ℝ) ≤ n2 := by exact_mod_cast h2
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  constructor
  · change ((C * n2 : ℕ) : ℝ) ≤ _
    rw [Real.rpow_one]; push_cast; nlinarith
  · change ((readAlg.runFrom (C, n2, M) ps).2 : ℝ) ≤ _
    rw [readAlg_runFrom, hlen]
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ (1 - ε) := Real.one_le_rpow hCr (by linarith)
    have h3 : (C : ℝ) ^ ε ≤ n2 := by
      calc (C : ℝ) ^ ε ≤ ((n2 : ℝ) ^ γ) ^ ε := Real.rpow_le_rpow (by linarith) hCR hε0.le
        _ = (n2 : ℝ) ^ (γ * ε) := (Real.rpow_mul (by linarith) _ _).symm
        _ ≤ (n2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hRr hεγ
        _ = n2 := Real.rpow_one _
    have h4 : (C : ℝ) = (C : ℝ) ^ (1 - ε) * (C : ℝ) ^ ε := by
      rw [← Real.rpow_add (by linarith)]; simp
    have h5 : (C : ℝ) ≤ (C : ℝ) ^ (1 - ε) * n2 := by
      calc (C : ℝ) = (C : ℝ) ^ (1 - ε) * (C : ℝ) ^ ε := h4
        _ ≤ (C : ℝ) ^ (1 - ε) * n2 := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : (n2 : ℝ) ≤ (C : ℝ) ^ (1 - ε) * n2 := by nlinarith
    have h7 : (0 : ℝ) ≤ n3 := Nat.cast_nonneg _
    push_cast
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) h7
    linarith

/-! ### Declared unit costs -/

/-- A correct structure (it stores the array and evaluates the specification) that declares cost 1
for every operation and `N` for the build. -/
def unitD : RLStruct where
  State := Arr
  build a := (a.map some, a.length)
  assign s p y := (s.set p (some y), 1)
  query s l r := ((rangeLis s l r, s), 1)

theorem unitD_exec (s : Arr) (ops : List Op) :
    (unitD.exec s ops).2.1 = (runOps s ops).2 ∧
      (unitD.exec s ops).2.2 = numAssign ops + numQuery ops := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    cases o with
    | assign p y =>
      obtain ⟨h1, h2⟩ := ih (s.set p (some y))
      refine ⟨h1, ?_⟩
      change 1 + (unitD.exec (s.set p (some y)) os).2.2 = _
      rw [h2]; simp [numAssign, numQuery]; omega
    | query l r =>
      obtain ⟨h1, h2⟩ := ih s
      refine ⟨congrArg (rangeLis s l r :: ·) h1, ?_⟩
      change 1 + (unitD.exec s os).2.2 = _
      rw [h2]; simp [numAssign, numQuery]; omega

theorem unitD_correct : unitD.Correct := fun a ops _ => (unitD_exec _ ops).1

theorem unitD_worst_one : unitD.WorstBound (fun _ => 1) (fun _ => 1) :=
  fun _ _ _ _ => ⟨fun _ _ _ => by simp [unitD], fun _ _ => by simp [unitD]⟩

/-- **The cost hypotheses are satisfiable**: unit worst-case costs are within `N^a`, `N^b` for all
exponents `a, b ≥ 0`. (False before the restriction to non-empty arrays: AGENT_REVIEW32 D1.) -/
theorem unit_within (D : RLStruct) (hW : D.WorstBound (fun _ => 1) (fun _ => 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D.AmortBound (fun N => 1 * (N : ℝ) ^ a) (fun N => 1 * (N : ℝ) ^ b) := by
  refine amort_of_worst D _ _ ?_ (fun N => by positivity) (fun N => by positivity)
  intro l ops hne hv
  have hN : (1 : ℝ) ≤ l.length := by
    exact_mod_cast List.length_pos_iff.2 hne
  obtain ⟨h1, h2⟩ := hW l ops hne hv
  exact ⟨fun p y hp => (h1 p y hp).trans (by simpa using Real.one_le_rpow hN ha),
    fun x y => (h2 x y).trans (by simpa using Real.one_le_rpow hN hb)⟩

/-- `unitD` declares unit costs for work it does not pay for, so the algorithm assembled from it
is correct and fast at `γ = l1Gamma 0 0 = 1/2`: the hypothesis `hH` of `l1_lower` is false for
every class that contains it (e.g. the class of all algorithms assembled from correct
structures). So `𝒜 (asmL1 kb D)` is where "the declared costs of `D` are honest" is assumed. -/
theorem not_hard_assembled (𝒜 : OuMvAlg → Prop) (kb : ℕ) (hA : 𝒜 (asmL1 kb unitD)) :
    ¬ ∀ γ, 0 < γ → OuMvHard 𝒜 γ 2 := by
  intro hH
  have hpre : unitD.PreBound 1 1 := by
    intro a
    change ((a.length : ℕ) : ℝ) ≤ _
    rw [Real.rpow_one]; linarith
  have hT : unitD.AmortBound (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) := by
    refine amort_of_worst _ _ _ ?_ (fun N => by positivity) (fun N => by positivity)
    simpa using unitD_worst_one
  have := l1_lower 𝒜 kb unitD hA hH unitD_correct hpre hT le_rfl le_rfl
  norm_num at this

end RangeLIS.Lower.Infer
