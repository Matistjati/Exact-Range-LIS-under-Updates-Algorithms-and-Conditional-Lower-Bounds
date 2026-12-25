import RangeLIS.Sample.RandDefs
import RangeLIS.Headline.R6

/-!
# Randomised adversaries: from deterministic ones, by averaging over the coins

`against_random`: guarantees against every deterministic adversary give `AgainstRandom`. `R6_random`: this for the structure of `R6`.
-/

namespace RangeLIS.Sample

open Adaptive Headline Finset PivotAlg TreePivot
open scoped ENNReal

variable {α β Ω : Type}

theorem indep_apply (p : PMF α) (q : PMF β) (a : α) (b : β) : indep p q (a, b) = p a * q b := by
  classical
  rw [indep, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' h; simp [Ne.symm h]
  · intro a' h
    rw [PMF.map_apply]
    simp [Ne.symm h]

theorem expect_bind (p : PMF α) (k : α → PMF β) (f : β → ℕ) : expect (p.bind k) f = ∑' a, p a * expect (k a) f := by
  simp only [expect, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

theorem expect_map (p : PMF α) (g : α → β) (f : β → ℕ) : expect (p.map g) f = expect p (f ∘ g) := by
  classical
  rw [PMF.map, expect_bind]
  refine tsum_congr fun a => ?_
  rw [expect, tsum_eq_single (g a)]
  · simp
  · intro b h; simp [h]

theorem expect_indep (p : PMF α) (q : PMF β) (f : α × β → ℕ) :
    expect (indep p q) f = ∑' a, p a * expect q (fun b => f (a, b)) := by
  simp only [indep, expect_bind, expect_map]; rfl

theorem Pr_indep (p : PMF α) (q : PMF β) (A : α × β → Prop) :
    Pr (indep p q) A = ∑' a, p a * Pr q (fun b => A (a, b)) := by
  simp only [Pr, indep, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]; rfl

theorem Pr_map (p : PMF α) (g : α → β) (A : β → Prop) : Pr (p.map g) A = Pr p (A ∘ g) := by
  simp only [Pr, PMF.toOuterMeasure_map_apply]; rfl

theorem Pr_uniform (s : Finset Ω) (hs : s.Nonempty) (A : Ω → Prop) :
    Pr (PMF.uniformOfFinset s hs) A = ENNReal.ofReal (prob s A) := by
  classical
  have h : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [Pr, PMF.toOuterMeasure_uniformOfFinset_apply, prob, ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  congr

theorem expect_uniform (s : Finset Ω) (hs : s.Nonempty) (f : Ω → ℕ) :
    expect (PMF.uniformOfFinset s hs) f = ENNReal.ofReal (average s f) := by
  classical
  have h : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [average, ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, expect, tsum_eq_sum (s := s)]
  · rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [PMF.uniformOfFinset_apply_of_mem hs hx, mul_comm]
  · intro x hx
    rw [PMF.uniformOfFinset_apply_of_notMem hs hx, zero_mul]

theorem expect_le {p : PMF Ω} {f : Ω → ℕ} {t : ℕ} (h : ∀ ω, f ω ≤ t) : expect p f ≤ t := by
  calc expect p f ≤ ∑' ω, p ω * (t : ℝ≥0∞) := ENNReal.tsum_le_tsum fun ω => by gcongr; exact h ω
    _ = t := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- The expected number of assignments is finite: at most `t`. -/
theorem expect_numAssign_le (a₀ : Arr) (p : PMF Ω) (adv : Ω → List ℕ → AOp) (t : ℕ) :
    expect p (fun i => numAssign a₀ (adv i) t) ≤ t :=
  expect_le fun i => length_ups_hist (adv i) _ t

/-- **Averaging over the coins.** -/
theorem against_random {a₀ : Arr} {T : ℕ} {δ : ℝ} {q : PMF Ω} {ans : Ω → List AOp → AOp → ℕ}
    {total : (List ℕ → AOp) → Ω → ℕ → ℕ} {U V F : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : 0 ≤ F)
    (h1 : ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) →
      Pr q (fun ω => Wrong adv ans (oracle a₀) ω T) ≤ ENNReal.ofReal δ)
    (h2 : ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ t ≤ T,
      expect q (fun ω => total adv ω t) ≤ ENNReal.ofReal ((numAssign a₀ adv t * U + t * V) * F)) :
    AgainstRandom a₀ T δ q ans total U V F := by
  refine ⟨fun coins adv hadv => ?_, fun coins adv hadv t ht => ?_⟩
  · rw [Pr_indep]
    calc _ ≤ ∑' i, coins i * ENNReal.ofReal δ := ENNReal.tsum_le_tsum fun i => by gcongr; exact h1 _ (hadv i)
      _ = _ := by rw [ENNReal.tsum_mul_right, coins.tsum_coe, one_mul]
  · have hfin : expect coins (fun i => numAssign a₀ (adv i) t) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top t) (expect_numAssign_le a₀ coins adv t)
    have e : ∀ m : ℝ, 0 ≤ m → ENNReal.ofReal ((m * U + t * V) * F) =
        ENNReal.ofReal m * ENNReal.ofReal (U * F) + ENNReal.ofReal (t * V * F) := fun m hm => by
      rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [expect_indep, e _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    calc _ ≤ ∑' i, coins i * ((numAssign a₀ (adv i) t : ℝ≥0∞) * ENNReal.ofReal (U * F) + ENNReal.ofReal (t * V * F)) :=
          ENNReal.tsum_le_tsum fun i => by
            gcongr
            refine (h2 _ (hadv i) t ht).trans (le_of_eq ?_)
            rw [e _ (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = _ := by
          simp only [mul_add, ← mul_assoc]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, coins.tsum_coe, one_mul]
          rfl

/-- **R6 against randomised adversaries**, for the same structure and sample as in `RangeLIS.Headline.R6`: correctness, and the expected steps of
the assignments. The other bounds of `R6` hold for every sample and any operations, so they do not depend on the adversary. -/
theorem R6_random (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    ∃ hne : (pivotSpace n ⌊(n : ℝ) ^ a⌋₊ T δ).Nonempty,
      AgainstRandom a₀ T δ (PMF.uniformOfFinset (pivotSpace n ⌊(n : ℝ) ^ a⌋₊ T δ) hne)
        (tpAns (SqrtAlg.sqrtAlgB ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊) ⌊(n : ℝ) ^ a⌋₊ ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊ a₀)
        (tpAssignTotal (SqrtAlg.sqrtAlgB ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊) ⌊(n : ℝ) ^ a⌋₊ ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊ a₀)
        ((n : ℝ) ^ a) (δ * (n : ℝ) ^ (3 - 3 * a)) (6000000 * lg n ^ 5 * lgK n T δ) := by
  have H := R6 a₀ hn h0 hT hδ hδ1 ha ha1
  subst hn
  have hΛ := (one_le_lgK h0 hT hδ hδ1).2
  refine ⟨H.correct.1, against_random (by positivity) (by positivity) (by positivity) (fun adv hadv => ?_)
    fun adv hadv t ht => ?_⟩
  · rw [Pr_uniform]
    exact ENNReal.ofReal_le_ofReal (H.correct.2 adv hadv)
  · rw [expect_uniform]
    refine ENNReal.ofReal_le_ofReal ((H.assign_total adv hadv t ht).trans (le_of_eq ?_))
    push_cast; ring

end RangeLIS.Sample
