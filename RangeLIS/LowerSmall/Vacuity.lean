import RangeLIS.LowerSmall.Main

/-!
# The restricted hypotheses are satisfiable and strictly weaker

* `flagStruct ok`: the specification run directly, unit costs; it answers `0` to every query if `ok` rejects the
  initial array.
* `spec_hyps`: `flagStruct (fun _ => true)` satisfies every hypothesis of `lower_small_reduction` (with `a = b = 0`:
  declared costs, see `InferClass.lean`, `not_hard_assembled`, for why this does not refute anything).
* `smallOnly_hyps`, `smallOnly_not_correct`: the structure that answers `0` unless all initial values are `≥ 1`
  satisfies the restricted hypotheses but not `RLStruct.Correct`: the new theorem covers structures the old
  `L1_reduction`/`L2_reduction` do not.
-/

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

def flagStruct (ok : List ℤ → Bool) : RLStruct where
  State := Arr × Bool
  build a := ((a.map some, ok a), a.length)
  assign s p y := ((s.1.set p (some y), s.2), 1)
  query s l r := ((if s.2 then rangeLis s.1 l r else 0, s), 1)

theorem flag_exec_out (ok : List ℤ → Bool) :
    ∀ (ops : List Op) (s : Arr), ((flagStruct ok).exec (s, true) ops).2.1 = (runOps s ops).2 := by
  intro ops
  induction ops with
  | nil => intro s; rfl
  | cons o os ih =>
    intro s
    cases o with
    | assign p y => exact ih _
    | query l r =>
      simp only [RLStruct.exec, runOps]
      exact congrArg₂ List.cons (by simp [flagStruct]) (ih s)

theorem flag_exec_cost (ok : List ℤ → Bool) :
    ∀ (ops : List Op) (s : (flagStruct ok).State),
      ((flagStruct ok).exec s ops).2.2 = numAssign ops + numQuery ops := by
  intro ops
  induction ops with
  | nil => intro s; rfl
  | cons o os ih =>
    intro s
    cases o with
    | assign p y =>
      simp only [RLStruct.exec]
      rw [ih]; simp [flagStruct, numAssign, numQuery]; omega
    | query l r =>
      simp only [RLStruct.exec]
      rw [ih]; simp [flagStruct, numAssign, numQuery]; omega

theorem flag_amort (ok : List ℤ → Bool) :
    (flagStruct ok).AmortBound (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) := by
  intro a ops _ _
  rw [flag_exec_cost ok ops]
  simp only [Real.rpow_zero, mul_one, Nat.cast_add]
  have : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  linarith

theorem flag_pre (ok : List ℤ → Bool) : (flagStruct ok).PreBound 1 1 := by
  intro a
  simp only [Real.rpow_one, one_mul]
  change ((a.length : ℕ) : ℝ) ≤ _
  linarith

/-- The specification with unit costs. -/
abbrev specS : RLStruct := flagStruct (fun _ => true)

theorem spec_correct : specS.Correct := by
  intro a ops _
  exact flag_exec_out _ ops _

theorem spec_hyps : specS.CorrectSmall ∧ specS.PreBoundSmall 1 1 ∧
    specS.AmortBoundSmall (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) :=
  ⟨correctSmall_of_correct _ spec_correct, preBoundSmall_of_preBound _ (flag_pre _),
    amortBoundSmall_of_amortBound _ (flag_amort _)⟩

/-- Answers `0` unless every initial value is at least `1`. -/
abbrev smallOnly : RLStruct := flagStruct (fun a => a.all (fun y => decide (1 ≤ y)))

theorem smallOnly_hyps : smallOnly.CorrectSmall ∧ smallOnly.PreBoundSmall 1 1 ∧
    smallOnly.AmortBoundSmall (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) := by
  refine ⟨?_, preBoundSmall_of_preBound _ (flag_pre _),
    amortBoundSmall_of_amortBound _ (flag_amort _)⟩
  intro a ops ha _
  have hok : (a.all (fun y => decide (1 ≤ y))) = true := by
    rw [List.all_eq_true]; intro y hy; simpa using (ha y hy).1
  change ((flagStruct _).exec ((a.map some, a.all (fun y => decide (1 ≤ y)))) ops).2.1 = _
  rw [hok]
  exact flag_exec_out _ ops _

theorem smallOnly_not_correct : ¬ smallOnly.Correct := by
  intro h
  have := h [0] [Op.query 0 0] (by intro o ho p y hpy; simp at ho; subst ho; cases hpy)
  revert this
  decide

/-- The hypotheses of `lower_small_reduction` hold for `smallOnly` (with `a = b = 0`), which is not `Correct`. -/
example (kb kc : ℕ) : ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kc (minGamma 0 0) θ (asmMin kb smallOnly)) ∧
    ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (omvChain kc (minGamma 0 0) θ (asmMin kb smallOnly)) :=
  lower_small_reduction kb kc smallOnly smallOnly_hyps.1 1 1 1 0 0 smallOnly_hyps.2.1
    smallOnly_hyps.2.2 le_rfl le_rfl (Or.inl (by norm_num))

end RangeLIS.Lower.Small
