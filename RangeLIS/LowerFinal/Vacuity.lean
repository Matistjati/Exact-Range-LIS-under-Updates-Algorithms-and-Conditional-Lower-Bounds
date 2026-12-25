import RangeLIS.LowerFinal.Main

/-!
# Vacuity checks for the deterministic statements

* `inRange`: the specification for in-range queries, unit costs; it answers `7` to a query with
  `l > r` or `r ≥ N`. `inRange_hyps`: it satisfies `CorrectF`, `PreBoundF 1 1` and `AmortBoundF`
  with `a = b = 0`, so the hypotheses of `lower_reduction` are satisfiable.
  `inRange_not_correctSmall`: it does not satisfy `CorrectSmall` of `LowerSmall`, so the new
  hypotheses are strictly weaker (difference 3 of the brief).
* `correctF_of_small`, `amortF_of_small`: the old small-value hypotheses imply the new ones.
* The `example` applies `lower_reduction` to `inRange`; `chainIn` is a computable OMv algorithm
  (no `noncomputable`), and `#eval` runs it on a `2 × 2` instance.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

def inRange : RLStruct where
  State := Arr
  build a := (a.map some, a.length)
  assign s p y := (s.set p (some y), 1)
  query s l r := ((if l ≤ r ∧ r < s.length then rangeLis s l r else 7, s), 1)

theorem inRange_exec : ∀ (ops : List Op) (s : Arr), QueryIn s.length ops →
    (inRange.exec s ops).2.1 = (runOps s ops).2 ∧
      (inRange.exec s ops).2.2 = numAssign ops + numQuery ops := by
  intro ops
  induction ops with
  | nil => intro s _; exact ⟨rfl, rfl⟩
  | cons o os ih =>
    intro s hq
    have hq' : ∀ s' : Arr, s'.length = s.length → QueryIn s'.length os := by
      intro s' hs o' ho' l r he
      rw [hs]; exact hq o' (List.mem_cons_of_mem _ ho') l r he
    cases o with
    | assign p y =>
      obtain ⟨h1, h2⟩ := ih (s.set p (some y)) (hq' _ (List.length_set ..))
      refine ⟨h1, ?_⟩
      change 1 + (inRange.exec (s.set p (some y)) os).2.2 = _
      rw [h2]; simp [numAssign, numQuery]; omega
    | query l r =>
      obtain ⟨h1, h2⟩ := ih s (hq' s rfl)
      have hlr := hq _ List.mem_cons_self l r rfl
      refine ⟨?_, ?_⟩
      · change (if l ≤ r ∧ r < s.length then rangeLis s l r else 7) ::
          (inRange.exec s os).2.1 = _
        rw [if_pos hlr, h1]; rfl
      · change 1 + (inRange.exec s os).2.2 = _
        rw [h2]; simp [numAssign, numQuery]; omega

theorem inRange_hyps : inRange.CorrectF ∧ inRange.PreBoundF 1 1 ∧
    inRange.AmortBoundF (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ops _ _ hops
    have hq : QueryIn (a.map some).length ops := by rw [List.length_map]; exact hops.2
    exact (inRange_exec ops (a.map some) hq).1
  · intro a _ _
    simp only [Real.rpow_one, one_mul]
    exact le_of_eq rfl
  · intro a ops _ _ hops
    have hq : QueryIn (a.map some).length ops := by rw [List.length_map]; exact hops.2
    change ((inRange.exec (a.map some) ops).2.2 : ℝ) ≤ _
    rw [(inRange_exec ops (a.map some) hq).2]
    simp only [Real.rpow_zero, mul_one, Nat.cast_add]
    have : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
    linarith

theorem inRange_not_correctSmall : ¬ inRange.CorrectSmall := by
  intro h
  have := h [1] [Op.query 0 5] (by intro y hy; simp at hy; subst hy; exact ⟨le_refl _, by norm_num⟩)
    (by intro o ho p y hpy; simp at ho; subst ho; cases hpy)
  revert this
  decide

theorem correctF_of_small (D : RLStruct) (h : D.CorrectSmall) : D.CorrectF :=
  fun a ops _ ha hops => h a ops ha hops.1

theorem amortF_of_small (D : RLStruct) {U Q : ℕ → ℝ} (h : D.AmortBoundSmall U Q) :
    D.AmortBoundF U Q :=
  fun a ops hne ha hops => h a ops hne ha hops.1

/-- The hypotheses of `lower_reduction` hold for `inRange`. -/
example (kb kc : ℕ) : ∃ γ θ : ℚ, 0 < γ ∧ 0 < θ ∧ OMvCorrect (chainQ kc γ θ (asmMin kb inRange)) ∧
    ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (chainQ kc γ θ (asmMin kb inRange)) :=
  lower_reduction kb kc inRange inRange_hyps.1 1 1 1 0 0 inRange_hyps.2.1 inRange_hyps.2.2
    le_rfl le_rfl (Or.inl (by norm_num))

/-- A computable instance of the constructed OMv algorithm. -/
def chainIn : OMvAlg := chainQ 1 (1 / 2) (1 / 8) (asmMin 1 inRange)

-- `M = [[1,0],[0,1]]`, vectors `(1,0)` and `(0,1)`: prints `[[true, false], [false, true]]`.
#eval ((chainIn.runFrom (chainIn.pre 2 (fun i j => decide (i = j))).1
  [fun i => decide (i = 0), fun i => decide (i = 1)]).1)

end RangeLIS.Lower.Final
