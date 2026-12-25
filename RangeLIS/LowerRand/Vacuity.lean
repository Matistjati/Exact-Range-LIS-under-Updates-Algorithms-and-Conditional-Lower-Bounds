import RangeLIS.LowerRand.Main

/-!
# Vacuity checks for the definitions of `Defs.lean`

* `faultyD`: a genuinely randomised structure (three coin outcomes; on one of them every answer
  is off by one) that satisfies `RCorrect`, `RPreBound 1 1` and the amortised bound with
  `cU = 1`, `a = b = 0`. So the hypotheses of `LR1_reduction` are satisfiable, also by a
  structure that errs with probability `1/3`.
* `faultyD_errs`: it does err (for a concrete input, the answer is wrong for coin `0`).
* `not_conj_all`: through `LR1`, `ROMvConj` for the class of *all* randomised algorithms is
  false (declared costs are free; `faultyD` declares cost 1 per query). As for L1/L2 the
  conjecture must be restricted to a class with honest declared costs.
* `conj_empty`: `ROMvConj` for the empty class holds, so the hypothesis is not contradictory.
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

/-- Stores the array and evaluates the specification; with coin `0` it adds one to every
answer. Declared costs: `N` for the build, `1` per operation. -/
def faultyD : RRLStruct where
  State := Fin 3 × Arr
  Coin _ := Fin 3
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ ω a := ((ω, a.map some), a.length)
  assign s p y := ((s.1, s.2.set p (some y)), 1)
  query s l r := ((if s.1 = 0 then rangeLis s.2 l r + 1 else rangeLis s.2 l r, s), 1)

theorem faultyD_exec (h : ℕ) (ω : Fin 3) (c : Fin 3) (s : Arr) (ops : List Op) :
    ((faultyD.inst h ω).exec (c, s) ops).2.1 =
        (runOps s ops).2.map (fun x => if c = 0 then x + 1 else x) ∧
      ((faultyD.inst h ω).exec (c, s) ops).2.2 = numAssign ops + numQuery ops := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    cases o with
    | assign p y =>
      obtain ⟨h1, h2⟩ := ih (s.set p (some y))
      refine ⟨h1, ?_⟩
      change 1 + ((faultyD.inst h ω).exec (c, s.set p (some y)) os).2.2 = _
      rw [h2]; simp [numAssign, numQuery]; omega
    | query l r =>
      obtain ⟨h1, h2⟩ := ih s
      refine ⟨?_, ?_⟩
      · change (if c = 0 then rangeLis s l r + 1 else rangeLis s l r) ::
          ((faultyD.inst h ω).exec (c, s) os).2.1 = _
        rw [h1]; rfl
      · change 1 + ((faultyD.inst h ω).exec (c, s) os).2.2 = _
        rw [h2]; simp [numAssign, numQuery]; omega

theorem ex_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : ex (fun _ : Ω => c) = c := by
  unfold ex
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

theorem faultyD_correct : faultyD.RCorrect := by
  intro h a ops _ _ _ j _
  classical
  rw [pr_eq]
  have hgood : ∀ c : Fin 3, c ≠ 0 →
      ((faultyD.inst h c).exec ((faultyD.inst h c).build a).1 ops).2.1[j]? =
        (runOps (a.map some) ops).2[j]? := by
    intro c hc
    have := (faultyD_exec h c c (a.map some) ops).1
    change ((faultyD.inst h c).exec (c, a.map some) ops).2.1[j]? = _
    rw [this]
    simp [hc]
  have hsub : ((({1, 2} : Finset (Fin 3))) : Finset (faultyD.Coin h)) ⊆
      univ.filter (fun ω : faultyD.Coin h =>
      ((faultyD.inst h ω).exec ((faultyD.inst h ω).build a).1 ops).2.1[j]? =
        (runOps (a.map some) ops).2[j]?) := by
    intro ω hω
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood ω ?_⟩
    have hω' : @Membership.mem (Fin 3) (Finset (Fin 3)) _ ({1, 2} : Finset (Fin 3)) ω := hω
    intro e
    have e' : @Eq (Fin 3) ω 0 := e
    rw [e'] at hω'
    exact absurd hω' (by decide)
  have hc := card_le_card hsub
  have h2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hcard : Fintype.card (faultyD.Coin h) = 3 := Fintype.card_fin 3
  rw [hcard]
  have : (2 : ℝ) ≤ ((univ.filter (fun ω : faultyD.Coin h =>
      ((faultyD.inst h ω).exec ((faultyD.inst h ω).build a).1 ops).2.1[j]? =
        (runOps (a.map some) ops).2[j]?)).card : ℝ) := by exact_mod_cast h2 ▸ hc
  push_cast
  linarith

theorem faultyD_pre : faultyD.RPreBound 1 1 := by
  intro h a _
  have e : (fun ω : faultyD.Coin h => ((faultyD.build h ω a).2 : ℝ)) =
      fun _ => (a.length : ℝ) := rfl
  rw [e, ex_const, Real.rpow_one]; linarith

theorem faultyD_amort :
    faultyD.RAmortBound (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) := by
  intro h a ops _ _ _ _
  have e : (fun ω : faultyD.Coin h =>
      (((faultyD.inst h ω).exec ((faultyD.inst h ω).build a).1 ops).2.2 : ℝ)) =
      fun _ => ((numAssign ops + numQuery ops : ℕ) : ℝ) := by
    funext ω
    exact congrArg (Nat.cast) (faultyD_exec h ω ω (a.map some) ops).2
  rw [e, ex_const]
  simp only [Real.rpow_zero, mul_one]
  push_cast
  have : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  linarith

/-- `faultyD` errs: on `[0]` the query `LIS(A[0..0])` is answered wrongly with coin `0`. -/
theorem faultyD_errs :
    ((faultyD.inst 1 ((0 : Fin 3) : faultyD.Coin 1)).exec
      ((faultyD.inst 1 ((0 : Fin 3) : faultyD.Coin 1)).build [0]).1 [Op.query 0 0]).2.1[0]? ≠
      (runOps ([0].map some) [Op.query 0 0]).2[0]? := by
  have := (faultyD_exec 1 ((0 : Fin 3) : faultyD.Coin 1) 0 ([0].map some) [Op.query 0 0]).1
  change ((faultyD.inst 1 ((0 : Fin 3) : faultyD.Coin 1)).exec (0, [0].map some)
    [Op.query 0 0]).2.1[0]? ≠ _
  rw [this]
  simp [runOps]

/-- The OMv conjecture for the class of all randomised algorithms is false (declared costs). -/
theorem not_conj_all : ¬ ROMvConj (fun _ => True) := by
  intro hC
  have := LR1 (fun _ => True) 0 0 faultyD 0 0 hC faultyD_correct 1 1 1 (fun _ => trivial)
    faultyD_pre faultyD_amort le_rfl le_rfl
  norm_num at this

/-- The conjecture for the empty class holds. -/
theorem conj_empty : ROMvConj (fun _ => False) := fun _ _ _ h => absurd h id

end RangeLIS.Lower.Rand
