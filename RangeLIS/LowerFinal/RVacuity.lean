import RangeLIS.LowerFinal.RMain
import RangeLIS.LowerFinal.Vacuity
import RangeLIS.LowerRand.Vacuity

/-!
# Vacuity checks for the randomised statements

* `faultyIn`: three coin outcomes; with coin `0` every in-range answer is off by one; every query
  with `l > r` or `r ≥ N` is answered `7`. Declared costs `N` for the build, `1` per operation.
  `faultyIn_hyps`: it satisfies `RCorrectF`, `RPreBoundF 1 1` and `RAmortBoundF` with `cU = 1`,
  `a = b = 0`, so the hypotheses of `lower_rand_reduction` are satisfiable, also by a structure
  that errs with probability `1/3`. The `example` applies `lower_rand_reduction` to it.
* `faultyIn_not_rcorrect`: it does not satisfy `RCorrect` of `LowerRand` (an out-of-range query
  is always wrong), so the new hypotheses are strictly weaker.
* `rcorrectF_of_rcorrect`, `rpreF_of_rpre`, `ramortF_of_ramort`: the old hypotheses imply the new.
* `not_rconj_all`: through `lower_rand`, `ROMvConj` for the class of all randomised algorithms
  is false (declared costs are free); the class hypothesis is needed.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand
open Finset

def faultyIn : RRLStruct where
  State := Fin 3 × Arr
  Coin _ := Fin 3
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ ω a := ((ω, a.map some), a.length)
  assign s p y := ((s.1, s.2.set p (some y)), 1)
  query s l r := ((if l ≤ r ∧ r < s.2.length then
      (if s.1 = 0 then rangeLis s.2 l r + 1 else rangeLis s.2 l r) else 7, s), 1)

theorem faultyIn_exec (h : ℕ) (ω : Fin 3) (c : Fin 3) :
    ∀ (ops : List Op) (s : Arr), QueryIn s.length ops →
    ((faultyIn.inst h ω).exec (c, s) ops).2.1 =
        (runOps s ops).2.map (fun x => if c = 0 then x + 1 else x) ∧
      ((faultyIn.inst h ω).exec (c, s) ops).2.2 = numAssign ops + numQuery ops := by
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
      change 1 + ((faultyIn.inst h ω).exec (c, s.set p (some y)) os).2.2 = _
      rw [h2]; simp [numAssign, numQuery]; omega
    | query l r =>
      obtain ⟨h1, h2⟩ := ih s (hq' s rfl)
      have hlr := hq _ List.mem_cons_self l r rfl
      refine ⟨?_, ?_⟩
      · change (if l ≤ r ∧ r < s.length then
          (if c = 0 then rangeLis s l r + 1 else rangeLis s l r) else 7) ::
          ((faultyIn.inst h ω).exec (c, s) os).2.1 = _
        rw [if_pos hlr, h1]; rfl
      · change 1 + ((faultyIn.inst h ω).exec (c, s) os).2.2 = _
        rw [h2]; simp [numAssign, numQuery]; omega

theorem faultyIn_hyps : faultyIn.RCorrectF ∧ faultyIn.RPreBoundF 1 1 ∧
    faultyIn.RAmortBoundF (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) (fun N => 1 * (N : ℝ) ^ (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h a ops _ _ _ _ hops j _
    classical
    have hq : QueryIn (a.map some).length ops := by rw [List.length_map]; exact hops.2
    rw [pr_eq]
    have hgood : ∀ c : Fin 3, c ≠ 0 →
        ((faultyIn.inst h c).exec ((faultyIn.inst h c).build a).1 ops).2.1[j]? =
          (runOps (a.map some) ops).2[j]? := by
      intro c hc
      have := (faultyIn_exec h c c ops (a.map some) hq).1
      change ((faultyIn.inst h c).exec (c, a.map some) ops).2.1[j]? = _
      rw [this]
      simp [hc]
    have hsub : ((({1, 2} : Finset (Fin 3))) : Finset (faultyIn.Coin h)) ⊆
        univ.filter (fun ω : faultyIn.Coin h =>
        ((faultyIn.inst h ω).exec ((faultyIn.inst h ω).build a).1 ops).2.1[j]? =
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
    have hcard : Fintype.card (faultyIn.Coin h) = 3 := Fintype.card_fin 3
    rw [hcard]
    have : (2 : ℝ) ≤ ((univ.filter (fun ω : faultyIn.Coin h =>
        ((faultyIn.inst h ω).exec ((faultyIn.inst h ω).build a).1 ops).2.1[j]? =
          (runOps (a.map some) ops).2[j]?)).card : ℝ) := by exact_mod_cast h2 ▸ hc
    push_cast
    linarith
  · intro h a _ _ _
    have e : (fun ω : faultyIn.Coin h => ((faultyIn.build h ω a).2 : ℝ)) =
        fun _ => (a.length : ℝ) := rfl
    rw [e, ex_const, Real.rpow_one]; linarith
  · intro h a ops _ _ _ _ hops
    have hq : QueryIn (a.map some).length ops := by rw [List.length_map]; exact hops.2
    have e : (fun ω : faultyIn.Coin h =>
        (((faultyIn.inst h ω).exec ((faultyIn.inst h ω).build a).1 ops).2.2 : ℝ)) =
        fun _ => ((numAssign ops + numQuery ops : ℕ) : ℝ) := by
      funext ω
      exact congrArg (Nat.cast) (faultyIn_exec h ω ω ops (a.map some) hq).2
    rw [e, ex_const]
    simp only [Real.rpow_zero, mul_one]
    push_cast
    have : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
    linarith

theorem faultyIn_not_rcorrect : ¬ faultyIn.RCorrect := by
  intro hC
  have := hC 1 [1] [Op.query 0 5] (by simp) (by simp)
    (by intro o ho p y hpy; simp at ho; subst ho; cases hpy) 0 (by decide)
  classical
  rw [pr_eq] at this
  have hbad : ∀ ω : Fin 3, ¬ (((faultyIn.inst 1 ω).exec ((faultyIn.inst 1 ω).build [1]).1
      [Op.query 0 5]).2.1[0]? = (runOps ([1].map some) [Op.query 0 5]).2[0]?) := by decide
  have he : univ.filter (fun ω : faultyIn.Coin 1 =>
      ((faultyIn.inst 1 ω).exec ((faultyIn.inst 1 ω).build [1]).1 [Op.query 0 5]).2.1[0]? =
        (runOps ([1].map some) [Op.query 0 5]).2[0]?) = ∅ :=
    Finset.filter_false_of_mem (fun ω _ => hbad ω)
  rw [he] at this
  norm_num at this

theorem rcorrectF_of_rcorrect (D : RRLStruct) (h : D.RCorrect) : D.RCorrectF :=
  fun hh a ops _ _ hah hoh hops => h hh a ops hah hoh (fun o ho p y e => (hops.1 o ho p y e).1)

theorem rpreF_of_rpre (D : RRLStruct) {cP KP : ℝ} (h : D.RPreBound cP KP) (hcP : 0 ≤ cP) :
    D.RPreBoundF cP (2 ^ cP * KP) := by
  intro hh a hne _ hah
  have hK := rpre_nonneg D h
  have hN : (1 : ℝ) ≤ a.length := by
    have : 1 ≤ a.length := List.length_pos_iff.2 hne
    exact_mod_cast this
  refine (h hh a hah).trans ?_
  have e : ((a.length : ℝ) + 1) ^ cP ≤ (2 * (a.length : ℝ)) ^ cP :=
    Real.rpow_le_rpow (by linarith) (by linarith) hcP
  rw [Real.mul_rpow (by norm_num) (by linarith)] at e
  nlinarith [mul_le_mul_of_nonneg_left e hK]

theorem ramortF_of_ramort (D : RRLStruct) {U Q : ℕ → ℝ} (h : D.RAmortBound U Q) :
    D.RAmortBoundF U Q :=
  fun hh a ops hne _ hah hoh hops => h hh a ops hne hah hoh (fun o ho p y e => (hops.1 o ho p y e).1)

/-- The hypotheses of `lower_rand_reduction` hold for `faultyIn`. -/
example (kb kc : ℕ) := lower_rand_reduction kb kc faultyIn faultyIn_hyps.1 1 1 1 0 0
  faultyIn_hyps.2.1 faultyIn_hyps.2.2 le_rfl le_rfl (Or.inl (by norm_num))

/-- The OMv conjecture for the class of all randomised algorithms is false (declared costs). -/
theorem not_rconj_all : ¬ ROMvConj (fun _ => True) := by
  intro hC
  have := lower_rand (fun _ => True) 0 0 faultyIn 0 0 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hC
    faultyIn_hyps.1 1 1 1 faultyIn_hyps.2.1 faultyIn_hyps.2.2 le_rfl le_rfl
  norm_num at this

/-- A computable instance of the constructed randomised OMv algorithm. -/
def romvIn : ROMvAlg := romvQ 1 1 faultyIn (1 / 2) (1 / 8) 1 1 1 0 0

-- `M = [[1,0],[0,1]]`, vectors `(1,0)`, `(0,1)`, all coins `1` (honest copies):
-- prints `[[true, false], [false, true]]`.
#eval (((romvIn.alg 2 (fun _ => (1 : Fin 3))).runFrom
  ((romvIn.alg 2 (fun _ => (1 : Fin 3))).pre 2 (fun i j => decide (i = j))).1
  [fun i => decide (i = 0), fun i => decide (i = 1)]).1)

end RangeLIS.Lower.Final
