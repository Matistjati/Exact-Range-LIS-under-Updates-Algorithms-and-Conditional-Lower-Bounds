import RangeLIS.LowerRand.Good

/-!
# The cost of `asmR` on every execution

Proof file (no trusted definitions).
* `asmR_runFrom_cost`: on every coin outcome a run of `asmR` costs at most `k·Brun` plus the
  bookkeeping `kb·k·(R+C+1)` per pair (the budget potential of `cutExec_pot`).
* `asmR_pre_cost`: preprocessing costs at most `k·Bpre + kb·k·(N+R+C+1)`.
* `cbR_scale`: `chainBound` with `T, Kp` scaled by `L ≥ 1` is at most `L` times `chainBound`.
* `rpre_nonneg`, `rpre_max`, `ramort_nonneg`: the constants of a randomised structure.
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

section Run

variable (fam : GFam) (kb : ℕ) (D : RRLStruct) (h k : ℕ) (ω : Fin k → D.Coin h)
  (Bpre : ℕ → ℕ) (Brun : ℕ → ℕ → ℕ → ℕ)

theorem asmR_runFrom_cost : ∀ (ps : List Pair) (st : RSt D k),
    (∀ i, cok D st.bud (st.cps i)) →
    ((asmR fam kb D h k ω Bpre Brun).runFrom st ps).2 ≤
      (∑ i, cpot D st.bud (st.cps i)) + ps.length * (kb * k * (st.R + st.C + 1))
  | [], st, _ => by simp [OuMvAlg.runFrom]
  | (u, v) :: ps, st, hok => by
    set ops := roundOps st.C st.R (fam.data st.R st.C st.M) st.vOld u v
    set e := fun i : Fin k => cutExec D st.bud (st.cps i).1 (st.cps i).2 ops
    have hpot : ∀ i, cok D st.bud (e i).1 ∧ (e i).2.2 + cpot D st.bud (e i).1 ≤
        cpot D st.bud (st.cps i) := fun i => cutExec_pot D st.bud ops _ _ (hok i)
    set st' : RSt D k := ⟨fun i => (e i).1, st.bud, st.R, st.C, st.M, v⟩
    have ih := asmR_runFrom_cost ps st' (fun i => (hpot i).1)
    have e1 : ((asmR fam kb D h k ω Bpre Brun).runFrom st ((u, v) :: ps)).2 =
        ((∑ i, (e i).2.2) + kb * k * (st.R + st.C + 1)) +
          ((asmR fam kb D h k ω Bpre Brun).runFrom st' ps).2 := rfl
    rw [e1]
    have hs : (∑ i, (e i).2.2) + ∑ i, cpot D st.bud (e i).1 ≤ ∑ i, cpot D st.bud (st.cps i) := by
      rw [← sum_add_distrib]; exact sum_le_sum (fun i _ => (hpot i).2)
    have ih' : ((asmR fam kb D h k ω Bpre Brun).runFrom st' ps).2 ≤
        (∑ i, cpot D st.bud (e i).1) + ps.length * (kb * k * (st.R + st.C + 1)) := ih
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem asmR_run_cost (n1 n2 n3 : ℕ) (M : ℕ → ℕ → Bool) (ps : List Pair) :
    ((asmR fam kb D h k ω Bpre Brun).run n1 n2 n3 M ps).2 ≤
      k * Brun (fam.init n2 n1 M).length n2 n1 + ps.length * (kb * k * (n2 + n1 + 1)) := by
  have hc := asmR_runFrom_cost fam kb D h k ω Bpre Brun ps
    ((asmR fam kb D h k ω Bpre Brun).pre n1 n2 n3 M).1 (by
      intro i
      show _ → _ ≤ _
      intro _; exact Nat.zero_le _)
  refine hc.trans (Nat.add_le_add_right ?_ _)
  refine (sum_le_sum (g := fun _ : Fin k => Brun (fam.init n2 n1 M).length n2 n1)
    (fun i _ => ?_)).trans (le_of_eq (by simp))
  show (match (if (D.build h (ω i) (fam.init n2 n1 M)).2 ≤ Bpre (fam.init n2 n1 M).length then
      some (D.build h (ω i) (fam.init n2 n1 M)).1 else none) with
    | none => 0 | some _ => Brun (fam.init n2 n1 M).length n2 n1 - 0) ≤ _
  split <;> simp

theorem asmR_pre_cost (n1 n2 n3 : ℕ) (M : ℕ → ℕ → Bool) :
    ((asmR fam kb D h k ω Bpre Brun).pre n1 n2 n3 M).2 ≤
      k * Bpre (fam.init n2 n1 M).length +
        kb * k * ((fam.init n2 n1 M).length + n2 + n1 + 1) := by
  show (∑ i, min (D.build h (ω i) (fam.init n2 n1 M)).2 (Bpre (fam.init n2 n1 M).length)) +
    kb * k * ((fam.init n2 n1 M).length + n2 + n1 + 1) ≤ _
  refine Nat.add_le_add_right ?_ _
  refine (sum_le_sum (g := fun _ : Fin k => Bpre (fam.init n2 n1 M).length)
    (fun i _ => min_le_right _ _)).trans (le_of_eq (by simp))

end Run

/-- Scaling `T` and `Kp` by `L ≥ 1` scales `chainBound` by at most `L`. -/
theorem cbR_scale (kb N p r a b T Kp L : ℝ) (hkb : 0 ≤ kb) (hN : 0 ≤ N) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 1 ≤ L) :
    cbR kb N p r a b (L * T) (L * Kp) ≤ L * cbR kb N p r a b T Kp := by
  have e : L * cbR kb N p r a b T Kp - cbR kb N p r a b (L * T) (L * Kp) =
      (L - 1) * cbR kb N p r a b 0 0 := by unfold cbR; ring
  have h0 : 0 ≤ cbR kb N p r a b 0 0 := by unfold cbR; positivity
  nlinarith

/-! ### The constants of a randomised structure -/

theorem ex_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ ex f := by
  unfold ex; exact div_nonneg (sum_nonneg (fun ω _ => hf ω)) (Nat.cast_nonneg _)

theorem rpre_nonneg (D : RRLStruct) {cP KP : ℝ} (h : D.RPreBound cP KP) : 0 ≤ KP := by
  have := h 0 [] le_rfl
  simp only [List.length_nil, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at this
  exact (ex_nonneg _ (fun _ => Nat.cast_nonneg _)).trans this

theorem rpre_max (D : RRLStruct) {cP KP : ℝ} (h : D.RPreBound cP KP) :
    D.RPreBound (max cP 0) KP := by
  intro hh a ha
  have hK := rpre_nonneg D h
  refine (h hh a ha).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg a.length : (0:ℝ) ≤ _)])
    (le_max_left _ _)

theorem ramort_nonneg (D : RRLStruct) {cU a b : ℝ}
    (h : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b)) : 0 ≤ cU := by
  have := h 1 [0] [Op.query 0 0] (by simp) (by simp) (by simp) (by
    intro o ho p y hpy; rw [List.mem_singleton] at ho; subst ho; cases hpy)
  simp only [numAssign, numQuery, List.length_singleton, Nat.cast_one, Real.one_rpow] at this
  norm_num at this
  linarith [ex_nonneg _ (fun ω : D.Coin 1 => (Nat.cast_nonneg
    (((D.inst 1 ω).exec ((D.inst 1 ω).build [0]).1 [Op.query 0 0]).2.2) : (0 : ℝ) ≤ _))]

end RangeLIS.Lower.Rand
