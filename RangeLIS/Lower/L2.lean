import RangeLIS.Lower.BandA
import RangeLIS.Lower.MinB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

/-!
# L2 (`a + 2b ≥ 1`): the reduction through the band gadget and through the min gadget

Formalises `research/2026-11-01-tradeoff/agentA/REPORT.md` §1 "Reduction":

> Set δ = (1 − a − 2b)/4, ρ = b + δ, R = m^ρ and C = ⌊R^γ⌋ = m^{1−2ρ}, with
> γ = (1−2ρ)/ρ > 0. Then N = Θ(m). For each pair (u, v): make at most R assignments to set
> v, then query every j with u_j = 1. The answer is 1 iff some query returns its constant
> + 3. Cost per pair: R·m^a + C·m^b ≤ 2·m^{1−ρ−δ}, polynomially below n1·n2 = m^{1−ρ}.

("its constant + 3" there is `(C−j+1)(3R+4) + 3`, which is `bandK + 2` here.)

Both gadgets are instantiated; either one suffices for L2.
* `bandGadget`, `l2_correct_band`, `l2_cost_le_band`, `band_length` (size `Θ(C·R²)`);
  `l2_transcript_band`, `l2_online_band` (after AGENT_REVIEW6 F2): correctness and cost
  are about the same flat transcript, and the reduction is online.
* `minGadget`, `l2_correct_min`, `l2_cost_le_min`, `min_length_le` (size
  `O(QT·min(Q,T))`; with `Q ≥ T` this is the `a + 2b ≥ 1` shape, with `Q ≤ T` the
  `2a + b ≥ 1` shape of L1).
* `l2_exponents`: with `R = m^ρ`, `C = m^{1−2ρ}`: size exponent `(1−2ρ) + 2ρ = 1`, per-pair
  cost exponents `ρ + a` and `(1−2ρ) + b` at most `(1−ρ) − δ`.

**Not stated** (`lean_gaps`): as for L1 (model of computation, amortisation, randomisation,
preprocessing, HKNS15 Theorem 2.7, OMv, asymptotics). Agent B's own reduction (splitting an
`m × m` OMv matrix into `Q × T` pieces, agentB/REPORT.md §1 "Reduction") is not formalised;
the per-pair transcript is the same. For deterministic structures, with declared costs, see
`l2_reduction` in `InferMain.lean`.
-/

namespace RangeLIS.Lower

/-- The band gadget's data (script's split, `W = 3R+1`). -/
def bandData (R C : ℕ) (M : ℕ → ℕ → Bool) : GadgetData where
  arr := bandArr R C (3 * R + 1) (bandLb C M) (bandRb C M)
  ql := bandQL R C (3 * R + 1) (bandLb C M)
  qr := bandQR R C (3 * R + 1) (bandLb C M) (bandRb C M)
  K := bandK R C
  tpos := bandTPos R C (3 * R + 1) (bandLb C M)
  tval := bandTVal C (3 * R + 1)

/-- The band gadget is a gadget for `M` (needs `0 < R`). -/
def bandGadget (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 0 < R) : Gadget C R M where
  toGadgetData := bandData R C M
  formula := fun v j hj =>
    band_formula R C (3 * R + 1) M _ _ (bandSplit_script R C M) v hR (le_refl _) j hj
  toggle := fun v i b hi => band_toggle R C (3 * R + 1) _ _ v i b hi
  tpos_lt := fun v i hi => band_tpos_lt R C (3 * R + 1) _ _ v i hi
  ext := fun v v' h => band_ext R C (3 * R + 1) _ _ v v' h

/-- The min gadget's data (`S = 3·min(Q,T)+1`; `Q` rows = queries, `T` columns = toggles). -/
def minData (Q T : ℕ) (M : ℕ → ℕ → Bool) : GadgetData where
  arr := minArr Q T (3 * min Q T + 1) M
  ql := minQL Q T (3 * min Q T + 1) M
  qr := minQR Q T (3 * min Q T + 1) M
  K := minK Q T
  tpos := minTPos Q T (3 * min Q T + 1) M
  tval := minTVal Q (3 * min Q T + 1)

/-- The min gadget is a gadget for `M` (needs `0 < T`). -/
def minGadget (Q T : ℕ) (M : ℕ → ℕ → Bool) (hT : 0 < T) : Gadget Q T M where
  toGadgetData := minData Q T M
  formula := fun v j hj => min_formula Q T (3 * min Q T + 1) M v hT (le_refl _) j hj
  toggle := fun v i b hi => min_toggle Q T (3 * min Q T + 1) M v i b hi
  tpos_lt := fun v i hi => min_tpos_lt Q T (3 * min Q T + 1) M v i hi
  ext := fun v v' h => min_ext Q T (3 * min Q T + 1) M v v' h

/-- **L2, correctness of the reduction, band gadget.** -/
theorem l2_correct_band (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 0 < R) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvRun C R (bandData R C M) ((bandData R C M).arr v₀) v₀ ps =
      ps.map (fun p => uMv C R M p.1 p.2) :=
  oumv_correct (bandGadget R C M hR) v₀ ps

/-- **L2, correctness of the reduction, min gadget.** -/
theorem l2_correct_min (Q T : ℕ) (M : ℕ → ℕ → Bool) (hT : 0 < T) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvRun Q T (minData Q T M) ((minData Q T M).arr v₀) v₀ ps =
      ps.map (fun p => uMv Q T M p.1 p.2) :=
  oumv_correct (minGadget Q T M hT) v₀ ps

/-- **L2, accounting, band gadget**: at most `n₃ · (R·U + C·Q)`. -/
theorem l2_cost_le_band (R C : ℕ) (M : ℕ → ℕ → Bool) (U Q : ℕ) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    opsCost U Q (oumvOps C R (bandData R C M) v₀ ps) ≤ ps.length * (R * U + C * Q) :=
  oumv_cost_le C R (bandData R C M) U Q v₀ ps

/-- **L2, accounting, min gadget**: at most `n₃ · (T·U + Q·Qc)` (`Qc` = cost of a query). -/
theorem l2_cost_le_min (Q T : ℕ) (M : ℕ → ℕ → Bool) (U Qc : ℕ) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    opsCost U Qc (oumvOps Q T (minData Q T M) v₀ ps) ≤ ps.length * (T * U + Q * Qc) :=
  oumv_cost_le Q T (minData Q T M) U Qc v₀ ps

/-- **L2, one transcript, band gadget** (AGENT_REVIEW6 F2): for the flat transcript of the
reduction on the band array, run against the specification: its answers are the per-round
answers; decoding round `t` from them gives `u_tᵀ M v_t`; and it costs at most
`n₃ · (R·U + C·Q)`. -/
theorem l2_transcript_band (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 0 < R) (U Q : ℕ)
    (v₀ : ℕ → Bool) (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    (runOps ((bandData R C M).arr v₀) (oumvOps C R (bandData R C M) v₀ ps)).2 =
        (roundAnswers C R (bandData R C M) ((bandData R C M).arr v₀) v₀ ps).flatten ∧
      List.zipWith (fun p ans => decode C (bandData R C M) p.1 ans) ps
          (roundAnswers C R (bandData R C M) ((bandData R C M).arr v₀) v₀ ps) =
        ps.map (fun p => uMv C R M p.1 p.2) ∧
      opsCost U Q (oumvOps C R (bandData R C M) v₀ ps) ≤ ps.length * (R * U + C * Q) :=
  oumv_transcript (bandGadget R C M hR) U Q v₀ ps

/-- **L2, online, band gadget**: the operations issued and the bits output for the first
pairs do not depend on the later pairs. -/
theorem l2_online_band (R C : ℕ) (M : ℕ → ℕ → Bool) (a : Arr) (v₀ : ℕ → Bool)
    (ps qs : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvOps C R (bandData R C M) v₀ ps <+: oumvOps C R (bandData R C M) v₀ (ps ++ qs) ∧
      (oumvRun C R (bandData R C M) a v₀ (ps ++ qs)).take ps.length =
        oumvRun C R (bandData R C M) a v₀ ps :=
  ⟨oumvOps_prefix C R _ v₀ ps qs, oumvRun_prefix C R _ a v₀ ps qs⟩

/-- **L2, size, band gadget**: `N ≤ C·R·(3R+4) + 3R`. (No hypothesis on `C`: for `C = 0`
the array is the `2R` centre cells. The exact `band_length` needs `0 < C`.) -/
theorem l2_size_band (R C : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) :
    (bandArr R C (3 * R + 1) (bandLb C M) (bandRb C M) v).length ≤
      C * R * (3 * R + 4) + 3 * R := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp only [bandArr, bandVals, bandLeft, List.length_map, List.length_append,
      Band.length_bandMid, List.range_zero, List.reverse_nil, List.flatMap_nil,
      List.length_nil]
    omega
  rw [band_length R C (3 * R + 1) M _ _ (bandSplit_script R C M) v hC]
  have := sum_map_le_const (List.range R) (fun i => (M 0 i).toNat) 1 (fun i => toNat_le_one _)
  simp only [List.length_range, Nat.mul_one] at this
  omega

/-- **L2, exponent bookkeeping** (agentA/REPORT.md §1 "Reduction"; orchestrator/VERIFY.md §2). -/
theorem l2_exponents (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + 2 * b < 1) :
    let δ := (1 - a - 2 * b) / 4
    let ρ := b + δ
    0 < δ ∧ 0 < ρ ∧ 0 < 1 - 2 * ρ ∧ (1 - 2 * ρ) + 2 * ρ = 1 ∧
      ρ + a ≤ (1 - ρ) - δ ∧ (1 - 2 * ρ) + b ≤ (1 - ρ) - δ := by
  intro δ ρ
  simp only [δ, ρ]
  refine ⟨by linarith, by linarith, by linarith, by ring, by linarith, by linarith⟩

end RangeLIS.Lower
