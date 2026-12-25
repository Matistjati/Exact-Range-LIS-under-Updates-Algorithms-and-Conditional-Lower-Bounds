import RangeLIS.Lower.GJ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

/-!
# L1 (`2a + b ≥ 1`): the reduction through the rectangular GJ embedding

Formalises `research/2026-11-01-tradeoff/REPORT.md` §2 "Theorem ... Proof":

> Let δ = (1−2a−b)/4, α = a+δ, β = 1−2α. Set C = m^α and R = m^β, so N = Θ(m) and γ = α/β.
> Solve γ-OuMv on M = A (C×R). For each pair (u, v): assign the b_i to match v (at most R
> updates), query every j with u_j = 1 (at most C queries), and answer 1 iff some query
> reached K(j)+2. Per pair this costs O(m^{β+a} + m^{α+b}) = O(m^{α+β−δ}) ...

What is stated:
* `gjGadget`: the embedding is a `Gadget` (formula, one assignment per coordinate).
* `l1_correct`: the transcript of the reduction, answered by the specification, outputs
  `uᵀAv` for every pair (online).
* `l1_cost_le`: at most `R` assignments and `C` queries per pair.
* `l1_transcript`, `l1_online` (after AGENT_REVIEW6 F2): correctness and cost are about
  the same flat transcript, and the reduction is online.
* `l1_size`: the array has `N ≤ 2C + 2R + 4.5·RC(C+1) + RC` cells, i.e. `Θ(RC²)`.
* `l1_exponents`: the exponent bookkeeping, as linear arithmetic over ℚ: with `C = m^α`,
  `R = m^β`, the size exponent `β + 2α` is 1, and both per-pair cost exponents `β + a`
  (assignments) and `α + b` (queries) are at most `α + β − δ`, the exponent of `n₁n₂ = RC`
  minus `δ > 0`.

**Not stated** (`lean_gaps`): the inference from these to "`2a + b ≥ 1` under OMv". It needs
a model of computation, amortisation over the `n₃` rounds, randomisation with error 1/3,
polynomial preprocessing, HKNS15 Theorem 2.7 (γ-OuMv) and the OMv conjecture; and the
asymptotics that turn the exact size into `N = Θ(m)` and `m^x` into integers. For deterministic
structures, with declared costs, see `l1_reduction` in `InferMain.lean`.
-/

namespace RangeLIS.Lower

/-- The rectangular GJ embedding as a gadget for `A` (`C` rows = queries, `R` columns =
vector entries), with cell width `W = 3C+3`. -/
def gjData (R C : ℕ) (A : ℕ → ℕ → Bool) : GadgetData where
  arr := gjArr R C (3 * C + 3) A
  ql := gjQL R C (3 * C + 3) A
  qr := gjQR R C (3 * C + 3) A
  K := gjK R C
  tpos := gjBPos R C (3 * C + 3) A
  tval := gjBVal R C (3 * C + 3)

/-- The embedding is a gadget (needs `0 < R`). -/
def gjGadget (R C : ℕ) (A : ℕ → ℕ → Bool) (hR : 0 < R) : Gadget C R A where
  toGadgetData := gjData R C A
  formula := fun v j hj => gj_embedding R C (3 * C + 3) A v hR (by omega) j hj
  toggle := fun v i b hi => gj_toggle R C (3 * C + 3) A v i b hi
  tpos_lt := fun v i hi => gj_tpos_lt R C (3 * C + 3) A v i hi
  ext := fun v v' h => gj_ext R C (3 * C + 3) A v v' h

/-- **L1, correctness of the reduction**: on the GJ array of `A`, the reduction answers
`uᵀAv` for every pair, in order. -/
theorem l1_correct (R C : ℕ) (A : ℕ → ℕ → Bool) (hR : 0 < R) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvRun C R (gjData R C A) (gjArr R C (3 * C + 3) A v₀) v₀ ps =
      ps.map (fun p => uMv C R A p.1 p.2) :=
  oumv_correct (gjGadget R C A hR) v₀ ps

/-- **L1, accounting**: with assignments of cost `U` and queries of cost `Q`, the `n₃` pairs
cost at most `n₃ · (R·U + C·Q)`. -/
theorem l1_cost_le (R C : ℕ) (A : ℕ → ℕ → Bool) (U Q : ℕ) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    opsCost U Q (oumvOps C R (gjData R C A) v₀ ps) ≤ ps.length * (R * U + C * Q) :=
  oumv_cost_le C R (gjData R C A) U Q v₀ ps

/-- **L1, one transcript** (AGENT_REVIEW6 F2): for the flat transcript of the reduction on
the GJ array, run against the specification: its answers are the per-round answers; decoding
round `t` from them gives `u_tᵀ A v_t`; and it costs at most `n₃ · (R·U + C·Q)`. -/
theorem l1_transcript (R C : ℕ) (A : ℕ → ℕ → Bool) (hR : 0 < R) (U Q : ℕ) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    (runOps (gjArr R C (3 * C + 3) A v₀) (oumvOps C R (gjData R C A) v₀ ps)).2 =
        (roundAnswers C R (gjData R C A) (gjArr R C (3 * C + 3) A v₀) v₀ ps).flatten ∧
      List.zipWith (fun p ans => decode C (gjData R C A) p.1 ans) ps
          (roundAnswers C R (gjData R C A) (gjArr R C (3 * C + 3) A v₀) v₀ ps) =
        ps.map (fun p => uMv C R A p.1 p.2) ∧
      opsCost U Q (oumvOps C R (gjData R C A) v₀ ps) ≤ ps.length * (R * U + C * Q) :=
  oumv_transcript (gjGadget R C A hR) U Q v₀ ps

/-- **L1, online**: the operations issued and the bits output for the first pairs do not
depend on the later pairs. -/
theorem l1_online (R C : ℕ) (A : ℕ → ℕ → Bool) (a : Arr) (v₀ : ℕ → Bool)
    (ps qs : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvOps C R (gjData R C A) v₀ ps <+: oumvOps C R (gjData R C A) v₀ (ps ++ qs) ∧
      (oumvRun C R (gjData R C A) a v₀ (ps ++ qs)).take ps.length =
        oumvRun C R (gjData R C A) a v₀ ps :=
  ⟨oumvOps_prefix C R _ v₀ ps qs, oumvRun_prefix C R _ a v₀ ps qs⟩

/-- **L1, size**: `2N ≤ 4C + 4R + 9·RC(C+1) + 2·RC`. -/
theorem l1_size (R C : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) :
    2 * (gjArr R C (3 * C + 3) A v).length ≤
      4 * C + 4 * R + 9 * (R * (C * (C + 1))) + 2 * (R * C) := by
  have h := gj_length R C (3 * C + 3) A v
  have h' := ones_le R C A
  omega

/-- **L1, exponent bookkeeping** (REPORT.md §2, first lines of the proof). -/
theorem l1_exponents (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 2 * a + b < 1) :
    let δ := (1 - 2 * a - b) / 4
    let α := a + δ
    let β := 1 - 2 * α
    0 < δ ∧ 0 < α ∧ 0 < β ∧ β + 2 * α = 1 ∧ β + a ≤ α + β - δ ∧ α + b ≤ α + β - δ := by
  intro δ α β
  simp only [δ, α, β]
  refine ⟨by linarith, by linarith, by linarith, by ring, by linarith, by linarith⟩

end RangeLIS.Lower
