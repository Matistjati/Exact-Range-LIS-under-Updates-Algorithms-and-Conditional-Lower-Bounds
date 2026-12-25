import RangeLIS.LowerSmall.Main
import RangeLIS.LowerRand.Main

/-!
# `thm:lower` and `thm:lower-rand` as stated: definitions (deterministic part)

Trusted surface (agent `lowerfinal`, 2026-12-25). Paper: `publication/paper/sections/intro.tex`
(`thm:lower`, `thm:lower-rand`, the definition of amortised time before them) and
`sections/lower.tex`. Previous versions: `RangeLIS/LowerSmall/` (small values, min gadget; queries
unrestricted, real block-size parameters), `RangeLIS/LowerRand/` (randomised; arbitrary integers).

## Hypotheses on the structure (read these)

* `QueryIn N ops`: every query `LIS(A[l..r])` of `ops` has `l ≤ r < N` (0-based, both ends
  inclusive). `FinOps N ops`: `SmallOps N ops` (assignments `A[p] := y` with `p < N`,
  `1 ≤ y ≤ 2N`) and `QueryIn N ops`.
* `CorrectF`, `PreBoundF`, `AmortBoundF`: correctness, preprocessing `≤ KP·N^cP`, and the amortised
  bound `(N + t_u)·U(N) + (N + t_q)·Q(N)`, all **only for non-empty arrays with values in
  `{1, …, 2N}` and sequences with `FinOps`**. Nothing is asked on other inputs.

## The algorithm, with rational parameters and computable block sizes

* `iroot q m`: the largest `k ≤ m` with `k^q ≤ m` (`Nat.findGreatest`), i.e. `⌊m^{1/q}⌋` for
  `q ≥ 1` (`Roots.lean`).
* `k2Q θ n = max 1 (iroot (den θ) (n^(num θ)))` and `k1Q γ k = iroot (den γ) (k^(num γ))`: for
  `θ, γ > 0` these are `max 1 ⌊n^θ⌋` and `⌊k^γ⌋` (`k2Q_eq`, `k1Q_eq`), the block sizes of
  `omvChain` (`ChainDefs.lean`).
* `chainQ kc γ θ A`: HKNS15's chain (`chainAlg`) with these block sizes. With the paper's
  algorithm `asmMin kb D` (`LowerSmall/Defs.lean`: min gadget, values replaced by ranks) it is a
  computable definition for every computable `D` and every rational `γ`, `θ`.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

/-! ### Restricted inputs -/

/-- Every query `LIS(A[l..r])` of the sequence has `l ≤ r < N`. -/
def QueryIn (N : ℕ) (ops : List Op) : Prop :=
  ∀ o ∈ ops, ∀ l r, o = Op.query l r → l ≤ r ∧ r < N

/-- Assignments inside the array with values in `{1, …, 2N}`; queries with `l ≤ r < N`. -/
def FinOps (N : ℕ) (ops : List Op) : Prop := SmallOps N ops ∧ QueryIn N ops

/-- Correct on non-empty arrays with values in `{1, …, 2N}` and sequences with `FinOps`. -/
def _root_.RangeLIS.Lower.Infer.RLStruct.CorrectF (D : RLStruct) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), a ≠ [] → SmallArr a → FinOps a.length ops →
    (D.exec (D.build a).1 ops).2.1 = (runOps (a.map some) ops).2

/-- Preprocessing at most `KP·N^cP` on non-empty arrays with values in `{1, …, 2N}`. -/
def _root_.RangeLIS.Lower.Infer.RLStruct.PreBoundF (D : RLStruct) (cP KP : ℝ) : Prop :=
  ∀ a : List ℤ, a ≠ [] → SmallArr a → ((D.build a).2 : ℝ) ≤ KP * (a.length : ℝ) ^ cP

/-- The amortised bound on non-empty arrays with values in `{1, …, 2N}` and sequences with
`FinOps`. -/
def _root_.RangeLIS.Lower.Infer.RLStruct.AmortBoundF (D : RLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), a ≠ [] → SmallArr a → FinOps a.length ops →
    ((D.exec (D.build a).1 ops).2.2 : ℝ) ≤
      ((a.length : ℝ) + numAssign ops) * U a.length + ((a.length : ℝ) + numQuery ops) * Q a.length

/-! ### Computable block sizes -/

/-- The largest `k ≤ m` with `k^q ≤ m`. -/
def iroot (q m : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ q ≤ m) m

/-- `max 1 ⌊n^θ⌋` for `θ > 0`. -/
def k2Q (θ : ℚ) (n : ℕ) : ℕ := max 1 (iroot θ.den (n ^ θ.num.toNat))

/-- `⌊k^γ⌋` for `γ > 0`. -/
def k1Q (γ : ℚ) (k : ℕ) : ℕ := iroot γ.den (k ^ γ.num.toNat)

/-- HKNS15's chain with rational parameters and computable block sizes. -/
def chainQ (kc : ℕ) (γ θ : ℚ) (A : OuMvAlg) : OMvAlg :=
  chainAlg kc (fun n => k1Q γ (k2Q θ n)) (k2Q θ) A

end RangeLIS.Lower.Final
