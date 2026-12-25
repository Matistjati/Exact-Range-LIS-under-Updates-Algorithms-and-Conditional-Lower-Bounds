import RangeLIS.Lower.Chain
import RangeLIS.Lower.L2

/-!
# An earlier version of `thm:lower` (final version: `RangeLIS/LowerFinal/`): structures for values in `{1, …, 2N}` (definitions)

Trusted surface (added 2026-12-25, agent `lowersmall`). The paper (`publication/paper/sections/intro.tex`,
`thm:lower`; proof in `sections/lower.tex`) assumes a deterministic range-LIS structure that is correct and fast
**only on arrays of length `N` with values in `{1, …, 2N}`**, and proves both inequalities with **one gadget, the min
gadget** (`lower:gadget`; `minData` in `RangeLIS/Lower/L2.lean`). `RangeLIS.Headline.L1`/`L2` assume a structure for
arbitrary integers (`RLStruct.Correct`, `PreBound`, `AmortBound` in `RangeLIS/Lower/InferDefs.lean`) and use two other
gadgets. This file states the paper's hypotheses and the paper's algorithm.

## The restricted hypotheses (read these)

* `SmallVal N y`: `1 ≤ y ≤ 2N`. `SmallArr a`: every entry of `a` is `SmallVal |a|`.
* `SmallOps N ops`: every assignment `A[p] := y` of `ops` has `p < N` and `SmallVal N y` (queries are unrestricted, as
  in `ValidOps`: deviation 2 of `InferDefs.lean` carries over).
* `CorrectSmall`, `PreBoundSmall`, `AmortBoundSmall`: `Correct`, `PreBound`, `AmortBound` with the quantifiers over
  arrays and sequences restricted to `SmallArr` and `SmallOps`. Nothing is asked of the structure on other inputs.
  Each is implied by the unrestricted one (`Main.lean`: `correctSmall_of_correct`, …), and they are strictly weaker
  (`Main.lean`: `smallOnly`, correct on small inputs, wrong on `[5]`).

## The algorithm (`asmS`, `lower:reduction` with "Small values")

`asmS fam kb D` is `asm fam kb D` of `InferDefs.lean` with every value replaced by its rank:
* `famVals fam R C M`: the values that can occur, the initial array (vector `0`) followed by the `R` active toggle
  values `tval i true`. (Inactive toggle values are cells of the initial array, since the vector starts at `0`.)
* `rk V y = #{x ∈ V distinct : x < y} + 1`: the rank of `y` among the distinct values of `V`.
* `pre` builds `D` on the initial array mapped through `rk V`; `step` issues the round transcript `roundOps` with every
  assigned value mapped through `rk V` (`mapOp`), and decodes the answers unchanged.

**Charges.** As `asm` (`kb·(N + R + C + 1)` in `pre`, `kb·(R + C + 1)` per step), plus `kb·(|V| + 1)²` in `pre` for the
ranks (`|V| = N + R`; comparing every value with every value) and for storing the rank of each active toggle value in a
table. As in `asm`, the Lean `step` recomputes `rk V` and the gadget data from `(R, C, M)`; the charge is that of an
implementation that reads the stored tables (one lookup per assignment, paid by the per-coordinate charge).

**The min gadget** (`minFam`): `R` toggles, `C` queries, `minData C R M` (rows of `M` are queries), with
`S = 3·min(C, R) + 1`, as `minGadget`. `minGamma a b` is `l1Gamma a b` when `2a + b < 1` and `l2Gamma a b` otherwise
(the two cases of the paper's `lower:params`; `γ = α/β` in both).
-/

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### Small values -/

/-- `y ∈ {1, …, 2N}`. -/
def SmallVal (N : ℕ) (y : ℤ) : Prop := 1 ≤ y ∧ y ≤ 2 * (N : ℤ)

/-- Every entry of `a` is in `{1, …, 2|a|}`. -/
def SmallArr (a : List ℤ) : Prop := ∀ y ∈ a, SmallVal a.length y

/-- Every assignment of the sequence is inside an array of length `N` and assigns a value in `{1, …, 2N}`. -/
def SmallOps (N : ℕ) (ops : List Op) : Prop :=
  ∀ o ∈ ops, ∀ p y, o = Op.assign p y → p < N ∧ SmallVal N y

/-- Correct on arrays with values in `{1, …, 2N}` and sequences that keep them there. -/
def _root_.RangeLIS.Lower.Infer.RLStruct.CorrectSmall (D : RLStruct) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), SmallArr a → SmallOps a.length ops →
    (D.exec (D.build a).1 ops).2.1 = (runOps (a.map some) ops).2

/-- Polynomial preprocessing on arrays with values in `{1, …, 2N}`. -/
def _root_.RangeLIS.Lower.Infer.RLStruct.PreBoundSmall (D : RLStruct) (cP KP : ℝ) : Prop :=
  ∀ a : List ℤ, SmallArr a → ((D.build a).2 : ℝ) ≤ KP * ((a.length : ℝ) + 1) ^ cP

/-- The amortised bound of `AmortBound`, on arrays with values in `{1, …, 2N}` and sequences that keep them there. -/
def _root_.RangeLIS.Lower.Infer.RLStruct.AmortBoundSmall (D : RLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), a ≠ [] → SmallArr a → SmallOps a.length ops →
    ((D.exec (D.build a).1 ops).2.2 : ℝ) ≤
      ((a.length : ℝ) + numAssign ops) * U a.length + ((a.length : ℝ) + numQuery ops) * Q a.length

/-! ### Ranks -/

/-- Map the value of an assignment. -/
def mapOp (f : ℤ → ℤ) : Op → Op
  | Op.assign p y => Op.assign p (f y)
  | Op.query l r => Op.query l r

/-- The rank of `y` among the distinct values of `V`: `#{x ∈ V : x < y} + 1`, duplicates counted once. -/
def rk (V : List ℤ) (y : ℤ) : ℤ := ((V.toFinset.filter (· < y)).card : ℤ) + 1

/-- The values that can occur: the initial array, then the `R` active toggle values. -/
def famVals (fam : GFam) (R C : ℕ) (M : ℕ → ℕ → Bool) : List ℤ :=
  fam.init R C M ++ (List.range R).map (fun i => (fam.data R C M).tval i true)

/-- The γ-OuMv algorithm assembled from `D` and `fam` with values replaced by their ranks
(`R = n2` toggles, `C = n1` queries). -/
def asmS (fam : GFam) (kb : ℕ) (D : RLStruct) : OuMvAlg where
  State := D.State × ℕ × ℕ × (ℕ → ℕ → Bool) × (ℕ → Bool)
  pre n1 n2 _ M :=
    let arr := fam.init n2 n1 M
    let V := famVals fam n2 n1 M
    let b := D.build (arr.map (rk V))
    ((b.1, n2, n1, M, fun _ => false),
      b.2 + kb * (arr.length + n2 + n1 + 1) + kb * (V.length + 1) ^ 2)
  step st u v :=
    let s := st.1
    let R := st.2.1
    let C := st.2.2.1
    let M := st.2.2.2.1
    let vOld := st.2.2.2.2
    let G := fam.data R C M
    let V := famVals fam R C M
    let e := D.exec s ((roundOps C R G vOld u v).map (mapOp (rk V)))
    ((decode C G u e.2.1, (e.1, R, C, M, v)), e.2.2 + kb * (R + C + 1))

/-! ### The min gadget -/

/-- The min gadget as a family: `R` toggles, `C` queries, `S = 3·min(C,R)+1` (`minGadget C R M`). -/
def minFam : GFam :=
  ⟨fun R C M => minData C R M, fun R C M => minVals C R (3 * min C R + 1) M (fun _ => false)⟩

/-- The paper's algorithm: the min gadget, values replaced by ranks. -/
abbrev asmMin (kb : ℕ) (D : RLStruct) : OuMvAlg := asmS minFam kb D

/-- `γ = α/β` of the paper's `lower:params`: `l1Gamma` if `2a + b < 1`, else `l2Gamma`. -/
noncomputable def minGamma (a b : ℝ) : ℝ :=
  if 2 * a + b < 1 then l1Gamma a b else l2Gamma a b

end RangeLIS.Lower.Small
