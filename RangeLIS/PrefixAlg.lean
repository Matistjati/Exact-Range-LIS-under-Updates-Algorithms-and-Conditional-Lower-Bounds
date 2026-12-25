import RangeLIS.CostModel
import RangeLIS.Link

/-!
# A dynamic prefix-LIS structure whose every operation is counted

The interface between the pivots of R2 (`PivotAlg*.lean`) and the √N structure (`SqrtAlg*.lean`). Definitions only.
`PrefixAlg` is `OneSided` (`TradeoffSided.lean`) with steps: preprocessing, one assignment and one prefix query are
computations in the shared cost model (`CostModel.lean`, `results/COST_MODEL.md`).
-/

namespace RangeLIS

/-- A dynamic prefix-LIS structure with counted operations. -/
structure PrefixAlg where
  /-- the stored state -/
  St : Type
  /-- preprocessing of an array (absent cells allowed) -/
  build : Arr → Steps St
  /-- the assignment `A[x] := v` (`v = none` empties the cell; no effect outside the array) -/
  assign : St → ℕ → Option ℤ → Steps St
  /-- the length of a longest strictly increasing subsequence of the cells `0, …, r` -/
  ask : St → ℕ → Steps ℕ

namespace PrefixAlg

/-- The structure without its steps. -/
def toOneSided (P : PrefixAlg) : OneSided where
  St := P.St
  init := fun a => (P.build a).val
  upd := fun s x v => (P.assign s x v).val
  ans := fun s r => (P.ask s r).val

/-- The state after preprocessing `a₀` and the assignments `ops`. -/
def run (P : PrefixAlg) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : P.St := P.toOneSided.run a₀ ops

/-- Worst-case bounds for arrays of `n` cells: `cb` steps for preprocessing, and in every state reached by
assignments `ca` steps for one more assignment and `cq` for one query. -/
structure Bounds (P : PrefixAlg) (n cb ca cq : ℕ) : Prop where
  build_le : ∀ a₀ : Arr, a₀.length = n → (P.build a₀).cost ≤ cb
  assign_le : ∀ a₀ : Arr, a₀.length = n → ∀ ops x v, (P.assign (P.run a₀ ops) x v).cost ≤ ca
  ask_le : ∀ a₀ : Arr, a₀.length = n → ∀ ops r, (P.ask (P.run a₀ ops) r).cost ≤ cq

end PrefixAlg

end RangeLIS
