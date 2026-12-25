import RangeLIS.BlockCapCost
import RangeLIS.BlockCapTree

/-!
# The static-block capped structure: exact answers, and its running time in counted steps

Definitions: `RangeLIS/BlockCapDefs.lean`. Unit of cost: `RangeLIS/CostModel.lean`. For every block length
`B ≥ 1`, every cap `τ`, every initial array of `n` cells and every sequence of assignments:
* `blockCap_exact`: every query (any `l`, `r`) answers `min(LIS(A[l..r]), τ)`;
* `blockCap_build_cost`, `blockCap_assign_cost`, `blockCap_query_cost`: preprocessing, one assignment and one
  query, all in the worst case.

Proofs: `BlockCapTree.lean` (correctness, from `BlockCapInv`, `BlockCapFold`, `BlockCapValGrid`,
`BlockCapValPiece`) and `BlockCapCost.lean` (from `BlockCapCostFold`, `BlockCapCostTree`).
-/

namespace RangeLIS

theorem blockCap_exact {B : ℕ} (hB : 1 ≤ B) (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (l r : ℕ) :
    (bcQuery τ (blockCap B a₀ ops) l r).val = min (rangeLis (opsApply a₀ ops) l r) τ :=
  blockCap_exact' hB τ a₀ ops l r

theorem blockCap_build_cost {B : ℕ} (hB : 1 ≤ B) (a₀ : Arr) :
    (bcBuild B a₀).cost ≤ 280 * (a₀.length + 1) * (Nat.log 2 B + 1) ^ 3 :=
  blockCap_build_cost' hB a₀

theorem blockCap_assign_cost {B : ℕ} (hB : 1 ≤ B) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (x : ℕ) (v : Option ℤ) :
    (bcAssign (blockCap B a₀ ops) x v).cost ≤ 279 * B * (Nat.log 2 B + 1) ^ 3 :=
  blockCap_assign_cost' hB a₀ ops x v

theorem blockCap_query_cost {B : ℕ} (hB : 1 ≤ B) (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (l r : ℕ) :
    (bcQuery τ (blockCap B a₀ ops) l r).cost ≤
      160 * (a₀.length / B + Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) *
        (Nat.log 2 B + 1) ^ 3 :=
  blockCap_query_cost' hB τ a₀ ops l r

end RangeLIS
