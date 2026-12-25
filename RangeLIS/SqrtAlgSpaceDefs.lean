import RangeLIS.SqrtAlgDefs

/-!
# The number of memory cells of a state of the √N structure (definitions only)

Trusted surface. `cells S` counts everything that a state stores: one cell for every array entry, tree node, empty tree
and leaf. A cell holds at most seven numbers or references. Trees of different blocks may share nodes in memory, because
`insertS` and `eraseS` copy one path only; here every tree is counted in full, so `cells S` is at least the number of cells
that can be reached from `S`. By reading: what cannot be reached is freed (`results/COST_MODEL.md`), and an operation adds,
while it runs, at most a constant number of cells for each of its steps.
-/

namespace RangeLIS

/-- Wavelet trees: a node has its counts. -/
def WavTree.cells : WavTree → ℕ
  | .nil => 1
  | .leaf _ => 1
  | .node _ low l r => 1 + low.size + l.cells + r.cells

/-- The node of a block: its keys and its wavelet tree. -/
def WinNode.cells (nd : WinNode) : ℕ := 1 + nd.keys.size + nd.idx.tree.cells

namespace SqrtAlg

/-- Search trees. -/
def cellsO : Ordnode ℤ → ℕ
  | .nil => 1
  | .node _ l _ r => 1 + cellsO l + cellsO r

/-- Probe trees. -/
def QTree.cells : QTree → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ _ l r => 1 + l.cells + r.cells

/-- An optional part. -/
def cellsOpt {α : Type} (f : α → ℕ) : Option α → ℕ
  | none => 1
  | some x => 1 + f x

/-- Everything that the state `S` stores. -/
def SqState.cells (S : SqState) : ℕ :=
  1 + S.arr.size + (S.idx.toList.map (cellsOpt WinNode.cells)).sum + (S.trees.toList.map (cellsOpt QTree.cells)).sum +
    (S.vers.toList.map fun t => 1 + cellsO t).sum + cellsO S.wk + (S.bt.toList.map fun t => 1 + cellsO t).sum

end SqrtAlg

end RangeLIS
