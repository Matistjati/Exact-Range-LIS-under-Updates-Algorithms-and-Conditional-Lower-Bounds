import RangeLIS.Renew
import RangeLIS.SqrtIndelDefs

/-!
# The nodes that are created for the trees of tails (definitions only)

Trusted surface. The structures of Theorems A and B keep a search tree with the tails after every block. These trees are
changed by copying paths, so they share nodes, and a value in Lean does not show which. Here the nodes are counted when they
are **created**: `Tally α` is a value with its steps and with a number `made`, and the operations of `SqrtAlgDefs.lean` are
written once more in this monad, line by line. `Tally.forget` drops `made`; `RangeLIS/NlognA.lean` proves that it gives back
the original operations, with the same value and the same steps (`assignT_forget`, `initT_forget`).

**What `made` is.** There are two ways to call an operation of the original structure.
* `trees m`: `m` works on trees of tails. `made` grows by four times the steps of `m`. No step of `insertS`, `eraseS` and what
  they call applies the constructor `Ordnode.node` more than four times (`balanceL` and `balanceR` at most three times,
  `glueS` once more); that the results can be put together from old subtrees with so many new nodes is proved in
  `RangeLIS/NlognNodes.lean`. Steps that only read are charged as well.
* `plain m`: `m` creates no node of a tree of tails. It is used for reading, for the arrays, and for the other parts (`mkWin`,
  `buildTreeS`, `addRecsS`, and `insertS`, `eraseS` on the tree `wk`). These parts are not shared: a new version replaces the old one.
  They are counted exactly, in every state, by `SqState.own`.

`made` counts all nodes, also those of the trees that a phase makes only to compare them (`replayS`), and nothing is ever
subtracted between two rebuilds. So it does not matter which nodes are still in use or shared.

**Memory** is `own` plus the nodes created since the last rebuild, the rebuild included (`memoryA`).
**By reading:** a rebuild takes only the array, so its trees share nothing with the old ones, which are freed as a
whole; what is replaced in the parts that are not shared is freed at once; what a query makes is freed when it ends.
-/

namespace RangeLIS

open Steps

/-- A value, the number of steps, and the number of nodes created for trees of tails. -/
structure Tally (α : Type) extends Steps α where
  made : ℕ

namespace Tally

variable {α β : Type}

instance : Monad Tally where
  pure a := { toSteps := pure a, made := 0 }
  bind m f := { toSteps := m.toSteps >>= fun a => (f a).toSteps, made := m.made + (f m.val).made }

/-- A computation that creates no node of a tree of tails. -/
def plain (m : Steps α) : Tally α := { toSteps := m, made := 0 }

/-- A computation on trees of tails: four nodes for every step. -/
def trees (m : Steps α) : Tally α := { toSteps := m, made := 4 * m.cost }

/-- Without the count of nodes. -/
def forget (m : Tally α) : Steps α := m.toSteps

end Tally

open Tally

namespace SqrtAlg

/-! ### Assignments, as in `SqrtAlgDefs.lean` -/

/-- `phaseS` -/
def phaseT (S : SqState) (x : ℕ) (new : Option ℤ) : Tally SqState := do
  plain tick
  let k := x / S.b
  let T := S.vers.getD k .nil
  let old ← plain (cellVals S.arr (k * S.b) S.b)
  let arr ← plain (writeA S.arr x new)
  let cur ← plain (cellVals arr (k * S.b) S.b)
  let ro ← trees (replayS old T [])
  let rn ← trees (replayS cur T ro.2)
  let del := new.isNone
  let α ← plain (minDiffS (if del then ro.1 else rn.1) (if del then rn.1 else ro.1) rn.2)
  let β ← plain (minDiffS (if del then rn.1 else ro.1) (if del then ro.1 else rn.1) rn.2)
  let recs ← plain (waveS ⟨S.b, arr, S.idx, S.trees, S.vers, S.wk, S.bt⟩ del (k + 1) α β)
  let nd ← plain (mkWin arr (k * S.b) S.b)
  let idx ← plain (writeA S.idx (k + 1) (some nd))
  let qs ← plain (addRecsS idx S.bt del recs S.trees)
  let vers ← trees (changesS del recs S.vers)
  let nb ← plain (buildTreeS (some nd) cur (vers.getD k .nil))
  let qs' ← plain (writeA qs (k + 1) nb.1)
  let bt ← plain (writeA S.bt (k + 1) nb.2)
  return ⟨S.b, arr, idx, qs', vers, S.wk, bt⟩

/-- `assignS` -/
def assignT (S : SqState) (x : ℕ) (y : Option ℤ) : Tally SqState := do
  plain tick
  if x < S.arr.size then
    let n : ℤ := S.arr.size
    let old := S.arr.getD x none
    let wk ← match y with
      | some w => plain (insertS (w * n + x) S.wk)
      | none => pure S.wk
    let S0 : SqState := ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩
    let S1 ← if old.isSome then phaseT S0 x none else pure S0
    let S2 ← if y.isSome then phaseT S1 x y else pure S1
    let wk' ← match old with
      | none => pure S2.wk
      | some z =>
        let same := match y with
          | some w => decide (w = z)
          | none => false
        if same then pure S2.wk else plain (eraseS (z * n + x) S2.wk)
    return ⟨S2.b, S2.arr, S2.idx, S2.trees, S2.vers, wk', S2.bt⟩
  else return S

/-! ### Preprocessing -/

/-- `buildBlocks` -/
def buildBlocksT (A : Array (Option ℤ)) (b : ℕ) : ℕ → ℕ → Ordnode ℤ → Tally (List Built)
  | _, 0, _ => do plain tick; return []
  | k, cnt + 1, T => do
    plain tick
    let vs ← plain (cellVals A (k * b) b)
    let nd ← plain (mkWin A (k * b) b)
    let nb ← plain (buildTreeS (some nd) vs T)
    let p ← trees (replayS vs T [])
    let r ← buildBlocksT A b (k + 1) cnt p.1
    return ⟨nd, nb.1, nb.2, p.1⟩ :: r

/-- `initS` -/
def initT (b : ℕ) (a : Arr) : Tally SqState := do
  plain tick
  let A ← plain (toArrayL a)
  let bs ← buildBlocksT A b 0 (blocks A.size b) .nil
  let nds ← plain (mapL (fun B : Built => some B.nd) bs)
  let idx ← plain (toArrayL (none :: nds))
  let trs ← plain (mapL Built.tr bs)
  let qs ← plain (toArrayL (none :: trs))
  let afs ← plain (mapL Built.after bs)
  let vers ← plain (toArrayL (Ordnode.nil :: afs))
  let bts ← plain (mapL Built.bt bs)
  let bt ← plain (toArrayL (Ordnode.nil :: bts))
  let wk ← plain (keysS A 0 A.size .nil)
  return ⟨b, A, idx, qs, vers, wk, bt⟩

/-- `balAlg.build` -/
def balBuildT (a : Arr) : Tally SqState := do
  plain tick
  let n ← plain (lenL a)
  let b ← plain (blockS n)
  initT b a

/-! ### The structure that is built again from time to time, as in `Renew.lean` -/

/-- `balAlgLean.build` -/
def leanBuildT (a : Arr) : Tally (Renew.State balAlg) := do
  plain tick
  let A ← plain (toArrayL a)
  let R ← plain (balPeriod A.size)
  let s ← balBuildT a
  return ⟨s, A, R, 0⟩

/-- `balAlgLean.assign` -/
def leanAssignT (S : Renew.State balAlg) (x : ℕ) (v : Option ℤ) : Tally (Renew.State balAlg) := do
  plain tick
  let A ← plain (writeA S.arr x v)
  if S.clock + 1 < S.period then
    let s ← assignT S.inst x v
    return ⟨s, A, S.period, S.clock + 1⟩
  else
    let l ← plain (Renew.cells A 0 A.size)
    let s ← balBuildT l
    return ⟨s, A, S.period, 0⟩

/-! ### Memory -/

/-- The cells of everything but the nodes of the trees of tails (`SqState.cells` without them): one for every array entry, tree
node, empty tree and leaf. The array `vers` counts with one reference for each tree. -/
def SqState.own (S : SqState) : ℕ :=
  1 + S.arr.size + (S.idx.toList.map (cellsOpt WinNode.cells)).sum + (S.trees.toList.map (cellsOpt QTree.cells)).sum +
    S.vers.size + cellsO S.wk + (S.bt.toList.map fun t => 1 + cellsO t).sum

/-- One assignment `o`, with the number `m` of nodes created for trees of tails since the last rebuild. A rebuild frees all
older nodes, and its own nodes count. -/
def leanStep (Sm : Renew.State balAlg × ℕ) (o : ℕ × Option ℤ) : Renew.State balAlg × ℕ :=
  ((leanAssignT Sm.1 o.1 o.2).val,
    if Sm.1.clock + 1 < Sm.1.period then Sm.2 + (leanAssignT Sm.1 o.1 o.2).made else (leanAssignT Sm.1 o.1 o.2).made)

/-- The state after the assignments `ops`, and the nodes created since the last rebuild. -/
def leanRunT (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : Renew.State balAlg × ℕ :=
  ops.foldl leanStep ((leanBuildT a₀).val, (leanBuildT a₀).made)

/-- **Memory** after the assignments `ops`: the parts that are not shared, the copy of the array, one cell for the
counters, and every node created for the trees of tails since the last rebuild. -/
def memoryA (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ :=
  SqState.own (leanRunT a₀ ops).1.inst + (leanRunT a₀ ops).1.arr.size + 1 + (leanRunT a₀ ops).2

end SqrtAlg

end RangeLIS
