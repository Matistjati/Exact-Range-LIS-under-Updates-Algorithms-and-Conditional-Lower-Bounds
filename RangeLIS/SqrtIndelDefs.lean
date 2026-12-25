import RangeLIS.SqrtAlgSpaceDefs

/-!
# The √N structure under insertions and deletions, with every operation counted (definitions only)

Trusted surface. Prose: `results/sqrt-lis/solution/SOLUTION.md` §13. The structure keeps a list of `n` integers. An
operation inserts a value at any position or deletes the element at any position; later elements move by one place.
After every operation it knows the length of a longest strictly increasing subsequence. Every function returns its
steps (`RangeLIS/CostModel.lean`).

**The state.** The list is cut into blocks of different lengths. A block (`Blk`) has its values, the static oracle for its
windows, its probe tree, the search tree of its values, and the tree of the tails after it: what the structure for a fixed
length (`SqrtAlgDefs.lean`) has in its arrays. The search tree `wk` holds the different values of the whole list.

**An operation** changes one block, which is built again (`mkBlk`), and then passes the pair `(α, β)`, by which the tails
with and without the element differ, through the later blocks (`waveL`). Every block is found by walking along the list.

**The lengths of the blocks** are kept in balance by at most one split and three merges after each operation
(`balanceS`). With `k ≈ √(n / log n)`, the greatest number with `k² · digits k ≤ n`, and the power of two `q ≈ √(n log n)`: the longest block is halved if it has
more than `q + 1` elements, and while there are more than `2 k + 3` blocks, two neighbours with at most `q` elements
together are merged. Both build only the blocks concerned: the trees of tails after the other blocks do not change.
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg

/-- An operation: insert the value `y` in front of the element with number `i` (at the end for `i = n`), or delete the
element with number `i`. Elements are numbered from 0. -/
inductive Op where
  | ins (i : ℕ) (y : ℤ)
  | del (i : ℕ)

/-- The list after an operation; positions that do not exist have no effect. -/
def Op.apply (l : List ℤ) : Op → List ℤ
  | .ins i y => l.insertIdx i y
  | .del i => l.eraseIdx i

/-- The list after all operations. -/
def applyAll (l : List ℤ) (ops : List Op) : List ℤ := ops.foldl Op.apply l

/-! ### Blocks -/

/-- A block: its values, their number, the window oracle, the probe tree, the search tree of its values, and the
tails after it. -/
structure Blk where
  vals : List ℤ
  len : ℕ
  nd : Option WinNode
  tr : Option QTree
  bt : Ordnode ℤ
  after : Ordnode ℤ

/-- Build the block with the values `vs`, `T` being the tails before it. -/
def mkBlk (vs : List ℤ) (T : Ordnode ℤ) : Steps Blk := do
  tick
  let os ← mapL some vs
  let A ← toArrayL os
  let nd ← mkWin A 0 A.size
  let nb ← buildTreeS (some nd) vs T
  let p ← replayS vs T []
  return ⟨vs, A.size, some nd, nb.1, nb.2, p.1⟩

/-! ### The wave -/

/-- Add one to (or subtract it from) the profile before the block on `[α, β)`. -/
def shiftS (del : Bool) (α : ℤ) (β : WithTop ℤ) (B : Blk) : Steps (Option QTree) := do
  tick
  match B.tr with
  | none => return none
  | some t =>
    let hi := match β with
      | ⊤ => t.last
      | (u : ℤ) => u - 1
    let t' ← rangeAddS (winN B.nd) B.bt α hi (if del then -1 else 1) t
    return some t'

/-- The later blocks, when the tails before them change by the pair `(α, β)`; `T` are the old tails before them. -/
def waveL (del : Bool) (lo top : ℤ) (wk : Ordnode ℤ) : Ordnode ℤ → ℤ → WithTop ℤ → List Blk → Steps (List Blk)
  | _, _, _, [] => do tick; return []
  | T, α, β, B :: Bs => do
    tick
    let R : Block := ⟨B.nd, B.tr, T, B.after⟩
    let sr ← searchS 1 (predLS R lo del α β) (predRS R lo del α β) lo top wk
    let tr ← shiftS del α β B
    match sr with
    | none => return ⟨B.vals, B.len, B.nd, tr, B.bt, B.after⟩ :: Bs
    | some (α', β') =>
      let T' ← changeS del α' β' B.after
      let rest ← waveL del lo top wk B.after α' β' Bs
      return ⟨B.vals, B.len, B.nd, tr, B.bt, T'⟩ :: rest

/-! ### One block changes -/

/-- Insert `y` in front of the element with number `i` of a list. -/
def insL (y : ℤ) : ℕ → List ℤ → Steps (List ℤ)
  | _, [] => do tick; return [y]
  | 0, z :: l => do tick; return y :: z :: l
  | i + 1, z :: l => do tick; let r ← insL y i l; return z :: r

/-- Delete the element with number `i` of a list; the element is returned too. -/
def delL : ℕ → List ℤ → Steps (Option ℤ × List ℤ)
  | _, [] => do tick; return (none, [])
  | 0, z :: l => do tick; return (some z, l)
  | i + 1, z :: l => do tick; let r ← delL i l; return (r.1, z :: r.2)

/-- The block `B` with the tails `T` before it gets the values `vs`, which have one element more, or (`del`) one
less; `Bs` are the later blocks. -/
def replaceS (del : Bool) (wk : Ordnode ℤ) (T : Ordnode ℤ) (B : Blk) (vs : List ℤ) (Bs : List Blk) :
    Steps (List Blk) := do
  tick
  let ro ← replayS B.vals T []
  let rn ← replayS vs T ro.2
  let α ← minDiffS (if del then ro.1 else rn.1) (if del then rn.1 else ro.1) rn.2
  let β ← minDiffS (if del then rn.1 else ro.1) (if del then ro.1 else rn.1) rn.2
  let B' ← mkBlk vs T
  match α with
  | ⊤ => return B' :: Bs
  | (a : ℤ) =>
    let mi ← minS wk
    let ma ← maxS wk
    let lo := match mi with
      | ⊤ => 0
      | (k : ℤ) => k - 1
    let top := match ma with
      | ⊥ => 0
      | (k : ℤ) => k + 1
    let rest ← waveL del lo top wk B.after a β Bs
    return B' :: rest

/-- Insert `y` in front of the element with number `i`; `T` are the tails before the blocks. -/
def insB (wk : Ordnode ℤ) (y : ℤ) : ℕ → Ordnode ℤ → List Blk → Steps (List Blk)
  | _, T, [] => do
    tick
    let B ← mkBlk [y] T
    return [B]
  | i, T, B :: Bs => do
    tick
    if i ≤ B.len then
      let vs ← insL y i B.vals
      replaceS false wk T B vs Bs
    else
      let r ← insB wk y (i - B.len) B.after Bs
      return B :: r

/-- Delete the element with number `i`; the deleted value is returned too. -/
def delB (wk : Ordnode ℤ) : ℕ → Ordnode ℤ → List Blk → Steps (Option ℤ × List Blk)
  | _, _, [] => do tick; return (none, [])
  | i, T, B :: Bs => do
    tick
    if i < B.len then
      let p ← delL i B.vals
      let r ← replaceS true wk T B p.2 Bs
      return (p.1, r)
    else
      let r ← delB wk (i - B.len) B.after Bs
      return (r.1, B :: r.2)

/-- Does a block contain `z`? -/
def occursS (z : ℤ) : List Blk → Steps Bool
  | [] => do tick; return false
  | B :: Bs => do
    tick
    let m ← memS z B.bt
    if m then return true else occursS z Bs

/-! ### The lengths of the blocks -/

/-- The number of binary digits of `n`. -/
def digitsS (n : ℕ) : Steps ℕ := do
  tick
  if n = 0 then return 0
  else
    let r ← digitsS (n / 2)
    return r + 1
termination_by n
decreasing_by omega

/-- The least of `p, 2 p, 4 p, …` that is `≥ u` (with enough `fuel`). -/
def doubleS (u : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, p => do tick; return p
  | fuel + 1, p => do tick; if u ≤ p then return p else doubleS u fuel (2 * p)

/-- The greatest `k' ≥ k` for which `k'² · digits k' ≤ n`, going up from `k` (with enough `fuel`). -/
def climbS (n : ℕ) : ℕ → ℕ → Steps ℕ
  | 0, k => do tick; return k
  | fuel + 1, k => do
    tick
    let d ← digitsS (k + 1)
    if (k + 1) * (k + 1) * d ≤ n then climbS n fuel (k + 1) else return k

/-- The bound `q` for the length of a merged block: the least power of two `≥ 4` and `≥ (k + 1) · digits (k + 1)`. -/
def boundS (k : ℕ) : Steps ℕ := do
  tick
  let d ← digitsS (k + 1)
  doubleS ((k + 1) * d) (2 * d) 4

/-- The number of blocks and the length of the longest one. -/
def statS : List Blk → Steps (ℕ × ℕ)
  | [] => do tick; return (0, 0)
  | B :: Bs => do tick; let r ← statS Bs; return (r.1 + 1, max B.len r.2)

/-- Halve the first block with at least `m` elements. -/
def splitS (m : ℕ) : Ordnode ℤ → List Blk → Steps (List Blk)
  | _, [] => do tick; return []
  | T, B :: Bs => do
    tick
    if m ≤ B.len then
      let l ← takeL ((B.len + 1) / 2) B.vals
      let r ← dropL ((B.len + 1) / 2) B.vals
      let B1 ← mkBlk l T
      let B2 ← mkBlk r B1.after
      return B1 :: B2 :: Bs
    else
      let r ← splitS m B.after Bs
      return B :: r

/-- Merge the first two neighbours that have at most `q` elements together. -/
def mergeS (q : ℕ) : Ordnode ℤ → List Blk → Steps (List Blk)
  | _, [] => do tick; return []
  | T, B :: Bs => do
    tick
    match Bs with
    | [] => return [B]
    | C :: Cs =>
      if B.len + C.len ≤ q then
        let vs ← appendL B.vals C.vals
        let D ← mkBlk vs T
        return D :: Cs
      else
        let r ← mergeS q B.after (C :: Cs)
        return B :: r

/-- Up to `j` merges, while there are more than `2 k + 3` blocks. -/
def mergesS (k q : ℕ) : ℕ → List Blk → Steps (List Blk)
  | 0, Bs => do tick; return Bs
  | j + 1, Bs => do
    tick
    let s ← statS Bs
    if 2 * k + 3 < s.1 then
      let r ← mergeS q .nil Bs
      mergesS k q j r
    else return Bs

/-- At most one split and three merges. -/
def balanceS (k : ℕ) (Bs : List Blk) : Steps (List Blk) := do
  tick
  let q ← boundS k
  let s ← statS Bs
  let r ← if q + 1 < s.2 then splitS s.2 .nil Bs else pure Bs
  mergesS k q 3 r

/-! ### The structure -/

/-- The state: the number `n` of elements, the greatest `k` with `k² · digits k ≤ n`, the blocks, the tree of the different values, and the length
of a longest increasing subsequence. -/
structure IState where
  n : ℕ
  k : ℕ
  blks : List Blk
  wk : Ordnode ℤ
  ans : ℕ

/-- The size of the tails after the last block. -/
def lastS' : Ordnode ℤ → List Blk → Steps ℕ
  | T, [] => do tick; return Ordnode.size T
  | _, B :: Bs => do tick; lastS' B.after Bs

/-- Balance the blocks and store the state for `n` elements, starting from the old `k`. -/
def finishS (n k : ℕ) (wk : Ordnode ℤ) (Bs : List Blk) : Steps IState := do
  tick
  let k' ← climbS n 3 (k - 1)
  let r ← balanceS k' Bs
  let s ← lastS' .nil r
  return ⟨n, k', r, wk, s⟩

/-- Insert `y` in front of the element with number `i ≤ n`. -/
def insertI (S : IState) (i : ℕ) (y : ℤ) : Steps IState := do
  tick
  if i ≤ S.n then
    let wk ← insertS y S.wk
    let Bs ← insB wk y i .nil S.blks
    finishS (S.n + 1) S.k wk Bs
  else return S

/-- Delete the element with number `i < n`. The value leaves `wk` if no block contains it any more. -/
def deleteI (S : IState) (i : ℕ) : Steps IState := do
  tick
  if i < S.n then
    let p ← delB S.wk i .nil S.blks
    let wk ← match p.1 with
      | none => pure S.wk
      | some z => do
        let m ← occursS z p.2
        if m then pure S.wk else eraseS z S.wk
    finishS (S.n - 1) S.k wk p.2
  else return S

/-- One operation. -/
def stepI (S : IState) : Op → Steps IState
  | .ins i y => insertI S i y
  | .del i => deleteI S i

/-- The length of a longest increasing subsequence. -/
def reportI (S : IState) : Steps ℕ := do tick; return S.ans

/-- The length of a longest increasing subsequence of the first `r` elements. -/
def prefixB : ℕ → Ordnode ℤ → List Blk → Steps ℕ
  | _, T, [] => do tick; return Ordnode.size T
  | r, T, B :: Bs => do
    tick
    if r < B.len then
      let l ← takeL r B.vals
      let p ← replayS l T []
      return Ordnode.size p.1
    else prefixB (r - B.len) B.after Bs

/-- The same as a query to the state. -/
def prefixI (S : IState) (r : ℕ) : Steps ℕ := do tick; prefixB r .nil S.blks

/-- Blocks of `q` elements each (the last one may be shorter). -/
def chunksS (q : ℕ) : ℕ → Ordnode ℤ → List ℤ → Steps (List Blk)
  | 0, _, _ => do tick; return []
  | fuel + 1, T, l => do
    tick
    match l with
    | [] => return []
    | z :: l' =>
      let a ← takeL q (z :: l')
      let r ← dropL q (z :: l')
      let B ← mkBlk a T
      let Bs ← chunksS q fuel B.after r
      return B :: Bs

/-- Preprocessing. -/
def buildI (l : List ℤ) : Steps IState := do
  tick
  let n ← lenL l
  let k ← climbS n n 0
  let q ← boundS k
  let Bs ← chunksS q n .nil l
  let wk ← insertAllS l .nil
  let s ← lastS' .nil Bs
  return ⟨n, k, Bs, wk, s⟩

/-- The state after the operations `ops`. -/
def runI (l : List ℤ) (ops : List Op) : IState := ops.foldl (fun S o => (stepI S o).val) (buildI l).val

/-! ### Memory -/

/-- The cells of a block: one for the block, and one for each value, array entry, tree node, empty tree and leaf
(`SqrtAlgSpaceDefs.lean`, where the measure is explained). -/
def Blk.cells (B : Blk) : ℕ :=
  1 + B.vals.length + cellsOpt WinNode.cells B.nd + cellsOpt QTree.cells B.tr + cellsO B.bt + cellsO B.after

/-- Everything that the state stores. -/
def IState.cells (S : IState) : ℕ := 1 + (S.blks.map Blk.cells).sum + cellsO S.wk

end RangeLIS.SqrtIndel
