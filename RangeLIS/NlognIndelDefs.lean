import RangeLIS.NlognDefs

/-!
# Insertions and deletions with rebuilds, and the nodes created for the trees of tails (definitions only)

Trusted surface. First the structure of Theorem B, built again from its own list from time to time (`buildR`, `stepR`): with `n`
the length at a rebuild and `b ≈ √(n log n)` (`blockS`), the next rebuild is at the `(⌊n / b⌋ + 1)`-th operation after it
(`balPeriod`). An operation that does not change the list counts too.

Then the same operations in the monad `Tally` of `NlognDefs.lean`, line by line, where what is explained there is counted: four
nodes for every step of an operation on trees of tails. `RangeLIS/NlognIndel.lean` proves that value and steps are those of
the original operations (`stepRT_forget`, `buildRT_forget`).
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg Tally

/-! ### The structure -/

/-- The structure of Theorem B, the period, and the number of operations since the last rebuild. -/
structure RState where
  inst : IState
  period : ℕ
  clock : ℕ

/-- The values of all blocks. -/
def flatB : List Blk → Steps (List ℤ)
  | [] => do tick; return []
  | B :: Bs => do
    tick
    let r ← flatB Bs
    appendL B.vals r

/-- Build the structure from a list. -/
def buildR (l : List ℤ) : Steps RState := do
  tick
  let s ← buildI l
  let R ← balPeriod s.n
  return ⟨s, R, 0⟩

/-- One operation. The last one of a period is followed by a rebuild. -/
def stepR (S : RState) (o : Op) : Steps RState := do
  tick
  let s ← stepI S.inst o
  if S.clock + 1 < S.period then return ⟨s, S.period, S.clock + 1⟩
  else
    let l ← flatB s.blks
    buildR l

/-- The length of a longest increasing subsequence. -/
def reportR (S : RState) : Steps ℕ := reportI S.inst

/-- The same for the first `r` elements. -/
def prefixR (S : RState) (r : ℕ) : Steps ℕ := prefixI S.inst r

/-- The state after the operations `ops`. -/
def runR (l : List ℤ) (ops : List Op) : RState := ops.foldl (fun S o => (stepR S o).val) (buildR l).val

/-- The steps of all operations `ops` together. -/
def totalR (l : List ℤ) (ops : List Op) : ℕ :=
  (ops.foldl (fun (Sm : RState × ℕ) o => ((stepR Sm.1 o).val, Sm.2 + (stepR Sm.1 o).cost)) ((buildR l).val, 0)).2

/-! ### Counting nodes, as in `SqrtIndelDefs.lean` -/

/-- `mkBlk` -/
def mkBlkT (vs : List ℤ) (T : Ordnode ℤ) : Tally Blk := do
  plain tick
  let os ← plain (mapL some vs)
  let A ← plain (toArrayL os)
  let nd ← plain (mkWin A 0 A.size)
  let nb ← plain (buildTreeS (some nd) vs T)
  let p ← trees (replayS vs T [])
  return ⟨vs, A.size, some nd, nb.1, nb.2, p.1⟩

/-- `waveL` -/
def waveLT (del : Bool) (lo top : ℤ) (wk : Ordnode ℤ) : Ordnode ℤ → ℤ → WithTop ℤ → List Blk → Tally (List Blk)
  | _, _, _, [] => do plain tick; return []
  | T, α, β, B :: Bs => do
    plain tick
    let R : Block := ⟨B.nd, B.tr, T, B.after⟩
    let sr ← plain (searchS 1 (predLS R lo del α β) (predRS R lo del α β) lo top wk)
    let tr ← plain (shiftS del α β B)
    match sr with
    | none => return ⟨B.vals, B.len, B.nd, tr, B.bt, B.after⟩ :: Bs
    | some (α', β') =>
      let T' ← trees (changeS del α' β' B.after)
      let rest ← waveLT del lo top wk B.after α' β' Bs
      return ⟨B.vals, B.len, B.nd, tr, B.bt, T'⟩ :: rest

/-- `replaceS` -/
def replaceT (del : Bool) (wk : Ordnode ℤ) (T : Ordnode ℤ) (B : Blk) (vs : List ℤ) (Bs : List Blk) :
    Tally (List Blk) := do
  plain tick
  let ro ← trees (replayS B.vals T [])
  let rn ← trees (replayS vs T ro.2)
  let α ← plain (minDiffS (if del then ro.1 else rn.1) (if del then rn.1 else ro.1) rn.2)
  let β ← plain (minDiffS (if del then rn.1 else ro.1) (if del then ro.1 else rn.1) rn.2)
  let B' ← mkBlkT vs T
  match α with
  | ⊤ => return B' :: Bs
  | (a : ℤ) =>
    let mi ← plain (minS wk)
    let ma ← plain (maxS wk)
    let lo := match mi with
      | ⊤ => 0
      | (k : ℤ) => k - 1
    let top := match ma with
      | ⊥ => 0
      | (k : ℤ) => k + 1
    let rest ← waveLT del lo top wk B.after a β Bs
    return B' :: rest

/-- `insB` -/
def insBT (wk : Ordnode ℤ) (y : ℤ) : ℕ → Ordnode ℤ → List Blk → Tally (List Blk)
  | _, T, [] => do
    plain tick
    let B ← mkBlkT [y] T
    return [B]
  | i, T, B :: Bs => do
    plain tick
    if i ≤ B.len then
      let vs ← plain (insL y i B.vals)
      replaceT false wk T B vs Bs
    else
      let r ← insBT wk y (i - B.len) B.after Bs
      return B :: r

/-- `delB` -/
def delBT (wk : Ordnode ℤ) : ℕ → Ordnode ℤ → List Blk → Tally (Option ℤ × List Blk)
  | _, _, [] => do plain tick; return (none, [])
  | i, T, B :: Bs => do
    plain tick
    if i < B.len then
      let p ← plain (delL i B.vals)
      let r ← replaceT true wk T B p.2 Bs
      return (p.1, r)
    else
      let r ← delBT wk (i - B.len) B.after Bs
      return (r.1, B :: r.2)

/-- `splitS` -/
def splitT (m : ℕ) : Ordnode ℤ → List Blk → Tally (List Blk)
  | _, [] => do plain tick; return []
  | T, B :: Bs => do
    plain tick
    if m ≤ B.len then
      let l ← plain (takeL ((B.len + 1) / 2) B.vals)
      let r ← plain (dropL ((B.len + 1) / 2) B.vals)
      let B1 ← mkBlkT l T
      let B2 ← mkBlkT r B1.after
      return B1 :: B2 :: Bs
    else
      let r ← splitT m B.after Bs
      return B :: r

/-- `mergeS` -/
def mergeT (q : ℕ) : Ordnode ℤ → List Blk → Tally (List Blk)
  | _, [] => do plain tick; return []
  | T, B :: Bs => do
    plain tick
    match Bs with
    | [] => return [B]
    | C :: Cs =>
      if B.len + C.len ≤ q then
        let vs ← plain (appendL B.vals C.vals)
        let D ← mkBlkT vs T
        return D :: Cs
      else
        let r ← mergeT q B.after (C :: Cs)
        return B :: r

/-- `mergesS` -/
def mergesT (k q : ℕ) : ℕ → List Blk → Tally (List Blk)
  | 0, Bs => do plain tick; return Bs
  | j + 1, Bs => do
    plain tick
    let s ← plain (statS Bs)
    if 2 * k + 3 < s.1 then
      let r ← mergeT q .nil Bs
      mergesT k q j r
    else return Bs

/-- `balanceS` -/
def balanceT (k : ℕ) (Bs : List Blk) : Tally (List Blk) := do
  plain tick
  let q ← plain (boundS k)
  let s ← plain (statS Bs)
  let r ← if q + 1 < s.2 then splitT s.2 .nil Bs else pure Bs
  mergesT k q 3 r

/-- `finishS` -/
def finishT (n k : ℕ) (wk : Ordnode ℤ) (Bs : List Blk) : Tally IState := do
  plain tick
  let k' ← plain (climbS n 3 (k - 1))
  let r ← balanceT k' Bs
  let s ← plain (lastS' .nil r)
  return ⟨n, k', r, wk, s⟩

/-- `insertI` -/
def insertT (S : IState) (i : ℕ) (y : ℤ) : Tally IState := do
  plain tick
  if i ≤ S.n then
    let wk ← plain (insertS y S.wk)
    let Bs ← insBT wk y i .nil S.blks
    finishT (S.n + 1) S.k wk Bs
  else return S

/-- `deleteI` -/
def deleteT (S : IState) (i : ℕ) : Tally IState := do
  plain tick
  if i < S.n then
    let p ← delBT S.wk i .nil S.blks
    let wk ← match p.1 with
      | none => pure S.wk
      | some z => do
        let m ← plain (occursS z p.2)
        if m then pure S.wk else plain (eraseS z S.wk)
    finishT (S.n - 1) S.k wk p.2
  else return S

/-- `stepI` -/
def stepT (S : IState) : Op → Tally IState
  | .ins i y => insertT S i y
  | .del i => deleteT S i

/-- `chunksS` -/
def chunksT (q : ℕ) : ℕ → Ordnode ℤ → List ℤ → Tally (List Blk)
  | 0, _, _ => do plain tick; return []
  | fuel + 1, T, l => do
    plain tick
    match l with
    | [] => return []
    | z :: l' =>
      let a ← plain (takeL q (z :: l'))
      let r ← plain (dropL q (z :: l'))
      let B ← mkBlkT a T
      let Bs ← chunksT q fuel B.after r
      return B :: Bs

/-- `buildI` -/
def buildT (l : List ℤ) : Tally IState := do
  plain tick
  let n ← plain (lenL l)
  let k ← plain (climbS n n 0)
  let q ← plain (boundS k)
  let Bs ← chunksT q n .nil l
  let wk ← plain (insertAllS l .nil)
  let s ← plain (lastS' .nil Bs)
  return ⟨n, k, Bs, wk, s⟩

/-- `buildR` -/
def buildRT (l : List ℤ) : Tally RState := do
  plain tick
  let s ← buildT l
  let R ← plain (balPeriod s.n)
  return ⟨s, R, 0⟩

/-- `stepR` -/
def stepRT (S : RState) (o : Op) : Tally RState := do
  plain tick
  let s ← stepT S.inst o
  if S.clock + 1 < S.period then return ⟨s, S.period, S.clock + 1⟩
  else
    let l ← plain (flatB s.blks)
    buildRT l

/-! ### Memory -/

/-- The cells of a block without the nodes of its tree of tails: one for the block, which has the reference to that tree, and
one for each value, array entry, tree node, empty tree and leaf. -/
def Blk.own (B : Blk) : ℕ :=
  1 + B.vals.length + cellsOpt WinNode.cells B.nd + cellsOpt QTree.cells B.tr + cellsO B.bt

/-- The cells of everything but the nodes of the trees of tails. -/
def IState.own (S : IState) : ℕ := 1 + (S.blks.map Blk.own).sum + cellsO S.wk

/-- One operation, with the number `m` of nodes created for trees of tails since the last rebuild. An operation with a rebuild
keeps nothing that is older; its count has the nodes of the operation and those of the rebuild. -/
def rStep (Sm : RState × ℕ) (o : Op) : RState × ℕ :=
  ((stepRT Sm.1 o).val,
    if Sm.1.clock + 1 < Sm.1.period then Sm.2 + (stepRT Sm.1 o).made else (stepRT Sm.1 o).made)

/-- The state after the operations `ops`, and the nodes created since the last rebuild. -/
def rRunT (l₀ : List ℤ) (ops : List Op) : RState × ℕ := ops.foldl rStep ((buildRT l₀).val, (buildRT l₀).made)

/-- **Memory** after the operations `ops`: the parts that are not shared, one cell for the counters, and every node
created for the trees of tails since the last rebuild. -/
def memoryB (l₀ : List ℤ) (ops : List Op) : ℕ :=
  IState.own (rRunT l₀ ops).1.inst + 1 + (rRunT l₀ ops).2

end RangeLIS.SqrtIndel
