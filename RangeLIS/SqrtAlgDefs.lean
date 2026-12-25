import RangeLIS.PrefixAlg
import RangeLIS.WaveletDefs
import Mathlib.Data.Ordmap.Ordset

/-!
# The √N structure with every operation counted (definitions only)

Trusted surface. Prose: `results/sqrt-lis/solution/SOLUTION.md` §9 (an update in two phases, the wave), §6 (the
probe trees), §8 (the replay). The structure keeps an array of `n` cells under assignments (`none` empties a cell)
and answers the length of a longest strictly increasing subsequence of a prefix. Every function returns its steps
(`RangeLIS/CostModel.lean`). The algorithm is the one of `DynLIS/SpaceRebuild.lean` (`phaseV`, `stepV`, `prefixV`),
where the costs `cM` of a window query and `cPi` of its data structure are parameters; here both are paid.

**The state.** The positions are cut into blocks of `b` cells, numbered `1, …, K`. Block `k` has
* a tree `vers[k]` with the set `T_k` of tails after blocks `1, …, k` (the number of tails `≤ v` is the length of a
  longest increasing subsequence of these blocks with values `≤ v`), and `vers[0]` is empty;
* the static range-LIS oracle of its transposed points (`idx[k]`, the node of `WaveletDefs.lean`): the block's own
  longest increasing subsequence with values in `(u, v]` is one query (`winN`);
* a probe tree (`trees[k]`): over the values `w` of the block, the maximum of `g(w − 1) + window (w − 1, v]` for a
  range of `w`, where `g(u)` is the number of elements `≤ u` of `T_{k−1}`;
* the search tree of its values (`bt[k]`).
The tree `wk` holds the key `v · n + i` of every present value `v` at position `i`.

**An assignment** empties the cell, then fills it; each is a phase (`phaseS`). One phase changes every `T_k` by at
most one insertion and one deletion. It replays the block of the cell before and after the change, reads off the
first pair, and finds the pairs of the later blocks one after the other by binary search over the values (`waveS`).
Then it repairs the trees and rebuilds everything that belongs to the block of the cell.

**Search trees** are Mathlib's weight-balanced trees `Ordnode ℤ` with stored sizes. An operation returns a new tree
that shares all other nodes with the old one, so the trees of `vers` may share nodes.
-/

namespace RangeLIS.SqrtAlg

open Steps

/-! ### Search trees -/

/-- The number of elements `≤ u`. -/
def rankS (u : ℤ) : Ordnode ℤ → Steps ℕ
  | .nil => do tick; return 0
  | .node _ l y r => do
    tick
    if y ≤ u then
      let q ← rankS u r
      return Ordnode.size l + 1 + q
    else rankS u l

/-- Is `x` an element? -/
def memS (x : ℤ) : Ordnode ℤ → Steps Bool
  | .nil => do tick; return false
  | .node _ l y r => do
    tick
    if x < y then memS x l
    else if y < x then memS x r
    else return true

/-- The least element `≥ z`, and `best` if there is none. -/
def succS (z : ℤ) : Ordnode ℤ → WithTop ℤ → Steps (WithTop ℤ)
  | .nil, best => do tick; return best
  | .node _ l y r, best => do
    tick
    if z ≤ y then succS z l y else succS z r best

/-- The least element `x ≥ lo` with `p x`, for a test that stays true once it is true. -/
def firstS (p : ℤ → Steps Bool) (lo : ℤ) : Ordnode ℤ → Steps (WithTop ℤ)
  | .nil => do tick; return ⊤
  | .node _ l y r => do
    tick
    if y < lo then firstS p lo r
    else
      let e ← p y
      if e then
        let q ← firstS p lo l
        return min q (y : WithTop ℤ)
      else firstS p lo r

/-- The greatest element `x ≥ lo` with `p x`, for a test that stays false once it is false. -/
def lastS (p : ℤ → Steps Bool) (lo : ℤ) : Ordnode ℤ → Steps (WithBot ℤ)
  | .nil => do tick; return ⊥
  | .node _ l y r => do
    tick
    if y < lo then lastS p lo r
    else
      let e ← p y
      if e then
        let q ← lastS p lo r
        return max q (y : WithBot ℤ)
      else lastS p lo l

/-- The least element. -/
def minS : Ordnode ℤ → Steps (WithTop ℤ)
  | .nil => do tick; return ⊤
  | .node _ l y _ => do
    tick
    let q ← minS l
    return min q (y : WithTop ℤ)

/-- The greatest element. -/
def maxS : Ordnode ℤ → Steps (WithBot ℤ)
  | .nil => do tick; return ⊥
  | .node _ _ y r => do
    tick
    let q ← maxS r
    return max q (y : WithBot ℤ)

/-- Insert `x`. -/
def insertS (x : ℤ) : Ordnode ℤ → Steps (Ordnode ℤ)
  | .nil => do tick; return .node 1 .nil x .nil
  | .node sz l y r => do
    tick
    if x < y then
      let l' ← insertS x l
      return Ordnode.balanceL l' y r
    else if y < x then
      let r' ← insertS x r
      return Ordnode.balanceR l y r'
    else return .node sz l x r

/-- Take the least element out of the tree with root `x` and subtrees `l`, `r`. -/
def splitMinS : Ordnode ℤ → ℤ → Ordnode ℤ → Steps (ℤ × Ordnode ℤ)
  | .nil, x, r => do tick; return (x, r)
  | .node _ ll lx lr, x, r => do
    tick
    let p ← splitMinS ll lx lr
    return (p.1, Ordnode.balanceR p.2 x r)

/-- Take the greatest element out of the tree with root `x` and subtrees `l`, `r`. -/
def splitMaxS : Ordnode ℤ → ℤ → Ordnode ℤ → Steps (Ordnode ℤ × ℤ)
  | l, x, .nil => do tick; return (l, x)
  | l, x, .node _ rl rx rr => do
    tick
    let p ← splitMaxS rl rx rr
    return (Ordnode.balanceL l x p.1, p.2)

/-- One tree from two trees, all elements of the first being smaller. -/
def glueS (l r : Ordnode ℤ) : Steps (Ordnode ℤ) := do
  tick
  match l, r with
  | .nil, r => return r
  | .node sl ll lx lr, .nil => return .node sl ll lx lr
  | .node sl ll lx lr, .node sr rl rx rr =>
    if sr < sl then
      let p ← splitMaxS ll lx lr
      return Ordnode.balanceR p.1 p.2 (.node sr rl rx rr)
    else
      let p ← splitMinS rl rx rr
      return Ordnode.balanceL (.node sl ll lx lr) p.1 p.2

/-- Delete `x`. -/
def eraseS (x : ℤ) : Ordnode ℤ → Steps (Ordnode ℤ)
  | .nil => do tick; return .nil
  | .node _ l y r => do
    tick
    if x < y then
      let l' ← eraseS x l
      return Ordnode.balanceR l' y r
    else if y < x then
      let r' ← eraseS x r
      return Ordnode.balanceL l y r'
    else glueS l r

/-- The elements in increasing order, in front of `acc`. -/
def flatS : Ordnode ℤ → List ℤ → Steps (List ℤ)
  | .nil, acc => do tick; return acc
  | .node _ l y r, acc => do
    tick
    let a ← flatS r acc
    flatS l (y :: a)

/-- Insert all values of a list. -/
def insertAllS : List ℤ → Ordnode ℤ → Steps (Ordnode ℤ)
  | [], t => do tick; return t
  | z :: l, t => do
    tick
    let t' ← insertS z t
    insertAllS l t'

/-! ### The window oracle of a block -/

/-- The number of the block's points with value `≤ v`. Keys are pairs (value, −position). -/
def rankN (nd : WinNode) (v : ℤ) : Steps ℕ := do
  tick
  ofPair (bsearch (fun i => decide (v < (ofLex (nd.keys.getD i (toLex (v, 0)))).1)) 0 nd.keys.size)

/-- The longest increasing subsequence of the block with values in `(u, v]`: the points with these values are
consecutive in key order, and one query of the static oracle answers for them. -/
def winN (nd : Option WinNode) (u v : ℤ) : Steps ℤ := do
  tick
  match nd with
  | none => return 0
  | some nd =>
    let i ← rankN nd u
    let j ← rankN nd v
    if i < j then
      let a ← wQuery nd.idx i (j - 1)
      return (a : ℤ)
    else return 0

/-! ### Probe trees

`Q u v` is the block's window oracle. A leaf stands for a candidate `u` with a number `G`, and has the score
`G + Q u v` at `v`. A node stores its first and last candidate, a number `tag` that is added to all scores below, and
a threshold: at `v ≥ thr` the best score is in the right subtree, at smaller `v` in the left one. -/

/-- A probe tree. -/
inductive QTree where
  | leaf (u G : ℤ)
  | node (first last : ℤ) (thr : WithTop ℤ) (tag : ℤ) (l r : QTree)

/-- The first candidate, stored at the root. -/
def QTree.first : QTree → ℤ
  | .leaf u _ => u
  | .node a _ _ _ _ _ => a

/-- The last candidate, stored at the root. -/
def QTree.last : QTree → ℤ
  | .leaf u _ => u
  | .node _ b _ _ _ _ => b

/-- A node over two trees. -/
def mkQ (thr : WithTop ℤ) (tag : ℤ) (l r : QTree) : QTree := .node l.first r.last thr tag l r

/-- The best score at `v`: one path, led by the thresholds. -/
def evalS (Q : ℤ → ℤ → Steps ℤ) : QTree → ℤ → Steps ℤ
  | .leaf u G, v => do
    tick
    let m ← Q u v
    return G + m
  | .node _ _ thr tag l r, v => do
    tick
    if thr ≤ (v : WithTop ℤ) then
      let q ← evalS Q r v
      return tag + q
    else
      let q ← evalS Q l v
      return tag + q

/-- The best score at `v` among the candidates in `[lo, hi]` (`⊥` if there is none). -/
def queryS (Q : ℤ → ℤ → Steps ℤ) : QTree → ℤ → ℤ → ℤ → Steps (WithBot ℤ)
  | .leaf u G, lo, hi, v => do
    tick
    if lo ≤ u ∧ u ≤ hi then
      let m ← Q u v
      return ((G + m : ℤ) : WithBot ℤ)
    else return ⊥
  | .node a b thr tag l r, lo, hi, v => do
    tick
    if lo ≤ a ∧ b ≤ hi then
      let e ← evalS Q (.node a b thr tag l r) v
      return (e : WithBot ℤ)
    else if hi < a ∨ b < lo then return ⊥
    else
      let x ← queryS Q l lo hi v
      let y ← queryS Q r lo hi v
      return (tag : WithBot ℤ) + max x y

/-- The threshold of a node over `l` and `r`: the last candidate `m` of `r` if the right side is already as good
there, otherwise the least value of the block above `m` where it is. `W` holds the values of the block. -/
def thrS (Q : ℤ → ℤ → Steps ℤ) (W : Ordnode ℤ) (l r : QTree) : Steps (WithTop ℤ) := do
  tick
  let m := r.last
  let a ← evalS Q l m
  let b ← evalS Q r m
  if a ≤ b then return (m : WithTop ℤ)
  else
    firstS (fun c => do
      let a' ← evalS Q l c
      let b' ← evalS Q r c
      return decide (a' ≤ b')) (m + 1) W

/-- Add `δ` to the number of every candidate in `[lo, hi]`. -/
def rangeAddS (Q : ℤ → ℤ → Steps ℤ) (W : Ordnode ℤ) (lo hi δ : ℤ) : QTree → Steps QTree
  | .leaf u G => do
    tick
    return if lo ≤ u ∧ u ≤ hi then .leaf u (G + δ) else .leaf u G
  | .node a b thr tag l r => do
    tick
    if lo ≤ a ∧ b ≤ hi then return .node a b thr (tag + δ) l r
    else if hi < a ∨ b < lo then return .node a b thr tag l r
    else
      let l' ← rangeAddS Q W lo hi δ l
      let r' ← rangeAddS Q W lo hi δ r
      let th ← thrS Q W l' r'
      return mkQ th tag l' r'

/-- The tree over the `len ≥ 1` leaves `(u, G)` from index `lo` of `A` on. -/
def buildS (Q : ℤ → ℤ → Steps ℤ) (W : Ordnode ℤ) (A : Array (ℤ × ℤ)) (lo len : ℕ) : Steps QTree := do
  tick
  if len ≤ 1 then
    let p := A.getD lo (0, 0)
    return .leaf p.1 p.2
  else
    let l ← buildS Q W A lo (len / 2)
    let r ← buildS Q W A (lo + len / 2) (len - len / 2)
    let th ← thrS Q W l r
    return mkQ th 0 l r
termination_by len
decreasing_by all_goals omega

/-- The probe tree of a block and the search tree of its values: the candidates are `w − 1` for the values `w` of
the block, with the number of elements `≤ w − 1` of the tails `T` before the block. -/
def buildTreeS (nd : Option WinNode) (vs : List ℤ) (T : Ordnode ℤ) : Steps (Option QTree × Ordnode ℤ) := do
  tick
  let W ← insertAllS vs .nil
  let zs ← flatS W []
  let ls ← traverseL (fun z => do
    let g ← rankS (z - 1) T
    return (z - 1, (g : ℤ))) zs
  let A ← toArrayL ls
  if A.size = 0 then return (none, W)
  else
    let t ← buildS (winN nd) W A 0 A.size
    return (some t, W)

/-! ### The state -/

/-- The state. The arrays `idx`, `trees`, `vers`, `bt` have a cell for each of `0, …, K`; cell `0` is used in
`vers` only. -/
structure SqState where
  b : ℕ
  arr : Array (Option ℤ)
  idx : Array (Option WinNode)
  trees : Array (Option QTree)
  vers : Array (Ordnode ℤ)
  wk : Ordnode ℤ
  bt : Array (Ordnode ℤ)

/-- The number of blocks of an array of `n` cells. -/
def blocks (n b : ℕ) : ℕ := (n + b - 1) / b

/-- The present values of the `len` cells from `lo` on. -/
def cellVals (A : Array (Option ℤ)) : ℕ → ℕ → Steps (List ℤ)
  | _, 0 => do tick; return []
  | lo, len + 1 => do
    tick
    let r ← cellVals A (lo + 1) len
    return match A.getD lo none with
      | some v => v :: r
      | none => r

/-! ### The replay of a block -/

/-- Process the values of `l` one by one: `z` replaces the least tail `≥ z`, or is added if there is none. Every
value that is inserted or deleted is put in front of `ev`. -/
def replayS : List ℤ → Ordnode ℤ → List ℤ → Steps (Ordnode ℤ × List ℤ)
  | [], t, ev => do tick; return (t, ev)
  | z :: l, t, ev => do
    tick
    let q ← succS z t ⊤
    match q with
    | ⊤ =>
      let t' ← insertS z t
      replayS l t' (z :: ev)
    | (s : ℤ) =>
      let t1 ← eraseS s t
      let t' ← insertS z t1
      replayS l t' (s :: z :: ev)

/-- The least value of the list that is in `A` and not in `B`. -/
def minDiffS (A B : Ordnode ℤ) : List ℤ → Steps (WithTop ℤ)
  | [] => do tick; return ⊤
  | z :: l => do
    tick
    let a ← memS z A
    let c ← memS z B
    let r ← minDiffS A B l
    return if a && !c then min (z : WithTop ℤ) r else r

/-! ### The wave

`del` says whether the phase empties the cell. The tails sets with the cell present and with the cell empty differ,
after block `k − 1`, in `α` (only in the first) and `β` (only in the second, `⊤` if there is no such value). So the
profiles differ by one on `[α, β)`. The next pair is found by two binary searches over the values of the array. -/

/-- What the search in block `k` reads: the oracle and the probe tree of the block, and the tails before and after
it. -/
structure Block where
  nd : Option WinNode
  tr : Option QTree
  before : Ordnode ℤ
  after : Ordnode ℤ

/-- `max g(u) + window (u, v]` over `lo ≤ u ≤ min hi v` (`⊥` if empty), `g` the stored profile before the block. -/
def probeS (B : Block) (lo hi v : ℤ) : Steps (WithBot ℤ) := do
  tick
  if lo ≤ min hi v then
    let a ← match B.tr with
      | none => pure (⊥ : WithBot ℤ)
      | some t => queryS (winN B.nd) t lo (min hi v) v
    let g ← rankS (min hi v) B.before
    let m ← winN B.nd (min hi v) v
    return max a (((g : ℤ) + m : ℤ) : WithBot ℤ)
  else return ⊥

/-- The profile after the block with the cell present, at `v`. It is stored if the phase empties the cell. -/
def ghatS (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Steps (WithBot ℤ) := do
  tick
  let g ← rankS v B.after
  if del then return ((g : ℤ) : WithBot ℤ)
  else
    let p ← probeS B (max lo α) (match β with
      | ⊤ => v
      | (t : ℤ) => t - 1) v
    return max ((g : ℤ) : WithBot ℤ) (((1 : ℤ) : WithBot ℤ) + p)

/-- Is the maximum over `u < α` too small at `v`? -/
def predLS (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Steps Bool := do
  tick
  let a ← probeS B lo (α - 1) v
  let g ← ghatS B lo del α β v
  return decide (a < g)

/-- Is the maximum over `u ≥ β` too small at `v`? -/
def predRS (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Steps Bool := do
  tick
  let a ← match β with
    | ⊤ => pure (⊥ : WithBot ℤ)
    | (t : ℤ) => probeS B (max lo t) v v
  let g ← ghatS B lo del α β v
  return decide (a < g)

/-- The pair of a block: the least value `≥ lo` with `p`, and the end of the values with `q` (`⊤` if `q` still holds
at `top`, above all values). The searches run over the keys `v · n + i`. -/
def searchS (n : ℤ) (p q : ℤ → Steps Bool) (lo top : ℤ) (wk : Ordnode ℤ) : Steps (Option (ℤ × WithTop ℤ)) := do
  tick
  let a ← firstS (fun key => p (key / n)) (lo * n) wk
  match a with
  | ⊤ => return none
  | (i : ℤ) =>
    let e ← q top
    if e then return some (i / n, ⊤)
    else
      let c ← lastS (fun key => q (key / n - 1)) ((lo + 1) * n) wk
      match c with
      | ⊥ => return none
      | (j : ℤ) => return if i / n < j / n then some (i / n, ((j / n : ℤ) : WithTop ℤ)) else none

/-- What the search in block `k` reads. -/
def SqState.block (S : SqState) (k : ℕ) : Block :=
  ⟨S.idx.getD k none, S.trees.getD k none, S.vers.getD (k - 1) .nil, S.vers.getD k .nil⟩

/-- The pairs of the blocks `k, k + 1, …` as `(block, α, β)`, until one has no change. -/
def waveFromS (S : SqState) (lo top : ℤ) (del : Bool) :
    ℕ → ℕ → ℤ → WithTop ℤ → Steps (List (ℕ × ℤ × WithTop ℤ))
  | 0, _, _, _ => do tick; return []
  | fuel + 1, k, α, β => do
    tick
    if blocks S.arr.size S.b < k then return []
    else
      let B := S.block k
      let sr ← searchS S.arr.size (predLS B lo del α β) (predRS B lo del α β) lo top S.wk
      match sr with
      | none => return []
      | some (α', β') =>
        let rest ← waveFromS S lo top del fuel (k + 1) α' β'
        return (k, α', β') :: rest

/-- All pairs of a phase; block `k₀` has the pair `α`, `β` (`α = ⊤`: nothing changes). `lo` and `top` lie below and
above all values. -/
def waveS (S : SqState) (del : Bool) (k₀ : ℕ) (α β : WithTop ℤ) : Steps (List (ℕ × ℤ × WithTop ℤ)) := do
  tick
  match α with
  | ⊤ => return []
  | (α : ℤ) =>
    let n : ℤ := S.arr.size
    let mi ← minS S.wk
    let ma ← maxS S.wk
    let lo := match mi with
      | ⊤ => 0
      | (k : ℤ) => k / n - 1
    let top := match ma with
      | ⊥ => 0
      | (k : ℤ) => k / n + 1
    let w ← waveFromS S lo top del (blocks S.arr.size S.b) (k₀ + 1) α β
    return (k₀, α, β) :: w

/-! ### Applying the changes -/

/-- One pair, applied to a tails tree. -/
def changeS (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) : Steps (Ordnode ℤ) := do
  tick
  if del then
    let t' ← eraseS α t
    match β with
    | ⊤ => return t'
    | (u : ℤ) => insertS u t'
  else
    let t' ← match β with
      | ⊤ => pure t
      | (u : ℤ) => eraseS u t
    insertS α t'

/-- Apply the pairs to the tails trees. -/
def changesS (del : Bool) : List (ℕ × ℤ × WithTop ℤ) → Array (Ordnode ℤ) → Steps (Array (Ordnode ℤ))
  | [], vs => do tick; return vs
  | r :: rs, vs => do
    tick
    let t ← changeS del r.2.1 r.2.2 (vs.getD r.1 .nil)
    let vs' ← writeA vs r.1 t
    changesS del rs vs'

/-- Apply the pairs to the probe trees: the pair of block `k` changes the profile before block `k + 1` by one on
`[α, β)`. -/
def addRecsS (idx : Array (Option WinNode)) (bt : Array (Ordnode ℤ)) (del : Bool) :
    List (ℕ × ℤ × WithTop ℤ) → Array (Option QTree) → Steps (Array (Option QTree))
  | [], ts => do tick; return ts
  | r :: rs, ts => do
    tick
    match ts.getD (r.1 + 1) none with
    | none => addRecsS idx bt del rs ts
    | some t =>
      let hi := match r.2.2 with
        | ⊤ => t.last
        | (u : ℤ) => u - 1
      let t' ← rangeAddS (winN (idx.getD (r.1 + 1) none)) (bt.getD (r.1 + 1) .nil) r.2.1 hi
        (if del then -1 else 1) t
      let ts' ← writeA ts (r.1 + 1) (some t')
      addRecsS idx bt del rs ts'

/-! ### Phases, assignments, queries -/

/-- One phase: the cell `x` (in range) becomes `new`, where the cell or `new` is empty. -/
def phaseS (S : SqState) (x : ℕ) (new : Option ℤ) : Steps SqState := do
  tick
  let k := x / S.b
  let T := S.vers.getD k .nil
  let old ← cellVals S.arr (k * S.b) S.b
  let arr ← writeA S.arr x new
  let cur ← cellVals arr (k * S.b) S.b
  let ro ← replayS old T []
  let rn ← replayS cur T ro.2
  let del := new.isNone
  let α ← minDiffS (if del then ro.1 else rn.1) (if del then rn.1 else ro.1) rn.2
  let β ← minDiffS (if del then rn.1 else ro.1) (if del then ro.1 else rn.1) rn.2
  let recs ← waveS ⟨S.b, arr, S.idx, S.trees, S.vers, S.wk, S.bt⟩ del (k + 1) α β
  let nd ← mkWin arr (k * S.b) S.b
  let idx ← writeA S.idx (k + 1) (some nd)
  let trees ← addRecsS idx S.bt del recs S.trees
  let vers ← changesS del recs S.vers
  let nb ← buildTreeS (some nd) cur (vers.getD k .nil)
  let trees' ← writeA trees (k + 1) nb.1
  let bt ← writeA S.bt (k + 1) nb.2
  return ⟨S.b, arr, idx, trees', vers, S.wk, bt⟩

/-- `A[x] := y` (no effect for `x ≥ n`). The key of the new value joins `wk` before the first phase, the key of the
old value leaves after the second. -/
def assignS (S : SqState) (x : ℕ) (y : Option ℤ) : Steps SqState := do
  tick
  if x < S.arr.size then
    let n : ℤ := S.arr.size
    let old := S.arr.getD x none
    let wk ← match y with
      | some w => insertS (w * n + x) S.wk
      | none => pure S.wk
    let S0 : SqState := ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩
    let S1 ← if old.isSome then phaseS S0 x none else pure S0
    let S2 ← if y.isSome then phaseS S1 x y else pure S1
    let wk' ← match old with
      | none => pure S2.wk
      | some z =>
        let same := match y with
          | some w => decide (w = z)
          | none => false
        if same then pure S2.wk else eraseS (z * n + x) S2.wk
    return ⟨S2.b, S2.arr, S2.idx, S2.trees, S2.vers, wk', S2.bt⟩
  else return S

/-- The length of a longest increasing subsequence of the cells `0, …, r`: replay the cells after the last whole
block on the tails of the whole blocks. -/
def askS (S : SqState) (r : ℕ) : Steps ℕ := do
  tick
  if S.arr.size ≤ r + 1 then return Ordnode.size (S.vers.getD (blocks S.arr.size S.b) .nil)
  else
    let k := (r + 1) / S.b
    let l ← cellVals S.arr (k * S.b) (r + 1 - k * S.b)
    let p ← replayS l (S.vers.getD k .nil) []
    return Ordnode.size p.1

/-- The length of a longest increasing subsequence of the whole array: the number of tails after the last block. -/
def reportS (S : SqState) : Steps ℕ := do
  tick
  return Ordnode.size (S.vers.getD (blocks S.arr.size S.b) .nil)

/-! ### Preprocessing -/

/-- What preprocessing builds for one block. -/
structure Built where
  nd : WinNode
  tr : Option QTree
  bt : Ordnode ℤ
  after : Ordnode ℤ

/-- Everything that belongs to the `cnt` blocks from number `k + 1` on, `T` being the tails after block `k`. -/
def buildBlocks (A : Array (Option ℤ)) (b : ℕ) : ℕ → ℕ → Ordnode ℤ → Steps (List Built)
  | _, 0, _ => do tick; return []
  | k, cnt + 1, T => do
    tick
    let vs ← cellVals A (k * b) b
    let nd ← mkWin A (k * b) b
    let nb ← buildTreeS (some nd) vs T
    let p ← replayS vs T []
    let r ← buildBlocks A b (k + 1) cnt p.1
    return ⟨nd, nb.1, nb.2, p.1⟩ :: r

/-- Insert the keys of the present values among the `cnt` cells from `i` on. -/
def keysS (A : Array (Option ℤ)) : ℕ → ℕ → Ordnode ℤ → Steps (Ordnode ℤ)
  | _, 0, t => do tick; return t
  | i, cnt + 1, t => do
    tick
    match A.getD i none with
    | some z =>
      let t' ← insertS (z * (A.size : ℤ) + (i : ℤ)) t
      keysS A (i + 1) cnt t'
    | none => keysS A (i + 1) cnt t

/-- Preprocessing with blocks of `b ≥ 1` cells. -/
def initS (b : ℕ) (a : Arr) : Steps SqState := do
  tick
  let A ← toArrayL a
  let bs ← buildBlocks A b 0 (blocks A.size b) .nil
  let nds ← mapL (fun B : Built => some B.nd) bs
  let idx ← toArrayL (none :: nds)
  let trs ← mapL Built.tr bs
  let trees ← toArrayL (none :: trs)
  let afs ← mapL Built.after bs
  let vers ← toArrayL (Ordnode.nil :: afs)
  let bts ← mapL Built.bt bs
  let bt ← toArrayL (Ordnode.nil :: bts)
  let wk ← keysS A 0 A.size .nil
  return ⟨b, A, idx, trees, vers, wk, bt⟩

/-- `⌊√n⌋`, by binary search. -/
def rootS (n : ℕ) : Steps ℕ := do
  tick
  ofPair (bsearch (fun s => decide (n < (s + 1) * (s + 1))) 0 (n + 1))

/-- The structure with blocks of `b` cells. -/
def sqrtAlgB (b : ℕ) : PrefixAlg where
  St := SqState
  build := initS b
  assign := assignS
  ask := askS

end RangeLIS.SqrtAlg

namespace RangeLIS

open Steps SqrtAlg

/-- **The √N structure**: blocks of `⌊√n⌋ + 1` cells. -/
def sqrtAlg : PrefixAlg where
  St := SqState
  build := fun a => do
    tick
    let n ← lenL a
    let s ← rootS n
    initS (s + 1) a
  assign := assignS
  ask := askS

/-- The length of a longest increasing subsequence of the whole array. -/
def sqrtReport : sqrtAlg.St → Steps ℕ := reportS

/-! ### Balanced blocks

An assignment passes `n / b` blocks for `log³ n` steps each and builds one again for `b log² n` steps. The two are
balanced for `b ≈ √(n log n)`. -/

/-- `⌊log₂ n⌋`, by halving. -/
def log2S (n : ℕ) : Steps ℕ := do
  tick
  if n ≤ 1 then return 0
  else
    let r ← log2S (n / 2)
    return r + 1
termination_by n
decreasing_by omega

/-- The balanced block length `⌊√(n L)⌋ + 1`, `L = ⌊log₂ (n + 2)⌋ + 1`. -/
def blockS (n : ℕ) : Steps ℕ := do
  tick
  let l ← log2S (n + 2)
  let s ← rootS (n * (l + 1))
  return s + 1

/-- **The structure with balanced blocks.** -/
def balAlg : PrefixAlg where
  St := SqState
  build := fun a => do
    tick
    let n ← lenL a
    let b ← blockS n
    initS b a
  assign := assignS
  ask := askS

/-- The length of a longest increasing subsequence of the whole array. -/
def balReport : balAlg.St → Steps ℕ := reportS

end RangeLIS
