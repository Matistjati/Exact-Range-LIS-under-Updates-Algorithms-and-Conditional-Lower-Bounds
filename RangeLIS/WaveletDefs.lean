import RangeLIS.T12SODefs
import RangeLIS.BlockCapDefs

/-!
# Window queries in `O(log b)`: a wavelet tree over the kernel (definitions only)

Trusted surface. Prose: `results/sqrt-lis/solution/SOLUTION.md`, Corollary 4.5 (the query), §12 (Lemma 12.1 and the
map from ranks to values). Every function returns its steps in the shared cost model (`RangeLIS/CostModel.lean`).

**The static oracle `wBuild`, `wQuery`.** `sKernel` (`StaticDefs.lean`) computes, for an array of `n` cells, the points
`(s, φ(s))`, `s` = position + 1; then `LIS(a[l..r]) = #{s ∈ (l, t] : φ(s) > t}`, `t = min (r + 1) n`. `sBuild` counts
these points with a merge-sort tree and a binary search at every level. Here `φ(1), …, φ(n)` is written as a list (`n + 1`
for a cell without a finite `φ`, `0` for an absent cell) and stored in a **wavelet tree**: a node belongs to an interval
of numbers and to the sublist of the numbers in it; it stores, for every prefix of this sublist, how many of its numbers
lie in the lower half of the interval. "How many of the first `i` numbers are `< t`?" is then one path from the root,
with one array cell read at every level (`wavAsk`). A query of the oracle is two such questions. The tree has `O(n log n)`
numbers, where Corollary 4.5 claims `O(β)` words (by packing bits). This costs one
logarithm in the space of Theorem 11.1 (`Headline/A.lean`).

**The node of a block, `mkWin`**: the block's points sorted by (value, −position) and the oracle of their positions in
this order. It is the node `mkNode` of `BlockCapDefs.lean` with the new oracle.

**The points `Π` of a block, `blockPi`**: the kernel points `(p, q)` of the positions in this order (`t12Pi`), with every
rank replaced by the value of the element of this rank. The block may have equal values and empty cells.
-/

namespace RangeLIS

open Steps

/-! ### The wavelet tree -/

/-- A wavelet tree. `leaf x`: all numbers are `x`. `node mid low l r`: `low[i]` of the first `i` numbers are `< mid`;
these are in `l`, the others in `r`, both in the old order. -/
inductive WavTree where
  | nil
  | leaf (x : ℕ)
  | node (mid : ℕ) (low : Array ℕ) (l r : WavTree)

/-- `c`, and `c` plus the number of elements `< mid` of every nonempty prefix. -/
def lowS (mid : ℕ) : List ℕ → ℕ → Steps (List ℕ)
  | [], c => do tick; return [c]
  | x :: L, c => do
    tick
    let r ← lowS mid L (if x < mid then c + 1 else c)
    return c :: r

/-- The tree of the list `L` of numbers in `[lo, lo + w)`. -/
def wavBuild (lo w : ℕ) (L : List ℕ) : Steps WavTree := do
  tick
  if L.isEmpty then return .nil
  else if w ≤ 1 then return .leaf lo
  else
    let mid := lo + w / 2
    let c ← lowS mid L 0
    let low ← toArrayL c
    let a ← filterL (fun x => decide (x < mid)) L
    let b ← filterL (fun x => decide (mid ≤ x)) L
    let l ← wavBuild lo (w / 2) a
    let r ← wavBuild mid (w - w / 2) b
    return .node mid low l r
termination_by w
decreasing_by all_goals omega

/-- How many of the first `i` numbers are `< t`? -/
def wavAsk : WavTree → ℕ → ℕ → Steps ℕ
  | .nil, _, _ => do tick; return 0
  | .leaf x, i, t => do tick; return if x < t then i else 0
  | .node mid low l r, i, t => do
    tick
    let c := low.getD i 0
    if t ≤ mid then wavAsk l c t
    else
      let q ← wavAsk r (i - c) t
      return c + q

/-! ### The static oracle -/

/-- The partners of the labels `k + 1, …, k + cnt` as a list, from a view with increasing labels: `inf` for a label
without a partner, `0` for a label that is not in the view. -/
def fillS (inf : ℕ) : View → ℕ → ℕ → Steps (List ℕ)
  | _, _, 0 => do tick; return []
  | V, k, cnt + 1 => do
    tick
    match V with
    | [] =>
      let r ← fillS inf [] (k + 1) cnt
      return 0 :: r
    | e :: V' =>
      if e.1 = k + 1 then
        let r ← fillS inf V' (k + 1) cnt
        return e.2.getD inf :: r
      else
        let r ← fillS inf (e :: V') (k + 1) cnt
        return 0 :: r

/-- The oracle: the number of cells and the wavelet tree of `φ(1), …, φ(n)`. -/
structure WIdx where
  n : ℕ
  tree : WavTree

/-- **Build** the oracle of an array. -/
def wBuild (a : Arr) : Steps WIdx := do
  tick
  let n ← lenL a
  let k ← ofPair (sKernel a)
  let L ← fillS (n + 1) k.1 0 n
  let T ← wavBuild 0 (n + 2) L
  return ⟨n, T⟩

/-- **Query** `LIS(a[l..r])` (0-based, inclusive; `0` if `r < l`; `r ≥ n` is read as `n − 1`):
of the `t − l` numbers `φ(l + 1), …, φ(t)`, those that are `> t`. -/
def wQuery (idx : WIdx) (l r : ℕ) : Steps ℕ := do
  tick
  let t := min (r + 1) idx.n
  if l < t then
    let x ← wavAsk idx.tree l (t + 1)
    let y ← wavAsk idx.tree t (t + 1)
    return (t + x) - (y + l)
  else return 0

/-! ### Blocks -/

/-- The window oracle of a block: the keys (value, −position) of its points in increasing order, and the oracle of
their positions in this order. -/
structure WinNode where
  keys : Array Key
  idx : WIdx

/-- The node of the `len` cells from `lo` on. -/
def mkWin (A : Array (Option ℤ)) (lo len : ℕ) : Steps WinNode := do
  tick
  let ps ← cellPts A lo len
  let m ← lenL ps
  let srt ← ofPair (msort keyLe m ps)
  let ks ← mapL key srt
  let ka ← toArrayL ks
  let tr ← mapL (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)) srt
  let ix ← wBuild tr
  return ⟨ka, ix⟩

/-- **The points `Π`** of the block of the `len` cells from `lo` on, as pairs of values: `(p, q)` for ranks becomes
(value of rank `p`, value of rank `q`), ranks from 1. -/
def blockPi (A : Array (Option ℤ)) (lo len : ℕ) : Steps (List (ℤ × ℤ)) := do
  tick
  let ps ← cellPts A lo len
  let m ← lenL ps
  let srt ← ofPair (msort keyLe m ps)
  let tr ← mapL (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)) srt
  let pts ← ofPair (t12Pi tr)
  let ws ← mapL (fun p : Pt => p.2) srt
  let w ← toArrayL ws
  mapL (fun pq : ℕ × ℕ => (w.getD (pq.1 - 1) 0, w.getD (pq.2 - 1) 0)) pts

end RangeLIS
