import RangeLIS.CostModel
import RangeLIS.StaticDefs
import RangeLIS.UpdateDefs

/-!
# The static-block capped structure of R1 and R2, in the shared cost model (definitions only)

Trusted surface. Prose: `solution/RESULT.md` §1 (the fold (1)) and §2 (static blocks). The structure keeps an
array of `n` cells under assignments `A[x] := v` (`v = none` empties a cell) and answers
`min(LIS(A[l..r]), τ)`. Every function returns its steps (`RangeLIS/CostModel.lean`).

* The positions are cut into blocks of `B` cells. A block is a binary tree over its positions (`BlockTree`); a node
  holds the points of its positions: their keys in increasing order, and the static range-LIS oracle `sBuild` of
  the **transposed** sequence (the positions in key order). A window of consecutive keys is then a range of
  indices, and the longest chain in it is one oracle query (`winS`).
* An assignment writes the cell and rebuilds the tree of its block (`bcAssign`).
* A query collects the whole blocks and the canonical nodes at the two ends (`bcPieces`) and folds them from left
  to right (`foldPiece`). The state of the fold is the list `t₁ ≤ t₂ ≤ …` of at most `τ` keys: `t_j` is the least
  key `b` such that the pieces so far have a chain of length `j` with all keys `≤ b`.

**One piece.** With the piece's keys `κ₁ < … < κ_m`, the grid is `0 … 2m + 1`: `0` is "below everything", `2k` is
`κ_k`, and `2k + 1` is the gap above it. An old `t_j` lies in a gap: keys contain
positions, so pieces share no key. The new `t_j` is the least grid index where
the new profile reaches `j` (batched binary search `sRounds`, each round evaluated by divide and conquer on the
rightmost maximum, `sMaxima`); if that index is a key of the piece it is the new `t_j`, and if it is a gap the old
`t_j` stays (`backS`): inside a gap the profile grows only at old keys.

**Differences from the prose.** (1) RESULT §1–§2 search over all keys of the array, kept in a shared tree; the grid
of the piece is enough, so there is no shared tree. (2) The oracle is SO (query `O(log² n)`), not KS21's
Theorem 8 (`O(log n / log log n)`); this changes logarithms only.
**One logarithm** is computed under a single step: the number of rounds in `sPiece`. The rounds that follow take at
least as many steps.
-/

namespace RangeLIS

open Steps

/-! ### The batched fold of one piece, on a grid `0 … N`, for a counted window oracle `Q` -/

/-- Scan the `k` rows `j, j + 1, …` at probe `b`: the rightmost maximum `(score, row)` of `j + Q (key j) b` over
the rows whose key is `≤ b`. Row `0` has key `0`, row `j ≥ 1` the key `t[j − 1]`. -/
def sScan (Q : ℕ → ℕ → Steps ℕ) (t : Array ℕ) (b : ℕ) : ℕ → ℕ → Steps (Option (ℕ × ℕ))
  | 0, _ => do tick; return none
  | k + 1, j => do
    tick
    let r ← sScan Q t b k (j + 1)
    let a := if j = 0 then 0 else t.getD (j - 1) 0
    if a ≤ b then
      let c ← Q a b
      return match r with
        | none => some (j + c, j)
        | some (bv, ba) => if bv < j + c then some (j + c, j) else some (bv, ba)
    else return r

/-- The capped maximum at each of the sorted probes (`fuel` at least their number), on rows `low … high`: the middle probe is scanned, the
others need only the rows on their side of its maximum. -/
def sMaxima (τ : ℕ) (Q : ℕ → ℕ → Steps ℕ) (t : Array ℕ) :
    ℕ → List ℕ → ℕ → ℕ → Steps (List (ℕ × ℕ))
  | 0, _, _, _ => do tick; return []
  | fuel + 1, probes, low, high => do
    tick
    let len ← lenL probes
    let left ← takeL (len / 2) probes
    let rest ← dropL (len / 2) probes
    match rest with
    | [] => return []
    | b :: right =>
      let s ← sScan Q t b (high + 1 - low) low
      let arg := (s.map Prod.snd).getD low
      let best := (s.map Prod.fst).getD 0
      let L ← sMaxima τ Q t fuel left low arg
      let R ← sMaxima τ Q t fuel right arg high
      appendL L ((b, min best τ) :: R)

/-- Drop repetitions from a sorted list. -/
def sDedup : List ℕ → Steps (List ℕ)
  | [] => do tick; return []
  | x :: l => do
    tick
    let r ← sDedup l
    return match r with
      | [] => [x]
      | y :: r' => if x = y then y :: r' else x :: y :: r'

/-- The midpoints of the open intervals, sorted and distinct. -/
def sMids (ivs : List (ℕ × ℕ)) : Steps (List ℕ) := do
  let o ← filterL (fun iv => decide (iv.1 < iv.2)) ivs
  let ms ← mapL (fun iv => (iv.1 + iv.2) / 2) o
  let len ← lenL ms
  let srt ← ofPair (msort (fun x y => decide (x ≤ y)) len ms)
  sDedup srt

/-- The value stored for probe `m` (`0` if absent), by binary search. -/
def sLookup (out : Array (ℕ × ℕ)) (m : ℕ) : Steps ℕ := do
  tick
  let i ← ofPair (bsearch (fun i => decide (m ≤ (out.getD i (0, 0)).1)) 0 out.size)
  let e := out.getD i (0, 0)
  return if i < out.size ∧ e.1 = m then e.2 else 0

/-- Halve the intervals: number `i` belongs to the threshold `i + 1`. -/
def sHalve (out : Array (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → Steps (List (ℕ × ℕ))
  | _, [] => do tick; return []
  | i, iv :: ivs => do
    tick
    let mid := (iv.1 + iv.2) / 2
    let v ← sLookup out mid
    let r ← sHalve out (i + 1) ivs
    return (if iv.1 < iv.2 then (if i + 1 ≤ v then (iv.1, mid) else (mid + 1, iv.2)) else iv) :: r

/-- `k` rounds of the batched binary search. -/
def sRounds (τ : ℕ) (Q : ℕ → ℕ → Steps ℕ) (t : Array ℕ) : ℕ → List (ℕ × ℕ) → Steps (List (ℕ × ℕ))
  | 0, ivs => do tick; return ivs
  | k + 1, ivs => do
    tick
    let ms ← sMids ivs
    let len ← lenL ms
    let out ← sMaxima τ Q t len ms 0 t.size
    let arr ← toArrayL out
    let ivs' ← sHalve arr 0 ivs
    sRounds τ Q t k ivs'

/-- For each threshold `1 … τ`, the least grid index `≤ N` where the new profile reaches it; thresholds that are
not reached are left out. -/
def sPiece (τ N : ℕ) (Q : ℕ → ℕ → Steps ℕ) (t : Array ℕ) : Steps (List ℕ) := do
  tick
  let ivs ← replicateL τ (0, N + 1)
  let r ← sRounds τ Q t (Nat.log 2 (N + 1) + 1) ivs
  let xs ← mapL Prod.fst r
  filterL (fun x => decide (x ≤ N)) xs

/-! ### Nodes and trees of a block -/

/-- A node: the keys of its points, increasing, and the oracle of their positions in key order. -/
structure BlockNode where
  keys : Array Key
  idx : SIdx

/-- The present points of the `len` cells from `lo` on, in position order. -/
def cellPts (A : Array (Option ℤ)) : ℕ → ℕ → Steps (List Pt)
  | _, 0 => do tick; return []
  | lo, len + 1 => do
    tick
    let r ← cellPts A (lo + 1) len
    return match A.getD lo none with
      | some v => (lo, v) :: r
      | none => r

/-- Build a node: collect the points, sort them by key, build the oracle on the positions in this order. -/
def mkNode (A : Array (Option ℤ)) (lo len : ℕ) : Steps BlockNode := do
  tick
  let ps ← cellPts A lo len
  let m ← lenL ps
  let srt ← ofPair (msort keyLe m ps)
  let ks ← mapL key srt
  let ka ← toArrayL ks
  let tr ← mapL (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)) srt
  let ix ← ofPair (sBuild tr)
  return ⟨ka, ix⟩

/-- The binary tree over the positions of a block, a node at every vertex. -/
inductive BlockTree where
  | leaf (nd : BlockNode)
  | node (nd : BlockNode) (l r : BlockTree)

/-- The tree over the `len` cells from `lo` on. -/
def mkTree (A : Array (Option ℤ)) (lo len : ℕ) : Steps BlockTree := do
  tick
  let nd ← mkNode A lo len
  if len ≤ 1 then return .leaf nd
  else
    let l ← mkTree A lo (len / 2)
    let r ← mkTree A (lo + len / 2) (len - len / 2)
    return .node nd l r
termination_by len
decreasing_by all_goals omega

/-- Put the canonical nodes of `[l, r]` in the tree over the `len` cells from `lo` on, in position order, in
front of `acc`. -/
def treePieces : BlockTree → ℕ → ℕ → ℕ → ℕ → List BlockNode → Steps (List BlockNode)
  | .leaf nd, lo, len, l, r, acc => do
    tick
    return if r < lo ∨ lo + len ≤ l then acc else nd :: acc
  | .node nd a b, lo, len, l, r, acc => do
    tick
    if r < lo ∨ lo + len ≤ l then return acc
    else if l ≤ lo ∧ lo + len ≤ r + 1 then return nd :: acc
    else
      let right ← treePieces b (lo + len / 2) (len - len / 2) l r acc
      treePieces a lo (len / 2) l r right

/-! ### The window oracle of a node and the fold over nodes -/

/-- The longest chain of the node's points with keys above grid index `a` and up to grid index `b`, at most `τ`. -/
def winS (τ : ℕ) (nd : BlockNode) (a b : ℕ) : Steps ℕ := do
  tick
  if a / 2 < b / 2 then
    let v ← ofPair (sQuery nd.idx (a / 2) (b / 2 - 1))
    return min v τ
  else return 0

/-- The gap of the grid where the key `x` lies: `2 · #{keys ≤ x} + 1`. -/
def gapS (nd : BlockNode) (x : Key) : Steps ℕ := do
  tick
  let i ← ofPair (bsearch (fun i => decide (x < nd.keys.getD i x)) 0 nd.keys.size)
  return 2 * i + 1

/-- From grid indices back to keys: a key of the piece, or the old step key with the same number. -/
def backS (nd : BlockNode) (old : Array Key) : ℕ → List ℕ → Steps (List Key)
  | _, [] => do tick; return []
  | j, c :: cs => do
    tick
    let r ← backS nd old (j + 1) cs
    return (if c % 2 = 0 then nd.keys.getD (c / 2 - 1) (toLex (0, 0)) else old.getD j (toLex (0, 0))) :: r

/-- Fold one piece into the step keys `t`. -/
def foldPiece (τ : ℕ) (nd : BlockNode) (t : List Key) : Steps (List Key) := do
  tick
  let g ← traverseL (gapS nd) t
  let ga ← toArrayL g
  let cs ← sPiece τ (2 * nd.keys.size + 1) (winS τ nd) ga
  let old ← toArrayL t
  backS nd old 0 cs

/-- Fold the pieces from left to right. -/
def foldPieces (τ : ℕ) : List BlockNode → List Key → Steps (List Key)
  | [], t => do tick; return t
  | nd :: nds, t => do
    tick
    let t' ← foldPiece τ nd t
    foldPieces τ nds t'

/-! ### The structure -/

/-- The state: the array, the block length, one tree per block. -/
structure BlockCap where
  arr : Array (Option ℤ)
  B : ℕ
  blocks : Array BlockTree

/-- The number of cells of block `k` in an array of `n` cells. -/
def blockLen (n B k : ℕ) : ℕ := min B (n - k * B)

/-- The trees of the `cnt` blocks from number `k` on. -/
def mkBlocks (A : Array (Option ℤ)) (B : ℕ) : ℕ → ℕ → Steps (List BlockTree)
  | _, 0 => do tick; return []
  | k, cnt + 1 => do
    tick
    let T ← mkTree A (k * B) (blockLen A.size B k)
    let r ← mkBlocks A B (k + 1) cnt
    return T :: r

/-- Preprocessing (`B ≥ 1`): `⌈n / B⌉` blocks. -/
def bcBuild (B : ℕ) (a : Arr) : Steps BlockCap := do
  tick
  let A ← toArrayL a
  let ts ← mkBlocks A B 0 ((A.size + B - 1) / B)
  let ta ← toArrayL ts
  return ⟨A, B, ta⟩

/-- `A[x] := v` (no effect for `x ≥ n`): write the cell and rebuild its block. -/
def bcAssign (S : BlockCap) (x : ℕ) (v : Option ℤ) : Steps BlockCap := do
  tick
  if x < S.arr.size then
    let A ← writeA S.arr x v
    let T ← mkTree A (x / S.B * S.B) (blockLen A.size S.B (x / S.B))
    let bs ← writeA S.blocks (x / S.B) T
    return ⟨A, S.B, bs⟩
  else return S

/-- The pieces of `[l, r]` in the blocks `k, k + 1, …, k + cnt − 1`, in position order. -/
def bcPieces (S : BlockCap) (l r k : ℕ) : ℕ → List BlockNode → Steps (List BlockNode)
  | 0, acc => do tick; return acc
  | cnt + 1, acc => do
    tick
    let j := k + cnt
    let acc' ← match S.blocks[j]? with
      | some T => treePieces T (j * S.B) (blockLen S.arr.size S.B j) l r acc
      | none => pure acc
    bcPieces S l r k cnt acc'

/-- `min(LIS(A[l..r]), τ)` (both ends included; `0` for `l > r`). -/
def bcQuery (τ : ℕ) (S : BlockCap) (l r : ℕ) : Steps ℕ := do
  tick
  if r < l then return 0
  else
    let ps ← bcPieces S l r (l / S.B) (min (r / S.B + 1) S.blocks.size - l / S.B) []
    let t ← foldPieces τ ps []
    lenL t

/-- The structure after the assignments `ops`, applied one by one to the structure of `a₀`. -/
def blockCap (B : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : BlockCap :=
  ops.foldl (fun S po => (bcAssign S po.1 po.2).val) (bcBuild B a₀).val

end RangeLIS
