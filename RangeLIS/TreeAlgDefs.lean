import RangeLIS.SqrtAlgDefs
import RangeLIS.SharedCapTreeDefs
import RangeLIS.BulkStoreDefs
import RangeLIS.ProductIndexDefs

/-!
# The transposed kernel tree with stored points, every operation counted (definitions only)

Trusted surface. Prose: `research/2026-11-11-transposed-tree/PROOF.md` §1, §3 (the tree), `solution/kernel_tree/KERNEL.md`
§4, §5, §9 (one node of a phase). The structure keeps an array of `n` cells under assignments (`none` empties a cell) and
answers `min(LIS(A[l..r]), τ)`. Every function returns its steps (`RangeLIS/CostModel.lean`).

**The state.** A binary tree whose leaves are the present cells in the order of their keys (value, −position). A node
stands for the cells `D` of its leaves. On the grid `0, …, n` (`i ≥ 1` is position `i − 1`) let `C(a, b]` be the longest
increasing subsequence of the cells of `D` at positions `a, …, b − 1`, at most `τ`. The node stores the **kernel** of `C`
(`KS`):
* for each row `s = p + 1`, `p` a position of `D`, its death `φ(s)`, the least `b ≥ s` with `C(s − 1, b] = C(s, b]`
  (`n + 1` if there is none). Then `C(a, b]` is the number of rows `s` in `(a, b]` with `φ(s) > b`;
* the list of the **unmatched columns**, the `r` with `C(0, r − 1] < C(0, r]`. There are at most `τ`.

**The points `(s, φ(s))`** are kept in a search tree over the fixed interval `1, …, n` of rows, which is halved at every
node (`XT`). A part that never had a point is not stored; one that loses its last point stays, with an empty search tree, until
the kernel is made anew. A node of it stores the deaths of its rows in a search tree of numbers
(`Ordnode ℤ` with stored sizes, as in `SqrtAlgDefs.lean`): the row `s` with death `y` is the number `y M + s`, `M = n + 2`.
This replaces the quoted dynamic dominance structure (`DOM2D`): the rows are positions, so nothing has to be
rebalanced over them.

**An assignment** is at most two phases: the old value of the cell leaves, the new one comes (`phase`). A phase descends
to a leaf by key, makes the leaf anew, and on the way back computes the kernel of every node from its old kernel and the
new kernels of its children (`nodeStep`).

**Balance.** A node remembers the number `m` of its cells when it was made and the number of phases `c` that went through it
since. The first node on the way down with `4 (c + 1) > m` is made anew with everything below it (`mkT`), each kernel by the static
oracle. After every `R` assignments the whole structure is made anew from the array; this is needed for the memory only.

**Differences from the prose.** (1) Rebuilds use the static oracle, not insert phases. (2) The dominance structure is the one
above. (3) The unmatched columns are a plain list. (4) A column's match is not searched: whether it is unmatched is one
comparison. (5) Balance is by counting phases, not by weights. (6) Rebuilds of the whole structure.
-/

namespace RangeLIS.TreeAlg

open Steps SqrtAlg

/-- The least `i` in `[lo, hi)` that passes the test `P`, if `P` stays true once it is true; `hi` if none passes. -/
def searchS (P : ℕ → Steps Bool) (lo hi : ℕ) : Steps ℕ := do
  tick
  if h : lo < hi then
    let e ← P ((lo + hi) / 2)
    if e then searchS P lo ((lo + hi) / 2) else searchS P ((lo + hi) / 2 + 1) hi
  else return hi
termination_by hi - lo

/-! ### The points of a kernel -/

/-- Points `(s, y)`, at most one for each row `s` of an interval of rows. A leaf is one row with a point; a node stands for an
interval, its two halves below it, and stores the numbers `y M + s` of all its points. -/
inductive XT where
  | nil
  | leaf (y : ℕ)
  | node (ys : Ordnode ℤ) (l r : XT)

/-- The number for the point `(s, y)`; `s < M`. -/
def code (M y s : ℕ) : ℤ := ((y * M + s : ℕ) : ℤ)

/-- The number of points with `y > b`. -/
def countAll (M b : ℕ) : XT → Steps ℕ
  | .nil => do tick; return 0
  | .leaf y => do tick; return if b < y then 1 else 0
  | .node ys _ _ => do
    tick
    let q ← rankS (code M b (M - 1)) ys
    return Ordnode.size ys - q

/-- The number of points `(s, y)` with `s > a` and `y > b` in the tree over the rows `lo, …, lo + len − 1`. -/
def countX (M a b : ℕ) : XT → ℕ → ℕ → Steps ℕ
  | .nil, _, _ => do tick; return 0
  | .leaf y, lo, _ => do tick; return if a < lo ∧ b < y then 1 else 0
  | .node _ l r, lo, len => do
    tick
    if a < lo + len / 2 then
      let u ← countAll M b r
      let v ← countX M a b l lo (len / 2)
      return u + v
    else countX M a b r (lo + len / 2) (len - len / 2)

/-- The point of row `s`. -/
def getX (s : ℕ) : XT → ℕ → ℕ → Steps (Option ℕ)
  | .nil, _, _ => do tick; return none
  | .leaf y, _, _ => do tick; return some y
  | .node _ l r, lo, len => do
    tick
    if s < lo + len / 2 then getX s l lo (len / 2) else getX s r (lo + len / 2) (len - len / 2)

/-- Take out the point `(s, y)`. -/
def delX (M s y : ℕ) : XT → ℕ → ℕ → Steps XT
  | .nil, _, _ => do tick; return .nil
  | .leaf _, _, _ => do tick; return .nil
  | .node ys l r, lo, len => do
    tick
    let ys' ← eraseS (code M y s) ys
    if s < lo + len / 2 then
      let l' ← delX M s y l lo (len / 2)
      return .node ys' l' r
    else
      let r' ← delX M s y r (lo + len / 2) (len - len / 2)
      return .node ys' l r'

/-- The parts of a node; of an empty tree, three empty parts. -/
def XT.parts : XT → Ordnode ℤ × XT × XT
  | .node ys l r => (ys, l, r)
  | _ => (.nil, .nil, .nil)

/-- Put in the point `(s, y)`; row `s` has none. -/
def insX (M s y : ℕ) (t : XT) (lo len : ℕ) : Steps XT := do
  tick
  if h : len ≤ 1 then return .leaf y
  else
    let ys' ← insertS (code M y s) t.parts.1
    if s < lo + len / 2 then
      let l' ← insX M s y t.parts.2.1 lo (len / 2)
      return .node ys' l' t.parts.2.2
    else
      let r' ← insX M s y t.parts.2.2 (lo + len / 2) (len - len / 2)
      return .node ys' t.parts.2.1 r'
termination_by len
decreasing_by all_goals omega

/-- Put the points `(s, y)` with `s ≤ K < y` in front of `acc`, by increasing row. -/
def crossX (M K : ℕ) : XT → ℕ → ℕ → List (ℕ × ℕ) → Steps (List (ℕ × ℕ))
  | .nil, _, _, acc => do tick; return acc
  | .leaf y, lo, _, acc => do tick; return if lo ≤ K ∧ K < y then (lo, y) :: acc else acc
  | .node ys l r, lo, len, acc => do
    tick
    if K < lo then return acc
    else
      let q ← countAll M K (.node ys l r)
      if q = 0 then return acc
      else
        let A ← crossX M K r (lo + len / 2) (len - len / 2) acc
        crossX M K l lo (len / 2) A

/-- Row `s` had the death `o` (`none`: `s` itself, which is not stored) and gets the death `d ≥ s`. -/
def moveX (M n s : ℕ) (o : Option ℕ) (d : ℕ) (t : XT) : Steps XT := do
  tick
  let t' ← match o with
    | some y => delX M s y t 1 n
    | none => pure t
  if s < d then insX M s d t' 1 n else return t'

/-- A stored kernel: the points `(s, φ(s))` with `φ(s) > s`, and the unmatched columns, increasing. -/
structure KS where
  pts : XT
  unm : List ℕ

/-- `C(a, b]`: the rows `> a` with death `> b`, without those `> b`. -/
def win (n : ℕ) (S : KS) (a b : ℕ) : Steps ℕ := do
  tick
  let x ← countX (n + 2) a b S.pts 1 n
  let y ← countX (n + 2) b b S.pts 1 n
  return x - y

/-! ### A kernel from the cells, by the static oracle -/

/-- The longest increasing subsequence of the cells number `i, …, j` of a node, at most `τ`. -/
def cellWin (τ : ℕ) (ix : SIdx) (i j : ℕ) : Steps ℕ := do
  tick
  if i ≤ j then
    let v ← ofPair (sQuery ix i j)
    return min v τ
  else return 0

/-- The kernel's rows and unmatched columns for the cells number `j, j + 1, …`, which are listed; `pa` holds the positions of
all cells of the node, increasing. -/
def mkRows (τ n : ℕ) (ix : SIdx) (pa : Array ℕ) : ℕ → List Pt → Steps KS
  | _, [] => do tick; return ⟨.nil, []⟩
  | j, p :: ps => do
    tick
    let S ← mkRows τ n ix pa (j + 1) ps
    let i ← searchS (fun i => do
      let x ← cellWin τ ix j i
      let y ← cellWin τ ix (j + 1) i
      return decide (x ≤ y)) j pa.size
    let t ← moveX (n + 2) n (p.1 + 1) none (if i < pa.size then pa.getD i 0 + 1 else n + 1) S.pts
    let u ← if j = 0 then pure 0 else cellWin τ ix 0 (j - 1)
    let v ← cellWin τ ix 0 j
    return ⟨t, if u < v then (p.1 + 1) :: S.unm else S.unm⟩

/-- The kernel of the cells `L`, given in any order. -/
def mkStore (τ n : ℕ) (L : List Pt) : Steps KS := do
  tick
  let m ← lenL L
  let D ← ofPair (msort posLe m L)
  let vs ← mapL (fun p : Pt => some p.2) D
  let ix ← ofPair (sBuild vs)
  let ps ← mapL Prod.fst D
  let pa ← toArrayL ps
  mkRows τ n ix pa 0 D

/-! ### One node of a phase

`k` is the grid index of the cell that leaves or comes, `K = k − 1`, `Q` a window oracle. -/

/-- LOCATE: for the columns `r₁ < r₂ < …` in turn, `D_j` is the least `b ≥ r_j` with
`Q K b + #{i < j : D_i ≤ b} < j + Q r_j b` (`n + 1` if there is none). The tree `seen` holds the numbers for `D_1, …, D_{j−1}`. -/
def locate (n K : ℕ) (Q : ℕ → ℕ → Steps ℕ) : ℕ → List ℕ → Ordnode ℤ → Steps (List ℕ)
  | _, [], _ => do tick; return []
  | j, r :: rs, seen => do
    tick
    let d ← searchS (fun b => do
      let x ← Q K b
      let c ← rankS (code (n + 2) b (n + 1)) seen
      let y ← Q r b
      return decide (x + c < j + 1 + y)) r (n + 1)
    let seen' ← insertS (code (n + 2) d j) seen
    let ds ← locate n K Q (j + 1) rs seen'
    return d :: ds

/-- One side of Theorem Z: the index of the product, from the pairs (column `r > K`, its match `≤ K`) in any order. -/
def mkSide (n K : ℕ) (Q : ℕ → ℕ → Steps ℕ) (cols : List (ℕ × ℕ)) : Steps KP.PIdx := do
  tick
  let m ← lenL cols
  let srt ← ofPair (msort fstLe m cols)
  let rs ← mapL Prod.fst srt
  let ls ← mapL Prod.snd srt
  let ds ← locate n K Q 0 rs .nil
  ofPair (KP.pBuild ls ds)

/-- The columns `r > K` of the lower child with a match `≤ K`, and their matches: the deaths of the rows `≤ K`, and the
unmatched columns (match `0`). -/
def colsLow (n K : ℕ) (c : KS) : Steps (List (ℕ × ℕ)) := do
  tick
  let e ← crossX (n + 2) K c.pts 1 n []
  let f ← filterL (fun e : ℕ × ℕ => decide (e.2 ≤ n)) e
  let g ← mapL (fun e : ℕ × ℕ => (e.2, e.1)) f
  let v ← filterL (fun r => decide (K < r)) c.unm
  let w ← mapL (fun r => (r, 0)) v
  appendL g w

/-- The same for the upper child with the grid reversed (`i` becomes `n − i` for thresholds, `n + 1 − i` for rows and
columns). -/
def colsUp (n K : ℕ) (u : KS) : Steps (List (ℕ × ℕ)) := do
  tick
  let e ← crossX (n + 2) K u.pts 1 n []
  mapL (fun e : ℕ × ℕ => (n + 1 - e.1, n + 1 - e.2)) e

/-- The node's window `(a, b]` after the phase: by Theorem Z on both sides of the cut if it contains `k`, else as before. `c` is
the child with the lower keys, `u` the other one, both after the phase; `old` is the node before it. -/
def newWin (τ n k : ℕ) (I J : KP.PIdx) (old c u : KS) (a b : ℕ) : Steps ℕ := do
  tick
  if a < k ∧ k ≤ b then
    let x ← win n c a (k - 1)
    let y ← win n u (k - 1) b
    let e ← ofPair (KP.pQuery I a b)
    let f ← ofPair (KP.pQuery J (n - b) (n - a))
    return min ((x : ℤ) + (y : ℤ) + max e f).toNat τ
  else win n old a b

/-- New deaths for the listed rows (with their old deaths), by binary search on the new windows `F`. -/
def newRows (n k : ℕ) (F : ℕ → ℕ → Steps ℕ) : List (ℕ × Option ℕ) → XT → Steps XT
  | [], t => do tick; return t
  | (s, o) :: es, t => do
    tick
    let d ← searchS (fun b => do
      let x ← F (s - 1) b
      let y ← F s b
      return decide (x ≤ y)) k (n + 1)
    let t' ← moveX (n + 2) n s o d t
    newRows n k F es t'

/-- The unmatched ones among the listed columns. -/
def newUnm (F : ℕ → ℕ → Steps ℕ) : List ℕ → Steps (List ℕ)
  | [] => do tick; return []
  | r :: rs => do
    tick
    let x ← F 0 (r - 1)
    let y ← F 0 r
    let l ← newUnm F rs
    return if x < y then r :: l else l

/-- The kernel of a node after the phase. Only the rows `s < k` with `φ(s) ≥ k` and the row `k` can get a new death. A column
can only become unmatched if it was, or if it was the death of one of these rows, or if it is `k`. -/
def nodeStep (τ n k : ℕ) (old c u : KS) : Steps KS := do
  tick
  let cl ← colsLow n (k - 1) c
  let I ← mkSide n (k - 1) (win n u) cl
  let cu ← colsUp n (k - 1) u
  let J ← mkSide n (n - (k - 1)) (fun a b => win n c (n - b) (n - a)) cu
  let e ← crossX (n + 2) (k - 1) old.pts 1 n []
  let o ← getX k old.pts 1 n
  let rows ← mapL (fun e : ℕ × ℕ => (e.1, some e.2)) e
  let t ← newRows n k (newWin τ n k I J old c u) ((k, o) :: rows) old.pts
  let ds ← mapL Prod.snd e
  let c1 ← appendL ds old.unm
  let c2 ← filterL (fun r => decide (r ≤ n ∧ r ≠ k)) (o.getD k :: c1)
  let un ← newUnm (newWin τ n k I J old c u) (k :: c2)
  let m ← lenL un
  let srt ← ofPair (msort (fun x y => decide (x ≤ y)) m un)
  return ⟨t, srt⟩

/-! ### The tree -/

/-- A tree over cells. A node has its kernel, the number of its cells when it was made, the number of phases through it
since, the least key of its upper part when it was made, and its two parts. -/
inductive KT where
  | leaf (S : KS) (p : Option Pt)
  | node (S : KS) (m c : ℕ) (q : Key) (l r : KT)

/-- The kernel at the root. -/
def KT.ker : KT → KS
  | .leaf S _ => S
  | .node S _ _ _ _ _ => S

/-- The tree of the cells `L`, given by increasing key (`fuel` at least their number). -/
def mkT (τ n : ℕ) : ℕ → List Pt → Steps KT
  | 0, _ => do tick; return .leaf ⟨.nil, []⟩ none
  | fuel + 1, L => do
    tick
    let S ← mkStore τ n L
    let m ← lenL L
    let a ← takeL (m / 2) L
    let b ← dropL (m / 2) L
    match a, b with
    | p :: a', q :: b' =>
      let l ← mkT τ n fuel (p :: a')
      let r ← mkT τ n fuel (q :: b')
      return .node S m 0 (key q) l r
    | _, _ => return .leaf S L.head?

/-- The cells of a tree, by increasing key, in front of `acc`. -/
def flatT : KT → List Pt → Steps (List Pt)
  | .leaf _ none, acc => do tick; return acc
  | .leaf _ (some p), acc => do tick; return p :: acc
  | .node _ _ _ _ l r, acc => do
    tick
    let A ← flatT r acc
    flatT l A

/-- Put `o` in front of a list. -/
def consO (o : Option Pt) (L : List Pt) : List Pt :=
  match o with
  | some p => p :: L
  | none => L

/-- In a list by increasing key, replace the cell with key `κ`, if there is one, by `o`; `o` has the key `κ`. -/
def editL (κ : Key) (o : Option Pt) : List Pt → Steps (List Pt)
  | [] => do tick; return consO o []
  | p :: L => do
    tick
    if key p < κ then
      let L' ← editL κ o L
      return p :: L'
    else if κ < key p then return consO o (p :: L)
    else return consO o L

/-- Make a tree anew from the cells `L`, with the cell of key `κ` replaced by `o`. -/
def remake (τ n : ℕ) (κ : Key) (o : Option Pt) (L : List Pt) : Steps KT := do
  tick
  let L' ← editL κ o L
  let m ← lenL L'
  mkT τ n m L'

/-- **One phase**: the cell with key `κ` at position `x` leaves (`o = none`) or comes (`o` is this cell). -/
def phase (τ n x : ℕ) (κ : Key) (o : Option Pt) : KT → Steps KT
  | .leaf _ p => do tick; remake τ n κ o (consO p [])
  | .node S m c q l r => do
    tick
    if m < 4 * (c + 1) then
      let L ← flatT (.node S m c q l r) []
      remake τ n κ o L
    else if κ < q then
      let l' ← phase τ n x κ o l
      let S' ← nodeStep τ n (x + 1) S l'.ker r.ker
      return .node S' m (c + 1) q l' r
    else
      let r' ← phase τ n x κ o r
      let S' ← nodeStep τ n (x + 1) S l.ker r'.ker
      return .node S' m (c + 1) q l r'

/-! ### The structure -/

/-- The state: the array, the tree, and the number of assignments since everything was last made anew. -/
structure TreeCap where
  arr : Array (Option ℤ)
  tree : KT
  clock : ℕ

/-- The structure of an array. -/
def fresh (τ : ℕ) (A : Array (Option ℤ)) : Steps TreeCap := do
  tick
  let ps ← cellPts A 0 A.size
  let m ← lenL ps
  let L ← ofPair (msort keyLe m ps)
  let t ← mkT τ A.size m L
  return ⟨A, t, 0⟩

/-- Preprocessing. -/
def tcBuild (τ : ℕ) (a : Arr) : Steps TreeCap := do
  tick
  let A ← toArrayL a
  fresh τ A

/-- The period of the rebuilds of the whole structure. -/
def period (τ n : ℕ) : ℕ := n / (τ + 1) + 1

/-- `A[x] := v` (no effect for `x ≥ n`). -/
def tcAssign (τ : ℕ) (S : TreeCap) (x : ℕ) (v : Option ℤ) : Steps TreeCap := do
  tick
  let old := S.arr.getD x none
  let A ← writeA S.arr x v
  if period τ A.size ≤ S.clock + 1 then fresh τ A
  else if x < A.size then
    let t ← match old with
      | some w => phase τ A.size x (key (x, w)) none S.tree
      | none => pure S.tree
    let t' ← match v with
      | some y => phase τ A.size x (key (x, y)) (some (x, y)) t
      | none => pure t
    return ⟨A, t', S.clock + 1⟩
  else return ⟨A, S.tree, S.clock + 1⟩

/-- `min(LIS(A[l..r]), τ)` (both ends included; `0` for `l > r`): one window of the kernel at the root. -/
def tcQuery (S : TreeCap) (l r : ℕ) : Steps ℕ := do
  tick
  win S.arr.size S.tree.ker l (min (r + 1) S.arr.size)

/-- The structure after the assignments `ops`, applied one by one to the structure of `a₀`. -/
def treeCap (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : TreeCap :=
  ops.foldl (fun S po => (tcAssign τ S po.1 po.2).val) (tcBuild τ a₀).val

/-! ### What is measured over a run -/

/-- One assignment `o`; beside the structure, the steps of all assignments and the steps since everything was last made
anew. -/
def book (τ : ℕ) (Sm : TreeCap × ℕ × ℕ) (o : ℕ × Option ℤ) : TreeCap × ℕ × ℕ :=
  let r := tcAssign τ Sm.1 o.1 o.2
  (r.val, Sm.2.1 + r.cost, if r.val.clock = 0 then r.cost else Sm.2.2 + r.cost)

/-- The run with its book. -/
def booked (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : TreeCap × ℕ × ℕ :=
  ops.foldl (book τ) ((tcBuild τ a₀).val, 0, (tcBuild τ a₀).cost)

/-- The steps of all assignments `ops` together. -/
def tcTotal (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ := (booked τ a₀ ops).2.1

/-- The steps spent on what is stored after the assignments `ops`, since it was last made from an array. The array itself is included:
making the structure anew reads every cell of it. -/
def tcMemory (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ := (booked τ a₀ ops).2.2

end RangeLIS.TreeAlg
