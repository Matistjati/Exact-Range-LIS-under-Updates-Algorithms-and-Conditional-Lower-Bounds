import RangeLIS.TreePivotRateDefs
import RangeLIS.SqrtIndelDefs

/-!
# Range LIS under insertions and deletions at arbitrary positions (definitions only)

Trusted surface. The structures `TT` (`TreeAlgDefs.lean`) and R4, R6 (`TreePivotDefs.lean`) keep an array of a fixed number of cells,
some of them empty, under assignments. Here they are used, unchanged, for a list under insertions and deletions: the elements lie in
their order in an array with gaps, and an operation on the list becomes assignments to the cells it moves.

**The slots.** `2^H` leaves with `s` slots each, under a binary tree of height `H`. A leaf stores its elements; they are in its
first slots. A node stores the number of its elements. A node of height `j` may have at most `2^j (s − j)` elements: a leaf may be
full, higher nodes less so. The whole list has at most `n ≤ 2^H (s − H)` elements.

**Insertion** (`insLay`): go down towards the place of the new element as long as the child on the way has room for one more. If this
reaches a leaf, only its slots change. Otherwise the elements below the node before the child without room are spread evenly
over its leaves (`mkLay`), and all its slots change. **Deletion** (`delLay`): the slots of one leaf change.
An overfull child of height `j` has at least `2^j` elements more than an even distribution gives it, so an insertion changes `O(s H)` slots amortised.

**A query** for the elements number `l` to `r` finds their slots (`findLay`) and asks the array structure.

The greatest length `n` is given; `s` and `H` are computed from it (`slotNums`). All functions return their steps (`RangeLIS/CostModel.lean`).
-/

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg

/-! ### The list and its operations: what has to be computed -/

/-- An operation on a list that may have at most `n` elements. An insertion into a list with `n` elements, and an operation at a
position that does not exist, have no effect. Elements are numbered from 0. -/
def applyOp (n : ℕ) (l : List ℤ) : Op → List ℤ
  | .ins i y => if l.length < n then l.insertIdx i y else l
  | .del i => l.eraseIdx i

/-- The list after the operations `ops`. -/
def applyOps (n : ℕ) (l : List ℤ) (ops : List Op) : List ℤ := ops.foldl (applyOp n) l

/-- LIS of the elements number `l, …, r` of a list, both included (`0` for `l > r`). -/
def listLis (xs : List ℤ) (l r : ℕ) : ℕ := lis ((xs.take (r + 1)).drop l)

/-! ### The slots -/

/-- The tree over the slots; `m` is the number of elements. -/
inductive Lay where
  | leaf (m : ℕ) (xs : List ℤ)
  | node (m : ℕ) (l r : Lay)

def Lay.cnt : Lay → ℕ
  | .leaf m _ => m
  | .node m _ _ => m

/-- Assignments to cells of the array. -/
abbrev Moves := List (ℕ × Option ℤ)

/-- The tree of height `j` for the first `m` elements of a list, evenly distributed; the rest of the list is returned too. -/
def mkLay : ℕ → ℕ → List ℤ → Steps (Lay × List ℤ)
  | 0, m, xs => do
    tick
    let a ← takeL m xs
    let b ← dropL m xs
    return (.leaf m a, b)
  | j + 1, m, xs => do
    tick
    let A ← mkLay j (m / 2) xs
    let B ← mkLay j (m - m / 2) A.2
    return (.node m A.1 B.1, B.2)

/-- The elements of a tree, in front of `acc`. -/
def flatLay : Lay → List ℤ → Steps (List ℤ)
  | .leaf _ xs, acc => do tick; appendL xs acc
  | .node _ l r, acc => do
    tick
    let A ← flatLay r acc
    flatLay l A

/-- Empty the `k` slots from `off` on; in front of `acc`. -/
def blankS : ℕ → ℕ → Moves → Steps Moves
  | _, 0, acc => do tick; return acc
  | off, k + 1, acc => do
    tick
    let r ← blankS (off + 1) k acc
    return (off, none) :: r

/-- Write the elements `xs` into the `k` slots from `off` on and empty the rest; in front of `acc`. -/
def leafS : ℕ → ℕ → List ℤ → Moves → Steps Moves
  | off, k, [], acc => do tick; blankS off k acc
  | off, k, x :: xs, acc => do
    tick
    let r ← leafS (off + 1) (k - 1) xs acc
    return (off, some x) :: r

/-- Write all slots of a tree with `w` leaves, the first slot being `off`; in front of `acc`. -/
def writeLay (s : ℕ) : ℕ → ℕ → Lay → Moves → Steps Moves
  | _, off, .leaf _ xs, acc => do tick; leafS off s xs acc
  | w, off, .node _ l r, acc => do
    tick
    let B ← writeLay s (w / 2) (off + s * (w / 2)) r acc
    writeLay s (w / 2) off l B

/-- Spread the elements of the tree `t` of height `j`, with `w` leaves and `m` elements, evenly, with `y` inserted in front of the
element with number `i`. -/
def spread (s j w off m i : ℕ) (y : ℤ) (t : Lay) : Steps (Lay × Moves) := do
  tick
  let L ← flatLay t []
  let L' ← insL y i L
  let A ← mkLay j (m + 1) L'
  let ws ← writeLay s w off A.1 []
  return (A.1, ws)

/-- Insert `y` in front of the element with number `i` of a tree of height `j` with `w = 2^j` leaves that has room for it. Returns
the new tree and the assignments. -/
def insLay (s : ℕ) (y : ℤ) : ℕ → ℕ → ℕ → ℕ → Lay → Steps (Lay × Moves)
  | _, _, off, i, .leaf m xs => do
    tick
    let xs' ← insL y i xs
    let ws ← leafS off s xs' []
    return (.leaf (m + 1) xs', ws)
  | j, w, off, i, .node m l r => do
    tick
    if i ≤ l.cnt then
      if l.cnt < w / 2 * (s - (j - 1)) then
        let A ← insLay s y (j - 1) (w / 2) off i l
        return (.node (m + 1) A.1 r, A.2)
      else spread s j w off m i y (.node m l r)
    else
      if r.cnt < w / 2 * (s - (j - 1)) then
        let A ← insLay s y (j - 1) (w / 2) (off + s * (w / 2)) (i - l.cnt) r
        return (.node (m + 1) l A.1, A.2)
      else spread s j w off m i y (.node m l r)

/-- Delete the element with number `i`. -/
def delLay (s : ℕ) : ℕ → ℕ → ℕ → Lay → Steps (Lay × Moves)
  | _, off, i, .leaf m xs => do
    tick
    let d ← delL i xs
    let ws ← leafS off s d.2 []
    return (.leaf (m - 1) d.2, ws)
  | w, off, i, .node m l r => do
    tick
    if i < l.cnt then
      let A ← delLay s (w / 2) off i l
      return (.node (m - 1) A.1 r, A.2)
    else
      let A ← delLay s (w / 2) (off + s * (w / 2)) (i - l.cnt) r
      return (.node (m - 1) l A.1, A.2)

/-- The slot of the element with number `i`. -/
def findLay (s : ℕ) : ℕ → ℕ → ℕ → Lay → Steps ℕ
  | _, off, i, .leaf _ _ => do tick; return off + i
  | w, off, i, .node _ l r => do
    tick
    if i < l.cnt then findLay s (w / 2) off i l
    else findLay s (w / 2) (off + s * (w / 2)) (i - l.cnt) r

/-- The cells of a leaf with `k` slots, in front of `acc`. -/
def cellsLeaf : ℕ → List ℤ → Arr → Steps Arr
  | 0, _, acc => do tick; return acc
  | k + 1, [], acc => do tick; let r ← cellsLeaf k [] acc; return none :: r
  | k + 1, x :: xs, acc => do tick; let r ← cellsLeaf k xs acc; return some x :: r

/-- The cells of a tree, in front of `acc`. -/
def cellsLay (s : ℕ) : Lay → Arr → Steps Arr
  | .leaf _ xs, acc => do tick; cellsLeaf s xs acc
  | .node _ l r, acc => do
    tick
    let B ← cellsLay s r acc
    cellsLay s l B

/-- `2^H`. -/
def powS : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | H + 1 => do tick; let w ← powS H; return 2 * w

/-- The list in its slots: the greatest length `n`, the slots `s` of a leaf, the height `H`, `w = 2^H`, and the tree. -/
structure GapSt where
  n : ℕ
  s : ℕ
  H : ℕ
  w : ℕ
  lay : Lay

/-- Put the list `xs` into its slots. -/
def gapBuild (n s H : ℕ) (xs : List ℤ) : Steps GapSt := do
  tick
  let m ← lenL xs
  let w ← powS H
  let A ← mkLay H m xs
  return ⟨n, s, H, w, A.1⟩

/-- The numbers `slotS n` and `slotH n` (`slotNums_spec`): slots of a leaf and height, for lists with at most `n` elements. -/
def slotNums (n : ℕ) : Steps (ℕ × ℕ) := do
  tick
  let L ← digitsS (n + 2)
  let D ← digitsS (n / L)
  return (2 * L, max 1 D)

/-- Put the list `xs` into slots, for lists with at most `n` elements. -/
def gapStart (n : ℕ) (xs : List ℤ) : Steps GapSt := do
  tick
  let q ← slotNums n
  gapBuild n q.1 q.2 xs

/-- One operation: the new state, and the assignments it means for the array. -/
def gapStep (G : GapSt) : Op → Steps (GapSt × Moves)
  | .ins i y => do
    tick
    if G.lay.cnt < G.n ∧ i ≤ G.lay.cnt then
      let A ← insLay G.s y G.H G.w 0 i G.lay
      return (⟨G.n, G.s, G.H, G.w, A.1⟩, A.2)
    else return (G, [])
  | .del i => do
    tick
    if i < G.lay.cnt then
      let A ← delLay G.s G.w 0 i G.lay
      return (⟨G.n, G.s, G.H, G.w, A.1⟩, A.2)
    else return (G, [])

/-- The slots of the elements number `l` and `r`, or of the last one if `r` is too large; `none` if there is no element to ask for. -/
def gapRange (G : GapSt) (l r : ℕ) : Steps (Option (ℕ × ℕ)) := do
  tick
  if l ≤ r ∧ l < G.lay.cnt then
    let p ← findLay G.s G.w 0 l G.lay
    let q ← findLay G.s G.w 0 (min r (G.lay.cnt - 1)) G.lay
    return some (p, q)
  else return none

/-! ### Runs, and what is measured -/

/-- The slots after the operations `ops`. -/
def gapRun (G : GapSt) (ops : List Op) : GapSt := ops.foldl (fun G o => (gapStep G o).val.1) G

/-- All assignments to the array for the operations `ops`. -/
def gapMoves : GapSt → List Op → Moves
  | _, [] => []
  | G, o :: ops => (gapStep G o).val.2 ++ gapMoves (gapStep G o).val.1 ops

/-- The cells of the tree over the slots: at most 4 for a node and 3 for a leaf besides its elements. -/
def Lay.cells : Lay → ℕ
  | .leaf _ xs => 3 + xs.length
  | .node _ l r => 4 + l.cells + r.cells

/-- The numbers used for lists with at most `n` elements: slots of a leaf and height. -/
def slotS (n : ℕ) : ℕ := 2 * lg n

def slotH (n : ℕ) : ℕ := Nat.log 2 (n / lg n) + 1

/-- The number of slots. -/
def slotN (n : ℕ) : ℕ := slotS n * 2 ^ slotH n

/-! ### The capped structure `TT` on the slots -/

open TreeAlg TreePivot

structure TTI where
  gap : GapSt
  cap : TreeCap

/-- The structure for lists with at most `n` elements, started with `xs`. -/
def ttiStart (τ n : ℕ) (xs : List ℤ) : Steps TTI := do
  tick
  let G ← gapStart n xs
  let a ← cellsLay G.s G.lay []
  let C ← tcBuild τ a
  return ⟨G, C⟩

/-- The assignments `ws`, one by one. -/
def tcMoves (τ : ℕ) : TreeCap → Moves → Steps TreeCap
  | C, [] => do tick; return C
  | C, m :: ws => do
    tick
    let C' ← tcAssign τ C m.1 m.2
    tcMoves τ C' ws

def ttiStep (τ : ℕ) (S : TTI) (o : Op) : Steps TTI := do
  tick
  let A ← gapStep S.gap o
  let C ← tcMoves τ S.cap A.2
  return ⟨A.1, C⟩

/-- `min(LIS, τ)` of the elements number `l, …, r`. -/
def ttiQuery (S : TTI) (l r : ℕ) : Steps ℕ := do
  tick
  let R ← gapRange S.gap l r
  match R with
  | none => return 0
  | some pq => tcQuery S.cap pq.1 pq.2

/-- The structure after the operations `ops`. -/
def ttiRun (τ : ℕ) (S : TTI) (ops : List Op) : TTI := ops.foldl (fun S o => (ttiStep τ S o).val) S

/-- The steps of the operations `ops` together. -/
def ttiTotal (τ : ℕ) : TTI → List Op → ℕ
  | _, [] => 0
  | S, o :: ops => (ttiStep τ S o).cost + ttiTotal τ (ttiStep τ S o).val ops

/-- The memory after the operations `ops`: that of `TT` (`tcMemory`: steps spent on what is stored) and the tree over the slots. -/
def ttiMemory (τ n : ℕ) (xs : List ℤ) (ops : List Op) : ℕ :=
  let G := (gapStart n xs).val
  tcMemory τ (cellsLay G.s G.lay []).val (gapMoves G ops) + (gapRun G ops).lay.cells

/-! ### The structure of R4 and R6 on the slots -/

structure TPI (P : PrefixAlg) where
  gap : GapSt
  st : TPState P

/-- Preprocessing for lists with at most `n` elements, for the cap `τ`, the period `R` and pivots at the slots `zs`. -/
def tpiBuild (P : PrefixAlg) (τ R n : ℕ) (zs : List ℕ) (xs : List ℤ) : Steps (TPI P) := do
  tick
  let G ← gapStart n xs
  let a ← cellsLay G.s G.lay []
  let S ← tpBuild P τ R zs a
  return ⟨G, S⟩

/-- The assignments `ws`, one by one. -/
def tpMoves (P : PrefixAlg) (τ : ℕ) : TPState P → Moves → Steps (TPState P)
  | S, [] => do tick; return S
  | S, m :: ws => do
    tick
    let S' ← tpAssign P τ S m.1 m.2
    tpMoves P τ S' ws

def tpiStep (P : PrefixAlg) (τ : ℕ) (S : TPI P) (o : Op) : Steps (TPI P) := do
  tick
  let A ← gapStep S.gap o
  let S' ← tpMoves P τ S.st A.2
  return ⟨A.1, S'⟩

/-- LIS of the elements number `l, …, r`. -/
def tpiQuery (P : PrefixAlg) (S : TPI P) (l r : ℕ) : Steps ℕ := do
  tick
  let R ← gapRange S.gap l r
  match R with
  | none => return 0
  | some pq => tpQuery P S.st pq.1 pq.2

end RangeLIS.Gap
