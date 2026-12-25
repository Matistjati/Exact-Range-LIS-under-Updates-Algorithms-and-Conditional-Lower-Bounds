import RangeLIS.UpdateDefs

/-!
# A static range-LIS oracle as an algorithm (definitions only)

Trusted surface for `static_query_correct`, `sBuild_cost`, `sQuery_cost`, `sBuild_space` and
the standalone product theorems `ant_correct`, `ant_transp`, `ant_cost` (registry `SO`, `MP`).
Prose and proofs: `results/range-lis/solution/static_oracle/STATIC.md` and `PRODUCT.md`; the
working blueprint is `results/range-lis/research/2026-11-14-static-range-lis/BLUEPRINT_1.md`
(the product) and `BLUEPRINT_2.md` (kernel recursion, query, cost). Python mirror with the same
names: `proto.py` there. Added 2026-11-14; reviewed in AGENT_REVIEW19; definitions changed 2026-11-15
in answer to it (D1, D2; see the end of this comment) and reviewed again in AGENT_REVIEW20.

**What is implemented.** A static range-LIS oracle, a weaker form of KS21 Theorem 8 (which
has the same `O(n log² n)` preprocessing and query `O(log n / log log n)`; here `O(log² n)`):
`sBuild a` preprocesses an array (duplicates and absent cells allowed), `sQuery idx l r`
returns `LIS(a[l..r])`. Not Tiskin's proof: no semi-local LCS is involved.

* Sort the present points by key `(value, −position)` (`msort`).
* `kern`: recursion on a KEY split. A node holds the kernel of its elements over the position
  grid, as two *views* (below). The parent's kernel is the (min,+) product of the low half's
  kernel and the high half's kernel, each completed by identity points at the other half's
  positions.
* `ant`: the (min,+) product of two sub-permutations (Tiskin's steady ant), by halving the range
  of the middle index. No compaction: rows, columns and middle indices are LABELS (arbitrary
  increasing naturals), so every step is a filter, a merge or a two-pointer walk.
* `mtBuild`, `mtQuery`: a merge-sort tree over the root kernel; a query is two dominance counts.

**Views.** A sub-permutation is a set of points `(row, col)` with distinct rows and distinct
columns. Its *row view* lists `(row, some col)`, and `(row, none)` for a row without a point,
by increasing row; its *col view* lists `(col, some row)` / `(col, none)` by increasing column.
`rsum V i k` and `csum V i k` both count the points with `row ≥ i` and `col < k`.

**The unit of cost.** Every function returns `(value, steps)`. The step expression is
instrumentation: its own arithmetic (e.g. the `A.length` in a charge) is not counted. The
definitions are read call by value, as written: each `let` is evaluated once, and no definition
evaluates the same call or the same list pass twice (since 2026-11-15: `adv` and `mtQuery` bind
their recursive call; `msort`, `kern`, `mtBuild`, `sBuild` bind the list length, `mtBuild` the
`drop`; `ant`'s base case binds `firstSome`). Charged:
* One step per list cell read by a linear pass (`length`, `filter`, `map`, `merge`, `reverse`,
  `take`, `drop`, `zipIdx`, `filterMap`, `find?`, `List.toArray`), charged by the definition
  that makes the pass, in the same expression. **A charge `c * m` (`m` a length) pays for passes
  that read at most `c * m` cells in total**; at most `c` passes over lists of length `≤ m`
  (per-definition table: `HANDOFF_static_fix19.md`). The `+ 1` of a call of `adv`, `ant`,
  `msort`, `kern`, `mtBuild`, `mtQuery`, `sPts`, `sBuild`, `sQuery` pays for its `O(1)` work,
  including passes over lists of length `≤ 1` in base cases. `rowPass`, `colPass`, `sKernel`,
  the empty case of `rowGo`/`colGo` and the last call of `bsearch` charge nothing for their own
  `O(1)` work: at most 4 steps per non-empty `ant` call, which charges at least 9. A strict
  recount (every call and every list cell) is 1.04–1.08 × the count for 16 ≤ n ≤ 2048
  (`review20_witnesses/Strict20.out`).
* Lists are costed by their reference definitions (Lean's runtime substitutes tail-recursive
  versions with up to two passes); arrays by Lean's runtime, where `size` and `getD` are `O(1)`
  (logically an `Array` wraps a `List`).
* One step per call of `adv` and per entry it skips, one per row of `rowGo`/`colGo`, one per
  probe of `bsearch` (`UpdateDefs.lean`; it writes its recursive call twice, `(bsearch …).1`
  and `(bsearch …).2`: read as ONE call, which is how Lean's compiler evaluates it).
* The merge-sort tree stores each node's sorted values as an `Array ℕ` (built by
  `List.toArray`, charged), so `rv.size` and `rv.getD i 0` in `mtQuery` are `O(1)` on Lean's
  own runtime; a query reads two root-to-leaf paths and one binary search per node.

Free: arithmetic and comparisons on naturals and on the unbounded integer keys `(A[p], −p)`;
`Nat.log 2 n` (once per build); `2 ^ d`; `O(1)` list and option operations (`isEmpty`, `head?`,
cons, pattern matching, `Option.map`/`bind`/`getD`). The one uncharged pass: `kern` at fuel `0`
maps over `E` for 1 step; `sKernel` calls `kern` with fuel `|E|`, from which fuel `0` is reached
only with `E = []`.

Added 2026-11-14. Definitions changed 2026-11-15 after AGENT_REVIEW19 (D1, D2):
`let` bindings (D1), `MTree.node` stores an `Array` (D2), and the charges of `sPts`, `msort`,
`mtBuild`, `sKernel`, `sBuild` raised to cover every pass (diff: `HANDOFF_static_fix19.md`).
-/

namespace RangeLIS

/-- A row view or a col view: `(label, partner)`. -/
abbrev View := List (ℕ × Option ℕ)

/-- A view with a tag (`true` = "hi"): `(label, isHi, partner)`. -/
abbrev TView := List (ℕ × Bool × Option ℕ)

/-- `c < k`, false for `none` (a missing column is `+∞`). -/
def oLt (o : Option ℕ) (k : ℕ) : Bool :=
  match o with
  | some c => decide (c < k)
  | none => false

/-- `i ≤ r`, false for `none` (a missing row is `−∞`). -/
def oGe (o : Option ℕ) (i : ℕ) : Bool :=
  match o with
  | some r => decide (i ≤ r)
  | none => false

/-- Points of a row view with `row ≥ i` and `col < k`. -/
def rsum (V : View) (i k : ℕ) : ℕ := (V.filter (fun e => decide (i ≤ e.1) && oLt e.2 k)).length

/-- Points of a col view with `row ≥ i` and `col < k`. -/
def csum (V : View) (i k : ℕ) : ℕ := (V.filter (fun e => decide (e.1 < k) && oGe e.2 i)).length

/-- `v` is the (min,+) product of `A` (row view: rows × middle) and `B` (col view: columns ×
middle) at `(i, k)`: `v = min_j A^Σ(i, j) + B^Σ(j, k)`. -/
def MinPlusAt (A B : View) (i k v : ℕ) : Prop :=
  (∀ j, v ≤ rsum A i j + csum B j k) ∧ ∃ j, v = rsum A i j + csum B j k

/-! ### Small list helpers -/

/-- Merge two label-sorted lists by label. -/
def mergeL {α : Type} (xs ys : List (ℕ × α)) : List (ℕ × α) :=
  List.merge xs ys (fun a b => decide (a.1 ≤ b.1))

/-- Tag every entry of a view. -/
def tagV (b : Bool) (V : View) : TView := V.map (fun e => (e.1, b, e.2))

/-- The same labels, no points. -/
def blank (V : View) : View := V.map (fun e => (e.1, none))

/-- The identity on the labels of `V`: a point `(x, x)` for every label. -/
def diagV (V : View) : View := V.map (fun e => (e.1, some e.1))

/-- The label of the first entry that has a partner. -/
def firstSome (V : View) : Option ℕ := (V.find? (fun e => e.2.isSome)).map Prod.fst

/-- The label at the head of a tagged view. -/
def headL (ys : TView) : Option ℕ := ys.head?.map Prod.fst

/-! ### The ant

Rows are tagged lo/hi, columns are tagged lo/hi; lo rows are matched to lo columns only, hi
rows to hi columns only. With `δ(i,k) = #{active columns < k} − #{lo rows ≥ i}`
(BLUEPRINT_1 §P6) the product keeps the lo points where `δ ≤ 0` and the hi points where
`δ ≥ 0`, and adds a point at every corner of the boundary. -/

/-- Is the column `e = (c, hi, ρ)` active when the processed rows are those `≥ t`?
A lo column: its row is processed. A hi column: it is unmatched, or its row is not processed. -/
def colAct (t : ℕ) (e : ℕ × Bool × Option ℕ) : Bool :=
  match e.2.2 with
  | none => e.2.1
  | some p => if e.2.1 then decide (p < t) else decide (t ≤ p)

/-- Is the row `e = (r, hi, c)` active when the processed columns are those `< t`?
A hi row: its column is processed. A lo row: it is unmatched, or its column is not processed. -/
def rowAct (t : ℕ) (e : ℕ × Bool × Option ℕ) : Bool :=
  match e.2.2 with
  | none => !e.2.1
  | some p => if e.2.1 then decide (p < t) else decide (t ≤ p)

/-- Move the pointer: skip inactive entries, pass `need` active ones, stop in front of the next
active one. Returns the rest and the steps (1 + the number of entries skipped). -/
def adv (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) : TView → ℕ → TView × ℕ
  | [], _ => ([], 1)
  | e :: ys, need =>
    if act t e then
      match need with
      | 0 => (e :: ys, 1)
      | need + 1 =>
        let r := adv act t ys need
        (r.1, r.2 + 1)
    else
      let r := adv act t ys need
      (r.1, r.2 + 1)

/-- The partner column `c` lies before the column pointer. -/
def passedLt (c : Option ℕ) (ys : TView) : Bool :=
  match c, ys with
  | none, _ => false
  | some _, [] => true
  | some c, e :: _ => decide (c < e.1)

/-- The partner row `ρ` lies before the row pointer (the pointer moves down the labels). -/
def passedGt (ρ : Option ℕ) (xs : TView) : Bool :=
  match ρ, xs with
  | none, _ => false
  | some _, [] => true
  | some ρ, e :: _ => decide (e.1 < ρ)

/-- The row pass. `xs`: tagged rows by DECREASING label; `ys`: the columns not yet passed.
Each row keeps its column, or moves to the column under the pointer. -/
def rowGo : TView → TView → View × ℕ
  | [], _ => ([], 0)
  | (r, hi, c) :: xs, ys =>
    let moved := (passedLt c ys == hi)
    let a := adv colAct r ys (if moved then 1 else 0)
    let rest := rowGo xs a.1
    ((r, if moved then headL ys else c) :: rest.1, rest.2 + a.2 + 1)

/-- The row view of the product from the tagged row view `X` and tagged col view `Y`. -/
def rowPass (X Y : TView) : View × ℕ :=
  let xs := X.reverse
  let a := adv colAct (match xs with | [] => 0 | e :: _ => e.1 + 1) Y 0
  let g := rowGo xs a.1
  (g.1.reverse, a.2 + g.2 + 2 * X.length)

/-- The column pass, the mirror image. `ys`: tagged columns by increasing label; `xs`: the rows
not yet passed, by DECREASING label. -/
def colGo : TView → TView → View × ℕ
  | [], _ => ([], 0)
  | (c, hi, ρ) :: ys, xs =>
    let moved := (passedGt ρ xs != hi)
    let a := adv rowAct (c + 1) xs (if moved then 1 else 0)
    let rest := colGo ys a.1
    ((c, if moved then headL xs else ρ) :: rest.1, rest.2 + a.2 + 1)

/-- The col view of the product from the tagged row view `X` and tagged col view `Y`. -/
def colPass (X Y : TView) : View × ℕ :=
  let a := adv rowAct 0 X.reverse 0
  let g := colGo Y a.1
  (g.1, a.2 + g.2 + X.length)

/-- **The (min,+) product of two sub-permutations.** `A`: row view of the left factor
(`(row, middle)`); `B`: col view of the right factor (`(column, middle)`); every middle index in
`[lo, lo + 2^d)`. Returns the row view and the col view of the product, and the steps.
A left factor without rows or a right factor without columns gives no points; at `d = 0` there
is at most one point; otherwise split the middle range in two, multiply the halves, and let the
ant combine them. Entries without a middle index (`none`) go to the hi half of `A` and to the lo
half of `B`, where they stay without a partner. -/
def ant : ℕ → ℕ → View → View → (View × View) × ℕ
  | 0, _, A, B =>
    if A.isEmpty || B.isEmpty then ((blank A, blank B), A.length + B.length + 1)
    else
      let fA := firstSome A
      let fB := firstSome B
      ((A.map (fun e => (e.1, e.2.bind (fun _ => fB))),
        B.map (fun e => (e.1, e.2.bind (fun _ => fA)))),
       2 * (A.length + B.length) + 1)
  | d + 1, lo, A, B =>
    if A.isEmpty || B.isEmpty then ((blank A, blank B), A.length + B.length + 1)
    else
      let h := lo + 2 ^ d
      let pl := ant d lo (A.filter (fun e => oLt e.2 h)) (B.filter (fun e => !oGe e.2 h))
      let ph := ant d h (A.filter (fun e => !oLt e.2 h)) (B.filter (fun e => oGe e.2 h))
      let X := mergeL (tagV false pl.1.1) (tagV true ph.1.1)
      let Y := mergeL (tagV false pl.1.2) (tagV true ph.1.2)
      let R := rowPass X Y
      let K := colPass X Y
      ((R.1, K.1), pl.2 + ph.2 + R.2 + K.2 + 4 * (A.length + B.length) + 1)

/-! ### Sorting and the points of an array -/

/-- Merge sort with a step count; `fuel ≥ L.length` suffices. -/
def msort {α : Type} (le : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0, L => (L, 1)
  | fuel + 1, L =>
    let n := L.length
    if n ≤ 1 then (L, 1)
    else
      let a := msort le fuel (L.take (n / 2))
      let b := msort le fuel (L.drop (n / 2))
      (List.merge a.1 b.1 le, a.2 + b.2 + 3 * n + 1)

/-- Key order on points, as a Boolean. -/
def keyLe (p q : Pt) : Bool := decide (key p ≤ key q)

/-- The present points of the array in position order, in one pass. -/
def sPts (a : Arr) : List Pt × ℕ :=
  (a.zipIdx.filterMap (fun x => x.1.map (fun v => (x.2, v))), 2 * a.length + 1)

/-! ### The kernel of a key-sorted list of elements -/

/-- `E`: the grid labels (position + 1) of the elements, in KEY order. Returns the row view
`(s, φ(s))` and the col view `(b, λ(b))` of their kernel over the position grid, both over the
sorted labels. `fuel ≥ E.length` suffices; `d` with every label `< 2^d`. -/
def kern : ℕ → ℕ → List ℕ → (View × View) × ℕ
  | 0, _, E => ((E.map (fun s => (s, none)), E.map (fun s => (s, none))), 1)
  | fuel + 1, d, E =>
    let n := E.length
    if n ≤ 1 then ((E.map (fun s => (s, none)), E.map (fun s => (s, none))), 1)
    else
      let c := kern fuel d (E.take (n / 2))
      let u := kern fuel d (E.drop (n / 2))
      let p := ant d 0 (mergeL c.1.1 (diagV u.1.1)) (mergeL u.1.2 (diagV c.1.2))
      (p.1, c.2 + u.2 + p.2 + 5 * n + 1)

/-! ### The counting structure -/

/-- A merge-sort tree over points `(row, value)` by increasing row. `node sp rv l r`: `sp` is
the least row of `r`, `rv` the sorted values of `r`, stored as an ARRAY (`O(1)` access). -/
inductive MTree where
  | nil : MTree
  | leaf (s v : ℕ) : MTree
  | node (sp : ℕ) (rv : Array ℕ) (l r : MTree) : MTree

/-- Build the tree; also returns the sorted values of all its points. `fuel ≥ P.length`. -/
def mtBuild : ℕ → List (ℕ × ℕ) → (MTree × List ℕ) × ℕ
  | 0, _ => ((MTree.nil, []), 1)
  | fuel + 1, P =>
    match P with
    | [] => ((MTree.nil, []), 1)
    | [p] => ((MTree.leaf p.1 p.2, [p.2]), 1)
    | _ =>
      let n := P.length
      let Q := P.drop (n / 2)
      let L := mtBuild fuel (P.take (n / 2))
      let R := mtBuild fuel Q
      ((MTree.node ((Q.head?.map Prod.fst).getD 0) R.1.2.toArray L.1.1 R.1.1,
        List.merge L.1.2 R.1.2 (fun x y => decide (x ≤ y))),
       L.2 + R.2 + 4 * n + 1)

/-- `#{(s, v) in the tree : l < s ∧ t < v}`, with the steps. -/
def mtQuery : MTree → ℕ → ℕ → ℕ × ℕ
  | MTree.nil, _, _ => (0, 1)
  | MTree.leaf s v, l, t => (if l < s ∧ t < v then 1 else 0, 1)
  | MTree.node sp rv L R, l, t =>
    if l < sp then
      let b := bsearch (fun i => decide (t < rv.getD i 0)) 0 rv.size
      let q := mtQuery L l t
      ((rv.size - b.1) + q.1, q.2 + b.2 + 1)
    else
      let q := mtQuery R l t
      (q.1, q.2 + 1)

/-! ### Build and query -/

/-- The index: the length of the array and the tree over its kernel. -/
structure SIdx where
  n : ℕ
  tree : MTree

/-- The kernel of the whole array (both views), with the steps. -/
def sKernel (a : Arr) : (View × View) × ℕ :=
  let P := sPts a
  let S := msort keyLe P.1.length P.1
  let E := S.1.map (fun p => p.1 + 1)
  let k := kern E.length (Nat.log 2 a.length + 1) E
  (k.1, P.2 + S.2 + k.2 + 4 * a.length)

/-- **Build.** A row without a point gets the value `n + 1` (`+∞`). -/
def sBuild (a : Arr) : SIdx × ℕ :=
  let n := a.length
  let k := sKernel a
  let V := k.1.1.map (fun e => (e.1, e.2.getD (n + 1)))
  let T := mtBuild V.length V
  (⟨n, T.1.1⟩, k.2 + T.2 + 3 * n + 1)

/-- **Query** `LIS(a[l..r])` (0-based, inclusive; `0` if `r < l`; `r ≥ n` is read as `n − 1`):
`#{s ∈ (l, t] : φ(s) > t}` with `t = min (r+1) n`, as a difference of two dominance counts. -/
def sQuery (idx : SIdx) (l r : ℕ) : ℕ × ℕ :=
  let t := min (r + 1) idx.n
  let x := mtQuery idx.tree l t
  let y := mtQuery idx.tree t t
  (x.1 - y.1, x.2 + y.2 + 1)

end RangeLIS
