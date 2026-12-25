import RangeLIS.SharedCapRun

/-!
# Mutable stores of the transposed tree: tombstone phases and bulk loading (definitions only)

Added 2026-11-18 (agent "bulkstore"), NEEDS REVIEW. Prose: registry entries
`lemma-tt-phase-purge-bound` (`results/range-lis/research/2026-11-18-update-peaks/REPORT.md` §3)
and `lead-bulk-transposed-stores` (`results/range-lis/research/2026-11-18-bulk-stores/REPORT.md`);
the stores are `ODom` (`research/2026-11-10-r4-online-keys/odom.py`) as used by TT's phase
(`research/2026-11-11-transposed-tree/tphase.py`).

A TT node with element set `D` keeps its rows `s = p + 1` (`p` a position of `D`) with their
deaths `φ(s)` in a dominance store (x = row, y = death), plus two ordered sets: its rows (the key
set) and its unmatched columns, and a column map. TT's Lean model (`TTreeRealDefs.lean`) stores
only the functions `(φ, λ)`; this file adds the stores as separate objects.

**Part 1: the store as the phase sees it (`TS`, `tsStep`).** The scapegoat shape of `ODom` is
abstracted away; what is kept is the set of live x's, their y's and the set of tombstones.
`tsStep` transcribes `ODom.insert` and `ODom.delete`:
* `ins x y`: `x` live: a precondition violation (`bad`, state unchanged; `ODom` asserts). A
  tombstone of `x`: revived. Otherwise a **fresh** structural insertion (counted): the only
  place where `ODom` can start a partial (scapegoat) rebuild, at most one, which keeps the live
  and tombstone sets (`keep_dead = True`), so it is not a state change here.
* `del x y`: `x` must be live with `y` stored, else `bad`. `x` becomes a tombstone; if then
  `dead > live` (`ODom`'s test), a **purge** (global rebuild) drops every tombstone (counted).

`phaseOps R R' φ φ' k`: the store operations TT's phase issues at a node whose rows go from `R`
(deaths `φ`) to `R'` (deaths `φ'`) at row `k` (`tphase.py`): first the one membership edit
(`del k (φ k)` if `k` leaves, `ins k (φ' k)` if it enters), then for every other row present in
both whose death changed, in increasing order, the ADJACENT pair `del s (φ s)`, `ins s (φ' s)`.

**Part 2: bulk loading (`odBuild`, `bulkNode`, `bulkGo`).** `odBuild` is `ODom`'s midpoint
construction from points sorted by x: the middle point is the node, the halves its subtrees, the
node's catalog is the merge of its children's catalogs and its own entry `(y, x)`, ordered
lexicographically (`ycLe`). `bulkNode n D φ` installs one TT node from its elements `D` in
POSITION order: the row list, the dominance catalog, the column map (finite deaths `≤ n` sorted
by death, `msort`) and the unmatched columns (one two-pointer scan of the rows against the
column map). `bulkGo n t st` walks TT's tree bottom-up, merging the children's position-sorted
element lists, and installs every node from the stored `φ` of `st`.

**Cost** (SO's counted model, `StaticDefs.lean` header: one step per list cell read by a pass,
arithmetic and comparisons free). `odBuild` charges `3k` (length, take, drop) plus the cells of
its two merges (`≤ 2·|catalog|`) plus 1, and 1 for an empty call. `bulkNode` charges `5k + 1`
for its own passes (row list, map, filter, swap, scan) plus `odBuild`, `msort` and the scan's
cells. `bulkGo` charges the merge of the children's lists plus 1 per node. **Reading the stored
death `φ(s)` of a row is one step** (TT's emitting traversal produces these rows as a list in
position order; the Lean model stores them as a function): this inherits SharedCap's convention
that `rowPhi` readings are not costed procedures.
-/

namespace RangeLIS

/-! ### Part 1: tombstone stores and the operations of one phase -/

/-- A dominance store as a phase sees it: live x's with their y's, and tombstoned x's. -/
structure TS where
  live : Finset ℕ
  tomb : Finset ℕ
  val : ℕ → ℕ

/-- Event counters: global purges, fresh structural insertions, precondition violations. -/
structure TEv where
  purge : ℕ
  fresh : ℕ
  bad : ℕ
  deriving DecidableEq, Repr

/-- A store operation. -/
inductive SOp where
  | ins : ℕ → ℕ → SOp
  | del : ℕ → ℕ → SOp
  deriving DecidableEq, Repr

/-- One operation of `ODom` on the abstract store, with its events. -/
def tsStep (se : TS × TEv) : SOp → TS × TEv
  | .ins x y =>
    if x ∈ se.1.live then (se.1, { se.2 with bad := se.2.bad + 1 })
    else if x ∈ se.1.tomb then
      (⟨insert x se.1.live, se.1.tomb.erase x, Function.update se.1.val x y⟩, se.2)
    else
      (⟨insert x se.1.live, se.1.tomb, Function.update se.1.val x y⟩,
        { se.2 with fresh := se.2.fresh + 1 })
  | .del x y =>
    if x ∈ se.1.live ∧ se.1.val x = y then
      if (se.1.live.erase x).card < (insert x se.1.tomb).card then
        (⟨se.1.live.erase x, ∅, se.1.val⟩, { se.2 with purge := se.2.purge + 1 })
      else (⟨se.1.live.erase x, insert x se.1.tomb, se.1.val⟩, se.2)
    else (se.1, { se.2 with bad := se.2.bad + 1 })

/-- A sequence of operations. -/
def tsRun (se : TS × TEv) (ops : List SOp) : TS × TEv := ops.foldl tsStep se

/-- The rows of a TT node with elements `D`: grid indices `p + 1`. -/
def rowsOf (D : List Pt) : Finset ℕ := (D.map (fun p => p.1 + 1)).toFinset

/-- The rows other than `k`, present before and after, whose death changed. -/
def rewrites (R R' : Finset ℕ) (φ φ' : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  R.filter (fun s => s ≠ k ∧ s ∈ R' ∧ φ s ≠ φ' s)

/-- The membership edit at row `k`. -/
def memOp (R R' : Finset ℕ) (φ φ' : ℕ → ℕ) (k : ℕ) : List SOp :=
  if k ∈ R ∧ k ∉ R' then [.del k (φ k)]
  else if k ∉ R ∧ k ∈ R' then [.ins k (φ' k)] else []

/-- **The operations of one node phase** (`tphase.py`): the membership edit, then one adjacent
delete/insert pair per rewritten row, in increasing row order. -/
def phaseOps (R R' : Finset ℕ) (φ φ' : ℕ → ℕ) (k : ℕ) : List SOp :=
  memOp R R' φ φ' k ++
    ((rewrites R R' φ φ' k).sort (· ≤ ·)).flatMap (fun s => [.del s (φ s), .ins s (φ' s)])

/-- The nodes of one TT phase: walking the tree before (`t`, `st`) and after (`t'`, `st'`) in
parallel (a phase keeps the shape), every node and leaf as `(elements before in position order,
stored φ before, elements after, stored φ after)`. -/
def phaseNodes : ETree → STree → ETree → STree → List (List Pt × (ℕ → ℕ) × List Pt × (ℕ → ℕ))
  | .leaf o, s, .leaf o', s' => [((ETree.leaf o).pos, s.phi, (ETree.leaf o').pos, s'.phi)]
  | .node a b, .node φ _ sa sb, .node a' b', .node φ' _ sa' sb' =>
      ((ETree.node a b).pos, φ, (ETree.node a' b').pos, φ') ::
        (phaseNodes a sa a' sa' ++ phaseNodes b sb b' sb')
  | _, _, _, _ => []

/-- A node of a phase at position `x` satisfies the hypotheses of the store theorem: both
element lists strictly position-sorted, positions `< n`, equal off `x`, `x` absent on one side,
and both stored `φ` true on `1..n`. -/
def PhaseNode (τ n x : ℕ) (q : List Pt × (ℕ → ℕ) × List Pt × (ℕ → ℕ)) : Prop :=
  q.1.Pairwise (fun a b => a.1 < b.1) ∧ q.2.2.1.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ p ∈ q.1, p.1 < n) ∧
    q.1.filter (fun p => decide (p.1 ≠ x)) = q.2.2.1.filter (fun p => decide (p.1 ≠ x)) ∧
    ((∀ p ∈ q.1, p.1 ≠ x) ∨ (∀ p ∈ q.2.2.1, p.1 ≠ x)) ∧
    (∀ i, 1 ≤ i → i ≤ n → q.2.1 i = kPhi (posC τ q.1) n i) ∧
    (∀ i, 1 ≤ i → i ≤ n → q.2.2.2 i = kPhi (posC τ q.2.2.1) n i)

/-! ### Part 2: bulk loading -/

/-- Catalog order on entries `(y, x)`: lexicographic. -/
def ycLe (a b : ℕ × ℕ) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

/-- `ODom`'s primary tree after a bulk load: a node holds its point `(x, y)` (live), its two
subtrees, and its catalog (entries `(y, x)` of its subtree). -/
inductive OD where
  | nil : OD
  | node : ℕ → ℕ → OD → OD → List (ℕ × ℕ) → OD

/-- The catalog of the root. -/
def OD.ys : OD → List (ℕ × ℕ)
  | .nil => []
  | .node _ _ _ _ c => c

/-- The points, in order. -/
def OD.pts : OD → List (ℕ × ℕ)
  | .nil => []
  | .node x y l r _ => l.pts ++ (x, y) :: r.pts

/-- Every catalog is sorted (`ycLe`) and is the set of its subtree's points as `(y, x)`. -/
def OD.CatOK : OD → Prop
  | .nil => True
  | .node x y l r c =>
      c.Pairwise (fun a b => ycLe a b = true) ∧ c.Perm ((l.pts ++ (x, y) :: r.pts).map Prod.swap) ∧
        l.CatOK ∧ r.CatOK

/-- Height (nodes on the longest root path). -/
def OD.height : OD → ℕ
  | .nil => 0
  | .node _ _ l r _ => max l.height r.height + 1

/-- Total catalog length (`S` of the report). -/
def OD.entries : OD → ℕ
  | .nil => 0
  | .node _ _ l r c => l.entries + r.entries + c.length

/-- The store a bulk-loaded tree represents: every point live, no tombstone. -/
def OD.toTS (t : OD) : TS :=
  ⟨(t.pts.map Prod.fst).toFinset, ∅, fun x => ((t.pts.find? (fun e => decide (e.1 = x))).map
    Prod.snd).getD 0⟩

/-- **`ODom`'s bulk load** (midpoint construction) from points sorted by `x`; `(tree, steps)`.
`fuel ≥ |P|` suffices. -/
def odBuild : ℕ → List (ℕ × ℕ) → OD × ℕ
  | 0, _ => (.nil, 1)
  | fuel + 1, P =>
    let k := P.length
    match P.drop (k / 2) with
    | [] => (.nil, 1)
    | e :: rest =>
      let a := odBuild fuel (P.take (k / 2))
      let b := odBuild fuel rest
      let m1 := List.merge a.1.ys [(e.2, e.1)] ycLe
      let c := List.merge m1 b.1.ys ycLe
      (.node e.1 e.2 a.1 b.1 c, a.2 + b.2 + 3 * k + m1.length + c.length + 1)

/-- The stores of one TT node. -/
structure NStore where
  /-- the ordered key set: the rows, increasing -/
  keys : List ℕ
  /-- the dominance store of the points `(row, death)` -/
  dom : OD
  /-- the column map: `(column, owner row)` for every finite death, by column -/
  cmap : List (ℕ × ℕ)
  /-- the unmatched columns, increasing -/
  unm : List ℕ

/-- Death order on `(death, row)` pairs. -/
def fstLe (a b : ℕ × ℕ) : Bool := decide (a.1 ≤ b.1)

/-- The rows of `ks` that are not a column of `cm` (both increasing): one two-pointer scan;
`(rows, steps)`. -/
def unmScan : List ℕ → List (ℕ × ℕ) → List ℕ × ℕ
  | [], _ => ([], 1)
  | r :: ks, [] => let t := unmScan ks []; (r :: t.1, t.2 + 1)
  | r :: ks, c :: cm =>
    if r < c.1 then let t := unmScan ks (c :: cm); (r :: t.1, t.2 + 1)
    else if r = c.1 then let t := unmScan ks cm; (t.1, t.2 + 1)
    else let t := unmScan (r :: ks) cm; (t.1, t.2 + 1)
  termination_by ks cm => ks.length + cm.length

/-- **Install one TT node** from its elements `D` in position order and its stored deaths `φ`;
`(stores, steps)`. -/
def bulkNode (n : ℕ) (D : List Pt) (φ : ℕ → ℕ) : NStore × ℕ :=
  let k := D.length
  let keys := D.map (fun p => p.1 + 1)
  let rows := keys.map (fun s => (s, φ s))
  let T := odBuild k rows
  let fin := (rows.filter (fun e => decide (e.2 ≤ n))).map Prod.swap
  let S := msort fstLe k fin
  let U := unmScan keys S.1
  (⟨keys, T.1, S.1, U.1⟩, T.2 + S.2 + U.2 + 5 * k + 1)

/-- **The stores of a node with elements `D` (position order) are exact** for its true τ-capped
kernel: the key set is its rows; the dominance store holds exactly the points `(row, death)`
with sorted catalogs and no tombstone; the column map is the inverse of the finite deaths
(sorted by column) and agrees with `λ`; the unmatched columns are its columns with `λ = 0`. -/
def NStoreOK (τ n : ℕ) (D : List Pt) (s : NStore) : Prop :=
  s.keys = D.map (fun p => p.1 + 1) ∧
  s.dom.pts = D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1))) ∧ s.dom.CatOK ∧
  s.dom.toTS.live = rowsOf D ∧ s.dom.toTS.tomb = ∅ ∧
  (∀ r ∈ rowsOf D, s.dom.toTS.val r = kPhi (posC τ D) n r) ∧
  (∀ e, e ∈ s.cmap ↔ e.2 ∈ rowsOf D ∧ kPhi (posC τ D) n e.2 = e.1 ∧ e.1 ≤ n) ∧
  s.cmap.Pairwise (fun a b => a.1 ≤ b.1) ∧ (∀ e ∈ s.cmap, kLam (posC τ D) e.1 = e.2) ∧
  (∀ c, c ∈ s.unm ↔ c ∈ rowsOf D ∧ kLam (posC τ D) c = 0) ∧ s.unm.Pairwise (· < ·)

/-- The installed stores of a whole TT tree, node by node. -/
inductive BTree where
  | leaf : NStore → BTree
  | node : NStore → BTree → BTree → BTree

/-- **Install every node of a TT tree** bottom-up: the children's position-sorted element lists
are merged (`posLe`), and each node is installed from its stored `φ`;
`((stores, elements in position order), steps)`. -/
def bulkGo (n : ℕ) : ETree → STree → (BTree × List Pt) × ℕ
  | .leaf o, .leaf φ _ =>
    let s := bulkNode n o.toList φ
    ((.leaf s.1, o.toList), s.2 + 1)
  | .node a b, .node φ _ sa sb =>
    let A := bulkGo n a sa
    let B := bulkGo n b sb
    let D := List.merge A.1.2 B.1.2 posLe
    let s := bulkNode n D φ
    ((.node s.1 A.1.1 B.1.1, D), A.2 + B.2 + D.length + s.2 + 1)
  | _, _ => ((.leaf ⟨[], .nil, [], []⟩, []), 1)

/-- The node stores of a `BTree` paired with the nodes of an `ETree` of the same shape, as
`(elements in position order, stores)`. -/
def BTree.pairs : ETree → BTree → List (List Pt × NStore)
  | .leaf o, .leaf s => [(o.toList, s)]
  | .node a b, .node s sa sb => ((ETree.node a b).pos, s) :: (BTree.pairs a sa ++ BTree.pairs b sb)
  | _, _ => []

/-- **Shared build plus installation** of a subtree with leaves `L` (key order) into the shape
`sh`: the tree and stored kernels of `shBuild`, the installed stores, and the total steps. -/
def shBulk (τ n : ℕ) (sh : WTree) (L : List Pt) : (TState × BTree) × ℕ :=
  let B := shBuild τ n sh L
  let I := bulkGo n B.1.1 B.1.2
  ((B.1, I.1.1), B.2 + I.2)

end RangeLIS
