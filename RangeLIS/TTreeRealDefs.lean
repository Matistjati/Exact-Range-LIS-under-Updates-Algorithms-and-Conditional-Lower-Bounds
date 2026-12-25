import RangeLIS.TTreePos
import RangeLIS.TTreeRebuild

/-!
# The transposed tree over the PRESENT elements (definitions only)

Added 2026-11-11 (agent "ttree-real"), NEEDS REVIEW. Target: AGENT_REVIEW17, "Delta review",
"Target theorem for the next Lean agent". Prose: `research/2026-11-11-transposed-tree/PROOF.md` §3.

This closes the gap D1 of AGENT_REVIEW17: the Lean model of `TTreeDefs.lean` pre-allocates every
key of a run as a leaf slot of `B`. Here the tree has **only the present elements as leaves**;
an assignment deletes a leaf (delete phase, then the leaf is removed: its parent is replaced by
its sibling) and inserts one (a leaf is split, then the insert phase fills the new leaf). Every
node stores its τ-capped POSITION kernel (`posC`, `TTreeDefs.lean`) on the fixed grid `0..n`
(`n = |A|`); there is no key universe, no slot, no `hall`. Rebalancing is an abstract event "rebuild
the subtree at this root path into any shape with the same leaves", so correctness does not depend
on the balancing rule; a rebuild is PROOF.md's: a shape with empty leaves and empty kernels, then
one insert phase per element.

**Objects.**
* `ETree`: a binary tree whose leaves hold an element `(position, value)` or are empty (`none`,
  the transient empty leaf of a phase, or the empty tree). `elems` lists the elements left to
  right; `Ordered`: strictly increasing keys `(value, −position)`; `NoEmpty`: no empty leaf;
  `Clean`: `NoEmpty`, or the empty tree `leaf none` (the array has no present element).
* Stored data: R4's `STree` (`(φ, λ)` at every node and leaf). `PTrue τ n t st`: every node and
  leaf of `t` stores the true kernel of its element set: `φ = kPhi (posC τ pos) n`,
  `λ = kLam (posC τ pos)` on `1..n`, `pos` = its elements in position order (`posSort`).

**Procedures** (they read the shape, the keys of the stored elements and the stored kernels; never
the array, a universe or a true kernel, except at a leaf, whose kernel is computed directly: one
call, as in R4's `treeUpdate`).
* `delT`/`delS` (delete phase): descend to the leaf of key `κ` (at a node: into the child that
  holds an element of key `κ`), make it empty, and recompute every node of the path bottom-up by
  R4's `nodePhi`/`nodeLam` at grid index `x + 1`, fed the node's OLD stored `φ` and the children's
  NEW stored `φ`, read by counting (`cntC`) (`nodeUpd`).
* `rmT`/`rmS` (removal): the parent of the empty leaf is replaced by its sibling (tree and stored
  subtree); every other node keeps its stored kernel.
* `splitT`/`splitS` (split): descend by key comparisons (`goLeft`: left iff `κ` is below the least
  key of the right child) to a leaf `z`; replace it by a node whose children are `z` and a new empty
  leaf, ordered by key; the new node stores `z`'s kernel (copied), the empty leaf the empty kernel.
  The empty tree is not split (the insert phase fills it).
* `insT`/`insS` (insert phase): the leftmost empty leaf gets the element `p`; the path is
  recomputed bottom-up as in the delete phase, at grid index `p.1 + 1`.
* `ttDynStep τ A (x, y)`: `x ≥ n`: nothing. Otherwise delete phase and removal for the old element
  `(x, A[x])` if present, then split and insert phase for `(x, y)` if `y` is present.
* `rebuildAt τ n path sh`: if the subtree at `path` (`false` = left) has exactly `sh.size`
  elements, replace it by `buildBy τ n sh` of its elements: the shape `sh` with empty leaves and
  empty kernels (`emptyE`, `emptyS`), then one insert phase per element in key order (filling the
  leaves left to right). Otherwise nothing (a no-op convention, as `replW` of `TTreeInterleave`).
* `ttDynInit τ A`: the empty tree if `A` has no element, else `buildBy` over the perfectly balanced
  shape `balW` (PROOF.md's rebuild shape) of all elements: preprocessing by insert phases.
* `ttDynRun`: assignments and rebuilds interleaved in any order. `ttDynQuery`: one count at the
  root, `cntC φ_root l (r + 1)`.
* Costs (oracle calls, R4's `nodeCost` per recomputed node, 1 per recomputed leaf): `delCost`,
  `insCost`, `ttDynCost` (one assignment), `buildCost` (a rebuild).
-/

namespace RangeLIS

/-- A tree over elements: a leaf holds one element or is empty (`none`). -/
inductive ETree where
  | leaf : Option Pt → ETree
  | node : ETree → ETree → ETree
  deriving DecidableEq

/-- The elements, left to right. -/
def ETree.elems : ETree → List Pt
  | .leaf o => o.toList
  | .node a b => a.elems ++ b.elems

/-- Keys strictly increase from left to right. -/
def ETree.Ordered (t : ETree) : Prop := (t.elems.map key).Pairwise (· < ·)

/-- The number of empty leaves. -/
def ETree.noneCount : ETree → ℕ
  | .leaf none => 1
  | .leaf (some _) => 0
  | .node a b => a.noneCount + b.noneCount

/-- No empty leaf. -/
def ETree.NoEmpty (t : ETree) : Prop := t.noneCount = 0

/-- No empty leaf, or the empty tree. -/
def ETree.Clean (t : ETree) : Prop := t = .leaf none ∨ t.NoEmpty

/-- Is there an empty leaf? -/
def ETree.hasNone (t : ETree) : Bool := decide (0 < t.noneCount)

/-- Is there an element of key `κ`? -/
def ETree.hasKey (κ : Key) (t : ETree) : Bool := t.elems.any (fun p => decide (key p = κ))

/-- Depth (a leaf has depth 0). -/
def ETree.depth : ETree → ℕ
  | .leaf _ => 0
  | .node a b => max a.depth b.depth + 1

/-- The shape. -/
def ETree.shape : ETree → WTree
  | .leaf _ => .leaf
  | .node a b => .node a.shape b.shape

/-- A list of elements in position order. -/
def posSort (D : List Pt) : List Pt := D.insertionSort (fun p q => p.1 ≤ q.1)

/-- The elements in position order (the argument of `posC`). -/
def ETree.pos (t : ETree) : List Pt := posSort t.elems

/-- `(φ, λ)` is the true τ-capped position kernel of `D` on the grid `1..n`. -/
def KerOK (τ n : ℕ) (D : List Pt) (φ μ : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → φ i = kPhi (posC τ D) n i ∧ μ i = kLam (posC τ D) i

/-- **Every node and leaf stores its true position kernel.** -/
def PTrue (τ n : ℕ) : ETree → STree → Prop
  | .leaf o, .leaf φ μ => KerOK τ n (ETree.leaf o).pos φ μ
  | .node a b, .node φ μ sa sb =>
      KerOK τ n (ETree.node a b).pos φ μ ∧ PTrue τ n a sa ∧ PTrue τ n b sb
  | _, _ => False

/-! ### The procedures -/

/-- A leaf's kernel, computed directly (one oracle call). -/
def leafS (τ n : ℕ) (o : Option Pt) : STree :=
  .leaf (kPhi (posC τ o.toList) n) (kLam (posC τ o.toList))

/-- R4's node procedure at grid index `x + 1`: old stored `φ` of the node, new children. -/
def nodeUpd (τ n x : ℕ) (φ : ℕ → ℕ) (sa sb : STree) : STree :=
  .node (nodePhi τ (cntC φ) (cntC sa.phi) (cntC sb.phi) n (x + 1))
    (nodeLam τ (cntC φ) (cntC sa.phi) (cntC sb.phi) n (x + 1)) sa sb

/-- Its oracle calls. -/
def nodeUpdCost (τ n x : ℕ) (φ : ℕ → ℕ) (sa sb : STree) : ℕ :=
  nodeCost τ (cntC φ) (cntC sa.phi) (cntC sb.phi) n (x + 1)

/-- Delete phase, tree: the leaf of key `κ` becomes empty. -/
def delT (κ : Key) : ETree → ETree
  | .leaf none => .leaf none
  | .leaf (some q) => if key q = κ then .leaf none else .leaf (some q)
  | .node a b =>
      if a.hasKey κ then .node (delT κ a) b
      else if b.hasKey κ then .node a (delT κ b) else .node a b

/-- Delete phase, stored kernels (`x` the position of the deleted element). -/
def delS (τ n : ℕ) (κ : Key) (x : ℕ) : ETree → STree → STree
  | .leaf (some q), s => if key q = κ then leafS τ n none else s
  | .node a b, .node φ μ sa sb =>
      if a.hasKey κ then nodeUpd τ n x φ (delS τ n κ x a sa) sb
      else if b.hasKey κ then nodeUpd τ n x φ sa (delS τ n κ x b sb)
      else .node φ μ sa sb
  | _, s => s

/-- Delete phase, oracle calls. -/
def delCost (τ n : ℕ) (κ : Key) (x : ℕ) : ETree → STree → ℕ
  | .leaf (some q), _ => if key q = κ then 1 else 0
  | .node a b, .node φ _ sa sb =>
      if a.hasKey κ then delCost τ n κ x a sa + nodeUpdCost τ n x φ (delS τ n κ x a sa) sb
      else if b.hasKey κ then delCost τ n κ x b sb + nodeUpdCost τ n x φ sa (delS τ n κ x b sb)
      else 0
  | _, _ => 0

/-- Removal, tree: the parent of the empty leaf is replaced by the leaf's sibling. -/
def rmT : ETree → ETree
  | .leaf o => .leaf o
  | .node a b =>
      if a = .leaf none then b else if b = .leaf none then a
      else if a.hasNone then .node (rmT a) b else .node a (rmT b)

/-- Removal, stored kernels: the sibling's stored subtree replaces the parent's. -/
def rmS : ETree → STree → STree
  | .node a b, .node φ μ sa sb =>
      if a = .leaf none then sb else if b = .leaf none then sa
      else if a.hasNone then .node φ μ (rmS a sa) sb else .node φ μ sa (rmS b sb)
  | _, s => s

/-- The split's routing at a node with right child `b`: left iff `κ` is below `b`'s least key. -/
def goLeft (κ : Key) (b : ETree) : Bool :=
  match b.elems.head? with
  | some q => decide (κ < key q)
  | none => false

/-- Split, tree: the leaf reached by `κ` becomes a node of it and a new empty leaf, by key. -/
def splitT (κ : Key) : ETree → ETree
  | .leaf none => .leaf none
  | .leaf (some z) =>
      if κ < key z then .node (.leaf none) (.leaf (some z)) else .node (.leaf (some z)) (.leaf none)
  | .node a b => if goLeft κ b then .node (splitT κ a) b else .node a (splitT κ b)

/-- Split, stored kernels: the new node copies the leaf's kernel; the empty leaf gets the empty
kernel. -/
def splitS (τ n : ℕ) (κ : Key) : ETree → STree → STree
  | .leaf (some z), .leaf φ μ =>
      if κ < key z then .node φ μ (leafS τ n none) (.leaf φ μ)
      else .node φ μ (.leaf φ μ) (leafS τ n none)
  | .node a b, .node φ μ sa sb =>
      if goLeft κ b then .node φ μ (splitS τ n κ a sa) sb else .node φ μ sa (splitS τ n κ b sb)
  | _, s => s

/-- Insert phase, tree: the leftmost empty leaf gets `p`. -/
def insT (p : Pt) : ETree → ETree
  | .leaf none => .leaf (some p)
  | .leaf (some q) => .leaf (some q)
  | .node a b =>
      if a.hasNone then .node (insT p a) b else if b.hasNone then .node a (insT p b) else .node a b

/-- Insert phase, stored kernels. -/
def insS (τ n : ℕ) (p : Pt) : ETree → STree → STree
  | .leaf none, _ => leafS τ n (some p)
  | .node a b, .node φ μ sa sb =>
      if a.hasNone then nodeUpd τ n p.1 φ (insS τ n p a sa) sb
      else if b.hasNone then nodeUpd τ n p.1 φ sa (insS τ n p b sb)
      else .node φ μ sa sb
  | _, s => s

/-- Insert phase, oracle calls. -/
def insCost (τ n : ℕ) (p : Pt) : ETree → STree → ℕ
  | .leaf none, _ => 1
  | .node a b, .node φ _ sa sb =>
      if a.hasNone then insCost τ n p a sa + nodeUpdCost τ n p.1 φ (insS τ n p a sa) sb
      else if b.hasNone then insCost τ n p b sb + nodeUpdCost τ n p.1 φ sa (insS τ n p b sb)
      else 0
  | _, _ => 0

/-- The state of the structure: the tree and its stored kernels. -/
abbrev TState := ETree × STree

/-- The delete phase on a state. -/
def delPhase (τ n : ℕ) (κ : Key) (x : ℕ) (ts : TState) : TState :=
  (delT κ ts.1, delS τ n κ x ts.1 ts.2)

/-- The removal on a state. -/
def removeE (ts : TState) : TState := (rmT ts.1, rmS ts.1 ts.2)

/-- The split on a state. -/
def splitE (τ n : ℕ) (κ : Key) (ts : TState) : TState := (splitT κ ts.1, splitS τ n κ ts.1 ts.2)

/-- The insert phase on a state. -/
def insPhase (τ n : ℕ) (p : Pt) (ts : TState) : TState := (insT p ts.1, insS τ n p ts.1 ts.2)

/-- After the delete part of `A[x] := y`: delete phase and removal of `(x, A[x])` if present. -/
def ttDynDel (τ : ℕ) (A : Arr) (x : ℕ) (ts : TState) : TState :=
  match get A x with
  | some v => removeE (delPhase τ A.length (key (x, v)) x ts)
  | none => ts

/-- **One assignment `A[x] := y`** (`ttDynStep`): `insPhase ∘ split ∘ remove ∘ delPhase`, each
part skipped when its element is absent; nothing for `x ≥ n`. -/
def ttDynStep (τ : ℕ) (A : Arr) (op : ℕ × Option ℤ) (ts : TState) : TState :=
  if op.1 < A.length then
    match op.2 with
    | some w => insPhase τ A.length (op.1, w) (splitE τ A.length (key (op.1, w)) (ttDynDel τ A op.1 ts))
    | none => ttDynDel τ A op.1 ts
  else ts

/-- Oracle calls of one assignment (both phases). -/
def ttDynCost (τ : ℕ) (A : Arr) (op : ℕ × Option ℤ) (ts : TState) : ℕ :=
  if op.1 < A.length then
    (match get A op.1 with
      | some v => delCost τ A.length (key (op.1, v)) op.1 ts.1 ts.2
      | none => 0) +
    (match op.2 with
      | some w =>
          insCost τ A.length (op.1, w) (splitE τ A.length (key (op.1, w)) (ttDynDel τ A op.1 ts)).1
            (splitE τ A.length (key (op.1, w)) (ttDynDel τ A op.1 ts)).2
      | none => 0)
  else 0

/-! ### Rebuilds -/

/-- A shape with empty leaves. -/
def emptyE : WTree → ETree
  | .leaf => .leaf none
  | .node l r => .node (emptyE l) (emptyE r)

/-- Empty kernels on a shape. -/
def emptyS (τ n : ℕ) : WTree → STree
  | .leaf => leafS τ n none
  | .node l r => .node (kPhi (posC τ []) n) (kLam (posC τ [])) (emptyS τ n l) (emptyS τ n r)

/-- **Build by insert phases** (PROOF.md §3's rebuild): the shape `sh` with empty leaves and empty
kernels, then one insert phase per element of `L`, in order. -/
def buildBy (τ n : ℕ) (sh : WTree) (L : List Pt) : TState :=
  L.foldl (fun ts p => insPhase τ n p ts) (emptyE sh, emptyS τ n sh)

/-- Oracle calls of `buildBy`. -/
def buildCost (τ n : ℕ) (sh : WTree) (L : List Pt) : ℕ :=
  (L.foldl (fun (acc : TState × ℕ) p => (insPhase τ n p acc.1, acc.2 + insCost τ n p acc.1.1 acc.1.2))
    ((emptyE sh, emptyS τ n sh), 0)).2

/-- **Rebuild the subtree at `path`** (`false` = left child) into the shape `sh`, by insert
phases, if `sh` has as many leaves as the subtree has elements; otherwise nothing. -/
def rebuildAt (τ n : ℕ) : List Bool → WTree → ETree → STree → TState
  | [], sh, t, st => if sh.size = t.elems.length then buildBy τ n sh t.elems else (t, st)
  | false :: p, sh, .node a b, .node φ μ sa sb =>
      (.node (rebuildAt τ n p sh a sa).1 b, .node φ μ (rebuildAt τ n p sh a sa).2 sb)
  | true :: p, sh, .node a b, .node φ μ sa sb =>
      (.node a (rebuildAt τ n p sh b sb).1, .node φ μ sa (rebuildAt τ n p sh b sb).2)
  | _ :: _, _, t, st => (t, st)

/-- The perfectly balanced shape with `m` leaves (`⌈m/2⌉` left, `⌊m/2⌋` right; one leaf for
`m ≤ 1`). -/
def balW (m : ℕ) : WTree :=
  if m ≤ 1 then .leaf else .node (balW (m - m / 2)) (balW (m / 2))
termination_by m
decreasing_by all_goals omega

/-- **The initial structure**: the empty tree, or all elements of `A` built by insert phases into
the balanced shape. -/
def ttDynInit (τ : ℕ) (A : Arr) : TState :=
  if keySort (pts A 0 (A.length - 1)) = [] then (.leaf none, leafS τ A.length none)
  else buildBy τ A.length (balW (keySort (pts A 0 (A.length - 1))).length)
    (keySort (pts A 0 (A.length - 1)))

/-! ### Runs and the query -/

/-- An event: an assignment, or a rebuild of the subtree at a root path into a shape. -/
inductive DynEv where
  | asg : ℕ × Option ℤ → DynEv
  | rb : List Bool → WTree → DynEv

/-- The assignments of an event list. -/
def dynOps : List DynEv → List (ℕ × Option ℤ)
  | [] => []
  | .asg op :: es => op :: dynOps es
  | .rb _ _ :: es => dynOps es

/-- **The run**: assignments and rebuilds interleaved in any order; the array and the state. -/
def ttDynRun (τ : ℕ) : Arr → TState → List DynEv → Arr × TState
  | A, ts, [] => (A, ts)
  | A, ts, .asg op :: es => ttDynRun τ (A.set op.1 op.2) (ttDynStep τ A op ts) es
  | A, ts, .rb p sh :: es => ttDynRun τ A (rebuildAt τ A.length p sh ts.1 ts.2) es

/-- **The query**: one count on the root's stored deaths, `#{s ∈ (l, r+1] : φ(s) > r + 1}`. -/
def ttDynQuery (ts : TState) (l r : ℕ) : ℕ := cntC ts.2.phi l (r + 1)

/-- The structure is correct for the array `A`: ordered, clean, its elements are those of `A` in
key order, every node stores its true kernel. -/
def DynInv (τ : ℕ) (A : Arr) (ts : TState) : Prop :=
  ts.1.Ordered ∧ ts.1.Clean ∧ ts.1.elems = keySort (pts A 0 (A.length - 1)) ∧
    PTrue τ A.length ts.1 ts.2

end RangeLIS
