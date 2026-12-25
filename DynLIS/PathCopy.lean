import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.Finset.Basic

/-!
# Persistent search trees and the touched-block replay (Lemma 8.1)

`SOLUTION.md` §8, PLAN.md §8 (P21). **Trusted surface** (CLAUDE.md rule 1): every
definition in this file. It contains definitions only; the proofs are in `PBST.lean` and
`ReplayTree.lean`.

The tree is Mathlib's `Ordnode ℤ` (weight-balanced, size-annotated, `Ordnode.Valid`). Its
operations are pure functions, so an operation never changes its input: a new version shares
every subtree it does not rebuild (path copying). The operations below are Mathlib's
`Ordnode.insert`, `Ordnode.erase` and a successor search, each instrumented to also return
the number of nodes it visits, one per recursive call (the `nil` reached at the bottom
included), counted by the same recursion that builds the result. Each call rebuilds its node
with one `balanceL`/`balanceR` (non-recursive; at most three new nodes, `PBST.lean`).

`treeReplay l T` runs the patience steps `Φ_z`, `z ∈ l`, on the tree `T`: per step one
`succ` query, at most one erase and one insert. It records every insertion and deletion
(the change list) and counts the queries and the visited nodes, all in the same fold that
produces the tree (the `phiFold`/`addRec` pattern of CLAUDE.md rule 1a). `cancel` reduces
the change list to the net change (§8's "cancel duplicates").
-/

namespace DynLIS

/-- The set held by a tree. -/
def tset (t : Ordnode ℤ) : Finset ℤ := t.toList.toFinset

/-- Height: `0` for the empty tree, one more than the taller child otherwise. -/
def hgt : Ordnode ℤ → ℕ
  | .nil => 0
  | .node _ l _ r => max (hgt l) (hgt r) + 1

/-- All non-empty subtrees, the tree itself included. -/
def subtrees : Ordnode ℤ → List (Ordnode ℤ)
  | .nil => []
  | .node s l x r => .node s l x r :: (subtrees l ++ subtrees r)

/-- `t'` shares all but at most `k` of its non-empty subtrees with `t` (as values): a version
built from `t` by path copying, allocating at most `k` nodes. -/
def Shares (t' t : Ordnode ℤ) (k : ℕ) : Prop :=
  ∃ F : List (Ordnode ℤ), F.length ≤ k ∧ ∀ u ∈ subtrees t', u ∈ F ∨ u ∈ subtrees t

/-- Successor query `min {y ∈ t : z ≤ y}` (`best` if none), and the number of nodes visited. -/
def succC (z : ℤ) : Ordnode ℤ → WithTop ℤ → WithTop ℤ × ℕ
  | .nil, best => (best, 1)
  | .node _ l y r, best =>
    if z ≤ y then
      let p := succC z l y
      (p.1, p.2 + 1)
    else
      let p := succC z r best
      (p.1, p.2 + 1)

/-- `Ordnode.insert`, counting the nodes visited. -/
def insertC (x : ℤ) : Ordnode ℤ → Ordnode ℤ × ℕ
  | .nil => (Ordnode.singleton x, 1)
  | .node sz l y r =>
    match cmpLE x y with
    | .lt =>
      let p := insertC x l
      (Ordnode.balanceL p.1 y r, p.2 + 1)
    | .eq => (.node sz l x r, 1)
    | .gt =>
      let p := insertC x r
      (Ordnode.balanceR l y p.1, p.2 + 1)

/-- `Ordnode.splitMin'`, counting the nodes visited. -/
def splitMinC : Ordnode ℤ → ℤ → Ordnode ℤ → (ℤ × Ordnode ℤ) × ℕ
  | .nil, x, r => ((x, r), 1)
  | .node _ ll lx lr, x, r =>
    let p := splitMinC ll lx lr
    ((p.1.1, Ordnode.balanceR p.1.2 x r), p.2 + 1)

/-- `Ordnode.splitMax'`, counting the nodes visited. -/
def splitMaxC : Ordnode ℤ → ℤ → Ordnode ℤ → (Ordnode ℤ × ℤ) × ℕ
  | l, x, .nil => ((l, x), 1)
  | l, x, .node _ rl rx rr =>
    let p := splitMaxC rl rx rr
    ((Ordnode.balanceL l x p.1.1, p.1.2), p.2 + 1)

/-- `Ordnode.glue`, counting the nodes visited by the split. -/
def glueC : Ordnode ℤ → Ordnode ℤ → Ordnode ℤ × ℕ
  | .nil, r => (r, 0)
  | .node sl ll lx lr, .nil => (.node sl ll lx lr, 0)
  | .node sl ll lx lr, .node sr rl rx rr =>
    if sl > sr then
      let p := splitMaxC ll lx lr
      (Ordnode.balanceR p.1.1 p.1.2 (.node sr rl rx rr), p.2)
    else
      let p := splitMinC rl rx rr
      (Ordnode.balanceL (.node sl ll lx lr) p.1.1 p.1.2, p.2)

/-- `Ordnode.erase`, counting the nodes visited. -/
def eraseC (x : ℤ) : Ordnode ℤ → Ordnode ℤ × ℕ
  | .nil => (.nil, 1)
  | .node _ l y r =>
    match cmpLE x y with
    | .lt =>
      let p := eraseC x l
      (Ordnode.balanceR p.1 y r, p.2 + 1)
    | .eq =>
      let p := glueC l r
      (p.1, p.2 + 1)
    | .gt =>
      let p := eraseC x r
      (Ordnode.balanceL l y p.1, p.2 + 1)

/-- State of a tree replay: the working tree, the change list (oldest first; `(true, v)` =
`v` inserted, `(false, v)` = `v` deleted), the number of `succ` queries, the nodes visited. -/
structure TRep where
  t : Ordnode ℤ
  ev : List (Bool × ℤ)
  succs : ℕ
  work : ℕ

/-- One patience step `Φ_z` on the tree: `s := succ(z)`; erase `s` unless `s = ⊤`; insert `z`. -/
def rstep (p : TRep) (z : ℤ) : TRep :=
  let q := succC z p.t ⊤
  match q.1 with
  | ⊤ =>
    let i := insertC z p.t
    { t := i.1, ev := p.ev ++ [(true, z)], succs := p.succs + 1, work := p.work + q.2 + i.2 }
  | (s : ℤ) =>
    let e := eraseC s p.t
    let i := insertC z e.1
    { t := i.1, ev := p.ev ++ [(false, s), (true, z)], succs := p.succs + 1,
      work := p.work + q.2 + e.2 + i.2 }

/-- Lemma 8.1's replay: the patience steps over `l`, from the tree `T` (which is not changed:
it is a value). -/
def treeReplay (l : List ℤ) (T : Ordnode ℤ) : TRep := l.foldl rstep ⟨T, [], 0, 0⟩

/-- Net change of a change list: (inserted, deleted). An event on `v` cancels the opposite
pending event on `v`. -/
def cancel (ev : List (Bool × ℤ)) : Finset ℤ × Finset ℤ :=
  ev.foldl (fun p e =>
    if e.1 then (if e.2 ∈ p.2 then (p.1, p.2.erase e.2) else (insert e.2 p.1, p.2))
    else (if e.2 ∈ p.1 then (p.1.erase e.2, p.2) else (p.1, insert e.2 p.2))) (∅, ∅)

end DynLIS
