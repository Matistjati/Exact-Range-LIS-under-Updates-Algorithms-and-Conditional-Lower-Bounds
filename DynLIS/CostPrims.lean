import DynLIS.PTree
import DynLIS.PathCopy

/-!
# Counted primitives for the cost model (P19)

PLAN.md §9. **Trusted surface** (CLAUDE.md rule 1, NEEDS REVIEW): every definition in this
file. It contains definitions only; the proofs are in `OrdSearch.lean` (search trees) and
`PTreeCost.lean` (probe trees).

Each operation returns its result and its cost, counted by the same recursion that computes
the result (the `phiFold`/`addRec`/`insertC` pattern of rule 1a):
* on an `Ordnode ℤ`, one unit per node visited (the `nil` reached at the bottom included),
  plus, for the two searches, the costs that the evaluated predicate returns;
* on a `PTree`, one unit per node visited, plus `cM` per evaluation of the window function
  `M`. `cM` is the cost of one `M_k(u, v)` query, which Corollary 4.5 answers in `O(log b)`
  by a dominance count on `Π` (that structure is not modelled; its cost is a parameter).
  `umin`/`umax` of a probe-tree node count as `O(1)`: an implementation stores them in the
  node (`rangeAdd` never changes the candidates).

`thrC` is the threshold repair of §6 as the paper runs it: test `m = umax(P)`, then a binary
search (a descent of the breakpoint tree `WT`) for the least breakpoint `c > m` with
`E_L(c) ≤ E_R(c)`. `PTree.thrOf` is the same minimum computed by a filter; Lemma 6.3 makes
the descent find it (`PTreeCost.lean`). `rangeAddC` and `buildC` are `PTree.rangeAdd` and
`PTree.build` with `thrC` in place of `thrOf`. `buildC`'s list slicing (`take`/`drop`) is not
counted: `O(1)` per node with index ranges in an implementation.
-/

namespace DynLIS

/-- `#{x ∈ t : x ≤ u}` by one descent, using the stored subtree sizes; and the nodes
visited. -/
def rankC (u : ℤ) : Ordnode ℤ → ℕ × ℕ
  | .nil => (0, 1)
  | .node _ l y r =>
    if y ≤ u then
      let q := rankC u r
      (Ordnode.size l + 1 + q.1, q.2 + 1)
    else
      let q := rankC u l
      (q.1, q.2 + 1)

/-- `min {x ∈ t : lo ≤ x ∧ p x}` (`⊤` if none) by one descent, correct when `p` is upward
closed on the elements `≥ lo`. The cost is the nodes visited plus the costs `p` returns at
the elements where it is evaluated. -/
def firstC (p : ℤ → Bool × ℕ) (lo : ℤ) : Ordnode ℤ → WithTop ℤ × ℕ
  | .nil => (⊤, 1)
  | .node _ l y r =>
    if y < lo then
      let q := firstC p lo r
      (q.1, q.2 + 1)
    else
      let e := p y
      if e.1 then
        let q := firstC p lo l
        (min q.1 (y : WithTop ℤ), q.2 + e.2 + 1)
      else
        let q := firstC p lo r
        (q.1, q.2 + e.2 + 1)

/-- `max {x ∈ t : lo ≤ x ∧ p x}` (`⊥` if none) by one descent, correct when `p` is downward
closed on the elements `≥ lo`. Cost as for `firstC`. -/
def lastC (p : ℤ → Bool × ℕ) (lo : ℤ) : Ordnode ℤ → WithBot ℤ × ℕ
  | .nil => (⊥, 1)
  | .node _ l y r =>
    if y < lo then
      let q := lastC p lo r
      (q.1, q.2 + 1)
    else
      let e := p y
      if e.1 then
        let q := lastC p lo r
        (max q.1 (y : WithBot ℤ), q.2 + e.2 + 1)
      else
        let q := lastC p lo l
        (q.1, q.2 + e.2 + 1)

/-- The least element (`⊤` if empty), and the nodes visited. -/
def minC : Ordnode ℤ → WithTop ℤ × ℕ
  | .nil => (⊤, 1)
  | .node _ l y _ =>
    let q := minC l
    (min q.1 (y : WithTop ℤ), q.2 + 1)

/-- The greatest element (`⊥` if empty), and the nodes visited. -/
def maxC : Ordnode ℤ → WithBot ℤ × ℕ
  | .nil => (⊥, 1)
  | .node _ _ y r =>
    let q := maxC r
    (max q.1 (y : WithBot ℤ), q.2 + 1)

namespace PTree

/-- `PTree.eval`, counting nodes visited and `cM` for the one `M` evaluation at the leaf. -/
def evalC (M : ℤ → ℤ → ℤ) (cM : ℕ) : PTree → ℤ → ℤ × ℕ
  | leaf u G, v => (G + M u v, cM + 1)
  | node thr tag l r, v =>
    if thr ≤ (v : WithTop ℤ) then
      let q := evalC M cM r v
      (tag + q.1, q.2 + 1)
    else
      let q := evalC M cM l v
      (tag + q.1, q.2 + 1)

/-- `PTree.query`, counted: canonical nodes are evaluated by `evalC`. -/
def queryC (M : ℤ → ℤ → ℤ) (cM : ℕ) : PTree → ℤ → ℤ → ℤ → WithBot ℤ × ℕ
  | leaf u G, l, r', v =>
    if l ≤ u ∧ u ≤ r' then (((G + M u v : ℤ) : WithBot ℤ), cM + 1) else (⊥, 1)
  | node thr tag lt rt, l, r', v =>
    if l ≤ umin lt ∧ umax rt ≤ r' then
      let e := evalC M cM (node thr tag lt rt) v
      (((e.1 : ℤ) : WithBot ℤ), e.2)
    else if r' < umin lt ∨ umax rt < l then (⊥, 1)
    else
      let a := queryC M cM lt l r' v
      let b := queryC M cM rt l r' v
      ((tag : WithBot ℤ) + max a.1 b.1, a.2 + b.2 + 1)

/-- Threshold repair (§6, Lemma 6.4) as the paper runs it: `m = umax(r)` if
`E_L(m) ≤ E_R(m)`, else the least breakpoint `c > m` of the tree `WT` with
`E_L(c) ≤ E_R(c)`, found by `firstC` (`⊤` if none). Children are evaluated by `evalC`. -/
def thrC (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (l r : PTree) : WithTop ℤ × ℕ :=
  let m := umax r
  let a := evalC M cM l m
  let b := evalC M cM r m
  if a.1 ≤ b.1 then ((m : WithTop ℤ), a.2 + b.2)
  else
    let q := firstC (fun c =>
      let a' := evalC M cM l c
      let b' := evalC M cM r c
      (decide (a'.1 ≤ b'.1), a'.2 + b'.2)) (m + 1) WT
    (q.1, a.2 + b.2 + q.2)

/-- `PTree.rangeAdd` with `thrC` in place of `thrOf`; the second component is the cost
(nodes visited plus the repairs' costs). -/
def rangeAddC (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (lo hi δ : ℤ) : PTree → PTree × ℕ
  | leaf u G => (if lo ≤ u ∧ u ≤ hi then leaf u (G + δ) else leaf u G, 1)
  | node thr tag l r =>
    if lo ≤ umin l ∧ umax r ≤ hi then (node thr (tag + δ) l r, 1)
    else if hi < umin l ∨ umax r < lo then (node thr tag l r, 1)
    else
      let pl := rangeAddC M cM WT lo hi δ l
      let pr := rangeAddC M cM WT lo hi δ r
      let th := thrC M cM WT pl.1 pr.1
      (node th.1 tag pl.1 pr.1, pl.2 + pr.2 + th.2 + 1)

/-- `PTree.build` with `thrC` in place of `thrOf`; the second component is the cost. -/
def buildC (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (ps : List (ℤ × ℤ)) :
    Option PTree × ℕ :=
  match ps with
  | [] => (none, 1)
  | [(u, G)] => (some (leaf u G), 1)
  | p :: q :: rest =>
    let a := buildC M cM WT ((p :: q :: rest).take ((rest.length + 2) / 2))
    let b := buildC M cM WT ((p :: q :: rest).drop ((rest.length + 2) / 2))
    match a.1, b.1 with
    | some l, some r =>
      let th := thrC M cM WT l r
      (some (node th.1 0 l r), a.2 + b.2 + th.2 + 1)
    | _, _ => (none, a.2 + b.2 + 1)
termination_by ps.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

end PTree

end DynLIS
