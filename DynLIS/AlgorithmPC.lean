import DynLIS.AlgorithmTree
import DynLIS.PathCopy

/-!
# The algorithm model with path-copying replays (§8 inside §9)

The refinement of `AlgorithmTree.lean` for Lemma 8.1 (PLAN.md §8, P21). **Trusted surface**
(CLAUDE.md rule 1): every definition in this file, and every definition in
`PathCopy.lean`. The statements about it are in `CorrectnessPC.lean`; this file contains
definitions only.

The state is the probe-tree model's `TState` plus one balanced search tree per tails set
(§9 "State": `T_k` in an order-statistic tree; the trees are independent, so step 3 may
change them in place). A phase differs from `phaseT` in step 1 only:
* `replayR` is §9 step 1 literally: two replays by Lemma 8.1 (`treeReplay`), one over the
  old and one over the new contents of block `k₀`, both from the tree of `T_{k₀−1}`, and
  the pair `(α, β)` is read off the symmetric difference of their cancelled change lists.
  It receives that one tree and the block contents (`arr`, `b`); it does not read the
  state's `Finset` tails, and it returns no tree.
* Step 3 also applies every record to the tails trees (`changeTree`: one insert and one
  erase, mirroring `changeSet`).
`phaseR` returns, besides the state, the `phi` count and the repair count of `phaseT`, the
number of successor queries of both replays and the number of nodes they visited, each
summed from the counts the replays return with their trees.

Not refined here: the wave still reads its ranks `g_k(v)` from the `Finset` tails (`stored`),
which the tails trees mirror exactly (`runR_tt`); `count` is still `|T_K|` of the `Finset`.
-/

namespace DynLIS

/-- The model's state: the probe-tree model's state and the tails trees (`tt[k]` holds
`T_k`). -/
structure RState where
  ts : TState
  tt : List (Ordnode ℤ)

/-- Initial state: the tree model's, and a tree for each `T_k`, built by insertions. -/
def initR (A₀ : List ℤ) (b : ℕ) : RState :=
  let ts := initT A₀ b
  { ts, tt := ts.s.tails.map (fun T =>
      (T.sort (· ≤ ·)).foldl (fun t z => Ordnode.insert z t) Ordnode.nil) }

/-- Step 1 of §9 by Lemma 8.1. `T` is the tree of `T_{k₀−1}`. Replays block `k₀`'s old and
new contents on `T`; `up` and `dn` are the values the new replay's result has and the old
one's lacks, and conversely (symmetric difference of the cancelled change lists). `T̂ ∖ T`
is `dn` in the deletion phase and `up` in the insertion phase. Returns the `Replayed` of
`replay` (`calls` = the new replay's steps), the number of successor queries of both
replays, and the number of nodes they visited. -/
def replayR (s : State) (T : Ordnode ℤ) (x : ℕ) (new : Option ℤ) : Replayed × ℕ × ℕ :=
  let s1 := { s with arr := s.arr.set x new }
  let k₀ := x / s.b + 1
  let ro := treeReplay (blk s k₀) T
  let rn := treeReplay (blk s1 k₀) T
  let co := cancel ro.ev
  let cn := cancel rn.ev
  let up := (cn.1 \ co.1) ∪ (co.2 \ cn.2)
  let dn := (co.1 \ cn.1) ∪ (cn.2 \ co.2)
  let del := new.isNone
  let A := if del then dn else up
  let B := if del then up else dn
  let pair : Option (ℤ × WithTop ℤ) :=
    match A.min with
    | ⊤ => none
    | (α : ℤ) => some (α, B.min)
  ({ s := s1, del, k₀, pair, calls := rn.succs }, ro.succs + rn.succs, ro.work + rn.work)

/-- One recorded change of one tails tree, as `changeSet` changes the `Finset`. -/
def changeTree (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) : Ordnode ℤ :=
  if del then
    match β with
    | ⊤ => Ordnode.erase α t
    | (u : ℤ) => Ordnode.insert u (Ordnode.erase α t)
  else
    match β with
    | ⊤ => Ordnode.insert α t
    | (u : ℤ) => Ordnode.insert α (Ordnode.erase u t)

/-- One phase: `phaseT` with `replayR` in place of `replay`, and step 3 also on the tails
trees. Returns the `phi` count, the repair count, the successor queries and the visited
nodes of step 1. -/
def phaseR (rs : RState) (x : ℕ) (new : Option ℤ) : RState × ℕ × ℕ × ℕ × ℕ :=
  let rr := replayR rs.ts.s (rs.tt.getD (x / rs.ts.s.b) Ordnode.nil) x new
  let r := rr.1
  let w := waveT rs.ts.trees r
  let p := apply w
  let q := w.recs.foldl (addRec p.1 w.del) (rs.ts.trees, 0)
  let tt := w.recs.foldl (fun tt c => tt.modify c.1 (changeTree w.del c.2.1 c.2.2)) rs.tt
  ({ ts := { s := p.1, trees := q.1.set r.k₀ (buildTree p.1 r.k₀) }, tt },
    p.2, q.2, rr.2.1, rr.2.2)

/-- An update: as `updateT`, with `phaseR`. -/
def updateR (rs : RState) (x : ℕ) (y : ℤ) : RState :=
  if x < rs.ts.s.arr.length then
    let rs : RState := { rs with ts := { rs.ts with s := { rs.ts.s with W := insert y rs.ts.s.W } } }
    let rs := (phaseR rs x none).1
    let rs := (phaseR rs x (some y)).1
    { rs with ts := { rs.ts with s := { rs.ts.s with W := (vals rs.ts.s.arr).toFinset } } }
  else rs

def runR (rs : RState) (ops : List (ℕ × ℤ)) : RState :=
  ops.foldl (fun rs o => updateR rs o.1 o.2) rs

def reportR (rs : RState) : ℕ := rs.ts.s.count

end DynLIS
