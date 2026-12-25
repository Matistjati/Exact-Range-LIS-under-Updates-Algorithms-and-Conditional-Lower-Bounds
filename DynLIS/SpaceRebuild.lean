import DynLIS.PrefixQuery
import DynLIS.AlgorithmC

/-!
# Lemma G: the tails sets as versions of one path-copying tree, with global rebuilding

`results/range-lis/solution/IMPROVEMENT_2.md` §1, **Lemma G** (registry id `range-lis:G`).
This file contains **definitions only**; the statements are in `SpaceRebuildCorrect.lean`.
Every definition here is statement-level, hence trusted surface for those statements.
**Rewritten 2026-11-10 (NEEDS REVIEW) after AGENT_REVIEW11 S1**: the first version kept the
explicit `Finset` tails sets in the state and its update read them
(`review11_witnesses/G_Ghost.lean`).

**The state `VState` holds no tails set.** It has the block size, the array, the probe trees,
the versions (`vers[k]` is the root for `T_k`), the key tree and the breakpoint trees of the
cost model (`AlgorithmC.lean`), and five counters. There is no `tails`, no `W`, no `count`:
the lemma's point is that the versions *replace* the stored sets, and a state that cannot hold
them cannot read them.

* **A phase** (`phaseV`) is the counted phase `phaseC` of `AlgorithmC.lean` with its ghost
  write `apply` removed: step 1 is `replayR` on version `k₀−1`; the wave is `waveC`, whose
  ranks `g_k(v)` are `rankC` descents of the versions and whose searches descend the key tree;
  step 3 is `addRecC` on the probe trees and `gStep` (the counted `changeTreeC`) on root `k`
  alone, by path copying; block `k₀`'s probe tree is rebuilt by `buildTreeC` from version
  `k₀−1`. Those functions take a `State` argument for `b` and `arr`; they are given `coreS v`,
  whose `tails`, `W`, `count` are **empty**. `phaseV_eq_phaseC` (in `SpaceRebuildCorrect.lean`)
  says the result is what `phaseC` computes on any state with the same non-ghost fields.
* **An assignment** (`stepV` = `phase2V ∘ phase1V`) is Lemma P.0's: the right-hand side may be
  absent. The key of a value `y` joins the key tree before phase (i); the displaced key leaves
  after phase (ii) (§9's timing for `W`).
* **One patience pass** (`buildVersions`): the roots `T_0 = ∅, T_1, …, T_K` are produced by
  replaying block `k` on root `k−1` with Lemma 8.1's `treeReplay` and recording the root at
  each block boundary. It reads `arr` and `b` only. Preprocessing (`initV`) is this pass, then
  the probe trees by `buildTreeC` from the versions, the breakpoint trees and the key tree.
* **Rebuild** (`rebuildV`): after every `period` assignments all versions are discarded and
  rebuilt from the current array by the same pass. The probe trees are not rebuilt.
* **Counters.** `alloc`: tree nodes allocated for the versions since the last (re)build, the
  build included, **charged at 3 nodes per node visited** by the operations that built the
  stored versions (`insertC`/`eraseC` rebuild each visited node with one `balanceL`/`balanceR`,
  at most three new nodes; `PathCopy.lean`). The visit counts are returned by the very calls
  whose trees are stored (`buildStep`, `gStep`). The charge is an over-count: the pass also
  charges the nodes visited by its successor queries, which allocate nothing, so
  **only the asymptotic reading of the bound is supported** (AGENT_REVIEW11 D4). `peak`: the
  largest value `alloc` has had (updated after every phase and every rebuild, so "at any time"
  includes the state between the two phases). A rebuild frees the old arena before building.
  `rework`: the work of all rebuilds, in tree nodes visited **plus one unit per slot scanned
  and per block** (`VBuild.scan`; AGENT_REVIEW11 D1).
* **Time.** `phaseV`, `phase1V`, `phase2V`, `stepV`, `updateV` also return the counted cost of
  `AlgorithmC.lean` (its units: REVIEW.md §4.P19); a rebuild is charged to `rework`, not to the
  assignment that triggers it.

Not counted in `alloc`: the scratch nodes of step 1's replays (§9's arena, reset every phase),
the probe trees, the key tree and the breakpoint trees (unchanged by Lemma G; they are the
`Õ(N)` rest of the structure, which no statement here bounds).

Deliberate differences from the prose: the period `R` is a parameter (the lemma takes
`R = b`); assignments may be to *absent* (Lemma P.0), which the pivot instances need; every
call of `updateV` counts towards the period, out-of-range and no-op assignments included.
-/

namespace DynLIS

/-! ### The patience pass -/

/-- State of the patience pass: the current root, the roots recorded so far (`T_0` first), the
tree nodes visited, and the scan count (slots read, plus one per block). -/
structure VBuild where
  cur : Ordnode ℤ
  roots : List (Ordnode ℤ)
  work : ℕ
  scan : ℕ

/-- One block of the pass: replay block `j + 1` on the current root, record the new root. -/
def buildStep (s : State) (p : VBuild) (j : ℕ) : VBuild :=
  let rp := treeReplay (blk s (j + 1)) p.cur
  { cur := rp.t, roots := p.roots ++ [rp.t], work := p.work + rp.work,
    scan := p.scan + ((s.arr.drop (j * s.b)).take s.b).length + 1 }

/-- **The single patience pass of Lemma G.** Reads `s.arr` and `s.b` only. -/
def buildVersions (s : State) : VBuild :=
  (List.range (numBlocks s)).foldl (buildStep s) ⟨Ordnode.nil, [Ordnode.nil], 0, 0⟩

/-! ### The state -/

/-- **The structure of Lemma G.** No tails set, no `W`, no `count`. -/
structure VState where
  b : ℕ
  arr : Arr
  trees : List (Option PTree)
  vers : List (Ordnode ℤ)
  wk : Ordnode ℤ
  bt : List (Ordnode ℤ)
  period : ℕ
  since : ℕ
  alloc : ℕ
  peak : ℕ
  rework : ℕ

/-- The `State` handed to the counted code: `b`, `arr`, and **empty** `tails`, `W`, `count`. -/
def coreS (v : VState) : State := ⟨v.b, v.arr, [], ∅, 0⟩

/-- The `CState` handed to the counted code: `coreS`, the probe trees, the versions as the
tails trees, the key tree, the breakpoint trees. -/
def coreC (v : VState) : CState := ⟨⟨⟨coreS v, v.trees⟩, v.vers⟩, v.wk, v.bt⟩

/-- Preprocessing: one patience pass; then the probe trees and the breakpoint trees by
`buildTreeC` from the versions, and the key tree by insertions. -/
def initV (a : Arr) (b R : ℕ) : VState :=
  let s : State := ⟨b, a, [], ∅, 0⟩
  let p := buildVersions s
  let n : ℤ := a.length
  { b := b
    arr := a
    trees := (List.range (numBlocks s + 1)).map
      (fun k => if k = 0 then none else (buildTreeC 0 s p.roots k).1.1)
    vers := p.roots
    wk := (List.range a.length).foldl (fun t i => match a.getD i none with
      | some z => Ordnode.insert (z * n + (i : ℤ)) t
      | none => t) Ordnode.nil
    bt := (List.range (numBlocks s + 1)).map (fun k => (buildTreeC 0 s p.roots k).1.2)
    period := R
    since := 0
    alloc := 3 * p.work
    peak := 3 * p.work
    rework := 0 }

/-! ### A phase -/

/-- One record of step 3 on the versions: root `c.1` alone changes, by the counted
`changeTreeC`; the second component accumulates the nodes visited. -/
def gStep (del : Bool) (a : List (Ordnode ℤ) × ℕ) (c : ℕ × ℤ × WithTop ℤ) :
    List (Ordnode ℤ) × ℕ :=
  let u := changeTreeC del c.2.1 c.2.2 (a.1.getD c.1 Ordnode.nil)
  (a.1.set c.1 u.1, a.2 + u.2)

/-- **One phase on the versions**: `phaseC` without its ghost write. Returns the state and the
counted cost (`phaseC`'s cost expression; `cM`, `cPi` as there). -/
def phaseV (cM cPi : ℕ) (v : VState) (x : ℕ) (new : Option ℤ) : VState × ℕ :=
  let s := coreS v
  let rr := replayR s (v.vers.getD (x / s.b) Ordnode.nil) x new
  let r := rr.1
  let w := waveC cM (coreC v) r
  let q := w.1.foldl (addRecC cM r.s v.bt r.del) (v.trees, 0)
  let tt := w.1.foldl (gStep r.del) (v.vers, 0)
  let nb := buildTreeC cM r.s tt.1 r.k₀
  let alloc := v.alloc + 3 * tt.2
  ({ v with
      arr := r.s.arr
      trees := q.1.set r.k₀ nb.1.1
      vers := tt.1
      bt := v.bt.set r.k₀ nb.1.2
      alloc := alloc
      peak := max v.peak alloc },
    rr.2.1 + rr.2.2 + cancelCost s.b + w.2 + q.2 + (tt.2 + w.1.length) + nb.2 + cPi)

/-! ### An assignment -/

/-- First half of `A[x] := y` (`y` possibly absent, `x` in range): the key of a value `y`
joins the key tree, then phase (i) runs if the slot holds a value. The result is the state
**between the two phases**. Out of range: nothing. -/
def phase1V (cM cPi : ℕ) (v : VState) (x : ℕ) (y : Option ℤ) : VState × ℕ :=
  if x < v.arr.length then
    let n : ℤ := v.arr.length
    let i : Ordnode ℤ × ℕ := match y with
      | some w => insertC (w * n + (x : ℤ)) v.wk
      | none => (v.wk, 1)
    let v1 : VState := { v with wk := i.1 }
    if (v.arr.getD x none).isSome then
      let p := phaseV cM cPi v1 x none
      (p.1, i.2 + p.2)
    else (v1, i.2 + 1)
  else (v, 1)

/-- Second half: phase (ii) runs if `y` is a value; then the key of the displaced value `old`
(the content of slot `x` before the assignment) leaves the key tree, unless it is `y`'s key.
Out of range: nothing. -/
def phase2V (cM cPi : ℕ) (v : VState) (x : ℕ) (old y : Option ℤ) : VState × ℕ :=
  if x < v.arr.length then
    let n : ℤ := v.arr.length
    let p : VState × ℕ := if y.isSome then phaseV cM cPi v x y else (v, 1)
    let e : Ordnode ℤ × ℕ := match old with
      | some z => if y = some z then (p.1.wk, 1) else eraseC (z * n + (x : ℤ)) p.1.wk
      | none => (p.1.wk, 1)
    ({ p.1 with wk := e.1 }, p.2 + e.2)
  else (v, 1)

/-- **Lemma P.0's assignment on the versions**, before the period check. -/
def stepV (cM cPi : ℕ) (v : VState) (x : ℕ) (y : Option ℤ) : VState × ℕ :=
  let p1 := phase1V cM cPi v x y
  let p2 := phase2V cM cPi p1.1 x (v.arr.getD x none) y
  (p2.1, p1.2 + p2.2)

/-- **Global rebuild**: discard all versions, rebuild them from the current array. -/
def rebuildV (v : VState) : VState :=
  let p := buildVersions (coreS v)
  { v with
    vers := p.roots
    since := 0
    alloc := 3 * p.work
    peak := max v.peak (3 * p.work)
    rework := v.rework + p.work + p.scan }

/-- An assignment, then a rebuild if `period` assignments have passed. The returned cost is
the assignment's; the rebuild is charged to `rework`. -/
def updateV (cM cPi : ℕ) (v : VState) (x : ℕ) (y : Option ℤ) : VState × ℕ :=
  let p := stepV cM cPi v x y
  let v' : VState := { p.1 with since := p.1.since + 1 }
  (if v'.period ≤ v'.since then rebuildV v' else v', p.2)

/-- A run, with the cost of every assignment. -/
def runV (cM cPi : ℕ) (v : VState) : List (ℕ × Option ℤ) → VState × List ℕ
  | [] => (v, [])
  | o :: ops =>
    let u := updateV cM cPi v o.1 o.2
    let r := runV cM cPi u.1 ops
    (r.1, u.2 :: r.2)

/-- The answer: the size of the root for `T_K` (stored at the root, `O(1)`). -/
def reportV (v : VState) : ℕ :=
  Ordnode.size (v.vers.getD (numBlocks (coreS v)) Ordnode.nil)

/-- Theorem P's query on the versions: `prefixQ` reads `b`, `arr` and one tails tree. -/
def prefixV (v : VState) (r : ℕ) : ℕ × ℕ := prefixQ (coreC v).rs r

/-! ### Ghost fields -/

/-- `v` carries exactly the non-ghost fields of the counted model's state `cs`: block size,
array, probe trees, tails trees (= versions), key tree, breakpoint trees. Nothing is said
about `cs`'s `tails`, `W`, `count`. -/
structure Carries (v : VState) (cs : CState) : Prop where
  b : v.b = cs.rs.ts.s.b
  arr : v.arr = cs.rs.ts.s.arr
  trees : v.trees = cs.rs.ts.trees
  vers : v.vers = cs.rs.tt
  wk : v.wk = cs.wk
  bt : v.bt = cs.bt

/-- Two states of the counted model that agree outside the ghost fields `tails`, `W`,
`count`. -/
structure SameCore (cs cs' : CState) : Prop where
  b : cs.rs.ts.s.b = cs'.rs.ts.s.b
  arr : cs.rs.ts.s.arr = cs'.rs.ts.s.arr
  trees : cs.rs.ts.trees = cs'.rs.ts.trees
  tt : cs.rs.tt = cs'.rs.tt
  wk : cs.wk = cs'.wk
  bt : cs.bt = cs'.bt

/-! ### Bounds -/

/-- Lemma G(b)'s bound on the allocated nodes, for array length `N`, block size `b`, period
`R`: 3 nodes per visit; the pass visits at most `N · 3(3 log₂(N + b + 1) + 9)` nodes (Lemma
8.1); each of the `R` assignments has two phases, each changing at most `K + 1` versions by at
most `2(3 log₂(N + 1) + 9)` visits. -/
def allocBound (N b R : ℕ) : ℕ :=
  3 * (N * (3 * (3 * Nat.log 2 (N + b + 1) + 9)) +
    R * (2 * (((N + b - 1) / b + 1) * (2 * (3 * Nat.log 2 (N + 1) + 9)))))

/-- Lemma G(c)'s bound on the tree nodes one patience pass visits. -/
def passBound (N b : ℕ) : ℕ := N * (3 * (3 * Nat.log 2 (N + b + 1) + 9))

/-- The scan of one pass: every slot once, plus one unit per block. -/
def scanBound (N b : ℕ) : ℕ := N + (N + b - 1) / b

end DynLIS
