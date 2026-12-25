import DynLIS.AlgorithmPC
import DynLIS.CostPrims

/-!
# The cost model (P19): §9 with every operation counted

PLAN.md §9. **Trusted surface** (CLAUDE.md rule 1, NEEDS REVIEW): every definition in this
file (definitions only; the statements about it are in `CorrectnessC.lean`/`CostC.lean`).

The state is the path-copying model's `RState` plus two kinds of search tree:
* `wk`: the live values as **keys** `v·n + i` (value `v` at position `i`, `n` = array
  length), so a value occurring several times has several keys and the displaced value
  leaves by erasing one key (§9 "occurrence counts"); `⌊key / n⌋` is the value. During an
  update the key `y·n + x` is present from before phase (i) to after phase (ii) (§9's
  timing for `W`).
* `bt[k]`: the values of block `k` (the breakpoints of its probe tree, the `W` that
  `rangeAdd`/`build` are given), rebuilt with block `k₀`.

**What the model reads.** The `State` fields `tails`, `W`, `count` are carried as ghost
state (they are what the refinement relates the model to): no counted computation reads
them. `replayR` (unchanged) reads `arr` and one tails tree. The wave reads `arr` (through
`blk`, for the block's `M` oracle `winZ (blk s k)`), the tails trees `tt` (ranks), the probe
trees, and `wk`. Step 3 writes the probe trees (`rangeAddC`), the tails trees
(`changeTreeC`) and the ghost state (`apply`). `reportC` reads the size of `tt[K]`.

**What is counted** (PLAN.md §9): node visits of every search-tree and probe-tree operation,
`cM` per `M` query, `cPi` per phase for building block `k₀`'s `Π`/`M`-query structure
(Theorem 12.2), `cancelCost b` per phase for step 1's cancellation by sorting, and one unit
per element for the per-element list work (block scans, leaf lists, records). Array/list
indexing (`getD`, `set` at a block index) counts `O(1)` (arrays in an implementation); `blk s k`
only names block `k`'s `M` oracle, which an implementation stores. Key arithmetic (`v·n + i`,
`key / n`) counts `O(1)` (words of `log V + log N` bits). The ghost computations (`apply`'s
`Finset` updates, `updateC`'s writes of `W`) are not counted: no counted computation reads
them. `cancelCost` sorts at most `4b` events (`replay_events_le`). Each count is returned by the computation whose result is used.
-/

namespace DynLIS

structure CState where
  rs : RState
  wk : Ordnode ℤ
  bt : List (Ordnode ℤ)

/-- Initial state (preprocessing, not counted): the path-copying model's, the key tree of
the initial array, and the breakpoint tree of every block. -/
def initC (A₀ : List ℤ) (b : ℕ) : CState :=
  let rs := initR A₀ b
  let n := A₀.length
  { rs,
    wk := (List.range n).foldl
      (fun t i => Ordnode.insert ((A₀.getD i 0) * (n : ℤ) + (i : ℤ)) t) Ordnode.nil,
    bt := (List.range (numBlocks rs.ts.s + 1)).map
      (fun k => (blk rs.ts.s k).foldl (fun t z => Ordnode.insert z t) Ordnode.nil) }

/-- `PROBE(k, l, r, v)` as `probeT`, counted: `queryC` on block `k`'s probe tree, one rank
query on the tails tree of `T_{k−1}` (for `φ(r', v)`), one `M` query. -/
def probeC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (k : ℕ) (l r v : ℤ) : WithBot ℤ × ℕ :=
  if l ≤ min r v then
    let a : WithBot ℤ × ℕ := match trees.getD k none with
      | none => (⊥, 1)
      | some t => PTree.queryC (winZ (blk s k)) cM t l (min r v) v
    let g := rankC (min r v) (tt.getD (k - 1) Ordnode.nil)
    (max a.1 (((g.1 : ℤ) + winZ (blk s k) (min r v) v : ℤ) : WithBot ℤ), a.2 + g.2 + cM)
  else (⊥, 1)

/-- `ĝ_k(v)` as `ghatT`, counted (`g_k(v)` by a rank query on the tails tree of `T_k`). -/
def ghatC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (lo : ℤ) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : WithBot ℤ × ℕ :=
  let g := rankC v (tt.getD k Ordnode.nil)
  if del then (((g.1 : ℤ) : WithBot ℤ), g.2)
  else
    let p := probeC cM s tt trees k (max lo α) (rOf β v) v
    (max ((g.1 : ℤ) : WithBot ℤ) (1 + p.1), g.2 + p.2)

/-- Cor 7.4's left predicate as `predLT`, counted. -/
def predLC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (lo : ℤ) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Bool × ℕ :=
  let a := probeC cM s tt trees k lo (α - 1) v
  let g := ghatC cM s tt trees lo del k α β v
  (decide (a.1 < g.1), a.2 + g.2)

/-- Cor 7.4's right predicate as `predRT`, counted. -/
def predRC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (lo : ℤ) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Bool × ℕ :=
  let a : WithBot ℤ × ℕ := match β with
    | ⊤ => (⊥, 0)
    | (t : ℤ) => probeC cM s tt trees k (max lo t) v v
  let g := ghatC cM s tt trees lo del k α β v
  (decide (a.1 < g.1), a.2 + g.2)

/-- Cor 7.5 (`search`) by two descents of the key tree `wk` (`n` = array length): the left
search `min {v ∈ W : v ≥ lo, P v}`, the test at `vtop`, the right search
`max {w ∈ W : w − 1 ≥ lo, Q (w − 1)}`; predicates are applied to the value `⌊key / n⌋`. -/
def searchC (n : ℤ) (p q : ℤ → Bool × ℕ) (lo vtop : ℤ) (wk : Ordnode ℤ) :
    Option (ℤ × WithTop ℤ) × ℕ :=
  let a := firstC (fun key => p (key / n)) (lo * n) wk
  match a.1 with
  | ⊤ => (none, a.2)
  | (Lk : ℤ) =>
    let e := q vtop
    if e.1 then (some (Lk / n, ⊤), a.2 + e.2)
    else
      let c := lastC (fun key => q (key / n - 1)) ((lo + 1) * n) wk
      match c.1 with
      | ⊥ => (none, a.2 + e.2 + c.2)
      | (Rk : ℤ) =>
        (if Lk / n < Rk / n then some (Lk / n, ((Rk / n : ℤ) : WithTop ℤ)) else none,
          a.2 + e.2 + c.2)

/-- Step 2 as `waveFromT`, counted: one `searchC` per block, stopping at the first `none`. -/
def waveFromC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (wk : Ordnode ℤ) (lo vtop : ℤ) (del : Bool) :
    ℕ → ℕ → ℤ → WithTop ℤ → List (ℕ × ℤ × WithTop ℤ) × ℕ
  | 0, _, _, _ => ([], 1)
  | fuel + 1, k, α, β =>
    if numBlocks s < k then ([], 1) else
      let sr := searchC (s.arr.length : ℤ) (predLC cM s tt trees lo del k α β)
        (predRC cM s tt trees lo del k α β) lo vtop wk
      match sr.1 with
      | none => ([], sr.2 + 1)
      | some (L, β') =>
        let rest := waveFromC cM s tt trees wk lo vtop del fuel (k + 1) L β'
        ((k, L, β') :: rest.1, sr.2 + rest.2 + 1)

/-- `lo` and `vtop` of the phase (`loOf`, `vtopOf`) from the key tree. -/
def loC (n : ℤ) (wk : Ordnode ℤ) : ℤ × ℕ :=
  let m := minC wk
  match m.1 with
  | ⊤ => (0, m.2)
  | (k : ℤ) => (k / n - 1, m.2)

def vtopC (n : ℤ) (wk : Ordnode ℤ) : ℤ × ℕ :=
  let m := maxC wk
  match m.1 with
  | ⊥ => (0, m.2)
  | (k : ℤ) => (k / n + 1, m.2)

/-- The wave of a phase as `waveT` (records, block `k₀` first), counted. Reads the
pre-phase tails trees and probe trees. -/
def waveC (cM : ℕ) (cs : CState) (r : Replayed) : List (ℕ × ℤ × WithTop ℤ) × ℕ :=
  match r.pair with
  | none => ([], 1)
  | some (α, β) =>
    let n : ℤ := r.s.arr.length
    let lo := loC n cs.wk
    let vt := vtopC n cs.wk
    let w := waveFromC cM r.s cs.rs.tt cs.rs.ts.trees cs.wk lo.1 vt.1 r.del
      (numBlocks r.s) (r.k₀ + 1) α β
    ((r.k₀, α, β) :: w.1, lo.2 + vt.2 + w.2 + 1)

/-- `changeTree`, counted (`eraseC`/`insertC`). -/
def changeTreeC (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) : Ordnode ℤ × ℕ :=
  if del then
    match β with
    | ⊤ => eraseC α t
    | (u : ℤ) =>
      let e := eraseC α t
      let i := insertC u e.1
      (i.1, e.2 + i.2)
  else
    match β with
    | ⊤ => insertC α t
    | (u : ℤ) =>
      let e := eraseC u t
      let i := insertC α e.1
      (i.1, e.2 + i.2)

/-- `addRec` with `rangeAddC` (breakpoint tree `bt[k+1]`), accumulating its cost. -/
def addRecC (cM : ℕ) (s : State) (bt : List (Ordnode ℤ)) (del : Bool)
    (p : List (Option PTree) × ℕ) (r : ℕ × ℤ × WithTop ℤ) : List (Option PTree) × ℕ :=
  match p.1.getD (r.1 + 1) none with
  | none => (p.1, p.2 + 1)
  | some t =>
    let q := PTree.rangeAddC (winZ (blk s (r.1 + 1))) cM (bt.getD (r.1 + 1) Ordnode.nil) r.2.1
      (match r.2.2 with
        | ⊤ => t.umax
        | (b : ℤ) => b - 1)
      (if del then -1 else 1) t
    (p.1.set (r.1 + 1) (some q.1), p.2 + q.2 + 1)

/-- Rebuild of block `k`'s probe tree (`buildTree`) and breakpoint tree, counted: the
breakpoint tree by insertions, the candidates `w − 1` in order from it, their leaf values
`g_{k−1}(u)` by rank queries on the tails tree of `T_{k−1}`, then `buildC`. -/
def buildTreeC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (k : ℕ) :
    (Option PTree × Ordnode ℤ) × ℕ :=
  let w := (blk s k).foldl (fun p z => let i := insertC z p.1; (i.1, p.2 + i.2 + 1))
    (Ordnode.nil, 1)
  let us := w.1.toList.map (· - 1)
  let ls := us.foldr (fun u p =>
    let g := rankC u (tt.getD (k - 1) Ordnode.nil)
    ((u, (g.1 : ℤ)) :: p.1, p.2 + g.2 + 1)) ([], 1)
  let t := PTree.buildC (winZ (blk s k)) cM w.1 ls.1
  ((t.1, w.1), w.2 + (us.length + 1) + ls.2 + t.2)

/-- Step 1's cancellation (§8: the net change lists of the two replays, at most `4b` events by
Lemma 8.1(c)) and their symmetric difference, done by sorting the events: charged
`4b (⌈log₂ 4b⌉ + 2)`. (`replayR` computes them with `Finset`s and does not count them.) -/
def cancelCost (b : ℕ) : ℕ := 4 * b * (Nat.clog 2 (4 * b) + 2)

/-- One phase as `phaseR`, counted: step 1 (`replayR`, its `succ` queries and visited
nodes, and `cancelCost b` for the cancellation), the wave, step 3 on the probe trees and the tails trees, the rebuild of block `k₀`
and `cPi` for its `M` structure. -/
def phaseC (cM cPi : ℕ) (cs : CState) (x : ℕ) (new : Option ℤ) : CState × ℕ :=
  let s := cs.rs.ts.s
  let rr := replayR s (cs.rs.tt.getD (x / s.b) Ordnode.nil) x new
  let r := rr.1
  let w := waveC cM cs r
  let p := apply { s := r.s, del := r.del, recs := w.1, calls := r.calls }
  let q := w.1.foldl (addRecC cM p.1 cs.bt r.del) (cs.rs.ts.trees, 0)
  let tt := w.1.foldl (fun a c =>
    let u := changeTreeC r.del c.2.1 c.2.2 (a.1.getD c.1 Ordnode.nil)
    (a.1.set c.1 u.1, a.2 + u.2 + 1)) (cs.rs.tt, 0)
  let nb := buildTreeC cM p.1 tt.1 r.k₀
  ({ rs := { ts := { s := p.1, trees := q.1.set r.k₀ nb.1.1 }, tt := tt.1 },
     wk := cs.wk, bt := cs.bt.set r.k₀ nb.1.2 },
    rr.2.1 + rr.2.2 + cancelCost s.b + w.2 + q.2 + tt.2 + nb.2 + cPi)

/-- An update as `updateR`, counted: the key of `(y, x)` joins `wk` before phase (i), the key
of the displaced value leaves after phase (ii) (unless it is the same key). -/
def updateC (cM cPi : ℕ) (cs : CState) (x : ℕ) (y : ℤ) : CState × ℕ :=
  let s := cs.rs.ts.s
  if x < s.arr.length then
    let n : ℤ := s.arr.length
    let i := insertC (y * n + x) cs.wk
    let cs1 : CState := { cs with
      rs := { cs.rs with ts := { cs.rs.ts with s := { s with W := insert y s.W } } },
      wk := i.1 }
    let p1 := phaseC cM cPi cs1 x none
    let p2 := phaseC cM cPi p1.1 x (some y)
    let e : Ordnode ℤ × ℕ := match s.arr.getD x none with
      | some z => if z = y then (p2.1.wk, 1) else eraseC (z * n + x) p2.1.wk
      | none => (p2.1.wk, 1)
    let c2 := p2.1
    ({ c2 with
        rs := { c2.rs with ts := { c2.rs.ts with
          s := { c2.rs.ts.s with W := (vals c2.rs.ts.s.arr).toFinset } } },
        wk := e.1 },
      i.2 + p1.2 + p2.2 + e.2)
  else (cs, 1)

/-- A run, with the cost of every update. -/
def runC (cM cPi : ℕ) (cs : CState) : List (ℕ × ℤ) → CState × List ℕ
  | [] => (cs, [])
  | o :: ops =>
    let u := updateC cM cPi cs o.1 o.2
    let r := runC cM cPi u.1 ops
    (r.1, u.2 :: r.2)

/-- The answer: the size of the tails tree of `T_K` (stored at its root, `O(1)`). -/
def reportC (cs : CState) : ℕ :=
  Ordnode.size (cs.rs.tt.getD (numBlocks cs.rs.ts.s) Ordnode.nil)

end DynLIS
