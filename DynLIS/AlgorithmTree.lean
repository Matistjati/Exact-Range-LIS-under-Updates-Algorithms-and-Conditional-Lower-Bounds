import DynLIS.Algorithm
import DynLIS.ProbeTree

/-!
# The algorithm model with probe trees (§6 inside §9)

The refinement of `Algorithm.lean` that PLAN.md §3 (P18) and AGENT_REVIEW3.md Q2 ask for.
**Trusted surface** (CLAUDE.md rule 1): every definition in this file. The statements of
`runT_s`, `algT_correct`, `runT_tails`, `runT_treeOK` and `phaseT_phiCalls`
(`CorrectnessTree.lean`) and of `TreeShape`, `initT_shape`, `phaseT_shape`, `updateT_shape`,
`runT_shape`, `phaseT_repairs` (`CostTree.lean`) are also trusted, and so are
`PTree.rangeAdd`, `thrOf` and `PTree.build`, whose repair count `phaseT_repairs` relies on. Their proofs are in those files.

The model keeps the spec-level `State` and adds one single-threshold probe tree per block
(§9 "State"): block `k`'s tree has the leaves `(u_t, g_{k−1}(u_t))`, `u_t` running over
`cands (blk s k)` in increasing order, and is `none` for a block with no present element.
A phase reuses the reviewed `replay` and `apply` unchanged. Only the wave's predicates
differ: they are evaluated as §7 (display after Cor 7.4) and §10 step 2 prescribe, by
probes and stored ranks:
* `PROBE(k, l, r, v)` is `PTree.query` on block `k`'s tree, over the candidates in
  `[l, min(r, v)]`, together with the `φ(r', v)` term of Lemma 6.1 (`probeT`). The profile
  is `stored s (k − 1)`, and `M_k` is `winZ (blk s k)`.
* `ĝ_k(v)` is the stored `g_k(v)` in the deletion phase. In the insertion phase it is
  `max(g_k(v), 1 + PROBE(k, L, R, v))` (`ghatT`). `ĝ_{k−1}` is never formed.
* §9 step 3 on the trees: each recorded `(k, L_k, β_k)` becomes a `±1` interval-add on
  `[L_k, R_k]` to block `k+1`'s tree (`addRec`), where `R_k = β_k − 1` or, for `β_k = ⊤`,
  the tree's last candidate. Block `k₀`'s tree is rebuilt from scratch (`buildTree`) from
  the stored `T_{k₀−1}`, which no record changes. §9 rebuilds it before the wave; here it
  is rebuilt after the adds. The two orders agree because the wave never reads tree `k₀`
  (it probes blocks `≥ k₀ + 1`) and every add targets a block `≥ k₀ + 1`
  (AGENT_REVIEW4.md Q1).

Rule 1a, as it applies to this file: outside `initT` it uses only the `DynLIS` names
`vals`, `stored`, `blk`, `loOf`, `vtopOf`, `numBlocks`, `search`, `winZ`, `cands`, `PTree.*`,
`replay`, `apply` and its own definitions. Every `winZ` argument is a single block `blk s j`. The model does
not call `predL`, `predR`, `gmax` or `maxOn`.

Two choices that are not in §9 and do not affect correctness:
* Probed ranges are clamped below at the sentinel: `[max lo L, R]` and `[max lo β, v]`
  (§9 probes `[L, R]` and `[R + 1, v]`). The paper's values all lie above its sentinel `0`,
  so the clamp is a no-op there. Here `lo` is recomputed per phase, so the clamp makes
  the refinement hold without a side condition.
* `rangeAdd` repairs thresholds with the linear `thrOf` (P13). The binary search of §6 is a
  cost refinement, not a correctness one.
-/

namespace DynLIS

/-- The tree model's state: the spec-level state and the probe trees, indexed by block
(`trees[0]` is unused). -/
structure TState where
  s : State
  trees : List (Option PTree)

/-- Block `k`'s candidates `u_1 < … < u_m` (§6). -/
def candList (s : State) (k : ℕ) : List ℤ := (cands (blk s k)).sort (· ≤ ·)

/-- §6 Build for block `k`: leaves `(u_t, g_{k−1}(u_t))` from the stored `T_{k−1}`,
thresholds over the block's own values. `none` for an empty block. -/
def buildTree (s : State) (k : ℕ) : Option PTree :=
  PTree.build (winZ (blk s k)) (blk s k).toFinset
    ((candList s k).map (fun u => (u, (stored s (k - 1) u : ℤ))))

def initT (A₀ : List ℤ) (b : ℕ) : TState :=
  let s := init A₀ b
  { s, trees := (List.range (numBlocks s + 1)).map (fun k => if k = 0 then none else buildTree s k) }

/-- `PROBE(k, l, r, v)` by the tree: Lemma 6.1 with `r' = min(r, v)`, the maximum over the
candidates in `[l, r']` by `PTree.query`, and the `φ(r', v)` term from the stored rank. `⊥`
(`−∞`) for an empty range. -/
def probeT (s : State) (trees : List (Option PTree)) (k : ℕ) (l r v : ℤ) : WithBot ℤ :=
  if l ≤ min r v then
    max (match trees.getD k none with
      | none => ⊥
      | some t => PTree.query (winZ (blk s k)) t l (min r v) v)
      (((stored s (k - 1) (min r v) : ℤ) + winZ (blk s k) (min r v) v : ℤ) : WithBot ℤ)
  else ⊥

/-- The right end of `[α, β)` for a probe at `v`: `β − 1`, or `v` when `β = ⊤`. -/
def rOf (β : WithTop ℤ) (v : ℤ) : ℤ :=
  match β with
  | ⊤ => v
  | (t : ℤ) => t - 1

/-- `ĝ_k(v)` (display after Cor 7.4): the stored `g_k(v)` in the deletion phase,
`max(g_k(v), 1 + PROBE(k, L, R, v))` in the insertion phase. -/
def ghatT (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ) (α : ℤ)
    (β : WithTop ℤ) (v : ℤ) : WithBot ℤ :=
  if del then ((stored s k v : ℤ) : WithBot ℤ)
  else max ((stored s k v : ℤ) : WithBot ℤ) (1 + probeT s trees k (max (loOf s) α) (rOf β v) v)

/-- Cor 7.4's left predicate: `PROBE(k, lo, L − 1, v) < ĝ_k(v)`. -/
def predLT (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ) (α : ℤ)
    (β : WithTop ℤ) (v : ℤ) : Prop :=
  probeT s trees k (loOf s) (α - 1) v < ghatT s trees del k α β v

/-- Cor 7.4's right predicate: `PROBE(k, R + 1, v, v) < ĝ_k(v)`, the range being empty
(`−∞`) when `R = V` (`β = ⊤`). -/
def predRT (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ) (α : ℤ)
    (β : WithTop ℤ) (v : ℤ) : Prop :=
  (match β with
    | ⊤ => ⊥
    | (t : ℤ) => probeT s trees k (max (loOf s) t) v v) < ghatT s trees del k α β v

instance (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ) (α : ℤ)
    (β : WithTop ℤ) : DecidablePred (predLT s trees del k α β) :=
  fun _ => by unfold predLT; infer_instance

instance (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ) (α : ℤ)
    (β : WithTop ℤ) : DecidablePred (predRT s trees del k α β) :=
  fun _ => by unfold predRT; infer_instance

/-- Step 2 of §9 with tree probes: as `waveFrom`, one `search` per block, stopping at the
first `none`. Reads stored state and the trees only, and writes nothing. -/
def waveFromT (s : State) (trees : List (Option PTree)) (del : Bool) :
    ℕ → ℕ → ℤ → WithTop ℤ → List (ℕ × ℤ × WithTop ℤ)
  | 0, _, _, _ => []
  | fuel + 1, k, α, β =>
    if numBlocks s < k then [] else
      match search (predLT s trees del k α β) (predRT s trees del k α β)
          (loOf s) (vtopOf s) s.W with
      | none => []
      | some (L, β') => (k, L, β') :: waveFromT s trees del fuel (k + 1) L β'

def waveT (trees : List (Option PTree)) (r : Replayed) : Waved :=
  { s := r.s, del := r.del, calls := r.calls,
    recs := match r.pair with
      | none => []
      | some (α, β) => (r.k₀, α, β) :: waveFromT r.s trees r.del (numBlocks r.s) (r.k₀ + 1) α β }

/-- Step 3 of §9 on one tree: the record `(k, L_k, β_k)` is a `±1` interval-add on
`[L_k, R_k]` to block `k+1`'s tree (`−1` in the deletion phase). The second component
accumulates the number of thresholds that `rangeAdd` recomputed (AGENT_REVIEW4.md S1). -/
def addRec (s : State) (del : Bool) (p : List (Option PTree) × ℕ)
    (r : ℕ × ℤ × WithTop ℤ) : List (Option PTree) × ℕ :=
  match p.1.getD (r.1 + 1) none with
  | none => p
  | some t =>
    let q := PTree.rangeAdd (winZ (blk s (r.1 + 1))) (blk s (r.1 + 1)).toFinset r.2.1
      (match r.2.2 with
        | ⊤ => t.umax
        | (b : ℤ) => b - 1)
      (if del then -1 else 1) t
    (p.1.set (r.1 + 1) (some q.1), p.2 + q.2)

/-- One phase: `replay`, the wave with tree probes, `apply`, then the interval-adds and the
rebuild of block `k₀`'s tree. Returns the number of `phi` applications and the number of
thresholds the interval-adds recomputed. -/
def phaseT (ts : TState) (x : ℕ) (new : Option ℤ) : TState × ℕ × ℕ :=
  let r := replay ts.s x new
  let w := waveT ts.trees r
  let p := apply w
  let q := w.recs.foldl (addRec p.1 w.del) (ts.trees, 0)
  ({ s := p.1, trees := q.1.set r.k₀ (buildTree p.1 r.k₀) }, p.2, q.2)

/-- An update: as `update`, with `phaseT`. -/
def updateT (ts : TState) (x : ℕ) (y : ℤ) : TState :=
  if x < ts.s.arr.length then
    let ts : TState := { ts with s := { ts.s with W := insert y ts.s.W } }
    let ts := (phaseT ts x none).1
    let ts := (phaseT ts x (some y)).1
    { ts with s := { ts.s with W := (vals ts.s.arr).toFinset } }
  else ts

def runT (ts : TState) (ops : List (ℕ × ℤ)) : TState :=
  ops.foldl (fun ts o => updateT ts o.1 o.2) ts

def reportT (ts : TState) : ℕ := ts.s.count

end DynLIS
