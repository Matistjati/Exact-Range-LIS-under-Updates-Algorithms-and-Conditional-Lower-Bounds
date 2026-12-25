import RangeLIS.KTreeDefs

/-!
# The transposed capped kernel tree (definitions only)

Trusted surface for "Theorem TT" (proposed registry entry) and the curves R6, R7. Prose:
`results/range-lis/research/2026-11-11-transposed-tree/PROOF.md` (§1 the map, §3 the tree,
§4 Theorem TT), reviewed in `REVIEW_proof.md` there. Added 2026-11-11, NEEDS REVIEW.

**The object.** R4's capped kernel tree is a tree over positions storing τ-capped kernels over
keys. The transposed tree is a tree over KEYS `κ(p) = (A[p], −p)` storing τ-capped kernels over
POSITIONS; its root kernel answers `min(τ, LIS(A[l..r]))` by one window count.

**Two layers, both stated here.**

1. *The position kernel, from the specification alone* (`posC`, `ttRho`, `ttCount`). `posC τ D`
   is the τ-capped window matrix of a point list over the POSITION grid `0..n`: grid index
   `i ≥ 1` is position `i − 1`, index `0` is `−∞`, and the grid window `(a, b]` is the positions
   `a .. b−1` (`inPos a b`). `ttRho τ A i` is the death `ρ_τ(i)` of position `i` in the kernel of
   the whole array (PROOF.md's `φ_root`, shifted to positions; `n` stands for `∞`). The query is
   `ttCount (ttRho τ A) l r = #{i ∈ [l, r] : ρ_τ(i) > r}` (empty, hence 0, for `l > r`).
   This layer has no universe and no tree.

2. *The structure, as R4's structure on the array `B`* (`ttSlot`, `ttArr`, `TTCover`, `ttOps`,
   `kRunCost`, `ttRun`, `ttStepCost`, `pIdx`, `ttQuery`). **Modelling decision: a fixed sorted
   key universe.** As R4's
   Lean model (`KTreeDefs.lean`), the run fixes a strictly increasing list `ks` of A-keys that
   contains the key of every element of every array of the run (hypothesis `hall`); a key of
   `ks` may be absent from the current array. `B = ttArr ks A` has one slot per universe key:
   slot `j` holds the position `p` iff `A` holds the key `ks[j]` at `p` (so `B` lists the
   present positions in key order, with absent slots; Lemma T). Its points `(j, p)` have R4-keys
   `(p, −j)`; `ksB` is an R4 key universe for `B` (hypothesis: it contains `(p, −j)` for every
   universe slot `j` whose key has position `p`, `TTCover`). An assignment `A[x] := y` is at
   most two R4 assignments on `B` (`ttOps`): slot of the old key `:= none`, slot of the new key
   `:= some x`. The stored tree is R4's `STree` over `posTree B` with kernels on the grid of
   `ksB`; it is updated by R4's `kStep` (Theorem U as an algorithm, `treeUpdate`) and costed by
   R4's `kStepCost`. The query reads the root's stored deaths by one count, `cntC`, at the grid
   indices `pIdx ksB l`, `pIdx ksB (r+1)` of the position thresholds.

**What is modelled and what is not** (rewritten after AGENT_REVIEW17).
* **Pre-allocated universe (AGENT_REVIEW17 D1).** `ks` is a sorted list of (value, position)
  keys that must contain every key the run will ever hold (`hall`): every such key is a leaf
  slot of `B` from the start, present or absent. So the ingredient PROOF.md §0 calls new, `B`'s
  index set being the online set of present keys (leaves split and removed), is not in the run;
  `|ks|` counts every (value, position) pair of the run (up to `G₀ + T`) and `|ksB| ≥ |ks|`, so the
  run's cost logs (`tt_step`) carry the run length `T`, unlike R4's `kOnline_step_cost`. Without
  `hall` the model is wrong (`review17_witnesses/Mut17.lean`, MC). The model's kernel coordinates
  are `ksB` (position, −slot) keys, not the positions `−1..n−1`; `tt_node_posC`
  (`TTreeR17.lean`) shows that a model node's matrix at the position thresholds is the position
  matrix `posC` of its elements. What is proved without any universe is the NODE step on position
  kernels for arbitrary element sets (`tt_pos_node_update`, `TTreePos.lean`: Theorem U verbatim,
  logs in `n`); the tree-level run over a dynamic leaf set is not.
* The tree SHAPE in `ttRun` is R4's balanced `posTree` over the universe slots. Any shape over
  the slots: `tt_shape_phase`, `tt_shape_rebuild`, `ktrue_replace_left/right`
  (`TTreeShape.lean`); assignments and partial rebuilds interleaved in any order: `evRun_true`,
  `evRun_query` (`TTreeInterleave.lean`). Rebuilt kernels are `kBuild` (true kernels), not
  insert phases. The count of rebuild phases is the abstract Lemma R model
  (`TTreeRebuild.lean`, `ledger_wb` in `TTreeR17.lean`). Cost bounds are in `⌈log₂|ks|⌉` (run)
  or `depth s` (any shape), not `log_{3/2} G`.
* Time, the dominance structure, the unit-Monge product, de-amortisation, the static build:
  not modelled (counts of R4's oracle calls only, as for R4).
* The product with pivots (R6, R7): only correctness (`TTreeEnd.lean`, `tt_ks21_le`) and the
  exponent arithmetic (`TradeoffTTree.lean`); probability and the adversary model are R4's/R5's,
  and their counting theorems are stated for R4's query (`r4Ans`), not for `ttQuery`.
-/

namespace RangeLIS

/-! ### Layer 1: the position kernel, from the specification -/

/-- Is the point's position in `[a, b)`? On the position grid this is the grid window `(a, b]`. -/
def inPos (a b : ℕ) (p : Pt) : Bool := decide (a ≤ p.1 ∧ p.1 < b)

/-- The τ-capped position-window matrix of a point list (in position order) on the position
grid: `min(τ, LIS of the values of the points at positions a .. b−1)`. -/
def posC (τ : ℕ) (D : List Pt) (a b : ℕ) : ℕ :=
  min (lis ((D.filter (inPos a b)).map Prod.snd)) τ

/-- `ρ_τ(i)`: the death of position `i` in the τ-capped position kernel of the whole array
(the least position `b ≥ i` with `min(τ, LIS(A[i..b])) = min(τ, LIS(A[i+1..b]))`; `n` if none). -/
def ttRho (τ : ℕ) (A : Arr) (i : ℕ) : ℕ :=
  kPhi (posC τ (pts A 0 (A.length - 1))) A.length (i + 1) - 1

/-- The transposed query: one window count `#{i ∈ [l, r] : ρ(i) > r}` (0 for `l > r`). -/
def ttCount (rho : ℕ → ℕ) (l r : ℕ) : ℕ := ((Finset.Icc l r).filter (fun i => r < rho i)).card

/-! ### Layer 2: the array `B` and R4's structure on it -/

/-- Slot `j` of `B`: the position `p` if `A` holds the universe key `ks[j] = (v, −p)` at `p`
(i.e. `A[p] = v`), else absent. -/
def ttSlot (ks : List Key) (A : Arr) (j : ℕ) : Option ℤ :=
  match ks[j]? with
  | some k =>
      if (ofLex k).2 ≤ 0 ∧ get A (-(ofLex k).2).toNat = some (ofLex k).1 then some (-(ofLex k).2)
      else none
  | none => none

/-- **The array `B`**: the positions of `A` listed in key order, one slot per universe key. -/
def ttArr (ks : List Key) (A : Arr) : Arr := (List.range ks.length).map (ttSlot ks A)

/-- The universe `ksB` covers `B`: it contains the R4-key `(p, −j)` of every slot `j` that can
hold a position (`ks[j] = (v, −p)` with `p ≥ 0`). -/
def TTCover (ks ksB : List Key) : Prop :=
  ∀ j (h : j < ks.length), (ofLex ks[j]).2 ≤ 0 → toLex (-(ofLex ks[j]).2, -(j : ℤ)) ∈ ksB

/-- The R4 assignments on `B` for `A[x] := y`: the slot of the old key becomes absent, the slot
of the new key gets `x`. Nothing for `x ≥ n` (as `List.set`). -/
def ttOps (ks : List Key) (A : Arr) (op : ℕ × Option ℤ) : List (ℕ × Option ℤ) :=
  if op.1 < A.length then
    (match get A op.1 with
      | some v => [(ks.idxOf (key (op.1, v)), none)]
      | none => []) ++
    (match op.2 with
      | some w => [(ks.idxOf (key (op.1, w)), some (op.1 : ℤ))]
      | none => [])
  else []

/-- Oracle calls of R4's `kRun` (the sum of `kStepCost` along the run). -/
def kRunCost (τ : ℕ) (ks : List Key) : Arr → List (ℕ × Option ℤ) → STree → ℕ
  | _, [], _ => 0
  | A, op :: ops, st =>
      kStepCost τ ks A op st + kRunCost τ ks (A.set op.1 op.2) ops (kStep τ ks A op st)

/-- **The transposed structure over a run**: each assignment of `A` is run as `ttOps` by R4's
`kRun` on `B = ttArr ks A` over the universe `ksB`. -/
def ttRun (τ : ℕ) (ks ksB : List Key) : Arr → List (ℕ × Option ℤ) → STree → STree
  | _, [], st => st
  | A, op :: ops, st =>
      ttRun τ ks ksB (A.set op.1 op.2) ops (kRun τ ksB (ttArr ks A) (ttOps ks A op) st)

/-- Oracle calls of one assignment of the transposed structure. -/
def ttStepCost (τ : ℕ) (ks ksB : List Key) (A : Arr) (op : ℕ × Option ℤ) (st : STree) : ℕ :=
  kRunCost τ ksB (ttArr ks A) (ttOps ks A op) st

/-- The grid index in `ksB` of the position threshold "before position `a`": the number of
universe keys of `B` whose position is `< a`. -/
def pIdx (ksB : List Key) (a : ℕ) : ℕ :=
  (ksB.filter (fun k : Key => decide ((ofLex k).1 < (a : ℤ)))).length

/-- **The transposed query**: one count on the root's stored deaths,
`#{s ∈ (pIdx l, pIdx (r+1)] : φ(s) > pIdx (r+1)}`. -/
def ttQuery (st : STree) (ksB : List Key) (l r : ℕ) : ℕ :=
  cntC st.phi (pIdx ksB l) (pIdx ksB (r + 1))

end RangeLIS
