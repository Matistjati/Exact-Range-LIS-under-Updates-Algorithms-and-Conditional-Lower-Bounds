import RangeLIS.KernelDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Theorem U as an algorithm: definitions only

Trusted surface for the per-node update of the capped kernel tree, its counted cost, the tree,
Theorem Z′ in the prose's form, and the query fold. Prose:
`research/2026-11-10-delete-phase-product/PROOF.md` §2 (Theorem Z′), §3 (Theorem U), §4.

**Cost model.** The algorithm reads three oracles: the window values of the two updated
children `Cc`, `Cu` and of the parent before the phase `Cold` (each one dominance count on
stored points), and entries of the restricted (max,+) product of Theorem Z (one query to the
quoted unit-Monge product; its `O(q log q)` preprocessing is quoted, not counted). It also
reads stored kernel points (`kLam`, `kPhi` of `Cold` and `Cc`); `nodeCost` charges one unit
per reported point. `nodeCost` counts the calls of the procedure in which each node's LOCATE
(`zoneDs`) is run once and reused, and each read of a stored kernel point is one reported point.
The definitions below are specifications, not that procedure verbatim: `zD` re-runs `zoneDs`, and
`kLam`, `kPhi` scan window values (`Nat.find`); that work is not counted (AGENT_REVIEW10 D1).
Nothing here is machine time.

**Deliberate differences from the prose.** (1) A changed column's new `λ` is found by its own
binary search over `a` (`nodeLam`), not read off the re-solved rows; the bound is the same.
(2) The tree recomputes a leaf's kernel directly (unit cost, whatever the leaf holds; the
position tree of `KTreeDefs.lean` has at most one point per leaf) and every node whose point list
contains the changed key in either version; the prose walks the same path. (3) Theorem Z′ is
evaluated as Theorem Z on the key-reversed children (`zoneValMirror`), not by the prose's `E_i`
recursion (that form is `zone_mirror_prose`).
-/

namespace RangeLIS

/-! ### Binary search -/

/-- Least `b ∈ [lo, hi)` with `P b` (correct when `P` is monotone there), `hi` if there is
none; with the number of probes of `P`. -/
def bsearch (P : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    if P ((lo + hi) / 2) then
      ((bsearch P lo ((lo + hi) / 2)).1, (bsearch P lo ((lo + hi) / 2)).2 + 1)
    else
      ((bsearch P ((lo + hi) / 2 + 1) hi).1, (bsearch P ((lo + hi) / 2 + 1) hi).2 + 1)
  else (hi, 0)
termination_by hi - lo

/-! ### Theorem Z evaluated: sequential LOCATE and the entry -/

/-- `[D_1, …, D_q]` computed in this order, each by binary search on `[r_j, N+1)`
(`N + 1` = `∞`), with the total number of probes. A probe reads `C_u(K,b]`, `C_u(r_j,b]`
and the rank of `b` among the earlier `D_i`. -/
def zoneDs (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) : List ℕ × ℕ :=
  (List.range (zcols Cc N K).length).foldl
    (fun acc j0 =>
      let r := bsearch
        (fun b => decide (Cu K b + (acc.1.filter (fun d => d ≤ b)).length <
          (j0 + 1) + Cu (zr Cc N K (j0 + 1)) b))
        (zr Cc N K (j0 + 1)) (N + 1)
      (acc.1 ++ [r.1], acc.2 + r.2))
    ([], 0)

/-- `D_i` from `zoneDs` (`1 ≤ i ≤ q`). -/
def zD (Cc Cu : ℕ → ℕ → ℕ) (N K i : ℕ) : ℕ := (zoneDs Cc Cu N K).1.getD (i - 1) (N + 1)

/-- The (max,+) entry of Theorem Z: `max_{0 ≤ j ≤ q} Σ_{i ≤ j} ([D_i ≤ b] − [λ_i > a])`. -/
def zoneEntry (Cc Cu : ℕ → ℕ → ℕ) (N K a b : ℕ) : ℤ :=
  (Finset.range ((zcols Cc N K).length + 1)).sup' Finset.nonempty_range_add_one
    (fun j => ∑ i ∈ Finset.Icc 1 j,
      ((if zD Cc Cu N K i ≤ b then 1 else 0 : ℤ) - (if a < kLam Cc (zr Cc N K i) then 1 else 0)))

/-- Right side of Theorem Z (splits `m ≥ K`). -/
def zoneVal (Cc Cu : ℕ → ℕ → ℕ) (N K a b : ℕ) : ℤ :=
  (Cc a K : ℤ) + (Cu K b : ℤ) + zoneEntry Cc Cu N K a b

/-- Right side of Theorem Z′ (splits `m ≤ K`), by key reversal. -/
def zoneValMirror (Cc Cu : ℕ → ℕ → ℕ) (N K a b : ℕ) : ℤ :=
  zoneVal (krev N Cu) (krev N Cc) N (N - K) (N - b) (N - a)

/-! ### One node -/

/-- The parent's window `(a, b]` after the phase at grid index `k`: from the children by
Theorem Z and Z′ when the window contains `k`, else the old value. -/
def nodeF (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k a b : ℕ) : ℕ :=
  if a < k ∧ k ≤ b then
    min (max (zoneVal Cc Cu N (k - 1) a b) (zoneValMirror Cc Cu N (k - 1) a b)).toNat τ
  else Cold a b

/-- Rows to re-solve: the old rows `s < k` alive at `k`, and `k`. -/
def nodeRowSet (Cold : ℕ → ℕ → ℕ) (N k : ℕ) : Finset ℕ :=
  insert k ((Finset.Ioo 0 k).filter (fun s => k ≤ kPhi Cold N s))

/-- Columns to re-solve: the old columns `r > k` with `λ(r) ≤ k`, and `k`. -/
def nodeColSet (Cold : ℕ → ℕ → ℕ) (N k : ℕ) : Finset ℕ :=
  insert k ((Finset.Ioc k N).filter (fun r => kLam Cold r ≤ k))

/-- The row search of `s`: least `b ∈ [k, N]` with `F(s−1, b] ≤ F(s, b]`, else `N + 1`. -/
def nodeRowSearch (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k s : ℕ) : ℕ × ℕ :=
  bsearch (fun b => decide (nodeF τ Cold Cc Cu N k (s - 1) b ≤ nodeF τ Cold Cc Cu N k s b))
    k (N + 1)

/-- The column search of `r`: least `a ∈ [0, r)` with `F(a, r−1] < F(a, r]`, else `r`. -/
def nodeColSearch (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k r : ℕ) : ℕ × ℕ :=
  bsearch (fun a => decide (nodeF τ Cold Cc Cu N k a (r - 1) < nodeF τ Cold Cc Cu N k a r))
    0 r

/-- New death of row `s`. -/
def nodePhi (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k s : ℕ) : ℕ :=
  if s ∈ nodeRowSet Cold N k then (nodeRowSearch τ Cold Cc Cu N k s).1 else kPhi Cold N s

/-- New `λ` of column `r`. -/
def nodeLam (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k r : ℕ) : ℕ :=
  if r ∈ nodeColSet Cold N k then (nodeColSearch τ Cold Cc Cu N k r).1 else kLam Cold r

/-- Oracle calls of one node update. Each probe of a `D` search: 3 (two window values, one
rank). Each evaluation of `nodeF`: at most 6 (two window values and one product entry for
each of Z and Z′); a row or column probe evaluates `nodeF` twice, charged 12. One unit per
reported point (`r_j`, mirror rows, re-solved rows and columns). -/
def nodeCost (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k : ℕ) : ℕ :=
  3 * (zoneDs Cc Cu N (k - 1)).2 + 3 * (zoneDs (krev N Cu) (krev N Cc) N (N - (k - 1))).2 +
  ∑ s ∈ nodeRowSet Cold N k, 12 * (nodeRowSearch τ Cold Cc Cu N k s).2 +
  ∑ r ∈ nodeColSet Cold N k, 12 * (nodeColSearch τ Cold Cc Cu N k r).2 +
  (zcols Cc N (k - 1)).length + (zcols (krev N Cu) N (N - (k - 1))).length +
  (nodeRowSet Cold N k).card + (nodeColSet Cold N k).card

/-- Everything the node theorems assume about one phase at grid index `k`: the parent's
matrix before (`Cold`) and after (`Cnew`) the phase, the updated children (`Cc` left, `Cu`
right), F3 for the parent after, agreement off `k`, and `k` absent in one of the versions. -/
structure NodePhase (τ N k : ℕ) (Cold Cnew Cc Cu : ℕ → ℕ → ℕ) : Prop where
  hold : KWin N Cold
  hnew : KWin N Cnew
  hc : KWin N Cc
  hu : KWin N Cu
  hk1 : 1 ≤ k
  hkN : k ≤ N
  prod : ∀ a b, a ≤ b → b ≤ N →
    Cnew a b = min ((Finset.Icc a b).sup (fun m => Cc a m + Cu m b)) τ
  agree : ∀ a b, a ≤ b → b ≤ N → (b < k ∨ k ≤ a) → Cold a b = Cnew a b
  phase : (∀ a, a < k → Cold a k = Cold a (k - 1)) ∨ (∀ a, a < k → Cnew a k = Cnew a (k - 1))

/-! ### Theorem Z′ in the prose's form -/

/-- The rows `s ≤ K` (from 1) of `C` alive at `K` (`φ(s) > K`), increasing. -/
def zrows (C : ℕ → ℕ → ℕ) (N K : ℕ) : List ℕ :=
  ((Finset.Icc 1 K).filter (fun s => K < kPhi C N s)).sort (· ≤ ·)

/-- `s_i`, the `i`-th element of `zrows` (`1 ≤ i ≤ q′`). -/
def zs (C : ℕ → ℕ → ℕ) (N K i : ℕ) : ℕ := (zrows C N K).getD (i - 1) 0

/-- `E` satisfies the prose's recursion for Theorem Z′ (PROOF.md §2), computed for
`i = q′, …, 1`: `E i` is the greatest `a < s_i` (`a ≥ 0`) with
`C_c(a,K] + #{i < i′ ≤ q′ : E i′ ≥ a} < (q′ − i + 1) + C_c(a, s_i]`, and `−1` if there is
none (`−1` lies strictly below the grid index `0` of `−∞`). -/
def IsZoneE (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) (E : ℕ → ℤ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ (zrows Cu N K).length →
    -1 ≤ E i ∧ E i < (zs Cu N K i : ℤ) ∧
    (0 ≤ E i →
      Cc (E i).toNat K + ((Finset.Ioc i (zrows Cu N K).length).filter
        (fun i' => E i ≤ E i')).card < ((zrows Cu N K).length - i + 1) + Cc (E i).toNat (zs Cu N K i)) ∧
    (∀ a : ℕ, E i < (a : ℤ) → a < zs Cu N K i →
      ¬ Cc a K + ((Finset.Ioc i (zrows Cu N K).length).filter (fun i' => (a : ℤ) ≤ E i')).card <
        ((zrows Cu N K).length - i + 1) + Cc a (zs Cu N K i))

/-! ### The tree -/

/-- A position tree: leaves hold point lists, a node's points are its children's in order. -/
inductive PTree where
  | leaf : List Pt → PTree
  | node : PTree → PTree → PTree

/-- The points of a tree, in position order. -/
def PTree.pts : PTree → List Pt
  | .leaf l => l
  | .node a b => a.pts ++ b.pts

/-- Depth (a leaf has depth 0). -/
def PTree.depth : PTree → ℕ
  | .leaf _ => 0
  | .node a b => max a.depth b.depth + 1

/-- Stored kernels: `(φ, λ)` at every node and leaf. -/
inductive STree where
  | leaf : (ℕ → ℕ) → (ℕ → ℕ) → STree
  | node : (ℕ → ℕ) → (ℕ → ℕ) → STree → STree → STree

/-- The stored `φ` at the root. -/
def STree.phi : STree → ℕ → ℕ
  | .leaf p _ => p
  | .node p _ _ _ => p

/-- A window value read from stored deaths by one count: `#{s ∈ (a,b] : φ(s) > b}` (F2). -/
def cntC (phi : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun a b => ((Finset.Ioc a b).filter (fun s => b < phi s)).card

/-- Does some point of `l` have key `kk`? -/
def hasKey (kk : WithBot Key) (l : List Pt) : Bool :=
  l.any (fun p => decide ((key p : WithBot Key) = kk))

/-- `t'` is `t` with only the points of key `kk` changed, leaf by leaf, same shape. -/
def PTree.Phase (kk : WithBot Key) : PTree → PTree → Prop
  | .leaf l, .leaf l' =>
      l.filter (fun p => (key p : WithBot Key) ≠ kk) = l'.filter (fun p => (key p : WithBot Key) ≠ kk)
  | .node a b, .node a' b' => PTree.Phase kk a a' ∧ PTree.Phase kk b b'
  | _, _ => False

/-- Every node and leaf of `t` stores its true kernel on the grid of `ks`. -/
def KTrue (τ : ℕ) (ks : List Key) : PTree → STree → Prop
  | .leaf l, .leaf p m =>
      ∀ i, 1 ≤ i → i ≤ ks.length →
        p i = kPhi (gridC τ l ks) ks.length i ∧ m i = kLam (gridC τ l ks) i
  | .node a b, .node p m sa sb =>
      (∀ i, 1 ≤ i → i ≤ ks.length →
        p i = kPhi (gridC τ (a.pts ++ b.pts) ks) ks.length i ∧
        m i = kLam (gridC τ (a.pts ++ b.pts) ks) i) ∧
      KTrue τ ks a sa ∧ KTrue τ ks b sb
  | _, _ => False

/-- One phase at grid index `k` on the whole tree (`told` before, `tnew` after, `st` the stored
kernels of `told`). A leaf or node is recomputed iff its points contain the key `kAt ks k` in
either version; a node from its old stored `φ` and its children's new stored `φ`, by
`nodePhi`, `nodeLam`. -/
def treeUpdate (τ : ℕ) (ks : List Key) (k : ℕ) : PTree → PTree → STree → STree
  | .leaf l, .leaf l', s =>
      if hasKey (kAt ks k) l || hasKey (kAt ks k) l' then
        .leaf (kPhi (gridC τ l' ks) ks.length) (kLam (gridC τ l' ks))
      else s
  | .node a b, .node a' b', .node p m sa sb =>
      if hasKey (kAt ks k) (a.pts ++ b.pts) || hasKey (kAt ks k) (a'.pts ++ b'.pts) then
        let sa' := treeUpdate τ ks k a a' sa
        let sb' := treeUpdate τ ks k b b' sb
        .node (nodePhi τ (cntC p) (cntC sa'.phi) (cntC sb'.phi) ks.length k)
          (nodeLam τ (cntC p) (cntC sa'.phi) (cntC sb'.phi) ks.length k) sa' sb'
      else .node p m sa sb
  | _, _, s => s

/-- Oracle calls of `treeUpdate`: `nodeCost` at every recomputed node, 1 per recomputed leaf. -/
def treeCost (τ : ℕ) (ks : List Key) (k : ℕ) : PTree → PTree → STree → ℕ
  | .leaf l, .leaf l', _ =>
      if hasKey (kAt ks k) l || hasKey (kAt ks k) l' then 1 else 0
  | .node a b, .node a' b', .node p _ sa sb =>
      if hasKey (kAt ks k) (a.pts ++ b.pts) || hasKey (kAt ks k) (a'.pts ++ b'.pts) then
        treeCost τ ks k a a' sa + treeCost τ ks k b b' sb +
          nodeCost τ (cntC p) (cntC (treeUpdate τ ks k a a' sa).phi)
            (cntC (treeUpdate τ ks k b b' sb).phi) ks.length k
      else 0
  | _, _, _ => 0

/-! ### Queries: folding nodes by F3 -/

/-- The capped (max,+) product of two window matrices. -/
def capProd (τ : ℕ) (C₁ C₂ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun a b => min ((Finset.Icc a b).sup (fun m => C₁ a m + C₂ m b)) τ

/-- The fold of a list of pieces (in position order) by `capProd`. -/
def capFold (τ : ℕ) (ks : List Key) (Ds : List (List Pt)) : ℕ → ℕ → ℕ :=
  Ds.foldr (fun D C => capProd τ (gridC τ D ks) C) (fun _ _ => 0)

end RangeLIS
