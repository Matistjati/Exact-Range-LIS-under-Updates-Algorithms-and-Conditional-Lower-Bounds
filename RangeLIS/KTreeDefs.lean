import RangeLIS.UpdateDefs
import RangeLIS.InstanceRun

/-!
# The capped kernel tree over a run of assignments (definitions only)

Trusted surface for R4 (target `T-S4`: the pivot design of R2 with the capped kernel tree of
`lemma-kernel-update-linear-tau` instead of the block fold). Prose:
`research/2026-11-10-delete-phase-product/PROOF.md` §3–§4 and the design document under
`solution/kernel_tree/`.

* `posTree A lo len`: the balanced position tree over positions `lo .. lo+len−1`; a leaf holds
  the (at most one) point of its position.
* An assignment `A[x] := y` is two phases (PROOF.md §1): the old point of `x` (if any) becomes
  absent, then the new one (if any) present. Each phase is `treeUpdate` at the grid index of the
  key that changes (`keyIdx`). Positions `≥ n` are ignored, as `List.set` ignores them.
* The key universe `ks` is fixed for the whole run and must contain the keys of every array
  the run passes through (a universe key absent from the current array is allowed). The real
  structure stores keys, not grid indices; that this choice changes nothing is not stated.
* `kBuild` stores the true kernels directly (preprocessing is not modelled).
* `kQuery` reads only stored deaths: the canonical nodes of `[l, r]` (`kPieces`), each node's
  window matrix by counting (`cntC`), folded by F3 (`capProd`) and read at `(−∞, max key]`.
-/

namespace RangeLIS

/-- The balanced position tree over positions `lo, …, lo + len − 1`. -/
def posTree (A : Arr) (lo len : ℕ) : PTree :=
  if h : len ≤ 1 then .leaf (if len = 0 then [] else pts A lo lo)
  else .node (posTree A lo (len / 2)) (posTree A (lo + len / 2) (len - len / 2))
termination_by len
decreasing_by all_goals omega

/-- Stored kernels computed directly (the true kernel at every node). -/
def kBuild (τ : ℕ) (ks : List Key) : PTree → STree
  | .leaf l => .leaf (kPhi (gridC τ l ks) ks.length) (kLam (gridC τ l ks))
  | .node a b =>
      .node (kPhi (gridC τ (a.pts ++ b.pts) ks) ks.length) (kLam (gridC τ (a.pts ++ b.pts) ks))
        (kBuild τ ks a) (kBuild τ ks b)

/-- The grid index (from 1) of a key in the universe. -/
def keyIdx (ks : List Key) (kk : Key) : ℕ := ks.idxOf kk + 1

/-- One assignment `A[x] := y` on the stored tree: a delete phase for the old point of `x`,
then an insert phase for the new one; both by `treeUpdate`. -/
def kStep (τ : ℕ) (ks : List Key) (A : Arr) (op : ℕ × Option ℤ) (st : STree) : STree :=
  let n := A.length
  let x := op.1
  let A₁ := A.set x none
  let A₂ := A.set x op.2
  if x < n then
    let st₁ := match get A x with
      | some v => treeUpdate τ ks (keyIdx ks (key (x, v))) (posTree A 0 n) (posTree A₁ 0 n) st
      | none => st
    match op.2 with
    | some w => treeUpdate τ ks (keyIdx ks (key (x, w))) (posTree A₁ 0 n) (posTree A₂ 0 n) st₁
    | none => st₁
  else st

/-- Oracle calls of `kStep` (`treeCost` of its phases). -/
def kStepCost (τ : ℕ) (ks : List Key) (A : Arr) (op : ℕ × Option ℤ) (st : STree) : ℕ :=
  let n := A.length
  let x := op.1
  let A₁ := A.set x none
  let A₂ := A.set x op.2
  if x < n then
    let c₁ := match get A x with
      | some v => treeCost τ ks (keyIdx ks (key (x, v))) (posTree A 0 n) (posTree A₁ 0 n) st
      | none => 0
    let st₁ := match get A x with
      | some v => treeUpdate τ ks (keyIdx ks (key (x, v))) (posTree A 0 n) (posTree A₁ 0 n) st
      | none => st
    c₁ + match op.2 with
    | some w => treeCost τ ks (keyIdx ks (key (x, w))) (posTree A₁ 0 n) (posTree A₂ 0 n) st₁
    | none => 0
  else 0

/-- A run of assignments from `A`, with the stored tree `st` of `A`. -/
def kRun (τ : ℕ) (ks : List Key) : Arr → List (ℕ × Option ℤ) → STree → STree
  | _, [], st => st
  | A, op :: ops, st => kRun τ ks (A.set op.1 op.2) ops (kStep τ ks A op st)

/-- Stored `φ` of the canonical nodes of `[l, r]` in the subtree over `lo .. lo+len−1`
(`st` mirrors `posTree _ lo len`), in position order. -/
def kPieces (st : STree) (lo len l r : ℕ) : List (ℕ → ℕ) :=
  if r < lo ∨ lo + len ≤ l ∨ len = 0 then []
  else if l ≤ lo ∧ lo + len ≤ r + 1 then [st.phi]
  else match st with
    | .node _ _ sa sb => kPieces sa lo (len / 2) l r ++ kPieces sb (lo + len / 2) (len - len / 2) l r
    | .leaf _ _ => []
termination_by len
decreasing_by all_goals omega

/-- The capped answer of `[l, r]` from stored data: fold the canonical nodes' window matrices
(read by counting stored deaths) and read the full key window `(−∞, k_N]`. -/
def kQuery (τ N : ℕ) (st : STree) (n l r : ℕ) : ℕ :=
  ((kPieces st 0 n l r).foldr (fun φ C => capProd τ (cntC φ) C) (fun _ _ => 0)) 0 N

end RangeLIS
