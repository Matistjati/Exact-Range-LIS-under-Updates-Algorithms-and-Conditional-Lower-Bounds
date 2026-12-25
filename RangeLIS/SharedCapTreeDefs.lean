import RangeLIS.SharedCapDefs
import RangeLIS.StaticCapKer
import RangeLIS.TTreeRealDefs

/-!
# The shared bottom-up build of a TT subtree (definitions only)

Added 2026-11-18 (agent "sharedcap"), NEEDS REVIEW. Prose: registry lead
`lead-shared-transposed-kernel-build`, `results/range-lis/research/2026-11-18-kernel/REPORT.md`
§"Sharing the uncapped products" and `build` in `shared.py` there.

`shBuild τ n sh L`: the leaves `L` of the shape `sh`, in KEY order (TT's order), positions
`< n`. Once for the whole subtree (`m = |L|`): sort the elements by position (`msort`), keep the
sorted positions as an array `PA`, and let `d = ⌊log₂ m⌋ + 1`. Then `shGo` walks the shape
bottom-up:

* a leaf `p` gets the compact label `rank(p) + 1` (`shRank`: binary search of `p.1` in `PA`)
  and the views `[(c, none)]`, `[(c, none)]` (a single element has no finite death);
* an internal node takes its children's UNCAPPED views (low keys `A`, high keys `B`) and forms
  SO's product exactly as `kern` does: `ant d 0 (mergeL A.rows (diagV B.rows))
  (mergeL B.cols (diagV A.cols))`;
* every node and leaf runs the two-pointer pass `tpPass τ m` on its uncapped views (compact
  grid `0..m`), translates labels and deaths back to the grid `0..n` (`shTr`: `c ≤ m ↦ PA[c−1]+1`,
  else `n + 1`), stores `(rowPhi out, colLam out)` (the readings `StaticCapDefs.lean` and
  `StaticCapKer.lean` define), and hands its uncapped views to the parent.

**Charges** (SO's unit, `StaticDefs.lean` header): `shBuild` `msort` plus `3m + 1` (`L.length`,
the position map, `toArray`). A leaf: the binary-search probes plus `3|L| + 1` (rank map, view
map, translation map). An internal node: `ant`'s count, the pass's count, and `8|L| + 1`
(`l.size`, `take`, `drop`, two `diagV`, two `mergeL`, the translation map).
-/

namespace RangeLIS

/-- Position order on points, as a Boolean. -/
def posLe (p q : Pt) : Bool := decide (p.1 ≤ q.1)

/-- The rank of position `x` among the sorted positions `PA`: the least index `i` with
`x ≤ PA[i]`, by binary search; `(rank, probes)`. -/
def shRank (PA : Array ℕ) (x : ℕ) : ℕ × ℕ :=
  bsearch (fun i => decide (x ≤ PA.getD i 0)) 0 PA.size

/-- A compact label back on the grid `0..n`: `c ∈ 1..m ↦ PA[c−1] + 1`, otherwise `n + 1`. -/
def shTr (PA : Array ℕ) (n c : ℕ) : ℕ := if c ≤ PA.size then PA.getD (c - 1) 0 + 1 else n + 1

/-- The bottom-up walk. Returns the tree, the stored kernels, the node's UNCAPPED views
(compact labels), and the steps. -/
def shGo (τ n d : ℕ) (PA : Array ℕ) : WTree → List Pt → (ETree × STree × (View × View)) × ℕ
  | .leaf, L =>
    let r := L.map (fun p => shRank PA p.1)
    let V : View := r.map (fun x => (x.1 + 1, none))
    let c := tpPass τ PA.size V V
    let out := c.1.map (fun e => (shTr PA n e.1, shTr PA n e.2))
    ((.leaf L.head?, .leaf (rowPhi out) (colLam out), (V, V)),
      (r.map Prod.snd).sum + c.2 + 3 * L.length + 1)
  | .node l r, L =>
    let k := l.size
    let A := shGo τ n d PA l (L.take k)
    let B := shGo τ n d PA r (L.drop k)
    let P := ant d 0 (mergeL A.1.2.2.1 (diagV B.1.2.2.1)) (mergeL B.1.2.2.2 (diagV A.1.2.2.2))
    let c := tpPass τ PA.size P.1.1 P.1.2
    let out := c.1.map (fun e => (shTr PA n e.1, shTr PA n e.2))
    ((.node A.1.1 B.1.1, .node (rowPhi out) (colLam out) A.1.2.1 B.1.2.1, P.1),
      A.2 + B.2 + P.2 + c.2 + 8 * L.length + 1)

/-- **The shared build** of a subtree of shape `sh` with leaves `L` (key order). -/
def shBuild (τ n : ℕ) (sh : WTree) (L : List Pt) : (ETree × STree) × ℕ :=
  let m := L.length
  let S := msort posLe m L
  let PA := (S.1.map Prod.fst).toArray
  let g := shGo τ n (Nat.log 2 m + 1) PA sh L
  ((g.1.1, g.1.2.1), S.2 + g.2 + 3 * m + 1)

end RangeLIS
