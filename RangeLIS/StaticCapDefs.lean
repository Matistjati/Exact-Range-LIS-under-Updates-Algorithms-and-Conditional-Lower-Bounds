import RangeLIS.StaticMain
import RangeLIS.CappedFromStaticScan

/-!
# A transposed-tree node's capped kernel from the static oracle (definitions only)

Added 2026-11-18 (agent "staticcap"), NEEDS REVIEW. Prose:
`results/range-lis/research/2026-11-16-range-advance/REPORT.md` §1–§2 (the Python `capbuild.py`),
`FORMALIZATION.md` there, and the registry lead `lead-transposed-static-rebuild`.

**The object.** A node of the transposed tree (`TTreeRealDefs.lean`) stores the τ-capped
POSITION kernel of its elements `D` on the grid `0..n` (`KerOK τ n D φ μ`, with
`φ = kPhi (posC τ D) n`). `scNode τ n D` computes the row part of that kernel for the present
rows, from `D` given in POSITION order, in four stages:

1. *Compaction*: `scArr D` is the array of the values of `D`, one present slot per element
   (compact position `j` is `D[j]`). Values are not compacted; equal values stay strict.
2. *SO*: `scIndex` is `sBuild` (`StaticDefs.lean`) verbatim, except that it also returns the
   uncapped compact deaths `φ∞` it already has (the row view of `sKernel`, `none ↦ m + 1`),
   charged one pass. `(scIndex a).1.1 = (sBuild a).1` and its count is `(sBuild a).2` plus the
   number of present slots, which is `m` for the compacted `scArr` (`StaticCap.lean`).
3. *Saturation sweep* (`CappedFromStaticScan.lean`'s `capSeek`/`capSweep`, with the step counts
   of the oracle it calls): `cSeek`/`cSweep` are `capSeek`/`capSweep` for an oracle `Q` that
   returns `(value, steps)`; they add the oracle's steps plus one per call and one per row.
   The oracle is `soQ idx`: the compact window `(a, b]` is the compact range `a .. b−1`, one
   `sQuery`; an empty window (`b ≤ a`) is answered `0` without a query (one step).
   The capped compact deaths are `min φ∞ σ_τ` (`kPhi_cap_eq_min`).
4. *Translation*: a finite compact death `c ∈ 1..m` becomes the grid index `D[c−1].1 + 1` (an
   array lookup, `scTr`); `m + 1` (none) becomes `n + 1`. The output lists
   `(D[j].1 + 1, death)` for every element, in position order.

**Cost.** The unit is SO's (`StaticDefs.lean` header): one step per list cell read by a linear
pass, `List.toArray` charged, `Array.getD` free (`O(1)`), arithmetic and comparisons free.
`scNode` charges `9m + 1` for its own passes: `D.length` (m), `scArr` (m), `zipWith` (2m),
the label map (m), `toArray` (m), the translation map (m), `zip` (2m).

**Not here.** The column view (`λ`), the stored-tree installation, dominance stores, and sorting
`D` into position order are not part of `scNode`.
-/

namespace RangeLIS

/-- The compact array of a node: the values of `D` (in position order), all present. -/
def scArr (D : List Pt) : Arr := D.map (fun p => some p.2)

/-- `sBuild`, also returning the uncapped deaths of the rows (label order), `none ↦ n + 1`. -/
def scIndex (a : Arr) : (SIdx × List ℕ) × ℕ :=
  let n := a.length
  let k := sKernel a
  let V := k.1.1.map (fun e => (e.1, e.2.getD (n + 1)))
  let T := mtBuild V.length V
  ((⟨n, T.1.1⟩, V.map Prod.snd), k.2 + T.2 + 3 * n + 1 + V.length)

/-- The window `(a, b]` of the compact grid (compact positions `a .. b−1`) by one SO query. -/
def soQ (idx : SIdx) (a b : ℕ) : ℕ × ℕ :=
  if b ≤ a then (0, 1)
  else
    let q := sQuery idx a (b - 1)
    (q.1, q.2 + 1)

/-- The window function the sweep reads (values only). -/
def soH (idx : SIdx) (a b : ℕ) : ℕ := (soQ idx a b).1

/-- `capSeek` with a costed oracle: `(endpoint, steps)`. -/
def cSeek (Q : ℕ → ℕ → ℕ × ℕ) (τ s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, b => (b, 1)
  | fuel + 1, b =>
    let q := Q s b
    if τ ≤ q.1 then (b, q.2 + 1)
    else
      let r := cSeek Q τ s fuel (b + 1)
      (r.1, r.2 + q.2 + 1)

/-- `capSweep` with a costed oracle: `(thresholds, final pointer, steps)`. -/
def cSweep (Q : ℕ → ℕ → ℕ × ℕ) (N τ : ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ × ℕ
  | 0, _, b => ([], b, 1)
  | rows + 1, s, b =>
    let start := max b s
    let q := cSeek Q τ s (N + 1 - start) start
    let rest := cSweep Q N τ rows (s + 1) q.1
    (q.1 :: rest.1, rest.2.1, q.2 + rest.2.2 + 1)

/-- A compact death `c` as a grid index of the node: `PA[c−1]` (the label of the `c`-th
element) if `c ≤ m`, else `n + 1`. -/
def scTr (PA : Array ℕ) (m n c : ℕ) : ℕ := if c ≤ m then PA.getD (c - 1) 0 else n + 1

/-- **The node build.** `D`: the node's elements in position order, positions `< n`.
Returns `(label, capped death)` for every element, in position order, and the steps. -/
def scNode (τ n : ℕ) (D : List Pt) : List (ℕ × ℕ) × ℕ :=
  let m := D.length
  let a := scArr D
  let I := scIndex a
  let sw := cSweep (soQ I.1.1) m τ m 1 1
  let cap := List.zipWith min I.1.2 sw.1
  let L := D.map (fun p => p.1 + 1)
  let PA := L.toArray
  let out := L.zip (cap.map (scTr PA m n))
  (out, I.2 + sw.2.2 + 9 * m + 1)

/-- Reading a row view as a death function on the grid: the death stored for label `i`, and
`i` itself for a label without an entry (an absent position dies at once). -/
def rowPhi (out : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((out.find? (fun e => decide (e.1 = i))).map Prod.snd).getD i

end RangeLIS
