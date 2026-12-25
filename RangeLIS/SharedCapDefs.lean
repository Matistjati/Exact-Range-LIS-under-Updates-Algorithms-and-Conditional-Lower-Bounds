import RangeLIS.StaticCapDefs

/-!
# Capping an uncapped kernel from its two views in one two-pointer pass (definitions only)

Added 2026-11-18 (agent "sharedcap"), NEEDS REVIEW. Prose: registry lead
`lead-shared-transposed-kernel-build`, `results/range-lis/research/2026-11-18-kernel/REPORT.md`
§"Capping from rows and columns" and its prototype `capped_rows` in `shared.py` there.

**Input.** SO's two views of an uncapped kernel (`StaticDefs.lean`): the row view `R` lists
`(s, some φ(s))`, or `(s, none)` for an infinite death, by increasing label; the col view `K`
lists `(c, some r)` (the row `r` that dies at column `c`) or `(c, none)`, over the same labels.
Labels may be sparse (any increasing naturals); the pass only compares them. `n` is the grid
size: `none` is read as the sentinel `n + 1`.

**The pass** (`tpPass`), with `ℓ_t` the `t`-th label. Both views are turned into arrays
(`List.toArray`, charged). Rows are processed in label order (`i`), the right pointer `j` counts
the columns already swept (the window of row `ℓ_i` is `(ℓ_i, ℓ_{j−1}]`), and `live` is the
number of rows of the window still alive at `ℓ_{j−1}`:

1. `j := max j (i + 1)` (the left edge overtook the pointer: empty window, `live` is `0`).
2. `tpAdv`: while `live < τ` and `j < m`: sweep column `ℓ_j`; it adds its own row (`+1`) and
   kills its owner if the owner lies strictly after `ℓ_i` (`−1`; `oAfter`); `j := j + 1`.
3. The threshold is `ℓ_{j−1}` if `τ ≤ live`, else `n + 1`. Emit `(ℓ_i, min (φ(ℓ_i)) threshold)`.
4. If row `ℓ_{i+1}` lies in the window (`i + 1 < j`) and is alive at `ℓ_{j−1}`, `live := live − 1`.

**The unit of cost** is SO's (`StaticDefs.lean` header): one step per list cell read by a pass
(`List.toArray` charged: `|R| + |K|`), `Array.getD`, `Array.size`, arithmetic, comparisons and
`Option` operations free. A loop charges one step per iteration: `tpAdv` one per call (each
call sweeps one column, the last one stops), `tpRows` one per call (one per row, plus the
stop). `tpPass` charges `|R| + |K| + 1`.

**Auxiliary space** (a reading, not a theorem in a space model): given the two views already as
arrays, the loop state between rows is `(i, j, live)` (plus fuel) and `tpAdv`'s is `(j, live)`.
As written, `tpPass` copies the list views into arrays (Θ(m) words, charged as time) and `tpRows`
builds its output non-tail-recursively (AGENT_REVIEW25 S1).

`tpNode τ n D` is the node build with this pass in place of `scNode`'s saturation sweep: the
compact array `scArr D`, SO's kernel `sKernel` (no merge-sort tree, no queries), `tpPass` on
its two views with grid `m`, and `scNode`'s translation `scTr`. It charges `7m + 1` for its own
passes: `D.length`, `scArr`, the label map, `toArray`, the death map, `zip` (two lists).
-/

namespace RangeLIS

/-- `o` names a row strictly after `s` (`none`: no row). -/
def oAfter (s : ℕ) (o : Option ℕ) : Bool := o.any (fun r => decide (s < r))

/-- The right pointer. Row label `s`, `m` columns. From pointer `j` and count `live`: sweep
columns while `live < τ`. Returns `(j, live, steps)`. -/
def tpAdv (τ s m : ℕ) (KA : Array (ℕ × Option ℕ)) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, j, live => (j, live, 1)
  | fuel + 1, j, live =>
    if live < τ ∧ j < m then
      let live' := if oAfter s (KA.getD j (0, none)).2 then live else live + 1
      let q := tpAdv τ s m KA fuel (j + 1) live'
      (q.1, q.2.1, q.2.2 + 1)
    else (j, live, 1)

/-- The row loop, from row index `i` with pointer `j` and count `live`. -/
def tpRows (τ n m : ℕ) (RA KA : Array (ℕ × Option ℕ)) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | 0, _, _, _ => ([], 1)
  | fuel + 1, i, j, live =>
    if m ≤ i then ([], 1)
    else
      let e := RA.getD i (0, none)
      let j0 := max j (i + 1)
      let a := tpAdv τ e.1 m KA (m - j0) j0 live
      let b := (RA.getD (a.1 - 1) (0, none)).1
      let th := if τ ≤ a.2.1 then b else n + 1
      let live' := if i + 1 < a.1 ∧ b < (RA.getD (i + 1) (0, none)).2.getD (n + 1)
        then a.2.1 - 1 else a.2.1
      let rest := tpRows τ n m RA KA fuel (i + 1) a.1 live'
      ((e.1, min (e.2.getD (n + 1)) th) :: rest.1, rest.2 + a.2.2 + 1)

/-- **The two-pointer pass.** Row view `R`, col view `K`, cap `τ`, grid size `n`. Returns
`(label, capped death)` for every row of `R`, in order, and the steps. -/
def tpPass (τ n : ℕ) (R K : View) : List (ℕ × ℕ) × ℕ :=
  let RA := R.toArray
  let KA := K.toArray
  let g := tpRows τ n RA.size RA KA RA.size 0 0 0
  (g.1, g.2 + R.length + K.length + 1)

/-- **The node build with the pass.** `D`: the node's elements in position order, positions
`< n`. Same output as `scNode` (`tpNode_eq_scNode`). -/
def tpNode (τ n : ℕ) (D : List Pt) : List (ℕ × ℕ) × ℕ :=
  let m := D.length
  let k := sKernel (scArr D)
  let p := tpPass τ m k.1.1 k.1.2
  let L := D.map (fun e => e.1 + 1)
  let PA := L.toArray
  let out := L.zip (p.1.map (fun e => scTr PA m n e.2))
  (out, k.2 + p.2 + 7 * m + 1)

end RangeLIS
