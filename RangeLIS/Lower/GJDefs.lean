import RangeLIS.Lower.Reduction

/-!
# `lemma-gj-rect-embedding`: the rectangular Gawrychowski–Janczewski embedding

Formalises `research/2026-11-01-tradeoff/REPORT.md` §2 "Embedding (GJ21 §3, rectangular)"
as pinned by `research/2026-11-01-tradeoff/code/gj_embed.py` (check `gj-embedding`), which
is GJ21 §3 (`papers/2021-conditional-lower-bounds-dynamic-LIS.md`) with a `C × R` matrix.

`C` = number of outputs (queries per round), `R` = vector length (updates per round),
`n := max R C + 1` (spacing only). Weighted points, 0-based `i < R`, `j < C`:

| point | x | y | weight |
|---|---|---|---|
| `l_{i,j}` | `j(2n+1)+i+2` | `i(3n+1)+2n+j+1` | `3(C−j)` |
| `l'_{i,j}` | `(j+1)(2n+1)−i` | `i(3n+1)+2n−j` | `3(C−j)+A[j][i]` |
| `a_j` | `j(2n+1)+1` | `n−j` | 1 |
| `b_i` | `2n(n+1)−i` | `(i+1)(3n+1)` | two cells |
| `r_{i,j}` | `(2n+j)(n+1)+i+1` | `(i+1)(3n+1)+j+1` | `3(j+1)` |
| `a'_{C−1−j}` | `(2n+j+1)(n+1)` | `3n(n+1)−j` | 1 |

A weight-`w` point `(x, y)` is `w` array cells at positions `x·W+t` with values `y·W+t`,
`t < w`; `b_i` is always the two cells `(y·W, y·W + v_i)`. Query `j` is the range from the
(first) cell of `a_j` to the (last) cell of `a'_j`.

**Deliberate differences from the prose / script.**
1. *The array is given in position order by explicit concatenation* (`gjVals`), not by
   sorting cells by `x·W+t`: left column `j = 0..C−1` is `a_j`, then `l_{0,j} … l_{R−1,j}`,
   then `l'_{R−1,j} … l'_{0,j}`; then `b_{R−1} … b_0`; then right column `j = 0..C−1` is
   `r_{0,j} … r_{R−1,j}`, then `a'_{C−1−j}`. This is the order of the x-coordinates above.
   `gjArrRef` (same file) is the literal transcription (cells sorted by position);
   `Smoke/LowerGJ.lean` checks `gjArr = gjArrRef` on every tested instance. The equality is
   tested, not proved.
2. *`W` is a parameter* with hypothesis `3C+1 ≤ W`; the script uses
   `W = (max weight) + 2 ∈ {3C+2, 3C+3}` (`gjWRef`), which satisfies it.
3. The matrix is `A : ℕ → ℕ → Bool` read at `A j i`, `j < C`, `i < R`.
4. The formula needs `0 < R` (the prose has `R − 1`; for `R = 0` see `Smoke/LowerGJ.lean`).
-/

namespace RangeLIS.Lower

/-- The cells of a weight-`w` point with y-coordinate `y`: values `y·W + t`, `t < w`. -/
def run (W y w : ℕ) : List ℤ := (List.range w).map (fun t => ((y * W + t : ℕ) : ℤ))

/-- `n = max(R, C) + 1`. -/
def gjN (R C : ℕ) : ℕ := max R C + 1

/-! y-coordinates (`n` is `gjN R C`). -/
def gjYa (n j : ℕ) : ℕ := n - j
def gjYl (n i j : ℕ) : ℕ := i * (3 * n + 1) + 2 * n + j + 1
def gjYt (n i j : ℕ) : ℕ := i * (3 * n + 1) + 2 * n - j
def gjYb (n i : ℕ) : ℕ := (i + 1) * (3 * n + 1)
def gjYr (n i j : ℕ) : ℕ := (i + 1) * (3 * n + 1) + j + 1
/-- y of the `a'` point that closes right column `j` (it is `a'_{C−1−j}`). -/
def gjYa' (n j : ℕ) : ℕ := 3 * n * (n + 1) - j

/-- Left column `j`: `a_j`, then `l_{0,j} … l_{R−1,j}`, then `l'_{R−1,j} … l'_{0,j}`. -/
def gjLeftCol (R C W : ℕ) (A : ℕ → ℕ → Bool) (j : ℕ) : List ℤ :=
  run W (gjYa (gjN R C) j) 1 ++
  (List.range R).flatMap (fun i => run W (gjYl (gjN R C) i j) (3 * (C - j))) ++
  (List.range R).reverse.flatMap
    (fun i => run W (gjYt (gjN R C) i j) (3 * (C - j) + (A j i).toNat))

/-- The two cells of `b_i`: `(y·W, y·W + v_i)`. -/
def gjBCells (R C W : ℕ) (v : ℕ → Bool) (i : ℕ) : List ℤ :=
  [((gjYb (gjN R C) i * W : ℕ) : ℤ), ((gjYb (gjN R C) i * W + (v i).toNat : ℕ) : ℤ)]

/-- The centre: `b_{R−1} … b_0`. -/
def gjMid (R C W : ℕ) (v : ℕ → Bool) : List ℤ :=
  (List.range R).reverse.flatMap (gjBCells R C W v)

/-- Right column `j`: `r_{0,j} … r_{R−1,j}`, then `a'_{C−1−j}`. -/
def gjRightCol (R C W : ℕ) (j : ℕ) : List ℤ :=
  (List.range R).flatMap (fun i => run W (gjYr (gjN R C) i j) (3 * (j + 1))) ++
  run W (gjYa' (gjN R C) j) 1

/-- All left columns. -/
def gjLeft (R C W : ℕ) (A : ℕ → ℕ → Bool) : List ℤ :=
  (List.range C).flatMap (gjLeftCol R C W A)

/-- The values of the array, in position order. -/
def gjVals (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) : List ℤ :=
  gjLeft R C W A ++ gjMid R C W v ++ (List.range C).flatMap (gjRightCol R C W)

/-- The embedding array of matrix `A` and vector `v` (every slot present). -/
def gjArr (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) : Arr :=
  (gjVals R C W A v).map some

/-- Left end of query `j`: the position of the cell of `a_j`. -/
def gjQL (R C W : ℕ) (A : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ((List.range j).flatMap (gjLeftCol R C W A)).length

/-- Right end of query `j` (inclusive): the position of the cell of `a'_j`, which closes
right column `C−1−j`. -/
def gjQR (R C W : ℕ) (A : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  (gjLeft R C W A).length + 2 * R +
    ((List.range (C - j)).flatMap (gjRightCol R C W)).length - 1

/-- The constant of query `j`. -/
def gjK (R C j : ℕ) : ℕ := 3 * (C - j) * (R - 1) + 3 * (C - j) * (C - j + 1) + 3

/-- Position of the second cell of `b_i` (the one an update of `v_i` assigns). -/
def gjBPos (R C W : ℕ) (A : ℕ → ℕ → Bool) (i : ℕ) : ℕ :=
  (gjLeft R C W A).length + 2 * (R - 1 - i) + 1

/-- The value assigned there when `v_i := b`. -/
def gjBVal (R C W : ℕ) (i : ℕ) (b : Bool) : ℤ := ((gjYb (gjN R C) i * W + b.toNat : ℕ) : ℤ)

/-- Number of ones in the `C × R` matrix. -/
def ones (R C : ℕ) (A : ℕ → ℕ → Bool) : ℕ :=
  ((List.range C).map (fun j => ((List.range R).map (fun i => (A j i).toNat)).sum)).sum

/-! ### The literal transcription of `gj_embed.py` (for the smoke test only) -/

/-- A weighted point `(x, y, w)`. -/
structure WPt where
  x : ℕ
  y : ℕ
  w : ℕ
  deriving Repr, DecidableEq

/-- The weighted points of `gj_embed.py`'s `build`, except the `b_i`. -/
def gjPtsRef (R C : ℕ) (A : ℕ → ℕ → Bool) : List WPt :=
  let n := gjN R C
  ((List.range R).flatMap fun i => (List.range C).flatMap fun j =>
    [⟨j * (2 * n + 1) + i + 2, i * (3 * n + 1) + 2 * n + j + 1, 3 * (C - j)⟩,
     ⟨(j + 1) * (2 * n + 1) - i, i * (3 * n + 1) + 2 * n - j, 3 * (C - j) + (A j i).toNat⟩,
     ⟨(2 * n + j) * (n + 1) + i + 1, (i + 1) * (3 * n + 1) + j + 1, 3 * (j + 1)⟩]) ++
  ((List.range C).flatMap fun j =>
    [⟨j * (2 * n + 1) + 1, n - j, 1⟩, ⟨(2 * n + j + 1) * (n + 1), 3 * n * (n + 1) - j, 1⟩])

/-- The script's `W`: the largest weight (the `b_i` count as weight 2) plus 2. -/
def gjWRef (R C : ℕ) (A : ℕ → ℕ → Bool) : ℕ :=
  (((gjPtsRef R C A).map WPt.w).foldr max (if R = 0 then 0 else 2)) + 2

/-- The script's cells `(position, value)`: `(x·W+t, y·W+t)`, and for `b_i` the two cells
`(x·W, y·W)`, `(x·W+1, y·W+v_i)`. -/
def gjCellsRef (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) : List (ℕ × ℤ) :=
  let n := gjN R C
  ((gjPtsRef R C A).flatMap fun p =>
    (List.range p.w).map fun t => (p.x * W + t, ((p.y * W + t : ℕ) : ℤ))) ++
  ((List.range R).flatMap fun i =>
    [((2 * n * (n + 1) - i) * W, (((i + 1) * (3 * n + 1) * W : ℕ) : ℤ)),
     ((2 * n * (n + 1) - i) * W + 1, (((i + 1) * (3 * n + 1) * W + (v i).toNat : ℕ) : ℤ))])

/-- The script's array: the cells sorted by position. -/
def gjArrRef (R C W : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) : Arr :=
  ((gjCellsRef R C W A v).mergeSort (fun p q => decide (p.1 ≤ q.1))).map (fun p => some p.2)

end RangeLIS.Lower
