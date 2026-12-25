import RangeLIS.Lower.GJDefs

/-!
# `lemma-gadget-b-min`: agent B's min-weight gadget, size `O(QT·min(Q,T))`

Formalises `research/2026-11-01-tradeoff/agentB/REPORT.md` §1 "Construction" and "Claim",
as implemented by `research/2026-11-01-tradeoff/agentB/exp/e10_gadget.py` (design `min`)
and, for the point-assignment model, `e11_gadget_big.py` (`build_assign`).

`Q` queries = columns `j`, `T` toggles = rows `i`; `X = 2T+1`, `Y = 3Q+1`, `X0 = QX+T+1`:

| point | x | y | weight |
|---|---|---|---|
| chain `l_{j,i}` | `jX+i+2` | `iY+2Q+j+1` | `3·min(Q−j, i+1)` |
| turn `l'_{j,i}` | `(j+1)X−i` | `iY+2Q−j` | `3·min(Q−j, i+1) + M[j][i]` |
| `a_j` | `jX+1` | `Q−j` | 1 |
| toggle `b_i` | `QX+T−i` | `(i+1)Y` if `v_i`, else value `−1` | 1 |
| `r_{i,j'}` | `X0+j'(T+1)+i+1` | `(i+1)Y+j'+1` | `3·min(j'+1, T−i)` |
| `a'_j` | `X0+(Q−j)(T+1)` | `Ytop+j` | 1 |

A weight-`w` point is `w` cells with values `y·S+k`, `k < w`; an absent toggle is one cell
of value `−1`. Query `j` is the slab from `a_j` to `a'_j`.

**Deliberate differences from the prose / script.**
1. *The array is given in position order by explicit concatenation* (as in `GJ.lean`): left
   column `j` is `a_j`, `l_{j,0} … l_{j,T−1}`, `l'_{j,T−1} … l'_{j,0}`; then
   `b_{T−1} … b_0`; then right column `j'` is `r_{0,j'} … r_{T−1,j'}`, then `a'_{Q−1−j'}`.
   `minArrRef` is the literal transcription (cells sorted by position); `Smoke/LowerB.lean`
   checks equality. Tested, not proved.
2. *`S` is a parameter* with `3·min(Q,T)+1 ≤ S`; the script uses `(max weight) + 1`.
3. `Ytop = (T+1)Y + Q + 5` as in `e10_gadget.py` (the prose does not define it).
4. Point-assignment model only (registry: "'absent' meaning value −1"); the deletion model
   of `e10_gadget.py` (toggle absent from the array) is not stated.
-/

namespace RangeLIS.Lower

/-! y-coordinates. -/
def minYa (Q j : ℕ) : ℕ := Q - j
def minYl (Q j i : ℕ) : ℕ := i * (3 * Q + 1) + 2 * Q + j + 1
def minYt (Q j i : ℕ) : ℕ := i * (3 * Q + 1) + 2 * Q - j
def minYb (Q i : ℕ) : ℕ := (i + 1) * (3 * Q + 1)
def minYr (Q i j' : ℕ) : ℕ := (i + 1) * (3 * Q + 1) + j' + 1
/-- y of the `a'` point that closes right column `j'` (it is `a'_{Q−1−j'}`, at `Ytop + Q−1−j'`). -/
def minYa' (Q T j' : ℕ) : ℕ := (T + 1) * (3 * Q + 1) + Q + 5 + (Q - 1 - j')

/-- Left column `j`. -/
def minLeftCol (Q T S : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) : List ℤ :=
  run S (minYa Q j) 1 ++
  (List.range T).flatMap (fun i => run S (minYl Q j i) (3 * min (Q - j) (i + 1))) ++
  (List.range T).reverse.flatMap
    (fun i => run S (minYt Q j i) (3 * min (Q - j) (i + 1) + (M j i).toNat))

/-- The value of the cell of toggle `i`: `y·S` when present, `−1` when absent. -/
def minTVal (Q S : ℕ) (i : ℕ) (b : Bool) : ℤ := if b then ((minYb Q i * S : ℕ) : ℤ) else -1

/-- The centre: toggles `T−1 … 0`, one cell each. -/
def minMid (Q T S : ℕ) (v : ℕ → Bool) : List ℤ :=
  (List.range T).reverse.map (fun i => minTVal Q S i (v i))

/-- Right column `j'`. -/
def minRightCol (Q T S : ℕ) (j' : ℕ) : List ℤ :=
  (List.range T).flatMap (fun i => run S (minYr Q i j') (3 * min (j' + 1) (T - i))) ++
  run S (minYa' Q T j') 1

/-- All left columns. -/
def minLeft (Q T S : ℕ) (M : ℕ → ℕ → Bool) : List ℤ :=
  (List.range Q).flatMap (minLeftCol Q T S M)

/-- The values of the array in position order. -/
def minVals (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List ℤ :=
  minLeft Q T S M ++ minMid Q T S v ++ (List.range Q).flatMap (minRightCol Q T S)

/-- The gadget array. -/
def minArr (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : Arr :=
  (minVals Q T S M v).map some

/-- Left end of query `j`: the cell of `a_j`. -/
def minQL (Q T S : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ((List.range j).flatMap (minLeftCol Q T S M)).length

/-- Right end of query `j` (inclusive): the cell of `a'_j`, which closes right column `Q−1−j`. -/
def minQR (Q T S : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  (minLeft Q T S M).length + T +
    ((List.range (Q - j)).flatMap (minRightCol Q T S)).length - 1

/-- The constant of query `j`. -/
def minK (Q T j : ℕ) : ℕ := 2 + 3 * (Q - j) * (T + 1)

/-- Position of the cell of toggle `i`. -/
def minTPos (Q T S : ℕ) (M : ℕ → ℕ → Bool) (i : ℕ) : ℕ :=
  (minLeft Q T S M).length + (T - 1 - i)

/-! ### The literal transcription of `e11_gadget_big.py: build_assign` (smoke test only) -/

/-- The weighted points other than the toggles. -/
def minPtsRef (Q T : ℕ) (M : ℕ → ℕ → Bool) : List WPt :=
  let X := 2 * T + 1
  let Y := 3 * Q + 1
  let X0 := Q * X + T + 1
  ((List.range Q).flatMap fun j => (List.range T).flatMap fun i =>
    [⟨j * X + i + 2, i * Y + 2 * Q + j + 1, 3 * min (Q - j) (i + 1)⟩,
     ⟨(j + 1) * X - i, i * Y + 2 * Q - j, 3 * min (Q - j) (i + 1) + (M j i).toNat⟩]) ++
  ((List.range Q).map fun j => ⟨j * X + 1, Q - j, 1⟩) ++
  ((List.range Q).flatMap fun j' => (List.range T).map fun i =>
    ⟨X0 + j' * (T + 1) + i + 1, (i + 1) * Y + j' + 1, 3 * min (j' + 1) (T - i)⟩) ++
  ((List.range Q).map fun j => ⟨X0 + (Q - j) * (T + 1), (T + 1) * Y + Q + 5 + j, 1⟩)

/-- The script's `S`: the largest weight plus 1 (toggles have weight 1). -/
def minSRef (Q T : ℕ) (M : ℕ → ℕ → Bool) : ℕ :=
  (((minPtsRef Q T M).map WPt.w).foldr max (if T = 0 then 0 else 1)) + 1

/-- The script's cells `(position, value)`. -/
def minCellsRef (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List (ℕ × ℤ) :=
  ((minPtsRef Q T M).flatMap fun p =>
    (List.range p.w).map fun t => (p.x * S + t, ((p.y * S + t : ℕ) : ℤ))) ++
  ((List.range T).map fun i =>
    ((Q * (2 * T + 1) + T - i) * S,
      if v i then (((i + 1) * (3 * Q + 1) * S : ℕ) : ℤ) else -1))

/-- The script's array: the cells sorted by position. -/
def minArrRef (Q T S : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : Arr :=
  ((minCellsRef Q T S M v).mergeSort (fun p q => decide (p.1 ≤ q.1))).map (fun p => some p.2)

end RangeLIS.Lower
