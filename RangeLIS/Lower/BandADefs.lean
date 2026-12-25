import RangeLIS.Lower.GJDefs

/-!
# `lemma-gadget-a-band`: agent A's band gadget, size `Θ(C·R²)`

Formalises `research/2026-11-01-tradeoff/agentA/REPORT.md` §1 "Gadget" and "Claim", as
implemented by `research/2026-11-01-tradeoff/agentA/e3_gadget_R2C.py`.

Rows `m` are the queries, bands `i` the updates. With `N_m(i) = 1 + M[m][i] − M[m+1][i]`
(`M[C] ≡ 0`) split as `N_m(i) = Lb_m(i) + Rb_m(i)`, `Lb, Rb ∈ {0,1}`:
* left region, rows in position order, row `m` = segments for bands in decreasing order,
  segment `(i, m)` an increasing run of `w(i,m)` values;
* centre, bands in decreasing order, two cells `(y_i, y_i + v_i)`;
* right region, rows in *decreasing* position order, each row bands in decreasing order,
  segment `(i, m)` an increasing run of `w'(i,m)` values;
* value order, for increasing `i`: right band `i−1` (rows decreasing) < left band `i` (rows
  increasing) < `y_i` < `y_i + 1`; right band `R` (last band) on top;
* query `j`: from the start of left row `j` to the end of right row `j`.

**Deliberate differences from the prose.**
1. *0-based indices*: rows `m < C`, bands `i < R`. So `w(i,m) = 3(i+1) + Lb`,
   `w'(i,m) = 3(R−i) + Rb`, and the claim `(C−j+1)(3R+4) + 1 + max` reads
   `(C−j)(3R+4) + 1 + max` (`bandK`).
2. *Values.* The script hands out consecutive integers in value order. Here a segment in
   value slot `s` has the values `s·W + t` (`t <` its length), with the slots
   `bandYl`, `bandYc`, `bandYr` in the same order, and `W` a parameter with `3R+1 ≤ W`.
   The array is order-isomorphic to the script's; `Smoke/LowerA.lean` checks this
   (equal rank patterns) against a literal transcription of the script.
3. *The split is a parameter*: the theorem holds for every `Lb, Rb : ℕ → ℕ → Bool` with
   `Lb + Rb = N` (`BandSplit`), as the prose states it. `bandLb`, `bandRb` is the script's
   choice `Lb = min(N, 1)`.
-/

namespace RangeLIS.Lower

/-- `M[m][i]` with `M[C] ≡ 0`. -/
def bandM (C : ℕ) (M : ℕ → ℕ → Bool) (m i : ℕ) : Bool := decide (m < C) && M m i

/-- `N_m(i) = Lb_m(i) + Rb_m(i)` where `N_m(i) = 1 + M[m][i] − M[m+1][i]`, written without
subtraction, for all `m < C`, `i < R`. -/
def BandSplit (R C : ℕ) (M : ℕ → ℕ → Bool) (Lb Rb : ℕ → ℕ → Bool) : Prop :=
  ∀ m i, m < C → i < R →
    (Lb m i).toNat + (Rb m i).toNat + (bandM C M (m + 1) i).toNat = 1 + (M m i).toNat

/-- The script's split, left part: `Lb = min(N, 1)`, which is 0 only for `(M[m], M[m+1]) = (0, 1)`. -/
def bandLb (C : ℕ) (M : ℕ → ℕ → Bool) (m i : ℕ) : Bool := M m i || !bandM C M (m + 1) i

/-- The script's split, right part: `Rb = N − Lb`, which is 1 only for `(1, 0)`. -/
def bandRb (C : ℕ) (M : ℕ → ℕ → Bool) (m i : ℕ) : Bool := M m i && !bandM C M (m + 1) i

/-! Value slots, in increasing order of value. -/
def bandYl (C i m : ℕ) : ℕ := i * (2 * C + 1) + C + m
def bandYc (C i : ℕ) : ℕ := i * (2 * C + 1) + 2 * C
def bandYr (C i m : ℕ) : ℕ := (i + 1) * (2 * C + 1) + (C - 1 - m)

/-- Left row `m`: segments for bands `R−1 … 0`. -/
def bandLeftRow (R C W : ℕ) (Lb : ℕ → ℕ → Bool) (m : ℕ) : List ℤ :=
  (List.range R).reverse.flatMap (fun i => run W (bandYl C i m) (3 * (i + 1) + (Lb m i).toNat))

/-- The centre: for bands `R−1 … 0` the two cells `(y_i, y_i + v_i)`. -/
def bandMid (R C W : ℕ) (v : ℕ → Bool) : List ℤ :=
  (List.range R).reverse.flatMap
    (fun i => [((bandYc C i * W : ℕ) : ℤ), ((bandYc C i * W + (v i).toNat : ℕ) : ℤ)])

/-- Right row `m`: segments for bands `R−1 … 0`. -/
def bandRightRow (R C W : ℕ) (Rb : ℕ → ℕ → Bool) (m : ℕ) : List ℤ :=
  (List.range R).reverse.flatMap (fun i => run W (bandYr C i m) (3 * (R - i) + (Rb m i).toNat))

/-- The left region: rows `0 … C−1`. -/
def bandLeft (R C W : ℕ) (Lb : ℕ → ℕ → Bool) : List ℤ :=
  (List.range C).flatMap (bandLeftRow R C W Lb)

/-- The values of the array in position order (right rows are `C−1 … 0`). -/
def bandVals (R C W : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) : List ℤ :=
  bandLeft R C W Lb ++ bandMid R C W v ++ (List.range C).reverse.flatMap (bandRightRow R C W Rb)

/-- The gadget array. -/
def bandArr (R C W : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) : Arr :=
  (bandVals R C W Lb Rb v).map some

/-- Left end of query `j`: the start of left row `j`. -/
def bandQL (R C W : ℕ) (Lb : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ((List.range j).flatMap (bandLeftRow R C W Lb)).length

/-- Right end of query `j` (inclusive): the end of right row `j`; the right rows before it
in position order are `C−1 … j+1`. -/
def bandQR (R C W : ℕ) (Lb Rb : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  (bandLeft R C W Lb).length + 2 * R +
    (((List.range C).reverse.filter (fun m => decide (j ≤ m))).flatMap
      (bandRightRow R C W Rb)).length - 1

/-- The constant of query `j` (0-based `j`). -/
def bandK (R C j : ℕ) : ℕ := (C - j) * (3 * R + 4) + 1

/-- Position of the second centre cell of band `i`. -/
def bandTPos (R C W : ℕ) (Lb : ℕ → ℕ → Bool) (i : ℕ) : ℕ :=
  (bandLeft R C W Lb).length + 2 * (R - 1 - i) + 1

/-- The value assigned there when `v_i := b`. -/
def bandTVal (C W : ℕ) (i : ℕ) (b : Bool) : ℤ := ((bandYc C i * W + b.toNat : ℕ) : ℤ)

end RangeLIS.Lower
