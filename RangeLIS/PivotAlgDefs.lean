import RangeLIS.BlockCapDefs
import RangeLIS.PrefixAlg
import RangeLIS.AdaptiveR4
import Mathlib.Data.Finset.Sort

/-!
# The structure of R2 with stored pivots, in the shared cost model (definitions only)

Trusted surface. Prose: `solution/RESULT.md` §4, `solution/sqrt_prefix/PREFIX.md` §4. The structure keeps an array of
`n` cells under assignments `A[x] := v` (`v = none` empties a cell) and answers `LIS(A[l..r])`. Every function returns
its steps (`RangeLIS/CostModel.lean`). `P : PrefixAlg` is any counted dynamic prefix-LIS structure.

**State** (`R2State`): the capped structure `BlockCap`, the current array, a clock, and one `Piv` for each sampled position `z`:
the value of the cell `z`, and two instances of `P`, both on arrays of `n` cells:
* `right`: the cells after `z` with a value above `A[z]` (`maskR`); a prefix query through `r` is what follows `z`;
* `left`: the cells before `z` with a value below `A[z]`, mirrored and negated (`revNeg (maskL …)`), so that the cells
  `l, …, z − 1` become a prefix.
If the cell `z` is empty the instances are built for the value `0`, and no query reads them.

**Operations.** Preprocessing builds both instances of every pivot. The assignment `A[x] := v` updates the capped
structure, advances the clock, builds the instances of some pivots again from the current array (`buildPiv`), and passes
the translated assignment to both instances of every other pivot (`movePiv`; the left one only if `x < n`). Built again are
* the pivot `z = x`: its value has changed;
* the pivots with `z mod R` equal to the clock. The clock counts the assignments modulo the period `R ≥ 1`, so every pivot
  is built again at least once in `R` assignments. This is Lemma G's periodic rebuild, of the whole
  instance and not only of its trees of tails: it is needed for the memory only
  (`PivotAlgMem.lean`), because the search trees inside an instance stop sharing nodes as assignments accumulate. The
  sampled positions are random, so few pivots are due at the same time, on average.

A query takes the maximum of the capped answer and of `left + 1 + right` over the pivots in `[l, r]` whose cell is not
empty.

**The sample is an input**, the list `zs` of its positions. It is the hidden randomness, so drawing it is not counted;
reading it is. The theorems use the sorted list of a finite set.

**Lists and arrays.** The array of a new instance is written as a list, cell by cell (`cellsR`, `cellsL`), because
`P.build` takes a list. The array is stored twice, here and in the capped structure, so that the pivots can be used
with another capped structure.
-/

namespace RangeLIS.PivotAlg

open Steps

/-! ### One pivot -/

/-- What the right instance of a pivot with value `v` keeps of the cell content `o`, for a cell after the pivot. -/
def above (v : ℤ) (o : Option ℤ) : Option ℤ :=
  match o with
  | some y => if v < y then some y else none
  | none => none

/-- What the left instance keeps, already negated, for a cell before the pivot. -/
def belowNeg (v : ℤ) (o : Option ℤ) : Option ℤ :=
  match o with
  | some y => if y < v then some (-y) else none
  | none => none

/-- The `cnt` cells from number `i` on of the right instance of the pivot `z` with value `v`. -/
def cellsR (A : Array (Option ℤ)) (z : ℕ) (v : ℤ) : ℕ → ℕ → Steps Arr
  | _, 0 => do tick; return []
  | i, cnt + 1 => do
    tick
    let r ← cellsR A z v (i + 1) cnt
    return (if z < i then above v (A.getD i none) else none) :: r

/-- The left instance for the cells `cnt − 1, …, 1, 0`, in this order (mirrored). -/
def cellsL (A : Array (Option ℤ)) (z : ℕ) (v : ℤ) : ℕ → Steps Arr
  | 0 => do tick; return []
  | i + 1 => do
    tick
    let r ← cellsL A z v i
    return (if i < z then belowNeg v (A.getD i none) else none) :: r

/-- A pivot: its position, the value of its cell, its two instances. -/
structure Piv (P : PrefixAlg) where
  z : ℕ
  val : Option ℤ
  left : P.St
  right : P.St

/-- Build the pivot at position `z` of the array `A`. -/
def buildPiv (P : PrefixAlg) (A : Array (Option ℤ)) (z : ℕ) : Steps (Piv P) := do
  tick
  let o := A.getD z none
  let v := o.getD 0
  let cl ← cellsL A z v A.size
  let L ← P.build cl
  let cr ← cellsR A z v 0 A.size
  let R ← P.build cr
  return ⟨z, o, L, R⟩

/-- Pass the assignment `A[x] := y` on an array of `n` cells to a pivot at another position. -/
def movePiv (P : PrefixAlg) (n x : ℕ) (y : Option ℤ) (p : Piv P) : Steps (Piv P) := do
  tick
  let v := p.val.getD 0
  let R ← P.assign p.right x (if p.z < x then above v y else none)
  if x < n then
    let L ← P.assign p.left (n - 1 - x) (if x < p.z then belowNeg v y else none)
    return ⟨p.z, p.val, L, R⟩
  else return ⟨p.z, p.val, p.left, R⟩

/-! ### All pivots -/

/-- The current array, the period `R`, the number of assignments so far modulo `R`, and the pivots. -/
structure Pivots (P : PrefixAlg) where
  arr : Array (Option ℤ)
  R : ℕ
  clock : ℕ
  pivs : List (Piv P)

/-- The clock after one more assignment. -/
def nextClock (R c : ℕ) : ℕ := if c + 1 < R then c + 1 else 0

/-- Preprocessing: build the pivots at the positions `zs`. -/
def pvBuild (P : PrefixAlg) (R : ℕ) (zs : List ℕ) (a : Arr) : Steps (Pivots P) := do
  tick
  let A ← toArrayL a
  let ps ← traverseL (buildPiv P A) zs
  return ⟨A, R, 0, ps⟩

/-- One pivot at the assignment `A[x] := y`: `A` is the array after it, `c` the clock after it. -/
def stepPiv (P : PrefixAlg) (A : Array (Option ℤ)) (R c x : ℕ) (y : Option ℤ) (p : Piv P) : Steps (Piv P) :=
  if p.z = x ∨ p.z % R = c then buildPiv P A p.z else movePiv P A.size x y p

/-- `A[x] := y`: the pivot at `x` and the pivots that are due are built again, the others receive the translated
assignment. -/
def pvAssign (P : PrefixAlg) (S : Pivots P) (x : ℕ) (y : Option ℤ) : Steps (Pivots P) := do
  tick
  let A ← writeA S.arr x y
  let c := nextClock S.R S.clock
  let ps ← traverseL (stepPiv P A S.R c x y) S.pivs
  return ⟨A, S.R, c, ps⟩

/-- The longest increasing subsequence of `A[l..r]` through one of the pivots `ps` (`0` if none of them is a
non-empty cell of `[l, r]`). -/
def pvBest (P : PrefixAlg) (n l r : ℕ) : List (Piv P) → Steps ℕ
  | [] => do tick; return 0
  | p :: ps => do
    tick
    let m ← pvBest P n l r ps
    if l ≤ p.z ∧ p.z ≤ r ∧ p.val.isSome then
      let a ← P.ask p.left (n - 1 - l)
      let b ← P.ask p.right r
      return max (a + 1 + b) m
    else return m

/-! ### The structure of R2 -/

/-- The state: the capped structure for short answers, the pivots for long ones. -/
structure R2State (P : PrefixAlg) where
  cap : BlockCap
  piv : Pivots P

/-- Preprocessing, for blocks of `B ≥ 1` cells, the period `R ≥ 1` and pivots at the positions `zs`. -/
def r2Build (P : PrefixAlg) (B R : ℕ) (zs : List ℕ) (a : Arr) : Steps (R2State P) := do
  tick
  let c ← bcBuild B a
  let p ← pvBuild P R zs a
  return ⟨c, p⟩

/-- `A[x] := v` (no effect on the array for `x ≥ n`). -/
def r2Assign (P : PrefixAlg) (S : R2State P) (x : ℕ) (v : Option ℤ) : Steps (R2State P) := do
  tick
  let c ← bcAssign S.cap x v
  let p ← pvAssign P S.piv x v
  return ⟨c, p⟩

/-- The answer to the query `(l, r)`, both ends included. The state does not change. -/
def r2Query (P : PrefixAlg) (τ : ℕ) (S : R2State P) (l r : ℕ) : Steps ℕ := do
  tick
  let c ← bcQuery τ S.cap l r
  let m ← pvBest P S.piv.arr.size l r S.piv.pivs
  return max c m

/-- The state after preprocessing `a₀` and the assignments `ops`, one by one. -/
def r2Run (P : PrefixAlg) (B R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : R2State P :=
  ops.foldl (fun S po => (r2Assign P S po.1 po.2).val) (r2Build P B R zs a₀).val

/-! ### The structure in use

`h` is the list of the operations so far (`AOp`: assignments `upd x v` and queries `qry l r`), `S` the sample. -/

open Adaptive

/-- The state after the operations `h`. A query changes nothing. -/
def r2State (P : PrefixAlg) (B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : R2State P :=
  r2Run P B R (S.sort (· ≤ ·)) a₀ (ups h)

/-- The pivots of `S` that the assignment `A[x] := …` builds again after the operations `h`: the pivot `x`, and those whose
position is congruent modulo `R` to the number of assignments, this one included. -/
def rebuilt (R : ℕ) (S : Finset ℕ) (h : List AOp) (x : ℕ) : Finset ℕ :=
  S.filter fun z => z = x ∨ z % R = ((ups h).length + 1) % R

/-- The answer to an operation after the operations `h`. Assignments answer `0`. -/
def r2Ans (P : PrefixAlg) (τ B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => (r2Query P τ (r2State P B R a₀ S h) l r).val

/-- The steps of an operation after the operations `h`, if it is an assignment (`0` for a query). -/
def assignSteps (P : PrefixAlg) (B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd x v => (r2Assign P (r2State P B R a₀ S h) x v).cost
  | .qry _ _ => 0

/-- The steps of a query after the operations `h` (`0` for an assignment). -/
def querySteps (P : PrefixAlg) (τ B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => (r2Query P τ (r2State P B R a₀ S h) l r).cost

/-- The steps of operation number `t` (from `0`), if it is an assignment, when the adversary `adv` plays against the
structure with the sample `S`. -/
def assignStepsAt (P : PrefixAlg) (τ B R : ℕ) (a₀ : Arr) (adv : List ℕ → AOp) (S : Finset ℕ) (t : ℕ) : ℕ :=
  assignSteps P B R a₀ S (hist adv (r2Ans P τ B R a₀ S) t) (opAt adv (r2Ans P τ B R a₀ S) t)

/-- The same for a query. -/
def queryStepsAt (P : PrefixAlg) (τ B R : ℕ) (a₀ : Arr) (adv : List ℕ → AOp) (S : Finset ℕ) (t : ℕ) : ℕ :=
  querySteps P τ B R a₀ S (hist adv (r2Ans P τ B R a₀ S) t) (opAt adv (r2Ans P τ B R a₀ S) t)

/-- The average of `f ω` for `ω` uniform in the finite set `space`. -/
noncomputable def average {Ω : Type*} (space : Finset Ω) (f : Ω → ℕ) : ℝ :=
  ((∑ ω ∈ space, f ω : ℕ) : ℝ) / space.card

end RangeLIS.PivotAlg
