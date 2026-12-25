import RangeLIS.TreeAlgDefs
import RangeLIS.PivotAlgMem

/-!
# The structure of R4 and R6 with everything stored, in the shared cost model (definitions only)

Trusted surface. Prose: `solution/kernel_tree/KERNEL_PIVOTS.md`, `research/2026-11-11-transposed-tree/PROOF.md` §5. The
structure keeps an array of `n` cells under assignments `A[x] := v` (`v = none` empties a cell) and answers
`LIS(A[l..r])`. It has two parts, side by side:
* the transposed kernel tree with cap `τ` (`TreeCap`, `TreeAlgDefs.lean`), for the answers up to `τ`;
* the pivots of R2 (`Pivots P`, `PivotAlgDefs.lean`) at the sampled positions `zs`, with the period `R`, for the longer ones.
  `P : PrefixAlg` is any counted dynamic prefix-LIS structure.

An assignment goes to both parts. A query takes the larger answer. Every function returns its steps
(`RangeLIS/CostModel.lean`). The sample is an input: drawing it is not counted, reading it is.
-/

namespace RangeLIS.TreePivot

open Steps Adaptive TreeAlg PivotAlg

/-- The state: the tree for short answers, the pivots for long ones. -/
structure TPState (P : PrefixAlg) where
  cap : TreeCap
  piv : Pivots P

/-- Preprocessing, for the cap `τ`, the period `R ≥ 1` and pivots at the positions `zs`. -/
def tpBuild (P : PrefixAlg) (τ R : ℕ) (zs : List ℕ) (a : Arr) : Steps (TPState P) := do
  tick
  let c ← tcBuild τ a
  let p ← pvBuild P R zs a
  return ⟨c, p⟩

/-- `A[x] := v` (no effect on the array for `x ≥ n`). -/
def tpAssign (P : PrefixAlg) (τ : ℕ) (S : TPState P) (x : ℕ) (v : Option ℤ) : Steps (TPState P) := do
  tick
  let c ← tcAssign τ S.cap x v
  let p ← pvAssign P S.piv x v
  return ⟨c, p⟩

/-- The answer to the query `(l, r)`, both ends included. The state does not change. -/
def tpQuery (P : PrefixAlg) (S : TPState P) (l r : ℕ) : Steps ℕ := do
  tick
  let c ← tcQuery S.cap l r
  let m ← pvBest P S.piv.arr.size l r S.piv.pivs
  return max c m

/-- The state after preprocessing `a₀` and the assignments `ops`, one by one. -/
def tpRun (P : PrefixAlg) (τ R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : TPState P :=
  ops.foldl (fun S po => (tpAssign P τ S po.1 po.2).val) (tpBuild P τ R zs a₀).val

/-! ### The structure in use

`h` is the list of the operations so far (`AOp`: assignments `upd x v` and queries `qry l r`), `S` the sample. -/

/-- The state after the operations `h`. A query changes nothing. -/
def tpState (P : PrefixAlg) (τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : TPState P :=
  tpRun P τ R (S.sort (· ≤ ·)) a₀ (ups h)

/-- The answer to an operation after the operations `h`. Assignments answer `0`. -/
def tpAns (P : PrefixAlg) (τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => (tpQuery P (tpState P τ R a₀ S h) l r).val

/-- The steps of an operation after the operations `h`, if it is an assignment (`0` for a query). -/
def tpAssignSteps (P : PrefixAlg) (τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd x v => (tpAssign P τ (tpState P τ R a₀ S h) x v).cost
  | .qry _ _ => 0

/-- The steps of the assignments among the first `t` operations, when the adversary `adv` plays against the structure with
the sample `S`. -/
def tpAssignTotal (P : PrefixAlg) (τ R : ℕ) (a₀ : Arr) (adv : List ℕ → AOp) (S : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t,
    tpAssignSteps P τ R a₀ S (hist adv (tpAns P τ R a₀ S) i) (opAt adv (tpAns P τ R a₀ S) i)

/-- The number of assignments among the first `t` operations, when `adv` gets the exact answers (`oracle`). This is their number in
every run without a wrong answer; for an adversary that does not react to answers it is their number in every run. -/
def numAssign (a₀ : Arr) (adv : List ℕ → AOp) (t : ℕ) : ℕ := (ups (hist adv (oracle a₀) t)).length

/-! ### Memory

As in `PivotAlgMem.lean`: the steps spent on what is stored now. For the tree this is `tcMemory` (the steps since everything was
last made anew from the array); for a pivot, the steps of its last building and of the assignments to it since. -/

/-- One assignment, on the pivots and on their numbers. -/
def pvLedgerStep (P : PrefixAlg) (S : Pivots P × List ℕ) (po : ℕ × Option ℤ) : Pivots P × List ℕ :=
  ((pvAssign P S.1 po.1 po.2).val,
    List.zipWith (bookPiv P (writeA S.1.arr po.1 po.2).val S.1.R (nextClock S.1.R S.1.clock) po.1 po.2) S.1.pivs S.2)

/-- The pivots after the assignments `ops`, and their numbers. -/
def pvLedgerRun (P : PrefixAlg) (R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : Pivots P × List ℕ :=
  ops.foldl (pvLedgerStep P) ((pvBuild P R zs a₀).val, zs.map fun z => (buildPiv P a₀.toArray z).cost)

/-- **The memory of the structure** after the operations `h`, up to a constant factor: the tree, the array of the pivots, and for
each pivot its two instances and one more. -/
def tpMemory (P : PrefixAlg) (τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : ℕ :=
  tcMemory τ a₀ (ups h) + (a₀.length + 1) +
    ((pvLedgerRun P R (S.sort (· ≤ ·)) a₀ (ups h)).2.map (· + 1)).sum

end RangeLIS.TreePivot
