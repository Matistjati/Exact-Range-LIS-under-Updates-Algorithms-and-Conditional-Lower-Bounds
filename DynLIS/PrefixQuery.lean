import DynLIS.AlgorithmPC

/-!
# Prefix and suffix queries on the √N structure, and persistent absent slots

`results/range-lis/solution/sqrt_prefix/PREFIX.md` §1–§2: **Theorem P**, **Corollary S**,
**Lemma P.0** (registry id `range-lis:P`). This file contains **definitions only**; the
statements about them are in `PrefixQueryCorrect.lean`. Added 2026-11-09 (NEEDS REVIEW): every
definition here is statement-level, hence trusted surface for the theorems of
`PrefixQueryCorrect.lean`.

The model is the path-copying model `RState` of `AlgorithmPC.lean`, unchanged: the state
PREFIX.md's query reads is §9's state, with every `T_k` in a balanced search tree (`tt[k]`).

* **Lemma P.0.** `initO` is `initR` for an array that may contain absent slots (`none`);
  `updateO` is an assignment whose right-hand side may be absent. `updateO` is the four cases
  of PREFIX.md's proof written as one expression: `y` joins `W` if it is a value; phase (i)
  runs if the slot was present; phase (ii) runs if `y` is a value; then `W` is reset to the
  live values. On a present slot and a value `y` it is `updateR` (`updateO_eq_updateR`).
  It is split into `phase1O` and `phase2O` so that the state *between the two phases* of an
  update, which Theorem P also covers, has a name.
* **Theorem P.** `prefixQ rs r` answers `PREFIX(r)`, where `r` is the **number of positions**
  in the prefix (positions `0 … r−1` here, `1 … r` in PREFIX.md): with `k = ⌊r/b⌋` it replays
  the present values of the slots `kb … r−1` by Lemma 8.1 (`treeReplay`) on the stored tree of
  `T_k` and returns the size of the resulting tree (`|T(1..r)|`, read at its root), together
  with a cost: one unit per slot read, the nodes the replay visits (counted by the replay
  itself, `PathCopy.lean`), and one unit. For `r ≥ N` it returns the size of the tree of
  `T_K` at cost 1 (PREFIX.md: "if … `r = N`, the answer is `|T_K|`, which takes `O(1)`").
  `prefixQ` returns no state and does not read the `Finset` fields `tails`, `W`, `count`.
* **Corollary S.** `mirrorArr`, `mirrorOps`: the mirrored instance `Aᴿ[i] = −A[N+1−i]`.

Deliberate differences from the prose, all recorded in the statements' docstrings:
0-based positions; the scratch arena is not modelled (the trees are values, so "the query does
not modify the structure" holds by construction and is not a theorem); out-of-range
assignments are no-ops, as everywhere in this library.
-/

namespace DynLIS

/-- Apply a sequence of assignments whose right-hand side may be absent (`none`), left to
right. Out-of-range assignments are no-ops (`List.set`). -/
def applyOpsO (a : Arr) (ops : List (ℕ × Option ℤ)) : Arr :=
  ops.foldl (fun a o => a.set o.1 o.2) a

/-- `init` for an array that may contain absent slots (Lemma P.0, "preprocessed from an array
that contains absent slots"): the patience pass skips them (`vals`). -/
def initSO (a : Arr) (b : ℕ) : State :=
  let K := (a.length + b - 1) / b
  let tails := (List.range (K + 1)).map (fun k => patience (vals (a.take (k * b))))
  { b, arr := a, tails, W := (vals a).toFinset, count := (tails.getD K ∅).card }

/-- `initR` for an array that may contain absent slots: `initSO`, the probe trees of `initT`
and the tails trees of `initR`. -/
def initO (a : Arr) (b : ℕ) : RState :=
  let s := initSO a b
  let trees := (List.range (numBlocks s + 1)).map (fun k => if k = 0 then none else buildTree s k)
  let ts : TState := { s, trees }
  { ts, tt := s.tails.map (fun T =>
      (T.sort (· ≤ ·)).foldl (fun t z => Ordnode.insert z t) Ordnode.nil) }

/-- Replace the value set `W` (ghost bookkeeping of §9, as in `updateR`). -/
def withW (rs : RState) (W : Finset ℤ) : RState :=
  { rs with ts := { rs.ts with s := { rs.ts.s with W := W } } }

/-- First half of an assignment `A[x] := y`, `y` possibly absent: a value `y` joins `W`, then
phase (i) runs if the slot holds a value. The result is the state **between the two phases**. -/
def phase1O (rs : RState) (x : ℕ) (y : Option ℤ) : RState :=
  let old := rs.ts.s.arr.getD x none
  let rs := match y with
    | some v => withW rs (insert v rs.ts.s.W)
    | none => rs
  if old.isSome then (phaseR rs x none).1 else rs

/-- Second half: phase (ii) runs if `y` is a value; then `W` is reset to the live values. -/
def phase2O (rs : RState) (x : ℕ) (y : Option ℤ) : RState :=
  let rs := if y.isSome then (phaseR rs x y).1 else rs
  withW rs (vals rs.ts.s.arr).toFinset

/-- **Lemma P.0's assignment** `A[x] := y` with `y ∈ ℤ ∪ {absent}`. Out of range is a no-op. -/
def updateO (rs : RState) (x : ℕ) (y : Option ℤ) : RState :=
  if x < rs.ts.s.arr.length then phase2O (phase1O rs x y) x y else rs

def runO (rs : RState) (ops : List (ℕ × Option ℤ)) : RState :=
  ops.foldl (fun rs o => updateO rs o.1 o.2) rs

/-- **Theorem P's query** `PREFIX(r)`: `(answer, cost)`. `r` is the number of positions in the
prefix. Reads `b`, the slots `⌊r/b⌋·b … r−1` of `arr` and one tails tree. -/
def prefixQ (rs : RState) (r : ℕ) : ℕ × ℕ :=
  let s := rs.ts.s
  if s.arr.length ≤ r then (Ordnode.size (rs.tt.getD (numBlocks s) Ordnode.nil), 1)
  else
    let k := r / s.b
    let rp := treeReplay (vals ((s.arr.drop (k * s.b)).take (r - k * s.b)))
      (rs.tt.getD k Ordnode.nil)
    (Ordnode.size rp.t, (r - k * s.b) + rp.work + 1)

/-- Corollary S's mirrored array `Aᴿ[i] = −A[N+1−i]` (absent stays absent). -/
def mirrorArr (a : Arr) : Arr := a.reverse.map (Option.map Neg.neg)

/-- Corollary S's mirrored assignments for an array of length `n`: `A[x] := y` becomes
`Aᴿ[n−1−x] := −y`. Out-of-range assignments (no-ops on `A`) are dropped. -/
def mirrorOps (n : ℕ) (ops : List (ℕ × Option ℤ)) : List (ℕ × Option ℤ) :=
  (ops.filter (fun o => o.1 < n)).map (fun o => (n - 1 - o.1, o.2.map Neg.neg))

end DynLIS
