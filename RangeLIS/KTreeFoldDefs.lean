import RangeLIS.KTreeDefs
import Mathlib.Data.Finset.Sort

/-!
# The batched monotone fold of a capped range query, with its count (definitions only)

Trusted surface for the query half of R4's cost: `min(LIS(A[l..r]), τ)` from the canonical
nodes of the capped kernel tree in `O(τ log τ log N)` window values per node. Prose:
`solution/capped_improve/REPORT.md` ("Monotone maxima lemma", "Recovering the whole output
profile"), `solution/kernel_tree/DESIGN.md` §2.3; Python reference
`research/2026-11-10-r4-counted/kquery.py` (`maxima`, `fold`, `query`).

**Profiles on the grid.** The grid is `0..N` (index 0 is `−∞`, as in `KernelDefs.lean`). A
profile `f` (capped LIS of the processed points with keys `≤ b`, as a function of the grid
index `b`) is stored as its list of step keys `t = [t_1, …, t_p]`, `t_j` the least `b ≤ N` with
`f b ≥ j`; `p = f N ≤ τ`. Row `j ∈ 0..p` of a piece `C` has key `rowKey t j` (`t_0 = 0 = −∞`) and
score `j + C(t_j, b)` at a probe `b ≥ t_j`; the new profile at `b` is the capped maximum score.

**The procedure.** `fScan` scans rows at one probe and returns the rightmost maximum;
`fMaxima` evaluates sorted probes by divide and conquer on the rightmost argmax (left half on
rows `[low, arg]`, right half on `[arg, high]`); `fRound` is one round of the batched binary
search: the `τ` thresholds `j = 1..τ` each keep an interval `[lo, hi)` of the grid
`[0, N + 1)`, the distinct midpoints of the open intervals are evaluated by one `fMaxima` call,
and each interval is halved; `fPiece` runs `⌊log₂(N+1)⌋ + 1` rounds and keeps the results
`≤ N` (`N + 1` = no such key); `fFold` folds the pieces left to right from the empty profile;
`kFoldQuery` folds the canonical nodes of `[l, r]` (`kPieces`), each read as `cntC φ`, and
answers the length of the final profile.

**The count.** Every definition returns `(result, count)`. The window oracle `C` is applied in
exactly one place, `fScan`, and that branch adds exactly 1 to the count; every other definition
only adds the counts of the calls it makes. So the count is the number of window values the
procedure as defined reads, literally; nothing is memoised or recomputed outside the count.
Not counted (none of them is a window value): reading `rowKey` and the comparison
`t_j ≤ b` for each row in `[low, high]` (the proof of `fMaxima_cost` bounds the rows examined,
so the same bound holds for them, but that is not stated separately), sorting and
de-duplicating the midpoints (`List.dedup`, quadratic as written; `O(τ log τ)` per round in an
implementation), reading `rowKey` (`List.getD`, linear as written), updating the `τ` intervals
(`O(τ)` per round), and the lookup of a midpoint's value: `fLookup` scans the output list, so
the definition as written spends `O(τ)` list steps per interval, `O(τ²)` per round; an
implementation finds the value by binary search among the `≤ τ` sorted midpoints,
`O(τ log τ)` per round. So the definitions as written spend `Θ(τ²)` list steps per round in
three places; none is modelled, and the statements bound window values only, not time
(AGENT_REVIEW12 D1). Key selection (the probes are grid indices; the real structure selects a
key in an order-statistic tree) and the enumeration of the canonical nodes (`kPieces`) are not
modelled either. That the oracle is applied only in `fScan` is a fact about these definitions,
read off them, not a theorem (AGENT_REVIEW12 D2). In the tree, a window value `cntC φ (a, b]` is a
dominance count on the node's stored deaths (DESIGN §2.3: two counts and a select); its time is
quoted, not modelled.

**Deliberate differences from `kquery.py`.** (1) The search runs on `[0, N + 1)`, not on the
present keys `[1, G]`: the grid includes `−∞` and absent universe keys, so the round count is
`⌊log₂(N+1)⌋ + 1` with `N` the universe size (as `kStep_cost`'s log). (2) A fixed number of
rounds instead of "while some interval is open"; a round with no open interval reads nothing.
(3) `fScan` processes rows right to left and keeps the first strict maximum, which is the same
rightmost argmax as the Python's left-to-right `≥`. (4) The fold does not stop early when the
profile reaches `τ`. (5) `kquery.py` scans rows upward and stops at the first infeasible row;
`fScan` examines every row of `[low, high]` and skips infeasible ones uncharged (row keys
increase, so the feasible rows are a prefix and the same values are read). (6) `kquery.py`
probes keys (`keys.select(m)`); here probes are grid indices and window values are read on the
grid (the key/grid equivalence is R4's universe gap). (5) and (6) were added after
AGENT_REVIEW12 D4.
-/

namespace RangeLIS

/-- The key of row `j`: `t_0 = 0` (the grid's `−∞`), `t_j` the `j`-th step key. -/
def rowKey (t : List ℕ) (j : ℕ) : ℕ := if j = 0 then 0 else t.getD (j - 1) 0

/-- Scan the rows `js` (increasing) at probe `b`: the rightmost maximum `(score, row)` of the
feasible rows (`rowKey t j ≤ b`), `none` if there is none; with the number of window values
read (one per feasible row). -/
def fScan (C : ℕ → ℕ → ℕ) (t : List ℕ) (b : ℕ) : List ℕ → Option (ℕ × ℕ) × ℕ
  | [] => (none, 0)
  | j :: js =>
    let r := fScan C t b js
    if rowKey t j ≤ b then
      let v := j + C (rowKey t j) b
      (match r.1 with
        | none => some (v, j)
        | some (bv, ba) => if bv < v then some (v, j) else some (bv, ba), r.2 + 1)
    else r

/-- Divide-and-conquer maxima: the capped maximum score at every probe (sorted), on rows
`[low, high]`; pairs `(probe, value)` and the number of window values read. -/
def fMaxima (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) (probes : List ℕ) (low high : ℕ) :
    List (ℕ × ℕ) × ℕ :=
  match h : probes.drop (probes.length / 2) with
  | [] => ([], 0)
  | b :: R =>
    let s := fScan C t b (List.range' low (high + 1 - low))
    let arg := (s.1.map Prod.snd).getD low
    let best := (s.1.map Prod.fst).getD 0
    let L := fMaxima τ C t (probes.take (probes.length / 2)) low arg
    let Rr := fMaxima τ C t R arg high
    (L.1 ++ (b, min best τ) :: Rr.1, s.2 + L.2 + Rr.2)
termination_by probes.length
decreasing_by
  · have h1 : probes ≠ [] := by
      intro he; subst he; simp at h
    have : 0 < probes.length := List.length_pos_iff.2 h1
    simp only [List.length_take]; omega
  · have := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at this; omega

/-- The midpoints of the open intervals, sorted and distinct. -/
def fMids (ivs : List (ℕ × ℕ)) : List ℕ :=
  ((ivs.filter (fun iv => decide (iv.1 < iv.2))).map (fun iv => (iv.1 + iv.2) / 2)).toFinset.sort
    (· ≤ ·)

/-- The value stored for probe `m` in an output of `fMaxima` (0 if absent). -/
def fLookup (out : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  ((out.find? (fun x => decide (x.1 = m))).map Prod.snd).getD 0

/-- One round of the batched binary search: interval `i` (threshold `i + 1`) is halved
according to the new profile's value at its midpoint. -/
def fRound (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) (ivs : List (ℕ × ℕ)) :
    List (ℕ × ℕ) × ℕ :=
  let out := fMaxima τ C t (fMids ivs) 0 t.length
  (ivs.mapIdx (fun i iv =>
      if iv.1 < iv.2 then
        (if i + 1 ≤ fLookup out.1 ((iv.1 + iv.2) / 2) then (iv.1, (iv.1 + iv.2) / 2)
         else ((iv.1 + iv.2) / 2 + 1, iv.2))
      else iv),
    out.2)

/-- `k` rounds. -/
def fRounds (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | 0, ivs => (ivs, 0)
  | k + 1, ivs =>
    let r := fRound τ C t ivs
    let s := fRounds τ C t k r.1
    (s.1, r.2 + s.2)

/-- Fold one piece `C` into the profile with step keys `t`: the new step keys, and the
number of window values read. -/
def fPiece (τ N : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) : List ℕ × ℕ :=
  let r := fRounds τ C t (Nat.log 2 (N + 1) + 1) (List.replicate τ (0, N + 1))
  ((r.1.map Prod.fst).filter (fun x => decide (x ≤ N)), r.2)

/-- Fold the pieces left to right, from the step keys `t`. -/
def fFold (τ N : ℕ) : List (ℕ → ℕ → ℕ) → List ℕ → List ℕ × ℕ
  | [], t => (t, 0)
  | C :: Cs, t =>
    let r := fPiece τ N C t
    let s := fFold τ N Cs r.1
    (s.1, r.2 + s.2)

/-- The capped query of `[l, r]` by the batched fold over the canonical nodes (stored deaths
read by counting, `cntC`): the answer and the number of window values read. -/
def kFoldQuery (τ N : ℕ) (st : STree) (n l r : ℕ) : ℕ × ℕ :=
  let res := fFold τ N ((kPieces st 0 n l r).map cntC) []
  (res.1.length, res.2)

end RangeLIS
