import DynLIS.Locate

/-!
# The algorithm model (§9)

`SOLUTION.md` §9, P18 of PLAN.md. **Trusted surface** (CLAUDE.md rule 1): every definition
in this file. The statements of `alg_correct` and `phase_phiCalls` (also trusted) and their
proofs are in `Correctness.lean`; this file contains definitions only.

Model honesty (CLAUDE.md rule 1a). Outside `init` this file uses only the `DynLIS` names
`vals`, `phi`, `search`, `predL`, `predR`, `ind`, `winZ` (and its own definitions). Every
`winZ` argument is `blk s k`, a single block of the current array. Every profile handed to
`predL`/`predR` is `stored s k`, read from the stored tails sets, plus `ind α β` in the
insertion phase. `phase = apply ∘ wave ∘ replay`:
* `replay` is the only use of `phi` (through `phiFold`, which also counts the steps). It
  folds over block `k₀` alone, starting from the stored `T_{k₀−1}`, and writes only `arr`. The pair `(α, β)` is read off the symmetric difference with the
  stored `T_{k₀}`.
* `wave` makes one `search` (Cor 7.5) per block `k = k₀+1, …, K`, stops at the first
  `none` (`D_k = ∅`, Cor 7.6), and only records. It reads the stored tails, which nothing
  has written yet.
* `apply` changes each recorded `T_k` by one insert and one erase, writes nothing else to
  `tails`, and sets `count := |T_K|`.

This is the specification-level model of PLAN.md §7. The predicates are evaluated by
brute force over `[lo, v]` (`predL`/`predR` are `maxOn`s), not by the probe tree. Swapping
in `PTree` is a separate refinement step. Two simplifications of §9 that do not affect
correctness:
* `W` is the set of live values, plus `y` during the two phases of an update (§9's
  timing; Cor 3.4 needs only containment, `search_spec`). The displaced value leaves by
  resetting `W` to the live values after the last phase. `lo := min W − 1` and
  `vtop := max W + 1` are recomputed in every phase (PLAN.md §7).
* The block size is any `b > 0`; correctness does not need `b = ⌈√N⌉`.
-/

namespace DynLIS

/-- The algorithm's state. `tails` holds `T_0, …, T_K` (`T_0 = ∅`, `K` = number of blocks). -/
structure State where
  b : ℕ
  arr : Arr
  tails : List (Finset ℤ)
  W : Finset ℤ
  count : ℕ

/-- Number of blocks `K = ⌈n / b⌉`. -/
def numBlocks (s : State) : ℕ := (s.arr.length + s.b - 1) / s.b

/-- Block `k` (1-based): positions `[(k−1)b, kb)` of the current array, absent dropped. -/
def blk (s : State) (k : ℕ) : List ℤ := vals ((s.arr.drop ((k - 1) * s.b)).take s.b)

/-- The stored profile `g_k(u) = #{t ∈ T_k : t ≤ u}`. -/
def stored (s : State) (k : ℕ) : ℤ → ℕ := fun u => ((s.tails.getD k ∅).filter (· ≤ u)).card

/-- A value below every value of `W` (the paper's sentinel `0`). -/
def loOf (s : State) : ℤ := if h : s.W.Nonempty then s.W.min' h - 1 else 0

/-- A value above every value of `W` (the paper's `V`, tested first). -/
def vtopOf (s : State) : ℤ := if h : s.W.Nonempty then s.W.max' h + 1 else 0

/-- Initial state: the only place that may compute tails sets from scratch. -/
def init (A₀ : List ℤ) (b : ℕ) : State :=
  let arr : Arr := A₀.map some
  let K := (arr.length + b - 1) / b
  let tails := (List.range (K + 1)).map (fun k => patience (vals (arr.take (k * b))))
  { b, arr, tails, W := A₀.toFinset, count := (tails.getD K ∅).card }

/-- Result of `replay`: the state with position `x` already set, the phase direction, the
touched block `k₀`, the pair at `k₀` (`none` if `T_{k₀}` did not change), and the number of
`phi` applications. -/
structure Replayed where
  s : State
  del : Bool
  k₀ : ℕ
  pair : Option (ℤ × WithTop ℤ)
  calls : ℕ

/-- The patience steps of a replay: folds `phi` over `l` from `T` and counts the steps.
This is the only place `phi` is applied (CLAUDE.md rule 1a(b), (c); AGENT_REVIEW3.md S1). -/
def phiFold (l : List ℤ) (T : Finset ℤ) : Finset ℤ × ℕ :=
  l.foldl (fun p z => (phi z p.1, p.2 + 1)) (T, 0)

/-- Step 1 of §9: write the position, replay block `k₀` from the stored `T_{k₀−1}`, and read
the pair `(α, β)` off the symmetric difference with the stored `T_{k₀}`. `T̂` is the set of
the array in which position `x` is present: the old one in the deletion phase
(`new = none`), the new one in the insertion phase. `replay` writes only `arr`. -/
def replay (s : State) (x : ℕ) (new : Option ℤ) : Replayed :=
  let s1 := { s with arr := s.arr.set x new }
  let k₀ := x / s.b + 1
  let rp := phiFold (blk s1 k₀) (s.tails.getD (k₀ - 1) ∅)
  let Tnew := rp.1
  let Told := s.tails.getD k₀ ∅
  let del := new.isNone
  let Th := if del then Told else Tnew
  let T := if del then Tnew else Told
  let pair : Option (ℤ × WithTop ℤ) :=
    match (Th \ T).min with
    | ⊤ => none
    | (α : ℤ) => some (α, (T \ Th).min)
  { s := s1, del, k₀, pair, calls := rp.2 }

/-- The predicates' profile at block `k`: the stored `g_{k−1}`, plus `1_{[α,β)}` in the
insertion phase (where the stored side is the absent one, AGENT_REVIEW2.md S2). -/
def waveProfile (s : State) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) : ℤ → ℤ :=
  if del then fun u => (stored s (k - 1) u : ℤ) else fun u => (stored s (k - 1) u : ℤ) + ind α β u

/-- Step 2 of §9: one `search` per block `k, k+1, …, K`, carrying `D_{k−1} = [α, β)`.
Stops at the first `none` (`D_k = ∅`). Reads stored state only and writes nothing. -/
def waveFrom (s : State) (del : Bool) : ℕ → ℕ → ℤ → WithTop ℤ → List (ℕ × ℤ × WithTop ℤ)
  | 0, _, _, _ => []
  | fuel + 1, k, α, β =>
    if numBlocks s < k then [] else
      match search (predL (waveProfile s del k α β) (winZ (blk s k)) (loOf s) α)
          (predR (waveProfile s del k α β) (winZ (blk s k)) (loOf s) β)
          (loOf s) (vtopOf s) s.W with
      | none => []
      | some (L, β') => (k, L, β') :: waveFrom s del fuel (k + 1) L β'

/-- Result of `wave`: the state, the direction, every recorded `(k, α_k, β_k)` (block `k₀`
first), and the `phi` count passed through. -/
structure Waved where
  s : State
  del : Bool
  recs : List (ℕ × ℤ × WithTop ℤ)
  calls : ℕ

def wave (r : Replayed) : Waved :=
  { s := r.s, del := r.del, calls := r.calls,
    recs := match r.pair with
      | none => []
      | some (α, β) => (r.k₀, α, β) :: waveFrom r.s r.del (numBlocks r.s) (r.k₀ + 1) α β }

/-- One recorded change of one tails set: one erase and one insert. Deletion phase: the
stored `T̂` becomes `T = T̂ ∖ {α} ∪ {β}`. Insertion phase: the stored `T` becomes
`T̂ = T ∖ {β} ∪ {α}`. (`β = ⊤` means nothing is inserted or erased on that side.) -/
def changeSet (del : Bool) (α : ℤ) (β : WithTop ℤ) (T : Finset ℤ) : Finset ℤ :=
  if del then
    match β with
    | ⊤ => T.erase α
    | (t : ℤ) => insert t (T.erase α)
  else
    match β with
    | ⊤ => insert α T
    | (t : ℤ) => insert α (T.erase t)

/-- Step 3 of §9: apply the recorded changes, then `count := |T_K|`. -/
def apply (w : Waved) : State × ℕ :=
  let tails := w.recs.foldl (fun ts r => ts.modify r.1 (changeSet w.del r.2.1 r.2.2)) w.s.tails
  ({ w.s with tails, count := (tails.getD (numBlocks w.s) ∅).card }, w.calls)

/-- One phase: position `x` becomes `new` (`none` = absent). Returns the new state and the
number of `phi` applications (CLAUDE.md rule 1a(c)). -/
def phase (s : State) (x : ℕ) (new : Option ℤ) : State × ℕ := apply (wave (replay s x new))

/-- An update `A[x] := y` is two phases: absent, then `y`. Out of range is a no-op. As in
§9, `y` joins `W` before the first phase and the displaced value leaves `W` only after the
last one (`W` is reset to the live values, AGENT_REVIEW3.md S2). -/
def update (s : State) (x : ℕ) (y : ℤ) : State :=
  if x < s.arr.length then
    let s := { s with W := insert y s.W }
    let s := (phase s x none).1
    let s := (phase s x (some y)).1
    { s with W := (vals s.arr).toFinset }
  else s

def run (s : State) (ops : List (ℕ × ℤ)) : State := ops.foldl (fun s o => update s o.1 o.2) s

def report (s : State) : ℕ := s.count

end DynLIS
