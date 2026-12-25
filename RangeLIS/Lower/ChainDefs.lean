import RangeLIS.Lower.InferHKNS

/-!
# HKNS15's chain OMv ⇐ γ-OuMv as an explicit algorithm (definitions only)

Trusted surface (added 2026-12-23, agent `chain`). Registry `lemma-hkns15-oumv-polynomial-n3`.
The prose is `results/range-lis/solution/lower_bounds/LOWER.md` §4 (T1–T5) and HKNS15
(arXiv 1511.06773v1) Lemma 2.10 (listing witnesses by binary search, roll back after `n3`
pairs), Lemma 2.11 (blocks; found rows are removed from `u` for the later blocks) and
Theorem 2.7, in the light model of `InferDefs.lean` (`OuMvAlg`) and `InferHKNS.lean` (`OMvAlg`).
The theorems are in `Chain.lean` (proofs in `ChainRun`, `ChainSearch`, `ChainCorrect`,
`ChainCost`, `ChainAsym`).

## The algorithm (`chainAlg kb k1 k2 A`, deterministic)

Given an OuMv algorithm `A` and block sizes `k1 n`, `k2 n` (functions of the OMv dimension
`n`), the OMv algorithm for an `n × n` matrix `M`:

* **Preprocessing.** Cut `M` into `nBlk n k1 · nBlk n k2` blocks of `k1 × k2`
  (`nBlk n k = ⌈n/k⌉`; `blockM`: zero outside `n`, also zero outside `k1 × k2`). Block `(I, J)`
  is preprocessed by `A.pre k1 k2 n (blockM n k1 k2 M I J)`: an OuMv instance with parameters
  `(k1, k2, k3 = n)`. HKNS15 go through γ-OMv and Lemma 2.3 first; for deterministic algorithms
  neither is needed. Each block keeps (`ChainBlk`) the state right after preprocessing `s0`,
  its current state `s`, the number `cnt` of pairs since the last restore, the steps `spent`
  since then, and the number `total` of pairs it has received (bookkeeping, read by nothing
  but the smoke tests).
* **A vector `v`.** For each block row `I`, the candidates are the local rows `r < k1` with
  `I·k1 + r < n` (`candRows`). For each block column `J` (`v_J = blockV n k2 v J`), list the
  witnesses among the candidates (`listW`, Lemma 2.10): if the candidate list is empty, stop;
  query `u` = indicator of the list (`ind`); on `0` stop; on `1` descend (`descend`): a list of
  length ≤ 1 gives its element; otherwise query its first `⌊|S|/2⌋` elements and go there on
  `1`, to the rest on `0` without asking. Remove the witness and repeat (fuel: number of
  candidates + 1). The rows found are removed from the candidates for the later `J`
  (`colLoop`, Lemma 2.11). Output bit `i`: whether global row `i` was found (`rowLoop`).
* **One pair to a block** (`chainAsk`): if the block has had `n` pairs since its last restore,
  it is first **rolled back** to `s0` (LOWER.md T4), then `A.step` is called. So no instance of
  `A` ever receives more than `n = k3` pairs after a (re)start, whatever `A` answers (T5).

`omvChain kb γ θ A` takes `k2 = max 1 ⌊n^θ⌋₊`, `k1 = dimN1 γ k2 = ⌊k2^γ⌋₊` (so `k1 = ⌊k2^γ⌋`
exactly as an OuMv instance requires).

## Charges (costs are declared, not derived, as everywhere in this model)

The functions below are not instrumented; each returns a declared cost:
1. `pre`: the `A.pre` cost of every block, plus `kb·(n·n + B + 1)` with `B = nBlk n k1 · nBlk n k2`
   (reading the `n²` entries of `M`, creating the `B` block records, a constant). A block is not
   copied: `A.pre` reads it through an accessor that computes `blockM` in O(1) per entry (index
   arithmetic, the tests `< k1`, `< k2`, `< n`, one read of `M`), so a block larger than what lies
   inside `n` (`k1 > n` or `k2 > n`) costs nothing extra (AGENT_REVIEW43 M1).
2. every pair (`chainAsk`): the `A.step` cost, plus `kb·(k1 + k2 + 1)` (writing `u` (`k1` bits;
   this includes computing it, i.e. taking the half or the whole of a candidate list of length
   `≤ k1`) and `v_J` (`k2` bits), updating the block's counters, and the O(1) or O(k1) work of
   the search that follows the answer: removing the witness from the candidate list, the
   length test in `descend`).
3. every roll back: the `spent` steps since the last restore plus `kb`. **This is LOWER.md T4's
   undo log**: an implementation logs every write `A` makes after preprocessing and undoes them,
   in at most the time `A` spent; `kb` resets the counters. The Lean code just reuses `s0`.
4. every block column `J` of a block row (`colLoop`): `kb·(k1 + 1)` (removing the found rows
   from the candidates with a `k1`-bit map, appending them, the loop step; also an empty
   candidate list, for which nothing is asked).
5. every block row (`rowLoop`): `kb·(k1 + 1)` (computing `candRows`, shifting the found rows to
   global indices, the loop step).
6. every vector: `kb·(n + 1)` (the `n` output bits, read from an `n`-bit map of found rows).

As in `InferDefs.lean`, **the charge is not the cost of the code as written**: the blocks are a
function updated by `upd2` (access through the chain of updates), membership is
`List.contains`; the charge is that of an implementation with an array of block records and bit
maps. Every piece of work the definitions do is paid by one of the charges 1–6 (the list
above names which).

## Deliberate restrictions and deviations (check these)

1. **Deterministic only.** Randomised algorithms (error 1/3, the Chernoff repetition of
   Lemma 2.3 and of Lemma 2.10/2.11, the coupling of LOWER.md T5) are not modelled; neither are
   `OMvAlg`s with randomness (`OMvConj` is about deterministic algorithms, InferHKNS.lean).
2. No γ-OMv layer and no Lemma 2.3: the OMv matrix is cut directly into `k1 × k2` blocks.
3. An empty candidate list is not queried (HKNS15 query `u_I` also for `I = ∅`). With a wrong
   `A` answering `1` on `u = 0`, `descend` would return an index outside the list.
4. `descend` has fuel `|S|`, `listW` fuel `|S| + 1`; both are enough (proved), and no run is
   longer whatever `A` answers.
5. The block sizes are fixed per `n`; the block instance sees `n3 = n` (the OMv dimension), and
   is fed at most `n` pairs between restores (fewer in the last run; a run cut short is a
   prefix of an instance of exactly `n3` pairs, by online-ness of `OuMvAlg`).
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- `⌈n/k⌉` for `k ≥ 1`: the number of blocks of size `k` covering `0..n-1`. -/
def nBlk (n k : ℕ) : ℕ := (n + k - 1) / k

/-- Block `(I, J)` of size `k1 × k2` of the `n × n` matrix `M`, zero outside `n` (and outside
`k1 × k2`). -/
def blockM (n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (I J : ℕ) : ℕ → ℕ → Bool := fun r c =>
  decide (r < k1) && decide (c < k2) && decide (I * k1 + r < n) && decide (J * k2 + c < n) &&
    M (I * k1 + r) (J * k2 + c)

/-- Block `J` of size `k2` of the vector `v`, zero outside `n`. -/
def blockV (n k2 : ℕ) (v : ℕ → Bool) (J : ℕ) : ℕ → Bool := fun c =>
  decide (c < k2) && decide (J * k2 + c < n) && v (J * k2 + c)

/-- The indicator vector of a list of indices. -/
def ind (S : List ℕ) : ℕ → Bool := fun i => S.contains i

/-- The local rows of block row `I` that lie inside `n`. -/
def candRows (n k1 I : ℕ) : List ℕ := (List.range k1).filter (fun r => decide (I * k1 + r < n))

/-- One OuMv instance of the chain: the state after preprocessing, the current state, pairs
and steps since the last restore, pairs in all. -/
structure ChainBlk (A : OuMvAlg) where
  /-- the state right after preprocessing -/
  s0 : A.State
  /-- the current state -/
  s : A.State
  /-- pairs since the last restore -/
  cnt : ℕ
  /-- steps (declared `A.step` cost) since the last restore -/
  spent : ℕ
  /-- pairs in all (bookkeeping for the smoke tests) -/
  total : ℕ

/-- The instances, indexed by block row and block column. -/
abbrev Blocks (A : OuMvAlg) := ℕ → ℕ → ChainBlk A

/-- Replace the entry `(I, J)`. -/
def upd2 {β : Type} (f : ℕ → ℕ → β) (I J : ℕ) (b : β) : ℕ → ℕ → β :=
  fun I' J' => if I' = I ∧ J' = J then b else f I' J'

/-- One pair `(u, v)` to instance `(I, J)`: roll back first if it has had `n` pairs since its
last restore. Answer, new instances, cost (charges 2 and 3). -/
def chainAsk (A : OuMvAlg) (kb n k1 k2 : ℕ) (bs : Blocks A) (I J : ℕ) (u v : ℕ → Bool) :
    (Bool × Blocks A) × ℕ :=
  let b := bs I J
  if n ≤ b.cnt then
    let r := A.step b.s0 u v
    ((r.1.1, upd2 bs I J ⟨b.s0, r.1.2, 1, r.2, b.total + 1⟩),
      b.spent + kb + r.2 + kb * (k1 + k2 + 1))
  else
    let r := A.step b.s u v
    ((r.1.1, upd2 bs I J ⟨b.s0, r.1.2, b.cnt + 1, b.spent + r.2, b.total + 1⟩),
      r.2 + kb * (k1 + k2 + 1))

/-- Binary search for one witness in `S` (HKNS15 Lemma 2.10), against an oracle `q` that
answers whether the indicator of a list contains a witness. Fuel `f`. -/
def descend {σ : Type} (q : σ → (ℕ → Bool) → (Bool × σ) × ℕ) :
    ℕ → σ → List ℕ → (ℕ × σ) × ℕ
  | 0, st, S => ((S.headD 0, st), 0)
  | f + 1, st, S =>
    if S.length ≤ 1 then ((S.headD 0, st), 0) else
      let h := S.take (S.length / 2)
      let r := q st (ind h)
      let d := descend q f r.1.2 (if r.1.1 then h else S.drop (S.length / 2))
      (d.1, r.2 + d.2)

/-- List the witnesses in `S` one by one (HKNS15 Lemma 2.10). Fuel `f`. -/
def listW {σ : Type} (q : σ → (ℕ → Bool) → (Bool × σ) × ℕ) :
    ℕ → σ → List ℕ → (List ℕ × σ) × ℕ
  | 0, st, _ => (([], st), 0)
  | _ + 1, st, [] => (([], st), 0)
  | f + 1, st, x :: xs =>
    let r := q st (ind (x :: xs))
    if r.1.1 then
      let d := descend q (x :: xs).length r.1.2 (x :: xs)
      let t := listW q f d.1.2 ((x :: xs).filter (fun y => y != d.1.1))
      ((d.1.1 :: t.1.1, t.1.2), r.2 + d.2 + t.2)
    else (([], r.1.2), r.2)

/-- Block row `I` over the block columns `Js` with candidates `S` (HKNS15 Lemma 2.11): the local
rows found, the instances, the cost (charge 4 per column). -/
def colLoop (A : OuMvAlg) (kb n k1 k2 : ℕ) (v : ℕ → Bool) (I : ℕ) :
    List ℕ → List ℕ → Blocks A → (List ℕ × Blocks A) × ℕ
  | [], _, bs => (([], bs), 0)
  | J :: Js, S, bs =>
    let r := listW (fun b u => chainAsk A kb n k1 k2 b I J u (blockV n k2 v J))
      (S.length + 1) bs S
    let t := colLoop A kb n k1 k2 v I Js (S.filter (fun x => !r.1.1.contains x)) r.1.2
    ((r.1.1 ++ t.1.1, t.1.2), kb * (k1 + 1) + r.2 + t.2)

/-- All block rows `Is` (over the block columns `Js`): the global rows found, the instances,
the cost (charge 5 per row). -/
def rowLoop (A : OuMvAlg) (kb n k1 k2 : ℕ) (v : ℕ → Bool) (Js : List ℕ) :
    List ℕ → Blocks A → (List ℕ × Blocks A) × ℕ
  | [], bs => (([], bs), 0)
  | I :: Is, bs =>
    let r := colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs
    let t := rowLoop A kb n k1 k2 v Js Is r.1.2
    ((r.1.1.map (fun x => I * k1 + x) ++ t.1.1, t.1.2), kb * (k1 + 1) + r.2 + t.2)

/-- **HKNS15's chain** (deterministic): the OMv algorithm built from the OuMv algorithm `A` with
block sizes `k1 n × k2 n` and bookkeeping constant `kb` (charges 1 and 6). -/
def chainAlg (kb : ℕ) (k1 k2 : ℕ → ℕ) (A : OuMvAlg) : OMvAlg where
  State := ℕ × Blocks A
  pre n M :=
    let P := fun I J => A.pre (k1 n) (k2 n) n (blockM n (k1 n) (k2 n) M I J)
    ((n, fun I J => ⟨(P I J).1, (P I J).1, 0, 0, 0⟩),
      (∑ I ∈ Finset.range (nBlk n (k1 n)), ∑ J ∈ Finset.range (nBlk n (k2 n)), (P I J).2) +
        kb * (n * n + nBlk n (k1 n) * nBlk n (k2 n) + 1))
  step st v :=
    let n := st.1
    let r := rowLoop A kb n (k1 n) (k2 n) v (List.range (nBlk n (k2 n)))
      (List.range (nBlk n (k1 n))) st.2
    (((List.range n).map (fun i => r.1.1.contains i), (n, r.1.2)), r.2 + kb * (n + 1))

/-- `k2 = max 1 ⌊n^θ⌋₊`. -/
noncomputable def chainK2 (θ : ℝ) (n : ℕ) : ℕ := max 1 ⌊(n : ℝ) ^ θ⌋₊

/-- The chain with `k2 = max 1 ⌊n^θ⌋₊` and `k1 = dimN1 γ k2 = ⌊k2^γ⌋₊`. -/
noncomputable def omvChain (kb : ℕ) (γ θ : ℝ) (A : OuMvAlg) : OMvAlg :=
  chainAlg kb (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) A

end RangeLIS.Lower.Infer
