import RangeLIS.Lower.L1
import RangeLIS.Lower.L2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A light model of computation for the inference L1/L2 ⇐ γ-OuMv hardness (definitions only)

Trusted surface (added 2026-11-22, agent `lowerinfer`). ROADMAP §4 item 2. The prose is
`results/range-lis/solution/lower_bounds/LOWER.md` (§1 model, §3 S0–S8); this file states the
model in which its deterministic part is a theorem (`InferRun.lean`, `InferAsym.lean`, `InferMain.lean`;
what the class of algorithms contains: `InferClass.lean`).

## The model

**Range-LIS structures** (`RLStruct`, LOWER.md §1.1). An abstract data type: a type of states,
`build` (preprocess an array of integers), `assign s p y` (`A[p] := y`) and `query s l r`
(`LIS(A[l..r])`, both ends inclusive; may change the state, e.g. a self-adjusting structure).
**Every operation returns its own cost** (a natural number). `exec` runs an operation sequence
and adds up the costs. A structure is
* `Correct`: from `build a`, on every operation sequence whose assignments are in range
  (`ValidOps`), the answers are those of the specification `runOps` (`Reduction.lean`: an
  assignment is `List.set`, a query is `rangeLis` of the current array);
* `PreBound D cP KP`: building an array of length `N` costs at most `KP·(N+1)^cP` (polynomial
  preprocessing, LOWER.md (P));
* `AmortBound D U Q`: from every non-empty array, on every valid sequence with `t_u` assignments and `t_q` queries the total
  cost is at most `(N + t_u)·U(N) + (N + t_q)·Q(N)`: LOWER.md (T), HKNS15's amortisation with
  `m0 = N`; `WorstBound D U Q` (every single operation from a reachable state costs at most
  `U(N)` / `Q(N)`) implies it (`amort_of_worst`).

**γ-OuMv algorithms** (`OuMvAlg`, LOWER.md §1.2, HKNS15 Definition 2.6). A type of states,
`pre n1 n2 n3 M` (preprocess the `n1 × n2` Boolean matrix; the algorithm knows `n1, n2, n3`, as in
HKNS15), and `step s u v`, which returns the bit for the pair `(u, v)` and the next state.
**Online by construction**: the bit for pair `t` is computed before pair `t+1` is seen. Costs
are returned by `pre` and `step`; `run` adds the costs of the steps (computation time). An
instance for `γ` and threshold `λ` (`OuMvInst`): `n2 ≥ 1`, `n1 = ⌊n2^γ⌋`,
`(n1·n2)^λ ≤ n3`, exactly `n3` pairs. `OuMvCorrect`: every output is `uᵀMv` on every such
instance. `OuMvFast`: there are constants `c, K` and `ε > 0` with preprocessing
`≤ K·(n1n2 + 1)^c` and computation `≤ K·n1^{1−ε}·n2·n3` on **every** such instance (not only
large ones: the strictest reading of `O(·)`, so the hypothesis below is the weakest reading).

**The hypothesis** `OuMvHard 𝒜 γ λ`: no algorithm in the class `𝒜` is correct and fast. It is
a `Prop` used as a hypothesis, never an axiom. **The class `𝒜` is essential**: costs here are
*declared* by the algorithm, not derived from a machine, so over all algorithms the hypothesis
is false (`not_hard_all`: the algorithm that computes `uᵀMv` and declares cost 0). It is also
false for every class containing the algorithm that charges for reading all input bits but not for
computing (`not_hard_read`), and for every class containing the algorithm assembled from a
structure that declares unit costs (`not_hard_assembled`), e.g. "all algorithms assembled from
correct structures"; for such classes `l1_lower` and `l2_lower` say nothing. The intended `𝒜`:
"some word-RAM program produces the outputs online within a constant factor of the declared
costs". No such class is defined in Lean. `𝒜` adds no logical content: `l1_lower` over all
classes is equivalent to the reduction (`lower_iff_reduction`), so **the theorems to read are
`l1_reduction` and `l2_reduction`**. The hypothesis `𝒜 (asmL1 kb D)` therefore contains, by
reading: the declared costs of `D` are honest running times; `kb` is large enough (`kb = 0` is
allowed); the gadget tables are stored in preprocessing (Charges, below); word size. With that `𝒜`, `OuMvHard 𝒜 γ λ` is implied by (H) of LOWER.md §1.2 (registry
`lemma-hkns15-oumv-polynomial-n3` with `κ = λ`): a deterministic correct algorithm has error 0,
and `K·(n1n2+1)^c ≤ K·2^{max c 1}·(n1n2)^{max c 1}` for `n1n2 ≥ 1`.

## The assembled algorithm (`asm`, LOWER.md §3 S1–S3)

For a gadget family `fam` (`GFam`: gadget data and the initial integer array, vector `0`, for
each `(R, C, M)`) and a structure `D`: `R := n2` toggles, `C := n1` queries. `pre` builds `D` on
the initial array; `step` runs the round transcript `roundOps` (Reduction.lean) of the pair
against `D` and decodes the answers with `decode`. The state is `D`'s state, `R`, `C`, `M` and
the current vector.

**Charges** (the bookkeeping of the reduction, GADGETS.md §3, explicit and with a free constant
`kb`): `pre` charges `kb·(N + R + C + 1)` on top of `D`'s build (writing the `N` array cells,
the `R` toggle positions and values, the `C` query ranges and constants); `step` charges
`kb·(R + C + 1)` on top of `D`'s operations (comparing `vOld` with `v` on `R` coordinates,
selecting the `C` rows of `u`, issuing the operations, decoding at most `C` answers, storing `v`).
The Lean functions are not instrumented, and **the charge is not the cost of the code as written**:
the state holds `M`, and `step` recomputes `fam.data R C M`, whose `ql`, `qr`, `tpos` are lengths of
concatenated lists. It is the charge of an implementation that stores the tables `ql, qr, K, tpos,
tval` during `pre`, which `kb·(N + R + C + 1)` pays for (GADGETS.md §3 item 2).

## Deliberate restrictions and deviations (check these)

1. **Deterministic** structures and algorithms only. Randomisation (Monte Carlo error 1/3, the
   `k` copies, majority vote, 24× Markov budgets of LOWER.md S5) and the coupling of §4 T5 are
   not modelled. Las Vegas / expected-time structures are not covered by this file.
2. Queries are not required to lie in range: `D` must answer every `query l r` as `rangeLis`
   does (`0` if `r < l`, cut at the end of the array). A structure that handles only
   `l ≤ r < N` is turned into one of these by an `O(1)` wrapper; not formalised. Assignments are
   required to be in range only (`ValidOps`); the reduction's are (`tpos_lt`).
3. One constant `cU` bounds both `U(N) ≤ cU·N^a` and `Q(N) ≤ cU·N^b` (take the larger one).
4. `OuMvFast` asks for a saving in `n1` (one of the three summands of HKNS15's õõ), on all
   instances above the threshold, `n2 ≥ 1` (so `n1 ≥ 1`); `(n1n2+1)^c` replaces `(n1n2)^c`.
5. Vectors and the matrix are functions `ℕ → Bool`, read only below `n1`, `n2`; correctness is
   required for all of them.
6. A structure must be correct and within its bounds for arrays and assignments of arbitrary
   integers. A structure that pays for the length of a value, or accepts only values polynomial in
   `N`, is not covered; LOWER.md §1.1 handles it by the rank remark, which is not formalised. That
   the gadgets' values are polynomial in `N` is by inspection (AGENT_REVIEW32 D5).
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-! ### Range-LIS structures -/

/-- A dynamic range-LIS structure as an abstract data type; every operation returns its cost. -/
structure RLStruct where
  /-- the states -/
  State : Type
  /-- preprocessing of an array of integers: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- `LIS(A[l..r])`: (answer, next state) and cost -/
  query : State → ℕ → ℕ → (ℕ × State) × ℕ

/-- Run an operation sequence: final state, answers in order, total cost. -/
def RLStruct.exec (D : RLStruct) : D.State → List Op → D.State × List ℕ × ℕ
  | s, [] => (s, [], 0)
  | s, Op.assign p y :: ops =>
    let r := D.assign s p y
    let t := D.exec r.1 ops
    (t.1, t.2.1, r.2 + t.2.2)
  | s, Op.query l r :: ops =>
    let q := D.query s l r
    let t := D.exec q.1.2 ops
    (t.1, q.1.1 :: t.2.1, q.2 + t.2.2)

/-- Every assignment of the sequence is inside an array of length `N`. -/
def ValidOps (N : ℕ) (ops : List Op) : Prop :=
  ∀ o ∈ ops, ∀ p y, o = Op.assign p y → p < N

/-- Correctness: from `build a`, the answers on every valid sequence are the specification's. -/
def RLStruct.Correct (D : RLStruct) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), ValidOps a.length ops →
    (D.exec (D.build a).1 ops).2.1 = (runOps (a.map some) ops).2

/-- Polynomial preprocessing: building an array of length `N` costs at most `KP·(N+1)^cP`. -/
def RLStruct.PreBound (D : RLStruct) (cP KP : ℝ) : Prop :=
  ∀ a : List ℤ, ((D.build a).2 : ℝ) ≤ KP * ((a.length : ℝ) + 1) ^ cP

/-- Amortised bound (LOWER.md (T)): total cost of any valid sequence with `t_u` assignments and
`t_q` queries, from `build a` (`N = |a|`), is at most `(N + t_u)·U(N) + (N + t_q)·Q(N)`.
Non-empty arrays only: at `N = 0` the bounds `cU·N^b` with `b > 0` are `0`, and would force every
query on the empty array to be free (AGENT_REVIEW32 D1). -/
def RLStruct.AmortBound (D : RLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), a ≠ [] → ValidOps a.length ops →
    ((D.exec (D.build a).1 ops).2.2 : ℝ) ≤
      ((a.length : ℝ) + numAssign ops) * U a.length + ((a.length : ℝ) + numQuery ops) * Q a.length

/-- Worst-case bound: from every state reachable from `build a` by a valid sequence, every
in-range assignment costs at most `U(N)` and every query at most `Q(N)`. Non-empty arrays only,
as in `AmortBound`. -/
def RLStruct.WorstBound (D : RLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), a ≠ [] → ValidOps a.length ops →
    (∀ p y, p < a.length →
      ((D.assign (D.exec (D.build a).1 ops).1 p y).2 : ℝ) ≤ U a.length) ∧
    (∀ l r, ((D.query (D.exec (D.build a).1 ops).1 l r).2 : ℝ) ≤ Q a.length)

/-! ### γ-OuMv algorithms -/

/-- A pair `(u, v)` of vectors. -/
abbrev Pair := (ℕ → Bool) × (ℕ → Bool)

/-- An online algorithm for OuMv: preprocessing of `(n1, n2, n3, M)` and one step per pair;
both return their cost. -/
structure OuMvAlg where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  pre : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → State × ℕ
  /-- one pair: (output bit, next state) and cost -/
  step : State → (ℕ → Bool) → (ℕ → Bool) → (Bool × State) × ℕ

/-- Feed the pairs one by one: the output bits and the total computation cost. -/
def OuMvAlg.runFrom (A : OuMvAlg) : A.State → List Pair → List Bool × ℕ
  | _, [] => ([], 0)
  | s, p :: ps =>
    let r := A.step s p.1 p.2
    let t := A.runFrom r.1.2 ps
    (r.1.1 :: t.1, r.2 + t.2)

/-- The run on an instance: output bits and computation cost (preprocessing not included). -/
def OuMvAlg.run (A : OuMvAlg) (n1 n2 n3 : ℕ) (M : ℕ → ℕ → Bool) (ps : List Pair) :
    List Bool × ℕ :=
  A.runFrom (A.pre n1 n2 n3 M).1 ps

/-- `n1 = ⌊n2^γ⌋` (HKNS15 Definition 2.6). -/
noncomputable def dimN1 (γ : ℝ) (n2 : ℕ) : ℕ := ⌊(n2 : ℝ) ^ γ⌋₊

/-- The instances of γ-OuMv above the threshold `n3 ≥ (n1·n2)^λ`, with `n2 ≥ 1`. -/
def OuMvInst (γ lam : ℝ) (n2 n3 : ℕ) (ps : List Pair) : Prop :=
  1 ≤ n2 ∧ ((dimN1 γ n2 : ℝ) * n2) ^ lam ≤ n3 ∧ ps.length = n3

/-- Correct on every instance above the threshold. -/
def OuMvCorrect (A : OuMvAlg) (γ lam : ℝ) : Prop :=
  ∀ n2 n3 M ps, OuMvInst γ lam n2 n3 ps →
    (A.run (dimN1 γ n2) n2 n3 M ps).1 = ps.map (fun p => uMv (dimN1 γ n2) n2 M p.1 p.2)

/-- Polynomial preprocessing and computation `K·n1^{1−ε}·n2·n3` on every instance above the
threshold. -/
def OuMvFast (A : OuMvAlg) (γ lam : ℝ) : Prop :=
  ∃ c K ε : ℝ, 0 < ε ∧ ∀ n2 n3 M ps, OuMvInst γ lam n2 n3 ps →
    ((A.pre (dimN1 γ n2) n2 n3 M).2 : ℝ) ≤ K * ((dimN1 γ n2 : ℝ) * n2 + 1) ^ c ∧
    ((A.run (dimN1 γ n2) n2 n3 M ps).2 : ℝ) ≤ K * (dimN1 γ n2 : ℝ) ^ (1 - ε) * n2 * n3

/-- The hypothesis (a `Prop`, never an axiom): no algorithm of the class `𝒜` is correct and
fast for γ-OuMv above the threshold `λ`. -/
def OuMvHard (𝒜 : OuMvAlg → Prop) (γ lam : ℝ) : Prop :=
  ∀ A, 𝒜 A → ¬ (OuMvCorrect A γ lam ∧ OuMvFast A γ lam)

/-! ### The assembled algorithm -/

/-- A gadget family: gadget data and the initial integer array (vector `0`) for `(R, C, M)`. -/
structure GFam where
  /-- the gadget data -/
  data : ℕ → ℕ → (ℕ → ℕ → Bool) → GadgetData
  /-- the initial array, as integers -/
  init : ℕ → ℕ → (ℕ → ℕ → Bool) → List ℤ

/-- L1's family: the rectangular GJ embedding, `W = 3C+3` (`gjData`, `L1.lean`). -/
def gjFam : GFam := ⟨gjData, fun R C M => gjVals R C (3 * C + 3) M (fun _ => false)⟩

/-- L2's family: the band gadget, `W = 3R+1` (`bandData`, `L2.lean`). -/
def bandFam : GFam :=
  ⟨bandData, fun R C M => bandVals R C (3 * R + 1) (bandLb C M) (bandRb C M) (fun _ => false)⟩

/-- The γ-OuMv algorithm assembled from the structure `D` and the gadget family `fam`, with
bookkeeping constant `kb` (`R = n2` toggles, `C = n1` queries). -/
def asm (fam : GFam) (kb : ℕ) (D : RLStruct) : OuMvAlg where
  State := D.State × ℕ × ℕ × (ℕ → ℕ → Bool) × (ℕ → Bool)
  pre n1 n2 _ M :=
    let arr := fam.init n2 n1 M
    let b := D.build arr
    ((b.1, n2, n1, M, fun _ => false), b.2 + kb * (arr.length + n2 + n1 + 1))
  step st u v :=
    let s := st.1
    let R := st.2.1
    let C := st.2.2.1
    let M := st.2.2.2.1
    let vOld := st.2.2.2.2
    let G := fam.data R C M
    let e := D.exec s (roundOps C R G vOld u v)
    ((decode C G u e.2.1, (e.1, R, C, M, v)), e.2.2 + kb * (R + C + 1))

/-- L1's algorithm. -/
abbrev asmL1 (kb : ℕ) (D : RLStruct) : OuMvAlg := asm gjFam kb D

/-- L2's algorithm. -/
abbrev asmL2 (kb : ℕ) (D : RLStruct) : OuMvAlg := asm bandFam kb D

/-! ### The exponents (LOWER.md S0, §3.1) -/

/-- L1: `δ = (1−2a−b)/4`, `α = a+δ`, `β = 1−2α`, `γ = α/β`. -/
noncomputable def l1Gamma (a b : ℝ) : ℝ :=
  (a + (1 - 2 * a - b) / 4) / (1 - 2 * (a + (1 - 2 * a - b) / 4))

/-- L2: `δ = (1−a−2b)/4`, `ρ = b+δ`, `γ = (1−2ρ)/ρ`. -/
noncomputable def l2Gamma (a b : ℝ) : ℝ :=
  (1 - 2 * (b + (1 - a - 2 * b) / 4)) / (b + (1 - a - 2 * b) / 4)

end RangeLIS.Lower.Infer
