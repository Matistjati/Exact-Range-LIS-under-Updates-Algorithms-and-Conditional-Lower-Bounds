import RangeLIS.Lower.Chain

/-!
# The randomised lower bound (thm:lower-rand): model and construction (definitions only)

Trusted surface (agent `lowerrand`, 2026-12-25). Paper: `publication/paper/sections/lower.tex`,
subsection `lower:rand`. Deterministic model: `RangeLIS/Lower/InferDefs.lean` (declared costs),
chain: `RangeLIS/Lower/ChainDefs.lean`. Statements of this earlier version: `LowerRand/Main.lean`; final: `LowerFinal/RMain.lean`.

## Probability model

Probability is counting: `pr p` is the fraction of the elements of a finite type that satisfy
`p`, `ex f` the average of `f`. All randomness is a uniform element of a finite non-empty type.

**Randomised range-LIS structure** (`RRLStruct`). A type of states, for every *size bound* `h`
a finite non-empty type `Coin h` of coin outcomes, and `build h ω a` (preprocess the array `a`
with coins `ω`); `assign` and `query` are deterministic functions of the state (the coins are
kept in the state if needed, so this is no restriction). `D.inst h ω` is the deterministic
`RLStruct` for the coins `ω`. The bound `h` is promised to be at least the array length and the
number of operations; a structure may ignore it.

**Hypotheses on the structure** (paper: for every initial array and every operation sequence,
both fixed in advance). For every `h`, every array `a` with `|a| ≤ h` and every valid operation
sequence `ops` with `|ops| ≤ h` (fixed before `ω` is drawn):
* `RPreBound cP KP`: `E_ω[build cost] ≤ KP·(N+1)^cP`;
* `RAmortBound U Q` (non-empty `a`): `E_ω[cost of ops after build] ≤ (N+t_u)·U(N) + (N+t_q)·Q(N)`;
* `RCorrect`: for every `j` below the number of queries, the `j`-th answer equals the
  specification's with probability at least `2/3`.

**Randomised OMv algorithm** (`ROMvAlg`). For each dimension `n` a finite non-empty seed type
and, for each seed, a deterministic online `OMvAlg` (InferHKNS.lean) used at dimension `n`.
`ROMvCorrect`: for every `n ≥ 1`, every matrix and every list of `n` vectors (fixed in advance),
all outputs are correct with probability at least `2/3`. `ROMvFast ε`: total declared cost
`≤ K·n^{3−ε}` on **every** seed. `ROMvConj 𝒜'`: no algorithm of the class `𝒜'` is both.

## The construction (paper, proof of thm:lower-rand)

* `cutExec D B`: one copy run with a step budget `B` for the current run. An operation whose
  cost would take the copy past `B` is interrupted: the copy is charged the steps up to `B`
  and is dead (answers `none`) until the next restore.
* `asmR fam kb D h k ω Bpre Brun`: the γ-OuMv algorithm of `asm` (InferDefs.lean) with `k`
  copies of `D` built with coins `ω i`. A copy whose build costs more than `Bpre N` is dead
  for good (charged `Bpre N`). Each pair runs `roundOps` on every live copy; answer `j` is the
  value returned by more than half of the `k` copies (`majority`, `0` if none); then `decode`.
  Charges: copies' (cut) costs, plus `kb·k·(N+R+C+1)` in preprocessing (writing the array and
  tables for `k` copies) and `kb·k·(R+C+1)` per pair (issuing at most `R+C` operations to `k`
  copies, `≤ C` majority votes over `k` answers in `O(k)` each (Boyer–Moore), decoding). As in
  InferDefs.lean the charge is that of an implementation, not of the Lean code as written.
* `romvChain`: at dimension `n`, `2·copiesHalf n` copies, coins for size bound `horizon`, the
  run budget `⌊24·((N+n·R)·cU·N^a + (N+n·C)·cU·N^b)⌋` and preprocessing budget
  `⌊24·KP·(N+1)^cP⌋` (the paper's `24T` and `24κN^c`), inside `chainAlg kc` with HKNS15's
  blocks (`omvChain`'s sizes). Roll back (ChainDefs charge 3) restores a block's copies to
  their state right after preprocessing, including their coins: every run reuses the same
  coins (the paper draws fresh ones; the analysis does not need it, see Main.lean).
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### Probability by counting -/

open Classical in
/-- The probability of `p` for a uniform element of the finite type `Ω`. -/
noncomputable def pr {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card Ω

/-- The expectation of `f` for a uniform element of the finite type `Ω`. -/
noncomputable def ex {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-! ### Randomised range-LIS structures -/

/-- A randomised range-LIS structure: coins are drawn once, uniformly from the finite type
`Coin h` for the size bound `h`, and given to `build`. -/
structure RRLStruct where
  /-- the states -/
  State : Type
  /-- the coin outcomes for size bound `h` -/
  Coin : ℕ → Type
  /-- finitely many -/
  coinFin : ∀ h, Fintype (Coin h)
  /-- at least one -/
  coinNe : ∀ h, Nonempty (Coin h)
  /-- preprocessing with size bound `h` and coins `ω`: initial state and cost -/
  build : (h : ℕ) → Coin h → List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- `LIS(A[l..r])`: (answer, next state) and cost -/
  query : State → ℕ → ℕ → (ℕ × State) × ℕ

attribute [instance] RRLStruct.coinFin RRLStruct.coinNe

/-- The deterministic structure for size bound `h` and coins `ω`. -/
def RRLStruct.inst (D : RRLStruct) (h : ℕ) (ω : D.Coin h) : RLStruct :=
  ⟨D.State, D.build h ω, D.assign, D.query⟩

/-- Expected preprocessing cost at most `KP·(N+1)^cP`. -/
def RRLStruct.RPreBound (D : RRLStruct) (cP KP : ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ), a.length ≤ h →
    ex (fun ω : D.Coin h => ((D.build h ω a).2 : ℝ)) ≤ KP * ((a.length : ℝ) + 1) ^ cP

/-- Expected total cost of every fixed valid sequence at most
`(N + t_u)·U(N) + (N + t_q)·Q(N)` (non-empty arrays, as `RLStruct.AmortBound`). -/
def RRLStruct.RAmortBound (D : RRLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List Op), a ≠ [] → a.length ≤ h → ops.length ≤ h →
    ValidOps a.length ops →
    ex (fun ω : D.Coin h =>
        (((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.2 : ℝ)) ≤
      ((a.length : ℝ) + numAssign ops) * U a.length + ((a.length : ℝ) + numQuery ops) * Q a.length

/-- Every query of every fixed valid sequence is answered correctly with probability at least
`2/3` (answer `j` compared with answer `j` of the specification `runOps`). -/
def RRLStruct.RCorrect (D : RRLStruct) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List Op), a.length ≤ h → ops.length ≤ h →
    ValidOps a.length ops → ∀ j, j < numQuery ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]? = (runOps (a.map some) ops).2[j]?)

/-! ### Randomised OMv algorithms -/

/-- A randomised online OMv algorithm: at dimension `n`, a uniform seed from a finite type, and
for each seed a deterministic online algorithm (used at dimension `n`). -/
structure ROMvAlg where
  /-- seeds at dimension `n` -/
  Seed : ℕ → Type
  /-- finitely many -/
  seedFin : ∀ n, Fintype (Seed n)
  /-- at least one -/
  seedNe : ∀ n, Nonempty (Seed n)
  /-- the algorithm for seed `ω` -/
  alg : (n : ℕ) → Seed n → OMvAlg

attribute [instance] ROMvAlg.seedFin ROMvAlg.seedNe

/-- Error probability at most `1/3` on every input (`n ≥ 1`, any matrix, `n` vectors). -/
def ROMvCorrect (B : ROMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    2 / 3 ≤ pr (fun ω : B.Seed n =>
      ((B.alg n ω).runFrom ((B.alg n ω).pre n M).1 vs).1 = vs.map (mv n M))

/-- Total cost at most `K·n^{3−ε}` on every input and every seed. -/
def ROMvFast (ε : ℝ) (B : ROMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)) (ω : B.Seed n), 1 ≤ n → vs.length = n →
    (((B.alg n ω).pre n M).2 : ℝ) + (((B.alg n ω).runFrom ((B.alg n ω).pre n M).1 vs).2 : ℝ) ≤
      K * (n : ℝ) ^ (3 - ε)

/-- The OMv conjecture for randomised algorithms of the class `𝒜'`. -/
def ROMvConj (𝒜' : ROMvAlg → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, 𝒜' B → ¬ (ROMvCorrect B ∧ ROMvFast ε B)

/-! ### One copy with a budget -/

/-- Run `ops` on a copy (state, or `none` if dead; steps spent in this run) with budget `B`:
new copy, answers (`none` from a dead copy), charged cost. -/
def cutExec (D : RRLStruct) (B : ℕ) : Option D.State → ℕ → List Op →
    (Option D.State × ℕ) × List (Option ℕ) × ℕ
  | none, sp, ops => ((none, sp), List.replicate (numQuery ops) none, 0)
  | some s, sp, [] => ((some s, sp), [], 0)
  | some s, sp, Op.assign p y :: ops =>
    let r := D.assign s p y
    if sp + r.2 ≤ B then
      let t := cutExec D B (some r.1) (sp + r.2) ops
      (t.1, t.2.1, r.2 + t.2.2)
    else ((none, sp), List.replicate (numQuery ops) none, B - sp)
  | some s, sp, Op.query l r :: ops =>
    let q := D.query s l r
    if sp + q.2 ≤ B then
      let t := cutExec D B (some q.1.2) (sp + q.2) ops
      (t.1, some q.1.1 :: t.2.1, q.2 + t.2.2)
    else ((none, sp), List.replicate (numQuery ops + 1) none, B - sp)

/-- The value returned by more than half of the copies, `0` if there is none. -/
def majority (xs : List (Option ℕ)) : ℕ :=
  ((xs.filterMap id).find? (fun x => decide (xs.length < 2 * xs.count (some x)))).getD 0

/-! ### The amplified γ-OuMv algorithm -/

/-- State of `asmR`: the copies, the run budget, `R`, `C`, `M`, the current vector. -/
structure RSt (D : RRLStruct) (k : ℕ) where
  /-- the copies: state (`none` if dead) and steps spent in this run -/
  cps : Fin k → Option D.State × ℕ
  /-- the budget of a copy per run -/
  bud : ℕ
  /-- `R = n2` -/
  R : ℕ
  /-- `C = n1` -/
  C : ℕ
  /-- the matrix -/
  M : ℕ → ℕ → Bool
  /-- the vector the arrays encode -/
  vOld : ℕ → Bool

/-- The γ-OuMv algorithm with `k` copies of `D` (size bound `h`, coins `ω`), preprocessing
budget `Bpre N` and run budget `Brun N R C` for arrays of length `N`. -/
noncomputable def asmR (fam : GFam) (kb : ℕ) (D : RRLStruct) (h k : ℕ) (ω : Fin k → D.Coin h)
    (Bpre : ℕ → ℕ) (Brun : ℕ → ℕ → ℕ → ℕ) : OuMvAlg where
  State := RSt D k
  pre n1 n2 _ M :=
    let arr := fam.init n2 n1 M
    let b := fun i : Fin k => D.build h (ω i) arr
    (⟨fun i => (if (b i).2 ≤ Bpre arr.length then some (b i).1 else none, 0),
        Brun arr.length n2 n1, n2, n1, M, fun _ => false⟩,
      (∑ i, min (b i).2 (Bpre arr.length)) + kb * k * (arr.length + n2 + n1 + 1))
  step st u v :=
    let G := fam.data st.R st.C st.M
    let ops := roundOps st.C st.R G st.vOld u v
    let e := fun i : Fin k => cutExec D st.bud (st.cps i).1 (st.cps i).2 ops
    let ans := (List.range (numQuery ops)).map
      (fun j => majority ((List.finRange k).map (fun i => (e i).2.1.getD j none)))
    ((decode st.C G u ans, ⟨fun i => (e i).1, st.bud, st.R, st.C, st.M, v⟩),
      (∑ i, (e i).2.2) + kb * k * (st.R + st.C + 1))

/-! ### The randomised OMv algorithm -/

/-- Half the number of copies at dimension `n`: `36·(⌊log₂(48n⁴)⌋ + 1)`. -/
def copiesHalf (n : ℕ) : ℕ := 36 * (Nat.log 2 (48 * n ^ 4) + 1)

/-- The size bound given to the copies at dimension `n`: `Hn·(k1·k2)² + n·(k1+k2)` (array
length `≤ Hn·(k1k2)²`, at most `n·(k1+k2)` operations in a run). -/
noncomputable def horizon (Hn : ℕ) (γ θ : ℝ) (n : ℕ) : ℕ :=
  Hn * (dimN1 γ (chainK2 θ n) * chainK2 θ n) ^ 2 + n * (dimN1 γ (chainK2 θ n) + chainK2 θ n)

/-- Preprocessing budget `⌊24·KP·(N+1)^cP⌋`. -/
noncomputable def budPre (cP KP : ℝ) (N : ℕ) : ℕ := ⌊24 * (KP * ((N : ℝ) + 1) ^ cP)⌋₊

/-- Run budget `⌊24·((N+n·R)·cU·N^a + (N+n·C)·cU·N^b)⌋` (`n` pairs per run). -/
noncomputable def budRun (cU a b : ℝ) (n N R C : ℕ) : ℕ :=
  ⌊24 * (((N : ℝ) + n * R) * (cU * (N : ℝ) ^ a) + ((N : ℝ) + n * C) * (cU * (N : ℝ) ^ b))⌋₊

/-- **The randomised OMv algorithm** of the proof of thm:lower-rand. -/
noncomputable def romvChain (fam : GFam) (kb kc Hn : ℕ) (D : RRLStruct) (γ θ cP KP cU a b : ℝ) :
    ROMvAlg where
  Seed n := Fin (2 * copiesHalf n) → D.Coin (horizon Hn γ θ n)
  seedFin _ := inferInstance
  seedNe _ := inferInstance
  alg n ω := chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ)
    (asmR fam kb D (horizon Hn γ θ n) (2 * copiesHalf n) ω (budPre cP KP) (budRun cU a b n))

/-- L1's instance (GJ gadget, `γ = l1Gamma a b`). -/
noncomputable abbrev romvL1 (kb kc : ℕ) (D : RRLStruct) (θ cP KP cU a b : ℝ) : ROMvAlg :=
  romvChain gjFam kb kc 14 D (l1Gamma a b) θ cP KP cU a b

/-- L2's instance (band gadget, `γ = l2Gamma a b`). -/
noncomputable abbrev romvL2 (kb kc : ℕ) (D : RRLStruct) (θ cP KP cU a b : ℝ) : ROMvAlg :=
  romvChain bandFam kb kc 14 D (l2Gamma a b) θ cP KP cU a b

end RangeLIS.Lower.Rand
