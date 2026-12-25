import RangeLIS.LowerFinal.Defs

/-!
# `thm:lower-rand` as stated: definitions (randomised part)

Trusted surface (agent `lowerfinal`, 2026-12-25). Probability model, `RRLStruct`, `ROMvAlg`,
`ROMvCorrect`, `ROMvFast`, `ROMvConj`, `cutExec`, `majority`, `RSt`, `copiesHalf`: as in
`LowerRand/Defs.lean` (read its header).

## Hypotheses (read these)

For every size bound `h`, every **non-empty** array `a` with values in `{1, …, 2N}` and
`|a| ≤ h`, and every sequence `ops` with `FinOps |a| ops` (assignments `p < N` with values in
`{1, …, 2N}`, queries `l ≤ r < N`) and `|ops| ≤ h`, both fixed before the coins are drawn:
* `RCorrectF`: each query is answered correctly with probability at least `2/3`;
* `RPreBoundF cP KP`: expected preprocessing cost `≤ KP·N^cP`;
* `RAmortBoundF U Q`: expected total cost `≤ (N + t_u)·U(N) + (N + t_q)·Q(N)`.

## The algorithm, with rational parameters (all computable)

* `rankFam fam`: the gadget family with every value replaced by its rank among `famVals`
  (`LowerSmall/Defs.lean`): the initial array mapped by `rk V`, toggle values `rk V (tval i b)`,
  the rest unchanged.
* `asmRS fam kb D h k ω Bpre Brun`: `asmR` of `LowerRand/Defs.lean` (same body, same charges)
  on `rankFam fam`, plus the charge `kb·(|V|+1)²` in preprocessing for the ranks (as `asmS`).
* `ceilRoot q m` (the least `k` with `k^q ≥ m`), `powQ N a = ⌈N^a⌉` for rational `a ≥ 0`.
* `budPreQ cP KP N = ⌈24·KP·N^cP⌉` (natural `cP`, rational `KP`) and
  `budRunQ cU a b n N R C = ⌈24·((N + nR)·cU·⌈N^a⌉ + (N + nC)·cU·⌈N^b⌉)⌉` (rational `cU, a, b`):
  the paper's budgets `24κN^c` and `24T`, rounded up.
* `romvQ kb kc D γ θ cP KP cU a b`: at dimension `n`, `2·copiesHalf n` copies with coins for the
  size bound `horizonQ`, inside `chainQ`'s chain (block sizes `k1Q`, `k2Q`) on the min gadget.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand

/-! ### Hypotheses -/

/-- Each query of a fixed restricted sequence is correct with probability at least `2/3`. -/
def _root_.RangeLIS.Lower.Rand.RRLStruct.RCorrectF (D : RRLStruct) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List Op), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    FinOps a.length ops → ∀ j, j < numQuery ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]? = (runOps (a.map some) ops).2[j]?)

/-- Expected preprocessing cost at most `KP·N^cP` (non-empty arrays, values in `{1, …, 2N}`). -/
def _root_.RangeLIS.Lower.Rand.RRLStruct.RPreBoundF (D : RRLStruct) (cP KP : ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ), a ≠ [] → SmallArr a → a.length ≤ h →
    ex (fun ω : D.Coin h => ((D.build h ω a).2 : ℝ)) ≤ KP * (a.length : ℝ) ^ cP

/-- Expected total cost of a fixed restricted sequence at most
`(N + t_u)·U(N) + (N + t_q)·Q(N)`. -/
def _root_.RangeLIS.Lower.Rand.RRLStruct.RAmortBoundF (D : RRLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List Op), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    FinOps a.length ops →
    ex (fun ω : D.Coin h =>
        (((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.2 : ℝ)) ≤
      ((a.length : ℝ) + numAssign ops) * U a.length + ((a.length : ℝ) + numQuery ops) * Q a.length

/-! ### The algorithm -/

/-- The gadget family with values replaced by their ranks among `famVals`. -/
def rankFam (fam : GFam) : GFam :=
  ⟨fun R C M =>
    { arr := fun v => ((fam.data R C M).arr v).map (Option.map (rk (famVals fam R C M)))
      ql := (fam.data R C M).ql
      qr := (fam.data R C M).qr
      K := (fam.data R C M).K
      tpos := (fam.data R C M).tpos
      tval := fun i b => rk (famVals fam R C M) ((fam.data R C M).tval i b) },
   fun R C M => (fam.init R C M).map (rk (famVals fam R C M))⟩

/-- `asmR` (same body and charges) on `rankFam fam`, plus `kb·(|V|+1)²` in preprocessing for
the ranks. -/
def asmRS (fam : GFam) (kb : ℕ) (D : RRLStruct) (h k : ℕ) (ω : Fin k → D.Coin h)
    (Bpre : ℕ → ℕ) (Brun : ℕ → ℕ → ℕ → ℕ) : OuMvAlg where
  State := RSt D k
  pre n1 n2 _ M :=
    let arr := (rankFam fam).init n2 n1 M
    let b := fun i : Fin k => D.build h (ω i) arr
    (⟨fun i => (if (b i).2 ≤ Bpre arr.length then some (b i).1 else none, 0),
        Brun arr.length n2 n1, n2, n1, M, fun _ => false⟩,
      (∑ i, min (b i).2 (Bpre arr.length)) + kb * k * (arr.length + n2 + n1 + 1) +
        kb * ((famVals fam n2 n1 M).length + 1) ^ 2)
  step st u v :=
    let G := (rankFam fam).data st.R st.C st.M
    let ops := roundOps st.C st.R G st.vOld u v
    let e := fun i : Fin k => cutExec D st.bud (st.cps i).1 (st.cps i).2 ops
    let ans := (List.range (numQuery ops)).map
      (fun j => majority ((List.finRange k).map (fun i => (e i).2.1.getD j none)))
    ((decode st.C G u ans, ⟨fun i => (e i).1, st.bud, st.R, st.C, st.M, v⟩),
      (∑ i, (e i).2.2) + kb * k * (st.R + st.C + 1))

/-- The least `k` with `k^q ≥ m`. -/
def ceilRoot (q m : ℕ) : ℕ := if iroot q m ^ q = m then iroot q m else iroot q m + 1

/-- `⌈N^a⌉` for rational `a ≥ 0`. -/
def powQ (N : ℕ) (a : ℚ) : ℕ := ceilRoot a.den (N ^ a.num.toNat)

/-- Preprocessing budget `⌈24·KP·N^cP⌉`. -/
def budPreQ (cP : ℕ) (KP : ℚ) (N : ℕ) : ℕ := ⌈24 * KP * (N : ℚ) ^ cP⌉₊

/-- Run budget `⌈24·((N + nR)·cU·⌈N^a⌉ + (N + nC)·cU·⌈N^b⌉)⌉`. -/
def budRunQ (cU a b : ℚ) (n N R C : ℕ) : ℕ :=
  ⌈24 * (((N : ℚ) + n * R) * (cU * powQ N a) + ((N : ℚ) + n * C) * (cU * powQ N b))⌉₊

/-- The size bound for the coins: `14·(k1k2)² + n·(k1 + k2)`. -/
def horizonQ (γ θ : ℚ) (n : ℕ) : ℕ :=
  14 * (k1Q γ (k2Q θ n) * k2Q θ n) ^ 2 + n * (k1Q γ (k2Q θ n) + k2Q θ n)

/-- **The randomised OMv algorithm** of the proof of `thm:lower-rand`, rational parameters. -/
def romvQ (kb kc : ℕ) (D : RRLStruct) (γ θ : ℚ) (cP : ℕ) (KP cU a b : ℚ) : ROMvAlg where
  Seed n := Fin (2 * copiesHalf n) → D.Coin (horizonQ γ θ n)
  seedFin _ := inferInstance
  seedNe _ := inferInstance
  alg n ω := chainAlg kc (fun n => k1Q γ (k2Q θ n)) (k2Q θ)
    (asmRS minFam kb D (horizonQ γ θ n) (2 * copiesHalf n) ω (budPreQ cP KP) (budRunQ cU a b n))

end RangeLIS.Lower.Final
