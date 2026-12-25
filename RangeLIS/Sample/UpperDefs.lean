import RangeLIS.Sample.RandDefs
import RangeLIS.Sample.DrawDefs
import RangeLIS.Sample.ParamDefs
import RangeLIS.SqrtAlgDefs

/-!
# The whole structure, from whole numbers and random numbers (definitions only)

Preprocessing gets the array, the numbers in `Cfg` and a list of random numbers, and nothing else. It reads the length of the array, computes the cap,
the block length and the number of pivots (`ParamDefs.lean`), draws the pivots (`DrawDefs.lean`) and builds the structure of `R6`
(`TreePivotDefs.lean`). Assignments and queries are those of `R6`.
-/

namespace RangeLIS.Sample

open Steps Adaptive Headline TreePivot PivotAlg SqrtAlg

/-- What is fixed in advance: `a = p/q`, the number of operations `T`, the error `δ = dn/dd`. -/
structure Cfg where
  p : ℕ
  q : ℕ
  T : ℕ
  dn : ℕ
  dd : ℕ

namespace Cfg

noncomputable def a (c : Cfg) : ℝ := (c.p : ℝ) / c.q

noncomputable def δ (c : Cfg) : ℝ := (c.dn : ℝ) / c.dd

/-- `3/4 ≤ a ≤ 1`, `T ≥ 1`, `0 < δ ≤ 1`. -/
structure OK (c : Cfg) : Prop where
  q_pos : 0 < c.q
  a_ge : 3 * c.q ≤ 4 * c.p
  a_le : c.p ≤ c.q
  T_pos : 1 ≤ c.T
  dn_pos : 0 < c.dn
  δ_le : c.dn ≤ c.dd

/-- The computed numbers for arrays of `n` cells. -/
def params (c : Cfg) (n : ℕ) : Steps Params := paramsS c.p c.q c.T c.dn c.dd n

end Cfg

/-- The state: the cap, the block length, and the structure of `R6`. -/
structure RL where
  τ : ℕ
  b : ℕ
  st : TPState (sqrtAlgB b)

/-- Preprocessing. `us` are the random numbers. -/
def rlBuild (c : Cfg) (us : List ℕ) (a : Arr) : Steps RL := do
  tick
  let n ← lenL a
  let P ← c.params n
  let zs ← drawSample P.s n us
  let S ← tpBuild (sqrtAlgB P.b) P.τ P.b zs a
  return ⟨P.τ, P.b, S⟩

/-- `A[x] := v`. -/
def rlAssign (S : RL) (x : ℕ) (v : Option ℤ) : Steps RL := do
  let st ← tpAssign (sqrtAlgB S.b) S.τ S.st x v
  return ⟨S.τ, S.b, st⟩

/-- The answer to the query `(l, r)`, both ends included. -/
def rlQuery (S : RL) (l r : ℕ) : Steps ℕ := tpQuery (sqrtAlgB S.b) S.st l r

/-! ### The structure in use, after the operations `h` -/

def rlState (c : Cfg) (a₀ : Arr) (us : List ℕ) (h : List AOp) : RL :=
  (ups h).foldl (fun S po => (rlAssign S po.1 po.2).val) (rlBuild c us a₀).val

/-- The answer to an operation. Assignments answer `0`. -/
def rlAns (c : Cfg) (a₀ : Arr) (us : List ℕ) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => (rlQuery (rlState c a₀ us h) l r).val

/-- The steps of an operation, if it is an assignment. -/
def rlAssignSteps (c : Cfg) (a₀ : Arr) (us : List ℕ) (h : List AOp) : AOp → ℕ
  | .upd x v => (rlAssign (rlState c a₀ us h) x v).cost
  | .qry _ _ => 0

/-- The steps of the assignments among the first `t` operations, against the adversary `adv`. -/
def rlAssignTotal (c : Cfg) (a₀ : Arr) (adv : List ℕ → AOp) (us : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t,
    rlAssignSteps c a₀ us (hist adv (rlAns c a₀ us) i) (opAt adv (rlAns c a₀ us) i)

/-- The memory between two operations, up to a constant factor: that of the structure of `R6` with the pivots that were drawn
(`tpMemory`), and two numbers. -/
def rlMemory (c : Cfg) (a₀ : Arr) (us : List ℕ) (h : List AOp) : ℕ :=
  let P := (c.params a₀.length).val
  tpMemory (sqrtAlgB P.b) P.τ P.b a₀ (drawSample P.s a₀.length us).val.toFinset h + 2

theorem randoms_ne (n : ℕ) : (randoms n).Nonempty := by
  suffices h : ∀ j m, j ≤ m → (draws m j).Nonempty from h n n le_rfl
  intro j
  induction j with
  | zero => exact fun m _ => ⟨[], by simp [draws]⟩
  | succ j ih =>
    intro m h
    obtain ⟨u, hu⟩ := ih (m - 1) (by omega)
    exact ⟨0 :: u, Finset.mem_image.2 ⟨(0, u), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hu⟩, rfl⟩⟩

/-- **The guarantees of the theorem**, for the exponent `a` and the error `δ`, all up to the constant `K`, powers of
`lg n = ⌊log₂(n + 2)⌋ + 1`, and `lgK n T δ = 1 + ln(nT/δ)`. The random numbers are uniform in `randoms n` (`mem_randoms`). -/
structure Upper (c : Cfg) (a₀ : Arr) (K : ℕ) (a δ : ℝ) : Prop where
  /-- Correctness, and the assignments in expectation, against every randomised adversary. -/
  random : AgainstRandom a₀ c.T δ (PMF.uniformOfFinset (randoms a₀.length) (randoms_ne _)) (rlAns c a₀) (rlAssignTotal c a₀)
    ((a₀.length : ℝ) ^ a) (δ * (a₀.length : ℝ) ^ (3 - 3 * a)) (K * lg a₀.length ^ 5 * lgK a₀.length c.T δ)
  /-- Preprocessing, with the parameters and the drawing of the sample, for all random numbers. -/
  build : ∀ us ∈ randoms a₀.length, ((rlBuild c us a₀).cost : ℝ) ≤
    K * (a₀.length : ℝ) ^ (2 - a) * lg a₀.length ^ 4 * lgK a₀.length c.T δ
  /-- A query, for all random numbers, after any operations. -/
  query : ∀ us ∈ randoms a₀.length, ∀ (h : List AOp) (l r : ℕ), ((rlQuery (rlState c a₀ us h) l r).cost : ℝ) ≤
    K * (a₀.length : ℝ) ^ (3 - 3 * a) * lg a₀.length ^ 2 * lgK a₀.length c.T δ
  /-- One assignment, for all random numbers, after any operations. -/
  assign : ∀ us ∈ randoms a₀.length, ∀ (h : List AOp) (x : ℕ) (v : Option ℤ), ((rlAssign (rlState c a₀ us h) x v).cost : ℝ) ≤
    K * (a₀.length : ℝ) ^ (2 - a) * lg a₀.length ^ 4 * lgK a₀.length c.T δ
  /-- The memory, for all random numbers, after any operations. -/
  space : ∀ us ∈ randoms a₀.length, ∀ h : List AOp, (rlMemory c a₀ us h : ℝ) ≤
    K * (a₀.length : ℝ) ^ (2 - a) * lg a₀.length ^ 5 * lgK a₀.length c.T δ

end RangeLIS.Sample
