import RangeLIS.GapDefs

/-!
# Range LIS of a list under insertions and deletions, long answers included: what is proved (definitions only)

The structure is `TPI` (`GapDefs.lean`): the slots and, on them, the structure of R4 and R6. As there, `S` is the random sample of
pivots, here slots, and an adversary chooses every operation from the answers it has seen (`RangeLIS/AdaptiveCore.lean`).
-/

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg TreePivot Adaptive Headline Finset

/-- Operations on the array for `T` operations on the list. -/
def lowT (n T : ℕ) : ℕ := (5 * lg n ^ 2 + 1) * T

/-- An operation: an insertion or a deletion, or the query for the elements number `l, …, r`. -/
inductive LOp where
  | upd (o : Op)
  | qry (l r : ℕ)

def LOp.asUpd : LOp → Option Op
  | .upd o => some o
  | .qry _ _ => none

/-- The insertions and deletions of a history, in order. -/
def lups (h : List LOp) : List Op := h.filterMap LOp.asUpd

/-- The exact answer after the operations `h`, by brute force. Insertions and deletions answer `0`. -/
def loracle (n : ℕ) (xs : List ℤ) (h : List LOp) : LOp → ℕ
  | .upd _ => 0
  | .qry l r => listLis (applyOps n xs (lups h)) l r

/-- The state after the operations `h`. A query changes nothing. -/
def tpiState (P : PrefixAlg) (τ R n : ℕ) (xs : List ℤ) (S : Finset ℕ) (h : List LOp) : TPI P :=
  (lups h).foldl (fun st o => (tpiStep P τ st o).val) (tpiBuild P τ R n (S.sort (· ≤ ·)) xs).val

/-- The answer to an operation after the operations `h`. -/
def tpiAns (P : PrefixAlg) (τ R n : ℕ) (xs : List ℤ) (S : Finset ℕ) (h : List LOp) : LOp → ℕ
  | .upd _ => 0
  | .qry l r => (tpiQuery P (tpiState P τ R n xs S h) l r).val

/-- The steps of an operation after the operations `h`, if it is an insertion or a deletion (`0` for a query). -/
def tpiSteps (P : PrefixAlg) (τ R n : ℕ) (xs : List ℤ) (S : Finset ℕ) (h : List LOp) : LOp → ℕ
  | .upd o => (tpiStep P τ (tpiState P τ R n xs S h) o).cost
  | .qry _ _ => 0

/-- The steps of the insertions and deletions among the first `t` operations, when the adversary `adv` plays against the
structure with the sample `S`. -/
def tpiTotal (P : PrefixAlg) (τ R n : ℕ) (xs : List ℤ) (adv : List ℕ → LOp) (S : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t,
    tpiSteps P τ R n xs S (hist adv (tpiAns P τ R n xs S) i) (opAt adv (tpiAns P τ R n xs S) i)

/-- The number of insertions and deletions among the first `t` operations, when `adv` gets the exact answers. -/
def numUpd (n : ℕ) (xs : List ℤ) (adv : List ℕ → LOp) (t : ℕ) : ℕ := (lups (hist adv (loracle n xs) t)).length

/-- The memory after the operations `h`, up to a constant factor: that of the array structure (`tpMemory`) after all assignments it
got, and the tree over the slots. -/
def tpiMemory (P : PrefixAlg) (τ R n : ℕ) (xs : List ℤ) (S : Finset ℕ) (h : List LOp) : ℕ :=
  let G := (gapStart n xs).val
  tpMemory P τ R (cellsLay G.s G.lay []).val S ((gapMoves G (lups h)).map fun m => .upd m.1 m.2) +
    (gapRun G (lups h)).lay.cells

/-- The structure for lists with at most `n` elements, started with `xs`, over `T` operations with error `δ`, for one cap `τ`, period `R`
and space of samples: it is correct; the insertions and deletions take `U` steps each, over the whole run and on average over the
sample, plus `δ Q` for each operation; a query takes `Q` steps in the worst case; preprocessing and memory are at most
`W`; all up to `K`, `lgK` and the powers of `lg`. -/
structure ListRates (P : PrefixAlg) (K kB kQ kU kM : ℕ) (n : ℕ) (xs : List ℤ) (T : ℕ) (δ : ℝ) (space : Finset (Finset ℕ))
    (τ R : ℕ) (U Q W : ℝ) : Prop where
  /-- Against every adversary that sees only the answers, all of the first `T` answers are exact with probability at least
  `1 − δ`. Any query is allowed. -/
  correct : space.Nonempty ∧ ∀ adv : List ℕ → LOp,
    prob space (fun S => Wrong adv (tpiAns P τ R n xs) (loracle n xs) S T) ≤ δ
  /-- Preprocessing, for every sample. -/
  build : ∀ S ∈ space, ((tpiBuild P τ R n (S.sort (· ≤ ·)) xs).cost : ℝ) ≤
    K * W * lg n ^ kB * lgK n T δ
  /-- A query, for every sample, after any operations. -/
  query : ∀ S ∈ space, ∀ (h : List LOp) (l r : ℕ),
    ((tpiQuery P (tpiState P τ R n xs S h) l r).cost : ℝ) ≤ K * Q * lg n ^ kQ * lgK n T δ
  /-- All insertions and deletions among the first `t` operations together, for every `t ≤ T`, against every such adversary. -/
  total : ∀ adv : List ℕ → LOp, ∀ t ≤ T, average space (fun S => tpiTotal P τ R n xs adv S t) ≤
    K * (numUpd n xs adv t * U + t * (δ * Q)) * lg n ^ kU * lgK n T δ
  /-- The memory, for every sample, after any operations. -/
  space : ∀ S ∈ space, ∀ h : List LOp, (tpiMemory P τ R n xs S h : ℝ) ≤ K * W * lg n ^ kM * lgK n T δ

end RangeLIS.Gap
