import Mathlib.Data.List.Sublists
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot

/-!
# Trusted specification (Q0)

The only definitions a reader must trust, besides the statements listed in `PLAN.md` §2.
Brute force on purpose: nothing here is efficient.

Conventions:
* Values are unbounded integers. Strictness is `<`, so equal values never chain.
* Positions are **0-based**. `RESULT.md`'s `A[l..r]` (inclusive) is `rangeLis a l r`.
* An array is a list of `Option ℤ`; `none` is an *absent* slot (no point there).
* A *point* is `(position, value)`. A *piece* is a list of points; the statements that
  need it assume the positions strictly increase along the list.
* The key of a point `(i, v)` is `(v, -i)` in lexicographic order (`RESULT.md` §1).
  Window endpoints live in `WithBot Key`; `⊥` is the `-∞` of `t₀`.
-/

namespace RangeLIS

/-- Length of a longest strictly increasing subsequence (brute force over all sublists). -/
def lis (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun s => decide (s.Pairwise (· < ·)))).map List.length).foldr max 0

/-- Array with possibly absent slots. -/
abbrev Arr := List (Option ℤ)

/-- The values present in an array, in position order. -/
def vals (a : Arr) : List ℤ := a.filterMap id

/-- The slots at positions `[l, r)` (half-open). -/
def seg (a : Arr) (l r : ℕ) : Arr := (a.take r).drop l

/-- Range LIS of `A[l..r]`, both ends inclusive (`0` when `r < l`). -/
def rangeLis (a : Arr) (l r : ℕ) : ℕ := lis (vals (seg a l (r + 1)))

/-- The value at position `i` (`none` if absent or out of range). -/
def get (a : Arr) (i : ℕ) : Option ℤ := (a[i]?).join

/-- `c` (a list of positions) is a strictly increasing chain inside `A[l..r]`. -/
def IsChain (a : Arr) (l r : ℕ) (c : List ℕ) : Prop :=
  (∀ i ∈ c, l ≤ i ∧ i ≤ r ∧ (get a i).isSome) ∧
  c.Pairwise (fun i j => i < j ∧ ∀ x ∈ get a i, ∀ y ∈ get a j, x < y)

instance (a : Arr) (l r : ℕ) : DecidablePred (IsChain a l r) := fun _ => by
  unfold IsChain; infer_instance

/-- A point: `(position, value)`. -/
abbrev Pt := ℕ × ℤ

/-- The present points of `A[l..r]` (inclusive), in position order. -/
def pts (a : Arr) (l r : ℕ) : List Pt :=
  (List.range' l (r + 1 - l)).filterMap (fun i => (get a i).map (fun v => (i, v)))

/-- Keys are compared lexicographically. -/
abbrev Key := ℤ ×ₗ ℤ

/-- The key `(A[i], -i)` of the point `(i, A[i])`. -/
def key (p : Pt) : Key := toLex (p.2, -(p.1 : ℤ))

/-- Is the key of `p` in the half-open window `(a, b]`? -/
def inWin (a b : WithBot Key) (p : Pt) : Bool :=
  decide (a < (key p : WithBot Key) ∧ (key p : WithBot Key) ≤ b)

/-- `W_D(a, b]`: strict LIS of the values of the points of `D` whose keys lie in `(a, b]`,
taken in list order. -/
def winD (D : List Pt) (a b : WithBot Key) : ℕ := lis ((D.filter (inWin a b)).map Prod.snd)

/-- `C_D = min(W_D, τ)`. -/
def capWin (τ : ℕ) (D : List Pt) (a b : WithBot Key) : ℕ := min (winD D a b) τ

/-- Capped profile of the processed points `P` at key `b`: `min(τ, LIS of P with keys ≤ b)`. -/
def capProf (τ : ℕ) (P : List Pt) (b : WithBot Key) : ℕ := min (winD P ⊥ b) τ

end RangeLIS
