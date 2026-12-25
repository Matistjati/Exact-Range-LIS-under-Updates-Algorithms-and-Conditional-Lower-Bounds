import Mathlib.Data.List.Sublists

/-!
# Trusted specification

The only definitions a reader must trust. Everything else in `DynLIS` is proved
equivalent to (or about) these. Brute force on purpose: nothing here is efficient.

Conventions (see REVIEW.md for the alternatives that were rejected):
* Values are unbounded integers. Strictness is `<`, so equal values never chain.
* Positions are **0-based** (`SOLUTION.md` is 1-based): `A[x] := y` there is
  `assign a (x - 1) y` here.
* An array is a list of `Option ℤ`; `none` is an *absent* position. It keeps block
  boundaries fixed by position and contributes no point.
* **Out-of-range updates are no-ops.** `assign a x y` with `x ≥ a.length` returns `a`
  unchanged (this is `List.set`'s behaviour). The algorithm model must do the same, so
  the end-to-end theorem needs no hypothesis on the positions in `ops`.
-/

namespace DynLIS

/-- Length of a longest strictly increasing subsequence (brute force over all
sublists). -/
def lis (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun s => decide (s.Pairwise (· < ·)))).map List.length).foldr max 0

/-- Prefix profile `g(v)`: LIS using only values `≤ v`. -/
def profile (l : List ℤ) (v : ℤ) : ℕ := lis (l.filter (· ≤ v))

/-- Window matrix `M(u, v)`: LIS using only values in the half-open window `(u, v]`.
It is `0` when `v ≤ u` (the window is empty). -/
def win (B : List ℤ) (u v : ℤ) : ℕ := lis (B.filter (fun x => u < x ∧ x ≤ v))

/-- Array with possibly absent positions. -/
abbrev Arr := List (Option ℤ)

/-- The values present in an array, in position order (absent positions dropped). -/
def vals (a : Arr) : List ℤ := a.filterMap id

/-- Point assignment `A[x] := y` (0-based; a no-op if `x` is out of range). -/
def assign (a : Arr) (x : ℕ) (y : ℤ) : Arr := a.set x (some y)

/-- Apply a sequence of point assignments, left to right. -/
def applyOps (a : Arr) (ops : List (ℕ × ℤ)) : Arr :=
  ops.foldl (fun a o => assign a o.1 o.2) a

end DynLIS
