import RangeLIS.Spec
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Window matrices on a key grid, and their kernels (definitions only)

Trusted surface for the kernel facts F2 and F4 and for Theorem Z on arrays.
Prose: `research/2026-11-10-delete-phase-product/PROOF.md` §1–§2 and
`research/2026-11-09-capped-linear-tau/REPORT.md` §2 (Theorem 1), with keys for positions.

**The grid.** A key universe `k₁ < … < k_N` is indexed `1..N`; index `0` is `−∞`. A window
`(a, b]` with `a ≤ b ≤ N` is the set of keys with index in `a+1..b`. A window matrix is a
function `C : ℕ → ℕ → ℕ`, read only at `a ≤ b ≤ N`. `KWin N C` lists what the proofs use of
`C_w = min(τ, H_w)` for a set `w` of elements whose keys lie in the universe (a key of the
universe may be absent from `w`): empty windows are 0, one more key changes a window by 0 or 1
on either side, and the Monge inequality (F1). `RangeLIS/KernelGrid.lean` shows that
`capWin` over a sorted key list satisfies it.

**Kernels.** `kLam C r` is PROOF.md's `λ(r)`: the least `a < r` with `C(a,r] = C(a,r−1] + 1`,
and `r` if there is none (then `r` is a column without a step: an absent key). `kLam C r = 0`
is "`λ(r) = −∞`", an unmatched column. `kPhi C N s` (`1 ≤ s ≤ N`) is the death `φ(s)`: the least
`b ≥ s`, `b ≤ N`, with `C(s−1,b] = C(s,b]`, and `N + 1` (`∞`) if there is none.
-/

namespace RangeLIS

/-- What the kernel proofs use of a window matrix on the grid `0..N`. -/
structure KWin (N : ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  /-- an empty window is 0 -/
  diag : ∀ a, a ≤ N → C a a = 0
  /-- one more key on the right adds 0 or 1 -/
  stepR : ∀ a b, a ≤ b → b < N → C a b ≤ C a (b + 1) ∧ C a (b + 1) ≤ C a b + 1
  /-- one more key on the left adds 0 or 1 -/
  stepL : ∀ a b, a < b → b ≤ N → C (a + 1) b ≤ C a b ∧ C a b ≤ C (a + 1) b + 1
  /-- F1: the Monge inequality, additively -/
  monge : ∀ a a' b b', a ≤ a' → a' ≤ b → b ≤ b' → b' ≤ N →
    C a b' + C a' b ≤ C a b + C a' b'

/-- `λ(r)`: the least `a < r` at which column `r` is a step of the window `(a, r]`; `r` if
there is none. -/
def kLam (C : ℕ → ℕ → ℕ) (r : ℕ) : ℕ :=
  Nat.find (⟨r, Or.inl rfl⟩ : ∃ a, a = r ∨ (a < r ∧ C a (r - 1) < C a r))

/-- `φ(s)`: the least `b` with `s ≤ b ≤ N` at which row `s` stops counting in `(s−1, b]`;
`N + 1` if there is none. -/
def kPhi (C : ℕ → ℕ → ℕ) (N s : ℕ) : ℕ :=
  Nat.find (⟨N + 1, Or.inl rfl⟩ : ∃ b, b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ C (s - 1) b ≤ C s b))

/-- The key-reversed matrix: `(a, b]` becomes `(N−b, N−a]`. Rows of `C` are columns of it. -/
def krev (N : ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun a b => C (N - b) (N - a)

/-! ### Theorem Z on the grid: the columns `r_j` and the thresholds `D_j` -/

/-- The columns `r > K` (up to `N`) of `C` with `λ(r) ≤ K`, increasing. They include the
unmatched columns (`kLam = 0`). -/
def zcols (C : ℕ → ℕ → ℕ) (N K : ℕ) : List ℕ :=
  ((Finset.Ioc K N).filter (fun r => kLam C r ≤ K)).sort (· ≤ ·)

/-- `r_j`: `r_0 = K` and `r_j` the `j`-th element of `zcols` (`1 ≤ j ≤ q`). -/
def zr (C : ℕ → ℕ → ℕ) (N K j : ℕ) : ℕ :=
  if j = 0 then K else (zcols C N K).getD (j - 1) 0

/-- `D` satisfies the recursion of PROOF.md §2 for the children `Cc` (left) and `Cu` (right)
at the cut `K`: `D j` is the least `b` with `r_j ≤ b ≤ N` and
`C_u(K,b] + #{1 ≤ i < j : D i ≤ b} < j + C_u(r_j, b]`, and `N + 1` if there is none. -/
def IsZoneD (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ (zcols Cc N K).length →
    zr Cc N K j ≤ D j ∧ D j ≤ N + 1 ∧
    (D j ≤ N →
      Cu K (D j) + ((Finset.Ico 1 j).filter (fun i => D i ≤ D j)).card < j + Cu (zr Cc N K j) (D j)) ∧
    (∀ b, zr Cc N K j ≤ b → b < D j → b ≤ N →
      ¬ Cu K b + ((Finset.Ico 1 j).filter (fun i => D i ≤ b)).card < j + Cu (zr Cc N K j) b)

/-! ### The grid of an actual point list -/

/-- The key at grid index `i` of the universe `ks`: `⊥` (`−∞`) at `0`, else `ks[i−1]`. -/
def kAt (ks : List Key) (i : ℕ) : WithBot Key :=
  if i = 0 then ⊥ else ((ks[i - 1]? : Option Key) : WithBot Key)

/-- The capped window matrix of the points `D` on the grid of the universe `ks`. -/
def gridC (τ : ℕ) (D : List Pt) (ks : List Key) (a b : ℕ) : ℕ :=
  capWin τ D (kAt ks a) (kAt ks b)

end RangeLIS
