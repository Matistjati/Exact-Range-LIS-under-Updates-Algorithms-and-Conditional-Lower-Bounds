import RangeLIS.TreeAlgDefs
import RangeLIS.SqrtAlgTree
import RangeLIS.TTreePos
import RangeLIS.TTreeRealBasic

/-!
# The transposed kernel tree with stored points: what is proved about its parts

Proof-only vocabulary, used between the files `TreeAlgStore.lean` (one store), `TreeAlgNode.lean` (one node of a phase) and
`TreeAlgTree.lean` (the tree). Definitions of the algorithm: `TreeAlgDefs.lean`.
-/

namespace RangeLIS.TreeAlg

open Steps SqrtAlg DynLIS

/-- `⌊log₂(n + 2)⌋ + 1`, at least 2. -/
def lgn (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- The tree over the rows `lo, …, lo + len − 1` stores exactly the points `(s, φ s)` of its rows `s` with `s < φ s`. -/
def XOK (M : ℕ) (φ : ℕ → ℕ) : XT → ℕ → ℕ → Prop
  | .nil, lo, len => ∀ s, lo ≤ s → s < lo + len → φ s ≤ s
  | .leaf y, lo, len => len = 1 ∧ φ lo = y ∧ lo < y
  | .node ys l r, lo, len => 2 ≤ len ∧ Ordnode.Valid ys ∧
      (∀ z, z ∈ tset ys ↔ ∃ s, lo ≤ s ∧ s < lo + len ∧ s < φ s ∧ z = code M (φ s) s) ∧
      XOK M φ l lo (len / 2) ∧ XOK M φ r (lo + len / 2) (len - len / 2)

/-- `S` stores the kernel of the window matrix `C` on the grid `0, …, n`. -/
structure KerOf (n : ℕ) (C : ℕ → ℕ → ℕ) (S : KS) : Prop where
  pts : XOK (n + 2) (kPhi C n) S.pts 1 n
  sorted : S.unm.Pairwise (· < ·)
  unm : ∀ r, r ∈ S.unm ↔ 1 ≤ r ∧ r ≤ n ∧ C 0 (r - 1) < C 0 r

/-! ### Constants

Each belongs to the file named; other files must not unfold it. -/

/-- one window (`TreeAlgStore`) -/
def cWin : ℕ := 100
/-- one report of crossing rows, for each reported row and one more (`TreeAlgStore`) -/
def cCross : ℕ := 100
/-- one changed point (`TreeAlgStore`) -/
def cMove : ℕ := 100
/-- a kernel from the cells, for each cell and one more (`TreeAlgStore`) -/
def cStore : ℕ := 1000
/-- a node of a phase (`TreeAlgNode`) -/
def cNode : ℕ := 10000

end RangeLIS.TreeAlg
