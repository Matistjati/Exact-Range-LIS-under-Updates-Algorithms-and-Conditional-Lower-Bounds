import RangeLIS.CostModel
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

/-!
# Drawing the sample, in the shared cost model (definitions only)

`drawSample s n us` returns `s` of the positions `0, …, n − 1`, in increasing order. It is a partial Fisher–Yates shuffle: an array holds the
positions that are left, `m` of them; the next random number `u < m` says which one is taken, and the last one moves to its place. The
taken positions are marked, and one pass over the marks lists them in order.

**The random numbers** `us` are the input: independent, the `i`-th uniform among `0, …, n − i − 1` (`randoms n`, `mem_randoms`). There are `n`
of them, so that the space does not depend on `s`; only the first `s` are read, one step each.
-/

namespace RangeLIS.Sample

open Steps Finset

/-- `i, i + 1, …` (`cnt` numbers). -/
def iotaS : ℕ → ℕ → Steps (List ℕ)
  | _, 0 => do tick; return []
  | i, cnt + 1 => do
    tick
    let r ← iotaS (i + 1) cnt
    return i :: r

/-- `k` draws from the first `m` cells of `A`; a drawn number `x` is marked in `M`. -/
def drawLoop : ℕ → ℕ → List ℕ → Array ℕ → Array Bool → Steps (Array Bool)
  | 0, _, _, _, M => do tick; return M
  | _ + 1, _, [], _, M => do tick; return M
  | k + 1, m, u :: us, A, M => do
    tick
    let M' ← writeA M (A.getD u 0) true
    let A' ← writeA A u (A.getD (m - 1) 0)
    drawLoop k (m - 1) us A' M'

/-- The marked numbers among `i, i + 1, …` (`cnt` numbers). -/
def marked (M : Array Bool) : ℕ → ℕ → Steps (List ℕ)
  | _, 0 => do tick; return []
  | i, cnt + 1 => do
    tick
    let r ← marked M (i + 1) cnt
    return if M.getD i false then i :: r else r

/-- `s` of the positions `0, …, n − 1`, in increasing order. -/
def drawSample (s n : ℕ) (us : List ℕ) : Steps (List ℕ) := do
  tick
  let l ← iotaS 0 n
  let A ← toArrayL l
  let f ← replicateL n false
  let M ← toArrayL f
  let M' ← drawLoop s n us A M
  marked M' 0 n

/-- The lists of `j` numbers, the first below `m`, the second below `m − 1`, and so on. -/
def draws : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | m, j + 1 => (range m ×ˢ draws (m - 1) j).image fun p => p.1 :: p.2

/-- The random input: all lists of `n` numbers with the `i`-th below `n − i` (from `i = 0`). -/
def randoms (n : ℕ) : Finset (List ℕ) := draws n n

end RangeLIS.Sample
