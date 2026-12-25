import RangeLIS.TradeoffSided
import DynLIS.Link

/-!
# The √N structure as a one-sided structure

`OneSided.Exact` is what the pivots of R2, R4 and R6 need: every prefix answer is exact. For the √N structure
it is a theorem of the library `DynLIS` (`results/sqrt-lis/verification/05-lean`), which this project requires by
path since 2026-12-22. Before that the two projects could not import each other, and the link was one
proposition with the same text in both (`ExactCore`, compared by a script).

* `exact_iff_core`: `OneSided.Exact` is `DynLIS.ExactCore`, by definition.
* `sqrtPrefix b R`: Lemma G's structure with blocks of `b` positions and rebuild period `R`.
* `sqrtPrefix_exact`: it is exact, for every `b ≥ 1` and every `R`.
-/

namespace RangeLIS

/-- `OneSided.Exact` is the proposition that `DynLIS` proves. -/
theorem exact_iff_core (O : OneSided) : O.Exact ↔ DynLIS.ExactCore O.St O.init O.upd O.ans :=
  Iff.rfl

/-- The √N structure (Lemma G, `DynLIS/SpaceRebuild.lean`) with blocks of `b` positions and rebuild period `R`, as a
prefix-LIS structure. **One part is not an algorithm:** the LIS of a block restricted to a range of values is taken
from the specification (`DynLIS.win`, brute force). The paper computes it with a structure quoted from Tiskin
(SOLUTION Theorem 12.2). `updateV` also returns a cost, in which one such value costs `cM` and building that
structure for a block costs `cPi`. The new state does not depend on them; the cost is dropped here, so both are
set to `0`. This does not say that these values are free. -/
def sqrtPrefix (b R : ℕ) : OneSided where
  St := DynLIS.VState
  init := fun a => DynLIS.initV a b R
  upd := fun v x y => (DynLIS.updateV 0 0 v x y).1
  ans := fun v r => (DynLIS.prefixV v (r + 1)).1

theorem sqrtPrefix_exact {b : ℕ} (hb : 1 ≤ b) (R : ℕ) : (sqrtPrefix b R).Exact :=
  (exact_iff_core _).2 (DynLIS.prefixV_exactCore 0 0 b R hb)

end RangeLIS
