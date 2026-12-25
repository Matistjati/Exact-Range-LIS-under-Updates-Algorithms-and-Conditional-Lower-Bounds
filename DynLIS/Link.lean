import DynLIS.PrefixQueryCorrect
import DynLIS.SpaceRebuildCorrect

/-!
# The link to the range-LIS library: one shared proposition

`results/range-lis/verification/lean` (library `RangeLIS`) uses the √N structure through the
interface hypothesis `RangeLIS.OneSided.Exact`. Since 2026-12-22 that project requires this one by path and
imports this file: `RangeLIS/Link.lean` proves `OneSided.Exact ↔ ExactCore` and from it `sqrtPrefix_exact`.
(Before, the link was this definition with identical text in both projects, compared by a script.)

Here: `ExactCore`, written with core and Mathlib names only, for the √N structure with explicitly stored tails
trees (Theorem P + Lemma P.0) and with Lemma G's versions, for every block size and for the √N block size.

**Trusted (added 2026-11-10, AGENT_REVIEW12):** `ExactCore` and the four statements.
-/

namespace DynLIS

/-- "An exact dynamic prefix-LIS structure", written with core and Mathlib names only:
after preprocessing `a₀` and any assignments `ops` (`none` = absent, out of range = no-op),
`ans · r` is the length of a longest strictly increasing subsequence of the present values at
positions `0 … r`. -/
def ExactCore (St : Type) (init : List (Option ℤ) → St) (upd : St → ℕ → Option ℤ → St)
    (ans : St → ℕ → ℕ) : Prop :=
  ∀ (a₀ : List (Option ℤ)) (ops : List (ℕ × Option ℤ)) (r : ℕ),
    ans (ops.foldl (fun s po => upd s po.1 po.2) (init a₀)) r =
      List.foldr max 0 (List.map List.length (List.filter (fun s => decide (List.Pairwise (· < ·) s))
        (List.sublists (List.filterMap id (List.drop 0 (List.take (r + 1)
          (ops.foldl (fun a po => List.set a po.1 po.2) a₀)))))))

/-- `runV`'s state is the fold of `updateV`. -/
theorem runV_fst (cM cPi : ℕ) (ops : List (ℕ × Option ℤ)) : ∀ v : VState,
    (runV cM cPi v ops).1 = ops.foldl (fun s po => (updateV cM cPi s po.1 po.2).1) v := by
  induction ops with
  | nil => intro v; rfl
  | cons o ops ih => intro v; exact ih _

/-- Theorem P + Lemma P.0 (explicit tails trees), any block size `b > 0`. -/
theorem prefixQ_exactCore (b : ℕ) (hb : 0 < b) :
    ExactCore RState (fun a => initO a b) updateO (fun s r => (prefixQ s (r + 1)).1) :=
  fun a ops r => prefixQ_oneSided a b hb ops r

/-- … with the √N block size chosen from the array length. -/
theorem prefixQ_exactCore_sqrt :
    ExactCore RState (fun a => initO a (Nat.sqrt a.length + 1)) updateO
      (fun s r => (prefixQ s (r + 1)).1) :=
  fun a ops r => prefixQ_oneSided a (Nat.sqrt a.length + 1) (Nat.succ_pos _) ops r

/-- Lemma G's structure (versions, no stored tails set, rebuilds), any block size `b > 0`, any
period `R`, any cost parameters. -/
theorem prefixV_exactCore (cM cPi b R : ℕ) (hb : 0 < b) :
    ExactCore VState (fun a => initV a b R) (fun v x y => (updateV cM cPi v x y).1)
      (fun v r => (prefixV v (r + 1)).1) := by
  intro a ops r
  rw [← runV_fst]
  exact prefixV_oneSided cM cPi a b R hb ops r

/-- … with `R = b = ⌊√N⌋ + 1`. -/
theorem prefixV_exactCore_sqrt (cM cPi : ℕ) :
    ExactCore VState (fun a => initV a (Nat.sqrt a.length + 1) (Nat.sqrt a.length + 1))
      (fun v x y => (updateV cM cPi v x y).1) (fun v r => (prefixV v (r + 1)).1) := by
  intro a ops r
  rw [← runV_fst]
  exact prefixV_oneSided cM cPi a (Nat.sqrt a.length + 1) (Nat.sqrt a.length + 1)
    (Nat.succ_pos _) ops r

end DynLIS
