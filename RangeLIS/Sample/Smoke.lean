import RangeLIS.Sample.DrawDefs
import RangeLIS.Sample.ParamDefs

/-! Tests of the definitions before the proofs, with wrong variants that must be caught. -/

namespace RangeLIS.Sample.Smoke
open RangeLIS RangeLIS.Sample Steps

/-- All random inputs, as a list. -/
def allUs : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | m, j + 1 => (List.range m).flatMap fun u => (allUs (m - 1) j).map (u :: ·)

/-- How often each result occurs. -/
def hist (f : List ℕ → List ℕ) (us : List (List ℕ)) : List (List ℕ × ℕ) :=
  let r := us.map f
  r.dedup.map fun x => (x, r.count x)

def uniform (f : ℕ → ℕ → List ℕ → List ℕ) (s n : ℕ) : Bool :=
  let h := hist (f s n) (allUs n n)
  h.length == n.choose s && h.all fun x => x.1.length == s && x.2 * n.choose s == n.factorial

/-- Wrong: the last position is not moved. -/
def badLoop : ℕ → ℕ → List ℕ → Array ℕ → Array Bool → Array Bool
  | 0, _, _, _, M => M
  | _ + 1, _, [], _, M => M
  | k + 1, m, u :: us, A, M => badLoop k (m - 1) us A (M.setIfInBounds (A.getD u 0) true)
def bad (s n : ℕ) (us : List ℕ) : List ℕ :=
  (marked (badLoop s n us (Array.range n) (Array.replicate n false)) 0 n).val

#eval (List.range 7).all fun n => (List.range (n + 1)).all fun s => uniform (fun s n us => (drawSample s n us).val) s n
#eval hist (fun us => (drawSample 2 4 us).val) (allUs 4 4)
#eval ("mutant caught", uniform bad 2 4, hist (bad 2 4) (allUs 4 4))
#eval ("steps, n = 1000, s = 300", (drawSample 300 1000 (List.replicate 1000 0)).cost)

/-- `x ≤ n^(p/q) ≤ 4 x`, in whole numbers. -/
def within (x n p q : ℕ) : Bool := x ^ q ≤ n ^ p && n ^ p ≤ (4 * x) ^ q

def parOK (p q n : ℕ) : Bool :=
  let P := (paramsS p q 7 1 3 n).val
  within P.τ n p q && within P.b n (2 * q - 2 * p) q && 1 ≤ P.s && P.s ≤ n
#eval [(3, 4), (4, 5), (7, 8), (1, 1), (30, 37)].all fun (p, q) => (List.range 1500).all fun n => parOK p q (n + 1)
-- a factor 4 is needed: how often 3 would do, and 2 would not
#eval ((List.range 1500).filter fun n => let P := (paramsS 7 8 7 1 3 (n + 1)).val
  decide ((2 * P.τ) ^ 8 < (n + 1) ^ 7)).length
#eval [100, 1000, 10000, 1000000].map fun n => let P := paramsS 3 4 1000 1 100 n
  (n, P.val.τ, P.val.b, P.val.s, P.cost)

end RangeLIS.Sample.Smoke
