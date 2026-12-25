import RangeLIS.Sample.Upper

/-! Tests of the whole structure (preprocessing from numbers and random numbers, then operations) against a quadratic
dynamic program (itself compared with the brute force `rangeLis` on short arrays), a satisfiable instance of the hypotheses, a randomised adversary, and the axioms. -/

namespace RangeLIS.Sample.Smoke
open RangeLIS RangeLIS.Sample Steps Adaptive Headline

/-- A linear congruential generator. -/
def lcg (x : ℕ) : ℕ := (x * 1103515245 + 12345) % 2147483648
def rnd (seed : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => (seed / 65536 % (m + 1)) :: rnd (lcg seed) m

/-- Mostly increasing arrays, so that answers exceed the cap. -/
def arr (n seed : ℕ) : Arr := ((List.range n).zip (rnd seed n)).map fun (i, u) =>
  if u % 9 = 0 then none else some ((i : ℤ) + (u % 5 : ℕ))

def ops (n seed k : ℕ) : List AOp := ((List.range k).zip ((List.range k).map fun i => rnd (lcg (seed + 977 * i)) (n + 3))).map
  fun (i, us) =>
    let x := us.getD 0 0 % n; let y := us.getD 1 0 % n
    if i % 3 = 0 then .qry (min x y / 2) (max x y) else .upd x (if y % 7 = 0 then none else some ((x : ℤ) + (y % 9 : ℕ)))

/-- LIS of `A[l..r]`: for each cell the longest subsequence that ends there. -/
def dp (A : Arr) (l r : ℕ) : ℕ :=
  let best := (((A.drop l).take (r + 1 - l)).filterMap id).foldl (fun (L : List (ℤ × ℕ)) v =>
    (v, L.foldl (fun m p => if p.1 < v then max m (p.2 + 1) else m) 1) :: L) []
  best.foldl (fun m p => max m p.2) 0

#eval (List.range 40).all fun i => let A := arr 10 (i * 7919 + 3); (List.range 10).all fun r => dp A (i % 5) r == rangeLis A (i % 5) r

structure Count where
  queries : ℕ := 0
  long : ℕ := 0       -- answers above the cap: only the pivots can give them
  wrong : ℕ := 0
  capOnly : ℕ := 0    -- wrong if the pivots are ignored
  deriving Repr

def test (c : Cfg) (n seed k : ℕ) : Count × ℕ × ℕ × ℕ := Id.run do
  let a₀ := arr n seed
  let us := rnd (seed + 5) n
  let P := (c.params n).val
  let mut S := (rlBuild c us a₀).val
  let mut A := a₀
  let mut r : Count := {}
  for o in ops n seed k do
    match o with
    | .upd x v => S := (rlAssign S x v).val; A := A.set x v
    | .qry l q =>
      let v := dp A l q
      r := { r with queries := r.queries + 1 }
      if v > P.τ then r := { r with long := r.long + 1 }
      if (rlQuery S l q).val ≠ v then r := { r with wrong := r.wrong + 1 }
      if (TreeAlg.tcQuery S.st.cap l q).val ≠ v then r := { r with capOnly := r.capOnly + 1 }
  return (r, P.τ, P.b, P.s)

def cfg : Cfg := ⟨3, 4, 30, 1, 1⟩
theorem cfg_ok : cfg.OK := by constructor <;> decide

-- (counts, cap, block length, pivots): fewer pivots than positions, long answers, no wrong one
#eval (List.range 6).map fun i => test cfg 90 (i * 31 + 7) 30
#eval test ⟨7, 8, 30, 1, 2⟩ 128 5 30
#eval (List.range 5).map fun i => test ⟨3, 4, 12, 1, 1⟩ (i + 1) (i + 3) 12

/-- The theorem applies, with an adversary that tosses a coin. -/
noncomputable example (a₀ : Arr) (h : 1 ≤ a₀.length) (A B : List ℕ → AOp) (hA : ∀ s, Valid5 a₀ (A s)) (hB : ∀ s, Valid5 a₀ (B s)) :=
  (upper cfg cfg_ok a₀ h).random.correct (PMF.uniformOfFintype Bool) (fun i => if i then A else B)
    (fun i s => by cases i <;> simp [hA s, hB s])

#print axioms R6_random
#print axioms indep_apply
#print axioms mem_randoms
#print axioms drawSample_uniform
#print axioms drawSample_cost
#print axioms params_spec
#print axioms params_cost
#print axioms gen_time
#print axioms upper
#print axioms upper_real

end RangeLIS.Sample.Smoke
