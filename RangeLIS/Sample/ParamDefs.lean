import RangeLIS.CostModel

/-!
# Computing the cap, the block length and the number of pivots (definitions only)

For `a = p/q` and `δ = dn/dd`. All are found with additions, multiplications, divisions and tests on whole numbers. With
`k = ⌊log₂ n⌋`:
* the cap is `2^⌊a k⌋`, between `n^a / 4` and `n^a`;
* the block length is `2^⌊(2 − 2a) k⌋`, between `n^(2 − 2a) / 4` and `n^(2 − 2a)`;
* the number of pivots is `min(n, ⌊n e / (τ + 1)⌋ + 1)`, where `e` is the number of binary digits of `⌊n T / δ⌋ + 1`, so `ln(nT/δ) ≤ e`.
The numbers that occur are at most `n T dd + 1`, `2 q ⌊log₂ n⌋` and `n e`.
-/

namespace RangeLIS.Sample

open Steps

/-- The number of binary digits of `n` (`0` for `n = 0`), by halving. -/
def bitsS (n : ℕ) : Steps ℕ := do
  tick
  if n = 0 then return 0
  else
    let r ← bitsS (n / 2)
    return r + 1
termination_by n
decreasing_by omega

/-- `2 ^ k`, by doubling. -/
def pow2S : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | k + 1 => do
    tick
    let r ← pow2S k
    return 2 * r

/-- The cap, the block length (also the period), the number of pivots. -/
structure Params where
  τ : ℕ
  b : ℕ
  s : ℕ

def paramsS (p q T dn dd n : ℕ) : Steps Params := do
  tick
  let k ← bitsS n
  let τ ← pow2S (p * (k - 1) / q)
  let b ← pow2S ((2 * q - 2 * p) * (k - 1) / q)
  let e ← bitsS (n * T * dd / dn + 1)
  return ⟨τ, b, min n (n * e / (τ + 1) + 1)⟩

end RangeLIS.Sample
