import RangeLIS.GapRate
import RangeLIS.Headline.R6

/-!
# R6i, final theorem: exact range LIS of a list under insertions and deletions at arbitrary positions

**The problem.** A list of at most `n` integers. Operations: insert a value in front of the element with number `i` (or at the end); delete the
element with number `i`; ask for the LIS of the elements number `l, …, r`. Fixed in advance: the greatest length `n ≥ 1`, the number `T ≥ 1` of
operations, and the error `0 < δ ≤ 1`. An insertion into a list with `n` elements, and an operation at a position that does
not exist, have no effect (`applyOp`, `RangeLIS/GapDefs.lean`).

**The structure** (`TPI`, `RangeLIS/GapDefs.lean`): the elements lie in an array of `N ≤ 12 n` slots with gaps (`slotN n`). On this array works the
structure of theorem `R6` (at `a = 3/4`: `R4`), unchanged, with its numbers for `N` cells, `(5 L² + 1) T` operations and the error
`δ/N`. An insertion that finds no room spreads the elements of a part of the array evenly again; this is at most `5 L²` assignments for
one operation, amortised.

**What is proved** (`ListRates`, `RangeLIS/GapRateDefs.lean`), for `3/4 ≤ a ≤ 1`, with `L = ⌊log₂(n + 2)⌋ + 1` and `Λ = 1 + ln(nT/δ)`:
* against every adversary that sees the answers only, all of the first `T` answers are exact with probability at least `1 − δ`;
* steps and memory, each times `3·10¹² Λ` and a power of `L`:

|  | `3/4 ≤ a ≤ 1` | `a = 3/4` | power of `L` |
|---|---|---|---|
| insertions and deletions, amortised, average over the sample | `n^a` | `n^(3/4)` | `L⁷` |
| query, worst case | `n^(3 − 3a)` | `n^(3/4)` | `L²` |
| preprocessing, worst case | `n^(2 − a)` | `n^(5/4)` | `L⁴` |
| memory, worst case, up to a constant factor | `n^(2 − a)` | `n^(5/4)` | `L⁵` |

The first row, exactly, as in `R6`: for every `t ≤ T` and every such adversary, the insertions and deletions among the first `t` operations
together take, on average over the sample, at most `m n^a + t δ n^(3 − 3a)` steps (times these factors). Here `m` is their
number when all answers are exact (`numUpd`), and the second term is what the runs with a wrong answer can add.

**Nothing is assumed**, and every step is counted. The constant is large: the theorem is about growth, not about practical sizes.
**Not in the theorem:** drawing the sample; computing the cap and the period; a useful bound for one operation in
the worst case, which `R6` has for one assignment (a single insertion can move all elements); an adversary that is randomised or sees running times; bounds in the current length instead of `n`; the memory in cells, as in `R6`.
-/

namespace RangeLIS.Headline

open Gap PivotAlg TreePivot

theorem R6i (xs : List ℤ) {n : ℕ} (hx : xs.length ≤ n) (h1 : 1 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    ListRates (SqrtAlg.sqrtAlgB ⌈(slotN n : ℝ) ^ (2 - 2 * a)⌉₊) (3 * 10 ^ 12) 4 2 7 5 n xs T δ
      (pivotSpace (slotN n) ⌊(slotN n : ℝ) ^ a⌋₊ (lowT n T) (δ / slotN n))
      ⌊(slotN n : ℝ) ^ a⌋₊ ⌈(slotN n : ℝ) ^ (2 - 2 * a)⌉₊ ((n : ℝ) ^ a) ((n : ℝ) ^ (3 - 3 * a)) ((n : ℝ) ^ (2 - a)) := by
  have hN : 1 ≤ slotN n := Nat.mul_pos (by have := two_le_lg n; unfold slotS; omega) (by positivity)
  have hN' : (1 : ℝ) ≤ slotN n := by exact_mod_cast hN
  exact list_rates h1 hx hT hδ hδ1 ha ha1 (R6 (startArr n xs) (length_startArr hx) hN (Nat.mul_pos (Nat.succ_pos _) hT)
    (by positivity) ((div_le_self hδ.le hN').trans hδ1) ha ha1)

end RangeLIS.Headline
