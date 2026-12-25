import RangeLIS.GapTT

/-!
# TTi, final theorem: capped range LIS of a list under insertions and deletions at arbitrary positions (deterministic)

**The problem.** A list of at most `n` integers. Operations: insert a value in front of the element with number `i` (or at the end); delete the
element with number `i`; ask for `min(LIS, τ)` of the elements number `l, …, r`. The greatest length `n` and the cap `τ` are
fixed in advance. An insertion into a list with `n` elements, and an operation at a position that does not exist, have no effect (`applyOp`).

**The structure** (`RangeLIS/GapDefs.lean`): the elements lie in an array of `O(n)` slots with gaps, and on this array works the structure of
theorem `TT`, unchanged. An insertion that finds no room spreads the elements of a part of the array evenly again; this is `O(log² n)`
assignments to the array for one operation, amortised. A deletion changes `O(log n)` slots.

**What is proved**, for every list `xs` of at most `n` elements, every cap, and after any operations `ops`, with `L = ⌊log₂(n + 2)⌋ + 1`:
1. every query is exact, for all `l` and `r` (`0` if there is no such element), and takes at most `1000 L²` steps;
2. preprocessing takes at most `10⁹ (n + 1) L⁴` steps;
3. all operations `ops` together take at most `10⁹ (τ + 1) L⁷` steps each;
4. the memory is at most `10⁹ (n + 1) L⁵`, up to a constant factor (`ttiMemory`, as in `TT`).

**Nothing is assumed**, and every step is counted. **Not in the theorem:** a useful bound for one
operation in the worst case, which `TT` has for one assignment (a single insertion can move all elements); bounds in the current length instead of
`n`; the size of the numbers in a cell; the memory during an operation (4 is the memory between two operations).
-/

namespace RangeLIS.Headline

open Gap SqrtIndel PivotAlg

theorem TTi (τ : ℕ) {n : ℕ} (xs : List ℤ) (hx : xs.length ≤ n) (ops : List Op) :
    (∀ l r, (ttiQuery (ttiRun τ (ttiStart τ n xs).val ops) l r).val = min (listLis (applyOps n xs ops) l r) τ ∧
      (ttiQuery (ttiRun τ (ttiStart τ n xs).val ops) l r).cost ≤ 1000 * lg n ^ 2) ∧
    (ttiStart τ n xs).cost ≤ 10 ^ 9 * (n + 1) * lg n ^ 4 ∧
    ttiTotal τ (ttiStart τ n xs).val ops ≤ ops.length * (10 ^ 9 * (τ + 1) * lg n ^ 7) ∧
    ttiMemory τ n xs ops ≤ 10 ^ 9 * (n + 1) * lg n ^ 5 :=
  ⟨tti_exact τ hx ops, tti_build τ hx, tti_total τ hx ops, tti_memory τ hx ops⟩

end RangeLIS.Headline
