import RangeLIS.StaticDefs

/-!
# sqrt-lis's quoted Theorem 12.2 from the static oracle SO (definitions only)

Trusted surface for the statements of `RangeLIS/T12SO.lean` (registry lemma
`lemma-t12-seaweed-via-so`). Added 2026-11-22 (agent `t12so`).

**What is stated.** `results/sqrt-lis/solution/SOLUTION.md` §12 quotes Tiskin for

> *Theorem 12.2.* For a permutation `π` of length `β` one can compute, in `O(β log² β)` time,
> the density multiset `Π_rank` of Lemma 4.4 for `π`, with
> `(j−i) − LIS(π[i+1..j]) = #{(p,q) ∈ Π_rank : p ≥ i+1, q ≤ j}` for `0 ≤ i ≤ j ≤ β`.

Here `Π_rank` is extracted from SO's counted kernel computation `sKernel` (`StaticDefs.lean`):
the kernel row view lists `(s, some φ(s))` or `(s, none)` for each present cell, `s` = position
+ 1; `t12Pi` keeps the pairs `(s, φ(s))` with a finite partner.

**Index conventions.** SOLUTION.md is 1-based: `π = π(1) … π(β)`, `π[i+1..j]` = the entries
`i+1 .. j`. A list here is 0-based, so `π[i+1..j]` is `(π.take j).drop i` (0-based entries
`i .. j−1`), the same as the spec's `seg a i j`. The label `s = position + 1` makes the pair
coordinates 1-based, exactly as in SOLUTION.md: `p ∈ 1..β`, and the window `(i, j]` of indices.
No shift is applied anywhere between SO's kernel and the statement.

**Arrays.** The general statements are for every SO array (`Arr`: integers, duplicates, absent
cells); `j − i` is then replaced by the number of present cells in the window. A permutation
`π : List ℕ` of `0..β−1` enters as `permArr π` (every cell present, values cast to `ℤ`).
Distinctness of the values is not used by any proof; the permutation statements carry it as an
unused hypothesis only to match Theorem 12.2's wording.

**The unit of cost** is SO's (`StaticDefs.lean` header). `t12Pi` charges `sKernel`'s own count,
plus one step per cell of the row view read by its one `filterMap` pass, plus `1` for its own
`O(1)` work. The kernel's col view is computed by `sKernel` (and paid there) but not read.
-/

namespace RangeLIS

/-- **`Π_rank` from SO.** The finite pairs `(s, φ(s))` of the kernel row view of `a`, in
increasing `s`, with the steps: `sKernel`'s count plus one pass over the row view. -/
def t12Pi (a : Arr) : List (ℕ × ℕ) × ℕ :=
  let k := sKernel a
  (k.1.1.filterMap (fun e => e.2.map (fun q => (e.1, q))), k.2 + k.1.1.length + 1)

/-- `#{(p, q) ∈ P : p ≥ i+1 ∧ q ≤ j}` (multiset count: a list with repetitions). -/
def domCnt (P : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  (P.filter (fun pq => decide (i + 1 ≤ pq.1) && decide (pq.2 ≤ j))).length

/-- The array of a sequence of naturals (a permutation of `0..β−1` in the statements): every
cell present, values cast to `ℤ`. -/
def permArr (π : List ℕ) : Arr := π.map (fun v : ℕ => some (v : ℤ))

/-- `π[i+1..j]` in SOLUTION.md's 1-based notation, as integers: 0-based entries `i .. j−1`. -/
def sub (π : List ℕ) (i j : ℕ) : List ℤ := ((π.take j).drop i).map (fun v : ℕ => (v : ℤ))

end RangeLIS
