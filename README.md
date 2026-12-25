# Exact range-LIS under updates: Lean proofs

Lean 4 proofs for the paper *Exact Range-LIS under Updates: Algorithms and Conditional Lower Bounds* by Joshua Andersson (2026). A link will be added here when the paper is online.

The problem: keep an array of integers under assignments `A[x] := y`, and answer queries for the exact length of a longest
strictly increasing subsequence (LIS) of `A[l..r]`. In Lean the LIS is defined by brute force over all subsequences
(`RangeLIS/Spec.lean`).

**This code was written by an AI, Anthropic's Claude, and it is not cleaned up.** Names and file structure follow the order in which
things were found. Many comments refer to notes, reviews, tests and scripts of the development that are not in this repository
(`AGENT_REVIEW…`, `HANDOFF…`, `PLAN.md`, `results/…`, `Smoke/…`), and some say "NEEDS REVIEW". The reviews they refer to were also done by AI
instances. What Lean checks does not depend on the comments. What Lean does *not* check is listed below.

## Theorems

Unless a longer name is given, names are in the namespace `RangeLIS.Headline`, one file each in `RangeLIS/Headline/`.

| Paper | Lean | Content |
|---|---|---|
| `thm:capped`, capped range-LIS | `TT` | deterministic: `min(τ, LIS(A[l..r]))`, assignments in amortised `Õ(τ + 1)` steps, queries in `O(log² n)` |
| `thm:upper`, range-LIS, with randomised adversaries, drawing and parameters | `RangeLIS.Sample.upper_real` (`RangeLIS/Sample/Upper.lean`) | the statement of the paper |
| `thm:upper` for a given sample and parameters | `R6` | randomised, `3/4 ≤ a ≤ 1`: assignments in amortised expected `Õ(n^a)`, queries in `Õ(n^(3−3a))` |
| `thm:upper` at `a = 3/4` | `R4` | both `Õ(n^(3/4))` |
| insertions and deletions, capped | `TTi` | `TT` for a list with insertions and deletions at any position |
| insertions and deletions | `R6i` | `R6` for such a list |
| `thm:lower` | `RangeLIS.Lower.Final.lower_reduction`, `lower` (`RangeLIS/LowerFinal/Main.lean`) | both inequalities, deterministic structures for values in `{1, …, 2N}`, from the OMv conjecture |
| `thm:lower-rand` | `RangeLIS.Lower.Final.lower_rand_reduction`, `lower_rand` (`RangeLIS/LowerFinal/RMain.lean`) | the same for randomised structures |
| earlier versions of these two | `RangeLIS.Lower.Small.lower_small_reduction`, `RangeLIS.Lower.Rand.LR1_reduction`, `LR2_reduction` | block sizes with real exponents, queries not restricted; `LR1`, `LR2`: arbitrary integers |
| earlier proof of `2a + b ≥ 1` | `L1`, `L1_reduction` | structures for arbitrary integers, another gadget |
| earlier proof of `a + 2b ≥ 1` | `L2`, `L2_reduction` | the same, a third gadget |

The theorems named `…_reduction` are unconditional: they turn a structure that is too fast into an OMv algorithm that is too fast. `lower`, `lower_rand`, `L1` and `L2`
are their contrapositives, with the OMv conjecture as a hypothesis (`OMvConj`, `ROMvConj`), not as an axiom.

Also here:

* `A`, `A_linear`, `A_nlogn`, `B`, `B_nlogn`: exact LIS of the whole array in `O(√n log^(5/2) n)` steps per update (`A…`: assignments, `B…`: insertions
  and deletions; the versions differ in memory and in worst case or amortised time).
* `RangeLIS.Lower.min_formula`, `min_toggle`, `min_ext`, `min_length_le` (`RangeLIS/Lower/MinB.lean`): the gadget of the lower-bound section of the paper. `L1` and
  `L2` use two other gadgets.

The comment at the top of each file says in words what is proved, with constants and powers of the logarithm. `Õ` above hides them. The constants are
large (300000 for `TT`, 6000000 for `R6`, 3·10¹² for `R6i`): the theorems are about growth, not about practical sizes.

## Build

Install [elan](https://github.com/leanprover/elan). Then:

```bash
lake exe cache get        # prebuilt Mathlib
lake build                # both libraries
lake env lean Axioms.lean # prints the axioms, the statements and the main definitions
```

Lean is `v4.35.0-rc3`, and Mathlib is pinned in `lake-manifest.json`. The build prints linter warnings. A build of the two libraries on 16 cores, with Mathlib already there, took about 5 minutes.

The axioms file must list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. There is no `sorry`, no `native_decide`
and no `axiom` declaration in the sources.

## What is not proved in Lean

A checked theorem is only as good as its statement and its definitions. These points have to be read, or are missing.

**Time** (`COST_MODEL.md`)

* A step is a unit of a cost model in Lean, not a machine instruction. That the count bounds the time on a word RAM up to a constant is an argument on
  paper. It needs values and counters that fit in `O(1)` words. Arithmetic on numbers is free.
* Lean does not check that the definitions charge for all their work. In `TT`, `R6`, `R4`, `upper_real`, `TTi` and `R6i`, the charges of a few functions (sorting, binary search,
  the static oracle, the products of kernels) are written by hand. `RangeLIS.Charges.TT_stepwise` and `R6_stepwise` (`RangeLIS/Charges/Final.lean`) are the same theorems
  for versions in which every call and every list cell pays one step, with 7 times the constants. `TTi_stepwise` does the same for `TTi`; for `R6i` it is done operation by operation only.
* Arrays are assumed to be used only in their current state. Freeing memory is not counted.

**Memory**

* Proved for `TT`, `R6`, `R4`, `upper_real`, `TTi`, `R6i`: a bound on the number of steps spent on what is stored. That a step creates at most a constant number of cells, and
  that a rebuilt part shares nothing with its old version, is not checked by Lean. The bound is for the memory between two operations, in cells and not
  in bits.

**The randomised structures** (`R6`, `R4`, `R6i`)

* In `R6`, `R4` and `R6i`, drawing the random sample is not counted, and neither is computing the parameters (cap, block length, period). `upper_real` counts both.
* Probability is a count over uniform samples. In `R6`, `R4` and `R6i` the adversary is a deterministic function of the answers it has seen; `upper_real` also covers randomised ones. Adversaries
  that see running times are not covered.
* The number of operations `T` and the error `δ` are fixed in advance.
* The bound for the assignments is an average over the sample, amortised, with a term for the runs that give a wrong answer.

**Insertions and deletions** (`TTi`, `R6i`)

* The bounds are in the greatest length `n`, fixed in advance, not in the current length. There is no useful worst-case bound for a single
  insertion or deletion.

**The lower bounds** (`lower`, `lower_rand`, and the earlier `lower_small`, `L1`, `L2`)

* Costs are declared. A structure (`RLStruct`) and an algorithm return their own costs, and there is no machine model. The constructions of the reduction also
  declare what their own work costs. The lists are in the headers of `RangeLIS/Lower/InferDefs.lean` (gadget), `RangeLIS/Lower/ChainDefs.lean` (blocks), `RangeLIS/LowerSmall/Defs.lean` (ranks),
  `RangeLIS/LowerRand/Defs.lean` and `RangeLIS/LowerFinal/RDefs.lean` (copies, votes, budgets). The restrictions listed in these headers are those of the earlier versions; for `lower` and `lower_rand` read
  `RangeLIS/LowerFinal/Defs.lean` and `RDefs.lean`. The charges are those of an implementation
  described there, not of the Lean code as written.
* `lower`, `lower_rand`, `lower_small`, `L1` and `L2` have a class `𝒜'` of OMv algorithms as a parameter. They assume that the OMv conjecture holds for this class, and that the class
  contains the algorithm built by the reduction (in `lower` and `lower_rand`: for all rational values of its parameters). The class that is meant is "algorithms whose declared costs are honest running times on a word RAM".
  It is not defined in Lean, and that it contains the built algorithm is not checked by Lean. For the class of all algorithms with declared costs the
  conjecture is false, and the theorems say nothing. **The theorems to read are `lower_reduction` and `lower_rand_reduction`.**
* In `lower` and `lower_rand` the exponents used by the constructed algorithm are rational and its block sizes are computable. The structure is used only on non-empty arrays
  with values in `{1, …, 2N}` and for queries `l ≤ r < N` (positions start at 0). The earlier versions have real exponents and also require answers to other queries; `L1`, `L2`, `LR1` and `LR2` need a structure for arbitrary integers.
* In `lower_rand` the random bits are a uniform element of a finite set that may depend on a given bound on the array length and the number of operations. A structure with no bound on the number of its random bits is not covered.
  The assumed cost bounds must hold with constants that do not depend on the given bound.
* Drawing the random bits, and computing the block sizes, the budgets and the number of copies, has no charge of its own in the reduction. The argument, not checked by Lean: a structure pays for the random bits it reads,
  and the parameters can be computed in polylogarithmic time by binary search.
* The upper-bound structures are not connected to `RLStruct` in Lean.

## Layout

```
RangeLIS/Headline/   final theorems, except upper_real (Sample/), the stepwise versions (Charges/) and lower, lower_rand (LowerFinal/)
RangeLIS/Spec.lean   the definition of LIS and of a query
RangeLIS/CostModel.lean   steps
RangeLIS/Lower*/     lower bounds; LowerFinal/ has the theorems of the paper
RangeLIS/            everything else for range LIS
DynLIS/              lemmas on LIS, persistent trees and the LIS of a whole array
Axioms.lean          prints axioms and statements
COST_MODEL.md        what a step and a memory cell are
```

Besides the files that the theorems above import, there are a few scripts with tests (`RangeLIS/Charges/Check.lean`, `Audit.lean`, `RangeLIS/Sample/Smoke.lean`, `SmokeUpper.lean`). Some of them belong to earlier versions of the algorithms and are used for single lemmas.

## Licence

Copyright 2026 Joshua Andersson. Released under the Apache License 2.0, see `LICENSE`.
