# The cost model

What a "step" and "memory" mean in the theorems on running times. The definitions are in `RangeLIS/CostModel.lean`.

## The unit

A counted algorithm returns `Steps α`: a value and a number of steps. **One step pays for a constant number of
operations of constant time.**

| Costs steps | Free (a constant number per step) |
|---|---|
| every call of a recursive function: one (`tick`) | arithmetic, comparisons and tests on numbers and keys |
| every pass over a list: one per cell read, and one for the call (`lenL`, `mapL`, `filterL`, `appendL`, `takeL`, `dropL`, `replicateL`, `toArrayL`, `traverseL`) | pairs, options, matching, adding a cell to the front of a list |
| every array cell written: one (`writeA`) | reading one array cell or an array's size |
| a sort, a binary search, the static oracle, the index for products of kernels: what `msort`, `bsearch`, `sBuild`, `sQuery`, `sKernel`, `t12Pi`, `KP.pBuild` and `KP.pQuery` return (`ofPair`) | |

**The eight functions in the last row are older.** They return a pair `value × steps`, and their steps are charges written by
hand in the definitions (`RangeLIS/StaticDefs.lean`, `T12SODefs.lean`, `ProductIndexDefs.lean`, `UpdateDefs.lean`). The headers of these
files say what is charged. That the charges cover the work is by reading ("by reading" means in this file: argued, but not checked by Lean).

**What a step is not.** It is not a machine instruction. The step count bounds the time on a word RAM up to a
constant if every number fits in `O(1)` words, that is, if values and positions have `O(log n)` bits and the number
of assignments is polynomial in `n` (some stored numbers, such as the tags of a probe tree, change by one per assignment).
That translation is by reading. Two more things are by reading: an array that was written to must not be used again in its
old state (each structure has one current state), and memory management is free. `Steps.bind` and `bsearch` write
one call twice in their definitions; it is read as one call.

**Lean does not enforce the discipline.** `Steps` is an ordinary structure. A definition could do work without a `tick`, or
write a count by hand, and the theorems would still be accepted. The script `RangeLIS/Charges/Check.lean` searches the stepwise versions of the definitions for this. For the original versions a reader has to check the definitions: `RangeLIS/TreeAlgDefs.lean` (theorem `TT`),
`TreePivotDefs.lean` and `SqrtAlgDefs.lean` (`R6`, `R4`), `GapDefs.lean` (`TTi`, `R6i`), and the files they import.

## Memory

The model has no pointers. There are three measures.

**The steps spent on what is stored, since it was last built from an array** (`TT`, `TTi`, `R6`, `R4`, `R6i`, `A_linear`). By reading, this
bounds the memory up to a constant:

* one step creates at most a constant number of memory cells (a tree node, a list cell, a cell of a new array);
* what is built from an array shares nothing with older versions, and the cells of the old version are freed when it is replaced.

The bound is for the memory between two operations; during one, the cells it makes are added.

**Cells of a state** (`A`, `B`). A function of the state that counts every array entry, tree node and leaf, with trees that share nodes
counted in full (`SqState.cells`, `RangeLIS/SqrtAlgSpaceDefs.lean`). It is at least the number of cells reachable
from the state. By reading: a cell is `O(1)` words, and what cannot be reached is freed.

**The nodes that are created, since the last rebuild** (`A_nlogn`, `B_nlogn`; `RangeLIS/NlognDefs.lean`). For structures
whose versions share nodes, sharper than the steps. The parts that are not shared are counted exactly, as cells. For the trees with
shared nodes a second counter runs beside the steps: four nodes for every step of an operation that makes such trees, and
nothing is subtracted before the next rebuild. Dropping the counter gives back the original operations, with value and steps
(proved). That four are enough is proved for the result of one insertion or deletion in a tree. By reading: which operations make
such trees, and that a rebuild shares nothing with the old version, which is then freed.

## The form of a time theorem

* The bound is about the steps of the definitions themselves, with a stated constant.
* Correctness and cost are proved about the same function.
* Worst case unless the statement says otherwise. Amortised: the sum over any sequence of operations from the
  initial array. Expected: the average over the random sample, against every adversary that sees only the answers.

## The lower bounds are different

`lower`, `lower_rand`, `L1`, `L2`, `lower_small` and the theorems on randomised structures do not use `Steps`. They are about any structure of type `RLStruct` (`RangeLIS/Lower/InferDefs.lean`) or, if randomised, `RRLStruct` (`RangeLIS/LowerRand/Defs.lean`),
whose operations return their own cost as a number. The constructions add declared charges for their own work: `asmMin` and `chainQ` in `lower`, `asmRS` and `romvQ` in `lower_rand`,
`asmL1`/`asmL2` and `omvChain` in `L1`/`L2`. The headers of `InferDefs.lean`, `ChainDefs.lean`, `LowerSmall/Defs.lean` (ranks), `LowerRand/Defs.lean` and `LowerFinal/RDefs.lean` (copies and votes) list them. No link between the structures of the upper
bounds and `RLStruct` is stated in Lean.
