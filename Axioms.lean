import RangeLIS

/-!
Prints the final theorems, the main definitions in their statements, and the axioms they use.
Run after `lake build`:  `lake env lean Axioms.lean`

Every `#print axioms` should list only `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean.
`sorryAx` would mean an unfinished proof, `Lean.ofReduceBool` or `Lean.trustCompiler` a proof by compiled code.
-/

/-! ### Axioms -/

#print axioms RangeLIS.Headline.TT
#print axioms RangeLIS.Headline.R6
#print axioms RangeLIS.Sample.upper
#print axioms RangeLIS.Sample.upper_real
#print axioms RangeLIS.Sample.drawSample_uniform
#print axioms RangeLIS.Headline.R4
#print axioms RangeLIS.Headline.TTi
#print axioms RangeLIS.Headline.R6i
#print axioms RangeLIS.Headline.L1_reduction
#print axioms RangeLIS.Headline.L2_reduction
#print axioms RangeLIS.Headline.L1
#print axioms RangeLIS.Headline.L2
#print axioms RangeLIS.Headline.A
#print axioms RangeLIS.Headline.A_linear
#print axioms RangeLIS.Headline.A_nlogn
#print axioms RangeLIS.Headline.B
#print axioms RangeLIS.Headline.B_nlogn
#print axioms RangeLIS.Lower.Small.lower_small_reduction
#print axioms RangeLIS.Lower.Small.lower_small
#print axioms RangeLIS.Charges.TT_stepwise
#print axioms RangeLIS.Charges.R6_stepwise
#print axioms RangeLIS.Charges.TTi_stepwise
#print axioms RangeLIS.Charges.R6i_stepwise
#print axioms RangeLIS.Lower.Rand.LR1_reduction
#print axioms RangeLIS.Lower.Rand.LR2_reduction
#print axioms RangeLIS.Lower.Rand.LR1
#print axioms RangeLIS.Lower.Rand.LR2
#print axioms RangeLIS.Lower.Final.lower_reduction
#print axioms RangeLIS.Lower.Final.lower
#print axioms RangeLIS.Lower.Final.lower_rand_reduction
#print axioms RangeLIS.Lower.Final.lower_rand
#print axioms RangeLIS.Lower.min_formula
#print axioms RangeLIS.Lower.min_toggle
#print axioms RangeLIS.Lower.min_ext
#print axioms RangeLIS.Lower.min_length_le

/-! ### Statements -/

#check RangeLIS.Headline.TT
#check RangeLIS.Headline.R6
#check RangeLIS.Sample.upper
#check RangeLIS.Sample.upper_real
#check RangeLIS.Sample.drawSample_uniform
#check RangeLIS.Headline.R4
#check RangeLIS.Headline.TTi
#check RangeLIS.Headline.R6i
#check RangeLIS.Headline.L1_reduction
#check RangeLIS.Headline.L2_reduction
#check RangeLIS.Headline.L1
#check RangeLIS.Headline.L2
#check RangeLIS.Headline.A
#check RangeLIS.Headline.A_linear
#check RangeLIS.Headline.A_nlogn
#check RangeLIS.Headline.B
#check RangeLIS.Headline.B_nlogn
#check RangeLIS.Lower.Small.lower_small_reduction
#check RangeLIS.Lower.Small.lower_small
#check RangeLIS.Charges.TT_stepwise
#check RangeLIS.Charges.R6_stepwise
#check RangeLIS.Charges.TTi_stepwise
#check RangeLIS.Charges.R6i_stepwise
#check RangeLIS.Lower.Rand.LR1_reduction
#check RangeLIS.Lower.Rand.LR2_reduction
#check RangeLIS.Lower.Rand.LR1
#check RangeLIS.Lower.Rand.LR2
#check RangeLIS.Lower.Final.lower_reduction
#check RangeLIS.Lower.Final.lower
#check RangeLIS.Lower.Final.lower_rand_reduction
#check RangeLIS.Lower.Final.lower_rand
#check RangeLIS.Lower.min_formula
#check RangeLIS.Lower.min_toggle
#check RangeLIS.Lower.min_ext
#check RangeLIS.Lower.min_length_le

/-! ### Definitions the statements use (not all of them: the algorithms are in the files named in the README) -/

#print RangeLIS.lis
#print RangeLIS.rangeLis
#print RangeLIS.Headline.prob
#print RangeLIS.Headline.MonteCarlo
#print RangeLIS.TreePivot.TreeRates
#print RangeLIS.Gap.ListRates
#print RangeLIS.Sample.AgainstRandom
#print RangeLIS.Sample.Upper
#print RangeLIS.Sample.rlBuild
#print RangeLIS.Lower.Infer.RLStruct
#print RangeLIS.Lower.Infer.RLStruct.Correct
#print RangeLIS.Lower.Infer.RLStruct.PreBound
#print RangeLIS.Lower.Infer.RLStruct.AmortBound
#print RangeLIS.Lower.Infer.RLStruct.CorrectSmall
#print RangeLIS.Lower.Infer.RLStruct.PreBoundSmall
#print RangeLIS.Lower.Infer.RLStruct.AmortBoundSmall
#print RangeLIS.Lower.Infer.OMvAlg
#print RangeLIS.Lower.Infer.OMvCorrect
#print RangeLIS.Lower.Infer.OMvFast
#print RangeLIS.Lower.Infer.OMvConj
#print RangeLIS.Lower.Small.SmallVal
#print RangeLIS.Lower.Small.SmallArr
#print RangeLIS.Lower.Small.SmallOps
#print RangeLIS.Lower.Final.QueryIn
#print RangeLIS.Lower.Final.FinOps
#print RangeLIS.Lower.Infer.RLStruct.CorrectF
#print RangeLIS.Lower.Infer.RLStruct.PreBoundF
#print RangeLIS.Lower.Infer.RLStruct.AmortBoundF
#print RangeLIS.Lower.Final.chainQ
#print RangeLIS.Lower.Small.asmMin
#print RangeLIS.Lower.Rand.pr
#print RangeLIS.Lower.Rand.ex
#print RangeLIS.Lower.Rand.RRLStruct
#print RangeLIS.Lower.Rand.RRLStruct.RCorrectF
#print RangeLIS.Lower.Rand.RRLStruct.RPreBoundF
#print RangeLIS.Lower.Rand.RRLStruct.RAmortBoundF
#print RangeLIS.Lower.Rand.ROMvAlg
#print RangeLIS.Lower.Rand.ROMvCorrect
#print RangeLIS.Lower.Rand.ROMvFast
#print RangeLIS.Lower.Rand.ROMvConj
#print RangeLIS.Lower.Final.romvQ
