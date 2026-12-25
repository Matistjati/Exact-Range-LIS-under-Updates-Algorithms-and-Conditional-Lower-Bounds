import RangeLIS.EndToEnd
import RangeLIS.Steps

/-!
# R2, R2a, R2b: correctness with an exact one-sided structure at the pivots

Registry ids `range-lis:R2`, `range-lis:R2a`, `range-lis:R2b`. Prose:
`solution/sqrt_prefix/PREFIX.md` §4 (Conditional Theorem R′: "the design of RESULT §4 with
the √N structure at the pivots"), `solution/IMPROVEMENT_2.md` §1 (Conditional Theorem R″,
the time/space curve) and §2 (the update/query trade-off), on top of `solution/RESULT.md`
§1–§2 (capped fold) and §4 (sampled pivots).

**How the √N structure enters.** The one-sided structure is an interface, `OneSided`, with the hypothesis
`OneSided.Exact`: after any sequence of assignments, values or *absent*, from any initial array
with absent slots, the prefix answer through `r` is the prefix LIS. For the √N structure this
is a theorem, `sqrtPrefix_exact` in `RangeLIS/Link.lean`, from the library `DynLIS` (Theorem P + Lemma P.0 with
Lemma G's versions). Nothing here depends on the block size, the rebuild period or the
representation of the tails sets: those are inside the interface, which is why one theorem
covers every setting of the trade-off parameters (`r2a_correct`, `r2b_correct`).

Unlike R1's `end_to_end` there are no residues, no copies and no edit budget: the one-sided
structure is deterministic and exact, the only premise left is RESULT §4's
"`LIS ≤ τ` or the sample meets a maximum chain".

Statement-level definitions (trusted surface, added 2026-11-09, NEEDS REVIEW): `OneSided`,
`OneSided.run`, `OneSided.Exact`, `OneSided.brute`, `pivotEst`.

Not covered (as for R1): probability and adaptivity; every running time and space bound (the
exponent arithmetic of the balance is `TradeoffExp.lean`, the costs it starts from are not
derived); the evaluation algorithms of §1; the rebuild schedule.
-/

namespace RangeLIS

/-- A dynamic prefix-LIS structure as a black box: a state type, preprocessing from an array
(absent slots allowed), an assignment `A[p] := o` (`o = none` is *absent*), and the prefix
query through position `r` (inclusive, 0-based). -/
structure OneSided where
  St : Type
  init : Arr → St
  upd : St → ℕ → Option ℤ → St
  ans : St → ℕ → ℕ

/-- The state after preprocessing `a₀` and applying `ops` in order. -/
def OneSided.run (O : OneSided) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : O.St :=
  ops.foldl (fun s po => O.upd s po.1 po.2) (O.init a₀)

/-- **The interface hypothesis** (Theorem P + Lemma P.0 for the √N structure): every prefix
answer is exact, in every state reached by assignments from any initial array. -/
def OneSided.Exact (O : OneSided) : Prop :=
  ∀ (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (r : ℕ),
    O.ans (O.run a₀ ops) r = rangeLis (opsApply a₀ ops) 0 r

/-- The brute-force instance (the state is the array): the interface is satisfiable. -/
def OneSided.brute : OneSided where
  St := Arr
  init := fun a => a
  upd := fun a p o => a.set p o
  ans := fun a r => rangeLis a 0 r

theorem OneSided.brute_exact : OneSided.brute.Exact := fun _ _ _ => rfl

/-- The pivot estimate `P_z(l) + 1 + R_z(r)` of RESULT §4 as the structure computes it: the
left instance of `z` is the reverse-negated mask (a suffix query is a prefix query there,
Corollary S), the right instance is the mask; both were built from `base` when the pivot value
was `pv base z` and have since received the translated assignments `ops`. -/
def pivotEst (O : OneSided) (base : Arr) (ops : List (ℕ × Option ℤ)) (l r z : ℕ) : ℕ :=
  O.ans (O.run (revNeg (maskL base z (pv base z))) (opsL base.length z (pv base z) ops))
      (base.length - 1 - l) + 1 +
    O.ans (O.run (maskR base z (pv base z)) (ops.map (maskOpR z (pv base z)))) r

/-- The right-instance answer is `R_z(r)` of the current array (the pivot value is still the
one the instance was built for). -/
theorem rightAns_eq (O : OneSided) (hO : O.Exact) (base : Arr) (ops : List (ℕ × Option ℤ))
    (r z : ℕ) (v : ℤ) :
    O.ans (O.run (maskR base z v) (ops.map (maskOpR z v))) r =
      rightLis (opsApply base ops) v z r := by
  rw [hO, ← maskR_opsApply, ← rightLis_eq_mask]

/-- The left-instance answer is `P_z(l)` of the current array. -/
theorem leftAns_eq (O : OneSided) (hO : O.Exact) (base : Arr) (ops : List (ℕ × Option ℤ))
    (l z : ℕ) (v : ℤ) (hl : l < base.length) :
    O.ans (O.run (revNeg (maskL base z v)) (opsL base.length z v ops)) (base.length - 1 - l) =
      leftLis (opsApply base ops) v l z := by
  have e : opsApply (revNeg (maskL base z v)) (opsL base.length z v ops) =
      revNeg (maskL (opsApply base ops) z v) := by
    rw [maskL_opsApply, revNeg_opsApply, (length_masks base z v).2.1]
    rfl
  rw [hO, e, leftLis_eq_revNeg _ v l z (by rw [length_opsApply]; exact hl), length_opsApply]

/-- The two instance answers of a pivot are the one-sided quantities of the current array
(for a pivot whose value is still the one its instances were built for). -/
theorem pivotEst_eq (O : OneSided) (hO : O.Exact) (base : Arr) (ops : List (ℕ × Option ℤ))
    (l r z : ℕ) (v : ℤ) (hl : l < base.length) (hv : pv base z = v) :
    pivotEst O base ops l r z =
      leftLis (opsApply base ops) v l z + 1 + rightLis (opsApply base ops) v z r := by
  subst hv
  unfold pivotEst
  rw [leftAns_eq O hO base ops l z _ hl, rightAns_eq O hO]

/-- A pivot no assignment touched keeps the value its instances were built for. -/
theorem pv_of_avoid (base : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ)
    (havoid : ∀ po ∈ ops, po.1 ≠ z) (v : ℤ) (hv : get (opsApply base ops) z = some v) :
    pv base z = v := by
  rw [get_opsApply_avoid z ops base havoid] at hv
  simp [pv, hv]

/-- **R2 with pivot rebuilds** (RESULT §4: "when `x` itself is sampled … both structures for
pivot `x` must be rebuilt"; with Lemma G the rebuild is the Õ(n) of the registry's "one update
can cost Õ(n)"). Each pivot has its own base array and its own assignments since its last
rebuild; `hcur` says they give the current array. -/
theorem r2_end_to_end_rebuild (O : OneSided) (hO : O.Exact) (cur : Arr) (base : ℕ → Arr)
    (opz : ℕ → List (ℕ × Option ℤ)) (τ l r : ℕ) (S : Finset ℕ) (hl : l < cur.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = cur)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (h : rangeLis cur l r ≤ τ ∨ ∃ c, IsChain cur l r c ∧
      c.length = rangeLis cur l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (min (rangeLis cur l r) τ) S cur l r
      (fun z => pivotEst O (base z) (opz z) l r z) = rangeLis cur l r := by
  have hlb : ∀ z ∈ S, l < (base z).length := fun z hz => by
    have := congrArg List.length (hcur z hz)
    rw [length_opsApply] at this
    omega
  exact combine_exact τ cur l r S
    (fun z => O.ans (O.run (revNeg (maskL (base z) z (pv (base z) z)))
      (opsL (base z).length z (pv (base z) z) (opz z))) ((base z).length - 1 - l))
    (fun z => O.ans (O.run (maskR (base z) z (pv (base z) z))
      ((opz z).map (maskOpR z (pv (base z) z)))) r)
    (fun z hz v _ _ hv => by
      have hpv := pv_of_avoid (base z) (opz z) z (havoid z hz) v (by rw [hcur z hz]; exact hv)
      rw [leftAns_eq O hO (base z) (opz z) l z _ (hlb z hz), hcur z hz, hpv])
    (fun z hz v _ _ hv => by
      have hpv := pv_of_avoid (base z) (opz z) z (havoid z hz) v (by rw [hcur z hz]; exact hv)
      rw [rightAns_eq O hO, hcur z hz, hpv]) h

/-- **R2, end to end** (PREFIX.md §4, Theorem R′/R″: RESULT §4's design with an exact
one-sided structure at the pivots). For sampled pivots that no assignment touched, under
RESULT's premise (`LIS ≤ τ` or `S` meets a maximum chain), the combiner fed the capped answer
and the pivot estimates returns the exact range LIS of the current array. -/
theorem r2_end_to_end (O : OneSided) (hO : O.Exact) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (τ l r : ℕ) (S : Finset ℕ) (hl : l < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (min (rangeLis (opsApply a₀ ops) l r) τ) S (opsApply a₀ ops) l r
      (pivotEst O a₀ ops l r) = rangeLis (opsApply a₀ ops) l r :=
  r2_end_to_end_rebuild O hO (opsApply a₀ ops) (fun _ => a₀) (fun _ => ops) τ l r S
    (by rw [length_opsApply]; exact hl) (fun _ _ => rfl) havoid h

/-- **R2, soundness.** Whatever the sample and the cap, the answer never exceeds the range
LIS (pivots no assignment touched since their instances were built). -/
theorem r2_le (O : OneSided) (hO : O.Exact) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (τ l r : ℕ) (S : Finset ℕ) (hl : l < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z) :
    combine (min (rangeLis (opsApply a₀ ops) l r) τ) S (opsApply a₀ ops) l r
      (pivotEst O a₀ ops l r) ≤ rangeLis (opsApply a₀ ops) l r :=
  combine_le _ (opsApply a₀ ops) l r S
    (fun z => O.ans (O.run (revNeg (maskL a₀ z (pv a₀ z)))
      (opsL a₀.length z (pv a₀ z) ops)) (a₀.length - 1 - l))
    (fun z => O.ans (O.run (maskR a₀ z (pv a₀ z)) (ops.map (maskOpR z (pv a₀ z)))) r)
    (fun z hz v _ _ hv => by
      rw [leftAns_eq O hO a₀ ops l z _ hl, pv_of_avoid a₀ ops z (havoid z hz) v hv])
    (fun z hz v _ _ hv => by
      rw [rightAns_eq O hO, pv_of_avoid a₀ ops z (havoid z hz) v hv])
    (min_le_left _ _)

/-- **R2a, correctness for every `τ` and every block partition** (IMPROVEMENT_2.md §1: the
curve is traced by `τ = n^{2e−1}`, `B = n^e`). The capped answer is the fold (1) of RESULT §1
over the pieces of `A[l..r]` cut at *any* cut points `ms` (the blocks of size `B` and the
canonical nodes at the partial ends), with any valid step-key representation at each step, read
at a key `b` above every point; the pivots are as in `r2_end_to_end_rebuild`. The answer is
exact for every `τ`, every `ms` and every sample satisfying RESULT's premise. -/
theorem r2a_correct (O : OneSided) (hO : O.Exact) (cur : Arr) (base : ℕ → Arr)
    (opz : ℕ → List (ℕ × Option ℤ)) (τ l r : ℕ) (S : Finset ℕ) (hl : l < cur.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = cur)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (ms : List ℕ) (hc : CutsOK l ms r) (F : ℕ → WithBot Key → ℕ) (h0 : ∀ b, F 0 b = 0)
    (hF : ∀ i (hi : i < (pieces cur l ms r).length), ∀ p t, IsStepRep (F i) p t →
      ∀ b, F (i + 1) b = foldStep τ (pieces cur l ms r)[i] p t b)
    (b : WithBot Key) (hb : ∀ q ∈ pts cur l r, (key q : WithBot Key) ≤ b)
    (h : rangeLis cur l r ≤ τ ∨ ∃ c, IsChain cur l r c ∧
      c.length = rangeLis cur l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (F (pieces cur l ms r).length b) S cur l r
      (fun z => pivotEst O (base z) (opz z) l r z) = rangeLis cur l r := by
  rw [fold_range_any τ cur l ms r hc F h0 hF b hb]
  exact r2_end_to_end_rebuild O hO cur base opz τ l r S hl hcur havoid h

/-- **R2b, correctness for every block size of the pivot instances** (IMPROVEMENT_2.md §2:
"run every pivot instance with block size `b = n^{1/2−δ}`"; Theorem P does not use `b = √N`).
For a family of one-sided structures indexed by the block size, exact for every positive block
size (for the √N structure: `DynLIS.prefixQ_correct`, which holds for every `b > 0`), the
answer is exact for every block size, every `τ` and every block partition. -/
theorem r2b_correct (O : ℕ → OneSided) (hO : ∀ bs, 0 < bs → (O bs).Exact) (bs : ℕ)
    (hbs : 0 < bs) (cur : Arr) (base : ℕ → Arr)
    (opz : ℕ → List (ℕ × Option ℤ)) (τ l r : ℕ) (S : Finset ℕ) (hl : l < cur.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = cur)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (ms : List ℕ) (hc : CutsOK l ms r) (F : ℕ → WithBot Key → ℕ) (h0 : ∀ b, F 0 b = 0)
    (hF : ∀ i (hi : i < (pieces cur l ms r).length), ∀ p t, IsStepRep (F i) p t →
      ∀ b, F (i + 1) b = foldStep τ (pieces cur l ms r)[i] p t b)
    (b : WithBot Key) (hb : ∀ q ∈ pts cur l r, (key q : WithBot Key) ≤ b)
    (h : rangeLis cur l r ≤ τ ∨ ∃ c, IsChain cur l r c ∧
      c.length = rangeLis cur l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (F (pieces cur l ms r).length b) S cur l r
      (fun z => pivotEst (O bs) (base z) (opz z) l r z) = rangeLis cur l r :=
  r2a_correct (O bs) (hO bs hbs) cur base opz τ l r S hl hcur havoid ms hc F h0 hF b hb h

end RangeLIS
