import RangeLIS.KTreeQuery
import RangeLIS.PrefixFacts
import RangeLIS.AdaptiveCore
import RangeLIS.AdaptiveSample

/-!
# R4 is Monte Carlo against an answer-only adaptive adversary (counting form)

`solution/kernel_tree/DESIGN.md` §1 ("Model as R2 = RESULT §4"), §3 "Premise w.h.p.", §4
steps 6–7; `RESULT.md` §4; `solution/opposite_trade/TRADE.md` steps 5, 7, 8.

The operations are assignments `upd x v` (`A[x] := v`, `none` = absent) and range queries
`qry l r`. The structure is R4's Lean model: the capped kernel tree run on the assignments
(`kRun`, `kQuery`), combined (`combine`) with the pivot estimates `pivotEst` of the sampled
positions. A pivot is a **position**; its two instances are rebuilt from the current array
whenever its position is assigned (`pivBase`: the array at the last such assignment and the
assignments since, none of which touches the pivot). The one-sided structure is any `O` with
`O.Exact` (the √N structure through `exact_iff_core`, as for R2 and R4).

The sample space is `samples n s` (subsets of size `s` of `0 .. n-1`, uniform). The adversary
`adv : List ℕ → AOp` sees answers only. A probability is a count over `samples n s` divided by
`n.choose s`.

Hypotheses on the adversary, only on its **coupled** trajectory (the one answered by the exact
oracle, which does not depend on the sample): every query there has `l ≤ r < n`, and the key
universe `ks` contains every key of the assignments made there (R4's model fixes `ks`).

* `r4_exact`: under the premise (`LIS ≤ τ` or the sample meets a maximum chain of `A[l..r]`)
  R4's answer is the exact range LIS (from `r4_end_to_end`);
* `r4_trace_eq`: a sample good for every coupled step gives the coupled transcript;
* `r4_card_wrong`: at most `T · (n-(τ+1)).choose s` samples give a wrong answer among the first
  `T` operations; `r4_prob_wrong`: with `s = n` or `s ≥ n/(τ+1) · ln(nT/δ)` that is at most a
  fraction `δ/n` of the samples;
* `r4_hits`, `r4_expected_hits`: summed over samples, the number of assignments to a sampled
  position (pivot rebuilds) among the first `T` operations is at most
  `T·s/n + T·Pr[bad]` per sample, i.e. `≤ T·(s+δ)/n` on average.
-/

namespace RangeLIS.Adaptive

open RangeLIS Finset

/-- An operation: an assignment `A[x] := v`, or a range query `(l, r)`. -/
inductive AOp
  | upd (x : ℕ) (v : Option ℤ)
  | qry (l r : ℕ)

/-- The assignment of an operation, if it is one. -/
def AOp.asUpd : AOp → Option (ℕ × Option ℤ)
  | .upd x v => some (x, v)
  | .qry _ _ => none

/-- The assignments of a history, in order. -/
def ups (h : List AOp) : List (ℕ × Option ℤ) := h.filterMap AOp.asUpd

/-- The current array after a history. -/
def cur (a₀ : Arr) (h : List AOp) : Arr := opsApply a₀ (ups h)

/-- One step of the pivot bookkeeping of pivot position `z`: an assignment to `z` rebuilds its
instances from the current array; any other assignment is passed to them. -/
def pivStep (z : ℕ) (b : Arr × List (ℕ × Option ℤ)) (po : ℕ × Option ℤ) :
    Arr × List (ℕ × Option ℤ) :=
  if po.1 = z then (opsApply b.1 (b.2 ++ [po]), []) else (b.1, b.2 ++ [po])

/-- The array the instances of pivot `z` were last built from, and the assignments since. -/
def pivBase (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) : Arr × List (ℕ × Option ℤ) :=
  ops.foldl (pivStep z) (a₀, [])

/-- R4's answer (Lean model) with sample `S`, after history `h`. Assignments answer `0`. -/
def r4Ans (O : OneSided) (τ : ℕ) (ks : List Key) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) :
    AOp → ℕ
  | .upd _ _ => 0
  | .qry l r =>
    combine (kQuery τ ks.length (kRun τ ks a₀ (ups h) (kBuild τ ks (posTree a₀ 0 a₀.length)))
        a₀.length l r) S (cur a₀ h) l r
      (fun z => pivotEst O (pivBase a₀ (ups h) z).1 (pivBase a₀ (ups h) z).2 l r z)

/-- The exact answer. -/
def oracle (a₀ : Arr) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => rangeLis (cur a₀ h) l r

/-- The key universe contains every key of every array reached along the history. -/
def KeysOK (ks : List Key) (a₀ : Arr) (h : List AOp) : Prop :=
  ∀ j ≤ (ups h).length, ∀ p ∈ pts (opsApply a₀ ((ups h).take j)) 0 (a₀.length - 1), key p ∈ ks

/-- What R4's model needs of a query besides the premise (no randomness here). -/
def Valid (ks : List Key) (a₀ : Arr) (h : List AOp) : AOp → Prop
  | .upd _ _ => True
  | .qry l r => KeysOK ks a₀ h ∧ l ≤ r ∧ r < a₀.length

/-- RESULT §4's premise: `LIS ≤ τ` or the sample meets a maximum chain of `A[l..r]`. -/
def Premise (τ : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → Prop
  | .upd _ _ => True
  | .qry l r => rangeLis (cur a₀ h) l r ≤ τ ∨ ∃ c, IsChain (cur a₀ h) l r c ∧
      c.length = rangeLis (cur a₀ h) l r ∧ ∃ z ∈ c, z ∈ S

/-- A sample is good for a step if the step is valid and the premise holds. -/
def r4Good (τ : ℕ) (ks : List Key) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) (o : AOp) : Prop :=
  Valid ks a₀ h o ∧ Premise τ a₀ S h o

/-- An assignment to a sampled position (it rebuilds that pivot's two instances). -/
def IsHit (S : Finset ℕ) : AOp → Prop
  | .upd x _ => x ∈ S
  | .qry _ _ => False

open Classical in
/-- The number of pivot rebuilds among the first `T` operations of a run. -/
noncomputable def hits (adv : List ℕ → AOp) (ans : List AOp → AOp → ℕ) (S : Finset ℕ) (T : ℕ) :
    ℕ :=
  ((range T).filter fun t => IsHit S (opAt adv ans t)).card

/-! ### Pivot bookkeeping -/

theorem opsApply_append' (a : Arr) (xs ys : List (ℕ × Option ℤ)) :
    opsApply a (xs ++ ys) = opsApply (opsApply a xs) ys := by
  simp [opsApply, List.foldl_append]

theorem pivBase_aux (a₀ : Arr) (z : ℕ) (ops : List (ℕ × Option ℤ)) :
    ∀ (b : Arr × List (ℕ × Option ℤ)) (pre : List (ℕ × Option ℤ)),
      opsApply b.1 b.2 = opsApply a₀ pre → (∀ po ∈ b.2, po.1 ≠ z) →
      opsApply (ops.foldl (pivStep z) b).1 (ops.foldl (pivStep z) b).2 = opsApply a₀ (pre ++ ops) ∧
        ∀ po ∈ (ops.foldl (pivStep z) b).2, po.1 ≠ z := by
  induction ops with
  | nil => intro b pre h1 h2; exact ⟨by simpa using h1, h2⟩
  | cons po ops ih =>
    intro b pre h1 h2
    rw [List.foldl_cons, show pre ++ po :: ops = (pre ++ [po]) ++ ops by simp]
    apply ih
    · unfold pivStep
      split_ifs
      · simp [opsApply_append', ← h1]
        rfl
      · simp only [opsApply_append', h1]
    · unfold pivStep
      split_ifs with h
      · simp
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact h2 q hq
        · simp at hq; subst hq; exact h

/-- The pivot instances hold the current array and no assignment since their build touched the
pivot. -/
theorem pivBase_spec (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (z : ℕ) :
    opsApply (pivBase a₀ ops z).1 (pivBase a₀ ops z).2 = opsApply a₀ ops ∧
      ∀ po ∈ (pivBase a₀ ops z).2, po.1 ≠ z := by
  have := pivBase_aux a₀ z ops (a₀, []) [] rfl (by simp)
  rw [List.nil_append] at this
  exact this

/-! ### Exactness under the premise -/

/-- **R4 is exact on a good step** (`r4_end_to_end` with the pivot bookkeeping). -/
theorem r4_exact (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) (o : AOp)
    (hg : r4Good τ ks a₀ S h o) : r4Ans O τ ks a₀ S h o = oracle a₀ h o := by
  cases o with
  | upd x v => rfl
  | qry l r =>
    obtain ⟨⟨hall, hlr, hr⟩, hp⟩ := hg
    exact r4_end_to_end O hO τ hks a₀ (ups h) hall (fun z => (pivBase a₀ (ups h) z).1)
      (fun z => (pivBase a₀ (ups h) z).2) l r S hlr hr
      (fun z _ => (pivBase_spec a₀ (ups h) z).1) (fun z _ => (pivBase_spec a₀ (ups h) z).2) hp

/-- **Coupling for R4.** A sample good for each of the first `T` coupled steps gives exactly the
coupled transcript (same operations, same answers). -/
theorem r4_trace_eq (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (adv : List ℕ → AOp) (T : ℕ) (S : Finset ℕ)
    (hS : ∀ t < T, r4Good τ ks a₀ S (hist adv (oracle a₀) t) (opAt adv (oracle a₀) t)) :
    trace adv (r4Ans O τ ks a₀ S) T = trace adv (oracle a₀) T :=
  trace_eq_of_good adv (fun S => r4Ans O τ ks a₀ S) (oracle a₀) (r4Good τ ks a₀)
    (fun S h o => r4_exact O hO τ hks a₀ S h o) S T hS

/-! ### One coupled step: how many samples are bad for it -/

open Classical in
/-- For a valid step, at most `(n-(τ+1)).choose s` samples violate the premise (they miss a
fixed maximum chain, which has more than `τ` positions), and none if `n ≤ τ`. -/
theorem card_notGood_le (τ : ℕ) (ks : List Key) (a₀ : Arr) (s : ℕ) (h : List AOp) (o : AOp)
    (hv : Valid ks a₀ h o) :
    ((samples a₀.length s).filter fun S => ¬ r4Good τ ks a₀ S h o).card ≤
        (a₀.length - (τ + 1)).choose s ∧
      (a₀.length ≤ τ → ((samples a₀.length s).filter fun S => ¬ r4Good τ ks a₀ S h o).card = 0) := by
  cases o with
  | upd x v =>
    have : ((samples a₀.length s).filter fun S => ¬ r4Good τ ks a₀ S h (.upd x v)) = ∅ :=
      filter_eq_empty_iff.2 fun S _ hn => hn ⟨trivial, trivial⟩
    simp [this]
  | qry l r =>
    by_cases hτ : rangeLis (cur a₀ h) l r ≤ τ
    · have : ((samples a₀.length s).filter fun S => ¬ r4Good τ ks a₀ S h (.qry l r)) = ∅ :=
        filter_eq_empty_iff.2 fun S _ hn => hn ⟨hv, Or.inl hτ⟩
      simp [this]
    · obtain ⟨c, hc, hlen⟩ := RangeLIS.Basket.exists_maxChain (cur a₀ h) l r
      have hnd : c.Nodup := hc.2.imp fun h => Nat.ne_of_lt h.1
      have hCcard : c.toFinset.card = rangeLis (cur a₀ h) l r := by
        rw [List.toFinset_card_of_nodup hnd, hlen]
      have hCsub : c.toFinset ⊆ range a₀.length := fun i hi => by
        have := (hc.1 i (List.mem_toFinset.1 hi)).2.1
        exact mem_range.2 (by have := hv.2.2; omega)
      have hsub : ((samples a₀.length s).filter fun S => ¬ r4Good τ ks a₀ S h (.qry l r)) ⊆
          (samples a₀.length s).filter fun S => Disjoint S c.toFinset := by
        intro S hS
        obtain ⟨hS, hng⟩ := mem_filter.1 hS
        refine mem_filter.2 ⟨hS, disjoint_left.2 fun z hzS hzC => hng ⟨hv, Or.inr ?_⟩⟩
        exact ⟨c, hc, hlen, z, List.mem_toFinset.1 hzC, hzS⟩
      have hle := card_le_card hsub
      rw [card_disjoint _ _ _ hCsub, hCcard] at hle
      refine ⟨hle.trans (Nat.choose_le_choose _ (by omega)), fun hn => ?_⟩
      have := card_le_card hCsub
      rw [card_range, hCcard] at this
      omega

/-! ### The union bound on the coupled trajectory -/

/-- The coupled trajectory is valid for its first `T` steps. -/
def CoupledValid (ks : List Key) (a₀ : Arr) (adv : List ℕ → AOp) (T : ℕ) : Prop :=
  ∀ t < T, Valid ks a₀ (hist adv (oracle a₀) t) (opAt adv (oracle a₀) t)

open Classical in
/-- At most `T · (n-(τ+1)).choose s` samples are bad for some step of the coupled trajectory. -/
theorem r4_card_bad (τ : ℕ) (ks : List Key) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ)
    (hvalid : CoupledValid ks a₀ adv T) :
    ((samples a₀.length s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card ≤
      T * (a₀.length - (τ + 1)).choose s := by
  refine (card_bad_le adv (oracle a₀) (r4Good τ ks a₀) _ T).trans ?_
  calc _ ≤ ∑ _t ∈ range T, (a₀.length - (τ + 1)).choose s :=
        sum_le_sum fun t ht => (card_notGood_le τ ks a₀ s _ _ (hvalid t (mem_range.1 ht))).1
    _ = _ := by simp

open Classical in
/-- With `n ≤ τ` every range LIS is at most `τ`: no sample is bad. -/
theorem r4_card_bad_zero (τ : ℕ) (ks : List Key) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ)
    (hvalid : CoupledValid ks a₀ adv T) (hn : a₀.length ≤ τ) :
    ((samples a₀.length s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card = 0 := by
  have := card_bad_le adv (oracle a₀) (r4Good τ ks a₀) (samples a₀.length s) T
  rw [sum_eq_zero fun t ht => (card_notGood_le τ ks a₀ s _ _ (hvalid t (mem_range.1 ht))).2 hn]
    at this
  omega

open Classical in
/-- A wrong answer only on a bad sample. -/
theorem r4_card_wrong_le_bad (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ) :
    ((samples a₀.length s).filter fun S => Wrong adv (r4Ans O τ ks a₀) (oracle a₀) S T).card ≤
      ((samples a₀.length s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card :=
  card_le_card (monotone_filter_right _ fun S _ hw =>
    wrong_imp_bad adv (fun S => r4Ans O τ ks a₀ S) (oracle a₀) (r4Good τ ks a₀)
      (fun S h o => r4_exact O hO τ hks a₀ S h o) S T hw)

open Classical in
/-- **R4, Monte Carlo against an answer-only adaptive adversary (counting form).** For every
adversary whose coupled trajectory is valid for `T` steps, at most `T · (n-(τ+1)).choose s` of
the `n.choose s` samples give some wrong answer among the first `T` operations. -/
theorem r4_card_wrong (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ)
    (hvalid : CoupledValid ks a₀ adv T) :
    ((samples a₀.length s).filter fun S => Wrong adv (r4Ans O τ ks a₀) (oracle a₀) S T).card ≤
      T * (a₀.length - (τ + 1)).choose s :=
  (r4_card_wrong_le_bad O hO τ hks a₀ adv T s).trans (r4_card_bad τ ks a₀ adv T s hvalid)

open Classical in
/-- **The choice of `s`.** If `s = n` or `s ≥ n/(τ+1) · ln(nT/δ)`, the bad samples are at most a
fraction `δ/n` of all samples. -/
theorem r4_prob_bad (τ : ℕ) (ks : List Key) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ)
    (hvalid : CoupledValid ks a₀ adv T) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < a₀.length)
    (hs : s = a₀.length ∨
      (a₀.length : ℝ) / (τ + 1) * Real.log (a₀.length * T / δ) ≤ s) :
    (((samples a₀.length s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card : ℝ) ≤
      a₀.length.choose s * (δ / a₀.length) := by
  set n := a₀.length with hn_def
  have hR : 0 ≤ (n.choose s : ℝ) * (δ / n) := by positivity
  have hB := r4_card_bad τ ks a₀ adv T s hvalid
  by_cases hτn : n ≤ τ
  · rw [r4_card_bad_zero τ ks a₀ adv T s hvalid hτn]; simpa using hR
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp only [zero_mul, Nat.le_zero] at hB; rw [hB]; simpa using hR
  rcases hs with hs | hs
  · have hz : (n - (τ + 1)).choose s = 0 := by
      rw [hs]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, mul_zero, Nat.le_zero] at hB
    rw [hB]; simpa using hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hK : (0 : ℝ) < n * T / δ := by positivity
  have h1 : ((n - (τ + 1)).choose s : ℝ) ≤ n.choose s * Real.exp (-(s * (τ + 1 : ℕ) : ℝ) / n) :=
    choose_le_exp n (τ + 1) s hn (by omega)
  have h2 : Real.exp (-(s * (τ + 1 : ℕ) : ℝ) / n) ≤ 1 / (n * T / δ) :=
    exp_le_inv_of_log n (τ + 1) s _ hn (Nat.succ_pos τ) hK (by push_cast; exact hs)
  have hBR : (((samples n s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card : ℝ) ≤
      T * ((n - (τ + 1)).choose s : ℝ) := by exact_mod_cast hB
  calc _ ≤ T * ((n - (τ + 1)).choose s : ℝ) := hBR
    _ ≤ T * (n.choose s * (1 / (n * T / δ))) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = n.choose s * (δ / n) := by field_simp

open Classical in
/-- **R4, Monte Carlo (probability form).** With `s = n` or `s ≥ n/(τ+1) · ln(nT/δ)`, all of
the first `T` answers are exact except on a fraction at most `δ/n` of the samples. -/
theorem r4_prob_wrong (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ)
    (hvalid : CoupledValid ks a₀ adv T) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < a₀.length)
    (hs : s = a₀.length ∨
      (a₀.length : ℝ) / (τ + 1) * Real.log (a₀.length * T / δ) ≤ s) :
    (((samples a₀.length s).filter fun S => Wrong adv (r4Ans O τ ks a₀) (oracle a₀) S T).card : ℝ)
      ≤ a₀.length.choose s * (δ / a₀.length) :=
  (Nat.cast_le.2 (r4_card_wrong_le_bad O hO τ hks a₀ adv T s)).trans
    (r4_prob_bad τ ks a₀ adv T s hvalid δ hδ hn hs)

/-! ### Pivot rebuilds: the expected number -/

open Classical in
/-- `Pr[the operation is an assignment to a sampled position] ≤ s/n` for a fixed operation. -/
theorem card_hit_mul_le (n s : ℕ) (o : AOp) :
    ((samples n s).filter fun S => IsHit S o).card * n ≤ n.choose s * s := by
  cases o with
  | qry l r =>
    have : ((samples n s).filter fun S => IsHit S (.qry l r)) = ∅ :=
      filter_eq_empty_iff.2 fun _ _ h => h
    simp [this]
  | upd x v =>
    by_cases hx : x < n
    · convert (card_mem_mul n s x hx).le using 4; rfl
    · have : ((samples n s).filter fun S => IsHit S (.upd x v)) = ∅ :=
        filter_eq_empty_iff.2 fun S hS hxS =>
          hx (mem_range.1 ((mem_samples.1 hS).1 (by simpa [IsHit] using hxS)))
      simp [this]

open Classical in
/-- **Pivot rebuilds against an adaptive adversary (counting form).** Summed over samples, the
number of assignments to a sampled position among the first `T` operations, times `n`, is at
most `T · s · n.choose s` (the coupled trajectory: `Pr[x_t ∈ S] = s/n`) plus `n · T` per bad
sample (after a failure the adversary may aim at the sample). -/
theorem r4_hits (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ) :
    (∑ S ∈ samples a₀.length s, hits adv (r4Ans O τ ks a₀ S) S T) * a₀.length ≤
      T * (a₀.length.choose s * s) + a₀.length * T *
        ((samples a₀.length s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card := by
  set n := a₀.length
  set cost : Finset ℕ → List AOp → AOp → ℕ := fun S _ o => if IsHit S o then 1 else 0
  have hc := sum_cost_le adv (fun S => r4Ans O τ ks a₀ S) (oracle a₀) (r4Good τ ks a₀)
    (fun S h o => r4_exact O hO τ hks a₀ S h o) (samples n s) T cost 1
    (fun S h o => by simp only [cost]; split_ifs <;> omega)
  have hreal : ∑ S ∈ samples n s, hits adv (r4Ans O τ ks a₀ S) S T =
      ∑ S ∈ samples n s, ∑ t ∈ range T,
        cost S (hist adv (r4Ans O τ ks a₀ S) t) (opAt adv (r4Ans O τ ks a₀ S) t) := by
    refine sum_congr rfl fun S _ => ?_
    simp only [hits, cost, card_filter]
  have hcoup : (∑ S ∈ samples n s, ∑ t ∈ range T,
      cost S (hist adv (oracle a₀) t) (opAt adv (oracle a₀) t)) * n ≤ T * (n.choose s * s) := by
    rw [sum_comm, sum_mul]
    calc _ ≤ ∑ _t ∈ range T, n.choose s * s := sum_le_sum fun t _ => by
          simp only [cost, ← card_filter]; exact card_hit_mul_le n s _
      _ = _ := by simp
  rw [hreal]
  calc _ ≤ (∑ S ∈ samples n s, ∑ t ∈ range T,
        cost S (hist adv (oracle a₀) t) (opAt adv (oracle a₀) t) +
        T * 1 * ((samples n s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card) * n :=
        Nat.mul_le_mul_right _ hc
    _ ≤ _ := by rw [add_mul]; nlinarith [hcoup]

open Classical in
/-- **Expected pivot rebuilds.** With `s = n` or `s ≥ n/(τ+1) · ln(nT/δ)`, the average over
samples of the number of pivot rebuilds among the first `T` operations is at most
`T · (s + δ)/n`. -/
theorem r4_expected_hits (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (adv : List ℕ → AOp) (T s : ℕ)
    (hvalid : CoupledValid ks a₀ adv T) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < a₀.length)
    (hs : s = a₀.length ∨
      (a₀.length : ℝ) / (τ + 1) * Real.log (a₀.length * T / δ) ≤ s) :
    ((∑ S ∈ samples a₀.length s, hits adv (r4Ans O τ ks a₀ S) S T : ℕ) : ℝ) ≤
      a₀.length.choose s * (T * (s + δ) / a₀.length) := by
  set n := a₀.length
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((∑ S ∈ samples n s, hits adv (r4Ans O τ ks a₀ S) S T : ℕ) : ℝ) * n ≤
      T * (n.choose s * s) + n * T *
        (((samples n s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card : ℝ) := by
    exact_mod_cast r4_hits O hO τ hks a₀ adv T s
  have h2 := r4_prob_bad τ ks a₀ adv T s hvalid δ hδ hn hs
  rw [mul_div_assoc', le_div_iff₀ hnR]
  have hT : (0 : ℝ) ≤ n * T := by positivity
  calc _ ≤ _ := h1
    _ ≤ T * (n.choose s * s) + n * T * (n.choose s * (δ / n)) := by gcongr
    _ = _ := by field_simp

end RangeLIS.Adaptive
