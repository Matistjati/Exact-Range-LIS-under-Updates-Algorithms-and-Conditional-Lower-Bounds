import RangeLIS.KTreeUnivMove
import RangeLIS.KTreeQuery

/-!
# R4 with keys arriving online: answers, per-assignment cost, query count

Definitions in `RangeLIS/KTreeUnivDefs.lean` (`kOnline`, `kOnStep`, `kOnStepCost`, `kOnInit`).
The structure starts from the true kernels over the keys of `a₀`; each assignment moves the
stored tree to the local universe of that step (keys of the array before and after, at most
`n + 1`) and runs `kStep` there. No universe is fixed in advance and no hypothesis on the keys
of the run is needed.

* `kOnline_true`: after any run the stored tree is true under the current universe, which is
  strictly increasing, contains the keys of the current array and has at most `n + 1` keys.
* `kOnline_query` (both halves; the second is the batched fold): every capped query (by `kQuery` and by the batched fold
  `kFoldQuery`) answers `min(LIS(A[l..r]), τ)`.
* `kOnline_step_cost`: the next assignment after any run costs at most
  `2(⌈log₂ n⌉ + 1)·40(τ + 1)(⌊log₂(n + 2)⌋ + 1)` oracle calls (`kStep_cost`'s bound with
  `n + 1` keys in place of `|ks|`); `kOnline_fold_cost`: a query reads at most
  `2(⌈log₂ n⌉ + 1)·2τ(⌊log₂ τ⌋ + 1)(⌊log₂(n + 2)⌋ + 1)` window values.
* `kOnline_samePts`: the online structure holds, at every node, the same key-level points as
  the fixed-universe run `kRun` over any universe containing every key of the run.
* `r4_end_to_end_online`, `r4_le_online`: R4's end-to-end statements for the online structure,
  without the hypothesis `hall` on a run-wide universe.
-/

namespace RangeLIS

/-- What holds after every online step: the universe is strictly increasing, contains the keys
of the current array, has at most `n + 1` keys, and the stored tree is true under it. -/
def OnInv (τ : ℕ) (ks : List Key) (A : Arr) (st : STree) : Prop :=
  ks.Pairwise (· < ·) ∧ (∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks) ∧ ks.length ≤ A.length + 1 ∧
    KTrue τ ks (posTree A 0 A.length) st

theorem kOnInit_inv (τ : ℕ) (a₀ : Arr) : OnInv τ (kOnInit τ a₀).1 a₀ (kOnInit τ a₀).2 :=
  ⟨kLocal_sorted _ _, fun _ hp => kLocal_left hp,
    (kLocal_self_length_le a₀).trans ((pts_length_le a₀).trans (Nat.le_succ _)),
    kBuild_true τ _ _⟩

/-- The moved tree is true under the step's local universe. -/
theorem kOnStep_moved (τ : ℕ) {ks : List Key} {A : Arr} {st : STree} (op : ℕ × Option ℤ)
    (h : OnInv τ ks A st) :
    KTrue τ (kLocal A (A.set op.1 op.2)) (posTree A 0 A.length)
      (kMove ks (kLocal A (A.set op.1 op.2)) st) :=
  kMove_true τ h.1 (kLocal_sorted _ _) (fun p hp => h.2.1 p (posTree_pts_sub _ _ hp))
    (fun _ hp => kLocal_left (posTree_pts_sub _ _ hp)) h.2.2.2

theorem kOnStep_inv (τ : ℕ) {ks : List Key} {A : Arr} {st : STree} (op : ℕ × Option ℤ)
    (h : OnInv τ ks A st) :
    OnInv τ (kOnStep τ ks A op st).1 (A.set op.1 op.2) (kOnStep τ ks A op st).2 := by
  have hlen : (A.set op.1 op.2).length = A.length := List.length_set ..
  have hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ kLocal A (A.set op.1 op.2) :=
    fun p hp => kLocal_right (by rwa [hlen])
  refine ⟨kLocal_sorted _ _, ?_, ?_, ?_⟩
  · rw [hlen]; exact hA'
  · change (kLocal A (A.set op.1 op.2)).length ≤ _
    rw [hlen]
    have := kLocal_length_le A op
    have := pts_length_le A
    omega
  · change KTrue τ (kLocal A (A.set op.1 op.2)) _ (kStep τ (kLocal A (A.set op.1 op.2)) A op _)
    rw [hlen]
    exact kStep_true τ (kLocal_sorted _ _) (fun p hp => kLocal_left hp) hA' (kOnStep_moved τ op h)

theorem kOnStepCost_le (τ : ℕ) {ks : List Key} {A : Arr} {st : STree} (op : ℕ × Option ℤ)
    (h : OnInv τ ks A st) :
    kOnStepCost τ ks A op st ≤
      2 * ((Nat.clog 2 A.length + 1) * (40 * (τ + 1) * (Nat.log 2 (A.length + 2) + 1))) :=
  kStep_cost_local_n τ A op (kOnStep_moved τ op h)

theorem kOnline_inv (τ : ℕ) : ∀ (ops : List (ℕ × Option ℤ)) {ks : List Key} {A : Arr}
    {st : STree}, OnInv τ ks A st →
    OnInv τ (kOnline τ ks A ops st).1 (opsApply A ops) (kOnline τ ks A ops st).2
  | [], _, _, _, h => h
  | op :: ops, _, _, _, h => by
    simp only [kOnline, opsApply, List.foldl_cons]
    exact kOnline_inv τ ops (kOnStep_inv τ op h)

/-- **The online structure stays true.** After any run of assignments from `a₀`, with no
universe fixed in advance: the current universe is strictly increasing, contains the keys of the
current array, has at most `n + 1` keys, and the stored tree is true under it. -/
theorem kOnline_true (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    OnInv τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1 (opsApply a₀ ops)
      (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 :=
  kOnline_inv τ ops (kOnInit_inv τ a₀)

/-- **Answers (a).** After any run, the capped query read from the online structure answers
`min(LIS(A[l..r]), τ)`, both by `kQuery` and by the batched fold `kFoldQuery`. -/
theorem kOnline_query (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) {l r : ℕ} (hlr : l ≤ r)
    (hr : r < a₀.length) :
    kQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r =
      min (rangeLis (opsApply a₀ ops) l r) τ ∧
    (kFoldQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r).1 =
      min (rangeLis (opsApply a₀ ops) l r) τ := by
  obtain ⟨hks, hA, _, hst⟩ := kOnline_true τ a₀ ops
  have hlen := length_opsApply a₀ ops
  rw [hlen] at hA hst
  rw [← hlen] at hr ⊢
  rw [← hlen] at hst hA
  exact ⟨kQuery_eq τ hks hA hst hlr hr, kFoldQuery_eq_min τ hks hA hst hlr hr⟩

/-- **Cost of an assignment (b).** After any run `ops`, the next assignment `op` of the online
structure costs at most `2(⌈log₂ n⌉ + 1)·40(τ + 1)(⌊log₂(n + 2)⌋ + 1)` oracle calls: the bound of
`kStep_cost` with the log in `n + 2` instead of `|ks| + 1`. -/
theorem kOnline_step_cost (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (op : ℕ × Option ℤ) :
    kOnStepCost τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1 (opsApply a₀ ops) op
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 ≤
      2 * ((Nat.clog 2 a₀.length + 1) * (40 * (τ + 1) * (Nat.log 2 (a₀.length + 2) + 1))) := by
  have := kOnStepCost_le τ op (kOnline_true τ a₀ ops)
  rwa [length_opsApply] at this

/-- **Count of a query.** After any run, a query by the batched fold reads at most
`2(⌈log₂ n⌉ + 1)·2τ(⌊log₂ τ⌋ + 1)(⌊log₂(n + 2)⌋ + 1)` window values (`kFoldQuery_cost` with
`N ≤ n + 1`). -/
theorem kOnline_fold_cost (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (kFoldQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r).2 ≤
      2 * (Nat.clog 2 a₀.length + 1) *
        (2 * τ * (Nat.log 2 τ + 1) * (Nat.log 2 (a₀.length + 2) + 1)) := by
  refine (kFoldQuery_cost _ _ _ _ _ _).trans ?_
  have hN := (kOnline_true τ a₀ ops).2.2.1
  rw [length_opsApply] at hN
  have := Nat.log_mono_right (b := 2) (show
    (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length + 1 ≤ a₀.length + 2 by omega)
  gcongr

/-- **Same stored points as the fixed-universe run.** For any universe `ks` containing the keys of
every array of the run (the hypothesis of `kRun_true`), the online structure and `kRun` over `ks`
hold the same key-level points and unmatched columns at every node. -/
theorem kOnline_samePts (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks) :
    SamePts (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1 ks
      (posTree (opsApply a₀ ops) 0 a₀.length) (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2
      (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length))) := by
  obtain ⟨hks₁, hA₁, _, hst₁⟩ := kOnline_true τ a₀ ops
  have hst := kRun_true τ hks a₀ ops hall (kBuild_true τ ks (posTree a₀ 0 a₀.length))
  have hlen := length_opsApply a₀ ops
  rw [hlen] at hst₁ hA₁
  have hA : ∀ p ∈ pts (opsApply a₀ ops) 0 (a₀.length - 1), key p ∈ ks := by
    have := hall ops.length le_rfl
    rwa [List.take_length] at this
  refine KTrue_samePts τ hks₁ hks (fun p hp => hA₁ p (posTree_pts_sub _ _ hp))
    (fun p hp => hA p (posTree_pts_sub _ _ hp)) hst₁ hst

/-- **R4 end to end, keys online.** As `r4_end_to_end`, for the online structure: no universe
and no hypothesis on the keys of the run. -/
theorem r4_end_to_end_online (O : OneSided) (hO : O.Exact) (τ : ℕ) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ)) (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ)
    (S : Finset ℕ) (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (kQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r) S
        (opsApply a₀ ops) l r (fun z => pivotEst O (base z) (opz z) l r z) =
      rangeLis (opsApply a₀ ops) l r := by
  rw [(kOnline_query τ a₀ ops hlr hr).1]
  exact r2_end_to_end_rebuild O hO (opsApply a₀ ops) base opz τ l r S
    (by rw [length_opsApply]; omega) hcur havoid h

/-- **R4 soundness, keys online.** As `r4_le`, for the online structure. -/
theorem r4_le_online (O : OneSided) (hO : O.Exact) (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (l r : ℕ) (S : Finset ℕ) (hlr : l ≤ r) (hr : r < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z) :
    combine (kQuery τ (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).1.length
        (kOnline τ (kOnInit τ a₀).1 a₀ ops (kOnInit τ a₀).2).2 a₀.length l r) S
        (opsApply a₀ ops) l r (pivotEst O a₀ ops l r) ≤
      rangeLis (opsApply a₀ ops) l r := by
  rw [(kOnline_query τ a₀ ops hlr hr).1]
  exact r2_le O hO a₀ ops τ l r S (by omega) havoid

end RangeLIS
