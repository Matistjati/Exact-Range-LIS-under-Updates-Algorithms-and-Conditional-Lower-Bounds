import RangeLIS.TTreeRealRun
import RangeLIS.TTreeR17

/-!
# The transposed tree over present elements: any run, the query, the costs, end to end

Definitions in `TTreeRealDefs.lean`. Closes AGENT_REVIEW17's gap D1 (the target theorem of its
delta review), for the REAL structure: leaves are exactly the present elements, leaves are split
and removed online, kernels live on the fixed position grid `0..n`, no universe, no `hall`.

* `ttDynInit_inv`: the initial build (insert phases into the balanced shape) is correct.
* **`ttDyn_true`** (target theorem 1): after any interleaving of assignments and rebuilds (any
  path, any shape), the tree is ordered, clean, its elements are those of the current array in key
  order, and every node stores its true position kernel.
* **`ttDyn_query`**, `ttDyn_run_query` (theorem 2): one count at the root is
  `min(LIS(A[l..r]), τ)` for every `l` and `r < n` (0 for `l > r`).
* **`ttDyn_cost`**, **`ttDyn_cost_wb`** (theorem 3): one assignment costs at most
  `(2·depth + 3)·K` calls, `K = 40(τ+1)(⌊log₂(n+1)⌋+1)`; if the tree before it is a 2/3 tree with at
  most `G` leaves and `G·2^(d+1) < 3^(d+1)`, at most `2(d+2)·K`. No run length in any log. Each
  phase alone: `del_true`, `ins_true` (`(depth + 1)·K` on the tree it runs on); a rebuild of `m`
  leaves into a shape `sh`: `buildBy_true` (`m·(depth sh + 1)·K`).
* **`tt_real_end_to_end`** (theorem 4), `tt_real_le`, `tt_real_ks21_end_to_end`,
  `tt_real_capped_promise`: R6's and R7's designs and the capped promise with the real tree's
  root count, no universe hypothesis.
-/

namespace RangeLIS

open RangeLIS.Basket

theorem balW_size : ∀ m, 1 ≤ m → (balW m).size = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [balW]
    split_ifs with h
    · simp only [WTree.size]; omega
    · simp only [WTree.size]
      rw [ih (m - m / 2) (by omega) (by omega), ih (m / 2) (by omega) (by omega)]
      omega

/-- **The initial build is correct** (`ttDynInit_inv`). -/
theorem ttDynInit_inv (τ : ℕ) (A : Arr) : DynInv τ A (ttDynInit τ A) := by
  unfold ttDynInit
  have hP := pts_pairwise A 0 (A.length - 1)
  have hperm := List.perm_insertionSort (fun p q : Pt => key p ≤ key q) (pts A 0 (A.length - 1))
  split_ifs with h0
  · exact ⟨by simp [ETree.Ordered], Or.inl rfl, by rw [h0]; rfl, leafS_true τ _ none⟩
  · have hlen : 1 ≤ (keySort (pts A 0 (A.length - 1))).length := by
      rcases hk : keySort (pts A 0 (A.length - 1)) with _ | ⟨q, L⟩
      · exact absurd hk h0
      · simp
    obtain ⟨e, hne, hT, -, -⟩ := buildBy_true τ A.length _ _ (balW_size _ hlen)
      (keySort_strict hP) ((hperm.map _).nodup_iff.2 (nodup_fst_of_strict hP))
      (fun y hy => lt_of_get_some (kt_mem_pts.1 (hperm.mem_iff.1 hy)).2.2)
    exact ⟨by unfold ETree.Ordered; rw [e]; exact keySort_strict hP, Or.inr hne, e, hT⟩

/-- `Clean` is `NoEmpty` as soon as the array has a present element (the reviewer's `NoEmpty`;
the empty tree `leaf none` is needed only for an array without elements). -/
theorem dynInv_noEmpty {τ : ℕ} {A : Arr} {ts : TState} (h : DynInv τ A ts)
    (hA : pts A 0 (A.length - 1) ≠ []) : ts.1.NoEmpty := by
  obtain ⟨-, hcl, he, -⟩ := h
  rcases hcl with h0 | h0
  · exfalso; apply hA
    have : keySort (pts A 0 (A.length - 1)) = [] := by rw [← he, h0]; rfl
    have hp := List.perm_insertionSort (fun p q : Pt => key p ≤ key q) (pts A 0 (A.length - 1))
    unfold keySort at this
    rw [this] at hp
    exact List.Perm.eq_nil hp.symm
  · exact h0

/-- **Target theorem 1, `ttDyn_true`**: any interleaving of assignments and rebuilds keeps the
structure correct for the current array. -/
theorem ttDyn_true (τ : ℕ) : ∀ (es : List DynEv) (A : Arr) (ts : TState), DynInv τ A ts →
    (ttDynRun τ A ts es).1 = opsApply A (dynOps es) ∧
      DynInv τ (opsApply A (dynOps es)) (ttDynRun τ A ts es).2
  | [], _, _, h => ⟨rfl, h⟩
  | .asg op :: es, A, ts, h => ttDyn_true τ es (A.set op.1 op.2) _ (ttDynStep_inv τ A op ts h).1
  | .rb p sh :: es, A, _, h => ttDyn_true τ es A _ (rebuild_inv τ p sh h)

/-- **Target theorem 2, `ttDyn_query`**: on a correct structure, one count at the root answers
`min(LIS(A[l..r]), τ)`, for every `l` (0 for `l > r`) and `r < n`. -/
theorem ttDyn_query (τ : ℕ) {A : Arr} {ts : TState} (h : DynInv τ A ts) (l : ℕ) {r : ℕ}
    (hr : r < A.length) : ttDynQuery ts l r = min (rangeLis A l r) τ := by
  obtain ⟨hnd, hmem, -⟩ := dynInv_facts h
  obtain ⟨-, -, -, hP⟩ := h
  have hpos : ts.1.pos = pts A 0 (A.length - 1) :=
    pos_eq_of_mem_iff (posSort_strict hnd) (pts_pairwise _ _ _) fun y => by
      rw [ETree.pos, mem_posSort, hmem]
  have hphi := PTrue_phi hP
  rw [hpos] at hphi
  have hg := cntC_gridEq (posC_kwin τ (pts_pairwise A 0 (A.length - 1)) A.length) hphi
  unfold ttDynQuery
  rcases Nat.lt_or_ge r l with hlr | hlr
  · rw [rangeLis_empty A hlr, Nat.zero_min]
    simp [cntC, Finset.Ioc_eq_empty (by omega : ¬ l < r + 1)]
  · rw [hg l (r + 1) (by omega) (by omega), posC_root τ A hlr hr]

/-- Theorems 1 and 2 from the initial build: after any run, the root count answers. -/
theorem ttDyn_run_query (τ : ℕ) (a₀ : Arr) (es : List DynEv) (l : ℕ) {r : ℕ}
    (hr : r < a₀.length) :
    ttDynQuery (ttDynRun τ a₀ (ttDynInit τ a₀) es).2 l r =
      min (rangeLis (opsApply a₀ (dynOps es)) l r) τ := by
  obtain ⟨-, h⟩ := ttDyn_true τ es a₀ _ (ttDynInit_inv τ a₀)
  exact ttDyn_query τ h l (by rw [length_opsApply]; exact hr)

/-- **Target theorem 3, `ttDyn_cost`**: one assignment on a correct structure costs at most
`(2·depth + 3)·K` oracle calls (delete phase `≤ (depth+1)·K`, insert phase on the split tree
`≤ (depth+2)·K`). -/
theorem ttDyn_cost (τ : ℕ) {A : Arr} {ts : TState} (h : DynInv τ A ts) (op : ℕ × Option ℤ) :
    ttDynCost τ A op ts ≤
      (2 * ts.1.depth + 3) * (40 * (τ + 1) * (Nat.log 2 (A.length + 1) + 1)) :=
  (ttDynStep_inv τ A op ts h).2

/-- **Theorem 3 with (W)** (`ttDyn_cost_wb`): if the tree before the assignment is a 2/3 tree
with at most `G` leaves and `G·2^(d+1) < 3^(d+1)`, one assignment costs at most `2(d+2)·K`. -/
theorem ttDyn_cost_wb (τ : ℕ) {A : Arr} {ts : TState} (h : DynInv τ A ts) (op : ℕ × Option ℤ)
    {G d : ℕ} (hwb : ts.1.shape.WB) (hG : ts.1.shape.size ≤ G)
    (hd : G * 2 ^ (d + 1) < 3 ^ (d + 1)) :
    ttDynCost τ A op ts ≤ 2 * (d + 2) * (40 * (τ + 1) * (Nat.log 2 (A.length + 1) + 1)) := by
  have h2 := wb_depth_le hwb hG hd
  rw [depth_shape] at h2
  exact le_trans (ttDyn_cost τ h op) (Nat.mul_le_mul_right _ (by omega))

/-! ### End to end with the pivots (R6, R7) -/

/-- **Target theorem 4, `tt_real_end_to_end`** (shape of `tt_end_to_end`): the pivot design with
the real transposed tree (initial build, then any interleaving of assignments and rebuilds) is
exact under the premise, for every cap and every exact one-sided structure. No universe. -/
theorem tt_real_end_to_end (O : OneSided) (hO : O.Exact) (τ : ℕ) (a₀ : Arr) (es : List DynEv)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ (dynOps es))
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (h : rangeLis (opsApply a₀ (dynOps es)) l r ≤ τ ∨
      ∃ c, IsChain (opsApply a₀ (dynOps es)) l r c ∧
        c.length = rangeLis (opsApply a₀ (dynOps es)) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (ttDynQuery (ttDynRun τ a₀ (ttDynInit τ a₀) es).2 l r) S
        (opsApply a₀ (dynOps es)) l r (fun z => pivotEst O (base z) (opz z) l r z) =
      rangeLis (opsApply a₀ (dynOps es)) l r := by
  rw [ttDyn_run_query τ a₀ es l hr]
  exact r2_end_to_end_rebuild O hO _ base opz τ l r S (by rw [length_opsApply]; omega) hcur
    havoid h

/-- R6's soundness with the real tree (shape of `tt_le`; pivots that no assignment touched). -/
theorem tt_real_le (O : OneSided) (hO : O.Exact) (τ : ℕ) (a₀ : Arr) (es : List DynEv)
    (l r : ℕ) (S : Finset ℕ) (hlr : l ≤ r) (hr : r < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ dynOps es, po.1 ≠ z) :
    combine (ttDynQuery (ttDynRun τ a₀ (ttDynInit τ a₀) es).2 l r) S
        (opsApply a₀ (dynOps es)) l r (pivotEst O a₀ (dynOps es) l r) ≤
      rangeLis (opsApply a₀ (dynOps es)) l r := by
  rw [ttDyn_run_query τ a₀ es l hr]
  exact r2_le O hO a₀ (dynOps es) τ l r S (by omega) havoid

/-- R7 with the real tree (shape of `tt_ks21_end_to_end`). -/
theorem tt_real_ks21_end_to_end (τ w : ℕ) (a₀ : Arr) (es : List DynEv)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ (dynOps es))
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (hwR : ∀ z ∈ S, 2 * (runI ⟨maskR (base z) z (pv (base z) z), w, 0⟩
      ((opz z).map (maskOpR z (pv (base z) z)))).2 < w)
    (hwL : ∀ z ∈ S, 2 * (runI ⟨revNeg (maskL (base z) z (pv (base z) z)), w, 0⟩
      (opsL (base z).length z (pv (base z) z) (opz z))).2 < w)
    (h : rangeLis (opsApply a₀ (dynOps es)) l r ≤ τ ∨
      ∃ c, IsChain (opsApply a₀ (dynOps es)) l r c ∧
        c.length = rangeLis (opsApply a₀ (dynOps es)) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (ttDynQuery (ttDynRun τ a₀ (ttDynInit τ a₀) es).2 l r) S
        (opsApply a₀ (dynOps es)) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) =
      rangeLis (opsApply a₀ (dynOps es)) l r := by
  rw [ttDyn_run_query τ a₀ es l hr]
  exact end_to_end_rebuild _ base opz w τ l r S (by rw [length_opsApply]; omega) hcur havoid
    hwR hwL h

/-- The capped promise with the real tree (shape of `tt_capped_promise`). -/
theorem tt_real_capped_promise (T : ℕ) (a₀ : Arr) (es : List DynEv) (l r : ℕ)
    (hr : r < a₀.length) :
    (rangeLis (opsApply a₀ (dynOps es)) l r ≤ T →
        ttDynQuery (ttDynRun (T + 1) a₀ (ttDynInit (T + 1) a₀) es).2 l r =
          rangeLis (opsApply a₀ (dynOps es)) l r) ∧
      (T < rangeLis (opsApply a₀ (dynOps es)) l r →
        ttDynQuery (ttDynRun (T + 1) a₀ (ttDynInit (T + 1) a₀) es).2 l r = T + 1) := by
  rw [ttDyn_run_query (T + 1) a₀ es l hr]
  constructor <;> intro h <;> omega

end RangeLIS
