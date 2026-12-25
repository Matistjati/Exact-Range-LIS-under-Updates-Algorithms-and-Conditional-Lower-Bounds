import RangeLIS.StaticCapTree

/-!
# The transposed tree with static rebuilds: correctness of every run

Added 2026-11-18 (agent "staticcap"), NEEDS REVIEW. `TTreeRealDefs.lean`'s run rebuilds a subtree
by one insert phase per element (`buildBy`). Here the rebuild, and the initial build, are the
static build `scBuild` instead; assignments are TT's unchanged `ttDynStep`.

* `rebuildAtS`, `ttDynInitS`, `ttDynRunS`: `rebuildAt`, `ttDynInit`, `ttDynRun` with `scBuild` in
  place of `buildBy`. Nothing else changes.
* `rebuildS_inv`, `ttDynInitS_inv`: both keep TT's invariant `DynInv` (ordered, clean, the
  array's elements, the true kernel at every node).
* `ttDynS_true`, `ttDynS_run_query`: after any interleaving of assignments and static rebuilds
  (any path, any shape), the root count answers `min(LIS(A[l..r]), τ)` (by TT's `ttDyn_query`).
* Counts: `ttDynInitS_cost` (`≤ 476 m (⌊log₂ m⌋+1)³` steps), `rebuildS_cost` (one static rebuild
  of a subtree of `m` elements into a shape of depth `d`: `≤ 119 Λ² (m (d+1) + 2m)`,
  `Λ = ⌊log₂ m⌋ + 1`). These are SO-model step counts, not TT's oracle-call counts (`buildCost`);
  the two models are not merged here, and the amortised update bound is not formalised.
-/

namespace RangeLIS

open SC

/-- The static subtree build as a tree state. -/
def scState (τ n : ℕ) (sh : WTree) (L : List Pt) : TState :=
  ((scBuild τ n sh L).1.1, (scBuild τ n sh L).1.2.1)

/-- `rebuildAt` with the static build. -/
def rebuildAtS (τ n : ℕ) : List Bool → WTree → ETree → STree → TState
  | [], sh, t, st => if sh.size = t.elems.length then scState τ n sh t.elems else (t, st)
  | false :: p, sh, .node a b, .node φ μ sa sb =>
      (.node (rebuildAtS τ n p sh a sa).1 b, .node φ μ (rebuildAtS τ n p sh a sa).2 sb)
  | true :: p, sh, .node a b, .node φ μ sa sb =>
      (.node a (rebuildAtS τ n p sh b sb).1, .node φ μ sa (rebuildAtS τ n p sh b sb).2)
  | _ :: _, _, t, st => (t, st)

/-- `ttDynInit` with the static build. -/
def ttDynInitS (τ : ℕ) (A : Arr) : TState :=
  if keySort (pts A 0 (A.length - 1)) = [] then (.leaf none, leafS τ A.length none)
  else scState τ A.length (balW (keySort (pts A 0 (A.length - 1))).length)
    (keySort (pts A 0 (A.length - 1)))

/-- `ttDynRun` with static rebuilds. -/
def ttDynRunS (τ : ℕ) : Arr → TState → List DynEv → Arr × TState
  | A, ts, [] => (A, ts)
  | A, ts, .asg op :: es => ttDynRunS τ (A.set op.1 op.2) (ttDynStep τ A op ts) es
  | A, ts, .rb p sh :: es => ttDynRunS τ A (rebuildAtS τ A.length p sh ts.1 ts.2) es

theorem scBuild_noEmpty (τ n : ℕ) (sh : WTree) {L : List Pt} (hlen : L.length = sh.size) :
    (scBuild τ n sh L).1.1.noneCount = 0 := by
  induction sh generalizing L with
  | leaf =>
    simp only [WTree.size] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
    rfl
  | node l r ihl ihr =>
    simp only [WTree.size] at hlen
    simp only [scBuild, ETree.noneCount]
    rw [ihl (by simp; omega), ihr (by simp; omega)]

theorem rebuildAtS_true (τ n : ℕ) : ∀ (path : List Bool) (sh : WTree) (t : ETree) (st : STree),
    PTrue τ n t st → (t.elems.map Prod.fst).Nodup → t.Ordered → (∀ y ∈ t.elems, y.1 < n) →
    (rebuildAtS τ n path sh t st).1.elems = t.elems ∧
    (rebuildAtS τ n path sh t st).1.noneCount ≤ t.noneCount ∧
    (t = .leaf none → (rebuildAtS τ n path sh t st).1 = .leaf none) ∧
    PTrue τ n (rebuildAtS τ n path sh t st).1 (rebuildAtS τ n path sh t st).2
  | [], sh, t, st, hP, hnd, _, hlt => by
    simp only [rebuildAtS]
    split_ifs with hs
    · obtain ⟨e, -, -, -, hT⟩ := scBuild_ok τ n sh hs.symm hnd hlt
      have hne := scBuild_noEmpty τ n sh (L := t.elems) hs.symm
      refine ⟨e, by simp only [scState]; omega, fun ht => ?_, hT⟩
      subst ht; have := wsize_pos sh; simp at hs; omega
    · exact ⟨rfl, le_rfl, fun h => h, hP⟩
  | false :: _, _, .leaf _, _, hP, _, _, _ => ⟨rfl, le_rfl, fun h => h, hP⟩
  | true :: _, _, .leaf _, _, hP, _, _, _ => ⟨rfl, le_rfl, fun h => h, hP⟩
  | _ :: _, _, .node _ _, .leaf _ _, hP, _, _, _ => hP.elim
  | false :: p, sh, .node a b, .node φ μ sa sb, ⟨hK, hA, hB⟩, hnd, hord, hlt => by
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    obtain ⟨e, hc, -, hT⟩ := rebuildAtS_true τ n p sh a sa hA hnd2.1 (ordered_node.1 hord).1
      (fun y hy => hlt y (by simp [hy]))
    simp only [rebuildAtS, ETree.elems_node, ETree.noneCount, reduceCtorEq, false_implies,
      true_and]
    refine ⟨by rw [e], by omega, ?_, hT, hB⟩
    have e' : (ETree.node (rebuildAtS τ n p sh a sa).1 b).pos = (ETree.node a b).pos := by
      simp [ETree.pos, e]
    rw [e']; exact hK
  | true :: p, sh, .node a b, .node φ μ sa sb, ⟨hK, hA, hB⟩, hnd, hord, hlt => by
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    obtain ⟨e, hc, -, hT⟩ := rebuildAtS_true τ n p sh b sb hB hnd2.2.1 (ordered_node.1 hord).2.1
      (fun y hy => hlt y (by simp [hy]))
    simp only [rebuildAtS, ETree.elems_node, ETree.noneCount, reduceCtorEq, false_implies,
      true_and]
    refine ⟨by rw [e], by omega, ?_, hA, hT⟩
    have e' : (ETree.node a (rebuildAtS τ n p sh b sb).1).pos = (ETree.node a b).pos := by
      simp [ETree.pos, e]
    rw [e']; exact hK

/-- **A static rebuild keeps TT's invariant**, at any path, into any shape. -/
theorem rebuildS_inv (τ : ℕ) {A : Arr} (p : List Bool) (sh : WTree) {ts : TState}
    (h : DynInv τ A ts) : DynInv τ A (rebuildAtS τ A.length p sh ts.1 ts.2) := by
  obtain ⟨hnd, -, hlt⟩ := dynInv_facts h
  obtain ⟨hord, hcl, he, hP⟩ := h
  obtain ⟨e, hc, hl, hT⟩ := rebuildAtS_true τ A.length p sh ts.1 ts.2 hP hnd hord hlt
  refine ⟨?_, ?_, by rw [e, he], hT⟩
  · unfold ETree.Ordered; rw [e]; exact hord
  · rcases hcl with h0 | h0
    · exact Or.inl (hl h0)
    · right; unfold ETree.NoEmpty at h0 ⊢; omega

/-- **The static initial build is correct.** -/
theorem ttDynInitS_inv (τ : ℕ) (A : Arr) : DynInv τ A (ttDynInitS τ A) := by
  unfold ttDynInitS
  have hP := pts_pairwise A 0 (A.length - 1)
  have hperm := List.perm_insertionSort (fun p q : Pt => key p ≤ key q) (pts A 0 (A.length - 1))
  split_ifs with h0
  · exact ⟨by simp [ETree.Ordered], Or.inl rfl, by rw [h0]; rfl, leafS_true τ _ none⟩
  · have hlen : 1 ≤ (keySort (pts A 0 (A.length - 1))).length := by
      rcases hk : keySort (pts A 0 (A.length - 1)) with _ | ⟨q, L⟩
      · exact absurd hk h0
      · simp
    have hsz := (balW_size _ hlen).symm
    obtain ⟨e, -, -, -, hT⟩ := scBuild_ok τ A.length _ hsz
      ((hperm.map _).nodup_iff.2 (nodup_fst_of_strict hP))
      (fun y hy => lt_of_get_some (kt_mem_pts.1 (hperm.mem_iff.1 hy)).2.2)
    have hne := scBuild_noEmpty τ A.length _ hsz
    exact ⟨by unfold ETree.Ordered scState; rw [e]; exact keySort_strict hP, Or.inr hne, e, hT⟩

/-- **Any run with static rebuilds is correct**: assignments (TT's own procedure) and static
rebuilds in any order keep the structure correct for the current array. -/
theorem ttDynS_true (τ : ℕ) : ∀ (es : List DynEv) (A : Arr) (ts : TState), DynInv τ A ts →
    (ttDynRunS τ A ts es).1 = opsApply A (dynOps es) ∧
      DynInv τ (opsApply A (dynOps es)) (ttDynRunS τ A ts es).2
  | [], _, _, h => ⟨rfl, h⟩
  | .asg op :: es, A, ts, h => ttDynS_true τ es (A.set op.1 op.2) _ (ttDynStep_inv τ A op ts h).1
  | .rb p sh :: es, A, _, h => ttDynS_true τ es A _ (rebuildS_inv τ p sh h)

/-- From the static initial build, after any run with static rebuilds, the root count answers. -/
theorem ttDynS_run_query (τ : ℕ) (a₀ : Arr) (es : List DynEv) (l : ℕ) {r : ℕ}
    (hr : r < a₀.length) :
    ttDynQuery (ttDynRunS τ a₀ (ttDynInitS τ a₀) es).2 l r =
      min (rangeLis (opsApply a₀ (dynOps es)) l r) τ := by
  obtain ⟨-, h⟩ := ttDynS_true τ es a₀ _ (ttDynInitS_inv τ a₀)
  exact ttDyn_query τ h l (by rw [length_opsApply]; exact hr)

/-- The static initial build's count (SO model): `≤ 476 m (⌊log₂ m⌋+1)³` for `m` present
elements, independent of `τ`. -/
theorem ttDynInitS_cost (τ : ℕ) (A : Arr) (hm : 1 ≤ (keySort (pts A 0 (A.length - 1))).length) :
    (scBuild τ A.length (balW (keySort (pts A 0 (A.length - 1))).length)
      (keySort (pts A 0 (A.length - 1)))).2 ≤
      476 * (keySort (pts A 0 (A.length - 1))).length *
        (Nat.log 2 (keySort (pts A 0 (A.length - 1))).length + 1) ^ 3 :=
  scBuild_balW_cost τ A.length _ hm

/-- One static rebuild of a subtree with elements `L` into a shape `sh` with `|L|` leaves. -/
theorem rebuildS_cost (τ n : ℕ) (sh : WTree) (L : List Pt) (hsz : sh.size = L.length) :
    (scBuild τ n sh L).2 ≤
      119 * (Nat.log 2 L.length + 1) ^ 2 * (L.length * (sh.depth + 1) + 2 * L.length) := by
  have := scBuild_cost τ n sh L (Λ := Nat.log 2 L.length + 1) le_rfl
  rw [hsz] at this
  omega

end RangeLIS
