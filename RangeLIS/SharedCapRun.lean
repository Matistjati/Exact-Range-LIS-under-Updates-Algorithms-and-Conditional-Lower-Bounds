import RangeLIS.SharedCapTree
import RangeLIS.StaticCapRun

/-!
# TT runs with the shared static build

`StaticCapRun`'s definitions with `shBuild` in place of `scBuild`: `shState`, `rebuildAtSh`,
`ttDynInitSh`, `ttDynRunSh` (trusted). Under TT's invariant they equal the `StaticCapRun` versions
(`rebuildAtSh_eq`, `ttDynInitSh_eq`, `ttDynRunSh_eq`; the key-order and distinctness hypotheses of
`shBuild_eq_scBuild` come from `Ordered` and `DynInv`), so `ttDynS_run_query` transfers:
`ttDynSh_run_query`. Adopted from AGENT_REVIEW25's witness W3 (S2).
-/

namespace RangeLIS

def shState (τ n : ℕ) (sh : WTree) (L : List Pt) : TState := (shBuild τ n sh L).1

def rebuildAtSh (τ n : ℕ) : List Bool → WTree → ETree → STree → TState
  | [], sh, t, st => if sh.size = t.elems.length then shState τ n sh t.elems else (t, st)
  | false :: p, sh, .node a b, .node φ μ sa sb =>
      (.node (rebuildAtSh τ n p sh a sa).1 b, .node φ μ (rebuildAtSh τ n p sh a sa).2 sb)
  | true :: p, sh, .node a b, .node φ μ sa sb =>
      (.node a (rebuildAtSh τ n p sh b sb).1, .node φ μ sa (rebuildAtSh τ n p sh b sb).2)
  | _ :: _, _, t, st => (t, st)

def ttDynInitSh (τ : ℕ) (A : Arr) : TState :=
  if keySort (pts A 0 (A.length - 1)) = [] then (.leaf none, leafS τ A.length none)
  else shState τ A.length (balW (keySort (pts A 0 (A.length - 1))).length)
    (keySort (pts A 0 (A.length - 1)))

def ttDynRunSh (τ : ℕ) : Arr → TState → List DynEv → Arr × TState
  | A, ts, [] => (A, ts)
  | A, ts, .asg op :: es => ttDynRunSh τ (A.set op.1 op.2) (ttDynStep τ A op ts) es
  | A, ts, .rb p sh :: es => ttDynRunSh τ A (rebuildAtSh τ A.length p sh ts.1 ts.2) es

theorem rebuildAtSh_eq (τ n : ℕ) : ∀ (path : List Bool) (sh : WTree) (t : ETree) (st : STree),
    (t.elems.map Prod.fst).Nodup → t.Ordered → (∀ y ∈ t.elems, y.1 < n) →
    rebuildAtSh τ n path sh t st = rebuildAtS τ n path sh t st
  | [], sh, t, st, hnd, hord, hlt => by
    simp only [rebuildAtSh, rebuildAtS]
    split_ifs with hs
    · simp only [shState, scState]
      exact shBuild_eq_scBuild τ n sh hs.symm hnd hord hlt
    · rfl
  | false :: _, _, .leaf _, _, _, _, _ => by simp [rebuildAtSh, rebuildAtS]
  | true :: _, _, .leaf _, _, _, _, _ => by simp [rebuildAtSh, rebuildAtS]
  | _ :: _, _, .node _ _, .leaf _ _, _, _, _ => by
    rename_i b _ _ _ _ _; cases b <;> simp [rebuildAtSh, rebuildAtS]
  | false :: p, sh, .node a b, .node φ μ sa sb, hnd, hord, hlt => by
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    have e := rebuildAtSh_eq τ n p sh a sa hnd2.1 (ordered_node.1 hord).1
      (fun y hy => hlt y (by simp [hy]))
    simp only [rebuildAtSh, rebuildAtS, e]
  | true :: p, sh, .node a b, .node φ μ sa sb, hnd, hord, hlt => by
    have hnd2 := hnd
    simp only [ETree.elems_node, List.map_append, List.nodup_append] at hnd2
    have e := rebuildAtSh_eq τ n p sh b sb hnd2.2.1 (ordered_node.1 hord).2.1
      (fun y hy => hlt y (by simp [hy]))
    simp only [rebuildAtSh, rebuildAtS, e]

theorem ttDynInitSh_eq (τ : ℕ) (A : Arr) : ttDynInitSh τ A = ttDynInitS τ A := by
  unfold ttDynInitSh ttDynInitS
  have hP := pts_pairwise A 0 (A.length - 1)
  have hperm := List.perm_insertionSort (fun p q : Pt => key p ≤ key q) (pts A 0 (A.length - 1))
  split_ifs with h0
  · rfl
  · have hlen : 1 ≤ (keySort (pts A 0 (A.length - 1))).length := by
      rcases hk : keySort (pts A 0 (A.length - 1)) with _ | ⟨q, L⟩
      · exact absurd hk h0
      · simp
    simp only [shState, scState]
    exact shBuild_eq_scBuild τ A.length _ (balW_size _ hlen).symm
      ((hperm.map _).nodup_iff.2 (nodup_fst_of_strict hP)) (keySort_strict hP)
      (fun y hy => lt_of_get_some (kt_mem_pts.1 (hperm.mem_iff.1 hy)).2.2)

theorem ttDynRunSh_eq (τ : ℕ) : ∀ (es : List DynEv) (A : Arr) (ts : TState), DynInv τ A ts →
    ttDynRunSh τ A ts es = ttDynRunS τ A ts es
  | [], _, _, _ => rfl
  | .asg op :: es, A, ts, h => by
    simp only [ttDynRunSh, ttDynRunS]
    exact ttDynRunSh_eq τ es _ _ (ttDynStep_inv τ A op ts h).1
  | .rb p sh :: es, A, ts, h => by
    obtain ⟨hnd, -, hlt⟩ := dynInv_facts h
    have e := rebuildAtSh_eq τ A.length p sh ts.1 ts.2 hnd h.1 hlt
    simp only [ttDynRunSh, ttDynRunS, e]
    exact ttDynRunSh_eq τ es _ _ (rebuildS_inv τ p sh h)

/-- The run theorem with the SHARED build substituted everywhere. -/
theorem ttDynSh_run_query (τ : ℕ) (a₀ : Arr) (es : List DynEv) (l : ℕ) {r : ℕ}
    (hr : r < a₀.length) :
    ttDynQuery (ttDynRunSh τ a₀ (ttDynInitSh τ a₀) es).2 l r =
      min (rangeLis (opsApply a₀ (dynOps es)) l r) τ := by
  rw [ttDynInitSh_eq, ttDynRunSh_eq τ es a₀ _ (ttDynInitS_inv τ a₀)]
  exact ttDynS_run_query τ a₀ es l hr

end RangeLIS
