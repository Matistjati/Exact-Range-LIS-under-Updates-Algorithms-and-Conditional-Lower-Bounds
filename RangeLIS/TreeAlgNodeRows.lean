import RangeLIS.TreeAlgNodeCols

/-!
# One node of a phase: the searched rows and the unmatched columns

Proofs about `newRows` and `newUnm` (`TreeAlgDefs.lean`). `F` is a counted oracle, exact for the windows after the
phase.
* `newRows_val`: for a list of different rows `s ≤ k` whose new death is at least `k`, `newRows` replaces their
  deaths in the store by the new ones and leaves the others as they were. `optD φ s` is the stored form of a death.
* `newUnm_val`: `newUnm` keeps the unmatched ones among the listed columns.
* `newRows_cost`, `newUnm_cost`: the steps.
-/

namespace RangeLIS.TreeAlg.Node

open Steps SqrtAlg DynLIS

variable {n k : ℕ} {C : ℕ → ℕ → ℕ} {F : ℕ → ℕ → Steps ℕ}

/-- The death of row `s` as it is stored: a row that dies at itself has no point. -/
def optD (φ : ℕ → ℕ) (s : ℕ) : Option ℕ := if s < φ s then some (φ s) else none

/-- The test of the search in `newRows`. -/
def rowP (F : ℕ → ℕ → Steps ℕ) (s b : ℕ) : Steps Bool := do
  let x ← F (s - 1) b
  let y ← F s b
  return decide (x ≤ y)

theorem newRows_cons (s : ℕ) (o : Option ℕ) (es : List (ℕ × Option ℕ)) (t : XT) :
    newRows n k F ((s, o) :: es) t = (do
      tick
      let d ← searchS (rowP F s) k (n + 1)
      let t' ← moveX (n + 2) n s o d t
      newRows n k F es t') := rfl

/-- The new death of one row. -/
theorem rowP_search (hC : KWin n C) (hF : ∀ a b, a ≤ b → b ≤ n → (F a b).val = C a b) {s : ℕ} (h1 : 1 ≤ s)
    (hs : s ≤ k) (hk : k ≤ kPhi C n s) : (searchS (rowP F s) k (n + 1)).val = kPhi C n s := by
  rw [searchS_val]
  refine bsearch_eq_of_iff _ hk (kPhi_le_succ _ _ _) fun x hx1 hx2 => ?_
  simp only [rowP, val_bind, val_pure, hF (s - 1) x (by omega) (by omega), hF s x (by omega) (by omega),
    decide_eq_true_iff]
  rw [← not_lt, ← kPhi_lt_iff hC h1 (by omega) (by omega), not_lt]

theorem optD_update {φ : ℕ → ℕ} {s d : ℕ} {ss : List ℕ} (h : s ∉ ss) :
    ss.map (fun r => (r, optD (Function.update φ s d) r)) = ss.map (fun r => (r, optD φ r)) :=
  List.map_congr_left fun r hr => by
    have : r ≠ s := fun e => h (e ▸ hr)
    simp only [optD, Function.update_of_ne this]

theorem update_le {φ : ℕ → ℕ} {s d : ℕ} (hφ : ∀ r, 1 ≤ r → r ≤ n → φ r ≤ n + 1) (hd : d ≤ n + 1) :
    ∀ r, 1 ≤ r → r ≤ n → Function.update φ s d r ≤ n + 1 := fun r h1 h2 => by
  by_cases e : r = s
  · subst e; rw [Function.update_self]; exact hd
  · rw [Function.update_of_ne e]; exact hφ r h1 h2

/-- The deaths after the rows `ss` were searched. -/
def mixD (ss : List ℕ) (ψ φ : ℕ → ℕ) (s : ℕ) : ℕ := if s ∈ ss then ψ s else φ s

/-- **The rows.** The deaths of the listed rows are replaced by the new ones. -/
theorem newRows_val (hC : KWin n C) (hF : ∀ a b, a ≤ b → b ≤ n → (F a b).val = C a b) (hkn : k ≤ n) :
    ∀ (ss : List ℕ) (φ : ℕ → ℕ) (t : XT), ss.Nodup → (∀ s ∈ ss, 1 ≤ s ∧ s ≤ k ∧ k ≤ kPhi C n s) →
      XOK (n + 2) φ t 1 n → (∀ s, 1 ≤ s → s ≤ n → φ s ≤ n + 1) →
      XOK (n + 2) (mixD ss (kPhi C n) φ) (newRows n k F (ss.map (fun s => (s, optD φ s))) t).val 1 n
  | [], φ, t, _, _, h, _ => XOK_congr h fun s _ _ => by simp [mixD]
  | s :: ss, φ, t, hnd, hss, h, hφ => by
    obtain ⟨hs, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2, h3⟩ := hss s (by simp)
    have hd := kPhi_le_succ C n s
    have hm := (moveX_spec h hφ h1 (h2.trans hkn) hd).1
    rw [List.map_cons, newRows_cons]
    simp only [val_bind, rowP_search hC hF h1 h2 h3]
    rw [← optD_update (φ := φ) (d := kPhi C n s) hs]
    refine XOK_congr (newRows_val hC hF hkn ss _ _ hnd' (fun r hr => hss r (by simp [hr])) hm
      (update_le hφ hd)) fun r _ _ => ?_
    simp only [mixD, List.mem_cons]
    by_cases e : r = s
    · subst e; simp [hs]
    · simp [e]

theorem newRows_cost {w : ℕ} (hC : KWin n C) (hF : ∀ a b, a ≤ b → b ≤ n → (F a b).val = C a b)
    (hc : ∀ a b, b ≤ n → (F a b).cost ≤ w) (hkn : k ≤ n) :
    ∀ (ss : List ℕ) (φ : ℕ → ℕ) (t : XT), ss.Nodup → (∀ s ∈ ss, 1 ≤ s ∧ s ≤ k ∧ k ≤ kPhi C n s) →
      XOK (n + 2) φ t 1 n → (∀ s, 1 ≤ s → s ≤ n → φ s ≤ n + 1) →
      (newRows n k F (ss.map (fun s => (s, optD φ s))) t).cost ≤
        ss.length * (lgn n * (2 * w + 1) + cMove * lgn n ^ 2 + 2) + 1
  | [], φ, t, _, _, h, _ => by simp [newRows]
  | s :: ss, φ, t, hnd, hss, h, hφ => by
    obtain ⟨hs, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2, h3⟩ := hss s (by simp)
    have hd := kPhi_le_succ C n s
    obtain ⟨hm, hm'⟩ := moveX_spec h hφ h1 (h2.trans hkn) hd
    have c1 : (searchS (rowP F s) k (n + 1)).cost ≤ lgn n * (2 * w + 1) + 1 := by
      refine searchS_cost_le _ _ _ fun b _ hb => ?_
      have a1 := hc (s - 1) b (by omega)
      have a2 := hc s b (by omega)
      simp only [rowP, cost_bind, cost_pure]
      omega
    have ih := newRows_cost hC hF hc hkn ss _ _ hnd' (fun r hr => hss r (by simp [hr])) hm (update_le hφ hd)
    rw [optD_update hs] at ih
    rw [List.map_cons, newRows_cons, List.length_cons, Nat.add_one_mul]
    simp only [cost_bind, cost_tick, rowP_search hC hF h1 h2 h3]
    change _ + (_ + ((moveX (n + 2) n s (optD φ s) (kPhi C n s) t).cost + _)) ≤ _
    simp only [optD] at ih ⊢
    omega

/-! ### The unmatched columns -/

theorem newUnm_val (hF : ∀ a b, a ≤ b → b ≤ n → (F a b).val = C a b) :
    ∀ l : List ℕ, (∀ r ∈ l, r ≤ n) → (newUnm F l).val = l.filter (fun r => decide (C 0 (r - 1) < C 0 r))
  | [], _ => rfl
  | r :: l, h => by
    have hr := h r (by simp)
    simp only [newUnm, val_bind, val_pure, newUnm_val hF l fun x hx => h x (by simp [hx]),
      hF 0 (r - 1) (by omega) (by omega), hF 0 r (by omega) hr, List.filter_cons, decide_eq_true_eq]

theorem newUnm_cost {w : ℕ} (hc : ∀ a b, b ≤ n → (F a b).cost ≤ w) :
    ∀ l : List ℕ, (∀ r ∈ l, r ≤ n) → (newUnm F l).cost ≤ l.length * (2 * w + 1) + 1
  | [], _ => by simp [newUnm]
  | r :: l, h => by
    have hr := h r (by simp)
    have a1 := hc 0 (r - 1) (by omega)
    have a2 := hc 0 r hr
    have ih := newUnm_cost hc l fun x hx => h x (by simp [hx])
    simp only [newUnm, cost_bind, cost_tick, cost_pure]
    rw [List.length_cons, Nat.add_one_mul]
    omega

end RangeLIS.TreeAlg.Node
