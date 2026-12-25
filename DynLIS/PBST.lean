import DynLIS.PathCopy
import DynLIS.Tails

/-!
# The persistent search tree: results and set semantics (P21, part 1)

Proofs about the counted operations of `PathCopy.lean`: each one's result is Mathlib's
(`insertC_fst`, `eraseC_fst`, …), so `Ordnode.insert.valid` / `Ordnode.erase.valid` apply;
the sets they hold (`tset_insert`, `tset_erase`, `succC_eq`). Mathlib proves validity only,
so the set semantics re-run its size bookkeeping (`insertWith.valid_aux`,
`Valid'.erase_aux`, `Valid'.glue`) with `All`.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### The counted operations compute Mathlib's -/

theorem insertC_fst (x : ℤ) : ∀ t : Ordnode ℤ, (insertC x t).1 = Ordnode.insert x t
  | .nil => rfl
  | .node sz l y r => by
    simp only [insertC, Ordnode.insert]
    cases cmpLE x y <;> simp [insertC_fst x l, insertC_fst x r]

theorem splitMinC_fst : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    (splitMinC l x r).1 = splitMin' l x r
  | .nil, _, _ => rfl
  | .node _ ll lx lr, x, r => by
    simp only [splitMinC, splitMin', splitMinC_fst ll lx lr]

theorem splitMaxC_fst : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    (splitMaxC l x r).1 = splitMax' l x r
  | _, _, .nil => rfl
  | l, x, .node _ rl rx rr => by
    simp only [splitMaxC, splitMax', splitMaxC_fst rl rx rr]

theorem glueC_fst : ∀ l r : Ordnode ℤ, (glueC l r).1 = glue l r
  | .nil, _ => rfl
  | .node _ _ _ _, .nil => rfl
  | .node sl ll lx lr, .node sr rl rx rr => by
    simp only [glueC, glue]
    split_ifs <;> simp [splitMaxC_fst, splitMinC_fst]

theorem eraseC_fst (x : ℤ) : ∀ t : Ordnode ℤ, (eraseC x t).1 = Ordnode.erase x t
  | .nil => rfl
  | .node sz l y r => by
    simp only [eraseC, Ordnode.erase]
    cases cmpLE x y <;> simp [eraseC_fst x l, eraseC_fst x r, glueC_fst]

/-! ### `tset` -/

theorem mem_tset {x : ℤ} {t : Ordnode ℤ} : x ∈ tset t ↔ Emem x t := by
  rw [tset, List.mem_toFinset, emem_iff_mem_toList]

theorem tset_nil : tset Ordnode.nil = ∅ := rfl

theorem tset_ext_all {t t' : Ordnode ℤ} (h : ∀ P : ℤ → Prop, All P t' ↔ All P t) :
    tset t' = tset t := by
  ext x
  rw [mem_tset, mem_tset, emem_iff_all, emem_iff_all]
  exact forall_congr' fun P => by rw [h P]

/-- `All P t ↔ ∀ x ∈ tset t, P x`. -/
theorem all_iff_tset {P : ℤ → Prop} {t : Ordnode ℤ} : All P t ↔ ∀ x ∈ tset t, P x := by
  rw [all_iff_forall]
  exact forall_congr' fun x => by rw [mem_tset]

/-! ### Insertion -/

theorem all_insert_aux (x : ℤ) (P : ℤ → Prop) :
    ∀ {t : Ordnode ℤ} {o₁ o₂}, Valid' o₁ t o₂ → Bounded nil o₁ x → Bounded nil x o₂ →
      (All P (Ordnode.insert x t) ↔ P x ∧ All P t)
  | .nil, _, _, _, _, _ => by simp [Ordnode.insert, Ordnode.singleton, All]
  | .node sz l y r, o₁, o₂, h, bl, br => by
    rw [Ordnode.insert, cmpLE]
    split_ifs with h1 h2
    · have : x = y := le_antisymm h1 h2
      subst this
      simp only [All]
      tauto
    · have hxy : x < y := lt_of_le_not_ge h1 h2
      have hl := h.left
      obtain ⟨vl, e⟩ := insertWith.valid_aux (fun _ => x) x (fun _ _ => ⟨le_rfl, le_rfl⟩)
        hl bl hxy
      rw [← insert_eq_insertWith] at vl e
      have IH := all_insert_aux x P hl bl hxy
      simp only
      rw [all_balanceL vl.3 h.right.3 vl.2 h.right.2 (Or.inl ⟨_, e, h.3.1⟩), IH]
      simp only [All]
      tauto
    · have hxy : y < x := lt_of_not_ge h1
      have hr := h.right
      obtain ⟨vr, e⟩ := insertWith.valid_aux (fun _ => x) x (fun _ _ => ⟨le_rfl, le_rfl⟩)
        hr hxy br
      rw [← insert_eq_insertWith] at vr e
      have IH := all_insert_aux x P hr hxy br
      simp only
      rw [all_balanceR h.left.3 vr.3 h.left.2 vr.2 (Or.inr ⟨_, e, h.3.1⟩), IH]
      simp only [All]
      tauto

theorem tset_insert {t : Ordnode ℤ} (h : Valid t) (x : ℤ) :
    tset (Ordnode.insert x t) = insert x (tset t) := by
  ext y
  rw [mem_tset, emem_iff_all, Finset.mem_insert, mem_tset, emem_iff_all]
  constructor
  · intro H
    by_contra hc
    push Not at hc
    obtain ⟨hyx, P, hP, hPy⟩ := hc
    have := H (fun z => z = x ∨ P z) ((all_insert_aux x _ h trivial trivial).2
      ⟨Or.inl rfl, hP.imp fun _ hz => Or.inr hz⟩)
    rcases this with h' | h'
    · exact hyx h'
    · exact hPy h'
  · intro H P hP
    have := (all_insert_aux x P h trivial trivial).1 hP
    rcases H with rfl | H
    · exact this.1
    · exact H P this.2

/-! ### Deletion -/

theorem all_eraseMax_aux (P : ℤ → Prop) {s l x r o₁ o₂}
    (H : Valid' o₁ (Ordnode.node s l x r) o₂) :
    (All P (eraseMax (node' l x r)) ∧ P (findMax' x r)) ↔ All P (node' l x r) := by
  have := H.2.eq_node'; rw [this] at H; clear this
  induction r generalizing l x o₁ with
  | nil => simp [eraseMax, findMax', All]
  | node rs rl rx rr _ IHrr =>
    have := H.2.2.2.eq_node'; rw [this] at H ⊢
    rcases Valid'.eraseMax_aux H.right with ⟨h, e⟩
    have IH := IHrr H.right
    simp only [eraseMax, findMax'] at IH ⊢
    rw [all_balanceL H.left.3 h.3 H.left.2 h.2 (Or.inr ⟨_, Or.inr e, H.3.1⟩)]
    simp only [all_node'] at IH ⊢
    tauto

theorem all_eraseMin_aux (P : ℤ → Prop) {s l x r o₁ o₂}
    (H : Valid' o₁ (Ordnode.node s l x r) o₂) :
    (All P (eraseMin (node' l x r)) ∧ P (findMin' l x)) ↔ All P (node' l x r) := by
  have := H.2.eq_node'; rw [this] at H; clear this
  induction l generalizing r x o₂ with
  | nil => simp [eraseMin, findMin', All, and_comm]
  | node ls ll lx lr IHll _ =>
    have := H.2.2.1.eq_node'; rw [this] at H ⊢
    rcases Valid'.eraseMin_aux H.left with ⟨h, e⟩
    have IH := IHll H.left
    simp only [eraseMin, findMin'] at IH ⊢
    rw [all_balanceR h.3 H.right.3 h.2 H.right.2 (Or.inl ⟨_, Or.inr e, H.3.1⟩)]
    simp only [all_node'] at IH ⊢
    tauto

theorem all_glue (P : ℤ → Prop) {l r : Ordnode ℤ} {x : ℤ} {o₁ o₂} (hl : Valid' o₁ l x)
    (hr : Valid' x r o₂) (bal : BalancedSz (size l) (size r)) :
    All P (glue l r) ↔ All P l ∧ All P r := by
  obtain - | ⟨ls, ll, lx, lr⟩ := l
  · simp [glue, All]
  obtain - | ⟨rs, rl, rx, rr⟩ := r
  · simp [glue, All]
  have hl' := hl.trans_right hr.1
  have hr' := hr.trans_left hl.1
  dsimp only [glue]
  split_ifs
  · rw [splitMax_eq (size ll + size lr + 1)]
    obtain ⟨v, e⟩ := Valid'.eraseMax_aux hl'
    have H : (∃ l', Raised (size (eraseMax (node' ll lx lr))) l' ∧
          BalancedSz l' (size (Ordnode.node rs rl rx rr))) ∨
        ∃ r', Raised r' (size (Ordnode.node rs rl rx rr)) ∧
          BalancedSz (size (eraseMax (node' ll lx lr))) r' := by
      refine Or.inl ⟨_, Or.inr e, ?_⟩
      rwa [hl.2.eq_node'] at bal
    simp only [hl.2.eq_node'] at *
    rw [all_balanceR v.3 hr.3 v.2 hr.2 H, ← all_eraseMax_aux P hl']
    tauto
  · rw [splitMin_eq (size rl + size rr + 1)]
    obtain ⟨v, e⟩ := Valid'.eraseMin_aux hr'
    have H : (∃ l', Raised l' (size (Ordnode.node ls ll lx lr)) ∧
          BalancedSz l' (size (eraseMin (node' rl rx rr)))) ∨
        ∃ r', Raised (size (eraseMin (node' rl rx rr))) r' ∧
          BalancedSz (size (Ordnode.node ls ll lx lr)) r' := by
      refine Or.inr ⟨_, Or.inr e, ?_⟩
      rwa [hr.2.eq_node'] at bal
    simp only [hr.2.eq_node'] at *
    rw [all_balanceL hl.3 v.3 hl.2 v.2 H, ← all_eraseMin_aux P hr']
    tauto

theorem all_ne_of_lt {P : ℤ → Prop} {t : Ordnode ℤ} {x : ℤ} (h : All (fun y => x < y) t) :
    All (fun y => y ≠ x → P y) t ↔ All P t := by
  rw [all_iff_forall, all_iff_forall]
  have h' := all_iff_forall.1 h
  exact forall_congr' fun y => imp_congr_right fun hy =>
    ⟨fun H => H (ne_of_gt (h' y hy)), fun H _ => H⟩

theorem all_ne_of_gt {P : ℤ → Prop} {t : Ordnode ℤ} {x : ℤ} (h : All (fun y => y < x) t) :
    All (fun y => y ≠ x → P y) t ↔ All P t := by
  rw [all_iff_forall, all_iff_forall]
  have h' := all_iff_forall.1 h
  exact forall_congr' fun y => imp_congr_right fun hy =>
    ⟨fun H => H (ne_of_lt (h' y hy)), fun H _ => H⟩

theorem all_erase_aux (x : ℤ) (P : ℤ → Prop) :
    ∀ {t : Ordnode ℤ} {o₁ o₂}, Valid' o₁ t o₂ →
      (All P (Ordnode.erase x t) ↔ All (fun y => y ≠ x → P y) t)
  | .nil, _, _, _ => by simp [Ordnode.erase, All]
  | .node sz l y r, o₁, o₂, h => by
    have gt_r : All (fun z => y < z) r := h.right.1.mem_gt
    have lt_l : All (fun z => z < y) l := h.left.1.mem_lt
    simp only [Ordnode.erase]
    rw [cmpLE]
    split_ifs with h1 h2
    · have : x = y := le_antisymm h1 h2
      subst this
      simp only
      rw [all_glue P h.left h.right h.bal.1]
      simp only [All, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and]
      rw [all_ne_of_gt lt_l, all_ne_of_lt gt_r]
    · have hxy : x < y := lt_of_le_not_ge h1 h2
      obtain ⟨vl, e⟩ := Valid'.erase_aux x h.left
      simp only
      rw [all_balanceR vl.3 h.right.3 vl.2 h.right.2 (Or.inl ⟨_, e, h.3.1⟩),
        all_erase_aux x P h.left]
      simp only [All]
      rw [all_ne_of_lt (gt_r.imp fun z hz => lt_trans hxy hz)]
      have : y ≠ x := ne_of_gt hxy
      tauto
    · have hxy : y < x := lt_of_not_ge h1
      obtain ⟨vr, e⟩ := Valid'.erase_aux x h.right
      simp only
      rw [all_balanceL h.left.3 vr.3 h.left.2 vr.2 (Or.inr ⟨_, e, h.3.1⟩),
        all_erase_aux x P h.right]
      simp only [All]
      rw [all_ne_of_gt (lt_l.imp fun z hz => lt_trans hz hxy)]
      have : y ≠ x := ne_of_lt hxy
      tauto

theorem tset_erase {t : Ordnode ℤ} (h : Valid t) (x : ℤ) :
    tset (Ordnode.erase x t) = (tset t).erase x := by
  ext y
  rw [mem_tset, emem_iff_all, Finset.mem_erase, mem_tset, emem_iff_all]
  constructor
  · intro H
    refine ⟨fun hyx => ?_, fun P hP => ?_⟩
    · have := H (fun z => z ≠ x) ((all_erase_aux x _ h).2 (all_iff_forall.2 fun _ _ h => h))
      exact this hyx
    · exact H P ((all_erase_aux x P h).2 (hP.imp fun z hz (_ : z ≠ x) => hz))
  · rintro ⟨hyx, H⟩ P hP
    exact H _ ((all_erase_aux x P h).1 hP) hyx

/-! ### Successor -/

theorem tset_node (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    tset (Ordnode.node s l y r) = tset l ∪ insert y (tset r) := by
  simp [tset, toList_node, List.toFinset_append]

theorem lt_top_of_bounded {t : Ordnode ℤ} {y : ℤ} {best : WithTop ℤ} (h : Bounded t (↑y) best) :
    (y : WithTop ℤ) < best := by
  induction best using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top y
  | coe b => exact WithTop.coe_lt_coe.2 h.to_lt

/-- `succC` finds `min {y ∈ t : z ≤ y}`, or `best` (an upper bound of `t`) if that is smaller. -/
theorem succC_fst (z : ℤ) : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {best : WithTop ℤ},
    Bounded t o₁ best → (succC z t best).1 = min (succ (tset t) z) best
  | .nil, _, best, _ => by simp [succC, succ, tset_nil]
  | .node s l y r, o₁, best, h => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    have hyb := lt_top_of_bounded h.2
    simp only [succC]
    split_ifs with hzy
    · rw [succC_fst z h.1, succ, succ, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_left hzy, Finset.min_union, Finset.min_insert]
      have h1 : (y : WithTop ℤ) ≤ ((tset r).filter (z ≤ ·)).min :=
        Finset.le_min fun a ha =>
          WithTop.coe_le_coe.2 (le_of_lt (gt_r a (Finset.mem_filter.1 ha).1))
      rw [min_eq_left h1, min_assoc, min_eq_left hyb.le]
    · have hl : (tset l).filter (z ≤ ·) = ∅ := Finset.filter_eq_empty_iff.2 fun a ha h' =>
        hzy (le_trans h' (le_of_lt (lt_l a ha)))
      rw [succC_fst z h.2, succ, succ, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right hzy, hl, Finset.empty_union]

theorem succC_eq {t : Ordnode ℤ} (h : Valid t) (z : ℤ) : (succC z t ⊤).1 = succ (tset t) z := by
  rw [succC_fst z h.1, min_top_right]

end DynLIS
