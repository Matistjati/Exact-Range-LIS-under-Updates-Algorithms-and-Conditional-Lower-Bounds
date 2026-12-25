import DynLIS.CostPrims
import DynLIS.PBST

/-!
# Counted searches on `Ordnode ℤ`: results and costs (P19, part 1)

Proofs about `rankC`, `firstC`, `lastC`, `minC`, `maxC` of `CostPrims.lean`: each computes
its `Finset` specification on a valid tree (the two searches when the predicate is monotone
on the elements `≥ lo`), visiting at most `hgt t + 1` nodes and evaluating the predicate at
most `hgt t` times.

**The statements below are the interface fixed by PLAN.md §9; do not change them** (other
files are written against them). Add helper lemmas freely.
-/

namespace DynLIS

open _root_.Ordnode

/-- Elements of a subtree are elements of the tree. -/
theorem tset_left_sub (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    tset l ⊆ tset (Ordnode.node s l y r) := by
  rw [tset_node]; exact Finset.subset_union_left

theorem tset_right_sub (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    tset r ⊆ tset (Ordnode.node s l y r) := by
  rw [tset_node]; exact (Finset.subset_insert _ _).trans Finset.subset_union_right

theorem mem_tset_node_self (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    y ∈ tset (Ordnode.node s l y r) := by
  rw [tset_node]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

/-- On a sized, ordered tree the stored size is the number of distinct elements. -/
theorem size_eq_card_tset : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ},
    Bounded t o₁ o₂ → Sized t → size t = (tset t).card
  | .nil, _, _, _, _ => rfl
  | .node s l y r, _, _, h, hs => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    rw [hs.size_eq, size_eq_card_tset h.1 hs.2.1, size_eq_card_tset h.2 hs.2.2, tset_node,
      Finset.card_union_of_disjoint, Finset.card_insert_of_notMem fun hy => lt_irrefl y (gt_r y hy)]
    · omega
    · rw [Finset.disjoint_left]
      intro a ha ha'
      rcases Finset.mem_insert.1 ha' with rfl | ha'
      · exact lt_irrefl a (lt_l a ha)
      · exact lt_asymm (lt_l a ha) (gt_r a ha')

theorem rankC_fst_aux (u : ℤ) : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ},
    Bounded t o₁ o₂ → Sized t → (rankC u t).1 = ((tset t).filter (· ≤ u)).card
  | .nil, _, _, _, _ => rfl
  | .node s l y r, _, _, h, hs => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    simp only [rankC]
    split_ifs with hyu
    · have hl : (tset l).filter (· ≤ u) = tset l :=
        Finset.filter_true_of_mem fun a ha => (lt_l a ha).le.trans hyu
      rw [rankC_fst_aux u h.2 hs.2.2, size_eq_card_tset h.1 hs.2.1, tset_node,
        Finset.filter_union, Finset.filter_insert, ite_eq_left hyu, hl, Finset.card_union_of_disjoint,
        Finset.card_insert_of_notMem fun hy => lt_irrefl y (gt_r y (Finset.mem_filter.1 hy).1)]
      · omega
      · rw [Finset.disjoint_left]
        intro a ha ha'
        rcases Finset.mem_insert.1 ha' with rfl | ha'
        · exact lt_irrefl a (lt_l a ha)
        · exact lt_asymm (lt_l a ha) (gt_r a (Finset.mem_filter.1 ha').1)
    · have hr : (tset r).filter (· ≤ u) = ∅ := Finset.filter_eq_empty_iff.2 fun a ha h' =>
        hyu ((gt_r a ha).le.trans h')
      rw [rankC_fst_aux u h.1 hs.2.1, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right hyu, hr, Finset.union_empty]

theorem rankC_fst {t : Ordnode ℤ} (h : Valid t) (u : ℤ) :
    (rankC u t).1 = ((tset t).filter (· ≤ u)).card :=
  rankC_fst_aux u h.ord h.sz

theorem rankC_cost (u : ℤ) (t : Ordnode ℤ) : (rankC u t).2 ≤ hgt t + 1 := by
  induction t with
  | nil => simp [rankC, hgt]
  | node s l y r ihl ihr =>
    simp only [rankC, hgt]
    split_ifs <;> simp only <;> omega

theorem firstC_fst_aux (p : ℤ → Bool × ℕ) (lo : ℤ) :
    ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ}, Bounded t o₁ o₂ →
    (∀ x ∈ tset t, ∀ y ∈ tset t, lo ≤ x → x ≤ y → (p x).1 = true → (p y).1 = true) →
    (firstC p lo t).1 = ((tset t).filter (fun x => lo ≤ x ∧ (p x).1 = true)).min
  | .nil, _, _, _, _ => by simp [firstC, tset_nil]
  | .node s l y r, _, _, h, hp => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    have hpl : ∀ x ∈ tset l, ∀ y ∈ tset l, lo ≤ x → x ≤ y → (p x).1 = true → (p y).1 = true :=
      fun x hx z hz => hp x (tset_left_sub s l y r hx) z (tset_left_sub s l y r hz)
    have hpr : ∀ x ∈ tset r, ∀ y ∈ tset r, lo ≤ x → x ≤ y → (p x).1 = true → (p y).1 = true :=
      fun x hx z hz => hp x (tset_right_sub s l y r hx) z (tset_right_sub s l y r hz)
    simp only [firstC]
    split_ifs with hylo hpy
    · have hl : (tset l).filter (fun x => lo ≤ x ∧ (p x).1 = true) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun a ha h' => absurd ((lt_l a ha).trans hylo) (not_lt.2 h'.1)
      rw [firstC_fst_aux p lo h.2 hpr, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right (fun h' => absurd h'.1 (not_le.2 hylo)), hl, Finset.empty_union]
    · have hlo : lo ≤ y := not_lt.1 hylo
      rw [firstC_fst_aux p lo h.1 hpl, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_left ⟨hlo, hpy⟩, Finset.min_union, Finset.min_insert]
      have h1 : (y : WithTop ℤ) ≤ ((tset r).filter (fun x => lo ≤ x ∧ (p x).1 = true)).min :=
        Finset.le_min fun a ha =>
          WithTop.coe_le_coe.2 (le_of_lt (gt_r a (Finset.mem_filter.1 ha).1))
      rw [min_eq_left h1]
    · have hlo : lo ≤ y := not_lt.1 hylo
      have hl : (tset l).filter (fun x => lo ≤ x ∧ (p x).1 = true) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun a ha h' => hpy
          (hp a (tset_left_sub s l y r ha) y (mem_tset_node_self s l y r) h'.1
            (lt_l a ha).le h'.2)
      rw [firstC_fst_aux p lo h.2 hpr, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right (fun h' => hpy h'.2), hl, Finset.empty_union]

theorem firstC_fst (p : ℤ → Bool × ℕ) (lo : ℤ) {t : Ordnode ℤ} (h : Valid t)
    (hp : ∀ x ∈ tset t, ∀ y ∈ tset t, lo ≤ x → x ≤ y → (p x).1 = true → (p y).1 = true) :
    (firstC p lo t).1 = ((tset t).filter (fun x => lo ≤ x ∧ (p x).1 = true)).min :=
  firstC_fst_aux p lo h.ord hp

theorem firstC_cost (p : ℤ → Bool × ℕ) (lo : ℤ) (C : ℕ) (t : Ordnode ℤ)
    (hC : ∀ x ∈ tset t, (p x).2 ≤ C) : (firstC p lo t).2 ≤ (hgt t + 1) * (C + 1) := by
  induction t with
  | nil => simp [firstC, hgt]
  | node s l y r ihl ihr =>
    have hl := ihl fun x hx => hC x (tset_left_sub s l y r hx)
    have hr := ihr fun x hx => hC x (tset_right_sub s l y r hx)
    have hy := hC y (mem_tset_node_self s l y r)
    have hml : (hgt l + 1) * (C + 1) + C + 1 ≤ (hgt (.node s l y r) + 1) * (C + 1) := by
      simp only [hgt]
      have : hgt l + 2 ≤ max (hgt l) (hgt r) + 1 + 1 := by omega
      nlinarith
    have hmr : (hgt r + 1) * (C + 1) + C + 1 ≤ (hgt (.node s l y r) + 1) * (C + 1) := by
      simp only [hgt]
      have : hgt r + 2 ≤ max (hgt l) (hgt r) + 1 + 1 := by omega
      nlinarith
    simp only [firstC]
    split_ifs <;> simp only <;> omega

theorem lastC_fst_aux (p : ℤ → Bool × ℕ) (lo : ℤ) :
    ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ}, Bounded t o₁ o₂ →
    (∀ x ∈ tset t, ∀ y ∈ tset t, lo ≤ x → x ≤ y → (p y).1 = true → (p x).1 = true) →
    (lastC p lo t).1 = ((tset t).filter (fun x => lo ≤ x ∧ (p x).1 = true)).max
  | .nil, _, _, _, _ => by simp [lastC, tset_nil]
  | .node s l y r, _, _, h, hp => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    have hpl : ∀ x ∈ tset l, ∀ y ∈ tset l, lo ≤ x → x ≤ y → (p y).1 = true → (p x).1 = true :=
      fun x hx z hz => hp x (tset_left_sub s l y r hx) z (tset_left_sub s l y r hz)
    have hpr : ∀ x ∈ tset r, ∀ y ∈ tset r, lo ≤ x → x ≤ y → (p y).1 = true → (p x).1 = true :=
      fun x hx z hz => hp x (tset_right_sub s l y r hx) z (tset_right_sub s l y r hz)
    simp only [lastC]
    split_ifs with hylo hpy
    · have hl : (tset l).filter (fun x => lo ≤ x ∧ (p x).1 = true) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun a ha h' => absurd ((lt_l a ha).trans hylo) (not_lt.2 h'.1)
      rw [lastC_fst_aux p lo h.2 hpr, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right (fun h' => absurd h'.1 (not_le.2 hylo)), hl, Finset.empty_union]
    · have hlo : lo ≤ y := not_lt.1 hylo
      rw [lastC_fst_aux p lo h.2 hpr, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_left ⟨hlo, hpy⟩, Finset.max_union, Finset.max_insert]
      have h1 : ((tset l).filter (fun x => lo ≤ x ∧ (p x).1 = true)).max ≤ (y : WithBot ℤ) :=
        Finset.max_le fun a ha =>
          WithBot.coe_le_coe.2 (le_of_lt (lt_l a (Finset.mem_filter.1 ha).1))
      rw [max_eq_right (h1.trans (le_max_left _ _)), max_comm]
    · have hlo : lo ≤ y := not_lt.1 hylo
      have hr : (tset r).filter (fun x => lo ≤ x ∧ (p x).1 = true) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun a ha h' => hpy
          (hp y (mem_tset_node_self s l y r) a (tset_right_sub s l y r ha) hlo
            (gt_r a ha).le h'.2)
      rw [lastC_fst_aux p lo h.1 hpl, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right (fun h' => hpy h'.2), hr, Finset.union_empty]

theorem lastC_fst (p : ℤ → Bool × ℕ) (lo : ℤ) {t : Ordnode ℤ} (h : Valid t)
    (hp : ∀ x ∈ tset t, ∀ y ∈ tset t, lo ≤ x → x ≤ y → (p y).1 = true → (p x).1 = true) :
    (lastC p lo t).1 = ((tset t).filter (fun x => lo ≤ x ∧ (p x).1 = true)).max :=
  lastC_fst_aux p lo h.ord hp

theorem lastC_cost (p : ℤ → Bool × ℕ) (lo : ℤ) (C : ℕ) (t : Ordnode ℤ)
    (hC : ∀ x ∈ tset t, (p x).2 ≤ C) : (lastC p lo t).2 ≤ (hgt t + 1) * (C + 1) := by
  induction t with
  | nil => simp [lastC, hgt]
  | node s l y r ihl ihr =>
    have hl := ihl fun x hx => hC x (tset_left_sub s l y r hx)
    have hr := ihr fun x hx => hC x (tset_right_sub s l y r hx)
    have hy := hC y (mem_tset_node_self s l y r)
    have hml : (hgt l + 1) * (C + 1) + C + 1 ≤ (hgt (.node s l y r) + 1) * (C + 1) := by
      simp only [hgt]
      have : hgt l + 2 ≤ max (hgt l) (hgt r) + 1 + 1 := by omega
      nlinarith
    have hmr : (hgt r + 1) * (C + 1) + C + 1 ≤ (hgt (.node s l y r) + 1) * (C + 1) := by
      simp only [hgt]
      have : hgt r + 2 ≤ max (hgt l) (hgt r) + 1 + 1 := by omega
      nlinarith
    simp only [lastC]
    split_ifs <;> simp only <;> omega

theorem minC_fst_aux : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ},
    Bounded t o₁ o₂ → (minC t).1 = (tset t).min
  | .nil, _, _, _ => by simp [minC, tset_nil]
  | .node s l y r, _, _, h => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    simp only [minC]
    rw [minC_fst_aux h.1, tset_node, Finset.min_union, Finset.min_insert]
    have h1 : (y : WithTop ℤ) ≤ (tset r).min :=
      Finset.le_min fun a ha => WithTop.coe_le_coe.2 (gt_r a ha).le
    rw [min_eq_left h1]

theorem minC_fst {t : Ordnode ℤ} (h : Valid t) : (minC t).1 = (tset t).min :=
  minC_fst_aux h.ord

theorem minC_cost (t : Ordnode ℤ) : (minC t).2 ≤ hgt t + 1 := by
  induction t with
  | nil => simp [minC, hgt]
  | node s l y r ihl _ => simp only [minC, hgt]; omega

theorem maxC_fst_aux : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ},
    Bounded t o₁ o₂ → (maxC t).1 = (tset t).max
  | .nil, _, _, _ => by simp [maxC, tset_nil]
  | .node s l y r, _, _, h => by
    have lt_l := all_iff_tset.1 h.1.mem_lt
    simp only [maxC]
    rw [maxC_fst_aux h.2, tset_node, Finset.max_union, Finset.max_insert]
    have h1 : (tset l).max ≤ (y : WithBot ℤ) :=
      Finset.max_le fun a ha => WithBot.coe_le_coe.2 (lt_l a ha).le
    rw [max_eq_right (h1.trans (le_max_left _ _)), max_comm]

theorem maxC_fst {t : Ordnode ℤ} (h : Valid t) : (maxC t).1 = (tset t).max :=
  maxC_fst_aux h.ord

theorem maxC_cost (t : Ordnode ℤ) : (maxC t).2 ≤ hgt t + 1 := by
  induction t with
  | nil => simp [maxC, hgt]
  | node s l y r _ ihr => simp only [maxC, hgt]; omega

end DynLIS
