import RangeLIS.NlognIndelDefs
import RangeLIS.SqrtAlgSpace

/-!
# The nodes created for trees of tails: rules, and the two basic operations

Proofs. The rules for computing with `Tally`, and bounds for the steps of a replay (`replayS_cost`, `replayE`) and of a
change of one tree (`changeS_cost`, `chgE`), from the sizes of the trees alone.
-/

namespace RangeLIS

open Steps

namespace Tally

variable {α β : Type}

@[simp] theorem val_pure (a : α) : (pure a : Tally α).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a : Tally α).cost = 0 := rfl
@[simp] theorem made_pure (a : α) : (pure a : Tally α).made = 0 := rfl
@[simp] theorem val_bind (m : Tally α) (f : α → Tally β) : (m >>= f).val = (f m.val).val := rfl
@[simp] theorem cost_bind (m : Tally α) (f : α → Tally β) : (m >>= f).cost = m.cost + (f m.val).cost := rfl
@[simp] theorem made_bind (m : Tally α) (f : α → Tally β) : (m >>= f).made = m.made + (f m.val).made := rfl
@[simp] theorem val_plain (m : Steps α) : (plain m).val = m.val := rfl
@[simp] theorem cost_plain (m : Steps α) : (plain m).cost = m.cost := rfl
@[simp] theorem made_plain (m : Steps α) : (plain m).made = 0 := rfl
@[simp] theorem val_trees (m : Steps α) : (trees m).val = m.val := rfl
@[simp] theorem cost_trees (m : Steps α) : (trees m).cost = m.cost := rfl
@[simp] theorem made_trees (m : Steps α) : (trees m).made = 4 * m.cost := rfl
@[simp] theorem val_ite (c : Prop) [Decidable c] (a b : Tally α) :
    (if c then a else b).val = if c then a.val else b.val := by split_ifs <;> rfl
@[simp] theorem cost_ite (c : Prop) [Decidable c] (a b : Tally α) :
    (if c then a else b).cost = if c then a.cost else b.cost := by split_ifs <;> rfl
@[simp] theorem made_ite (c : Prop) [Decidable c] (a b : Tally α) :
    (if c then a else b).made = if c then a.made else b.made := by split_ifs <;> rfl

@[simp] theorem forget_pure (a : α) : forget (pure a) = pure a := rfl
@[simp] theorem forget_bind (m : Tally α) (f : α → Tally β) :
    forget (m >>= f) = forget m >>= fun a => forget (f a) := rfl
@[simp] theorem forget_plain (m : Steps α) : forget (plain m) = m := rfl
@[simp] theorem forget_trees (m : Steps α) : forget (trees m) = m := rfl
@[simp] theorem forget_ite (c : Prop) [Decidable c] (a b : Tally α) :
    forget (if c then a else b) = if c then forget a else forget b := by split_ifs <;> rfl

theorem val_of_forget {m : Tally α} {s : Steps α} (h : forget m = s) : m.val = s.val := congrArg Steps.val h
theorem cost_of_forget {m : Tally α} {s : Steps α} (h : forget m = s) : m.cost = s.cost := congrArg Steps.cost h

end Tally

namespace SqrtAlg

open DynLIS

/-- The steps of a replay of at most `b` values, for trees with at most `N` elements at the end. -/
def replayE (b N : ℕ) : ℕ := 3 * (b + b * (3 * (3 * Nat.log 2 (N + 1) + 9))) + 1

/-- A replay: the tree stays valid, has at most one more element for each value, and the steps are bounded. -/
theorem replayS_cost {l : List ℤ} {T : Ordnode ℤ} (hv : Ordnode.Valid T) (ev : List ℤ) {b N : ℕ} (hb : l.length ≤ b)
    (hN : Ordnode.size T + b ≤ N) :
    Ordnode.Valid (replayS l T ev).val.1 ∧ Ordnode.size (replayS l T ev).val.1 ≤ Ordnode.size T + b ∧
      (replayS l T ev).cost ≤ replayE b N := by
  obtain ⟨h1, -, h3⟩ := replayS_spec l ⟨T, [], 0, 0⟩ ev
  simp only at h1 h3
  change _ = (treeReplay l T).t at h1
  change _ ≤ 3 * ((treeReplay l T).succs + (treeReplay l T).work) + 1 at h3
  obtain ⟨l1, -, l2, -, -, l5, -, l3, l4⟩ := lemma81 l T hv
  rw [h1]
  refine ⟨l1, ?_, ?_⟩
  · rw [size_eq_card l1, l2, size_eq_card hv]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) (l5.trans hb))
  · have h4 : Nat.log 2 (Ordnode.size T + l.length + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
    have h5 : (treeReplay l T).work ≤ b * (3 * (3 * Nat.log 2 (N + 1) + 9)) := l4.trans (by gcongr)
    unfold replayE
    omega

/-- The steps for one insertion and one deletion in a tree with at most `N` elements. -/
def chgE (N : ℕ) : ℕ := 6 * (3 * Nat.log 2 (N + 1) + 9)

theorem card_changeSet_le (del : Bool) (α : ℤ) (β : WithTop ℤ) (T : Finset ℤ) :
    (changeSet del α β T).card ≤ T.card + 1 := by
  have h1 : ∀ x y : ℤ, (insert x (T.erase y)).card ≤ T.card + 1 := fun x y =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_card (Finset.erase_subset _ _)))
  cases del <;> cases β
  · exact Finset.card_insert_le _ _
  · exact h1 _ _
  · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (Nat.le_succ _)
  · exact h1 _ _

theorem changeS_cost (del : Bool) (α : ℤ) (β : WithTop ℤ) {t : Ordnode ℤ} (hv : Ordnode.Valid t) {N : ℕ}
    (hN : Ordnode.size t ≤ N) : Ordnode.Valid (changeS del α β t).val ∧
      Ordnode.size (changeS del α β t).val ≤ Ordnode.size t + 1 ∧ (changeS del α β t).cost ≤ chgE N := by
  obtain ⟨h1, h2⟩ := changeS_sim del α β t
  obtain ⟨g1, g2⟩ := changeTree_spec del α β hv
  have h3 := changeTreeC_cost del α β hv
  have h4 := Nat.log_mono_right (b := 2) (show Ordnode.size t + 1 ≤ N + 1 by omega)
  rw [changeTreeC_fst] at h1
  rw [h1]
  refine ⟨g1, ?_, by unfold chgE; omega⟩
  rw [size_eq_card g1, g2, size_eq_card hv]
  exact card_changeSet_le _ _ _ _

/-- All trees of an array are valid and have at most `N` elements. -/
def TreesLe (N : ℕ) (vs : Array (Ordnode ℤ)) : Prop :=
  ∀ k, Ordnode.Valid (vs.getD k .nil) ∧ Ordnode.size (vs.getD k .nil) ≤ N

theorem changesS_cost (del : Bool) : ∀ (rs : List (ℕ × ℤ × WithTop ℤ)) (vs : Array (Ordnode ℤ)) (M N : ℕ),
    TreesLe M vs → M + rs.length ≤ N → (changesS del rs vs).cost ≤ rs.length * (chgE N + 2) + 1
  | [], _, _, _, _, _ => by simp [changesS]
  | r :: rs, vs, M, N, h, hN => by
    rw [List.length_cons] at hN ⊢
    obtain ⟨h1, h2⟩ := h r.1
    obtain ⟨c1, c2, c3⟩ := changeS_cost del r.2.1 r.2.2 h1 (h2.trans (by omega : M ≤ N))
    have ih := changesS_cost del rs (vs.setIfInBounds r.1 (changeS del r.2.1 r.2.2 (vs.getD r.1 .nil)).val) (M + 1) N
      (fun k => by
        by_cases hk : r.1 = k
        · subst hk
          by_cases hs : r.1 < vs.size
          · rw [getD_set_eq' _ hs]; exact ⟨c1, by omega⟩
          · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hs)]; exact ⟨h1, by omega⟩
        · rw [getD_set_ne' _ hk]; exact ⟨(h k).1, (h k).2.trans (Nat.le_succ _)⟩) (by omega)
    simp only [changesS, Steps.cost_bind, Steps.cost_tick, Steps.cost_writeA, Steps.val_writeA, add_one_mul]
    omega

/-! ### The number of pairs of a phase -/

theorem waveFromS_length (S : SqState) (lo top : ℤ) (del : Bool) : ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ),
    (waveFromS S lo top del fuel k α β).val.length ≤ fuel
  | 0, _, _, _ => by simp [waveFromS]
  | fuel + 1, k, α, β => by
    simp only [waveFromS, Steps.val_bind, Steps.val_ite, Steps.val_pure]
    split_ifs
    · simp
    · split
      · simp
      · rename_i α' β' _
        have := waveFromS_length S lo top del fuel (k + 1) α' β'
        simp only [Steps.val_bind, Steps.val_pure, List.length_cons]; omega

theorem waveS_length (S : SqState) (del : Bool) (k₀ : ℕ) (α β : WithTop ℤ) :
    (waveS S del k₀ α β).val.length ≤ blocks S.arr.size S.b + 1 := by
  cases α with
  | top => simp [waveS]
  | coe a =>
    simp only [waveS, Steps.val_bind, Steps.val_pure, List.length_cons]
    exact Nat.succ_le_succ (waveFromS_length _ _ _ _ _ _ _ _)

end SqrtAlg

end RangeLIS
