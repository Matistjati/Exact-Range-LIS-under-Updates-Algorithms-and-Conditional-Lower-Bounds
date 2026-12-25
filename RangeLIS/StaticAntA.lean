import RangeLIS.StaticDefs

/-!
# Generic list facts for the product and the kernel (proof-only)

Proof package **D**: filters, label-merges and tags of views. Everything lives in the namespace
`RangeLIS.SD` so that no name collides with the other packages' auxiliary lemmas.
-/

namespace RangeLIS

namespace SD

/-- The partners of a filtered view are partners of the view. -/
theorem mem_filterMap_filter {V : View} {p : ℕ × Option ℕ → Bool} {x : ℕ}
    (hx : x ∈ (V.filter p).filterMap Prod.snd) :
    x ∈ V.filterMap Prod.snd ∧ ∃ e ∈ V, p e = true ∧ e.2 = some x := by
  obtain ⟨e, he, hex⟩ := List.mem_filterMap.1 hx
  obtain ⟨he1, he2⟩ := List.mem_filter.1 he
  exact ⟨List.mem_filterMap.2 ⟨e, he1, hex⟩, e, he1, he2, hex⟩

/-- Labels of a filter of a view with increasing labels increase. -/
theorem pairwise_fst_filter {α : Type} {V : List (ℕ × α)} (p : ℕ × α → Bool)
    (h : (V.map Prod.fst).Pairwise (· < ·)) : ((V.filter p).map Prod.fst).Pairwise (· < ·) :=
  h.sublist (List.filter_sublist.map _)

/-- The labels of a label-merge of two label-sorted lists are the sorted list of their labels. -/
theorem mergeL_map_fst {α : Type} (xs ys : List (ℕ × α)) (L : List ℕ)
    (hx : (xs.map Prod.fst).Pairwise (· ≤ ·)) (hy : (ys.map Prod.fst).Pairwise (· ≤ ·))
    (hL : L.Pairwise (· < ·)) (hp : (xs.map Prod.fst ++ ys.map Prod.fst).Perm L) :
    (mergeL xs ys).map Prod.fst = L := by
  have hm : (mergeL xs ys).Pairwise (fun a b => decide (a.1 ≤ b.1) = true) := by
    unfold mergeL
    exact List.pairwise_merge (le := fun a b : ℕ × α => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs ys
      (by simpa [List.pairwise_map] using hx) (by simpa [List.pairwise_map] using hy)
  have hm' : ((mergeL xs ys).map Prod.fst).Pairwise (· ≤ ·) := by
    simpa [List.pairwise_map] using hm
  refine List.Perm.eq_of_pairwise' hm' (hL.imp le_of_lt) ?_
  refine List.Perm.trans ?_ hp
  rw [← List.map_append]
  exact (List.merge_perm_append _).map _

theorem tagV_map_fst (b : Bool) (V : View) : (tagV b V).map Prod.fst = V.map Prod.fst := by
  simp [tagV]

theorem mem_tagV {b b' : Bool} {V : View} {r : ℕ} {o : Option ℕ} :
    (r, b', o) ∈ tagV b V ↔ b' = b ∧ (r, o) ∈ V := by
  simp only [tagV, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, h1, h2, h3⟩; subst h1 h2 h3; exact ⟨rfl, he⟩
  · rintro ⟨rfl, h⟩; exact ⟨_, h, rfl, rfl, rfl⟩

theorem mem_mergeL_tag {V W : View} {r : ℕ} {b : Bool} {o : Option ℕ} :
    (r, b, o) ∈ mergeL (tagV false V) (tagV true W) ↔
      (b = false ∧ (r, o) ∈ V) ∨ (b = true ∧ (r, o) ∈ W) := by
  unfold mergeL
  rw [List.mem_merge, mem_tagV, mem_tagV]

/-- A filter length over a label-merge splits over the two parts. -/
theorem length_filter_mergeL {α : Type} (xs ys : List (ℕ × α)) (p : ℕ × α → Bool) :
    ((mergeL xs ys).filter p).length = (xs.filter p).length + (ys.filter p).length := by
  unfold mergeL
  rw [((List.merge_perm_append _).filter p).length_eq, List.filter_append, List.length_append]

/-- A filter on labels only has the same length on two lists with the same labels. -/
theorem length_filter_fst {α β : Type} {V : List (ℕ × α)} {W : List (ℕ × β)}
    (h : V.map Prod.fst = W.map Prod.fst) (q : ℕ → Bool) :
    (V.filter (fun e => q e.1)).length = (W.filter (fun e => q e.1)).length := by
  have h1 : (V.filter (fun e => q e.1)).length = ((V.map Prod.fst).filter q).length := by
    rw [List.filter_map, List.length_map]; rfl
  have h2 : (W.filter (fun e => q e.1)).length = ((W.map Prod.fst).filter q).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [h1, h2, h]

theorem blank_map_fst (V : View) : (blank V).map Prod.fst = V.map Prod.fst := by
  simp [blank]

end SD

end RangeLIS
