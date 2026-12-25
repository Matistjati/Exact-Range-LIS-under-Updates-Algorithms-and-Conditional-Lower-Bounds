import RangeLIS.LowerSmall.Defs
import RangeLIS.Lower.InferRun

/-!
# Ranks change no answer (`lower:reduction`, "Small values")

* `lis_map`, `rangeLis_map`: a map that is strictly increasing on the values present changes no LIS.
* `runOps_map`: running the mapped transcript on the mapped array gives the same answers, as long as the array and
  all assigned values stay in a set on which the map is strictly increasing.
* `rk_strictMonoOn`, `rk_small`: `rk V` is strictly increasing on `V`, and maps `V` into `{1, …, |V|}`.
* `exec_mapOp`-style facts: counts of assignments and queries do not change.
-/

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### LIS under a strictly increasing map -/

theorem lis_map (l : List ℤ) (f : ℤ → ℤ) (hf : ∀ x ∈ l, ∀ y ∈ l, x < y → f x < f y) :
    lis (l.map f) = lis l := by
  have hiff : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ x < y := by
    intro x hx y hy
    refine ⟨fun h => ?_, hf x hx y hy⟩
    by_contra h'
    rcases lt_or_eq_of_le (le_of_not_gt h') with h'' | h''
    · exact absurd (hf y hy x hx h'') (not_lt.2 h.le)
    · subst h''; exact lt_irrefl _ h
  apply le_antisymm
  · obtain ⟨t, ht, hinc, hlen⟩ := exists_lis (l.map f)
    obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.1 ht
    rw [← hlen, List.length_map]
    refine le_lis hs ?_
    rw [List.pairwise_map] at hinc
    refine List.Pairwise.imp_of_mem ?_ hinc
    intro x y hx hy h
    exact (hiff x (hs.subset hx) y (hs.subset hy)).1 h
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis l
    rw [← hlen, ← List.length_map (f := f)]
    refine le_lis (hs.map f) ?_
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hinc
    intro x y hx hy h
    exact hf x (hs.subset hx) y (hs.subset hy) h

/-- The values of an array lie in `V`. -/
def ValsIn (V : Set ℤ) (a : Arr) : Prop := ∀ x, some x ∈ a → x ∈ V

theorem vals_map (a : Arr) (f : ℤ → ℤ) : vals (a.map (Option.map f)) = (vals a).map f := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x with
    | none => simpa [vals] using ih
    | some x => simpa [vals] using ih

theorem mem_vals_seg {a : Arr} {l r : ℕ} {x : ℤ} (h : x ∈ vals (seg a l r)) : some x ∈ a := by
  simp only [vals, seg, List.mem_filterMap, id] at h
  obtain ⟨o, ho, rfl⟩ := h
  exact (List.take_sublist _ _).subset ((List.drop_sublist _ _).subset ho)

theorem rangeLis_map (a : Arr) (f : ℤ → ℤ) (V : Set ℤ) (hf : ∀ x ∈ V, ∀ y ∈ V, x < y → f x < f y)
    (ha : ValsIn V a) (l r : ℕ) : rangeLis (a.map (Option.map f)) l r = rangeLis a l r := by
  unfold rangeLis
  have hs : seg (a.map (Option.map f)) l (r + 1) = (seg a l (r + 1)).map (Option.map f) := by
    simp [seg, List.map_take, List.map_drop]
  rw [hs, vals_map]
  exact lis_map _ f (fun x hx y hy => hf x (ha x (mem_vals_seg hx)) y (ha y (mem_vals_seg hy)))

/-! ### Transcripts -/

/-- Every assigned value of the transcript lies in `V`. -/
def AssignIn (V : Set ℤ) (ops : List Op) : Prop := ∀ o ∈ ops, ∀ p y, o = Op.assign p y → y ∈ V

theorem runOps_map (f : ℤ → ℤ) (V : Set ℤ) (hf : ∀ x ∈ V, ∀ y ∈ V, x < y → f x < f y) :
    ∀ (ops : List Op) (a : Arr), ValsIn V a → AssignIn V ops →
      runOps (a.map (Option.map f)) (ops.map (mapOp f)) =
        ((runOps a ops).1.map (Option.map f), (runOps a ops).2) := by
  intro ops
  induction ops with
  | nil => intro a _ _; rfl
  | cons o os ih =>
    intro a ha ho
    have ho' : AssignIn V os := fun o' h' => ho o' (List.mem_cons_of_mem _ h')
    cases o with
    | assign p y =>
      have hy : y ∈ V := ho _ (List.mem_cons_self) p y rfl
      have ha' : ValsIn V (a.set p (some y)) := by
        intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | hx
        · exact ha x hx
        · cases hx; exact hy
      simp only [List.map_cons, mapOp, runOps]
      rw [← ih _ ha' ho', List.map_set]
      rfl
    | query l r =>
      simp only [List.map_cons, mapOp, runOps]
      rw [ih a ha ho', rangeLis_map a f V hf ha]

theorem numAssign_map (f : ℤ → ℤ) (ops : List Op) : numAssign (ops.map (mapOp f)) = numAssign ops := by
  induction ops with
  | nil => rfl
  | cons o os ih => cases o <;> simp_all [numAssign, mapOp]

theorem numQuery_map (f : ℤ → ℤ) (ops : List Op) : numQuery (ops.map (mapOp f)) = numQuery ops := by
  induction ops with
  | nil => rfl
  | cons o os ih => cases o <;> simp_all [numQuery, mapOp]

/-! ### The rank function -/

theorem rk_strictMonoOn (V : List ℤ) : ∀ x ∈ V, ∀ y ∈ V, x < y → rk V x < rk V y := by
  intro x hx y _ hxy
  unfold rk
  have : (V.toFinset.filter (· < x)) ⊂ (V.toFinset.filter (· < y)) := by
    refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
    · simp [hx, hxy]
    · simp
  have := Finset.card_lt_card this
  omega

theorem rk_pos (V : List ℤ) (y : ℤ) : 1 ≤ rk V y := by
  unfold rk; omega

theorem rk_le (V : List ℤ) {y : ℤ} (hy : y ∈ V) : rk V y ≤ V.length := by
  unfold rk
  have h1 : (V.toFinset.filter (· < y)) ⊂ V.toFinset := by
    refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2 ⟨y, ?_, ?_⟩
    · simpa using hy
    · simp
  have h2 := Finset.card_lt_card h1
  have h3 := List.toFinset_card_le V
  omega

end RangeLIS.Lower.Small
