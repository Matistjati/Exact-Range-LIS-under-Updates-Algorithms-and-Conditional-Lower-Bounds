import RangeLIS.Basket
import RangeLIS.Basic

/-!
# Initial layers and boundary layers (proof infrastructure for Q7–Q8, M6)

Facts about the initial array `a₀` only:
* `layer_ge`, `exists_below`: `layer a₀ j - 1` is the longest chain strictly left-below `j`.
* `layer_lt` (layers strictly increase along chains), `layer_le_rangeLis`,
  `exists_layer_below` (every smaller layer has a representative left-below).
* The boundary list `bLayers` is strictly increasing; counting lemmas `cntLt`.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- Positions `c` form a chain strictly left-below the point `(j, x)` of `a`. -/
def Below (a : Arr) (j : ℕ) (x : ℤ) (c : List ℕ) : Prop :=
  c.Pairwise (fun i k => i < k ∧ ∀ u ∈ get a i, ∀ u' ∈ get a k, u < u') ∧
    ∀ i ∈ c, i < j ∧ ∃ u, get a i = some u ∧ u < x

theorem layer_some {a : Arr} {j : ℕ} {x : ℤ} (h : get a j = some x) :
    layer a j = lis ((vals (seg a 0 j)).filter (· < x)) + 1 := by
  simp [layer, h]

theorem layer_none {a : Arr} {j : ℕ} (h : get a j = none) : layer a j = 0 := by
  simp [layer, h]

theorem layer_ge {a : Arr} {j : ℕ} {x : ℤ} (hx : get a j = some x) {c : List ℕ}
    (hc : Below a j x c) : c.length + 1 ≤ layer a j := by
  rw [layer_some hx]
  obtain ⟨hs, hp, hlen⟩ := chain_to_vals (a := a) (l' := 0) (r' := j) hc.1 fun i hi => by
    obtain ⟨h1, u, hu, -⟩ := hc.2 i hi
    exact ⟨Nat.zero_le _, h1, by simp [hu]⟩
  have hs' := sublist_filter_of hs (p := fun u => decide (u < x)) fun u hu => by
    obtain ⟨i, hi, hui⟩ := List.mem_filterMap.1 hu
    obtain ⟨-, u', hu', hlt⟩ := hc.2 i hi
    rw [hu'] at hui
    cases hui
    simpa using hlt
  have := le_lis hs' hp
  omega

theorem exists_below {a : Arr} {j : ℕ} {x : ℤ} (hx : get a j = some x) :
    ∃ c, Below a j x c ∧ c.length + 1 = layer a j := by
  rw [layer_some hx]
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis ((vals (seg a 0 j)).filter (· < x))
  obtain ⟨c, hcp, hcm, hcf⟩ := vals_to_positions (hs.trans List.filter_sublist)
  refine ⟨c, ⟨hcp.and (pairwise_vals_iff.1 (hcf ▸ hinc)) |>.imp fun h => ⟨h.1, h.2⟩,
    fun i hi => ?_⟩, ?_⟩
  · obtain ⟨-, h2, h3⟩ := hcm i hi
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h3
    refine ⟨h2, u, hu, ?_⟩
    have : u ∈ s := hcf ▸ List.mem_filterMap.2 ⟨i, hi, hu⟩
    simpa using (List.mem_filter.1 (hs.subset this)).2
  · rw [← hlen, ← hcf, length_filterMap_get fun i hi => (hcm i hi).2.2]

/-- Layers strictly increase along chains of `a`. -/
theorem layer_lt {a : Arr} {i j : ℕ} {x y : ℤ} (hij : i < j) (hx : get a i = some x)
    (hy : get a j = some y) (hxy : x < y) : layer a i < layer a j := by
  obtain ⟨c, hc, hlen⟩ := exists_below hx
  have : Below a j y (c ++ [i]) := by
    refine ⟨List.pairwise_append.2 ⟨hc.1, by simp, fun k hk m hm => ?_⟩, fun k hk => ?_⟩
    · rw [List.mem_singleton] at hm
      subst hm
      obtain ⟨h1, u, hu, hlt⟩ := hc.2 k hk
      refine ⟨h1, fun u₁ hu₁ u₂ hu₂ => ?_⟩
      rw [hu, Option.mem_some_iff] at hu₁
      rw [hx, Option.mem_some_iff] at hu₂
      subst hu₁ hu₂; exact hlt
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨h1, u, hu, hlt⟩ := hc.2 k hk
        exact ⟨by omega, u, hu, hlt.trans hxy⟩
      · rw [List.mem_singleton] at hk
        subst hk
        exact ⟨hij, x, hx, hxy⟩
  have := layer_ge hy this
  simp only [List.length_append, List.length_singleton] at this
  omega

theorem layer_pos {a : Arr} {j : ℕ} {x : ℤ} (hx : get a j = some x) : 1 ≤ layer a j := by
  rw [layer_some hx]; omega

/-- A layer is at most the LIS of any prefix containing its slot. -/
theorem layer_le_rangeLis {a : Arr} {j r : ℕ} {x : ℤ} (hx : get a j = some x) (hjr : j ≤ r) :
    layer a j ≤ rangeLis a 0 r := by
  obtain ⟨c, hc, hlen⟩ := exists_below hx
  have hch : IsChain a 0 r (c ++ [j]) := by
    refine ⟨fun k hk => ?_, List.pairwise_append.2 ⟨hc.1, by simp, fun k hk m hm => ?_⟩⟩
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨h1, u, hu, -⟩ := hc.2 k hk
        exact ⟨Nat.zero_le _, by omega, by simp [hu]⟩
      · rw [List.mem_singleton] at hk
        subst hk
        exact ⟨Nat.zero_le _, hjr, by simp [hx]⟩
    · rw [List.mem_singleton] at hm
      subst hm
      obtain ⟨h1, u, hu, hlt⟩ := hc.2 k hk
      refine ⟨h1, fun u₁ hu₁ u₂ hu₂ => ?_⟩
      rw [hu, Option.mem_some_iff] at hu₁
      rw [hx, Option.mem_some_iff] at hu₂
      subst hu₁ hu₂; exact hlt
  have := hch.length_le
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- Some element left-below `j` has layer at least `layer j - 1`. -/
theorem exists_pred_layer {a : Arr} {j : ℕ} {x : ℤ} (hx : get a j = some x)
    (h2 : 2 ≤ layer a j) :
    ∃ e < j, ∃ y, get a e = some y ∧ y < x ∧ layer a j ≤ layer a e + 1 := by
  obtain ⟨c, hc, hlen⟩ := exists_below hx
  rcases List.eq_nil_or_concat' c with rfl | ⟨c', e, rfl⟩
  · simp at hlen; omega
  obtain ⟨he, y, hy, hyx⟩ := hc.2 e (by simp)
  refine ⟨e, he, y, hy, hyx, ?_⟩
  have hb : Below a e y c' := by
    have hp := hc.1
    rw [List.pairwise_append] at hp
    refine ⟨hp.1, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := hp.2.2 k hk e (by simp)
    obtain ⟨-, u, hu, -⟩ := hc.2 k (by simp [hk])
    exact ⟨h1, u, hu, h2 u (by simp [hu]) y (by simp [hy])⟩
  have := layer_ge hy hb
  simp only [List.length_append, List.length_singleton] at hlen
  omega

/-- Every smaller positive layer has a representative strictly left-below. -/
theorem exists_layer_below {a : Arr} :
    ∀ j : ℕ, ∀ x : ℤ, get a j = some x → ∀ m, 1 ≤ m → m < layer a j →
      ∃ e < j, ∃ y, get a e = some y ∧ y < x ∧ layer a e = m := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x hx m hm1 hm
  obtain ⟨e, he, y, hy, hyx, hle⟩ := exists_pred_layer hx (by omega)
  have hlt := layer_lt he hy hx hyx
  rcases Nat.lt_or_ge m (layer a e) with h | h
  · obtain ⟨e', he', y', hy', hy'y, hl⟩ := ih e he y hy m hm1 h
    exact ⟨e', by omega, y', hy', hy'y.trans hyx, hl⟩
  · exact ⟨e, he, y, hy, hyx, by omega⟩

/-! ### The boundary list -/

theorem bLayers_sorted (a₀ : Arr) (w res : ℕ) : (bLayers a₀ w res).Pairwise (· < ·) := by
  unfold bLayers
  exact (List.pairwise_lt_range' (s := 1) (n := lis (vals a₀))).sublist List.filter_sublist

theorem mem_bLayers {a₀ : Arr} {w res m : ℕ} (h : m ∈ bLayers a₀ w res) :
    1 ≤ m ∧ m ≤ lis (vals a₀) ∧ m % w = res := by
  unfold bLayers at h
  rw [List.mem_filter, List.mem_range'_1] at h
  simp only [decide_eq_true_eq] at h
  omega

/-- Number of entries `< m`. -/
def cntLt (B : List ℕ) (m : ℕ) : ℕ := (B.filter (· < m)).length

theorem getElem_lt_iff {B : List ℕ} (hB : B.Pairwise (· < ·)) (m k : ℕ) (hk : k < B.length) :
    B[k] < m ↔ k < cntLt B m := by
  induction B generalizing k with
  | nil => simp at hk
  | cons b B ih =>
    rw [List.pairwise_cons] at hB
    by_cases hb : b < m
    · have e : cntLt (b :: B) m = cntLt B m + 1 := by simp [cntLt, hb]
      rw [e]
      cases k with
      | zero => simp [hb]
      | succ k => simp only [List.getElem_cons_succ]; rw [ih hB.2 k (by simpa using hk)]; omega
    · have h0 : cntLt B m = 0 := by
        unfold cntLt
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy; have := hB.1 y hy; simp; omega
      have e : cntLt (b :: B) m = 0 := by
        unfold cntLt; rw [List.filter_cons_of_neg (by simpa using hb)]; exact h0
      rw [e]
      cases k with
      | zero => simpa using hb
      | succ k =>
        simp only [List.getElem_cons_succ]
        have := hB.1 _ (List.getElem_mem (by simpa using hk))
        omega

theorem cntLt_le_length (B : List ℕ) (m : ℕ) : cntLt B m ≤ B.length :=
  List.length_filter_le _ _

/-- For a member `m` of a strictly increasing list, its index is the count below it. -/
theorem idxOf_eq_cntLt {B : List ℕ} (hB : B.Pairwise (· < ·)) {m : ℕ} (hm : m ∈ B) :
    B.idxOf m = cntLt B m := by
  induction B with
  | nil => simp at hm
  | cons b B ih =>
    rw [List.pairwise_cons] at hB
    rcases List.mem_cons.1 hm with h | hm'
    · subst h
      have h0 : cntLt B m = 0 := by
        unfold cntLt
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy; have := hB.1 y hy; simp; omega
      rw [List.idxOf_cons_self]
      unfold cntLt
      rw [List.filter_cons_of_neg (by simp)]
      exact h0.symm
    · have hbm : b < m := hB.1 m hm'
      have hne : b ≠ m := by omega
      rw [List.idxOf_cons_ne _ hne, ih hB.2 hm']
      simp [cntLt, hbm]

theorem cntLt_succ {B : List ℕ} (hB : B.Pairwise (· < ·)) (m : ℕ) :
    cntLt B (m + 1) = cntLt B m + if m ∈ B then 1 else 0 := by
  induction B with
  | nil => simp [cntLt]
  | cons b B ih =>
    rw [List.pairwise_cons] at hB
    have ih' := ih hB.2
    unfold cntLt at ih' ⊢
    by_cases hbm : b < m
    · have : m ≠ b := by omega
      simp [hbm, Nat.lt_succ_of_lt hbm, this, ih']
      omega
    · by_cases hbe : b = m
      · subst hbe
        have h0 : (B.filter (· < b)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy; have := hB.1 y hy; simp; omega
        have h1 : (B.filter (· < b + 1)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy; have := hB.1 y hy; simp; omega
        simp [h0, h1]
      · have hmB : m ∉ B := fun h => by have := hB.1 m h; omega
        have h0 : (B.filter (· < m)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy; have := hB.1 y hy; simp; omega
        have h1 : (B.filter (· < m + 1)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy; have := hB.1 y hy; simp; omega
        have hb1 : ¬ b < m + 1 := by omega
        simp [hbm, hb1, h0, h1, hmB, Ne.symm hbe]

end RangeLIS.Basket
