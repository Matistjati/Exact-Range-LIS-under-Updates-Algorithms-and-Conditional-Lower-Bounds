import RangeLIS.Dummy

/-!
# Proof infrastructure for Q8, part 2: compatible chains and baskets

* `Valid`: the chains `bScore` maximises over; `le_bScore`, `bScore_attained`.
* `src_valid`: in a non-failed state a boundary element of rank `k + 1` ends a compatible
  chain (its surviving boundary chain), so `b' ≥ k + 1`.
* `need_union`, `need_of_rank`: what an element of the union of basket `t` needs.
* `exists_rank_below`, `basket_le_union`, `basket_ge_src`: a chain between a rank-`t`
  source and an element of the union of `t` stays in basket `t`.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- The chains `bScore P s i` maximises over. -/
def Valid (P : Par) (s : St) (i : ℕ) (c : List ℕ) : Prop :=
  IsChain s.arr 0 i c ∧ c.getLast? = some i ∧ HitsUpTo P s c (need P s i)

theorem le_bScore {P : Par} {s : St} {i : ℕ} {c : List ℕ} (h : Valid P s i c) :
    c.length ≤ bScore P s i := by
  unfold bScore
  apply le_foldr_max_nat
  refine List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_sublists.2 ?_, decide_eq_true
    (p := IsChain s.arr 0 i c ∧ c.getLast? = some i ∧ HitsUpTo P s c (need P s i)) h⟩, rfl⟩
  have := sublist_range'_of (l' := 0) (r' := i + 1) (h.1.2.imp fun h => h.1) fun j hj =>
    ⟨Nat.zero_le _, by have := (h.1.1 j hj).2.1; omega⟩
  rw [List.range_eq_range']
  simpa using this

theorem bScore_attained {P : Par} {s : St} {i : ℕ} (h : 0 < bScore P s i) :
    ∃ c, Valid P s i c ∧ c.length = bScore P s i := by
  unfold bScore at h ⊢
  rcases foldr_max_nat_mem_or_zero (((List.range (i + 1)).sublists.filter (fun c =>
    decide (IsChain s.arr 0 i c ∧ c.getLast? = some i ∧ HitsUpTo P s c (need P s i)))).map
      List.length) with h0 | hm
  · omega
  · obtain ⟨c, hc, hlen⟩ := List.mem_map.1 hm
    exact ⟨c, of_decide_eq_true (p := IsChain s.arr 0 i c ∧ c.getLast? = some i ∧
      HitsUpTo P s c (need P s i)) (List.mem_filter.1 hc).2, hlen⟩

theorem need_of_rank (P : Par) (s : St) (x k : ℕ) (h : rank P s x = k + 1) :
    need P s x = k + 1 := by
  obtain ⟨h1, h2, hkL, hl⟩ := of_rank_eq P s x k h
  have hB := bLayers_sorted P.a₀ P.w P.res
  rw [need_orig P s x h1 h2, cntLt_succ hB, hl, cntLt_getElem hB k hkL,
    if_pos (List.getElem_mem hkL)]

/-- An element of the union of basket `t` needs at most `t` boundaries, or `t + 1` and is
itself of rank `t + 1`. -/
theorem need_union (P : Par) (s : St) (t e : ℕ) (hp : (get s.arr e).isSome)
    (hu : basket P s e = t ∨ (1 ≤ t ∧ rank P s e = t)) :
    need P s e ≤ t ∨ (need P s e = t + 1 ∧ rank P s e = t + 1) := by
  cases ho : s.orig e
  · left
    rw [need_new P s e ho, ← basket_new P s e ho]
    rcases hu with h | ⟨h1, h2⟩
    · omega
    · rw [rank_new P s e ho] at h2; omega
  · rcases hu with h | ⟨h1, h2⟩
    · rw [basket_orig P s e ho] at h
      have hB := bLayers_sorted P.a₀ P.w P.res
      by_cases hm : layer P.a₀ e ∈ bLayers P.a₀ P.w P.res
      · right
        refine ⟨?_, ?_⟩
        · rw [need_orig P s e ho hp, cntLt_succ hB, h, if_pos hm]
        · unfold rank
          rw [if_pos ⟨ho, hp, hm⟩, idxOf_eq_cntLt hB hm, h]
      · left
        rw [need_orig P s e ho hp, cntLt_succ hB, h, if_neg hm]; omega
    · left
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      rw [need_of_rank P s e k h2]

/-- In a non-failed state, a boundary element of rank `k + 1` ends a chain of surviving
boundary elements of ranks `1 … k + 1`. -/
theorem src_valid (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false) :
    ∀ k j, ∀ hk : k < (bLayers P.a₀ P.w P.res).length, s.orig j = true →
      (get s.arr j).isSome → layer P.a₀ j = (bLayers P.a₀ P.w P.res)[k] →
      ∃ c, IsChain s.arr 0 j c ∧ c.getLast? = some j ∧ HitsUpTo P s c (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro j hk ho hp hl
    refine ⟨[j], ⟨fun m hm => ?_, by simp⟩, by simp, fun k' hk' => ⟨j, by simp, ?_⟩⟩
    · rw [List.mem_singleton] at hm; subst hm; exact ⟨Nat.zero_le _, le_rfl, hp⟩
    · have : k' = 0 := by omega
      subst this; exact rank_eq_of P s j 0 ho hp hk hl
  | succ k ih =>
    intro j hk ho hp hl
    have hB := bLayers_sorted P.a₀ P.w P.res
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
    have hx₀ : get P.a₀ j = some x := (I.orig_get j ho) ▸ hx
    have hkL : k < (bLayers P.a₀ P.w P.res).length := by omega
    have hlt : (bLayers P.a₀ P.w P.res)[k] < layer P.a₀ j :=
      hl ▸ List.pairwise_iff_getElem.1 hB k (k + 1) hkL hk (by omega)
    obtain ⟨e, hej, y, hy, hyx, hle⟩ :=
      exists_layer_below j x hx₀ _ (mem_bLayers (List.getElem_mem hkL)).1 hlt
    have heo := I.bdry hf e (by simp [hy]) (hle ▸ List.getElem_mem hkL)
    have hey : get s.arr e = some y := (I.orig_get e heo).trans hy
    obtain ⟨c, hc, hcl, hch⟩ := ih e hkL heo (by simp [hey]) hle
    have hce : ∀ m ∈ c, m < j ∧ ∀ a ∈ get s.arr m, ∀ b ∈ get s.arr j, a < b := by
      intro m hm
      rw [hx]
      by_cases hme : m = e
      · subst hme
        refine ⟨hej, fun a ha b hb => ?_⟩
        rw [hey, Option.mem_some_iff] at ha
        rw [Option.mem_some_iff] at hb
        subst ha hb; exact hyx
      · have hr := rel_last hc.2 hcl hm hme
        refine ⟨by omega, fun a ha b hb => ?_⟩
        rw [Option.mem_some_iff] at hb
        subst hb
        exact lt_trans (hr.2 a ha y (by simp [hey])) hyx
    refine ⟨c ++ [j], ⟨fun m hm => ?_, List.pairwise_append.2 ⟨hc.2, by simp, ?_⟩⟩, by simp, ?_⟩
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨-, h2, h3⟩ := hc.1 m hm
        exact ⟨Nat.zero_le _, by omega, h3⟩
      · rw [List.mem_singleton] at hm; subst hm; exact ⟨Nat.zero_le _, le_rfl, hp⟩
    · intro m hm b hb
      rw [List.mem_singleton] at hb; subst hb
      exact hce m hm
    · intro k' hk'
      rcases Nat.lt_or_ge k' (k + 1) with h | h
      · obtain ⟨m, hm, hr⟩ := hch k' h
        exact ⟨m, List.mem_append_left _ hm, hr⟩
      · have : k' = k + 1 := by omega
        subst this
        exact ⟨j, by simp, rank_eq_of P s j (k + 1) ho hp hk hl⟩

/-- A rank-`(k+1)` element in a non-failed state has `b' ≥ 1`, attained by a compatible
chain. -/
theorem src_bScore (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false) (x k : ℕ)
    (h : rank P s x = k + 1) : ∃ c, Valid P s x c ∧ c.length = bScore P s x := by
  obtain ⟨h1, h2, hkL, hl⟩ := of_rank_eq P s x k h
  obtain ⟨c, hc, hcl, hch⟩ := src_valid P s I hf k x hkL h1 h2 hl
  have hv : Valid P s x c := ⟨hc, hcl, by rw [need_of_rank P s x k h]; exact hch⟩
  have := le_bScore hv
  have hpos : 0 < c.length := by
    rcases List.eq_nil_or_concat' c with rfl | ⟨c', b, rfl⟩
    · simp at hcl
    · simp
  exact bScore_attained (by omega)

/-- Above basket `t` there is a rank-`(t+1)` element left-below. -/
theorem exists_rank_below (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false)
    (y t : ℕ) (vy : ℤ) (hy : get s.arr y = some vy) (ht : t < basket P s y) :
    ∃ e < y, ∃ ve, get s.arr e = some ve ∧ ve < vy ∧ s.orig e = true ∧
      rank P s e = t + 1 := by
  have hB := bLayers_sorted P.a₀ P.w P.res
  have pick : ∀ (j : ℕ) (vj : ℤ), get P.a₀ j = some vj → j ≤ y → vj ≤ vy →
      (∀ hL : t < (bLayers P.a₀ P.w P.res).length,
        (bLayers P.a₀ P.w P.res)[t] < layer P.a₀ j) → t < (bLayers P.a₀ P.w P.res).length →
      (j < y ∨ vj < vy → False) ∨ True →
      ∃ e < y, ∃ ve, get s.arr e = some ve ∧ ve < vy ∧ s.orig e = true ∧
        rank P s e = t + 1 := by
    intro j vj hj hjy hvj hlay hL _
    obtain ⟨e, hej, ve, he, hev, hle⟩ := exists_layer_below j vj hj _
      (mem_bLayers (List.getElem_mem hL)).1 (hlay hL)
    have heo := I.bdry hf e (by simp [he]) (hle ▸ List.getElem_mem hL)
    have hes : get s.arr e = some ve := (I.orig_get e heo).trans he
    exact ⟨e, by omega, ve, hes, by omega, heo, rank_eq_of P s e t heo (by simp [hes]) hL hle⟩
  cases ho : s.orig y
  · rw [basket_new P s y ho] at ht
    obtain ⟨hnbL, hnb⟩ := I.newb y ho (by simp [hy])
    obtain ⟨k, hk⟩ : ∃ k, s.nb y = k + 1 := ⟨s.nb y - 1, by omega⟩
    obtain ⟨w, hwy, yw, hw, hwv, hkL, hlw⟩ := hnb k hk
    have hywv : yw < vy := hwv vy (by simp [hy])
    have htL : t < (bLayers P.a₀ P.w P.res).length := by omega
    rcases Nat.lt_or_ge t k with htk | htk
    · obtain ⟨e, hey, ve, he, hev, heo, her⟩ := pick w yw hw (by omega) hywv.le (fun _ =>
        hlw ▸ List.pairwise_iff_getElem.1 hB t k htL hkL htk) htL (Or.inr trivial)
      exact ⟨e, hey, ve, he, hev, heo, her⟩
    · have : k = t := by omega
      subst this
      have hwo := I.bdry hf w (by simp [hw]) (hlw ▸ List.getElem_mem hkL)
      have hws : get s.arr w = some yw := (I.orig_get w hwo).trans hw
      exact ⟨w, hwy, yw, hws, hywv, hwo, rank_eq_of P s w k hwo (by simp [hws]) hkL hlw⟩
  · rw [basket_orig P s y ho] at ht
    have hy₀ : get P.a₀ y = some vy := (I.orig_get y ho) ▸ hy
    have htL : t < (bLayers P.a₀ P.w P.res).length := lt_of_lt_of_le ht (cntLt_le_length _ _)
    -- `B[t] < layer y`, and an element of layer `B[t]` lies left-below `y`
    have hlay : (bLayers P.a₀ P.w P.res)[t] < layer P.a₀ y :=
      (getElem_lt_iff hB (layer P.a₀ y) t htL).2 ht
    obtain ⟨e, hey, ve, he, hev, hle⟩ := exists_layer_below y vy hy₀ _
      (mem_bLayers (List.getElem_mem htL)).1 hlay
    have heo := I.bdry hf e (by simp [he]) (hle ▸ List.getElem_mem htL)
    have hes : get s.arr e = some ve := (I.orig_get e heo).trans he
    exact ⟨e, hey, ve, hes, hev, heo, rank_eq_of P s e t heo (by simp [hes]) htL hle⟩

/-- Below an element of the union of basket `t`, every element has basket `≤ t`. -/
theorem basket_le_union (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false)
    (t i y : ℕ) (vi vy : ℤ) (hi : get s.arr i = some vi)
    (hu : basket P s i = t ∨ (1 ≤ t ∧ rank P s i = t)) (hy : get s.arr y = some vy)
    (hyi : y < i) (hv : vy < vi) : basket P s y ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, hey, ve, he, hev, heo, her⟩ := exists_rank_below P s I hf y t vy hy hlt
  obtain ⟨-, -, htL, hle⟩ := of_rank_eq P s e t her
  have hB := bLayers_sorted P.a₀ P.w P.res
  cases hoi : s.orig i
  · have hbi : basket P s i = t := by
      rcases hu with h | ⟨h1, h2⟩
      · exact h
      · rw [rank_new P s i hoi] at h2; omega
    have := I.newr hf i e hoi (by simp [hi]) (by omega) heo (by
      intro a ha b hb
      rw [he, Option.mem_some_iff] at ha
      rw [hi, Option.mem_some_iff] at hb
      subst ha hb; omega)
    rw [her, ← basket_new P s i hoi, hbi] at this
    omega
  · have he₀ : get P.a₀ e = some ve := (I.orig_get e heo) ▸ he
    have hi₀ : get P.a₀ i = some vi := (I.orig_get i hoi) ▸ hi
    have hlt' := layer_lt (by omega) he₀ hi₀ (by omega)
    rw [hle] at hlt'
    rcases hu with h | ⟨h1, h2⟩
    · rw [basket_orig P s i hoi] at h
      have := (getElem_lt_iff hB (layer P.a₀ i) t htL).1 hlt'
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      obtain ⟨-, -, hkL, hli⟩ := of_rank_eq P s i k h2
      have := List.pairwise_iff_getElem.1 hB k (k + 1) hkL htL (by omega)
      rw [← hli] at this
      exact absurd (this.trans hlt') (lt_irrefl _)

/-- Above a rank-`(k+1)` element, every element has basket `≥ k + 1`. -/
theorem basket_ge_src (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false)
    (x y k : ℕ) (vx vy : ℤ) (hr : rank P s x = k + 1) (hx : get s.arr x = some vx)
    (hy : get s.arr y = some vy) (hxy : x < y) (hv : vx < vy) : k + 1 ≤ basket P s y := by
  obtain ⟨hxo, -, hkL, hlx⟩ := of_rank_eq P s x k hr
  cases hoy : s.orig y
  · rw [basket_new P s y hoy, ← hr]
    exact I.newr hf y x hoy (by simp [hy]) hxy hxo (by
      intro a ha b hb
      rw [hx, Option.mem_some_iff] at ha
      rw [hy, Option.mem_some_iff] at hb
      subst ha hb; exact hv)
  · rw [basket_orig P s y hoy]
    have hx₀ : get P.a₀ x = some vx := (I.orig_get x hxo) ▸ hx
    have hy₀ : get P.a₀ y = some vy := (I.orig_get y hoy) ▸ hy
    have hlt := layer_lt hxy hx₀ hy₀ hv
    rw [hlx] at hlt
    have := (getElem_lt_iff (bLayers_sorted P.a₀ P.w P.res) (layer P.a₀ y) k hkL).1 hlt
    omega

theorem basket_le_L (P : Par) (s : St) (I : Inv P s) (y : ℕ) (hp : (get s.arr y).isSome) :
    basket P s y ≤ (bLayers P.a₀ P.w P.res).length := by
  cases ho : s.orig y
  · rw [basket_new P s y ho]; exact (I.newb y ho hp).1
  · rw [basket_orig P s y ho]; exact cntLt_le_length _ _

end RangeLIS.Basket
