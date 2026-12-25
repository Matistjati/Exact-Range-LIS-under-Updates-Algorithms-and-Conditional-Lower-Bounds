import RangeLIS.DummyUB

/-!
# Q8, lower bound: the best `b'` of the union is attained by a term of formula (3)

Take an optimal compatible chain `C` of a union slot `i ≤ r`. For `t = 0` all of `C` lies
in basket `0` (`basket_le_union`), so `-∞ · C · q` is a chain of `lightSeq`. For `t ≥ 1`,
`C` contains its rank-`t` element `x₀`; `C = C₁ · x₀ · C₂` where `C₁ · x₀` is compatible
for `x₀` (smaller ranks cannot come after `x₀`) and `C₂` stays in basket `t`
(`basket_ge_src`, `basket_le_union`), so `x₀ · C₂ · q` is a chain of `lightSeq`.
-/

namespace RangeLIS.Basket

open RangeLIS

theorem lt_length_of_get {a : Arr} {i : ℕ} (h : (get a i).isSome) : i < a.length := by
  by_contra hc
  simp [get, List.getElem?_eq_none (by omega : a.length ≤ i)] at h

/-- A chain of union slots between a head entry and the dummy `q` gives a chain of entries. -/
theorem chain_build (P : Par) (s : St) (t kq : ℕ) (hkq : kq < (unionSlots P s t).length)
    (h0 : ℕ) (hh0 : h0 < (lightSeq P s t).length) (D : List ℕ)
    (hD : D.Pairwise (fun a b => a < b ∧ ∀ u ∈ get s.arr a, ∀ v ∈ get s.arr b, u < v))
    (hDu : ∀ d ∈ D, d ∈ unionSlots P s t ∧ (unionSlots P s t).idxOf d ≤ kq)
    (hhd : ∀ d ∈ D, h0 < ixOf P s t d ∧ ((lightSeq P s t).getD h0 dflt).1 < fin (vOf s d))
    (hhq : h0 < off t + (2 * kq + 1))
    (hhv : ((lightSeq P s t).getD h0 dflt).1 < (((⊤ : WithTop ℤ)) : EV)) :
    D.length + 2 ≤ chainLen (lightSeq P s t) h0 (off t + (2 * kq + 1)) := by
  set q := off t + (2 * kq + 1) with hq
  have hqN : q < (lightSeq P s t).length := by rw [hq, lightSeq_length]; omega
  have hqv : ((lightSeq P s t).getD q dflt).1 = (((⊤ : WithTop ℤ)) : EV) := by
    rw [hq, lightSeq_dummy P s t kq hkq]
  have hent : ∀ d ∈ D, ((lightSeq P s t).getD (ixOf P s t d) dflt).1 = fin (vOf s d) :=
    fun d hd => by rw [(ixOf_entry P s t d (hDu d hd).1).1]
  have hixq : ∀ d ∈ D, ixOf P s t d < q := fun d hd => by
    have := (hDu d hd).2; rw [ixOf, hq]; omega
  have := le_chainLen (lightSeq P s t) h0 q (h0 :: (D.map (ixOf P s t) ++ [q]))
    (by
      rw [List.pairwise_cons, List.pairwise_append, List.pairwise_map]
      refine ⟨fun n hn => ?_, ⟨hD.imp_of_mem fun ha hb hab =>
        by rw [ixOf, ixOf]; have := idxOf_lt_of_lt P s t (hDu _ ha).1 (hDu _ hb).1 hab.1; omega,
        by simp, fun n hn m hm => ?_⟩⟩
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hn
        rcases hn with ⟨d, hd, rfl⟩ | rfl
        · exact (hhd d hd).1
        · exact hhq
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
        rw [List.mem_singleton] at hm; subst hm
        exact hixq d hd)
    (by
      intro n hn
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
        at hn
      rcases hn with rfl | ⟨d, hd, rfl⟩ | rfl
      · exact hh0
      · exact (ixOf_entry P s t d (hDu d hd).1).2.2
      · exact hqN)
    (by simp)
    (by rw [← List.cons_append]; exact List.getLast?_concat)
    (by
      rw [List.pairwise_cons, List.pairwise_append, List.pairwise_map]
      refine ⟨fun n hn => ?_, ⟨hD.imp_of_mem fun ha hb hab => ?_, by simp,
        fun n hn m hm => ?_⟩⟩
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hn
        rcases hn with ⟨d, hd, rfl⟩ | rfl
        · rw [hent d hd]; exact (hhd d hd).2
        · rw [hqv]; exact hhv
      · rw [hent _ ha, hent _ hb]
        refine fin_lt_fin.2 (hab.2 _ ?_ _ ?_)
        · rw [get_union (hDu _ ha).1]; rfl
        · rw [get_union (hDu _ hb).1]; rfl
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
        rw [List.mem_singleton] at hm; subst hm
        rw [hent d hd, hqv]; exact fin_lt_top _)
  simpa using this

/-- Union slots of a chain ending at `i` (all `≤ i`), given the basket bound. -/
theorem union_of_chain (P : Par) (s : St) (t d : ℕ)
    (hp : (get s.arr d).isSome) (hb : basket P s d = t) : d ∈ unionSlots P s t :=
  mem_unionSlots.2 ⟨lt_length_of_get hp, hp, Or.inl hb⟩

theorem idxOf_le_of_le (P : Par) (s : St) (t : ℕ) {d i : ℕ} (hd : d ∈ unionSlots P s t)
    (hi : i ∈ unionSlots P s t) (hdi : d ≤ i) :
    (unionSlots P s t).idxOf d ≤ (unionSlots P s t).idxOf i := by
  rcases Nat.lt_or_ge d i with h | h
  · exact (idxOf_lt_of_lt P s t hd hi h).le
  · have : d = i := by omega
    subst this; exact le_rfl

/-- **Q8, lower bound** for one union slot `i ≤ r`. -/
theorem slot_le_dummy (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false) (t r i : ℕ)
    (hi : i ∈ unionSlots P s t) (hir : i ≤ r) : bScore P s i ≤ dummyScore P s t r := by
  rcases Nat.eq_zero_or_pos (bScore P s i) with h0 | hpos
  · omega
  obtain ⟨C, ⟨hCc, hCl, hCh⟩, hClen⟩ := bScore_attained hpos
  obtain ⟨-, hip, hiu⟩ := mem_unionSlots.1 hi
  obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.1 hip
  have hki : (unionSlots P s t).idxOf i < (unionSlots P s t).length :=
    List.idxOf_lt_length_iff.2 hi
  have hui : (unionSlots P s t)[(unionSlots P s t).idxOf i] = i := List.getElem_idxOf hki
  have hCp : ∀ d ∈ C, (get s.arr d).isSome := fun d hd => (hCc.1 d hd).2.2
  have hCle : ∀ d ∈ C, d ≠ i → d < i ∧ ∀ a ∈ get s.arr d, ∀ b ∈ get s.arr i, a < b :=
    fun d hd hdi => rel_last (R := fun i j => i < j ∧ ∀ x ∈ get s.arr i, ∀ y ∈ get s.arr j,
      x < y) hCc.2 hCl hd hdi
  unfold dummyScore
  dsimp only
  split
  · rename_i hq
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hq
    have := hq (off t + (2 * (unionSlots P s t).idxOf i + 1))
      (List.mem_range.2 (by rw [lightSeq_length]; omega))
    rw [lightSeq_dummy P s t _ hki, hui] at this
    simp at this
    exact absurd hir (by omega)
  rename_i q hq
  have hqm := List.mem_of_getLast? hq
  rw [List.mem_filter, List.mem_range] at hqm
  obtain ⟨hqN, hqd⟩ := hqm
  have hqd' := of_decide_eq_true hqd
  obtain ⟨kq, hkq, rfl, hqr⟩ := dummy_decode P s t r _ hqN hqd'.1 hqd'.2
  -- the dummy of `i` comes no later than `q`
  have hkikq : (unionSlots P s t).idxOf i ≤ kq := by
    have hdi : off t + (2 * (unionSlots P s t).idxOf i + 1) ∈
        (List.range (lightSeq P s t).length).filter (fun q =>
          decide (((lightSeq P s t).getD q (⊥, none, Kind.src)).2.2 = Kind.dummy ∧
            ∀ i ∈ ((lightSeq P s t).getD q (⊥, none, Kind.src)).2.1, i ≤ r)) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨by rw [lightSeq_length]; omega, decide_eq_true ?_⟩
      have := lightSeq_dummy P s t _ hki
      rw [hui] at this
      simp only [dflt] at this
      rw [this]
      exact ⟨rfl, fun j hj => by simp at hj; omega⟩
    by_cases h : off t + (2 * (unionSlots P s t).idxOf i + 1) = off t + (2 * kq + 1)
    · omega
    · have := (rel_last ((List.pairwise_lt_range).filter _) hq hdi h)
      omega
  by_cases ht : t = 0
  · -- basket 0: the whole chain, after the `-∞` source
    subst ht
    have hCu : ∀ d ∈ C, d ∈ unionSlots P s 0 ∧ (unionSlots P s 0).idxOf d ≤ kq := by
      intro d hd
      by_cases hdi : d = i
      · subst hdi; exact ⟨hi, hkikq⟩
      · obtain ⟨hdlt, hdv⟩ := hCle d hd hdi
        obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.1 (hCp d hd)
        have hb := basket_le_union P s I hf 0 i d vi vd hvi hiu hvd hdlt
          (hdv vd (by simp [hvd]) vi (by simp [hvi]))
        have hdu := union_of_chain P s 0 d (hCp d hd) (by omega)
        exact ⟨hdu, (idxOf_le_of_le P s 0 hdu hi hdlt.le).trans hkikq⟩
    have h0N : 0 < (lightSeq P s 0).length := by
      rw [lightSeq_length, show off 0 = 1 from rfl]; omega
    have he0 := lightSeq_zero P s 0 rfl
    have hcl := chain_build P s 0 kq hkq 0 h0N C hCc.2 hCu
      (fun d hd => ⟨by rw [ixOf, show off 0 = 1 from rfl]; omega, by rw [he0]; exact bot_lt_fin _⟩)
      (by rw [show off 0 = 1 from rfl]; omega)
      (by rw [he0]; exact WithBot.bot_lt_coe _)
    refine le_trans ?_ (le_foldr_max_nat (List.mem_map.2 ⟨0, List.mem_filter.2
      ⟨List.mem_range.2 h0N, decide_eq_true ⟨by rw [he0], by rw [he0]; simp⟩⟩, rfl⟩))
    simp only [he0, Option.elim_none, Nat.zero_add]
    omega
  · -- basket `t ≥ 1`: split at the rank-`t` element `x₀`
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hneed : k + 1 ≤ need P s i := by
      rcases hiu with h | ⟨-, h2⟩
      · unfold need; omega
      · rw [need_of_rank P s i k h2]
    obtain ⟨x₀, hx₀C, hrx⟩ := hCh k (by omega)
    obtain ⟨hxo, hxp, hkL, hlx⟩ := of_rank_eq P s x₀ k hrx
    obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.1 hxp
    have hx₀u : x₀ ∈ unionSlots P s (k + 1) :=
      mem_unionSlots.2 ⟨lt_length_of_get hxp, hxp, Or.inr ⟨by omega, hrx⟩⟩
    have hx₀i : x₀ ≤ i := by
      by_cases h : x₀ = i
      · omega
      · exact (hCle x₀ hx₀C h).1.le
    obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem hx₀C
    have hpw := hCc.2
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    obtain ⟨hp1, ⟨hx0C2, hp2⟩, hcross⟩ := hpw
    -- `C₁ · x₀` is compatible for `x₀`
    have hv0 : Valid P s x₀ (C₁ ++ [x₀]) := by
      refine ⟨⟨fun d hd => ?_, List.pairwise_append.2 ⟨hp1, by simp, fun d hd y hy => ?_⟩⟩,
        List.getLast?_concat, ?_⟩
      · rcases List.mem_append.1 hd with hd | hd
        · exact ⟨Nat.zero_le _, (hcross d hd x₀ (by simp)).1.le, hCp d (by simp [hd])⟩
        · rw [List.mem_singleton] at hd; subst hd; exact ⟨Nat.zero_le _, le_rfl, hxp⟩
      · rw [List.mem_singleton] at hy; subst hy
        exact hcross d hd y (by simp)
      · rw [need_of_rank P s x₀ k hrx]
        intro k' hk'
        rcases Nat.lt_or_ge k' k with h | h
        · obtain ⟨y, hy, hry⟩ := hCh k' (by omega)
          rcases List.mem_append.1 hy with hy | hy
          · exact ⟨y, List.mem_append_left _ hy, hry⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨y, by simp, hry⟩
            · exfalso
              obtain ⟨hxy, hxyv⟩ := hx0C2 y hy
              obtain ⟨hyo, hyp, hk'L, hly⟩ := of_rank_eq P s y k' hry
              obtain ⟨vy, hvy⟩ := Option.isSome_iff_exists.1 hyp
              have hx₀' : get P.a₀ x₀ = some vx := (I.orig_get x₀ hxo) ▸ hvx
              have hy₀ : get P.a₀ y = some vy := (I.orig_get y hyo) ▸ hvy
              have hl := layer_lt hxy hx₀' hy₀ (hxyv vx (by simp [hvx]) vy (by simp [hvy]))
              rw [hlx, hly] at hl
              have := List.pairwise_iff_getElem.1 (bLayers_sorted P.a₀ P.w P.res) k' k hk'L
                hkL h
              omega
        · have : k' = k := by omega
          subst this
          exact ⟨x₀, by simp, hrx⟩
    have hb0 := le_bScore hv0
    -- `C₂` stays in basket `t`
    have hC2u : ∀ d ∈ C₂, d ∈ unionSlots P s (k + 1) ∧
        (unionSlots P s (k + 1)).idxOf d ≤ kq := by
      intro d hd
      have hdC : d ∈ C₁ ++ x₀ :: C₂ := by simp [hd]
      by_cases hdi : d = i
      · subst hdi; exact ⟨hi, hkikq⟩
      · obtain ⟨hdlt, hdv⟩ := hCle d hdC hdi
        obtain ⟨vd, hvd⟩ := Option.isSome_iff_exists.1 (hCp d hdC)
        have hb1 := basket_le_union P s I hf (k + 1) i d vi vd hvi hiu hvd hdlt
          (hdv vd (by simp [hvd]) vi (by simp [hvi]))
        obtain ⟨hxd, hxdv⟩ := hx0C2 d hd
        have hb2 := basket_ge_src P s I hf x₀ d k vx vd hrx hvx hvd hxd
          (hxdv vx (by simp [hvx]) vd (by simp [hvd]))
        have hdu := union_of_chain P s (k + 1) d (hCp d hdC) (by omega)
        exact ⟨hdu, (idxOf_le_of_le P s (k + 1) hdu hi hdlt.le).trans hkikq⟩
    obtain ⟨hex, hkx, hxN⟩ := ixOf_entry P s (k + 1) x₀ hx₀u
    have hkind : kindOf P s (k + 1) x₀ = Kind.src := by
      simp [kindOf, hrx]
    have hcl := chain_build P s (k + 1) kq hkq (ixOf P s (k + 1) x₀) hxN C₂ hp2 hC2u
      (fun d hd => by
        obtain ⟨hxd, hxdv⟩ := hx0C2 d hd
        refine ⟨by rw [ixOf, ixOf]; have := idxOf_lt_of_lt P s (k + 1) hx₀u (hC2u d hd).1 hxd
                   omega, ?_⟩
        rw [hex]
        exact fin_lt_fin.2 (hxdv _ (by rw [get_union hx₀u]; rfl) _
          (by rw [get_union (hC2u d hd).1]; rfl)))
      (by have := idxOf_le_of_le P s (k + 1) hx₀u hi hx₀i; rw [ixOf]; omega)
      (by rw [hex]; exact fin_lt_top _)
    refine le_trans ?_ (le_foldr_max_nat (List.mem_map.2 ⟨ixOf P s (k + 1) x₀,
      List.mem_filter.2 ⟨List.mem_range.2 hxN, decide_eq_true ⟨by rw [hex, hkind],
        by rw [hex]; intro j hj; simp at hj; omega⟩⟩, rfl⟩))
    simp only [hex, Option.elim_some]
    simp only [List.length_append, List.length_cons, List.length_singleton] at hClen hb0
    omega

/-- **Q8, lower bound.** -/
theorem dummy_ge (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false) (t r : ℕ) :
    rhs8 P s t r ≤ dummyScore P s t r := by
  apply foldr_max_le
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_filter] at hi
  exact slot_le_dummy P s I hf t r i hi.1 (by simpa using hi.2)

end RangeLIS.Basket
