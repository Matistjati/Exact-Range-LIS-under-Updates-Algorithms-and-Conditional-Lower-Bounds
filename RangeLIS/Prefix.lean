import RangeLIS.DummyLB
import RangeLIS.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Q7, Q8: the combinatorial core of the KS21 prefix extension (`RESULT.md` §3)

Stated on the basket model of `Basket.lean`. `run P (init P) ops` is a copy after the
assignments `ops`; its second component is `g`, the number of elementary edits. Probability
is out of scope: these are the deterministic facts the `6g/w` bound is built on.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- **Q7a** Soundness: a copy never overestimates a prefix LIS (any state). -/
theorem answer_le (P : Par) (s : St) (r : ℕ) : answer P s r ≤ rangeLis s.arr 0 r := by
  unfold answer
  split
  · exact Nat.zero_le _
  · apply foldr_max_le
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hir : i ≤ r := by have := List.mem_range.1 hi; omega
    unfold bScore
    apply foldr_max_le
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_filter] at hc
    exact ((of_decide_eq_true hc.2).1.mono_r hir).length_le

/-- **Q7b** Missed layers: a maximum chain of the current prefix `[0, r]` misses at most
`g` of the initial layers `1 … k`, `k` the initial prefix LIS. A layer `m` is hit if the
chain contains a surviving original element of layer `m`. (Changed 2026-11-09 from
RESULT's `2g` to `g`, review SF5: a strengthening; the `2g` form is
`missed_layers_le_two`.) -/
theorem missed_layers_le (P : Par) (ops : List (ℕ × Option ℤ)) (r : ℕ) (U : List ℕ)
    (hU : IsChain (run P (init P) ops).1.arr 0 r U)
    (hlen : U.length = rangeLis (run P (init P) ops).1.arr 0 r) :
    ((Finset.Icc 1 (rangeLis P.a₀ 0 r)).filter (fun m =>
      ¬ ∃ j ∈ U, (run P (init P) ops).1.orig j = true ∧ layer P.a₀ j = m)).card
      ≤ (run P (init P) ops).2 := by
  set s := (run P (init P) ops).1 with hs
  have I : Inv P s := inv_reach P ops
  obtain ⟨Dl, In, ⟨hDl, hIn⟩, hcard⟩ := count_reach P ops
  obtain ⟨C, hC, hClen⟩ := exists_maxChain P.a₀ 0 r
  -- the surviving originals of an initial maximum chain still form a chain
  have hS : IsChain s.arr 0 r (C.filter (fun j => s.orig j)) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [List.mem_filter] at hj
      obtain ⟨h1, h2, h3⟩ := hC.1 j hj.1
      exact ⟨h1, h2, by rw [I.orig_get j hj.2]; exact h3⟩
    · refine (hC.2.filter _).imp_of_mem fun ha hb hab => ⟨hab.1, ?_⟩
      rw [List.mem_filter] at ha hb
      rw [I.orig_get _ ha.2, I.orig_get _ hb.2]
      exact hab.2
  have h1 := hS.length_le
  have hnd : ∀ {L : List ℕ}, L.Pairwise (fun i j => i < j ∧ ∀ x ∈ get s.arr i,
      ∀ y ∈ get s.arr j, x < y) → L.Nodup := fun h => h.imp fun h => ne_of_lt h.1
  have hnd₀ : ∀ {L : List ℕ}, L.Pairwise (fun i j => i < j ∧ ∀ x ∈ get P.a₀ i,
      ∀ y ∈ get P.a₀ j, x < y) → L.Nodup := fun h => h.imp fun h => ne_of_lt h.1
  -- the lost originals are in `Dl`, the new elements of `U` in `In`
  have h2 : (C.filter (fun j => !s.orig j)).length ≤ Dl.card := by
    rw [← List.toFinset_card_of_nodup (hnd₀ (hC.2.filter _))]
    apply Finset.card_le_card
    intro j hj
    rw [List.mem_toFinset, List.mem_filter] at hj
    exact hDl j (by simpa using hj.2) (hC.1 j hj.1).2.2
  have h3 : (U.filter (fun j => !s.orig j)).length ≤ In.card := by
    rw [← List.toFinset_card_of_nodup (hnd (hU.2.filter _))]
    apply Finset.card_le_card
    intro j hj
    rw [List.mem_toFinset, List.mem_filter] at hj
    exact hIn j (by simpa using hj.2) (hU.1 j hj.1).2.2
  have hCs := List.length_eq_length_filter_add (l := C) (fun j => s.orig j)
  have hUs := List.length_eq_length_filter_add (l := U) (fun j => s.orig j)
  -- the surviving originals of `U` hit distinct layers in `1 … k`
  set Uo := U.filter (fun j => s.orig j) with hUo
  have hmono : (Uo.map (layer P.a₀)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (hU.2.filter _).imp_of_mem fun ha hb hab => ?_
    rw [List.mem_filter] at ha hb
    have ga := I.orig_get _ ha.2
    have gb := I.orig_get _ hb.2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hU.1 _ ha.1).2.2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hU.1 _ hb.1).2.2
    exact layer_lt hab.1 (ga ▸ hx) (gb ▸ hy) (hab.2 x (by simp [hx]) y (by simp [hy]))
  set H := (Uo.map (layer P.a₀)).toFinset with hH
  have hHsub : H ⊆ Finset.Icc 1 (rangeLis P.a₀ 0 r) := by
    intro m hm
    rw [hH, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨j, hj, rfl⟩ := hm
    rw [hUo, List.mem_filter] at hj
    obtain ⟨-, hjr, hp⟩ := hU.1 j hj.1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
    have hx₀ : get P.a₀ j = some x := (I.orig_get j (by simpa using hj.2)) ▸ hx
    exact Finset.mem_Icc.2 ⟨layer_pos hx₀, layer_le_rangeLis hx₀ hjr⟩
  have hHcard : H.card = Uo.length := by
    rw [hH, List.toFinset_card_of_nodup (hmono.imp ne_of_lt), List.length_map]
  have hfil : (Finset.Icc 1 (rangeLis P.a₀ 0 r)).filter (fun m =>
      ¬ ∃ j ∈ U, s.orig j = true ∧ layer P.a₀ j = m) = Finset.Icc 1 (rangeLis P.a₀ 0 r) \ H := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_sdiff, hH, List.mem_toFinset, List.mem_map, hUo,
      List.mem_filter]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ⟨j, ⟨hj, ho⟩, hl⟩ => hn ⟨j, hj, by simpa using ho, hl⟩⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, fun ⟨j, hj, ho, hl⟩ => hn ⟨j, ⟨hj, by simpa using ho⟩, hl⟩⟩
  rw [hfil, Finset.card_sdiff_of_subset hHsub, Nat.card_Icc, hHcard]
  omega

/-- **Q7b′** RESULT §3's wording: at most `2g` of the layers `1 … k` are missed. -/
theorem missed_layers_le_two (P : Par) (ops : List (ℕ × Option ℤ)) (r : ℕ) (U : List ℕ)
    (hU : IsChain (run P (init P) ops).1.arr 0 r U)
    (hlen : U.length = rangeLis (run P (init P) ops).1.arr 0 r) :
    ((Finset.Icc 1 (rangeLis P.a₀ 0 r)).filter (fun m =>
      ¬ ∃ j ∈ U, (run P (init P) ops).1.orig j = true ∧ layer P.a₀ j = m)).card
      ≤ 2 * (run P (init P) ops).2 :=
  (missed_layers_le P ops r U hU hlen).trans (by omega)

/-- **Q7c** KS21's invariant in this model: while no boundary was deleted, a chain ending
at `i` contains no boundary element of rank above `need i` (chains visit baskets in order). -/
theorem chain_rank_le_need (P : Par) (ops : List (ℕ × Option ℤ))
    (hf : (run P (init P) ops).1.failed = false) (i : ℕ) (c : List ℕ)
    (hc : IsChain (run P (init P) ops).1.arr 0 i c) (hl : c.getLast? = some i) :
    ∀ j ∈ c, rank P (run P (init P) ops).1 j ≤ need P (run P (init P) ops).1 i := by
  set s := (run P (init P) ops).1 with hs
  have I : Inv P s := inv_reach P ops
  intro j hj
  have hi : i ∈ c := List.mem_of_getLast? hl
  have hpi := (hc.1 i hi).2.2
  rcases Nat.eq_zero_or_pos (rank P s j) with h0 | hpos
  · omega
  obtain ⟨k, hk⟩ : ∃ k, rank P s j = k + 1 := ⟨rank P s j - 1, by omega⟩
  obtain ⟨h1, h2, hkL, hlj⟩ := of_rank_eq P s j k hk
  have hB := bLayers_sorted P.a₀ P.w P.res
  by_cases hji : j = i
  · subst hji
    rw [need_orig P s j h1 h2, hk]
    have := (getElem_lt_iff hB (layer P.a₀ j + 1) k hkL).1 (by rw [← hlj]; omega)
    omega
  · have hR := rel_last hc.2 hl hj hji
    cases hoi : s.orig i
    · rw [need_new P s i hoi]
      exact I.newr hf i j hoi hpi hR.1 h1 hR.2
    · rw [need_orig P s i hoi hpi]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hpi
      have hx₀ : get P.a₀ j = some x := (I.orig_get j h1) ▸ hx
      have hy₀ : get P.a₀ i = some y := (I.orig_get i hoi) ▸ hy
      have hlt := layer_lt hR.1 hx₀ hy₀ (hR.2 x (by simp [hx]) y (by simp [hy]))
      have := (getElem_lt_iff hB (layer P.a₀ i + 1) k hkL).1 (by rw [← hlj]; omega)
      omega

/-- **Q7** Prefix exactness: if no boundary was deleted, and some maximum chain of the
current prefix `[0, r]` hits every boundary layer `≤ k` (`k` the initial prefix LIS),
then the copy's prefix answer is exact. This contains the new-endpoint basket argument. -/
theorem answer_exact (P : Par) (ops : List (ℕ × Option ℤ)) (r : ℕ)
    (hf : (run P (init P) ops).1.failed = false) (U : List ℕ)
    (hU : IsChain (run P (init P) ops).1.arr 0 r U)
    (hlen : U.length = rangeLis (run P (init P) ops).1.arr 0 r)
    (hhit : ∀ m ∈ bLayers P.a₀ P.w P.res, m ≤ rangeLis P.a₀ 0 r →
      ∃ j ∈ U, (run P (init P) ops).1.orig j = true ∧ layer P.a₀ j = m) :
    answer P (run P (init P) ops).1 r = rangeLis (run P (init P) ops).1.arr 0 r := by
  set s := (run P (init P) ops).1 with hs
  have I : Inv P s := inv_reach P ops
  have hB := bLayers_sorted P.a₀ P.w P.res
  apply le_antisymm (answer_le P s r)
  rcases List.eq_nil_or_concat' U with rfl | ⟨U', i, rfl⟩
  · simp only [List.length_nil] at hlen; omega
  have hlast : (U' ++ [i]).getLast? = some i := by simp
  have hiU : i ∈ U' ++ [i] := by simp
  obtain ⟨-, hir, hpi⟩ := hU.1 i hiU
  have hle : ∀ j ∈ U' ++ [i], j ≤ i := fun j hj => by
    by_cases hji : j = i
    · omega
    · exact (rel_last hU.2 hlast hj hji).1.le
  have hUi : IsChain s.arr 0 i (U' ++ [i]) :=
    ⟨fun j hj => ⟨Nat.zero_le _, hle j hj, (hU.1 j hj).2.2⟩, hU.2⟩
  -- every boundary the endpoint needs has layer `≤ k`
  have hneed : ∀ k' < need P s i, ∃ hk : k' < (bLayers P.a₀ P.w P.res).length,
      (bLayers P.a₀ P.w P.res)[k'] ≤ rangeLis P.a₀ 0 r := by
    intro k' hk'
    cases hoi : s.orig i
    · -- a new endpoint: its basket sits above an initial element of layer `B[nb - 1]`
      rw [need_new P s i hoi] at hk'
      obtain ⟨hnbL, hnb⟩ := I.newb i hoi hpi
      obtain ⟨k, hk⟩ : ∃ k, s.nb i = k + 1 := ⟨s.nb i - 1, by omega⟩
      obtain ⟨e, hei, y, hy, -, hkL, hle'⟩ := hnb k hk
      refine ⟨by omega, le_trans ?_ (hle' ▸ layer_le_rangeLis hy (by omega))⟩
      rcases Nat.lt_or_ge k' k with h | h
      · exact (List.pairwise_iff_getElem.1 hB k' k (by omega) hkL h).le
      · have : k' = k := by omega
        subst this; exact le_rfl
    · -- an original endpoint needs only boundaries up to its own layer
      rw [need_orig P s i hoi hpi] at hk'
      have hkL : k' < (bLayers P.a₀ P.w P.res).length :=
        lt_of_lt_of_le hk' (cntLt_le_length _ _)
      refine ⟨hkL, ?_⟩
      have := (getElem_lt_iff hB (layer P.a₀ i + 1) k' hkL).2 hk'
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hpi
      have hy₀ : get P.a₀ i = some y := (I.orig_get i hoi) ▸ hy
      have := layer_le_rangeLis hy₀ hir
      omega
  have hhits : HitsUpTo P s (U' ++ [i]) (need P s i) := by
    intro k' hk'
    obtain ⟨hkL, hle'⟩ := hneed k' hk'
    obtain ⟨j, hj, hoj, hlj⟩ := hhit _ (List.getElem_mem hkL) hle'
    exact ⟨j, hj, rank_eq_of P s j k' hoj (hU.1 j hj).2.2 hkL hlj⟩
  have hb : (U' ++ [i]).length ≤ bScore P s i := by
    unfold bScore
    apply le_foldr_max_nat
    refine List.mem_map.2 ⟨U' ++ [i], List.mem_filter.2 ⟨List.mem_sublists.2 ?_,
      decide_eq_true ⟨hUi, hlast, hhits⟩⟩, rfl⟩
    have := sublist_range'_of (l' := 0) (r' := i + 1) (hU.2.imp fun h => h.1) fun j hj =>
      ⟨Nat.zero_le _, by have := hle j hj; omega⟩
    rw [List.range_eq_range']
    simpa using this
  have ha : bScore P s i ≤ answer P s r := by
    unfold answer
    rw [if_neg (by simp [hf])]
    exact le_foldr_max_nat (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  omega

/-- **Q8** Dummy-target formula (3): for every basket `t` and prefix `r`, formula (3) on
the light-basket sequence equals the best `b'` over the basket and its preceding boundary at
positions `≤ r` (both sides are `0` when no union slot is `≤ r`). (Changed 2026-11-09:
the redundant hypothesis `hex : ∃ i ∈ unionSlots …, i ≤ r` was dropped, review SF3; a
strengthening.) -/
theorem dummy_formula (P : Par) (ops : List (ℕ × Option ℤ))
    (hf : (run P (init P) ops).1.failed = false) (t r : ℕ) :
    dummyScore P (run P (init P) ops).1 t r =
      (((unionSlots P (run P (init P) ops).1 t).filter (· ≤ r)).map
        (bScore P (run P (init P) ops).1)).foldr max 0 := by
  have I : Inv P (run P (init P) ops).1 := inv_reach P ops
  exact le_antisymm (dummy_le P _ I hf t r) (dummy_ge P _ I hf t r)

/-! ### Q7d: residue counting (review SF1)

The deterministic half of RESULT §3's `6g/w` bound. (a) Everything except `failed` and the
new elements' baskets is independent of `(w, res)`, so "a fixed canonical prefix LIS,
independent of the residue" is meaningful. (b) Each deletion fails at most one residue.
(c) A non-failed wrong residue `res` has a boundary layer `≡ res` missed by the chain.
Together: at most `2g` residues answer wrongly. The array/`orig`/`g` of "the" run are
written with residue `0`; by (a) any residue gives the same. -/

/-- One assignment's array, `orig` and edit count depend only on the array and `orig`. -/
theorem assign_congr (P P' : Par) (s s' : St) (p : ℕ) (o : Option ℤ) (ha : s.arr = s'.arr)
    (ho : s.orig = s'.orig) :
    (assign P s p o).1.arr = (assign P' s' p o).1.arr ∧
    (assign P s p o).1.orig = (assign P' s' p o).1.orig ∧
    (assign P s p o).2 = (assign P' s' p o).2 := by
  cases h : (get s'.arr p).isSome <;> cases o <;>
    simp [assign, delete, insert, ha, ho, h]

theorem run_congr (P P' : Par) (ops : List (ℕ × Option ℤ)) :
    ∀ s s' : St, s.arr = s'.arr → s.orig = s'.orig →
      (run P s ops).1.arr = (run P' s' ops).1.arr ∧
      (run P s ops).1.orig = (run P' s' ops).1.orig ∧ (run P s ops).2 = (run P' s' ops).2 := by
  induction ops with
  | nil => intro s s' ha ho; exact ⟨ha, ho, rfl⟩
  | cons op ops ih =>
    intro s s' ha ho
    obtain ⟨p, o⟩ := op
    obtain ⟨h1, h2, h3⟩ := assign_congr P P' s s' p o ha ho
    obtain ⟨k1, k2, k3⟩ := ih _ _ h1 h2
    simp only [run]
    exact ⟨k1, k2, by rw [h3, k3]⟩

/-- **Q7d(a)** The array, the `orig` flags and the edit count of a run do not depend on the
modulus or the residue. -/
theorem run_indep (a₀ : Arr) (w res w' res' : ℕ) (ops : List (ℕ × Option ℤ)) :
    (runI ⟨a₀, w, res⟩ ops).1.arr = (runI ⟨a₀, w', res'⟩ ops).1.arr ∧
    (runI ⟨a₀, w, res⟩ ops).1.orig = (runI ⟨a₀, w', res'⟩ ops).1.orig ∧
    (runI ⟨a₀, w, res⟩ ops).2 = (runI ⟨a₀, w', res'⟩ ops).2 :=
  run_congr _ _ ops _ _ rfl rfl

/-- **Q7d(b)** At most `#deletions` residues have a failed copy. -/
theorem failed_residues_le (a₀ : Arr) (w : ℕ) (ops : List (ℕ × Option ℤ)) :
    ((Finset.range w).filter (fun res =>
      (runI ⟨a₀, w, res⟩ ops).1.failed = true)).card ≤ dels a₀ ops := by
  have hsub : (Finset.range w).filter (fun res => (runI ⟨a₀, w, res⟩ ops).1.failed = true) ⊆
      ((delList a₀ ops).map (fun p => layer a₀ p % w)).toFinset := by
    intro res hres
    rw [Finset.mem_filter] at hres
    rcases run_failed ⟨a₀, w, res⟩ ops (init _) hres.2 with h | ⟨p, hp, hl⟩
    · simp [init] at h
    · rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, (mem_bLayers hl).2.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, length_delList]

/-- **Q7d(c)** For any maximum chain `U` of the current prefix `[0, r]`, the residues whose
copy is not failed but answers wrongly are at most the layers `1 … k` that `U` misses. -/
theorem wrong_residues_le (a₀ : Arr) (w : ℕ) (ops : List (ℕ × Option ℤ)) (r : ℕ)
    (U : List ℕ) (hU : IsChain (runI ⟨a₀, w, 0⟩ ops).1.arr 0 r U)
    (hlen : U.length = rangeLis (runI ⟨a₀, w, 0⟩ ops).1.arr 0 r) :
    ((Finset.range w).filter (fun res => (runI ⟨a₀, w, res⟩ ops).1.failed = false ∧
        answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
          rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r)).card ≤
      ((Finset.Icc 1 (rangeLis a₀ 0 r)).filter (fun m =>
        ¬ ∃ j ∈ U, (runI ⟨a₀, w, 0⟩ ops).1.orig j = true ∧ layer a₀ j = m)).card := by
  set M := (Finset.Icc 1 (rangeLis a₀ 0 r)).filter (fun m =>
    ¬ ∃ j ∈ U, (runI ⟨a₀, w, 0⟩ ops).1.orig j = true ∧ layer a₀ j = m) with hM
  have hsub : (Finset.range w).filter (fun res => (runI ⟨a₀, w, res⟩ ops).1.failed = false ∧
      answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
        rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r) ⊆ M.image (· % w) := by
    intro res hres
    rw [Finset.mem_filter] at hres
    obtain ⟨-, hf, hne⟩ := hres
    obtain ⟨ha, ho, -⟩ := run_indep a₀ w res w 0 ops
    -- Q7 for residue `res`, contrapositive: some boundary layer `≤ k` is missed by `U`
    by_contra hnot
    apply hne
    refine answer_exact ⟨a₀, w, res⟩ ops r hf U (by simpa [runI, ha] using hU)
      (by simpa [runI, ha] using hlen) fun m hm hmk => ?_
    by_contra hmiss
    apply hnot
    rw [Finset.mem_image]
    refine ⟨m, ?_, (mem_bLayers hm).2.2⟩
    rw [hM, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨(mem_bLayers hm).1, hmk⟩, fun ⟨j, hj, hoj, hlj⟩ => hmiss ⟨j, hj, ?_, hlj⟩⟩
    have : (runI ⟨a₀, w, res⟩ ops).1.orig j = (runI ⟨a₀, w, 0⟩ ops).1.orig j := by rw [ho]
    simpa [runI] using this.trans hoj
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Q7d** At most `2g` residues answer a given prefix wrongly (`dels ≤ g` plus Q7b). -/
theorem bad_residues_le (a₀ : Arr) (w : ℕ) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    ((Finset.range w).filter (fun res =>
        answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
          rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r)).card ≤
      2 * (runI ⟨a₀, w, 0⟩ ops).2 := by
  obtain ⟨U, hU, hlen⟩ := exists_maxChain (runI ⟨a₀, w, 0⟩ ops).1.arr 0 r
  have hsplit : (Finset.range w).filter (fun res =>
      answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
        rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r) ⊆
      (Finset.range w).filter (fun res => (runI ⟨a₀, w, res⟩ ops).1.failed = true) ∪
      (Finset.range w).filter (fun res => (runI ⟨a₀, w, res⟩ ops).1.failed = false ∧
        answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
          rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r) := by
    intro res hres
    rw [Finset.mem_filter] at hres
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    cases hf : (runI ⟨a₀, w, res⟩ ops).1.failed
    · exact Or.inr ⟨hres.1, rfl, hres.2⟩
    · exact Or.inl ⟨hres.1, rfl⟩
  have h1 := failed_residues_le a₀ w ops
  have h2 := wrong_residues_le a₀ w ops r U hU hlen
  have h3 : ((Finset.Icc 1 (rangeLis a₀ 0 r)).filter (fun m =>
      ¬ ∃ j ∈ U, (runI ⟨a₀, w, 0⟩ ops).1.orig j = true ∧ layer a₀ j = m)).card ≤
      (runI ⟨a₀, w, 0⟩ ops).2 := missed_layers_le ⟨a₀, w, 0⟩ ops r U hU hlen
  have h4 : dels a₀ ops ≤ (runI ⟨a₀, w, 0⟩ ops).2 := dels_le ⟨a₀, w, 0⟩ ops (init ⟨a₀, w, 0⟩)
  have h5 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  omega

/-! ### M6: basket glue (review M6) -/

/-- **M6a** In every reachable state, elements of equal nonzero rank are non-increasing in
position order (the precondition of KS21 Theorem 5 for the targets `X`). Holds without
`failed = false`. -/
theorem rank_antitone (P : Par) (ops : List (ℕ × Option ℤ)) (i j : ℕ) (hij : i < j)
    (hi : rank P (run P (init P) ops).1 i ≠ 0)
    (hj : rank P (run P (init P) ops).1 j = rank P (run P (init P) ops).1 i) :
    ∀ x ∈ get (run P (init P) ops).1.arr i, ∀ y ∈ get (run P (init P) ops).1.arr j, y ≤ x := by
  set s := (run P (init P) ops).1 with hs
  have I : Inv P s := inv_reach P ops
  intro x hx y hy
  obtain ⟨k, hk⟩ : ∃ k, rank P s i = k + 1 := ⟨rank P s i - 1, by omega⟩
  obtain ⟨hoi, -, hkL, hli⟩ := of_rank_eq P s i k hk
  obtain ⟨hoj, -, hkL', hlj⟩ := of_rank_eq P s j k (hj.trans hk)
  have hx₀ : get P.a₀ i = some x := (I.orig_get i hoi) ▸ (Option.mem_def.1 hx)
  have hy₀ : get P.a₀ j = some y := (I.orig_get j hoj) ▸ (Option.mem_def.1 hy)
  by_contra hlt
  have := layer_lt hij hx₀ hy₀ (by omega)
  rw [hli, hlj] at this
  exact lt_irrefl _ this

/-- **M6b** A non-failed copy's prefix answer is the maximum over the baskets
`0 … #boundary layers` of the formula-(3) values. -/
theorem answer_eq_max_dummy (P : Par) (ops : List (ℕ × Option ℤ))
    (hf : (run P (init P) ops).1.failed = false) (r : ℕ) :
    answer P (run P (init P) ops).1 r =
      ((List.range ((bLayers P.a₀ P.w P.res).length + 1)).map
        (fun t => dummyScore P (run P (init P) ops).1 t r)).foldr max 0 := by
  set s := (run P (init P) ops).1 with hs
  have I : Inv P s := inv_reach P ops
  have hQ8 : ∀ t, dummyScore P s t r = rhs8 P s t r := fun t => dummy_formula P ops hf t r
  simp only [hQ8]
  unfold answer
  rw [if_neg (by simp [hf])]
  apply le_antisymm
  · apply foldr_max_le
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    rcases Nat.eq_zero_or_pos (bScore P s i) with h0 | hpos
    · omega
    obtain ⟨c, ⟨hc, hcl, -⟩, -⟩ := bScore_attained hpos
    have hp := (hc.1 i (List.mem_of_getLast? hcl)).2.2
    have hb := basket_le_L P s I i hp
    have hiu : i ∈ unionSlots P s (basket P s i) :=
      mem_unionSlots.2 ⟨lt_length_of_get hp, hp, Or.inl rfl⟩
    have hir : i < r + 1 := List.mem_range.1 hi
    refine (le_rhs8 (r := r) hiu (by omega)).trans ?_
    exact le_foldr_max_nat (List.mem_map.2 ⟨basket P s i, List.mem_range.2 (by omega), rfl⟩)
  · apply foldr_max_le
    intro y hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
    apply foldr_max_le
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_filter] at hi
    have hir : i ≤ r := by simpa using hi.2
    exact le_foldr_max_nat (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)

end RangeLIS.Basket
