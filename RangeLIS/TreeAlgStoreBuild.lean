import RangeLIS.TreeAlgStoreMove
import RangeLIS.StaticCapKer
import RangeLIS.SharedCapTreeBasic

/-!
# A stored kernel from the cells, by the static oracle

Proofs.
* `searchS_spec`: the counted binary search is `bsearch`, with one call of the test per halving.
* `cellWin_spec`: the cells number `i, …, j` of a node are the window `(i, j + 1]` of the compact points `cpts D`
  (cell number `j` moved to position `j`), so one query of the static oracle answers for them.
* `death_spec`: the binary search over the cells finds the death of one row on the grid `0, …, n`. The translation
  from the compact grid is `SC.kPhi_transport` (`StaticCapBasic.lean`).
* `mkRows_spec`, `mkStore_spec`: row by row from the last cell on, all deaths and all unmatched columns; `O(log³ n)`
  steps for each cell.
-/

namespace RangeLIS.TreeAlg

open Steps

/-! ### Binary search -/

theorem Store.searchS_aux (P : ℕ → Steps Bool) (c : ℕ) : ∀ (k lo hi : ℕ),
    (∀ i, lo ≤ i → i < hi → (P i).cost ≤ c) → hi - lo < 2 ^ k →
    (searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 ∧ (searchS P lo hi).cost ≤ k * (c + 1) + 1 := by
  intro k
  induction k with
  | zero =>
    intro lo hi _ h
    rw [pow_zero] at h
    have hlt : ¬ lo < hi := by omega
    rw [searchS, bsearch]
    simp [hlt]
  | succ k ih =>
    intro lo hi hc h
    rw [pow_succ] at h
    rw [searchS, bsearch]
    by_cases hlt : lo < hi
    · have h1 := hc ((lo + hi) / 2) (by omega) (by omega)
      obtain ⟨a1, a2⟩ := ih lo ((lo + hi) / 2) (fun i hi1 hi2 => hc i hi1 (by omega)) (by omega)
      obtain ⟨b1, b2⟩ := ih ((lo + hi) / 2 + 1) hi (fun i hi1 hi2 => hc i (by omega) hi2) (by omega)
      simp only [hlt, ↓reduceDIte, val_bind, cost_bind, cost_tick, val_ite, cost_ite, Nat.add_mul, Nat.one_mul]
      cases (P ((lo + hi) / 2)).val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨b1, by omega⟩
      · simp only [↓reduceIte]
        exact ⟨a1, by omega⟩
    · simp [hlt]

theorem searchS_spec (P : ℕ → Steps Bool) (lo hi c N : ℕ) (hc : ∀ i, lo ≤ i → i < hi → (P i).cost ≤ c)
    (hN : hi - lo ≤ N) :
    (searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 ∧
      (searchS P lo hi).cost ≤ (Nat.log 2 N + 1) * (c + 1) + 1 :=
  Store.searchS_aux P c (Nat.log 2 N + 1) lo hi hc
    (lt_of_le_of_lt hN (Nat.lt_pow_succ_log_self (by norm_num) N))

namespace Store

open SC

theorem log_le_lgn {m n : ℕ} (h : m ≤ n) : Nat.log 2 m + 1 ≤ lgn n := by
  have : Nat.log 2 m ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  unfold lgn; omega

/-! ### Windows of consecutive cells -/

theorem cellWin_spec (τ : ℕ) {n : ℕ} {D : List Pt} (hm : D.length ≤ n) (a : ℕ) {b : ℕ} (hb : b < D.length) :
    (cellWin τ (sBuild (scArr D)).1 a b).val = posC τ (cpts D) a (b + 1) ∧
      (cellWin τ (sBuild (scArr D)).1 a b).cost ≤ 8 * lgn n ^ 2 := by
  have h1 := soH_eq D (x := a) (b := b + 1) (by omega)
  have h2 := sQuery_cost (scArr D) a b
  rw [scArr_length] at h2
  have h3 : (Nat.log 2 D.length + 1) ^ 2 ≤ lgn n ^ 2 := Nat.pow_le_pow_left (log_le_lgn hm) 2
  have h4 : 1 ≤ lgn n ^ 2 := Nat.one_le_pow _ _ (by have := two_le_lgn n; omega)
  rw [← posC_min_cap, ← h1]
  unfold soH soQ
  simp only [cellWin, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, val_ofPair, cost_ofPair,
    Nat.add_sub_cancel]
  by_cases hab : a ≤ b
  · simp only [hab, show ¬ b + 1 ≤ a by omega, ↓reduceIte, true_and]
    omega
  · simp only [hab, show b + 1 ≤ a by omega, ↓reduceIte, Nat.zero_min, true_and]
    omega

/-! ### One death -/

theorem getD_pos {D : List Pt} {i : ℕ} (hi : i < D.length) : (D.map Prod.fst).toArray.getD i 0 = D[i].1 := by
  simp [Array.getD, hi]

/-- The test of the binary search: is the row of cell `j` dead at cell `i`? -/
def deadT (τ : ℕ) (ix : SIdx) (j i : ℕ) : Steps Bool := do
  let x ← cellWin τ ix j i
  let y ← cellWin τ ix (j + 1) i
  return decide (x ≤ y)

theorem death_spec (τ : ℕ) {n : ℕ} {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (hn : ∀ p ∈ D, p.1 < n)
    (hm : D.length ≤ n) {j : ℕ} (hj : j < D.length) {i : ℕ}
    (hi : i = (searchS (deadT τ (sBuild (scArr D)).1 j) j D.length).val) :
    (if i < D.length then (D.map Prod.fst).toArray.getD i 0 + 1 else n + 1) = kPhi (posC τ D) n (D[j].1 + 1) ∧
      (searchS (deadT τ (sBuild (scArr D)).1 j) j D.length).cost ≤ lgn n * (16 * lgn n ^ 2 + 1) + 1 := by
  have hcost : ∀ i, j ≤ i → i < D.length → (deadT τ (sBuild (scArr D)).1 j i).cost ≤ 16 * lgn n ^ 2 := by
    intro i _ hi
    have h1 := (cellWin_spec τ hm j hi).2
    have h2 := (cellWin_spec τ hm (j + 1) hi).2
    simp only [deadT, cost_bind, cost_pure]
    omega
  obtain ⟨a1, a2⟩ := searchS_spec _ j D.length (16 * lgn n ^ 2) D.length hcost (by omega)
  refine ⟨?_, a2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (log_le_lgn hm)) 1)⟩
  rw [a1] at hi
  have hC : KWin D.length (posC τ (cpts D)) := posC_kwin τ (cpts_pairwise D) D.length
  have hT : ∀ i, i < D.length → ((deadT τ (sBuild (scArr D)).1 j i).val = true ↔
      posC τ (cpts D) j (i + 1) ≤ posC τ (cpts D) (j + 1) (i + 1)) := by
    intro i hi
    simp only [deadT, val_bind, val_pure, (cellWin_spec τ hm _ hi).1, decide_eq_true_eq]
  obtain ⟨b1, b2, b3, b4⟩ := bsearch_spec (fun i => (deadT τ (sBuild (scArr D)).1 j i).val) hj.le
    (fun x y h1 h2 h3 h4 => (hT y h3).2 (row_nonstep_up hC (s := j + 1) (b0 := x + 1) (by omega) (by omega)
      (by omega) (by omega) ((hT x (by omega)).1 h4)))
  rw [← hi] at b1 b2 b3 b4
  have hk : kPhi (posC τ (cpts D)) D.length (j + 1) = i + 1 := by
    apply kPhi_eq_of
    · by_cases h : i < D.length
      · exact Or.inr ⟨by omega, h, (hT i h).1 (b3 h)⟩
      · exact Or.inl (by omega)
    · intro b h1 h2 h3 h4
      have h5 := b4 (b - 1) (by omega) (by omega)
      have h6 := (hT (b - 1) (by omega)).2 (by rw [Nat.sub_add_cancel (by omega)]; exact h4)
      simp only [h6] at h5
      exact absurd h5 (by simp)
  rw [kPhi_transport τ hD hn hj, hk]
  by_cases h : i < D.length
  · simp only [h, show i + 1 ≤ D.length from h, ↓reduceIte, getD_pos h, Nat.add_sub_cancel]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [h, show ¬ i + 1 ≤ D.length from h, ↓reduceIte]

/-! ### All rows -/

/-- The rows of cells. -/
def labels (E : List Pt) : List ℕ := E.map (fun p => p.1 + 1)

theorem row_arith {l s t x y : ℕ} (hl : 2 ≤ l) (hs : s ≤ l * (16 * l ^ 2 + 1) + 1) (ht : t ≤ cMove * l ^ 2)
    (hx : x ≤ 8 * l ^ 2) (hy : y ≤ 8 * l ^ 2) : 1 + (s + (t + (x + y))) ≤ 80 * l ^ 3 := by
  have e1 : l * (16 * l ^ 2 + 1) = 16 * l ^ 3 + l := by ring
  have e2 : 2 * l ^ 2 ≤ l ^ 3 := by rw [pow_succ l 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hl
  have e3 : 2 * l ≤ l ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hl
  unfold cMove at ht
  omega

theorem mkRows_spec (τ : ℕ) {n : ℕ} {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (hn : ∀ p ∈ D, p.1 < n)
    (hm : D.length ≤ n) : ∀ (E : List Pt) (j : ℕ), D.drop j = E →
    XOK (n + 2) (fun s => if s ∈ labels E then kPhi (posC τ D) n s else 0)
        (mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray j E).val.pts 1 n ∧
      (mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray j E).val.unm.Pairwise (· < ·) ∧
      (∀ r, r ∈ (mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray j E).val.unm ↔
        r ∈ labels E ∧ posC τ D 0 (r - 1) < posC τ D 0 r) ∧
      (mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray j E).cost ≤ E.length * (80 * lgn n ^ 3) + 1 := by
  intro E
  induction E with
  | nil =>
    intro j _
    refine ⟨fun s _ _ => ?_, by simp [mkRows], fun r => by simp [mkRows, labels], by simp [mkRows]⟩
    simp [labels]
  | cons p E ih =>
    intro j hE
    have hj : j < D.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hE
      exact absurd hE (by simp)
    rw [List.drop_eq_getElem_cons hj, List.cons.injEq] at hE
    obtain ⟨hp, hE⟩ := hE
    obtain ⟨i1, i2, i3, i4⟩ := ih (j + 1) hE
    have hpn : p.1 < n := hn p (hp ▸ List.getElem_mem hj)
    have hlt : ∀ r ∈ labels E, p.1 + 1 < r := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      have h1 : (D.drop j).Pairwise (fun x y => x.1 < y.1) := hD.sublist (List.drop_sublist _ _)
      rw [List.drop_eq_getElem_cons hj, hE, hp, List.pairwise_cons] at h1
      have := h1.1 q hq
      omega
    have hnot : p.1 + 1 ∉ labels E := fun h => lt_irrefl _ (hlt _ h)
    generalize hS : mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray (j + 1) E = S at i1 i2 i3 i4
    obtain ⟨d1, d2⟩ := death_spec τ hD hn hm hj rfl
    rw [hp] at d1
    have hmove := moveX_spec (s := p.1 + 1) (d := kPhi (posC τ D) n (p.1 + 1)) i1
      (fun s _ _ => by split_ifs; exacts [kPhi_le_succ _ _ _, Nat.zero_le _]) (by omega) (by omega) (kPhi_le_succ _ _ _)
    simp only [hnot, ↓reduceIte, Nat.not_lt_zero] at hmove
    obtain ⟨m1, m2⟩ := hmove
    -- the two windows of the column
    have hC : KWin D.length (posC τ (cpts D)) := posC_kwin τ (cpts_pairwise D) D.length
    have hu : (if j = 0 then (pure 0 : Steps ℕ) else cellWin τ (sBuild (scArr D)).1 0 (j - 1)).val =
        posC τ (cpts D) 0 j ∧
        (if j = 0 then (pure 0 : Steps ℕ) else cellWin τ (sBuild (scArr D)).1 0 (j - 1)).cost ≤ 8 * lgn n ^ 2 := by
      by_cases h0 : j = 0
      · subst h0
        simp only [↓reduceIte, val_pure, cost_pure, Nat.zero_le, and_true]
        exact (hC.diag 0 (Nat.zero_le _)).symm
      · have := cellWin_spec τ hm 0 (show j - 1 < D.length by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        simpa only [h0, ↓reduceIte] using this
    obtain ⟨u1, u2⟩ := hu
    obtain ⟨v1, v2⟩ := cellWin_spec τ hm 0 hj
    have hz : pcnt D 0 = 0 := by simp [pcnt]
    have w1 : posC τ (cpts D) 0 j = posC τ D 0 p.1 := by
      rw [posC_transport τ hD 0 p.1, hz, ← hp, pcnt_at hD hj]
    have w2 : posC τ (cpts D) 0 (j + 1) = posC τ D 0 (p.1 + 1) := by
      rw [posC_transport τ hD 0 (p.1 + 1), hz, ← hp, pcnt_at_succ hD hj]
    rw [w1] at u1
    rw [w2] at v1
    have hval : (mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray j (p :: E)).val =
        ⟨(moveX (n + 2) n (p.1 + 1) none (kPhi (posC τ D) n (p.1 + 1)) S.val.pts).val,
          if posC τ D 0 p.1 < posC τ D 0 (p.1 + 1) then (p.1 + 1) :: S.val.unm else S.val.unm⟩ := by
      rw [← d1, ← u1, ← v1, ← hS]
      simp only [mkRows, val_bind, List.size_toArray, List.length_map]
      by_cases h0 : j = 0 <;> simp only [h0, ↓reduceIte] <;> rfl
    have hcost : (mkRows τ n (sBuild (scArr D)).1 (D.map Prod.fst).toArray j (p :: E)).cost =
        S.cost + (1 + ((searchS (deadT τ (sBuild (scArr D)).1 j) j D.length).cost +
          ((moveX (n + 2) n (p.1 + 1) none (kPhi (posC τ D) n (p.1 + 1)) S.val.pts).cost +
          ((if j = 0 then (pure 0 : Steps ℕ) else cellWin τ (sBuild (scArr D)).1 0 (j - 1)).cost +
          (cellWin τ (sBuild (scArr D)).1 0 j).cost)))) := by
      rw [← d1, ← hS]
      simp only [mkRows, cost_bind, cost_tick, List.size_toArray, List.length_map]
      rw [Nat.add_left_comm]
      by_cases h0 : j = 0 <;> simp only [h0, ↓reduceIte] <;> rfl
    refine ⟨?_, ?_, fun r => ?_, ?_⟩
    · rw [hval]
      refine XOK_congr m1 fun s _ _ => ?_
      by_cases h : s = p.1 + 1
      · subst h; simp [labels]
      · have e : s ∈ labels (p :: E) ↔ s ∈ labels E := by simp [labels, h]
        rw [Function.update_of_ne h]
        by_cases hs : s ∈ labels E
        · rw [ite_eq_left hs, ite_eq_left (e.2 hs)]
        · rw [ite_eq_right hs, ite_eq_right (mt e.1 hs)]
    · rw [hval]
      dsimp only
      split_ifs
      · exact List.pairwise_cons.2 ⟨fun r hr => hlt r ((i3 r).1 hr).1, i2⟩
      · exact i2
    · rw [hval]
      dsimp only
      have hl : r ∈ labels (p :: E) ↔ r = p.1 + 1 ∨ r ∈ labels E := by simp [labels]
      rw [hl]
      split_ifs with h
      · rw [List.mem_cons, i3 r]
        constructor
        · rintro (rfl | h1)
          · exact ⟨Or.inl rfl, by rwa [Nat.add_sub_cancel]⟩
          · exact ⟨Or.inr h1.1, h1.2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · rw [i3 r]
        constructor
        · exact fun h1 => ⟨Or.inr h1.1, h1.2⟩
        · rintro ⟨rfl | h1, h2⟩
          · rw [Nat.add_sub_cancel] at h2; exact absurd h2 h
          · exact ⟨h1, h2⟩
    · rw [hcost, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := row_arith (two_le_lgn n) d2 m2 u2 v2
      omega

/-! ### The whole kernel -/

theorem length_le_of_pos {n : ℕ} {L : List Pt} (hL : (L.map Prod.fst).Nodup) (hn : ∀ p ∈ L, p.1 < n) :
    L.length ≤ n := by
  have h : (L.map Prod.fst).toFinset ⊆ Finset.range n := fun i hi => by
    simp only [List.mem_toFinset, List.mem_map] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    exact Finset.mem_range.2 (hn p hp)
  have := Finset.card_le_card h
  rwa [List.toFinset_card_of_nodup hL, List.length_map, Finset.card_range] at this

theorem msort_eq_posSort {L : List Pt} (hL : (L.map Prod.fst).Nodup) : (msort posLe L.length L).1 = posSort L := by
  have hp := msort_perm posLe L.length L
  have hnd : ((msort posLe L.length L).1.map Prod.fst).Pairwise (· ≠ ·) := (hp.map Prod.fst).nodup_iff.2 hL
  rw [List.pairwise_map] at hnd
  exact pos_eq_of_mem_iff (((SH.msort_posLe_pairwise L.length L le_rfl).and hnd).imp fun h => lt_of_le_of_ne h.1 h.2)
    (posSort_strict hL) fun x => by rw [hp.mem_iff, mem_posSort]

theorem store_arith {l m A B R : ℕ} (hl : 2 ≤ l) (hA : A ≤ 4 * m * l + 1) (hB : B ≤ 80 * (m + 1) * l ^ 2)
    (hR : R ≤ m * (80 * l ^ 3) + 1) :
    1 + (m + 1 + (A + (m + 1 + (B + (m + 1 + (m + 1 + R)))))) ≤ cStore * (m + 1) * l ^ 3 := by
  have h2 : 2 * l ^ 2 ≤ l ^ 3 := by rw [pow_succ l 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hl
  have h3 : 2 * l ≤ l ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hl
  have a1 := Nat.mul_le_mul_left (m + 1) h2
  have a2 := Nat.mul_le_mul_left (m + 1) h3
  have a3 := Nat.mul_le_mul_left (m + 1) hl
  have e1 : 4 * m * l ≤ 4 * ((m + 1) * l) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have e2 : 80 * (m + 1) * l ^ 2 = 80 * ((m + 1) * l ^ 2) := Nat.mul_assoc _ _ _
  have e3 : m * (80 * l ^ 3) ≤ 80 * ((m + 1) * l ^ 3) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have e4 : (m + 1) * (2 * l ^ 2) = 2 * ((m + 1) * l ^ 2) := Nat.mul_left_comm _ _ _
  have e5 : (m + 1) * (2 * l) = 2 * ((m + 1) * l) := Nat.mul_left_comm _ _ _
  unfold cStore
  rw [Nat.mul_assoc]
  omega

end Store

open Store SC

/-- **A kernel from the cells.** -/
theorem mkStore_spec (τ : ℕ) {n : ℕ} {L : List Pt} (hL : (L.map Prod.fst).Nodup) (hn : ∀ p ∈ L, p.1 < n) :
    KerOf n (posC τ (posSort L)) (mkStore τ n L).val ∧
      (mkStore τ n L).cost ≤ cStore * (L.length + 1) * lgn n ^ 3 := by
  have hD := posSort_strict hL
  have hnD : ∀ p ∈ posSort L, p.1 < n := fun p hp => hn p (mem_posSort.1 hp)
  have hlen : (posSort L).length = L.length := (posSort_perm L).length_eq
  have hmL := length_le_of_pos hL hn
  have hms := msort_eq_posSort hL
  obtain ⟨r1, r2, r3, r4⟩ := mkRows_spec τ hD hnD (by omega) (posSort L) 0 List.drop_zero
  have hval : (mkStore τ n L).val =
      (mkRows τ n (sBuild (scArr (posSort L))).1 ((posSort L).map Prod.fst).toArray 0 (posSort L)).val := by
    simp only [mkStore, val_bind, val_lenL, val_ofPair, val_mapL, val_toArrayL, hms]
    rfl
  have hcost : (mkStore τ n L).cost = 1 + (L.length + 1 + ((msort posLe L.length L).2 + (L.length + 1 +
      ((sBuild (scArr (posSort L))).2 + (L.length + 1 + (L.length + 1 +
      (mkRows τ n (sBuild (scArr (posSort L))).1 ((posSort L).map Prod.fst).toArray 0 (posSort L)).cost)))))) := by
    simp only [mkStore, cost_bind, cost_tick, cost_lenL, val_lenL, cost_ofPair, val_ofPair, cost_mapL, val_mapL,
      cost_toArrayL, val_toArrayL, hms, List.length_map, hlen]
    rfl
  constructor
  · rw [hval]
    refine ⟨XOK_congr' r1 fun s h1 h2 => ?_, r2, fun r => ?_⟩
    · by_cases h : s ∈ labels (posSort L)
      · exact Or.inl (by simp only [h, ↓reduceIte])
      · simp only [h, ↓reduceIte]
        refine Or.inr ⟨Nat.zero_le _, (kPhi_absent τ (posSort L) h1 (by omega) fun p hp e => h ?_).le⟩
        exact List.mem_map.2 ⟨p, hp, e⟩
    · rw [r3 r]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
        have := hnD p hp
        exact ⟨by omega, by omega, h2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h3⟩
        by_contra h
        have := posC_absent_col τ (posSort L) (r := r) (fun p hp e => h (List.mem_map.2 ⟨p, hp, e⟩)) 0
        omega
  · rw [hcost]
    have h1 := msort_cost posLe L.length (Nat.log 2 L.length + 1) L
      (Nat.lt_pow_succ_log_self (by norm_num) L.length).le
    have h2 := sBuild_cost (scArr (posSort L))
    rw [scArr_length, hlen] at h2
    rw [hlen] at r4
    have h3 := log_le_lgn hmL
    refine store_arith (two_le_lgn n) (h1.trans ?_) (h2.trans ?_) r4
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) 1
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)

end RangeLIS.TreeAlg
