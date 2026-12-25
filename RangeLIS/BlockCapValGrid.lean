import RangeLIS.BlockCapFold
import RangeLIS.StaticMain
import RangeLIS.KernelGrid
import RangeLIS.Steps

/-!
# The node of a block and the grid of its keys

Definitions: `RangeLIS/BlockCapDefs.lean` (`mkNode`, `winS`, `gapS`). Prose: `solution/RESULT.md`
§1 (the fold), §2 (the transposed oracle of a node).

A node holds the points `D` (`NodeHolds`, `mkNode_holds`). Let `κ₁ < … < κ_m` be their keys. The
grid of the piece is `0 … 2m + 1`: `2k` is `κ_k` (`0` is `−∞`), `2k + 1` is the gap above `κ_k`.
`gridThr` reads a grid index as a key: `2k ↦ κ_k`, `2k + 1 ↦` the last key below `κ_{k+1}`,
`2m + 1 ↦` a key `M` above everything. Then
* `winS` is the capped window of `D` between two indices (`winS_val`), a window matrix on the grid
  (`winS_kwin`);
* a key `x ≤ M` which is not in `D` is `≤ gridThr b` iff its gap is `≤ b` (`le_thr_iff_gap`);
* the profile of `P ++ D` at `gridThr b` is the fold on the grid (`capProf_thr`).
-/

namespace RangeLIS

open Steps

/-! ### Nodes -/

/-- The keys of `D`, increasing. -/
def nodeKeys (D : List Pt) : List Key := (keySort D).map key

/-- The node `nd` holds the points `D` (positions increasing). -/
structure NodeHolds (nd : BlockNode) (D : List Pt) : Prop where
  pw : D.Pairwise (fun x y => x.1 < y.1)
  keys_eq : nd.keys = (nodeKeys D).toArray
  idx_eq : nd.idx = (sBuild ((keySort D).map fun p => (some (p.1 : ℤ) : Option ℤ))).1

theorem keySort_perm (D : List Pt) : (keySort D).Perm D := List.perm_insertionSort _ D

theorem mem_nodeKeys {D : List Pt} {k : Key} : k ∈ nodeKeys D ↔ ∃ p ∈ D, key p = k := by
  unfold nodeKeys
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, h⟩; exact ⟨p, (keySort_perm D).mem_iff.1 hp, h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, (keySort_perm D).mem_iff.2 hp, h⟩

theorem nodup_of_pw {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) : D.Nodup :=
  hD.imp fun h e => by subst e; exact lt_irrefl _ h

theorem nodeKeys_pairwise {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) :
    (nodeKeys D).Pairwise (· < ·) := by
  unfold nodeKeys
  rw [List.pairwise_map]
  have hnd : (keySort D).Nodup := (keySort_perm D).nodup_iff.2 (nodup_of_pw hD)
  exact ((keySort_sorted D).and hnd).imp fun ⟨h1, h2⟩ =>
    lt_of_le_of_ne h1 fun e => h2 (key_inj e)

theorem mkNode_holds {A : Array (Option ℤ)} {lo len : ℕ}
    (hD : (cellPts A lo len).val.Pairwise (fun x y => x.1 < y.1)) :
    NodeHolds (mkNode A lo len).val (cellPts A lo len).val := by
  set D := (cellPts A lo len).val with hDdef
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  have hs : (msort keyLe D.length D).1 = keySort D :=
    List.Perm.eq_of_pairwise' (r := fun p q : Pt => key p ≤ key q)
      (msort_keyLe_pairwise _ D le_rfl) (keySort_sorted D)
      ((msort_perm _ _ _).trans (keySort_perm D).symm)
  refine ⟨hD, ?_, ?_⟩
  · change ((msort keyLe D.length D).1.map key).toArray = _
    rw [hs]; rfl
  · change (sBuild ((msort keyLe D.length D).1.map fun p => (some (p.1 : ℤ) : Option ℤ))).1 = _
    rw [hs]

/-! ### The window oracle -/

/-- A filter that keeps exactly the indices `i ≤ q < j`. -/
theorem filter_eq_drop_take {α : Type} (p : α → Bool) : ∀ (L : List α) (i j : ℕ),
    (∀ q (h : q < L.length), p L[q] = true ↔ i ≤ q ∧ q < j) → L.filter p = (L.take j).drop i
  | [], i, j, _ => by simp
  | x :: L, i, j, h => by
    have h0 := h 0 (by simp)
    have hs : ∀ q (hq : q < L.length), p L[q] = true ↔ i ≤ q + 1 ∧ q + 1 < j := fun q hq => by
      have := h (q + 1) (by simpa using hq)
      simpa using this
    simp only [List.getElem_cons_zero] at h0
    rcases j with _ | j
    · rw [List.take_zero, List.drop_nil, List.filter_eq_nil_iff]
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hy
      rw [h q hq]; omega
    · rw [List.take_succ_cons]
      rcases i with _ | i
      · rw [List.filter_cons_of_pos (h0.2 ⟨le_rfl, by omega⟩), List.drop_zero,
          filter_eq_drop_take p L 0 j (fun q hq => by rw [hs q hq]; omega), List.drop_zero]
      · rw [List.filter_cons_of_neg (fun hp => by have := h0.1 hp; omega), List.drop_succ_cons,
          filter_eq_drop_take p L i j (fun q hq => by rw [hs q hq]; omega)]

section Win

variable {D : List Pt}

/-- A window of `D` between two of its keys is a range of indices of the transposed sequence. -/
theorem winD_nodeKeys (hD : D.Pairwise (fun x y => x.1 < y.1)) {i j : ℕ}
    (hi : i ≤ (nodeKeys D).length) (hj : j ≤ (nodeKeys D).length) :
    winD D (kAt (nodeKeys D) i) (kAt (nodeKeys D) j) =
      lis ((((keySort D).take j).drop i).map fun p => (p.1 : ℤ)) := by
  have hks := nodeKeys_pairwise hD
  have hlen : (nodeKeys D).length = (keySort D).length := by simp [nodeKeys]
  rw [winD_eq_transpose D hD, filter_eq_drop_take _ (keySort D) i j fun q hq => ?_]
  have hk : (key (keySort D)[q] : WithBot Key) = kAt (nodeKeys D) (q + 1) := by
    rw [kAt_succ _ (by omega)]
    simp [nodeKeys]
  rw [inWin_kAt_iff hks hi hj (by omega : q + 1 ≤ _) hk]
  omega

theorem rangeLis_transposed (L : List Pt) {i j : ℕ} (hij : i < j) :
    rangeLis (L.map fun p => (some (p.1 : ℤ) : Option ℤ)) i (j - 1) =
      lis (((L.take j).drop i).map fun p => (p.1 : ℤ)) := by
  unfold rangeLis seg vals
  rw [show j - 1 + 1 = j by omega, ← List.map_take, ← List.map_drop, List.filterMap_map]
  congr 1
  rw [← List.filterMap_eq_map]
  rfl

/-- **`winS` is the capped window of the node's points on the grid.** -/
theorem winS_val (τ : ℕ) {nd : BlockNode} (h : NodeHolds nd D) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ 2 * (nodeKeys D).length + 1) :
    (winS τ nd a b).val = gridC τ D (nodeKeys D) (a / 2) (b / 2) := by
  have hval : (winS τ nd a b).val =
      if a / 2 < b / 2 then min (sQuery nd.idx (a / 2) (b / 2 - 1)).1 τ else 0 := by
    simp only [winS, val_bind, val_ite, val_pure, val_ofPair]
  rw [hval, gridC_eq]
  split_ifs with hlt
  · rw [h.idx_eq, static_query_correct, rangeLis_transposed _ hlt,
      winD_nodeKeys h.pw (by omega) (by omega)]
  · rw [show a / 2 = b / 2 by omega, winD_self]; simp

/-- Doubling the grid (a gap above every index) keeps a window matrix. -/
theorem kwin_half {m : ℕ} {C : ℕ → ℕ → ℕ} (hC : KWin m C) :
    KWin (2 * m + 1) (fun a b => C (a / 2) (b / 2)) := by
  refine ⟨fun a ha => hC.diag _ (by omega), fun a b hab hb => ?_, fun a b hab hb => ?_,
    fun a a' b b' h1 h2 h3 h4 => hC.monge _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩
  · rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
    · simp only [show (2 * k + 1) / 2 = 2 * k / 2 by omega]; omega
    · have := hC.stepR (a / 2) k (by omega) (by omega)
      simp only [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      exact this
  · rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · simp only [show (2 * k + 1) / 2 = 2 * k / 2 by omega]; omega
    · simp only [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      rcases Nat.lt_or_ge k (b / 2) with h | h
      · exact hC.stepL k (b / 2) h (by omega)
      · omega

theorem winS_kwin (τ : ℕ) {nd : BlockNode} (h : NodeHolds nd D) :
    KWin (2 * (nodeKeys D).length + 1) (oracleVal (winS τ nd)) :=
  kf_kwin_congr (kwin_half (gridC_kwin τ h.pw (nodeKeys_pairwise h.pw)
    fun p hp => mem_nodeKeys.2 ⟨p, hp, rfl⟩)) fun _ _ hab hb => winS_val τ h hab hb

end Win

/-! ### Grid indices as keys -/

/-- The key of grid index `b`, for the keys `ks` of a piece and a key `M` above everything:
`2k ↦ κ_k` (`−∞` for `k = 0`), `2k + 1 ↦` the last key below `κ_{k+1}`, or `M` for `k = m`. -/
def gridThr (ks : List Key) (M : Key) (b : ℕ) : WithBot Key :=
  if b % 2 = 0 then kAt ks (b / 2)
  else if h : b / 2 < ks.length then ((predK ks[b / 2] : Key) : WithBot Key) else (M : WithBot Key)

section Thr

variable {ks : List Key} {M : Key}

theorem thr_even (k : ℕ) : gridThr ks M (2 * k) = kAt ks k := by
  unfold gridThr
  rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem thr_odd {k : ℕ} (hk : k < ks.length) :
    gridThr ks M (2 * k + 1) = ((predK ks[k] : Key) : WithBot Key) := by
  have e : (2 * k + 1) / 2 = k := by omega
  unfold gridThr
  rw [ite_eq_right (by omega)]
  simp only [e, hk, dite_true]

theorem thr_top : gridThr ks M (2 * ks.length + 1) = (M : WithBot Key) := by
  have e : (2 * ks.length + 1) / 2 = ks.length := by omega
  unfold gridThr
  rw [ite_eq_right (by omega)]
  simp only [e, lt_irrefl, dite_false]

theorem coe_le_predK {k : ℕ} (hk : k < ks.length) (x : Key) :
    (x : WithBot Key) ≤ ((predK ks[k] : Key) : WithBot Key) ↔
      (x : WithBot Key) < kAt ks (k + 1) := by
  rw [kAt_succ ks hk, WithBot.coe_le_coe, le_predK, WithBot.coe_lt_coe]

/-- A key of the piece, number `i`, is below the grid index `b` iff `i ≤ b / 2`. -/
theorem kAt_le_thr_iff (hks : ks.Pairwise (· < ·)) (hM : ∀ k ∈ ks, k ≤ M) {i b : ℕ}
    (hi : 1 ≤ i) (him : i ≤ ks.length) (hb : b ≤ 2 * ks.length + 1) :
    kAt ks i ≤ gridThr ks M b ↔ i ≤ b / 2 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
  · rw [thr_even, kAt_le_iff hks him (by omega)]; omega
  · rcases Nat.lt_or_ge k ks.length with hk | hk
    · rw [thr_odd hk, kAt_succ ks (by omega), coe_le_predK hk, ← kAt_succ ks (by omega),
        kAt_lt_iff hks him (by omega)]
      omega
    · obtain rfl : k = ks.length := by omega
      rw [thr_top, kAt_succ ks (by omega)]
      exact ⟨fun _ => by omega, fun _ => WithBot.coe_le_coe.2 (hM _ (List.getElem_mem _))⟩

/-- A key `x ≤ M` that is not in the piece and has `r` keys of the piece below it is below the
grid index `b` iff its gap `2r + 1` is `≤ b`. -/
theorem le_thr_iff_gap {x : Key} (hxM : x ≤ M) (hx : x ∉ ks) {r : ℕ} (hr : r ≤ ks.length)
    (hrk : ∀ i ≤ ks.length, kAt ks i ≤ (x : WithBot Key) ↔ i ≤ r) {b : ℕ}
    (hb : b ≤ 2 * ks.length + 1) : (x : WithBot Key) ≤ gridThr ks M b ↔ 2 * r + 1 ≤ b := by
  have hne : ∀ i ≤ ks.length, (x : WithBot Key) ≠ kAt ks i := by
    intro i hi e
    rcases i with _ | i
    · simp [kAt] at e
    · rw [kAt_succ ks (by omega)] at e
      exact hx (WithBot.coe_injective e ▸ List.getElem_mem _)
  have hlt : ∀ i ≤ ks.length, (x : WithBot Key) < kAt ks i ↔ r < i := fun i hi => by
    rw [← not_le, hrk i hi, not_le]
  rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
  · rw [thr_even, le_iff_lt_or_eq, hlt k (by omega)]
    exact ⟨fun h => h.elim (fun h => by omega) fun e => absurd e (hne k (by omega)),
      fun h => Or.inl (by omega)⟩
  · rcases Nat.lt_or_ge k ks.length with hk | hk
    · rw [thr_odd hk, coe_le_predK hk, hlt (k + 1) (by omega)]; omega
    · obtain rfl : k = ks.length := by omega
      rw [thr_top]
      exact ⟨fun _ => by omega, fun _ => WithBot.coe_le_coe.2 hxM⟩

theorem predK_lt (k : Key) : predK k < k := (le_predK _ _).1 le_rfl

/-- `gridThr` is nondecreasing on the grid. -/
theorem gridThr_mono (hks : ks.Pairwise (· < ·)) (hM : ∀ k ∈ ks, k ≤ M) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ 2 * ks.length + 1) : gridThr ks M a ≤ gridThr ks M b := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · rw [thr_even]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [kAt]
    · exact (kAt_le_thr_iff hks hM hk (by omega) hb).2 (by omega)
  · rcases Nat.lt_or_ge k ks.length with hk | hk
    · rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rw [thr_odd hk]
        refine le_trans (WithBot.coe_le_coe.2 (predK_lt ks[k]).le) ?_
        rw [← kAt_succ ks hk]
        exact (kAt_le_thr_iff hks hM (by omega) (by omega) hb).2 (by omega)
    · rw [show b = 2 * k + 1 by omega]

end Thr

/-! ### The profile on the grid -/

section Profile

variable {τ : ℕ} {P D : List Pt} {M : Key}

/-- A window of `D` from a key `u` with exactly `i` keys of `D` below it, up to a grid index. -/
theorem winD_thr (hD : D.Pairwise (fun x y => x.1 < y.1)) (hM : ∀ k ∈ nodeKeys D, k ≤ M)
    {u : WithBot Key} {i b : ℕ} (hi : i ≤ (nodeKeys D).length)
    (hu : ∀ q, 1 ≤ q → q ≤ (nodeKeys D).length → (kAt (nodeKeys D) q ≤ u ↔ q ≤ i))
    (hb : b ≤ 2 * (nodeKeys D).length + 1) :
    winD D u (gridThr (nodeKeys D) M b) =
      winD D (kAt (nodeKeys D) i) (kAt (nodeKeys D) (b / 2)) := by
  have hks := nodeKeys_pairwise hD
  unfold winD
  congr 2
  apply List.filter_congr
  intro p hp
  obtain ⟨q, hq1, hqm, hq⟩ := exists_kAt (mem_nodeKeys.2 ⟨p, hp, rfl⟩ : key p ∈ nodeKeys D)
  rw [Bool.eq_iff_iff, inWin_kAt_iff hks hi (by omega) hqm hq, inWin_iff, hq,
    kAt_le_thr_iff hks hM hq1 hqm hb, ← not_le, hu q hq1 hqm, not_le]

/-- **The fold on the grid.** With the profile of `P` read at the keys of the grid, one fold step
with the windows of `D` gives the profile of `P ++ D` there. -/
theorem capProf_thr (hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1))
    (hM : ∀ p ∈ P ++ D, key p ≤ M) (rk : Key → ℕ)
    (hrk : ∀ x, rk x ≤ (nodeKeys D).length ∧
      ∀ i ≤ (nodeKeys D).length, kAt (nodeKeys D) i ≤ (x : WithBot Key) ↔ i ≤ rk x)
    (hPnot : ∀ p ∈ P, key p ∉ nodeKeys D) {b : ℕ} (hb : b ≤ 2 * (nodeKeys D).length + 1) :
    capProf τ (P ++ D) (gridThr (nodeKeys D) M b) =
      vecStep τ (fun b => capProf τ P (gridThr (nodeKeys D) M b))
        (fun a b => gridC τ D (nodeKeys D) (a / 2) (b / 2)) b := by
  have hD : D.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.1 hPD).2.1
  have hks := nodeKeys_pairwise hD
  have hMD : ∀ k ∈ nodeKeys D, k ≤ M := fun k hk => by
    obtain ⟨p, hp, rfl⟩ := mem_nodeKeys.1 hk
    exact hM p (List.mem_append_right _ hp)
  unfold vecStep
  apply le_antisymm
  · -- a longest chain splits at the largest key of its `P` part, which lies in a gap
    obtain ⟨u, -, hub, hu, hW⟩ := split_win_le P D ⊥ (gridThr (nodeKeys D) M b) bot_le
    obtain ⟨i, hib, hPi, hDi⟩ : ∃ i ≤ b, winD P ⊥ u ≤ winD P ⊥ (gridThr (nodeKeys D) M i) ∧
        winD D u (gridThr (nodeKeys D) M b) =
          winD D (kAt (nodeKeys D) (i / 2)) (kAt (nodeKeys D) (b / 2)) := by
      rcases hu with rfl | ⟨x, hx, rfl⟩
      · refine ⟨0, Nat.zero_le _, winD_mono P le_rfl bot_le, ?_⟩
        refine winD_thr hD hMD (Nat.zero_le _) (fun q hq1 hqm => ?_) hb
        rw [show (⊥ : WithBot Key) = kAt (nodeKeys D) 0 by simp [kAt],
          kAt_le_iff hks hqm (Nat.zero_le _)]
      · obtain ⟨hr, hr'⟩ := hrk (key x)
        have hxM := hM x (List.mem_append_left _ hx)
        have hgap := fun {b} => le_thr_iff_gap (b := b) hxM (hPnot x hx) hr hr'
        refine ⟨2 * rk (key x) + 1, (hgap hb).1 hub,
          winD_mono P le_rfl ((hgap (by omega)).2 le_rfl), ?_⟩
        rw [show (2 * rk (key x) + 1) / 2 = rk (key x) by omega]
        exact winD_thr hD hMD hr (fun q _ hqm => hr' q hqm) hb
    have hsup := Finset.le_sup (f := fun m => capProf τ P (gridThr (nodeKeys D) M m) +
      gridC τ D (nodeKeys D) (m / 2) (b / 2)) (Finset.mem_Icc.2 ⟨Nat.zero_le _, hib⟩)
    simp only [gridC_eq, capProf] at hsup ⊢
    omega
  · rcases le_total τ (winD (P ++ D) ⊥ (gridThr (nodeKeys D) M b)) with hτ | hτ
    · unfold capProf; omega
    · have : (Finset.Icc 0 b).sup (fun m => capProf τ P (gridThr (nodeKeys D) M m) +
          gridC τ D (nodeKeys D) (m / 2) (b / 2)) ≤
            winD (P ++ D) ⊥ (gridThr (nodeKeys D) M b) := by
        refine Finset.sup_le fun i hi => ?_
        have hib := (Finset.mem_Icc.1 hi).2
        have hg := glue_win_le P D hPD ⊥ (gridThr (nodeKeys D) M i) (gridThr (nodeKeys D) M b)
          bot_le (gridThr_mono hks hMD hib hb)
        rw [winD_thr hD hMD (i := i / 2) (by omega)
          (fun q hq1 hqm => kAt_le_thr_iff hks hMD hq1 hqm (by omega)) hb] at hg
        simp only [gridC_eq, capProf]
        omega
      exact le_min (le_trans (min_le_left _ _) this) (min_le_right _ _)

end Profile

end RangeLIS
