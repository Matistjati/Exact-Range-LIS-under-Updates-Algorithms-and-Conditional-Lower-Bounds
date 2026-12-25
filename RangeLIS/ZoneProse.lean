import RangeLIS.ZoneGrid
import RangeLIS.UpdateDefs

/-!
# Theorem Z′ in the prose's form

`research/2026-11-10-delete-phase-product/PROOF.md` §2, Theorem Z′, on the key grid: rows
`s_1 < … < s_{q′} ≤ K` of `u` alive at `K`, deaths `f_i = φ_u(s_i)`, and `E_i` by the
descending recursion `IsZoneE` (`RangeLIS/UpdateDefs.lean`). This is the form the prototype
`prod_tree.py` implements; `zone_mirror_grid` is the same fact by key reversal.

**Proof route.** `zone_mirror_prose` is derived from `zone_mirror_grid`: the columns of
`krev N Cu` past `N − K` are the rows `s_i` in reverse order (`kLam_krev`, `zcols_krev`), and
`D_j := N − E_{q′+1−j}` (`N + 1` when `E = −1`) solves the reversed recursion (`isZoneD_ofE`).
The reversed recursion reads `C_c(a, s_i − 1]` where the prose reads `C_c(a, s_i]`; `hdisj`
makes them equal (`zs_flat`).
-/

namespace RangeLIS

variable {N : ℕ} {Cc Cu : ℕ → ℕ → ℕ}

/-! ### The rows `s_i` -/

theorem zrows_pairwise (C : ℕ → ℕ → ℕ) (N K : ℕ) : (zrows C N K).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)

theorem mem_zrows {C : ℕ → ℕ → ℕ} {N K s : ℕ} :
    s ∈ zrows C N K ↔ 1 ≤ s ∧ s ≤ K ∧ K < kPhi C N s := by
  simp [zrows, Finset.mem_sort, and_assoc]

theorem zs_eq_getElem {C : ℕ → ℕ → ℕ} {N K i : ℕ}
    (hi : i - 1 < (zrows C N K).length) : zs C N K i = (zrows C N K)[i - 1] := by
  simp [zs, List.getElem?_eq_getElem hi]

theorem zs_mem {C : ℕ → ℕ → ℕ} {N K i : ℕ} (h1 : 1 ≤ i) (hq : i ≤ (zrows C N K).length) :
    1 ≤ zs C N K i ∧ zs C N K i ≤ K ∧ K < kPhi C N (zs C N K i) := by
  have hi : i - 1 < (zrows C N K).length := by omega
  rw [zs_eq_getElem hi]
  exact mem_zrows.1 (List.getElem_mem hi)

/-- `q′ = C_u(−∞, K]`: at most `τ` rows for a capped matrix. -/
theorem zrows_length (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) : (zrows Cu N K).length = Cu 0 K := by
  have hI : Finset.Icc 1 K = Finset.Ioc 0 K := by ext x; simp; omega
  rw [zrows, Finset.length_sort, kernel_rows hu (Nat.zero_le K) hK, hI]

/-! ### The recursion for `E` has a solution -/

/-- The predicate of `IsZoneE` at `i` (with `a < s_i`), given the later values `prev`. -/
def zEP (Cc Cu : ℕ → ℕ → ℕ) (N K i : ℕ) (prev : ℕ → ℤ) (a : ℕ) : Prop :=
  a < zs Cu N K i ∧
    Cc a K + ((Finset.Ioc i (zrows Cu N K).length).filter (fun i' => (a : ℤ) ≤ prev i')).card <
      ((zrows Cu N K).length - i + 1) + Cc a (zs Cu N K i)

open Classical in
/-- One step: the greatest `a` satisfying `zEP`, and `−1` if there is none. -/
noncomputable def zoneEstep (Cc Cu : ℕ → ℕ → ℕ) (N K i : ℕ) (prev : ℕ → ℤ) : ℤ :=
  if ∃ a, zEP Cc Cu N K i prev a then
    ((Nat.findGreatest (zEP Cc Cu N K i prev) (zs Cu N K i) : ℕ) : ℤ) else -1

/-- The solution, by well-founded recursion on `q′ − i`. -/
noncomputable def zoneEfun (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) (i : ℕ) : ℤ :=
  zoneEstep Cc Cu N K i
    (fun i' => if _h : i < i' ∧ i' ≤ (zrows Cu N K).length then zoneEfun Cc Cu N K i' else 0)
termination_by (zrows Cu N K).length - i
decreasing_by omega

theorem zoneEfun_eq (Cc Cu : ℕ → ℕ → ℕ) (N K i : ℕ) :
    zoneEfun Cc Cu N K i = zoneEstep Cc Cu N K i (zoneEfun Cc Cu N K) := by
  rw [zoneEfun]
  have : zEP Cc Cu N K i
      (fun i' => if _h : i < i' ∧ i' ≤ (zrows Cu N K).length then zoneEfun Cc Cu N K i' else 0) =
      zEP Cc Cu N K i (zoneEfun Cc Cu N K) := by
    funext a
    simp only [zEP]
    rw [Finset.filter_congr (q := fun i' => (a : ℤ) ≤ zoneEfun Cc Cu N K i')
      (fun i' hi => by simp only [Finset.mem_Ioc] at hi; simp [hi.1, hi.2])]
  unfold zoneEstep
  rw [this]

/-- The recursion for `E` always has a solution. -/
theorem zoneE_exists (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) : ∃ E, IsZoneE Cc Cu N K E := by
  classical
  refine ⟨zoneEfun Cc Cu N K, fun i hi1 hiq => ?_⟩
  have hEi := zoneEfun_eq Cc Cu N K i
  unfold zoneEstep at hEi
  split_ifs at hEi with h
  · obtain ⟨a0, ha0⟩ := h
    have hsp : zEP Cc Cu N K i (zoneEfun Cc Cu N K)
        (Nat.findGreatest (zEP Cc Cu N K i (zoneEfun Cc Cu N K)) (zs Cu N K i)) :=
      Nat.findGreatest_spec (m := a0) (ha0.1.le) ha0
    obtain ⟨s1, s2⟩ := hsp
    rw [hEi]
    refine ⟨by omega, by exact_mod_cast s1, fun _ => ?_, fun a ha1 ha2 hP => ?_⟩
    · simpa using s2
    · have hlt : Nat.findGreatest (zEP Cc Cu N K i (zoneEfun Cc Cu N K)) (zs Cu N K i) < a := by
        exact_mod_cast ha1
      exact Nat.findGreatest_is_greatest hlt ha2.le ⟨ha2, hP⟩
  · rw [hEi]
    refine ⟨le_rfl, by omega, fun h' => absurd h' (by norm_num), fun a _ ha2 hP => h ⟨a, ha2, hP⟩⟩

/-! ### Key reversal: columns of `krev N Cu` are rows of `Cu` -/

/-- `λ` of the reversed matrix is the reversed death: `λ'(r) = N + 1 − φ(N + 1 − r)`. -/
theorem kLam_krev {C : ℕ → ℕ → ℕ} (hC : KWin N C) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    kLam (krev N C) r = N + 1 - kPhi C N (N + 1 - r) := by
  have hge := kPhi_ge C (N := N) (s := N + 1 - r) (by omega)
  have hle := kPhi_le_succ C N (N + 1 - r)
  have hiff : ∀ a, a < r → (kLam (krev N C) r ≤ a ↔ N + 1 - kPhi C N (N + 1 - r) ≤ a) := by
    intro a har
    rw [kLam_le_iff (krev_kwin hC) har hrN]
    simp only [krev]
    rw [show N - (r - 1) = N + 1 - r by omega, show N - r = N + 1 - r - 1 by omega]
    have := kPhi_lt_iff hC (s := N + 1 - r) (b := N - a) (by omega) (by omega) (by omega)
    rw [← this]
    omega
  have h1 := kLam_le_self (krev N C) r
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := (hiff _ (by omega)).1 le_rfl; omega
  · have := (hiff _ (by omega)).2 le_rfl; omega

/-- The columns of `krev N Cu` past `N − K` are the rows `s_i`, reflected and reversed. -/
theorem zcols_krev (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) :
    zcols (krev N Cu) N (N - K) = ((zrows Cu N K).map (fun s => N + 1 - s)).reverse := by
  apply List.Pairwise.eq_of_mem_iff (zcols_pairwise _ N _)
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (zrows_pairwise Cu N K).imp_of_mem fun ha hb hab => ?_
    have := (mem_zrows.1 ha); have := (mem_zrows.1 hb); omega
  · intro r
    rw [mem_zcols, List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [kLam_krev hu (by omega) h2] at h3
      have := kPhi_le_succ Cu N (N + 1 - r)
      exact ⟨N + 1 - r, mem_zrows.2 ⟨by omega, by omega, by omega⟩, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h1, h2, h3⟩ := mem_zrows.1 hs
      refine ⟨by omega, by omega, ?_⟩
      rw [kLam_krev hu (by omega) (by omega), show N + 1 - (N + 1 - s) = s by omega]
      omega

theorem zcols_krev_length (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) :
    (zcols (krev N Cu) N (N - K)).length = (zrows Cu N K).length := by
  rw [zcols_krev hu hK]; simp

theorem zr_krev (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) {j : ℕ} (hj1 : 1 ≤ j)
    (hjq : j ≤ (zrows Cu N K).length) :
    zr (krev N Cu) N (N - K) j = N + 1 - zs Cu N K ((zrows Cu N K).length + 1 - j) := by
  have hl := zcols_krev_length hu hK
  rw [zr_eq_getElem hj1 (by omega), zs_eq_getElem (by omega)]
  simp only [zcols_krev hu hK, List.getElem_reverse, List.getElem_map, List.length_map]
  congr 2
  omega

/-- A live row of `u` is absent from `c` (by `hdisj`). -/
theorem zs_flat (hu : KWin N Cu)
    (hdisj : ∀ s, 1 ≤ s → s ≤ N →
      (∀ a, a < s → Cc a s = Cc a (s - 1)) ∨ (∀ a, a < s → Cu a s = Cu a (s - 1)))
    {K : ℕ} (hK : K ≤ N) {i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ (zrows Cu N K).length) :
    ∀ a, a < zs Cu N K i → Cc a (zs Cu N K i) = Cc a (zs Cu N K i - 1) := by
  obtain ⟨m1, m2, m3⟩ := zs_mem hi1 hiq
  rcases hdisj _ m1 (by omega) with h | h
  · exact h
  · exfalso
    have h1 := (kPhi_lt_iff hu m1 le_rfl (by omega)).1 (by omega)
    have h2 := h (zs Cu N K i - 1) (by omega)
    rw [hu.diag _ (by omega), h2, hu.diag _ (by omega)] at h1
    omega

/-! ### `D` from `E` -/

/-- `D_j = N − E_{q′+1−j}` (`N + 1` if `E = −1`). -/
def zDofE (N q : ℕ) (E : ℕ → ℤ) (j : ℕ) : ℕ :=
  if 0 ≤ E (q + 1 - j) then N - (E (q + 1 - j)).toNat else N + 1

theorem zDofE_le_iff {q : ℕ} {E : ℕ → ℤ} {j x : ℕ} (hE : E (q + 1 - j) ≤ N) (hx : x ≤ N) :
    zDofE N q E j ≤ x ↔ ((N - x : ℕ) : ℤ) ≤ E (q + 1 - j) := by
  unfold zDofE
  split_ifs with h
  · have := Int.toNat_of_nonneg h
    constructor
    · intro h'; omega
    · intro h'; omega
  · constructor
    · intro h'; omega
    · intro h'; omega

/-- The count of the reversed recursion is the count of the prose's. -/
theorem zDofE_count {q : ℕ} {E : ℕ → ℤ} (hE : ∀ i, 1 ≤ i → i ≤ q → E i ≤ N) {j x : ℕ}
    (hjq : j ≤ q) (hx : x ≤ N) :
    ((Finset.Ico 1 j).filter (fun i => zDofE N q E i ≤ x)).card =
      ((Finset.Ioc (q + 1 - j) q).filter (fun i' => ((N - x : ℕ) : ℤ) ≤ E i')).card := by
  apply Finset.card_nbij' (fun t => q + 1 - t) (fun t => q + 1 - t)
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (zDofE_le_iff (hE _ (by omega) (by omega)) hx).1 ht.2
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [zDofE_le_iff (by rw [show q + 1 - (q + 1 - t) = t by omega]; exact hE _ (by omega) ht.1.2) hx,
      show q + 1 - (q + 1 - t) = t by omega]
    exact ht.2
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
    simp only; omega
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at ht
    simp only; omega

/-- `D` built from a solution `E` of the prose recursion solves the reversed recursion. -/
theorem isZoneD_ofE (hu : KWin N Cu)
    (hdisj : ∀ s, 1 ≤ s → s ≤ N →
      (∀ a, a < s → Cc a s = Cc a (s - 1)) ∨ (∀ a, a < s → Cu a s = Cu a (s - 1)))
    {K : ℕ} (hK : K ≤ N) {E : ℕ → ℤ} (hE : IsZoneE Cc Cu N K E) :
    IsZoneD (krev N Cu) (krev N Cc) N (N - K) (zDofE N (zrows Cu N K).length E) := by
  set q := (zrows Cu N K).length with hq
  have hEN : ∀ i, 1 ≤ i → i ≤ q → E i ≤ N := fun i h1 h2 => by
    have := (hE i h1 h2).2.1; have := (zs_mem h1 h2).2.1; omega
  intro j hj1 hjq
  rw [zcols_krev_length hu hK] at hjq
  obtain ⟨e1, e2, e3, e4⟩ := hE (q + 1 - j) (by omega) (by omega)
  have hm := zs_mem (C := Cu) (N := N) (K := K) (i := q + 1 - j) (by omega) (by omega)
  have hflat := zs_flat hu hdisj hK (i := q + 1 - j) (by omega) (by omega)
  rw [zr_krev hu hK hj1 hjq]
  set s := zs Cu N K (q + 1 - j) with hs
  have hqi : q - (q + 1 - j) + 1 = j := by omega
  rw [hqi] at e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zDofE; split_ifs with h
    · have := Int.toNat_of_nonneg h; omega
    · omega
  · unfold zDofE; split_ifs <;> omega
  · intro hDN
    have h0 : 0 ≤ E (q + 1 - j) := by unfold zDofE at hDN; split_ifs at hDN with h; exact h; omega
    have ht := Int.toNat_of_nonneg h0
    set e := (E (q + 1 - j)).toNat with he
    have hD : zDofE N q E j = N - e := by unfold zDofE; simp [h0, he]
    rw [hD]
    rw [hD] at hDN
    have hcnt := zDofE_count hEN hjq (x := N - e) (by omega)
    rw [show N - (N - e) = e by omega] at hcnt
    simp only [krev]
    rw [show N - (N - e) = e by omega, show N - (N - K) = K by omega,
      show N - (N + 1 - s) = s - 1 by omega, hcnt, ← hflat e (by omega)]
    have := e3 h0
    rw [Finset.filter_congr (q := fun i' => (e : ℤ) ≤ E i') (fun i' _ => by rw [ht])] at this
    simpa [he] using this
  · intro b' hb1 hb2 hbN hP
    have hEa : E (q + 1 - j) < ((N - b' : ℕ) : ℤ) := by
      unfold zDofE at hb2
      split_ifs at hb2 with h
      · have := Int.toNat_of_nonneg h; omega
      · omega
    apply e4 (N - b') hEa (by omega)
    have hcnt := zDofE_count hEN hjq (x := b') hbN
    simp only [krev] at hP
    rw [show N - (N - K) = K by omega, show N - (N + 1 - s) = s - 1 by omega, hcnt,
      ← hflat (N - b') (by omega)] at hP
    exact hP

/-! ### Reindexing the maximum -/

theorem sup_reindex (q : ℕ) (X Y : ℕ → ℤ) (hXY : ∀ t, 1 ≤ t → t ≤ q → X t = Y (q + 1 - t)) :
    (Finset.range (q + 1)).sup' Finset.nonempty_range_add_one
        (fun j => ∑ i ∈ Finset.Icc 1 j, X i) =
      (Finset.Icc 1 (q + 1)).sup' ⟨1, by simp⟩ (fun i => ∑ i' ∈ Finset.Icc i q, Y i') := by
  have hsum : ∀ j, j ≤ q → ∑ i ∈ Finset.Icc 1 j, X i = ∑ i' ∈ Finset.Icc (q + 1 - j) q, Y i' := by
    intro j hj
    apply Finset.sum_nbij' (fun t => q + 1 - t) (fun t => q + 1 - t)
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht; exact hXY t ht.1 (by omega)
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hsum j (by omega)]
    exact Finset.le_sup' (fun i => ∑ i' ∈ Finset.Icc i q, Y i')
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  · refine Finset.sup'_le _ _ fun i hi => ?_
    have hi' := Finset.mem_Icc.1 hi
    have := hsum (q + 1 - i) (by omega)
    rw [show q + 1 - (q + 1 - i) = i by omega] at this
    rw [← this]
    exact Finset.le_sup' (fun j => ∑ i ∈ Finset.Icc 1 j, X i)
      (Finset.mem_range.2 (by omega))

/-- **Theorem Z′ (prose form).** For `a ≤ K ≤ b ≤ N`:
`max_{a ≤ m ≤ K} [C_c(a,m] + C_u(m,b]] = C_c(a,K] + C_u(K,b] +
max_{1 ≤ i ≤ q′+1} Σ_{i ≤ i′ ≤ q′} ([E_{i′} ≥ a] − [f_{i′} ≤ b])`. Needs every key absent from
one child (`hdisj`; true for point lists, whose keys contain positions): the prose reads
`C_c(a, s_i]` for `C_c(a, pred s_i]`, and with shared keys the identity fails
(`Smoke/update_stmts.py`, overlap mutant). -/
theorem zone_mirror_prose (hc : KWin N Cc) (hu : KWin N Cu)
    (hdisj : ∀ s, 1 ≤ s → s ≤ N →
      (∀ a, a < s → Cc a s = Cc a (s - 1)) ∨ (∀ a, a < s → Cu a s = Cu a (s - 1)))
    {K : ℕ} (hK : K ≤ N) {E : ℕ → ℤ} (hE : IsZoneE Cc Cu N K E) {a b : ℕ} (ha : a ≤ K) (hKb : K ≤ b) (hb : b ≤ N) :
    (((Finset.Icc a K).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) =
      (Cc a K : ℤ) + (Cu K b : ℤ) +
        (Finset.Icc 1 ((zrows Cu N K).length + 1)).sup' ⟨1, by simp⟩
          (fun i => ∑ i' ∈ Finset.Icc i (zrows Cu N K).length,
            ((if (a : ℤ) ≤ E i' then 1 else 0 : ℤ) -
              (if kPhi Cu N (zs Cu N K i') ≤ b then 1 else 0))) := by
  have hD := isZoneD_ofE hu hdisj hK hE
  rw [zone_mirror_grid hc hu hK hD ha hKb hb]
  congr 1
  have hl := zcols_krev_length hu hK
  revert hl
  generalize (zcols (krev N Cu) N (N - K)).length = n
  intro hl
  subst hl
  apply sup_reindex
  intro t ht1 htq
  set q := (zrows Cu N K).length with hq
  have hEN : E (q + 1 - t) ≤ N := by
    have := (hE (q + 1 - t) (by omega) (by omega)).2.1
    have := (zs_mem (C := Cu) (N := N) (K := K) (i := q + 1 - t) (by omega) (by omega)).2.1
    omega
  have h1 : (zDofE N q E t ≤ N - a) ↔ (a : ℤ) ≤ E (q + 1 - t) := by
    rw [zDofE_le_iff hEN (by omega), show N - (N - a) = a by omega]
  have hm := zs_mem (C := Cu) (N := N) (K := K) (i := q + 1 - t) (by omega) (by omega)
  rw [zr_krev hu hK ht1 htq, ← hq, kLam_krev hu (by omega) (by omega)]
  rw [show N + 1 - (N + 1 - zs Cu N K (q + 1 - t)) = zs Cu N K (q + 1 - t) by omega]
  have hφ := kPhi_le_succ Cu N (zs Cu N K (q + 1 - t))
  have h2 : (N - b < N + 1 - kPhi Cu N (zs Cu N K (q + 1 - t))) ↔
      kPhi Cu N (zs Cu N K (q + 1 - t)) ≤ b := by omega
  simp only [h1, h2]

end RangeLIS
