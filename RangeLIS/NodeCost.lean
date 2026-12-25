import RangeLIS.BSearch
import RangeLIS.ZoneGrid

/-!
# Theorem U, cost: oracle calls of one node update

Definitions (`zoneDs`, `nodeCost`, the cost model) in `RangeLIS/UpdateDefs.lean`. Prose:
`research/2026-11-10-delete-phase-product/PROOF.md` §3, "Cost". Also the two facts that make
the entry of Theorem Z a product of two unit-Monge matrices with at most `q` points each
(the product itself is quoted: Tiskin; GGK25 Theorems 1.1, 1.2): the finite `D_j` are distinct,
the `λ_j ≥ 1` are distinct, and the entry depends on `(a, b)` only through the ranks
`#{j : λ_j ≤ a}` and `#{j : D_j ≤ b}`.
-/

namespace RangeLIS

variable {τ N : ℕ} {Cold Cc Cu : ℕ → ℕ → ℕ}

/-! ### Helpers -/

/-- A fold that adds at most `B` per element. -/
theorem foldl_snd_le {α β : Type*} (f : β × ℕ → α → β × ℕ) (B : ℕ)
    (hf : ∀ acc x, (f acc x).2 ≤ acc.2 + B) :
    ∀ (l : List α) (acc : β × ℕ), (l.foldl f acc).2 ≤ acc.2 + l.length * B := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (f acc x)
    have h2 := hf acc x
    rw [Nat.succ_mul]
    omega

/-- A binary search over a sub-range of `[0, N+1)` makes at most `⌊log₂(N+1)⌋ + 1` probes. -/
theorem bsearch_probes_le (P : ℕ → Bool) {lo hi N : ℕ} (h : hi - lo ≤ N + 1) :
    (bsearch P lo hi).2 ≤ Nat.log 2 (N + 1) + 1 :=
  (bsearch_probes P lo hi).trans (Nat.add_le_add_right (Nat.log_mono_right h) 1)

/-! ### Cost -/

/-- The sequential LOCATE makes at most `q (⌊log₂(N+1)⌋ + 1)` probes. -/
theorem zoneDs_probes (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) :
    (zoneDs Cc Cu N K).2 ≤ (zcols Cc N K).length * (Nat.log 2 (N + 1) + 1) := by
  unfold zoneDs
  refine (foldl_snd_le _ (Nat.log 2 (N + 1) + 1) ?_ _ _).trans ?_
  · intro acc j0
    exact Nat.add_le_add_left (bsearch_probes_le _ (Nat.sub_le _ _)) _
  · simp

/-- **Cost of one node.** With capped matrices (entries `≤ τ`), one node update makes at most
`40 (τ + 1) (⌊log₂(N+1)⌋ + 1)` oracle calls. -/
theorem nodeCost_le (hold : KWin N Cold) (hc : KWin N Cc) (hu : KWin N Cu)
    (hcap : ∀ a b, a ≤ b → b ≤ N → Cold a b ≤ τ ∧ Cc a b ≤ τ ∧ Cu a b ≤ τ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    nodeCost τ Cold Cc Cu N k ≤ 40 * (τ + 1) * (Nat.log 2 (N + 1) + 1) := by
  unfold nodeCost
  set L := Nat.log 2 (N + 1) + 1 with hL
  -- the two LOCATEs
  have hq1 : (zcols Cc N (k - 1)).length ≤ τ := by
    rw [zcols_length hc (by omega)]; exact (hcap _ _ (by omega) le_rfl).2.1
  have hq2 : (zcols (krev N Cu) N (N - (k - 1))).length ≤ τ := by
    rw [zcols_length (krev_kwin hu) (by omega)]
    simp only [krev, Nat.sub_self, Nat.sub_sub_self (show k - 1 ≤ N by omega)]
    exact (hcap _ _ (by omega) (by omega)).2.2
  have hz1 := zoneDs_probes Cc Cu N (k - 1)
  have hz2 := zoneDs_probes (krev N Cu) (krev N Cc) N (N - (k - 1))
  have hz1' : (zoneDs Cc Cu N (k - 1)).2 ≤ τ * L :=
    hz1.trans (Nat.mul_le_mul_right _ hq1)
  have hz2' : (zoneDs (krev N Cu) (krev N Cc) N (N - (k - 1))).2 ≤ τ * L :=
    hz2.trans (Nat.mul_le_mul_right _ hq2)
  -- rows
  have hR : (nodeRowSet Cold N k).card ≤ τ + 1 := by
    unfold nodeRowSet
    refine (Finset.card_insert_le _ _).trans ?_
    rw [kernel_cross_rows_card hold hk1 hkN]
    exact Nat.add_le_add_right (hcap _ _ (by omega) (by omega)).1 1
  have hC : (nodeColSet Cold N k).card ≤ τ + 1 := by
    unfold nodeColSet
    refine (Finset.card_insert_le _ _).trans ?_
    rw [kernel_cut_cols_card hold hkN]
    exact Nat.add_le_add_right (hcap _ _ hkN le_rfl).1 1
  have hSR : ∑ s ∈ nodeRowSet Cold N k, 12 * (nodeRowSearch τ Cold Cc Cu N k s).2 ≤
      (nodeRowSet Cold N k).card * (12 * L) := by
    refine (Finset.sum_le_card_nsmul _ _ (12 * L) fun s _ => ?_).trans (by simp)
    exact Nat.mul_le_mul_left 12 (bsearch_probes_le _ (by omega))
  have hSC : ∑ r ∈ nodeColSet Cold N k, 12 * (nodeColSearch τ Cold Cc Cu N k r).2 ≤
      (nodeColSet Cold N k).card * (12 * L) := by
    refine (Finset.sum_le_card_nsmul _ _ (12 * L) fun r hr => ?_).trans (by simp)
    have hrN : r ≤ N := by
      simp only [nodeColSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc] at hr
      omega
    exact Nat.mul_le_mul_left 12 (bsearch_probes_le _ (by omega))
  have hSR' := hSR.trans (Nat.mul_le_mul_right (12 * L) hR)
  have hSC' := hSC.trans (Nat.mul_le_mul_right (12 * L) hC)
  have hL1 : 1 ≤ L := by omega
  have e1 : τ ≤ τ * L := Nat.le_mul_of_pos_right τ hL1
  have e2 : τ + 1 ≤ (τ + 1) * L := Nat.le_mul_of_pos_right _ hL1
  have e3 : τ * L ≤ (τ + 1) * L := Nat.mul_le_mul_right _ (Nat.le_succ τ)
  have e4 : (τ + 1) * (12 * L) = 12 * ((τ + 1) * L) := by ring
  have e5 : 40 * (τ + 1) * L = 40 * ((τ + 1) * L) := by ring
  rw [e5]
  rw [e4] at hSR' hSC'
  omega

/-! ### The entry of Theorem Z as a product of two distribution matrices -/

/-- The `λ_j` that are not `−∞` (grid index `0`) are distinct. -/
theorem zcols_lam_inj (hc : KWin N Cc) {K : ℕ} (hK : K ≤ N) {i j : ℕ} (hi1 : 1 ≤ i)
    (hij : i < j) (hj : j ≤ (zcols Cc N K).length) (hl : 1 ≤ kLam Cc (zr Cc N K i)) :
    kLam Cc (zr Cc N K i) ≠ kLam Cc (zr Cc N K j) := by
  intro he
  have mi := zr_mem (C := Cc) (N := N) (K := K) hi1 (by omega)
  have mj := zr_mem (C := Cc) (N := N) (K := K) (by omega : 1 ≤ j) hj
  have pi := (kernel_match hc (s := kLam Cc (zr Cc N K i)) hl (by omega) mi.2.1).2 rfl
  have pj := (kernel_match hc (s := kLam Cc (zr Cc N K i)) hl (by omega) mj.2.1).2 he.symm
  exact (zr_strict (C := Cc) (N := N) (K := K) hij hj).ne (pi.symm.trans pj)

/-- Two threshold filters of equal size agree elementwise. -/
theorem filter_le_iff_of_card (s : Finset ℕ) (f : ℕ → ℕ) {x y : ℕ}
    (h : (s.filter (fun i => f i ≤ x)).card = (s.filter (fun i => f i ≤ y)).card) :
    ∀ i ∈ s, (f i ≤ x ↔ f i ≤ y) := by
  wlog hxy : x ≤ y generalizing x y
  · exact fun i hi => (this h.symm (by omega) i hi).symm
  have hsub : s.filter (fun i => f i ≤ x) ⊆ s.filter (fun i => f i ≤ y) := by
    intro i
    simp only [Finset.mem_filter]
    exact fun h => ⟨h.1, h.2.trans hxy⟩
  have he := Finset.eq_of_subset_of_card_le hsub h.ge
  intro i hi
  constructor
  · intro hx; exact (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hi, hx⟩))).2
  · intro hy
    have : i ∈ s.filter (fun i => f i ≤ y) := Finset.mem_filter.2 ⟨hi, hy⟩
    rw [← he] at this
    exact (Finset.mem_filter.1 this).2

/-- Compression: the entry depends on `a` only through `#{j : λ_j ≤ a}` and on `b` only
through `#{j : D_j ≤ b}`. -/
theorem zoneEntry_ranks (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : ((Finset.Icc 1 (zcols Cc N K).length).filter (fun i => kLam Cc (zr Cc N K i) ≤ a₁)).card =
      ((Finset.Icc 1 (zcols Cc N K).length).filter (fun i => kLam Cc (zr Cc N K i) ≤ a₂)).card)
    (hb : ((Finset.Icc 1 (zcols Cc N K).length).filter (fun i => zD Cc Cu N K i ≤ b₁)).card =
      ((Finset.Icc 1 (zcols Cc N K).length).filter (fun i => zD Cc Cu N K i ≤ b₂)).card) :
    zoneEntry Cc Cu N K a₁ b₁ = zoneEntry Cc Cu N K a₂ b₂ := by
  have hA := filter_le_iff_of_card _ (fun i => kLam Cc (zr Cc N K i)) ha
  have hB := filter_le_iff_of_card _ (fun i => zD Cc Cu N K i) hb
  unfold zoneEntry
  refine Finset.sup'_congr _ rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range, Finset.mem_Icc] at hj hi
  have hiq : i ∈ Finset.Icc 1 (zcols Cc N K).length := Finset.mem_Icc.2 ⟨hi.1, by omega⟩
  have h1 := hA i hiq
  have h2 := hB i hiq
  have h1' : a₁ < kLam Cc (zr Cc N K i) ↔ a₂ < kLam Cc (zr Cc N K i) := by
    rw [← not_le, ← not_le, h1]
  simp only [h2, h1']

/-- The entry as a (max,+) product: `max_j [M₂(j,b) − M₁(a,j)]` with the distribution matrices
`M₁(a,j) = #{i ≤ j : λ_i > a}` and `M₂(j,b) = #{i ≤ j : D_i ≤ b}`. -/
theorem zoneEntry_maxplus (Cc Cu : ℕ → ℕ → ℕ) (N K a b : ℕ) :
    zoneEntry Cc Cu N K a b =
      (Finset.range ((zcols Cc N K).length + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (((Finset.Icc 1 j).filter (fun i => zD Cc Cu N K i ≤ b)).card : ℤ) -
          (((Finset.Icc 1 j).filter (fun i => a < kLam Cc (zr Cc N K i))).card : ℤ)) := by
  unfold zoneEntry
  refine Finset.sup'_congr _ rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

/-! ### The finite thresholds are distinct -/

/-- The envelope over the rows `r_0..r_j` grows by at most one per key (for `b ≥ K`). -/
theorem zoneG_grid_lip (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) {c : ℕ} (hKc : K ≤ c)
    (hcN : c < N) : ∀ j, j ≤ (zcols Cc N K).length →
      zoneG (zrz Cc N K) (zQ Cc Cu N K) j ((c + 1 : ℕ) : ℤ) ≤
        zoneG (zrz Cc N K) (zQ Cc Cu N K) j (c : ℤ) + 1 := by
  have hc1 : c + 1 ≤ N := hcN
  intro j
  induction j with
  | zero =>
    intro _
    rw [zoneG_zero, zoneG_zero, zQ_nat Cc Cu hc1, zQ_nat Cc Cu hcN.le, zr_zero]
    have := (hu.stepR K c hKc hcN).2
    exact_mod_cast this
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hjq := zr_le (C := Cc) hK hj
    rcases lt_trichotomy (zr Cc N K (j + 1)) (c + 1) with h | h | h
    · have h1 : zrz Cc N K (j + 1) ≤ ((c + 1 : ℕ) : ℤ) := by simp only [zrz]; omega
      have h2 : zrz Cc N K (j + 1) ≤ (c : ℤ) := by simp only [zrz]; omega
      rw [zoneG_succ_of_le h1, zoneG_succ_of_le h2, zQ_nat Cc Cu hc1, zQ_nat Cc Cu hcN.le]
      have hs := (hu.stepR (zr Cc N K (j + 1)) c (by omega) hcN).2
      have hs' : ((Cu (zr Cc N K (j + 1)) (c + 1) : ℕ) : ℤ) ≤
          (Cu (zr Cc N K (j + 1)) c : ℤ) + 1 := by exact_mod_cast hs
      refine max_le (ih'.trans ?_) ?_
      · have := le_max_left (zoneG (zrz Cc N K) (zQ Cc Cu N K) j (c : ℤ))
          (((j + 1 : ℕ) : ℤ) + (Cu (zr Cc N K (j + 1)) c : ℤ))
        linarith
      · have := le_max_right (zoneG (zrz Cc N K) (zQ Cc Cu N K) j (c : ℤ))
          (((j + 1 : ℕ) : ℤ) + (Cu (zr Cc N K (j + 1)) c : ℤ))
        linarith
    · have h1 : zrz Cc N K (j + 1) ≤ ((c + 1 : ℕ) : ℤ) := by simp only [zrz]; omega
      have h2 : (c : ℤ) < zrz Cc N K (j + 1) := by simp only [zrz]; omega
      rw [zoneG_succ_of_le h1, zoneG_succ_of_lt h2, zQ_nat Cc Cu hc1, h, hu.diag _ hc1]
      refine max_le (ih'.trans le_rfl) ?_
      have hjj := zr_strict (C := Cc) (N := N) (K := K) (show j < j + 1 by omega) hj
      have hge := zoneG_ge (zrz Cc N K) (zQ Cc Cu N K) (le_refl j)
        (show zrz Cc N K j ≤ (c : ℤ) by simp only [zrz]; omega)
      rw [zQ_nat Cc Cu hcN.le] at hge
      push_cast at hge ⊢
      omega
    · have h1 : ((c + 1 : ℕ) : ℤ) < zrz Cc N K (j + 1) := by simp only [zrz]; omega
      have h2 : (c : ℤ) < zrz Cc N K (j + 1) := by simp only [zrz]; omega
      rw [zoneG_succ_of_lt h1, zoneG_succ_of_lt h2]
      exact ih'

/-- The finite thresholds are distinct (needs unit growth, `KWin.stepR`). -/
theorem isZoneD_finite_inj (hc : KWin N Cc) (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N)
    {D : ℕ → ℕ} (hD : IsZoneD Cc Cu N K D) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj : j ≤ (zcols Cc N K).length) (hDi : D i ≤ N) : D i ≠ D j := by
  intro he
  have H := zoneHyp_grid (Cc := Cc) hu hK
  obtain ⟨D', hD'⟩ := zone_threshold_exists H
  have hbr := zoneD_bridge hu hK hD (D' := D') (fun j hj b => hD' j hj b)
  have hcount : ∀ c : ℕ, K ≤ c → c ≤ N →
      zoneG (zrz Cc N K) (zQ Cc Cu N K) (zcols Cc N K).length (c : ℤ) =
        (Cu K c : ℤ) + (((Finset.Icc 1 (zcols Cc N K).length).filter (fun m => D m ≤ c)).card : ℤ) := by
    intro c h1 h2
    rw [zone_count H D' (fun j hj b _ => hD' j hj b) le_rfl (zrz_zero_le h1), zQ_nat Cc Cu h2,
      zr_zero]
    rw [Finset.filter_congr (fun m hm => hbr m (by simp at hm; omega) (by simp at hm; omega)
      c h1 h2)]
  have hri := zr_mem (C := Cc) (N := N) (K := K) hi1 (by omega)
  have hb1 : zr Cc N K i ≤ D i := (hD i hi1 (by omega)).1
  obtain ⟨c, hcD⟩ : ∃ c, D i = c + 1 := ⟨D i - 1, by omega⟩
  have hKc : K ≤ c := by omega
  have hcN : c < N := by omega
  have lip := zoneG_grid_lip (Cc := Cc) hu hK hKc hcN _ le_rfl
  rw [hcount (c + 1) (by omega) hcN, hcount c hKc hcN.le] at lip
  have hmono := (hu.stepR K c hKc hcN).1
  set S := (Finset.Icc 1 (zcols Cc N K).length).filter (fun m => D m ≤ c) with hS
  set T := (Finset.Icc 1 (zcols Cc N K).length).filter (fun m => D m ≤ c + 1) with hT
  have hiS : i ∉ S := by simp [hS, hcD]
  have hjS : j ∉ S := by simp [hS, ← he, hcD]
  have hjS' : j ∉ insert i S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨by omega, hjS⟩
  have hsub : insert j (insert i S) ⊆ T := by
    intro m hm
    simp only [Finset.mem_insert, hS, hT, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with rfl | rfl | hm
    · exact ⟨⟨by omega, hj⟩, by omega⟩
    · exact ⟨⟨hi1, by omega⟩, by omega⟩
    · exact ⟨hm.1, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hjS', Finset.card_insert_of_notMem hiS] at hcard
  have : (Cu K c : ℤ) ≤ (Cu K (c + 1) : ℤ) := by exact_mod_cast hmono
  have : ((S.card : ℕ) : ℤ) + 2 ≤ (T.card : ℤ) := by exact_mod_cast hcard
  linarith

end RangeLIS
