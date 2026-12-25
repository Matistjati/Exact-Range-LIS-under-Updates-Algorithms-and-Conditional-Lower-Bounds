import RangeLIS.KTreeUnivDefs
import RangeLIS.KTreeFold

/-!
# Absent universe keys are self-loops; the stored points do not depend on the universe

Definitions in `RangeLIS/KTreeUnivDefs.lean`. Statements S1–S3 of
`research/2026-11-10-r4-online-keys/HANDOFF.md`, and the universe-free form of the kernel of a
point list (`kTop_kPhi`, `kAt_kLam`, `kPoints_free`, `kUnm_free`) from which S3 follows.

Common hypotheses: `hks : ks.Pairwise (· < ·)` (the universe is strictly increasing) and
`hsub : ∀ p ∈ D, key p ∈ ks` (it contains every key of the points). Neither the position order
of `D` nor `KWin` is needed here.
-/

namespace RangeLIS

section Grid

variable {τ : ℕ} {D : List Pt} {ks : List Key}

/-! ### Grid indices and keys -/

theorem ku_idx_le {i : ℕ} {x : Key} (hx : ks[i - 1]? = some x) (hi1 : 1 ≤ i) : i ≤ ks.length := by
  have := (List.getElem?_eq_some_iff.1 hx).1
  omega

theorem ku_kAt {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) :
    kAt ks i = (x : WithBot Key) := by
  simp only [kAt, show i ≠ 0 by omega, ↓reduceIte, hx]
  rfl

theorem ku_kTop {i : ℕ} {x : Key} (hx : ks[i - 1]? = some x) : kTop ks i = (x : WithTop Key) := by
  simp only [kTop, hx]

theorem ku_kTop_top : kTop ks (ks.length + 1) = ⊤ := by
  simp [kTop]

theorem ku_get {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ ks.length) : ∃ x, ks[i - 1]? = some x :=
  ⟨ks[i - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩

theorem ku_mem_index {x : Key} (hx : x ∈ ks) : ∃ i, 1 ≤ i ∧ ks[i - 1]? = some x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨j + 1, by omega, by simp [hj]⟩

theorem ku_le_iff (hks : ks.Pairwise (· < ·)) {i j : ℕ} {x y : Key} (hi1 : 1 ≤ i)
    (hx : ks[i - 1]? = some x) (hj1 : 1 ≤ j) (hy : ks[j - 1]? = some y) : x ≤ y ↔ i ≤ j := by
  rw [← kAt_le_iff hks (ku_idx_le hx hi1) (ku_idx_le hy hj1), ku_kAt hi1 hx, ku_kAt hj1 hy,
    WithBot.coe_le_coe]

theorem ku_lt_iff (hks : ks.Pairwise (· < ·)) {i j : ℕ} {x y : Key} (hi1 : 1 ≤ i)
    (hx : ks[i - 1]? = some x) (hj1 : 1 ≤ j) (hy : ks[j - 1]? = some y) : x < y ↔ i < j := by
  rw [← kAt_lt_iff hks (ku_idx_le hx hi1) (ku_idx_le hy hj1), ku_kAt hi1 hx, ku_kAt hj1 hy,
    WithBot.coe_lt_coe]

theorem ku_mem_keySet {x : Key} : x ∈ keySet D ↔ ∃ p ∈ D, key p = x := by
  simp [keySet]

theorem ku_kPres_iff {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) :
    kPres D ks i = true ↔ x ∈ keySet D := by
  simp [kPres, hx, hi1, ku_mem_keySet]

/-- A point of `D` sits at a grid index of the universe. -/
theorem ku_point_index (hsub : ∀ p ∈ D, key p ∈ ks) {p : Pt} (hp : p ∈ D) :
    ∃ k, 1 ≤ k ∧ ks[k - 1]? = some (key p) :=
  ku_mem_index (hsub p hp)

/-- Index `i` is absent iff no point of `D` has its key. -/
theorem ku_absent_iff {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) :
    kPres D ks i = false ↔ ∀ p ∈ D, (key p : WithBot Key) ≠ kAt ks i := by
  rw [← Bool.not_eq_true, ku_kPres_iff hi1 hx, ku_mem_keySet, ku_kAt hi1 hx]
  simp

theorem ku_diag (a : ℕ) : gridC τ D ks a a = 0 := by
  simp [gridC, capWin, winD_self]

/-- Left end: an absent key at index `k` adds nothing to a window `(k−1, b]`. -/
theorem gridC_absentL (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ ks.length) (hD : ∀ p ∈ D, (key p : WithBot Key) ≠ kAt ks k) {b : ℕ}
    (hb : b ≤ ks.length) :
    gridC τ D ks (k - 1) b = gridC τ D ks k b := by
  have h : D.filter (inWin (kAt ks (k - 1)) (kAt ks b)) =
      D.filter (inWin (kAt ks k) (kAt ks b)) := by
    apply List.filter_congr
    intro p hp
    obtain ⟨i, _, hiN, hi⟩ := exists_kAt (hsub p hp)
    have hik : i ≠ k := fun e => hD p hp (by rw [hi, e])
    rw [Bool.eq_iff_iff, inWin_kAt_iff hks (by omega) hb hiN hi,
      inWin_kAt_iff hks (by omega) hb hiN hi]
    omega
  simp only [gridC, capWin, winD, h]

/-! ### S1, S2 -/

/-- **S1.** An absent universe key is a self-loop of the kernel: `φ(i) = i`, `λ(i) = i`. -/
theorem kernel_absent (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ ks.length)
    (habs : ∀ p ∈ D, (key p : WithBot Key) ≠ kAt ks i) :
    kPhi (gridC τ D ks) ks.length i = i ∧ kLam (gridC τ D ks) i = i := by
  have h0 := gridC_absent τ D hks hsub hi1 hiN habs (show i - 1 < i by omega)
  constructor
  · apply le_antisymm
    · apply kPhi_le_of
      right
      refine ⟨le_rfl, hiN, ?_⟩
      rw [h0, ku_diag, ku_diag]
    · exact kPhi_ge _ (by omega)
  · rcases kLam_spec' (gridC τ D ks) i with h | ⟨hlt, hstep⟩
    · exact h
    · exfalso
      rw [gridC_absent τ D hks hsub hi1 hiN habs hlt] at hstep
      exact lt_irrefl _ hstep

/-- **S2.** A present key's death is a present key or `N + 1` (never), and its `λ` is `0`
(`−∞`) or a present key. -/
theorem kernel_present (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) {i : ℕ} (hp : kPres D ks i = true) :
    (kPhi (gridC τ D ks) ks.length i = ks.length + 1 ∨
        kPres D ks (kPhi (gridC τ D ks) ks.length i) = true) ∧
      (kLam (gridC τ D ks) i = 0 ∨ kPres D ks (kLam (gridC τ D ks) i) = true) := by
  have hi1 : 1 ≤ i := by
    by_contra h
    simp [kPres, show ¬ 1 ≤ i from h] at hp
  have hiN : i ≤ ks.length := by
    by_contra h
    simp [kPres, List.getElem?_eq_none (show ks.length ≤ i - 1 by omega)] at hp
  set C := gridC τ D ks with hC
  constructor
  · rcases kPhi_spec' C ks.length i with h | ⟨hib, hbN, hpred⟩
    · exact Or.inl h
    · right
      set b := kPhi C ks.length i with hb
      by_contra hnb
      have hbi : b ≠ i := fun e => hnb (by rw [e]; exact hp)
      obtain ⟨y, hy⟩ := ku_get (ks := ks) (show 1 ≤ b by omega) hbN
      have habs := (ku_absent_iff (D := D) (show 1 ≤ b by omega) hy).1 (by simpa using hnb)
      have e1 := gridC_absent τ D hks hsub (show 1 ≤ b by omega) hbN habs (show i - 1 < b by omega)
      have e2 := gridC_absent τ D hks hsub (show 1 ≤ b by omega) hbN habs (show i < b by omega)
      have hle : kPhi C ks.length i ≤ b - 1 := by
        apply kPhi_le_of
        right
        refine ⟨by omega, by omega, ?_⟩
        rw [hC, ← e1, ← e2]; exact hpred
      omega
  · rcases kLam_spec' C i with h | ⟨hlt, hstep⟩
    · right; rw [h]; exact hp
    · set a := kLam C i with ha
      rcases Nat.eq_zero_or_pos a with h0 | hapos
      · exact Or.inl h0
      right
      by_contra hna
      obtain ⟨y, hy⟩ := ku_get (ks := ks) (show 1 ≤ a by omega) (show a ≤ ks.length by omega)
      have habs := (ku_absent_iff (D := D) (show 1 ≤ a by omega) hy).1 (by simpa using hna)
      have e1 := gridC_absentL (τ := τ) hks hsub (show 1 ≤ a by omega) (show a ≤ ks.length by omega)
        habs (show i - 1 ≤ ks.length by omega)
      have e2 := gridC_absentL (τ := τ) hks hsub (show 1 ≤ a by omega) (show a ≤ ks.length by omega)
        habs hiN
      have hle : kLam C i ≤ a - 1 := by
        apply kLam_le_of
        right
        refine ⟨by omega, ?_⟩
        rw [hC, e1, e2]; exact hstep
      omega

/-! ### The kernel without a universe -/

/-- `C(i−1, j]` is the capped LIS of the points with keys in `[x, y]`. -/
theorem ku_win_Icc (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks) {i j : ℕ} {x y : Key}
    (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) (hj1 : 1 ≤ j) (hy : ks[j - 1]? = some y) :
    gridC τ D ks (i - 1) j = capWin τ (D.filter (fun p => decide (x ≤ key p))) ⊥ y := by
  have hiN := ku_idx_le hx hi1
  have hjN := ku_idx_le hy hj1
  have h : D.filter (inWin (kAt ks (i - 1)) (kAt ks j)) =
      (D.filter (fun p => decide (x ≤ key p))).filter (inWin ⊥ (y : WithBot Key)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p hp
    obtain ⟨k, hk1, hk⟩ := ku_point_index hsub hp
    have hkN := ku_idx_le hk hk1
    have h1 := inWin_kAt_iff (a := i - 1) (b := j) (p := p) hks (by omega) hjN hkN
      (ku_kAt hk1 hk).symm
    have h2 := ku_le_iff hks hi1 hx hk1 hk
    have h3 := ku_le_iff hks hk1 hk hj1 hy
    rw [Bool.eq_iff_iff, h1, Bool.and_eq_true, inWin_iff, WithBot.coe_le_coe, decide_eq_true_iff,
      h2, h3]
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨⟨WithBot.bot_lt_coe _, h5⟩, by omega⟩
    · rintro ⟨⟨_, h5⟩, h4⟩; exact ⟨by omega, h5⟩
  simp only [gridC, capWin, winD, h]

/-- `C(a, i−1]` is the capped LIS of the points other than key `x` in `(a, x]`. -/
theorem ku_win_Ioo (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks) {i a : ℕ} {x : Key}
    (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) (hai : a < i) :
    gridC τ D ks a (i - 1) = capWin τ (D.filter (fun p => decide (key p ≠ x))) (kAt ks a) x := by
  have hiN := ku_idx_le hx hi1
  have h : D.filter (inWin (kAt ks a) (kAt ks (i - 1))) =
      (D.filter (fun p => decide (key p ≠ x))).filter (inWin (kAt ks a) (x : WithBot Key)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p hp
    obtain ⟨k, hk1, hk⟩ := ku_point_index hsub hp
    have hkN := ku_idx_le hk hk1
    have h1 := inWin_kAt_iff (a := a) (b := i - 1) (p := p) hks (by omega) (by omega) hkN
      (ku_kAt hk1 hk).symm
    have h1' := inWin_kAt_iff (a := a) (b := i) (p := p) hks (show a ≤ ks.length by omega) hiN hkN
      (ku_kAt hk1 hk).symm
    rw [ku_kAt hi1 hx] at h1'
    have h2 : key p = x ↔ k = i := by
      rw [le_antisymm_iff, ku_le_iff hks hk1 hk hi1 hx, ku_le_iff hks hi1 hx hk1 hk]; omega
    rw [Bool.eq_iff_iff, h1, Bool.and_eq_true, h1', decide_eq_true_iff, Ne, h2]
    omega
  simp only [gridC, capWin, winD, h]

theorem ku_win_x {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) (a : ℕ) :
    gridC τ D ks a i = capWin τ D (kAt ks a) x := by
  simp only [gridC, ku_kAt hi1 hx]

theorem ku_win_xy {i j : ℕ} {x y : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) (hj1 : 1 ≤ j)
    (hy : ks[j - 1]? = some y) : gridC τ D ks i j = capWin τ D x y := by
  simp only [gridC, ku_kAt hi1 hx, ku_kAt hj1 hy]

/-- The death of a present key, read off any universe, is `keyDeath`. -/
theorem kTop_kPhi (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x)
    (hxD : x ∈ keySet D) :
    kTop ks (kPhi (gridC τ D ks) ks.length i) = keyDeath τ D x := by
  have hp : kPres D ks i = true := (ku_kPres_iff hi1 hx).2 hxD
  have hpres := (kernel_present τ D hks hsub hp).1
  set C := gridC τ D ks with hC
  have hy_ks : ∀ y ∈ keySet D, y ∈ ks := fun y hy => by
    obtain ⟨p, hpD, rfl⟩ := ku_mem_keySet.1 hy; exact hsub p hpD
  rcases kPhi_spec' C ks.length i with hb | ⟨hib, hbN, hpred⟩
  · rw [hb, ku_kTop_top]
    symm
    rw [keyDeath, Finset.min_eq_top, Finset.filter_eq_empty_iff]
    rintro y hy ⟨hxy, hQ⟩
    obtain ⟨j, hj1, hj⟩ := ku_mem_index (hy_ks y hy)
    have hij := (ku_le_iff hks hi1 hx hj1 hj).1 hxy
    have hle : kPhi C ks.length i ≤ j := by
      apply kPhi_le_of; right
      refine ⟨hij, ku_idx_le hj hj1, ?_⟩
      rw [hC, ku_win_Icc hks hsub hi1 hx hj1 hj, ku_win_xy hi1 hx hj1 hj]; exact hQ
    have := ku_idx_le hj hj1
    omega
  · set b := kPhi C ks.length i with hbdef
    have hbP : kPres D ks b = true := by
      rcases hpres with h | h
      · omega
      · exact h
    obtain ⟨y₀, hy₀⟩ := ku_get (ks := ks) (show 1 ≤ b by omega) hbN
    rw [ku_kTop hy₀]
    have hy₀D : y₀ ∈ keySet D := (ku_kPres_iff (show 1 ≤ b by omega) hy₀).1 hbP
    have hmem : y₀ ∈ (keySet D).filter (fun y => x ≤ y ∧
        capWin τ (D.filter (fun p => decide (x ≤ key p))) ⊥ y ≤ capWin τ D x y) := by
      rw [Finset.mem_filter]
      refine ⟨hy₀D, (ku_le_iff hks hi1 hx (by omega) hy₀).2 hib, ?_⟩
      rw [← ku_win_Icc hks hsub hi1 hx (by omega) hy₀, ← ku_win_xy hi1 hx (by omega) hy₀]
      exact hpred
    apply le_antisymm
    · apply Finset.le_min
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨j, hj1, hj⟩ := ku_mem_index (hy_ks y hy.1)
      have hij := (ku_le_iff hks hi1 hx hj1 hj).1 hy.2.1
      have hle : b ≤ j := by
        apply kPhi_le_of; right
        refine ⟨hij, ku_idx_le hj hj1, ?_⟩
        rw [hC, ku_win_Icc hks hsub hi1 hx hj1 hj, ku_win_xy hi1 hx hj1 hj]; exact hy.2.2
      exact WithTop.coe_le_coe.2 ((ku_le_iff hks (by omega) hy₀ hj1 hj).2 hle)
    · exact Finset.min_le hmem

/-- Every candidate threshold of `keyLam` is a grid threshold `kAt ks a`, `a ≤ N`. -/
theorem ku_cand_index (hsub : ∀ p ∈ D, key p ∈ ks) {c : WithBot Key}
    (hc : c ∈ insert ⊥ ((keySet D).image (fun y : Key => (y : WithBot Key)))) :
    ∃ a, a ≤ ks.length ∧ c = kAt ks a := by
  rw [Finset.mem_insert, Finset.mem_image] at hc
  rcases hc with rfl | ⟨y, hy, rfl⟩
  · exact ⟨0, Nat.zero_le _, by simp [kAt]⟩
  · obtain ⟨p, hpD, rfl⟩ := ku_mem_keySet.1 hy
    obtain ⟨j, hj1, hj⟩ := ku_point_index hsub hpD
    exact ⟨j, ku_idx_le hj hj1, (ku_kAt hj1 hj).symm⟩

/-- The `λ` of a present key, read off any universe, is `keyLam`. -/
theorem kAt_kLam (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x)
    (hxD : x ∈ keySet D) :
    kAt ks (kLam (gridC τ D ks) i) = keyLam τ D x := by
  have hp : kPres D ks i = true := (ku_kPres_iff hi1 hx).2 hxD
  have hpres := (kernel_present τ D hks hsub hp).2
  have hiN := ku_idx_le hx hi1
  set C := gridC τ D ks with hC
  -- the predicate of a candidate `kAt ks a`, `a < i`, is the column step at `a`
  have htr : ∀ a, a < i → (kAt ks a < (x : WithBot Key) ∧
      capWin τ (D.filter (fun p => decide (key p ≠ x))) (kAt ks a) x < capWin τ D (kAt ks a) x ↔
      C a (i - 1) < C a i) := by
    intro a hai
    rw [hC, ku_win_Ioo hks hsub hi1 hx hai, ku_win_x hi1 hx, ← ku_kAt hi1 hx,
      kAt_lt_iff hks (by omega) hiN]
    simp [hai]
  have hcand : ∀ c ∈ (insert ⊥ ((keySet D).image (fun y : Key => (y : WithBot Key)))).filter
      (fun a : WithBot Key => a < (x : WithBot Key) ∧
        capWin τ (D.filter (fun p => decide (key p ≠ x))) a x < capWin τ D a x),
      ∃ a, a < i ∧ c = kAt ks a ∧ C a (i - 1) < C a i := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨a, haN, rfl⟩ := ku_cand_index hsub hc.1
    have hai : a < i := by
      have := hc.2.1
      rw [← ku_kAt hi1 hx, kAt_lt_iff hks haN hiN] at this
      exact this
    exact ⟨a, hai, rfl, (htr a hai).1 hc.2⟩
  rcases kLam_spec' C i with h | ⟨hlt, hstep⟩
  · rw [h, ku_kAt hi1 hx, keyLam]
    have : ((insert ⊥ ((keySet D).image (fun y : Key => (y : WithBot Key)))).filter
        (fun a : WithBot Key => a < (x : WithBot Key) ∧
          capWin τ (D.filter (fun p => decide (key p ≠ x))) a x < capWin τ D a x)).min = ⊤ := by
      rw [Finset.min_eq_top, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨a, hai, _, hst⟩ := hcand c hc
      have : kLam C i ≤ a := kLam_le_of C (Or.inr ⟨hai, hst⟩)
      omega
    rw [this]; rfl
  · set a₀ := kLam C i with ha₀
    have hmem : kAt ks a₀ ∈ (insert ⊥ ((keySet D).image (fun y : Key => (y : WithBot Key)))).filter
        (fun a : WithBot Key => a < (x : WithBot Key) ∧
          capWin τ (D.filter (fun p => decide (key p ≠ x))) a x < capWin τ D a x) := by
      rw [Finset.mem_filter]
      refine ⟨?_, (htr a₀ hlt).2 hstep⟩
      rcases hpres with h0 | hP
      · rw [h0]; simp [kAt]
      · have ha1 : 1 ≤ a₀ := by
          by_contra h; simp [kPres, show ¬ 1 ≤ a₀ from h] at hP
        obtain ⟨y, hy⟩ := ku_get (ks := ks) ha1 (by omega)
        rw [ku_kAt ha1 hy, Finset.mem_insert, Finset.mem_image]
        exact Or.inr ⟨y, (ku_kPres_iff ha1 hy).1 hP, rfl⟩
    have hmin : ((insert ⊥ ((keySet D).image (fun y : Key => (y : WithBot Key)))).filter
        (fun a : WithBot Key => a < (x : WithBot Key) ∧
          capWin τ (D.filter (fun p => decide (key p ≠ x))) a x < capWin τ D a x)).min =
        ((kAt ks a₀ : WithBot Key) : WithTop (WithBot Key)) := by
      apply le_antisymm (Finset.min_le hmem)
      apply Finset.le_min
      intro c hc
      obtain ⟨a, hai, rfl, hst⟩ := hcand c hc
      have : a₀ ≤ a := kLam_le_of C (Or.inr ⟨hai, hst⟩)
      exact WithTop.coe_le_coe.2 ((kAt_le_iff hks (by omega) (by omega)).2 this)
    rw [keyLam, hmin]
    rfl

/-- An absent key's death and `λ`, as keys, are the key itself. -/
theorem kTop_kPhi_absent (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) {i : ℕ} {x : Key} (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x)
    (hxD : x ∉ keySet D) :
    kTop ks (kPhi (gridC τ D ks) ks.length i) = x ∧ kAt ks (kLam (gridC τ D ks) i) = x := by
  have habs := (ku_absent_iff (D := D) hi1 hx).1 (by
    rw [← Bool.not_eq_true, ku_kPres_iff hi1 hx]; exact hxD)
  obtain ⟨h1, h2⟩ := kernel_absent τ D hks hsub hi1 (ku_idx_le hx hi1) habs
  rw [h1, h2, ku_kTop hx, ku_kAt hi1 hx]
  exact ⟨rfl, rfl⟩

/-! ### S3 -/

/-- The stored present-key points are a function of the points alone. -/
theorem kPoints_free (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) :
    kPoints τ D ks = (keySet D).image (fun x : Key => ((x : WithBot Key), keyDeath τ D x)) := by
  ext ⟨e1, e2⟩
  simp only [kPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨i, ⟨⟨hi1, hiN⟩, hp⟩, rfl, rfl⟩
    obtain ⟨x, hx⟩ := ku_get (ks := ks) hi1 hiN
    have hxD := (ku_kPres_iff hi1 hx).1 hp
    exact ⟨x, hxD, (ku_kAt hi1 hx).symm, (kTop_kPhi τ D hks hsub hi1 hx hxD).symm⟩
  · rintro ⟨x, hxD, rfl, rfl⟩
    obtain ⟨p, hpD, rfl⟩ := ku_mem_keySet.1 hxD
    obtain ⟨i, hi1, hi⟩ := ku_point_index hsub hpD
    exact ⟨i, ⟨⟨hi1, ku_idx_le hi hi1⟩, (ku_kPres_iff hi1 hi).2 hxD⟩, ku_kAt hi1 hi,
      kTop_kPhi τ D hks hsub hi1 hi hxD⟩

/-- The unmatched present columns are a function of the points alone. -/
theorem kUnm_free (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) :
    kUnm τ D ks = ((keySet D).filter (fun x => keyLam τ D x = ⊥)).image
      (fun x : Key => (x : WithBot Key)) := by
  have hz : ∀ {i : ℕ} {x : Key}, 1 ≤ i → ks[i - 1]? = some x → x ∈ keySet D →
      (kLam (gridC τ D ks) i = 0 ↔ keyLam τ D x = ⊥) := by
    intro i x hi1 hx hxD
    rw [← kAt_kLam τ D hks hsub hi1 hx hxD]
    have hle : kLam (gridC τ D ks) i ≤ ks.length := (kLam_le_self _ _).trans (ku_idx_le hx hi1)
    constructor
    · intro h; rw [h]; simp [kAt]
    · intro h
      by_contra h0
      obtain ⟨y, hy⟩ := ku_get (ks := ks) (show 1 ≤ kLam (gridC τ D ks) i by omega) hle
      rw [ku_kAt (by omega) hy] at h
      exact WithBot.coe_ne_bot h
  ext e
  simp only [kUnm, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨⟨hi1, hiN⟩, hp, h0⟩, rfl⟩
    obtain ⟨x, hx⟩ := ku_get (ks := ks) hi1 hiN
    have hxD := (ku_kPres_iff hi1 hx).1 hp
    exact ⟨x, ⟨hxD, (hz hi1 hx hxD).1 h0⟩, (ku_kAt hi1 hx).symm⟩
  · rintro ⟨x, ⟨hxD, h0⟩, rfl⟩
    obtain ⟨p, hpD, rfl⟩ := ku_mem_keySet.1 hxD
    obtain ⟨i, hi1, hi⟩ := ku_point_index hsub hpD
    exact ⟨i, ⟨⟨hi1, ku_idx_le hi hi1⟩, (ku_kPres_iff hi1 hi).2 hxD, (hz hi1 hi hxD).2 h0⟩,
      ku_kAt hi1 hi⟩

/-- **S3.** The stored present-key points and the unmatched present columns are the same for
any two universes containing the keys of `D`. -/
theorem kPoints_univ (τ : ℕ) (D : List Pt) {ks ks' : List Key} (hks : ks.Pairwise (· < ·))
    (hD : ∀ p ∈ D, key p ∈ ks) (hks' : ks'.Pairwise (· < ·)) (hD' : ∀ p ∈ D, key p ∈ ks') :
    kPoints τ D ks = kPoints τ D ks' ∧ kUnm τ D ks = kUnm τ D ks' := by
  rw [kPoints_free τ D hks hD, kPoints_free τ D hks' hD', kUnm_free τ D hks hD,
    kUnm_free τ D hks' hD']
  exact ⟨rfl, rfl⟩

end Grid

end RangeLIS
