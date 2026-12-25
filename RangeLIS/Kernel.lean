import RangeLIS.KernelDefs

/-!
# Kernel facts F2 and F4 on an abstract window matrix

Prose: `research/2026-11-09-capped-linear-tau/REPORT.md` §2, Theorem 1 (a)–(c), with keys for
positions, as quoted in `research/2026-11-10-delete-phase-product/PROOF.md` §1 (F2, F4).
Definitions: `RangeLIS/KernelDefs.lean` (`KWin`, `kLam`, `kPhi`, `krev`).

F4 compares two matrices on the same grid: `C`, where the key at index `k` is present, and
`C'`, where it is absent (the other phase is the same pair read backwards). The hypotheses are
only that windows not containing `k` agree and that `k` adds nothing to a window of `C'`.
-/

namespace RangeLIS

variable {N : ℕ} {C C' : ℕ → ℕ → ℕ}

/-! ### Helper API -/

private lemma Ioc_succ_right' {K m : ℕ} (h : K ≤ m) :
    Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
  ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

private lemma Ioc_succ_left' {a b : ℕ} (h : a < b) :
    Finset.Ioc a b = insert (a + 1) (Finset.Ioc (a + 1) b) := by
  ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

lemma kLam_spec' (C : ℕ → ℕ → ℕ) (r : ℕ) :
    kLam C r = r ∨ (kLam C r < r ∧ C (kLam C r) (r - 1) < C (kLam C r) r) := by
  exact Nat.find_spec (⟨r, Or.inl rfl⟩ : ∃ a, a = r ∨ (a < r ∧ C a (r - 1) < C a r))

lemma kLam_le_of (C : ℕ → ℕ → ℕ) {r a : ℕ} (h : a = r ∨ (a < r ∧ C a (r - 1) < C a r)) :
    kLam C r ≤ a := by
  exact Nat.find_min' (⟨r, Or.inl rfl⟩ : ∃ a, a = r ∨ (a < r ∧ C a (r - 1) < C a r)) h

lemma kLam_le_self (C : ℕ → ℕ → ℕ) (r : ℕ) : kLam C r ≤ r := kLam_le_of C (Or.inl rfl)

lemma kPhi_spec' (C : ℕ → ℕ → ℕ) (N s : ℕ) :
    kPhi C N s = N + 1 ∨ (s ≤ kPhi C N s ∧ kPhi C N s ≤ N ∧
      C (s - 1) (kPhi C N s) ≤ C s (kPhi C N s)) := by
  exact Nat.find_spec
    (⟨N + 1, Or.inl rfl⟩ : ∃ b, b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ C (s - 1) b ≤ C s b))

lemma kPhi_le_of (C : ℕ → ℕ → ℕ) {N s b : ℕ}
    (h : b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ C (s - 1) b ≤ C s b)) : kPhi C N s ≤ b := by
  exact Nat.find_min'
    (⟨N + 1, Or.inl rfl⟩ : ∃ b, b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ C (s - 1) b ≤ C s b)) h

lemma kPhi_le_succ (C : ℕ → ℕ → ℕ) (N s : ℕ) : kPhi C N s ≤ N + 1 := kPhi_le_of C (Or.inl rfl)

lemma kPhi_ge (C : ℕ → ℕ → ℕ) {N s : ℕ} (hs : s ≤ N + 1) : s ≤ kPhi C N s := by
  rcases kPhi_spec' C N s with h | h
  · omega
  · exact h.1

/-- A column step propagates upward in `a` (Monge). -/
lemma col_step_up (hC : KWin N C) {a0 a r : ℕ} (h0 : a0 ≤ a) (har : a < r) (hr : r ≤ N)
    (hs : C a0 (r - 1) < C a0 r) : C a (r - 1) < C a r := by
  induction a, h0 using Nat.le_induction with
  | base => exact hs
  | succ a ha ih =>
    have ih := ih (by omega)
    have hm := hC.monge a (a + 1) (r - 1) r (by omega) (by omega) (by omega) hr
    omega

/-- A row non-step propagates rightward in `b` (Monge). -/
lemma row_nonstep_up (hC : KWin N C) {s b0 b : ℕ} (hs1 : 1 ≤ s) (hsb : s ≤ b0) (h0 : b0 ≤ b)
    (hb : b ≤ N) (hn : C (s - 1) b0 ≤ C s b0) : C (s - 1) b ≤ C s b := by
  induction b, h0 using Nat.le_induction with
  | base => exact hn
  | succ b hb0 ih =>
    have ih := ih (by omega)
    have hm := hC.monge (s - 1) s b (b + 1) (by omega) (by omega) (by omega) hb
    omega

lemma kLam_le_iff (hC : KWin N C) {a r : ℕ} (har : a < r) (hr : r ≤ N) :
    kLam C r ≤ a ↔ C a (r - 1) < C a r := by
  constructor
  · intro h
    rcases kLam_spec' C r with h1 | ⟨_, h2⟩
    · omega
    · exact col_step_up hC h har hr h2
  · intro h; exact kLam_le_of C (Or.inr ⟨har, h⟩)

lemma kPhi_lt_iff (hC : KWin N C) {s b : ℕ} (hs1 : 1 ≤ s) (hsb : s ≤ b) (hb : b ≤ N) :
    b < kPhi C N s ↔ C s b < C (s - 1) b := by
  constructor
  · intro h
    by_contra h'
    have := kPhi_le_of C (Or.inr ⟨hsb, hb, Nat.le_of_not_lt h'⟩)
    omega
  · intro h
    by_contra h'
    rcases kPhi_spec' C N s with h1 | ⟨h1, _, h3⟩
    · omega
    · have := row_nonstep_up hC hs1 h1 (Nat.le_of_not_lt h') hb h3
      omega

/-- Telescoping over columns from a cut `K ≥ a`. -/
lemma cols_tel (hC : KWin N C) {a K m : ℕ} (haK : a ≤ K) (hKm : K ≤ m) (hm : m ≤ N) :
    C a m = C a K + ((Finset.Ioc K m).filter (fun r => kLam C r ≤ a)).card := by
  induction m, hKm using Nat.le_induction with
  | base => simp
  | succ m hKm ih =>
    have ih := ih (by omega)
    rw [Ioc_succ_right' hKm, Finset.filter_insert]
    have hstep := hC.stepR a m (by omega) (by omega)
    have hiff := kLam_le_iff hC (a := a) (r := m + 1) (by omega) hm
    simp only [Nat.add_sub_cancel] at hiff
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      have := hiff.mp h; omega
    · have := mt hiff.mpr h; omega

/-- Telescoping over rows. -/
lemma rows_tel (hC : KWin N C) {b : ℕ} (hb : b ≤ N) :
    ∀ n a, a + n = b → C a b = ((Finset.Ioc a b).filter (fun s => b < kPhi C N s)).card := by
  intro n
  induction n with
  | zero => intro a h; subst h; simp [hC.diag a hb]
  | succ n ih =>
    intro a h
    have ih := ih (a + 1) (by omega)
    rw [Ioc_succ_left' (by omega : a < b), Finset.filter_insert]
    have hstep := hC.stepL a b (by omega) hb
    have hiff := kPhi_lt_iff hC (s := a + 1) (b := b) (by omega) (by omega) hb
    simp only [Nat.add_sub_cancel] at hiff
    split_ifs with h'
    · rw [Finset.card_insert_of_notMem (by simp)]
      have := hiff.mp h'; omega
    · have := mt hiff.mpr h'; omega

/-- In the absent version, row `k` is dead from `k` on. -/
lemma absent_row (hC' : KWin N C') {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (habs : ∀ a, a < k → C' a k = C' a (k - 1)) {b : ℕ} (hkb : k ≤ b) (hb : b ≤ N) :
    C' (k - 1) b = C' k b := by
  have h0 : C' (k - 1) k ≤ C' k k := by
    rw [habs (k - 1) (by omega), hC'.diag (k - 1) (by omega), hC'.diag k hkN]
  have h1 := row_nonstep_up hC' hk1 le_rfl hkb hb h0
  have h2 := hC'.stepL (k - 1) b (by omega) hb
  rw [Nat.sub_add_cancel hk1] at h2
  omega


/-- **F2, columns.** `C(a,b] = #{r ∈ (a,b] : λ(r) ≤ a}`. -/
theorem kernel_cols (hC : KWin N C) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    C a b = ((Finset.Ioc a b).filter (fun r => kLam C r ≤ a)).card := by
  have := cols_tel hC le_rfl hab hb
  rw [hC.diag a (by omega)] at this; simpa using this

/-- **F2, rows.** `C(a,b] = #{s ∈ (a,b] : φ(s) > b}`. -/
theorem kernel_rows (hC : KWin N C) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    C a b = ((Finset.Ioc a b).filter (fun s => b < kPhi C N s)).card := by
  exact rows_tel hC hb (b - a) a (by omega)

/-- **F2, matching.** For `1 ≤ s < r ≤ N`: `φ(s) = r` iff `λ(r) = s`. -/
theorem kernel_match (hC : KWin N C) {s r : ℕ} (hs : 1 ≤ s) (hsr : s < r) (hr : r ≤ N) :
    kPhi C N s = r ↔ kLam C r = s := by
  have hx := hC.stepR (s - 1) (r - 1) (by omega) (by omega)
  have hz := hC.stepR s (r - 1) (by omega) (by omega)
  have hl1 := hC.stepL (s - 1) (r - 1) (by omega) (by omega)
  have hl2 := hC.stepL (s - 1) r (by omega) hr
  rw [Nat.sub_add_cancel hs] at hl1 hl2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hx hz
  have e1 := kPhi_lt_iff hC hs (by omega : s ≤ r - 1) (by omega)
  have e2 := kPhi_lt_iff hC hs hsr.le hr
  have e3 := kLam_le_iff hC hsr hr
  have e4 := kLam_le_iff hC (a := s - 1) (by omega) hr
  have g1 := kPhi_ge C (s := s) (N := N) (by omega)
  constructor
  · intro h
    have a1 := e1.mp (by omega)
    have a2 := mt e2.mpr (by omega)
    have b1 : kLam C r ≤ s := e3.mpr (by omega)
    have b2 : ¬ kLam C r ≤ s - 1 := fun h' => by have := e4.mp h'; omega
    omega
  · intro h
    have a1 := e3.mp (by omega)
    have a2 := mt e4.mpr (by omega)
    have b1 : r - 1 < kPhi C N s := e1.mpr (by omega)
    have b2 : ¬ r < kPhi C N s := fun h' => by have := e2.mp h'; omega
    omega

/-- F2 as Step 1 of Theorem Z uses it: `C(a,m] − C(a,K] = #{r ∈ (K,m] : λ(r) ≤ a}`. -/
theorem kernel_cols_diff (hC : KWin N C) {a K m : ℕ} (haK : a ≤ K) (hKm : K ≤ m) (hm : m ≤ N) :
    C a m = C a K + ((Finset.Ioc K m).filter (fun r => kLam C r ≤ a)).card := by
  exact cols_tel hC haK hKm hm

/-- **F4, rows.** A row `s ≠ k` whose death differs between the versions has
`s < k ≤ φ(s)` where `k` is present and `k < φ'(s)` where it is absent. -/
theorem kernel_cross_rows (hC : KWin N C) (hC' : KWin N C') {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hagree : ∀ a b, a ≤ b → b ≤ N → (b < k ∨ k ≤ a) → C a b = C' a b)
    (habs : ∀ a, a < k → C' a k = C' a (k - 1))
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) (hsk : s ≠ k) (hne : kPhi C N s ≠ kPhi C' N s) :
    s < k ∧ k ≤ kPhi C N s ∧ k < kPhi C' N s := by
  have gx := kPhi_ge C (N := N) (s := s) (by omega)
  have gy := kPhi_ge C' (N := N) (s := s) (by omega)
  have lx := kPhi_le_succ C N s
  have ly := kPhi_le_succ C' N s
  rcases Nat.lt_or_gt_of_ne hsk with hlt | hgt
  · have agree : ∀ b, s ≤ b → b < k → (b < kPhi C N s ↔ b < kPhi C' N s) := by
      intro b hsb hbk
      rw [kPhi_lt_iff hC hs1 hsb (by omega), kPhi_lt_iff hC' hs1 hsb (by omega),
        hagree s b hsb (by omega) (Or.inl hbk),
        hagree (s - 1) b (by omega) (by omega) (Or.inl hbk)]
    have key : ∀ x y : ℕ, s ≤ x → s ≤ y → (∀ b, s ≤ b → b < k → (b < x ↔ b < y)) →
        x < k → x = y := by
      intro x y hx hy h hxk
      have h1 := h x hx hxk
      have : y ≤ x := by
        by_contra hc; exact absurd (h1.mpr (by omega)) (lt_irrefl x)
      by_contra hne
      have h2 := h y hy (by omega)
      have := h2.mp (by omega); omega
    have hX : k ≤ kPhi C N s := by
      by_contra hc; exact hne (key _ _ gx gy agree (by omega))
    have hY : k ≤ kPhi C' N s := by
      by_contra hc
      exact hne (key _ _ gy gx (fun b h1 h2 => (agree b h1 h2).symm) (by omega)).symm
    refine ⟨hlt, hX, ?_⟩
    rcases Nat.lt_or_ge k (kPhi C' N s) with h | h
    · exact h
    · exfalso
      have heq : kPhi C' N s = k := by omega
      have h1 := (kPhi_lt_iff hC' hs1 (b := k - 1) (by omega) (by omega)).mp (by omega)
      have h2 := habs s hlt
      have h3 := habs (s - 1) (by omega)
      have h4 := (kPhi_lt_iff hC' hs1 (b := k) (by omega) hkN).mpr (by omega)
      omega
  · exfalso; apply hne
    have agree : ∀ b, s ≤ b → b ≤ N → (b < kPhi C N s ↔ b < kPhi C' N s) := by
      intro b hsb hbN
      rw [kPhi_lt_iff hC hs1 hsb hbN, kPhi_lt_iff hC' hs1 hsb hbN,
        hagree s b hsb hbN (Or.inr hgt.le), hagree (s - 1) b (by omega) hbN (Or.inr (by omega))]
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · exact lt_irrefl _ ((agree _ gx (by omega)).mpr h)
    · exact lt_irrefl _ ((agree _ gy (by omega)).mp h)

/-- **F4, columns.** A column `r ≠ k` whose `λ` differs between the versions has `k < r`,
`λ(r) ≤ k` where `k` is present and `λ'(r) < k` where it is absent. -/
theorem kernel_cross_cols (hC : KWin N C) (hC' : KWin N C') {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hagree : ∀ a b, a ≤ b → b ≤ N → (b < k ∨ k ≤ a) → C a b = C' a b)
    (habs : ∀ a, a < k → C' a k = C' a (k - 1))
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) (hrk : r ≠ k) (hne : kLam C r ≠ kLam C' r) :
    k < r ∧ kLam C r ≤ k ∧ kLam C' r < k := by
  have lx := kLam_le_self C r
  have ly := kLam_le_self C' r
  rcases Nat.lt_or_gt_of_ne hrk with hlt | hgt
  · exfalso; apply hne
    have agree : ∀ a, a < r → (kLam C r ≤ a ↔ kLam C' r ≤ a) := by
      intro a har
      rw [kLam_le_iff hC har hrN, kLam_le_iff hC' har hrN, hagree a r har.le hrN (Or.inl hlt),
        hagree a (r - 1) (by omega) (by omega) (Or.inl (by omega))]
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · exact absurd ((agree _ (by omega)).mp le_rfl) (by omega)
    · exact absurd ((agree _ (by omega)).mpr le_rfl) (by omega)
  · have agree : ∀ a, k ≤ a → a < r → (kLam C r ≤ a ↔ kLam C' r ≤ a) := by
      intro a hka har
      rw [kLam_le_iff hC har hrN, kLam_le_iff hC' har hrN, hagree a r har.le hrN (Or.inr hka),
        hagree a (r - 1) (by omega) (by omega) (Or.inr hka)]
    have key : ∀ x y : ℕ, x ≤ r → y ≤ r → (∀ a, k ≤ a → a < r → (x ≤ a ↔ y ≤ a)) →
        k < x → x = y := by
      intro x y hx hy h hkx
      have h1 := h (x - 1) (by omega) (by omega)
      have hyx : x ≤ y := by
        by_contra hc; have := h1.mpr (by omega); omega
      by_contra hne
      have h2 := h x (by omega) (by omega)
      have := h2.mp le_rfl; omega
    have hX : kLam C r ≤ k := by
      by_contra hc; exact hne (key _ _ lx ly agree (by omega))
    have hY : kLam C' r ≤ k := by
      by_contra hc
      exact hne (key _ _ ly lx (fun a h1 h2 => (agree a h1 h2).symm) (by omega)).symm
    refine ⟨hgt, hX, ?_⟩
    rcases Nat.lt_or_ge (kLam C' r) k with h | h
    · exact h
    · exfalso
      have heq : kLam C' r = k := by omega
      have h1 := (kLam_le_iff hC' hgt hrN).mp (by omega)
      have h2 := absent_row hC' hk1 hkN habs (b := r) hgt.le hrN
      have h3 := absent_row hC' hk1 hkN habs (b := r - 1) (by omega) (by omega)
      have h4 := (kLam_le_iff hC' (a := k - 1) (by omega) hrN).mpr (by omega)
      omega

/-- **F4, count of rows.** The rows `s < k` alive at `k` number exactly `C(−∞, k−1]`
(so at most `τ` for a capped matrix). -/
theorem kernel_cross_rows_card (hC : KWin N C) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ((Finset.Ioo 0 k).filter (fun s => k ≤ kPhi C N s)).card = C 0 (k - 1) := by
  rw [kernel_rows hC (a := 0) (b := k - 1) (by omega) (by omega)]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
  omega

/-- **F4, count of columns.** The columns `r > K` with `λ(r) ≤ K` number exactly `C(K, N]`. -/
theorem kernel_cut_cols_card (hC : KWin N C) {K : ℕ} (hK : K ≤ N) :
    ((Finset.Ioc K N).filter (fun r => kLam C r ≤ K)).card = C K N := by
  have := cols_tel hC (a := K) (K := K) (m := N) le_rfl hK le_rfl
  rw [hC.diag K hK] at this
  omega

/-- Reversing the key order keeps the hypotheses (used for Theorem Z′). -/
theorem krev_kwin (hC : KWin N C) : KWin N (krev N C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hC.diag _ (by omega)
  · intro a b hab hb
    have h := hC.stepL (N - (b + 1)) (N - a) (by omega) (by omega)
    rw [show N - (b + 1) + 1 = N - b by omega] at h
    exact h
  · intro a b hab hb
    have h := hC.stepR (N - b) (N - (a + 1)) (by omega) (by omega)
    rw [show N - (a + 1) + 1 = N - a by omega] at h
    exact h
  · intro a a' b b' h1 h2 h3 h4
    have := hC.monge (N - b') (N - b) (N - a') (N - a) (by omega) (by omega) (by omega) (by omega)
    simp only [krev]
    omega

end RangeLIS
