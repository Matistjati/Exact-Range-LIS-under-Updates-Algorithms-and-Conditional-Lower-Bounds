import RangeLIS.KTreeFoldMaxima
import RangeLIS.KernelDefs

/-!
# One piece of the batched fold: correctness

Definitions in `RangeLIS/KTreeFoldDefs.lean`. For a window matrix `C` with `KWin N C` and a
profile `f` given by its step keys `t` (`StepRep`), `fPiece τ N C t` returns the step keys of
`vecStep τ f C`, `b ↦ min(max_{m ≤ b} f m + C(m, b), τ)` (fold (1) on the grid). The rows formula
(the maximum over `m` is attained at a row key), the existence and monotonicity of the
rightmost argmax (Q3 on the grid), the lookup of a midpoint's value, and the invariant of the
batched binary search.
-/

namespace RangeLIS

/-- `t` is the list of step keys of the profile `f` on the grid `0..N`: `t[j]` is the least
`b ≤ N` with `f b ≥ j + 1`, for `j < f N`. -/
def StepRep (N : ℕ) (f : ℕ → ℕ) (t : List ℕ) : Prop :=
  (∀ x ∈ t, x ≤ N) ∧ ∀ j b, b ≤ N → (j < t.length ∧ t.getD j 0 ≤ b ↔ j + 1 ≤ f b)

/-- One fold step on profiles (fold (1) on the grid, capped). -/
def vecStep (τ : ℕ) (f : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  min ((Finset.Icc 0 b).sup (fun m => f m + C m b)) τ

theorem kf_getD_eq {t : List ℕ} {j : ℕ} (hj : j < t.length) : t.getD j 0 = t[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem kf_getD_mem {t : List ℕ} {j : ℕ} (hj : j < t.length) : t.getD j 0 ∈ t := by
  rw [kf_getD_eq hj]; exact List.getElem_mem hj

section Rep

variable {N : ℕ} {f : ℕ → ℕ} {t : List ℕ}

theorem StepRep.len (h : StepRep N f t) : t.length = f N := by
  obtain ⟨hle, h⟩ := h
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos t.length with h0 | h0
    · omega
    · have := (h (t.length - 1) N le_rfl).1 ⟨by omega, hle _ (kf_getD_mem (by omega))⟩
      omega
  · by_contra hc
    have := (h t.length N le_rfl).2 (by omega)
    omega

theorem StepRep.mono (h : StepRep N f t) {m m' : ℕ} (hm : m ≤ m') (hm' : m' ≤ N) :
    f m ≤ f m' := by
  rcases Nat.eq_zero_or_pos (f m) with h0 | h0
  · omega
  · obtain ⟨h1, h2⟩ := (h.2 (f m - 1) m (by omega)).2 (by omega)
    have := (h.2 (f m - 1) m' hm').1 ⟨h1, by omega⟩
    omega

theorem StepRep.rowKey_le_N (h : StepRep N f t) {j : ℕ} (hj : j ≤ t.length) :
    rowKey t j ≤ N := by
  unfold rowKey
  split_ifs with h0
  · omega
  · exact h.1 _ (kf_getD_mem (by omega))

theorem StepRep.le_f_rowKey (h : StepRep N f t) {j : ℕ} (hj : j ≤ t.length) :
    j ≤ f (rowKey t j) := by
  by_cases h0 : j = 0
  · omega
  · have hN := h.rowKey_le_N hj
    have : rowKey t j = t.getD (j - 1) 0 := by simp [rowKey, h0]
    have := (h.2 (j - 1) (rowKey t j) hN).1 ⟨by omega, by rw [this]⟩
    omega

theorem StepRep.rowKey_le (h : StepRep N f t) {j m : ℕ} (hm : m ≤ N) (hj : j ≤ f m) :
    rowKey t j ≤ m := by
  by_cases h0 : j = 0
  · simp [rowKey, h0]
  · have := ((h.2 (j - 1) m hm).2 (by omega)).2
    simpa [rowKey, h0] using this

theorem StepRep.rowKey_mono (h : StepRep N f t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t.length) :
    rowKey t i ≤ rowKey t j :=
  h.rowKey_le (h.rowKey_le_N hj) (le_trans hij (h.le_f_rowKey hj))

end Rep

/-! ### Window matrices on the grid -/

section KW

variable {N : ℕ} {C : ℕ → ℕ → ℕ}

theorem kf_left_anti (hC : KWin N C) {a a' b : ℕ} (ha : a ≤ a') (hab : a' ≤ b) (hb : b ≤ N) :
    C a' b ≤ C a b := by
  obtain ⟨d, rfl⟩ : ∃ d, a' = a + d := ⟨a' - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have := (hC.stepL (a + d) b (by omega) hb).1
    have := ih (by omega) (by omega)
    rw [show a + (d + 1) = a + d + 1 by omega]; omega

theorem kf_right_mono (hC : KWin N C) {a b b' : ℕ} (hab : a ≤ b) (hb : b ≤ b') (hb' : b' ≤ N) :
    C a b ≤ C a b' := by
  obtain ⟨d, rfl⟩ : ∃ d, b' = b + d := ⟨b' - b, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have := (hC.stepR a (b + d) (by omega) (by omega)).1
    have := ih (by omega) (by omega)
    rw [show b + (d + 1) = b + d + 1 by omega]; omega

/-- A matrix equal on the grid to a `KWin` matrix is `KWin`. -/
theorem kf_kwin_congr {C' : ℕ → ℕ → ℕ} (hC : KWin N C)
    (h : ∀ a b, a ≤ b → b ≤ N → C' a b = C a b) : KWin N C' := by
  refine ⟨fun a ha => ?_, fun a b hab hb => ?_, fun a b hab hb => ?_,
    fun a a' b b' h1 h2 h3 h4 => ?_⟩
  · rw [h a a le_rfl ha]; exact hC.diag a ha
  · rw [h a b hab (by omega), h a (b + 1) (by omega) hb]; exact hC.stepR a b hab hb
  · rw [h (a + 1) b hab hb, h a b hab.le hb]; exact hC.stepL a b hab hb
  · rw [h a b' (by omega) h4, h a' b h2 (by omega), h a b (by omega) (by omega),
      h a' b' (by omega) h4]
    exact hC.monge a a' b b' h1 h2 h3 h4

end KW

/-! ### The rightmost argmax: existence, monotonicity, the rows formula -/

/-- The rightmost argmax exists at every probe (row 0 is always feasible). -/
theorem kf_ra_exists (C : ℕ → ℕ → ℕ) (t : List ℕ) (p b : ℕ) :
    ∃ j, IsRightmostArgmax C (rowKey t) p b j := by
  classical
  set S := (Finset.range (p + 1)).filter (fun j => rowKey t j ≤ b) with hS
  have h0 : 0 ∈ S := by simp [hS, rowKey]
  set g := fun j => j + C (rowKey t j) b
  obtain ⟨j1, hj1, hM⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ g
  set T := S.filter (fun j => g j = S.sup g) with hT
  have hTne : T.Nonempty := ⟨j1, by simp [hT, hj1, hM]⟩
  set j := T.max' hTne
  have hjT : j ∈ T := Finset.max'_mem T hTne
  have hjS : j ∈ S := (Finset.mem_filter.1 hjT).1
  have hjM : g j = S.sup g := (Finset.mem_filter.1 hjT).2
  obtain ⟨hjp, hjb⟩ := Finset.mem_filter.1 hjS
  refine ⟨j, by simp at hjp; omega, hjb, ?_, ?_⟩
  · intro i hi hib
    have : g i ≤ S.sup g := Finset.le_sup (f := g) (by simp [hS]; omega)
    show g i ≤ g j
    omega
  · intro i hi hib hji
    have hiS : i ∈ S := by simp [hS]; omega
    have hle : g i ≤ S.sup g := Finset.le_sup (f := g) hiS
    show g i < g j
    rcases lt_or_eq_of_le hle with h | h
    · omega
    · have : i ∈ T := by simp [hT, hiS, h]
      have := Finset.le_max' T i this
      omega

/-- Q3 on the grid: the rightmost argmax is nondecreasing in the probe. -/
theorem kf_ra_mono {N : ℕ} {C : ℕ → ℕ → ℕ} (hC : KWin N C) {t : List ℕ} {p : ℕ}
    (hrk : ∀ i j, i ≤ j → j ≤ p → rowKey t i ≤ rowKey t j) {b b' : ℕ} (hb : b ≤ b')
    (hb' : b' ≤ N) {j₁ j₂ : ℕ} (h₁ : IsRightmostArgmax C (rowKey t) p b j₁)
    (h₂ : IsRightmostArgmax C (rowKey t) p b' j₂) : j₁ ≤ j₂ := by
  obtain ⟨hj1p, hj1b, hj1max, -⟩ := h₁
  obtain ⟨-, -, -, hj2r⟩ := h₂
  by_contra hlt
  rw [Nat.not_le] at hlt
  have ht21 : rowKey t j₂ ≤ rowKey t j₁ := hrk _ _ hlt.le hj1p
  have e1 := hj1max j₂ (by omega) (le_trans ht21 hj1b)
  have e2 := hj2r j₁ hj1p (le_trans hj1b hb) hlt
  have m := hC.monge (rowKey t j₂) (rowKey t j₁) b b' ht21 hj1b hb hb'
  omega

section Formula

variable {τ N : ℕ} {f : ℕ → ℕ} {t : List ℕ} {C : ℕ → ℕ → ℕ}

/-- The rows formula: the new profile at `b` is the capped score of the rightmost argmax. -/
theorem vecStep_eq_ra (hC : KWin N C) (hf : StepRep N f t) {b : ℕ} (hb : b ≤ N) {j₀ : ℕ}
    (hra : IsRightmostArgmax C (rowKey t) t.length b j₀) :
    vecStep τ f C b = min (j₀ + C (rowKey t j₀) b) τ := by
  unfold vecStep
  congr 1
  obtain ⟨hj₀p, hj₀b, hmax, -⟩ := hra
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    have hmb := (Finset.mem_Icc.1 hm).2
    have hfm : f m ≤ t.length := by rw [hf.len]; exact hf.mono (le_trans hmb hb) le_rfl
    have hrk : rowKey t (f m) ≤ m := hf.rowKey_le (by omega) le_rfl
    have hCm : C m b ≤ C (rowKey t (f m)) b := kf_left_anti hC hrk hmb hb
    have := hmax (f m) hfm (by omega)
    omega
  · have hf0 := hf.le_f_rowKey hj₀p
    exact le_trans (by omega) (Finset.le_sup (f := fun m => f m + C m b)
      (Finset.mem_Icc.2 ⟨Nat.zero_le _, hj₀b⟩))

theorem vecStep_mono (hC : KWin N C) {b b' : ℕ} (hb : b ≤ b') (hb' : b' ≤ N) :
    vecStep τ f C b ≤ vecStep τ f C b' := by
  unfold vecStep
  apply min_le_min_right
  apply Finset.sup_le
  intro m hm
  have hmb := (Finset.mem_Icc.1 hm).2
  have := kf_right_mono hC hmb hb hb'
  exact le_trans (by omega) (Finset.le_sup (f := fun m => f m + C m b')
    (Finset.mem_Icc.2 ⟨Nat.zero_le _, le_trans hmb hb⟩))

theorem vecStep_le (b : ℕ) : vecStep τ f C b ≤ τ := min_le_right _ _

end Formula

/-! ### The lookup of a midpoint's value -/

theorem mem_fMids {ivs : List (ℕ × ℕ)} {m : ℕ} :
    m ∈ fMids ivs ↔ ∃ iv ∈ ivs, iv.1 < iv.2 ∧ (iv.1 + iv.2) / 2 = m := by
  unfold fMids
  rw [Finset.mem_sort, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨iv, hiv, rfl⟩
    have := List.mem_filter.1 hiv
    exact ⟨iv, this.1, by simpa using this.2, rfl⟩
  · rintro ⟨iv, hiv, hlt, rfl⟩
    exact ⟨iv, List.mem_filter.2 ⟨hiv, by simpa using hlt⟩, rfl⟩

theorem fMids_length_le (ivs : List (ℕ × ℕ)) : (fMids ivs).length ≤ ivs.length := by
  unfold fMids
  rw [Finset.length_sort]
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map]
  exact List.length_filter_le _ _

section Lookup

variable {τ N : ℕ} {f : ℕ → ℕ} {t : List ℕ} {C : ℕ → ℕ → ℕ}

/-- Every open interval's midpoint is evaluated correctly by the round's `fMaxima` call. -/
theorem fLookup_eq (hC : KWin N C) (hf : StepRep N f t) {ivs : List (ℕ × ℕ)}
    (hiv : ∀ iv ∈ ivs, iv.2 ≤ N + 1) {iv : ℕ × ℕ} (hmem : iv ∈ ivs) (hopen : iv.1 < iv.2) :
    fLookup (fMaxima τ C t (fMids ivs) 0 t.length).1 ((iv.1 + iv.2) / 2) =
      vecStep τ f C ((iv.1 + iv.2) / 2) := by
  have hrk : ∀ i j, i ≤ j → j ≤ t.length → rowKey t i ≤ rowKey t j :=
    fun i j hij hj => hf.rowKey_mono hij hj
  have spec := fMaxima_spec τ C t t.length N
    (fun b b' j j' hb hb' h1 h2 => kf_ra_mono hC hrk hb hb' h1 h2) (fMids ivs) 0 t.length le_rfl
    (Finset.pairwise_sort _ _)
    (fun m hm => by
      obtain ⟨iv', hiv', hlt, rfl⟩ := mem_fMids.1 hm
      have := hiv iv' hiv'; omega)
    (fun m _ => by
      obtain ⟨j, hj⟩ := kf_ra_exists C t t.length m
      exact ⟨j, hj, Nat.zero_le _, hj.1⟩)
  set m := (iv.1 + iv.2) / 2
  have hmN : m ≤ N := by have := hiv iv hmem; omega
  obtain ⟨x, hx, hxm⟩ := spec.2 m (mem_fMids.2 ⟨iv, hmem, hopen, rfl⟩)
  unfold fLookup
  rcases hfind : (fMaxima τ C t (fMids ivs) 0 t.length).1.find? (fun x => decide (x.1 = m))
    with _ | y
  · rw [List.find?_eq_none] at hfind
    exact absurd (by simpa using hxm) (hfind x hx)
  · have hy := List.mem_of_find?_eq_some hfind
    have hym : y.1 = m := by simpa using List.find?_some hfind
    obtain ⟨j, hj, hval⟩ := spec.1 y hy
    rw [hym] at hj hval
    show ((List.find? (fun x => decide (x.1 = m)) (fMaxima τ C t (fMids ivs) 0 t.length).1).map
      Prod.snd).getD 0 = _
    rw [hfind, Option.map_some, Option.getD_some, hval, vecStep_eq_ra hC hf hmN hj]

end Lookup

/-! ### The batched binary search -/

/-- Interval `iv` of threshold `j` brackets the least `b ≤ N` with `F b ≥ j` (`N + 1` if none). -/
def IvOK (F : ℕ → ℕ) (N j : ℕ) (iv : ℕ × ℕ) : Prop :=
  iv.1 ≤ iv.2 ∧ iv.2 ≤ N + 1 ∧ (∀ b, b < iv.1 → F b < j) ∧ (iv.2 ≤ N → j ≤ F iv.2)

/-- The round invariant: interval `i` brackets threshold `i + 1` and has width `≤ W`. -/
def RoundInv (F : ℕ → ℕ) (N W : ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ i (hi : i < ivs.length), IvOK F N (i + 1) ivs[i] ∧ ivs[i].2 - ivs[i].1 ≤ W

section Rounds

variable {τ N : ℕ} {f : ℕ → ℕ} {t : List ℕ} {C : ℕ → ℕ → ℕ}

theorem fRound_length (ivs : List (ℕ × ℕ)) : (fRound τ C t ivs).1.length = ivs.length := by
  exact List.length_mapIdx

theorem fRound_inv (hC : KWin N C) (hf : StepRep N f t) {W : ℕ} {ivs : List (ℕ × ℕ)}
    (h : RoundInv (vecStep τ f C) N W ivs) :
    RoundInv (vecStep τ f C) N (W / 2) (fRound τ C t ivs).1 := by
  have hiv : ∀ iv ∈ ivs, iv.2 ≤ N + 1 := by
    intro iv hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    exact (h i hi).1.2.1
  intro i hi
  have hi' : i < ivs.length := by rw [fRound_length] at hi; exact hi
  obtain ⟨⟨h1, h2, h3, h4⟩, hw⟩ := h i hi'
  have hmem : ivs[i] ∈ ivs := List.getElem_mem hi'
  simp only [fRound, List.getElem_mapIdx]
  split_ifs with hopen hle
  · rw [fLookup_eq hC hf hiv hmem hopen] at hle
    refine ⟨⟨by omega, by omega, h3, fun _ => hle⟩, by omega⟩
  · rw [fLookup_eq hC hf hiv hmem hopen] at hle
    refine ⟨⟨by omega, h2, fun b hb => ?_, h4⟩, by omega⟩
    have := vecStep_mono (τ := τ) (f := f) hC (show b ≤ (ivs[i].1 + ivs[i].2) / 2 by omega)
      (by omega)
    omega
  · exact ⟨⟨h1, h2, h3, h4⟩, by omega⟩

theorem fRounds_length : ∀ (k : ℕ) (ivs : List (ℕ × ℕ)),
    (fRounds τ C t k ivs).1.length = ivs.length
  | 0, _ => rfl
  | k + 1, ivs => by
    simp only [fRounds]; rw [fRounds_length k, fRound_length]

theorem fRounds_inv (hC : KWin N C) (hf : StepRep N f t) : ∀ (k : ℕ) {W : ℕ}
    {ivs : List (ℕ × ℕ)}, RoundInv (vecStep τ f C) N W ivs →
    RoundInv (vecStep τ f C) N (W / 2 ^ k) (fRounds τ C t k ivs).1
  | 0, W, ivs, h => by simpa [fRounds] using h
  | k + 1, W, ivs, h => by
    simp only [fRounds]
    have := fRounds_inv hC hf k (fRound_inv hC hf h)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

end Rounds

/-! ### One piece -/

/-- A filter that keeps exactly a prefix is a `take`. -/
theorem kf_filter_eq_take (P : ℕ → Bool) : ∀ (l : List ℕ) (k : ℕ),
    (∀ i (hi : i < l.length), (P l[i] = true ↔ i < k)) → l.filter P = l.take k
  | [], _, _ => by simp
  | a :: l, k, h => by
    rcases k with _ | k
    · have hall : ∀ x ∈ a :: l, P x = false := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        have := h i hi; simp at this; simpa using this
      rw [List.take_zero, List.filter_eq_nil_iff]
      intro x hx; simp [hall x hx]
    · have ha : P a = true := (h 0 (by simp)).2 (by omega)
      rw [List.filter_cons_of_pos ha, List.take_succ_cons,
        kf_filter_eq_take P l k (fun i hi => by
          have := h (i + 1) (by simp; omega); simp at this; simpa using this)]

/-- **One piece.** From the step keys of `f`, `fPiece` returns the step keys of
`vecStep τ f C` (for every `τ`, on the grid `0..N`). -/
theorem fPiece_spec {τ N : ℕ} {f : ℕ → ℕ} {t : List ℕ} {C : ℕ → ℕ → ℕ} (hC : KWin N C)
    (hf : StepRep N f t) : StepRep N (vecStep τ f C) (fPiece τ N C t).1 := by
  set K := Nat.log 2 (N + 1) + 1
  have hinit : RoundInv (vecStep τ f C) N (N + 1) (List.replicate τ (0, N + 1)) := by
    intro i hi
    simp only [List.getElem_replicate]
    exact ⟨⟨Nat.zero_le _, le_rfl, fun b hb => absurd hb (Nat.not_lt_zero _), fun h => by omega⟩,
      by omega⟩
  have hfin := fRounds_inv (τ := τ) hC hf K hinit
  have hzero : (N + 1) / 2 ^ K = 0 := Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  rw [hzero] at hfin
  set ivs := (fRounds τ C t K (List.replicate τ (0, N + 1))).1 with hivs
  have hlen : ivs.length = τ := by rw [hivs, fRounds_length, List.length_replicate]
  set xs := ivs.map Prod.fst with hxs
  have hxlen : xs.length = τ := by rw [hxs, List.length_map, hlen]
  -- each final value is the least `b ≤ N` with `(vecStep τ f C) b ≥ i + 1`
  have hkey : ∀ i (hi : i < xs.length), ∀ b, b ≤ N → (xs[i] ≤ b ↔ i + 1 ≤ (vecStep τ f C) b) := by
    intro i hi b hb
    have hi' : i < ivs.length := by rw [hlen]; omega
    obtain ⟨⟨h1, h2, h3, h4⟩, hw⟩ := hfin i hi'
    have hx : xs[i] = ivs[i].1 := by simp [hxs]
    rw [hx]
    constructor
    · intro hxb
      have := h4 (by omega)
      exact le_trans this (vecStep_mono hC (by omega) hb)
    · intro hFb
      by_contra hc
      have := h3 b (by omega)
      omega
  have hFN : vecStep τ f C N ≤ τ := vecStep_le N
  have hfilt : xs.filter (fun x => decide (x ≤ N)) = xs.take ((vecStep τ f C) N) :=
    kf_filter_eq_take _ xs ((vecStep τ f C) N) (fun i hi => by
      rw [decide_eq_true_iff, hkey i hi N le_rfl]; omega)
  show StepRep N (vecStep τ f C) ((ivs.map Prod.fst).filter (fun x => decide (x ≤ N)))
  rw [← hxs, hfilt]
  refine ⟨fun x hx => ?_, fun j b hb => ?_⟩
  · have hx' := List.mem_take_iff_getElem.1 hx
    obtain ⟨i, hi, rfl⟩ := hx'
    have hiN : i < (vecStep τ f C) N := by have := hi; simp at this; omega
    exact (hkey i (by omega) N le_rfl).2 (by omega)
  · rw [List.length_take, min_eq_left (by omega)]
    constructor
    · rintro ⟨hj, hjb⟩
      rw [kf_getD_eq (by rw [List.length_take]; omega), List.getElem_take] at hjb
      exact (hkey j (by omega) b hb).1 hjb
    · intro hFb
      have hjN : j < (vecStep τ f C) N := by have := vecStep_mono (τ := τ) (f := f) hC hb le_rfl; omega
      refine ⟨hjN, ?_⟩
      rw [kf_getD_eq (by rw [List.length_take]; omega), List.getElem_take]
      exact (hkey j (by omega) b hb).2 hFb

end RangeLIS
