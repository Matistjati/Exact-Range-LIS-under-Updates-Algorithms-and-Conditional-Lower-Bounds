import RangeLIS.Chain

/-!
# Q2, Q3: window Monge, survival under capping, monotone rightmost argmax

`RESULT.md` §1 and `AUDIT.md` §1. The four-point inequality is stated additively in `ℕ`
(no subtraction): `C(a,b) + C(a',b') ≥ C(a,b') + C(a',b)` for `a ≤ a' ≤ b ≤ b'`.
-/

namespace RangeLIS

/-- **Q2a** Majorization step (AUDIT.md §1): `min(·, τ)` preserves the four-point
inequality between an outer value `u ≥ x, y` and an inner value `v ≤ x, y`. -/
theorem min_cap_majorize (τ u v x y : ℕ) (hxu : x ≤ u) (hyu : y ≤ u) (hvx : v ≤ x) (hvy : v ≤ y)
    (hs : u + v ≤ x + y) : min u τ + min v τ ≤ min x τ + min y τ := by
  omega

/-- **Q2b** Window-LIS Monge inequality on a position piece. -/
theorem winD_monge (D : List Pt) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (a a' b b' : WithBot Key) (h₁ : a ≤ a') (h₂ : a' ≤ b) (h₃ : b ≤ b') :
    winD D a b' + winD D a' b ≤ winD D a b + winD D a' b' := by
  -- `C`: a longest chain in `(a, b']`; `E`: a longest chain in `(a', b]`
  obtain ⟨C, hC, hCm, hClen⟩ := exists_dchain_winD hD a b'
  obtain ⟨E, hE, hEm, hElen⟩ := exists_dchain_winD hD a' b
  have hCm' : ∀ x ∈ C, x ∈ D ∧ a < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b' :=
    fun x hx => ⟨(hCm x hx).1, (inWin_iff _ _ _).1 (hCm x hx).2⟩
  have hEm' : ∀ x ∈ E, x ∈ D ∧ a' < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b :=
    fun x hx => ⟨(hEm x hx).1, (inWin_iff _ _ _).1 (hEm x hx).2⟩
  -- `C = C_X · C_Y · C_Z` by key
  set CX := C.filter (fun x => decide ((key x : WithBot Key) ≤ a')) with hCX
  set CY := C.filter (fun x => decide (a' < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b))
    with hCY
  set CZ := C.filter (fun x => decide (b < (key x : WithBot Key))) with hCZ
  have mX : ∀ x ∈ CX, x ∈ C ∧ (key x : WithBot Key) ≤ a' := fun x hx => by
    simpa using List.mem_filter.1 hx
  have mY : ∀ x ∈ CY, x ∈ C ∧ a' < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b :=
    fun x hx => by simpa using List.mem_filter.1 hx
  have mZ : ∀ x ∈ CZ, x ∈ C ∧ b < (key x : WithBot Key) := fun x hx => by
    simpa using List.mem_filter.1 hx
  have domC : ∀ x ∈ C, ∀ y ∈ C, (key x : WithBot Key) < key y → Dom x y :=
    fun x hx y hy h => dom_of_key_lt hC hx hy h
  have posC : ∀ x ∈ C, ∀ y ∈ C, (key x : WithBot Key) < key y → coord true x < coord true y :=
    fun x hx y hy h => ((dom_iff true x y).1 (domC x hx y hy h)).1
  -- position thresholds `s` (last of `C_X`) and `t` (first of `C_Z`)
  obtain ⟨L0, H0, hLH, hbd⟩ := exists_bounds (C.map (coord true))
  have hbd' : ∀ x ∈ C, L0 < coord true x ∧ coord true x < H0 :=
    fun x hx => hbd _ (List.mem_map_of_mem hx)
  set s := (CX.map (coord true)).foldr max L0 with hs
  set t := (CZ.map (coord true)).foldr min H0 with ht
  have hxs : ∀ x ∈ CX, coord true x ≤ s := fun x hx => le_foldr_max_int (List.mem_map_of_mem hx)
  have hzt : ∀ z ∈ CZ, t ≤ coord true z := fun z hz => foldr_min_le (List.mem_map_of_mem hz)
  have hs_cases : s = L0 ∨ ∃ x ∈ CX, coord true x = s := by
    rcases foldr_max_mem_or (CX.map (coord true)) L0 with h | h
    · exact Or.inl h
    · obtain ⟨x, hx, hxs⟩ := List.mem_map.1 h
      exact Or.inr ⟨x, hx, hxs⟩
  have ht_cases : t = H0 ∨ ∃ z ∈ CZ, coord true z = t := by
    rcases foldr_min_mem_or (CZ.map (coord true)) H0 with h | h
    · exact Or.inl h
    · obtain ⟨z, hz, hzt⟩ := List.mem_map.1 h
      exact Or.inr ⟨z, hz, hzt⟩
  have hY : ∀ y ∈ CY, s < coord true y ∧ coord true y < t := by
    intro y hy
    constructor
    · rcases hs_cases with h | ⟨x, hx, h⟩
      · rw [h]
        exact (hbd' y (mY y hy).1).1
      · rw [← h]
        exact posC x (mX x hx).1 y (mY y hy).1 (lt_of_le_of_lt (mX x hx).2 (mY y hy).2.1)
    · rcases ht_cases with h | ⟨z, hz, h⟩
      · rw [h]
        exact (hbd' y (mY y hy).1).2
      · rw [← h]
        exact posC y (mY y hy).1 z (mZ z hz).1 (lt_of_le_of_lt (mY y hy).2.2 (mZ z hz).2)
  have hst : s < t := by
    rcases hs_cases with h | ⟨x, hx, h⟩ <;> rcases ht_cases with h' | ⟨z, hz, h'⟩
    · rw [h, h']
      exact hLH
    · rw [h, ← h']
      exact (hbd' z (mZ z hz).1).1
    · rw [← h, h']
      exact (hbd' x (mX x hx).1).2
    · rw [← h, ← h']
      exact posC x (mX x hx).1 z (mZ z hz).1
        (lt_of_le_of_lt (mX x hx).2 (lt_of_le_of_lt h₂ (mZ z hz).2))
  -- uncross `C_Y` with `E` on positions
  obtain ⟨S, T, hS, hT, hperm, hSb, hTa⟩ :=
    uncross_aux _ true CY E rfl (hC.sublist List.filter_sublist) hE s t hst hY
  have hST : ∀ y, y ∈ S ∨ y ∈ T →
      y ∈ D ∧ a' < (key y : WithBot Key) ∧ (key y : WithBot Key) ≤ b := by
    intro y hy
    have : y ∈ CY ++ E := hperm.subset (by rcases hy with hy | hy <;> simp [hy])
    rcases List.mem_append.1 this with hy | hy
    · exact ⟨(hCm' y (mY y hy).1).1, (mY y hy).2⟩
    · exact hEm' y hy
  have cross : ∀ x y : Pt, coord true x < coord true y →
      (key x : WithBot Key) < key y → Dom x y := fun x y hp hk => by
    have hp' : x.1 < y.1 := by simp only [coord, ite_true] at hp; omega
    exact ⟨hp', val_lt_of_key_lt hp' (WithBot.coe_lt_coe.1 hk)⟩
  -- `C_X · T` is a chain in `(a, b]`
  have h1 := dchain_le_winD hD (a := a) (b := b) (C := CX ++ T)
    (List.pairwise_append.2 ⟨hC.sublist List.filter_sublist, hT, fun x hx y hy =>
      cross x y (lt_of_le_of_lt (hxs x hx) (hTa y hy))
        (lt_of_le_of_lt (mX x hx).2 (hST y (Or.inr hy)).2.1)⟩)
    (by
      intro x hx
      rw [inWin_iff]
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hCm' x (mX x hx).1).1, (hCm' x (mX x hx).1).2.1, (mX x hx).2.trans h₂⟩
      · have := hST x (Or.inr hx)
        exact ⟨this.1, lt_of_le_of_lt h₁ this.2.1, this.2.2⟩)
  -- `S · C_Z` is a chain in `(a', b']`
  have h2 := dchain_le_winD hD (a := a') (b := b') (C := S ++ CZ)
    (List.pairwise_append.2 ⟨hS, hC.sublist List.filter_sublist, fun y hy z hz =>
      cross y z (lt_of_lt_of_le (hSb y hy) (hzt z hz))
        (lt_of_le_of_lt (hST y (Or.inl hy)).2.2 (mZ z hz).2)⟩)
    (by
      intro x hx
      rw [inWin_iff]
      rcases List.mem_append.1 hx with hx | hx
      · have := hST x (Or.inl hx)
        exact ⟨this.1, this.2.1, this.2.2.trans h₃⟩
      · exact ⟨(hCm' x (mZ x hx).1).1, lt_of_le_of_lt h₂ (mZ x hx).2,
          (hCm' x (mZ x hx).1).2.2⟩)
  -- lengths
  have hlenC : C.length = CX.length + CY.length + CZ.length := by
    have : C.Perm (CX ++ CY ++ CZ) := by
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append]
      rw [hCX, hCY, hCZ, count_filter_ite, count_filter_ite, count_filter_ite]
      rcases le_or_gt (key z : WithBot Key) a' with hz | hz
      · have n2 : ¬ (a' < (key z : WithBot Key) ∧ (key z : WithBot Key) ≤ b) :=
          fun h => absurd hz (not_le.2 h.1)
        have n3 : ¬ b < (key z : WithBot Key) := not_lt.2 (hz.trans h₂)
        simp [hz, n2, n3]
      · rcases le_or_gt (key z : WithBot Key) b with hz' | hz'
        · simp [not_le.2 hz, hz, hz', not_lt.2 hz']
        · simp [not_le.2 hz, not_le.2 hz', hz']
    have := this.length_eq
    simp only [List.length_append] at this
    omega
  have hlenST : S.length + T.length = CY.length + E.length := by
    simpa using hperm.length_eq
  simp only [List.length_append] at h1 h2
  omega

/-- A smaller window has a smaller window LIS. -/
theorem winD_mono (D : List Pt) {a a₁ b b₁ : WithBot Key} (ha : a ≤ a₁) (hb : b₁ ≤ b) :
    winD D a₁ b₁ ≤ winD D a b := by
  unfold winD
  apply lis_mono
  apply List.Sublist.map
  have : D.filter (inWin a₁ b₁) = (D.filter (inWin a b)).filter (inWin a₁ b₁) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    simp only [inWin]
    by_cases h : a₁ < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b₁
    · have h' : a < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b :=
        ⟨lt_of_le_of_lt ha h.1, le_trans h.2 hb⟩
      rw [decide_eq_true h, decide_eq_true h']
      rfl
    · rw [decide_eq_false h]
      rfl
  rw [this]
  exact List.filter_sublist

/-- **Q2c** The Monge inequality survives capping. -/
theorem capWin_monge (τ : ℕ) (D : List Pt) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (a a' b b' : WithBot Key) (h₁ : a ≤ a') (h₂ : a' ≤ b) (h₃ : b ≤ b') :
    capWin τ D a b' + capWin τ D a' b ≤ capWin τ D a b + capWin τ D a' b' := by
  unfold capWin
  exact min_cap_majorize τ _ _ _ _ (winD_mono D le_rfl h₃) (winD_mono D h₁ le_rfl)
    (winD_mono D h₁ le_rfl) (winD_mono D le_rfl h₃) (winD_monge D hD a a' b b' h₁ h₂ h₃)

/-- `j` is the rightmost maximiser of `i + C(t i, b)` over the feasible rows
`i ≤ p, t i ≤ b`. -/
def IsRightmostArgmax {K : Type*} [LinearOrder K] (C : K → K → ℕ) (t : ℕ → K) (p : ℕ)
    (b : K) (j : ℕ) : Prop :=
  j ≤ p ∧ t j ≤ b ∧
  (∀ i ≤ p, t i ≤ b → i + C (t i) b ≤ j + C (t j) b) ∧
  (∀ i ≤ p, t i ≤ b → j < i → i + C (t i) b < j + C (t j) b)

/-- **Q3** The rightmost maximiser is nondecreasing in the threshold (abstract Monge `C`,
row keys `t` nondecreasing on `0..p`; feasibility is the staircase `t i ≤ b`). -/
theorem rightmost_argmax_mono {K : Type*} [LinearOrder K] (C : K → K → ℕ)
    (hC : ∀ a a' b b', a ≤ a' → a' ≤ b → b ≤ b' → C a b' + C a' b ≤ C a b + C a' b')
    (t : ℕ → K) (p : ℕ) (ht : ∀ i j, i ≤ j → j ≤ p → t i ≤ t j)
    (b b' : K) (hb : b ≤ b') (j₁ j₂ : ℕ)
    (h₁ : IsRightmostArgmax C t p b j₁) (h₂ : IsRightmostArgmax C t p b' j₂) : j₁ ≤ j₂ := by
  obtain ⟨hj1p, hj1b, hj1max, -⟩ := h₁
  obtain ⟨-, -, -, hj2r⟩ := h₂
  by_contra hlt
  rw [Nat.not_le] at hlt
  have ht21 : t j₂ ≤ t j₁ := ht _ _ hlt.le hj1p
  have e1 := hj1max j₂ (by omega) (le_trans ht21 hj1b)
  have e2 := hj2r j₁ hj1p (le_trans hj1b hb) hlt
  have m := hC (t j₂) (t j₁) b b' ht21 hj1b hb
  omega

/-- **Q3′** Q3 for the capped window matrix of a piece, as used in fold (1). -/
theorem rightmost_argmax_mono_capWin (τ : ℕ) (D : List Pt)
    (hD : D.Pairwise (fun x y => x.1 < y.1))
    (t : ℕ → WithBot Key) (p : ℕ) (ht : ∀ i j, i ≤ j → j ≤ p → t i ≤ t j)
    (b b' : WithBot Key) (hb : b ≤ b') (j₁ j₂ : ℕ)
    (h₁ : IsRightmostArgmax (capWin τ D) t p b j₁)
    (h₂ : IsRightmostArgmax (capWin τ D) t p b' j₂) : j₁ ≤ j₂ :=
  rightmost_argmax_mono (capWin τ D) (fun _ _ _ _ h₁ h₂ h₃ => capWin_monge τ D hD _ _ _ _ h₁ h₂ h₃)
    t p ht b b' hb j₁ j₂ h₁ h₂

end RangeLIS
