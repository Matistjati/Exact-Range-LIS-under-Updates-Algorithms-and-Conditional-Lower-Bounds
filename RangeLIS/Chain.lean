import RangeLIS.Transpose

/-!
# Dominance chains of points, the window bridge, and uncrossing

Proof infrastructure for Q1 and Q2b (no statement here is part of the trusted surface).
A *dominance chain* is a list of points strictly increasing in position and in value.

* Bridge: on a position-sorted piece `D`, `winD D a b` is the maximum length of a dominance
  chain of points of `D` with keys in `(a, b]` (`dchain_le_winD`, `exists_dchain_winD`).
* Uncrossing (`uncross_aux`): copied from `results/sqrt-lis/verification/05-lean/DynLIS/Window.lean`
  (Lemma 4.2 there), with points `ℕ × ℤ` in place of `ℤ × ℤ`.
-/

namespace RangeLIS

/-- Strict dominance of points: `p` is before and below `q`. -/
def Dom (p q : Pt) : Prop := p.1 < q.1 ∧ p.2 < q.2

/-- A dominance chain. -/
def DChain (c : List Pt) : Prop := c.Pairwise Dom

/-- Coordinate `c` of a point as an integer: `true` is the position, `false` the value. -/
def coord (c : Bool) (p : Pt) : ℤ := if c then (p.1 : ℤ) else p.2

theorem dom_iff (c : Bool) (p q : Pt) :
    Dom p q ↔ coord c p < coord c q ∧ coord (!c) p < coord (!c) q := by
  cases c <;> simp [Dom, coord, and_comm]

theorem key_lt_of_dom {p q : Pt} (h : Dom p q) : key p < key q :=
  (key_lt_iff p q).2 (Or.inl h.2)

/-- Before in position and smaller in key means smaller in value. -/
theorem val_lt_of_key_lt {p q : Pt} (h₁ : p.1 < q.1) (h₂ : key p < key q) : p.2 < q.2 := by
  rcases (key_lt_iff p q).1 h₂ with h | ⟨_, h⟩
  · exact h
  · omega

theorem coe_key_lt_of_dom {p q : Pt} (h : Dom p q) : (key p : WithBot Key) < key q :=
  WithBot.coe_lt_coe.2 (key_lt_of_dom h)

theorem pairwise_total {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y ∨ R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with hxa | hx' <;> rcases List.mem_cons.1 hy with hya | hy'
    · exact Or.inl (hxa.trans hya.symm)
    · subst hxa
      exact Or.inr (Or.inl (h.1 y hy'))
    · subst hya
      exact Or.inr (Or.inr (h.1 x hx'))
    · exact ih h.2 hx' hy'

/-- In a chain, a smaller coordinate means dominated. -/
theorem dom_of_lt (c : Bool) {W : List Pt} (hW : DChain W) {x y : Pt} (hx : x ∈ W)
    (hy : y ∈ W) (h : coord c x < coord c y) : Dom x y := by
  rcases pairwise_total hW hx hy with rfl | h' | h'
  · exact absurd h (lt_irrefl _)
  · exact h'
  · exact absurd ((dom_iff c y x).1 h').1 (not_lt.2 h.le)

/-- In a chain, a smaller key means dominated. -/
theorem dom_of_key_lt {W : List Pt} (hW : DChain W) {x y : Pt} (hx : x ∈ W)
    (hy : y ∈ W) (h : (key x : WithBot Key) < key y) : Dom x y := by
  rcases pairwise_total hW hx hy with rfl | h' | h'
  · exact absurd h (lt_irrefl _)
  · exact h'
  · exact absurd (coe_key_lt_of_dom h') (not_lt.2 h.le)

theorem exists_bounds (l : List ℤ) : ∃ L H : ℤ, L < H ∧ ∀ x ∈ l, L < x ∧ x < H := by
  induction l with
  | nil => exact ⟨0, 1, by omega, by simp⟩
  | cons a l ih =>
    obtain ⟨L, H, hLH, h⟩ := ih
    refine ⟨min L (a - 1), max H (a + 1), by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := h x hx
      omega

theorem le_foldr_max_int {L : List ℤ} {lo x : ℤ} (h : x ∈ L) : x ≤ L.foldr max lo := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_mem_or (L : List ℤ) (lo : ℤ) : L.foldr max lo = lo ∨ L.foldr max lo ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases le_total a (L.foldr max lo) with h | h
    · rw [max_eq_right h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rw [max_eq_left h]
      exact Or.inr (Or.inl rfl)

theorem foldr_min_le {L : List ℤ} {hi x : ℤ} (h : x ∈ L) : L.foldr min hi ≤ x := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem foldr_min_mem_or (L : List ℤ) (hi : ℤ) : L.foldr min hi = hi ∨ L.foldr min hi ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases le_total a (L.foldr min hi) with h | h
    · rw [min_eq_left h]
      exact Or.inr (Or.inl rfl)
    · rw [min_eq_right h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

theorem count_filter_ite {α : Type*} [DecidableEq α] (p : α → Bool) (z : α) (l : List α) :
    (l.filter p).count z = if p z then l.count z else 0 := by
  split_ifs with h
  · exact List.count_filter h
  · exact List.count_eq_zero.2 (fun hz => h (List.of_mem_filter hz))

/-- Uncrossing (05-lean Lemma 4.2) for coordinate `coord c`, by strong induction on
`|U| + |W|`, alternating coordinates. -/
theorem uncross_aux (n : ℕ) : ∀ (c : Bool) (U W : List Pt), U.length + W.length = n →
    DChain U → DChain W → ∀ a b : ℤ, a < b → (∀ x ∈ U, a < coord c x ∧ coord c x < b) →
    ∃ S T : List Pt, DChain S ∧ DChain T ∧ (S ++ T).Perm (U ++ W) ∧
      (∀ x ∈ S, coord c x < b) ∧ (∀ x ∈ T, a < coord c x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c U W hn hU hW a b hab hUab
  by_cases hbase : ∀ x ∈ W, a < coord c x ∧ coord c x < b
  · exact ⟨U, W, hU, hW, List.Perm.refl _, fun x hx => (hUab x hx).2,
      fun x hx => (hbase x hx).1⟩
  obtain ⟨x0, hx0, hx0'⟩ : ∃ x ∈ W, ¬ (a < coord c x ∧ coord c x < b) := by
    push Not at hbase ⊢
    exact hbase
  set Wlo := W.filter (fun x => coord c x ≤ a) with hWlo
  set Wmid := W.filter (fun x => a < coord c x ∧ coord c x < b) with hWmid
  set Whi := W.filter (fun x => b ≤ coord c x) with hWhi
  have hlt : Wmid.length < W.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨x0, hx0, by simpa using hx0'⟩
  have mem_lo : ∀ e ∈ Wlo, e ∈ W ∧ coord c e ≤ a := fun e he => by
    simpa using List.mem_filter.1 he
  have mem_mid : ∀ y ∈ Wmid, y ∈ W ∧ a < coord c y ∧ coord c y < b := fun y hy => by
    simpa using List.mem_filter.1 hy
  have mem_hi : ∀ f ∈ Whi, f ∈ W ∧ b ≤ coord c f := fun f hf => by
    simpa using List.mem_filter.1 hf
  obtain ⟨L0, H0, hLH, hbd⟩ := exists_bounds (W.map (coord (!c)))
  have hbd' : ∀ x ∈ W, L0 < coord (!c) x ∧ coord (!c) x < H0 :=
    fun x hx => hbd _ (List.mem_map_of_mem hx)
  set a' := (Wlo.map (coord (!c))).foldr max L0 with ha'
  set b' := (Whi.map (coord (!c))).foldr min H0 with hb'
  have hea' : ∀ e ∈ Wlo, coord (!c) e ≤ a' := fun e he =>
    le_foldr_max_int (List.mem_map_of_mem he)
  have hfb' : ∀ f ∈ Whi, b' ≤ coord (!c) f := fun f hf =>
    foldr_min_le (List.mem_map_of_mem hf)
  have ha'_cases : a' = L0 ∨ ∃ e ∈ Wlo, coord (!c) e = a' := by
    rcases foldr_max_mem_or (Wlo.map (coord (!c))) L0 with h | h
    · exact Or.inl h
    · obtain ⟨e, he, hea⟩ := List.mem_map.1 h
      exact Or.inr ⟨e, he, hea⟩
  have hb'_cases : b' = H0 ∨ ∃ f ∈ Whi, coord (!c) f = b' := by
    rcases foldr_min_mem_or (Whi.map (coord (!c))) H0 with h | h
    · exact Or.inl h
    · obtain ⟨f, hf, hfb⟩ := List.mem_map.1 h
      exact Or.inr ⟨f, hf, hfb⟩
  have dom_lo_mid : ∀ e ∈ Wlo, ∀ y ∈ Wmid, coord (!c) e < coord (!c) y := fun e he y hy =>
    ((dom_iff c e y).1 (dom_of_lt c hW (mem_lo e he).1 (mem_mid y hy).1
      (by have := (mem_lo e he).2; have := (mem_mid y hy).2.1; omega))).2
  have dom_mid_hi : ∀ y ∈ Wmid, ∀ f ∈ Whi, coord (!c) y < coord (!c) f := fun y hy f hf =>
    ((dom_iff c y f).1 (dom_of_lt c hW (mem_mid y hy).1 (mem_hi f hf).1
      (by have := (mem_mid y hy).2.2; have := (mem_hi f hf).2; omega))).2
  have dom_lo_hi : ∀ e ∈ Wlo, ∀ f ∈ Whi, coord (!c) e < coord (!c) f := fun e he f hf =>
    ((dom_iff c e f).1 (dom_of_lt c hW (mem_lo e he).1 (mem_hi f hf).1
      (by have := (mem_lo e he).2; have := (mem_hi f hf).2; omega))).2
  have hmid : ∀ y ∈ Wmid, a' < coord (!c) y ∧ coord (!c) y < b' := by
    intro y hy
    constructor
    · rcases ha'_cases with h | ⟨e, he, h⟩
      · rw [h]
        exact (hbd' y (mem_mid y hy).1).1
      · rw [← h]
        exact dom_lo_mid e he y hy
    · rcases hb'_cases with h | ⟨f, hf, h⟩
      · rw [h]
        exact (hbd' y (mem_mid y hy).1).2
      · rw [← h]
        exact dom_mid_hi y hy f hf
  have hab' : a' < b' := by
    rcases ha'_cases with h | ⟨e, he, h⟩ <;> rcases hb'_cases with h' | ⟨f, hf, h'⟩
    · rw [h, h']
      exact hLH
    · rw [h, ← h']
      exact (hbd' f (mem_hi f hf).1).1
    · rw [← h, h']
      exact (hbd' e (mem_lo e he).1).2
    · rw [← h, ← h']
      exact dom_lo_hi e he f hf
  obtain ⟨S₂, T₂, hS₂, hT₂, hperm, hS₂b, hT₂a⟩ := ih (Wmid.length + U.length) (by omega) (!c)
    Wmid U rfl (hW.sublist List.filter_sublist) hU a' b' hab' hmid
  have hsub : ∀ y, y ∈ S₂ ∨ y ∈ T₂ → a < coord c y ∧ coord c y < b := by
    intro y hy
    have : y ∈ Wmid ++ U := hperm.subset (by rcases hy with hy | hy <;> simp [hy])
    rcases List.mem_append.1 this with hy | hy
    · exact (mem_mid y hy).2
    · exact hUab y hy
  refine ⟨Wlo ++ T₂, S₂ ++ Whi, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨hW.sublist List.filter_sublist, hT₂, ?_⟩
    intro e he y hy
    refine (dom_iff c e y).2 ⟨?_, ?_⟩
    · have := (mem_lo e he).2
      have := (hsub y (Or.inr hy)).1
      omega
    · have := hea' e he
      have := hT₂a y hy
      omega
  · refine List.pairwise_append.2 ⟨hS₂, hW.sublist List.filter_sublist, ?_⟩
    intro y hy f hf
    refine (dom_iff c y f).2 ⟨?_, ?_⟩
    · have := (mem_hi f hf).2
      have := (hsub y (Or.inl hy)).2
      omega
    · have := hfb' f hf
      have := hS₂b y hy
      omega
  · rw [List.perm_iff_count]
    intro z
    have hp := List.perm_iff_count.1 hperm z
    simp only [List.count_append] at hp ⊢
    rw [hWlo, hWhi, count_filter_ite, count_filter_ite]
    rw [hWmid, count_filter_ite] at hp
    simp only [decide_eq_true_eq] at hp ⊢
    split_ifs at hp ⊢ <;> omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := (mem_lo x hx).2
      omega
    · exact (hsub x (Or.inr hx)).2
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hsub x (Or.inl hx)).1
    · have := (mem_hi x hx).2
      omega

/-! ### The bridge between `winD` and dominance chains -/

/-- A position-sorted list containing a position-sorted list contains it as a sublist. -/
theorem sublist_of_subset_sorted {C l : List Pt}
    (hl : l.Pairwise (fun p q => p.1 < q.1)) (hC : C.Pairwise (fun p q => p.1 < q.1))
    (hsub : ∀ x ∈ C, x ∈ l) : C.Sublist l := by
  induction l generalizing C with
  | nil =>
    cases C with
    | nil => exact List.Sublist.slnil
    | cons x C => exact absurd (hsub x (by simp)) (by simp)
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases C with
    | nil => exact List.nil_sublist _
    | cons x C =>
      rw [List.pairwise_cons] at hC
      by_cases hxa : x = a
      · subst hxa
        refine List.Sublist.cons_cons _ (ih hl.2 hC.2 (fun y hy => ?_))
        rcases List.mem_cons.1 (hsub y (by simp [hy])) with rfl | h
        · exact absurd (hC.1 _ hy) (lt_irrefl _)
        · exact h
      · refine List.Sublist.cons _ (ih hl.2 (List.pairwise_cons.2 hC) (fun y hy => ?_))
        rcases List.mem_cons.1 (hsub y hy) with rfl | h
        · exfalso
          have hx := hsub x (by simp)
          rcases List.mem_cons.1 hx with h' | h'
          · exact hxa h'
          · have h1 := hl.1 x h'
            rcases List.mem_cons.1 hy with h'' | h''
            · exact hxa h''.symm
            · have h2 := hC.1 _ h''
              omega
        · exact h

/-- A sublist of points with increasing values, all in the window, is at most `winD`. -/
theorem sublist_le_winD {D C : List Pt} {a b : WithBot Key} (hs : C.Sublist D)
    (hv : (C.map Prod.snd).Pairwise (· < ·)) (hw : ∀ x ∈ C, inWin a b x = true) :
    C.length ≤ winD D a b := by
  have h1 : C.Sublist (D.filter (inWin a b)) := by
    have := hs.filter (inWin a b)
    rwa [List.filter_eq_self.2 hw] at this
  simpa [winD] using le_lis (h1.map Prod.snd) hv

/-- **Bridge (i).** A dominance chain of points of a position-sorted `D` with keys in the
window is at most `winD` long. -/
theorem dchain_le_winD {D C : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    {a b : WithBot Key} (hC : DChain C) (hm : ∀ x ∈ C, x ∈ D ∧ inWin a b x = true) :
    C.length ≤ winD D a b :=
  sublist_le_winD (sublist_of_subset_sorted hD (hC.imp fun h => h.1) fun x hx => (hm x hx).1)
    (List.pairwise_map.2 (hC.imp fun h => h.2)) fun x hx => (hm x hx).2

/-- **Bridge (ii).** `winD` is attained by a sublist of the window with increasing values. -/
theorem exists_sublist_winD (D : List Pt) (a b : WithBot Key) :
    ∃ C : List Pt, C.Sublist D ∧ (C.map Prod.snd).Pairwise (· < ·) ∧
      (∀ x ∈ C, inWin a b x = true) ∧ C.length = winD D a b := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis ((D.filter (inWin a b)).map Prod.snd)
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hs
  exact ⟨t, ht.trans List.filter_sublist, hinc, fun x hx => List.of_mem_filter (ht.subset hx),
    by simpa [winD] using hlen⟩

/-- **Bridge (ii′).** On a position-sorted piece, `winD` is attained by a dominance chain. -/
theorem exists_dchain_winD {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (a b : WithBot Key) :
    ∃ C : List Pt, DChain C ∧ (∀ x ∈ C, x ∈ D ∧ inWin a b x = true) ∧
      C.length = winD D a b := by
  obtain ⟨C, hs, hv, hw, hlen⟩ := exists_sublist_winD D a b
  exact ⟨C, (hD.sublist hs).and (List.pairwise_map.1 hv),
    fun x hx => ⟨hs.subset hx, hw x hx⟩, hlen⟩

theorem inWin_iff (a b : WithBot Key) (x : Pt) :
    inWin a b x = true ↔ a < (key x : WithBot Key) ∧ (key x : WithBot Key) ≤ b := by
  simp [inWin]

end RangeLIS
