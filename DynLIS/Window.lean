import DynLIS.Basic
import DynLIS.Monge

/-!
# Window layer: the block window matrix and the composition identity

`SOLUTION.md` §4–§5. P5, P6, P7, P9 of PLAN.md. P7 goes through a bridge
(increasing sublists of a block = chains of its `(position, value)` points) and P6.

The paper's sentinels `0` and `V` are not needed for `win`: with unbounded integer
values, every `u` below all block values behaves like `0` and every `v` above them
like `V`, so P5, P7 are stated on all of `ℤ` (the paper's `0 ≤ u`, `v' ≤ V` are
dropped; this only strengthens them). P9 takes a lower bound `lo` below every value,
because its maximum ranges over `u ∈ [lo, v]`.
-/

namespace DynLIS

/-- `win` as an integer-valued matrix, for the abstract layer. -/
def winZ (B : List ℤ) (u v : ℤ) : ℤ := (win B u v : ℤ)

/-- `c(v)`: number of elements of the block with value `≤ v`. -/
def cnt (B : List ℤ) (v : ℤ) : ℕ := (B.filter (· ≤ v)).length

/-- `u` and `u'` lie in the same piece of Lemma 4.1: no block value lies in
`(min u u', max u u']`. (Pieces are `(-∞, w₁-1], [w₁, w₂-1], …, [w_m, ∞)`.) -/
def SamePiece (B : List ℤ) (u u' : ℤ) : Prop := ∀ w ∈ B, ¬ (min u u' < w ∧ w ≤ max u u')

/-! ### P5: piecewise constancy (Lemma 4.1) -/

/-- **P5** (Lemma 4.1). For `u, u'` in one piece and `v, v'` in one piece, the set of
block elements with value in the window is *literally the same* sublist. -/
theorem window_samePiece (B : List ℤ) (u u' v v' : ℤ)
    (hu : SamePiece B u u') (hv : SamePiece B v v') :
    B.filter (fun x => u < x ∧ x ≤ v) = B.filter (fun x => u' < x ∧ x ≤ v') := by
  apply List.filter_congr
  intro x hx
  have h1 := hu x hx
  have h2 := hv x hx
  simp only [decide_eq_decide]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> omega

/-- **P5′** (Lemma 4.1, "consequently"). `M` is constant on products of pieces. -/
theorem win_samePiece (B : List ℤ) (u u' v v' : ℤ)
    (hu : SamePiece B u u') (hv : SamePiece B v v') : win B u v = win B u' v' := by
  unfold win
  rw [window_samePiece B u u' v v' hu hv]

/-- **P5″** (Lemma 4.1, "and so are `c(·)`"). -/
theorem cnt_samePiece (B : List ℤ) (v v' : ℤ) (hv : SamePiece B v v') :
    cnt B v = cnt B v' := by
  unfold cnt
  congr 1
  apply List.filter_congr
  intro x hx
  have h := hv x hx
  simp only [decide_eq_decide]
  constructor <;> intro ha <;> omega

/-- **P5‴** P5′ in the abstract form used by `Monge.lean`, with breakpoints the block's
distinct values. -/
theorem pieceConstV_winZ (B : List ℤ) : PieceConstV (winZ B) B.toFinset := by
  intro u v v' h
  simp only [winZ, Nat.cast_inj]
  exact win_samePiece B u u v v' (fun x _ hx => by omega)
    (fun x hx => h x (List.mem_toFinset.2 hx))

/-! ### P6: uncrossing (Lemma 4.2) -/

/-- Strict dominance `(i,a) ≺ (j,b) ⟺ i < j ∧ a < b` on points (position, value). -/
def Dom (p q : ℤ × ℤ) : Prop := p.1 < q.1 ∧ p.2 < q.2

/-- A chain: a list of points, each strictly dominated by every later one. -/
def IsChain (c : List (ℤ × ℤ)) : Prop := c.Pairwise Dom

/-- Coordinate `c` of a point: `true` is the position (`fst`), `false` the value (`snd`). -/
def coord (c : Bool) (p : ℤ × ℤ) : ℤ := if c then p.1 else p.2

theorem dom_iff (c : Bool) (p q : ℤ × ℤ) :
    Dom p q ↔ coord c p < coord c q ∧ coord (!c) p < coord (!c) q := by
  cases c <;> simp [Dom, coord, and_comm]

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
theorem dom_of_lt (c : Bool) {W : List (ℤ × ℤ)} (hW : IsChain W) {x y : ℤ × ℤ} (hx : x ∈ W)
    (hy : y ∈ W) (h : coord c x < coord c y) : Dom x y := by
  rcases pairwise_total hW hx hy with rfl | h' | h'
  · exact absurd h (lt_irrefl _)
  · exact h'
  · exact absurd ((dom_iff c y x).1 h').1 (not_lt.2 h.le)

theorem exists_bounds (l : List ℤ) : ∃ L H : ℤ, L < H ∧ ∀ x ∈ l, L < x ∧ x < H := by
  induction l with
  | nil => exact ⟨0, 1, by norm_num, by simp⟩
  | cons a l ih =>
    obtain ⟨L, H, hLH, h⟩ := ih
    refine ⟨min L (a - 1), max H (a + 1), by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := h x hx
      omega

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

/-- Lemma 4.2 for coordinate `coord c`, by strong induction on `|U| + |W|`; the recursive
call is on the other coordinate `coord (!c)` (the induction alternates coordinates). -/
theorem uncross_aux (n : ℕ) : ∀ (c : Bool) (U W : List (ℤ × ℤ)), U.length + W.length = n →
    IsChain U → IsChain W → ∀ a b : ℤ, a < b → (∀ x ∈ U, a < coord c x ∧ coord c x < b) →
    ∃ S T : List (ℤ × ℤ), IsChain S ∧ IsChain T ∧ (S ++ T).Perm (U ++ W) ∧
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
  -- the three segments of `W`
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
  -- the new thresholds on the other coordinate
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
  -- `W_lo ≺ W_mid ≺ W_hi` along the chain `W`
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
  -- recurse on `W_mid` (inside chain), `U`, the other coordinate, thresholds `a' < b'`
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

/-- **P6** (Lemma 4.2). Chains `U, W`, a coordinate `ξ`, thresholds `a < b` with
`a < ξ(x) < b` on `U`: the multiset union `U ⊎ W` splits into chains `S` (all `ξ < b`)
and `T` (all `ξ > a`). Thresholds are finite integers; the paper's `±∞` thresholds
reduce to this because chains are finite (take a threshold beyond every point). -/
theorem uncrossing (ξ : ℤ × ℤ → ℤ) (hξ : ξ = Prod.fst ∨ ξ = Prod.snd)
    (U W : List (ℤ × ℤ)) (hU : IsChain U) (hW : IsChain W)
    (a b : ℤ) (hab : a < b) (hUab : ∀ x ∈ U, a < ξ x ∧ ξ x < b) :
    ∃ S T : List (ℤ × ℤ), IsChain S ∧ IsChain T ∧ (S ++ T).Perm (U ++ W) ∧
      (∀ x ∈ S, ξ x < b) ∧ (∀ x ∈ T, a < ξ x) := by
  rcases hξ with rfl | rfl
  · have hc : (Prod.fst : ℤ × ℤ → ℤ) = coord true := by funext p; simp [coord]
    rw [hc] at hUab ⊢
    exact uncross_aux _ true U W rfl hU hW a b hab hUab
  · have hc : (Prod.snd : ℤ × ℤ → ℤ) = coord false := by funext p; simp [coord]
    rw [hc] at hUab ⊢
    exact uncross_aux _ false U W rfl hU hW a b hab hUab

/-! ### The P7 bridge: increasing sublists of a block are chains of its points -/

/-- The points `(position, value)` of a list, positions counted from `n`. -/
def ptsFrom (n : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => []
  | x :: l => (n, x) :: ptsFrom (n + 1) l

theorem ptsFrom_map_snd (n : ℤ) (l : List ℤ) : (ptsFrom n l).map Prod.snd = l := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => simp [ptsFrom, ih]

theorem ptsFrom_fst_ge (n : ℤ) (l : List ℤ) : ∀ p ∈ ptsFrom n l, n ≤ p.1 := by
  induction l generalizing n with
  | nil => simp [ptsFrom]
  | cons x l ih =>
    intro p hp
    simp only [ptsFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact le_rfl
    · have := ih (n + 1) p hp
      omega

theorem ptsFrom_sorted (n : ℤ) (l : List ℤ) :
    (ptsFrom n l).Pairwise (fun p q => p.1 < q.1) := by
  induction l generalizing n with
  | nil => simp [ptsFrom]
  | cons x l ih =>
    simp only [ptsFrom, List.pairwise_cons]
    exact ⟨fun q hq => by have := ptsFrom_fst_ge (n + 1) l q hq; omega, ih (n + 1)⟩

/-- A strictly sorted list contained in a strictly sorted list is a sublist of it. -/
theorem sublist_of_subset_sorted {C l : List (ℤ × ℤ)}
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

/-- **Bridge (i).** A chain of points of `B` with values in `p` gives an increasing
sublist of `B.filter p`. -/
theorem chain_length_le_lis (B : List ℤ) (p : ℤ → Bool) (C : List (ℤ × ℤ)) (hC : IsChain C)
    (hmem : ∀ x ∈ C, x ∈ ptsFrom 0 B ∧ p x.2 = true) : C.length ≤ lis (B.filter p) := by
  have hsub : C.Sublist (ptsFrom 0 B) :=
    sublist_of_subset_sorted (ptsFrom_sorted 0 B) (hC.imp (fun h => h.1))
      (fun x hx => (hmem x hx).1)
  have h1 : (C.map Prod.snd).Sublist B := by
    have := hsub.map Prod.snd
    rwa [ptsFrom_map_snd] at this
  have h2 : (C.map Prod.snd).Sublist (B.filter p) :=
    sublist_filter_of h1 (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (hmem y hy).2)
  have h3 : (C.map Prod.snd).Pairwise (· < ·) := hC.map Prod.snd (fun _ _ h => h.2)
  simpa using le_lis h2 h3

/-- **Bridge (ii).** `lis (B.filter p)` is attained by a chain of points of `B`. -/
theorem exists_chain_lis (B : List ℤ) (p : ℤ → Bool) :
    ∃ C : List (ℤ × ℤ), IsChain C ∧ (∀ x ∈ C, x ∈ ptsFrom 0 B ∧ p x.2 = true) ∧
      C.length = lis (B.filter p) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (B.filter p)
  have hsB : s.Sublist ((ptsFrom 0 B).map Prod.snd) := by
    rw [ptsFrom_map_snd]
    exact hs.trans List.filter_sublist
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hsB
  refine ⟨t, ?_, fun x hx => ⟨ht.subset hx, ?_⟩, by simpa using hlen⟩
  · exact ((ptsFrom_sorted 0 B).sublist ht).and (hinc.of_map Prod.snd (fun _ _ h => h))
  · exact List.of_mem_filter (hs.subset (List.mem_map_of_mem hx))

/-! ### P7: supermodularity (Lemma 4.3) -/

/-- **P7** (Lemma 4.3). For `u ≤ u' ≤ v ≤ v'`,
`M(u,v) + M(u',v') ≥ M(u,v') + M(u',v)`. The hypothesis `u' ≤ v` is necessary
(regression 1). -/
theorem win_supermodular (B : List ℤ) (u u' v v' : ℤ)
    (h₁ : u ≤ u') (h₂ : u' ≤ v) (h₃ : v ≤ v') :
    win B u v' + win B u' v ≤ win B u v + win B u' v' := by
  -- `C`: a longest chain in `X ∪ Y ∪ Z = (u, v']`; `D`: a longest chain in `Y = (u', v]`
  obtain ⟨C, hC, hCm, hClen⟩ := exists_chain_lis B (fun x => decide (u < x ∧ x ≤ v'))
  obtain ⟨D, hD, hDm, hDlen⟩ := exists_chain_lis B (fun x => decide (u' < x ∧ x ≤ v))
  have hCm' : ∀ x ∈ C, x ∈ ptsFrom 0 B ∧ u < x.2 ∧ x.2 ≤ v' := fun x hx => by
    simpa using hCm x hx
  have hDm' : ∀ x ∈ D, x ∈ ptsFrom 0 B ∧ u' < x.2 ∧ x.2 ≤ v := fun x hx => by
    simpa using hDm x hx
  -- `C = C_X · C_Y · C_Z`
  set CX := C.filter (fun x => x.2 ≤ u') with hCX
  set CY := C.filter (fun x => u' < x.2 ∧ x.2 ≤ v) with hCY
  set CZ := C.filter (fun x => v < x.2) with hCZ
  have mX : ∀ x ∈ CX, x ∈ C ∧ x.2 ≤ u' := fun x hx => by simpa using List.mem_filter.1 hx
  have mY : ∀ x ∈ CY, x ∈ C ∧ u' < x.2 ∧ x.2 ≤ v := fun x hx => by
    simpa using List.mem_filter.1 hx
  have mZ : ∀ x ∈ CZ, x ∈ C ∧ v < x.2 := fun x hx => by simpa using List.mem_filter.1 hx
  have domC : ∀ x ∈ C, ∀ y ∈ C, x.2 < y.2 → Dom x y := fun x hx y hy h =>
    dom_of_lt false hC hx hy (by simpa [coord] using h)
  -- position thresholds `s` (last of `C_X`) and `t` (first of `C_Z`)
  obtain ⟨L0, H0, hLH, hbd⟩ := exists_bounds (C.map Prod.fst)
  have hbd' : ∀ x ∈ C, L0 < x.1 ∧ x.1 < H0 := fun x hx => hbd _ (List.mem_map_of_mem hx)
  set s := (CX.map Prod.fst).foldr max L0 with hs
  set t := (CZ.map Prod.fst).foldr min H0 with ht
  have hxs : ∀ x ∈ CX, x.1 ≤ s := fun x hx => le_foldr_max_int (List.mem_map_of_mem hx)
  have hzt : ∀ z ∈ CZ, t ≤ z.1 := fun z hz => foldr_min_le (List.mem_map_of_mem hz)
  have hs_cases : s = L0 ∨ ∃ x ∈ CX, x.1 = s := by
    rcases foldr_max_mem_or (CX.map Prod.fst) L0 with h | h
    · exact Or.inl h
    · obtain ⟨x, hx, hxs⟩ := List.mem_map.1 h
      exact Or.inr ⟨x, hx, hxs⟩
  have ht_cases : t = H0 ∨ ∃ z ∈ CZ, z.1 = t := by
    rcases foldr_min_mem_or (CZ.map Prod.fst) H0 with h | h
    · exact Or.inl h
    · obtain ⟨z, hz, hzt⟩ := List.mem_map.1 h
      exact Or.inr ⟨z, hz, hzt⟩
  have hY : ∀ y ∈ CY, s < y.1 ∧ y.1 < t := by
    intro y hy
    constructor
    · rcases hs_cases with h | ⟨x, hx, h⟩
      · rw [h]
        exact (hbd' y (mY y hy).1).1
      · rw [← h]
        exact (domC x (mX x hx).1 y (mY y hy).1
          (by have := (mX x hx).2; have := (mY y hy).2.1; omega)).1
    · rcases ht_cases with h | ⟨z, hz, h⟩
      · rw [h]
        exact (hbd' y (mY y hy).1).2
      · rw [← h]
        exact (domC y (mY y hy).1 z (mZ z hz).1
          (by have := (mY y hy).2.2; have := (mZ z hz).2; omega)).1
  have hst : s < t := by
    rcases hs_cases with h | ⟨x, hx, h⟩ <;> rcases ht_cases with h' | ⟨z, hz, h'⟩
    · rw [h, h']
      exact hLH
    · rw [h, ← h']
      exact (hbd' z (mZ z hz).1).1
    · rw [← h, h']
      exact (hbd' x (mX x hx).1).2
    · rw [← h, ← h']
      exact (domC x (mX x hx).1 z (mZ z hz).1
        (by have := (mX x hx).2; have := (mZ z hz).2; omega)).1
  -- uncross `C_Y` with `D` on positions
  obtain ⟨S, T, hS, hT, hperm, hSb, hTa⟩ :=
    uncrossing Prod.fst (Or.inl rfl) CY D (hC.sublist List.filter_sublist) hD s t hst hY
  have hST : ∀ y, y ∈ S ∨ y ∈ T → y ∈ ptsFrom 0 B ∧ u' < y.2 ∧ y.2 ≤ v := by
    intro y hy
    have : y ∈ CY ++ D := hperm.subset (by rcases hy with hy | hy <;> simp [hy])
    rcases List.mem_append.1 this with hy | hy
    · exact ⟨(hCm' y (mY y hy).1).1, (mY y hy).2⟩
    · exact hDm' y hy
  -- `C_X · T` is a chain in `X ∪ Y = (u, v]`
  have h1 := chain_length_le_lis B (fun x => decide (u < x ∧ x ≤ v)) (CX ++ T)
    (List.pairwise_append.2 ⟨hC.sublist List.filter_sublist, hT, fun x hx y hy =>
      ⟨lt_of_le_of_lt (hxs x hx) (hTa y hy),
        lt_of_le_of_lt (mX x hx).2 (hST y (Or.inr hy)).2.1⟩⟩)
    (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have hc := hCm' x (mX x hx).1
        have := (mX x hx).2
        exact ⟨hc.1, by simp only [decide_eq_true_eq]; omega⟩
      · have := hST x (Or.inr hx)
        exact ⟨this.1, by simp only [decide_eq_true_eq]; omega⟩)
  -- `S · C_Z` is a chain in `Y ∪ Z = (u', v']`
  have h2 := chain_length_le_lis B (fun x => decide (u' < x ∧ x ≤ v')) (S ++ CZ)
    (List.pairwise_append.2 ⟨hS, hC.sublist List.filter_sublist, fun y hy z hz =>
      ⟨lt_of_lt_of_le (hSb y hy) (hzt z hz),
        lt_of_le_of_lt (hST y (Or.inl hy)).2.2 (mZ z hz).2⟩⟩)
    (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have := hST x (Or.inl hx)
        exact ⟨this.1, by simp only [decide_eq_true_eq]; omega⟩
      · have hc := hCm' x (mZ x hx).1
        have := (mZ x hx).2
        exact ⟨hc.1, by simp only [decide_eq_true_eq]; omega⟩)
  -- lengths
  have hlenC : C.length = CX.length + CY.length + CZ.length := by
    have : C.Perm (CX ++ CY ++ CZ) := by
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append]
      rw [hCX, hCY, hCZ, count_filter_ite, count_filter_ite, count_filter_ite]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    have := this.length_eq
    simp only [List.length_append] at this
    omega
  have hlenST : S.length + T.length = CY.length + D.length := by
    simpa using hperm.length_eq
  simp only [List.length_append] at h1 h2
  change C.length = win B u v' at hClen
  change D.length = win B u' v at hDlen
  change _ ≤ win B u v at h1
  change _ ≤ win B u' v' at h2
  omega

/-- **P7′** P7 in the abstract form used by `Monge.lean`. -/
theorem mongeTri_winZ (B : List ℤ) : MongeTri (winZ B) := by
  intro u u' v v' h₁ h₂ h₃
  simp only [winZ]
  exact_mod_cast win_supermodular B u u' v v' h₁ h₂ h₃

/-! ### P9: composition identity (Lemma 5.1) -/

/-- **P9** (Lemma 5.1). `g_k(v) = max_{lo ≤ u ≤ v} (g_{k-1}(u) + M_k(u,v))`, where
`pre` is the prefix through block `k-1`, `B` is block `k`, and `lo` (the paper's
sentinel `0`) is below every value. -/
theorem composition (pre B : List ℤ) (lo : ℤ) (hlo : ∀ x ∈ pre ++ B, lo < x)
    (v : ℤ) (hv : lo ≤ v) :
    profile (pre ++ B) v = (Finset.Icc lo v).sup (fun u => profile pre u + win B u v) := by
  apply le_antisymm
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis ((pre ++ B).filter (· ≤ v))
    change _ = profile (pre ++ B) v at hlen
    rw [List.filter_append] at hs
    obtain ⟨s1, s2, rfl, hs1, hs2⟩ := List.sublist_append_iff.1 hs
    rw [List.pairwise_append] at hinc
    obtain ⟨hinc1, hinc2, h12⟩ := hinc
    have hs1v : ∀ x ∈ s1, x ≤ v := fun x hx => by
      simpa using List.of_mem_filter (hs1.subset hx)
    have hs2v : ∀ x ∈ s2, x ≤ v := fun x hx => by
      simpa using List.of_mem_filter (hs2.subset hx)
    have hs1p : s1.Sublist pre := hs1.trans List.filter_sublist
    have hs2p : s2.Sublist B := hs2.trans List.filter_sublist
    set u := s1.foldr max lo with hu
    have hle1 : ∀ x ∈ s1, x ≤ u := fun x hx => by
      have := le_foldr_max_int (L := s1) (lo := lo) hx
      exact this
    have hlou : lo ≤ u := lo_le_foldr_max s1 lo
    have huv : u ≤ v := foldr_max_le s1 lo v hv hs1v
    have hu_mem : u = lo ∨ u ∈ s1 := foldr_max_mem_or s1 lo
    have hgt2 : ∀ y ∈ s2, u < y := by
      intro y hy
      rcases hu_mem with h | h
      · rw [h]
        exact hlo y (List.mem_append_right _ (hs2p.subset hy))
      · exact h12 u h y hy
    rw [← hlen, List.length_append]
    have hA : s1.length ≤ profile pre u :=
      le_lis (sublist_filter_of hs1p (fun x hx => by simpa using hle1 x hx)) hinc1
    have hB : s2.length ≤ win B u v :=
      le_lis (sublist_filter_of hs2p (fun x hx => by simpa using ⟨hgt2 x hx, hs2v x hx⟩)) hinc2
    exact le_trans (Nat.add_le_add hA hB)
      (Finset.le_sup (f := fun u => profile pre u + win B u v)
        (Finset.mem_Icc.2 ⟨hlou, huv⟩))
  · apply Finset.sup_le
    intro u hu
    obtain ⟨hlou, huv⟩ := Finset.mem_Icc.1 hu
    obtain ⟨s1, hs1, hinc1, hlen1⟩ := exists_lis (pre.filter (· ≤ u))
    obtain ⟨s2, hs2, hinc2, hlen2⟩ := exists_lis (B.filter (fun x => u < x ∧ x ≤ v))
    have hs1u : ∀ x ∈ s1, x ≤ u := fun x hx => by simpa using List.of_mem_filter (hs1.subset hx)
    have hs2u : ∀ x ∈ s2, u < x ∧ x ≤ v := fun x hx => by
      simpa using List.of_mem_filter (hs2.subset hx)
    change _ = profile pre u at hlen1
    change _ = win B u v at hlen2
    rw [← hlen1, ← hlen2, ← List.length_append]
    apply le_lis
    · rw [List.filter_append]
      exact List.Sublist.append
        (sublist_filter_of (hs1.trans List.filter_sublist)
          (fun x hx => by simpa using (hs1u x hx).trans huv))
        (sublist_filter_of (hs2.trans List.filter_sublist)
          (fun x hx => by simpa using (hs2u x hx).2))
    · rw [List.pairwise_append]
      exact ⟨hinc1, hinc2, fun a ha b hb => lt_of_le_of_lt (hs1u a ha) (hs2u b hb).1⟩

end DynLIS
