import RangeLIS.Monge
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

/-!
# Q1: the capped profile fold, identity (1) of `RESULT.md` §1

`P` is the already processed part of the range, `D` the next piece, every position of `P`
before every position of `D`. The capped profile of `P` is represented by its step keys
`t 1 < … < t p` (`hrep`: it is their counting function), with `t 0 = ⊥ = -∞`.

Glue (Q0b): the range LIS is the LIS of the values of `pts`, `pts` splits at a cut, and
the profile at a key above every point is the whole LIS.
-/

namespace RangeLIS

/-! ### Helpers for Q1 -/

theorem foldr_max_bot_le_iff {α : Type*} [LinearOrder α] [OrderBot α] (L : List α) (c : α) :
    L.foldr max ⊥ ≤ c ↔ ∀ x ∈ L, x ≤ c := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem foldr_max_bot_lt_iff {α : Type*} [LinearOrder α] [OrderBot α] (L : List α) (c : α) :
    L.foldr max ⊥ < c ↔ ⊥ < c ∧ ∀ x ∈ L, x < c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, max_lt_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- With strictly increasing step keys, `t j ≤ m` iff the counting function at `m` is `≥ j`. -/
theorem step_le_iff {α : Type*} [LinearOrder α] (t : ℕ → α) (p : ℕ)
    (hmono : ∀ i j, 1 ≤ i → i < j → j ≤ p → t i < t j) (m : α) (j : ℕ) (hj1 : 1 ≤ j)
    (hjp : j ≤ p) : t j ≤ m ↔ j ≤ ((Finset.Icc 1 p).filter (fun i => t i ≤ m)).card := by
  constructor
  · intro h
    have hsub : Finset.Icc 1 j ⊆ (Finset.Icc 1 p).filter (fun i => t i ≤ m) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      rcases Nat.lt_or_ge i j with hij | hij
      · exact (hmono i j hi.1 hij hjp).le.trans h
      · rw [show i = j by omega]; exact h
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.Icc 1 p).filter (fun i => t i ≤ m) ⊆ Finset.Icc 1 (j - 1) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      rw [Finset.mem_Icc]
      refine ⟨hi.1.1, ?_⟩
      by_contra hij
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hn ((hmono j i hj1 hji hi.1.2).le.trans hi.2)
      · rw [show i = j by omega] at hi; exact hn hi.2
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega

theorem card_step_le (α : Type*) [LinearOrder α] (t : ℕ → α) (p : ℕ) (m : α) :
    ((Finset.Icc 1 p).filter (fun i => t i ≤ m)).card ≤ p := by
  have := Finset.card_filter_le (Finset.Icc 1 p) (fun i => t i ≤ m)
  rw [Nat.card_Icc] at this
  omega

/-- Two chains glued at a key: keys `≤ m` in `P`, keys in `(m, b]` in `D`. -/
theorem glue_le (P D : List Pt) (hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1))
    (m b : WithBot Key) (hmb : m ≤ b) :
    winD P ⊥ m + winD D m b ≤ winD (P ++ D) ⊥ b := by
  obtain ⟨CP, hsP, hvP, hwP, hlP⟩ := exists_sublist_winD P ⊥ m
  obtain ⟨CD, hsD, hvD, hwD, hlD⟩ := exists_sublist_winD D m b
  have hcross := (List.pairwise_append.1 hPD).2.2
  have h := sublist_le_winD (D := P ++ D) (C := CP ++ CD) (a := ⊥) (b := b) (hsP.append hsD)
    (by
      rw [List.map_append, List.pairwise_append]
      refine ⟨hvP, hvD, ?_⟩
      intro u hu w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      have hk : key x < key y := WithBot.coe_lt_coe.1
        (lt_of_le_of_lt ((inWin_iff _ _ _).1 (hwP x hx)).2 ((inWin_iff _ _ _).1 (hwD y hy)).1)
      exact val_lt_of_key_lt (hcross x (hsP.subset hx) y (hsD.subset hy)) hk)
    (by
      intro x hx
      rw [inWin_iff]
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨WithBot.bot_lt_coe _, ((inWin_iff _ _ _).1 (hwP x hx)).2.trans hmb⟩
      · exact ⟨WithBot.bot_lt_coe _, ((inWin_iff _ _ _).1 (hwD x hx)).2⟩)
  simp only [List.length_append] at h
  omega

/-- Every chain of `P ++ D` splits at the largest key of its `P` part. -/
theorem split_le (P D : List Pt) (b : WithBot Key) :
    ∃ m : WithBot Key, m ≤ b ∧ winD (P ++ D) ⊥ b ≤ winD P ⊥ m + winD D m b := by
  obtain ⟨C, hs, hv, hw, hl⟩ := exists_sublist_winD (P ++ D) ⊥ b
  obtain ⟨CP, CD, rfl, hsP, hsD⟩ := List.sublist_append_iff.1 hs
  set m := (CP.map (fun x => (key x : WithBot Key))).foldr max ⊥ with hm
  have hle : ∀ x ∈ CP, (key x : WithBot Key) ≤ m := fun x hx =>
    (foldr_max_bot_le_iff _ m).1 le_rfl _ (List.mem_map_of_mem hx)
  rw [List.map_append, List.pairwise_append] at hv
  have hlt : ∀ y ∈ CD, m < (key y : WithBot Key) := fun y hy => by
    refine (foldr_max_bot_lt_iff _ _).2 ⟨WithBot.bot_lt_coe _, fun u hu => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exact WithBot.coe_lt_coe.2 ((key_lt_iff x y).2 (Or.inl (hv.2.2 x.2
      (List.mem_map_of_mem hx) y.2 (List.mem_map_of_mem hy))))
  have hmb : m ≤ b := (foldr_max_bot_le_iff _ b).2 fun u hu => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exact ((inWin_iff _ _ _).1 (hw x (List.mem_append_left _ hx))).2
  refine ⟨m, hmb, ?_⟩
  have h1 := sublist_le_winD (a := ⊥) (b := m) hsP hv.1 fun x hx => by
    rw [inWin_iff]; exact ⟨WithBot.bot_lt_coe _, hle x hx⟩
  have h2 := sublist_le_winD (a := m) (b := b) hsD hv.2.1 fun y hy => by
    rw [inWin_iff]
    exact ⟨hlt y hy, ((inWin_iff _ _ _).1 (hw y (List.mem_append_right _ hy))).2⟩
  simp only [List.length_append] at hl
  omega

/-- **Q1** Identity (1): appending `D` to `P`. -/
theorem fold_step (τ : ℕ) (P D : List Pt) (hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1))
    (p : ℕ) (t : ℕ → WithBot Key) (ht0 : t 0 = ⊥)
    (hmono : ∀ i j, 1 ≤ i → i < j → j ≤ p → t i < t j)
    (hrep : ∀ b, capProf τ P b = ((Finset.Icc 1 p).filter (fun j => t j ≤ b)).card)
    (b : WithBot Key) :
    capProf τ (P ++ D) b =
      min τ (((Finset.range (p + 1)).filter (fun j => t j ≤ b)).sup
        (fun j => j + capWin τ D (t j) b)) := by
  -- `t j ≤ m ↔ j ≤ capProf τ P m` on rows `1 … p`
  have hiff : ∀ m j, 1 ≤ j → j ≤ p → (t j ≤ m ↔ j ≤ capProf τ P m) := fun m j h1 h2 => by
    rw [hrep m]; exact step_le_iff t p hmono m j h1 h2
  set S := (Finset.range (p + 1)).filter (fun j => t j ≤ b) with hS
  apply le_antisymm
  · -- a longest chain splits at the largest key `m` of its `P` part
    obtain ⟨m, hmb, hsplit⟩ := split_le P D b
    set j := capProf τ P m with hj
    have hjp : j ≤ p := by rw [hj, hrep m]; exact card_step_le _ t p m
    have htj : t j ≤ m := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, ht0]; exact bot_le
      · exact (hiff m j hpos hjp).2 le_rfl
    have hjS : j ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, htj.trans hmb⟩
    have hsup := Finset.le_sup (f := fun j => j + capWin τ D (t j) b) hjS
    have hmono' := winD_mono D htj (le_refl b)
    simp only [capProf, capWin] at hj hsup ⊢
    omega
  · rcases le_total τ (winD (P ++ D) ⊥ b) with hτ | hτ
    · unfold capProf; omega
    · have : S.sup (fun j => j + capWin τ D (t j) b) ≤ winD (P ++ D) ⊥ b := by
        refine Finset.sup_le fun j hj => ?_
        rw [hS, Finset.mem_filter, Finset.mem_range] at hj
        have hjP : j ≤ winD P ⊥ (t j) := by
          rcases Nat.eq_zero_or_pos j with h0 | hpos
          · omega
          · have := (hiff (t j) j hpos (by omega)).1 le_rfl
            unfold capProf at this; omega
        have := glue_le P D hPD (t j) b hj.2
        unfold capWin; omega
      unfold capProf; omega

/-- **Q0b** The range LIS is the LIS of the values of its points. -/
theorem rangeLis_eq_pts (a : Arr) (l r : ℕ) :
    rangeLis a l r = lis ((pts a l r).map Prod.snd) := by
  rw [rangeLis, vals_seg, pts, List.map_filterMap]
  congr 2
  funext i
  cases get a i <;> rfl

/-- **Q0b** Points of `A[l..r]` split at `m` (`l ≤ m ≤ r`). -/
theorem pts_append (a : Arr) (l m r : ℕ) (h₁ : l ≤ m) (h₂ : m ≤ r) :
    pts a l m ++ pts a (m + 1) r = pts a l r := by
  have e1 : r + 1 - l = (m + 1 - l) + (r + 1 - (m + 1)) := by omega
  have e2 : l + 1 * (m + 1 - l) = m + 1 := by omega
  rw [pts, pts, pts, ← List.filterMap_append, e1, ← List.range'_append, e2]

/-- **Q0b** Positions strictly increase along `pts`. -/
theorem pts_pairwise (a : Arr) (l r : ℕ) : (pts a l r).Pairwise (fun x y => x.1 < y.1) := by
  unfold pts
  rw [List.pairwise_filterMap]
  refine (List.pairwise_lt_range' (s := l) (n := r + 1 - l)).imp ?_
  intro i j hij p hp q hq
  rw [Option.map_eq_some_iff] at hp hq
  obtain ⟨v, -, rfl⟩ := hp
  obtain ⟨w, -, rfl⟩ := hq
  exact hij

/-- **Q0b** The profile above every key is the plain LIS of the piece. -/
theorem winD_bot_of_le (D : List Pt) (b : WithBot Key) (hb : ∀ q ∈ D, (key q : WithBot Key) ≤ b) :
    winD D ⊥ b = lis (D.map Prod.snd) := by
  unfold winD
  rw [List.filter_eq_self.2]
  intro q hq
  simp [inWin, hb q hq, WithBot.bot_lt_coe]

end RangeLIS
