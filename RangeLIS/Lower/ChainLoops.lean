import RangeLIS.Lower.ChainSearch

/-!
# HKNS15's chain: the loops over block columns and block rows (Lemma 2.11)

Proof file for `Chain.lean`. `colLoop` finds exactly the candidates that are a witness in
some block column (found rows are removed for the later columns, so the amortised cost is
`D·L·|S|` for the witnesses in all, plus `D` and `kb·(k1+1)` per column); `rowLoop` collects
the global rows over the block rows.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- The oracle of block `(I, J)` for the vector `v`. -/
abbrev askQ (A : OuMvAlg) (kb n k1 k2 : ℕ) (v : ℕ → Bool) (I J : ℕ) :
    Blocks A → (ℕ → Bool) → (Bool × Blocks A) × ℕ :=
  fun b u => chainAsk A kb n k1 k2 b I J u (blockV n k2 v J)

variable (A : OuMvAlg) (kb n k1 k2 : ℕ) (v : ℕ → Bool)

theorem colLoop_cons (I J : ℕ) (Js S : List ℕ) (bs : Blocks A) :
    colLoop A kb n k1 k2 v I (J :: Js) S bs =
      (((listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.1 ++
          (colLoop A kb n k1 k2 v I Js
            (S.filter (fun x => !(listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.1.contains x))
            (listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.2).1.1,
        (colLoop A kb n k1 k2 v I Js
            (S.filter (fun x => !(listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.1.contains x))
            (listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.2).1.2),
        kb * (k1 + 1) + (listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).2 +
          (colLoop A kb n k1 k2 v I Js
            (S.filter (fun x => !(listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.1.contains x))
            (listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S).1.2).2) := rfl

theorem colLoop_P (P : Blocks A → Prop) (I : ℕ) :
    ∀ (Js : List ℕ), (∀ J ∈ Js, Pres (askQ A kb n k1 k2 v I J) P) →
      ∀ S bs, P bs → P (colLoop A kb n k1 k2 v I Js S bs).1.2
  | [], _, S, bs, h => h
  | J :: Js, hq, S, bs, h => by
    rw [colLoop_cons]
    exact colLoop_P P I Js (fun J' h' => hq J' (List.mem_cons_of_mem _ h')) _ _
      (listW_P _ P (hq J List.mem_cons_self) _ _ _ h)

/-- `colLoop` finds exactly the candidates that are a witness in some block column. -/
theorem colLoop_correct (P : Blocks A → Prop) (I : ℕ) (w : ℕ → ℕ → Bool) :
    ∀ (Js : List ℕ), (∀ J ∈ Js, Pres (askQ A kb n k1 k2 v I J) P) →
      (∀ J ∈ Js, Truth (askQ A kb n k1 k2 v I J) P (w J)) →
      ∀ S bs, P bs → ∀ r, r ∈ (colLoop A kb n k1 k2 v I Js S bs).1.1 ↔
        r ∈ S ∧ ∃ J ∈ Js, w J r = true
  | [], _, _, S, bs, h, r => by simp [colLoop]
  | J :: Js, hq, hT, S, bs, h, r => by
    rw [colLoop_cons]
    have hF := listW_correct _ P (w J) (hq J List.mem_cons_self) (hT J List.mem_cons_self)
      (S.length + 1) bs S h le_rfl
    have hP1 := listW_P _ P (hq J List.mem_cons_self) (S.length + 1) bs S h
    generalize listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S = R at hF hP1
    rw [List.mem_append, hF, colLoop_correct P I w Js (fun J' h' => hq J' (List.mem_cons_of_mem _ h'))
      (fun J' h' => hT J' (List.mem_cons_of_mem _ h')) _ _ hP1, List.mem_filter]
    have hc : (!R.1.1.contains r) = true ↔ ¬ (r ∈ S ∧ w J r = true) := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, hF]
    rw [hc]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- Amortised cost of `colLoop` with candidates of length `≤ L`. -/
theorem colLoop_cost (P : Blocks A → Prop) (Ψ : Blocks A → ℝ) (N D : ℝ) (L I : ℕ)
    (hD : 0 ≤ D) (hN : 0 ≤ N) :
    ∀ (Js : List ℕ), (∀ J ∈ Js, Amort (askQ A kb n k1 k2 v I J) P Ψ N D) →
      ∀ S bs, P bs → S.length ≤ L →
        N * ((colLoop A kb n k1 k2 v I Js S bs).2 : ℝ) + Ψ (colLoop A kb n k1 k2 v I Js S bs).1.2 ≤
          Ψ bs + (N * (kb * (k1 + 1)) + D) * Js.length + D * L * S.length
  | [], _, S, bs, _, _ => by
    simp [colLoop]; exact mul_nonneg (mul_nonneg hD (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  | J :: Js, hA, S, bs, h, hL => by
    rw [colLoop_cons]
    have hA0 := hA J List.mem_cons_self
    have hq : Pres (askQ A kb n k1 k2 v I J) P := fun st u h => (hA0 st u h).1
    have hc := listW_cost _ P Ψ N D L hA0 hD (S.length + 1) bs S h hL
    have hP1 := listW_P _ P hq (S.length + 1) bs S h
    have hlen := listW_len (askQ A kb n k1 k2 v I J) (S.length + 1) bs S
    generalize listW (askQ A kb n k1 k2 v I J) (S.length + 1) bs S = R at hc hP1 hlen
    have ih := colLoop_cost P Ψ N D L I hD hN Js (fun J' h' => hA J' (List.mem_cons_of_mem _ h'))
      (S.filter (fun x => !R.1.1.contains x)) R.1.2 hP1 ((List.length_filter_le _ _).trans hL)
    generalize colLoop A kb n k1 k2 v I Js (S.filter (fun x => !R.1.1.contains x)) R.1.2 = t at ih
    have hlen' : (R.1.1.length : ℝ) + ((S.filter (fun x => !R.1.1.contains x)).length : ℝ) ≤
        S.length := by exact_mod_cast hlen
    have hDL : 0 ≤ D * L := mul_nonneg hD (Nat.cast_nonneg _)
    simp only [List.length_cons]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hlen' hDL]

theorem rowLoop_cons (Js : List ℕ) (I : ℕ) (Is : List ℕ) (bs : Blocks A) :
    rowLoop A kb n k1 k2 v Js (I :: Is) bs =
      (((colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs).1.1.map (fun x => I * k1 + x) ++
          (rowLoop A kb n k1 k2 v Js Is (colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs).1.2).1.1,
        (rowLoop A kb n k1 k2 v Js Is (colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs).1.2).1.2),
        kb * (k1 + 1) + (colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs).2 +
          (rowLoop A kb n k1 k2 v Js Is (colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs).1.2).2) :=
  rfl

theorem rowLoop_P (P : Blocks A → Prop) (Js : List ℕ) :
    ∀ (Is : List ℕ), (∀ I ∈ Is, ∀ J ∈ Js, Pres (askQ A kb n k1 k2 v I J) P) →
      ∀ bs, P bs → P (rowLoop A kb n k1 k2 v Js Is bs).1.2
  | [], _, bs, h => h
  | I :: Is, hq, bs, h => by
    rw [rowLoop_cons]
    exact rowLoop_P P Js Is (fun I' h' => hq I' (List.mem_cons_of_mem _ h')) _
      (colLoop_P A kb n k1 k2 v P I Js (hq I List.mem_cons_self) _ _ h)

/-- `rowLoop` finds the global rows `I·k1 + r` of the candidates that are a witness in some
block column. -/
theorem rowLoop_correct (P : Blocks A → Prop) (Js : List ℕ) (w : ℕ → ℕ → ℕ → Bool) :
    ∀ (Is : List ℕ), (∀ I ∈ Is, ∀ J ∈ Js, Pres (askQ A kb n k1 k2 v I J) P) →
      (∀ I ∈ Is, ∀ J ∈ Js, Truth (askQ A kb n k1 k2 v I J) P (w I J)) →
      ∀ bs, P bs → ∀ x, x ∈ (rowLoop A kb n k1 k2 v Js Is bs).1.1 ↔
        ∃ I ∈ Is, ∃ r, x = I * k1 + r ∧ r ∈ candRows n k1 I ∧ ∃ J ∈ Js, w I J r = true
  | [], _, _, bs, h, x => by simp [rowLoop]
  | I :: Is, hq, hT, bs, h, x => by
    rw [rowLoop_cons]
    have hC := colLoop_correct A kb n k1 k2 v P I (w I) Js (hq I List.mem_cons_self)
      (hT I List.mem_cons_self) (candRows n k1 I) bs h
    have hP1 := colLoop_P A kb n k1 k2 v P I Js (hq I List.mem_cons_self) (candRows n k1 I) bs h
    generalize colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs = R at hC hP1
    rw [List.mem_append, rowLoop_correct P Js w Is (fun I' h' => hq I' (List.mem_cons_of_mem _ h'))
      (fun I' h' => hT I' (List.mem_cons_of_mem _ h')) _ hP1, List.mem_map]
    simp only [List.mem_cons, exists_eq_or_imp, hC]
    constructor
    · rintro (⟨r, ⟨h1, h2⟩, rfl⟩ | h)
      · exact Or.inl ⟨r, rfl, h1, h2⟩
      · exact Or.inr h
    · rintro (⟨r, rfl, h1, h2⟩ | h)
      · exact Or.inl ⟨r, ⟨h1, h2⟩, rfl⟩
      · exact Or.inr h

theorem candRows_length (I : ℕ) : (candRows n k1 I).length ≤ k1 :=
  (List.length_filter_le _ _).trans (by simp)

/-- Amortised cost of `rowLoop`. -/
theorem rowLoop_cost (P : Blocks A → Prop) (Ψ : Blocks A → ℝ) (N D : ℝ) (Js : List ℕ)
    (hD : 0 ≤ D) (hN : 0 ≤ N) :
    ∀ (Is : List ℕ), (∀ I ∈ Is, ∀ J ∈ Js, Amort (askQ A kb n k1 k2 v I J) P Ψ N D) →
      ∀ bs, P bs →
        N * ((rowLoop A kb n k1 k2 v Js Is bs).2 : ℝ) + Ψ (rowLoop A kb n k1 k2 v Js Is bs).1.2 ≤
          Ψ bs + Is.length * (N * (kb * (k1 + 1)) + (N * (kb * (k1 + 1)) + D) * Js.length +
            D * k1 * k1)
  | [], _, bs, _ => by simp [rowLoop]
  | I :: Is, hA, bs, h => by
    rw [rowLoop_cons]
    have hc := colLoop_cost A kb n k1 k2 v P Ψ N D k1 I hD hN Js (hA I List.mem_cons_self)
      (candRows n k1 I) bs h (candRows_length n k1 I)
    have hP1 := colLoop_P A kb n k1 k2 v P I Js
      (fun J hJ st u hs => (hA I List.mem_cons_self J hJ st u hs).1) (candRows n k1 I) bs h
    generalize colLoop A kb n k1 k2 v I Js (candRows n k1 I) bs = R at hc hP1
    have ih := rowLoop_cost P Ψ N D Js hD hN Is (fun I' h' => hA I' (List.mem_cons_of_mem _ h'))
      R.1.2 hP1
    generalize rowLoop A kb n k1 k2 v Js Is R.1.2 = t at ih
    have hcl : ((candRows n k1 I).length : ℝ) ≤ k1 := by exact_mod_cast candRows_length n k1 I
    have hDk : 0 ≤ D * k1 := mul_nonneg hD (Nat.cast_nonneg _)
    simp only [List.length_cons]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hcl hDk]

end RangeLIS.Lower.Infer
