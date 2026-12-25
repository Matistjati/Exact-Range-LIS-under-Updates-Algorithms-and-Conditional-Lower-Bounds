import RangeLIS.SharedCapGrid

/-!
# The two-pointer pass: correctness on any window matrix, and its count

Added 2026-11-18 (agent "sharedcap"), NEEDS REVIEW. Definitions: `SharedCapDefs.lean`.

* **`tpPass_correct`**: for any `H` with `KWin N H` on the grid `0..N` and two views over
  increasing labels in `1..N` (every other grid column adds nothing; the row view carries
  `kPhi H N`, `none ↦ N + 1`; the col view is its transpose), the pass returns, for every row,
  its label and `min (kPhi H N s) (kSat H N τ s)`, for every `τ` (also `0`).
* `tpPass_capped`: the same list is `kPhi` of the τ-capped matrix (`kPhi_cap_eq_min`).
* **`tpPass_cost`**: at most `4|R| + |K| + 2` steps, unconditionally (every `τ`, any lists).
  On SO's views (`|K| = |R| = m`) this is `5m + 2`.
* `tpAdv_cost`, `tpRows_cost`: the right pointer only moves forward and never past `m`.
-/

namespace RangeLIS

namespace SH

variable {N : ℕ} {H : ℕ → ℕ → ℕ} {R K : View}

/-- The right pointer sweeps to the first saturating label column, or to the end. -/
theorem VOK.adv (hv : VOK N H R K) (τ : ℕ) {i : ℕ} (_hi : i < R.length) :
    ∀ fuel j live, i + 1 ≤ j → j ≤ R.length → R.length ≤ j + fuel →
      live = H (lab R i) (lab R (j - 1)) →
      (∀ k, i ≤ k → k < j - 1 → H (lab R i) (lab R k) < τ) →
      ∀ q, tpAdv τ (lab R i) R.length K.toArray fuel j live = q →
      j ≤ q.1 ∧ q.1 ≤ R.length ∧ q.2.1 = H (lab R i) (lab R (q.1 - 1)) ∧
      (∀ k, i ≤ k → k < q.1 - 1 → H (lab R i) (lab R k) < τ) ∧
      (τ ≤ q.2.1 ∨ q.1 = R.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j live h1 h2 h3 hl hb q hq
    rw [tpAdv] at hq; subst hq
    exact ⟨le_rfl, h2, hl, hb, Or.inr (by omega)⟩
  | succ fuel ih =>
    intro j live h1 h2 h3 hl hb q hq
    rw [tpAdv] at hq
    by_cases hc : live < τ ∧ j < R.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hq
      dsimp only at hq
      have hinc := hv.colInc (i := i) (k := j - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hinc
      have hl' : (if oAfter (lab R i) (K.toArray.getD j (0, none)).2 = true then live
          else live + 1) = H (lab R i) (lab R (j + 1 - 1)) := by
        rw [toArray_getD, hv.ownerAt hc.2 (lab R i), Nat.add_sub_cancel, hinc, hl]
        by_cases hx : lab R i < kLam H (lab R j) <;> simp [hx]
      generalize hq' : tpAdv τ (lab R i) R.length K.toArray fuel (j + 1)
        (if oAfter (lab R i) (K.toArray.getD j (0, none)).2 = true then live else live + 1)
        = q' at hq
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (j + 1) _ (by omega) (by omega) (by omega) hl'
        (fun k hk1 hk2 => by
          rcases Nat.lt_or_ge k (j - 1) with h | h
          · exact hb k hk1 h
          · rw [show k = j - 1 by omega, ← hl]; exact hc.1) q' hq'
      subst hq
      dsimp only
      exact ⟨by omega, a2, a3, a4, a5⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hq
      subst hq
      dsimp only
      refine ⟨le_rfl, h2, hl, hb, ?_⟩
      by_cases h : live < τ
      · exact Or.inr (by have := fun h' => hc ⟨h, h'⟩; omega)
      · exact Or.inl (by omega)

/-- The row loop returns the capped deaths of rows `i ..` given the pointer invariant. -/
theorem VOK.rows (hv : VOK N H R K) (τ : ℕ) :
    ∀ fuel i j live, i ≤ R.length → R.length ≤ i + fuel →
      (i < R.length → i ≤ j ∧ j ≤ R.length ∧
        live = H (lab R i) (lab R (max j (i + 1) - 1)) ∧
        ∀ k, i ≤ k → k < max j (i + 1) - 1 → H (lab R i) (lab R k) < τ) →
      (tpRows τ N R.length R.toArray K.toArray fuel i j live).1 =
        (List.range' i (R.length - i)).map
          (fun t => (lab R t, min (kPhi H N (lab R t)) (kSat H N τ (lab R t)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j live hi hf _
    have : R.length - i = 0 := by omega
    rw [this]; simp [tpRows]
  | succ fuel ih =>
    intro i j live hi hf hinv
    by_cases hm : R.length ≤ i
    · have : R.length - i = 0 := by omega
      rw [this]; simp [tpRows, hm]
    · have him : i < R.length := by omega
      obtain ⟨hij, hjm, hlive, hbelow⟩ := hinv him
      rw [tpRows, ite_eq_right_of_eq_false _ _ (eq_false hm)]
      simp only [toArray_getD]
      have hlab : (R.getD i (0, none)).1 = lab R i := rfl
      have hphi := hv.phi him
      rw [hlab]
      generalize hq : tpAdv τ (lab R i) R.length K.toArray (R.length - max j (i + 1))
        (max j (i + 1)) live = q
      obtain ⟨a1, a2, a3, a4, a5⟩ := hv.adv τ him _ _ live (by omega) (by omega) (by omega)
        hlive hbelow q hq
      have hlq : (R.getD (q.1 - 1) (0, none)).1 = lab R (q.1 - 1) := rfl
      rw [hlq, hphi]
      have hr : List.range' i (R.length - i) = i :: List.range' (i + 1) (R.length - (i + 1)) := by
        rw [show R.length - i = (R.length - (i + 1)) + 1 by omega, List.range'_succ]
      rw [hr, List.map_cons]
      congr 1
      · -- the head: the threshold is the saturation threshold
        congr 2
        split_ifs with h
        · exact (hv.sat_hit (k := q.1 - 1) (by omega) (by omega) (by rw [← a3]; exact h)
            a4).symm
        · have hqm : q.1 = R.length := by omega
          refine (hv.sat_none him fun t ht1 ht2 => ?_).symm
          rcases Nat.lt_or_ge t (q.1 - 1) with h' | h'
          · exact a4 t ht1 h'
          · rw [show t = q.1 - 1 by omega, ← a3]; omega
      · -- the tail: the invariant for row `i + 1`
        apply ih (i + 1) q.1 _ (by omega) (by omega)
        intro hi1
        have hphi1 := hv.phi hi1
        rw [hphi1]
        refine ⟨by omega, a2, ?_, ?_⟩
        · by_cases hlt : i + 1 < q.1
          · have hmx : max q.1 (i + 1 + 1) - 1 = q.1 - 1 := by omega
            rw [hmx]
            have hd := hv.rowDec (i := i) (k := q.1 - 1) (by omega) (by omega)
            split_ifs at hd ⊢ with h1 h2 h2 <;> omega
          · have hq1 : q.1 = i + 1 := by omega
            have hmx : max q.1 (i + 1 + 1) - 1 = i + 1 := by omega
            rw [hmx]
            have e0 : q.2.1 = 0 := by
              rw [a3, hq1, Nat.add_sub_cancel, hv.kw.diag _ (hv.lab_bd him).2]
            rw [hv.kw.diag _ (hv.lab_bd hi1).2]
            split_ifs with h1 <;> omega
        · intro k hk1 hk2
          have hk3 : k < q.1 - 1 := by omega
          exact lt_of_le_of_lt (hv.rowMono (i := i) (by omega) (by omega)) (a4 k (by omega) hk3)

/-- The pass from the start returns the capped deaths of every row (index form). -/
theorem VOK.pass (hv : VOK N H R K) (τ : ℕ) :
    (tpPass τ N R K).1 = R.map (fun e => (e.1, min (kPhi H N e.1) (kSat H N τ e.1))) := by
  unfold tpPass
  simp only [List.size_toArray]
  rw [hv.rows τ R.length 0 0 0 (by omega) (by omega) (fun h => ⟨le_rfl, Nat.zero_le _, ?_,
    fun k hk1 hk2 => by omega⟩)]
  · apply List.ext_getElem
    · simp
    · intro t h1 h2
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
      rw [lab_eq R (by simpa using h2)]
  · simp only [Nat.zero_add, Nat.zero_le, max_eq_right, Nat.sub_self]
    rw [hv.kw.diag _ (hv.lab_bd h).2]

end SH

/-- **The two-pointer pass is exact.** On any window matrix `H` (`KWin N H`), from SO's two
views of its uncapped kernel over increasing labels in `1..N` (grid columns that are not
labels add nothing), the pass returns `min(φ(s), first saturation of (s, ·])` for every row `s`,
for every cap `τ` (also `0`, also `> N`). -/
theorem tpPass_correct {N : ℕ} {H : ℕ → ℕ → ℕ} (hH : KWin N H) (τ : ℕ) {R K : View}
    (hinc : (R.map Prod.fst).Pairwise (· < ·)) (hKl : K.map Prod.fst = R.map Prod.fst)
    (hlab : ∀ e ∈ R, 1 ≤ e.1 ∧ e.1 ≤ N)
    (habs : ∀ b, 1 ≤ b → b ≤ N → b ∉ R.map Prod.fst → ∀ a, a < b → H a b = H a (b - 1))
    (hrow : ∀ e ∈ R, e.2.getD (N + 1) = kPhi H N e.1) (hT : Transp R K) :
    (tpPass τ N R K).1 = R.map (fun e => (e.1, min (kPhi H N e.1) (kSat H N τ e.1))) :=
  SH.VOK.pass ⟨hH, hinc, hKl, hlab, habs, hrow, hT⟩ τ

/-- The same output as the deaths of the τ-capped matrix. -/
theorem tpPass_capped {N : ℕ} {H : ℕ → ℕ → ℕ} (hH : KWin N H) (τ : ℕ) {R K : View}
    (hinc : (R.map Prod.fst).Pairwise (· < ·)) (hKl : K.map Prod.fst = R.map Prod.fst)
    (hlab : ∀ e ∈ R, 1 ≤ e.1 ∧ e.1 ≤ N)
    (habs : ∀ b, 1 ≤ b → b ≤ N → b ∉ R.map Prod.fst → ∀ a, a < b → H a b = H a (b - 1))
    (hrow : ∀ e ∈ R, e.2.getD (N + 1) = kPhi H N e.1) (hT : Transp R K) :
    (tpPass τ N R K).1 = R.map (fun e => (e.1, kPhi (fun a b => min (H a b) τ) N e.1)) := by
  rw [tpPass_correct hH τ hinc hKl hlab habs hrow hT]
  exact List.map_congr_left fun e _ => by rw [kPhi_cap_eq_min]

/-! ### The count -/

theorem tpAdv_cost (τ s m : ℕ) (KA : Array (ℕ × Option ℕ)) :
    ∀ fuel j live, j ≤ (tpAdv τ s m KA fuel j live).1 ∧
      (tpAdv τ s m KA fuel j live).1 ≤ max j m ∧
      (tpAdv τ s m KA fuel j live).2.2 + j ≤ (tpAdv τ s m KA fuel j live).1 + 1 := by
  intro fuel
  induction fuel with
  | zero => intro j live; simp [tpAdv]; omega
  | succ fuel ih =>
    intro j live
    rw [tpAdv]
    by_cases hc : live < τ ∧ j < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      dsimp only
      have := ih (j + 1) (if oAfter s (KA.getD j (0, none)).2 = true then live else live + 1)
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; simp; omega

theorem tpRows_cost (τ n m : ℕ) (RA KA : Array (ℕ × Option ℕ)) :
    ∀ fuel i j live, j ≤ m →
      (tpRows τ n m RA KA fuel i j live).2 + j ≤ 2 * (m - i) + m + 1 := by
  intro fuel
  induction fuel with
  | zero => intro i j live hj; simp [tpRows]; omega
  | succ fuel ih =>
    intro i j live hj
    rw [tpRows]
    by_cases hm : m ≤ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]; simp; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      dsimp only
      generalize hq : tpAdv τ (RA.getD i (0, none)).1 m KA (m - max j (i + 1)) (max j (i + 1))
        live = q
      have hc := tpAdv_cost τ (RA.getD i (0, none)).1 m KA (m - max j (i + 1))
        (max j (i + 1)) live
      rw [hq] at hc
      obtain ⟨c1, c2, c3⟩ := hc
      have hqm : q.1 ≤ m := by omega
      have := ih (i + 1) q.1 (if i + 1 < q.1 ∧ (RA.getD (q.1 - 1) (0, none)).1 <
        (RA.getD (i + 1) (0, none)).2.getD (n + 1) then q.2.1 - 1 else q.2.1) hqm
      omega

/-- **The count of the pass:** `≤ 4|R| + |K| + 2` steps for every `τ`, `n` and lists. -/
theorem tpPass_cost (τ n : ℕ) (R K : View) :
    (tpPass τ n R K).2 ≤ 4 * R.length + K.length + 2 := by
  unfold tpPass
  have := tpRows_cost τ n R.toArray.size R.toArray K.toArray R.toArray.size 0 0 0 (Nat.zero_le _)
  simp only [List.size_toArray] at this ⊢
  omega

end RangeLIS
