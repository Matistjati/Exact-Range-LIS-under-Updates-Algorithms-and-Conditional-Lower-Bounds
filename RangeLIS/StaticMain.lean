import RangeLIS.StaticKernel
import RangeLIS.StaticSort
import RangeLIS.StaticCost

/-!
# The static range-LIS oracle is correct

Blueprint: `BLUEPRINT_2.md` §K5, §K7. Proof package **E** (uses `kern_inv` of package D as a
statement). The small K0 facts needed here are re-proved locally (`dfc_diag'`,
`posC_le_cntP'`) so that only `kern_inv` is taken from another file.
-/

namespace RangeLIS

/-! ### Local helpers -/

/-- A present cell lies inside the array. -/
theorem lt_length_of_get {a : Arr} {i : ℕ} {v : ℤ} (h : get a i = some v) : i < a.length := by
  by_contra hc
  simp [get, List.getElem?_eq_none (not_lt.1 hc)] at h

/-- A point of `pts` is a present cell. -/
theorem get_of_mem_pts {a : Arr} {l r : ℕ} {p : Pt} (h : p ∈ pts a l r) : get a p.1 = some p.2 := by
  unfold pts at h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 h
  cases hg : get a i with
  | none => rw [hg] at hi; simp at hi
  | some v =>
    rw [hg] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    subst hi; exact hg

/-- `lis` is at most the length. -/
theorem lis_le_length (L : List ℤ) : lis L ≤ L.length := by
  obtain ⟨s, hs, _, hlen⟩ := exists_lis L
  exact hlen ▸ hs.length_le

/-- K0 (local copy of `posC_le_cntP`). -/
theorem posC_le_cntP' (τ : ℕ) (D : List Pt) (a b : ℕ) : posC τ D a b ≤ cntP D a b := by
  unfold posC cntP
  exact le_trans (min_le_left _ _)
    (le_trans (lis_le_length _) (by rw [List.length_map]))

/-- K0 (local copy of `dfc_diag`). -/
theorem dfc_diag' (τ : ℕ) (D : List Pt) {a b : ℕ} (h : b ≤ a) : dfc τ D a b = 0 := by
  unfold dfc cntP
  have : D.filter (inPos a b) = [] := by
    apply List.filter_eq_nil_iff.2
    intro p _; simp only [inPos, decide_eq_true_eq]; omega
  rw [this]; simp

/-- Split a count: `p = q ∨ r` with `q`, `r` exclusive. -/
theorem len_filter_split {α : Type} (L : List α) (p q r : α → Bool)
    (h : ∀ e ∈ L, p e = (q e || r e)) (hd : ∀ e ∈ L, ¬ (q e = true ∧ r e = true)) :
    (L.filter p).length = (L.filter q).length + (L.filter r).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      (fun e he => hd e (List.mem_cons_of_mem _ he))
    have hx := h x List.mem_cons_self
    have hdx := hd x List.mem_cons_self
    simp only [List.filter_cons]
    cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

/-- A count is monotone in its predicate. -/
theorem len_filter_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ e ∈ L, p e = true → q e = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left h

/-- A count whose predicate reads only the label. -/
theorem len_filter_fst {β : Type} (R : List (ℕ × β)) (q : ℕ → Bool) :
    (R.filter (fun e => q e.1)).length = ((R.map Prod.fst).filter q).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
  rfl

/-! ### K7a -/

/-- K7a. The root: `sKernel a` is the kernel of all present points of `a`. -/
theorem sKernel_inv (a : Arr) :
    NodeInv a.length (pts a 0 (a.length - 1)) (sKernel a).1 := by
  set P := pts a 0 (a.length - 1) with hPdef
  set S := msort keyLe (sPts a).1.length (sPts a).1
  have hPs : (sPts a).1 = P := sPts_eq a
  have hperm : P.Perm S.1 := by rw [← hPs]; exact (msort_perm _ _ _).symm
  have hPpw : P.Pairwise (fun x y => x.1 < y.1) := pts_pairwise _ _ _
  have hSle : S.1.Pairwise (fun p q => key p ≤ key q) :=
    msort_keyLe_pairwise _ _ le_rfl
  have hnd : S.1.Nodup :=
    hperm.nodup_iff.1 (hPpw.imp (fun h => (ne_of_lt h) ∘ congrArg Prod.fst))
  have hS : S.1.Pairwise (fun p q => key p < key q) :=
    (hSle.and hnd).imp (fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (fun e => h2 (key_inj e)))
  have hlt : ∀ p ∈ P, p.1 < a.length := fun p hp =>
    lt_length_of_get (get_of_mem_pts hp)
  have hd : ∀ p ∈ P, p.1 + 1 < 2 ^ (Nat.log 2 a.length + 1) := fun p hp =>
    lt_of_le_of_lt (hlt p hp) (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hτ : P.length ≤ a.length := by
    have hnd' : (P.map Prod.fst).Nodup := (List.pairwise_map.2 hPpw).imp (ne_of_lt)
    have hsub : (P.map Prod.fst).toFinset ⊆ Finset.range a.length := by
      intro i hi
      simp only [List.mem_toFinset, List.mem_map] at hi
      obtain ⟨p, hp, rfl⟩ := hi
      exact Finset.mem_range.2 (hlt p hp)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd', List.length_map, Finset.card_range] at this
    exact this
  have := kern_inv (S.1.map (fun p => p.1 + 1)).length (Nat.log 2 a.length + 1) a.length S.1 P
    hS hPpw hperm hd hτ (by rw [List.length_map])
  exact this

/-! ### K5 -/

/-- K5 (`query_formula`). With the kernel of the whole array in hand, the range LIS is a
difference of two dominance counts over the rows with `+∞ = n + 1`. -/
theorem query_formula (a : Arr) {RK : View × View}
    (h : NodeInv a.length (pts a 0 (a.length - 1)) RK) (l r : ℕ) :
    let V := RK.1.map (fun e => (e.1, e.2.getD (a.length + 1)))
    let t := min (r + 1) a.length
    (V.filter (fun p => decide (l < p.1) && decide (t < p.2))).length -
      (V.filter (fun p => decide (t < p.1) && decide (t < p.2))).length = rangeLis a l r := by
  intro V t
  set n := a.length with hn
  set P := pts a 0 (n - 1) with hPdef
  set R := RK.1
  -- rewrite the counts over `V` as counts over `R`
  have hV : ∀ (f : ℕ × ℕ → Bool),
      (V.filter f).length = (R.filter (fun e => f (e.1, e.2.getD (n + 1)))).length := by
    intro f
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
    rfl
  rw [hV, hV]
  simp only
  -- labels of `R` are positions plus one
  have hrows : R.map Prod.fst = P.map (fun p => p.1 + 1) := h.rows
  have hlab : ∀ e ∈ R, 1 ≤ e.1 := by
    intro e he
    have : e.1 ∈ P.map (fun p => p.1 + 1) := hrows ▸ List.mem_map_of_mem he
    obtain ⟨p, _, hp⟩ := List.mem_map.1 this
    omega
  -- (ii): a point lies on or above the diagonal
  have hdiag : ∀ s φ, (s, some φ) ∈ R → s ≤ φ := by
    intro s φ hm
    by_contra hc
    have h1 := hlab _ hm
    have hpos : 0 < rsum R s (φ + 1) := by
      unfold rsum
      apply List.length_pos_of_mem (a := (s, some φ))
      rw [List.mem_filter]
      exact ⟨hm, by simp [oLt]⟩
    have h2 := h.rsum_eq (s - 1) φ
    rw [show s - 1 + 1 = s by omega, dfc_diag' _ _ (by omega)] at h2
    change rsum R s (φ + 1) = 0 at h2
    omega
  by_cases htl : t ≤ l
  · -- the range is empty or starts beyond the array
    have hle := len_filter_mono R
      (fun e => decide (l < e.1) && decide (t < e.2.getD (n + 1)))
      (fun e => decide (t < e.1) && decide (t < e.2.getD (n + 1)))
      (by intro e _ he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢; omega)
    rw [Nat.sub_eq_zero_of_le hle]
    rcases Nat.lt_or_ge r l with hrl | hrl
    · exact (rangeLis_empty a hrl).symm
    · have htn : t = n := by omega
      unfold rangeLis seg
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      rfl
  · replace htl : l < t := Nat.lt_of_not_le htl
    have ht1 : 1 ≤ t := by omega
    have htn : t ≤ n := min_le_right _ _
    -- x = #{l < s ≤ t, t < v} + y
    have hx := len_filter_split R
      (fun e => decide (l < e.1) && decide (t < e.2.getD (n + 1)))
      (fun e => (decide (l < e.1) && decide (e.1 ≤ t)) && decide (t < e.2.getD (n + 1)))
      (fun e => decide (t < e.1) && decide (t < e.2.getD (n + 1)))
      (by
        intro e _
        by_cases h1 : l < e.1 <;> by_cases h2 : e.1 ≤ t <;>
          by_cases h3 : t < e.2.getD (n + 1) <;> simp [h1, h2, h3] <;> omega)
      (by intro e _; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
    rw [hx, Nat.add_sub_cancel]
    -- #{l < s ≤ t} = #{l < s ≤ t, t < v} + #{l < s ≤ t, v ≤ t}
    have hsplit2 := len_filter_split R
      (fun e => decide (l < e.1) && decide (e.1 ≤ t))
      (fun e => (decide (l < e.1) && decide (e.1 ≤ t)) && decide (t < e.2.getD (n + 1)))
      (fun e => decide (l + 1 ≤ e.1) && oLt e.2 (t + 1))
      (by
        intro e he
        rcases e with ⟨s, _ | φ⟩
        · simp only [Option.getD_none, oLt]
          by_cases h1 : l < s <;> by_cases h2 : s ≤ t <;> simp [h1, h2]; omega
        · have hsφ := hdiag s φ he
          simp only [Option.getD_some, oLt]
          by_cases h1 : l < s <;> by_cases h2 : s ≤ t <;> by_cases h3 : t < φ <;>
            simp [h1, h2, h3] <;> omega)
      (by
        intro e _
        rcases e with ⟨s, _ | φ⟩
        · simp [oLt]
        · simp only [Option.getD_some, oLt, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hrs : (R.filter (fun e => decide (l + 1 ≤ e.1) && oLt e.2 (t + 1))).length =
        dfc n P l t := by
      have := h.rsum_eq l t
      rw [← this]; rfl
    have hcnt : (R.filter (fun e => decide (l < e.1) && decide (e.1 ≤ t))).length =
        cntP P l t := by
      rw [len_filter_fst R (fun s => decide (l < s) && decide (s ≤ t)), hrows]
      unfold cntP
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
      apply List.countP_congr
      intro p _
      simp only [Function.comp, inPos, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hmain : (R.filter (fun e => (decide (l < e.1) && decide (e.1 ≤ t)) &&
        decide (t < e.2.getD (n + 1)))).length = posC n P l t := by
      have h3 := posC_le_cntP' n P l t
      unfold dfc at hrs
      omega
    rw [hmain]
    have hroot := posC_root n a (l := l) (r := t - 1) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at hroot
    rw [hroot]
    have heq : rangeLis a l (t - 1) = rangeLis a l r := by
      unfold rangeLis seg
      rw [show t - 1 + 1 = t by omega]
      congr 3
      rw [List.take_eq_take_min (i := r + 1)]
    rw [heq]
    apply min_eq_left
    unfold rangeLis seg vals
    refine le_trans (lis_le_length _) ?_
    refine le_trans (List.length_filterMap_le _ _) ?_
    simp only [List.length_drop, List.length_take]
    omega

/-! ### K7 -/

/-- **`static_query_correct`.** For every array (duplicates, absent cells) and every `l`, `r`
(also `r < l`, where both sides are 0, and `r ≥ n`, where the range is cut at the end of the
array): the query on the built index returns the range LIS of the specification. -/
theorem static_query_correct (a : Arr) (l r : ℕ) :
    (sQuery (sBuild a).1 l r).1 = rangeLis a l r := by
  have hinv := sKernel_inv a
  set V := (sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1))) with hVdef
  have hrowsV : (V.map Prod.fst).Pairwise (· < ·) := by
    rw [hVdef, List.map_map]
    have : (Prod.fst ∘ fun e : ℕ × Option ℕ => (e.1, e.2.getD (a.length + 1))) = Prod.fst := rfl
    rw [this, hinv.rows]
    unfold labs
    exact List.pairwise_map.2 ((pts_pairwise _ _ _).imp (fun h => by omega))
  have hq := query_formula a hinv l r
  simp only at hq
  unfold sQuery sBuild
  simp only
  rw [mtQuery_spec _ V hrowsV le_rfl, mtQuery_spec _ V hrowsV le_rfl]
  exact hq

end RangeLIS
