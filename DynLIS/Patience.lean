import DynLIS.Basic
import DynLIS.Tails

/-!
# Patience layer: the profile identity, the Interval Lemma, candidate values

`SOLUTION.md` §2–§3. P1, P3, P4 of PLAN.md and the prefix glue for P18. The tails-set
definitions, the counting glue and P2 are in `Tails.lean`.

The two arrays of a phase are `a.set x (some y)` (the one where position `x` is present:
its profiles are the *higher* ones) and `a.set x none` (position `x` absent). This covers
both phases: in phase (i) the old array is the first, in phase (ii) the new array is.
-/

namespace DynLIS

/-- The specification side of the profile recurrence. -/
theorem lis_append_singleton (L : List ℤ) (z : ℤ) :
    lis (L ++ [z]) = max (lis L) (lis (L.filter (· < z)) + 1) := by
  apply le_antisymm
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (L ++ [z])
    obtain ⟨s1, s2, rfl, hs1, hs2⟩ := List.sublist_append_iff.1 hs
    rw [← hlen, List.length_append]
    rcases List.sublist_singleton.1 hs2 with rfl | rfl
    · simp only [List.length_nil, add_zero, List.append_nil] at hinc ⊢
      exact le_max_of_le_left (le_lis hs1 hinc)
    · rw [List.pairwise_append] at hinc
      apply le_max_of_le_right
      simp only [List.length_singleton, add_le_add_iff_right]
      exact le_lis (sublist_filter_of hs1 (fun x hx => by simpa using hinc.2.2 x hx z (by simp)))
        hinc.1
  · apply max_le (lis_mono (List.sublist_append_left _ _))
    obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (L.filter (· < z))
    rw [← hlen, ← List.length_singleton (a := z), ← List.length_append]
    apply le_lis (List.Sublist.append (hs.trans List.filter_sublist) (List.Sublist.refl _))
    rw [List.pairwise_append]
    refine ⟨hinc, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    simpa using List.of_mem_filter (hs.subset ha)

theorem profile_append_singleton (l : List ℤ) (z v : ℤ) :
    profile (l ++ [z]) v =
      if v < z then profile l v else max (profile l v) (profile l (z - 1) + 1) := by
  unfold profile
  rw [List.filter_append]
  split_ifs with hv
  · rw [List.filter_singleton]
    simp [show ¬ z ≤ v by omega]
  · rw [List.filter_singleton]
    simp only [show z ≤ v by omega, decide_true, Bool.cond_true]
    rw [lis_append_singleton, List.filter_filter]
    congr 3
    apply List.filter_congr
    intro x _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! ### P1: profile identity (§2) -/

/-- **P1.** `g(v) = #{t ∈ T : t ≤ v}` where `T` is the patience tails set. -/
theorem profile_eq_card_patience (l : List ℤ) (v : ℤ) :
    profile l v = ((patience l).filter (· ≤ v)).card := by
  induction l using List.reverseRecOn generalizing v with
  | nil => rfl
  | append_singleton l z ih =>
    rw [profile_append_singleton, patience_append_singleton, card_filter_phi, ih v, ih (z - 1)]

/-- **P1′.** `LIS = |T|`. -/
theorem lis_eq_card_patience (l : List ℤ) : lis l = (patience l).card := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ, ∀ x ∈ l.toFinset ∪ patience l, x ≤ H := by
    obtain ⟨H, hH⟩ := (l.toFinset ∪ patience l).bddAbove
    exact ⟨H, fun x hx => hH hx⟩
  have h1 : profile l H = lis l := by
    unfold profile
    rw [List.filter_eq_self.2 (fun x hx => by
      simpa using hH x (Finset.mem_union_left _ (List.mem_toFinset.2 hx)))]
  have h2 : (patience l).filter (· ≤ H) = patience l :=
    Finset.filter_true_of_mem (fun x hx => hH x (Finset.mem_union_right _ hx))
  rw [← h1, profile_eq_card_patience, h2]

/-! ### Prefixes of an array, one position at a time -/

theorem vals_take_add_one (l : Arr) (n : ℕ) :
    vals (l.take (n + 1)) = vals (l.take n) ++ (l[n]?.bind id).toList := by
  rw [List.take_add_one]
  unfold vals
  rw [List.filterMap_append]
  congr 1
  rcases l[n]? with _ | _ | w <;> rfl

theorem patience_append_toList (L : List ℤ) (o : Option ℤ) :
    patience (L ++ o.toList) = o.elim (patience L) (fun w => phi w (patience L)) := by
  cases o with
  | none => simp
  | some w => simp [patience_append_singleton]

theorem rel1_phi_self (T : Finset ℤ) (y : ℤ) : Rel1 (phi y T) T := by
  by_cases hy : y ∈ T
  · exact Or.inl (phi_of_mem hy)
  · exact Or.inr ⟨y, succ T y, phi_relPair hy⟩

theorem mem_of_mem_patience {l : List ℤ} {t : ℤ} (h : t ∈ patience l) : t ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [patience] at h
  | append_singleton l z ih =>
    rw [patience_append_singleton, phi, Finset.mem_insert, Finset.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · simp
    · exact List.mem_append_left _ (ih h)

theorem mem_vals_of_mem_take {l : Arr} {n : ℕ} {t : ℤ} (h : t ∈ vals (l.take n)) :
    t ∈ vals l :=
  ((List.take_sublist n l).filterMap id).subset h

/-! ### P3: the Interval Lemma (Corollary 3.2) -/

/-- **P3** (Cor 3.2). Two arrays differing in exactly one position `x`, where one of
them has *absent*: at every prefix length `n` their tails sets are 1-related, the
present-at-`x` array being `T̂`. (If `x` is out of range both arrays equal `a`.) -/
theorem interval_lemma (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) :
    Rel1 (patience (vals ((a.set x (some y)).take n)))
      (patience (vals ((a.set x none).take n))) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [vals_take_add_one, vals_take_add_one, patience_append_toList, patience_append_toList]
    by_cases hnx : n = x
    · subst hnx
      rw [List.take_set_of_le le_rfl, List.take_set_of_le le_rfl]
      by_cases hx : n < a.length
      · rw [List.getElem?_set_self hx, List.getElem?_set_self hx]
        exact rel1_phi_self _ y
      · rw [List.getElem?_set, List.getElem?_set]
        simp only [hx, ↓reduceIte]
        exact Or.inl rfl
    · rw [List.getElem?_set_ne (Ne.symm hnx), List.getElem?_set_ne (Ne.symm hnx)]
      rcases a[n]? with _ | _ | w
      · exact ih
      · exact ih
      · exact rel1_phi ih w

/-- **P3′** (Cor 3.2, profile form). `g'(v) − g(v) = 1` exactly on one value interval
`[α, β)` with `α < β ≤ +∞`, and `0` elsewhere; or the profiles agree. -/
theorem interval_lemma_profile (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) :
    (∀ v, profile (vals ((a.set x (some y)).take n)) v =
        profile (vals ((a.set x none).take n)) v) ∨
      ∃ α : ℤ, ∃ β : WithTop ℤ, (α : WithTop ℤ) < β ∧ ∀ v,
        profile (vals ((a.set x (some y)).take n)) v =
          profile (vals ((a.set x none).take n)) v +
            if α ≤ v ∧ (v : WithTop ℤ) < β then 1 else 0 := by
  rcases interval_lemma a x y n with h | ⟨α, β, h⟩
  · left
    intro v
    rw [profile_eq_card_patience, profile_eq_card_patience, h]
  · right
    refine ⟨α, β, h.2.1, fun v => ?_⟩
    rw [profile_eq_card_patience, profile_eq_card_patience, card_filter_of_relPair h v]

/-! ### P4: candidate values (Corollary 3.4) -/

/-- **P4** (Cor 3.4). If `D ≠ ∅` at some prefix, with pair `(α, β)` (`L = α`,
`R = β − 1`), then `α` occurs in one of the two arrays, and `β = +∞` (`R = V`) or `β`
occurs in one of them (`R + 1 ∈ W`). `W` is the values of *both* arrays (see
regression 4 in `Sanity.lean` for why the absent-side array alone is not enough). -/
theorem candidate_values (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) (α : ℤ) (β : WithTop ℤ)
    (h : RelPair (patience (vals ((a.set x (some y)).take n)))
      (patience (vals ((a.set x none).take n))) α β) :
    (α ∈ vals (a.set x (some y)) ∨ α ∈ vals (a.set x none)) ∧
      (β = ⊤ ∨ ∃ t : ℤ, β = t ∧ (t ∈ vals (a.set x (some y)) ∨ t ∈ vals (a.set x none))) := by
  have hαTh : α ∈ patience (vals ((a.set x (some y)).take n)) := by
    rw [h.2.2.2]
    exact Finset.mem_insert_self _ _
  refine ⟨Or.inl (mem_vals_of_mem_take (mem_of_mem_patience hαTh)), ?_⟩
  induction β using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe t =>
    exact Or.inr ⟨t, rfl, Or.inr (mem_vals_of_mem_take (mem_of_mem_patience (h.2.2.1 t rfl)))⟩

/-! ### Glue for P18 (AGENT_REVIEW.md §6, items 4–6) -/

/-- Equal profiles ⇒ equal tails sets ("`D_k = ∅` ⇒ `T_k` unchanged"). -/
theorem patience_eq_of_profile_eq {l l' : List ℤ} (h : ∀ v, profile l v = profile l' v) :
    patience l = patience l' := by
  apply eq_of_card_filter_le
  intro v
  rw [← profile_eq_card_patience, ← profile_eq_card_patience, h v]

/-- Block decomposition: the prefix through block `k+1` is the prefix through block `k`
followed by block `k+1`. -/
theorem vals_take_succ_mul (a : Arr) (b k : ℕ) :
    vals (a.take ((k + 1) * b)) = vals (a.take (k * b)) ++ vals ((a.drop (k * b)).take b) := by
  rw [show (k + 1) * b = k * b + b by ring, List.take_add]
  unfold vals
  rw [List.filterMap_append]

/-- Blocks after the changed position are the same in both arrays of a phase. -/
theorem drop_set_of_lt (a : Arr) (x n : ℕ) (o : Option ℤ) (hx : x < n) :
    (a.set x o).drop n = a.drop n := by
  exact List.drop_set_of_lt hx

end DynLIS
