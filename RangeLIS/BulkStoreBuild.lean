import RangeLIS.BulkStoreDefs

/-!
# `ODom`'s bulk load (`odBuild`): exact catalogs, height, catalog volume, count

* `odBuild_ok`: from points sorted by x (any list, in fact), the tree holds exactly the input
  points in order, every catalog is sorted (`ycLe`) and is its subtree's points as `(y, x)`.
* `odBuild_toTS`: with distinct x's, the store it represents has live set the x's, no tombstone,
  and every x maps to its y (what the phase theorem assumes of a freshly loaded store).
* `odBuild_height`, `odBuild_entries`, `odBuild_cost`: with `k < 2^L` points, height `≤ L`, total
  catalog length `≤ k L` (the report's `S ≤ k·bit_length(k)`), and `≤ 5kL + 2k + 1` SO-model steps.
-/

namespace RangeLIS

namespace BS

theorem ycLe_trans (a b c : ℕ × ℕ) (h1 : ycLe a b = true) (h2 : ycLe b c = true) :
    ycLe a c = true := by
  simp only [ycLe, decide_eq_true_eq] at *; omega

theorem ycLe_total (a b : ℕ × ℕ) : (ycLe a b || ycLe b a) = true := by
  simp only [ycLe, Bool.or_eq_true, decide_eq_true_eq]; omega

@[simp] theorem OD.ys_node (x y : ℕ) (l r : OD) (c : List (ℕ × ℕ)) : (OD.node x y l r c).ys = c :=
  rfl

/-- The shape of one `odBuild` step. -/
theorem odBuild_succ (fuel : ℕ) (P : List (ℕ × ℕ)) (e : ℕ × ℕ) (rest : List (ℕ × ℕ))
    (h : P.drop (P.length / 2) = e :: rest) :
    odBuild (fuel + 1) P =
      (.node e.1 e.2 (odBuild fuel (P.take (P.length / 2))).1 (odBuild fuel rest).1
        (List.merge (List.merge (odBuild fuel (P.take (P.length / 2))).1.ys [(e.2, e.1)] ycLe)
          (odBuild fuel rest).1.ys ycLe),
       (odBuild fuel (P.take (P.length / 2))).2 + (odBuild fuel rest).2 + 3 * P.length +
        (List.merge (odBuild fuel (P.take (P.length / 2))).1.ys [(e.2, e.1)] ycLe).length +
        (List.merge (List.merge (odBuild fuel (P.take (P.length / 2))).1.ys [(e.2, e.1)] ycLe)
          (odBuild fuel rest).1.ys ycLe).length + 1) := by
  simp only [odBuild, h]

theorem odBuild_nil (fuel : ℕ) (P : List (ℕ × ℕ)) (h : P.drop (P.length / 2) = []) :
    odBuild fuel P = (.nil, 1) := by
  cases fuel with
  | zero => rfl
  | succ f => simp only [odBuild, h]

theorem drop_half_nil {P : List (ℕ × ℕ)} (h : P.drop (P.length / 2) = []) : P = [] := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem split_half {P : List (ℕ × ℕ)} {e : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (h : P.drop (P.length / 2) = e :: rest) :
    P = P.take (P.length / 2) ++ e :: rest ∧ (P.take (P.length / 2)).length = P.length / 2 ∧
      rest.length + P.length / 2 + 1 = P.length := by
  have h1 := List.take_append_drop (P.length / 2) P
  rw [h] at h1
  have h2 := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at h2
  exact ⟨h1.symm, by simp; omega, by omega⟩

/-- **The bulk load is exact.** -/
theorem odBuild_ok : ∀ (fuel : ℕ) (P : List (ℕ × ℕ)), P.length ≤ fuel →
    (odBuild fuel P).1.pts = P ∧ (odBuild fuel P).1.CatOK ∧
      (odBuild fuel P).1.ys.Perm (P.map Prod.swap) ∧
      (odBuild fuel P).1.ys.Pairwise (fun a b => ycLe a b = true)
  | 0, P, hP => by
    rw [List.eq_nil_of_length_eq_zero (by omega : P.length = 0)]
    simp [odBuild, OD.pts, OD.CatOK, OD.ys]
  | fuel + 1, P, hP => by
    rcases hd : P.drop (P.length / 2) with _ | ⟨e, rest⟩
    · rw [drop_half_nil hd]; simp [odBuild, OD.pts, OD.CatOK, OD.ys]
    · obtain ⟨hs, ht, hr⟩ := split_half hd
      have hl : P.length ≥ 1 := by
        have := congrArg List.length hd; simp at this; omega
      obtain ⟨a1, a2, a3, a4⟩ := odBuild_ok fuel (P.take (P.length / 2)) (by rw [ht]; omega)
      obtain ⟨b1, b2, b3, b4⟩ := odBuild_ok fuel rest (by omega)
      rw [odBuild_succ fuel P e rest hd]
      have hperm : (List.merge (List.merge (odBuild fuel (P.take (P.length / 2))).1.ys
          [(e.2, e.1)] ycLe) (odBuild fuel rest).1.ys ycLe).Perm (P.map Prod.swap) := by
        refine (List.merge_perm_append ycLe).trans ?_
        refine ((List.merge_perm_append ycLe).append_right _).trans ?_
        conv => rhs; rw [hs]
        simp only [List.map_append, List.map_cons, List.append_assoc, List.singleton_append]
        exact a3.append (List.Perm.cons _ b3)
      have hsort := List.pairwise_merge ycLe_trans ycLe_total
        (List.merge (odBuild fuel (P.take (P.length / 2))).1.ys [(e.2, e.1)] ycLe)
        (odBuild fuel rest).1.ys
        (List.pairwise_merge ycLe_trans ycLe_total (odBuild fuel (P.take (P.length / 2))).1.ys
          [(e.2, e.1)] a4 (List.pairwise_singleton _ _)) b4
      refine ⟨?_, ⟨hsort, ?_, a2, b2⟩, hperm, hsort⟩
      · simp only [OD.pts, a1, b1]; exact hs.symm
      · rw [a1, b1, ← hs]; exact hperm

theorem find_fst {P : List (ℕ × ℕ)} (h : (P.map Prod.fst).Nodup) {e : ℕ × ℕ} (he : e ∈ P) :
    ((P.find? (fun e' => decide (e'.1 = e.1))).map Prod.snd).getD 0 = e.2 := by
  induction P with
  | nil => simp at he
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 he with rfl | he'
    · simp
    · have hne : hd.1 ≠ e.1 := fun eq => h.1 (eq ▸ List.mem_map_of_mem he')
      simp [hne, ih h.2 he']

/-- **A freshly loaded store**: live set the x's, no tombstone, every x holds its y. -/
theorem odBuild_toTS (fuel : ℕ) (P : List (ℕ × ℕ)) (hf : P.length ≤ fuel)
    (h : (P.map Prod.fst).Nodup) :
    (odBuild fuel P).1.toTS.live = (P.map Prod.fst).toFinset ∧
      (odBuild fuel P).1.toTS.tomb = ∅ ∧
      ∀ e ∈ P, (odBuild fuel P).1.toTS.val e.1 = e.2 := by
  have hp := (odBuild_ok fuel P hf).1
  refine ⟨by simp [OD.toTS, hp], rfl, fun e he => ?_⟩
  simp only [OD.toTS, hp]
  exact find_fst h he

/-! ### Height, catalog volume, count -/

theorem half_lt {k L : ℕ} (hk : k < 2 ^ (L + 1)) : k / 2 < 2 ^ L := by
  rw [pow_succ] at hk; omega

theorem odBuild_measures : ∀ (fuel : ℕ) (P : List (ℕ × ℕ)) (L : ℕ), P.length < 2 ^ L →
    (odBuild fuel P).1.height ≤ L ∧ (odBuild fuel P).1.entries ≤ P.length * L ∧
      (odBuild fuel P).1.ys.length ≤ P.length ∧
      (odBuild fuel P).2 ≤ 5 * P.length * L + 2 * P.length + 1
  | 0, P, L, _ => by simp [odBuild, OD.height, OD.entries, OD.ys]
  | fuel + 1, P, L, hL => by
    rcases hd : P.drop (P.length / 2) with _ | ⟨e, rest⟩
    · rw [drop_half_nil hd]; simp [odBuild, OD.height, OD.entries, OD.ys]
    · obtain ⟨hs, ht, hr⟩ := split_half hd
      have hl : P.length ≥ 1 := by
        have := congrArg List.length hd; simp at this; omega
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by
        rcases L with _ | L
        · simp only [pow_zero] at hL; omega
        · simp⟩
      have hh := half_lt hL
      obtain ⟨a1, a2, a3, a4⟩ :=
        odBuild_measures fuel (P.take (P.length / 2)) L' (by rw [ht]; exact hh)
      obtain ⟨b1, b2, b3, b4⟩ := odBuild_measures fuel rest L' (by omega)
      rw [odBuild_succ fuel P e rest hd]
      simp only [OD.height, OD.entries, OD.ys_node, List.length_merge, List.length_singleton]
      rw [ht] at a2 a3 a4
      generalize (odBuild fuel (P.take (P.length / 2))).1.ys.length = ya at *
      generalize (odBuild fuel rest).1.ys.length = yb at *
      generalize (odBuild fuel (P.take (P.length / 2))).1.entries = ea at *
      generalize (odBuild fuel rest).1.entries = eb at *
      generalize (odBuild fuel (P.take (P.length / 2))).2 = ca at *
      generalize (odBuild fuel rest).2 = cb at *
      generalize (odBuild fuel (P.take (P.length / 2))).1.height = ha at *
      generalize (odBuild fuel rest).1.height = hb at *
      generalize rest.length = r at *
      generalize P.length = k at *
      have e1 : k / 2 * L' + r * L' ≤ k * L' := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have e2 : k * (L' + 1) = k * L' + k := by ring
      have e3 : 5 * k * (L' + 1) = 5 * (k * L') + 5 * k := by ring
      have e4 : 5 * (k / 2) * L' = 5 * (k / 2 * L') := by ring
      have e5 : 5 * r * L' = 5 * (r * L') := by ring
      rw [e4] at a4
      rw [e5] at b4
      rw [e2, e3]
      generalize k / 2 * L' = A at *
      generalize r * L' = B at *
      generalize k * L' = C at *
      refine ⟨by omega, by omega, by omega, by omega⟩

/-- **The bulk load's count** (SO's model): `k` points, `Λ = ⌊log₂ k⌋ + 1`. -/
theorem odBuild_cost (P : List (ℕ × ℕ)) :
    (odBuild P.length P).2 ≤ 5 * P.length * (Nat.log 2 P.length + 1) + 2 * P.length + 1 ∧
      (odBuild P.length P).1.height ≤ Nat.log 2 P.length + 1 ∧
      (odBuild P.length P).1.entries ≤ P.length * (Nat.log 2 P.length + 1) := by
  obtain ⟨a, b, -, c⟩ := odBuild_measures P.length P (Nat.log 2 P.length + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) _)
  exact ⟨c, a, b⟩

end BS

end RangeLIS
