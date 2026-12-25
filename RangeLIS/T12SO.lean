import RangeLIS.T12SODefs
import RangeLIS.StaticMain

/-!
# sqrt-lis's quoted Theorem 12.2, proved from the static oracle SO

Definitions: `RangeLIS/T12SODefs.lean` (`t12Pi`, `domCnt`, `permArr`, `sub`). Registry lemma
`lemma-t12-seaweed-via-so`. Added 2026-11-22 (agent `t12so`).

For every SO array `a` (duplicates and absent cells allowed), with `Π = (t12Pi a).1`:
* `t12_identity_arr`: `|v| − LIS(v) = #{(p,q) ∈ Π : p ≥ i+1, q ≤ j}` for ALL `i`, `j`, where
  `v = vals (seg a i j)` are the present values of the 0-based cells `i .. j−1`;
* `t12_support_arr`: `1 ≤ p < q ≤ n` for every point, the `p` strictly increase, the `q` are
  distinct (so `Π` is a set, the graph of a partial injection);
* `t12_card_arr`: `|Π| = |vals a| − LIS(vals a)`;
* `t12_unique_arr`: any list of points with `1 ≤ p ≤ q ≤ n` satisfying the identity for
  `0 ≤ i ≤ j ≤ n` is a permutation of `Π` (so `Π` is Lemma 4.4's density multiset, not just
  some multiset with the identity);
* `t12_cost_arr`: `(t12Pi a).2 ≤ 80 (n+1)(⌊log₂ n⌋+1)²`.
The permutation forms (`t12_identity`, `t12_card`, `t12_support`, `t12_unique`, `t12_cost`) and the
bundle `theorem_12_2` restate them for `permArr π` in SOLUTION.md's notation.

The proofs read off SO's proved node invariant at the root (`sKernel_inv`:
`rsum R (i+1) (j+1) = dfc D i j`, the deficiency of the window).
-/

namespace RangeLIS

open SV

namespace T12

/-- `Π` is the point list of the kernel row view. -/
theorem pi_eq (a : Arr) : (t12Pi a).1 = ptsR (sKernel a).1.1 := rfl

theorem domCnt_eq_rsum (V : View) (i j : ℕ) : domCnt (ptsR V) i j = rsum V (i + 1) (j + 1) := by
  rw [rsum_eq_cntQ]
  unfold domCnt cntQ
  rw [List.countP_eq_length_filter]
  congr 1

/-- The count is the deficiency of the window at the root. -/
theorem domCnt_eq_dfc (a : Arr) (i j : ℕ) :
    domCnt (t12Pi a).1 i j = dfc a.length (pts a 0 (a.length - 1)) i j := by
  rw [pi_eq, domCnt_eq_rsum]
  exact (sKernel_inv a).rsum_eq i j

theorem pts_map_snd (a : Arr) {i j : ℕ} (h : 1 ≤ j) :
    (pts a i (j - 1)).map Prod.snd = vals (seg a i j) := by
  rw [vals_seg, pts, List.map_filterMap, show j - 1 + 1 - i = j - i by omega]
  congr 1
  funext t
  cases get a t <;> rfl

theorem seg_nil (a : Arr) {i j : ℕ} (h : j ≤ i) : seg a i j = [] := by
  unfold seg
  apply List.drop_eq_nil_of_le
  simp only [List.length_take]; omega

theorem seg_cut (a : Arr) (i : ℕ) {j : ℕ} (h : a.length ≤ j) : seg a i j = seg a i a.length := by
  unfold seg
  rw [List.take_of_length_le h, List.take_of_length_le le_rfl]

theorem filt_le (a : Arr) {i j : ℕ} (hj : j ≤ a.length) :
    ((pts a 0 (a.length - 1)).filter (inPos i j)).map Prod.snd = vals (seg a i j) := by
  rcases Nat.lt_or_ge i j with hij | hij
  · have := filter_inPos_pts a (l := i) (r := j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this, pts_map_snd a (by omega)]
  · rw [seg_nil a hij]
    have : (pts a 0 (a.length - 1)).filter (inPos i j) = [] := by
      apply List.filter_eq_nil_iff.2
      intro p _; simp only [inPos, decide_eq_true_eq]; omega
    rw [this]; rfl

/-- The present values of the window, read from the root's point list. -/
theorem filt (a : Arr) (i j : ℕ) :
    ((pts a 0 (a.length - 1)).filter (inPos i j)).map Prod.snd = vals (seg a i j) := by
  rcases Nat.lt_or_ge a.length j with hj | hj
  · have : (pts a 0 (a.length - 1)).filter (inPos i j) =
        (pts a 0 (a.length - 1)).filter (inPos i a.length) := by
      apply List.filter_congr
      intro p hp
      have := lt_length_of_get (get_of_mem_pts hp)
      simp only [inPos]
      apply decide_eq_decide.2; omega
    rw [this, filt_le a le_rfl, seg_cut a i hj.le]
  · exact filt_le a hj

theorem vals_seg_length_le (a : Arr) (i j : ℕ) : (vals (seg a i j)).length ≤ a.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  simp only [seg, List.length_drop, List.length_take]; omega

end T12

open T12 in
/-- **(a), general arrays.** For every array and ALL `i`, `j`: the number of present cells among
the 0-based cells `i .. j−1` minus their LIS is the number of points of `Π` with `p ≥ i+1` and
`q ≤ j`. -/
theorem t12_identity_arr (a : Arr) (i j : ℕ) :
    (vals (seg a i j)).length - lis (vals (seg a i j)) = domCnt (t12Pi a).1 i j := by
  rw [domCnt_eq_dfc]
  unfold dfc cntP posC
  rw [← List.length_map (f := Prod.snd), filt]
  rw [min_eq_left ((lis_le_length _).trans (vals_seg_length_le a i j))]

namespace T12

theorem mem_pi {a : Arr} {x : ℕ × ℕ} (hx : x ∈ (t12Pi a).1) : (x.1, some x.2) ∈ (sKernel a).1.1 :=
  mem_ptsR.1 (by rw [← pi_eq]; exact hx)

theorem one_le_fst {a : Arr} {x : ℕ × ℕ} (hx : x ∈ (t12Pi a).1) : 1 ≤ x.1 := by
  have hm : x.1 ∈ (sKernel a).1.1.map Prod.fst := List.mem_map.2 ⟨_, mem_pi hx, rfl⟩
  rw [(sKernel_inv a).rows] at hm
  obtain ⟨p, _, hp⟩ := List.mem_map.1 hm
  omega

theorem len_le_one {l : List ℤ} (h : l.length ≤ 1) : l.length - lis l = 0 := by
  match l, h with
  | [], _ => rfl
  | [v], _ => rw [SD.lis_single]; rfl

theorem ptsR_fst_lt {R : View} (hR : (R.map Prod.fst).Pairwise (· < ·)) :
    ((ptsR R).map Prod.fst).Pairwise (· < ·) := by
  rw [List.pairwise_map] at hR
  rw [ptsR, List.pairwise_map]
  refine List.Pairwise.filterMap _ ?_ hR
  rintro ⟨u, ou⟩ ⟨w, ow⟩ huw p hp q hq
  cases ou <;> cases ow <;> simp at hp hq
  subst hp hq; simpa using huw

theorem ptsR_snd (R : View) : (ptsR R).map Prod.snd = R.filterMap Prod.snd := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    obtain ⟨r, o⟩ := e
    cases o with
    | none => simpa [ptsR] using ih
    | some c =>
      simp only [ptsR, List.filterMap_cons, Option.map_some, List.map_cons] at ih ⊢
      rw [ih]

end T12

open T12 in
/-- **Support.** Every point has `1 ≤ p < q ≤ n`; the `p` strictly increase along `Π` and the
`q` are distinct. -/
theorem t12_support_arr (a : Arr) :
    (∀ x ∈ (t12Pi a).1, 1 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ a.length) ∧
    ((t12Pi a).1.map Prod.fst).Pairwise (· < ·) ∧ ((t12Pi a).1.map Prod.snd).Nodup := by
  have hinv := sKernel_inv a
  have hlab : (labs (pts a 0 (a.length - 1))).Pairwise (· < ·) :=
    SD.labs_pairwise (pts_pairwise _ _ _)
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h1 := one_le_fst hx
    obtain ⟨p, q⟩ := x
    simp only at h1 ⊢
    refine ⟨h1, ?_, ?_⟩
    · -- a point with `q ≤ p` would be counted in the one-cell window `p−1 .. p−1`
      by_contra hc
      have hpos : 0 < domCnt (t12Pi a).1 (p - 1) p := by
        unfold domCnt
        apply List.length_pos_of_mem (a := (p, q))
        rw [List.mem_filter]
        refine ⟨hx, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [← t12_identity_arr, len_le_one] at hpos
      · exact lt_irrefl _ hpos
      · refine (List.length_filterMap_le _ _).trans ?_
        simp only [seg, List.length_drop, List.length_take]; omega
    · -- a point with `q > n` would make the windows ending at `q` and at `n` differ
      by_contra hc
      have he : domCnt (t12Pi a).1 (p - 1) q = domCnt (t12Pi a).1 (p - 1) a.length := by
        rw [← t12_identity_arr, ← t12_identity_arr, seg_cut a _ (by omega : a.length ≤ q)]
      have hs := len_filter_split (t12Pi a).1
        (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (pq.2 ≤ q))
        (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (pq.2 ≤ a.length))
        (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (a.length < pq.2) && decide (pq.2 ≤ q))
        (by
          intro e _
          by_cases h1 : p - 1 + 1 ≤ e.1 <;> by_cases h2 : e.2 ≤ a.length <;>
            by_cases h3 : e.2 ≤ q <;> simp [h1, h2, h3] <;> omega)
        (by intro e _; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      have hpos : 0 < ((t12Pi a).1.filter
          (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (a.length < pq.2) &&
            decide (pq.2 ≤ q))).length := by
        apply List.length_pos_of_mem (a := (p, q))
        rw [List.mem_filter]
        refine ⟨hx, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      unfold domCnt at he
      omega
  · rw [pi_eq]
    exact ptsR_fst_lt (hinv.rows ▸ hlab)
  · rw [pi_eq, ptsR_snd]
    exact SD.partners_nodup hinv.transp (hinv.rows ▸ SD.nodup_of_lt hlab)
      (hinv.cols ▸ SD.nodup_of_lt hlab)

/-- **(b), general arrays.** `|Π| = |vals a| − LIS(vals a)`. -/
theorem t12_card_arr (a : Arr) :
    (t12Pi a).1.length = (vals a).length - lis (vals a) := by
  have hs := (t12_support_arr a).1
  have hseg : seg a 0 a.length = a := by
    unfold seg; rw [List.take_of_length_le le_rfl, List.drop_zero]
  have := t12_identity_arr a 0 a.length
  rw [hseg] at this
  rw [this]
  unfold domCnt
  congr 1
  symm
  apply List.filter_eq_self.2
  intro x hx
  have := hs x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

namespace T12

/-- A dominance count over a point list supported in `1 ≤ p ≤ q ≤ n`, read at clipped
thresholds. -/
theorem cntQ_eq_of_supp {n : ℕ} (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ n) (i k : ℕ) :
    cntQ L i k = if max i 1 < min k (n + 1) then
      domCnt L (max i 1 - 1) (min k (n + 1) - 1) else 0 := by
  unfold cntQ domCnt
  rw [List.countP_eq_length_filter]
  split_ifs with h
  · congr 1
    apply List.filter_congr
    intro x hx
    have := hL x hx
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    have := hL x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

end T12

open T12 in
/-- **Uniqueness.** Any multiset of points `1 ≤ p ≤ q ≤ n` with the identity of
`t12_identity_arr` for `0 ≤ i ≤ j ≤ n` is `Π` (as a multiset). In particular Lemma 4.4's
density multiset of `results/sqrt-lis/solution/SOLUTION.md` (points `p ≤ q` with coordinates
among the "values" `1..n`, the identity for `0 ≤ u ≤ v ≤ V`) is a permutation of `Π`. -/
theorem t12_unique_arr (a : Arr) (Q : List (ℕ × ℕ))
    (hQs : ∀ x ∈ Q, 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ a.length)
    (hQ : ∀ i j, i ≤ j → j ≤ a.length →
      (vals (seg a i j)).length - lis (vals (seg a i j)) = domCnt Q i j) :
    Q.Perm (t12Pi a).1 := by
  have hPs : ∀ x ∈ (t12Pi a).1, 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ a.length := fun x hx => by
    have := (t12_support_arr a).1 x hx; omega
  have hc : ∀ i k, cntQ Q i k = cntQ (t12Pi a).1 i k := by
    intro i k
    rw [cntQ_eq_of_supp Q hQs, cntQ_eq_of_supp _ hPs]
    split_ifs with h
    · rw [← hQ _ _ (by omega) (by omega), t12_identity_arr]
    · rfl
  rw [List.perm_iff_count]
  rintro ⟨r, c⟩
  have h1 := count_eq_cntQ Q r c
  have h2 := count_eq_cntQ (t12Pi a).1 r c
  rw [hc, hc, hc, hc] at h1
  exact_mod_cast h1.trans h2.symm

/-- **(c), general arrays.** The extraction costs at most `80 (n+1)(⌊log₂ n⌋+1)²` steps. -/
theorem t12_cost_arr (a : Arr) :
    (t12Pi a).2 ≤ 80 * (a.length + 1) * (Nat.log 2 a.length + 1) ^ 2 := by
  obtain ⟨hk, hlen, hP⟩ := sKernel_cost a
  simp only [t12Pi]
  rw [hlen]
  generalize (sKernel a).2 = K at *
  generalize (sPts a).1.length = m at *
  generalize Nat.log 2 a.length = lam at *
  generalize a.length = n at *
  have h1 : m * (lam + 1) ≤ n * (lam + 1) := Nat.mul_le_mul_right _ hP
  have h2 : m * (lam + 1 + 1) * (lam + 1) ≤ n * (lam + 1 + 1) * (lam + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP)
  nlinarith

/-! ### The permutation forms, in SOLUTION.md's notation -/

theorem vals_seg_permArr (π : List ℕ) (i j : ℕ) : vals (seg (permArr π) i j) = sub π i j := by
  have h1 : ((π.map (fun v : ℕ => some (v : ℤ))).take j).drop i =
      ((π.take j).drop i).map (fun v : ℕ => some (v : ℤ)) := by
    rw [List.map_drop, List.map_take]
  have h2 : ∀ L : List ℕ,
      (L.map (fun v : ℕ => some (v : ℤ))).filterMap id = L.map (fun v : ℕ => (v : ℤ)) := by
    intro L; induction L <;> simp_all
  unfold vals seg permArr sub
  rw [h1, h2]

theorem sub_length (π : List ℕ) {i j : ℕ} (hj : j ≤ π.length) : (sub π i j).length = j - i := by
  simp [sub]; omega

/-- **Theorem 12.2 (a).** For a permutation `π` of `0..β−1` and `0 ≤ i ≤ j ≤ β`:
`(j−i) − LIS(π[i+1..j]) = #{(p,q) ∈ Π_rank : p ≥ i+1, q ≤ j}`. -/
theorem t12_identity (π : List ℕ) (_hπ : π.Perm (List.range π.length)) (i j : ℕ)
    (_hij : i ≤ j) (hj : j ≤ π.length) :
    (j - i) - lis (sub π i j) = domCnt (t12Pi (permArr π)).1 i j := by
  rw [← t12_identity_arr, vals_seg_permArr, sub_length π hj]

/-- **Theorem 12.2 (b).** `|Π_rank| = β − LIS(π)`. -/
theorem t12_card (π : List ℕ) (_hπ : π.Perm (List.range π.length)) :
    (t12Pi (permArr π)).1.length = π.length - lis (sub π 0 π.length) := by
  rw [t12_card_arr]
  have h := vals_seg_permArr π 0 π.length
  have hs : seg (permArr π) 0 π.length = permArr π := by
    unfold seg; rw [List.take_of_length_le (by simp [permArr]), List.drop_zero]
  rw [hs] at h
  rw [h, sub_length π le_rfl, Nat.sub_zero]

/-- Support of `Π_rank` for a permutation: `1 ≤ p < q ≤ β`, `p` increasing, `q` distinct. -/
theorem t12_support (π : List ℕ) :
    (∀ x ∈ (t12Pi (permArr π)).1, 1 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ π.length) ∧
    ((t12Pi (permArr π)).1.map Prod.fst).Pairwise (· < ·) ∧
    ((t12Pi (permArr π)).1.map Prod.snd).Nodup := by
  have h := t12_support_arr (permArr π)
  simpa [permArr] using h

/-- `Π_rank` is the only multiset of points `1 ≤ p ≤ q ≤ β` with the identity of (a). -/
theorem t12_unique (π : List ℕ) (Q : List (ℕ × ℕ))
    (hQs : ∀ x ∈ Q, 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ π.length)
    (hQ : ∀ i j, i ≤ j → j ≤ π.length → (j - i) - lis (sub π i j) = domCnt Q i j) :
    Q.Perm (t12Pi (permArr π)).1 := by
  have hl : (permArr π).length = π.length := by simp [permArr]
  apply t12_unique_arr
  · intro x hx; rw [hl]; exact hQs x hx
  · intro i j hij hj
    rw [hl] at hj
    rw [vals_seg_permArr, sub_length π hj]
    exact hQ i j hij hj

/-- **Theorem 12.2 (c).** The extraction costs at most `80 (β+1)(⌊log₂ β⌋+1)²` counted steps,
hence at most `160 β (⌊log₂ β⌋+1)²` for `β ≥ 1`. -/
theorem t12_cost (π : List ℕ) :
    (t12Pi (permArr π)).2 ≤ 80 * (π.length + 1) * (Nat.log 2 π.length + 1) ^ 2 ∧
    (1 ≤ π.length → (t12Pi (permArr π)).2 ≤ 160 * π.length * (Nat.log 2 π.length + 1) ^ 2) := by
  have h := t12_cost_arr (permArr π)
  have hl : (permArr π).length = π.length := by simp [permArr]
  rw [hl] at h
  refine ⟨h, fun h1 => h.trans ?_⟩
  have : 80 * (π.length + 1) ≤ 160 * π.length := by omega
  exact Nat.mul_le_mul_right _ this

/-- **Theorem 12.2 of `results/sqrt-lis/solution/SOLUTION.md`, from SO.** For a permutation `π`
of `0..β−1`, `t12Pi (permArr π)` computes, in at most `80 (β+1)(⌊log₂ β⌋+1)²` counted steps
(SO's unit), a list `Π` of points with `1 ≤ p < q ≤ β` such that
`(j−i) − LIS(π[i+1..j]) = #{(p,q) ∈ Π : p ≥ i+1, q ≤ j}` for `0 ≤ i ≤ j ≤ β`; `|Π| = β − LIS(π)`;
and every multiset of points `1 ≤ p ≤ q ≤ β` with that identity is a permutation of `Π`. -/
theorem theorem_12_2 (π : List ℕ) (hπ : π.Perm (List.range π.length)) :
    (∀ i j, i ≤ j → j ≤ π.length →
      (j - i) - lis (sub π i j) = domCnt (t12Pi (permArr π)).1 i j) ∧
    (t12Pi (permArr π)).1.length = π.length - lis (sub π 0 π.length) ∧
    (∀ x ∈ (t12Pi (permArr π)).1, 1 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ π.length) ∧
    (∀ Q : List (ℕ × ℕ), (∀ x ∈ Q, 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ π.length) →
      (∀ i j, i ≤ j → j ≤ π.length → (j - i) - lis (sub π i j) = domCnt Q i j) →
      Q.Perm (t12Pi (permArr π)).1) ∧
    (t12Pi (permArr π)).2 ≤ 80 * (π.length + 1) * (Nat.log 2 π.length + 1) ^ 2 :=
  ⟨fun i j hij hj => t12_identity π hπ i j hij hj, t12_card π hπ, (t12_support π).1,
    fun Q hQs hQ => t12_unique π Q hQs hQ, (t12_cost π).1⟩

end RangeLIS
