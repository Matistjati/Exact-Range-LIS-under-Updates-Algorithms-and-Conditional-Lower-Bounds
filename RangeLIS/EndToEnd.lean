import RangeLIS.InstanceRun

/-!
# End to end: basket copies → Q7 → Q7d → the combiner Q5 (review AGENT_REVIEW3 SF-D)

Adapted from AGENT_REVIEW3's `Compose.lean`, `EndToEnd.lean`, `Edits.lean`. A deterministic
stand-in for RESULT's randomness: all `w` residues instead of a random good residue with
`O(log)` copies, and `2g < w` instead of `g ≤ w/12`. Probability stays out of scope.

Statement-level definitions (trusted surface, added 2026-11-09, session 4, NEEDS REVIEW):
`opsL`, `maxRes`, `pv`.
-/

namespace RangeLIS

open RangeLIS.Basket

/-- The ops fed to the left-instance copy (`left_instance_exact`'s translation). -/
def opsL (n z : ℕ) (v : ℤ) (ops : List (ℕ × Option ℤ)) : List (ℕ × Option ℤ) :=
  ((ops.map (maskOpL z v)).filter (fun po => po.1 < n)).map (revOp n)

/-- The maximum over all `w` residues of the prefix answer through `r`. -/
def maxRes (a₀ : Arr) (w : ℕ) (ops : List (ℕ × Option ℤ)) (r : ℕ) : ℕ :=
  ((List.range w).map (fun res => answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r)).foldr max 0

/-- The pivot value at the instance build time. -/
def pv (a₀ : Arr) (z : ℕ) : ℤ := (get a₀ z).getD 0

/-- **SF-D** Q7a through the right instance: every answer is `≤ R_z(r)` of the current
array (what Q5b `combine_le` consumes). -/
theorem right_instance_le (a₀ : Arr) (z : ℕ) (v : ℤ) (w res r : ℕ)
    (ops : List (ℕ × Option ℤ)) :
    answer ⟨maskR a₀ z v, w, res⟩ (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1 r ≤
      rightLis (opsApply a₀ ops) v z r := by
  have := answer_le ⟨maskR a₀ z v, w, res⟩
    (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).1 r
  rwa [run_maskR, ← rightLis_eq_mask] at this

/-- **SF-D** Q7a through the left instance: every answer is `≤ P_z(l)` (`l < n`). -/
theorem left_instance_le (a₀ : Arr) (z : ℕ) (v : ℤ) (w res l : ℕ)
    (ops : List (ℕ × Option ℤ)) (hl : l < a₀.length) :
    answer ⟨revNeg (maskL a₀ z v), w, res⟩
        (runI ⟨revNeg (maskL a₀ z v), w, res⟩ (opsL a₀.length z v ops)).1 (a₀.length - 1 - l) ≤
      leftLis (opsApply a₀ ops) v l z := by
  have := answer_le ⟨revNeg (maskL a₀ z v), w, res⟩
    (runI ⟨revNeg (maskL a₀ z v), w, res⟩ (opsL a₀.length z v ops)).1 (a₀.length - 1 - l)
  rw [opsL, run_maskL] at this
  rwa [leftLis_eq_revNeg _ v l z (by rw [length_opsApply]; exact hl), length_opsApply]

theorem maxRes_le (a₀ : Arr) (w : ℕ) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    maxRes a₀ w ops r ≤ rangeLis (runI ⟨a₀, w, 0⟩ ops).1.arr 0 r := by
  apply foldr_max_le
  intro x hx
  obtain ⟨res, -, rfl⟩ := List.mem_map.1 hx
  have := answer_le ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r
  rwa [(run_indep a₀ w res w 0 ops).1] at this

/-- **SF-D** Q7a + Q7d: if `2g < w`, the maximum over all residues of a prefix answer is the
current prefix LIS. -/
theorem maxRes_exact (a₀ : Arr) (w : ℕ) (ops : List (ℕ × Option ℤ)) (r : ℕ)
    (hw : 2 * (runI ⟨a₀, w, 0⟩ ops).2 < w) :
    maxRes a₀ w ops r = rangeLis (runI ⟨a₀, w, 0⟩ ops).1.arr 0 r := by
  apply le_antisymm (maxRes_le a₀ w ops r)
  have hb := bad_residues_le a₀ w ops r
  obtain ⟨res, hres, hgood⟩ : ∃ res ∈ Finset.range w,
      ¬ (answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
          rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r) := by
    by_contra hall
    push Not at hall
    have : (Finset.range w).filter (fun res =>
        answer ⟨a₀, w, res⟩ (runI ⟨a₀, w, res⟩ ops).1 r ≠
          rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r) = Finset.range w :=
      Finset.filter_true_of_mem hall
    rw [this, Finset.card_range] at hb
    omega
  push Not at hgood
  have e : rangeLis (runI ⟨a₀, w, res⟩ ops).1.arr 0 r =
      rangeLis (runI ⟨a₀, w, 0⟩ ops).1.arr 0 r := by
    rw [(run_indep a₀ w res w 0 ops).1]
  rw [← e, ← hgood]
  exact le_foldr_max_nat (List.mem_map.2 ⟨res, List.mem_range.2 (Finset.mem_range.1 hres), rfl⟩)

/-- An op sequence that never touches `z` keeps `A[z]` (the run-level form of `get_set_ne`). -/
theorem get_opsApply_avoid (z : ℕ) : ∀ (ops : List (ℕ × Option ℤ)) (a : Arr),
    (∀ po ∈ ops, po.1 ≠ z) → get (opsApply a ops) z = get a z := by
  intro ops
  induction ops with
  | nil => intro a _; rfl
  | cons op ops ih =>
    intro a h
    simp only [opsApply, List.foldl_cons] at ih ⊢
    rw [ih _ (fun po hpo => h po (by simp [hpo])),
      get_set_ne a op.1 z op.2 (h op (by simp))]

/-- **SF-D, end to end.** For sampled pivots that no op touched (otherwise RESULT rebuilds
their instances), with `2g < w` on every instance copy and RESULT's premise
(`LIS ≤ τ` or `S` meets a maximum chain), the combiner fed the maxima over residues of the
instance copies' answers is the exact range LIS of the current array. -/
theorem end_to_end (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (w τ l r : ℕ) (S : Finset ℕ)
    (hl : l < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z)
    (hwR : ∀ z ∈ S, 2 * (runI ⟨maskR a₀ z (pv a₀ z), w, 0⟩
      (ops.map (maskOpR z (pv a₀ z)))).2 < w)
    (hwL : ∀ z ∈ S, 2 * (runI ⟨revNeg (maskL a₀ z (pv a₀ z)), w, 0⟩
      (opsL a₀.length z (pv a₀ z) ops)).2 < w)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (min (rangeLis (opsApply a₀ ops) l r) τ) S (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL a₀ z (pv a₀ z))) w (opsL a₀.length z (pv a₀ z) ops)
          (a₀.length - 1 - l) + 1 +
        maxRes (maskR a₀ z (pv a₀ z)) w (ops.map (maskOpR z (pv a₀ z))) r) =
      rangeLis (opsApply a₀ ops) l r := by
  have hpv : ∀ z ∈ S, ∀ v, get (opsApply a₀ ops) z = some v → pv a₀ z = v := by
    intro z hz v hv
    rw [get_opsApply_avoid z ops a₀ (havoid z hz)] at hv
    simp [pv, hv]
  refine combine_exact τ (opsApply a₀ ops) l r S _ _ (fun z hz v _ _ hv => ?_)
    (fun z hz v _ _ hv => ?_) h
  · rw [maxRes_exact _ _ _ _ (hwL z hz), opsL, runI, run_maskL, hpv z hz v hv,
      leftLis_eq_revNeg _ v l z (by rw [length_opsApply]; exact hl), length_opsApply]
  · rw [maxRes_exact _ _ _ _ (hwR z hz), runI, run_maskR, hpv z hz v hv, rightLis_eq_mask]

/-! ### Edit counts of the instance copies -/

/-- Edits of an op sequence under the plain array semantics (deletion + insertion phases);
proof-only. -/
def editsA : Arr → List (ℕ × Option ℤ) → ℕ
  | _, [] => 0
  | a, (p, o) :: ops =>
    (if (get a p).isSome then 1 else 0) + (if o.isSome then 1 else 0) + editsA (a.set p o) ops

theorem assign_snd (P : Par) (s : St) (p : ℕ) (o : Option ℤ) :
    (assign P s p o).2 =
      (if (get s.arr p).isSome then 1 else 0) + (if o.isSome then 1 else 0) := by
  by_cases h : (get s.arr p).isSome <;> cases o <;> simp [assign, h]

theorem run_snd (P : Par) (ops : List (ℕ × Option ℤ)) : ∀ s : St,
    (run P s ops).2 = editsA s.arr ops := by
  induction ops with
  | nil => intro s; rfl
  | cons op ops ih =>
    intro s; obtain ⟨p, o⟩ := op
    simp only [run, editsA]
    rw [ih, assign_snd, assign_arr]

theorem editsA_maskR (z : ℕ) (v : ℤ) (ops : List (ℕ × Option ℤ)) : ∀ a : Arr,
    editsA (maskR a z v) (ops.map (maskOpR z v)) ≤ editsA a ops := by
  induction ops with
  | nil => intro a; simp [editsA]
  | cons op ops ih =>
    intro a; obtain ⟨p, o⟩ := op
    simp only [List.map_cons, maskOpR, editsA]
    have h := ih (a.set p o)
    rw [maskR_set] at h
    have h1 : (if (get (maskR a z v) p).isSome then 1 else 0) ≤
        (if (get a p).isSome then 1 else 0) := by
      rw [get_maskR]
      split_ifs with h2 h3 h3 <;> simp_all [Option.isSome_filter]
    have h2 : (if (if z < p then o.filter (fun y => decide (v < y)) else none).isSome
        then 1 else 0) ≤ (if o.isSome then 1 else 0) := by
      cases o <;> split_ifs <;> simp_all
    omega

/-- **SF-D** The right-instance copy's edit count is at most the edit count of the same ops
on the full array (links RESULT's epoch counter to `hwR`). -/
theorem g_maskR_le (a₀ : Arr) (z : ℕ) (v : ℤ) (w res : ℕ) (ops : List (ℕ × Option ℤ)) :
    (runI ⟨maskR a₀ z v, w, res⟩ (ops.map (maskOpR z v))).2 ≤ (runI ⟨a₀, w, res⟩ ops).2 := by
  rw [runI, runI, run_snd, run_snd]
  exact editsA_maskR z v ops a₀

theorem get_revNeg (b : Arr) (p : ℕ) (hp : p < b.length) :
    get (revNeg b) (b.length - 1 - p) = (get b p).map Neg.neg := by
  unfold get revNeg
  rw [List.getElem?_map, List.getElem?_reverse (by omega),
    show b.length - 1 - (b.length - 1 - p) = p by omega]
  rcases b[p]? with _ | o
  · rfl
  · cases o <;> rfl

theorem editsA_maskL (z : ℕ) (v : ℤ) (ops : List (ℕ × Option ℤ)) : ∀ a : Arr,
    editsA (revNeg (maskL a z v)) (opsL a.length z v ops) ≤ editsA a ops := by
  induction ops with
  | nil => intro a; simp [editsA, opsL]
  | cons op ops ih =>
    intro a; obtain ⟨p, o⟩ := op
    have hlen := length_masks a z v
    by_cases hp : p < a.length
    · have hops : opsL a.length z v ((p, o) :: ops) =
          (a.length - 1 - p, (if p < z then o.filter (fun y => decide (y < v)) else none).map
            Neg.neg) :: opsL a.length z v ops := by
        simp [opsL, maskOpL, hp, revOp]
      rw [hops]
      simp only [editsA]
      have h := ih (a.set p o)
      rw [List.length_set, maskL_set, revNeg_set _ p _ (by rw [hlen.2.1]; exact hp),
        hlen.2.1] at h
      have hg := get_revNeg (maskL a z v) p (by rw [hlen.2.1]; exact hp)
      rw [hlen.2.1] at hg
      rw [hg]
      have h1 : (if ((get (maskL a z v) p).map Neg.neg).isSome then 1 else 0) ≤
          (if (get a p).isSome then 1 else 0) := by
        rw [get_maskL]
        split_ifs with h2 h3 h3 <;> simp_all [Option.isSome_filter]
      have h2 : (if ((if p < z then o.filter (fun y => decide (y < v)) else none).map
          Neg.neg).isSome then 1 else 0) ≤ (if o.isSome then 1 else 0) := by
        cases o <;> split_ifs <;> simp_all
      omega
    · have hops : opsL a.length z v ((p, o) :: ops) = opsL a.length z v ops := by
        simp [opsL, maskOpL, hp]
      rw [hops]
      simp only [editsA]
      rw [List.set_eq_of_length_le (by omega)]
      have := ih a
      omega

/-- **SF-D** The left-instance copy's edit count is at most the edit count of the same ops on
the full array. -/
theorem g_maskL_le (a₀ : Arr) (z : ℕ) (v : ℤ) (w res : ℕ) (ops : List (ℕ × Option ℤ)) :
    (runI ⟨revNeg (maskL a₀ z v), w, res⟩ (opsL a₀.length z v ops)).2 ≤
      (runI ⟨a₀, w, res⟩ ops).2 := by
  rw [runI, runI, run_snd, run_snd]
  exact editsA_maskL z v ops a₀

/-- **SF-E (AGENT_REVIEW4)** `end_to_end` with a separate base array and op suffix per
pivot, as when RESULT §4 rebuilds a hit pivot's instances, or §3 rebuilds a copy after its
edit budget. `hcur` says every pivot's base, replayed through its own ops, is the current
array. `end_to_end` is the special case of one common base. Proof from review 4's witness
(`review4_witnesses/EndToEndCheck.lean`). -/
theorem end_to_end_rebuild (cur : Arr) (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ))
    (w τ l r : ℕ) (S : Finset ℕ) (hl : l < cur.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = cur)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (hwR : ∀ z ∈ S, 2 * (runI ⟨maskR (base z) z (pv (base z) z), w, 0⟩
      ((opz z).map (maskOpR z (pv (base z) z)))).2 < w)
    (hwL : ∀ z ∈ S, 2 * (runI ⟨revNeg (maskL (base z) z (pv (base z) z)), w, 0⟩
      (opsL (base z).length z (pv (base z) z) (opz z))).2 < w)
    (h : rangeLis cur l r ≤ τ ∨ ∃ c, IsChain cur l r c ∧
      c.length = rangeLis cur l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (min (rangeLis cur l r) τ) S cur l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) =
      rangeLis cur l r := by
  have hpv : ∀ z ∈ S, ∀ v, get cur z = some v → pv (base z) z = v := by
    intro z hz v hv
    rw [← hcur z hz, get_opsApply_avoid z (opz z) (base z) (havoid z hz)] at hv
    simp [pv, hv]
  refine combine_exact τ cur l r S _ _ (fun z hz v _ _ hv => ?_) (fun z hz v _ _ hv => ?_) h
  · have hlb : l < (opsApply (base z) (opz z)).length := by rw [hcur z hz]; exact hl
    rw [← hcur z hz, maxRes_exact _ _ _ _ (hwL z hz), opsL, runI, run_maskL, hpv z hz v hv,
      leftLis_eq_revNeg _ v l z hlb, length_opsApply]
  · rw [maxRes_exact _ _ _ _ (hwR z hz), runI, run_maskR, hpv z hz v hv, hcur z hz,
      rightLis_eq_mask]

/-- **SF-E (AGENT_REVIEW4)** RESULT's single epoch counter suffices: `2 g < w` for the
full array's edit count discharges `end_to_end`'s per-instance budgets, via `g_maskR_le` and
`g_maskL_le`. From review 4's witness. -/
theorem end_to_end_global_g (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (w τ l r : ℕ) (S : Finset ℕ)
    (hl : l < a₀.length) (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z)
    (hw : 2 * (runI ⟨a₀, w, 0⟩ ops).2 < w)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (min (rangeLis (opsApply a₀ ops) l r) τ) S (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL a₀ z (pv a₀ z))) w (opsL a₀.length z (pv a₀ z) ops)
          (a₀.length - 1 - l) + 1 +
        maxRes (maskR a₀ z (pv a₀ z)) w (ops.map (maskOpR z (pv a₀ z))) r) =
      rangeLis (opsApply a₀ ops) l r :=
  end_to_end a₀ ops w τ l r S hl havoid
    (fun z _ => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (g_maskR_le a₀ z (pv a₀ z) w 0 ops)) hw)
    (fun z _ => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (g_maskL_le a₀ z (pv a₀ z) w 0 ops)) hw) h

end RangeLIS
