import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The zone identity (Theorem Z), abstract arithmetic core

No registry id yet. Prose: `research/2026-11-10-delete-phase-product/PROOF.md` §2, Theorem Z,
Steps 2, 3 and 4.

**What this file is and is not.** It is the part of Theorem Z that is pure order and integer
arithmetic, with no arrays, chains or kernels in it. The data are abstract:

* `q : ℕ` and a strictly increasing `r : ℕ → ℤ` on the indices `0..q` (`r 0` plays the cut `K`,
  `r j` the `j`-th column of `c` whose `λ` is at most `K`);
* `Q : ℕ → ℤ → ℤ` (`Q j b` plays `C_u(r_j, b]`), constrained only for `b ≥ r j`, with the two
  properties `ZoneHyp.mono` and `ZoneHyp.monge` that F1 gives for a capped window matrix;
* a row vector `g : ℕ → ℤ` (plays `g_a(j) = #{i ≤ j : λ_i ≤ a}`).

**Not in this file** (the bridge from an actual array, none of it formalised): Step 1 of the
proof (that the split point can be taken at some `r_j`, and that `C_c(a,m] − C_c(a,K]` has the
form `g`, which is the kernel fact F2); that `C_u` restricted to the rows `r_j` satisfies
`ZoneHyp` (`capWin_monge` and `winD_mono` in `RangeLIS/Monge.lean` are the relevant existing
facts; keys there are `WithBot Key`, here they are `ℤ`); and the reading `g_a(j) − j =
−#{i ≤ j : λ_i > a}` of Step 4. Nothing here says anything about running time.

The envelope `zoneG r Q j b` is defined by the recursion the algorithm uses; `zoneG_isGreatest`
says that for `b ≥ r 0` it is the maximum of `i + Q i b` over `i ≤ j` with `r i ≤ b`, which is
PROOF.md's definition of `G_j(b)`. For `b < r 0` it is `Q 0 b` (the recursion's base case) and
means nothing.

Statement-level definitions (trusted surface, added 2026-11-10, NEEDS REVIEW): `zoneG`,
`ZoneHyp`, `zoneIdx`.
-/

namespace RangeLIS

/-- The envelope `G_j(b)` of PROOF.md Step 2, by the recursion of Step 3: `G_0(b) = Q(0,b)`;
`G_{j+1}(b) = max(G_j(b), (j+1) + Q(j+1,b))` if `r_{j+1} ≤ b`, and `G_j(b)` otherwise. -/
def zoneG (r : ℕ → ℤ) (Q : ℕ → ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, b => Q 0 b
  | j + 1, b =>
    if r (j + 1) ≤ b then max (zoneG r Q j b) (((j + 1 : ℕ) : ℤ) + Q (j + 1) b)
    else zoneG r Q j b

/-- The hypotheses on the rows `r_0 < … < r_q` and on `Q(j,b)` (which plays `C_u(r_j, b]`).
`Q j b` is constrained only for `b ≥ r j`. -/
structure ZoneHyp (q : ℕ) (r : ℕ → ℤ) (Q : ℕ → ℤ → ℤ) : Prop where
  /-- `r` is strictly increasing on `0..q`. -/
  strict : ∀ i j, i < j → j ≤ q → r i < r j
  /-- A later row has a smaller window: `C_u(r_{j+1}, b] ≤ C_u(r_j, b]`. -/
  mono : ∀ j, j < q → ∀ b, r (j + 1) ≤ b → Q (j + 1) b ≤ Q j b
  /-- F1 on `r_i ≤ r_j ≤ b ≤ b'`: `Q(j,b') − Q(i,b') ≥ Q(j,b) − Q(i,b)`. -/
  monge : ∀ i j, i ≤ j → j ≤ q → ∀ b b', r j ≤ b → b ≤ b' → Q j b - Q i b ≤ Q j b' - Q i b'

/-- `J(b)`: the indices `j ≤ q` with `r j ≤ b`. -/
def zoneIdx (q : ℕ) (r : ℕ → ℤ) (b : ℤ) : Finset ℕ := (Finset.range (q + 1)).filter (fun j => r j ≤ b)

variable {q : ℕ} {r : ℕ → ℤ} {Q : ℕ → ℤ → ℤ} {g : ℕ → ℤ}

theorem mem_zoneIdx {j : ℕ} {b : ℤ} : j ∈ zoneIdx q r b ↔ j ≤ q ∧ r j ≤ b := by
  simp [zoneIdx, Nat.lt_succ_iff]

theorem zoneIdx_nonempty {b : ℤ} (hb : r 0 ≤ b) : (zoneIdx q r b).Nonempty :=
  ⟨0, mem_zoneIdx.2 ⟨Nat.zero_le q, hb⟩⟩

theorem zoneG_zero (r : ℕ → ℤ) (Q : ℕ → ℤ → ℤ) (b : ℤ) : zoneG r Q 0 b = Q 0 b := rfl

theorem zoneG_succ_of_le {j : ℕ} {b : ℤ} (h : r (j + 1) ≤ b) :
    zoneG r Q (j + 1) b = max (zoneG r Q j b) (((j + 1 : ℕ) : ℤ) + Q (j + 1) b) := by
  simp [zoneG, h]

theorem zoneG_succ_of_lt {j : ℕ} {b : ℤ} (h : b < r (j + 1)) :
    zoneG r Q (j + 1) b = zoneG r Q j b := by
  simp [zoneG, not_le.2 h]

/-- Every candidate is below the envelope. -/
theorem zoneG_ge (r : ℕ → ℤ) (Q : ℕ → ℤ → ℤ) {i j : ℕ} {b : ℤ} (hij : i ≤ j) (hb : r i ≤ b) :
    (i : ℤ) + Q i b ≤ zoneG r Q j b := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [zoneG_zero]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have h1 := ih (by omega)
      rcases le_or_gt (r (j + 1)) b with h2 | h2
      · rw [zoneG_succ_of_le h2]
        exact h1.trans (le_max_left _ _)
      · rw [zoneG_succ_of_lt h2]
        exact h1
    · obtain rfl : i = j + 1 := by omega
      rw [zoneG_succ_of_le hb]
      exact le_max_right _ _

/-- The envelope is attained by a candidate (for `b ≥ r 0`). -/
theorem zoneG_attained (r : ℕ → ℤ) (Q : ℕ → ℤ → ℤ) (j : ℕ) {b : ℤ} (hb : r 0 ≤ b) :
    ∃ i, i ≤ j ∧ r i ≤ b ∧ zoneG r Q j b = (i : ℤ) + Q i b := by
  induction j with
  | zero => exact ⟨0, le_rfl, hb, by simp [zoneG_zero]⟩
  | succ j ih =>
    obtain ⟨i, hi, hri, he⟩ := ih
    rcases le_or_gt (r (j + 1)) b with h2 | h2
    · rw [zoneG_succ_of_le h2]
      rcases le_total (zoneG r Q j b) (((j + 1 : ℕ) : ℤ) + Q (j + 1) b) with h3 | h3
      · exact ⟨j + 1, le_rfl, h2, max_eq_right h3⟩
      · exact ⟨i, by omega, hri, by rw [max_eq_left h3, he]⟩
    · rw [zoneG_succ_of_lt h2]
      exact ⟨i, by omega, hri, he⟩

/-- **The recursion computes PROOF.md's `G_j(b)`** (Step 2's definition): for `b ≥ r 0`,
`zoneG r Q j b` is the greatest of the values `i + Q i b` over `i ≤ j` with `r i ≤ b`. -/
theorem zoneG_isGreatest (r : ℕ → ℤ) (Q : ℕ → ℤ → ℤ) (j : ℕ) {b : ℤ} (hb : r 0 ≤ b) :
    IsGreatest {x : ℤ | ∃ i, i ≤ j ∧ r i ≤ b ∧ x = (i : ℤ) + Q i b} (zoneG r Q j b) := by
  refine ⟨zoneG_attained r Q j hb, ?_⟩
  rintro x ⟨i, hi, hri, rfl⟩
  exact zoneG_ge r Q hi hri

/-- **PROOF.md Step 3, first half** (`G_j − G_{j−1} ∈ {0,1}`): one more row raises the envelope
by `0` or `1`. Holds for every `b` (for `b < r (j+1)` the two are equal). -/
theorem zone_step (H : ZoneHyp q r Q) {j : ℕ} (hj : j < q) (b : ℤ) :
    zoneG r Q j b ≤ zoneG r Q (j + 1) b ∧ zoneG r Q (j + 1) b ≤ zoneG r Q j b + 1 := by
  rcases le_or_gt (r (j + 1)) b with h | h
  · rw [zoneG_succ_of_le h]
    refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
    have h1 := H.mono j hj b h
    have h2 := zoneG_ge r Q (le_refl j) ((H.strict j (j + 1) (by omega) (by omega)).le.trans h)
    push_cast
    linarith
  · rw [zoneG_succ_of_lt h]
    exact ⟨le_rfl, by linarith⟩

/-- Below `r (j+1)` the row `j+1` does not raise the envelope (so a threshold `D_{j+1}` is at
least `r_{j+1}`; used in PROOF.md Step 4). -/
theorem zone_no_step_below {j : ℕ} {b : ℤ} (h : b < r (j + 1)) :
    zoneG r Q (j + 1) b ≠ zoneG r Q j b + 1 := by
  rw [zoneG_succ_of_lt h]
  omega

/-- **PROOF.md Step 3, second half** (the predicate is monotone in `b`): if row `j+1` raises
the envelope at `b ≥ r (j+1)`, it raises it at every `b' ≥ b`. This is what makes
"`D_{j+1}` = least `b` at which the row raises the envelope" a threshold. -/
theorem zone_step_mono (H : ZoneHyp q r Q) {j : ℕ} (hj : j < q) {b b' : ℤ}
    (hb : r (j + 1) ≤ b) (hbb : b ≤ b') (h : zoneG r Q (j + 1) b = zoneG r Q j b + 1) :
    zoneG r Q (j + 1) b' = zoneG r Q j b' + 1 := by
  have hr0 : r 0 ≤ b' :=
    ((H.strict 0 (j + 1) (by omega) (by omega)).le.trans hb).trans hbb
  rw [zoneG_succ_of_le hb] at h
  have hnew : ((j + 1 : ℕ) : ℤ) + Q (j + 1) b = zoneG r Q j b + 1 := by
    rcases le_total (zoneG r Q j b) (((j + 1 : ℕ) : ℤ) + Q (j + 1) b) with h1 | h1
    · rwa [max_eq_right h1] at h
    · rw [max_eq_left h1] at h
      linarith
  obtain ⟨i, hi, -, he⟩ := zoneG_attained r Q j hr0
  have hgi := zoneG_ge r Q (b := b) hi
    ((H.strict i (j + 1) (by omega) (by omega)).le.trans hb)
  have hm := H.monge i (j + 1) (by omega) (by omega) b b' hb hbb
  have hup := (zone_step H hj b').2
  have hlow := zoneG_ge r Q (le_refl (j + 1)) (hb.trans hbb)
  linarith

/-- `g` rises by at most one per index, so by at most `j − i` from `i` to `j`. -/
theorem zone_g_lip (hg : ∀ j, j < q → g (j + 1) ≤ g j + 1) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ q) : g j - g i ≤ (j : ℤ) - (i : ℤ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have h1 := ih (by omega)
    have h2 := hg k (by omega)
    push_cast
    linarith

/-- **PROOF.md Step 2 (envelope).** For `b ≥ r 0`, with `J(b)` the indices `j ≤ q` with
`r j ≤ b`:
`max_{j ∈ J(b)} (g j + Q j b) = max_{j ∈ J(b)} (g j − j + G_j(b))`.
Only `g (j+1) ≤ g j + 1` is used: neither `g 0 = 0`, nor `g j ≤ g (j+1)`, nor any property of
`r` or `Q` (`ZoneHyp` is not assumed). -/
theorem zone_envelope (hg : ∀ j, j < q → g (j + 1) ≤ g j + 1) {b : ℤ} (hb : r 0 ≤ b) :
    (zoneIdx q r b).sup' (zoneIdx_nonempty hb) (fun j => g j + Q j b) =
      (zoneIdx q r b).sup' (zoneIdx_nonempty hb) (fun j => g j - (j : ℤ) + zoneG r Q j b) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    refine le_trans ?_ (Finset.le_sup' (fun j => g j - (j : ℤ) + zoneG r Q j b) hj)
    have := zoneG_ge r Q (le_refl j) (mem_zoneIdx.1 hj).2
    linarith
  · apply Finset.sup'_le
    intro j hj
    obtain ⟨i, hi, hri, he⟩ := zoneG_attained r Q j hb
    have hjq := (mem_zoneIdx.1 hj).1
    refine le_trans ?_ (Finset.le_sup' (fun j => g j + Q j b)
      (mem_zoneIdx.2 ⟨by omega, hri⟩))
    have := zone_g_lip hg hi hjq
    linarith

/-- **PROOF.md Step 4, the extension of the maximum to all `j ≤ q`.** An index whose row is
above `b` contributes nothing new: the maximum of `g j − j + G_j(b)` over all `j ≤ q` equals
the maximum over `J(b)`. (Again only `g (j+1) ≤ g j + 1` is used.) -/
theorem zone_envelope_all (hg : ∀ j, j < q → g (j + 1) ≤ g j + 1) {b : ℤ} (hb : r 0 ≤ b) :
    (Finset.range (q + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos q)⟩
        (fun j => g j - (j : ℤ) + zoneG r Q j b) =
      (zoneIdx q r b).sup' (zoneIdx_nonempty hb) (fun j => g j - (j : ℤ) + zoneG r Q j b) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    have hjq : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have key : ∀ j, j ≤ q → ∃ i ∈ zoneIdx q r b,
        g j - (j : ℤ) + zoneG r Q j b ≤ g i - (i : ℤ) + zoneG r Q i b := by
      intro j
      induction j with
      | zero => exact fun h => ⟨0, mem_zoneIdx.2 ⟨h, hb⟩, le_rfl⟩
      | succ j ih =>
        intro h
        rcases le_or_gt (r (j + 1)) b with h2 | h2
        · exact ⟨j + 1, mem_zoneIdx.2 ⟨h, h2⟩, le_rfl⟩
        · obtain ⟨i, hi, hle⟩ := ih (by omega)
          refine ⟨i, hi, le_trans ?_ hle⟩
          have := hg j (by omega)
          rw [zoneG_succ_of_lt h2]
          push_cast
          linarith
    obtain ⟨i, hi, hle⟩ := key j hjq
    exact hle.trans (Finset.le_sup' (fun j => g j - (j : ℤ) + zoneG r Q j b) hi)
  · apply Finset.sup'_le
    intro j hj
    exact Finset.le_sup' (fun j => g j - (j : ℤ) + zoneG r Q j b)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 (mem_zoneIdx.1 hj).1))

/-- **PROOF.md Step 3, the counting form** (`G_j(b) = C_u(K,b] + #{i ≤ j : D_i ≤ b}`). If
`D (j+1)` is a threshold for "row `j+1` raises the envelope at `b`" (for every `j < q` and
`b ≥ r 0`), then for `j ≤ q` and `b ≥ r 0` the envelope is `Q 0 b` plus the number of
`i ∈ [1, j]` with `D i ≤ b`. -/
theorem zone_count (H : ZoneHyp q r Q) (D : ℕ → WithTop ℤ)
    (hD : ∀ j, j < q → ∀ b, r 0 ≤ b →
      (zoneG r Q (j + 1) b = zoneG r Q j b + 1 ↔ D (j + 1) ≤ (b : WithTop ℤ)))
    {j : ℕ} (hj : j ≤ q) {b : ℤ} (hb : r 0 ≤ b) :
    zoneG r Q j b =
      Q 0 b + (((Finset.Icc 1 j).filter (fun i => D i ≤ (b : WithTop ℤ))).card : ℤ) := by
  induction j with
  | zero => simp [zoneG_zero]
  | succ j ih =>
    have ih' := ih (by omega)
    have hs := zone_step H (show j < q by omega) b
    have hd := hD j (by omega) b hb
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : j + 1 ∉ (Finset.Icc 1 j).filter (fun i => D i ≤ (b : WithTop ℤ)) := by
      simp
    rw [hIcc, Finset.filter_insert]
    by_cases hc : D (j + 1) ≤ (b : WithTop ℤ)
    · simp only [hc, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnot]
      have := hd.2 hc
      push_cast
      linarith
    · simp only [hc, ↓reduceIte]
      have hne : zoneG r Q (j + 1) b ≠ zoneG r Q j b + 1 := fun h => hc (hd.1 h)
      have : zoneG r Q (j + 1) b = zoneG r Q j b := by omega
      linarith

/-- **The thresholds exist** (PROOF.md Step 3: "`D_j` the least `b ≥ r_j` satisfying the
predicate", `⊤` if none). Follows from `zone_step_mono` and `zone_no_step_below`. The
equivalence holds for every `b`, not only `b ≥ r 0`. -/
theorem zone_threshold_exists (H : ZoneHyp q r Q) :
    ∃ D : ℕ → WithTop ℤ, ∀ j, j < q → ∀ b : ℤ,
      (zoneG r Q (j + 1) b = zoneG r Q j b + 1 ↔ D (j + 1) ≤ (b : WithTop ℤ)) := by
  classical
  have key : ∀ j, j < q → ∃ d : WithTop ℤ, ∀ b : ℤ,
      (zoneG r Q (j + 1) b = zoneG r Q j b + 1 ↔ d ≤ (b : WithTop ℤ)) := by
    intro j hj
    have hbelow : ∀ z : ℤ, zoneG r Q (j + 1) z = zoneG r Q j z + 1 → r (j + 1) ≤ z := by
      intro z hz
      by_contra hlt
      exact zone_no_step_below (not_le.1 hlt) hz
    by_cases hex : ∃ b, zoneG r Q (j + 1) b = zoneG r Q j b + 1
    · obtain ⟨d, hd, hmin⟩ := Int.exists_least_of_bdd
        (P := fun b => zoneG r Q (j + 1) b = zoneG r Q j b + 1) ⟨r (j + 1), hbelow⟩ hex
      exact ⟨(d : WithTop ℤ), fun b => ⟨fun h => WithTop.coe_le_coe.2 (hmin b h),
        fun h => zone_step_mono H hj (hbelow d hd) (WithTop.coe_le_coe.1 h) hd⟩⟩
    · exact ⟨⊤, fun b => ⟨fun h => (hex ⟨b, h⟩).elim, fun h => absurd h (by simp)⟩⟩
  choose! D hD using key
  exact ⟨fun j => D (j - 1), fun j hj b => by simpa using hD j hj b⟩

/-- **Theorem Z, abstract form** (Steps 2–4 together): for `b ≥ r 0` and thresholds `D` as in
`zone_count`,
`max_{j ∈ J(b)} (g j + Q j b) = max_{j ≤ q} (Q 0 b + (g j − j + #{i ∈ [1,j] : D i ≤ b}))`.
With `g = g_a`, `g j − j = −#{i ≤ j : λ_i > a}` and `Q 0 b = C_u(K,b]` this is the right side
of (Z) minus `C_c(a,K]`; that reading and Step 1 are not formalised. -/
theorem zone_identity (H : ZoneHyp q r Q) (hg : ∀ j, j < q → g (j + 1) ≤ g j + 1)
    (D : ℕ → WithTop ℤ)
    (hD : ∀ j, j < q → ∀ b, r 0 ≤ b →
      (zoneG r Q (j + 1) b = zoneG r Q j b + 1 ↔ D (j + 1) ≤ (b : WithTop ℤ)))
    {b : ℤ} (hb : r 0 ≤ b) :
    (zoneIdx q r b).sup' (zoneIdx_nonempty hb) (fun j => g j + Q j b) =
      (Finset.range (q + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos q)⟩
        (fun j => Q 0 b + (g j - (j : ℤ) +
          (((Finset.Icc 1 j).filter (fun i => D i ≤ (b : WithTop ℤ))).card : ℤ))) := by
  rw [zone_envelope hg hb, ← zone_envelope_all hg hb]
  apply Finset.sup'_congr _ rfl
  intro j hj
  rw [zone_count H D hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hb]
  ring

/-! ### Sanity: the hypotheses are satisfiable, the envelope does step, and Monge is needed

Instance: `q = 3`, rows `r j = 2j`, `Q j b = min 2 (b − 2j)` (a window capped at 2 over a
long increasing run). Between consecutive rows `Q` drops by 2, so the restricted matrix is not
unit-Monge (the situation the remark after Theorem Z describes); row 1 raises the envelope
from `b = 4 > r 1 = 2` on. -/

example : ZoneHyp 3 (fun j => 2 * (j : ℤ)) (fun j b => min 2 (b - 2 * (j : ℤ))) where
  strict := by intro i j hij _; omega
  mono := by intro j _ b hb; omega
  monge := by intro i j hij _ b b' hb hbb; omega

example :
    (List.range 7).map (fun b => zoneG (fun j => 2 * (j : ℤ)) (fun j b => min 2 (b - 2 * (j : ℤ)))
      1 (b : ℤ) - zoneG (fun j => 2 * (j : ℤ)) (fun j b => min 2 (b - 2 * (j : ℤ))) 0 (b : ℤ)) =
      [0, 0, 0, 0, 1, 1, 1] := by
  decide

/-- Mutant: without `monge` the step is not monotone in `b`. Rows `r = (0, 1)`, `Q 0 b = b`,
`Q 1 b = 1`: `strict` and `mono` hold, row 1 raises the envelope at `b = 1` and not at
`b = 2`. So `zone_step_mono` needs `ZoneHyp.monge`. -/
example :
    let r : ℕ → ℤ := fun j => (j : ℤ)
    let Q : ℕ → ℤ → ℤ := fun j b => if j = 0 then b else 1
    (r 0 < r 1) ∧ (∀ b, r 1 ≤ b → Q 1 b ≤ Q 0 b) ∧
      zoneG r Q 1 1 = zoneG r Q 0 1 + 1 ∧ zoneG r Q 1 2 ≠ zoneG r Q 0 2 + 1 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro b hb
  simpa using hb

end RangeLIS
