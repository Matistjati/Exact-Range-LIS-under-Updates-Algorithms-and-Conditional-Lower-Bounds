import RangeLIS.Kernel
import RangeLIS.ZoneIdentity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Theorem Z and Z′ on the grid

Prose: `research/2026-11-10-delete-phase-product/PROOF.md` §2. This file supplies what
`RangeLIS/ZoneIdentity.lean` left out: Step 1 (from F2, `kernel_cols_diff`), that `C_u` on the
rows `r_j` satisfies `ZoneHyp`, the reading of `g_a(j) − j`, and the identification of the
recursive `D_j` (`IsZoneD`) with the thresholds of `zone_threshold_exists`. Children are any two
`KWin` matrices on one grid (`RangeLIS/KernelGrid.lean` gives them for point lists; F3,
`gridC_split`, turns the two left sides below into a window of the parent).

Theorem Z′ is stated as Theorem Z for the key-reversed matrices (`krev`), with the roles of the
children swapped. That is not PROOF.md's formulation with `E_i` and `f_i`; the two are not
compared here.
-/

namespace RangeLIS

variable {N : ℕ} {Cc Cu : ℕ → ℕ → ℕ}

theorem zcols_pairwise (C : ℕ → ℕ → ℕ) (N K : ℕ) : (zcols C N K).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)

theorem mem_zcols {C : ℕ → ℕ → ℕ} {N K r : ℕ} :
    r ∈ zcols C N K ↔ K < r ∧ r ≤ N ∧ kLam C r ≤ K := by
  simp [zcols, Finset.mem_sort, and_assoc]

/-- `r_i` for `1 ≤ i ≤ q` is one of the columns. -/
theorem zr_eq_getElem {C : ℕ → ℕ → ℕ} {N K i : ℕ} (h1 : 1 ≤ i)
    (hi : i - 1 < (zcols C N K).length) : zr C N K i = (zcols C N K)[i - 1] := by
  simp [zr, show i ≠ 0 by omega, List.getElem?_eq_getElem hi]

theorem zr_mem {C : ℕ → ℕ → ℕ} {N K i : ℕ} (h1 : 1 ≤ i) (hq : i ≤ (zcols C N K).length) :
    K < zr C N K i ∧ zr C N K i ≤ N ∧ kLam C (zr C N K i) ≤ K := by
  have hi : i - 1 < (zcols C N K).length := by omega
  rw [zr_eq_getElem h1 hi]
  exact mem_zcols.1 (List.getElem_mem hi)

/-- Every column is some `r_i`. -/
theorem zr_surj {C : ℕ → ℕ → ℕ} {N K r : ℕ} (h : K < r ∧ r ≤ N ∧ kLam C r ≤ K) :
    ∃ i, 1 ≤ i ∧ i ≤ (zcols C N K).length ∧ zr C N K i = r := by
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 (mem_zcols.2 h)
  refine ⟨n + 1, by omega, by omega, ?_⟩
  rw [zr_eq_getElem (by omega) (by simpa using hn)]
  simpa using he

theorem zr_zero (C : ℕ → ℕ → ℕ) (N K : ℕ) : zr C N K 0 = K := by simp [zr]

/-- `r` is strictly increasing on `0..q`. -/
theorem zr_strict {C : ℕ → ℕ → ℕ} {N K i j : ℕ} (hij : i < j) (hq : j ≤ (zcols C N K).length) :
    zr C N K i < zr C N K j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zr_zero]; exact (zr_mem (by omega) hq).1
  · have hi' : i - 1 < (zcols C N K).length := by omega
    have hj' : j - 1 < (zcols C N K).length := by omega
    rw [zr_eq_getElem hi hi', zr_eq_getElem (by omega) hj']
    exact List.pairwise_iff_getElem.1 (zcols_pairwise C N K) _ _ hi' hj' (by omega)

theorem zr_mono {C : ℕ → ℕ → ℕ} {N K i j : ℕ} (hij : i ≤ j) (hq : j ≤ (zcols C N K).length) :
    zr C N K i ≤ zr C N K j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (zr_strict h hq).le
  · exact le_rfl

theorem zr_le {C : ℕ → ℕ → ℕ} {N K i : ℕ} (hK : K ≤ N) (hq : i ≤ (zcols C N K).length) :
    K ≤ zr C N K i ∧ zr C N K i ≤ N := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [zr_zero, hK]
  · have := zr_mem (C := C) (N := N) (K := K) hi hq; omega

/-- `q = C_c(K, N]`: there are at most `τ` columns `r_j` for a capped matrix. -/
theorem zcols_length (hc : KWin N Cc) {K : ℕ} (hK : K ≤ N) : (zcols Cc N K).length = Cc K N := by
  rw [zcols, Finset.length_sort, kernel_cut_cols_card hc hK]

/-- Left endpoint: a smaller window has a smaller value. -/
theorem kwin_left_anti {C : ℕ → ℕ → ℕ} (hC : KWin N C) {a a' b : ℕ} (h1 : a ≤ a') (h2 : a' ≤ b)
    (hb : b ≤ N) : C a' b ≤ C a b := by
  induction a', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ((hC.stepL k b (by omega) hb).1).trans (ih (by omega))

theorem zr_injOn {C : ℕ → ℕ → ℕ} {N K i j : ℕ} (hi : i ≤ (zcols C N K).length)
    (hj : j ≤ (zcols C N K).length) (h : zr C N K i = zr C N K j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (zr_strict hij hj).ne
  · rfl
  · exact absurd h (zr_strict hij hi).ne'

/-! ### The data of `ZoneHyp` on the grid -/

/-- The rows `r_j` as integer keys. -/
def zrz (Cc : ℕ → ℕ → ℕ) (N K : ℕ) : ℕ → ℤ := fun j => (zr Cc N K j : ℤ)

/-- `Q j b = C_u(r_j, b]`, with `b` clamped to `0..N` (only `b ≥ r_j` matters). -/
def zQ (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) : ℕ → ℤ → ℤ :=
  fun j b => (Cu (zr Cc N K j) (min b.toNat N) : ℤ)

/-- `g_a(j) = #{1 ≤ i ≤ j : λ(r_i) ≤ a}`. -/
def zg (Cc : ℕ → ℕ → ℕ) (N K a : ℕ) : ℕ → ℤ :=
  fun j => (((Finset.Icc 1 j).filter (fun i => kLam Cc (zr Cc N K i) ≤ a)).card : ℤ)

theorem zQ_nat (Cc Cu : ℕ → ℕ → ℕ) {N K b : ℕ} (hb : b ≤ N) (j : ℕ) :
    zQ Cc Cu N K j (b : ℤ) = (Cu (zr Cc N K j) b : ℤ) := by
  simp [zQ, min_eq_left hb]

theorem zoneHyp_grid (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) :
    ZoneHyp (zcols Cc N K).length (zrz Cc N K) (zQ Cc Cu N K) where
  strict := fun i j hij hj => by simp only [zrz]; exact_mod_cast zr_strict hij hj
  mono := by
    intro j hj b hb
    simp only [zrz, zQ] at *
    have h1 := zr_le (C := Cc) hK (show j + 1 ≤ (zcols Cc N K).length by omega)
    have h2 := zr_mono (C := Cc) (N := N) (K := K) (Nat.le_succ j) (show j + 1 ≤ _ by omega)
    exact_mod_cast kwin_left_anti hu h2 (show zr Cc N K (j + 1) ≤ min b.toNat N by omega)
      (min_le_right _ _)
  monge := by
    intro i j hij hj b b' hb hbb
    simp only [zrz, zQ] at *
    have h1 := zr_le (C := Cc) hK hj
    have h := hu.monge (zr Cc N K i) (zr Cc N K j) (min b.toNat N) (min b'.toNat N)
      (zr_mono hij hj) (by omega) (by omega) (min_le_right _ _)
    omega

theorem zg_lip (Cc : ℕ → ℕ → ℕ) (N K a : ℕ) (j : ℕ) : zg Cc N K a (j + 1) ≤ zg Cc N K a j + 1 := by
  simp only [zg]
  have hs : (Finset.Icc 1 (j + 1)).filter (fun i => kLam Cc (zr Cc N K i) ≤ a) ⊆
      insert (j + 1) ((Finset.Icc 1 j).filter (fun i => kLam Cc (zr Cc N K i) ≤ a)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hx ⊢
    omega
  have := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  exact_mod_cast this

/-! ### Step 1: the split point can be taken at a column `r_j` -/

/-- `j(m)`: the largest `j ≤ q` with `r_j ≤ m`. -/
noncomputable def zjm (Cc : ℕ → ℕ → ℕ) (N K m : ℕ) : ℕ :=
  Nat.findGreatest (fun i => zr Cc N K i ≤ m) (zcols Cc N K).length

theorem zjm_spec {K m : ℕ} (hKm : K ≤ m) :
    zjm Cc N K m ≤ (zcols Cc N K).length ∧ zr Cc N K (zjm Cc N K m) ≤ m ∧
      ∀ i, zjm Cc N K m < i → i ≤ (zcols Cc N K).length → m < zr Cc N K i := by
  refine ⟨Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun i => zr Cc N K i ≤ m) (Nat.zero_le _) (by simp [zr_zero, hKm]),
    fun i h1 h2 => not_le.1 (Nat.findGreatest_is_greatest (P := fun i => zr Cc N K i ≤ m) h1 h2)⟩

theorem zjm_zr {K j : ℕ} (hj : j ≤ (zcols Cc N K).length) : zjm Cc N K (zr Cc N K j) = j := by
  have hK : K ≤ zr Cc N K j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [zr_zero]
    · exact (zr_mem h hj).1.le
  obtain ⟨h1, h2, -⟩ := zjm_spec (Cc := Cc) (N := N) hK
  apply le_antisymm
  · by_contra hc
    exact absurd h2 (not_le.2 (zr_strict (not_le.1 hc) h1))
  · exact Nat.le_findGreatest hj le_rfl

/-- Step 1 from F2: `C_c(a,m] = C_c(a,K] + g_a(j(m))`. -/
theorem cols_split (hc : KWin N Cc) {a K m : ℕ} (ha : a ≤ K) (hKm : K ≤ m) (hm : m ≤ N) :
    (Cc a m : ℤ) = Cc a K + zg Cc N K a (zjm Cc N K m) := by
  rw [kernel_cols_diff hc ha hKm hm, zg]
  push_cast
  congr 1
  obtain ⟨hj, hjm, hgt⟩ := zjm_spec (Cc := Cc) (N := N) hKm
  have he : (Finset.Ioc K m).filter (fun r => kLam Cc r ≤ a) =
      ((Finset.Icc 1 (zjm Cc N K m)).filter (fun i => kLam Cc (zr Cc N K i) ≤ a)).image
        (zr Cc N K) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨i, hi1, hiq, rfl⟩ := zr_surj (C := Cc) (N := N) (K := K) ⟨h1, by omega, by omega⟩
      refine ⟨i, ⟨⟨hi1, ?_⟩, h3⟩, rfl⟩
      by_contra hc
      exact absurd h2 (not_le.2 (hgt i (by omega) hiq))
    · rintro ⟨i, ⟨⟨hi1, hij⟩, h3⟩, rfl⟩
      have := zr_mem (C := Cc) (N := N) (K := K) hi1 (by omega)
      exact ⟨⟨this.1, (zr_mono hij hj).trans hjm⟩, h3⟩
  rw [he, Finset.card_image_of_injOn]
  intro i hi i' hi' h
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi hi'
  exact zr_injOn (by omega) (by omega) h

theorem zrz_zero_le {K b : ℕ} (h : K ≤ b) : zrz Cc N K 0 ≤ (b : ℤ) := by
  simp [zrz, zr_zero, h]

/-- **Step 1.** `max_{K ≤ m ≤ b} [C_c(a,m] + C_u(m,b]] = C_c(a,K] + max_{j ∈ J(b)} (g_a(j) + C_u(r_j,b])`. -/
theorem zone_step1 (hc : KWin N Cc) (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) {a b : ℕ} (ha : a ≤ K)
    (hKb : K ≤ b) (hb : b ≤ N) :
    (((Finset.Icc K b).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) =
      (Cc a K : ℤ) + (zoneIdx (zcols Cc N K).length (zrz Cc N K) (b : ℤ)).sup'
        (zoneIdx_nonempty (zrz_zero_le hKb)) (fun j => zg Cc N K a j + zQ Cc Cu N K j b) := by
  apply le_antisymm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc K b) ⟨K, by simp [hKb]⟩
      (fun m => Cc a m + Cu m b)
    rw [he]
    rw [Finset.mem_Icc] at hm
    obtain ⟨hj, hjm, -⟩ := zjm_spec (Cc := Cc) (N := N) hm.1
    have hmem : zjm Cc N K m ∈ zoneIdx (zcols Cc N K).length (zrz Cc N K) (b : ℤ) :=
      mem_zoneIdx.2 ⟨hj, by simp only [zrz]; exact_mod_cast hjm.trans hm.2⟩
    have hle := Finset.le_sup' (fun j => zg Cc N K a j + zQ Cc Cu N K j b) hmem
    have hs := cols_split hc ha hm.1 (hm.2.trans hb)
    have hcu := kwin_left_anti hu hjm hm.2 hb
    rw [zQ_nat Cc Cu hb] at hle
    push_cast
    have : (Cu m b : ℤ) ≤ Cu (zr Cc N K (zjm Cc N K m)) b := by exact_mod_cast hcu
    linarith
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (zoneIdx_nonempty (zrz_zero_le (Cc := Cc) (N := N) hKb))
      (fun j => zg Cc N K a j + zQ Cc Cu N K j b)
    rw [he]
    obtain ⟨hjq, hjb⟩ := mem_zoneIdx.1 hj
    simp only [zrz, Nat.cast_le] at hjb
    have hKr := (zr_le (C := Cc) hK hjq).1
    have hs := cols_split hc ha hKr (hjb.trans hb)
    rw [zjm_zr hjq] at hs
    have hle : Cc a (zr Cc N K j) + Cu (zr Cc N K j) b ≤
        (Finset.Icc K b).sup (fun m => Cc a m + Cu m b) :=
      Finset.le_sup (f := fun m => Cc a m + Cu m b) (Finset.mem_Icc.2 ⟨hKr, hjb⟩)
    have hle' : ((Cc a (zr Cc N K j) + Cu (zr Cc N K j) b : ℕ) : ℤ) ≤
        (((Finset.Icc K b).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) := by exact_mod_cast hle
    rw [zQ_nat Cc Cu hb]
    push_cast at hle'
    linarith

/-! ### The recursive `D` (`IsZoneD`) is the threshold of `zone_threshold_exists` -/

theorem zoneD_bridge (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N) {D : ℕ → ℕ}
    (hD : IsZoneD Cc Cu N K D) {D' : ℕ → WithTop ℤ}
    (hD' : ∀ j, j < (zcols Cc N K).length → ∀ b : ℤ,
      (zoneG (zrz Cc N K) (zQ Cc Cu N K) (j + 1) b = zoneG (zrz Cc N K) (zQ Cc Cu N K) j b + 1 ↔
        D' (j + 1) ≤ (b : WithTop ℤ))) :
    ∀ j, 1 ≤ j → j ≤ (zcols Cc N K).length → ∀ b : ℕ, K ≤ b → b ≤ N →
      (D' j ≤ ((b : ℤ) : WithTop ℤ) ↔ D j ≤ b) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjq b hKb hbN
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have H := zoneHyp_grid (Cc := Cc) hu hK
  have hcount : ∀ c : ℕ, K ≤ c → c ≤ N →
      zoneG (zrz Cc N K) (zQ Cc Cu N K) j' c =
        (Cu K c : ℤ) + (((Finset.Ico 1 (j' + 1)).filter (fun i => D i ≤ c)).card : ℤ) := by
    intro c h1 h2
    rw [zone_count H D' (fun j hj b _ => hD' j hj b) (by omega) (zrz_zero_le h1), zQ_nat Cc Cu h2, zr_zero]
    have hset : Finset.Icc 1 j' = Finset.Ico 1 (j' + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hset, Finset.filter_congr (fun i hi => ih i (by simp at hi; omega) (by simp at hi; omega)
      (by simp at hi; omega) c h1 h2)]
  have hstep : ∀ c : ℕ, zr Cc N K (j' + 1) ≤ c → c ≤ N →
      (zoneG (zrz Cc N K) (zQ Cc Cu N K) (j' + 1) c =
          zoneG (zrz Cc N K) (zQ Cc Cu N K) j' c + 1 ↔
        Cu K c + ((Finset.Ico 1 (j' + 1)).filter (fun i => D i ≤ c)).card <
          (j' + 1) + Cu (zr Cc N K (j' + 1)) c) := by
    intro c h1 h2
    have hKc : K ≤ c := (zr_le (C := Cc) hK hjq).1.trans h1
    have up := (zone_step H (show j' < (zcols Cc N K).length by omega) c).2
    rw [zoneG_succ_of_le (show zrz Cc N K (j' + 1) ≤ c by simp only [zrz]; exact_mod_cast h1)]
      at up ⊢
    rw [hcount c hKc h2, zQ_nat Cc Cu h2] at up ⊢
    rcases le_total ((Cu K c : ℤ) + (((Finset.Ico 1 (j' + 1)).filter (fun i => D i ≤ c)).card : ℤ))
      (((j' + 1 : ℕ) : ℤ) + (Cu (zr Cc N K (j' + 1)) c : ℤ)) with h | h
    · rw [max_eq_right h] at up ⊢; push_cast at up h ⊢; omega
    · rw [max_eq_left h]; push_cast at h ⊢; omega
  obtain ⟨h1, -, h3, h4⟩ := hD (j' + 1) hj1 hjq
  constructor
  · intro h
    have st := (hD' j' (by omega) b).2 h
    have hrb : zr Cc N K (j' + 1) ≤ b := by
      by_contra hc
      exact zone_no_step_below (show (b : ℤ) < zrz Cc N K (j' + 1) by
        simp only [zrz]; exact_mod_cast not_le.1 hc) st
    have hP := (hstep b hrb hbN).1 st
    by_contra hc
    exact h4 b hrb (not_le.1 hc) hbN hP
  · intro h
    have hDN : D (j' + 1) ≤ N := h.trans hbN
    have st := (hstep (D (j' + 1)) h1 hDN).2 (h3 hDN)
    exact ((hD' j' (by omega) _).1 st).trans (WithTop.coe_le_coe.2 (by exact_mod_cast h))

/-! ### The recursion for `D` has a solution -/

/-- The predicate of `IsZoneD` at `j`, with the earlier values `prev`. -/
def zP (Cc Cu : ℕ → ℕ → ℕ) (N K j : ℕ) (prev : ℕ → ℕ) (b : ℕ) : Prop :=
  zr Cc N K j ≤ b ∧ b ≤ N ∧
    Cu K b + ((Finset.Ico 1 j).filter (fun i => prev i ≤ b)).card < j + Cu (zr Cc N K j) b

open Classical in
/-- One step of the recursion: the least `b` satisfying `zP`, and `N + 1` if there is none. -/
noncomputable def zoneDstep (Cc Cu : ℕ → ℕ → ℕ) (N K j : ℕ) (prev : ℕ → ℕ) : ℕ :=
  if h : ∃ b, zP Cc Cu N K j prev b then Nat.find h else N + 1

/-- The solution of the recursion, by well-founded recursion on `j`. -/
noncomputable def zoneDfun (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) (j : ℕ) : ℕ :=
  zoneDstep Cc Cu N K j (fun i => if _h : i < j then zoneDfun Cc Cu N K i else 0)
termination_by j

theorem zoneDfun_eq (Cc Cu : ℕ → ℕ → ℕ) (N K j : ℕ) :
    zoneDfun Cc Cu N K j = zoneDstep Cc Cu N K j (zoneDfun Cc Cu N K) := by
  rw [zoneDfun]
  have : zP Cc Cu N K j (fun i => if _h : i < j then zoneDfun Cc Cu N K i else 0) =
      zP Cc Cu N K j (zoneDfun Cc Cu N K) := by
    funext b
    simp only [zP]
    rw [Finset.filter_congr (q := fun i => zoneDfun Cc Cu N K i ≤ b)
      (fun i hi => by simp only [Finset.mem_Ico] at hi; simp [hi.2])]
  unfold zoneDstep
  rw [this]

/-- The recursion for `D` always has a solution. -/
theorem zoneD_exists (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) : ∃ D, IsZoneD Cc Cu N K D := by
  classical
  refine ⟨zoneDfun Cc Cu N K, fun j hj1 hjq => ?_⟩
  have hrN := (zr_mem (C := Cc) (N := N) (K := K) hj1 hjq).2.1
  rw [zoneDfun_eq Cc Cu N K j]
  unfold zoneDstep
  split_ifs with h
  · have hs : zP Cc Cu N K j (zoneDfun Cc Cu N K) (Nat.find h) := Nat.find_spec h
    obtain ⟨s1, s2, s3⟩ := hs
    refine ⟨s1, by omega, fun _ => s3, fun b hb1 hb2 hb3 hP => ?_⟩
    exact absurd (Nat.find_min' h ⟨hb1, hb3, hP⟩) (not_le.2 hb2)
  · refine ⟨by omega, le_rfl, fun h' => absurd h' (by omega), fun b hb1 _ hb3 hP => h ⟨b, hb1, hb3, hP⟩⟩

/-! ### Theorem Z and Z′ -/

theorem sup'_const_add {s : Finset ℕ} (H : s.Nonempty) (c : ℤ) (f : ℕ → ℤ) :
    s.sup' H (fun j => c + f j) = c + s.sup' H f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j hj => by have := Finset.le_sup' f hj; linarith
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' H f
    rw [he]
    exact Finset.le_sup' (fun j => c + f j) hj

/-- **Theorem Z (grid form).** For `a ≤ K ≤ b ≤ N`:
`max_{K ≤ m ≤ b} [C_c(a,m] + C_u(m,b]] = C_c(a,K] + C_u(K,b] +
max_{0 ≤ j ≤ q} Σ_{1 ≤ i ≤ j} ([D_i ≤ b] − [λ_i > a])`. -/
theorem zone_identity_grid (hc : KWin N Cc) (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N)
    {D : ℕ → ℕ} (hD : IsZoneD Cc Cu N K D) {a b : ℕ} (ha : a ≤ K) (hKb : K ≤ b) (hb : b ≤ N) :
    (((Finset.Icc K b).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) =
      (Cc a K : ℤ) + (Cu K b : ℤ) +
        (Finset.range ((zcols Cc N K).length + 1)).sup' Finset.nonempty_range_add_one
          (fun j => ∑ i ∈ Finset.Icc 1 j,
            ((if D i ≤ b then 1 else 0 : ℤ) - (if a < kLam Cc (zr Cc N K i) then 1 else 0))) := by
  have H := zoneHyp_grid (Cc := Cc) hu hK
  obtain ⟨D', hD'⟩ := zone_threshold_exists H
  have hZ := zone_identity H (g := zg Cc N K a) (fun j _ => zg_lip Cc N K a j) D'
    (fun j hj b _ => hD' j hj b) (zrz_zero_le (Cc := Cc) (N := N) hKb)
  rw [zone_step1 hc hu hK ha hKb hb, hZ, add_assoc, ← sup'_const_add]
  congr 1
  apply Finset.sup'_congr _ rfl
  intro j hj
  have hjq : j ≤ (zcols Cc N K).length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [zQ_nat Cc Cu hb, zr_zero, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rw [Finset.filter_congr (fun i hi => zoneD_bridge hu hK hD hD' i (Finset.mem_Icc.1 hi).1
    ((Finset.mem_Icc.1 hi).2.trans hjq) b hKb hb)]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 j)
    (fun i => kLam Cc (zr Cc N K i) ≤ a)
  simp only [Nat.card_Icc, not_le] at hc
  simp only [zg]
  omega

/-- **Theorem Z′ (grid form, by reversal).** For `a ≤ K ≤ b ≤ N`, the splits `a ≤ m ≤ K` are
Theorem Z for `krev N Cu` (left) and `krev N Cc` (right) at the cut `N − K`, read at
`(N − b, N − a]`. -/
theorem zone_mirror_grid (hc : KWin N Cc) (hu : KWin N Cu) {K : ℕ} (hK : K ≤ N)
    {D : ℕ → ℕ} (hD : IsZoneD (krev N Cu) (krev N Cc) N (N - K) D)
    {a b : ℕ} (ha : a ≤ K) (hKb : K ≤ b) (hb : b ≤ N) :
    (((Finset.Icc a K).sup (fun m => Cc a m + Cu m b) : ℕ) : ℤ) =
      (Cc a K : ℤ) + (Cu K b : ℤ) +
        (Finset.range ((zcols (krev N Cu) N (N - K)).length + 1)).sup' Finset.nonempty_range_add_one
          (fun j => ∑ i ∈ Finset.Icc 1 j,
            ((if D i ≤ N - a then 1 else 0 : ℤ) -
              (if N - b < kLam (krev N Cu) (zr (krev N Cu) N (N - K) i) then 1 else 0))) := by
  have h := zone_identity_grid (krev_kwin hu) (krev_kwin hc) (K := N - K) (by omega) hD
    (a := N - b) (b := N - a) (by omega) (by omega) (by omega)
  have e1 : krev N Cu (N - b) (N - K) = Cu K b := by
    simp only [krev, Nat.sub_sub_self hK, Nat.sub_sub_self hb]
  have e2 : krev N Cc (N - K) (N - a) = Cc a K := by
    simp only [krev, Nat.sub_sub_self hK, Nat.sub_sub_self (ha.trans hK)]
  rw [e1, e2] at h
  have hsup : (Finset.Icc a K).sup (fun m => Cc a m + Cu m b) =
      (Finset.Icc (N - K) (N - a)).sup (fun m => krev N Cu (N - b) m + krev N Cc m (N - a)) := by
    apply le_antisymm
    · refine Finset.sup_le fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      refine Finset.le_sup_of_le (b := N - m) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
      simp only [krev, Nat.sub_sub_self (hm.2.trans hK), Nat.sub_sub_self hb,
        Nat.sub_sub_self (ha.trans hK)]
      omega
    · refine Finset.sup_le fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      refine Finset.le_sup_of_le (b := N - m) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
      simp only [krev, Nat.sub_sub_self hb, Nat.sub_sub_self (ha.trans hK)]
      omega
  rw [hsup, h]
  ring

end RangeLIS
