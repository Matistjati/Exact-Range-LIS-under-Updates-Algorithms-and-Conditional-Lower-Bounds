import RangeLIS.SqrtIndelComp
import RangeLIS.SqrtIndelEdit
import RangeLIS.SqrtAlgBal

/-!
# Insertions and deletions, counted: arithmetic of the bounds

Proofs. `L = ⌊log₂ (n + 2)⌋ + 1`, `k` with `IsK n k`, blocks of at most `b = 2 qOf k + 2` elements. The bounds of the parts
are computed with `Λ = L + 4` (`Logs (16 (n + 1) + 14) b Λ`): for small `n` a block can be longer than `n + 1`, and this
leaves room. `opE_num`: an operation takes at most `9.3 · 10⁶ · balLen n · L²` steps, where `balLen n = ⌊√(n L)⌋ + 1`.
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-! ### The parts -/

section Parts

variable {M b N Λ : ℕ}

theorem searchE_num (h : Logs M b Λ) (hN : Nat.log 2 (N + 1) ≤ Λ) : searchE b N ≤ 13200 * Λ ^ 3 := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hP := predBound_num (cM := cW b) (H := Nat.clog 2 b) (R := 3 * Nat.log 2 (N + 1) + 8) hL h.l5 (cW_le h) (by omega)
  have a1 : 3 * Nat.log 2 (N + 1) + 9 ≤ 12 * Λ := by omega
  unfold searchE
  calc _ ≤ 3 * (2 * (12 * Λ * (174 * Λ ^ 2 + 1)) + 174 * Λ ^ 2) + 1 := by gcongr
    _ = 12528 * Λ ^ 3 + 72 * Λ + 522 * Λ ^ 2 + 1 := by ring
    _ ≤ _ := by omega

theorem shiftE_num (h : Logs M b Λ) : shiftE b ≤ 1522 * Λ ^ 3 := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have l4 := h.l4
  have := addBound_num (cM := cW b) (H := Nat.clog 2 b) (R := 3 * Nat.log 2 (b + 1) + 8) hL h.l5 (cW_le h) (by omega)
  unfold shiftE; omega

theorem waveE_num (h : Logs M b Λ) (hN : Nat.log 2 (N + 1) ≤ Λ) : waveE b N + 1 ≤ 14796 * Λ ^ 3 := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have h1 := searchE_num h hN
  have h2 := shiftE_num h
  unfold waveE changeE; omega

theorem mkE_num (h : Logs M b Λ) (hN : Nat.log 2 (N + 1) ≤ Λ) : mkE b N ≤ 2730 * (b * Λ ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have l6 := h.l6
  have h1 := buildBound_num (cM := cW b) (R := 3 * Nat.log 2 (N + 1) + 8) h (cW_le h) (by omega)
  have a1 : 3 * (3 * Nat.log 2 (N + 1) + 9) ≤ 36 * Λ := by omega
  have q0 : b ≤ b * Λ := Nat.le_mul_of_pos_right _ hL
  have q1 : b * Λ ≤ b * Λ ^ 2 := Nat.mul_le_mul_left _ p1
  unfold mkE
  calc _ ≤ 122 * (b + b) * Λ ^ 2 + 3 * (787 * (b * Λ ^ 2)) + 3 * (b + b * (36 * Λ)) + 2 * b + 5 := by gcongr
    _ = 2605 * (b * Λ ^ 2) + 108 * (b * Λ) + 5 * b + 5 := by ring
    _ ≤ _ := by omega

theorem replaceE_num (h : Logs M b Λ) (hN : Nat.log 2 (N + 1) ≤ Λ) : replaceE b N ≤ 3190 * (b * Λ ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have h1 := mkE_num h hN
  have a1 : 3 * (3 * Nat.log 2 (N + 1) + 9) ≤ 36 * Λ := by omega
  have a2 : 6 * Nat.log 2 (N + 1) + 19 ≤ 25 * Λ := by omega
  have a3 : 3 * Nat.log 2 (N + 1) + 9 ≤ 12 * Λ := by omega
  have q0 : b ≤ b * Λ := Nat.le_mul_of_pos_right _ hL
  have q1 : b * Λ ≤ b * Λ ^ 2 := Nat.mul_le_mul_left _ p1
  have q2 : Λ ≤ b * Λ := Nat.le_mul_of_pos_left _ hb
  unfold replaceE
  calc _ ≤ 6 * (b + b * (36 * Λ)) + 8 * b * (25 * Λ) + 2730 * (b * Λ ^ 2) + 2 * (12 * Λ) + 6 := by gcongr
    _ = 2730 * (b * Λ ^ 2) + 416 * (b * Λ) + 6 * b + 24 * Λ + 6 := by ring
    _ ≤ _ := by omega

end Parts

/-! ### One operation -/

/-- The steps of balancing and storing, for `K` blocks and `σ` digits. -/
def finishE (K b N σ : ℕ) : ℕ := 6 * σ + 40 + 6 * K + 4 * cutE (K + 1) b N

/-- The steps of an operation, for `K` blocks and `σ` digits. -/
def opE (K b N σ : ℕ) : ℕ := editE K b N + K * (3 * Nat.log 2 (N + 1) + 10) + 3 * (3 * Nat.log 2 (N + 1) + 9) + 4 +
  finishE K b N σ

theorem opE_parts {M K b N σ Λ : ℕ} (h : Logs M b Λ) (hN : Nat.log 2 (N + 1) ≤ Λ) (hσ : σ ≤ Λ) :
    opE K b N σ ≤ 14830 * (K * Λ ^ 3) + 25200 * (b * Λ ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have h1 := waveE_num h hN
  have h2 := replaceE_num h hN
  have h3 := mkE_num h hN
  have a1 : K * (waveE b N + 1) ≤ 14796 * (K * Λ ^ 3) := by
    calc _ ≤ K * (14796 * Λ ^ 3) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have a2 : K * (3 * Nat.log 2 (N + 1) + 10) ≤ 13 * (K * Λ ^ 3) := by
    calc _ ≤ K * (13 * Λ ^ 3) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have q0 : b ≤ b * Λ ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have q2 : Λ ^ 2 ≤ b * Λ ^ 2 := Nat.le_mul_of_pos_left _ hb
  have q3 : K ≤ K * Λ ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
  unfold opE editE finishE cutE
  omega

/-! ### `k` and the length of the blocks -/

theorem IsK.pos {n k : ℕ} (h : IsK n k) (hn : 1 ≤ n) : 1 ≤ k := by
  by_contra hc
  obtain rfl : k = 0 := by omega
  have := h.2
  have e : Nat.size 1 = 1 := by decide
  simp only [Nat.zero_add, Nat.one_mul, e] at this
  omega

theorem IsK.le_n {n k : ℕ} (h : IsK n k) : k ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · omega
  · have h1 := h.1
    have h2 : 1 ≤ Nat.size k := Nat.size_pos.2 hp
    nlinarith [Nat.mul_le_mul hp h2]

theorem IsK.le_sqrt {n k : ℕ} (h : IsK n k) : k ≤ Nat.sqrt n := by
  rw [Nat.le_sqrt]
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · omega
  · exact (Nat.le_mul_of_pos_right _ (Nat.size_pos.2 hp)).trans h.1

theorem size_le_L {n k : ℕ} (h : k ≤ n) : Nat.size k ≤ Nat.log 2 (n + 2) + 1 := by
  rw [Nat.size_le]
  exact (by omega : k < n + 2).trans (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem L_le_size {n k : ℕ} (h : IsK n k) (hk : 1 ≤ k) : Nat.log 2 (n + 2) + 1 ≤ 4 * Nat.size k := by
  have hs : 1 ≤ Nat.size k := Nat.size_pos.2 hk
  have h1 : k + 1 ≤ 2 ^ Nat.size k := Nat.lt_size_self k
  have h2 : Nat.size (k + 1) ≤ 2 ^ Nat.size k := (size_succ_le k).trans Nat.lt_two_pow_self
  have h3 : n < 2 ^ (3 * Nat.size k) := by
    calc n < (k + 1) * (k + 1) * Nat.size (k + 1) := h.2
      _ ≤ 2 ^ Nat.size k * 2 ^ Nat.size k * 2 ^ Nat.size k := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have h4 : Nat.log 2 (n + 2) < 3 * Nat.size k + 1 := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have : 2 ^ 3 ≤ 2 ^ (3 * Nat.size k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  omega

/-- `k L ≤ 2 √(n L)`, up to rounding. -/
theorem k_num {n k : ℕ} (h : IsK n k) : k * (Nat.log 2 (n + 2) + 1) ≤ 2 * balLen n := by
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · simp
  · have h1 := L_le_size h hp
    have h2 := lt_sq_balLen n
    have h3 := h.1
    generalize Nat.log 2 (n + 2) + 1 = L at *
    generalize balLen n = B at *
    by_contra hc
    have h4 : (2 * B) * (2 * B) < (k * L) * (k * L) := Nat.mul_self_lt_mul_self (by omega)
    have h5 : (k * L) * (k * L) ≤ 4 * (n * L) := by
      calc (k * L) * (k * L) = k * k * L * L := by ring
        _ ≤ k * k * (4 * Nat.size k) * L := by gcongr
        _ = 4 * (k * k * Nat.size k * L) := by ring
        _ ≤ 4 * (n * L) := by gcongr
    nlinarith

/-- `qOf k ≤ 8 √(n L)`, up to rounding. -/
theorem q_num {n k : ℕ} (h : IsK n k) : qOf k ≤ 8 * balLen n := by
  have hB := balLen_pos n
  have key : (k + 1) * Nat.size (k + 1) ≤ 4 * balLen n := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · have e : Nat.size 1 = 1 := by decide
      simp only [Nat.zero_add, Nat.one_mul, e]; omega
    · have h1 : k * Nat.size k ≤ balLen n := by
        have h2 : k * Nat.size k ≤ Nat.sqrt (n * (Nat.log 2 (n + 2) + 1)) := by
          rw [Nat.le_sqrt]
          calc k * Nat.size k * (k * Nat.size k) = k * k * Nat.size k * Nat.size k := by ring
            _ ≤ _ := Nat.mul_le_mul h.1 (size_le_L h.le_n)
        unfold balLen; omega
      have hs : 1 ≤ Nat.size k := Nat.size_pos.2 hp
      calc (k + 1) * Nat.size (k + 1) ≤ (2 * k) * (2 * Nat.size k) :=
            Nat.mul_le_mul (by omega) ((size_succ_le k).trans (by omega))
        _ = 4 * (k * Nat.size k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
  by_cases c : 4 < qOf k
  · have : qOf 0 = 4 := by decide
    have h1 : 2 * 2 ^ 1 < 2 ^ max 2 (Nat.clog 2 ((k + 1) * Nat.size (k + 1))) := by unfold qOf at c; omega
    rw [← pow_succ', Nat.pow_lt_pow_iff_right (by norm_num)] at h1
    have h2 := (lt_max_iff.1 h1).resolve_left (by omega)
    obtain ⟨e, he⟩ : ∃ e, Nat.clog 2 ((k + 1) * Nat.size (k + 1)) = e + 1 := ⟨_, (Nat.succ_pred (by omega)).symm⟩
    have h3 := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (show e < Nat.clog 2 ((k + 1) * Nat.size (k + 1)) by omega)
    have h4 : qOf k = 2 * 2 ^ e := by
      unfold qOf; rw [max_eq_right (by omega), he, pow_succ']
    omega
  · omega

theorem logs_k {n k b : ℕ} (h : IsK n k) (hb1 : 1 ≤ b) (hb : b ≤ 2 * qOf k + 2) :
    Logs (16 * (n + 1) + 14) b (Nat.log 2 (n + 2) + 5) := by
  have h1 := q_num h
  have h2 := balLen_le n
  have h3 := logs_of (n := 16 * (n + 1) + 14) hb1 (by omega)
  have h4 : Nat.log 2 (16 * (n + 1) + 14 + 2) + 1 ≤ Nat.log 2 (n + 2) + 5 := by
    rw [show 16 * (n + 1) + 14 + 2 = (n + 2) * 2 * 2 * 2 * 2 by ring, Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega)]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h3
  exact ⟨a1, by omega, a3, a4.trans h4, a5.trans h4, a6.trans h4, a7.trans h4, a8.trans h4, a9.trans h4⟩

theorem two_le_L (n : ℕ) : 2 ≤ Nat.log 2 (n + 2) + 1 := by
  have := Nat.log_pos (b := 2) (by norm_num) (show 2 ≤ n + 2 by omega); omega

/-- One operation. -/
theorem opE_num {n k K σ : ℕ} (h : IsK n k) (hK : K ≤ 2 * k + 3) (hσ : σ ≤ Nat.log 2 (n + 2) + 5) :
    opE K (2 * qOf k + 2) (n + 1) σ ≤ 9300000 * balLen n * (Nat.log 2 (n + 2) + 1) ^ 2 := by
  have hl := logs_k h (b := 2 * qOf k + 2) (by omega) le_rfl
  have h1 := opE_parts (K := K) (N := n + 1) (σ := σ) hl (by have := hl.L1; show Nat.log 2 (n + 2) ≤ _; omega) hσ
  have h2 := k_num h
  have h3 := q_num h
  have h4 := two_le_L n
  have h5 := log_le_balLen n
  have hB := balLen_pos n
  have e5 : Nat.log 2 (n + 2) + 5 = Nat.log 2 (n + 2) + 1 + 4 := rfl
  rw [e5] at h1
  generalize Nat.log 2 (n + 2) + 1 = L at *
  generalize balLen n = B at *
  have h6 : L + 4 ≤ 3 * L := by omega
  have h7 : K * L ≤ 13 * B := by
    calc K * L ≤ (2 * k + 3) * L := Nat.mul_le_mul_right _ hK
      _ = 2 * (k * L) + 3 * L := by ring
      _ ≤ _ := by omega
  have h8 : K * (L + 4) ^ 3 ≤ 27 * 13 * (B * L ^ 2) := by
    calc K * (L + 4) ^ 3 ≤ K * (3 * L) ^ 3 := by gcongr
      _ = 27 * (K * L * L ^ 2) := by ring
      _ ≤ 27 * (13 * B * L ^ 2) := by gcongr
      _ = _ := by ring
  have h9 : (2 * qOf k + 2) * (L + 4) ^ 2 ≤ 9 * 18 * (B * L ^ 2) := by
    calc (2 * qOf k + 2) * (L + 4) ^ 2 ≤ (18 * B) * (3 * L) ^ 2 := by gcongr; omega
      _ = _ := by ring
  rw [Nat.mul_assoc]
  omega

/-- One prefix query. -/
theorem prefix_num {n k K : ℕ} (h : IsK n k) (hK : K ≤ 2 * k + 3) :
    K + (2 * qOf k + 2) + 3 * ((2 * qOf k + 2) + (2 * qOf k + 2) * (3 * (3 * Nat.log 2 (n + 1 + 1) + 9))) + 4 ≤
      6200 * balLen n * (Nat.log 2 (n + 2) + 1) := by
  have h2 := k_num h
  have h3 := q_num h
  have h4 := two_le_L n
  have h5 := log_le_balLen n
  have hB := balLen_pos n
  have e5 : 3 * Nat.log 2 (n + 1 + 1) + 9 = 3 * (Nat.log 2 (n + 2) + 1) + 6 := by
    rw [show n + 1 + 1 = n + 2 from rfl]; ring
  rw [e5]
  generalize Nat.log 2 (n + 2) + 1 = L at *
  generalize balLen n = B at *
  have h6 : K ≤ 13 * B := by nlinarith
  have h7 : B ≤ B * L := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ 13 * B + 18 * B + 3 * (18 * B + 18 * B * (3 * (3 * L + 6 * L))) + 4 * B := by gcongr <;> omega
    _ = 1458 * (B * L) + 89 * B := by ring
    _ ≤ 6200 * (B * L) := by omega
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Preprocessing, for `m` blocks. -/
theorem build_num {n k m : ℕ} (h : IsK n k) (hm : m * qOf k ≤ n + (qOf k - 1)) (hmk : m ≤ k + 1) :
    n + (k + 1) * (Nat.size (k + 1) + 2) + 3 * Nat.size (k + 1) + m * (mkE (qOf k) n + 2 * qOf k + 3) +
      n * (3 * Nat.log 2 (n + 1) + 10) + m + 10 ≤ 230000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 2 := by
  have h4q := four_le_qOf k
  have hl := logs_k h (b := qOf k) (by omega) (by omega)
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have h1 := mkE_num (N := n) hl (by omega)
  have h3 := q_num h
  have h4 := two_le_L n
  have h5 := balLen_le n
  have hk := h.le_n
  have hs : Nat.size (k + 1) ≤ Nat.log 2 (n + 2) + 1 + 1 := (size_succ_le k).trans (Nat.succ_le_succ (size_le_L hk))
  have hN : 3 * Nat.log 2 (n + 1) + 10 ≤ 3 * (Nat.log 2 (n + 2) + 1) + 10 := by omega
  have e5 : Nat.log 2 (n + 2) + 5 = Nat.log 2 (n + 2) + 1 + 4 := rfl
  rw [e5] at h1
  clear hl hlog
  generalize Nat.log 2 (n + 2) + 1 = L at *
  have p1 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
  have hq : qOf k ≤ qOf k * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have a1 : mkE (qOf k) n + 2 * qOf k + 3 ≤ 24575 * (qOf k * L ^ 2) := by
    have : qOf k * (L + 4) ^ 2 ≤ 9 * (qOf k * L ^ 2) := by
      calc _ ≤ qOf k * (3 * L) ^ 2 := by gcongr; omega
        _ = _ := by ring
    omega
  have a2 : m * (mkE (qOf k) n + 2 * qOf k + 3) ≤ 221175 * ((n + 1) * L ^ 2) := by
    calc _ ≤ m * (24575 * (qOf k * L ^ 2)) := Nat.mul_le_mul_left _ a1
      _ = 24575 * (m * qOf k * L ^ 2) := by ring
      _ ≤ 24575 * (9 * (n + 1) * L ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have a3 : (k + 1) * (Nat.size (k + 1) + 2) ≤ 3 * ((n + 1) * L ^ 2) := by
    calc _ ≤ (n + 1) * (3 * L ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have a4 : n * (3 * Nat.log 2 (n + 1) + 10) ≤ 8 * ((n + 1) * L ^ 2) := by
    calc _ ≤ (n + 1) * (8 * L ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have a5 : n + 1 ≤ (n + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have a6 : L ^ 2 ≤ (n + 1) * L ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc]
  omega

end RangeLIS.SqrtIndel
