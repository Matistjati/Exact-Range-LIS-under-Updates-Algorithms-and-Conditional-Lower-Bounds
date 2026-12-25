import RangeLIS.SqrtAlgInit

/-!
# The √N structure, counted: arithmetic of the bounds

Proofs. For blocks of `1 ≤ b ≤ n + 1` cells and `L = ⌊log₂ (n + 2)⌋ + 1`: a window query costs `cW b ≤ 12 L`
(`cW_le`), a phase of `DynLIS` at that price `7000 s L³` steps plus the rebuild, where `s` is at least `b` and the
number of blocks (`phaseBound_num`), preprocessing `5490 (n + 1) L²` (`initE_num`). `DynLIS/CostAsym.lean` has the
same computation for `b = ⌊√n⌋ + 1` and an assumed cost of a window query.
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

/-- What the bounds use about `b` and `L`. -/
structure Logs (n b L : ℕ) : Prop where
  b1 : 1 ≤ b
  L1 : 1 ≤ L
  bn : b ≤ n + 1
  l1 : Nat.log 2 (n + b + 1) ≤ L
  l2 : Nat.log 2 (n + 2) ≤ L
  l3 : Nat.log 2 (n + 1) ≤ L
  l4 : Nat.log 2 (b + 1) ≤ L
  l5 : Nat.clog 2 b ≤ L
  l6 : Nat.log 2 b + 1 ≤ L

theorem logs_of {n b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ n + 1) : Logs n b (Nat.log 2 (n + 2) + 1) := by
  set L := Nat.log 2 (n + 2) + 1 with hL
  have hlog : ∀ m, m ≤ n + 2 → Nat.log 2 m + 1 ≤ L := fun m hm => by
    have : Nat.log 2 m ≤ Nat.log 2 (n + 2) := Nat.log_mono_right hm
    omega
  refine ⟨h1, by omega, h2, ?_, ?_, ?_, ?_, ?_, hlog b (by omega)⟩
  · have e : Nat.log 2 ((n + 2) * 2) = Nat.log 2 (n + 2) + 1 := Nat.log_mul_base (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show n + b + 1 ≤ (n + 2) * 2 by omega)
    omega
  · have := hlog (n + 2) le_rfl; omega
  · have := hlog (n + 1) (by omega); omega
  · have := hlog (b + 1) (by omega); omega
  · apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
    rw [Nat.succ_eq_add_one, ← hL] at this
    omega

/-- The number of blocks. -/
theorem blocks_le (n : ℕ) {b : ℕ} (hb : 1 ≤ b) : blocks n b ≤ n / b + 1 := by
  unfold blocks
  rw [← Nat.add_div_right n (by omega)]
  exact Nat.div_le_div_right (by omega)

section Num

variable {n b L cM H R s : ℕ}

theorem cW_le (h : Logs n b L) : cW b ≤ 12 * L :=
  Nat.mul_le_mul_left _ h.l6

theorem pows (hL : 1 ≤ L) : L ≤ L ^ 2 ∧ L ^ 2 ≤ L ^ 3 ∧ L ^ 3 ≤ L ^ 4 :=
  ⟨Nat.le_self_pow (by norm_num) L, Nat.pow_le_pow_right hL (by norm_num), Nat.pow_le_pow_right hL (by norm_num)⟩

theorem predBound_num (hL : 1 ≤ L) (hH : H ≤ L) (hc : cM ≤ 12 * L) (hR : R ≤ 11 * L) :
    predBound cM H R ≤ 174 * L ^ 2 := by
  obtain ⟨p1, p2, -⟩ := pows hL
  have h : probeBound cM H R ≤ 81 * L ^ 2 := by
    unfold probeBound
    calc 2 * (H + 1) * (H + cM + 1) + R + cM + 2
        ≤ 2 * (L + 1) * (L + 12 * L + 1) + 11 * L + 12 * L + 2 := by gcongr
      _ = 26 * L ^ 2 + 51 * L + 4 := by ring
      _ ≤ 81 * L ^ 2 := by omega
  unfold predBound
  omega

theorem addBound_num (hL : 1 ≤ L) (hH : H ≤ L) (hc : cM ≤ 12 * L) (hR : R ≤ 11 * L) :
    addBound cM H R ≤ 760 * L ^ 3 := by
  obtain ⟨p1, p2, p3⟩ := pows hL
  unfold addBound
  calc 2 * H * ((R + 2) * (2 * (H + cM + 1) + 1) + 2) + 2
      ≤ 2 * L * ((11 * L + 2) * (2 * (L + 12 * L + 1) + 1) + 2) + 2 := by gcongr
    _ = 572 * L ^ 3 + 170 * L ^ 2 + 16 * L + 2 := by ring
    _ ≤ 760 * L ^ 3 := by omega

theorem buildBound_num (h : Logs n b L) (hc : cM ≤ 12 * L) (hR : R ≤ 11 * L) :
    buildBound cM b R ≤ 787 * (b * L ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have h1 := h.l4
  have h2 := h.l5
  have q1 : b * L ≤ b * L ^ 2 := Nat.mul_le_mul_left _ p1
  have q0 : b ≤ b * L := Nat.le_mul_of_pos_right _ h.L1
  have hb := h.b1
  unfold buildBound
  calc 1 + b * (3 * Nat.log 2 (b + 1) + 10) + (b + 1) + (1 + b * (R + 2)) +
        2 * b * ((3 * Nat.log 2 (b + 1) + 10) * (2 * (Nat.clog 2 b + cM + 1) + 1) + 1) + 1
      ≤ 1 + b * (3 * L + 10) + (b + 1) + (1 + b * (11 * L + 2)) +
        2 * b * ((3 * L + 10) * (2 * (L + 12 * L + 1) + 1) + 1) + 1 := by gcongr
    _ = 156 * (b * L ^ 2) + 552 * (b * L) + 75 * b + 4 := by ring
    _ ≤ 787 * (b * L ^ 2) := by omega

/-- One phase, for `s` at least the block length and the number of blocks. -/
theorem phaseBound_num (h : Logs n b L) (hc : cM ≤ 12 * L) (hbs : b ≤ s) (hK : blocks n b ≤ s) (cPi : ℕ) :
    phaseBound cM cPi n b ≤ 7000 * (s * L ^ 3) + cPi := by
  obtain ⟨p1, p2, p3⟩ := pows h.L1
  have hL := h.L1
  have hs : 1 ≤ s := h.b1.trans hbs
  have l1 := h.l1
  have l2 := h.l2
  have l3 := h.l3
  have l4 := h.l4
  have l5 := h.l5
  unfold blocks at hK
  have q0 : s ≤ s * L := Nat.le_mul_of_pos_right _ hL
  have q1 : s * L ≤ s * L ^ 2 := Nat.mul_le_mul_left _ p1
  have q2 : s * L ^ 2 ≤ s * L ^ 3 := Nat.mul_le_mul_left _ p2
  have q4 : L ^ 3 ≤ s * L ^ 3 := Nat.le_mul_of_pos_left _ hs
  have b1 := predBound_num (R := 3 * Nat.log 2 (n + 1) + 8) hL l5 hc (by omega)
  have b2 := addBound_num (R := 3 * Nat.log 2 (b + 1) + 8) hL l5 hc (by omega)
  have b3 := (buildBound_num (R := 3 * Nat.log 2 (n + 1) + 8) h hc (by omega)).trans
    (Nat.mul_le_mul_left 787 (Nat.mul_le_mul_right (L ^ 2) hbs))
  have b4 : cancelCost b ≤ 20 * (s * L) := by
    have h7 : Nat.clog 2 (4 * b) ≤ L + 2 := by
      apply Nat.clog_le_of_le_pow
      have h8 := (Nat.le_pow_clog (by norm_num : 1 < 2) b).trans (Nat.pow_le_pow_right (by norm_num) l5)
      calc 4 * b ≤ 4 * 2 ^ L := by omega
        _ = 2 ^ (L + 2) := by ring
    unfold cancelCost
    calc 4 * b * (Nat.clog 2 (4 * b) + 2) ≤ 4 * s * (L + 2 + 2) := by gcongr
      _ = 4 * (s * L) + 16 * s := by ring
      _ ≤ 20 * (s * L) := by omega
  unfold phaseBound
  generalize predBound cM (Nat.clog 2 b) (3 * Nat.log 2 (n + 1) + 8) = P at *
  generalize addBound cM (Nat.clog 2 b) (3 * Nat.log 2 (b + 1) + 8) = Ad at *
  generalize buildBound cM b (3 * Nat.log 2 (n + 1) + 8) = Bu at *
  generalize cancelCost b = Ca at *
  calc 2 * b + 2 * b * (3 * (3 * Nat.log 2 (n + b + 1) + 9)) +
        (2 * (3 * Nat.log 2 (n + 2) + 9) +
          (n + b - 1) / b * (2 * ((3 * Nat.log 2 (n + 2) + 9) * (P + 1)) + P + 1) + 2) +
        ((n + b - 1) / b + 1) * Ad + ((n + b - 1) / b + 1) * (2 * (3 * Nat.log 2 (n + 1) + 9) + 1) + Bu + cPi + Ca
      ≤ 2 * s + 2 * s * (3 * (3 * L + 9)) +
        (2 * (3 * L + 9) + s * (2 * ((3 * L + 9) * (174 * L ^ 2 + 1)) + 174 * L ^ 2 + 1) + 2) +
        (s + 1) * (760 * L ^ 3) + (s + 1) * (2 * (3 * L + 9) + 1) + 787 * (s * L ^ 2) + cPi + 20 * (s * L) := by
        gcongr
    _ = 1804 * (s * L ^ 3) + 4093 * (s * L ^ 2) + 50 * (s * L) + 94 * s + 760 * L ^ 3 + 12 * L + 39 + cPi := by ring
    _ ≤ 7000 * (s * L ^ 3) + cPi := by omega

theorem phaseE_num (h : Logs n b L) : phaseE n b ≤ 470 * (b * L ^ 2) := by
  obtain ⟨p1, -, -⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have l1 := h.l1
  have l6 := h.l6
  have q0 : b ≤ b * L := Nat.le_mul_of_pos_right _ hL
  have q1 : b * L ≤ b * L ^ 2 := Nat.mul_le_mul_left _ p1
  have q4 : L ^ 2 ≤ b * L ^ 2 := Nat.le_mul_of_pos_left _ hb
  unfold phaseE
  calc 8 * b * (6 * Nat.log 2 (n + b + 1) + 19) + 122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 + 2 * b + 20
      ≤ 8 * b * (6 * L + 19) + 122 * (b + 1) * L ^ 2 + 2 * b + 20 := by gcongr
    _ = 122 * (b * L ^ 2) + 48 * (b * L) + 154 * b + 122 * L ^ 2 + 20 := by ring
    _ ≤ 470 * (b * L ^ 2) := by omega

/-- The bound of an assignment. -/
theorem assign_num (h : Logs n b L) (hbs : b ≤ s) (hK : blocks n b ≤ s) :
    3 * updateBound (cW b) (phaseE n b) n b + 1 ≤ 45000 * s * L ^ 3 := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hs : 1 ≤ s := h.b1.trans hbs
  have l2 := h.l2
  have l3 := h.l3
  have q2 : b * L ^ 2 ≤ s * L ^ 3 := Nat.mul_le_mul hbs p2
  have q4 : L ^ 3 ≤ s * L ^ 3 := Nat.le_mul_of_pos_left _ hs
  have a1 := phaseBound_num h (cW_le h) hbs hK (phaseE n b)
  have a2 := phaseE_num h
  unfold updateBound
  rw [Nat.mul_assoc]
  omega

theorem blockE_num (h : Logs n b L) : blockE n b ≤ 2720 * (b * L ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have l1 := h.l1
  have l3 := h.l3
  have l6 := h.l6
  have q0 : b ≤ b * L := Nat.le_mul_of_pos_right _ hL
  have q1 : b * L ≤ b * L ^ 2 := Nat.mul_le_mul_left _ p1
  have q4 : L ^ 2 ≤ b * L ^ 2 := Nat.le_mul_of_pos_left _ hb
  have b3 := buildBound_num (R := 3 * Nat.log 2 (n + 1) + 8) h (cW_le h) (by omega)
  unfold blockE
  generalize buildBound (cW b) b (3 * Nat.log 2 (n + 1) + 8) = Bu at *
  calc 122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 + 3 * Bu + 3 * (b + b * (3 * (3 * Nat.log 2 (n + b + 1) + 9))) + b + 3
      ≤ 122 * (b + 1) * L ^ 2 + 3 * (787 * (b * L ^ 2)) + 3 * (b + b * (3 * (3 * L + 9))) + b + 3 := by gcongr
    _ = 2483 * (b * L ^ 2) + 27 * (b * L) + 85 * b + 122 * L ^ 2 + 3 := by ring
    _ ≤ 2720 * (b * L ^ 2) := by omega

/-- The bound of preprocessing. -/
theorem initE_num (h : Logs n b L) : initE n b ≤ 5490 * ((n + 1) * L ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have hbn := h.bn
  have l3 := h.l3
  have hKb : blocks n b * b ≤ 2 * (n + 1) := by
    have := Nat.div_mul_le_self (n + b - 1) b
    unfold blocks; omega
  have hK : blocks n b ≤ 2 * (n + 1) := (Nat.le_mul_of_pos_right _ hb).trans hKb
  have k1 : blocks n b * blockE n b ≤ 5440 * ((n + 1) * L ^ 2) := by
    calc blocks n b * blockE n b ≤ blocks n b * (2720 * (b * L ^ 2)) := Nat.mul_le_mul_left _ (blockE_num h)
      _ = 2720 * (blocks n b * b) * L ^ 2 := by ring
      _ ≤ 2720 * (2 * (n + 1)) * L ^ 2 := by gcongr
      _ = 5440 * ((n + 1) * L ^ 2) := by ring
  have k2 : n * (3 * Nat.log 2 (n + 1) + 11) ≤ 14 * ((n + 1) * L ^ 2) := by
    calc n * (3 * Nat.log 2 (n + 1) + 11) ≤ (n + 1) * (14 * L ^ 2) := by
          apply Nat.mul_le_mul (Nat.le_succ n); omega
      _ = 14 * ((n + 1) * L ^ 2) := by ring
  have k3 : n + 1 ≤ (n + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  unfold initE
  omega

/-- The bound of a query. -/
theorem ask_num (h : Logs n b L) :
    4 * (b + b * (3 * (3 * Nat.log 2 (n + b + 1) + 9)) + 1) ≤ 152 * b * L := by
  have l1 := h.l1
  have hb := h.b1
  have q0 : b ≤ b * L := Nat.le_mul_of_pos_right _ h.L1
  calc 4 * (b + b * (3 * (3 * Nat.log 2 (n + b + 1) + 9)) + 1)
      ≤ 4 * (b + b * (3 * (3 * L + 9)) + 1) := by gcongr
    _ = 36 * (b * L) + 112 * b + 4 := by ring
    _ ≤ 152 * (b * L) := by omega
    _ = 152 * b * L := (Nat.mul_assoc _ _ _).symm

end Num

end RangeLIS.SqrtAlg
