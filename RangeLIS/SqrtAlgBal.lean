import RangeLIS.SqrtAlg

/-!
# Balanced blocks: `O(√n log^(5/2) n)` steps for an assignment

An assignment passes at most `n / b + 1` blocks for `O(L³)` steps each and builds one again for `O(b L²)` steps
(`assign_two`), `L = ⌊log₂ (n + 2)⌋ + 1`. For `b = balLen n = ⌊√(n L)⌋ + 1` both are `O(b L²)` (`balAlg_bounds`), which is
`O(√n L^(5/2))` (`balLen_real`). With `b = ⌊√n⌋ + 1` it is `O(√n L³)` (`sqrtAlg_bounds`).
-/

namespace RangeLIS

namespace SqrtAlg

open Steps DynLIS

variable {n b L cM : ℕ}

/-- One phase, the blocks passed and the block built again apart. -/
theorem phaseBound_two (h : Logs n b L) (hc : cM ≤ 12 * L) (cPi : ℕ) :
    phaseBound cM cPi n b ≤ 5190 * ((blocks n b + 1) * L ^ 3) + 881 * (b * L ^ 2) + cPi := by
  obtain ⟨p1, p2, p3⟩ := pows h.L1
  have hL := h.L1
  have hb := h.b1
  have l1 := h.l1
  have l2 := h.l2
  have l3 := h.l3
  have l4 := h.l4
  have l5 := h.l5
  have q0 : b ≤ b * L := Nat.le_mul_of_pos_right _ hL
  have q1 : b * L ≤ b * L ^ 2 := Nat.mul_le_mul_left _ p1
  have b1 := predBound_num (R := 3 * Nat.log 2 (n + 1) + 8) hL l5 hc (by omega)
  have b2 := addBound_num (R := 3 * Nat.log 2 (b + 1) + 8) hL l5 hc (by omega)
  have b3 := buildBound_num (R := 3 * Nat.log 2 (n + 1) + 8) h hc (by omega)
  have b4 : cancelCost b ≤ 4 * (b * L) + 16 * b := by
    have h7 : Nat.clog 2 (4 * b) ≤ L + 2 := by
      apply Nat.clog_le_of_le_pow
      have h8 := (Nat.le_pow_clog (by norm_num : 1 < 2) b).trans (Nat.pow_le_pow_right (by norm_num) l5)
      calc 4 * b ≤ 4 * 2 ^ L := by omega
        _ = 2 ^ (L + 2) := by ring
    unfold cancelCost
    calc 4 * b * (Nat.clog 2 (4 * b) + 2) ≤ 4 * b * (L + 2 + 2) := by gcongr
      _ = _ := by ring
  unfold phaseBound
  change _ + _ + (_ + blocks n b * _ + _) + (blocks n b + 1) * _ + (blocks n b + 1) * _ + _ + _ + _ ≤ _
  generalize predBound cM (Nat.clog 2 b) (3 * Nat.log 2 (n + 1) + 8) = P at *
  generalize addBound cM (Nat.clog 2 b) (3 * Nat.log 2 (b + 1) + 8) = Ad at *
  generalize buildBound cM b (3 * Nat.log 2 (n + 1) + 8) = Bu at *
  generalize cancelCost b = Ca at *
  generalize blocks n b = K at *
  -- the steps of one block
  have hK : 2 * ((3 * L + 9) * (174 * L ^ 2 + 1)) + 174 * L ^ 2 + 1 + 760 * L ^ 3 + (2 * (3 * L + 9) + 1) + (6 * L + 20) ≤
      5190 * L ^ 3 := by
    calc _ = 1804 * L ^ 3 + 3306 * L ^ 2 + 18 * L + 58 := by ring
      _ ≤ _ := by omega
  calc 2 * b + 2 * b * (3 * (3 * Nat.log 2 (n + b + 1) + 9)) +
        (2 * (3 * Nat.log 2 (n + 2) + 9) + K * (2 * ((3 * Nat.log 2 (n + 2) + 9) * (P + 1)) + P + 1) + 2) +
        (K + 1) * Ad + (K + 1) * (2 * (3 * Nat.log 2 (n + 1) + 9) + 1) + Bu + cPi + Ca
      ≤ 2 * b + 2 * b * (3 * (3 * L + 9)) +
        (2 * (3 * L + 9) + K * (2 * ((3 * L + 9) * (174 * L ^ 2 + 1)) + 174 * L ^ 2 + 1) + 2) +
        (K + 1) * (760 * L ^ 3) + (K + 1) * (2 * (3 * L + 9) + 1) + 787 * (b * L ^ 2) + cPi + (4 * (b * L) + 16 * b) := by
        gcongr
    _ ≤ (K + 1) * (2 * ((3 * L + 9) * (174 * L ^ 2 + 1)) + 174 * L ^ 2 + 1 + 760 * L ^ 3 + (2 * (3 * L + 9) + 1) +
        (6 * L + 20)) + (787 * (b * L ^ 2) + 22 * (b * L) + 72 * b) + cPi := by
        have : 0 ≤ K * (6 * L + 20) + (2 * ((3 * L + 9) * (174 * L ^ 2 + 1)) + 174 * L ^ 2 + 1) := Nat.zero_le _
        nlinarith
    _ ≤ (K + 1) * (5190 * L ^ 3) + 881 * (b * L ^ 2) + cPi := by
        have h1 := Nat.mul_le_mul_left (K + 1) hK
        omega
    _ = _ := by ring

/-- An assignment, the blocks passed and the block built again apart. -/
theorem assign_two (h : Logs n b L) :
    3 * updateBound (cW b) (phaseE n b) n b + 1 ≤ 31200 * ((n / b + 2) * L ^ 3) + 8106 * (b * L ^ 2) := by
  obtain ⟨p1, p2, -⟩ := pows h.L1
  have hL := h.L1
  have l2 := h.l2
  have l3 := h.l3
  have a1 := phaseBound_two h (cW_le h) (phaseE n b)
  have a2 := phaseE_num h
  have a3 := Nat.mul_le_mul_right (L ^ 3) (Nat.succ_le_succ (blocks_le n h.b1))
  have q4 : 2 * L ^ 3 ≤ (n / b + 2) * L ^ 3 := Nat.mul_le_mul_right _ (Nat.le_add_left 2 _)
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at a3
  unfold updateBound
  omega

/-! ### The balanced length -/

/-- `⌊√(n L)⌋ + 1`, with `L = ⌊log₂ (n + 2)⌋ + 1`. -/
def balLen (n : ℕ) : ℕ := Nat.sqrt (n * (Nat.log 2 (n + 2) + 1)) + 1

theorem lt_sq_balLen (n : ℕ) : n * (Nat.log 2 (n + 2) + 1) < balLen n * balLen n := Nat.lt_succ_sqrt _

theorem log_le_self {n : ℕ} (h : 3 ≤ n) : Nat.log 2 (n + 2) + 1 ≤ n := by
  have h1 : n + 2 < 2 ^ n := by
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  exact Nat.log_lt_of_lt_pow (by omega) h1

theorem balLen_pos (n : ℕ) : 1 ≤ balLen n := Nat.le_add_left 1 _

theorem balLen_le (n : ℕ) : balLen n ≤ n + 1 := by
  by_cases h : 3 ≤ n
  · refine Nat.succ_le_succ ?_
    calc _ ≤ Nat.sqrt (n * n) := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (log_le_self h))
      _ = n := Nat.sqrt_eq n
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    refine Nat.sqrt_lt.2 ?_
    rcases this with rfl | rfl | rfl <;> decide

theorem log_le_balLen (n : ℕ) : Nat.log 2 (n + 2) + 1 ≤ balLen n + 1 := by
  by_cases h : 3 ≤ n
  · have h1 := lt_sq_balLen n
    have h2 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (log_le_self h)
    have := Nat.mul_self_lt_mul_self_iff.1 (h2.trans_lt h1)
    omega
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl
    · decide
    · have h1 : 1 ≤ balLen 1 := balLen_pos 1
      have h2 : Nat.log 2 (1 + 2) = 1 := by decide
      omega
    · have h1 : 0 < Nat.sqrt (2 * (Nat.log 2 (2 + 2) + 1)) := Nat.sqrt_pos.2 (by decide)
      have h2 : Nat.log 2 (2 + 2) = 2 := by decide
      unfold balLen
      omega

/-- The number of blocks times `L` is at most the block length. -/
theorem div_balLen (n : ℕ) : n / balLen n * (Nat.log 2 (n + 2) + 1) ≤ balLen n := by
  have h1 := lt_sq_balLen n
  have h2 := Nat.div_mul_le_self n (balLen n)
  have h3 := balLen_pos n
  generalize Nat.log 2 (n + 2) + 1 = L at *
  generalize balLen n = b at *
  have h4 : n / b * L * b ≤ b * b := by
    calc _ = n / b * b * L := by ring
      _ ≤ n * L := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h1.le
  exact Nat.le_of_mul_le_mul_right h4 h3

theorem div_balLen_sqrt (n : ℕ) : n / balLen n ≤ Nat.sqrt n := by
  have h : Nat.sqrt n + 1 ≤ balLen n := Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (balLen_pos n)).2 (h1.trans_le (Nat.mul_le_mul_left _ h)))

/-- `balLen n ≤ (√n + 1) √L`. -/
theorem balLen_real (n : ℕ) : (balLen n : ℝ) ≤ (√n + 1) * √(Nat.log 2 (n + 2) + 1 : ℕ) := by
  have h1 : (Nat.sqrt (n * (Nat.log 2 (n + 2) + 1)) : ℝ) ≤ √(n * (Nat.log 2 (n + 2) + 1) : ℕ) := Real.nat_sqrt_le_real_sqrt
  have h2 : (1 : ℝ) ≤ √(Nat.log 2 (n + 2) + 1 : ℕ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos _
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at h1
  rw [balLen, Nat.cast_add, Nat.cast_one]
  linarith

/-- `balLen n · L² ≤ (√n + 1) L^(5/2)`. -/
theorem balLen_pow (n : ℕ) : (balLen n * (Nat.log 2 (n + 2) + 1) ^ 2 : ℝ) ≤
    (√n + 1) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ (5 / 2 : ℝ) := by
  have h := balLen_real n
  push_cast at h
  have hL : (0 : ℝ) < (Nat.log 2 (n + 2) : ℝ) + 1 := by positivity
  have e : ((Nat.log 2 (n + 2) : ℝ) + 1) ^ (5 / 2 : ℝ) =
      √((Nat.log 2 (n + 2) : ℝ) + 1) * ((Nat.log 2 (n + 2) : ℝ) + 1) ^ 2 := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add hL, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [e, ← mul_assoc]
  gcongr

/-! ### Computing it -/

theorem log2S_spec : ∀ n : ℕ, (log2S n).val = Nat.log 2 n ∧ (log2S n).cost = Nat.log 2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [log2S]
    by_cases h : n ≤ 1
    · have : Nat.log 2 n = 0 := Nat.log_of_lt (by omega)
      simp [h, this]
    · obtain ⟨h1, h2⟩ := ih (n / 2) (by omega)
      have e : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      simp only [h, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, e]
      exact ⟨trivial, by omega⟩

theorem blockS_val (n : ℕ) : (blockS n).val = balLen n := by
  simp only [blockS, val_bind, val_pure, (log2S_spec _).1, rootS_val]; rfl

theorem blockS_cost (n : ℕ) : (blockS n).cost ≤ 3 * (Nat.log 2 (n + 2) + 1) + 3 := by
  have h1 := rootS_cost (n * (Nat.log 2 (n + 2) + 1))
  have h2 : Nat.log 2 (n * (Nat.log 2 (n + 2) + 1) + 1) ≤ 2 * (Nat.log 2 (n + 2) + 1) := by
    have h3 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
    have h4 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
    refine (Nat.log_lt_of_lt_pow (by omega) ?_).le
    rw [two_mul, pow_add]
    calc n * (Nat.log 2 (n + 2) + 1) + 1 ≤ n * (n + 2) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left _ h4)
      _ < (n + 2) * (n + 2) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul h3.le h3.le
  simp only [blockS, cost_bind, cost_tick, cost_pure, (log2S_spec _).1, (log2S_spec _).2]
  generalize (rootS _).cost = r at *
  omega

end SqrtAlg

open Steps SqrtAlg

/-! ### The structure -/

/-- After preprocessing, `balAlg` is `sqrtAlgB (balLen n)`. -/
theorem balAlg_run (a : Arr) (ops : List (ℕ × Option ℤ)) :
    balAlg.run a ops = (sqrtAlgB (balLen a.length)).run a ops := by
  have h : (balAlg.build a).val = ((sqrtAlgB (balLen a.length)).build a).val := by
    change (initS (blockS a.length).val a).val = _
    rw [blockS_val]; rfl
  exact congrArg (fun s => ops.foldl (fun s po => (assignS s po.1 po.2).val) s) h

/-- **Correctness.** -/
theorem balAlg_exact : balAlg.toOneSided.Exact := fun a ops r => by
  have h := sqrtAlgB_exact (balLen_pos a.length) a ops r
  change (askS (balAlg.run a ops) r).val = _
  rw [balAlg_run]; exact h

/-- **Cost**, worst case, every step counted. -/
theorem balAlg_bounds (n : ℕ) : balAlg.Bounds n
    (5510 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 2)
    (170000 * balLen n * (Nat.log 2 (n + 2) + 1) ^ 2)
    (152 * balLen n * (Nat.log 2 (n + 2) + 1)) := by
  have hb := balLen_pos n
  have hbn := balLen_le n
  have hB := sqrtAlgB_bounds hb hbn
  have hl := logs_of hb hbn
  refine ⟨?_, ?_, ?_⟩
  · rintro a rfl
    have h1 := hB.build_le a rfl
    have h3 := blockS_cost a.length
    have e : (balAlg.build a).cost = 1 + ((a.length + 1) + ((blockS a.length).cost +
        ((sqrtAlgB (balLen a.length)).build a).cost)) := by
      change 1 + ((a.length + 1) + ((blockS a.length).cost + (initS (blockS a.length).val a).cost)) = _
      rw [blockS_val]; rfl
    obtain ⟨p1, -, -⟩ := pows hl.L1
    have hL := hl.L1
    rw [Nat.mul_assoc] at h1 ⊢
    generalize Nat.log 2 (a.length + 2) + 1 = L at *
    have k1 : a.length + 1 ≤ (a.length + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    have k2 : L ^ 2 ≤ (a.length + 1) * L ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [e]
    omega
  · rintro a rfl ops x v
    rw [balAlg_run]
    have h := (reach_assign (sqrtAlgB_reach hb a ops) x v).2
    rw [opsApply_len] at h
    refine h.trans ((assign_two hl).trans ?_)
    have h1 := div_balLen a.length
    have h2 := log_le_balLen a.length
    generalize Nat.log 2 (a.length + 2) + 1 = L at *
    generalize balLen a.length = b at *
    have h4 : (a.length / b + 2) * L ≤ 5 * b := by rw [Nat.add_mul]; omega
    calc _ = 31200 * ((a.length / b + 2) * L * L ^ 2) + 8106 * (b * L ^ 2) := by ring
      _ ≤ 31200 * (5 * b * L ^ 2) + 8106 * (b * L ^ 2) := by gcongr
      _ = 164106 * (b * L ^ 2) := by ring
      _ ≤ 170000 * (b * L ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  · rintro a rfl ops r
    rw [balAlg_run]
    exact hB.ask_le a rfl ops r

/-- One assignment in the usual form: `170000 (√n + 1) L^(5/2)`. -/
theorem balAlg_assign_real (a : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    ((balAlg.assign (balAlg.run a ops) x v).cost : ℝ) ≤
      170000 * (√a.length + 1) * (Nat.log 2 (a.length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ) := by
  have h : ((balAlg.assign (balAlg.run a ops) x v).cost : ℝ) ≤ _ :=
    Nat.cast_le.2 ((balAlg_bounds a.length).assign_le a rfl ops x v)
  have h1 := balLen_pow a.length
  push_cast at h
  linarith

/-- **The report is exact.** -/
theorem balReport_exact (a : Arr) (ops : List (ℕ × Option ℤ)) :
    (balReport (balAlg.run a ops)).val = lis (vals (opsApply a ops)) := by
  rw [balAlg_run]; exact (reportS_spec (sqrtAlgB_reach (balLen_pos _) a ops)).1

/-- The report takes one step, in every state. -/
theorem balReport_cost (S : balAlg.St) : (balReport S).cost = 1 := rfl

end RangeLIS
