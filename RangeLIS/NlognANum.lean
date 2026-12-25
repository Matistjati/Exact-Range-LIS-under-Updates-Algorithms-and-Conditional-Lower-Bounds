import RangeLIS.NlognA

/-!
# Point assignments: `O(n log n)` memory

Proofs. The arithmetic of the bounds of `NlognA.lean` for the balanced block length `b = balLen n`, and the run: between two
rebuilds there are at most `n / b` assignments, each creating `O(b L)` nodes (`balAssignT_made`), and a rebuild creates
`O(n L)` (`balBuildT_made`). So `memoryA_le`: the memory is at most `10700 (n + 1) L` after any assignments.
-/

namespace RangeLIS

namespace SqrtAlg

open Steps DynLIS Tally

theorem replayE_num {b N L : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) (hN : Nat.log 2 (N + 1) ≤ L) :
    replayE b N ≤ 112 * (b * L) := by
  have q : b ≤ b * L := Nat.le_mul_of_pos_right _ hL
  have e : b * (3 * (3 * Nat.log 2 (N + 1) + 9)) ≤ 9 * (b * L) + 27 * b := by
    calc _ ≤ b * (3 * (3 * L + 9)) := by gcongr
      _ = _ := by ring
  unfold replayE
  omega

theorem chgE_num {N L : ℕ} (hL : 1 ≤ L) (hN : Nat.log 2 (N + 1) ≤ L) : chgE N + 2 ≤ 74 * L := by
  unfold chgE; omega

theorem blocks_le_n {n b : ℕ} (hb : 1 ≤ b) : blocks n b ≤ n + 1 :=
  (blocks_le n hb).trans (Nat.succ_le_succ (Nat.div_le_self _ _))

theorem phaseM_num {n b L : ℕ} (h : Logs n b L) (hL : Nat.log 2 (2 * (n + 2)) ≤ L) (hB : (n / b + 2) * L ≤ 5 * b) :
    phaseM n b ≤ 2380 * (b * L) := by
  have h1 := replayE_num h.L1 h.b1 h.l1
  have h2 : chgE (n + blocks n b + 1) + 2 ≤ 74 * L := chgE_num h.L1
    ((Nat.log_mono_right (by have := blocks_le_n (n := n) h.b1; omega)).trans hL)
  have h3 : (blocks n b + 1) * (chgE (n + blocks n b + 1) + 2) ≤ 370 * b := by
    calc _ ≤ (n / b + 2) * (74 * L) := Nat.mul_le_mul (Nat.succ_le_succ (blocks_le n h.b1)) h2
      _ = 74 * ((n / b + 2) * L) := by ring
      _ ≤ 74 * (5 * b) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  have h4 : b ≤ b * L := Nat.le_mul_of_pos_right _ h.L1
  have h5 := h.b1
  unfold phaseM
  omega

theorem log_two_mul (n : ℕ) : Nat.log 2 (2 * (n + 2)) = Nat.log 2 (n + 2) + 1 := by
  rw [Nat.mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)

theorem div_balLen_two (n : ℕ) : (n / balLen n + 2) * (Nat.log 2 (n + 2) + 1) ≤ 5 * balLen n := by
  have h1 := div_balLen n
  have h2 := log_le_balLen n
  have h3 := balLen_pos n
  rw [Nat.add_mul]; omega

/-- **The nodes created by one assignment.** -/
theorem balAssignT_made (a : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    (assignT (balAlg.run a ops) x v).made ≤ 4760 * (balLen a.length * (Nat.log 2 (a.length + 2) + 1)) := by
  rw [balAlg_run]
  have h := sqrtAlgB_reach (balLen_pos a.length) a ops
  obtain ⟨e1, e2, -⟩ := h.fields
  obtain ⟨w, ts, h1, h2, -, -⟩ := h
  refine (assignT_made h1 h2 x v).trans ?_
  rw [e1, e2, opsApply_len]
  have := phaseM_num (logs_of (balLen_pos a.length) (balLen_le _)) (log_two_mul _).le (div_balLen_two a.length)
  omega

/-- **The nodes created by preprocessing.** -/
theorem balBuildT_made (a : Arr) :
    (balBuildT a).made ≤ 896 * ((a.length + 1) * (Nat.log 2 (a.length + 2) + 1)) := by
  have e : (balBuildT a).made = (initT (balLen a.length) a).made := by
    simp only [balBuildT, made_bind, made_plain, val_plain, val_lenL, blockS_val, Nat.zero_add]
  have hb := balLen_pos a.length
  have hl := logs_of hb (balLen_le _)
  have h1 := replayE_num hl.L1 hl.b1 hl.l1
  have h2 := balLen_le a.length
  rw [e]
  refine (initT_made _ a).trans ?_
  generalize balLen a.length = b at *
  generalize Nat.log 2 (a.length + 2) + 1 = L at *
  have h3 : blocks a.length b * b ≤ 2 * (a.length + 1) := by
    have := Nat.div_mul_le_self (a.length + b - 1) b
    unfold blocks; omega
  calc _ ≤ blocks a.length b * (4 * (112 * (b * L))) := by gcongr
    _ = 448 * (blocks a.length b * b * L) := by ring
    _ ≤ 448 * (2 * (a.length + 1) * L) := by gcongr
    _ = _ := by ring

/-- **The parts that are not shared**, after any assignments. -/
theorem balAlg_own (a : Arr) (ops : List (ℕ × Option ℤ)) :
    SqState.own (balAlg.run a ops) ≤ 78 * ((a.length + 1) * (Nat.log 2 (a.length + 2) + 1)) := by
  rw [balAlg_run]
  have hb := balLen_pos a.length
  have h := (sqrtAlgB_reach hb a ops).own (run_zero _ a ops)
  rw [opsApply_len] at h
  have hl := logs_of hb (balLen_le _)
  have h1 := blocks_le a.length hb
  have h2 := balLen_le a.length
  have h6 := hl.l6
  have hL := hl.L1
  have hd := Nat.div_mul_le_self a.length (balLen a.length)
  have hq : a.length / balLen a.length ≤ a.length := Nat.div_le_self _ _
  refine h.trans ?_
  generalize balLen a.length = b at *
  generalize Nat.log 2 (a.length + 2) + 1 = L at *
  generalize a.length = n at *
  calc 3 * n + 2 + (blocks n b + 1) * (13 * b * (Nat.log 2 b + 1) + 4 * b + 7)
      ≤ 3 * n + 2 + (n / b + 2) * (13 * b * L + 4 * b + 7) := by
        have h7 : Nat.log 2 b + 1 ≤ L := h6
        have h8 : blocks n b + 1 ≤ n / b + 2 := by omega
        gcongr
    _ = 3 * n + 2 + 13 * ((n / b * b + 2 * b) * L) + 4 * (n / b * b + 2 * b) + 7 * (n / b) + 14 := by ring
    _ ≤ 3 * n + 2 + 13 * ((3 * (n + 1)) * L) + 4 * (3 * (n + 1)) + 7 * n + 14 := by
        gcongr <;> omega
    _ ≤ 39 * ((n + 1) * L) + 38 * (n + 1) := by
        have : 13 * ((3 * (n + 1)) * L) = 39 * ((n + 1) * L) := by ring
        omega
    _ ≤ _ := by
        have : n + 1 ≤ (n + 1) * L := Nat.le_mul_of_pos_right _ hL
        omega

/-! ### The run -/

/-- The nodes created since the last rebuild: those of one build and of the assignments after it. -/
theorem leanRunT_snd (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : (leanRunT a₀ ops).2 ≤
    896 * ((a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1)) +
      (balAlgLean.run a₀ ops).clock * (4760 * (balLen a₀.length * (Nat.log 2 (a₀.length + 2) + 1))) := by
  induction ops using List.reverseRecOn with
  | nil =>
    have e : (leanRunT a₀ []).2 = (balBuildT a₀).made := by
      simp only [leanRunT, List.foldl_nil, leanBuildT, made_bind, made_plain, made_pure, Nat.zero_add, Nat.add_zero]
    rw [e]
    exact (balBuildT_made a₀).trans (Nat.le_add_right _ _)
  | append_singleton ops o ih =>
    have hi := Renew.run_inv (P := balAlg) (per := balPeriod) (Nat.succ_pos _) (per_val a₀) a₀ rfl ops
    have h2 := (Renew.inv_assign hi o.1 o.2).2
    have h3 : balAlgLean.run a₀ (ops ++ [o]) = (Renew.assign balAlg (balAlgLean.run a₀ ops) o.1 o.2).val := by
      simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, List.foldl_append, balAlgLean, renew]
    have h1 : leanRunT a₀ (ops ++ [o]) = leanStep (leanRunT a₀ ops) o := by simp [leanRunT, List.foldl_append]
    change (Renew.assign balAlg (balAlgLean.run a₀ ops) o.1 o.2).val.clock =
      (if (balAlgLean.run a₀ ops).clock + 1 < (balAlgLean.run a₀ ops).period then (balAlgLean.run a₀ ops).clock + 1
        else 0) at h2
    rw [h3, h2, h1]
    unfold leanStep
    rw [leanRunT_fst]
    obtain ⟨⟨a', ops', g1, g2, -⟩, g4, -, -, g7⟩ := hi
    change balAlg.run a' ops' = (balAlgLean.run a₀ ops).inst at g2
    change (balAlgLean.run a₀ ops).arr = _ at g4
    by_cases hc : (balAlgLean.run a₀ ops).clock + 1 < (balAlgLean.run a₀ ops).period
    · have e : (leanAssignT (balAlgLean.run a₀ ops) o.1 o.2).made = (assignT (balAlg.run a' ops') o.1 o.2).made := by
        simp only [leanAssignT, made_bind, made_plain, made_pure, hc, ↓reduceIte, Nat.zero_add, Nat.add_zero, g2]
      have h5 := balAssignT_made a' ops' o.1 o.2
      rw [g1] at h5
      have h6 := add_one_mul (balAlgLean.run a₀ ops).clock
        (4760 * (balLen a₀.length * (Nat.log 2 (a₀.length + 2) + 1)))
      simp only [hc, ↓reduceIte, e]
      omega
    · have e : (leanAssignT (balAlgLean.run a₀ ops) o.1 o.2).made =
          (balBuildT ((opsApply a₀ ops).set o.1 o.2)).made := by
        have hA : ((balAlgLean.run a₀ ops).arr.setIfInBounds o.1 o.2) = ((opsApply a₀ ops).set o.1 o.2).toArray := by
          rw [g4]; simp
        simp only [leanAssignT, made_bind, made_plain, made_pure, hc, ↓reduceIte, Nat.zero_add, Nat.add_zero,
          val_plain, val_writeA, hA, Renew.cells_all]
      have h5 := balBuildT_made ((opsApply a₀ ops).set o.1 o.2)
      rw [List.length_set, g7] at h5
      simp only [hc, ↓reduceIte, e]
      omega

/-- **Memory `O(n log n)`**, after any assignments. -/
theorem memoryA_le (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    memoryA a₀ ops ≤ 10700 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) := by
  have hi := Renew.run_inv (P := balAlg) (per := balPeriod) (Nat.succ_pos _) (per_val a₀) a₀ rfl ops
  have h1 := leanRunT_snd a₀ ops
  have hc := hi.clock
  obtain ⟨⟨a', ops', g1, g2, -⟩, g4, -, -, g7⟩ := hi
  have h2 := balAlg_own a' ops'
  change balAlg.run a' ops' = (balAlgLean.run a₀ ops).inst at g2
  change (balAlgLean.run a₀ ops).arr = _ at g4
  change (balAlgLean.run a₀ ops).clock < _ at hc
  rw [g2, g1] at h2
  have h3 : (balAlgLean.run a₀ ops).arr.size = a₀.length := by rw [g4]; simpa using g7
  unfold memoryA
  rw [leanRunT_fst, h3]
  have h4 : (balAlgLean.run a₀ ops).clock * balLen a₀.length ≤ a₀.length :=
    (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hc)).trans (Nat.div_mul_le_self _ _)
  have h5 : a₀.length + 1 ≤ (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  generalize Nat.log 2 (a₀.length + 2) + 1 = L at *
  have h6 : (balAlgLean.run a₀ ops).clock * (4760 * (balLen a₀.length * L)) ≤ 4760 * ((a₀.length + 1) * L) := by
    calc _ = 4760 * ((balAlgLean.run a₀ ops).clock * balLen a₀.length * L) := by ring
      _ ≤ 4760 * ((a₀.length + 1) * L) := by gcongr; omega
  rw [Nat.mul_assoc]
  omega

end SqrtAlg

end RangeLIS
