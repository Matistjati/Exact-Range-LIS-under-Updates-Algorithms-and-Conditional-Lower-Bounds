import RangeLIS.TreeAlgNodeCols

/-!
# One node of a phase: the windows after the phase

Proofs about `newWin` (`TreeAlgDefs.lean`): with the indices of the two sides, it returns every window of the matrix
after the phase (`newWin_val`, from `nodeF_eq` and `nodeFI_eq`), in `(2 cWin + 14) lgn n ^ 2` steps (`newWin_cost`).
-/

namespace RangeLIS.TreeAlg.Node

open Steps SqrtAlg DynLIS

variable {τ n k q : ℕ} {Cold Cnew Cc Cu : ℕ → ℕ → ℕ} {old c u : KS}

/-- The index for the splits above the cut. -/
abbrev idxI (n k : ℕ) (Cc Cu : ℕ → ℕ → ℕ) : KP.PIdx := (zIdx Cc Cu n (k - 1)).1

/-- The index for the splits below the cut. -/
abbrev idxJ (n k : ℕ) (Cc Cu : ℕ → ℕ → ℕ) : KP.PIdx := (zIdx (krev n Cu) (krev n Cc) n (n - (k - 1))).1

theorem win_val {C : ℕ → ℕ → ℕ} {S : KS} (hC : KWin n C) (h : KerOf n C S) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (win n S a b).val = C a b := by rw [(win_spec hC h hb a).1, ite_eq_left hab]

/-- The reversed oracle. -/
theorem win_rev {C : ℕ → ℕ → ℕ} {S : KS} (hC : KWin n C) (h : KerOf n C S) :
    (∀ a b, a ≤ b → b ≤ n → (win n S (n - b) (n - a)).val = krev n C a b) ∧
      ∀ a b, b ≤ n → (win n S (n - b) (n - a)).cost ≤ cWin * lgn n ^ 2 :=
  ⟨fun a b hab _ => win_val hC h (by omega) (by omega), fun _ _ _ => (win_spec hC h (by omega) _).2⟩

/-- **The windows after the phase.** -/
theorem newWin_val (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u a b).val = Cnew a b := by
  rw [← nodeF_eq h hab hb, ← nodeFI_eq]
  unfold newWin nodeFI
  by_cases hk : a < k ∧ k ≤ b
  · have e1 : krev n Cu (n - b) (n - (k - 1)) = Cu (k - 1) b := by
      simp only [krev]; congr 1 <;> omega
    have e2 : krev n Cc (n - (k - 1)) (n - a) = Cc a (k - 1) := by
      simp only [krev]; congr 1 <;> omega
    simp only [idxI, idxJ, hk, and_self, ↓reduceIte, val_bind, val_pure, val_ofPair, zoneValI, e1, e2,
      win_val h.hc hc (show a ≤ k - 1 by omega) (by omega), win_val h.hu hu (show k - 1 ≤ b by omega) hb]
    congr 2
    omega
  · simp only [ite_eq_right hk, val_bind]
    exact win_val h.hold ho hab hb

theorem pQuery_le {C C' : ℕ → ℕ → ℕ} {K : ℕ} (a b : ℕ) :
    (KP.pQuery (zIdx C C' n K).1 a b).2 ≤ 3 * (lgn n + 1) ^ 2 := by
  refine (KP.pQuery_cost _ _ (zIdx_len C C' n K) a b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
  have := zcols_length_le C n K
  have := log_lt_lgn (m := (zLs C n K).length) (n := n) (by rw [zLs, List.length_map]; omega)
  omega

theorem newWin_cost (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) (a : ℕ) {b : ℕ} (hb : b ≤ n) :
    (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u a b).cost ≤ (2 * cWin + 14) * lgn n ^ 2 := by
  have h2 := two_le_lgn n
  have p1 : 2 * lgn n ≤ lgn n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h2
  have e1 : 3 * (lgn n + 1) ^ 2 = 3 * lgn n ^ 2 + 6 * lgn n + 3 := by ring
  have e2 : (2 * cWin + 14) * lgn n ^ 2 = 2 * (cWin * lgn n ^ 2) + 14 * lgn n ^ 2 := by ring
  rw [e2]
  unfold newWin
  simp only [idxI, idxJ, cost_bind, cost_tick, cost_ite, cost_pure, cost_ofPair]
  split_ifs with hk
  · have c1 := (win_spec h.hc hc (show k - 1 ≤ n by omega) a).2
    have c2 := (win_spec h.hu hu hb (k - 1)).2
    have c3 := pQuery_le (n := n) (C := Cc) (C' := Cu) (K := k - 1) a b
    have c4 := pQuery_le (n := n) (C := krev n Cu) (C' := krev n Cc) (K := n - (k - 1)) (n - b) (n - a)
    rw [e1] at c3 c4
    omega
  · have c1 := (win_spec h.hold ho hb a).2
    omega

end RangeLIS.TreeAlg.Node
