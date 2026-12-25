import RangeLIS.StaticCap

/-!
# A transposed-tree node's capped kernel from SO: the counted cost

Added 2026-11-18 (agent "staticcap"), NEEDS REVIEW. Definitions: `StaticCapDefs.lean`; the unit
is SO's (`StaticDefs.lean` header). With `m = |D|` and `L = ⌊log₂ m⌋ + 1`:

* `cSeek_cost`, `cSweep_cost`: the costed sweep pays at most `B + 1` per oracle call that
  `capSeek`/`capSweep` count, plus `2` per row and `1`, when every oracle answer costs `≤ B`.
* `soQ_cost`: one window of the compact grid costs at most `7 L² + 1` (`sQuery_cost`).
* `scNode_cost`: `scNode τ n D` costs at most `80 (m+1) L² + 14 m L² + 16 m + 2`, for every `τ`,
  `n` and every list `D` (no sortedness needed for the count): SO's build (`sBuild_cost`), at
  most `2m` SO queries (`capSweep_all_cost`), and `O(m)` passes.
* `scNode_cost_le`: hence at most `112 (m+1) L²`, independent of `τ`.
-/

namespace RangeLIS

theorem cSeek_cost (Q : ℕ → ℕ → ℕ × ℕ) {B : ℕ} (hQ : ∀ x y, (Q x y).2 ≤ B) (τ s fuel b : ℕ) :
    (cSeek Q τ s fuel b).2 ≤ (capSeek (fun x y => (Q x y).1) τ s fuel b).2 * (B + 1) + 1 := by
  induction fuel generalizing b with
  | zero => simp [cSeek, capSeek]
  | succ fuel ih =>
    have hq := hQ s b
    simp only [cSeek, capSeek]
    split_ifs
    · simp only; omega
    · simp only
      have := ih (b + 1)
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem cSweep_cost (Q : ℕ → ℕ → ℕ × ℕ) {B : ℕ} (hQ : ∀ x y, (Q x y).2 ≤ B) (N τ rows s b : ℕ) :
    (cSweep Q N τ rows s b).2.2 ≤
      (capSweep (fun x y => (Q x y).1) N τ rows s b).2.2 * (B + 1) + 2 * rows + 1 := by
  induction rows generalizing s b with
  | zero => simp [cSweep, capSweep]
  | succ rows ih =>
    simp only [cSweep, capSweep]
    have h1 := cSeek_cost Q hQ τ s (N + 1 - max b s) (max b s)
    rw [cSeek_fst]
    have h2 := ih (s + 1) (capSeek (fun x y => (Q x y).1) τ s (N + 1 - max b s) (max b s)).1
    rw [Nat.add_mul]
    omega

theorem soQ_cost (a : Arr) (x y : ℕ) :
    (soQ (sBuild a).1 x y).2 ≤ 7 * (Nat.log 2 a.length + 1) ^ 2 + 1 := by
  unfold soQ
  split_ifs
  · simp
  · simp only
    have := sQuery_cost a x (y - 1)
    omega

/-- **The node's counted cost.** -/
theorem scNode_cost (τ n : ℕ) (D : List Pt) :
    (scNode τ n D).2 ≤ 80 * (D.length + 1) * (Nat.log 2 D.length + 1) ^ 2 +
      14 * D.length * (Nat.log 2 D.length + 1) ^ 2 + 16 * D.length + 2 := by
  set a := scArr D
  have ha : a.length = D.length := SC.scArr_length D
  have hb := sBuild_cost a
  obtain ⟨-, hk1, hk2⟩ := sKernel_cost a
  have hi := scIndex_cost a
  have hQ : ∀ x y, (soQ (scIndex a).1.1 x y).2 ≤ 7 * (Nat.log 2 a.length + 1) ^ 2 + 1 :=
    fun x y => by rw [scIndex_idx]; exact soQ_cost a x y
  have hs := cSweep_cost (soQ (scIndex a).1.1) hQ D.length τ D.length 1 1
  have hc := capSweep_all_cost (fun x y => (soQ (scIndex a).1.1 x y).1) D.length τ
  simp only [scNode]
  rw [ha] at hb hQ hs hk2
  generalize (capSweep (fun x y => (soQ (scIndex a).1.1 x y).1) D.length τ D.length 1 1).2.2 = c
    at hs hc
  generalize (Nat.log 2 D.length + 1) ^ 2 = L2 at *
  generalize D.length = m at *
  have hm : c * (7 * L2 + 1 + 1) ≤ 2 * m * (7 * L2 + 2) := Nat.mul_le_mul_right _ hc
  nlinarith

/-- **The node bound of the lead**: `O(m log²(m+1))`, explicitly `112 (m+1) (⌊log₂ m⌋+1)²`,
independent of the cap. -/
theorem scNode_cost_le (τ n : ℕ) (D : List Pt) :
    (scNode τ n D).2 ≤ 112 * (D.length + 1) * (Nat.log 2 D.length + 1) ^ 2 := by
  have h := scNode_cost τ n D
  have hL : 1 ≤ (Nat.log 2 D.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (Nat.log 2 D.length + 1) ^ 2 = L2 at *
  generalize D.length = m at *
  nlinarith

end RangeLIS
