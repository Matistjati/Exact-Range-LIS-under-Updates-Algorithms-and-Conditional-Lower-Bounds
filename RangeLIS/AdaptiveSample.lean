import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# The pivot sample: counting (R4 Monte Carlo)

`RESULT.md` §4: "a hidden uniform sample S of s positions". The sample space is every subset
of size `s` of the positions `0 .. n-1` (uniform, **without replacement, fixed size**), each
equally likely, so a probability is a count divided by `n.choose s`.

* `card_samples`: there are `n.choose s` samples;
* `card_disjoint`: the samples missing a fixed set `C` of positions number `(n - #C).choose s`;
* `card_mem_mul`: a fixed position `x < n` lies in `s · (n.choose s) / n` samples
  (`Pr[x ∈ S] = s/n`);
* `choose_mul_pow_le`: `(n-m).choose s · n^s ≤ n.choose s · (n-m)^s`
  (`Pr[S misses m fixed positions] ≤ (1 - m/n)^s`);
* `choose_le_exp`: the same `≤ exp(-s·m/n)`, and `exp_le_inv_of_log`: with
  `s ≥ (n/m)·log K` it is `≤ 1/K`.
-/

namespace RangeLIS.Adaptive

open Finset

/-- The sample space: subsets of size `s` of the positions `0 .. n-1`. -/
def samples (n s : ℕ) : Finset (Finset ℕ) := (range n).powersetCard s

theorem card_samples (n s : ℕ) : (samples n s).card = n.choose s := by
  simp [samples]

theorem mem_samples {n s : ℕ} {S : Finset ℕ} : S ∈ samples n s ↔ S ⊆ range n ∧ S.card = s :=
  mem_powersetCard

open Classical in
/-- The samples that miss a fixed set `C` of positions. -/
theorem card_disjoint (n s : ℕ) (C : Finset ℕ) (hC : C ⊆ range n) :
    ((samples n s).filter fun S => Disjoint S C).card = (n - C.card).choose s := by
  have : (samples n s).filter (fun S => Disjoint S C) = (range n \ C).powersetCard s := by
    ext S
    simp only [mem_filter, mem_samples, mem_powersetCard, subset_sdiff]
    tauto
  rw [this, card_powersetCard, card_sdiff_of_subset hC, card_range]

open Classical in
/-- `Pr[x ∈ S] = s/n` for a position `x < n`, in counts. -/
theorem card_mem_mul (n s x : ℕ) (hx : x < n) :
    ((samples n s).filter fun S => x ∈ S).card * n = n.choose s * s := by
  have hsplit := card_filter_add_card_filter_not (s := samples n s) (fun S => x ∈ S)
  have hdis : ((samples n s).filter fun S => ¬ x ∈ S).card = (n - 1).choose s := by
    have := card_disjoint n s {x} (by simpa using hx)
    rw [card_singleton] at this
    rw [← this]; congr 1; ext S; simp
  rw [hdis, card_samples] at hsplit
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_one_sub_one] at hsplit
  rcases s with _ | k
  · simp only [Nat.choose_zero_right] at hsplit
    have h0 : ((samples (m + 1) 0).filter fun S => x ∈ S).card = 0 := by omega
    rw [h0]; simp
  · rw [Nat.choose_succ_succ'] at hsplit
    have h1 : ((samples (m + 1) (k + 1)).filter fun S => x ∈ S).card = m.choose k := by omega
    rw [h1, Nat.mul_comm, Nat.add_one_mul_choose_eq]

/-- `(n-m).choose s · n^s ≤ n.choose s · (n-m)^s`: missing `m` fixed positions has probability at
most `(1 - m/n)^s`. -/
theorem choose_mul_pow_le (n m s : ℕ) :
    (n - m).choose s * n ^ s ≤ n.choose s * (n - m) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    set N := n - m with hN
    have hNn : N ≤ n := by omega
    have key : (N - s) * n ≤ (n - s) * N := by
      rcases Nat.lt_or_ge N s with h | h
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_mul]; exact Nat.zero_le _
      · have h2 : s ≤ n := h.trans hNn
        zify [h, h2]
        nlinarith
    have hpos : 0 < s + 1 := Nat.succ_pos s
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc N.choose (s + 1) * n ^ (s + 1) * (s + 1)
        = (N.choose s * n ^ s) * ((N - s) * n) := by
          rw [show N.choose (s + 1) * n ^ (s + 1) * (s + 1) =
            (N.choose (s + 1) * (s + 1)) * n ^ (s + 1) by ring, Nat.choose_succ_right_eq]; ring
      _ ≤ (n.choose s * N ^ s) * ((n - s) * N) := Nat.mul_le_mul ih key
      _ = n.choose (s + 1) * N ^ (s + 1) * (s + 1) := by
          rw [show n.choose (s + 1) * N ^ (s + 1) * (s + 1) =
            (n.choose (s + 1) * (s + 1)) * N ^ (s + 1) by ring, Nat.choose_succ_right_eq]; ring

/-- Missing `m` fixed positions: `(n-m).choose s ≤ n.choose s · exp(-s·m/n)`. -/
theorem choose_le_exp (n m s : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    ((n - m).choose s : ℝ) ≤ n.choose s * Real.exp (-(s * m : ℝ) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n - m).choose s : ℝ) * (n : ℝ) ^ s ≤ n.choose s * ((n - m : ℕ) : ℝ) ^ s := by
    exact_mod_cast choose_mul_pow_le n m s
  have hq : ((n - m : ℕ) : ℝ) / n ≤ Real.exp (-(m : ℝ) / n) := by
    have := Real.add_one_le_exp (-(m : ℝ) / n)
    rw [Nat.cast_sub hm]
    calc ((n : ℝ) - m) / n = -(m : ℝ) / n + 1 := by field_simp; ring
      _ ≤ _ := this
  have hq0 : 0 ≤ ((n - m : ℕ) : ℝ) / n := by positivity
  have hpow : (((n - m : ℕ) : ℝ) / n) ^ s ≤ Real.exp (-(s * m : ℝ) / n) := by
    calc (((n - m : ℕ) : ℝ) / n) ^ s ≤ Real.exp (-(m : ℝ) / n) ^ s := pow_le_pow_left₀ hq0 hq s
      _ = Real.exp (-(s * m : ℝ) / n) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hns : (0 : ℝ) < (n : ℝ) ^ s := by positivity
  have h2 : ((n - m).choose s : ℝ) ≤ n.choose s * (((n - m : ℕ) : ℝ) / n) ^ s := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ hns]; exact h1
  calc _ ≤ _ := h2
    _ ≤ _ := by gcongr

/-- The choice of `s`: if `s ≥ (n/m)·log K` (with `K > 0`) then `exp(-s·m/n) ≤ 1/K`. -/
theorem exp_le_inv_of_log (n m s : ℕ) (K : ℝ) (hn : 0 < n) (hm : 0 < m) (hK : 0 < K)
    (hs : (n : ℝ) / m * Real.log K ≤ s) :
    Real.exp (-(s * m : ℝ) / n) ≤ 1 / K := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : -(s * m : ℝ) / n ≤ -Real.log K := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hnR]
    have := mul_le_mul_of_nonneg_right hs hmR.le
    have e : (n : ℝ) / m * Real.log K * m = Real.log K * n := by field_simp
    linarith
  calc Real.exp (-(s * m : ℝ) / n) ≤ Real.exp (-Real.log K) := Real.exp_le_exp.2 hle
    _ = 1 / K := by rw [Real.exp_neg, Real.exp_log hK, one_div]

end RangeLIS.Adaptive
