import RangeLIS.SqrtIndelDefs
import RangeLIS.SqrtIndelSize

/-!
# Insertions and deletions, counted: computing the lengths

Proofs. `digitsS` is `Nat.size`, `boundS` is `qOf`, and `climbS` finds the `k` of `IsK n k` when it starts below it and
has enough fuel.
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg

theorem digitsS_spec : ∀ n : ℕ, (digitsS n).val = Nat.size n ∧ (digitsS n).cost = Nat.size n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [digitsS]
    by_cases h : n = 0
    · subst h; simp
    · obtain ⟨h1, h2⟩ := ih (n / 2) (by omega)
      have e : Nat.size n = Nat.size (n / 2) + 1 := by
        conv_lhs => rw [← Nat.bit_bodd_div2 n]
        rw [Nat.size_bit (by rw [Nat.bit_bodd_div2]; exact h), Nat.div2_val]
      simp only [h, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, e]
      exact ⟨trivial, by omega⟩

theorem doubleS_spec (u : ℕ) : ∀ fuel e : ℕ, Nat.clog 2 u ≤ e + fuel →
    (doubleS u fuel (2 ^ e)).val = 2 ^ max e (Nat.clog 2 u) ∧ (doubleS u fuel (2 ^ e)).cost ≤ fuel + 1
  | 0, e, h => by
    simp only [doubleS, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨by rw [max_eq_left (by omega)], by omega⟩
  | fuel + 1, e, h => by
    obtain ⟨h1, h2⟩ := doubleS_spec u fuel (e + 1) (by omega)
    rw [pow_succ'] at h1 h2
    simp only [doubleS, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure]
    by_cases hu : u ≤ 2 ^ e
    · have := (Nat.clog_le_iff_le_pow (by norm_num)).2 hu
      simp only [hu, ↓reduceIte]
      exact ⟨by rw [max_eq_left this], by omega⟩
    · have : e < Nat.clog 2 u := by
        by_contra hc
        exact hu ((Nat.clog_le_iff_le_pow (by norm_num)).1 (by omega))
      simp only [hu, ↓reduceIte, h1]
      exact ⟨by rw [max_eq_right (by omega : e + 1 ≤ _), max_eq_right (by omega : e ≤ _)], by omega⟩

theorem boundS_spec (k : ℕ) : (boundS k).val = qOf k ∧ (boundS k).cost ≤ 3 * Nat.size (k + 1) + 3 := by
  have h : Nat.clog 2 ((k + 1) * Nat.size (k + 1)) ≤ 2 + 2 * Nat.size (k + 1) := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
    have h1 := Nat.lt_size_self (k + 1)
    have h2 : Nat.size (k + 1) < 2 ^ Nat.size (k + 1) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ Nat.size (k + 1) * 2 ^ Nat.size (k + 1) := Nat.mul_le_mul h1.le h2.le
      _ = 2 ^ (2 * Nat.size (k + 1)) := by rw [two_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : (doubleS ((k + 1) * Nat.size (k + 1)) (2 * Nat.size (k + 1)) 4).val = qOf k ∧
      (doubleS ((k + 1) * Nat.size (k + 1)) (2 * Nat.size (k + 1)) 4).cost ≤ 2 * Nat.size (k + 1) + 1 :=
    doubleS_spec _ _ 2 h
  obtain ⟨h1, h2⟩ := h12
  obtain ⟨d1, d2⟩ := digitsS_spec (k + 1)
  simp only [boundS, val_bind, cost_bind, cost_tick, d1, d2]
  exact ⟨h1, by omega⟩

theorem climbS_spec {n m : ℕ} (hm : IsK n m) : ∀ fuel k : ℕ, k ≤ m → m ≤ k + fuel →
    (climbS n fuel k).val = m ∧ (climbS n fuel k).cost ≤ (m - k + 1) * (Nat.size (m + 1) + 2) + 1
  | 0, k, h1, h2 => by
    simp only [climbS, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨by omega, by omega⟩
  | fuel + 1, k, h1, h2 => by
    obtain ⟨d1, d2⟩ := digitsS_spec (k + 1)
    have hs : Nat.size (k + 1) ≤ Nat.size (m + 1) := Nat.size_le_size (by omega)
    simp only [climbS, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure, d1, d2]
    by_cases h : (k + 1) * (k + 1) * Nat.size (k + 1) ≤ n
    · have hk : k + 1 ≤ m := by
        by_contra hc
        have := f_mono (show m + 1 ≤ k + 1 by omega)
        have := hm.2; omega
      obtain ⟨i1, i2⟩ := climbS_spec hm fuel (k + 1) hk (by omega)
      simp only [h, ↓reduceIte, i1]
      refine ⟨trivial, ?_⟩
      have : (m - k + 1) * (Nat.size (m + 1) + 2) = (m - (k + 1) + 1) * (Nat.size (m + 1) + 2) +
          (Nat.size (m + 1) + 2) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · have hk : k = m := by
        by_contra hc
        have := f_mono (show k + 1 ≤ m by omega)
        have := hm.1; omega
      simp only [h, ↓reduceIte]
      refine ⟨hk, ?_⟩
      have : 1 * (Nat.size (m + 1) + 2) ≤ (m - k + 1) * (Nat.size (m + 1) + 2) := Nat.mul_le_mul_right _ (by omega)
      omega

end RangeLIS.SqrtIndel
