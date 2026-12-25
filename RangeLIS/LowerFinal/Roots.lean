import RangeLIS.LowerFinal.Defs

/-!
# The computable block sizes are the floors used in `ChainDefs.lean`

* `iroot_eq_floor`: `iroot q m = ⌊x⌋₊` when `x ≥ 0`, `x^q = m`, `q ≥ 1`.
* `k2Q_eq`, `k1Q_eq`, `chainQ_eq`: for `θ, γ > 0`, `chainQ kc γ θ A = omvChain kc γ θ A`.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

theorem iroot_eq_floor (q m : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx0 : 0 ≤ x) (hxq : x ^ q = m) :
    iroot q m = ⌊x⌋₊ := by
  have hq0 : q ≠ 0 := by omega
  have key : ∀ k : ℕ, k ^ q ≤ m ↔ (k : ℝ) ≤ x := by
    intro k
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg k) hx0 hq0, hxq]
    exact_mod_cast Iff.rfl
  have hle : ∀ k : ℕ, k ^ q ≤ m → k ≤ m := fun k hk => (Nat.le_self_pow hq0 k).trans hk
  have h0 : (0 : ℕ) ^ q ≤ m := by rw [zero_pow hq0]; exact Nat.zero_le _
  apply le_antisymm
  · exact Nat.le_floor ((key _).1 (Nat.findGreatest_spec (P := fun k => k ^ q ≤ m)
      (Nat.zero_le m) h0))
  · have hp : ⌊x⌋₊ ^ q ≤ m := (key _).2 (Nat.floor_le hx0)
    exact Nat.le_findGreatest (hle _ hp) hp

theorem iroot_rat (r : ℚ) (hr : 0 < r) (n : ℕ) :
    iroot r.den (n ^ r.num.toNat) = ⌊(n : ℝ) ^ (r : ℝ)⌋₊ := by
  apply iroot_eq_floor _ _ r.den_pos _ (by positivity)
  have hnum : ((r.num.toNat : ℕ) : ℝ) = (r : ℝ) * r.den := by
    have h1 : (0 : ℤ) ≤ r.num := (Rat.num_pos.2 hr).le
    have h2 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg h1
    have h3 : (r : ℝ) * r.den = (r.num : ℝ) := by
      have := Rat.mul_den_eq_num r
      exact_mod_cast this
    rw [h3]; exact_mod_cast h2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), ← hnum, Real.rpow_natCast]
  push_cast; rfl

theorem k2Q_eq (θ : ℚ) (hθ : 0 < θ) (n : ℕ) : k2Q θ n = chainK2 (θ : ℝ) n := by
  unfold k2Q chainK2; rw [iroot_rat θ hθ n]

theorem k1Q_eq (γ : ℚ) (hγ : 0 < γ) (k : ℕ) : k1Q γ k = dimN1 (γ : ℝ) k := by
  unfold k1Q dimN1; rw [iroot_rat γ hγ k]

theorem chainQ_eq (kc : ℕ) (γ θ : ℚ) (hγ : 0 < γ) (hθ : 0 < θ) (A : OuMvAlg) :
    chainQ kc γ θ A = omvChain kc (γ : ℝ) (θ : ℝ) A := by
  unfold chainQ omvChain
  have e2 : k2Q θ = chainK2 (θ : ℝ) := funext (k2Q_eq θ hθ)
  have e1 : (fun n => k1Q γ (k2Q θ n)) = (fun n => dimN1 (γ : ℝ) (chainK2 (θ : ℝ) n)) := by
    funext n; rw [k1Q_eq γ hγ, k2Q_eq θ hθ]
  rw [e1, e2]

end RangeLIS.Lower.Final
