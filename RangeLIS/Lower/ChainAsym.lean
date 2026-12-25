import RangeLIS.Lower.ChainCost

/-!
# HKNS15's chain: the real-number algebra

Proof file for `Chain.lean`.
* `cbR_le`: `chainBound` as a polynomial in its arguments is `≤ Kfin·E` under polynomial
  hypotheses (with `E = n^{3−ε'}`, `W = n^{−ε'}`, `s = n^{1/2}`).
* the block sizes of `omvChain`: `k2 = ⌊n^θ⌋₊ ∈ [n^θ/2, n^θ]`, `k1 = ⌊k2^γ⌋₊ ∈ [k2^γ/2, k2^γ]`;
  every block instance is above the threshold when `(1+γ)·θ·κ ≤ 1` (`chain_inst`).
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- `chainBound` over the reals (`p = k1`, `r = k2`, `a = nb1`, `b = nb2`). -/
def cbR (kb N p r a b T Kp : ℝ) : ℝ :=
  (a * b) * Kp + kb * (N * N + a * b + 1) +
    (a * (N * (kb * (p + 1)) + (N * (kb * (p + 1)) + (2 * T + kb + N * kb * (p + r + 1))) * b +
        (2 * T + kb + N * kb * (p + r + 1)) * p * p) + N * (kb * (N + 1))) + (a * b) * T

theorem chainBound_eq (kb n k1 k2 : ℕ) (T Kp : ℝ) :
    chainBound kb n k1 k2 T Kp = cbR kb n k1 k2 (nBlk n k1) (nBlk n k2) T Kp := rfl

section Terms

variable {kb N p r a b T Kp Kq K' Cp Cr Ce W s E : ℝ}

theorem t_a2 (hp : 1 ≤ p) (ha : 0 ≤ a) (hap : a * p ≤ 2 * N) : a ≤ 2 * N := by
  nlinarith [mul_le_mul_of_nonneg_left hp ha]

theorem t_ab (ha : 0 ≤ a) (hb : 0 ≤ b) (ha2 : a ≤ 2 * N) (hb2 : b ≤ 2 * N) :
    a * b ≤ 4 * (N * N) := by
  have := mul_le_mul ha2 hb2 hb (by linarith)
  linarith

theorem t_Nb (hN : 1 ≤ N) (hb : 0 ≤ b) (hCr : 0 ≤ Cr) (hW : 0 ≤ W) (hbr : b * r ≤ 2 * N)
    (hrW : 1 ≤ Cr * r * W) (hE : E = N * N * N * W) : N * N * b ≤ 2 * Cr * E := by
  have hN0 : 0 ≤ N := by linarith
  calc N * N * b = N * N * b * 1 := by ring
    _ ≤ N * N * b * (Cr * r * W) := mul_le_mul_of_nonneg_left hrW (by positivity)
    _ = Cr * W * (N * N) * (b * r) := by ring
    _ ≤ Cr * W * (N * N) * (2 * N) := mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = 2 * Cr * E := by rw [hE]; ring

theorem t1 (hab0 : 0 ≤ a * b) (hab : a * b ≤ 4 * (N * N)) (hKq : 0 ≤ Kq) (hs1 : 1 ≤ s)
    (hKp : Kp ≤ Kq * s) (hsE : N * N * s ≤ E) : a * b * Kp ≤ 4 * Kq * E := by
  calc a * b * Kp ≤ a * b * (Kq * s) := mul_le_mul_of_nonneg_left hKp hab0
    _ ≤ (4 * (N * N)) * (Kq * s) := mul_le_mul_of_nonneg_right hab (by positivity)
    _ = 4 * Kq * (N * N * s) := by ring
    _ ≤ 4 * Kq * E := mul_le_mul_of_nonneg_left hsE (by positivity)

theorem t5 (hN : 1 ≤ N) (hp : 1 ≤ p) (ha : 0 ≤ a) (hkb : 0 ≤ kb) (hap : a * p ≤ 2 * N)
    (hN2E : N * N ≤ E) : a * N * kb * (p + 1) ≤ 4 * kb * E := by
  have hN0 : 0 ≤ N := by linarith
  calc a * N * kb * (p + 1) ≤ a * N * kb * (2 * p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * kb * N * (a * p) := by ring
    _ ≤ 2 * kb * N * (2 * N) := mul_le_mul_of_nonneg_left hap (by positivity)
    _ = 4 * kb * (N * N) := by ring
    _ ≤ 4 * kb * E := mul_le_mul_of_nonneg_left hN2E (by positivity)

theorem t6 (hN : 1 ≤ N) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hkb : 0 ≤ kb)
    (hap : a * p ≤ 2 * N) (hNb : N * N * b ≤ 2 * Cr * E) :
    a * b * N * kb * (p + 1) ≤ 8 * kb * Cr * E := by
  have hN0 : 0 ≤ N := by linarith
  calc a * b * N * kb * (p + 1) ≤ a * b * N * kb * (2 * p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * kb * N * b * (a * p) := by ring
    _ ≤ 2 * kb * N * b * (2 * N) := mul_le_mul_of_nonneg_left hap (by positivity)
    _ = 4 * kb * (N * N * b) := by ring
    _ ≤ 4 * kb * (2 * Cr * E) := mul_le_mul_of_nonneg_left hNb (by positivity)
    _ = 8 * kb * Cr * E := by ring

theorem t7 (hN : 1 ≤ N) (hp : 1 ≤ p) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K')
    (hCe : 0 ≤ Ce) (hW : 0 ≤ W) (hap : a * p ≤ 2 * N) (hbr : b * r ≤ 2 * N)
    (hT1 : T ≤ K' * Ce * W * p * r * N) (hE : E = N * N * N * W) :
    3 * (a * b * T) ≤ 12 * K' * Ce * E := by
  have hN0 : 0 ≤ N := by linarith
  calc 3 * (a * b * T) ≤ 3 * (a * b * (K' * Ce * W * p * r * N)) := by
        have := mul_le_mul_of_nonneg_left hT1 (mul_nonneg ha hb); linarith
    _ = 3 * K' * Ce * W * N * ((a * p) * (b * r)) := by ring
    _ ≤ 3 * K' * Ce * W * N * ((2 * N) * (2 * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hap hbr (by positivity) (by positivity)
    _ = 12 * K' * Ce * E := by rw [hE]; ring

theorem t9 (hN : 1 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hkb : 0 ≤ kb) (hap : a * p ≤ 2 * N)
    (hbr : b * r ≤ 2 * N) (hb2 : b ≤ 2 * N) (hNb : N * N * b ≤ 2 * Cr * E)
    (hNa : N * N * a ≤ 2 * Cp * E) :
    N * kb * (p + r + 1) * (a * b) ≤ kb * (4 * Cr + 8 * Cp) * E := by
  have hN0 : 0 ≤ N := by linarith
  have e : N * kb * (p + r + 1) * (a * b) =
      kb * (N * b * (a * p) + N * a * (b * r) + N * (a * b)) := by ring
  have h1 : N * b * (a * p) ≤ N * b * (2 * N) := mul_le_mul_of_nonneg_left hap (by positivity)
  have h2 : N * a * (b * r) ≤ N * a * (2 * N) := mul_le_mul_of_nonneg_left hbr (by positivity)
  have h3 : N * a * b ≤ N * a * (2 * N) := mul_le_mul_of_nonneg_left hb2 (by positivity)
  have : N * b * (a * p) + N * a * (b * r) + N * (a * b) ≤ (4 * Cr + 8 * Cp) * E := by
    have e1 : N * b * (2 * N) = 2 * (N * N * b) := by ring
    have e2 : N * a * (2 * N) = 2 * (N * N * a) := by ring
    have e3 : N * (a * b) = N * a * b := by ring
    linarith
  rw [e]
  have := mul_le_mul_of_nonneg_left this hkb
  linarith

theorem t10 (hN : 1 ≤ N) (hp : 1 ≤ p) (hr : 1 ≤ r) (ha : 0 ≤ a) (hK : 0 ≤ K') (hT0 : 0 ≤ T)
    (hap : a * p ≤ 2 * N) (hT2 : T ≤ K' * p * r * N) (hprs : p * p * r ≤ s)
    (hsE : N * N * s ≤ E) : 2 * T * p * p * a ≤ 4 * K' * E := by
  have hN0 : 0 ≤ N := by linarith
  calc 2 * T * p * p * a = 2 * T * p * (a * p) := by ring
    _ ≤ 2 * T * p * (2 * N) := mul_le_mul_of_nonneg_left hap (by positivity)
    _ = 4 * p * N * T := by ring
    _ ≤ 4 * p * N * (K' * p * r * N) := mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = 4 * K' * (N * N) * (p * p * r) := by ring
    _ ≤ 4 * K' * (N * N) * s := mul_le_mul_of_nonneg_left hprs (by positivity)
    _ = 4 * K' * (N * N * s) := by ring
    _ ≤ 4 * K' * E := mul_le_mul_of_nonneg_left hsE (by positivity)

theorem t11 (hN : 1 ≤ N) (hp : 1 ≤ p) (hr : 1 ≤ r) (ha : 0 ≤ a) (hkb : 0 ≤ kb)
    (hap : a * p ≤ 2 * N) (hprs : p * p * r ≤ s) (hsE : N * N * s ≤ E) :
    kb * p * p * a ≤ 2 * kb * E := by
  have hN0 : 0 ≤ N := by linarith
  have hps : p ≤ s := by nlinarith
  have hNp : N * p ≤ E := by
    have hs0 : 0 ≤ s := by linarith
    have h1 : N * p ≤ N * s := mul_le_mul_of_nonneg_left hps hN0
    have h2 : N * s ≤ N * N * s :=
      mul_le_mul_of_nonneg_right (by nlinarith : N ≤ N * N) hs0
    linarith
  calc kb * p * p * a = kb * p * (a * p) := by ring
    _ ≤ kb * p * (2 * N) := mul_le_mul_of_nonneg_left hap (by positivity)
    _ = 2 * kb * (N * p) := by ring
    _ ≤ 2 * kb * E := mul_le_mul_of_nonneg_left hNp (by positivity)

theorem t12 (hN : 1 ≤ N) (hp : 1 ≤ p) (hr : 1 ≤ r) (ha : 0 ≤ a) (hkb : 0 ≤ kb)
    (hap : a * p ≤ 2 * N) (hprs : p * p * r ≤ s) (hsE : N * N * s ≤ E) :
    N * kb * (p + r + 1) * p * p * a ≤ 6 * kb * E := by
  have hN0 : 0 ≤ N := by linarith
  have hprr : p + r + 1 ≤ 3 * (p * r) := by nlinarith
  calc N * kb * (p + r + 1) * p * p * a = N * kb * p * (p + r + 1) * (a * p) := by ring
    _ ≤ N * kb * p * (3 * (p * r)) * (a * p) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hprr (by positivity)
    _ ≤ N * kb * p * (3 * (p * r)) * (2 * N) := mul_le_mul_of_nonneg_left hap (by positivity)
    _ = 6 * kb * (N * N) * (p * p * r) := by ring
    _ ≤ 6 * kb * (N * N) * s := mul_le_mul_of_nonneg_left hprs (by positivity)
    _ = 6 * kb * (N * N * s) := by ring
    _ ≤ 6 * kb * E := mul_le_mul_of_nonneg_left hsE (by positivity)

theorem t13 (hN : 1 ≤ N) (hkb : 0 ≤ kb) (hN2E : N * N ≤ E) : N * kb * (N + 1) ≤ 2 * kb * E := by
  have h : N * (N + 1) ≤ 2 * (N * N) := by nlinarith
  calc N * kb * (N + 1) = kb * (N * (N + 1)) := by ring
    _ ≤ kb * (2 * (N * N)) := mul_le_mul_of_nonneg_left h hkb
    _ ≤ kb * (2 * E) := mul_le_mul_of_nonneg_left (by linarith) hkb
    _ = 2 * kb * E := by ring

end Terms

/-- The polynomial bound. -/
theorem cbR_le (kb N p r a b T Kp Kq K' Cp Cr Ce W s E : ℝ)
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hap : a * p ≤ 2 * N)
    (hbr : b * r ≤ 2 * N) (hkb : 0 ≤ kb) (hK : 0 ≤ K') (hKq : 0 ≤ Kq) (hCp : 0 ≤ Cp)
    (hCr : 0 ≤ Cr) (hCe : 0 ≤ Ce) (hW : 0 ≤ W) (hpW : 1 ≤ Cp * p * W) (hrW : 1 ≤ Cr * r * W)
    (hT0 : 0 ≤ T) (hT1 : T ≤ K' * Ce * W * p * r * N) (hT2 : T ≤ K' * p * r * N)
    (hs1 : 1 ≤ s) (hprs : p * p * r ≤ s) (hKp : Kp ≤ Kq * s) (hE : E = N * N * N * W)
    (hsE : N * N * s ≤ E) :
    cbR kb N p r a b T Kp ≤
      (4 * Kq + 24 * kb + 8 * kb * Cp + 12 * kb * Cr + 12 * K' * Ce + 4 * K') * E := by
  have hN0 : 0 ≤ N := by linarith
  have hN2E : N * N ≤ E := by nlinarith
  have hE1 : 1 ≤ E := by nlinarith
  have ha2 := t_a2 hp ha hap
  have hb2 := t_a2 hr hb hbr
  have hab := t_ab ha hb ha2 hb2
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hNb := t_Nb hN hb hCr hW hbr hrW hE
  have hNa := t_Nb hN ha hCp hW hap hpW hE
  have x1 := t1 hab0 hab hKq hs1 hKp hsE
  have x3 : kb * (a * b) ≤ 4 * kb * E := by
    have := mul_le_mul_of_nonneg_left hab hkb
    have := mul_le_mul_of_nonneg_left hN2E hkb
    linarith
  have x5 := t5 hN hp ha hkb hap hN2E
  have x6 := t6 hN hp ha hb hkb hap hNb
  have x7 := t7 hN hp hr ha hb hK hCe hW hap hbr hT1 hE
  have x9 := t9 hN ha hb hkb hap hbr hb2 hNb hNa
  have x10 := t10 hN hp hr ha hK hT0 hap hT2 hprs hsE
  have x11 := t11 hN hp hr ha hkb hap hprs hsE
  have x12 := t12 hN hp hr ha hkb hap hprs hsE
  have x13 := t13 hN hkb hN2E
  have y1 := mul_le_mul_of_nonneg_left hN2E hkb
  have y2 := mul_le_mul_of_nonneg_left hE1 hkb
  have e : cbR kb N p r a b T Kp = a * b * Kp + kb * (N * N) + kb * (a * b) + kb +
      a * N * kb * (p + 1) + a * b * N * kb * (p + 1) + 3 * (a * b * T) + kb * (a * b) +
      N * kb * (p + r + 1) * (a * b) + 2 * T * p * p * a + kb * p * p * a +
      N * kb * (p + r + 1) * p * p * a + N * kb * (N + 1) := by unfold cbR; ring
  rw [e]
  linarith

end RangeLIS.Lower.Infer
