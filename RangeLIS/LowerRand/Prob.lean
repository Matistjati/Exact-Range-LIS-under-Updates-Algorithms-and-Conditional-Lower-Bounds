import RangeLIS.LowerRand.Defs

/-!
# Counting lemmas: Markov's inequality and majority amplification

Proof file (no trusted definitions). `markov_card`: an average at most `E` exceeds `24E` on at
most a `1/24` fraction. `amplify`: if a copy fails with probability at most `5/12`, then among
`2m` independent copies at least `m` fail with probability at most `(35/36)^m` (Chernoff with
the moment generating function at `7/5`; the paper uses Hoeffding with `e^{-k/72}`).
-/

namespace RangeLIS.Lower.Rand

open Finset

/-- Markov, counting form: `#{t ≤ f}·t ≤ Σ f` for `f ≥ 0`. -/
theorem card_mul_le_sum {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (t : ℝ)
    (p : Ω → Prop) [DecidablePred p] (hp : ∀ ω, p ω → t ≤ f ω) :
    ((s.filter p).card : ℝ) * t ≤ ∑ ω ∈ s, f ω := by
  calc ((s.filter p).card : ℝ) * t = ∑ ω ∈ s.filter p, t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ s.filter p, f ω := sum_le_sum (fun ω hω => hp ω (mem_filter.1 hω).2)
    _ ≤ ∑ ω ∈ s, f ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => hf ω)

/-- **Markov**: if the average of `f ≥ 0` is at most `E`, then `f > 24E` for at most
`|Ω|/24` elements. -/
theorem markov_card {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (E : ℝ) (hE : ex f ≤ E) (p : Ω → Prop) [DecidablePred p] (hp : ∀ ω, p ω → 24 * E < f ω) :
    ((univ.filter p).card : ℝ) ≤ Fintype.card Ω / 24 := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ ω, f ω ≤ Fintype.card Ω * E := by
    unfold ex at hE; rw [div_le_iff₀ hc] at hE; linarith
  have h0 : 0 ≤ ∑ ω, f ω := sum_nonneg (fun ω _ => hf ω)
  rcases lt_or_ge 0 E with hE0 | hE0
  · have := card_mul_le_sum univ f hf (24 * E) p (fun ω h => (hp ω h).le)
    have h24 : ((univ.filter p).card : ℝ) * (24 * E) ≤ Fintype.card Ω * E := by linarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
    nlinarith
  · -- `E ≤ 0`: then every `f ω = 0 ≤ 24E` fails `p`
    have hfz : ∀ ω, f ω ≤ 0 := by
      intro ω
      have := single_le_sum (fun ω _ => hf ω) (mem_univ ω)
      nlinarith
    have : univ.filter p = ∅ := by
      apply filter_eq_empty_iff.2
      intro ω _ hpω
      have := hp ω hpω
      have := hfz ω
      have : 0 ≤ E := by
        by_contra hneg
        push_neg at hneg
        nlinarith
      linarith
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- `(35/36)^36 ≤ 1/2`. -/
theorem pow36_le : ((35 : ℝ) / 36) ^ 36 ≤ 1 / 2 := by norm_num

/-- **Amplification.** If `E` holds for at most `5/12` of `X`, then for `2m` independent uniform
draws, `E` holds for at least `m` of them with probability at most `(35/36)^m`. -/
theorem amplify {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E] (m : ℕ)
    (hE : ((univ.filter E).card : ℝ) ≤ 5 / 12 * Fintype.card X) :
    ((univ.filter (fun ω : Fin (2 * m) → X =>
        m ≤ (univ.filter (fun i => E (ω i))).card)).card : ℝ) ≤
      (35 / 36) ^ m * (Fintype.card X : ℝ) ^ (2 * m) := by
  set g : X → ℝ := fun x => (7 / 5 : ℝ) ^ (if E x then 1 else 0 : ℕ) with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  -- one draw
  have hsum1 : ∑ x, g x = Fintype.card X + 2 / 5 * (univ.filter E).card := by
    have e : ∀ x, g x = 1 + 2 / 5 * (if E x then (1 : ℝ) else 0) := by
      intro x; by_cases h : E x <;> simp [hgdef, h] <;> norm_num
    simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum,
      sum_boole]
  have hsum2 : ∑ x, g x ≤ 7 / 6 * Fintype.card X := by rw [hsum1]; linarith
  -- independent draws
  have hprod : ∀ ω : Fin (2 * m) → X,
      ∏ i, g (ω i) = (7 / 5 : ℝ) ^ (univ.filter (fun i => E (ω i))).card := by
    intro ω
    rw [prod_pow_eq_pow_sum, card_filter]
  have hall : ∑ ω : Fin (2 * m) → X, ∏ i, g (ω i) = (∑ x, g x) ^ (2 * m) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * m)) x => g x)]
    simp
  -- Markov on `(7/5)^#fail`
  have hM := card_mul_le_sum univ (fun ω : Fin (2 * m) → X => ∏ i, g (ω i))
    (fun ω => prod_nonneg (fun i _ => hg0 _)) ((7 / 5 : ℝ) ^ m)
    (fun ω : Fin (2 * m) → X => m ≤ (univ.filter (fun i => E (ω i))).card)
    (fun ω h => by rw [hprod]; exact pow_le_pow_right₀ (by norm_num) h)
  rw [hall] at hM
  have hX : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  have hpow : (∑ x, g x) ^ (2 * m) ≤ (7 / 6 * (Fintype.card X : ℝ)) ^ (2 * m) :=
    pow_le_pow_left₀ (sum_nonneg (fun x _ => hg0 x)) hsum2 _
  have e2 : (7 / 6 * (Fintype.card X : ℝ)) ^ (2 * m) =
      (35 / 36) ^ m * (Fintype.card X : ℝ) ^ (2 * m) * (7 / 5) ^ m := by
    rw [mul_pow, pow_mul, pow_mul]
    rw [show ((7 : ℝ) / 6) ^ 2 = 35 / 36 * (7 / 5) by norm_num, mul_pow]
    ring
  have hpos : (0 : ℝ) < (7 / 5) ^ m := by positivity
  have := hM.trans (hpow.trans e2.le)
  exact le_of_mul_le_mul_right this hpos

end RangeLIS.Lower.Rand
