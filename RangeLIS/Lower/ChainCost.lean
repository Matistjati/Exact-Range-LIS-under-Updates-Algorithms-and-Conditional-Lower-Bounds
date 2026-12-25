import RangeLIS.Lower.ChainCorrect

/-!
# HKNS15's chain: total time at a fixed `n` (no correctness assumed)

Proof file for `Chain.lean`. If every block instance `(k1, k2, n)` with exactly `n` pairs costs
at most `T` and its preprocessing at most `Kp`, then on `n` vectors the chain costs at most
`chainBound` (`chainAlg_cost`), **whatever `A` answers**. The proof is amortised with the
potential `pot` (ChainRun.lean): each pair pays `D = 2T + kb + n·kb·(k1+k2+1)` (divided by `n`),
a roll back is paid by the `n` pairs before it; per vector at most `B + nb1·k1²` pairs, because
the rows found in a block row are removed (Lemma 2.11) and each costs `≤ k1` pairs (Lemma 2.10).
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- The bound of `chainAlg_cost`: preprocessing `B·Kp + kb·(n² + B + 1)`, then
`Dv + B·T` with `Dv = nb1·(n·kb(k1+1) + (n·kb(k1+1) + D)·nb2 + D·k1²) + n·kb·(n+1)`. -/
noncomputable def chainBound (kb n k1 k2 : ℕ) (T Kp : ℝ) : ℝ :=
  ((nBlk n k1 : ℝ) * nBlk n k2) * Kp + kb * ((n : ℝ) * n + (nBlk n k1 : ℝ) * nBlk n k2 + 1) +
    ((nBlk n k1 : ℝ) * (n * (kb * (k1 + 1)) +
        (n * (kb * (k1 + 1)) + (2 * T + kb + n * kb * (k1 + k2 + 1))) * nBlk n k2 +
        (2 * T + kb + n * kb * (k1 + k2 + 1)) * k1 * k1) + n * (kb * (n + 1))) +
    ((nBlk n k1 : ℝ) * nBlk n k2) * T

theorem chainAlg_step_inv (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (M : ℕ → ℕ → Bool)
    (bs : Blocks A) (v : ℕ → Bool) (hn : 1 ≤ n) (h : AllInv A n (k1f n) (k2f n) M bs) :
    ((chainAlg kb k1f k2f A).step (n, bs) v).1.2.1 = n ∧
      AllInv A n (k1f n) (k2f n) M ((chainAlg kb k1f k2f A).step (n, bs) v).1.2.2 := by
  rw [chainAlg_step]
  exact ⟨rfl, rowLoop_P A kb n (k1f n) (k2f n) v _ _ _
    (fun I _ J _ => askQ_pres A kb n (k1f n) (k2f n) M v I J hn) bs h⟩

/-- Amortised cost of one vector. -/
theorem chainAlg_step_amort (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (hn : 1 ≤ n)
    (T : ℝ) (hT0 : 0 ≤ T) (M : ℕ → ℕ → Bool) (bs : Blocks A) (v : ℕ → Bool)
    (h : AllInv A n (k1f n) (k2f n) M bs)
    (hT : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      ((A.runFrom (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).1 ps).2 : ℝ) ≤ T) :
    (n : ℝ) * ((chainAlg kb k1f k2f A).step (n, bs) v).2 +
        pot kb n (nBlk n (k1f n)) (nBlk n (k2f n)) T ((chainAlg kb k1f k2f A).step (n, bs) v).1.2.2 ≤
      pot kb n (nBlk n (k1f n)) (nBlk n (k2f n)) T bs +
        ((nBlk n (k1f n) : ℝ) * (n * (kb * (k1f n + 1)) +
          (n * (kb * (k1f n + 1)) + (2 * T + kb + n * kb * (k1f n + k2f n + 1))) * nBlk n (k2f n) +
          (2 * T + kb + n * kb * (k1f n + k2f n + 1)) * k1f n * k1f n) + n * (kb * (n + 1))) := by
  rw [chainAlg_step]
  have hA : ∀ I ∈ List.range (nBlk n (k1f n)), ∀ J ∈ List.range (nBlk n (k2f n)),
      Amort (askQ A kb n (k1f n) (k2f n) v I J) (AllInv A n (k1f n) (k2f n) M)
        (pot kb n (nBlk n (k1f n)) (nBlk n (k2f n)) T) n
        (2 * T + kb + n * kb * (k1f n + k2f n + 1)) := by
    intro I hI J hJ bs' u h'
    exact ⟨chainAsk_inv A kb n _ _ M bs' I J u _ hn h',
      chainAsk_amort A kb n _ _ _ _ T M bs' I J u _ (List.mem_range.mp hI) (List.mem_range.mp hJ)
        h' (hT I J)⟩
  have hD : (0 : ℝ) ≤ 2 * T + kb + n * kb * (k1f n + k2f n + 1) := by positivity
  have := rowLoop_cost A kb n (k1f n) (k2f n) v (AllInv A n (k1f n) (k2f n) M)
    (pot kb n (nBlk n (k1f n)) (nBlk n (k2f n)) T) n _ (List.range (nBlk n (k2f n))) hD
    (Nat.cast_nonneg _) (List.range (nBlk n (k1f n))) hA bs h
  simp only [List.length_range] at this
  push_cast
  linarith

theorem chainAlg_runFrom_cost (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (hn : 1 ≤ n)
    (T : ℝ) (hT0 : 0 ≤ T) (M : ℕ → ℕ → Bool)
    (hT : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      ((A.runFrom (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).1 ps).2 : ℝ) ≤ T) :
    ∀ (vs : List (ℕ → Bool)) (bs : Blocks A), AllInv A n (k1f n) (k2f n) M bs →
      (n : ℝ) * ((chainAlg kb k1f k2f A).runFrom (n, bs) vs).2 ≤
        pot kb n (nBlk n (k1f n)) (nBlk n (k2f n)) T bs +
          vs.length * ((nBlk n (k1f n) : ℝ) * (n * (kb * (k1f n + 1)) +
            (n * (kb * (k1f n + 1)) + (2 * T + kb + n * kb * (k1f n + k2f n + 1))) * nBlk n (k2f n) +
            (2 * T + kb + n * kb * (k1f n + k2f n + 1)) * k1f n * k1f n) + n * (kb * (n + 1))) +
          n * ((nBlk n (k1f n) : ℝ) * nBlk n (k2f n)) * T
  | [], bs, h => by
    have := pot_ge A kb n (k1f n) (k2f n) (nBlk n (k1f n)) (nBlk n (k2f n)) T M bs h hT0 hT
    simp only [OMvAlg.runFrom, CharP.cast_eq_zero, mul_zero, List.length_nil, zero_mul, add_zero]
    linarith
  | v :: vs, bs, h => by
    have ha := chainAlg_step_amort kb k1f k2f A n hn T hT0 M bs v h hT
    have hs := (chainAlg_step_inv kb k1f k2f A n M bs v hn h)
    change (n : ℝ) * ((((chainAlg kb k1f k2f A).step (n, bs) v).2 +
      ((chainAlg kb k1f k2f A).runFrom ((chainAlg kb k1f k2f A).step (n, bs) v).1.2 vs).2 : ℕ) : ℝ) ≤ _
    generalize (chainAlg kb k1f k2f A).step (n, bs) v = r at ha hs ⊢
    obtain ⟨⟨o, m, bs'⟩, c⟩ := r
    simp only at ha hs ⊢
    obtain ⟨hm, hs⟩ := hs
    subst hm
    have ih := chainAlg_runFrom_cost kb k1f k2f A _ hn T hT0 M hT vs bs' hs
    simp only [List.length_cons]
    push_cast
    nlinarith [ih, ha]

/-- **Time of `chainAlg` at `n`** (no correctness assumed): if every block instance with exactly
`n` pairs costs at most `T` and its preprocessing at most `Kp`, the total time on `n` vectors is at
most `chainBound`. -/
theorem chainAlg_cost (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (hn : 1 ≤ n) (T Kp : ℝ)
    (hT : ∀ (Mb : ℕ → ℕ → Bool) (ps : List Pair), ps.length = n →
      ((A.run (k1f n) (k2f n) n Mb ps).2 : ℝ) ≤ T)
    (hP : ∀ Mb : ℕ → ℕ → Bool, ((A.pre (k1f n) (k2f n) n Mb).2 : ℝ) ≤ Kp)
    (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hvs : vs.length = n) :
    (((chainAlg kb k1f k2f A).pre n M).2 : ℝ) +
        ((chainAlg kb k1f k2f A).runFrom ((chainAlg kb k1f k2f A).pre n M).1 vs).2 ≤
      chainBound kb n (k1f n) (k2f n) T Kp := by
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg _)
    (hT (fun _ _ => false) (List.replicate n padPair) (by simp))
  have hT' : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      ((A.runFrom (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).1 ps).2 : ℝ) ≤ T :=
    fun I J => cost_of_full A _ T n (hT _)
  have hrun := chainAlg_runFrom_cost kb k1f k2f A n hn T hT0 M hT' vs _
    (allInv_pre A kb k1f k2f n M)
  rw [pot_pre, hvs] at hrun
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- preprocessing
  have hpre : (((chainAlg kb k1f k2f A).pre n M).2 : ℝ) ≤
      ((nBlk n (k1f n) : ℝ) * nBlk n (k2f n)) * Kp +
        kb * ((n : ℝ) * n + (nBlk n (k1f n) : ℝ) * nBlk n (k2f n) + 1) := by
    change ((∑ I ∈ Finset.range (nBlk n (k1f n)), ∑ J ∈ Finset.range (nBlk n (k2f n)),
      (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).2 +
        kb * (n * n + nBlk n (k1f n) * nBlk n (k2f n) + 1) : ℕ) : ℝ) ≤ _
    push_cast
    have hs := Finset.sum_le_sum (fun I (_ : I ∈ Finset.range (nBlk n (k1f n))) =>
      Finset.sum_le_sum (fun J (_ : J ∈ Finset.range (nBlk n (k2f n))) =>
        hP (blockM n (k1f n) (k2f n) M I J)))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [hs]
  unfold chainBound
  have hdiv : ((chainAlg kb k1f k2f A).runFrom ((chainAlg kb k1f k2f A).pre n M).1 vs).2 ≤
      ((nBlk n (k1f n) : ℝ) * (n * (kb * (k1f n + 1)) +
          (n * (kb * (k1f n + 1)) + (2 * T + kb + n * kb * (k1f n + k2f n + 1))) * nBlk n (k2f n) +
          (2 * T + kb + n * kb * (k1f n + k2f n + 1)) * k1f n * k1f n) + n * (kb * (n + 1))) +
        ((nBlk n (k1f n) : ℝ) * nBlk n (k2f n)) * T := by
    rw [← mul_le_mul_iff_of_pos_left hn0]
    have e : ((chainAlg kb k1f k2f A).pre n M).1 = (n, ((chainAlg kb k1f k2f A).pre n M).1.2) := rfl
    rw [e, mul_add]
    linarith [hrun]
  linarith

end RangeLIS.Lower.Infer
