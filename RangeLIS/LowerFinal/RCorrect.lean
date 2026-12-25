import RangeLIS.LowerFinal.RGood

/-!
# Error probability of `romvQ`

* `step_boundF`: each ideal step of `asmRS minFam` (budgets `budPreQ`, `budRunQ`) has at most
  `C·(35/36)^m·|Ω|` bad coin vectors (`asmR_bad` of `LowerRand/Step.lean` on the ranked family,
  `good_boundF` for one copy).
* `chain_correct_gen`: the argument of `romv_correct_at` (coupling and union bound) for any
  coin-indexed OuMv algorithms with that bound.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand
open Finset

theorem step_boundF (D : RRLStruct) (kb : ℕ) {cP : ℕ} {KP cU a b : ℚ} (hD : D.RCorrectF)
    (hpre : D.RPreBoundF (cP : ℝ) (KP : ℝ))
    (hcost : D.RAmortBoundF (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ))
      (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ)))
    (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n m H R C n3 : ℕ) (Mb : ℕ → ℕ → Bool) (hR : 0 < R) (hH1 : (minFam.init R C Mb).length ≤ H)
    (hH2 : n * (R + C) ≤ H) (seg : List Pair) (hseg : seg.length < n) (u v : ℕ → Bool) :
    ((badSet (fun ω : Fin (2 * m) → D.Coin H =>
        asmRS minFam kb D H (2 * m) ω (budPreQ cP KP) (budRunQ cU a b n)) C R n3 Mb seg u v).card
        : ℝ) ≤ C * ((35 / 36) ^ m * (Fintype.card (D.Coin H) : ℝ) ^ (2 * m)) := by
  rw [badSet_RS]
  obtain ⟨G, hdata, hinit⟩ := rankMin_gadget R C Mb hR
  have hne : minFam.init R C Mb ≠ [] := by
    intro h0; have := minFam_tpos R C Mb 0 hR; rw [h0] at this; exact absurd this (by simp)
  have hlV := minFam_vals_le R C Mb
  have hsub : ∀ x ∈ minFam.init R C Mb, x ∈ famVals minFam R C Mb :=
    fun x hx => List.mem_append_left _ hx
  have hbad := asmR_bad (rankFam minFam) kb D H (budPreQ cP KP) (budRunQ cU a b n) m R C n3 Mb
    G hdata hinit seg u v (by
      intro j hj
      have hlen : (seg ++ [(u, v)]).length ≤ n := by simp; omega
      have hA := (numAssign_oumvOps_le C R ((rankFam minFam).data R C Mb) (fun _ => false)
        (seg ++ [(u, v)])).trans (Nat.mul_le_mul_right R hlen)
      have hQ := (numQuery_oumvOps_le C R ((rankFam minFam).data R C Mb) (fun _ => false)
        (seg ++ [(u, v)])).trans (Nat.mul_le_mul_right C hlen)
      have hsmall : SmallArr ((rankFam minFam).init R C Mb) := smallArr_map _ _ hsub hlV
      have hfin : FinOps ((rankFam minFam).init R C Mb).length
          (oumvOps C R ((rankFam minFam).data R C Mb) (fun _ => false) (seg ++ [(u, v)])) := by
        rw [oumvOps_rank]
        change FinOps ((minFam.init R C Mb).map (rk (famVals minFam R C Mb))).length _
        rw [List.length_map]
        exact ⟨smallOps_map _ _ hlV _
            (valid_oumvOps C R _ _ (fun i hi => minFam_tpos R C Mb i hi) _ _)
            (assignIn_oumvOps C R _ (minFam_tval R C Mb hR) _ _),
          queryIn_map _ (queryIn_oumvOps C R _ _ (minFam_query R C Mb) _ _)⟩
      have hOs := oumvOps_snoc C R ((rankFam minFam).data R C Mb) (fun _ => false) seg u v
      refine good_boundF D hD hpre hcost (by exact_mod_cast hcU) H n R C _ _
        (by simpa [rankFam] using hne) hsmall (by simpa [rankFam] using hH1) ?_ hfin hA hQ _ _
        (budPreQ_ge _) (budRunQ_ge hcU ha hb n _ R C) _ ?_
      · rw [length_eq_num]; nlinarith
      · rw [hOs, numQuery_append]; omega)
  refine hbad.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast round_numQuery_le C R _ _ u v

/-- **Correctness of the chain** over any coin-indexed OuMv algorithms whose ideal steps have few
bad coins (the argument of `romv_correct_at`, `LowerRand/Good.lean`). -/
theorem chain_correct_gen {X : Type} [Fintype X] [Nonempty X] (kc n m : ℕ)
    (hm : m = copiesHalf n) (k1f k2f : ℕ → ℕ) (A : (Fin (2 * m) → X) → OuMvAlg) (hn : 1 ≤ n) (hk1 : 1 ≤ k1f n)
    (hk2 : 1 ≤ k2f n) (hk1n : k1f n ≤ n)
    (hstep : ∀ Mb seg u v, seg.length < n →
      ((badSet A (k1f n) (k2f n) n Mb seg u v).card : ℝ) ≤
        k1f n * ((35 / 36) ^ m * (Fintype.card X : ℝ) ^ (2 * m)))
    (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hvs : vs.length = n) :
    2 / 3 ≤ pr (fun ω : Fin (2 * m) → X =>
      ((chainAlg kc k1f k2f (A ω)).runFrom ((chainAlg kc k1f k2f (A ω)).pre n M).1 vs).1 =
        vs.map (mv n M)) := by
  classical
  set k1 := k1f n
  set k2 := k2f n
  set p : ℝ := (35 / 36) ^ m
  have hΩ : Fintype.card (Fin (2 * m) → X) = Fintype.card X ^ (2 * m) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  set W : ℝ := (Fintype.card X : ℝ) ^ (2 * m)
  have hW : (0 : ℝ) < W := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set β : ℕ := ⌊(k1 : ℝ) * (p * W)⌋₊
  have hβ : ∀ Mb seg u v, seg.length < n →
      (badSet A k1 k2 n Mb seg u v).card ≤ β := by
    intro Mb seg u v hs
    apply Nat.le_floor
    exact hstep Mb seg u v hs
  have hcb := couple_bound A kc k1f k2f n M hn hk1 hk2 β hβ vs hvs
  rw [chainBound_zero] at hcb
  -- arithmetic
  have hβr : (β : ℝ) ≤ k1 * (p * W) := Nat.floor_le (by positivity)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1r : (1 : ℝ) ≤ k1 := by exact_mod_cast hk1
  have hk1nr : (k1 : ℝ) ≤ n := by exact_mod_cast hk1n
  have hb1 : (nBlk n k1 : ℝ) ≤ n := by exact_mod_cast nBlk_le hk1
  have hb2 : (nBlk n k2 : ℝ) ≤ n := by exact_mod_cast nBlk_le hk2
  have hb1k : (nBlk n k1 : ℝ) * k1 ≤ 2 * n := by exact_mod_cast nBlk_mul_le hk1 hk1n
  have hp := copies_err n
  rw [← hm] at hp
  have hp0 : 0 ≤ p := by positivity
  set T : ℝ := n * β
  have hT0 : 0 ≤ T := by positivity
  have hTb : T ≤ n * (k1 * (p * W)) := mul_le_mul_of_nonneg_left hβr (by positivity)
  have hS : (nBlk n k1 : ℝ) * (2 * T * nBlk n k2 + 2 * T * k1 * k1) + (nBlk n k1 : ℝ) * nBlk n k2 * T
      ≤ T * (7 * (n : ℝ) ^ 2) := by
    have h0 : (0 : ℝ) ≤ nBlk n k1 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ nBlk n k2 := Nat.cast_nonneg _
    have e1 : (nBlk n k1 : ℝ) * nBlk n k2 ≤ n * n := mul_le_mul hb1 hb2 h0' (by linarith)
    have e2 : (nBlk n k1 : ℝ) * k1 * k1 ≤ 2 * n * n := by
      calc (nBlk n k1 : ℝ) * k1 * k1 ≤ 2 * n * k1 := mul_le_mul_of_nonneg_right hb1k (by linarith)
        _ ≤ 2 * n * n := mul_le_mul_of_nonneg_left hk1nr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left e1 hT0, mul_le_mul_of_nonneg_left e2 hT0]
  have hfin : T * (7 * (n : ℝ) ^ 2) ≤ W / 3 := by
    calc T * (7 * (n : ℝ) ^ 2) ≤ n * (k1 * (p * W)) * (7 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hTb (by positivity)
      _ ≤ n * (n * (p * W)) * (7 * (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hk1nr (by positivity)
      _ = 7 / 48 * W * (p * (48 * (n : ℝ) ^ 4)) := by ring
      _ ≤ 7 / 48 * W * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ W / 3 := by linarith
  -- probability
  have hΩ' : Fintype.card (Fin (2 * m) → X) =
      Fintype.card X ^ (2 * m) := hΩ
  have hWc : (((Fintype.card X ^ (2 * m) : ℕ)) : ℝ) = W := by push_cast; rfl
  rw [pr_eq, hΩ', le_div_iff₀ (by rw [hWc]; exact hW)]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m) → X)))
    (fun ω => ((chainAlg kc k1f k2f (A ω)).runFrom
      ((chainAlg kc k1f k2f (A ω)).pre n M).1 vs).1 =
        vs.map (mv n M))
  rw [card_univ, hΩ] at hsum
  have hsum' := congrArg (Nat.cast : ℕ → ℝ) hsum
  push_cast at hsum'
  have hwrong : ((univ.filter (fun ω : Fin (2 * m) → X =>
      ¬ ((chainAlg kc k1f k2f (A ω)).runFrom
        ((chainAlg kc k1f k2f (A ω)).pre n M).1 vs).1 =
          vs.map (mv n M))).card : ℝ) ≤ W / 3 := by
    refine le_trans ?_ (hcb.trans (hS.trans hfin))
    exact le_of_eq rfl
  have key : (2 / 3 : ℝ) * ((Fintype.card X ^ (2 * m) : ℕ) : ℝ) ≤
      ((univ.filter (fun ω : Fin (2 * m) → X =>
      ((chainAlg kc k1f k2f (A ω)).runFrom
        ((chainAlg kc k1f k2f (A ω)).pre n M).1 vs).1 =
          vs.map (mv n M))).card : ℝ) := by
    rw [hWc]; push_cast at hsum' ⊢; linarith
  refine key.trans (le_of_eq ?_)
  norm_cast

end RangeLIS.Lower.Final
