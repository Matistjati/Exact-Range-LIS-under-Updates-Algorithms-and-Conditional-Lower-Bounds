import RangeLIS.LowerRand.Step

/-!
# From the hypotheses on the structure to the error bound of the chain

Proof file (no trusted definitions).
* `good_bound`: for a fixed array and a fixed valid transcript, a single copy fails a given
  query (build over budget, Markov `1/24`; transcript over budget, Markov `1/24`; wrong answer,
  `1/3`) on at most `5/12` of the coins.
* `step_bound`: hence every ideal step of `asmR` inside `romvChain` has at most
  `C·(35/36)^m·|Ω|` bad coins.
* `romv_correct_at`: with the coupling (`couple_bound`), the real chain is correct with
  probability at least `2/3`.
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

theorem length_eq_num : ∀ ops : List Op, ops.length = numAssign ops + numQuery ops
  | [] => rfl
  | Op.assign p y :: ops => by
    rw [numAssign_cons_assign, numQuery_cons_assign, List.length_cons, length_eq_num ops]; omega
  | Op.query l r :: ops => by
    rw [numAssign_cons_query, numQuery_cons_query, List.length_cons, length_eq_num ops]; omega

theorem pr_eq {Ω : Type*} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    pr p = ((univ.filter p).card : ℝ) / Fintype.card Ω := by
  unfold pr; congr

section Good

variable (D : RRLStruct) {cP KP cU a b : ℝ}

/-- **One copy fails a query with probability at most `5/12`.** -/
theorem good_bound (hD : D.RCorrect) (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (hcU : 0 ≤ cU) (h n R C : ℕ) (arr : List ℤ) (O : List Op) (harr : arr ≠ [])
    (hah : arr.length ≤ h) (hOh : O.length ≤ h) (hv : ValidOps arr.length O)
    (hA : numAssign O ≤ n * R) (hQ : numQuery O ≤ n * C) (g : ℕ) (hg : g < numQuery O) :
    ((univ.filter (fun x : D.Coin h => ¬ (
        (D.build h x arr).2 ≤ budPre cP KP arr.length ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ budRun cU a b n arr.length R C ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?))).card
      : ℝ) ≤ 5 / 12 * Fintype.card (D.Coin h) := by
  classical
  set N := arr.length
  set S1 := univ.filter (fun x : D.Coin h => budPre cP KP N < (D.build h x arr).2)
  set S2 := univ.filter (fun x : D.Coin h =>
    budRun cU a b n N R C < ((D.inst h x).exec (D.build h x arr).1 O).2.2)
  set S3 := univ.filter (fun x : D.Coin h =>
    ¬ ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)
  have hsub : univ.filter (fun x : D.Coin h => ¬ (
        (D.build h x arr).2 ≤ budPre cP KP N ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ budRun cU a b n N R C ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)) ⊆
      S1 ∪ S2 ∪ S3 := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, not_and_or, not_le] at hx
    simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hc : (0 : ℝ) < Fintype.card (D.Coin h) := by exact_mod_cast Fintype.card_pos
  -- Markov for the build
  have h1 : (S1.card : ℝ) ≤ Fintype.card (D.Coin h) / 24 :=
    markov_card (fun x => ((D.build h x arr).2 : ℝ)) (fun _ => Nat.cast_nonneg _) _ (hpre h arr hah)
      _ (fun x hx => Nat.lt_of_floor_lt hx)
  -- Markov for the transcript
  have hU : 0 ≤ cU * (N : ℝ) ^ a := mul_nonneg hcU (by positivity)
  have hQ' : 0 ≤ cU * (N : ℝ) ^ b := mul_nonneg hcU (by positivity)
  have hE2 := hcost h arr O harr hah hOh hv
  have hAr : (numAssign O : ℝ) ≤ n * R := by exact_mod_cast hA
  have hQr : (numQuery O : ℝ) ≤ n * C := by exact_mod_cast hQ
  have h2 : (S2.card : ℝ) ≤ Fintype.card (D.Coin h) / 24 := by
    refine markov_card (fun x => (((D.inst h x).exec (D.build h x arr).1 O).2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (((N : ℝ) + n * R) * (cU * (N : ℝ) ^ a) + ((N : ℝ) + n * C) * (cU * (N : ℝ) ^ b)) ?_ _
      (fun x hx => Nat.lt_of_floor_lt hx)
    refine hE2.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hAr hU, mul_le_mul_of_nonneg_right hQr hQ']
  -- correctness
  have h3 : (S3.card : ℝ) ≤ Fintype.card (D.Coin h) / 3 := by
    have hp := hD h arr O hah hOh hv g hg
    unfold pr at hp
    rw [le_div_iff₀ hc] at hp
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (D.Coin h)))
      (fun x : D.Coin h =>
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)
    rw [card_univ] at hsum
    have hsum' : ((univ.filter (fun x : D.Coin h =>
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)).card
        : ℝ) + S3.card = Fintype.card (D.Coin h) := by exact_mod_cast hsum
    have e : (2 / 3 : ℝ) * Fintype.card (D.Coin h) ≤ ((univ.filter (fun x : D.Coin h =>
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)).card
        : ℝ) := by
      convert hp using 3
      ext x; simp only [Finset.mem_filter]; rfl
    linarith
  have hu := card_le_card hsub
  have hu2 := card_union_le (S1 ∪ S2) S3
  have hu1 := card_union_le S1 S2
  have : (((univ.filter (fun x : D.Coin h => ¬ (
        (D.build h x arr).2 ≤ budPre cP KP N ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ budRun cU a b n N R C ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?))).card
        : ℕ) : ℝ) ≤ S1.card + S2.card + S3.card := by exact_mod_cast hu.trans (hu2.trans (by omega))
  linarith

/-- **Few bad coins per ideal step** of `asmR` with the budgets of `romvChain`. -/
theorem step_bound (fam : GFam) (kb : ℕ) (hD : D.RCorrect) (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (hcU : 0 ≤ cU)
    (hgad : ∀ R C M, 0 < R → ∃ G : Gadget C R M, G.toGadgetData = fam.data R C M ∧
      (fam.init R C M).map some = G.arr (fun _ => false))
    (n m H R C n3 : ℕ) (Mb : ℕ → ℕ → Bool) (hR : 0 < R) (hH1 : (fam.init R C Mb).length ≤ H)
    (hH2 : n * (R + C) ≤ H) (seg : List Pair) (hseg : seg.length < n) (u v : ℕ → Bool) :
    ((badSet (fun ω : Fin (2 * m) → D.Coin H =>
        asmR fam kb D H (2 * m) ω (budPre cP KP) (budRun cU a b n)) C R n3 Mb seg u v).card : ℝ) ≤
      C * ((35 / 36) ^ m * (Fintype.card (D.Coin H) : ℝ) ^ (2 * m)) := by
  obtain ⟨G, hdata, hinit⟩ := hgad R C Mb hR
  have hG : ∀ i, i < R → (fam.data R C Mb).tpos i < (fam.init R C Mb).length := by
    intro i hi
    have := G.tpos_lt (fun _ => false) i hi
    rw [← hinit, List.length_map, hdata] at this
    exact this
  have hne : fam.init R C Mb ≠ [] := by
    intro h0; have := hG 0 hR; rw [h0] at this; exact absurd this (by simp)
  have hbad := asmR_bad fam kb D H (budPre cP KP) (budRun cU a b n) m R C n3 Mb G hdata hinit
    seg u v (by
      intro j hj
      have hOs := oumvOps_snoc C R (fam.data R C Mb) (fun _ => false) seg u v
      have hlen : (seg ++ [(u, v)]).length ≤ n := by simp; omega
      have hA := (numAssign_oumvOps_le C R (fam.data R C Mb) (fun _ => false) (seg ++ [(u, v)])).trans
        (Nat.mul_le_mul_right R hlen)
      have hQ := (numQuery_oumvOps_le C R (fam.data R C Mb) (fun _ => false) (seg ++ [(u, v)])).trans
        (Nat.mul_le_mul_right C hlen)
      refine good_bound D hD hpre hcost hcU H n R C (fam.init R C Mb) _ hne hH1 ?_
        (valid_oumvOps C R _ _ hG _ _) hA hQ _ ?_
      · rw [length_eq_num]; nlinarith
      · rw [hOs, numQuery_append]; omega)
  refine hbad.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast round_numQuery_le C R _ _ u v

end Good

theorem nBlk_le {n k : ℕ} (hk : 1 ≤ k) : nBlk n k ≤ n := by
  unfold nBlk
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp; omega
  · apply Nat.div_le_of_le_mul
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e : (k' + 1) * (n' + 1) = k' * n' + k' + n' + 1 := by ring
    generalize k' * n' = t at e
    omega

theorem chainBound_zero (n k1 k2 : ℕ) (T : ℝ) :
    chainBound 0 n k1 k2 T 0 = (nBlk n k1 : ℝ) * (2 * T * nBlk n k2 + 2 * T * k1 * k1) +
      (nBlk n k1 : ℝ) * nBlk n k2 * T := by
  unfold chainBound; push_cast; ring

/-- `(35/36)^(copiesHalf n) ≤ 1/(48 n⁴)`. -/
theorem copies_err (n : ℕ) : ((35 : ℝ) / 36) ^ copiesHalf n * (48 * (n : ℝ) ^ 4) ≤ 1 := by
  set L := Nat.log 2 (48 * n ^ 4)
  have hL : 48 * n ^ 4 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL' : (48 : ℝ) * (n : ℝ) ^ 4 ≤ 2 ^ (L + 1) := by exact_mod_cast hL.le
  have hp : ((35 : ℝ) / 36) ^ copiesHalf n ≤ (1 / 2) ^ (L + 1) := by
    rw [copiesHalf, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) pow36_le _
  have h2 : ((1 : ℝ) / 2) ^ (L + 1) * 2 ^ (L + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) ≤ 48 * (n : ℝ) ^ 4 := by positivity
  calc ((35 : ℝ) / 36) ^ copiesHalf n * (48 * (n : ℝ) ^ 4)
      ≤ (1 / 2) ^ (L + 1) * 2 ^ (L + 1) :=
        mul_le_mul hp hL' h0 (by positivity)
    _ = 1 := h2

/-- **Correctness of `romvChain` at dimension `n`** (error probability at most `1/3`). -/
theorem romv_correct_at (fam : GFam) (kb kc Hn : ℕ) (D : RRLStruct) {γ θ cP KP cU a b : ℝ}
    (hD : D.RCorrect) (hpre : D.RPreBound cP KP)
    (hcost : D.RAmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (hcU : 0 ≤ cU)
    (hgad : ∀ R C M, 0 < R → ∃ G : Gadget C R M, G.toGadgetData = fam.data R C M ∧
      (fam.init R C M).map some = G.arr (fun _ => false))
    (n : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ dimN1 γ (chainK2 θ n)) (hk2 : 1 ≤ chainK2 θ n)
    (hk1n : dimN1 γ (chainK2 θ n) ≤ n)
    (hH : ∀ M, (fam.init (chainK2 θ n) (dimN1 γ (chainK2 θ n)) M).length ≤
      Hn * (dimN1 γ (chainK2 θ n) * chainK2 θ n) ^ 2)
    (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hvs : vs.length = n) :
    2 / 3 ≤ pr (fun ω : (romvChain fam kb kc Hn D γ θ cP KP cU a b).Seed n =>
      (((romvChain fam kb kc Hn D γ θ cP KP cU a b).alg n ω).runFrom
        (((romvChain fam kb kc Hn D γ θ cP KP cU a b).alg n ω).pre n M).1 vs).1 = vs.map (mv n M)) := by
  classical
  set k1 := dimN1 γ (chainK2 θ n)
  set k2 := chainK2 θ n
  set m := copiesHalf n
  set H := horizon Hn γ θ n
  set X := D.Coin H
  set A : (Fin (2 * m) → X) → OuMvAlg := fun ω =>
    asmR fam kb D H (2 * m) ω (budPre cP KP) (budRun cU a b n)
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
    exact step_bound D fam kb hD hpre hcost hcU hgad n m H k2 k1 n Mb hk2
      ((hH Mb).trans (Nat.le_add_right _ _)) (by simp only [H, horizon]; nlinarith) seg hs u v
  have hcb := couple_bound A kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) n M hn hk1 hk2 β hβ vs hvs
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
  have hΩ' : Fintype.card ((romvChain fam kb kc Hn D γ θ cP KP cU a b).Seed n) =
      Fintype.card X ^ (2 * m) := hΩ
  have hWc : (((Fintype.card X ^ (2 * m) : ℕ)) : ℝ) = W := by push_cast; rfl
  rw [pr_eq, hΩ', le_div_iff₀ (by rw [hWc]; exact hW)]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m) → X)))
    (fun ω => ((chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) (A ω)).runFrom
      ((chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) (A ω)).pre n M).1 vs).1 =
        vs.map (mv n M))
  rw [card_univ, hΩ] at hsum
  have hsum' := congrArg (Nat.cast : ℕ → ℝ) hsum
  push_cast at hsum'
  have hwrong : ((univ.filter (fun ω : Fin (2 * m) → X =>
      ¬ ((chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) (A ω)).runFrom
        ((chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) (A ω)).pre n M).1 vs).1 =
          vs.map (mv n M))).card : ℝ) ≤ W / 3 := by
    refine le_trans ?_ (hcb.trans (hS.trans hfin))
    exact le_of_eq rfl
  have key : (2 / 3 : ℝ) * ((Fintype.card X ^ (2 * m) : ℕ) : ℝ) ≤
      ((univ.filter (fun ω : Fin (2 * m) → X =>
      ((chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) (A ω)).runFrom
        ((chainAlg kc (fun n => dimN1 γ (chainK2 θ n)) (chainK2 θ) (A ω)).pre n M).1 vs).1 =
          vs.map (mv n M))).card : ℝ) := by
    rw [hWc]; push_cast at hsum' ⊢; linarith
  refine key.trans (le_of_eq ?_)
  norm_cast

end RangeLIS.Lower.Rand
