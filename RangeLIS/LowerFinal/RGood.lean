import RangeLIS.LowerFinal.RBud

/-!
# One copy fails a query rarely, under the restricted hypotheses

* `good_boundF`: for a non-empty array with values in `{1, …, 2N}` and a fixed sequence with
  `FinOps`, a copy fails a given query (build over `Bp`, run over `Br`, wrong answer) on at most
  `5/12` of the coins, when `Bp`, `Br` are at least `24×` the expected costs.
* `oumvOps_rank`: the transcript on the ranked family is the ranked transcript.
* `step_boundF`: every ideal step of `asmRS minFam` has at most `C·(35/36)^m·|Ω|` bad coins.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand
open Finset

theorem good_boundF (D : RRLStruct) {cP KP cU a b : ℝ} (hD : D.RCorrectF)
    (hpre : D.RPreBoundF cP KP)
    (hcost : D.RAmortBoundF (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (hcU : 0 ≤ cU) (h n R C : ℕ) (arr : List ℤ) (O : List Op) (harr : arr ≠ [])
    (hsm : SmallArr arr) (hah : arr.length ≤ h) (hOh : O.length ≤ h) (hv : FinOps arr.length O)
    (hA : numAssign O ≤ n * R) (hQ : numQuery O ≤ n * C) (Bp Br : ℕ)
    (hBp : 24 * (KP * (arr.length : ℝ) ^ cP) ≤ Bp)
    (hBr : 24 * (((arr.length : ℝ) + n * R) * (cU * (arr.length : ℝ) ^ a) +
      ((arr.length : ℝ) + n * C) * (cU * (arr.length : ℝ) ^ b)) ≤ Br)
    (g : ℕ) (hg : g < numQuery O) :
    ((univ.filter (fun x : D.Coin h => ¬ (
        (D.build h x arr).2 ≤ Bp ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ Br ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?))).card
      : ℝ) ≤ 5 / 12 * Fintype.card (D.Coin h) := by
  classical
  set N := arr.length
  set S1 := univ.filter (fun x : D.Coin h => Bp < (D.build h x arr).2)
  set S2 := univ.filter (fun x : D.Coin h => Br < ((D.inst h x).exec (D.build h x arr).1 O).2.2)
  set S3 := univ.filter (fun x : D.Coin h =>
    ¬ ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)
  have hsub : univ.filter (fun x : D.Coin h => ¬ (
        (D.build h x arr).2 ≤ Bp ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ Br ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?)) ⊆
      S1 ∪ S2 ∪ S3 := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, not_and_or, not_le] at hx
    simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hc : (0 : ℝ) < Fintype.card (D.Coin h) := by exact_mod_cast Fintype.card_pos
  have h1 : (S1.card : ℝ) ≤ Fintype.card (D.Coin h) / 24 :=
    markov_card (fun x => ((D.build h x arr).2 : ℝ)) (fun _ => Nat.cast_nonneg _) _
      (hpre h arr harr hsm hah) _ (fun x hx => lt_of_le_of_lt hBp (by exact_mod_cast hx))
  have hU : 0 ≤ cU * (N : ℝ) ^ a := mul_nonneg hcU (by positivity)
  have hQ' : 0 ≤ cU * (N : ℝ) ^ b := mul_nonneg hcU (by positivity)
  have hE2 := hcost h arr O harr hsm hah hOh hv
  have hAr : (numAssign O : ℝ) ≤ n * R := by exact_mod_cast hA
  have hQr : (numQuery O : ℝ) ≤ n * C := by exact_mod_cast hQ
  have h2 : (S2.card : ℝ) ≤ Fintype.card (D.Coin h) / 24 := by
    refine markov_card (fun x => (((D.inst h x).exec (D.build h x arr).1 O).2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (((N : ℝ) + n * R) * (cU * (N : ℝ) ^ a) + ((N : ℝ) + n * C) * (cU * (N : ℝ) ^ b)) ?_ _
      (fun x hx => lt_of_le_of_lt hBr (by exact_mod_cast hx))
    refine hE2.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hAr hU, mul_le_mul_of_nonneg_right hQr hQ']
  have h3 : (S3.card : ℝ) ≤ Fintype.card (D.Coin h) / 3 := by
    have hp := hD h arr O harr hsm hah hOh hv g hg
    rw [pr_eq, le_div_iff₀ hc] at hp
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
        (D.build h x arr).2 ≤ Bp ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ Br ∧
        ((D.inst h x).exec (D.build h x arr).1 O).2.1[g]? = (runOps (arr.map some) O).2[g]?))).card
        : ℕ) : ℝ) ≤ S1.card + S2.card + S3.card := by exact_mod_cast hu.trans (hu2.trans (by omega))
  linarith

theorem roundOps_rank (fam : GFam) (R C : ℕ) (M : ℕ → ℕ → Bool) (vOld u v : ℕ → Bool) :
    roundOps C R ((rankFam fam).data R C M) vOld u v =
      (roundOps C R (fam.data R C M) vOld u v).map (mapOp (rk (famVals fam R C M))) := by
  simp only [roundOps, assignOps, queryOps, List.map_append, List.map_map]
  rfl

theorem oumvOps_rank (fam : GFam) (R C : ℕ) (M : ℕ → ℕ → Bool) : ∀ (v₀ : ℕ → Bool) (ps : List Pair),
    oumvOps C R ((rankFam fam).data R C M) v₀ ps =
      (oumvOps C R (fam.data R C M) v₀ ps).map (mapOp (rk (famVals fam R C M)))
  | _, [] => rfl
  | v₀, (u, v) :: ps => by
    simp only [oumvOps, List.map_append]
    rw [roundOps_rank, oumvOps_rank fam R C M v ps]

end RangeLIS.Lower.Final
