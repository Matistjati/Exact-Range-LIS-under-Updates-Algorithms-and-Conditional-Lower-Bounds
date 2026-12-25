import RangeLIS.Headline.Model
import RangeLIS.BlockCap

/-!
# Headline theorems: the generic proof

`mc_pivots`: any capped structure that answers `min(LIS, τ)` on valid queries, combined with sampled pivots, is
Monte Carlo correct. The counting is `r4_prob_wrong`; what is new is `wrong_iff` (a run has a wrong answer exactly
when the coupled, oracle-answered run has one), which lets any such capped structure replace the one that theorem
was proved for. The last section proves the static blocks exact. No definition here is part of a headline statement.
-/

namespace RangeLIS.Headline

open RangeLIS RangeLIS.Adaptive Finset

variable {Ω Ω' Op : Type*}

/-- Some answer of the real run is wrong iff some answer is wrong on the coupled run. -/
theorem wrong_iff (adv : List ℕ → Op) (ans : Ω → List Op → Op → ℕ) (orc : List Op → Op → ℕ)
    (ω : Ω) (T : ℕ) : Wrong adv ans orc ω T ↔
      ∃ t < T, ans ω (hist adv orc t) (opAt adv orc t) ≠ orc (hist adv orc t) (opAt adv orc t) := by
  constructor
  · exact fun hw => wrong_imp_bad adv ans orc (fun ω h o => ans ω h o = orc h o)
      (fun _ _ _ h => h) ω T hw
  · intro hex
    classical
    obtain ⟨t, h0, hmin⟩ : ∃ t, (t < T ∧ ans ω (hist adv orc t) (opAt adv orc t) ≠
        orc (hist adv orc t) (opAt adv orc t)) ∧ ∀ i < t,
        ans ω (hist adv orc i) (opAt adv orc i) = orc (hist adv orc i) (opAt adv orc i) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by
        by_contra hc
        exact Nat.find_min hex hi ⟨hi.trans (Nat.find_spec hex).1, hc⟩⟩
    have htr := trace_eq_of_good adv ans orc (fun ω h o => ans ω h o = orc h o)
      (fun _ _ _ h => h) ω _ hmin
    refine ⟨t, h0.1, ?_⟩
    have hh : hist adv (ans ω) t = hist adv orc t := by simp only [hist, htr]
    have ho : opAt adv (ans ω) t = opAt adv orc t := by simp only [opAt, htr]
    rw [hh, ho]; exact h0.2

/-- Two structures that agree on every step of the coupled run are wrong together. -/
theorem wrong_congr (adv : List ℕ → Op) (ans : Ω → List Op → Op → ℕ) (ans' : Ω' → List Op → Op → ℕ)
    (orc : List Op → Op → ℕ) (ω : Ω) (ω' : Ω') (T : ℕ)
    (h : ∀ t < T, ans ω (hist adv orc t) (opAt adv orc t) =
      ans' ω' (hist adv orc t) (opAt adv orc t)) :
    Wrong adv ans orc ω T ↔ Wrong adv ans' orc ω' T := by
  rw [wrong_iff, wrong_iff]
  exact exists_congr fun t => and_congr_right fun ht => by rw [h t ht]

/-! ### Glue -/

open Classical in
theorem prob_le {space : Finset Ω} (hne : space.Nonempty) {p : Ω → Prop} {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 0 < n) (h : ((space.filter p).card : ℝ) ≤ space.card * (δ / n)) : prob space p ≤ δ := by
  have hc : (0 : ℝ) < space.card := by exact_mod_cast hne.card_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [prob, div_le_iff₀ hc]
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (div_le_self hδ.le hn1) hc.le

theorem prob_zero {space : Finset Ω} {p : Ω → Prop} (h : ∀ ω, ¬ p ω) : prob space p = 0 := by
  classical
  rw [prob, Finset.filter_eq_empty_iff.2 fun ω _ => h ω]; simp

theorem sampleSize_le (n τ : ℕ) (K : ℝ) : sampleSize n τ K ≤ n := min_le_left _ _

theorem sampleSize_ok (n τ : ℕ) (K : ℝ) :
    sampleSize n τ K = n ∨ (n : ℝ) / (τ + 1) * Real.log K ≤ sampleSize n τ K := by
  rcases le_total n ⌈(n : ℝ) / (τ + 1) * Real.log K⌉₊ with h | h
  · exact Or.inl (min_eq_left h)
  · refine Or.inr ?_
    rw [sampleSize, min_eq_right h]; exact Nat.le_ceil _

theorem samples_nonempty {n s : ℕ} (h : s ≤ n) : (samples n s).Nonempty := by
  rw [← Finset.card_pos, card_samples]; exact Nat.choose_pos h

/-- On an empty array no query is valid, so no answer is wrong. -/
theorem not_wrong_of_empty {a₀ : Arr} (h0 : a₀.length = 0) (adv : List ℕ → AOp)
    (hadv : ∀ seen, Valid5 a₀ (adv seen)) (ans : Ω → List AOp → AOp → ℕ)
    (hupd : ∀ ω h x v, ans ω h (.upd x v) = 0) (ω : Ω) (T : ℕ) :
    ¬ Wrong adv ans (oracle a₀) ω T := by
  rintro ⟨t, -, hne⟩
  have hv := hadv ((trace adv (ans ω) t).map Prod.snd)
  revert hne
  rw [opAt]
  cases ho : adv ((trace adv (ans ω) t).map Prod.snd) with
  | upd x v => intro hne; exact hne (hupd _ _ _ _)
  | qry l r => rw [ho] at hv; have := hv.2; omega

/-- A key universe that contains every key of the first `T` steps of the coupled run. -/
theorem exists_keys (a₀ : Arr) (adv : List ℕ → AOp) (T : ℕ)
    (hadv : ∀ seen, Valid5 a₀ (adv seen)) :
    ∃ ks : List Key, ks.Pairwise (· < ·) ∧ CoupledValid ks a₀ adv T := by
  classical
  let K : Finset Key := (range (T + 1)).biUnion fun t => (range (T + 1)).biUnion fun j =>
    ((pts (opsApply a₀ ((ups (hist adv (oracle a₀) t)).take j)) 0 (a₀.length - 1)).map key).toFinset
  refine ⟨K.sort (· ≤ ·), List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _), fun t ht => ?_⟩
  have hv := hadv ((trace adv (oracle a₀) t).map Prod.snd)
  change Valid _ a₀ _ (adv _)
  cases ho : adv ((trace adv (oracle a₀) t).map Prod.snd) with
  | upd x v => trivial
  | qry l r =>
    rw [ho] at hv
    refine ⟨fun j hj p hp => ?_, hv⟩
    have hlen := length_ups_hist adv (oracle a₀) t
    rw [Finset.mem_sort]
    exact mem_biUnion.2 ⟨t, mem_range.2 (by omega), mem_biUnion.2 ⟨j, mem_range.2 (by omega),
      List.mem_toFinset.2 (List.mem_map_of_mem hp)⟩⟩

/-! ### The generic theorem -/

theorem mc_pivots (O : OneSided) (hO : O.Exact) (a₀ : Arr) (T : ℕ) {δ : ℝ} (hδ : 0 < δ) (τ : ℕ)
    {C : Capped} (hC : C.Exact τ a₀) :
    MonteCarlo a₀ T δ (pivotSpace a₀.length τ T δ) (answerPivots O C a₀) := by
  classical
  have hne : (pivotSpace a₀.length τ T δ).Nonempty := samples_nonempty (sampleSize_le _ _ _)
  refine ⟨hne, fun adv hadv => ?_⟩
  rcases Nat.eq_zero_or_pos a₀.length with h0 | hn
  · rw [prob_zero fun ω => not_wrong_of_empty h0 adv hadv _ (fun _ _ _ _ => rfl) ω T]; exact hδ.le
  obtain ⟨ks, hks, hval⟩ := exists_keys a₀ adv T hadv
  refine prob_le hne hδ hn ?_
  have key := r4_prob_wrong O hO τ hks a₀ adv T _ hval δ hδ hn (sampleSize_ok _ _ _)
  rw [pivotSpace, card_samples]
  refine le_trans (le_of_eq ?_) key
  congr 2
  refine Finset.filter_congr fun S _ => wrong_congr adv _ _ _ S S T fun t ht => ?_
  have hv := hval t ht
  revert hv
  cases opAt adv (oracle a₀) t with
  | upd x v => intro _; rfl
  | qry l r =>
    rintro ⟨hall, hlr, hr⟩
    simp only [answerPivots, r4Ans]
    rw [hC _ l r hlr hr, kQuery_run τ hks a₀ _ hall hlr hr]
    rfl

/-! ### The capped structure of static blocks is exact -/

/-- `v` is the result of the fold (1) of `RESULT.md` §1 for `A[l..r]` with cap `τ`: cut the range into
consecutive pieces anywhere; start from the zero profile; fold in one piece at a time by `foldStep`,
through any list of step keys of the current profile; read the last profile at a key above every point. -/
def FoldAnswer (τ : ℕ) (A : Arr) (l r v : ℕ) : Prop :=
  ∃ (cuts : List ℕ) (F : ℕ → WithBot Key → ℕ) (top : WithBot Key),
    CutsOK l cuts r ∧ (∀ b, F 0 b = 0) ∧
    (∀ i (hi : i < (pieces A l cuts r).length), ∀ p t, IsStepRep (F i) p t →
      ∀ b, F (i + 1) b = foldStep τ (pieces A l cuts r)[i] p t b) ∧
    (∀ q ∈ pts A l r, (key q : WithBot Key) ≤ top) ∧
    v = F (pieces A l cuts r).length top

/-- The capped structure answers every valid query by the fold (1), over some cuts. -/
def Capped.IsFold (C : Capped) (τ : ℕ) (a₀ : Arr) : Prop :=
  ∀ h l r, l ≤ r → r < a₀.length → FoldAnswer τ (cur a₀ h) l r (C h l r)

/-- The static-block structure (R2) is an exact capped structure. -/
theorem blockCapped_exact (τ : ℕ) {B : ℕ} (hB : 1 ≤ B) (a₀ : Arr) : (blockCapped τ B a₀).Exact τ a₀ :=
  fun h l r _ _ => blockCap_exact hB τ a₀ (ups h) l r

/-- Any fold (1) over any cuts gives the exact capped answer: how a structure can meet `Capped.Exact`. -/
theorem isFold_exact {C : Capped} {τ : ℕ} {a₀ : Arr} (h : C.IsFold τ a₀) : C.Exact τ a₀ := by
  intro hs l r hlr hr
  obtain ⟨cuts, F, top, hc, h0, hF, htop, hv⟩ := h hs l r hlr hr
  rw [hv, fold_range_any τ _ l cuts r hc F h0 hF top htop]

end RangeLIS.Headline
