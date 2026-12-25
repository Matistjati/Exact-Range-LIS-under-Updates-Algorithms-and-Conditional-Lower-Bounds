import RangeLIS.PivotAlgVal
import RangeLIS.Headline.Proofs

/-!
# Pivot rebuilds against an adaptive adversary, for any capped structure

`r4_hits` and `r4_expected_hits` (`AdaptiveR4.lean`) count the assignments to sampled positions for `r4Ans`. Here the
same argument for `answerPivots O C`, with any exact prefix structure `O` and any exact capped structure `C`, for every
single operation instead of the sum over `T` operations, and for all pivots that an assignment builds again (`rebuilt`:
the pivot that is assigned, and those that are due by the clock):
* `pivots_exact`: on a good step (`r4Good`: the range LIS is at most `τ` or the sample meets a longest chain) the
  answer is exact;
* `rebuilt_card_le`: if every position were sampled, one assignment would build at most `n/R + 2` pivots again;
* `sum_inter_card`: a fixed set of `m` positions meets the sample in `m s/n` positions, on average;
* `average_le`: in the runs without a wrong answer the adversary's operations, so the position assigned and the clock,
  do not depend on the sample, and the positions built again are such a fixed set. The other runs have probability at
  most `δ/n`, and build at most all `s` pivots again. So a cost of at most `V`, plus `W` for each pivot built again, is
  at most `V + (n/R + 2 + δ) s/n · W` on average.
-/

namespace RangeLIS.PivotAlg

open Adaptive Headline Finset

/-- **Exact on a good step**, for every exact prefix structure and every exact capped structure. -/
theorem pivots_exact {O : OneSided} (hO : O.Exact) {τ : ℕ} {a₀ : Arr} {C : Capped} (hC : C.Exact τ a₀)
    (ks : List Key) (S : Finset ℕ) (h : List AOp) (o : AOp) (hg : r4Good τ ks a₀ S h o) :
    answerPivots O C a₀ S h o = oracle a₀ h o := by
  cases o with
  | upd x v => rfl
  | qry l r =>
    obtain ⟨⟨-, hlr, hr⟩, hp⟩ := hg
    simp only [answerPivots, oracle]
    rw [hC h l r hlr hr]
    exact r2_end_to_end_rebuild O hO (cur a₀ h) (fun z => (pivBase a₀ (ups h) z).1)
      (fun z => (pivBase a₀ (ups h) z).2) τ l r S (by rw [cur, length_opsApply]; omega)
      (fun z _ => (pivBase_spec a₀ (ups h) z).1) (fun z _ => (pivBase_spec a₀ (ups h) z).2) hp

/-! ### The pivots built again by one assignment -/

theorem card_mod_le (n R c : ℕ) : ((range n).filter fun z => z % R = c).card ≤ n / R + 1 := by
  rw [← card_range (n / R + 1)]
  refine card_le_card_of_injOn (fun z => z / R) (fun z hz => ?_) (fun a ha b hb h => ?_)
  · have hz' := mem_range.1 (mem_filter.1 (mem_coe.1 hz)).1
    exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hz'.le)))
  · have h1 := (mem_filter.1 (mem_coe.1 ha)).2
    have h2 := (mem_filter.1 (mem_coe.1 hb)).2
    rw [← Nat.div_add_mod a R, ← Nat.div_add_mod b R, h1, h2]
    exact congrArg (fun q => R * q + c) h

/-- With every position a pivot, one assignment builds at most `n/R + 2` of them again. -/
theorem rebuilt_card_le (n R : ℕ) (h : List AOp) (x : ℕ) :
    (rebuilt R (range n) h x).card ≤ n / R + 2 := by
  have hsub : rebuilt R (range n) h x ⊆
      insert x ((range n).filter fun z => z % R = ((ups h).length + 1) % R) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    rcases h2 with h2 | h2
    · exact mem_insert.2 (Or.inl h2)
    · exact mem_insert_of_mem (mem_filter.2 ⟨h1, h2⟩)
  exact ((card_le_card hsub).trans (card_insert_le _ _)).trans
    (Nat.add_le_add_right (card_mod_le n R _) 1)

/-- The number of pivots that an operation builds again after the operations `h`. -/
def numRebuilt (R : ℕ) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd x _ => (rebuilt R S h x).card
  | .qry _ _ => 0

/-- The positions that an operation would build again if every position below `n` were a pivot. -/
def due (n R : ℕ) (h : List AOp) : AOp → Finset ℕ
  | .upd x _ => rebuilt R (range n) h x
  | .qry _ _ => ∅

theorem numRebuilt_le (R : ℕ) (S : Finset ℕ) (h : List AOp) (o : AOp) : numRebuilt R S h o ≤ S.card := by
  cases o with
  | upd x v => exact card_filter_le _ _
  | qry l r => exact Nat.zero_le _

theorem numRebuilt_eq {n : ℕ} (R : ℕ) {S : Finset ℕ} (hS : S ⊆ range n) (h : List AOp) (o : AOp) :
    numRebuilt R S h o = ((due n R h o).filter fun z => z ∈ S).card := by
  cases o with
  | upd x v =>
    refine congrArg card (Finset.ext fun z => ?_)
    simp only [due, rebuilt, mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hS h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  | qry l r => rfl

theorem due_card_le (n R : ℕ) (h : List AOp) (o : AOp) : (due n R h o).card ≤ n / R + 2 := by
  cases o with
  | upd x v => exact rebuilt_card_le n R h x
  | qry l r => exact Nat.zero_le _

theorem due_subset (n R : ℕ) (h : List AOp) (o : AOp) : due n R h o ⊆ range n := by
  cases o with
  | upd x v => exact filter_subset _ _
  | qry l r => exact empty_subset _

/-- A fixed set `Z` of positions meets a sample of `s` out of `n` positions in `|Z| s/n` positions, on average. -/
theorem sum_inter_card (n s : ℕ) (Z : Finset ℕ) (hZ : Z ⊆ range n) :
    (∑ S ∈ samples n s, (Z.filter fun z => z ∈ S).card) * n = Z.card * (n.choose s * s) := by
  have h1 : ∑ S ∈ samples n s, (Z.filter fun z => z ∈ S).card =
      ∑ z ∈ Z, ((samples n s).filter fun S => z ∈ S).card := by
    simp only [card_filter]
    exact sum_comm
  rw [h1, sum_mul, sum_congr rfl fun z hz => card_mem_mul n s z (mem_range.1 (hZ hz)), sum_const, smul_eq_mul]

open Classical in
/-- **Rebuilds at one step** (counting form): on the coupled run the operation, and so the set `due`, is fixed before the
sample is drawn; a bad sample has at most `s` rebuilds. -/
theorem sum_rebuilt_le (ans : Finset ℕ → List AOp → AOp → ℕ) (a₀ : Arr)
    (good : Finset ℕ → List AOp → AOp → Prop)
    (hexact : ∀ S h o, good S h o → ans S h o = oracle a₀ h o) (adv : List ℕ → AOp) {T t : ℕ} (ht : t < T)
    (n s R : ℕ) :
    (∑ S ∈ samples n s, numRebuilt R S (hist adv (ans S) t) (opAt adv (ans S) t)) * n ≤
      (n / R + 2) * (n.choose s * s) +
        s * n * ((samples n s).filter fun S => Bad adv (oracle a₀) good S T).card := by
  set Z := due n R (hist adv (oracle a₀) t) (opAt adv (oracle a₀) t)
  have h1 : ∀ S ∈ samples n s, numRebuilt R S (hist adv (ans S) t) (opAt adv (ans S) t) ≤
      (Z.filter fun z => z ∈ S).card + if Bad adv (oracle a₀) good S T then s else 0 := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_samples.1 hS
    split_ifs with hb
    · exact (numRebuilt_le R S _ _).trans (by omega)
    · obtain ⟨e1, e2⟩ := step_eq_of_not_bad adv ans (oracle a₀) good hexact S T hb t ht
      rw [e1, e2, numRebuilt_eq R hS1]
      exact Nat.le_add_right _ _
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at h2
  have h3 := sum_inter_card n s Z (due_subset n R _ _)
  have h4 := Nat.mul_le_mul_right (n.choose s * s) (due_card_le n R (hist adv (oracle a₀) t) (opAt adv (oracle a₀) t))
  calc _ ≤ _ := Nat.mul_le_mul_right n h2
    _ = _ + ((samples n s).filter fun S => Bad adv (oracle a₀) good S T).card * s * n := by rw [Nat.add_mul, h3]
    _ ≤ _ := Nat.add_le_add h4 (le_of_eq (by ring))

/-- **Average cost of one operation.** If a cost is at most `V`, plus `W` for each pivot that is built again, its average
over the samples is at most `V + (n/R + 2 + δ) s/n · W`. -/
theorem average_le {O : OneSided} (hO : O.Exact) {τ : ℕ} {a₀ : Arr} {C : Capped} (hC : C.Exact τ a₀)
    (hn : 0 < a₀.length) {T : ℕ} {δ : ℝ} (hδ : 0 < δ) (adv : List ℕ → AOp)
    (hadv : ∀ seen, Valid5 a₀ (adv seen)) {t : ℕ} (ht : t < T) (R V W : ℕ)
    (cost : Finset ℕ → ℕ)
    (hcost : ∀ S ∈ pivotSpace a₀.length τ T δ,
      cost S ≤ V + numRebuilt R S (hist adv (answerPivots O C a₀ S) t) (opAt adv (answerPivots O C a₀ S) t) * W) :
    average (pivotSpace a₀.length τ T δ) cost ≤
      V + ((a₀.length : ℝ) / R + 2 + δ) * sampleSize a₀.length τ (a₀.length * T / δ) / a₀.length * W := by
  classical
  obtain ⟨ks, -, hval⟩ := exists_keys a₀ adv T hadv
  set n := a₀.length
  set s := sampleSize n τ (n * T / δ) with hs
  have hspace : pivotSpace n τ T δ = samples n s := rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (sampleSize_le _ _ _)
  have h1 := sum_rebuilt_le (answerPivots O C a₀) a₀ (r4Good τ ks a₀) (pivots_exact hO hC ks) adv ht n s R
  have h2 := r4_prob_bad τ ks a₀ adv T s hval δ hδ hn (sampleSize_ok _ _ _)
  rw [hspace] at hcost ⊢
  set H := ∑ S ∈ samples n s,
    numRebuilt R S (hist adv (answerPivots O C a₀ S) t) (opAt adv (answerPivots O C a₀ S) t) with hH
  -- the rebuilds, per sample
  have h3 : (H : ℝ) ≤ n.choose s * (((n : ℝ) / R + 2 + δ) * s / n) := by
    rw [mul_div_assoc', le_div_iff₀ hnR]
    have h1R : (H : ℝ) * n ≤ ((n / R : ℕ) + 2) * (n.choose s * s) + s * n *
        (((samples n s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card : ℝ) := by
      exact_mod_cast h1
    calc _ ≤ _ := h1R
      _ ≤ ((n : ℝ) / R + 2) * (n.choose s * s) + s * n * (n.choose s * (δ / n)) := by
        gcongr
        exact Nat.cast_div_le
      _ = _ := by field_simp
  -- the total cost
  have h4 : ∑ S ∈ samples n s, cost S ≤ n.choose s * V + H * W := by
    refine (sum_le_sum hcost).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_samples, smul_eq_mul, ← sum_mul]
  have h5 : ((∑ S ∈ samples n s, cost S : ℕ) : ℝ) ≤ n.choose s * V + H * W := by exact_mod_cast h4
  rw [average, card_samples, div_le_iff₀ hpos]
  calc _ ≤ _ := h5
    _ ≤ n.choose s * V + n.choose s * (((n : ℝ) / R + 2 + δ) * s / n) * W := by gcongr
    _ = _ := by ring

/-- The average of a sum over the first `T` operations. -/
theorem average_sum_le {Ω : Type*} (space : Finset Ω) (f : Ω → ℕ → ℕ) (T : ℕ) (E : ℝ)
    (h : ∀ t < T, average space (fun ω => f ω t) ≤ E) :
    average space (fun ω => ∑ t ∈ range T, f ω t) ≤ T * E := by
  have : average space (fun ω => ∑ t ∈ range T, f ω t) = ∑ t ∈ range T, average space fun ω => f ω t := by
    simp only [average]
    rw [← sum_div, sum_comm]
    push_cast
    rfl
  rw [this]
  calc _ ≤ ∑ _t ∈ range T, E := sum_le_sum fun t ht => h t (mem_range.1 ht)
    _ = _ := by simp

end RangeLIS.PivotAlg
