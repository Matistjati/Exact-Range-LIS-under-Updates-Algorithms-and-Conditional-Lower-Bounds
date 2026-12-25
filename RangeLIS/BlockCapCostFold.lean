import RangeLIS.BlockCapDefs
import RangeLIS.StaticCost

/-!
# Steps of the fold of one piece (static-block capped structure)

Definitions: `RangeLIS/BlockCapDefs.lean`; unit: `RangeLIS/CostModel.lean`. Main results:
* `sMaxima_cost`: the divide and conquer on `p < 2^K` probes and `R` rows costs at most
  `((q + 1)(R + p) + 12 p) K + 4` steps, for a window oracle of at most `q` steps per call;
* `sPiece_cost`: one batched search costs at most
  `((⌊log₂(N+1)⌋ + 1)(2q + 27) + 5) (τ + 1) K` steps, where `τ < 2^K`;
* `foldPieces_cost`: the fold over nodes that satisfy `NodeOK`.

No statement here needs correctness: every bound holds for arbitrary step keys and oracles.

Everything here is in the namespace `RangeLIS.BlockCapCost` (other modules use names such as
`NodeOK`).
-/

namespace RangeLIS.BlockCapCost

open Steps

/-- `⌊log₂ x⌋ + 1 ≤ K` for `x < 2^K` and `K ≥ 1` (also for `x = 0`). -/
theorem log_succ_le_of_lt_pow {x K : ℕ} (h : x < 2 ^ K) (hK : 1 ≤ K) : Nat.log 2 x + 1 ≤ K := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simpa using hK
  · exact Nat.log_lt_of_lt_pow (by omega) h

section Fold

variable {Q : ℕ → ℕ → Steps ℕ} {q : ℕ}

/-! ### The scan of one probe -/

theorem sScan_cost (hQ : ∀ a b, (Q a b).cost ≤ q) (t : Array ℕ) (b : ℕ) :
    ∀ k j, (sScan Q t b k j).cost ≤ (q + 1) * k + 1
  | 0, j => by simp [sScan]
  | k + 1, j => by
    have ih := sScan_cost hQ t b k (j + 1)
    have h := hQ (if j = 0 then 0 else t.getD (j - 1) 0) b
    simp only [sScan, cost_bind, cost_tick, cost_ite, cost_pure]
    rw [Nat.mul_succ]
    split_ifs at h ⊢ <;> omega

/-- The row that the scan reports is one of the rows scanned. -/
theorem sScan_arg (t : Array ℕ) (b : ℕ) :
    ∀ k j p, (sScan Q t b k j).val = some p → j ≤ p.2 ∧ p.2 < j + k
  | 0, j, p, h => by simp [sScan] at h
  | k + 1, j, p, h => by
    have ih := sScan_arg t b k (j + 1)
    simp only [sScan, val_bind, val_ite, val_pure] at h
    generalize (sScan Q t b k (j + 1)).val = r at h ih
    generalize (if j = 0 then 0 else t.getD (j - 1) 0) = a at h
    rcases r with _ | ⟨bv, ba⟩
    · simp only at h
      split_ifs at h
      cases h
      exact ⟨le_rfl, by simp⟩
    · have := ih _ rfl
      simp only at h this
      split_ifs at h <;> cases h <;> simp only <;> omega

/-! ### Divide and conquer on the rightmost maximum -/

theorem sMaxima_length (τ : ℕ) (t : Array ℕ) :
    ∀ fuel probes low high, (sMaxima τ Q t fuel probes low high).val.length ≤ probes.length
  | 0, _, _, _ => by simp [sMaxima]
  | fuel + 1, probes, low, high => by
    simp only [sMaxima, val_bind, val_lenL, val_takeL, val_dropL]
    rcases hd : probes.drop (probes.length / 2) with _ | ⟨b, R⟩
    · simp
    · have hR := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hR
      simp only [val_bind, val_appendL, List.length_append, List.length_cons]
      have h1 := sMaxima_length τ t fuel (probes.take (probes.length / 2)) low
        (((sScan Q t b (high + 1 - low) low).val.map Prod.snd).getD low)
      have h2 := sMaxima_length τ t fuel R
        (((sScan Q t b (high + 1 - low) low).val.map Prod.snd).getD low) high
      rw [List.length_take] at h1
      omega

/-- **The divide and conquer.** `p < 2^K` probes on the rows `low … high`. The scans of one
level read `R + p` rows at most, because neighbouring calls share one row. -/
theorem sMaxima_cost (hQ : ∀ a b, (Q a b).cost ≤ q) (τ : ℕ) (t : Array ℕ) :
    ∀ fuel probes low high K, low ≤ high → probes.length < 2 ^ K →
      (sMaxima τ Q t fuel probes low high).cost ≤
        ((q + 1) * (high + 1 - low + probes.length) + 12 * probes.length) * K + 4
  | 0, _, _, _, _, _, _ => by simp [sMaxima]
  | fuel + 1, probes, low, high, K, hlh, hK => by
    simp only [sMaxima, cost_bind, cost_tick, cost_lenL, val_lenL, cost_takeL, val_takeL,
      cost_dropL, val_dropL]
    rcases hd : probes.drop (probes.length / 2) with _ | ⟨b, R⟩
    · have h0 := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at h0
      simp only [cost_pure]
      omega
    have hR := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hR
    obtain _ | K := K
    · rw [pow_zero] at hK; omega
    rw [pow_succ] at hK
    have htake : (probes.take (probes.length / 2)).length = probes.length / 2 := by
      rw [List.length_take]; omega
    have hs := sScan_cost hQ t b (high + 1 - low) low
    have harg : low ≤ ((sScan Q t b (high + 1 - low) low).val.map Prod.snd).getD low ∧
        ((sScan Q t b (high + 1 - low) low).val.map Prod.snd).getD low ≤ high := by
      have h := sScan_arg (Q := Q) t b (high + 1 - low) low
      rcases hv : (sScan Q t b (high + 1 - low) low).val with _ | p
      · simpa using hlh
      · have := h p hv
        simp only [Option.map_some, Option.getD_some]; omega
    simp only [cost_bind, cost_appendL]
    generalize ((sScan Q t b (high + 1 - low) low).val.map Prod.snd).getD low = arg at harg ⊢
    obtain ⟨ha1, ha2⟩ := harg
    have hL := sMaxima_cost hQ τ t fuel (probes.take (probes.length / 2)) low arg K ha1
      (by rw [htake]; omega)
    have hR' := sMaxima_cost hQ τ t fuel R arg high K ha2 (by omega)
    have hl := sMaxima_length (Q := Q) τ t fuel (probes.take (probes.length / 2)) low arg
    rw [htake] at hL hl
    generalize (sMaxima τ Q t fuel (probes.take (probes.length / 2)) low arg).cost = cL at *
    generalize (sMaxima τ Q t fuel R arg high).cost = cR at *
    generalize (sMaxima τ Q t fuel (probes.take (probes.length / 2)) low arg).val.length = lL at *
    generalize (sScan Q t b (high + 1 - low) low).cost = cS at *
    generalize probes.length = p at *
    generalize R.length = p' at *
    have e : ((q + 1) * (arg + 1 - low + p / 2) + 12 * (p / 2)) * K +
        ((q + 1) * (high + 1 - arg + p') + 12 * p') * K ≤
        ((q + 1) * (high + 1 - low + p) + 12 * p) * K := by
      rw [← add_mul]
      refine Nat.mul_le_mul_right _ ?_
      have : (q + 1) * (arg + 1 - low + p / 2) + (q + 1) * (high + 1 - arg + p') =
          (q + 1) * (high + 1 - low + p) := by
        rw [← mul_add]; congr 1; omega
      omega
    have e2 : (q + 1) * (high + 1 - low + p) = (q + 1) * (high + 1 - low) + (q * p + p) := by ring
    rw [Nat.mul_succ]
    omega

/-! ### One round -/

theorem sDedup_cost : ∀ l : List ℕ, (sDedup l).cost = l.length + 1
  | [] => rfl
  | x :: l => by
    simp only [sDedup, cost_bind, cost_tick, cost_pure, sDedup_cost l, List.length_cons]; omega

theorem sDedup_length : ∀ l : List ℕ, (sDedup l).val.length ≤ l.length
  | [] => by simp [sDedup]
  | x :: l => by
    have ih := sDedup_length l
    simp only [sDedup, val_bind, val_pure, List.length_cons]
    generalize (sDedup l).val = r at ih ⊢
    rcases r with _ | ⟨y, r⟩
    · simp
    · simp only [List.length_cons] at ih
      simp only
      split_ifs <;> simp only [List.length_cons] <;> omega

theorem sMids_length (ivs : List (ℕ × ℕ)) : (sMids ivs).val.length ≤ ivs.length := by
  simp only [sMids, val_bind, val_filterL, val_mapL, val_lenL, val_ofPair]
  refine (sDedup_length _).trans ?_
  rw [msort_length, List.length_map]
  exact List.length_filter_le _ _

theorem sMids_cost {τ K : ℕ} (hK : τ < 2 ^ K) {ivs : List (ℕ × ℕ)} (h : ivs.length ≤ τ) :
    (sMids ivs).cost ≤ 4 * (τ * K) + 4 * τ + 5 := by
  simp only [sMids, cost_bind, cost_filterL, val_filterL, cost_mapL, val_mapL, cost_lenL,
    val_lenL, cost_ofPair, val_ofPair, sDedup_cost, msort_length, List.length_map]
  have hf : (ivs.filter (fun iv => decide (iv.1 < iv.2))).length ≤ τ :=
    (List.length_filter_le _ _).trans h
  generalize ivs.filter (fun iv => decide (iv.1 < iv.2)) = o at *
  have hm := msort_cost (fun x y : ℕ => decide (x ≤ y)) o.length K
    (o.map fun iv => (iv.1 + iv.2) / 2) (by rw [List.length_map]; omega)
  rw [List.length_map] at hm
  have : 4 * o.length * K ≤ 4 * (τ * K) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf)
  omega

theorem sLookup_cost {τ K : ℕ} (hK : τ < 2 ^ K) (hK1 : 1 ≤ K) {out : Array (ℕ × ℕ)}
    (h : out.size ≤ τ) (m : ℕ) : (sLookup out m).cost ≤ K + 1 := by
  simp only [sLookup, cost_bind, cost_tick, cost_ofPair, cost_pure]
  have h1 := bsearch_probes (fun i => decide (m ≤ (out.getD i (0, 0)).1)) 0 out.size
  have h2 := log_succ_le_of_lt_pow (x := out.size - 0) (by omega) hK1
  omega

theorem sHalve_length (out : Array (ℕ × ℕ)) :
    ∀ ivs i, (sHalve out i ivs).val.length = ivs.length
  | [], _ => rfl
  | iv :: ivs, i => by
    simp only [sHalve, val_bind, val_pure, List.length_cons, sHalve_length out ivs (i + 1)]

theorem sHalve_cost {τ K : ℕ} (hK : τ < 2 ^ K) (hK1 : 1 ≤ K) {out : Array (ℕ × ℕ)}
    (h : out.size ≤ τ) : ∀ ivs i, (sHalve out i ivs).cost ≤ (K + 2) * ivs.length + 1
  | [], _ => by simp [sHalve]
  | iv :: ivs, i => by
    have h1 := sLookup_cost hK hK1 h ((iv.1 + iv.2) / 2)
    have h2 := sHalve_cost hK hK1 h ivs (i + 1)
    simp only [sHalve, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_succ]
    omega

/-- The steps of `k` rounds on at most `τ` intervals and at most `τ` step keys. -/
theorem sRounds_cost (hQ : ∀ a b, (Q a b).cost ≤ q) {τ K : ℕ} (hK : τ < 2 ^ K) (hK1 : 1 ≤ K)
    {t : Array ℕ} (ht : t.size ≤ τ) :
    ∀ k ivs, ivs.length ≤ τ →
      (sRounds τ Q t k ivs).cost ≤ k * ((2 * q + 27) * ((τ + 1) * K)) + 1 ∧
      (sRounds τ Q t k ivs).val.length = ivs.length
  | 0, ivs, _ => by simp [sRounds]
  | k + 1, ivs, h => by
    have m1 := sMids_cost hK h
    have m2 := (sMids_length ivs).trans h
    simp only [sRounds, cost_bind, val_bind, cost_tick, cost_lenL, val_lenL, cost_toArrayL,
      val_toArrayL]
    generalize (sMids ivs).cost = cM at *
    generalize (sMids ivs).val = ms at *
    have x1 := sMaxima_cost hQ τ t ms.length ms 0 t.size K (Nat.zero_le _) (by omega)
    have x2 := (sMaxima_length (Q := Q) τ t ms.length ms 0 t.size).trans m2
    generalize (sMaxima τ Q t ms.length ms 0 t.size).cost = cX at *
    generalize (sMaxima τ Q t ms.length ms 0 t.size).val = out at *
    have h1 := sHalve_cost hK hK1 (out := out.toArray) (by simpa using x2) ivs 0
    have h2 := sHalve_length out.toArray ivs 0
    obtain ⟨r1, r2⟩ := sRounds_cost hQ hK hK1 ht k (sHalve out.toArray 0 ivs).val (by omega)
    refine ⟨?_, by rw [r2, h2]⟩
    generalize (sHalve out.toArray 0 ivs).cost = cH at *
    generalize (sRounds τ Q t k (sHalve out.toArray 0 ivs).val).cost = cR at *
    have b1 : ((q + 1) * (t.size + 1 - 0 + ms.length) + 12 * ms.length) * K ≤
        ((q + 1) * (2 * (τ + 1)) + 12 * τ) * K :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
    have b2 : (K + 2) * ivs.length ≤ (K + 2) * τ := Nat.mul_le_mul_left _ h
    have b3 : τ ≤ τ * K := Nat.le_mul_of_pos_right _ hK1
    have e1 : ((q + 1) * (2 * (τ + 1)) + 12 * τ) * K =
        2 * (q * ((τ + 1) * K)) + 2 * (τ * K) + 2 * K + 12 * (τ * K) := by ring
    have e2 : (k + 1) * ((2 * q + 27) * ((τ + 1) * K)) = k * ((2 * q + 27) * ((τ + 1) * K)) +
        (2 * (q * ((τ + 1) * K)) + 27 * (τ * K) + 27 * K) := by ring
    have e3 : (K + 2) * τ = τ * K + 2 * τ := by ring
    rw [e2]
    omega

/-- **One batched search.** -/
theorem sPiece_cost (hQ : ∀ a b, (Q a b).cost ≤ q) {τ K : ℕ} (hK : τ < 2 ^ K) (hK1 : 1 ≤ K)
    (N : ℕ) {t : Array ℕ} (ht : t.size ≤ τ) :
    (sPiece τ N Q t).cost ≤
        ((Nat.log 2 (N + 1) + 1) * (2 * q + 27) + 5) * ((τ + 1) * K) ∧
      (sPiece τ N Q t).val.length ≤ τ := by
  obtain ⟨r1, r2⟩ := sRounds_cost hQ hK hK1 ht (Nat.log 2 (N + 1) + 1)
    (List.replicate τ (0, N + 1)) (by simp)
  simp only [sPiece, cost_bind, val_bind, cost_tick, cost_replicateL, val_replicateL, cost_mapL,
    val_mapL, cost_filterL, val_filterL, List.length_map]
  rw [List.length_replicate] at r2
  constructor
  · rw [r2]
    have b : τ + 1 ≤ (τ + 1) * K := Nat.le_mul_of_pos_right _ hK1
    have e : ((Nat.log 2 (N + 1) + 1) * (2 * q + 27) + 5) * ((τ + 1) * K) =
        (Nat.log 2 (N + 1) + 1) * ((2 * q + 27) * ((τ + 1) * K)) + 5 * ((τ + 1) * K) := by ring
    rw [e]
    omega
  · refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map, r2]

end Fold

end RangeLIS.BlockCapCost
