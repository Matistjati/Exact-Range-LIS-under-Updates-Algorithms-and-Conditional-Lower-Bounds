import RangeLIS.GapTP
import RangeLIS.TreePivotRate

/-!
# Insertions and deletions with long answers: from the bounds for arrays to the bounds for lists

`list_rates`: if the structure for arrays with `N = slotN n` cells has the bounds `TreeRates` over `T' = (5 L² + 1) T` operations with the
error `δ/N`, the structure for lists has the same bounds, with `5 L²` assignments for one insertion. The arithmetic with powers of `n` is at the end.
-/

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg TreePivot Adaptive Headline Finset

theorem average_le_of {Ω : Type*} {space : Finset Ω} (f g : Ω → ℕ) (p : Ω → Prop) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ω ∈ space, (f ω : ℝ) ≤ g ω + A + open Classical in if p ω then B else 0) :
    average space f ≤ average space g + A + prob space p * B := by
  classical
  unfold average prob
  rcases Nat.eq_zero_or_pos space.card with h0 | h0
  · simp [h0, hA]
  have h1 : (0 : ℝ) < space.card := by exact_mod_cast h0
  have h2 : ((∑ ω ∈ space, f ω : ℕ) : ℝ) ≤ (∑ ω ∈ space, g ω : ℕ) + space.card * A + (space.filter p).card * B := by
    push_cast
    refine (sum_le_sum h).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  calc _ ≤ ((∑ ω ∈ space, g ω : ℕ) + space.card * A + (space.filter p).card * B : ℝ) / space.card := by gcongr
    _ = _ := by field_simp

theorem prob_mono {Ω : Type*} (space : Finset Ω) {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prob space p ≤ prob space q := by
  classical
  unfold prob
  gcongr
  exact h _

theorem prob_nonneg {Ω : Type*} (space : Finset Ω) (p : Ω → Prop) : 0 ≤ prob space p := by unfold prob; positivity

theorem low_length {n : ℕ} {xs : List ℤ} (hx : xs.length ≤ n) (h : List LOp) :
    (lowL (start n xs) h).length ≤ (lups h).length * (5 * lg n ^ 2) + h.length :=
  (length_lowL h _).trans (Nat.add_le_add_right (moves_le hx _) _)

theorem lups_length (h : List LOp) : (lups h).length ≤ h.length := List.length_filterMap_le _ _

theorem low_length' {n : ℕ} {xs : List ℤ} (hx : xs.length ≤ n) (adv : List ℕ → LOp) {t T : ℕ} (ht : t ≤ T) :
    (lowL (start n xs) (hist adv (loracle n xs) t)).length ≤ lowT n T := by
  have h1 := low_length hx (hist adv (loracle n xs) t)
  have h2 := lups_length (hist adv (loracle n xs) t)
  rw [length_hist'] at h1 h2
  calc _ ≤ t * (5 * lg n ^ 2) + t := h1.trans (by gcongr)
    _ = (5 * lg n ^ 2 + 1) * t := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

/-- The bounds for lists, with everything still in terms of the array. -/
theorem list_raw {P : PrefixAlg} {K kB kQ kA kU kM n : ℕ} {xs : List ℤ} (hx : xs.length ≤ n) {T : ℕ} {δ' : ℝ}
    {τ R : ℕ} {U Q W : ℝ} (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hΛ : 0 ≤ lgK (slotN n) (lowT n T) δ') (hδ : 0 ≤ δ')
    (hr : TreeRates P K kB kQ kA kU kM (startArr n xs) (lowT n T) δ' τ R U Q W) :
    let space := pivotSpace (slotN n) τ (lowT n T) δ'
    let Λ := lgK (slotN n) (lowT n T) δ'
    (space.Nonempty ∧ ∀ adv : List ℕ → LOp, prob space (fun S => Wrong adv (tpiAns P τ R n xs) (loracle n xs) S T) ≤ δ') ∧
    ∀ adv : List ℕ → LOp, ∀ t ≤ T, average space (fun S => tpiTotal P τ R n xs adv S t) ≤
      K * ((numUpd n xs adv t * (5 * lg n ^ 2) : ℝ) * U + (numUpd n xs adv t * (5 * lg n ^ 2) + t : ℝ) * (δ' * Q)) *
          lg (slotN n) ^ kU * Λ +
        numUpd n xs adv t * (87 * lg n ^ 2 : ℝ) +
        δ' * (t * (5 * lg n ^ 2 : ℝ) * (K * W * lg (slotN n) ^ kA * Λ) + t * (87 * lg n ^ 2 : ℝ)) := by
  intro space Λ
  have hlen := length_startArr hx
  have hsp : pivotSpace (startArr n xs).length τ (lowT n T) δ' = space := by rw [hlen]
  obtain ⟨hne, hcor⟩ := hr.correct
  rw [hsp] at hne hcor
  -- the samples with a wrong answer on the fixed operations
  have key : ∀ (adv : List ℕ → LOp), ∀ t ≤ T, prob space (fun S => Wrong (fixedAdv (lowL (start n xs) (hist adv (loracle n xs) t)))
      (tpAns P τ R (startArr n xs)) (oracle (startArr n xs)) S (lowL (start n xs) (hist adv (loracle n xs) t)).length) ≤ δ' := by
    intro adv t ht
    refine (prob_mono space fun S hS => ?_).trans (hcor (fixedAdv (lowL (start n xs) (hist adv (loracle n xs) t)))
      (fixed_valid hx _))
    obtain ⟨i, hi, h⟩ := hS
    exact ⟨i, hi.trans_le (low_length' hx adv ht), h⟩
  refine ⟨⟨hne, fun adv => (prob_mono space fun S hS => ?_).trans (key adv T le_rfl)⟩, fun adv t ht => ?_⟩
  · by_contra hw
    have h1 := right_of_low P τ R hx adv S T hw
    obtain ⟨i, hi, h2⟩ := hS
    have h3 := trace_eq_of_good adv (tpiAns P τ R n xs) (loracle n xs)
      (fun S h o => tpiAns P τ R n xs S h o = loracle n xs h o) (fun _ _ _ h => h) S i fun j hj => h1 j (hj.trans hi)
    refine h2 ?_
    simp only [hist, opAt, h3]
    exact h1 i hi
  · set H := hist adv (loracle n xs) t with hH
    set L := lowL (start n xs) H with hL
    set m := numUpd n xs adv t with hm
    set X : ℝ := K * W * lg (slotN n) ^ kA * Λ with hX
    have hX0 : 0 ≤ X := by positivity
    have small : ∀ k : ℕ, ∀ ws : Moves, ws.length ≤ k * (5 * lg n ^ 2) →
        17 * ws.length + k * (slotH n + 3) ≤ k * (87 * lg n ^ 2) := by
      intro k ws h
      have h1 : slotH n + 3 ≤ 2 * lg n ^ 2 := by have := two_le_lg n; have := slotH_le n; nlinarith
      calc _ ≤ 17 * (k * (5 * lg n ^ 2)) + k * (2 * lg n ^ 2) := by gcongr
        _ = _ := by ring
    have hLT : L.length ≤ lowT n T := low_length' hx adv ht
    have htot := hr.assign_total (fixedAdv L) (fixed_valid hx H) L.length hLT
    rw [hsp, hlen] at htot
    have hnum : numAssign (startArr n xs) (fixedAdv L) L.length = (gapMoves (start n xs) (lups H)).length := by
      rw [numAssign, fixed_hist _ _ _ le_rfl, List.take_length, hL, ups_lowL]
    have hmv : (gapMoves (start n xs) (lups H)).length ≤ m * (5 * lg n ^ 2) := moves_le hx _
    have hLl : L.length ≤ m * (5 * lg n ^ 2) + t := by
      have := low_length hx H
      rwa [hH, length_hist'] at this
    have h1 := average_le_of (space := space) (fun S => tpiTotal P τ R n xs adv S t)
      (fun S => tpAssignTotal P τ R (startArr n xs) (fixedAdv L) S L.length)
      (fun S => Wrong (fixedAdv L) (tpAns P τ R (startArr n xs)) (oracle (startArr n xs)) S L.length)
      (A := (m * (87 * lg n ^ 2) : ℕ)) (B := t * (5 * lg n ^ 2 : ℝ) * X + t * (87 * lg n ^ 2 : ℝ)) (by positivity) (by positivity)
      (by
        intro S hS
        split_ifs with hw
        · have hC : ∀ (h : List AOp) (x : ℕ) (v : Option ℤ),
              (tpAssign P τ (tpState P τ R (startArr n xs) S h) x v).cost ≤ ⌊X⌋₊ := by
            intro h x v
            have := hr.assign S (by rwa [hsp]) h x v
            rw [hlen] at this
            exact Nat.le_floor this
          set H' := hist adv (tpiAns P τ R n xs S) t with hH'
          have h2 := listSum_le P τ R hx S H'
          rw [hH', ← tpiTotal_eq, ← hH'] at h2
          have h3 := tpSum_le P τ R (a := startArr n xs) (S := S) hC (gapMoves (start n xs) (lups H'))
          have h4 : (lups H').length ≤ t := (lups_length _).trans (length_hist' _ _ _).le
          have h5 : (gapMoves (start n xs) (lups H')).length ≤ t * (5 * lg n ^ 2) :=
            (moves_le hx _).trans (by gcongr)
          have h6 := small t _ h5
          have h7 : (lups H').length * (slotH n + 3) ≤ t * (slotH n + 3) := by gcongr
          have h8 : tpiTotal P τ R n xs adv S t ≤ t * (5 * lg n ^ 2) * ⌊X⌋₊ + t * (87 * lg n ^ 2) := by
            have := Nat.mul_le_mul_right ⌊X⌋₊ h5
            omega
          have h9 : ((tpiTotal P τ R n xs adv S t : ℕ) : ℝ) ≤ t * (5 * lg n ^ 2 : ℝ) * ⌊X⌋₊ + t * (87 * lg n ^ 2 : ℝ) := by
            exact_mod_cast h8
          have h10 : t * (5 * lg n ^ 2 : ℝ) * ⌊X⌋₊ ≤ t * (5 * lg n ^ 2 : ℝ) * X := by
            gcongr; exact Nat.floor_le hX0
          have h11 : (0 : ℝ) ≤ tpAssignTotal P τ R (startArr n xs) (fixedAdv L) S L.length := by positivity
          have h12 : (0 : ℝ) ≤ (m * (87 * lg n ^ 2) : ℕ) := by positivity
          linarith
        · have h1 := right_of_low P τ R hx adv S t hw
          have h3 := trace_eq_of_good adv (tpiAns P τ R n xs) (loracle n xs)
            (fun S h o => tpiAns P τ R n xs S h o = loracle n xs h o) (fun _ _ _ h => h) S t h1
          have h2 := listSum_le P τ R hx S H
          have h4 : tpiTotal P τ R n xs adv S t = listSum P τ R S n xs H := by
            rw [tpiTotal_eq, hist, h3]; rfl
          rw [← h4, ← ups_lowL H] at h2
          rw [← hL, show ups L = ups (L.take L.length) by rw [List.take_length], ← fixed_total P τ R _ S L _ le_rfl,
            List.take_length] at h2
          have h5 := small m (ups L) (by rw [hL, ups_lowL]; exact hmv)
          have h6 : tpiTotal P τ R n xs adv S t ≤
              tpAssignTotal P τ R (startArr n xs) (fixedAdv L) S L.length + m * (87 * lg n ^ 2) :=
            h2.trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h5 _)
          have h7 : ((tpiTotal P τ R n xs adv S t : ℕ) : ℝ) ≤
              ((tpAssignTotal P τ R (startArr n xs) (fixedAdv L) S L.length + m * (87 * lg n ^ 2) : ℕ) : ℝ) := by
            exact_mod_cast h6
          rw [Nat.cast_add] at h7
          linarith)
    have h2 := key adv t ht
    have h3 : prob space (fun S => Wrong (fixedAdv L) (tpAns P τ R (startArr n xs)) (oracle (startArr n xs)) S L.length) *
        (t * (5 * lg n ^ 2 : ℝ) * X + t * (87 * lg n ^ 2 : ℝ)) ≤
          δ' * (t * (5 * lg n ^ 2 : ℝ) * X + t * (87 * lg n ^ 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : average space (fun S => tpAssignTotal P τ R (startArr n xs) (fixedAdv L) S L.length) ≤
        K * ((m * (5 * lg n ^ 2) : ℝ) * U + (m * (5 * lg n ^ 2) + t : ℝ) * (δ' * Q)) * lg (slotN n) ^ kU * Λ := by
      refine htot.trans ?_
      rw [hnum]
      have e1 : ((gapMoves (start n xs) (lups H)).length : ℝ) ≤ m * (5 * lg n ^ 2) := by exact_mod_cast hmv
      have e2 : (L.length : ℝ) ≤ m * (5 * lg n ^ 2) + t := by exact_mod_cast hLl
      gcongr
    push_cast at h1
    linarith

/-! ### The logarithm of the error -/

theorem lgK_low {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ lgK (slotN n) (lowT n T) (δ / slotN n) ∧ lgK (slotN n) (lowT n T) (δ / slotN n) ≤ 10 * lgK n T δ := by
  have hN : 1 ≤ slotN n := Nat.mul_pos (by have := two_le_lg n; unfold slotS; omega) (by positivity)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h3 : (1 : ℝ) ≤ slotN n := by exact_mod_cast hN
  have h4 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' hn
  have h5 : (lg n : ℝ) ≤ 3 * n := by exact_mod_cast (show lg n ≤ 3 * n by have := lg_le n; omega)
  have h6 : (1 : ℝ) ≤ lowT n T := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hT
  have e : (slotN n : ℝ) * lowT n T / (δ / slotN n) = slotN n ^ 2 * lowT n T / δ := by field_simp
  have h7 : (1 : ℝ) ≤ slotN n ^ 2 * lowT n T / δ := by
    rw [le_div_iff₀ hδ]
    calc 1 * δ ≤ 1 * 1 := by linarith
      _ ≤ _ := mul_le_mul (one_le_pow₀ h3) h6 (by norm_num) (by positivity)
  have h8 : (slotN n : ℝ) ^ 2 * lowT n T / δ ≤ Real.exp 1 ^ 9 * (n * T / δ) ^ 4 := by
    have h9 : (lowT n T : ℝ) ≤ 46 * n ^ 2 * T := by
      have : (lg n : ℝ) ^ 2 ≤ (3 * n) ^ 2 := by gcongr
      unfold lowT; push_cast
      gcongr
      nlinarith
    have h10 : (2.7 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := by
      have := Real.exp_one_gt_d9
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 9
    have h11 : (T : ℝ) / δ ≤ (T / δ) ^ 4 := by
      have : (1 : ℝ) ≤ T / δ := by rw [le_div_iff₀ hδ]; linarith
      exact le_self_pow₀ this (by norm_num)
    calc _ ≤ (12 * n) ^ 2 * (46 * n ^ 2 * T) / δ := by gcongr
      _ = 6624 * n ^ 4 * (T / δ) := by ring
      _ ≤ 2.7 ^ 9 * n ^ 4 * (T / δ) ^ 4 := by gcongr; norm_num
      _ ≤ Real.exp 1 ^ 9 * n ^ 4 * (T / δ) ^ 4 := by gcongr
      _ = _ := by ring
  have h9 : (1 : ℝ) ≤ n * T / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have h10 := Real.log_nonneg h9
  unfold lgK
  rw [e]
  refine ⟨by linarith [Real.log_nonneg h7], ?_⟩
  have h11 := Real.log_le_log (by linarith) h8
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at h11
  push_cast at h11
  linarith

theorem rpow_slot {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : x ≤ k) :
    (slotN n : ℝ) ^ x ≤ 12 ^ k * (n : ℝ) ^ x := by
  have h4 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' hn
  calc (slotN n : ℝ) ^ x ≤ (12 * n : ℝ) ^ x := Real.rpow_le_rpow (by positivity) h4 hx
    _ = 12 ^ x * (n : ℝ) ^ x := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (12 : ℝ) ^ (k : ℝ) * (n : ℝ) ^ x := by
      gcongr; norm_num
    _ = _ := by rw [Real.rpow_natCast]

theorem pow_slot_real (n k : ℕ) : (lg (slotN n) : ℝ) ^ k ≤ 3 ^ k * (lg n : ℝ) ^ k := by exact_mod_cast pow_slot n k

/-- The arithmetic of a whole run: `m` updates among `t` operations, `Y` moves for one update. -/
theorem total_arith {m t Y u v w d δ ℓ A B U Q Λ : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hY : Y = 5 * ℓ ^ 2) (hY1 : 1 ≤ Y)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A) (hu : 1 ≤ u) (hv : 1 ≤ v) (hvu : v ≤ u) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hdδ : d ≤ δ)
    (hdw : d * w ≤ δ * v) (hw : 0 ≤ w) (hU : u ≤ 12 * U) (hQ : v ≤ 12 * Q) (hAL : A ≤ 2430 * (ℓ ^ 5 * Λ)) (hQ0 : 0 ≤ Q)
    (hU0 : 0 ≤ U) :
    6000000 * (m * Y * u + (m * Y + t) * (d * v)) * A + m * (87 * ℓ ^ 2) +
      d * (t * Y * (6000000 * w * B) + t * (87 * ℓ ^ 2)) ≤ 3 * 10 ^ 12 * ((m * U + t * (δ * Q)) * (ℓ ^ 7 * Λ)) := by
  have hδ : 0 ≤ δ := hd.trans hdδ
  have h87 : 87 * ℓ ^ 2 ≤ 18 * Y := by rw [hY]; nlinarith [sq_nonneg ℓ]
  have e1 : (m * Y) * (d * v) ≤ (m * Y) * u := by
    have : d * v ≤ 1 * u := mul_le_mul hd1 hvu (by positivity) (by norm_num)
    rw [one_mul] at this; gcongr
  have e2 : t * (d * v) ≤ Y * (t * (δ * v)) := by
    have h1 : t * (d * v) ≤ t * (δ * v) := by gcongr
    have h2 : 1 * (t * (δ * v)) ≤ Y * (t * (δ * v)) := by gcongr
    linarith
  have s1 : 6000000 * (m * Y * u + (m * Y + t) * (d * v)) * A ≤ 6000000 * (2 * (m * Y * u) + Y * (t * (δ * v))) * A := by
    have : m * Y * u + (m * Y + t) * (d * v) ≤ 2 * (m * Y * u) + Y * (t * (δ * v)) := by rw [add_mul]; linarith
    gcongr
  have s2 : m * (87 * ℓ ^ 2) ≤ 18 * (m * Y * u) * A := by
    calc _ ≤ m * (18 * Y) := by gcongr
      _ = 18 * (m * Y * 1) * 1 := by ring
      _ ≤ _ := by gcongr
  have s3 : d * (t * Y * (6000000 * w * B)) ≤ 6000000 * (Y * (t * (δ * v))) * A := by
    calc _ = 6000000 * (t * Y * (d * w)) * B := by ring
      _ ≤ 6000000 * (t * Y * (δ * v)) * A := by gcongr
      _ = _ := by ring
  have s4 : d * (t * (87 * ℓ ^ 2)) ≤ 18 * (Y * (t * (δ * v))) * A := by
    calc _ ≤ δ * (t * (18 * Y)) := by gcongr
      _ = 18 * (Y * (t * (δ * 1))) * 1 := by ring
      _ ≤ _ := by gcongr
  have s5 : m * Y * u + Y * (t * (δ * v)) ≤ 12 * Y * (m * U + t * (δ * Q)) := by
    have h1 : m * Y * u ≤ m * Y * (12 * U) := by gcongr
    have h2 : Y * (t * (δ * v)) ≤ Y * (t * (δ * (12 * Q))) := by gcongr
    linarith
  have hX : 0 ≤ Y * (t * (δ * v)) * A := by positivity
  have hX' : 0 ≤ m * Y * u * A := by positivity
  have hZ : 0 ≤ m * U + t * (δ * Q) := by positivity
  have hL : 0 ≤ ℓ ^ 5 * Λ := by linarith
  calc _ ≤ 12000018 * ((m * Y * u + Y * (t * (δ * v))) * A) := by linarith
    _ ≤ 12000018 * ((12 * Y * (m * U + t * (δ * Q))) * (2430 * (ℓ ^ 5 * Λ))) := by gcongr
    _ = 1749602624400 * ((m * U + t * (δ * Q)) * (ℓ ^ 2 * (ℓ ^ 5 * Λ))) := by rw [hY]; ring
    _ ≤ 3 * 10 ^ 12 * ((m * U + t * (δ * Q)) * (ℓ ^ 2 * (ℓ ^ 5 * Λ))) := by gcongr; norm_num
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The bounds for lists, with powers of `n`.** -/
theorem list_rates {P : PrefixAlg} {n : ℕ} (hn : 1 ≤ n) {xs : List ℤ} (hx : xs.length ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) {τ R : ℕ}
    (hr : TreeRates P 6000000 4 2 4 5 5 (startArr n xs) (lowT n T) (δ / slotN n) τ R
      ((slotN n : ℝ) ^ a) ((slotN n : ℝ) ^ (3 - 3 * a)) ((slotN n : ℝ) ^ (2 - a))) :
    ListRates P (3 * 10 ^ 12) 4 2 7 5 n xs T δ (pivotSpace (slotN n) τ (lowT n T) (δ / slotN n)) τ R
      ((n : ℝ) ^ a) ((n : ℝ) ^ (3 - 3 * a)) ((n : ℝ) ^ (2 - a)) := by
  obtain ⟨hΛ1, hΛ⟩ := lgK_low hn hT hδ hδ1
  have hN : (1 : ℝ) ≤ slotN n := by
    exact_mod_cast (Nat.mul_pos (by have := two_le_lg n; unfold slotS; omega) (by positivity) : 0 < slotN n)
  have hlen := length_startArr hx
  have hδ' : 0 < δ / slotN n := by positivity
  have hδ'1 : δ / slotN n ≤ δ := div_le_self hδ.le hN
  have hL : (2 : ℝ) ≤ lg n := by exact_mod_cast two_le_lg n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU := rpow_slot hn (x := a) (by linarith) 1 (by push_cast; linarith)
  have hQ := rpow_slot hn (x := 3 - 3 * a) (by linarith) 1 (by push_cast; linarith)
  have hW := rpow_slot hn (x := 2 - a) (by linarith) 2 (by push_cast; linarith)
  have hU1 : (1 : ℝ) ≤ (slotN n : ℝ) ^ a := Real.one_le_rpow hN (by linarith)
  have hQ1 : (1 : ℝ) ≤ (slotN n : ℝ) ^ (3 - 3 * a) := Real.one_le_rpow hN (by linarith)
  have hW1 : (slotN n : ℝ) ≤ (slotN n : ℝ) ^ (2 - a) := by
    conv_lhs => rw [← Real.rpow_one (slotN n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hWQ : δ / slotN n * (slotN n : ℝ) ^ (2 - a) ≤ δ * (slotN n : ℝ) ^ (3 - 3 * a) := by
    have h1 : (slotN n : ℝ) ^ (2 - a) = slotN n * (slotN n : ℝ) ^ (1 - a) := by
      rw [show (2 - a) = 1 + (1 - a) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    have h2 : (slotN n : ℝ) ^ (1 - a) ≤ (slotN n : ℝ) ^ (3 - 3 * a) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    rw [h1]
    calc _ = δ * (slotN n : ℝ) ^ (1 - a) := by field_simp
      _ ≤ _ := by gcongr
  have hQU : (slotN n : ℝ) ^ (3 - 3 * a) ≤ (slotN n : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hnN : (n : ℝ) ≤ slotN n := by
    have h1 := (fits n).cap
    have h2 : 2 ^ slotH n * (slotS n - slotH n) ≤ slotN n := by
      rw [slotN, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact_mod_cast h1.trans h2
  have p1 : ∀ k, (1 : ℝ) ≤ (lg (slotN n) : ℝ) ^ k := fun k =>
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ lg (slotN n) by have := two_le_lg (slotN n); omega))
  obtain ⟨hcor, htot⟩ := list_raw hx (by positivity) (by positivity) (by positivity) (by linarith) hδ'.le hr
  set N : ℝ := (slotN n : ℝ) with hNdef
  set Λ' := lgK (slotN n) (lowT n T) (δ / N) with hΛ'
  set Λ := lgK n T δ with hΛdef
  set ℓ : ℝ := (lg n : ℝ) with hℓ
  set ℓ' : ℝ := (lg (slotN n) : ℝ) with hℓ'
  have q : ∀ k, ℓ' ^ k ≤ 3 ^ k * ℓ ^ k := pow_slot_real n
  have hΛ0 : 0 ≤ Λ := by linarith
  -- a bound of the array structure plus something small
  have up : ∀ (c : ℝ) (k : ℕ) {V v : ℝ} (j : ℕ), 0 ≤ c → V ≤ 12 ^ j * v → 0 ≤ v → 0 ≤ V →
      c * V * ℓ' ^ k * Λ' ≤ c * (12 ^ j * 3 ^ k * 10) * v * ℓ ^ k * Λ := by
    intro c k V v j hc hV hv hV0
    calc _ ≤ c * (12 ^ j * v) * (3 ^ k * ℓ ^ k) * (10 * Λ) := by gcongr; exact q k
      _ = _ := by ring
  have one : ∀ (k : ℕ) {V : ℝ}, 0 ≤ V → V ≤ V * ℓ' ^ k * Λ' := by
    intro k V hV
    calc V = V * 1 * 1 := by ring
      _ ≤ _ := by gcongr; exact p1 k
  refine ⟨⟨hcor.1, fun adv => (hcor.2 adv).trans hδ'1⟩, ?_, ?_, ?_, ?_⟩
  · intro S hS
    have h1 := hr.build S (by rwa [hlen])
    rw [hlen, ← hΛ', ← hℓ'] at h1
    have e : (tpiBuild P τ R n (S.sort (· ≤ ·)) xs).cost = 1 + ((gapStart n xs).cost +
        ((cellsLay (slotS n) (start n xs).lay []).cost + (tpBuild P τ R (S.sort (· ≤ ·)) (startArr n xs)).cost)) := by
      rw [← cells_start hx]; simp only [tpiBuild, cost_bind, cost_tick, cost_pure, gapStart_val, start_s, Nat.add_zero]
    have h2 : ((tpiBuild P τ R n (S.sort (· ≤ ·)) xs).cost : ℝ) ≤
        3 * n + 9 * N + (tpBuild P τ R (S.sort (· ≤ ·)) (startArr n xs)).cost := by
      have h0 := prep_le hx
      have h9 : (tpiBuild P τ R n (S.sort (· ≤ ·)) xs).cost ≤
          3 * n + 9 * slotN n + (tpBuild P τ R (S.sort (· ≤ ·)) (startArr n xs)).cost := by omega
      rw [hNdef]; exact_mod_cast h9
    have h3 := one 4 (V := N ^ (2 - a)) (by positivity)
    have h4 := up 6000012 4 2 (by norm_num) hW (by positivity) (by positivity)
    have h5 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - a) * ℓ ^ 4 * Λ := by positivity
    push_cast at h1 ⊢
    nlinarith
  · intro S hS h l r
    have hb := gapRange_spec (run_inv hx h) l r
    have hs := tpiState_eq P τ R hx S h
    have h7 : ((tpiQuery P (tpiState P τ R n xs S h) l r).cost : ℝ) ≤
        (2 * slotH n + 4 : ℕ) + 6000000 * N ^ (3 - 3 * a) * ℓ' ^ 2 * Λ' := by
      have h0 : (0 : ℝ) ≤ 6000000 * N ^ (3 - 3 * a) * ℓ' ^ 2 * Λ' := by positivity
      rw [hs]
      simp only [tpiQuery, cost_bind, cost_tick]
      rcases hb with ⟨⟨h1, -⟩ | ⟨p, q, h1, -⟩, h2⟩
      · rw [h1]
        simp only [cost_pure]
        have : ((1 + ((gapRange (gapRun (start n xs) (lups h)) l r).cost + 0) : ℕ) : ℝ) ≤ (2 * slotH n + 4 : ℕ) := by
          exact_mod_cast (by omega)
        linarith
      · rw [h1]
        have h3 := hr.query S (by rwa [hlen]) (lowL (start n xs) h) p q
        rw [hlen, ← hΛ', ← hℓ'] at h3
        have : ((1 + (gapRange (gapRun (start n xs) (lups h)) l r).cost : ℕ) : ℝ) ≤ (2 * slotH n + 4 : ℕ) := by
          exact_mod_cast (by omega)
        push_cast at this h3 ⊢
        linarith
    have h8 : ((2 * slotH n + 4 : ℕ) : ℝ) ≤ 4 * ℓ ^ 2 := by
      have h1 := slotH_le n
      have h2 := two_le_lg n
      rw [hℓ]; exact_mod_cast (show 2 * slotH n + 4 ≤ 4 * lg n ^ 2 by nlinarith)
    have h9 := up 6000000 2 1 (by norm_num) hQ (by positivity) (by positivity)
    have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 - 3 * a) := Real.one_le_rpow hn' (by linarith)
    have hΛ9 : 1 ≤ 10 * Λ := by linarith
    have h10 : 4 * ℓ ^ 2 ≤ 40 * ((n : ℝ) ^ (3 - 3 * a) * ℓ ^ 2 * Λ) := by
      calc 4 * ℓ ^ 2 = 4 * (1 * ℓ ^ 2 * 1) := by ring
        _ ≤ 4 * ((n : ℝ) ^ (3 - 3 * a) * ℓ ^ 2 * (10 * Λ)) := by gcongr
        _ = _ := by ring
    have h5 : (0 : ℝ) ≤ (n : ℝ) ^ (3 - 3 * a) * ℓ ^ 2 * Λ := by positivity
    push_cast
    nlinarith
  · intro adv t ht
    refine (htot adv t ht).trans ?_
    have hA : 1 ≤ ℓ' ^ 5 * Λ' := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (p1 5) hΛ1 (by norm_num) (by positivity)
    have hBA : ℓ' ^ 4 * Λ' ≤ ℓ' ^ 5 * Λ' :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simpa using p1 1) (by norm_num)) (by linarith)
    have hAL : ℓ' ^ 5 * Λ' ≤ 2430 * (ℓ ^ 5 * Λ) := by
      calc _ ≤ (3 ^ 5 * ℓ ^ 5) * (10 * Λ) := by gcongr; exact q 5
        _ = _ := by ring
    have := total_arith (m := numUpd n xs adv t) (t := t) (Y := 5 * ℓ ^ 2) (u := N ^ a) (v := N ^ (3 - 3 * a))
      (w := N ^ (2 - a)) (d := δ / N) (δ := δ) (ℓ := ℓ) (A := ℓ' ^ 5 * Λ') (B := ℓ' ^ 4 * Λ') (U := (n : ℝ) ^ a)
      (Q := (n : ℝ) ^ (3 - 3 * a)) (Λ := Λ) (by positivity) (by positivity) rfl (by nlinarith) hA (by positivity) hBA hU1 hQ1
      hQU hδ'.le (hδ'1.trans hδ1) hδ'1 hWQ (by positivity) (by simpa using hU) (by simpa using hQ) hAL (by positivity) (by positivity)
    push_cast
    convert this using 1 <;> ring
  · intro S hS h
    have h1 := hr.space S (by rwa [hlen]) ((gapMoves (start n xs) (lups h)).map asAOp)
    rw [hlen, ← hΛ', ← hℓ'] at h1
    have h2 := lay_cells_le hx (lups h)
    have e : tpiMemory P τ R n xs S h = tpMemory P τ R (startArr n xs) S ((gapMoves (start n xs) (lups h)).map asAOp) +
        (gapRun (start n xs) (lups h)).lay.cells := by
      simp only [tpiMemory, gapStart_val, start_s, cells_start hx]; rfl
    have h3 : (tpiMemory P τ R n xs S h : ℝ) ≤
        tpMemory P τ R (startArr n xs) S ((gapMoves (start n xs) (lups h)).map asAOp) + (n + 2 * N) := by
      rw [e, hNdef]; exact_mod_cast Nat.add_le_add_left h2 _
    have h4 := one 5 (V := N ^ (2 - a)) (by positivity)
    have h5 := up 6000003 5 2 (by norm_num) hW (by positivity) (by positivity)
    have h6 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - a) * ℓ ^ 5 * Λ := by positivity
    push_cast at h1 ⊢
    nlinarith

end RangeLIS.Gap
