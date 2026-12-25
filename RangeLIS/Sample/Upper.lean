import RangeLIS.Sample.UpperDefs
import RangeLIS.Sample.Draw
import RangeLIS.Sample.Param
import RangeLIS.Sample.General

/-!
# The theorem of the paper on exact range LIS (`thm:upper`), with drawing, parameters and randomised adversaries

* `upper`: for `a = p/q` and `δ = dn/dd`, the structure that computes its parameters and draws its sample has all the guarantees.
* `upper_real`: for real `a` and `δ`. Suitable `p`, `q ≤ lg n` and `dd` exist, and the constant is eight times as large.
-/

namespace RangeLIS.Sample

open Steps Adaptive Headline Finset PivotAlg TreePivot SqrtAlg
open scoped ENNReal

section
variable {c : Cfg} {a₀ : Arr}

/-- The state is that of `R6`'s structure with the drawn sample. -/
theorem rlState_eq (hs : (c.params a₀.length).val.s ≤ a₀.length) {us : List ℕ} (hus : us ∈ randoms a₀.length) (h : List AOp) :
    let P := (c.params a₀.length).val
    rlState c a₀ us h = ⟨P.τ, P.b, tpState (sqrtAlgB P.b) P.τ P.b a₀ (drawnSet P.s a₀.length us) h⟩ := by
  intro P
  have h0 : (rlBuild c us a₀).val =
      ⟨P.τ, P.b, (tpBuild (sqrtAlgB P.b) P.τ P.b ((drawnSet P.s a₀.length us).sort (· ≤ ·)) a₀).val⟩ := by
    rw [← drawSample_val hs hus]; rfl
  rw [rlState, tpState, tpRun, h0]
  generalize (tpBuild (sqrtAlgB P.b) P.τ P.b ((drawnSet P.s a₀.length us).sort (· ≤ ·)) a₀).val = S
  generalize ups h = ops
  induction ops generalizing S with
  | nil => rfl
  | cons po ops ih => exact ih _

theorem rlAns_eq (hs : (c.params a₀.length).val.s ≤ a₀.length) {us : List ℕ} (hus : us ∈ randoms a₀.length) :
    let P := (c.params a₀.length).val
    rlAns c a₀ us = tpAns (sqrtAlgB P.b) P.τ P.b a₀ (drawnSet P.s a₀.length us) := by
  intro P
  funext h o
  cases o with
  | upd x v => rfl
  | qry l r =>
    change (rlQuery (rlState c a₀ us h) l r).val = _
    rw [rlState_eq hs hus]
    rfl

theorem rlAssignTotal_eq (hs : (c.params a₀.length).val.s ≤ a₀.length) {us : List ℕ} (hus : us ∈ randoms a₀.length)
    (adv : List ℕ → AOp) (t : ℕ) :
    let P := (c.params a₀.length).val
    rlAssignTotal c a₀ adv us t = tpAssignTotal (sqrtAlgB P.b) P.τ P.b a₀ adv (drawnSet P.s a₀.length us) t := by
  intro P
  rw [rlAssignTotal, tpAssignTotal, rlAns_eq hs hus]
  refine sum_congr rfl fun i _ => ?_
  cases opAt adv (tpAns (sqrtAlgB P.b) P.τ P.b a₀ (drawnSet P.s a₀.length us)) i with
  | qry l r => rfl
  | upd x v =>
    change (rlAssign (rlState c a₀ us _) x v).cost = _
    rw [rlState_eq hs hus]
    rfl

end

theorem expect_uniform_congr {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) {f g : Ω → ℕ} (h : ∀ x ∈ s, f x = g x) :
    expect (PMF.uniformOfFinset s hs) f = expect (PMF.uniformOfFinset s hs) g := by
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ s
  · rw [h x hx]
  · rw [PMF.uniformOfFinset_apply_of_notMem hs hx, zero_mul, zero_mul]

theorem Pr_uniform_congr {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) {A B : Ω → Prop} (h : ∀ x ∈ s, (A x ↔ B x)) :
    Pr (PMF.uniformOfFinset s hs) A = Pr (PMF.uniformOfFinset s hs) B := by
  classical
  rw [Pr_uniform, Pr_uniform, prob, prob]
  congr 4
  ext x
  simp only [mem_filter]
  exact and_congr_right fun hx => h x hx

/-- **Exact range LIS** (`thm:upper`), for `a = p/q` and `δ = dn/dd`. -/
theorem upper (c : Cfg) (hc : c.OK) (a₀ : Arr) (h0 : 1 ≤ a₀.length) : Upper c a₀ 25000000 c.a c.δ := by
  obtain ⟨n, hn⟩ : ∃ n, a₀.length = n := ⟨_, rfl⟩
  have hd : (0 : ℝ) < c.dn := by exact_mod_cast hc.dn_pos
  have hd' : (0 : ℝ) < c.dd := by exact_mod_cast hc.dn_pos.trans_le hc.δ_le
  have hq : (0 : ℝ) < c.q := by exact_mod_cast hc.q_pos
  have hδ : 0 < c.δ := div_pos hd hd'
  have hδ1 : c.δ ≤ 1 := by rw [Cfg.δ, div_le_one hd']; exact_mod_cast hc.δ_le
  have ha1 : c.a ≤ 1 := by rw [Cfg.a, div_le_one hq]; exact_mod_cast hc.a_le
  have ha : 3 / 4 ≤ c.a := by
    rw [Cfg.a, le_div_iff₀ hq]
    have : (3 : ℝ) * c.q ≤ 4 * c.p := by exact_mod_cast hc.a_ge
    linarith
  obtain ⟨⟨s1, -⟩, ⟨s2, s3, s4⟩, s5, s6, s7⟩ := params_spec hc.q_pos hc.a_ge hc.a_le hc.T_pos hc.dn_pos hc.δ_le h0
  have pc := params_cost (T := c.T) hc.a_ge hc.a_le hc.T_pos hc.dn_pos hc.δ_le h0
  have H := gen_rate a₀ rfl h0 hc.T_pos hδ hδ1 ha ha1 s1 s2 s3 s4 s5 s6 s7
  have hs : (c.params a₀.length).val.s ≤ a₀.length := s5
  change MonteCarlo a₀ c.T c.δ (samples a₀.length (c.params a₀.length).val.s)
    (tpAns (sqrtAlgB (c.params a₀.length).val.b) (c.params a₀.length).val.τ (c.params a₀.length).val.b a₀) ∧ _ at H
  have hΛ := (one_le_lgK h0 hc.T_pos hδ hδ1).2
  have hL1 := one_le_lg_pow a₀.length
  have hx := one_le_cast h0
  have hW := one_le_pow h0 (show 0 ≤ 2 - c.a by linarith)
  have hnW : (a₀.length : ℝ) ≤ (a₀.length : ℝ) ^ (2 - c.a) := by
    simpa using pow_mono h0 (show 1 ≤ 2 - c.a by linarith)
  have big : ∀ {X : ℝ} (k : ℕ), 1 ≤ X →
      1 ≤ X * (lg a₀.length : ℝ) ^ k * lgK a₀.length c.T c.δ := fun k hX =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hX (hL1 k)) hΛ
  refine ⟨against_random (by positivity) (by positivity) (by positivity) (fun adv hadv => ?_) fun adv hadv t ht => ?_,
    fun us hus => ?_, fun us hus h l r => ?_, fun us hus h x v => ?_, fun us hus h => ?_⟩
  · rw [Pr_uniform_congr (randoms_ne _) (B := (fun S => Wrong adv (tpAns (sqrtAlgB (c.params a₀.length).val.b)
      (c.params a₀.length).val.τ (c.params a₀.length).val.b a₀) (oracle a₀) S c.T) ∘
        drawnSet (c.params a₀.length).val.s a₀.length) fun us hus => by
          simp only [Wrong, Function.comp, rlAns_eq hs hus], ← Pr_map, drawnSet_uniform hs, Pr_uniform]
    exact ENNReal.ofReal_le_ofReal (H.1.2 adv hadv)
  · rw [expect_uniform_congr (randoms_ne _) (g := (fun S => tpAssignTotal (sqrtAlgB (c.params a₀.length).val.b)
      (c.params a₀.length).val.τ (c.params a₀.length).val.b a₀ adv S t) ∘
        drawnSet (c.params a₀.length).val.s a₀.length) fun us hus => rlAssignTotal_eq hs hus adv t,
      ← expect_map, drawnSet_uniform hs, expect_uniform]
    refine ENNReal.ofReal_le_ofReal ((H.2.2 adv hadv t ht).trans (le_of_eq ?_))
    push_cast; ring
  · have h1 := (H.2.1 _ (drawnSet_mem hs hus)).1
    have h2 := drawSample_cost hs us
    have e : (rlBuild c us a₀).cost = 1 + (a₀.length + 1 + ((c.params a₀.length).cost + ((drawSample (c.params a₀.length).val.s
        a₀.length us).cost + (tpBuild (sqrtAlgB (c.params a₀.length).val.b) (c.params a₀.length).val.τ (c.params a₀.length).val.b
          ((drawnSet (c.params a₀.length).val.s a₀.length us).sort (· ≤ ·)) a₀).cost))) := by
      rw [← drawSample_val hs hus]; rfl
    have h3 : ((drawSample (c.params a₀.length).val.s a₀.length us).cost : ℝ) ≤ 8 * a₀.length + 7 := by exact_mod_cast h2
    have pc' : ((c.params a₀.length).cost : ℝ) ≤ 10 * lg a₀.length * lgK a₀.length c.T c.δ := pc
    have h4 : (lg a₀.length : ℝ) * lgK a₀.length c.T c.δ ≤
        (a₀.length : ℝ) ^ (2 - c.a) * lg a₀.length ^ 4 * lgK a₀.length c.T c.δ := by
      have h5 : (lg a₀.length : ℝ) ≤ (lg a₀.length : ℝ) ^ 4 := by
        simpa using lg_pow_mono a₀.length (show 1 ≤ 4 by norm_num)
      gcongr
      exact h5.trans (le_mul_of_one_le_left (by positivity) hW)
    have h6 : (a₀.length : ℝ) ≤ (a₀.length : ℝ) ^ (2 - c.a) * lg a₀.length ^ 4 * lgK a₀.length c.T c.δ := by
      calc (a₀.length : ℝ) ≤ (a₀.length : ℝ) ^ (2 - c.a) * 1 * 1 := by linarith
        _ ≤ _ := by gcongr; exact hL1 4
    rw [e]
    have h1' : ((tpBuild (sqrtAlgB (c.params a₀.length).val.b) (c.params a₀.length).val.τ (c.params a₀.length).val.b
          ((drawnSet (c.params a₀.length).val.s a₀.length us).sort (· ≤ ·)) a₀).cost : ℝ) ≤
        20000000 * (a₀.length : ℝ) ^ (2 - c.a) * lg a₀.length ^ 4 * lgK a₀.length c.T c.δ := h1
    push_cast
    linarith
  · have h1 := ((H.2.1 _ (drawnSet_mem hs hus)).2 h).1 l r
    rw [rlState_eq hs hus]
    refine le_trans h1 ?_
    have := big 2 (one_le_pow h0 (show 0 ≤ 3 - 3 * c.a by linarith))
    push_cast
    linarith
  · have h1 := ((H.2.1 _ (drawnSet_mem hs hus)).2 h).2.1 x v
    rw [rlState_eq hs hus]
    refine le_trans h1 ?_
    have := big 4 hW
    push_cast
    linarith
  · have h1 := ((H.2.1 _ (drawnSet_mem hs hus)).2 h).2.2
    have e : rlMemory c a₀ us h = tpMemory (sqrtAlgB (c.params a₀.length).val.b) (c.params a₀.length).val.τ
        (c.params a₀.length).val.b a₀ (drawnSet (c.params a₀.length).val.s a₀.length us) h + 2 := by
      simp only [rlMemory, drawSample_val hs hus, Finset.sort_toFinset]
    have h1' : (tpMemory (sqrtAlgB (c.params a₀.length).val.b) (c.params a₀.length).val.τ
        (c.params a₀.length).val.b a₀ (drawnSet (c.params a₀.length).val.s a₀.length us) h : ℝ) ≤
        20000000 * (a₀.length : ℝ) ^ (2 - c.a) * lg a₀.length ^ 5 * lgK a₀.length c.T c.δ := h1
    have := big 5 hW
    rw [e]
    push_cast
    linarith

/-! ### Real `a` and `δ` -/

/-- `a` rounded up to a multiple of `1/q`, for `q` about `log₂ n`: `n^a` grows by a factor of at most `4`. -/
theorem round_exponent {n : ℕ} (h0 : 1 ≤ n) {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    ∃ p q : ℕ, 0 < q ∧ q ≤ lg n ∧ 3 * q ≤ 4 * p ∧ p ≤ q ∧ a ≤ (p : ℝ) / q ∧ (n : ℝ) ^ ((p : ℝ) / q) ≤ 4 * (n : ℝ) ^ a := by
  have hx : (0 : ℝ) < n := lt_of_lt_of_le one_pos (one_le_cast h0)
  obtain ⟨q, hq⟩ : ∃ q, q = max (Nat.log 2 n) 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := hq ▸ le_max_right _ _
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have h1 : a * q ≤ ⌈a * q⌉₊ := Nat.le_ceil _
  have h2 : (⌈a * q⌉₊ : ℝ) ≤ a * q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : a ≤ (⌈a * q⌉₊ : ℝ) / q := (le_div_iff₀ hqR).2 h1
  refine ⟨⌈a * q⌉₊, q, hq1, ?_, ?_, Nat.ceil_le.2 (by nlinarith), h4, ?_⟩
  · have := Nat.log_mono_right (b := 2) (show n ≤ n + 2 by omega)
    unfold lg; omega
  · have : (3 : ℝ) * q ≤ 4 * ⌈a * q⌉₊ := by nlinarith
    exact_mod_cast this
  · have h5 : (n : ℝ) ≤ (4 : ℝ) ^ (q : ℝ) := by
      have h6 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h7 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8 : n ≤ 4 ^ q := by rw [show 4 = 2 ^ 2 by norm_num, ← _root_.pow_mul]; omega
      rw [Real.rpow_natCast]; exact_mod_cast h8
    have h9 : (n : ℝ) ^ (1 / (q : ℝ)) ≤ 4 := by
      calc _ ≤ ((4 : ℝ) ^ (q : ℝ)) ^ (1 / (q : ℝ)) := Real.rpow_le_rpow hx.le h5 (by positivity)
        _ = 4 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hqR.ne', Real.rpow_one]
    have h10 : (⌈a * q⌉₊ : ℝ) / q ≤ 1 / q + a := by
      rw [div_le_iff₀ hqR]
      calc _ ≤ _ := h2
        _ = _ := by field_simp; ring
    calc _ ≤ (n : ℝ) ^ (1 / (q : ℝ) + a) := pow_mono h0 h10
      _ = (n : ℝ) ^ (1 / (q : ℝ)) * (n : ℝ) ^ a := Real.rpow_add hx _ _
      _ ≤ _ := by gcongr

/-- **Exact range LIS** (`thm:upper`), for all real `3/4 ≤ a ≤ 1` and `0 < δ ≤ 1` and all `n, T ≥ 1`: the structure with suitable whole
numbers `p ≤ q ≤ lg n` and `dd = ⌈1/δ⌉`, which depend on `n`, `a` and `δ` only. -/
theorem upper_real {n T : ℕ} (h0 : 1 ≤ n) (hT : 1 ≤ T) {a δ : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c : Cfg, c.OK ∧ c.T = T ∧ c.q ≤ lg n ∧ c.dn = 1 ∧ c.dd = ⌈1 / δ⌉₊ ∧
      ∀ a₀ : Arr, a₀.length = n → Upper c a₀ 200000000 a δ := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := round_exponent h0 ha ha1
  have hx : (0 : ℝ) < n := lt_of_lt_of_le one_pos (one_le_cast h0)
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hd1 : 1 ≤ ⌈1 / δ⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hd : 1 / δ ≤ ⌈1 / δ⌉₊ := Nat.le_ceil _
  have hdR : (0 : ℝ) < ⌈1 / δ⌉₊ := by exact_mod_cast hd1
  have hd2 : (⌈1 / δ⌉₊ : ℝ) ≤ 2 * (1 / δ) := by
    have h7 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / δ)).le
    have h8 : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
    linarith
  let c : Cfg := ⟨p, q, T, 1, ⌈1 / δ⌉₊⟩
  have hc : c.OK := ⟨h1, h3, h4, hT, one_pos, hd1⟩
  have ea : c.a = (p : ℝ) / q := rfl
  have eδ : c.δ = 1 / (⌈1 / δ⌉₊ : ℝ) := by simp [c, Cfg.δ]
  have hδ' : c.δ ≤ δ := by rw [eδ, div_le_iff₀ hdR]; rwa [div_le_iff₀ hδ, mul_comm] at hd
  have hδ0 : 0 < c.δ := by rw [eδ]; positivity
  have hΛ0 := (one_le_lgK h0 hT hδ0 (hδ'.trans hδ1)).2
  have hΛ : lgK n T c.δ ≤ 2 * lgK n T δ := by
    have h7 := (one_le_lgK h0 hT hδ hδ1).1
    have h8 : (n : ℝ) * T / c.δ ≤ 2 * (n * T / δ) := by
      rw [eδ]
      calc _ = n * T * (⌈1 / δ⌉₊ : ℝ) := by field_simp
        _ ≤ n * T * (2 * (1 / δ)) := by gcongr
        _ = _ := by ring
    have h9 := Real.log_le_log (by positivity) h8
    rw [Real.log_mul (by norm_num) (by positivity)] at h9
    unfold lgK
    linarith [Real.log_two_lt_d9]
  refine ⟨c, hc, rfl, h2, rfl, rfl, fun a₀ hn => ?_⟩
  subst hn
  have H := upper c hc a₀ h0
  have hW : (a₀.length : ℝ) ^ (2 - c.a) ≤ (a₀.length : ℝ) ^ (2 - a) := pow_mono h0 (by rw [ea]; linarith)
  have hQ : (a₀.length : ℝ) ^ (3 - 3 * c.a) ≤ (a₀.length : ℝ) ^ (3 - 3 * a) := pow_mono h0 (by rw [ea]; linarith)
  have hU : (a₀.length : ℝ) ^ c.a ≤ 4 * (a₀.length : ℝ) ^ a := h6
  have hΛ1 := (one_le_lgK h0 hT hδ hδ1).2
  have hcT : c.T = T := rfl
  have key : ∀ {X Y : ℝ} (k : ℕ), 0 ≤ X → X ≤ Y → (25000000 : ℕ) * X * lg a₀.length ^ k * lgK a₀.length c.T c.δ ≤
      (200000000 : ℕ) * Y * lg a₀.length ^ k * lgK a₀.length c.T δ := fun {X Y} k hX hXY => by
    rw [hcT]
    have hY := hX.trans hXY
    calc _ ≤ (25000000 : ℕ) * Y * lg a₀.length ^ k * (2 * lgK a₀.length T δ) := by gcongr
      _ = 50000000 * (Y * lg a₀.length ^ k * lgK a₀.length T δ) := by push_cast; ring
      _ ≤ 200000000 * (Y * lg a₀.length ^ k * lgK a₀.length T δ) := by
          gcongr; norm_num
      _ = _ := by push_cast; ring
  refine ⟨⟨fun coins adv hadv => (H.random.correct coins adv hadv).trans (ENNReal.ofReal_le_ofReal hδ'),
    fun coins adv hadv t ht => (H.random.assign_total coins adv hadv t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    fun us hus => (H.build us hus).trans (key 4 (by positivity) hW),
    fun us hus h l r => (H.query us hus h l r).trans (key 2 (by positivity) hQ),
    fun us hus h x v => (H.assign us hus h x v).trans (key 4 (by positivity) hW),
    fun us hus h => (H.space us hus h).trans (key 5 (by positivity) hW)⟩
  rw [hcT]
  generalize hm : (expect coins fun i => numAssign a₀ (adv i) t).toReal = m
  have hm0 : 0 ≤ m := hm ▸ ENNReal.toReal_nonneg
  calc _ ≤ (m * (4 * (a₀.length : ℝ) ^ a) + 4 * (t * (δ * (a₀.length : ℝ) ^ (3 - 3 * a)))) *
        ((25000000 : ℕ) * lg a₀.length ^ 5 * (2 * lgK a₀.length T δ)) := by
        have h7 : (t : ℝ) * (c.δ * (a₀.length : ℝ) ^ (3 - 3 * c.a)) ≤ t * (δ * (a₀.length : ℝ) ^ (3 - 3 * a)) := by gcongr
        have h8 : 0 ≤ (t : ℝ) * (δ * (a₀.length : ℝ) ^ (3 - 3 * a)) := by positivity
        have h9 : m * (a₀.length : ℝ) ^ c.a ≤ m * (4 * (a₀.length : ℝ) ^ a) := by gcongr
        have h10 : (0 : ℝ) ≤ lgK a₀.length T c.δ := by linarith
        have h11 : (0 : ℝ) ≤ m * (4 * (a₀.length : ℝ) ^ a) := by positivity
        refine mul_le_mul (by linarith) (by gcongr) (by positivity) (by linarith)
    _ = _ := by push_cast; ring

end RangeLIS.Sample
