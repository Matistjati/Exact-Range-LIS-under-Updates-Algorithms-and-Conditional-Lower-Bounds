import RangeLIS.KTreeFoldDefs
import RangeLIS.Monge
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# The divide-and-conquer maxima of the batched fold: correctness and count

Definitions in `RangeLIS/KTreeFoldDefs.lean`. Abstract layer: any window oracle `C`, any row
keys `rowKey t`; the rightmost argmax (`IsRightmostArgmax`, Monge.lean) enters through two
hypotheses (it exists, and it is nondecreasing in the probe), which `KTreeFoldPiece.lean`
discharges from `KWin`. The count bound holds for every `C` and needs no hypothesis.
-/

namespace RangeLIS

section Scan

variable (C : ℕ → ℕ → ℕ) (t : List ℕ) (b : ℕ)

/-- What `fScan` returns on an increasing list of rows. -/
def ScanOK (l : List ℕ) (r : Option (ℕ × ℕ)) : Prop :=
  match r with
  | none => ∀ i ∈ l, ¬ rowKey t i ≤ b
  | some (v, a) => a ∈ l ∧ rowKey t a ≤ b ∧ v = a + C (rowKey t a) b ∧
      (∀ i ∈ l, rowKey t i ≤ b → i + C (rowKey t i) b ≤ v) ∧
      (∀ i ∈ l, rowKey t i ≤ b → a < i → i + C (rowKey t i) b < v)

theorem fScan_ok : ∀ l : List ℕ, l.Pairwise (· < ·) → ScanOK C t b l (fScan C t b l).1
  | [], _ => by simp [fScan, ScanOK]
  | j :: js, hl => by
    have ih := fScan_ok js (List.pairwise_cons.1 hl).2
    have hj : ∀ i ∈ js, j < i := (List.pairwise_cons.1 hl).1
    unfold fScan
    by_cases hf : rowKey t j ≤ b
    · rw [if_pos hf]
      rcases hr : (fScan C t b js).1 with _ | ⟨bv, ba⟩
      · rw [hr] at ih
        refine ⟨List.mem_cons_self, hf, rfl, ?_, ?_⟩
        · intro i hi hib
          rcases List.mem_cons.1 hi with rfl | hi
          · exact le_rfl
          · exact absurd hib (ih i hi)
        · intro i hi hib hji
          rcases List.mem_cons.1 hi with rfl | hi
          · omega
          · exact absurd hib (ih i hi)
      · rw [hr] at ih
        obtain ⟨hba, hbf, hbv, hmax, hright⟩ := ih
        simp only
        by_cases hlt : bv < j + C (rowKey t j) b
        · rw [if_pos hlt]
          refine ⟨List.mem_cons_self, hf, rfl, ?_, ?_⟩
          · intro i hi hib
            rcases List.mem_cons.1 hi with rfl | hi
            · exact le_rfl
            · exact (hmax i hi hib).trans hlt.le
          · intro i hi hib hji
            rcases List.mem_cons.1 hi with rfl | hi
            · omega
            · exact lt_of_le_of_lt (hmax i hi hib) hlt
        · rw [if_neg hlt]
          refine ⟨List.mem_cons_of_mem _ hba, hbf, hbv, ?_, ?_⟩
          · intro i hi hib
            rcases List.mem_cons.1 hi with rfl | hi
            · omega
            · exact hmax i hi hib
          · intro i hi hib hji
            rcases List.mem_cons.1 hi with rfl | hi
            · have := hj ba hba; omega
            · exact hright i hi hib hji
    · rw [if_neg hf]
      rcases hr : (fScan C t b js).1 with _ | ⟨bv, ba⟩
      · rw [hr] at ih
        intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact hf
        · exact ih i hi
      · rw [hr] at ih
        obtain ⟨hba, hbf, hbv, hmax, hright⟩ := ih
        refine ⟨List.mem_cons_of_mem _ hba, hbf, hbv, ?_, ?_⟩
        · intro i hi hib
          rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd hib hf
          · exact hmax i hi hib
        · intro i hi hib hji
          rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd hib hf
          · exact hright i hi hib hji

/-- `fScan` reads at most one window value per row. -/
theorem fScan_count : ∀ l : List ℕ, (fScan C t b l).2 ≤ l.length
  | [] => by simp [fScan]
  | j :: js => by
    have ih := fScan_count js
    unfold fScan
    split_ifs
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

/-- If the rows contain the (global) rightmost argmax, the scan returns it. -/
theorem fScan_ra {p : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (hlp : ∀ i ∈ l, i ≤ p) {j₀ : ℕ}
    (hra : IsRightmostArgmax C (rowKey t) p b j₀) (hj₀ : j₀ ∈ l) :
    (fScan C t b l).1 = some (j₀ + C (rowKey t j₀) b, j₀) := by
  have hok := fScan_ok C t b l hl
  obtain ⟨-, hf₀, hmax₀, hright₀⟩ := hra
  rcases hr : (fScan C t b l).1 with _ | ⟨v, a⟩
  · rw [hr] at hok; exact absurd hf₀ (hok j₀ hj₀)
  · rw [hr] at hok
    obtain ⟨ha, haf, hv, hmax, hright⟩ := hok
    have e1 := hmax j₀ hj₀ hf₀
    have e2 := hmax₀ a (hlp a ha) haf
    have hva : v = j₀ + C (rowKey t j₀) b := by omega
    have : a = j₀ := by
      rcases lt_trichotomy a j₀ with h | h | h
      · have := hright j₀ hj₀ hf₀ h; omega
      · exact h
      · have := hright₀ a (hlp a ha) haf h; omega
    rw [hva, this]

end Scan

/-! ### The maxima -/

/-- The equation of `fMaxima` on a nonempty probe list split at its middle. -/
theorem fMaxima_eq (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) (probes : List ℕ) (low high : ℕ)
    {b : ℕ} {R : List ℕ} (h : probes.drop (probes.length / 2) = b :: R) :
    fMaxima τ C t probes low high =
      let s := fScan C t b (List.range' low (high + 1 - low))
      let arg := (s.1.map Prod.snd).getD low
      let best := (s.1.map Prod.fst).getD 0
      let L := fMaxima τ C t (probes.take (probes.length / 2)) low arg
      let Rr := fMaxima τ C t R arg high
      (L.1 ++ (b, min best τ) :: Rr.1, s.2 + L.2 + Rr.2) := by
  rw [fMaxima]
  split
  · rename_i h'; rw [h] at h'; exact absurd h' (List.cons_ne_nil _ _)
  · rename_i b' R' h'
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h'
    rfl

theorem fMaxima_nil (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) (low high : ℕ) :
    fMaxima τ C t [] low high = ([], 0) := by
  rw [fMaxima]; rfl

/-- Where the scan's argmax lies. -/
theorem fScan_arg_mem (C : ℕ → ℕ → ℕ) (t : List ℕ) (b low high : ℕ) (hlh : low ≤ high) :
    low ≤ ((fScan C t b (List.range' low (high + 1 - low))).1.map Prod.snd).getD low ∧
    ((fScan C t b (List.range' low (high + 1 - low))).1.map Prod.snd).getD low ≤ high := by
  have hok := fScan_ok C t b (List.range' low (high + 1 - low)) (List.pairwise_lt_range')
  rcases hr : (fScan C t b (List.range' low (high + 1 - low))).1 with _ | ⟨v, a⟩
  · simp only [Option.map_none, Option.getD_none]; omega
  · rw [hr] at hok
    have := List.mem_range'_1.1 hok.1
    simp only [Option.map_some, Option.getD_some]; omega

section Spec

variable (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) (p N : ℕ)

/-- **Maxima.** On sorted probes whose rightmost argmaxes lie in `[low, high]` (`high ≤ p`),
`fMaxima` returns, for every probe, the capped maximum score, given that the rightmost argmax is
nondecreasing in the probe. -/
theorem fMaxima_spec
    (hmono : ∀ b b' j j', b ≤ b' → b' ≤ N → IsRightmostArgmax C (rowKey t) p b j →
      IsRightmostArgmax C (rowKey t) p b' j' → j ≤ j') :
    ∀ (probes : List ℕ) (low high : ℕ), high ≤ p → probes.Pairwise (· ≤ ·) →
      (∀ b ∈ probes, b ≤ N) →
      (∀ b ∈ probes, ∃ j, IsRightmostArgmax C (rowKey t) p b j ∧ low ≤ j ∧ j ≤ high) →
      (∀ x ∈ (fMaxima τ C t probes low high).1,
          ∃ j, IsRightmostArgmax C (rowKey t) p x.1 j ∧ x.2 = min (j + C (rowKey t j) x.1) τ) ∧
      (∀ b ∈ probes, ∃ x ∈ (fMaxima τ C t probes low high).1, x.1 = b) := by
  intro probes
  induction hn : probes.length using Nat.strong_induction_on generalizing probes with
  | _ n ih =>
  intro low high hhp hsort hN hra
  rcases hd : probes.drop (probes.length / 2) with _ | ⟨b, R⟩
  · have : probes = [] := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [fMaxima_nil]
    simp
  · rw [fMaxima_eq τ C t probes low high hd]
    have hsplit : probes = probes.take (probes.length / 2) ++ b :: R := by
      rw [← hd, List.take_append_drop]
    have hlenR := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hlenR
    have hsort' := hsplit ▸ hsort
    rw [List.pairwise_append] at hsort'
    obtain ⟨hsL, hsbR, hcross⟩ := hsort'
    have hbR : ∀ y ∈ R, b ≤ y := (List.pairwise_cons.1 hsbR).1
    have hsR : R.Pairwise (· ≤ ·) := (List.pairwise_cons.1 hsbR).2
    have hLb : ∀ x ∈ probes.take (probes.length / 2), x ≤ b :=
      fun x hx => hcross x hx b List.mem_cons_self
    have memL : ∀ x ∈ probes.take (probes.length / 2), x ∈ probes :=
      fun x hx => by rw [hsplit]; exact List.mem_append_left _ hx
    have memb : b ∈ probes := by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
    have memR : ∀ x ∈ R, x ∈ probes :=
      fun x hx => by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    obtain ⟨j₀, hj₀, hlj, hjh⟩ := hra b memb
    have hscan := fScan_ra C t b (l := List.range' low (high + 1 - low)) (List.pairwise_lt_range')
      (fun i hi => by have := List.mem_range'_1.1 hi; have := hjh; have := hlj; omega) hj₀
      (List.mem_range'_1.2 ⟨hlj, by omega⟩)
    simp only [hscan, Option.map_some, Option.getD_some]
    have hbN := hN b memb
    have hpos : 0 < probes.length := List.length_pos_iff.2 (fun h => by simp [h] at hd)
    have ihL := ih (probes.take (probes.length / 2)).length
      (by rw [List.length_take, ← hn]; omega) (probes.take (probes.length / 2))
      rfl low j₀ (by omega) hsL
      (fun x hx => hN x (memL x hx))
      (fun x hx => by
        obtain ⟨j, hj, h1, -⟩ := hra x (memL x hx)
        exact ⟨j, hj, h1, hmono x b j j₀ (hLb x hx) hbN hj hj₀⟩)
    have ihR := ih R.length (by rw [← hn]; omega) R rfl j₀ high hhp hsR
      (fun x hx => hN x (memR x hx))
      (fun x hx => by
        obtain ⟨j, hj, -, h2⟩ := hra x (memR x hx)
        exact ⟨j, hj, hmono b x j₀ j (hbR x hx) (hN x (memR x hx)) hj₀ hj, h2⟩)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ihL.1 x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨j₀, hj₀, rfl⟩
        · exact ihR.1 x hx
    · intro y hy
      rw [hsplit] at hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨x, hx, hxy⟩ := ihL.2 y hy
        exact ⟨x, List.mem_append_left _ hx, hxy⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨(y, _), List.mem_append_right _ List.mem_cons_self, rfl⟩
        · obtain ⟨x, hx, hxy⟩ := ihR.2 y hy
          exact ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hxy⟩

end Spec

/-! ### The count -/

private theorem cost_helper {c m X L : ℕ} (h : c + m ≤ X * m) (hm : m ≤ L) (hX : 1 ≤ X) :
    c + L ≤ X * L := by
  obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, L = m + d := ⟨L - m, by omega⟩
  nlinarith

/-- **Count of the maxima.** On `q ≥ 1` probes and `R = high + 1 − low ≥ 1` rows, at most
`(R + q − 1)(⌊log₂ q⌋ + 1)` window values (REPORT.md "Monotone maxima lemma"; stated
additively). No hypothesis on `C`. -/
theorem fMaxima_cost (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) :
    ∀ (probes : List ℕ) (low high : ℕ), low ≤ high → probes ≠ [] →
      (fMaxima τ C t probes low high).2 + (Nat.log 2 probes.length + 1) ≤
        (high + 1 - low + probes.length) * (Nat.log 2 probes.length + 1) := by
  intro probes
  induction hn : probes.length using Nat.strong_induction_on generalizing probes with
  | _ n ih =>
  intro low high hlh hne
  subst hn
  have hpos : 0 < probes.length := List.length_pos_iff.2 hne
  rcases hd : probes.drop (probes.length / 2) with _ | ⟨b, R⟩
  · have := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at this; omega
  · rw [fMaxima_eq τ C t probes low high hd]
    have hlenR := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hlenR
    obtain ⟨harg1, harg2⟩ := fScan_arg_mem C t b low high hlh
    set arg := ((fScan C t b (List.range' low (high + 1 - low))).1.map Prod.snd).getD low
    have hs := fScan_count C t b (List.range' low (high + 1 - low))
    rw [List.length_range'] at hs
    set s := (fScan C t b (List.range' low (high + 1 - low))).2
    simp only
    set cL := (fMaxima τ C t (probes.take (probes.length / 2)) low arg).2 with hcL
    set cR := (fMaxima τ C t R arg high).2 with hcR
    by_cases hq1 : probes.length = 1
    · have hL : probes.take (probes.length / 2) = [] := by rw [hq1]; rfl
      have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e1 : cL = 0 := by rw [hcL, hL, fMaxima_nil]
      have e2 : cR = 0 := by rw [hcR, hR, fMaxima_nil]
      rw [e1, e2, hq1]; simp; omega
    have hq2 : 2 ≤ probes.length := by omega
    set q := probes.length with hq
    set Lg := Nat.log 2 q
    have hLg : 0 < Lg := Nat.log_pos (by norm_num) hq2
    have hlogL : Nat.log 2 (q / 2) + 1 = Lg := by rw [Nat.log_div_base]; omega
    have hLne : probes.take (q / 2) ≠ [] := by
      intro h; have h' := congrArg List.length h
      rw [List.length_take, List.length_nil, min_eq_left (by omega)] at h'; omega
    have ihL := ih (probes.take (q / 2)).length (by rw [List.length_take]; omega)
      (probes.take (q / 2)) rfl low arg harg1 hLne
    rw [List.length_take, min_eq_left (by omega), hlogL] at ihL
    have hL' : cL + Lg ≤ (arg + 1 - low + q / 2) * Lg := ihL
    by_cases hR : R = []
    · have e2 : cR = 0 := by rw [hcR, hR, fMaxima_nil]
      rw [e2]
      have h1 : (arg + 1 - low + q / 2) * Lg ≤ (high + 1 - low + q) * Lg :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have ihR := ih R.length (by omega) R rfl arg high harg2 hR
      have hRlog : Nat.log 2 R.length + 1 ≤ Lg := by
        rw [← hlogL]; exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
      have hR' : cR + Lg ≤ (high + 1 - arg + R.length) * Lg :=
        cost_helper ihR hRlog (by omega)
      have hsum : (arg + 1 - low + q / 2) * Lg + (high + 1 - arg + R.length) * Lg =
          (high + 1 - low + q) * Lg := by
        rw [← add_mul]; congr 1; omega
      nlinarith

end RangeLIS
