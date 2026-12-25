import RangeLIS.KTreeUnivKernel

/-!
# S4: the window oracle at arbitrary key thresholds, from the stored key-level points

Definitions in `RangeLIS/KTreeUnivDefs.lean`. F2 (`kernel_rows`) on keys: for any thresholds
`a ≤ b` (`⊥`, keys of the points, or keys that are in no universe at all),
`min(τ, LIS of the points with keys in (a, b]) = #{(s, d) stored : a < s ≤ b < d}`. This is
DESIGN §2.3's rounding of `a, b` to keys: the real structure answers windows with arbitrary
thresholds from its stored points. Proof: round `a`, `b` down to grid indices of the universe.
-/

namespace RangeLIS

section Win

variable {ks : List Key}

/-- The greatest grid index whose key is `≤ a` (index `0` is `⊥`). -/
private def ku_round (ks : List Key) (a : WithBot Key) : ℕ :=
  Nat.findGreatest (fun i => kAt ks i ≤ a) ks.length

private theorem ku_round_le (ks : List Key) (a : WithBot Key) : ku_round ks a ≤ ks.length :=
  Nat.findGreatest_le _

private theorem ku_round_iff (hks : ks.Pairwise (· < ·)) (a : WithBot Key) {j : ℕ}
    (hj : j ≤ ks.length) : kAt ks j ≤ a ↔ j ≤ ku_round ks a := by
  constructor
  · intro h; exact Nat.le_findGreatest hj h
  · intro h
    have h0 : kAt ks (ku_round ks a) ≤ a :=
      Nat.findGreatest_spec (P := fun i => kAt ks i ≤ a) (m := 0) (Nat.zero_le _) (by simp [kAt])
    exact ((kAt_le_iff hks hj (ku_round_le ks a)).2 h).trans h0

/-- **S4.** The window oracle on arbitrary key thresholds, from the stored present-key points. -/
theorem capWin_kPoints (τ : ℕ) {D : List Pt} (hks : ks.Pairwise (· < ·))
    (hD : ∀ p ∈ D, key p ∈ ks) (hDp : D.Pairwise (fun x y => x.1 < y.1)) {a b : WithBot Key}
    (hab : a ≤ b) :
    capWin τ D a b =
      ((kPoints τ D ks).filter (fun e => a < e.1 ∧ e.1 ≤ b ∧ belowTop b e.2 = true)).card := by
  set N := ks.length with hN
  set ia := ku_round ks a
  set ib := ku_round ks b
  have hia := ku_round_le ks a
  have hib := ku_round_le ks b
  have hra := fun {j : ℕ} (hj : j ≤ N) => ku_round_iff hks a hj
  have hrb := fun {j : ℕ} (hj : j ≤ N) => ku_round_iff hks b hj
  have hiab : ia ≤ ib := (hrb hia).1 (((hra hia).2 le_rfl).trans hab)
  -- the window `(a, b]` holds the same points as the grid window `(ia, ib]`
  have hwin : capWin τ D a b = gridC τ D ks ia ib := by
    have h : D.filter (inWin a b) = D.filter (inWin (kAt ks ia) (kAt ks ib)) := by
      apply List.filter_congr
      intro p hp
      obtain ⟨k, hk1, hkN, hk⟩ := exists_kAt (hD p hp)
      rw [Bool.eq_iff_iff, inWin_kAt_iff hks hia hib hkN hk, inWin_iff, hk, ← not_le, hra hkN,
        hrb hkN]
      omega
    simp only [gridC, capWin, winD, h]
  set C := gridC τ D ks with hC
  have hkw : KWin N C := gridC_kwin τ hDp hks hD
  rw [hwin, kernel_rows hkw hiab hib, kPoints, Finset.filter_image]
  rw [Finset.card_image_of_injOn]
  swap
  · intro i hi j hj he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Icc] at hi hj
    have := congrArg Prod.fst he
    simp only at this
    exact le_antisymm ((kAt_le_iff hks hi.1.1.2 hj.1.1.2).1 this.le)
      ((kAt_le_iff hks hj.1.1.2 hi.1.1.2).1 this.ge)
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hs1, hs2⟩, hφ⟩
    have hsN : s ≤ N := by omega
    obtain ⟨x, hx⟩ := ku_get (ks := ks) (show 1 ≤ s by omega) hsN
    have hP : kPres D ks s = true := by
      by_contra hP
      have habs := (ku_absent_iff (D := D) (show 1 ≤ s by omega) hx).1 (by simpa using hP)
      have := (kernel_absent τ D hks hD (show 1 ≤ s by omega) hsN habs).1
      rw [← hC, ← hN] at this
      omega
    refine ⟨⟨⟨by omega, hsN⟩, hP⟩, ?_, (hrb hsN).2 hs2, ?_⟩
    · rw [← not_le, hra hsN]; omega
    · rcases kPhi_spec' C N s with h | ⟨_, hbN, _⟩
      · rw [h, ku_kTop_top]; rfl
      · obtain ⟨y, hy⟩ := ku_get (ks := ks) (show 1 ≤ kPhi C N s by omega) hbN
        rw [ku_kTop hy]
        change decide (b < (y : WithBot Key)) = true
        rw [decide_eq_true_iff, ← ku_kAt (show 1 ≤ kPhi C N s by omega) hy, ← not_le, hrb hbN]
        omega
  · rintro ⟨⟨⟨hs1, hsN⟩, hP⟩, ha', hb', hbt⟩
    refine ⟨⟨?_, (hrb hsN).1 hb'⟩, ?_⟩
    · rw [← not_le, hra hsN] at ha'; omega
    · rcases kPhi_spec' C N s with h | ⟨_, hbN, _⟩
      · rw [h]; omega
      · obtain ⟨y, hy⟩ := ku_get (ks := ks) (show 1 ≤ kPhi C N s by omega) hbN
        rw [ku_kTop hy] at hbt
        change decide (b < (y : WithBot Key)) = true at hbt
        rw [decide_eq_true_iff, ← ku_kAt (show 1 ≤ kPhi C N s by omega) hy, ← not_le,
          hrb hbN] at hbt
        omega

end Win

end RangeLIS
