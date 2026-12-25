import RangeLIS.Kernel
import RangeLIS.KernelGrid

/-!
# Capping an uncapped kernel

The exact death formula uses the existing `kPhi`, including its `N+1` sentinel.
It is valid for every matrix: the first capped non-step is the first uncapped
non-step or the first saturated lower row. Monotonicity uses `KWin`.
This file proves identities, not the cost or correctness of an executable sweep.
-/

namespace RangeLIS

variable {N : ℕ} {H : ℕ → ℕ → ℕ}

/-- First saturation of the lower window `(s,b]`, or the grid sentinel. -/
def kSat (H : ℕ → ℕ → ℕ) (N τ s : ℕ) : ℕ :=
  Nat.find (⟨N + 1, Or.inl rfl⟩ :
    ∃ b, b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ τ ≤ H s b))

theorem kSat_spec (H : ℕ → ℕ → ℕ) (N τ s : ℕ) :
    kSat H N τ s = N + 1 ∨
      (s ≤ kSat H N τ s ∧ kSat H N τ s ≤ N ∧ τ ≤ H s (kSat H N τ s)) :=
  Nat.find_spec (⟨N + 1, Or.inl rfl⟩ :
    ∃ b, b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ τ ≤ H s b))

theorem kSat_le_of (H : ℕ → ℕ → ℕ) {N τ s b : ℕ}
    (h : b = N + 1 ∨ (s ≤ b ∧ b ≤ N ∧ τ ≤ H s b)) :
    kSat H N τ s ≤ b := Nat.find_min' _ h

theorem kSat_le_succ (H : ℕ → ℕ → ℕ) (N τ s : ℕ) :
    kSat H N τ s ≤ N + 1 := kSat_le_of H (Or.inl rfl)

theorem kSat_ge (H : ℕ → ℕ → ℕ) {N τ s : ℕ} (hs : s ≤ N + 1) :
    s ≤ kSat H N τ s := by
  rcases kSat_spec H N τ s with h | h <;> omega

/-- Equality of capped adjacent rows is a union of death and saturation predicates.
The inequality formulation matches the trusted definition of `kPhi` exactly. -/
theorem min_nonstep_iff (U L τ : ℕ) :
    min U τ ≤ min L τ ↔ U ≤ L ∨ τ ≤ L := by omega

/-- Exact capping identity, including zero cap and the `N+1` sentinel.
No matrix regularity is needed for this least-witness identity. -/
theorem kPhi_cap_eq_min (H : ℕ → ℕ → ℕ) (N τ s : ℕ) :
    kPhi (fun a b => min (H a b) τ) N s =
      min (kPhi H N s) (kSat H N τ s) := by
  apply le_antisymm
  · apply le_min
    · rcases kPhi_spec' H N s with h | ⟨h1, h2, h3⟩
      · exact kPhi_le_of _ (Or.inl h)
      · exact kPhi_le_of _ (Or.inr ⟨h1, h2, (min_nonstep_iff _ _ _).2 (Or.inl h3)⟩)
    · rcases kSat_spec H N τ s with h | ⟨h1, h2, h3⟩
      · exact kPhi_le_of _ (Or.inl h)
      · exact kPhi_le_of _ (Or.inr ⟨h1, h2, (min_nonstep_iff _ _ _).2 (Or.inr h3)⟩)
  · rcases kPhi_spec' (fun a b => min (H a b) τ) N s with h | ⟨h1, h2, h3⟩
    · rw [h]; exact (min_le_left _ _).trans (kPhi_le_succ H N s)
    · rcases (min_nonstep_iff _ _ _).1 h3 with h | h
      · exact (min_le_left _ _).trans (kPhi_le_of H (Or.inr ⟨h1, h2, h⟩))
      · exact (min_le_right _ _).trans (kSat_le_of H (Or.inr ⟨h1, h2, h⟩))

theorem kSat_zero (H : ℕ → ℕ → ℕ) {N s : ℕ} (hs : s ≤ N) :
    kSat H N 0 s = s := by
  exact le_antisymm (kSat_le_of H (Or.inr ⟨le_rfl, hs, Nat.zero_le _⟩))
    (kSat_ge H (by omega))

theorem kPhi_cap_zero (H : ℕ → ℕ → ℕ) {N s : ℕ} (hs : s ≤ N) :
    kPhi (fun a b => min (H a b) 0) N s = s := by
  rw [kPhi_cap_eq_min, kSat_zero H hs]
  exact min_eq_right (kPhi_ge H (by omega))

theorem kSat_eq_sentinel_iff (H : ℕ → ℕ → ℕ) (N τ s : ℕ) :
    kSat H N τ s = N + 1 ↔ ∀ b, s ≤ b → b ≤ N → H s b < τ := by
  constructor
  · intro h b hsb hb
    by_contra hn
    have := kSat_le_of H (Or.inr ⟨hsb, hb, Nat.le_of_not_lt hn⟩)
    omega
  · intro h
    rcases kSat_spec H N τ s with he | ⟨h1, h2, h3⟩
    · exact he
    · have := h _ h1 h2; omega

theorem kSat_pos (hH : KWin N H) {τ s : ℕ} (hτ : 0 < τ) (hs : s ≤ N) :
    s < kSat H N τ s := by
  have hg := kSat_ge H (τ := τ) (by omega : s ≤ N + 1)
  rcases kSat_spec H N τ s with h | ⟨_, _, h3⟩
  · omega
  · by_contra hn
    have he : kSat H N τ s = s := by omega
    rw [he, hH.diag s hs] at h3
    omega

/-- Saturation cannot move left as the lower window endpoint moves right. -/
theorem kSat_mono_succ (hH : KWin N H) (τ : ℕ) (s : ℕ) :
    kSat H N τ s ≤ kSat H N τ (s + 1) := by
  rcases kSat_spec H N τ (s + 1) with h | ⟨h1, h2, h3⟩
  · rw [h]; exact kSat_le_succ H N τ s
  · have hl := (hH.stepL s _ (by omega) h2).1
    exact kSat_le_of H (Or.inr ⟨by omega, h2, h3.trans hl⟩)

theorem kSat_mono (hH : KWin N H) (τ : ℕ) {s t : ℕ} (hst : s ≤ t) :
    kSat H N τ s ≤ kSat H N τ t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (kSat_mono_succ hH τ t)

/-- Saturation is also monotone in the requested cap. -/
theorem kSat_mono_cap (H : ℕ → ℕ → ℕ) (N s : ℕ) {τ υ : ℕ} (hτυ : τ ≤ υ) :
    kSat H N τ s ≤ kSat H N υ s := by
  rcases kSat_spec H N υ s with h | ⟨h1, h2, h3⟩
  · rw [h]; exact kSat_le_succ H N τ s
  · exact kSat_le_of H (Or.inr ⟨h1, h2, hτυ.trans h3⟩)

/-- The saturation predicate persists when the right endpoint increases. -/
theorem kSat_reached_iff (hH : KWin N H) {τ s b : ℕ} (hsb : s ≤ b) (hb : b ≤ N) :
    kSat H N τ s ≤ b ↔ τ ≤ H s b := by
  constructor
  · intro h
    rcases kSat_spec H N τ s with he | ⟨h1, h2, h3⟩
    · omega
    · have grow : ∀ c, kSat H N τ s ≤ c → c ≤ N → τ ≤ H s c := by
        intro c hc
        induction c, hc using Nat.le_induction with
        | base => exact fun _ => h3
        | succ c hc ih =>
          intro hcN
          exact (ih (by omega)).trans (hH.stepR s c (by omega) (by omega)).1
      exact grow b h hb
  · intro h; exact kSat_le_of H (Or.inr ⟨hsb, hb, h⟩)

/-- The uncapped matrix on the very same key grid as `gridC`. -/
def gridH (D : List Pt) (ks : List Key) (a b : ℕ) : ℕ :=
  winD D (kAt ks a) (kAt ks b)

/-- Specialization to the actual capped LIS windows. No abstract surrogate matrix. -/
theorem gridC_kPhi_cap_eq_min (D : List Pt) (ks : List Key) (τ s : ℕ) :
    kPhi (gridC τ D ks) ks.length s =
      min (kPhi (gridH D ks) ks.length s) (kSat (gridH D ks) ks.length τ s) :=
  kPhi_cap_eq_min (gridH D ks) ks.length τ s

theorem gridH_kwin {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    {ks : List Key} (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks) :
    KWin ks.length (gridH D ks) := by
  have eq : gridC D.length D ks = gridH D ks := by
    funext a b
    obtain ⟨L, hL, _, hlen⟩ := exists_lis ((D.filter (inWin (kAt ks a) (kAt ks b))).map Prod.snd)
    have bound := hL.length_le
    have filt := List.length_filter_le (inWin (kAt ks a) (kAt ks b)) D
    simp only [List.length_map] at bound
    change min (winD D _ _) D.length = winD D _ _
    apply min_eq_left
    change L.length = winD D _ _ at hlen
    omega
  rw [← eq]
  exact gridC_kwin _ hD hks hsub

end RangeLIS
