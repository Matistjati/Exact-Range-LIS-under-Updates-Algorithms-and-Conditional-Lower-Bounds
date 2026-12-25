import RangeLIS.CappedFromStatic

/-!
# Executable saturation scan

`capSeek` calls the supplied window function once at each tested right endpoint.
Its second result counts exactly those calls. Fuel represents the remaining
finite endpoints; endpoint `N+1` is never queried. These counts do not charge
the implementation cost of the supplied function, nor compute the uncapped kernel.
-/

namespace RangeLIS

variable {N : ℕ} {H : ℕ → ℕ → ℕ}

/-- Seek a saturated endpoint starting at `b`, examining at most `fuel` endpoints. -/
def capSeek (H : ℕ → ℕ → ℕ) (τ s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, b => (b, 0)
  | fuel + 1, b =>
    if τ ≤ H s b then (b, 1)
    else
      let q := capSeek H τ s fuel (b + 1)
      (q.1, q.2 + 1)

/-- The pointer only moves forward, by at most the supplied fuel. -/
theorem capSeek_bounds (H : ℕ → ℕ → ℕ) (τ s fuel b : ℕ) :
    b ≤ (capSeek H τ s fuel b).1 ∧ (capSeek H τ s fuel b).1 ≤ b + fuel := by
  induction fuel generalizing b with
  | zero => simp [capSeek]
  | succ fuel ih =>
    simp only [capSeek]
    split_ifs
    · simp
    · have := ih (b + 1); dsimp; omega

/-- At most one terminating successful test in addition to the pointer increments. -/
theorem capSeek_calls (H : ℕ → ℕ → ℕ) (τ s fuel b : ℕ) :
    (capSeek H τ s fuel b).2 + b ≤ (capSeek H τ s fuel b).1 + 1 := by
  induction fuel generalizing b with
  | zero => simp [capSeek]
  | succ fuel ih =>
    simp only [capSeek]
    split_ifs
    · dsimp; omega
    · have := ih (b + 1); dsimp; omega

/-- The supplied pointer may skip endpoints only when known to precede saturation. -/
theorem capSeek_correct (hH : KWin N H) {τ s fuel b : ℕ}
    (hfuel : b + fuel = N + 1) (hsb : s ≤ b) (hb : b ≤ kSat H N τ s) :
    (capSeek H τ s fuel b).1 = kSat H N τ s := by
  induction fuel generalizing b with
  | zero =>
    have := kSat_le_succ H N τ s
    simp only [capSeek]; omega
  | succ fuel ih =>
    have hbN : b ≤ N := by omega
    simp only [capSeek]
    split_ifs with h
    · have := kSat_le_of H (Or.inr ⟨hsb, hbN, h⟩)
      dsimp; omega
    · apply ih (by omega) (by omega)
      have : ¬ kSat H N τ s ≤ b := fun he => h ((kSat_reached_iff hH hsb hbN).1 he)
      omega

/-- Sweep consecutive rows, carrying the previous endpoint forward.
The result is (saturation thresholds, final pointer, number of oracle calls).
The caller requests rows `s .. s+rows-1`; `N+1` is the finite sentinel. -/
def capSweep (H : ℕ → ℕ → ℕ) (N τ : ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ × ℕ
  | 0, _, b => ([], b, 0)
  | rows + 1, s, b =>
    let start := max b s
    let q := capSeek H τ s (N + 1 - start) start
    let rest := capSweep H N τ rows (s + 1) q.1
    (q.1 :: rest.1, rest.2.1, q.2 + rest.2.2)

/-- The carried pointer stays within the grid and the call count telescopes. -/
theorem capSweep_cost (H : ℕ → ℕ → ℕ) (N τ rows s b : ℕ)
    (hs : s + rows ≤ N + 1) (hb : b ≤ N + 1) :
    (capSweep H N τ rows s b).2.1 ≤ N + 1 ∧
    (capSweep H N τ rows s b).2.2 + b ≤
      (capSweep H N τ rows s b).2.1 + rows := by
  induction rows generalizing s b with
  | zero => simp [capSweep, hb]
  | succ rows ih =>
    have hstart : max b s ≤ N + 1 := by omega
    have hq := capSeek_bounds H τ s (N + 1 - max b s) (max b s)
    have hc := capSeek_calls H τ s (N + 1 - max b s) (max b s)
    have hqN : (capSeek H τ s (N + 1 - max b s) (max b s)).1 ≤ N + 1 := by omega
    have hr := ih (s + 1) (capSeek H τ s (N + 1 - max b s) (max b s)).1 (by omega) hqN
    simp only [capSweep]
    constructor
    · exact hr.1
    · have hm : b ≤ max b s := le_max_left _ _
      omega

/-- Every output is the actual saturation threshold, not a supplied target list. -/
theorem capSweep_correct (hH : KWin N H) (τ rows s b : ℕ)
    (hs : s + rows ≤ N + 1) (hb : b ≤ kSat H N τ s) :
    (capSweep H N τ rows s b).1 = (List.range' s rows).map (kSat H N τ) := by
  induction rows generalizing s b with
  | zero => simp [capSweep]
  | succ rows ih =>
    have hsN : s ≤ N := by omega
    have hsat := kSat_ge H (τ := τ) (by omega : s ≤ N + 1)
    have hstart : max b s ≤ kSat H N τ s := max_le hb hsat
    have hstartN : max b s ≤ N + 1 := hstart.trans (kSat_le_succ H N τ s)
    have hq := capSeek_correct hH (τ := τ) (fuel := N + 1 - max b s)
      (by omega) (le_max_right b s) hstart
    have hr := ih (s + 1) (kSat H N τ s) (by omega) (kSat_mono_succ hH τ s)
    simp only [capSweep, hq, List.range'_succ, List.map_cons]
    exact congrArg (List.cons (kSat H N τ s)) hr

/-- All grid rows: at most `2N` oracle calls, independently of the cap. -/
theorem capSweep_all_cost (H : ℕ → ℕ → ℕ) (N τ : ℕ) :
    (capSweep H N τ N 1 1).2.2 ≤ 2 * N := by
  have h := capSweep_cost H N τ N 1 1 (by omega) (by omega)
  omega

/-- Extract capped deaths once the uncapped death function is available.
The zero-cap branch makes no oracle calls. Computing `phi` is not charged here. -/
def capExtract (H : ℕ → ℕ → ℕ) (phi : ℕ → ℕ) (N τ : ℕ) : List ℕ × ℕ :=
  if τ = 0 then (List.range' 1 N, 0)
  else
    let q := capSweep H N τ N 1 1
    (((List.range' 1 N).zip q.1).map (fun p => min (phi p.1) p.2), q.2.2)

theorem capExtract_cost (H : ℕ → ℕ → ℕ) (phi : ℕ → ℕ) (N τ : ℕ) :
    (capExtract H phi N τ).2 ≤ 2 * N := by
  unfold capExtract
  split_ifs
  · simp
  · exact capSweep_all_cost H N τ

/-- Exact capped deaths on all rows, with the uncapped death function supplied.
This does not prove that a particular static-oracle implementation supplies it. -/
theorem capExtract_correct (hH : KWin N H) (τ : ℕ) :
    (capExtract H (kPhi H N) N τ).1 =
      (List.range' 1 N).map (kPhi (fun a b => min (H a b) τ) N) := by
  by_cases hτ : τ = 0
  · subst τ
    simp only [capExtract, ↓reduceIte]
    symm
    calc
      _ = (List.range' 1 N).map id := ?_
      _ = _ := List.map_id _
    apply List.map_congr_left
    intro s hs
    have hsN : s ≤ N := by
      have := List.mem_range'.mp hs
      omega
    exact kPhi_cap_zero H hsN
  · have hq := capSweep_correct hH τ N 1 1 (by omega)
      (kSat_ge H (by omega : 1 ≤ N + 1))
    have hz : (List.range' 1 N).zip ((List.range' 1 N).map (kSat H N τ)) =
        (List.range' 1 N).map (fun s => (s, kSat H N τ s)) := by
      simpa using (List.zip_map' (f := id) (g := kSat H N τ) (l := List.range' 1 N))
    simp only [capExtract, hτ, ↓reduceIte, hq, hz, List.map_map]
    apply List.map_congr_left
    intro s _
    exact (kPhi_cap_eq_min H N τ s).symm

/-- Extraction applied to the actual LIS window specification on a sorted key grid. -/
theorem gridC_capExtract_correct {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    {ks : List Key} (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks) (τ : ℕ) :
    (capExtract (gridH D ks) (kPhi (gridH D ks) ks.length) ks.length τ).1 =
      (List.range' 1 ks.length).map (kPhi (gridC τ D ks) ks.length) :=
  capExtract_correct (gridH_kwin hD hks hsub) τ

end RangeLIS
