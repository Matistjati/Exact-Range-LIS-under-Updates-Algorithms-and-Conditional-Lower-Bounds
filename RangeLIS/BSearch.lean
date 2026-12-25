import RangeLIS.UpdateDefs

/-!
# Binary search: correctness and probe count

Definition `bsearch` in `RangeLIS/UpdateDefs.lean`.
-/

namespace RangeLIS

/-- An empty range returns `hi` with no probe. -/
theorem bsearch_empty (P : ℕ → Bool) {lo hi : ℕ} (h : hi ≤ lo) : bsearch P lo hi = (hi, 0) := by
  rw [bsearch]; simp [show ¬ lo < hi by omega]

/-- For a predicate monotone on `[lo, hi)`, `bsearch` returns the least `b ∈ [lo, hi)` with
`P b`, and `hi` if there is none. -/
theorem bsearch_spec (P : ℕ → Bool) {lo hi : ℕ} (hlh : lo ≤ hi)
    (hmono : ∀ x y, lo ≤ x → x ≤ y → y < hi → P x = true → P y = true) :
    lo ≤ (bsearch P lo hi).1 ∧ (bsearch P lo hi).1 ≤ hi ∧
    ((bsearch P lo hi).1 < hi → P (bsearch P lo hi).1 = true) ∧
    (∀ x, lo ≤ x → x < (bsearch P lo hi).1 → P x = false) := by
  rw [bsearch]
  split_ifs with h hP
  · obtain ⟨a, b, c, d⟩ := bsearch_spec P (lo := lo) (hi := (lo + hi) / 2) (by omega)
      (fun x y h1 h2 h3 h4 => hmono x y h1 h2 (by omega) h4)
    refine ⟨a, by omega, fun _ => ?_, d⟩
    by_cases hm : (bsearch P lo ((lo + hi) / 2)).1 < (lo + hi) / 2
    · exact c hm
    · have e : (bsearch P lo ((lo + hi) / 2)).1 = (lo + hi) / 2 := by omega
      rw [e]; exact hP
  · obtain ⟨a, b, c, d⟩ := bsearch_spec P (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega)
      (fun x y h1 h2 h3 h4 => hmono x y (by omega) h2 h3 h4)
    refine ⟨by omega, b, c, fun x hx hlt => ?_⟩
    by_cases hx' : x ≤ (lo + hi) / 2
    · by_contra hc
      have := hmono x ((lo + hi) / 2) hx hx' (by omega) (by simpa using hc)
      simp_all
    · exact d x (by omega) hlt
  · refine ⟨hlh, le_rfl, fun h' => absurd h' (lt_irrefl _), fun x h1 h2 => ?_⟩
    simp only at h2; omega
termination_by hi - lo

/-- At most `⌊log₂ (hi − lo)⌋ + 1` probes, for any predicate. -/
theorem bsearch_probes (P : ℕ → Bool) (lo hi : ℕ) :
    (bsearch P lo hi).2 ≤ Nat.log 2 (hi - lo) + 1 := by
  have half : ∀ m L : ℕ, 1 ≤ L → m ≤ L / 2 →
      (m = 0 ∨ Nat.log 2 m + 1 ≤ Nat.log 2 L) := by
    intro m L hL hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact Or.inl h0
    · right
      have h2 : 2 ≤ L := by omega
      have h1 : Nat.log 2 m ≤ Nat.log 2 (L / 2) := Nat.log_mono_right hm
      rw [Nat.log_div_base] at h1
      have : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using h2)
      omega
  rw [bsearch]
  split_ifs with h hP
  · have ih := bsearch_probes P lo ((lo + hi) / 2)
    simp only
    rcases half ((lo + hi) / 2 - lo) (hi - lo) (by omega) (by omega) with h0 | h0
    · rw [bsearch_empty P (by omega)]; simp
    · omega
  · have ih := bsearch_probes P ((lo + hi) / 2 + 1) hi
    simp only
    rcases half (hi - ((lo + hi) / 2 + 1)) (hi - lo) (by omega) (by omega) with h0 | h0
    · rw [bsearch_empty P (by omega)]; simp
    · omega
  · simp
termination_by hi - lo

end RangeLIS
