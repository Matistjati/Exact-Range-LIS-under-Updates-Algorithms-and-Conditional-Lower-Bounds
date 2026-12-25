import DynLIS.Spec
import Mathlib

/-!
# Basic facts about the brute-force `lis`

`lis l` is the length of a longest strictly increasing sublist: `le_lis` (every
increasing sublist is at most that long) and `exists_lis` (one attains it). Everything
else about `lis` in this library goes through these two lemmas.
-/

namespace DynLIS

theorem le_foldr_max_nat {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_nat_mem_or_zero (L : List ℕ) : L.foldr max 0 = 0 ∨ L.foldr max 0 ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases le_total a (L.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rw [max_eq_left h]
      exact Or.inr (Or.inl rfl)

/-- Every strictly increasing sublist is at most `lis` long. -/
theorem le_lis {l s : List ℤ} (hs : s.Sublist l) (hinc : s.Pairwise (· < ·)) :
    s.length ≤ lis l :=
  le_foldr_max_nat (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_sublists.2 hs, by simpa⟩, rfl⟩)

/-- Some strictly increasing sublist has length `lis`. -/
theorem exists_lis (l : List ℤ) :
    ∃ s : List ℤ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = lis l := by
  have h0 := foldr_max_nat_mem_or_zero
    ((l.sublists.filter (fun s : List ℤ => decide (s.Pairwise (· < ·)))).map List.length)
  rcases h0 with h | h
  · exact ⟨[], List.nil_sublist _, List.Pairwise.nil, by simp only [lis, h, List.length_nil]⟩
  · obtain ⟨s, hs, hlen⟩ := List.mem_map.1 h
    obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
    exact ⟨s, List.mem_sublists.1 hs1, by simpa using hs2, hlen⟩

/-- Characterisation: `lis l = n` iff some increasing sublist has length `n` and none is
longer. -/
theorem lis_eq_iff {l : List ℤ} {n : ℕ} :
    lis l = n ↔ (∃ s : List ℤ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = n) ∧
      ∀ s : List ℤ, s.Sublist l → s.Pairwise (· < ·) → s.length ≤ n := by
  constructor
  · rintro rfl
    exact ⟨exists_lis l, fun s hs hinc => le_lis hs hinc⟩
  · rintro ⟨⟨s, hs, hinc, rfl⟩, hle⟩
    obtain ⟨s', hs', hinc', hlen'⟩ := exists_lis l
    exact le_antisymm (hlen' ▸ hle s' hs' hinc') (le_lis hs hinc)

theorem lis_mono {l₁ l₂ : List ℤ} (h : l₁.Sublist l₂) : lis l₁ ≤ lis l₂ := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis l₁
  exact hlen ▸ le_lis (hs.trans h) hinc

theorem lis_nil : lis [] = 0 := rfl

theorem lis_le_length (l : List ℤ) : lis l ≤ l.length := by
  obtain ⟨s, hs, -, hlen⟩ := exists_lis l
  exact hlen ▸ hs.length_le

/-- A sublist all of whose elements satisfy `p` is a sublist of the filter. -/
theorem sublist_filter_of {s l : List ℤ} {p : ℤ → Bool} (hs : s.Sublist l)
    (hp : ∀ x ∈ s, p x = true) : s.Sublist (l.filter p) := by
  have := hs.filter p
  rwa [List.filter_eq_self.2 hp] at this

theorem le_foldr_max_int {L : List ℤ} {lo x : ℤ} (h : x ∈ L) : x ≤ L.foldr max lo := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem lo_le_foldr_max (L : List ℤ) (lo : ℤ) : lo ≤ L.foldr max lo := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact ih.trans (le_max_right _ _)

theorem foldr_max_le (L : List ℤ) (lo v : ℤ) (hlo : lo ≤ v) (h : ∀ x ∈ L, x ≤ v) :
    L.foldr max lo ≤ v := by
  induction L with
  | nil => exact hlo
  | cons a L ih =>
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem foldr_max_mem_or (L : List ℤ) (lo : ℤ) : L.foldr max lo = lo ∨ L.foldr max lo ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases le_total a (L.foldr max lo) with h | h
    · rw [max_eq_right h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rw [max_eq_left h]
      exact Or.inr (Or.inl rfl)

end DynLIS
