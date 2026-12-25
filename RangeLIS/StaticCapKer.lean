import RangeLIS.StaticCap
import RangeLIS.TTreeRealDefs

/-!
# The whole TT node kernel (`KerOK`) from the static build

Added 2026-11-18 (agent "staticcap"), NEEDS REVIEW. A node of the transposed tree over the
present elements stores `(φ, λ)` with `KerOK τ n D φ μ` (`TTreeRealDefs.lean`). `scNode`
returns the deaths of the present rows; here the column part is read off them.

* `colLam out r` (statement-level reading, like `rowPhi`): a grid column `r` that is not a label
  of `out` (no element at position `r − 1`) is `r`; otherwise the label of an entry of `out`
  whose death is `r`, and `0` (unmatched) if there is none.
* `scNode_colLam`: for every `τ` (also `0`), `colLam (scNode τ n D).1 r = kLam (posC τ D) r`
  on `1..n`, from F2's matching (`kernel_match`).
* `scNode_kerOK` (**the node invariant of TT**): `KerOK τ n D (rowPhi out) (colLam out)`.

**Not counted.** `rowPhi` and `colLam` are readings of the output list (search by label or by
death), not costed procedures. Materialising the column view as a list ordered by column (one
sort of the finite deaths, `O(m log m)` comparisons) is not part of `scNode`'s count.
-/

namespace RangeLIS

open SC

/-- The column part read off a row output: `r` for a column without an element; else the
label of an entry whose death is `r`, `0` if none. -/
def colLam (out : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  if out.any (fun e => decide (e.1 = r)) then
    ((out.find? (fun e => decide (e.2 = r))).map Prod.fst).getD 0
  else r

namespace SC

theorem nodup_fst {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) :
    (D.map Prod.fst).Nodup :=
  (List.pairwise_map.2 hD).imp ne_of_lt

/-- A present row is a step of its own one-position window (for `τ ≥ 1`). -/
theorem posC_self {τ : ℕ} (hτ : 1 ≤ τ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    {q : Pt} (hq : q ∈ D) : posC τ D q.1 (q.1 + 1) = 1 := by
  have hf : D.filter (inPos q.1 (q.1 + 1)) = [q] := by
    rw [← filter_label_eq (nodup_fst hD) hq]
    exact List.filter_congr fun x _ => by simp only [inPos]; congr 1; apply propext; omega
  simp only [posC, hf, List.map_cons, List.map_nil, SD.lis_single]
  omega

/-- No element at position `r − 1`: the column adds nothing. -/
theorem posC_absent_col (τ : ℕ) (D : List Pt) {r : ℕ} (habs : ∀ p ∈ D, p.1 + 1 ≠ r) (a : ℕ) :
    posC τ D a (r - 1) = posC τ D a r := by
  unfold posC
  congr 3
  exact List.filter_congr fun x hx => by
    have := habs x hx
    simp only [inPos]; congr 1; apply propext; omega

end SC

theorem scNode_colLam (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    colLam (scNode τ n D).1 r = kLam (posC τ D) r := by
  rw [scNode_correct τ n hD hn]
  set out := D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1)))
  have hC : KWin n (posC τ D) := posC_kwin τ hD n
  unfold colLam
  by_cases hpres : out.any (fun e => decide (e.1 = r))
  · simp only [hpres, ↓reduceIte]
    obtain ⟨e, he, her⟩ := List.any_eq_true.1 hpres
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    simp only [decide_eq_true_eq] at her
    by_cases hτ : τ = 0
    · -- the zero matrix: every death is the row itself, every column has no step
      subst hτ
      have hz : ∀ a b, posC 0 D a b = 0 := fun a b => by simp [posC]
      have hlam : kLam (posC 0 D) r = r := by
        rcases kLam_spec' (posC 0 D) r with h | ⟨_, h⟩
        · exact h
        · rw [hz, hz] at h; omega
      have hphi : ∀ s, s ≤ n → kPhi (posC 0 D) n s = s := fun s hs =>
        kPhi_eq_of (Or.inr ⟨le_rfl, hs, by rw [hz, hz]⟩) (fun b h1 h2 _ => by omega)
      rw [hlam]
      cases hf : out.find? (fun e => decide (e.2 = r)) with
      | none =>
        rw [List.find?_eq_none] at hf
        exfalso
        apply hf _ he
        simp only [decide_eq_true_eq]
        rw [hphi _ (by have := hn q hq; omega)]; exact her
      | some x =>
        have h1 := List.find?_some hf
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
        simp only [decide_eq_true_eq] at h1
        rw [hphi _ (by have := hn p hp; omega)] at h1
        simp [h1]
    · have hτ1 : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 hτ
      -- a present row dies strictly after itself
      have hgt : ∀ p ∈ D, p.1 + 1 < kPhi (posC τ D) n (p.1 + 1) := by
        intro p hp
        have hpn := hn p hp
        refine (kPhi_lt_iff hC (by omega) le_rfl (by omega)).2 ?_
        rw [Nat.add_sub_cancel, posC_self hτ1 hD hp, hC.diag _ (by omega)]
        omega
      cases hf : out.find? (fun e => decide (e.2 = r)) with
      | some x =>
        have h1 := List.find?_some hf
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
        simp only [decide_eq_true_eq] at h1
        have := hgt p hp
        simp only [Option.map_some, Option.getD_some]
        exact ((kernel_match hC (by omega) (by omega) hrn).1 h1).symm
      | none =>
        rw [List.find?_eq_none] at hf
        simp only [Option.map_none, Option.getD_none]
        -- column `r` has a step at `r − 1`, so `λ(r) < r`
        have hstep : posC τ D (r - 1) (r - 1) < posC τ D (r - 1) r := by
          rw [hC.diag _ (by omega), ← her, Nat.add_sub_cancel, posC_self hτ1 hD hq]; omega
        have hlt : kLam (posC τ D) r < r :=
          lt_of_le_of_lt (kLam_le_of _ (Or.inr ⟨by omega, hstep⟩)) (by omega)
        by_contra hne
        set s := kLam (posC τ D) r
        have hs1 : 1 ≤ s := by omega
        have hm := (kernel_match hC hs1 hlt hrn).2 rfl
        by_cases hsp : ∃ p ∈ D, p.1 + 1 = s
        · obtain ⟨p, hp, hps⟩ := hsp
          apply hf _ (List.mem_map_of_mem hp)
          simp only [decide_eq_true_eq]
          rw [hps]; exact hm
        · push Not at hsp
          have := kPhi_absent τ D (n := n) hs1 (by omega) hsp
          omega
  · simp only [hpres, Bool.false_eq_true, ↓reduceIte]
    have habs : ∀ p ∈ D, p.1 + 1 ≠ r := fun p hp he => hpres (List.any_eq_true.2
      ⟨_, List.mem_map_of_mem hp, by simp [he]⟩)
    symm
    rcases kLam_spec' (posC τ D) r with h | ⟨_, h⟩
    · exact h
    · rw [posC_absent_col τ D habs] at h; omega

/-- **The TT node invariant.** The static build's output, read as `(rowPhi, colLam)`, is the
true τ-capped position kernel of the node's elements on the grid `1..n`. -/
theorem scNode_kerOK (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) :
    KerOK τ n D (rowPhi (scNode τ n D).1) (colLam (scNode τ n D).1) :=
  fun _ h1 h2 => ⟨scNode_rowPhi τ n hD hn h1 h2, scNode_colLam τ n hD hn h1 h2⟩

end RangeLIS
