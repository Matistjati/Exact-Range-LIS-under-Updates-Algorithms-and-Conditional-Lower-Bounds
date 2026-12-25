import DynLIS.AlgorithmC
import DynLIS.OrdSearch
import DynLIS.PBSTCost

/-!
# Costs of the counted searches, wave and tails-tree changes (P19, C4 part 1)

PLAN.md §9. Structural bounds: `searchC` costs two descents plus one predicate evaluation;
the wave costs at most `fuel` searches; one tails-tree change costs two logarithmic
operations.
-/

namespace DynLIS

open _root_.Ordnode

theorem searchC_cost (n : ℤ) (p q : ℤ → Bool × ℕ) (lo vtop : ℤ) (wk : Ordnode ℤ) (C : ℕ)
    (hp : ∀ v, (p v).2 ≤ C) (hq : ∀ v, (q v).2 ≤ C) :
    (searchC n p q lo vtop wk).2 ≤ 2 * ((hgt wk + 1) * (C + 1)) + C := by
  have ha := firstC_cost (fun key => p (key / n)) (lo * n) C wk (fun x _ => hp _)
  have hc := lastC_cost (fun key => q (key / n - 1)) ((lo + 1) * n) C wk (fun x _ => hq _)
  have he := hq vtop
  unfold searchC
  dsimp only
  split
  · omega
  · split_ifs
    · omega
    · split
      · omega
      · omega

theorem waveFromC_cost (cM : ℕ) (s : State) (tt : List (Ordnode ℤ))
    (trees : List (Option PTree)) (wk : Ordnode ℤ) (lo vtop : ℤ) (del : Bool) (C : ℕ)
    (hC : ∀ k α β v, 1 ≤ k → (predLC cM s tt trees lo del k α β v).2 ≤ C ∧
      (predRC cM s tt trees lo del k α β v).2 ≤ C) :
    ∀ fuel k α β, 1 ≤ k → (waveFromC cM s tt trees wk lo vtop del fuel k α β).2 ≤
      fuel * (2 * ((hgt wk + 1) * (C + 1)) + C + 1) + 1 := by
  intro fuel
  induction fuel with
  | zero => intro k α β _; simp [waveFromC]
  | succ fuel ih =>
    intro k α β hk
    have hs := searchC_cost (s.arr.length : ℤ) (predLC cM s tt trees lo del k α β)
      (predRC cM s tt trees lo del k α β) lo vtop wk C (fun v => (hC k α β v hk).1)
      (fun v => (hC k α β v hk).2)
    simp only [waveFromC]
    split_ifs
    · nlinarith
    · split
      · nlinarith
      · rename_i L β' _
        have := ih (k + 1) L β' (by omega)
        simp only
        nlinarith

/-- A valid tree has height at most `3 log₂ (size + 1) + 8`; restated for erasures. -/
theorem hgt_erase_le {t : Ordnode ℤ} (h : Valid t) (x : ℤ) :
    hgt (Ordnode.erase x t) ≤ 3 * Nat.log 2 (size t + 1) + 8 := by
  have hv := erase.valid x h
  have h1 := hgt_le_log hv
  have h2 : size (Ordnode.erase x t) ≤ size t := by
    rw [size_eq_card hv, size_eq_card h, tset_erase h]
    exact Finset.card_erase_le
  exact h1.trans (by have := Nat.log_mono_right (b := 2) (show size (Ordnode.erase x t) + 1 ≤
    size t + 1 by omega); omega)

theorem changeTreeC_cost (del : Bool) (α : ℤ) (β : WithTop ℤ) {t : Ordnode ℤ} (h : Valid t) :
    (changeTreeC del α β t).2 ≤ 2 * (3 * Nat.log 2 (size t + 1) + 9) := by
  have ht := hgt_le_log h
  induction β using WithTop.recTopCoe with
  | top =>
    cases del
    · have := insertC_cost α t
      simp only [changeTreeC, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := eraseC_cost α t
      simp only [changeTreeC, ↓reduceIte]
      omega
  | coe u =>
    cases del
    · have h1 := eraseC_cost u t
      have h2 := insertC_cost α (eraseC u t).1
      rw [eraseC_fst] at h2
      have h3 := hgt_erase_le h u
      simp only [changeTreeC, Bool.false_eq_true, ↓reduceIte]
      rw [eraseC_fst] at *
      omega
    · have h1 := eraseC_cost α t
      have h2 := insertC_cost u (eraseC α t).1
      rw [eraseC_fst] at h2
      have h3 := hgt_erase_le h α
      simp only [changeTreeC, ↓reduceIte]
      rw [eraseC_fst] at *
      omega

end DynLIS
