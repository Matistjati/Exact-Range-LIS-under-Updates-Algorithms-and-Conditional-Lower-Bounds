import RangeLIS.Basic
import Mathlib.Data.List.Sort

/-!
# Q6: transposition (`RESULT.md` §2)

Sort a node's points by key. The key-window LIS of the node equals the LIS of the
original positions over the contiguous index range of the sorted sequence that the window
selects. This is what lets a static range-LIS oracle answer value-window queries.
-/

namespace RangeLIS

/-- The node's points sorted by key. -/
def keySort (D : List Pt) : List Pt := D.insertionSort (fun p q => key p ≤ key q)

theorem key_lt_iff (p q : Pt) : key p < key q ↔ p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1) := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  constructor <;> rintro (h | ⟨h₁, h₂⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h₁, by simp only at h₂; omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨h₁, by simp only; omega⟩

theorem key_inj {p q : Pt} (h : key p = key q) : p = q := by
  unfold key at h
  have h' := congrArg ofLex h
  simp only [ofLex_toLex, Prod.mk.injEq] at h'
  exact Prod.ext (by omega) h'.1

/-- On an `R`-sorted list, filtering by a predicate closed downward along `R` keeps a prefix. -/
theorem filter_prefix {α : Type*} (R : α → α → Prop) (p : α → Bool)
    (hp : ∀ x y, R x y → p y = true → p x = true) :
    ∀ L : List α, L.Pairwise R → ∃ k, L.filter p = L.take k
  | [], _ => ⟨0, rfl⟩
  | x :: L, h => by
    rw [List.pairwise_cons] at h
    by_cases hx : p x = true
    · obtain ⟨k, hk⟩ := filter_prefix R p hp L h.2
      exact ⟨k + 1, by simp [hx, hk]⟩
    · refine ⟨0, ?_⟩
      have : L.filter p = [] :=
        List.filter_eq_nil_iff.2 fun y hy hpy => hx (hp x y (h.1 y hy) hpy)
      simp [hx, this]

/-- On a key-sorted list, a key window selects a contiguous index range. -/
theorem filter_inWin_contig (a b : WithBot Key) :
    ∀ L : List Pt, L.Pairwise (fun p q => key p ≤ key q) →
      ∃ i j, L.filter (inWin a b) = (L.drop i).take j
  | [], _ => ⟨0, 0, rfl⟩
  | x :: L, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : a < (key x : WithBot Key)
    · by_cases hb : (key x : WithBot Key) ≤ b
      · have hp : ∀ y z : Pt, key y ≤ key z → decide ((key z : WithBot Key) ≤ b) = true →
            decide ((key y : WithBot Key) ≤ b) = true := fun y z hyz hz => by
          simp only [decide_eq_true_eq] at hz ⊢
          exact le_trans (WithBot.coe_le_coe.2 hyz) hz
        obtain ⟨k, hk⟩ := filter_prefix _ _ hp L h.2
        have hL : L.filter (inWin a b) =
            L.filter (fun y => decide ((key y : WithBot Key) ≤ b)) :=
          List.filter_congr fun y hy => by
            have : a < (key y : WithBot Key) := lt_of_lt_of_le ha (WithBot.coe_le_coe.2 (h.1 y hy))
            simp [inWin, this]
        refine ⟨0, k + 1, ?_⟩
        rw [List.filter_cons_of_pos (by simp [inWin, ha, hb]), hL, hk]
        simp
      · refine ⟨0, 0, ?_⟩
        rw [List.take_zero, List.filter_eq_nil_iff]
        intro y hy
        have hlt : b < (key y : WithBot Key) := by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact lt_of_not_ge hb
          · exact lt_of_lt_of_le (lt_of_not_ge hb) (WithBot.coe_le_coe.2 (h.1 y hy))
        simp [inWin, not_le.2 hlt]
    · obtain ⟨i, j, hij⟩ := filter_inWin_contig a b L h.2
      exact ⟨i + 1, j, by rw [List.filter_cons_of_neg (by simp [inWin, ha]), hij]; rfl⟩

/-- `keySort` is sorted by key. -/
theorem keySort_sorted (D : List Pt) : (keySort D).Pairwise (fun p q => key p ≤ key q) := by
  have : Std.Total (fun p q : Pt => key p ≤ key q) := ⟨fun p q => le_total _ _⟩
  have : IsTrans Pt (fun p q => key p ≤ key q) := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ D

/-- **Q6b** A key window selects a contiguous index range of the key-sorted points. -/
theorem keySort_filter_contig (D : List Pt) (a b : WithBot Key) :
    ∃ i j, (keySort D).filter (inWin a b) = ((keySort D).drop i).take j :=
  filter_inWin_contig a b _ (keySort_sorted D)

/-- **Q6a** Window LIS = LIS of positions of the key-sorted points in the window. -/
theorem winD_eq_transpose (D : List Pt) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (a b : WithBot Key) :
    winD D a b = lis (((keySort D).filter (inWin a b)).map (fun p => (p.1 : ℤ))) := by
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  have : Std.Antisymm (fun p q : Pt => toLex p ≤ toLex q) :=
    ⟨fun _ _ h₁ h₂ => toLex_inj.1 (le_antisymm h₁ h₂)⟩
  set F := D.filter (inWin a b)
  set G := (keySort D).filter (inWin a b)
  have hF : F.Pairwise (fun x y => x.1 < y.1) := hD.filter _
  have hG : G.Pairwise (fun p q => key p ≤ key q) := (keySort_sorted D).filter _
  have hGF : G.Perm F := (List.perm_insertionSort _ D).filter _
  have nodup_of {c : List Pt} (h : c.Pairwise (fun x y => x.1 < y.1)) : c.Nodup :=
    h.imp fun h e => by subst e; exact lt_irrefl _ h
  unfold winD
  apply le_antisymm
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (F.map Prod.snd)
    obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
    have hcF := hF.sublist hc
    have hcv : c.Pairwise (fun p q => p.2 < q.2) := List.pairwise_map.1 hinc
    have hck : c.Pairwise (fun p q => key p ≤ key q) :=
      hcv.imp fun h => le_of_lt ((key_lt_iff _ _).2 (Or.inl h))
    have hcG : c.Sublist G := List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (nodup_of hcF) fun x hx => hGF.symm.subset (hc.subset hx)) hck hG
    have := le_lis (hcG.map (fun p => (p.1 : ℤ)))
      (List.pairwise_map.2 (hcF.imp fun h => by exact_mod_cast h))
    rw [← hlen]
    simpa using this
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (G.map (fun p => (p.1 : ℤ)))
    obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
    have hcp : c.Pairwise (fun x y => x.1 < y.1) :=
      (List.pairwise_map.1 hinc).imp fun h => by exact_mod_cast h
    have hcv : c.Pairwise (fun p q => p.2 < q.2) := by
      refine ((hG.sublist hc).and hcp).imp fun {p q} h => ?_
      have hne : key p ≠ key q := fun e => by
        have := key_inj e; subst this; exact lt_irrefl _ h.2
      rcases (key_lt_iff p q).1 (lt_of_le_of_ne h.1 hne) with h' | ⟨-, h'⟩
      · exact h'
      · exact absurd h.2 (not_lt.2 h'.le)
    have lex_of {c : List Pt} (h : c.Pairwise (fun x y => x.1 < y.1)) :
        c.Pairwise (fun p q => toLex p ≤ toLex q) :=
      h.imp fun h => le_of_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
    have hcF : c.Sublist F := List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (nodup_of hcp) fun x hx => hGF.subset (hc.subset hx))
      (lex_of hcp) (lex_of hF)
    have := le_lis (hcF.map Prod.snd) (List.pairwise_map.2 hcv)
    rw [← hlen]
    simpa using this

end RangeLIS
