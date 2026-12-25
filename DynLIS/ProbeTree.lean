import DynLIS.Window
import DynLIS.PTree

/-!
# The probe and the single-threshold segment tree

`SOLUTION.md` §6. P10 of PLAN.md, the instantiations of P11, P12 to `win`, P13e
(PROBE via the tree) and the P18 glue turning Cor 7.4's ranges into probes. The tree
itself (P13a–d, f) is in `PTree.lean`; the binary-search cost of a repair is P19.

The tree is abstract in `M`. Leaves carry `(u_t, G_t)`; each internal node carries a
threshold and a lazy additive tag that applies to its whole subtree. There is no empty
tree: a block with no present element (`m = 0`) has no tree, and PROBE then reduces to
its `φ(r', v)` term (P10 covers that case since `cands B = ∅`).
-/

namespace DynLIS

/-- Candidate set `U = {w − 1 : w a value of B}` (§6; the last piece's endpoint `V` is
deliberately omitted, Remark 6.2). -/
def cands (B : List ℤ) : Finset ℤ := B.toFinset.image (· - 1)

/-- `PROBE(l, r, v) = max_{u ∈ [l, min(r,v)]} (g(u) + M(u,v))`, `⊥` (`−∞`) if empty. -/
def probe (g : ℤ → ℤ) (B : List ℤ) (l r v : ℤ) : WithBot ℤ :=
  maxOn (Finset.Icc l (min r v)) (fun u => g u + winZ B u v)

/-- Profiles are nondecreasing (§2), so P10 applies to `g = g_{k-1}`. -/
theorem profile_monotone (l : List ℤ) : Monotone (fun u => (profile l u : ℤ)) := by
  intro u u' huu'
  show (profile l u : ℤ) ≤ profile l u'
  rw [Nat.cast_le]
  unfold profile
  apply lis_mono
  have : l.filter (· ≤ u) = (l.filter (· ≤ u')).filter (· ≤ u) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : x ≤ u
    · simp [h, h.trans huu']
    · simp [h]
  rw [this]
  exact List.filter_sublist

/-! ### P10: candidate reduction (Lemma 6.1) -/

/-- **P10** (Lemma 6.1). With `r' = min(r, v)`,
`PROBE(l,r,v) = max(max{φ(u_t,v) : u_t ∈ [l,r']}, φ(r',v))` for nondecreasing `g`.
**Extra hypothesis `l ≤ r'`:** without it the left side is `−∞` and the right side is
finite, so Lemma 6.1 as printed is false on empty ranges (finding LE2, PROGRESS.md);
both implementations return `−∞` before applying the lemma. -/
theorem probe_cands (g : ℤ → ℤ) (hg : Monotone g) (B : List ℤ) (l r v : ℤ)
    (hlr : l ≤ min r v) :
    probe g B l r v =
      max (maxOn ((cands B).filter (fun u => l ≤ u ∧ u ≤ min r v)) (fun u => g u + winZ B u v))
        ((g (min r v) + winZ B (min r v) v : ℤ) : WithBot ℤ) := by
  unfold probe
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    obtain ⟨hlu, hur⟩ := Finset.mem_Icc.1 hu
    by_cases hw : ((B.toFinset).filter (fun w => u < w ∧ w ≤ (min r v))).Nonempty
    · set w := ((B.toFinset).filter (fun w => u < w ∧ w ≤ (min r v))).min' hw
      have hwmem := Finset.min'_mem _ hw
      obtain ⟨hwB, huw, hwr⟩ := Finset.mem_filter.1 hwmem
      have hc : w - 1 ∈ (cands B).filter (fun u => l ≤ u ∧ u ≤ min r v) :=
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w, hwB, rfl⟩, by omega, by omega⟩
      have hsp : SamePiece B u (w - 1) := by
        intro x hx hx'
        obtain ⟨h1, h2⟩ := hx'
        rw [min_eq_left (by omega)] at h1
        rw [max_eq_right (by omega)] at h2
        have := Finset.min'_le ((B.toFinset).filter (fun w => u < w ∧ w ≤ (min r v))) x (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hx, h1, by omega⟩)
        omega
      have hwin : winZ B u v = winZ B (w - 1) v := by
        simp only [winZ, win_samePiece B u (w - 1) v v hsp (fun x _ h => by omega)]
      apply le_max_of_le_left
      refine le_trans ?_ (coe_le_maxOn hc)
      exact WithBot.coe_le_coe.2 (by beta_reduce; rw [hwin]; have := hg (show u ≤ w - 1 by omega); omega)
    · have hsp : SamePiece B u (min r v) := by
        intro x hx hx'
        obtain ⟨h1, h2⟩ := hx'
        rw [min_eq_left hur] at h1
        rw [max_eq_right hur] at h2
        exact hw ⟨x, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hx, h1, h2⟩⟩
      have hwin : winZ B u v = winZ B (min r v) v := by
        simp only [winZ, win_samePiece B u (min r v) v v hsp (fun x _ h => by omega)]
      apply le_max_of_le_right
      exact WithBot.coe_le_coe.2 (by beta_reduce; rw [hwin]; have := hg hur; omega)
  · apply max_le
    · apply Finset.sup_mono
      intro u hu
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_Icc.2 ⟨h1, h2⟩
    · exact coe_le_maxOn (h := fun u => g u + winZ B u v) (Finset.mem_Icc.2 ⟨hlr, le_rfl⟩)

/-- **P10′** (AGENT_REVIEW N2). Unconditional form, empty range included: the model can
use this without a case split. -/
theorem probe_eq_ite (g : ℤ → ℤ) (hg : Monotone g) (B : List ℤ) (l r v : ℤ) :
    probe g B l r v =
      if l ≤ min r v then
        max (maxOn ((cands B).filter (fun u => l ≤ u ∧ u ≤ min r v)) (fun u => g u + winZ B u v))
          ((g (min r v) + winZ B (min r v) v : ℤ) : WithBot ℤ)
      else ⊥ := by
  split_ifs with h
  · exact probe_cands g hg B l r v h
  · unfold probe maxOn
    rw [Finset.Icc_eq_empty (by omega), Finset.sup_empty]

/-! ### P11, P12 instantiated to the block window matrix -/

/-- **P11-win** (Lemma 6.3 for `M = M_k`). -/
theorem crossing_win (B : List ℤ) (f : ℤ → ℤ)
    (IA IB : Finset ℤ) (hA : IA.Nonempty) (hB : IB.Nonempty)
    (hAB : ∀ a ∈ IA, ∀ b ∈ IB, b ≤ a)
    (v v' : ℤ) (hv : ∀ u ∈ IA ∪ IB, u ≤ v) (hvv' : v ≤ v') :
    Emax f (winZ B) IA hA v - Emax f (winZ B) IB hB v ≤
      Emax f (winZ B) IA hA v' - Emax f (winZ B) IB hB v' := by
  exact crossing f (winZ B) (mongeTri_winZ B) IA IB hA hB hAB v v' hv hvv'

/-- **P12-win** (Lemma 6.4 for `M = M_k`): the least `v ≥ umax` with `E_A ≥ E_B` is
`umax` or a block value above it. -/
theorem threshold_mem_win (B : List ℤ) (f : ℤ → ℤ)
    (IA IB : Finset ℤ) (hA : IA.Nonempty) (hB : IB.Nonempty)
    (hAB : ∀ a ∈ IA, ∀ b ∈ IB, b ≤ a)
    (m : ℤ) (hm : m ∈ IA ∪ IB) (hmax : ∀ u ∈ IA ∪ IB, u ≤ m)
    (t : ℤ) (hmt : m ≤ t) (ht : Emax f (winZ B) IB hB t ≤ Emax f (winZ B) IA hA t)
    (hleast : ∀ v, m ≤ v → v < t → Emax f (winZ B) IA hA v < Emax f (winZ B) IB hB v) :
    t = m ∨ (t ∈ B ∧ m < t) := by
  rcases threshold_mem f (winZ B) B.toFinset (pieceConstV_winZ B) IA IB hA hB hAB m hm hmax
    t hmt ht hleast with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨List.mem_toFinset.1 h1, h2⟩


open PTree in
/-- **P13e** (P10 + P13b): PROBE computed with the tree. The tree's leaves are exactly
the candidates `cands B`, with `G_t = g(u_t)`. Same extra hypothesis `l ≤ r'` as P10. -/
theorem probe_via_tree (g : ℤ → ℤ) (hg : Monotone g) (B : List ℤ) (t : PTree)
    (hs : t.Sorted) (hv : Valid (winZ B) t)
    (hleaves : ∀ p ∈ t.leaves, p.2 = g p.1)
    (hcands : ∀ u, u ∈ cands B ↔ u ∈ t.leaves.map Prod.fst)
    (l r v : ℤ) (hlr : l ≤ min r v) :
    probe g B l r v =
      max (query (winZ B) t l (min r v) v) ((g (min r v) + winZ B (min r v) v : ℤ) : WithBot ℤ) := by
  rw [probe_cands g hg B l r v hlr,
    query_eq (winZ B) (mongeTri_winZ B) t hs hv l (min r v) v (min_le_right _ _)]
  congr 1
  have e1 : (t.leaves.filter (fun p => l ≤ p.1 ∧ p.1 ≤ min r v)).map
      (fun p => ((p.2 + winZ B p.1 v : ℤ) : WithBot ℤ)) =
      ((t.leaves.filter (fun p => l ≤ p.1 ∧ p.1 ≤ min r v)).map Prod.fst).map
        (fun u => ((g u + winZ B u v : ℤ) : WithBot ℤ)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [hleaves p (List.mem_filter.1 hp).1]
  rw [leafMax, e1, foldr_max_map_eq_sup]
  unfold maxOn
  congr 1
  ext u
  simp only [Finset.mem_filter, hcands, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨p, ⟨hp, h⟩, rfl⟩
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, h⟩

/-! ### Glue for P18: Cor 7.4's ranges are probes (AGENT_REVIEW.md §6, item 3) -/

/-- `predL`'s range `[lo, min(α−1, v)]` is `PROBE(lo, α−1, v)`. -/
theorem maxOn_lt_eq_probe (g : ℤ → ℤ) (B : List ℤ) (lo α v : ℤ) :
    maxOn ((Finset.Icc lo v).filter (· < α)) (fun u => g u + winZ B u v) =
      probe g B lo (α - 1) v := by
  unfold probe
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_Icc]
  simp
  omega

/-- `predR`'s range `[R+1, v] = [t, v]` is `PROBE(t, v, v)` when `lo ≤ t` (`β = t`). -/
theorem maxOn_ge_eq_probe (g : ℤ → ℤ) (B : List ℤ) (lo t v : ℤ) (ht : lo ≤ t) :
    maxOn ((Finset.Icc lo v).filter (fun u : ℤ => ((t : ℤ) : WithTop ℤ) ≤ (u : WithTop ℤ)))
      (fun u => g u + winZ B u v) = probe g B t v v := by
  unfold probe
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_Icc]
  simp
  omega

/-- The insertion-phase range `[L, R] ∩ [lo, v]` (`β = t`, `R = t − 1`) is
`PROBE(L, R, v)` when `lo ≤ L`. -/
theorem maxOn_Ico_eq_probe (g : ℤ → ℤ) (B : List ℤ) (lo α t v : ℤ) (hα : lo ≤ α) :
    maxOn ((Finset.Icc lo v).filter (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < ((t : ℤ) : WithTop ℤ)))
      (fun u => g u + winZ B u v) = probe g B α (t - 1) v := by
  unfold probe
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_Icc]
  simp
  omega

/-- Same with `R = V` (`β = ⊤`): `PROBE(L, v, v)`. -/
theorem maxOn_Ici_eq_probe (g : ℤ → ℤ) (B : List ℤ) (lo α v : ℤ) (hα : lo ≤ α) :
    maxOn ((Finset.Icc lo v).filter (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < ⊤))
      (fun u => g u + winZ B u v) = probe g B α v v := by
  unfold probe
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_Icc]
  simp
  omega

end DynLIS
