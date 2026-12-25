import DynLIS.AlgorithmC
import DynLIS.OrdSearch
import DynLIS.CorrectnessPC
import DynLIS.PTreeCost

/-!
# The counted wave computes the tree model's wave (P19, C3 part 1)

PLAN.md §9. `searchC` (two descents of the key tree) computes `search`; the counted
predicates compute `predLT`/`predRT`; hence `waveFromC`/`waveC` compute `waveFromT`/`waveT`.

**The statements below are the interface fixed by PLAN.md §9; do not change them.**
Add helper lemmas freely.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Helpers -/

/-- The minimum of a monotone image is the image of the minimum. -/
theorem min_image_mono {f : ℤ → ℤ} (hf : Monotone f) (T : Finset ℤ) :
    (T.image f).min = WithTop.map f T.min := by
  rcases T.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [← Finset.coe_min' h, ← Finset.coe_min' (h.image f), Finset.min'_image hf]
    rfl

/-- The maximum of a monotone image is the image of the maximum. -/
theorem max_image_mono {f : ℤ → ℤ} (hf : Monotone f) (T : Finset ℤ) :
    (T.image f).max = WithBot.map f T.max := by
  rcases T.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [← Finset.coe_max' h, ← Finset.coe_max' (h.image f), Finset.max'_image hf]
    rfl

theorem ediv_mono {n : ℤ} (hn : 0 < n) : Monotone (fun x : ℤ => x / n) :=
  fun _ _ h => Int.ediv_le_ediv hn h

/-- The key tree holds `W`: valid, and its keys decode (`⌊key / n⌋`) to exactly `W`. -/
def WKRel (n : ℤ) (wk : Ordnode ℤ) (W : Finset ℤ) : Prop :=
  0 < n ∧ Valid wk ∧ (tset wk).image (· / n) = W

/-- The tails trees hold the stored tails sets (as `TTRel`, without the length clause). -/
def TTOK (tt : List (Ordnode ℤ)) (tails : List (Finset ℤ)) : Prop :=
  ∀ k, Valid (tt.getD k Ordnode.nil) ∧ tset (tt.getD k Ordnode.nil) = tails.getD k ∅

theorem searchC_fst (n : ℤ) (p q : ℤ → Bool × ℕ) (P Q : ℤ → Prop) [DecidablePred P]
    [DecidablePred Q] (lo vtop : ℤ) (wk : Ordnode ℤ) (W : Finset ℤ) (hW : WKRel n wk W)
    (hlo : lo ≤ vtop)
    (hp : ∀ v, lo ≤ v → ((p v).1 = true ↔ P v)) (hq : ∀ v, lo ≤ v → ((q v).1 = true ↔ Q v))
    (hP : ∀ v v', lo ≤ v → v ≤ v' → P v → P v')
    (hQ : ∀ v v', lo ≤ v → v ≤ v' → Q v' → Q v) :
    (searchC n p q lo vtop wk).1 = search P Q lo vtop W := by
  obtain ⟨hn, hv, hW⟩ := hW
  have hdiv : ∀ c x : ℤ, c * n ≤ x ↔ c ≤ x / n := fun c x => (Int.le_ediv_iff_mul_le hn).symm
  have hA : (firstC (fun key => p (key / n)) (lo * n) wk).1 =
      ((tset wk).filter (fun x => lo ≤ x / n ∧ P (x / n))).min := by
    rw [firstC_fst _ _ hv (fun x _ y _ hx hxy h =>
      (hp _ (((hdiv lo x).1 hx).trans (Int.ediv_le_ediv hn hxy))).2
        (hP _ _ ((hdiv lo x).1 hx) (Int.ediv_le_ediv hn hxy) ((hp _ ((hdiv lo x).1 hx)).1 h)))]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [hdiv]
    exact ⟨fun h => ⟨h.1, (hp _ h.1).1 h.2⟩, fun h => ⟨h.1, (hp _ h.1).2 h.2⟩⟩
  have hB : (W.filter (fun v => lo ≤ v ∧ P v)).min =
      WithTop.map (· / n) ((tset wk).filter (fun x => lo ≤ x / n ∧ P (x / n))).min := by
    rw [← hW, Finset.filter_image, min_image_mono (ediv_mono hn)]
  have hC : (lastC (fun key => q (key / n - 1)) ((lo + 1) * n) wk).1 =
      ((tset wk).filter (fun x => lo ≤ x / n - 1 ∧ Q (x / n - 1))).max := by
    have h1 : ∀ x, (lo + 1) * n ≤ x ↔ lo ≤ x / n - 1 := fun x => by rw [hdiv]; omega
    rw [lastC_fst _ _ hv (fun x _ y _ hx hxy h => by
      have hx' := (h1 x).1 hx
      have hxy' : x / n - 1 ≤ y / n - 1 := by have := Int.ediv_le_ediv hn hxy; omega
      exact (hq _ hx').2 (hQ _ _ hx' hxy' ((hq _ (hx'.trans hxy')).1 h)))]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [h1]
    exact ⟨fun h => ⟨h.1, (hq _ h.1).1 h.2⟩, fun h => ⟨h.1, (hq _ h.1).2 h.2⟩⟩
  have hD : (W.filter (fun w => lo ≤ w - 1 ∧ Q (w - 1))).max =
      WithBot.map (· / n) ((tset wk).filter (fun x => lo ≤ x / n - 1 ∧ Q (x / n - 1))).max := by
    rw [← hW, Finset.filter_image, max_image_mono (ediv_mono hn)]
  have hE : (q vtop).1 = decide (Q vtop) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hq vtop hlo
  unfold searchC search
  simp only
  rw [hA, hB, hC, hD, hE]
  generalize ((tset wk).filter (fun x => lo ≤ x / n ∧ P (x / n))).min = m
  generalize ((tset wk).filter (fun x => lo ≤ x / n - 1 ∧ Q (x / n - 1))).max = m'
  induction m using WithTop.recTopCoe with
  | top => rfl
  | coe L =>
    by_cases hQv : Q vtop
    · simp [hQv]
    · induction m' using WithBot.recBotCoe with
      | bot => simp [hQv]
      | coe R => simp [hQv]

theorem loC_fst (s : State) (wk : Ordnode ℤ) (hW : WKRel (s.arr.length : ℤ) wk s.W) :
    (loC (s.arr.length : ℤ) wk).1 = loOf s := by
  obtain ⟨hn, hv, hW⟩ := hW
  have hm := minC_fst hv
  unfold loC loOf
  rcases (tset wk).eq_empty_or_nonempty with he | hne
  · have h1 : (minC wk).1 = ⊤ := by rw [hm, he]; rfl
    have h2 : ¬ s.W.Nonempty := by rw [← hW, he]; simp
    simp only [h1, h2, dite_false]
  · have h2 : s.W.Nonempty := by rw [← hW]; exact hne.image _
    have h1 : (minC wk).1 = ((tset wk).min' hne : WithTop ℤ) := by rw [hm, Finset.coe_min']
    have h3 : s.W.min' h2 = (tset wk).min' hne / (s.arr.length : ℤ) := by
      simp only [← hW]
      exact Finset.min'_image (ediv_mono hn) _ _
    simp only [h1, h2, dite_true, h3]

theorem vtopC_fst (s : State) (wk : Ordnode ℤ) (hW : WKRel (s.arr.length : ℤ) wk s.W) :
    (vtopC (s.arr.length : ℤ) wk).1 = vtopOf s := by
  obtain ⟨hn, hv, hW⟩ := hW
  have hm := maxC_fst hv
  unfold vtopC vtopOf
  rcases (tset wk).eq_empty_or_nonempty with he | hne
  · have h1 : (maxC wk).1 = ⊥ := by rw [hm, he]; rfl
    have h2 : ¬ s.W.Nonempty := by rw [← hW, he]; simp
    simp only [h1, h2, dite_false]
  · have h2 : s.W.Nonempty := by rw [← hW]; exact hne.image _
    have h1 : (maxC wk).1 = ((tset wk).max' hne : WithBot ℤ) := by rw [hm, Finset.coe_max']
    have h3 : s.W.max' h2 = (tset wk).max' hne / (s.arr.length : ℤ) := by
      simp only [← hW]
      exact Finset.max'_image (ediv_mono hn) _ _
    simp only [h1, h2, dite_true, h3]

theorem probeC_fst (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (htt : TTOK tt s.tails) (k : ℕ) (l r v : ℤ) :
    (probeC cM s tt trees k l r v).1 = probeT s trees k l r v := by
  have hr : ∀ u, ((rankC u (tt.getD (k - 1) Ordnode.nil)).1 : ℤ) = (stored s (k - 1) u : ℤ) := by
    intro u
    obtain ⟨hv, he⟩ := htt (k - 1)
    rw [rankC_fst hv, he]; rfl
  unfold probeC probeT
  split_ifs with h
  · simp only [hr]
    congr 1
    rcases trees.getD k none with _ | t
    · rfl
    · exact PTree.queryC_fst _ _ t _ _ _
  · rfl

theorem predLC_fst (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (htt : TTOK tt s.tails) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    ((predLC cM s tt trees (loOf s) del k α β v).1 = true ↔ predLT s trees del k α β v) := by
  have hr : ∀ u, ((rankC u (tt.getD k Ordnode.nil)).1 : ℤ) = (stored s k u : ℤ) := by
    intro u
    obtain ⟨hv, he⟩ := htt k
    rw [rankC_fst hv, he]; rfl
  unfold predLC predLT ghatC ghatT
  cases del <;> simp only [probeC_fst cM s tt trees htt, hr] <;> simp

theorem predRC_fst (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (htt : TTOK tt s.tails) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    ((predRC cM s tt trees (loOf s) del k α β v).1 = true ↔ predRT s trees del k α β v) := by
  have hr : ∀ u, ((rankC u (tt.getD k Ordnode.nil)).1 : ℤ) = (stored s k u : ℤ) := by
    intro u
    obtain ⟨hv, he⟩ := htt k
    rw [rankC_fst hv, he]; rfl
  unfold predRC predRT ghatC ghatT
  induction β using WithTop.recTopCoe <;> cases del <;>
    simp only [probeC_fst cM s tt trees htt, hr] <;> simp

/-- Same hypotheses as `waveFromT_eq`, plus the tails trees and the key tree. -/
theorem waveFromC_fst (cM : ℕ) (s : State) (tt : List (Ordnode ℤ))
    (trees : List (Option PTree)) (wk : Ordnode ℤ) (del : Bool)
    (htt : TTOK tt s.tails) (hW : WKRel (s.arr.length : ℤ) wk s.W) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ),
      (∀ j, k ≤ j → j ≤ numBlocks s → TreeOK s j (trees.getD j none) ∧ CompOK s j) →
      (waveFromC cM s tt trees wk (loOf s) (vtopOf s) del fuel k α β).1 =
        waveFromT s trees del fuel k α β := by
  intro fuel
  induction fuel with
  | zero => intro k α β _; rfl
  | succ fuel ih =>
    intro k α β h
    simp only [waveFromC, waveFromT]
    split_ifs with hK
    · rfl
    · obtain ⟨hT, hC⟩ := h k le_rfl (by omega)
      have hS := searchC_fst (s.arr.length : ℤ) (predLC cM s tt trees (loOf s) del k α β)
        (predRC cM s tt trees (loOf s) del k α β) (predLT s trees del k α β)
        (predRT s trees del k α β) (loOf s) (vtopOf s) wk s.W hW (loOf_le_vtopOf s)
        (fun v _ => predLC_fst cM s tt trees htt del k α β v)
        (fun v _ => predRC_fst cM s tt trees htt del k α β v)
        (fun v v' hv hvv' hPv => (predL_iff_predLT s trees del k α β hT hC v' (hv.trans hvv')).1
          (predL_mono _ _ (mongeTri_winZ _) _ α v v' hv hvv'
            ((predL_iff_predLT s trees del k α β hT hC v hv).2 hPv)))
        (fun v v' hv hvv' hQv => (predR_iff_predRT s trees del k α β hT hC v hv).1
          (predR_anti _ _ (mongeTri_winZ _) _ β v v' hv hvv'
            ((predR_iff_predRT s trees del k α β hT hC v' (hv.trans hvv')).2 hQv)))
      rw [hS]
      generalize search (predLT s trees del k α β) (predRT s trees del k α β) (loOf s)
        (vtopOf s) s.W = o
      rcases o with _ | ⟨L, β'⟩
      · rfl
      · simp only
        rw [ih (k + 1) L β' (fun j hj hjK => h j (by omega) hjK)]

theorem waveC_fst (cM : ℕ) (cs : CState) (r : Replayed)
    (htt : TTOK cs.rs.tt r.s.tails) (hW : WKRel (r.s.arr.length : ℤ) cs.wk r.s.W)
    (hT : ∀ j, r.k₀ + 1 ≤ j → j ≤ numBlocks r.s →
      TreeOK r.s j (cs.rs.ts.trees.getD j none) ∧ CompOK r.s j) :
    (waveC cM cs r).1 = (waveT cs.rs.ts.trees r).recs := by
  unfold waveC waveT
  rcases r.pair with _ | ⟨α, β⟩
  · rfl
  · simp only
    rw [loC_fst r.s cs.wk hW, vtopC_fst r.s cs.wk hW,
      waveFromC_fst cM r.s cs.rs.tt cs.rs.ts.trees cs.wk r.del htt hW _ _ _ _ hT]

end DynLIS
