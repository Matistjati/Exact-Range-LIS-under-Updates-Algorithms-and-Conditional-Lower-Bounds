import Mathlib

/-!
# Abstract Monge layer

`SOLUTION.md` Lemmas 6.3, 6.4, 7.1, 7.2 (P11, P12, P14 of PLAN.md), stated for an
arbitrary `f : ℤ → ℤ` (the role of `G_t = g_{k-1}(u_t)` or of `ĝ_{k-1}`) and an
arbitrary `M : ℤ → ℤ → ℤ` satisfying the four-point inequality on the triangle
`{u ≤ v}`. Nothing here depends on `Spec`. The instantiations to `win` are stated in
`ProbeTree.lean` (P11, P12) and `Locate.lean` (P14).

The paper's index sets `I ⊆ {1..m}` of candidates `u_1 < … < u_m` are represented by
the corresponding finite sets of `u`-values; since `t ↦ u_t` is strictly increasing,
"`min A ≥ max B`" on indices is "`b ≤ a` for all `a ∈ A`, `b ∈ B`" on values.
-/

namespace DynLIS

/-- `max_{u ∈ S} h(u)`, with `⊥` (`−∞`) for empty `S`. -/
def maxOn (S : Finset ℤ) (h : ℤ → ℤ) : WithBot ℤ := S.sup (fun u => (h u : WithBot ℤ))

/-- The four-point inequality on the triangle `{u ≤ v}`: for `u ≤ u'` and `v ≤ v'`
with all four points `(u,v), (u',v), (u,v'), (u',v')` in `{u ≤ v}`, which is exactly
`u ≤ u' ≤ v ≤ v'`. (Lemma 4.3's form; supermodularity on `𝓛` in Lemma 7.1.) -/
def MongeTri (M : ℤ → ℤ → ℤ) : Prop :=
  ∀ u u' v v' : ℤ, u ≤ u' → u' ≤ v → v ≤ v' → M u v' + M u' v ≤ M u v + M u' v'

/-- `M(u, ·)` is constant on every piece cut by the breakpoints `W` (the abstract form
of Lemma 4.1 in the second coordinate): if no `w ∈ W` lies in `(min v v', max v v']`
then `M u v = M u v'`. -/
def PieceConstV (M : ℤ → ℤ → ℤ) (W : Finset ℤ) : Prop :=
  ∀ u v v' : ℤ, (∀ w ∈ W, ¬ (min v v' < w ∧ w ≤ max v v')) → M u v = M u v'

/-- More breakpoints are harmless (AGENT_REVIEW2.md N3: the model may pass the global
`W` to `build`/`rangeAdd`). -/
theorem PieceConstV.mono {M : ℤ → ℤ → ℤ} {W W' : Finset ℤ} (h : PieceConstV M W)
    (hW : W ⊆ W') : PieceConstV M W' := by
  intro u v v' hv
  exact h u v v' (fun w hw => hv w (hW hw))

/-- `E_I(v) = max_{u ∈ I} (f u + M u v)` for nonempty `I`. -/
def Emax (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (I : Finset ℤ) (hI : I.Nonempty) (v : ℤ) : ℤ :=
  I.sup' hI (fun u => f u + M u v)

/-! ### P11: crossing (Lemma 6.3) -/

/-- **P11** (Lemma 6.3). For nonempty `A, B` with `min A ≥ max B`, `E_A − E_B` is
nondecreasing on `v ≥ umax(A ∪ B)`. No property of `f` is used. -/
theorem crossing (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M)
    (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, b ≤ a)
    (v v' : ℤ) (hv : ∀ u ∈ A ∪ B, u ≤ v) (hvv' : v ≤ v') :
    Emax f M A hA v - Emax f M B hB v ≤ Emax f M A hA v' - Emax f M B hB v' := by
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_eq_sup' hA (fun u => f u + M u v)
  obtain ⟨b, hb, hbv'⟩ := Finset.exists_mem_eq_sup' hB (fun u => f u + M u v')
  have h1 : f a + M a v' ≤ Emax f M A hA v' := Finset.le_sup' (fun u => f u + M u v') ha
  have h2 : f b + M b v ≤ Emax f M B hB v := Finset.le_sup' (fun u => f u + M u v) hb
  have hm := hM b a v v' (hAB a ha b hb) (hv a (Finset.mem_union_left _ ha)) hvv'
  have e1 : Emax f M A hA v = f a + M a v := hav
  have e2 : Emax f M B hB v' = f b + M b v' := hbv'
  rw [e1, e2]
  linarith

/-- **P11′** (Lemma 6.3, "hence"). `{v ≥ umax(A ∪ B) : E_A(v) ≥ E_B(v)}` is an up-set. -/
theorem crossing_upset (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M)
    (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, b ≤ a)
    (v v' : ℤ) (hv : ∀ u ∈ A ∪ B, u ≤ v) (hvv' : v ≤ v')
    (h : Emax f M B hB v ≤ Emax f M A hA v) : Emax f M B hB v' ≤ Emax f M A hA v' := by
  have := crossing f M hM A B hA hB hAB v v' hv hvv'
  linarith

/-! ### P12: threshold candidates (Lemma 6.4) -/

/-- **P12a** (Lemma 6.4, first sentence). `E_A − E_B` is constant on each piece. -/
theorem emax_sub_pieceConst (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (W : Finset ℤ)
    (hW : PieceConstV M W) (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, b ≤ a)
    (v v' : ℤ) (hvv' : ∀ w ∈ W, ¬ (min v v' < w ∧ w ≤ max v v')) :
    Emax f M A hA v - Emax f M B hB v = Emax f M A hA v' - Emax f M B hB v' := by
  have e : ∀ u, M u v = M u v' := fun u => hW u v v' hvv'
  simp only [Emax, e]

/-- **P12b** (Lemma 6.4, "consequently"). If `t` is the least `v ≥ m = umax(A ∪ B)`
with `E_A(v) ≥ E_B(v)`, then `t = m` or `t` is a breakpoint `w ∈ W` with `w > m`.
(The remaining case of the paper, threshold `+∞`, is "no such `t`".) -/
theorem threshold_mem (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (W : Finset ℤ)
    (hW : PieceConstV M W) (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, b ≤ a)
    (m : ℤ) (hm : m ∈ A ∪ B) (hmax : ∀ u ∈ A ∪ B, u ≤ m)
    (t : ℤ) (hmt : m ≤ t) (ht : Emax f M B hB t ≤ Emax f M A hA t)
    (hleast : ∀ v, m ≤ v → v < t → Emax f M A hA v < Emax f M B hB v) :
    t = m ∨ (t ∈ W ∧ m < t) := by
  rcases eq_or_lt_of_le hmt with h | h
  · exact Or.inl h.symm
  · refine Or.inr ⟨?_, h⟩
    by_contra hnot
    have hc := emax_sub_pieceConst f M W hW A B hA hB hAB (t - 1) t (by
      intro w hw hw'
      rw [min_eq_left (by omega), max_eq_right (by omega)] at hw'
      have : w = t := by omega
      exact hnot (this ▸ hw))
    have := hleast (t - 1) (by omega) (by omega)
    linarith

/-! ### P14: monotone extreme maximisers (Lemmas 7.1, 7.2) -/

/-- **P14a** (Lemma 7.1, first half). `𝓛 = {u ≤ v}` is a sublattice of `ℤ²`. -/
theorem triangle_sublattice (u₁ v₁ u₂ v₂ : ℤ) (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) :
    max u₁ u₂ ≤ max v₁ v₂ ∧ min u₁ u₂ ≤ min v₁ v₂ := by
  constructor <;> omega

/-- **P14b** (Lemma 7.1). `φ̂(u,v) = f(u) + M(u,v)` is supermodular on `𝓛` for *any*
`f`: the `f` terms cancel. -/
theorem mongeTri_add_left (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M) :
    MongeTri (fun u v => f u + M u v) := by
  intro u u' v v' h1 h2 h3
  have := hM u u' v v' h1 h2 h3
  linarith

/-- The maximisers of `u ↦ f u + M u v` over `u ∈ [lo, v]`. -/
def argmaxU (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) : Finset ℤ :=
  (Finset.Icc lo v).filter
    (fun u => maxOn (Finset.Icc lo v) (fun u' => f u' + M u' v) ≤ ((f u + M u v : ℤ) : WithBot ℤ))

/-- `maxOn S h ≤ x` iff every value is `≤ x`. -/
theorem maxOn_le_coe {S : Finset ℤ} {h : ℤ → ℤ} {x : ℤ} :
    maxOn S h ≤ (x : WithBot ℤ) ↔ ∀ u ∈ S, h u ≤ x := by
  simp [maxOn, Finset.sup_le_iff]

/-- `maxOn S h < x` iff every value is `< x` (also for empty `S`). -/
theorem maxOn_lt_coe {S : Finset ℤ} {h : ℤ → ℤ} {x : ℤ} :
    maxOn S h < (x : WithBot ℤ) ↔ ∀ u ∈ S, h u < x := by
  simp [maxOn, Finset.sup_lt_iff (WithBot.bot_lt_coe x)]

theorem coe_le_maxOn {S : Finset ℤ} {h : ℤ → ℤ} {u : ℤ} (hu : u ∈ S) :
    (h u : WithBot ℤ) ≤ maxOn S h :=
  Finset.le_sup (f := fun u => (h u : WithBot ℤ)) hu

/-- `maxOn` at an attained maximum. -/
theorem maxOn_eq_coe {S : Finset ℤ} {h : ℤ → ℤ} {u x : ℤ} (hu : u ∈ S) (hx : h u = x)
    (hmax : ∀ u' ∈ S, h u' ≤ x) : maxOn S h = (x : WithBot ℤ) :=
  le_antisymm (maxOn_le_coe.2 hmax) (hx ▸ coe_le_maxOn hu)

theorem mem_argmaxU {f : ℤ → ℤ} {M : ℤ → ℤ → ℤ} {lo v u : ℤ} :
    u ∈ argmaxU f M lo v ↔
      u ∈ Finset.Icc lo v ∧ ∀ u' ∈ Finset.Icc lo v, f u' + M u' v ≤ f u + M u v := by
  simp only [argmaxU, Finset.mem_filter, maxOn_le_coe]

/-- Least maximiser `u_min(v)` (junk value `v` when `v < lo`, where there is none). -/
def uMin (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) : ℤ :=
  if h : (argmaxU f M lo v).Nonempty then (argmaxU f M lo v).min' h else v

/-- Greatest maximiser `u_max(v)` (junk value `v` when `v < lo`). -/
def uMax (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) : ℤ :=
  if h : (argmaxU f M lo v).Nonempty then (argmaxU f M lo v).max' h else v

/-- Maximisers exist on the feasible range (remark after Lemma 7.2). -/
theorem argmaxU_nonempty (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v) :
    (argmaxU f M lo v).Nonempty := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.Icc lo v) (fun u => f u + M u v)
    ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hv⟩⟩
  exact ⟨u, mem_argmaxU.2 ⟨hu, hmax⟩⟩

/-- **P14c** (Lemma 7.2). `u_min` is nondecreasing in `v`, for any `f`. -/
theorem uMin_mono (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (lo v v' : ℤ)
    (hv : lo ≤ v) (hvv' : v ≤ v') : uMin f M lo v ≤ uMin f M lo v' := by
  have hv' : lo ≤ v' := hv.trans hvv'
  have hne := argmaxU_nonempty f M lo v hv
  have hne' := argmaxU_nonempty f M lo v' hv'
  simp only [uMin, hne, hne', ↓reduceDIte]
  have ha := Finset.min'_mem _ hne
  have ha' := Finset.min'_mem _ hne'
  set a := (argmaxU f M lo v).min' hne
  set a' := (argmaxU f M lo v').min' hne'
  rw [mem_argmaxU, Finset.mem_Icc] at ha ha'
  by_contra hlt
  push Not at hlt
  have hm := hM a' a v v' hlt.le ha.1.2 hvv'
  have h1 := ha'.2 a (Finset.mem_Icc.2 ⟨ha.1.1, ha.1.2.trans hvv'⟩)
  have hmem : a' ∈ argmaxU f M lo v := by
    refine mem_argmaxU.2 ⟨Finset.mem_Icc.2 ⟨ha'.1.1, (hlt.trans_le ha.1.2).le⟩, ?_⟩
    intro u hu
    have := ha.2 u hu
    linarith
  have := Finset.min'_le _ _ hmem
  exact absurd this (not_le.2 hlt)

/-- **P14d** (Lemma 7.2). `u_max` is nondecreasing in `v`, for any `f`. -/
theorem uMax_mono (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (lo v v' : ℤ)
    (hv : lo ≤ v) (hvv' : v ≤ v') : uMax f M lo v ≤ uMax f M lo v' := by
  have hv' : lo ≤ v' := hv.trans hvv'
  have hne := argmaxU_nonempty f M lo v hv
  have hne' := argmaxU_nonempty f M lo v' hv'
  simp only [uMax, hne, hne', ↓reduceDIte]
  have ha := Finset.max'_mem _ hne
  have ha' := Finset.max'_mem _ hne'
  set a := (argmaxU f M lo v).max' hne
  set a' := (argmaxU f M lo v').max' hne'
  rw [mem_argmaxU, Finset.mem_Icc] at ha ha'
  by_contra hlt
  push Not at hlt
  have hm := hM a' a v v' hlt.le ha.1.2 hvv'
  have h2 := ha.2 a' (Finset.mem_Icc.2 ⟨ha'.1.1, (hlt.trans_le ha.1.2).le⟩)
  have hmem : a ∈ argmaxU f M lo v' := by
    refine mem_argmaxU.2 ⟨Finset.mem_Icc.2 ⟨ha.1.1, ha.1.2.trans hvv'⟩, ?_⟩
    intro u hu
    have := ha'.2 u hu
    linarith
  have := Finset.le_max' _ _ hmem
  exact absurd this (not_le.2 hlt)

end DynLIS
