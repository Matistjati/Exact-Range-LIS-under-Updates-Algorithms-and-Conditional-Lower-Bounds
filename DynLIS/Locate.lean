import DynLIS.Patience
import DynLIS.Window

/-!
# Locating the diff interval

`SOLUTION.md` §7. P14 (instantiated), P15, P16, P17 of PLAN.md.

Conventions. The paper's `D_{k-1} = [L, R]` is the half-open `[α, β)` with `L = α`,
`R = β − 1`, `β : WithTop ℤ` and `R = V ⟺ β = ⊤`, as in `Patience.lean`. The paper's
sentinel `0` is `lo`, with every value `> lo`; maxima over `u` range over `[lo, v]`.
"The higher profile" `ĝ_{k-1}` is the profile of the array where the changed position
is present; the lower one is the absent one. Both phases are covered at once because
`D_k` is symmetric in the two arrays.
-/

namespace DynLIS

/-- Indicator of `[α, β)`. -/
def ind (α : ℤ) (β : WithTop ℤ) (u : ℤ) : ℤ := if α ≤ u ∧ (u : WithTop ℤ) < β then 1 else 0

theorem ind_pos {α : ℤ} {β : WithTop ℤ} {u : ℤ} (h : α ≤ u ∧ (u : WithTop ℤ) < β) :
    ind α β u = 1 := by
  unfold ind
  split_ifs
  rfl

theorem ind_neg {α : ℤ} {β : WithTop ℤ} {u : ℤ} (h : ¬ (α ≤ u ∧ (u : WithTop ℤ) < β)) :
    ind α β u = 0 := by
  unfold ind
  split_ifs
  rfl

/-- `ĝ_k(v) = max_{u ∈ [lo, v]} (f(u) + M(u, v))`. -/
def gmax (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) : WithBot ℤ :=
  maxOn (Finset.Icc lo v) (fun u => f u + M u v)

theorem allL_iff_uMin (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v) (α : ℤ) :
    (∀ u ∈ argmaxU f M lo v, α ≤ u) ↔ α ≤ uMin f M lo v := by
  have hne := argmaxU_nonempty f M lo v hv
  simp only [uMin, hne, ↓reduceDIte]
  exact ⟨fun h => h _ (Finset.min'_mem _ hne), fun h u hu => h.trans (Finset.min'_le _ _ hu)⟩

theorem allR_iff_uMax (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v) (β : WithTop ℤ) :
    (∀ u ∈ argmaxU f M lo v, (u : WithTop ℤ) < β) ↔ (uMax f M lo v : WithTop ℤ) < β := by
  have hne := argmaxU_nonempty f M lo v hv
  simp only [uMax, hne, ↓reduceDIte]
  exact ⟨fun h => h _ (Finset.max'_mem _ hne),
    fun h u hu => lt_of_le_of_lt (WithTop.coe_le_coe.2 (Finset.le_max' _ _ hu)) h⟩

/-- Every maximiser satisfies `p` iff the maximum over `¬ p` is strictly below `ĝ`. -/
theorem allmax_iff_maxOn_lt (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v)
    (p : ℤ → Prop) [DecidablePred p] :
    (∀ u ∈ argmaxU f M lo v, p u) ↔
      maxOn ((Finset.Icc lo v).filter (fun u => ¬ p u)) (fun u => f u + M u v) <
        gmax f M lo v := by
  obtain ⟨u0, hu0, hmax⟩ := Finset.exists_max_image (Finset.Icc lo v)
    (fun u => f u + M u v) ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hv⟩⟩
  rw [gmax, maxOn_eq_coe hu0 rfl hmax, maxOn_lt_coe]
  simp only [Finset.mem_filter, mem_argmaxU]
  constructor
  · rintro h u ⟨hu, hnp⟩
    by_contra hge
    push Not at hge
    exact hnp (h u ⟨hu, fun u' hu' => (hmax u' hu').trans hge⟩)
  · rintro h u ⟨hu, hmx⟩
    by_contra hnp
    have h1 := h u ⟨hu, hnp⟩
    have h2 := hmx u0 hu0
    omega

/-- Lower bounds exist below any finite list and any given `v`. -/
theorem exists_lo (l : List ℤ) (v : ℤ) : ∃ lo, lo ≤ v ∧ ∀ x ∈ l, lo < x := by
  induction l with
  | nil => exact ⟨v, le_rfl, by simp⟩
  | cons x t ih =>
    obtain ⟨lo, h1, h2⟩ := ih
    refine ⟨min lo (x - 1), (min_le_left _ _).trans h1, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · have := h2 y hy
      omega

/-! ### P14 instantiated -/

/-- **P14-win** (Lemma 7.2 with `M = M_k`, any `f`, in particular `ĝ_{k-1}`, which is not
a profile). -/
theorem uMin_mono_win (B : List ℤ) (f : ℤ → ℤ) (lo v v' : ℤ) (hv : lo ≤ v)
    (hvv' : v ≤ v') : uMin f (winZ B) lo v ≤ uMin f (winZ B) lo v' := by
  exact uMin_mono f (winZ B) (mongeTri_winZ B) lo v v' hv hvv'

theorem uMax_mono_win (B : List ℤ) (f : ℤ → ℤ) (lo v v' : ℤ) (hv : lo ≤ v)
    (hvv' : v ≤ v') : uMax f (winZ B) lo v ≤ uMax f (winZ B) lo v' := by
  exact uMax_mono f (winZ B) (mongeTri_winZ B) lo v v' hv hvv'

/-! ### P15: uniform characterisation (Theorem 7.3) -/

/-- **P15-abs** (Theorem 7.3, the max identity behind it). With `φ = φ̂ − 1_{[α,β)}(u)`:
`max φ = max φ̂ − 1` iff every maximiser of `φ̂` lies in `[α, β)`, and `max φ = max φ̂`
otherwise. No property of `f` or `M` is used. -/
theorem gmax_sub_ind (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v)
    (α : ℤ) (β : WithTop ℤ) :
    ((∀ u ∈ argmaxU f M lo v, α ≤ u ∧ (u : WithTop ℤ) < β) →
        gmax (fun u => f u - ind α β u) M lo v + 1 = gmax f M lo v) ∧
      (¬ (∀ u ∈ argmaxU f M lo v, α ≤ u ∧ (u : WithTop ℤ) < β) →
        gmax (fun u => f u - ind α β u) M lo v = gmax f M lo v) := by
  obtain ⟨u0, hu0, hmax⟩ := Finset.exists_max_image (Finset.Icc lo v)
    (fun u => f u + M u v) ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hv⟩⟩
  have hg : gmax f M lo v = ((f u0 + M u0 v : ℤ) : WithBot ℤ) := maxOn_eq_coe hu0 rfl hmax
  have hmem : ∀ u, u ∈ argmaxU f M lo v ↔
      u ∈ Finset.Icc lo v ∧ f u + M u v = f u0 + M u0 v := by
    intro u
    rw [mem_argmaxU]
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu, le_antisymm (hmax u hu) (h u0 hu0)⟩
    · rintro ⟨hu, h⟩
      exact ⟨hu, fun u' hu' => h ▸ hmax u' hu'⟩
  have hind : ∀ u, 0 ≤ ind α β u ∧ ind α β u ≤ 1 := by
    intro u
    unfold ind
    split_ifs <;> omega
  constructor
  · intro hall
    have hin := hall u0 ((hmem u0).2 ⟨hu0, rfl⟩)
    have e : gmax (fun u => f u - ind α β u) M lo v = ((f u0 + M u0 v - 1 : ℤ) : WithBot ℤ) := by
      apply maxOn_eq_coe hu0
      · simp only [ind_pos hin]
        ring
      · intro u hu
        by_cases hu' : α ≤ u ∧ (u : WithTop ℤ) < β
        · simp only [ind_pos hu']
          have := hmax u hu
          omega
        · have hnm : u ∉ argmaxU f M lo v := fun h => hu' (hall u h)
          rw [hmem] at hnm
          have := hmax u hu
          have : f u + M u v ≠ f u0 + M u0 v := fun h => hnm ⟨hu, h⟩
          simp only [ind_neg hu']
          omega
    rw [e, hg, ← WithBot.coe_one, ← WithBot.coe_add]
    congr 1
    ring
  · intro hnot
    push Not at hnot
    obtain ⟨u1, hu1, hout⟩ := hnot
    have hu1' := (hmem u1).1 hu1
    rw [hg]
    apply maxOn_eq_coe hu1'.1
    · have : ¬ (α ≤ u1 ∧ (u1 : WithTop ℤ) < β) := fun h => absurd h.2 (not_lt.2 (hout h.1))
      simp only [ind_neg this]
      have := hu1'.2
      omega
    · intro u hu
      beta_reduce
      have := hmax u hu
      have := hind u
      omega

/-- **P15-abs′** (Theorem 7.3, second equality): all maximisers in `[α, β)` iff
`u_min(v) ≥ α` and `u_max(v) < β`. -/
theorem allmax_iff_extremes (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v)
    (α : ℤ) (β : WithTop ℤ) :
    (∀ u ∈ argmaxU f M lo v, α ≤ u ∧ (u : WithTop ℤ) < β) ↔
      α ≤ uMin f M lo v ∧ (uMax f M lo v : WithTop ℤ) < β := by
  simp only [forall_and]
  rw [allL_iff_uMin f M lo v hv α, allR_iff_uMax f M lo v hv β]

/-- Glue (AGENT_REVIEW.md §6 item 2): P9 in the `WithBot ℤ` form used by `gmax`. -/
theorem gmax_profile (pre B : List ℤ) (lo : ℤ) (hlo : ∀ x ∈ pre ++ B, lo < x) (v : ℤ)
    (hv : lo ≤ v) :
    gmax (fun u => (profile pre u : ℤ)) (winZ B) lo v = ((profile (pre ++ B) v : ℤ) : WithBot ℤ) := by
  have hc := composition pre B lo hlo v hv
  have hne : (Finset.Icc lo v).Nonempty := ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hv⟩⟩
  obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun u => profile pre u + win B u v)
  rw [hc, hsup]
  apply maxOn_eq_coe hu (by simp [winZ])
  intro u' hu'
  have := Finset.le_sup (f := fun u => profile pre u + win B u v) hu'
  rw [hsup] at this
  simp only [winZ]
  exact_mod_cast this

/-- **P15** (Theorem 7.3). Two prefixes whose profiles differ by `+1` exactly on
`[α, β)` (the higher one is `preHi`), followed by the same block `B`:
`v ∈ D_k` iff every maximiser of `φ̂(·, v) = g_hi(·) + M_k(·, v)` over `[lo, v]` lies in
`[α, β)`, iff `u_min(v) ≥ α ∧ u_max(v) < β`. -/
theorem uniform_char (preHi preLo B : List ℤ) (lo : ℤ)
    (hlo : ∀ x ∈ preHi ++ preLo ++ B, lo < x) (α : ℤ) (β : WithTop ℤ)
    (hD : ∀ u, (profile preHi u : ℤ) = profile preLo u + ind α β u) (v : ℤ) (hv : lo ≤ v) :
    (profile (preHi ++ B) v ≠ profile (preLo ++ B) v ↔
        ∀ u ∈ argmaxU (fun u => (profile preHi u : ℤ)) (winZ B) lo v,
          α ≤ u ∧ (u : WithTop ℤ) < β) ∧
      (profile (preHi ++ B) v ≠ profile (preLo ++ B) v ↔
        α ≤ uMin (fun u => (profile preHi u : ℤ)) (winZ B) lo v ∧
          (uMax (fun u => (profile preHi u : ℤ)) (winZ B) lo v : WithTop ℤ) < β) := by
  have hlH : ∀ x ∈ preHi ++ B, lo < x := fun x hx => hlo x (by simp at hx ⊢; tauto)
  have hlL : ∀ x ∈ preLo ++ B, lo < x := fun x hx => hlo x (by simp at hx ⊢; tauto)
  have eH := gmax_profile preHi B lo hlH v hv
  have eL := gmax_profile preLo B lo hlL v hv
  have hfL : (fun u => (profile preLo u : ℤ)) = fun u => (profile preHi u : ℤ) - ind α β u := by
    funext u
    rw [hD u]
    ring
  rw [hfL] at eL
  obtain ⟨h1, h2⟩ := gmax_sub_ind (fun u => (profile preHi u : ℤ)) (winZ B) lo v hv α β
  have key : profile (preHi ++ B) v ≠ profile (preLo ++ B) v ↔
      ∀ u ∈ argmaxU (fun u => (profile preHi u : ℤ)) (winZ B) lo v,
        α ≤ u ∧ (u : WithTop ℤ) < β := by
    constructor
    · intro hne
      by_contra hn
      have := h2 hn
      rw [eL, eH] at this
      exact hne (by exact_mod_cast this.symm)
    · intro hall heq
      have := h1 hall
      rw [eL, eH, heq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj] at this
      omega
  exact ⟨key, key.trans (allmax_iff_extremes _ _ lo v hv α β)⟩

/-! ### P16: two monotone searches (Corollaries 7.4, 7.5) -/

/-- Cor 7.4's left predicate: `max_{u ∈ [lo, min(α−1, v)]} φ̂(u,v) < ĝ_k(v)` (an empty
range is `−∞`, so the predicate is then true). -/
def predL (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo α v : ℤ) : Prop :=
  maxOn ((Finset.Icc lo v).filter (· < α)) (fun u => f u + M u v) < gmax f M lo v

/-- Cor 7.4's right predicate: `max_{u ∈ [β, v]} φ̂(u,v) < ĝ_k(v)` (`R + 1 = β`). -/
def predR (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo : ℤ) (β : WithTop ℤ) (v : ℤ) : Prop :=
  maxOn ((Finset.Icc lo v).filter (fun u : ℤ => β ≤ (u : WithTop ℤ))) (fun u => f u + M u v) <
    gmax f M lo v

instance (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo α : ℤ) : DecidablePred (predL f M lo α) :=
  fun _ => by unfold predL; infer_instance

instance (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo : ℤ) (β : WithTop ℤ) :
    DecidablePred (predR f M lo β) :=
  fun _ => by unfold predR; infer_instance

theorem predL_iff (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo α v : ℤ) (hv : lo ≤ v) :
    predL f M lo α v ↔ ∀ u ∈ argmaxU f M lo v, α ≤ u := by
  rw [allmax_iff_maxOn_lt f M lo v hv (fun u => α ≤ u)]
  simp only [predL, not_le]

theorem predR_iff (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo : ℤ) (β : WithTop ℤ) (v : ℤ)
    (hv : lo ≤ v) : predR f M lo β v ↔ ∀ u ∈ argmaxU f M lo v, (u : WithTop ℤ) < β := by
  rw [allmax_iff_maxOn_lt f M lo v hv (fun u => (u : WithTop ℤ) < β)]
  simp only [predR, not_lt]

/-- **P16a** (Cor 7.4). `predL` is an up-set on `[lo, ∞)`. -/
theorem predL_mono (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (lo α v v' : ℤ)
    (hv : lo ≤ v) (hvv' : v ≤ v') (h : predL f M lo α v) : predL f M lo α v' := by
  rw [predL_iff f M lo α v hv, allL_iff_uMin f M lo v hv] at h
  rw [predL_iff f M lo α v' (hv.trans hvv'), allL_iff_uMin f M lo v' (hv.trans hvv')]
  exact h.trans (uMin_mono f M hM lo v v' hv hvv')

/-- **P16b** (Cor 7.4). `predR` is a down-set on `[lo, ∞)`. -/
theorem predR_anti (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (lo : ℤ)
    (β : WithTop ℤ) (v v' : ℤ) (hv : lo ≤ v) (hvv' : v ≤ v') (h : predR f M lo β v') :
    predR f M lo β v := by
  rw [predR_iff f M lo β v' (hv.trans hvv'), allR_iff_uMax f M lo v' (hv.trans hvv')] at h
  rw [predR_iff f M lo β v hv, allR_iff_uMax f M lo v hv]
  exact lt_of_le_of_lt (WithTop.coe_le_coe.2 (uMax_mono f M hM lo v v' hv hvv')) h

/-- **P16c** (Cor 7.4). All maximisers in `[α, β)` iff both predicates hold. -/
theorem allmax_iff_preds (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (hv : lo ≤ v)
    (α : ℤ) (β : WithTop ℤ) :
    (∀ u ∈ argmaxU f M lo v, α ≤ u ∧ (u : WithTop ℤ) < β) ↔
      predL f M lo α v ∧ predR f M lo β v := by
  rw [predL_iff f M lo α v hv, predR_iff f M lo β v hv]
  simp only [forall_and]

/-- **P16d** (display after Cor 7.4, insertion form of `ĝ_k`). With the stored (lower)
`f` and `f̂ = f + 1_{[α,β)}`: `ĝ_k(v) = max(g_k(v), 1 + PROBE(L, R, v))`. -/
theorem gmax_add_ind (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo v : ℤ) (α : ℤ) (β : WithTop ℤ) :
    gmax (fun u => f u + ind α β u) M lo v =
      max (gmax f M lo v)
        (1 + maxOn ((Finset.Icc lo v).filter (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < β))
          (fun u => f u + M u v)) := by
  unfold gmax
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    by_cases hin : α ≤ u ∧ (u : WithTop ℤ) < β
    · apply le_max_of_le_right
      have h := coe_le_maxOn (h := fun u => f u + M u v)
        (S := (Finset.Icc lo v).filter (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < β))
        (Finset.mem_filter.2 ⟨hu, hin⟩)
      have e : ((f u + ind α β u + M u v : ℤ) : WithBot ℤ) = 1 + ((f u + M u v : ℤ) : WithBot ℤ) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add]
        simp only [ind_pos hin]
        congr 1
        ring
      rw [e]
      gcongr
    · apply le_max_of_le_left
      have := coe_le_maxOn (h := fun u => f u + M u v) hu
      simpa [ind_neg hin] using this
  · apply max_le
    · apply Finset.sup_mono_fun
      intro u _
      have : 0 ≤ ind α β u := by unfold ind; split_ifs <;> omega
      exact WithBot.coe_le_coe.2 (by beta_reduce; omega)
    · rcases ((Finset.Icc lo v).filter
          (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < β)).eq_empty_or_nonempty with hT | hT
      · rw [hT]
        simp [maxOn]
      · obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ (fun u => f u + M u v) hT
        rw [maxOn_eq_coe hu rfl hmax]
        have hu' := Finset.mem_filter.1 hu
        have := coe_le_maxOn (h := fun u => f u + ind α β u + M u v) hu'.1
        refine le_trans (le_of_eq ?_) this
        rw [← WithBot.coe_one, ← WithBot.coe_add]
        simp only [ind_pos hu'.2]
        congr 1
        ring

/-- **P16e** (Cor 7.5, the search over `W`). Let `P` be an up-set and `Q` a down-set on
`[lo, ∞)`, so `S = {v ≥ lo : P v ∧ Q v}` is an interval. (1) If `S` has a least element
`L ∈ W`, the search `min {v ∈ W : v ≥ lo, P v}` returns `L`. (2) If `S` has a greatest
element `R` with `R + 1 ∈ W`, the search `max {w ∈ W : w − 1 ≥ lo, Q (w−1)}` returns
`R + 1`. (3) "Test `V` first": then `Q` fails at every `vtop > R`. (4) If `S = ∅`, any
results of the two searches describe an empty interval. A proper superset `W` is
harmless; only containment matters. -/
theorem two_searches (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (lo : ℤ)
    (hP : ∀ v v', lo ≤ v → v ≤ v' → P v → P v')
    (hQ : ∀ v v', lo ≤ v → v ≤ v' → Q v' → Q v) (W : Finset ℤ) :
    (∀ L, lo ≤ L → P L → Q L → (∀ v, lo ≤ v → v < L → ¬ (P v ∧ Q v)) → L ∈ W →
        (W.filter (fun v => lo ≤ v ∧ P v)).min = (L : WithTop ℤ)) ∧
      (∀ R, lo ≤ R → P R → Q R → (∀ v, R < v → ¬ (P v ∧ Q v)) → R + 1 ∈ W →
        (W.filter (fun w => lo ≤ w - 1 ∧ Q (w - 1))).max = ((R + 1 : ℤ) : WithBot ℤ)) ∧
      (∀ R vtop, lo ≤ R → P R → Q R → (∀ v, R < v → ¬ (P v ∧ Q v)) → R < vtop → ¬ Q vtop) ∧
      ((∀ v, lo ≤ v → ¬ (P v ∧ Q v)) → ∀ L R1 : ℤ,
        (W.filter (fun v => lo ≤ v ∧ P v)).min = (L : WithTop ℤ) →
        (W.filter (fun w => lo ≤ w - 1 ∧ Q (w - 1))).max = (R1 : WithBot ℤ) → R1 ≤ L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hloL hPL hQL hleast hLW
    apply le_antisymm
    · exact Finset.min_le (Finset.mem_filter.2 ⟨hLW, hloL, hPL⟩)
    · apply Finset.le_min
      intro v hv
      obtain ⟨-, hlov, hPv⟩ := Finset.mem_filter.1 hv
      by_contra hlt
      have hlt' : v < L := by exact_mod_cast (not_le.1 hlt)
      exact hleast v hlov hlt' ⟨hPv, hQ v L hlov hlt'.le hQL⟩
  · intro R hloR hPR hQR hgreat hRW
    apply le_antisymm
    · apply Finset.max_le
      intro w hw
      obtain ⟨-, hlow, hQw⟩ := Finset.mem_filter.1 hw
      by_contra hlt
      have hlt' : R + 1 < w := by exact_mod_cast (not_le.1 hlt)
      exact hgreat (w - 1) (by omega) ⟨hP R (w - 1) hloR (by omega) hPR, hQw⟩
    · exact Finset.le_max (Finset.mem_filter.2 ⟨hRW, by simpa using hloR, by simpa using hQR⟩)
  · intro R vtop hloR hPR _ hgreat hRv hQv
    exact hgreat vtop hRv ⟨hP R vtop hloR hRv.le hPR, hQv⟩
  · intro hempty L R1 hL hR1
    have hLm := Finset.mem_filter.1 (Finset.mem_of_min hL)
    have hRm := Finset.mem_filter.1 (Finset.mem_of_max hR1)
    by_contra hlt
    push Not at hlt
    exact hempty L hLm.2.1 ⟨hLm.2.2, hQ L (R1 - 1) hLm.2.1 (by omega) hRm.2.2⟩

/-- Cor 7.5 as the wave's decision procedure (AGENT_REVIEW.md D1). First the left search
`min {v ∈ W : v ≥ lo, P v}`; if none, `D_k = ∅`. Then "test `V` first" at `vtop`; if `Q vtop`,
`D_k = [L, +∞)`. Otherwise the right search `max {w ∈ W : Q (w−1)}` gives `β = R + 1`,
and `D_k = ∅` iff `L ≥ β` (`L > R`). `none` = `D_k = ∅`; `some (L, β)` = `D_k = [L, β)`. -/
def search (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (lo vtop : ℤ)
    (W : Finset ℤ) : Option (ℤ × WithTop ℤ) :=
  match (W.filter (fun v => lo ≤ v ∧ P v)).min with
  | ⊤ => none
  | (L : ℤ) =>
    if Q vtop then some (L, ⊤) else
    match (W.filter (fun w => lo ≤ w - 1 ∧ Q (w - 1))).max with
    | ⊥ => none
    | (R1 : ℤ) => if L < R1 then some (L, (R1 : WithTop ℤ)) else none

/-- **P16f** (Cor 7.5; AGENT_REVIEW.md D1). With `P` an up-set and `Q` a down-set on
`[lo, ∞)` whose conjunction is exactly `[L, β)`, every value of `W` below `vtop`
(the paper's `V`), and containment (`L ∈ W`, and `β ∈ W` when finite) whenever the
interval is nonempty, `search` returns exactly `D_k`, including `D_k = ∅`. This covers
the wave's usual stop (`β_{k−1} = ⊤`, so `Q` holds everywhere and emptiness rests on
the left search), which `two_searches` (4) does not. `hW` is necessary. -/
theorem search_spec (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (lo vtop : ℤ)
    (hP : ∀ v v', lo ≤ v → v ≤ v' → P v → P v')
    (hQ : ∀ v v', lo ≤ v → v ≤ v' → Q v' → Q v)
    (W : Finset ℤ) (hW : ∀ w ∈ W, w < vtop)
    (L : ℤ) (β : WithTop ℤ) (hloL : lo ≤ L)
    (hS : ∀ v, lo ≤ v → (P v ∧ Q v ↔ L ≤ v ∧ (v : WithTop ℤ) < β))
    (hL : (L : WithTop ℤ) < β → L ∈ W)
    (hβ : ∀ t : ℤ, β = t → L < t → t ∈ W) :
    search P Q lo vtop W = if (L : WithTop ℤ) < β then some (L, β) else none := by
  obtain ⟨hs1, hs2, -, -⟩ := two_searches P Q lo hP hQ W
  by_cases hLβ : (L : WithTop ℤ) < β
  · simp only [hLβ, ↓reduceIte]
    have hLW := hL hLβ
    have hPQL : P L ∧ Q L := (hS L hloL).2 ⟨le_rfl, hLβ⟩
    have hmin := hs1 L hloL hPQL.1 hPQL.2
      (fun v hlov hvL hPQ => by have := ((hS v hlov).1 hPQ).1; omega) hLW
    have hLv := hW L hLW
    unfold search
    rw [hmin]
    simp only
    induction β using WithTop.recTopCoe with
    | top =>
      have hQv : Q vtop := ((hS vtop (by omega)).2 ⟨hLv.le, WithTop.coe_lt_top _⟩).2
      simp only [hQv, ↓reduceIte]
    | coe t =>
      have hLt : L < t := WithTop.coe_lt_coe.1 hLβ
      have ht := hβ t rfl hLt
      have htv := hW t ht
      have hQv : ¬ Q vtop := by
        intro hQv
        have := ((hS vtop (by omega)).1 ⟨hP L vtop hloL hLv.le hPQL.1, hQv⟩).2
        exact absurd (WithTop.coe_lt_coe.1 this) (by omega)
      simp only [hQv, ↓reduceIte]
      have hPQt : P (t - 1) ∧ Q (t - 1) :=
        (hS (t - 1) (by omega)).2 ⟨by omega, WithTop.coe_lt_coe.2 (by omega)⟩
      have hmax := hs2 (t - 1) (by omega) hPQt.1 hPQt.2
        (fun v hv hPQ => by
          have := ((hS v (by omega)).1 hPQ).2
          exact absurd (WithTop.coe_lt_coe.1 this) (by omega))
        (by simpa using ht)
      simp only [sub_add_cancel] at hmax
      rw [hmax]
      simp only [hLt, ↓reduceIte]
  · simp only [hLβ, ↓reduceIte]
    have hempty : ∀ v, lo ≤ v → ¬ (P v ∧ Q v) := fun v hlov hPQ => hLβ (by
      obtain ⟨h1, h2⟩ := (hS v hlov).1 hPQ
      exact lt_of_le_of_lt (WithTop.coe_le_coe.2 h1) h2)
    unfold search
    split
    · rfl
    · rename_i L' hL'
      have hm := Finset.mem_filter.1 (Finset.mem_of_min hL')
      have hL'v := hW L' hm.1
      have hQv : ¬ Q vtop := fun hQv => hempty L' hm.2.1 ⟨hm.2.2, hQ L' vtop hm.2.1 hL'v.le hQv⟩
      simp only [hQv, ↓reduceIte]
      split
      · rfl
      · rename_i R1 hR1
        have hr := Finset.mem_filter.1 (Finset.mem_of_max hR1)
        have hlt : ¬ L' < R1 := fun hlt => hempty L' hm.2.1
          ⟨hm.2.2, hQ L' (R1 - 1) hm.2.1 (by omega) hr.2.2⟩
        simp only [hlt, ↓reduceIte]

/-- Glue (AGENT_REVIEW2.md S2). Insertion phase: the stored tails are the *absent*
side `f`, while `locate_preds`/`search_spec` need the predicates of `f̂ = f + 1_{[α,β)}`.
`predL` of `f̂` in terms of `f` alone (the range `u < α` avoids `[α, β)`, and `ĝ_k` is
`gmax_add_ind`). Plugging in `f` directly is wrong in most insertion waves. -/
theorem predL_add_ind (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    predL (fun u => f u + ind α β u) M lo α v ↔
      maxOn ((Finset.Icc lo v).filter (· < α)) (fun u => f u + M u v) <
        max (gmax f M lo v) (1 + maxOn ((Finset.Icc lo v).filter
          (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < β)) (fun u => f u + M u v)) := by
  have e : maxOn ((Finset.Icc lo v).filter (· < α)) (fun u => f u + ind α β u + M u v) =
      maxOn ((Finset.Icc lo v).filter (· < α)) (fun u => f u + M u v) := by
    unfold maxOn
    apply Finset.sup_congr rfl
    intro u hu
    have : u < α := (Finset.mem_filter.1 hu).2
    simp [ind, show ¬ α ≤ u by omega]
  simp only [predL]
  rw [e, gmax_add_ind]

/-- Same for `predR` (the range `u ≥ β` avoids `[α, β)`). -/
theorem predR_add_ind (f : ℤ → ℤ) (M : ℤ → ℤ → ℤ) (lo α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    predR (fun u => f u + ind α β u) M lo β v ↔
      maxOn ((Finset.Icc lo v).filter (fun u : ℤ => β ≤ (u : WithTop ℤ)))
          (fun u => f u + M u v) <
        max (gmax f M lo v) (1 + maxOn ((Finset.Icc lo v).filter
          (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < β)) (fun u => f u + M u v)) := by
  have e : maxOn ((Finset.Icc lo v).filter (fun u : ℤ => β ≤ (u : WithTop ℤ)))
      (fun u => f u + ind α β u + M u v) =
      maxOn ((Finset.Icc lo v).filter (fun u : ℤ => β ≤ (u : WithTop ℤ)))
        (fun u => f u + M u v) := by
    unfold maxOn
    apply Finset.sup_congr rfl
    intro u hu
    have : β ≤ (u : WithTop ℤ) := (Finset.mem_filter.1 hu).2
    simp [ind, not_lt.2 this]
  simp only [predR]
  rw [e, gmax_add_ind]

/-- **P16** (Cor 7.4 instantiated, with P15). Same setting as `uniform_char`:
`v ∈ D_k ⟺ predL v ∧ predR v`, both evaluated with `φ̂ = g_hi + M_k`. -/
theorem locate_preds (preHi preLo B : List ℤ) (lo : ℤ)
    (hlo : ∀ x ∈ preHi ++ preLo ++ B, lo < x) (α : ℤ) (β : WithTop ℤ)
    (hD : ∀ u, (profile preHi u : ℤ) = profile preLo u + ind α β u) (v : ℤ) (hv : lo ≤ v) :
    profile (preHi ++ B) v ≠ profile (preLo ++ B) v ↔
      predL (fun u => (profile preHi u : ℤ)) (winZ B) lo α v ∧
        predR (fun u => (profile preHi u : ℤ)) (winZ B) lo β v := by
  rw [(uniform_char preHi preLo B lo hlo α β hD v hv).1]
  exact allmax_iff_preds _ _ lo v hv α β

/-! ### P17: early exit (Corollary 7.6) -/

/-- Equal profiles before a common block give equal profiles after it (P9). -/
theorem profile_append_congr {pre pre' : List ℤ} (B : List ℤ)
    (h : ∀ v, profile pre v = profile pre' v) (v : ℤ) :
    profile (pre ++ B) v = profile (pre' ++ B) v := by
  obtain ⟨lo, hlov, hlo⟩ := exists_lo (pre ++ pre' ++ B) v
  rw [composition pre B lo (fun x hx => hlo x (by simp at hx ⊢; tauto)) v hlov,
    composition pre' B lo (fun x hx => hlo x (by simp at hx ⊢; tauto)) v hlov]
  simp only [h]

/-- **P17** (Cor 7.6). Blocks of size `b`; block `k` (1-based) is positions
`[(k−1)b, kb)`, so "`k ≥ k₀`" (the touched block) is `x < k·b`. If `D_k = ∅` then
`D_j = ∅` for every `j ≥ k`. The hypothesis `x < k·b` is necessary (regression 7). -/
theorem early_exit (a : Arr) (x : ℕ) (y : ℤ) (b k j : ℕ) (hx : x < k * b) (hkj : k ≤ j)
    (h : ∀ v, profile (vals ((a.set x (some y)).take (k * b))) v =
      profile (vals ((a.set x none).take (k * b))) v) :
    ∀ v, profile (vals ((a.set x (some y)).take (j * b))) v =
      profile (vals ((a.set x none).take (j * b))) v := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j hkj ih =>
    intro v
    have hxj : x < j * b := lt_of_lt_of_le hx (Nat.mul_le_mul_right b hkj)
    rw [vals_take_succ_mul, vals_take_succ_mul, drop_set_of_lt a x _ _ hxj,
      drop_set_of_lt a x _ _ hxj]
    exact profile_append_congr _ ih v

end DynLIS
