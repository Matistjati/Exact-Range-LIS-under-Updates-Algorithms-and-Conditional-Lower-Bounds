import Mathlib

/-!
# Tails sets: patience steps, 1-relatedness, one-step stability

`SOLUTION.md` §2–§3. The definitions of the patience layer, the counting functions
`#{t ∈ T : t ≤ v}` (glue for P1–P3 and P18) and P2 (Lemma 3.1). Pure `Finset ℤ`
reasoning; nothing here depends on `Spec`. Split out of `Patience.lean` at M3 to keep
files under 600 lines; the definitions and statements are unchanged.

Tails sets are `Finset ℤ`. `+∞` is `⊤ : WithTop ℤ`.
-/

namespace DynLIS

/-- `succ_T(z) = min {t ∈ T : t ≥ z}`, or `⊤` (`+∞`) if there is none. -/
def succ (T : Finset ℤ) (z : ℤ) : WithTop ℤ := (T.filter (z ≤ ·)).min

/-- Patience step `Φ_z(T) = T ∖ {succ_T(z)} ∪ {z}` (nothing is removed when
`succ_T(z) = ⊤`). -/
def phi (z : ℤ) (T : Finset ℤ) : Finset ℤ :=
  insert z (T.filter (fun t : ℤ => (t : WithTop ℤ) ≠ succ T z))

/-- Tails set of a list: patience sorting, left to right, from `∅`. -/
def patience (l : List ℤ) : Finset ℤ := l.foldl (fun T z => phi z T) ∅

/-- The non-trivial case of 1-relatedness: `T̂ = T ∖ {β} ∪ {α}` with `α < β`,
`α ∉ T`, `β ∈ T ∪ {+∞}`. -/
def RelPair (Th T : Finset ℤ) (α : ℤ) (β : WithTop ℤ) : Prop :=
  α ∉ T ∧ (α : WithTop ℤ) < β ∧ (∀ t : ℤ, β = t → t ∈ T) ∧
    Th = insert α (T.filter (fun t : ℤ => (t : WithTop ℤ) ≠ β))

/-- 1-relatedness `T̂ ≈ T` (§3): equal, or related by one pair `(α, β)`. -/
def Rel1 (Th T : Finset ℤ) : Prop := Th = T ∨ ∃ α β, RelPair Th T α β

/-! ### Counting functions `#{t ∈ T : t ≤ v}` (glue for P1–P3 and P18) -/

/-- One step of the counting function: `#{≤ t} = #{≤ t − 1} + [t ∈ X]`. -/
theorem card_filter_le_eq (X : Finset ℤ) (t : ℤ) :
    (X.filter (· ≤ t)).card = (X.filter (· ≤ t - 1)).card + if t ∈ X then 1 else 0 := by
  split_ifs with ht
  · have : X.filter (· ≤ t) = insert t (X.filter (· ≤ t - 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxt⟩
        rcases eq_or_lt_of_le hxt with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hxt⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hx, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · simp only [add_zero]
    congr 1
    apply Finset.filter_congr
    intro x hx
    have : x ≠ t := fun h => ht (h ▸ hx)
    omega

theorem card_filter_insert (X : Finset ℤ) {α : ℤ} (hα : α ∉ X) (v : ℤ) :
    ((insert α X).filter (· ≤ v)).card = (X.filter (· ≤ v)).card + if α ≤ v then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hα])]
  · rfl

theorem card_filter_erase (X : Finset ℤ) {t : ℤ} (ht : t ∈ X) (v : ℤ) :
    ((X.erase t).filter (· ≤ v)).card + (if t ≤ v then 1 else 0) = (X.filter (· ≤ v)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨ht, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

theorem filter_ne_top (T : Finset ℤ) : T.filter (fun t : ℤ => (t : WithTop ℤ) ≠ ⊤) = T :=
  Finset.filter_true_of_mem (fun _ _ => WithTop.coe_ne_top)

theorem filter_ne_coe (T : Finset ℤ) (t : ℤ) :
    T.filter (fun x : ℤ => (x : WithTop ℤ) ≠ (t : WithTop ℤ)) = T.erase t := by
  ext x
  simp [and_comm]

/-- Counting form of a pair: adding `α` and deleting `β > α` raises `#{t ≤ v}` by
exactly `1` on `[α, β)` and by `0` elsewhere (last sentence of Cor 3.2's proof). -/
theorem card_filter_of_relPair {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ}
    (h : RelPair Th T α β) (v : ℤ) :
    (Th.filter (· ≤ v)).card =
      (T.filter (· ≤ v)).card + if α ≤ v ∧ (v : WithTop ℤ) < β then 1 else 0 := by
  obtain ⟨hα, hαβ, hβ, rfl⟩ := h
  induction β using WithTop.recTopCoe with
  | top =>
    rw [filter_ne_top, card_filter_insert T hα]
    simp
  | coe t =>
    have ht := hβ t rfl
    have hαt : α < t := WithTop.coe_lt_coe.1 hαβ
    rw [filter_ne_coe, card_filter_insert _ (by simp [hα])]
    have := card_filter_erase T ht v
    simp only [WithTop.coe_lt_coe]
    split_ifs at this ⊢ <;> omega

/-- Counting functions determine finite sets. -/
theorem eq_of_card_filter_le {Th T : Finset ℤ}
    (h : ∀ v : ℤ, (Th.filter (· ≤ v)).card = (T.filter (· ≤ v)).card) : Th = T := by
  ext t
  have h1 := card_filter_le_eq Th t
  have h2 := card_filter_le_eq T t
  rw [h t, h (t - 1)] at h1
  constructor <;> intro ht <;> by_contra hn <;> simp only [ht, hn, ↓reduceIte] at h1 h2 <;> omega

/-- Converse of `card_filter_of_relPair`: an interval indicator in the counts with
`α < β` forces a pair. -/
theorem relPair_of_card_filter {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ}
    (hαβ : (α : WithTop ℤ) < β)
    (h : ∀ v : ℤ, (Th.filter (· ≤ v)).card =
      (T.filter (· ≤ v)).card + if α ≤ v ∧ (v : WithTop ℤ) < β then 1 else 0) :
    RelPair Th T α β := by
  have key : ∀ t : ℤ, (if t ∈ Th then 1 else 0) + (if α ≤ t - 1 ∧ ((t - 1 : ℤ) : WithTop ℤ) < β
      then 1 else 0) = (if t ∈ T then 1 else 0) + (if α ≤ t ∧ (t : WithTop ℤ) < β then 1 else 0) := by
    intro t
    have h1 := card_filter_le_eq Th t
    have h2 := card_filter_le_eq T t
    have h3 := h t
    have h4 := h (t - 1)
    omega
  induction β using WithTop.recTopCoe with
  | top =>
    have hαT : α ∉ T := by
      have := key α
      simp only [WithTop.coe_lt_top, and_true, le_refl, ↓reduceIte] at this
      split_ifs at this <;> omega
    refine ⟨hαT, hαβ, fun t ht => absurd ht WithTop.top_ne_coe, ?_⟩
    rw [filter_ne_top]
    ext x
    have := key x
    simp only [WithTop.coe_lt_top, and_true, Finset.mem_insert] at this ⊢
    by_cases hx : x = α
    · subst hx
      simp only [le_refl, ↓reduceIte] at this
      split_ifs at this <;> simp_all
    · constructor
      · intro hxTh
        right
        by_contra hxT
        simp only [hxTh, hxT, ↓reduceIte] at this
        split_ifs at this <;> omega
      · rintro (rfl | hxT)
        · exact absurd rfl hx
        · by_contra hxTh
          simp only [hxTh, hxT, ↓reduceIte] at this
          split_ifs at this <;> omega
  | coe t =>
    have hαt : α < t := WithTop.coe_lt_coe.1 hαβ
    simp only [WithTop.coe_lt_coe] at key
    have hαT : α ∉ T := by
      have := key α
      simp only [le_refl, hαt, and_self, ↓reduceIte] at this
      split_ifs at this <;> omega
    have htT : t ∈ T := by
      have := key t
      simp only [lt_irrefl, and_false, ↓reduceIte] at this
      split_ifs at this <;> omega
    refine ⟨hαT, hαβ, fun t' ht' => WithTop.coe_inj.1 ht' ▸ htT, ?_⟩
    rw [filter_ne_coe]
    ext x
    have := key x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hx : x = α
    · subst hx
      simp only [true_or, iff_true]
      split_ifs at this <;> omega
    · by_cases hxt : x = t
      · subst hxt
        simp only [hx, false_or, ne_eq, not_true_eq_false, false_and, iff_false]
        intro hxTh
        simp only [hxTh, htT, ↓reduceIte] at this
        split_ifs at this <;> omega
      · simp only [hx, false_or, ne_eq, hxt, not_false_eq_true, true_and]
        constructor
        · intro hxTh
          by_contra hxT
          simp only [hxTh, hxT, ↓reduceIte] at this
          split_ifs at this <;> omega
        · intro hxT
          by_contra hxTh
          simp only [hxTh, hxT, ↓reduceIte] at this
          split_ifs at this <;> omega

/-- A pair is unique: `α` is the element of `T̂ ∖ T`, `β` that of `T ∖ T̂` (or `⊤`). -/
theorem relPair_unique {Th T : Finset ℤ} {α α' : ℤ} {β β' : WithTop ℤ}
    (h : RelPair Th T α β) (h' : RelPair Th T α' β') : α = α' ∧ β = β' := by
  have hc : ∀ v : ℤ, (if α ≤ v ∧ (v : WithTop ℤ) < β then 1 else 0) =
      (if α' ≤ v ∧ (v : WithTop ℤ) < β' then 1 else 0) := by
    intro v
    have h1 := card_filter_of_relPair h v
    have h2 := card_filter_of_relPair h' v
    omega
  have hαβ := h.2.1
  have hαβ' := h'.2.1
  have hαα : α = α' := by
    have e1 := hc α
    have e2 := hc α'
    simp only [le_refl, true_and, hαβ, hαβ'] at e1 e2
    split_ifs at e1 e2 <;> omega
  subst hαα
  refine ⟨rfl, ?_⟩
  induction β using WithTop.recTopCoe with
  | top =>
    induction β' using WithTop.recTopCoe with
    | top => rfl
    | coe t' =>
      have hαt' : α < t' := WithTop.coe_lt_coe.1 hαβ'
      have := hc t'
      simp only [WithTop.coe_lt_top, and_true, lt_irrefl, and_false, ↓reduceIte] at this
      split_ifs at this
      omega
  | coe t =>
    have hαt : α < t := WithTop.coe_lt_coe.1 hαβ
    induction β' using WithTop.recTopCoe with
    | top =>
      have := hc t
      simp only [WithTop.coe_lt_top, and_true, lt_irrefl, and_false, ↓reduceIte] at this
      split_ifs at this
      omega
    | coe t' =>
      have hαt' : α < t' := WithTop.coe_lt_coe.1 hαβ'
      congr 1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hc t
        simp only [WithTop.coe_lt_coe, lt_irrefl, and_false, ↓reduceIte] at this
        split_ifs at this
        omega
      · have := hc t'
        simp only [WithTop.coe_lt_coe, lt_irrefl, and_false, ↓reduceIte] at this
        split_ifs at this
        omega

/-- The inverse set update (deletion phase): `T = T̂ ∖ {α} ∪ {β}` (`β = ⊤`: just erase). -/
theorem eq_of_relPair {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th T α β) :
    (β = ⊤ → T = Th.erase α) ∧ (∀ t : ℤ, β = t → T = insert t (Th.erase α)) := by
  obtain ⟨hα, hαβ, hβ, rfl⟩ := h
  constructor
  · rintro rfl
    rw [filter_ne_top, Finset.erase_insert hα]
  · rintro t rfl
    rw [filter_ne_coe, Finset.erase_insert (by simp [hα]), Finset.insert_erase (hβ t rfl)]

/-! ### `succ` and one patience step -/

theorem succ_spec (T : Finset ℤ) (z : ℤ) :
    (succ T z = ⊤ ∧ ∀ t ∈ T, t < z) ∨
      ∃ s : ℤ, succ T z = s ∧ s ∈ T ∧ z ≤ s ∧ ∀ t ∈ T, z ≤ t → s ≤ t := by
  unfold succ
  by_cases hne : (T.filter (z ≤ ·)).Nonempty
  · right
    refine ⟨_, (Finset.coe_min' hne).symm, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1,
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun t ht hzt => ?_⟩
    exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, hzt⟩)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨by rw [hne]; rfl, fun t ht => ?_⟩
    by_contra h
    have : t ∈ T.filter (z ≤ ·) := Finset.mem_filter.2 ⟨ht, by omega⟩
    rw [hne] at this
    simp at this

theorem succ_eq_coe {T : Finset ℤ} {z s : ℤ} (hs : s ∈ T) (hzs : z ≤ s)
    (hmin : ∀ t ∈ T, z ≤ t → s ≤ t) : succ T z = s := by
  rcases succ_spec T z with ⟨-, h⟩ | ⟨s', h, hs', hzs', hmin'⟩
  · exact absurd (h s hs) (not_lt.2 hzs)
  · rw [h, le_antisymm (hmin' s hs hzs) (hmin s' hs' hzs')]

theorem succ_eq_top {T : Finset ℤ} {z : ℤ} (h : ∀ t ∈ T, t < z) : succ T z = ⊤ := by
  rcases succ_spec T z with ⟨h', -⟩ | ⟨s', -, hs', hzs', -⟩
  · exact h'
  · exact absurd (h s' hs') (not_lt.2 hzs')

theorem phi_of_mem {T : Finset ℤ} {z : ℤ} (hz : z ∈ T) : phi z T = T := by
  have hs : succ T z = z := succ_eq_coe hz le_rfl (fun _ _ h => h)
  unfold phi
  rw [hs, filter_ne_coe, Finset.insert_erase hz]

/-- A patience step that is not a no-op is one pair `(z, succ_T z)`. -/
theorem phi_relPair {T : Finset ℤ} {z : ℤ} (hz : z ∉ T) : RelPair (phi z T) T z (succ T z) := by
  refine ⟨hz, ?_, ?_, rfl⟩
  · rcases succ_spec T z with ⟨h, -⟩ | ⟨s, h, hs, hzs, -⟩
    · rw [h]
      exact WithTop.coe_lt_top z
    · rw [h, WithTop.coe_lt_coe]
      rcases eq_or_lt_of_le hzs with h' | h'
      · exact absurd (h' ▸ hs) hz
      · exact h'
  · intro t ht
    rcases succ_spec T z with ⟨h, -⟩ | ⟨s, h, hs, -, -⟩
    · rw [h] at ht
      exact absurd ht WithTop.top_ne_coe
    · rw [h, WithTop.coe_inj] at ht
      exact ht ▸ hs

theorem card_filter_mono (X : Finset ℤ) {v v' : ℤ} (h : v ≤ v') :
    (X.filter (· ≤ v)).card ≤ (X.filter (· ≤ v')).card :=
  Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩)

/-- An element of `X` in `[z, v]` raises the count from `z − 1` to `v`. -/
theorem card_filter_lt_of_mem (X : Finset ℤ) {z v t : ℤ} (ht : t ∈ X) (hzt : z ≤ t)
    (htv : t ≤ v) : (X.filter (· ≤ z - 1)).card + 1 ≤ (X.filter (· ≤ v)).card := by
  have h1 := card_filter_le_eq X t
  have h2 := card_filter_mono X (show z - 1 ≤ t - 1 by omega)
  have h3 := card_filter_mono X htv
  simp only [ht, ↓reduceIte] at h1
  omega

/-- No element of `X` in `[z, v]`: the count is flat from `z − 1` to `v`. -/
theorem card_filter_eq_of_gap (X : Finset ℤ) {z v : ℤ} (hzv : z ≤ v)
    (h : ∀ t ∈ X, z ≤ t → v < t) : (X.filter (· ≤ v)).card = (X.filter (· ≤ z - 1)).card := by
  congr 1
  apply Finset.filter_congr
  intro x hx
  constructor
  · intro hxv
    by_contra hc
    have := h x hx (by omega)
    omega
  · intro hx'
    omega

/-- The patience side of the profile recurrence (PLAN.md §3, P1 route). -/
theorem card_filter_phi (T : Finset ℤ) (z v : ℤ) :
    ((phi z T).filter (· ≤ v)).card =
      if v < z then (T.filter (· ≤ v)).card
      else max (T.filter (· ≤ v)).card ((T.filter (· ≤ z - 1)).card + 1) := by
  by_cases hz : z ∈ T
  · rw [phi_of_mem hz]
    split_ifs with hv
    · rfl
    · have := card_filter_lt_of_mem T hz le_rfl (not_lt.1 hv)
      omega
  · rw [card_filter_of_relPair (phi_relPair hz) v]
    by_cases hvz : v < z
    · have : ¬ (z ≤ v ∧ (v : WithTop ℤ) < succ T z) := fun h => by omega
      simp only [hvz, this, ↓reduceIte, add_zero]
    · simp only [hvz, ↓reduceIte]
      rcases succ_spec T z with ⟨hs, hall⟩ | ⟨s, hs, hsT, hzs, hmin⟩
      · have hin : z ≤ v ∧ (v : WithTop ℤ) < succ T z :=
          ⟨not_lt.1 hvz, by rw [hs]; exact WithTop.coe_lt_top v⟩
        simp only [hin, and_self, ↓reduceIte]
        have := card_filter_eq_of_gap T (not_lt.1 hvz)
          (fun t ht hzt => absurd (hall t ht) (not_lt.2 hzt))
        omega
      · simp only [hs, WithTop.coe_lt_coe]
        by_cases hvs : v < s
        · simp only [not_lt.1 hvz, hvs, and_self, ↓reduceIte]
          have := card_filter_eq_of_gap T (not_lt.1 hvz)
            (fun t ht hzt => lt_of_lt_of_le hvs (hmin t ht hzt))
          omega
        · simp only [hvs, and_false, ↓reduceIte, add_zero]
          have := card_filter_lt_of_mem T hsT hzs (not_lt.1 hvs)
          omega

theorem patience_append_singleton (l : List ℤ) (z : ℤ) :
    patience (l ++ [z]) = phi z (patience l) := by
  simp [patience, List.foldl_append]

/-! ### P2: one-step stability (Lemma 3.1) -/

/-- Indicator of `[a, b)` with `b ≤ +∞`, in `ℕ`. -/
def pind (a : ℤ) (b : WithTop ℤ) (v : ℤ) : ℕ := if a ≤ v ∧ (v : WithTop ℤ) < b then 1 else 0

/-- `card_filter_phi` in indicator form: a step adds `1` exactly on `[z, succ_X z)`. -/
theorem card_filter_phi' (X : Finset ℤ) (z v : ℤ) :
    ((phi z X).filter (· ≤ v)).card = (X.filter (· ≤ v)).card + pind z (succ X z) v := by
  by_cases hz : z ∈ X
  · have hs : succ X z = z := succ_eq_coe hz le_rfl (fun _ _ h => h)
    have hn : ¬ (z ≤ v ∧ (v : WithTop ℤ) < (z : WithTop ℤ)) :=
      fun h => absurd (WithTop.coe_lt_coe.1 h.2) (by omega)
    rw [phi_of_mem hz, hs, pind]
    simp only [hn, ↓reduceIte, add_zero]
  · exact card_filter_of_relPair (phi_relPair hz) v

theorem relPair_phi_of_pind {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th T α β)
    (z α' : ℤ) (β' : WithTop ℤ) (hαβ' : (α' : WithTop ℤ) < β')
    (hind : ∀ v, pind α β v + pind z (succ Th z) v = pind z (succ T z) v + pind α' β' v) :
    RelPair (phi z Th) (phi z T) α' β' := by
  apply relPair_of_card_filter hαβ'
  intro v
  rw [card_filter_phi', card_filter_phi', card_filter_of_relPair h]
  have := hind v
  change _ + pind α β v + _ = _ + _ + pind α' β' v
  omega

theorem phi_eq_of_pind {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th T α β) (z : ℤ)
    (hind : ∀ v, pind α β v + pind z (succ Th z) v = pind z (succ T z) v) :
    phi z Th = phi z T := by
  apply eq_of_card_filter_le
  intro v
  rw [card_filter_phi', card_filter_phi', card_filter_of_relPair h]
  have := hind v
  change _ + pind α β v + _ = _
  omega

/-- **P2b** (Lemma 3.1, "moreover"). Either the sets coincide after the step
(absorption is then `congrArg`), or the new pair `(α', β')` has `α ≤ α'`,
`β ≤ β'`, and at most one coordinate moved. -/
theorem relPair_phi {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th T α β)
    (z : ℤ) :
    phi z Th = phi z T ∨
      ∃ α' β', RelPair (phi z Th) (phi z T) α' β' ∧ α ≤ α' ∧ β ≤ β' ∧
        (α' = α ∨ β' = β) := by
  have hα := h.1
  have hαβ := h.2.1
  have hβT := h.2.2.1
  have hTh : ∀ t, t ∈ Th ↔ t = α ∨ (t ∈ T ∧ (t : WithTop ℤ) ≠ β) := by
    intro t
    rw [h.2.2.2]
    simp
  have keep : succ Th z = succ T z → phi z Th = phi z T ∨
      ∃ α' β', RelPair (phi z Th) (phi z T) α' β' ∧ α ≤ α' ∧ β ≤ β' ∧ (α' = α ∨ β' = β) := by
    intro hs
    refine Or.inr ⟨α, β, relPair_phi_of_pind h z α β hαβ (fun v => ?_), le_rfl, le_rfl, Or.inl rfl⟩
    rw [hs]
    ring
  rcases succ_spec T z with ⟨hs, hall⟩ | ⟨s, hs, hsT, hzs, hmin⟩
  · by_cases hzα : z ≤ α
    · -- A2 with `s = β = ⊤`: the sets coincide
      have hŝ : succ Th z = α := succ_eq_coe ((hTh α).2 (Or.inl rfl)) hzα (fun t ht hzt => by
        rcases (hTh t).1 ht with rfl | ⟨htT, -⟩
        · exact le_rfl
        · exact absurd (hall t htT) (not_lt.2 hzt))
      left
      apply phi_eq_of_pind h z
      intro v
      rw [hŝ, hs]
      induction β using WithTop.recTopCoe with
      | top =>
        simp only [pind, WithTop.coe_lt_top, and_true, WithTop.coe_lt_coe]
        split_ifs <;> omega
      | coe t =>
        have := hall t (hβT t rfl)
        have := WithTop.coe_lt_coe.1 hαβ
        omega
    · -- `α < z` and nothing of `T` above `z`: `ŝ = ⊤ = s`
      exact keep (by
        rw [hs]
        exact succ_eq_top (fun t ht => by
          rcases (hTh t).1 ht with rfl | ⟨htT, -⟩
          · omega
          · exact hall t htT))
  · by_cases hzα : z ≤ α
    · by_cases hsα : s < α
      · -- A1: `ŝ = s`
        have hsTh : s ∈ Th := (hTh s).2 (Or.inr ⟨hsT, fun h' => by
          rw [← h'] at hαβ
          exact absurd (WithTop.coe_lt_coe.1 hαβ) (by omega)⟩)
        exact keep (by
          rw [hs]
          exact succ_eq_coe hsTh hzs (fun t ht hzt => by
            rcases (hTh t).1 ht with rfl | ⟨htT, -⟩
            · omega
            · exact hmin t htT hzt))
      · have hsα' : α < s := lt_of_le_of_ne (not_lt.1 hsα) (fun h' => hα (h' ▸ hsT))
        have hŝ : succ Th z = α := succ_eq_coe ((hTh α).2 (Or.inl rfl)) hzα (fun t ht hzt => by
          rcases (hTh t).1 ht with rfl | ⟨htT, -⟩
          · exact le_rfl
          · have := hmin t htT hzt
            omega)
        by_cases hsβ : (s : WithTop ℤ) = β
        · -- A2: the sets coincide
          left
          apply phi_eq_of_pind h z
          intro v
          rw [hŝ, hs, ← hsβ]
          simp only [pind, WithTop.coe_lt_coe]
          split_ifs <;> omega
        · -- A3: new pair `(s, β)`
          have hsβ' : (s : WithTop ℤ) < β := by
            induction β using WithTop.recTopCoe with
            | top => exact WithTop.coe_lt_top s
            | coe t =>
              have hαt := WithTop.coe_lt_coe.1 hαβ
              have := hmin t (hβT t rfl) (by omega)
              have : s ≠ t := fun h' => hsβ (by rw [h'])
              exact WithTop.coe_lt_coe.2 (by omega)
          refine Or.inr ⟨s, β, relPair_phi_of_pind h z s β hsβ' (fun v => ?_), hsα'.le, le_rfl,
            Or.inr rfl⟩
          rw [hŝ, hs]
          induction β using WithTop.recTopCoe with
          | top =>
            simp only [pind, WithTop.coe_lt_top, and_true, WithTop.coe_lt_coe]
            split_ifs <;> omega
          | coe t =>
            have := WithTop.coe_lt_coe.1 hsβ'
            simp only [pind, WithTop.coe_lt_coe]
            split_ifs <;> omega
    · push Not at hzα
      by_cases hsβ : (s : WithTop ℤ) = β
      · -- B2 with `β` finite: new pair `(α, succ_T (β + 1))`
        have hαs : α < s := WithTop.coe_lt_coe.1 (hsβ ▸ hαβ)
        have hŝ : succ Th z = succ T (s + 1) := by
          rcases succ_spec T (s + 1) with ⟨hs2, hall2⟩ | ⟨s2, hs2, hs2T, hss2, hmin2⟩
          · rw [hs2]
            exact succ_eq_top (fun t ht => by
              rcases (hTh t).1 ht with rfl | ⟨htT, htβ⟩
              · exact hzα
              · by_contra hc
                have := hmin t htT (by omega)
                have : t ≠ s := fun h' => htβ (by rw [h', hsβ])
                have := hall2 t htT
                omega)
          · rw [hs2]
            refine succ_eq_coe ((hTh s2).2 (Or.inr ⟨hs2T, fun h' => ?_⟩)) (by omega)
              (fun t ht hzt => ?_)
            · rw [← hsβ, WithTop.coe_inj] at h'
              omega
            · rcases (hTh t).1 ht with rfl | ⟨htT, htβ⟩
              · omega
              · have := hmin t htT hzt
                have : t ≠ s := fun h' => htβ (by rw [h', hsβ])
                exact hmin2 t htT (by omega)
        have hαŝ : (α : WithTop ℤ) < succ T (s + 1) ∧ β ≤ succ T (s + 1) := by
          rcases succ_spec T (s + 1) with ⟨hs2, -⟩ | ⟨s2, hs2, -, hss2, -⟩
          · rw [hs2]
            exact ⟨WithTop.coe_lt_top α, le_top⟩
          · rw [hs2, ← hsβ]
            exact ⟨WithTop.coe_lt_coe.2 (by omega), WithTop.coe_le_coe.2 (by omega)⟩
        refine Or.inr ⟨α, succ T (s + 1),
          relPair_phi_of_pind h z α _ hαŝ.1 (fun v => ?_), le_rfl, hαŝ.2, Or.inl rfl⟩
        rw [hŝ, hs, ← hsβ]
        rcases succ_spec T (s + 1) with ⟨hs2, -⟩ | ⟨s2, hs2, -, hss2, -⟩
        · rw [hs2]
          simp only [pind, WithTop.coe_lt_top, and_true, WithTop.coe_lt_coe]
          split_ifs <;> omega
        · rw [hs2]
          simp only [pind, WithTop.coe_lt_coe]
          split_ifs <;> omega
      · -- B1 and C: `ŝ = s`
        have hsTh : s ∈ Th := (hTh s).2 (Or.inr ⟨hsT, hsβ⟩)
        exact keep (by
          rw [hs]
          exact succ_eq_coe hsTh hzs (fun t ht hzt => by
            rcases (hTh t).1 ht with rfl | ⟨htT, -⟩
            · omega
            · exact hmin t htT hzt))

/-- **P2a** (Lemma 3.1, first sentence). `T̂ ≈ T ⇒ Φ_z(T̂) ≈ Φ_z(T)` for every `z`.
Holds for arbitrary finite sets, not only tails sets. -/
theorem rel1_phi {Th T : Finset ℤ} (h : Rel1 Th T) (z : ℤ) : Rel1 (phi z Th) (phi z T) := by
  rcases h with rfl | ⟨α, β, h⟩
  · exact Or.inl rfl
  · rcases relPair_phi h z with h' | ⟨α', β', h', -⟩
    · exact Or.inl h'
    · exact Or.inr ⟨α', β', h'⟩

end DynLIS
