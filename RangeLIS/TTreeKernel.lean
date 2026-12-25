import RangeLIS.TTreeDefs
import RangeLIS.Transpose
import RangeLIS.Monge
import RangeLIS.Fold
import RangeLIS.Kernel
import RangeLIS.KTreeRun

/-!
# Theorem TT, the query: the capped position kernel answers by one window count

Definitions in `RangeLIS/TTreeDefs.lean` (layer 1: `inPos`, `posC`, `ttRho`, `ttCount`).

* `posC_eq_capWin` (**the transposition, one dimension**): the position-window matrix of a
  position-sorted point list `D` is R4's key-window matrix `capWin` of the transposed list
  `tpts D` (the positions of `D` in key order, as points `(index, position)`), read at the
  key thresholds `pk a = (a − 1, 0)`. Proved from Q6a (`winD_eq_transpose`).
* `posC_kwin`: `posC τ D` satisfies `KWin` (empty windows, unit steps, Monge by
  `capWin_monge` on `tpts D`), so R4's kernel facts F2–F4 (`Kernel.lean`) hold for it.
* `tt_query_identity` (**goal 1**): `#{i ∈ [l, r] : ρ_τ(i) > r} = min(LIS(A[l..r]), τ)` for every
  array (duplicates and absent cells allowed), every `τ`, every `l` and every `r < n`; both
  sides are 0 for `l > r` (`tt_query_empty`). The hypothesis `r < n` is needed: positions
  beyond the array have no grid index (`Smoke/ttree_stmts.py`, mutant `r = n`).
-/

namespace RangeLIS

/-! ### Position-sorted lists -/

theorem pos_eq_of_mem_iff {l₁ l₂ : List Pt} (h₁ : l₁.Pairwise (fun x y => x.1 < y.1))
    (h₂ : l₂.Pairwise (fun x y => x.1 < y.1)) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  (sublist_of_subset_sorted h₂ h₁ fun x hx => (h x).1 hx).antisymm
    (sublist_of_subset_sorted h₁ h₂ fun x hx => (h x).2 hx)

theorem lis_nil : lis [] = 0 := rfl

/-- `L.filter Q` is a sublist of `L.filter P` when `Q → P`. -/
theorem filter_sublist_of_imp {α : Type*} (L : List α) {P Q : α → Bool}
    (h : ∀ x, Q x = true → P x = true) : (L.filter Q).Sublist (L.filter P) := by
  have e : L.filter Q = (L.filter P).filter Q := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by
      cases hq : Q x
      · simp
      · simp [h x hq]
  rw [e]; exact List.filter_sublist

/-- Removing points can lower the LIS by at most the number removed. -/
theorem lis_le_filter_add (L : List Pt) (p : Pt → Bool) :
    lis (L.map Prod.snd) ≤ lis ((L.filter p).map Prod.snd) + (L.filter (fun x => !p x)).length := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (L.map Prod.snd)
  obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
  have hcp : ((c.filter p).map Prod.snd).Pairwise (· < ·) :=
    List.pairwise_map.2 ((List.pairwise_map.1 hinc).sublist List.filter_sublist)
  have h1 : (c.filter p).length ≤ lis ((L.filter p).map Prod.snd) := by
    simpa using le_lis ((hc.filter p).map Prod.snd) hcp
  have h2 : (c.filter (fun x => !p x)).length ≤ (L.filter (fun x => !p x)).length :=
    (hc.filter _).length_le
  have h3 : c.length = (c.filter p).length + (c.filter (fun x => !p x)).length :=
    List.length_eq_length_filter_add p
  simp only [List.length_map] at hlen
  omega

/-- The two filters differ by points at one position: at most one point (position-sorted). -/
theorem filter_one_pos {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (q : Pt → Bool)
    (hq : ∀ x ∈ D, ∀ y ∈ D, q x = true → q y = true → x.1 = y.1) :
    (D.filter q).length ≤ 1 := by
  have hP : (D.filter q).Pairwise (fun x y => x.1 < y.1) := hD.filter q
  rcases hl : D.filter q with _ | ⟨x, _ | ⟨y, L⟩⟩
  · simp
  · simp
  · exfalso
    rw [hl] at hP
    have hxy := (List.pairwise_cons.1 hP).1 y (by simp)
    have hx : x ∈ D.filter q := by rw [hl]; simp
    have hy : y ∈ D.filter q := by rw [hl]; simp
    rw [List.mem_filter] at hx hy
    have := hq x hx.1 y hy.1 hx.2 hy.2
    omega

/-- A unit step of the position window: `Q → P`, and the points in `P` but not in `Q` share one
position. -/
theorem lis_step {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (P Q : Pt → Bool)
    (hQP : ∀ x, Q x = true → P x = true)
    (hone : ∀ x ∈ D, ∀ y ∈ D, P x = true → Q x = false → P y = true → Q y = false → x.1 = y.1) :
    lis ((D.filter Q).map Prod.snd) ≤ lis ((D.filter P).map Prod.snd) ∧
      lis ((D.filter P).map Prod.snd) ≤ lis ((D.filter Q).map Prod.snd) + 1 := by
  refine ⟨lis_mono ((filter_sublist_of_imp D hQP).map _), ?_⟩
  have h := lis_le_filter_add (D.filter P) Q
  have e : (D.filter P).filter Q = D.filter Q := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by
      cases hq : Q x
      · simp
      · simp [hQP x hq]
  rw [e] at h
  have h1 : ((D.filter P).filter (fun x => !Q x)).length ≤ 1 := by
    rw [List.filter_filter]
    refine filter_one_pos hD _ fun x hx y hy h1 h2 => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    exact hone x hx y hy h1.2 h1.1 h2.2 h2.1
  omega

/-! ### The transposition: positions in key order as a point list -/

/-- `(j, L[0]), (j+1, L[1]), …`. -/
def tptsAux : ℕ → List ℤ → List Pt
  | _, [] => []
  | j, p :: L => (j, p) :: tptsAux (j + 1) L

/-- The transposed point list: the positions of `D` in key order, as points `(index, position)`. -/
def tpts (D : List Pt) : List Pt := tptsAux 0 ((keySort D).map (fun q => (q.1 : ℤ)))

/-- The key threshold "before position `a`": `(a − 1, 0)`. -/
def pk (a : ℕ) : WithBot Key := ((toLex ((a : ℤ) - 1, (0 : ℤ)) : Key) : WithBot Key)

theorem tptsAux_ge : ∀ (j : ℕ) (L : List ℤ), ∀ x ∈ tptsAux j L, j ≤ x.1
  | _, [] => by simp [tptsAux]
  | j, p :: L => by
    intro x hx
    simp only [tptsAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := tptsAux_ge (j + 1) L x hx; omega

theorem tptsAux_pairwise : ∀ (j : ℕ) (L : List ℤ), (tptsAux j L).Pairwise (fun x y => x.1 < y.1)
  | _, [] => by simp [tptsAux]
  | j, p :: L => by
    simp only [tptsAux]
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, tptsAux_pairwise (j + 1) L⟩
    have := tptsAux_ge (j + 1) L y hy; simp only; omega

theorem tptsAux_filter_map (Q : ℤ → Bool) : ∀ (j : ℕ) (L : List ℤ),
    ((tptsAux j L).filter (fun x => Q x.2)).map Prod.snd = L.filter Q
  | _, [] => by simp [tptsAux]
  | j, p :: L => by
    simp only [tptsAux, List.filter_cons]
    split_ifs <;> simp [tptsAux_filter_map Q (j + 1) L]

theorem tpts_pairwise (D : List Pt) : (tpts D).Pairwise (fun x y => x.1 < y.1) :=
  tptsAux_pairwise 0 _

theorem pk_mono {a b : ℕ} (h : a ≤ b) : pk a ≤ pk b := by
  unfold pk
  refine WithBot.coe_le_coe.2 ?_
  rw [Prod.Lex.toLex_le_toLex]
  rcases Nat.lt_or_ge a b with h' | h'
  · exact Or.inl (by simp only; omega)
  · exact Or.inr ⟨by simp only; omega, le_rfl⟩

/-- The key window `(pk a, pk b]` holds the transposed point `(j, p)` iff `a ≤ p < b`. -/
theorem inWin_pk (a b : ℕ) (x : Pt) :
    inWin (pk a) (pk b) x = decide ((a : ℤ) ≤ x.2 ∧ x.2 < b) := by
  unfold inWin pk key
  have h1 : ((toLex ((a : ℤ) - 1, (0 : ℤ)) : Key) : WithBot Key) <
      ((toLex (x.2, -(x.1 : ℤ)) : Key) : WithBot Key) ↔ (a : ℤ) ≤ x.2 := by
    rw [WithBot.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · simp only at h; omega
      · simp only at h h'; omega
    · intro h; exact Or.inl (by simp only; omega)
  have h2 : ((toLex (x.2, -(x.1 : ℤ)) : Key) : WithBot Key) ≤
      ((toLex ((b : ℤ) - 1, (0 : ℤ)) : Key) : WithBot Key) ↔ x.2 < b := by
    rw [WithBot.coe_le_coe, Prod.Lex.toLex_le_toLex]
    constructor
    · rintro (h | ⟨h, -⟩)
      · simp only at h; omega
      · simp only at h; omega
    · intro h
      rcases lt_or_eq_of_le (show x.2 ≤ (b : ℤ) - 1 by omega) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', by simp only; omega⟩
  simp only [h1, h2]

/-- Key-sorting commutes with filtering. -/
theorem keySort_filter (D : List Pt) (P : Pt → Bool) :
    (keySort D).filter P = keySort (D.filter P) := by
  have : Std.Antisymm (fun p q : Pt => key p ≤ key q) :=
    ⟨fun _ _ h₁ h₂ => key_inj (le_antisymm h₁ h₂)⟩
  refine List.Perm.eq_of_pairwise' ((keySort_sorted D).filter P) (keySort_sorted _) ?_
  exact ((List.perm_insertionSort _ D).filter P).trans (List.perm_insertionSort _ _).symm

theorem le_foldr_max_bot {α : Type*} [LinearOrder α] [OrderBot α] {L : List α} {x : α}
    (h : x ∈ L) : x ≤ L.foldr max ⊥ := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The transposition core**: on a position-sorted list, the LIS of the values of the points
selected by `P` equals the LIS of their positions taken in key order. -/
theorem lis_keySort_filter {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (P : Pt → Bool) :
    lis (((keySort D).filter P).map (fun q => (q.1 : ℤ))) = lis ((D.filter P).map Prod.snd) := by
  rw [keySort_filter]
  set E := D.filter P
  have hE : E.Pairwise (fun x y => x.1 < y.1) := hD.filter P
  set top := (E.map (fun q => (key q : WithBot Key))).foldr max ⊥
  have htop : ∀ q ∈ E, (key q : WithBot Key) ≤ top := fun q hq =>
    le_foldr_max_bot (List.mem_map_of_mem hq)
  have h := winD_eq_transpose E hE ⊥ top
  rw [winD_bot_of_le E top htop] at h
  have hall : (keySort E).filter (inWin ⊥ top) = keySort E := by
    refine List.filter_eq_self.2 fun q hq => ?_
    have hq' : q ∈ E := (List.perm_insertionSort _ E).subset hq
    simp [inWin, htop q hq', WithBot.bot_lt_coe]
  rw [h, hall]

/-- **The transposition, one dimension.** The position-window matrix of a position-sorted list
is R4's capped key-window matrix of the transposed list, at the thresholds `pk`. -/
theorem posC_eq_capWin (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (a b : ℕ) :
    posC τ D a b = capWin τ (tpts D) (pk a) (pk b) := by
  unfold posC capWin winD tpts
  congr 1
  rw [← lis_keySort_filter hD]
  congr 1
  rw [List.filter_congr (fun x _ => inWin_pk a b x),
    tptsAux_filter_map (fun p => decide ((a : ℤ) ≤ p ∧ p < b)), List.filter_map]
  congr 2
  funext q
  simp [inPos]

/-- **`posC` is a window matrix in the sense of `KWin`** (for any grid size). -/
theorem posC_kwin (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (N : ℕ) :
    KWin N (posC τ D) := by
  refine ⟨fun a _ => ?_, fun a b hab _ => ?_, fun a b hab _ => ?_, fun a a' b b' h1 h2 h3 _ => ?_⟩
  · have : D.filter (inPos a a) = [] := List.filter_eq_nil_iff.2 fun p _ => by
      simp only [inPos, decide_eq_true_eq, not_and, not_lt]; omega
    simp [posC, this, lis_nil]
  · have h := lis_step hD (inPos a (b + 1)) (inPos a b)
      (fun x hx => by simp only [inPos, decide_eq_true_eq] at hx ⊢; omega)
      (fun x _ y _ h1 h2 h3 h4 => by
        simp only [inPos, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4; omega)
    unfold posC; constructor <;> omega
  · have h := lis_step hD (inPos a b) (inPos (a + 1) b)
      (fun x hx => by simp only [inPos, decide_eq_true_eq] at hx ⊢; omega)
      (fun x _ y _ h1 h2 h3 h4 => by
        simp only [inPos, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4; omega)
    unfold posC; constructor <;> omega
  · simp only [posC_eq_capWin τ hD]
    exact capWin_monge τ (tpts D) (tpts_pairwise D) _ _ _ _ (pk_mono h1) (pk_mono h2) (pk_mono h3)

/-! ### The query identity -/

theorem filter_inPos_pts (A : Arr) {l r : ℕ} (hr : r < A.length) :
    (pts A 0 (A.length - 1)).filter (inPos l (r + 1)) = pts A l r := by
  refine pos_eq_of_mem_iff ((pts_pairwise _ _ _).filter _) (pts_pairwise _ _ _) fun x => ?_
  rw [List.mem_filter, kt_mem_pts, kt_mem_pts]
  simp only [inPos, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, -, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨Nat.zero_le _, by omega, h3⟩, h1, by omega⟩

theorem rangeLis_empty (A : Arr) {l r : ℕ} (h : r < l) : rangeLis A l r = 0 := by
  unfold rangeLis seg
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

/-- The window `(l, r+1]` of the whole array's position matrix is `min(LIS(A[l..r]), τ)`. -/
theorem posC_root (τ : ℕ) (A : Arr) {l r : ℕ} (_hlr : l ≤ r) (hr : r < A.length) :
    posC τ (pts A 0 (A.length - 1)) l (r + 1) = min (rangeLis A l r) τ := by
  unfold posC
  rw [filter_inPos_pts A hr, rangeLis_eq_pts]

/-- **Goal 1, `tt_query_identity`.** For every array (duplicates, absent cells), every cap `τ`
and every `l`, `r < n`: `#{i ∈ [l, r] : ρ_τ(i) > r} = min(LIS(A[l..r]), τ)`. -/
theorem tt_query_identity (τ : ℕ) (A : Arr) (l r : ℕ) (hr : r < A.length) :
    ttCount (ttRho τ A) l r = min (rangeLis A l r) τ := by
  rcases Nat.lt_or_ge r l with hlr | hlr
  · rw [rangeLis_empty A hlr]
    unfold ttCount
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  have hC : KWin A.length (posC τ (pts A 0 (A.length - 1))) := posC_kwin τ (pts_pairwise _ _ _) _
  rw [← posC_root τ A hlr hr, kernel_rows hC (by omega) (by omega)]
  unfold ttCount ttRho
  refine Finset.card_bij (fun i _ => i + 1) (fun i hi => ?_) (fun i _ j _ h => by omega)
    (fun s hs => ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hs ⊢
    exact ⟨s - 1, ⟨⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel (by omega)]; omega⟩, by omega⟩

/-- For `l > r` the count is 0 (and so is the range LIS). -/
theorem tt_query_empty (rho : ℕ → ℕ) {l r : ℕ} (h : r < l) : ttCount rho l r = 0 := by
  unfold ttCount
  rw [Finset.Icc_eq_empty (by omega)]
  simp

end RangeLIS
