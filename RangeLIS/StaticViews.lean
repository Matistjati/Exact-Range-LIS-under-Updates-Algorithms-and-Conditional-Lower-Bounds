import RangeLIS.StaticDefs

/-!
# Views and the (min,+) product: counting facts

Blueprint: `research/2026-11-14-static-range-lis/BLUEPRINT_1.md` §P0–§P4. Proof package **A**.
No hypothesis on the views unless stated: `mp_split` holds for arbitrary lists.
-/

namespace RangeLIS

/-- `K` is the transpose of `R`: the same points, listed by column. -/
def Transp (R K : View) : Prop := ∀ r c, (r, some c) ∈ R ↔ (c, some r) ∈ K

/-! ### Auxiliary lemmas (proof-only; namespace `SV`, simp attributes local to this file) -/

namespace SV

theorem oLt_some (c k : ℕ) : oLt (some c) k = decide (c < k) := rfl
theorem oLt_none (k : ℕ) : oLt none k = false := rfl
theorem oGe_some (r i : ℕ) : oGe (some r) i = decide (i ≤ r) := rfl
theorem oGe_none (i : ℕ) : oGe none i = false := rfl

attribute [local simp] oLt_some oLt_none oGe_some oGe_none

theorem filter_len_split {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length =
      ((l.filter q).filter p).length + ((l.filter (fun e => !q e)).filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hq : q a <;> by_cases hp : p a <;> simp [hq, hp, ih] <;> omega

theorem rsum_split (A : View) (h i j : ℕ) :
    rsum A i j =
      rsum (A.filter (fun e => oLt e.2 h)) i j + rsum (A.filter (fun e => !oLt e.2 h)) i j :=
  filter_len_split A _ (fun e => oLt e.2 h)

theorem csum_split (B : View) (h j k : ℕ) :
    csum B j k =
      csum (B.filter (fun e => !oGe e.2 h)) j k + csum (B.filter (fun e => oGe e.2 h)) j k := by
  have := filter_len_split B (fun e => decide (e.1 < k) && oGe e.2 j) (fun e => oGe e.2 h)
  simp only [csum]; omega

theorem rsum_hi_low {A : View} {h i j : ℕ} (hj : j ≤ h) :
    rsum (A.filter (fun e => !oLt e.2 h)) i j = 0 := by
  simp only [rsum, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_filter]
  rintro ⟨r, o⟩ ⟨_, ho⟩
  cases o with
  | none => simp
  | some c => simp at ho ⊢; omega

theorem csum_hi_low {B : View} {h j k : ℕ} (hj : j ≤ h) :
    csum (B.filter (fun e => oGe e.2 h)) j k =
      ((B.filter (fun e => oGe e.2 h)).filter (fun e => decide (e.1 < k))).length := by
  simp only [csum]
  congr 1
  apply List.filter_congr
  rintro ⟨c, o⟩ he
  rw [List.mem_filter] at he
  cases o with
  | none => simp at he
  | some r => simp at he ⊢; omega

theorem rsum_lo_high {A : View} {h i j : ℕ} (hj : h ≤ j) :
    rsum (A.filter (fun e => oLt e.2 h)) i j =
      ((A.filter (fun e => oLt e.2 h)).filter (fun e => decide (i ≤ e.1))).length := by
  simp only [rsum]
  congr 1
  apply List.filter_congr
  rintro ⟨r, o⟩ he
  rw [List.mem_filter] at he
  cases o with
  | none => simp at he
  | some c => simp at he ⊢; omega

theorem csum_lo_high {B : View} {h j k : ℕ} (hj : h ≤ j) :
    csum (B.filter (fun e => !oGe e.2 h)) j k = 0 := by
  simp only [csum, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_filter]
  rintro ⟨c, o⟩ ⟨_, ho⟩
  cases o with
  | none => simp
  | some r => simp at ho ⊢; omega

theorem exists_above (B : View) : ∃ j, ∀ e ∈ B, oGe e.2 j = false := by
  induction B with
  | nil => exact ⟨0, by simp⟩
  | cons e B ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨max j (e.2.getD 0 + 1), ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨_, o⟩ := x
      cases o <;> simp
    · have := hj x hx
      obtain ⟨_, o⟩ := x
      cases o <;> simp_all

theorem oLt_eq_any (o : Option ℕ) (k : ℕ) : oLt o k = o.any (fun c => decide (c < k)) := by
  cases o <;> rfl

theorem oGe_eq_any (o : Option ℕ) (i : ℕ) : oGe o i = o.any (fun r => decide (i ≤ r)) := by
  cases o <;> rfl

theorem length_le_one_of_nodup_const {l : List ℕ} {lo : ℕ} (hn : l.Nodup) (hl : ∀ x ∈ l, x = lo) :
    l.length ≤ 1 := by
  match l, hn, hl with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hn, hl =>
    have hx := hl x (by simp)
    have hy := hl y (by simp)
    simp [hx, hy] at hn

/-- With at most one entry that has a partner, counting entries with a partner and a label
property reads the first such entry. -/
theorem filter_isSome_firstSome (V : View) (p : ℕ → Bool) (hV : (V.filterMap Prod.snd).length ≤ 1) :
    (V.filter (fun e => p e.1 && e.2.isSome)).length = if (firstSome V).any p then 1 else 0 := by
  induction V with
  | nil => simp [firstSome]
  | cons e V ih =>
    obtain ⟨x, o⟩ := e
    cases o with
    | none =>
      have hV' : (V.filterMap Prod.snd).length ≤ 1 := by simpa using hV
      have : firstSome ((x, none) :: V) = firstSome V := by simp [firstSome]
      simpa [List.filter_cons, this] using ih hV'
    | some c =>
      have e : ((x, some c) :: V).filterMap Prod.snd = c :: V.filterMap Prod.snd := rfl
      rw [e, List.length_cons] at hV
      have h0 : V.filterMap Prod.snd = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [List.filterMap_eq_nil_iff] at h0
      have hf : firstSome ((x, some c) :: V) = some x := by simp [firstSome]
      rw [hf, List.filter_cons]
      have hnil : V.filter (fun e => p e.1 && e.2.isSome) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha; simp [h0 a ha]
      cases hp : p x <;> simp [hp, hnil]




/-- Points of a row view, as `(row, col)` pairs. -/
def ptsR (R : View) : List (ℕ × ℕ) := R.filterMap (fun e => e.2.map (fun c => (e.1, c)))

/-- Points of a col view, as `(row, col)` pairs. -/
def ptsK (K : View) : List (ℕ × ℕ) := K.filterMap (fun e => e.2.map (fun r => (r, e.1)))

/-- Points with `row ≥ i`, `col < k`. -/
def cntQ (P : List (ℕ × ℕ)) (i k : ℕ) : ℕ :=
  P.countP (fun p => decide (i ≤ p.1) && decide (p.2 < k))

theorem rsum_eq_cntQ (R : View) (i k : ℕ) : rsum R i k = cntQ (ptsR R) i k := by
  induction R with
  | nil => simp [rsum, cntQ, ptsR]
  | cons e R ih =>
    obtain ⟨r, o⟩ := e
    cases o with
    | none => simpa [rsum, cntQ, ptsR, List.filter_cons] using ih
    | some c =>
      simp only [rsum, cntQ, ptsR] at ih ⊢
      simp only [List.filter_cons, List.filterMap_cons, Option.map_some, List.countP_cons, oLt_some]
      by_cases h1 : i ≤ r <;> by_cases h2 : c < k <;> simp [h1, h2, ih]

theorem csum_eq_cntQ (K : View) (i k : ℕ) : csum K i k = cntQ (ptsK K) i k := by
  induction K with
  | nil => simp [csum, cntQ, ptsK]
  | cons e K ih =>
    obtain ⟨c, o⟩ := e
    cases o with
    | none => simpa [csum, cntQ, ptsK, List.filter_cons] using ih
    | some r =>
      simp only [csum, cntQ, ptsK] at ih ⊢
      simp only [List.filter_cons, List.filterMap_cons, Option.map_some, List.countP_cons, oGe_some]
      by_cases h1 : i ≤ r <;> by_cases h2 : c < k <;> simp [h1, h2, ih]

theorem count_eq_cntQ (P : List (ℕ × ℕ)) (r c : ℕ) :
    (P.count (r, c) : ℤ) = (cntQ P r (c + 1) : ℤ) - cntQ P (r + 1) (c + 1) - cntQ P r c
      + cntQ P (r + 1) c := by
  induction P with
  | nil => simp [cntQ]
  | cons p P ih =>
    obtain ⟨x, y⟩ := p
    simp only [cntQ] at ih ⊢
    simp only [List.countP_cons, List.count_cons, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Prod.mk.injEq]
    push_cast
    split_ifs <;> omega

theorem mem_ptsR {R : View} {r c : ℕ} : (r, c) ∈ ptsR R ↔ (r, some c) ∈ R := by
  simp only [ptsR, List.mem_filterMap]
  constructor
  · rintro ⟨⟨r', o⟩, h, ho⟩
    cases o with
    | none => simp at ho
    | some c' => simp at ho; obtain ⟨rfl, rfl⟩ := ho; exact h
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_ptsK {K : View} {r c : ℕ} : (r, c) ∈ ptsK K ↔ (c, some r) ∈ K := by
  simp only [ptsK, List.mem_filterMap]
  constructor
  · rintro ⟨⟨c', o⟩, h, ho⟩
    cases o with
    | none => simp at ho
    | some r' => simp at ho; obtain ⟨rfl, rfl⟩ := ho; exact h
  · intro h; exact ⟨_, h, rfl⟩

theorem nodup_ptsR {R : View} (hR : (R.map Prod.fst).Pairwise (· < ·)) : (ptsR R).Nodup := by
  rw [List.pairwise_map] at hR
  refine List.Pairwise.filterMap _ ?_ hR
  rintro ⟨a, oa⟩ ⟨b, ob⟩ hab p hp q hq
  cases oa <;> cases ob <;> simp at hp hq
  subst hp hq; simp at hab ⊢; omega

theorem nodup_ptsK {K : View} (hK : (K.map Prod.fst).Pairwise (· < ·)) : (ptsK K).Nodup := by
  rw [List.pairwise_map] at hK
  refine List.Pairwise.filterMap _ ?_ hK
  rintro ⟨a, oa⟩ ⟨b, ob⟩ hab p hp q hq
  cases oa <;> cases ob <;> simp at hp hq
  subst hp hq; simp at hab ⊢; omega

theorem transp_of_sums_gen {R K : View} (h : ∀ i k, rsum R i k = csum K i k) : Transp R K := by
  intro r c
  have hc : (ptsR R).count (r, c) = (ptsK K).count (r, c) := by
    have h1 := count_eq_cntQ (ptsR R) r c
    have h2 := count_eq_cntQ (ptsK K) r c
    simp only [← rsum_eq_cntQ, ← csum_eq_cntQ, h] at h1 h2
    omega
  rw [← mem_ptsR, ← mem_ptsK, ← List.count_pos_iff, ← List.count_pos_iff, hc]

theorem sums_of_transp_gen {R K : View} (hR : (R.map Prod.fst).Pairwise (· < ·))
    (hK : (K.map Prod.fst).Pairwise (· < ·)) (h : Transp R K) (i k : ℕ) :
    rsum R i k = csum K i k := by
  rw [rsum_eq_cntQ, csum_eq_cntQ, cntQ, cntQ]
  apply List.Perm.countP_eq
  rw [List.perm_ext_iff_of_nodup (nodup_ptsR hR) (nodup_ptsK hK)]
  rintro ⟨r, c⟩
  rw [mem_ptsR, mem_ptsK]
  exact h r c

end SV

open SV

attribute [local simp] SV.oLt_some SV.oLt_none SV.oGe_some SV.oGe_none

/-- P0. The (min,+) value is unique. -/
theorem minPlusAt_unique {A B : View} {i k v w : ℕ} (hv : MinPlusAt A B i k v)
    (hw : MinPlusAt A B i k w) : v = w := by
  obtain ⟨hv1, j, hj⟩ := hv
  obtain ⟨hw1, j', hj'⟩ := hw
  have := hv1 j'
  have := hw1 j
  omega

/-- P1 (`mp_split`). Splitting the middle index at `h`: the product is the minimum of the lo
product plus the hi columns `< k`, and the hi product plus the lo rows `≥ i`. Arbitrary lists. -/
theorem mp_split (A B : View) (h i k vlo vhi : ℕ)
    (hlo : MinPlusAt (A.filter (fun e => oLt e.2 h)) (B.filter (fun e => !oGe e.2 h)) i k vlo)
    (hhi : MinPlusAt (A.filter (fun e => !oLt e.2 h)) (B.filter (fun e => oGe e.2 h)) i k vhi) :
    MinPlusAt A B i k
      (min (vlo + ((B.filter (fun e => oGe e.2 h)).filter (fun e => decide (e.1 < k))).length)
        (vhi + ((A.filter (fun e => oLt e.2 h)).filter (fun e => decide (i ≤ e.1))).length)) := by
  obtain ⟨hlo1, j0, hj0⟩ := hlo
  obtain ⟨hhi1, j1, hj1⟩ := hhi
  -- value of the objective below and above `h`
  have below : ∀ j, j ≤ h → rsum A i j + csum B j k =
      rsum (A.filter (fun e => oLt e.2 h)) i j + csum (B.filter (fun e => !oGe e.2 h)) j k +
        ((B.filter (fun e => oGe e.2 h)).filter (fun e => decide (e.1 < k))).length := by
    intro j hj
    rw [rsum_split A h i j, csum_split B h j k, rsum_hi_low hj, csum_hi_low hj]; omega
  have above : ∀ j, h ≤ j → rsum A i j + csum B j k =
      rsum (A.filter (fun e => !oLt e.2 h)) i j + csum (B.filter (fun e => oGe e.2 h)) j k +
        ((A.filter (fun e => oLt e.2 h)).filter (fun e => decide (i ≤ e.1))).length := by
    intro j hj
    rw [rsum_split A h i j, csum_split B h j k, rsum_lo_high hj, csum_lo_high hj]; omega
  refine ⟨fun j => ?_, ?_⟩
  · rcases Nat.le_total j h with hj | hj
    · have := below j hj; have := hlo1 j; omega
    · have := above j hj; have := hhi1 j; omega
  · have e0 : ∃ j, rsum A i j + csum B j k =
        vlo + ((B.filter (fun e => oGe e.2 h)).filter (fun e => decide (e.1 < k))).length := by
      rcases Nat.le_total j0 h with hj | hj
      · exact ⟨j0, by rw [below j0 hj]; omega⟩
      · refine ⟨h, ?_⟩
        rw [below h le_rfl, csum_lo_high le_rfl, rsum_lo_high le_rfl]
        rw [rsum_lo_high hj, csum_lo_high hj] at hj0
        omega
    have e1 : ∃ j, rsum A i j + csum B j k =
        vhi + ((A.filter (fun e => oLt e.2 h)).filter (fun e => decide (i ≤ e.1))).length := by
      rcases Nat.le_total h j1 with hj | hj
      · exact ⟨j1, by rw [above j1 hj]; omega⟩
      · refine ⟨h, ?_⟩
        rw [above h le_rfl, rsum_hi_low le_rfl, csum_hi_low le_rfl]
        rw [rsum_hi_low hj, csum_hi_low hj] at hj1
        omega
    obtain ⟨a, ha⟩ := e0
    obtain ⟨b, hb⟩ := e1
    rcases le_total
      (vlo + ((B.filter (fun e => oGe e.2 h)).filter (fun e => decide (e.1 < k))).length)
      (vhi + ((A.filter (fun e => oLt e.2 h)).filter (fun e => decide (i ≤ e.1))).length)
      with hm | hm
    · exact ⟨a, by rw [min_eq_left hm, ha]⟩
    · exact ⟨b, by rw [min_eq_right hm, hb]⟩

/-- P3. No rows: the product is 0. -/
theorem mp_nil_left (B : View) (i k : ℕ) : MinPlusAt [] B i k 0 := by
  obtain ⟨j, hj⟩ := exists_above B
  refine ⟨fun _ => Nat.zero_le _, j, ?_⟩
  simp only [rsum, csum, List.filter_nil, List.length_nil, zero_add]
  symm
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he; simp [hj e he]

/-- P3. No columns: the product is 0. -/
theorem mp_nil_right (A : View) (i k : ℕ) : MinPlusAt A [] i k 0 := by
  refine ⟨fun _ => Nat.zero_le _, 0, ?_⟩
  simp only [rsum, csum, List.filter_nil, List.length_nil, add_zero]
  symm
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rintro ⟨_, o⟩ _; cases o <;> simp

/-- P3. A view without points has zero sums. -/
theorem rsum_blank (V : View) (i k : ℕ) : rsum (blank V) i k = 0 ∧ csum (blank V) i k = 0 := by
  simp [rsum, csum, blank, List.filter_map]

/-- P2 (`mp_base`). One middle index: at most one point on each side, and the product is the
point (row of `A`'s point, column of `B`'s point) if both exist. -/
theorem mp_base (A B : View) (lo i k : ℕ)
    (hA : ∀ x ∈ A.filterMap Prod.snd, x = lo) (hB : ∀ x ∈ B.filterMap Prod.snd, x = lo)
    (nA : (A.filterMap Prod.snd).Nodup) (nB : (B.filterMap Prod.snd).Nodup) :
    MinPlusAt A B i k (rsum (A.map (fun e => (e.1, e.2.bind (fun _ => firstSome B)))) i k) ∧
    MinPlusAt A B i k (csum (B.map (fun e => (e.1, e.2.bind (fun _ => firstSome A)))) i k) := by
  have lA := length_le_one_of_nodup_const nA hA
  have lB := length_le_one_of_nodup_const nB hB
  -- `a`: A's point has row ≥ i; `b`: B's point has column < k
  obtain ⟨a, ha_def⟩ : ∃ a, a = (A.filter (fun e => decide (i ≤ e.1) && e.2.isSome)).length :=
    ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = (B.filter (fun e => decide (e.1 < k) && e.2.isSome)).length :=
    ⟨_, rfl⟩
  have ha : a = if oGe (firstSome A) i then 1 else 0 := by
    rw [ha_def, oGe_eq_any]; exact filter_isSome_firstSome A (fun r => decide (i ≤ r)) lA
  have hb : b = if oLt (firstSome B) k then 1 else 0 := by
    rw [hb_def, oLt_eq_any]; exact filter_isSome_firstSome B (fun c => decide (c < k)) lB
  have memA : ∀ e ∈ A, ∀ x, e.2 = some x → x = lo := fun e he x hx =>
    hA x (List.mem_filterMap.2 ⟨e, he, hx⟩)
  have memB : ∀ e ∈ B, ∀ x, e.2 = some x → x = lo := fun e he x hx =>
    hB x (List.mem_filterMap.2 ⟨e, he, hx⟩)
  have rA : ∀ j, rsum A i j = if lo < j then a else 0 := by
    intro j
    simp only [rsum, ha_def]
    split_ifs with hj
    · congr 1; apply List.filter_congr
      rintro ⟨r, o⟩ he; cases o with
      | none => simp
      | some x => have := memA _ he x rfl; subst this; simp [hj]
    · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      rintro ⟨r, o⟩ he; cases o with
      | none => simp
      | some x => have := memA _ he x rfl; subst this; simp; omega
  have cB : ∀ j, csum B j k = if j ≤ lo then b else 0 := by
    intro j
    simp only [csum, hb_def]
    split_ifs with hj
    · congr 1; apply List.filter_congr
      rintro ⟨r, o⟩ he; cases o with
      | none => simp
      | some x => have := memB _ he x rfl; subst this; simp [hj]
    · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      rintro ⟨r, o⟩ he; cases o with
      | none => simp
      | some x => have := memB _ he x rfl; subst this; simp; omega
  have hmin : MinPlusAt A B i k (min a b) := by
    refine ⟨fun j => ?_, ?_⟩
    · rw [rA, cB]; split_ifs <;> omega
    · rcases le_total a b with hab | hab
      · refine ⟨lo + 1, ?_⟩
        rw [rA, cB]
        simp only [show lo < lo + 1 by omega, show ¬ lo + 1 ≤ lo by omega, ↓reduceIte]
        omega
      · refine ⟨lo, ?_⟩
        rw [rA, cB]; simp only [show ¬ lo < lo by omega, le_refl, ↓reduceIte]; omega
  have hab1 : a ≤ 1 := by rw [ha]; split_ifs <;> omega
  have hbb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
  constructor
  · have hout : rsum (A.map (fun e => (e.1, e.2.bind (fun _ => firstSome B)))) i k = min a b := by
      simp only [rsum, List.filter_map, List.length_map]
      by_cases hk : oLt (firstSome B) k = true
      · rw [ha_def]
        have : b = 1 := by simp [hb, hk]
        rw [this, ← ha_def, min_eq_left hab1, ha_def]
        congr 1; apply List.filter_congr
        rintro ⟨r, o⟩ _; cases o <;> simp [hk]
      · have : b = 0 := by simp [hb, hk]
        rw [this, Nat.min_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        rintro ⟨r, o⟩ _; cases o <;> simp [hk]
    rw [hout]; exact hmin
  · have hout : csum (B.map (fun e => (e.1, e.2.bind (fun _ => firstSome A)))) i k = min a b := by
      simp only [csum, List.filter_map, List.length_map]
      by_cases hk : oGe (firstSome A) i = true
      · have : a = 1 := by simp [ha, hk]
        rw [this, min_eq_right hbb1, hb_def]
        congr 1; apply List.filter_congr
        rintro ⟨r, o⟩ _; cases o <;> simp [hk]
      · have : a = 0 := by simp [ha, hk]
        rw [this, Nat.zero_min, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        rintro ⟨r, o⟩ _; cases o <;> simp [hk]
    rw [hout]; exact hmin

-- `hR`, `hK` are not needed for this direction.
set_option linter.unusedVariables false in
/-- P4 (`transp_of_sums`). A row view and a col view with equal sums everywhere list the same
points. -/
theorem transp_of_sums {R K : View} (hR : (R.map Prod.fst).Pairwise (· < ·))
    (hK : (K.map Prod.fst).Pairwise (· < ·)) (h : ∀ i k, rsum R i k = csum K i k) :
    Transp R K :=
  transp_of_sums_gen h

/-- P4, converse (`sums_of_transp`). -/
theorem sums_of_transp {R K : View} (hR : (R.map Prod.fst).Pairwise (· < ·))
    (hK : (K.map Prod.fst).Pairwise (· < ·)) (h : Transp R K) (i k : ℕ) :
    rsum R i k = csum K i k :=
  sums_of_transp_gen hR hK h i k

end RangeLIS
