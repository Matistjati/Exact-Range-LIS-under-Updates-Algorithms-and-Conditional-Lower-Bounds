import RangeLIS.SharedCapDefs
import RangeLIS.Kernel
import RangeLIS.CappedFromStatic
import RangeLIS.StaticKernel

/-!
# Grid facts for the two-pointer pass (proof-only)

Added 2026-11-18 (agent "sharedcap"). An abstract window matrix `H` with `KWin N H` on the grid
`0..N`, and two views `R`, `K` over increasing labels `ℓ_0 < … < ℓ_{m−1}` in `1..N` (`VOK`):
the row view carries `φ = kPhi H N` (`none ↦ N + 1`), the col view is its transpose, and every
grid column that is not a label adds nothing. Here: the facts the pass uses, in index form.

* `colInc`: sweeping the next label column `ℓ_{k+1}` adds `1` unless `λ(ℓ_{k+1}) > ℓ_i`.
* `owner`: the col view's entry at `c` names a row after `s` iff `s < λ(c)`.
* `rowDec`: moving the left edge from `ℓ_i` to `ℓ_{i+1}` loses `1` iff `ℓ_k < φ(ℓ_{i+1})`.
* `sat_hit`, `sat_none`: `kSat` is the first label column that saturates, or `N + 1`.
-/

namespace RangeLIS

namespace SH

variable {N : ℕ} {H : ℕ → ℕ → ℕ}

/-- The hypotheses of the pass, bundled (proof-only). -/
structure VOK (N : ℕ) (H : ℕ → ℕ → ℕ) (R K : View) : Prop where
  kw : KWin N H
  inc : (R.map Prod.fst).Pairwise (· < ·)
  kl : K.map Prod.fst = R.map Prod.fst
  lb : ∀ e ∈ R, 1 ≤ e.1 ∧ e.1 ≤ N
  abs : ∀ b, 1 ≤ b → b ≤ N → b ∉ R.map Prod.fst → ∀ a, a < b → H a b = H a (b - 1)
  row : ∀ e ∈ R, e.2.getD (N + 1) = kPhi H N e.1
  tr : Transp R K

theorem toArray_getD {α : Type} (l : List α) (i : ℕ) (d : α) :
    l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The `t`-th label. -/
def lab (R : View) (t : ℕ) : ℕ := (R.getD t (0, none)).1

theorem getD_eq {α : Type} (l : List α) {t : ℕ} (ht : t < l.length) (d : α) :
    l.getD t d = l[t] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem lab_eq (R : View) {t : ℕ} (ht : t < R.length) : lab R t = R[t].1 := by
  simp [lab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem lab_lt {R : View} (h : (R.map Prod.fst).Pairwise (· < ·)) {t u : ℕ}
    (htu : t < u) (hu : u < R.length) : lab R t < lab R u := by
  rw [lab_eq R (by omega), lab_eq R hu]
  have := List.pairwise_iff_getElem.1 h t u (by simp; omega) (by simpa using hu) htu
  simpa using this

theorem lab_lt_iff {R : View} (h : (R.map Prod.fst).Pairwise (· < ·)) {t u : ℕ}
    (ht : t < R.length) (hu : u < R.length) : lab R t < lab R u ↔ t < u := by
  constructor
  · intro hl
    by_contra hn
    rcases Nat.lt_or_ge u t with h' | h'
    · have := lab_lt h h' ht; omega
    · have : u = t := by omega
      subst this; omega
  · exact fun h' => lab_lt h h' hu

theorem lab_mem_R (R : View) {t : ℕ} (ht : t < R.length) :
    (lab R t, (R.getD t (0, none)).2) ∈ R := by
  rw [lab_eq R ht, getD_eq R ht]; exact List.getElem_mem _

theorem mem_lab {R : View} {x : ℕ} (hx : x ∈ R.map Prod.fst) :
    ∃ t, t < R.length ∧ lab R t = x := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
  exact ⟨t, ht, lab_eq R ht⟩

theorem lab_mem {R : View} {t : ℕ} (ht : t < R.length) : lab R t ∈ R.map Prod.fst :=
  List.mem_map.2 ⟨_, lab_mem_R R ht, rfl⟩

variable {R K : View}

theorem VOK.lab_bd (hv : VOK N H R K) {t : ℕ} (ht : t < R.length) :
    1 ≤ lab R t ∧ lab R t ≤ N := hv.lb _ (lab_mem_R R ht)

/-- The death of the `t`-th row as the view stores it. -/
theorem VOK.phi (hv : VOK N H R K) {t : ℕ} (ht : t < R.length) :
    ((R.getD t (0, none)).2).getD (N + 1) = kPhi H N (lab R t) := hv.row _ (lab_mem_R R ht)

/-! ### Absent rows and columns -/

/-- A row with an absent column dies at once. -/
theorem kPhi_absent_of (hH : KWin N H) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ N)
    (habs : ∀ a, a < r → H a r = H a (r - 1)) : kPhi H N r = r := by
  refine le_antisymm (kPhi_le_of H (Or.inr ⟨le_rfl, hr, ?_⟩)) (kPhi_ge H (by omega))
  rw [habs _ (by omega), hH.diag _ (by omega)]; exact Nat.zero_le _

/-- An absent row adds nothing to any window. -/
theorem row_absent (hH : KWin N H) {r c : ℕ} (hr1 : 1 ≤ r) (hrc : r ≤ c) (hc : c ≤ N)
    (habs : ∀ a, a < r → H a r = H a (r - 1)) : H (r - 1) c = H r c := by
  have h0 : H (r - 1) r ≤ H r r := by
    rw [habs _ (by omega), hH.diag _ (by omega)]; exact Nat.zero_le _
  have h1 := row_nonstep_up hH hr1 le_rfl hrc hc h0
  have h2 := (hH.stepL (r - 1) c (by omega) hc).1
  rw [Nat.sub_add_cancel hr1] at h2
  omega

/-- A self-dying row has no step in its column. -/
theorem kLam_self (hH : KWin N H) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ N) (h : kPhi H N c = c) :
    kLam H c = c := by
  have hs : H (c - 1) c ≤ H c c := by
    rcases kPhi_spec' H N c with h' | ⟨_, _, h'⟩
    · omega
    · rwa [h] at h'
  rw [hH.diag c hc] at hs
  have hd := hH.diag (c - 1) (by omega)
  refine le_antisymm (kLam_le_self H c) ?_
  by_contra hn
  have := (kLam_le_iff hH (a := c - 1) (r := c) (by omega) hc).1 (by omega)
  omega

/-- A column with no step is the death of its own row. -/
theorem kPhi_of_kLam_self (hH : KWin N H) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ N)
    (h : kLam H c = c) : kPhi H N c = c := by
  have hn := mt (kLam_le_iff hH (a := c - 1) (r := c) (by omega) hc).2 (by omega)
  have hd := hH.diag (c - 1) (by omega)
  refine le_antisymm (kPhi_le_of H (Or.inr ⟨le_rfl, hc, ?_⟩)) (kPhi_ge H (by omega))
  rw [hH.diag c hc]; omega

/-- A grid row that is not a label dies at once. -/
theorem VOK.phi_nonlab (hv : VOK N H R K) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ N)
    (hn : r ∉ R.map Prod.fst) : kPhi H N r = r :=
  kPhi_absent_of hv.kw hr1 hr (hv.abs r hr1 hr hn)

/-! ### The owner test -/

/-- The partner of a label in the col view. -/
theorem VOK.owner (hv : VOK N H R K) {c : ℕ} {o : Option ℕ} (hc : (c, o) ∈ K) (s : ℕ) :
    oAfter s o = decide (s < kLam H c) := by
  have hcl : c ∈ R.map Prod.fst := hv.kl ▸ List.mem_map.2 ⟨_, hc, rfl⟩
  obtain ⟨e0, he0, hce⟩ := List.mem_map.1 hcl
  have ⟨hc1, hcN⟩ := hv.lb e0 he0
  rw [hce] at hc1 hcN
  have hKn : (K.map Prod.fst).Nodup := hv.kl ▸ SD.nodup_of_lt hv.inc
  have hRn : (R.map Prod.fst).Nodup := SD.nodup_of_lt hv.inc
  -- a label `r` whose death is `c ≤ N` is a partner of `c`
  have part : ∀ r, r ∈ R.map Prod.fst → kPhi H N r = c → (c, some r) ∈ K := by
    intro r hr hphi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    have hrow := hv.row e he
    rw [hphi] at hrow
    obtain ⟨r, o'⟩ := e
    rcases o' with _ | c'
    · simp at hrow; omega
    · simp only [Option.getD_some] at hrow
      subst hrow
      exact (hv.tr _ _).1 he
  rcases o with _ | r
  · -- no partner: `λ(c) = 0`
    suffices h0 : kLam H c = 0 by simp [oAfter, h0]
    by_contra hne
    have hlr := kLam_le_self H c
    rcases Nat.lt_or_ge (kLam H c) c with hlt | hge
    · have hphi := (kernel_match hv.kw (s := kLam H c) (r := c) (by omega) hlt hcN).2 rfl
      by_cases hm : kLam H c ∈ R.map Prod.fst
      · have := SD.eq_of_mem_label hKn hc (part _ hm hphi); simp at this
      · have := hv.phi_nonlab (r := kLam H c) (by omega) (by omega) hm; omega
    · have hself : kLam H c = c := by omega
      have := SD.eq_of_mem_label hKn hc
        (part c hcl (kPhi_of_kLam_self hv.kw hc1 hcN hself))
      simp at this
  · have hR : (r, some c) ∈ R := (hv.tr r c).2 hc
    have hrow := hv.row _ hR
    simp only [Option.getD_some] at hrow
    have ⟨hr1, hrN⟩ := hv.lb _ hR
    simp only at hr1 hrN
    have hrc : r ≤ c := hrow ▸ kPhi_ge H (by omega)
    have hl : kLam H c = r := by
      rcases Nat.lt_or_ge r c with hlt | hge
      · exact (kernel_match hv.kw hr1 hlt hcN).1 hrow.symm
      · have : r = c := by omega
        subst this
        exact kLam_self hv.kw hc1 hcN hrow.symm
    simp [oAfter, hl]

/-- The col view's entry at index `k` is the owner test of the `k`-th label. -/
theorem VOK.ownerAt (hv : VOK N H R K) {k : ℕ} (hk : k < R.length) (s : ℕ) :
    oAfter s (K.getD k (0, none)).2 = decide (s < kLam H (lab R k)) := by
  have hkK : k < K.length := by
    have := congrArg List.length hv.kl; simp at this; omega
  have hl : (K.getD k (0, none)).1 = lab R k := by
    rw [getD_eq K hkK, lab_eq R hk]
    have := congrArg (fun l => l[k]?) hv.kl
    simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkK] using this
  have hmem : (lab R k, (K.getD k (0, none)).2) ∈ K := by
    rw [← hl, getD_eq K hkK]; exact List.getElem_mem _
  exact hv.owner hmem s

/-! ### Index form -/

/-- Every grid column `b ≥ ℓ_i` reads the window up to the last label `≤ b`. -/
theorem VOK.gapR (hv : VOK N H R K) {i : ℕ} (hi : i < R.length) :
    ∀ b, lab R i ≤ b → b ≤ N → ∃ t, i ≤ t ∧ t < R.length ∧ lab R t ≤ b ∧
      (∀ u, u < R.length → lab R u ≤ b → u ≤ t) ∧ H (lab R i) b = H (lab R i) (lab R t) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    intro _
    exact ⟨i, le_rfl, hi, le_rfl, fun u hu hl => by
      by_contra hn; have := lab_lt hv.inc (Nat.lt_of_not_le hn) hu; omega, rfl⟩
  | succ b hb ih =>
    intro hbN
    obtain ⟨t, hit, htm, htb, hmax, heq⟩ := ih (by omega)
    by_cases hm : b + 1 ∈ R.map Prod.fst
    · obtain ⟨u, hu, hlu⟩ := mem_lab hm
      refine ⟨u, ?_, hu, by omega, fun u' hu' hl => ?_, by rw [hlu]⟩
      · by_contra hn; have := lab_lt hv.inc (Nat.lt_of_not_le hn) hi; omega
      · by_contra hn; have := lab_lt hv.inc (Nat.lt_of_not_le hn) hu'; omega
    · refine ⟨t, hit, htm, by omega, fun u hu hl => hmax u hu ?_, ?_⟩
      · rcases Nat.lt_or_ge (lab R u) (b + 1) with h | h
        · omega
        · exact absurd (show lab R u = b + 1 by omega ▸ lab_mem hu) hm
      · rw [hv.abs (b + 1) (by omega) hbN hm (lab R i) (by omega)]; exact heq

/-- Sweeping the next label column. -/
theorem VOK.colInc (hv : VOK N H R K) {i k : ℕ} (hik : i ≤ k) (hk : k + 1 < R.length) :
    H (lab R i) (lab R (k + 1)) =
      H (lab R i) (lab R k) + (if lab R i < kLam H (lab R (k + 1)) then 0 else 1) := by
  have hkk := lab_lt hv.inc (show k < k + 1 by omega) hk
  have hik' : lab R i ≤ lab R k := by
    rcases Nat.lt_or_ge i k with h | h
    · exact (lab_lt hv.inc h (by omega)).le
    · rw [show i = k by omega]
  have ⟨_, hcN⟩ := hv.lab_bd hk
  obtain ⟨t, _, htm, htb, hmax, heq⟩ := hv.gapR (i := i) (by omega) (lab R (k + 1) - 1)
    (by omega) (by omega)
  have htk : t = k := by
    have h1 := hmax k (by omega) (by omega)
    have h2 : t < k + 1 := (lab_lt_iff hv.inc htm hk).1 (by omega)
    omega
  subst htk
  have hs := hv.kw.stepR (lab R i) (lab R (t + 1) - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hs
  have hiff := kLam_le_iff hv.kw (a := lab R i) (r := lab R (t + 1)) (by omega) hcN
  split_ifs with h
  · have := mt hiff.2 (by omega); omega
  · have := hiff.1 (by omega); omega

/-- Rows strictly between two consecutive labels add nothing. -/
theorem VOK.gapL (hv : VOK N H R K) {i : ℕ} (hi : i + 1 < R.length) {b : ℕ}
    (hb : lab R (i + 1) ≤ b) (hbN : b ≤ N) :
    H (lab R i) b = H (lab R (i + 1) - 1) b := by
  have hii := lab_lt hv.inc (show i < i + 1 by omega) hi
  have key : ∀ a, lab R i ≤ a → a ≤ lab R (i + 1) - 1 → H (lab R i) b = H a b := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => intro _; rfl
    | succ a ha ih =>
      intro hle
      rw [ih (by omega)]
      have hm : a + 1 ∉ R.map Prod.fst := by
        intro hm
        obtain ⟨u, hu, hlu⟩ := mem_lab hm
        have h1 := (lab_lt_iff hv.inc (by omega) hu).1 (show lab R i < lab R u by omega)
        have h2 := (lab_lt_iff hv.inc hu hi).1 (show lab R u < lab R (i + 1) by omega)
        omega
      have := row_absent hv.kw (r := a + 1) (c := b) (by omega) (by omega) hbN
        (hv.abs (a + 1) (by omega) (by omega) hm)
      simpa using this
  exact key _ (by omega) le_rfl

/-- Moving the left edge to the next label. -/
theorem VOK.rowDec (hv : VOK N H R K) {i k : ℕ} (hik : i + 1 ≤ k) (hk : k < R.length) :
    H (lab R (i + 1)) (lab R k) + (if lab R k < kPhi H N (lab R (i + 1)) then 1 else 0) =
      H (lab R i) (lab R k) := by
  have ⟨hr1, _⟩ := hv.lab_bd (t := i + 1) (by omega)
  have ⟨_, hkN⟩ := hv.lab_bd hk
  have hrk : lab R (i + 1) ≤ lab R k := by
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · exact (lab_lt hv.inc h hk).le
    · rw [show k = i + 1 by omega]
  rw [hv.gapL (by omega) hrk hkN]
  have hs := hv.kw.stepL (lab R (i + 1) - 1) (lab R k) (by omega) hkN
  rw [Nat.sub_add_cancel hr1] at hs
  have hiff := kPhi_lt_iff hv.kw (s := lab R (i + 1)) (b := lab R k) hr1 hrk hkN
  split_ifs with h
  · have := hiff.1 h; omega
  · have := mt hiff.2 h; omega

theorem VOK.rowMono (hv : VOK N H R K) {i k : ℕ} (hik : i + 1 ≤ k) (hk : k < R.length) :
    H (lab R (i + 1)) (lab R k) ≤ H (lab R i) (lab R k) := by
  have := hv.rowDec hik hk; split_ifs at this <;> omega

/-- The first saturating label column is the saturation threshold. -/
theorem VOK.sat_hit (hv : VOK N H R K) {τ i k : ℕ} (hik : i ≤ k) (hk : k < R.length)
    (hτ : τ ≤ H (lab R i) (lab R k)) (hbelow : ∀ t, i ≤ t → t < k → H (lab R i) (lab R t) < τ) :
    kSat H N τ (lab R i) = lab R k := by
  have hik' : lab R i ≤ lab R k := by
    rcases Nat.lt_or_ge i k with h | h
    · exact (lab_lt hv.inc h hk).le
    · rw [show i = k by omega]
  have ⟨_, hkN⟩ := hv.lab_bd hk
  refine le_antisymm (kSat_le_of H (Or.inr ⟨hik', hkN, hτ⟩)) ?_
  by_contra hn
  rcases kSat_spec H N τ (lab R i) with h | ⟨h1, h2, h3⟩
  · omega
  · obtain ⟨t, hit, htm, htb, _, heq⟩ := hv.gapR (i := i) (by omega) _ h1 h2
    have htk : t < k := (lab_lt_iff hv.inc htm hk).1 (by omega)
    have := hbelow t hit htk
    omega

/-- No label column saturates: the sentinel. -/
theorem VOK.sat_none (hv : VOK N H R K) {τ i : ℕ} (hi : i < R.length)
    (hbelow : ∀ t, i ≤ t → t < R.length → H (lab R i) (lab R t) < τ) :
    kSat H N τ (lab R i) = N + 1 := by
  rw [kSat_eq_sentinel_iff]
  intro b h1 h2
  obtain ⟨t, hit, htm, _, _, heq⟩ := hv.gapR hi b h1 h2
  rw [heq]; exact hbelow t hit htm

end SH

end RangeLIS
