import RangeLIS.TreeAlgSpec

/-!
# The point tree of a kernel: counting and looking up

Proofs. The tree `XT` over the rows `lo, …, lo + len − 1` stores the points `(s, φ s)` with `s < φ s` (`XOK`).
* Every search tree of numbers in it has at most `len` elements, so one operation on it costs at most `3 lgn n + 7`
  steps (`rank_spec`, `insert_spec`, `erase_spec`).
* `countAll_spec`, `countX_spec`: the counts of points above a death `b` (and right of a row `a`), by one root path.
* `getX_spec`: the death of one row.
* `XOK_congr'`: only the deaths `φ s > s` matter.
The halving tree over `len ≤ 2 ^ d` rows has at most `d + 1` levels.
-/

namespace RangeLIS.TreeAlg

namespace Store

open Steps SqrtAlg DynLIS

theorem two_le_lgn (n : ℕ) : 2 ≤ lgn n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold lgn; omega

theorem lt_pow_lgn (n : ℕ) : n + 2 < 2 ^ lgn n := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)

/-! ### One operation on a search tree of numbers -/

theorem hgt_le {n : ℕ} {t : Ordnode ℤ} (h : Ordnode.Valid t) (hs : Ordnode.size t ≤ n) :
    hgt t ≤ 3 * lgn n + 5 := by
  have h1 := hgt_le_log h
  have h2 : Nat.log 2 (Ordnode.size t + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  unfold lgn; omega

theorem rank_spec {n : ℕ} {t : Ordnode ℤ} (h : Ordnode.Valid t) (hs : Ordnode.size t ≤ n) (u : ℤ) :
    (rankS u t).val = ((tset t).filter (· ≤ u)).card ∧ (rankS u t).cost ≤ 3 * lgn n + 6 := by
  rw [rankS_eq]
  have h1 := rankC_cost u t
  have h2 := hgt_le h hs
  exact ⟨rankC_fst h u, by simp only [cost_ofPair]; omega⟩

theorem insert_spec {n : ℕ} {t : Ordnode ℤ} (h : Ordnode.Valid t) (hs : Ordnode.size t ≤ n) (u : ℤ) :
    Ordnode.Valid (insertS u t).val ∧ tset (insertS u t).val = insert u (tset t) ∧
      (insertS u t).cost ≤ 3 * lgn n + 6 := by
  rw [insertS_eq]
  have h1 := insertC_cost u t
  have h2 := hgt_le h hs
  simp only [val_ofPair, cost_ofPair, insertC_fst]
  exact ⟨Ordnode.insert.valid u h, tset_insert h u, by omega⟩

theorem erase_spec {n : ℕ} {t : Ordnode ℤ} (h : Ordnode.Valid t) (hs : Ordnode.size t ≤ n) (u : ℤ) :
    Ordnode.Valid (eraseS u t).val ∧ tset (eraseS u t).val = (tset t).erase u ∧
      (eraseS u t).cost ≤ 3 * lgn n + 7 := by
  obtain ⟨h3, h4⟩ := eraseS_spec u t
  have h1 := eraseC_cost u t
  have h2 := hgt_le h hs
  rw [h3, eraseC_fst]
  exact ⟨Ordnode.erase.valid u h, tset_erase h u, by omega⟩

/-! ### The numbers of the points -/

theorem code_inj {M y y' s s' : ℕ} (h : s < M) (h' : s' < M) (e : code M y s = code M y' s') : s = s' := by
  unfold code at e
  have e1 : y * M + s = y' * M + s' := by exact_mod_cast e
  have e2 := congrArg (· % M) e1
  simpa [Nat.add_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] using e2

theorem code_le_iff {M y s b : ℕ} (h : s < M) : code M y s ≤ code M b (M - 1) ↔ y ≤ b := by
  unfold code
  rw [Nat.cast_le]
  constructor
  · intro e
    by_contra hc
    have := Nat.mul_le_mul_right M (show b + 1 ≤ y by omega)
    rw [Nat.add_mul] at this
    omega
  · intro e
    have := Nat.mul_le_mul_right M e
    omega

/-- The numbers of a node: the points `(s, φ s)` of its rows. -/
def Nums (M : ℕ) (φ : ℕ → ℕ) (ys : Ordnode ℤ) (lo len : ℕ) : Prop :=
  ∀ z, z ∈ tset ys ↔ ∃ s, lo ≤ s ∧ s < lo + len ∧ s < φ s ∧ z = code M (φ s) s

theorem Nums.eq {M : ℕ} {φ : ℕ → ℕ} {ys : Ordnode ℤ} {lo len : ℕ} (h : Nums M φ ys lo len) :
    tset ys = ((Finset.Ico lo (lo + len)).filter (fun s => s < φ s)).image (fun s => code M (φ s) s) := by
  ext z
  rw [h z]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨s, h1, h2, h3, rfl⟩; exact ⟨s, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  · rintro ⟨s, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨s, h1, h2, h3, rfl⟩

theorem Nums.size_le {M : ℕ} {φ : ℕ → ℕ} {ys : Ordnode ℤ} {lo len : ℕ} (hv : Ordnode.Valid ys)
    (h : Nums M φ ys lo len) : Ordnode.size ys ≤ len := by
  rw [size_eq_card hv, h.eq]
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Nat.card_Ico]; omega

/-- The numbers of rows with a condition in an interval. -/
def cnt (p : ℕ → Prop) [DecidablePred p] (lo len : ℕ) : ℕ := ((Finset.Ico lo (lo + len)).filter p).card

theorem cnt_split (p : ℕ → Prop) [DecidablePred p] (lo a b : ℕ) :
    cnt p lo (a + b) = cnt p lo a + cnt p (lo + a) b := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.add_assoc]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

theorem cnt_half (p : ℕ → Prop) [DecidablePred p] (lo len : ℕ) :
    cnt p lo len = cnt p lo (len / 2) + cnt p (lo + len / 2) (len - len / 2) := by
  rw [← cnt_split, Nat.add_sub_cancel' (Nat.div_le_self _ _)]

theorem cnt_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {lo len : ℕ}
    (h : ∀ s, lo ≤ s → s < lo + len → (p s ↔ q s)) : cnt p lo len = cnt q lo len := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun s hs => by
    rw [Finset.mem_Ico] at hs; exact h s hs.1 hs.2

theorem cnt_eq_zero {p : ℕ → Prop} [DecidablePred p] {lo len : ℕ} :
    cnt p lo len = 0 ↔ ∀ s, lo ≤ s → s < lo + len → ¬ p s := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_Ico, and_imp]

theorem cnt_one (p : ℕ → Prop) [DecidablePred p] (lo : ℕ) : cnt p lo 1 = if p lo then 1 else 0 := by
  unfold cnt
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

/-! ### Only the deaths behind their rows matter -/

theorem XOK_congr' {M : ℕ} {φ ψ : ℕ → ℕ} : ∀ {t : XT} {lo len : ℕ}, XOK M φ t lo len →
    (∀ s, lo ≤ s → s < lo + len → φ s = ψ s ∨ (φ s ≤ s ∧ ψ s ≤ s)) → XOK M ψ t lo len
  | .nil, lo, len, h, e => fun s h1 h2 => by
    have := h s h1 h2
    rcases e s h1 h2 with h3 | h3 <;> omega
  | .leaf y, lo, len, h, e => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, h3⟩
    rcases e lo le_rfl (by omega) with h4 | h4 <;> omega
  | .node ys l r, lo, len, h, e => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, h2, fun z => ?_, XOK_congr' h4 fun s a b => e s a (by omega),
      XOK_congr' h5 fun s a b => e s (by omega) (by omega)⟩
    rw [h3 z]
    constructor
    · rintro ⟨s, a, b, c, d⟩
      rcases e s a b with e1 | e1
      · exact ⟨s, a, b, by omega, by rw [← e1]; exact d⟩
      · omega
    · rintro ⟨s, a, b, c, d⟩
      rcases e s a b with e1 | e1
      · exact ⟨s, a, b, by omega, by rw [e1]; exact d⟩
      · omega

/-! ### Counting -/

theorem countAll_spec {M n b : ℕ} {φ : ℕ → ℕ} {t : XT} {lo len : ℕ} (h : XOK M φ t lo len) (hM : lo + len ≤ M)
    (hn : len ≤ n) :
    (countAll M b t).val = cnt (fun s => s < φ s ∧ b < φ s) lo len ∧ (countAll M b t).cost ≤ 3 * lgn n + 7 := by
  cases t with
  | nil =>
    refine ⟨?_, by simp [countAll]⟩
    symm
    exact cnt_eq_zero.2 fun s h1 h2 h3 => by have := h s h1 h2; omega
  | leaf y =>
    obtain ⟨rfl, h2, h3⟩ := h
    refine ⟨?_, by simp [countAll]⟩
    simp only [countAll, val_bind, val_pure, cnt_one, h2, h3, true_and]
  | node ys l r =>
    obtain ⟨-, hv, hm, -, -⟩ := h
    have hm : Nums M φ ys lo len := hm
    obtain ⟨h1, h2⟩ := rank_spec (n := n) hv ((hm.size_le hv).trans hn) (code M b (M - 1))
    simp only [countAll, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    refine ⟨?_, by omega⟩
    rw [h1, size_eq_card hv, ← Finset.card_filter_add_card_filter_not (s := tset ys) (· ≤ code M b (M - 1)),
      Nat.add_sub_cancel_left, hm.eq, Finset.filter_image, Finset.card_image_of_injOn, Finset.filter_filter]
    · unfold cnt
      congr 1
      refine Finset.filter_congr fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      rw [code_le_iff (by omega), not_le]
    · intro s hs s' hs' e
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hs hs'
      exact code_inj (by omega) (by omega) e

theorem countX_spec {M n a b : ℕ} {φ : ℕ → ℕ} : ∀ {t : XT} {lo len : ℕ} (d : ℕ), XOK M φ t lo len →
    lo + len ≤ M → len ≤ n → len ≤ 2 ^ d →
    (countX M a b t lo len).val = cnt (fun s => a < s ∧ s < φ s ∧ b < φ s) lo len ∧
      (countX M a b t lo len).cost ≤ d * (3 * lgn n + 8) + 1
  | .nil, lo, len, d, h, _, _, _ => by
    refine ⟨?_, by simp [countX]⟩
    symm
    exact cnt_eq_zero.2 fun s h1 h2 h3 => by have := h s h1 h2; omega
  | .leaf y, lo, len, d, h, _, _, _ => by
    obtain ⟨rfl, h2, h3⟩ := h
    refine ⟨?_, by simp [countX]⟩
    simp only [countX, val_bind, val_pure, cnt_one, h2, h3, true_and]
  | .node ys l r, lo, len, d, h, hM, hn, hd => by
    obtain ⟨h2, -, -, hl, hr⟩ := h
    obtain _ | d := d
    · simp at hd; omega
    rw [pow_succ] at hd
    rw [cnt_half _ lo len]
    simp only [countX, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, Nat.add_mul, Nat.one_mul]
    split_ifs with hc
    · obtain ⟨a1, a2⟩ := countAll_spec (n := n) (b := b) hr (by omega) (by omega)
      obtain ⟨b1, b2⟩ := countX_spec (n := n) (a := a) (b := b) d hl (by omega) (by omega) (by omega)
      refine ⟨?_, by omega⟩
      rw [a1, b1, Nat.add_comm]
      congr 1
      exact cnt_congr fun s h1 _ => by simp only [show a < s by omega, true_and]
    · obtain ⟨b1, b2⟩ := countX_spec (n := n) (a := a) (b := b) d hr (by omega) (by omega) (by omega)
      refine ⟨?_, by omega⟩
      rw [b1, Nat.right_eq_add]
      exact cnt_eq_zero.2 fun s _ h1 h3 => by omega

/-! ### Looking up a row -/

theorem getX_aux {M s : ℕ} {φ : ℕ → ℕ} : ∀ {t : XT} {lo len : ℕ} (d : ℕ), XOK M φ t lo len →
    lo ≤ s → s < lo + len → len ≤ 2 ^ d →
    (getX s t lo len).val = (if s < φ s then some (φ s) else none) ∧ (getX s t lo len).cost ≤ d + 1
  | .nil, lo, len, d, h, h1, h2, _ => by
    have := h s h1 h2
    exact ⟨by simp [getX, not_lt.2 this], by simp [getX]⟩
  | .leaf y, lo, len, d, h, h1, h2, _ => by
    obtain ⟨rfl, h3, h4⟩ := h
    obtain rfl : s = lo := by omega
    exact ⟨by simp [getX, h3, h4], by simp [getX]⟩
  | .node ys l r, lo, len, d, h, h1, h2, hd => by
    obtain ⟨h3, -, -, hl, hr⟩ := h
    obtain _ | d := d
    · simp at hd; omega
    rw [pow_succ] at hd
    simp only [getX, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
    by_cases hc : s < lo + len / 2
    · obtain ⟨a1, a2⟩ := getX_aux d hl h1 hc (by omega)
      simp only [hc, ↓reduceIte]
      exact ⟨a1, by omega⟩
    · obtain ⟨a1, a2⟩ := getX_aux (s := s) d hr (by omega) (by omega) (by omega)
      simp only [hc, ↓reduceIte]
      exact ⟨a1, by omega⟩

end Store

open Steps SqrtAlg DynLIS Store

/-- Only the deaths of the rows `1, …, n` matter. -/
theorem XOK_congr {M : ℕ} {φ ψ : ℕ → ℕ} {t : XT} {lo len : ℕ} (h : XOK M φ t lo len)
    (e : ∀ s, lo ≤ s → s < lo + len → φ s = ψ s) : XOK M ψ t lo len :=
  XOK_congr' h fun s h1 h2 => Or.inl (e s h1 h2)

/-- The death of one row. -/
theorem getX_spec {n : ℕ} {φ : ℕ → ℕ} {t : XT} (h : XOK (n + 2) φ t 1 n) {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ n) :
    (getX s t 1 n).val = (if s < φ s then some (φ s) else none) ∧ (getX s t 1 n).cost ≤ 2 * lgn n := by
  obtain ⟨a1, a2⟩ := getX_aux (lgn n) h h1 (by omega) (by have := lt_pow_lgn n; omega)
  have := two_le_lgn n
  exact ⟨a1, by omega⟩

end RangeLIS.TreeAlg
