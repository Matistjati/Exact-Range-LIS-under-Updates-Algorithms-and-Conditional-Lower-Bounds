import RangeLIS.PrefixFacts

/-!
# Proof infrastructure for Q8 (`dummy_formula`) and M6b

Part 1: the index layout of `lightSeq`. With `u = unionSlots P s t` and `off = [t = 0]`:
entry `0` is the `-∞` source (only for `t = 0`), entry `off + 2k` is the element `u[k]`,
entry `off + 2k + 1` its `+∞` dummy.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- The default entry used by `getD` in `chainLen`/`dummyScore`. -/
abbrev dflt : EV × Option ℕ × Kind := (⊥, none, Kind.src)

/-- `1` if basket `0` (it has the artificial `-∞` source first), else `0`. -/
def off (t : ℕ) : ℕ := if t = 0 then 1 else 0

theorem off_le (t : ℕ) : off t ≤ 1 := by unfold off; split_ifs <;> omega

theorem off_eq_one {t : ℕ} : off t = 1 ↔ t = 0 := by unfold off; split_ifs <;> simp [*]

theorem flatMap_pair_length {α β : Type*} (u : List α) (f g : α → β) :
    (u.flatMap (fun i => [f i, g i])).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [List.flatMap_cons, ih]; omega

theorem flatMap_pair_getD {α β : Type*} (u : List α) (f g : α → β) (d : β) (k : ℕ)
    (hk : k < u.length) :
    (u.flatMap (fun i => [f i, g i])).getD (2 * k) d = f u[k] ∧
      (u.flatMap (fun i => [f i, g i])).getD (2 * k + 1) d = g u[k] := by
  induction u generalizing k with
  | nil => simp at hk
  | cons a u ih =>
    cases k with
    | zero => simp [List.flatMap_cons]
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [List.flatMap_cons, List.getElem_cons_succ, List.cons_append, List.nil_append]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, show 2 * k + 1 + 1 + 1 = 2 * k + 1 + 1 + 1
        from rfl, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ]
      exact this

/-- The kind of the element entry of slot `i`. -/
def kindOf (P : Par) (s : St) (t i : ℕ) : Kind :=
  if 1 ≤ t ∧ rank P s i = t then Kind.src else Kind.elem

theorem lightSeq_eq (P : Par) (s : St) (t : ℕ) :
    lightSeq P s t = (if t = 0 then [((⊥ : EV), none, Kind.src)] else []) ++
      (unionSlots P s t).flatMap (fun i =>
        [(fin ((get s.arr i).getD 0), some i, kindOf P s t i),
         (((⊤ : WithTop ℤ) : EV), some i, Kind.dummy)]) := rfl

theorem lightSeq_length (P : Par) (s : St) (t : ℕ) :
    (lightSeq P s t).length = off t + 2 * (unionSlots P s t).length := by
  rw [lightSeq_eq, List.length_append, flatMap_pair_length]
  unfold off; split_ifs <;> simp

theorem lightSeq_pre (P : Par) (s : St) (t : ℕ) (n : ℕ) :
    (lightSeq P s t).getD (off t + n) dflt =
      ((unionSlots P s t).flatMap (fun i =>
        [(fin ((get s.arr i).getD 0), some i, kindOf P s t i),
         (((⊤ : WithTop ℤ) : EV), some i, Kind.dummy)])).getD n dflt := by
  rw [lightSeq_eq]
  unfold off
  split_ifs with h
  · rw [Nat.add_comm, List.singleton_append, List.getD_cons_succ]
  · simp

theorem lightSeq_elem (P : Par) (s : St) (t k : ℕ) (hk : k < (unionSlots P s t).length) :
    (lightSeq P s t).getD (off t + 2 * k) dflt =
      (fin ((get s.arr (unionSlots P s t)[k]).getD 0), some (unionSlots P s t)[k],
        kindOf P s t (unionSlots P s t)[k]) := by
  rw [lightSeq_pre]; exact (flatMap_pair_getD _ _ _ _ k hk).1

theorem lightSeq_dummy (P : Par) (s : St) (t k : ℕ) (hk : k < (unionSlots P s t).length) :
    (lightSeq P s t).getD (off t + (2 * k + 1)) dflt =
      (((⊤ : WithTop ℤ) : EV), some (unionSlots P s t)[k], Kind.dummy) := by
  rw [lightSeq_pre]; exact (flatMap_pair_getD _ _ _ _ k hk).2

theorem lightSeq_zero (P : Par) (s : St) (t : ℕ) (ht : t = 0) :
    (lightSeq P s t).getD 0 dflt = ((⊥ : EV), none, Kind.src) := by
  rw [lightSeq_eq]; subst ht; simp

/-- Every index of `lightSeq` is the `-∞` source, an element entry or a dummy entry. -/
theorem lightSeq_decode (P : Par) (s : St) (t n : ℕ) (hn : n < (lightSeq P s t).length) :
    (t = 0 ∧ n = 0) ∨
    (∃ k < (unionSlots P s t).length, n = off t + 2 * k) ∨
    (∃ k < (unionSlots P s t).length, n = off t + (2 * k + 1)) := by
  rw [lightSeq_length] at hn
  have h1 := off_le t
  by_cases hn0 : n < off t
  · left
    have : off t = 1 := by omega
    exact ⟨off_eq_one.1 this, by omega⟩
  · right
    rcases Nat.mod_two_eq_zero_or_one (n - off t) with hm | hm
    · left; exact ⟨(n - off t) / 2, by omega, by omega⟩
    · right; exact ⟨(n - off t) / 2, by omega, by omega⟩

/-! ### Union slots -/

theorem unionSlots_sorted (P : Par) (s : St) (t : ℕ) :
    (unionSlots P s t).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := s.arr.length)).sublist List.filter_sublist

theorem mem_unionSlots {P : Par} {s : St} {t i : ℕ} :
    i ∈ unionSlots P s t ↔ i < s.arr.length ∧ (get s.arr i).isSome ∧
      (basket P s i = t ∨ (1 ≤ t ∧ rank P s i = t)) := by
  unfold unionSlots
  simp [List.mem_filter, List.mem_range]

theorem getElem_unionSlots_mono (P : Par) (s : St) (t : ℕ) {k k' : ℕ}
    (hk : k < (unionSlots P s t).length) (hk' : k' < (unionSlots P s t).length) :
    (unionSlots P s t)[k] < (unionSlots P s t)[k'] ↔ k < k' := by
  have hs := List.pairwise_iff_getElem.1 (unionSlots_sorted P s t)
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_ge k' k with h' | h'
    · exact absurd (hs _ _ hk' hk h') (by omega)
    · have : k = k' := by omega
      subst this; exact lt_irrefl _ h
  · intro h; exact hs _ _ hk hk' h

/-! ### Entry values and chains of entries -/

theorem fin_lt_fin {a b : ℤ} : fin a < fin b ↔ a < b := by
  simp [fin]

theorem fin_lt_top (a : ℤ) : fin a < (((⊤ : WithTop ℤ)) : EV) := by
  unfold fin; exact WithBot.coe_lt_coe.2 (WithTop.coe_lt_top a)

theorem not_topEV_lt (e : EV) : ¬ (((⊤ : WithTop ℤ)) : EV) < e := by
  rw [WithBot.coe_top]; exact _root_.not_top_lt

theorem bot_lt_fin (a : ℤ) : (⊥ : EV) < fin a := by
  simp [fin]

/-- A valid chain of entries is at most `chainLen` long. -/
theorem le_chainLen (sq : List (EV × Option ℕ × Kind)) (x q : ℕ) (c : List ℕ)
    (hc : c.Pairwise (· < ·)) (hlt : ∀ n ∈ c, n < sq.length) (hh : c.head? = some x)
    (hl : c.getLast? = some q)
    (hv : c.Pairwise (fun i j => (sq.getD i dflt).1 < (sq.getD j dflt).1)) :
    c.length ≤ chainLen sq x q := by
  unfold chainLen
  apply le_foldr_max_nat
  refine List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_sublists.2 ?_,
    decide_eq_true ⟨hh, hl, decide_eq_true hv⟩⟩, rfl⟩
  have := sublist_range'_of (l' := 0) (r' := sq.length) hc fun n hn => ⟨Nat.zero_le _, hlt n hn⟩
  rw [List.range_eq_range']
  simpa using this

/-- `chainLen` is `0` or attained by a valid chain of entries. -/
theorem chainLen_cases (sq : List (EV × Option ℕ × Kind)) (x q : ℕ) :
    chainLen sq x q = 0 ∨ ∃ c : List ℕ, c.Pairwise (· < ·) ∧ (∀ n ∈ c, n < sq.length) ∧
      c.head? = some x ∧ c.getLast? = some q ∧
      c.Pairwise (fun i j => (sq.getD i dflt).1 < (sq.getD j dflt).1) ∧
      c.length = chainLen sq x q := by
  unfold chainLen
  rcases foldr_max_nat_mem_or_zero (((List.range sq.length).sublists.filter (fun c =>
    c.head? = some x ∧ c.getLast? = some q ∧
    decide (c.Pairwise (fun i j => (sq.getD i dflt).1 < (sq.getD j dflt).1)))).map
      List.length) with h | h
  · exact Or.inl h
  · right
    obtain ⟨c, hc, hlen⟩ := List.mem_map.1 h
    obtain ⟨hsub, hd⟩ := List.mem_filter.1 hc
    rw [List.mem_sublists] at hsub
    have hd' := of_decide_eq_true hd
    refine ⟨c, List.pairwise_lt_range.sublist hsub, fun n hn => List.mem_range.1
      (hsub.subset hn), hd'.1, hd'.2.1, of_decide_eq_true hd'.2.2, hlen⟩

/-- An entry whose value is strictly between two entry values is an element entry. -/
theorem decode_mid (P : Par) (s : St) (t n : ℕ) (hn : n < (lightSeq P s t).length)
    (hne : t = 0 → n ≠ 0)
    (htop : ((lightSeq P s t).getD n dflt).1 < (((⊤ : WithTop ℤ)) : EV)) :
    ∃ k, ∃ hk : k < (unionSlots P s t).length, n = off t + 2 * k ∧
      (lightSeq P s t).getD n dflt = (fin ((get s.arr (unionSlots P s t)[k]).getD 0),
        some (unionSlots P s t)[k], kindOf P s t (unionSlots P s t)[k]) := by
  rcases lightSeq_decode P s t n hn with ⟨h1, h2⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact absurd h2 (hne h1)
  · exact ⟨k, hk, rfl, lightSeq_elem P s t k hk⟩
  · rw [lightSeq_dummy P s t k hk] at htop
    exact absurd htop (lt_irrefl _)

/-- The index of the element entry of a union slot. -/
def ixOf (P : Par) (s : St) (t i : ℕ) : ℕ := off t + 2 * (unionSlots P s t).idxOf i

theorem ixOf_entry (P : Par) (s : St) (t i : ℕ) (hi : i ∈ unionSlots P s t) :
    (lightSeq P s t).getD (ixOf P s t i) dflt =
      (fin ((get s.arr i).getD 0), some i, kindOf P s t i) ∧
    (unionSlots P s t).idxOf i < (unionSlots P s t).length ∧
    ixOf P s t i < (lightSeq P s t).length := by
  have hk := List.idxOf_lt_length_iff.2 hi
  refine ⟨?_, hk, ?_⟩
  · rw [ixOf, lightSeq_elem P s t _ hk, List.getElem_idxOf hk]
  · rw [ixOf, lightSeq_length]; omega

theorem idxOf_lt_of_lt (P : Par) (s : St) (t : ℕ) {i j : ℕ} (hi : i ∈ unionSlots P s t)
    (hj : j ∈ unionSlots P s t) (hij : i < j) :
    (unionSlots P s t).idxOf i < (unionSlots P s t).idxOf j := by
  have hki := List.idxOf_lt_length_iff.2 hi
  have hkj := List.idxOf_lt_length_iff.2 hj
  rw [← getElem_unionSlots_mono P s t hki hkj, List.getElem_idxOf, List.getElem_idxOf]
  exact hij

end RangeLIS.Basket
