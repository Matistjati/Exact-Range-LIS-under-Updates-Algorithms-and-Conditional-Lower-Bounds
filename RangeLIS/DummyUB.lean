import RangeLIS.Compat

/-!
# Q8, upper bound: every term of formula (3) is at most the best `b'` of the union

A strictly increasing chain of `lightSeq` from a source `x` to a dummy `q` is `x`, then
element entries (`mid`), then `q`: no other dummy fits below `⊤`. Its element entries are
union slots `E` increasing in position and value, after `x`. An optimal compatible chain of
`x` (for a rank-`t` source; nothing for the `-∞` source) followed by `E` is compatible for
the last element of `E` (`need_union`), so `b'_x + |c| - 2 ≤ b'_e`.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- The right-hand side of Q8. -/
abbrev rhs8 (P : Par) (s : St) (t r : ℕ) : ℕ :=
  (((unionSlots P s t).filter (· ≤ r)).map (bScore P s)).foldr max 0

theorem le_rhs8 {P : Par} {s : St} {t r i : ℕ} (hi : i ∈ unionSlots P s t) (hr : i ≤ r) :
    bScore P s i ≤ rhs8 P s t r :=
  le_foldr_max_nat (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simpa using hr⟩, rfl⟩)

/-- The value of a slot (`0` if absent). -/
abbrev vOf (s : St) (e : ℕ) : ℤ := (get s.arr e).getD 0

theorem get_union {P : Par} {s : St} {t e : ℕ} (he : e ∈ unionSlots P s t) :
    get s.arr e = some (vOf s e) := by
  obtain ⟨-, hp, -⟩ := mem_unionSlots.1 he
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
  simp [vOf, hv]

/-- The element entries strictly between a source `x` and a dummy `q` of a valid chain, as
union slots. -/
theorem mid_slots (P : Par) (s : St) (t r kq : ℕ) (hkq : kq < (unionSlots P s t).length)
    (hqr : (unionSlots P s t)[kq] ≤ r) (x : ℕ) (mid : List ℕ)
    (hlt : ∀ n ∈ mid, n < (lightSeq P s t).length)
    (hxn : ∀ n ∈ mid, x < n) (hnq : ∀ n ∈ mid, n < off t + (2 * kq + 1))
    (htop : ∀ n ∈ mid, ((lightSeq P s t).getD n dflt).1 < (((⊤ : WithTop ℤ)) : EV))
    (hxv : ∀ n ∈ mid, ((lightSeq P s t).getD x dflt).1 < ((lightSeq P s t).getD n dflt).1)
    (hp : mid.Pairwise (fun i j => i < j ∧
      ((lightSeq P s t).getD i dflt).1 < ((lightSeq P s t).getD j dflt).1)) :
    ∃ E : List ℕ, E.length = mid.length ∧
      E.Pairwise (fun a b => a < b ∧ ∀ u ∈ get s.arr a, ∀ v ∈ get s.arr b, u < v) ∧
      (∀ e ∈ E, e ∈ unionSlots P s t ∧ e ≤ r ∧
        ((lightSeq P s t).getD x dflt).1 < fin (vOf s e) ∧ ∃ k, ∃ hk : k < (unionSlots P s t).length,
          e = (unionSlots P s t)[k] ∧ x < off t + 2 * k) := by
  have dec : ∀ n ∈ mid, ∃ k, ∃ hk : k < (unionSlots P s t).length, n = off t + 2 * k ∧
      (lightSeq P s t).getD n dflt = (fin ((get s.arr (unionSlots P s t)[k]).getD 0),
        some (unionSlots P s t)[k], kindOf P s t (unionSlots P s t)[k]) := fun n hn =>
    decode_mid P s t n (hlt n hn) (fun _ => by have := hxn n hn; omega) (htop n hn)
  let φ : ℕ → ℕ := fun n => (unionSlots P s t).getD ((n - off t) / 2) 0
  have hφ : ∀ n ∈ mid, ∃ k, ∃ hk : k < (unionSlots P s t).length, n = off t + 2 * k ∧
      φ n = (unionSlots P s t)[k] ∧
      ((lightSeq P s t).getD n dflt).1 = fin (vOf s (unionSlots P s t)[k]) := by
    intro n hn
    obtain ⟨k, hk, rfl, he⟩ := dec n hn
    refine ⟨k, hk, rfl, ?_, by rw [he]⟩
    simp only [φ, show (off t + 2 * k - off t) / 2 = k by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  refine ⟨mid.map φ, by simp, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hp.imp_of_mem fun ha hb hab => ?_
    obtain ⟨k, hk, rfl, hφa, hva⟩ := hφ _ ha
    obtain ⟨k', hk', rfl, hφb, hvb⟩ := hφ _ hb
    rw [hφa, hφb]
    refine ⟨(getElem_unionSlots_mono P s t hk hk').2 (by omega), fun u hu v hv => ?_⟩
    rw [get_union (List.getElem_mem hk), Option.mem_some_iff] at hu
    rw [get_union (List.getElem_mem hk'), Option.mem_some_iff] at hv
    subst hu hv
    rw [hva, hvb] at hab
    exact fin_lt_fin.1 hab.2
  · intro e he
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, hnk, hφn, hvn⟩ := hφ n hn
    rw [hφn]
    refine ⟨List.getElem_mem hk, ?_, hvn ▸ hxv n hn, k, hk, rfl, hnk ▸ hxn n hn⟩
    have := hnq n hn
    rcases Nat.lt_or_ge k kq with h | h
    · exact ((getElem_unionSlots_mono P s t hk hkq).2 h).le.trans hqr
    · have : k = kq := by omega
      subst this; exact hqr

/-- The slots `E` after a compatible chain `C` of `x₀` form a compatible chain of the last
slot of `E`, given that the last slot's `need` is covered. -/
theorem valid_append (P : Par) (s : St) (x₀ e : ℕ) (C E : List ℕ)
    (hC : IsChain s.arr 0 x₀ C) (hCl : C.getLast? = some x₀ ∨ C = [])
    (hE : E.Pairwise (fun a b => a < b ∧ ∀ u ∈ get s.arr a, ∀ v ∈ get s.arr b, u < v))
    (hEp : ∀ e' ∈ E, (get s.arr e').isSome)
    (hEl : E.getLast? = some e)
    (hx : C ≠ [] → ∀ e' ∈ E, x₀ < e' ∧ ∀ u ∈ get s.arr x₀, ∀ v ∈ get s.arr e', u < v)
    (hC0 : C ≠ [] → (get s.arr x₀).isSome)
    (hhit : HitsUpTo P s (C ++ E) (need P s e)) :
    Valid P s e (C ++ E) := by
  have hEle : ∀ e' ∈ E, e' ≤ e := fun e' he' => by
    by_cases h : e' = e
    · omega
    · exact (rel_last hE hEl he' h).1.le
  have hCx : ∀ m ∈ C, m < x₀ ∨ m = x₀ := fun m hm => by
    have := (hC.1 m hm).2.1; omega
  have hcross : ∀ m ∈ C, ∀ e' ∈ E, m < e' ∧ ∀ u ∈ get s.arr m, ∀ v ∈ get s.arr e', u < v := by
    intro m hm e' he'
    obtain ⟨hxe, hxv⟩ := hx (List.ne_nil_of_mem hm) e' he'
    by_cases hmx : m = x₀
    · subst hmx; exact ⟨hxe, hxv⟩
    · rcases hCl with hCl | rfl
      · have hr := rel_last hC.2 hCl hm hmx
        refine ⟨by omega, fun u hu v hv => ?_⟩
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hC0 (List.ne_nil_of_mem hm))
        exact lt_trans (hr.2 u hu w (by simp [hw])) (hxv w (by simp [hw]) v hv)
      · simp at hm
  refine ⟨⟨fun m hm => ?_, List.pairwise_append.2 ⟨hC.2, hE, hcross⟩⟩, ?_, hhit⟩
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨-, h2, h3⟩ := hC.1 m hm
      have := (hcross m hm e (List.mem_of_getLast? hEl)).1
      exact ⟨Nat.zero_le _, by omega, h3⟩
    · exact ⟨Nat.zero_le _, hEle m hm, hEp m hm⟩
  · rcases List.eq_nil_or_concat' E with rfl | ⟨E', b, rfl⟩
    · simp at hEl
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hEl ⊢
      exact hEl

/-- A dummy entry with slot `≤ r` is `off + 2kq + 1` for a union slot `u[kq] ≤ r`. -/
theorem dummy_decode (P : Par) (s : St) (t r q : ℕ) (hq : q < (lightSeq P s t).length)
    (hk : ((lightSeq P s t).getD q dflt).2.2 = Kind.dummy)
    (hr : ∀ i ∈ ((lightSeq P s t).getD q dflt).2.1, i ≤ r) :
    ∃ kq, ∃ hkq : kq < (unionSlots P s t).length, q = off t + (2 * kq + 1) ∧
      (unionSlots P s t)[kq] ≤ r := by
  rcases lightSeq_decode P s t q hq with ⟨h1, rfl⟩ | ⟨k, hk', rfl⟩ | ⟨k, hk', rfl⟩
  · rw [lightSeq_zero P s t h1] at hk; simp at hk
  · rw [lightSeq_elem P s t k hk'] at hk
    simp only [kindOf] at hk
    split_ifs at hk
  · rw [lightSeq_dummy P s t k hk'] at hr
    exact ⟨k, hk', rfl, hr _ rfl⟩

/-- Upper bound for one term of formula (3). -/
theorem src_term_le (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false) (t r kq : ℕ)
    (hkq : kq < (unionSlots P s t).length) (hqr : (unionSlots P s t)[kq] ≤ r) (x : ℕ)
    (hx : x < (lightSeq P s t).length)
    (hsrc : ((lightSeq P s t).getD x dflt).2.2 = Kind.src)
    (hxr : ∀ i ∈ ((lightSeq P s t).getD x dflt).2.1, i ≤ r) :
    ((lightSeq P s t).getD x dflt).2.1.elim 0 (bScore P s) +
      chainLen (lightSeq P s t) x (off t + (2 * kq + 1)) - 2 ≤ rhs8 P s t r := by
  set q := off t + (2 * kq + 1) with hqdef
  set sq := lightSeq P s t with hsq
  have hqv : (sq.getD q dflt).1 = (((⊤ : WithTop ℤ)) : EV) := by
    rw [hqdef, hsq, lightSeq_dummy P s t kq hkq]
  -- the source: the `-∞` source of basket 0, or a rank-`t` element `x₀ = u[kx]`
  have hsrc' : (t = 0 ∧ x = 0 ∧ sq.getD x dflt = ((⊥ : EV), none, Kind.src)) ∨
      ∃ kx, ∃ hkx : kx < (unionSlots P s t).length, x = off t + 2 * kx ∧
        sq.getD x dflt = (fin (vOf s (unionSlots P s t)[kx]), some (unionSlots P s t)[kx],
          Kind.src) ∧ 1 ≤ t ∧ rank P s (unionSlots P s t)[kx] = t := by
    rcases lightSeq_decode P s t x hx with ⟨h1, rfl⟩ | ⟨k, hk', rfl⟩ | ⟨k, hk', rfl⟩
    · exact Or.inl ⟨h1, rfl, lightSeq_zero P s t h1⟩
    · right
      have he := lightSeq_elem P s t k hk'
      rw [← hsq] at he
      rw [he] at hsrc
      simp only [kindOf] at hsrc
      split_ifs at hsrc with hc
      exact ⟨k, hk', rfl, by rw [he, kindOf, if_pos hc], hc.1, hc.2⟩
    · rw [hsq, lightSeq_dummy P s t k hk'] at hsrc; simp at hsrc
  -- `b'` of the source is at most the right-hand side
  have hb : (sq.getD x dflt).2.1.elim 0 (bScore P s) ≤ rhs8 P s t r := by
    rcases hsrc' with ⟨-, -, he⟩ | ⟨kx, hkx, -, he, -, -⟩
    · rw [he]; exact Nat.zero_le _
    · rw [he] at hxr ⊢
      exact le_rhs8 (List.getElem_mem hkx) (hxr _ rfl)
  set b := (sq.getD x dflt).2.1.elim 0 (bScore P s) with hbdef
  rcases chainLen_cases sq x q with h0 | ⟨c, hc, hcN, hh, hl, hv, hlen⟩
  · rw [h0]; omega
  rw [← hlen]
  -- `c = x :: mid ++ [q]`
  obtain ⟨rest, rfl⟩ : ∃ rest, c = x :: rest := by
    cases c with
    | nil => simp at hh
    | cons a l => simp at hh; exact ⟨l, by rw [hh]⟩
  have hxq : x ≠ q := by
    intro h
    rw [h, hqdef, hsq, lightSeq_dummy P s t kq hkq] at hsrc; simp at hsrc
  obtain ⟨mid, rfl⟩ : ∃ mid, rest = mid ++ [q] := by
    rcases List.eq_nil_or_concat' rest with rfl | ⟨mid, bq, rfl⟩
    · simp at hl; exact absurd hl hxq
    · have h2 : (x :: (mid ++ [bq])).getLast? = some bq := by
        rw [← List.cons_append]; exact List.getLast?_concat
      rw [h2] at hl
      cases hl; exact ⟨mid, rfl⟩
  rw [List.pairwise_cons, List.pairwise_append] at hc hv
  simp only [List.mem_append, List.mem_singleton] at hc hv
  have hmidN : ∀ n ∈ mid, n < sq.length := fun n hn => hcN n (by simp [hn])
  obtain ⟨E, hElen, hEp, hEm⟩ := mid_slots P s t r kq hkq hqr x mid hmidN
    (fun n hn => hc.1 n (Or.inl hn)) (fun n hn => hc.2.2.2 n hn q rfl)
    (fun n hn => hqv ▸ hv.2.2.2 n hn q rfl) (fun n hn => hv.1 n (Or.inl hn))
    (hc.2.1.and hv.2.1)
  have hlenc : (x :: (mid ++ [q])).length = mid.length + 2 := by simp
  rw [hlenc]
  suffices H : b + E.length ≤ rhs8 P s t r by omega
  rcases List.eq_nil_or_concat' E with rfl | ⟨E', e, rfl⟩
  · simpa using hb
  have heE : e ∈ E' ++ [e] := by simp
  obtain ⟨heu, her, -, -⟩ := hEm e heE
  have hEl : (E' ++ [e]).getLast? = some e := by simp
  have hEpres : ∀ e' ∈ E' ++ [e], (get s.arr e').isSome := fun e' he' => by
    rw [get_union (hEm e' he').1]; rfl
  obtain ⟨-, hep, heunion⟩ := mem_unionSlots.1 heu
  have hfinal : b + (E' ++ [e]).length ≤ bScore P s e := by
    rcases hsrc' with ⟨ht0, -, he0⟩ | ⟨kx, hkx, hxk, he0, ht1, hrk⟩
    · -- the `-∞` source: `E` alone is compatible
      rw [hbdef, he0]
      simp only [Option.elim_none, Nat.zero_add]
      refine le_bScore (valid_append P s 0 e [] (E' ++ [e]) ⟨by simp, by simp⟩ (Or.inr rfl)
        hEp hEpres hEl (by simp) (by simp) ?_)
      intro k' hk'
      rcases need_union P s t e hep heunion with h | ⟨h1, h2⟩
      · omega
      · have : k' = 0 := by omega
        subst this
        exact ⟨e, by simp, by rw [h2, ht0]⟩
    · -- a rank-`t` source: its optimal compatible chain, then `E`
      rw [hbdef, he0]
      simp only [Option.elim_some]
      set x₀ := (unionSlots P s t)[kx] with hx₀
      obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      obtain ⟨C, ⟨hCc, hCl, hCh⟩, hClen⟩ := src_bScore P s I hf x₀ k (hk ▸ hrk)
      rw [← hClen]
      have hnx := need_of_rank P s x₀ k (hk ▸ hrk)
      have hv : Valid P s e (C ++ (E' ++ [e])) := by
        refine valid_append P s x₀ e C _ hCc (Or.inl hCl) hEp hEpres hEl ?_ ?_ ?_
        · intro _ e' he'
          obtain ⟨-, -, hxv, k', hk', rfl, hxk'⟩ := hEm e' he'
          refine ⟨(getElem_unionSlots_mono P s t hkx hk').2 (by omega), fun a ha b hb => ?_⟩
          rw [get_union (List.getElem_mem hkx), Option.mem_some_iff] at ha
          rw [get_union (List.getElem_mem hk'), Option.mem_some_iff] at hb
          subst ha hb
          rw [he0] at hxv
          exact fin_lt_fin.1 hxv
        · intro _; rw [get_union (List.getElem_mem hkx)]; rfl
        · intro k' hk'
          rw [hnx] at hCh
          rcases need_union P s t e hep heunion with h | ⟨h1, h2⟩
          · obtain ⟨j, hj, hr⟩ := hCh k' (by omega)
            exact ⟨j, List.mem_append_left _ hj, hr⟩
          · rcases Nat.lt_or_ge k' (k + 1) with h' | h'
            · obtain ⟨j, hj, hr⟩ := hCh k' h'
              exact ⟨j, List.mem_append_left _ hj, hr⟩
            · have : k' = t := by omega
              subst this
              exact ⟨e, by simp, h2⟩
      have := le_bScore hv
      simpa using this
  have := le_rhs8 heu her
  omega

/-- **Q8, upper bound.** -/
theorem dummy_le (P : Par) (s : St) (I : Inv P s) (hf : s.failed = false) (t r : ℕ) :
    dummyScore P s t r ≤ rhs8 P s t r := by
  unfold dummyScore
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i q hq
    have hqm := List.mem_of_getLast? hq
    rw [List.mem_filter, List.mem_range] at hqm
    obtain ⟨hqN, hqd⟩ := hqm
    have hqd' := of_decide_eq_true hqd
    obtain ⟨kq, hkq, rfl, hqr⟩ := dummy_decode P s t r q hqN hqd'.1 hqd'.2
    apply foldr_max_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_filter, List.mem_range] at hx
    have hx' := of_decide_eq_true hx.2
    exact src_term_le P s I hf t r kq hkq hqr x hx.1 hx'.1 hx'.2

end RangeLIS.Basket
