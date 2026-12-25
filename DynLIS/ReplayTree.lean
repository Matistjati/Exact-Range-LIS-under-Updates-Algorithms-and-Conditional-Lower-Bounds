import DynLIS.PBSTCost
import DynLIS.Correctness

/-!
# Lemma 8.1: the tree replay (P21, part 3)

`treeReplay l T` (`PathCopy.lean`) on a valid tree `T`:
(a) its tree is valid and holds `Φ_{z_β}(…Φ_{z_1}(tset T)…)`, the spec-level `phiFold`;
(c) its change list, cancelled, is the net change `(R ∖ T, T ∖ R)`, with at most `β`
    insertions and at most `β` deletions;
(d) it makes exactly `β` successor queries and visits at most `3β(3 log₂(|T|+β+1) + 9)`
    nodes, both counted by the replay itself.
`T` itself is an argument, not an output: the replay cannot change it.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Cancellation -/

/-- One step of `cancel`. -/
def cancelStep (p : Finset ℤ × Finset ℤ) (e : Bool × ℤ) : Finset ℤ × Finset ℤ :=
  if e.1 then (if e.2 ∈ p.2 then (p.1, p.2.erase e.2) else (insert e.2 p.1, p.2))
  else (if e.2 ∈ p.1 then (p.1.erase e.2, p.2) else (p.1, insert e.2 p.2))

theorem cancel_append (ev es : List (Bool × ℤ)) :
    cancel (ev ++ es) = es.foldl cancelStep (cancel ev) := by
  simp only [cancel, List.foldl_append]
  rfl

/-- `c = (I, D)` is the net change from `T` to `cur`. -/
def NetOK (T cur : Finset ℤ) (c : Finset ℤ × Finset ℤ) : Prop :=
  cur = (T \ c.2) ∪ c.1 ∧ c.2 ⊆ T ∧ Disjoint c.1 T

theorem netOK_ins {T cur : Finset ℤ} {c : Finset ℤ × Finset ℤ} {v : ℤ} (h : NetOK T cur c)
    (hv : v ∉ cur) :
    NetOK T (insert v cur) (cancelStep c (true, v)) ∧
      (cancelStep c (true, v)).1.card ≤ c.1.card + 1 ∧
      (cancelStep c (true, v)).2.card ≤ c.2.card := by
  obtain ⟨hcur, hD, hI⟩ := h
  subst hcur
  simp only [cancelStep, ↓reduceIte]
  split_ifs with hvD
  · refine ⟨⟨?_, (Finset.erase_subset _ _).trans hD, hI⟩, Nat.le_succ_of_le le_rfl,
      Finset.card_erase_le⟩
    ext a
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    have := hD hvD
    by_cases hav : a = v
    · subst hav; tauto
    · tauto
  · refine ⟨⟨?_, hD, ?_⟩, Finset.card_insert_le _ _, le_rfl⟩
    · ext a
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
      tauto
    · rw [Finset.disjoint_insert_left]
      refine ⟨fun hvT => hv ?_, hI⟩
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact Or.inl ⟨hvT, hvD⟩

theorem netOK_del {T cur : Finset ℤ} {c : Finset ℤ × Finset ℤ} {v : ℤ} (h : NetOK T cur c)
    (hv : v ∈ cur) :
    NetOK T (cur.erase v) (cancelStep c (false, v)) ∧
      (cancelStep c (false, v)).1.card ≤ c.1.card ∧
      (cancelStep c (false, v)).2.card ≤ c.2.card + 1 := by
  obtain ⟨hcur, hD, hI⟩ := h
  subst hcur
  simp only [cancelStep, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hvI
  · refine ⟨⟨?_, hD, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hI⟩,
      Finset.card_erase_le, Nat.le_succ_of_le le_rfl⟩
    have hvT : v ∉ T := Finset.disjoint_left.1 hI hvI
    ext a
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    by_cases hav : a = v
    · subst hav; tauto
    · tauto
  · have hvT : v ∈ T ∧ v ∉ c.2 := by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hv
      tauto
    refine ⟨⟨?_, Finset.insert_subset hvT.1 hD, hI⟩, le_rfl, Finset.card_insert_le _ _⟩
    ext a
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
    by_cases hav : a = v
    · subst hav; tauto
    · tauto

/-! ### One step -/

theorem rstep_succs (p : TRep) (z : ℤ) : (rstep p z).succs = p.succs + 1 := by
  simp only [rstep]
  split <;> rfl

theorem cancel_snoc (ev : List (Bool × ℤ)) (e : Bool × ℤ) :
    cancel (ev ++ [e]) = cancelStep (cancel ev) e := by
  rw [cancel_append]
  rfl

theorem cancel_snoc2 (ev : List (Bool × ℤ)) (e e' : Bool × ℤ) :
    cancel (ev ++ [e, e']) = cancelStep (cancelStep (cancel ev) e) e' := by
  rw [cancel_append]
  rfl

/-- One patience step on the tree: the set changes by `Φ_z`, the net change is kept, each
side of the change list grows by at most one, and the step visits at most
`3 (3 log₂(|t|+1) + 9)` nodes. -/
theorem rstep_spec {p : TRep} (hv : Valid p.t) (z : ℤ) {T : Finset ℤ}
    (hn : NetOK T (tset p.t) (cancel p.ev)) :
    Valid (rstep p z).t ∧ tset (rstep p z).t = phi z (tset p.t) ∧
      NetOK T (tset (rstep p z).t) (cancel (rstep p z).ev) ∧
      (cancel (rstep p z).ev).1.card ≤ (cancel p.ev).1.card + 1 ∧
      (cancel (rstep p z).ev).2.card ≤ (cancel p.ev).2.card + 1 ∧
      (rstep p z).work ≤ p.work + 3 * (3 * Nat.log 2 (size p.t + 1) + 9) := by
  have hsucc := succC_eq hv z
  have hc1 := succC_cost z p.t ⊤
  have hh := hgt_le_log hv
  rcases succ_spec (tset p.t) z with ⟨htop, hlt⟩ | ⟨s, hs, hsT, hzs, hmin⟩
  · have hzn : z ∉ tset p.t := fun h => lt_irrefl _ (hlt z h)
    have hc2 := insertC_cost z p.t
    have hrs : rstep p z = ⟨(insertC z p.t).1, p.ev ++ [(true, z)], p.succs + 1,
        p.work + (succC z p.t ⊤).2 + (insertC z p.t).2⟩ := by
      simp only [rstep, hsucc, htop]
    obtain ⟨n1, n2, n3⟩ := netOK_ins hn hzn
    have hphi : phi z (tset p.t) = insert z (tset p.t) := by
      unfold phi
      rw [htop, filter_ne_top]
    rw [hrs]
    simp only [insertC_fst, cancel_snoc]
    refine ⟨insert.valid z hv, by rw [tset_insert hv, hphi], ?_, n2, by omega, by omega⟩
    rw [tset_insert hv]
    exact n1
  · have hsT' : s ∈ tset p.t := hsT
    have hc2 := eraseC_cost s p.t
    have hve := erase.valid s hv
    have hte := tset_erase hv s
    have hc3 := insertC_cost z (Ordnode.erase s p.t)
    have hh' := hgt_le_log hve
    have hsz : size (Ordnode.erase s p.t) ≤ size p.t := by
      rw [size_eq_card hv, size_eq_card hve, hte]
      exact Finset.card_erase_le
    have hlog : Nat.log 2 (size (Ordnode.erase s p.t) + 1) ≤ Nat.log 2 (size p.t + 1) :=
      Nat.log_mono_right (by omega)
    have hzn : z ∉ (tset p.t).erase s := by
      intro h
      obtain ⟨hzs', hzT⟩ := Finset.mem_erase.1 h
      exact hzs' (le_antisymm hzs (hmin z hzT le_rfl))
    have hrs : rstep p z = ⟨(insertC z (eraseC s p.t).1).1,
        p.ev ++ [(false, s), (true, z)], p.succs + 1,
        p.work + (succC z p.t ⊤).2 + (eraseC s p.t).2 + (insertC z (eraseC s p.t).1).2⟩ := by
      simp only [rstep, hsucc, hs]
    obtain ⟨d1, d2, d3⟩ := netOK_del hn hsT'
    obtain ⟨i1, i2, i3⟩ := netOK_ins d1 hzn
    have hphi : phi z (tset p.t) = insert z ((tset p.t).erase s) := by
      unfold phi
      rw [hs, filter_ne_coe]
    rw [hrs]
    simp only [insertC_fst, eraseC_fst, cancel_snoc2]
    refine ⟨insert.valid z hve, by rw [tset_insert hve, hte, hphi], ?_, by omega, by omega,
      by omega⟩
    rw [tset_insert hve, hte]
    exact i1

/-! ### The whole replay -/

theorem card_phi_le (z : ℤ) (T : Finset ℤ) : (phi z T).card ≤ T.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)

theorem fold_rstep (T : Ordnode ℤ) (L : ℕ) : ∀ (l : List ℤ) (p : TRep), Valid p.t →
    NetOK (tset T) (tset p.t) (cancel p.ev) → (cancel p.ev).1.card ≤ p.succs →
    (cancel p.ev).2.card ≤ p.succs → size p.t ≤ size T + p.succs → p.succs + l.length ≤ L →
    Valid (l.foldl rstep p).t ∧
      tset (l.foldl rstep p).t = l.foldl (fun T z => phi z T) (tset p.t) ∧
      NetOK (tset T) (tset (l.foldl rstep p).t) (cancel (l.foldl rstep p).ev) ∧
      (cancel (l.foldl rstep p).ev).1.card ≤ (l.foldl rstep p).succs ∧
      (cancel (l.foldl rstep p).ev).2.card ≤ (l.foldl rstep p).succs ∧
      (l.foldl rstep p).succs = p.succs + l.length ∧
      (l.foldl rstep p).work ≤ p.work + l.length * (3 * (3 * Nat.log 2 (size T + L + 1) + 9))
  | [], p, hv, hn, h1, h2, _, _ => ⟨hv, rfl, hn, h1, h2, rfl, by simp⟩
  | z :: l, p, hv, hn, h1, h2, hsz, hL => by
    obtain ⟨v', t', n', c1, c2, w⟩ := rstep_spec hv z hn
    have hs := rstep_succs p z
    have hsz' : size (rstep p z).t ≤ size T + (rstep p z).succs := by
      rw [size_eq_card v', t', hs]
      have := card_phi_le z (tset p.t)
      rw [← size_eq_card hv] at this
      omega
    have hL' : (rstep p z).succs + l.length ≤ L := by
      rw [hs]; simp only [List.length_cons] at hL; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
      fold_rstep T L l (rstep p z) v' n' (by omega) (by omega) hsz' hL'
    have hlog : Nat.log 2 (size p.t + 1) ≤ Nat.log 2 (size T + L + 1) :=
      Nat.log_mono_right (by simp only [List.length_cons] at hL; omega)
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨a1, by rw [a2, t'], a3, a4, a5, by rw [a6, hs]; ring, ?_⟩
    calc (l.foldl rstep (rstep p z)).work
        ≤ (rstep p z).work + l.length * (3 * (3 * Nat.log 2 (size T + L + 1) + 9)) := a7
      _ ≤ p.work + (l.length + 1) * (3 * (3 * Nat.log 2 (size T + L + 1) + 9)) := by
        nlinarith

/-- **Lemma 8.1** (P21). Replaying the patience steps `z ∈ l` on a valid tree `T` by path
copying: (a) gives a valid tree holding the spec-level replay `phiFold l (tset T)`;
(c) its cancelled change list `(I, D)` is the net change from `T`, with `|I|, |D| ≤ β`;
(d) makes exactly `β = |l|` successor queries and visits at most
`3β(3 log₂(|T|+β+1) + 9)` nodes. The input `T` is a value and is not changed. -/
theorem lemma81 (l : List ℤ) (T : Ordnode ℤ) (hT : Valid T) :
    Valid (treeReplay l T).t ∧
      tset (treeReplay l T).t = (phiFold l (tset T)).1 ∧
      tset (treeReplay l T).t =
        (tset T \ (cancel (treeReplay l T).ev).2) ∪ (cancel (treeReplay l T).ev).1 ∧
      (cancel (treeReplay l T).ev).2 ⊆ tset T ∧
      Disjoint (cancel (treeReplay l T).ev).1 (tset T) ∧
      (cancel (treeReplay l T).ev).1.card ≤ l.length ∧
      (cancel (treeReplay l T).ev).2.card ≤ l.length ∧
      (treeReplay l T).succs = l.length ∧
      (treeReplay l T).work ≤
        l.length * (3 * (3 * Nat.log 2 (size T + l.length + 1) + 9)) := by
  have hn : NetOK (tset T) (tset T) (cancel []) := by
    refine ⟨?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    simp [cancel]
  obtain ⟨a1, a2, ⟨a3, a3', a3''⟩, a4, a5, a6, a7⟩ :=
    fold_rstep T l.length l ⟨T, [], 0, 0⟩ hT hn (by simp [cancel]) (by simp [cancel])
      (by simp) (by simp)
  simp only [zero_add] at a6 a7
  rw [phiFold_eq]
  exact ⟨a1, a2, a3, a3', a3'', a6 ▸ a4, a6 ▸ a5, a6, a7⟩

end DynLIS
