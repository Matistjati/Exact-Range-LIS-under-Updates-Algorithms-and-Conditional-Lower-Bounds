import RangeLIS.SqrtAlgDefs
import DynLIS.Link

/-!
# The √N structure, counted: search trees and the replay

Proofs. `Sim c m p` says that the counted computation `m` returns the value of the pair `p` of `DynLIS` (value and
counted cost) with at most `c` times its cost. Every operation on search trees of `SqrtAlgDefs.lean` simulates its
counterpart in `DynLIS/PathCopy.lean` and `DynLIS/CostPrims.lean`. For the replay (`replayS_spec`) the list of touched
values replaces the change list: a value outside it is in the new tree iff it is in the old one, so the least value
of a difference of two results is found by looking at the touched values only (`minDiffS_val`).
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

variable {α : Type}

/-- `m` returns the value of `p`, in at most `c` times the steps. -/
def Sim (c : ℕ) (m : Steps α) (p : α × ℕ) : Prop := m.val = p.1 ∧ m.cost ≤ c * p.2

theorem steps_eq_of {m m' : Steps α} (h : m.val = m'.val) (h' : m.cost = m'.cost) : m = m' := by
  cases m; cases m'; simp_all

/-! ### Search trees -/

theorem rankS_eq (u : ℤ) : ∀ t : Ordnode ℤ, rankS u t = ofPair (rankC u t)
  | .nil => rfl
  | .node s l y r => by
    apply steps_eq_of <;>
      simp only [rankS, rankC, rankS_eq u l, rankS_eq u r, val_bind, cost_bind, val_ite, cost_ite, val_pure,
        cost_pure, val_ofPair, cost_ofPair, cost_tick] <;> split_ifs <;> simp only <;> omega

theorem succS_eq (z : ℤ) : ∀ (t : Ordnode ℤ) (best : WithTop ℤ), succS z t best = ofPair (succC z t best)
  | .nil, _ => rfl
  | .node s l y r, best => by
    apply steps_eq_of <;>
      simp only [succS, succC, succS_eq z l, succS_eq z r, val_bind, cost_bind, val_ite, cost_ite,
        val_ofPair, cost_ofPair, cost_tick] <;> split_ifs <;> simp only <;> omega

theorem minS_eq : ∀ t : Ordnode ℤ, minS t = ofPair (minC t)
  | .nil => rfl
  | .node s l y r => by
    apply steps_eq_of <;> simp only [minS, minC, minS_eq l, val_bind, cost_bind, val_pure, cost_pure,
      val_ofPair, cost_ofPair, cost_tick]
    omega

theorem maxS_eq : ∀ t : Ordnode ℤ, maxS t = ofPair (maxC t)
  | .nil => rfl
  | .node s l y r => by
    apply steps_eq_of <;> simp only [maxS, maxC, maxS_eq r, val_bind, cost_bind, val_pure, cost_pure,
      val_ofPair, cost_ofPair, cost_tick]
    omega

theorem insertS_eq (x : ℤ) : ∀ t : Ordnode ℤ, insertS x t = ofPair (insertC x t)
  | .nil => rfl
  | .node s l y r => by
    rcases lt_trichotomy x y with h | h | h
    · have e : cmpLE x y = .lt := by simp [cmpLE, h.le, not_le.2 h]
      apply steps_eq_of <;> simp [insertS, insertC, e, h, insertS_eq x l, Nat.add_comm]
    · subst h
      have e : cmpLE x x = .eq := by simp [cmpLE]
      apply steps_eq_of <;> simp [insertS, insertC, e]
    · have e : cmpLE x y = .gt := by simp [cmpLE, not_le.2 h]
      apply steps_eq_of <;> simp [insertS, insertC, e, h, not_lt.2 h.le, insertS_eq x r, Nat.add_comm]

theorem splitMinS_eq : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    splitMinS l x r = ofPair (splitMinC l x r)
  | .nil, _, _ => rfl
  | .node s ll lx lr, x, r => by
    apply steps_eq_of <;> simp [splitMinS, splitMinC, splitMinS_eq ll lx lr, Nat.add_comm]

theorem splitMaxS_eq : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    splitMaxS l x r = ofPair (splitMaxC l x r)
  | _, _, .nil => rfl
  | l, x, .node s rl rx rr => by
    apply steps_eq_of <;> simp [splitMaxS, splitMaxC, splitMaxS_eq rl rx rr, Nat.add_comm]

theorem glueS_spec : ∀ l r : Ordnode ℤ, (glueS l r).val = (glueC l r).1 ∧ (glueS l r).cost = (glueC l r).2 + 1
  | .nil, r => by cases r <;> exact ⟨rfl, rfl⟩
  | .node _ _ _ _, .nil => ⟨rfl, rfl⟩
  | .node sl ll lx lr, .node sr rl rx rr => by
    by_cases h : sr < sl <;> simp [glueS, glueC, h, splitMaxS_eq, splitMinS_eq, Nat.add_comm]

theorem eraseS_spec (x : ℤ) : ∀ t : Ordnode ℤ,
    (eraseS x t).val = (eraseC x t).1 ∧ (eraseS x t).cost ≤ (eraseC x t).2 + 1
  | .nil => ⟨rfl, by simp [eraseS, eraseC]⟩
  | .node s l y r => by
    obtain ⟨l1, l2⟩ := eraseS_spec x l
    obtain ⟨r1, r2⟩ := eraseS_spec x r
    rcases lt_trichotomy x y with h | h | h
    · have e : cmpLE x y = .lt := by simp [cmpLE, h.le, not_le.2 h]
      simp only [eraseS, eraseC, e, h, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, l1]
      exact ⟨trivial, by omega⟩
    · subst h
      have e : cmpLE x x = .eq := by simp [cmpLE]
      obtain ⟨g1, g2⟩ := glueS_spec l r
      simp only [eraseS, eraseC, e, lt_irrefl, ↓reduceIte, val_bind, cost_bind, cost_tick, g1, g2]
      exact ⟨trivial, by omega⟩
    · have e : cmpLE x y = .gt := by simp [cmpLE, not_le.2 h]
      simp only [eraseS, eraseC, e, h, not_lt.2 h.le, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure,
        cost_pure, r1]
      exact ⟨trivial, by omega⟩

theorem eraseC_pos (x : ℤ) (t : Ordnode ℤ) : 1 ≤ (eraseC x t).2 := by
  cases t with
  | nil => exact le_rfl
  | node s l y r => unfold eraseC; cases cmpLE x y <;> exact Nat.le_add_left _ _

theorem insertC_pos (x : ℤ) (t : Ordnode ℤ) : 1 ≤ (insertC x t).2 := by
  cases t with
  | nil => exact le_rfl
  | node s l y r => unfold insertC; cases cmpLE x y <;> simp

theorem rankC_pos (x : ℤ) (t : Ordnode ℤ) : 1 ≤ (rankC x t).2 := by
  cases t with
  | nil => exact le_rfl
  | node s l y r => unfold rankC; split_ifs <;> exact Nat.le_add_left _ _

theorem eraseS_sim (x : ℤ) (t : Ordnode ℤ) : Sim 2 (eraseS x t) (eraseC x t) := by
  obtain ⟨h1, h2⟩ := eraseS_spec x t
  have := eraseC_pos x t
  exact ⟨h1, by omega⟩

theorem firstS_sim {c : ℕ} (hc : 1 ≤ c) {p : ℤ → Steps Bool} {p' : ℤ → Bool × ℕ} (h : ∀ y, Sim c (p y) (p' y))
    (lo : ℤ) : ∀ t : Ordnode ℤ, Sim c (firstS p lo t) (firstC p' lo t)
  | .nil => ⟨rfl, by simp only [firstS, firstC, cost_bind, cost_tick, cost_pure]; omega⟩
  | .node s l y r => by
    obtain ⟨l1, l2⟩ := firstS_sim hc h lo l
    obtain ⟨r1, r2⟩ := firstS_sim hc h lo r
    obtain ⟨p1, p2⟩ := h y
    unfold Sim
    simp only [firstS, firstC, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure, cost_tick, l1, r1, p1]
    split_ifs <;> simp only [true_and, Nat.mul_add, Nat.mul_one] <;> omega

theorem lastS_sim {c : ℕ} (hc : 1 ≤ c) {p : ℤ → Steps Bool} {p' : ℤ → Bool × ℕ} (h : ∀ y, Sim c (p y) (p' y))
    (lo : ℤ) : ∀ t : Ordnode ℤ, Sim c (lastS p lo t) (lastC p' lo t)
  | .nil => ⟨rfl, by simp only [lastS, lastC, cost_bind, cost_tick, cost_pure]; omega⟩
  | .node s l y r => by
    obtain ⟨l1, l2⟩ := lastS_sim hc h lo l
    obtain ⟨r1, r2⟩ := lastS_sim hc h lo r
    obtain ⟨p1, p2⟩ := h y
    unfold Sim
    simp only [lastS, lastC, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure, cost_tick, l1, r1, p1]
    split_ifs <;> simp only [true_and, Nat.mul_add, Nat.mul_one] <;> omega

theorem flatS_spec : ∀ (t : Ordnode ℤ) (acc : List ℤ), t.Sized →
    (flatS t acc).val = t.toList ++ acc ∧ (flatS t acc).cost = 2 * Ordnode.size t + 1
  | .nil, acc, _ => ⟨rfl, rfl⟩
  | .node s l y r, acc, h => by
    obtain ⟨hs, hl, hr⟩ := h
    obtain ⟨r1, r2⟩ := flatS_spec r acc hr
    obtain ⟨l1, l2⟩ := flatS_spec l (y :: (r.toList ++ acc)) hl
    simp only [flatS, val_bind, cost_bind, cost_tick, r1, r2, l1, l2, Ordnode.toList_node,
      show Ordnode.size (.node s l y r) = s from rfl]
    exact ⟨by simp, by omega⟩

theorem memS_cost (x : ℤ) : ∀ t : Ordnode ℤ, (memS x t).cost ≤ hgt t + 1
  | .nil => by simp [memS]
  | .node s l y r => by
    have h1 := memS_cost x l
    have h2 := memS_cost x r
    simp only [memS, cost_bind, cost_ite, cost_tick, cost_pure, hgt]
    split_ifs <;> omega

theorem memS_val (x : ℤ) : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ}, Ordnode.Bounded t o₁ o₂ →
    ((memS x t).val = true ↔ x ∈ tset t)
  | .nil, _, _, _ => by simp [memS, tset_nil]
  | .node s l y r, o₁, o₂, h => by
    obtain ⟨hl, hr⟩ := h
    have il := memS_val x hl
    have ir := memS_val x hr
    have bl : ∀ z ∈ tset l, z < y := (all_iff_tset (P := fun z => z < y)).1 (Ordnode.Bounded.mem_lt hl)
    have br : ∀ z ∈ tset r, y < z := (all_iff_tset (P := fun z => y < z)).1 (Ordnode.Bounded.mem_gt hr)
    have hm : x ∈ tset (.node s l y r) ↔ x = y ∨ x ∈ tset l ∨ x ∈ tset r := by
      rw [tset_node, Finset.mem_union, Finset.mem_insert]; tauto
    rw [hm]
    simp only [memS, val_bind, val_ite, val_pure]
    split_ifs with h1 h2
    · rw [il]
      constructor
      · exact fun h => Or.inr (Or.inl h)
      · rintro (h | h | h)
        · omega
        · exact h
        · have := br x h; omega
    · rw [ir]
      constructor
      · exact fun h => Or.inr (Or.inr h)
      · rintro (h | h | h)
        · omega
        · have := bl x h; omega
        · exact h
    · have : x = y := by omega
      simp [this]

/-! ### The replay -/

theorem replayS_spec : ∀ (l : List ℤ) (p : TRep) (ev : List ℤ),
    (replayS l p.t ev).val.1 = (l.foldl rstep p).t ∧
      p.succs + p.work ≤ (l.foldl rstep p).succs + (l.foldl rstep p).work ∧
      (replayS l p.t ev).cost + 3 * (p.succs + p.work) ≤
        3 * ((l.foldl rstep p).succs + (l.foldl rstep p).work) + 1
  | [], p, ev => ⟨rfl, le_rfl, by simp [replayS, Nat.add_comm]⟩
  | z :: l, p, ev => by
    rw [List.foldl_cons]
    cases hq : (succC z p.t ⊤).1 with
    | top =>
      have e : rstep p z = ⟨(insertC z p.t).1, p.ev ++ [(true, z)], p.succs + 1,
          p.work + (succC z p.t ⊤).2 + (insertC z p.t).2⟩ := by simp only [rstep, hq]
      obtain ⟨h1, h2, h3⟩ := replayS_spec l (rstep p z) (z :: ev)
      have e1 : replayS (z :: l) p.t ev = (do
          tick; let q ← succS z p.t ⊤; let t' ← insertS z p.t; replayS l t' (z :: ev)) := by
        apply steps_eq_of <;> simp [replayS, succS_eq, hq]
      rw [e1]
      simp only [val_bind, cost_bind, cost_tick, succS_eq, insertS_eq, val_ofPair, cost_ofPair]
      rw [e] at h1 h2 h3 ⊢
      simp only at h1 h2 h3 ⊢
      exact ⟨h1, by omega, by omega⟩
    | coe s =>
      have e : rstep p z = ⟨(insertC z (eraseC s p.t).1).1, p.ev ++ [(false, s), (true, z)],
          p.succs + 1,
          p.work + (succC z p.t ⊤).2 + (eraseC s p.t).2 + (insertC z (eraseC s p.t).1).2⟩ := by
        simp only [rstep, hq]
      obtain ⟨h1, h2, h3⟩ := replayS_spec l (rstep p z) (s :: z :: ev)
      obtain ⟨g1, g2⟩ := eraseS_sim s p.t
      have e1 : replayS (z :: l) p.t ev = (do
          tick; let q ← succS z p.t ⊤; let t1 ← eraseS s p.t; let t' ← insertS z t1
          replayS l t' (s :: z :: ev)) := by
        apply steps_eq_of <;> simp [replayS, succS_eq, hq]
      rw [e1]
      simp only [val_bind, cost_bind, cost_tick, succS_eq, insertS_eq, val_ofPair, cost_ofPair, g1]
      rw [e] at h1 h2 h3 ⊢
      simp only at h1 h2 h3 ⊢
      exact ⟨h1, by omega, by omega⟩

/-- The number of touched values. -/
theorem replayS_length : ∀ (l : List ℤ) (t : Ordnode ℤ) (ev : List ℤ),
    (replayS l t ev).val.2.length ≤ ev.length + 2 * l.length
  | [], _, _ => by simp [replayS]
  | z :: l, t, ev => by
    cases hq : (succS z t ⊤).val with
    | top =>
      have := replayS_length l (insertS z t).val (z :: ev)
      simp only [replayS, val_bind, hq, List.length_cons] at this ⊢
      omega
    | coe s =>
      have := replayS_length l (insertS z (eraseS s t).val).val (s :: z :: ev)
      simp only [replayS, val_bind, hq, List.length_cons] at this ⊢
      omega

/-- The touched values: the old list stays, and membership changes only at touched values. -/
theorem replayS_touched : ∀ (l : List ℤ) (t : Ordnode ℤ) (ev : List ℤ), Ordnode.Valid t →
    Ordnode.Valid (replayS l t ev).val.1 ∧ ev ⊆ (replayS l t ev).val.2 ∧
      ∀ v, v ∉ (replayS l t ev).val.2 → (v ∈ tset (replayS l t ev).val.1 ↔ v ∈ tset t)
  | [], t, ev, h => ⟨h, by simp [replayS], fun v _ => Iff.rfl⟩
  | z :: l, t, ev, h => by
    cases hq : (succS z t ⊤).val with
    | top =>
      have hv : (insertS z t).val = Ordnode.insert z t := by rw [insertS_eq, val_ofPair, insertC_fst]
      obtain ⟨h1, h2, h3⟩ := replayS_touched l (Ordnode.insert z t) (z :: ev) (Ordnode.insert.valid z h)
      simp only [replayS, val_bind, hq, hv]
      refine ⟨h1, fun v hv => h2 (List.mem_cons_of_mem _ hv), fun v hv => ?_⟩
      rw [h3 v hv, tset_insert h, Finset.mem_insert]
      have : v ≠ z := fun e => hv (h2 (by simp [e]))
      simp [this]
    | coe s =>
      have he : (eraseS s t).val = Ordnode.erase s t := by rw [(eraseS_spec s t).1, eraseC_fst]
      have hve := Ordnode.erase.valid s h
      have hv : (insertS z (Ordnode.erase s t)).val = Ordnode.insert z (Ordnode.erase s t) := by
        rw [insertS_eq, val_ofPair, insertC_fst]
      obtain ⟨h1, h2, h3⟩ := replayS_touched l (Ordnode.insert z (Ordnode.erase s t)) (s :: z :: ev)
        (Ordnode.insert.valid z hve)
      simp only [replayS, val_bind, hq, he, hv]
      refine ⟨h1, fun v hv => h2 (by simp [hv]), fun v hv => ?_⟩
      rw [h3 v hv, tset_insert hve, Finset.mem_insert, tset_erase h, Finset.mem_erase]
      have h4 : v ≠ z := fun e => hv (h2 (by simp [e]))
      have h5 : v ≠ s := fun e => hv (h2 (by simp [e]))
      simp [h4, h5]

/-! ### The least value of a difference -/

theorem minDiffS_cost (A B : Ordnode ℤ) (H : ℕ) (hA : hgt A ≤ H) (hB : hgt B ≤ H) :
    ∀ l : List ℤ, (minDiffS A B l).cost ≤ l.length * (2 * H + 3) + 1
  | [] => by simp [minDiffS]
  | z :: l => by
    have h1 := memS_cost z A
    have h2 := memS_cost z B
    have h3 := minDiffS_cost A B H hA hB l
    simp only [minDiffS, cost_bind, cost_tick, cost_pure, List.length_cons, add_one_mul]
    omega

theorem minDiffS_val {A B : Ordnode ℤ} (hA : Ordnode.Valid A) (hB : Ordnode.Valid B) :
    ∀ l : List ℤ, (minDiffS A B l).val = ((tset A \ tset B).filter (· ∈ l)).min
  | [] => by simp [minDiffS]
  | z :: l => by
    have ih := minDiffS_val hA hB l
    have h1 := memS_val z hA.ord
    have h2 := memS_val z hB.ord
    simp only [minDiffS, val_bind, val_pure, ih]
    have hz : (((memS z A).val && !(memS z B).val) = true) ↔ z ∈ tset A \ tset B := by
      rw [Finset.mem_sdiff, ← h1, ← h2]; simp
    by_cases h : z ∈ tset A \ tset B
    · rw [ite_eq_left (hz.2 h)]
      have e : (tset A \ tset B).filter (· ∈ z :: l) = insert z ((tset A \ tset B).filter (· ∈ l)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨a, b | b⟩
          · exact Or.inl b
          · exact Or.inr ⟨a, b⟩
        · rintro (rfl | ⟨a, b⟩)
          · exact ⟨h, Or.inl rfl⟩
          · exact ⟨a, Or.inr b⟩
      rw [e, Finset.min_insert]
    · rw [ite_eq_right (fun hc => h (hz.1 hc))]
      congr 1
      ext v
      simp only [Finset.mem_filter, List.mem_cons]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, Or.inr b⟩
      · rintro ⟨a, rfl | b⟩
        · exact absurd a h
        · exact ⟨a, b⟩

end RangeLIS.SqrtAlg
