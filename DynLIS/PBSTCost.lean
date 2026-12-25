import DynLIS.PBST

/-!
# The persistent search tree: costs, sharing, height (P21, part 2)

* Visits: every counted operation visits at most `hgt t + 1` nodes (`succC_cost`,
  `insertC_cost`, `eraseC_cost`), counted by the operation itself (`PathCopy.lean`).
* Copies, without a counter: the result of an insertion or deletion shares all but at most
  `3 (hgt t + 1)` of its subtrees with the input (`insertC_shares`, `eraseC_shares`), since
  each `balanceL`/`balanceR` builds at most three new nodes (`subtrees_balanceL`).
* Height: a valid tree has `4^h ≤ 4·3^h·(size+1)` (`pow_hgt_le`), hence
  `h ≤ 3 log₂(size+1) + 8` (`hgt_le_log`).
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Visits -/

theorem succC_cost (z : ℤ) : ∀ (t : Ordnode ℤ) (best : WithTop ℤ), (succC z t best).2 ≤ hgt t + 1
  | .nil, _ => le_rfl
  | .node _ l y r, best => by
    have h1 := succC_cost z l y
    have h2 := succC_cost z r best
    simp only [succC, hgt]
    split_ifs <;> simp only <;> omega

theorem insertC_cost (x : ℤ) : ∀ t : Ordnode ℤ, (insertC x t).2 ≤ hgt t + 1
  | .nil => le_rfl
  | .node sz l y r => by
    have hl := insertC_cost x l
    have hr := insertC_cost x r
    simp only [insertC, hgt]
    cases cmpLE x y <;> simp only <;> omega

theorem splitMinC_cost : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    (splitMinC l x r).2 ≤ hgt l + 1
  | .nil, _, _ => le_rfl
  | .node _ ll lx lr, x, r => by
    have := splitMinC_cost ll lx lr
    simp only [splitMinC, hgt]
    omega

theorem splitMaxC_cost : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    (splitMaxC l x r).2 ≤ hgt r + 1
  | _, _, .nil => le_rfl
  | l, x, .node _ rl rx rr => by
    have := splitMaxC_cost rl rx rr
    simp only [splitMaxC, hgt]
    omega

theorem glueC_cost : ∀ l r : Ordnode ℤ, (glueC l r).2 ≤ max (hgt l) (hgt r)
  | .nil, _ => Nat.zero_le _
  | .node _ _ _ _, .nil => Nat.zero_le _
  | .node sl ll lx lr, .node sr rl rx rr => by
    have h1 := splitMaxC_cost ll lx lr
    have h2 := splitMinC_cost rl rx rr
    simp only [glueC, hgt]
    split_ifs <;> simp only <;> omega

theorem eraseC_cost (x : ℤ) : ∀ t : Ordnode ℤ, (eraseC x t).2 ≤ hgt t + 1
  | .nil => le_rfl
  | .node sz l y r => by
    have hl := eraseC_cost x l
    have hr := eraseC_cost x r
    have hg := glueC_cost l r
    simp only [eraseC, hgt]
    cases cmpLE x y <;> simp only <;> omega

/-! ### Copies -/

/-- The root of a tree and its two children: what one `balanceL`/`balanceR` may build. -/
def top3 : Ordnode ℤ → List (Ordnode ℤ)
  | .nil => []
  | .node s a x b => [.node s a x b, a, b]

theorem length_top3_le (t : Ordnode ℤ) : (top3 t).length ≤ 3 := by
  cases t <;> simp [top3]

theorem mem_subtrees_node {u : Ordnode ℤ} {s l x r} :
    u ∈ subtrees (Ordnode.node s l x r) ↔
      u = .node s l x r ∨ u ∈ subtrees l ∨ u ∈ subtrees r := by
  simp [subtrees]

/-- `balanceL` builds at most three nodes; every other subtree of its result is one of its
inputs'. -/
theorem subtrees_balanceL (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ) :
    ∀ u ∈ subtrees (balanceL l x r),
      u ∈ top3 (balanceL l x r) ∨ u ∈ subtrees l ∨ u ∈ subtrees r := by
  intro u hu
  unfold balanceL at hu ⊢
  rcases r with _ | ⟨rs, rl, rx, rr⟩ <;> rcases l with _ | ⟨ls, ll, lx, lr⟩
  all_goals (try rcases ll with _ | ⟨lls, lll, llx, llr⟩)
  all_goals (try rcases lr with _ | ⟨lrs, lrl, lrx, lrr⟩)
  all_goals (simp only [id] at hu ⊢)
  all_goals (try split_ifs at hu ⊢)
  all_goals (simp [subtrees, top3, Ordnode.singleton] at hu ⊢; try tauto)

theorem subtrees_balanceR (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ) :
    ∀ u ∈ subtrees (balanceR l x r),
      u ∈ top3 (balanceR l x r) ∨ u ∈ subtrees l ∨ u ∈ subtrees r := by
  intro u hu
  unfold balanceR at hu ⊢
  rcases l with _ | ⟨ls, ll, lx, lr⟩ <;> rcases r with _ | ⟨rs, rl, rx, rr⟩
  all_goals (try rcases rr with _ | ⟨rrs, rrl, rrx, rrr⟩)
  all_goals (try rcases rl with _ | ⟨rls, rll, rlx, rlr⟩)
  all_goals (simp only [id] at hu ⊢)
  all_goals (try split_ifs at hu ⊢)
  all_goals (simp [subtrees, top3, Ordnode.singleton] at hu ⊢; try tauto)

/-- Sharing through one rebalance: the result's subtrees are its top three nodes, or come
from the new children, which share with the old children. -/
theorem shares_of_bal {res l' r' l r : Ordnode ℤ} {x : ℤ} {s : ℕ} {F : List (Ordnode ℤ)}
    (hres : ∀ u ∈ subtrees res, u ∈ top3 res ∨ u ∈ subtrees l' ∨ u ∈ subtrees r')
    (hl : ∀ u ∈ subtrees l', u ∈ F ∨ u ∈ subtrees l)
    (hr : ∀ u ∈ subtrees r', u ∈ F ∨ u ∈ subtrees r) :
    ∀ u ∈ subtrees res, u ∈ top3 res ++ F ∨ u ∈ subtrees (Ordnode.node s l x r) := by
  intro u hu
  rcases hres u hu with h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · rcases hl u h with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (mem_subtrees_node.2 (Or.inr (Or.inl h)))
  · rcases hr u h with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (mem_subtrees_node.2 (Or.inr (Or.inr h)))

theorem insertC_shares (x : ℤ) : ∀ t : Ordnode ℤ, Shares (insertC x t).1 t (3 * (hgt t + 1))
  | .nil => ⟨[Ordnode.singleton x], by simp only [List.length_singleton]; omega, fun u hu => by
      simp [insertC, Ordnode.singleton, subtrees] at hu ⊢; exact hu⟩
  | .node sz l y r => by
    obtain ⟨Fl, hFl, hl⟩ := insertC_shares x l
    obtain ⟨Fr, hFr, hr⟩ := insertC_shares x r
    have := length_top3_le (balanceL (insertC x l).1 y r)
    have := length_top3_le (balanceR l y (insertC x r).1)
    simp only [insertC]
    cases cmpLE x y
    · refine ⟨_, ?_, shares_of_bal (subtrees_balanceL _ _ _) hl (fun u h => Or.inr h)⟩
      simp only [List.length_append, hgt]
      omega
    · refine ⟨[.node sz l x r], by simp only [List.length_singleton]; omega, fun u hu => ?_⟩
      rcases mem_subtrees_node.1 hu with rfl | h | h
      · simp
      · exact Or.inr (mem_subtrees_node.2 (Or.inr (Or.inl h)))
      · exact Or.inr (mem_subtrees_node.2 (Or.inr (Or.inr h)))
    · refine ⟨_, ?_, shares_of_bal (subtrees_balanceR _ _ _) (fun u h => Or.inr h) hr⟩
      simp only [List.length_append, hgt]
      omega

theorem splitMaxC_shares : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    ∃ F : List (Ordnode ℤ), F.length ≤ 3 * hgt r ∧
      ∀ u ∈ subtrees (splitMaxC l x r).1.1, u ∈ F ∨ u ∈ subtrees l ∨ u ∈ subtrees r
  | l, _, .nil => ⟨[], by simp, fun u hu => Or.inr (Or.inl hu)⟩
  | l, x, .node sr rl rx rr => by
    obtain ⟨F, hF, h⟩ := splitMaxC_shares rl rx rr
    have := length_top3_le (balanceL l x (splitMaxC rl rx rr).1.1)
    refine ⟨top3 (balanceL l x (splitMaxC rl rx rr).1.1) ++ F, ?_, fun u hu => ?_⟩
    · simp only [List.length_append, hgt]
      omega
    · simp only [splitMaxC] at hu
      rcases subtrees_balanceL _ _ _ u hu with h1 | h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inr (Or.inl h1)
      · rcases h u h1 with h2 | h2 | h2
        · exact Or.inl (List.mem_append_right _ h2)
        · exact Or.inr (Or.inr (mem_subtrees_node.2 (Or.inr (Or.inl h2))))
        · exact Or.inr (Or.inr (mem_subtrees_node.2 (Or.inr (Or.inr h2))))

theorem splitMinC_shares : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ),
    ∃ F : List (Ordnode ℤ), F.length ≤ 3 * hgt l ∧
      ∀ u ∈ subtrees (splitMinC l x r).1.2, u ∈ F ∨ u ∈ subtrees l ∨ u ∈ subtrees r
  | .nil, _, r => ⟨[], by simp, fun u hu => Or.inr (Or.inr hu)⟩
  | .node sl ll lx lr, x, r => by
    obtain ⟨F, hF, h⟩ := splitMinC_shares ll lx lr
    have := length_top3_le (balanceR (splitMinC ll lx lr).1.2 x r)
    refine ⟨top3 (balanceR (splitMinC ll lx lr).1.2 x r) ++ F, ?_, fun u hu => ?_⟩
    · simp only [List.length_append, hgt]
      omega
    · simp only [splitMinC] at hu
      rcases subtrees_balanceR _ _ _ u hu with h1 | h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · rcases h u h1 with h2 | h2 | h2
        · exact Or.inl (List.mem_append_right _ h2)
        · exact Or.inr (Or.inl (mem_subtrees_node.2 (Or.inr (Or.inl h2))))
        · exact Or.inr (Or.inl (mem_subtrees_node.2 (Or.inr (Or.inr h2))))
      · exact Or.inr (Or.inr h1)

theorem glueC_shares : ∀ l r : Ordnode ℤ,
    ∃ F : List (Ordnode ℤ), F.length ≤ 3 * max (hgt l) (hgt r) ∧
      ∀ u ∈ subtrees (glueC l r).1, u ∈ F ∨ u ∈ subtrees l ∨ u ∈ subtrees r
  | .nil, r => ⟨[], by simp, fun u hu => Or.inr (Or.inr hu)⟩
  | .node sl ll lx lr, .nil => ⟨[], by simp, fun u hu => Or.inr (Or.inl hu)⟩
  | .node sl ll lx lr, .node sr rl rx rr => by
    simp only [glueC]
    split_ifs
    · obtain ⟨F, hF, h⟩ := splitMaxC_shares ll lx lr
      have := length_top3_le (balanceR (splitMaxC ll lx lr).1.1 (splitMaxC ll lx lr).1.2
        (.node sr rl rx rr))
      refine ⟨top3 (balanceR (splitMaxC ll lx lr).1.1 (splitMaxC ll lx lr).1.2
        (.node sr rl rx rr)) ++ F, ?_, fun u hu => ?_⟩
      · simp only [List.length_append, hgt]
        omega
      · dsimp only at hu
        rcases subtrees_balanceR _ _ _ u hu with h1 | h1 | h1
        · exact Or.inl (List.mem_append_left _ h1)
        · rcases h u h1 with h2 | h2 | h2
          · exact Or.inl (List.mem_append_right _ h2)
          · exact Or.inr (Or.inl (mem_subtrees_node.2 (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inl (mem_subtrees_node.2 (Or.inr (Or.inr h2))))
        · exact Or.inr (Or.inr h1)
    · obtain ⟨F, hF, h⟩ := splitMinC_shares rl rx rr
      have := length_top3_le (balanceL (.node sl ll lx lr) (splitMinC rl rx rr).1.1
        (splitMinC rl rx rr).1.2)
      refine ⟨top3 (balanceL (.node sl ll lx lr) (splitMinC rl rx rr).1.1
        (splitMinC rl rx rr).1.2) ++ F, ?_, fun u hu => ?_⟩
      · simp only [List.length_append, hgt]
        omega
      · dsimp only at hu
        rcases subtrees_balanceL _ _ _ u hu with h1 | h1 | h1
        · exact Or.inl (List.mem_append_left _ h1)
        · exact Or.inr (Or.inl h1)
        · rcases h u h1 with h2 | h2 | h2
          · exact Or.inl (List.mem_append_right _ h2)
          · exact Or.inr (Or.inr (mem_subtrees_node.2 (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inr (mem_subtrees_node.2 (Or.inr (Or.inr h2))))

theorem eraseC_shares (x : ℤ) : ∀ t : Ordnode ℤ, Shares (eraseC x t).1 t (3 * (hgt t + 1))
  | .nil => ⟨[], by simp, fun u hu => by simp [eraseC, subtrees] at hu⟩
  | .node sz l y r => by
    obtain ⟨Fl, hFl, hl⟩ := eraseC_shares x l
    obtain ⟨Fr, hFr, hr⟩ := eraseC_shares x r
    have := length_top3_le (balanceR (eraseC x l).1 y r)
    have := length_top3_le (balanceL l y (eraseC x r).1)
    simp only [eraseC]
    cases cmpLE x y
    · refine ⟨_, ?_, shares_of_bal (subtrees_balanceR _ _ _) hl (fun u h => Or.inr h)⟩
      simp only [List.length_append, hgt]
      omega
    · obtain ⟨F, hF, h⟩ := glueC_shares l r
      refine ⟨F, ?_, fun u hu => ?_⟩
      · simp only [hgt]
        omega
      · rcases h u hu with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (mem_subtrees_node.2 (Or.inr (Or.inl h1)))
        · exact Or.inr (mem_subtrees_node.2 (Or.inr (Or.inr h1)))
    · refine ⟨_, ?_, shares_of_bal (subtrees_balanceL _ _ _) (fun u h => Or.inr h) hr⟩
      simp only [List.length_append, hgt]
      omega

/-! ### Height and size -/

/-- Weight balance (`δ = 3`) gives `(4/3)^h ≤ 4 (size + 1)`. -/
theorem pow_hgt_le : ∀ t : Ordnode ℤ, Sized t → Balanced t →
    4 ^ hgt t ≤ 4 * 3 ^ hgt t * (size t + 1)
  | .nil, _, _ => by simp [hgt]
  | .node s l x r, hs, hb => by
    have IHl := pow_hgt_le l hs.2.1 hb.2.1
    have IHr := pow_hgt_le r hs.2.2 hb.2.2
    have hsz : size (Ordnode.node s l x r) = size l + size r + 1 := hs.1
    have bal : size l ≤ 3 * size r + 2 ∧ size r ≤ 3 * size l + 2 := by
      rcases hb.1 with h | ⟨h1, h2⟩
      · omega
      · exact ⟨by simp only [delta] at h1; omega, by simp only [delta] at h2; omega⟩
    rw [hsz]
    simp only [hgt]
    rcases le_total (hgt r) (hgt l) with h | h
    · rw [max_eq_left h]
      calc 4 ^ (hgt l + 1) = 4 * 4 ^ hgt l := by ring
        _ ≤ 4 * (4 * 3 ^ hgt l * (size l + 1)) := Nat.mul_le_mul_left 4 IHl
        _ = 3 ^ hgt l * (16 * (size l + 1)) := by ring
        _ ≤ 3 ^ hgt l * (12 * (size l + size r + 1 + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 3 ^ (hgt l + 1) * (size l + size r + 1 + 1) := by ring
    · rw [max_eq_right h]
      calc 4 ^ (hgt r + 1) = 4 * 4 ^ hgt r := by ring
        _ ≤ 4 * (4 * 3 ^ hgt r * (size r + 1)) := Nat.mul_le_mul_left 4 IHr
        _ = 3 ^ hgt r * (16 * (size r + 1)) := by ring
        _ ≤ 3 ^ hgt r * (12 * (size l + size r + 1 + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 3 ^ (hgt r + 1) * (size l + size r + 1 + 1) := by ring

/-- **Height bound.** A valid weight-balanced tree with `n` elements has height
`≤ 3 log₂ (n + 1) + 8`. -/
theorem hgt_le_log {t : Ordnode ℤ} (h : Valid t) : hgt t ≤ 3 * Nat.log 2 (size t + 1) + 8 := by
  have key := pow_hgt_le t h.sz h.bal
  set H := hgt t with hH
  set n := size t
  have hdm := Nat.div_add_mod H 3
  set m := H / 3
  set j := H % 3
  have hj : j < 3 := Nat.mod_lt _ (by norm_num)
  have e4 : 4 ^ H = 64 ^ m * 4 ^ j := by
    rw [← hdm, pow_add, pow_mul]; norm_num
  have e3 : 3 ^ H = 27 ^ m * 3 ^ j := by
    rw [← hdm, pow_add, pow_mul]; norm_num
  have h54 : 2 ^ m * 27 ^ m ≤ 64 ^ m := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) m
  have h34 : 3 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have hpos : 0 < 27 ^ m * 3 ^ j := by positivity
  have h2m : 2 ^ m ≤ 4 * (n + 1) := by
    have : 2 ^ m * (27 ^ m * 3 ^ j) ≤ 4 * (n + 1) * (27 ^ m * 3 ^ j) := by
      calc 2 ^ m * (27 ^ m * 3 ^ j) = (2 ^ m * 27 ^ m) * 3 ^ j := by ring
        _ ≤ 64 ^ m * 4 ^ j := Nat.mul_le_mul h54 h34
        _ = 4 ^ H := e4.symm
        _ ≤ 4 * 3 ^ H * (n + 1) := key
        _ = 4 * (n + 1) * (27 ^ m * 3 ^ j) := by rw [e3]; ring
    exact Nat.le_of_mul_le_mul_right this hpos
  have hlog : m ≤ Nat.log 2 (4 * (n + 1)) := Nat.le_log_of_pow_le (by norm_num) h2m
  have e : Nat.log 2 (4 * (n + 1)) = Nat.log 2 (n + 1) + 2 := by
    rw [show 4 * (n + 1) = (n + 1) * 2 * 2 by ring, Nat.log_mul_base (by norm_num) (by positivity),
      Nat.log_mul_base (by norm_num) (by omega)]
  omega

theorem toList_pairwise : ∀ {t : Ordnode ℤ} {o₁ o₂}, Bounded t o₁ o₂ →
    t.toList.Pairwise (· < ·)
  | .nil, _, _, _ => by simp [toList_nil]
  | .node _ l y r, _, _, h => by
    have gl := all_iff_forall.1 h.1.mem_lt
    have gr := all_iff_forall.1 h.2.mem_gt
    rw [toList_node, List.pairwise_append, List.pairwise_cons]
    refine ⟨toList_pairwise h.1, ⟨fun b hb => gr b (emem_iff_mem_toList.2 hb),
      toList_pairwise h.2⟩, fun a ha b hb => ?_⟩
    have ha' := gl a (emem_iff_mem_toList.2 ha)
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha'
    · exact lt_trans ha' (gr b (emem_iff_mem_toList.2 hb))

theorem size_eq_card {t : Ordnode ℤ} (h : Valid t) : size t = (tset t).card := by
  rw [tset, List.toFinset_card_of_nodup (toList_pairwise h.ord).nodup, length_toList h.sz]

end DynLIS
