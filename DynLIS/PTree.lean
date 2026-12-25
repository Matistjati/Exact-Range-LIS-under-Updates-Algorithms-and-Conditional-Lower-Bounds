import DynLIS.Monge

/-!
# The single-threshold segment tree

`SOLUTION.md` §6, P13 of PLAN.md. Abstract in `M`: nothing here depends on `Spec`.
(Split out of `ProbeTree.lean` at M2 to keep files under 600 lines; the definitions and
statements are unchanged.)

Leaves carry `(u_t, G_t)`; each internal node carries a threshold and a lazy additive
tag that applies to its whole subtree. There is no empty tree: a block with no present
element (`m = 0`) has no tree.
-/

namespace DynLIS

/-- Single-threshold segment tree. `leaf u G`: candidate `u_t` with leaf value `G_t`.
`node thr tag l r`: children `l` (lower `t`) and `r` (higher `t`), threshold `thr`, and
a lazy tag added to every leaf below. -/
inductive PTree where
  | leaf (u G : ℤ)
  | node (thr : WithTop ℤ) (tag : ℤ) (l r : PTree)
  deriving Repr

namespace PTree

/-- Leftmost candidate (`umin` of the subtree when sorted). -/
def umin : PTree → ℤ
  | leaf u _ => u
  | node _ _ l _ => umin l

/-- Rightmost candidate: `umax(P)` when sorted. -/
def umax : PTree → ℤ
  | leaf u _ => u
  | node _ _ _ r => umax r

/-- Height (a leaf has height 0). -/
def height : PTree → ℕ
  | leaf _ _ => 0
  | node _ _ l r => max (height l) (height r) + 1

/-- Leaves left to right as `(u_t, effective G_t)`, tags pushed down. -/
def leaves : PTree → List (ℤ × ℤ)
  | leaf u G => [(u, G)]
  | node _ tag l r => (leaves l ++ leaves r).map (fun p => (p.1, p.2 + tag))

/-- Candidates strictly increasing left to right. -/
def Sorted (t : PTree) : Prop := (t.leaves.map Prod.fst).Pairwise (· < ·)

/-- `E_P(v)`: the true maximum over the subtree, `max_t (G_t + M(u_t, v))`, with the
subtree's own tags included ("as tagged"). -/
def val (M : ℤ → ℤ → ℤ) : PTree → ℤ → ℤ
  | leaf u G, v => G + M u v
  | node _ tag l r, v => tag + max (val M l v) (val M r v)

/-- **Evaluate**: descend, going right iff `v ≥ thr`, accumulating tags. -/
def eval (M : ℤ → ℤ → ℤ) : PTree → ℤ → ℤ
  | leaf u G, v => G + M u v
  | node thr tag l r, v => tag + if thr ≤ (v : WithTop ℤ) then eval M r v else eval M l v

/-- `thr = min {v ≥ m : E_L(v) ≤ E_R(v)}`, or `⊤` if there is no such `v`. -/
def IsMinThr (EL ER : ℤ → ℤ) (m : ℤ) (thr : WithTop ℤ) : Prop :=
  (∀ v : ℤ, m ≤ v → (v : WithTop ℤ) < thr → ER v < EL v) ∧
    (∀ t : ℤ, thr = t → m ≤ t ∧ EL t ≤ ER t)

/-- Every stored threshold is the paper's `thr(P) = min{v ≥ umax(P) : E_R(v) ≥ E_L(v)}`,
where `E_L, E_R` are the children *as tagged*. -/
def Valid (M : ℤ → ℤ → ℤ) : PTree → Prop
  | leaf _ _ => True
  | node thr _ l r => Valid M l ∧ Valid M r ∧ IsMinThr (val M l) (val M r) (umax r) thr

/-- `max {G_t + M(u_t, v) : (u_t, G_t) ∈ ps, l ≤ u_t ≤ r'}`, `⊥` if none. -/
def leafMax (M : ℤ → ℤ → ℤ) (ps : List (ℤ × ℤ)) (l r' v : ℤ) : WithBot ℤ :=
  ((ps.filter (fun p => l ≤ p.1 ∧ p.1 ≤ r')).map
    (fun p => ((p.2 + M p.1 v : ℤ) : WithBot ℤ))).foldr max ⊥

/-- **Query** over candidates in `[l, r']`: canonical nodes are evaluated by descent,
partially covered nodes recurse (adding their tag), disjoint nodes give `⊥`. -/
def query (M : ℤ → ℤ → ℤ) : PTree → ℤ → ℤ → ℤ → WithBot ℤ
  | leaf u G, l, r', v => if l ≤ u ∧ u ≤ r' then ((G + M u v : ℤ) : WithBot ℤ) else ⊥
  | node thr tag lt rt, l, r', v =>
    if l ≤ umin lt ∧ umax rt ≤ r' then ((eval M (node thr tag lt rt) v : ℤ) : WithBot ℤ)
    else if r' < umin lt ∨ umax rt < l then ⊥
    else (tag : WithBot ℤ) + max (query M lt l r' v) (query M rt l r' v)

/-- Threshold repair (Lemma 6.4): the least candidate `c ∈ {m} ∪ {w ∈ W : w > m}` with
`E_L(c) ≤ E_R(c)`, or `⊤`. Linear in the candidates; the binary search of §6 is a
cost refinement (P19), not a correctness one. -/
def thrOf (W : Finset ℤ) (EL ER : ℤ → ℤ) (m : ℤ) : WithTop ℤ :=
  ((insert m (W.filter (m < ·))).filter (fun c => EL c ≤ ER c)).min

/-- **Interval-add** `δ` to every leaf with `u ∈ [lo, hi]`. Fully covered nodes get a
tag (threshold kept), disjoint nodes are untouched, partially covered nodes recurse and
then recompute their threshold bottom-up by `thrOf`, evaluating the new children by
descent. The second component counts recomputed thresholds. -/
def rangeAdd (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) : PTree → PTree × ℕ
  | leaf u G => (if lo ≤ u ∧ u ≤ hi then leaf u (G + δ) else leaf u G, 0)
  | node thr tag l r =>
    if lo ≤ umin l ∧ umax r ≤ hi then (node thr (tag + δ) l r, 0)
    else if hi < umin l ∨ umax r < lo then (node thr tag l r, 0)
    else
      let pl := rangeAdd M W lo hi δ l
      let pr := rangeAdd M W lo hi δ r
      (node (thrOf W (eval M pl.1) (eval M pr.1) (umax pr.1)) tag pl.1 pr.1, pl.2 + pr.2 + 1)

/-! ### Basic facts about leaves, `umin`, `umax`, `val` -/

theorem leaves_node (thr : WithTop ℤ) (tag : ℤ) (l r : PTree) :
    (node thr tag l r).leaves = (l.leaves ++ r.leaves).map (fun p => (p.1, p.2 + tag)) := rfl

theorem fst_leaves_node (thr : WithTop ℤ) (tag : ℤ) (l r : PTree) :
    (node thr tag l r).leaves.map Prod.fst = l.leaves.map Prod.fst ++ r.leaves.map Prod.fst := by
  simp [leaves, List.map_map, Function.comp_def]

theorem umin_mem : ∀ t : PTree, umin t ∈ t.leaves.map Prod.fst
  | leaf u G => by simp [umin, leaves]
  | node thr tag l r => by
    rw [fst_leaves_node]
    exact List.mem_append_left _ (umin_mem l)

theorem umax_mem : ∀ t : PTree, umax t ∈ t.leaves.map Prod.fst
  | leaf u G => by simp [umax, leaves]
  | node thr tag l r => by
    rw [fst_leaves_node]
    exact List.mem_append_right _ (umax_mem r)

theorem sorted_node {thr : WithTop ℤ} {tag : ℤ} {l r : PTree} (h : (node thr tag l r).Sorted) :
    l.Sorted ∧ r.Sorted ∧
      ∀ a ∈ l.leaves.map Prod.fst, ∀ b ∈ r.leaves.map Prod.fst, a < b := by
  unfold Sorted at *
  rw [fst_leaves_node, List.pairwise_append] at h
  exact h

theorem le_umax : ∀ t : PTree, t.Sorted → ∀ u ∈ t.leaves.map Prod.fst, u ≤ umax t
  | leaf u G, _, x, hx => by
    simp [leaves] at hx
    simp [umax, hx]
  | node thr tag l r, hs, x, hx => by
    obtain ⟨_, hr, hlr⟩ := sorted_node hs
    rw [fst_leaves_node, List.mem_append] at hx
    show x ≤ umax r
    rcases hx with hx | hx
    · exact (hlr x hx _ (umax_mem r)).le
    · exact le_umax r hr x hx

theorem umin_le : ∀ t : PTree, t.Sorted → ∀ u ∈ t.leaves.map Prod.fst, umin t ≤ u
  | leaf u G, _, x, hx => by
    simp [leaves] at hx
    simp [umin, hx]
  | node thr tag l r, hs, x, hx => by
    obtain ⟨hl, _, hlr⟩ := sorted_node hs
    rw [fst_leaves_node, List.mem_append] at hx
    show umin l ≤ x
    rcases hx with hx | hx
    · exact umin_le l hl x hx
    · exact (hlr _ (umin_mem l) x hx).le

theorem le_val (M : ℤ → ℤ → ℤ) :
    ∀ (t : PTree) (v : ℤ), ∀ p ∈ t.leaves, p.2 + M p.1 v ≤ val M t v
  | leaf u G, v, p, hp => by
    simp [leaves] at hp
    subst hp
    simp [val]
  | node thr tag l r, v, p, hp => by
    rw [leaves_node, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [val]
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · have := le_val M l v q hq
      have := le_max_left (val M l v) (val M r v)
      omega
    · have := le_val M r v q hq
      have := le_max_right (val M l v) (val M r v)
      omega

theorem val_attained (M : ℤ → ℤ → ℤ) :
    ∀ (t : PTree) (v : ℤ), ∃ p ∈ t.leaves, val M t v = p.2 + M p.1 v
  | leaf u G, v => ⟨(u, G), by simp [leaves], rfl⟩
  | node thr tag l r, v => by
    obtain ⟨p, hp, hpv⟩ := val_attained M l v
    obtain ⟨q, hq, hqv⟩ := val_attained M r v
    rcases le_total (val M l v) (val M r v) with h | h
    · refine ⟨(q.1, q.2 + tag), ?_, ?_⟩
      · rw [leaves_node]
        exact List.mem_map.2 ⟨q, List.mem_append_right _ hq, rfl⟩
      · simp only [val, max_eq_right h]
        omega
    · refine ⟨(p.1, p.2 + tag), ?_, ?_⟩
      · rw [leaves_node]
        exact List.mem_map.2 ⟨p, List.mem_append_left _ hp, rfl⟩
      · simp only [val, max_eq_left h]
        omega

/-- `val` only reads `M(·, v)`. -/
theorem val_congr (M : ℤ → ℤ → ℤ) {v v' : ℤ} (h : ∀ u, M u v = M u v') :
    ∀ t : PTree, val M t v = val M t v'
  | leaf u G => by simp [val, h]
  | node thr tag l r => by simp [val, val_congr M h l, val_congr M h r]

theorem foldr_max_le_iff {L : List (WithBot ℤ)} {z : WithBot ℤ} :
    L.foldr max ⊥ ≤ z ↔ ∀ y ∈ L, y ≤ z := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem le_foldr_max {L : List (WithBot ℤ)} {y : WithBot ℤ} (h : y ∈ L) : y ≤ L.foldr max ⊥ := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_eq_coe {L : List (WithBot ℤ)} {x : ℤ} (hx : (x : WithBot ℤ) ∈ L)
    (hle : ∀ y ∈ L, y ≤ x) : L.foldr max ⊥ = x :=
  le_antisymm (foldr_max_le_iff.2 hle) (le_foldr_max hx)

/-- Crossing (Lemma 6.3) for subtrees, as tagged: with the left leaves below the right
ones, `E_R − E_L` is nondecreasing on `v ≥ umax(R)`. -/
theorem val_crossing (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (l r : PTree)
    (hlr : ∀ a ∈ l.leaves.map Prod.fst, ∀ b ∈ r.leaves.map Prod.fst, a ≤ b)
    (v v' : ℤ) (hv : ∀ b ∈ r.leaves.map Prod.fst, b ≤ v) (hvv' : v ≤ v') :
    val M r v - val M l v ≤ val M r v' - val M l v' := by
  obtain ⟨q, hq, hqv⟩ := val_attained M r v
  obtain ⟨p, hp, hpv⟩ := val_attained M l v'
  have h1 := le_val M r v' q hq
  have h2 := le_val M l v p hp
  have hpq := hlr p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq)
  have hqv' := hv q.1 (List.mem_map_of_mem hq)
  have hm := hM p.1 q.1 v v' hpq hqv' hvv'
  omega

theorem foldr_max_append (A B : List (WithBot ℤ)) :
    (A ++ B).foldr max ⊥ = max (A.foldr max ⊥) (B.foldr max ⊥) := by
  induction A with
  | nil => simp
  | cons a A ih => simp [ih, max_assoc]

theorem leafMax_append (M : ℤ → ℤ → ℤ) (A B : List (ℤ × ℤ)) (l r' v : ℤ) :
    leafMax M (A ++ B) l r' v = max (leafMax M A l r' v) (leafMax M B l r' v) := by
  simp only [leafMax, List.filter_append, List.map_append, foldr_max_append]

theorem leafMax_map_tag (M : ℤ → ℤ → ℤ) (ps : List (ℤ × ℤ)) (tag l r' v : ℤ) :
    leafMax M (ps.map (fun p => (p.1, p.2 + tag))) l r' v =
      (tag : WithBot ℤ) + leafMax M ps l r' v := by
  induction ps with
  | nil => simp [leafMax]
  | cons p ps ih =>
    simp only [leafMax] at ih ⊢
    by_cases hc : l ≤ p.1 ∧ p.1 ≤ r'
    · simp only [List.map_cons, List.filter_cons, hc, and_self, decide_true, ↓reduceIte,
        List.foldr_cons, ih]
      rw [← max_add_add_left, ← WithBot.coe_add]
      congr 2
      ring
    · rw [List.map_cons, List.filter_cons_of_neg (by simpa using hc),
        List.filter_cons_of_neg (by simpa using hc)]
      exact ih

theorem foldr_max_map_eq_sup {α : Type*} [DecidableEq α] (L : List α) (f : α → WithBot ℤ) :
    (L.map f).foldr max ⊥ = L.toFinset.sup f := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sup_insert]

/-- `val` is the maximum over the leaves (sanity link between `val` and `E_P`). -/
theorem val_eq_leaves (M : ℤ → ℤ → ℤ) (t : PTree) (v : ℤ) :
    ((val M t v : ℤ) : WithBot ℤ) =
      (t.leaves.map (fun p => ((p.2 + M p.1 v : ℤ) : WithBot ℤ))).foldr max ⊥ := by
  obtain ⟨p, hp, hpv⟩ := val_attained M t v
  symm
  apply foldr_max_eq_coe
  · rw [hpv]
    exact List.mem_map_of_mem (f := fun p => ((p.2 + M p.1 v : ℤ) : WithBot ℤ)) hp
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact WithBot.coe_le_coe.2 (le_val M t v q hq)

/-- **P13a** (§6 Evaluate). On a valid sorted tree, descent returns `E_P(v)` for every
`v ≥ umax(P)`. -/
theorem eval_eq_val (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (t : PTree) (hs : t.Sorted)
    (hv : Valid M t) (v : ℤ) (hv' : umax t ≤ v) : eval M t v = val M t v := by
  induction t generalizing v with
  | leaf u G => rfl
  | node thr tag l r ihl ihr =>
    obtain ⟨hl, hr, hlr⟩ := sorted_node hs
    simp only [Valid, IsMinThr] at hv
    obtain ⟨hvl, hvr, hthr1, hthr2⟩ := hv
    have hvr' : umax r ≤ v := hv'
    have hvl' : umax l ≤ v := (hlr _ (umax_mem l) _ (umax_mem r)).le.trans hvr'
    simp only [eval, val, ihl hl hvl v hvl', ihr hr hvr v hvr']
    split_ifs with h
    · induction thr using WithTop.recTopCoe with
      | top => simp at h
      | coe t =>
        obtain ⟨hmt, hle⟩ := hthr2 t rfl
        have htv : t ≤ v := WithTop.coe_le_coe.1 h
        have := val_crossing M hM l r (fun a ha b hb => (hlr a ha b hb).le) t v
          (fun b hb => (le_umax r hr b hb).trans hmt) htv
        rw [max_eq_right (by omega)]
    · have := hthr1 v hvr' (lt_of_not_ge h)
      rw [max_eq_left this.le]

/-- **P13b** (§6 Query). With the clip `r' ≤ v`, the query returns the maximum over the
candidates in `[l, r']`. -/
theorem query_eq (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (t : PTree) (hs : t.Sorted)
    (hv : Valid M t) (l r' v : ℤ) (hr : r' ≤ v) :
    query M t l r' v = leafMax M t.leaves l r' v := by
  induction t with
  | leaf u G =>
    by_cases h : l ≤ u ∧ u ≤ r'
    · simp only [query, h, and_self, ↓reduceIte, leafMax, leaves]
      rw [List.filter_cons_of_pos (by simpa using h)]
      simp
    · simp only [query, h, ↓reduceIte, leafMax, leaves]
      rw [List.filter_cons_of_neg (by simpa using h)]
      simp
  | node thr tag lt rt ihl ihr =>
    obtain ⟨hsl, hsr, -⟩ := sorted_node hs
    have hv2 := hv
    simp only [Valid] at hv2
    obtain ⟨hvl, hvr, -⟩ := hv2
    have hmin : ∀ u ∈ (node thr tag lt rt).leaves.map Prod.fst, umin lt ≤ u :=
      umin_le (node thr tag lt rt) hs
    have hmax : ∀ u ∈ (node thr tag lt rt).leaves.map Prod.fst, u ≤ umax rt :=
      le_umax (node thr tag lt rt) hs
    simp only [query]
    split_ifs with h1 h2
    · rw [eval_eq_val M hM _ hs hv v (h1.2.trans hr), val_eq_leaves, leafMax,
        List.filter_eq_self.2]
      intro p hp
      have := hmin p.1 (List.mem_map_of_mem hp)
      have := hmax p.1 (List.mem_map_of_mem hp)
      simp only [decide_eq_true_eq]
      omega
    · rw [leafMax, List.filter_eq_nil_iff.2]
      · rfl
      intro p hp
      have := hmin p.1 (List.mem_map_of_mem hp)
      have := hmax p.1 (List.mem_map_of_mem hp)
      simp only [decide_eq_true_eq]
      omega
    · rw [leaves_node, leafMax_map_tag, leafMax_append, ihl hsl hvl, ihr hsr hvr]

/-! ### Threshold repair and interval-add -/

/-- Threshold repair is exact (Lemma 6.4): with the left leaves below the right ones and
`M` piecewise constant in `v` with breakpoints `W`, `thrOf` returns the minimal
threshold of `Valid`. -/
theorem thrOf_spec (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (hM : MongeTri M) (hW : PieceConstV M W)
    (l r : PTree) (hl : l.Sorted) (hr : r.Sorted) (hvl : Valid M l) (hvr : Valid M r)
    (hlr : ∀ a ∈ l.leaves.map Prod.fst, ∀ b ∈ r.leaves.map Prod.fst, a < b) :
    IsMinThr (val M l) (val M r) (umax r) (thrOf W (eval M l) (eval M r) (umax r)) := by
  have hml : umax l ≤ umax r := (hlr _ (umax_mem l) _ (umax_mem r)).le
  have hev : ∀ c, umax r ≤ c → eval M l c = val M l c ∧ eval M r c = val M r c :=
    fun c hc => ⟨eval_eq_val M hM l hl hvl c (hml.trans hc), eval_eq_val M hM r hr hvr c hc⟩
  have hmemC : ∀ c, c ∈ (insert (umax r) (W.filter (umax r < ·))).filter
      (fun c => eval M l c ≤ eval M r c) ↔
      (c = umax r ∨ (c ∈ W ∧ umax r < c)) ∧ val M l c ≤ val M r c := by
    intro c
    simp only [Finset.mem_filter, Finset.mem_insert]
    have hmc : (c = umax r ∨ (c ∈ W ∧ umax r < c)) → umax r ≤ c := by
      rintro (rfl | ⟨_, h⟩)
      · exact le_rfl
      · exact h.le
    constructor
    · rintro ⟨h1, h2⟩
      rw [(hev c (hmc h1)).1, (hev c (hmc h1)).2] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [(hev c (hmc h1)).1, (hev c (hmc h1)).2]
      exact ⟨h1, h2⟩
  constructor
  · intro v hmv hvt
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ⟨hm0, ht0⟩, hleast⟩ := Int.exists_least_of_bdd
      (P := fun z => umax r ≤ z ∧ val M l z ≤ val M r z) ⟨umax r, fun z hz => hz.1⟩
      ⟨v, hmv, hcon⟩
    have hcand : t0 = umax r ∨ (t0 ∈ W ∧ umax r < t0) := by
      rcases eq_or_lt_of_le hm0 with h | h
      · exact Or.inl h.symm
      · refine Or.inr ⟨?_, h⟩
        by_contra hnW
        have hc : ∀ u, M u (t0 - 1) = M u t0 := fun u => hW u (t0 - 1) t0 (by
          intro w hw hw'
          rw [min_eq_left (by omega), max_eq_right (by omega)] at hw'
          have : w = t0 := by omega
          exact hnW (this ▸ hw))
        have := hleast (t0 - 1) ⟨by omega, by rw [val_congr M hc, val_congr M hc]; exact ht0⟩
        omega
    have hmin := Finset.min_le ((hmemC t0).2 ⟨hcand, ht0⟩)
    have : ((t0 : ℤ) : WithTop ℤ) ≤ v := WithTop.coe_le_coe.2 (hleast v ⟨hmv, hcon⟩)
    exact absurd (hmin.trans this) (not_le.2 hvt)
  · intro t ht
    have := (hmemC t).1 (Finset.mem_of_min ht)
    refine ⟨?_, this.2⟩
    rcases this.1 with h | ⟨_, h⟩
    · exact h.ge
    · exact h.le

theorem rangeAdd_leaves (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) :
    ∀ t : PTree, t.Sorted → (rangeAdd M W lo hi δ t).1.leaves =
      t.leaves.map (fun p => if lo ≤ p.1 ∧ p.1 ≤ hi then (p.1, p.2 + δ) else p)
  | leaf u G, _ => by by_cases h : lo ≤ u ∧ u ≤ hi <;> simp [rangeAdd, leaves, h]
  | node thr tag l r, hs => by
    obtain ⟨hl, hr, -⟩ := sorted_node hs
    have hfst : ∀ p ∈ l.leaves ++ r.leaves, umin l ≤ p.1 ∧ p.1 ≤ umax r := by
      intro p hp
      have hp' : p.1 ∈ (node thr tag l r).leaves.map Prod.fst := by
        rw [fst_leaves_node, ← List.map_append]
        exact List.mem_map_of_mem hp
      exact ⟨umin_le _ hs _ hp', le_umax _ hs _ hp'⟩
    simp only [rangeAdd]
    split_ifs with h1 h2
    · simp only [leaves_node, List.map_map]
      apply List.map_congr_left
      intro p hp
      have := hfst p hp
      have hc : lo ≤ p.1 ∧ p.1 ≤ hi := ⟨by omega, by omega⟩
      simp only [Function.comp_apply, hc, and_self, ↓reduceIte, Prod.mk.injEq, true_and]
      ring
    · simp only [leaves_node, List.map_map]
      apply List.map_congr_left
      intro p hp
      have := hfst p hp
      have hc : ¬ (lo ≤ p.1 ∧ p.1 ≤ hi) := by omega
      simp only [Function.comp_apply, hc, ↓reduceIte]
    · rw [leaves_node, leaves_node, rangeAdd_leaves M W lo hi δ l hl,
        rangeAdd_leaves M W lo hi δ r hr, ← List.map_append, List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _
      by_cases hc : lo ≤ p.1 ∧ p.1 ≤ hi
      · simp only [Function.comp_apply, hc, and_self, ↓reduceIte, Prod.mk.injEq, true_and]
        ring
      · simp only [Function.comp_apply, hc, ↓reduceIte]

theorem fst_rangeAdd (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) (t : PTree)
    (hs : t.Sorted) :
    (rangeAdd M W lo hi δ t).1.leaves.map Prod.fst = t.leaves.map Prod.fst := by
  rw [rangeAdd_leaves M W lo hi δ t hs, List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hc : lo ≤ p.1 ∧ p.1 ≤ hi <;> simp [hc]

theorem umin_le_umax (t : PTree) (hs : t.Sorted) : umin t ≤ umax t :=
  umin_le t hs _ (umax_mem t)

theorem rangeAdd_count_covered (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) (t : PTree)
    (h : lo ≤ umin t ∧ umax t ≤ hi) : (rangeAdd M W lo hi δ t).2 = 0 := by
  cases t with
  | leaf u G => simp [rangeAdd]
  | node thr tag l r =>
    have h' : lo ≤ umin l ∧ umax r ≤ hi := h
    simp [rangeAdd, h']

theorem rangeAdd_count_disjoint (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) (t : PTree)
    (h : hi < umin t ∨ umax t < lo) : (rangeAdd M W lo hi δ t).2 = 0 := by
  cases t with
  | leaf u G => simp [rangeAdd]
  | node thr tag l r =>
    have h' : hi < umin l ∨ umax r < lo := h
    simp only [rangeAdd]
    split_ifs <;> simp

/-- One boundary path: if the range has no left boundary inside `t`, at most
`height t` thresholds are recomputed. -/
theorem rangeAdd_count_left (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) :
    ∀ t : PTree, t.Sorted → lo ≤ umin t → (rangeAdd M W lo hi δ t).2 ≤ height t
  | leaf u G, _, _ => by simp [rangeAdd]
  | node thr tag l r, hs, hlo => by
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hlo' : lo ≤ umin l := hlo
    have hlr' : umax l < umin r := hlr _ (umax_mem l) _ (umin_mem r)
    have hl1 := umin_le_umax l hsl
    simp only [rangeAdd, height]
    split_ifs with h1 h2
    · simp
    · simp
    · by_cases hc : umax l ≤ hi
      · have h0 := rangeAdd_count_covered M W lo hi δ l ⟨hlo', hc⟩
        have := rangeAdd_count_left M W lo hi δ r hsr (by omega)
        simp only
        omega
      · have h0 := rangeAdd_count_disjoint M W lo hi δ r (Or.inl (by omega))
        have := rangeAdd_count_left M W lo hi δ l hsl hlo'
        simp only
        omega

/-- The other boundary path. -/
theorem rangeAdd_count_right (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (lo hi δ : ℤ) :
    ∀ t : PTree, t.Sorted → umax t ≤ hi → (rangeAdd M W lo hi δ t).2 ≤ height t
  | leaf u G, _, _ => by simp [rangeAdd]
  | node thr tag l r, hs, hhi => by
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hhi' : umax r ≤ hi := hhi
    have hlr' : umax l < umin r := hlr _ (umax_mem l) _ (umin_mem r)
    have hr1 := umin_le_umax r hsr
    simp only [rangeAdd, height]
    split_ifs with h1 h2
    · simp
    · simp
    · by_cases hc : lo ≤ umin r
      · have h0 := rangeAdd_count_covered M W lo hi δ r ⟨hc, hhi'⟩
        have := rangeAdd_count_right M W lo hi δ l hsl (by omega)
        simp only
        omega
      · have h0 := rangeAdd_count_disjoint M W lo hi δ l (Or.inr (by omega))
        have := rangeAdd_count_right M W lo hi δ r hsr hhi'
        simp only
        omega

/-- **P13c** (§6 Interval-add). If `M` is triangle-Monge and piecewise constant in `v`
with breakpoints `W`, interval-add keeps every threshold valid and adds `δ` to exactly
the leaves with `u ∈ [lo, hi]`. -/
theorem rangeAdd_spec (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (hM : MongeTri M)
    (hW : PieceConstV M W) (t : PTree) (hs : t.Sorted) (hv : Valid M t) (lo hi δ : ℤ) :
    Valid M (rangeAdd M W lo hi δ t).1 ∧
      (rangeAdd M W lo hi δ t).1.leaves =
        t.leaves.map (fun p => if lo ≤ p.1 ∧ p.1 ≤ hi then (p.1, p.2 + δ) else p) := by
  refine ⟨?_, rangeAdd_leaves M W lo hi δ t hs⟩
  induction t with
  | leaf u G =>
    simp only [rangeAdd]
    split_ifs <;> trivial
  | node thr tag l r ihl ihr =>
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hv2 := hv
    simp only [Valid] at hv2
    obtain ⟨hvl, hvr, hthr⟩ := hv2
    simp only [rangeAdd]
    split_ifs with h1 h2
    · exact ⟨hvl, hvr, hthr⟩
    · exact hv
    · have hsl' : (rangeAdd M W lo hi δ l).1.Sorted := by
        unfold Sorted
        rw [fst_rangeAdd M W lo hi δ l hsl]
        exact hsl
      have hsr' : (rangeAdd M W lo hi δ r).1.Sorted := by
        unfold Sorted
        rw [fst_rangeAdd M W lo hi δ r hsr]
        exact hsr
      refine ⟨ihl hsl hvl, ihr hsr hvr, thrOf_spec M W hM hW _ _ hsl' hsr' (ihl hsl hvl)
        (ihr hsr hvr) ?_⟩
      rw [fst_rangeAdd M W lo hi δ l hsl, fst_rangeAdd M W lo hi δ r hsr]
      exact hlr

/-- **P13d** (§6 Interval-add, time content). At most `2 · height` thresholds are
recomputed (the two boundary paths). -/
theorem rangeAdd_count (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (t : PTree) (hs : t.Sorted)
    (lo hi δ : ℤ) : (rangeAdd M W lo hi δ t).2 ≤ 2 * height t := by
  induction t with
  | leaf u G => simp [rangeAdd]
  | node thr tag l r ihl ihr =>
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hlr' : umax l < umin r := hlr _ (umax_mem l) _ (umin_mem r)
    have hl1 := umin_le_umax l hsl
    have hr1 := umin_le_umax r hsr
    simp only [rangeAdd, height]
    split_ifs with h1 h2
    · simp
    · simp
    · simp only
      by_cases hA : hi < umin r
      · have h0 := rangeAdd_count_disjoint M W lo hi δ r (Or.inl hA)
        have := ihl hsl
        omega
      · by_cases hB : umax l < lo
        · have h0 := rangeAdd_count_disjoint M W lo hi δ l (Or.inr hB)
          have := ihr hsr
          omega
        · have := rangeAdd_count_right M W lo hi δ l hsl (by omega)
          have := rangeAdd_count_left M W lo hi δ r hsr (by omega)
          omega

/-- **Build** (§6): balanced split of the sorted `(u, G)` list, thresholds bottom-up by
`thrOf`, all tags `0`. `none` for an empty block (`m = 0`). -/
def build (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (ps : List (ℤ × ℤ)) : Option PTree :=
  match ps with
  | [] => none
  | [(u, G)] => some (leaf u G)
  | p :: q :: rest =>
    match build M W ((p :: q :: rest).take ((rest.length + 2) / 2)),
        build M W ((p :: q :: rest).drop ((rest.length + 2) / 2)) with
    | some l, some r => some (node (thrOf W (eval M l) (eval M r) (umax r)) 0 l r)
    | _, _ => none
termination_by ps.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- **P13f** (§6 Build; was deferred in PLAN.md §7). A nonempty sorted list builds a
valid tree with exactly those leaves and height `⌈log₂ m⌉`. -/
theorem build_spec (M : ℤ → ℤ → ℤ) (W : Finset ℤ) (hM : MongeTri M) (hW : PieceConstV M W)
    (ps : List (ℤ × ℤ)) (hs : (ps.map Prod.fst).Pairwise (· < ·)) (hne : ps ≠ []) :
    ∃ t, build M W ps = some t ∧ t.leaves = ps ∧ Valid M t ∧
      height t ≤ Nat.clog 2 ps.length := by
  suffices H : ∀ n, ∀ ps : List (ℤ × ℤ), ps.length = n →
      (ps.map Prod.fst).Pairwise (· < ·) → ps ≠ [] →
      ∃ t, build M W ps = some t ∧ t.leaves = ps ∧ Valid M t ∧
        height t ≤ Nat.clog 2 ps.length from H _ ps rfl hs hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ps hn hs hne
  match ps, hne with
  | [(u, G)], _ => exact ⟨leaf u G, by simp [build], rfl, trivial, by simp [height]⟩
  | p :: q :: rest, _ =>
    have hk1 : 0 < (rest.length + 2) / 2 := by omega
    have hk2 : (rest.length + 2) / 2 < rest.length + 2 := by omega
    have hsplit := List.take_append_drop ((rest.length + 2) / 2) (p :: q :: rest)
    have hs' := hs
    rw [← hsplit, List.map_append, List.pairwise_append] at hs'
    obtain ⟨hsA, hsB, hAB⟩ := hs'
    obtain ⟨l, hbl, hll, hvl, hhl⟩ := ih _ (by simp at hn ⊢; omega) _ rfl hsA
      (by simp)
    obtain ⟨r, hbr, hlr, hvr, hhr⟩ := ih _ (by simp at hn ⊢; omega) _ rfl hsB
      (by simp; omega)
    have hsl : l.Sorted := by unfold Sorted; rw [hll]; exact hsA
    have hsr : r.Sorted := by unfold Sorted; rw [hlr]; exact hsB
    refine ⟨node (thrOf W (eval M l) (eval M r) (umax r)) 0 l r, ?_, ?_, ?_, ?_⟩
    · rw [build.eq_3, hbl, hbr]
    · rw [leaves_node, hll, hlr, hsplit]
      simp
    · exact ⟨hvl, hvr, thrOf_spec M W hM hW l r hsl hsr hvl hvr (by rw [hll, hlr]; exact hAB)⟩
    · have hc : Nat.clog 2 (rest.length + 2) =
          Nat.clog 2 ((rest.length + 2 + 2 - 1) / 2) + 1 := Nat.clog_of_one_lt (by omega) (by omega)
      have h1 : Nat.clog 2 (List.take ((rest.length + 2) / 2) (p :: q :: rest)).length ≤
          Nat.clog 2 ((rest.length + 2 + 2 - 1) / 2) := Nat.clog_mono_right 2 (by simp; omega)
      have h2 : Nat.clog 2 (List.drop ((rest.length + 2) / 2) (p :: q :: rest)).length ≤
          Nat.clog 2 ((rest.length + 2 + 2 - 1) / 2) := Nat.clog_mono_right 2 (by simp; omega)
      show max (height l) (height r) + 1 ≤ Nat.clog 2 (rest.length + 2)
      omega

end PTree

end DynLIS
