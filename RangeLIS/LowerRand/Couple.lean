import RangeLIS.LowerRand.Prob

/-!
# The coupling of the ideal and the real execution of the adaptive chain

Proof file (no trusted definitions; `ideal` is an analysis device, not part of the algorithm).
For any finite family `A ω` of deterministic γ-OuMv algorithms (`ω` the coins), the
**ideal** oracle `ideal A` answers every pair with the true bit `uᵀ M v`, keeps the pairs of
the current run, and charges the number of coins `ω` for which `A ω`, fed the same run from its
preprocessing, answers this pair wrongly (`badSet`). The chain over `ideal A` is the paper's
ideal execution: its pairs are those of a correct chain, fixed by the input alone.

`couple`: the number of coins for which the real chain (over `A ω`, which receives pairs computed
from its own answers) gives different outputs from the ideal chain is at most the total cost of
the ideal chain. Proof: simulation through `descend`, `listW`, `chainAsk`, `colLoop`, `rowLoop`,
`chainAlg.step`, `runFrom`: a coin that is not bad at an ideal step answers that step like the
ideal oracle, so the real chain takes the same branch, sends the same next pair to the same
block, and the block's state is `A ω` after the same run. The bad coins of the steps are
collected in a set whose size is at most the sum of the ideal charges.

`ideal_correct`, `ideal_run_cost`: the ideal chain is correct (`chainAlg_correct`), and its total
charge is bounded by `chainAlg_cost` (the number of pairs, whatever the answers, times the
largest number of bad coins of one step).
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

/-! ### The ideal oracle -/

/-- The answer of `A` to `(u, v)` after the run `seg` from its preprocessing of `Mb`. -/
def ansAfter (A : OuMvAlg) (n1 n2 n3 : ℕ) (Mb : ℕ → ℕ → Bool) (seg : List Pair)
    (u v : ℕ → Bool) : Bool :=
  (A.step (A.runSt (A.pre n1 n2 n3 Mb).1 seg) u v).1.1

open Classical in
/-- The coins for which that answer is wrong. -/
noncomputable def badSet {Ω : Type} [Fintype Ω] (A : Ω → OuMvAlg) (n1 n2 n3 : ℕ)
    (Mb : ℕ → ℕ → Bool) (seg : List Pair) (u v : ℕ → Bool) : Finset Ω :=
  univ.filter (fun ω => ansAfter (A ω) n1 n2 n3 Mb seg u v ≠ uMv n1 n2 Mb u v)

/-- State of the ideal oracle: `(Mb, n1, n2, n3, run so far)`. -/
abbrev ISt := (ℕ → ℕ → Bool) × ℕ × ℕ × ℕ × List Pair

/-- **The ideal oracle**: always the true bit; charges the number of bad coins. -/
noncomputable def ideal {Ω : Type} [Fintype Ω] (A : Ω → OuMvAlg) : OuMvAlg where
  State := ISt
  pre n1 n2 n3 M := ((M, n1, n2, n3, []), 0)
  step s u v := ((uMv s.2.1 s.2.2.1 s.1 u v, (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2 ++ [(u, v)])),
    (badSet A s.2.1 s.2.2.1 s.2.2.2.1 s.1 s.2.2.2.2 u v).card)

/-! ### Simulation, generically -/

section Sim

variable {Ω : Type} [DecidableEq Ω] {σ : Ω → Type} {σ' : Type}
  (Rel : (ω : Ω) → σ ω → σ' → Prop)

/-- The real computations (one per coin) agree with the ideal one, and keep the relation,
outside a set of coins of size at most the ideal cost. -/
def SimR {α : Type} (real : (ω : Ω) → σ ω → (α × σ ω) × ℕ) (st' : σ') (idl : (α × σ') × ℕ) :
    Prop :=
  ∃ Bad : Finset Ω, Bad.card ≤ idl.2 ∧ ∀ ω, ω ∉ Bad → ∀ st, Rel ω st st' →
    (real ω st).1.1 = idl.1.1 ∧ Rel ω (real ω st).1.2 idl.1.2

theorem simR_triv {α : Type} (real : (ω : Ω) → σ ω → (α × σ ω) × ℕ) (st' : σ')
    (idl : (α × σ') × ℕ)
    (h : ∀ ω st, Rel ω st st' → (real ω st).1.1 = idl.1.1 ∧ Rel ω (real ω st).1.2 idl.1.2) :
    SimR Rel real st' idl :=
  ⟨∅, by simp, fun ω _ st hr => h ω st hr⟩

variable (q : (ω : Ω) → σ ω → (ℕ → Bool) → (Bool × σ ω) × ℕ)
  (q' : σ' → (ℕ → Bool) → (Bool × σ') × ℕ)

/-- The oracles simulate. -/
def SimQ : Prop := ∀ st' u, SimR Rel (fun ω st => q ω st u) st' (q' st' u)

variable {Rel q q'}

theorem descend_sim (hq : SimQ Rel q q') : ∀ (f : ℕ) (st' : σ') (S : List ℕ),
    SimR Rel (fun ω st => descend (q ω) f st S) st' (descend q' f st' S)
  | 0, st', S => simR_triv Rel _ _ _ (fun ω st h => by simp [descend]; exact h)
  | f + 1, st', S => by
    by_cases hS : S.length ≤ 1
    · exact simR_triv Rel _ _ _ (fun ω st h => by
        rw [descend_short _ _ _ _ hS, descend_short _ _ _ _ hS]; exact ⟨rfl, h⟩)
    · obtain ⟨B1, hB1, h1⟩ := hq st' (ind (S.take (S.length / 2)))
      obtain ⟨B2, hB2, h2⟩ := descend_sim hq f (q' st' (ind (S.take (S.length / 2)))).1.2
        (if (q' st' (ind (S.take (S.length / 2)))).1.1 then S.take (S.length / 2)
          else S.drop (S.length / 2))
      refine ⟨B1 ∪ B2, ?_, ?_⟩
      · rw [descend_succ _ _ _ _ hS]
        exact (card_union_le _ _).trans (by simp only; omega)
      · intro ω hω st hr
        rw [mem_union, not_or] at hω
        obtain ⟨ha, hr1⟩ := h1 ω hω.1 st hr
        beta_reduce at ha hr1 ⊢
        rw [descend_succ _ _ _ _ hS, descend_succ _ _ _ _ hS]
        simp only
        rw [ha]
        exact h2 ω hω.2 _ hr1

theorem listW_sim (hq : SimQ Rel q q') : ∀ (f : ℕ) (st' : σ') (S : List ℕ),
    SimR Rel (fun ω st => listW (q ω) f st S) st' (listW q' f st' S)
  | 0, st', S => simR_triv Rel _ _ _ (fun ω st h => by rw [listW_zero, listW_zero]; exact ⟨rfl, h⟩)
  | f + 1, st', [] => simR_triv Rel _ _ _ (fun ω st h => by
      rw [listW_nil, listW_nil]; exact ⟨rfl, h⟩)
  | f + 1, st', x :: xs => by
    have hS : x :: xs ≠ [] := List.cons_ne_nil _ _
    obtain ⟨B1, hB1, h1⟩ := hq st' (ind (x :: xs))
    cases hb : (q' st' (ind (x :: xs))).1.1 with
    | false =>
      refine ⟨B1, ?_, ?_⟩
      · rw [listW_false _ _ _ _ hS hb]; exact hB1
      · intro ω hω st hr
        obtain ⟨ha, hr1⟩ := h1 ω hω st hr
        beta_reduce at ha hr1 ⊢
        rw [listW_false _ _ _ _ hS hb, listW_false _ _ _ _ hS (ha.trans hb)]
        exact ⟨rfl, hr1⟩
    | true =>
      obtain ⟨B2, hB2, h2⟩ := descend_sim hq (x :: xs).length (q' st' (ind (x :: xs))).1.2 (x :: xs)
      obtain ⟨B3, hB3, h3⟩ := listW_sim hq f
        (descend q' (x :: xs).length (q' st' (ind (x :: xs))).1.2 (x :: xs)).1.2
        ((x :: xs).filter (fun y =>
          y != (descend q' (x :: xs).length (q' st' (ind (x :: xs))).1.2 (x :: xs)).1.1))
      refine ⟨B1 ∪ B2 ∪ B3, ?_, ?_⟩
      · rw [listW_true _ _ _ _ hS hb]
        refine (card_union_le _ _).trans ?_
        have := card_union_le B1 B2
        simp only
        omega
      · intro ω hω st hr
        simp only [mem_union, not_or] at hω
        obtain ⟨ha, hr1⟩ := h1 ω hω.1.1 st hr
        beta_reduce at ha hr1 ⊢
        obtain ⟨hd, hr2⟩ := h2 ω hω.1.2 _ hr1
        beta_reduce at hd hr2
        rw [listW_true _ _ _ _ hS hb, listW_true _ _ _ _ hS (ha.trans hb)]
        simp only
        rw [hd]
        obtain ⟨hl, hr3⟩ := h3 ω hω.2 _ hr2
        beta_reduce at hl hr3
        rw [hl]
        exact ⟨rfl, hr3⟩

end Sim

/-! ### Simulation through the chain -/

section Chain

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A : Ω → OuMvAlg) (kc n k1 k2 : ℕ)
  (M : ℕ → ℕ → Bool)

theorem ideal_step (s : ISt) (u v : ℕ → Bool) : (ideal A).step s u v =
    ((uMv s.2.1 s.2.2.1 s.1 u v, (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2 ++ [(u, v)])),
      (badSet A s.2.1 s.2.2.1 s.2.2.2.1 s.1 s.2.2.2.2 u v).card) := rfl

/-- A coin that is not bad answers truthfully after the run `seg`. -/
theorem not_bad {ω : Ω} {n1 n2 n3 : ℕ} {Mb : ℕ → ℕ → Bool} {seg : List Pair} {u v : ℕ → Bool}
    (h : ω ∉ badSet A n1 n2 n3 Mb seg u v) :
    ((A ω).step ((A ω).runSt ((A ω).pre n1 n2 n3 Mb).1 seg) u v).1.1 = uMv n1 n2 Mb u v := by
  by_contra hc
  exact h (Finset.mem_filter.2 ⟨mem_univ _, hc⟩)

/-- Real block (coins `ω`) and ideal block of position `(I, J)` correspond: same counter, the
ideal block holds the run `seg` since the last restore, the real one is `A ω` after `seg`. -/
def RelBlk (ω : Ω) (I J : ℕ) (b : ChainBlk (A ω)) (b' : ChainBlk (ideal A)) : Prop :=
  b'.s0 = ((blockM n k1 k2 M I J, k1, k2, n, []) : ISt) ∧
    b.s0 = ((A ω).pre k1 k2 n (blockM n k1 k2 M I J)).1 ∧ b.cnt = b'.cnt ∧
    ∃ seg : List Pair, b'.s = ((blockM n k1 k2 M I J, k1, k2, n, seg) : ISt) ∧
      b.s = (A ω).runSt b.s0 seg

/-- All blocks correspond. -/
def RelB (ω : Ω) (bs : Blocks (A ω)) (bs' : Blocks (ideal A)) : Prop :=
  ∀ I J, RelBlk A n k1 k2 M ω I J (bs I J) (bs' I J)

/-- The bad coins of an ideal step from state `s`. -/
noncomputable def iBad (s : (ideal A).State) (u v : ℕ → Bool) : Finset Ω :=
  badSet A (s : ISt).2.1 (s : ISt).2.2.1 (s : ISt).2.2.2.1 (s : ISt).1 (s : ISt).2.2.2.2 u v

theorem ideal_cost (s : (ideal A).State) (u v : ℕ → Bool) :
    ((ideal A).step s u v).2 = (iBad A s u v).card := rfl

theorem iBad_eq {s : (ideal A).State} {Mb : ℕ → ℕ → Bool} {n1 n2 n3 : ℕ} {seg : List Pair}
    (h : s = ((Mb, n1, n2, n3, seg) : ISt)) (u v : ℕ → Bool) :
    iBad A s u v = badSet A n1 n2 n3 Mb seg u v := by subst h; rfl

theorem ideal_step_eq {s : (ideal A).State} {Mb : ℕ → ℕ → Bool} {n1 n2 n3 : ℕ} {seg : List Pair}
    (h : s = ((Mb, n1, n2, n3, seg) : ISt)) (u v : ℕ → Bool) :
    (ideal A).step s u v = ((uMv n1 n2 Mb u v, ((Mb, n1, n2, n3, seg ++ [(u, v)]) : ISt)),
      (badSet A n1 n2 n3 Mb seg u v).card) := by subst h; rfl

theorem chainAsk_sim (I J : ℕ) (vJ : ℕ → Bool) :
    SimQ (RelB A n k1 k2 M) (fun ω bs u => chainAsk (A ω) kc n k1 k2 bs I J u vJ)
      (fun bs' u => chainAsk (ideal A) 0 n k1 k2 bs' I J u vJ) := by
  intro bs' u
  by_cases hr : n ≤ (bs' I J).cnt
  · refine ⟨iBad A (bs' I J).s0 u vJ, ?_, ?_⟩
    · beta_reduce
      rw [chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr, ideal_cost]; simp only; omega
    · intro ω hω bs hrel
      obtain ⟨h0', h0, hc, seg, hs', hs⟩ := hrel I J
      have hr' : n ≤ (bs I J).cnt := hc ▸ hr
      beta_reduce
      rw [chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr', chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr]
      rw [iBad_eq A h0'] at hω
      have ht := not_bad A hω
      simp only [OuMvAlg.runSt] at ht
      rw [← h0] at ht
      refine ⟨?_, ?_⟩
      · rw [ht, ideal_step_eq A h0']
      · intro I' J'
        by_cases e : I' = I ∧ J' = J
        · obtain ⟨rfl, rfl⟩ := e
          simp only [upd2_same]
          refine ⟨h0', h0, rfl, [(u, vJ)], ?_, ?_⟩
          · rw [ideal_step_eq A h0']; rfl
          · rfl
        · simp only [upd2_ne _ _ _ _ _ _ e]; exact hrel I' J'
  · refine ⟨iBad A (bs' I J).s u vJ, ?_, ?_⟩
    · beta_reduce
      rw [chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr, ideal_cost]; simp only; omega
    · intro ω hω bs hrel
      obtain ⟨h0', h0, hc, seg, hs', hs⟩ := hrel I J
      have hr' : ¬ n ≤ (bs I J).cnt := hc ▸ hr
      beta_reduce
      rw [chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr', chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr]
      rw [iBad_eq A hs'] at hω
      have ht := not_bad A hω
      rw [← h0, ← hs] at ht
      refine ⟨?_, ?_⟩
      · rw [ht, ideal_step_eq A hs']
      · intro I' J'
        by_cases e : I' = I ∧ J' = J
        · obtain ⟨rfl, rfl⟩ := e
          simp only [upd2_same]
          refine ⟨h0', h0, by simp [hc], seg ++ [(u, vJ)], ?_, ?_⟩
          · rw [ideal_step_eq A hs']
          · rw [OuMvAlg.runSt_append, ← hs]; rfl
        · simp only [upd2_ne _ _ _ _ _ _ e]; exact hrel I' J'

theorem colLoop_sim (v : ℕ → Bool) (I : ℕ) : ∀ (Js S : List ℕ) (bs' : Blocks (ideal A)),
    SimR (RelB A n k1 k2 M) (fun ω bs => colLoop (A ω) kc n k1 k2 v I Js S bs) bs'
      (colLoop (ideal A) 0 n k1 k2 v I Js S bs')
  | [], S, bs' => simR_triv _ _ _ _ (fun ω bs h => ⟨rfl, h⟩)
  | J :: Js, S, bs' => by
    obtain ⟨B1, hB1, h1⟩ := listW_sim (chainAsk_sim A kc n k1 k2 M I J (blockV n k2 v J))
      (S.length + 1) bs' S
    obtain ⟨B2, hB2, h2⟩ := colLoop_sim v I Js
      (S.filter (fun x => !(listW (askQ (ideal A) 0 n k1 k2 v I J) (S.length + 1) bs' S).1.1.contains x))
      (listW (askQ (ideal A) 0 n k1 k2 v I J) (S.length + 1) bs' S).1.2
    refine ⟨B1 ∪ B2, ?_, ?_⟩
    · rw [colLoop_cons]
      refine (card_union_le _ _).trans ?_
      have hB1' : B1.card ≤ (listW (askQ (ideal A) 0 n k1 k2 v I J) (S.length + 1) bs' S).2 := hB1
      simp only at hB2 ⊢
      omega
    · intro ω hω bs hrel
      simp only [mem_union, not_or] at hω
      obtain ⟨hl, hr1⟩ := h1 ω hω.1 bs hrel
      beta_reduce at hl hr1 ⊢
      rw [colLoop_cons, colLoop_cons]
      simp only
      rw [hl]
      obtain ⟨hc, hr2⟩ := h2 ω hω.2 _ hr1
      beta_reduce at hc hr2
      rw [hc]
      exact ⟨rfl, hr2⟩

theorem rowLoop_sim (v : ℕ → Bool) (Js : List ℕ) : ∀ (Is : List ℕ) (bs' : Blocks (ideal A)),
    SimR (RelB A n k1 k2 M) (fun ω bs => rowLoop (A ω) kc n k1 k2 v Js Is bs) bs'
      (rowLoop (ideal A) 0 n k1 k2 v Js Is bs')
  | [], bs' => simR_triv _ _ _ _ (fun ω bs h => ⟨rfl, h⟩)
  | I :: Is, bs' => by
    obtain ⟨B1, hB1, h1⟩ := colLoop_sim A kc n k1 k2 M v I Js (candRows n k1 I) bs'
    obtain ⟨B2, hB2, h2⟩ := rowLoop_sim v Js Is
      (colLoop (ideal A) 0 n k1 k2 v I Js (candRows n k1 I) bs').1.2
    refine ⟨B1 ∪ B2, ?_, ?_⟩
    · rw [rowLoop_cons]
      refine (card_union_le _ _).trans ?_
      simp only at hB1 hB2 ⊢
      omega
    · intro ω hω bs hrel
      simp only [mem_union, not_or] at hω
      obtain ⟨hl, hr1⟩ := h1 ω hω.1 bs hrel
      beta_reduce at hl hr1 ⊢
      rw [rowLoop_cons, rowLoop_cons]
      simp only
      rw [hl]
      obtain ⟨hc, hr2⟩ := h2 ω hω.2 _ hr1
      beta_reduce at hc hr2
      rw [hc]
      exact ⟨rfl, hr2⟩

end Chain

section Top

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A : Ω → OuMvAlg) (kc : ℕ) (k1f k2f : ℕ → ℕ)
  (n : ℕ) (M : ℕ → ℕ → Bool)

/-- Chain states correspond. -/
def RelC (ω : Ω) (st : ℕ × Blocks (A ω)) (st' : ℕ × Blocks (ideal A)) : Prop :=
  st.1 = n ∧ st'.1 = n ∧ RelB A n (k1f n) (k2f n) M ω st.2 st'.2

theorem step_sim (v : ℕ → Bool) (bs' : Blocks (ideal A)) :
    ∃ Bad : Finset Ω, Bad.card ≤ ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).2 ∧
      ∀ ω, ω ∉ Bad → ∀ bs, RelB A n (k1f n) (k2f n) M ω bs bs' →
        ((chainAlg kc k1f k2f (A ω)).step (n, bs) v).1.1 =
          ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.1 ∧
        RelC A k1f k2f n M ω ((chainAlg kc k1f k2f (A ω)).step (n, bs) v).1.2
          ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.2 := by
  obtain ⟨B, hB, h⟩ := rowLoop_sim A kc n (k1f n) (k2f n) M v (List.range (nBlk n (k2f n)))
    (List.range (nBlk n (k1f n))) bs'
  refine ⟨B, ?_, ?_⟩
  · rw [chainAlg_step]; simp only at hB ⊢; omega
  · intro ω hω bs hrel
    obtain ⟨hl, hr⟩ := h ω hω bs hrel
    beta_reduce at hl hr
    rw [chainAlg_step, chainAlg_step]
    simp only
    rw [hl]
    exact ⟨rfl, rfl, rfl, hr⟩

theorem runFrom_sim : ∀ (vs : List (ℕ → Bool)) (bs' : Blocks (ideal A)),
    ∃ Bad : Finset Ω, Bad.card ≤ ((chainAlg 0 k1f k2f (ideal A)).runFrom (n, bs') vs).2 ∧
      ∀ ω, ω ∉ Bad → ∀ bs, RelB A n (k1f n) (k2f n) M ω bs bs' →
        ((chainAlg kc k1f k2f (A ω)).runFrom (n, bs) vs).1 =
          ((chainAlg 0 k1f k2f (ideal A)).runFrom (n, bs') vs).1
  | [], bs' => ⟨∅, by simp, fun _ _ _ _ => rfl⟩
  | v :: vs, bs' => by
    obtain ⟨B1, hB1, h1⟩ := step_sim A kc k1f k2f n M v bs'
    have e2 : ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.2 =
        (n, ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.2.2) := by
      rw [chainAlg_step]
    obtain ⟨B2, hB2, h2⟩ := runFrom_sim vs ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.2.2
    refine ⟨B1 ∪ B2, ?_, ?_⟩
    · refine (card_union_le _ _).trans ?_
      change _ ≤ ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).2 +
        ((chainAlg 0 k1f k2f (ideal A)).runFrom
          ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.2 vs).2
      rw [e2]; omega
    · intro ω hω bs hrel
      simp only [mem_union, not_or] at hω
      obtain ⟨ho, hc1, hc2, hr⟩ := h1 ω hω.1 bs hrel
      change ((chainAlg kc k1f k2f (A ω)).step (n, bs) v).1.1 ::
          ((chainAlg kc k1f k2f (A ω)).runFrom ((chainAlg kc k1f k2f (A ω)).step (n, bs) v).1.2 vs).1 =
        ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.1 ::
          ((chainAlg 0 k1f k2f (ideal A)).runFrom
            ((chainAlg 0 k1f k2f (ideal A)).step (n, bs') v).1.2 vs).1
      rw [ho, e2]
      have e1 : ((chainAlg kc k1f k2f (A ω)).step (n, bs) v).1.2 =
          (n, ((chainAlg kc k1f k2f (A ω)).step (n, bs) v).1.2.2) := by
        rw [chainAlg_step]
      rw [e1, h2 ω hω.2 _ hr]

/-- **Coupling.** The coins for which the real chain's outputs differ from the ideal chain's
are at most as many as the ideal chain's total charge. -/
theorem couple (vs : List (ℕ → Bool)) :
    ((univ.filter (fun ω => ((chainAlg kc k1f k2f (A ω)).runFrom
        ((chainAlg kc k1f k2f (A ω)).pre n M).1 vs).1 ≠
      ((chainAlg 0 k1f k2f (ideal A)).runFrom ((chainAlg 0 k1f k2f (ideal A)).pre n M).1 vs).1)).card)
      ≤ ((chainAlg 0 k1f k2f (ideal A)).runFrom ((chainAlg 0 k1f k2f (ideal A)).pre n M).1 vs).2 := by
  obtain ⟨B, hB, h⟩ := runFrom_sim A kc k1f k2f n M vs ((chainAlg 0 k1f k2f (ideal A)).pre n M).1.2
  refine le_trans (card_le_card ?_) hB
  intro ω hω
  rw [mem_filter] at hω
  by_contra hB'
  apply hω.2
  have hrel : RelB A n (k1f n) (k2f n) M ω ((chainAlg kc k1f k2f (A ω)).pre n M).1.2
      ((chainAlg 0 k1f k2f (ideal A)).pre n M).1.2 := by
    intro I J
    exact ⟨rfl, rfl, rfl, [], rfl, rfl⟩
  exact h ω hB' _ hrel

/-! ### The ideal chain: correct, and its total charge -/

theorem ideal_runFrom (Mb : ℕ → ℕ → Bool) (n1 n2 n3 : ℕ) : ∀ (ps : List Pair) (seg : List Pair),
    ((ideal A).runFrom (((Mb, n1, n2, n3, seg) : ISt)) ps).1 =
      ps.map (fun p => uMv n1 n2 Mb p.1 p.2)
  | [], _ => rfl
  | p :: ps, seg => by
    change uMv n1 n2 Mb p.1 p.2 :: ((ideal A).runFrom (((Mb, n1, n2, n3, seg ++ [p]) : ISt)) ps).1 = _
    rw [ideal_runFrom Mb n1 n2 n3 ps]; rfl

theorem ideal_runFrom_cost (Mb : ℕ → ℕ → Bool) (n1 n2 n3 : ℕ) (β : ℕ)
    (hβ : ∀ seg u v, seg.length < n3 → (badSet A n1 n2 n3 Mb seg u v).card ≤ β) :
    ∀ (ps : List Pair) (seg : List Pair), seg.length + ps.length ≤ n3 →
      ((ideal A).runFrom (((Mb, n1, n2, n3, seg) : ISt)) ps).2 ≤ ps.length * β
  | [], _, _ => by simp [OuMvAlg.runFrom]
  | p :: ps, seg, hl => by
    change (badSet A n1 n2 n3 Mb seg p.1 p.2).card +
      ((ideal A).runFrom (((Mb, n1, n2, n3, seg ++ [p]) : ISt)) ps).2 ≤ _
    have h1 := hβ seg p.1 p.2 (by simp at hl; omega)
    have h2 := ideal_runFrom_cost Mb n1 n2 n3 β hβ ps (seg ++ [p]) (by simp at hl ⊢; omega)
    simp only [List.length_cons]
    nlinarith

/-- **The union bound.** If every ideal step (a run of fewer than `n` pairs, then one pair) has
at most `β` bad coins, then at most `chainBound 0 n k1 k2 (n·β) 0` coins make the real chain
differ from the correct output. -/
theorem couple_bound (hn : 1 ≤ n) (h1 : 1 ≤ k1f n) (h2 : 1 ≤ k2f n) (β : ℕ)
    (hβ : ∀ Mb seg u v, seg.length < n → (badSet A (k1f n) (k2f n) n Mb seg u v).card ≤ β)
    (vs : List (ℕ → Bool)) (hvs : vs.length = n) :
    ((univ.filter (fun ω => ((chainAlg kc k1f k2f (A ω)).runFrom
        ((chainAlg kc k1f k2f (A ω)).pre n M).1 vs).1 ≠ vs.map (mv n M))).card : ℝ)
      ≤ chainBound 0 n (k1f n) (k2f n) (n * β) 0 := by
  have hcor := chainAlg_correct 0 k1f k2f (ideal A) n hn h1 h2
    (fun Mb ps _ => ideal_runFrom A Mb (k1f n) (k2f n) n ps []) M vs
  have hc := couple A kc k1f k2f n M vs
  rw [hcor] at hc
  have hcost := chainAlg_cost 0 k1f k2f (ideal A) n hn (n * β) 0
    (fun Mb ps hps => by
      have := ideal_runFrom_cost A Mb (k1f n) (k2f n) n β (hβ Mb) ps [] (by simp [hps])
      rw [hps] at this
      exact_mod_cast this)
    (fun Mb => by simp [ideal]) M vs hvs
  have hpre : (((chainAlg 0 k1f k2f (ideal A)).pre n M).2 : ℝ) = 0 := by
    simp [chainAlg, ideal]
  rw [hpre, zero_add] at hcost
  exact le_trans (by exact_mod_cast hc) hcost

end Top

end RangeLIS.Lower.Rand
