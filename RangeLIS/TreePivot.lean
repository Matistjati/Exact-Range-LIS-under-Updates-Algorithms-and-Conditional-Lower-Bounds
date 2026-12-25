import RangeLIS.TreePivotDefs
import RangeLIS.TreeAlg
import RangeLIS.PivotAlg

/-!
# The structure of R4 and R6 with everything stored: correctness, running time, memory

Definitions: `TreePivotDefs.lean`. The theorem holds for every counted prefix structure `P` whose answers are exact and
whose steps have the bounds `cb` (preprocessing), `ca` (assignment), `cq` (query) on arrays of `n` cells. The bounds of the
kernel tree are in `TreeAlg.lean`, those of the pivots in `PivotAlgCost.lean`.

`tp_time`, with `s` pivots:
1. against every adversary that sees only the answers, all of the first `T` answers are exact with probability at least `1 − δ`;
2. for **every** sample: the steps of preprocessing; after any operations, those of a query and of one assignment, and the memory;
3. for `n ≥ 1`, against every such adversary: the steps of all assignments among the first `t ≤ T` operations together, on
   average over the sample: at most one amortised assignment for each of the `numAssign` assignments, and `δ/n` times the
   worst case for each of the `t` operations. In the runs without a wrong answer (all but a fraction `δ/n`) the operations do not
   depend on the sample, so their assignments are `numAssign` many; in the other runs the adversary may do as it likes.
-/

namespace RangeLIS.TreePivot

open Steps Adaptive TreeAlg PivotAlg Headline Finset

variable {P : PrefixAlg}

/-- **The state after any assignments**: the two parts, each after the same assignments. -/
theorem tpRun_eq (P : PrefixAlg) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    tpRun P τ R zs a₀ ops = ⟨treeCap τ a₀ ops, pivotsOf P R zs a₀ ops⟩ := by
  induction ops using List.reverseRecOn with
  | nil =>
    simp only [tpRun, List.foldl_nil, tpBuild, val_bind, val_pure, val_pvBuild]
    rfl
  | append_singleton ops po ih =>
    obtain ⟨x, y⟩ := po
    have h1 : tpRun P τ R zs a₀ (ops ++ [(x, y)]) = (tpAssign P τ (tpRun P τ R zs a₀ ops) x y).val := by
      simp [tpRun, List.foldl_append]
    rw [h1, ih]
    simp only [tpAssign, val_bind, val_pure, val_pvAssign P hR]
    congr 1
    simp [treeCap, List.foldl_append]

/-- What the tree answers after the operations `h`. -/
def treeCapped (τ : ℕ) (a₀ : Arr) : Capped := fun h l r => (tcQuery (treeCap τ a₀ (ups h)) l r).val

theorem treeCapped_exact (τ : ℕ) (a₀ : Arr) : (treeCapped τ a₀).Exact τ a₀ :=
  fun h l r _ _ => treeCap_exact τ a₀ (ups h) l r

theorem val_tpQuery (hP : P.toOneSided.Exact) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ) (a₀ : Arr) (h : List AOp)
    (l r : ℕ) : (tpQuery P (tpRun P τ R zs a₀ (ups h)) l r).val =
      answerPivots P.toOneSided (treeCapped τ a₀) a₀ zs.toFinset h (.qry l r) := by
  rw [tpRun_eq P τ hR]
  simp only [tpQuery, pivotsOf, val_bind, val_pure, List.size_toArray, length_opsApply, val_pvBest]
  refine congrArg (max _) (Finset.sup_congr rfl fun z hz => ?_)
  obtain ⟨-, h1, -, h2⟩ := Finset.mem_filter.1 hz
  refine est_eq hP R a₀ (ups h) l r z (lt_of_le_of_lt h1 ?_)
  by_contra hc
  rw [get_eq_none_of_le (by rw [show (cur a₀ h).length = a₀.length from length_opsApply _ _]; omega)] at h2
  exact absurd h2 (by simp)

theorem tpAns_eq (hP : P.toOneSided.Exact) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (a₀ : Arr) :
    tpAns P τ R a₀ = answerPivots P.toOneSided (treeCapped τ a₀) a₀ := by
  funext S h o
  cases o with
  | upd x v => rfl
  | qry l r =>
    have := val_tpQuery hP τ hR (S.sort (· ≤ ·)) a₀ h l r
    rwa [Finset.sort_toFinset] at this

/-! ### Steps -/

variable {cb ca cq : ℕ}

theorem tpBuild_cost {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (τ R : ℕ) (zs : List ℕ) :
    (tpBuild P τ R zs a₀).cost ≤ (tcBuild τ a₀).cost + 4 * (zs.length + 1) * (cb + a₀.length + 1) := by
  have h2 := pvBuild_cost R hb zs
  have h3 : 1 + (a₀.length + 3 + (2 * cb + 2 * a₀.length + 4) * zs.length) ≤
      4 * (zs.length + 1) * (cb + a₀.length + 1) := by nlinarith
  simp only [tpBuild, cost_bind, cost_tick, cost_pure]
  omega

theorem tpAssign_cost {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ)
    (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) :
    (tpAssign P τ (tpRun P τ R zs a₀ ops) x y).cost ≤ (tcAssign τ (treeCap τ a₀ ops) x y).cost +
      (4 * (zs.length + 1) * (ca + 1) +
        zs.countP (fun z => z = x ∨ z % R = (ops.length + 1) % R) * (3 * (cb + a₀.length + 1))) := by
  have h2 := pvAssign_cost hb hR zs ops x y
  have h3 : 1 + (3 + (2 * ca + 2) * zs.length) ≤ 4 * (zs.length + 1) * (ca + 1) := by nlinarith
  have h4 := Nat.mul_le_mul_left (zs.countP fun z => z = x ∨ z % R = (ops.length + 1) % R)
    (show 2 * cb + 2 * a₀.length + 3 ≤ 3 * (cb + a₀.length + 1) by omega)
  rw [tpRun_eq P τ hR]
  simp only [tpAssign, cost_bind, cost_tick, cost_pure]
  omega

theorem tpQuery_cost {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ)
    (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (tpQuery P (tpRun P τ R zs a₀ ops) l r).cost ≤
      (tcQuery (treeCap τ a₀ ops) l r).cost + 2 * (zs.length + 1) * (cq + 1) := by
  have h2 := pvBest_cost hb R ops (pivotsOf P R zs a₀ ops).arr.size l r zs
  have h3 : 1 + ((2 * cq + 1) * zs.length + 1) ≤ 2 * (zs.length + 1) * (cq + 1) := by nlinarith
  rw [tpRun_eq P τ hR]
  simp only [tpQuery, cost_bind, cost_tick, cost_pure]
  change _ + (_ + ((pvBest P _ l r (zs.map (pivOf P R a₀ ops))).cost + 0)) ≤ _
  omega

/-! ### The steps of the tree over a run against an adversary -/

theorem hist_succ {Op : Type*} (adv : List ℕ → Op) (ans : List Op → Op → ℕ) (t : ℕ) :
    hist adv ans (t + 1) = hist adv ans t ++ [opAt adv ans t] := by
  simp [hist, trace_succ]

/-- The steps of the tree for an operation after the operations `h`. -/
def capSteps (τ : ℕ) (a₀ : Arr) (h : List AOp) : AOp → ℕ
  | .upd x v => (tcAssign τ (treeCap τ a₀ (ups h)) x v).cost
  | .qry _ _ => 0

/-- `1` for an assignment, `0` for a query. -/
def isUpd : AOp → ℕ
  | .upd _ _ => 1
  | .qry _ _ => 0

theorem sum_isUpd (adv : List ℕ → AOp) (ans : List AOp → AOp → ℕ) (t : ℕ) :
    ∑ i ∈ range t, isUpd (opAt adv ans i) = (ups (hist adv ans t)).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sum_range_succ, ih, hist_succ]
    cases opAt adv ans t <;> simp [ups, AOp.asUpd, isUpd]

theorem due_card_le_isUpd (n R : ℕ) (h : List AOp) (o : AOp) : (due n R h o).card ≤ isUpd o * (n / R + 2) := by
  cases o with
  | upd x v => simpa [isUpd] using due_card_le n R h (.upd x v)
  | qry l r => simp [due]

open Classical in
/-- **The steps of a whole run, summed over the samples.** An assignment costs `X`, plus `W` for each pivot that it builds again. In the
runs without a wrong answer the operations are fixed before the sample is drawn. -/
theorem sum_run_le (ans : Finset ℕ → List AOp → AOp → ℕ) (a₀ : Arr) (good : Finset ℕ → List AOp → AOp → Prop)
    (hexact : ∀ S h o, good S h o → ans S h o = oracle a₀ h o) (adv : List ℕ → AOp) {T t : ℕ} (ht : t ≤ T)
    (n s R X W : ℕ) :
    (∑ S ∈ samples n s, ∑ i ∈ range t, (isUpd (opAt adv (ans S) i) * X +
        numRebuilt R S (hist adv (ans S) i) (opAt adv (ans S) i) * W)) * n ≤
      numAssign a₀ adv t * (n.choose s * (X * n + (n / R + 2) * s * W)) +
        t * (((samples n s).filter fun S => Bad adv (oracle a₀) good S T).card * (X + s * W) * n) := by
  set B := ((samples n s).filter fun S => Bad adv (oracle a₀) good S T).card with hB
  have h1 : ∀ i ∈ range t, (∑ S ∈ samples n s, (isUpd (opAt adv (ans S) i) * X +
        numRebuilt R S (hist adv (ans S) i) (opAt adv (ans S) i) * W)) * n ≤
      isUpd (opAt adv (oracle a₀) i) * (n.choose s * (X * n + (n / R + 2) * s * W)) + B * (X + s * W) * n := by
    intro i hi
    set Z := due n R (hist adv (oracle a₀) i) (opAt adv (oracle a₀) i) with hZ
    set u := isUpd (opAt adv (oracle a₀) i) with hu
    have h2 : ∀ S ∈ samples n s, isUpd (opAt adv (ans S) i) * X +
        numRebuilt R S (hist adv (ans S) i) (opAt adv (ans S) i) * W ≤
        u * X + (Z.filter fun z => z ∈ S).card * W + if Bad adv (oracle a₀) good S T then X + s * W else 0 := by
      intro S hS
      obtain ⟨hS1, hS2⟩ := mem_samples.1 hS
      split_ifs with hb
      · have h3 : isUpd (opAt adv (ans S) i) ≤ 1 := by cases opAt adv (ans S) i <;> simp [isUpd]
        have h4 := numRebuilt_le R S (hist adv (ans S) i) (opAt adv (ans S) i)
        rw [hS2] at h4
        have h5 := Nat.mul_le_mul_right X h3
        have h6 := Nat.mul_le_mul_right W h4
        omega
      · obtain ⟨e1, e2⟩ := step_eq_of_not_bad adv ans (oracle a₀) good hexact S T hb i
          ((mem_range.1 hi).trans_le ht)
        rw [e1, e2, numRebuilt_eq R hS1]
        exact Nat.le_add_right _ _
    have e : ∑ S ∈ samples n s, (u * X + (Z.filter fun z => z ∈ S).card * W +
        if Bad adv (oracle a₀) good S T then X + s * W else 0) =
        n.choose s * (u * X) + (∑ S ∈ samples n s, (Z.filter fun z => z ∈ S).card) * W + B * (X + s * W) := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_samples, smul_eq_mul, ← sum_mul, ← sum_filter, sum_const,
        smul_eq_mul]
    have h3 := (sum_le_sum h2).trans (le_of_eq e)
    have h4 := sum_inter_card n s Z (due_subset n R _ _)
    have h5 := Nat.mul_le_mul_right (n.choose s * s * W) (due_card_le_isUpd n R (hist adv (oracle a₀) i) (opAt adv (oracle a₀) i))
    calc _ ≤ _ := Nat.mul_le_mul_right n h3
      _ = n.choose s * (u * X) * n + (∑ S ∈ samples n s, (Z.filter fun z => z ∈ S).card) * n * W +
          B * (X + s * W) * n := by ring
      _ = n.choose s * (u * X) * n + Z.card * (n.choose s * s * W) + B * (X + s * W) * n := by rw [h4]; ring
      _ ≤ n.choose s * (u * X) * n + u * (n / R + 2) * (n.choose s * s * W) + B * (X + s * W) * n := by gcongr
      _ = _ := by ring
  rw [sum_comm, sum_mul]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, sum_isUpd, sum_const, card_range, smul_eq_mul, numAssign]

/-- **Average steps of a whole run**: one amortised assignment for each assignment, and `δ/n` times the worst case for each operation. -/
theorem average_run_le {O : OneSided} (hO : O.Exact) {τ : ℕ} {a₀ : Arr} {C : Capped} (hC : C.Exact τ a₀)
    (hn : 0 < a₀.length) {T : ℕ} {δ : ℝ} (hδ : 0 < δ) (adv : List ℕ → AOp)
    (hadv : ∀ seen, Valid5 a₀ (adv seen)) {t : ℕ} (ht : t ≤ T) (R X W : ℕ) (cost : Finset ℕ → ℕ)
    (hcost : ∀ S ∈ pivotSpace a₀.length τ T δ, cost S ≤ ∑ i ∈ range t,
      (isUpd (opAt adv (answerPivots O C a₀ S) i) * X +
        numRebuilt R S (hist adv (answerPivots O C a₀ S) i) (opAt adv (answerPivots O C a₀ S) i) * W)) :
    average (pivotSpace a₀.length τ T δ) cost ≤
      numAssign a₀ adv t *
        (X + ((a₀.length : ℝ) / R + 2) * sampleSize a₀.length τ (a₀.length * T / δ) / a₀.length * W) +
      t * (δ / a₀.length * (X + sampleSize a₀.length τ (a₀.length * T / δ) * W)) := by
  classical
  obtain ⟨ks, -, hval⟩ := exists_keys a₀ adv T hadv
  set n := a₀.length
  set s := sampleSize n τ (n * T / δ) with hs
  have hspace : pivotSpace n τ T δ = samples n s := rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (sampleSize_le _ _ _)
  have h1 := sum_run_le (answerPivots O C a₀) a₀ (r4Good τ ks a₀) (pivots_exact hO hC ks) adv ht n s R X W
  have h2 := r4_prob_bad τ ks a₀ adv T s hval δ hδ hn (sampleSize_ok _ _ _)
  rw [hspace] at hcost ⊢
  have h3 := (Nat.mul_le_mul_right n (sum_le_sum hcost)).trans h1
  have h4 : ((∑ S ∈ samples n s, cost S : ℕ) : ℝ) * n ≤
      numAssign a₀ adv t * (n.choose s * (X * n + ((n / R : ℕ) + 2) * s * W)) +
        t * ((((samples n s).filter fun S => Bad adv (oracle a₀) (r4Good τ ks a₀) S T).card : ℝ) *
          (X + s * W) * n) := by
    exact_mod_cast h3
  rw [average, card_samples, div_le_iff₀ hpos]
  refine le_of_mul_le_mul_right ?_ hnR
  calc _ ≤ _ := h4
    _ ≤ numAssign a₀ adv t * (n.choose s * (X * n + ((n : ℝ) / R + 2) * s * W)) +
        t * ((n.choose s * (δ / n)) * (X + s * W) * n) := by
      gcongr
      exact Nat.cast_div_le
    _ = _ := by field_simp

theorem sum_capSteps (τ : ℕ) (a₀ : Arr) (adv : List ℕ → AOp) (ans : List AOp → AOp → ℕ) (t : ℕ) :
    ∑ i ∈ range t, capSteps τ a₀ (hist adv ans i) (opAt adv ans i) = tcTotal τ a₀ (ups (hist adv ans t)) ∧
      (ups (hist adv ans t)).length ≤ t := by
  induction t with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ t ih =>
    rw [sum_range_succ, ih.1, hist_succ]
    cases opAt adv ans t with
    | upd x v =>
      have h : ups (hist adv ans t ++ [AOp.upd x v]) = ups (hist adv ans t) ++ [(x, v)] := by
        simp [ups, AOp.asUpd]
      rw [h, tcTotal_append]
      exact ⟨rfl, by simpa using ih.2⟩
    | qry l r =>
      have h : ups (hist adv ans t ++ [AOp.qry l r]) = ups (hist adv ans t) := by simp [ups, AOp.asUpd]
      rw [h]
      exact ⟨rfl, ih.2.trans (Nat.le_succ t)⟩

/-! ### Memory -/

/-- The pivots and their numbers do not depend on the structure beside them. -/
theorem pvLedgerRun_eq (P : PrefixAlg) (R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    pvLedgerRun P R zs a₀ ops =
      ((PivotAlg.ledgerRun P 1 R zs a₀ ops).1.piv, (PivotAlg.ledgerRun P 1 R zs a₀ ops).2) := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops po ih =>
    have h : pvLedgerRun P R zs a₀ (ops ++ [po]) = pvLedgerStep P (pvLedgerRun P R zs a₀ ops) po := by
      simp [pvLedgerRun, List.foldl_append]
    rw [h, ih, ledgerRun_append]
    rfl

/-- **Without the numbers, the pivots of the ledger are those of the structure.** (For the tree: `booked_fst`.) -/
theorem pvLedgerRun_fst (P : PrefixAlg) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) :
    (pvLedgerRun P R (S.sort (· ≤ ·)) a₀ (ups h)).1 = (tpState P τ R a₀ S h).piv := by
  rw [pvLedgerRun_eq, ledgerRun_fst', r2Run_eq P 1 hR, tpState, tpRun_eq P τ hR]

theorem tpMemory_le {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (τ : ℕ) {R : ℕ} (hR : 1 ≤ R) (S : Finset ℕ)
    (h : List AOp) : tpMemory P τ R a₀ S h ≤
      tcMemory τ a₀ (ups h) + 4 * (S.card + 1) * (cb + a₀.length + 1 + R * (ca + 1)) := by
  obtain ⟨f, h1, h2⟩ := ledgerRun_snd hb 1 hR (S.sort (· ≤ ·)) (ups h)
  have h3 : ∀ z, f z + 1 ≤ 2 * cb + 2 * a₀.length + 4 + (2 * ca + 1) * R := fun z => by
    have h4 := (baseR_clock hR a₀ (ups h) z).2
    have h5 := Nat.mul_le_mul_left (2 * ca + 1) (show (baseR R a₀ (ups h) z).2.2.length ≤ R by omega)
    have := h2 z
    omega
  have h4 : ((pvLedgerRun P R (S.sort (· ≤ ·)) a₀ (ups h)).2.map (· + 1)).sum ≤
      S.card * (2 * cb + 2 * a₀.length + 4 + (2 * ca + 1) * R) := by
    rw [pvLedgerRun_eq, h1, List.map_map]
    have := List.sum_le_length_nsmul ((S.sort (· ≤ ·)).map ((· + 1) ∘ f)) _ fun m hm => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hm
      exact h3 z
    simpa using this
  have h7 : a₀.length + 1 + S.card * (2 * cb + 2 * a₀.length + 4 + (2 * ca + 1) * R) ≤
      4 * (S.card + 1) * (cb + a₀.length + 1 + R * (ca + 1)) := by
    generalize a₀.length = n
    generalize S.card = s
    have e : 4 * (s + 1) * (cb + n + 1 + R * (ca + 1)) = n + 1 + s * (2 * cb + 2 * n + 4 + (2 * ca + 1) * R) +
        (4 * cb + 3 * n + 3 + 4 * (R * (ca + 1)) + 2 * (s * cb) + 2 * (s * n) + 2 * (s * (R * ca)) + 3 * (s * R)) := by
      ring
    omega
  rw [tpMemory]
  omega

/-! ### The theorem -/

theorem tp_time (P : PrefixAlg) (hP : P.toOneSided.Exact) (a₀ : Arr) {n cb ca cq : ℕ} (hn : a₀.length = n)
    (hb : P.Bounds n cb ca cq) (T : ℕ) (δ : ℝ) (hδ : 0 < δ) (τ R : ℕ) (hR : 1 ≤ R) {s : ℕ}
    (hs : s = sampleSize n τ (n * T / δ)) :
    MonteCarlo a₀ T δ (pivotSpace n τ T δ) (tpAns P τ R a₀) ∧
    (∀ S ∈ pivotSpace n τ T δ,
      (tpBuild P τ R (S.sort (· ≤ ·)) a₀).cost ≤ cBuild * (n + 1) * lgn n ^ 4 + 4 * (s + 1) * (cb + n + 1) ∧
      ∀ h : List AOp,
        (∀ l r, (tpQuery P (tpState P τ R a₀ S h) l r).cost ≤ (cWin + 1) * lgn n ^ 2 + 2 * (s + 1) * (cq + 1)) ∧
        (∀ x v, (tpAssign P τ (tpState P τ R a₀ S h) x v).cost ≤
          cAssign * (n + 1) * lgn n ^ 4 + (4 * (s + 1) * (ca + 1) + (rebuilt R S h x).card * rebuildBound n cb)) ∧
        tpMemory P τ R a₀ S h ≤
          cMemory * (n + 1) * lgn n ^ 5 + 4 * (s + 1) * (cb + n + 1 + R * (ca + 1))) ∧
    (0 < n → ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ t ≤ T,
      average (pivotSpace n τ T δ) (fun S => tpAssignTotal P τ R a₀ adv S t) ≤
        numAssign a₀ adv t * ((cTotal * (τ + 1) * lgn n ^ 5 + 4 * (s + 1) * (ca + 1) : ℕ) +
            ((n : ℝ) / R + 2) * s / n * rebuildBound n cb) +
          t * (δ / n * ((cTotal * (τ + 1) * lgn n ^ 5 + 4 * (s + 1) * (ca + 1) : ℕ) + s * rebuildBound n cb))) := by
  subst hn hs
  set s := sampleSize a₀.length τ (a₀.length * T / δ) with hs
  have hcard : ∀ S ∈ pivotSpace a₀.length τ T δ, (S.sort (· ≤ ·)).length = s := fun S hS => by
    rw [Finset.length_sort]; exact (mem_samples.1 hS).2
  have hassign : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) x v,
      (tpAssign P τ (tpState P τ R a₀ S h) x v).cost ≤ (tcAssign τ (treeCap τ a₀ (ups h)) x v).cost +
        (4 * (s + 1) * (ca + 1) + (rebuilt R S h x).card * rebuildBound a₀.length cb) := fun S hS h x v => by
    have := tpAssign_cost hb τ hR (S.sort (· ≤ ·)) (ups h) x v
    rw [hcard S hS, countP_sort] at this
    exact this
  refine ⟨?_, fun S hS => ⟨?_, fun h => ⟨fun l r => ?_, fun x v => ?_, ?_⟩⟩, fun hn adv hadv t ht => ?_⟩
  · rw [tpAns_eq hP τ hR]
    exact mc_pivots _ hP a₀ T hδ τ (treeCapped_exact τ a₀)
  · have h1 := tpBuild_cost hb τ R (S.sort (· ≤ ·))
    have h2 := treeCap_build_cost τ a₀
    rw [hcard S hS] at h1
    omega
  · have h1 := tpQuery_cost hb τ hR (S.sort (· ≤ ·)) (ups h) l r
    have h2 := treeCap_query_cost τ a₀ (ups h) l r
    rw [hcard S hS] at h1
    exact h1.trans (Nat.add_le_add_right h2 _)
  · exact (hassign S hS h x v).trans (Nat.add_le_add_right (treeCap_assign_cost4 τ a₀ (ups h) x v) _)
  · have h1 := tpMemory_le hb τ hR S h
    rw [show S.card = s from (mem_samples.1 hS).2] at h1
    exact h1.trans (Nat.add_le_add_right (treeCap_memory τ a₀ (ups h)) _)
  · set ans := answerPivots P.toOneSided (treeCapped τ a₀) a₀ with hans
    refine average_run_le hP (treeCapped_exact τ a₀) hn hδ adv hadv ht R _ _ _ fun S hS => ?_
    rw [← hans]
    -- the tree is bounded over the run, for every sample
    have h6 := treeCap_total τ a₀ (ups (hist adv (ans S) t))
    rw [← sum_isUpd, ← (sum_capSteps τ a₀ adv (ans S) t).1, sum_mul] at h6
    have h7 : tpAssignTotal P τ R a₀ adv S t ≤ ∑ i ∈ range t, capSteps τ a₀ (hist adv (ans S) i) (opAt adv (ans S) i) +
        ∑ i ∈ range t, (isUpd (opAt adv (ans S) i) * (4 * (s + 1) * (ca + 1)) +
          numRebuilt R S (hist adv (ans S) i) (opAt adv (ans S) i) * rebuildBound a₀.length cb) := by
      rw [← sum_add_distrib, tpAssignTotal, tpAns_eq hP τ hR]
      refine sum_le_sum fun i _ => ?_
      rw [← hans]
      cases ho : opAt adv (ans S) i with
      | qry l r => exact Nat.zero_le _
      | upd x v => simpa [isUpd, capSteps, numRebuilt, tpAssignSteps] using hassign S hS (hist adv (ans S) i) x v
    refine h7.trans ((Nat.add_le_add_right h6 _).trans (le_of_eq ?_))
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

end RangeLIS.TreePivot
