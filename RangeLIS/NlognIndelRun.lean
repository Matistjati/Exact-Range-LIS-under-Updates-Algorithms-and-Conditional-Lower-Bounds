import RangeLIS.NlognIndelNum

/-!
# Insertions and deletions with rebuilds: `O(n log n)` memory and `O(√n log^(5/2) n)` steps, amortised

Proofs. `RInv m l S`: the state `S` is right for the list `l`, and `m` was the length at the last rebuild. The period is
`⌊m / b⌋ + 1`, so the length is within a factor of about two of `m` until the next rebuild (`RInv.low`, `RInv.up`). `run_all`
follows the state, the created nodes and the steps through a run: every operation puts aside `1040000 work m` steps
(`work m = balLen m · L²`), and those of one period pay for the rebuild at its end (`fund`).
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg Tally

/-- `L` -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- `√n L^(5/2)`, up to rounding. -/
def work (n : ℕ) : ℕ := balLen n * lg n ^ 2

/-- The sum of `work` over the lengths before each operation. -/
def workSum (l : List ℤ) (ops : List Op) : ℕ := ∑ i ∈ Finset.range ops.length, work (applyAll l (ops.take i)).length

theorem workSum_snoc (l : List ℤ) (ops : List Op) (o : Op) :
    workSum l (ops ++ [o]) = workSum l ops + work (applyAll l ops).length := by
  unfold workSum
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.take_left' rfl]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.take_append_of_le_length (Finset.mem_range.1 hi).le]

theorem work_pos (n : ℕ) : 1 ≤ work n := Nat.mul_pos (balLen_pos n) (Nat.pow_pos (Nat.succ_pos _))

/-- The state `S` is right for `l`; it was built last from a list of `m` elements. -/
structure RInv (m : ℕ) (l : List ℤ) (S : RState) : Prop where
  ok : OKI l S.inst
  period : S.period = m / balLen m + 1
  clock : S.clock < S.period
  up : l.length ≤ m + S.clock
  down : m ≤ l.length + S.clock

theorem two_div_balLen (m : ℕ) : 2 * (m / balLen m) ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 2 ≤ balLen m := by
      have : 0 < Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) := Nat.sqrt_pos.2 (Nat.mul_pos hm (Nat.succ_pos _))
      unfold balLen; omega
    calc 2 * (m / balLen m) ≤ balLen m * (m / balLen m) := Nat.mul_le_mul_right _ h1
      _ ≤ m := Nat.mul_div_le _ _

namespace RInv

variable {m : ℕ} {l : List ℤ} {S : RState}

theorem half (h : RInv m l S) : 2 * S.clock ≤ m := by
  have h1 := two_div_balLen m
  have h2 := h.clock
  rw [h.period] at h2
  omega

theorem low (h : RInv m l S) : m ≤ 2 * l.length := by have := h.half; have := h.down; omega

theorem upp (h : RInv m l S) : l.length ≤ 2 * m := by have := h.half; have := h.up; omega

end RInv

theorem apply_length (l : List ℤ) (o : Op) :
    (o.apply l).length ≤ l.length + 1 ∧ l.length ≤ (o.apply l).length + 1 := by
  cases o with
  | ins i y =>
    change (l.insertIdx i y).length ≤ _ ∧ _ ≤ (l.insertIdx i y).length + 1
    rw [List.length_insertIdx]; split_ifs <;> omega
  | del i =>
    change (l.eraseIdx i).length ≤ _ ∧ _ ≤ (l.eraseIdx i).length + 1
    rw [List.length_eraseIdx]; split_ifs <;> omega

/-! ### The operations -/

theorem flatB_spec : ∀ Bs : List Blk, (flatB Bs).val = valsOf Bs ∧
    (flatB Bs).cost = (valsOf Bs).length + 2 * Bs.length + 1
  | [] => ⟨rfl, rfl⟩
  | B :: Bs => by
    obtain ⟨h1, h2⟩ := flatB_spec Bs
    simp only [flatB, Steps.val_bind, Steps.cost_bind, Steps.cost_tick, val_appendL, cost_appendL, h1, h2, valsOf_cons,
      List.length_append, List.length_cons]
    exact ⟨trivial, by omega⟩

theorem buildR_spec (l : List ℤ) : RInv l.length l (buildR l).val ∧ (buildR l).val.clock = 0 ∧
    (buildR l).cost ≤ 230000 * ((l.length + 1) * lg l.length ^ 2) + 3 * lg l.length + 4 := by
  obtain ⟨h1, h2⟩ := buildI_spec l
  have hp := blockS_cost l.length
  have hv : (buildR l).val = ⟨(buildI l).val, l.length / balLen l.length + 1, 0⟩ := by
    simp only [buildR, Steps.val_bind, Steps.val_pure, balPeriod, h1.n, blockS_val]
  have hc : (buildR l).cost = 1 + ((buildI l).cost + ((blockS l.length).cost + 0 + 0)) := by
    simp only [buildR, Steps.cost_bind, Steps.cost_pure, Steps.cost_tick, balPeriod, h1.n]
  rw [hv, hc]
  refine ⟨⟨h1, rfl, Nat.succ_pos _, le_rfl, le_rfl⟩, rfl, ?_⟩
  rw [Nat.mul_assoc] at h2
  unfold lg
  omega

theorem buildRT_made (l : List ℤ) : (buildRT l).made ≤ 4032 * ((l.length + 1) * lg l.length) := by
  have e : (buildRT l).made = (buildT l).made := by
    simp only [buildRT, made_bind, made_plain, made_pure, Nat.zero_add, Nat.add_zero]
  rw [e]; exact buildT_num l

/-- An operation without a rebuild. -/
theorem stepR_go {m : ℕ} {l : List ℤ} {S : RState} (h : RInv m l S) (o : Op) (hc : S.clock + 1 < S.period) :
    RInv m (o.apply l) (stepR S o).val ∧ (stepR S o).val.clock = S.clock + 1 ∧
      (stepR S o).cost ≤ 9300000 * work l.length + 1 := by
  obtain ⟨h1, h2⟩ := stepI_spec h.ok o
  obtain ⟨a1, a2⟩ := apply_length l o
  have b1 := h.up
  have b2 := h.down
  have hv : (stepR S o).val = ⟨(stepI S.inst o).val, S.period, S.clock + 1⟩ := by
    simp only [stepR, Steps.val_bind, Steps.val_ite, hc, ↓reduceIte, Steps.val_pure]
  have hs : (stepR S o).cost = 1 + ((stepI S.inst o).cost + 0) := by
    simp only [stepR, Steps.cost_bind, Steps.cost_ite, hc, ↓reduceIte, Steps.cost_pure, Steps.cost_tick]
  rw [hv, hs]
  rw [Nat.mul_assoc] at h2
  refine ⟨⟨h1, h.period, hc, ?_, ?_⟩, rfl, ?_⟩
  · change _ ≤ m + (S.clock + 1); omega
  · change m ≤ _ + (S.clock + 1); omega
  · unfold work lg; omega

/-- An operation with a rebuild. -/
theorem stepR_renew {m : ℕ} {l : List ℤ} {S : RState} (h : RInv m l S) (o : Op) (hc : ¬ S.clock + 1 < S.period) :
    RInv (o.apply l).length (o.apply l) (stepR S o).val ∧ (stepR S o).val.clock = 0 ∧
      (stepR S o).cost ≤ 9300000 * work l.length + 1 + 1040000 * ((m + 1) * lg m ^ 2) := by
  obtain ⟨h1, h2⟩ := stepI_spec h.ok o
  obtain ⟨a1, a2⟩ := apply_length l o
  obtain ⟨f1, f2⟩ := flatB_spec (stepI S.inst o).val.blks
  rw [h1.vals] at f1 f2
  obtain ⟨g1, g2, g3⟩ := buildR_spec (o.apply l)
  have hv : (stepR S o).val = (buildR (o.apply l)).val := by
    simp only [stepR, Steps.val_bind, Steps.val_ite, hc, ↓reduceIte, f1]
  have hs : (stepR S o).cost = 1 + ((stepI S.inst o).cost + ((flatB (stepI S.inst o).val.blks).cost +
      (buildR (o.apply l)).cost)) := by
    simp only [stepR, Steps.cost_bind, Steps.cost_ite, hc, ↓reduceIte, Steps.cost_tick, f1]
  rw [hv, hs]
  refine ⟨g1, g2, ?_⟩
  rw [Nat.mul_assoc] at h2
  have hK := h1.length
  have hk := h1.good.isK.le_n
  have b1 := h.up
  have b2 := h.half
  have hn : (o.apply l).length ≤ 2 * m + 1 := by omega
  have hl : lg (o.apply l).length ≤ lg m + 1 := log_two (hn.trans (Nat.le_succ _))
  have hL : 2 ≤ lg m := two_le_L m
  have e : work l.length = balLen l.length * (Nat.log 2 (l.length + 2) + 1) ^ 2 := rfl
  rw [e]
  generalize (o.apply l).length = n' at *
  generalize lg n' = L' at *
  generalize lg m = L at *
  have p1 : 4 * ((n' + 1) * L' ^ 2) ≤ 18 * ((m + 1) * L ^ 2) := by
    calc 4 * ((n' + 1) * L' ^ 2) = (n' + 1) * (2 * L') ^ 2 := by ring
      _ ≤ (2 * (m + 1)) * (3 * L) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have p2 : 4 ≤ L ^ 2 := by nlinarith
  have p3 : 4 * (m + 1) ≤ (m + 1) * L ^ 2 := by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ p2
  have p4 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
  have p5 : L ^ 2 ≤ (m + 1) * L ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-! ### The run -/

/-- One rebuild is paid by the operations of a period. -/
theorem fund (m : ℕ) : (m + 1) * lg m ^ 2 ≤ (m / balLen m + 1) * work m := by
  have h : m + 1 ≤ (m / balLen m + 1) * balLen m := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (balLen_pos m)
  calc _ ≤ (m / balLen m + 1) * balLen m * lg m ^ 2 := Nat.mul_le_mul_right _ h
    _ = _ := by unfold work; ring

theorem work_two {n m : ℕ} (h : n ≤ 2 * m + 2) : 4 * work n ≤ 27 * work m := by
  have h1 := balLen_two h
  have h2 : lg n ≤ lg m + 1 := log_two h
  have h3 : 2 ≤ lg m := two_le_L m
  unfold work
  calc 4 * (balLen n * lg n ^ 2) = balLen n * (2 * lg n) ^ 2 := by ring
    _ ≤ (3 * balLen m) * (3 * lg m) ^ 2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

theorem stepRT_made_eq (S : RState) (o : Op) : (stepRT S o).made = (stepT S.inst o).made +
    if S.clock + 1 < S.period then 0 else (buildRT (flatB (stepI S.inst o).val.blks).val).made := by
  simp only [stepRT, made_bind, made_plain, made_ite, made_pure, Nat.zero_add, val_of_forget (stepT_forget _ _), val_plain]

/-- **State, created nodes and steps through a run.** -/
theorem run_all (l₀ : List ℤ) (ops : List Op) : ∃ m, RInv m (applyAll l₀ ops) (runR l₀ ops) ∧
    (rRunT l₀ ops).2 ≤ 4032 * ((m + 1) * lg m) + ((runR l₀ ops).clock + 1) * (264000 * (balLen m * lg m)) ∧
    totalR l₀ ops + (runR l₀ ops).clock * (1040000 * work m) ≤ 16400000 * workSum l₀ ops := by
  induction ops using List.reverseRecOn with
  | nil =>
    obtain ⟨h1, h2, -⟩ := buildR_spec l₀
    refine ⟨l₀.length, h1, (buildRT_made l₀).trans (Nat.le_add_right _ _), ?_⟩
    change 0 + (buildR l₀).val.clock * _ ≤ _
    rw [h2]; simp
  | append_singleton ops o ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    rw [rRunT_snoc, runR_snoc, totalR_snoc, workSum_snoc, applyAll_snoc]
    unfold rStep
    rw [rRunT_fst, stepRT_made_eq]
    generalize runR l₀ ops = S at *
    generalize applyAll l₀ ops = l at *
    obtain ⟨a1, a2⟩ := apply_length l o
    have hu := h1.upp
    have hw := work_two (h1.low.trans (Nat.le_add_right _ 2))
    have hp := work_pos l.length
    by_cases hc : S.clock + 1 < S.period
    · obtain ⟨g1, g2, g3⟩ := stepR_go h1 o hc
      have hm := stepT_num h1.ok o (m := m) (by omega) (by omega)
      refine ⟨m, g1, ?_, ?_⟩
      · rw [g2, add_one_mul (S.clock + 1)]
        simp only [hc, ↓reduceIte]
        change _ ≤ 264000 * (balLen m * lg m) at hm
        omega
      · rw [g2, add_one_mul]; omega
    · obtain ⟨g1, g2, g3⟩ := stepR_renew h1 o hc
      have hm := stepT_num h1.ok o (m := (o.apply l).length) (by omega) (by omega)
      have hb := buildRT_made (o.apply l)
      have hf : (flatB (stepI S.inst o).val.blks).val = o.apply l := by
        rw [(flatB_spec _).1, (stepI_spec h1.ok o).1.vals]
      refine ⟨(o.apply l).length, g1, ?_, ?_⟩
      · rw [g2]
        simp only [hc, ↓reduceIte, hf]
        change _ ≤ 264000 * (balLen (o.apply l).length * lg (o.apply l).length) at hm
        omega
      · rw [g2]
        have hcl : S.clock + 1 = m / balLen m + 1 := by have := h1.clock; have := h1.period; omega
        have hfu := fund m
        rw [← hcl, add_one_mul S.clock] at hfu
        have e : S.clock * (1040000 * work m) = 1040000 * (S.clock * work m) := by ring
        rw [e] at h3
        omega

/-- **Memory `O(n log n)`** in the current length, after any operations. -/
theorem memoryB_le (l₀ : List ℤ) (ops : List Op) : memoryB l₀ ops ≤
    1600000 * ((applyAll l₀ ops).length + 1) * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1) := by
  obtain ⟨m, h1, h2, -⟩ := run_all l₀ ops
  have h3 := h1.ok.own
  have h4 := h1.low
  have hc := h1.clock
  rw [h1.period] at hc
  unfold memoryB
  rw [rRunT_fst]
  generalize runR l₀ ops = S at *
  generalize (applyAll l₀ ops).length = n at *
  have hl : lg m ≤ lg n + 1 := log_two (by omega)
  have hL : 2 ≤ lg n := two_le_L n
  change _ ≤ 1600000 * (n + 1) * lg n
  change _ ≤ 35 * ((n + 1) * lg n) at h3
  have h5 : (S.clock + 1) * balLen m ≤ 2 * (m + 1) := by
    have e1 := balLen_le m
    have e2 := Nat.div_mul_le_self m (balLen m)
    calc _ ≤ (m / balLen m + 1) * balLen m := Nat.mul_le_mul_right _ hc
      _ = m / balLen m * balLen m + balLen m := by ring
      _ ≤ _ := by omega
  have h6 : (S.clock + 1) * (264000 * (balLen m * lg m)) ≤ 528000 * ((m + 1) * lg m) := by
    calc _ = 264000 * ((S.clock + 1) * balLen m * lg m) := by ring
      _ ≤ 264000 * (2 * (m + 1) * lg m) := by gcongr
      _ = _ := by ring
  have h7 : 2 * ((m + 1) * lg m) ≤ 6 * ((n + 1) * lg n) := by
    calc _ = (m + 1) * (2 * lg m) := by ring
      _ ≤ (2 * (n + 1)) * (3 * lg n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have h8 : 1 ≤ (n + 1) * lg n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  rw [Nat.mul_assoc]
  omega

/-- **Time**, amortised, in the lengths at the operations. -/
theorem totalR_le (l₀ : List ℤ) (ops : List Op) : totalR l₀ ops ≤ 16400000 * workSum l₀ ops := by
  obtain ⟨m, -, -, h⟩ := run_all l₀ ops
  exact (Nat.le_add_right _ _).trans h

/-- The same in the usual form. -/
theorem totalR_real (l₀ : List ℤ) (ops : List Op) : (totalR l₀ ops : ℝ) ≤
    ∑ i ∈ Finset.range ops.length, 16400000 * (√(applyAll l₀ (ops.take i)).length + 1) *
      (Nat.log 2 ((applyAll l₀ (ops.take i)).length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ) := by
  have h : (totalR l₀ ops : ℝ) ≤ ((16400000 * workSum l₀ ops : ℕ) : ℝ) := Nat.cast_le.2 (totalR_le l₀ ops)
  refine h.trans ?_
  unfold workSum
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := balLen_pow (applyAll l₀ (ops.take i)).length
  unfold work lg
  push_cast
  linarith

/-- One operation, worst case: at most a rebuild. -/
theorem stepR_cost (l₀ : List ℤ) (ops : List Op) (o : Op) : (stepR (runR l₀ ops) o).cost ≤
    14000000 * ((applyAll l₀ ops).length + 1) * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1) ^ 2 := by
  obtain ⟨m, h1, -, -⟩ := run_all l₀ ops
  have h4 := h1.low
  have key : (stepR (runR l₀ ops) o).cost ≤
      9300000 * work (applyAll l₀ ops).length + 1 + 1040000 * ((m + 1) * lg m ^ 2) := by
    by_cases hc : (runR l₀ ops).clock + 1 < (runR l₀ ops).period
    · exact (stepR_go h1 o hc).2.2.trans (Nat.le_add_right _ _)
    · exact (stepR_renew h1 o hc).2.2
  refine key.trans ?_
  generalize (applyAll l₀ ops).length = n at *
  have hl : lg m ≤ lg n + 1 := log_two (by omega)
  have hL : 2 ≤ lg n := two_le_L n
  change _ ≤ 14000000 * (n + 1) * lg n ^ 2
  have h5 : work n ≤ (n + 1) * lg n ^ 2 := Nat.mul_le_mul_right _ (balLen_le n)
  have h7 : 4 * ((m + 1) * lg m ^ 2) ≤ 18 * ((n + 1) * lg n ^ 2) := by
    calc _ = (m + 1) * (2 * lg m) ^ 2 := by ring
      _ ≤ (2 * (n + 1)) * (3 * lg n) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have h8 := (work_pos n).trans h5
  rw [Nat.mul_assoc]
  omega

theorem reportR_exact (l₀ : List ℤ) (ops : List Op) : (reportR (runR l₀ ops)).val = lis (applyAll l₀ ops) := by
  obtain ⟨m, h, -, -⟩ := run_all l₀ ops
  exact h.ok.ans

theorem prefixR_spec (l₀ : List ℤ) (ops : List Op) (r : ℕ) :
    (prefixR (runR l₀ ops) r).val = lis ((applyAll l₀ ops).take r) ∧
    (prefixR (runR l₀ ops) r).cost ≤
      6200 * balLen (applyAll l₀ ops).length * (Nat.log 2 ((applyAll l₀ ops).length + 2) + 1) := by
  obtain ⟨m, hm, -, -⟩ := run_all l₀ ops
  have h := hm.ok
  generalize (runR l₀ ops) = S at *
  generalize applyAll l₀ ops = l at *
  obtain ⟨h1, h2⟩ := prefixB_spec (b := 2 * qOf S.inst.k + 2) (N := l.length + 1) _ r .nil [] h.ok
    Ordnode.valid_nil rfl (fun x hx => (h.good.le x hx).trans (Nat.le_succ _))
    (by rw [List.nil_append, h.vals]; exact Nat.le_succ _)
  have h3 := prefix_num h.good.isK h.length
  refine ⟨?_, ?_⟩
  · rw [List.nil_append, h.vals] at h1; exact h1
  · have e : (prefixR S r).cost = 1 + (prefixB r .nil S.inst.blks).cost := rfl
    rw [e]; omega

theorem buildR_cost (l : List ℤ) :
    (buildR l).cost ≤ 230010 * (l.length + 1) * (Nat.log 2 (l.length + 2) + 1) ^ 2 := by
  have h := (buildR_spec l).2.2
  have hL : 2 ≤ lg l.length := two_le_L _
  refine h.trans ?_
  change _ ≤ 230010 * (l.length + 1) * lg l.length ^ 2
  generalize lg l.length = L at *
  have p1 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
  have p2 : L ^ 2 ≤ (l.length + 1) * L ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.mul_assoc]
  omega

end RangeLIS.SqrtIndel
