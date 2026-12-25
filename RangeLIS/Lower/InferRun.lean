import RangeLIS.Lower.InferDefs

/-!
# The assembled γ-OuMv algorithm: correctness and exact cost (LOWER.md §3 S2–S4)

Definitions: `InferDefs.lean`. What is proved here, for any gadget family and any structure:
* `asm_correct`: if the structure is `Correct` and the family is a `Gadget` for `(R, C, M)`
  whose initial array is the integer list `init`, the assembled algorithm outputs `uᵀMv` for
  every pair (online by construction of `OuMvAlg`).
* `asm_pre_cost`, `asm_run_cost`: preprocessing costs exactly `D`'s build plus
  `kb·(N+R+C+1)`; the computation costs exactly `D`'s cost on the flat transcript `oumvOps`
  (the one `l1_transcript` / `l2_transcript_band` are about) plus `n3·kb·(R+C+1)`.
* `asm_run_cost_le`: with `AmortBound D U Q`, the computation costs at most
  `(N + n3·R)·U(N) + (N + n3·C)·Q(N) + n3·kb·(R+C+1)`.
* `amort_of_worst`: worst-case bounds imply the amortised bound.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-! ### Running a structure -/

theorem exec_append (D : RLStruct) (s : D.State) (o₁ o₂ : List Op) :
    D.exec s (o₁ ++ o₂) =
      ((D.exec (D.exec s o₁).1 o₂).1, (D.exec s o₁).2.1 ++ (D.exec (D.exec s o₁).1 o₂).2.1,
        (D.exec s o₁).2.2 + (D.exec (D.exec s o₁).1 o₂).2.2) := by
  induction o₁ generalizing s with
  | nil => simp [RLStruct.exec]
  | cons o os ih =>
    cases o with
    | assign p y => simp only [List.cons_append, RLStruct.exec, ih, Nat.add_assoc]
    | query l r => simp only [List.cons_append, RLStruct.exec, ih, Nat.add_assoc, List.cons_append]

theorem runOps_length (a : Arr) (ops : List Op) : (runOps a ops).1.length = a.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | assign p y => simp only [runOps]; rw [ih]; simp
    | query l r => simp only [runOps]; exact ih a

theorem validOps_append {N : ℕ} {o₁ o₂ : List Op} :
    ValidOps N (o₁ ++ o₂) ↔ ValidOps N o₁ ∧ ValidOps N o₂ := by
  unfold ValidOps
  constructor
  · intro h; exact ⟨fun o ho => h o (List.mem_append_left _ ho),
      fun o ho => h o (List.mem_append_right _ ho)⟩
  · rintro ⟨h₁, h₂⟩ o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact h₁ o ho
    · exact h₂ o ho

/-- State `s` of `D` represents array `a`: on every valid continuation it answers as the
specification does from `a`. -/
def Rep (D : RLStruct) (s : D.State) (a : Arr) : Prop :=
  ∀ ops, ValidOps a.length ops → (D.exec s ops).2.1 = (runOps a ops).2

theorem rep_build (D : RLStruct) (hD : D.Correct) (l : List ℤ) :
    Rep D (D.build l).1 (l.map some) := by
  intro ops h
  rw [List.length_map] at h
  exact hD l ops h

theorem rep_exec (D : RLStruct) {s : D.State} {a : Arr} (h : Rep D s a) {ops : List Op}
    (hv : ValidOps a.length ops) : Rep D (D.exec s ops).1 (runOps a ops).1 := by
  intro ops' hv'
  rw [runOps_length] at hv'
  have h1 := h (ops ++ ops') (validOps_append.2 ⟨hv, hv'⟩)
  rw [exec_append, runOps_append, h ops hv] at h1
  exact List.append_cancel_left h1

/-! ### The transcript is valid -/

theorem valid_roundOps (C R N : ℕ) (G : GadgetData) (hG : ∀ i, i < R → G.tpos i < N)
    (vOld u v : ℕ → Bool) : ValidOps N (roundOps C R G vOld u v) := by
  intro o ho p y hpy
  subst hpy
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 ho
    simp only [Op.assign.injEq] at he
    rw [← he.1]
    exact hG i (List.mem_range.1 (List.mem_filter.1 hi).1)
  · obtain ⟨j, _, he⟩ := List.mem_map.1 ho
    cases he

theorem valid_oumvOps (C R N : ℕ) (G : GadgetData) (hG : ∀ i, i < R → G.tpos i < N)
    (vOld : ℕ → Bool) (ps : List Pair) : ValidOps N (oumvOps C R G vOld ps) := by
  induction ps generalizing vOld with
  | nil => intro o ho; cases ho
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    exact validOps_append.2 ⟨valid_roundOps C R N G hG vOld u v, ih v⟩

/-! ### The assembled algorithm -/

/-- Outputs of the assembled algorithm from a state that represents `a`: the decoded answers
of the specification, round by round. -/
theorem asm_runFrom_out (fam : GFam) (kb : ℕ) (D : RLStruct) (R C N : ℕ) (M : ℕ → ℕ → Bool)
    (hG : ∀ i, i < R → (fam.data R C M).tpos i < N) :
    ∀ (ps : List Pair) (s : D.State) (a : Arr) (vOld : ℕ → Bool), Rep D s a → a.length = N →
      ((asm fam kb D).runFrom (s, R, C, M, vOld) ps).1 =
        List.zipWith (fun p ans => decode C (fam.data R C M) p.1 ans) ps
          (roundAnswers C R (fam.data R C M) a vOld ps) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _; rfl
  | cons p ps ih =>
    intro s a vOld hrep hlen
    obtain ⟨u, v⟩ := p
    have hv : ValidOps a.length (roundOps C R (fam.data R C M) vOld u v) :=
      valid_roundOps C R a.length _ (fun i hi => hlen ▸ hG i hi) vOld u v
    simp only [OuMvAlg.runFrom, roundAnswers, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [asm]; rw [hrep _ hv]
    · exact ih _ _ v (rep_exec D hrep hv) (by rw [runOps_length, hlen])

/-- Cost of the assembled algorithm's computation from any state. -/
theorem asm_runFrom_cost (fam : GFam) (kb : ℕ) (D : RLStruct) (R C : ℕ) (M : ℕ → ℕ → Bool) :
    ∀ (ps : List Pair) (s : D.State) (vOld : ℕ → Bool),
      ((asm fam kb D).runFrom (s, R, C, M, vOld) ps).2 =
        (D.exec s (oumvOps C R (fam.data R C M) vOld ps)).2.2 + ps.length * (kb * (R + C + 1)) := by
  intro ps
  induction ps with
  | nil => intro _ _; simp [OuMvAlg.runFrom, oumvOps, RLStruct.exec]
  | cons p ps ih =>
    intro s vOld
    obtain ⟨u, v⟩ := p
    have hs : ((asm fam kb D).step (s, R, C, M, vOld) u v).1.2 =
        ((D.exec s (roundOps C R (fam.data R C M) vOld u v)).1, R, C, M, v) := rfl
    have hc : ((asm fam kb D).step (s, R, C, M, vOld) u v).2 =
        (D.exec s (roundOps C R (fam.data R C M) vOld u v)).2.2 + kb * (R + C + 1) := rfl
    simp only [OuMvAlg.runFrom, oumvOps, exec_append, List.length_cons]
    rw [hs, hc, ih]
    ring

/-- **Correctness of the assembled algorithm.** If `D` is correct and the family is a gadget
for `(R, C, M)` whose initial array is `init` (with `0 < R` built into the gadget), the
algorithm outputs `uᵀMv` for every pair, in order. -/
theorem asm_correct (fam : GFam) (kb : ℕ) (D : RLStruct) (hD : D.Correct) (R C n3 : ℕ)
    (M : ℕ → ℕ → Bool) (G : Gadget C R M) (hdata : G.toGadgetData = fam.data R C M)
    (hinit : (fam.init R C M).map some = G.arr (fun _ => false)) (ps : List Pair) :
    ((asm fam kb D).run C R n3 M ps).1 = ps.map (fun p => uMv C R M p.1 p.2) := by
  have hG : ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length := by
    intro i hi
    have := G.tpos_lt (fun _ => false) i hi
    rw [← hinit, List.length_map, hdata] at this
    exact this
  have h := asm_runFrom_out fam kb D R C _ M hG ps _ _ (fun _ => false)
    (rep_build D hD (fam.init R C M)) (List.length_map _)
  change ((asm fam kb D).runFrom ((D.build (fam.init R C M)).1, R, C, M, fun _ => false) ps).1 = _
  rw [h, hinit, ← hdata, ← oumvRun_eq_decode]
  exact oumv_correct G _ ps

/-- Preprocessing cost of the assembled algorithm, exactly. -/
theorem asm_pre_cost (fam : GFam) (kb : ℕ) (D : RLStruct) (n1 n2 n3 : ℕ) (M : ℕ → ℕ → Bool) :
    ((asm fam kb D).pre n1 n2 n3 M).2 =
      (D.build (fam.init n2 n1 M)).2 + kb * ((fam.init n2 n1 M).length + n2 + n1 + 1) := rfl

/-- Computation cost of the assembled algorithm, exactly: `D`'s cost on the flat transcript
plus the bookkeeping. -/
theorem asm_run_cost (fam : GFam) (kb : ℕ) (D : RLStruct) (R C n3 : ℕ) (M : ℕ → ℕ → Bool)
    (ps : List Pair) :
    ((asm fam kb D).run C R n3 M ps).2 =
      (D.exec (D.build (fam.init R C M)).1 (oumvOps C R (fam.data R C M) (fun _ => false) ps)).2.2 +
        ps.length * (kb * (R + C + 1)) :=
  asm_runFrom_cost fam kb D R C M ps _ _

theorem numAssign_oumvOps_le (C R : ℕ) (G : GadgetData) (v₀ : ℕ → Bool) (ps : List Pair) :
    numAssign (oumvOps C R G v₀ ps) ≤ ps.length * R := by
  have h := oumv_cost_le C R G 1 0 v₀ ps
  simpa [opsCost] using h

theorem numQuery_oumvOps_le (C R : ℕ) (G : GadgetData) (v₀ : ℕ → Bool) (ps : List Pair) :
    numQuery (oumvOps C R G v₀ ps) ≤ ps.length * C := by
  have h := oumv_cost_le C R G 0 1 v₀ ps
  simpa [opsCost] using h

/-- **Amortised cost of the assembled algorithm** (LOWER.md S4 before the choice of `n3`):
with `N` the length of the initial array and `U, Q ≥ 0`, the computation on `n3` pairs costs
at most `(N + n3·R)·U(N) + (N + n3·C)·Q(N) + n3·kb·(R+C+1)`. -/
theorem asm_run_cost_le (fam : GFam) (kb : ℕ) (D : RLStruct) (U Q : ℕ → ℝ)
    (hT : D.AmortBound U Q) (R C n3 : ℕ) (M : ℕ → ℕ → Bool)
    (hG : ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length)
    (hU : 0 ≤ U (fam.init R C M).length) (hQ : 0 ≤ Q (fam.init R C M).length)
    (hne : fam.init R C M ≠ []) (ps : List Pair) (hn3 : ps.length = n3) :
    (((asm fam kb D).run C R n3 M ps).2 : ℝ) ≤
      (((fam.init R C M).length : ℝ) + n3 * R) * U (fam.init R C M).length +
        (((fam.init R C M).length : ℝ) + n3 * C) * Q (fam.init R C M).length +
        n3 * (kb * (R + C + 1)) := by
  rw [asm_run_cost, Nat.cast_add]
  have hv := valid_oumvOps C R _ (fam.data R C M) hG (fun _ => false) ps
  have h1 := hT (fam.init R C M) _ hne hv
  have hA : (numAssign (oumvOps C R (fam.data R C M) (fun _ => false) ps) : ℝ) ≤ n3 * R := by
    exact_mod_cast hn3 ▸ numAssign_oumvOps_le C R _ _ ps
  have hQ' : (numQuery (oumvOps C R (fam.data R C M) (fun _ => false) ps) : ℝ) ≤ n3 * C := by
    exact_mod_cast hn3 ▸ numQuery_oumvOps_le C R _ _ ps
  have e : ((ps.length * (kb * (R + C + 1)) : ℕ) : ℝ) = n3 * (kb * (R + C + 1)) := by
    rw [← hn3]; push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hA hU, mul_le_mul_of_nonneg_right hQ' hQ]

/-! ### Worst case implies amortised -/

/-- Worst-case bounds give the amortised bound (with room: not even the `N·U(N)` and
`N·Q(N)` terms are used). -/
theorem amort_of_worst (D : RLStruct) (U Q : ℕ → ℝ) (hW : D.WorstBound U Q)
    (hU : ∀ N, 0 ≤ U N) (hQ : ∀ N, 0 ≤ Q N) : D.AmortBound U Q := by
  intro a ops hne hv
  -- cost of `ops₂` after a valid prefix `ops₁`
  have key : ∀ ops₂ ops₁, ValidOps a.length (ops₁ ++ ops₂) →
      ((D.exec (D.exec (D.build a).1 ops₁).1 ops₂).2.2 : ℝ) ≤
        numAssign ops₂ * U a.length + numQuery ops₂ * Q a.length := by
    intro ops₂
    induction ops₂ with
    | nil => intro _ _; simp [RLStruct.exec, numAssign, numQuery]
    | cons o os ih =>
      intro ops₁ hv'
      have hv1 : ValidOps a.length ops₁ := (validOps_append.1 hv').1
      have hrest : ValidOps a.length ((ops₁ ++ [o]) ++ os) := by
        simpa [List.append_assoc] using hv'
      have hstep := ih (ops₁ ++ [o]) hrest
      rw [exec_append] at hstep
      have hW1 := hW a ops₁ hne hv1
      cases o with
      | assign p y =>
        have hp : p < a.length :=
          (validOps_append.1 hv').2 _ (List.mem_cons_self) p y rfl
        simp only [RLStruct.exec] at hstep ⊢
        have h0 := hW1.1 p y hp
        have hc : numAssign (Op.assign p y :: os) = numAssign os + 1 := by
          simp [numAssign]
        have hq : numQuery (Op.assign p y :: os) = numQuery os := by
          simp [numQuery]
        rw [hc, hq]; push_cast
        linarith
      | query l r =>
        simp only [RLStruct.exec] at hstep ⊢
        have h0 := hW1.2 l r
        have hc : numQuery (Op.query l r :: os) = numQuery os + 1 := by
          simp [numQuery]
        have hq : numAssign (Op.query l r :: os) = numAssign os := by
          simp [numAssign]
        rw [hc, hq]; push_cast
        linarith
  have h := key ops [] (by simpa using hv)
  simp only [RLStruct.exec] at h
  have hN : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  nlinarith [mul_nonneg hN (hU a.length), mul_nonneg hN (hQ a.length)]

end RangeLIS.Lower.Infer
