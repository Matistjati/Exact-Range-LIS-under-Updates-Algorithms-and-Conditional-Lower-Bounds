import RangeLIS.LowerSmall.Rank

/-!
# The algorithm with ranks: correctness and exact cost

The analogue of `RangeLIS/Lower/InferRun.lean` for `asmS` and a structure that is correct only on small values.

* `repR_build`, `repR_exec`: the state of `D` built on the ranked initial array represents the unranked array, for
  every continuation whose assigned values lie in `famVals` (`RepR`).
* `asmS_correct`: for a gadget whose `famVals` has at most `2N` entries, `asmS` outputs `uᵀMv` for every pair.
* `asmS_pre_cost`, `asmS_run_cost`: exact costs; `asmS_run_cost_le`: with `AmortBoundSmall`.
-/

namespace RangeLIS.Lower.Small

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer

/-! ### Values -/

theorem assignIn_append {V : Set ℤ} {o₁ o₂ : List Op} :
    AssignIn V (o₁ ++ o₂) ↔ AssignIn V o₁ ∧ AssignIn V o₂ := by
  unfold AssignIn
  constructor
  · intro h; exact ⟨fun o ho => h o (List.mem_append_left _ ho),
      fun o ho => h o (List.mem_append_right _ ho)⟩
  · rintro ⟨h₁, h₂⟩ o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact h₁ o ho
    · exact h₂ o ho

theorem valsIn_runOps {V : Set ℤ} : ∀ (ops : List Op) (a : Arr), ValsIn V a → AssignIn V ops →
    ValsIn V (runOps a ops).1 := by
  intro ops
  induction ops with
  | nil => intro a ha _; exact ha
  | cons o os ih =>
    intro a ha ho
    have ho' : AssignIn V os := fun o' h' => ho o' (List.mem_cons_of_mem _ h')
    cases o with
    | assign p y =>
      have hy : y ∈ V := ho _ (List.mem_cons_self) p y rfl
      refine ih _ ?_ ho'
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact ha x hx
      · cases hx; exact hy
    | query l r => exact ih a ha ho'

theorem assignIn_roundOps {V : Set ℤ} (C R : ℕ) (G : GadgetData)
    (hV : ∀ i, i < R → ∀ b, G.tval i b ∈ V) (vOld u v : ℕ → Bool) :
    AssignIn V (roundOps C R G vOld u v) := by
  intro o ho p y hpy
  subst hpy
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 ho
    simp only [Op.assign.injEq] at he
    rw [← he.2]
    exact hV i (List.mem_range.1 (List.mem_filter.1 hi).1) _
  · obtain ⟨j, _, he⟩ := List.mem_map.1 ho
    cases he

theorem assignIn_oumvOps {V : Set ℤ} (C R : ℕ) (G : GadgetData)
    (hV : ∀ i, i < R → ∀ b, G.tval i b ∈ V) (vOld : ℕ → Bool) (ps : List Pair) :
    AssignIn V (oumvOps C R G vOld ps) := by
  induction ps generalizing vOld with
  | nil => intro o ho; cases ho
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    exact assignIn_append.2 ⟨assignIn_roundOps C R G hV vOld u v, ih v⟩

/-! ### Small inputs -/

theorem smallArr_map (Vl init : List ℤ) (hsub : ∀ x ∈ init, x ∈ Vl)
    (hlen : Vl.length ≤ 2 * init.length) : SmallArr (init.map (rk Vl)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  rw [List.length_map]
  have := rk_le Vl (hsub x hx)
  exact ⟨rk_pos _ _, by omega⟩

theorem smallOps_map (Vl : List ℤ) (N : ℕ) (hlen : Vl.length ≤ 2 * N) (ops : List Op)
    (hv : ValidOps N ops) (hA : AssignIn {x | x ∈ Vl} ops) :
    SmallOps N (ops.map (mapOp (rk Vl))) := by
  intro o ho p y he
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  cases o' with
  | assign p' y' =>
    simp only [mapOp, Op.assign.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have := rk_le Vl (hA _ ho' p' y' rfl)
    exact ⟨hv _ ho' p' y' rfl, rk_pos _ _, by omega⟩
  | query l r => simp [mapOp] at he

/-! ### Representation -/

/-- `s` represents the array `a` (unranked values, all in `V`) for continuations with values in `V`, issued
through `f`. -/
def RepR (D : RLStruct) (f : ℤ → ℤ) (V : Set ℤ) (s : D.State) (a : Arr) : Prop :=
  ValsIn V a ∧ ∀ ops, ValidOps a.length ops → AssignIn V ops →
    (D.exec s (ops.map (mapOp f))).2.1 = (runOps a ops).2

theorem repR_build (D : RLStruct) (hD : D.CorrectSmall) (Vl init : List ℤ)
    (hsub : ∀ x ∈ init, x ∈ Vl) (hlen : Vl.length ≤ 2 * init.length) :
    RepR D (rk Vl) {x | x ∈ Vl} (D.build (init.map (rk Vl))).1 (init.map some) := by
  have hvals : ValsIn {x | x ∈ Vl} (init.map some) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
    rw [Option.some.injEq] at he
    subst he
    exact hsub _ hy
  refine ⟨hvals, fun ops hv hA => ?_⟩
  rw [List.length_map] at hv
  have h := hD _ _ (smallArr_map Vl init hsub hlen)
    (by rw [List.length_map]; exact smallOps_map Vl _ hlen ops hv hA)
  rw [h]
  have e : (init.map (rk Vl)).map some = (init.map some).map (Option.map (rk Vl)) := by
    simp [List.map_map, Function.comp_def]
  rw [e, runOps_map (rk Vl) {x | x ∈ Vl} (rk_strictMonoOn Vl) ops _ hvals hA]

theorem repR_exec (D : RLStruct) {f : ℤ → ℤ} {V : Set ℤ} {s : D.State} {a : Arr}
    (h : RepR D f V s a) {ops : List Op} (hv : ValidOps a.length ops) (hA : AssignIn V ops) :
    RepR D f V (D.exec s (ops.map (mapOp f))).1 (runOps a ops).1 := by
  refine ⟨valsIn_runOps ops a h.1 hA, fun ops' hv' hA' => ?_⟩
  rw [runOps_length] at hv'
  have h1 := h.2 (ops ++ ops') (validOps_append.2 ⟨hv, hv'⟩) (assignIn_append.2 ⟨hA, hA'⟩)
  rw [List.map_append, exec_append, runOps_append, h.2 ops hv hA] at h1
  exact List.append_cancel_left h1

/-! ### The algorithm -/

theorem asmS_runFrom_out (fam : GFam) (kb : ℕ) (D : RLStruct) (R C N : ℕ) (M : ℕ → ℕ → Bool)
    (hG : ∀ i, i < R → (fam.data R C M).tpos i < N)
    (hV : ∀ i, i < R → ∀ b, (fam.data R C M).tval i b ∈ {x | x ∈ famVals fam R C M}) :
    ∀ (ps : List Pair) (s : D.State) (a : Arr) (vOld : ℕ → Bool),
      RepR D (rk (famVals fam R C M)) {x | x ∈ famVals fam R C M} s a → a.length = N →
      ((asmS fam kb D).runFrom (s, R, C, M, vOld) ps).1 =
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
    have hA := assignIn_roundOps C R (fam.data R C M) hV vOld u v
    simp only [OuMvAlg.runFrom, roundAnswers, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [asmS]; rw [hrep.2 _ hv hA]
    · exact ih _ _ v (repR_exec D hrep hv hA) (by rw [runOps_length, hlen])

/-- The values a gadget can assign lie in `famVals`. -/
theorem tval_mem_famVals (fam : GFam) (R C : ℕ) (M : ℕ → ℕ → Bool) (G : Gadget C R M)
    (hdata : G.toGadgetData = fam.data R C M)
    (hinit : (fam.init R C M).map some = G.arr (fun _ => false)) :
    ∀ i, i < R → ∀ b, (fam.data R C M).tval i b ∈ {x | x ∈ famVals fam R C M} := by
  intro i hi b
  simp only [Set.mem_ofPred_eq, famVals, List.mem_append, List.mem_map, List.mem_range]
  cases b with
  | true => exact Or.inr ⟨i, hi, rfl⟩
  | false =>
    left
    have h := gadget_get_tpos G (fun _ => false) i hi
    rw [← hinit, hdata] at h
    simp only [get, List.getElem?_map] at h
    rcases hx : (fam.init R C M)[(fam.data R C M).tpos i]? with _ | x
    · rw [hx] at h; cases h
    · rw [hx] at h
      cases h
      exact List.mem_of_getElem? hx

/-- **Correctness** of `asmS`: a structure correct on small values, a gadget whose initial array is `init` and whose
`famVals` has at most `2N` entries. -/
theorem asmS_correct (fam : GFam) (kb : ℕ) (D : RLStruct) (hD : D.CorrectSmall) (R C n3 : ℕ)
    (M : ℕ → ℕ → Bool) (G : Gadget C R M) (hdata : G.toGadgetData = fam.data R C M)
    (hinit : (fam.init R C M).map some = G.arr (fun _ => false))
    (hlen : (famVals fam R C M).length ≤ 2 * (fam.init R C M).length) (ps : List Pair) :
    ((asmS fam kb D).run C R n3 M ps).1 = ps.map (fun p => uMv C R M p.1 p.2) := by
  have hG : ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length := by
    intro i hi
    have := G.tpos_lt (fun _ => false) i hi
    rw [← hinit, List.length_map, hdata] at this
    exact this
  have hsub : ∀ x ∈ fam.init R C M, x ∈ famVals fam R C M := fun x hx => List.mem_append_left _ hx
  have h := asmS_runFrom_out fam kb D R C _ M hG (tval_mem_famVals fam R C M G hdata hinit) ps _ _
    (fun _ => false) (repR_build D hD _ _ hsub hlen) (List.length_map _)
  change ((asmS fam kb D).runFrom ((D.build ((fam.init R C M).map (rk (famVals fam R C M)))).1,
    R, C, M, fun _ => false) ps).1 = _
  rw [h, hinit, ← hdata, ← oumvRun_eq_decode]
  exact oumv_correct G _ ps

/-! ### Cost -/

theorem asmS_runFrom_cost (fam : GFam) (kb : ℕ) (D : RLStruct) (R C : ℕ) (M : ℕ → ℕ → Bool) :
    ∀ (ps : List Pair) (s : D.State) (vOld : ℕ → Bool),
      ((asmS fam kb D).runFrom (s, R, C, M, vOld) ps).2 =
        (D.exec s ((oumvOps C R (fam.data R C M) vOld ps).map
          (mapOp (rk (famVals fam R C M))))).2.2 + ps.length * (kb * (R + C + 1)) := by
  intro ps
  induction ps with
  | nil => intro _ _; simp [OuMvAlg.runFrom, oumvOps, RLStruct.exec]
  | cons p ps ih =>
    intro s vOld
    obtain ⟨u, v⟩ := p
    set f := mapOp (rk (famVals fam R C M))
    have hs : ((asmS fam kb D).step (s, R, C, M, vOld) u v).1.2 =
        ((D.exec s ((roundOps C R (fam.data R C M) vOld u v).map f)).1, R, C, M, v) := rfl
    have hc : ((asmS fam kb D).step (s, R, C, M, vOld) u v).2 =
        (D.exec s ((roundOps C R (fam.data R C M) vOld u v).map f)).2.2 + kb * (R + C + 1) := rfl
    simp only [OuMvAlg.runFrom, oumvOps, List.map_append, exec_append, List.length_cons]
    rw [hs, hc, ih]
    ring

theorem asmS_pre_cost (fam : GFam) (kb : ℕ) (D : RLStruct) (n1 n2 n3 : ℕ) (M : ℕ → ℕ → Bool) :
    ((asmS fam kb D).pre n1 n2 n3 M).2 =
      (D.build ((fam.init n2 n1 M).map (rk (famVals fam n2 n1 M)))).2 +
        kb * ((fam.init n2 n1 M).length + n2 + n1 + 1) + kb * ((famVals fam n2 n1 M).length + 1) ^ 2 :=
  rfl

/-- **Amortised cost** of `asmS`, from `AmortBoundSmall`. -/
theorem asmS_run_cost_le (fam : GFam) (kb : ℕ) (D : RLStruct) (U Q : ℕ → ℝ)
    (hT : D.AmortBoundSmall U Q) (R C n3 : ℕ) (M : ℕ → ℕ → Bool)
    (hG : ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length)
    (hV : ∀ i, i < R → ∀ b, (fam.data R C M).tval i b ∈ {x | x ∈ famVals fam R C M})
    (hlen : (famVals fam R C M).length ≤ 2 * (fam.init R C M).length)
    (hU : 0 ≤ U (fam.init R C M).length) (hQ : 0 ≤ Q (fam.init R C M).length)
    (hne : fam.init R C M ≠ []) (ps : List Pair) (hn3 : ps.length = n3) :
    (((asmS fam kb D).run C R n3 M ps).2 : ℝ) ≤
      (((fam.init R C M).length : ℝ) + n3 * R) * U (fam.init R C M).length +
        (((fam.init R C M).length : ℝ) + n3 * C) * Q (fam.init R C M).length +
        n3 * (kb * (R + C + 1)) := by
  have hrun : ((asmS fam kb D).run C R n3 M ps).2 =
      (D.exec (D.build ((fam.init R C M).map (rk (famVals fam R C M)))).1
        ((oumvOps C R (fam.data R C M) (fun _ => false) ps).map
          (mapOp (rk (famVals fam R C M))))).2.2 + ps.length * (kb * (R + C + 1)) :=
    asmS_runFrom_cost fam kb D R C M ps _ _
  rw [hrun, Nat.cast_add]
  have hsub : ∀ x ∈ fam.init R C M, x ∈ famVals fam R C M := fun x hx => List.mem_append_left _ hx
  have hv := valid_oumvOps C R _ (fam.data R C M) hG (fun _ => false) ps
  have hA := assignIn_oumvOps C R (fam.data R C M) hV (fun _ => false) ps
  have h1 := hT _ _ (by simpa using hne) (smallArr_map _ _ hsub hlen)
    (by rw [List.length_map]; exact smallOps_map _ _ hlen _ hv hA)
  rw [List.length_map, numAssign_map, numQuery_map] at h1
  have hA' : (numAssign (oumvOps C R (fam.data R C M) (fun _ => false) ps) : ℝ) ≤ n3 * R := by
    exact_mod_cast hn3 ▸ numAssign_oumvOps_le C R _ _ ps
  have hQ' : (numQuery (oumvOps C R (fam.data R C M) (fun _ => false) ps) : ℝ) ≤ n3 * C := by
    exact_mod_cast hn3 ▸ numQuery_oumvOps_le C R _ _ ps
  have e : ((ps.length * (kb * (R + C + 1)) : ℕ) : ℝ) = n3 * (kb * (R + C + 1)) := by
    rw [← hn3]; push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hA' hU, mul_le_mul_of_nonneg_right hQ' hQ]

end RangeLIS.Lower.Small
