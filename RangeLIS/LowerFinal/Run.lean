import RangeLIS.LowerFinal.ChainQ

/-!
# The algorithm with ranks under the restricted hypotheses

`LowerSmall/Run.lean` with the representation restricted to continuations whose queries satisfy
`l ≤ r < N` (`QueryIn`), and the structure used only on non-empty arrays.
* `queryIn_roundOps`, `queryIn_oumvOps`: the reduction's queries are in range when the gadget's are.
* `minFam_query`: the min gadget's query `j < C` has `ql j ≤ qr j < N`.
* `asmS_correctF`, `asmS_run_cost_leF`: correctness and amortised cost from `CorrectF`, `AmortBoundF`.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

theorem queryIn_append {N : ℕ} {o₁ o₂ : List Op} :
    QueryIn N (o₁ ++ o₂) ↔ QueryIn N o₁ ∧ QueryIn N o₂ := by
  unfold QueryIn
  constructor
  · intro h; exact ⟨fun o ho => h o (List.mem_append_left _ ho),
      fun o ho => h o (List.mem_append_right _ ho)⟩
  · rintro ⟨h₁, h₂⟩ o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact h₁ o ho
    · exact h₂ o ho

theorem queryIn_map (f : ℤ → ℤ) {N : ℕ} {ops : List Op} (h : QueryIn N ops) :
    QueryIn N (ops.map (mapOp f)) := by
  intro o ho l r he
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  cases o' with
  | assign p y => simp [mapOp] at he
  | query l' r' =>
    simp only [mapOp, Op.query.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h _ ho' l' r' rfl

theorem queryIn_roundOps (C R N : ℕ) (G : GadgetData)
    (hQ : ∀ j, j < C → G.ql j ≤ G.qr j ∧ G.qr j < N) (vOld u v : ℕ → Bool) :
    QueryIn N (roundOps C R G vOld u v) := by
  intro o ho l r hlr
  subst hlr
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨i, _, he⟩ := List.mem_map.1 ho
    cases he
  · obtain ⟨j, hj, he⟩ := List.mem_map.1 ho
    simp only [Op.query.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hQ j (List.mem_range.1 (List.mem_filter.1 hj).1)

theorem queryIn_oumvOps (C R N : ℕ) (G : GadgetData)
    (hQ : ∀ j, j < C → G.ql j ≤ G.qr j ∧ G.qr j < N) (vOld : ℕ → Bool) (ps : List Pair) :
    QueryIn N (oumvOps C R G vOld ps) := by
  induction ps generalizing vOld with
  | nil => intro o ho; cases ho
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    exact queryIn_append.2 ⟨queryIn_roundOps C R N G hQ vOld u v, ih v⟩

theorem length_flatMap_range_le (f : ℕ → List ℤ) {m Q : ℕ} (h : m ≤ Q) :
    ((List.range m).flatMap f).length ≤ ((List.range Q).flatMap f).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append, List.length_append]
  omega

/-- The min gadget's queries are in range. -/
theorem minFam_query (R C : ℕ) (M : ℕ → ℕ → Bool) (j : ℕ) (hj : j < C) :
    (minFam.data R C M).ql j ≤ (minFam.data R C M).qr j ∧
      (minFam.data R C M).qr j < (minFam.init R C M).length := by
  change minQL C R (3 * min C R + 1) M j ≤ minQR C R (3 * min C R + 1) M j ∧
    minQR C R (3 * min C R + 1) M j < (minVals C R (3 * min C R + 1) M (fun _ => false)).length
  set S := 3 * min C R + 1
  have hL := length_flatMap_range_le (minLeftCol C R S M) hj.le
  have hRt := length_flatMap_range_le (minRightCol C R S) (Nat.sub_le C j)
  have hpos : 1 ≤ ((List.range (C - j)).flatMap (minRightCol C R S)).length := by
    obtain ⟨d, hd⟩ : ∃ d, C - j = d + 1 := ⟨C - j - 1, by omega⟩
    rw [hd, List.range_succ, List.flatMap_append, List.length_append]
    simp [minRightCol, run]
    omega
  simp only [minQL, minQR, minVals, minLeft, minMid, List.length_append, List.length_map,
    List.length_reverse, List.length_range]
  omega

/-! ### Representation for in-range continuations -/

/-- `s` represents `a` (values in `V`) for continuations with in-range queries and values in `V`. -/
def RepF (D : RLStruct) (f : ℤ → ℤ) (V : Set ℤ) (s : D.State) (a : Arr) : Prop :=
  ValsIn V a ∧ ∀ ops, ValidOps a.length ops → QueryIn a.length ops → AssignIn V ops →
    (D.exec s (ops.map (mapOp f))).2.1 = (runOps a ops).2

theorem repF_build (D : RLStruct) (hD : D.CorrectF) (Vl init : List ℤ) (hne : init ≠ [])
    (hsub : ∀ x ∈ init, x ∈ Vl) (hlen : Vl.length ≤ 2 * init.length) :
    RepF D (rk Vl) {x | x ∈ Vl} (D.build (init.map (rk Vl))).1 (init.map some) := by
  have hvals : ValsIn {x | x ∈ Vl} (init.map some) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
    rw [Option.some.injEq] at he
    subst he
    exact hsub _ hy
  refine ⟨hvals, fun ops hv hq hA => ?_⟩
  rw [List.length_map] at hv hq
  have h := hD _ _ (by simpa using hne) (smallArr_map Vl init hsub hlen)
    (by rw [List.length_map]; exact ⟨smallOps_map Vl _ hlen ops hv hA, queryIn_map _ hq⟩)
  rw [h]
  have e : (init.map (rk Vl)).map some = (init.map some).map (Option.map (rk Vl)) := by
    simp [List.map_map, Function.comp_def]
  rw [e, runOps_map (rk Vl) {x | x ∈ Vl} (rk_strictMonoOn Vl) ops _ hvals hA]

theorem repF_exec (D : RLStruct) {f : ℤ → ℤ} {V : Set ℤ} {s : D.State} {a : Arr}
    (h : RepF D f V s a) {ops : List Op} (hv : ValidOps a.length ops) (hq : QueryIn a.length ops)
    (hA : AssignIn V ops) :
    RepF D f V (D.exec s (ops.map (mapOp f))).1 (runOps a ops).1 := by
  refine ⟨valsIn_runOps ops a h.1 hA, fun ops' hv' hq' hA' => ?_⟩
  rw [runOps_length] at hv' hq'
  have h1 := h.2 (ops ++ ops') (validOps_append.2 ⟨hv, hv'⟩) (queryIn_append.2 ⟨hq, hq'⟩)
    (assignIn_append.2 ⟨hA, hA'⟩)
  rw [List.map_append, exec_append, runOps_append, h.2 ops hv hq hA] at h1
  exact List.append_cancel_left h1

theorem asmS_runFrom_outF (fam : GFam) (kb : ℕ) (D : RLStruct) (R C N : ℕ) (M : ℕ → ℕ → Bool)
    (hG : ∀ i, i < R → (fam.data R C M).tpos i < N)
    (hQ : ∀ j, j < C → (fam.data R C M).ql j ≤ (fam.data R C M).qr j ∧ (fam.data R C M).qr j < N)
    (hV : ∀ i, i < R → ∀ b, (fam.data R C M).tval i b ∈ {x | x ∈ famVals fam R C M}) :
    ∀ (ps : List Pair) (s : D.State) (a : Arr) (vOld : ℕ → Bool),
      RepF D (rk (famVals fam R C M)) {x | x ∈ famVals fam R C M} s a → a.length = N →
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
    have hq : QueryIn a.length (roundOps C R (fam.data R C M) vOld u v) :=
      queryIn_roundOps C R a.length _ (fun j hj => hlen ▸ hQ j hj) vOld u v
    have hA := assignIn_roundOps C R (fam.data R C M) hV vOld u v
    simp only [OuMvAlg.runFrom, roundAnswers, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [asmS]; rw [hrep.2 _ hv hq hA]
    · exact ih _ _ v (repF_exec D hrep hv hq hA) (by rw [runOps_length, hlen])

/-- **Correctness** of `asmS` from `CorrectF`. -/
theorem asmS_correctF (fam : GFam) (kb : ℕ) (D : RLStruct) (hD : D.CorrectF) (R C n3 : ℕ)
    (M : ℕ → ℕ → Bool) (G : Gadget C R M) (hdata : G.toGadgetData = fam.data R C M)
    (hinit : (fam.init R C M).map some = G.arr (fun _ => false))
    (hne : fam.init R C M ≠ [])
    (hQ : ∀ j, j < C → (fam.data R C M).ql j ≤ (fam.data R C M).qr j ∧
      (fam.data R C M).qr j < (fam.init R C M).length)
    (hlen : (famVals fam R C M).length ≤ 2 * (fam.init R C M).length) (ps : List Pair) :
    ((asmS fam kb D).run C R n3 M ps).1 = ps.map (fun p => uMv C R M p.1 p.2) := by
  have hG : ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length := by
    intro i hi
    have := G.tpos_lt (fun _ => false) i hi
    rw [← hinit, List.length_map, hdata] at this
    exact this
  have hsub : ∀ x ∈ fam.init R C M, x ∈ famVals fam R C M := fun x hx => List.mem_append_left _ hx
  have h := asmS_runFrom_outF fam kb D R C _ M hG hQ (tval_mem_famVals fam R C M G hdata hinit) ps
    _ _ (fun _ => false) (repF_build D hD _ _ hne hsub hlen) (List.length_map _)
  change ((asmS fam kb D).runFrom ((D.build ((fam.init R C M).map (rk (famVals fam R C M)))).1,
    R, C, M, fun _ => false) ps).1 = _
  rw [h, hinit, ← hdata, ← oumvRun_eq_decode]
  exact oumv_correct G _ ps

/-- **Amortised cost** of `asmS` from `AmortBoundF`. -/
theorem asmS_run_cost_leF (fam : GFam) (kb : ℕ) (D : RLStruct) (U Q : ℕ → ℝ)
    (hT : D.AmortBoundF U Q) (R C n3 : ℕ) (M : ℕ → ℕ → Bool)
    (hG : ∀ i, i < R → (fam.data R C M).tpos i < (fam.init R C M).length)
    (hQ : ∀ j, j < C → (fam.data R C M).ql j ≤ (fam.data R C M).qr j ∧
      (fam.data R C M).qr j < (fam.init R C M).length)
    (hV : ∀ i, i < R → ∀ b, (fam.data R C M).tval i b ∈ {x | x ∈ famVals fam R C M})
    (hlen : (famVals fam R C M).length ≤ 2 * (fam.init R C M).length)
    (hU : 0 ≤ U (fam.init R C M).length) (hQ0 : 0 ≤ Q (fam.init R C M).length)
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
  have hq := queryIn_oumvOps C R _ (fam.data R C M) hQ (fun _ => false) ps
  have hA := assignIn_oumvOps C R (fam.data R C M) hV (fun _ => false) ps
  have h1 := hT _ _ (by simpa using hne) (smallArr_map _ _ hsub hlen)
    (by rw [List.length_map]; exact ⟨smallOps_map _ _ hlen _ hv hA, queryIn_map _ hq⟩)
  rw [List.length_map, numAssign_map, numQuery_map] at h1
  have hA' : (numAssign (oumvOps C R (fam.data R C M) (fun _ => false) ps) : ℝ) ≤ n3 * R := by
    exact_mod_cast hn3 ▸ numAssign_oumvOps_le C R _ _ ps
  have hQ' : (numQuery (oumvOps C R (fam.data R C M) (fun _ => false) ps) : ℝ) ≤ n3 * C := by
    exact_mod_cast hn3 ▸ numQuery_oumvOps_le C R _ _ ps
  have e : ((ps.length * (kb * (R + C + 1)) : ℕ) : ℝ) = n3 * (kb * (R + C + 1)) := by
    rw [← hn3]; push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hA' hU, mul_le_mul_of_nonneg_right hQ' hQ0]

end RangeLIS.Lower.Final
