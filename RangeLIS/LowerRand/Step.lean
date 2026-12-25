import RangeLIS.LowerRand.Cut

/-!
# One ideal step of the amplified algorithm has few bad coins

Proof file (no trusted definitions). For a block (gadget `G` for `C × R` matrix `Mb`), a fixed
run `seg` and a fixed next pair `(u, v)`: the coins `ω : Fin (2m) → Coin h` for which `asmR`
answers `(u, v)` wrongly after `seg` are at most `numQuery · (35/36)^m · |Ω|`, provided each
single copy is *good* for each query (build within budget, whole transcript within budget,
answer correct) except on at most `5/12` of the coins (`asmR_bad`). The transcript `O` is fixed
in advance: it is `oumvOps` of `seg ++ [(u, v)]`, which does not depend on any answer.
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

/-- The vector after a run. -/
def lastV : (ℕ → Bool) → List Pair → (ℕ → Bool)
  | v, [] => v
  | _, p :: ps => lastV p.2 ps

theorem oumvOps_snoc (C R : ℕ) (G : GadgetData) : ∀ (v₀ : ℕ → Bool) (seg : List Pair)
    (u v : ℕ → Bool), oumvOps C R G v₀ (seg ++ [(u, v)]) =
      oumvOps C R G v₀ seg ++ roundOps C R G (lastV v₀ seg) u v
  | v₀, [], u, v => by simp [oumvOps, lastV]
  | v₀, (u', v') :: seg, u, v => by
    simp only [List.cons_append, oumvOps, lastV, List.append_assoc]
    rw [oumvOps_snoc C R G v' seg u v]

theorem runOps_answers_length : ∀ (a : Arr) (ops : List Op), (runOps a ops).2.length = numQuery ops
  | a, [] => rfl
  | a, Op.assign p y :: ops => by
    simp only [runOps]; rw [runOps_answers_length, numQuery_cons_assign]
  | a, Op.query l r :: ops => by
    simp only [runOps, List.length_cons]; rw [runOps_answers_length, numQuery_cons_query]

/-- The spec array after a run of the reduction is the gadget array of the last vector. -/
theorem runOps_oumv_arr {C R : ℕ} {M : ℕ → ℕ → Bool} (G : Gadget C R M) :
    ∀ (v₀ : ℕ → Bool) (seg : List Pair),
      (runOps (G.arr v₀) (oumvOps C R G.toGadgetData v₀ seg)).1 = G.arr (lastV v₀ seg)
  | v₀, [] => rfl
  | v₀, (u, v) :: seg => by
    simp only [oumvOps, runOps_append, lastV]
    rw [(round_correct G v₀ u v).1, runOps_oumv_arr G v seg]

theorem cutExec_nil (D : RRLStruct) (B : ℕ) (c : Option D.State) (sp : ℕ) :
    (cutExec D B c sp []).1 = (c, sp) := by cases c <;> rfl

section Step

variable (fam : GFam) (kb : ℕ) (D : RRLStruct) (h k : ℕ) (Bpre : ℕ → ℕ)
  (Brun : ℕ → ℕ → ℕ → ℕ)

/-- `asmR` after a run: every copy has run the flat transcript. -/
theorem asmR_runSt (ω : Fin k → D.Coin h) : ∀ (seg : List Pair) (st : RSt D k),
    (asmR fam kb D h k ω Bpre Brun).runSt st seg =
      ⟨fun i => (cutExec D st.bud (st.cps i).1 (st.cps i).2
        (oumvOps st.C st.R (fam.data st.R st.C st.M) st.vOld seg)).1,
        st.bud, st.R, st.C, st.M, lastV st.vOld seg⟩
  | [], st => by
    simp only [oumvOps, cutExec_nil, lastV]
    rfl
  | (u, v) :: seg, st => by
    simp only [OuMvAlg.runSt]
    erw [asmR_runSt ω seg]
    simp only [oumvOps, lastV]
    congr 1
    funext i
    rw [cutExec_append]
    rfl

/-- **Few bad coins per ideal step.** -/
theorem asmR_bad (m R C n3 : ℕ) (Mb : ℕ → ℕ → Bool) (G : Gadget C R Mb)
    (hdata : G.toGadgetData = fam.data R C Mb)
    (hinit : (fam.init R C Mb).map some = G.arr (fun _ => false))
    (seg : List Pair) (u v : ℕ → Bool)
    (hgood : ∀ j, j < numQuery (roundOps C R (fam.data R C Mb) (lastV (fun _ => false) seg) u v) →
      ((univ.filter (fun x : D.Coin h => ¬ (
        (D.build h x (fam.init R C Mb)).2 ≤ Bpre (fam.init R C Mb).length ∧
        ((D.inst h x).exec (D.build h x (fam.init R C Mb)).1
          (oumvOps C R (fam.data R C Mb) (fun _ => false) (seg ++ [(u, v)]))).2.2 ≤
            Brun (fam.init R C Mb).length R C ∧
        ((D.inst h x).exec (D.build h x (fam.init R C Mb)).1
          (oumvOps C R (fam.data R C Mb) (fun _ => false) (seg ++ [(u, v)]))).2.1[
            numQuery (oumvOps C R (fam.data R C Mb) (fun _ => false) seg) + j]? =
          (runOps ((fam.init R C Mb).map some)
            (oumvOps C R (fam.data R C Mb) (fun _ => false) (seg ++ [(u, v)]))).2[
              numQuery (oumvOps C R (fam.data R C Mb) (fun _ => false) seg) + j]?))).card : ℝ) ≤
        5 / 12 * Fintype.card (D.Coin h)) :
    ((badSet (fun ω : Fin (2 * m) → D.Coin h => asmR fam kb D h (2 * m) ω Bpre Brun)
        C R n3 Mb seg u v).card : ℝ) ≤
      numQuery (roundOps C R (fam.data R C Mb) (lastV (fun _ => false) seg) u v) *
        ((35 / 36) ^ m * (Fintype.card (D.Coin h) : ℝ) ^ (2 * m)) := by
  classical
  set arr := fam.init R C Mb with harr
  set G0 := fam.data R C Mb with hG0
  set N := arr.length
  set B := Brun N R C
  set segO := oumvOps C R G0 (fun _ => false) seg
  set vl := lastV (fun _ => false) seg
  set opsR := roundOps C R G0 vl u v
  set nq := numQuery opsR
  set nq0 := numQuery segO
  set O := oumvOps C R G0 (fun _ => false) (seg ++ [(u, v)]) with hO
  have hOs : O = segO ++ opsR := oumvOps_snoc C R G0 _ seg u v
  -- the specification
  set specR := (runOps (G.arr vl) opsR).2 with hspecR
  have key : (runOps (G.arr fun _ => false) segO).1 = G.arr vl := by
    have := runOps_oumv_arr G (fun _ => false) seg
    show (runOps (G.arr _) (oumvOps C R G0 _ seg)).1 = _
    rw [← hdata]; exact this
  have hspec : (runOps (arr.map some) O).2 = (runOps (arr.map some) segO).2 ++ specR := by
    rw [hOs, runOps_append, hinit, key]
  have hspec0 : (runOps (arr.map some) segO).2.length = nq0 := runOps_answers_length _ _
  have hspecRl : specR.length = nq := runOps_answers_length _ _
  have hdec : decode C G0 u specR = uMv C R Mb u v := by
    have := (round_correct G vl u v).2
    show decode C G0 u (runOps (G.arr vl) (roundOps C R G0 vl u v)).2 = _
    rw [← hdata]; exact this
  -- the good predicate
  set Good : ℕ → D.Coin h → Prop := fun j x =>
    (D.build h x arr).2 ≤ Bpre N ∧
      ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ B ∧
      ((D.inst h x).exec (D.build h x arr).1 O).2.1[nq0 + j]? = (runOps (arr.map some) O).2[nq0 + j]?
    with hGood
  -- the copies after `seg`
  set c0 : D.Coin h → Option D.State × ℕ := fun x =>
    (if (D.build h x arr).2 ≤ Bpre N then some (D.build h x arr).1 else none, 0) with hc0
  set cs : D.Coin h → Option D.State × ℕ := fun x => (cutExec D B (c0 x).1 (c0 x).2 segO).1
  set ent : ℕ → D.Coin h → Option ℕ := fun j x => (cutExec D B (cs x).1 (cs x).2 opsR).2.1.getD j none
  -- a good copy returns the specification's answer
  have hcopy : ∀ j x, j < nq → Good j x → ent j x = specR[j]? := by
    intro j x hj hg
    obtain ⟨hb, hc, ha⟩ := hg
    have hc0x : c0 x = (some (D.build h x arr).1, 0) := by simp only [hc0, hb, ite_true]
    have hlive := cutExec_live D B h x O (D.build h x arr).1 0 (by
      change 0 + ((D.inst h x).exec (D.build h x arr).1 O).2.2 ≤ B; omega)
    have happ := cutExec_append D B segO opsR (some (D.build h x arr).1) 0
    rw [← hOs, hlive] at happ
    have hans := congrArg (fun t => t.2.1) happ
    simp only at hans
    have hl1 := cutExec_length D B segO (some (D.build h x arr).1) 0
    simp only [ent, cs, hc0x]
    rw [List.getD_eq_getElem?_getD]
    have e1 : (cutExec D B (cutExec D B (some (D.build h x arr).1) 0 segO).1.1
        (cutExec D B (some (D.build h x arr).1) 0 segO).1.2 opsR).2.1[j]? =
        (((D.inst h x).exec (D.build h x arr).1 O).2.1.map some)[nq0 + j]? := by
      rw [hans, List.getElem?_append_right (by omega)]
      congr 1; omega
    rw [e1, List.getElem?_map, ha, hspec, List.getElem?_append_right (by omega)]
    rw [show nq0 + j - (runOps (arr.map some) segO).2.length = j by omega]
    cases specR[j]? <;> rfl
  -- majority is right when more than half of the copies are good
  have hmaj : ∀ (ω : Fin (2 * m) → D.Coin h) j, j < nq →
      m < (univ.filter (fun i => Good j (ω i))).card →
      majority ((List.finRange (2 * m)).map (fun i => ent j (ω i))) = specR.getD j 0 := by
    intro ω j hj hm
    have hsj : specR[j]? = some (specR.getD j 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    apply majority_eq
    rw [List.length_map, List.length_finRange, count_map_finRange]
    have : univ.filter (fun i => Good j (ω i)) ⊆
        univ.filter (fun i => ent j (ω i) = some (specR.getD j 0)) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, (hcopy j (ω i) hj hi.2).trans hsj⟩
    have := card_le_card this
    omega
  -- the bad coins are covered by the amplification events
  have hsub : badSet (fun ω : Fin (2 * m) → D.Coin h => asmR fam kb D h (2 * m) ω Bpre Brun)
      C R n3 Mb seg u v ⊆ (range nq).biUnion (fun j =>
        univ.filter (fun ω : Fin (2 * m) → D.Coin h =>
          m ≤ (univ.filter (fun i => ¬ Good j (ω i))).card)) := by
    intro ω hω
    by_contra hno
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, not_exists, not_and,
      not_le] at hno
    apply (mem_filter.1 hω).2
    unfold ansAfter
    beta_reduce
    erw [asmR_runSt]
    change decode C G0 u ((List.range nq).map (fun j => majority ((List.finRange (2 * m)).map
      (fun i => ent j (ω i))))) = _
    rw [← hdec]
    congr 1
    apply List.ext_getElem (by simp [hspecRl])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hj : j < nq := by simpa using h1
    rw [hmaj ω j hj (by
      have hc := Finset.card_filter_add_card_filter_not (s := univ) (fun i => Good j (ω i))
      rw [card_univ, Fintype.card_fin] at hc
      have := hno j hj
      omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  -- count
  have hcard := card_le_card hsub
  have hb := card_biUnion_le (s := range nq) (t := fun j =>
    univ.filter (fun ω : Fin (2 * m) → D.Coin h => m ≤ (univ.filter (fun i => ¬ Good j (ω i))).card))
  have hsum : ∀ j ∈ range nq, ((univ.filter (fun ω : Fin (2 * m) → D.Coin h =>
      m ≤ (univ.filter (fun i => ¬ Good j (ω i))).card)).card : ℝ) ≤
        (35 / 36) ^ m * (Fintype.card (D.Coin h) : ℝ) ^ (2 * m) := by
    intro j hj
    exact amplify (fun x => ¬ Good j x) m (hgood j (mem_range.1 hj))
  have := sum_le_sum hsum
  rw [sum_const, card_range, nsmul_eq_mul] at this
  calc _ ≤ ((∑ j ∈ range nq, (univ.filter (fun ω : Fin (2 * m) → D.Coin h =>
        m ≤ (univ.filter (fun i => ¬ Good j (ω i))).card)).card : ℕ) : ℝ) := by
          exact_mod_cast hcard.trans hb
    _ ≤ _ := by push_cast; exact this

end Step

end RangeLIS.Lower.Rand
