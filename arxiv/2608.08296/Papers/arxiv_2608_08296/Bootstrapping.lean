module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.BootstrappingBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Work Bootstrapping Theorem (`Theorem~\ref{thm:extendable-linear}`)

This module defines `extendablePartStepProg` and `extendableLinearProg`, and proves
**Theorem~\ref{thm:extendable-linear}** (`main.tex` L428–471): any `ExtendableGraphProblem` `prob`
on a `mode`-PRAM is solved deterministically by `extendableLinearProg prob` in `O(n + m + 1)` work
and `O((log (n + 2)) ^ (4 * a + max dA dB + 3))` depth under standard Lean axioms.

## Main definitions

- `extendablePartStepProg`: single part-processing iteration inside `extendableLinearProg`.
- `extendableLinearProg`: full linear-work bootstrapping PRAM algorithm.

## Main results

- `extendable_linear` (`Theorem~\ref{thm:extendable-linear}`, `main.tex` L428–471).
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Bootstrapping PRAM program (`Theorem~\ref{thm:extendable-linear}`) -/

/-- Single part-processing iteration (`p = env 7`) inside `extendableLinearProg`. -/
def extendablePartStepProg {mode : PRAMMode} (prob : ExtendableGraphProblem mode) : PRAMProg :=
  .seq (.call [.reg 0, .load 16 (.reg 7), .load 16 (.add (.reg 7) (.const 1))]
    [10, 11, 12, 17, 20] [] [] prob.resolveIsoProg) <|
  .seq (.setReg 8 (.load 14 (.reg 7))) <|
  .seq (.setReg 9 (.load 14 (.add (.reg 7) (.const 1)))) <|
  .seq (.setReg 10 (.sub (.reg 9) (.reg 8))) <|
  .ifNz (.reg 10)
    (.seq (.call [.reg 0, .reg 8, .reg 9] [10, 11, 12, 13, 15, 20]
      [11, 12] [21, 22, 23, 24, 25] prob.extendActProg) <|
     .seq (.call [.reg 11, .reg 12, .reg 0] [21, 22, 24, 25] [] [26] prob.subroutineProg) <|
     .parWrite 13 (.reg 11) (.const 1) 20 (.load 23 (.reg 13)) (.load 26 (.reg 13)))
    .skip

/-- Full deterministic linear-work PRAM algorithm for **Theorem~\ref{thm:extendable-linear}**
(`main.tex` L428–471).
Inputs: `env 0 = n`, `arr 0 = adjOff`, `arr 1 = adjData` (CSR of `G`).
Output: `arr 0 = solArr` storing a valid solution of `prob` on all of `G`. -/
def extendableLinearProg {mode : PRAMMode} (prob : ExtendableGraphProblem mode) : PRAMProg :=
  .seq (powClogProg prob.a) <|
  .seq (.call [.reg 0, .reg 1] [0, 1] [2] [10, 11, 12, 13, 14, 15, 16, 17]
    aggregateSparsificationCallProg) <|
  .seq (.call [.reg 0] [] [] [20] prob.initSolProg) <|
  .seq (.forLoop 7 (.reg 2) (extendablePartStepProg prob)) <|
  .copyArrReg 0 20

/-! ### Factored single-part step lemma -/

private theorem eval_extendablePartStepProg {mode : PRAMMode} (prob : ExtendableGraphProblem mode)
    {w n P p : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {st0 : PRAMState}
    (osp : OrderedSparsePartition G w st0.mem (st0.arrEnv 10) (st0.arrEnv 11) (st0.arrEnv 12)
      (st0.arrEnv 13) (st0.arrEnv 14) (st0.arrEnv 15) (st0.arrEnv 16) (st0.arrEnv 17)
      P ((Nat.clog 2 (n + 2)) ^ prob.a))
    (hpP : p < P) (hPLt : P < 2 ^ w) (hw : 4 ≤ w)
    (hBndWS : prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he0 : st0.env 0 = n) (he2 : st0.env 2 = P) (he7 : st0.env 7 = p)
    (hNA : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17, 20],
      ¬ AllocUnder st0.scope st0.nextArr (st0.arrEnv r))
    (hNe : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], st0.arrEnv r ≠ st0.arrEnv 20)
    (hSolU : prob.SolValid G (Finset.univ.filter fun v : Fin n ↦ (osp.partOf v).1 < p)
      st0.mem (st0.arrEnv 20))
    (hSolLt : ∀ v < n, st0.mem (st0.arrEnv 20) v < 2 ^ w) :
    let lg := Nat.clog 2 (n + 2)
    let L := lg ^ prob.a
    let Vp := Finset.univ.filter fun v : Fin n ↦ osp.partOf v = ⟨p, hpP⟩
    ∃ st' W D R T,
      Eval mode w (extendablePartStepProg prob) st0 st' W D R T ∧
      st'.scope = st0.scope ∧ st0.nextArr ≤ st'.nextArr ∧
      st'.env 0 = n ∧ st'.env 2 = P ∧
      (∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17, 20], st'.arrEnv r = st0.arrEnv r) ∧
      (∀ aid j, ¬ AllocUnder st0.scope st0.nextArr aid → aid ≠ st0.arrEnv 20 →
        st'.mem aid j = st0.mem aid j) ∧
      prob.SolValid G (Finset.univ.filter fun v : Fin n ↦ (osp.partOf v).1 < p + 1)
        st'.mem (st0.arrEnv 20) ∧
      (∀ v < n, st'.mem (st0.arrEnv 20) v < 2 ^ w) ∧
      W ≤ (2 * prob.cA + 20) * (∑ v ∈ Vp, (1 + G.degree v) + 1) +
        (4 * prob.cB + 30) * (inducedEdgeCount G Vp * L) + 40 ∧
      D ≤ 2 * prob.cA * lg ^ prob.dA + prob.cB * lg ^ prob.dB + 2 * prob.cA + prob.cB + 30 := by
  intro lg L Vp
  set m := G.edgeFinset.card
  have hWS : 64 ≤ prob.wordScale := prob.wordScale_ge
  have hNLePow : n + 2 ≤ (n + 2) ^ prob.wordExp := by
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ prob.wordExp := Nat.pow_le_pow_right (by omega) prob.wordExp_pos
  have hBndLin : prob.wordScale * (n + 2 * m + 2) < 2 ^ w := by
    have := Nat.mul_le_mul_left prob.wordScale (show n + 2 * m + 2 ≤
      (n + 2) ^ prob.wordExp + 2 * m + 2 by omega)
    omega
  have hNLe : 64 * (n + 2 * m + 2) < 2 ^ w := by
    have := Nat.mul_le_mul_right (n + 2 * m + 2) hWS; omega
  have hLgPos : 1 ≤ lg := one_le_clog_add_two n
  have hLPos : 1 ≤ L := Nat.one_le_pow prob.a lg hLgPos
  let pFin : Fin P := ⟨p, hpP⟩
  let Up := Finset.univ.filter fun v : Fin n ↦ (osp.partOf v).1 < p
  let Up1 := Finset.univ.filter fun v : Fin n ↦ (osp.partOf v).1 < p + 1
  let W_iso := Finset.univ.filter fun u : Fin n ↦
    osp.partOf u = pFin ∧ st0.mem (st0.arrEnv 12) u.1 = st0.mem (st0.arrEnv 13) u.1
  let W_act := Finset.univ.filter fun u : Fin n ↦
    osp.partOf u = pFin ∧ st0.mem (st0.arrEnv 12) u.1 < st0.mem (st0.arrEnv 13) u.1
  have hIsoSub : W_iso ⊆ Vp := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hActSub : W_act ⊆ Vp := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hUUnion : (Up ∪ W_iso) ∪ W_act = Up1 := by
    ext v
    simp only [Up, Up1, W_iso, W_act, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, pFin, Fin.ext_iff]
    have hdb := osp.del_bounds v
    constructor
    · rintro ((h1 | ⟨h2, _⟩) | ⟨h2, _⟩) <;> omega
    · intro hLt
      by_cases hPrev : (osp.partOf v).1 < p
      · exact Or.inl (Or.inl hPrev)
      · have hEq : (osp.partOf v).1 = p := by omega
        by_cases hLR : st0.mem (st0.arrEnv 12) v.1 < st0.mem (st0.arrEnv 13) v.1
        · exact Or.inr ⟨hEq, hLR⟩
        · exact Or.inl (Or.inr ⟨hEq, by omega⟩)
  have hIsoCut := osp.iso_cutAccess pFin
  have hActCut := osp.act_cutAccess pFin
  have hIsoLoLe : st0.mem (st0.arrEnv 16) p ≤ n := le_trans hIsoCut.slice_le.1 hIsoCut.slice_le.2
  have hIsoHiLe : st0.mem (st0.arrEnv 16) (p + 1) ≤ n := hIsoCut.slice_le.2
  have hActLoLe : st0.mem (st0.arrEnv 14) p ≤ n := le_trans hActCut.slice_le.1 hActCut.slice_le.2
  have hActHiLe : st0.mem (st0.arrEnv 14) (p + 1) ≤ n := hActCut.slice_le.2
  -- Step 1: `call prob.resolveIsoProg`
  let scA : PRAMState :=
    { mem := st0.mem
      env := fun i ↦
        ([WExpr.reg 0, .load 16 (.reg 7), .load 16 (.add (.reg 7) (.const 1))].map
          (WExpr.eval w st0.mem st0.arrEnv st0.env)).getD i 0
      arrEnv := fun i ↦ st0.arrEnv ([10, 11, 12, 17, 20].getD i 0)
      scope := st0.nextArr :: st0.scope
      nextArr := 0 }
  have hscA_e : scA.env 0 = n ∧ scA.env 1 = st0.mem (st0.arrEnv 16) p ∧
      scA.env 2 = st0.mem (st0.arrEnv 16) (p + 1) := by
    refine ⟨by simp [scA, he0],
      by simp [scA, he7],
      by simp [scA, he7]⟩
  have hscA_a : scA.arrEnv 0 = st0.arrEnv 10 ∧ scA.arrEnv 1 = st0.arrEnv 11 ∧
      scA.arrEnv 2 = st0.arrEnv 12 ∧ scA.arrEnv 3 = st0.arrEnv 17 ∧
      scA.arrEnv 4 = st0.arrEnv 20 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases prob.resolveIso_spec (w := w) (n := n) (lo := st0.mem (st0.arrEnv 16) p)
      (hi := st0.mem (st0.arrEnv 16) (p + 1)) G Up W_iso (rightDel := st0.arrEnv 13)
      (s := scA) hw hBndLin hscA_e.1 hscA_e.2.1 hscA_e.2.2
      (fun r hr hA ↦ by
        have hLift := AllocUnder.of_child hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact hNA 10 (by decide) hLift
        · exact hNA 11 (by decide) hLift
        · exact hNA 12 (by decide) hLift
        · exact hNA 17 (by decide) hLift
        · exact hNA 20 (by decide) hLift)
      (fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hNe 10 (by decide)
        · exact hNe 11 (by decide)
        · exact hNe 12 (by decide)
        · exact hNe 17 (by decide))
      hIsoCut (fun v hv ↦ (Finset.mem_filter.mp hv).2.2) hSolU hSolLt with
    ⟨sbA, WA, DA, RA, TA, hEbA, _, _, hsbAPres, hSolUI, hSolLtA, hWA, hDA⟩
  have hCallA := Eval.call (mode := mode) (w := w)
    (argExprs := [.reg 0, .load 16 (.reg 7), .load 16 (.add (.reg 7) (.const 1))])
    (arrArgs := [10, 11, 12, 17, 20]) (retRegs := []) (retArrs := [])
    (body := prob.resolveIsoProg) (s := st0)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact WExpr.fits_reg (by rw [he0]; omega)
      · exact WExpr.fits_load (WExpr.fits_reg (by rw [he7]; omega))
          (by simp only [WExpr.eval_reg, he7]; omega)
      · exact WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by rw [he7]; omega))
            (WExpr.fits_const (c := 1) (by omega)) (by simp [he7]; omega))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              he7]; omega)) hEbA
  set st1 : PRAMState :=
    { st0 with
      mem := sbA.mem
      env := writeRegs st0.env [] ((List.range 0).map sbA.env)
      arrEnv := writeRegs st0.arrEnv [] ((List.range 0).map sbA.arrEnv)
      nextArr := st0.nextArr + 1 }
  have hst1Env : st1.env = st0.env := rfl
  have hst1Arr : st1.arrEnv = st0.arrEnv := rfl
  have hst1Pres : ∀ aid j, ¬ AllocUnder st0.scope st0.nextArr aid → aid ≠ st0.arrEnv 20 →
      st1.mem aid j = st0.mem aid j := fun aid j hNAid hNeId ↦
    hsbAPres aid j (fun hA ↦ hNAid (AllocUnder.of_child hA)) hNeId
  have hst1M : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], ∀ j,
      st1.mem (st0.arrEnv r) j = st0.mem (st0.arrEnv r) j := fun r hr j ↦
    hst1Pres _ j (hNA r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) (hNe r hr)
  -- Step 2: load `actLo`, `actHi`, `actLen`
  let actLo := st0.mem (st0.arrEnv 14) p
  let actHi := st0.mem (st0.arrEnv 14) (p + 1)
  have hst1M14p : st1.mem (st1.arrEnv 14) p = actLo := hst1M 14 (by decide) p
  have hst1M14p1 : st1.mem (st1.arrEnv 14) (p + 1) = actHi := hst1M 14 (by decide) (p + 1)
  let st2 := st1.setReg 8 actLo
  have hE_lo : Eval mode w (.setReg 8 (.load 14 (.reg 7))) st1 st2 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst1Env, he7]; omega))
        (by simp only [WExpr.eval_reg, hst1Env, he7, hst1M14p]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, hst1Env, he7, hst1M14p]) (by funext q; rfl)
  let st3 := st2.setReg 9 actHi
  have hst2E7 : st2.env 7 = p := by simp [st2, hst1Env, he7]
  have hE_hi : Eval mode w (.setReg 9 (.load 14 (.add (.reg 7) (.const 1)))) st2 st3 4 4 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load
        (WExpr.fits_add (WExpr.fits_reg (by rw [hst2E7]; omega))
          (WExpr.fits_const (c := 1) (by omega)) (by simp [hst2E7]; omega))
        (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hst2E7]
          change st1.mem (st1.arrEnv 14) (p + 1) < 2 ^ w
          rw [hst1M14p1]; omega))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_add, hst2E7]; exact hst1M14p1)
      (by funext q; rfl)
  let st4 := st3.setReg 10 (actHi - actLo)
  have hE_len : Eval mode w (.setReg 10 (.sub (.reg 9) (.reg 8))) st3 st4 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by simp [st3]; omega))
        (WExpr.fits_reg (by simp [st3, st2]; omega)))
      (by simp [st3, st2])
      (by funext q; rfl)
  have hst4E0 : st4.env 0 = n := by simp [st4, st3, st2, hst1Env, he0]
  have hst4E2 : st4.env 2 = P := by simp [st4, st3, st2, hst1Env, he2]
  have hst4E8 : st4.env 8 = actLo := by simp [st4, st3, st2]
  have hst4E9 : st4.env 9 = actHi := by simp [st4, st3]
  have hst4E10 : st4.env 10 = actHi - actLo := by simp [st4]
  have hst4Arr : st4.arrEnv = st0.arrEnv := rfl
  have hDegIsoLe : ∑ v ∈ W_iso, (1 + G.degree v) ≤ ∑ v ∈ Vp, (1 + G.degree v) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIsoSub fun _ _ _ ↦ Nat.zero_le _
  have hDegActLe : ∑ v ∈ W_act, (1 + G.degree v) ≤ ∑ v ∈ Vp, (1 + G.degree v) :=
    Finset.sum_le_sum_of_subset_of_nonneg hActSub fun _ _ _ ↦ Nat.zero_le _
  -- Step 3: branch on `actHi - actLo ≠ 0`
  by_cases hActEmpty : actHi - actLo = 0
  · have hActCard0 : W_act.card = 0 := by
      have hCard := osp.act_slice_card pFin
      change actHi - actLo = W_act.card at hCard; omega
    have hWActEmp : W_act = ∅ := Finset.card_eq_zero.mp hActCard0
    have hSolNext : prob.SolValid G Up1 st4.mem (st0.arrEnv 20) := by
      rw [← hUUnion, hWActEmp, Finset.union_empty]; exact hSolUI
    refine ⟨st4, _, _, _, _,
      Eval.seq hCallA (Eval.seq hE_lo (Eval.seq hE_hi (Eval.seq hE_len
        (Eval.ifNz_false (WExpr.fits_reg (by rw [hst4E10, hActEmpty]; omega))
          (by simpa [hst4E10] using hActEmpty) (.skip st4))))),
      rfl, by change st0.nextArr ≤ st0.nextArr + 1; omega,
      hst4E0, hst4E2, fun r _ ↦ rfl, hst1Pres, hSolNext, hSolLtA, ?_, ?_⟩
    · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      have h1 : prob.cA * (∑ v ∈ W_iso, (1 + G.degree v) + 1) ≤
          prob.cA * (∑ v ∈ Vp, (1 + G.degree v) + 1) :=
        Nat.mul_le_mul_left prob.cA (by omega)
      have h2 : prob.cA * (∑ v ∈ Vp, (1 + G.degree v) + 1) ≤
          (2 * prob.cA + 20) * (∑ v ∈ Vp, (1 + G.degree v) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.foldr_cons, List.foldr_nil]
      change DA ≤ prob.cA * lg ^ prob.dA + prob.cA + 1 at hDA
      have h2 : prob.cA * lg ^ prob.dA ≤ 2 * prob.cA * lg ^ prob.dA :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · have hCardActEq : W_act.card = actHi - actLo := (osp.act_slice_card pFin).symm
    have hCardActLe : W_act.card ≤ 2 * inducedEdgeCount G Vp := osp.card_act_le_two_mul_edges pFin
    have hEdgePos : 1 ≤ inducedEdgeCount G Vp := by omega
    have hActCut1 : OrderedCutAccess G w (Up ∪ W_iso) W_act st1.mem (st0.arrEnv 10)
        (st0.arrEnv 11) (st0.arrEnv 12) (st0.arrEnv 13) (st0.arrEnv 15) actLo actHi := by
      have hm10 := hst1M 10 (by decide); have hm11 := hst1M 11 (by decide)
      have hm12 := hst1M 12 (by decide); have hm13 := hst1M 13 (by decide)
      have hm15 := hst1M 15 (by decide)
      exact ⟨hActCut.disj,
        ⟨by rw [hm10]; exact hActCut.csr.off_zero,
         fun v ↦ by rw [hm10, hm10]; exact hActCut.csr.off_succ v,
         by rw [hm10]; exact hActCut.csr.total_lt, hActCut.csr.n_lt,
         fun v j a b ↦ by rw [hm10] at a b; rw [hm11]; exact hActCut.csr.adj_mem v j a b,
         fun v j₁ j₂ a b c d e ↦ by
           rw [hm10] at a b c d; rw [hm11, hm11] at e
           exact hActCut.csr.adj_nodup v j₁ j₂ a b c d e⟩,
        fun v ↦ by rw [hm10, hm10, hm12, hm13]; exact hActCut.del_bounds v,
        hActCut.slice_le,
        fun i a b ↦ by rw [hm15]; exact hActCut.list_lt i a b,
        fun i₁ i₂ a b c d e ↦ by
          rw [hm15, hm15] at e; exact hActCut.list_nodup i₁ i₂ a b c d e,
        fun v ↦ by simp only [hm15]; exact hActCut.list_mem v,
        fun v hv j a b ↦ by
          rw [hm10] at a b; simp only [hm12, hm11]; exact hActCut.cut_mem v hv j a b,
        fun v hv j a b ↦ by
          rw [hm10] at a b; simp only [hm12, hm13, hm11]; exact hActCut.internal_mem v hv j a b⟩
    -- Call `prob.extendActProg`
    let scE : PRAMState :=
      { mem := st4.mem
        env := fun i ↦
          ([WExpr.reg 0, .reg 8, .reg 9].map
            (WExpr.eval w st4.mem st4.arrEnv st4.env)).getD i 0
        arrEnv := fun i ↦ st4.arrEnv ([10, 11, 12, 13, 15, 20].getD i 0)
        scope := st4.nextArr :: st4.scope
        nextArr := 0 }
    have hscE_e : scE.env 0 = n ∧ scE.env 1 = actLo ∧ scE.env 2 = actHi :=
      ⟨by simp [scE, hst4E0], by simp [scE, hst4E8],
       by simp [scE, hst4E9]⟩
    have hscE_a : scE.arrEnv 0 = st0.arrEnv 10 ∧ scE.arrEnv 1 = st0.arrEnv 11 ∧
        scE.arrEnv 2 = st0.arrEnv 12 ∧ scE.arrEnv 3 = st0.arrEnv 13 ∧
        scE.arrEnv 4 = st0.arrEnv 15 ∧ scE.arrEnv 5 = st0.arrEnv 20 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases prob.extendAct_spec (w := w) (n := n) (lo := actLo) (hi := actHi) G
        (Up ∪ W_iso) W_act (s := scE) hw hBndLin hscE_e.1 hscE_e.2.1 hscE_e.2.2
        (fun r hr hA ↦ by
          have hLift : AllocUnder st0.scope st0.nextArr (scE.arrEnv r) :=
            AllocUnder.mono (by change st0.nextArr ≤ st0.nextArr + 1; omega)
              (AllocUnder.of_child hA)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hNA 10 (by decide) hLift
          · exact hNA 11 (by decide) hLift
          · exact hNA 12 (by decide) hLift
          · exact hNA 13 (by decide) hLift
          · exact hNA 15 (by decide) hLift
          · exact hNA 20 (by decide) hLift)
        hActCut1 hSolUI hSolLtA with
      ⟨sbE, WE, DE, RE, TE, n', H, instH, hEbE, _, _, hsbE_e0, hsbE_e1, hn'Le, hm'Le,
        hsbEAu, hsbEPres, hInstH, hOrigLt, hOrigInj, hCombine, hWE, hDE⟩
    have hCallE := Eval.call (mode := mode) (w := w)
      (argExprs := [.reg 0, .reg 8, .reg 9]) (arrArgs := [10, 11, 12, 13, 15, 20])
      (retRegs := [11, 12]) (retArrs := [21, 22, 23, 24, 25])
      (body := prob.extendActProg) (s := st4)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact WExpr.fits_reg (by rw [hst4E0]; omega)
        · exact WExpr.fits_reg (by rw [hst4E8]; omega)
        · exact WExpr.fits_reg (by rw [hst4E9]; omega)) hEbE
    set st5 : PRAMState :=
      { st4 with
        mem := sbE.mem
        env := writeRegs st4.env [11, 12] ((List.range 2).map sbE.env)
        arrEnv := writeRegs st4.arrEnv [21, 22, 23, 24, 25] ((List.range 5).map sbE.arrEnv)
        nextArr := st4.nextArr + 1 }
    have hst5Pres : ∀ aid j, ¬ AllocUnder st4.scope st4.nextArr aid →
        st5.mem aid j = st1.mem aid j := fun aid j hNAid ↦
      hsbEPres aid j fun hA ↦ hNAid (AllocUnder.of_child hA)
    have hst5E : st5.env 0 = n ∧ st5.env 2 = P ∧ st5.env 11 = n' ∧
        st5.env 12 = H.edgeFinset.card :=
      ⟨by simp [st5, List.range_succ, hst4E0],
       by simp [st5, List.range_succ, hst4E2],
       by simp [st5, List.range_succ, hsbE_e0],
       by simp [st5, List.range_succ, hsbE_e1]⟩
    have hst5A_ret : st5.arrEnv 21 = sbE.arrEnv 0 ∧ st5.arrEnv 22 = sbE.arrEnv 1 ∧
        st5.arrEnv 23 = sbE.arrEnv 2 ∧ st5.arrEnv 24 = sbE.arrEnv 3 ∧
        st5.arrEnv 25 = sbE.arrEnv 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [st5, List.range_succ]
    have hst5A : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17, 20], st5.arrEnv r = st0.arrEnv r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [st5, List.range_succ, hst4Arr]
    have hm'LeVp : H.edgeFinset.card ≤ inducedEdgeCount G Vp :=
      le_trans hm'Le (inducedEdgeCount_mono G hActSub)
    have hm'LeM : H.edgeFinset.card ≤ m :=
      le_trans hm'LeVp (by
        have := inducedEdgeCount_mono G (Finset.subset_univ Vp)
        rwa [inducedEdgeCount_univ G] at this)
    have hn'LeN : n' ≤ n := le_trans hn'Le (by omega)
    -- Call `prob.subroutineProg`
    let scB : PRAMState :=
      { mem := st5.mem
        env := fun i ↦
          ([WExpr.reg 11, .reg 12, .reg 0].map
            (WExpr.eval w st5.mem st5.arrEnv st5.env)).getD i 0
        arrEnv := fun i ↦ st5.arrEnv ([21, 22, 24, 25].getD i 0)
        scope := st5.nextArr :: st5.scope
        nextArr := 0 }
    have hscB_e : scB.env 0 = n' ∧ scB.env 1 = H.edgeFinset.card ∧ scB.env 2 = n :=
      ⟨by simp [scB, hst5E.2.2.1], by simp [scB, hst5E.2.2.2],
       by simp [scB, hst5E.1]⟩
    have hscB_a : scB.arrEnv 0 = sbE.arrEnv 0 ∧ scB.arrEnv 1 = sbE.arrEnv 1 ∧
        scB.arrEnv 2 = sbE.arrEnv 3 ∧ scB.arrEnv 3 = sbE.arrEnv 4 :=
      ⟨by simp [scB, hst5A_ret.1], by simp [scB, hst5A_ret.2.1],
       by simp [scB, hst5A_ret.2.2.2.1], by simp [scB, hst5A_ret.2.2.2.2]⟩
    have hNAB : ∀ r ∈ [0, 1, 2, 3, 4], ¬ AllocUnder scB.scope scB.nextArr (sbE.arrEnv r) :=
      fun r hr hA ↦ not_allocUnder_succ_of_child (hsbEAu r hr) (AllocUnder.of_child hA)
    rcases prob.subroutine_spec (w := w) (n' := n') (n := n) H (s := scB) hw hn'LeN
        (by
          have h1 : prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * H.edgeFinset.card + 2) ≤
              prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * m + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          omega) hscB_e.1 hscB_e.2.1 hscB_e.2.2
        (fun r hr hA ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [hscB_a.1] at hA; exact hNAB 0 (by decide) hA
          · rw [hscB_a.2.1] at hA; exact hNAB 1 (by decide) hA
          · rw [hscB_a.2.2.1] at hA; exact hNAB 3 (by decide) hA
          · rw [hscB_a.2.2.2] at hA; exact hNAB 4 (by decide) hA)
        (by rw [hscB_a.1, hscB_a.2.1, hscB_a.2.2.1, hscB_a.2.2.2]; exact hInstH) with
      ⟨sbB, WB, DB, RB, TB, hEbB, _, _, hsbBA0, hsbBPres, hSubSol, hSubLt, hWB, hDB⟩
    rw [hscB_a.1, hscB_a.2.1, hscB_a.2.2.1, hscB_a.2.2.2] at hSubSol
    have hCallB := Eval.call (mode := mode) (w := w)
      (argExprs := [.reg 11, .reg 12, .reg 0]) (arrArgs := [21, 22, 24, 25])
      (retRegs := []) (retArrs := [26]) (body := prob.subroutineProg) (s := st5)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact WExpr.fits_reg (by rw [hst5E.2.2.1]; omega)
        · exact WExpr.fits_reg (by rw [hst5E.2.2.2]; omega)
        · exact WExpr.fits_reg (by rw [hst5E.1]; omega)) hEbB
    set st6 : PRAMState :=
      { st5 with
        mem := sbB.mem
        env := writeRegs st5.env [] ((List.range 0).map sbB.env)
        arrEnv := writeRegs st5.arrEnv [26] ((List.range 1).map sbB.arrEnv)
        nextArr := st5.nextArr + 1 }
    have hst6Pres : ∀ aid j, ¬ AllocUnder st5.scope st5.nextArr aid →
        st6.mem aid j = st5.mem aid j := fun aid j hNAid ↦
      hsbBPres aid j fun hA ↦ hNAid (AllocUnder.of_child hA)
    have hst6A23 : st6.arrEnv 23 = sbE.arrEnv 2 := by
      simp [st6, List.range_one, hst5A_ret.2.2.1]
    have hst6A26 : st6.arrEnv 26 = sbB.arrEnv 0 := by simp [st6, List.range_one]
    have hst6A20 : st6.arrEnv 20 = st0.arrEnv 20 := by
      simp [st6, List.range_one, hst5A 20 (by decide)]
    have hst6Orig : ∀ j, st6.mem (sbE.arrEnv 2) j = sbE.mem (sbE.arrEnv 2) j := fun j ↦
      hsbBPres _ j (hNAB 2 (by decide))
    -- Combine `subSol` (`arr 26`) into `solArr` (`arr 20`) via `origId` (`arr 23`)
    rcases Eval.parWrite_exists (mode := mode) (w := w) (var := 13) (arrReg := 20)
        (countExpr := .reg 11) (condExpr := .const 1)
        (idxExpr := .load 23 (.reg 13)) (valExpr := .load 26 (.reg 13)) (s := st6)
        (WExpr.fits_reg (by change st5.env 11 < 2 ^ w; rw [hst5E.2.2.1]; omega))
        (fun i hi ↦ by
          have hin' : i < n' := by
            change i < st5.env 11 at hi; rwa [hst5E.2.2.1] at hi
          refine ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
            ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
              simp only [WExpr.eval_reg, Function.update_self, hst6A23]
              rw [hst6Orig]; have := hOrigLt i hin'; omega),
             WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
              simp only [WExpr.eval_reg, Function.update_self, hst6A26]
              exact hSubLt i hin')⟩⟩)
        (fun i₁ h1 i₂ h2 _ _ hEq ↦ by
          have h1' : i₁ < n' := by change i₁ < st5.env 11 at h1; rwa [hst5E.2.2.1] at h1
          have h2' : i₂ < n' := by change i₂ < st5.env 11 at h2; rwa [hst5E.2.2.1] at h2
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hst6A23] at hEq
          rw [hst6Orig, hst6Orig] at hEq
          have hiEq : i₁ = i₂ := hOrigInj i₁ h1' i₂ h2' hEq
          cases mode with
          | crew => exact hiEq
          | commonCRCW => rw [hiEq]) with ⟨m7, hEW, hwW, hoW⟩
    let st7 : PRAMState := { st6 with mem := m7 }
    have hCntW : (WExpr.reg 11).eval w st6.mem st6.arrEnv st6.env = n' := hst5E.2.2.1
    have hNA_sub : ∀ aid, ¬ AllocUnder st0.scope st0.nextArr aid →
        ¬ AllocUnder st4.scope st4.nextArr aid ∧ ¬ AllocUnder st5.scope st5.nextArr aid :=
      fun aid hNAid ↦
        ⟨fun hA ↦ hNAid (AllocUnder.mono (by change st0.nextArr ≤ st0.nextArr + 1; omega) hA),
         fun hA ↦ hNAid (AllocUnder.mono (by change st0.nextArr ≤ st0.nextArr + 2; omega) hA)⟩
    have hSolNext : prob.SolValid G Up1 m7 (st0.arrEnv 20) := by
      rw [← hUUnion]
      refine hCombine sbB.mem (sbB.arrEnv 0)
        (fun r hr j ↦ hsbBPres _ j (hNAB r hr))
        (fun j ↦ hsbBPres _ j fun hA ↦
          (hNA_sub _ (hNA 20 (by decide))).2 (AllocUnder.of_child hA))
        hSubSol m7 ?_ ?_
      · intro i hi
        have hw' := hwW i (by rw [hCntW]; exact hi) (by simp)
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hst6A20, hst6A23,
            hst6A26] at hw'
        rwa [hst6Orig] at hw'
      · intro v hv hNo
        have ho := hoW (st0.arrEnv 20) v (Or.inr fun i hi _ hIdx ↦ by
          rw [hCntW] at hi
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hst6A23] at hIdx
          rw [hst6Orig] at hIdx
          exact hNo i hi hIdx)
        exact ho.trans (hst6Pres _ v (hNA_sub _ (hNA 20 (by decide))).2)
    have hSolLt7 : ∀ v < n, m7 (st0.arrEnv 20) v < 2 ^ w := fun v hv ↦ by
      by_cases hex : ∃ i < n', sbE.mem (sbE.arrEnv 2) i = v
      · rcases hex with ⟨i, hi, rfl⟩
        have hw' := hwW i (by rw [hCntW]; exact hi) (by simp)
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hst6A20, hst6A23,
            hst6A26] at hw'
        rw [hst6Orig] at hw'; rw [hw']; exact hSubLt i hi
      · push Not at hex
        have ho := hoW (st0.arrEnv 20) v (Or.inr fun i hi _ hIdx ↦ by
          rw [hCntW] at hi
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hst6A23] at hIdx
          rw [hst6Orig] at hIdx
          exact hex i hi hIdx)
        rw [ho, hst6Pres _ v (hNA_sub _ (hNA 20 (by decide))).2,
          hst5Pres _ v (hNA_sub _ (hNA 20 (by decide))).1]
        exact hSolLtA v hv
    have hst7Pres : ∀ aid j, ¬ AllocUnder st0.scope st0.nextArr aid → aid ≠ st0.arrEnv 20 →
        m7 aid j = st0.mem aid j := fun aid j hNAid hNeId ↦
      (hoW aid j (Or.inl (hst6A20.symm ▸ hNeId))).trans
        ((hst6Pres aid j (hNA_sub aid hNAid).2).trans
        ((hst5Pres aid j (hNA_sub aid hNAid).1).trans (hst1Pres aid j hNAid hNeId)))
    have hE_br : Eval mode w (.ifNz (.reg 10) _ .skip) st4 st7 _ _ _ _ :=
      Eval.ifNz_true (WExpr.fits_reg (by rw [hst4E10]; omega))
        (by simpa [hst4E10] using hActEmpty)
        (Eval.seq hCallE (Eval.seq hCallB hEW))
    refine ⟨st7, _, _, _, _,
      Eval.seq hCallA (Eval.seq hE_lo (Eval.seq hE_hi (Eval.seq hE_len hE_br))),
      rfl, by change st0.nextArr ≤ st0.nextArr + 3; omega,
      hst5E.1, hst5E.2.1,
      fun r hr ↦ by
        have h5 := hst5A r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [st7, st6, List.range_one] using h5,
      hst7Pres, hSolNext, hSolLt7, ?_, ?_⟩
    · rw [hCntW]
      simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil]
      have h1 : prob.cA * (∑ v ∈ W_iso, (1 + G.degree v) + 1) ≤
          prob.cA * (∑ v ∈ Vp, (1 + G.degree v) + 1) :=
        Nat.mul_le_mul_left prob.cA (by omega)
      have h2 : prob.cA * (∑ v ∈ W_act, (1 + G.degree v) + 1) ≤
          prob.cA * (∑ v ∈ Vp, (1 + G.degree v) + 1) :=
        Nat.mul_le_mul_left prob.cA (by omega)
      have h3 : (n' + H.edgeFinset.card) * L + 1 ≤ 4 * (inducedEdgeCount G Vp * L) := by
        have ha : n' + H.edgeFinset.card ≤ 3 * inducedEdgeCount G Vp := by omega
        have hb : (n' + H.edgeFinset.card) * L ≤ 3 * (inducedEdgeCount G Vp * L) := by
          calc (n' + H.edgeFinset.card) * L
              ≤ (3 * inducedEdgeCount G Vp) * L := Nat.mul_le_mul_right L ha
            _ = 3 * (inducedEdgeCount G Vp * L) := Nat.mul_assoc _ _ _
        have hc : 1 ≤ inducedEdgeCount G Vp * L := Nat.mul_pos hEdgePos hLPos
        omega
      have h4 : prob.cB * ((n' + H.edgeFinset.card) * L + 1) ≤
          4 * prob.cB * (inducedEdgeCount G Vp * L) := by
        calc prob.cB * ((n' + H.edgeFinset.card) * L + 1)
            ≤ prob.cB * (4 * (inducedEdgeCount G Vp * L)) := Nat.mul_le_mul_left _ h3
          _ = 4 * prob.cB * (inducedEdgeCount G Vp * L) := by ring
      have h5 : n' ≤ 2 * (inducedEdgeCount G Vp * L) :=
        le_trans (le_trans hn'Le hCardActLe)
          (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hLPos))
      have hW_eq : (2 * prob.cA + 20) * (∑ v ∈ Vp, (1 + G.degree v) + 1) =
          prob.cA * (∑ v ∈ Vp, (1 + G.degree v) + 1) +
          prob.cA * (∑ v ∈ Vp, (1 + G.degree v) + 1) +
          20 * (∑ v ∈ Vp, (1 + G.degree v) + 1) := by ring
      have hE_eq : (4 * prob.cB + 30) * (inducedEdgeCount G Vp * L) =
          4 * prob.cB * (inducedEdgeCount G Vp * L) +
          30 * (inducedEdgeCount G Vp * L) := by ring
      change WB ≤ prob.cB * ((n' + H.edgeFinset.card) * L + 1) at hWB
      omega
    · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.foldr_cons, List.foldr_nil]
      change DA ≤ prob.cA * lg ^ prob.dA + prob.cA + 1 at hDA
      change DE ≤ prob.cA * lg ^ prob.dA + prob.cA + 1 at hDE
      change DB ≤ prob.cB * lg ^ prob.dB + prob.cB + 1 at hDB
      have h2cA : 2 * prob.cA * lg ^ prob.dA =
          prob.cA * lg ^ prob.dA + prob.cA * lg ^ prob.dA := by ring
      omega

/-! ### Main Bootstrapping Theorem (`Theorem~\ref{thm:extendable-linear}`, `main.tex` L428–471) -/

/-- **Theorem~\ref{thm:extendable-linear}** (`main.tex` L428–471):
Any extendable graph problem `prob` satisfying Properties (A) and (B) on a `mode`-PRAM can be solved
deterministically in `O(n + m + 1)` work and `O((log (n + 2)) ^ (4 * a + max dA dB + 3))` depth
(with explicit problem-dependent constants independent of `n` and `m`). -/
theorem extendable_linear {mode : PRAMMode} (prob : ExtendableGraphProblem mode)
    {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : prob.wordScale *
      ((n + 2) ^ prob.wordExp + 2 * G.edgeFinset.card +
        80 * (Nat.clog 2 (n + 2)) ^ (5 * prob.a) + 2) < 2 ^ w)
    (haLt : prob.a < 2 ^ w)
    (he0 : s.env 0 = n)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let K := 4 * (5 * prob.a + 1) ^ (5 * prob.a)
    let C_W :=
      26000000 * (K + 1) + (20 * prob.cA + 4 * prob.cB + 100) * (16 * K + 4) +
      20 * prob.a + 200
    let C_D :=
      16 * (4 * prob.cA + 2 * prob.cB + 30) + 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) +
      20 * prob.a + prob.cA + 200
    ∃ s' W D R T,
      Eval mode w (extendableLinearProg prob) s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      prob.SolValid G Finset.univ s'.mem (s'.arrEnv 0) ∧
      (∀ v < n, s'.mem (s'.arrEnv 0) v < 2 ^ w) ∧
      W ≤ C_W * (n + G.edgeFinset.card + 1) ∧
      D ≤ C_D * (Nat.clog 2 (n + 2)) ^ (4 * prob.a + max prob.dA prob.dB + 3) := by
  intro K C_W C_D
  set m := G.edgeFinset.card
  set lg := Nat.clog 2 (n + 2)
  set L := lg ^ prob.a
  have hLgPos : 1 ≤ lg := one_le_clog_add_two n
  have hLPos : 1 ≤ L := Nat.one_le_pow prob.a lg hLgPos
  have hL5Eq : L ^ 5 = lg ^ (5 * prob.a) := by rw [← pow_mul, mul_comm]
  have hL5Le : L ^ 5 ≤ K * (n + 1) := by
    rw [hL5Eq]; exact clog_pow_le_const_mul (5 * prob.a) n
  have hL4Le : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right hLPos (by omega)
  have hLLe5 : L ≤ L ^ 5 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 5 := Nat.pow_le_pow_right hLPos (by omega)
  have hWS : 64 ≤ prob.wordScale := prob.wordScale_ge
  have hNLePow : n + 2 ≤ (n + 2) ^ prob.wordExp := by
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ prob.wordExp := Nat.pow_le_pow_right (by omega) prob.wordExp_pos
  have hBnd64 : 64 * (n + 2 * m + 80 * L ^ 5 + 2) < 2 ^ w := by
    have h1 := Nat.mul_le_mul_right (n + 2 * m + 80 * L ^ 5 + 2) hWS
    have h2 : prob.wordScale * (n + 2 * m + 80 * L ^ 5 + 2) ≤
        prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * m + 80 * lg ^ (5 * prob.a) + 2) := by
      rw [hL5Eq]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hBndWS : prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * m + 2) < 2 ^ w := by
    have h1 : prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * m + 2) ≤
        prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * m + 80 * lg ^ (5 * prob.a) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Phase 1: `powClogProg prob.a` → `env 1 = L`
  have hLLt : L < 2 ^ w := by omega
  rcases eval_powClogProg (w := w) (n := n) (a := prob.a) (s := s) hw haLt
      (by omega) (by change L < 2 ^ w; exact hLLt) he0 with
    ⟨s1, W1, D1, R1, T1, hE1, hs1Mem, hs1Arr, hs1Sc, hs1Nx, hs1E0, hs1E1, hW1, hD1⟩
  have hE1m : Eval mode w (powClogProg prob.a) s s1 W1 D1 R1 T1 := hE1.liftMode
  -- Phase 2: `call aggregateSparsificationCallProg` on `(n, L)`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 0, .reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([0, 1].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = n := by simp [sc2, hs1E0]
  have hsc2_1 : sc2.env 1 = L := by simp [sc2, hs1E1, L, lg]
  have hsc2_a0 : sc2.arrEnv 0 = s.arrEnv 0 := by simp [sc2, hs1Arr]
  have hsc2_a1 : sc2.arrEnv 1 = s.arrEnv 1 := by simp [sc2, hs1Arr]
  have hsc2Fresh0 : ¬ AllocUnder sc2.scope sc2.nextArr (sc2.arrEnv 0) := fun hA ↦
    hFresh0 (hsc2_a0 ▸ AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child hA))
  have hsc2CSR : CSRGraph G w sc2.mem (sc2.arrEnv 0) (sc2.arrEnv 1) := by
    rw [hsc2_a0, hsc2_a1]; exact hs1Mem.symm ▸ hCSR
  rcases eval_aggregateSparsificationCallProg (w := w) (n := n) (k := L) (G := G) (s := sc2)
      hw hLPos hBnd64 hsc2_0 hsc2_1 hsc2Fresh0 hsc2CSR with
    ⟨sb2, W2, D2, R2, T2, hEb2, hsb2Sc, hsb2Nx, hsb2E0, hPLe, hsb2A0, hsb2Pres, hsb2Fresh,
      ⟨osp0⟩, hW2, hD2⟩
  set P := 2 ^ (4 * Nat.clog 2 L)
  have hCall2 := Eval.call (mode := mode) (w := w) (argExprs := [.reg 0, .reg 1])
    (arrArgs := [0, 1]) (retRegs := [2]) (retArrs := [10, 11, 12, 13, 14, 15, 16, 17])
    (body := aggregateSparsificationCallProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by rw [hs1E0]; omega)
      · exact WExpr.fits_reg (by rw [hs1E1]; exact hLLt)) hEb2.liftMode
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [2] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [10, 11, 12, 13, 14, 15, 16, 17] ((List.range 8).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Sc : s2.scope = s.scope := hs1Sc
  have hs2Nx : s2.nextArr = s.nextArr + 2 := by change s1.nextArr + 1 = _; omega
  have hs2E0 : s2.env 0 = n := by simp [s2, List.range_one, hs1E0]
  have hs2E2 : s2.env 2 = P := by simp [s2, List.range_one, hsb2E0]
  have hs2A10 : s2.arrEnv 10 = s.arrEnv 0 := by
    simp [s2, List.range_succ, hsb2A0, hsc2_a0]
  have hs2A_sb : s2.arrEnv 10 = sb2.arrEnv 0 ∧ s2.arrEnv 11 = sb2.arrEnv 1 ∧
      s2.arrEnv 12 = sb2.arrEnv 2 ∧ s2.arrEnv 13 = sb2.arrEnv 3 ∧
      s2.arrEnv 14 = sb2.arrEnv 4 ∧ s2.arrEnv 15 = sb2.arrEnv 5 ∧
      s2.arrEnv 16 = sb2.arrEnv 6 ∧ s2.arrEnv 17 = sb2.arrEnv 7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s2, List.range_succ]
  have hs2Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hsb2Pres aid j fun hA ↦
        hNA (AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child hA))).trans (by rw [hs1Mem])
  have hs2Fresh10_17 : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17],
      ¬ AllocUnder s2.scope s2.nextArr (s2.arrEnv r) := fun r hr hA ↦ by
    rw [hs2Sc, hs2Nx] at hA
    have hChild : ∀ k ∈ [1, 2, 3, 4, 5, 6, 7],
        ¬ AllocUnder s.scope (s.nextArr + 2) (sb2.arrEnv k) := fun k hk hAk ↦ by
      have h1 : AllocUnder (s1.nextArr :: s.scope) 0 (sb2.arrEnv k) := by
        simpa only [sc2, hs1Sc] using (hsb2Fresh k hk).1
      exact not_allocUnder_succ_of_child h1 (AllocUnder.mono (by omega) hAk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs2A10] at hA; exact hFresh0 (AllocUnder.mono (by omega) hA)
    · rw [hs2A_sb.2.1] at hA; exact hChild 1 (by decide) hA
    · rw [hs2A_sb.2.2.1] at hA; exact hChild 2 (by decide) hA
    · rw [hs2A_sb.2.2.2.1] at hA; exact hChild 3 (by decide) hA
    · rw [hs2A_sb.2.2.2.2.1] at hA; exact hChild 4 (by decide) hA
    · rw [hs2A_sb.2.2.2.2.2.1] at hA; exact hChild 5 (by decide) hA
    · rw [hs2A_sb.2.2.2.2.2.2.1] at hA; exact hChild 6 (by decide) hA
    · rw [hs2A_sb.2.2.2.2.2.2.2] at hA; exact hChild 7 (by decide) hA
  -- Phase 3: `call prob.initSolProg` → fresh `arr 20 = solArr`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
      arrEnv := fun i ↦ s2.arrEnv (([] : List ℕ).getD i 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = n := by simp [sc3, hs2E0]
  rcases prob.initSol_spec G hw (by
      have h1 : prob.wordScale * (n + 2) ≤
          prob.wordScale * ((n + 2) ^ prob.wordExp + 2 * m + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega) hsc3_0 with
    ⟨sb3, W3, D3, R3, T3, hEb3, _, _, hsb3A0, hsb3Pres, hSol0, hSolLt0, hW3, hD3⟩
  have hCall3 := Eval.call (mode := mode) (w := w) (argExprs := [.reg 0]) (arrArgs := [])
    (retRegs := []) (retArrs := [20]) (body := prob.initSolProg) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs2E0]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [] ((List.range 0).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [20] ((List.range 1).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Sc : s3.scope = s.scope := hs2Sc
  have hs3Nx : s3.nextArr = s.nextArr + 3 := by change s2.nextArr + 1 = _; omega
  have hs3E0 : s3.env 0 = n := hs2E0
  have hs3E2 : s3.env 2 = P := hs2E2
  have hs3A20 : s3.arrEnv 20 = sb3.arrEnv 0 := by simp [s3, List.range_one]
  have hs3A10_17 : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], s3.arrEnv r = s2.arrEnv r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s3, List.range_one]
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hsb3Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs2Sc ▸ hA))).trans
        (hs2Pres aid j hNA)
  have hSolArrAu : AllocUnder s.scope s.nextArr (s3.arrEnv 20) := by
    rw [hs3A20]; exact AllocUnder.mono (by omega) (hs2Sc ▸ AllocUnder.of_child hsb3A0)
  have hSolArrNA : ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv 20) := by
    rw [hs3A20, hs3Sc, hs3Nx]
    exact not_allocUnder_succ_of_child (hs2Sc ▸ hs2Nx ▸ hsb3A0)
  have hSolNe10_17 : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], s2.arrEnv r ≠ s3.arrEnv 20 := by
    intro r hr
    rw [hs3A20]
    exact AllocUnder.ne_of_not (hs2Fresh10_17 r hr) (AllocUnder.of_child hsb3A0)
  -- Phase 4: sequential `forLoop 7 (.reg 2)` over `p = 0, ..., P - 1`
  let VpOf : ℕ → Finset (Fin n) := fun p ↦
    if hp : p < P then Finset.univ.filter (fun v : Fin n ↦ osp0.partOf v = ⟨p, hp⟩) else ∅
  let UOf : ℕ → Finset (Fin n) := fun p ↦
    Finset.univ.filter (fun v : Fin n ↦ (osp0.partOf v).1 < p)
  let Inv : ℕ → PRAMState → Prop := fun p st ↦
    p ≤ P ∧ st.scope = s.scope ∧ s3.nextArr ≤ st.nextArr ∧
    st.env 0 = n ∧ st.env 2 = P ∧
    (∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], st.arrEnv r = s2.arrEnv r) ∧
    st.arrEnv 20 = s3.arrEnv 20 ∧
    (∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], ∀ j, st.mem (s2.arrEnv r) j = s2.mem (s2.arrEnv r) j) ∧
    (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) ∧
    prob.SolValid G (UOf p) st.mem (s3.arrEnv 20) ∧
    (∀ v < n, st.mem (s3.arrEnv 20) v < 2 ^ w)
  have hInv0 : Inv 0 s3 := by
    refine ⟨Nat.zero_le P, hs3Sc, le_refl _, hs3E0, hs3E2, hs3A10_17, rfl,
      fun r hr j ↦ hs3Pres2 _ j (hs2Fresh10_17 r hr), hs3Pres0, ?_, ?_⟩
    · have hU0 : UOf 0 = ∅ := by ext v; simp [UOf]
      rw [hU0, hs3A20]; exact hSol0
    · rw [hs3A20]; exact hSolLt0
  let Wstep : ℕ → ℕ := fun p ↦
    if hp : p < P then
      (2 * prob.cA + 20) * (∑ v ∈ VpOf p, (1 + G.degree v) + 1) +
      (4 * prob.cB + 30) * (inducedEdgeCount G (VpOf p) * L) + 40
    else 0
  let Dstep : ℕ → ℕ := fun p ↦
    2 * prob.cA * lg ^ prob.dA + prob.cB * lg ^ prob.dB + 2 * prob.cA + prob.cB + 30
  have hPLt : P < 2 ^ w := by omega
  rcases Eval.forLoop_of_inv (mode := mode) (w := w) (var := 7) (countExpr := .reg 2)
      (body := extendablePartStepProg prob) (s := s3) (WExpr.fits_reg (by rw [hs3E2]; exact hPLt))
      Inv Wstep Dstep (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun p hp st hI ↦ by
        have hpP : p < P := by simpa [hs3E2] using hp
        rcases hI with ⟨_, hSc, hNx, hE0, hE2, hA10_17, hA20, hM10_17, hPres0, hSolU, hSolLt⟩
        let st0 := st.setReg 7 p
        have hst0E0 : st0.env 0 = n := by simp [st0, hE0]
        have hst0E2 : st0.env 2 = P := by simp [st0, hE2]
        have hst0E7 : st0.env 7 = p := by simp [st0]
        have hm10 : ∀ j, st0.mem (st0.arrEnv 10) j = sb2.mem (sb2.arrEnv 0) j := fun j ↦ by
          change st.mem (st.arrEnv 10) j = _
          rw [hA10_17 10 (by decide), hM10_17 10 (by decide) j, hs2A_sb.1]
        have hm11 : ∀ j, st0.mem (st0.arrEnv 11) j = sb2.mem (sb2.arrEnv 1) j := fun j ↦ by
          change st.mem (st.arrEnv 11) j = _
          rw [hA10_17 11 (by decide), hM10_17 11 (by decide) j, hs2A_sb.2.1]
        have hm12 : ∀ j, st0.mem (st0.arrEnv 12) j = sb2.mem (sb2.arrEnv 2) j := fun j ↦ by
          change st.mem (st.arrEnv 12) j = _
          rw [hA10_17 12 (by decide), hM10_17 12 (by decide) j, hs2A_sb.2.2.1]
        have hm13 : ∀ j, st0.mem (st0.arrEnv 13) j = sb2.mem (sb2.arrEnv 3) j := fun j ↦ by
          change st.mem (st.arrEnv 13) j = _
          rw [hA10_17 13 (by decide), hM10_17 13 (by decide) j, hs2A_sb.2.2.2.1]
        have hm14 : ∀ j, st0.mem (st0.arrEnv 14) j = sb2.mem (sb2.arrEnv 4) j := fun j ↦ by
          change st.mem (st.arrEnv 14) j = _
          rw [hA10_17 14 (by decide), hM10_17 14 (by decide) j, hs2A_sb.2.2.2.2.1]
        have hm15 : ∀ j, st0.mem (st0.arrEnv 15) j = sb2.mem (sb2.arrEnv 5) j := fun j ↦ by
          change st.mem (st.arrEnv 15) j = _
          rw [hA10_17 15 (by decide), hM10_17 15 (by decide) j, hs2A_sb.2.2.2.2.2.1]
        have hm16 : ∀ j, st0.mem (st0.arrEnv 16) j = sb2.mem (sb2.arrEnv 6) j := fun j ↦ by
          change st.mem (st.arrEnv 16) j = _
          rw [hA10_17 16 (by decide), hM10_17 16 (by decide) j, hs2A_sb.2.2.2.2.2.2.1]
        have hm17 : ∀ j, st0.mem (st0.arrEnv 17) j = sb2.mem (sb2.arrEnv 7) j := fun j ↦ by
          change st.mem (st.arrEnv 17) j = _
          rw [hA10_17 17 (by decide), hM10_17 17 (by decide) j, hs2A_sb.2.2.2.2.2.2.2]
        let hosp : OrderedSparsePartition G w st0.mem (st0.arrEnv 10) (st0.arrEnv 11)
            (st0.arrEnv 12) (st0.arrEnv 13) (st0.arrEnv 14) (st0.arrEnv 15)
            (st0.arrEnv 16) (st0.arrEnv 17) P L :=
          ⟨osp0.partOf,
            ⟨by rw [hm10]; exact osp0.csr.off_zero,
             fun v ↦ by rw [hm10, hm10]; exact osp0.csr.off_succ v,
             by rw [hm10]; exact osp0.csr.total_lt, osp0.csr.n_lt,
             fun v j a b ↦ by rw [hm10] at a b; rw [hm11]; exact osp0.csr.adj_mem v j a b,
             fun v j₁ j₂ a b c d e ↦ by
               rw [hm10] at a b c d; rw [hm11, hm11] at e
               exact osp0.csr.adj_nodup v j₁ j₂ a b c d e⟩,
            fun v ↦ by rw [hm10, hm10, hm12, hm13]; exact osp0.del_bounds v,
            fun v j a b ↦ by
              rw [hm10] at a; rw [hm12] at b; rw [hm11]; exact osp0.left_ordered v j a b,
            fun v j a b ↦ by
              rw [hm12] at a; rw [hm13] at b; rw [hm11]; exact osp0.internal_ordered v j a b,
            fun v j a b ↦ by
              rw [hm13] at a; rw [hm10] at b; rw [hm11]; exact osp0.right_ordered v j a b,
            fun q hq ↦ by rw [hm14, hm14]; exact osp0.act_off_mono q hq,
            by rw [hm14]; exact osp0.act_off_end,
            fun q i₁ i₂ a b c d e ↦ by
              rw [hm14] at a b c d; rw [hm15, hm15] at e; exact osp0.act_nodup q i₁ i₂ a b c d e,
            fun q v ↦ by simp only [hm14, hm15, hm12, hm13]; exact osp0.act_mem q v,
            fun q i a b ↦ by rw [hm14] at a b; rw [hm15]; exact osp0.act_lt q i a b,
            fun q hq ↦ by rw [hm16, hm16]; exact osp0.iso_off_mono q hq,
            by rw [hm16]; exact osp0.iso_off_end,
            fun q i₁ i₂ a b c d e ↦ by
              rw [hm16] at a b c d; rw [hm17, hm17] at e; exact osp0.iso_nodup q i₁ i₂ a b c d e,
            fun q v ↦ by simp only [hm16, hm17, hm12, hm13]; exact osp0.iso_mem q v,
            fun q i a b ↦ by rw [hm16] at a b; rw [hm17]; exact osp0.iso_lt q i a b,
            osp0.sparse⟩
        have hNAst : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17, 20],
            ¬ AllocUnder st0.scope st0.nextArr (st0.arrEnv r) := fun r hr hA ↦ by
          change AllocUnder st.scope st.nextArr (st.arrEnv r) at hA
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hs2Fresh10_17 10 (by decide)
              (hA10_17 10 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 11 (by decide)
              (hA10_17 11 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 12 (by decide)
              (hA10_17 12 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 13 (by decide)
              (hA10_17 13 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 14 (by decide)
              (hA10_17 14 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 15 (by decide)
              (hA10_17 15 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 16 (by decide)
              (hA10_17 16 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hs2Fresh10_17 17 (by decide)
              (hA10_17 17 (by decide) ▸ hs2Sc.symm ▸ AllocUnder.mono (by omega) (hSc ▸ hA))
          · exact hSolArrNA (hA20 ▸ hs3Sc.symm ▸ AllocUnder.mono hNx (hSc ▸ hA))
        have hNest : ∀ r ∈ [10, 11, 12, 13, 14, 15, 16, 17], st0.arrEnv r ≠ st0.arrEnv 20 :=
          fun r hr ↦ by
            change st.arrEnv r ≠ st.arrEnv 20
            rw [hA10_17 r hr, hA20]; exact hSolNe10_17 r hr
        rcases eval_extendablePartStepProg prob hosp hpP hPLt hw hBndWS hst0E0 hst0E2 hst0E7
            hNAst hNest (by change prob.SolValid G (UOf p) st.mem (st.arrEnv 20); rwa [hA20])
            (by change ∀ v < n, st.mem (st.arrEnv 20) v < 2 ^ w; rwa [hA20]) with
          ⟨st', Wp, Dp, Rp, Tp, hEp, hSc', hNx', hE0', hE2', hA', hPres', hSol', hSolLt',
            hWp, hDp⟩
        have hA20' : st0.arrEnv 20 = s3.arrEnv 20 := hA20
        rw [hA20'] at hPres' hSol' hSolLt'
        refine ⟨by omega, st', Wp, Dp, Rp, Tp, hEp,
          ⟨hpP, hSc'.trans hSc, le_trans hNx hNx', hE0', hE2',
            fun r hr ↦ (hA' r (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)).trans
              (hA10_17 r hr),
            (hA' 20 (by decide)).trans hA20,
            fun r hr j ↦ (hPres' _ j (hA10_17 r hr ▸ hNAst r (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
              (hSolNe10_17 r hr)).trans (hM10_17 r hr j),
            fun aid j hNA0 ↦ (hPres' aid j
              (fun hA ↦ hNA0 (AllocUnder.mono (by change s.nextArr ≤ st.nextArr; omega) (hSc ▸ hA)))
              (AllocUnder.ne_of_not hNA0 hSolArrAu)).trans (hPres0 aid j hNA0),
            hSol', hSolLt'⟩,
          by simpa only [Wstep, VpOf, hpP, dite_true] using hWp,
          hDp, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s4, W4, D4, R4, T4, hE4, hInv4, hW4, hD4, _, _⟩
  have hCnt4 : (WExpr.reg 2).eval w s3.mem s3.arrEnv s3.env = P := hs3E2
  rw [hCnt4] at hInv4 hW4 hD4
  rcases hInv4 with ⟨_, hs4Sc, hs4Nx, _, _, _, hs4A20, _, hs4Pres0, hSolAll, hSolLtAll⟩
  -- Phase 5: `.copyArrReg 0 20`
  let s5 := s4.setArr 0 (s4.arrEnv 20)
  have hE5 : Eval mode w (.copyArrReg 0 20) s4 s5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 20 s4
  have hUP : UOf P = Finset.univ := by ext v; simp [UOf]
  rw [hUP] at hSolAll
  -- Sum work over all `P` parts
  have hSumDeg : ∑ p ∈ Finset.range P, ∑ v ∈ VpOf p, (1 + G.degree v) = n + 2 * m := by
    rw [← sum_parts_one_add_deg G osp0.partOf, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpP := Finset.mem_range.mp hp
    simp only [hpP, dite_true, VpOf]
  have hSumEdges : ∑ p ∈ Finset.range P, inducedEdgeCount G (VpOf p) * L ≤ m := by
    rw [← Finset.sum_mul, mul_comm]
    have hEq : ∑ p ∈ Finset.range P, inducedEdgeCount G (VpOf p) =
        ∑ p : Fin P, inducedEdgeCount G (Finset.univ.filter fun v ↦ osp0.partOf v = p) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpP := Finset.mem_range.mp hp
      simp only [hpP, dite_true, VpOf]
    rw [hEq]; exact osp0.sparse
  have hSumW4 : ∑ p ∈ Finset.range P, Wstep p ≤
      (2 * prob.cA + 20) * (n + 2 * m + P) + (4 * prob.cB + 30) * m + 40 * P := by
    have hCong : ∑ p ∈ Finset.range P, Wstep p =
        ∑ p ∈ Finset.range P,
          ((2 * prob.cA + 20) * (∑ v ∈ VpOf p, (1 + G.degree v) + 1) +
           (4 * prob.cB + 30) * (inducedEdgeCount G (VpOf p) * L) + 40) :=
      Finset.sum_congr rfl fun p hp ↦ by simp only [Wstep, Finset.mem_range.mp hp, dite_true]
    rw [hCong, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, smul_eq_mul,
      smul_eq_mul, mul_one, hSumDeg]
    have := Nat.mul_le_mul_left (4 * prob.cB + 30) hSumEdges
    omega
  have hPLeLin : P ≤ 16 * K * (n + 1) := by
    calc P ≤ 16 * L ^ 4 := hPLe
      _ ≤ 16 * L ^ 5 := Nat.mul_le_mul_left 16 hL4Le
      _ ≤ 16 * (K * (n + 1)) := Nat.mul_le_mul_left 16 hL5Le
      _ = 16 * K * (n + 1) := by ring
  have hLgLeLin : lg ≤ K * (n + 1) := by
    have hLgLeN2 : lg ≤ n + 2 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt (Nat.lt_pow_self (by omega)))
    have hKGe4 : 4 ≤ K := by
      have : 1 ≤ (5 * prob.a + 1) ^ (5 * prob.a) := Nat.one_le_pow _ _ (by omega)
      omega
    calc lg ≤ 2 * (n + 1) := by omega
      _ ≤ K * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
  -- Depth arithmetic
  set E := 4 * prob.a + max prob.dA prob.dB + 3
  have hLgPow : ∀ e ≤ E, lg ^ e ≤ lg ^ E := fun e he ↦ Nat.pow_le_pow_right hLgPos he
  have hClogLLe : Nat.clog 2 L ≤ prob.a * lg := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    calc L = lg ^ prob.a := rfl
      _ ≤ (2 ^ lg) ^ prob.a := Nat.pow_le_pow_left (le_of_lt (Nat.lt_pow_self (by omega))) prob.a
      _ = 2 ^ (lg * prob.a) := (pow_mul 2 lg prob.a).symm
      _ = 2 ^ (prob.a * lg) := by rw [mul_comm]
  have hClogN1 : Nat.clog 2 (n + 1) ≤ lg := Nat.clog_mono_right 2 (by omega)
  have hClog2m : Nat.clog 2 (2 * m + 1) ≤ 2 * lg := clog_two_mul_edges_add_one_le G
  have hD2Le : D2 ≤ 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) * lg ^ 3 := by
    have hF1 : Nat.clog 2 L + 1 ≤ (prob.a + 1) * lg := by
      calc Nat.clog 2 L + 1 ≤ prob.a * lg + 1 := Nat.add_le_add_right hClogLLe 1
        _ ≤ prob.a * lg + lg := Nat.add_le_add_left hLgPos _
        _ = (prob.a + 1) * lg := by ring
    have hF2 : (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) + Nat.clog 2 L + 1 ≤
        (5 * prob.a + 7) * lg ^ 2 := by
      have ha : Nat.clog 2 (n + 1) + 1 ≤ 2 * lg := by omega
      have hb : Nat.clog 2 (2 * m + 1) + 1 ≤ 3 * lg := by omega
      have hc : (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) ≤ 6 * lg ^ 2 := by
        calc (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)
            ≤ (2 * lg) * (3 * lg) := Nat.mul_le_mul ha hb
          _ = 6 * lg ^ 2 := by ring
      have hd : Nat.clog 2 L + 1 ≤ (prob.a + 1) * lg ^ 2 := by
        calc Nat.clog 2 L + 1 ≤ (prob.a + 1) * lg := hF1
          _ ≤ (prob.a + 1) * lg ^ 2 :=
              Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_right lg hLgPos)
      have hLin : 6 * lg ^ 2 + (prob.a + 1) * lg ^ 2 ≤ (5 * prob.a + 7) * lg ^ 2 := by
        rw [← add_mul]; exact Nat.mul_le_mul_right (lg ^ 2) (by omega)
      omega
    calc D2 ≤ 70010 * (Nat.clog 2 L + 1) *
            ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) + Nat.clog 2 L + 1) := hD2
      _ ≤ 70010 * ((5 * prob.a + 2) * lg) * ((5 * prob.a + 7) * lg ^ 2) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left 70010 (le_trans hF1
            (Nat.mul_le_mul_right lg (by omega)))) hF2
      _ = 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) * lg ^ 3 := by ring
  have hD4Le : D4 ≤ 16 * (4 * prob.cA + 2 * prob.cB + 30) * lg ^ E + 2 := by
    have hSumD : ∑ _p ∈ Finset.range P, Dstep _p =
        P * (2 * prob.cA * lg ^ prob.dA + prob.cB * lg ^ prob.dB + 2 * prob.cA + prob.cB + 30) := by
      simp [Dstep]
    rw [hSumD] at hD4
    have hStepLe :
        2 * prob.cA * lg ^ prob.dA + prob.cB * lg ^ prob.dB + 2 * prob.cA + prob.cB + 30 ≤
        (4 * prob.cA + 2 * prob.cB + 30) * lg ^ (max prob.dA prob.dB) := by
      have hdA : lg ^ prob.dA ≤ lg ^ max prob.dA prob.dB :=
        Nat.pow_le_pow_right hLgPos (le_max_left _ _)
      have hdB : lg ^ prob.dB ≤ lg ^ max prob.dA prob.dB :=
        Nat.pow_le_pow_right hLgPos (le_max_right _ _)
      have h1Le : 1 ≤ lg ^ max prob.dA prob.dB := Nat.one_le_pow _ _ hLgPos
      have hA1 := Nat.mul_le_mul_left (2 * prob.cA) hdA
      have hB1 := Nat.mul_le_mul_left prob.cB hdB
      have hC1 := Nat.mul_le_mul_left (2 * prob.cA + prob.cB + 30) h1Le
      have hEq : 2 * prob.cA * lg ^ max prob.dA prob.dB + prob.cB * lg ^ max prob.dA prob.dB +
          (2 * prob.cA + prob.cB + 30) * lg ^ max prob.dA prob.dB =
          (4 * prob.cA + 2 * prob.cB + 30) * lg ^ max prob.dA prob.dB := by ring
      omega
    have hPL4 : P ≤ 16 * lg ^ (4 * prob.a) := by
      simpa only [L, ← pow_mul, mul_comm] using hPLe
    have hProd :
        P * (2 * prob.cA * lg ^ prob.dA + prob.cB * lg ^ prob.dB + 2 * prob.cA + prob.cB + 30) ≤
        16 * (4 * prob.cA + 2 * prob.cB + 30) * lg ^ (4 * prob.a + max prob.dA prob.dB) := by
      calc P * _
          ≤ (16 * lg ^ (4 * prob.a)) *
              ((4 * prob.cA + 2 * prob.cB + 30) * lg ^ max prob.dA prob.dB) :=
            Nat.mul_le_mul hPL4 hStepLe
        _ = 16 * (4 * prob.cA + 2 * prob.cB + 30) *
              (lg ^ (4 * prob.a) * lg ^ max prob.dA prob.dB) := by ring
        _ = 16 * (4 * prob.cA + 2 * prob.cB + 30) *
              lg ^ (4 * prob.a + max prob.dA prob.dB) := by rw [← pow_add]
    have hPowE : lg ^ (4 * prob.a + max prob.dA prob.dB) ≤ lg ^ E := hLgPow _ (by omega)
    have hLift := Nat.mul_le_mul_left (16 * (4 * prob.cA + 2 * prob.cB + 30)) hPowE
    simp at hD4
    omega
  refine ⟨s5, _, _, _, _,
    Eval.seq hE1m (Eval.seq hCall2 (Eval.seq hCall3 (Eval.seq hE4 hE5))),
    hs4Sc, lt_of_lt_of_le (by rw [hs3Nx]; omega) hs4Nx,
    by change AllocUnder s.scope s.nextArr (s4.arrEnv 20); rw [hs4A20]; exact hSolArrAu,
    hs4Pres0,
    by change prob.SolValid G Finset.univ s4.mem (s4.arrEnv 20); rw [hs4A20]; exact hSolAll,
    by change ∀ v < n, s4.mem (s4.arrEnv 20) v < 2 ^ w; rw [hs4A20]; exact hSolLtAll,
    ?_, ?_⟩
  · -- Total work `≤ C_W * (n + m + 1)`
    simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hW4 ⊢
    have hW1' : W1 ≤ 20 * (K * (n + 1) + prob.a + 1) := by omega
    have hW2' : W2 ≤ 25000010 * (n + m + K * (n + 1) + 1) := by omega
    have hW4' : W4 ≤ 2 + (2 * prob.cA + 20) * (n + 2 * m + 16 * K * (n + 1)) +
        (4 * prob.cB + 30) * m + 40 * (16 * K * (n + 1)) := by
      have h1 := Nat.mul_le_mul_left (2 * prob.cA + 20) (Nat.add_le_add_left hPLeLin (n + 2 * m))
      have h2 := Nat.mul_le_mul_left 40 hPLeLin
      omega
    have hBoundW : W1 + (4 + W2 + (2 + W3 + (W4 + 1))) ≤ C_W * (n + m + 1) := by
      set N := n + m + 1
      have h1N : 1 ≤ N := by omega
      have hn1N : n + 1 ≤ N := by omega
      have hmN : m ≤ N := by omega
      have hT1 : 20 * (K * (n + 1) + prob.a + 1) ≤ (20 * K + 20 * prob.a + 20) * N := by
        have ha : K * (n + 1) ≤ K * N := Nat.mul_le_mul_left K hn1N
        have hb : prob.a + 1 ≤ (prob.a + 1) * N := Nat.le_mul_of_pos_right _ h1N
        have hc : K * N + (prob.a + 1) * N = (K + prob.a + 1) * N := by ring
        calc 20 * (K * (n + 1) + prob.a + 1)
            ≤ 20 * ((K + prob.a + 1) * N) := Nat.mul_le_mul_left 20 (by omega)
          _ = (20 * K + 20 * prob.a + 20) * N := by ring
      have hT2 : 25000010 * (n + m + K * (n + 1) + 1) ≤ 25000010 * (K + 1) * N := by
        have ha : n + m + K * (n + 1) + 1 ≤ (K + 1) * N := by
          have hb : K * (n + 1) ≤ K * N := Nat.mul_le_mul_left K hn1N
          have hc : (K + 1) * N = K * N + N := by ring
          omega
        calc 25000010 * (n + m + K * (n + 1) + 1)
            ≤ 25000010 * ((K + 1) * N) := Nat.mul_le_mul_left _ ha
          _ = 25000010 * (K + 1) * N := by ring
      have hT3 : prob.cA * (n + 1) ≤ prob.cA * N := Nat.mul_le_mul_left _ hn1N
      have hT4 : (2 * prob.cA + 20) * (n + 2 * m + 16 * K * (n + 1)) ≤
          (2 * prob.cA + 20) * (16 * K + 2) * N := by
        have ha : n + 2 * m + 16 * K * (n + 1) ≤ (16 * K + 2) * N := by
          have hb : 16 * K * (n + 1) ≤ 16 * K * N := Nat.mul_le_mul_left (16 * K) hn1N
          have hc : (16 * K + 2) * N = 16 * K * N + 2 * N := by ring
          omega
        calc (2 * prob.cA + 20) * (n + 2 * m + 16 * K * (n + 1))
            ≤ (2 * prob.cA + 20) * ((16 * K + 2) * N) := Nat.mul_le_mul_left _ ha
          _ = (2 * prob.cA + 20) * (16 * K + 2) * N := by ring
      have hT5 : (4 * prob.cB + 30) * m ≤ (4 * prob.cB + 30) * N := Nat.mul_le_mul_left _ hmN
      have hT6 : 40 * (16 * K * (n + 1)) ≤ 640 * K * N := by
        calc 40 * (16 * K * (n + 1)) = 640 * K * (n + 1) := by ring
          _ ≤ 640 * K * N := Nat.mul_le_mul_left _ hn1N
      have hT7 : 20 ≤ 20 * N := Nat.le_mul_of_pos_right 20 h1N
      have hCoeff : (20 * K + 20 * prob.a + 20) + 25000010 * (K + 1) + prob.cA +
          (2 * prob.cA + 20) * (16 * K + 2) + (4 * prob.cB + 30) + 640 * K + 20 ≤ C_W := by
        dsimp only [C_W]
        have h1 : (2 * prob.cA + 20) * (16 * K + 2) + prob.cA + (4 * prob.cB + 30) ≤
            (20 * prob.cA + 4 * prob.cB + 100) * (16 * K + 4) := by
          have ha : 2 * prob.cA + 20 ≤ 20 * prob.cA + 4 * prob.cB + 100 := by omega
          have hb : (2 * prob.cA + 20) * (16 * K + 2) ≤
              (20 * prob.cA + 4 * prob.cB + 100) * (16 * K + 2) :=
            Nat.mul_le_mul_right _ ha
          have hc : (20 * prob.cA + 4 * prob.cB + 100) * (16 * K + 4) =
              (20 * prob.cA + 4 * prob.cB + 100) * (16 * K + 2) +
              2 * (20 * prob.cA + 4 * prob.cB + 100) := by ring
          omega
        have h2 : 20 * K + 25000010 * (K + 1) + 640 * K ≤ 26000000 * (K + 1) := by
          have hc : 26000000 * (K + 1) = 25000010 * (K + 1) + 999990 * (K + 1) := by ring
          omega
        omega
      have hSumAll : (20 * K + 20 * prob.a + 20) * N + 25000010 * (K + 1) * N + prob.cA * N +
          (2 * prob.cA + 20) * (16 * K + 2) * N + (4 * prob.cB + 30) * N + 640 * K * N +
          20 * N ≤ C_W * N := by
        calc _ = ((20 * K + 20 * prob.a + 20) + 25000010 * (K + 1) + prob.cA +
              (2 * prob.cA + 20) * (16 * K + 2) + (4 * prob.cB + 30) + 640 * K + 20) * N := by ring
          _ ≤ C_W * N := Nat.mul_le_mul_right N hCoeff
      omega
    omega
  · -- Total depth `≤ C_D * lg ^ (4 * prob.a + max prob.dA prob.dB + 3)`
    simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil] at hD4 ⊢
    have hLg3 : lg ^ 3 ≤ lg ^ E := hLgPow 3 (by omega)
    have hLg1 : lg ≤ lg ^ E := by simpa using hLgPow 1 (by omega)
    have h1LeE : 1 ≤ lg ^ E := Nat.one_le_pow E lg hLgPos
    have hD2' : D2 ≤ 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) * lg ^ E :=
      le_trans hD2Le (Nat.mul_le_mul_left _ hLg3)
    have hD1' : D1 ≤ (20 * prob.a + 40) * lg ^ E := by
      calc D1 ≤ 20 * (lg + prob.a + 1) := hD1
        _ ≤ 20 * (lg ^ E + prob.a * lg ^ E + lg ^ E) := by
            have := Nat.mul_le_mul_left prob.a h1LeE; omega
        _ = (20 * prob.a + 40) * lg ^ E := by ring
    have hD3' : D3 ≤ (prob.cA + 1) * lg ^ E :=
      le_trans hD3 (Nat.le_mul_of_pos_right _ h1LeE)
    have hSum : D1 + (3 + D2 + (2 + D3 + (D4 + 1))) ≤ C_D * lg ^ E := by
      dsimp only [C_D]
      have hRest :
          (20 * prob.a + 40) * lg ^ E +
          70010 * (5 * prob.a + 2) * (5 * prob.a + 7) * lg ^ E +
          (prob.cA + 1) * lg ^ E + 16 * (4 * prob.cA + 2 * prob.cB + 30) * lg ^ E + 10 * lg ^ E ≤
          (16 * (4 * prob.cA + 2 * prob.cB + 30) + 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) +
            20 * prob.a + prob.cA + 200) * lg ^ E := by
        have hCoe :
            (20 * prob.a + 40) + 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) + (prob.cA + 1) +
            16 * (4 * prob.cA + 2 * prob.cB + 30) + 10 ≤
            16 * (4 * prob.cA + 2 * prob.cB + 30) + 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) +
              20 * prob.a + prob.cA + 200 := by omega
        calc _ = ((20 * prob.a + 40) + 70010 * (5 * prob.a + 2) * (5 * prob.a + 7) +
              (prob.cA + 1) + 16 * (4 * prob.cA + 2 * prob.cB + 30) + 10) * lg ^ E := by ring
          _ ≤ _ := Nat.mul_le_mul_right (lg ^ E) hCoe
      omega
    omega

end Papers.arxiv_2608_08296
