module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.VerificationIP

import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verification IP Completeness and Exact Length Witnesses (`arXiv:2604.01018`)

Formalizes the completeness construction (`exists_isMaxLengthFeasible_of_forbidden_attractor`),
the exact length-`k` characterization (`exists_isMaxLengthFeasible_obj_eq_iff`), and the concrete
non-vacuity and proper-divisor exclusion witnesses on `figOneBooleanNetwork` from Appendix D.2
and Section 1.1 of Kyungduk Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel
Integer Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Completeness and exact length characterization**:
  `exists_isMaxLengthFeasible_of_forbidden_attractor`, `exists_isMaxLengthFeasible_obj_eq_iff`.
- **Non-vacuity and proper-divisor exclusion witnesses**:
  `figOne_augment_maxLength_period_three_witness`,
  `figOne_augment_not_maxLengthFeasible_period_two`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Appendix D.2 (`\label{appendix:verification}`, lines 2159–2167): exact minimal-period
  completeness and characterization (`exists_isMaxLengthFeasible_of_forbidden_attractor`,
  `exists_isMaxLengthFeasible_obj_eq_iff`).
- Running benchmark example (Section 1.1, lines 627–709, and Table EC.1
  in Appendix D.1, lines 2088–2107):
  `figOne_augment_maxLength_period_three_witness`,
  `figOne_augment_not_maxLengthFeasible_period_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### Completeness Construction and Exact Length Equivalence -/

section Completeness

variable {Gene : Type*} [Fintype Gene] [DecidableEq Gene]

private noncomputable def llpVarsOfExactCycle {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (x : Gene → Bool) (m : ℕ) (T : Fin Tmax) :
    LLPVars N Tmax where
  x i t := if ((N.toBooleanNetwork.controlledUpdate d)^[t.val]) x i then 1 else 0
  y c k :=
    if k.val = 0 then
      if c.1.eval (((N.toBooleanNetwork.controlledUpdate d)^[m - 1]) x) then 1 else 0
    else
      if c.1.eval (((N.toBooleanNetwork.controlledUpdate d)^[k.val - 1]) x) then 1 else 0
  w t := if t = T then 1 else 0
  p := 0

private lemma llpVarsOfExactCycle_stateAt {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (x : Gene → Bool) (m : ℕ) (T : Fin Tmax)
    (t : Fin Tmax) :
    (llpVarsOfExactCycle d x m T).stateAt t =
      ((N.toBooleanNetwork.controlledUpdate d)^[t.val]) x := by
  ext i
  rw [LLPVars.stateAt_apply]
  dsimp only [llpVarsOfExactCycle]
  by_cases h : ((N.toBooleanNetwork.controlledUpdate d)^[t.val]) x i = true
  · simp [h]
  · simp [h]

omit [Fintype Gene] in
private lemma controlledUpdate_prevState_eq {N : CNFBooleanNetwork Gene}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) {x : Gene → Bool}
    (hx : x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d)) (t : ℕ) :
    N.toBooleanNetwork.controlledUpdate d
        (if t = 0 then
          ((N.toBooleanNetwork.controlledUpdate d)^[
            Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x - 1]) x
        else ((N.toBooleanNetwork.controlledUpdate d)^[t - 1]) x) =
      ((N.toBooleanNetwork.controlledUpdate d)^[t]) x := by
  set g := N.toBooleanNetwork.controlledUpdate d
  set m := Function.minimalPeriod g x
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte]
    rw [← Function.iterate_succ_apply' g (m - 1) x, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm_pos, Function.iterate_minimalPeriod, Function.iterate_zero_apply]
  · simp only [ht, ↓reduceIte]
    rw [← Function.iterate_succ_apply' g (t - 1) x, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]

private lemma isLLPFeasible_llpVarsOfExactCycle {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ} (hd : IsControl d) {x : Gene → Bool}
    (hx : x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d))
    (hm : Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax)
    (hy : ∃ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x,
      N.toBooleanNetwork.phenotype y = false) :
    IsLLPFeasible N Tmax d
      (llpVarsOfExactCycle d x (Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x)
        ⟨Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x - 1,
          Nat.sub_one_lt_of_le (Function.minimalPeriod_pos_of_mem_periodicPts hx) hm⟩) := by
  let g := N.toBooleanNetwork.controlledUpdate d
  let m := Function.minimalPeriod g x
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
  let T : Fin Tmax := ⟨m - 1, Nat.sub_one_lt_of_le hm_pos hm⟩
  let sol := llpVarsOfExactCycle d x m T
  have hbin : sol.IsBinary := by
    refine ⟨fun i t ↦ Optimization.isBinary_ite _, fun c k ↦ ?_,
      fun t ↦ Optimization.isBinary_ite _, Optimization.isBinary_zero⟩
    dsimp only [sol, llpVarsOfExactCycle]
    split_ifs <;> simp
  let prev (t : Fin Tmax) : Gene → Bool :=
    if t.val = 0 then (g^[m - 1]) x else (g^[t.val - 1]) x
  have hlit_succ : ∀ c (t : Fin Tmax),
      sol.y c t.succ = if c.1.eval (sol.stateAt t) then 1 else 0 := fun c t ↦ by
    have htne : t.succ.val ≠ 0 := by simp
    dsimp only [sol, llpVarsOfExactCycle]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htne), Fin.val_succ, Nat.add_sub_cancel,
      ← llpVarsOfExactCycle_stateAt d x m T t]
    rfl
  have hy_castSucc : ∀ c (t : Fin Tmax),
      sol.y c t.castSucc = if c.1.eval (prev t) then 1 else 0 := fun c t ↦ by
    dsimp only [sol, llpVarsOfExactCycle, prev, g, m]
    by_cases ht0 : t.val = 0
    · simp [ht0]
    · simp [ht0]
  have hT_wrap : ∀ c, sol.y c 0 = sol.y c T.succ := fun c ↦ by
    dsimp only [sol, llpVarsOfExactCycle]
    have h0 : (0 : Fin (Tmax + 1)).val = 0 := rfl
    have hTne : T.succ.val ≠ 0 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hTne), Fin.val_succ, Nat.add_sub_cancel]
  have hprev_step : ∀ t : Fin Tmax, sol.stateAt t = g (prev t) := fun t ↦ by
    dsimp only [sol]
    rw [llpVarsOfExactCycle_stateAt]
    exact (controlledUpdate_prevState_eq d hx t.val).symm
  have htrans_uncontrolled : ∀ (i : Gene) (t : Fin Tmax),
      sol.stateAt t i = evalCNF (N.posClauses i) (prev t) →
      (∀ c (hc : c ∈ N.posClauses i),
        sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
      1 - ∑ c ∈ (N.posClauses i).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
        sol.x i t := fun i t hst ↦
    (evalCNF_eq_true_iff_llp_transition (hbin.x i t) (prev t)
      (fun c hc ↦ hy_castSucc ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t)).mpr
      (by rwa [← LLPVars.stateAt_apply])
  have hctrl_zero_step : ∀ (j : {j : Gene // j ∈ N.ctrl}) (t : Fin Tmax),
      d j false + d j true = 0 →
      sol.stateAt t j.1 = evalCNF (N.posClauses j.1) (prev t) := fun j t hsum0 ↦ by
    have hd0 : d j false = 0 := by linarith [(hd.binary j false).nonneg, (hd.binary j true).nonneg]
    have hd1 : d j true = 0 := by linarith
    have hj' : j.1 ∈ N.toBooleanNetwork.ctrl := by
      rw [CNFBooleanNetwork.toBooleanNetwork_ctrl]; exact j.2
    rw [hprev_step t]
    exact (BooleanNetwork.controlledUpdate_of_eq_zero hj' hd0 hd1).trans
      (CNFBooleanNetwork.toBooleanNetwork_update N (prev t) j.1)
  have hctrl : IsLLPCtrlConstraints N d sol := by
    refine ⟨fun j t ↦ ?_, fun j c hc t ↦ ?_, fun j t ↦ ?_⟩
    · have hj' : j.1 ∈ N.toBooleanNetwork.ctrl := by
        rw [CNFBooleanNetwork.toBooleanNetwork_ctrl]; exact j.2
      rcases (Optimization.isBinary_iff _).mp (hd.binary j false) with hd0 | hd0
      · rcases (Optimization.isBinary_iff _).mp (hd.binary j true) with hd1 | hd1
        · rw [hd0, hd1, sub_zero]; exact ⟨(hbin.x j.1 t).le_one, (hbin.x j.1 t).nonneg⟩
        · have hx1 : sol.x j.1 t = 1 := LLPVars.stateAt_eq_true_iff.mp (by
            rw [hprev_step t]
            exact BooleanNetwork.controlledUpdate_of_eq_one hd hj' hd1)
          have hd0' : d j false = 0 := hd.eq_zero_of_eq_one hd1
          rw [hx1, hd0', hd1]; constructor <;> norm_num
      · have hx0 : sol.x j.1 t = 0 := (LLPVars.stateAt_eq_false_iff_eq_zero (hbin.x j.1 t)).mp
          (by rw [hprev_step t]; exact BooleanNetwork.controlledUpdate_of_eq_one hd hj' hd0)
        have hd1' : d j true = 0 := hd.eq_zero_of_eq_one hd0
        rw [hx0, hd0, hd1']; constructor <;> norm_num
    · by_cases hsum0 : d j false + d j true = 0
      · rw [hsum0, add_zero]; exact (htrans_uncontrolled j.1 t (hctrl_zero_step j t hsum0)).1 c hc
      · have hsum1 : d j false + d j true = 1 := (hd.sum_isBinary j).eq_one_of_ne_zero hsum0
        linarith [(hbin.x j.1 t).le_one,
          (hbin.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, hc⟩⟩ t.castSucc).nonneg]
    · by_cases hsum0 : d j false + d j true = 0
      · rw [hsum0, sub_zero]; exact (htrans_uncontrolled j.1 t (hctrl_zero_step j t hsum0)).2
      · have hsum1 : d j false + d j true = 1 := (hd.sum_isBinary j).eq_one_of_ne_zero hsum0
        have hsum_nonneg : 0 ≤ ∑ c ∈ (N.posClauses j.1).attach,
            (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨j.1, c.2⟩⟩ t.castSucc) :=
          Finset.sum_nonneg fun c _ ↦ (hbin.y _ _).one_sub.nonneg
        linarith [(hbin.x j.1 t).nonneg]
  have hunc : ∀ i ∉ N.ctrl, ∀ t : Fin Tmax,
      (∀ c (hc : c ∈ N.posClauses i),
        sol.x i t ≤ sol.y ⟨c, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, hc⟩⟩ t.castSucc) ∧
      1 - ∑ c ∈ (N.posClauses i).attach,
          (1 - sol.y ⟨c.1, CNFBooleanNetwork.mem_posClauseSet_iff.mpr ⟨i, c.2⟩⟩ t.castSucc) ≤
        sol.x i t := fun i hi t ↦ htrans_uncontrolled i t (by
    have hi' : i ∉ N.toBooleanNetwork.ctrl := by rwa [CNFBooleanNetwork.toBooleanNetwork_ctrl]
    rw [hprev_step t]
    exact (BooleanNetwork.controlledUpdate_of_not_mem hi').trans
      (CNFBooleanNetwork.toBooleanNetwork_update N (prev t) i))
  have hlit_all := (llp_literal_iff hbin).mpr hlit_succ
  have hw_all : (∑ t : Fin Tmax, sol.w t = 1) ∧
      ∀ c : {c // c ∈ N.posClauseSet}, ∀ t : Fin Tmax, -(1 - sol.w t) ≤
        sol.y c 0 - sol.y c t.succ ∧ sol.y c 0 - sol.y c t.succ ≤ 1 - sol.w t := by
    refine (llp_w_sum_and_wrap_iff hbin.w (fun c t ↦ (hbin.y c t).mem_Icc)).mpr ?_
    refine ⟨T, ⟨by simp [sol, llpVarsOfExactCycle], fun t ht ↦ by
      simp [sol, llpVarsOfExactCycle, ht], hT_wrap⟩, fun T' hT' ↦ ?_⟩
    by_contra hne
    have h0 : sol.w T' = 0 := by simp [sol, llpVarsOfExactCycle, hne]
    linarith [hT'.1]
  have hph_all : (∀ t : Fin Tmax, sol.p ≤ sol.x N.phenGene t) ∧
      1 - ∑ t : Fin Tmax, (1 - sol.x N.phenGene t) ≤ sol.p := by
    refine (llp_ph_iff hbin).mpr ?_
    have hnot_phen : ¬ ∀ y ∈ attractorOrbit g x, N.toBooleanNetwork.phenotype y = true := by
      obtain ⟨y, hy_mem, hy_false⟩ := hy
      intro hall
      have htrue := hall y hy_mem
      rw [hy_false] at htrue
      exact Bool.noConfusion htrue
    have hnot_pg : ¬ ∀ y ∈ attractorOrbit g x, y N.phenGene = true := fun hall ↦
      hnot_phen ((forall_phenGene_eq_true_iff_forall_phenotype_eq_true N d hx).mp hall)
    push Not at hnot_pg
    obtain ⟨z, hz_mem, hz_ne⟩ := hnot_pg
    rw [attractorOrbit_eq_image_Iio] at hz_mem
    obtain ⟨k, hk_lt, rfl⟩ := hz_mem
    have hk_Tmax : k < Tmax := lt_of_lt_of_le hk_lt hm
    let tk : Fin Tmax := ⟨k, hk_Tmax⟩
    have hp0 : sol.p = 0 := rfl
    constructor
    · intro hp1; exfalso; linarith
    · intro hall
      exfalso
      apply hz_ne
      have htk := hall tk
      rwa [llpVarsOfExactCycle_stateAt] at htk
  exact ⟨hctrl, fun i hi c hc t ↦ (hunc i hi t).1 c hc, fun i hi t ↦ (hunc i hi t).2,
    hlit_all.1, hlit_all.2.1, hlit_all.2.2, hw_all.1, hw_all.2, hph_all.1, hph_all.2, hbin⟩

private noncomputable def maxLengthVarsOfExactCycle {N : CNFBooleanNetwork Gene} {Tmax : ℕ}
    (d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ) (x : Gene → Bool) (m : ℕ) (T : Fin Tmax) :
    MaxLengthVars N Tmax :=
  let sol := llpVarsOfExactCycle d x m T
  { d := d
    sol := sol
    q := fun t ↦ if t.val < T.val then 1 else 0
    delta := fun i t ↦
      if sol.stateAt t i = sol.stateAt ⟨0, Nat.zero_lt_of_lt t.isLt⟩ i then 0 else 1 }

private lemma isBinary_ite_zero_one (P : Prop) [Decidable P] :
    Optimization.IsBinary (if P then (0 : ℝ) else 1) := by
  split_ifs
  · exact Optimization.isBinary_zero
  · exact Optimization.isBinary_one

private lemma ite_delta_satisfies_bounds {a b : ℝ} (ha : Optimization.IsBinary a)
    (hb : Optimization.IsBinary b) :
    (a - b ≤ (if decide (a = 1) = decide (b = 1) then (0 : ℝ) else 1) ∧
        b - a ≤ (if decide (a = 1) = decide (b = 1) then (0 : ℝ) else 1)) ∧
      ((if decide (a = 1) = decide (b = 1) then (0 : ℝ) else 1) ≤ a + b ∧
        (if decide (a = 1) = decide (b = 1) then (0 : ℝ) else 1) ≤ 2 - a - b) := by
  rcases (Optimization.isBinary_iff _).mp ha with rfl | rfl <;>
    rcases (Optimization.isBinary_iff _).mp hb with rfl | rfl <;>
    simp <;> norm_num

/-- Completeness of the verification IP: any valid control `d` of size at most `targetSizeMax`
admitting a forbidden periodic point `x` of minimal period at most `Tmax` yields a feasible
verification IP solution `v` with `v.d = d`, `v.sol.w ⟨minimalPeriod _ x - 1, _⟩ = 1`, and
objective `maxLengthObj v = minimalPeriod _ x`. -/
theorem exists_isMaxLengthFeasible_of_forbidden_attractor {N : CNFBooleanNetwork Gene}
    {Tmax targetSizeMax : ℕ} {d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ}
    (hd : IsControl d) (hsize : controlSize d ≤ (targetSizeMax : ℝ))
    {x : Gene → Bool}
    (hx : x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d))
    (hm : Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x ≤ Tmax)
    (hy : ∃ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x,
      N.toBooleanNetwork.phenotype y = false) :
    ∃ v : MaxLengthVars N Tmax,
      IsMaxLengthFeasible N Tmax targetSizeMax v ∧
        v.d = d ∧
        v.sol.w ⟨Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x - 1,
          Nat.sub_one_lt_of_le (Function.minimalPeriod_pos_of_mem_periodicPts hx) hm⟩ = 1 ∧
        maxLengthObj v =
          (Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x : ℝ) := by
  let g := N.toBooleanNetwork.controlledUpdate d
  let m := Function.minimalPeriod g x
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
  let T : Fin Tmax := ⟨m - 1, Nat.sub_one_lt_of_le hm_pos hm⟩
  let v := maxLengthVarsOfExactCycle d x m T
  have hllp : IsLLPFeasible N Tmax d v.sol := isLLPFeasible_llpVarsOfExactCycle hd hx hm hy
  have hwT : v.sol.w T = 1 := by simp [v, maxLengthVarsOfExactCycle, llpVarsOfExactCycle]
  have hw0 : ∀ r : Fin Tmax, r ≠ T → v.sol.w r = 0 := fun r hr ↦ by
    simp [v, maxLengthVarsOfExactCycle, llpVarsOfExactCycle, hr]
  have hq : ∀ t : Fin (Tmax - 1),
      v.q t = ∑ r : Fin Tmax, if t.val < r.val then v.sol.w r else 0 := fun t ↦ by
    rw [Finset.sum_eq_single T]
    · dsimp only [v, maxLengthVarsOfExactCycle, llpVarsOfExactCycle]
      simp
    · intro r _ hr
      simp [hw0 r hr]
    · intro hmem
      exact absurd (Finset.mem_univ T) hmem
  have hdelta_lb : ∀ i (t : Fin Tmax),
      v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ≤ v.delta i t ∧
        v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ - v.sol.x i t ≤ v.delta i t := by
    intro i t
    dsimp only [v, maxLengthVarsOfExactCycle]
    rw [LLPVars.stateAt_apply, LLPVars.stateAt_apply]
    exact (ite_delta_satisfies_bounds (hllp.isBinary.x i t)
      (hllp.isBinary.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩)).1
  have hdelta_ub : ∀ i (t : Fin Tmax),
      v.delta i t ≤ v.sol.x i t + v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ ∧
        v.delta i t ≤ 2 - v.sol.x i t - v.sol.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩ := by
    intro i t
    dsimp only [v, maxLengthVarsOfExactCycle]
    rw [LLPVars.stateAt_apply, LLPVars.stateAt_apply]
    exact (ite_delta_satisfies_bounds (hllp.isBinary.x i t)
      (hllp.isBinary.x i ⟨0, Nat.zero_lt_of_lt t.isLt⟩)).2
  have hsub : ∀ (t : Fin Tmax) (ht : 0 < t.val),
      v.q ⟨t.val - 1, by omega⟩ ≤ ∑ i : Gene, v.delta i t := by
    intro t ht
    have hdelta_nonneg : ∀ i : Gene, 0 ≤ v.delta i t := fun i ↦ by
      dsimp only [v, maxLengthVarsOfExactCycle]
      exact (isBinary_ite_zero_one _).nonneg
    by_cases hlt : t.val - 1 < T.val
    · have htm : t.val < m := by change t.val - 1 < m - 1 at hlt; omega
      have hne_state :
          (llpVarsOfExactCycle d x m T).stateAt t ≠
            (llpVarsOfExactCycle d x m T).stateAt ⟨0, Nat.zero_lt_of_lt t.isLt⟩ := by
        rw [llpVarsOfExactCycle_stateAt, llpVarsOfExactCycle_stateAt]
        exact Function.iterate_injOn_Iio_minimalPeriod.ne htm hm_pos ht.ne'
      have hex_i : ∃ i : Gene,
          (llpVarsOfExactCycle d x m T).stateAt t i ≠
            (llpVarsOfExactCycle d x m T).stateAt ⟨0, Nat.zero_lt_of_lt t.isLt⟩ i := by
        by_contra hall
        push Not at hall
        exact hne_state (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hdi₀ : v.delta i₀ t = 1 := by
        dsimp only [v, maxLengthVarsOfExactCycle]
        simp [hi₀]
      have hq_val : v.q ⟨t.val - 1, by omega⟩ = 1 := by
        dsimp only [v, maxLengthVarsOfExactCycle]
        simp [hlt]
      have hsingle := Finset.single_le_sum (fun i _ ↦ hdelta_nonneg i) (Finset.mem_univ i₀)
      linarith
    · have hq_val : v.q ⟨t.val - 1, by omega⟩ = 0 := by
        dsimp only [v, maxLengthVarsOfExactCycle]
        simp [hlt]
      rw [hq_val]
      exact Finset.sum_nonneg fun i _ ↦ hdelta_nonneg i
  have hbin : v.IsBinary := by
    refine ⟨hd.1, hllp.isBinary, fun t ↦ Optimization.isBinary_ite _, fun i t ↦ ?_⟩
    dsimp only [v, maxLengthVarsOfExactCycle]
    exact isBinary_ite_zero_one _
  have hfeas : IsMaxLengthFeasible N Tmax targetSizeMax v :=
    ⟨hllp, hd, rfl, hsize, hq, hdelta_lb, hdelta_ub, hsub, hbin⟩
  have hobj : maxLengthObj v = (m : ℝ) := by
    rw [maxLengthObj_apply, Finset.sum_eq_single T]
    · rw [hwT, mul_one]
      change ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ)
      rw [Nat.cast_sub hm_pos]
      ring
    · intro t _ ht
      rw [hw0 t ht, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ T) hmem
  exact ⟨v, hfeas, rfl, hwT, hobj⟩

/-- Exact length-`k` characterization: the verification IP has a feasible solution of objective
value `k` if and only if `0 < k ≤ Tmax` and there exists a valid control of size at most
`targetSizeMax` admitting a forbidden attractor of exact minimal period `k`. -/
theorem exists_isMaxLengthFeasible_obj_eq_iff {N : CNFBooleanNetwork Gene}
    (Tmax targetSizeMax k : ℕ) :
    (∃ v : MaxLengthVars N Tmax,
        IsMaxLengthFeasible N Tmax targetSizeMax v ∧ maxLengthObj v = (k : ℝ)) ↔
      0 < k ∧ k ≤ Tmax ∧
        ∃ d : {j : Gene // j ∈ N.ctrl} → Bool → ℝ,
          IsControl d ∧ controlSize d ≤ (targetSizeMax : ℝ) ∧
          ∃ x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d),
            Function.minimalPeriod (N.toBooleanNetwork.controlledUpdate d) x = k ∧
            ∃ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x,
              N.toBooleanNetwork.phenotype y = false := by
  constructor
  · rintro ⟨v, hv, hobj⟩
    obtain ⟨T, ⟨hT1, _⟩, _⟩ := (llp_w_sum_and_wrap_iff hv.llp.isBinary.w
      (fun c t ↦ (hv.llp.isBinary.y c t).mem_Icc)).mp
        ⟨hv.llp.base.2.2.2.2.2.1, hv.llp.base.2.2.2.2.2.2.1⟩
    obtain ⟨hx₀, hmin, hy, hobjT⟩ := isMaxLengthFeasible_exact_minimalPeriod hv hT1
    have hk : T.val + 1 = k := by
      have hcast : ((T.val + 1 : ℕ) : ℝ) = (k : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_injective hcast
    exact ⟨hk ▸ Nat.succ_pos T.val, hk ▸ T.isLt, v.d, hv.ctrl, hv.controlSize_le,
      v.sol.stateAt ⟨0, Nat.zero_lt_of_lt T.isLt⟩, hx₀, hmin.trans hk, hy⟩
  · rintro ⟨_, hk_le, d, hd, hsize, x, hx, hmin, hy⟩
    obtain ⟨v, hfeas, _, _, hobj⟩ :=
      exists_isMaxLengthFeasible_of_forbidden_attractor hd hsize hx (hmin ▸ hk_le) hy
    exact ⟨v, hfeas, hmin ▸ hobj⟩

end Completeness

/-! ### Non-Vacuity and Proper-Divisor Exclusion Witnesses -/

section Examples

private def figOneAugmentCycle0 : Option (Fin 3) → Bool
  | none => true
  | some 0 => true
  | some 1 => false
  | some 2 => true

private def figOneAugmentCycle1 : Option (Fin 3) → Bool
  | none => false
  | some 0 => true
  | some 1 => true
  | some 2 => true

private def figOneAugmentCycle2 : Option (Fin 3) → Bool
  | none => true
  | some 0 => false
  | some 1 => true
  | some 2 => true

private lemma figOne_augment_zeroControl_update_none (z : Option (Fin 3) → Bool) :
    (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate
        zeroControl z none =
      figOneBooleanNetwork.phenotype (z ∘ Option.some) := by
  rw [BooleanNetwork.controlledUpdate_zeroControl, CNFBooleanNetwork.toBooleanNetwork_update]
  exact evalCNF_cnfOfBoolFun figOneBooleanNetwork.phenotype z

private lemma figOne_augment_zeroControl_update_some (z : Option (Fin 3) → Bool) (i : Fin 3) :
    (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate
        zeroControl z (some i) =
      figOneBooleanNetwork.update (z ∘ Option.some) i := by
  rw [BooleanNetwork.controlledUpdate_zeroControl]
  exact augmentWithPhenGene_toBooleanNetwork_update figOneBooleanNetwork z i

/-- Non-vacuity witness on `figOneBooleanNetwork`: at `Tmax = 4` and `targetSizeMax = 1`, the
verification IP over `augmentWithPhenGene figOneBooleanNetwork` admits a feasible solution under
`zeroControl` selecting the forbidden period-3 attractor `{(101), (111), (011)}` with exact
minimal period `3` and objective value `3`. -/
theorem figOne_augment_maxLength_period_three_witness :
    ∃ v : MaxLengthVars (augmentWithPhenGene figOneBooleanNetwork) 4,
      IsMaxLengthFeasible (augmentWithPhenGene figOneBooleanNetwork) 4 1 v ∧
        v.d = zeroControl ∧
        v.sol.w ⟨2, by decide⟩ = 1 ∧
        maxLengthObj v = 3 ∧
        Function.minimalPeriod
            ((augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate v.d)
            (v.sol.stateAt ⟨0, by decide⟩) = 3 := by
  let g :=
    (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate zeroControl
  have hg01 : g figOneAugmentCycle0 = figOneAugmentCycle1 := by
    ext (_ | i)
    · dsimp only [g]; rw [figOne_augment_zeroControl_update_none]; rfl
    · dsimp only [g]; rw [figOne_augment_zeroControl_update_some]; fin_cases i <;> rfl
  have hg12 : g figOneAugmentCycle1 = figOneAugmentCycle2 := by
    ext (_ | i)
    · dsimp only [g]; rw [figOne_augment_zeroControl_update_none]; rfl
    · dsimp only [g]; rw [figOne_augment_zeroControl_update_some]; fin_cases i <;> rfl
  have hg20 : g figOneAugmentCycle2 = figOneAugmentCycle0 := by
    ext (_ | i)
    · dsimp only [g]; rw [figOne_augment_zeroControl_update_none]; rfl
    · dsimp only [g]; rw [figOne_augment_zeroControl_update_some]; fin_cases i <;> rfl
  have hper3 : Function.IsPeriodicPt g 3 figOneAugmentCycle0 := by
    change g (g (g figOneAugmentCycle0)) = figOneAugmentCycle0
    rw [hg01, hg12, hg20]
  have hx0_per : figOneAugmentCycle0 ∈ Function.periodicPts g := ⟨3, by decide, hper3⟩
  have hne1 : g figOneAugmentCycle0 ≠ figOneAugmentCycle0 := by
    intro heq
    have h1 := congrFun heq (some 1)
    rw [hg01] at h1
    exact Bool.noConfusion h1
  have hmin3 : Function.minimalPeriod g figOneAugmentCycle0 = 3 := by
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper3
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hx0_per
    have hle := Function.IsPeriodicPt.minimalPeriod_le (by decide : 0 < 3) hper3
    have hm1 : Function.minimalPeriod g figOneAugmentCycle0 ≠ 1 := fun h1 ↦
      hne1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    have hm2 : Function.minimalPeriod g figOneAugmentCycle0 ≠ 2 := fun h2 ↦ by
      rw [h2] at hdvd; norm_num at hdvd
    omega
  have hsize : controlSize
      (zeroControl :
        {j : Option (Fin 3) // j ∈ (augmentWithPhenGene figOneBooleanNetwork).ctrl} →
          Bool → ℝ) ≤ ((1 : ℕ) : ℝ) := by
    rw [controlSize_zeroControl]; norm_num
  have hy : ∃ y ∈ attractorOrbit g figOneAugmentCycle0,
      (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.phenotype y = false := by
    refine ⟨figOneAugmentCycle0, mem_attractorOrbit_self hx0_per, ?_⟩
    rw [augmentWithPhenGene_toBooleanNetwork_phenotype]
    rfl
  obtain ⟨v, hfeas, hd_eq, hw_eq, hobj⟩ :=
    exists_isMaxLengthFeasible_of_forbidden_attractor (Tmax := 4) (targetSizeMax := 1)
      isControl_zeroControl hsize hx0_per
      (by change Function.minimalPeriod g figOneAugmentCycle0 ≤ 4; rw [hmin3]; decide) hy
  have hw2 : v.sol.w ⟨2, by decide⟩ = 1 := by
    convert hw_eq using 2
    ext
    change 2 = Function.minimalPeriod g figOneAugmentCycle0 - 1
    rw [hmin3]
  obtain ⟨_, hmin_v, _, _⟩ := isMaxLengthFeasible_exact_minimalPeriod hfeas hw2
  refine ⟨v, hfeas, hd_eq, hw2, ?_, ?_⟩
  · change maxLengthObj v = (Function.minimalPeriod g figOneAugmentCycle0 : ℝ) at hobj
    rw [hmin3] at hobj
    simpa using hobj
  · simpa using hmin_v

/-- Proper-divisor exclusion witness on `figOneBooleanNetwork`: at `Tmax = 4` and
`targetSizeMax = 0`, no feasible verification IP solution over
`augmentWithPhenGene figOneBooleanNetwork` can select length `2` (`v.sol.w ⟨1, _⟩ = 1`), even
though the fixed point `(000)` has period `1 ∣ 2`. -/
theorem figOne_augment_not_maxLengthFeasible_period_two :
    ¬ ∃ v : MaxLengthVars (augmentWithPhenGene figOneBooleanNetwork) 4,
      IsMaxLengthFeasible (augmentWithPhenGene figOneBooleanNetwork) 4 0 v ∧
        v.sol.w ⟨1, by decide⟩ = 1 := by
  rintro ⟨v, hfeas, hw1⟩
  have hzero : v.d = zeroControl := by
    ext j k
    have hle : controlSize v.d ≤ 0 := by simpa using hfeas.controlSize_le
    have hnonneg :
        ∀ i : {j : Option (Fin 3) // j ∈ (augmentWithPhenGene figOneBooleanNetwork).ctrl},
          0 ≤ v.d i false + v.d i true := fun i ↦
      add_nonneg (hfeas.ctrl.binary i false).nonneg (hfeas.ctrl.binary i true).nonneg
    have hnonneg_j := hnonneg j
    have hsingle := Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j)
    rw [controlSize_apply] at hle
    have hsum0 : v.d j false + v.d j true = 0 := by linarith
    rw [zeroControl_apply]
    cases k <;> linarith [(hfeas.ctrl.binary j false).nonneg, (hfeas.ctrl.binary j true).nonneg]
  obtain ⟨_, hmin2, _, _⟩ := isMaxLengthFeasible_exact_minimalPeriod hfeas hw1
  let g :=
    (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate zeroControl
  have hgd :
      (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate v.d = g := by
    rw [hzero]; rfl
  let x := v.sol.stateAt ⟨0, by decide⟩
  have hx_per2 : g (g x) = x := by
    have hper := Function.isPeriodicPt_minimalPeriod
      ((augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork.controlledUpdate v.d) x
    rw [hmin2, hgd] at hper
    exact hper
  have hx_ne1 : g x ≠ x := fun hfix ↦ by
    have hmin1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (show Function.IsFixedPt g x from hfix)
    have hmin2' : Function.minimalPeriod g x = 2 := by
      rw [← hgd]
      exact hmin2
    omega
  have ha2 : figOneBooleanNetwork.update (figOneBooleanNetwork.update (x ∘ Option.some)) =
      x ∘ Option.some := by
    ext i
    have h2 := congrFun hx_per2 (some i)
    dsimp only [g] at h2
    rw [figOne_augment_zeroControl_update_some] at h2
    have hcomp : (g x ∘ Option.some) = figOneBooleanNetwork.update (x ∘ Option.some) := by
      ext j; exact figOne_augment_zeroControl_update_some x j
    change figOneBooleanNetwork.update (g x ∘ Option.some) i = (x ∘ Option.some) i at h2
    rwa [hcomp] at h2
  let a := x ∘ Option.some
  have ha_false : a 0 = false ∧ a 1 = false ∧ a 2 = false := by
    have ha_vec : a = ![a 0, a 1, a 2] := by ext j; fin_cases j <;> rfl
    have ha2' : figOneBooleanNetwork.update (figOneBooleanNetwork.update ![a 0, a 1, a 2]) =
        ![a 0, a 1, a 2] := by
      simpa [← ha_vec] using ha2
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2
    · exact ⟨rfl, rfl, rfl⟩
    all_goals
      exfalso
      rw [h0, h1, h2] at ha2'
      exact absurd ha2' (by decide)
  apply hx_ne1
  ext (_ | i)
  · have hnone1 : x none = figOneBooleanNetwork.phenotype (figOneBooleanNetwork.update a) := by
      have h2 := congrFun hx_per2 none
      dsimp only [g] at h2
      rw [figOne_augment_zeroControl_update_none] at h2
      have hcomp : (g x ∘ Option.some) = figOneBooleanNetwork.update a := by
        ext j; exact figOne_augment_zeroControl_update_some x j
      change figOneBooleanNetwork.phenotype (g x ∘ Option.some) = x none at h2
      rw [hcomp] at h2
      exact h2.symm
    have hnone2 : g x none = figOneBooleanNetwork.phenotype a :=
      figOne_augment_zeroControl_update_none x
    have ha_eq : a = fun _ ↦ false := by
      ext j; fin_cases j <;> [exact ha_false.1; exact ha_false.2.1; exact ha_false.2.2]
    rw [hnone2, hnone1, ha_eq]
    rfl
  · dsimp only [g]
    rw [figOne_augment_zeroControl_update_some]
    have ha_eq : a = fun _ ↦ false := by
      ext j; fin_cases j <;> [exact ha_false.1; exact ha_false.2.1; exact ha_false.2.2]
    change figOneBooleanNetwork.update a i = a i
    rw [ha_eq]
    fin_cases i <;> rfl

end Examples

end Papers.arxiv_2604_01018
