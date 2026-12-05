module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.CyclicIso

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# O(n log n) Algorithms for Linear and Cyclic Min-Sum Connectivity Maintenance (Corollaries 1 & 2)

This module combines the linear-time reductions of Sections 3–4 (`Cyclic.lean`, `Linear.lean`) with
the unconditional `O(n log n)` linear and cyclic `L₁` isotonic regression solvers
(`IsotonicAlgo.lean`, `CyclicIso.lean`) to prove Corollaries 1 and 2 of `arXiv:2608.22219`
completely under standard Lean axioms.

## Main definitions

* `linearMinSumSpreadingM`, `linearMinSumConnectivityM`: `O(n log n)` Real-RAM solvers for linear
  min-sum Points-Spreading and Connectivity-Maintenance.
* `cyclicMinSumSpreadingM`, `cyclicMinSumConnectivityM`: `O(n log n)` Real-RAM solvers for cyclic
  min-sum Points-Spreading and Connectivity-Maintenance.

## Main results

* `cor_linear_min_sum_connectivity_nlogn` (**Corollary 2**): linear min-sum Connectivity-Maintenance
  is solvable in `O(n log n)` Real-RAM operations.
* `cor_cyclic_min_sum_connectivity_nlogn` (**Corollary 1**): cyclic min-sum Connectivity-Maintenance
  is solvable in `O(n log n)` Real-RAM operations.
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-! ### Corollary 2: O(n log n) Linear Min-Sum Points-Spreading and Connectivity-Maintenance -/

/-- `O(n log n)` Real-RAM solver for linear min-sum Points-Spreading via reduction to `linearIsoM`
on `a_i = p_i - i * r`. -/
def linearMinSumSpreadingM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) : FreeM RealRAMOp (Fin n → ℝ) := do
  let a ← mapFinM n fun i ↦ do
    let ir ← RealRAMOp.doMul (i.1 : ℝ) r
    RealRAMOp.doSub (P i) ir
  let z ← linearIsoM a
  mapFinM n fun i ↦ do
    let ir ← RealRAMOp.doMul (i.1 : ℝ) r
    RealRAMOp.doAdd (z i) ir

/-- Evaluation formula for `linearMinSumSpreadingM`. -/
theorem eval_linearMinSumSpreadingM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) :
    (linearMinSumSpreadingM P r).eval RealRAMOp.honest =
      fun i ↦ ((linearIsoM (fun j : Fin n ↦ P j - (j.1 : ℝ) * r)).eval RealRAMOp.honest) i +
        (i.1 : ℝ) * r := by
  unfold linearMinSumSpreadingM
  rw [FreeM.eval_bind, eval_mapFinM, FreeM.eval_bind, eval_mapFinM]
  have ha : (fun i : Fin n ↦
      (do
        let ir ← RealRAMOp.doMul (i.1 : ℝ) r
        RealRAMOp.doSub (P i) ir).eval RealRAMOp.honest) =
      fun j : Fin n ↦ P j - (j.1 : ℝ) * r := by
    ext i
    rw [FreeM.eval_bind, RealRAMOp.eval_doMul, RealRAMOp.eval_doSub]
  rw [ha]
  ext i
  rw [FreeM.eval_bind, RealRAMOp.eval_doMul, RealRAMOp.eval_doAdd]

/-- Operation count of `linearMinSumSpreadingM`: `≤ n * (7 + 4 * Nat.log 2 (n + 2))`. -/
theorem count_linearMinSumSpreadingM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) :
    (linearMinSumSpreadingM P r).countQueries RealRAMOp.honest ≤
      n * (7 + 4 * Nat.log 2 (n + 2)) := by
  unfold linearMinSumSpreadingM
  rw [FreeM.countQueries_bind, count_mapFinM, FreeM.countQueries_bind, count_mapFinM]
  have h1 : ∀ i : Fin n,
      (do let ir ← RealRAMOp.doMul (i.1 : ℝ) r; RealRAMOp.doSub (P i) ir).countQueries
        RealRAMOp.honest = 2 := by
    intro i
    rw [FreeM.countQueries_bind, RealRAMOp.count_doMul, RealRAMOp.count_doSub]
  have h2 : ∀ z : Fin n → ℝ, ∀ i : Fin n,
      (do let ir ← RealRAMOp.doMul (i.1 : ℝ) r; RealRAMOp.doAdd (z i) ir).countQueries
        RealRAMOp.honest = 2 := by
    intro z i
    rw [FreeM.countQueries_bind, RealRAMOp.count_doMul, RealRAMOp.count_doAdd]
  simp_rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hiso := count_linearIsoM ((mapFinM n fun i ↦ do
    let ir ← RealRAMOp.doMul (i.1 : ℝ) r; RealRAMOp.doSub (P i) ir).eval RealRAMOp.honest)
  have hmul : n * (7 + 4 * Nat.log 2 (n + 2)) =
      n * 2 + n * (3 + 4 * Nat.log 2 (n + 2)) + n * 2 := by ring
  omega

/-- Feasibility and exact optimality of `linearMinSumSpreadingM` for linear min-sum
Points-Spreading. -/
theorem linearMinSumSpreadingM_spec {n : ℕ} {P : Fin n → ℝ} (hP : Monotone P)
    {r : ℝ} (hr : 0 < r) :
    let Q := (linearMinSumSpreadingM P r).eval RealRAMOp.honest
    IsOrderedLineSpreadFeasible r Q ∧ lineCostOne P Q = optLineSpread .minSum P r := by
  dsimp only
  set a : Fin n → ℝ := fun j ↦ P j - (j.1 : ℝ) * r
  set z : Fin n → ℝ := (linearIsoM a).eval RealRAMOp.honest
  set Q : Fin n → ℝ := (linearMinSumSpreadingM P r).eval RealRAMOp.honest
  have hQ_eq : ∀ i : Fin n, Q i = z i + (i.1 : ℝ) * r := fun i ↦ by
    simpa only [Q, z, a] using congrFun (eval_linearMinSumSpreadingM P r) i
  have hz_mono : Monotone z := linearIsoM_monotone a
  have hQ_gaps : ∀ i : Fin (n - 1), r ≤ lineGap Q i := by
    intro i
    rw [lineGap_eq, hQ_eq, hQ_eq]
    have hle : z ⟨i.1, by omega⟩ ≤ z ⟨i.1 + 1, by omega⟩ :=
      hz_mono (by simp only [Fin.mk_le_mk]; omega)
    push_cast
    linarith
  have hQ_feas : IsOrderedLineSpreadFeasible r Q :=
    isOrderedLineSpreadFeasible_iff.mpr
      ⟨monotone_of_lineGap_nonneg fun i ↦ le_trans hr.le (hQ_gaps i), hQ_gaps⟩
  have hcost_Q : lineCostOne P Q = lineCostOne a z := by
    rw [lineCostOne_eq_sum_abs, lineCostOne_eq_sum_abs]
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ_eq i]
    dsimp only [a]
    congr 1
    ring
  have hge : optLineSpread .minSum P r ≤ lineCostOne P Q := by
    have h := optLineSpread_le .minSum (P := P) hQ_feas.to_feasible
    rwa [lineCost_minSum] at h
  refine ⟨hQ_feas, le_antisymm ?_ hge⟩
  rw [optLineSpread_eq_ordered .minSum hP r]
  apply le_csInf
  · exact ⟨lineCost .minSum P Q, Q, hQ_feas, rfl⟩
  · rintro _ ⟨Q', hQ', rfl⟩
    rw [lineCost_minSum, hcost_Q]
    let y : Fin n → ℝ := fun i ↦ Q' i - (i.1 : ℝ) * r
    have hy_mono : Monotone y := by
      apply monotone_of_lineGap_nonneg
      intro i
      rw [lineGap_eq]
      dsimp only [y]
      have hgap := (isOrderedLineSpreadFeasible_iff.mp hQ').2 i
      rw [lineGap_eq] at hgap
      push_cast
      linarith
    have hcost_Q' : lineCostOne P Q' = lineCostOne a y := by
      rw [lineCostOne_eq_sum_abs, lineCostOne_eq_sum_abs]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [a, y]
      congr 1
      ring
    rw [hcost_Q']
    exact linearIsoM_optimal a hy_mono

/-- `O(n log n)` Real-RAM solver for linear min-sum Connectivity-Maintenance (**Corollary 2**),
composing `lineTransformM`, `linearMinSumSpreadingM`, and `lineRecoverM`. -/
def linearMinSumConnectivityM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) : FreeM RealRAMOp (Fin n → ℝ) := do
  let (M, P') ← lineTransformM P r
  let Q'' ← linearMinSumSpreadingM P' r
  lineRecoverM M r Q''

/-- Operation count of `linearMinSumConnectivityM`:
`≤ n * (18 + 4 * Nat.log 2 (n + 2)) + 5`. -/
theorem count_linearMinSumConnectivityM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) :
    (linearMinSumConnectivityM P r).countQueries RealRAMOp.honest ≤
      n * (18 + 4 * Nat.log 2 (n + 2)) + 5 := by
  unfold linearMinSumConnectivityM
  rw [FreeM.countQueries_bind, FreeM.countQueries_bind]
  have h1 := count_lineTransformM P r
  have h2 := count_linearMinSumSpreadingM
    ((lineTransformM P r).eval RealRAMOp.honest).2 r
  have h3 := count_lineRecoverM
    ((lineTransformM P r).eval RealRAMOp.honest).1 r
    ((linearMinSumSpreadingM ((lineTransformM P r).eval RealRAMOp.honest).2 r).eval
      RealRAMOp.honest)
  have hmul : n * (18 + 4 * Nat.log 2 (n + 2)) + 5 =
      (8 * n + 3) + n * (7 + 4 * Nat.log 2 (n + 2)) + (3 * n + 2) := by ring
  omega

/-- **Corollary 2** (Section 4):
the linear version of min-sum Connectivity-Maintenance is solvable in `O(n log n)` Real-RAM
operations (`≤ n * (18 + 4 * Nat.log 2 (n + 2)) + 5`), returning an order-preserving optimal
solution `Q` with `lineCostOne P Q = optLineConn .minSum P r`. -/
theorem cor_linear_min_sum_connectivity_nlogn {n : ℕ} {P : Fin n → ℝ} (hP : Monotone P)
    {r : ℝ} (hr : 0 < r) :
    let Q := (linearMinSumConnectivityM P r).eval RealRAMOp.honest
    IsOrderedLineConnFeasible r Q ∧ IsLineConnFeasible r Q ∧
      lineCostOne P Q = optLineConn .minSum P r ∧
      (linearMinSumConnectivityM P r).countQueries RealRAMOp.honest ≤
        n * (18 + 4 * Nat.log 2 (n + 2)) + 5 := by
  dsimp only
  set M := lineScaleM P r
  set P' := lineTransform M r P
  set Q'' := (linearMinSumSpreadingM P' r).eval RealRAMOp.honest
  set Q := lineRecover M r Q''
  have hQ_eval : (linearMinSumConnectivityM P r).eval RealRAMOp.honest = Q := by
    unfold linearMinSumConnectivityM
    rw [FreeM.eval_bind, eval_lineTransformM, FreeM.eval_bind, eval_lineRecoverM]
  rw [hQ_eval]
  have hM_eq : M = indLineScaleM P (fun _ ↦ r) := by
    dsimp only [M]
    rw [lineScaleM_eq, indLineScaleM_eq]
    split_ifs with h
    · congr 2
      apply Finset.sup'_congr
      · rfl
      · intro i _
        rw [consecThreshold_const]
    · rfl
  have hM2 : 2 ≤ M := two_le_lineScaleM P r
  have hM1 : 0 < M - 1 := lineScaleM_sub_one_pos P r
  have hMgt1 : 1 < M := by linarith
  have htr : P' = indLineTransform (indLineScaleM P (fun _ ↦ r)) (fun _ ↦ r) P := by
    rw [← hM_eq]
    exact lineTransform_eq_indLineTransform M r P
  obtain ⟨hP'_mono, hP'_gaps⟩ :=
    indLineTransform_monotone_and_gaps hP (r := fun _ ↦ r) (fun _ ↦ hr)
  rw [← htr] at hP'_mono hP'_gaps
  rw [← hM_eq] at hP'_gaps
  obtain ⟨hQ''_feas, hQ''_opt⟩ := linearMinSumSpreadingM_spec hP'_mono hr
  have hQ''_ind : IsIndLineSpreadFeasible (fun _ ↦ r) Q'' := by
    rw [isIndLineSpreadFeasible_iff]
    obtain ⟨hm, hg⟩ := isOrderedLineSpreadFeasible_iff.mp hQ''_feas
    exact ⟨hm, fun i ↦ by rw [consecThreshold_const]; exact hg i⟩
  have hQ''_ind_opt : ∀ R : Fin n → ℝ, IsIndLineSpreadFeasible (fun _ ↦ r) R →
      lineCost .minSum P' Q'' ≤ lineCost .minSum P' R := by
    intro R hR
    rw [lineCost_minSum, hQ''_opt,
      optLineSpread_eq_optIndLineSpread_const .minSum hP'_mono r]
    exact optIndLineSpread_le .minSum (P := P') hR
  have hK_ge : 1 ≤ M / (M - 1) := by
    rw [one_le_div hM1]
    linarith
  have hQ''_upper : ∀ i : Fin (n - 1), lineGap Q'' i ≤ (M / (M - 1)) * r := by
    intro i
    have h := indLineSpread_gap_le_of_minCostOne .minSum hK_ge (r := fun _ ↦ r) (fun _ ↦ hr)
      (fun j ↦ (hP'_gaps j).2) hQ''_ind hQ''_ind_opt
      (fun R _ heq ↦ by simpa only [lineCost_minSum] using heq.symm.le) i
    rwa [consecThreshold_const] at h
  have hQ_gap_bounds : ∀ i : Fin (n - 1), 0 ≤ lineGap Q i ∧ lineGap Q i ≤ r := by
    intro i
    have hrec : Q = indLineRecover M (fun _ ↦ r) Q'' := lineRecover_eq_indLineRecover M r Q''
    rw [hrec, lineGap_indLineRecover, consecThreshold_const]
    have hlo := (isOrderedLineSpreadFeasible_iff.mp hQ''_feas).2 i
    have hhi := hQ''_upper i
    have hmul_hi : (M - 1) * lineGap Q'' i ≤ M * r := by
      have := mul_le_mul_of_nonneg_left hhi hM1.le
      have heq : (M - 1) * (M / (M - 1) * r) = M * r := by field_simp [hM1.ne']
      linarith
    have hmul_lo : (M - 1) * r ≤ (M - 1) * lineGap Q'' i :=
      mul_le_mul_of_nonneg_left hlo hM1.le
    constructor <;> linarith
  have hQ_feas : IsOrderedLineConnFeasible r Q :=
    isOrderedLineConnFeasible_iff.mpr
      ⟨monotone_of_lineGap_nonneg fun i ↦ (hQ_gap_bounds i).1, fun i ↦ (hQ_gap_bounds i).2⟩
  have hcost_eq : lineCostOne P Q = (M - 1) * lineCostOne P' Q'' := by
    have hrec : Q = indLineRecover M (fun _ ↦ r) Q'' := lineRecover_eq_indLineRecover M r Q''
    have htrM : P' = indLineTransform M (fun _ ↦ r) P := lineTransform_eq_indLineTransform M r P
    have hscale := lineCost_scale .minSum hM1.le (P := P) (Q := Q) (P' := P') (Q' := Q'') fun i ↦ by
      rw [hrec, htrM]
      exact dist_indLineRecover hMgt1 (fun _ ↦ r) P Q'' i
    simpa only [lineCost_minSum] using hscale
  have hthm2 := (thm_conn_edg_line .minSum hP hr).2.1
  refine ⟨hQ_feas, hQ_feas.to_feasible, ?_, count_linearMinSumConnectivityM P r⟩
  rw [hcost_eq, hQ''_opt, hthm2]

/-! ### Corollary 1: O(n log n) Cyclic Min-Sum Points-Spreading and Connectivity-Maintenance -/

/-- `O(n log n)` Real-RAM solver for cyclic min-sum Points-Spreading via the tripled-array
reduction to `linearIsoM`. -/
def cyclicMinSumSpreadingM {n : ℕ} (hn : 0 < n) (L r : ℝ) (P : Fin n → ℝ) :
    FreeM RealRAMOp (Fin n → ℝ) := do
  let nr ← RealRAMOp.doMul (n : ℝ) r
  let W ← RealRAMOp.doSub L nr
  let a ← mapFinM n fun i ↦ do
    let ir ← RealRAMOp.doMul (i.1 : ℝ) r
    RealRAMOp.doSub (P i) ir
  let b ← mapFinM (3 * n) fun j ↦ do
    if j.1 < n then
      RealRAMOp.doSub (a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) W
    else if j.1 < 2 * n then
      pure (a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩)
    else
      RealRAMOp.doAdd (a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) W
  let z ← linearIsoM b
  mapFinM n fun i ↦ do
    let ir ← RealRAMOp.doMul (i.1 : ℝ) r
    RealRAMOp.doAdd (z ⟨n + i.1, by omega⟩) ir

/-- Evaluation formula for `cyclicMinSumSpreadingM`. -/
theorem eval_cyclicMinSumSpreadingM {n : ℕ} (hn : 0 < n) (L r : ℝ) (P : Fin n → ℝ) :
    (cyclicMinSumSpreadingM hn L r P).eval RealRAMOp.honest =
      fun i ↦
        ((linearIsoM (tiledArray hn 1 (fun j : Fin n ↦ P j - (j.1 : ℝ) * r)
          (L - (n : ℝ) * r))).eval RealRAMOp.honest) ⟨n + i.1, by omega⟩ + (i.1 : ℝ) * r := by
  unfold cyclicMinSumSpreadingM
  rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, eval_mapFinM, FreeM.eval_bind,
    eval_mapFinM, FreeM.eval_bind, eval_mapFinM]
  have hnr : (RealRAMOp.doMul (n : ℝ) r).eval RealRAMOp.honest = (n : ℝ) * r :=
    RealRAMOp.eval_doMul (n : ℝ) r
  have hW : (RealRAMOp.doSub L ((n : ℝ) * r)).eval RealRAMOp.honest = L - (n : ℝ) * r :=
    RealRAMOp.eval_doSub L ((n : ℝ) * r)
  have ha : (fun i : Fin n ↦
      (do
        let ir ← RealRAMOp.doMul (i.1 : ℝ) r
        RealRAMOp.doSub (P i) ir).eval RealRAMOp.honest) =
      fun j : Fin n ↦ P j - (j.1 : ℝ) * r := by
    ext i
    rw [FreeM.eval_bind, RealRAMOp.eval_doMul, RealRAMOp.eval_doSub]
  rw [hnr, hW, ha]
  have hb : (fun j : Fin (3 * n) ↦
      (if j.1 < n then
        RealRAMOp.doSub (P ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ -
          ((⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : Fin n).1 : ℝ) * r) (L - (n : ℝ) * r)
      else if j.1 < 2 * n then
        pure (P ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ -
          ((⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : Fin n).1 : ℝ) * r)
      else
        RealRAMOp.doAdd (P ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ -
          ((⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : Fin n).1 : ℝ) * r) (L - (n : ℝ) * r)).eval
        RealRAMOp.honest) =
      tiledArray hn 1 (fun j : Fin n ↦ P j - (j.1 : ℝ) * r) (L - (n : ℝ) * r) := by
    ext j
    rw [tiledArray_eq]
    split_ifs with h1 h2
    · have hdiv : j.1 / n = 0 := Nat.div_eq_of_lt h1
      rw [RealRAMOp.eval_doSub, hdiv]
      push_cast; ring
    · have hdiv : j.1 / n = 1 := Nat.div_eq_of_lt_le (by omega) h2
      rw [FreeM.eval_pure, hdiv]
      push_cast; ring
    · have hdiv : j.1 / n = 2 := Nat.div_eq_of_lt_le (by omega) j.2
      rw [RealRAMOp.eval_doAdd, hdiv]
      push_cast; ring
  rw [hb]
  ext i
  rw [FreeM.eval_bind, RealRAMOp.eval_doMul, RealRAMOp.eval_doAdd]

/-- Operation count of `cyclicMinSumSpreadingM`:
`≤ 3 * n * (6 + 4 * Nat.log 2 (3 * n + 2)) + 2`. -/
theorem count_cyclicMinSumSpreadingM {n : ℕ} (hn : 0 < n) (L r : ℝ) (P : Fin n → ℝ) :
    (cyclicMinSumSpreadingM hn L r P).countQueries RealRAMOp.honest ≤
      3 * n * (6 + 4 * Nat.log 2 (3 * n + 2)) + 2 := by
  unfold cyclicMinSumSpreadingM
  rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind, count_mapFinM,
    FreeM.countQueries_bind, count_mapFinM, FreeM.countQueries_bind, count_mapFinM]
  set nrVal := (RealRAMOp.doMul (n : ℝ) r).eval RealRAMOp.honest
  set WVal := (RealRAMOp.doSub L nrVal).eval RealRAMOp.honest
  set aVal := (mapFinM n fun i ↦ do
    let ir ← RealRAMOp.doMul (i.1 : ℝ) r; RealRAMOp.doSub (P i) ir).eval RealRAMOp.honest
  set bVal := (mapFinM (3 * n) fun j ↦
    if j.1 < n then RealRAMOp.doSub (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) WVal
    else if j.1 < 2 * n then pure (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩)
    else RealRAMOp.doAdd (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) WVal).eval RealRAMOp.honest
  have h1 : ∀ i : Fin n,
      (do let ir ← RealRAMOp.doMul (i.1 : ℝ) r; RealRAMOp.doSub (P i) ir).countQueries
        RealRAMOp.honest = 2 := by
    intro i
    rw [FreeM.countQueries_bind, RealRAMOp.count_doMul, RealRAMOp.count_doSub]
  have h2 : ∀ j : Fin (3 * n),
      (if j.1 < n then RealRAMOp.doSub (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) WVal
       else if j.1 < 2 * n then pure (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩)
       else RealRAMOp.doAdd (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) WVal).countQueries
        RealRAMOp.honest ≤ 1 := by
    intro j
    split_ifs
    · rw [RealRAMOp.count_doSub]
    · rw [FreeM.countQueries_pure]; omega
    · rw [RealRAMOp.count_doAdd]
  have h3 : ∀ (z : Fin (3 * n) → ℝ) (i : Fin n),
      (do let ir ← RealRAMOp.doMul (i.1 : ℝ) r
          RealRAMOp.doAdd (z ⟨n + i.1, by omega⟩) ir).countQueries RealRAMOp.honest = 2 := by
    intro z i
    rw [FreeM.countQueries_bind, RealRAMOp.count_doMul, RealRAMOp.count_doAdd]
  have hsum2 :
      (∑ j : Fin (3 * n),
        (if j.1 < n then RealRAMOp.doSub (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) WVal
         else if j.1 < 2 * n then pure (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩)
         else RealRAMOp.doAdd (aVal ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) WVal).countQueries
          RealRAMOp.honest) ≤ 3 * n := by
    calc _ ≤ ∑ _j : Fin (3 * n), 1 := Finset.sum_le_sum fun j _ ↦ h2 j
      _ = 3 * n := by simp
  have hnr_cnt : (RealRAMOp.doMul (n : ℝ) r).countQueries RealRAMOp.honest = 1 :=
    FreeM.countQueries_lift ..
  have hW_cnt : (RealRAMOp.doSub L nrVal).countQueries RealRAMOp.honest = 1 :=
    FreeM.countQueries_lift ..
  have hiso := count_linearIsoM bVal
  rw [hnr_cnt, hW_cnt]
  simp_rw [h1, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul : 3 * n * (6 + 4 * Nat.log 2 (3 * n + 2)) + 2 =
      2 + n * 2 + 3 * n + 3 * n * (3 + 4 * Nat.log 2 (3 * n + 2)) + n * 2 + 2 * n := by ring
  omega

/-- Feasibility and exact optimality of `cyclicMinSumSpreadingM` for cyclic min-sum
Points-Spreading. -/
theorem cyclicMinSumSpreadingM_spec {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (hr : 0 < r) (hlen : n * r ≤ L) {P : Fin n → ℝ} (hP_mono : Monotone P)
    (hP_wrap : P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P ⟨0, hn⟩ + L) :
    let Q := (cyclicMinSumSpreadingM hn L r P).eval RealRAMOp.honest
    Monotone Q ∧ Q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Q ⟨0, hn⟩ + L ∧
      (∀ i : Fin n, r ≤ cyclicGap L Q i) ∧
      IsCyclicSpreadFeasible L r (fun i ↦ (Q i : AddCircle L)) ∧
      lineCostOne P Q = optCyclicSpread L .minSum (fun i ↦ (P i : AddCircle L)) r ∧
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) =
        optCyclicSpread L .minSum (fun i ↦ (P i : AddCircle L)) r := by
  dsimp only
  set W := L - (n : ℝ) * r
  have hW : 0 ≤ W := by linarith
  set a : Fin n → ℝ := fun j ↦ P j - (j.1 : ℝ) * r
  set z := (linearIsoM (tiledArray hn 1 a W)).eval RealRAMOp.honest
  set y : Fin n → ℝ := fun i ↦ z ⟨n + i.1, by omega⟩
  set Q := (cyclicMinSumSpreadingM hn L r P).eval RealRAMOp.honest
  have hQ_eq : ∀ i : Fin n, Q i = y i + (i.1 : ℝ) * r := fun i ↦ by
    simpa only [Q, y, z, a, W] using congrFun (eval_cyclicMinSumSpreadingM hn L r P) i
  obtain ⟨hy_mono, hy_wrap, hy_opt⟩ := tripled_cyclic_iso_optimal hn a hW
  have hQ_gaps : ∀ i : Fin n, r ≤ cyclicGap L Q i := by
    intro i
    by_cases hi : i.1 + 1 < n
    · rw [cyclicGap_lt L Q i hi, hQ_eq, hQ_eq]
      have hle : y i ≤ y ⟨i.1 + 1, hi⟩ := hy_mono (Fin.mk_le_mk.mpr (by omega))
      push_cast; linarith
    · rw [cyclicGap_last L Q i hi, hQ_eq, hQ_eq]
      have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        have : n - 1 + 1 = n := by omega
        exact_mod_cast this
      dsimp only [W] at hy_wrap
      push_cast
      nlinarith
  have hQ_mono : Monotone Q := monotone_of_cyclicGap_nonneg fun i ↦ le_trans hr.le (hQ_gaps i)
  have hQ_wrap : Q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ Q ⟨0, hn⟩ + L := by
    have hlast := hQ_gaps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [cyclicGap_last L Q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (by dsimp only; omega)] at hlast
    linarith
  have hQ_feas : IsCyclicSpreadFeasible L r (fun i ↦ (Q i : AddCircle L)) :=
    isCyclicSpreadFeasible_iff.mpr
      ⟨Q, isCyclicLift_iff.mpr ⟨hQ_mono, fun _ ↦ hQ_wrap, Equiv.refl _, fun _ ↦ rfl⟩, hQ_gaps⟩
  obtain ⟨Qopt, _, _, hQopt_gaps, _, hQopt_dist, hQopt_opt⟩ :=
    exists_unwrapped_optimal_cyclicSpread hn hL hlen .minSum hP_mono hP_wrap
  let w : Fin n → ℝ := fun i ↦ Qopt i - (i.1 : ℝ) * r
  have hw_mono : Monotone w := by
    apply monotone_of_lineGap_nonneg
    intro i
    rw [lineGap_eq]
    dsimp only [w]
    have hg := hQopt_gaps ⟨i.1, by omega⟩
    rw [cyclicGap_lt L Qopt ⟨i.1, by omega⟩ (by dsimp only; omega)] at hg
    dsimp only at hg
    push_cast; linarith
  have hw_wrap : w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ w ⟨0, hn⟩ + W := by
    have hlast := hQopt_gaps ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [cyclicGap_last L Qopt ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (by dsimp only; omega)] at hlast
    dsimp only [w, W]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    push_cast; nlinarith
  have hcost_Q : lineCostOne P Q = lineCostOne a y := by
    rw [lineCostOne_eq_sum_abs, lineCostOne_eq_sum_abs]
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ_eq i]; dsimp only [a]; congr 1; ring
  have hcost_Qopt : lineCostOne a w =
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Qopt i : AddCircle L)) := by
    rw [lineCostOne_eq_sum_abs, cyclicCostOne_eq_sum_dist]
    apply Finset.sum_congr rfl
    intro i _
    rw [hQopt_dist i]
    dsimp only [a, w]
    rw [abs_sub_comm]
    congr 1; ring
  have hcyc_le_line :
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) ≤
        lineCostOne P Q := by
    rw [cyclicCostOne_eq_sum_dist, lineCostOne_eq_sum_abs]
    exact Finset.sum_le_sum fun i _ ↦ addCircle_dist_coe_le_abs L (P i) (Q i)
  have hopt_le : optCyclicSpread L .minSum (fun i ↦ (P i : AddCircle L)) r ≤
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) := by
    simpa only [cyclicCost_minSum] using optCyclicSpread_le L .minSum hQ_feas
  have hline_le : lineCostOne P Q ≤ optCyclicSpread L .minSum (fun i ↦ (P i : AddCircle L)) r := by
    rw [hcost_Q, ← hQopt_opt, cyclicCost_minSum, ← hcost_Qopt]
    exact hy_opt w hw_mono hw_wrap
  refine ⟨hQ_mono, hQ_wrap, hQ_gaps, hQ_feas, le_antisymm hline_le (le_trans hopt_le hcyc_le_line),
    le_antisymm (le_trans hcyc_le_line hline_le) hopt_le⟩

/-- `O(n log n)` Real-RAM solver for cyclic min-sum Connectivity-Maintenance (**Corollary 1**),
composing `cyclicTransformM`, `cyclicMinSumSpreadingM`, and `cyclicRecoverM`. -/
def cyclicMinSumConnectivityM {n : ℕ} (hn : 0 < n) (L r : ℝ) (P : Fin n → ℝ) :
    FreeM RealRAMOp (Fin n → ℝ) := do
  let (L', P') ← cyclicTransformM L r P
  let Q'' ← cyclicMinSumSpreadingM hn L' r P'
  cyclicRecoverM L r P P' Q''

/-- Operation count of `cyclicMinSumConnectivityM`:
`≤ 3 * n * (8 + 4 * Nat.log 2 (3 * n + 2)) + 8`. -/
theorem count_cyclicMinSumConnectivityM {n : ℕ} (hn : 0 < n) (L r : ℝ) (P : Fin n → ℝ) :
    (cyclicMinSumConnectivityM hn L r P).countQueries RealRAMOp.honest ≤
      3 * n * (8 + 4 * Nat.log 2 (3 * n + 2)) + 8 := by
  unfold cyclicMinSumConnectivityM
  rw [FreeM.countQueries_bind, FreeM.countQueries_bind]
  have h1 := count_cyclicTransformM L r P
  have h2 := count_cyclicMinSumSpreadingM hn
    ((cyclicTransformM L r P).eval RealRAMOp.honest).1 r
    ((cyclicTransformM L r P).eval RealRAMOp.honest).2
  have h3 := count_cyclicRecoverM L r P
    ((cyclicTransformM L r P).eval RealRAMOp.honest).2
    ((cyclicMinSumSpreadingM hn
      ((cyclicTransformM L r P).eval RealRAMOp.honest).1 r
      ((cyclicTransformM L r P).eval RealRAMOp.honest).2).eval RealRAMOp.honest)
  have hmul : 3 * n * (8 + 4 * Nat.log 2 (3 * n + 2)) + 8 =
      (3 * n + 5) + (3 * n * (6 + 4 * Nat.log 2 (3 * n + 2)) + 2) + (3 * n + 1) := by ring
  omega

/-- **Corollary 1** (Section 3):
the cyclic version of min-sum Connectivity-Maintenance (`n ≥ 1`, `r > 0`, `0 < L ≤ n * r`) is
solvable in `O(n log n)` Real-RAM operations (`≤ 3 * n * (8 + 4 * Nat.log 2 (3 * n + 2)) + 8`),
returning an optimal solution `Q` on `AddCircle L` with
`cyclicCostOne L P Q = optCyclicConn L .minSum P r`. -/
theorem cor_cyclic_min_sum_connectivity_nlogn {n : ℕ} (hn : 0 < n) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hlen : L ≤ n * r) {P : Fin n → ℝ} (hP_mono : Monotone P)
    (hP_wrap : P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ P ⟨0, hn⟩ + L) :
    let Q := (cyclicMinSumConnectivityM hn L r P).eval RealRAMOp.honest
    IsCyclicConnFeasible L r (fun i ↦ (Q i : AddCircle L)) ∧
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) =
        optCyclicConn L .minSum (fun i ↦ (P i : AddCircle L)) r ∧
      (cyclicMinSumConnectivityM hn L r P).countQueries RealRAMOp.honest ≤
        3 * n * (8 + 4 * Nat.log 2 (3 * n + 2)) + 8 := by
  set L' := cyclicLength' n L r
  set P' := cyclicTransform L r P
  set Q'' := (cyclicMinSumSpreadingM hn L' r P').eval RealRAMOp.honest
  set Q := cyclicRecover L r P P' Q''
  have hQ_eval : (cyclicMinSumConnectivityM hn L r P).eval RealRAMOp.honest = Q := by
    unfold cyclicMinSumConnectivityM
    rw [FreeM.eval_bind, eval_cyclicTransformM, FreeM.eval_bind, eval_cyclicRecoverM]
  dsimp only
  rw [hQ_eval]
  have hL'_pos : 0 < L' := cyclicLength'_pos hn hL hr
  have hL'_ge : n * r ≤ L' := cyclicLength'_ge_of_le hL hr hlen
  obtain ⟨hP'_mono, hP'_wrap⟩ := cyclicTransform_isLift hn hL hr hP_mono hP_wrap
  obtain ⟨_, _, hQ''_gaps, _, hQ''_line, _⟩ :=
    cyclicMinSumSpreadingM_spec hn hL'_pos hr hL'_ge hP'_mono hP'_wrap
  have hQ_step : ∀ i : Fin n, cyclicGap L Q i ≤ r := by
    intro i
    rw [cyclicGap_cyclicRecover hn hL hr P Q'' i]
    have h2 : L ≤ (L / r) * cyclicGap L' Q'' i := by
      have := mul_le_mul_of_nonneg_left (hQ''_gaps i) (div_nonneg hL.le hr.le)
      rwa [div_mul_cancel₀ L hr.ne'] at this
    linarith
  have hQ_feas : IsCyclicConnFeasible L r (fun i ↦ (Q i : AddCircle L)) :=
    isCyclicConnFeasible_of_step_le hn hL hQ_step
  have hcost_le :
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) ≤
        (L / r) * lineCostOne P' Q'' := by
    rw [cyclicCostOne_eq_sum_dist, lineCostOne_eq_sum_abs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc dist (P i : AddCircle L) (Q i : AddCircle L)
        ≤ |P i - Q i| := addCircle_dist_coe_le_abs L (P i) (Q i)
      _ = |(L / r) * (Q'' i - P' i)| := by
          dsimp only [Q]; rw [cyclicRecover_eq, sub_sub_cancel]
      _ = (L / r) * |P' i - Q'' i| := by
          rw [abs_mul, abs_of_pos (div_pos hL hr), abs_sub_comm]
  have hopt_le : optCyclicConn L .minSum (fun i ↦ (P i : AddCircle L)) r ≤
      cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L)) := by
    simpa only [cyclicCost_minSum] using optCyclicConn_le L .minSum hQ_feas
  have hthm1 := thm_conn_edg_cyclic_conn_to_spread hn hL hr hlen .minSum hP_mono hP_wrap
  refine ⟨hQ_feas, le_antisymm ?_ hopt_le, count_cyclicMinSumConnectivityM hn L r P⟩
  calc cyclicCostOne L (fun i ↦ (P i : AddCircle L)) (fun i ↦ (Q i : AddCircle L))
      ≤ (L / r) * lineCostOne P' Q'' := hcost_le
    _ = (L / r) * optCyclicSpread L' .minSum (fun i ↦ (P' i : AddCircle L')) r := by
        rw [hQ''_line]
    _ = optCyclicConn L .minSum (fun i ↦ (P i : AddCircle L)) r := hthm1.symm

end Papers.arxiv_2608_22219
