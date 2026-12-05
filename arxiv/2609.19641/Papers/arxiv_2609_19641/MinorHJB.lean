module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.Model
public import PaperLib.Analysis.ODE.Caratheodory

import PaperLib.Optimization.Control.BoxControl
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Minor-Agent Best-Response Control, HJB Vector Field, and Backward Solution

Clamped minor-agent best-response feedback controls, pointwise quadratic minimizer gap, global
Lipschitz HJB vector field, and global backward Carathéodory solution `minorHjbSol` for *Epidemic
Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`).

## Main declarations

- `minorBestRespS`, `minorBestRespControl`,
  `isAdmissibleMinorControl_indicator_minorBestRespControl`:
  `[0, 1]`-clamped minor-agent best-response feedback control and admissibility lemmas.
- `minorHjb_quad_exact_sub`, `minorHjb_clamping_gap_nonneg`, `minorHjb_quad_opt_gap`:
  exact completion-of-squares identity and strong-convexity optimality gap on `[0, 1]`.
- `minorHjbRhs`, `minorOdeLip`, `norm_minorHjbRhs_sub_le`,
  `isCaratheodoryLipschitzOn_minorHjbRhs`: clamped minor-agent HJB vector field and global
  Carathéodory-Lipschitz regularity.
- `minorHjbSol`, `minorHjbSol_terminal`, `continuousOn_minorHjbSol`,
  `absolutelyContinuousOnInterval_minorHjbSol`, `minorHjbSol_eq_sub_intervalIntegral`,
  `ae_hasDerivAt_minorHjbSol`, `eqOn_minorHjbSol`: global backward Carathéodory HJB solution API.

## Source correspondence

- `main.tex`:
  - Section `Model Formulation` (`Minor Agent's Game`), Proposition `prop:minor_charac`:
    `minorBestRespS`, `minorBestRespControl`, `minorHjbRhs`, `minorHjbSol`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

section Helpers

theorem abs_coord_le_norm (w : StateDist) (e : HealthState) : |w e| ≤ ‖w‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) ?_
  rw [← sq, ← sq, sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ e)

theorem norm_stateDist_le_sum_abs (w : StateDist) :
    ‖w‖ ≤ |w .S| + |w .I| + |w .R| := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, EuclideanSpace.real_norm_sq_eq, sum_healthState]
  have hS : w .S ^ 2 = |w .S| ^ 2 := (sq_abs _).symm
  have hI : w .I ^ 2 = |w .I| ^ 2 := (sq_abs _).symm
  have hR : w .R ^ 2 = |w .R| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (w .S), abs_nonneg (w .I), abs_nonneg (w .R)]

theorem indicator_measurable_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : Measurable ((Icc a b).indicator f) := by
  have hm : Measurable (fun t : Icc a b => f t) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hpre : ((Icc a b).indicator f) =
      fun t => if h : t ∈ Icc a b then f (⟨t, h⟩ : Icc a b) else 0 := by
    ext t; by_cases h : t ∈ Icc a b <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  rw [hpre]
  exact Measurable.dite hm measurable_const measurableSet_Icc

theorem abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  rw [clamp01_def, clamp01_def, clampBox_def, clampBox_def]
  exact Set.abs_projIcc_sub_projIcc zero_le_one

theorem abs_clampBox_sub_le {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    |clampBox u hu x - clampBox u hu y| ≤ |x - y| := by
  rw [clampBox_def, clampBox_def]
  exact Set.abs_projIcc_sub_projIcc hu

end Helpers

section MinorHJB

/-- `[0, 1]`-clamped susceptible best-response socialization rate
`clamp01 (minorAlphaHatS β (clamp01 (λ^S_t)) 1 (clamp01 (Z_t)) u_S u_I)`. -/
noncomputable def minorBestRespS (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : StateDist) (t : ℝ) : ℝ :=
  clamp01 (minorAlphaHatS prm.beta (clamp01 (θ.lS t)) 1 (clamp01 (Z t)) (u .S) (u .I))

theorem minorBestRespS_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : StateDist) : minorBestRespS prm θ Z u = fun t =>
      clamp01 (minorAlphaHatS prm.beta (clamp01 (θ.lS t)) 1 (clamp01 (Z t)) (u .S) (u .I)) := rfl

@[simp, grind =]
theorem minorBestRespS_apply (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : StateDist) (t : ℝ) : minorBestRespS prm θ Z u t =
      clamp01 (minorAlphaHatS prm.beta (clamp01 (θ.lS t)) 1 (clamp01 (Z t)) (u .S) (u .I)) := rfl

theorem minorBestRespS_mem_Icc (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : StateDist) (t : ℝ) : minorBestRespS prm θ Z u t ∈ Icc 0 1 :=
  clamp01_mem_Icc _

theorem minorBestRespS_eq_of_mem {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    {u : StateDist} {t : ℝ} (hlS : θ.lS t ∈ Icc 0 1) (hZ : Z t ∈ Icc 0 1) :
    minorBestRespS prm θ Z u t =
      clamp01 (minorAlphaHatS prm.beta (θ.lS t) 1 (Z t) (u .S) (u .I)) := by
  simp only [minorBestRespS_apply, clamp01_eq_self hlS, clamp01_eq_self hZ]

theorem minorBestRespS_eq_alphaHatS {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    {u : StateDist} {t pI : ℝ} (hlS : θ.lS t ∈ Icc 0 1) (hZeq : Z t = θ.lI t * pI)
    (hZ : Z t ∈ Icc 0 1)
    (hInt : minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) pI (u .S) (u .I) ∈ Icc 0 1) :
    minorBestRespS prm θ Z u t =
      minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) pI (u .S) (u .I) := by
  rw [minorBestRespS_eq_of_mem hlS hZ, hZeq]
  have heq : minorAlphaHatS prm.beta (θ.lS t) 1 (θ.lI t * pI) (u .S) (u .I) =
      minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) pI (u .S) (u .I) := by
    simp only [minorAlphaHatS_def]; ring
  rw [heq, clamp01_eq_self hInt]

/-- Clamped state-dependent minor-agent best-response control profile. -/
noncomputable def minorBestRespControl (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) (t : ℝ) (e : HealthState) : ℝ :=
  match e with
  | .S => minorBestRespS prm θ Z (u t) t
  | .I => clamp01 (θ.lI t)
  | .R => clamp01 (θ.lR t)

theorem minorBestRespControl_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) : minorBestRespControl prm θ Z u = fun t e => match e with
      | .S => minorBestRespS prm θ Z (u t) t
      | .I => clamp01 (θ.lI t)
      | .R => clamp01 (θ.lR t) := rfl

@[simp, grind =]
theorem minorBestRespControl_apply (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) (t : ℝ) (e : HealthState) : minorBestRespControl prm θ Z u t e =
      match e with
      | .S => minorBestRespS prm θ Z (u t) t
      | .I => clamp01 (θ.lI t)
      | .R => clamp01 (θ.lR t) := rfl

theorem minorBestRespControl_apply_S (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) (t : ℝ) :
    minorBestRespControl prm θ Z u t .S = minorBestRespS prm θ Z (u t) t := rfl

theorem minorBestRespControl_apply_I (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) (t : ℝ) :
    minorBestRespControl prm θ Z u t .I = clamp01 (θ.lI t) := rfl

theorem minorBestRespControl_apply_R (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) (t : ℝ) :
    minorBestRespControl prm θ Z u t .R = clamp01 (θ.lR t) := rfl

theorem minorBestRespControl_mem_Icc (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (u : ℝ → StateDist) (t : ℝ) (e : HealthState) :
    minorBestRespControl prm θ Z u t e ∈ Icc 0 1 := by
  cases e with
  | S => exact minorBestRespS_mem_Icc prm θ Z (u t) t
  | I => exact clamp01_mem_Icc (θ.lI t)
  | R => exact clamp01_mem_Icc (θ.lR t)

theorem minorBestRespControl_apply_I_eq {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (Z : ℝ → ℝ) (u : ℝ → StateDist) {t : ℝ}
    (ht : t ∈ Icc 0 prm.T) : minorBestRespControl prm θ Z u t .I = θ.lI t :=
  clamp01_eq_self (hθ.2.2.2.2 t ht).2.1

theorem minorBestRespControl_apply_R_eq {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (Z : ℝ → ℝ) (u : ℝ → StateDist) {t : ℝ}
    (ht : t ∈ Icc 0 prm.T) : minorBestRespControl prm θ Z u t .R = θ.lR t :=
  clamp01_eq_self (hθ.2.2.2.2 t ht).2.2.1

theorem measurable_minorBestRespControl {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    {u : ℝ → StateDist} (hlS : Measurable θ.lS) (hlI : Measurable θ.lI)
    (hlR : Measurable θ.lR) (hZ : Measurable Z)
    (huS : Measurable (fun t => u t .S)) (huI : Measurable (fun t => u t .I)) :
    Measurable (minorBestRespControl prm θ Z u) := by
  rw [measurable_minorControl_iff]; intro e; cases e
  · simp only [minorBestRespControl_apply_S, minorBestRespS_apply, minorAlphaHatS_def]
    exact measurable_clamp01.comp ((measurable_clamp01.comp hlS).add
      ((((measurable_const.mul (measurable_const.mul (measurable_clamp01.comp hZ))).mul
        (huS.sub huI)).div_const 2)))
  · exact measurable_clamp01.comp hlI
  · exact measurable_clamp01.comp hlR

theorem isAdmissibleMinorControl_minorBestRespControl {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} {u : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ) (hZ : Measurable Z)
    (huS : Measurable (fun t => u t .S)) (huI : Measurable (fun t => u t .I)) :
    IsAdmissibleMinorControl prm.T (minorBestRespControl prm θ Z u) :=
  ⟨measurable_minorBestRespControl hθ.1 hθ.2.1 hθ.2.2.1 hZ huS huI,
    fun t _ e => minorBestRespControl_mem_Icc prm θ Z u t e⟩

theorem isAdmissibleMinorControl_indicator_minorBestRespControl {prm : ModelParams}
    {θ : PrincipalPolicy} {Z : ℝ → ℝ} {u : ℝ → StateDist} (hθ : IsAdmissiblePolicy prm θ)
    (hZm : Measurable ((Icc 0 prm.T).indicator Z)) (hu : ContinuousOn u (Icc 0 prm.T)) :
    IsAdmissibleMinorControl prm.T
      ((Icc 0 prm.T).indicator (minorBestRespControl prm θ Z u)) := by
  have huS := indicator_measurable_of_continuousOn
    ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.S).continuous.comp_continuousOn hu)
  have huI := indicator_measurable_of_continuousOn
    ((EuclideanSpace.proj (𝕜 := ℝ) HealthState.I).continuous.comp_continuousOn hu)
  have hmS : Measurable (fun t => clamp01 (minorAlphaHatS prm.beta (clamp01 (θ.lS t)) 1
      (clamp01 ((Icc 0 prm.T).indicator Z t)) ((Icc 0 prm.T).indicator (fun s => u s .S) t)
      ((Icc 0 prm.T).indicator (fun s => u s .I) t))) := by
    simp only [minorAlphaHatS_def]
    exact measurable_clamp01.comp ((measurable_clamp01.comp hθ.1).add
      ((((measurable_const.mul (measurable_const.mul (measurable_clamp01.comp hZm))).mul
        (huS.sub huI)).div_const 2)))
  refine ⟨(measurable_minorControl_iff _).mpr fun e => ?_, fun t _ e => ?_⟩
  · cases e
    · rw [show (fun t => (Icc 0 prm.T).indicator (minorBestRespControl prm θ Z u) t
          HealthState.S) = (Icc 0 prm.T).indicator (fun t => clamp01 (minorAlphaHatS prm.beta
            (clamp01 (θ.lS t)) 1 (clamp01 ((Icc 0 prm.T).indicator Z t))
            ((Icc 0 prm.T).indicator (fun s => u s .S) t)
            ((Icc 0 prm.T).indicator (fun s => u s .I) t))) by
        ext t; by_cases ht : t ∈ Icc 0 prm.T <;> simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, ht, minorBestRespS_apply]]
      exact hmS.indicator measurableSet_Icc
    · rw [show (fun t => (Icc 0 prm.T).indicator (minorBestRespControl prm θ Z u) t
          HealthState.I) = (Icc 0 prm.T).indicator (fun t => clamp01 (θ.lI t)) by
        ext t; by_cases ht : t ∈ Icc 0 prm.T <;> simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, ht]]
      exact (measurable_clamp01.comp hθ.2.1).indicator measurableSet_Icc
    · rw [show (fun t => (Icc 0 prm.T).indicator (minorBestRespControl prm θ Z u) t
          HealthState.R) = (Icc 0 prm.T).indicator (fun t => clamp01 (θ.lR t)) by
        ext t; by_cases ht : t ∈ Icc 0 prm.T <;> simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, ht]]
      exact (measurable_clamp01.comp hθ.2.2.1).indicator measurableSet_Icc
  · by_cases ht : t ∈ Icc 0 prm.T
    · rw [Set.indicator_of_mem ht]; exact minorBestRespControl_mem_Icc prm θ Z u t e
    · rw [Set.indicator_of_notMem ht]; exact ⟨le_rfl, zero_le_one⟩

/-- Exact algebraic completion-of-squares expansion for the susceptible HJB Hamiltonian. -/
theorem minorHjb_quad_exact_sub (beta lS Z0 : ℝ) (u : StateDist) (a : ℝ) :
    let aUnc := lS + beta * Z0 * (u .S - u .I) / 2
    let aS := clamp01 aUnc
    ((lS - a) ^ 2 + beta * a * Z0 * (u .I - u .S)) -
        ((lS - aS) ^ 2 + beta * aS * Z0 * (u .I - u .S)) =
      (a - aS) ^ 2 + 2 * (aS - aUnc) * (a - aS) := by
  dsimp only; ring

/-- Sign of the clamping complementarity term on `[0, 1]`. -/
theorem minorHjb_clamping_gap_nonneg (aUnc : ℝ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    0 ≤ 2 * (clamp01 aUnc - aUnc) * (a - clamp01 aUnc) := by
  rw [clamp01_def, clampBox_def]
  rcases le_total aUnc 0 with hl | hl
  · rw [Set.projIcc_of_le_left zero_le_one hl]
    exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith [ha.1])
  · rcases le_total aUnc 1 with hu | hu
    · rw [Set.projIcc_of_mem zero_le_one ⟨hl, hu⟩, sub_self, mul_zero, zero_mul]
    · rw [Set.projIcc_of_right_le zero_le_one hu]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith)) (by linarith [ha.2])

/-- Pointwise strong-convexity optimality gap for the susceptible HJB minimization over `[0, 1]`,
derived via `Dynamics.quadControlMinimizer`. -/
theorem minorHjb_quad_opt_gap (beta lS Z0 : ℝ) (u : StateDist) {a : ℝ} (ha : a ∈ Icc 0 1) :
    let aS := clamp01 (lS + beta * Z0 * (u .S - u .I) / 2)
    ((lS - aS) ^ 2 + beta * aS * Z0 * (u .I - u .S)) + (a - aS) ^ 2 ≤
      (lS - a) ^ 2 + beta * a * Z0 * (u .I - u .S) := by
  let lin := 2 * lS + beta * Z0 * (u .S - u .I)
  have hmin : Dynamics.quadControlMinimizer zero_le_one 1 lin =
      clamp01 (lS + beta * Z0 * (u .S - u .I) / 2) := by
    rw [Dynamics.quadControlMinimizer_apply, clamp01_def, clampBox_def,
      show lin / (2 * 1) = lS + beta * Z0 * (u .S - u .I) / 2 by dsimp only [lin]; ring]
  have hgap := Dynamics.quadControlObjective_minimizer_add_sq_le zero_le_one zero_lt_one
    (a := lin) (c := lS ^ 2) ha
  simp only [Dynamics.quadControlObjective_apply, hmin, one_mul] at hgap
  dsimp only [lin] at hgap; linarith

/-- Clamped minor-agent HJB vector field `f_u(t, u)` matching `eq:minor_HJB`. -/
noncomputable def minorHjbRhs (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (t : ℝ) (u : StateDist) : StateDist :=
  let lSc := clamp01 (θ.lS t)
  let Zc := clamp01 (Z t)
  let vc := clampBox prm.V prm.hV.le (θ.v t)
  let aS := minorBestRespS prm θ Z u t
  stateDistMk (prm.beta * aS * Zc * (u .S - u .I) + vc * (u .S - u .R) - (lSc - aS) ^ 2)
    (prm.gamma * (u .I - u .R) - prm.cI) (prm.eta * (u .R - u .S))

theorem minorHjbRhs_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ)
    (u : StateDist) : minorHjbRhs prm θ Z t u =
      stateDistMk (prm.beta * minorBestRespS prm θ Z u t * clamp01 (Z t) * (u .S - u .I) +
          clampBox prm.V prm.hV.le (θ.v t) * (u .S - u .R) -
          (clamp01 (θ.lS t) - minorBestRespS prm θ Z u t) ^ 2)
        (prm.gamma * (u .I - u .R) - prm.cI) (prm.eta * (u .R - u .S)) := rfl

@[simp, grind =]
theorem minorHjbRhs_apply (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ)
    (u : StateDist) : minorHjbRhs prm θ Z t u =
      stateDistMk (prm.beta * minorBestRespS prm θ Z u t * clamp01 (Z t) * (u .S - u .I) +
          clampBox prm.V prm.hV.le (θ.v t) * (u .S - u .R) -
          (clamp01 (θ.lS t) - minorBestRespS prm θ Z u t) ^ 2)
        (prm.gamma * (u .I - u .R) - prm.cI) (prm.eta * (u .R - u .S)) := rfl

theorem minorHjbRhs_apply_S (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ)
    (u : StateDist) : minorHjbRhs prm θ Z t u .S =
      prm.beta * minorBestRespS prm θ Z u t * clamp01 (Z t) * (u .S - u .I) +
        clampBox prm.V prm.hV.le (θ.v t) * (u .S - u .R) -
        (clamp01 (θ.lS t) - minorBestRespS prm θ Z u t) ^ 2 := rfl

theorem minorHjbRhs_apply_I (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ)
    (u : StateDist) : minorHjbRhs prm θ Z t u .I = prm.gamma * (u .I - u .R) - prm.cI := rfl

theorem minorHjbRhs_apply_R (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ)
    (u : StateDist) : minorHjbRhs prm θ Z t u .R = prm.eta * (u .R - u .S) := rfl

theorem minorHjbRhs_eq_hjbDriftVec {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    {t pI : ℝ} {u : StateDist} (hlS : θ.lS t ∈ Icc 0 1) (hv : θ.v t ∈ Icc 0 prm.V)
    (hZeq : Z t = θ.lI t * pI) (hZ : Z t ∈ Icc 0 1)
    (hInt : minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) pI (u .S) (u .I) ∈ Icc 0 1) :
    minorHjbRhs prm θ Z t u =
      hjbDriftVec prm.beta prm.gamma prm.eta prm.cI u pI (θ.lS t) (θ.lI t) (θ.v t) := by
  have haS := minorBestRespS_eq_alphaHatS hlS hZeq hZ hInt
  ext e; cases e
  · simp only [minorHjbRhs_apply_S, hjbDriftVec_apply_S, haS, clamp01_eq_self hlS,
      clamp01_eq_self hZ, clampBox_eq_self prm.hV.le hv]
    rw [hZeq]; ring
  · simp only [minorHjbRhs_apply_I, hjbDriftVec_apply_I]
  · simp only [minorHjbRhs_apply_R, hjbDriftVec_apply_R]

theorem minorHjbRhs_zero (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) (t : ℝ) :
    minorHjbRhs prm θ Z t 0 = stateDistMk 0 (-prm.cI) 0 := by
  have haS : minorBestRespS prm θ Z 0 t = clamp01 (θ.lS t) := by
    simp only [minorBestRespS_apply, minorAlphaHatS_def, PiLp.zero_apply, sub_self, mul_zero,
      zero_div, add_zero]
    exact clamp01_eq_self (clamp01_mem_Icc _)
  rw [minorHjbRhs_apply, haS]
  ext e; cases e <;> simp

/-- Explicit global spatial Lipschitz constant `2 * (β + V + γ + η)` shared by the minor-agent
HJB and KFP vector fields. -/
def minorOdeLip (prm : ModelParams) : ℝ := 2 * (prm.beta + prm.V + prm.gamma + prm.eta)

theorem minorOdeLip_def (prm : ModelParams) :
    minorOdeLip prm = 2 * (prm.beta + prm.V + prm.gamma + prm.eta) := rfl

@[simp, grind =]
theorem minorOdeLip_apply (prm : ModelParams) :
    minorOdeLip prm = 2 * (prm.beta + prm.V + prm.gamma + prm.eta) := rfl

theorem minorOdeLip_nonneg (prm : ModelParams) : 0 ≤ minorOdeLip prm := by
  rw [minorOdeLip_def]; linarith [prm.hbeta, prm.hV, prm.hgamma, prm.heta]

private lemma abs_minorHjb_envelope_sub_le (beta lS Z0 : ℝ) (hbeta : 0 ≤ beta)
    (hZ0 : Z0 ∈ Icc 0 1) (u w : StateDist) :
    let a u' := clamp01 (minorAlphaHatS beta lS 1 Z0 (u' .S) (u' .I))
    let F u' a' := (lS - a') ^ 2 + beta * a' * Z0 * (u' .I - u' .S)
    |F u (a u) - F w (a w)| ≤ beta * (|u .S - w .S| + |u .I - w .I|) := by
  intro a F
  have ha_eq (u' : StateDist) : a u' = clamp01 (lS + beta * Z0 * (u' .S - u' .I) / 2) := by
    simp only [a, minorAlphaHatS_def, one_mul]
  have h1 : F u (a u) ≤ F u (a w) := by
    have hgap := minorHjb_quad_opt_gap beta lS Z0 u (a := a w) (clamp01_mem_Icc _)
    rw [← ha_eq u] at hgap; linarith [sq_nonneg (a w - a u)]
  have h2 : F w (a w) ≤ F w (a u) := by
    have hgap := minorHjb_quad_opt_gap beta lS Z0 w (a := a u) (clamp01_mem_Icc _)
    rw [← ha_eq w] at hgap; linarith [sq_nonneg (a u - a w)]
  have hcoeff (a' : ℝ) (ha' : a' ∈ Icc 0 1) : 0 ≤ beta * a' * Z0 ∧ beta * a' * Z0 ≤ beta :=
    ⟨mul_nonneg (mul_nonneg hbeta ha'.1) hZ0.1,
      (mul_le_mul (mul_le_mul_of_nonneg_left ha'.2 hbeta) hZ0.2 hZ0.1
        (mul_nonneg hbeta zero_le_one)).trans_eq (by ring)⟩
  have hFu_diff : F u (a w) - F w (a w) =
      beta * a w * Z0 * ((u .I - w .I) - (u .S - w .S)) := by dsimp only [F]; ring
  have hFw_diff : F w (a u) - F u (a u) =
      beta * a u * Z0 * ((w .I - u .I) - (w .S - u .S)) := by dsimp only [F]; ring
  rw [abs_le]; constructor
  · have hb := hcoeff (a u) (clamp01_mem_Icc _)
    have hsub : |(w .I - u .I) - (w .S - u .S)| ≤ |u .S - w .S| + |u .I - w .I| :=
      (abs_sub _ _).trans_eq (by rw [abs_sub_comm (w .I) (u .I), abs_sub_comm (w .S) (u .S),
        add_comm])
    have hle : beta * a u * Z0 * ((w .I - u .I) - (w .S - u .S)) ≤
        beta * (|u .S - w .S| + |u .I - w .I|) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hb.1).trans
        (mul_le_mul hb.2 hsub (abs_nonneg _) hbeta)
    linarith [h2, hFw_diff]
  · have hb := hcoeff (a w) (clamp01_mem_Icc _)
    have hle : beta * a w * Z0 * ((u .I - w .I) - (u .S - w .S)) ≤
        beta * (|u .S - w .S| + |u .I - w .I|) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hb.1).trans
        (mul_le_mul hb.2 ((abs_sub _ _).trans_eq (add_comm _ _)) (abs_nonneg _) hbeta)
    linarith [h1, hFu_diff]

private lemma abs_mul_diff_sub_le {c C : ℝ} (hc0 : 0 ≤ c) (hcC : c ≤ C) {d : StateDist}
    (e₁ e₂ : HealthState) : |c * (d e₁ - d e₂)| ≤ 2 * C * ‖d‖ := by
  rw [abs_mul, abs_of_nonneg hc0]
  calc c * |d e₁ - d e₂|
    _ ≤ C * (‖d‖ + ‖d‖) := mul_le_mul hcC
        ((abs_sub _ _).trans (add_le_add (abs_coord_le_norm d e₁) (abs_coord_le_norm d e₂)))
        (abs_nonneg _) (hc0.trans hcC)
    _ = 2 * C * ‖d‖ := by ring

theorem norm_minorHjbRhs_sub_le (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (t : ℝ) (u w : StateDist) :
    ‖minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w‖ ≤ minorOdeLip prm * ‖u - w‖ := by
  have hvc := clampBox_mem_Icc prm.V prm.hV.le (θ.v t)
  have hF := abs_minorHjb_envelope_sub_le prm.beta (clamp01 (θ.lS t)) (clamp01 (Z t))
    prm.hbeta.le (clamp01_mem_Icc _) u w
  have hS_bnd : |(minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w) .S| ≤
      (2 * prm.beta + 2 * prm.V) * ‖u - w‖ := by
    let Fdiff := ((clamp01 (θ.lS t) - minorBestRespS prm θ Z u t) ^ 2 +
        prm.beta * minorBestRespS prm θ Z u t * clamp01 (Z t) * (u .I - u .S)) -
      ((clamp01 (θ.lS t) - minorBestRespS prm θ Z w t) ^ 2 +
        prm.beta * minorBestRespS prm θ Z w t * clamp01 (Z t) * (w .I - w .S))
    rw [show (minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w) .S =
        clampBox prm.V prm.hV.le (θ.v t) * ((u - w) .S - (u - w) .R) - Fdiff by
      simp only [PiLp.sub_apply, minorHjbRhs_apply_S, Fdiff]; ring]
    have hF' : |Fdiff| ≤ 2 * prm.beta * ‖u - w‖ :=
      hF.trans ((mul_le_mul_of_nonneg_left (add_le_add (abs_coord_le_norm (u - w) .S)
        (abs_coord_le_norm (u - w) .I)) prm.hbeta.le).trans_eq (by ring))
    exact (abs_sub _ _).trans (by
      linarith [abs_mul_diff_sub_le hvc.1 hvc.2 (d := u - w) .S .R, hF'])
  have hI_bnd : |(minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w) .I| ≤
      2 * prm.gamma * ‖u - w‖ := by
    rw [show (minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w) .I =
        prm.gamma * ((u - w) .I - (u - w) .R) by simp [PiLp.sub_apply]; ring]
    exact abs_mul_diff_sub_le prm.hgamma.le le_rfl (d := u - w) .I .R
  have hR_bnd : |(minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w) .R| ≤
      2 * prm.eta * ‖u - w‖ := by
    rw [show (minorHjbRhs prm θ Z t u - minorHjbRhs prm θ Z t w) .R =
        prm.eta * ((u - w) .R - (u - w) .S) by simp [PiLp.sub_apply]; ring]
    exact abs_mul_diff_sub_le prm.heta le_rfl (d := u - w) .R .S
  exact (norm_stateDist_le_sum_abs _).trans
    ((add_le_add (add_le_add hS_bnd hI_bnd) hR_bnd).trans_eq (by rw [minorOdeLip_def]; ring))

theorem isCaratheodoryLipschitzOn_minorHjbRhs (prm : ModelParams) (θ : PrincipalPolicy)
    (Z : ℝ → ℝ) (hlS : Measurable ((Icc 0 prm.T).indicator θ.lS))
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z)) :
    ODE.IsCaratheodoryLipschitzOn (minorHjbRhs prm θ Z) 0 prm.T (fun _ => minorOdeLip prm) := by
  refine ⟨prm.hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ => minorOdeLip_nonneg prm, fun u => ?_, ?_,
    Eventually.of_forall fun t u w => norm_minorHjbRhs_sub_le prm θ Z t u w⟩
  · let θInd : PrincipalPolicy :=
      ⟨(Icc 0 prm.T).indicator θ.lS, θ.lI, θ.lR, (Icc 0 prm.T).indicator θ.v⟩
    let ZInd : ℝ → ℝ := (Icc 0 prm.T).indicator Z
    have hlSc : Measurable (fun t => clamp01 (θInd.lS t)) := measurable_clamp01.comp hlS
    have hZc : Measurable (fun t => clamp01 (ZInd t)) := measurable_clamp01.comp hZ
    have hvc : Measurable (fun t => clampBox prm.V prm.hV.le (θInd.v t)) :=
      (measurable_clampBox prm.V prm.hV.le).comp hv
    have haS : Measurable (fun t => minorBestRespS prm θInd ZInd u t) := by
      simp only [minorBestRespS_def, minorAlphaHatS_def]
      exact measurable_clamp01.comp (hlSc.add (((measurable_const.mul
        (measurable_const.mul hZc)).mul measurable_const).div_const 2))
    have hm_pi : Measurable (fun t (e : HealthState) => minorHjbRhs prm θInd ZInd t u e) := by
      refine measurable_pi_iff.mpr fun e => ?_
      cases e
      · simp only [minorHjbRhs_apply_S]
        exact (((((measurable_const.mul haS).mul hZc).mul measurable_const).add
          (hvc.mul measurable_const)).sub ((hlSc.sub haS).pow_const 2))
      · simp only [minorHjbRhs_apply_I]; exact measurable_const
      · simp only [minorHjbRhs_apply_R]; exact measurable_const
    refine ((PiLp.continuous_toLp 2 (fun _ : HealthState => ℝ)).comp_aestronglyMeasurable
      hm_pi.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change WithLp.toLp 2 (fun e : HealthState => minorHjbRhs prm θInd ZInd t u e) =
      minorHjbRhs prm θ Z t u
    rw [show (fun e : HealthState => minorHjbRhs prm θInd ZInd t u e) =
        (fun e => minorHjbRhs prm θ Z t u e) by
      ext e; cases e <;>
        simp [minorHjbRhs_apply, minorBestRespS_apply, θInd, ZInd, Set.indicator_of_mem ht]]
  · rw [show (fun t => minorHjbRhs prm θ Z t 0) = fun _ => stateDistMk 0 (-prm.cI) 0 by
      ext t e; rw [minorHjbRhs_zero]]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)

/-- Global backward Carathéodory solution `u` on `[0, T]` to the clamped minor-agent HJB ODE
with terminal condition `u(T) = 0`. -/
noncomputable def minorHjbSol (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) :
    ℝ → StateDist := by
  classical
  exact if h : Measurable ((Icc 0 prm.T).indicator θ.lS) ∧
      Measurable ((Icc 0 prm.T).indicator θ.v) ∧
      Measurable ((Icc 0 prm.T).indicator Z) then
    (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z h.1 h.2.1 h.2.2).backwardSol 0
  else 0

theorem minorHjbSol_def (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) :
    minorHjbSol prm θ Z = by
      classical
      exact if h : Measurable ((Icc 0 prm.T).indicator θ.lS) ∧
          Measurable ((Icc 0 prm.T).indicator θ.v) ∧
          Measurable ((Icc 0 prm.T).indicator Z) then
        (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z h.1 h.2.1 h.2.2).backwardSol 0
      else 0 := rfl

@[simp, grind =]
theorem minorHjbSol_terminal (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) :
    minorHjbSol prm θ Z prm.T = 0 := by
  classical
  rw [minorHjbSol_def]; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z h.1 h.2.1 h.2.2).backwardSol_terminal 0
  · rfl

private lemma minorHjbSol_eq_backwardSol {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    (hlS : Measurable ((Icc 0 prm.T).indicator θ.lS))
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z)) :
    minorHjbSol prm θ Z =
      (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z hlS hv hZ).backwardSol 0 := by
  classical
  rw [minorHjbSol_def, dite_eq_left ⟨hlS, hv, hZ⟩]

theorem continuousOn_minorHjbSol (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ) :
    ContinuousOn (minorHjbSol prm θ Z) (Icc 0 prm.T) := by
  classical
  rw [minorHjbSol_def]; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z h.1 h.2.1 h.2.2).continuousOn_backwardSol 0
  · exact continuousOn_const

theorem continuousOn_minorHjbSol_coord (prm : ModelParams) (θ : PrincipalPolicy) (Z : ℝ → ℝ)
    (e : HealthState) : ContinuousOn (fun t => minorHjbSol prm θ Z t e) (Icc 0 prm.T) :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn
    (continuousOn_minorHjbSol prm θ Z)

theorem absolutelyContinuousOnInterval_minorHjbSol {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} (hlS : Measurable ((Icc 0 prm.T).indicator θ.lS))
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z)) :
    AbsolutelyContinuousOnInterval (minorHjbSol prm θ Z) 0 prm.T := by
  rw [minorHjbSol_eq_backwardSol hlS hv hZ]
  exact (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z hlS hv
    hZ).absolutelyContinuousOnInterval_backwardSol 0

theorem minorHjbSol_eq_sub_intervalIntegral {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} (hlS : Measurable ((Icc 0 prm.T).indicator θ.lS))
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z)) :
    ∀ t ∈ Icc 0 prm.T, minorHjbSol prm θ Z t =
      0 - ∫ s in t..prm.T, minorHjbRhs prm θ Z s (minorHjbSol prm θ Z s) := by
  rw [minorHjbSol_eq_backwardSol hlS hv hZ]
  exact (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z hlS hv
    hZ).backwardSol_eq_sub_intervalIntegral 0

theorem ae_hasDerivAt_minorHjbSol {prm : ModelParams} {θ : PrincipalPolicy}
    {Z : ℝ → ℝ} (hlS : Measurable ((Icc 0 prm.T).indicator θ.lS))
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 prm.T),
      HasDerivAt (minorHjbSol prm θ Z) (minorHjbRhs prm θ Z t (minorHjbSol prm θ Z t)) t := by
  rw [minorHjbSol_eq_backwardSol hlS hv hZ]
  exact (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z hlS hv hZ).ae_hasDerivAt_backwardSol 0

theorem eqOn_minorHjbSol {prm : ModelParams} {θ : PrincipalPolicy} {Z : ℝ → ℝ}
    {u : ℝ → StateDist} (hlS : Measurable ((Icc 0 prm.T).indicator θ.lS))
    (hv : Measurable ((Icc 0 prm.T).indicator θ.v))
    (hZ : Measurable ((Icc 0 prm.T).indicator Z))
    (hu_cont : ContinuousOn u (Icc 0 prm.T))
    (hu_sol : ∀ t ∈ Icc 0 prm.T, u t = 0 - ∫ s in t..prm.T, minorHjbRhs prm θ Z s (u s)) :
    EqOn u (minorHjbSol prm θ Z) (Icc 0 prm.T) := by
  rw [minorHjbSol_eq_backwardSol hlS hv hZ]
  exact (isCaratheodoryLipschitzOn_minorHjbRhs prm θ Z hlS hv
    hZ).eqOn_backwardSol_of_eq_sub_intervalIntegral hu_cont hu_sol

end MinorHJB

end Papers.arxiv_2609_19641
