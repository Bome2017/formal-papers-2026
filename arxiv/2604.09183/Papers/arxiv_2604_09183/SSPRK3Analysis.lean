module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Maria Cavallazzi, Miguel Pérez
   Cuadrado, Alfredo Pinelli, "Restoring Convergence Order in Explicit Runge-Kutta Integration
   of Hyperbolic PDE with Time-Dependent Boundary Conditions", arXiv:2604.09183 (v1),
   https://arxiv.org/abs/2604.09183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09183.SolvabilityAndWSO
public import Papers.arxiv_2604_09183.StabilityAndEuler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SSP-RK3 Specialisation, Single-Node Classification, Coupled Euler Decoupling, and Benchmarks

This module formalizes the Shu–Osher SSP-RK3 specialisation, single-node boundary optimisation
classification, coupled one-dimensional supersonic linearised Euler Runge–Kutta modal decoupling,
and trigonometric traveling-wave benchmarks of Cavallazzi, Pérez Cuadrado, and Pinelli
(`arXiv:2604.09183v1`) under standard Lean axioms:

* Tableau propagation scalars for `shuOsherRK3Tableau` and `rk4Tableau`
  (`shuOsherRK3Tableau_truncation_scalars`, `rk4Tableau_truncation_scalars`), the closed-form
  quartic CFL truncation polynomial of SSP-RK3 (`sspRK3_truncationQuadFactor_eq`,
  `sspRK3_leadingTruncationCoeff_of_secondMoment_zero`), a genuine one-parameter family of
  CFL-independent order-restoring boundary closures parameterised by arbitrary `w₁0 ≠ 1 / 10`
  (`sspRK3ClosureFamily1`, `sspRK3ClosureFamily2`, `sspRK3_nonzero_w0_family_order_restoration`),
  and a counterexample to the literal SSP-RK3 truncation formulas printed in the appendix
  (`appendixTau1Formula`, `appendixTau2Formula`, `appendix_ssprk3_tau_formula_counterexample`).
* Single-node boundary optimisation analysis: a counterexample showing that within the five-point
  closure framework with fixed `standardStencil2`, tuning node `1` alone via
  `singleNodeTunedStencil1` restores $\mathcal{O}(\Delta t^3)$ local error for all CFL ratios
  (`prop_single_node_counterexample`), together with sharp repaired single-node insufficiency
  theorems under four-point node-`1` closures (`sspRK3_single_node_fourPoint_insufficient`),
  nonzero node-`2` second moments (`sspRK3_nonzero_sigma2_single_node_insufficient`), and fixed
  `standardStencil1` at node `1` (`sspRK3_fixed_standardStencil1_insufficient`).
* Fully discrete explicit Runge–Kutta boundary-overwrite stage recursion and step operator for the
  coupled 1D linearised Euler system (`eulerCharSpeed`, `rkEulerBoundaryStages`,
  `rkEulerBoundaryStep`, `eulerLocalTruncationError`), exact characteristic modal decoupling via
  `eulerLeftEigenmatrix` (`eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStages`,
  `eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStep`), and universal $\mathcal{O}(\Delta t^3)$
  spatial order restoration across all three primitive variables under supersonic flow
  (`supersonic_euler_universal_order_restoration_isBigO`).
* Trigonometric traveling-wave benchmark evaluation on
  $u(x, t) = \sin(\pi(x - t))$ (`intended_domain_trigonometric_benchmark`), proving simultaneous
  order reduction for standard and fourth-order Taylor closures and $\mathcal{O}(\Delta t^3)$
  restoration for both `(universalThreeStageClosure1, universalThreeStageClosure2)` and
  `(singleNodeTunedStencil1, standardStencil2)`.

## Main declarations

* `Papers.«arxiv-2604.09183».shuOsherRK3Tableau_truncation_scalars`,
  `Papers.«arxiv-2604.09183».rk4Tableau_truncation_scalars`,
  `Papers.«arxiv-2604.09183».sspRK3_truncationQuadFactor_eq`,
  `Papers.«arxiv-2604.09183».sspRK3ClosureFamily1`,
  `Papers.«arxiv-2604.09183».sspRK3ClosureFamily2`,
  `Papers.«arxiv-2604.09183».sspRK3_nonzero_w0_family_order_restoration`
* `Papers.«arxiv-2604.09183».appendixTau1Formula`,
  `Papers.«arxiv-2604.09183».appendixTau2Formula`,
  `Papers.«arxiv-2604.09183».appendix_ssprk3_tau_formula_counterexample`
* `Papers.«arxiv-2604.09183».singleNodeTunedStencil1`,
  `Papers.«arxiv-2604.09183».prop_single_node_counterexample`,
  `Papers.«arxiv-2604.09183».cfl_inv_relation_injOn`,
  `Papers.«arxiv-2604.09183».sspRK3_single_node_fourPoint_insufficient`,
  `Papers.«arxiv-2604.09183».sspRK3_nonzero_sigma2_single_node_insufficient`,
  `Papers.«arxiv-2604.09183».sspRK3_fixed_standardStencil1_insufficient`
* `Papers.«arxiv-2604.09183».eulerCharSpeed`,
  `Papers.«arxiv-2604.09183».rkEulerBoundaryStages`,
  `Papers.«arxiv-2604.09183».rkEulerBoundaryStep`,
  `Papers.«arxiv-2604.09183».eulerLocalTruncationError`,
  `Papers.«arxiv-2604.09183».eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStep`,
  `Papers.«arxiv-2604.09183».supersonic_euler_universal_order_restoration_isBigO`
* `Papers.«arxiv-2604.09183».intended_domain_trigonometric_benchmark`

## Source correspondence

* `\label{sec:ssprk3}`, `\label{eq:P-val}`–`\label{eq:C1-main}`,
  `\label{eq:G-explicit-f1}`–`\label{eq:G-explicit-ssprk3}`, `\label{sec:rk4-optim}`
  (`main.tex` lines 227–236, 270–305, 421–456):
  `shuOsherRK3Tableau_truncation_scalars`, `rk4Tableau_truncation_scalars`,
  `sspRK3_truncationQuadFactor_eq`, `sspRK3_leadingTruncationCoeff_of_secondMoment_zero`,
  `sspRK3ClosureFamily1`, `sspRK3ClosureFamily2`, `sspRK3_nonzero_w0_family_order_restoration`.
* `\label{app:expansion}`, `\label{eq:app-tau1}`–`\label{eq:C3-full}` (lines 699–815):
  `appendixTau1Formula`, `appendixTau2Formula`, `appendix_ssprk3_tau_formula_counterexample`.
* `\label{prop:single-node}` (lines 307–318): `singleNodeTunedStencil1`,
  `prop_single_node_counterexample`, `cfl_inv_relation_injOn`,
  `sspRK3_single_node_fourPoint_insufficient`, `sspRK3_nonzero_sigma2_single_node_insufficient`,
  `sspRK3_fixed_standardStencil1_insufficient`.
* `\label{sec:euler}`, `\label{eq:euler}` (lines 621–655): `eulerCharSpeed`,
  `rkEulerBoundaryStages`, `rkEulerBoundaryStep`, `eulerLocalTruncationError`,
  `eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStages`,
  `eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStep`,
  `supersonic_euler_universal_order_restoration_isBigO`.
* `\label{tab:bc-shapes}` (lines 484–500): `intended_domain_trigonometric_benchmark`.
-/

@[expose] public section

open scoped Topology Matrix

namespace Papers.arxiv_2604_09183

private theorem fin3_vals :
    (0 : Fin 3).1 = 0 ∧ (1 : Fin 3).1 = 1 ∧ (2 : Fin 3).1 = 2 := ⟨rfl, rfl, rfl⟩

private theorem fin5_vals :
    (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem std1_vals :
    standardStencil1 0 = -3 / 2 ∧ standardStencil1 1 = 2 ∧ standardStencil1 2 = -1 / 2 ∧
      standardStencil1 3 = 0 ∧ standardStencil1 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem std2_vals :
    standardStencil2 0 = 1 / 6 ∧ standardStencil2 1 = -1 ∧ standardStencil2 2 = 1 / 2 ∧
      standardStencil2 3 = 1 / 3 ∧ standardStencil2 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem taylor4_1_vals :
    taylor4Stencil1 0 = -1 / 4 ∧ taylor4Stencil1 1 = -5 / 6 ∧ taylor4Stencil1 2 = 3 / 2 ∧
      taylor4Stencil1 3 = -1 / 2 ∧ taylor4Stencil1 4 = 1 / 12 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem taylor4_2_vals :
    taylor4Stencil2 0 = 1 / 12 ∧ taylor4Stencil2 1 = -2 / 3 ∧ taylor4Stencil2 2 = 0 ∧
      taylor4Stencil2 3 = 2 / 3 ∧ taylor4Stencil2 4 = -1 / 12 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem not_const_mul_sq_isBigO_cube {K : ℝ} (hK : K ≠ 0) :
    ¬ ((fun Δt : ℝ ↦ K * Δt ^ 2) =O[𝓝[>] (0 : ℝ)] (fun Δt : ℝ ↦ Δt ^ 3)) := by
  intro hO
  obtain ⟨C, hCs⟩ := Asymptotics.isBigO_iff.mp hO
  let M : ℝ := max C 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hrpos : 0 < |K| / (2 * M) := div_pos (abs_pos.mpr hK) (mul_pos two_pos hMpos)
  obtain ⟨δ, hbound, hδpos, hδle⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hCs (Ioc_mem_nhdsGT hrpos))
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hδpos] at hbound
  have h1 : |K| * δ ^ 2 ≤ M * δ ^ 3 :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have h2 : |K| ≤ M * δ := by nlinarith [sq_pos_of_pos hδpos]
  have h3 : M * δ ≤ |K| / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hδle hMpos.le
    have hsimp : M * (|K| / (2 * M)) = |K| / 2 := by field_simp [ne_of_gt hMpos]
    linarith
  linarith [abs_pos.mpr hK]

private theorem not_isBigO_cube_of_sub_quad_isBigO {f : ℝ → ℝ} {K : ℝ} (hK : K ≠ 0)
    (hsub : (fun Δt ↦ f Δt - K * Δt ^ 2) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) :
    ¬ (f =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := fun hf ↦
  not_const_mul_sq_isBigO_cube hK
    ((Filter.EventuallyEq.of_eq (funext fun Δt ↦ by ring :
      (fun Δt ↦ K * Δt ^ 2) = fun Δt ↦ f Δt - (f Δt - K * Δt ^ 2))).trans_isBigO (hf.sub hsub))

private theorem interiorStencilOp_sq_const_one_one {w₁ w₂ : Fin 5 → ℝ}
    (hw₁ : (∑ j : Fin 5, w₁ j) = 0) (hw₂ : (∑ j : Fin 5, w₂ j) = 0) :
    ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ (1 : ℝ))) 1 =
      -w₁ 1 * w₁ 0 - w₁ 2 * w₂ 0 + (1 / 30) * w₁ 3 := by
  have hd1 := interiorStencilOp_const_one_at_one w₂ hw₁
  have hd2 := interiorStencilOp_const_one_at_two w₁ hw₂
  obtain ⟨hd3, hd4⟩ := interiorStencilOp_const_one_at_three_four w₁ w₂
  rw [Function.iterate_succ_apply', Function.iterate_one,
    interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_one,
    boundaryStencilRaw_def, Fin.sum_univ_five]
  simp only [fin5_vals, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [hd1, hd2, hd3, hd4]; ring

private theorem interiorStencilOp_sq_const_one_two {w₁ w₂ : Fin 5 → ℝ}
    (hw₁ : (∑ j : Fin 5, w₁ j) = 0) (hw₂ : (∑ j : Fin 5, w₂ j) = 0) :
    ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ (1 : ℝ))) 2 =
      -w₂ 1 * w₁ 0 - w₂ 2 * w₂ 0 + (1 / 30) * w₂ 3 := by
  have hd1 := interiorStencilOp_const_one_at_one w₂ hw₁
  have hd2 := interiorStencilOp_const_one_at_two w₁ hw₂
  obtain ⟨hd3, hd4⟩ := interiorStencilOp_const_one_at_three_four w₁ w₂
  rw [Function.iterate_succ_apply', Function.iterate_one,
    interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_two,
    boundaryStencilRaw_def, Fin.sum_univ_five]
  simp only [fin5_vals, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [hd1, hd2, hd3, hd4]; ring

/-! ### 1. SSP-RK3 and RK4 Tableau Scalars, Closed-Form Truncation, and Appendix Counterexample -/

/-- Complete evaluation of the boundary-truncation tableau scalars `coeffP`, `coeffQ`, `coeffR`,
`coeffS`, `alphaCoeff`, and `betaCoeff` for the 3-stage Shu–Osher SSP-RK3 Butcher tableau. -/
theorem shuOsherRK3Tableau_truncation_scalars :
    coeffP shuOsherRK3Tableau = 0 ∧
      coeffQ shuOsherRK3Tableau = 1 / 6 ∧
      coeffR shuOsherRK3Tableau = 1 / 6 ∧
      coeffS shuOsherRK3Tableau = 0 ∧
      alphaCoeff shuOsherRK3Tableau 0 = 0 ∧
      alphaCoeff shuOsherRK3Tableau 1 = -1 / 12 ∧
      (∀ r ≥ 2, alphaCoeff shuOsherRK3Tableau r = 0) ∧
      betaCoeff shuOsherRK3Tableau 0 = 1 / 2 ∧
      betaCoeff shuOsherRK3Tableau 1 = -1 / 6 ∧
      (∀ r ≥ 2, betaCoeff shuOsherRK3Tableau r = 0) := by
  have hOrd3 := shuOsherRK3Tableau_isOrderThree
  have hExp := shuOsherRK3Tableau_isExplicit
  have hNode := shuOsherRK3Tableau_isNodeConsistent
  have hP : coeffP shuOsherRK3Tableau = 0 := coeffP_eq_zero_of_isOrderTwo hOrd3.isOrderTwo
  have hQ : coeffQ shuOsherRK3Tableau = 1 / 6 := coeffQ_eq_one_sixth_of_isOrderThree hOrd3
  have hR : coeffR shuOsherRK3Tableau = 1 / 6 :=
    coeffR_eq_one_sixth_of_isExplicit_isOrderThree hExp hOrd3
  have hS : coeffS shuOsherRK3Tableau = 0 := by
    simp only [coeffS_def, Fin.sum_univ_three, fin3_vals, shuOsherRK3Tableau_weights_zero,
      shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two,
      shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_two_zero,
      shuOsherRK3Tableau_matrix_two_one, shuOsherRK3Tableau_nodes_zero,
      shuOsherRK3Tableau_nodes_one]
    norm_num
  have ha0 : alphaCoeff shuOsherRK3Tableau 0 = 0 := by rw [alphaCoeff_zero, hQ, hR, sub_self]
  have ha1 : alphaCoeff shuOsherRK3Tableau 1 = -1 / 12 := by
    rw [alphaCoeff_one, hS]
    simp only [strictMatrixMulVec_def, Fin.sum_univ_three, fin3_vals,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_nodes_zero, shuOsherRK3Tableau_nodes_one]
    norm_num
  have hb0 : betaCoeff shuOsherRK3Tableau 0 = 1 / 2 := by
    rw [betaCoeff_def, pow_zero, one_mul]
    exact (ButcherTableau.isOrderTwo_iff.mp hOrd3.isOrderTwo).2
  have hb1 : betaCoeff shuOsherRK3Tableau 1 = -1 / 6 := by
    have hcR : coeffR shuOsherRK3Tableau = ∑ k : Fin 3,
        shuOsherRK3Tableau.weights k * strictMatrixMulVec shuOsherRK3Tableau
          shuOsherRK3Tableau.nodes k := rfl
    rw [betaCoeff_def, pow_one, Function.iterate_one, ← hcR, hR]; ring
  have hc0 : ∀ j : Fin 3, j.1 = 0 → shuOsherRK3Tableau.nodes j = 0 := fun j hj ↦ by
    fin_cases j <;> simp_all
  have hb_ge : ∀ r ≥ 2, betaCoeff shuOsherRK3Tableau r = 0 := fun r hr ↦ by
    rw [betaCoeff_def]
    have h0 : (∑ k : Fin 3, shuOsherRK3Tableau.weights k *
        ((strictMatrixMulVec shuOsherRK3Tableau)^[r] shuOsherRK3Tableau.nodes k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [strictMatrixMulVec_iterate_eq_zero_of_le_of_zero _ hc0 r (by omega), mul_zero]
    rw [h0, mul_zero]
  exact ⟨hP, hQ, hR, hS, ha0, ha1,
    fun r hr ↦ alphaCoeff_eq_zero_of_le_three le_rfl hExp hNode hr, hb0, hb1, hb_ge⟩

/-- Complete evaluation of the boundary-truncation tableau scalars `coeffP`, `coeffQ`, `coeffR`,
`coeffS`, `alphaCoeff`, and `betaCoeff` for the classical 4-stage Runge–Kutta tableau `rk4Tableau`
(whose non-vanishing two-stage defect propagation weight is `alphaCoeff rk4Tableau 2 = 1 / 96`). -/
theorem rk4Tableau_truncation_scalars :
    coeffP rk4Tableau = 0 ∧
      coeffQ rk4Tableau = 1 / 6 ∧
      coeffR rk4Tableau = 1 / 6 ∧
      coeffS rk4Tableau = 1 / 24 ∧
      alphaCoeff rk4Tableau 0 = 0 ∧
      alphaCoeff rk4Tableau 1 = 0 ∧
      alphaCoeff rk4Tableau 2 = 1 / 96 ∧
      (∀ r ≥ 3, alphaCoeff rk4Tableau r = 0) ∧
      betaCoeff rk4Tableau 0 = 1 / 2 ∧
      betaCoeff rk4Tableau 1 = -1 / 6 ∧
      betaCoeff rk4Tableau 2 = 1 / 24 ∧
      (∀ r ≥ 3, betaCoeff rk4Tableau r = 0) := by
  have hOrd3 := rk4Tableau_isOrderFour.isOrderThree
  have hExp := rk4Tableau_isExplicit
  have hP : coeffP rk4Tableau = 0 := coeffP_eq_zero_of_isOrderTwo hOrd3.isOrderTwo
  have hQ : coeffQ rk4Tableau = 1 / 6 := coeffQ_eq_one_sixth_of_isOrderThree hOrd3
  have hR : coeffR rk4Tableau = 1 / 6 := coeffR_eq_one_sixth_of_isExplicit_isOrderThree hExp hOrd3
  have hm20 : rk4Tableau.matrix 2 0 = 0 := rfl
  have hm30 : rk4Tableau.matrix 3 0 = 0 := rfl
  have hm31 : rk4Tableau.matrix 3 1 = 0 := rfl
  have hmul : ∀ v : Fin 4 → ℝ,
      strictMatrixMulVec rk4Tableau v = ![(0 : ℝ), (1 / 2) * v 0, (1 / 2) * v 1, v 2] := fun v ↦ by
    ext k; rw [strictMatrixMulVec_def, Fin.sum_univ_four]
    fin_cases k
    · simp
    · simp [Fin.isValue]
    · simp [Fin.isValue, hm20]
    · simp [Fin.isValue, hm30, hm31]
  have hAc : strictMatrixMulVec rk4Tableau rk4Tableau.nodes = ![0, 0, 1 / 4, 1 / 2] := by
    rw [hmul]; ext k; fin_cases k <;> simp [Fin.isValue]; norm_num
  have hA2c : (strictMatrixMulVec rk4Tableau)^[2] rk4Tableau.nodes = ![0, 0, 0, 1 / 4] := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hAc, hmul]
    ext k; fin_cases k <;> norm_num
  have hS : coeffS rk4Tableau = 1 / 24 := by
    have hcS : coeffS rk4Tableau = ∑ k : Fin 4,
        rk4Tableau.weights k * ((strictMatrixMulVec rk4Tableau)^[2] rk4Tableau.nodes k) := rfl
    rw [hcS, hA2c, Fin.sum_univ_four]
    simp only [rk4Tableau_weights_zero, rk4Tableau_weights_one, rk4Tableau_weights_two,
      rk4Tableau_weights_three]; norm_num
  have ha0 : alphaCoeff rk4Tableau 0 = 0 := by rw [alphaCoeff_zero, hQ, hR, sub_self]
  have hd : stageDefect2 rk4Tableau = ![0, -1 / 8, 1 / 8, 0] := by
    ext k; rw [stageDefect2_def, hAc]
    fin_cases k <;> simp [Fin.isValue] <;> norm_num
  have hAd : strictMatrixMulVec rk4Tableau (stageDefect2 rk4Tableau) = ![0, 0, -1 / 16, 1 / 8] := by
    rw [hd, hmul]; ext k; fin_cases k <;> norm_num
  have hA2d : (strictMatrixMulVec rk4Tableau)^[2] (stageDefect2 rk4Tableau) =
      ![0, 0, 0, -1 / 16] := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hAd, hmul]
    ext k; fin_cases k <;> norm_num
  have ha1 : alphaCoeff rk4Tableau 1 = 0 := by
    rw [alphaCoeff_def, Function.iterate_one, hAd, Fin.sum_univ_four]
    simp only [rk4Tableau_weights_zero, rk4Tableau_weights_one, rk4Tableau_weights_two,
      rk4Tableau_weights_three]; norm_num
  have ha2 : alphaCoeff rk4Tableau 2 = 1 / 96 := by
    rw [alphaCoeff_def, hA2d, Fin.sum_univ_four]
    simp only [rk4Tableau_weights_zero, rk4Tableau_weights_one, rk4Tableau_weights_two,
      rk4Tableau_weights_three]; norm_num
  have hd0 : ∀ j : Fin 4, j.1 = 0 → stageDefect2 rk4Tableau j = 0 := fun j hj ↦ by
    rw [hd]; fin_cases j <;> simp_all
  have ha_ge : ∀ r ≥ 3, alphaCoeff rk4Tableau r = 0 := fun r hr ↦ by
    rw [alphaCoeff_def]
    have h0 : (∑ k : Fin 4, rk4Tableau.weights k *
        ((strictMatrixMulVec rk4Tableau)^[r] (stageDefect2 rk4Tableau) k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [strictMatrixMulVec_iterate_eq_zero_of_le_of_zero _ hd0 r (by omega), mul_zero]
    rw [h0, mul_zero]
  have hb0 : betaCoeff rk4Tableau 0 = 1 / 2 := by
    rw [betaCoeff_def, pow_zero, one_mul]
    exact (ButcherTableau.isOrderTwo_iff.mp hOrd3.isOrderTwo).2
  have hb1 : betaCoeff rk4Tableau 1 = -1 / 6 := by
    have hcR : coeffR rk4Tableau = ∑ k : Fin 4,
        rk4Tableau.weights k * strictMatrixMulVec rk4Tableau rk4Tableau.nodes k := rfl
    rw [betaCoeff_def, pow_one, Function.iterate_one, ← hcR, hR]; ring
  have hb2 : betaCoeff rk4Tableau 2 = 1 / 24 := by
    rw [betaCoeff_def, hA2c, Fin.sum_univ_four]
    simp only [rk4Tableau_weights_zero, rk4Tableau_weights_one, rk4Tableau_weights_two,
      rk4Tableau_weights_three]; norm_num
  have hc0 : ∀ j : Fin 4, j.1 = 0 → rk4Tableau.nodes j = 0 := fun j hj ↦ by
    fin_cases j <;> simp_all
  have hb_ge : ∀ r ≥ 3, betaCoeff rk4Tableau r = 0 := fun r hr ↦ by
    rw [betaCoeff_def]
    have h0 : (∑ k : Fin 4, rk4Tableau.weights k *
        ((strictMatrixMulVec rk4Tableau)^[r] rk4Tableau.nodes k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [strictMatrixMulVec_iterate_eq_zero_of_le_of_zero _ hc0 r (by omega), mul_zero]
    rw [h0, mul_zero]
  exact ⟨hP, hQ, hR, hS, ha0, ha1, ha2, ha_ge, hb0, hb1, hb2, hb_ge⟩

/-- Closed-form quartic CFL polynomial expansion of `truncationQuadFactor` for
`shuOsherRK3Tableau`. -/
theorem sspRK3_truncationQuadFactor_eq (w₁ w₂ : Fin 5 → ℝ) (lam : ℝ) (m : ℕ) :
    truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m =
      -lam * secondMomentVec w₁ w₂ m +
        (1 / 2) * lam ^ 2 * interiorStencilOp w₁ w₂ (secondMomentVec w₁ w₂) m -
        (1 / 6) * lam ^ 3 * ((interiorStencilOp w₁ w₂)^[2] (secondMomentVec w₁ w₂) m) -
        (1 / 12) * lam ^ 4 * ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ 1) m) := by
  obtain ⟨hP, -, -, -, ha0, ha1, ha_ge, hb0, hb1, hb_ge⟩ := shuOsherRK3Tableau_truncation_scalars
  have hb_sum : (∑ k : Fin 3, shuOsherRK3Tableau.weights k) = 1 :=
    ButcherTableau.isOrderOne_iff.mp shuOsherRK3Tableau_isOrderThree.isOrderOne
  rw [truncationQuadFactor_def, hP, hb_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ha0, ha1, ha_ge 2 le_rfl, hb0, hb1, hb_ge 2 le_rfl]
  simp only [show 0 + 1 = 1 from rfl, show 1 + 1 = 2 from rfl, Function.iterate_one]
  ring

/-- Specialization of `truncationQuadFactor` and `leadingTruncationCoeff` for `shuOsherRK3Tableau`
when both near-boundary second-moment coefficients vanish. -/
theorem sspRK3_leadingTruncationCoeff_of_secondMoment_zero {w₁ w₂ : Fin 5 → ℝ}
    (hσ1 : secondMomentCoeff 1 w₁ = 0) (hσ2 : secondMomentCoeff 2 w₂ = 0)
    {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) :
    truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m =
        -(1 / 12) * lam ^ 4 * ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ 1) m) ∧
      leadingTruncationCoeff shuOsherRK3Tableau w₁ w₂ lam m =
        -(1 / 12) * lam ^ 2 * ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ 1) m) := by
  have hσ0 : secondMomentVec w₁ w₂ = fun _ ↦ 0 := by
    ext j; rcases j with _ | _ | _ | k <;> simp [hσ1, hσ2]
  have hquad : truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m =
      -(1 / 12) * lam ^ 4 * ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ 1) m) := by
    rw [sspRK3_truncationQuadFactor_eq, hσ0, interiorStencilOp_zero_right,
      interiorStencilOp_iterate_zero w₁ w₂ 1 m]
    ring
  refine ⟨hquad, ?_⟩
  rw [leadingTruncationCoeff_def, hquad]
  field_simp [hlam]

/-- Node-`1` member of the one-parameter family of CFL-independent consistent SSP-RK3
order-restoring closures parameterised by the boundary weight `w₁0 ≠ 1 / 10`. -/
noncomputable def sspRK3ClosureFamily1 (w₁0 : ℝ) : Fin 5 → ℝ :=
  makeConsistentStencil 1 w₁0 0 ((1 - 88 * w₁0 - 180 * w₁0 ^ 2) / (60 * w₁0 - 6))

theorem sspRK3ClosureFamily1_def (w₁0 : ℝ) :
    sspRK3ClosureFamily1 w₁0 =
      makeConsistentStencil 1 w₁0 0 ((1 - 88 * w₁0 - 180 * w₁0 ^ 2) / (60 * w₁0 - 6)) := rfl

/-- Node-`2` member of the one-parameter family of CFL-independent consistent SSP-RK3
order-restoring closures parameterised by the node-`1` boundary weight `w₁0 ≠ 1 / 10`. -/
noncomputable def sspRK3ClosureFamily2 (w₁0 : ℝ) : Fin 5 → ℝ :=
  makeConsistentStencil 2 0 0 ((-1 - 30 * w₁0) / (60 * w₁0 - 6))

theorem sspRK3ClosureFamily2_def (w₁0 : ℝ) :
    sspRK3ClosureFamily2 w₁0 =
      makeConsistentStencil 2 0 0 ((-1 - 30 * w₁0) / (60 * w₁0 - 6)) := rfl

/-- **One-Parameter Non-Zero Boundary-Weight Order-Restoration Family**: for every boundary weight
`w₁0 ≠ 1 / 10`, `(sspRK3ClosureFamily1 w₁0, sspRK3ClosureFamily2 w₁0)` lies in
`consistencyAffineSubspace`, realizes `w₁ 0 = w₁0` with zero second moments, makes
`truncationQuadFactor shuOsherRK3Tableau … lam m = 0` identically for all `lam : ℝ` and
`m ∈ {1, 2}`, and restores $\mathcal{O}(\Delta t^3)$ local truncation error on every $C^3$
advection solution for all `c > 0` and `lam > 0`. -/
theorem sspRK3_nonzero_w0_family_order_restoration {w₁0 : ℝ} (hw₁0 : w₁0 ≠ 1 / 10) :
    (sspRK3ClosureFamily1 w₁0, sspRK3ClosureFamily2 w₁0) ∈ consistencyAffineSubspace ∧
      sspRK3ClosureFamily1 w₁0 0 = w₁0 ∧
      sspRK3ClosureFamily2 w₁0 0 = 0 ∧
      secondMomentCoeff 1 (sspRK3ClosureFamily1 w₁0) = 0 ∧
      secondMomentCoeff 2 (sspRK3ClosureFamily2 w₁0) = 0 ∧
      (∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
        truncationQuadFactor shuOsherRK3Tableau
          (sspRK3ClosureFamily1 w₁0) (sspRK3ClosureFamily2 w₁0) lam m = 0) ∧
      (∀ {c lam : ℝ}, 0 < c → 0 < lam → ∀ {u : ℝ × ℝ → ℝ}, ContDiff ℝ 3 u →
        (∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0) →
        ∀ (tₙ : ℝ), ∀ {m : ℕ}, m ∈ ({1, 2} : Set ℕ) →
          (fun Δt ↦ localTruncationError shuOsherRK3Tableau c
            (sspRK3ClosureFamily1 w₁0) (sspRK3ClosureFamily2 w₁0) (c * Δt / lam) Δt u tₙ m)
            =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  let a₁ := (1 - 88 * w₁0 - 180 * w₁0 ^ 2) / (60 * w₁0 - 6)
  let a₂ := (-1 - 30 * w₁0) / (60 * w₁0 - 6)
  let w₁ := sspRK3ClosureFamily1 w₁0
  let w₂ := sspRK3ClosureFamily2 w₁0
  have hden : 60 * w₁0 - 6 ≠ 0 := fun h ↦ hw₁0 (by linarith)
  have ha₁ : (60 * w₁0 - 6) * a₁ = 1 - 88 * w₁0 - 180 * w₁0 ^ 2 := mul_div_cancel₀ _ hden
  have ha₂ : (60 * w₁0 - 6) * a₂ = -1 - 30 * w₁0 := mul_div_cancel₀ _ hden
  have hw₁_eq : w₁ = makeConsistentStencil 1 w₁0 0 a₁ := rfl
  have hw₂_eq : w₂ = makeConsistentStencil 2 0 0 a₂ := rfl
  have hw1 : IsConsistentBoundaryStencil 1 w₁ :=
    isConsistentBoundaryStencil_makeConsistentStencil 1 w₁0 0 a₁
  have hw2 : IsConsistentBoundaryStencil 2 w₂ :=
    isConsistentBoundaryStencil_makeConsistentStencil 2 0 0 a₂
  have hp : (w₁, w₂) ∈ consistencyAffineSubspace := ⟨hw1, hw2⟩
  have hσ1 : secondMomentCoeff 1 w₁ = 0 := secondMomentCoeff_makeConsistentStencil 1 _ 0 _
  have hσ2 : secondMomentCoeff 2 w₂ = 0 := secondMomentCoeff_makeConsistentStencil 2 _ 0 _
  have hD2_1 : ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ (1 : ℝ))) 1 = 0 := by
    rw [interiorStencilOp_sq_const_one_one hw1.1 hw2.1, hw₁_eq, hw₂_eq]
    simp only [makeConsistentStencil_zero, makeConsistentStencil_one, makeConsistentStencil_two,
      makeConsistentStencil_three]
    calc _ = (1 / 60) * ((60 * w₁0 - 6) * a₁ + 180 * w₁0 ^ 2 + 88 * w₁0 - 1) := by norm_num; ring
      _ = 0 := by rw [ha₁]; ring
  have hD2_2 : ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ (1 : ℝ))) 2 = 0 := by
    rw [interiorStencilOp_sq_const_one_two hw1.1 hw2.1, hw₁_eq, hw₂_eq]
    simp only [makeConsistentStencil_zero, makeConsistentStencil_one, makeConsistentStencil_two,
      makeConsistentStencil_three]
    calc _ = (1 / 60) * ((60 * w₁0 - 6) * a₂ + 30 * w₁0 + 1) := by norm_num; ring
      _ = 0 := by rw [ha₂]; ring
  have hquad : ∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
      truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m = 0 := fun lam m hm ↦ by
    have hσ0 : secondMomentVec w₁ w₂ = fun _ ↦ 0 := by
      ext j; rcases j with _ | _ | _ | k <;> simp [hσ1, hσ2]
    rw [sspRK3_truncationQuadFactor_eq, hσ0, interiorStencilOp_zero_right,
      interiorStencilOp_iterate_zero w₁ w₂ 1 m]
    rcases hm with rfl | rfl <;> [rw [hD2_1]; rw [hD2_2]] <;> ring
  refine ⟨hp, rfl, rfl, hσ1, hσ2, hquad, fun {c lam} hc hlam {u} hu hpde tₙ {m} hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  have hbigO := general_rk_boundary_truncation_isBigO shuOsherRK3Tableau_isExplicit
    shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne
    hc hlam hp hu hpde tₙ hm1
  have hlead : leadingTruncationCoeff shuOsherRK3Tableau w₁ w₂ lam m = 0 := by
    rw [leadingTruncationCoeff_def, hquad lam m hm, mul_zero]
  simpa [hlead] using hbigO

/-- Concrete instantiations of `(sspRK3ClosureFamily1, sspRK3ClosureFamily2)` at `w₁0 = 0`
(recovering `(universalThreeStageClosure1, universalThreeStageClosure2)`), `w₁0 = -1`, and
`w₁0 = -3813 / 10000`. -/
theorem sspRK3_closureFamily_benchmark_instances :
    sspRK3ClosureFamily1 0 = universalThreeStageClosure1 ∧
      sspRK3ClosureFamily2 0 = universalThreeStageClosure2 ∧
      (-1 : ℝ) ≠ 1 / 10 ∧
      (-3813 / 10000 : ℝ) ≠ 1 / 10 ∧
      (∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
        truncationQuadFactor shuOsherRK3Tableau
          (sspRK3ClosureFamily1 (-1)) (sspRK3ClosureFamily2 (-1)) lam m = 0) ∧
      (∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
        truncationQuadFactor shuOsherRK3Tableau
          (sspRK3ClosureFamily1 (-3813 / 10000)) (sspRK3ClosureFamily2 (-3813 / 10000)) lam m =
            0) := by
  refine ⟨?_, ?_, by norm_num, by norm_num,
    (sspRK3_nonzero_w0_family_order_restoration (by norm_num)).2.2.2.2.2.1,
    (sspRK3_nonzero_w0_family_order_restoration (by norm_num)).2.2.2.2.2.1⟩
  · ext i; fin_cases i <;>
      (simp only [sspRK3ClosureFamily1, universalThreeStageClosure1_def, makeConsistentStencil_def]
       norm_num)
  · ext i; fin_cases i <;>
      (simp only [sspRK3ClosureFamily2, universalThreeStageClosure2_def, makeConsistentStencil_def]
       norm_num)

/-- Candidate node-`1` SSP-RK3 quadratic local truncation expression
$-c \sigma_1 \Delta x \Delta t\, u_{xx} + \Delta t^2 \left[\frac{1}{6} g_{tt} -
\frac{2\lambda}{3} w_0^{(1)} g_{tt}\right]$ using only the boundary weight $w_0^{(1)}$. -/
noncomputable def appendixTau1Formula (c : ℝ) (w₁ : Fin 5 → ℝ) (Δx Δt uxx gtt : ℝ) : ℝ :=
  -c * secondMomentCoeff 1 w₁ * Δx * Δt * uxx +
    Δt ^ 2 * ((1 / 6) * gtt - (2 * (c * Δt / Δx) / 3) * w₁ 0 * gtt)

theorem appendixTau1Formula_def (c : ℝ) (w₁ : Fin 5 → ℝ) (Δx Δt uxx gtt : ℝ) :
    appendixTau1Formula c w₁ Δx Δt uxx gtt =
      -c * secondMomentCoeff 1 w₁ * Δx * Δt * uxx +
        Δt ^ 2 * ((1 / 6) * gtt - (2 * (c * Δt / Δx) / 3) * w₁ 0 * gtt) := rfl

/-- Candidate node-`2` SSP-RK3 quadratic local truncation expression
$-c \sigma_2 \Delta x \Delta t\, u_{xx} + \Delta t^2 \left[\frac{1}{6} g_{tt} -
\frac{2\lambda}{3} w_0^{(2)} g_{tt} - \frac{\lambda}{3} w_0^{(1)} g_{tt}\right]$ using only the
boundary weights $(w_0^{(1)}, w_0^{(2)})$. -/
noncomputable def appendixTau2Formula (c : ℝ) (w₁ w₂ : Fin 5 → ℝ) (Δx Δt uxx gtt : ℝ) : ℝ :=
  -c * secondMomentCoeff 2 w₂ * Δx * Δt * uxx +
    Δt ^ 2 *
      ((1 / 6) * gtt - (2 * (c * Δt / Δx) / 3) * w₂ 0 * gtt -
        ((c * Δt / Δx) / 3) * w₁ 0 * gtt)

theorem appendixTau2Formula_def (c : ℝ) (w₁ w₂ : Fin 5 → ℝ) (Δx Δt uxx gtt : ℝ) :
    appendixTau2Formula c w₁ w₂ Δx Δt uxx gtt =
      -c * secondMomentCoeff 2 w₂ * Δx * Δt * uxx +
        Δt ^ 2 *
          ((1 / 6) * gtt - (2 * (c * Δt / Δx) / 3) * w₂ 0 * gtt -
            ((c * Δt / Δx) / 3) * w₁ 0 * gtt) := rfl

/-- Counterexample refuting `appendixTau1Formula` and `appendixTau2Formula` on `shuOsherRK3Tableau`
paired with consistent fourth-order Taylor closures `(taylor4Stencil1, taylor4Stencil2)` at
`c = 1`, CFL `lam = 1 / 2` (`Δx = 2 * Δt`), and smooth advection wave
`u(x, t) = (1 / 2) * (x - t) ^ 2` at `tₙ = 0` (`u_{xx} = 1`, `g_{tt} = 1`): the discrepancies
equal `(-233 / 960) * Δt ^ 2` at node `1` and `(-767 / 4320) * Δt ^ 2` at node `2`, neither of
which is `=O[𝓝[>] 0] (fun Δt ↦ Δt ^ 3)`. -/
theorem appendix_ssprk3_tau_formula_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1 - p.2) ^ 2
    IsConsistentClosurePair taylor4Stencil1 taylor4Stencil2 ∧
      ContDiff ℝ 3 u ∧
      (∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + 1 * deriv (fun ξ ↦ u (ξ, t)) x = 0) ∧
      (∀ x : ℝ, iteratedDeriv 2 (fun ξ ↦ u (ξ, 0)) x = 1) ∧
      iteratedDeriv 2 (fun τ ↦ u (0, τ)) 0 = 1 ∧
      (∀ Δt > 0,
        localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0 1
          - appendixTau1Formula 1 taylor4Stencil1 (2 * Δt) Δt 1 1 =
          (-233 / 960) * Δt ^ 2) ∧
      (∀ Δt > 0,
        localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0 2
          - appendixTau2Formula 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt 1 1 =
          (-767 / 4320) * Δt ^ 2) ∧
      ¬ ((fun Δt : ℝ ↦
          localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0
            1 - appendixTau1Formula 1 taylor4Stencil1 (2 * Δt) Δt 1 1)
        =O[𝓝[>] (0 : ℝ)] (fun Δt : ℝ ↦ Δt ^ 3)) ∧
      ¬ ((fun Δt : ℝ ↦
          localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0
            2 - appendixTau2Formula 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt 1 1)
        =O[𝓝[>] (0 : ℝ)] (fun Δt : ℝ ↦ Δt ^ 3)) := by
  intro u
  have hw := isConsistentClosurePair_taylor4
  have hu_smooth : ContDiff ℝ 3 u :=
    contDiff_const.mul ((contDiff_fst.sub contDiff_snd).pow 2)
  have hdt : ∀ x t : ℝ, deriv (fun τ ↦ (1 / 2 : ℝ) * (x - τ) ^ 2) t = t - x := fun x t ↦ by
    have h1 := ((hasDerivAt_const t x).sub (hasDerivAt_id t)).mul
      ((hasDerivAt_const t x).sub (hasDerivAt_id t))
    have h2 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ((x - τ) * (x - τ)))
        ((1 / 2 : ℝ) * ((0 - 1) * (x - t) + (x - t) * (0 - 1))) t := h1.const_mul (1 / 2 : ℝ)
    have hfn : (fun τ : ℝ ↦ (1 / 2 : ℝ) * (x - τ) ^ 2) =
        fun τ ↦ (1 / 2 : ℝ) * ((x - τ) * (x - τ)) := by ext τ; ring
    rw [hfn, h2.deriv]; ring
  have hdx : ∀ x t : ℝ, deriv (fun ξ ↦ (1 / 2 : ℝ) * (ξ - t) ^ 2) x = x - t := fun x t ↦ by
    have h1 := ((hasDerivAt_id x).sub_const t).mul ((hasDerivAt_id x).sub_const t)
    have h2 : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * ((ξ - t) * (ξ - t)))
        ((1 / 2 : ℝ) * (1 * (x - t) + (x - t) * 1)) x := h1.const_mul (1 / 2 : ℝ)
    have hfn : (fun ξ : ℝ ↦ (1 / 2 : ℝ) * (ξ - t) ^ 2) =
        fun ξ ↦ (1 / 2 : ℝ) * ((ξ - t) * (ξ - t)) := by ext ξ; ring
    rw [hfn, h2.deriv]; ring
  have hu_pde : ∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + 1 * deriv (fun ξ ↦ u (ξ, t)) x = 0 := by
    intro x t; dsimp [u]; rw [hdt, hdx]; ring
  have huxx : ∀ x : ℝ, iteratedDeriv 2 (fun ξ ↦ u (ξ, 0)) x = 1 := fun x ↦ by
    have hd1 : deriv (fun ξ ↦ (1 / 2 : ℝ) * (ξ - 0) ^ 2) = fun ξ ↦ ξ := by
      ext ξ; rw [hdx ξ 0]; ring
    dsimp [u]; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_id'']
  have hgtt : iteratedDeriv 2 (fun τ ↦ u (0, τ)) 0 = 1 := by
    have hd1 : deriv (fun τ ↦ (1 / 2 : ℝ) * (0 - τ) ^ 2) = fun τ ↦ τ := by
      ext τ; rw [hdt 0 τ]; ring
    dsimp [u]; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_id'']
  obtain ⟨ht1_0, ht1_1, ht1_2, ht1_3, -⟩ := taylor4_1_vals
  obtain ⟨ht2_0, ht2_1, ht2_2, ht2_3, -⟩ := taylor4_2_vals
  have hD2_1 : ((interiorStencilOp taylor4Stencil1 taylor4Stencil2)^[2] (fun _ ↦ (1 : ℝ))) 1 =
      -7 / 20 := by
    rw [interiorStencilOp_sq_const_one_one hw.1.1 hw.2.1, ht1_0, ht1_1, ht1_2, ht1_3, ht2_0]
    norm_num
  have hD2_2 : ((interiorStencilOp taylor4Stencil1 taylor4Stencil2)^[2] (fun _ ↦ (1 : ℝ))) 2 =
      -13 / 90 := by
    rw [interiorStencilOp_sq_const_one_two hw.1.1 hw.2.1, ht1_0, ht2_0, ht2_1, ht2_2, ht2_3]
    norm_num
  have hu_wave : u = fun p ↦ (1 / 2) * (1 : ℝ) * (p.1 - 1 * (p.2 - 0)) ^ 2 := by
    ext; dsimp [u]; ring
  have hdiff1 : ∀ Δt > 0,
      localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0 1 -
        appendixTau1Formula 1 taylor4Stencil1 (2 * Δt) Δt 1 1 = (-233 / 960) * Δt ^ 2 := by
    intro Δt hΔt
    have h2Δt : 2 * Δt ≠ 0 := by linarith
    have hratio : 1 * Δt / (2 * Δt) = (1 / 2 : ℝ) := by field_simp [ne_of_gt hΔt]
    rw [hu_wave, localTruncationError_quadWave shuOsherRK3Tableau_isExplicit
        shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne 1 hw h2Δt Δt
        0 1 (by omega), hratio,
      (sspRK3_leadingTruncationCoeff_of_secondMoment_zero secondMomentCoeff_taylor4Stencil1
        secondMomentCoeff_taylor4Stencil2 (by norm_num : (1 / 2 : ℝ) ≠ 0) 1).1,
      hD2_1, appendixTau1Formula_def, secondMomentCoeff_taylor4Stencil1,
      show taylor4Stencil1 0 = -1 / 4 from rfl, hratio]
    ring
  have hdiff2 : ∀ Δt > 0,
      localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0 2 -
        appendixTau2Formula 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt 1 1 =
        (-767 / 4320) * Δt ^ 2 := by
    intro Δt hΔt
    have h2Δt : 2 * Δt ≠ 0 := by linarith
    have hratio : 1 * Δt / (2 * Δt) = (1 / 2 : ℝ) := by field_simp [ne_of_gt hΔt]
    rw [hu_wave, localTruncationError_quadWave shuOsherRK3Tableau_isExplicit
        shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne 1 hw h2Δt Δt
        0 1 (by omega), hratio,
      (sspRK3_leadingTruncationCoeff_of_secondMoment_zero secondMomentCoeff_taylor4Stencil1
        secondMomentCoeff_taylor4Stencil2 (by norm_num : (1 / 2 : ℝ) ≠ 0) 2).1,
      hD2_2, appendixTau2Formula_def, secondMomentCoeff_taylor4Stencil2,
      show taylor4Stencil1 0 = -1 / 4 from rfl, show taylor4Stencil2 0 = 1 / 12 from rfl, hratio]
    ring
  refine ⟨hw, hu_smooth, hu_pde, huxx, hgtt, hdiff1, hdiff2, fun hO ↦ ?_, fun hO ↦ ?_⟩
  · have hev : Filter.EventuallyEq (𝓝[>] (0 : ℝ)) (fun Δt : ℝ ↦ (-233 / 960 : ℝ) * Δt ^ 2) _ :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun Δt hΔt ↦ (hdiff1 Δt hΔt).symm
    exact not_const_mul_sq_isBigO_cube (by norm_num) (hev.trans_isBigO hO)
  · have hev : Filter.EventuallyEq (𝓝[>] (0 : ℝ)) (fun Δt : ℝ ↦ (-767 / 4320 : ℝ) * Δt ^ 2) _ :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun Δt hΔt ↦ (hdiff2 Δt hΔt).symm
    exact not_const_mul_sq_isBigO_cube (by norm_num) (hev.trans_isBigO hO)

/-! ### 2. Single-Node Optimisation: 5-Point Counterexample and Sharp Repaired Classification -/

/-- Five-point CFL-independent consistent node-`1` closure
`makeConsistentStencil 1 (13 / 180) 0 (-2857 / 5700)` that cancels SSP-RK3 $\mathcal{O}(\Delta t^2)$
boundary contamination at both `m = 1` and `m = 2` when `D_2` is fixed to `standardStencil2`. -/
noncomputable def singleNodeTunedStencil1 : Fin 5 → ℝ :=
  makeConsistentStencil 1 (13 / 180) 0 (-2857 / 5700)

theorem singleNodeTunedStencil1_def :
    singleNodeTunedStencil1 = makeConsistentStencil 1 (13 / 180) 0 (-2857 / 5700) := rfl

/-- Counterexample showing that within the 5-point closure manifold `consistencyAffineSubspace`,
fixing `D_2` to the Taylor-derived stencil `standardStencil2` (with CFL-independent boundary weight
`1 / 6`) does not preclude uniform CFL-independent SSP-RK3 order restoration: pairing `D_1 =
singleNodeTunedStencil1` with `standardStencil2` makes `truncationQuadFactor` vanish identically at
`m ∈ {1, 2}` for all `lam : ℝ` and achieves $\mathcal{O}(\Delta t^3)$ local truncation error for
every `c > 0`, `lam > 0`, and $C^3$ advection solution `u`. -/
theorem prop_single_node_counterexample :
    (singleNodeTunedStencil1, standardStencil2) ∈ consistencyAffineSubspace ∧
      standardStencil2 0 = 1 / 6 ∧
      secondMomentCoeff 2 standardStencil2 = 0 ∧
      (∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
        truncationQuadFactor shuOsherRK3Tableau singleNodeTunedStencil1 standardStencil2 lam m =
          0) ∧
      (∀ {c lam : ℝ}, 0 < c → 0 < lam → ∀ {u : ℝ × ℝ → ℝ}, ContDiff ℝ 3 u →
        (∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0) →
        ∀ (tₙ : ℝ), ∀ {m : ℕ}, m ∈ ({1, 2} : Set ℕ) →
          (fun Δt ↦ localTruncationError shuOsherRK3Tableau c singleNodeTunedStencil1
            standardStencil2 (c * Δt / lam) Δt u tₙ m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  have hw1 : IsConsistentBoundaryStencil 1 singleNodeTunedStencil1 :=
    isConsistentBoundaryStencil_makeConsistentStencil 1 (13 / 180) 0 (-2857 / 5700)
  have hw2 := isConsistentBoundaryStencil_standardStencil2
  have hp : (singleNodeTunedStencil1, standardStencil2) ∈ consistencyAffineSubspace := ⟨hw1, hw2⟩
  have hσ1 : secondMomentCoeff 1 singleNodeTunedStencil1 = 0 :=
    secondMomentCoeff_makeConsistentStencil 1 _ 0 _
  have hσ2 : secondMomentCoeff 2 standardStencil2 = 0 := secondMomentCoeff_standardStencil2
  obtain ⟨hs2_0, hs2_1, hs2_2, hs2_3, -⟩ := std2_vals
  have hD2_1 : ((interiorStencilOp singleNodeTunedStencil1 standardStencil2)^[2]
      (fun _ ↦ (1 : ℝ))) 1 = 0 := by
    rw [interiorStencilOp_sq_const_one_one hw1.1 hw2.1, hs2_0]
    norm_num [singleNodeTunedStencil1]
  have hD2_2 : ((interiorStencilOp singleNodeTunedStencil1 standardStencil2)^[2]
      (fun _ ↦ (1 : ℝ))) 2 = 0 := by
    rw [interiorStencilOp_sq_const_one_two hw1.1 hw2.1, hs2_0, hs2_1, hs2_2, hs2_3]
    norm_num [singleNodeTunedStencil1]
  have hquad : ∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
      truncationQuadFactor shuOsherRK3Tableau singleNodeTunedStencil1 standardStencil2 lam m =
        0 := fun lam m hm ↦ by
    have hσ0 : secondMomentVec singleNodeTunedStencil1 standardStencil2 = fun _ ↦ 0 := by
      ext j; rcases j with _ | _ | _ | k <;> simp [hσ1, hσ2]
    rw [sspRK3_truncationQuadFactor_eq, hσ0, interiorStencilOp_zero_right,
      interiorStencilOp_iterate_zero _ _ 1 m]
    rcases hm with rfl | rfl <;> [rw [hD2_1]; rw [hD2_2]] <;> ring
  refine ⟨hp, hs2_0, hσ2, hquad, fun {c lam} hc hlam {u} hu hpde tₙ {m} hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  have hbigO := general_rk_boundary_truncation_isBigO shuOsherRK3Tableau_isExplicit
    shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne
    hc hlam hp hu hpde tₙ hm1
  have hlead : leadingTruncationCoeff shuOsherRK3Tableau singleNodeTunedStencil1
      standardStencil2 lam m = 0 := by
    rw [leadingTruncationCoeff_def, hquad lam m hm, mul_zero]
  simpa [hlead] using hbigO

/-- Injectivity of the reciprocal CFL map `lam ↦ (1 / 2) * (1 + lam⁻¹)` on `{lam : ℝ | lam ≠ 0}`. -/
theorem cfl_inv_relation_injOn :
    Set.InjOn (fun lam : ℝ ↦ (1 / 2) * (1 + lam⁻¹)) {lam : ℝ | lam ≠ 0} := by
  intro x _ y _ hxy
  exact inv_inj.mp (by linarith)

private theorem exists_finset_card_le_three_quartic_nonzero {a₁ a₂ a₃ a₄ : ℝ}
    (hne : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0 ∨ a₄ ≠ 0) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧
      ∀ lam > 0, lam ∉ S → a₁ * lam + a₂ * lam ^ 2 + a₃ * lam ^ 3 + a₄ * lam ^ 4 ≠ 0 := by
  classical
  let Q : Polynomial ℝ :=
    Polynomial.C a₁ + Polynomial.C a₂ * Polynomial.X +
      Polynomial.C a₃ * Polynomial.X ^ 2 + Polynomial.C a₄ * Polynomial.X ^ 3
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hc0 : Q.coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc1 : Q.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc2 : Q.coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc3 : Q.coeff 3 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc0 hc1 hc2 hc3
    norm_num at hc0 hc1 hc2 hc3
    rcases hne with h | h | h | h <;> exact h ‹_›
  have hdeg : Q.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact (Polynomial.natDegree_C_mul_le a₂ Polynomial.X).trans (by simp)
      · exact Polynomial.natDegree_C_mul_X_pow_le a₃ 2 |>.trans (by omega)
    · exact Polynomial.natDegree_C_mul_X_pow_le a₄ 3
  refine ⟨Q.roots.toFinset,
    (Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hdeg),
    fun lam hlam hnot hval ↦ hnot ?_⟩
  have heval : Q.eval lam = 0 := by
    have hmul : lam * Q.eval lam = a₁ * lam + a₂ * lam ^ 2 + a₃ * lam ^ 3 + a₄ * lam ^ 4 := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; ring
    exact (mul_eq_zero.mp (hmul.trans hval)).resolve_left hlam.ne'
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr heval)

private theorem localTruncationError_shiftedQuadWave_sspRK3 {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (tₙ : ℝ) {m : ℕ} (hm : 1 ≤ m) {Δt : ℝ} (hΔt : 0 < Δt) :
    localTruncationError shuOsherRK3Tableau c w₁ w₂ (c * Δt / lam) Δt
      (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ m =
      (c ^ 2 / lam ^ 2 * truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m) * Δt ^ 2 := by
  have hΔx : c * Δt / lam ≠ 0 := ne_of_gt (by positivity)
  have hratio : c * Δt / (c * Δt / lam) = lam := by
    field_simp [hc.ne', hΔt.ne', hlam.ne']
  have hdecomp : (fun p : ℝ × ℝ ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) =
      fun p ↦ ((1 / 2) * c ^ 2 * tₙ ^ 2 + (-c * tₙ) * (p.1 - c * (p.2 - tₙ))) +
        (1 / 2) * (1 : ℝ) * (p.1 - c * (p.2 - tₙ)) ^ 2 := by ext ⟨x, t⟩; ring
  rw [hdecomp, localTruncationError_add, localTruncationError_add,
    localTruncationError_const _ _ hw,
    localTruncationError_linearWave shuOsherRK3Tableau_isExplicit
      shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne c hw hΔx,
    localTruncationError_quadWave shuOsherRK3Tableau_isExplicit
      shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne c hw hΔx Δt
      tₙ 1 hm, hratio]
  field_simp [hlam.ne']; ring

private theorem not_isBigO_cube_of_truncationQuadFactor_ne_zero {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (tₙ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hquad : truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m ≠ 0) :
    ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau c w₁ w₂ (c * Δt / lam) Δt
        (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  intro hO
  let K : ℝ := c ^ 2 / lam ^ 2 * truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m
  have hK : K ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero 2 hc.ne') (pow_ne_zero 2 hlam.ne')) hquad
  have hev : Filter.EventuallyEq (𝓝[>] (0 : ℝ)) (fun Δt : ℝ ↦ K * Δt ^ 2) _ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun Δt hΔt ↦
      (localTruncationError_shiftedQuadWave_sspRK3 hw hc hlam tₙ hm hΔt).symm
  exact not_const_mul_sq_isBigO_cube hK (hev.trans_isBigO hO)

private theorem exists_finset_not_isBigO_of_secondMomentVec_ne_zero {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {m : ℕ} (hm : 1 ≤ m)
    (hσ : secondMomentVec w₁ w₂ m ≠ 0) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧
      ∀ {c lam : ℝ}, 0 < c → 0 < lam → lam ∉ S → ∀ (tₙ : ℝ),
        ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau c w₁ w₂ (c * Δt / lam) Δt
            (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_le_three_quartic_nonzero
    (a₁ := -secondMomentVec w₁ w₂ m)
    (a₂ := (1 / 2) * interiorStencilOp w₁ w₂ (secondMomentVec w₁ w₂) m)
    (a₃ := -(1 / 6) * ((interiorStencilOp w₁ w₂)^[2] (secondMomentVec w₁ w₂) m))
    (a₄ := -(1 / 12) * ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ 1) m))
    (Or.inl (neg_ne_zero.mpr hσ))
  refine ⟨S, hScard, fun {c lam} hc hlam hnot tₙ ↦ ?_⟩
  have hq : truncationQuadFactor shuOsherRK3Tableau w₁ w₂ lam m ≠ 0 := by
    rw [sspRK3_truncationQuadFactor_eq]
    exact fun h ↦ hS lam hlam hnot (by linarith)
  exact not_isBigO_cube_of_truncationQuadFactor_ne_zero hw hc hlam tₙ hm hq

/-- **Repaired Single-Node Insufficiency under Compact 4-Point `D_1` Closures**: when `D_2` is fixed
to `standardStencil2` and `w₁` is any CFL-independent consistent 4-point node-`1` closure
(`IsConsistentBoundaryStencil 1 w₁` and `w₁ 4 = 0`), there exists a finite set `S : Finset ℝ` of
at most `3` exceptional CFL values outside which `(w₁, standardStencil2)` fails to achieve
$\mathcal{O}(\Delta t^3)$ local truncation error simultaneously at `m = 1` and `m = 2` on
`u(x, t) = (1 / 2) * (x - c * t) ^ 2`. -/
theorem sspRK3_single_node_fourPoint_insufficient {w₁ : Fin 5 → ℝ}
    (hw₁ : IsConsistentBoundaryStencil 1 w₁) (hw₁4 : w₁ 4 = 0) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧
      ∀ {c lam : ℝ}, 0 < c → 0 < lam → lam ∉ S → ∀ (tₙ : ℝ),
        ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau c w₁ standardStencil2 (c * Δt / lam)
              Δt (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ 1)
              =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) ∧
            (fun Δt ↦ localTruncationError shuOsherRK3Tableau c w₁ standardStencil2 (c * Δt / lam)
              Δt (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ 2)
              =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  have hw2 := isConsistentBoundaryStencil_standardStencil2
  have hw : IsConsistentClosurePair w₁ standardStencil2 := ⟨hw₁, hw2⟩
  obtain ⟨hs2_0, hs2_1, hs2_2, hs2_3, -⟩ := std2_vals
  by_cases hσ1 : secondMomentCoeff 1 w₁ = 0
  · have hw₁_eq : w₁ = makeConsistentStencil 1 (w₁ 0) 0 0 := by
      have h := eq_makeConsistentStencil_of_isConsistentBoundaryStencil hw₁
      rwa [hσ1, hw₁4] at h
    refine ⟨∅, by simp, fun {c lam} hc hlam _ tₙ ⟨hO1, hO2⟩ ↦ ?_⟩
    by_cases hw0 : w₁ 0 = 13 / 180
    · have hD2_1 : ((interiorStencilOp w₁ standardStencil2)^[2] (fun _ ↦ (1 : ℝ))) 1 =
          -2857 / 10800 := by
        rw [interiorStencilOp_sq_const_one_one hw₁.1 hw2.1, hs2_0]
        conv_lhs => rw [hw₁_eq]
        simp only [makeConsistentStencil_zero, makeConsistentStencil_one, makeConsistentStencil_two,
          makeConsistentStencil_three, hw0]
        norm_num
      have hq1 : truncationQuadFactor shuOsherRK3Tableau w₁ standardStencil2 lam 1 ≠ 0 := by
        rw [(sspRK3_leadingTruncationCoeff_of_secondMoment_zero hσ1
          secondMomentCoeff_standardStencil2 hlam.ne' 1).1, hD2_1]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hlam.ne')) (by norm_num)
      exact not_isBigO_cube_of_truncationQuadFactor_ne_zero hw hc hlam tₙ le_rfl hq1 hO1
    · have hD2_2 : ((interiorStencilOp w₁ standardStencil2)^[2] (fun _ ↦ (1 : ℝ))) 2 =
          w₁ 0 - 13 / 180 := by
        rw [interiorStencilOp_sq_const_one_two hw₁.1 hw2.1, hs2_0, hs2_1, hs2_2, hs2_3]; ring
      have hq2 : truncationQuadFactor shuOsherRK3Tableau w₁ standardStencil2 lam 2 ≠ 0 := by
        rw [(sspRK3_leadingTruncationCoeff_of_secondMoment_zero hσ1
          secondMomentCoeff_standardStencil2 hlam.ne' 2).1, hD2_2]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hlam.ne')) (sub_ne_zero.mpr hw0)
      exact not_isBigO_cube_of_truncationQuadFactor_ne_zero hw hc hlam tₙ (by omega) hq2 hO2
  · obtain ⟨S, hScard, hS⟩ :=
      exists_finset_not_isBigO_of_secondMomentVec_ne_zero hw le_rfl (by simpa using hσ1)
    exact ⟨S, hScard, fun hc hlam hnot tₙ ⟨hO1, _⟩ ↦ hS hc hlam hnot tₙ hO1⟩

/-- **Repaired Single-Node Insufficiency under Nonzero Node-2 Second Moment**: for any consistent
5-point closure pair `(w₁, w₂)` with `secondMomentCoeff 2 w₂ ≠ 0`, there exists a finite set
`S : Finset ℝ` of at most `3` exceptional CFL values outside which node `2` alone fails cubic local
truncation order on `u(x, t) = (1 / 2) * (x - c * t) ^ 2`. -/
theorem sspRK3_nonzero_sigma2_single_node_insufficient {w₁ w₂ : Fin 5 → ℝ}
    (hw₁ : IsConsistentBoundaryStencil 1 w₁) (hw₂ : IsConsistentBoundaryStencil 2 w₂)
    (hσ2 : secondMomentCoeff 2 w₂ ≠ 0) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧
      ∀ {c lam : ℝ}, 0 < c → 0 < lam → lam ∉ S → ∀ (tₙ : ℝ),
        ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau c w₁ w₂ (c * Δt / lam) Δt
            (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ 2) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) :=
  exists_finset_not_isBigO_of_secondMomentVec_ne_zero ⟨hw₁, hw₂⟩ (by omega) (by simpa using hσ2)

/-- **Repaired Single-Node Insufficiency for Fixed `standardStencil1`**: when `D_1` is fixed to
`standardStencil1` (`secondMomentCoeff 1 standardStencil1 = -1 ≠ 0`), for every CFL-independent
consistent 5-point node-`2` stencil `w₂`, there exists a finite set `S : Finset ℝ` of at most `3`
exceptional CFL values outside which node `1` fails cubic local truncation order on
`u(x, t) = (1 / 2) * (x - c * t) ^ 2`. -/
theorem sspRK3_fixed_standardStencil1_insufficient {w₂ : Fin 5 → ℝ}
    (hw₂ : IsConsistentBoundaryStencil 2 w₂) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧
      ∀ {c lam : ℝ}, 0 < c → 0 < lam → lam ∉ S → ∀ (tₙ : ℝ),
        ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau c standardStencil1 w₂ (c * Δt / lam) Δt
            (fun p ↦ (1 / 2) * (p.1 - c * p.2) ^ 2) tₙ 1) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) :=
  exists_finset_not_isBigO_of_secondMomentVec_ne_zero
    ⟨isConsistentBoundaryStencil_standardStencil1, hw₂⟩ le_rfl (by simp)

/-! ### 3. Coupled 1D Supersonic Linearised Euler RK Modal Decoupling -/

/-- Characteristic wave speeds `(u₀ - c₀, u₀, u₀ + c₀)` of the one-dimensional linearised Euler
equations around uniform state `(ρ₀, u₀, p₀)` with adiabatic index `γ`, where
`c₀ = soundSpeed ρ₀ p₀ γ`. -/
noncomputable def eulerCharSpeed (ρ₀ u₀ p₀ γ : ℝ) (i : Fin 3) : ℝ :=
  match i.1 with
  | 0 => u₀ - soundSpeed ρ₀ p₀ γ
  | 1 => u₀
  | _ => u₀ + soundSpeed ρ₀ p₀ γ

theorem eulerCharSpeed_def (ρ₀ u₀ p₀ γ : ℝ) (i : Fin 3) :
    eulerCharSpeed ρ₀ u₀ p₀ γ i =
      match i.1 with
      | 0 => u₀ - soundSpeed ρ₀ p₀ γ
      | 1 => u₀
      | _ => u₀ + soundSpeed ρ₀ p₀ γ := rfl

@[simp, grind =] theorem eulerCharSpeed_zero (ρ₀ u₀ p₀ γ : ℝ) :
    eulerCharSpeed ρ₀ u₀ p₀ γ 0 = u₀ - soundSpeed ρ₀ p₀ γ := rfl

@[simp, grind =] theorem eulerCharSpeed_one (ρ₀ u₀ p₀ γ : ℝ) :
    eulerCharSpeed ρ₀ u₀ p₀ γ 1 = u₀ := rfl

@[simp, grind =] theorem eulerCharSpeed_two (ρ₀ u₀ p₀ γ : ℝ) :
    eulerCharSpeed ρ₀ u₀ p₀ γ 2 = u₀ + soundSpeed ρ₀ p₀ γ := rfl

/-- Under supersonic flow (`soundSpeed ρ₀ p₀ γ < u₀`) on a positive thermodynamic state
(`0 < ρ₀`, `0 < p₀`, `0 < γ`), all three characteristic speeds `eulerCharSpeed ρ₀ u₀ p₀ γ i` are
strictly positive. -/
theorem eulerCharSpeed_pos {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (hsup : soundSpeed ρ₀ p₀ γ < u₀) (i : Fin 3) :
    0 < eulerCharSpeed ρ₀ u₀ p₀ γ i := by
  have hc := soundSpeed_pos hρ hp hγ
  fin_cases i <;> simp <;> linarith

/-- Recursive explicit Runge–Kutta stage profiles `Q^{(k)} : ℕ → (Fin 3 → ℝ)` for the coupled
one-dimensional linearised Euler system $\partial_t \mathbf{q} + A\, \partial_x \mathbf{q} = 0$,
applying `(w₁, w₂)` and the 5th-order interior upwind stencil component-wise with stagewise
Dirichlet boundary overwrite $\mathbf{Q}_0^{(k)} = \mathbf{g}(t^n + c_k \Delta t)$ at `m = 0`. -/
noncomputable def rkEulerBoundaryStages {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ)) :
    Fin s → (ℕ → (Fin 3 → ℝ))
  | k => fun m i ↦
    match m with
    | 0 => g (tₙ + T.nodes k * Δt) i
    | m + 1 =>
      Qₙ (m + 1) i + Δt * ∑ r : Fin s,
        if _ : r.1 < k.1 then
          T.matrix k r * (-((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
            (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx
              (fun n ↦ rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ r n j) (m + 1)) i))
        else 0
termination_by k => k.1

theorem rkEulerBoundaryStages_def {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (k : Fin s) (m : ℕ) (i : Fin 3) :
    rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k m i =
      match m with
      | 0 => g (tₙ + T.nodes k * Δt) i
      | m + 1 =>
        Qₙ (m + 1) i + Δt * ∑ r : Fin s,
          if r.1 < k.1 then
            T.matrix k r * (-((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
              (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx
                (fun n ↦ rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ r n j) (m + 1)) i))
          else 0 := by
  conv_lhs => rw [rkEulerBoundaryStages]
  cases m <;> rfl

@[simp, grind =]
theorem rkEulerBoundaryStages_zero_node {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (k : Fin s) (i : Fin 3) :
    rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k 0 i =
      g (tₙ + T.nodes k * Δt) i := by
  rw [rkEulerBoundaryStages_def]

@[simp, grind =]
theorem rkEulerBoundaryStages_pos_node {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (k : Fin s) {m : ℕ} (hm : 1 ≤ m) (i : Fin 3) :
    rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k m i =
      Qₙ m i + Δt * ∑ r : Fin s,
        if r.1 < k.1 then
          T.matrix k r * (-((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
            (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx
              (fun n ↦ rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ r n j) m) i))
        else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 n, rkEulerBoundaryStages_def]

/-- One-step explicit Runge–Kutta update `Q^{n+1} : ℕ → (Fin 3 → ℝ)` for the coupled 1D linearised
Euler system with Dirichlet boundary overwrite $\mathbf{Q}_0^{n+1} = \mathbf{g}(t^n + \Delta t)$ at
inflow node `m = 0`. -/
noncomputable def rkEulerBoundaryStep {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (m : ℕ) (i : Fin 3) : ℝ :=
  match m with
  | 0 => g (tₙ + Δt) i
  | m + 1 =>
    Qₙ (m + 1) i + Δt * ∑ k : Fin s,
      T.weights k * (-((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
        (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx
          (fun n ↦ rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k n j) (m + 1)) i))

theorem rkEulerBoundaryStep_def {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (m : ℕ) (i : Fin 3) :
    rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ m i =
      match m with
      | 0 => g (tₙ + Δt) i
      | m + 1 =>
        Qₙ (m + 1) i + Δt * ∑ k : Fin s,
          T.weights k * (-((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
            (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx
              (fun n ↦ rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k n j) (m + 1)) i)) :=
  rfl

@[simp, grind =]
theorem rkEulerBoundaryStep_zero_node {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (i : Fin 3) :
    rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ 0 i = g (tₙ + Δt) i := rfl

@[simp, grind =]
theorem rkEulerBoundaryStep_pos_node {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    {m : ℕ} (hm : 1 ≤ m) (i : Fin 3) :
    rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ m i =
      Qₙ m i + Δt * ∑ k : Fin s,
        T.weights k * (-((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
          (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx
            (fun n ↦ rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k n j) m) i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 n]; rfl

/-- Component-wise one-step local truncation error
`τ_m = Q_m^{n+1} - q(m Δx, t^n + Δt) : Fin 3 → ℝ` of the explicit Runge–Kutta boundary-overwrite
method on a smooth vector reference field `q : ℝ × ℝ → (Fin 3 → ℝ)`. -/
noncomputable def eulerLocalTruncationError {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt : ℝ) (q : ℝ × ℝ → (Fin 3 → ℝ)) (tₙ : ℝ)
    (m : ℕ) (i : Fin 3) : ℝ :=
  rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ
    (fun t ↦ q (0, t)) (fun n ↦ q ((n : ℝ) * Δx, tₙ)) m i -
    q ((m : ℝ) * Δx, tₙ + Δt) i

theorem eulerLocalTruncationError_def {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt : ℝ) (q : ℝ × ℝ → (Fin 3 → ℝ)) (tₙ : ℝ)
    (m : ℕ) (i : Fin 3) :
    eulerLocalTruncationError T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt q tₙ m i =
      rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ
        (fun t ↦ q (0, t)) (fun n ↦ q ((n : ℝ) * Δx, tₙ)) m i -
        q ((m : ℝ) * Δx, tₙ + Δt) i := rfl

@[simp, grind =]
theorem eulerLocalTruncationError_zero_node {s : ℕ} (T : ButcherTableau s) (ρ₀ u₀ p₀ γ : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt : ℝ) (q : ℝ × ℝ → (Fin 3 → ℝ)) (tₙ : ℝ) (i : Fin 3) :
    eulerLocalTruncationError T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt q tₙ 0 i = 0 := by
  simp [eulerLocalTruncationError]

private theorem semiDiscreteDeriv_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx : ℝ) (V : ℕ → (Fin 3 → ℝ)) (m : ℕ) (i : Fin 3) :
    semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ M.mulVec (V n) i) m =
      M.mulVec (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ V n j) m) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [semiDiscreteDeriv_add, semiDiscreteDeriv_add, semiDiscreteDeriv_const_mul,
    semiDiscreteDeriv_const_mul, semiDiscreteDeriv_const_mul]

private theorem eulerLeftEigenmatrix_mulVec_rhs {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀)
    (hγ : 0 < γ) (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (V : ℕ → (Fin 3 → ℝ)) (m : ℕ) (i : Fin 3) :
    (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec
        (fun l ↦ -((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
          (fun j ↦ semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ V n j) m) l)) i =
      -eulerCharSpeed ρ₀ u₀ p₀ γ i *
        semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (V n) i) m := by
  let L := eulerLeftEigenmatrix ρ₀ p₀ γ
  let A := linearizedEulerMatrix ρ₀ u₀ p₀ γ
  let d : Fin 3 → ℝ := fun j ↦ semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ V n j) m
  have hneg : (fun l ↦ -(A.mulVec d l)) = -(A.mulVec d) := rfl
  have hLA : L * A = Matrix.diagonal (eulerCharSpeed ρ₀ u₀ p₀ γ) * L :=
    eulerLeftEigenmatrix_mul_linearizedEulerMatrix hρ hp hγ
  change L.mulVec (fun l ↦ -(A.mulVec d l)) i = _
  rw [hneg, Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec, hLA, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, semiDiscreteDeriv_mulVec L w₁ w₂ Δx V m i]
  ring

/-- **Exact Stagewise Characteristic Modal Decoupling**: multiplying `rkEulerBoundaryStages` on the
left by `eulerLeftEigenmatrix ρ₀ p₀ γ` decouples component `i : Fin 3` into the exact scalar
`rkBoundaryStages` recursion at characteristic wave speed `eulerCharSpeed ρ₀ u₀ p₀ γ i`. -/
theorem eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStages {s : ℕ} (T : ButcherTableau s)
    {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (k : Fin s) (m : ℕ) (i : Fin 3) :
    (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec
        (rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ k m) i =
      rkBoundaryStages T (eulerCharSpeed ρ₀ u₀ p₀ γ i) w₁ w₂ Δx Δt tₙ
        (fun t ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (g t) i)
        (fun n ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (Qₙ n) i) k m := by
  let L := eulerLeftEigenmatrix ρ₀ p₀ γ
  suffices hrec : ∀ p : ℕ, ∀ r : Fin s, r.1 = p → ∀ m : ℕ,
      L.mulVec (rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ r m) i =
        rkBoundaryStages T (eulerCharSpeed ρ₀ u₀ p₀ γ i) w₁ w₂ Δx Δt tₙ
          (fun t ↦ L.mulVec (g t) i) (fun n ↦ L.mulVec (Qₙ n) i) r m from hrec k.1 k rfl m
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro r hr m; cases m with
    | zero =>
      rw [rkBoundaryStages_zero_node,
        funext (rkEulerBoundaryStages_zero_node T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ r)]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let S := rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ
      have hvec : S r (m + 1) = Qₙ (m + 1) + Δt • ∑ j : Fin s,
          if j.1 < r.1 then
            T.matrix r j • (fun l ↦ -((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
              (fun a ↦ semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ S j n a) (m + 1)) l))
          else 0 := by
        ext l; dsimp [S]; rw [rkEulerBoundaryStages_pos_node (hm := hm1)]
        simp only [Finset.sum_apply]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      change L.mulVec (S r (m + 1)) i = _
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_sum, Finset.sum_apply, rkBoundaryStages_pos_node (hm := hm1)]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < r.1
      · simp only [hj, ↓reduceIte, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [eulerLeftEigenmatrix_mulVec_rhs hρ hp hγ w₁ w₂ Δx (S j) (m + 1) i,
          funext (ih j.1 (hr ▸ hj) j rfl)]
      · simp [hj]

/-- **Exact One-Step Characteristic Modal Decoupling**: multiplying `rkEulerBoundaryStep` on the
left by `eulerLeftEigenmatrix ρ₀ p₀ γ` transforms component `i : Fin 3` into the exact scalar
`rkBoundaryStep` update at characteristic wave speed `eulerCharSpeed ρ₀ u₀ p₀ γ i`. -/
theorem eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStep {s : ℕ} (T : ButcherTableau s)
    {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) (g : ℝ → (Fin 3 → ℝ)) (Qₙ : ℕ → (Fin 3 → ℝ))
    (m : ℕ) (i : Fin 3) :
    (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec
        (rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ m) i =
      rkBoundaryStep T (eulerCharSpeed ρ₀ u₀ p₀ γ i) w₁ w₂ Δx Δt tₙ
        (fun t ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (g t) i)
        (fun n ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (Qₙ n) i) m := by
  let L := eulerLeftEigenmatrix ρ₀ p₀ γ
  cases m with
  | zero => rw [rkBoundaryStep_zero_node]; rfl
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    let S := rkEulerBoundaryStages T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ
    have hvec : rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ (m + 1) =
        Qₙ (m + 1) + Δt • ∑ k : Fin s,
          T.weights k • (fun l ↦ -((linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
            (fun a ↦ semiDiscreteDeriv w₁ w₂ Δx (fun n ↦ S k n a) (m + 1)) l)) := by
      ext l; rw [rkEulerBoundaryStep_pos_node (hm := hm1)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, S]
    change L.mulVec (rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ g Qₙ (m + 1)) i = _
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_sum, Finset.sum_apply, rkBoundaryStep_pos_node (hm := hm1)]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [eulerLeftEigenmatrix_mulVec_rhs hρ hp hγ w₁ w₂ Δx (S k) (m + 1) i,
      funext fun n ↦ eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStages T hρ hp hγ w₁ w₂ Δx Δt tₙ
        g Qₙ k n i]

/-- Characteristic modal projection of `eulerLocalTruncationError` into the three decoupled scalar
advection truncation errors. -/
theorem eulerLeftEigenmatrix_mulVec_eulerLocalTruncationError {s : ℕ} (T : ButcherTableau s)
    {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt : ℝ) (q : ℝ × ℝ → (Fin 3 → ℝ)) (tₙ : ℝ)
    (m : ℕ) (i : Fin 3) :
    (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec
        (eulerLocalTruncationError T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt q tₙ m) i =
      localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ i) w₁ w₂ Δx Δt
        (fun p ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (q p) i) tₙ m := by
  have hsub : eulerLocalTruncationError T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt q tₙ m =
      rkEulerBoundaryStep T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt tₙ (fun t ↦ q (0, t))
        (fun n ↦ q ((n : ℝ) * Δx, tₙ)) m - q ((m : ℝ) * Δx, tₙ + Δt) := rfl
  rw [hsub, Matrix.mulVec_sub, Pi.sub_apply,
    eulerLeftEigenmatrix_mulVec_rkEulerBoundaryStep T hρ hp hγ, localTruncationError_def]

/-- Exact reconstruction of the primitive `eulerLocalTruncationError` vector from the three scalar
characteristic advection truncation errors via `eulerRightEigenmatrix`. -/
theorem eulerLocalTruncationError_eq_rightEigenmatrix_mulVec {s : ℕ} (T : ButcherTableau s)
    {ρ₀ u₀ p₀ γ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt : ℝ) (q : ℝ × ℝ → (Fin 3 → ℝ)) (tₙ : ℝ)
    (m : ℕ) (i : Fin 3) :
    eulerLocalTruncationError T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt q tₙ m i =
      (eulerRightEigenmatrix ρ₀ p₀ γ).mulVec
        (fun j ↦ localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ j) w₁ w₂ Δx Δt
          (fun p ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (q p) j) tₙ m) i := by
  have hRL := eulerRightEigenmatrix_mul_left hρ hp hγ
  have hmod : (fun j ↦ localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ j) w₁ w₂ Δx Δt
      (fun p ↦ (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec (q p) j) tₙ m) =
      (eulerLeftEigenmatrix ρ₀ p₀ γ).mulVec
        (eulerLocalTruncationError T ρ₀ u₀ p₀ γ w₁ w₂ Δx Δt q tₙ m) :=
    funext fun j ↦ (eulerLeftEigenmatrix_mulVec_eulerLocalTruncationError T hρ hp hγ w₁ w₂ Δx Δt q
      tₙ m j).symm
  rw [hmod, Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]

/-- **Supersonic Linearised Euler Universal Spatial Order Restoration**: under supersonic flow
(`0 < ρ₀`, `0 < p₀`, `0 < γ`, `soundSpeed ρ₀ p₀ γ < u₀`), for every explicit node-consistent
classical order-2 (`p ≥ 2`) Butcher tableau `T` with `s ≤ 3` stages (including
`shuOsherRK3Tableau`), reference CFL `lam₀ > 0` (`Δx = u₀ * Δt / lam₀`), and $C^3$ solution `q`
of $\partial_t \mathbf{q} + A\, \partial_x \mathbf{q} = 0$, applying
`(universalThreeStageClosure1, universalThreeStageClosure2)` component-wise achieves
$\mathcal{O}(\Delta t^3)$ local truncation error in all three primitive variables `i : Fin 3` at
both near-boundary nodes `m ∈ {1, 2}`. -/
theorem supersonic_euler_universal_order_restoration_isBigO {s : ℕ} {T : ButcherTableau s}
    (hs : s ≤ 3) (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent) (hOrd2 : T.IsOrderTwo)
    {ρ₀ u₀ p₀ γ lam₀ : ℝ} (hρ : 0 < ρ₀) (hp : 0 < p₀) (hγ : 0 < γ)
    (hsup : soundSpeed ρ₀ p₀ γ < u₀) (hlam₀ : 0 < lam₀)
    {q : ℝ × ℝ → (Fin 3 → ℝ)} (hq : ∀ i : Fin 3, ContDiff ℝ 3 (fun p ↦ q p i))
    (hpde : ∀ x t : ℝ,
      (fun i ↦ deriv (fun τ ↦ q (x, τ) i) t) +
        (linearizedEulerMatrix ρ₀ u₀ p₀ γ).mulVec
          (fun i ↦ deriv (fun ξ ↦ q (ξ, t) i) x) = 0)
    (tₙ : ℝ) {m : ℕ} (hm : m ∈ ({1, 2} : Set ℕ)) :
    ∀ i : Fin 3,
      (fun Δt ↦ eulerLocalTruncationError T ρ₀ u₀ p₀ γ
        universalThreeStageClosure1 universalThreeStageClosure2
        (u₀ * Δt / lam₀) Δt q tₙ m i) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := by
  let L := eulerLeftEigenmatrix ρ₀ p₀ γ
  let R := eulerRightEigenmatrix ρ₀ p₀ γ
  let w : Fin 3 → ℝ × ℝ → ℝ := fun j p ↦ L.mulVec (q p) j
  let w1 := universalThreeStageClosure1
  let w2 := universalThreeStageClosure2
  have hu₀ : 0 < u₀ := lt_trans (soundSpeed_pos hρ hp hγ) hsup
  have hw_smooth : ∀ j : Fin 3, ContDiff ℝ 3 (w j) := fun j ↦ by
    have hexp : w j = fun p ↦ L j 0 * q p 0 + L j 1 * q p 1 + L j 2 * q p 2 := by
      ext p; simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hexp]
    exact ((contDiff_const.mul (hq 0)).add (contDiff_const.mul (hq 1))).add
      (contDiff_const.mul (hq 2))
  have hw_pde : ∀ (j : Fin 3) (x t : ℝ),
      deriv (fun τ ↦ w j (x, τ)) t +
        eulerCharSpeed ρ₀ u₀ p₀ γ j * deriv (fun ξ ↦ w j (ξ, t)) x = 0 := by
    intro j x t
    have hdiff_t : ∀ k : Fin 3, DifferentiableAt ℝ (fun τ ↦ q (x, τ) k) t := fun k ↦
      ((hq k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
    have hdiff_x : ∀ k : Fin 3, DifferentiableAt ℝ (fun ξ ↦ q (ξ, t) k) x := fun k ↦
      ((hq k).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x
    have hwt : deriv (fun τ ↦ w j (x, τ)) t =
        L.mulVec (fun k ↦ deriv (fun τ ↦ q (x, τ) k) t) j := by
      have hd : HasDerivAt (fun τ ↦ L j 0 * q (x, τ) 0 + L j 1 * q (x, τ) 1 + L j 2 * q (x, τ) 2)
          (L j 0 * deriv (fun τ ↦ q (x, τ) 0) t + L j 1 * deriv (fun τ ↦ q (x, τ) 1) t +
            L j 2 * deriv (fun τ ↦ q (x, τ) 2) t) t :=
        (((hdiff_t 0).hasDerivAt.const_mul (L j 0)).add
          ((hdiff_t 1).hasDerivAt.const_mul (L j 1))).add
          ((hdiff_t 2).hasDerivAt.const_mul (L j 2))
      have hfn : (fun τ ↦ w j (x, τ)) =
          fun τ ↦ L j 0 * q (x, τ) 0 + L j 1 * q (x, τ) 1 + L j 2 * q (x, τ) 2 := by
        ext τ; simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn, hd.deriv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hwx : deriv (fun ξ ↦ w j (ξ, t)) x =
        L.mulVec (fun k ↦ deriv (fun ξ ↦ q (ξ, t) k) x) j := by
      have hd : HasDerivAt (fun ξ ↦ L j 0 * q (ξ, t) 0 + L j 1 * q (ξ, t) 1 + L j 2 * q (ξ, t) 2)
          (L j 0 * deriv (fun ξ ↦ q (ξ, t) 0) x + L j 1 * deriv (fun ξ ↦ q (ξ, t) 1) x +
            L j 2 * deriv (fun ξ ↦ q (ξ, t) 2) x) x :=
        (((hdiff_x 0).hasDerivAt.const_mul (L j 0)).add
          ((hdiff_x 1).hasDerivAt.const_mul (L j 1))).add
          ((hdiff_x 2).hasDerivAt.const_mul (L j 2))
      have hfn : (fun ξ ↦ w j (ξ, t)) =
          fun ξ ↦ L j 0 * q (ξ, t) 0 + L j 1 * q (ξ, t) 1 + L j 2 * q (ξ, t) 2 := by
        ext ξ; simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hfn, hd.deriv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hLA := eulerLeftEigenmatrix_mul_linearizedEulerMatrix (u₀ := u₀) hρ hp hγ
    have h0 := congrFun (congrArg L.mulVec (hpde x t)) j
    rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec_add, Pi.add_apply,
      Matrix.mulVec_mulVec] at h0
    dsimp [L] at hwt hwx h0 ⊢
    rw [hLA, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at h0
    rw [hwt, hwx]; exact h0
  have hmodal : ∀ j : Fin 3,
      (fun Δt ↦ localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ j) w1 w2
        (u₀ * Δt / lam₀) Δt (w j) tₙ m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := fun j ↦ by
    let cj := eulerCharSpeed ρ₀ u₀ p₀ γ j
    have hcj : 0 < cj := eulerCharSpeed_pos hρ hp hγ hsup j
    let lamj := cj * lam₀ / u₀
    have hlamj : 0 < lamj := div_pos (mul_pos hcj hlam₀) hu₀
    have hstep_eq : (fun Δt ↦ localTruncationError T cj w1 w2 (u₀ * Δt / lam₀) Δt (w j) tₙ m) =
        fun Δt ↦ localTruncationError T cj w1 w2 (cj * Δt / lamj) Δt (w j) tₙ m := by
      ext Δt; congr 1; dsimp [lamj]; field_simp [hcj.ne', hu₀.ne', hlam₀.ne']
    rw [hstep_eq]
    exact universal_order_restoring_closures_threeStage_isBigO hs hExp hNode hOrd2 hcj hlamj
      (hw_smooth j) (hw_pde j) tₙ hm
  intro i
  have hrec : (fun Δt ↦ eulerLocalTruncationError T ρ₀ u₀ p₀ γ w1 w2 (u₀ * Δt / lam₀) Δt q tₙ m i) =
      fun Δt ↦
        R i 0 * localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ 0) w1 w2
            (u₀ * Δt / lam₀) Δt (w 0) tₙ m +
          R i 1 * localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ 1) w1 w2
            (u₀ * Δt / lam₀) Δt (w 1) tₙ m +
          R i 2 * localTruncationError T (eulerCharSpeed ρ₀ u₀ p₀ γ 2) w1 w2
            (u₀ * Δt / lam₀) Δt (w 2) tₙ m := by
    ext Δt
    rw [eulerLocalTruncationError_eq_rightEigenmatrix_mulVec T hρ hp hγ]
    simp [L, R, w, w1, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hrec]
  exact (((hmodal 0).const_mul_left (R i 0)).add ((hmodal 1).const_mul_left (R i 1))).add
    ((hmodal 2).const_mul_left (R i 2))

/-! ### 4. Trigonometric Traveling-Wave Benchmark -/

/-- **Trigonometric Traveling-Wave Order-Reduction and Restoration**: on `shuOsherRK3Tableau` at
advection speed `c = 1`, CFL `lam = 1 / 2` (`Δx = 2 * Δt`), and smooth trigonometric traveling wave
$u(x, t) = \sin(\pi(x - t))$ evaluated at $t^n = 1 / 2$ (where $g_{tt}(1 / 2) = \pi^2 > 0$):
1. `u` is $C^3$ and solves $u_t + u_x = 0$,
2. `iteratedDeriv 2 (fun t ↦ u (0, t)) (1 / 2) = π ^ 2 > 0`,
3. Both `(standardStencil1, standardStencil2)` and `(taylor4Stencil1, taylor4Stencil2)` suffer
   genuine order reduction (`¬ =O[𝓝[>] 0] (fun Δt ↦ Δt ^ 3)`) at both `m = 1` and `m = 2`,
4. Both `(universalThreeStageClosure1, universalThreeStageClosure2)` and
   `(singleNodeTunedStencil1, standardStencil2)` restore $\mathcal{O}(\Delta t^3)$ local truncation
   error at both `m = 1` and `m = 2`. -/
theorem intended_domain_trigonometric_benchmark :
    let u : ℝ × ℝ → ℝ := fun p ↦ Real.sin (Real.pi * (p.1 - p.2))
    ContDiff ℝ 3 u ∧
      (∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + 1 * deriv (fun ξ ↦ u (ξ, t)) x = 0) ∧
      iteratedDeriv 2 (fun t ↦ u (0, t)) (1 / 2) = Real.pi ^ 2 ∧
      0 < Real.pi ^ 2 ∧
      (∀ m ∈ ({1, 2} : Set ℕ),
        ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau 1 standardStencil1 standardStencil2
            (2 * Δt) Δt u (1 / 2) m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3))) ∧
      (∀ m ∈ ({1, 2} : Set ℕ),
        ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2
            (2 * Δt) Δt u (1 / 2) m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3))) ∧
      (∀ m ∈ ({1, 2} : Set ℕ),
        (fun Δt ↦ localTruncationError shuOsherRK3Tableau 1
            universalThreeStageClosure1 universalThreeStageClosure2
            (2 * Δt) Δt u (1 / 2) m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) ∧
      (∀ m ∈ ({1, 2} : Set ℕ),
        (fun Δt ↦ localTruncationError shuOsherRK3Tableau 1
            singleNodeTunedStencil1 standardStencil2
            (2 * Δt) Δt u (1 / 2) m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  intro u
  have hu_smooth : ContDiff ℝ 3 u :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_fst.sub contDiff_snd))
  have hu_pde : ∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + 1 * deriv (fun ξ ↦ u (ξ, t)) x = 0 := by
    intro x t
    have ht : HasDerivAt (fun τ ↦ Real.sin (Real.pi * (x - τ)))
        (Real.cos (Real.pi * (x - t)) * (Real.pi * (0 - 1))) t :=
      (((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul Real.pi).sin
    have hx : HasDerivAt (fun ξ ↦ Real.sin (Real.pi * (ξ - t)))
        (Real.cos (Real.pi * (x - t)) * (Real.pi * 1)) x :=
      (((hasDerivAt_id x).sub_const t).const_mul Real.pi).sin
    dsimp [u]; rw [ht.deriv, hx.deriv]; ring
  have hgtt : iteratedDeriv 2 (fun t ↦ u (0, t)) (1 / 2) = Real.pi ^ 2 := by
    have hd1 : deriv (fun τ ↦ Real.sin (Real.pi * (0 - τ))) =
        fun t ↦ -Real.pi * Real.cos (Real.pi * (0 - t)) := by
      ext t
      have h : HasDerivAt (fun τ ↦ Real.sin (Real.pi * (0 - τ)))
          (Real.cos (Real.pi * (0 - t)) * (Real.pi * (0 - 1))) t :=
        (((hasDerivAt_const t 0).sub (hasDerivAt_id t)).const_mul Real.pi).sin
      rw [h.deriv]; ring
    have hd2 : HasDerivAt (fun t ↦ -Real.pi * Real.cos (Real.pi * (0 - t)))
        (-Real.pi * (-Real.sin (Real.pi * (0 - 1 / 2)) * (Real.pi * (0 - 1)))) (1 / 2) :=
      ((((hasDerivAt_const (1 / 2 : ℝ) 0).sub (hasDerivAt_id (1 / 2 : ℝ))).const_mul
        Real.pi).cos).const_mul (-Real.pi)
    dsimp [u]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
    have harg : Real.pi * (0 - (1 / 2 : ℝ)) = -(Real.pi / 2) := by ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hstep_eq : ∀ w₁ w₂ m,
      (fun Δt : ℝ ↦ localTruncationError shuOsherRK3Tableau 1 w₁ w₂ (2 * Δt) Δt u (1 / 2) m) =
        fun Δt ↦ localTruncationError shuOsherRK3Tableau 1 w₁ w₂
          (1 * Δt / (1 / 2)) Δt u (1 / 2) m := fun w₁ w₂ m ↦ by
    ext Δt; congr 1; ring
  have hnot_cube : ∀ {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂) {m : ℕ}
      (hm : 1 ≤ m), leadingTruncationCoeff shuOsherRK3Tableau w₁ w₂ (1 / 2) m ≠ 0 →
      ¬ ((fun Δt ↦ localTruncationError shuOsherRK3Tableau 1 w₁ w₂ (2 * Δt) Δt u (1 / 2) m)
          =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := fun {w₁ w₂} hw {m} hm hlead ↦ by
    rw [hstep_eq]
    have hbigO := general_rk_boundary_truncation_isBigO shuOsherRK3Tableau_isExplicit
      shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderOne
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hw hu_smooth hu_pde (1 / 2) hm
    dsimp only at hbigO
    rw [hgtt] at hbigO
    have hbigO' : (fun Δt ↦ localTruncationError shuOsherRK3Tableau 1 w₁ w₂
        (1 * Δt / (1 / 2)) Δt u (1 / 2) m -
        (leadingTruncationCoeff shuOsherRK3Tableau w₁ w₂ (1 / 2) m * Real.pi ^ 2) * Δt ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) :=
      (Filter.EventuallyEq.of_eq (funext fun Δt ↦ by ring)).trans_isBigO hbigO
    exact not_isBigO_cube_of_sub_quad_isBigO (mul_ne_zero hlead hpi2_pos.ne') hbigO'
  have hlead_t4 : ∀ m ∈ ({1, 2} : Set ℕ),
      leadingTruncationCoeff shuOsherRK3Tableau taylor4Stencil1 taylor4Stencil2 (1 / 2) m ≠ 0 := by
    have hw := isConsistentClosurePair_taylor4
    obtain ⟨ht1_0, ht1_1, ht1_2, ht1_3, -⟩ := taylor4_1_vals
    obtain ⟨ht2_0, ht2_1, ht2_2, ht2_3, -⟩ := taylor4_2_vals
    intro m hm
    rw [(sspRK3_leadingTruncationCoeff_of_secondMoment_zero secondMomentCoeff_taylor4Stencil1
      secondMomentCoeff_taylor4Stencil2 (by norm_num : (1 / 2 : ℝ) ≠ 0) m).2]
    rcases hm with rfl | rfl
    · rw [interiorStencilOp_sq_const_one_one hw.1.1 hw.2.1, ht1_0, ht1_1, ht1_2, ht1_3, ht2_0]
      norm_num
    · rw [interiorStencilOp_sq_const_one_two hw.1.1 hw.2.1, ht1_0, ht2_0, ht2_1, ht2_2, ht2_3]
      norm_num
  have hlead_std : ∀ m ∈ ({1, 2} : Set ℕ),
      leadingTruncationCoeff shuOsherRK3Tableau standardStencil1 standardStencil2 (1 / 2) m ≠
        0 := by
    have hw := isConsistentClosurePair_standard
    obtain ⟨hs1_0, hs1_1, hs1_2, hs1_3, -⟩ := std1_vals
    obtain ⟨hs2_0, hs2_1, hs2_2, hs2_3, -⟩ := std2_vals
    obtain ⟨hdσ1, hdσ2, hD2σ1, hD2σ2⟩ := interiorStencilOp_standard_secondMomentVec
    intro m hm
    rw [leadingTruncationCoeff_def, sspRK3_truncationQuadFactor_eq]
    rcases hm with rfl | rfl
    · rw [secondMomentVec_one, secondMomentCoeff_standardStencil1, hdσ1, hD2σ1,
        interiorStencilOp_sq_const_one_one hw.1.1 hw.2.1, hs1_0, hs1_1, hs1_2, hs1_3, hs2_0]
      norm_num
    · rw [secondMomentVec_two, secondMomentCoeff_standardStencil2, hdσ2, hD2σ2,
        interiorStencilOp_sq_const_one_two hw.1.1 hw.2.1, hs1_0, hs2_0, hs2_1, hs2_2, hs2_3]
      norm_num
  refine ⟨hu_smooth, hu_pde, hgtt, hpi2_pos,
    fun m hm ↦ hnot_cube isConsistentClosurePair_standard
      (by rcases hm with rfl | rfl <;> omega) (hlead_std m hm),
    fun m hm ↦ hnot_cube isConsistentClosurePair_taylor4
      (by rcases hm with rfl | rfl <;> omega) (hlead_t4 m hm),
    fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hstep_eq]
    exact universal_order_restoring_closures_threeStage_isBigO le_rfl shuOsherRK3Tableau_isExplicit
      shuOsherRK3Tableau_isNodeConsistent shuOsherRK3Tableau_isOrderThree.isOrderTwo
      zero_lt_one (by norm_num) hu_smooth hu_pde (1 / 2) hm
  · rw [hstep_eq]
    exact prop_single_node_counterexample.2.2.2.2 zero_lt_one (by norm_num) hu_smooth hu_pde
      (1 / 2) hm

end Papers.arxiv_2604_09183
