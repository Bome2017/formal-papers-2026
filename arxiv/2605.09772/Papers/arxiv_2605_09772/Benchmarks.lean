module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Tonini, Soroush Rastegarpour,
Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson, "Safe Exploration for
Nonlinear Processes Using Online Gaussian Process Learning", arXiv:2605.09772 (v1),
https://arxiv.org/abs/2605.09772. Original paper copyright (c) 2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_09772/README.md.
-/

public import Papers.arxiv_2605_09772.Defs
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear Control Benchmarks, Three-Tank Plant, and Evaluation Metrics

Formalization of Sections 5, 6, and Appendix A of Tonini et al. (`arXiv:2605.09772v1`) in
`namespace Papers.arxiv_2605_09772`:

1. **2D polynomial benchmark (Section 5.1)**:
   coordinate evaluation, equilibrium, and affine-plus-residual decomposition of
   `Papers.arxiv_2605_09772.poly2DPlant` and `Papers.arxiv_2605_09772.poly2DResidual` (from
   `Defs.lean`), sampling step positivity `poly2DSamplingStep_pos`, zero first-order residual
   derivative `hasDerivAt_poly2DResidual_coord_one`, Kalman controllability
   `isControllable_poly2D`, and LQR weight positive definiteness (`posDef_poly2DLqrQ`,
   `posDef_poly2DLqrR`).
2. **Three-tank MIMO process (Section 5.2 & Appendix A)**:
   Torricelli flow laws (`torricelliOrificeCoeff`, `torricelliOutflow`, `torricelliInterflow`),
   Appendix A parameters `table8ThreeTankParams` (for `ThreeTankParams` from `Defs.lean`), ODE
   vector field `threeTankDynamics`, unactuated drift `threeTankDrift`, diagonal actuation
   matrix `threeTankActuationMatrix`, operational boxes (`threeTankStateBox`,
   `threeTankInputBox`), affine initial level family `threeTankInitLevel` and Appendix A initial
   state `table8ExpInitLevel`, AR(1) disturbance `ar1Disturbance`, and pump inflow `pumpInflow`,
   together with volume conservation, control affinity, actuation invertibility, box
   admissibility, and closed-form AR(1) unwinding.
3. **Evaluation and derived metrics (Section 6)**:
   `subsetTotalSumSquares`, `rSquared`, `empiricalCoverage`, `calibrationError95`,
   `meanPredictiveStd`, `meanPredictionIntervalWidth95`, and `ucbExplorationRatio`, with
   nonnegativity, upper bounds, perfect-fit characterizations, scalar homogeneity, and uncertainty
   monotonicity.

## Source correspondence

From `main.tex` (`arXiv:2605.09772v1`):
- Section 5, Section 5.1 (`main.tex:356-372`): `poly2DPlant_apply_zero`,
  `poly2DPlant_apply_one`, `poly2DResidual_apply_zero`, `poly2DResidual_apply_one`,
  `poly2DResidual_zero`, `poly2DSamplingStep_pos`, `poly2DPlant_eq_linear_add_residual`,
  `poly2DPlant_equilibrium_zero`, `hasDerivAt_poly2DResidual_coord_one`, `isControllable_poly2D`,
  `posDef_poly2DLqrQ`, `posDef_poly2DLqrR`.
- Section 5.2, Appendix A, Eqs. (18)–(22) (`main.tex:374-382, 823-855`):
  `torricelliOrificeCoeff`, `torricelliOutflow`, `torricelliInterflow`, `threeTankDynamics`,
  `threeTankDrift`, `threeTankActuationMatrix`, `threeTank_total_volume_balance`,
  `threeTankDynamics_eq_drift_add_mulVec`, `det_threeTankActuationMatrix_neg`,
  `isUnit_threeTankActuationMatrix`.
- Appendix A.5–A.7, Eqs. (26)–(27), Table 9 (`main.tex:865-926`): `threeTankStateBox`,
  `threeTankInputBox`, `threeTankInitLevel`, `table8ThreeTankParams`, `table8ExpInitLevel`,
  `threeTankInitLevel_mem_threeTankStateBox`, `table8ExpInitLevel_eq_threeTankInitLevel`,
  `table8ExpInitLevel_mem_stateBox`, `ar1Disturbance`, `pumpInflow`,
  `ar1Disturbance_eq_pow_add_sum`.
- Section 6, Tables 4–5 (`main.tex:388-406, 550-629`): `subsetTotalSumSquares`, `rSquared`,
  `rSquared_le_one`, `rSquared_self`, `rSquared_eq_one_iff`, `empiricalCoverage`,
  `empiricalCoverage_nonneg`, `empiricalCoverage_le_one`, `empiricalCoverage_mono_sigma`,
  `calibrationError95`, `meanPredictiveStd`, `meanPredictionIntervalWidth95`,
  `ucbExplorationRatio`.
-/

namespace Papers.arxiv_2605_09772

open Matrix

public section

/-! ### Section 5.1: Two-Dimensional Polynomial System Benchmark -/

section Poly2DBenchmark

/-- First coordinate of `Papers.arxiv_2605_09772.poly2DPlant` ($\dot{x}_1 = x_2$). -/
@[simp, grind =]
lemma poly2DPlant_apply_zero (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    poly2DPlant x u 0 = x 1 := by
  rw [poly2DPlant_def]; rfl

/-- Second coordinate of `Papers.arxiv_2605_09772.poly2DPlant`
($\dot{x}_2 = -2 x_2 + x_2^2 + u_0$). -/
@[simp, grind =]
lemma poly2DPlant_apply_one (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    poly2DPlant x u 1 = -2 * x 1 + (x 1) ^ 2 + u 0 := by
  rw [poly2DPlant_def]; rfl

/-- First coordinate of `Papers.arxiv_2605_09772.poly2DResidual` vanishes identically. -/
@[simp, grind =]
lemma poly2DResidual_apply_zero (x : Fin 2 → ℝ) :
    poly2DResidual x 0 = 0 := by
  rw [poly2DResidual_def]; rfl

/-- Second coordinate of `Papers.arxiv_2605_09772.poly2DResidual` equals $x_2^2$. -/
@[simp, grind =]
lemma poly2DResidual_apply_one (x : Fin 2 → ℝ) :
    poly2DResidual x 1 = (x 1) ^ 2 := by
  rw [poly2DResidual_def]; rfl

/-- At the origin $x = 0$, `Papers.arxiv_2605_09772.poly2DResidual` vanishes. -/
@[simp, grind =]
theorem poly2DResidual_zero : poly2DResidual 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The sampling interval `Papers.arxiv_2605_09772.poly2DSamplingStep` is strictly positive. -/
theorem poly2DSamplingStep_pos : 0 < poly2DSamplingStep := by
  rw [poly2DSamplingStep_def]
  norm_num

/-- Exact decomposition of `poly2DPlant` into its origin linearization $A x + B u$ plus the
quadratic residual $g(x) = (0, x_2^2)^\top$. -/
theorem poly2DPlant_eq_linear_add_residual (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    poly2DPlant x u = poly2DMatA *ᵥ x + poly2DMatB *ᵥ u + poly2DResidual x := by
  ext i
  fin_cases i
  · simp [poly2DMatA_def, poly2DMatB_def, dotProduct]
  · simp [poly2DMatA_def, poly2DMatB_def, dotProduct]
    ring

/-- The origin $(x, u) = (0, 0)$ is an equilibrium point of
`Papers.arxiv_2605_09772.poly2DPlant`. -/
@[simp, grind =]
theorem poly2DPlant_equilibrium_zero : poly2DPlant 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The active coordinate $x_2 \mapsto x_2^2$ of `poly2DResidual` has zero derivative at
$x_2 = 0$, confirming zero first-order residual contribution at the origin. -/
theorem hasDerivAt_poly2DResidual_coord_one :
    HasDerivAt (fun x₂ : ℝ ↦ x₂ ^ 2) 0 0 := by
  simpa using hasDerivAt_pow 2 (0 : ℝ)

/-- The linearized pair `(poly2DMatA, poly2DMatB)` of the 2D polynomial benchmark is Kalman
controllable over $\mathbb{R}$. -/
theorem isControllable_poly2D : Matrix.IsControllable poly2DMatA poly2DMatB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hb : poly2DMatB *ᵥ ![1] = ![0, 1] := by
    ext i
    fin_cases i <;> simp [poly2DMatB_def, Matrix.mulVec, dotProduct]
  have hab : (poly2DMatA ^ 1 * poly2DMatB) *ᵥ ![1] = ![1, -2] := by
    ext i
    fin_cases i <;> simp [poly2DMatA_def, poly2DMatB_def, Matrix.mulVec, dotProduct]
  have hmem_e1 : (![0, 1] : Fin 2 → ℝ) ∈ Matrix.reachableSubmodule poly2DMatA poly2DMatB := by
    rw [← hb]
    exact Matrix.mulVec_mem_reachableSubmodule poly2DMatA poly2DMatB ![1]
  have hmem_ab : (![1, -2] : Fin 2 → ℝ) ∈ Matrix.reachableSubmodule poly2DMatA poly2DMatB := by
    rw [← hab]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule poly2DMatA poly2DMatB 1 ![1]
  have he0_eq : (![1, -2] : Fin 2 → ℝ) + (2 : ℝ) • (![0, 1] : Fin 2 → ℝ) = ![1, 0] := by
    ext i
    fin_cases i <;> norm_num
  have hmem_e0 : (![1, 0] : Fin 2 → ℝ) ∈ Matrix.reachableSubmodule poly2DMatA poly2DMatB := by
    rw [← he0_eq]
    exact Submodule.add_mem _ hmem_ab (Submodule.smul_mem _ (2 : ℝ) hmem_e1)
  have hx_eq : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (x 0) hmem_e0)
    (Submodule.smul_mem _ (x 1) hmem_e1)

/-- The nominal LQR state weight matrix `Papers.arxiv_2605_09772.poly2DLqrQ` is positive
definite. -/
theorem posDef_poly2DLqrQ : poly2DLqrQ.PosDef := by
  rw [poly2DLqrQ_def]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)

/-- The nominal LQR control weight matrix `Papers.arxiv_2605_09772.poly2DLqrR` is positive
definite. -/
theorem posDef_poly2DLqrR : poly2DLqrR.PosDef := by
  rw [poly2DLqrR_def]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)

end Poly2DBenchmark

/-! ### Section 5.2 & Appendix A: Three-Tank Water-Level MIMO Process -/

section ThreeTankProcess

/-- Torricelli orifice flow coefficient $c = C_d \cdot a \cdot \sqrt{2 g}$ (Eqs. (18)–(19)). -/
noncomputable def torricelliOrificeCoeff (Cd area gGrav : ℝ) : ℝ :=
  Cd * area * √(2 * gGrav)

/-- Definitional expansion of `Papers.arxiv_2605_09772.torricelliOrificeCoeff`. -/
theorem torricelliOrificeCoeff_def (Cd area gGrav : ℝ) :
    torricelliOrificeCoeff Cd area gGrav = Cd * area * √(2 * gGrav) := by rfl

/-- Nonnegativity of `torricelliOrificeCoeff` for `0 ≤ Cd` and `0 ≤ area`. -/
theorem torricelliOrificeCoeff_nonneg {Cd area : ℝ} (hCd : 0 ≤ Cd) (hArea : 0 ≤ area)
    (gGrav : ℝ) :
    0 ≤ torricelliOrificeCoeff Cd area gGrav :=
  mul_nonneg (mul_nonneg hCd hArea) (Real.sqrt_nonneg _)

/-- Torricelli outlet drain flow $q_{i\downarrow}(h_i, v_i) = v_i \, c_{i\downarrow} \,
\sqrt{\max(h_i, 0)}$ (Eq. (18)). -/
noncomputable def torricelliOutflow (cOut h v : ℝ) : ℝ :=
  v * cOut * √(max h 0)

/-- Definitional expansion of `Papers.arxiv_2605_09772.torricelliOutflow`. -/
theorem torricelliOutflow_def (cOut h v : ℝ) :
    torricelliOutflow cOut h v = v * cOut * √(max h 0) := by rfl

/-- Nonnegativity of `torricelliOutflow` for `0 ≤ cOut` and `0 ≤ v`. -/
theorem torricelliOutflow_nonneg {cOut v : ℝ} (hc : 0 ≤ cOut) (hv : 0 ≤ v) (h : ℝ) :
    0 ≤ torricelliOutflow cOut h v :=
  mul_nonneg (mul_nonneg hv hc) (Real.sqrt_nonneg _)

/-- When the outlet valve is closed ($v = 0$), the Torricelli outlet flow vanishes. -/
@[simp, grind =]
lemma torricelliOutflow_zero_valve (cOut h : ℝ) :
    torricelliOutflow cOut h 0 = 0 := by
  simp [torricelliOutflow]

/-- When the liquid level is nonpositive ($h \le 0$), the Torricelli outlet flow vanishes. -/
theorem torricelliOutflow_of_nonpos (cOut : ℝ) {h : ℝ} (hh : h ≤ 0) (v : ℝ) :
    torricelliOutflow cOut h v = 0 := by
  simp [torricelliOutflow, max_eq_right hh]

/-- Torricelli directed inter-tank orifice flow
$q_{ij}(h_i, h_j) = c_{ij} \sqrt{\max(h_i - h_j, 0)}$ (Eq. (19)). -/
noncomputable def torricelliInterflow (cInter hi hj : ℝ) : ℝ :=
  cInter * √(max (hi - hj) 0)

/-- Definitional expansion of `Papers.arxiv_2605_09772.torricelliInterflow`. -/
theorem torricelliInterflow_def (cInter hi hj : ℝ) :
    torricelliInterflow cInter hi hj = cInter * √(max (hi - hj) 0) := by rfl

/-- Nonnegativity of `torricelliInterflow` for `0 ≤ cInter`. -/
theorem torricelliInterflow_nonneg {cInter : ℝ} (hc : 0 ≤ cInter) (hi hj : ℝ) :
    0 ≤ torricelliInterflow cInter hi hj :=
  mul_nonneg hc (Real.sqrt_nonneg _)

/-- When $h_i \le h_j$, the directed Torricelli inter-tank flow from tank $i$ to tank $j$
vanishes. -/
theorem torricelliInterflow_of_le (cInter : ℝ) {hi hj : ℝ} (h : hi ≤ hj) :
    torricelliInterflow cInter hi hj = 0 := by
  have hsub : hi - hj ≤ 0 := sub_nonpos.mpr h
  simp [torricelliInterflow, max_eq_right hsub]

/-- At equal liquid levels ($h_i = h_j$), the directed Torricelli inter-tank flow vanishes. -/
@[simp, grind =]
lemma torricelliInterflow_self (cInter h : ℝ) :
    torricelliInterflow cInter h h = 0 :=
  torricelliInterflow_of_le cInter le_rfl

/-- Benchmark three-tank plant parameter values from Appendix A (Table 9). -/
noncomputable def table8ThreeTankParams : ThreeTankParams where
  area := fun _ ↦ 15 / 1000
  cOut := fun _ ↦ 1373 / 10000000
  c12 := 824 / 10000000
  c21 := 824 / 10000000
  c23 := 824 / 10000000
  c32 := 824 / 10000000
  hMin := fun _ ↦ 12 / 100
  hMax := fun _ ↦ 30 / 100

/-- Definitional equation for `Papers.arxiv_2605_09772.table8ThreeTankParams`. -/
theorem table8ThreeTankParams_def :
    table8ThreeTankParams =
      { area := fun _ ↦ 15 / 1000
        cOut := fun _ ↦ 1373 / 10000000
        c12 := 824 / 10000000
        c21 := 824 / 10000000
        c23 := 824 / 10000000
        c32 := 824 / 10000000
        hMin := fun _ ↦ 12 / 100
        hMax := fun _ ↦ 30 / 100 } := by rfl

/-- Tank cross-sectional areas in `table8ThreeTankParams` are strictly positive. -/
theorem table8ThreeTankParams_area_pos (i : Fin 3) :
    0 < table8ThreeTankParams.area i := by
  norm_num [table8ThreeTankParams]

/-- Outlet orifice coefficients in `table8ThreeTankParams` are strictly positive. -/
theorem table8ThreeTankParams_cOut_pos (i : Fin 3) :
    0 < table8ThreeTankParams.cOut i := by
  norm_num [table8ThreeTankParams]

/-- Minimum level thresholds in `table8ThreeTankParams` are strictly positive. -/
theorem table8ThreeTankParams_hMin_pos (i : Fin 3) :
    0 < table8ThreeTankParams.hMin i := by
  norm_num [table8ThreeTankParams]

/-- Lower level bounds are pointwise bounded above by upper level bounds in
`table8ThreeTankParams`. -/
theorem table8ThreeTankParams_hMin_le_hMax :
    table8ThreeTankParams.hMin ≤ table8ThreeTankParams.hMax := fun _ ↦ by
  norm_num [table8ThreeTankParams]

/-- Continuous-time nonlinear mass-balance ODE vector field $\dot{h} = f(h, v; q_p)$ of the
three-tank water-level process (Eqs. (20)–(22)). -/
noncomputable def threeTankDynamics (p : ThreeTankParams) (qp : ℝ) (h v : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![(torricelliInterflow p.c21 (h 1) (h 0) - torricelliInterflow p.c12 (h 0) (h 1) -
      torricelliOutflow (p.cOut 0) (h 0) (v 0)) / p.area 0,
    (qp + torricelliInterflow p.c12 (h 0) (h 1) - torricelliInterflow p.c21 (h 1) (h 0) +
      torricelliInterflow p.c32 (h 2) (h 1) - torricelliInterflow p.c23 (h 1) (h 2) -
      torricelliOutflow (p.cOut 1) (h 1) (v 1)) / p.area 1,
    (torricelliInterflow p.c23 (h 1) (h 2) - torricelliInterflow p.c32 (h 2) (h 1) -
      torricelliOutflow (p.cOut 2) (h 2) (v 2)) / p.area 2]

/-- Definitional expansion of `Papers.arxiv_2605_09772.threeTankDynamics`. -/
theorem threeTankDynamics_def (p : ThreeTankParams) (qp : ℝ) (h v : Fin 3 → ℝ) :
    threeTankDynamics p qp h v =
      ![(torricelliInterflow p.c21 (h 1) (h 0) - torricelliInterflow p.c12 (h 0) (h 1) -
          torricelliOutflow (p.cOut 0) (h 0) (v 0)) / p.area 0,
        (qp + torricelliInterflow p.c12 (h 0) (h 1) - torricelliInterflow p.c21 (h 1) (h 0) +
          torricelliInterflow p.c32 (h 2) (h 1) - torricelliInterflow p.c23 (h 1) (h 2) -
          torricelliOutflow (p.cOut 1) (h 1) (v 1)) / p.area 1,
        (torricelliInterflow p.c23 (h 1) (h 2) - torricelliInterflow p.c32 (h 2) (h 1) -
          torricelliOutflow (p.cOut 2) (h 2) (v 2)) / p.area 2] := by rfl

/-- First coordinate of `threeTankDynamics` ($\dot{h}_1$, Eq. (20)). -/
@[simp, grind =]
lemma threeTankDynamics_apply_zero (p : ThreeTankParams) (qp : ℝ) (h v : Fin 3 → ℝ) :
    threeTankDynamics p qp h v 0 =
      (torricelliInterflow p.c21 (h 1) (h 0) - torricelliInterflow p.c12 (h 0) (h 1) -
        torricelliOutflow (p.cOut 0) (h 0) (v 0)) / p.area 0 := by rfl

/-- Second coordinate of `threeTankDynamics` ($\dot{h}_2$, Eq. (21)). -/
@[simp, grind =]
lemma threeTankDynamics_apply_one (p : ThreeTankParams) (qp : ℝ) (h v : Fin 3 → ℝ) :
    threeTankDynamics p qp h v 1 =
      (qp + torricelliInterflow p.c12 (h 0) (h 1) - torricelliInterflow p.c21 (h 1) (h 0) +
        torricelliInterflow p.c32 (h 2) (h 1) - torricelliInterflow p.c23 (h 1) (h 2) -
        torricelliOutflow (p.cOut 1) (h 1) (v 1)) / p.area 1 := by rfl

/-- Third coordinate of `threeTankDynamics` ($\dot{h}_3$, Eq. (22)). -/
@[simp, grind =]
lemma threeTankDynamics_apply_two (p : ThreeTankParams) (qp : ℝ) (h v : Fin 3 → ℝ) :
    threeTankDynamics p qp h v 2 =
      (torricelliInterflow p.c23 (h 1) (h 2) - torricelliInterflow p.c32 (h 2) (h 1) -
        torricelliOutflow (p.cOut 2) (h 2) (v 2)) / p.area 2 := by rfl

/-- Unactuated drift vector field $f_{\mathrm{drift}}(h; q_p) = f(h, 0; q_p)$ when all outlet
valves are closed ($v = 0$). -/
noncomputable def threeTankDrift (p : ThreeTankParams) (qp : ℝ) (h : Fin 3 → ℝ) : Fin 3 → ℝ :=
  threeTankDynamics p qp h 0

/-- Definitional expansion of `Papers.arxiv_2605_09772.threeTankDrift`. -/
theorem threeTankDrift_def (p : ThreeTankParams) (qp : ℝ) (h : Fin 3 → ℝ) :
    threeTankDrift p qp h = threeTankDynamics p qp h 0 := by rfl

/-- State-dependent diagonal actuation matrix
$G(h) = \mathrm{diag}_{i=1}^3 \bigl(-c_{i\downarrow}\sqrt{\max(h_i, 0)} / A_i\bigr)$. -/
noncomputable def threeTankActuationMatrix (p : ThreeTankParams) (h : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ -(p.cOut i * √(max (h i) 0) / p.area i)

/-- Definitional expansion of `Papers.arxiv_2605_09772.threeTankActuationMatrix`. -/
theorem threeTankActuationMatrix_def (p : ThreeTankParams) (h : Fin 3 → ℝ) :
    threeTankActuationMatrix p h =
      Matrix.diagonal fun i ↦ -(p.cOut i * √(max (h i) 0) / p.area i) := by rfl

/-- Admissible water-level state box
$\mathcal{X} = \{h \in \mathbb{R}^3 \mid h_i^{\min} \le h_i \le h_i^{\max}\}$
(Appendix A.5). -/
def threeTankStateBox (p : ThreeTankParams) : Set (Fin 3 → ℝ) :=
  Set.Icc p.hMin p.hMax

/-- Definitional expansion of `Papers.arxiv_2605_09772.threeTankStateBox`. -/
theorem threeTankStateBox_def (p : ThreeTankParams) :
    threeTankStateBox p = Set.Icc p.hMin p.hMax := by rfl

/-- Membership characterization for `Papers.arxiv_2605_09772.threeTankStateBox`. -/
@[simp, grind =]
lemma mem_threeTankStateBox_iff (p : ThreeTankParams) (h : Fin 3 → ℝ) :
    h ∈ threeTankStateBox p ↔ p.hMin ≤ h ∧ h ≤ p.hMax := Iff.rfl

/-- Admissible valve-opening input box
$\mathcal{U} = \{v \in \mathbb{R}^3 \mid 0 \le v_i \le 1\}$ (Appendix A.5). -/
def threeTankInputBox : Set (Fin 3 → ℝ) :=
  Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional expansion of `Papers.arxiv_2605_09772.threeTankInputBox`. -/
theorem threeTankInputBox_def :
    threeTankInputBox = Set.Icc (fun _ ↦ 0) (fun _ ↦ 1) := by rfl

/-- Membership characterization for `Papers.arxiv_2605_09772.threeTankInputBox`. -/
@[simp, grind =]
lemma mem_threeTankInputBox_iff (v : Fin 3 → ℝ) :
    v ∈ threeTankInputBox ↔ (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ 1) := Iff.rfl

/-- Affine initial liquid-level profile
$h_i^0(\alpha) = h_i^{\min} + \alpha_i (h_i^{\max} - h_i^{\min})$ (Eq. (27)). -/
def threeTankInitLevel (p : ThreeTankParams) (α : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ p.hMin i + α i * (p.hMax i - p.hMin i)

/-- Definitional expansion of `Papers.arxiv_2605_09772.threeTankInitLevel`. -/
theorem threeTankInitLevel_def (p : ThreeTankParams) (α : Fin 3 → ℝ) :
    threeTankInitLevel p α = fun i ↦ p.hMin i + α i * (p.hMax i - p.hMin i) := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2605_09772.threeTankInitLevel`. -/
@[simp, grind =]
lemma threeTankInitLevel_apply (p : ThreeTankParams) (α : Fin 3 → ℝ) (i : Fin 3) :
    threeTankInitLevel p α i = p.hMin i + α i * (p.hMax i - p.hMin i) := by rfl

/-- Default experimental initial water-level vector $h^0 = (0.22, 0.22, 0.22)^\top\,\mathrm{m}$
(Appendix A.7). -/
noncomputable def table8ExpInitLevel : Fin 3 → ℝ :=
  fun _ ↦ 22 / 100

/-- Definitional expansion of `Papers.arxiv_2605_09772.table8ExpInitLevel`. -/
theorem table8ExpInitLevel_def :
    table8ExpInitLevel = fun _ ↦ 22 / 100 := by rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2605_09772.table8ExpInitLevel`. -/
@[simp, grind =]
lemma table8ExpInitLevel_apply (i : Fin 3) :
    table8ExpInitLevel i = 22 / 100 := by rfl

/-- Discrete-time first-order autoregressive disturbance sequence $d_k$ defined by $d_0 = d_0$
and $d_{k+1} = \rho_d d_k + \omega_k$ (Eq. (26)). -/
def ar1Disturbance (ρd d0 : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => d0
  | k + 1 => ρd * ar1Disturbance ρd d0 ω k + ω k

/-- Structural recursion characterization of `Papers.arxiv_2605_09772.ar1Disturbance`. -/
theorem ar1Disturbance_def (ρd d0 : ℝ) (ω : ℕ → ℝ) :
    ar1Disturbance ρd d0 ω = Nat.rec d0 (fun k dk ↦ ρd * dk + ω k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ar1Disturbance, ih]

/-- Initial value $d_0$ of `Papers.arxiv_2605_09772.ar1Disturbance`. -/
@[simp, grind =]
lemma ar1Disturbance_zero (ρd d0 : ℝ) (ω : ℕ → ℝ) :
    ar1Disturbance ρd d0 ω 0 = d0 := by rfl

/-- Recursive step $d_{k+1} = \rho_d d_k + \omega_k$ of `ar1Disturbance`. -/
@[simp, grind =]
lemma ar1Disturbance_succ (ρd d0 : ℝ) (ω : ℕ → ℝ) (k : ℕ) :
    ar1Disturbance ρd d0 ω (k + 1) = ρd * ar1Disturbance ρd d0 ω k + ω k := by rfl

/-- Discrete-time pump inflow disturbance model $q_p(k) = \bar{q}_p (1 + \epsilon_k) + d_k$
(Eq. (26)). -/
def pumpInflow (qpBar ρd d0 : ℝ) (ε ω : ℕ → ℝ) (k : ℕ) : ℝ :=
  qpBar * (1 + ε k) + ar1Disturbance ρd d0 ω k

/-- Definitional expansion of `Papers.arxiv_2605_09772.pumpInflow`. -/
theorem pumpInflow_def (qpBar ρd d0 : ℝ) (ε ω : ℕ → ℝ) (k : ℕ) :
    pumpInflow qpBar ρd d0 ε ω k = qpBar * (1 + ε k) + ar1Disturbance ρd d0 ω k := by rfl

/-- Total liquid volume mass-balance conservation law: when all tank areas $A_i \neq 0$,
$\sum_{i=1}^3 A_i \dot{h}_i = q_p - \sum_{i=1}^3 q_{i\downarrow}(h_i, v_i)$ as internal
inter-tank orifice flows cancel pairwise. -/
theorem threeTank_total_volume_balance {p : ThreeTankParams} (hArea : ∀ i, p.area i ≠ 0)
    (qp : ℝ) (h v : Fin 3 → ℝ) :
    ∑ i : Fin 3, p.area i * threeTankDynamics p qp h v i =
      qp - ∑ i : Fin 3, torricelliOutflow (p.cOut i) (h i) (v i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, threeTankDynamics_apply_zero,
    threeTankDynamics_apply_one, threeTankDynamics_apply_two,
    mul_div_cancel₀ _ (hArea 0), mul_div_cancel₀ _ (hArea 1), mul_div_cancel₀ _ (hArea 2)]
  ring

/-- Control-affinity decomposition $f(h, v; q_p) = f_{\mathrm{drift}}(h; q_p) + G(h) v$ of the
three-tank dynamics. -/
theorem threeTankDynamics_eq_drift_add_mulVec (p : ThreeTankParams) (qp : ℝ)
    (h v : Fin 3 → ℝ) :
    threeTankDynamics p qp h v =
      threeTankDrift p qp h + threeTankActuationMatrix p h *ᵥ v := by
  ext i
  fin_cases i <;>
    simp [threeTankDrift, threeTankActuationMatrix, torricelliOutflow, Matrix.mulVec_diagonal] <;>
    ring

/-- On any state $h \in \mathcal{X}$ with $A_i > 0$, $c_{i\downarrow} > 0$, and
$h_i^{\min} > 0$, the determinant of `threeTankActuationMatrix p h` is strictly negative. -/
theorem det_threeTankActuationMatrix_neg {p : ThreeTankParams} {h : Fin 3 → ℝ}
    (hArea : ∀ i, 0 < p.area i) (hcOut : ∀ i, 0 < p.cOut i) (hhMin : ∀ i, 0 < p.hMin i)
    (hh : h ∈ threeTankStateBox p) :
    (threeTankActuationMatrix p h).det < 0 := by
  rw [threeTankActuationMatrix_def, Matrix.det_diagonal, Fin.prod_univ_three]
  have hdiag_pos : ∀ i : Fin 3, 0 < p.cOut i * √(max (h i) 0) / p.area i := fun i ↦ by
    have hhi_pos : 0 < h i := lt_of_lt_of_le (hhMin i) (hh.1 i)
    have hmax_pos : 0 < max (h i) 0 := lt_of_lt_of_le hhi_pos (le_max_left _ _)
    exact div_pos (mul_pos (hcOut i) (Real.sqrt_pos.mpr hmax_pos)) (hArea i)
  have h0 := hdiag_pos 0
  have h1 := hdiag_pos 1
  have h2 := hdiag_pos 2
  nlinarith [mul_pos h0 h1, mul_pos (mul_pos h0 h1) h2]

/-- On any state $h \in \mathcal{X}$ with $A_i > 0$, $c_{i\downarrow} > 0$, and
$h_i^{\min} > 0$, `threeTankActuationMatrix p h` is invertible (`IsUnit`). -/
theorem isUnit_threeTankActuationMatrix {p : ThreeTankParams} {h : Fin 3 → ℝ}
    (hArea : ∀ i, 0 < p.area i) (hcOut : ∀ i, 0 < p.cOut i) (hhMin : ∀ i, 0 < p.hMin i)
    (hh : h ∈ threeTankStateBox p) :
    IsUnit (threeTankActuationMatrix p h) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.mk0 _ (det_threeTankActuationMatrix_neg hArea hcOut hhMin hh).ne)

/-- Whenever $h^{\min} \le h^{\max}$ and $\alpha_i \in [0, 1]$, `threeTankInitLevel p α` lies in
`threeTankStateBox p`. -/
theorem threeTankInitLevel_mem_threeTankStateBox {p : ThreeTankParams} {α : Fin 3 → ℝ}
    (hMinMax : p.hMin ≤ p.hMax) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    threeTankInitLevel p α ∈ threeTankStateBox p := by
  rw [mem_threeTankStateBox_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [threeTankInitLevel_apply, le_add_iff_nonneg_right]
    exact mul_nonneg (hα i).1 (sub_nonneg.mpr (hMinMax i))
  · simp only [threeTankInitLevel_apply]
    have hdiff : 0 ≤ p.hMax i - p.hMin i := sub_nonneg.mpr (hMinMax i)
    have hmul : α i * (p.hMax i - p.hMin i) ≤ 1 * (p.hMax i - p.hMin i) :=
      mul_le_mul_of_nonneg_right (hα i).2 hdiff
    linarith

/-- `table8ExpInitLevel` ($h_i^0 = 0.22\,\mathrm{m}$) equals `threeTankInitLevel` at
`table8ThreeTankParams` with $\alpha_i = 5 / 9 \in (0, 1)$. -/
theorem table8ExpInitLevel_eq_threeTankInitLevel :
    table8ExpInitLevel = threeTankInitLevel table8ThreeTankParams (fun _ ↦ 5 / 9) := by
  ext i
  norm_num [table8ExpInitLevel, threeTankInitLevel, table8ThreeTankParams]

/-- `table8ExpInitLevel` lies in the admissible state box of `table8ThreeTankParams`. -/
theorem table8ExpInitLevel_mem_stateBox :
    table8ExpInitLevel ∈ threeTankStateBox table8ThreeTankParams := by
  rw [table8ExpInitLevel_eq_threeTankInitLevel]
  exact threeTankInitLevel_mem_threeTankStateBox table8ThreeTankParams_hMin_le_hMax
    (fun _ ↦ by constructor <;> norm_num)

/-- Closed-form variation-of-constants formula for `ar1Disturbance`:
$d_k = \rho_d^k d_0 + \sum_{j=0}^{k-1} \rho_d^{k - 1 - j} \omega_j$. -/
theorem ar1Disturbance_eq_pow_add_sum (ρd d0 : ℝ) (ω : ℕ → ℝ) (k : ℕ) :
    ar1Disturbance ρd d0 ω k =
      ρd ^ k * d0 + ∑ j ∈ Finset.range k, ρd ^ (k - 1 - j) * ω j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ar1Disturbance_succ, ih, mul_add, ← mul_assoc, ← pow_succ', Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [← mul_assoc, ← pow_succ', show k - j = k - 1 - j + 1 by omega]

end ThreeTankProcess

/-! ### Section 6: Safe-Exploration Evaluation & Derived Metrics -/

section SafeExplorationMetrics

variable {ι : Type*}

/-- Finite-sample total sum of squares
$\mathrm{TSS}(s, y) = \sum_{i \in s} \bigl(y_i - |s|^{-1} \sum_{j \in s} y_j\bigr)^2$. -/
noncomputable def subsetTotalSumSquares (s : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (y i - (s.card : ℝ)⁻¹ * ∑ j ∈ s, y j) ^ 2

/-- Definitional expansion of `Papers.arxiv_2605_09772.subsetTotalSumSquares`. -/
theorem subsetTotalSumSquares_def (s : Finset ι) (y : ι → ℝ) :
    subsetTotalSumSquares s y = ∑ i ∈ s, (y i - (s.card : ℝ)⁻¹ * ∑ j ∈ s, y j) ^ 2 := by rfl

/-- Nonnegativity of `Papers.arxiv_2605_09772.subsetTotalSumSquares`. -/
theorem subsetTotalSumSquares_nonneg (s : Finset ι) (y : ι → ℝ) :
    0 ≤ subsetTotalSumSquares s y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Finite-sample coefficient of determination
$R^2(s, y, \hat{y}) = 1 - \bigl(\sum_{i \in s} (y_i - \hat{y}_i)^2\bigr) / \mathrm{TSS}(s, y)$. -/
noncomputable def rSquared (s : Finset ι) (y yHat : ι → ℝ) : ℝ :=
  1 - (∑ i ∈ s, (y i - yHat i) ^ 2) / subsetTotalSumSquares s y

/-- Definitional expansion of `Papers.arxiv_2605_09772.rSquared`. -/
theorem rSquared_def (s : Finset ι) (y yHat : ι → ℝ) :
    rSquared s y yHat =
      1 - (∑ i ∈ s, (y i - yHat i) ^ 2) / subsetTotalSumSquares s y := by rfl

/-- The coefficient of determination `Papers.arxiv_2605_09772.rSquared` never exceeds $1$. -/
theorem rSquared_le_one (s : Finset ι) (y yHat : ι → ℝ) :
    rSquared s y yHat ≤ 1 :=
  sub_le_self 1
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (subsetTotalSumSquares_nonneg s y))

/-- When `0 < subsetTotalSumSquares s y`, `rSquared s y yHat = 1` iff `yHat` matches `y` on `s`. -/
theorem rSquared_eq_one_iff {s : Finset ι} {y yHat : ι → ℝ}
    (hTSS : 0 < subsetTotalSumSquares s y) :
    rSquared s y yHat = 1 ↔ ∀ i ∈ s, yHat i = y i := by
  rw [rSquared_def, sub_eq_self, div_eq_zero_iff, or_iff_left hTSS.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun i _ ↦ ?_
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Perfect predictions ($\hat{y} = y$) attain $R^2(s, y, y) = 1$. -/
@[simp, grind =]
theorem rSquared_self (s : Finset ι) (y : ι → ℝ) :
    rSquared s y y = 1 := by
  simp [rSquared_def]

/-- Empirical prediction-interval coverage probability
$\widehat{\mathrm{PICP}}(s, z, g, \mu, \sigma) = |s|^{-1} \sum_{i \in s}
\mathbf{1}\{|g_i - \mu_i| \le z \sigma_i\}$ (totalized to $0$ when $s = \emptyset$). -/
noncomputable def empiricalCoverage (s : Finset ι) (z : ℝ) (g μ σ : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, if |g i - μ i| ≤ z * σ i then (1 : ℝ) else 0

/-- Definitional expansion of `Papers.arxiv_2605_09772.empiricalCoverage`. -/
theorem empiricalCoverage_def (s : Finset ι) (z : ℝ) (g μ σ : ι → ℝ) :
    empiricalCoverage s z g μ σ =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, if |g i - μ i| ≤ z * σ i then (1 : ℝ) else 0 := by rfl

/-- Nonnegativity of `Papers.arxiv_2605_09772.empiricalCoverage`. -/
theorem empiricalCoverage_nonneg (s : Finset ι) (z : ℝ) (g μ σ : ι → ℝ) :
    0 ≤ empiricalCoverage s z g μ σ := by
  rw [empiricalCoverage_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

/-- Upper bound `Papers.arxiv_2605_09772.empiricalCoverage s z g μ σ ≤ 1`. -/
theorem empiricalCoverage_le_one (s : Finset ι) (z : ℝ) (g μ σ : ι → ℝ) :
    empiricalCoverage s z g μ σ ≤ 1 := by
  by_cases hs : s.Nonempty
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    rw [empiricalCoverage_def, inv_mul_le_iff₀ hpos, mul_one]
    calc
      (∑ i ∈ s, if |g i - μ i| ≤ z * σ i then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = (s.card : ℝ) := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, empiricalCoverage_def]
    norm_num

/-- Monotonicity of `empiricalCoverage` in $\sigma$: for `0 ≤ z` and `σ₁ ≤ σ₂` on `s`,
empirical coverage never decreases. -/
theorem empiricalCoverage_mono_sigma {s : Finset ι} {z : ℝ} (hz : 0 ≤ z) (g μ : ι → ℝ)
    {σ₁ σ₂ : ι → ℝ} (hσ : ∀ i ∈ s, σ₁ i ≤ σ₂ i) :
    empiricalCoverage s z g μ σ₁ ≤ empiricalCoverage s z g μ σ₂ := by
  rw [empiricalCoverage_def, empiricalCoverage_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases h1 : |g i - μ i| ≤ z * σ₁ i
  · have h2 : |g i - μ i| ≤ z * σ₂ i :=
      h1.trans (mul_le_mul_of_nonneg_left (hσ i hi) hz)
    simp [h1, h2]
  · split_ifs <;> norm_num

/-- Empirical calibration error $|\widehat{\mathrm{PICP}}_{0.95} - 0.95|$ of nominal $95\%$
Gaussian predictive intervals ($z = 1.96$, Table 4). -/
noncomputable def calibrationError95 (s : Finset ι) (g μ σ : ι → ℝ) : ℝ :=
  |empiricalCoverage s (196 / 100) g μ σ - 95 / 100|

/-- Definitional expansion of `Papers.arxiv_2605_09772.calibrationError95`. -/
theorem calibrationError95_def (s : Finset ι) (g μ σ : ι → ℝ) :
    calibrationError95 s g μ σ =
      |empiricalCoverage s (196 / 100) g μ σ - 95 / 100| := by rfl

/-- Nonnegativity of `Papers.arxiv_2605_09772.calibrationError95`. -/
theorem calibrationError95_nonneg (s : Finset ι) (g μ σ : ι → ℝ) :
    0 ≤ calibrationError95 s g μ σ :=
  abs_nonneg _

/-- Mean predictive standard deviation $\bar{\sigma}(s, \sigma) = |s|^{-1} \sum_{i \in s} \sigma_i$
(totalized to $0$ when $s = \emptyset$). -/
noncomputable def meanPredictiveStd (s : Finset ι) (σ : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i

/-- Definitional expansion of `Papers.arxiv_2605_09772.meanPredictiveStd`. -/
theorem meanPredictiveStd_def (s : Finset ι) (σ : ι → ℝ) :
    meanPredictiveStd s σ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i := by rfl

/-- Nonnegativity of `meanPredictiveStd` for pointwise nonnegative `σ` on `s`. -/
theorem meanPredictiveStd_nonneg {s : Finset ι} {σ : ι → ℝ} (hσ : ∀ i ∈ s, 0 ≤ σ i) :
    0 ≤ meanPredictiveStd s σ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hσ)

/-- Pointwise monotonicity of `Papers.arxiv_2605_09772.meanPredictiveStd` on `s`. -/
theorem meanPredictiveStd_mono {s : Finset ι} {σ₁ σ₂ : ι → ℝ}
    (hσ : ∀ i ∈ s, σ₁ i ≤ σ₂ i) :
    meanPredictiveStd s σ₁ ≤ meanPredictiveStd s σ₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hσ) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Scalar homogeneity of `Papers.arxiv_2605_09772.meanPredictiveStd`. -/
theorem meanPredictiveStd_const_mul (s : Finset ι) (c : ℝ) (σ : ι → ℝ) :
    meanPredictiveStd s (fun i ↦ c * σ i) = c * meanPredictiveStd s σ := by
  rw [meanPredictiveStd_def, meanPredictiveStd_def, ← Finset.mul_sum, mul_left_comm]

/-- Mean $95\%$ prediction-interval width $\mathrm{MPIW}_{0.95}(s, \sigma) = 3.92 \, \bar{\sigma}$
(Table 4). -/
noncomputable def meanPredictionIntervalWidth95 (s : Finset ι) (σ : ι → ℝ) : ℝ :=
  (392 / 100 : ℝ) * meanPredictiveStd s σ

/-- Definitional expansion of `Papers.arxiv_2605_09772.meanPredictionIntervalWidth95`. -/
theorem meanPredictionIntervalWidth95_def (s : Finset ι) (σ : ι → ℝ) :
    meanPredictionIntervalWidth95 s σ = (392 / 100 : ℝ) * meanPredictiveStd s σ := by rfl

/-- Nonnegativity of `meanPredictionIntervalWidth95` for pointwise nonnegative `σ` on `s`. -/
theorem meanPredictionIntervalWidth95_nonneg {s : Finset ι} {σ : ι → ℝ}
    (hσ : ∀ i ∈ s, 0 ≤ σ i) :
    0 ≤ meanPredictionIntervalWidth95 s σ :=
  mul_nonneg (by norm_num) (meanPredictiveStd_nonneg hσ)

/-- Pointwise monotonicity of `Papers.arxiv_2605_09772.meanPredictionIntervalWidth95` on `s`. -/
theorem meanPredictionIntervalWidth95_mono {s : Finset ι} {σ₁ σ₂ : ι → ℝ}
    (hσ : ∀ i ∈ s, σ₁ i ≤ σ₂ i) :
    meanPredictionIntervalWidth95 s σ₁ ≤ meanPredictionIntervalWidth95 s σ₂ :=
  mul_le_mul_of_nonneg_left (meanPredictiveStd_mono hσ) (by norm_num)

/-- Scalar homogeneity of `Papers.arxiv_2605_09772.meanPredictionIntervalWidth95`. -/
theorem meanPredictionIntervalWidth95_const_mul (s : Finset ι) (c : ℝ) (σ : ι → ℝ) :
    meanPredictionIntervalWidth95 s (fun i ↦ c * σ i) =
      c * meanPredictionIntervalWidth95 s σ := by
  rw [meanPredictionIntervalWidth95_def, meanPredictionIntervalWidth95_def,
    meanPredictiveStd_const_mul, mul_left_comm]

/-- Upper Confidence Bound (UCB) exploration-to-exploitation ratio
$\rho_k = (\beta \sigma_k) / |\mu_k|$ (Section 6.4, Table 4). -/
noncomputable def ucbExplorationRatio (β μk σk : ℝ) : ℝ :=
  (β * σk) / |μk|

/-- Definitional expansion of `Papers.arxiv_2605_09772.ucbExplorationRatio`. -/
theorem ucbExplorationRatio_def (β μk σk : ℝ) :
    ucbExplorationRatio β μk σk = (β * σk) / |μk| := by rfl

/-- Nonnegativity of `ucbExplorationRatio` for `0 ≤ β` and `0 ≤ σk`. -/
theorem ucbExplorationRatio_nonneg {β σk : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σk) (μk : ℝ) :
    0 ≤ ucbExplorationRatio β μk σk :=
  div_nonneg (mul_nonneg hβ hσ) (abs_nonneg μk)

/-- Monotonicity of `ucbExplorationRatio` in `σk` for `0 ≤ β`. -/
theorem ucbExplorationRatio_mono_sigma {β : ℝ} (hβ : 0 ≤ β) (μk : ℝ) {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) :
    ucbExplorationRatio β μk σ₁ ≤ ucbExplorationRatio β μk σ₂ :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hβ) (abs_nonneg μk)

end SafeExplorationMetrics

end

end Papers.arxiv_2605_09772
