module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anutam Srinivasan, Antoine Leeman, Glen
   Chou, "Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized
   System Level Synthesis", arXiv:2602.12047 (v1), https://arxiv.org/abs/2602.12047. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import Papers.arxiv_2602_12047.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

/-!
# Ellipsoidal Weighted Conformal Prediction, Cholesky Ball Equivalence, and Online Calibration

Learned-dynamics training losses, Mahalanobis ellipsoidal nonconformity scores, distance-decay
weighted conformal prediction (WCP) weights and quantiles, origin-centered error ellipsoids, exact
Cholesky unit-ball equivalence, nominal marginal WCP coverage guarantees, quadcopter covariance
shrinkage, and online calibration dataset augmentation for `arXiv:2602.12047v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2602_12047.mseDynamicsLoss`, `Papers.arxiv_2602_12047.mgnllLoss`: mean-squared
  dynamics training loss and multivariate Gaussian negative-log-likelihood (MGNLL) covariance loss.
- `Papers.arxiv_2602_12047.ellipsoidalScore`, `Papers.arxiv_2602_12047.ellipsoidalScore_one`:
  Mahalanobis nonconformity score $s_k(x, u, y)$ and specialization to the Euclidean CP-Ball score.
- `Papers.arxiv_2602_12047.rhoWeight`, `Papers.arxiv_2602_12047.calibNormWeight`,
  `Papers.arxiv_2602_12047.calibTestWeight`, `Papers.arxiv_2602_12047.calibThreshold`,
  `Papers.arxiv_2602_12047.calibThresholdReal`: distance-decay weights $\rho^{\|(z, v)-(x_i,
  u_i)\|_2}$, normalized conformal weights, and calibrated $(1 - \alpha)$-quantiles.
- `Papers.arxiv_2602_12047.ellipsoidalCPSet`, `Papers.arxiv_2602_12047.errorEllipsoid`,
  `Papers.arxiv_2602_12047.choleskyFactorOfPosDef`, `Papers.arxiv_2602_12047.errorScaleMatrix`,
  `Papers.arxiv_2602_12047.errorEllipsoid_coe_eq_image_unitBall`: ellipsoidal prediction sets,
  Minkowski error-ellipsoid translation, Cholesky scaling $V(z_k, v_k) = q_{1-\alpha_k} L(z_k,
  v_k)$, and exact equivalence $\mathcal{E}(z_k, v_k) = V(z_k, v_k)\mathcal{B}^{n_x}$.
- `Papers.arxiv_2602_12047.nominal_cp_coverage_ge`,
  `Papers.arxiv_2602_12047.nominal_error_ellipsoid_coverage_ge`,
  `Papers.arxiv_2602_12047.nominal_ball_error_coverage_ge`,
  `Papers.arxiv_2602_12047.nominal_error_ellipsoid_coverage_indep_ge`: finite-sample WCP coverage
  guarantees for predicted states, origin-centered error ellipsoids, and Cholesky ball images.
- `Papers.arxiv_2602_12047.blendedCovariance`,
  `Papers.arxiv_2602_12047.appendCalibrationPoint`: quadcopter identity-blended covariance and
  online calibration point augmentation.

## Source correspondence

In `l4dc2026-sample.tex` (`arXiv:2602.12047v1`):
- `\label{sec:cp_err_bound}` (lines 461–464): `mseDynamicsLoss`, `mgnllLoss`.
- `\label{eq:non_conform}`, `\label{sec:results}` (line 667): `ellipsoidalScore`,
  `ellipsoidalScore_one`.
- `\label{eq:ellip_prediction_set}`, `\label{eq:rho_weights}`: `rhoWeight`, `calibNormWeight`,
  `calibTestWeight`, `calibThreshold`, `calibThresholdReal`, `ellipsoidalCPSet`.
- `\label{eq:cp_guarantee_f}`, `\label{eq:ball_form_vzk}`: `errorEllipsoid`,
  `choleskyFactorOfPosDef`, `errorScaleMatrix`, `errorEllipsoid_coe_eq_image_unitBall`,
  `nominal_cp_coverage_ge`, `nominal_ball_error_coverage_ge`.
- `\label{alg:robust_mpc}`, `\label{sec:results}` (line 838):
  `appendCalibrationPoint`, `blendedCovariance`.

## Formalization notes

None in this module; see `Papers/arxiv_2602_12047/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Metric ProbabilityTheory Real Set Statistics WithLp
open scoped ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2602_12047

/-! ### 1. Dynamics model MSE and MGNLL covariance training losses -/

/-- Summed Euclidean prediction error $\sum_{k=0}^{N-1} \|f(x_k, u_k) - \hat f(x_k, u_k)\|_2$ used
to train the nominal dynamics model $\hat f$ on a dataset of size $N$. -/
def mseDynamicsLoss {N nx nu : ℕ} (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : Fin N → StateVec nx) (u : Fin N → ControlVec nu) : ℝ :=
  ∑ k : Fin N, ‖f (x k) (u k) - fHat (x k) (u k)‖

theorem mseDynamicsLoss_def {N nx nu : ℕ} (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : Fin N → StateVec nx) (u : Fin N → ControlVec nu) :
    mseDynamicsLoss f fHat x u = ∑ k : Fin N, ‖f (x k) (u k) - fHat (x k) (u k)‖ := rfl

theorem mseDynamicsLoss_eq_sum_dynamicsError {N nx nu : ℕ}
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : Fin N → StateVec nx) (u : Fin N → ControlVec nu) :
    mseDynamicsLoss f fHat x u = ∑ k : Fin N, ‖dynamicsError f fHat (x k) (u k)‖ := rfl

theorem mseDynamicsLoss_nonneg {N nx nu : ℕ} (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : Fin N → StateVec nx) (u : Fin N → ControlVec nu) :
    0 ≤ mseDynamicsLoss f fHat x u :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem mseDynamicsLoss_self {N nx nu : ℕ} (f : StateVec nx → ControlVec nu → StateVec nx)
    (x : Fin N → StateVec nx) (u : Fin N → ControlVec nu) :
    mseDynamicsLoss f f x u = 0 := by
  simp [mseDynamicsLoss_def]

/-- Multivariate Gaussian negative-log-likelihood (MGNLL) loss (omitting the additive constant
$\frac{1}{2} n_x \ln(2\pi)$) for training the spatially varying covariance network $\Sigma(x, u)$:
$\frac{1}{2}((f(x,u)-\hat f(x,u))^\top \Sigma(x,u)^{-1}(f(x,u)-\hat f(x,u)) + \ln\det\Sigma(x,u))$.
-/
def mgnllLoss {nx nu : ℕ} (covMat : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) : ℝ :=
  (1 / 2 : ℝ) *
    (ProbabilityTheory.mahalanobisForm (covMat x u) (f x u - fHat x u) + Real.log (covMat x u).det)

theorem mgnllLoss_def {nx nu : ℕ}
    (covMat : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    mgnllLoss covMat f fHat x u =
      (1 / 2 : ℝ) *
        (ProbabilityTheory.mahalanobisForm (covMat x u) (f x u - fHat x u) +
          Real.log (covMat x u).det) := rfl

theorem mgnllLoss_eq_dynamicsError {nx nu : ℕ}
    (covMat : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    mgnllLoss covMat f fHat x u =
      (1 / 2 : ℝ) *
        (ProbabilityTheory.mahalanobisForm (covMat x u) (dynamicsError f fHat x u) +
          Real.log (covMat x u).det) := rfl

@[simp, grind =]
theorem mgnllLoss_self {nx nu : ℕ}
    (covMat : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ)
    (f : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    mgnllLoss covMat f f x u = (1 / 2 : ℝ) * Real.log (covMat x u).det := by
  simp [mgnllLoss_def]

/-- For positive-definite $\Sigma(x, u)$, $\det \Sigma(x, u) > 0$ (so `Real.log` is evaluated on
$(0, \infty)$) and `mgnllLoss` is bounded below by its zero-residual value
$\frac{1}{2} \ln \det \Sigma(x, u)$. -/
theorem half_mul_log_det_le_mgnllLoss {nx nu : ℕ}
    {covMat : StateVec nx → ControlVec nu → Matrix (Fin nx) (Fin nx) ℝ}
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    {x : StateVec nx} {u : ControlVec nu} (hS : (covMat x u).PosDef) :
    0 < (covMat x u).det ∧
      (1 / 2 : ℝ) * Real.log (covMat x u).det ≤ mgnllLoss covMat f fHat x u := by
  refine ⟨hS.det_pos, ?_⟩
  rw [mgnllLoss_def]
  have hnonneg : 0 ≤ ProbabilityTheory.mahalanobisForm (covMat x u) (f x u - fHat x u) :=
    ProbabilityTheory.mahalanobisSq_nonneg hS.posSemidef (fHat x u) (f x u)
  linarith

/-! ### 2. Ellipsoidal Mahalanobis nonconformity score -/

/-- Ellipsoidal nonconformity score $s_k(x, u, y) = \sqrt{(y - \hat f(x, u))^\top S^{-1}
(y - \hat f(x, u))}$ at covariance $S = \Sigma(z_k, v_k)$. -/
def ellipsoidalScore {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) (y : StateVec nx) : ℝ :=
  ProbabilityTheory.mahalanobisDist S (fHat x u) y

theorem ellipsoidalScore_def {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) (y : StateVec nx) :
    ellipsoidalScore S fHat x u y = ProbabilityTheory.mahalanobisDist S (fHat x u) y := rfl

theorem ellipsoidalScore_nonneg {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) (y : StateVec nx) :
    0 ≤ ellipsoidalScore S fHat x u y :=
  ProbabilityTheory.mahalanobisDist_nonneg S (fHat x u) y

@[simp, grind =]
theorem ellipsoidalScore_self {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx) (x : StateVec nx) (u : ControlVec nu) :
    ellipsoidalScore S fHat x u (fHat x u) = 0 :=
  ProbabilityTheory.mahalanobisDist_self S (fHat x u)

@[simp, grind =]
theorem ellipsoidalScore_eq_zero_iff {nx nu : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) (y : StateVec nx) :
    ellipsoidalScore S fHat x u y = 0 ↔ y = fHat x u :=
  ProbabilityTheory.mahalanobisDist_eq_zero_iff hS (fHat x u) y

/-- Replacing $S$ with the identity matrix $I_{n_x}$ specializes `ellipsoidalScore` to the
Euclidean residual norm $\|y - \hat f(x, u)\|_2$ of the CP-Ball baseline. -/
@[simp, grind =]
theorem ellipsoidalScore_one {nx nu : ℕ} (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) (y : StateVec nx) :
    ellipsoidalScore (1 : Matrix (Fin nx) (Fin nx) ℝ) fHat x u y = ‖y - fHat x u‖ :=
  ProbabilityTheory.mahalanobisDist_one (fHat x u) y

theorem ellipsoidalScore_eq_mahalanobisDist_zero {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) (y : StateVec nx) :
    ellipsoidalScore S fHat x u y = ProbabilityTheory.mahalanobisDist S 0 (y - fHat x u) := by
  simp [ellipsoidalScore_def, ProbabilityTheory.mahalanobisDist_def]

theorem ellipsoidalScore_dynamicsError {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f fHat : StateVec nx → ControlVec nu → StateVec nx) (x : StateVec nx) (u : ControlVec nu) :
    ellipsoidalScore S fHat x u (f x u) =
      ProbabilityTheory.mahalanobisDist S 0 (dynamicsError f fHat x u) :=
  ellipsoidalScore_eq_mahalanobisDist_zero S fHat x u (f x u)

/-- Continuity of $y \mapsto \mathrm{mahalanobisDist}\,S\,m\,y$ on `StateVec nx`. -/
theorem continuous_mahalanobisDist_right {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (m : StateVec nx) : Continuous (ProbabilityTheory.mahalanobisDist S m) := by
  have hlin : Continuous (fun v : StateVec nx ↦ S⁻¹.toEuclideanLin v) :=
    S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  have hsub : Continuous (fun y : StateVec nx ↦ y - m) := continuous_id.sub continuous_const
  have hform : Continuous (fun y : StateVec nx ↦ ProbabilityTheory.mahalanobisForm S (y - m)) :=
    hsub.inner (hlin.comp hsub)
  exact Real.continuous_sqrt.comp hform

/-- Continuity of $y \mapsto s_k(x, u, y)$ in the observed next state $y$. -/
theorem continuous_ellipsoidalScore_right {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx) (x : StateVec nx) (u : ControlVec nu) :
    Continuous (ellipsoidalScore S fHat x u) :=
  continuous_mahalanobisDist_right S (fHat x u)

/-- Borel measurability of $y \mapsto s_k(x, u, y)$ in the observed next state $y$. -/
theorem measurable_ellipsoidalScore_right {nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx) (x : StateVec nx) (u : ControlVec nu) :
    Measurable (ellipsoidalScore S fHat x u) :=
  (continuous_ellipsoidalScore_right S fHat x u).measurable

/-- Composition measurability of `ellipsoidalScore` with any measurable random state `Y`. -/
theorem measurable_ellipsoidalScore_comp {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) {Y : Ω → StateVec nx} (hY : Measurable Y) :
    Measurable (fun ω ↦ ellipsoidalScore S fHat x u (Y ω)) :=
  (measurable_ellipsoidalScore_right S fHat x u).comp hY

/-! ### 3. Distance-decay WCP weights and calibrated threshold -/

/-- Unnormalized spatial-decay weight $w_i^k = \rho^{\|(z, v) - (x, u)\|_2}$ for $\rho \in (0, 1]$.
-/
def rhoWeight {nx nu : ℕ} (ρ : ℝ) (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) : ℝ :=
  ρ ^ jointDist z v x u

theorem rhoWeight_def {nx nu : ℕ} (ρ : ℝ) (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) :
    rhoWeight ρ z v x u = ρ ^ jointDist z v x u := rfl

@[simp, grind =]
theorem rhoWeight_self {nx nu : ℕ} (ρ : ℝ) (z : StateVec nx) (v : ControlVec nu) :
    rhoWeight ρ z v z v = 1 := by
  simp [rhoWeight_def]

@[simp, grind =]
theorem rhoWeight_one {nx nu : ℕ} (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) :
    rhoWeight 1 z v x u = 1 := by
  simp [rhoWeight_def]

theorem rhoWeight_comm {nx nu : ℕ} (ρ : ℝ) (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) :
    rhoWeight ρ z v x u = rhoWeight ρ x u z v := by
  rw [rhoWeight_def, rhoWeight_def, jointDist_comm]

theorem rhoWeight_pos {nx nu : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) :
    0 < rhoWeight ρ z v x u :=
  Real.rpow_pos_of_pos hρ _

theorem rhoWeight_nonneg {nx nu : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (z : StateVec nx) (v : ControlVec nu)
    (x : StateVec nx) (u : ControlVec nu) :
    0 ≤ rhoWeight ρ z v x u :=
  Real.rpow_nonneg hρ _

theorem rhoWeight_le_one {nx nu : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (z : StateVec nx) (v : ControlVec nu) (x : StateVec nx) (u : ControlVec nu) :
    rhoWeight ρ z v x u ≤ 1 :=
  Real.rpow_le_one hρ0 hρ1 (jointDist_nonneg z v x u)

/-- Normalized calibration weight $\tilde w_i^k = w_i^k / (1 + \sum_{j=0}^{n-1} w_j^k)$ tailored to
nominal state-control pair `(z, v)`. -/
def calibNormWeight {n nx nu : ℕ} (ρ : ℝ) (xCal : Fin n → StateVec nx)
    (uCal : Fin n → ControlVec nu) (z : StateVec nx) (v : ControlVec nu) (i : Fin n) : ℝ :=
  Statistics.conformalNormWeight (fun j ↦ rhoWeight ρ z v (xCal j) (uCal j)) i

theorem calibNormWeight_def {n nx nu : ℕ} (ρ : ℝ) (xCal : Fin n → StateVec nx)
    (uCal : Fin n → ControlVec nu) (z : StateVec nx) (v : ControlVec nu) (i : Fin n) :
    calibNormWeight ρ xCal uCal z v i =
      Statistics.conformalNormWeight (fun j ↦ rhoWeight ρ z v (xCal j) (uCal j)) i := rfl

theorem calibNormWeight_eq_div {n nx nu : ℕ} (ρ : ℝ) (xCal : Fin n → StateVec nx)
    (uCal : Fin n → ControlVec nu) (z : StateVec nx) (v : ControlVec nu) (i : Fin n) :
    calibNormWeight ρ xCal uCal z v i =
      rhoWeight ρ z v (xCal i) (uCal i) / (1 + ∑ j : Fin n, rhoWeight ρ z v (xCal j) (uCal j)) :=
  rfl

/-- Normalized test weight $\tilde w_{\mathrm{test}}^k = 1 / (1 + \sum_{j=0}^{n-1} w_j^k)$ placed at
$+\infty$. -/
def calibTestWeight {n nx nu : ℕ} (ρ : ℝ) (xCal : Fin n → StateVec nx)
    (uCal : Fin n → ControlVec nu) (z : StateVec nx) (v : ControlVec nu) : ℝ :=
  Statistics.conformalTestWeight (fun j ↦ rhoWeight ρ z v (xCal j) (uCal j))

theorem calibTestWeight_def {n nx nu : ℕ} (ρ : ℝ) (xCal : Fin n → StateVec nx)
    (uCal : Fin n → ControlVec nu) (z : StateVec nx) (v : ControlVec nu) :
    calibTestWeight ρ xCal uCal z v =
      Statistics.conformalTestWeight (fun j ↦ rhoWeight ρ z v (xCal j) (uCal j)) := rfl

theorem calibTestWeight_eq_div {n nx nu : ℕ} (ρ : ℝ) (xCal : Fin n → StateVec nx)
    (uCal : Fin n → ControlVec nu) (z : StateVec nx) (v : ControlVec nu) :
    calibTestWeight ρ xCal uCal z v =
      1 / (1 + ∑ j : Fin n, rhoWeight ρ z v (xCal j) (uCal j)) := rfl

section CalibWeights

variable {n nx nu : ℕ} {ρ : ℝ}
variable (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
variable (z : StateVec nx) (v : ControlVec nu)

theorem calibNormWeight_nonneg (hρ : 0 ≤ ρ) (i : Fin n) :
    0 ≤ calibNormWeight ρ xCal uCal z v i :=
  Statistics.conformalNormWeight_nonneg (fun j ↦ rhoWeight_nonneg hρ z v (xCal j) (uCal j)) i

theorem calibTestWeight_pos (hρ : 0 ≤ ρ) :
    0 < calibTestWeight ρ xCal uCal z v :=
  Statistics.conformalTestWeight_pos fun j ↦ rhoWeight_nonneg hρ z v (xCal j) (uCal j)

theorem calibTestWeight_nonneg (hρ : 0 ≤ ρ) :
    0 ≤ calibTestWeight ρ xCal uCal z v :=
  (calibTestWeight_pos xCal uCal z v hρ).le

theorem calibNormWeight_le_calibTestWeight (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : Fin n) :
    calibNormWeight ρ xCal uCal z v i ≤ calibTestWeight ρ xCal uCal z v :=
  Statistics.conformalNormWeight_le_conformalTestWeight
    (fun j ↦ rhoWeight_nonneg hρ0 z v (xCal j) (uCal j))
    (fun j ↦ rhoWeight_le_one hρ0 hρ1 z v (xCal j) (uCal j)) i

theorem sum_calibNormWeight_add_test_eq_one (hρ : 0 ≤ ρ) :
    (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i) + calibTestWeight ρ xCal uCal z v = 1 :=
  Statistics.sum_conformalNormWeight_add_test_eq_one
    fun j ↦ rhoWeight_nonneg hρ z v (xCal j) (uCal j)

theorem sum_calibNormWeight_lt_one (hρ : 0 ≤ ρ) :
    ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i < 1 :=
  Statistics.sum_conformalNormWeight_lt_one fun j ↦ rhoWeight_nonneg hρ z v (xCal j) (uCal j)

theorem sum_calibNormWeight_le_one (hρ : 0 ≤ ρ) :
    ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i ≤ 1 :=
  Statistics.sum_conformalNormWeight_le_one fun j ↦ rhoWeight_nonneg hρ z v (xCal j) (uCal j)

end CalibWeights

/-- Extended-real $(1 - \alpha)$-quantile $q_{1-\alpha}(z, v) \in \overline{\mathbb{R}}$ of the
weighted empirical nonconformity distribution $\hat S_k = \sum_{i=0}^{n-1} \tilde w_i^k \delta_{s_i}
+ \tilde w_{\mathrm{test}}^k \delta_{+\infty}$. -/
def calibThreshold {n nx nu : ℕ} (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) : EReal :=
  Statistics.weightedConformalQuantile
    (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
    (fun i ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i)) (1 - α)

theorem calibThreshold_def {n nx nu : ℕ} (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) :
    calibThreshold ρ α S fHat xCal uCal yCal z v =
      Statistics.weightedConformalQuantile
        (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
        (fun i ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i)) (1 - α) := rfl

/-- Real-valued calibrated quantile threshold `(calibThreshold ...).toReal`. -/
def calibThresholdReal {n nx nu : ℕ} (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) : ℝ :=
  Statistics.weightedConformalQuantileReal
    (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
    (fun i ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i)) (1 - α)

theorem calibThresholdReal_def {n nx nu : ℕ} (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) :
    calibThresholdReal ρ α S fHat xCal uCal yCal z v =
      Statistics.weightedConformalQuantileReal
        (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
        (fun i ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i)) (1 - α) := rfl

/-- Exact finiteness criterion: `calibThreshold < ⊤` holds iff the total normalized calibration
weight at `(z, v)` is at least `1 - α` (explaining quantile divergence when $\rho$ is too small). -/
theorem calibThreshold_lt_top_iff {n nx nu : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) :
    calibThreshold ρ α S fHat xCal uCal yCal z v < ⊤ ↔
      1 - α ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i :=
  Statistics.weightedConformalQuantile_lt_top_iff
    (calibNormWeight_nonneg xCal uCal z v hρ) _ _ (1 - α)

/-- When $\alpha < 1$ and $1 - \alpha \le \sum_i \tilde w_i^k$, coercing `calibThresholdReal` to
`EReal` recovers `calibThreshold`. -/
theorem coe_calibThresholdReal {n nx nu : ℕ} {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα1 : α < 1)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    {xCal : Fin n → StateVec nx} {uCal : Fin n → ControlVec nu} (yCal : Fin n → StateVec nx)
    {z : StateVec nx} {v : ControlVec nu}
    (hcal : 1 - α ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i) :
    (calibThresholdReal ρ α S fHat xCal uCal yCal z v : EReal) =
      calibThreshold ρ α S fHat xCal uCal yCal z v :=
  Statistics.coe_weightedConformalQuantileReal
    (calibNormWeight_nonneg xCal uCal z v hρ) _ _ (sub_pos.mpr hα1) hcal

/-- Nonnegativity of `calibThresholdReal` for $\rho \ge 0$. -/
theorem calibThresholdReal_nonneg {n nx nu : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) :
    0 ≤ calibThresholdReal ρ α S fHat xCal uCal yCal z v :=
  Statistics.weightedConformalQuantileReal_nonneg
    (calibNormWeight_nonneg xCal uCal z v hρ) _
    (fun i ↦ ellipsoidalScore_nonneg S fHat (xCal i) (uCal i) (yCal i)) (1 - α)

/-! ### 4. Ellipsoidal prediction sets, Cholesky ball equivalence, and nominal WCP coverage -/

/-- Ellipsoidal conformal prediction set $\mathcal{C}(z, v; q) = \{y \in \mathcal{X} \mid
s_k(z, v, y) \le q\}$ centered at the nominal prediction $\hat f(z, v)$. -/
def ellipsoidalCPSet {nx nu : ℕ} (Xset : Set (StateVec nx)) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx) (q : EReal)
    (z : StateVec nx) (v : ControlVec nu) : Set (StateVec nx) :=
  Statistics.conformalPredictionSet Xset
    (fun p : StateVec nx × ControlVec nu ↦ ellipsoidalScore S fHat p.1 p.2) q (z, v)

theorem ellipsoidalCPSet_def {nx nu : ℕ} (Xset : Set (StateVec nx))
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (q : EReal) (z : StateVec nx) (v : ControlVec nu) :
    ellipsoidalCPSet Xset S fHat q z v =
      Statistics.conformalPredictionSet Xset
        (fun p : StateVec nx × ControlVec nu ↦ ellipsoidalScore S fHat p.1 p.2) q (z, v) := rfl

@[simp, grind =]
theorem mem_ellipsoidalCPSet_iff {nx nu : ℕ} {Xset : Set (StateVec nx)}
    {S : Matrix (Fin nx) (Fin nx) ℝ} {fHat : StateVec nx → ControlVec nu → StateVec nx}
    {q : EReal} {z : StateVec nx} {v : ControlVec nu} {y : StateVec nx} :
    y ∈ ellipsoidalCPSet Xset S fHat q z v ↔
      y ∈ Xset ∧ (ellipsoidalScore S fHat z v y : EReal) ≤ q := Iff.rfl

/-- Origin-centered model-error ellipsoid $\mathcal{E}(z_k, v_k) = \{e \in \mathbb{R}^{n_x} \mid
\sqrt{e^\top S^{-1} e} \le q\}$. -/
def errorEllipsoid {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ) (q : EReal) : Set (StateVec nx) :=
  {e : StateVec nx | (ProbabilityTheory.mahalanobisDist S 0 e : EReal) ≤ q}

theorem errorEllipsoid_def {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ) (q : EReal) :
    errorEllipsoid S q =
      {e : StateVec nx | (ProbabilityTheory.mahalanobisDist S 0 e : EReal) ≤ q} := rfl

@[simp, grind =]
theorem mem_errorEllipsoid_iff {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ} {q : EReal}
    {e : StateVec nx} :
    e ∈ errorEllipsoid S q ↔ (ProbabilityTheory.mahalanobisDist S 0 e : EReal) ≤ q := Iff.rfl

theorem zero_mem_errorEllipsoid {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ) {q : EReal}
    (hq : 0 ≤ q) : (0 : StateVec nx) ∈ errorEllipsoid S q := by
  simpa [mem_errorEllipsoid_iff] using hq

theorem errorEllipsoid_mono {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ) {q₁ q₂ : EReal}
    (hq : q₁ ≤ q₂) : errorEllipsoid S q₁ ⊆ errorEllipsoid S q₂ :=
  fun _ he ↦ he.trans hq

/-- Equivalence between `dynamicsError f fHat z v ∈ errorEllipsoid S q` and the nonconformity
score bound `s_k(z, v, f(z, v)) ≤ q`. -/
@[grind =]
theorem dynamicsError_mem_errorEllipsoid_iff {nx nu : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    {f fHat : StateVec nx → ControlVec nu → StateVec nx} {q : EReal}
    {z : StateVec nx} {v : ControlVec nu} :
    dynamicsError f fHat z v ∈ errorEllipsoid S q ↔
      (ellipsoidalScore S fHat z v (f z v) : EReal) ≤ q := by
  rw [mem_errorEllipsoid_iff, ellipsoidalScore_dynamicsError]

/-- Minkowski translation identity $\mathcal{C}(z, v; q) \oplus \{-\hat f(z, v)\} = \mathcal{E}$ on
the full state space $\mathcal{X} = \mathbb{R}^{n_x}$. -/
theorem ellipsoidalCPSet_univ_add_neg_eq_errorEllipsoid {nx nu : ℕ}
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (q : EReal) (z : StateVec nx) (v : ControlVec nu) :
    ellipsoidalCPSet Set.univ S fHat q z v + {-fHat z v} = errorEllipsoid S q := by
  ext e
  rw [Set.mem_add]
  constructor
  · rintro ⟨y, hy, w, hw, rfl⟩
    rw [Set.mem_singleton_iff.mp hw, ← sub_eq_add_neg, mem_errorEllipsoid_iff,
      ← ellipsoidalScore_eq_mahalanobisDist_zero]
    exact hy.2
  · intro he
    refine ⟨e + fHat z v, ⟨trivial, ?_⟩, -fHat z v, rfl, by abel⟩
    dsimp only
    rw [ellipsoidalScore_eq_mahalanobisDist_zero, add_sub_cancel_right]
    exact he

/-- Lower-triangular Cholesky factor $L$ of a positive-definite real matrix $S$, extracted from
`TauCeti.cholesky` and satisfying $L L^\top = S$ with positive diagonal entries. -/
def choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  (TauCeti.cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).1

theorem choleskyFactorOfPosDef_def {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef) :
    choleskyFactorOfPosDef hS =
      (TauCeti.cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).1 :=
  rfl

/-- Cholesky reconstruction identity $L L^\top = S$. -/
@[simp]
theorem choleskyFactorOfPosDef_mul_transpose {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) :
    choleskyFactorOfPosDef hS * (choleskyFactorOfPosDef hS)ᵀ = S :=
  TauCeti.cholesky_mul_transpose
    ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩

theorem isLowerTriangular_choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) : (choleskyFactorOfPosDef hS).IsLowerTriangular :=
  (TauCeti.cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).2.1

theorem diag_pos_choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) (i : Fin nx) : 0 < choleskyFactorOfPosDef hS i i :=
  (TauCeti.cholesky ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).2.2 i

theorem det_pos_choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) : 0 < (choleskyFactorOfPosDef hS).det := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_choleskyFactorOfPosDef hS)]
  exact Finset.prod_pos fun i _ ↦ diag_pos_choleskyFactorOfPosDef hS i

theorem isUnit_det_choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) : IsUnit (choleskyFactorOfPosDef hS).det :=
  isUnit_iff_ne_zero.mpr (det_pos_choleskyFactorOfPosDef hS).ne'

theorem isUnit_choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) : IsUnit (choleskyFactorOfPosDef hS) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_choleskyFactorOfPosDef hS)

/-- Exact isometric correspondence between the Cholesky factor $L$ and Mahalanobis distance:
$\mathrm{mahalanobisDist}\,S\,0\,(L \xi) = \|\xi\|_2$. -/
theorem mahalanobisDist_choleskyFactorOfPosDef {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) (ξ : StateVec nx) :
    ProbabilityTheory.mahalanobisDist S 0 ((choleskyFactorOfPosDef hS).toEuclideanLin ξ) =
      ‖ξ‖ := by
  let L := choleskyFactorOfPosDef hS
  have hS_eq : S = L * 1 * Lᵀ := by
    rw [Matrix.mul_one]
    exact (choleskyFactorOfPosDef_mul_transpose hS).symm
  have haff := ProbabilityTheory.mahalanobisDist_affine
    (S := (1 : Matrix (Fin nx) (Fin nx) ℝ)) (isUnit_det_choleskyFactorOfPosDef hS) 0 0 ξ
  simp only [map_zero, add_zero, ProbabilityTheory.mahalanobisDist_one, sub_zero] at haff
  rwa [← hS_eq] at haff

/-- Disturbance scaling matrix $V(z_k, v_k) := q \cdot L(z_k, v_k)$ mapping the unit Euclidean ball
$\mathcal{B}^{n_x}$ onto the origin-centered error ellipsoid $\mathcal{E}(z_k, v_k)$. -/
def errorScaleMatrix {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef) (q : ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  q • choleskyFactorOfPosDef hS

theorem errorScaleMatrix_def {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef)
    (q : ℝ) : errorScaleMatrix hS q = q • choleskyFactorOfPosDef hS := rfl

@[simp, grind =]
theorem errorScaleMatrix_zero {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef) :
    errorScaleMatrix hS 0 = 0 :=
  zero_smul _ _

/-- **Cholesky Ball Equivalence**: for every positive-definite $S$ and nonnegative radius $q \ge 0$,
the origin-centered error ellipsoid $\mathcal{E}(S, q)$ equals the image $V \mathcal{B}^{n_x}$ of
`unitBall nx` under `errorScaleMatrix hS q = q • L`. -/
theorem errorEllipsoid_coe_eq_image_unitBall {nx : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosDef) {q : ℝ} (hq : 0 ≤ q) :
    errorEllipsoid S (q : EReal) = (errorScaleMatrix hS q).toEuclideanLin '' unitBall nx := by
  let L := choleskyFactorOfPosDef hS
  have hsmul_apply : ∀ ξ : StateVec nx,
      (errorScaleMatrix hS q).toEuclideanLin ξ = L.toEuclideanLin (q • ξ) := fun ξ ↦ by
    rw [errorScaleMatrix_def, map_smul, LinearMap.smul_apply, map_smul]
  ext e
  simp only [mem_errorEllipsoid_iff, EReal.coe_le_coe_iff, Set.mem_image, mem_unitBall_iff]
  constructor
  · intro he
    rcases eq_or_lt_of_le hq with rfl | hqpos
    · have he0 : e = 0 := (ProbabilityTheory.mahalanobisDist_eq_zero_iff hS 0 e).mp
        (le_antisymm he (ProbabilityTheory.mahalanobisDist_nonneg S 0 e))
      exact ⟨0, norm_zero.le.trans zero_le_one, by simp [he0]⟩
    · let ξ : StateVec nx := q⁻¹ • L⁻¹.toEuclideanLin e
      have hLξ : L.toEuclideanLin (q • ξ) = e := by
        dsimp only [ξ]
        rw [smul_inv_smul₀ hqpos.ne', ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv _ (isUnit_det_choleskyFactorOfPosDef hS), Matrix.toLpLin_one,
          LinearMap.id_apply]
      refine ⟨ξ, ?_, by rw [hsmul_apply, hLξ]⟩
      have hnorm : ‖q • ξ‖ = ProbabilityTheory.mahalanobisDist S 0 e := by
        rw [← mahalanobisDist_choleskyFactorOfPosDef hS (q • ξ), hLξ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hqpos] at hnorm
      exact le_of_mul_le_mul_left (by linarith) hqpos
  · rintro ⟨ξ, hξ, rfl⟩
    rw [hsmul_apply, mahalanobisDist_choleskyFactorOfPosDef hS, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hq]
    exact mul_le_of_le_one_right hq hξ

/-- Cholesky ball representation at the calibrated quantile `calibThreshold` whenever
$1 - \alpha \le \sum_i \tilde w_i^k$. -/
theorem errorEllipsoid_calibThreshold_eq_image_unitBall {n nx nu : ℕ} {ρ α : ℝ}
    {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef) (hρ : 0 ≤ ρ) (hα1 : α < 1)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    {xCal : Fin n → StateVec nx} {uCal : Fin n → ControlVec nu} (yCal : Fin n → StateVec nx)
    {z : StateVec nx} {v : ControlVec nu}
    (hcal : 1 - α ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i) :
    errorEllipsoid S (calibThreshold ρ α S fHat xCal uCal yCal z v) =
      (errorScaleMatrix hS (calibThresholdReal ρ α S fHat xCal uCal yCal z v)).toEuclideanLin ''
        unitBall nx := by
  rw [← coe_calibThresholdReal hρ hα1 S fHat yCal hcal]
  exact errorEllipsoid_coe_eq_image_unitBall hS
    (calibThresholdReal_nonneg hρ α S fHat xCal uCal yCal z v)

/-- Combined $(n + 1)$-tuple of random calibration scores $s_{i,k}(\omega)$ ($i < n$) and test score
$s_{k,k}(\omega)$ at index `Fin.last n`. -/
def calibAndTestScores {Ω : Type*} {n nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (yTest : Ω → StateVec nx) : Fin (n + 1) → Ω → ℝ :=
  Fin.snoc (α := fun _ ↦ Ω → ℝ)
    (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
    (fun ω ↦ ellipsoidalScore S fHat z v (yTest ω))

@[simp, grind =]
theorem calibAndTestScores_castSucc {Ω : Type*} {n nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (yTest : Ω → StateVec nx) (i : Fin n) (ω : Ω) :
    calibAndTestScores S fHat xCal uCal yCal z v yTest i.castSucc ω =
      ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω) := by
  simp [calibAndTestScores]

@[simp, grind =]
theorem calibAndTestScores_last {Ω : Type*} {n nx nu : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (yTest : Ω → StateVec nx) (ω : Ω) :
    calibAndTestScores S fHat xCal uCal yCal z v yTest (Fin.last n) ω =
      ellipsoidalScore S fHat z v (yTest ω) := by
  simp [calibAndTestScores]

theorem measurable_calibAndTestScores {Ω : Type*} [MeasurableSpace Ω] {n nx nu : ℕ}
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    {yCal : Fin n → Ω → StateVec nx} (z : StateVec nx) (v : ControlVec nu)
    {yTest : Ω → StateVec nx} (hyCal : ∀ i, Measurable (yCal i)) (hyTest : Measurable yTest)
    (j : Fin (n + 1)) :
    Measurable (calibAndTestScores S fHat xCal uCal yCal z v yTest j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa [calibAndTestScores] using measurable_ellipsoidalScore_comp S fHat z v hyTest
  · simpa [calibAndTestScores] using
      measurable_ellipsoidalScore_comp S fHat (xCal i) (uCal i) (hyCal i)

section NominalCoverage

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {n nx nu : ℕ} {ρ α : ℝ}

/-- **Nominal Ellipsoidal WCP Coverage Guarantee**: for $\rho \in (0, 1]$, $\alpha \in (0, 1)$, and
measurable calibration and test next-states, $\Pr[f(z_k, v_k) \in \mathcal{C}(z_k, v_k;
q_{1-\alpha_k})] \ge 1 - \alpha_k - \sum_i \tilde w_i^k d_{\mathrm{TV}}(S^{i,k}, S^{k,k})$. -/
theorem nominal_cp_coverage_ge (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Xset : Set (StateVec nx)) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i)) (hf : Measurable (fun ω ↦ f ω z v))
    (hX : ∀ᵐ ω ∂P, f ω z v ∈ Xset) :
    let scores := calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)
    1 - α - ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist (Statistics.swappedJointScoreLaw P scores i)
          (Statistics.jointScoreLaw P scores) ≤
      P.real {ω | f ω z v ∈ ellipsoidalCPSet Xset S fHat
        (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v) z v} := by
  let XObs : Fin (n + 1) → Ω → StateVec nx × ControlVec nu :=
    Fin.snoc (fun i _ ↦ (xCal i, uCal i)) (fun _ ↦ (z, v))
  let YObs : Fin (n + 1) → Ω → StateVec nx := Fin.snoc yCal (fun ω ↦ f ω z v)
  have hS_eq : (fun j ω ↦ ellipsoidalScore S fHat (XObs j ω).1 (XObs j ω).2 (YObs j ω)) =
      calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v) := by
    ext j ω
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [XObs, YObs, calibAndTestScores]
  have hcov := Statistics.weighted_conformal_predictionSet_coverage_ge P Xset
    (fun p : StateVec nx × ControlVec nu ↦ ellipsoidalScore S fHat p.1 p.2) XObs YObs hα
    (calibNormWeight_nonneg xCal uCal z v hρ.1.le)
    (calibNormWeight_le_calibTestWeight xCal uCal z v hρ.1.le hρ.2)
    (sum_calibNormWeight_add_test_eq_one xCal uCal z v hρ.1.le)
    (fun j ↦ (congrFun hS_eq j).symm ▸
      measurable_calibAndTestScores S fHat xCal uCal z v hyCal hf j)
    (by simpa [YObs] using hX)
  simpa only [hS_eq, YObs, XObs, Fin.snoc_last, Fin.snoc_castSucc, ellipsoidalCPSet_def,
    calibThreshold_def] using hcov

/-- **Nominal Error-Ellipsoid Coverage Guarantee**: $\Pr[\varepsilon(z_k, v_k) \in
\mathcal{E}(z_k, v_k)] \ge 1 - \alpha_k - \sum_i \tilde w_i^k d_{\mathrm{TV}}(S^{i,k}, S^{k,k})$. -/
theorem nominal_error_ellipsoid_coverage_ge (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i)) (hf : Measurable (fun ω ↦ f ω z v)) :
    let scores := calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)
    1 - α - ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist (Statistics.swappedJointScoreLaw P scores i)
          (Statistics.jointScoreLaw P scores) ≤
      P.real {ω | dynamicsError (f ω) fHat z v ∈
        errorEllipsoid S (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)} := by
  have hcov := nominal_cp_coverage_ge P hρ hα Set.univ S f fHat xCal uCal yCal z v hyCal hf
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
  simpa only [mem_ellipsoidalCPSet_iff, Set.mem_univ, true_and,
    ← dynamicsError_mem_errorEllipsoid_iff] using hcov

/-- **Cholesky Ball Coverage Guarantee**: when $S$ is positive definite and
$1 - \alpha_k \le \sum_i \tilde w_i^k$, $\Pr[\varepsilon(z_k, v_k) \in V(z_k, v_k)\mathcal{B}^{n_x}]
\ge 1 - \alpha_k - \sum_i \tilde w_i^k d_{\mathrm{TV}}(S^{i,k}, S^{k,k})$. -/
theorem nominal_ball_error_coverage_ge {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosDef)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    {xCal : Fin n → StateVec nx} {uCal : Fin n → ControlVec nu} (yCal : Fin n → Ω → StateVec nx)
    {z : StateVec nx} {v : ControlVec nu}
    (hcal : 1 - α ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i)
    (hyCal : ∀ i, Measurable (yCal i)) (hf : Measurable (fun ω ↦ f ω z v)) :
    let scores := calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)
    1 - α - ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist (Statistics.swappedJointScoreLaw P scores i)
          (Statistics.jointScoreLaw P scores) ≤
      P.real {ω | dynamicsError (f ω) fHat z v ∈
        (errorScaleMatrix hS
          (calibThresholdReal ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)).toEuclideanLin ''
          unitBall nx} := by
  have hcov := nominal_error_ellipsoid_coverage_ge P hρ hα S f fHat xCal uCal yCal z v hyCal hf
  simpa only [errorEllipsoid_calibThreshold_eq_image_unitBall hS hρ.1.le hα.2 fHat _ hcal]
    using hcov

/-- Independent marginal-score form of nominal error-ellipsoid coverage: under independent scores,
$\Pr[\varepsilon(z_k, v_k) \in \mathcal{E}(z_k, v_k)] \ge 1 - \alpha_k - 2 \sum_i \tilde w_i^k
d_{\mathrm{TV}}(S_{i,k}, S_{k,k})$. -/
theorem nominal_error_ellipsoid_coverage_indep_ge (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i)) (hf : Measurable (fun ω ↦ f ω z v))
    (hindep : ProbabilityTheory.iIndepFun
      (calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)) P) :
    let scores := calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)
    1 - α - 2 * ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist (P.map (scores i.castSucc)) (P.map (scores (Fin.last n))) ≤
      P.real {ω | dynamicsError (f ω) fHat z v ∈
        errorEllipsoid S (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)} := by
  have hcov := Statistics.weighted_conformal_coverage_indep_ge P hα
    (calibNormWeight_nonneg xCal uCal z v hρ.1.le)
    (calibNormWeight_le_calibTestWeight xCal uCal z v hρ.1.le hρ.2)
    (sum_calibNormWeight_add_test_eq_one xCal uCal z v hρ.1.le) hindep
    (measurable_calibAndTestScores S fHat xCal uCal z v hyCal hf)
  simpa only [calibAndTestScores_last, calibAndTestScores_castSucc, ← calibThreshold_def,
    ← dynamicsError_mem_errorEllipsoid_iff] using hcov

end NominalCoverage

/-! ### 5. Quadcopter covariance blending and online calibration augmentation -/

/-- Identity-blended covariance matrix $(1 - \tau) I_{n_x} + \tau S$ used in the 12D quadcopter
experiments to regularize conservativeness of the learned covariance model. -/
def blendedCovariance {nx : ℕ} (τ : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  ProbabilityTheory.covShrinkage τ 1 S

theorem blendedCovariance_def {nx : ℕ} (τ : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ) :
    blendedCovariance τ S = ProbabilityTheory.covShrinkage τ 1 S := rfl

theorem blendedCovariance_eq {nx : ℕ} (τ : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ) :
    blendedCovariance τ S = (1 - τ) • (1 : Matrix (Fin nx) (Fin nx) ℝ) + τ • S := rfl

@[simp, grind =]
theorem blendedCovariance_zero {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ) :
    blendedCovariance 0 S = 1 :=
  ProbabilityTheory.covShrinkage_zero 1 S

@[simp, grind =]
theorem blendedCovariance_one {nx : ℕ} (S : Matrix (Fin nx) (Fin nx) ℝ) :
    blendedCovariance 1 S = S :=
  ProbabilityTheory.covShrinkage_one 1 S

/-- For $\tau \in [0, 1)$ and any positive-semidefinite $S$, `blendedCovariance τ S` is strictly
positive definite. -/
theorem posDef_blendedCovariance_of_posSemidef {nx : ℕ} {τ : ℝ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hS : S.PosSemidef) :
    (blendedCovariance τ S).PosDef :=
  ProbabilityTheory.PosDef.posDef_covShrinkage_left hτ.1 hτ.2 Matrix.PosDef.one hS

/-- For $\tau \in [0, 1]$ and positive-definite $S$, `blendedCovariance τ S` is positive definite.
-/
theorem posDef_blendedCovariance {nx : ℕ} {τ : ℝ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hS : S.PosDef) :
    (blendedCovariance τ S).PosDef := by
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · simpa using hS
  · exact posDef_blendedCovariance_of_posSemidef ⟨hτ.1, hlt⟩ hS.posSemidef

/-- Online calibration dataset augmentation: appends a newly observed online datum `xNew` to an
existing `n`-element calibration array via `Fin.snoc`. -/
def appendCalibrationPoint {n : ℕ} {α : Type*} (cal : Fin n → α) (xNew : α) : Fin (n + 1) → α :=
  Fin.snoc cal xNew

theorem appendCalibrationPoint_def {n : ℕ} {α : Type*} (cal : Fin n → α) (xNew : α) :
    appendCalibrationPoint cal xNew = Fin.snoc cal xNew := rfl

@[simp, grind =]
theorem appendCalibrationPoint_castSucc {n : ℕ} {α : Type*} (cal : Fin n → α) (xNew : α)
    (i : Fin n) : appendCalibrationPoint cal xNew i.castSucc = cal i := by
  simp [appendCalibrationPoint_def]

@[simp, grind =]
theorem appendCalibrationPoint_last {n : ℕ} {α : Type*} (cal : Fin n → α) (xNew : α) :
    appendCalibrationPoint cal xNew (Fin.last n) = xNew := by
  simp [appendCalibrationPoint_def]

/-- Appending an online observation strictly increases the unnormalized weight sum for $\rho > 0$.
-/
theorem sum_rhoWeight_appendCalibrationPoint_gt {n nx nu : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (xNew : StateVec nx) (uNew : ControlVec nu) (z : StateVec nx) (v : ControlVec nu) :
    ∑ j : Fin n, rhoWeight ρ z v (xCal j) (uCal j) <
      ∑ j : Fin (n + 1), rhoWeight ρ z v
        (appendCalibrationPoint xCal xNew j) (appendCalibrationPoint uCal uNew j) := by
  rw [Fin.sum_univ_castSucc]
  simp only [appendCalibrationPoint_castSucc, appendCalibrationPoint_last]
  linarith [rhoWeight_pos hρ z v xNew uNew]

/-- Appending an online observation strictly decreases `calibTestWeight` at $+\infty$ for
$\rho > 0$. -/
theorem calibTestWeight_appendCalibrationPoint_lt {n nx nu : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (xNew : StateVec nx) (uNew : ControlVec nu) (z : StateVec nx) (v : ControlVec nu) :
    calibTestWeight ρ (appendCalibrationPoint xCal xNew) (appendCalibrationPoint uCal uNew) z v <
      calibTestWeight ρ xCal uCal z v := by
  rw [calibTestWeight_eq_div, calibTestWeight_eq_div]
  have hpos : 0 < 1 + ∑ j : Fin n, rhoWeight ρ z v (xCal j) (uCal j) := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      rhoWeight_nonneg hρ.le z v (xCal j) (uCal j)]
  have hlt := sum_rhoWeight_appendCalibrationPoint_gt hρ xCal uCal xNew uNew z v
  exact div_lt_div_of_pos_left one_pos hpos (by linarith)

/-- Appending an online observation strictly increases the total finite calibration mass
$\sum_i \tilde w_i^k$, widening the range of target confidence levels $1 - \alpha$ with finite
calibrated quantile $q_{1-\alpha}(z, v) < \top$. -/
theorem sum_calibNormWeight_appendCalibrationPoint_gt {n nx nu : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (xNew : StateVec nx) (uNew : ControlVec nu) (z : StateVec nx) (v : ControlVec nu) :
    ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i <
      ∑ i : Fin (n + 1), calibNormWeight ρ
        (appendCalibrationPoint xCal xNew) (appendCalibrationPoint uCal uNew) z v i := by
  have h1 := sum_calibNormWeight_add_test_eq_one xCal uCal z v hρ.le
  have h2 := sum_calibNormWeight_add_test_eq_one
    (appendCalibrationPoint xCal xNew) (appendCalibrationPoint uCal uNew) z v hρ.le
  have hlt := calibTestWeight_appendCalibrationPoint_lt hρ xCal uCal xNew uNew z v
  linarith

/-- Extended-real $(1 - \alpha)$-quantile $q_{1-\alpha}(z, v) \in \overline{\mathbb{R}}$ computed
from a calibration residual dataset $\mathcal{V} = \{(x_i, u_i, e_i)\}_{i=0}^{n-1}$ with
residuals $e_i = f(x_i, u_i) - \hat f(x_i, u_i)$, matching Algorithm 1's residual-set
representation. -/
def calibThresholdFromErrors {n nx nu : ℕ} (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (eCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) : EReal :=
  Statistics.weightedConformalQuantile
    (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
    (fun i ↦ ProbabilityTheory.mahalanobisDist S 0 (eCal i)) (1 - α)

theorem calibThresholdFromErrors_def {n nx nu : ℕ} (ρ α : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (eCal : Fin n → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) :
    calibThresholdFromErrors ρ α S xCal uCal eCal z v =
      Statistics.weightedConformalQuantile
        (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
        (fun i ↦ ProbabilityTheory.mahalanobisDist S 0 (eCal i)) (1 - α) := rfl

/-- Computing the calibrated quantile threshold from the dynamics residuals
$e_i = f(x_i, u_i) - \hat f(x_i, u_i)$ coincides identically with `calibThreshold` evaluated on
the next-state dataset $y_i = f(x_i, u_i)$. -/
theorem calibThresholdFromErrors_dynamicsError {n nx nu : ℕ} (ρ α : ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (z : StateVec nx) (v : ControlVec nu) :
    calibThresholdFromErrors ρ α S xCal uCal (fun i ↦ dynamicsError f fHat (xCal i) (uCal i)) z v =
      calibThreshold ρ α S fHat xCal uCal (fun i ↦ f (xCal i) (uCal i)) z v := by
  simp only [calibThresholdFromErrors_def, calibThreshold_def, ← ellipsoidalScore_dynamicsError]

/-- Online residual-set update $\mathcal{V} \gets \mathcal{V} \cup \{(x_t, u_t, x_{t+1} -
\hat f(x_t, u_t))\}$ via `appendCalibrationPoint` preserves exact agreement between
`calibThresholdFromErrors` and `calibThreshold` on the augmented dataset. -/
theorem calibThresholdFromErrors_appendCalibrationPoint {n nx nu : ℕ} (ρ α : ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (xNew : StateVec nx) (uNew : ControlVec nu) (z : StateVec nx) (v : ControlVec nu) :
    calibThresholdFromErrors ρ α S
        (appendCalibrationPoint xCal xNew) (appendCalibrationPoint uCal uNew)
        (appendCalibrationPoint (fun i ↦ dynamicsError f fHat (xCal i) (uCal i))
          (dynamicsError f fHat xNew uNew)) z v =
      calibThreshold ρ α S fHat
        (appendCalibrationPoint xCal xNew) (appendCalibrationPoint uCal uNew)
        (appendCalibrationPoint (fun i ↦ f (xCal i) (uCal i)) (f xNew uNew)) z v := by
  have herr :
      appendCalibrationPoint (fun i ↦ dynamicsError f fHat (xCal i) (uCal i))
        (dynamicsError f fHat xNew uNew) =
      fun j ↦ dynamicsError f fHat
        (appendCalibrationPoint xCal xNew j) (appendCalibrationPoint uCal uNew j) := by
    funext j
    refine Fin.lastCases ?_ ?_ j <;> simp
  have hy :
      (fun j ↦ f (appendCalibrationPoint xCal xNew j) (appendCalibrationPoint uCal uNew j)) =
      appendCalibrationPoint (fun i ↦ f (xCal i) (uCal i)) (f xNew uNew) := by
    funext j
    refine Fin.lastCases ?_ ?_ j <;> simp
  rw [herr, calibThresholdFromErrors_dynamicsError, hy]

/-- The lower-triangular Cholesky factor of the identity matrix $I_{n_x}$ is $I_{n_x}$. -/
@[simp]
theorem choleskyFactorOfPosDef_one {nx : ℕ} :
    choleskyFactorOfPosDef (Matrix.PosDef.one : (1 : Matrix (Fin nx) (Fin nx) ℝ).PosDef) = 1 := by
  let L₁ : TauCeti.PosDiagLowerTriangular nx :=
    ⟨1, fun _ _ hij ↦ Matrix.one_apply_ne (ne_of_lt hij), fun _ ↦ by simp⟩
  have hrec : TauCeti.choleskyReconstruction L₁ =
      ⟨⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.PosDef.one.isHermitian⟩,
        Matrix.PosDef.one⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    rw [TauCeti.choleskyReconstruction_coe]
    simp [L₁]
  have hchol : TauCeti.cholesky
      ⟨⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.PosDef.one.isHermitian⟩,
        Matrix.PosDef.one⟩ = L₁ := by
    rw [← hrec]
    exact TauCeti.cholesky_choleskyReconstruction L₁
  simpa [choleskyFactorOfPosDef_def, L₁] using congrArg Subtype.val hchol

/-- For $S = I_{n_x}$, the disturbance scaling matrix $V = q L$ simplifies to $q I_{n_x}$. -/
@[simp]
theorem errorScaleMatrix_one {nx : ℕ} (q : ℝ) :
    errorScaleMatrix (Matrix.PosDef.one : (1 : Matrix (Fin nx) (Fin nx) ℝ).PosDef) q =
      q • (1 : Matrix (Fin nx) (Fin nx) ℝ) := by
  rw [errorScaleMatrix_def, choleskyFactorOfPosDef_one]

private theorem measurable_calibThreshold {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    {yCal : Fin n → Ω → StateVec nx} (z : StateVec nx) (v : ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i)) :
    Measurable (fun ω ↦ calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v) := by
  refine measurable_of_Iic fun a ↦ ?_
  induction a using EReal.rec with
  | bot =>
    have hemp : (fun ω ↦ calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v) ⁻¹'
        Set.Iic ⊥ = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
      exact Statistics.weightedConformalQuantile_ne_bot
        (calibNormWeight_nonneg xCal uCal z v hρ) _ _ (sub_pos.mpr hα1)
    rw [hemp]
    exact MeasurableSet.empty
  | top =>
    have huniv : (fun ω ↦ calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v) ⁻¹'
        Set.Iic ⊤ = Set.univ := by
      ext ω
      simp
    rw [huniv]
    exact MeasurableSet.univ
  | coe x =>
    have hw : ∀ i, 0 ≤ calibNormWeight ρ xCal uCal z v i :=
      calibNormWeight_nonneg xCal uCal z v hρ
    have hwTest : 0 ≤ calibTestWeight ρ xCal uCal z v :=
      calibTestWeight_nonneg xCal uCal z v hρ
    have hlevel : 1 - α ≤ (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i) +
        calibTestWeight ρ xCal uCal z v := by
      rw [sum_calibNormWeight_add_test_eq_one xCal uCal z v hρ]
      linarith
    have heq : (fun ω ↦ calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v) ⁻¹'
        Set.Iic (x : EReal) =
        {ω | 1 - α ≤ ∑ i : Fin n,
          if ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω) ≤ x then
            calibNormWeight ρ xCal uCal z v i
          else 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, calibThreshold_def]
      rw [Statistics.weightedConformalQuantile_le_iff hw hwTest hlevel,
        Statistics.weightedConformalCdf_coe hw, Finset.sum_filter]
    rw [heq]
    refine measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ ↦ ?_)
    exact Measurable.ite
      (measurableSet_le (measurable_ellipsoidalScore_comp S fHat (xCal i) (uCal i) (hyCal i))
        measurable_const)
      measurable_const measurable_const

/-- Borel measurability of the real-valued calibrated quantile threshold `calibThresholdReal` with
respect to measurable calibration next-state observations `yCal`. -/
theorem measurable_calibThresholdReal {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    {yCal : Fin n → Ω → StateVec nx} (z : StateVec nx) (v : ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i)) :
    Measurable (fun ω ↦ calibThresholdReal ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v) :=
  (measurable_calibThreshold hρ hα0 hα1 S fHat xCal uCal z v hyCal).ereal_toReal

end Papers.arxiv_2602_12047
