module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanghyun Lee, Zhengqi Liu, Jonathan Valyou, and Ludmil Zikatanov,
"A Conjugate Gradient Formulation of the EnKF Algorithm", arXiv:2606.19224 (2026),
https://arxiv.org/abs/2606.19224. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

/-!
# Definitions for A Conjugate Gradient Formulation of the EnKF Algorithm (`arXiv:2606.19224`)

Core mathematical definitions for Sanghyun Lee, Zhengqi Liu, Jonathan Valyou, and Ludmil Zikatanov,
*A Conjugate Gradient Formulation of the EnKF Algorithm* (`arXiv:2606.19224`), covering:

1. **Classical Kalman Filter (`sec:KF`)**: forecast mean and covariance (`EnKF.kfForecastMean`,
   `EnKF.kfForecastCov`), innovation covariance (`EnKF.kfInnovationCov`), Kalman gain
   (`EnKF.kfGain`), and analysis mean and covariance updates (`EnKF.kfAnalysisMean`,
   `EnKF.kfAnalysisCov`).
2. **Ensemble Primitives and Exact EnKF (`sec:EnKF`, `sec:matrix_reform_alg`)**: constant-ones
   vector (`EnKF.onesVec`), constant-column matrix (`EnKF.constCols`), averaging projection
   (`EnKF.avgProj`), scaled observation covariance (`EnKF.scaledObsCov`), ensemble mean
   (`EnKF.ensembleMean`), centered anomaly matrix (`EnKF.obsAnomaly`), sample covariance
   (`EnKF.ensembleSampleCov`), cross- and auto-covariance matrices (`EnKF.crossCov`,
   `EnKF.autoCov`), and deterministic EnKF gain and analysis update (`EnKF.enkfGain`,
   `EnKF.enkfAnalysis`).
3. **Serial EnKF (`sec:sEnKF`, Appendix A)**: componentwise cross- and auto-covariance
   (`EnKF.serialCrossCovCol`, `EnKF.serialAutoCovDiag`), serial gain columns (`EnKF.senkfGainCol`),
   serial analysis update (`EnKF.senkfAnalysis`), diagonal matrix extraction (`EnKF.diagPart`), and
   the equivalent matrix formulation (`EnKF.senkfMatrixAnalysis`).
4. **CGD-EnKF (`sec:inverseComp`, `sec:reformulatedAlgorithm`, `sec:errorAnalysis`)**: block
   conjugate-gradient Kalman gain (`EnKF.cgdEnkfGain`), CGD-EnKF analysis update
   (`EnKF.cgdEnkfAnalysis`), and gain error matrix (`EnKF.cgdEnkfError`).
5. **Exact and Reduced Matrix Formulations (`sec:matrix_reform_alg`)**: exact matrix-form EnKF
   (`EnKF.enkfExact`), Cholesky-whitened anomaly (`EnKF.reducedAnomaly`), reduced-space EnKF
   update (`EnKF.enkfReducedWithFactor`), and reduced CGD operator (`EnKF.cgdReducedOp`).
6. **Concrete Benchmark Models (`sec:experiments`)**: rank-one perturbed observation covariance
   (`EnKF.rankOnePerturbedCov`), tridiagonal Toeplitz covariance (`EnKF.tridiagToeplitz`),
   Lorenz--96 vector field (`EnKF.lorenz96RHS`), and Darcy permeability field
   (`EnKF.darcyPermeability`).

## Main declarations

- `EnKF.kfForecastMean`, `EnKF.kfForecastCov`, `EnKF.kfInnovationCov`, `EnKF.kfGain`,
  `EnKF.kfAnalysisMean`, `EnKF.kfAnalysisCov`.
- `EnKF.onesVec`, `EnKF.constCols`, `EnKF.avgProj`, `EnKF.scaledObsCov`, `EnKF.ensembleMean`,
  `EnKF.obsAnomaly`, `EnKF.ensembleSampleCov`, `EnKF.crossCov`, `EnKF.autoCov`, `EnKF.enkfGain`,
  `EnKF.enkfAnalysis`.
- `EnKF.serialCrossCovCol`, `EnKF.serialAutoCovDiag`, `EnKF.senkfGainCol`, `EnKF.senkfAnalysis`,
  `EnKF.diagPart`, `EnKF.senkfMatrixAnalysis`.
- `EnKF.cgdEnkfGain`, `EnKF.cgdEnkfAnalysis`, `EnKF.cgdEnkfError`.
- `EnKF.enkfExact`, `EnKF.reducedAnomaly`, `EnKF.enkfReducedWithFactor`, `EnKF.cgdReducedOp`.
- `EnKF.rankOnePerturbedCov`, `EnKF.tridiagToeplitz`, `EnKF.lorenz96RHS`,
  `EnKF.darcyPermeability`.

## Source correspondence

- `Paper.tex`:
  - Section 2.2 (`\label{sec:KF}`, Eqs. `\label{alg:KF_forecast_1}`--`\label{alg:KF_analysis_2}`):
    `EnKF.kfForecastMean`, `EnKF.kfForecastCov`, `EnKF.kfInnovationCov`, `EnKF.kfGain`,
    `EnKF.kfAnalysisMean`, `EnKF.kfAnalysisCov`.
  - Section 2.3 (`\label{sec:EnKF}`, Eqs. `\label{eq:Zhat_def}`--`\label{eq:Psi_zz}`) and
    Section 5 (`\label{sec:matrix_reform_alg}`, Eq. `\label{Q-1}`):
    `EnKF.onesVec`, `EnKF.constCols`, `EnKF.avgProj`, `EnKF.scaledObsCov`, `EnKF.ensembleMean`,
    `EnKF.obsAnomaly`, `EnKF.ensembleSampleCov`, `EnKF.crossCov`, `EnKF.autoCov`, `EnKF.enkfGain`,
    `EnKF.enkfAnalysis`.
  - Section 2.4 (`\label{sec:sEnKF}`, Eq. `\label{Obs_Cov_sEnKF}`, Figure `\label{fig:comparison}`)
    and Appendix A (`\label{sec:app}`, Algorithm `\label{enkf-serial-0}`):
    `EnKF.serialCrossCovCol`, `EnKF.serialAutoCovDiag`, `EnKF.senkfGainCol`, `EnKF.senkfAnalysis`,
    `EnKF.diagPart`, `EnKF.senkfMatrixAnalysis`.
  - Section 3.1 (`\label{sec:inverseComp}`, Eqs. `\label{eq:K_KF_T}`--`\label{eq:K_KF_T_rewrite}`,
    Figure `\label{fig:comparison_CG}`) and Section 4 (`\label{sec:errorAnalysis}`,
    Eq. `\label{eq:e_r_def}`):
    `EnKF.cgdEnkfGain`, `EnKF.cgdEnkfAnalysis`, `EnKF.cgdEnkfError`.
  - Section 5 (`\label{sec:matrix_reform_alg}`, Algorithms `\label{enkf-0}` and
    `\label{enkf-reduced}`, Eqs. `\label{LL-0}`--`\label{LL-2}`, Lemma `\label{l-1}`):
    `EnKF.enkfExact`, `EnKF.reducedAnomaly`, `EnKF.enkfReducedWithFactor`, `EnKF.cgdReducedOp`.
  - Section 6 (`\label{sec:experiments}`, Sections `\label{sec:ex1}`, `\label{sec:ex2}`,
    `\label{sec:ex3}`, Eqs. `\label{eq:l96}`, `\label{eq:Darcy}`):
    `EnKF.rankOnePerturbedCov`, `EnKF.tridiagToeplitz`, `EnKF.lorenz96RHS`,
    `EnKF.darcyPermeability`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2606_19224.EnKF

/-! ### Section 2.2 — Classical Kalman Filter -/

section ClassicalKalmanFilter

variable {ιm ιp : Type*}

/-- Classical Kalman filter forecast mean $\mathbf{x}_k^f = F_{k-1} \mathbf{x}_{k-1}^a$. -/
def kfForecastMean [Fintype ιm] (F : Matrix ιm ιm ℝ) (x_a : ιm → ℝ) : ιm → ℝ :=
  F *ᵥ x_a

/-- Definitional expansion of `EnKF.kfForecastMean`. -/
theorem kfForecastMean_def [Fintype ιm] (F : Matrix ιm ιm ℝ) (x_a : ιm → ℝ) :
    kfForecastMean F x_a = F *ᵥ x_a := by rfl

/-- Componentwise entry formula for `EnKF.kfForecastMean`. -/
@[simp, grind =] theorem kfForecastMean_apply [Fintype ιm] (F : Matrix ιm ιm ℝ) (x_a : ιm → ℝ)
    (i : ιm) : kfForecastMean F x_a i = (F *ᵥ x_a) i := by rfl

/-- Classical Kalman filter forecast covariance
$P_k^f = F_{k-1} P_{k-1}^a F_{k-1}^\top + Q_{k-1}$. -/
def kfForecastCov [Fintype ιm] (F P_a Q : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ :=
  F * P_a * Fᵀ + Q

/-- Definitional expansion of `EnKF.kfForecastCov`. -/
theorem kfForecastCov_def [Fintype ιm] (F P_a Q : Matrix ιm ιm ℝ) :
    kfForecastCov F P_a Q = F * P_a * Fᵀ + Q := by rfl

/-- Entrywise formula for `EnKF.kfForecastCov`. -/
@[simp, grind =] theorem kfForecastCov_apply [Fintype ιm] (F P_a Q : Matrix ιm ιm ℝ)
    (i j : ιm) : kfForecastCov F P_a Q i j = (F * P_a * Fᵀ + Q) i j := by rfl

/-- Classical Kalman filter innovation covariance $S_k = H_k P_k^f H_k^\top + R_k$. -/
def kfInnovationCov [Fintype ιm] (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ)
    (R : Matrix ιp ιp ℝ) : Matrix ιp ιp ℝ :=
  H * P_f * Hᵀ + R

/-- Definitional expansion of `EnKF.kfInnovationCov`. -/
theorem kfInnovationCov_def [Fintype ιm] (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ)
    (R : Matrix ιp ιp ℝ) : kfInnovationCov H P_f R = H * P_f * Hᵀ + R := by rfl

/-- Entrywise formula for `EnKF.kfInnovationCov`. -/
@[simp, grind =] theorem kfInnovationCov_apply [Fintype ιm] (H : Matrix ιp ιm ℝ)
    (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (i j : ιp) :
    kfInnovationCov H P_f R i j = (H * P_f * Hᵀ + R) i j := by rfl

/-- Classical Kalman gain $K_k = P_k^f H_k^\top S_k^{-1}$. -/
noncomputable def kfGain [Fintype ιm] [Fintype ιp] [DecidableEq ιp] (H : Matrix ιp ιm ℝ)
    (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) : Matrix ιm ιp ℝ :=
  P_f * Hᵀ * (kfInnovationCov H P_f R)⁻¹

/-- Definitional expansion of `EnKF.kfGain`. -/
theorem kfGain_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] (H : Matrix ιp ιm ℝ)
    (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) :
    kfGain H P_f R = P_f * Hᵀ * (kfInnovationCov H P_f R)⁻¹ := by rfl

/-- Entrywise formula for `EnKF.kfGain`. -/
@[simp, grind =] theorem kfGain_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (i : ιm) (j : ιp) :
    kfGain H P_f R i j = (P_f * Hᵀ * (kfInnovationCov H P_f R)⁻¹) i j := by rfl

/-- Classical Kalman filter analysis mean
$\mathbf{x}_k^a = \mathbf{x}_k^f + K_k (\mathbf{y}_k - H_k \mathbf{x}_k^f)$. -/
noncomputable def kfAnalysisMean [Fintype ιm] [Fintype ιp] [DecidableEq ιp] (H : Matrix ιp ιm ℝ)
    (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (x_f : ιm → ℝ) (y : ιp → ℝ) : ιm → ℝ :=
  x_f + kfGain H P_f R *ᵥ (y - H *ᵥ x_f)

/-- Definitional expansion of `EnKF.kfAnalysisMean`. -/
theorem kfAnalysisMean_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] (H : Matrix ιp ιm ℝ)
    (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (x_f : ιm → ℝ) (y : ιp → ℝ) :
    kfAnalysisMean H P_f R x_f y = x_f + kfGain H P_f R *ᵥ (y - H *ᵥ x_f) := by rfl

/-- Componentwise entry formula for `EnKF.kfAnalysisMean`. -/
@[simp, grind =] theorem kfAnalysisMean_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (x_f : ιm → ℝ) (y : ιp → ℝ)
    (i : ιm) :
    kfAnalysisMean H P_f R x_f y i = x_f i + (kfGain H P_f R *ᵥ (y - H *ᵥ x_f)) i := by rfl

/-- Classical Kalman filter analysis covariance $P_k^a = (I - K_k H_k) P_k^f$. -/
noncomputable def kfAnalysisCov [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) : Matrix ιm ιm ℝ :=
  (1 - kfGain H P_f R * H) * P_f

/-- Definitional expansion of `EnKF.kfAnalysisCov`. -/
theorem kfAnalysisCov_def [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) :
    kfAnalysisCov H P_f R = (1 - kfGain H P_f R * H) * P_f := by rfl

/-- Entrywise formula for `EnKF.kfAnalysisCov`. -/
@[simp, grind =] theorem kfAnalysisCov_apply [Fintype ιm] [DecidableEq ιm] [Fintype ιp]
    [DecidableEq ιp] (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ)
    (i j : ιm) :
    kfAnalysisCov H P_f R i j = (((1 : Matrix ιm ιm ℝ) - kfGain H P_f R * H) * P_f) i j := by rfl

end ClassicalKalmanFilter

/-! ### Section 2.3 & Section 5 — Ensemble Primitives and Exact EnKF -/

section EnsemblePrimitives

variable {ιm ιp ιN : Type*}

/-- All-ones vector $\mathbbm{1}_\iota = (1, \dots, 1)^\top \in \mathbb{R}^\iota$. -/
def onesVec (ι : Type*) : ι → ℝ :=
  fun _ ↦ 1

/-- Definitional expansion of `EnKF.onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

/-- Componentwise entry formula for `EnKF.onesVec`. -/
@[simp, grind =] theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := by rfl

/-- Rank-one constant-columns matrix $\mathbf{y} \mathbbm{1}_N^\top \in \mathbb{R}^{p \times N}$. -/
def constCols (ιN : Type*) {ιp : Type*} (y : ιp → ℝ) : Matrix ιp ιN ℝ :=
  Matrix.of fun i _ ↦ y i

/-- Definitional expansion of `EnKF.constCols`. -/
theorem constCols_def (ιN : Type*) {ιp : Type*} (y : ιp → ℝ) :
    constCols ιN y = Matrix.of fun i _ ↦ y i := by rfl

/-- Entrywise formula for `EnKF.constCols`. -/
@[simp, grind =] theorem constCols_apply (ιN : Type*) {ιp : Type*} (y : ιp → ℝ) (i : ιp)
    (j : ιN) : constCols ιN y i j = y i := by rfl

/-- Ensemble averaging projection $Q_{\mathbbm{1}} = \frac{1}{N} \mathbbm{1}_N \mathbbm{1}_N^\top$,
with uniform entry $(\mathrm{card}(\iota_N))^{-1}$ (totalized to $0$ when $\iota_N$ is empty). -/
noncomputable def avgProj (ιN : Type*) [Fintype ιN] : Matrix ιN ιN ℝ :=
  Matrix.of fun _ _ ↦ (Fintype.card ιN : ℝ)⁻¹

/-- Definitional expansion of `EnKF.avgProj`. -/
theorem avgProj_def (ιN : Type*) [Fintype ιN] :
    avgProj ιN = Matrix.of fun _ _ ↦ (Fintype.card ιN : ℝ)⁻¹ := by rfl

/-- Entrywise formula for `EnKF.avgProj`. -/
@[simp, grind =] theorem avgProj_apply (ιN : Type*) [Fintype ιN] (i j : ιN) :
    avgProj ιN i j = (Fintype.card ιN : ℝ)⁻¹ := by rfl

/-- Sample-size-scaled observation covariance $R_N = (N - 1) R \in \mathbb{R}^{p \times p}$. -/
def scaledObsCov (ιN : Type*) [Fintype ιN] {ιp : Type*} (R : Matrix ιp ιp ℝ) :
    Matrix ιp ιp ℝ :=
  ((Fintype.card ιN : ℝ) - 1) • R

/-- Definitional expansion of `EnKF.scaledObsCov`. -/
theorem scaledObsCov_def (ιN : Type*) [Fintype ιN] {ιp : Type*} (R : Matrix ιp ιp ℝ) :
    scaledObsCov ιN R = ((Fintype.card ιN : ℝ) - 1) • R := by rfl

/-- Entrywise formula for `EnKF.scaledObsCov`. -/
@[simp, grind =] theorem scaledObsCov_apply (ιN : Type*) [Fintype ιN] {ιp : Type*}
    (R : Matrix ιp ιp ℝ) (i j : ιp) :
    scaledObsCov ιN R i j = ((Fintype.card ιN : ℝ) - 1) * R i j := by rfl

/-- Ensemble column mean $\bar{\mathbf{x}} = \frac{1}{N} \sum_{j=1}^N \mathbf{x}_j$
(totalized to $0$ when $\iota_N$ is empty). -/
noncomputable def ensembleMean [Fintype ιN] (X : Matrix ιm ιN ℝ) : ιm → ℝ :=
  fun r ↦ (Fintype.card ιN : ℝ)⁻¹ * ∑ j : ιN, X r j

/-- Definitional expansion of `EnKF.ensembleMean`. -/
theorem ensembleMean_def [Fintype ιN] (X : Matrix ιm ιN ℝ) :
    ensembleMean X = fun r ↦ (Fintype.card ιN : ℝ)⁻¹ * ∑ j : ιN, X r j := by rfl

/-- Componentwise entry formula for `EnKF.ensembleMean`. -/
@[simp, grind =] theorem ensembleMean_apply [Fintype ιN] (X : Matrix ιm ιN ℝ) (r : ιm) :
    ensembleMean X r = (Fintype.card ιN : ℝ)⁻¹ * ∑ j : ιN, X r j := by rfl

/-- Centered ensemble anomaly matrix $\widehat{Z} = Z - \bar{\mathbf{z}} \mathbbm{1}_N^\top$. -/
noncomputable def obsAnomaly [Fintype ιN] (Z : Matrix ιp ιN ℝ) : Matrix ιp ιN ℝ :=
  Z - constCols ιN (ensembleMean Z)

/-- Definitional expansion of `EnKF.obsAnomaly`. -/
theorem obsAnomaly_def [Fintype ιN] (Z : Matrix ιp ιN ℝ) :
    obsAnomaly Z = Z - constCols ιN (ensembleMean Z) := by rfl

/-- Entrywise formula for `EnKF.obsAnomaly`. -/
@[simp, grind =] theorem obsAnomaly_apply [Fintype ιN] (Z : Matrix ιp ιN ℝ) (i : ιp) (j : ιN) :
    obsAnomaly Z i j = Z i j - ensembleMean Z i := by rfl

/-- Bessel-corrected sample covariance matrix
$P^f = \frac{1}{N - 1} \widehat{X} \widehat{X}^\top$ (totalized to $0$ when $|N| = 1$). -/
noncomputable def ensembleSampleCov [Fintype ιN] (X : Matrix ιm ιN ℝ) : Matrix ιm ιm ℝ :=
  ((Fintype.card ιN : ℝ) - 1)⁻¹ • (obsAnomaly X * (obsAnomaly X)ᵀ)

/-- Definitional expansion of `EnKF.ensembleSampleCov`. -/
theorem ensembleSampleCov_def [Fintype ιN] (X : Matrix ιm ιN ℝ) :
    ensembleSampleCov X = ((Fintype.card ιN : ℝ) - 1)⁻¹ • (obsAnomaly X * (obsAnomaly X)ᵀ) := by rfl

/-- Entrywise formula for `EnKF.ensembleSampleCov`. -/
@[simp, grind =] theorem ensembleSampleCov_apply [Fintype ιN] (X : Matrix ιm ιN ℝ) (i j : ιm) :
    ensembleSampleCov X i j = ((Fintype.card ιN : ℝ) - 1)⁻¹ *
      ∑ k : ιN, (X i k - ensembleMean X i) * (X j k - ensembleMean X j) := by
  simp [ensembleSampleCov_def, Matrix.mul_apply]

/-- Ensemble cross-covariance matrix
$\Psi_x = \frac{1}{N - 1} \sum_{i=1}^N (\mathbf{x}_i^f - \bar{\mathbf{x}}^f)
(\mathbf{z}_i - \bar{\mathbf{z}})^\top$. -/
noncomputable def crossCov [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ) :
    Matrix ιm ιp ℝ :=
  ((Fintype.card ιN : ℝ) - 1)⁻¹ •
    (∑ i : ιN, Matrix.vecMulVec (fun r ↦ X_f r i - ensembleMean X_f r)
      (fun c ↦ Z c i - ensembleMean Z c))

/-- Definitional expansion of `EnKF.crossCov`. -/
theorem crossCov_def [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ) :
    crossCov X_f Z = ((Fintype.card ιN : ℝ) - 1)⁻¹ •
      (∑ i : ιN, Matrix.vecMulVec (fun r ↦ X_f r i - ensembleMean X_f r)
        (fun c ↦ Z c i - ensembleMean Z c)) := by rfl

/-- Entrywise formula for `EnKF.crossCov`. -/
@[simp, grind =] theorem crossCov_apply [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ)
    (r : ιm) (c : ιp) :
    crossCov X_f Z r c = ((Fintype.card ιN : ℝ) - 1)⁻¹ *
      ∑ i : ιN, (X_f r i - ensembleMean X_f r) * (Z c i - ensembleMean Z c) := by
  simp [crossCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Ensemble observation auto-covariance matrix
$\Psi_z = \frac{1}{N - 1} \sum_{i=1}^N (\mathbf{z}_i - \bar{\mathbf{z}})
(\mathbf{z}_i - \bar{\mathbf{z}})^\top + R$. -/
noncomputable def autoCov [Fintype ιN] (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ) :
    Matrix ιp ιp ℝ :=
  ((Fintype.card ιN : ℝ) - 1)⁻¹ •
    (∑ i : ιN, Matrix.vecMulVec (fun c ↦ Z c i - ensembleMean Z c)
      (fun c ↦ Z c i - ensembleMean Z c)) + R

/-- Definitional expansion of `EnKF.autoCov`. -/
theorem autoCov_def [Fintype ιN] (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ) :
    autoCov Z R = ((Fintype.card ιN : ℝ) - 1)⁻¹ •
      (∑ i : ιN, Matrix.vecMulVec (fun c ↦ Z c i - ensembleMean Z c)
        (fun c ↦ Z c i - ensembleMean Z c)) + R := by rfl

/-- Entrywise formula for `EnKF.autoCov`. -/
@[simp, grind =] theorem autoCov_apply [Fintype ιN] (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ)
    (r c : ιp) :
    autoCov Z R r c = ((Fintype.card ιN : ℝ) - 1)⁻¹ *
      ∑ i : ιN, (Z r i - ensembleMean Z r) * (Z c i - ensembleMean Z c) + R r c := by
  simp [autoCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Deterministic EnKF Kalman gain $K = \Psi_x \Psi_z^{-1}$ with $Z = H X^f$. -/
noncomputable def enkfGain [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) : Matrix ιm ιp ℝ :=
  crossCov X_f (H * X_f) * (autoCov (H * X_f) R)⁻¹

/-- Definitional expansion of `EnKF.enkfGain`. -/
theorem enkfGain_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) :
    enkfGain X_f H R = crossCov X_f (H * X_f) * (autoCov (H * X_f) R)⁻¹ := by rfl

/-- Entrywise formula for `EnKF.enkfGain`. -/
@[simp, grind =] theorem enkfGain_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (i : ιm) (j : ιp) :
    enkfGain X_f H R i j = (crossCov X_f (H * X_f) * (autoCov (H * X_f) R)⁻¹) i j := by rfl

/-- Deterministic EnKF analysis ensemble update
$X^a = X^f + K (\mathbf{y} \mathbbm{1}_N^\top - H X^f)$. -/
noncomputable def enkfAnalysis [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    Matrix ιm ιN ℝ :=
  X_f + enkfGain X_f H R * (constCols ιN y - H * X_f)

/-- Definitional expansion of `EnKF.enkfAnalysis`. -/
theorem enkfAnalysis_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    enkfAnalysis X_f H R y = X_f + enkfGain X_f H R * (constCols ιN y - H * X_f) := by rfl

/-- Entrywise formula for `EnKF.enkfAnalysis`. -/
@[simp, grind =] theorem enkfAnalysis_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (i : ιm) (k : ιN) :
    enkfAnalysis X_f H R y i k =
      X_f i k + (enkfGain X_f H R * (constCols ιN y - H * X_f)) i k := by rfl

end EnsemblePrimitives

/-! ### Section 2.4 & Appendix A — Serial EnKF -/

section SerialEnKF

variable {ιm ιp ιN : Type*}

/-- Serial EnKF $j$-th cross-covariance column
$\boldsymbol{\psi}_{j, x} = \frac{1}{N - 1} \sum_{i=1}^N (\mathbf{x}_i^f - \bar{\mathbf{x}}^f)
(z_{(j, i)} - \bar{z}_j)$. -/
noncomputable def serialCrossCovCol [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ)
    (j : ιp) : ιm → ℝ :=
  fun r ↦ ((Fintype.card ιN : ℝ) - 1)⁻¹ *
    ∑ i : ιN, (X_f r i - ensembleMean X_f r) * (Z j i - ensembleMean Z j)

/-- Definitional expansion of `EnKF.serialCrossCovCol`. -/
theorem serialCrossCovCol_def [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ)
    (j : ιp) :
    serialCrossCovCol X_f Z j = fun r ↦ ((Fintype.card ιN : ℝ) - 1)⁻¹ *
      ∑ i : ιN, (X_f r i - ensembleMean X_f r) * (Z j i - ensembleMean Z j) := by rfl

/-- Componentwise entry formula for `EnKF.serialCrossCovCol`. -/
@[simp, grind =] theorem serialCrossCovCol_apply [Fintype ιN] (X_f : Matrix ιm ιN ℝ)
    (Z : Matrix ιp ιN ℝ) (j : ιp) (r : ιm) :
    serialCrossCovCol X_f Z j r = ((Fintype.card ιN : ℝ) - 1)⁻¹ *
      ∑ i : ιN, (X_f r i - ensembleMean X_f r) * (Z j i - ensembleMean Z j) := by rfl

/-- Serial EnKF $j$-th diagonal innovation variance
$\psi_{j, z} = \frac{1}{N - 1} \sum_{i=1}^N (z_{(j, i)} - \bar{z}_j)^2 + R_{(j, j)}$. -/
noncomputable def serialAutoCovDiag [Fintype ιN] (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ)
    (j : ιp) : ℝ :=
  ((Fintype.card ιN : ℝ) - 1)⁻¹ * ∑ i : ιN, (Z j i - ensembleMean Z j) ^ 2 + R j j

/-- Definitional expansion of `EnKF.serialAutoCovDiag`. -/
theorem serialAutoCovDiag_def [Fintype ιN] (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ) :
    serialAutoCovDiag Z R = fun j ↦
      ((Fintype.card ιN : ℝ) - 1)⁻¹ * ∑ i : ιN, (Z j i - ensembleMean Z j) ^ 2 + R j j := by rfl

/-- Pointwise evaluation of `EnKF.serialAutoCovDiag`. -/
@[simp, grind =] theorem serialAutoCovDiag_apply [Fintype ιN] (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) (j : ιp) :
    serialAutoCovDiag Z R j =
      ((Fintype.card ιN : ℝ) - 1)⁻¹ * ∑ i : ιN, (Z j i - ensembleMean Z j) ^ 2 + R j j := by rfl

/-- Serial EnKF $j$-th Kalman gain column
$K \hat{\mathbf{e}}_j = \boldsymbol{\psi}_{j, x} / \psi_{j, z}$
(totalized to $0$ when $\psi_{j, z} = 0$). -/
noncomputable def senkfGainCol [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) (j : ιp) : ιm → ℝ :=
  fun r ↦ serialCrossCovCol X_f Z j r / serialAutoCovDiag Z R j

/-- Definitional expansion of `EnKF.senkfGainCol`. -/
theorem senkfGainCol_def [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) (j : ιp) :
    senkfGainCol X_f Z R j = fun r ↦ serialCrossCovCol X_f Z j r / serialAutoCovDiag Z R j := by rfl

/-- Componentwise entry formula for `EnKF.senkfGainCol`. -/
@[simp, grind =] theorem senkfGainCol_apply [Fintype ιN] (X_f : Matrix ιm ιN ℝ)
    (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ) (j : ιp) (r : ιm) :
    senkfGainCol X_f Z R j r = serialCrossCovCol X_f Z j r / serialAutoCovDiag Z R j := by rfl

/-- Serial EnKF analysis ensemble update
$X^a = X^f + \sum_{j=1}^p (K \hat{\mathbf{e}}_j) (\hat{\mathbf{e}}_j^\top Y -
\hat{\mathbf{e}}_j^\top Z)$ with $Z = H X^f$. -/
noncomputable def senkfAnalysis [Fintype ιm] [Fintype ιp] [Fintype ιN] (X_f : Matrix ιm ιN ℝ)
    (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) : Matrix ιm ιN ℝ :=
  X_f + ∑ j : ιp, Matrix.vecMulVec (senkfGainCol X_f (H * X_f) R j) (fun i ↦ y j - (H * X_f) j i)

/-- Definitional expansion of `EnKF.senkfAnalysis`. -/
theorem senkfAnalysis_def [Fintype ιm] [Fintype ιp] [Fintype ιN] (X_f : Matrix ιm ιN ℝ)
    (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    senkfAnalysis X_f H R y = X_f +
      ∑ j : ιp, Matrix.vecMulVec (senkfGainCol X_f (H * X_f) R j) (fun i ↦ y j - (H * X_f) j i) :=
  by rfl

/-- Entrywise formula for `EnKF.senkfAnalysis`. -/
@[simp, grind =] theorem senkfAnalysis_apply [Fintype ιm] [Fintype ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (r : ιm) (i : ιN) :
    senkfAnalysis X_f H R y r i =
      X_f r i + ∑ j : ιp, senkfGainCol X_f (H * X_f) R j r * (y j - (H * X_f) j i) := by
  simp [senkfAnalysis_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Diagonal part $\mathrm{diag}(M)$ of a square matrix $M$, zeroing off-diagonal entries. -/
def diagPart [DecidableEq ιp] (M : Matrix ιp ιp ℝ) : Matrix ιp ιp ℝ :=
  Matrix.diagonal fun j ↦ M j j

/-- Definitional expansion of `EnKF.diagPart`. -/
theorem diagPart_def [DecidableEq ιp] (M : Matrix ιp ιp ℝ) :
    diagPart M = Matrix.diagonal fun j ↦ M j j := by rfl

/-- Entrywise formula for `EnKF.diagPart`. -/
@[simp, grind =] theorem diagPart_apply [DecidableEq ιp] (M : Matrix ιp ιp ℝ) (i j : ιp) :
    diagPart M i j = if i = j then M i i else 0 := by
  simp [diagPart_def, Matrix.diagonal_apply]

/-- Equivalent matrix formulation of the serial EnKF analysis update:
$X^a = X^f + X^f \widehat{Z}^\top [\mathrm{diag}(\widehat{Z} \widehat{Z}^\top + R_N)]^{-1}
(Y - Z)$ with $Z = H X^f$. -/
noncomputable def senkfMatrixAnalysis [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    Matrix ιm ιN ℝ :=
  X_f + X_f * (obsAnomaly (H * X_f))ᵀ *
    (diagPart (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov ιN R))⁻¹ *
    (constCols ιN y - H * X_f)

/-- Definitional expansion of `EnKF.senkfMatrixAnalysis`. -/
theorem senkfMatrixAnalysis_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    senkfMatrixAnalysis X_f H R y = X_f + X_f * (obsAnomaly (H * X_f))ᵀ *
      (diagPart (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov ιN R))⁻¹ *
      (constCols ιN y - H * X_f) := by rfl

/-- Entrywise formula for `EnKF.senkfMatrixAnalysis`. -/
@[simp, grind =] theorem senkfMatrixAnalysis_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (i : ιm) (k : ιN) :
    senkfMatrixAnalysis X_f H R y i k = X_f i k + (X_f * (obsAnomaly (H * X_f))ᵀ *
      (diagPart (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov ιN R))⁻¹ *
      (constCols ιN y - H * X_f)) i k := by rfl

end SerialEnKF

/-! ### Section 3.1 & Section 4 — CGD-EnKF -/

section CGDEnKF

variable {ιm ιp ιN : Type*}

/-- CGD-EnKF Kalman gain approximation $K_r$ obtained by applying $r$ steps of Conjugate Gradient
(`Matrix.cgIterate`) to each column of $\Psi_z K^\top = \Psi_x^\top$ starting from $K_0^\top$ and
transposing back. -/
noncomputable def cgdEnkfGain [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (K₀ : Matrix ιm ιp ℝ)
    (r : ℕ) : Matrix ιm ιp ℝ :=
  Matrix.of fun i j ↦
    ((autoCov (H * X_f) R).cgIterate
      (WithLp.toLp 2 (crossCov X_f (H * X_f) i))
      (WithLp.toLp 2 (K₀ i)) r).ofLp j

/-- Definitional expansion of `EnKF.cgdEnkfGain`. -/
theorem cgdEnkfGain_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (K₀ : Matrix ιm ιp ℝ)
    (r : ℕ) :
    cgdEnkfGain X_f H R K₀ r = Matrix.of fun i j ↦
      ((autoCov (H * X_f) R).cgIterate
        (WithLp.toLp 2 (crossCov X_f (H * X_f) i))
        (WithLp.toLp 2 (K₀ i)) r).ofLp j := by rfl

/-- Entrywise formula for `EnKF.cgdEnkfGain`. -/
@[simp, grind =] theorem cgdEnkfGain_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (K₀ : Matrix ιm ιp ℝ) (r : ℕ) (i : ιm) (j : ιp) :
    cgdEnkfGain X_f H R K₀ r i j =
      ((autoCov (H * X_f) R).cgIterate
        (WithLp.toLp 2 (crossCov X_f (H * X_f) i))
        (WithLp.toLp 2 (K₀ i)) r).ofLp j := by rfl

/-- CGD-EnKF analysis ensemble update $X^a = X^f + K_r (Y - H X^f)$ using the $r$-step CGD
Kalman gain approximation $K_r$. -/
noncomputable def cgdEnkfAnalysis [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (K₀ : Matrix ιm ιp ℝ) (r : ℕ) : Matrix ιm ιN ℝ :=
  X_f + cgdEnkfGain X_f H R K₀ r * (constCols ιN y - H * X_f)

/-- Definitional expansion of `EnKF.cgdEnkfAnalysis`. -/
theorem cgdEnkfAnalysis_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (K₀ : Matrix ιm ιp ℝ) (r : ℕ) :
    cgdEnkfAnalysis X_f H R y K₀ r =
      X_f + cgdEnkfGain X_f H R K₀ r * (constCols ιN y - H * X_f) := by rfl

/-- Entrywise formula for `EnKF.cgdEnkfAnalysis`. -/
@[simp, grind =] theorem cgdEnkfAnalysis_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (K₀ : Matrix ιm ιp ℝ) (r : ℕ) (i : ιm) (k : ιN) :
    cgdEnkfAnalysis X_f H R y K₀ r i k =
      X_f i k + (cgdEnkfGain X_f H R K₀ r * (constCols ιN y - H * X_f)) i k := by rfl

/-- Matrix CGD error $\mathbf{e}_r = K^\top - (K^\top)_r$ at iteration $r$. -/
noncomputable def cgdEnkfError [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (K₀ : Matrix ιm ιp ℝ)
    (r : ℕ) : Matrix ιp ιm ℝ :=
  (enkfGain X_f H R)ᵀ - (cgdEnkfGain X_f H R K₀ r)ᵀ

/-- Definitional expansion of `EnKF.cgdEnkfError`. -/
theorem cgdEnkfError_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (K₀ : Matrix ιm ιp ℝ)
    (r : ℕ) :
    cgdEnkfError X_f H R K₀ r = (enkfGain X_f H R)ᵀ - (cgdEnkfGain X_f H R K₀ r)ᵀ := by rfl

/-- Entrywise formula for `EnKF.cgdEnkfError`. -/
@[simp, grind =] theorem cgdEnkfError_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (K₀ : Matrix ιm ιp ℝ) (r : ℕ) (j : ιp) (i : ιm) :
    cgdEnkfError X_f H R K₀ r j i = enkfGain X_f H R i j - cgdEnkfGain X_f H R K₀ r i j := by rfl

end CGDEnKF

/-! ### Section 5 — Exact and Reduced Matrix Formulations -/

section ReducedFormulations

variable {ιm ιp ιN : Type*}

/-- Matrix-formulated exact EnKF analysis update:
$X^a = X^f + X^f \widehat{Z}^\top (\widehat{Z} \widehat{Z}^\top + R_N)^{-1}
((\mathbf{y} - \bar{\mathbf{z}}) \mathbbm{1}_N^\top - \widehat{Z})$ with $Z = H X^f$. -/
noncomputable def enkfExact [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    Matrix ιm ιN ℝ :=
  X_f + X_f * (obsAnomaly (H * X_f))ᵀ *
    (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov ιN R)⁻¹ *
    (constCols ιN (y - ensembleMean (H * X_f)) - obsAnomaly (H * X_f))

/-- Definitional expansion of `EnKF.enkfExact`. -/
theorem enkfExact_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ) :
    enkfExact X_f H R y = X_f + X_f * (obsAnomaly (H * X_f))ᵀ *
      (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov ιN R)⁻¹ *
      (constCols ιN (y - ensembleMean (H * X_f)) - obsAnomaly (H * X_f)) := by rfl

/-- Entrywise formula for `EnKF.enkfExact`. -/
@[simp, grind =] theorem enkfExact_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (y : ιp → ℝ)
    (i : ιm) (k : ιN) :
    enkfExact X_f H R y i k = X_f i k + (X_f * (obsAnomaly (H * X_f))ᵀ *
      (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov ιN R)⁻¹ *
      (constCols ιN (y - ensembleMean (H * X_f)) - obsAnomaly (H * X_f))) i k := by rfl

/-- Whitened observation anomaly $P = L^{-1} \widehat{Z}$ where $R_N = L L^\top$ and
$Z = H X^f$. -/
noncomputable def reducedAnomaly [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (H : Matrix ιp ιm ℝ) (X_f : Matrix ιm ιN ℝ) : Matrix ιp ιN ℝ :=
  L⁻¹ * obsAnomaly (H * X_f)

/-- Definitional expansion of `EnKF.reducedAnomaly`. -/
theorem reducedAnomaly_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (H : Matrix ιp ιm ℝ) (X_f : Matrix ιm ιN ℝ) :
    reducedAnomaly L H X_f = L⁻¹ * obsAnomaly (H * X_f) := by rfl

/-- Entrywise formula for `EnKF.reducedAnomaly`. -/
@[simp, grind =] theorem reducedAnomaly_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (L : Matrix ιp ιp ℝ) (H : Matrix ιp ιm ℝ) (X_f : Matrix ιm ιN ℝ)
    (i : ιp) (j : ιN) :
    reducedAnomaly L H X_f i j = (L⁻¹ * obsAnomaly (H * X_f)) i j := by rfl

/-- EnKF-Reduced analysis update given a factor $L$ of $R_N = L L^\top$:
$X^a = X^f (I + P^\top P)^{-1} (I + P^\top L^{-1} (\mathbf{y} - \bar{\mathbf{z}})
\mathbbm{1}_N^\top)$ with $P = L^{-1} \widehat{Z}$. -/
noncomputable def enkfReducedWithFactor [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    [DecidableEq ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (L : Matrix ιp ιp ℝ)
    (y : ιp → ℝ) : Matrix ιm ιN ℝ :=
  X_f * (1 + (reducedAnomaly L H X_f)ᵀ * reducedAnomaly L H X_f)⁻¹ *
    (1 + (reducedAnomaly L H X_f)ᵀ * L⁻¹ * constCols ιN (y - ensembleMean (H * X_f)))

/-- Definitional expansion of `EnKF.enkfReducedWithFactor`. -/
theorem enkfReducedWithFactor_def [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    [DecidableEq ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (L : Matrix ιp ιp ℝ)
    (y : ιp → ℝ) :
    enkfReducedWithFactor X_f H L y =
      X_f * (1 + (reducedAnomaly L H X_f)ᵀ * reducedAnomaly L H X_f)⁻¹ *
        (1 + (reducedAnomaly L H X_f)ᵀ * L⁻¹ * constCols ιN (y - ensembleMean (H * X_f))) := by rfl

/-- Entrywise formula for `EnKF.enkfReducedWithFactor`. -/
@[simp, grind =] theorem enkfReducedWithFactor_apply [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] [DecidableEq ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (L : Matrix ιp ιp ℝ) (y : ιp → ℝ) (i : ιm) (k : ιN) :
    enkfReducedWithFactor X_f H L y i k =
      (X_f * ((1 : Matrix ιN ιN ℝ) + (reducedAnomaly L H X_f)ᵀ * reducedAnomaly L H X_f)⁻¹ *
        ((1 : Matrix ιN ιN ℝ) +
          (reducedAnomaly L H X_f)ᵀ * L⁻¹ *
            constCols ιN (y - ensembleMean (H * X_f)))) i k := by rfl

/-- Reduced CGD linear operator $I + L^{-1} \widehat{Z} \widehat{Z}^\top L^{-\top}$ on
$\mathbb{R}^{p \times p}$. -/
noncomputable def cgdReducedOp [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (Z : Matrix ιp ιN ℝ) : Matrix ιp ιp ℝ :=
  1 + L⁻¹ * obsAnomaly Z * (obsAnomaly Z)ᵀ * (L⁻¹)ᵀ

/-- Definitional expansion of `EnKF.cgdReducedOp`. -/
theorem cgdReducedOp_def [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (Z : Matrix ιp ιN ℝ) :
    cgdReducedOp L Z = 1 + L⁻¹ * obsAnomaly Z * (obsAnomaly Z)ᵀ * (L⁻¹)ᵀ := by rfl

/-- Entrywise formula for `EnKF.cgdReducedOp`. -/
@[simp, grind =] theorem cgdReducedOp_apply [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (Z : Matrix ιp ιN ℝ) (i j : ιp) :
    cgdReducedOp L Z i j =
      ((1 : Matrix ιp ιp ℝ) + L⁻¹ * obsAnomaly Z * (obsAnomaly Z)ᵀ * (L⁻¹)ᵀ) i j := by rfl

end ReducedFormulations

/-! ### Section 6 — Concrete Benchmark Models -/

section BenchmarkModels

/-- Rank-one perturbed diagonal covariance $(\rho + \sigma^2) I + \rho \mathbf{1}\mathbf{1}^\top$
on $\mathbb{R}^{p \times p}$. -/
def rankOnePerturbedCov (p : ℕ) (σSq ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (ρ + σSq) • (1 : Matrix (Fin p) (Fin p) ℝ) + ρ • Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `EnKF.rankOnePerturbedCov`. -/
theorem rankOnePerturbedCov_def (p : ℕ) (σSq ρ : ℝ) :
    rankOnePerturbedCov p σSq ρ =
      (ρ + σSq) • (1 : Matrix (Fin p) (Fin p) ℝ) + ρ • Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise formula for `EnKF.rankOnePerturbedCov`. -/
@[simp, grind =] theorem rankOnePerturbedCov_apply (p : ℕ) (σSq ρ : ℝ) (i j : Fin p) :
    rankOnePerturbedCov p σSq ρ i j = if i = j then 2 * ρ + σSq else ρ := by
  simp only [rankOnePerturbedCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Symmetric tridiagonal Toeplitz covariance matrix with diagonal entries $\sigma^2$ and
nearest-neighbor sub- and superdiagonal entries $\sigma^2 \rho$. -/
def tridiagToeplitz (p : ℕ) (σ ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (i j : Fin p) ↦
    if i = j then σ ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then σ ^ 2 * ρ
    else 0

/-- Definitional expansion of `EnKF.tridiagToeplitz`. -/
theorem tridiagToeplitz_def (p : ℕ) (σ ρ : ℝ) :
    tridiagToeplitz p σ ρ = Matrix.of fun (i j : Fin p) ↦
      if i = j then σ ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then σ ^ 2 * ρ
      else 0 := by rfl

/-- Entrywise formula for `EnKF.tridiagToeplitz`. -/
@[simp, grind =] theorem tridiagToeplitz_apply (p : ℕ) (σ ρ : ℝ) (i j : Fin p) :
    tridiagToeplitz p σ ρ i j =
      if i = j then σ ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then σ ^ 2 * ρ
      else 0 := by rfl

/-- Cyclic Lorenz--96 vector field
$(x_{i+1} - x_{i-2}) x_{i-1} - x_i + 8$ on $\mathbb{R}^m$ for $m \ge 1$. -/
def lorenz96RHS (m : ℕ) [NeZero m] (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + 8

/-- Definitional expansion of `EnKF.lorenz96RHS`. -/
theorem lorenz96RHS_def (m : ℕ) [NeZero m] (x : Fin m → ℝ) :
    lorenz96RHS m x = fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + 8 := by rfl

/-- Componentwise entry formula for `EnKF.lorenz96RHS`. -/
@[simp, grind =] theorem lorenz96RHS_apply (m : ℕ) [NeZero m] (x : Fin m → ℝ) (i : Fin m) :
    lorenz96RHS m x i = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + 8 := by rfl

/-- Heterogeneous Darcy permeability field $\kappa(\mathbf{x}) = c + \sin(2\pi x_1) \cos(2\pi x_2)$
on $\mathbb{R}^2$. -/
noncomputable def darcyPermeability (c : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  c + Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)

/-- Definitional expansion of `EnKF.darcyPermeability`. -/
theorem darcyPermeability_def (c : ℝ) :
    darcyPermeability c = fun x ↦
      c + Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) := by rfl

/-- Pointwise evaluation of `EnKF.darcyPermeability`. -/
@[simp, grind =] theorem darcyPermeability_apply (c : ℝ) (x : Fin 2 → ℝ) :
    darcyPermeability c x = c + Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) := by
  rfl

end BenchmarkModels

end Papers.arxiv_2606_19224.EnKF

end
