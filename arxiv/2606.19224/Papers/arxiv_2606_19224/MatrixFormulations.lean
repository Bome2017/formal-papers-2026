module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanghyun Lee, Zhengqi Liu, Jonathan Valyou, and Ludmil Zikatanov,
"A Conjugate Gradient Formulation of the EnKF Algorithm", arXiv:2606.19224 (2026),
https://arxiv.org/abs/2606.19224. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_19224.Defs

import TauCeti.Analysis.Matrix.LDL

/-!
# Matrix Formulations and Positivity Properties for EnKF and CGD-EnKF (`arXiv:2606.19224`)

Algebraic matrix identities, symmetry and positive-definiteness results, Cholesky and
Sherman--Morrison--Woodbury push-through reformulations, and serial EnKF equivalence for Sanghyun
Lee, Zhengqi Liu, Jonathan Valyou, and Ludmil Zikatanov, *A Conjugate Gradient Formulation of the
EnKF Algorithm* (`arXiv:2606.19224`).

## Main declarations

- **Section 2.2 (Classical Kalman Filter)**: `EnKF.isSymm_kfForecastCov`,
  `EnKF.posSemidef_kfForecastCov`, `EnKF.isSymm_kfInnovationCov`, `EnKF.posDef_kfInnovationCov`,
  `EnKF.kfAnalysisCov_eq_joseph`, `EnKF.isSymm_kfAnalysisCov`, `EnKF.posSemidef_kfAnalysisCov`.
- **Section 2.3 & Section 5 (Averaging Projection & Covariance Identities)**:
  `EnKF.avgProj_mul_avgProj`, `EnKF.isSymm_avgProj`, `EnKF.one_sub_avgProj_mul_self`,
  `EnKF.avgProj_mul_one_sub_avgProj`, `EnKF.isSymm_one_sub_avgProj`,
  `EnKF.obsAnomaly_eq_mul_one_sub_avgProj`, `EnKF.one_sub_avgProj_mulVec`,
  `EnKF.constCols_sub_obsAnomaly`, `EnKF.ensembleSampleCov_eq_sum_outer`,
  `EnKF.crossCov_eq_mul_obsAnomaly`, `EnKF.autoCov_eq_obsAnomaly_mul_transpose`,
  `EnKF.autoCov_eq_scaled`, `EnKF.isSymm_autoCov`,
  `EnKF.posDef_obsAnomaly_mul_add_scaledObsCov`, `EnKF.posDef_autoCov`.
- **Section 3.1 & Section 3.3 (CGD-EnKF Transpose & Matvec Decomposition)**:
  `EnKF.autoCov_mul_enkfGain_transpose`, `EnKF.enkfGain_transpose_eq_inv_mul`,
  `EnKF.autoCov_mulVec_decomp`.
- **Section 5 (Exact EnKF, Cholesky, Woodbury Push-Through, and EnKF-Reduced)**:
  `EnKF.enkfAnalysis_eq_enkfExact`, `EnKF.exists_lowerTriangular_cholesky`,
  `EnKF.posDef_one_add_mul_transpose`, `EnKF.posDef_one_add_transpose_mul`,
  `EnKF.woodbury_one_add_mul_transpose_inv`, `EnKF.pushThrough_one_sub`,
  `EnKF.pushThrough_transpose_mul_inv`, `EnKF.enkfExact_eq_enkfReducedWithFactor`,
  `EnKF.enkfAnalysis_eq_enkfReducedWithFactor`.
- **Section 2.4 & Appendix A (Serial EnKF Equivalence)**:
  `EnKF.serialCrossCovCol_eq_mul_obsAnomaly`,
  `EnKF.diag_obsAnomaly_mul_transpose_add_scaledObsCov`,
  `EnKF.senkfAnalysis_eq_senkfMatrixAnalysis`,
  `EnKF.senkfAnalysis_eq_senkfMatrixAnalysis_of_posDef`.
- **Section 6 (Benchmark Covariance Positivity)**: `EnKF.isSymm_rankOnePerturbedCov`,
  `EnKF.posDef_rankOnePerturbedCov`, `EnKF.isSymm_tridiagToeplitz`,
  `EnKF.posDef_tridiagToeplitz`.

## Source correspondence

- `Paper.tex`:
  - Section 2.2 (`\label{sec:KF}`, Eqs. `\label{alg:KF_forecast_2}`--`\label{alg:KF_analysis_2}`):
    `EnKF.isSymm_kfForecastCov`, `EnKF.posSemidef_kfForecastCov`, `EnKF.isSymm_kfInnovationCov`,
    `EnKF.posDef_kfInnovationCov`, `EnKF.kfAnalysisCov_eq_joseph`, `EnKF.isSymm_kfAnalysisCov`,
    `EnKF.posSemidef_kfAnalysisCov`.
  - Section 2.3 (`\label{sec:EnKF}`, Eqs. `\label{eq:Zhat_def}`--`\label{eq:Psi_zz}`) and
    Section 5 (`\label{sec:matrix_reform_alg}`, Eq. `\label{Q-1}`):
    `EnKF.avgProj_mul_avgProj`, `EnKF.isSymm_avgProj`, `EnKF.one_sub_avgProj_mul_self`,
    `EnKF.avgProj_mul_one_sub_avgProj`, `EnKF.isSymm_one_sub_avgProj`,
    `EnKF.obsAnomaly_eq_mul_one_sub_avgProj`, `EnKF.one_sub_avgProj_mulVec`,
    `EnKF.constCols_sub_obsAnomaly`, `EnKF.ensembleSampleCov_eq_sum_outer`,
    `EnKF.crossCov_eq_mul_obsAnomaly`, `EnKF.autoCov_eq_obsAnomaly_mul_transpose`,
    `EnKF.autoCov_eq_scaled`, `EnKF.isSymm_autoCov`,
    `EnKF.posDef_obsAnomaly_mul_add_scaledObsCov`, `EnKF.posDef_autoCov`.
  - Section 3.1 (`\label{sec:inverseComp}`, Eqs. `\label{eq:K_KF_T}`--`\label{eq:K_KF_T_rewrite}`)
    and Section 3.3 (`\label{sec:parallel_cgd}`, Eq. `\label{eq:matvec_decomp}`):
    `EnKF.autoCov_mul_enkfGain_transpose`, `EnKF.enkfGain_transpose_eq_inv_mul`,
    `EnKF.autoCov_mulVec_decomp`.
  - Section 5 (`\label{sec:matrix_reform_alg}`, Algorithms `\label{enkf-0}` and
    `\label{enkf-reduced}`, Eqs. `\label{LL-0}`--`\label{LL-2}`):
    `EnKF.enkfAnalysis_eq_enkfExact`, `EnKF.exists_lowerTriangular_cholesky`,
    `EnKF.posDef_one_add_mul_transpose`, `EnKF.posDef_one_add_transpose_mul`,
    `EnKF.woodbury_one_add_mul_transpose_inv`, `EnKF.pushThrough_one_sub`,
    `EnKF.pushThrough_transpose_mul_inv`, `EnKF.enkfExact_eq_enkfReducedWithFactor`,
    `EnKF.enkfAnalysis_eq_enkfReducedWithFactor`.
  - Section 2.4 (`\label{sec:sEnKF}`, Eq. `\label{Obs_Cov_sEnKF}`) and Appendix A
    (`\label{sec:app}`, Algorithm `\label{enkf-serial-0}`,
    Eqs. `\label{eq:components}`--`\label{indentity-diag}`):
    `EnKF.serialCrossCovCol_eq_mul_obsAnomaly`,
    `EnKF.diag_obsAnomaly_mul_transpose_add_scaledObsCov`,
    `EnKF.senkfAnalysis_eq_senkfMatrixAnalysis`,
    `EnKF.senkfAnalysis_eq_senkfMatrixAnalysis_of_posDef`.
  - Section 6 (`\label{sec:experiments}`, Sections `\label{sec:ex1}`, `\label{sec:ex2}`):
    `EnKF.isSymm_rankOnePerturbedCov`, `EnKF.posDef_rankOnePerturbedCov`,
    `EnKF.isSymm_tridiagToeplitz`, `EnKF.posDef_tridiagToeplitz`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2606_19224.EnKF

/-! ### Private Helpers -/

section Helpers

variable {ιm ιp ιN : Type*}

private lemma isSymm_mul_mul_transpose [Fintype ιm] {A : Matrix ιm ιm ℝ} (hA : A.IsSymm)
    (B : Matrix ιp ιm ℝ) : (B * A * Bᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

private lemma posSemidef_mul_mul_transpose_same [Fintype ιm] {P : Matrix ιm ιm ℝ}
    (hP : P.PosSemidef) (H : Matrix ιp ιm ℝ) : (H * P * Hᵀ).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_mul_mul_transpose (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) H
  · let H' : Matrix x.support ιm ℝ := Matrix.of fun i k ↦ H i.1 k
    let y : x.support → ℝ := fun i ↦ x i.1
    have hsub : (H' * P * H'ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same H'
    have hq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (H * P * Hᵀ) i j * xj) =
        star y ⬝ᵥ (H' * P * H'ᵀ) *ᵥ y := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finsupp.sum]
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [y, H', Matrix.mul_apply, mul_assoc]
    rw [hq]
    exact hsub.dotProduct_mulVec_nonneg y

private lemma posSemidef_mul_transpose [Fintype ιN] (A : Matrix ιp ιN ℝ) :
    (A * Aᵀ).PosSemidef := by
  classical
  simpa using posSemidef_mul_mul_transpose_same (Matrix.PosSemidef.one (n := ιN) (R := ℝ)) A

private lemma card_sub_one_pos [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) :
    (0 : ℝ) < (Fintype.card ιN : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ιN : ℝ) := by exact_mod_cast hN
  linarith

private lemma mul_transpose_eq_sum_vecMulVec [Fintype ιN] (A : Matrix ιm ιN ℝ)
    (B : Matrix ιp ιN ℝ) :
    A * Bᵀ = ∑ i : ιN, Matrix.vecMulVec (fun r ↦ A r i) (fun c ↦ B c i) := by
  ext r c
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma constCols_ensembleMean_eq_mul_avgProj [Fintype ιN] (Z : Matrix ιp ιN ℝ) :
    constCols ιN (ensembleMean Z) = Z * avgProj ιN := by
  ext i j
  simp [constCols_apply, ensembleMean_apply, avgProj_apply, Matrix.mul_apply,
    Finset.sum_mul, mul_comm]

private lemma inv_smul_eq_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c ≠ 0) {A : Matrix n n ℝ} (hA : IsUnit A) : (c⁻¹ • A)⁻¹ = c • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]

private lemma isUnit_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : IsUnit L) : IsUnit Lᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact L.isUnit_iff_isUnit_det.mp hL

end Helpers

/-! ### Section 2.2 — Classical Kalman Filter -/

section ClassicalKalmanFilter

variable {ιm ιp : Type*}

/-- Symmetry of the classical Kalman filter forecast covariance $P_k^f = F P_a F^\top + Q$
when $P_a$ and $Q$ are symmetric. -/
theorem isSymm_kfForecastCov [Fintype ιm] (F P_a Q : Matrix ιm ιm ℝ) (hP : P_a.IsSymm)
    (hQ : Q.IsSymm) : (kfForecastCov F P_a Q).IsSymm := by
  rw [kfForecastCov_def]
  exact (isSymm_mul_mul_transpose hP F).add hQ

/-- Positive semidefiniteness of the classical Kalman filter forecast covariance
$P_k^f = F P_a F^\top + Q$ when $P_a$ and $Q$ are positive semidefinite. -/
theorem posSemidef_kfForecastCov [Fintype ιm] (F P_a Q : Matrix ιm ιm ℝ) (hP : P_a.PosSemidef)
    (hQ : Q.PosSemidef) : (kfForecastCov F P_a Q).PosSemidef := by
  rw [kfForecastCov_def]
  exact (posSemidef_mul_mul_transpose_same hP F).add hQ

/-- Symmetry of the classical Kalman filter innovation covariance $S_k = H P_f H^\top + R$
when $P_f$ and $R$ are symmetric. -/
theorem isSymm_kfInnovationCov [Fintype ιm] (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hP : P_f.IsSymm) (hR : R.IsSymm) :
    (kfInnovationCov H P_f R).IsSymm := by
  rw [kfInnovationCov_def]
  exact (isSymm_mul_mul_transpose hP H).add hR

/-- Positive definiteness of the classical Kalman filter innovation covariance
$S_k = H P_f H^\top + R$ when $P_f$ is positive semidefinite and $R$ is positive definite. -/
theorem posDef_kfInnovationCov [Fintype ιm] (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hP : P_f.PosSemidef) (hR : R.PosDef) :
    (kfInnovationCov H P_f R).PosDef := by
  rw [kfInnovationCov_def]
  exact Matrix.PosDef.posSemidef_add (posSemidef_mul_mul_transpose_same hP H) hR

/-- Joseph stabilized form of the classical Kalman filter analysis covariance: whenever
$S_k = H P_f H^\top + R$ is invertible,
$P_k^a = (I - K_k H) P_f (I - K_k H)^\top + K_k R K_k^\top$. -/
theorem kfAnalysisCov_eq_joseph [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hS : IsUnit (kfInnovationCov H P_f R)) :
    kfAnalysisCov H P_f R =
      (1 - kfGain H P_f R * H) * P_f * (1 - kfGain H P_f R * H)ᵀ +
        kfGain H P_f R * R * (kfGain H P_f R)ᵀ := by
  let K := kfGain H P_f R
  let S := kfInnovationCov H P_f R
  have hKS : K * S = P_f * Hᵀ := by
    rw [show K = P_f * Hᵀ * S⁻¹ from kfGain_def H P_f R, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS), Matrix.mul_one]
  have hS_def : S = H * P_f * Hᵀ + R := kfInnovationCov_def H P_f R
  rw [kfAnalysisCov_def]
  change (1 - K * H) * P_f = (1 - K * H) * P_f * (1 - K * H)ᵀ + K * R * Kᵀ
  calc
    (1 - K * H) * P_f
        = (1 - K * H) * P_f - P_f * Hᵀ * Kᵀ + P_f * Hᵀ * Kᵀ := by abel
    _ = (1 - K * H) * P_f - P_f * Hᵀ * Kᵀ + K * S * Kᵀ := by rw [hKS]
    _ = (1 - K * H) * P_f - P_f * Hᵀ * Kᵀ + K * (H * P_f * Hᵀ + R) * Kᵀ := by rw [hS_def]
    _ = (1 - K * H) * P_f * (1 - Hᵀ * Kᵀ) + K * R * Kᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
          abel
    _ = (1 - K * H) * P_f * (1 - K * H)ᵀ + K * R * Kᵀ := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]

/-- Symmetry of the classical Kalman filter analysis covariance $P_k^a$ when $P_f$ and $R$ are
symmetric and the innovation covariance $S_k$ is invertible. -/
theorem isSymm_kfAnalysisCov [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (hP : P_f.IsSymm)
    (hR : R.IsSymm) (hS : IsUnit (kfInnovationCov H P_f R)) :
    (kfAnalysisCov H P_f R).IsSymm := by
  rw [kfAnalysisCov_eq_joseph H P_f R hS]
  exact (isSymm_mul_mul_transpose hP _).add (isSymm_mul_mul_transpose hR _)

/-- Positive semidefiniteness of the classical Kalman filter analysis covariance $P_k^a$ when
$P_f$ is positive semidefinite and $R$ is positive definite. -/
theorem posSemidef_kfAnalysisCov [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιm ℝ) (P_f : Matrix ιm ιm ℝ) (R : Matrix ιp ιp ℝ) (hP : P_f.PosSemidef)
    (hR : R.PosDef) : (kfAnalysisCov H P_f R).PosSemidef := by
  have hS : (kfInnovationCov H P_f R).PosDef := posDef_kfInnovationCov H P_f R hP hR
  rw [kfAnalysisCov_eq_joseph H P_f R hS.isUnit]
  exact (posSemidef_mul_mul_transpose_same hP _).add
    (posSemidef_mul_mul_transpose_same hR.posSemidef _)

end ClassicalKalmanFilter

/-! ### Section 2.3 & Section 5 — Averaging Projection and Covariance Identities -/

section EnsembleCovariance

variable {ιm ιp ιN : Type*}

/-- Idempotence $Q_{\mathbbm{1}}^2 = Q_{\mathbbm{1}}$ of the ensemble averaging projection
for nonempty ensemble index types. -/
theorem avgProj_mul_avgProj [Fintype ιN] [Nonempty ιN] :
    avgProj ιN * avgProj ιN = avgProj ιN := by
  have hN : (Fintype.card ιN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [avgProj_apply, Matrix.mul_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- Symmetry $Q_{\mathbbm{1}}^\top = Q_{\mathbbm{1}}$ of the ensemble averaging projection. -/
theorem isSymm_avgProj [Fintype ιN] : (avgProj ιN).IsSymm := by
  ext i j
  simp [avgProj_apply]

/-- Idempotence $(I - Q_{\mathbbm{1}})^2 = I - Q_{\mathbbm{1}}$ of the centering projection
for nonempty ensemble index types. -/
theorem one_sub_avgProj_mul_self [Fintype ιN] [DecidableEq ιN] [Nonempty ιN] :
    (1 - avgProj ιN) * (1 - avgProj ιN) = 1 - avgProj ιN := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, avgProj_mul_avgProj]
  abel

/-- Orthogonality $Q_{\mathbbm{1}}(I - Q_{\mathbbm{1}}) = 0$ of the averaging and centering
projections for nonempty ensemble index types. -/
theorem avgProj_mul_one_sub_avgProj [Fintype ιN] [DecidableEq ιN] [Nonempty ιN] :
    avgProj ιN * (1 - avgProj ιN) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, avgProj_mul_avgProj, sub_self]

/-- Symmetry $(I - Q_{\mathbbm{1}})^\top = I - Q_{\mathbbm{1}}$ of the centering projection. -/
theorem isSymm_one_sub_avgProj [Fintype ιN] [DecidableEq ιN] : (1 - avgProj ιN).IsSymm :=
  Matrix.isSymm_one.sub isSymm_avgProj

/-- Centered anomaly matrix identity $\widehat{Z} = Z (I - Q_{\mathbbm{1}})$. -/
theorem obsAnomaly_eq_mul_one_sub_avgProj [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιp ιN ℝ) : obsAnomaly Z = Z * (1 - avgProj ιN) := by
  rw [obsAnomaly_def, constCols_ensembleMean_eq_mul_avgProj, Matrix.mul_sub, Matrix.mul_one]

/-- Action of $I - Q_{\mathbbm{1}}$ on a vector subtracts its arithmetic mean. -/
theorem one_sub_avgProj_mulVec [Fintype ιN] [DecidableEq ιN] (w : ιN → ℝ) :
    (1 - avgProj ιN) *ᵥ w = fun i ↦ w i - (Fintype.card ιN : ℝ)⁻¹ * ∑ j : ιN, w j := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, avgProj_apply, Finset.mul_sum]

/-- Observation residual identity
$\mathbf{y}\mathbbm{1}_N^\top - Z =
(\mathbf{y} - \bar{\mathbf{z}})\mathbbm{1}_N^\top - \widehat{Z}$. -/
theorem constCols_sub_obsAnomaly [Fintype ιN] (Z : Matrix ιp ιN ℝ) (y : ιp → ℝ) :
    constCols ιN y - Z = constCols ιN (y - ensembleMean Z) - obsAnomaly Z := by
  ext i j
  simp [constCols_apply, obsAnomaly_apply]

/-- Equivalence between the matrix product sample covariance
$\frac{1}{N-1}\widehat{X}\widehat{X}^\top$ and the sum of outer products
$\frac{1}{N-1}\sum_{i=1}^N (\mathbf{x}_i - \bar{\mathbf{x}})
(\mathbf{x}_i - \bar{\mathbf{x}})^\top$. -/
theorem ensembleSampleCov_eq_sum_outer [Fintype ιN] (X : Matrix ιm ιN ℝ) :
    ensembleSampleCov X = ((Fintype.card ιN : ℝ) - 1)⁻¹ •
      ∑ i : ιN, Matrix.vecMulVec (fun r ↦ X r i - ensembleMean X r)
        (fun c ↦ X c i - ensembleMean X c) := by
  rw [ensembleSampleCov_def, mul_transpose_eq_sum_vecMulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [obsAnomaly_apply]

/-- Matrix representation of the ensemble cross-covariance
$\Psi_x = \frac{1}{N-1} X^f \widehat{Z}^\top$. -/
theorem crossCov_eq_mul_obsAnomaly [Fintype ιN] (X_f : Matrix ιm ιN ℝ)
    (Z : Matrix ιp ιN ℝ) :
    crossCov X_f Z = ((Fintype.card ιN : ℝ) - 1)⁻¹ • (X_f * (obsAnomaly Z)ᵀ) := by
  rw [crossCov_def]
  have hobs : (∑ i : ιN, Matrix.vecMulVec (fun r ↦ X_f r i - ensembleMean X_f r)
      (fun c ↦ Z c i - ensembleMean Z c)) = obsAnomaly X_f * (obsAnomaly Z)ᵀ := by
    rw [mul_transpose_eq_sum_vecMulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [obsAnomaly_apply]
  have hcancel : obsAnomaly X_f * (obsAnomaly Z)ᵀ = X_f * (obsAnomaly Z)ᵀ := by
    by_cases hN : Nonempty ιN
    · classical
      rw [obsAnomaly_eq_mul_one_sub_avgProj X_f, obsAnomaly_eq_mul_one_sub_avgProj Z,
        Matrix.transpose_mul, isSymm_one_sub_avgProj.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (1 - avgProj ιN), one_sub_avgProj_mul_self, ← Matrix.mul_assoc]
    · have hE : IsEmpty ιN := not_nonempty_iff.mp hN
      ext r c
      simp [Matrix.mul_apply]
  rw [hobs, hcancel]

/-- Matrix representation of the ensemble auto-covariance
$\Psi_z = \frac{1}{N-1} \widehat{Z} \widehat{Z}^\top + R$. -/
theorem autoCov_eq_obsAnomaly_mul_transpose [Fintype ιN] (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) :
    autoCov Z R = ((Fintype.card ιN : ℝ) - 1)⁻¹ • (obsAnomaly Z * (obsAnomaly Z)ᵀ) + R := by
  rw [autoCov_def, mul_transpose_eq_sum_vecMulVec]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [obsAnomaly_apply]

/-- Scaled auto-covariance identity
$\Psi_z = \frac{1}{N-1} (\widehat{Z} \widehat{Z}^\top + R_N)$ for $N \ge 2$. -/
theorem autoCov_eq_scaled [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) :
    autoCov Z R =
      ((Fintype.card ιN : ℝ) - 1)⁻¹ • (obsAnomaly Z * (obsAnomaly Z)ᵀ + scaledObsCov ιN R) := by
  have hc : (Fintype.card ιN : ℝ) - 1 ≠ 0 := (card_sub_one_pos hN).ne'
  rw [autoCov_eq_obsAnomaly_mul_transpose, smul_add, scaledObsCov_def, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- Symmetry $\Psi_z^\top = \Psi_z$ of the ensemble observation auto-covariance when $R$ is
symmetric. -/
theorem isSymm_autoCov [Fintype ιN] (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.IsSymm) : (autoCov Z R).IsSymm := by
  rw [autoCov_eq_obsAnomaly_mul_transpose]
  refine (Matrix.IsSymm.smul ?_ _).add hR
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- Positive definiteness of the sample-scaled innovation matrix $\widehat{Z}\widehat{Z}^\top + R_N$
when $N \ge 2$ and $R$ is positive definite. -/
theorem posDef_obsAnomaly_mul_add_scaledObsCov [Fintype ιN] (hN : 2 ≤ Fintype.card ιN)
    (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ) (hR : R.PosDef) :
    (obsAnomaly Z * (obsAnomaly Z)ᵀ + scaledObsCov ιN R).PosDef := by
  rw [scaledObsCov_def]
  exact Matrix.PosDef.posSemidef_add (posSemidef_mul_transpose (obsAnomaly Z))
    (hR.smul (card_sub_one_pos hN))

/-- Positive definiteness of the ensemble observation auto-covariance $\Psi_z$ when $N \ge 2$
and $R$ is positive definite. -/
theorem posDef_autoCov [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) (hR : R.PosDef) : (autoCov Z R).PosDef := by
  rw [autoCov_eq_scaled hN Z R]
  exact (posDef_obsAnomaly_mul_add_scaledObsCov hN Z R hR).smul
    (inv_pos.mpr (card_sub_one_pos hN))

end EnsembleCovariance

/-! ### Section 3.1 & Section 3.3 — CGD-EnKF Transpose & Matvec Decomposition -/

section CGDEnKFIdentities

variable {ιm ιp ιN : Type*}

/-- Block linear system $\Psi_z K^\top = \Psi_x^\top$ solved by CGD-EnKF when $N \ge 2$ and
$R$ is positive definite. -/
theorem autoCov_mul_enkfGain_transpose [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) :
    autoCov (H * X_f) R * (enkfGain X_f H R)ᵀ = (crossCov X_f (H * X_f))ᵀ := by
  have hS : (autoCov (H * X_f) R).PosDef := posDef_autoCov hN (H * X_f) R hR
  have hS_symm : (autoCov (H * X_f) R).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [enkfGain_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS_symm.eq,
    ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (autoCov (H * X_f) R) hS.det_pos.ne'.isUnit,
    Matrix.one_mul]

/-- Transposed EnKF Kalman gain identity $K^\top = \Psi_z^{-1} \Psi_x^\top$ when $N \ge 2$
and $R$ is positive definite. -/
theorem enkfGain_transpose_eq_inv_mul [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) :
    (enkfGain X_f H R)ᵀ = (autoCov (H * X_f) R)⁻¹ * (crossCov X_f (H * X_f))ᵀ := by
  have hS : (autoCov (H * X_f) R).PosDef := posDef_autoCov hN (H * X_f) R hR
  have hmul := congr_arg ((autoCov (H * X_f) R)⁻¹ * ·)
    (autoCov_mul_enkfGain_transpose hN X_f H R hR)
  rwa [← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (autoCov (H * X_f) R) hS.det_pos.ne'.isUnit,
    Matrix.one_mul] at hmul

/-- Parallel matrix-vector product decomposition
$\Psi_z \mathbf{d} = \frac{1}{N-1}\widehat{Z}(\widehat{Z}^\top \mathbf{d}) + R\mathbf{d}$. -/
theorem autoCov_mulVec_decomp [Fintype ιp] [Fintype ιN] (Z : Matrix ιp ιN ℝ)
    (R : Matrix ιp ιp ℝ) (d : ιp → ℝ) :
    (autoCov Z R) *ᵥ d =
      ((Fintype.card ιN : ℝ) - 1)⁻¹ • (obsAnomaly Z *ᵥ ((obsAnomaly Z)ᵀ *ᵥ d)) + R *ᵥ d := by
  rw [autoCov_eq_obsAnomaly_mul_transpose, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec]

end CGDEnKFIdentities

/-! ### Section 5 — Exact EnKF, Cholesky, Woodbury Push-Through, and EnKF-Reduced -/

section ReducedFormulations

variable {ιm ιp ιN : Type*}

/-- Equivalence of the standard EnKF analysis update and the exact matrix formulation
`EnKF.enkfExact` when $N \ge 2$ and $R$ is positive definite. -/
theorem enkfAnalysis_eq_enkfExact [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) (y : ιp → ℝ) :
    enkfAnalysis X_f H R y = enkfExact X_f H R y := by
  let Z := H * X_f
  let c : ℝ := (Fintype.card ιN : ℝ) - 1
  have hc : c ≠ 0 := (card_sub_one_pos hN).ne'
  let M : Matrix ιp ιp ℝ := obsAnomaly Z * (obsAnomaly Z)ᵀ + scaledObsCov ιN R
  have hM : IsUnit M := (posDef_obsAnomaly_mul_add_scaledObsCov hN Z R hR).isUnit
  have hgain : enkfGain X_f H R = X_f * (obsAnomaly Z)ᵀ * M⁻¹ := by
    rw [enkfGain_def, crossCov_eq_mul_obsAnomaly, autoCov_eq_scaled hN Z R]
    change (c⁻¹ • (X_f * (obsAnomaly Z)ᵀ)) * (c⁻¹ • M)⁻¹ = X_f * (obsAnomaly Z)ᵀ * M⁻¹
    rw [inv_smul_eq_of_isUnit hc hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  rw [enkfAnalysis_def, enkfExact_def, hgain, constCols_sub_obsAnomaly]

/-- Lower-triangular Cholesky factorization $S = L L^\top$ with strictly positive diagonal and
invertible factor $L$ for any positive-definite real matrix $S$ on a finite linear order. -/
theorem exists_lowerTriangular_cholesky [Fintype ιp] [DecidableEq ιp] [LinearOrder ιp]
    {S : Matrix ιp ιp ℝ} (hS : S.PosDef) :
    ∃ L : Matrix ιp ιp ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = S := by
  let : LocallyFiniteOrderBot ιp :=
    LocallyFiniteOrderBot.ofIic ιp (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  obtain ⟨B, hB_tri, hB_diag, hBB⟩ := hS.exists_isUpperTriangular_conjTranspose_mul_self_eq
  let L : Matrix ιp ιp ℝ := Bᵀ
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ hB_tri hij
  have hL_diag : ∀ i, 0 < L i i := fun i ↦ hB_diag i
  have hLL : L * Lᵀ = S := by
    simpa [L, Matrix.conjTranspose_eq_transpose_of_trivial] using hBB
  have hdet : IsUnit L.det := by
    have hsq : L.det * L.det = S.det := by
      calc
        L.det * L.det = L.det * Lᵀ.det := by rw [← Matrix.det_transpose L]
        _ = (L * Lᵀ).det := (Matrix.det_mul L Lᵀ).symm
        _ = S.det := by rw [hLL]
    have hne : L.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsq
      exact hS.det_pos.ne' hsq.symm
    exact hne.isUnit
  exact ⟨L, hL_tri, hL_diag, (Matrix.isUnit_iff_isUnit_det _).mpr hdet, hLL⟩

/-- Positive definiteness of $I + P P^\top$ for any real matrix $P$. -/
theorem posDef_one_add_mul_transpose [Fintype ιN] [DecidableEq ιp] (P : Matrix ιp ιN ℝ) :
    (1 + P * Pᵀ).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_mul_transpose P)

/-- Positive definiteness of $I + P^\top P$ for any real matrix $P$. -/
theorem posDef_one_add_transpose_mul [Fintype ιp] [DecidableEq ιN] (P : Matrix ιp ιN ℝ) :
    (1 + Pᵀ * P).PosDef := by
  simpa using posDef_one_add_mul_transpose Pᵀ

/-- Sherman--Morrison--Woodbury identity
$(I + P P^\top)^{-1} = I - P (I + P^\top P)^{-1} P^\top$. -/
theorem woodbury_one_add_mul_transpose_inv [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    [DecidableEq ιN] (P : Matrix ιp ιN ℝ) :
    (1 + P * Pᵀ)⁻¹ = 1 - P * (1 + Pᵀ * P)⁻¹ * Pᵀ := by
  have hunit : IsUnit ((1 : Matrix ιN ιN ℝ)⁻¹ + Pᵀ * (1 : Matrix ιp ιp ℝ)⁻¹ * P) := by
    simpa using (posDef_one_add_transpose_mul P).isUnit
  have hw := Matrix.add_mul_mul_inv_eq_sub
    (1 : Matrix ιp ιp ℝ) P (1 : Matrix ιN ιN ℝ) Pᵀ isUnit_one isUnit_one hunit
  simpa [inv_one] using hw

/-- Woodbury push-through identity $I - P^\top (I + P P^\top)^{-1} P = (I + P^\top P)^{-1}$. -/
theorem pushThrough_one_sub [Fintype ιp] [DecidableEq ιp] [Fintype ιN] [DecidableEq ιN]
    (P : Matrix ιp ιN ℝ) :
    1 - Pᵀ * (1 + P * Pᵀ)⁻¹ * P = (1 + Pᵀ * P)⁻¹ := by
  simpa using (woodbury_one_add_mul_transpose_inv Pᵀ).symm

/-- Push-through intertwining identity
$P^\top (I + P P^\top)^{-1} = (I + P^\top P)^{-1} P^\top$. -/
theorem pushThrough_transpose_mul_inv [Fintype ιp] [DecidableEq ιp] [Fintype ιN] [DecidableEq ιN]
    (P : Matrix ιp ιN ℝ) :
    Pᵀ * (1 + P * Pᵀ)⁻¹ = (1 + Pᵀ * P)⁻¹ * Pᵀ := by
  have h1 : IsUnit (1 + Pᵀ * P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_transpose_mul P).isUnit
  have h2 : IsUnit (1 + P * Pᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_mul_transpose P).isUnit
  have hinter : (1 + Pᵀ * P) * Pᵀ = Pᵀ * (1 + P * Pᵀ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    Pᵀ * (1 + P * Pᵀ)⁻¹
        = (1 + Pᵀ * P)⁻¹ * ((1 + Pᵀ * P) * Pᵀ) * (1 + P * Pᵀ)⁻¹ := by
          rw [← Matrix.mul_assoc (1 + Pᵀ * P)⁻¹ (1 + Pᵀ * P) Pᵀ,
            Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
    _ = (1 + Pᵀ * P)⁻¹ * (Pᵀ * (1 + P * Pᵀ)) * (1 + P * Pᵀ)⁻¹ := by
          rw [hinter]
    _ = (1 + Pᵀ * P)⁻¹ * Pᵀ := by
          rw [← Matrix.mul_assoc (1 + Pᵀ * P)⁻¹ Pᵀ (1 + P * Pᵀ),
            Matrix.mul_assoc ((1 + Pᵀ * P)⁻¹ * Pᵀ),
            Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]

/-- Equivalence of `EnKF.enkfExact` and `EnKF.enkfReducedWithFactor` whenever
$R_N = L L^\top$ for an invertible factor $L$. -/
theorem enkfExact_eq_enkfReducedWithFactor [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    [DecidableEq ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) {R L : Matrix ιp ιp ℝ}
    (hL : IsUnit L) (hR_N : scaledObsCov ιN R = L * Lᵀ) (y : ιp → ℝ) :
    enkfExact X_f H R y = enkfReducedWithFactor X_f H L y := by
  let Zhat := obsAnomaly (H * X_f)
  let Yhat := constCols ιN (y - ensembleMean (H * X_f))
  let P := reducedAnomaly L H X_f
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hLT_det : IsUnit Lᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_of_isUnit hL)
  have hPP_det : IsUnit (1 + P * Pᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_mul_transpose P).isUnit
  have hLP : L * P = Zhat := by
    rw [show P = L⁻¹ * Zhat from reducedAnomaly_def L H X_f, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv L hL_det, Matrix.one_mul]
  have hPTLT : Pᵀ * Lᵀ = Zhatᵀ := by
    rw [← Matrix.transpose_mul, hLP]
  have hgram : Zhat * Zhatᵀ + scaledObsCov ιN R = L * (1 + P * Pᵀ) * Lᵀ := by
    calc
      Zhat * Zhatᵀ + scaledObsCov ιN R = (L * P) * (L * P)ᵀ + L * Lᵀ := by rw [hLP, hR_N]
      _ = L * (P * Pᵀ) * Lᵀ + L * 1 * Lᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = L * (1 + P * Pᵀ) * Lᵀ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, add_comm (P * Pᵀ) 1]
  have hgram_inv : (Zhat * Zhatᵀ + scaledObsCov ιN R)⁻¹ = (Lᵀ)⁻¹ * (1 + P * Pᵀ)⁻¹ * L⁻¹ := by
    rw [hgram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hZ_inv : Zhatᵀ * (Zhat * Zhatᵀ + scaledObsCov ιN R)⁻¹ = Pᵀ * (1 + P * Pᵀ)⁻¹ * L⁻¹ := by
    calc
      Zhatᵀ * (Zhat * Zhatᵀ + scaledObsCov ιN R)⁻¹
          = (Pᵀ * Lᵀ) * ((Lᵀ)⁻¹ * (1 + P * Pᵀ)⁻¹ * L⁻¹) := by rw [hPTLT, hgram_inv]
      _ = Pᵀ * ((Lᵀ * (Lᵀ)⁻¹) * (1 + P * Pᵀ)⁻¹ * L⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (1 + P * Pᵀ)⁻¹ * L⁻¹ := by
          rw [Matrix.mul_nonsing_inv Lᵀ hLT_det, Matrix.one_mul, Matrix.mul_assoc]
  have hL_inv_Z : L⁻¹ * Zhat = P := (reducedAnomaly_def L H X_f).symm
  rw [enkfExact_def, enkfReducedWithFactor_def]
  change X_f + X_f * Zhatᵀ * (Zhat * Zhatᵀ + scaledObsCov ιN R)⁻¹ * (Yhat - Zhat) =
    X_f * (1 + Pᵀ * P)⁻¹ * (1 + Pᵀ * L⁻¹ * Yhat)
  calc
    X_f + X_f * Zhatᵀ * (Zhat * Zhatᵀ + scaledObsCov ιN R)⁻¹ * (Yhat - Zhat)
        = X_f + X_f * (Zhatᵀ * (Zhat * Zhatᵀ + scaledObsCov ιN R)⁻¹) * (Yhat - Zhat) := by
          simp only [Matrix.mul_assoc]
    _ = X_f + X_f * (Pᵀ * (1 + P * Pᵀ)⁻¹ * L⁻¹) * (Yhat - Zhat) := by rw [hZ_inv]
    _ = X_f + X_f * Pᵀ * (1 + P * Pᵀ)⁻¹ * (L⁻¹ * Yhat - L⁻¹ * Zhat) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = X_f + X_f * Pᵀ * (1 + P * Pᵀ)⁻¹ * (L⁻¹ * Yhat - P) := by rw [hL_inv_Z]
    _ = X_f * (Pᵀ * (1 + P * Pᵀ)⁻¹) * L⁻¹ * Yhat +
          X_f * (1 - Pᵀ * (1 + P * Pᵀ)⁻¹ * P) := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
          abel
    _ = X_f * (Pᵀ * (1 + P * Pᵀ)⁻¹) * L⁻¹ * Yhat + X_f * (1 + Pᵀ * P)⁻¹ := by
          rw [pushThrough_one_sub P]
    _ = X_f * ((1 + Pᵀ * P)⁻¹ * Pᵀ) * L⁻¹ * Yhat + X_f * (1 + Pᵀ * P)⁻¹ := by
          rw [pushThrough_transpose_mul_inv P]
    _ = X_f * (1 + Pᵀ * P)⁻¹ * (1 + Pᵀ * L⁻¹ * Yhat) := by
          simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel

/-- Equivalence of the standard EnKF analysis update `EnKF.enkfAnalysis` and the reduced
formulation `EnKF.enkfReducedWithFactor` when $N \ge 2$, $R$ is positive definite, and
$R_N = L L^\top$ for an invertible factor $L$. -/
theorem enkfAnalysis_eq_enkfReducedWithFactor [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] [DecidableEq ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ)
    (H : Matrix ιp ιm ℝ) {R L : Matrix ιp ιp ℝ} (hR : R.PosDef) (hL : IsUnit L)
    (hR_N : scaledObsCov ιN R = L * Lᵀ) (y : ιp → ℝ) :
    enkfAnalysis X_f H R y = enkfReducedWithFactor X_f H L y :=
  (enkfAnalysis_eq_enkfExact hN X_f H R hR y).trans
    (enkfExact_eq_enkfReducedWithFactor X_f H hL hR_N y)

end ReducedFormulations

/-! ### Section 2.4 & Appendix A — Serial EnKF Equivalence -/

section SerialEnKF

variable {ιm ιp ιN : Type*}

/-- Matrix column identity
$\boldsymbol{\psi}_{j, x} = \frac{1}{N - 1} X^f \widehat{Z}^\top \hat{\mathbf{e}}_j$
for the $j$-th serial cross-covariance column. -/
theorem serialCrossCovCol_eq_mul_obsAnomaly [Fintype ιN] (X_f : Matrix ιm ιN ℝ)
    (Z : Matrix ιp ιN ℝ) (j : ιp) :
    serialCrossCovCol X_f Z j =
      fun r ↦ ((Fintype.card ιN : ℝ) - 1)⁻¹ * (X_f * (obsAnomaly Z)ᵀ) r j := by
  ext r
  have hcross : serialCrossCovCol X_f Z j r = crossCov X_f Z r j := by
    rw [serialCrossCovCol_apply, crossCov_apply]
  rw [hcross, crossCov_eq_mul_obsAnomaly, Matrix.smul_apply, smul_eq_mul]

/-- Diagonal identity
$\mathrm{diag}(\widehat{Z}\widehat{Z}^\top + R_N) =
\mathrm{diag}\bigl((N - 1)\psi_{j, z}\bigr)$ for $N \ge 2$. -/
theorem diag_obsAnomaly_mul_transpose_add_scaledObsCov [Fintype ιN] [DecidableEq ιp]
    (hN : 2 ≤ Fintype.card ιN) (Z : Matrix ιp ιN ℝ) (R : Matrix ιp ιp ℝ) :
    diagPart (obsAnomaly Z * (obsAnomaly Z)ᵀ + scaledObsCov ιN R) =
      Matrix.diagonal fun j ↦ ((Fintype.card ιN : ℝ) - 1) * serialAutoCovDiag Z R j := by
  have hc : (Fintype.card ιN : ℝ) - 1 ≠ 0 := (card_sub_one_pos hN).ne'
  rw [diagPart_def]
  congr 1
  ext j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, obsAnomaly_apply,
    scaledObsCov_apply, serialAutoCovDiag_apply]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sq (Z j i - ensembleMean Z j)).symm

/-- Equivalence of the serial EnKF update `EnKF.senkfAnalysis` and its matrix form
`EnKF.senkfMatrixAnalysis` when $N \ge 2$ and every serial innovation variance $\psi_{j, z}$ is
nonzero. -/
theorem senkfAnalysis_eq_senkfMatrixAnalysis [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hdiag : ∀ j : ιp, serialAutoCovDiag (H * X_f) R j ≠ 0)
    (y : ιp → ℝ) :
    senkfAnalysis X_f H R y = senkfMatrixAnalysis X_f H R y := by
  let Z := H * X_f
  let c : ℝ := (Fintype.card ιN : ℝ) - 1
  have hc : c ≠ 0 := (card_sub_one_pos hN).ne'
  let d : ιp → ℝ := fun j ↦ c * serialAutoCovDiag Z R j
  have hd_unit : IsUnit d := Pi.isUnit_iff.mpr fun j ↦ (mul_ne_zero hc (hdiag j)).isUnit
  have hdiag_inv :
      (diagPart (obsAnomaly Z * (obsAnomaly Z)ᵀ + scaledObsCov ιN R))⁻¹ =
        Matrix.diagonal fun j ↦ (c * serialAutoCovDiag Z R j)⁻¹ := by
    rw [diag_obsAnomaly_mul_transpose_add_scaledObsCov hN Z R, Matrix.inv_diagonal]
    obtain ⟨u, hu⟩ := hd_unit
    have hring : Ring.inverse d = fun j ↦ (c * serialAutoCovDiag Z R j)⁻¹ := by
      rw [← hu, Ring.inverse_unit u]
      ext j
      have hmul_j : (u : ιp → ℝ) j * ((u⁻¹ : (ιp → ℝ)ˣ) : ιp → ℝ) j = 1 :=
        congr_fun u.mul_inv j
      rw [hu] at hmul_j
      exact eq_inv_of_mul_eq_one_right hmul_j
    rw [show (fun j ↦ ((Fintype.card ιN : ℝ) - 1) * serialAutoCovDiag Z R j) = d from rfl, hring]
  rw [senkfAnalysis_def, senkfMatrixAnalysis_def]
  change X_f + ∑ j : ιp, Matrix.vecMulVec (senkfGainCol X_f Z R j) (fun i ↦ y j - Z j i) =
    X_f + X_f * (obsAnomaly Z)ᵀ *
      (diagPart (obsAnomaly Z * (obsAnomaly Z)ᵀ + scaledObsCov ιN R))⁻¹ *
      (constCols ιN y - Z)
  rw [hdiag_inv]
  congr 1
  ext r i
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.mul_diagonal, constCols_apply, Matrix.sub_apply,
    senkfGainCol_apply, serialCrossCovCol_eq_mul_obsAnomaly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : serialAutoCovDiag Z R j ≠ 0 := hdiag j
  dsimp only [c]
  field_simp [hc, hj]

/-- Equivalence of `EnKF.senkfAnalysis` and `EnKF.senkfMatrixAnalysis` when $N \ge 2$ and $R$ is
positive definite. -/
theorem senkfAnalysis_eq_senkfMatrixAnalysis_of_posDef [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hR : R.PosDef) (y : ιp → ℝ) :
    senkfAnalysis X_f H R y = senkfMatrixAnalysis X_f H R y := by
  have hdiag : ∀ j : ιp, serialAutoCovDiag (H * X_f) R j ≠ 0 := fun j ↦ by
    have hnonneg : 0 ≤ ((Fintype.card ιN : ℝ) - 1)⁻¹ *
        ∑ i : ιN, ((H * X_f) j i - ensembleMean (H * X_f) j) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (card_sub_one_pos hN).le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [serialAutoCovDiag_apply]
    exact (add_pos_of_nonneg_of_pos hnonneg hR.diag_pos).ne'
  exact senkfAnalysis_eq_senkfMatrixAnalysis hN X_f H R hdiag y

end SerialEnKF

/-! ### Section 6 — Benchmark Covariance Positivity -/

section BenchmarkModels

/-- Symmetry of the rank-one perturbed observation covariance
$R = (\rho + \sigma^2) I + \rho \mathbf{1}\mathbf{1}^\top$. -/
theorem isSymm_rankOnePerturbedCov (p : ℕ) (σSq ρ : ℝ) :
    (rankOnePerturbedCov p σSq ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, rankOnePerturbedCov_apply, eq_comm]

/-- Positive definiteness of the rank-one perturbed observation covariance
$R = (\rho + \sigma^2) I + \rho \mathbf{1}\mathbf{1}^\top$ when $\sigma^2 > 0$ and
$\rho \ge 0$. -/
theorem posDef_rankOnePerturbedCov (p : ℕ) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : 0 ≤ ρ) :
    (rankOnePerturbedCov p σSq ρ).PosDef := by
  rw [rankOnePerturbedCov_def]
  have h1 : ((ρ + σSq) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by linarith)
  have hones : (Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)).PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin p ↦ (1 : ℝ)) using 1
    ext i j
    simp [Matrix.vecMulVec_apply]
  exact h1.add_posSemidef (hones.smul hρ)

/-- Symmetry of the tridiagonal Toeplitz covariance matrix with diagonal $\sigma^2$ and
sub- and superdiagonal $\sigma^2 \rho$. -/
theorem isSymm_tridiagToeplitz (p : ℕ) (σ ρ : ℝ) : (tridiagToeplitz p σ ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagToeplitz_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, Ne.symm hij, ↓reduceIte, or_comm]

/-- Positive definiteness of the tridiagonal Toeplitz covariance matrix with diagonal $\sigma^2$
and sub- and superdiagonal $\sigma^2 \rho$ when $\sigma \ne 0$ and $|\rho| < 1 / 2$. -/
theorem posDef_tridiagToeplitz (p : ℕ) {σ ρ : ℝ} (hσ : σ ≠ 0) (hρ : |ρ| < 1 / 2) :
    (tridiagToeplitz p σ ρ).PosDef := by
  have hH : (tridiagToeplitz p σ ρ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiagToeplitz p σ ρ)
  have hdiag : ∀ i : Fin p, 0 ≤ RCLike.re (tridiagToeplitz p σ ρ i i) := fun i ↦ by
    simp [tridiagToeplitz_apply, sq_nonneg]
  have hdom : (tridiagToeplitz p σ ρ).IsStrictlyRowDiagDominant := fun i ↦ by
    let S : Finset (Fin p) :=
      (Finset.univ.erase i).filter fun j : Fin p ↦
        (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    have hcard : S.card ≤ 2 := by
      have himg : S.image Fin.val ⊆ {i.val + 1, i.val - 1} := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with h | h
        · simp [← h]
        · have hjval : j.val = i.val - 1 := by omega
          simp [hjval]
      calc
        S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ ({i.val + 1, i.val - 1} : Finset ℕ).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    have hoff : (tridiagToeplitz p σ ρ).offDiagRowSum i ≤ 2 * (σ ^ 2 * |ρ|) := by
      rw [Matrix.offDiagRowSum_def, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
        (fun j : Fin p ↦ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))]
      have hzero : (∑ j ∈ (Finset.univ.erase i).filter
          (fun j : Fin p ↦ ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))),
          ‖tridiagToeplitz p σ ρ i j‖) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1).symm
        have hcond := (Finset.mem_filter.mp hj).2
        simp [tridiagToeplitz_apply, hne, hcond]
      have hterm : (∑ j ∈ S, ‖tridiagToeplitz p σ ρ i j‖) = (S.card : ℝ) * (σ ^ 2 * |ρ|) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1).symm
        have hcond := (Finset.mem_filter.mp hj).2
        simp [tridiagToeplitz_apply, hne, hcond, Real.norm_eq_abs]
      rw [hzero, add_zero]
      change (∑ j ∈ S, ‖tridiagToeplitz p σ ρ i j‖) ≤ 2 * (σ ^ 2 * |ρ|)
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (sq_nonneg σ) (abs_nonneg ρ))
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hstrict : 2 * (σ ^ 2 * |ρ|) < ‖tridiagToeplitz p σ ρ i i‖ := by
      simp only [tridiagToeplitz_apply, ite_true, Real.norm_eq_abs, abs_of_nonneg hσ2.le]
      nlinarith
    exact hoff.trans_lt hstrict
  exact hH.posDef_of_isStrictlyRowDiagDominant hdiag hdom

end BenchmarkModels

end Papers.arxiv_2606_19224.EnKF

end
