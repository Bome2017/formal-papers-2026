module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Jaap Eising, Florian Dörfler,
   "Soft projections for robust data-driven control", arXiv:2604.00900 (v1),
   https://arxiv.org/abs/2604.00900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2604_00900.Preliminaries
public import Papers.arxiv_2604_00900.SpectralHelpers

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Soft Projections and Approximation Error Bounds

This module formalizes Section III and the Appendix of András Sasfi, Jaap Eising, and
Florian Dörfler, *Soft projections for robust data-driven control* (`arXiv:2604.00900v1`):

1. **Section III — Weighted and unweighted soft projectors (Equations (5) and (6))**:
   the weighted soft projector $\tilde{P}_H^W := H (H^\top W H + \delta I)^{-1} H^\top$ and
   unweighted soft projector $\tilde{P}_H := \tilde{P}_H^I = H (H^\top H + \delta I)^{-1} H^\top$,
   their symmetry and positive semidefiniteness, and the matrix-inversion-lemma covariance
   representation (Equation (6))
   $$\tilde{P}_H^W = W^{-1} - \left(\frac{1}{\delta} W H H^\top W + W\right)^{-1}.$$
2. **Zero-regularization limit and singular-value spectral filtering (Section III, lines 263–271)**:
   convergence of both the weighted soft projector
   $\tilde{P}_H^W \to H (W^{1/2} H)^\dagger W^{-1/2}$ (recovering $P_B^W$ and
   $w^\star_{\mathcal{B}}$ in the noise-free persistently exciting case $H = B S$) and the
   unweighted soft projector $\tilde{P}_H \to H H^\dagger = P_H$ as $\delta \to 0^+$, and the
   spectral filtering identity showing that any eigenvector $v$ of $H H^\top$ with eigenvalue
   $\sigma_i^2$ is an eigenvector of $\tilde{P}_H$ with eigenvalue
   $0 \le \frac{\sigma_i^2}{\sigma_i^2 + \delta} < 1$.
3. **Remark 1 (`rmk:DeePC_explicit_sol`, lines 274–286)**:
   expression of the unconstrained DeePC trajectory as $w^\star_{\mathrm{DeePC}} = \tilde{P}_H^W W
   w_0$ at $\delta = \lambda_g$, and both the general $W$-weighted projected 2-norm regularizer
   soft projector $\hat{P}_H^W = H \left(H^\top W H + \delta (I - P_Z)\right)^{-1} H^\top$ and
   its unweighted specialization $\hat{P}_H = \hat{P}_H^I$, with proofs of invertibility
   ($H^\top W H + \delta (I - P_Z) \succ 0$), zero-shrinkage on $\mathrm{col}(Z)$, and
   unique optimality whenever $W \succ 0$ and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$.
4. **Section III.A & Appendix — Approximation error bounds (Theorem 1, Corollary 1, Remark 2)**:
   - **Theorem 1** (`thm:bound`, lines 294–303 & Appendix lines 574–594): for $H = B S + E$ with
     orthonormal $B^\top B = I$, $W \succ 0$, and $\delta > 0$,
     $$\|\tilde{P}_H^W - P_B^W\|_2 \le \gamma(\delta) :=
       \kappa(W) \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(W^{1/2} H) + \delta}
       + \frac{\delta \|W^{-1}\|_2}{\sigma_{\min}(B^\top W B S S^\top) + \delta}.$$
   - **Corollary 1** (lines 312–320): trajectory approximation bound
     $\|w^\star_{\mathrm{DeePC}} - w^\star_{\mathcal{B}}\|_2 \le \gamma(\delta) \|W w_0\|_2$.
   - **Remark 2** (`rmk:unweighted_bound`, lines 323–335): unweighted error bound (Equation (7))
     $$\|\tilde{P}_H - P_B\|_2 \le \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(H) + \delta}
       + \frac{\delta}{\sigma_{\min}^2(S) + \delta}$$
     and consistency/smoothness as $\|E\|_2 \to 0$ and $\delta \to 0^+$ (for both general $W$ and
     $W = I$).

## Main declarations

- `Papers.arxiv_2604_00900.weightedSoftProj`, `Papers.arxiv_2604_00900.softProj`
- `Papers.arxiv_2604_00900.weightedSoftProj_eq_inv_sub_inv`,
  `Papers.arxiv_2604_00900.softProj_eq_one_sub_inv`,
  `Papers.arxiv_2604_00900.one_sub_softProj_eq_smul_inv`
- `Papers.arxiv_2604_00900.tendsto_weightedSoftProj_nhdsWithin_zero`,
  `Papers.arxiv_2604_00900.tendsto_weightedSoftProj_mul_nhdsWithin_zero_weightedProj`,
  `Papers.arxiv_2604_00900.tendsto_softProj_nhdsWithin_zero`,
  `Papers.arxiv_2604_00900.softProj_mulVec_of_mul_transpose_mulVec_eq`
- `Papers.arxiv_2604_00900.weightedProjectedSoftProj`,
  `Papers.arxiv_2604_00900.projectedSoftProj`,
  `Papers.arxiv_2604_00900.posDef_transpose_mul_weight_mul_self_add_smul_orthComplProj`,
  `Papers.arxiv_2604_00900.weightedProjectedSoftProj_mul_weight_mulVec_mulVec_of_mem_col`,
  `Papers.arxiv_2604_00900.isMinOn_weightedProjectedDeePCObjective_iff`
- `Papers.arxiv_2604_00900.softProjErrorBound`,
  `Papers.arxiv_2604_00900.unweightedSoftProjErrorBound`
- `Papers.arxiv_2604_00900.norm_weightedSoftProj_mul_sub_weightedProj_le`,
  `Papers.arxiv_2604_00900.norm_weightedSoftProj_sub_weightedSoftProj_mul_le`,
  `Papers.arxiv_2604_00900.thm_bound`,
  `Papers.arxiv_2604_00900.cor_deePC_traj_error_bound`,
  `Papers.arxiv_2604_00900.rmk_unweighted_bound`
-/

public section

namespace Papers.arxiv_2604_00900

open Matrix Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder Topology

/-! ### Section III: Weighted and Unweighted Soft Projectors -/

section SoftProjectorDefs

variable {n D k : Type*} [Fintype n] [DecidableEq n]
  [Fintype D] [DecidableEq D] [Fintype k] [DecidableEq k]

/-- The $W$-weighted soft projector $\tilde{P}_H^W := H (H^\top W H + \delta I)^{-1} H^\top$
with regularization parameter $\delta$ (Section III, Equation (5), line 249). -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedSoftProj (H : Matrix n D ℝ) (W : Matrix n n ℝ) (delta : ℝ) :
    Matrix n n ℝ :=
  H * (Hᵀ * W * H + delta • 1)⁻¹ * Hᵀ

omit [DecidableEq n] in
/-- Definitional expansion of `weightedSoftProj`. -/
theorem weightedSoftProj_def (H : Matrix n D ℝ) (W : Matrix n n ℝ) (delta : ℝ) :
    weightedSoftProj H W delta = H * (Hᵀ * W * H + delta • 1)⁻¹ * Hᵀ := rfl

/-- The unweighted soft projector $\tilde{P}_H := \tilde{P}_H^I = H (H^\top H + \delta I)^{-1}
H^\top$ (Section III, line 252). -/
@[expose, nolint defsWithUnderscore]
noncomputable def softProj (H : Matrix n D ℝ) (delta : ℝ) : Matrix n n ℝ :=
  weightedSoftProj H 1 delta

/-- Definitional expansion of `softProj`. -/
theorem softProj_def (H : Matrix n D ℝ) (delta : ℝ) :
    softProj H delta = weightedSoftProj H 1 delta := rfl

/-- Explicit matrix formula for `softProj`: $\tilde{P}_H = H (H^\top H + \delta I)^{-1} H^\top$. -/
theorem softProj_eq (H : Matrix n D ℝ) (delta : ℝ) :
    softProj H delta = H * (Hᵀ * H + delta • 1)⁻¹ * Hᵀ := by
  simp [softProj_def, weightedSoftProj_def]

/-- Connection to `Matrix.tikhonovMatrix`: $\tilde{P}_H = H \cdot \mathrm{tikhonovMatrix}(H,
\delta)$. -/
theorem softProj_eq_mul_tikhonovMatrix (H : Matrix n D ℝ) (delta : ℝ) :
    softProj H delta = H * H.tikhonovMatrix delta := by
  simp [softProj_eq, Matrix.tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

omit [DecidableEq n] in
/-- The weighted soft projector of the zero data matrix is zero. -/
@[simp, grind =]
theorem weightedSoftProj_zero (W : Matrix n n ℝ) (delta : ℝ) :
    weightedSoftProj (0 : Matrix n D ℝ) W delta = 0 := by
  simp [weightedSoftProj_def]

/-- The unweighted soft projector of the zero data matrix is zero. -/
@[simp, grind =]
theorem softProj_zero (delta : ℝ) :
    softProj (0 : Matrix n D ℝ) delta = 0 := by
  simp [softProj_def]

omit [DecidableEq n] in
/-- When `W` is symmetric, the weighted soft projector $\tilde{P}_H^W$ is symmetric. -/
theorem transpose_weightedSoftProj (H : Matrix n D ℝ) {W : Matrix n n ℝ} (hW : W.IsSymm)
    (delta : ℝ) : (weightedSoftProj H W delta)ᵀ = weightedSoftProj H W delta := by
  have hM : (Hᵀ * W * H + delta • (1 : Matrix D D ℝ)).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hW.eq,
      Matrix.mul_assoc, transpose_smul, transpose_one]
  calc (weightedSoftProj H W delta)ᵀ
      = H * ((Hᵀ * W * H + delta • 1)ᵀ)⁻¹ * Hᵀ := by
        simp only [weightedSoftProj_def, transpose_mul, transpose_transpose,
          transpose_nonsing_inv, Matrix.mul_assoc]
    _ = weightedSoftProj H W delta := by rw [hM.eq, weightedSoftProj_def]

omit [DecidableEq n] in
/-- `weightedSoftProj H W delta` is symmetric whenever `W` is symmetric. -/
theorem isSymm_weightedSoftProj (H : Matrix n D ℝ) {W : Matrix n n ℝ} (hW : W.IsSymm)
    (delta : ℝ) : (weightedSoftProj H W delta).IsSymm :=
  transpose_weightedSoftProj H hW delta

/-- Symmetry of the unweighted soft projector: $\tilde{P}_H^\top = \tilde{P}_H$. -/
theorem transpose_softProj (H : Matrix n D ℝ) (delta : ℝ) :
    (softProj H delta)ᵀ = softProj H delta :=
  transpose_weightedSoftProj H isSymm_one delta

/-- `softProj H delta` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_softProj (H : Matrix n D ℝ) (delta : ℝ) :
    (softProj H delta).IsSymm :=
  transpose_softProj H delta

omit [DecidableEq n] in
/-- When $W \succ 0$ and $\delta > 0$, $\tilde{P}_H^W$ is positive semidefinite. -/
theorem posSemidef_weightedSoftProj (H : Matrix n D ℝ) {W : Matrix n n ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) :
    (weightedSoftProj H W delta).PosSemidef := by
  have hPD := posDef_transpose_mul_weight_mul_self_add_smul (H := H) hW hdelta
  simpa only [weightedSoftProj_def, conjTranspose_eq_transpose_of_trivial] using
    hPD.inv.posSemidef.mul_mul_conjTranspose_same H

/-- When $\delta > 0$, $\tilde{P}_H$ is positive semidefinite. -/
theorem posSemidef_softProj (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    (softProj H delta).PosSemidef :=
  posSemidef_weightedSoftProj H Matrix.PosDef.one hdelta

/-! ### Covariance / Matrix-Inversion Representation (Equation (6)) -/

omit [DecidableEq n] [DecidableEq D] in
/-- For $W \succ 0$ and $\delta > 0$, the covariance pencil
$\frac{1}{\delta} W H H^\top W + W \in \mathbb{R}^{qL \times qL}$ in Equation (6) is symmetric
positive definite. -/
theorem posDef_smul_weight_mul_self_transpose_mul_weight_add (H : Matrix n D ℝ)
    {W : Matrix n n ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta) :
    ((1 / delta) • (W * (H * Hᵀ) * W) + W).PosDef := by
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hfac : W * (H * Hᵀ) * W = (W * H) * (W * H)ᵀ := by
    rw [transpose_mul, hW_symm.eq]; simp only [Matrix.mul_assoc]
  have hPSD : (W * (H * Hᵀ) * W).PosSemidef := by
    rw [hfac, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose (W * H)
  have hPSD_smul : ((1 / delta) • (W * (H * Hᵀ) * W)).PosSemidef :=
    hPSD.smul (div_nonneg zero_le_one hdelta.le)
  exact Matrix.PosDef.posSemidef_add hPSD_smul hW

omit [DecidableEq D] in
/-- For $W \succ 0$ and $\delta > 0$, $\frac{1}{\delta} W H H^\top W + W$ is invertible
(`IsUnit`). -/
theorem isUnit_smul_weight_mul_self_transpose_mul_weight_add (H : Matrix n D ℝ)
    {W : Matrix n n ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta) :
    IsUnit ((1 / delta) • (W * (H * Hᵀ) * W) + W) :=
  (posDef_smul_weight_mul_self_transpose_mul_weight_add H hW hdelta).isUnit

/-- **Matrix-inversion-lemma covariance identity for the weighted soft projector**
(Section III, Equation (6), lines 256–260): for any $W \succ 0$ and $\delta > 0$,
$$\tilde{P}_H^W = W^{-1} - \left(\frac{1}{\delta} W H H^\top W + W\right)^{-1}.$$ -/
theorem weightedSoftProj_eq_inv_sub_inv (H : Matrix n D ℝ) {W : Matrix n n ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) :
    weightedSoftProj H W delta = W⁻¹ - ((1 / delta) • (W * (H * Hᵀ) * W) + W)⁻¹ := by
  set M := Hᵀ * W * H + delta • (1 : Matrix D D ℝ)
  set K := (1 / delta) • (W * (H * Hᵀ) * W) + W
  have hdetM : IsUnit M.det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_weight_mul_self_add_smul hW hdelta)
  have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hdetK : IsUnit K.det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_smul_weight_mul_self_transpose_mul_weight_add H hW hdelta)
  have hkey : Hᵀ * K = (1 / delta) • (M * (Hᵀ * W)) := by
    calc Hᵀ * ((1 / delta) • (W * (H * Hᵀ) * W) + W)
        = (1 / delta) • ((Hᵀ * W * H) * (Hᵀ * W)) + Hᵀ * W := by
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 / delta) • ((Hᵀ * W * H) * (Hᵀ * W)) +
            (1 / delta) • ((delta • (1 : Matrix D D ℝ)) * (Hᵀ * W)) := by
          rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, one_div_mul_cancel hdelta.ne', one_smul]
      _ = (1 / delta) • (M * (Hᵀ * W)) := by
          rw [← smul_add, ← Matrix.add_mul]
  have hprod : W * weightedSoftProj H W delta * K = K - W := by
    calc W * (H * M⁻¹ * Hᵀ) * K
        = W * H * (M⁻¹ * (Hᵀ * K)) := by simp only [Matrix.mul_assoc]
      _ = (1 / delta) • (W * H * ((M⁻¹ * M) * (Hᵀ * W))) := by
          rw [hkey]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 / delta) • (W * (H * Hᵀ) * W) := by
          rw [nonsing_inv_mul M hdetM, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = K - W := (add_sub_cancel_right _ W).symm
  calc weightedSoftProj H W delta
      = W⁻¹ * (W * weightedSoftProj H W delta * K) * K⁻¹ := by
        calc weightedSoftProj H W delta
            = (W⁻¹ * W) * weightedSoftProj H W delta * (K * K⁻¹) := by
              rw [nonsing_inv_mul W hdetW, mul_nonsing_inv K hdetK,
                Matrix.one_mul, Matrix.mul_one]
          _ = W⁻¹ * (W * weightedSoftProj H W delta * K) * K⁻¹ := by
              simp only [Matrix.mul_assoc]
    _ = W⁻¹ * (K - W) * K⁻¹ := by rw [hprod]
    _ = W⁻¹ * (K * K⁻¹) - (W⁻¹ * W) * K⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = W⁻¹ - K⁻¹ := by
        rw [mul_nonsing_inv K hdetK, nonsing_inv_mul W hdetW, Matrix.mul_one, Matrix.one_mul]

/-- Unweighted covariance representation: for $\delta > 0$,
$\tilde{P}_H = I - \left(\frac{1}{\delta} H H^\top + I\right)^{-1}$. -/
theorem softProj_eq_one_sub_inv (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    softProj H delta = 1 - ((1 / delta) • (H * Hᵀ) + 1)⁻¹ := by
  simpa [softProj_def] using weightedSoftProj_eq_inv_sub_inv H Matrix.PosDef.one hdelta

omit [Fintype n] [DecidableEq D] in
/-- For $\delta > 0$, $H H^\top + \delta I \in \mathbb{R}^{qL \times qL}$ is symmetric positive
definite. -/
theorem posDef_mul_transpose_self_add_smul (H : Matrix n D ℝ) {delta : ℝ}
    (hdelta : 0 < delta) :
    (H * Hᵀ + delta • (1 : Matrix n n ℝ)).PosDef := by
  have h1 : (H * Hᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose H
  have h2 : (delta • (1 : Matrix n n ℝ)).PosDef :=
    (Matrix.PosDef.one (n := n) (R := ℝ)).smul hdelta
  exact Matrix.PosDef.posSemidef_add h1 h2

omit [DecidableEq D] in
/-- For $\delta > 0$, $H H^\top + \delta I$ is invertible (`IsUnit`). -/
theorem isUnit_mul_transpose_self_add_smul (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    IsUnit (H * Hᵀ + delta • (1 : Matrix n n ℝ)) :=
  (posDef_mul_transpose_self_add_smul H hdelta).isUnit

/-- Complementary unweighted soft projector formula (used in Section IV, lines 383–388): for
$\delta > 0$,
$$I - \tilde{P}_H = \delta (H H^\top + \delta I)^{-1}.$$ -/
theorem one_sub_softProj_eq_smul_inv (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    1 - softProj H delta = delta • (H * Hᵀ + delta • 1)⁻¹ := by
  have hdet_in : IsUnit (Hᵀ * H + delta • (1 : Matrix D D ℝ)).det := by
    simpa using (isUnit_iff_isUnit_det _).mp
      (isUnit_transpose_mul_weight_mul_self_add_smul (H := H) Matrix.PosDef.one hdelta)
  have hdet_out : IsUnit (H * Hᵀ + delta • (1 : Matrix n n ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_self_add_smul H hdelta)
  have hmul : (H * Hᵀ + delta • 1) * (1 - softProj H delta) = delta • 1 := by
    have hP : (H * Hᵀ + delta • 1) * softProj H delta = H * Hᵀ := by
      rw [softProj_eq]
      calc (H * Hᵀ + delta • 1) * (H * (Hᵀ * H + delta • 1)⁻¹ * Hᵀ)
          = H * ((Hᵀ * H + delta • 1) * (Hᵀ * H + delta • 1)⁻¹) * Hᵀ := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_assoc]
        _ = H * Hᵀ := by rw [mul_nonsing_inv _ hdet_in, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one, hP, add_sub_cancel_left]
  calc 1 - softProj H delta
      = ((H * Hᵀ + delta • 1)⁻¹ * (H * Hᵀ + delta • 1)) * (1 - softProj H delta) := by
        rw [nonsing_inv_mul _ hdet_out, Matrix.one_mul]
    _ = (H * Hᵀ + delta • 1)⁻¹ * ((H * Hᵀ + delta • 1) * (1 - softProj H delta)) := by
        simp only [Matrix.mul_assoc]
    _ = delta • (H * Hᵀ + delta • 1)⁻¹ := by
        rw [hmul, Matrix.mul_smul, Matrix.mul_one]

/-- Scaled complementary soft projector formula (Section IV, lines 383–388): for $\delta > 0$,
$\frac{1}{\delta} (I - \tilde{P}_H) = (H H^\top + \delta I)^{-1}$. -/
theorem inv_smul_one_sub_softProj_eq_inv (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    (1 / delta) • (1 - softProj H delta) = (H * Hᵀ + delta • 1)⁻¹ := by
  rw [one_sub_softProj_eq_smul_inv H hdelta, smul_smul, one_div_mul_cancel hdelta.ne', one_smul]

/-! ### Zero-Regularization Limit and Spectral Filtering -/

/-- **Zero-regularization limit of the soft projector** (Section III, line 263): as
$\delta \to 0^+$, the soft projector $\tilde{P}_H(\delta)$ converges to the orthogonal projector
$H H^\dagger$ (`H * H.pinv`) onto $\mathrm{col}(H)$. -/
theorem tendsto_softProj_nhdsWithin_zero (H : Matrix n D ℝ) :
    Tendsto (fun delta : ℝ ↦ softProj H delta) (𝓝[>] 0) (𝓝 (H * H.pinv)) := by
  simp_rw [softProj_eq_mul_tikhonovMatrix]
  let mulH : Matrix D n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ H * X
      map_add' := fun X Y ↦ Matrix.mul_add H X Y
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul] }
  exact (mulH.continuous_of_finiteDimensional.tendsto _).comp
    H.tendsto_tikhonovMatrix_nhdsWithin_zero

omit [DecidableEq n] [DecidableEq D] in
/-- In the noise-free persistently exciting case $H = B S$ where $B$ has full column rank and $S$
has full row rank (`Function.Surjective S.mulVec`), $(B S)(B S)^\dagger = P_B$ (`orthProj B`). -/
theorem mul_pinv_eq_orthProj_of_surjective {d : Type*} [Fintype d] [DecidableEq d]
    {B : Matrix n d ℝ} {S : Matrix d D ℝ}
    (hB : Function.Injective B.mulVec) (hS : Function.Surjective S.mulVec) :
    (B * S) * (B * S).pinv = orthProj B := by
  classical
  have hrank_B : B.rank = Fintype.card d :=
    (B.isUnit_conjTranspose_mul_self_iff_rank_eq_card).mp
      ((B.isUnit_conjTranspose_mul_self_iff_mulVec_injective).mpr hB)
  have hrank_S : S.rank = Fintype.card d := by
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hS, finrank_top, Module.finrank_pi]
  have hdet_S : IsUnit (S * Sᵀ).det := by
    have h := (S.isUnit_self_mul_conjTranspose_iff_rank_eq_card).mpr hrank_S
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact (isUnit_iff_isUnit_det _).mp h
  have hMP : (B * S).IsMoorePenroseInverse (Sᵀ * (S * Sᵀ)⁻¹ * (Bᵀ * B)⁻¹ * Bᵀ) := by
    have h := Matrix.isMoorePenroseInverse_of_full_rank_mul rfl hrank_B hrank_S
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  rw [(B * S).pinv_eq_iff_isMoorePenroseInverse.mpr hMP]
  calc (B * S) * (Sᵀ * (S * Sᵀ)⁻¹ * (Bᵀ * B)⁻¹ * Bᵀ)
      = B * ((S * Sᵀ) * (S * Sᵀ)⁻¹) * (Bᵀ * B)⁻¹ * Bᵀ := by simp only [Matrix.mul_assoc]
    _ = orthProj B := by rw [mul_nonsing_inv _ hdet_S, Matrix.mul_one, orthProj_def]

/-- **Noise-free recovery of the true behavioral projection** (Section III, line 264): when
$H = B S$ with full-column-rank $B$ and full-row-rank $S$, $\tilde{P}_{B S}(\delta) \to P_B$ as
$\delta \to 0^+$. -/
theorem tendsto_softProj_mul_nhdsWithin_zero_orthProj {d : Type*} [Fintype d] [DecidableEq d]
    {B : Matrix n d ℝ} {S : Matrix d D ℝ}
    (hB : Function.Injective B.mulVec) (hS : Function.Surjective S.mulVec) :
    Tendsto (fun delta : ℝ ↦ softProj (B * S) delta) (𝓝[>] 0) (𝓝 (orthProj B)) := by
  rw [← mul_pinv_eq_orthProj_of_surjective hB hS]
  exact tendsto_softProj_nhdsWithin_zero (B * S)

/-- Connection between `weightedSoftProj` and `Matrix.tikhonovMatrix` via $W^{1/2}$:
for any $W \succ 0$, $\tilde{P}_H^W(\delta) = H \, \mathrm{tikhonovMatrix}(W^{1/2} H, \delta) \,
W^{-1/2}$. -/
theorem weightedSoftProj_eq_mul_tikhonovMatrix_mul_inv (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    (hW : W.PosDef) (delta : ℝ) :
    weightedSoftProj H W delta =
      H * (CFC.sqrt W * H).tikhonovMatrix delta * (CFC.sqrt W)⁻¹ := by
  have hS_sq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hS_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq]
  have hS_det : IsUnit (CFC.sqrt W).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpos := hW.det_pos
    rw [← hS_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [Matrix.tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial, transpose_mul, hS_symm,
    weightedSoftProj_def]
  have hgram : Hᵀ * CFC.sqrt W * (CFC.sqrt W * H) = Hᵀ * W * H := by
    calc Hᵀ * CFC.sqrt W * (CFC.sqrt W * H)
        = Hᵀ * (CFC.sqrt W * CFC.sqrt W) * H := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * W * H := by rw [hS_sq]
  calc H * (Hᵀ * W * H + delta • 1)⁻¹ * Hᵀ
      = H * (Hᵀ * W * H + delta • 1)⁻¹ * (Hᵀ * (CFC.sqrt W * (CFC.sqrt W)⁻¹)) := by
        rw [mul_nonsing_inv _ hS_det, Matrix.mul_one]
    _ = H * ((Hᵀ * CFC.sqrt W * (CFC.sqrt W * H) + delta • 1)⁻¹ * (Hᵀ * CFC.sqrt W)) *
          (CFC.sqrt W)⁻¹ := by
        rw [hgram]; simp only [Matrix.mul_assoc]

/-- **Zero-regularization limit of the weighted soft projector**: for any $W \succ 0$, as
$\delta \to 0^+$, $\tilde{P}_H^W(\delta)$ converges to
$H (W^{1/2} H)^\dagger W^{-1/2}$. -/
theorem tendsto_weightedSoftProj_nhdsWithin_zero (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    (hW : W.PosDef) :
    Tendsto (fun delta : ℝ ↦ weightedSoftProj H W delta) (𝓝[>] 0)
      (𝓝 (H * (CFC.sqrt W * H).pinv * (CFC.sqrt W)⁻¹)) := by
  simp_rw [weightedSoftProj_eq_mul_tikhonovMatrix_mul_inv H hW]
  let f : Matrix D n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ H * X * (CFC.sqrt W)⁻¹
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  exact (f.continuous_of_finiteDimensional.tendsto _).comp
    (CFC.sqrt W * H).tendsto_tikhonovMatrix_nhdsWithin_zero

omit [DecidableEq D] in
/-- In the noise-free persistently exciting case $H = B S$ with $W \succ 0$, full-column-rank $B$,
and full-row-rank $S$, $H (W^{1/2} H)^\dagger W^{-1/2} = P_B^W$ (`weightedProj B W`). -/
theorem mul_cfcSqrt_mul_pinv_mul_inv_eq_weightedProj_of_surjective {d : Type*} [Fintype d]
    [DecidableEq d] {W : Matrix n n ℝ} {B : Matrix n d ℝ} {S : Matrix d D ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) (hS : Function.Surjective S.mulVec) :
    (B * S) * (CFC.sqrt W * (B * S)).pinv * (CFC.sqrt W)⁻¹ = weightedProj B W := by
  classical
  have hQ_sq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hQ_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq]
  have hQ_det : IsUnit (CFC.sqrt W).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpos := hW.det_pos
    rw [← hQ_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let B' := CFC.sqrt W * B
  have hB'_inj : Function.Injective B'.mulVec := by
    intro x y hxy
    apply hB
    have h := congrArg ((CFC.sqrt W)⁻¹ *ᵥ ·) hxy
    calc B *ᵥ x = ((CFC.sqrt W)⁻¹ * CFC.sqrt W * B) *ᵥ x := by
          rw [nonsing_inv_mul _ hQ_det, Matrix.one_mul]
      _ = (CFC.sqrt W)⁻¹ *ᵥ (B' *ᵥ x) := by
          simp only [B', ← mulVec_mulVec, Matrix.mul_assoc]
      _ = (CFC.sqrt W)⁻¹ *ᵥ (B' *ᵥ y) := by rw [hxy]
      _ = ((CFC.sqrt W)⁻¹ * CFC.sqrt W * B) *ᵥ y := by
          simp only [B', ← mulVec_mulVec, Matrix.mul_assoc]
      _ = B *ᵥ y := by rw [nonsing_inv_mul _ hQ_det, Matrix.one_mul]
  have hrank_B' : B'.rank = Fintype.card d :=
    (B'.isUnit_conjTranspose_mul_self_iff_rank_eq_card).mp
      ((B'.isUnit_conjTranspose_mul_self_iff_mulVec_injective).mpr hB'_inj)
  have hrank_S : S.rank = Fintype.card d := by
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hS, finrank_top, Module.finrank_pi]
  have hdet_S : IsUnit (S * Sᵀ).det := by
    have h := (S.isUnit_self_mul_conjTranspose_iff_rank_eq_card).mpr hrank_S
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact (isUnit_iff_isUnit_det _).mp h
  have hMP : (CFC.sqrt W * (B * S)).IsMoorePenroseInverse
      (Sᵀ * (S * Sᵀ)⁻¹ * (B'ᵀ * B')⁻¹ * B'ᵀ) := by
    have h := Matrix.isMoorePenroseInverse_of_full_rank_mul
      (show CFC.sqrt W * (B * S) = B' * S by simp only [B', Matrix.mul_assoc])
      hrank_B' hrank_S
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  have hB'tB' : B'ᵀ * B' = Bᵀ * W * B := by
    dsimp only [B']
    rw [transpose_mul, hQ_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt W), hQ_sq,
      ← Matrix.mul_assoc]
  rw [(CFC.sqrt W * (B * S)).pinv_eq_iff_isMoorePenroseInverse.mpr hMP]
  calc (B * S) * (Sᵀ * (S * Sᵀ)⁻¹ * (B'ᵀ * B')⁻¹ * B'ᵀ) * (CFC.sqrt W)⁻¹
      = B * ((S * Sᵀ) * (S * Sᵀ)⁻¹) * (Bᵀ * W * B)⁻¹ *
          (Bᵀ * (CFC.sqrt W * (CFC.sqrt W)⁻¹)) := by
        rw [hB'tB']
        simp only [B', transpose_mul, hQ_symm, Matrix.mul_assoc]
    _ = weightedProj B W := by
        rw [mul_nonsing_inv _ hdet_S, Matrix.mul_one, mul_nonsing_inv _ hQ_det, Matrix.mul_one,
          weightedProj_def]

omit [DecidableEq n] in
/-- **Noise-free recovery of the weighted behavioral projection**: when $H = B S$ with $W \succ 0$,
full-column-rank $B$, and full-row-rank $S$, $\tilde{P}_{B S}^W(\delta) \to P_B^W$ as
$\delta \to 0^+$. -/
theorem tendsto_weightedSoftProj_mul_nhdsWithin_zero_weightedProj {d : Type*} [Fintype d]
    [DecidableEq d] {W : Matrix n n ℝ} {B : Matrix n d ℝ} {S : Matrix d D ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) (hS : Function.Surjective S.mulVec) :
    Tendsto (fun delta : ℝ ↦ weightedSoftProj (B * S) W delta) (𝓝[>] 0)
      (𝓝 (weightedProj B W)) := by
  classical
  rw [← mul_cfcSqrt_mul_pinv_mul_inv_eq_weightedProj_of_surjective hW hB hS]
  exact tendsto_weightedSoftProj_nhdsWithin_zero (B * S) hW

omit [DecidableEq n] in
/-- **Noise-free consistency of unconstrained DeePC trajectories**: when $H = B S$ with
$W \succ 0$, full-column-rank $B$, and full-row-rank $S$,
$w^\star_{\mathrm{DeePC}}(\delta) \to w^\star_{\mathcal{B}}$ as $\delta \to 0^+$. -/
theorem tendsto_deePCOptTraj_mul_nhdsWithin_zero_behavioralOptTraj {d : Type*} [Fintype d]
    [DecidableEq d] {W : Matrix n n ℝ} {B : Matrix n d ℝ} {S : Matrix d D ℝ}
    (hW : W.PosDef) (hB : Function.Injective B.mulVec) (hS : Function.Surjective S.mulVec)
    (w₀ : n → ℝ) :
    Tendsto (fun delta : ℝ ↦ deePCOptTraj (B * S) W w₀ delta) (𝓝[>] 0)
      (𝓝 (behavioralOptTraj B W w₀)) := by
  classical
  have hdef : ∀ delta : ℝ, deePCOptTraj (B * S) W w₀ delta =
      (weightedSoftProj (B * S) W delta * W) *ᵥ w₀ := fun _ ↦ rfl
  simp_rw [hdef]
  let f : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun P ↦ (P * W) *ᵥ w₀
      map_add' := fun P Q ↦ by simp only [Matrix.add_mul, add_mulVec]
      map_smul' := fun c P ↦ by simp only [Matrix.smul_mul, smul_mulVec, RingHom.id_apply] }
  exact (f.continuous_of_finiteDimensional.tendsto _).comp
    (tendsto_weightedSoftProj_mul_nhdsWithin_zero_weightedProj hW hB hS)

/-- **Singular-value spectral filtering of the soft projector** (Section III, lines 266–270):
if $v \in \mathbb{R}^{qL}$ is an eigenvector of $H H^\top$ with eigenvalue $\sigma^2$
(corresponding to singular value $\sigma$ of $H$), then for any $\delta > 0$, $v$ is an
eigenvector of $\tilde{P}_H$ with eigenvalue $\frac{\sigma^2}{\sigma^2 + \delta} \in [0, 1)$. -/
theorem softProj_mulVec_of_mul_transpose_mulVec_eq (H : Matrix n D ℝ) {v : n → ℝ}
    {sigma delta : ℝ} (hdelta : 0 < delta)
    (heig : (H * Hᵀ) *ᵥ v = (sigma ^ 2) • v) :
    softProj H delta *ᵥ v = (sigma ^ 2 / (sigma ^ 2 + delta)) • v ∧
      0 ≤ sigma ^ 2 / (sigma ^ 2 + delta) ∧
      sigma ^ 2 / (sigma ^ 2 + delta) < 1 := by
  have hdenom_pos : 0 < sigma ^ 2 + delta := by positivity
  have h1 : (H * Hᵀ + delta • 1) *ᵥ v = (sigma ^ 2 + delta) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, ← add_smul]
  have hdet : IsUnit (H * Hᵀ + delta • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_self_add_smul H hdelta)
  have hinv_v : (H * Hᵀ + delta • 1)⁻¹ *ᵥ v = (sigma ^ 2 + delta)⁻¹ • v := by
    have h2 : (H * Hᵀ + delta • 1)⁻¹ *ᵥ ((H * Hᵀ + delta • 1) *ᵥ v) =
        (H * Hᵀ + delta • 1)⁻¹ *ᵥ ((sigma ^ 2 + delta) • v) := congrArg _ h1
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul] at h2
    have h3 := congrArg ((sigma ^ 2 + delta)⁻¹ • ·) h2
    simpa [smul_smul, inv_mul_cancel₀ hdenom_pos.ne'] using h3.symm
  have hPv : softProj H delta *ᵥ v = (sigma ^ 2 / (sigma ^ 2 + delta)) • v := by
    have hsub := congrArg (· *ᵥ v) (one_sub_softProj_eq_smul_inv H hdelta)
    rw [sub_mulVec, one_mulVec, smul_mulVec, hinv_v, smul_smul] at hsub
    calc softProj H delta *ᵥ v
        = (1 : ℝ) • v - (v - softProj H delta *ᵥ v) := by rw [one_smul, sub_sub_cancel]
      _ = (1 : ℝ) • v - (delta * (sigma ^ 2 + delta)⁻¹) • v := by rw [hsub]
      _ = (1 - delta * (sigma ^ 2 + delta)⁻¹) • v := (sub_smul _ _ _).symm
      _ = (sigma ^ 2 / (sigma ^ 2 + delta)) • v := by
          congr 1
          field_simp [hdenom_pos.ne']
          ring
  refine ⟨hPv, div_nonneg (sq_nonneg sigma) hdenom_pos.le, ?_⟩
  rw [div_lt_one hdenom_pos]
  linarith

/-! ### Remark 1: Explicit DeePC Solution and Projected 2-Norm Regularizer Soft Projector -/

omit [DecidableEq n] in
/-- **Remark 1 (`rmk:DeePC_explicit_sol`, lines 276–278)**:
the unconstrained DeePC optimal trajectory from Lemma 1 equals
$w^\star_{\mathrm{DeePC}} = \tilde{P}_H^W W w_0$ with $\delta = \lambda_g$. -/
theorem deePCOptTraj_eq_weightedSoftProj_mul_weight_mulVec (H : Matrix n D ℝ)
    (W : Matrix n n ℝ) (w₀ : n → ℝ) (delta : ℝ) :
    deePCOptTraj H W w₀ delta = (weightedSoftProj H W delta * W) *ᵥ w₀ := rfl

/-- The $W$-weighted projected 2-norm soft projector
$\hat{P}_H^W = H \left(H^\top W H + \delta (I - P_Z)\right)^{-1} H^\top$
associated with the projected 2-norm regularizer $\|(I - P_Z) g\|_2^2$ in Problem (4), where
$Z = [Z_{\mathrm{p}}^\top\ U_{\mathrm{f}}^\top]$ (**Remark 1**, lines 279–284). -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedProjectedSoftProj (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (Z : Matrix D k ℝ) (delta : ℝ) : Matrix n n ℝ :=
  H * (Hᵀ * W * H + delta • orthComplProj Z)⁻¹ * Hᵀ

omit [DecidableEq n] in
/-- Definitional expansion of `weightedProjectedSoftProj`. -/
theorem weightedProjectedSoftProj_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (Z : Matrix D k ℝ) (delta : ℝ) :
    weightedProjectedSoftProj H W Z delta =
      H * (Hᵀ * W * H + delta • orthComplProj Z)⁻¹ * Hᵀ := rfl

/-- The unweighted soft projector
$\hat{P}_H = H \left(H^\top H + \delta (I - P_Z)\right)^{-1} H^\top$
associated with the projected 2-norm regularizer $\|(I - P_Z) g\|_2^2$ where
$Z = [Z_{\mathrm{p}}^\top\ U_{\mathrm{f}}^\top]$ (**Remark 1**, lines 280–282). -/
@[expose, nolint defsWithUnderscore]
noncomputable def projectedSoftProj (H : Matrix n D ℝ) (Z : Matrix D k ℝ) (delta : ℝ) :
    Matrix n n ℝ :=
  H * (Hᵀ * H + delta • orthComplProj Z)⁻¹ * Hᵀ

omit [DecidableEq n] in
/-- Definitional expansion of `projectedSoftProj`. -/
theorem projectedSoftProj_def (H : Matrix n D ℝ) (Z : Matrix D k ℝ) (delta : ℝ) :
    projectedSoftProj H Z delta = H * (Hᵀ * H + delta • orthComplProj Z)⁻¹ * Hᵀ := rfl

/-- At $W = I$, `weightedProjectedSoftProj H 1 Z delta` reduces to `projectedSoftProj H Z delta`. -/
@[simp, grind =]
theorem weightedProjectedSoftProj_one (H : Matrix n D ℝ) (Z : Matrix D k ℝ) (delta : ℝ) :
    weightedProjectedSoftProj H 1 Z delta = projectedSoftProj H Z delta := by
  simp [weightedProjectedSoftProj_def, projectedSoftProj_def]

omit [DecidableEq n] in
/-- When `W` is symmetric, the $W$-weighted projected soft projector $\hat{P}_H^W$ is symmetric. -/
theorem transpose_weightedProjectedSoftProj (H : Matrix n D ℝ) {W : Matrix n n ℝ} (hW : W.IsSymm)
    (Z : Matrix D k ℝ) (delta : ℝ) :
    (weightedProjectedSoftProj H W Z delta)ᵀ = weightedProjectedSoftProj H W Z delta := by
  have hM : (Hᵀ * W * H + delta • orthComplProj Z).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hW.eq,
      Matrix.mul_assoc, transpose_smul, transpose_orthComplProj]
  calc (weightedProjectedSoftProj H W Z delta)ᵀ
      = H * ((Hᵀ * W * H + delta • orthComplProj Z)ᵀ)⁻¹ * Hᵀ := by
        simp only [weightedProjectedSoftProj_def, transpose_mul, transpose_transpose,
          transpose_nonsing_inv, Matrix.mul_assoc]
    _ = weightedProjectedSoftProj H W Z delta := by rw [hM.eq, weightedProjectedSoftProj_def]

omit [DecidableEq n] in
/-- **Weighted invertibility and positive definiteness in Remark 1 (lines 279–283)**:
if $W \succ 0$, $\delta > 0$, $Z$ has full column rank, and
$\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$, then
$H^\top W H + \delta (I - P_Z)$ is symmetric positive definite. -/
theorem posDef_transpose_mul_weight_mul_self_add_smul_orthComplProj {H : Matrix n D ℝ}
    {W : Matrix n n ℝ} {Z : Matrix D k ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta)
    (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    (Hᵀ * W * H + delta • orthComplProj Z).PosDef := by
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hsymm : (Hᵀ * W * H + delta • orthComplProj Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_mul, transpose_transpose, hW_symm.eq, Matrix.mul_assoc, transpose_smul,
      transpose_orthComplProj]
  have hP_idem : orthComplProj Z * orthComplProj Z = orthComplProj Z :=
    orthComplProj_mul_orthComplProj hZ
  have hP_symm : (orthComplProj Z)ᵀ = orthComplProj Z := transpose_orthComplProj Z
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun g hg ↦ ?_⟩
  rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : g ⬝ᵥ (Hᵀ * W * H) *ᵥ g = weightedNormSq W (H *ᵥ g) := by
    calc g ⬝ᵥ (Hᵀ * W * H) *ᵥ g
        = g ⬝ᵥ (Hᵀ *ᵥ (W *ᵥ (H *ᵥ g))) := by simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      _ = (g ᵥ* Hᵀ) ⬝ᵥ (W *ᵥ (H *ᵥ g)) := dotProduct_mulVec g Hᵀ _
      _ = (H *ᵥ g) ⬝ᵥ (W *ᵥ (H *ᵥ g)) := by rw [← mulVec_transpose, transpose_transpose]
      _ = weightedNormSq W (H *ᵥ g) := (weightedNormSq_def W (H *ᵥ g)).symm
  have h2 : g ⬝ᵥ orthComplProj Z *ᵥ g = vecL2NormSq (orthComplProj Z *ᵥ g) := by
    calc g ⬝ᵥ orthComplProj Z *ᵥ g
        = g ⬝ᵥ ((orthComplProj Z)ᵀ * orthComplProj Z) *ᵥ g := by rw [hP_symm, hP_idem]
      _ = vecL2NormSq (orthComplProj Z *ᵥ g) :=
          dotProduct_transpose_mul_self_mulVec (orthComplProj Z) g
  rw [h1, h2]
  have hnn1 : 0 ≤ weightedNormSq W (H *ᵥ g) :=
    weightedNormSq_nonneg_of_posSemidef hW.posSemidef _
  have hnn2 : 0 ≤ delta * vecL2NormSq (orthComplProj Z *ᵥ g) :=
    mul_nonneg hdelta.le (vecL2NormSq_nonneg _)
  by_contra! hle
  have hHg0 : H *ᵥ g = 0 :=
    (weightedNormSq_eq_zero_iff_of_posDef hW).mp (by linarith)
  have hPg0 : orthComplProj Z *ᵥ g = 0 :=
    vecL2NormSq_eq_zero_iff.mp (mul_eq_zero.mp (by linarith) |>.resolve_left hdelta.ne')
  have hg_in_Z : g ∈ LinearMap.range Z.mulVecLin := by
    rw [orthComplProj_def, sub_mulVec, one_mulVec, sub_eq_zero] at hPg0
    exact ⟨(Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ g), by
      change Z *ᵥ ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ g)) = g
      rw [mulVec_mulVec, mulVec_mulVec, ← orthProj_def]
      exact hPg0.symm⟩
  obtain ⟨u, hu⟩ := hcol hg_in_Z
  have hg_norm0 : vecL2NormSq g = 0 := by
    calc vecL2NormSq g = g ⬝ᵥ g := vecL2NormSq_eq_dotProduct g
      _ = g ⬝ᵥ (Hᵀ *ᵥ u) := by
          nth_rw 2 [← hu]
          rfl
      _ = (H *ᵥ g) ⬝ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = 0 := by rw [hHg0, zero_dotProduct]
  exact hg (vecL2NormSq_eq_zero_iff.mp hg_norm0)

omit [DecidableEq n] in
/-- Under $W \succ 0$ and the hypotheses of Remark 1 (line 283),
$H^\top W H + \delta (I - P_Z)$ is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_weight_mul_self_add_smul_orthComplProj {H : Matrix n D ℝ}
    {W : Matrix n n ℝ} {Z : Matrix D k ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta)
    (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    IsUnit (Hᵀ * W * H + delta • orthComplProj Z) :=
  (posDef_transpose_mul_weight_mul_self_add_smul_orthComplProj hW hdelta hZ hcol).isUnit

omit [DecidableEq n] in
/-- When $W \succ 0$, $\delta > 0$, $Z$ has full column rank, and
$\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$, $\hat{P}_H^W$ is positive semidefinite. -/
theorem posSemidef_weightedProjectedSoftProj {H : Matrix n D ℝ} {W : Matrix n n ℝ}
    {Z : Matrix D k ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta)
    (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    (weightedProjectedSoftProj H W Z delta).PosSemidef := by
  have hPD := posDef_transpose_mul_weight_mul_self_add_smul_orthComplProj hW hdelta hZ hcol
  simpa only [weightedProjectedSoftProj_def, conjTranspose_eq_transpose_of_trivial] using
    hPD.inv.posSemidef.mul_mul_conjTranspose_same H

omit [DecidableEq n] in
/-- **Invertibility and positive definiteness in Remark 1 (line 283)**:
if $\delta > 0$, $Z$ has full column rank, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$,
then $H^\top H + \delta (I - P_Z)$ is symmetric positive definite. -/
theorem posDef_transpose_mul_self_add_smul_orthComplProj {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    (Hᵀ * H + delta • orthComplProj Z).PosDef := by
  classical
  simpa using posDef_transpose_mul_weight_mul_self_add_smul_orthComplProj
    (Matrix.PosDef.one (n := n) (R := ℝ)) hdelta hZ hcol

omit [DecidableEq n] in
/-- Under the hypotheses of Remark 1 (line 283), $H^\top H + \delta (I - P_Z)$ is invertible
(`IsUnit`). -/
theorem isUnit_transpose_mul_self_add_smul_orthComplProj {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    IsUnit (Hᵀ * H + delta • orthComplProj Z) :=
  (posDef_transpose_mul_self_add_smul_orthComplProj hdelta hZ hcol).isUnit

omit [DecidableEq n] in
/-- **Weighted unshrunk subspace property in Remark 1 (line 284)**: for any vector
$g = Z z \in \mathrm{col}(Z)$ and full-column-rank $Z$, the regularizer $(I - P_Z) g$ vanishes, so
$(H^\top W H + \delta (I - P_Z)) g = H^\top W H g$. -/
theorem add_smul_orthComplProj_weight_mulVec_of_mem_col (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    {Z : Matrix D k ℝ} (delta : ℝ) (hZ : Function.Injective Z.mulVec) (z : k → ℝ) :
    (Hᵀ * W * H + delta • orthComplProj Z) *ᵥ (Z *ᵥ z) = (Hᵀ * W * H) *ᵥ (Z *ᵥ z) := by
  have h0 : orthComplProj Z *ᵥ (Z *ᵥ z) = 0 := by
    rw [orthComplProj_def, sub_mulVec, one_mulVec, mulVec_mulVec, orthProj_mul_self hZ, sub_self]
  rw [add_mulVec, smul_mulVec, h0, smul_zero, add_zero]

omit [DecidableEq n] in
/-- **Unshrunk subspace property in Remark 1 (line 284)**: for any vector $g = Z z \in
\mathrm{col}(Z)$ and full-column-rank $Z$, the regularizer $(I - P_Z) g$ vanishes, so
$(H^\top H + \delta (I - P_Z)) g = H^\top H g$. -/
theorem add_smul_orthComplProj_mulVec_of_mem_col (H : Matrix n D ℝ) {Z : Matrix D k ℝ}
    (delta : ℝ) (hZ : Function.Injective Z.mulVec) (z : k → ℝ) :
    (Hᵀ * H + delta • orthComplProj Z) *ᵥ (Z *ᵥ z) = (Hᵀ * H) *ᵥ (Z *ᵥ z) := by
  classical
  simpa using add_smul_orthComplProj_weight_mulVec_of_mem_col H 1 delta hZ z

omit [DecidableEq n] in
/-- **Unshrunk DeePC weight vector on $\mathrm{col}(Z)$ in Remark 1 (line 284)**:
under $W \succ 0$, $\delta > 0$, full-column-rank $Z$, and
$\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$, the optimal weight vector for $w_0 = H (Z z)$
is $Z z$ itself without shrinkage:
$(H^\top W H + \delta (I - P_Z))^{-1} H^\top W (H Z z) = Z z$. -/
theorem inv_transpose_mul_weight_mul_self_add_smul_orthComplProj_mulVec_of_mem_col
    {H : Matrix n D ℝ} {W : Matrix n n ℝ} {Z : Matrix D k ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) (z : k → ℝ) :
    (Hᵀ * W * H + delta • orthComplProj Z)⁻¹ *ᵥ ((Hᵀ * W) *ᵥ (H *ᵥ (Z *ᵥ z))) = Z *ᵥ z := by
  set A := Hᵀ * W * H + delta • orthComplProj Z
  have hdetA : IsUnit A.det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_transpose_mul_weight_mul_self_add_smul_orthComplProj hW hdelta hZ hcol)
  have hAz : A *ᵥ (Z *ᵥ z) = (Hᵀ * W) *ᵥ (H *ᵥ (Z *ᵥ z)) := by
    rw [add_smul_orthComplProj_weight_mulVec_of_mem_col H W delta hZ z, ← mulVec_mulVec]
  rw [← hAz, mulVec_mulVec, nonsing_inv_mul A hdetA, one_mulVec]

omit [DecidableEq n] in
/-- **Weighted zero-shrinkage action of $\hat{P}_H^W$ on $H(\mathrm{col}(Z))$ in Remark 1
(line 284)**: under $W \succ 0$, $\delta > 0$, full-column-rank $Z$, and
$\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$, the weighted projector $\hat{P}_H^W W$ fixes
every trajectory $H (Z z)$ generated by $Z z \in \mathrm{col}(Z)$:
$(\hat{P}_H^W W) (H Z z) = H Z z$. -/
theorem weightedProjectedSoftProj_mul_weight_mulVec_mulVec_of_mem_col {H : Matrix n D ℝ}
    {W : Matrix n n ℝ} {Z : Matrix D k ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta)
    (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) (z : k → ℝ) :
    (weightedProjectedSoftProj H W Z delta * W) *ᵥ (H *ᵥ (Z *ᵥ z)) = H *ᵥ (Z *ᵥ z) := by
  have hinv := inv_transpose_mul_weight_mul_self_add_smul_orthComplProj_mulVec_of_mem_col
    hW hdelta hZ hcol z
  calc (weightedProjectedSoftProj H W Z delta * W) *ᵥ (H *ᵥ (Z *ᵥ z))
      = H *ᵥ ((Hᵀ * W * H + delta • orthComplProj Z)⁻¹ *ᵥ
          ((Hᵀ * W) *ᵥ (H *ᵥ (Z *ᵥ z)))) := by
        rw [weightedProjectedSoftProj_def, Matrix.mul_assoc, ← mulVec_mulVec,
          Matrix.mul_assoc, ← mulVec_mulVec]
    _ = H *ᵥ (Z *ᵥ z) := by rw [hinv]

omit [DecidableEq n] in
/-- **Zero-shrinkage action of $\hat{P}_H$ on $H(\mathrm{col}(Z))$ in Remark 1 (line 284)**:
under $\delta > 0$, full-column-rank $Z$, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$,
$\hat{P}_H$ fixes every trajectory $H (Z z)$ generated by $Z z \in \mathrm{col}(Z)$:
$\hat{P}_H (H Z z) = H Z z$. -/
theorem projectedSoftProj_mulVec_mulVec_of_mem_col {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) (z : k → ℝ) :
    projectedSoftProj H Z delta *ᵥ (H *ᵥ (Z *ᵥ z)) = H *ᵥ (Z *ᵥ z) := by
  classical
  have h := weightedProjectedSoftProj_mul_weight_mulVec_mulVec_of_mem_col
    (Matrix.PosDef.one (n := n) (R := ℝ)) hdelta hZ hcol z
  simpa only [weightedProjectedSoftProj_one, Matrix.mul_one] using h

omit [DecidableEq n] in
/-- The $W$-weighted DeePC objective with the projected 2-norm regularizer
$\|H g - w_0\|_W^2 + \delta \|(I - P_Z) g\|_2^2$ (Section II.D, line 200 and Remark 1,
lines 279–282). -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedProjectedDeePCObjective (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (Z : Matrix D k ℝ) (w₀ : n → ℝ) (delta : ℝ) (g : D → ℝ) : ℝ :=
  weightedNormSq W (H *ᵥ g - w₀) + delta * vecL2NormSq (orthComplProj Z *ᵥ g)

omit [DecidableEq n] in
/-- Definitional expansion of `weightedProjectedDeePCObjective`. -/
theorem weightedProjectedDeePCObjective_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (Z : Matrix D k ℝ) (w₀ : n → ℝ) (delta : ℝ) (g : D → ℝ) :
    weightedProjectedDeePCObjective H W Z w₀ delta g =
      weightedNormSq W (H *ᵥ g - w₀) + delta * vecL2NormSq (orthComplProj Z *ᵥ g) := rfl

omit [DecidableEq n] in
/-- The unweighted DeePC objective with the projected 2-norm regularizer
$\|H g - w_0\|_2^2 + \delta \|(I - P_Z) g\|_2^2$ (Section II.D, line 200 and Remark 1,
lines 279–282). -/
@[expose, nolint defsWithUnderscore]
noncomputable def projectedDeePCObjective (H : Matrix n D ℝ) (Z : Matrix D k ℝ)
    (w₀ : n → ℝ) (delta : ℝ) (g : D → ℝ) : ℝ :=
  vecL2NormSq (H *ᵥ g - w₀) + delta * vecL2NormSq (orthComplProj Z *ᵥ g)

/-- At $W = I$, `weightedProjectedDeePCObjective H 1 Z w₀ delta g` reduces to
`projectedDeePCObjective H Z w₀ delta g`. -/
@[simp, grind =]
theorem weightedProjectedDeePCObjective_one (H : Matrix n D ℝ) (Z : Matrix D k ℝ)
    (w₀ : n → ℝ) (delta : ℝ) (g : D → ℝ) :
    weightedProjectedDeePCObjective H 1 Z w₀ delta g =
      projectedDeePCObjective H Z w₀ delta g := by
  simp [weightedProjectedDeePCObjective_def, projectedDeePCObjective]

omit [DecidableEq n] in
/-- **Weighted derivation of $\hat{P}_H^W$ in Remark 1 (lines 279–283)**: under $W \succ 0$,
$\delta > 0$, full-column-rank $Z$, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$, the
unique global minimizer of the weighted projected-2-norm regularized DeePC objective is
$g^\star = (H^\top W H + \delta (I - P_Z))^{-1} H^\top W w_0$, with optimal trajectory
$H g^\star = \hat{P}_H^W W w_0$. -/
theorem isMinOn_weightedProjectedDeePCObjective_iff {H : Matrix n D ℝ} {W : Matrix n n ℝ}
    {Z : Matrix D k ℝ} {delta : ℝ} (hW : W.PosDef) (hdelta : 0 < delta)
    (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin)
    (w₀ : n → ℝ) (g : D → ℝ) :
    let gStar := (Hᵀ * W * H + delta • orthComplProj Z)⁻¹ *ᵥ ((Hᵀ * W) *ᵥ w₀)
    (IsMinOn (weightedProjectedDeePCObjective H W Z w₀ delta) Set.univ g ↔ g = gStar) ∧
      H *ᵥ gStar = (weightedProjectedSoftProj H W Z delta * W) *ᵥ w₀ := by
  set A := Hᵀ * W * H + delta • orthComplProj Z
  set gStar := A⁻¹ *ᵥ ((Hᵀ * W) *ᵥ w₀)
  have hPD : A.PosDef :=
    posDef_transpose_mul_weight_mul_self_add_smul_orthComplProj hW hdelta hZ hcol
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hAg : A *ᵥ gStar = (Hᵀ * W) *ᵥ w₀ := by
    dsimp [gStar]; rw [mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hcomp (x : D → ℝ) :
      weightedProjectedDeePCObjective H W Z w₀ delta x =
        weightedProjectedDeePCObjective H W Z w₀ delta gStar +
          weightedNormSq A (x - gStar) := by
    set d := x - gStar
    have hx : x = gStar + d := (add_sub_cancel gStar x).symm
    have hP_symm : (orthComplProj Z).IsSymm := isSymm_orthComplProj Z
    have hP_idem : orthComplProj Z * orthComplProj Z = orthComplProj Z :=
      orthComplProj_mul_orthComplProj hZ
    have h1 : weightedNormSq W (H *ᵥ x - w₀) =
        weightedNormSq W (H *ᵥ gStar - w₀) +
          2 * (d ⬝ᵥ ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀))) +
          (d ⬝ᵥ ((Hᵀ * W * H) *ᵥ d)) := by
      have hsplit : H *ᵥ x - w₀ = (H *ᵥ gStar - w₀) + H *ᵥ d := by rw [hx, mulVec_add]; abel
      have hcross : (H *ᵥ gStar - w₀) ⬝ᵥ (W *ᵥ (H *ᵥ d)) =
          d ⬝ᵥ ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀)) := by
        calc (H *ᵥ gStar - w₀) ⬝ᵥ (W *ᵥ (H *ᵥ d))
            = (H *ᵥ gStar - w₀) ⬝ᵥ ((W * H) *ᵥ d) := by rw [← mulVec_mulVec]
          _ = ((H *ᵥ gStar - w₀) ᵥ* (W * H)) ⬝ᵥ d := dotProduct_mulVec _ _ _
          _ = ((W * H)ᵀ *ᵥ (H *ᵥ gStar - w₀)) ⬝ᵥ d := by rw [← mulVec_transpose]
          _ = d ⬝ᵥ ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀)) := by
              rw [transpose_mul, hW_symm.eq, dotProduct_comm]
      have hquad : weightedNormSq W (H *ᵥ d) = d ⬝ᵥ ((Hᵀ * W * H) *ᵥ d) := by
        calc weightedNormSq W (H *ᵥ d)
            = (H *ᵥ d) ⬝ᵥ (W *ᵥ (H *ᵥ d)) := weightedNormSq_def W (H *ᵥ d)
          _ = (Hᵀᵀ *ᵥ d) ⬝ᵥ (W *ᵥ (H *ᵥ d)) := by rw [transpose_transpose]
          _ = (d ᵥ* Hᵀ) ⬝ᵥ (W *ᵥ (H *ᵥ d)) := by rw [mulVec_transpose]
          _ = d ⬝ᵥ (Hᵀ *ᵥ (W *ᵥ (H *ᵥ d))) := (dotProduct_mulVec d Hᵀ _).symm
          _ = d ⬝ᵥ ((Hᵀ * W * H) *ᵥ d) := by simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      rw [hsplit, weightedNormSq_add hW_symm, hcross, hquad]
    have h2 : vecL2NormSq (orthComplProj Z *ᵥ x) =
        vecL2NormSq (orthComplProj Z *ᵥ gStar) +
          2 * (d ⬝ᵥ (orthComplProj Z *ᵥ gStar)) + (d ⬝ᵥ (orthComplProj Z *ᵥ d)) := by
      have hQ (u v : D → ℝ) : (orthComplProj Z *ᵥ u) ⬝ᵥ (orthComplProj Z *ᵥ v) =
          v ⬝ᵥ (orthComplProj Z *ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm.eq, mulVec_mulVec, hP_idem,
          dotProduct_comm]
      rw [hx, mulVec_add, vecL2NormSq_add, hQ gStar d, vecL2NormSq_orthComplProj_mulVec hZ d]
    have hgrad : (Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀) + delta • (orthComplProj Z *ᵥ gStar) = 0 := by
      calc (Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀) + delta • (orthComplProj Z *ᵥ gStar)
          = A *ᵥ gStar - (Hᵀ * W) *ᵥ w₀ := by
            dsimp [A]; rw [mulVec_sub, mulVec_mulVec, add_mulVec, smul_mulVec]; abel
        _ = 0 := by rw [hAg, sub_self]
    have hcross0 : d ⬝ᵥ ((Hᵀ * W) *ᵥ (H *ᵥ gStar - w₀)) +
        delta * (d ⬝ᵥ (orthComplProj Z *ᵥ gStar)) = 0 := by
      have h := congrArg (dotProduct d) hgrad
      simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h
    have hAd : weightedNormSq A d = (d ⬝ᵥ ((Hᵀ * W * H) *ᵥ d)) +
        delta * (d ⬝ᵥ (orthComplProj Z *ᵥ d)) := by
      dsimp [A]
      rw [weightedNormSq_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [weightedProjectedDeePCObjective, weightedProjectedDeePCObjective, h1, h2, hAd]
    linear_combination 2 * hcross0
  refine ⟨?_, ?_⟩
  · rw [isMinOn_univ_iff]
    constructor
    · intro hmin
      have hle := hmin gStar
      rw [hcomp g] at hle
      have hnn := weightedNormSq_nonneg_of_posSemidef hPD.posSemidef (g - gStar)
      have h0 : weightedNormSq A (g - gStar) = 0 := by linarith
      exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff_of_posDef hPD).mp h0)
    · rintro rfl x
      rw [hcomp x]
      linarith [weightedNormSq_nonneg_of_posSemidef hPD.posSemidef (x - gStar)]
  · dsimp only [gStar, A]
    rw [weightedProjectedSoftProj_def]
    calc H *ᵥ ((Hᵀ * W * H + delta • orthComplProj Z)⁻¹ *ᵥ ((Hᵀ * W) *ᵥ w₀))
        = (H * (Hᵀ * W * H + delta • orthComplProj Z)⁻¹) *ᵥ ((Hᵀ * W) *ᵥ w₀) := by
          rw [mulVec_mulVec]
      _ = ((H * (Hᵀ * W * H + delta • orthComplProj Z)⁻¹) * (Hᵀ * W)) *ᵥ w₀ := by
          rw [mulVec_mulVec]
      _ = ((H * (Hᵀ * W * H + delta • orthComplProj Z)⁻¹ * Hᵀ) * W) *ᵥ w₀ := by
          simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- **Derivation of $\hat{P}_H$ in Remark 1 (lines 279–283)**: under $\delta > 0$, full-column-rank
$Z$, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$, the unique global minimizer of the
projected-2-norm regularized DeePC objective is
$g^\star = (H^\top H + \delta (I - P_Z))^{-1} H^\top w_0$, with optimal trajectory
$H g^\star = \hat{P}_H w_0$. -/
theorem isMinOn_projectedDeePCObjective_iff {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin)
    (w₀ : n → ℝ) (g : D → ℝ) :
    let gStar := (Hᵀ * H + delta • orthComplProj Z)⁻¹ *ᵥ (Hᵀ *ᵥ w₀)
    (IsMinOn (projectedDeePCObjective H Z w₀ delta) Set.univ g ↔ g = gStar) ∧
      H *ᵥ gStar = projectedSoftProj H Z delta *ᵥ w₀ := by
  classical
  have h := isMinOn_weightedProjectedDeePCObjective_iff
    (Matrix.PosDef.one (n := n) (R := ℝ)) hdelta hZ hcol w₀ g
  have hfun : weightedProjectedDeePCObjective H 1 Z w₀ delta =
      projectedDeePCObjective H Z w₀ delta :=
    funext fun g' ↦ weightedProjectedDeePCObjective_one H Z w₀ delta g'
  rw [hfun] at h
  simpa only [Matrix.mul_one, weightedProjectedSoftProj_one] using h

end SoftProjectorDefs

/-! ### Section III.A & Appendix: Approximation Error Bounds (Theorem 1, Corollary 1, Remark 2) -/

section ApproximationErrorBounds

variable {n d D : Type*} [Fintype n] [DecidableEq n]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]

/-- The approximation error bound $\gamma(\delta)$ from **Theorem 1** (`thm:bound`, lines 298–300):
$$\gamma(\delta) := \kappa(W) \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(W^{1/2} H) +
\delta} + \frac{\delta \|W^{-1}\|_2}{\sigma_{\min}(B^\top W B S S^\top) + \delta}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def softProjErrorBound (W : Matrix n n ℝ) (B : Matrix n d ℝ)
    (S : Matrix d D ℝ) (E H : Matrix n D ℝ) (delta : ℝ) : ℝ :=
  W.l2CondNumber *
      ((2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin (CFC.sqrt W * H) ^ 2 + delta)) +
    delta * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + delta)

/-- Definitional expansion of `softProjErrorBound`. -/
theorem softProjErrorBound_def (W : Matrix n n ℝ) (B : Matrix n d ℝ)
    (S : Matrix d D ℝ) (E H : Matrix n D ℝ) (delta : ℝ) :
    softProjErrorBound W B S E H delta =
      W.l2CondNumber *
          ((2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin (CFC.sqrt W * H) ^ 2 + delta)) +
        delta * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + delta) := rfl

/-- The unweighted approximation error bound from **Remark 2** (`rmk:unweighted_bound`,
Equation (7), line 326):
$$\gamma_I(\delta) := \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(H) + \delta}
+ \frac{\delta}{\sigma_{\min}^2(S) + \delta}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def unweightedSoftProjErrorBound (S : Matrix d D ℝ) (E H : Matrix n D ℝ)
    (delta : ℝ) : ℝ :=
  (2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin H ^ 2 + delta) +
    delta / (sigmaMin S ^ 2 + delta)

omit [DecidableEq n] [DecidableEq d] in
/-- Definitional expansion of `unweightedSoftProjErrorBound`. -/
theorem unweightedSoftProjErrorBound_def (S : Matrix d D ℝ) (E H : Matrix n D ℝ) (delta : ℝ) :
    unweightedSoftProjErrorBound S E H delta =
      (2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin H ^ 2 + delta) +
        delta / (sigmaMin S ^ 2 + delta) := rfl

/-! #### Appendix Proof of Theorem 1, Corollary 1, and Remark 2 -/

/-- **Bias bound in the Appendix proof of Theorem 1** (Appendix lines 576–584):
for $W \succ 0$, orthonormal $B$ ($B^\top B = I$), `[Nonempty d]`, and $\delta > 0$,
$$\|\tilde{P}_{B S}^W - P_B^W\|_2 \le
  \frac{\delta \|W^{-1}\|_2}{\sigma_{\min}(B^\top W B S S^\top) + \delta}.$$ -/
theorem norm_weightedSoftProj_mul_sub_weightedProj_le [Nonempty d]
    {W : Matrix n n ℝ} {B : Matrix n d ℝ} (S : Matrix d D ℝ) {delta : ℝ}
    (hW : W.PosDef) (hB : Bᵀ * B = 1) (hdelta : 0 < delta) :
    ‖weightedSoftProj (B * S) W delta - weightedProj B W‖ ≤
      delta * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + delta) := by
  have hB_inj : Function.Injective B.mulVec := fun x y hxy ↦ by
    have h := congrArg (Bᵀ *ᵥ ·) hxy
    simpa [mulVec_mulVec, hB] using h
  set W_B := Bᵀ * W * B
  have hWB : W_B.PosDef := posDef_transpose_mul_posDef_mul hW hB_inj
  have hfac : weightedSoftProj (B * S) W delta - weightedProj B W =
      B * (weightedSoftProj S W_B delta - W_B⁻¹) * Bᵀ := by
    simp only [weightedSoftProj_def, weightedProj_def, transpose_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc, W_B]
  have hcov : weightedSoftProj S W_B delta - W_B⁻¹ =
      -(((1 / delta) • (W_B * (S * Sᵀ) * W_B) + W_B)⁻¹) := by
    rw [weightedSoftProj_eq_inv_sub_inv S hWB hdelta, sub_sub_cancel_left]
  have hWB_sqrt_sq : CFC.sqrt W_B * CFC.sqrt W_B = W_B :=
    CFC.sqrt_mul_sqrt_self W_B hWB.posSemidef.nonneg
  have hWB_sqrt_symm : (CFC.sqrt W_B)ᵀ = CFC.sqrt W_B := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_B)).isHermitian.eq]
  set M := CFC.sqrt W_B * S
  have hK_fac : (1 / delta) • (W_B * (S * Sᵀ) * W_B) + W_B =
      CFC.sqrt W_B * ((1 / delta) • (M * Mᵀ) + 1) * CFC.sqrt W_B := by
    have hMMt : CFC.sqrt W_B * (M * Mᵀ) * CFC.sqrt W_B = W_B * (S * Sᵀ) * W_B := by
      dsimp [M]
      rw [transpose_mul, hWB_sqrt_symm]
      calc CFC.sqrt W_B * (CFC.sqrt W_B * S * (Sᵀ * CFC.sqrt W_B)) * CFC.sqrt W_B
          = (CFC.sqrt W_B * CFC.sqrt W_B) * (S * Sᵀ) * (CFC.sqrt W_B * CFC.sqrt W_B) := by
            simp only [Matrix.mul_assoc]
        _ = W_B * (S * Sᵀ) * W_B := by rw [hWB_sqrt_sq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hMMt, hWB_sqrt_sq]
  have hK_inv : ((1 / delta) • (W_B * (S * Sᵀ) * W_B) + W_B)⁻¹ =
      (CFC.sqrt W_B)⁻¹ * ((1 / delta) • (M * Mᵀ) + 1)⁻¹ * (CFC.sqrt W_B)⁻¹ := by
    rw [hK_fac, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  have hM_bound := (norm_inv_smul_mul_transpose_add_one_le M hdelta).1
  have hsigma_le := sigmaMin_mul_self_transpose_le_sq_sigmaMin_cfcSqrt_mul hWB S
  have hWB_le := norm_inv_transpose_mul_posDef_mul_le hW hB
  rw [hfac, norm_mul_mul_transpose_eq_of_transpose_mul_self_eq_one hB, hcov, norm_neg, hK_inv]
  calc ‖(CFC.sqrt W_B)⁻¹ * ((1 / delta) • (M * Mᵀ) + 1)⁻¹ * (CFC.sqrt W_B)⁻¹‖
      ≤ ‖(CFC.sqrt W_B)⁻¹ * ((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ * ‖(CFC.sqrt W_B)⁻¹‖ :=
        l2_opNorm_mul _ _
    _ ≤ ‖(CFC.sqrt W_B)⁻¹‖ * ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ * ‖(CFC.sqrt W_B)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖(CFC.sqrt W_B)⁻¹‖ ^ 2 * ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ := by ring
    _ = ‖W_B⁻¹‖ * ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ := by
        rw [norm_inv_cfcSqrt_sq_eq_norm_inv hWB]
    _ ≤ ‖W⁻¹‖ * (delta / (sigmaMin M ^ 2 + delta)) :=
        mul_le_mul hWB_le hM_bound (norm_nonneg _) (norm_nonneg _)
    _ = delta * ‖W⁻¹‖ / (sigmaMin M ^ 2 + delta) := by ring
    _ ≤ delta * ‖W⁻¹‖ / (sigmaMin (W_B * (S * Sᵀ)) + delta) := by
        refine div_le_div_of_nonneg_left (by positivity) ?_ (by linarith)
        linarith [sigmaMin_nonneg (W_B * (S * Sᵀ))]

/-- **Noise perturbation bound in the Appendix proof of Theorem 1** (Appendix lines 585–593):
for $W \succ 0$, orthonormal $B$ ($B^\top B = I$), $H = B S + E$, `[Nonempty n]`, and $\delta > 0$,
$$\|\tilde{P}_H^W - \tilde{P}_{B S}^W\|_2 \le
  \kappa(W) \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(W^{1/2} H) + \delta}.$$ -/
theorem norm_weightedSoftProj_sub_weightedSoftProj_mul_le [Nonempty n]
    {W : Matrix n n ℝ} {B : Matrix n d ℝ} (S : Matrix d D ℝ) (E H : Matrix n D ℝ) {delta : ℝ}
    (hW : W.PosDef) (hB : Bᵀ * B = 1) (hH : H = B * S + E) (hdelta : 0 < delta) :
    ‖weightedSoftProj H W delta - weightedSoftProj (B * S) W delta‖ ≤
      W.l2CondNumber *
        ((2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin (CFC.sqrt W * H) ^ 2 + delta)) := by
  have hW_sqrt_sq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hW_sqrt_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq]
  set M₁ := CFC.sqrt W * H
  set M₂ := CFC.sqrt W * (B * S)
  set C₁ := (1 / delta) • (M₁ * M₁ᵀ) + 1
  set C₂ := (1 / delta) • (M₂ * M₂ᵀ) + 1
  have hK_fac (A : Matrix n D ℝ) :
      (1 / delta) • (W * (A * Aᵀ) * W) + W =
        CFC.sqrt W * ((1 / delta) • ((CFC.sqrt W * A) * (CFC.sqrt W * A)ᵀ) + 1) *
          CFC.sqrt W := by
    have hAAt : CFC.sqrt W * ((CFC.sqrt W * A) * (CFC.sqrt W * A)ᵀ) * CFC.sqrt W =
        W * (A * Aᵀ) * W := by
      rw [transpose_mul, hW_sqrt_symm]
      calc CFC.sqrt W * (CFC.sqrt W * A * (Aᵀ * CFC.sqrt W)) * CFC.sqrt W
          = (CFC.sqrt W * CFC.sqrt W) * (A * Aᵀ) * (CFC.sqrt W * CFC.sqrt W) := by
            simp only [Matrix.mul_assoc]
        _ = W * (A * Aᵀ) * W := by rw [hW_sqrt_sq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hAAt, hW_sqrt_sq]
  have hK_inv (A : Matrix n D ℝ) :
      ((1 / delta) • (W * (A * Aᵀ) * W) + W)⁻¹ =
        (CFC.sqrt W)⁻¹ *
          ((1 / delta) • ((CFC.sqrt W * A) * (CFC.sqrt W * A)ᵀ) + 1)⁻¹ *
          (CFC.sqrt W)⁻¹ := by
    rw [hK_fac A, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  have hdet_C₁ : IsUnit C₁.det := by
    have hPD : C₁.PosDef := by
      have h1 : (M₁ * M₁ᵀ).PosSemidef := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact posSemidef_self_mul_conjTranspose M₁
      exact Matrix.PosDef.posSemidef_add (h1.smul (div_nonneg zero_le_one hdelta.le))
        Matrix.PosDef.one
    exact (isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hdet_C₂ : IsUnit C₂.det := by
    have hPD : C₂.PosDef := by
      have h1 : (M₂ * M₂ᵀ).PosSemidef := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact posSemidef_self_mul_conjTranspose M₂
      exact Matrix.PosDef.posSemidef_add (h1.smul (div_nonneg zero_le_one hdelta.le))
        Matrix.PosDef.one
    exact (isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hC_inv_diff : C₂⁻¹ - C₁⁻¹ = C₁⁻¹ * (C₁ - C₂) * C₂⁻¹ := by
    calc C₂⁻¹ - C₁⁻¹
        = (C₁⁻¹ * C₁) * C₂⁻¹ - C₁⁻¹ * (C₂ * C₂⁻¹) := by
          rw [nonsing_inv_mul C₁ hdet_C₁, mul_nonsing_inv C₂ hdet_C₂,
            Matrix.one_mul, Matrix.mul_one]
      _ = C₁⁻¹ * (C₁ - C₂) * C₂⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdiff_eq : weightedSoftProj H W delta - weightedSoftProj (B * S) W delta =
      (CFC.sqrt W)⁻¹ * (C₁⁻¹ * (C₁ - C₂) * C₂⁻¹) * (CFC.sqrt W)⁻¹ := by
    rw [weightedSoftProj_eq_inv_sub_inv H hW hdelta,
      weightedSoftProj_eq_inv_sub_inv (B * S) hW hdelta, sub_sub_sub_cancel_left,
      hK_inv (B * S), hK_inv H]
    change (CFC.sqrt W)⁻¹ * C₂⁻¹ * (CFC.sqrt W)⁻¹ -
        (CFC.sqrt W)⁻¹ * C₁⁻¹ * (CFC.sqrt W)⁻¹ =
      (CFC.sqrt W)⁻¹ * (C₁⁻¹ * (C₁ - C₂) * C₂⁻¹) * (CFC.sqrt W)⁻¹
    rw [← hC_inv_diff]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hC₁_inv_le : ‖C₁⁻¹‖ ≤ delta / (sigmaMin M₁ ^ 2 + delta) :=
    (norm_inv_smul_mul_transpose_add_one_le M₁ hdelta).1
  have hC₂_inv_le : ‖C₂⁻¹‖ ≤ 1 :=
    (norm_inv_smul_mul_transpose_add_one_le M₂ hdelta).2
  have hC_diff_eq : C₁ - C₂ =
      (1 / delta) • (CFC.sqrt W * (H * Hᵀ - (B * S) * (B * S)ᵀ) * CFC.sqrt W) := by
    dsimp [C₁, C₂, M₁, M₂]
    rw [add_sub_add_right_eq_sub, ← smul_sub, transpose_mul, transpose_mul, hW_sqrt_symm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hC_diff_le : ‖C₁ - C₂‖ ≤ (1 / delta) * ‖W‖ * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖ := by
    rw [hC_diff_eq, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hdelta.le)]
    have h1 : ‖CFC.sqrt W * (H * Hᵀ - (B * S) * (B * S)ᵀ) * CFC.sqrt W‖ ≤
        ‖W‖ * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖ := by
      calc ‖CFC.sqrt W * (H * Hᵀ - (B * S) * (B * S)ᵀ) * CFC.sqrt W‖
          ≤ ‖CFC.sqrt W * (H * Hᵀ - (B * S) * (B * S)ᵀ)‖ * ‖CFC.sqrt W‖ :=
            l2_opNorm_mul _ _
        _ ≤ (‖CFC.sqrt W‖ * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖) * ‖CFC.sqrt W‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖CFC.sqrt W‖ ^ 2 * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖ := by ring
        _ = ‖W‖ * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖ := by rw [norm_cfcSqrt_sq_eq_norm hW]
    calc (1 / delta) * ‖CFC.sqrt W * (H * Hᵀ - (B * S) * (B * S)ᵀ) * CFC.sqrt W‖
        ≤ (1 / delta) * (‖W‖ * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hdelta.le)
      _ = (1 / delta) * ‖W‖ * ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖ := by ring
  have hHHt_le : ‖H * Hᵀ - (B * S) * (B * S)ᵀ‖ ≤ 2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2 := by
    have hexp : H * Hᵀ - (B * S) * (B * S)ᵀ =
        (B * S) * Eᵀ + E * (B * S)ᵀ + E * Eᵀ := by
      rw [hH, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    have hEt : ‖Eᵀ‖ = ‖E‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have hBS : ‖B * S‖ = ‖S‖ := norm_mul_eq_of_transpose_mul_self_eq_one hB S
    have hBSt : ‖(B * S)ᵀ‖ = ‖S‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose, hBS]
    rw [hexp]
    calc ‖(B * S) * Eᵀ + E * (B * S)ᵀ + E * Eᵀ‖
        ≤ ‖(B * S) * Eᵀ + E * (B * S)ᵀ‖ + ‖E * Eᵀ‖ := norm_add_le _ _
      _ ≤ ‖(B * S) * Eᵀ‖ + ‖E * (B * S)ᵀ‖ + ‖E * Eᵀ‖ := by
          linarith [norm_add_le ((B * S) * Eᵀ) (E * (B * S)ᵀ)]
      _ ≤ ‖B * S‖ * ‖Eᵀ‖ + ‖E‖ * ‖(B * S)ᵀ‖ + ‖E‖ * ‖Eᵀ‖ := by
          linarith [l2_opNorm_mul (B * S) Eᵀ, l2_opNorm_mul E (B * S)ᵀ, l2_opNorm_mul E Eᵀ]
      _ = 2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2 := by
          rw [hBS, hBSt, hEt]
          ring
  rw [hdiff_eq]
  calc ‖(CFC.sqrt W)⁻¹ * (C₁⁻¹ * (C₁ - C₂) * C₂⁻¹) * (CFC.sqrt W)⁻¹‖
      ≤ ‖(CFC.sqrt W)⁻¹ * (C₁⁻¹ * (C₁ - C₂) * C₂⁻¹)‖ * ‖(CFC.sqrt W)⁻¹‖ :=
        l2_opNorm_mul _ _
    _ ≤ ‖(CFC.sqrt W)⁻¹‖ * ‖C₁⁻¹ * (C₁ - C₂) * C₂⁻¹‖ * ‖(CFC.sqrt W)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖W⁻¹‖ * ‖C₁⁻¹ * (C₁ - C₂) * C₂⁻¹‖ := by
        have h : ‖(CFC.sqrt W)⁻¹‖ * ‖C₁⁻¹ * (C₁ - C₂) * C₂⁻¹‖ * ‖(CFC.sqrt W)⁻¹‖ =
            ‖(CFC.sqrt W)⁻¹‖ ^ 2 * ‖C₁⁻¹ * (C₁ - C₂) * C₂⁻¹‖ := by ring
        rw [h, norm_inv_cfcSqrt_sq_eq_norm_inv hW]
    _ ≤ ‖W⁻¹‖ * (‖C₁⁻¹‖ * ‖C₁ - C₂‖ * ‖C₂⁻¹‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖C₁⁻¹ * (C₁ - C₂) * C₂⁻¹‖
            ≤ ‖C₁⁻¹ * (C₁ - C₂)‖ * ‖C₂⁻¹‖ := l2_opNorm_mul _ _
          _ ≤ ‖C₁⁻¹‖ * ‖C₁ - C₂‖ * ‖C₂⁻¹‖ :=
              mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖W⁻¹‖ * ((delta / (sigmaMin M₁ ^ 2 + delta)) *
          ((1 / delta) * ‖W‖ * (2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2)) * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmid : ‖C₁ - C₂‖ ≤ (1 / delta) * ‖W‖ * (2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) :=
          hC_diff_le.trans (mul_le_mul_of_nonneg_left hHHt_le (by positivity))
        have h12 : ‖C₁⁻¹‖ * ‖C₁ - C₂‖ ≤
            (delta / (sigmaMin M₁ ^ 2 + delta)) *
              ((1 / delta) * ‖W‖ * (2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2)) :=
          mul_le_mul hC₁_inv_le hmid (norm_nonneg _) (by positivity)
        exact mul_le_mul h12 hC₂_inv_le (norm_nonneg _) (by positivity)
    _ = W.l2CondNumber *
          ((2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin M₁ ^ 2 + delta)) := by
        rw [W.l2CondNumber_def]
        field_simp [hdelta.ne']

/-- **Theorem 1 (`thm:bound`, Section III.A, lines 294–303 & Appendix lines 574–594)**:
Assume $\delta > 0$, $W \succ 0$, $B^\top B = I$ is an orthonormal basis for $\mathcal{B}_L$, and
$H = B S + E$. Then the approximation error between the weighted soft projector $\tilde{P}_H^W$
and the true weighted behavioral projector $P_B^W$ is bounded by
$$\|\tilde{P}_H^W - P_B^W\|_2 \le \gamma(\delta) =
  \kappa(W) \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(W^{1/2} H) + \delta}
  + \frac{\delta \|W^{-1}\|_2}{\sigma_{\min}(B^\top W B S S^\top) + \delta}.$$ -/
theorem thm_bound [Nonempty n] [Nonempty d]
    {W : Matrix n n ℝ} {B : Matrix n d ℝ} (S : Matrix d D ℝ) (E H : Matrix n D ℝ) {delta : ℝ}
    (hW : W.PosDef) (hB : Bᵀ * B = 1) (hH : H = B * S + E) (hdelta : 0 < delta) :
    ‖weightedSoftProj H W delta - weightedProj B W‖ ≤
      softProjErrorBound W B S E H delta := by
  rw [softProjErrorBound_def]
  calc ‖weightedSoftProj H W delta - weightedProj B W‖
      ≤ ‖weightedSoftProj H W delta - weightedSoftProj (B * S) W delta‖ +
          ‖weightedSoftProj (B * S) W delta - weightedProj B W‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ W.l2CondNumber *
          ((2 * ‖S‖ * ‖E‖ + ‖E‖ ^ 2) / (sigmaMin (CFC.sqrt W * H) ^ 2 + delta)) +
        delta * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + delta) :=
        add_le_add
          (norm_weightedSoftProj_sub_weightedSoftProj_mul_le S E H hW hB hH hdelta)
          (norm_weightedSoftProj_mul_sub_weightedProj_le S hW hB hdelta)

/-- **Corollary 1 (Section III.A, lines 312–320)**:
Let $w^\star_{\mathrm{DeePC}}$ and $w^\star_{\mathcal{B}}$ be the unconstrained optimal
trajectories of DeePC Problem (4) (with $\lambda_g = \delta > 0$) and behavioral projection
Problem (2), respectively. Under the assumptions of Theorem 1,
$$\|w^\star_{\mathrm{DeePC}} - w^\star_{\mathcal{B}}\|_2 \le \gamma(\delta) \|W w_0\|_2.$$ -/
theorem cor_deePC_traj_error_bound [Nonempty n] [Nonempty d]
    {W : Matrix n n ℝ} {B : Matrix n d ℝ} (S : Matrix d D ℝ) (E H : Matrix n D ℝ) {delta : ℝ}
    (hW : W.PosDef) (hB : Bᵀ * B = 1) (hH : H = B * S + E) (hdelta : 0 < delta)
    (w₀ : n → ℝ) :
    ‖WithLp.toLp 2 (deePCOptTraj H W w₀ delta - behavioralOptTraj B W w₀)‖ ≤
      softProjErrorBound W B S E H delta * ‖WithLp.toLp 2 (W *ᵥ w₀)‖ := by
  have hdiff : WithLp.toLp 2 (deePCOptTraj H W w₀ delta - behavioralOptTraj B W w₀) =
      (EuclideanSpace.equiv n ℝ).symm
        ((weightedSoftProj H W delta - weightedProj B W) *ᵥ (W *ᵥ w₀)) := by
    apply WithLp.ofLp_injective 2
    change deePCOptTraj H W w₀ delta - behavioralOptTraj B W w₀ =
      (weightedSoftProj H W delta - weightedProj B W) *ᵥ (W *ᵥ w₀)
    rw [deePCOptTraj_eq_weightedSoftProj_mul_weight_mulVec, behavioralOptTraj_def,
      sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hdiff]
  calc ‖(EuclideanSpace.equiv n ℝ).symm
          ((weightedSoftProj H W delta - weightedProj B W) *ᵥ (W *ᵥ w₀))‖
      ≤ ‖weightedSoftProj H W delta - weightedProj B W‖ * ‖WithLp.toLp 2 (W *ᵥ w₀)‖ :=
        (weightedSoftProj H W delta - weightedProj B W).l2_opNorm_mulVec
          (WithLp.toLp 2 (W *ᵥ w₀))
    _ ≤ softProjErrorBound W B S E H delta * ‖WithLp.toLp 2 (W *ᵥ w₀)‖ :=
        mul_le_mul_of_nonneg_right (thm_bound S E H hW hB hH hdelta) (norm_nonneg _)

/-- At $W = I$, the general error bound $\gamma(\delta)$ reduces to the unweighted error bound
$\gamma_I(\delta)$ of Equation (7) (**Remark 2**, lines 324–327). -/
theorem softProjErrorBound_one [Nonempty n] [Nonempty d]
    {B : Matrix n d ℝ} (hB : Bᵀ * B = 1) (S : Matrix d D ℝ) (E H : Matrix n D ℝ)
    (delta : ℝ) :
    softProjErrorBound 1 B S E H delta = unweightedSoftProjErrorBound S E H delta := by
  have hsqrt1 : CFC.sqrt (1 : Matrix n n ℝ) = 1 := CFC.sqrt_one
  have hnorm1 : ‖(1 : Matrix n n ℝ)⁻¹‖ = 1 := by
    have hdiag1 : diagonal (fun _ : n ↦ (1 : ℝ)) = 1 := by
      ext i j; simp [diagonal, Matrix.one_apply]
    rw [inv_one, ← hdiag1, l2_opNorm_diagonal]
    simp
  rw [softProjErrorBound_def, unweightedSoftProjErrorBound_def,
    Matrix.l2CondNumber_one, one_mul, hsqrt1, Matrix.one_mul,
    Matrix.mul_one, hB, Matrix.one_mul, hnorm1, mul_one,
    sigmaMin_mul_transpose_self_eq_sq S]

/-- **Remark 2 (`rmk:unweighted_bound`, Section III.A, Equation (7), lines 323–335)**:
for unweighted soft projectors ($W = I$), $B^\top B = I$, $H = B S + E$, and $\delta > 0$,
$$\|\tilde{P}_H - P_B\|_2 \le \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(H) + \delta}
  + \frac{\delta}{\sigma_{\min}^2(S) + \delta}.$$ -/
theorem rmk_unweighted_bound [Nonempty n] [Nonempty d]
    {B : Matrix n d ℝ} (S : Matrix d D ℝ) (E H : Matrix n D ℝ) {delta : ℝ}
    (hB : Bᵀ * B = 1) (hH : H = B * S + E) (hdelta : 0 < delta) :
    ‖softProj H delta - orthProj B‖ ≤ unweightedSoftProjErrorBound S E H delta := by
  rw [softProj_def, ← weightedProj_one B, ← softProjErrorBound_one hB S E H delta]
  exact thm_bound S E H Matrix.PosDef.one hB hH hdelta

omit [DecidableEq n] [DecidableEq d] in
/-- **Consistency of unweighted soft projections in the noise-free limit** (Remark 2, line 328):
when $E = 0$ and $\sigma_{\min}(S) > 0$, the unweighted error bound $\gamma_I(\delta)$ converges to
$0$ as $\delta \to 0^+$. -/
theorem tendsto_unweightedSoftProjErrorBound_zero_noise
    (S : Matrix d D ℝ) (H : Matrix n D ℝ) (hS : 0 < sigmaMin S) :
    Tendsto (fun delta : ℝ ↦ unweightedSoftProjErrorBound S (0 : Matrix n D ℝ) H delta)
      (𝓝[>] 0) (𝓝 0) := by
  have hsimp : (fun delta : ℝ ↦ unweightedSoftProjErrorBound S (0 : Matrix n D ℝ) H delta) =
      fun delta : ℝ ↦ delta / (sigmaMin S ^ 2 + delta) := by
    ext delta
    simp [unweightedSoftProjErrorBound_def]
  rw [hsimp]
  have hcont : ContinuousAt (fun delta : ℝ ↦ delta / (sigmaMin S ^ 2 + delta)) 0 := by
    refine ContinuousAt.div continuousAt_id (continuousAt_const.add continuousAt_id) ?_
    positivity
  have hval : (0 : ℝ) / (sigmaMin S ^ 2 + 0) = 0 := by simp
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

omit [DecidableEq n] [DecidableEq d] in
/-- **Smoothness of the unweighted approximation error bound in $\delta > 0$**
(Remark 2, line 328). -/
theorem contDiffOn_unweightedSoftProjErrorBound (S : Matrix d D ℝ) (E H : Matrix n D ℝ) :
    ContDiffOn ℝ ⊤ (fun delta : ℝ ↦ unweightedSoftProjErrorBound S E H delta) (Set.Ioi 0) := by
  unfold unweightedSoftProjErrorBound
  refine (contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun x hx ↦ ?_).add
    (contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun x hx ↦ ?_)
  · have hx' : 0 < x := hx
    simp only [id_eq]
    linarith [sq_nonneg (sigmaMin H)]
  · have hx' : 0 < x := hx
    linarith [sq_nonneg (sigmaMin S)]

/-- **Noise-free consistency of the unweighted soft projector via Remark 2 (line 328)**:
when $B^\top B = I$ and $\sigma_{\min}(S) > 0$,
$\|\tilde{P}_{B S}(\delta) - P_B\|_2 \to 0$ as $\delta \to 0^+$. -/
theorem tendsto_norm_softProj_sub_orthProj_zero_noise [Nonempty n] [Nonempty d]
    {B : Matrix n d ℝ} (S : Matrix d D ℝ) (hB : Bᵀ * B = 1) (hS : 0 < sigmaMin S) :
    Tendsto (fun delta : ℝ ↦ ‖softProj (B * S) delta - orthProj B‖) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_unweightedSoftProjErrorBound_zero_noise S (B * S) hS)
  exact eventually_nhdsWithin_of_forall fun delta (hdelta : 0 < delta) ↦
    rmk_unweighted_bound S 0 (B * S) hB (add_zero (B * S)).symm hdelta

/-- **Consistency of the weighted error bound $\gamma(\delta)$ in the noise-free limit**:
when $E = 0$ and $\sigma_{\min}(B^\top W B S S^\top) > 0$,
$\gamma(\delta) \to 0$ as $\delta \to 0^+$. -/
theorem tendsto_softProjErrorBound_zero_noise
    {W : Matrix n n ℝ} {B : Matrix n d ℝ} (S : Matrix d D ℝ) (H : Matrix n D ℝ)
    (hS : 0 < sigmaMin (Bᵀ * W * B * (S * Sᵀ))) :
    Tendsto (fun delta : ℝ ↦ softProjErrorBound W B S (0 : Matrix n D ℝ) H delta)
      (𝓝[>] 0) (𝓝 0) := by
  have hsimp : (fun delta : ℝ ↦ softProjErrorBound W B S (0 : Matrix n D ℝ) H delta) =
      fun delta : ℝ ↦ delta * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + delta) := by
    ext delta
    simp [softProjErrorBound_def]
  rw [hsimp]
  have hcont : ContinuousAt
      (fun delta : ℝ ↦ delta * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + delta)) 0 := by
    refine ContinuousAt.div (continuousAt_id.mul continuousAt_const)
      (continuousAt_const.add continuousAt_id) ?_
    positivity
  have hval : (0 : ℝ) * ‖W⁻¹‖ / (sigmaMin (Bᵀ * W * B * (S * Sᵀ)) + 0) = 0 := by simp
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Smoothness of the weighted approximation error bound $\gamma(\delta)$ in $\delta > 0$**. -/
theorem contDiffOn_softProjErrorBound
    (W : Matrix n n ℝ) (B : Matrix n d ℝ) (S : Matrix d D ℝ) (E H : Matrix n D ℝ) :
    ContDiffOn ℝ ⊤ (fun delta : ℝ ↦ softProjErrorBound W B S E H delta) (Set.Ioi 0) := by
  unfold softProjErrorBound
  refine (contDiffOn_const.mul (contDiffOn_const.div (contDiffOn_const.add contDiffOn_id)
    fun x hx ↦ ?_)).add ((contDiffOn_id.mul contDiffOn_const).div
    (contDiffOn_const.add contDiffOn_id) fun x hx ↦ ?_)
  · have hx' : 0 < x := hx
    simp only [id_eq]
    linarith [sq_nonneg (sigmaMin (CFC.sqrt W * H))]
  · have hx' : 0 < x := hx
    linarith [sigmaMin_nonneg (Bᵀ * W * B * (S * Sᵀ))]

/-- **Noise-free consistency of the weighted soft projector via Theorem 1**:
when $W \succ 0$, $B^\top B = I$, and $\sigma_{\min}(B^\top W B S S^\top) > 0$,
$\|\tilde{P}_{B S}^W(\delta) - P_B^W\|_2 \to 0$ as $\delta \to 0^+$. -/
theorem tendsto_norm_weightedSoftProj_sub_weightedProj_zero_noise [Nonempty n] [Nonempty d]
    {W : Matrix n n ℝ} {B : Matrix n d ℝ} (S : Matrix d D ℝ)
    (hW : W.PosDef) (hB : Bᵀ * B = 1) (hS : 0 < sigmaMin (Bᵀ * W * B * (S * Sᵀ))) :
    Tendsto (fun delta : ℝ ↦ ‖weightedSoftProj (B * S) W delta - weightedProj B W‖)
      (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_softProjErrorBound_zero_noise S (B * S) hS)
  exact eventually_nhdsWithin_of_forall fun delta (hdelta : 0 < delta) ↦
    thm_bound S 0 (B * S) hW hB (add_zero (B * S)).symm hdelta

end ApproximationErrorBounds

/-! ### Non-Vacuity Witness for Remark 1 (Weighted Case $W \neq I$) -/

/-- Joint non-vacuity witness for the Remark 1 weighted hypotheses ($W \succ 0$ with $W \neq I$,
$\delta > 0$, full-column-rank $Z \neq 0$, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$)
showing that the weighted zero-shrinkage and optimality results are unconditionally satisfiable. -/
private example :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Z : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    W.PosDef ∧ W ≠ 1 ∧ Function.Injective Z.mulVec ∧
      LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin ∧
      (weightedProjectedSoftProj H W Z 1 * W) *ᵥ (H *ᵥ (Z *ᵥ fun _ ↦ 3)) =
        H *ᵥ (Z *ᵥ fun _ ↦ 3) := by
  intro H W Z
  have hW : W.PosDef := by
    refine Matrix.PosDef.diagonal ?_
    intro i; fin_cases i <;> norm_num
  have hWne : W ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [W] at h00
  have hZ : Function.Injective Z.mulVec := by
    intro x y hxy
    ext i; fin_cases i
    have h0 := congrFun hxy 0
    simpa [Z, Matrix.mulVec, dotProduct] using h0
  have hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin := by
    rintro v ⟨x, rfl⟩
    refine ⟨Z *ᵥ x, ?_⟩
    ext i; fin_cases i <;> simp [H, Matrix.mulVec, dotProduct]
  refine ⟨hW, hWne, hZ, hcol, ?_⟩
  exact weightedProjectedSoftProj_mul_weight_mulVec_mulVec_of_mem_col
    hW zero_lt_one hZ hcol (fun _ ↦ 3)

end Papers.arxiv_2604_00900
