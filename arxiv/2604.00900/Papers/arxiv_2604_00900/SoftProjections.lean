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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2604_00900.Preliminaries
public import TauCeti.Analysis.Matrix.Sqrt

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
   convergence $\tilde{P}_H \to H H^\dagger = P_H$ as $\delta \to 0^+$ (and recovery of $P_B$ in
   the noise-free persistently exciting case $H = B S$), and the spectral filtering identity
   showing that any eigenvector $v$ of $H H^\top$ with eigenvalue $\sigma_i^2$ is an eigenvector of
   $\tilde{P}_H$ with eigenvalue $0 \le \frac{\sigma_i^2}{\sigma_i^2 + \delta} < 1$.
3. **Remark 1 (`rmk:DeePC_explicit_sol`, lines 274–286)**:
   expression of the unconstrained DeePC trajectory as $w^\star_{\mathrm{DeePC}} = \tilde{P}_H^W W
   w_0$ at $\delta = \lambda_g$, and the projected 2-norm regularizer soft projector
   $\hat{P}_H = H \left(H^\top H + \delta (I - P_Z)\right)^{-1} H^\top$ with proof that
   $H^\top H + \delta (I - P_Z)$ is positive definite (hence invertible) whenever
   $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$.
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
     and its consistency as $\|E\|_2 \to 0$ and $\delta \to 0^+$.

## Main declarations

- `Papers.«arxiv-2604.00900».weightedSoftProj`, `Papers.«arxiv-2604.00900».softProj`
- `Papers.«arxiv-2604.00900».weightedSoftProj_eq_inv_sub_inv`,
  `Papers.«arxiv-2604.00900».softProj_eq_one_sub_inv`,
  `Papers.«arxiv-2604.00900».one_sub_softProj_eq_smul_inv`
- `Papers.«arxiv-2604.00900».tendsto_softProj_nhdsWithin_zero`,
  `Papers.«arxiv-2604.00900».softProj_mulVec_of_mul_transpose_mulVec_eq`
- `Papers.«arxiv-2604.00900».projectedSoftProj`,
  `Papers.«arxiv-2604.00900».posDef_transpose_mul_self_add_smul_orthComplProj`,
  `Papers.«arxiv-2604.00900».isUnit_transpose_mul_self_add_smul_orthComplProj`
- `Papers.«arxiv-2604.00900».sigmaMax`, `Papers.«arxiv-2604.00900».sigmaMin`,
  `Papers.«arxiv-2604.00900».softProjErrorBound`,
  `Papers.«arxiv-2604.00900».unweightedSoftProjErrorBound`
- `Papers.«arxiv-2604.00900».norm_weightedSoftProj_mul_sub_weightedProj_le`,
  `Papers.«arxiv-2604.00900».norm_weightedSoftProj_sub_weightedSoftProj_mul_le`,
  `Papers.«arxiv-2604.00900».thm_bound`,
  `Papers.«arxiv-2604.00900».cor_deePC_traj_error_bound`,
  `Papers.«arxiv-2604.00900».rmk_unweighted_bound`
-/

@[expose] public section

namespace Papers.arxiv_2604_00900

open Matrix Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder Topology

/-! ### Section III: Weighted and Unweighted Soft Projectors -/

section SoftProjectorDefs

variable {n D k : Type*} [Fintype n] [DecidableEq n]
  [Fintype D] [DecidableEq D] [Fintype k] [DecidableEq k]

/-- The $W$-weighted soft projector $\tilde{P}_H^W := H (H^\top W H + \delta I)^{-1} H^\top$
with regularization parameter $\delta$ (Section III, Equation (5), line 249). -/
noncomputable def weightedSoftProj (H : Matrix n D ℝ) (W : Matrix n n ℝ) (delta : ℝ) :
    Matrix n n ℝ :=
  H * (Hᵀ * W * H + delta • 1)⁻¹ * Hᵀ

omit [DecidableEq n] in
/-- Definitional expansion of `weightedSoftProj`. -/
theorem weightedSoftProj_def (H : Matrix n D ℝ) (W : Matrix n n ℝ) (delta : ℝ) :
    weightedSoftProj H W delta = H * (Hᵀ * W * H + delta • 1)⁻¹ * Hᵀ := rfl

/-- The unweighted soft projector $\tilde{P}_H := \tilde{P}_H^I = H (H^\top H + \delta I)^{-1}
H^\top$ (Section III, line 252). -/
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
theorem posDef_mul_transpose_self_add_smul [Finite n] (H : Matrix n D ℝ) {delta : ℝ}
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

/-- The soft projector $\hat{P}_H = H \left(H^\top H + \delta (I - P_Z)\right)^{-1} H^\top$
associated with the projected 2-norm regularizer $\|(I - P_Z) g\|_2^2$ where
$Z = [Z_{\mathrm{p}}^\top\ U_{\mathrm{f}}^\top]$ (**Remark 1**, lines 280–282). -/
noncomputable def projectedSoftProj (H : Matrix n D ℝ) (Z : Matrix D k ℝ) (delta : ℝ) :
    Matrix n n ℝ :=
  H * (Hᵀ * H + delta • orthComplProj Z)⁻¹ * Hᵀ

omit [DecidableEq n] in
/-- Definitional expansion of `projectedSoftProj`. -/
theorem projectedSoftProj_def (H : Matrix n D ℝ) (Z : Matrix D k ℝ) (delta : ℝ) :
    projectedSoftProj H Z delta = H * (Hᵀ * H + delta • orthComplProj Z)⁻¹ * Hᵀ := rfl

omit [DecidableEq n] in
/-- **Invertibility and positive definiteness in Remark 1 (line 283)**:
if $\delta > 0$, $Z$ has full column rank, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$,
then $H^\top H + \delta (I - P_Z)$ is symmetric positive definite. -/
theorem posDef_transpose_mul_self_add_smul_orthComplProj {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    (Hᵀ * H + delta • orthComplProj Z).PosDef := by
  have hsymm : (Hᵀ * H + delta • orthComplProj Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_transpose, transpose_smul, transpose_orthComplProj]
  have hP_idem : orthComplProj Z * orthComplProj Z = orthComplProj Z :=
    orthComplProj_mul_orthComplProj hZ
  have hP_symm : (orthComplProj Z)ᵀ = orthComplProj Z := transpose_orthComplProj Z
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun g hg ↦ ?_⟩
  rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : g ⬝ᵥ (Hᵀ * H) *ᵥ g = vecL2NormSq (H *ᵥ g) :=
    dotProduct_transpose_mul_self_mulVec H g
  have h2 : g ⬝ᵥ orthComplProj Z *ᵥ g = vecL2NormSq (orthComplProj Z *ᵥ g) := by
    calc g ⬝ᵥ orthComplProj Z *ᵥ g
        = g ⬝ᵥ ((orthComplProj Z)ᵀ * orthComplProj Z) *ᵥ g := by rw [hP_symm, hP_idem]
      _ = vecL2NormSq (orthComplProj Z *ᵥ g) :=
          dotProduct_transpose_mul_self_mulVec (orthComplProj Z) g
  rw [h1, h2]
  have hnn1 : 0 ≤ vecL2NormSq (H *ᵥ g) := vecL2NormSq_nonneg _
  have hnn2 : 0 ≤ delta * vecL2NormSq (orthComplProj Z *ᵥ g) :=
    mul_nonneg hdelta.le (vecL2NormSq_nonneg _)
  by_contra! hle
  have hHg0 : H *ᵥ g = 0 :=
    vecL2NormSq_eq_zero_iff.mp (by linarith)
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
    have hgu : Hᵀ *ᵥ u = g := hu
    calc vecL2NormSq g = g ⬝ᵥ g := vecL2NormSq_eq_dotProduct g
      _ = g ⬝ᵥ (Hᵀ *ᵥ u) := by rw [← hgu]
      _ = (H *ᵥ g) ⬝ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = 0 := by rw [hHg0, zero_dotProduct]
  exact hg (vecL2NormSq_eq_zero_iff.mp hg_norm0)

omit [DecidableEq n] in
/-- Under the hypotheses of Remark 1 (line 283), $H^\top H + \delta (I - P_Z)$ is invertible
(`IsUnit`). -/
theorem isUnit_transpose_mul_self_add_smul_orthComplProj {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) :
    IsUnit (Hᵀ * H + delta • orthComplProj Z) :=
  (posDef_transpose_mul_self_add_smul_orthComplProj hdelta hZ hcol).isUnit

omit [DecidableEq n] in
/-- **Unshrunk subspace property in Remark 1 (line 284)**: for any vector $g = Z z \in
\mathrm{col}(Z)$ and full-column-rank $Z$, the regularizer $(I - P_Z) g$ vanishes, so
$(H^\top H + \delta (I - P_Z)) g = H^\top H g$. -/
theorem add_smul_orthComplProj_mulVec_of_mem_col (H : Matrix n D ℝ) {Z : Matrix D k ℝ}
    (delta : ℝ) (hZ : Function.Injective Z.mulVec) (z : k → ℝ) :
    (Hᵀ * H + delta • orthComplProj Z) *ᵥ (Z *ᵥ z) = (Hᵀ * H) *ᵥ (Z *ᵥ z) := by
  have h0 : orthComplProj Z *ᵥ (Z *ᵥ z) = 0 := by
    rw [orthComplProj_def, sub_mulVec, one_mulVec, mulVec_mulVec, orthProj_mul_self hZ, sub_self]
  rw [add_mulVec, smul_mulVec, h0, smul_zero, add_zero]

omit [DecidableEq n] in
/-- **Zero-shrinkage action of $\hat{P}_H$ on $H(\mathrm{col}(Z))$ in Remark 1 (line 284)**:
under $\delta > 0$, full-column-rank $Z$, and $\mathrm{col}(Z) \subseteq \mathrm{col}(H^\top)$,
$\hat{P}_H$ fixes every trajectory $H (Z z)$ generated by $Z z \in \mathrm{col}(Z)$:
$\hat{P}_H (H Z z) = H Z z$. -/
theorem projectedSoftProj_mulVec_mulVec_of_mem_col {H : Matrix n D ℝ} {Z : Matrix D k ℝ}
    {delta : ℝ} (hdelta : 0 < delta) (hZ : Function.Injective Z.mulVec)
    (hcol : LinearMap.range Z.mulVecLin ≤ LinearMap.range Hᵀ.mulVecLin) (z : k → ℝ) :
    projectedSoftProj H Z delta *ᵥ (H *ᵥ (Z *ᵥ z)) = H *ᵥ (Z *ᵥ z) := by
  set A := Hᵀ * H + delta • orthComplProj Z
  have hdetA : IsUnit A.det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_transpose_mul_self_add_smul_orthComplProj hdelta hZ hcol)
  have hAz : A *ᵥ (Z *ᵥ z) = Hᵀ *ᵥ (H *ᵥ (Z *ᵥ z)) := by
    rw [add_smul_orthComplProj_mulVec_of_mem_col H delta hZ z, ← mulVec_mulVec]
  have hAinv : A⁻¹ *ᵥ (Hᵀ *ᵥ (H *ᵥ (Z *ᵥ z))) = Z *ᵥ z := by
    rw [← hAz, mulVec_mulVec, nonsing_inv_mul A hdetA, one_mulVec]
  calc projectedSoftProj H Z delta *ᵥ (H *ᵥ (Z *ᵥ z))
      = H *ᵥ (A⁻¹ *ᵥ (Hᵀ *ᵥ (H *ᵥ (Z *ᵥ z)))) := by
        simp only [projectedSoftProj_def, A, ← mulVec_mulVec]
    _ = H *ᵥ (Z *ᵥ z) := by rw [hAinv]

omit [DecidableEq n] in
/-- The unweighted DeePC objective with the projected 2-norm regularizer
$\|H g - w_0\|_2^2 + \delta \|(I - P_Z) g\|_2^2$ (Section II.D, line 200 and Remark 1,
lines 279–282). -/
noncomputable def projectedDeePCObjective (H : Matrix n D ℝ) (Z : Matrix D k ℝ)
    (w₀ : n → ℝ) (delta : ℝ) (g : D → ℝ) : ℝ :=
  vecL2NormSq (H *ᵥ g - w₀) + delta * vecL2NormSq (orthComplProj Z *ᵥ g)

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
  set A := Hᵀ * H + delta • orthComplProj Z
  set gStar := A⁻¹ *ᵥ (Hᵀ *ᵥ w₀)
  have hPD : A.PosDef := posDef_transpose_mul_self_add_smul_orthComplProj hdelta hZ hcol
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hAg : A *ᵥ gStar = Hᵀ *ᵥ w₀ := by
    dsimp [gStar]
    rw [mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
  have hcomp (x : D → ℝ) :
      projectedDeePCObjective H Z w₀ delta x =
        projectedDeePCObjective H Z w₀ delta gStar + weightedNormSq A (x - gStar) := by
    set d := x - gStar
    have hx : x = gStar + d := (add_sub_cancel gStar x).symm
    have hP_symm : (orthComplProj Z).IsSymm := isSymm_orthComplProj Z
    have hP_idem : orthComplProj Z * orthComplProj Z = orthComplProj Z :=
      orthComplProj_mul_orthComplProj hZ
    have h1 : vecL2NormSq (H *ᵥ x - w₀) =
        vecL2NormSq (H *ᵥ gStar - w₀) + 2 * (d ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ gStar - w₀))) +
          (d ⬝ᵥ ((Hᵀ * H) *ᵥ d)) := by
      have hsplit : H *ᵥ x - w₀ = (H *ᵥ gStar - w₀) + H *ᵥ d := by rw [hx, mulVec_add]; abel
      have hcross : (H *ᵥ gStar - w₀) ⬝ᵥ (H *ᵥ d) = d ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ gStar - w₀)) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      rw [hsplit, vecL2NormSq_add, hcross, ← dotProduct_transpose_mul_self_mulVec]
    have h2 : vecL2NormSq (orthComplProj Z *ᵥ x) =
        vecL2NormSq (orthComplProj Z *ᵥ gStar) +
          2 * (d ⬝ᵥ (orthComplProj Z *ᵥ gStar)) + (d ⬝ᵥ (orthComplProj Z *ᵥ d)) := by
      have hQ (u v : D → ℝ) : (orthComplProj Z *ᵥ u) ⬝ᵥ (orthComplProj Z *ᵥ v) =
          v ⬝ᵥ (orthComplProj Z *ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm.eq, mulVec_mulVec, hP_idem,
          dotProduct_comm]
      rw [hx, mulVec_add, vecL2NormSq_add, hQ gStar d,
        vecL2NormSq_orthComplProj_mulVec hZ d]
    have hgrad : Hᵀ *ᵥ (H *ᵥ gStar - w₀) + delta • (orthComplProj Z *ᵥ gStar) = 0 := by
      calc Hᵀ *ᵥ (H *ᵥ gStar - w₀) + delta • (orthComplProj Z *ᵥ gStar)
          = A *ᵥ gStar - Hᵀ *ᵥ w₀ := by
            dsimp [A]
            rw [mulVec_sub, mulVec_mulVec, add_mulVec, smul_mulVec]
            abel
        _ = 0 := by rw [hAg, sub_self]
    have hcross0 : d ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ gStar - w₀)) +
        delta * (d ⬝ᵥ (orthComplProj Z *ᵥ gStar)) = 0 := by
      have h := congrArg (dotProduct d) hgrad
      simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h
    have hAd : weightedNormSq A d = (d ⬝ᵥ ((Hᵀ * H) *ᵥ d)) +
        delta * (d ⬝ᵥ (orthComplProj Z *ᵥ d)) := by
      dsimp [A]
      rw [weightedNormSq_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [projectedDeePCObjective, projectedDeePCObjective, h1, h2, hAd]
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
  · simp only [gStar, projectedSoftProj_def, A, ← mulVec_mulVec]

end SoftProjectorDefs

/-! ### Section III.A & Appendix: Approximation Error Bounds (Theorem 1, Corollary 1, Remark 2) -/

section ApproximationErrorBounds

variable {n d D : Type*} [Fintype n] [DecidableEq n]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]

/-- The largest singular value $\sigma_{\max}(M) = \sigma_0(M)$ of a matrix `M : Matrix r c ℝ`
(Section III.A, line 302). -/
noncomputable def sigmaMax {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : ℝ :=
  (toEuclideanLin M).singularValues 0

/-- The smallest row-dimension singular value $\sigma_{\min}(M) = \sigma_{|r|-1}(M)$ of a matrix
`M : Matrix r c ℝ` (Section III.A, line 302). -/
noncomputable def sigmaMin {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : ℝ :=
  (toEuclideanLin M).singularValues (Fintype.card r - 1)

/-- Definitional expansion of `sigmaMax`. -/
theorem sigmaMax_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    sigmaMax M = (toEuclideanLin M).singularValues 0 := rfl

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    sigmaMin M = (toEuclideanLin M).singularValues (Fintype.card r - 1) := rfl

/-- The largest singular value `sigmaMax M` coincides with the Euclidean spectral norm `‖M‖`. -/
theorem sigmaMax_eq_norm {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : sigmaMax M = ‖M‖ :=
  (l2_opNorm_eq_singularValues_zero M).symm

/-- Nonnegativity of `sigmaMin M`. -/
theorem sigmaMin_nonneg {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) : 0 ≤ sigmaMin M :=
  (toEuclideanLin M).singularValues_nonneg _

/-- Whenever `M : Matrix r c ℝ` is wide or square (`Fintype.card r ≤ Fintype.card c`, matching
the paper's standing assumption $D \ge qL \ge d$), `sigmaMin M` coincides with the standard
smallest singular value $\sigma_{\min(|r|, |c|)}(M)$. -/
theorem sigmaMin_eq_singularValues_min_card {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (hrc : Fintype.card r ≤ Fintype.card c) :
    sigmaMin M = (toEuclideanLin M).singularValues (min (Fintype.card r) (Fintype.card c) - 1) := by
  rw [sigmaMin_def, Nat.min_eq_left hrc]

/-- The approximation error bound $\gamma(\delta)$ from **Theorem 1** (`thm:bound`, lines 298–300):
$$\gamma(\delta) := \kappa(W) \frac{2 \|S\|_2 \|E\|_2 + \|E\|_2^2}{\sigma_{\min}^2(W^{1/2} H) +
\delta} + \frac{\delta \|W^{-1}\|_2}{\sigma_{\min}(B^\top W B S S^\top) + \delta}.$$ -/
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

/-! #### Spectral and Norm Helpers for the Appendix Proof of Theorem 1 -/

omit [DecidableEq n] [Fintype D] [DecidableEq D] in
private lemma norm_le_one_of_transpose_mul_self_eq_one {B : Matrix n d ℝ} (hB : Bᵀ * B = 1) :
    ‖B‖ ≤ 1 := by
  have hsq : ‖B‖ * ‖B‖ = ‖(1 : Matrix d d ℝ)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self B, conjTranspose_eq_transpose_of_trivial, hB]
  have hdiag1 : diagonal (fun _ : d ↦ (1 : ℝ)) = 1 := by
    ext i j; simp [diagonal, Matrix.one_apply]
  have h1 : ‖(1 : Matrix d d ℝ)‖ ≤ 1 := by
    rw [← hdiag1, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg B]

omit [Fintype D] [DecidableEq D] in
private lemma norm_transpose_le_one_of_transpose_mul_self_eq_one {B : Matrix n d ℝ}
    (hB : Bᵀ * B = 1) : ‖Bᵀ‖ ≤ 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  exact norm_le_one_of_transpose_mul_self_eq_one hB

omit [DecidableEq n] in
/-- Isometric left multiplication by an orthonormal-column matrix $B$ ($B^\top B = I$):
$\|B S\|_2 = \|S\|_2$ (used in Appendix line 591 to rewrite $2 \|B S\|_2 \|E\|_2$ as
$2 \|S\|_2 \|E\|_2$). -/
theorem norm_mul_eq_of_transpose_mul_self_eq_one {B : Matrix n d ℝ} (hB : Bᵀ * B = 1)
    (S : Matrix d D ℝ) : ‖B * S‖ = ‖S‖ := by
  classical
  have hB1 := norm_le_one_of_transpose_mul_self_eq_one hB
  have hBt1 := norm_transpose_le_one_of_transpose_mul_self_eq_one hB
  refine le_antisymm ?_ ?_
  · calc ‖B * S‖ ≤ ‖B‖ * ‖S‖ := l2_opNorm_mul B S
      _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hB1 (norm_nonneg S)
      _ = ‖S‖ := one_mul _
  · calc ‖S‖ = ‖Bᵀ * (B * S)‖ := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
      _ ≤ ‖Bᵀ‖ * ‖B * S‖ := l2_opNorm_mul Bᵀ (B * S)
      _ ≤ 1 * ‖B * S‖ := mul_le_mul_of_nonneg_right hBt1 (norm_nonneg _)
      _ = ‖B * S‖ := one_mul _

omit [Fintype D] [DecidableEq D] in
/-- Isometric two-sided multiplication by an orthonormal-column matrix $B$ ($B^\top B = I$):
$\|B X B^\top\|_2 = \|X\|_2$ (Appendix lines 578–579). -/
theorem norm_mul_mul_transpose_eq_of_transpose_mul_self_eq_one {B : Matrix n d ℝ}
    (hB : Bᵀ * B = 1) (X : Matrix d d ℝ) : ‖B * X * Bᵀ‖ = ‖X‖ := by
  have hB1 := norm_le_one_of_transpose_mul_self_eq_one hB
  have hBt1 := norm_transpose_le_one_of_transpose_mul_self_eq_one hB
  refine le_antisymm ?_ ?_
  · calc ‖B * X * Bᵀ‖ ≤ ‖B * X‖ * ‖Bᵀ‖ := l2_opNorm_mul (B * X) Bᵀ
      _ ≤ (‖B‖ * ‖X‖) * ‖Bᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul B X) (norm_nonneg Bᵀ)
      _ ≤ (1 * ‖X‖) * 1 := by
          gcongr
      _ = ‖X‖ := by ring
  · have hX : X = Bᵀ * (B * X * Bᵀ) * B := by
      calc X = (Bᵀ * B) * X * (Bᵀ * B) := by rw [hB, Matrix.one_mul, Matrix.mul_one]
        _ = Bᵀ * (B * X * Bᵀ) * B := by simp only [Matrix.mul_assoc]
    calc ‖X‖ = ‖Bᵀ * (B * X * Bᵀ) * B‖ := congrArg norm hX
      _ ≤ ‖Bᵀ * (B * X * Bᵀ)‖ * ‖B‖ := l2_opNorm_mul _ B
      _ ≤ (‖Bᵀ‖ * ‖B * X * Bᵀ‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul Bᵀ _) (norm_nonneg B)
      _ ≤ (1 * ‖B * X * Bᵀ‖) * 1 := by
          gcongr
      _ = ‖B * X * Bᵀ‖ := by ring

private lemma sq_sigmaMin_eq_eigenvalues₀_last {r c : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) :
    sigmaMin M ^ 2 =
      (isHermitian_mul_conjTranspose_self M).eigenvalues₀
        ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hlt : Fintype.card r - 1 < Fintype.card r := Nat.sub_lt Fintype.card_pos Nat.one_pos
  have h1 := (toEuclideanLin M).sq_singularValues_eq_eigenvalues_self_comp_adjoint
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := r)) hlt
  rw [sigmaMin_def, h1]
  unfold Matrix.IsHermitian.eigenvalues₀
  have hcomp : toEuclideanLin M ∘ₗ LinearMap.adjoint (toEuclideanLin M) =
      toEuclideanLin (M * Mᴴ) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same]
  congr! 2

private lemma sq_sigmaMin_le_eigenvalues_mul_transpose {r c : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) (j : r) :
    sigmaMin M ^ 2 ≤ (isHermitian_mul_conjTranspose_self M).eigenvalues j := by
  rw [sq_sigmaMin_eq_eigenvalues₀_last M]
  unfold Matrix.IsHermitian.eigenvalues
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card r))
  apply (isHermitian_mul_conjTranspose_self M).eigenvalues₀_antitone
  exact Nat.le_sub_one_of_lt (e.symm j).isLt

/-- **Spectral inverse norm bound for regularized Gram operators**
(Appendix line 593 and line 582): for any `M : Matrix r c ℝ` (`[Nonempty r]`) and $\delta > 0$,
$$\left\|\left(\frac{1}{\delta} M M^\top + I\right)^{-1}\right\|_2 \le
  \frac{\delta}{\sigma_{\min}^2(M) + \delta} \le 1.$$ -/
theorem norm_inv_smul_mul_transpose_add_one_le {r c : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) {delta : ℝ}
    (hdelta : 0 < delta) :
    ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ ≤ delta / (sigmaMin M ^ 2 + delta) ∧
      ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ ≤ 1 := by
  have hG : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  have hG_eq : M * Mᵀ = M * Mᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  let U := hG.eigenvectorUnitary
  let μ : r → ℝ := hG.eigenvalues
  let d : r → ℝ := fun j ↦ (1 / delta) * μ j + 1
  let dinv : r → ℝ := fun j ↦ (d j)⁻¹
  have hμ_ge (j : r) : sigmaMin M ^ 2 ≤ μ j := sq_sigmaMin_le_eigenvalues_mul_transpose M j
  have hd_ge (j : r) : (sigmaMin M ^ 2 + delta) / delta ≤ d j := by
    dsimp [d]
    have h1 : (1 / delta) * sigmaMin M ^ 2 + 1 ≤ (1 / delta) * μ j + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hμ_ge j) (div_nonneg zero_le_one hdelta.le)) le_rfl
    have h2 : (sigmaMin M ^ 2 + delta) / delta = (1 / delta) * sigmaMin M ^ 2 + 1 := by
      field_simp [hdelta.ne']
    linarith
  have hmin_pos : 0 < (sigmaMin M ^ 2 + delta) / delta := by
    have : 0 < sigmaMin M ^ 2 + delta := by positivity
    positivity
  have hd_pos (j : r) : 0 < d j := lt_of_lt_of_le hmin_pos (hd_ge j)
  have hG_spec : M * Mᵀ = (U : Matrix r r ℝ) * diagonal μ * (star U : Matrix r r ℝ) := by
    rw [hG_eq]
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hG.spectral_theorem
  have hU_mul : (U : Matrix r r ℝ) * (star U : Matrix r r ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hdiag1 : diagonal (fun _ : r ↦ (1 : ℝ)) = 1 := by
    ext i j; simp [diagonal, Matrix.one_apply]
  have hdiag_smul : (1 / delta) • diagonal μ = diagonal (fun j : r ↦ (1 / delta) * μ j) := by
    ext i j; simp [diagonal]
  have hC_spec : (1 / delta) • (M * Mᵀ) + 1 =
      (U : Matrix r r ℝ) * diagonal d * (star U : Matrix r r ℝ) := by
    calc (1 / delta) • (M * Mᵀ) + 1
        = (U : Matrix r r ℝ) * ((1 / delta) • diagonal μ) * (star U : Matrix r r ℝ) +
            (U : Matrix r r ℝ) * diagonal (fun _ : r ↦ (1 : ℝ)) * (star U : Matrix r r ℝ) := by
          rw [hG_spec, hdiag1, Matrix.mul_one, hU_mul]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (U : Matrix r r ℝ) *
            (diagonal (fun j ↦ (1 / delta) * μ j) + diagonal (fun _ : r ↦ (1 : ℝ))) *
            (star U : Matrix r r ℝ) := by
          rw [hdiag_smul]; simp only [Matrix.mul_add, Matrix.add_mul]
      _ = (U : Matrix r r ℝ) * diagonal d * (star U : Matrix r r ℝ) := by
          rw [diagonal_add]
  have hddinv : diagonal d * diagonal dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun j : r ↦ d j * dinv j) = fun _ ↦ 1 :=
      funext fun j ↦ mul_inv_cancel₀ (hd_pos j).ne'
    rw [h1, hdiag1]
  have hCinv_spec : ((1 / delta) • (M * Mᵀ) + 1)⁻¹ =
      (U : Matrix r r ℝ) * diagonal dinv * (star U : Matrix r r ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    calc ((1 / delta) • (M * Mᵀ) + 1) *
            ((U : Matrix r r ℝ) * diagonal dinv * (star U : Matrix r r ℝ))
        = (U : Matrix r r ℝ) * diagonal d * ((star U : Matrix r r ℝ) * (U : Matrix r r ℝ)) *
            diagonal dinv * (star U : Matrix r r ℝ) := by
          rw [hC_spec]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Unitary.star_mul_self_of_mem U.2, Matrix.mul_one,
            Matrix.mul_assoc _ (diagonal d) (diagonal dinv), hddinv, Matrix.mul_one, hU_mul]
  have hnorm_eq : ‖((1 / delta) • (M * Mᵀ) + 1)⁻¹‖ = ‖dinv‖ := by
    rw [hCinv_spec, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have hbound : ‖dinv‖ ≤ delta / (sigmaMin M ^ 2 + delta) := by
    have hpos_rhs : 0 ≤ delta / (sigmaMin M ^ 2 + delta) := by
      have : 0 < sigmaMin M ^ 2 + delta := by positivity
      positivity
    refine (pi_norm_le_iff_of_nonneg hpos_rhs).mpr fun j ↦ ?_
    dsimp [dinv]
    rw [abs_of_pos (inv_pos.mpr (hd_pos j))]
    calc (d j)⁻¹ ≤ (((sigmaMin M ^ 2 + delta) / delta))⁻¹ := inv_anti₀ hmin_pos (hd_ge j)
      _ = delta / (sigmaMin M ^ 2 + delta) := inv_div _ _
  have hle_one : delta / (sigmaMin M ^ 2 + delta) ≤ 1 := by
    have hdenom : 0 < sigmaMin M ^ 2 + delta := by positivity
    rw [div_le_one hdenom]
    linarith [sq_nonneg (sigmaMin M)]
  rw [hnorm_eq]
  exact ⟨hbound, hbound.trans hle_one⟩

/-- For positive definite $W \succ 0$, $\|(W^{1/2})^2\|_2 = \|W\|_2$ and
$\|W^{1/2}\|_2^2 = \|W\|_2$. -/
theorem norm_cfcSqrt_sq_eq_norm {r : Type*} [Fintype r] [DecidableEq r]
    {W : Matrix r r ℝ} (hW : W.PosDef) : ‖CFC.sqrt W‖ ^ 2 = ‖W‖ := by
  have hsymm : (CFC.sqrt W)ᴴ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
  have hsq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  calc ‖CFC.sqrt W‖ ^ 2 = ‖CFC.sqrt W‖ * ‖CFC.sqrt W‖ := sq _
    _ = ‖(CFC.sqrt W)ᴴ * CFC.sqrt W‖ := (l2_opNorm_conjTranspose_mul_self _).symm
    _ = ‖W‖ := by rw [hsymm, hsq]

/-- For positive definite $W \succ 0$, $\|(W^{1/2})^{-1}\|_2^2 = \|W^{-1}\|_2$. -/
theorem norm_inv_cfcSqrt_sq_eq_norm_inv {r : Type*} [Fintype r] [DecidableEq r]
    {W : Matrix r r ℝ} (hW : W.PosDef) : ‖(CFC.sqrt W)⁻¹‖ ^ 2 = ‖W⁻¹‖ := by
  have hinv : (CFC.sqrt W)⁻¹ = CFC.sqrt W⁻¹ := hW.posSemidef.inv_sqrt
  rw [hinv]
  exact norm_cfcSqrt_sq_eq_norm hW.inv

omit [Fintype D] [DecidableEq D] in
/-- **Subspace Rayleigh bound for the reduced weight inverse** (Appendix line 583):
for $W \succ 0$ and orthonormal-column $B$ ($B^\top B = I$),
$\|(B^\top W B)^{-1}\|_2 \le \|W^{-1}\|_2$. -/
theorem norm_inv_transpose_mul_posDef_mul_le [Nonempty d] {W : Matrix n n ℝ}
    {B : Matrix n d ℝ} (hW : W.PosDef) (hB : Bᵀ * B = 1) :
    ‖(Bᵀ * W * B)⁻¹‖ ≤ ‖W⁻¹‖ := by
  have hB_inj : Function.Injective B.mulVec := fun x y hxy ↦ by
    have h := congrArg (Bᵀ *ᵥ ·) hxy
    simpa [mulVec_mulVec, hB] using h
  set W_B := Bᵀ * W * B
  have hWB : W_B.PosDef := posDef_transpose_mul_posDef_mul hW hB_inj
  have hWBinv : W_B⁻¹.PosDef := hWB.inv
  let i₀ : Fin (Fintype.card d) := ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let j₀ : d := e i₀
  have hnorm_WBinv : ‖W_B⁻¹‖ = hWBinv.isHermitian.eigenvalues j₀ := by
    rw [hWBinv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    simp only [Matrix.IsHermitian.eigenvalues, j₀, e, Equiv.symm_apply_apply]
    rfl
  let v : EuclideanSpace ℝ d := hWBinv.isHermitian.eigenvectorBasis j₀
  have hv_norm : ‖v‖ = 1 := hWBinv.isHermitian.eigenvectorBasis.norm_eq_one j₀
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    calc v.ofLp ⬝ᵥ v.ofLp = ⟪v, v⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      _ = 1 := by rw [hv_norm, one_pow]
  have heig : W_B⁻¹ *ᵥ v.ofLp = ‖W_B⁻¹‖ • v.ofLp := by
    rw [hnorm_WBinv]
    exact hWBinv.isHermitian.mulVec_eigenvectorBasis j₀
  have hdetWB : IsUnit W_B.det := (isUnit_iff_isUnit_det _).mp hWB.isUnit
  have hWBv : v.ofLp = ‖W_B⁻¹‖ • (W_B *ᵥ v.ofLp) := by
    have h := congrArg (W_B *ᵥ ·) heig
    rw [mulVec_mulVec, mul_nonsing_inv _ hdetWB, one_mulVec, mulVec_smul] at h
    exact h
  have hprod_one : ‖W_B⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp)) = 1 := by
    have h := congrArg (v.ofLp ⬝ᵥ ·) hWBv
    simpa [dotProduct_smul, smul_eq_mul, hv_dot] using h.symm
  let w : EuclideanSpace ℝ n := toEuclideanLin B v
  have hw_ofLp : w.ofLp = B *ᵥ v.ofLp := rfl
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    have hnorm_w : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hnorm_w, hw_ofLp, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hB, one_mulVec,
      hv_dot]
  have hW_sqrt_sq : CFC.sqrt W * CFC.sqrt W = W :=
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hW_sqrt_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq]
  have hdet_sqrtW : IsUnit (CFC.sqrt W).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpos := hW.det_pos
    rw [← hW_sqrt_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let u : EuclideanSpace ℝ n := toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt W) w
  have hu_norm_sq : ‖u‖ ^ 2 = v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp) := by
    have hnorm_u : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hnorm_u, ofLp_toEuclideanCLM, hw_ofLp, dotProduct_mulVec, ← mulVec_transpose,
      hW_sqrt_symm, mulVec_mulVec, hW_sqrt_sq, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mulVec_mulVec, dotProduct_comm]
  have hw_rec : w = toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt W)⁻¹ u := by
    apply WithLp.ofLp_injective 2
    change w.ofLp = (CFC.sqrt W)⁻¹ *ᵥ (CFC.sqrt W *ᵥ w.ofLp)
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet_sqrtW, one_mulVec]
  have h1_le : 1 ≤ ‖W⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp)) := by
    have hle : ‖w‖ ≤ ‖(CFC.sqrt W)⁻¹‖ * ‖u‖ := by
      conv_lhs => rw [hw_rec]
      rw [← l2_opNorm_toEuclideanCLM (CFC.sqrt W)⁻¹]
      exact (toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt W)⁻¹).le_opNorm u
    have hsq := mul_self_le_mul_self (norm_nonneg w) hle
    calc 1 = ‖w‖ ^ 2 := hw_norm_sq.symm
      _ ≤ (‖(CFC.sqrt W)⁻¹‖ * ‖u‖) ^ 2 := by simpa [sq] using hsq
      _ = ‖(CFC.sqrt W)⁻¹‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
      _ = ‖W⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp)) := by
          rw [norm_inv_cfcSqrt_sq_eq_norm_inv hW, hu_norm_sq]
  calc ‖W_B⁻¹‖ = ‖W_B⁻¹‖ * 1 := (mul_one _).symm
    _ ≤ ‖W_B⁻¹‖ * (‖W⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp))) :=
        mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
    _ = ‖W⁻¹‖ * (‖W_B⁻¹‖ * (v.ofLp ⬝ᵥ (W_B *ᵥ v.ofLp))) := by ring
    _ = ‖W⁻¹‖ := by rw [hprod_one, mul_one]

/-- For a square matrix `A : Matrix d d ℝ` and any vector
`u : EuclideanSpace ℝ d`, $\sigma_{\min}(A) \|u\|_2 \le \|A u\|_2$. -/
theorem sigmaMin_mul_norm_le_norm_toEuclideanLin (A : Matrix d d ℝ)
    (u : EuclideanSpace ℝ d) :
    sigmaMin A * ‖u‖ ≤ ‖toEuclideanLin A u‖ := by
  refine (toEuclideanLin A).singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  exfalso
  apply hi
  have hlt : (i : ℕ) < Fintype.card d := by
    simpa [finrank_euclideanSpace] using i.isLt
  exact Nat.le_sub_one_of_lt hlt

/-- **Condition-number singular-value formula** (Section III.A, line 302): for every invertible
square matrix `W : Matrix d d ℝ` (`[Nonempty d]`),
$\kappa(W) = \|W\|_2 \|W^{-1}\|_2 = \sigma_{\max}(W) / \sigma_{\min}(W)$. -/
theorem l2CondNumber_eq_sigmaMax_div_sigmaMin [Nonempty d] {W : Matrix d d ℝ} (hW : IsUnit W) :
    W.l2CondNumber = sigmaMax W / sigmaMin W := by
  have hG : (W * Wᴴ).IsHermitian := isHermitian_mul_conjTranspose_self W
  let i_last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let j_min : d := e i_last
  have heig_val : hG.eigenvalues j_min = sigmaMin W ^ 2 := by
    rw [sq_sigmaMin_eq_eigenvalues₀_last W]
    simp only [Matrix.IsHermitian.eigenvalues, j_min, e, Equiv.symm_apply_apply]
    rfl
  let v : EuclideanSpace ℝ d := hG.eigenvectorBasis j_min
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one j_min
  have heig_vec : (W * Wᵀ) *ᵥ v.ofLp = (sigmaMin W ^ 2) • v.ofLp := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← heig_val]
    exact hG.mulVec_eigenvectorBasis j_min
  let u : EuclideanSpace ℝ d := toEuclideanLin Wᵀ v
  have hu_norm_sq : ‖u‖ ^ 2 = sigmaMin W ^ 2 := by
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      calc v.ofLp ⬝ᵥ v.ofLp = ⟪v, v⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
        _ = 1 := by rw [hv_norm, one_pow]
    calc ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = (Wᵀ *ᵥ v.ofLp) ⬝ᵥ (Wᵀ *ᵥ v.ofLp) := rfl
      _ = v.ofLp ⬝ᵥ ((W * Wᵀ) *ᵥ v.ofLp) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
            dotProduct_comm]
      _ = sigmaMin W ^ 2 := by rw [heig_vec, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have hu_norm : ‖u‖ = sigmaMin W :=
    (sq_eq_sq₀ (norm_nonneg u) (sigmaMin_nonneg W)).mp hu_norm_sq
  have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW
  have hdetWt : IsUnit Wᵀ.det := by rwa [det_transpose]
  have hσ_pos : 0 < sigmaMin W := by
    refine lt_of_le_of_ne (sigmaMin_nonneg W) fun h0 ↦ ?_
    have hu0 : u = 0 := norm_eq_zero.mp (hu_norm.trans h0.symm)
    have hv0 : v.ofLp = 0 := by
      calc v.ofLp = ((Wᵀ)⁻¹ * Wᵀ) *ᵥ v.ofLp := by rw [nonsing_inv_mul Wᵀ hdetWt, one_mulVec]
        _ = (Wᵀ)⁻¹ *ᵥ u.ofLp := by rw [← mulVec_mulVec]; rfl
        _ = 0 := by rw [hu0, WithLp.ofLp_zero, mulVec_zero]
    have hv1 : ‖v‖ = 0 := norm_eq_zero.mpr (WithLp.ofLp_injective 2 hv0)
    linarith
  have hinv_le : ‖W⁻¹‖ ≤ (sigmaMin W)⁻¹ := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun x ↦ ?_
    have hle := sigmaMin_mul_norm_le_norm_toEuclideanLin W (toEuclideanLin W⁻¹ x)
    have hcancel : toEuclideanLin W (toEuclideanLin W⁻¹ x) = x := by
      apply WithLp.ofLp_injective 2
      change W *ᵥ (W⁻¹ *ᵥ x.ofLp) = x.ofLp
      rw [mulVec_mulVec, mul_nonsing_inv W hdetW, one_mulVec]
    rw [hcancel] at hle
    have h1 : sigmaMin W * ‖toEuclideanCLM (n := d) (𝕜 := ℝ) W⁻¹ x‖ ≤ ‖x‖ := hle
    calc ‖toEuclideanCLM (n := d) (𝕜 := ℝ) W⁻¹ x‖
        = (sigmaMin W)⁻¹ * (sigmaMin W * ‖toEuclideanCLM (n := d) (𝕜 := ℝ) W⁻¹ x‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul]
      _ ≤ (sigmaMin W)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hσ_pos.le)
  have hle_inv : (sigmaMin W)⁻¹ ≤ ‖W⁻¹‖ := by
    have hrec : toEuclideanLin (Wᵀ)⁻¹ u = v := by
      apply WithLp.ofLp_injective 2
      change (Wᵀ)⁻¹ *ᵥ (Wᵀ *ᵥ v.ofLp) = v.ofLp
      rw [mulVec_mulVec, nonsing_inv_mul Wᵀ hdetWt, one_mulVec]
    have hnorm_tr : ‖(Wᵀ)⁻¹‖ = ‖W⁻¹‖ := by
      rw [← transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have h1 : 1 ≤ ‖W⁻¹‖ * sigmaMin W := by
      have h := (Wᵀ)⁻¹.l2_opNorm_mulVec u
      have heq : (EuclideanSpace.equiv d ℝ).symm ((Wᵀ)⁻¹ *ᵥ u.ofLp) = v := hrec
      rw [heq, hv_norm, hnorm_tr, hu_norm] at h
      exact h
    calc (sigmaMin W)⁻¹ = 1 * (sigmaMin W)⁻¹ := (one_mul _).symm
      _ ≤ (‖W⁻¹‖ * sigmaMin W) * (sigmaMin W)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hσ_pos.le)
      _ = ‖W⁻¹‖ := by rw [mul_assoc, mul_inv_cancel₀ hσ_pos.ne', mul_one]
  have hinv_eq : ‖W⁻¹‖ = (sigmaMin W)⁻¹ := le_antisymm hinv_le hle_inv
  rw [W.l2CondNumber_def, ← sigmaMax_eq_norm, hinv_eq, div_eq_mul_inv]

/-- **Similarity comparison between $\sigma_{\min}(W_B S S^\top)$ and
$\sigma_{\min}^2(W_B^{1/2} S)$**: for $W_B \succ 0$ and any $S : \mathrm{Matrix}\ d\ D\ \mathbb{R}$
(`[Nonempty d]`),
$$\sigma_{\min}(W_B S S^\top) \le \sigma_{\min}^2(W_B^{1/2} S).$$ -/
theorem sigmaMin_mul_self_transpose_le_sq_sigmaMin_cfcSqrt_mul [Nonempty d]
    {W_B : Matrix d d ℝ} (hWB : W_B.PosDef) (S : Matrix d D ℝ) :
    sigmaMin (W_B * (S * Sᵀ)) ≤ sigmaMin (CFC.sqrt W_B * S) ^ 2 := by
  set M := CFC.sqrt W_B * S
  set G := M * Mᴴ
  have hG : G.IsHermitian := isHermitian_mul_conjTranspose_self M
  have hWB_sqrt_sq : CFC.sqrt W_B * CFC.sqrt W_B = W_B :=
    CFC.sqrt_mul_sqrt_self W_B hWB.posSemidef.nonneg
  have hWB_sqrt_symm : (CFC.sqrt W_B)ᵀ = CFC.sqrt W_B := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_B)).isHermitian.eq]
  have hG_eq : G = CFC.sqrt W_B * (S * Sᵀ) * CFC.sqrt W_B := by
    calc M * Mᴴ = (CFC.sqrt W_B * S) * (Sᵀ * (CFC.sqrt W_B)ᵀ) := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]
      _ = CFC.sqrt W_B * (S * Sᵀ) * CFC.sqrt W_B := by
          rw [hWB_sqrt_symm]; simp only [Matrix.mul_assoc]
  let i_last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  let j_min : d := e i_last
  have heig_val : hG.eigenvalues j_min = sigmaMin M ^ 2 := by
    rw [sq_sigmaMin_eq_eigenvalues₀_last M]
    simp only [Matrix.IsHermitian.eigenvalues, j_min, e, Equiv.symm_apply_apply]
    rfl
  let v : EuclideanSpace ℝ d := hG.eigenvectorBasis j_min
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one j_min
  have heig_vec : G *ᵥ v.ofLp = (sigmaMin M ^ 2) • v.ofLp := by
    rw [← heig_val]
    exact hG.mulVec_eigenvectorBasis j_min
  let u : EuclideanSpace ℝ d := toEuclideanLin (CFC.sqrt W_B) v
  have hdet_sqrt : IsUnit (CFC.sqrt W_B).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hpos := hWB.det_pos
    rw [← hWB_sqrt_sq, det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hv0 : v.ofLp = 0 := by
      calc v.ofLp = ((CFC.sqrt W_B)⁻¹ * CFC.sqrt W_B) *ᵥ v.ofLp := by
            rw [nonsing_inv_mul _ hdet_sqrt, one_mulVec]
        _ = (CFC.sqrt W_B)⁻¹ *ᵥ u.ofLp := by rw [← mulVec_mulVec]; rfl
        _ = 0 := by rw [hu0, WithLp.ofLp_zero, mulVec_zero]
    have hnorm0 : ‖v‖ = 0 := by
      rw [norm_eq_zero]
      exact WithLp.ofLp_injective 2 hv0
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hAu : toEuclideanLin (W_B * (S * Sᵀ)) u = (sigmaMin M ^ 2) • u := by
    apply WithLp.ofLp_injective 2
    change (W_B * (S * Sᵀ)) *ᵥ (CFC.sqrt W_B *ᵥ v.ofLp) =
      (sigmaMin M ^ 2) • (CFC.sqrt W_B *ᵥ v.ofLp)
    have hmul : (W_B * (S * Sᵀ)) * CFC.sqrt W_B = CFC.sqrt W_B * G := by
      calc (W_B * (S * Sᵀ)) * CFC.sqrt W_B
          = (CFC.sqrt W_B * CFC.sqrt W_B) * (S * Sᵀ) * CFC.sqrt W_B := by rw [hWB_sqrt_sq]
        _ = CFC.sqrt W_B * G := by rw [hG_eq]; simp only [Matrix.mul_assoc]
    rw [mulVec_mulVec, hmul, ← mulVec_mulVec, heig_vec, mulVec_smul]
  have hle := sigmaMin_mul_norm_le_norm_toEuclideanLin (W_B * (S * Sᵀ)) u
  rw [hAu, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hle
  exact le_of_mul_le_mul_right hle hu_pos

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

/-- For any matrix `S : Matrix d D ℝ` (`[Nonempty d]`),
$\sigma_{\min}(S S^\top) = \sigma_{\min}^2(S)$. -/
theorem sigmaMin_mul_transpose_self_eq_sq [Nonempty d] (S : Matrix d D ℝ) :
    sigmaMin (S * Sᵀ) = sigmaMin S ^ 2 := by
  have hG : (S * Sᴴ).IsHermitian := isHermitian_mul_conjTranspose_self S
  have hSS : S * Sᵀ = S * Sᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
  have hlt : Fintype.card d - 1 < Fintype.card d := Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hnonneg : 0 ≤ sigmaMin (S * Sᵀ) := sigmaMin_nonneg _
  refine (sq_eq_sq₀ hnonneg (sq_nonneg (sigmaMin S))).mp ?_
  rw [sq_sigmaMin_eq_eigenvalues₀_last (S * Sᵀ), sq_sigmaMin_eq_eigenvalues₀_last S]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  have hanti : Antitone (fun k : Fin (Fintype.card d) ↦ (hG.eigenvalues₀ k) ^ 2) := by
    intro a b hab
    have hnonneg_b : 0 ≤ hG.eigenvalues₀ b := by
      have h : hG.eigenvalues (e b) = hG.eigenvalues₀ b := by
        simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
      rw [← h]
      exact (posSemidef_self_mul_conjTranspose S).eigenvalues_nonneg (e b)
    exact pow_le_pow_left₀ hnonneg_b (hG.eigenvalues₀_antitone hab) 2
  have hbasis := (isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_mul_conjTranspose_self (S * Sᵀ))).eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := d))
    ((isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := d)))
    (μ := fun k ↦ (hG.eigenvalues₀ k) ^ 2) hanti
  have hfun := hbasis fun k ↦ by
    let j : d := e k
    have hk_eq : ((isSymmetric_toEuclideanLin_iff.mpr hG).eigenvectorBasis
        (finrank_euclideanSpace (𝕜 := ℝ) (ι := d)) k) = hG.eigenvectorBasis j := by
      simp [Matrix.IsHermitian.eigenvectorBasis, j, e]
    have hval_eq : hG.eigenvalues₀ k = hG.eigenvalues j := by
      simp only [Matrix.IsHermitian.eigenvalues, j, e, Equiv.symm_apply_apply]
    rw [hk_eq, hval_eq]
    apply WithLp.ofLp_injective 2
    change ((S * Sᵀ) * (S * Sᵀ)ᴴ) *ᵥ (hG.eigenvectorBasis j).ofLp =
      (hG.eigenvalues j ^ 2) • (hG.eigenvectorBasis j).ofLp
    have hsymm : (S * Sᵀ)ᴴ = S * Sᵀ := by rw [hSS, hG.eq]
    rw [hsymm, hSS, ← mulVec_mulVec, hG.mulVec_eigenvectorBasis j, mulVec_smul,
      hG.mulVec_eigenvectorBasis j, smul_smul, sq]
  exact congrFun hfun ⟨Fintype.card d - 1, hlt⟩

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

end ApproximationErrorBounds

end Papers.arxiv_2604_00900
