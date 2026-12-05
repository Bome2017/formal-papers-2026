module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SelfNormalized.PredictableDesign
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2605_17966.Defs

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Closed-Loop Statistical Bound for Koopman EDMDc

Formalization of Section 4 and Appendix C of Yue Wu, *"Control-Channel Informativity for Koopman
EDMDc under Behavior-Policy Data"* (`arXiv:2605.17966`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Regularized Schur complement block inverse and ridge error decomposition**: positive
definiteness of $S_{u|z,\lambda}$, the lower-right block
   inverse identity $(V_N^{-1})_{22} = S_{u|z,\lambda}^{-1}$, properties of the symmetric inverse
   square root $V_N^{-1/2}$ (`ridgeInvSqrt`), the operator norm identity
   $\|V_N^{-1/2} J_U\|_2 = \lambda_{\min}(S_{u|z,\lambda})^{-1/2}$, the ridge bias bound
   $\|\lambda K_\star V_N^{-1/2}\|_2 \le \sqrt{\lambda}\|K_\star\|_2$, and the closed-form
   decomposition of $\widehat B_\lambda - B_\star$.
2. **Assumption 1**: `IsAdaptedTransitionNoise`, matching the adapted
   regressor, zero conditional mean, and directional conditional sub-Gaussian transition noise
   hypotheses, with coordinate projections to `ProbabilityTheory.IsCondSubgaussian`.
3. **Multi-output self-normalized martingale concentration and Theorem 2**: covering-net-free
proof via the
   multi-output exponential supermartingale `multiSelfNormExpWeight` and a product multivariate
   Gaussian mixture, yielding Theorem 2 with explicit constant $c = \sqrt{2}$ for all
   $\lambda > 0$, $\sigma \ge 0$, and $\delta > 0$.

## Main declarations

- `Papers.arxiv_2605_17966.ridgeInvSqrt`: symmetric inverse square root $V_N^{-1/2}$.
- `Papers.arxiv_2605_17966.regSchurComplement_posDef`,
  `Papers.arxiv_2605_17966.inv_ridgeGramMatrix_toBlocks₂₂`,
  `Papers.arxiv_2605_17966.l2_opNorm_ridgeInvSqrt_mul_inj`,
  `Papers.arxiv_2605_17966.ridgeEstimatorB_sub_eq`,
  `Papers.arxiv_2605_17966.l2_opNorm_smul_ridgeInvSqrt_le`.
- `Papers.arxiv_2605_17966.IsAdaptedTransitionNoise`: Assumption 1.
- `Papers.arxiv_2605_17966.multiSelfNormExpWeight`: multi-output exponential supermartingale.
- `Papers.arxiv_2605_17966.measureReal_l2_opNorm_noise_mul_ridgeInvSqrt_gt_le`,
  `Papers.arxiv_2605_17966.thm_martingale_sqrt_two`,
  `Papers.arxiv_2605_17966.thm_martingale`: Theorem 2.
- `Papers.arxiv_2605_17966.nonvacuity_witness_thm_martingale`: non-degenerate joint
  non-vacuity witness for Assumption 1 and Theorem 2 on `Bool` with `Fin 2` dimensions and
  nonzero Rademacher transition noise.

## Source correspondence

- `main.tex`, Section 4 (lines 193–239) and Appendix C
  (lines 395–403), `arXiv:2605.17966`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Finset Filter MeasureTheory Matrix Set Topology
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Regularized Schur Complement Block Inverse and Ridge Error Decomposition -/

section RegularizedSchurAndRidge

variable {ιZ ιU ιY ιN : Type*}

private lemma self_mul_transpose_add_smul_one_posDef [Finite ιZ] [DecidableEq ιZ] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Z * Zᵀ + lam • (1 : Matrix ιZ ιZ ℝ)).PosDef := by
  rw [add_comm]
  have h2 : (Z * Zᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Z
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef h2

/-- Positive definiteness of the regularized Schur complement $S_{u|z,\lambda}$ for
$\lambda > 0$. -/
lemma regSchurComplement_posDef [Fintype ιZ] [DecidableEq ιZ] [Finite ιU] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (regSchurComplement Z U lam).PosDef := by
  classical
  have hVN : (ridgeGramMatrix Z U lam).PosDef := ridgeGramMatrix_posDef Z U hlam
  rw [ridgeGramMatrix_eq_fromBlocks] at hVN
  have hUZ : U * Zᵀ = (Z * Uᵀ)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hUZ] at hVN
  obtain ⟨hP, hS⟩ := (Matrix.PosDef.fromBlocks_iff_pinv₁₁ _ _ _).mp hVN
  rw [IsUnit.pinv_eq_inv hP.isUnit, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose] at hS
  simpa only [regSchurComplement_def, Matrix.mul_assoc] using hS

/-- Lower-right block inverse identity for the regularized Gram matrix:
$(V_N^{-1})_{22} = S_{u|z,\lambda}^{-1}$ for $\lambda > 0$. -/
lemma inv_ridgeGramMatrix_toBlocks₂₂ [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((ridgeGramMatrix Z U lam)⁻¹).toBlocks₂₂ = (regSchurComplement Z U lam)⁻¹ := by
  let A : Matrix ιZ ιZ ℝ := Z * Zᵀ + lam • 1
  let B : Matrix ιZ ιU ℝ := Z * Uᵀ
  let C : Matrix ιU ιZ ℝ := U * Zᵀ
  let D : Matrix ιU ιU ℝ := U * Uᵀ + lam • 1
  cases (self_mul_transpose_add_smul_one_posDef Z hlam).isUnit.nonempty_invertible
  have hS_unit : IsUnit (D - C * ⅟A * B) := by
    rw [invOf_eq_nonsing_inv]
    have hS_eq : D - C * A⁻¹ * B = regSchurComplement Z U lam := by
      simp only [A, B, C, D, regSchurComplement_def, Matrix.mul_assoc]
    exact hS_eq ▸ (regSchurComplement_posDef Z U hlam).isUnit
  cases hS_unit.nonempty_invertible
  let _ := Matrix.fromBlocks₁₁Invertible A B C D
  rw [ridgeGramMatrix_eq_fromBlocks]
  change ((Matrix.fromBlocks A B C D)⁻¹).toBlocks₂₂ = (regSchurComplement Z U lam)⁻¹
  rw [← invOf_eq_nonsing_inv (Matrix.fromBlocks A B C D), Matrix.invOf_fromBlocks₁₁_eq,
    Matrix.toBlocks_fromBlocks₂₂, invOf_eq_nonsing_inv, invOf_eq_nonsing_inv]
  simp only [A, B, C, D, regSchurComplement_def, Matrix.mul_assoc]

/-- Symmetric inverse square root $V_N^{-1/2} = (V_N^{-1})^{1/2}$ of the regularized Gram
matrix $V_N = \lambda I + \Phi\Phi^\top$. -/
def ridgeInvSqrt [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ :=
  CFC.sqrt (ridgeGramMatrix Z U lam)⁻¹

/-- Definitional formula for `ridgeInvSqrt`. -/
lemma ridgeInvSqrt_def [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    ridgeInvSqrt Z U lam = CFC.sqrt (ridgeGramMatrix Z U lam)⁻¹ := by rfl

lemma ridgeInvSqrt_posSemidef [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    (ridgeInvSqrt Z U lam).PosSemidef := by
  classical
  rw [ridgeInvSqrt_def]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

lemma ridgeInvSqrt_isHermitian [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    (ridgeInvSqrt Z U lam).IsHermitian :=
  (ridgeInvSqrt_posSemidef Z U lam).isHermitian

lemma ridgeInvSqrt_isSymm [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    (ridgeInvSqrt Z U lam).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (ridgeInvSqrt_isHermitian Z U lam)

lemma ridgeInvSqrt_transpose [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (lam : ℝ) :
    (ridgeInvSqrt Z U lam)ᵀ = ridgeInvSqrt Z U lam :=
  (ridgeInvSqrt_isSymm Z U lam).eq

lemma ridgeInvSqrt_mul_self [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ridgeInvSqrt Z U lam * ridgeInvSqrt Z U lam = (ridgeGramMatrix Z U lam)⁻¹ := by
  have hinv_psd : (ridgeGramMatrix Z U lam)⁻¹.PosSemidef :=
    (ridgeGramMatrix_posDef Z U hlam).inv.posSemidef
  calc ridgeInvSqrt Z U lam * ridgeInvSqrt Z U lam
    _ = CFC.sqrt (ridgeGramMatrix Z U lam)⁻¹ * (CFC.sqrt (ridgeGramMatrix Z U lam)⁻¹)ᵀ := by
        nth_rw 2 [← ridgeInvSqrt_transpose Z U lam]; rw [ridgeInvSqrt_def]
    _ = (ridgeGramMatrix Z U lam)⁻¹ := hinv_psd.sqrt_mul_transpose_sqrt

private lemma fromRows_zero_one_transpose_mul_mul [Fintype ιZ] [Fintype ιU] [DecidableEq ιU]
    (M : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ) :
    (Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1)ᵀ * M * Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1 =
      M.toBlocks₂₂ := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂]

/-- Spectral norm of the control-channel selection $V_N^{-1/2} J_U$:
$\|V_N^{-1/2} J_U\|_2 = \lambda_{\min}(S_{u|z,\lambda})^{-1/2}$ for $\lambda > 0$. -/
lemma l2_opNorm_ridgeInvSqrt_mul_inj [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] [Nonempty ιU] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ‖ridgeInvSqrt Z U lam * Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1‖ =
      (Real.sqrt (Matrix.lambdaMin (regSchurComplement Z U lam)))⁻¹ := by
  let J : Matrix (ιZ ⊕ ιU) ιU ℝ := Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1
  have hgram : (ridgeInvSqrt Z U lam * J)ᵀ * (ridgeInvSqrt Z U lam * J) =
      (regSchurComplement Z U lam)⁻¹ := by
    calc (ridgeInvSqrt Z U lam * J)ᵀ * (ridgeInvSqrt Z U lam * J)
      _ = Jᵀ * ((ridgeInvSqrt Z U lam)ᵀ * ridgeInvSqrt Z U lam) * J := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Jᵀ * (ridgeGramMatrix Z U lam)⁻¹ * J := by
          rw [ridgeInvSqrt_transpose, ridgeInvSqrt_mul_self Z U hlam]
      _ = ((ridgeGramMatrix Z U lam)⁻¹).toBlocks₂₂ := fromRows_zero_one_transpose_mul_mul _
      _ = (regSchurComplement Z U lam)⁻¹ := inv_ridgeGramMatrix_toBlocks₂₂ Z U hlam
  have hS : (regSchurComplement Z U lam).PosDef := regSchurComplement_posDef Z U hlam
  have hsq : ‖ridgeInvSqrt Z U lam * J‖ ^ 2 =
      (Matrix.lambdaMin (regSchurComplement Z U lam))⁻¹ := by
    rw [Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self hgram.symm,
      hS.l2_opNorm_inv_eq_inv_minEigenvalue, lambdaMin_eq_minEigenvalue hS.isHermitian]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_inv]

/-- Ridge estimator error decomposition on the $B$-block:
under $Y = A_\star Z + B_\star U + R + E$ and $\lambda > 0$,
$\widehat B_\lambda - B_\star = (E \Phi^\top V_N^{-1/2} + R \Phi^\top V_N^{-1/2} -
\lambda K_\star V_N^{-1/2})(V_N^{-1/2} J_U)$. -/
lemma ridgeEstimatorB_sub_eq [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y R E : Matrix ιY ιN ℝ)
    (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hY : Y = A_star * Z + B_star * U + R + E) :
    ridgeEstimatorB Z U Y lam - B_star =
      (E * (jointFeatureMatrix Z U)ᵀ * ridgeInvSqrt Z U lam +
          R * (jointFeatureMatrix Z U)ᵀ * ridgeInvSqrt Z U lam -
          lam • Matrix.fromCols A_star B_star * ridgeInvSqrt Z U lam) *
        (ridgeInvSqrt Z U lam * Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1) := by
  let Phi := jointFeatureMatrix Z U
  let K_star := Matrix.fromCols A_star B_star
  let J : Matrix (ιZ ⊕ ιU) ιU ℝ := Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1
  let V_inv_sqrt := ridgeInvSqrt Z U lam
  have hY_eq : Y = K_star * Phi + R + E := by
    dsimp only [K_star, Phi]; rw [hY, jointFeatureMatrix_def, Matrix.fromCols_mul_fromRows]
  have hVN_det : IsUnit (ridgeGramMatrix Z U lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (ridgeGramMatrix_isUnit Z U hlam)
  have hK_mul : K_star =
      (lam • K_star + K_star * Phi * Phiᵀ) * (ridgeGramMatrix Z U lam)⁻¹ := by
    calc K_star = K_star * (ridgeGramMatrix Z U lam * (ridgeGramMatrix Z U lam)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hVN_det, Matrix.mul_one]
      _ = (lam • K_star + K_star * Phi * Phiᵀ) * (ridgeGramMatrix Z U lam)⁻¹ := by
          dsimp only [Phi]
          rw [ridgeGramMatrix_def, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul,
            Matrix.mul_one, Matrix.mul_assoc]
  have hK_sub : ridgeEstimator Z U Y lam - K_star =
      (E * Phiᵀ * V_inv_sqrt + R * Phiᵀ * V_inv_sqrt - lam • K_star * V_inv_sqrt) *
        V_inv_sqrt := by
    calc ridgeEstimator Z U Y lam - K_star
      _ = (Y * Phiᵀ - (lam • K_star + K_star * Phi * Phiᵀ)) * (ridgeGramMatrix Z U lam)⁻¹ := by
          conv_lhs => rw [ridgeEstimator_def]; rhs; rw [hK_mul]
          rw [Matrix.sub_mul]
      _ = (E * Phiᵀ + R * Phiᵀ - lam • K_star) * (V_inv_sqrt * V_inv_sqrt) := by
          rw [← ridgeInvSqrt_mul_self Z U hlam]; congr 1
          rw [hY_eq, Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]; abel
      _ = _ := by simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  have hKJ : K_star * J = B_star := by
    dsimp only [K_star, J]
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
  rw [ridgeEstimatorB_eq_mul_inj]
  nth_rw 1 [← hKJ]
  rw [← Matrix.sub_mul, hK_sub, Matrix.mul_assoc]

/-- Spectral norm upper bound $\|V_N^{-1/2}\|_2 \le \lambda^{-1/2}$ for $\lambda > 0$. -/
lemma l2_opNorm_ridgeInvSqrt_le [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖ridgeInvSqrt Z U lam‖ ≤ (Real.sqrt lam)⁻¹ := by
  have hVN_pd := ridgeGramMatrix_posDef Z U hlam
  have hPhi_psd : (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (jointFeatureMatrix Z U)
  have hlower : ∀ x : EuclideanSpace ℝ (ιZ ⊕ ιU),
      lam * ‖x‖ ^ 2 ≤ ⟪x, (ridgeGramMatrix Z U lam).toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hdot : ⟪x, (ridgeGramMatrix Z U lam).toEuclideanLin x⟫_ℝ = lam * ‖x‖ ^ 2 +
        x.ofLp ⬝ᵥ (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) *ᵥ x.ofLp := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, ridgeGramMatrix_def,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    have hnn : 0 ≤ x.ofLp ⬝ᵥ (jointFeatureMatrix Z U * (jointFeatureMatrix Z U)ᵀ) *ᵥ x.ofLp := by
      simpa only [star_trivial] using hPhi_psd.dotProduct_mulVec_nonneg x.ofLp
    linarith
  have hinv_le : ‖(ridgeGramMatrix Z U lam)⁻¹‖ ≤ lam⁻¹ := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le
      (inv_nonneg.mpr hlam.le) fun y ↦ ?_
    let x : EuclideanSpace ℝ (ιZ ⊕ ιU) := (ridgeGramMatrix Z U lam)⁻¹.toEuclideanLin y
    have hx : (ridgeGramMatrix Z U lam).toEuclideanLin x = y := by
      dsimp only [x]; rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
      exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hVN_pd.det_pos.ne' y
    have hxy : lam * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := calc
      lam * ‖x‖ ^ 2 ≤ ⟪x, (ridgeGramMatrix Z U lam).toEuclideanLin x⟫_ℝ := hlower x
      _ = ⟪x, y⟫_ℝ := by rw [hx]
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ = ‖y‖ * ‖x‖ := mul_comm _ _
    rcases (norm_nonneg x).eq_or_lt with hx0 | hx_pos
    · change ‖x‖ ≤ lam⁻¹ * ‖y‖; rw [← hx0]; positivity
    · change ‖x‖ ≤ lam⁻¹ * ‖y‖; rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
      exact le_of_mul_le_mul_right (by nlinarith) hx_pos
  have hsq : ‖ridgeInvSqrt Z U lam‖ ^ 2 ≤ lam⁻¹ := by
    have hmul : (ridgeGramMatrix Z U lam)⁻¹ =
        (ridgeInvSqrt Z U lam)ᵀ * ridgeInvSqrt Z U lam := by
      rw [ridgeInvSqrt_transpose, ridgeInvSqrt_mul_self Z U hlam]
    rwa [Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self hmul]
  calc ‖ridgeInvSqrt Z U lam‖
    _ = Real.sqrt (‖ridgeInvSqrt Z U lam‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt lam⁻¹ := Real.sqrt_le_sqrt hsq
    _ = (Real.sqrt lam)⁻¹ := Real.sqrt_inv lam

/-- Spectral norm upper bound on the ridge bias term:
$\|\lambda K_\star V_N^{-1/2}\|_2 \le \sqrt{\lambda} \|K_\star\|_2$ for $\lambda > 0$. -/
lemma l2_opNorm_smul_ridgeInvSqrt_le [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιY] [Fintype ιN] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (K_star : Matrix ιY (ιZ ⊕ ιU) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖lam • K_star * ridgeInvSqrt Z U lam‖ ≤ Real.sqrt lam * ‖K_star‖ := by
  have h1 : ‖lam • K_star * ridgeInvSqrt Z U lam‖ ≤ lam * ‖K_star‖ * ‖ridgeInvSqrt Z U lam‖ := by
    rw [Matrix.smul_mul, norm_smul, Real.norm_of_nonneg hlam.le]
    exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul K_star _) hlam.le).trans_eq (by ring)
  have hlam_eq : lam * (Real.sqrt lam)⁻¹ = Real.sqrt lam := by
    calc lam * (Real.sqrt lam)⁻¹ = (Real.sqrt lam * Real.sqrt lam) * (Real.sqrt lam)⁻¹ := by
          rw [Real.mul_self_sqrt hlam.le]
      _ = Real.sqrt lam := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam).ne', mul_one]
  exact h1.trans <| (mul_le_mul_of_nonneg_left (l2_opNorm_ridgeInvSqrt_le Z U hlam)
    (mul_nonneg hlam.le (norm_nonneg K_star))).trans_eq (by rw [mul_right_comm, hlam_eq])

/-- Deterministic $B$-block estimation error bound in terms of the noise, residual, and ridge
terms. -/
lemma norm_ridgeEstimatorB_sub_le [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU]
    [Fintype ιY] [Fintype ιN] [Nonempty ιU] (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ)
    (Y R E : Matrix ιY ιN ℝ) (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hY : Y = A_star * Z + B_star * U + R + E) :
    ‖ridgeEstimatorB Z U Y lam - B_star‖ ≤
      (‖E * (jointFeatureMatrix Z U)ᵀ * ridgeInvSqrt Z U lam‖ +
          ‖R * (jointFeatureMatrix Z U)ᵀ * ridgeInvSqrt Z U lam‖ +
          Real.sqrt lam * ‖Matrix.fromCols A_star B_star‖) /
        Real.sqrt (Matrix.lambdaMin (regSchurComplement Z U lam)) := by
  let Phi := jointFeatureMatrix Z U; let K_star := Matrix.fromCols A_star B_star
  let V_inv_sqrt := ridgeInvSqrt Z U lam
  let J : Matrix (ιZ ⊕ ιU) ιU ℝ := Matrix.fromRows (0 : Matrix ιZ ιU ℝ) 1
  rw [ridgeEstimatorB_sub_eq Z U Y R E A_star B_star hlam hY]
  have htri : ‖E * Phiᵀ * V_inv_sqrt + R * Phiᵀ * V_inv_sqrt - lam • K_star * V_inv_sqrt‖ ≤
      ‖E * Phiᵀ * V_inv_sqrt‖ + ‖R * Phiᵀ * V_inv_sqrt‖ + Real.sqrt lam * ‖K_star‖ :=
    (norm_sub_le _ _).trans <| add_le_add (norm_add_le _ _)
      (l2_opNorm_smul_ridgeInvSqrt_le Z U K_star hlam)
  calc ‖(E * Phiᵀ * V_inv_sqrt + R * Phiᵀ * V_inv_sqrt - lam • K_star * V_inv_sqrt) *
          (V_inv_sqrt * J)‖
    _ ≤ ‖E * Phiᵀ * V_inv_sqrt + R * Phiᵀ * V_inv_sqrt - lam • K_star * V_inv_sqrt‖ *
          ‖V_inv_sqrt * J‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖E * Phiᵀ * V_inv_sqrt‖ + ‖R * Phiᵀ * V_inv_sqrt‖ + Real.sqrt lam * ‖K_star‖) *
          ‖V_inv_sqrt * J‖ := mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    _ = _ := by rw [l2_opNorm_ridgeInvSqrt_mul_inj Z U hlam, div_eq_mul_inv]

end RegularizedSchurAndRidge

/-! ### 2. Assumption 1: Adapted Transition Noise and Sample-Matrix Bridges -/

section AdaptedNoise

variable {Ω ιZ ιU ιY ιN : Type*}

/-- **Assumption 1 (Adapted transition noise)** with respect to a
discrete-time filtration `ℱ` and measure `P`:
1. the regressors `Z_seq k` and `U_seq k` are `ℱ k`-measurable,
2. each transition noise `E_seq k` is `ℱ (k + 1)`-measurable,
3. each `E_seq k` is `P`-integrable with `P[E_seq k | ℱ k] =ᵐ[P] 0`, and
4. for every unit vector `v` and real `α`, `exp (α ⟪v, e_k⟫)` is integrable and satisfies
   `P[exp (α ⟪v, e_k⟫) | ℱ k] ≤ᵐ[P] exp (α ^ 2 * σ ^ 2 / 2)`. -/
def IsAdaptedTransitionNoise [Fintype ιY] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ))
    (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ) : Prop :=
  (∀ k, Measurable[ℱ k] (Z_seq k)) ∧
  (∀ k, Measurable[ℱ k] (U_seq k)) ∧
  (∀ k, Measurable[ℱ (k + 1)] (E_seq k)) ∧
  (∀ k, Integrable (E_seq k) P ∧ P[E_seq k | ℱ k] =ᵐ[P] 0) ∧
  (∀ k (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 → ∀ α : ℝ,
    Integrable (fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ)) P ∧
      P[fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) | ℱ k] ≤ᵐ[P]
        fun _ ↦ Real.exp (α ^ 2 * σ ^ 2 / 2))

/-- Definitional formula for `IsAdaptedTransitionNoise`. -/
lemma isAdaptedTransitionNoise_def [Fintype ιY] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Z_seq : ℕ → Ω → (ιZ → ℝ))
    (U_seq : ℕ → Ω → (ιU → ℝ)) (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ) :
    IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ =
      ((∀ k, Measurable[ℱ k] (Z_seq k)) ∧
      (∀ k, Measurable[ℱ k] (U_seq k)) ∧
      (∀ k, Measurable[ℱ (k + 1)] (E_seq k)) ∧
      (∀ k, Integrable (E_seq k) P ∧ P[E_seq k | ℱ k] =ᵐ[P] 0) ∧
      (∀ k (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 → ∀ α : ℝ,
        Integrable (fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ)) P ∧
          P[fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) | ℱ k] ≤ᵐ[P]
            fun _ ↦ Real.exp (α ^ 2 * σ ^ 2 / 2))) := by rfl

/-- Logical equivalence characterizing `IsAdaptedTransitionNoise`. -/
@[simp, grind =]
lemma isAdaptedTransitionNoise_iff [Fintype ιY] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {Z_seq : ℕ → Ω → (ιZ → ℝ)}
    {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ} :
    IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ ↔
      (∀ k, Measurable[ℱ k] (Z_seq k)) ∧
      (∀ k, Measurable[ℱ k] (U_seq k)) ∧
      (∀ k, Measurable[ℱ (k + 1)] (E_seq k)) ∧
      (∀ k, Integrable (E_seq k) P ∧ P[E_seq k | ℱ k] =ᵐ[P] 0) ∧
      (∀ k (v : EuclideanSpace ℝ ιY), ‖v‖ = 1 → ∀ α : ℝ,
        Integrable (fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ)) P ∧
          P[fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) | ℱ k] ≤ᵐ[P]
            fun _ ↦ Real.exp (α ^ 2 * σ ^ 2 / 2)) := by rfl

namespace IsAdaptedTransitionNoise

variable [Fintype ιY] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ}

lemma measurable_Z (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (k : ℕ) :
    Measurable[ℱ k] (Z_seq k) := (isAdaptedTransitionNoise_iff.mp h).1 k

lemma measurable_U (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (k : ℕ) :
    Measurable[ℱ k] (U_seq k) := (isAdaptedTransitionNoise_iff.mp h).2.1 k

lemma measurable_E (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (k : ℕ) :
    Measurable[ℱ (k + 1)] (E_seq k) := (isAdaptedTransitionNoise_iff.mp h).2.2.1 k

lemma integrable_E (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (k : ℕ) :
    Integrable (E_seq k) P := ((isAdaptedTransitionNoise_iff.mp h).2.2.2.1 k).1

lemma condExp_E_eq_zero (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (k : ℕ) :
    P[E_seq k | ℱ k] =ᵐ[P] 0 := ((isAdaptedTransitionNoise_iff.mp h).2.2.2.1 k).2

lemma integrable_exp_inner (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (k : ℕ) (v : EuclideanSpace ℝ ιY) (hv : ‖v‖ = 1) (α : ℝ) :
    Integrable (fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ)) P :=
  ((isAdaptedTransitionNoise_iff.mp h).2.2.2.2 k v hv α).1

lemma condExp_exp_inner_le (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (k : ℕ) (v : EuclideanSpace ℝ ιY) (hv : ‖v‖ = 1) (α : ℝ) :
    P[fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp (α ^ 2 * σ ^ 2 / 2) :=
  ((isAdaptedTransitionNoise_iff.mp h).2.2.2.2 k v hv α).2

/-- Every coordinate `i : ιY` of an adapted transition noise sequence satisfies
`ProbabilityTheory.IsCondSubgaussian`. -/
lemma coord_isCondSubgaussian (h : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (i : ιY) :
    ProbabilityTheory.IsCondSubgaussian ℱ P (fun k ω ↦ E_seq k ω i) σ := by
  classical
  let e : EuclideanSpace ℝ ιY := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e, Pi.single_apply]
    rw [← Real.sqrt_sq (norm_nonneg e), hsq, Real.sqrt_one]
  have he_inner : ∀ k ω, ⟪e, WithLp.toLp 2 (E_seq k ω)⟫_ℝ = E_seq k ω i := fun k ω ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e, dotProduct, star_trivial, Pi.single_apply]
  refine ProbabilityTheory.isCondSubgaussian_iff.mpr fun k ↦
    ⟨(measurable_pi_apply i).comp (h.measurable_E k), fun α ↦ ⟨?_, ?_⟩⟩
  · simpa only [he_inner] using h.integrable_exp_inner k e he_norm α
  · simpa only [he_inner] using h.condExp_exp_inner_le k e he_norm α

end IsAdaptedTransitionNoise

/-- Column-stacked sample matrix `[x_0, ..., x_{N-1}] : Matrix ι (Fin N) ℝ` from a sequence
`seq : ℕ → Ω → (ι → ℝ)`. -/
def sampleMatrix {ι : Type*} (seq : ℕ → Ω → (ι → ℝ)) (N : ℕ) (ω : Ω) : Matrix ι (Fin N) ℝ :=
  Matrix.of fun i (k : Fin N) ↦ seq k ω i

/-- Definitional formula for `sampleMatrix`. -/
lemma sampleMatrix_def {ι : Type*} (seq : ℕ → Ω → (ι → ℝ)) (N : ℕ) (ω : Ω) :
    sampleMatrix seq N ω = Matrix.of fun i (k : Fin N) ↦ seq k ω i := by rfl

/-- Entry evaluation of `sampleMatrix`. -/
@[simp, grind =]
lemma sampleMatrix_apply {ι : Type*} (seq : ℕ → Ω → (ι → ℝ)) (N : ℕ) (ω : Ω) (i : ι)
    (k : Fin N) :
    sampleMatrix seq N ω i k = seq k ω i := by rfl

/-- Joint feature regressor $\phi_k(\omega) = [z_k(\omega)^\top, u_k(\omega)^\top]^\top$ in
`EuclideanSpace ℝ (ιZ ⊕ ιU)`. -/
def jointFeatureVec (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (ιZ ⊕ ιU) :=
  WithLp.toLp 2 (Sum.elim (Z_seq k ω) (U_seq k ω))

/-- Definitional formula for `jointFeatureVec`. -/
lemma jointFeatureVec_def (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ))
    (k : ℕ) (ω : Ω) :
    jointFeatureVec Z_seq U_seq k ω = WithLp.toLp 2 (Sum.elim (Z_seq k ω) (U_seq k ω)) := by rfl

/-- Coordinate evaluation of `jointFeatureVec`. -/
@[simp, grind =]
lemma jointFeatureVec_apply (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ))
    (k : ℕ) (ω : Ω) (a : ιZ ⊕ ιU) :
    (jointFeatureVec Z_seq U_seq k ω).ofLp a = Sum.elim (Z_seq k ω) (U_seq k ω) a := by rfl

private lemma stronglyMeasurable_toLp_sum_elim [Finite ιZ] [Finite ιU]
    (m : MeasurableSpace Ω) {f : Ω → ιZ → ℝ} {g : Ω → ιU → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    StronglyMeasurable[m]
      (fun ω ↦ (WithLp.toLp 2 (Sum.elim (f ω) (g ω)) : EuclideanSpace ℝ (ιZ ⊕ ιU))) := by
  have hpi : Measurable[m] (fun ω ↦ Sum.elim (f ω) (g ω)) := measurable_pi_iff.mpr fun a ↦ by
    rcases a with i | j
    · exact (measurable_pi_apply i).comp hf
    · exact (measurable_pi_apply j).comp hg
  exact ((WithLp.measurable_toLp 2 (ιZ ⊕ ιU → ℝ)).comp hpi).stronglyMeasurable

lemma stronglyAdapted_jointFeatureVec [Finite ιZ] [Finite ιU] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)}
    (hZ : ∀ k, Measurable[ℱ k] (Z_seq k)) (hU : ∀ k, Measurable[ℱ k] (U_seq k)) :
    StronglyAdapted ℱ (jointFeatureVec Z_seq U_seq) := fun k ↦ by
  have hfun : jointFeatureVec Z_seq U_seq k = fun ω ↦
      (WithLp.toLp 2 (Sum.elim (Z_seq k ω) (U_seq k ω)) : EuclideanSpace ℝ (ιZ ⊕ ιU)) :=
    funext fun ω ↦ jointFeatureVec_def Z_seq U_seq k ω
  exact hfun ▸ stronglyMeasurable_toLp_sum_elim (ℱ k) (hZ k) (hU k)

lemma selfNormDesignMatrix_eq_ridgeGramMatrix [DecidableEq ιZ] [DecidableEq ιU]
    (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ)) (lam : ℝ) (N : ℕ) (ω : Ω) :
    ProbabilityTheory.selfNormDesignMatrix (lam • 1) (jointFeatureVec Z_seq U_seq) N ω =
      ridgeGramMatrix (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam := by
  rw [ProbabilityTheory.selfNormDesignMatrix_def, ridgeGramMatrix_def]
  congr 1; ext a b
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases a with i | i <;> rcases b with j | j <;> simp

lemma selfNormWeightedSum_eq_noise_mul_jointFeature_row
    (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ)) (E_seq : ℕ → Ω → (ιY → ℝ))
    (N : ℕ) (i : ιY) (ω : Ω) :
    ProbabilityTheory.selfNormWeightedSum (jointFeatureVec Z_seq U_seq)
        (fun k ω' ↦ E_seq k ω' i) N ω =
      WithLp.toLp 2 ((sampleMatrix E_seq N ω *
        (jointFeatureMatrix (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω))ᵀ) i) := by
  ext a
  simp only [ProbabilityTheory.selfNormWeightedSum_def, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases a with j | j <;> simp

lemma sum_selfNormDesignNormSq_eq_sum_sq_mul_ridgeInvSqrt [Fintype ιZ] [Fintype ιU]
    [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιY] [Fintype ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (E : Matrix ιY ιN ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : ιY, ProbabilityTheory.selfNormDesignNormSq (ridgeGramMatrix Z U lam)
        (WithLp.toLp 2 ((E * (jointFeatureMatrix Z U)ᵀ) i)) =
      ∑ i : ιY, ∑ b : ιZ ⊕ ιU,
        ((E * (jointFeatureMatrix Z U)ᵀ * ridgeInvSqrt Z U lam) i b) ^ 2 := by
  let M := E * (jointFeatureMatrix Z U)ᵀ; let Rsq := ridgeInvSqrt Z U lam
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : ProbabilityTheory.selfNormDesignNormSq (ridgeGramMatrix Z U lam)
      (WithLp.toLp 2 (M i)) = ‖Rsq.toEuclideanLin (WithLp.toLp 2 (M i))‖ ^ 2 := by
    rw [ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct, ← ridgeInvSqrt_mul_self Z U hlam]
    nth_rw 1 [← ridgeInvSqrt_transpose Z U lam]
    change (WithLp.toLp 2 (M i)).ofLp ⬝ᵥ (Rsqᵀ * Rsq) *ᵥ (WithLp.toLp 2 (M i)).ofLp = _
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply,
      Matrix.inner_transpose_mul_self_toEuclideanLin]
  have hvec : Rsq.toEuclideanLin (WithLp.toLp 2 (M i)) = WithLp.toLp 2 ((M * Rsq) i) := by
    ext b; simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ht := congrFun (congrFun (ridgeInvSqrt_transpose Z U lam) b) a
    rw [show Rsq b a = Rsq a b by simpa using ht.symm, mul_comm]
  rw [hnorm, hvec, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ ↦ by simp only [Real.norm_eq_abs, sq_abs, M, Rsq]

private lemma l2_opNorm_sq_le_sum_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hA_le : ‖A‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)),
      mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
  calc ‖A‖ ^ 2 ≤ (Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hA_le 2
    _ = ∑ i : m, ∑ j : n, (A i j) ^ 2 := Real.sq_sqrt hsum_nn

end AdaptedNoise

/-! ### 3. Multi-Output Exponential Supermartingale and Product Gaussian Mixture -/

section MultiOutputMixture

variable {Ω ιZ ιU ιY : Type*}

private lemma lintegral_exp_inner_const_sub_le [Fintype ιY] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ}
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (k : ℕ) (z : EuclideanSpace ℝ ιY) {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (⟪z, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖z‖ ^ 2 / 2)) ∂P ≤ P A := by
  by_cases hz : z = 0
  · subst hz
    simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, sub_self, Real.exp_zero, ENNReal.ofReal_one,
      setLIntegral_one, le_rfl]
  · let r : ℝ := ‖z‖; have hr_pos : 0 < r := norm_pos_iff.mpr hz
    let v : EuclideanSpace ℝ ιY := r⁻¹ • z
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hz_eq : z = r • v := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hinner_eq : ∀ ω, ⟪z, WithLp.toLp 2 (E_seq k ω)⟫_ℝ =
        r * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ := fun ω ↦ by rw [hz_eq, real_inner_smul_left]
    have hint := hadapt.integrable_exp_inner k v hv_norm r
    have hset_le : ∫ ω in A, Real.exp (r * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) ∂P ≤
        P.real A * Real.exp (r ^ 2 * σ ^ 2 / 2) := calc
      ∫ ω in A, Real.exp (r * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) ∂P
        = ∫ ω in A, P[fun ω' ↦ Real.exp (r * ⟪v, WithLp.toLp 2 (E_seq k ω')⟫_ℝ) | ℱ k] ω ∂P :=
          (setIntegral_condExp (ℱ.le k) hint hA).symm
      _ ≤ ∫ _ in A, Real.exp (r ^ 2 * σ ^ 2 / 2) ∂P := setIntegral_mono_ae
          integrable_condExp.integrableOn (integrableOn_const (hs := measure_ne_top P A))
          (hadapt.condExp_exp_inner_le k v hv_norm r)
      _ = P.real A * Real.exp (r ^ 2 * σ ^ 2 / 2) := by rw [setIntegral_const, smul_eq_mul]
    have hfun : (fun ω ↦ Real.exp (⟪z, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖z‖ ^ 2 / 2)) =
        fun ω ↦ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) *
          Real.exp (r * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) := by
      ext ω; rw [hinner_eq ω, ← Real.exp_add]; congr 1
      change r * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * r ^ 2 / 2 = _; ring
    have hscaled :
        ∫ ω in A, Real.exp (⟪z, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖z‖ ^ 2 / 2) ∂P ≤
          P.real A := by
      rw [hfun, integral_const_mul]
      calc Real.exp (-(r ^ 2 * σ ^ 2 / 2)) *
              ∫ ω in A, Real.exp (r * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ) ∂P
        _ ≤ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * (P.real A * Real.exp (r ^ 2 * σ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hset_le (Real.exp_pos _).le
        _ = P.real A := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hint_sub : IntegrableOn
        (fun ω ↦ Real.exp (⟪z, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖z‖ ^ 2 / 2)) A P := by
      rw [IntegrableOn, hfun]; exact (hint.const_mul _).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact (ENNReal.ofReal_le_ofReal hscaled).trans_eq <| by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P A)]

private lemma lintegral_exp_inner_finRange_sub_le [Fintype ιY] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ}
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (k : ℕ) (Z : Ω → EuclideanSpace ℝ ιY) (R : Finset (EuclideanSpace ℝ ιY))
    (hR : ∀ ω, Z ω ∈ R) (hZ : ∀ r ∈ R, MeasurableSet[ℱ k] (Z ⁻¹' {r}))
    {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (⟪Z ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Z ω‖ ^ 2 / 2)) ∂P ≤ P A := by
  classical
  let F : EuclideanSpace ℝ ιY → Ω → ℝ≥0∞ := fun r ω ↦
    ENNReal.ofReal (Real.exp (⟪r, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖r‖ ^ 2 / 2))
  have hpart : A = ⋃ r ∈ R, (A ∩ Z ⁻¹' {r}) := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun hω ↦ ⟨Z ω, hR ω, hω, rfl⟩, fun ⟨_, _, hω, _⟩ ↦ hω⟩
  have hdisj : Set.PairwiseDisjoint (R : Set (EuclideanSpace ℝ ιY)) (fun r ↦ A ∩ Z ⁻¹' {r}) :=
    fun r _ s _ hrs ↦ Set.disjoint_left.mpr fun ω ⟨_, hωr⟩ ⟨_, hωs⟩ ↦
      hrs ((hωr : Z ω = r).symm.trans hωs)
  have hmeas : ∀ r ∈ R, MeasurableSet[mΩ] (A ∩ Z ⁻¹' {r}) := fun r hr ↦
    ℱ.le k _ (hA.inter (hZ r hr))
  calc ∫⁻ ω in A, F (Z ω) ω ∂P
    _ = ∫⁻ ω in ⋃ r ∈ R, (A ∩ Z ⁻¹' {r}), F (Z ω) ω ∂P := by rw [← hpart]
    _ = ∑ r ∈ R, ∫⁻ ω in A ∩ Z ⁻¹' {r}, F (Z ω) ω ∂P := lintegral_biUnion_finset hdisj hmeas _
    _ = ∑ r ∈ R, ∫⁻ ω in A ∩ Z ⁻¹' {r}, F r ω ∂P :=
        Finset.sum_congr rfl fun r hr ↦ setLIntegral_congr_fun (hmeas r hr)
          fun ω hω ↦ by have : Z ω = r := hω.2; simp [F, this]
    _ ≤ ∑ r ∈ R, P (A ∩ Z ⁻¹' {r}) := Finset.sum_le_sum fun r hr ↦
        lintegral_exp_inner_const_sub_le hadapt k r (hA.inter (hZ r hr))
    _ = P (⋃ r ∈ R, (A ∩ Z ⁻¹' {r})) := (measure_biUnion_finset hdisj hmeas).symm
    _ = P A := by rw [← hpart]

private lemma exists_approx_euclideanFinRange [Finite ιY] [m : MeasurableSpace Ω]
    {Z : Ω → EuclideanSpace ℝ ιY} (hZ : Measurable[m] Z) :
    ∃ (Zs : ℕ → Ω → EuclideanSpace ℝ ιY) (Rs : ℕ → Finset (EuclideanSpace ℝ ιY)),
      (∀ j ω, Zs j ω ∈ Rs j) ∧ (∀ j, ∀ r ∈ Rs j, MeasurableSet[m] (Zs j ⁻¹' {r})) ∧
      (∀ j, Measurable[m] (Zs j)) ∧ (∀ ω, Tendsto (fun j ↦ Zs j ω) atTop (𝓝 (Z ω))) := by
  classical
  let _ := Fintype.ofFinite ιY
  let f := SimpleFunc.approxOn Z hZ Set.univ (0 : EuclideanSpace ℝ ιY) (Set.mem_univ 0)
  exact ⟨fun j ω ↦ f j ω, fun j ↦ (f j).range, fun j ω ↦ (f j).mem_range_self ω,
    fun j r _ ↦ (f j).measurableSet_fiber r, fun j ↦ (f j).measurable,
    fun ω ↦ SimpleFunc.tendsto_approxOn hZ (Set.mem_univ 0) (by simp)⟩

private lemma lintegral_exp_inner_measurable_sub_le [Fintype ιY] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ}
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (k : ℕ) {Z : Ω → EuclideanSpace ℝ ιY} (hZ : Measurable[ℱ k] Z)
    {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (⟪Z ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Z ω‖ ^ 2 / 2)) ∂P ≤ P A := by
  obtain ⟨Zs, Rs, hmem, hfib, hZm, hten⟩ := @exists_approx_euclideanFinRange Ω ιY _ (ℱ k) Z hZ
  let F : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ ENNReal.ofReal
    (Real.exp (⟪Zs j ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Zs j ω‖ ^ 2 / 2))
  let Flim : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (Real.exp (⟪Z ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Z ω‖ ^ 2 / 2))
  have hF_meas : ∀ j, Measurable[mΩ] (F j) := fun j ↦ by
    have hZm' : Measurable[mΩ] (Zs j) := (hZm j).mono (ℱ.le k) le_rfl
    have hEm : Measurable[mΩ] (fun ω ↦ WithLp.toLp 2 (E_seq k ω)) :=
      (WithLp.measurable_toLp 2 (ιY → ℝ)).comp
        ((hadapt.measurable_E k).mono (ℱ.le (k + 1)) le_rfl)
    exact ((continuous_inner.measurable.comp (hZm'.prodMk hEm)).sub
      ((((continuous_norm.measurable.comp hZm').pow_const 2).const_mul
        (σ ^ 2)).div_const 2)).exp.ennreal_ofReal
  have h_tendsto : ∀ ω, Tendsto (fun j ↦ F j ω) atTop (𝓝 (Flim ω)) := fun ω ↦
    ((ENNReal.continuous_ofReal.comp <| Real.continuous_exp.comp
      ((((innerSL ℝ).flip (WithLp.toLp 2 (E_seq k ω))).continuous).sub
        (((continuous_norm.pow 2).const_mul (σ ^ 2)).div_const 2))).tendsto (Z ω)).comp
      (hten ω)
  have h_eq : Flim = fun ω ↦ liminf (fun j ↦ F j ω) atTop := by
    ext ω; exact (h_tendsto ω).liminf_eq.symm
  calc ∫⁻ ω in A, Flim ω ∂P
    _ = ∫⁻ ω in A, liminf (fun j ↦ F j ω) atTop ∂P := by rw [h_eq]
    _ ≤ liminf (fun j ↦ ∫⁻ ω in A, F j ω ∂P) atTop := lintegral_liminf_le hF_meas
    _ ≤ liminf (fun _ : ℕ ↦ P A) atTop := Filter.liminf_le_liminf (Eventually.of_forall fun j ↦
        lintegral_exp_inner_finRange_sub_le hadapt k (Zs j) (Rs j) (hmem j) (hfib j) hA)
    _ = P A := Filter.liminf_const _

private lemma lintegral_mul_exp_inner_measurable_sub_le [Fintype ιY] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ}
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (k : ℕ) {Z : Ω → EuclideanSpace ℝ ιY} (hZ : Measurable[ℱ k] Z)
    {W : Ω → ℝ≥0∞} (hW : Measurable[ℱ k] W) :
    ∫⁻ ω, W ω * ENNReal.ofReal
        (Real.exp (⟪Z ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Z ω‖ ^ 2 / 2)) ∂P ≤
      ∫⁻ ω, W ω ∂P := by
  let F : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (⟪Z ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Z ω‖ ^ 2 / 2))
  have hZm : Measurable[mΩ] Z := hZ.mono (ℱ.le k) le_rfl
  have hEm : Measurable[mΩ] (fun ω ↦ WithLp.toLp 2 (E_seq k ω)) :=
    (WithLp.measurable_toLp 2 (ιY → ℝ)).comp ((hadapt.measurable_E k).mono (ℱ.le (k + 1)) le_rfl)
  have hF_meas : Measurable[mΩ] F := ((continuous_inner.measurable.comp (hZm.prodMk hEm)).sub
    ((((continuous_norm.measurable.comp hZm).pow_const 2).const_mul
      (σ ^ 2)).div_const 2)).exp.ennreal_ofReal
  refine @Measurable.ennreal_induction Ω (ℱ k)
    (fun U ↦ ∫⁻ ω, U ω * F ω ∂P ≤ ∫⁻ ω, U ω ∂P) ?_ ?_ ?_ W hW
  · intro c s hs; have hsm := ℱ.le k s hs
    have hind : (fun ω ↦ s.indicator (fun _ ↦ c) ω * F ω) = fun ω ↦ c * s.indicator F ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [lintegral_indicator_const hsm c]; simp_rw [hind]
    rw [lintegral_const_mul _ (hF_meas.indicator hsm), lintegral_indicator hsm]
    exact mul_le_mul_right (lintegral_exp_inner_measurable_sub_le hadapt k hZ hs) c
  · intro f g _ hfm _ ihf ihg; have hfm' := hfm.mono (ℱ.le k) le_rfl
    have hadd : (fun ω ↦ (f + g) ω * F ω) = (fun ω ↦ f ω * F ω) + (fun ω ↦ g ω * F ω) := by
      ext ω; simp [add_mul]
    calc ∫⁻ ω, (f + g) ω * F ω ∂P
      _ = ∫⁻ ω, ((fun ω ↦ f ω * F ω) + (fun ω ↦ g ω * F ω)) ω ∂P := by rw [hadd]
      _ = (∫⁻ ω, f ω * F ω ∂P) + ∫⁻ ω, g ω * F ω ∂P := lintegral_add_left (hfm'.fun_mul hF_meas) _
      _ ≤ (∫⁻ ω, f ω ∂P) + ∫⁻ ω, g ω ∂P := add_le_add ihf ihg
      _ = ∫⁻ ω, (f + g) ω ∂P := (lintegral_add_left hfm' g).symm
  · intro f hfm hmono ih
    have hfm' : ∀ m, Measurable[mΩ] (f m) := fun m ↦ (hfm m).mono (ℱ.le k) le_rfl
    have hsup : (fun ω ↦ (⨆ m, f m ω) * F ω) = fun ω ↦ ⨆ m, f m ω * F ω := by
      ext ω; rw [ENNReal.iSup_mul]
    calc ∫⁻ ω, (⨆ m, f m ω) * F ω ∂P
      _ = ∫⁻ ω, ⨆ m, f m ω * F ω ∂P := by rw [hsup]
      _ = ⨆ m, ∫⁻ ω, f m ω * F ω ∂P := lintegral_iSup (fun m ↦ (hfm' m).fun_mul hF_meas)
          (fun a b hab ω ↦ mul_le_mul_left (hmono hab ω) (F ω))
      _ ≤ ⨆ m, ∫⁻ ω, f m ω ∂P := iSup_mono ih
      _ = ∫⁻ ω, ⨆ m, f m ω ∂P := (lintegral_iSup hfm' hmono).symm

/-- Multi-output exponential supermartingale weight
`multiSelfNormExpWeight X E_seq σ N z ω = ∏ i, selfNormExpWeight X (E_seq · · i) σ N (z i) ω`. -/
def multiSelfNormExpWeight [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)) (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ) (N : ℕ)
    (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) (ω : Ω) : ℝ :=
  ∏ i : ιY, ProbabilityTheory.selfNormExpWeight X (fun k ω' ↦ E_seq k ω' i) σ N (z i) ω

/-- Definitional formula for `multiSelfNormExpWeight`. -/
lemma multiSelfNormExpWeight_def [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)) (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ) (N : ℕ)
    (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) (ω : Ω) :
    multiSelfNormExpWeight X E_seq σ N z ω =
      ∏ i : ιY, ProbabilityTheory.selfNormExpWeight X (fun k ω' ↦ E_seq k ω' i) σ N (z i) ω :=
  by rfl

@[simp, grind =]
lemma multiSelfNormExpWeight_zero [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)) (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ)
    (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) (ω : Ω) :
    multiSelfNormExpWeight X E_seq σ 0 z ω = 1 := by simp [multiSelfNormExpWeight_def]

lemma multiSelfNormExpWeight_nonneg [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)) (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ) (N : ℕ)
    (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) (ω : Ω) :
    0 ≤ multiSelfNormExpWeight X E_seq σ N z ω :=
  Finset.prod_nonneg fun _ _ ↦ ProbabilityTheory.selfNormExpWeight_nonneg _ _ _ _ _ _

lemma multiSelfNormExpWeight_succ [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)) (E_seq : ℕ → Ω → (ιY → ℝ)) (σ : ℝ) (N : ℕ)
    (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) (ω : Ω) :
    multiSelfNormExpWeight X E_seq σ (N + 1) z ω =
      multiSelfNormExpWeight X E_seq σ N z ω *
        Real.exp (⟪WithLp.toLp 2 (fun i ↦ ⟪z i, X N ω⟫_ℝ), WithLp.toLp 2 (E_seq N ω)⟫_ℝ -
          σ ^ 2 * ‖WithLp.toLp 2 (fun i ↦ ⟪z i, X N ω⟫_ℝ)‖ ^ 2 / 2) := by
  rw [multiSelfNormExpWeight_def, multiSelfNormExpWeight_def]
  simp_rw [ProbabilityTheory.selfNormExpWeight_succ]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, star_trivial, Real.norm_eq_abs, sq_abs, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma measurable_inner_pi_toLp [Fintype ιZ] [Fintype ιU] [Finite ιY]
    (m : MeasurableSpace Ω) {g : Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)} (hg : StronglyMeasurable[m] g)
    (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) :
    Measurable[m] (fun ω ↦ WithLp.toLp 2 (fun i ↦ ⟪z i, g ω⟫_ℝ)) := by
  let _ := Fintype.ofFinite ιY
  refine (WithLp.measurable_toLp 2 (ιY → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact (innerSL ℝ (z i)).continuous.measurable.comp hg.measurable

private lemma measurable_finset_prod_ofReal_wrt {ι : Type*} (m : MeasurableSpace Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ENNReal.ofReal (∏ i ∈ s, f i ω)) :=
  (Finset.measurable_prod s hf).ennreal_ofReal

lemma lintegral_multiSelfNormExpWeight_le_one [Fintype ιZ] [Fintype ιU] [Fintype ιY]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)} {σ : ℝ}
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (N : ℕ) (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) :
    ∫⁻ ω, ENNReal.ofReal
        (multiSelfNormExpWeight (jointFeatureVec Z_seq U_seq) E_seq σ N z ω) ∂P ≤ 1 := by
  let X := jointFeatureVec Z_seq U_seq
  have hX : StronglyAdapted ℱ X :=
    stronglyAdapted_jointFeatureVec hadapt.measurable_Z hadapt.measurable_U
  induction N with
  | zero => simp
  | succ k ih =>
    let Zk : Ω → EuclideanSpace ℝ ιY := fun ω ↦ WithLp.toLp 2 (fun i ↦ ⟪z i, X k ω⟫_ℝ)
    have hZk : Measurable[ℱ k] Zk := measurable_inner_pi_toLp (ℱ k) (hX k) z
    have hW : Measurable[ℱ k] fun ω ↦
        ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ k z ω) := by
      have hfun : (fun ω ↦ ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ k z ω)) =
          fun ω ↦ ENNReal.ofReal (∏ i : ιY, ProbabilityTheory.selfNormExpWeight X
            (fun j ω' ↦ E_seq j ω' i) σ k (z i) ω) :=
        funext fun ω ↦ by rw [multiSelfNormExpWeight_def]
      rw [hfun]
      exact measurable_finset_prod_ofReal_wrt (ℱ k) Finset.univ _ fun i _ ↦
        ProbabilityTheory.measurable_selfNormExpWeight_filtration ℱ hX
          (hadapt.coord_isCondSubgaussian i).measurable σ k (z i)
    have heq : (fun ω ↦ ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ (k + 1) z ω)) =
        fun ω ↦ ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ k z ω) * ENNReal.ofReal
          (Real.exp (⟪Zk ω, WithLp.toLp 2 (E_seq k ω)⟫_ℝ - σ ^ 2 * ‖Zk ω‖ ^ 2 / 2)) := by
      ext ω; rw [multiSelfNormExpWeight_succ,
        ENNReal.ofReal_mul (multiSelfNormExpWeight_nonneg _ _ _ _ _ _)]
    exact heq ▸ (lintegral_mul_exp_inner_measurable_sub_le hadapt k hZk hW).trans ih

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] {f : Fin n → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ∫⁻ x : Fin (n + 1) → E, ∏ i, f i (x i) ∂(Measure.pi μ)
      _ = ∫⁻ x : E × (Fin n → E), f 0 x.1 * ∏ j : Fin n, f j.succ (x.2 j)
            ∂((μ 0).prod (Measure.pi fun j ↦ μ j.succ)) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂(μ 0)) *
            ∫⁻ y : Fin n → E, ∏ j : Fin n, f j.succ (y j) ∂(Measure.pi fun j ↦ μ j.succ) := by
          have hg : Measurable (fun y : Fin n → E ↦ ∏ j : Fin n, f j.succ (y j)) :=
            Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
              (hf j.succ).comp (measurable_pi_apply j)
          exact lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun (j : Fin n) ↦ μ j.succ)
            (hf 0).aemeasurable hg.aemeasurable
      _ = (∫⁻ x, f 0 x ∂(μ 0)) * ∏ j : Fin n, ∫⁻ x, f j.succ x ∂(μ j.succ) := by
          rw [ih (fun j ↦ μ j.succ) (fun j ↦ hf j.succ)]
      _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

private lemma lintegral_fintype_prod_eq_prod {κ : Type*} [Fintype κ] {E : Type*}
    [MeasurableSpace E] (μ : κ → Measure E) [∀ i, SigmaFinite (μ i)]
    {f : κ → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : κ → E, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin κ).symm
  rw [← (measurePreserving_piCongrLeft (α := fun _ : κ ↦ E) (μ := μ) e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq_prod (fun j ↦ μ (e j)) (fun j ↦ hf (e j))

private lemma measurable_uncurry_multiSelfNormExpWeight_scaled
    [Fintype ιZ] [Fintype ιU] [Fintype ιY] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU))
    (E_seq : ℕ → Ω → (ιY → ℝ)) (hX : StronglyAdapted ℱ X)
    (hE : ∀ i k, Measurable[ℱ (k + 1)] (fun ω ↦ E_seq k ω i))
    (σ : ℝ) (N : ℕ) :
    Measurable (Function.uncurry fun (ω : Ω) (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦
      ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ N (fun i ↦ σ⁻¹ • z i) ω)) := by
  have hcoord : ∀ i : ιY, Measurable (fun p : Ω × (ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦
      ProbabilityTheory.selfNormExpWeight X (fun k ω' ↦ E_seq k ω' i) σ N
        (σ⁻¹ • p.2 i) p.1) := fun i ↦ by
    have hsum := (ProbabilityTheory.measurable_selfNormWeightedSum_filtration
      ℱ hX (hE i) N).mono (ℱ.le N) le_rfl
    have hz : Measurable (fun p : Ω × (ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦ σ⁻¹ • p.2 i) :=
      ((measurable_pi_apply i).comp measurable_snd).const_smul σ⁻¹
    have h1 : Measurable fun p : Ω × (ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦
        ⟪σ⁻¹ • p.2 i, ProbabilityTheory.selfNormWeightedSum X
          (fun k ω' ↦ E_seq k ω' i) N p.1⟫_ℝ :=
      continuous_inner.measurable.comp (hz.prodMk (hsum.comp measurable_fst))
    have h2 : Measurable fun p : Ω × (ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦
        ∑ k ∈ Finset.range N, ⟪σ⁻¹ • p.2 i, X k p.1⟫_ℝ ^ 2 :=
      Finset.measurable_sum _ fun k _ ↦ (continuous_inner.measurable.comp
        (hz.prodMk (((hX k).measurable.mono (ℱ.le k) le_rfl).comp measurable_fst))).pow_const 2
    simp_rw [ProbabilityTheory.selfNormExpWeight_def]
    exact (h1.sub ((h2.const_mul (σ ^ 2)).div_const 2)).exp
  have hprod : Measurable (fun p : Ω × (ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦
      ∏ i : ιY, ProbabilityTheory.selfNormExpWeight X (fun k ω' ↦ E_seq k ω' i) σ N
        (σ⁻¹ • p.2 i) p.1) := Finset.measurable_prod Finset.univ fun i _ ↦ hcoord i
  have hfun : (Function.uncurry fun (ω : Ω) (z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦
        ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ N (fun i ↦ σ⁻¹ • z i) ω)) =
      fun p : Ω × (ιY → EuclideanSpace ℝ (ιZ ⊕ ιU)) ↦ ENNReal.ofReal (∏ i : ιY,
        ProbabilityTheory.selfNormExpWeight X (fun k ω' ↦ E_seq k ω' i) σ N
          (σ⁻¹ • p.2 i) p.1) :=
    funext fun p ↦ by rw [Function.uncurry_apply_pair, multiSelfNormExpWeight_def]
  exact hfun ▸ hprod.ennreal_ofReal

private lemma ofReal_prod_selfNormExpMixture_eq_lintegral
    [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιY]
    {V : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ (ιZ ⊕ ιU)) (E_seq : ℕ → Ω → (ιY → ℝ))
    {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal (∏ i : ιY,
      ProbabilityTheory.selfNormExpMixture V X (fun k ω' ↦ E_seq k ω' i) σ N ω) =
      ∫⁻ z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU), ENNReal.ofReal
        (multiSelfNormExpWeight X E_seq σ N (fun i ↦ σ⁻¹ • z i) ω)
          ∂(Measure.pi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 V⁻¹) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    ProbabilityTheory.selfNormExpMixture_nonneg _ _ _ _ _ _]
  have hof_pt : ∀ z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU),
      ENNReal.ofReal (multiSelfNormExpWeight X E_seq σ N (fun i ↦ σ⁻¹ • z i) ω) =
        ∏ i : ιY, ENNReal.ofReal (ProbabilityTheory.selfNormExpWeight X
          (fun k ω' ↦ E_seq k ω' i) σ N (σ⁻¹ • z i) ω) := fun z ↦ by
    rw [multiSelfNormExpWeight_def]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      ProbabilityTheory.selfNormExpWeight_nonneg _ _ _ _ _ _
  simp_rw [hof_pt]
  have hf_meas : ∀ i : ιY, Measurable (fun x : EuclideanSpace ℝ (ιZ ⊕ ιU) ↦
      ENNReal.ofReal (ProbabilityTheory.selfNormExpWeight X
        (fun k ω' ↦ E_seq k ω' i) σ N (σ⁻¹ • x) ω)) := fun i ↦ by
    refine (ENNReal.continuous_ofReal.comp ?_).measurable
    simp only [ProbabilityTheory.selfNormExpWeight_def]
    refine Real.continuous_exp.comp ?_
    have hsm : Continuous fun x : EuclideanSpace ℝ (ιZ ⊕ ιU) ↦ σ⁻¹ • x :=
      continuous_const_smul σ⁻¹
    have h1 : Continuous fun x : EuclideanSpace ℝ (ιZ ⊕ ιU) ↦
        ⟪σ⁻¹ • x, ProbabilityTheory.selfNormWeightedSum X (fun k ω' ↦ E_seq k ω' i) N ω⟫_ℝ :=
      ((innerSL ℝ).flip _).continuous.comp hsm
    have h2 : Continuous fun x : EuclideanSpace ℝ (ιZ ⊕ ιU) ↦
        ∑ k ∈ Finset.range N, ⟪σ⁻¹ • x, X k ω⟫_ℝ ^ 2 :=
      continuous_finsetSum _ fun k _ ↦ (((innerSL ℝ).flip (X k ω)).continuous.comp hsm).pow 2
    exact h1.sub ((h2.const_mul (σ ^ 2)).div_const 2)
  rw [lintegral_fintype_prod_eq_prod _ hf_meas]
  exact Finset.prod_congr rfl fun i _ ↦
    ProbabilityTheory.ofReal_selfNormExpMixture_eq_lintegral hV X _ hσ N ω

/-- Product Gaussian mixture supermartingale expectation bound:
$\mathbb{E}\left[\prod_{i=1}^q \mathrm{selfNormExpMixture}_i(N)\right] \le 1$ for
$\lambda > 0$ and $\sigma > 0$. -/
lemma lintegral_prod_selfNormExpMixture_le_one [Fintype ιZ] [Fintype ιU] [DecidableEq ιZ]
    [DecidableEq ιU] [Fintype ιY] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_seq : ℕ → Ω → (ιZ → ℝ)} {U_seq : ℕ → Ω → (ιU → ℝ)} {E_seq : ℕ → Ω → (ιY → ℝ)}
    {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∏ i : ιY,
        ProbabilityTheory.selfNormExpMixture (lam • 1) (jointFeatureVec Z_seq U_seq)
          (fun k ω' ↦ E_seq k ω' i) σ N ω) ∂P ≤ 1 := by
  have hX : StronglyAdapted ℱ (jointFeatureVec Z_seq U_seq) :=
    stronglyAdapted_jointFeatureVec hadapt.measurable_Z hadapt.measurable_U
  have hV : (lam • (1 : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have hE : ∀ i k, Measurable[ℱ (k + 1)] (fun ω ↦ E_seq k ω i) :=
    fun i k ↦ (hadapt.coord_isCondSubgaussian i).measurable k
  have hjoint := measurable_uncurry_multiSelfNormExpWeight_scaled ℱ
    (jointFeatureVec Z_seq U_seq) E_seq hX hE σ N
  simp_rw [ofReal_prod_selfNormExpMixture_eq_lintegral
    hV (jointFeatureVec Z_seq U_seq) E_seq hσ N]
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  calc ∫⁻ z : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU), ∫⁻ ω : Ω, ENNReal.ofReal
          (multiSelfNormExpWeight (jointFeatureVec Z_seq U_seq) E_seq σ N
            (fun i ↦ σ⁻¹ • z i) ω) ∂P
        ∂(Measure.pi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 (lam • 1)⁻¹)
    _ ≤ ∫⁻ _ : ιY → EuclideanSpace ℝ (ιZ ⊕ ιU), (1 : ℝ≥0∞)
          ∂(Measure.pi fun _ ↦ ProbabilityTheory.multivariateGaussian 0 (lam • 1)⁻¹) :=
        lintegral_mono fun z ↦
          lintegral_multiSelfNormExpWeight_le_one hadapt N (fun i ↦ σ⁻¹ • z i)
    _ = 1 := by rw [lintegral_one, measure_univ]

end MultiOutputMixture

/-! ### 4. Self-Normalized Martingale Tail Bound and Theorem 2 -/

section Theorem2

variable {Ω ιZ ιU ιY : Type*}

/-- **Multi-output self-normalized martingale tail bound** (`\label{eq:martbound}` noise term):
with probability at most $\delta$, $\|E \Phi^\top V_N^{-1/2}\|_2 >
\sqrt{2}\sigma\sqrt{q \log(\det(V_N)^{1/2} / (\lambda^{(d+m)/2} \delta))}$. -/
lemma measureReal_l2_opNorm_noise_mul_ridgeInvSqrt_gt_le [Fintype ιZ] [Fintype ιU]
    [DecidableEq ιZ] [DecidableEq ιU] [Fintype ιY]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ)) (E_seq : ℕ → Ω → (ιY → ℝ))
    (N : ℕ) {lam σ δ : ℝ} (hlam : 0 < lam) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ) :
    P.real {ω |
      Real.sqrt 2 * σ * Real.sqrt ((Fintype.card ιY : ℝ) *
        Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) lam).det /
          (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) <
        ‖sampleMatrix E_seq N ω *
          (jointFeatureMatrix (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω))ᵀ *
          ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖} ≤ δ := by
  by_cases hδ1 : 1 < δ
  · exact (measureReal_le_one).trans hδ1.le
  have hδ_le_one : δ ≤ 1 := not_lt.mp hδ1
  rcases isEmpty_or_nonempty ιY with hY | hY
  · refine (measureReal_mono (s₂ := ∅) fun ω hω ↦ ?_).trans (by simp [hδ.le])
    have hzero : sampleMatrix E_seq N ω *
        (jointFeatureMatrix (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω))ᵀ *
        ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam = 0 := by
      ext i j; exact isEmptyElim i
    rw [Set.mem_ofPred_eq, hzero, norm_zero] at hω
    exact hω.not_ge (by positivity)
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hae : ∀ᵐ ω ∂P, ∀ (k : Fin N) (i : ιY), E_seq k ω i = 0 := ae_all_iff.mpr fun k ↦
      ae_all_iff.mpr fun i ↦ (hadapt.coord_isCondSubgaussian i).ae_eq_zero_of_sigma_eq_zero k
    rw [Measure.real]
    refine (ENNReal.toReal_mono ENNReal.zero_ne_top
      (measure_mono_null ?_ (ae_iff.mp hae)).le).trans (by simp [hδ.le])
    intro ω hω hE0
    have hzero : sampleMatrix E_seq N ω = 0 := by ext i k; exact hE0 k i
    simp [hzero] at hω
  let X := jointFeatureVec Z_seq U_seq
  have hX : StronglyAdapted ℱ X :=
    stronglyAdapted_jointFeatureVec hadapt.measurable_Z hadapt.measurable_U
  let V : Matrix (ιZ ⊕ ιU) (ιZ ⊕ ιU) ℝ := lam • 1
  have hV_det : V.det = lam ^ (Fintype.card ιZ + Fintype.card ιU) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum]
  have hV_sqrt_det : Real.sqrt V.det = lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) := by
    rw [hV_det, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le, Nat.cast_add,
      mul_one_div]
  let Mmix : Ω → ℝ := fun ω ↦ ∏ i : ιY,
    ProbabilityTheory.selfNormExpMixture V X (fun k ω' ↦ E_seq k ω' i) σ N ω
  have hMmix_meas : Measurable[mΩ] Mmix := Finset.measurable_prod Finset.univ fun i _ ↦
    (ProbabilityTheory.measurable_selfNormExpMixture_filtration ℱ V hX
      (hadapt.coord_isCondSubgaussian i).measurable σ N).mono (ℱ.le N) le_rfl
  have hmarkov : ENNReal.ofReal δ⁻¹ * P {ω | ENNReal.ofReal δ⁻¹ ≤ ENNReal.ofReal (Mmix ω)} ≤ 1 :=
    (mul_meas_ge_le_lintegral₀ hMmix_meas.ennreal_ofReal.aemeasurable (ENNReal.ofReal δ⁻¹)).trans
      (lintegral_prod_selfNormExpMixture_le_one hlam hσ_pos hadapt N)
  have hP_le : P {ω | ENNReal.ofReal δ⁻¹ ≤ ENNReal.ofReal (Mmix ω)} ≤ ENNReal.ofReal δ := by
    have hne0 : ENNReal.ofReal δ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hδ)).ne'
    calc P {ω | ENNReal.ofReal δ⁻¹ ≤ ENNReal.ofReal (Mmix ω)}
      _ ≤ 1 / ENNReal.ofReal δ⁻¹ := (ENNReal.le_div_iff_mul_le (Or.inl hne0)
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using hmarkov)
      _ = ENNReal.ofReal δ := by
          rw [one_div, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hδ), inv_inv]
  have hPR_le : P.real {ω | ENNReal.ofReal δ⁻¹ ≤ ENNReal.ofReal (Mmix ω)} ≤ δ := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
    rwa [ENNReal.toReal_ofReal hδ.le] at hto
  refine (measureReal_mono fun ω hω ↦ ?_).trans hPR_le
  rw [Set.mem_ofPred_eq] at hω
  refine ENNReal.ofReal_le_ofReal ?_
  let Zω := sampleMatrix Z_seq N ω; let Uω := sampleMatrix U_seq N ω
  let Eω := sampleMatrix E_seq N ω; let Vω := ridgeGramMatrix Zω Uω lam
  have hVω_det_pos : 0 < Vω.det := (ridgeGramMatrix_posDef Zω Uω hlam).det_pos
  have hdes_eq : ProbabilityTheory.selfNormDesignMatrix V X N ω = Vω :=
    selfNormDesignMatrix_eq_ridgeGramMatrix Z_seq U_seq lam N ω
  let thresh := (Fintype.card ιY : ℝ) * Real.log (Real.sqrt Vω.det /
    (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))
  have hnorm_gt : 2 * σ ^ 2 * thresh <
      ‖Eω * (jointFeatureMatrix Zω Uω)ᵀ * ridgeInvSqrt Zω Uω lam‖ ^ 2 := by
    by_cases hth : 0 ≤ thresh
    · have hsq_lt := pow_lt_pow_left₀ hω (by positivity) (by norm_num : 2 ≠ 0)
      rwa [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hth] at hsq_lt
    · exact (mul_neg_of_pos_of_neg (by positivity) (not_le.mp hth)).trans_le (sq_nonneg _)
  have hdiv_gt : thresh < (∑ i : ιY, ProbabilityTheory.selfNormDesignNormSq Vω
      (ProbabilityTheory.selfNormWeightedSum X (fun k ω' ↦ E_seq k ω' i) N ω)) /
      (2 * σ ^ 2) := by
    rw [lt_div_iff₀' (by positivity : 0 < 2 * σ ^ 2)]
    refine hnorm_gt.trans_le ((l2_opNorm_sq_le_sum_sq _).trans_eq ?_)
    rw [← sum_selfNormDesignNormSq_eq_sum_sq_mul_ridgeInvSqrt Zω Uω Eω hlam]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [selfNormWeightedSum_eq_noise_mul_jointFeature_row]
  have hexp_gt : (Real.sqrt Vω.det /
      (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ)) ^ Fintype.card ιY <
      Real.exp ((∑ i : ιY, ProbabilityTheory.selfNormDesignNormSq Vω
        (ProbabilityTheory.selfNormWeightedSum X (fun k ω' ↦ E_seq k ω' i) N ω)) /
        (2 * σ ^ 2)) := by
    have harg_pos : 0 < Real.sqrt Vω.det /
        (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ) :=
      div_pos (Real.sqrt_pos.mpr hVω_det_pos) (mul_pos (Real.rpow_pos_of_pos hlam _) hδ)
    have hexp_lhs : Real.exp thresh = (Real.sqrt Vω.det /
        (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ)) ^ Fintype.card ιY := by
      dsimp only [thresh]; rw [mul_comm, Real.exp_mul, Real.exp_log harg_pos, Real.rpow_natCast]
    exact hexp_lhs ▸ Real.exp_lt_exp.mpr hdiv_gt
  have hMmix_eq : Mmix ω = (Real.sqrt (V.det / Vω.det)) ^ Fintype.card ιY *
      Real.exp ((∑ i : ιY, ProbabilityTheory.selfNormDesignNormSq Vω
        (ProbabilityTheory.selfNormWeightedSum X (fun k ω' ↦ E_seq k ω' i) N ω)) /
        (2 * σ ^ 2)) := by
    dsimp only [Mmix]
    simp_rw [ProbabilityTheory.selfNormExpMixture_def, hdes_eq, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div]
  have hinv_prod : Real.sqrt (V.det / Vω.det) *
      (Real.sqrt Vω.det / (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ)) = δ⁻¹ := by
    rw [Real.sqrt_div (by rw [hV_det]; positivity), hV_sqrt_det]
    have hsqrt_ne : Real.sqrt Vω.det ≠ 0 := (Real.sqrt_pos.mpr hVω_det_pos).ne'
    have hlam_ne : lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hlam _).ne'
    field_simp [hsqrt_ne, hlam_ne, hδ.ne']
  have hpow_lt : (δ⁻¹) ^ Fintype.card ιY < Mmix ω := by
    have hcoef_pos : 0 < (Real.sqrt (V.det / Vω.det)) ^ Fintype.card ιY :=
      pow_pos (Real.sqrt_pos.mpr (div_pos (by rw [hV_det]; positivity) hVω_det_pos)) _
    calc (δ⁻¹) ^ Fintype.card ιY
      _ = (Real.sqrt (V.det / Vω.det)) ^ Fintype.card ιY * (Real.sqrt Vω.det /
            (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ)) ^ Fintype.card ιY := by
          rw [← mul_pow, hinv_prod]
      _ < Mmix ω := by rw [hMmix_eq]; exact mul_lt_mul_of_pos_left hexp_gt hcoef_pos
  exact (le_self_pow₀ ((one_le_inv₀ hδ).mpr hδ_le_one) Fintype.card_ne_zero).trans hpow_lt.le

private lemma one_sub_measureReal_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω) :
    1 - P.real Sᶜ ≤ P.real S := by
  have huniv : P Set.univ ≤ P S + P Sᶜ := by
    simpa only [Set.union_compl_self] using measure_union_le S Sᶜ
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P S, measure_ne_top P Sᶜ⟩) huniv
  rw [ENNReal.toReal_add (measure_ne_top P S) (measure_ne_top P Sᶜ), measure_univ,
    ENNReal.toReal_one] at hto
  change (1 : ℝ) ≤ P.real S + P.real Sᶜ at hto
  linarith

/-- **Theorem 2 (Closed-loop adapted-noise $B$-block bound, explicit constant $c = \sqrt{2}$)**. -/
theorem thm_martingale_sqrt_two [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU]
    [Nonempty ιU] [Fintype ιY] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (N : ℕ)
    (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ)) (E_seq : ℕ → Ω → (ιY → ℝ))
    (Y R : Ω → Matrix ιY (Fin N) ℝ) (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ)
    {σ lam δ : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam) (hδ : 0 < δ)
    (hadapt : IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ)
    (hmodel : ∀ ω, Y ω = A_star * sampleMatrix Z_seq N ω +
      B_star * sampleMatrix U_seq N ω + R ω + sampleMatrix E_seq N ω) :
    1 - δ ≤ P.real {ω |
      ‖ridgeEstimatorB (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) (Y ω) lam -
          B_star‖ ≤
        (Real.sqrt 2 * σ * Real.sqrt ((Fintype.card ιY : ℝ) *
            Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
                (sampleMatrix U_seq N ω) lam).det /
              (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) +
          ‖R ω * (jointFeatureMatrix (sampleMatrix Z_seq N ω)
              (sampleMatrix U_seq N ω))ᵀ *
            ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖ +
          Real.sqrt lam * ‖Matrix.fromCols A_star B_star‖) /
        Real.sqrt (Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq N ω)
          (sampleMatrix U_seq N ω) lam))} := by
  refine le_trans (sub_le_sub_left ?_ 1) (one_sub_measureReal_compl_le P _)
  refine (measureReal_mono ?_).trans
    (measureReal_l2_opNorm_noise_mul_ridgeInvSqrt_gt_le Z_seq U_seq E_seq N hlam hσ hδ hadapt)
  intro ω hω
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  have hdet_bd := norm_ridgeEstimatorB_sub_le (sampleMatrix Z_seq N ω)
    (sampleMatrix U_seq N ω) (Y ω) (R ω) (sampleMatrix E_seq N ω) A_star B_star hlam (hmodel ω)
  exact hω (hdet_bd.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))

end Theorem2

/-- **Theorem 2 (Closed-loop adapted-noise $B$-block bound)**: under the model $Y = A_\star Z +
B_\star U +
R + E$ and Assumption 1 (`IsAdaptedTransitionNoise`), there exists an
absolute constant $c > 0$ (uniform across all dimensions, probability spaces, and parameters)
such that with probability at least $1 - \delta$,
$\|\widehat B_\lambda - B_\star\|_2 \le \frac{c\sigma \sqrt{q \log(\det(V_N)^{1/2} /
(\lambda^{(d+m)/2} \delta))} + \|R \Phi^\top V_N^{-1/2}\|_2 + \sqrt{\lambda}\|K_\star\|_2}
{\sqrt{\lambda_{\min}(S_{u|z,\lambda})}}$. -/
theorem thm_martingale.{u₁, u₂, u₃, u₄} :
    ∃ c > 0, ∀ {Ω : Type u₁} {ιZ : Type u₂} {ιU : Type u₃} {ιY : Type u₄}
      [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU] [Nonempty ιU] [Fintype ιY]
      {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      (N : ℕ) (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ))
      (E_seq : ℕ → Ω → (ιY → ℝ)) (Y R : Ω → Matrix ιY (Fin N) ℝ)
      (A_star : Matrix ιY ιZ ℝ) (B_star : Matrix ιY ιU ℝ) {σ lam δ : ℝ},
      0 ≤ σ → 0 < lam → 0 < δ → IsAdaptedTransitionNoise ℱ P Z_seq U_seq E_seq σ →
      (∀ ω, Y ω = A_star * sampleMatrix Z_seq N ω +
        B_star * sampleMatrix U_seq N ω + R ω + sampleMatrix E_seq N ω) →
      1 - δ ≤ P.real {ω |
        ‖ridgeEstimatorB (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) (Y ω) lam -
            B_star‖ ≤
          (c * σ * Real.sqrt ((Fintype.card ιY : ℝ) *
              Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
                  (sampleMatrix U_seq N ω) lam).det /
                (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) +
            ‖R ω * (jointFeatureMatrix (sampleMatrix Z_seq N ω)
                (sampleMatrix U_seq N ω))ᵀ *
              ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖ +
            Real.sqrt lam * ‖Matrix.fromCols A_star B_star‖) /
          Real.sqrt (Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) lam))} :=
  ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos,
    fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _} N Z_seq U_seq E_seq Y R A_star B_star {_ _ _}
        hσ hlam hδ hadapt hmodel ↦
      thm_martingale_sqrt_two N Z_seq U_seq E_seq Y R A_star B_star hσ hlam hδ hadapt hmodel⟩

section NonVacuityMartingale

private def boolCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_boolCoinMeasure :
    IsProbabilityMeasure boolCoinMeasure :=
  ⟨by rw [boolCoinMeasure]; simp [ENNReal.inv_two_add_inv_two]⟩

private lemma integral_boolCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂boolCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have hint : ∀ b : Bool, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [boolCoinMeasure, integral_add_measure (hint true) (hint false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

private lemma integrable_boolCoinMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    Integrable f boolCoinMeasure := by
  have hint : ∀ b : Bool, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [boolCoinMeasure]
  exact (hint true).add_measure (hint false)

/-- Non-degenerate joint non-vacuity witness for Assumption 1 (`IsAdaptedTransitionNoise`) and
Theorem 2 (`thm_martingale_sqrt_two`) on the two-point probability space `Bool` with `Fin 2`
dimensions, $N = 2$ steps, and nonzero Rademacher transition noise. -/
theorem nonvacuity_witness_thm_martingale :
    let P_meas : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
      ⟨fun n ↦ if n = 0 then ⊥ else ⊤,
        fun i j hij ↦ by
          by_cases hi : i = 0
          · subst hi; exact bot_le
          · have hj : j ≠ 0 := by omega
            simp [hi, hj],
        fun i ↦ by split_ifs <;> simp⟩
    let Z_seq : ℕ → Bool → (Fin 2 → ℝ) := fun _ _ _ ↦ 0
    let U_seq : ℕ → Bool → (Fin 2 → ℝ) := fun k _ i ↦ if k < 2 ∧ i.1 = k then 1 else 0
    let E_seq : ℕ → Bool → (Fin 2 → ℝ) := fun k ω _ ↦
      if k = 0 then (if ω then (1 / 1000 : ℝ) else (-1 / 1000 : ℝ)) else 0
    let R_ex : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let A_star_ex : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let B_star_ex : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let Y : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦
      A_star_ex * sampleMatrix Z_seq 2 ω + B_star_ex * sampleMatrix U_seq 2 ω +
        R_ex ω + sampleMatrix E_seq 2 ω
    let σ : ℝ := 2 / 1000
    let lam : ℝ := 1 / 100
    let δ : ℝ := 1 / 2
    IsAdaptedTransitionNoise ℱ P_meas Z_seq U_seq E_seq σ ∧
      1 - δ ≤ P_meas.real {ω |
        ‖ridgeEstimatorB (sampleMatrix Z_seq 2 ω) (sampleMatrix U_seq 2 ω) (Y ω) lam -
            B_star_ex‖ ≤
          (Real.sqrt 2 * σ * Real.sqrt ((Fintype.card (Fin 2) : ℝ) *
              Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 2 ω)
                  (sampleMatrix U_seq 2 ω) lam).det /
                (lam ^ ((Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℝ) / 2) * δ))) +
            ‖R_ex ω * (jointFeatureMatrix (sampleMatrix Z_seq 2 ω)
                (sampleMatrix U_seq 2 ω))ᵀ *
              ridgeInvSqrt (sampleMatrix Z_seq 2 ω) (sampleMatrix U_seq 2 ω) lam‖ +
            Real.sqrt lam * ‖Matrix.fromCols A_star_ex B_star_ex‖) /
          Real.sqrt (Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq 2 ω)
            (sampleMatrix U_seq 2 ω) lam))} := by
  have : IsProbabilityMeasure boolCoinMeasure := isProbabilityMeasure_boolCoinMeasure
  intro P_meas ℱ Z_seq U_seq E_seq R_ex A_star_ex B_star_ex Y σ lam δ
  have : IsProbabilityMeasure P_meas := isProbabilityMeasure_boolCoinMeasure
  have hadapt : IsAdaptedTransitionNoise ℱ P_meas Z_seq U_seq E_seq σ := by
    rw [isAdaptedTransitionNoise_iff]
    change (∀ k, Measurable[ℱ k] (Z_seq k)) ∧
      (∀ k, Measurable[ℱ k] (U_seq k)) ∧
      (∀ k, Measurable[ℱ (k + 1)] (E_seq k)) ∧
      (∀ k, Integrable (E_seq k) boolCoinMeasure ∧
        boolCoinMeasure[E_seq k | ℱ k] =ᵐ[boolCoinMeasure] 0) ∧
      (∀ k (v : EuclideanSpace ℝ (Fin 2)), ‖v‖ = 1 → ∀ α : ℝ,
        Integrable (fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ)) boolCoinMeasure ∧
          boolCoinMeasure[fun ω ↦ Real.exp (α * ⟪v,
            WithLp.toLp 2 (E_seq k ω)⟫_ℝ) | ℱ k] ≤ᵐ[boolCoinMeasure]
            fun _ ↦ Real.exp (α ^ 2 * σ ^ 2 / 2))
    refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun k ↦ ?_,
      fun k ↦ ⟨integrable_boolCoinMeasure _, ?_⟩, fun k v hv α ↦ ?_⟩
    · have hF : ℱ (k + 1) = ⊤ := by simp [ℱ]
      rw [hF]
      exact measurable_from_top
    · rcases k with _ | k
      · have hF0 : ℱ 0 = ⊥ := by simp [ℱ]
        rw [hF0, condExp_bot' (E_seq 0)]
        have hint0 : ∫ ω, E_seq 0 ω ∂boolCoinMeasure = 0 := by
          rw [integral_boolCoinMeasure]
          ext i
          simp [E_seq]
          norm_num
        rw [hint0, smul_zero]
        exact ae_of_all boolCoinMeasure fun _ ↦ rfl
      · have hE0 : E_seq (k + 1) = 0 := by ext ω i; simp [E_seq]
        rw [hE0, condExp_zero]
    · refine ⟨integrable_boolCoinMeasure _, ?_⟩
      rcases k with _ | k
      · have hF0 : ℱ 0 = ⊥ := by simp [ℱ]
        rw [hF0, condExp_bot' (fun ω ↦ Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq 0 ω)⟫_ℝ))]
        have h_in : ∀ b : Bool, α * ⟪v, WithLp.toLp 2 (E_seq 0 b)⟫_ℝ =
            if b then α * (v.ofLp 0 + v.ofLp 1) / 1000
            else -(α * (v.ofLp 0 + v.ofLp 1) / 1000) := by
          intro b
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          cases b <;>
            (simp only [dotProduct, star_trivial, Fin.sum_univ_two, E_seq, ↓reduceIte,
              Bool.false_eq_true]; ring)
        have hint_exp :
            (boolCoinMeasure.real Set.univ)⁻¹ •
              ∫ ω, Real.exp (α * ⟪v, WithLp.toLp 2 (E_seq 0 ω)⟫_ℝ) ∂boolCoinMeasure =
            Real.cosh (α * (v.ofLp 0 + v.ofLp 1) / 1000) := by
          rw [probReal_univ, inv_one, one_smul, integral_boolCoinMeasure]
          simp only [h_in, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, Real.cosh_eq]
          ring
        have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
          have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
          simpa only [Real.norm_eq_abs, sq_abs] using h1
        have hsum_sq : (v.ofLp 0 + v.ofLp 1) ^ 2 ≤ 4 := by
          have hnonneg : 0 ≤ (v.ofLp 0 - v.ofLp 1) ^ 2 := sq_nonneg _
          nlinarith [hv_sq]
        have harg_le : (α * (v.ofLp 0 + v.ofLp 1) / 1000) ^ 2 / 2 ≤
            α ^ 2 * σ ^ 2 / 2 := by
          dsimp only [σ]
          have hsq : α ^ 2 * (v.ofLp 0 + v.ofLp 1) ^ 2 ≤ α ^ 2 * 4 :=
            mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg α)
          have hdiv : α ^ 2 * (v.ofLp 0 + v.ofLp 1) ^ 2 / (2 * 1000 ^ 2) ≤
              α ^ 2 * 4 / (2 * 1000 ^ 2) := by gcongr
          calc (α * (v.ofLp 0 + v.ofLp 1) / 1000) ^ 2 / 2
            _ = α ^ 2 * (v.ofLp 0 + v.ofLp 1) ^ 2 / (2 * 1000 ^ 2) := by ring
            _ ≤ α ^ 2 * 4 / (2 * 1000 ^ 2) := hdiv
            _ = α ^ 2 * (2 / 1000) ^ 2 / 2 := by ring
        refine ae_of_all boolCoinMeasure fun _ ↦ ?_
        rw [hint_exp]
        exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr harg_le)
      · have hzero : ∀ ω, ⟪v, WithLp.toLp 2 (E_seq (k + 1) ω)⟫_ℝ = 0 := fun ω ↦ by
          have hE0 : WithLp.toLp 2 (E_seq (k + 1) ω) = (0 : EuclideanSpace ℝ (Fin 2)) := by
            ext i; simp [E_seq]
          rw [hE0, inner_zero_right]
        simp_rw [hzero, mul_zero, Real.exp_zero]
        rw [condExp_const (ℱ.le (k + 1)) (1 : ℝ)]
        exact ae_of_all boolCoinMeasure fun _ ↦ Real.one_le_exp (by dsimp only [σ]; positivity)
  exact ⟨hadapt, thm_martingale_sqrt_two (P := P_meas) (ℱ := ℱ)
    2 Z_seq U_seq E_seq Y R_ex A_star_ex B_star_ex
    (by norm_num [σ]) (by norm_num [lam]) (by norm_num [δ]) hadapt (fun _ ↦ rfl)⟩

end NonVacuityMartingale

end Papers.arxiv_2605_17966
