module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07404.SteinRisk

import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Singular Quadratic-Ratio SURE via Mollification

Proves almost-sure non-vanishing, `‖x‖⁻²` integrability under general positive-definite covariance
matrices for `3 ≤ K`, and Stein's formal SURE identity for singular quadratic-ratio shrinkers
`g x = (⟪x, M x⟫)⁻¹ • B x` via `ε`-mollification and dominated convergence.

## Main declarations

* `Papers.«arxiv-2602.07404».ae_ne_zero_multivariateGaussian_of_posDef`: `x ≠ 0` a.s. under
  `multivariateGaussian τ S` for `1 ≤ K` and positive definite `S`.
* `Papers.«arxiv-2602.07404».integrable_inv_norm_sq_multivariateGaussian_of_posDef`:
  integrability of `(‖x‖ ^ 2)⁻¹` under `multivariateGaussian τ S` for `3 ≤ K` and positive
  definite `S`.
* `Papers.«arxiv-2602.07404».sure_quadratic_ratio`: finite Gaussian risk and formal SURE identity
  for singular quadratic-denominator shrinkers `x ↦ x - (⟪x, M x⟫)⁻¹ • B x`.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Singular SURE rigorization for `eq:riskStatement` / `eq:bockRisk`
  (`revision_v2.tex:836–842, 1353–1359`), `eq:riskStatementSteinMin`
  (`revision_v2.tex:1458–1470`), and Dimmery's risk identity (Appendix C,
  `revision_v2.tex:1245–1248`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

section QuadraticRatioSURE

private lemma toEuclideanLin_mul_apply {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_single {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (j i : Fin K) :
    A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_apply' {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    A.toEuclideanLin x i = ∑ k : Fin K, A i k * x k := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma continuous_toEuclideanLin {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Continuous A.toEuclideanLin :=
  A.toEuclideanLin.toContinuousLinearMap.continuous

private lemma inner_toEuclideanLin_self_eq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply]

private lemma fderiv_coord_apply {K : ℕ}
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : Differentiable ℝ g) (x v : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    fderiv ℝ (fun y ↦ g y i) x v = (fderiv ℝ g x v) i := by
  have hcomp : HasFDerivAt (fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) i (g y))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ g x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ ↦ L v) hcomp.fderiv

private lemma exists_pos_mul_norm_sq_le_inner_of_posDef {K : ℕ} (hK : 0 < K)
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin K), c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫ := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i,
    fun x ↦ ?_⟩
  let b := hM.isHermitian.eigenvectorBasis
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin K, ⟪b i, x⟫ ^ 2 := (b.sum_sq_inner_right x).symm
  have hinner :
      ⟪x, M.toEuclideanLin x⟫ = ∑ i : Fin K, hM.isHermitian.eigenvalues i * ⟪b i, x⟫ ^ 2 := by
    conv_lhs => rw [(b.sum_repr' x).symm]
    rw [hM.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le hM.isHermitian.eigenvalues (Finset.mem_univ i))
      (sq_nonneg _)

/-- For `1 ≤ K` and positive definite `S`, `multivariateGaussian τ S` assigns zero measure
to `{0}`. -/
theorem ae_ne_zero_multivariateGaussian_of_posDef {K : ℕ} (hK : 1 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    ∀ᵐ x ∂(multivariateGaussian τ S), x ≠ 0 := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hmp := measurePreserving_eval_multivariateGaussian (μ := τ) hS.posSemidef (i := i₀)
  have hzero :
      (multivariateGaussian τ S) ((fun x : EuclideanSpace ℝ (Fin K) ↦ x i₀) ⁻¹' {0}) = 0 := by
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    have hdiag : 0 < S i₀ i₀ := hS.diag_pos
    have : NullSingletonClass (gaussianReal (τ i₀) (S i₀ i₀).toNNReal) :=
      nullSingletonClass_gaussianReal (by simp [hdiag])
    exact measure_singleton 0
  have hm : (multivariateGaussian τ S) {0} = 0 :=
    measure_mono_null (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]) hzero
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin K) | ¬x ≠ 0} = {0} by ext x; simp, hm]

private lemma cfc_sqrt_det_ne_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det ≠ 0 := by
  have hdet : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  rw [hdet]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'

/-- For `3 ≤ K` and positive definite `S`, `(‖x‖ ^ 2)⁻¹` is integrable under
`multivariateGaussian τ S`. -/
theorem integrable_inv_norm_sq_multivariateGaussian_of_posDef {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ (‖x‖ ^ 2)⁻¹) (multivariateGaussian τ S) := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt S
  let η : EuclideanSpace ℝ (Fin K) := R⁻¹.toEuclideanLin τ
  have hR_eta : R.toEuclideanLin η = τ := by
    simpa [η, Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (cfc_sqrt_det_ne_zero hS) τ
  have hmap : (multivariateGaussian η 1).map (fun w ↦ R.toEuclideanLin w) =
      multivariateGaussian τ S := by
    have hRRt : R * Rᵀ = S := hS.posSemidef.sqrt_mul_transpose_sqrt
    simpa [hR_eta, hRRt] using
      TauCeti.Probability.map_affine_multivariateGaussian η Matrix.PosSemidef.one R 0
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef (by omega : 0 < K) hS
  have hR_norm (w : EuclideanSpace ℝ (Fin K)) :
      ‖R.toEuclideanLin w‖ ^ 2 = ⟪w, S.toEuclideanLin w⟫ := by
    have hR_herm : R.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
    rw [inner_toEuclideanLin_self_eq, hR_herm.isSymm.eq,
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin K) ↦ (‖w‖ ^ 2)⁻¹)
      (multivariateGaussian η 1) :=
    PaperLib.ProbabilityTheory.integrable_inv_norm_sq_multivariateGaussian (by simpa using hK) η
  have hcontR : Continuous R.toEuclideanLin := continuous_toEuclideanLin R
  have hpush : Integrable (fun w : EuclideanSpace ℝ (Fin K) ↦ (‖R.toEuclideanLin w‖ ^ 2)⁻¹)
      (multivariateGaussian η 1) := by
    refine (hbase.const_mul c⁻¹).mono' (by fun_prop) ?_
    filter_upwards
      [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) Matrix.PosDef.one η] with w hw
    have hw2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), hR_norm w]
    calc (⟪w, S.toEuclideanLin w⟫)⁻¹ ≤ (c * ‖w‖ ^ 2)⁻¹ := inv_anti₀ (mul_pos hc hw2) (hlow w)
      _ = c⁻¹ * (‖w‖ ^ 2)⁻¹ := mul_inv c _
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin K) ↦ (‖x‖ ^ 2)⁻¹)
      ((multivariateGaussian η 1).map (fun w ↦ R.toEuclideanLin w)) := by fun_prop
  rw [← hmap, integrable_map_measure hmeas hcontR.measurable.aemeasurable]
  exact hpush

private lemma abs_inner_toEuclideanLin_le {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    |⟪x, A.toEuclideanLin x⟫| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
  calc |⟪x, A.toEuclideanLin x⟫|
      ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (A.toEuclideanLin.toContinuousLinearMap.le_opNorm x)
          (norm_nonneg _)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by ring

private lemma hasFDerivAt_inner_matrix {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun y ↦ ⟪y, M.toEuclideanLin y⟫) (2 • innerSL ℝ (M.toEuclideanLin x)) x := by
  let T := M.toEuclideanLin.toContinuousLinearMap
  refine ((hasFDerivAt_id x).inner ℝ T.hasFDerivAt).congr_fderiv ?_; ext v
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, innerSL_apply_apply, smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, T, LinearMap.coe_toContinuousLinearMap']
  have h1 : ⟪v, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin v⟫ :=
    (real_inner_comm _ _).trans (hsym x v)
  rw [hsym x v, h1]; ring

private lemma hasFDerivAt_mollifiedRatio {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) (B : Matrix (Fin K) (Fin K) ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin K) ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y)
      ((⟪x, M.toEuclideanLin x⟫ + ε)⁻¹ • B.toEuclideanLin.toContinuousLinearMap +
        (-((⟪x, M.toEuclideanLin x⟫ + ε) ^ 2)⁻¹ •
          (2 • innerSL ℝ (M.toEuclideanLin x))).smulRight (B.toEuclideanLin x)) x := by
  have hden : 0 < ⟪x, M.toEuclideanLin x⟫ + ε := by
    have hnn : 0 ≤ ⟪x, M.toEuclideanLin x⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        star_trivial, dotProduct_comm]
      exact hM.posSemidef.dotProduct_mulVec_nonneg x.ofLp
    linarith
  have hinv := (hasDerivAt_inv hden.ne').comp_hasFDerivAt x
    ((hasFDerivAt_inner_matrix hM.isHermitian x).add_const ε)
  exact hinv.smul B.toEuclideanLin.toContinuousLinearMap.hasFDerivAt

private lemma jacobianMatrix_mollifiedRatio {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) (B : Matrix (Fin K) (Fin K) ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin K)) (i j : Fin K) :
    jacobianMatrix (fun y ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y) x i j =
      (⟪x, M.toEuclideanLin x⟫ + ε)⁻¹ * B i j -
        2 * (⟪x, M.toEuclideanLin x⟫ + ε)⁻¹ ^ 2 *
          B.toEuclideanLin x i * M.toEuclideanLin x j := by
  have hg_diff : Differentiable ℝ
      (fun y ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y) :=
    fun y ↦ (hasFDerivAt_mollifiedRatio hM B hε y).differentiableAt
  rw [jacobianMatrix_apply, fderiv_coord_apply hg_diff x (EuclideanSpace.single j 1) i,
    (hasFDerivAt_mollifiedRatio hM B hε x).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    nsmul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial, toEuclideanLin_single, inv_pow]
  ring

private lemma trace_mul_jacobian_mollifiedRatio {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.PosDef) (B : Matrix (Fin K) (Fin K) ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin K)) :
    (S * jacobianMatrix
        (fun y ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y) x).trace =
      (S * B).trace / (⟪x, M.toEuclideanLin x⟫ + ε) -
        2 * ⟪x, (M * S * B).toEuclideanLin x⟫ / (⟪x, M.toEuclideanLin x⟫ + ε) ^ 2 := by
  have htr : (S * jacobianMatrix
      (fun y ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y) x).trace =
      ∑ i : Fin K, ∑ j : Fin K, S i j *
        jacobianMatrix (fun y ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y) x j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [htr]; simp_rw [jacobianMatrix_mollifiedRatio hM B hε x, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin K, ∑ j : Fin K, S i j * ((⟪x, M.toEuclideanLin x⟫ + ε)⁻¹ * B j i) =
      (S * B).trace / (⟪x, M.toEuclideanLin x⟫ + ε) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : Fin K, ∑ j : Fin K, S i j * (2 * (⟪x, M.toEuclideanLin x⟫ + ε)⁻¹ ^ 2 *
        B.toEuclideanLin x j * M.toEuclideanLin x i) =
      2 * ⟪x, (M * S * B).toEuclideanLin x⟫ / (⟪x, M.toEuclideanLin x⟫ + ε) ^ 2 := by
    have hinner : ⟪x, (M * S * B).toEuclideanLin x⟫ =
        ⟪M.toEuclideanLin x, S.toEuclideanLin (B.toEuclideanLin x)⟫ := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply S B x,
        ← Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian x]
    have hS_app (i : Fin K) : S.toEuclideanLin (B.toEuclideanLin x) i =
        ∑ j : Fin K, S i j * B.toEuclideanLin x j := toEuclideanLin_apply' S (B.toEuclideanLin x) i
    rw [hinner, div_eq_mul_inv,
      PiLp.inner_apply (M.toEuclideanLin x) (S.toEuclideanLin (B.toEuclideanLin x)),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hS_app i, Finset.sum_mul, Finset.mul_sum,
      inv_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]

private lemma mollifiedRatio_memLp_and_jac_int {K : ℕ} (hK : 0 < K)
    {S M : Matrix (Fin K) (Fin K) ℝ} (hM : M.PosDef) (B : Matrix (Fin K) (Fin K) ℝ)
    {ε : ℝ} (hε : 0 < ε) (τ : EuclideanSpace ℝ (Fin K)) :
    MemLp (fun y : EuclideanSpace ℝ (Fin K) ↦
        (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y) 2 (multivariateGaussian τ S) ∧
      ∀ i j : Fin K, Integrable (fun y : EuclideanSpace ℝ (Fin K) ↦
        jacobianMatrix (fun z ↦ (⟪z, M.toEuclideanLin z⟫ + ε)⁻¹ • B.toEuclideanLin z) y i j)
        (multivariateGaussian τ S) := by
  obtain ⟨cM, hcM, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef hK hM
  let g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun y ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ • B.toEuclideanLin y
  have hg_diff : Differentiable ℝ g :=
    fun y ↦ (hasFDerivAt_mollifiedRatio hM B hε y).differentiableAt
  let CB : ℝ := ‖B.toEuclideanLin.toContinuousLinearMap‖
  let CM : ℝ := ‖M.toEuclideanLin.toContinuousLinearMap‖
  have hden_pos (y : EuclideanSpace ℝ (Fin K)) : 0 < ⟪y, M.toEuclideanLin y⟫ + ε := by
    linarith [hlow y, mul_nonneg hcM.le (sq_nonneg ‖y‖)]
  have hg_bound (y : EuclideanSpace ℝ (Fin K)) : ‖g y‖ ≤ max ε⁻¹ cM⁻¹ * CB := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hden_pos y))]
    have hBy : ‖B.toEuclideanLin y‖ ≤ CB * ‖y‖ :=
      B.toEuclideanLin.toContinuousLinearMap.le_opNorm y
    rcases le_or_gt ‖y‖ 1 with hy1 | hy1
    · have h1 : (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ ≤ ε⁻¹ :=
        inv_anti₀ hε (by linarith [hlow y, mul_nonneg hcM.le (sq_nonneg ‖y‖)])
      calc (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ * ‖B.toEuclideanLin y‖
          ≤ ε⁻¹ * (CB * 1) := mul_le_mul h1
            (hBy.trans (mul_le_mul_of_nonneg_left hy1 (norm_nonneg _)))
            (norm_nonneg _) (inv_pos.mpr hε).le
        _ ≤ max ε⁻¹ cM⁻¹ * CB := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have hy2 : cM * ‖y‖ ≤ ⟪y, M.toEuclideanLin y⟫ + ε := by
        nlinarith [hlow y, mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖ ^ 2 by nlinarith) hcM.le]
      have h1 : (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ * ‖y‖ ≤ cM⁻¹ := by
        have hle := mul_le_mul_of_nonneg_right
          (inv_anti₀ (mul_pos hcM (by linarith)) hy2) (norm_nonneg y)
        rw [mul_inv_rev, mul_right_comm _ cM⁻¹ _, inv_mul_cancel₀ (by linarith : ‖y‖ ≠ 0),
          one_mul] at hle
        exact hle
      calc (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ * ‖B.toEuclideanLin y‖
          ≤ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ * (‖y‖ * CB) :=
            mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hBy) (inv_pos.mpr (hden_pos y)).le
        _ = ((⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ * ‖y‖) * CB := by ring
        _ ≤ max ε⁻¹ cM⁻¹ * CB :=
            mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) (norm_nonneg _)
  refine ⟨MemLp.of_bound hg_diff.continuous.aestronglyMeasurable _ (ae_of_all _ hg_bound),
    fun i j ↦ ?_⟩
  have hcontB : Continuous B.toEuclideanLin := continuous_toEuclideanLin B
  have hcontM : Continuous M.toEuclideanLin := continuous_toEuclideanLin M
  have hjac_bound (y : EuclideanSpace ℝ (Fin K)) :
      ‖jacobianMatrix g y i j‖ ≤ ε⁻¹ * |B i j| + 2 * (cM * ε)⁻¹ * (CB * CM) := by
    rw [Real.norm_eq_abs, jacobianMatrix_mollifiedRatio hM B hε y i j]
    have h1 : |(⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ * B i j| ≤ ε⁻¹ * |B i j| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hden_pos y))]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hε (by linarith [hlow y, mul_nonneg hcM.le (sq_nonneg ‖y‖)])) (abs_nonneg _)
    have hBi : |B.toEuclideanLin y i| ≤ CB * ‖y‖ :=
      (PiLp.norm_apply_le _ i).trans (B.toEuclideanLin.toContinuousLinearMap.le_opNorm y)
    have hMj : |M.toEuclideanLin y j| ≤ CM * ‖y‖ :=
      (PiLp.norm_apply_le _ j).trans (M.toEuclideanLin.toContinuousLinearMap.le_opNorm y)
    have hnorm_div : ‖y‖ ^ 2 / (⟪y, M.toEuclideanLin y⟫ + ε) ^ 2 ≤ (cM * ε)⁻¹ := by
      rw [div_le_iff₀ (pow_pos (hden_pos y) 2)]
      have hsq : cM * ε * ‖y‖ ^ 2 ≤ (⟪y, M.toEuclideanLin y⟫ + ε) ^ 2 := by
        nlinarith [hlow y, mul_nonneg hcM.le (sq_nonneg ‖y‖), hε.le]
      have hmul := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr (mul_pos hcM hε)).le
      rwa [inv_mul_cancel_left₀ (mul_pos hcM hε).ne'] at hmul
    have h2 : |2 * (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ ^ 2 *
          B.toEuclideanLin y i * M.toEuclideanLin y j| ≤ 2 * (cM * ε)⁻¹ * (CB * CM) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos (pow_pos (inv_pos.mpr (hden_pos y)) 2)]
      calc 2 * (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ ^ 2 *
              |B.toEuclideanLin y i| * |M.toEuclideanLin y j|
          ≤ 2 * (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹ ^ 2 * (CB * ‖y‖) * (CM * ‖y‖) := by gcongr
        _ = 2 * (‖y‖ ^ 2 / (⟪y, M.toEuclideanLin y⟫ + ε) ^ 2) * (CB * CM) := by
            rw [div_eq_mul_inv, inv_pow]; ring
        _ ≤ 2 * (cM * ε)⁻¹ * (CB * CM) := by gcongr
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hcont_inv :
      Continuous (fun y : EuclideanSpace ℝ (Fin K) ↦ (⟪y, M.toEuclideanLin y⟫ + ε)⁻¹) :=
    ((continuous_id.inner hcontM).add continuous_const).inv₀ fun y ↦ (hden_pos y).ne'
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin K) ↦ jacobianMatrix g y i j) := by
    dsimp only [g]; simp_rw [fun y ↦ jacobianMatrix_mollifiedRatio hM B hε y i j]
    exact (hcont_inv.mul continuous_const).sub
      (((continuous_const.mul (hcont_inv.pow 2)).mul
        ((PiLp.continuous_apply 2 _ i).comp hcontB)).mul
        ((PiLp.continuous_apply 2 _ j).comp hcontM))
  exact Integrable.of_bound hcont.aestronglyMeasurable _ (ae_of_all _ hjac_bound)

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖),
    pow_le_pow_left₀ (norm_nonneg _) h1 2]

/-- **Singular quadratic-denominator SURE theorem**: for `3 ≤ K`, positive definite `S` and `M`,
arbitrary `B`, and `g x = (⟪x, M x⟫)⁻¹ • B x`, the estimator `x - g x` has finite Gaussian risk
and satisfies the formal SURE identity without requiring differentiability at `0`. -/
theorem sure_quadratic_ratio {K : ℕ} (hK : 3 ≤ K)
    {S M : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hM : M.PosDef)
    (B : Matrix (Fin K) (Fin K) ℝ) (τ : EuclideanSpace ℝ (Fin K)) :
    let g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
      fun x ↦ (⟪x, M.toEuclideanLin x⟫)⁻¹ • B.toEuclideanLin x
    Integrable (fun x ↦ ‖(x - g x) - τ‖ ^ 2) (multivariateGaussian τ S) ∧
      gaussianRisk S (fun x ↦ x - g x) τ =
        S.trace +
          ∫ x, (‖B.toEuclideanLin x‖ ^ 2 / ⟪x, M.toEuclideanLin x⟫ ^ 2 -
            2 * (S * B).trace / ⟪x, M.toEuclideanLin x⟫ +
            4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / ⟪x, M.toEuclideanLin x⟫ ^ 2)
            ∂(multivariateGaussian τ S) := by
  intro g
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian τ S
  obtain ⟨cM, hcM, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef (by omega : 0 < K) hM
  let CB : ℝ := ‖B.toEuclideanLin.toContinuousLinearMap‖
  let CMSB : ℝ := ‖(M * S * B).toEuclideanLin.toContinuousLinearMap‖
  have hinv_int := integrable_inv_norm_sq_multivariateGaussian_of_posDef hK hS τ
  have hsub_int : Integrable (fun x ↦ ‖x - τ‖ ^ 2) γ :=
    integrable_sq_norm_sub_multivariateGaussian τ
  have hae_ne := ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ
  have hg_norm_bound {ε : ℝ} (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin K)} (hx : x ≠ 0) :
      ‖(⟪x, M.toEuclideanLin x⟫ + ε)⁻¹ • B.toEuclideanLin x‖ ^ 2 ≤
        (CB / cM) ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hden_pos : 0 < ⟪x, M.toEuclideanLin x⟫ + ε := by linarith [mul_pos hcM hx2, hlow x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos), mul_pow, inv_pow]
    have hBy : ‖B.toEuclideanLin x‖ ≤ CB * ‖x‖ :=
      B.toEuclideanLin.toContinuousLinearMap.le_opNorm x
    have hden_le : cM * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫ + ε := by linarith [hlow x]
    calc ((⟪x, M.toEuclideanLin x⟫ + ε) ^ 2)⁻¹ * ‖B.toEuclideanLin x‖ ^ 2
        ≤ ((cM * ‖x‖ ^ 2) ^ 2)⁻¹ * (CB * ‖x‖) ^ 2 := by gcongr
      _ = (CB / cM) ^ 2 * (‖x‖ ^ 2)⁻¹ := by field_simp [hcM.ne', (norm_pos_iff.mpr hx).ne']
  have hboundL_int : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦
        2 * ‖x - τ‖ ^ 2 + 2 * (CB / cM) ^ 2 * (‖x‖ ^ 2)⁻¹) γ :=
    (hsub_int.const_mul 2).add (hinv_int.const_mul (2 * (CB / cM) ^ 2))
  have hlhs_int : Integrable (fun x ↦ ‖(x - g x) - τ‖ ^ 2) γ := by
    refine hboundL_int.mono' (by fun_prop) ?_
    filter_upwards [hae_ne] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_right_comm]
    have hgb := hg_norm_bound le_rfl hx; simp only [add_zero] at hgb
    nlinarith [norm_sub_sq_le_two (x - τ) (g x)]
  refine ⟨hlhs_int, ?_⟩
  let gn : ℕ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun n x ↦ (⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹)⁻¹ • B.toEuclideanLin x
  let L : ℕ → EuclideanSpace ℝ (Fin K) → ℝ := fun n x ↦ ‖(x - gn n x) - τ‖ ^ 2
  let R : ℕ → EuclideanSpace ℝ (Fin K) → ℝ := fun n x ↦
    ‖B.toEuclideanLin x‖ ^ 2 / (⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹) ^ 2 -
      2 * (S * B).trace / (⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹) +
      4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / (⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹) ^ 2
  have heq_n (n : ℕ) : ∫ x, L n x ∂γ = S.trace + ∫ x, R n x ∂γ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    obtain ⟨hmem, hjac⟩ := mollifiedRatio_memLp_and_jac_int (by omega : 0 < K) hM B hε_pos τ
    have hsure := sure_risk_identity hS τ
      (fun x ↦ (hasFDerivAt_mollifiedRatio hM B hε_pos x).differentiableAt) hmem hjac
    rw [gaussianRisk_def] at hsure; refine hsure.trans ?_
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hden_pos : 0 < ⟪x, M.toEuclideanLin x⟫ + ε := by
      linarith [hlow x, mul_nonneg hcM.le (sq_nonneg ‖x‖)]
    have hnorm : ‖gn n x‖ ^ 2 = ‖B.toEuclideanLin x‖ ^ 2 / (⟪x, M.toEuclideanLin x⟫ + ε) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos), mul_pow, inv_pow,
        div_eq_inv_mul]
    dsimp only; rw [hnorm, trace_mul_jacobian_mollifiedRatio S hM B hε_pos x]
    dsimp only [R]; ring
  have hcontB : Continuous B.toEuclideanLin := continuous_toEuclideanLin B
  have hcontM : Continuous M.toEuclideanLin := continuous_toEuclideanLin M
  have hcontMSB : Continuous (M * S * B).toEuclideanLin := continuous_toEuclideanLin (M * S * B)
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hden_ne (n : ℕ) (x : EuclideanSpace ℝ (Fin K)) :
      ⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹ ≠ 0 := by
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith [hlow x, mul_nonneg hcM.le (sq_nonneg ‖x‖)]
  have htendL : Tendsto (fun n ↦ ∫ x, L n x ∂γ) atTop (𝓝 (∫ x, ‖(x - g x) - τ‖ ^ 2 ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hboundL_int ?_ ?_
    · exact ((((continuous_id.sub
        ((((continuous_id.inner hcontM).add continuous_const).inv₀ (hden_ne n)).smul
          hcontB)).sub continuous_const).norm.pow 2) : Continuous (L n)).aestronglyMeasurable
    · intro n; filter_upwards [hae_ne] with x hx
      dsimp only [L]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_right_comm]
      nlinarith [norm_sub_sq_le_two (x - τ) (gn n x),
        hg_norm_bound (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹) hx]
    · filter_upwards [hae_ne] with x hx
      have hq_pos : 0 < ⟪x, M.toEuclideanLin x⟫ :=
        lt_of_lt_of_le (mul_pos hcM (pow_pos (norm_pos_iff.mpr hx) 2)) (hlow x)
      have hden : Tendsto (fun n : ℕ ↦ ⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 ⟪x, M.toEuclideanLin x⟫) := by simpa using tendsto_const_nhds.add heps
      exact ((tendsto_const_nhds.sub ((hden.inv₀ hq_pos.ne').smul tendsto_const_nhds)).sub
        tendsto_const_nhds).norm.pow 2
  let CR : ℝ := (CB / cM) ^ 2 + 2 * |(S * B).trace| / cM + 4 * CMSB / cM ^ 2
  have htendR : Tendsto (fun n ↦ ∫ x, R n x ∂γ) atTop
      (𝓝 (∫ x, (‖B.toEuclideanLin x‖ ^ 2 / ⟪x, M.toEuclideanLin x⟫ ^ 2 -
        2 * (S * B).trace / ⟪x, M.toEuclideanLin x⟫ +
        4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / ⟪x, M.toEuclideanLin x⟫ ^ 2) ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ CR * (‖x‖ ^ 2)⁻¹)
      (fun n ↦ ?_) (hinv_int.const_mul CR) ?_ ?_
    · exact (by dsimp [R]; fun_prop (disch := intro x; first | exact hden_ne n x |
        exact pow_ne_zero 2 (hden_ne n x)) : Continuous (R n)).aestronglyMeasurable
    · intro n; filter_upwards [hae_ne] with x hx
      let den : ℝ := ⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹
      have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
      have hden : cM * ‖x‖ ^ 2 ≤ den := by
        have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        dsimp [den]; linarith [hlow x]
      have hden_pos : 0 < den := by linarith [mul_pos hcM hx2]
      have hBy : ‖B.toEuclideanLin x‖ ≤ CB * ‖x‖ :=
        B.toEuclideanLin.toContinuousLinearMap.le_opNorm x
      have hcs := abs_inner_toEuclideanLin_le (M * S * B) x
      have ht1 : |‖B.toEuclideanLin x‖ ^ 2 / den ^ 2| ≤ (CB / cM) ^ 2 * (‖x‖ ^ 2)⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
        calc ‖B.toEuclideanLin x‖ ^ 2 / den ^ 2
            ≤ (CB * ‖x‖) ^ 2 / (cM * ‖x‖ ^ 2) ^ 2 := by gcongr
          _ = (CB / cM) ^ 2 * (‖x‖ ^ 2)⁻¹ := by field_simp [hcM.ne', (norm_pos_iff.mpr hx).ne']
      have ht2 : |2 * (S * B).trace / den| ≤ (2 * |(S * B).trace| / cM) * (‖x‖ ^ 2)⁻¹ := by
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hden_pos]
        calc 2 * |(S * B).trace| / den ≤ 2 * |(S * B).trace| / (cM * ‖x‖ ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hcM hx2) hden
          _ = (2 * |(S * B).trace| / cM) * (‖x‖ ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
      have ht3 : |4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / den ^ 2| ≤
          (4 * CMSB / cM ^ 2) * (‖x‖ ^ 2)⁻¹ := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (pow_pos hden_pos 2)]
        calc 4 * |⟪x, (M * S * B).toEuclideanLin x⟫| / den ^ 2
            ≤ 4 * (CMSB * ‖x‖ ^ 2) / (cM * ‖x‖ ^ 2) ^ 2 := by gcongr
          _ = (4 * CMSB / cM ^ 2) * (‖x‖ ^ 2)⁻¹ := by
              field_simp [hcM.ne', (norm_pos_iff.mpr hx).ne']
      rw [Real.norm_eq_abs]; dsimp only [R]
      have htri : |‖B.toEuclideanLin x‖ ^ 2 / den ^ 2 - 2 * (S * B).trace / den +
          4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / den ^ 2| ≤
          |‖B.toEuclideanLin x‖ ^ 2 / den ^ 2| + |2 * (S * B).trace / den| +
            |4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / den ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      change |‖B.toEuclideanLin x‖ ^ 2 / den ^ 2 - 2 * (S * B).trace / den +
          4 * ⟪x, (M * S * B).toEuclideanLin x⟫ / den ^ 2| ≤ CR * (‖x‖ ^ 2)⁻¹
      dsimp only [CR]; linarith
    · filter_upwards [hae_ne] with x hx
      have hq_pos : 0 < ⟪x, M.toEuclideanLin x⟫ :=
        lt_of_lt_of_le (mul_pos hcM (pow_pos (norm_pos_iff.mpr hx) 2)) (hlow x)
      have hden : Tendsto (fun n : ℕ ↦ ⟪x, M.toEuclideanLin x⟫ + ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 ⟪x, M.toEuclideanLin x⟫) := by simpa using tendsto_const_nhds.add heps
      exact ((tendsto_const_nhds.div (hden.pow 2) (pow_ne_zero 2 hq_pos.ne')).sub
        (tendsto_const_nhds.div hden hq_pos.ne')).add
        (tendsto_const_nhds.div (hden.pow 2) (pow_ne_zero 2 hq_pos.ne'))
  rw [gaussianRisk_def]
  exact tendsto_nhds_unique htendL ((tendsto_const_nhds.add htendR).congr fun n ↦ (heq_n n).symm)

end QuadraticRatioSURE

end Papers.arxiv_2602_07404

end
