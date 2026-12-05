module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cash Cherry, Samy Wu Fung, Luis Tenorio,
   Ebru Bozdağ, "A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation
   for Large-Scale PDE-Constrained Inverse Problems", arXiv:2603.06899 (v1),
   https://arxiv.org/abs/2603.06899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2603_06899.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tikhonov–Helmholtz Regularization, Woodbury Subspace Updates, and Receiver-Weighted Misfits

Formalization under standard Lean axioms of the smoothing Tikhonov regularizer and sublevel
compactness, the discrete Helmholtz–Laplacian smoothing operator versus the singular pure Neumann
Laplacian, the $N \times N$ Sherman–Morrison–Woodbury capacitance formula for the Gradient-Only
Gauss–Newton (GOGN) step, the single-source / rank-one reduction of GOGN to scaled gradient
descent, and the Gaussian receiver-weighted full-waveform inversion (FWI) data misfit.

## Main declarations

- **Tikhonov smoothing regularizer & compactness**: `tikhonovRegularizer`,
  `tikhonovRegularizer_eq_quadForm`, `contDiff_tikhonovRegularizer`,
  `hasGradientAt_tikhonovRegularizer`, `gradient_tikhonovRegularizer`,
  `hessianMatrix_tikhonovRegularizer`, `tikhonovRegularizer_gram_posDef`,
  `tikhonovRegularizer_hessian_posDef`, `exists_inSpectralInterval_of_posDef`,
  `exists_tikhonovRegularizer_inSpectralInterval`, `tikhonovRegularizer_ge_of_inSpectralInterval`,
  `isCompact_sublevelSet_empiricalObjective_tikhonov`,
  `isCompact_sublevelSet_leastSquaresObjective_tikhonov`.
- **Discrete Helmholtz–Laplacian smoothing**: `helmholtzSmoothingOp`, `helmholtzSmoothingOp_isSymm`,
  `helmholtzSmoothingOp_gram_quadForm_ge`, `helmholtzSmoothingOp_gram_posDef`,
  `helmholtzSmoothingOp_isUnit`, `discreteNeumannLaplacian`, `discreteNeumannLaplacian_quadForm`,
  `discreteNeumannLaplacian_isSymm`, `neg_discreteNeumannLaplacian_posSemidef`,
  `discreteNeumannLaplacian_mulVec_ones`, `not_posDef_discreteNeumannLaplacian_gram`,
  `not_isUnit_discreteNeumannLaplacian`,
  `helmholtzSmoothingOp_discreteNeumannLaplacian_gram_posDef`,
  `helmholtzSmoothingOp_discreteNeumannLaplacian_isUnit`.
- **$N \times N$ Woodbury GOGN update & sign analysis**: `gognCapacitance`,
  `gognCapacitance_posDef`, `gognCapacitance_isUnit`, `gognHessian_tikhonov_inv`,
  `gognWoodburyStep`, `gognHessian_tikhonov_mulVec_gognWoodburyStep`,
  `gognWoodburyStep_eq_gognStep`, `lsGognWoodburyStep_eq_lsGognStep`,
  `gognHessian_tikhonov_mulVec_ne_pos_grad`,
  `inner_grad_pos_of_gognHessian_tikhonov_mulVec_eq_pos_grad`, `woodbury_rhs_sign_counterexample`.
- **Single-source / rank-one reduction**: `isotropicRegularizer_eq_tikhonovRegularizer`,
  `gognStep_rank_one_isotropic`, `lsGognStep_rank_one_isotropic`,
  `gognStep_single_source_isotropic`, `lsGognStep_single_source_isotropic`.
- **Gaussian receiver-weighted FWI misfit**: `gaussianKernel`, `gaussianKernel_pos`,
  `gaussianKernel_neg`, `receiverDensityFactor`, `receiverDensityFactor_pos`, `receiverWeight`,
  `receiverWeight_pos`, `unweightedSeismogramMisfit`, `weightedSeismogramMisfit`,
  `weightedSeismogramMisfit_ones`, `weightedForwardOp`, `weightedObsData`,
  `weightedSeismogramMisfit_eq_dataMisfit`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.06899v1`): §3.5 (p. 9, l. 373)
and §5.1 (p. 11, ll. 431–437) for `tikhonovRegularizer`, `helmholtzSmoothingOp`, and
`discreteNeumannLaplacian`; §5.2 (p. 13, ll. 498–507) for `gognCapacitance` and `gognWoodburyStep`;
§5.3 (p. 14, l. 551) for `gognStep_rank_one_isotropic`, `lsGognStep_rank_one_isotropic`,
`gognStep_single_source_isotropic`, and `lsGognStep_single_source_isotropic`; Appendix A.1
(`\label{app:additional_experimental_details}`, pp. 18–19, ll. 807–830) for `gaussianKernel`,
`receiverDensityFactor`, `receiverWeight`, and `weightedSeismogramMisfit_eq_dataMisfit`.

## Formalization Notes

In §5.2 (p. 13, line 498) of `arXiv:2603.06899v1`, the inline prose writes
$((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D) p_k = \nabla F(m_k)$ without the leading minus
sign from `\label{eq:GOGN_update_explicit}`, whereas the displayed Woodbury update (lines 500–504)
solves $((J^{\mathrm{GO}})^\top J^{\mathrm{GO}} + D^\top D) p_k = -\nabla F(m_k)$ and matches
`gognStep` (`gognWoodburyStep_eq_gognStep`, `gognHessian_tikhonov_mulVec_gognWoodburyStep`,
`gognHessian_tikhonov_mulVec_ne_pos_grad`, `woodbury_rhs_sign_counterexample`); see
`README.md#formalization-notes`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2603_06899

/-! ### 1. Tikhonov Smoothing Regularizer and Sublevel Compactness -/

section TikhonovRegularizer
variable {p q n N : ℕ}

private lemma dotProduct_self_pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
private lemma dotProduct_self_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
private lemma mulVec_self_dotProduct_eq_gram {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (v : Fin c → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
private lemma vecMulVec_mulVec {r c : ℕ} (u : Fin r → ℝ) (w v : Fin c → ℝ) :
    Matrix.vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]; ring
private lemma eq_of_isUnit_det_mulVec_eq {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hdet : IsUnit H.det) {x y : Fin k → ℝ} (h : H *ᵥ x = H *ᵥ y) : x = y := by
  calc x = (H⁻¹ * H) *ᵥ x := by rw [Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec]
    _ = H⁻¹ *ᵥ (H *ᵥ y) := by rw [← Matrix.mulVec_mulVec, h]
    _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec]
private lemma gradient_experimentMisfit_eq_zero_of_nonpos
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {i : Fin N} {m : EuclideanSpace ℝ (Fin p)}
    (hG : DifferentiableAt ℝ (G i) m) (hle : experimentMisfit G d i m ≤ 0) :
    ∇ (experimentMisfit G d i) m = 0 := by
  have heq0 := le_antisymm hle (experimentMisfit_nonneg G d i m)
  have hres0 : residual G d i m = 0 :=
    sub_eq_zero.mpr ((experimentMisfit_eq_zero_iff G d i m).mp heq0)
  rw [gradient_experimentMisfit d hG, hres0, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]

section TikhonovBasic
variable (D : Matrix (Fin q) (Fin p) ℝ) (mRef m : EuclideanSpace ℝ (Fin p))

/-- Tikhonov smoothing regularizer $R(m) = \frac{1}{2} \|D(m - m_{\mathrm{ref}})\|^2$. -/
noncomputable def tikhonovRegularizer : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (m - mRef).ofLp)‖ ^ 2
theorem tikhonovRegularizer_def :
    tikhonovRegularizer D mRef m = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (m - mRef).ofLp)‖ ^ 2 := rfl
@[simp, grind =] theorem tikhonovRegularizer_apply :
    tikhonovRegularizer D mRef m = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (D *ᵥ (m - mRef).ofLp)‖ ^ 2 := rfl
/-- At the reference model `mRef`, `tikhonovRegularizer D mRef mRef` vanishes. -/
theorem tikhonovRegularizer_self : tikhonovRegularizer D mRef mRef = 0 := by simp
/-- Nonnegativity of `tikhonovRegularizer D mRef m`. -/
theorem tikhonovRegularizer_nonneg : 0 ≤ tikhonovRegularizer D mRef m :=
  mul_nonneg (by norm_num) (sq_nonneg _)
/-- Quadratic-form identity $R(m) = \frac{1}{2} (m - m_{\mathrm{ref}})^\top D^\top D
(m - m_{\mathrm{ref}})$. -/
theorem tikhonovRegularizer_eq_quadForm : tikhonovRegularizer D mRef m =
    (1 / 2 : ℝ) * ((m - mRef).ofLp ⬝ᵥ ((Dᵀ * D) *ᵥ (m - mRef).ofLp)) := by
  rw [tikhonovRegularizer_def, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVec_self_dotProduct_eq_gram]
end TikhonovBasic

private noncomputable def matrixEuclideanCLM {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap
private lemma matrixEuclideanCLM_apply {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) : matrixEuclideanCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  (Matrix.toLpLin_apply 2 2 A x).symm
private lemma toMatrix_matrixEuclideanCLM {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin c) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin r) ℝ).toBasis (matrixEuclideanCLM A).toLinearMap = A := by
  change LinearMap.toMatrix _ _ (Matrix.toEuclideanLin A) = A
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
private lemma hasFDerivAt_clm_sub_const {r c : ℕ}
    (L : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (mRef m : EuclideanSpace ℝ (Fin c)) : HasFDerivAt (fun x ↦ L (x - mRef)) L m := by
  have hsub : (fun x ↦ L (x - mRef)) = fun x ↦ L x - L mRef := funext fun x ↦ map_sub L x mRef
  rw [hsub]; exact L.hasFDerivAt.sub_const (L mRef)

section TikhonovCalculus
variable (D : Matrix (Fin q) (Fin p) ℝ) (mRef m : EuclideanSpace ℝ (Fin p))

/-- Infinite smoothness ($C^\infty$) of `tikhonovRegularizer D mRef`. -/
theorem contDiff_tikhonovRegularizer : ContDiff ℝ ⊤ (tikhonovRegularizer D mRef) := by
  have hnorm_sq : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin q) ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin q) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  have hfn : tikhonovRegularizer D mRef =
      fun x ↦ (1 / 2 : ℝ) * ‖matrixEuclideanCLM D (x - mRef)‖ ^ 2 :=
    funext fun x ↦ by rw [tikhonovRegularizer_def, matrixEuclideanCLM_apply]
  rw [hfn]; exact contDiff_const.mul
    (hnorm_sq.comp ((matrixEuclideanCLM D).contDiff.comp (contDiff_id.sub contDiff_const)))

/-- `HasGradientAt` for `tikhonovRegularizer`: $\nabla R(m) = D^\top D (m - m_{\mathrm{ref}})$. -/
theorem hasGradientAt_tikhonovRegularizer : HasGradientAt (tikhonovRegularizer D mRef)
    (WithLp.toLp 2 ((Dᵀ * D) *ᵥ (m - mRef).ofLp)) m := by
  let L := matrixEuclideanCLM D
  have hg := PaperLib.Optimization.hasGradientAt_half_norm_sq
    (hasFDerivAt_clm_sub_const L mRef m) (toMatrix_matrixEuclideanCLM D).symm
  have hfn : (fun x ↦ (1 / 2 : ℝ) * ‖L (x - mRef)‖ ^ 2) = tikhonovRegularizer D mRef :=
    funext fun x ↦ by rw [tikhonovRegularizer_def, matrixEuclideanCLM_apply]
  have hvec : WithLp.toLp 2 (Dᵀ *ᵥ (L (m - mRef)).ofLp) =
      WithLp.toLp 2 ((Dᵀ * D) *ᵥ (m - mRef).ofLp) := by
    rw [matrixEuclideanCLM_apply, Matrix.mulVec_mulVec]
  rwa [hfn, hvec] at hg

/-- Fréchet differentiability of `tikhonovRegularizer D mRef` at `m`. -/
theorem differentiableAt_tikhonovRegularizer :
    DifferentiableAt ℝ (tikhonovRegularizer D mRef) m :=
  (hasGradientAt_tikhonovRegularizer D mRef m).differentiableAt
/-- Global Fréchet differentiability of `tikhonovRegularizer D mRef`. -/
theorem differentiable_tikhonovRegularizer : Differentiable ℝ (tikhonovRegularizer D mRef) :=
  fun x ↦ differentiableAt_tikhonovRegularizer D mRef x
/-- Gradient formula $\nabla R(m) = D^\top D (m - m_{\mathrm{ref}})$ for `tikhonovRegularizer`. -/
theorem gradient_tikhonovRegularizer :
    ∇ (tikhonovRegularizer D mRef) m = WithLp.toLp 2 ((Dᵀ * D) *ᵥ (m - mRef).ofLp) :=
  (hasGradientAt_tikhonovRegularizer D mRef m).gradient

/-- Coordinate Hessian matrix identity $\nabla^2 R(m) = D^\top D$ for `tikhonovRegularizer`. -/
theorem hessianMatrix_tikhonovRegularizer :
    Optimization.hessianMatrix (tikhonovRegularizer D mRef) m = Dᵀ * D := by
  have hcd2 : ContDiffAt ℝ 2 (tikhonovRegularizer D mRef) m :=
    ((contDiff_tikhonovRegularizer D mRef).of_le (by simp)).contDiffAt
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (tikhonovRegularizer D mRef)) m :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let M := matrixEuclideanCLM (Dᵀ * D)
  have hgrad_eq : ∇ (tikhonovRegularizer D mRef) = fun x ↦ M (x - mRef) := by
    ext x k; rw [gradient_tikhonovRegularizer, matrixEuclideanCLM_apply]
  have hfd_grad : HasFDerivAt (∇ (tikhonovRegularizer D mRef)) M m :=
    hgrad_eq ▸ hasFDerivAt_clm_sub_const M mRef m
  have hsymm : (Dᵀ * D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k, hfd_grad.fderiv,
    matrixEuclideanCLM_apply]
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext r; simp [Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single_one]; exact congr_fun (congr_fun hsymm.eq j) k
end TikhonovCalculus

/-- Positive definiteness of `Dᵀ * D` when `D : Matrix (Fin p) (Fin p) ℝ` satisfies `IsUnit D`. -/
theorem tikhonovRegularizer_gram_posDef {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D) :
    (Dᵀ * D).PosDef := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hHerm : (Dᵀ * D).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  simp only [star_trivial, ← mulVec_self_dotProduct_eq_gram]
  refine dotProduct_self_pos_of_ne_zero fun hDv ↦ hv <|
    eq_of_isUnit_det_mulVec_eq hdet (by rw [hDv, Matrix.mulVec_zero])
/-- Positive definiteness of `Dᵀ * D` and `Optimization.hessianMatrix (tikhonovRegularizer D mRef)
m` when `IsUnit D`. -/
theorem tikhonovRegularizer_hessian_posDef {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D)
    (mRef m : EuclideanSpace ℝ (Fin p)) :
    (Dᵀ * D).PosDef ∧ (Optimization.hessianMatrix (tikhonovRegularizer D mRef) m).PosDef := by
  have hgram := tikhonovRegularizer_gram_posDef hD
  exact ⟨hgram, (hessianMatrix_tikhonovRegularizer D mRef m).symm ▸ hgram⟩
/-- Every positive-definite `p × p` real matrix lies in `[μ, M]` for some `0 < μ ≤ M`. -/
theorem exists_inSpectralInterval_of_posDef {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    ∃ μ M : ℝ, 0 < μ ∧ μ ≤ M ∧ InSpectralInterval μ M P := by
  have hSymm : P.IsSymm := hP.isHermitian.isSymm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨1, 1, zero_lt_one, le_rfl, (inSpectralInterval_iff_quadForm hSymm).mpr fun v ↦ ?_⟩
    rw [Subsingleton.elim v 0]; simp
  · let S : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp [S]⟩
    let q : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ ⟪u, matrixEuclideanCLM P u⟫_ℝ
    have hq_eq : ∀ u : EuclideanSpace ℝ (Fin p), q u = u.ofLp ⬝ᵥ (P *ᵥ u.ofLp) := fun u ↦ by
      dsimp only [q]
      rw [matrixEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    have hq_cont : Continuous q := continuous_id.inner (matrixEuclideanCLM P).continuous
    obtain ⟨uMin, huMinS, huMin⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hq_cont.continuousOn
    obtain ⟨uMax, huMaxS, huMax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hS_ne hq_cont.continuousOn
    have huMin_ne : uMin.ofLp ≠ 0 := fun h0 ↦ by
      have hu0 : uMin = 0 := (WithLp.ofLp_injective 2) h0
      rw [Metric.mem_sphere, hu0, dist_self] at huMinS; exact zero_ne_one huMinS
    have hμ_pos : 0 < q uMin := by
      rw [hq_eq]; simpa only [star_trivial] using hP.dotProduct_mulVec_pos huMin_ne
    refine ⟨q uMin, q uMax, hμ_pos, huMin huMaxS,
      (inSpectralInterval_iff_quadForm hSymm).mpr fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ hv (congr_arg WithLp.ofLp hw0)
      have hw_sq : ‖w‖ ^ 2 = v ⬝ᵥ v := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      let u : EuclideanSpace ℝ (Fin p) := ‖w‖⁻¹ • w
      have huS : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hqu : q u = (‖w‖ ^ 2)⁻¹ * (v ⬝ᵥ (P *ᵥ v)) := by
        rw [hq_eq]
        change (‖w‖⁻¹ • v) ⬝ᵥ (P *ᵥ (‖w‖⁻¹ • v)) = (‖w‖ ^ 2)⁻¹ * (v ⬝ᵥ (P *ᵥ v))
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      have hlo : q uMin ≤ q u := huMin huS; have hhi : q u ≤ q uMax := huMax huS
      rw [hqu, hw_sq] at hlo hhi
      have hv_pos : 0 < v ⬝ᵥ v := hw_sq ▸ sq_pos_of_pos hw_pos
      have hlo' := mul_le_mul_of_nonneg_right hlo hv_pos.le
      have hhi' := mul_le_mul_of_nonneg_right hhi hv_pos.le
      have hcancel : (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ (P *ᵥ v)) * (v ⬝ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
        field_simp [hv_pos.ne']
      rw [hcancel] at hlo' hhi'; exact ⟨hlo', hhi'⟩
/-- Uniform spectral bounds $\mu I \preceq \nabla^2 R(m) \preceq M I$ (`0 < μ ≤ M`) for
`tikhonovRegularizer D mRef` whenever `IsUnit D`. -/
theorem exists_tikhonovRegularizer_inSpectralInterval {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : IsUnit D) (mRef : EuclideanSpace ℝ (Fin p)) :
    ∃ μ M : ℝ, 0 < μ ∧ μ ≤ M ∧
      ∀ m, InSpectralInterval μ M (Optimization.hessianMatrix (tikhonovRegularizer D mRef) m) := by
  obtain ⟨μ, M, hμ, hμM, hInt⟩ :=
    exists_inSpectralInterval_of_posDef (tikhonovRegularizer_gram_posDef hD)
  exact ⟨μ, M, hμ, hμM, fun m ↦ (hessianMatrix_tikhonovRegularizer D mRef m).symm ▸ hInt⟩
/-- Coercivity lower bound $\frac{\mu}{2} \|m - m_{\mathrm{ref}}\|^2 \le R(m)$ when `Dᵀ * D` lies in
`[μ, M]`. -/
theorem tikhonovRegularizer_ge_of_inSpectralInterval {D : Matrix (Fin q) (Fin p) ℝ} {μ M : ℝ}
    (hInt : InSpectralInterval μ M (Dᵀ * D)) (mRef m : EuclideanSpace ℝ (Fin p)) :
    (μ / 2) * ‖m - mRef‖ ^ 2 ≤ tikhonovRegularizer D mRef m := by
  have hq := ((inSpectralInterval_iff_quadForm hInt.isSymm).mp hInt (m - mRef).ofLp).1
  have hnorm : ‖m - mRef‖ ^ 2 = (m - mRef).ofLp ⬝ᵥ (m - mRef).ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [tikhonovRegularizer_eq_quadForm, hnorm]; linarith
/-- Sublevel-set compactness for `empiricalObjective φ (tikhonovRegularizer D mRef)` for any
continuous nonnegative per-experiment misfits `φ i` and invertible `D`. -/
theorem isCompact_sublevelSet_empiricalObjective_tikhonov
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hφ_cont : ∀ i, Continuous (φ i)) (hφ_nonneg : ∀ i m, 0 ≤ φ i m) (hD : IsUnit D)
    (mRef m₀ : EuclideanSpace ℝ (Fin p)) :
    IsCompact
      (Optimization.sublevelSet (empiricalObjective φ (tikhonovRegularizer D mRef)) m₀) := by
  let F := empiricalObjective φ (tikhonovRegularizer D mRef)
  have hsum_cont : Continuous (fun m ↦ ∑ i : Fin N, φ i m) := by
    suffices ∀ s : Finset (Fin N), Continuous (fun m ↦ ∑ i ∈ s, φ i m) from this Finset.univ
    intro s; induction s using Finset.cons_induction with
    | empty =>
        have h0 : (fun m ↦ ∑ i ∈ (∅ : Finset (Fin N)), φ i m) = fun _ ↦ 0 :=
          funext fun _ ↦ Finset.sum_empty
        rw [h0]; exact continuous_const
    | cons i s hi ih =>
        have hcons : (fun m ↦ ∑ j ∈ s.cons i hi, φ j m) = fun m ↦ φ i m + ∑ j ∈ s, φ j m :=
          funext fun _ ↦ Finset.sum_cons hi
        rw [hcons]; exact (hφ_cont i).add ih
  have hF_eq : F = fun m ↦ (∑ i, φ i m) + tikhonovRegularizer D mRef m :=
    funext (empiricalObjective_apply φ (tikhonovRegularizer D mRef))
  have hF_cont : Continuous F := by
    rw [hF_eq]; exact hsum_cont.add (contDiff_tikhonovRegularizer D mRef).continuous
  obtain ⟨μ, _, hμ, _, hInt⟩ :=
    exists_inSpectralInterval_of_posDef (tikhonovRegularizer_gram_posDef hD)
  have hbdd : Bornology.IsBounded (Optimization.sublevelSet F m₀) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt ((2 / μ) * F m₀) + ‖mRef‖, fun m hm ↦ ?_⟩
    rw [Optimization.mem_sublevelSet_iff] at hm
    have hcoerc := tikhonovRegularizer_ge_of_inSpectralInterval hInt mRef m
    have hmis_nn : 0 ≤ empiricalMisfit φ m := empiricalMisfit_nonneg fun i ↦ hφ_nonneg i m
    have hFm : F m = empiricalMisfit φ m + tikhonovRegularizer D mRef m :=
      empiricalObjective_def φ (tikhonovRegularizer D mRef) m
    have hsq_le : ‖m - mRef‖ ^ 2 ≤ (2 / μ) * F m₀ := by
      have h1 : (μ / 2) * ‖m - mRef‖ ^ 2 ≤ F m₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hμ.le)
      have hcancel : (2 / μ) * ((μ / 2) * ‖m - mRef‖ ^ 2) = ‖m - mRef‖ ^ 2 := by
        field_simp [hμ.ne']
      rwa [hcancel] at h2
    have hnorm_sub : ‖m - mRef‖ ≤ Real.sqrt ((2 / μ) * F m₀) := by
      rw [← Real.sqrt_sq (norm_nonneg (m - mRef))]; exact Real.sqrt_le_sqrt hsq_le
    have htri : ‖m‖ ≤ ‖m - mRef‖ + ‖mRef‖ := by
      simpa only [sub_add_cancel] using norm_add_le (m - mRef) mRef
    linarith
  exact Optimization.isCompact_sublevelSet_of_isBounded_of_continuous hF_cont hbdd
/-- Sublevel-set compactness for `leastSquaresObjective G d (tikhonovRegularizer D mRef)` for any
continuous forward operators `G i` and invertible smoothing matrix `D`. -/
theorem isCompact_sublevelSet_leastSquaresObjective_tikhonov
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {D : Matrix (Fin p) (Fin p) ℝ}
    (hG : ∀ i, Continuous (G i)) (hD : IsUnit D) (mRef m₀ : EuclideanSpace ℝ (Fin p)) :
    IsCompact
      (Optimization.sublevelSet (leastSquaresObjective G d (tikhonovRegularizer D mRef)) m₀) := by
  have heq : leastSquaresObjective G d (tikhonovRegularizer D mRef) =
      empiricalObjective (experimentMisfit G d) (tikhonovRegularizer D mRef) :=
    funext (leastSquaresObjective_def G d (tikhonovRegularizer D mRef))
  rw [heq]
  refine isCompact_sublevelSet_empiricalObjective_tikhonov (fun i ↦ ?_)
    (fun i m ↦ experimentMisfit_nonneg G d i m) hD mRef m₀
  have hexp : experimentMisfit G d i = fun m ↦ (1 / 2 : ℝ) * ‖G i m - d i‖ ^ 2 :=
    funext (experimentMisfit_apply G d i)
  rw [hexp]; exact continuous_const.mul (((hG i).sub continuous_const).norm.pow 2)
end TikhonovRegularizer

/-! ### 2. Discrete Helmholtz–Laplacian Smoothing Operator -/

section HelmholtzLaplacian
variable {p : ℕ}

/-- Discrete Helmholtz–Laplacian smoothing matrix $D = \lambda (\nu I - L)$. -/
def helmholtzSmoothingOp (lam ν : ℝ) (L : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  lam • (ν • (1 : Matrix (Fin p) (Fin p) ℝ) - L)
theorem helmholtzSmoothingOp_def (lam ν : ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    helmholtzSmoothingOp lam ν L = lam • (ν • (1 : Matrix (Fin p) (Fin p) ℝ) - L) := rfl
@[simp, grind =] theorem helmholtzSmoothingOp_apply (lam ν : ℝ) (L : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : helmholtzSmoothingOp lam ν L i j =
      lam * ((if i = j then ν else 0) - L i j) := by
  simp [helmholtzSmoothingOp_def, Matrix.one_apply]

/-- Symmetry of `helmholtzSmoothingOp lam ν L` when `L` is symmetric. -/
theorem helmholtzSmoothingOp_isSymm (lam ν : ℝ) {L : Matrix (Fin p) (Fin p) ℝ} (hL : L.IsSymm) :
    (helmholtzSmoothingOp lam ν L).IsSymm := by
  rw [helmholtzSmoothingOp_def]; exact ((Matrix.isSymm_one.smul ν).sub hL).smul lam
/-- Lower quadratic-form bound $(\lambda \nu)^2 \|v\|^2 \le v^\top (D^\top D) v$ for
$D = \lambda (\nu I - L)$ whenever $0 \le \nu$ and $-L$ is positive semidefinite. -/
theorem helmholtzSmoothingOp_gram_quadForm_ge (lam : ℝ) {ν : ℝ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hν : 0 ≤ ν) (hL : (-L).PosSemidef) (v : Fin p → ℝ) :
    (lam * ν) ^ 2 * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (((helmholtzSmoothingOp lam ν L)ᵀ * helmholtzSmoothingOp lam ν L) *ᵥ v) := by
  rw [← mulVec_self_dotProduct_eq_gram]
  have hmul : helmholtzSmoothingOp lam ν L *ᵥ v = lam • (ν • v + (-L) *ᵥ v) := by
    rw [helmholtzSmoothingOp_def, sub_eq_add_neg, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  let w : Fin p → ℝ := (-L) *ᵥ v
  have hexp : (ν • v + w) ⬝ᵥ (ν • v + w) = ν ^ 2 * (v ⬝ᵥ v) + 2 * ν * (v ⬝ᵥ w) + w ⬝ᵥ w := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w v]; ring
  have hvw : 0 ≤ v ⬝ᵥ w := by simpa only [star_trivial, w] using hL.dotProduct_mulVec_nonneg v
  have hww : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg w
  have hinner_ge : ν ^ 2 * (v ⬝ᵥ v) ≤ (ν • v + w) ⬝ᵥ (ν • v + w) := by
    rw [hexp]; nlinarith [mul_nonneg hν hvw]
  calc (lam * ν) ^ 2 * (v ⬝ᵥ v) = lam ^ 2 * (ν ^ 2 * (v ⬝ᵥ v)) := by ring
    _ ≤ lam ^ 2 * ((ν • v + w) ⬝ᵥ (ν • v + w)) := mul_le_mul_of_nonneg_left hinner_ge (sq_nonneg _)
    _ = lam * (lam * ((ν • v + w) ⬝ᵥ (ν • v + w))) := by ring
/-- Positive definiteness of `(helmholtzSmoothingOp lam ν L)ᵀ * helmholtzSmoothingOp lam ν L`
whenever `lam ≠ 0`, `0 < ν`, and `(-L).PosSemidef`. -/
theorem helmholtzSmoothingOp_gram_posDef {lam ν : ℝ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hlam : lam ≠ 0) (hν : 0 < ν) (hL : (-L).PosSemidef) :
    ((helmholtzSmoothingOp lam ν L)ᵀ * helmholtzSmoothingOp lam ν L).PosDef := by
  let D := helmholtzSmoothingOp lam ν L
  have hHerm : (Dᵀ * D).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  simp only [star_trivial]
  exact lt_of_lt_of_le
    (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hlam hν.ne')) (dotProduct_self_pos_of_ne_zero hv))
    (helmholtzSmoothingOp_gram_quadForm_ge lam hν.le hL v)
/-- Invertibility (`IsUnit`) of `helmholtzSmoothingOp lam ν L` whenever `lam ≠ 0`, `0 < ν`, and
`(-L).PosSemidef`. -/
theorem helmholtzSmoothingOp_isUnit {lam ν : ℝ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hlam : lam ≠ 0) (hν : 0 < ν) (hL : (-L).PosSemidef) :
    IsUnit (helmholtzSmoothingOp lam ν L) := by
  let D := helmholtzSmoothingOp lam ν L
  have hgram : IsUnit (Dᵀ * D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (helmholtzSmoothingOp_gram_posDef hlam hν hL).isUnit
  rw [Matrix.det_mul, Matrix.det_transpose] at hgram
  exact (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_of_mul_isUnit_right hgram)

/-- Concrete 1D finite-difference Neumann Laplacian `-Matrix.neumannLaplacian1D p` on `Fin p`. -/
def discreteNeumannLaplacian (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  -Matrix.neumannLaplacian1D p
theorem discreteNeumannLaplacian_def (p : ℕ) :
    discreteNeumannLaplacian p = -Matrix.neumannLaplacian1D p := rfl
@[simp, grind =] theorem discreteNeumannLaplacian_apply (p : ℕ) (i j : Fin p) :
    discreteNeumannLaplacian p i j = -Matrix.neumannLaplacian1D p i j := rfl
/-- Discrete Dirichlet energy identity
$u^\top (\Delta_N v) = -\sum_{k=0}^{p-2} (u_{k+1} - u_k)(v_{k+1} - v_k)$. -/
theorem discreteNeumannLaplacian_quadForm (p : ℕ) (u v : Fin p → ℝ) :
    u ⬝ᵥ (discreteNeumannLaplacian p *ᵥ v) = -∑ k : Fin (p - 1),
      (u ⟨k.1 + 1, by omega⟩ - u ⟨k.1, by omega⟩) *
        (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) := by
  rw [discreteNeumannLaplacian_def, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.neumannDiffMatrix_mulVec, Matrix.neumannDiffMatrix_mulVec]
/-- Symmetry of `discreteNeumannLaplacian p`. -/
theorem discreteNeumannLaplacian_isSymm (p : ℕ) : (discreteNeumannLaplacian p).IsSymm := by
  rw [discreteNeumannLaplacian_def]
  exact (Matrix.isSymm_neumannLaplacian1D p).neg
/-- Positive semidefiniteness of `-discreteNeumannLaplacian p`. -/
theorem neg_discreteNeumannLaplacian_posSemidef (p : ℕ) :
    (-discreteNeumannLaplacian p).PosSemidef := by
  rw [discreteNeumannLaplacian_def, neg_neg]
  exact Matrix.posSemidef_neumannLaplacian1D p
/-- Constant vectors lie in the kernel of `discreteNeumannLaplacian p`. -/
theorem discreteNeumannLaplacian_mulVec_ones (p : ℕ) :
    discreteNeumannLaplacian p *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [discreteNeumannLaplacian_def, Matrix.neg_mulVec]
  change -(Matrix.neumannLaplacian1D p *ᵥ Function.const (Fin p) 1) = 0
  rw [Matrix.neumannLaplacian1D_mulVec_const_eq_zero, neg_zero]
/-- For `1 ≤ p`, `(discreteNeumannLaplacian p)ᵀ * discreteNeumannLaplacian p` is not positive
definite due to its constant-mode kernel. -/
theorem not_posDef_discreteNeumannLaplacian_gram {p : ℕ} (hp : 1 ≤ p) :
    ¬ ((discreteNeumannLaplacian p)ᵀ * discreteNeumannLaplacian p).PosDef := by
  intro hpd
  let ones : Fin p → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, hp⟩)
  have hpos : 0 < ones ⬝ᵥ
      (((discreteNeumannLaplacian p)ᵀ * discreteNeumannLaplacian p) *ᵥ ones) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hones_ne
  rw [← mulVec_self_dotProduct_eq_gram, discreteNeumannLaplacian_mulVec_ones,
    dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos
/-- For `1 ≤ p`, `discreteNeumannLaplacian p` is singular (`¬ IsUnit`). -/
theorem not_isUnit_discreteNeumannLaplacian {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsUnit (discreteNeumannLaplacian p) :=
  fun hU ↦ not_posDef_discreteNeumannLaplacian_gram hp (tikhonovRegularizer_gram_posDef hU)
/-- Adding the Helmholtz shift $\nu I$ (`lam ≠ 0`, `0 < ν`) makes the Gram matrix of
`helmholtzSmoothingOp lam ν (discreteNeumannLaplacian p)` positive definite for all `p`. -/
theorem helmholtzSmoothingOp_discreteNeumannLaplacian_gram_posDef (p : ℕ) {lam ν : ℝ}
    (hlam : lam ≠ 0) (hν : 0 < ν) :
    ((helmholtzSmoothingOp lam ν (discreteNeumannLaplacian p))ᵀ *
      helmholtzSmoothingOp lam ν (discreteNeumannLaplacian p)).PosDef :=
  helmholtzSmoothingOp_gram_posDef hlam hν (neg_discreteNeumannLaplacian_posSemidef p)
/-- Adding the Helmholtz shift $\nu I$ (`lam ≠ 0`, `0 < ν`) makes
`helmholtzSmoothingOp lam ν (discreteNeumannLaplacian p)` invertible for all `p`. -/
theorem helmholtzSmoothingOp_discreteNeumannLaplacian_isUnit (p : ℕ) {lam ν : ℝ}
    (hlam : lam ≠ 0) (hν : 0 < ν) :
    IsUnit (helmholtzSmoothingOp lam ν (discreteNeumannLaplacian p)) :=
  helmholtzSmoothingOp_isUnit hlam hν (neg_discreteNeumannLaplacian_posSemidef p)
end HelmholtzLaplacian

/-! ### 3. $N \times N$ Woodbury / Capacitance Formula for the GOGN Update -/

section WoodburySubspaceUpdate
variable {p n N : ℕ}

section WoodburyDefs
variable (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ) (D : Matrix (Fin p) (Fin p) ℝ)
  (mRef m : EuclideanSpace ℝ (Fin p))

/-- $N \times N$ GOGN capacitance matrix
$C(m) = I_N + J^{\mathrm{GO}}(m) (D^\top D)^{-1} J^{\mathrm{GO}}(m)^\top$. -/
noncomputable def gognCapacitance : Matrix (Fin N) (Fin N) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) + gognJacobian φ m * (Dᵀ * D)⁻¹ * (gognJacobian φ m)ᵀ
theorem gognCapacitance_def : gognCapacitance φ D m =
    (1 : Matrix (Fin N) (Fin N) ℝ) + gognJacobian φ m * (Dᵀ * D)⁻¹ * (gognJacobian φ m)ᵀ := rfl
@[simp, grind =] theorem gognCapacitance_apply (i j : Fin N) : gognCapacitance φ D m i j =
    (if i = j then (1 : ℝ) else 0) +
      (gognJacobian φ m * (Dᵀ * D)⁻¹ * (gognJacobian φ m)ᵀ) i j := by
  simp [gognCapacitance_def, Matrix.one_apply]
/-- Subspace Woodbury formula for the Tikhonov-regularized GOGN search direction:
$p = (D^\top D)^{-1} J^{\mathrm{GO}}(m)^\top C(m)^{-1}
(J^{\mathrm{GO}}(m)(m - m_{\mathrm{ref}}) - \boldsymbol{\rho}(m)) - (m - m_{\mathrm{ref}})$. -/
noncomputable def gognWoodburyStep : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((Dᵀ * D)⁻¹ *ᵥ ((gognJacobian φ m)ᵀ *ᵥ
    ((gognCapacitance φ D m)⁻¹ *ᵥ
      (gognJacobian φ m *ᵥ (m - mRef).ofLp - (misfitSqrtVec φ m).ofLp))) - (m - mRef).ofLp)
theorem gognWoodburyStep_def : gognWoodburyStep φ D mRef m =
    WithLp.toLp 2 ((Dᵀ * D)⁻¹ *ᵥ ((gognJacobian φ m)ᵀ *ᵥ
      ((gognCapacitance φ D m)⁻¹ *ᵥ
        (gognJacobian φ m *ᵥ (m - mRef).ofLp - (misfitSqrtVec φ m).ofLp))) -
      (m - mRef).ofLp) := rfl
@[simp, grind =] theorem gognWoodburyStep_ofLp : (gognWoodburyStep φ D mRef m).ofLp =
    (Dᵀ * D)⁻¹ *ᵥ ((gognJacobian φ m)ᵀ *ᵥ
      ((gognCapacitance φ D m)⁻¹ *ᵥ
        (gognJacobian φ m *ᵥ (m - mRef).ofLp - (misfitSqrtVec φ m).ofLp))) -
      (m - mRef).ofLp := rfl
end WoodburyDefs

/-- Positive definiteness of `gognCapacitance φ D m` whenever `IsUnit D`. -/
theorem gognCapacitance_posDef (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D) (m : EuclideanSpace ℝ (Fin p)) :
    (gognCapacitance φ D m).PosDef := by
  have hcap := (tikhonovRegularizer_gram_posDef hD).woodbury_capacitance_posDef
    (Matrix.PosDef.one (n := Fin N) (R := ℝ)) (gognJacobian φ m)
  simpa only [gognCapacitance_def, inv_one, Matrix.conjTranspose_eq_transpose_of_trivial] using hcap
/-- Invertibility (`IsUnit`) of `gognCapacitance φ D m` whenever `IsUnit D`. -/
theorem gognCapacitance_isUnit (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D) (m : EuclideanSpace ℝ (Fin p)) :
    IsUnit (gognCapacitance φ D m) :=
  (gognCapacitance_posDef φ hD m).isUnit
/-- Sherman–Morrison–Woodbury inverse of the Tikhonov-regularized GOGN Hessian. -/
theorem gognHessian_tikhonov_inv (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D) (mRef m : EuclideanSpace ℝ (Fin p)) :
    (gognHessian φ (tikhonovRegularizer D mRef) m)⁻¹ =
      (Dᵀ * D)⁻¹ - (Dᵀ * D)⁻¹ * (gognJacobian φ m)ᵀ *
        (gognCapacitance φ D m)⁻¹ * gognJacobian φ m * (Dᵀ * D)⁻¹ := by
  rw [gognHessian_def, hessianMatrix_tikhonovRegularizer, add_comm, gognCapacitance_def]
  have hw := (tikhonovRegularizer_gram_posDef hD).woodbury_inv_eq_sub
    (Matrix.PosDef.one (n := Fin N) (R := ℝ)) (gognJacobian φ m)
  simpa only [Matrix.mul_one, inv_one, Matrix.conjTranspose_eq_transpose_of_trivial] using hw

/-- Normal-equation identity $(J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m) + D^\top D) p =
-\nabla F(m)$ for `gognWoodburyStep`. -/
theorem gognHessian_tikhonov_mulVec_gognWoodburyStep
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : IsUnit D) (mRef : EuclideanSpace ℝ (Fin p)) {m : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) (hzero : ∀ i, φ i m ≤ 0 → ∇ (φ i) m = 0) :
    ((gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D) *ᵥ
        (gognWoodburyStep φ D mRef m).ofLp =
      -(∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m).ofLp := by
  let P := Dᵀ * D; let J := gognJacobian φ m; let C := gognCapacitance φ D m
  let δ := (m - mRef).ofLp; let ρ := (misfitSqrtVec φ m).ofLp; let u := C⁻¹ *ᵥ (J *ᵥ δ - ρ)
  have hP_det := (Matrix.isUnit_iff_isUnit_det P).mp (tikhonovRegularizer_gram_posDef hD).isUnit
  have hC_det := (Matrix.isUnit_iff_isUnit_det C).mp (gognCapacitance_isUnit φ hD m)
  have hCu : C *ᵥ u = J *ᵥ δ - ρ := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hC_det, Matrix.one_mulVec]
  have hCu_exp : C *ᵥ u = u + J *ᵥ (P⁻¹ *ᵥ (Jᵀ *ᵥ u)) := by
    change gognCapacitance φ D m *ᵥ u = u + J *ᵥ (P⁻¹ *ᵥ (Jᵀ *ᵥ u))
    rw [gognCapacitance_def, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  have hJw : J *ᵥ (gognWoodburyStep φ D mRef m).ofLp = -(u + ρ) := by
    rw [gognWoodburyStep_ofLp, Matrix.mulVec_sub]
    change J *ᵥ (P⁻¹ *ᵥ (Jᵀ *ᵥ u)) - J *ᵥ δ = -(u + ρ)
    ext i; have hi := congr_fun (hCu_exp.symm.trans hCu) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
  have hPw : P *ᵥ (gognWoodburyStep φ D mRef m).ofLp = Jᵀ *ᵥ u - P *ᵥ δ := by
    rw [gognWoodburyStep_ofLp, Matrix.mulVec_sub]
    change P *ᵥ (P⁻¹ *ᵥ (Jᵀ *ᵥ u)) - P *ᵥ δ = Jᵀ *ᵥ u - P *ᵥ δ
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
  have hgrad : (∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m).ofLp =
      Jᵀ *ᵥ ρ + P *ᵥ δ := by
    rw [gradient_empiricalObjective hφ (differentiableAt_tikhonovRegularizer D mRef m),
      gradient_tikhonovRegularizer, WithLp.ofLp_add, WithLp.ofLp_sum,
      ← gognJacobian_transpose_mulVec_misfitSqrtVec hzero]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hJw, Matrix.mulVec_neg, Matrix.mulVec_add, hPw,
    hgrad]; abel
/-- Exact equality between the $N \times N$ Woodbury update `gognWoodburyStep` and the full
$p \times p$ GOGN search direction `gognStep`. -/
theorem gognWoodburyStep_eq_gognStep {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D) (mRef : EuclideanSpace ℝ (Fin p))
    {m : EuclideanSpace ℝ (Fin p)} (hφ : ∀ i, DifferentiableAt ℝ (φ i) m)
    (hzero : ∀ i, φ i m ≤ 0 → ∇ (φ i) m = 0) :
    gognWoodburyStep φ D mRef m = gognStep φ (tikhonovRegularizer D mRef) m := by
  let R := tikhonovRegularizer D mRef; let H := gognHessian φ R m
  have hRpos := (tikhonovRegularizer_hessian_posDef hD mRef m).2
  have hH_det := (Matrix.isUnit_iff_isUnit_det H).mp (gognHessian_isUnit φ hRpos)
  have hH_eq : H = (gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D := by
    dsimp only [H, R]; rw [gognHessian_def, hessianMatrix_tikhonovRegularizer]
  have h1 : H *ᵥ (gognWoodburyStep φ D mRef m).ofLp = -(∇ (empiricalObjective φ R) m).ofLp := by
    rw [hH_eq]; exact gognHessian_tikhonov_mulVec_gognWoodburyStep hD mRef hφ hzero
  exact WithLp.ofLp_injective 2 <|
    eq_of_isUnit_det_mulVec_eq hH_det (h1.trans (gognHessian_mulVec_gognStep φ hRpos).symm)
/-- Unconditional least-squares specialization: `gognWoodburyStep` equals `lsGognStep` whenever
`IsUnit D` and each `G i` is differentiable at `m`. -/
theorem lsGognWoodburyStep_eq_lsGognStep
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {D : Matrix (Fin p) (Fin p) ℝ} (hD : IsUnit D)
    (mRef : EuclideanSpace ℝ (Fin p)) {m : EuclideanSpace ℝ (Fin p)}
    (hG : ∀ i, DifferentiableAt ℝ (G i) m) :
    gognWoodburyStep (experimentMisfit G d) D mRef m =
      lsGognStep G d (tikhonovRegularizer D mRef) m := by
  rw [lsGognStep_def]
  exact gognWoodburyStep_eq_gognStep hD mRef (fun i ↦ differentiableAt_experimentMisfit d (hG i))
    fun i hle ↦ gradient_experimentMisfit_eq_zero_of_nonpos d (hG i) hle
/-- At any non-stationary point `∇ F m ≠ 0`, `gognWoodburyStep` does NOT satisfy the un-negated
equation `(Jᵀ * J + Dᵀ * D) *ᵥ p = +∇ F m`. -/
theorem gognHessian_tikhonov_mulVec_ne_pos_grad
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : IsUnit D) (mRef : EuclideanSpace ℝ (Fin p)) {m : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) (hzero : ∀ i, φ i m ≤ 0 → ∇ (φ i) m = 0)
    (hgrad : ∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m ≠ 0) :
    ((gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D) *ᵥ
        (gognWoodburyStep φ D mRef m).ofLp ≠
      (∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m).ofLp := by
  rw [gognHessian_tikhonov_mulVec_gognWoodburyStep hD mRef hφ hzero]
  intro heq; apply hgrad; apply WithLp.ofLp_injective 2; ext j
  have hj := congr_fun heq j; simp only [Pi.neg_apply] at hj
  change (∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m).ofLp j = 0; linarith
/-- Solving the un-negated linear system `(Jᵀ * J + Dᵀ * D) *ᵥ q = +∇ F m` at `∇ F m ≠ 0` yields a
strict ascent direction (`0 < ⟪∇ F m, q⟫_ℝ`). -/
theorem inner_grad_pos_of_gognHessian_tikhonov_mulVec_eq_pos_grad
    (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ) {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : IsUnit D) (mRef m : EuclideanSpace ℝ (Fin p)) {q : Fin p → ℝ}
    (hq : ((gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D) *ᵥ q =
      (∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m).ofLp)
    (hgrad : ∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m ≠ 0) :
    0 < ⟪∇ (empiricalObjective φ (tikhonovRegularizer D mRef)) m, WithLp.toLp 2 q⟫_ℝ := by
  let H := (gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D
  have hH_pd : H.PosDef := by
    dsimp only [H]; rw [add_comm]
    exact (tikhonovRegularizer_gram_posDef hD).add_posSemidef (gognJacobian_gram_posSemidef φ m)
  have hq_ne : q ≠ 0 := fun hq0 ↦ hgrad <| (WithLp.ofLp_injective 2) <| by
    rw [← hq, hq0, Matrix.mulVec_zero]; rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hq]
  simpa only [star_trivial, H] using hH_pd.dotProduct_mulVec_pos hq_ne
/-- Concrete `p = 2, n = 2, N = 1` Helmholtz-smoothed least-squares witness (`D = 1 • (1 • I - Δ)`,
`G 0 = id`, `d 0 = 0`, `mRef = 0`, `m = e₀`) satisfying all standing assumptions and demonstrating
`(Jᵀ * J + Dᵀ * D) *ᵥ p = -∇ F m ≠ +∇ F m`. -/
theorem woodbury_rhs_sign_counterexample :
    let D : Matrix (Fin 2) (Fin 2) ℝ := helmholtzSmoothingOp 1 1 (discreteNeumannLaplacian 2)
    let G : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ id
    let d : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let mRef : EuclideanSpace ℝ (Fin 2) := 0
    let m : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let R := tikhonovRegularizer D mRef; let F := leastSquaresObjective G d R
    let φ := experimentMisfit G d
    IsUnit D ∧ IsCompact (Optimization.sublevelSet F m) ∧
      (∃ μ M : ℝ, 0 < μ ∧ μ ≤ M ∧ ∀ x, InSpectralInterval μ M (Optimization.hessianMatrix R x)) ∧
      gognWoodburyStep φ D mRef m = lsGognStep G d R m ∧ ∇ F m ≠ 0 ∧
      ((gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D) *ᵥ (gognWoodburyStep φ D mRef m).ofLp =
        -(∇ F m).ofLp ∧
      ((gognJacobian φ m)ᵀ * gognJacobian φ m + Dᵀ * D) *ᵥ (gognWoodburyStep φ D mRef m).ofLp ≠
        (∇ F m).ofLp := by
  intro D G d mRef m R F φ
  have hD := helmholtzSmoothingOp_discreteNeumannLaplacian_isUnit 2 one_ne_zero zero_lt_one
  have hG_diff : ∀ i : Fin 1, DifferentiableAt ℝ (G i) m := fun _ ↦ differentiableAt_id
  have hF_eq : F = empiricalObjective φ R := funext (leastSquaresObjective_def G d R)
  have hm_ne : m.ofLp ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [m] at this
  have hgrad_ne : ∇ F m ≠ 0 := by
    intro h0; have hinner0 : ⟪∇ F m, m⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    have hjac_id : forwardJacobian (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) m =
        1 := by
      ext r c; rw [forwardJacobian_apply, fderiv_id, ContinuousLinearMap.id_apply, Matrix.one_apply]
      simp
    have hgradF : ∇ F m = m + WithLp.toLp 2 ((Dᵀ * D) *ᵥ m.ofLp) := by
      dsimp only [F]
      rw [gradient_leastSquaresObjective d hG_diff (differentiableAt_tikhonovRegularizer D mRef m),
        Fin.sum_univ_one, gradient_tikhonovRegularizer]
      congr 1
      · dsimp only [G]; rw [hjac_id, Matrix.transpose_one, Matrix.one_mulVec, residual_apply]
        simp [d]
      · simp [mRef]
    have hm_pos := real_inner_self_pos.mpr fun hm0 ↦ hm_ne (congr_arg WithLp.ofLp hm0)
    have hDm_pos : 0 < ⟪WithLp.toLp 2 ((Dᵀ * D) *ᵥ m.ofLp), m⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simpa only [star_trivial] using
        (tikhonovRegularizer_gram_posDef hD).dotProduct_mulVec_pos hm_ne
    rw [hgradF, inner_add_left] at hinner0; linarith
  have hφ_diff := fun i : Fin 1 ↦ differentiableAt_experimentMisfit d (hG_diff i)
  have hφ_zero := fun i : Fin 1 ↦ gradient_experimentMisfit_eq_zero_of_nonpos d (hG_diff i)
  refine ⟨hD, isCompact_sublevelSet_leastSquaresObjective_tikhonov d (fun _ ↦ continuous_id) hD
    mRef m, exists_tikhonovRegularizer_inSpectralInterval hD mRef,
    lsGognWoodburyStep_eq_lsGognStep d hD mRef hG_diff, hgrad_ne, ?_, ?_⟩
  · rw [hF_eq]; exact gognHessian_tikhonov_mulVec_gognWoodburyStep hD mRef hφ_diff hφ_zero
  · rw [hF_eq] at hgrad_ne ⊢
    exact gognHessian_tikhonov_mulVec_ne_pos_grad hD mRef hφ_diff hφ_zero hgrad_ne
end WoodburySubspaceUpdate

/-! ### 4. Rank-One / Single-Source Subspace Reduction to Scaled Gradient Descent -/

section RankOneReduction

/-- An isotropic regularizer $\frac{\mu}{2}\|x - m_{\mathrm{ref}}\|^2$ (`0 ≤ μ`) equals
`tikhonovRegularizer (Real.sqrt μ • 1) mRef`. -/
theorem isotropicRegularizer_eq_tikhonovRegularizer {p : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (mRef : EuclideanSpace ℝ (Fin p)) :
    (fun x : EuclideanSpace ℝ (Fin p) ↦ (μ / 2) * ‖x - mRef‖ ^ 2) =
      tikhonovRegularizer (Real.sqrt μ • (1 : Matrix (Fin p) (Fin p) ℝ)) mRef := by
  ext x; rw [tikhonovRegularizer_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  change (μ / 2) * ‖x - mRef‖ ^ 2 = (1 / 2 : ℝ) * ‖Real.sqrt μ • (x - mRef)‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ]; ring

/-- Rank-one GOGN reduction for arbitrary source count `N`: when all GOGN Jacobian rows are
collinear (`gognRow φ i m = c i • u`) and `R` is locally isotropic (`∇ R m = 0`,
`∇² R m = μ I` with `0 < μ`), `gognStep φ R m` reduces to
`(μ + (∑ i, (c i) ^ 2) * ‖u‖ ^ 2)⁻¹ • gdDirection (empiricalObjective φ R) m`. -/
theorem gognStep_rank_one_isotropic {p N : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) {m : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) m) (hzero : ∀ i, φ i m ≤ 0 → ∇ (φ i) m = 0)
    (hR_diff : DifferentiableAt ℝ R m) (hR_grad : ∇ R m = 0)
    (hR_hess : Optimization.hessianMatrix R m = μ • (1 : Matrix (Fin p) (Fin p) ℝ))
    {u : EuclideanSpace ℝ (Fin p)} {c : Fin N → ℝ}
    (hrow : ∀ i, gognRow φ i m = c i • u) :
    gognStep φ R m =
      (μ + (∑ i, (c i) ^ 2) * ‖u‖ ^ 2)⁻¹ • gdDirection (empiricalObjective φ R) m := by
  have hRpos : (Optimization.hessianMatrix R m).PosDef :=
    hR_hess ▸ (Matrix.PosDef.one (n := Fin p) (R := ℝ)).smul hμ
  have hgradF : ∇ (empiricalObjective φ R) m = ∑ i, ∇ (φ i) m := by
    rw [gradient_empiricalObjective hφ hR_diff, hR_grad, add_zero]
  have hgrad_i : ∀ i, ∇ (φ i) m = (misfitSqrt φ i m * c i) • u := fun i ↦ by
    by_cases hle : φ i m ≤ 0
    · rw [hzero i hle]
      have hrow0 : c i • u = 0 := (hrow i).symm.trans (gognRow_of_nonpos hle)
      rw [mul_comm, mul_smul, smul_comm, hrow0, smul_zero]
    · have hpos : 0 < φ i m := not_le.mp hle
      rw [gradient_misfit_eq_misfitSqrt_smul (hφ i) hpos,
        gradient_misfitSqrt_eq_gognRow (hφ i) hpos, hrow i, smul_smul]
  let α : ℝ := ∑ i, misfitSqrt φ i m * c i
  let g : Fin p → ℝ := (∇ (empiricalObjective φ R) m).ofLp
  have hg_eq : g = α • u.ofLp := by
    dsimp only [g, α]
    rw [hgradF, Finset.sum_congr rfl fun i _ ↦ hgrad_i i, ← Finset.sum_smul, WithLp.ofLp_smul]
  have hgram : (gognJacobian φ m)ᵀ * gognJacobian φ m =
      (∑ i, (c i) ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp := by
    rw [gognJacobian_transpose_mul_self, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j k
    simp only [hrow i, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.vecMulVec_apply]
    ring
  have hH_eq : gognHessian φ R m =
      (∑ i, (c i) ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp +
        μ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [gognHessian_def, hgram, hR_hess]
  have hu_norm : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hvmv : Matrix.vecMulVec u.ofLp u.ofLp *ᵥ g = ‖u‖ ^ 2 • g := by
    rw [hg_eq, Matrix.mulVec_smul, vecMulVec_mulVec, hu_norm, smul_comm]
  have hHg : gognHessian φ R m *ᵥ g = (μ + (∑ i, (c i) ^ 2) * ‖u‖ ^ 2) • g := by
    rw [hH_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hvmv, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, ← add_smul, add_comm]
  let s : ℝ := (μ + (∑ i, (c i) ^ 2) * ‖u‖ ^ 2)⁻¹
  have hsum_nn : 0 ≤ ∑ i : Fin N, (c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_denom : μ + (∑ i, (c i) ^ 2) * ‖u‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hH_rhs : gognHessian φ R m *ᵥ (s • (-g)) = -g := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_neg, hHg, smul_neg, smul_smul,
      inv_mul_cancel₀ hs_denom, one_smul]
  have hH_det := (Matrix.isUnit_iff_isUnit_det _).mp (gognHessian_isUnit φ hRpos)
  apply WithLp.ofLp_injective 2
  rw [gdDirection_def, WithLp.ofLp_smul, WithLp.ofLp_neg]
  exact eq_of_isUnit_det_mulVec_eq hH_det ((gognHessian_mulVec_gognStep φ hRpos).trans hH_rhs.symm)

/-- Unconditional least-squares specialization of `gognStep_rank_one_isotropic` for arbitrary
source count `N`, requiring only differentiability `hG : ∀ i, DifferentiableAt ℝ (G i) m`. -/
theorem lsGognStep_rank_one_isotropic {p n N : ℕ}
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) {m : EuclideanSpace ℝ (Fin p)}
    (hG : ∀ i, DifferentiableAt ℝ (G i) m)
    (hR_diff : DifferentiableAt ℝ R m) (hR_grad : ∇ R m = 0)
    (hR_hess : Optimization.hessianMatrix R m = μ • (1 : Matrix (Fin p) (Fin p) ℝ))
    {u : EuclideanSpace ℝ (Fin p)} {c : Fin N → ℝ}
    (hrow : ∀ i, gognRow (experimentMisfit G d) i m = c i • u) :
    lsGognStep G d R m =
      (μ + (∑ i, (c i) ^ 2) * ‖u‖ ^ 2)⁻¹ • gdDirection (leastSquaresObjective G d R) m := by
  have heq : leastSquaresObjective G d R = empiricalObjective (experimentMisfit G d) R :=
    funext (leastSquaresObjective_def G d R)
  rw [lsGognStep_def, heq]
  exact gognStep_rank_one_isotropic hμ (fun i ↦ differentiableAt_experimentMisfit d (hG i))
    (fun i hle ↦ gradient_experimentMisfit_eq_zero_of_nonpos d (hG i) hle)
    hR_diff hR_grad hR_hess hrow

/-- Single-source ($N = 1$) GOGN step with isotropic regularization
$R(x) = \frac{\mu}{2}\|x - m\|^2$ ($\mu > 0$) reduces to $(\mu + \|g_0(m)\|^2)^{-1}
p^{\mathrm{GD}}(m)$. -/
theorem gognStep_single_source_isotropic {p : ℕ}
    {φ : Fin 1 → EuclideanSpace ℝ (Fin p) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) {m : EuclideanSpace ℝ (Fin p)} (hφ : DifferentiableAt ℝ (φ 0) m)
    (hzero : φ 0 m ≤ 0 → ∇ (φ 0) m = 0) :
    gognStep φ (fun x ↦ (μ / 2) * ‖x - m‖ ^ 2) m =
      (μ + ‖gognRow φ 0 m‖ ^ 2)⁻¹ •
        gdDirection (empiricalObjective φ (fun x ↦ (μ / 2) * ‖x - m‖ ^ 2)) m := by
  let R : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ (μ / 2) * ‖x - m‖ ^ 2
  let D : Matrix (Fin p) (Fin p) ℝ := Real.sqrt μ • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hR_eq : R = tikhonovRegularizer D m := isotropicRegularizer_eq_tikhonovRegularizer hμ.le m
  have hDtD : Dᵀ * D = μ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    dsimp only [D]; rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq, Real.sq_sqrt hμ.le]
  have hHessR : Optimization.hessianMatrix R m = μ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hR_eq, hessianMatrix_tikhonovRegularizer, hDtD]
  have hgradR : ∇ R m = 0 := by rw [hR_eq, gradient_tikhonovRegularizer]; simp
  have hdiffR : DifferentiableAt ℝ R m := hR_eq ▸ differentiableAt_tikhonovRegularizer D m m
  have h := gognStep_rank_one_isotropic hμ (fun i : Fin 1 ↦ Subsingleton.elim i 0 ▸ hφ)
    (fun i : Fin 1 ↦ Subsingleton.elim i 0 ▸ hzero) hdiffR hgradR hHessR
    (u := gognRow φ 0 m) (c := fun _ : Fin 1 ↦ 1)
    (fun i ↦ by rw [Subsingleton.elim i 0, one_smul])
  dsimp only [R] at h
  simpa only [Fin.sum_univ_one, one_pow, one_mul] using h

/-- Unconditional single-source ($N = 1$) least-squares specialization of
`gognStep_single_source_isotropic`. -/
theorem lsGognStep_single_source_isotropic {p n : ℕ}
    {G : Fin 1 → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin 1 → EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    {m : EuclideanSpace ℝ (Fin p)} (hG : DifferentiableAt ℝ (G 0) m) :
    lsGognStep G d (fun x ↦ (μ / 2) * ‖x - m‖ ^ 2) m =
      (μ + ‖gognRow (experimentMisfit G d) 0 m‖ ^ 2)⁻¹ •
        gdDirection (leastSquaresObjective G d (fun x ↦ (μ / 2) * ‖x - m‖ ^ 2)) m := by
  have heq : leastSquaresObjective G d (fun x ↦ (μ / 2) * ‖x - m‖ ^ 2) =
      empiricalObjective (experimentMisfit G d) (fun x ↦ (μ / 2) * ‖x - m‖ ^ 2) :=
    funext (leastSquaresObjective_def G d _)
  rw [lsGognStep_def, heq]
  exact gognStep_single_source_isotropic hμ (differentiableAt_experimentMisfit d hG)
    (gradient_experimentMisfit_eq_zero_of_nonpos d hG)
end RankOneReduction

/-! ### 5. Gaussian Receiver-Weighted FWI Data Misfit -/

section ReceiverWeightedMisfit

/-- Gaussian spatial kernel $k(r) = \frac{1}{\sqrt{2\pi}\,\sigma_k}
\exp\!\left(-\frac{r^2}{2\sigma_k^2}\right)$. -/
noncomputable def gaussianKernel (σ_k r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ_k)⁻¹ * Real.exp (-(r ^ 2) / (2 * σ_k ^ 2))
theorem gaussianKernel_def (σ_k r : ℝ) : gaussianKernel σ_k r =
    (Real.sqrt (2 * Real.pi) * σ_k)⁻¹ * Real.exp (-(r ^ 2) / (2 * σ_k ^ 2)) := rfl
@[simp, grind =] theorem gaussianKernel_apply (σ_k r : ℝ) : gaussianKernel σ_k r =
    (Real.sqrt (2 * Real.pi) * σ_k)⁻¹ * Real.exp (-(r ^ 2) / (2 * σ_k ^ 2)) := rfl
/-- Strict positivity of `gaussianKernel σ_k r` when `0 < σ_k`. -/
theorem gaussianKernel_pos {σ_k : ℝ} (hσ : 0 < σ_k) (r : ℝ) : 0 < gaussianKernel σ_k r :=
  mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) hσ))
    (Real.exp_pos _)
/-- Even symmetry `gaussianKernel σ_k (-r) = gaussianKernel σ_k r`. -/
theorem gaussianKernel_neg (σ_k r : ℝ) : gaussianKernel σ_k (-r) = gaussianKernel σ_k r := by
  rw [gaussianKernel_def, gaussianKernel_def, neg_sq]
/-- Peak value `gaussianKernel σ_k 0 = (Real.sqrt (2 * Real.pi) * σ_k)⁻¹` at zero distance. -/
theorem gaussianKernel_zero (σ_k : ℝ) :
    gaussianKernel σ_k 0 = (Real.sqrt (2 * Real.pi) * σ_k)⁻¹ := by simp

/-- Receiver-density factor $\sqrt{n_r^{-1} \sum_{\ell=1}^{n_r} k(\|x_j^r - x_\ell^r\|)}$ at `j`. -/
noncomputable def receiverDensityFactor {n_r d : ℕ} (σ_k : ℝ)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d)) (j : Fin n_r) : ℝ :=
  Real.sqrt ((n_r : ℝ)⁻¹ * ∑ ℓ : Fin n_r, gaussianKernel σ_k ‖x_r j - x_r ℓ‖)
theorem receiverDensityFactor_def {n_r d : ℕ} (σ_k : ℝ)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d)) (j : Fin n_r) : receiverDensityFactor σ_k x_r j =
      Real.sqrt ((n_r : ℝ)⁻¹ * ∑ ℓ : Fin n_r, gaussianKernel σ_k ‖x_r j - x_r ℓ‖) := rfl
@[simp, grind =] theorem receiverDensityFactor_apply {n_r d : ℕ} (σ_k : ℝ)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d)) (j : Fin n_r) : receiverDensityFactor σ_k x_r j =
      Real.sqrt ((n_r : ℝ)⁻¹ * ∑ ℓ : Fin n_r, gaussianKernel σ_k ‖x_r j - x_r ℓ‖) := rfl
/-- Strict positivity of `receiverDensityFactor σ_k x_r j` whenever `0 < σ_k`. -/
theorem receiverDensityFactor_pos {n_r d : ℕ} {σ_k : ℝ} (hσ : 0 < σ_k)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d)) (j : Fin n_r) :
    0 < receiverDensityFactor σ_k x_r j := by
  rw [receiverDensityFactor_def]
  have hn_pos : (0 : ℝ) < n_r := Nat.cast_pos.mpr j.pos
  have hsum_pos : 0 < ∑ ℓ : Fin n_r, gaussianKernel σ_k ‖x_r j - x_r ℓ‖ :=
    lt_of_lt_of_le (gaussianKernel_pos hσ ‖x_r j - x_r j‖)
      (Finset.single_le_sum (f := fun ℓ ↦ gaussianKernel σ_k ‖x_r j - x_r ℓ‖)
        (fun ℓ _ ↦ (gaussianKernel_pos hσ ‖x_r j - x_r ℓ‖).le) (Finset.mem_univ j))
  exact Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hn_pos) hsum_pos)

/-- Source-receiver weight $w_{ij} = (\|s_{ij}^{\mathrm{obs}}\| \cdot
\mathrm{receiverDensityFactor}(\sigma_k, x^r, j))^{-1}$. -/
noncomputable def receiverWeight {N n_r n_t d : ℕ} (σ_k : ℝ)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d))
    (sObs : Fin N → Fin n_r → EuclideanSpace ℝ (Fin n_t)) (i : Fin N) (j : Fin n_r) : ℝ :=
  (‖sObs i j‖ * receiverDensityFactor σ_k x_r j)⁻¹
theorem receiverWeight_def {N n_r n_t d : ℕ} (σ_k : ℝ) (x_r : Fin n_r → EuclideanSpace ℝ (Fin d))
    (sObs : Fin N → Fin n_r → EuclideanSpace ℝ (Fin n_t)) (i : Fin N) (j : Fin n_r) :
    receiverWeight σ_k x_r sObs i j = (‖sObs i j‖ * receiverDensityFactor σ_k x_r j)⁻¹ := rfl
@[simp, grind =] theorem receiverWeight_apply {N n_r n_t d : ℕ} (σ_k : ℝ)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d))
    (sObs : Fin N → Fin n_r → EuclideanSpace ℝ (Fin n_t)) (i : Fin N) (j : Fin n_r) :
    receiverWeight σ_k x_r sObs i j = (‖sObs i j‖ * receiverDensityFactor σ_k x_r j)⁻¹ := rfl
/-- Strict positivity of `receiverWeight σ_k x_r sObs i j` when `0 < σ_k` and `sObs i j ≠ 0`. -/
theorem receiverWeight_pos {N n_r n_t d : ℕ} {σ_k : ℝ} (hσ : 0 < σ_k)
    (x_r : Fin n_r → EuclideanSpace ℝ (Fin d))
    {sObs : Fin N → Fin n_r → EuclideanSpace ℝ (Fin n_t)} {i : Fin N} {j : Fin n_r}
    (hs : sObs i j ≠ 0) : 0 < receiverWeight σ_k x_r sObs i j := by
  rw [receiverWeight_def]
  exact inv_pos.mpr (mul_pos (norm_pos_iff.mpr hs) (receiverDensityFactor_pos hσ x_r j))

section SeismogramMisfits
variable {p N n_r n_t : ℕ}

section SeismogramDefs
variable (w : Fin N → Fin n_r → ℝ)
  (sSim : Fin N → Fin n_r → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n_t))
  (sObs : Fin N → Fin n_r → EuclideanSpace ℝ (Fin n_t))

/-- Unweighted seismogram misfit $\frac{1}{2} \sum_{i,j} \|s_{ij}(m) - s_{ij}^{\mathrm{obs}}\|^2$.
-/
noncomputable def unweightedSeismogramMisfit (m : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin n_r, ‖sSim i j m - sObs i j‖ ^ 2
theorem unweightedSeismogramMisfit_def (m : EuclideanSpace ℝ (Fin p)) :
    unweightedSeismogramMisfit sSim sObs m =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin n_r, ‖sSim i j m - sObs i j‖ ^ 2 := rfl
@[simp, grind =] theorem unweightedSeismogramMisfit_apply (m : EuclideanSpace ℝ (Fin p)) :
    unweightedSeismogramMisfit sSim sObs m =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin n_r, ‖sSim i j m - sObs i j‖ ^ 2 := rfl
/-- Nonnegativity of `unweightedSeismogramMisfit`. -/
theorem unweightedSeismogramMisfit_nonneg (m : EuclideanSpace ℝ (Fin p)) :
    0 ≤ unweightedSeismogramMisfit sSim sObs m :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Receiver-weighted seismogram misfit
$\frac{1}{2} \sum_{i,j} w_{ij}^2 \|s_{ij}(m) - s_{ij}^{\mathrm{obs}}\|^2$. -/
noncomputable def weightedSeismogramMisfit (m : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin n_r, (w i j) ^ 2 * ‖sSim i j m - sObs i j‖ ^ 2
theorem weightedSeismogramMisfit_def (m : EuclideanSpace ℝ (Fin p)) :
    weightedSeismogramMisfit w sSim sObs m =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin n_r, (w i j) ^ 2 * ‖sSim i j m - sObs i j‖ ^ 2 := rfl
@[simp, grind =] theorem weightedSeismogramMisfit_apply (m : EuclideanSpace ℝ (Fin p)) :
    weightedSeismogramMisfit w sSim sObs m =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin n_r, (w i j) ^ 2 * ‖sSim i j m - sObs i j‖ ^ 2 := rfl
/-- Nonnegativity of `weightedSeismogramMisfit`. -/
theorem weightedSeismogramMisfit_nonneg (m : EuclideanSpace ℝ (Fin p)) :
    0 ≤ weightedSeismogramMisfit w sSim sObs m :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Unit weights `w = 1` recover `unweightedSeismogramMisfit`. -/
theorem weightedSeismogramMisfit_ones (m : EuclideanSpace ℝ (Fin p)) :
    weightedSeismogramMisfit (fun _ _ ↦ 1) sSim sObs m =
      unweightedSeismogramMisfit sSim sObs m := by simp
/-- Stacked receiver-weighted synthetic forward operator indexed via `finProdFinEquiv`. -/
noncomputable def weightedForwardOp (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin (n_r * n_t)) :=
  WithLp.toLp 2 fun k ↦ w i (finProdFinEquiv.symm k).1 *
    (sSim i (finProdFinEquiv.symm k).1 m).ofLp (finProdFinEquiv.symm k).2
theorem weightedForwardOp_def (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    weightedForwardOp w sSim i m = WithLp.toLp 2 fun k ↦ w i (finProdFinEquiv.symm k).1 *
      (sSim i (finProdFinEquiv.symm k).1 m).ofLp (finProdFinEquiv.symm k).2 := rfl
@[simp, grind =] theorem weightedForwardOp_ofLp_apply (i : Fin N) (m : EuclideanSpace ℝ (Fin p))
    (k : Fin (n_r * n_t)) : (weightedForwardOp w sSim i m).ofLp k =
      w i (finProdFinEquiv.symm k).1 *
        (sSim i (finProdFinEquiv.symm k).1 m).ofLp (finProdFinEquiv.symm k).2 := rfl
/-- Stacked receiver-weighted observed data vector indexed via `finProdFinEquiv`. -/
noncomputable def weightedObsData (i : Fin N) : EuclideanSpace ℝ (Fin (n_r * n_t)) :=
  WithLp.toLp 2 fun k ↦ w i (finProdFinEquiv.symm k).1 *
    (sObs i (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2
theorem weightedObsData_def (i : Fin N) : weightedObsData w sObs i =
    WithLp.toLp 2 fun k ↦ w i (finProdFinEquiv.symm k).1 *
      (sObs i (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2 := rfl
@[simp, grind =] theorem weightedObsData_ofLp_apply (i : Fin N) (k : Fin (n_r * n_t)) :
    (weightedObsData w sObs i).ofLp k = w i (finProdFinEquiv.symm k).1 *
      (sObs i (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2 := rfl
/-- Per-source misfit equivalence between `experimentMisfit` of stacked weighted operators and the
receiver sum. -/
theorem experimentMisfit_weightedForwardOp (i : Fin N) (m : EuclideanSpace ℝ (Fin p)) :
    experimentMisfit (weightedForwardOp w sSim) (weightedObsData w sObs) i m =
      (1 / 2 : ℝ) * ∑ j : Fin n_r, (w i j) ^ 2 * ‖sSim i j m - sObs i j‖ ^ 2 := by
  rw [experimentMisfit_apply, EuclideanSpace.norm_sq_eq]; congr 1
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, finProdFinEquiv.symm_apply_apply, WithLp.ofLp_sub,
    Pi.sub_apply, weightedForwardOp_ofLp_apply, weightedObsData_ofLp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]; rfl
/-- Exact reduction of `weightedSeismogramMisfit` to `dataMisfit` on stacked vectors in
`EuclideanSpace ℝ (Fin (n_r * n_t))`. -/
theorem weightedSeismogramMisfit_eq_dataMisfit (m : EuclideanSpace ℝ (Fin p)) :
    weightedSeismogramMisfit w sSim sObs m =
      dataMisfit (weightedForwardOp w sSim) (weightedObsData w sObs) m := by
  rw [dataMisfit_def, empiricalMisfit_def, weightedSeismogramMisfit_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (experimentMisfit_weightedForwardOp w sSim sObs i m).symm
end SeismogramDefs

/-- Continuity of `weightedForwardOp w sSim i` when all `sSim i j` are continuous. -/
theorem continuous_weightedForwardOp (w : Fin N → Fin n_r → ℝ)
    {sSim : Fin N → Fin n_r → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n_t)}
    {i : Fin N} (hs : ∀ j, Continuous (sSim i j)) : Continuous (weightedForwardOp w sSim i) := by
  have hfn : weightedForwardOp w sSim i = fun m ↦ WithLp.toLp 2 fun k ↦
      w i (finProdFinEquiv.symm k).1 *
        (sSim i (finProdFinEquiv.symm k).1 m).ofLp (finProdFinEquiv.symm k).2 :=
    funext (weightedForwardOp_def w sSim i)
  rw [hfn]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ continuous_const.mul ?_)
  exact (continuous_apply (finProdFinEquiv.symm k).2).comp
    ((PiLp.continuous_ofLp 2 _).comp (hs (finProdFinEquiv.symm k).1))
/-- Differentiability of `weightedForwardOp w sSim i` at `m` when all `sSim i j` are differentiable
at `m`. -/
theorem differentiableAt_weightedForwardOp (w : Fin N → Fin n_r → ℝ)
    {sSim : Fin N → Fin n_r → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n_t)}
    {i : Fin N} {m : EuclideanSpace ℝ (Fin p)} (hs : ∀ j, DifferentiableAt ℝ (sSim i j) m) :
    DifferentiableAt ℝ (weightedForwardOp w sSim i) m := by
  let L_toLp := (WithLp.linearEquiv 2 ℝ (Fin (n_r * n_t) → ℝ)).symm.toContinuousLinearMap
  let L_ofLp := (WithLp.linearEquiv 2 ℝ (Fin n_t → ℝ)).toContinuousLinearMap
  have hfn : weightedForwardOp w sSim i = fun x ↦ L_toLp (fun k ↦ w i (finProdFinEquiv.symm k).1 *
      ((ContinuousLinearMap.proj (R := ℝ) (finProdFinEquiv.symm k).2)
        (L_ofLp (sSim i (finProdFinEquiv.symm k).1 x)))) :=
    funext (weightedForwardOp_def w sSim i)
  rw [hfn]; refine L_toLp.differentiableAt.comp m (differentiableAt_pi.mpr fun k ↦ ?_)
  exact (((ContinuousLinearMap.proj (R := ℝ) (finProdFinEquiv.symm k).2).differentiableAt.comp m
    (L_ofLp.differentiableAt.comp m (hs (finProdFinEquiv.symm k).1))).const_mul _)
end SeismogramMisfits
end ReceiverWeightedMisfit
end Papers.arxiv_2603_06899
