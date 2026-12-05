module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.PWCProtocol
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Linear-Gaussian Convolution and Closed-Form Gaussian-Mixture Score

Formalizes multivariate linear-Gaussian convolution, the closed-form Stochastic Optimal Transport
(SOT) score (`prop:gm-score`, `SI:eq:score-gm`--`SI:eq:Kt-mut`), and the probe-mean shift
discrepancy counterexample and resolved formulation.

## Main declarations

* `Papers.arxiv_2605_00007.integral_multivariateGaussian_linear_conv` and
  `Papers.arxiv_2605_00007.integral_multivariateGaussianPDFReal_mul_exp_sq`: completing-the-square
  linear-Gaussian convolution identities via Woodbury matrix inversion.
* `Papers.arxiv_2605_00007.gmProbePrecision`, `Papers.arxiv_2605_00007.gmProbeMeanTrue`,
  `Papers.arxiv_2605_00007.gmUpsilon`, `Papers.arxiv_2605_00007.gmCompPostCovariance`,
  `Papers.arxiv_2605_00007.gmCompPostMean`, `Papers.arxiv_2605_00007.gmPostWeight`,
  `Papers.arxiv_2605_00007.gmPostTargetMean`, and `Papers.arxiv_2605_00007.gmScoreFormula`:
  probe distribution and closed-form Gaussian-mixture score formula.
* `Papers.arxiv_2605_00007.sotPsi_gaussianMixture_eq`,
  `Papers.arxiv_2605_00007.sotScore_gaussianMixture_eq`, and
  `Papers.arxiv_2605_00007.erratum3_gmScore_counterexample`: proof of `prop:gm-score` with the
  missing $\nu_t \neq \nu_1$ shift term restored and explicit probe-mean discrepancy witness.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 728-743 and 1463-1505 (`\label{eq:score}`,
  `\label{prop:gm-score}`, `\label{SI:eq:score-gm}`--`\label{SI:eq:Kt-mut}`) in
  `arXiv:2605.00007` (v1).

## Formalization notes

* In `SI:eq:Kt-mut` (lines 1499-1502), $\mu_t(x)$ omits $(a_1^{(+)} / K_t)(\nu_t - \nu_1)$ when
  $\nu_t \neq \nu_1$; see `Papers.arxiv_2605_00007.erratum3_gmScore_counterexample` and
  `Papers/arxiv-2605.00007/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_00007

open Convexity MeasureTheory InnerProductSpace TauCeti.Probability
open scoped RealInnerProductSpace NNReal Matrix

section GaussianConvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toEuclideanLin_mul_aux (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem toEuclideanLin_one_aux (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by simp [Matrix.toEuclideanLin]

private theorem inner_toEuclideanLin_left_aux (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪Aᵀ.toEuclideanLin x, y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private theorem smul_one_inv_aux {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := Matrix.inv_eq_right_inv (by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul])

private theorem inv_det_rpow_neg_half_aux {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (M⁻¹).det ^ (-(1 : ℝ) / 2) = M.det ^ ((1 : ℝ) / 2) := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hM.det_pos.le,
    ← Real.rpow_neg hM.det_pos.le]; ring_nf

private theorem rpow_card_cancel_aux (n : ℕ) :
    (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]

private theorem continuous_toEuclideanLin_aux (M : Matrix ι ι ℝ) :
    Continuous (fun v : EuclideanSpace ℝ ι ↦ M.toEuclideanLin v) := by
  rw [show (fun v : EuclideanSpace ℝ ι ↦ M.toEuclideanLin v) = Matrix.toEuclideanCLM (𝕜 := ℝ) M
    from funext fun v ↦ (Matrix.toEuclideanCLM_apply M v).symm]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous

private theorem continuous_gaussianPDFReal_affine_aux {X : Type*} [TopologicalSpace X]
    {m x : X → EuclideanSpace ℝ ι} (hm : Continuous m) (hx : Continuous x) (S : Matrix ι ι ℝ) :
    Continuous (fun q ↦ multivariateGaussianPDFReal (m q) S (x q)) := by
  simp_rw [multivariateGaussianPDFReal_def]; have hu := hx.sub hm
  exact continuous_const.mul (Real.continuous_exp.comp
    ((hu.inner ((continuous_toEuclideanLin_aux S⁻¹).comp hu)).neg.div_const 2))

private theorem integrable_gaussianPDFReal_aux (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : Integrable (multivariateGaussianPDFReal m S) volume := by
  have hd := multivariateGaussian_eq_withDensity hS m; simp_rw [multivariateGaussianPDF_def] at hd
  exact integrable_of_eq_withDensity hd (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))

private theorem integral_gaussianPDFReal_aux (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫ y, multivariateGaussianPDFReal m S y = 1 := by
  have h1 : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂(ProbabilityTheory.multivariateGaussian m S) = 1 :=
    by simp
  rw [multivariateGaussian_eq_withDensity hS m] at h1
  have h2 := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S)) (fun _ ↦ (1 : ℝ))
  simp only [multivariateGaussianPDF_def, smul_eq_mul, mul_one] at h1 h2; rw [← h2, h1]

private theorem hasFDerivAt_gaussianPDF_aux (m : EuclideanSpace ℝ ι) {Sig : Matrix ι ι ℝ}
    (hSig : Sig.PosDef) (x : EuclideanSpace ℝ ι) : HasFDerivAt (multivariateGaussianPDFReal m Sig)
      (toDual ℝ (EuclideanSpace ℝ ι) (-(multivariateGaussianPDFReal m Sig x •
        Sig⁻¹.toEuclideanLin (x - m)))) x := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Sig.det ^ (-(1 : ℝ) / 2)
  have hq : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z - m, Sig⁻¹.toEuclideanLin (z - m)⟫)
      (toDual ℝ (EuclideanSpace ℝ ι) (Sig⁻¹.toEuclideanLin (x - m))) x :=
    (((hasGradientAt_half_quadForm hSig.inv.isHermitian.isSymm (x - m)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const m)).congr_fderiv
        (ContinuousLinearMap.comp_id _)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun _ ↦ rfl)
  have hneg : HasFDerivAt (fun z ↦ -⟪z - m, Sig⁻¹.toEuclideanLin (z - m)⟫ / 2)
      (toDual ℝ (EuclideanSpace ℝ ι) (-Sig⁻¹.toEuclideanLin (x - m))) x :=
    (hq.fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_fderiv
      (by ext w; simp [toDual_apply_apply])
  refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt x hneg).const_mul c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by rw [multivariateGaussianPDFReal_def]; rfl)
    |>.congr_fderiv ?_
  rw [multivariateGaussianPDFReal_def]; ext w
  simp only [c, smul_apply, toDual_apply_apply, real_inner_smul_left, inner_neg_left, smul_eq_mul]
  ring

private theorem simplex_weighted_sum_pos_aux {κ : Type*} [Fintype κ] (π : StdSimplex ℝ≥0 κ)
    (f : κ → ℝ) (hf_nn : ∀ k, 0 ≤ f k) (hf_pos : ∀ k, π.weights k ≠ 0 → 0 < f k) :
    0 < ∑ k, (π.weights k : ℝ) * f k := by
  have hk : ∃ k, π.weights k ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (π.total_of_fintype ▸ Finset.sum_eq_zero fun k _ ↦ h k)
  rcases hk with ⟨k₀, hk₀⟩
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hf_nn k))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk₀)) (hf_pos k₀ hk₀)⟩

private theorem gaussian_linear_conv_pointwise_aux {Sig Γ : Matrix ι ι ℝ} (hSig : Sig.PosDef)
    (hΓ : Γ.PosDef) (A : Matrix ι ι ℝ) (m c x z : EuclideanSpace ℝ ι) :
    let W := Γ + A * Sig * Aᵀ; let R := Sig⁻¹ + Aᵀ * Γ⁻¹ * A
    let u₀ := R⁻¹.toEuclideanLin ((Aᵀ * Γ⁻¹).toEuclideanLin (x - (A.toEuclideanLin m + c)))
    multivariateGaussianPDFReal m Sig z *
        multivariateGaussianPDFReal (A.toEuclideanLin z + c) Γ x =
      multivariateGaussianPDFReal (A.toEuclideanLin m + c) W x *
        multivariateGaussianPDFReal (m + u₀) R⁻¹ z := by
  intro W R u₀
  have hW : W.PosDef := by simpa [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.add_mul_posSemidef_mul_conjTranspose hSig.posSemidef A
  have hR : R.PosDef := by simpa [R, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSig.inv.add_conjTranspose_mul_posSemidef_mul hΓ.inv.posSemidef A
  have hpref : ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Sig.det ^ (-(1 : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)) =
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2)) *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (R⁻¹).det ^ (-(1 : ℝ) / 2)) := by
    have hRc : R.det ^ (-(1 : ℝ) / 2) * R.det ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hR.det_pos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by norm_num,
        Real.rpow_zero]
    rw [inv_det_rpow_neg_half_aux hR, Matrix.det_add_mul_mul_eq_mul_det A Aᵀ hΓ.isUnit hSig.isUnit,
      Real.mul_rpow (mul_pos hΓ.det_pos hSig.det_pos).le hR.det_pos.le,
      Real.mul_rpow hΓ.det_pos.le hSig.det_pos.le]
    linear_combination (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
      Sig.det ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (-hRc)
  let u := z - m; let w := x - (A.toEuclideanLin m + c)
  have hRu₀ : R.toEuclideanLin u₀ = (Aᵀ * Γ⁻¹).toEuclideanLin w := by
    rw [← toEuclideanLin_mul_aux, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'),
      toEuclideanLin_one_aux]
  have hquad_exp : -⟪z - m, Sig⁻¹.toEuclideanLin (z - m)⟫ / 2 +
        -⟪x - (A.toEuclideanLin z + c), Γ⁻¹.toEuclideanLin (x - (A.toEuclideanLin z + c))⟫ / 2 =
      -⟪w, W⁻¹.toEuclideanLin w⟫ / 2 +
        -⟪z - (m + u₀), (R⁻¹)⁻¹.toEuclideanLin (z - (m + u₀))⟫ / 2 := by
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'),
      show x - (A.toEuclideanLin z + c) = w - A.toEuclideanLin u by
        dsimp [u, w]; rw [map_sub]; abel,
      show z - (m + u₀) = u - u₀ by dsimp [u]; abel]
    change -⟪u, Sig⁻¹.toEuclideanLin u⟫ / 2 +
        -⟪w - A.toEuclideanLin u, Γ⁻¹.toEuclideanLin (w - A.toEuclideanLin u)⟫ / 2 =
      -⟪w, W⁻¹.toEuclideanLin w⟫ / 2 + -⟪u - u₀, R.toEuclideanLin (u - u₀)⟫ / 2
    have hRu : ⟪u, R.toEuclideanLin u⟫ = ⟪u, Sig⁻¹.toEuclideanLin u⟫ +
        ⟪A.toEuclideanLin u, Γ⁻¹.toEuclideanLin (A.toEuclideanLin u)⟫ := by
      dsimp only [R]; rw [map_add, LinearMap.add_apply, inner_add_right]; congr 1
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (Matrix.inner_toEuclideanLin_toEuclideanLin A Γ⁻¹ u).symm
    have hcross1 : ⟪w, Γ⁻¹.toEuclideanLin (A.toEuclideanLin u)⟫ = ⟪u, R.toEuclideanLin u₀⟫ := by
      rw [inner_toEuclideanLin_symm hΓ.inv.isHermitian.isSymm, inner_toEuclideanLin_left_aux,
        ← toEuclideanLin_mul_aux, ← hRu₀, real_inner_comm]
    have hcross2 : ⟪A.toEuclideanLin u, Γ⁻¹.toEuclideanLin w⟫ = ⟪u, R.toEuclideanLin u₀⟫ := by
      rw [← hcross1, inner_toEuclideanLin_symm hΓ.inv.isHermitian.isSymm, real_inner_comm]
    have hW_quad : ⟪w, W⁻¹.toEuclideanLin w⟫ =
        ⟪w, Γ⁻¹.toEuclideanLin w⟫ - ⟪u₀, R.toEuclideanLin u₀⟫ := by
      have hW_sub : W⁻¹ = Γ⁻¹ - Γ⁻¹ * A * R⁻¹ * Aᵀ * Γ⁻¹ := by
        simpa [W, R, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.PosDef.woodbury_inv_eq_sub' hΓ hSig A
      rw [hW_sub, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]; congr 1
      have h1 : (Γ⁻¹ * A * R⁻¹ * Aᵀ * Γ⁻¹).toEuclideanLin w =
          Γ⁻¹.toEuclideanLin (A.toEuclideanLin u₀) := by
        change _ = Γ⁻¹.toEuclideanLin (A.toEuclideanLin (R⁻¹.toEuclideanLin
          ((Aᵀ * Γ⁻¹).toEuclideanLin w)))
        simp only [Matrix.mul_assoc, toEuclideanLin_mul_aux]
      rw [h1, inner_toEuclideanLin_symm hΓ.inv.isHermitian.isSymm, inner_toEuclideanLin_left_aux,
        ← toEuclideanLin_mul_aux, ← hRu₀, real_inner_comm]
    have hu_symm : ⟪u₀, R.toEuclideanLin u⟫ = ⟪u, R.toEuclideanLin u₀⟫ := by
      rw [inner_toEuclideanLin_symm hR.isHermitian.isSymm, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [hcross1, hcross2, hRu, hW_quad, hu_symm]; ring
  simp only [multivariateGaussianPDFReal_def]
  let a1 := -⟪z - m, Sig⁻¹.toEuclideanLin (z - m)⟫ / 2
  let a2 := -⟪x - (A.toEuclideanLin z + c), Γ⁻¹.toEuclideanLin (x - (A.toEuclideanLin z + c))⟫ / 2
  let b1 := -⟪w, W⁻¹.toEuclideanLin w⟫ / 2
  let b2 := -⟪z - (m + u₀), (R⁻¹)⁻¹.toEuclideanLin (z - (m + u₀))⟫ / 2
  have hexp : Real.exp a1 * Real.exp a2 = Real.exp b1 * Real.exp b2 := by
    rw [← Real.exp_add, hquad_exp, Real.exp_add]
  change _ * Real.exp a1 * (_ * Real.exp a2) = _ * Real.exp b1 * (_ * Real.exp b2)
  calc _ = (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Sig.det ^ (-(1 : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2))) *
          (Real.exp a1 * Real.exp a2) := by ring
    _ = _ := by rw [hpref, hexp]; ring

/-- Linear-Gaussian marginal convolution: integrating `N(z; m, Sig) * N(x; A z + c, Γ)` over `z`
yields `N(x; A m + c, Γ + A Sig Aᵀ)`. -/
theorem integral_multivariateGaussian_linear_conv {Sig Γ : Matrix ι ι ℝ}
    (hSig : Sig.PosDef) (hΓ : Γ.PosDef) (A : Matrix ι ι ℝ) (m c x : EuclideanSpace ℝ ι) :
    ∫ z, multivariateGaussianPDFReal m Sig z *
        multivariateGaussianPDFReal (A.toEuclideanLin z + c) Γ x =
      multivariateGaussianPDFReal (A.toEuclideanLin m + c) (Γ + A * Sig * Aᵀ) x := by
  let R := Sig⁻¹ + Aᵀ * Γ⁻¹ * A
  let u₀ := R⁻¹.toEuclideanLin ((Aᵀ * Γ⁻¹).toEuclideanLin (x - (A.toEuclideanLin m + c)))
  have hR : R.PosDef := by simpa [R, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSig.inv.add_conjTranspose_mul_posSemidef_mul hΓ.inv.posSemidef A
  rw [funext (gaussian_linear_conv_pointwise_aux hSig hΓ A m c x), integral_const_mul,
    integral_gaussianPDFReal_aux (m + u₀) hR.inv, mul_one]

private theorem exp_neg_half_mul_sq_eq_gaussianPDF_aux {K : ℝ} (hK : 0 < K)
    (y μ : EuclideanSpace ℝ ι) :
    Real.exp (-(K / 2) * ‖y - μ‖ ^ 2) =
      (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) * multivariateGaussianPDFReal
        ((1 : Matrix ι ι ℝ).toEuclideanLin y + 0) (K⁻¹ • (1 : Matrix ι ι ℝ)) μ := by
  have hdet_inv : (K⁻¹ • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) =
      K ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [← smul_one_inv_aux hK.ne', inv_det_rpow_neg_half_aux (Matrix.PosDef.one.smul hK),
      Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hK.le]; ring_nf
  have hK_cancel : K ^ (-((Fintype.card ι : ℝ) / 2)) * K ^ ((Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero]
  have hquad : -⟪μ - y, (K⁻¹ • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (μ - y)⟫ / 2 =
      -(K / 2) * ‖y - μ‖ ^ 2 := by
    rw [smul_one_inv_aux (inv_ne_zero hK.ne'), inv_inv, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_aux, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev]; ring
  have hKpow : (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * K ^ (-((Fintype.card ι : ℝ) / 2)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_pos.mpr hK).le, Real.inv_rpow hK.le,
      ← Real.rpow_neg hK.le]
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [toEuclideanLin_one_aux, add_zero, hdet_inv, hquad, hKpow]
  calc Real.exp (-(K / 2) * ‖y - μ‖ ^ 2)
      = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (K ^ (-((Fintype.card ι : ℝ) / 2)) * K ^ ((Fintype.card ι : ℝ) / 2)) *
          Real.exp (-(K / 2) * ‖y - μ‖ ^ 2) := by
        rw [rpow_card_cancel_aux (Fintype.card ι), hK_cancel, one_mul, one_mul]
    _ = _ := by ring

/-- Completing-the-square Gaussian convolution against an isotropic quadratic exponential factor. -/
theorem integral_multivariateGaussianPDFReal_mul_exp_sq {K : ℝ} (hK : 0 < K)
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) (m μ : EuclideanSpace ℝ ι) :
    ∫ y, multivariateGaussianPDFReal m Sig y * Real.exp (-(K / 2) * ‖y - μ‖ ^ 2) =
      (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
        multivariateGaussianPDFReal m (Sig + K⁻¹ • (1 : Matrix ι ι ℝ)) μ := by
  have hΓ : (K⁻¹ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hK)
  simp_rw [exp_neg_half_mul_sq_eq_gaussianPDF_aux hK _ μ, ← mul_assoc,
    mul_comm (multivariateGaussianPDFReal m Sig _), mul_assoc]
  rw [integral_const_mul, integral_multivariateGaussian_linear_conv hSig hΓ 1 m 0 μ,
    toEuclideanLin_one_aux, add_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    add_comm (K⁻¹ • (1 : Matrix ι ι ℝ)) Sig]

end GaussianConvolution

section GaussianMixtureScore

/-- Probe precision $K_t = c_t^{(-)} - a_1^{(+)}$ (`SI:eq:Kt-mut`). -/
def gmProbePrecision (cMinus aPlus1 : ℝ) : ℝ := cMinus - aPlus1

@[simp] theorem gmProbePrecision_apply (cMinus aPlus1 : ℝ) :
    gmProbePrecision cMinus aPlus1 = cMinus - aPlus1 := by rfl

/-- Resolved probe mean $\mu_t(x)$ for `SI:eq:Kt-mut` (including the $\nu_t - \nu_1$ shift). -/
noncomputable def gmProbeMeanTrue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (bMinus cMinus : ℝ) (sMinus : E) (aPlus1 : ℝ) (sPlus1 νt ν1 x : E) : E :=
  let K := gmProbePrecision cMinus aPlus1
  (bMinus / K) • (x - νt) + ((1 / K) • (sMinus - sPlus1) + νt + (aPlus1 / K) • (νt - ν1))

theorem gmProbeMeanTrue_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (bMinus cMinus : ℝ)
    (sMinus : E) (aPlus1 : ℝ) (sPlus1 νt ν1 x : E) :
    gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x =
      (bMinus / gmProbePrecision cMinus aPlus1) • (x - νt) +
        ((1 / gmProbePrecision cMinus aPlus1) • (sMinus - sPlus1) + νt +
          (aPlus1 / gmProbePrecision cMinus aPlus1) • (νt - ν1)) := by rfl

/-- Paper's unshifted probe mean formula from `SI:eq:Kt-mut`. -/
noncomputable def gmProbeMeanPaper {E : Type*} [AddCommGroup E] [Module ℝ E]
    (bMinus cMinus : ℝ) (sMinus : E) (aPlus1 : ℝ) (sPlus1 νt x : E) : E :=
  (bMinus / gmProbePrecision cMinus aPlus1) • (x - νt) +
    ((1 / gmProbePrecision cMinus aPlus1) • (sMinus - sPlus1) + νt)

theorem gmProbeMeanPaper_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (bMinus cMinus : ℝ)
    (sMinus : E) (aPlus1 : ℝ) (sPlus1 νt x : E) :
    gmProbeMeanPaper bMinus cMinus sMinus aPlus1 sPlus1 νt x =
      (bMinus / gmProbePrecision cMinus aPlus1) • (x - νt) +
        ((1 / gmProbePrecision cMinus aPlus1) • (sMinus - sPlus1) + νt) := by rfl

/-- Rewriting the repaired probe mean in terms of `thetaYMinus` and `thetaPlus`. -/
theorem gmProbeMeanTrue_eq_theta {E : Type*} [AddCommGroup E] [Module ℝ E]
    {bMinus cMinus aPlus1 : ℝ} (hK : gmProbePrecision cMinus aPlus1 ≠ 0)
    (sMinus sPlus1 νt ν1 x : E) :
    gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x =
      (gmProbePrecision cMinus aPlus1)⁻¹ •
        (bMinus • x + (thetaYMinus sMinus cMinus bMinus νt - thetaPlus sPlus1 aPlus1 ν1)) := by
  have hK' : cMinus - aPlus1 ≠ 0 := hK
  rw [gmProbeMeanTrue_apply, gmProbePrecision_apply, thetaYMinus_apply, thetaPlus_apply]
  simp only [smul_add, smul_sub, smul_smul, div_eq_inv_mul]
  conv_lhs => enter [2, 1, 2]; rw [← one_smul ℝ νt, (inv_mul_cancel₀ hK').symm]
  module

/-- Affine score offset $\Upsilon_t(x)$ (`SI:eq:Upsilon`). -/
noncomputable def gmUpsilon {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus bMinus : ℝ) (rMinus ν x : E) : E := ν + bMinus⁻¹ • (aMinus • (x - ν) - rMinus)

@[simp] theorem gmUpsilon_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus bMinus : ℝ) (rMinus ν x : E) :
    gmUpsilon aMinus bMinus rMinus ν x = ν + bMinus⁻¹ • (aMinus • (x - ν) - rMinus) := by rfl

/-- Component posterior covariance $S_k(t) = \Sigma_k + K_t^{-1} I$ (`SI:eq:pik-bar`). -/
noncomputable def gmCompPostCovariance {ι : Type*} [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (K : ℝ) : Matrix ι ι ℝ := Sig + K⁻¹ • (1 : Matrix ι ι ℝ)

@[simp] theorem gmCompPostCovariance_apply {ι : Type*} [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (K : ℝ) :
    gmCompPostCovariance Sig K = Sig + K⁻¹ • (1 : Matrix ι ι ℝ) := by rfl

/-- Strict positive definiteness of $S_k(t) = \Sigma_k + K_t^{-1} I$ when $\Sigma_k \succ 0$ and
$K_t > 0$. -/
theorem gmCompPostCovariance_posDef {ι : Type*} [DecidableEq ι]
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) {K : ℝ} (hK : 0 < K) :
    (gmCompPostCovariance Sig K).PosDef := hSig.add (Matrix.PosDef.one.smul (inv_pos.mpr hK))

/-- Component posterior mean $\bar m_k(t; x)$ (`SI:eq:mk-bar`). -/
noncomputable def gmCompPostMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (K : ℝ) (m μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (Sig⁻¹ + K • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (Sig⁻¹.toEuclideanLin m + K • μ)

@[simp] theorem gmCompPostMean_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (K : ℝ) (m μ : EuclideanSpace ℝ ι) :
    gmCompPostMean Sig K m μ =
      (Sig⁻¹ + K • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (Sig⁻¹.toEuclideanLin m + K • μ) := by rfl

/-- Posterior responsibility weight $\bar\pi_k(t; x)$ (`SI:eq:pik-bar`). -/
noncomputable def gmPostWeight {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ) (K : ℝ)
    (μ : EuclideanSpace ℝ ι) (k : κ) : ℝ :=
  (π.weights k : ℝ) * multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) μ /
    ∑ ℓ, (π.weights ℓ : ℝ) * multivariateGaussianPDFReal (m ℓ) (gmCompPostCovariance (Sig ℓ) K) μ

theorem gmPostWeight_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ) (K : ℝ)
    (μ : EuclideanSpace ℝ ι) (k : κ) : gmPostWeight π m Sig K μ k =
      (π.weights k : ℝ) * multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) μ /
        ∑ ℓ, (π.weights ℓ : ℝ) *
          multivariateGaussianPDFReal (m ℓ) (gmCompPostCovariance (Sig ℓ) K) μ := by rfl

/-- Mixture-weighted posterior target mean $\hat y(t; x)$ (`SI:eq:yhat`). -/
noncomputable def gmPostTargetMean {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (K : ℝ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ k, gmPostWeight π m Sig K μ k • gmCompPostMean (Sig k) K (m k) μ

theorem gmPostTargetMean_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ) (K : ℝ)
    (μ : EuclideanSpace ℝ ι) : gmPostTargetMean π m Sig K μ =
      ∑ k, gmPostWeight π m Sig K μ k • gmCompPostMean (Sig k) K (m k) μ := by rfl

/-- Closed-form Gaussian-mixture score $b_t^{(-)}(\hat y(t; x) - \Upsilon_t(x))$
(`SI:eq:score-gm`, `eq:score`). -/
noncomputable def gmScoreFormula {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (aMinus bMinus cMinus : ℝ) (rMinus : EuclideanSpace ℝ ι) (aPlus1 : ℝ)
    (νt μ x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  bMinus • (gmPostTargetMean π m Sig (gmProbePrecision cMinus aPlus1) μ -
    gmUpsilon aMinus bMinus rMinus νt x)

theorem gmScoreFormula_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (aMinus bMinus cMinus : ℝ) (rMinus : EuclideanSpace ℝ ι) (aPlus1 : ℝ)
    (νt μ x : EuclideanSpace ℝ ι) :
    gmScoreFormula π m Sig aMinus bMinus cMinus rMinus aPlus1 νt μ x =
      bMinus • (gmPostTargetMean π m Sig (gmProbePrecision cMinus aPlus1) μ -
        gmUpsilon aMinus bMinus rMinus νt x) := by rfl

private theorem gmCompPostMean_sub_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) {K : ℝ} (hK : 0 < K) (m μ : EuclideanSpace ℝ ι) :
    μ - gmCompPostMean Sig K m μ =
      K⁻¹ • (gmCompPostCovariance Sig K)⁻¹.toEuclideanLin (μ - m) := by
  let P := Sig⁻¹ + K • (1 : Matrix ι ι ℝ); let S := gmCompPostCovariance Sig K
  have hS : S.PosDef := gmCompPostCovariance_posDef hSig hK
  have hP : P.PosDef := hSig.inv.add (Matrix.PosDef.one.smul hK)
  have hSigP : Sig * P = K • S := by
    dsimp only [P, S, gmCompPostCovariance]
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSig.det_pos.ne'),
      Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, mul_inv_cancel₀ hK.ne', one_smul,
      add_comm]
  have hPinvSiginv : P⁻¹ * Sig⁻¹ = K⁻¹ • S⁻¹ := by
    rw [← Matrix.mul_inv_rev Sig P, hSigP]
    exact Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hK.ne', one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')])
  have hdiff : μ - gmCompPostMean Sig K m μ =
      P⁻¹.toEuclideanLin (Sig⁻¹.toEuclideanLin (μ - m)) := by
    rw [gmCompPostMean_apply]; conv_lhs =>
      enter [1]; rw [← toEuclideanLin_one_aux (ι := ι) μ,
        ← Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), toEuclideanLin_mul_aux]
    rw [← map_sub]; congr 1; dsimp only [P]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_aux,
      map_sub]; abel
  rw [hdiff, ← toEuclideanLin_mul_aux, hPinvSiginv, map_smul, LinearMap.smul_apply]

private theorem greenRatio_eq_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aMinus bMinus cMinus aPlus1 ZMinus ZPlus1 : ℝ) (rM sM sP1 νt ν1 x y : E)
    (hKne : cMinus - aPlus1 ≠ 0) :
    let K := cMinus - aPlus1; let θx := thetaXMinus rM aMinus bMinus νt
    let θy := thetaYMinus sM cMinus bMinus νt; let θ1 := thetaPlus sP1 aPlus1 ν1
    let dBar := (1 / K) • (θy - θ1); let μ := (bMinus / K) • x + dBar
    let cConst := -((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rM + sM, νt⟫ +
      ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sP1, ν1⟫) + (K / 2) * ‖dBar‖ ^ 2
    greenMinusGaussian aMinus bMinus cMinus rM sM ZMinus νt x y /
        greenPlusGaussian aPlus1 sP1 ZPlus1 ν1 y =
      (ZMinus / ZPlus1) * Real.exp (-(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 +
        ⟪θx + bMinus • dBar, x⟫ + cConst) * Real.exp (-(K / 2) * ‖y - μ‖ ^ 2) := by
  intro K θx θy θ1 dBar μ cConst
  have hKμ : K • μ = bMinus • x + (θy - θ1) := by
    dsimp only [μ, dBar]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hKne, mul_one_div_cancel hKne, one_smul]
  have h_num : -(aMinus / 2) * ‖x - νt‖ ^ 2 + bMinus * ⟪x - νt, y - νt⟫ -
      (cMinus / 2) * ‖y - νt‖ ^ 2 + ⟪rM, x - νt⟫ + ⟪sM, y - νt⟫ =
      -(aMinus / 2) * ‖x‖ ^ 2 + ⟪θx, x⟫ + bMinus * ⟪x, y⟫ - (cMinus / 2) * ‖y‖ ^ 2 + ⟪θy, y⟫ +
        (-((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rM + sM, νt⟫) := by
    dsimp only [θx, θy]; rw [thetaXMinus_apply, thetaYMinus_apply, norm_sub_sq_real,
      norm_sub_sq_real]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm x νt, real_inner_comm y νt, real_inner_comm νt x, real_inner_comm νt y]
    ring
  have h_den : -(aPlus1 / 2) * ‖y - ν1‖ ^ 2 + ⟪sP1, y - ν1⟫ =
      -(aPlus1 / 2) * ‖y‖ ^ 2 + ⟪θ1, y⟫ - ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sP1, ν1⟫) := by
    dsimp only [θ1]; rw [thetaPlus_apply, norm_sub_sq_real]
    simp only [inner_sub_right, inner_add_left, real_inner_smul_left]; rw [real_inner_comm y ν1]
    ring
  have h_sq_y : -(K / 2) * ‖y - μ‖ ^ 2 = -(K / 2) * ‖y‖ ^ 2 + ⟪K • μ, y⟫ - (K / 2) * ‖μ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm y μ]; ring
  have h_norm_μ : (K / 2) * ‖μ‖ ^ 2 =
      (bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 + ⟪bMinus • dBar, x⟫ + (K / 2) * ‖dBar‖ ^ 2 := by
    dsimp only [μ]; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [real_inner_smul_left]; rw [real_inner_comm dBar x]
    field_simp [show K ≠ 0 from hKne]
  have h_exp : (-(aMinus / 2) * ‖x - νt‖ ^ 2 + bMinus * ⟪x - νt, y - νt⟫ -
      (cMinus / 2) * ‖y - νt‖ ^ 2 + ⟪rM, x - νt⟫ + ⟪sM, y - νt⟫) -
      (-(aPlus1 / 2) * ‖y - ν1‖ ^ 2 + ⟪sP1, y - ν1⟫) =
      (-(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 + ⟪θx + bMinus • dBar, x⟫ + cConst) +
        (-(K / 2) * ‖y - μ‖ ^ 2) := by
    rw [h_num, h_den, h_sq_y, hKμ, h_norm_μ]; dsimp only [cConst, K]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; ring
  rw [greenMinusGaussian_apply, greenPlusGaussian_apply, mul_div_mul_comm, ← Real.exp_sub, h_exp,
    Real.exp_add]; ring

/-- Closed-form evaluation of `sotPsi` for a Gaussian-mixture target (`prop:gm-score`). -/
theorem sotPsi_gaussianMixture_eq {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aMinus bMinus cMinus : ℝ) (rMinus sMinus : EuclideanSpace ℝ ι)
    (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι) (ZPlus1 : ℝ)
    (hK : 0 < gmProbePrecision cMinus aPlus1) (νt ν1 x : EuclideanSpace ℝ ι) :
    let K := gmProbePrecision cMinus aPlus1; let θx := thetaXMinus rMinus aMinus bMinus νt
    let dBar := (1 / K) • (thetaYMinus sMinus cMinus bMinus νt - thetaPlus sPlus1 aPlus1 ν1)
    let μ := gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x
    let cConst := -((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rMinus + sMinus, νt⟫ +
      ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sPlus1, ν1⟫) + (K / 2) * ‖dBar‖ ^ 2
    sotPsi (multivariateGaussianMixturePDFReal π m Sig)
        (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus νt)
        (greenPlusGaussian aPlus1 sPlus1 ZPlus1 ν1) x =
      (ZMinus / ZPlus1) * (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 +
          ⟪θx + bMinus • dBar, x⟫ + cConst) *
        ∑ k, (π.weights k : ℝ) *
          multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) μ := by
  intro K θx dBar μ cConst
  have hK' : 0 < K := hK
  have hμ_eq : μ = (bMinus / K) • x + dBar := by
    dsimp only [μ, dBar, K]; rw [gmProbeMeanTrue_eq_theta hK.ne', gmProbePrecision_apply,
      smul_add, smul_smul, div_eq_inv_mul, one_div]
  let Ax := (ZMinus / ZPlus1) * Real.exp (-(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 +
    ⟪θx + bMinus • dBar, x⟫ + cConst)
  have hintegrand : ∀ y, multivariateGaussianMixturePDFReal π m Sig y *
      (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus νt x y /
        greenPlusGaussian aPlus1 sPlus1 ZPlus1 ν1 y) = Ax * ∑ k, (π.weights k : ℝ) *
      (multivariateGaussianPDFReal (m k) (Sig k) y * Real.exp (-(K / 2) * ‖y - μ‖ ^ 2)) :=
    fun y ↦ by
      rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hSig k) y,
        greenRatio_eq_aux aMinus bMinus cMinus aPlus1 ZMinus ZPlus1 rMinus sMinus sPlus1 νt ν1 x y
          hK.ne', show cMinus - aPlus1 = K by rfl]
      dsimp only [Ax, θx, dBar, cConst]; rw [← hμ_eq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ k, Integrable (fun y ↦ (π.weights k : ℝ) *
      (multivariateGaussianPDFReal (m k) (Sig k) y * Real.exp (-(K / 2) * ‖y - μ‖ ^ 2)))
      volume := fun k ↦ ((integrable_gaussianPDFReal_aux (m k) (hSig k)).mono'
    ((continuous_gaussianPDFReal_affine_aux continuous_const continuous_id (Sig k)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.sub continuous_const).norm.pow 2)))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      change ‖multivariateGaussianPDFReal (m k) (Sig k) y * Real.exp (-(K / 2) * ‖y - μ‖ ^ 2)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
        (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (multivariateGaussianPDFReal_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hK', sq_nonneg ‖y - μ‖])))).const_mul _
  rw [sotPsi_def]; simp_rw [hintegrand]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_k k]
  have hsum : ∑ k, ∫ y, (π.weights k : ℝ) * (multivariateGaussianPDFReal (m k) (Sig k) y *
      Real.exp (-(K / 2) * ‖y - μ‖ ^ 2)) = (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
      ∑ k, (π.weights k : ℝ) *
        multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) μ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_multivariateGaussianPDFReal_mul_exp_sq hK (hSig k) (m k) μ,
      gmCompPostCovariance_apply]; ring
  rw [hsum]; dsimp only [Ax]; ring

private theorem sum_gmCompPost_pos {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) {K : ℝ} (hK : 0 < K) (μ : EuclideanSpace ℝ ι) :
    0 < ∑ k, (π.weights k : ℝ) *
      multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) μ :=
  simplex_weighted_sum_pos_aux π _ (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
    (fun k _ ↦ multivariateGaussianPDFReal_pos
      (gmCompPostCovariance_posDef (hSig k) hK).det_pos _ _)

/-- **Resolved Proposition `prop:gm-score`** (`SI:eq:score-gm`--`SI:eq:Kt-mut` with the
$\nu_t - \nu_1$ probe-mean shift included). -/
theorem sotScore_gaussianMixture_eq {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aMinus bMinus cMinus : ℝ) (rMinus sMinus : EuclideanSpace ℝ ι)
    (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι) (ZPlus1 : ℝ) (hZMinus : 0 < ZMinus)
    (hZPlus1 : 0 < ZPlus1) (hK : 0 < gmProbePrecision cMinus aPlus1) (hb : bMinus ≠ 0)
    (νt ν1 x : EuclideanSpace ℝ ι) :
    sotScore (multivariateGaussianMixturePDFReal π m Sig)
        (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus νt)
        (greenPlusGaussian aPlus1 sPlus1 ZPlus1 ν1) x =
      gmScoreFormula π m Sig aMinus bMinus cMinus rMinus aPlus1 νt
        (gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x) x := by
  let K := gmProbePrecision cMinus aPlus1; let θx := thetaXMinus rMinus aMinus bMinus νt
  let dBar := (1 / K) • (thetaYMinus sMinus cMinus bMinus νt - thetaPlus sPlus1 aPlus1 ν1)
  let cConst := -((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rMinus + sMinus, νt⟫ +
    ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sPlus1, ν1⟫) + (K / 2) * ‖dBar‖ ^ 2
  let c0 : ℝ := (ZMinus / ZPlus1) * (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2)
  let q : EuclideanSpace ℝ ι → ℝ := fun z ↦
    -(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖z‖ ^ 2 + ⟪θx + bMinus • dBar, z⟫ + cConst
  let μ := gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
  let F : EuclideanSpace ℝ ι → ℝ := fun u ↦ ∑ k, (π.weights k : ℝ) *
    multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) u
  have hc0 : 0 < c0 := mul_pos (div_pos hZMinus hZPlus1) (Real.rpow_pos_of_pos (by positivity) _)
  have hlog_eq : (fun z ↦ Real.log (sotPsi (multivariateGaussianMixturePDFReal π m Sig)
      (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus νt)
      (greenPlusGaussian aPlus1 sPlus1 ZPlus1 ν1) z)) =
      fun z ↦ Real.log c0 + q z + Real.log (F (μ z)) := by
    ext z; rw [sotPsi_gaussianMixture_eq π m Sig hSig aMinus bMinus cMinus rMinus sMinus ZMinus
      aPlus1 sPlus1 ZPlus1 hK νt ν1 z]
    change Real.log (c0 * Real.exp (q z) * F (μ z)) = Real.log c0 + q z + Real.log (F (μ z))
    rw [Real.log_mul (mul_pos hc0 (Real.exp_pos _)).ne'
        (sum_gmCompPost_pos π m Sig hSig hK (μ z)).ne',
      Real.log_mul hc0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hq_fderiv : HasFDerivAt q (toDual ℝ (EuclideanSpace ℝ ι)
      (-(aMinus - bMinus ^ 2 / K) • x + (θx + bMinus • dBar))) x := by
    have h1 := (hasGradientAt_guidedQuadPotential (-(aMinus - bMinus ^ 2 / K)) 0 x).hasFDerivAt
    simp only [sub_zero] at h1
    have h2 : HasFDerivAt (fun z ↦ ⟪θx + bMinus • dBar, z⟫)
        (toDual ℝ (EuclideanSpace ℝ ι) (θx + bMinus • dBar)) x :=
      (innerSL ℝ (θx + bMinus • dBar)).hasFDerivAt.congr_fderiv
        (by ext w; simp [toDual_apply_apply, innerSL_apply_apply])
    have htot := (h1.add h2).add_const cConst; rw [← map_add] at htot
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [q]; simp only [Pi.add_apply, guidedQuadPotential_apply, sub_zero]; ring
  let gF := ∑ k, (π.weights k : ℝ) •
    (-(multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) (μ x) •
      (gmCompPostCovariance (Sig k) K)⁻¹.toEuclideanLin (μ x - m k)))
  have hF_fderiv : HasFDerivAt F (toDual ℝ (EuclideanSpace ℝ ι) gF) (μ x) :=
    (HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_gaussianPDF_aux (m k)
      (gmCompPostCovariance_posDef (hSig k) hK) (μ x)).const_mul _).congr_fderiv
      (by ext w; dsimp only [gF, K]; simp [toDual_apply_apply])
  have hμ_fn : μ = fun z ↦ (bMinus / K) • z + dBar := by
    ext z; dsimp only [μ, dBar, K]
    rw [gmProbeMeanTrue_eq_theta hK.ne', smul_add, smul_smul, div_eq_inv_mul, one_div]
  have hlogF_fderiv : HasFDerivAt (fun z ↦ Real.log (F (μ z)))
      (toDual ℝ (EuclideanSpace ℝ ι) ((F (μ x))⁻¹ • ((bMinus / K) • gF))) x := by
    have hμ_fd : HasFDerivAt μ ((bMinus / K) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
      by rw [hμ_fn]; exact ((hasFDerivAt_id x).const_smul (bMinus / K)).add_const dBar
    have hFμ : HasFDerivAt (fun z ↦ F (μ z))
        (toDual ℝ (EuclideanSpace ℝ ι) ((bMinus / K) • gF)) x :=
      (hF_fderiv.comp x hμ_fd).congr_fderiv (by ext w; simp [toDual_apply_apply])
    exact (hFμ.log (sum_gmCompPost_pos π m Sig hSig hK (μ x)).ne').congr_fderiv
      (map_smul (toDual ℝ (EuclideanSpace ℝ ι)) _ _).symm
  have htot : HasGradientAt (fun z ↦ Real.log c0 + q z + Real.log (F (μ z)))
      ((-(aMinus - bMinus ^ 2 / K) • x + (θx + bMinus • dBar)) +
        (F (μ x))⁻¹ • ((bMinus / K) • gF)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (((hasFDerivAt_const (Real.log c0) x).add hq_fderiv).add hlogF_fderiv).congr_fderiv
      (by rw [zero_add])
  rw [sotScore_def, scoreFromPsi_def, hlog_eq, htot.gradient]
  have h_logF_simpl : (F (μ x))⁻¹ • ((bMinus / K) • gF) =
      bMinus • (gmPostTargetMean π m Sig K (μ x) - μ x) := by
    have hsum_w : ∑ k, gmPostWeight π m Sig K (μ x) k = 1 := by
      simp only [gmPostWeight_apply, ← Finset.sum_div]
      exact div_self (sum_gmCompPost_pos π m Sig hSig hK (μ x)).ne'
    have h_term : ∀ k, (F (μ x))⁻¹ • ((bMinus / K) • ((π.weights k : ℝ) •
        (-(multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) (μ x) •
          (gmCompPostCovariance (Sig k) K)⁻¹.toEuclideanLin (μ x - m k))))) =
        bMinus • (gmPostWeight π m Sig K (μ x) k •
          (gmCompPostMean (Sig k) K (m k) (μ x) - μ x)) := fun k ↦ by
      have hsub : (gmCompPostCovariance (Sig k) K)⁻¹.toEuclideanLin (μ x - m k) =
          -(K • (gmCompPostMean (Sig k) K (m k) (μ x) - μ x)) := by
        calc (gmCompPostCovariance (Sig k) K)⁻¹.toEuclideanLin (μ x - m k)
            = K • (K⁻¹ • (gmCompPostCovariance (Sig k) K)⁻¹.toEuclideanLin (μ x - m k)) := by
              rw [smul_smul, mul_inv_cancel₀ hK.ne', one_smul]
          _ = K • (μ x - gmCompPostMean (Sig k) K (m k) (μ x)) := by
              rw [gmCompPostMean_sub_aux (hSig k) hK (m k) (μ x)]
          _ = -(K • (gmCompPostMean (Sig k) K (m k) (μ x) - μ x)) := by module
      simp only [hsub, smul_neg, neg_neg, smul_smul, gmPostWeight_apply]
      congr 1; dsimp only [F]; rw [div_eq_mul_inv]
      have hKinv : K⁻¹ * K = 1 := inv_mul_cancel₀ hK.ne'
      linear_combination (∑ ℓ, (π.weights ℓ : ℝ) * multivariateGaussianPDFReal (m ℓ)
        (gmCompPostCovariance (Sig ℓ) K) (μ x))⁻¹ * bMinus * (π.weights k : ℝ) *
        multivariateGaussianPDFReal (m k) (gmCompPostCovariance (Sig k) K) (μ x) * hKinv
    dsimp only [gF]; simp only [Finset.smul_sum, h_term]
    rw [← Finset.smul_sum, gmPostTargetMean_apply]; congr 1
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]
  have hμx : gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x =
      (bMinus / gmProbePrecision cMinus aPlus1) • x + dBar := congrFun hμ_fn x
  rw [h_logF_simpl, gmScoreFormula_apply, show μ x = (bMinus / K) • x + dBar from hμx,
    hμx, gmUpsilon_apply]
  dsimp only [K, θx]; rw [thetaXMinus_apply]; simp only [smul_add, smul_sub, smul_smul]
  rw [mul_inv_cancel₀ hb, one_smul, show bMinus * (bMinus⁻¹ * aMinus) = aMinus by field_simp,
    show bMinus * (bMinus / gmProbePrecision cMinus aPlus1) =
      bMinus ^ 2 / gmProbePrecision cMinus aPlus1 by ring]
  module

/-- **Formalized counterexample (probe-mean shift)** (`mf_arXiv02_23_26.tex`, `SI:eq:Kt-mut`,
lines 1499-1502): when $\nu_t \neq \nu_1$ (`νt = 0`, `ν1 = 1`), the printed `gmProbeMeanPaper`
omits the $(a_1^{(+)} / K_t)(\nu_t - \nu_1)$ shift and evaluates to a different score at $x = 0$.
-/
theorem erratum3_gmScore_counterexample :
    let π : StdSimplex ℝ≥0 (Fin 1) := StdSimplex.single 0
    let m : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Sig : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let ν₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let μTrue := gmProbeMeanTrue (E := EuclideanSpace ℝ (Fin 1)) 1 2 0 1 0 0 ν₁ 0
    let μPaper := gmProbeMeanPaper (E := EuclideanSpace ℝ (Fin 1)) 1 2 0 1 0 0 0
    gmProbePrecision 2 1 = 1 ∧ 0 < gmProbePrecision 2 1 ∧
      μTrue = WithLp.toLp 2 ![(-1 : ℝ)] ∧ μPaper = 0 ∧ μPaper ≠ μTrue ∧
      sotScore (multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (greenMinusGaussian 1 1 2 0 0 1 0) (greenPlusGaussian 1 0 1 ν₁) 0 =
        WithLp.toLp 2 ![(-1 / 2 : ℝ)] ∧
      gmScoreFormula π m Sig 1 1 2 0 1 0 μTrue 0 = WithLp.toLp 2 ![(-1 / 2 : ℝ)] ∧
      gmScoreFormula π m Sig 1 1 2 0 1 0 μPaper 0 = 0 ∧
      gmScoreFormula π m Sig 1 1 2 0 1 0 μPaper 0 ≠ WithLp.toLp 2 ![(-1 / 2 : ℝ)] := by
  intro π m Sig ν₁ μTrue μPaper
  have hK : gmProbePrecision 2 1 = 1 := by norm_num [gmProbePrecision]
  have hKpos : 0 < gmProbePrecision 2 1 := by rw [hK]; norm_num
  have hμT : μTrue = WithLp.toLp 2 ![(-1 : ℝ)] := by
    ext i; fin_cases i; simp [μTrue, ν₁, gmProbeMeanTrue_apply]; norm_num
  have hμP : μPaper = 0 := by ext i; fin_cases i; simp [μPaper, gmProbeMeanPaper_apply]
  have hμ_ne : μPaper ≠ μTrue := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hμP, hμT] at h0; norm_num at h0
  have hinv2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), smul_one_inv_aux (by norm_num), one_div]
  have hgm_eval : ∀ μ, gmScoreFormula π m Sig 1 1 2 0 1 0 μ 0 = (1 / 2 : ℝ) • μ := fun μ ↦ by
    have hpos : multivariateGaussianPDFReal (m 0) (gmCompPostCovariance (Sig 0) 1) μ ≠ 0 :=
      (multivariateGaussianPDFReal_pos
        (gmCompPostCovariance_posDef Matrix.PosDef.one one_pos).det_pos _ _).ne'
    rw [gmScoreFormula_apply, hK, gmPostTargetMean_apply, Fin.sum_univ_one, gmPostWeight_apply,
      Fin.sum_univ_one, div_self (by simpa [π] using hpos), one_smul, gmCompPostMean_apply,
      gmUpsilon_apply]
    simp only [m, Sig, map_zero, zero_add, sub_zero, one_smul, inv_one, smul_zero]
    rw [hinv2, map_smul, LinearMap.smul_apply, toEuclideanLin_one_aux]
  have h_true : gmScoreFormula π m Sig 1 1 2 0 1 0 μTrue 0 = WithLp.toLp 2 ![(-1 / 2 : ℝ)] := by
    rw [hgm_eval, hμT]; ext i; fin_cases i; norm_num
  have h_paper : gmScoreFormula π m Sig 1 1 2 0 1 0 μPaper 0 = 0 := by rw [hgm_eval, hμP, smul_zero]
  have hmix : multivariateGaussianMixturePDFReal π m Sig =
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext y; rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun _ _ ↦ Matrix.PosDef.one),
      Fin.sum_univ_one]; simp [π, m]
  have h_score : sotScore (multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (greenMinusGaussian 1 1 2 0 0 1 0) (greenPlusGaussian 1 0 1 ν₁) 0 =
      WithLp.toLp 2 ![(-1 / 2 : ℝ)] := by
    rw [← hmix, sotScore_gaussianMixture_eq π m Sig (fun _ ↦ Matrix.PosDef.one) 1 1 2 0 0 1
      1 0 1 one_pos one_pos hKpos one_ne_zero 0 ν₁ 0]
    exact h_true
  have h_ne : gmScoreFormula π m Sig 1 1 2 0 1 0 μPaper 0 ≠ WithLp.toLp 2 ![(-1 / 2 : ℝ)] := by
    rw [h_paper]; intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at h0
  exact ⟨hK, hKpos, hμT, hμP, hμ_ne, h_score, h_true, h_paper, h_ne⟩

end GaussianMixtureScore

end Papers.arxiv_2605_00007
