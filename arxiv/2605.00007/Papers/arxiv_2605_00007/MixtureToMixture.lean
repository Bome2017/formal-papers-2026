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
public import Papers.arxiv_2605_00007.GaussianMixtureScore
public import Papers.arxiv_2605_00007.MarginalDensity
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Mixture-to-Mixture Marginal Transport, Discrepancy Notes, and Demand-Response Witness

Formalizes mixture-to-mixture transport with nonzero initial condition (`SI:quad:nonzero-IC`,
lines 1627-1716): shifted conditional Gaussian-mixture laws, resolved general-$J,K$ marginal
integrability and normalization, exact $J \times K$ Gaussian-mixture closure under
Chapman-Kolmogorov compatibility (verified unconditionally for the terminal PWC regime), the 1D
Brownian-bridge counterexample for the mixture-covariance/mean discrepancy, and a 2-zone spatial
AR(1) Demand-Response joint witness.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 728-743, 817-821, and 1627-1716 (`\label{eq:score}`,
  `\label{eq:ar1-cov}`, `\label{SI:quad:nonzero-IC}`, `\label{SI:eq:p-star-mixture-to-mixture}`,
  `\label{SI:eq:m-tilde}`, `\label{SI:eq:pi-tilde}`) in `arXiv:2605.00007` (v1).

## Formalization notes

* In `SI:eq:p-star-mixture-to-mixture`--`SI:eq:pi-tilde` (lines 1670-1716), component covariances
  write $S_k(t)$ rather than $M_k(t)^{-1} + A_k \Sigma_j^{(\mathrm{in})} A_k^\top$, and
  `SI:eq:m-tilde` includes an extra $\Lambda_j(t)^{-1}$ factor; see
  `Papers.arxiv_2605_00007.erratum4b_brownian_bridge_counterexample` and
  `Papers/arxiv-2605.00007/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_00007

open Convexity MeasureTheory InnerProductSpace TauCeti.Probability
open scoped RealInnerProductSpace NNReal Matrix

section MixtureToMixture

private theorem toEuclideanLin_mul_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem toEuclideanLin_one_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin]

private theorem smul_one_inv_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : c ≠ 0) : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul])

private theorem inv_det_rpow_neg_half_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (M⁻¹).det ^ (-(1 : ℝ) / 2) = M.det ^ ((1 : ℝ) / 2) := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hM.det_pos.le,
    ← Real.rpow_neg hM.det_pos.le]; ring_nf

private theorem rpow_neg_half_nonneg_aux'' (r : ℝ) : 0 ≤ r ^ (-(1 : ℝ) / 2) := by
  rcases le_or_gt 0 r with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h, show -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]

private theorem continuous_toEuclideanLin_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Continuous (fun v : EuclideanSpace ℝ ι ↦ M.toEuclideanLin v) := by
  rw [show (fun v : EuclideanSpace ℝ ι ↦ M.toEuclideanLin v) = Matrix.toEuclideanCLM (𝕜 := ℝ) M
    from funext fun v ↦ (Matrix.toEuclideanCLM_apply M v).symm]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous

private theorem inner_toEuclideanLin_nonneg_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u : EuclideanSpace ℝ ι) :
    0 ≤ ⟪u, M.toEuclideanLin u⟫ := by
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm] using
    hM.dotProduct_mulVec_nonneg u.ofLp

private theorem continuous_gaussianPDFReal_affine_aux'' {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {m x : X → EuclideanSpace ℝ ι} (hm : Continuous m)
    (hx : Continuous x) (S : Matrix ι ι ℝ) :
    Continuous (fun q ↦ multivariateGaussianPDFReal (m q) S (x q)) := by
  simp_rw [multivariateGaussianPDFReal_def]; have hu := hx.sub hm
  exact continuous_const.mul (Real.continuous_exp.comp
    ((hu.inner ((continuous_toEuclideanLin_aux'' S⁻¹).comp hu)).neg.div_const 2))

private theorem integrable_gaussianPDFReal_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  have hd := multivariateGaussian_eq_withDensity hS m; simp_rw [multivariateGaussianPDF_def] at hd
  exact integrable_of_eq_withDensity hd (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))

private theorem integral_gaussianPDFReal_aux'' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ y, multivariateGaussianPDFReal m S y = 1 := by
  have h1 : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂(ProbabilityTheory.multivariateGaussian m S) = 1 :=
    by simp
  rw [multivariateGaussian_eq_withDensity hS m] at h1
  have h2 := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S)) (fun _ ↦ (1 : ℝ))
  simp only [multivariateGaussianPDF_def, smul_eq_mul, mul_one] at h1 h2; rw [← h2, h1]

private theorem integrable_mixturePDFReal_aux'' {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) :
    Integrable (multivariateGaussianMixturePDFReal π m S) volume := by
  simp_rw [funext (multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hS k))]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_gaussianPDFReal_aux'' (m k) (hS k)).const_mul _

private theorem integral_mixturePDFReal_aux'' {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) :
    ∫ y, multivariateGaussianMixturePDFReal π m S y = 1 := by
  simp_rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hS k)]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_gaussianPDFReal_aux'' (m k) (hS k)).const_mul _]
  simp only [integral_const_mul, integral_gaussianPDFReal_aux'' (m _) (hS _), mul_one]
  exact StdSimplex.sum_coe_weights π

/-- Paper's $\Lambda_j(t) = (\Sigma_j^{(\mathrm{in})})^{-1} + (a_t^{(+)} - a_1^{(+)}) I$
(`SI:eq:m-tilde`). -/
noncomputable def paperLambdaJ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (SigIn : Matrix ι ι ℝ) (aPlus aPlus1 : ℝ) : Matrix ι ι ℝ :=
  SigIn⁻¹ + (aPlus - aPlus1) • (1 : Matrix ι ι ℝ)

@[simp] theorem paperLambdaJ_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (SigIn : Matrix ι ι ℝ) (aPlus aPlus1 : ℝ) :
    paperLambdaJ SigIn aPlus aPlus1 = SigIn⁻¹ + (aPlus - aPlus1) • (1 : Matrix ι ι ℝ) := by rfl

/-- Paper's $\tilde M_{j,k} = M_k + \Lambda_j$ (`SI:eq:pi-tilde`). -/
noncomputable def paperMjkTilde {ι : Type*}
    (Mk LambdaJ : Matrix ι ι ℝ) : Matrix ι ι ℝ := Mk + LambdaJ

theorem paperMjkTilde_apply {ι : Type*} (Mk LambdaJ : Matrix ι ι ℝ) :
    paperMjkTilde Mk LambdaJ = Mk + LambdaJ := by rfl

/-- Paper's $\tilde h_{j,k}$ (`SI:eq:pi-tilde`). -/
noncomputable def paperHjkTilde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : EuclideanSpace ℝ ι) (LambdaJ SigIn : Matrix ι ι ℝ)
    (mIn mTar θPlus θPlus1 : EuclideanSpace ℝ ι) (aPlus1 : ℝ) : EuclideanSpace ℝ ι :=
  hk + LambdaJ⁻¹.toEuclideanLin (SigIn⁻¹.toEuclideanLin mIn + θPlus - aPlus1 • mTar - θPlus1)

theorem paperHjkTilde_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : EuclideanSpace ℝ ι) (LambdaJ SigIn : Matrix ι ι ℝ)
    (mIn mTar θPlus θPlus1 : EuclideanSpace ℝ ι) (aPlus1 : ℝ) :
    paperHjkTilde hk LambdaJ SigIn mIn mTar θPlus θPlus1 aPlus1 =
      hk + LambdaJ⁻¹.toEuclideanLin (SigIn⁻¹.toEuclideanLin mIn + θPlus - aPlus1 • mTar - θPlus1) :=
  by rfl

/-- Paper's $\tilde m_{j,k} = \tilde M_{j,k}^{-1} \tilde h_{j,k}$ (`SI:eq:m-tilde`). -/
noncomputable def paperMjkMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Mk LambdaJ : Matrix ι ι ℝ) (hTilde : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (paperMjkTilde Mk LambdaJ)⁻¹.toEuclideanLin hTilde

theorem paperMjkMean_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Mk LambdaJ : Matrix ι ι ℝ) (hTilde : EuclideanSpace ℝ ι) :
    paperMjkMean Mk LambdaJ hTilde = (paperMjkTilde Mk LambdaJ)⁻¹.toEuclideanLin hTilde := by rfl

/-- Paper's mixture-to-mixture component covariance $S_k(t)$ (`SI:eq:p-star-mixture-to-mixture`). -/
noncomputable def paperMarginalCov {ι : Type*} [DecidableEq ι]
    (SigTar : Matrix ι ι ℝ) (K : ℝ) : Matrix ι ι ℝ := marginalSk SigTar K

theorem paperMarginalCov_apply {ι : Type*} [DecidableEq ι]
    (SigTar : Matrix ι ι ℝ) (K : ℝ) : paperMarginalCov SigTar K = marginalSk SigTar K := by rfl

/-- Shifted forward linear parameter $s_t^{(+)}(z)$ (`SI:eq:theta-shifted`). -/
def shiftedSPlus {E : Type*} [AddCommGroup E] [Module ℝ E]
    (sPlus : E) (aPlus lamPlus : ℝ) (z : E) : E := sPlus + (aPlus - lamPlus) • z

@[simp] theorem shiftedSPlus_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (sPlus : E) (aPlus lamPlus : ℝ) (z : E) :
    shiftedSPlus sPlus aPlus lamPlus z = sPlus + (aPlus - lamPlus) • z := by rfl

/-- Resolved shifted backward $x$-linear parameter (`SI:eq:theta-shifted`, with negative shift sign
from `PWCProtocol`). -/
def shiftedRMinus {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rMinus : E) (aMinus bMinus lamX : ℝ) (z : E) : E := rMinus + (aMinus - bMinus - lamX) • z

@[simp] theorem shiftedRMinus_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rMinus : E) (aMinus bMinus lamX : ℝ) (z : E) :
    shiftedRMinus rMinus aMinus bMinus lamX z = rMinus + (aMinus - bMinus - lamX) • z := by rfl

/-- Resolved shifted backward $y$-linear parameter (`SI:eq:theta-shifted`, with negative shift sign
from `PWCProtocol`). -/
def shiftedSMinus {E : Type*} [AddCommGroup E] [Module ℝ E]
    (sMinus : E) (cMinus bMinus lamY : ℝ) (z : E) : E := sMinus + (cMinus - bMinus - lamY) • z

@[simp] theorem shiftedSMinus_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (sMinus : E) (cMinus bMinus lamY : ℝ) (z : E) :
    shiftedSMinus sMinus cMinus bMinus lamY z = sMinus + (cMinus - bMinus - lamY) • z := by rfl

/-- Product simplex weights $\pi_{j,k} = \pi_j^{(\mathrm{in})} \pi_k^{(\mathrm{tar})}$ on
$\kappa_1 \times \kappa_2$. -/
noncomputable def productSimplex {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (π₁ : StdSimplex ℝ≥0 κ₁) (π₂ : StdSimplex ℝ≥0 κ₂) : StdSimplex ℝ≥0 (κ₁ × κ₂) where
  weights := Finsupp.equivFunOnFinite.symm fun p ↦ π₁.weights p.1 * π₂.weights p.2
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ p : κ₁ × κ₂, π₁.weights p.1 * π₂.weights p.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
    exact StdSimplex.total_of_fintype π₁

@[simp] theorem productSimplex_weights {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (π₁ : StdSimplex ℝ≥0 κ₁) (π₂ : StdSimplex ℝ≥0 κ₂) (j : κ₁) (k : κ₂) :
    ((productSimplex π₁ π₂).weights (j, k) : ℝ) = (π₁.weights j : ℝ) * (π₂.weights k : ℝ) := by
  simp [productSimplex]

/-- Unnormalized $z$-conditional optimal marginal density at $x$ given initial state $z$. -/
noncomputable def shiftedCondUnnorm {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (πTar : StdSimplex ℝ≥0 κ) (mTar : κ → EuclideanSpace ℝ ι) (SigTar : κ → Matrix ι ι ℝ)
    (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus aMinus bMinus cMinus : ℝ)
    (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι)
    (ZPlus1 lamPlus lamX lamY lamPlus1 : ℝ) (νt ν1 z x : EuclideanSpace ℝ ι) : ℝ :=
  greenPlusGaussian aPlus (shiftedSPlus sPlus aPlus lamPlus z) ZPlus (νt - z) (x - z) *
    sotPsi (multivariateGaussianMixturePDFReal πTar (fun k ↦ mTar k - z) SigTar)
      (greenMinusGaussian aMinus bMinus cMinus (shiftedRMinus rMinus aMinus bMinus lamX z)
        (shiftedSMinus sMinus cMinus bMinus lamY z) ZMinus (νt - z))
      (greenPlusGaussian aPlus1 (shiftedSPlus sPlus1 aPlus1 lamPlus1 z) ZPlus1 (ν1 - z)) (x - z)

/-- Normalized $z$-conditional optimal marginal density $p_t^*(x \mid x_0 = z)$. -/
noncomputable def shiftedCondMarginal {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (πTar : StdSimplex ℝ≥0 κ) (mTar : κ → EuclideanSpace ℝ ι) (SigTar : κ → Matrix ι ι ℝ)
    (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus aMinus bMinus cMinus : ℝ)
    (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι)
    (ZPlus1 lamPlus lamX lamY lamPlus1 : ℝ) (νt ν1 z x : EuclideanSpace ℝ ι) : ℝ :=
  shiftedCondUnnorm πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus ZMinus
      aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x /
    ∫ y, shiftedCondUnnorm πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus
      ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z y

theorem shiftedCondMarginal_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (πTar : StdSimplex ℝ≥0 κ) (mTar : κ → EuclideanSpace ℝ ι) (SigTar : κ → Matrix ι ι ℝ)
    (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus aMinus bMinus cMinus : ℝ)
    (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι)
    (ZPlus1 lamPlus lamX lamY lamPlus1 : ℝ) (νt ν1 z x : EuclideanSpace ℝ ι) :
    shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus ZMinus
        aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x =
      shiftedCondUnnorm πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus ZMinus
          aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x /
        ∫ y, shiftedCondUnnorm πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus
          ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z y := by rfl

/-- Exact affine transport matrix $A_k$ in $z + M_k^{-1} h_k(z) = A_k z + c_k$. -/
noncomputable def shiftedCondMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus K : ℝ) (SigTar : Matrix ι ι ℝ)
    (lamPlus lamX lamY lamPlus1 : ℝ) : Matrix ι ι ℝ :=
  let Mk := marginalMk aPlus aMinus bMinus K SigTar
  let Sk := marginalSk SigTar K; let δ := (lamY - lamPlus1) / K
  (1 : Matrix ι ι ℝ) - Mk⁻¹ * ((lamPlus + lamX + bMinus * δ) • (1 : Matrix ι ι ℝ) +
    ((bMinus / K) * (1 - δ)) • Sk⁻¹)

/-- Exact zero-start component mean offset $c_k = M_k^{-1} h_k$. -/
noncomputable def shiftedCondOffset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus K : ℝ) (sPlus rMinus dBar νt mTar : EuclideanSpace ℝ ι)
    (SigTar : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  (marginalMk aPlus aMinus bMinus K SigTar)⁻¹.toEuclideanLin
    (marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt mTar SigTar)

private theorem shifted_mean_eq_affine_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus cMinus aPlus1 lamPlus lamX lamY lamPlus1 : ℝ)
    (sPlus rMinus sMinus sPlus1 νt ν1 mTar z : EuclideanSpace ℝ ι) (SigTar : Matrix ι ι ℝ) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    let dBarZ := marginalDBar bMinus cMinus (shiftedSMinus sMinus cMinus bMinus lamY z) aPlus1
      (shiftedSPlus sPlus1 aPlus1 lamPlus1 z) (νt - z) (ν1 - z)
    z + (marginalMk aPlus aMinus bMinus K SigTar)⁻¹.toEuclideanLin
        (marginalHk aPlus aMinus bMinus K (shiftedSPlus sPlus aPlus lamPlus z)
          (shiftedRMinus rMinus aMinus bMinus lamX z) dBarZ (νt - z) (mTar - z) SigTar) =
      (shiftedCondMatrix aPlus aMinus bMinus K SigTar lamPlus lamX lamY lamPlus1).toEuclideanLin z +
        shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt mTar SigTar := by
  intro K dBar dBarZ; let δ := (lamY - lamPlus1) / K
  have hdBar_eq : dBarZ = dBar - δ • z := by
    dsimp only [dBarZ, dBar, δ]; simp only [marginalDBar_apply, thetaYMinus_apply, thetaPlus_apply,
      shiftedSMinus_apply, shiftedSPlus_apply, smul_sub, smul_add]; rw [smul_smul]; module
  have hhk_eq : marginalHk aPlus aMinus bMinus K (shiftedSPlus sPlus aPlus lamPlus z)
      (shiftedRMinus rMinus aMinus bMinus lamX z) dBarZ (νt - z) (mTar - z) SigTar =
      marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt mTar SigTar -
        ((lamPlus + lamX + bMinus * δ) • z +
          ((bMinus / K) * (1 - δ)) • (marginalSk SigTar K)⁻¹.toEuclideanLin z) := by
    rw [marginalHk_apply, marginalHk_apply, hdBar_eq, thetaPlus_apply, thetaXMinus_apply,
      thetaPlus_apply, thetaXMinus_apply, shiftedSPlus_apply, shiftedRMinus_apply,
      show mTar - z - (dBar - δ • z) = (mTar - dBar) - (1 - δ) • z by module,
      map_sub ((marginalSk SigTar K)⁻¹.toEuclideanLin), map_smul]; module
  rw [hhk_eq, shiftedCondMatrix, shiftedCondOffset]
  simp only [map_sub (Matrix.toEuclideanLin (𝕜 := ℝ) (n := ι)), map_add, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_mul_aux'',
    toEuclideanLin_one_aux'', map_sub ((marginalMk aPlus aMinus bMinus K SigTar)⁻¹.toEuclideanLin),
    map_add ((marginalMk aPlus aMinus bMinus K SigTar)⁻¹.toEuclideanLin)]
  dsimp only [δ]; module

private theorem shiftedCondMarginal_eq_mixture_aux
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (πTar : StdSimplex ℝ≥0 κ) (mTar : κ → EuclideanSpace ℝ ι) (SigTar : κ → Matrix ι ι ℝ)
    (hSigTar : ∀ k, (SigTar k).PosDef) (aPlus ZPlus aMinus bMinus cMinus ZMinus aPlus1 ZPlus1
    lamPlus lamX lamY lamPlus1 : ℝ) (sPlus rMinus sMinus sPlus1 νt ν1 z x : EuclideanSpace ℝ ι)
    (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus) (hZPlus1 : 0 < ZPlus1)
    (hK : 0 < marginalK cMinus aPlus1)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (SigTar k)).PosDef) :
    let K := marginalK cMinus aPlus1
    let dBarZ := marginalDBar bMinus cMinus (shiftedSMinus sMinus cMinus bMinus lamY z) aPlus1
      (shiftedSPlus sPlus1 aPlus1 lamPlus1 z) (νt - z) (ν1 - z)
    let πTildeZ := marginalNormSimplex πTar (fun k ↦ mTar k - z) SigTar hSigTar aPlus aMinus
      bMinus K hK hM (shiftedSPlus sPlus aPlus lamPlus z)
      (shiftedRMinus rMinus aMinus bMinus lamX z) dBarZ (νt - z)
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus
      ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x =
      multivariateGaussianMixturePDFReal πTildeZ
        (fun k ↦ (shiftedCondMatrix aPlus aMinus bMinus K (SigTar k)
            lamPlus lamX lamY lamPlus1).toEuclideanLin z +
          shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k))
        (fun k ↦ (marginalMk aPlus aMinus bMinus K (SigTar k))⁻¹) x := by
  intro K dBarZ πTildeZ dBar
  let pUnnormZ := fun y ↦ greenPlusGaussian aPlus (shiftedSPlus sPlus aPlus lamPlus z) ZPlus
      (νt - z) y *
    sotPsi (multivariateGaussianMixturePDFReal πTar (fun k ↦ mTar k - z) SigTar)
      (greenMinusGaussian aMinus bMinus cMinus (shiftedRMinus rMinus aMinus bMinus lamX z)
        (shiftedSMinus sMinus cMinus bMinus lamY z) ZMinus (νt - z))
      (greenPlusGaussian aPlus1 (shiftedSPlus sPlus1 aPlus1 lamPlus1 z) ZPlus1 (ν1 - z)) y
  have hint_eq : ∫ y, shiftedCondUnnorm πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus
      rMinus sMinus ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z y =
      ∫ y, pUnnormZ y := integral_sub_right_eq_self pUnnormZ z
  have hnorm := prop_marginal_normalized_mixture πTar (fun k ↦ mTar k - z) SigTar hSigTar aPlus
    (shiftedSPlus sPlus aPlus lamPlus z) ZPlus aMinus bMinus cMinus
    (shiftedRMinus rMinus aMinus bMinus lamX z) (shiftedSMinus sMinus cMinus bMinus lamY z) ZMinus
    aPlus1 (shiftedSPlus sPlus1 aPlus1 lamPlus1 z) ZPlus1 hZPlus hZMinus hZPlus1 hK hM
    (νt - z) (ν1 - z)
  rw [shiftedCondMarginal_apply, hint_eq]; change pUnnormZ (x - z) / ∫ y, pUnnormZ y = _
  rw [hnorm.2 (x - z), multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv),
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  simp only [multivariateGaussianPDFReal_def]
  rw [show (x - z) - (marginalMk aPlus aMinus bMinus K (SigTar k))⁻¹.toEuclideanLin
      (marginalHk aPlus aMinus bMinus K (shiftedSPlus sPlus aPlus lamPlus z)
        (shiftedRMinus rMinus aMinus bMinus lamX z) dBarZ (νt - z) (mTar k - z) (SigTar k)) =
      x - ((shiftedCondMatrix aPlus aMinus bMinus K (SigTar k)
          lamPlus lamX lamY lamPlus1).toEuclideanLin z +
        shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k)) by
    rw [← shifted_mean_eq_affine_aux aPlus aMinus bMinus cMinus aPlus1 lamPlus lamX lamY lamPlus1
      sPlus rMinus sMinus sPlus1 νt ν1 (mTar k) z (SigTar k)]; abel]

private theorem shiftedCondMarginal_singleTarget_eq_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (πTar : StdSimplex ℝ≥0 (Fin 1)) (mTar : Fin 1 → EuclideanSpace ℝ ι)
    (SigTar : Fin 1 → Matrix ι ι ℝ) (hSigTar : ∀ k, (SigTar k).PosDef)
    (aPlus ZPlus aMinus bMinus cMinus ZMinus aPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 : ℝ)
    (sPlus rMinus sMinus sPlus1 νt ν1 z x : EuclideanSpace ℝ ι) (hZPlus : 0 < ZPlus)
    (hZMinus : 0 < ZMinus) (hZPlus1 : 0 < ZPlus1) (hK : 0 < marginalK cMinus aPlus1)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (SigTar k)).PosDef) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    let A₀ := shiftedCondMatrix aPlus aMinus bMinus K (SigTar 0) lamPlus lamX lamY lamPlus1
    let c₀ := shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar 0) (SigTar 0)
    shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus
      ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x =
      multivariateGaussianPDFReal (A₀.toEuclideanLin z + c₀)
        (marginalMk aPlus aMinus bMinus K (SigTar 0))⁻¹ x := by
  intro K dBar A₀ c₀
  rw [shiftedCondMarginal_eq_mixture_aux πTar mTar SigTar hSigTar aPlus ZPlus aMinus bMinus cMinus
      ZMinus aPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 sPlus rMinus sMinus sPlus1 νt ν1 z x
      hZPlus hZMinus hZPlus1 hK hM,
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv),
    Fin.sum_univ_one, StdSimplex.weights_apply_eq_one, NNReal.coe_one, one_mul]

/-- Exact linear mean interpolant under mixture initial and target laws (`SI:eq:mt-gm-explicit`). -/
theorem shiftedLinearMeans_exact {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype ι]
    [DecidableEq ι] (πIn : StdSimplex ℝ≥0 κ₁) (mIn : κ₁ → EuclideanSpace ℝ ι)
    (SigIn : κ₁ → Matrix ι ι ℝ) (πTar : StdSimplex ℝ≥0 κ₂) (mTar : κ₂ → EuclideanSpace ℝ ι)
    (SigTar : κ₂ → Matrix ι ι ℝ) (t : ℝ) :
    linearInterpolant (∫ x, x ∂multivariateGaussianMixtureMeasure πIn mIn SigIn)
        (∫ x, x ∂multivariateGaussianMixtureMeasure πTar mTar SigTar) t =
      (1 - t) • (∑ j, (πIn.weights j : ℝ) • mIn j) +
        t • (∑ k, (πTar.weights k : ℝ) • mTar k) := by
  rw [linearInterpolant_apply, integral_id_multivariateGaussianMixtureMeasure,
    integral_id_multivariateGaussianMixtureMeasure]

/-- **Repaired Mixture-to-Mixture Marginal (general $J, K \ge 1$)** (`SI:quad:nonzero-IC`). -/
theorem repaired_nonzeroIC_marginal_general
    {κ₁ κ ι : Type*} [Fintype κ₁] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (πIn : StdSimplex ℝ≥0 κ₁) (mIn : κ₁ → EuclideanSpace ℝ ι) (SigIn : κ₁ → Matrix ι ι ℝ)
    (hSigIn : ∀ j, (SigIn j).PosDef) (πTar : StdSimplex ℝ≥0 κ) (mTar : κ → EuclideanSpace ℝ ι)
    (SigTar : κ → Matrix ι ι ℝ) (hSigTar : ∀ k, (SigTar k).PosDef)
    (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus aMinus bMinus cMinus : ℝ)
    (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι)
    (ZPlus1 : ℝ) (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus) (hZPlus1 : 0 < ZPlus1)
    (hK : 0 < marginalK cMinus aPlus1)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (SigTar k)).PosDef)
    (lamPlus lamX lamY lamPlus1 : ℝ) (νt ν1 : EuclideanSpace ℝ ι) :
    let pIn := multivariateGaussianMixturePDFReal πIn mIn SigIn
    let pCond := shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus
      sMinus ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1
    let pMarginal := fun x ↦ ∫ z, pIn z * pCond z x
    (∀ x, 0 ≤ pMarginal x) ∧ Integrable pMarginal volume ∧
      (∀ x, pMarginal x = ∑ j, (πIn.weights j : ℝ) *
        ∫ z, multivariateGaussianPDFReal (mIn j) (SigIn j) z * pCond z x) ∧
      ∫ x, pMarginal x = 1 := by
  intro pIn pCond pMarginal
  let K := marginalK cMinus aPlus1
  let Mk := fun k ↦ marginalMk aPlus aMinus bMinus K (SigTar k)
  let Sk := fun k ↦ marginalSk (SigTar k) K
  let B : ℝ := ∑ k, (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Mk k)⁻¹.det ^ (-(1 : ℝ) / 2)
  let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
  let sP := fun z ↦ shiftedSPlus sPlus aPlus lamPlus z
  let rM := fun z ↦ shiftedRMinus rMinus aMinus bMinus lamX z
  let sM := fun z ↦ shiftedSMinus sMinus cMinus bMinus lamY z
  let sP1 := fun z ↦ shiftedSPlus sPlus1 aPlus1 lamPlus1 z
  let dBarZ := fun z ↦ marginalDBar bMinus cMinus (sM z) aPlus1 (sP1 z) (νt - z) (ν1 - z)
  let πTildeZ := fun z ↦ marginalNormSimplex πTar (fun k ↦ mTar k - z) SigTar hSigTar aPlus aMinus
    bMinus K hK hM (sP z) (rM z) (dBarZ z) (νt - z)
  have hmix : ∀ z x, pCond z x = multivariateGaussianMixturePDFReal (πTildeZ z)
      (fun k ↦ (shiftedCondMatrix aPlus aMinus bMinus K (SigTar k)
          lamPlus lamX lamY lamPlus1).toEuclideanLin z +
        shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k))
      (fun k ↦ (Mk k)⁻¹) x := fun z x ↦
    shiftedCondMarginal_eq_mixture_aux πTar mTar SigTar hSigTar aPlus ZPlus aMinus bMinus cMinus
      ZMinus aPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 sPlus rMinus sMinus sPlus1 νt ν1 z x
      hZPlus hZMinus hZPlus1 hK hM
  have hνt : Continuous (fun z ↦ νt - z) := continuous_const.sub continuous_id
  have hν1 : Continuous (fun z ↦ ν1 - z) := continuous_const.sub continuous_id
  have hsP : Continuous sP := by dsimp only [sP]; simp only [shiftedSPlus_apply]; fun_prop
  have hrM : Continuous rM := by dsimp only [rM]; simp only [shiftedRMinus_apply]; fun_prop
  have hsM : Continuous sM := by dsimp only [sM]; simp only [shiftedSMinus_apply]; fun_prop
  have hsP1 : Continuous sP1 := by dsimp only [sP1]; simp only [shiftedSPlus_apply]; fun_prop
  have hdBar : Continuous dBarZ := by
    dsimp only [dBarZ]; simp only [marginalDBar_apply, thetaYMinus_apply, thetaPlus_apply]
    exact ((hsM.add (hνt.const_smul (cMinus - bMinus))).sub
      (hsP1.add (hν1.const_smul aPlus1))).const_smul (1 / marginalK cMinus aPlus1)
  have hWcont : ∀ k, Continuous (fun z ↦ marginalCompWeight πTar (fun k ↦ mTar k - z) SigTar
      aPlus aMinus bMinus K (sP z) (rM z) (dBarZ z) (νt - z) k) := fun k ↦ by
    let hmk : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ mTar k - z - dBarZ z
    let hhk : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦
      (sP z + aPlus • (νt - z)) + (rM z + (aMinus - bMinus) • (νt - z)) + bMinus • dBarZ z +
        (bMinus / K) • (Sk k)⁻¹.toEuclideanLin (hmk z)
    have hmk_c : Continuous hmk := (continuous_const.sub continuous_id).sub hdBar
    have hhk_c : Continuous hhk := (((hsP.add (hνt.const_smul aPlus)).add
      (hrM.add (hνt.const_smul (aMinus - bMinus)))).add (hdBar.const_smul bMinus)).add
      (((continuous_toEuclideanLin_aux'' (Sk k)⁻¹).comp hmk_c).const_smul (bMinus / K))
    have hW_eq : (fun z ↦ marginalCompWeight πTar (fun k ↦ mTar k - z) SigTar aPlus aMinus bMinus
        K (sP z) (rM z) (dBarZ z) (νt - z) k) = fun z ↦ ((πTar.weights k : ℝ) *
        (Sk k).det ^ (-(1 : ℝ) / 2) * (Mk k).det ^ (-(1 : ℝ) / 2)) *
        Real.exp ((1 / 2 : ℝ) * ⟪hhk z, (Mk k)⁻¹.toEuclideanLin (hhk z)⟫ -
          (1 / 2 : ℝ) * ⟪hmk z, (Sk k)⁻¹.toEuclideanLin (hmk z)⟫) := by
      ext z; simp only [marginalCompWeight_apply, hhk, hmk, Mk, Sk, marginalHk_apply,
        thetaPlus_apply, thetaXMinus_apply]
    rw [hW_eq]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((hhk_c.inner ((continuous_toEuclideanLin_aux'' (Mk k)⁻¹).comp hhk_c)).const_mul
          (1 / 2 : ℝ)).sub
        ((hmk_c.inner ((continuous_toEuclideanLin_aux'' (Sk k)⁻¹).comp hmk_c)).const_mul
          (1 / 2 : ℝ))))
  have hcont_cond : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      pCond q.1 q.2) := by
    have hfn : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ pCond q.1 q.2) = fun q ↦
        ∑ k, ((πTildeZ q.1).weights k : ℝ) * multivariateGaussianPDFReal
          ((shiftedCondMatrix aPlus aMinus bMinus K (SigTar k)
              lamPlus lamX lamY lamPlus1).toEuclideanLin q.1 +
            shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k))
          (Mk k)⁻¹ q.2 := by
      ext q; rw [hmix, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv)]
    rw [hfn]; refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ ?_
    · have hw : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ((πTildeZ q.1).weights k : ℝ))
          = fun q ↦ marginalCompWeight πTar (fun ℓ ↦ mTar ℓ - q.1) SigTar aPlus aMinus bMinus K
              (sP q.1) (rM q.1) (dBarZ q.1) (νt - q.1) k /
            ∑ ℓ, marginalCompWeight πTar (fun j ↦ mTar j - q.1) SigTar aPlus aMinus bMinus K
              (sP q.1) (rM q.1) (dBarZ q.1) (νt - q.1) ℓ := by
        ext q; rw [marginalNormSimplex_weights]
      rw [hw]; exact (hWcont k |>.comp continuous_fst).div
        ((continuous_finsetSum _ fun ℓ _ ↦ hWcont ℓ).comp continuous_fst) fun q ↦
          (marginalCompWeight_sum_pos πTar _ SigTar hSigTar aPlus aMinus bMinus K hK hM _ _ _ _).ne'
    · exact continuous_gaussianPDFReal_affine_aux''
        (((continuous_toEuclideanLin_aux'' _).comp continuous_fst).add continuous_const)
        continuous_snd _
  have hbound_cond : ∀ z x, 0 ≤ pCond z x ∧ pCond z x ≤ B := fun z x ↦
    ⟨by rw [hmix]; exact multivariateGaussianMixturePDFReal_nonneg _ _ _ _, by
      rw [hmix, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hw_le : ((πTildeZ z).weights k : ℝ) ≤ 1 := by
        rw [← StdSimplex.sum_coe_weights (πTildeZ z)]
        exact Finset.single_le_sum (fun ℓ _ ↦ NNReal.coe_nonneg ((πTildeZ z).weights ℓ))
          (Finset.mem_univ k)
      have hexp_le : multivariateGaussianPDFReal
          ((shiftedCondMatrix aPlus aMinus bMinus K (SigTar k)
            lamPlus lamX lamY lamPlus1).toEuclideanLin z +
            shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k))
          (Mk k)⁻¹ x ≤
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Mk k)⁻¹.det ^ (-(1 : ℝ) / 2) := by
        rw [multivariateGaussianPDFReal_def]; dsimp only
        refine mul_le_of_le_one_right (mul_nonneg (by positivity) (rpow_neg_half_nonneg_aux'' _)) ?_
        rw [Real.exp_le_one_iff,
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM k).det_pos.ne')]
        linarith [inner_toEuclideanLin_nonneg_aux'' (hM k).posSemidef (x -
          ((shiftedCondMatrix aPlus aMinus bMinus K (SigTar k)
            lamPlus lamX lamY lamPlus1).toEuclideanLin z +
            shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k)))]
      exact (mul_le_mul hw_le hexp_le (multivariateGaussianPDFReal_nonneg _ _ _)
        zero_le_one).trans_eq (one_mul _)⟩
  have hint_cond : ∀ z, ∫ x, pCond z x = 1 := fun z ↦ by
    simp_rw [hmix z]; exact integral_mixturePDFReal_aux'' _ _ (fun k ↦ (hM k).inv)
  have hpIn_cont : Continuous pIn := by
    rw [show pIn = fun z ↦ ∑ j, (πIn.weights j : ℝ) * multivariateGaussianPDFReal (mIn j) (SigIn j)
      z from funext (multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun j _ ↦ hSigIn j))]
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_gaussianPDFReal_affine_aux'' continuous_const
        continuous_id _)
  have hprod_int : Integrable (Function.uncurry fun z x ↦ pIn z * pCond z x)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun z x ↦ pIn z * pCond z x)
        (volume.prod volume) :=
      ((hpIn_cont.comp continuous_fst).mul hcont_cond).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun z ↦ (funext (hmix z) ▸ integrable_mixturePDFReal_aux'' _ _
      (fun k ↦ (hM k).inv)).const_mul (pIn z), ?_⟩
    have hnorm : (fun z ↦ ∫ x, ‖Function.uncurry (fun z x ↦ pIn z * pCond z x) (z, x)‖) = pIn := by
      ext z
      have hnn : (fun x ↦ ‖Function.uncurry (fun z x ↦ pIn z * pCond z x) (z, x)‖) =
          fun x ↦ pIn z * pCond z x := funext fun x ↦ Real.norm_of_nonneg (mul_nonneg
        (multivariateGaussianMixturePDFReal_nonneg _ _ _ _) (hbound_cond z x).1)
      rw [hnn, integral_const_mul, hint_cond z, mul_one]
    rw [hnorm]; exact integrable_mixturePDFReal_aux'' πIn mIn hSigIn
  refine ⟨fun x ↦ integral_nonneg fun z ↦ mul_nonneg
      (multivariateGaussianMixturePDFReal_nonneg _ _ _ _) (hbound_cond z x).1,
    hprod_int.integral_prod_right, fun x ↦ ?_, ?_⟩
  · have hj_int : ∀ j, Integrable (fun z ↦ (πIn.weights j : ℝ) *
        (multivariateGaussianPDFReal (mIn j) (SigIn j) z * pCond z x)) volume := fun j ↦ by
      have hmeas : AEStronglyMeasurable
          (fun z ↦ multivariateGaussianPDFReal (mIn j) (SigIn j) z * pCond z x) volume :=
        ((continuous_gaussianPDFReal_affine_aux'' continuous_const continuous_id (SigIn j)).mul
          (hcont_cond.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      refine ((integrable_gaussianPDFReal_aux'' (mIn j) (hSigIn j)).const_mul B |>.mono' hmeas
        (ae_of_all _ fun z ↦ ?_)).const_mul _
      rw [Real.norm_of_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
        (hbound_cond z x).1), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound_cond z x).2 (multivariateGaussianPDFReal_nonneg _ _ _)
    have hfun : (fun z ↦ pIn z * pCond z x) = fun z ↦ ∑ j, (πIn.weights j : ℝ) *
        (multivariateGaussianPDFReal (mIn j) (SigIn j) z * pCond z x) := by
      ext z; dsimp only [pIn]
      rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun j _ ↦ hSigIn j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [pMarginal]; rw [hfun, integral_finsetSum _ fun j _ ↦ hj_int j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  · dsimp only [pMarginal]; rw [← integral_integral_swap hprod_int]
    have hinner : (fun z ↦ ∫ x, pIn z * pCond z x) = pIn := by
      ext z; rw [integral_const_mul, hint_cond z, mul_one]
    rw [hinner]; exact integral_mixturePDFReal_aux'' πIn mIn hSigIn

/-- **Repaired Mixture-to-Mixture Marginal ($K = 1$ single Gaussian target)**: exact $J$-component
Gaussian mixture with means $A_0 m_j^{(\mathrm{in})} + c_0$ and covariances
$M_0^{-1} + A_0 \Sigma_j^{(\mathrm{in})} A_0^\top$. -/
theorem repaired_nonzeroIC_marginal_singleTarget
    {κ₁ ι : Type*} [Fintype κ₁] [Fintype ι] [DecidableEq ι]
    (πIn : StdSimplex ℝ≥0 κ₁) (mIn : κ₁ → EuclideanSpace ℝ ι) (SigIn : κ₁ → Matrix ι ι ℝ)
    (hSigIn : ∀ j, (SigIn j).PosDef) (πTar : StdSimplex ℝ≥0 (Fin 1))
    (mTar : Fin 1 → EuclideanSpace ℝ ι) (SigTar : Fin 1 → Matrix ι ι ℝ)
    (hSigTar : ∀ k, (SigTar k).PosDef) (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι)
    (ZPlus aMinus bMinus cMinus : ℝ) (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ)
    (sPlus1 : EuclideanSpace ℝ ι) (ZPlus1 : ℝ) (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus)
    (hZPlus1 : 0 < ZPlus1) (hK : 0 < marginalK cMinus aPlus1)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (SigTar k)).PosDef)
    (lamPlus lamX lamY lamPlus1 : ℝ) (νt ν1 : EuclideanSpace ℝ ι) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    let M₀ := marginalMk aPlus aMinus bMinus K (SigTar 0)
    let A₀ := shiftedCondMatrix aPlus aMinus bMinus K (SigTar 0) lamPlus lamX lamY lamPlus1
    let c₀ := shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar 0) (SigTar 0)
    let pIn := multivariateGaussianMixturePDFReal πIn mIn SigIn
    let pCond := shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus
      sMinus ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1
    (∀ j, (M₀⁻¹ + A₀ * SigIn j * A₀ᵀ).PosDef) ∧
      ∀ x, ∫ z, pIn z * pCond z x =
        multivariateGaussianMixturePDFReal πIn
          (fun j ↦ A₀.toEuclideanLin (mIn j) + c₀) (fun j ↦ M₀⁻¹ + A₀ * SigIn j * A₀ᵀ) x := by
  intro K dBar M₀ A₀ c₀ pIn pCond
  have hcov_pos : ∀ j, (M₀⁻¹ + A₀ * SigIn j * A₀ᵀ).PosDef := fun j ↦ by
    dsimp only [M₀, K]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.add_mul_posSemidef_mul_conjTranspose (hM 0).inv (hSigIn j).posSemidef A₀
  have hpCond_eq : ∀ z x, shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus
      cMinus rMinus sMinus ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x =
      multivariateGaussianPDFReal (A₀.toEuclideanLin z + c₀) M₀⁻¹ x := fun z x ↦
    shiftedCondMarginal_singleTarget_eq_aux πTar mTar SigTar hSigTar aPlus ZPlus aMinus bMinus
      cMinus ZMinus aPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 sPlus rMinus sMinus sPlus1 νt ν1
      z x hZPlus hZMinus hZPlus1 hK hM
  have hgen := repaired_nonzeroIC_marginal_general πIn mIn SigIn hSigIn πTar mTar SigTar hSigTar
    aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus ZMinus aPlus1 sPlus1 ZPlus1 hZPlus hZMinus
    hZPlus1 hK hM lamPlus lamX lamY lamPlus1 νt ν1
  refine ⟨hcov_pos, fun x ↦ ?_⟩
  have hsum := hgen.2.2.1 x; dsimp only at hsum; dsimp only [pIn, pCond] at hsum ⊢
  rw [hsum]; simp_rw [hpCond_eq]
  rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun j _ ↦ hcov_pos j)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_multivariateGaussian_linear_conv (hSigIn j) (hM 0).inv A₀ (mIn j) c₀ x]

/-- **Repaired Exact $J \times K$ Mixture Closure (arbitrary $J, K \ge 1$)**: under the three
Chapman-Kolmogorov compatibility identities (`hQuad`, `hLin0`, `hLinShift`), the conditional mixture
weights equal $\pi^{(\mathrm{tar})}$ independently of $z$ and the marginal density is the exact
$J \times K$ Gaussian mixture with means $A_k m_j^{(\mathrm{in})} + c_k$ and covariances
$M_k^{-1} + A_k \Sigma_j^{(\mathrm{in})} A_k^\top$. -/
theorem repaired_nonzeroIC_marginal_exact_mixture
    {κ₁ κ ι : Type*} [Fintype κ₁] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (πIn : StdSimplex ℝ≥0 κ₁) (mIn : κ₁ → EuclideanSpace ℝ ι) (SigIn : κ₁ → Matrix ι ι ℝ)
    (hSigIn : ∀ j, (SigIn j).PosDef) (πTar : StdSimplex ℝ≥0 κ) (mTar : κ → EuclideanSpace ℝ ι)
    (SigTar : κ → Matrix ι ι ℝ) (hSigTar : ∀ k, (SigTar k).PosDef)
    (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus aMinus bMinus cMinus : ℝ)
    (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ) (sPlus1 : EuclideanSpace ℝ ι)
    (ZPlus1 : ℝ) (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus) (hZPlus1 : 0 < ZPlus1)
    (hK : 0 < marginalK cMinus aPlus1) (hb : bMinus ≠ 0)
    (lamPlus lamX lamY lamPlus1 : ℝ) (νt ν1 : EuclideanSpace ℝ ι)
    (hQuad : aPlus + aMinus - bMinus ^ 2 / marginalK cMinus aPlus1 = 0)
    (hLin0 : thetaPlus sPlus aPlus νt + thetaXMinus rMinus aMinus bMinus νt +
      bMinus • marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 = 0)
    (hLinShift : lamPlus + lamX + bMinus * ((lamY - lamPlus1) / marginalK cMinus aPlus1) = 0) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    let Mk := fun k ↦ marginalMk aPlus aMinus bMinus K (SigTar k)
    let Ak := fun k ↦ shiftedCondMatrix aPlus aMinus bMinus K (SigTar k) lamPlus lamX lamY lamPlus1
    let ck := fun k ↦
      shiftedCondOffset aPlus aMinus bMinus K sPlus rMinus dBar νt (mTar k) (SigTar k)
    let pIn := multivariateGaussianMixturePDFReal πIn mIn SigIn
    let pCond := shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus
      sMinus ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1
    (∀ k, (Mk k).PosDef) ∧ (∀ j k, ((Mk k)⁻¹ + Ak k * SigIn j * (Ak k)ᵀ).PosDef) ∧
      ∀ x, ∫ z, pIn z * pCond z x =
        multivariateGaussianMixturePDFReal (productSimplex πIn πTar)
          (fun p ↦ (Ak p.2).toEuclideanLin (mIn p.1) + ck p.2)
          (fun p ↦ (Mk p.2)⁻¹ + Ak p.2 * SigIn p.1 * (Ak p.2)ᵀ) x := by
  intro K dBar Mk Ak ck pIn pCond
  let Sk := fun k ↦ marginalSk (SigTar k) K
  have hKne : K ≠ 0 := hK.ne'
  have hSk_pos : ∀ k, (Sk k).PosDef := fun k ↦ by
    dsimp only [Sk]; rw [marginalSk_apply]
    exact (hSigTar k).add (Matrix.PosDef.one.smul (inv_pos.mpr hK))
  have hα_pos : 0 < (bMinus / K) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hb hKne)
  have hMk_eq : ∀ k, Mk k = (bMinus / K) ^ 2 • (Sk k)⁻¹ := fun k ↦ by
    dsimp only [Mk]; rw [marginalMk_apply, hQuad, zero_smul, zero_add]
  have hM : ∀ k, (Mk k).PosDef := fun k ↦ by rw [hMk_eq k]; exact (hSk_pos k).inv.smul hα_pos
  have hMk_inv : ∀ k, (Mk k)⁻¹ = (K / bMinus) ^ 2 • Sk k := fun k ↦ by
    rw [hMk_eq k]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (bMinus / K) ^ 2 * (K / bMinus) ^ 2 = 1 by field_simp [hb, hKne], one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hSk_pos k).det_pos.ne')]
  let sP := fun z ↦ shiftedSPlus sPlus aPlus lamPlus z
  let rM := fun z ↦ shiftedRMinus rMinus aMinus bMinus lamX z
  let sM := fun z ↦ shiftedSMinus sMinus cMinus bMinus lamY z
  let sP1 := fun z ↦ shiftedSPlus sPlus1 aPlus1 lamPlus1 z
  let dBarZ := fun z ↦ marginalDBar bMinus cMinus (sM z) aPlus1 (sP1 z) (νt - z) (ν1 - z)
  let δ := (lamY - lamPlus1) / K
  have hdBar_eq : ∀ z, dBarZ z = dBar - δ • z := fun z ↦ by
    dsimp only [dBarZ, dBar, sM, sP1]
    simp only [marginalDBar_apply, thetaYMinus_apply, thetaPlus_apply,
      shiftedSMinus_apply, shiftedSPlus_apply]
    have h1 : sMinus + (cMinus - bMinus - lamY) • z + (cMinus - bMinus) • (νt - z) -
        (sPlus1 + (aPlus1 - lamPlus1) • z + aPlus1 • (ν1 - z)) =
        (sMinus + (cMinus - bMinus) • νt - (sPlus1 + aPlus1 • ν1)) -
          (lamY - lamPlus1) • z := by module
    rw [h1, smul_sub, smul_smul, one_div_mul_eq_div]
  have hhk_z : ∀ z k,
      marginalHk aPlus aMinus bMinus K (sP z) (rM z) (dBarZ z) (νt - z) (mTar k - z) (SigTar k) =
        (bMinus / K) • (Sk k)⁻¹.toEuclideanLin (mTar k - z - dBarZ z) := fun z k ↦ by
    rw [marginalHk_apply]
    have hlin : thetaPlus (sP z) aPlus (νt - z) + thetaXMinus (rM z) aMinus bMinus (νt - z) +
        bMinus • dBarZ z = 0 := by
      have hid : thetaPlus (sP z) aPlus (νt - z) + thetaXMinus (rM z) aMinus bMinus (νt - z) +
          bMinus • dBarZ z =
          (thetaPlus sPlus aPlus νt + thetaXMinus rMinus aMinus bMinus νt + bMinus • dBar) -
            (lamPlus + lamX + bMinus * δ) • z := by
        rw [hdBar_eq z]; simp only [thetaPlus_apply, thetaXMinus_apply, shiftedSPlus_apply,
          shiftedRMinus_apply, sP, rM]; module
      rw [hid, hLin0, hLinShift, zero_smul, sub_zero]
    rw [hlin, zero_add]
  let Cdet : ℝ := (((bMinus / K) ^ 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2)
  have hCdet_pos : 0 < Cdet := Real.rpow_pos_of_pos (pow_pos hα_pos _) _
  have hW_eq : ∀ z k, marginalCompWeight πTar (fun k ↦ mTar k - z) SigTar aPlus aMinus bMinus K
      (sP z) (rM z) (dBarZ z) (νt - z) k = (πTar.weights k : ℝ) * Cdet := fun z k ↦ by
    let mz := mTar k - z - dBarZ z
    have hmul : (Mk k)⁻¹ * (Sk k)⁻¹ = (K / bMinus) ^ 2 • (1 : Matrix ι ι ℝ) := by
      rw [hMk_inv k, Matrix.smul_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hSk_pos k).det_pos.ne')]
    have hMkinv_hk : (Mk k)⁻¹.toEuclideanLin
        (marginalHk aPlus aMinus bMinus K (sP z) (rM z) (dBarZ z) (νt - z) (mTar k - z)
          (SigTar k)) = (K / bMinus) • mz := by
      rw [hhk_z z k, map_smul, ← toEuclideanLin_mul_aux'', hmul,
        map_smul (Matrix.toEuclideanLin (𝕜 := ℝ) (n := ι)), LinearMap.smul_apply,
        toEuclideanLin_one_aux'', smul_smul,
        show (bMinus / K) * (K / bMinus) ^ 2 = K / bMinus by field_simp [hb, hKne]]
    have hexp0 : (1 / 2 : ℝ) * ⟪marginalHk aPlus aMinus bMinus K (sP z) (rM z) (dBarZ z) (νt - z)
        (mTar k - z) (SigTar k), (Mk k)⁻¹.toEuclideanLin (marginalHk aPlus aMinus bMinus K (sP z)
          (rM z) (dBarZ z) (νt - z) (mTar k - z) (SigTar k))⟫ -
        (1 / 2 : ℝ) * ⟪mz, (Sk k)⁻¹.toEuclideanLin mz⟫ = 0 := by
      rw [hMkinv_hk, hhk_z z k, real_inner_smul_left, real_inner_smul_right,
        show (bMinus / K) * ((K / bMinus) * ⟪(Sk k)⁻¹.toEuclideanLin mz, mz⟫) =
          1 * ⟪mz, (Sk k)⁻¹.toEuclideanLin mz⟫ by rw [real_inner_comm]; field_simp [hb, hKne]]
      ring
    have hdet_eq : (Sk k).det ^ (-(1 : ℝ) / 2) * (Mk k).det ^ (-(1 : ℝ) / 2) = Cdet := by
      rw [hMk_eq k, Matrix.det_smul,
        Real.mul_rpow (pow_nonneg hα_pos.le _) (hSk_pos k).inv.det_pos.le,
        inv_det_rpow_neg_half_aux'' (hSk_pos k)]
      have hSkc : (Sk k).det ^ (-(1 : ℝ) / 2) * (Sk k).det ^ ((1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (hSk_pos k).det_pos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by norm_num,
          Real.rpow_zero]
      linear_combination Cdet * hSkc
    rw [marginalCompWeight_apply]; change _ * (Sk k).det ^ _ * (Mk k).det ^ _ * Real.exp _ = _
    rw [show (1 / 2 : ℝ) * ⟪_, (Mk k)⁻¹.toEuclideanLin _⟫ -
        (1 / 2 : ℝ) * ⟪mz, (Sk k)⁻¹.toEuclideanLin mz⟫ = 0 from hexp0, Real.exp_zero, mul_one,
      mul_assoc (πTar.weights k : ℝ), hdet_eq]
  have hpi_eq : ∀ z k, ((marginalNormSimplex πTar (fun k ↦ mTar k - z) SigTar hSigTar aPlus aMinus
      bMinus K hK hM (sP z) (rM z) (dBarZ z) (νt - z)).weights k : ℝ) = (πTar.weights k : ℝ) :=
    fun z k ↦ by
      rw [marginalNormSimplex_weights]; simp_rw [hW_eq z]
      rw [← Finset.sum_mul, StdSimplex.sum_coe_weights πTar, one_mul,
        mul_div_cancel_right₀ _ hCdet_pos.ne']
  have hcov_pos : ∀ j k, ((Mk k)⁻¹ + Ak k * SigIn j * (Ak k)ᵀ).PosDef := fun j k ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.add_mul_posSemidef_mul_conjTranspose (hM k).inv (hSigIn j).posSemidef (Ak k)
  have hgen := repaired_nonzeroIC_marginal_general πIn mIn SigIn hSigIn πTar mTar SigTar hSigTar
    aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus ZMinus aPlus1 sPlus1 ZPlus1 hZPlus hZMinus
    hZPlus1 hK hM lamPlus lamX lamY lamPlus1 νt ν1
  refine ⟨hM, hcov_pos, fun x ↦ ?_⟩
  have hsum := hgen.2.2.1 x; dsimp only at hsum; dsimp only [pIn, pCond] at hsum ⊢
  rw [hsum]
  have hcond_split : ∀ z, shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus
      cMinus rMinus sMinus ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x =
      ∑ k, (πTar.weights k : ℝ) *
        multivariateGaussianPDFReal ((Ak k).toEuclideanLin z + ck k) (Mk k)⁻¹ x := fun z ↦ by
    rw [shiftedCondMarginal_eq_mixture_aux πTar mTar SigTar hSigTar aPlus ZPlus aMinus bMinus cMinus
        ZMinus aPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 sPlus rMinus sMinus sPlus1 νt ν1 z x
        hZPlus hZMinus hZPlus1 hK hM,
      multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hpi_eq z k]
  have hterm_int : ∀ j k, Integrable (fun z ↦ (πTar.weights k : ℝ) *
      (multivariateGaussianPDFReal (mIn j) (SigIn j) z *
        multivariateGaussianPDFReal ((Ak k).toEuclideanLin z + ck k) (Mk k)⁻¹ x)) volume :=
    fun j k ↦ by
      let Ck : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Mk k)⁻¹.det ^ (-(1 : ℝ) / 2)
      have hmeas : AEStronglyMeasurable (fun z ↦ multivariateGaussianPDFReal (mIn j) (SigIn j) z *
          multivariateGaussianPDFReal ((Ak k).toEuclideanLin z + ck k) (Mk k)⁻¹ x) volume :=
        ((continuous_gaussianPDFReal_affine_aux'' continuous_const continuous_id (SigIn j)).mul
          (continuous_gaussianPDFReal_affine_aux''
            ((continuous_toEuclideanLin_aux'' (Ak k)).add continuous_const)
            continuous_const (Mk k)⁻¹)).aestronglyMeasurable
      refine ((integrable_gaussianPDFReal_aux'' (mIn j) (hSigIn j)).const_mul Ck |>.mono' hmeas
        (ae_of_all _ fun z ↦ ?_)).const_mul _
      have hle : multivariateGaussianPDFReal ((Ak k).toEuclideanLin z + ck k) (Mk k)⁻¹ x ≤ Ck := by
        rw [multivariateGaussianPDFReal_def]; dsimp only
        refine mul_le_of_le_one_right (mul_nonneg (by positivity) (rpow_neg_half_nonneg_aux'' _)) ?_
        rw [Real.exp_le_one_iff,
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hM k).det_pos.ne')]
        linarith [inner_toEuclideanLin_nonneg_aux'' (hM k).posSemidef
          (x - ((Ak k).toEuclideanLin z + ck k))]
      rw [Real.norm_of_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
        (multivariateGaussianPDFReal_nonneg _ _ _)), mul_comm Ck]
      exact mul_le_mul_of_nonneg_left hle (multivariateGaussianPDFReal_nonneg _ _ _)
  have hj_eval : ∀ j, (∫ z, multivariateGaussianPDFReal (mIn j) (SigIn j) z *
      shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus
        ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x) =
      ∑ k, (πTar.weights k : ℝ) * multivariateGaussianPDFReal
        ((Ak k).toEuclideanLin (mIn j) + ck k) ((Mk k)⁻¹ + Ak k * SigIn j * (Ak k)ᵀ) x :=
    fun j ↦ by
      have hfun : (fun z ↦ multivariateGaussianPDFReal (mIn j) (SigIn j) z *
          shiftedCondMarginal πTar mTar SigTar aPlus sPlus ZPlus aMinus bMinus cMinus rMinus sMinus
            ZMinus aPlus1 sPlus1 ZPlus1 lamPlus lamX lamY lamPlus1 νt ν1 z x) =
          fun z ↦ ∑ k, (πTar.weights k : ℝ) * (multivariateGaussianPDFReal (mIn j) (SigIn j) z *
            multivariateGaussianPDFReal ((Ak k).toEuclideanLin z + ck k) (Mk k)⁻¹ x) := by
        ext z; rw [hcond_split z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfun, integral_finsetSum _ fun k _ ↦ hterm_int j k]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul,
          integral_multivariateGaussian_linear_conv (hSigIn j) (hM k).inv (Ak k) (mIn j) (ck k) x]
  simp_rw [hj_eval, Finset.mul_sum]
  rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun p _ ↦ hcov_pos p.1 p.2),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [productSimplex_weights]; ring

/-- **PWC terminal Chapman-Kolmogorov verification**: on the terminal interval `(0, 1)` with
constant $\beta > 0$ and guidance $\nu$, the closed-form PWC Green coefficients and shift
propagators satisfy $K_t > 0$, $b_t^{(-)} \neq 0$, and all three mixture-closure compatibility
identities (`hQuad`, `hLin0`, `hLinShift`). -/
theorem pwc_chapman_kolmogorov_terminal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ν : E) :
    let aPlus := pwcAPlus β 0 0 t; let aPlus1 := pwcAPlus β 0 0 1
    let aMinus := pwcAMinusTerminal β t; let bMinus := pwcBMinusTerminal β t
    let cMinus := pwcCMinusTerminal β t; let K := marginalK cMinus aPlus1
    let lamPlus := lambdaPlus β 0 0 0 t; let lamPlus1 := lambdaPlus β 0 0 0 1
    let lamX := aMinus - bMinus; let lamY := cMinus - bMinus
    let dBar := marginalDBar bMinus cMinus 0 aPlus1 0 ν ν
    0 < K ∧ bMinus ≠ 0 ∧ aPlus + aMinus - bMinus ^ 2 / K = 0 ∧
      thetaPlus 0 aPlus ν + thetaXMinus 0 aMinus bMinus ν + bMinus • dBar = 0 ∧
      lamPlus + lamX + bMinus * ((lamY - lamPlus1) / K) = 0 := by
  intro aPlus aPlus1 aMinus bMinus cMinus K lamPlus lamPlus1 lamX lamY dBar
  set ω := Real.sqrt β
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hβ
  have hω2 : ω ^ 2 = β := Real.sq_sqrt hβ.le
  have hs_t : 0 < Real.sinh (ω * t) := Real.sinh_pos_iff.mpr (mul_pos hω_pos ht.1)
  have hs_1t : 0 < Real.sinh (ω * (1 - t)) :=
    Real.sinh_pos_iff.mpr (mul_pos hω_pos (sub_pos.mpr ht.2))
  have hs_1 : 0 < Real.sinh ω := Real.sinh_pos_iff.mpr hω_pos
  have hadd : Real.sinh ω =
      Real.sinh (ω * t) * Real.cosh (ω * (1 - t)) +
        Real.cosh (ω * t) * Real.sinh (ω * (1 - t)) := by
    rw [← Real.sinh_add]; congr 1; ring
  have hsub : Real.sinh (ω * t) =
      Real.sinh ω * Real.cosh (ω * (1 - t)) -
        Real.cosh ω * Real.sinh (ω * (1 - t)) := by
    rw [← Real.sinh_sub]; congr 1; ring
  have hK_eq : K = ω * Real.sinh (ω * t) / (Real.sinh (ω * (1 - t)) * Real.sinh ω) := by
    dsimp only [K, cMinus, aPlus1]
    rw [marginalK_apply, pwcCMinusTerminal_apply, pwcAPlus_apply, show Real.sqrt β = ω from rfl]
    simp only [sub_zero, add_zero, mul_one]
    rw [div_sub_div _ _ hs_1t.ne' hs_1.ne',
      show ω * Real.cosh (ω * (1 - t)) * Real.sinh ω -
          Real.sinh (ω * (1 - t)) * (ω * Real.cosh ω) =
          ω * (Real.sinh ω * Real.cosh (ω * (1 - t)) -
            Real.cosh ω * Real.sinh (ω * (1 - t))) by ring, ← hsub]
  have hK_pos : 0 < K := by rw [hK_eq]; positivity
  have hb_ne : bMinus ≠ 0 := by
    dsimp only [bMinus]; rw [pwcBMinusTerminal_apply]; positivity
  have hQuad : aPlus + aMinus - bMinus ^ 2 / K = 0 := by
    dsimp only [aPlus, aMinus, bMinus]
    rw [pwcAPlus_apply, pwcAMinusTerminal_apply, pwcBMinusTerminal_apply,
      show Real.sqrt β = ω from rfl, hK_eq]
    simp only [sub_zero, add_zero]
    rw [div_add_div _ _ hs_t.ne' hs_1t.ne',
      show (ω / Real.sinh (ω * (1 - t))) ^ 2 /
          (ω * Real.sinh (ω * t) / (Real.sinh (ω * (1 - t)) * Real.sinh ω)) =
          ω * Real.sinh ω / (Real.sinh (ω * t) * Real.sinh (ω * (1 - t))) by
        field_simp [hω_pos.ne', hs_t.ne', hs_1t.ne', hs_1.ne'],
      div_sub_div_same,
      show ω * Real.cosh (ω * t) * Real.sinh (ω * (1 - t)) +
          Real.sinh (ω * t) * (ω * Real.cosh (ω * (1 - t))) - ω * Real.sinh ω =
          ω * ((Real.sinh (ω * t) * Real.cosh (ω * (1 - t)) +
            Real.cosh (ω * t) * Real.sinh (ω * (1 - t))) - Real.sinh ω) by ring,
      ← hadd, sub_self, mul_zero, zero_div]
  have hLin0 : thetaPlus 0 aPlus ν + thetaXMinus 0 aMinus bMinus ν + bMinus • dBar = 0 := by
    have hdBar_eq : dBar = ((K - bMinus) / K) • ν := by
      dsimp only [dBar]; rw [marginalDBar_apply, thetaYMinus_apply, thetaPlus_apply, zero_add,
        zero_add, ← sub_smul, show cMinus - bMinus - aPlus1 = K - bMinus by
          rw [show K = cMinus - aPlus1 from marginalK_apply cMinus aPlus1]; ring,
        smul_smul, one_div_mul_eq_div]
    rw [hdBar_eq, thetaPlus_apply, thetaXMinus_apply, zero_add, zero_add, smul_smul,
      ← add_smul, ← add_smul, show aPlus + (aMinus - bMinus) + bMinus * ((K - bMinus) / K) =
        aPlus + aMinus - bMinus ^ 2 / K by field_simp [hK_pos.ne']; ring, hQuad, zero_smul]
  have hlam : lamPlus = aPlus - ω / Real.sinh (ω * t) ∧
      lamPlus1 = aPlus1 - ω / Real.sinh ω := by
    constructor <;> {
      dsimp only [lamPlus, lamPlus1, aPlus, aPlus1]
      rw [lambdaPlus_apply, pwcThetaPlus_apply, pwcAPlus_apply, show Real.sqrt β = ω from rfl,
        ← hω2]
      simp only [sub_zero, add_zero, mul_one, Real.sinh_zero, zero_div, Real.cosh_zero, smul_eq_mul]
      field_simp; ring }
  have hLinShift : lamPlus + lamX + bMinus * ((lamY - lamPlus1) / K) = 0 := by
    rw [hlam.1, hlam.2]; dsimp only [lamX, lamY]
    have hcK : cMinus - aPlus1 = K := (marginalK_apply cMinus aPlus1).symm
    have hsplit : aPlus - ω / Real.sinh (ω * t) + (aMinus - bMinus) +
        bMinus * ((cMinus - bMinus - (aPlus1 - ω / Real.sinh ω)) / K) =
        (aPlus + aMinus - bMinus ^ 2 / K) +
          ω * (bMinus / (K * Real.sinh ω) - 1 / Real.sinh (ω * t)) := by
      rw [show cMinus - bMinus - (aPlus1 - ω / Real.sinh ω) = (K - bMinus) + ω / Real.sinh ω by
        rw [← hcK]; ring]
      field_simp [hK_pos.ne', hs_1.ne']; ring
    rw [hsplit, hQuad, zero_add,
      show bMinus / (K * Real.sinh ω) - 1 / Real.sinh (ω * t) = 0 by
        dsimp only [bMinus]; rw [pwcBMinusTerminal_apply, show Real.sqrt β = ω from rfl, hK_eq]
        field_simp [hω_pos.ne', hs_1.ne', hs_1t.ne', hs_t.ne']; ring,
      mul_zero]
  exact ⟨hK_pos, hb_ne, hQuad, hLin0, hLinShift⟩

/-- **Formalized counterexample (mixture-to-mixture covariance/mean)**: in the 1D Brownian bridge
($\beta = 0$, $t = 1/2$) from $\mathcal{N}(1, 1)$ to $\mathcal{N}(0, 1)$, the true marginal is
$\mathcal{N}(1/2, 3/4)$ whereas `SI:eq:m-tilde` gives mean $1/8$ and
`SI:eq:p-star-mixture-to-mixture` gives variance $2$. -/
theorem erratum4b_brownian_bridge_counterexample :
    let πIn : StdSimplex ℝ≥0 (Fin 1) := StdSimplex.single 0
    let mIn : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let SigIn : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let πTar : StdSimplex ℝ≥0 (Fin 1) := StdSimplex.single 0
    let mTar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let SigTar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K := marginalK 2 1; let M₀ := marginalMk 2 2 2 K (SigTar 0)
    let Λ₀ := paperLambdaJ (SigIn 0) 2 1
    let hTilde₀ := paperHjkTilde
      (marginalHk 2 2 2 K 0 0 (marginalDBar 2 2 0 1 0 0 0) 0 (mTar 0) (SigTar 0))
      Λ₀ (SigIn 0) (mIn 0) (mTar 0) 0 0 1
    let pIn := multivariateGaussianMixturePDFReal πIn mIn SigIn
    let pCond := shiftedCondMarginal πTar mTar SigTar 2 0 1 2 2 2 0 0 1 1 0 1 0 0 0 0 0 0
    (∀ z x, pCond z x = multivariateGaussianPDFReal ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • 1) x) ∧
    (∀ x, ∫ z, pIn z * pCond z x =
      multivariateGaussianPDFReal (WithLp.toLp 2 ![(1 / 2 : ℝ)]) ((3 / 4 : ℝ) • 1) x) ∧
    paperMjkMean M₀ Λ₀ hTilde₀ = WithLp.toLp 2 ![(1 / 8 : ℝ)] ∧
    paperMjkMean M₀ Λ₀ hTilde₀ ≠ WithLp.toLp 2 ![(1 / 2 : ℝ)] ∧
    paperMarginalCov (SigTar 0) K = (2 : ℝ) • 1 ∧
    paperMarginalCov (SigTar 0) K ≠ (3 / 4 : ℝ) • 1 ∧
    multivariateGaussianPDFReal (WithLp.toLp 2 ![(1 / 2 : ℝ)]) ((3 / 4 : ℝ) • 1)
        (WithLp.toLp 2 ![(1 / 2 : ℝ)]) ≠
      multivariateGaussianPDFReal (paperMjkMean M₀ Λ₀ hTilde₀) (paperMarginalCov (SigTar 0) K)
        (WithLp.toLp 2 ![(1 / 2 : ℝ)]) := by
  intro πIn mIn SigIn πTar mTar SigTar K M₀ Λ₀ hTilde₀ pIn pCond
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let vhalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℝ)]
  have hK : K = 1 := by norm_num [K, marginalK_apply]
  have hKpos : 0 < marginalK 2 1 := by change 0 < K; rw [hK]; norm_num
  have hS₀ : marginalSk (SigTar 0) K = (2 : ℝ) • I₁ := by
    rw [marginalSk_apply, hK, inv_one, one_smul, ← two_smul ℝ I₁]
  have hS₀_inv : (marginalSk (SigTar 0) K)⁻¹ = (1 / 2 : ℝ) • I₁ := by
    rw [hS₀, smul_one_inv_aux'' (by norm_num), one_div]
  have hM₀ : M₀ = (2 : ℝ) • I₁ := by
    dsimp only [M₀]; rw [marginalMk_apply, hS₀_inv, hK]
    norm_num [sub_self, zero_smul, zero_add, smul_smul]
  have hM₀_pos : ∀ k, (marginalMk 2 2 2 (marginalK 2 1) (SigTar k)).PosDef := fun k ↦ by
    fin_cases k; change M₀.PosDef; rw [hM₀]; exact Matrix.PosDef.one.smul (by norm_num)
  have hM₀_inv : M₀⁻¹ = (1 / 2 : ℝ) • I₁ := by rw [hM₀, smul_one_inv_aux'' (by norm_num), one_div]
  have hA₀ : shiftedCondMatrix 2 2 2 K (SigTar 0) 0 0 0 0 = (1 / 2 : ℝ) • I₁ := by
    rw [shiftedCondMatrix]; change I₁ - M₀⁻¹ * _ = _
    rw [hM₀_inv, hS₀_inv, hK]; norm_num; ext i j; fin_cases i; fin_cases j; norm_num
  have hc₀ : shiftedCondOffset 2 2 2 K 0 0 (marginalDBar 2 2 0 1 0 0 0) 0 (mTar 0) (SigTar 0) = 0 :=
    by simp [shiftedCondOffset, marginalHk_apply, marginalDBar_apply, mTar]
  have hcond : ∀ z x, pCond z x = multivariateGaussianPDFReal ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • I₁)
      x := fun z x ↦ by
    dsimp only [pCond]
    rw [shiftedCondMarginal_singleTarget_eq_aux πTar mTar SigTar (fun _ ↦ Matrix.PosDef.one)
      2 1 2 2 2 1 1 1 0 0 0 0 0 0 0 0 0 0 z x one_pos one_pos one_pos hKpos hM₀_pos]
    change multivariateGaussianPDFReal
      ((shiftedCondMatrix 2 2 2 K (SigTar 0) 0 0 0 0).toEuclideanLin z +
        shiftedCondOffset 2 2 2 K 0 0 (marginalDBar 2 2 0 1 0 0 0) 0 (mTar 0) (SigTar 0))
      M₀⁻¹ x = _
    rw [hA₀, hc₀, add_zero, map_smul, LinearMap.smul_apply, toEuclideanLin_one_aux'', hM₀_inv]
  have hmarg : ∀ x, ∫ z, pIn z * pCond z x =
      multivariateGaussianPDFReal vhalf ((3 / 4 : ℝ) • I₁) x := fun x ↦ by
    have hsingle := repaired_nonzeroIC_marginal_singleTarget πIn mIn SigIn
      (fun _ ↦ Matrix.PosDef.one) πTar mTar SigTar (fun _ ↦ Matrix.PosDef.one)
      2 0 1 2 2 2 0 0 1 1 0 1 one_pos one_pos one_pos hKpos hM₀_pos 0 0 0 0 0 0
    rw [show ∫ z, pIn z * pCond z x = _ from hsingle.2 x,
      multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun j _ ↦ hsingle.1 j),
      Fin.sum_univ_one, StdSimplex.weights_apply_eq_one, NNReal.coe_one, one_mul]
    change multivariateGaussianPDFReal
      ((shiftedCondMatrix 2 2 2 K (SigTar 0) 0 0 0 0).toEuclideanLin (mIn 0) +
        shiftedCondOffset 2 2 2 K 0 0 (marginalDBar 2 2 0 1 0 0 0) 0 (mTar 0) (SigTar 0))
      (M₀⁻¹ + shiftedCondMatrix 2 2 2 K (SigTar 0) 0 0 0 0 * SigIn 0 *
        (shiftedCondMatrix 2 2 2 K (SigTar 0) 0 0 0 0)ᵀ) x = _
    rw [hA₀, hc₀, hM₀_inv, add_zero, map_smul, LinearMap.smul_apply, toEuclideanLin_one_aux'',
      show (1 / 2 : ℝ) • mIn 0 = vhalf by ext i; fin_cases i; simp [mIn, vhalf],
      show (1 / 2 : ℝ) • I₁ + ((1 / 2 : ℝ) • I₁) * SigIn 0 * ((1 / 2 : ℝ) • I₁)ᵀ =
        (3 / 4 : ℝ) • I₁ by ext i j; fin_cases i; fin_cases j; simp [SigIn, I₁]; norm_num]
  have hΛ : Λ₀ = (2 : ℝ) • I₁ := by
    dsimp only [Λ₀]; rw [paperLambdaJ_apply]; simp only [SigIn, inv_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul, ← two_smul ℝ I₁]
  have hmPaper : paperMjkMean M₀ Λ₀ hTilde₀ = WithLp.toLp 2 ![(1 / 8 : ℝ)] := by
    have hh0 : marginalHk 2 2 2 K 0 0 (marginalDBar 2 2 0 1 0 0 0) 0 (mTar 0) (SigTar 0) = 0 := by
      simp [marginalHk_apply, marginalDBar_apply, mTar]
    have hM4 : (paperMjkTilde M₀ Λ₀)⁻¹ = (1 / 4 : ℝ) • I₁ := by
      rw [paperMjkTilde_apply, hM₀, hΛ, ← add_smul, show (2 : ℝ) + 2 = 4 by norm_num,
        smul_one_inv_aux'' (by norm_num), one_div]
    dsimp only [paperMjkMean, hTilde₀]; rw [hM4, paperHjkTilde_apply, hh0, zero_add, hΛ,
      smul_one_inv_aux'' (by norm_num), one_div]
    ext i; fin_cases i; simp [mIn, SigIn, mTar, map_smul]; norm_num
  have hcovPaper : paperMarginalCov (SigTar 0) K = (2 : ℝ) • I₁ := by
    rw [paperMarginalCov_apply, hS₀]
  have hm_ne : paperMjkMean M₀ Λ₀ hTilde₀ ≠ vhalf := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hmPaper] at h0; norm_num [vhalf] at h0
  have hcov_ne : paperMarginalCov (SigTar 0) K ≠ (3 / 4 : ℝ) • I₁ := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    rw [hcovPaper] at h0; norm_num [I₁] at h0
  have hpdf_ne : multivariateGaussianPDFReal vhalf ((3 / 4 : ℝ) • I₁) vhalf ≠
      multivariateGaussianPDFReal (paperMjkMean M₀ Λ₀ hTilde₀) (paperMarginalCov (SigTar 0) K)
        vhalf := by
    rw [hmPaper, hcovPaper, multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only
    simp only [sub_self, inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one,
      Matrix.det_smul, Fintype.card_fin, pow_one, Nat.cast_one]
    have hI1 : I₁.det = 1 := Matrix.det_one
    rw [hI1, mul_one, mul_one]
    have hexp_le : Real.exp (-⟪vhalf - WithLp.toLp 2 ![(1 / 8 : ℝ)],
        ((2 : ℝ) • I₁)⁻¹.toEuclideanLin (vhalf - WithLp.toLp 2 ![(1 / 8 : ℝ)])⟫ / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [inner_toEuclideanLin_nonneg_aux''
        ((Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 2)).inv.posSemidef
        (vhalf - WithLp.toLp 2 ![(1 / 8 : ℝ)])]
    have hpow : (2 : ℝ) ^ (-(1 : ℝ) / 2) < (3 / 4 : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
    have h2pi_pos : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
    exact ne_of_gt (lt_of_le_of_lt (mul_le_of_le_one_right
        (mul_nonneg h2pi_pos.le (Real.rpow_nonneg (by norm_num) _)) hexp_le)
      (mul_lt_mul_of_pos_left hpow h2pi_pos))
  exact ⟨hcond, hmarg, hmPaper, hm_ne, hcovPaper, hcov_ne, hpdf_ne⟩

end MixtureToMixture

section DemandResponseWitness

/-- Joint non-vacuity witness on the 2-zone spatial AR(1) Demand-Response setting
(`eq:score`, `eq:ar1-cov`, `prop:gm-score`, `prop:marginal`) under terminal PWC coefficients
($\beta = 1$, $t = 1 / 2$). -/
theorem gmScore_demandResponse_ar1_witness :
    let π : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm ![(3 / 5 : ℝ≥0), 2 / 5]
        nonneg _ := bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let m : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]]
    let Sig : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![ar1CovMatrix 2 (1 / 25) (1 / 2), ar1CovMatrix 2 (9 / 100) (1 / 2)]
    let aPlus := pwcAPlus 1 0 0 (1 / 2); let aPlus1 := pwcAPlus 1 0 0 1
    let aMinus := pwcAMinusTerminal 1 (1 / 2); let bMinus := pwcBMinusTerminal 1 (1 / 2)
    let cMinus := pwcCMinusTerminal 1 (1 / 2)
    let rMinus : EuclideanSpace ℝ (Fin 2) := 0; let sMinus : EuclideanSpace ℝ (Fin 2) := 0
    let sPlus : EuclideanSpace ℝ (Fin 2) := 0; let sPlus1 : EuclideanSpace ℝ (Fin 2) := 0
    let νt : EuclideanSpace ℝ (Fin 2) := 0
    let ν1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ), 3 / 5]
    let K := gmProbePrecision cMinus aPlus1
    ∃ (hSig : ∀ k, (Sig k).PosDef) (hK : 0 < marginalK cMinus aPlus1)
      (hM : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (Sig k)).PosDef),
      0 < K ∧ (∀ k, (gmCompPostCovariance (Sig k) K).PosDef) ∧
      (∀ x, sotScore (multivariateGaussianMixturePDFReal π m Sig)
          (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus 1 νt)
          (greenPlusGaussian aPlus1 sPlus1 1 ν1) x =
        gmScoreFormula π m Sig aMinus bMinus cMinus rMinus aPlus1 νt
          (gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x) x) ∧
      let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
      let πTilde := marginalNormSimplex π m Sig hSig aPlus aMinus bMinus
        (marginalK cMinus aPlus1) hK hM sPlus rMinus dBar νt
      let pUnnorm := fun x ↦ greenPlusGaussian aPlus sPlus 1 νt x *
        sotPsi (multivariateGaussianMixturePDFReal π m Sig)
          (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus 1 νt)
          (greenPlusGaussian aPlus1 sPlus1 1 ν1) x
      0 < ∫ y, pUnnorm y ∧ ∀ x, pUnnorm x / ∫ y, pUnnorm y =
        multivariateGaussianMixturePDFReal πTilde
          (fun k ↦ Matrix.toEuclideanLin (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1)
            (Sig k))⁻¹ (marginalHk aPlus aMinus bMinus (marginalK cMinus aPlus1) sPlus rMinus
              dBar νt (m k) (Sig k)))
          (fun k ↦ (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (Sig k))⁻¹) x := by
  intro π m Sig aPlus aPlus1 aMinus bMinus cMinus rMinus sMinus sPlus sPlus1 νt ν1 K
  have hSig : ∀ k, (Sig k).PosDef := fun k ↦ by
    fin_cases k <;> exact ar1CovMatrix_posDef 2 (by norm_num) (by norm_num)
  have hsh1 : Real.sinh 1 = 2 * Real.sinh (1 / 2) * Real.cosh (1 / 2) := by
    simpa [mul_comm, mul_assoc] using Real.sinh_two_mul (1 / 2)
  have hch1 : Real.cosh 1 = Real.cosh (1 / 2) ^ 2 + Real.sinh (1 / 2) ^ 2 := by
    simpa using Real.cosh_two_mul (1 / 2)
  have hcs : Real.cosh (1 / 2) ^ 2 - Real.sinh (1 / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (1 / 2)
  have hKeq : K = 1 / (2 * Real.sinh (1 / 2) * Real.cosh (1 / 2)) := by
    dsimp only [K, cMinus, aPlus1]; rw [gmProbePrecision_apply]
    simp only [pwcCMinusTerminal_apply, pwcAPlus_apply, Real.sqrt_one, one_mul, mul_one, sub_zero,
      add_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [hch1, hsh1]; field_simp; linear_combination hcs
  have hKpos : 0 < K := by rw [hKeq]; positivity
  have hKmPos : 0 < marginalK cMinus aPlus1 := by
    rw [marginalK_apply, ← gmProbePrecision_apply]; exact hKpos
  have hbpos : 0 < bMinus := by
    dsimp only [bMinus]; rw [pwcBMinusTerminal_apply, Real.sqrt_one]; norm_num
  have hquad0 : aPlus + aMinus - bMinus ^ 2 / K = 0 := by
    dsimp only [aPlus, aMinus, bMinus]
    simp only [pwcAPlus_apply, pwcAMinusTerminal_apply, pwcBMinusTerminal_apply, Real.sqrt_one,
      one_mul, sub_zero, add_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    rw [hKeq]; field_simp; ring
  have hMpos : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (Sig k)).PosDef :=
    fun k ↦ by
      rw [marginalMk_apply, show marginalK cMinus aPlus1 = K by
        rw [marginalK_apply, ← gmProbePrecision_apply], marginalSk_apply, hquad0, zero_smul,
        zero_add]
      exact ((hSig k).add (Matrix.PosDef.one.smul (inv_pos.mpr hKpos))).inv.smul
        (sq_pos_of_pos (div_pos hbpos hKpos))
  refine ⟨hSig, hKmPos, hMpos, hKpos, fun k ↦ gmCompPostCovariance_posDef (hSig k) hKpos,
    fun x ↦ sotScore_gaussianMixture_eq π m Sig hSig aMinus bMinus cMinus rMinus sMinus 1 aPlus1
      sPlus1 1 one_pos one_pos hKpos hbpos.ne' νt ν1 x, ?_⟩
  exact prop_marginal_normalized_mixture π m Sig hSig aPlus sPlus 1 aMinus bMinus cMinus rMinus
    sMinus 1 aPlus1 sPlus1 1 one_pos one_pos one_pos hKmPos hMpos νt ν1

end DemandResponseWitness

end Papers.arxiv_2605_00007
