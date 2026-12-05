module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Monotonicity
public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wasserstein Gradient Flows and Variational Divergences

Continuous-space normalization invariance, Euclidean continuity-equation integration by parts,
steepest-descent WGF optimality, and first variations / $\alpha \uparrow 1$ limits of KL and
Rényi $\alpha$-divergences under standard Lean axioms on `EuclideanSpace ℝ (Fin D)`.

## Main declarations

* **Normalization and score invariance**:
  * `Papers.arxiv_2610_02081.partitionFunction`, `Papers.arxiv_2610_02081.normalizedDensity`,
    `Papers.arxiv_2610_02081.partitionFunction_pos`,
    `Papers.arxiv_2610_02081.isProbDensity_normalizedDensity`.
  * `Papers.arxiv_2610_02081.scoreField`,
    `Papers.arxiv_2610_02081.scoreField_eq_inv_smul_eucGrad`,
    `Papers.arxiv_2610_02081.scoreField_div_const`,
    `Papers.arxiv_2610_02081.scoreField_normalizedDensity`.
* **Continuity equation, Euclidean integration by parts, and WGF steepest descent**:
  * `Papers.arxiv_2610_02081.integral_eucPartial_eq_zero_of_integrable`,
    `Papers.arxiv_2610_02081.integral_eucDiv_eq_zero_of_integrable`,
    `Papers.arxiv_2610_02081.integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable`,
    `Papers.arxiv_2610_02081.integral_mul_neg_eucDiv_eq_inner_eucGrad_of_hasCompactSupport`,
    `Papers.arxiv_2610_02081.energy_deriv_eq_integral_inner_eucGrad`.
  * `Papers.arxiv_2610_02081.wgfVelocityField`,
    `Papers.arxiv_2610_02081.wgfVelocityField_dissipation_eq`,
    `Papers.arxiv_2610_02081.wgfVelocityField_dissipation_nonpos`,
    `Papers.arxiv_2610_02081.wgfVelocityField_steepest_descent`,
    `Papers.arxiv_2610_02081.hasDerivAt_wgf_time_reparam`.
* **Variational derivatives of KL and Rényi $\alpha$-divergences**:
  * `Papers.arxiv_2610_02081.klFunctional`, `Papers.arxiv_2610_02081.klVariationalDeriv`,
    `Papers.arxiv_2610_02081.wgfKLVelocity`,
    `Papers.arxiv_2610_02081.hasDerivAt_klFunctional_perturbation_add_one`,
    `Papers.arxiv_2610_02081.hasDerivAt_klFunctional_perturbation`,
    `Papers.arxiv_2610_02081.wgfVelocityField_klVariationalDeriv`,
    `Papers.arxiv_2610_02081.wgfKLVelocity_normalizedDensity`.
  * `Papers.arxiv_2610_02081.alphaDivergenceFunctional`,
    `Papers.arxiv_2610_02081.alphaVariationalDeriv`,
    `Papers.arxiv_2610_02081.wgfAlphaVelocity`,
    `Papers.arxiv_2610_02081.alphaDivergenceFunctional_nonneg`,
    `Papers.arxiv_2610_02081.alphaDivergenceFunctional_sub_eq`,
    `Papers.arxiv_2610_02081.hasDerivAt_alphaDivergenceFunctional_perturbation`,
    `Papers.arxiv_2610_02081.wgfVelocityField_alphaVariationalDeriv_expanded`,
    `Papers.arxiv_2610_02081.wgfVelocityField_alphaVariationalDeriv`,
    `Papers.arxiv_2610_02081.tendsto_wgfAlphaVelocity_nhdsLT_one`,
    `Papers.arxiv_2610_02081.tendsto_alphaDivergenceFunctional_nhdsLT_one`.

## Source correspondence

`neurips_2026.tex`:
* `\label{sec:intro}` (line 145) & `\label{app:KL-Renyi}` (lines 781--787): normalization and
  score invariance.
* `\label{sec:WGF-sampler}` (`\label{eq:dEdt}`, lines 161--192): continuity equation,
  integration by parts,
  steepest-descent optimality, and time reparametrization.
* `\label{app:KL-Renyi}` (lines 689--780): variational derivatives, WGF velocity fields, and
  $\alpha \uparrow 1$ limits for KL and $\alpha$-divergences.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_02081

/-! ### 1. Normalization and Score Invariance -/

section NormalizationAndScore

variable {D : ℕ}

/-- Normalization constant $\mathcal{Z} = \int_{\mathbb{R}^D} \tilde{\nu}(x)\,\mathrm{d}x$ of an
unnormalized density on `EuclideanSpace ℝ (Fin D)`. -/
def partitionFunction (νTilde : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∫ x, νTilde x

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def (νTilde : EuclideanSpace ℝ (Fin D) → ℝ) :
    partitionFunction νTilde = ∫ x, νTilde x := rfl

/-- Evaluation formula for `partitionFunction`. -/
@[simp, grind =]
theorem partitionFunction_apply (νTilde : EuclideanSpace ℝ (Fin D) → ℝ) :
    partitionFunction νTilde = ∫ x, νTilde x := rfl

/-- Normalized target density $\nu(x) = \tilde{\nu}(x) / \mathcal{Z}$ associated with an
unnormalized density $\tilde{\nu}$ on `EuclideanSpace ℝ (Fin D)`. -/
def normalizedDensity (νTilde : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  νTilde x / partitionFunction νTilde

/-- Definitional unfolding of `normalizedDensity`. -/
theorem normalizedDensity_def (νTilde : EuclideanSpace ℝ (Fin D) → ℝ) :
    normalizedDensity νTilde = fun x ↦ νTilde x / partitionFunction νTilde := rfl

/-- Pointwise evaluation of `normalizedDensity`. -/
@[simp, grind =]
theorem normalizedDensity_apply (νTilde : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    normalizedDensity νTilde x = νTilde x / partitionFunction νTilde := rfl

/-- Strict positivity of `partitionFunction νTilde` for any continuous, strictly positive,
integrable unnormalized density on `EuclideanSpace ℝ (Fin D)`. -/
theorem partitionFunction_pos {νTilde : EuclideanSpace ℝ (Fin D) → ℝ}
    (hcont : Continuous νTilde) (hint : Integrable νTilde volume)
    (hpos : ∀ x, 0 < νTilde x) :
    0 < partitionFunction νTilde := by
  rw [partitionFunction_def]
  exact ProbabilityTheory.integral_pos_of_continuous_pos hcont hpos hint

/-- When $\tilde{\nu}$ is almost everywhere nonnegative, Lebesgue integrable, and has strictly
positive partition function, `normalizedDensity νTilde` is a Lebesgue probability density. -/
theorem isProbDensity_normalizedDensity {νTilde : EuclideanSpace ℝ (Fin D) → ℝ}
    (hnn : ∀ᵐ x ∂volume, 0 ≤ νTilde x) (hint : Integrable νTilde volume)
    (hZ : 0 < partitionFunction νTilde) :
    InformationTheory.IsProbDensity volume (normalizedDensity νTilde) := by
  rw [InformationTheory.isProbDensity_iff]
  refine ⟨hint.aemeasurable.div_const _, ?_, hint.div_const _, ?_⟩
  · filter_upwards [hnn] with x hx
    exact div_nonneg hx hZ.le
  · simp_rw [normalizedDensity_apply]
    rw [integral_div, ← partitionFunction_def, div_self hZ.ne']

/-- Score vector field $\nabla_x \log \nu(x)$ of a density $\nu$ on `EuclideanSpace ℝ (Fin D)`. -/
def scoreField (ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ProbabilityTheory.eucGrad (fun y ↦ Real.log (ν y)) x

/-- Definitional unfolding of `scoreField`. -/
theorem scoreField_def (ν : EuclideanSpace ℝ (Fin D) → ℝ) :
    scoreField ν = fun x ↦ ProbabilityTheory.eucGrad (fun y ↦ Real.log (ν y)) x := rfl

/-- Pointwise evaluation of `scoreField`. -/
@[simp, grind =]
theorem scoreField_apply (ν : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    scoreField ν x = ProbabilityTheory.eucGrad (fun y ↦ Real.log (ν y)) x := rfl

/-- Chain-rule formula $\nabla_x \log \nu(x) = \nu(x)^{-1} \nabla_x \nu(x)$ at any point where
$\nu(x) > 0$ and $\nu$ is differentiable. -/
theorem scoreField_eq_inv_smul_eucGrad {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hpos : 0 < ν x) (hdiff : DifferentiableAt ℝ ν x) :
    scoreField ν x = (ν x)⁻¹ • ProbabilityTheory.eucGrad ν x := by
  rw [scoreField_apply,
    ProbabilityTheory.eucGrad_comp_scalar (Real.differentiableAt_log hpos.ne') hdiff,
    Real.deriv_log]

private lemma eucGrad_sub_local {u v : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ProbabilityTheory.eucGrad (fun y ↦ u y - v y) x =
      ProbabilityTheory.eucGrad u x - ProbabilityTheory.eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad]
  change fderiv ℝ (u - v) x w = _
  rw [(hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv, sub_apply,
    inner_sub_left, ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad]

private lemma eucGrad_const_mul_local {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    ProbabilityTheory.eucGrad (fun y ↦ c * u y) x = c • ProbabilityTheory.eucGrad u x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad, (hu.hasFDerivAt.const_mul c).fderiv,
    smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
    ProbabilityTheory.inner_eucGrad]

private lemma eucGrad_mul_local {u v : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ProbabilityTheory.eucGrad (fun y ↦ u y * v y) x =
      v x • ProbabilityTheory.eucGrad u x + u x • ProbabilityTheory.eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad]
  change fderiv ℝ (u * v) x w = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, ProbabilityTheory.inner_eucGrad]
  ring

private lemma eucGrad_eq_zero_iff_fderiv_eq_zero {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} :
    ProbabilityTheory.eucGrad u x = 0 ↔ fderiv ℝ u x = 0 := by
  constructor
  · intro h
    ext v
    rw [← ProbabilityTheory.inner_eucGrad, h, inner_zero_left, zero_apply]
  · intro h
    apply ext_inner_right ℝ; intro v
    rw [ProbabilityTheory.inner_eucGrad, h, zero_apply, inner_zero_left]

/-- Dividing a positive differentiable density by a positive constant $Z$ leaves its score vector
field unchanged: $\nabla_x \log (\tilde{\nu}(x) / Z) = \nabla_x \log \tilde{\nu}(x)$. -/
theorem scoreField_div_const {νTilde : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} {Z : ℝ}
    (hpos : 0 < νTilde x) (hdiff : DifferentiableAt ℝ νTilde x) (hZ : 0 < Z) :
    scoreField (fun y ↦ νTilde y / Z) x = scoreField νTilde x := by
  have hdiv_pos : 0 < νTilde x / Z := div_pos hpos hZ
  have hfun : (fun y ↦ νTilde y / Z) = fun y ↦ Z⁻¹ * νTilde y := by ext y; ring
  have hdiv_diff : DifferentiableAt ℝ (fun y ↦ νTilde y / Z) x := by
    rw [hfun]; exact hdiff.const_mul Z⁻¹
  rw [scoreField_eq_inv_smul_eucGrad hdiv_pos hdiv_diff,
    scoreField_eq_inv_smul_eucGrad hpos hdiff]
  have hgrad : ProbabilityTheory.eucGrad (fun y ↦ νTilde y / Z) x =
      Z⁻¹ • ProbabilityTheory.eucGrad νTilde x := by
    rw [hfun, eucGrad_const_mul_local Z⁻¹ hdiff]
  rw [hgrad, smul_smul, inv_div]
  congr 1
  field_simp [hpos.ne', hZ.ne']

/-- Normalization invariance of the score field:
$\nabla_x \log \nu(x) = \nabla_x \log \tilde{\nu}(x)$ for $\nu = \tilde{\nu} / \mathcal{Z}$. -/
theorem scoreField_normalizedDensity {νTilde : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hpos : 0 < νTilde x) (hdiff : DifferentiableAt ℝ νTilde x)
    (hZ : 0 < partitionFunction νTilde) :
    scoreField (normalizedDensity νTilde) x = scoreField νTilde x := by
  rw [normalizedDensity_def]
  exact scoreField_div_const hpos hdiff hZ

end NormalizationAndScore

/-! ### 2. Continuity Equation, Euclidean Integration by Parts, and WGF Velocity -/

section ContinuityAndWGF

variable {D : ℕ}

private lemma toLp_insertNth_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (z : Fin n → ℝ) (t : ℝ) :
    WithLp.toLp 2 (i.insertNth t z) =
      WithLp.toLp 2 (i.insertNth 0 z) + t • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  induction j using Fin.succAboveCases i with
  | x => simp
  | p k =>
    simp [PiLp.add_apply, PiLp.smul_apply, Fin.succAbove_ne]

/-- Coordinate partial-derivative vanishing identity on `EuclideanSpace ℝ (Fin D)`: if `u` is
differentiable everywhere and both `u` and `eucPartial i u` are Lebesgue integrable on
$\mathbb{R}^D$, then $\int_{\mathbb{R}^D} \partial_i u(x)\,\mathrm{d}x = 0$. -/
theorem integral_eucPartial_eq_zero_of_integrable {u : EuclideanSpace ℝ (Fin D) → ℝ} (i : Fin D)
    (hu_diff : Differentiable ℝ u) (hu_int : Integrable u volume)
    (hdu_int : Integrable (ProbabilityTheory.eucPartial i u) volume) :
    ∫ x, ProbabilityTheory.eucPartial i u x = 0 := by
  rcases D with _ | n
  · exact Fin.elim0 i
  · let e1 := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
    let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    let e : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := e2.trans e1.symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
        (PiLp.volume_preserving_toLp (Fin (n + 1)))
    have he_apply : ∀ p : ℝ × (Fin n → ℝ), e p = WithLp.toLp 2 (i.insertNth p.1 p.2) :=
      fun _ ↦ rfl
    have hu_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ u (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hu_int
    have hdu_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        ProbabilityTheory.eucPartial i u (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hdu_int
    rw [← hmp.integral_comp e.measurableEmbedding, integral_prod_symm _ hdu_prod]
    have hslice_der : ∀ (z : Fin n → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ u (e (s, z)))
          (ProbabilityTheory.eucPartial i u (e (t, z))) t := fun z t ↦ by
      let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (i.insertNth 0 z)
      have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x₀
      have hcomp :=
        (hu_diff (x₀ + t • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hlin
      have hpath : (fun s : ℝ ↦ u (e (s, z))) =
          fun s : ℝ ↦ u (x₀ + s • EuclideanSpace.single i (1 : ℝ)) := by
        ext s; dsimp [x₀]; rw [he_apply, toLp_insertNth_eq_add_smul]
      rw [hpath, he_apply, toLp_insertNth_eq_add_smul, ProbabilityTheory.eucPartial_apply]
      exact hcomp
    have hae_zero : ∀ᵐ z : Fin n → ℝ ∂volume,
        ∫ t : ℝ, ProbabilityTheory.eucPartial i u (e (t, z)) = 0 := by
      filter_upwards [hu_prod.prod_left_ae, hdu_prod.prod_left_ae] with z hz_u hz_du
      exact integral_eq_zero_of_hasDerivAt_of_integrable (hslice_der z) hz_du hz_u
    rw [integral_congr_ae hae_zero, integral_zero]

/-- Whole-space divergence theorem on `EuclideanSpace ℝ (Fin D)` under coordinate integrability:
if every coordinate of `F` is differentiable and both `x ↦ F x i` and `eucPartial i (F · i)` are
Lebesgue integrable, then $\int_{\mathbb{R}^D} \mathrm{div}\,F(x)\,\mathrm{d}x = 0$. -/
theorem integral_eucDiv_eq_zero_of_integrable
    {F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hF_diff : ∀ i : Fin D, Differentiable ℝ (fun x ↦ F x i))
    (hF_int : ∀ i : Fin D, Integrable (fun x ↦ F x i) volume)
    (hdF_int : ∀ i : Fin D,
      Integrable (ProbabilityTheory.eucPartial i (fun x ↦ F x i)) volume) :
    ∫ x, ProbabilityTheory.eucDiv F x = 0 := by
  simp_rw [ProbabilityTheory.eucDiv_apply]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hdF_int i)]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_eucPartial_eq_zero_of_integrable i (hF_diff i) (hF_int i) (hdF_int i)

/-- Euclidean divergence integration by parts on `EuclideanSpace ℝ (Fin D)` under whole-space
integrability (including Gaussian and confining densities without compact support):
$\int \varphi(x) (-\nabla \cdot J(x))\,\mathrm{d}x
= \int \langle J(x), \nabla \varphi(x) \rangle\,\mathrm{d}x$. -/
theorem integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {J : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hφ_diff : Differentiable ℝ φ)
    (hJ_diff : ∀ i : Fin D, Differentiable ℝ (fun x ↦ J x i))
    (hprod_int : ∀ i : Fin D, Integrable (fun x ↦ φ x * J x i) volume)
    (hgrad_int : ∀ i : Fin D,
      Integrable (fun x ↦ ProbabilityTheory.eucPartial i φ x * J x i) volume)
    (hdiv_int : ∀ i : Fin D,
      Integrable (fun x ↦ φ x * ProbabilityTheory.eucPartial i (fun y ↦ J y i) x) volume) :
    ∫ x, φ x * (-ProbabilityTheory.eucDiv J x) =
      ∫ x, ⟪J x, ProbabilityTheory.eucGrad φ x⟫ := by
  have hsum_zero : ∀ i : Fin D,
      ∫ x, (ProbabilityTheory.eucPartial i φ x * J x i +
        φ x * ProbabilityTheory.eucPartial i (fun y ↦ J y i) x) = 0 := fun i ↦ by
    have hpt : (fun x ↦ ProbabilityTheory.eucPartial i φ x * J x i +
          φ x * ProbabilityTheory.eucPartial i (fun y ↦ J y i) x) =
        ProbabilityTheory.eucPartial i (fun y ↦ φ y * J y i) := by
      ext x
      exact (ProbabilityTheory.eucPartial_mul i (hφ_diff x) (hJ_diff i x)).symm
    have hd_int : Integrable (ProbabilityTheory.eucPartial i (fun y ↦ φ y * J y i)) volume := by
      rw [← hpt]
      exact (hgrad_int i).add (hdiv_int i)
    rw [hpt]
    exact integral_eucPartial_eq_zero_of_integrable i (hφ_diff.mul (hJ_diff i))
      (hprod_int i) hd_int
  have hlhs : (fun x ↦ φ x * (-ProbabilityTheory.eucDiv J x)) =
      fun x ↦ ∑ i : Fin D, -(φ x * ProbabilityTheory.eucPartial i (fun y ↦ J y i) x) := by
    ext x
    rw [ProbabilityTheory.eucDiv_apply, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have hrhs : (fun x ↦ ⟪J x, ProbabilityTheory.eucGrad φ x⟫) =
      fun x ↦ ∑ i : Fin D, ProbabilityTheory.eucPartial i φ x * J x i := by
    ext x
    rw [real_inner_comm, ProbabilityTheory.inner_eucGrad_eq_sum]
  rw [hlhs, hrhs,
    integral_finsetSum Finset.univ
      (f := fun i x ↦ -(φ x * ProbabilityTheory.eucPartial i (fun y ↦ J y i) x))
      (fun i _ ↦ (hdiv_int i).neg),
    integral_finsetSum Finset.univ
      (f := fun i x ↦ ProbabilityTheory.eucPartial i φ x * J x i)
      (fun i _ ↦ hgrad_int i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hsum_zero i
  rw [integral_add (hgrad_int i) (hdiv_int i)] at hi
  rw [integral_neg]
  linarith

/-- Euclidean divergence integration by parts on `EuclideanSpace ℝ (Fin D)` when $\varphi \in C^1$
has compact support and $J \in C^1$:
$\int \varphi(x) (-\nabla \cdot J(x))\,\mathrm{d}x
= \int \langle J(x), \nabla \varphi(x) \rangle\,\mathrm{d}x$. -/
theorem integral_mul_neg_eucDiv_eq_inner_eucGrad_of_hasCompactSupport
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {J : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hφ : ContDiff ℝ 1 φ) (hJ : ContDiff ℝ 1 J) (hsupp : HasCompactSupport φ) :
    ∫ x, φ x * (-ProbabilityTheory.eucDiv J x) =
      ∫ x, ⟪J x, ProbabilityTheory.eucGrad φ x⟫ := by
  have hJi : ∀ i : Fin D, ContDiff ℝ 1 (fun x ↦ J x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff.comp hJ
  refine integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable
    (hφ.differentiable one_ne_zero)
    (fun i ↦ (hJi i).differentiable one_ne_zero)
    (fun i ↦ (hφ.continuous.mul (hJi i).continuous).integrable_of_hasCompactSupport
      hsupp.mul_right)
    (fun i ↦ ?_)
    (fun i ↦ (hφ.continuous.mul
      (ProbabilityTheory.continuous_eucPartial (hJi i) i)).integrable_of_hasCompactSupport
      hsupp.mul_right)
  have hsupp_part : HasCompactSupport (ProbabilityTheory.eucPartial i φ) := by
    refine HasCompactSupport.mono (hsupp.fderiv (𝕜 := ℝ)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    rw [ProbabilityTheory.eucPartial_apply, h0, zero_apply]
  exact ((ProbabilityTheory.continuous_eucPartial hφ i).mul
    (hJi i).continuous).integrable_of_hasCompactSupport hsupp_part.mul_right

/-- Continuity-equation energy derivative identity: if $\frac{\mathrm{d}\mathcal{F}}{\mathrm{d}t}
= \int \delta\mathcal{F}(x) \partial_t \rho(x)\,\mathrm{d}x$ and
$\partial_t \rho = -\nabla \cdot (\rho v)$ with vanishing boundary flux (via integrable coordinate
products and partials), then
$\frac{\mathrm{d}\mathcal{F}}{\mathrm{d}t}
= \int \langle v(x), \nabla \delta\mathcal{F}(x) \rangle \rho(x)\,\mathrm{d}x$. -/
theorem energy_deriv_eq_integral_inner_eucGrad
    {F : ℝ → ℝ} {t : ℝ}
    {δF dρdt ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hF : HasDerivAt F (∫ x, δF x * dρdt x) t)
    (hcont_eq : ∀ x, dρdt x = -ProbabilityTheory.eucDiv (fun y ↦ ρ y • v y) x)
    (hδF_diff : Differentiable ℝ δF)
    (hflux_diff : ∀ i : Fin D, Differentiable ℝ (fun x ↦ ρ x * v x i))
    (hprod_int : ∀ i : Fin D, Integrable (fun x ↦ δF x * (ρ x * v x i)) volume)
    (hgrad_int : ∀ i : Fin D,
      Integrable (fun x ↦ ProbabilityTheory.eucPartial i δF x * (ρ x * v x i)) volume)
    (hdiv_int : ∀ i : Fin D,
      Integrable
        (fun x ↦ δF x * ProbabilityTheory.eucPartial i (fun y ↦ ρ y * v y i) x) volume) :
    HasDerivAt F (∫ x, ⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) t := by
  refine hF.congr_deriv ?_
  simp_rw [hcont_eq]
  have hflux_eq : ∀ i : Fin D, (fun x : EuclideanSpace ℝ (Fin D) ↦ (ρ x • v x) i) =
      fun x ↦ ρ x * v x i := fun i ↦ by ext x; simp [smul_eq_mul]
  have hibp := integral_mul_neg_eucDiv_eq_inner_eucGrad_of_integrable
    (φ := δF) (J := fun y ↦ ρ y • v y) hδF_diff
    (fun i ↦ by rw [hflux_eq i]; exact hflux_diff i)
    (fun i ↦ by
      have heq : (fun x ↦ δF x * (ρ x • v x) i) = fun x ↦ δF x * (ρ x * v x i) := by
        ext x; simp [smul_eq_mul]
      rw [heq]; exact hprod_int i)
    (fun i ↦ by
      have heq : (fun x ↦ ProbabilityTheory.eucPartial i δF x * (ρ x • v x) i) =
          fun x ↦ ProbabilityTheory.eucPartial i δF x * (ρ x * v x i) := by
        ext x; simp [smul_eq_mul]
      rw [heq]; exact hgrad_int i)
    (fun i ↦ by rw [hflux_eq i]; exact hdiv_int i)
  rw [hibp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [inner_smul_left, RCLike.conj_to_real, mul_comm]

/-- Wasserstein gradient flow velocity field $v_{\mathrm{WGF}}(x) = -\nabla_x \delta\mathcal{F}(x)$
associated with a first variation $\delta\mathcal{F}$ on `EuclideanSpace ℝ (Fin D)`. -/
def wgfVelocityField (δF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -ProbabilityTheory.eucGrad δF x

/-- Definitional unfolding of `wgfVelocityField`. -/
theorem wgfVelocityField_def (δF : EuclideanSpace ℝ (Fin D) → ℝ) :
    wgfVelocityField δF = fun x ↦ -ProbabilityTheory.eucGrad δF x := rfl

/-- Pointwise evaluation of `wgfVelocityField`. -/
@[simp, grind =]
theorem wgfVelocityField_apply (δF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    wgfVelocityField δF x = -ProbabilityTheory.eucGrad δF x := rfl

/-- Exact energy dissipation rate under `wgfVelocityField`:
$\int \langle v_{\mathrm{WGF}}(x), \nabla \delta\mathcal{F}(x) \rangle \rho(x)\,\mathrm{d}x
= -\int \|\nabla \delta\mathcal{F}(x)\|^2 \rho(x)\,\mathrm{d}x$. -/
theorem wgfVelocityField_dissipation_eq (δF ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    (∫ x, ⟪wgfVelocityField δF x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) =
      -∫ x, ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x := by
  have hpt : (fun x ↦ ⟪wgfVelocityField δF x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) =
      fun x ↦ -(‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) := by
    ext x
    rw [wgfVelocityField_apply, inner_neg_left, real_inner_self_eq_norm_sq, neg_mul]
  rw [hpt, integral_neg]

/-- Energy dissipation nonpositivity: for any nonnegative density $\rho \ge 0$, the rate of change
of $\mathcal{F}$ along `wgfVelocityField δF` is nonpositive. -/
theorem wgfVelocityField_dissipation_nonpos {δF ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) :
    (∫ x, ⟪wgfVelocityField δF x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) ≤ 0 := by
  rw [wgfVelocityField_dissipation_eq, neg_nonpos]
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hρ x)

/-- Cauchy--Schwarz steepest-descent optimality in $L^2(\rho)$: among all vector fields $v$ whose
$L^2(\rho)$ squared norm is at most $\int \|v_{\mathrm{WGF}}\|^2 \rho\,\mathrm{d}x$, the velocity
field `wgfVelocityField δF` achieves the minimal (most negative) energy derivative. -/
theorem wgfVelocityField_steepest_descent
    {δF ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hρ : ∀ x, 0 ≤ ρ x)
    (hv_int : Integrable (fun x ↦ ‖v x‖ ^ 2 * ρ x) volume)
    (hg_int : Integrable (fun x ↦ ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) volume)
    (hinner_int : Integrable
      (fun x ↦ ⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) volume)
    (hnorm_le : (∫ x, ‖v x‖ ^ 2 * ρ x) ≤ ∫ x, ‖wgfVelocityField δF x‖ ^ 2 * ρ x) :
    (∫ x, ⟪wgfVelocityField δF x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) ≤
      ∫ x, ⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x := by
  have hwgf_norm : (fun x ↦ ‖wgfVelocityField δF x‖ ^ 2 * ρ x) =
      fun x ↦ ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x := by
    ext x; simp [wgfVelocityField_apply]
  rw [hwgf_norm] at hnorm_le
  have hpoint : ∀ x,
      0 ≤ (‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) := fun x ↦ by
    have hsq : 0 ≤ ‖v x + ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x :=
      mul_nonneg (sq_nonneg _) (hρ x)
    rw [norm_add_sq_real] at hsq
    linarith
  have hint_nn : 0 ≤ ∫ x,
      ((‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x)) :=
    integral_nonneg hpoint
  have hsum_int : Integrable
      (fun x ↦ (‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x)) volume :=
    (hv_int.add hg_int).add (hinner_int.const_mul 2)
  have hlin : (∫ x,
      (‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x)) =
      (∫ x, ‖v x‖ ^ 2 * ρ x) + (∫ x, ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        2 * (∫ x, ⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) := by
    have h1 : (∫ x, (‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x)) =
        (∫ x, ‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) +
        ∫ x, 2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x) :=
      integral_add (hv_int.add hg_int) (hinner_int.const_mul 2)
    have h2 : (∫ x, ‖v x‖ ^ 2 * ρ x + ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x) =
        (∫ x, ‖v x‖ ^ 2 * ρ x) + ∫ x, ‖ProbabilityTheory.eucGrad δF x‖ ^ 2 * ρ x :=
      integral_add hv_int hg_int
    have h3 : (∫ x, 2 * (⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x)) =
        2 * ∫ x, ⟪v x, ProbabilityTheory.eucGrad δF x⟫ * ρ x :=
      integral_const_mul 2 _
    linarith
  rw [hlin] at hint_nn
  rw [wgfVelocityField_dissipation_eq]
  linarith

/-- Time-reparametrization invariance of deterministic WGF trajectories: if $s$ is a smooth clock
with $\dot{s}(t) = \beta(t)$ and $y(\tau)$ solves $\dot{y}(\tau) = v(\tau, y(\tau))$ at
$\tau = s(t)$, then $x(t) = y(s(t))$ solves $\dot{x}(t) = \beta(t)\,v(s(t), x(t))$. -/
theorem hasDerivAt_wgf_time_reparam
    {y : ℝ → EuclideanSpace ℝ (Fin D)} {s : ℝ → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {t βt : ℝ}
    (hy : HasDerivAt y (v (s t) (y (s t))) (s t))
    (hs : HasDerivAt s βt t) :
    HasDerivAt (y ∘ s) (βt • v (s t) ((y ∘ s) t)) t :=
  hy.scomp t hs

end ContinuityAndWGF

/-! ### 3. Variational Derivatives of KL and Rényi $\alpha$-Divergences -/

section VariationalDivergences

variable {D : ℕ}

/-- Kullback--Leibler divergence cost functional
$\mathcal{F}_{\mathrm{KL}}\{\rho\} = \mathrm{KL}(\rho \Vert \nu)
= \int_{\mathbb{R}^D} \rho(x) \log \frac{\rho(x)}{\nu(x)}\,\mathrm{d}x$ on
`EuclideanSpace ℝ (Fin D)`. -/
def klFunctional (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  InformationTheory.densityRelEntropy volume ρ ν

/-- Definitional unfolding of `klFunctional`. -/
theorem klFunctional_def (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    klFunctional ν ρ = InformationTheory.densityRelEntropy volume ρ ν := rfl

/-- Integral representation of `klFunctional`. -/
@[simp, grind =]
theorem klFunctional_apply (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    klFunctional ν ρ = ∫ x, ρ x * Real.log (ρ x / ν x) := by
  rw [klFunctional_def, InformationTheory.densityRelEntropy_def]

/-- First variational derivative $\frac{\delta \mathcal{F}_{\mathrm{KL}}}{\delta \rho}(x)
= \log \rho(x) - \log \nu(x)$ on the space of normalized probability densities. -/
def klVariationalDeriv (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.log (ρ x) - Real.log (ν x)

/-- Definitional unfolding of `klVariationalDeriv`. -/
theorem klVariationalDeriv_def (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    klVariationalDeriv ν ρ = fun x ↦ Real.log (ρ x) - Real.log (ν x) := rfl

/-- Pointwise evaluation of `klVariationalDeriv`. -/
@[simp, grind =]
theorem klVariationalDeriv_apply (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    klVariationalDeriv ν ρ x = Real.log (ρ x) - Real.log (ν x) := rfl

/-- Canonical KL Wasserstein gradient flow velocity field
$v_{\mathrm{WGF, KL}}(x) = \nabla_x \log \nu(x) - \nabla_x \log \rho(x)$. -/
def wgfKLVelocity (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  scoreField ν x - scoreField ρ x

/-- Definitional unfolding of `wgfKLVelocity`. -/
theorem wgfKLVelocity_def (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    wgfKLVelocity ν ρ = fun x ↦ scoreField ν x - scoreField ρ x := rfl

/-- Pointwise evaluation of `wgfKLVelocity`. -/
@[simp, grind =]
theorem wgfKLVelocity_apply (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    wgfKLVelocity ν ρ x = scoreField ν x - scoreField ρ x := rfl

private lemma exists_pos_radius_perturbation_pos
    {ρ η : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x, (1 / 2) * ρ x ≤ ρ x + ε * η x := by
  let K : Set (EuclideanSpace ℝ (Fin D)) := tsupport η
  have hK : IsCompact K := hη_supp
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun ε _ x ↦ ?_⟩
    have hη0 : η x = 0 := by
      by_contra hne
      have hxK : x ∈ K := subset_tsupport η (Function.mem_support.mpr hne)
      rw [hK_emp] at hxK
      exact hxK
    rw [hη0, mul_zero, add_zero]
    linarith [hρ_pos x]
  · obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hK_ne hρ_cont.continuousOn
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hη_cont.continuousOn
    let m : ℝ := ρ x₀
    have hm_pos : 0 < m := hρ_pos x₀
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨m / (2 * B), div_pos hm_pos (by positivity), fun ε hε x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · have hε_abs : |ε| < m / (2 * B) := by simpa [Real.dist_eq] using hε
      have hη_abs : |η x| ≤ B := (Real.norm_eq_abs _ ▸ hM x hxK).trans (le_max_left M 1)
      have hm_le : m ≤ ρ x := hx₀_min hxK
      have hprod : |ε * η x| ≤ (1 / 2) * m := by
        calc |ε * η x| = |ε| * |η x| := abs_mul ε (η x)
          _ ≤ (m / (2 * B)) * B := mul_le_mul hε_abs.le hη_abs (abs_nonneg _) (by positivity)
          _ = (1 / 2) * m := by field_simp [hB_pos.ne']
      have hneg := neg_le_of_abs_le hprod
      linarith
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxK
      rw [hη0, mul_zero, add_zero]
      linarith [hρ_pos x]

/-- Unconstrained first variation of `klFunctional`: for continuous strictly positive densities
$\rho, \nu > 0$ (with $\rho \log(\rho/\nu)$ integrable) and any continuous compactly supported
perturbation $\eta$,
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
\mathcal{F}_{\mathrm{KL}}\{\rho + \varepsilon \eta\}
= \int \left(\log \frac{\rho(x)}{\nu(x)} + 1\right) \eta(x)\,\mathrm{d}x$. -/
theorem hasDerivAt_klFunctional_perturbation_add_one
    {ν ρ η : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) volume)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) :
    HasDerivAt (fun ε : ℝ ↦ klFunctional ν (fun x ↦ ρ x + ε * η x))
      (∫ x, (Real.log (ρ x / ν x) + 1) * η x) 0 := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    exists_pos_radius_perturbation_pos hρ_cont hρ_pos hη_cont hη_supp
  let F : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun ε x ↦ (ρ x + ε * η x) * Real.log ((ρ x + ε * η x) / ν x)
  let F' : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun ε x ↦ (Real.log ((ρ x + ε * η x) / ν x) + 1) * η x
  let bound : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun x ↦ (|Real.log (ρ x / ν x)| + |Real.log ((2 * ρ x + δ * |η x|) / ν x)| +
      |Real.log ((1 / 2) * ρ x / ν x)| + 2) * |η x|
  have hbound_cont : Continuous bound := by
    have h1 : Continuous (fun x ↦ Real.log (ρ x / ν x)) :=
      (hρ_cont.div hν_cont fun x ↦ (hν_pos x).ne').log
        fun x ↦ (div_pos (hρ_pos x) (hν_pos x)).ne'
    have h2 : Continuous (fun x ↦ Real.log ((2 * ρ x + δ * |η x|) / ν x)) :=
      (((continuous_const.mul hρ_cont).add (continuous_const.mul hη_cont.abs)).div
        hν_cont fun x ↦ (hν_pos x).ne').log
        fun x ↦ (div_pos (add_pos_of_pos_of_nonneg (mul_pos two_pos (hρ_pos x))
          (mul_nonneg hδ_pos.le (abs_nonneg (η x)))) (hν_pos x)).ne'
    have h3 : Continuous (fun x ↦ Real.log ((1 / 2) * ρ x / ν x)) :=
      ((continuous_const.mul hρ_cont).div hν_cont fun x ↦ (hν_pos x).ne').log
        fun x ↦ (div_pos (mul_pos (by norm_num) (hρ_pos x)) (hν_pos x)).ne'
    exact (((h1.abs.add h2.abs).add h3.abs).add continuous_const).mul hη_cont.abs
  have hbound_supp : HasCompactSupport bound := by
    refine hη_supp.mono fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; dsimp [bound]; rw [h0, abs_zero, mul_zero]
  have hbound_int : Integrable bound volume :=
    hbound_cont.integrable_of_hasCompactSupport hbound_supp
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    refine Continuous.aestronglyMeasurable ?_
    have hpos_ε : ∀ x, 0 < ρ x + ε * η x := fun x ↦ by linarith [hρ_pos x, hδ_le ε hε x]
    exact (hρ_cont.add (continuous_const.mul hη_cont)).mul
      (((hρ_cont.add (continuous_const.mul hη_cont)).div hν_cont fun x ↦ (hν_pos x).ne').log
        fun x ↦ (div_pos (hpos_ε x) (hν_pos x)).ne')
  have hF0_int : Integrable (F 0) volume := by simpa [F] using hkl_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have hc : Continuous (F' 0) := by
      dsimp [F']
      simp_rw [zero_mul, add_zero]
      exact (((hρ_cont.div hν_cont fun x ↦ (hν_pos x).ne').log
        fun x ↦ (div_pos (hρ_pos x) (hν_pos x)).ne').add continuous_const).mul hη_cont
    exact hc.aestronglyMeasurable
  have hdiff : ∀ x (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) δ →
      HasDerivAt (fun s ↦ F s x) (F' ε x) ε := fun x ε hε ↦ by
    have hpos_ε : 0 < ρ x + ε * η x := by linarith [hρ_pos x, hδ_le ε hε x]
    have hlin : HasDerivAt (fun s : ℝ ↦ ρ x + s * η x) (η x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η x)).const_add (ρ x)
    have hquot : HasDerivAt (fun s : ℝ ↦ (ρ x + s * η x) / ν x) (η x / ν x) ε :=
      hlin.div_const (ν x)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((ρ x + s * η x) / ν x))
        ((η x / ν x) / ((ρ x + ε * η x) / ν x)) ε :=
      hquot.log (div_pos hpos_ε (hν_pos x)).ne'
    refine (hlin.mul hlog).congr_deriv ?_
    dsimp [F']
    have hνne : ν x ≠ 0 := (hν_pos x).ne'
    have hpos_ne : ρ x + ε * η x ≠ 0 := hpos_ε.ne'
    have hdiv_eq : (η x / ν x / ((ρ x + ε * η x) / ν x)) = η x / (ρ x + ε * η x) := by
      field_simp [hνne]
    rw [hdiv_eq, mul_div_cancel₀ _ hpos_ne]
    ring
  have hle_bound : ∀ x (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) δ → ‖F' ε x‖ ≤ bound x := fun x ε hε ↦ by
    change |(Real.log ((ρ x + ε * η x) / ν x) + 1) * η x| ≤ bound x
    dsimp [bound]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (η x))
    have hε_abs : |ε| < δ := by simpa [Real.dist_eq] using hε
    have hlo : (1 / 2) * ρ x / ν x ≤ (ρ x + ε * η x) / ν x :=
      div_le_div_of_nonneg_right (hδ_le ε hε x) (hν_pos x).le
    have hhi : (ρ x + ε * η x) / ν x ≤ (2 * ρ x + δ * |η x|) / ν x := by
      refine div_le_div_of_nonneg_right ?_ (hν_pos x).le
      have hprod : ε * η x ≤ δ * |η x| :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hε_abs.le (abs_nonneg _))
      linarith [hρ_pos x]
    have hlog_lo : Real.log ((1 / 2) * ρ x / ν x) ≤ Real.log ((ρ x + ε * η x) / ν x) :=
      Real.log_le_log (div_pos (by linarith [hρ_pos x]) (hν_pos x)) hlo
    have hlog_hi : Real.log ((ρ x + ε * η x) / ν x) ≤
        Real.log ((2 * ρ x + δ * |η x|) / ν x) :=
      Real.log_le_log (div_pos (by linarith [hρ_pos x, hδ_le ε hε x]) (hν_pos x)) hhi
    have habs_log : |Real.log ((ρ x + ε * η x) / ν x)| ≤
        |Real.log ((2 * ρ x + δ * |η x|) / ν x)| + |Real.log ((1 / 2) * ρ x / ν x)| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [neg_abs_le (Real.log ((1 / 2) * ρ x / ν x)),
          abs_nonneg (Real.log ((2 * ρ x + δ * |η x|) / ν x))]
      · linarith [le_abs_self (Real.log ((2 * ρ x + δ * |η x|) / ν x)),
          abs_nonneg (Real.log ((1 / 2) * ρ x / ν x))]
    calc |Real.log ((ρ x + ε * η x) / ν x) + 1|
        ≤ |Real.log ((ρ x + ε * η x) / ν x)| + |1| := abs_add_le _ _
      _ ≤ (|Real.log ((2 * ρ x + δ * |η x|) / ν x)| + |Real.log ((1 / 2) * ρ x / ν x)|) + 1 := by
          norm_num; linarith
      _ ≤ |Real.log (ρ x / ν x)| + |Real.log ((2 * ρ x + δ * |η x|) / ν x)| +
            |Real.log ((1 / 2) * ρ x / ν x)| + 2 := by
          linarith [abs_nonneg (Real.log (ρ x / ν x))]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF0_int hF'0_meas
    (ae_of_all _ hle_bound) hbound_int (ae_of_all _ hdiff)).2
  simpa [klFunctional_apply, F, F'] using hmain

/-- Mass-preserving first variation of `klFunctional`: along any continuous compactly supported
perturbation $\eta$ satisfying the normalization tangent condition $\int \eta(x)\,\mathrm{d}x = 0$,
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
\mathcal{F}_{\mathrm{KL}}\{\rho + \varepsilon \eta\}
= \int (\log \rho(x) - \log \nu(x))\,\eta(x)\,\mathrm{d}x$. -/
theorem hasDerivAt_klFunctional_perturbation
    {ν ρ η : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) volume)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_zero : ∫ x, η x = 0) :
    HasDerivAt (fun ε : ℝ ↦ klFunctional ν (fun x ↦ ρ x + ε * η x))
      (∫ x, klVariationalDeriv ν ρ x * η x) 0 := by
  refine (hasDerivAt_klFunctional_perturbation_add_one
    hν_cont hν_pos hρ_cont hρ_pos hkl_int hη_cont hη_supp).congr_deriv ?_
  have hlog_cont : Continuous (fun x ↦ Real.log (ρ x / ν x)) :=
    (hρ_cont.div hν_cont fun x ↦ (hν_pos x).ne').log
      fun x ↦ (div_pos (hρ_pos x) (hν_pos x)).ne'
  have hint_log : Integrable (fun x ↦ Real.log (ρ x / ν x) * η x) volume :=
    (hlog_cont.mul hη_cont).integrable_of_hasCompactSupport hη_supp.mul_left
  have hint_η : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport hη_supp
  have hsplit : (fun x ↦ (Real.log (ρ x / ν x) + 1) * η x) =
      fun x ↦ Real.log (ρ x / ν x) * η x + η x := by ext x; ring
  rw [hsplit, integral_add hint_log hint_η, hη_zero, add_zero]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [klVariationalDeriv_apply, Real.log_div (hρ_pos x).ne' (hν_pos x).ne']

/-- The WGF velocity field induced by `klVariationalDeriv ν ρ` coincides with `wgfKLVelocity ν ρ`
at any point where $\nu(x) > 0$, $\rho(x) > 0$, and both densities are differentiable. -/
theorem wgfVelocityField_klVariationalDeriv
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hν_pos : 0 < ν x) (hρ_pos : 0 < ρ x)
    (hν_diff : DifferentiableAt ℝ ν x) (hρ_diff : DifferentiableAt ℝ ρ x) :
    wgfVelocityField (klVariationalDeriv ν ρ) x = wgfKLVelocity ν ρ x := by
  have hd_ρ : DifferentiableAt ℝ (fun y ↦ Real.log (ρ y)) x :=
    (Real.differentiableAt_log hρ_pos.ne').comp x hρ_diff
  have hd_ν : DifferentiableAt ℝ (fun y ↦ Real.log (ν y)) x :=
    (Real.differentiableAt_log hν_pos.ne').comp x hν_diff
  rw [wgfVelocityField_apply, klVariationalDeriv_def, eucGrad_sub_local hd_ρ hd_ν,
    wgfKLVelocity_apply, scoreField_apply, scoreField_apply, neg_sub]

/-- Normalization invariance of `wgfKLVelocity`: evaluating `wgfKLVelocity` with the normalized
target density `normalizedDensity νTilde` yields the same velocity field as evaluating with the
unnormalized density `νTilde`. -/
theorem wgfKLVelocity_normalizedDensity
    {νTilde ρ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hpos : 0 < νTilde x) (hdiff : DifferentiableAt ℝ νTilde x)
    (hZ : 0 < partitionFunction νTilde) :
    wgfKLVelocity (normalizedDensity νTilde) ρ x = wgfKLVelocity νTilde ρ x := by
  rw [wgfKLVelocity_apply, wgfKLVelocity_apply, scoreField_normalizedDensity hpos hdiff hZ]

/-- Tsallis / Rényi $\alpha$-divergence cost functional studied in the appendix:
$\mathcal{F}_\alpha\{\rho\} = \frac{1}{\alpha(1 - \alpha)}
\left(1 - \int_{\mathbb{R}^D} \rho(x)^\alpha \nu(x)^{1 - \alpha}\,\mathrm{d}x\right)$. -/
def alphaDivergenceFunctional (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  (1 / (α * (1 - α))) * (1 - InformationTheory.densityPowerAffinity volume α ρ ν)

/-- Definitional unfolding of `alphaDivergenceFunctional`. -/
theorem alphaDivergenceFunctional_def (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    alphaDivergenceFunctional α ν ρ =
      (1 / (α * (1 - α))) * (1 - InformationTheory.densityPowerAffinity volume α ρ ν) := rfl

/-- Integral evaluation formula for `alphaDivergenceFunctional`. -/
@[simp, grind =]
theorem alphaDivergenceFunctional_apply (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    alphaDivergenceFunctional α ν ρ =
      (1 / (α * (1 - α))) * (1 - ∫ x, ρ x ^ α * ν x ^ (1 - α)) := by
  rw [alphaDivergenceFunctional_def, InformationTheory.densityPowerAffinity_def]

/-- First variational derivative of `alphaDivergenceFunctional`:
$\frac{\delta \mathcal{F}_\alpha}{\delta \rho}(x)
= -\frac{1}{1 - \alpha}\,\rho(x)^{\alpha - 1}\,\nu(x)^{1 - \alpha}$. -/
def alphaVariationalDeriv (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -(1 / (1 - α)) * ρ x ^ (α - 1) * ν x ^ (1 - α)

/-- Definitional unfolding of `alphaVariationalDeriv`. -/
theorem alphaVariationalDeriv_def (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    alphaVariationalDeriv α ν ρ =
      fun x ↦ -(1 / (1 - α)) * ρ x ^ (α - 1) * ν x ^ (1 - α) := rfl

/-- Pointwise evaluation of `alphaVariationalDeriv`. -/
@[simp, grind =]
theorem alphaVariationalDeriv_apply (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    alphaVariationalDeriv α ν ρ x = -(1 / (1 - α)) * ρ x ^ (α - 1) * ν x ^ (1 - α) := rfl

/-- Wasserstein gradient flow velocity field for the $\alpha$-divergence functional:
$v_{\mathrm{WGF}, \alpha}(x) = (\rho(x) / \nu(x))^{\alpha - 1}\,v_{\mathrm{WGF, KL}}(x)$. -/
def wgfAlphaVelocity (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (ρ x / ν x) ^ (α - 1) • wgfKLVelocity ν ρ x

/-- Definitional unfolding of `wgfAlphaVelocity`. -/
theorem wgfAlphaVelocity_def (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    wgfAlphaVelocity α ν ρ = fun x ↦ (ρ x / ν x) ^ (α - 1) • wgfKLVelocity ν ρ x := rfl

/-- Pointwise evaluation of `wgfAlphaVelocity`. -/
@[simp, grind =]
theorem wgfAlphaVelocity_apply (α : ℝ) (ν ρ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    wgfAlphaVelocity α ν ρ x = (ρ x / ν x) ^ (α - 1) • wgfKLVelocity ν ρ x := rfl

/-- Nonnegativity of `alphaDivergenceFunctional α ν ρ` for $\alpha \in (0, 1)$ and Lebesgue
probability densities $\rho, \nu$. -/
theorem alphaDivergenceFunctional_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : InformationTheory.IsProbDensity volume ρ)
    (hν : InformationTheory.IsProbDensity volume ν) :
    0 ≤ alphaDivergenceFunctional α ν ρ := by
  rw [alphaDivergenceFunctional_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have haff := InformationTheory.densityPowerAffinity_le_one hα₀ hα₁ hρ hν
  exact mul_nonneg (by positivity) (sub_nonneg.mpr haff)

/-- Exact finite-difference identity for `alphaDivergenceFunctional`:
$\mathcal{F}_\alpha\{\rho + \delta\rho\} - \mathcal{F}_\alpha\{\rho\}
= \frac{1}{\alpha(1 - \alpha)} \left(\int \rho^\alpha \nu^{1 - \alpha}\,\mathrm{d}x
- \int (\rho + \delta\rho)^\alpha \nu^{1 - \alpha}\,\mathrm{d}x\right)$. -/
theorem alphaDivergenceFunctional_sub_eq (α : ℝ) (ν ρ δρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    alphaDivergenceFunctional α ν (fun x ↦ ρ x + δρ x) - alphaDivergenceFunctional α ν ρ =
      (1 / (α * (1 - α))) *
        ((∫ x, ρ x ^ α * ν x ^ (1 - α)) - ∫ x, (ρ x + δρ x) ^ α * ν x ^ (1 - α)) := by
  simp only [alphaDivergenceFunctional_apply]
  ring

/-- First variation of `alphaDivergenceFunctional` for $\alpha \in (0, 1)$, continuous strictly
positive $\rho, \nu > 0$ (with $\rho^\alpha \nu^{1 - \alpha}$ integrable), and any continuous
compactly supported perturbation $\eta$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
\mathcal{F}_\alpha\{\rho + \varepsilon \eta\}
= \int \frac{\delta \mathcal{F}_\alpha}{\delta \rho}(x)\,\eta(x)\,\mathrm{d}x$. -/
theorem hasDerivAt_alphaDivergenceFunctional_perturbation
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ν ρ η : EuclideanSpace ℝ (Fin D) → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (haff_int : Integrable (fun x ↦ ρ x ^ α * ν x ^ (1 - α)) volume)
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) :
    HasDerivAt (fun ε : ℝ ↦ alphaDivergenceFunctional α ν (fun x ↦ ρ x + ε * η x))
      (∫ x, alphaVariationalDeriv α ν ρ x * η x) 0 := by
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    exists_pos_radius_perturbation_pos hρ_cont hρ_pos hη_cont hη_supp
  let G : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun ε x ↦ (ρ x + ε * η x) ^ α * ν x ^ (1 - α)
  let G' : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun ε x ↦ α * (ρ x + ε * η x) ^ (α - 1) * ν x ^ (1 - α) * η x
  let bound : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun x ↦ α * ((1 / 2) * ρ x) ^ (α - 1) * ν x ^ (1 - α) * |η x|
  have hbound_cont : Continuous bound := by
    dsimp [bound]
    have h1 : Continuous (fun x ↦ ((1 / 2) * ρ x) ^ (α - 1)) :=
      (continuous_const.mul hρ_cont).rpow_const fun x ↦
        Or.inl (mul_ne_zero (by norm_num) (hρ_pos x).ne')
    have h2 : Continuous (fun x ↦ ν x ^ (1 - α)) :=
      hν_cont.rpow_const fun x ↦ Or.inl (hν_pos x).ne'
    exact ((continuous_const.mul h1).mul h2).mul hη_cont.abs
  have hbound_supp : HasCompactSupport bound := by
    refine hη_supp.mono fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; dsimp [bound]; rw [h0, abs_zero, mul_zero]
  have hbound_int : Integrable bound volume :=
    hbound_cont.integrable_of_hasCompactSupport hbound_supp
  have hG_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (G ε) volume := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    refine Continuous.aestronglyMeasurable ?_
    have hpos_ε : ∀ x, 0 < ρ x + ε * η x := fun x ↦ by linarith [hρ_pos x, hδ_le ε hε x]
    exact ((hρ_cont.add (continuous_const.mul hη_cont)).rpow_const
      fun x ↦ Or.inl (hpos_ε x).ne').mul
      (hν_cont.rpow_const fun x ↦ Or.inl (hν_pos x).ne')
  have hG0_int : Integrable (G 0) volume := by simpa [G] using haff_int
  have hG'0_meas : AEStronglyMeasurable (G' 0) volume := by
    have hc : Continuous (G' 0) := by
      dsimp [G']
      simp_rw [zero_mul, add_zero]
      exact (((continuous_const.mul (hρ_cont.rpow_const fun x ↦ Or.inl (hρ_pos x).ne')).mul
        (hν_cont.rpow_const fun x ↦ Or.inl (hν_pos x).ne')).mul hη_cont)
    exact hc.aestronglyMeasurable
  have hdiff : ∀ x (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) δ →
      HasDerivAt (fun s ↦ G s x) (G' ε x) ε := fun x ε hε ↦ by
    have hpos_ε : 0 < ρ x + ε * η x := by linarith [hρ_pos x, hδ_le ε hε x]
    have hlin : HasDerivAt (fun s : ℝ ↦ ρ x + s * η x) (η x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η x)).const_add (ρ x)
    have hrpow : HasDerivAt (fun s : ℝ ↦ (ρ x + s * η x) ^ α)
        (α * (ρ x + ε * η x) ^ (α - 1) * η x) ε := by
      refine (hlin.rpow_const (Or.inl hpos_ε.ne')).congr_deriv ?_
      ring
    refine (hrpow.mul_const (ν x ^ (1 - α))).congr_deriv ?_
    dsimp [G']; ring
  have hle_bound : ∀ x (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) δ → ‖G' ε x‖ ≤ bound x := fun x ε hε ↦ by
    change |α * (ρ x + ε * η x) ^ (α - 1) * ν x ^ (1 - α) * η x| ≤ bound x
    dsimp [bound]
    have hpos_ε : 0 < ρ x + ε * η x := by linarith [hρ_pos x, hδ_le ε hε x]
    have hhalf_pos : 0 < (1 / 2) * ρ x := by linarith [hρ_pos x]
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_pos hα₀, abs_of_pos (Real.rpow_pos_of_pos hpos_ε _),
      abs_of_pos (Real.rpow_pos_of_pos (hν_pos x) _)]
    have hrpow_le : (ρ x + ε * η x) ^ (α - 1) ≤ ((1 / 2) * ρ x) ^ (α - 1) := by
      have hexp_neg : α - 1 ≤ 0 := sub_nonpos.mpr hα₁.le
      exact Real.rpow_le_rpow_of_nonpos hhalf_pos (hδ_le ε hε x) hexp_neg
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (η x))
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hν_pos x).le _)
    exact mul_le_mul_of_nonneg_left hrpow_le hα₀.le
  obtain ⟨_, hG_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hG_meas hG0_int hG'0_meas
    (ae_of_all _ hle_bound) hbound_int (ae_of_all _ hdiff)
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  have hfun : (fun ε : ℝ ↦ alphaDivergenceFunctional α ν (fun x ↦ ρ x + ε * η x)) =
      fun ε ↦ (1 / (α * (1 - α))) * (1 - ∫ x, G ε x) := by
    ext ε; rw [alphaDivergenceFunctional_apply]
  rw [hfun]
  have hcomb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hG_deriv).const_mul (1 / (α * (1 - α)))
  refine hcomb.congr_deriv ?_
  rw [zero_sub, mul_neg, ← neg_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [G']
  rw [zero_mul, add_zero, alphaVariationalDeriv_apply]
  field_simp [hα₀.ne', h1α_ne]

/-- Expanded gradient formula for the $\alpha$-divergence WGF velocity field:
$-\nabla_x \frac{\delta \mathcal{F}_\alpha}{\delta \rho}(x)
= \rho(x)^{\alpha - 2} \nu(x)^{-\alpha} (\rho(x) \nabla_x \nu(x) - \nu(x) \nabla_x \rho(x))$. -/
theorem wgfVelocityField_alphaVariationalDeriv_expanded
    {α : ℝ} (hα₁ : α ≠ 1)
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hρ_pos : 0 < ρ x) (hν_pos : 0 < ν x)
    (hρ_diff : DifferentiableAt ℝ ρ x) (hν_diff : DifferentiableAt ℝ ν x) :
    wgfVelocityField (alphaVariationalDeriv α ν ρ) x =
      (ρ x ^ (α - 2) * ν x ^ (-α)) •
        (ρ x • ProbabilityTheory.eucGrad ν x - ν x • ProbabilityTheory.eucGrad ρ x) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
  have hd_rpow_ρ : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (α - 1)) (ρ x) :=
    Real.differentiableAt_rpow_const_of_ne (α - 1) hρ_pos.ne'
  have hd_rpow_ν : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (1 - α)) (ν x) :=
    Real.differentiableAt_rpow_const_of_ne (1 - α) hν_pos.ne'
  have hgrad_ρ : ProbabilityTheory.eucGrad (fun y ↦ ρ y ^ (α - 1)) x =
      ((α - 1) * ρ x ^ (α - 2)) • ProbabilityTheory.eucGrad ρ x := by
    rw [ProbabilityTheory.eucGrad_comp_scalar hd_rpow_ρ hρ_diff,
      Real.deriv_rpow_const (ρ x) (α - 1), show α - 1 - 1 = α - 2 by ring]
  have hgrad_ν : ProbabilityTheory.eucGrad (fun y ↦ ν y ^ (1 - α)) x =
      ((1 - α) * ν x ^ (-α)) • ProbabilityTheory.eucGrad ν x := by
    rw [ProbabilityTheory.eucGrad_comp_scalar hd_rpow_ν hν_diff,
      Real.deriv_rpow_const (ν x) (1 - α), show 1 - α - 1 = -α by ring]
  have hfun : alphaVariationalDeriv α ν ρ =
      fun y ↦ -(1 / (1 - α)) * (ρ y ^ (α - 1) * ν y ^ (1 - α)) := by
    ext y; rw [alphaVariationalDeriv_apply, mul_assoc]
  have hd1 : DifferentiableAt ℝ (fun y ↦ ρ y ^ (α - 1)) x := hd_rpow_ρ.comp x hρ_diff
  have hd2 : DifferentiableAt ℝ (fun y ↦ ν y ^ (1 - α)) x := hd_rpow_ν.comp x hν_diff
  have hmul : ProbabilityTheory.eucGrad (fun y ↦ ρ y ^ (α - 1) * ν y ^ (1 - α)) x =
      ν x ^ (1 - α) • ProbabilityTheory.eucGrad (fun y ↦ ρ y ^ (α - 1)) x +
        ρ x ^ (α - 1) • ProbabilityTheory.eucGrad (fun y ↦ ν y ^ (1 - α)) x :=
    eucGrad_mul_local hd1 hd2
  have hcmul : ProbabilityTheory.eucGrad
      (fun y ↦ -(1 / (1 - α)) * (ρ y ^ (α - 1) * ν y ^ (1 - α))) x =
      -(1 / (1 - α)) • ProbabilityTheory.eucGrad (fun y ↦ ρ y ^ (α - 1) * ν y ^ (1 - α)) x :=
    eucGrad_const_mul_local (-(1 / (1 - α))) (hd1.mul hd2)
  rw [wgfVelocityField_apply, hfun, hcmul, hmul, hgrad_ρ, hgrad_ν]
  have hrρ : ρ x ^ (α - 1) = ρ x ^ (α - 2) * ρ x := by
    rw [← Real.rpow_add_one hρ_pos.ne', show α - 2 + 1 = α - 1 by ring]
  have hrν : ν x ^ (1 - α) = ν x ^ (-α) * ν x := by
    rw [← Real.rpow_add_one hν_pos.ne', show -α + 1 = 1 - α by ring]
  rw [hrρ, hrν]
  ext i
  simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [h1α]
  ring

/-- Score-ratio form of the $\alpha$-divergence WGF velocity field:
$-\nabla_x \frac{\delta \mathcal{F}_\alpha}{\delta \rho}(x)
= (\rho(x) / \nu(x))^{\alpha - 1} (\nabla_x \log \nu(x) - \nabla_x \log \rho(x))$. -/
theorem wgfVelocityField_alphaVariationalDeriv
    {α : ℝ} (hα₁ : α ≠ 1)
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hρ_pos : 0 < ρ x) (hν_pos : 0 < ν x)
    (hρ_diff : DifferentiableAt ℝ ρ x) (hν_diff : DifferentiableAt ℝ ν x) :
    wgfVelocityField (alphaVariationalDeriv α ν ρ) x = wgfAlphaVelocity α ν ρ x := by
  rw [wgfVelocityField_alphaVariationalDeriv_expanded hα₁ hρ_pos hν_pos hρ_diff hν_diff,
    wgfAlphaVelocity_apply, wgfKLVelocity_apply,
    scoreField_eq_inv_smul_eucGrad hν_pos hν_diff,
    scoreField_eq_inv_smul_eucGrad hρ_pos hρ_diff,
    Real.div_rpow hρ_pos.le hν_pos.le]
  have hrρ : ρ x ^ (α - 1) = ρ x ^ (α - 2) * ρ x := by
    rw [← Real.rpow_add_one hρ_pos.ne', show α - 2 + 1 = α - 1 by ring]
  have hrν : (ν x ^ (α - 1))⁻¹ = ν x ^ (-α) * ν x := by
    rw [← Real.rpow_neg hν_pos.le, ← Real.rpow_add_one hν_pos.ne',
      show -α + 1 = -(α - 1) by ring]
  rw [div_eq_mul_inv, hrρ, hrν]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hρ_pos.ne', hν_pos.ne']

/-- Pointwise limit $\lim_{\alpha \uparrow 1} v_{\mathrm{WGF}, \alpha}(x) = v_{\mathrm{WGF, KL}}(x)$
whenever $\rho(x) > 0$ and $\nu(x) > 0$. -/
theorem tendsto_wgfAlphaVelocity_nhdsLT_one
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hρ_pos : 0 < ρ x) (hν_pos : 0 < ν x) :
    Tendsto (fun α : ℝ ↦ wgfAlphaVelocity α ν ρ x) (𝓝[<] 1) (𝓝 (wgfKLVelocity ν ρ x)) := by
  have hquot_pos : 0 < ρ x / ν x := div_pos hρ_pos hν_pos
  have hcont : Continuous (fun α : ℝ ↦ wgfAlphaVelocity α ν ρ x) := by
    simp_rw [wgfAlphaVelocity_apply]
    exact (continuous_const.rpow (continuous_id.sub continuous_const)
      fun _ ↦ Or.inl hquot_pos.ne').smul continuous_const
  have h1 : wgfAlphaVelocity 1 ν ρ x = wgfKLVelocity ν ρ x := by
    rw [wgfAlphaVelocity_apply, sub_self, Real.rpow_zero, one_smul]
  rw [← h1]
  exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Functional limit
$\lim_{\alpha \uparrow 1} \mathcal{F}_\alpha\{\rho\} = \mathcal{F}_{\mathrm{KL}}\{\rho\}$
for a.e. positive Lebesgue probability densities $\rho, \nu$ with integrable log-likelihood
$\rho \log(\rho / \nu)$. -/
theorem tendsto_alphaDivergenceFunctional_nhdsLT_one
    {ν ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : InformationTheory.IsProbDensity volume ρ)
    (hν : InformationTheory.IsProbDensity volume ν)
    (hρ_pos : ∀ᵐ x ∂volume, 0 < ρ x)
    (hν_pos : ∀ᵐ x ∂volume, 0 < ν x)
    (hkl_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / ν x)) volume) :
    Tendsto (fun α : ℝ ↦ alphaDivergenceFunctional α ν ρ) (𝓝[<] 1)
      (𝓝 (klFunctional ν ρ)) := by
  let μ_ρ : Measure (EuclideanSpace ℝ (Fin D)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  let μ_ν : Measure (EuclideanSpace ℝ (Fin D)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ν x)
  have _ : IsProbabilityMeasure μ_ρ := hρ.isProbabilityMeasure_withDensity
  have _ : IsProbabilityMeasure μ_ν := hν.isProbabilityMeasure_withDensity
  have hkl_eq : ENNReal.ofReal (klFunctional ν ρ) = InformationTheory.klDiv μ_ρ μ_ν := by
    rw [klFunctional_def]
    exact InformationTheory.ofReal_densityRelEntropy_eq_klDiv hρ hν hν_pos hkl_int
  have hkl_ne_top : InformationTheory.klDiv μ_ρ μ_ν ≠ ∞ := by
    rw [← hkl_eq]; exact ENNReal.ofReal_ne_top
  have hkl_nn : 0 ≤ klFunctional ν ρ := by
    rw [klFunctional_def, InformationTheory.densityRelEntropy_eq_toReal_klDiv hρ hν hν_pos]
    exact ENNReal.toReal_nonneg
  have hren_lim :=
    InformationTheory.tendsto_renyiDiv_ofReal_nhdsLT_one (μ := μ_ρ) (ν := μ_ν)
  have hren_real : Tendsto
      (fun α : ℝ ↦ (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal)
      (𝓝[<] 1) (𝓝 (klFunctional ν ρ)) := by
    have htr := (ENNReal.tendsto_toReal hkl_ne_top).comp hren_lim
    rw [← hkl_eq, ENNReal.toReal_ofReal hkl_nn] at htr
    exact htr
  have hexp_lim : Tendsto
      (fun α : ℝ ↦
        (1 / α) *
          ((1 - Real.exp (-(1 - α) *
              (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal)) /
            (1 - α)))
      (𝓝[<] 1) (𝓝 (klFunctional ν ρ)) := by
    let u : ℝ → ℝ := fun α ↦
      (1 - α) * (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal
    have hu_lim : Tendsto u (𝓝[<] 1) (𝓝 0) := by
      have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous (fun α : ℝ ↦ 1 - α) := continuous_const.sub continuous_id
        simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa [u, zero_mul] using hsub.mul hren_real
    have hquot_exp : Tendsto (fun z : ℝ ↦ (1 - Real.exp (-z)) / z) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun z : ℝ ↦ -Real.exp (-z)) 1 0 := by
        have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
        have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-0) * (-1)) 0 := h1.exp
        have h3 : HasDerivAt (fun z : ℝ ↦ -Real.exp (-z)) (-(Real.exp (-0) * (-1))) 0 := h2.neg
        simpa using h3
      refine hd.tendsto_slope.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
      simp [slope_def_field]
      ring
    have hratio : Tendsto
        (fun α : ℝ ↦
          (1 - Real.exp (-u α)) / (1 - α))
        (𝓝[<] 1) (𝓝 (klFunctional ν ρ)) := by
      have hpiece : Tendsto
          (fun α : ℝ ↦
            (if u α = 0 then 1 else (1 - Real.exp (-u α)) / u α) *
              (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal)
          (𝓝[<] 1) (𝓝 (1 * klFunctional ν ρ)) := by
        refine Tendsto.mul ?_ hren_real
        have hcont_at : ContinuousAt
            (fun z : ℝ ↦ if z = 0 then (1 : ℝ) else (1 - Real.exp (-z)) / z) 0 := by
          rw [continuousAt_iff_punctured_nhds]
          have hlim' : Tendsto
              (fun z : ℝ ↦ if z = 0 then (1 : ℝ) else (1 - Real.exp (-z)) / z)
              (𝓝[≠] 0) (𝓝 1) :=
            hquot_exp.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) ↦
              (ite_eq_right hz).symm)
          simpa using hlim'
        have hcomp : Tendsto
            (fun α : ℝ ↦ if u α = 0 then (1 : ℝ) else (1 - Real.exp (-u α)) / u α)
            (𝓝[<] 1) (𝓝 (if (0 : ℝ) = 0 then (1 : ℝ) else (1 - Real.exp (-0)) / 0)) :=
          hcont_at.tendsto.comp hu_lim
        simpa using hcomp
      rw [one_mul] at hpiece
      refine hpiece.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα₁ : α < 1)
      have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
      by_cases hu0 : u α = 0
      · have hr0 : (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal = 0 :=
          (mul_eq_zero.mp hu0).resolve_left h1α
        simp [hu0, hr0, u]
      · have hr_ne : (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal ≠ 0 :=
          right_ne_zero_of_mul hu0
        rw [ite_eq_right hu0]
        dsimp [u]
        field_simp [h1α, hr_ne]
    have hinv : Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun α : ℝ ↦ 1 / α) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have hprod := hinv.mul hratio
    rw [one_mul] at hprod
    refine hprod.congr fun α ↦ ?_
    dsimp [u]
    ring_nf
  refine hexp_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with α ⟨hα₀, hα₁⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have haff_pos : 0 < InformationTheory.densityPowerAffinity volume α ρ ν :=
    InformationTheory.densityPowerAffinity_pos_of_ae_pos hα₀ hα₁ hρ hν hρ_pos hν_pos
  have hhell : InformationTheory.hellingerIntegral α μ_ρ μ_ν =
      ENNReal.ofReal (InformationTheory.densityPowerAffinity volume α ρ ν) := by
    have _ : IsProbabilityMeasure μ_ρ := hρ.isProbabilityMeasure_withDensity
    have _ : IsProbabilityMeasure μ_ν := hν.isProbabilityMeasure_withDensity
    have hnn : ∀ᵐ x ∂volume, 0 ≤ ρ x ^ α * ν x ^ (1 - α) :=
      hρ.ae_nonneg.mp (hν.ae_nonneg.mono fun _ hx₂ hx₁ ↦
        mul_nonneg (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _))
    have hpow : Integrable (fun x ↦ ρ x ^ α * ν x ^ (1 - α)) volume := by
      have hdom : Integrable (fun x ↦ α * ρ x + (1 - α) * ν x) volume :=
        (hρ.integrable.const_mul α).add (hν.integrable.const_mul (1 - α))
      refine hdom.mono' ((hρ.aemeasurable.pow_const α).mul
        (hν.aemeasurable.pow_const (1 - α))).aestronglyMeasurable ?_
      filter_upwards [hρ.ae_nonneg, hν.ae_nonneg] with x hx₁ hx₂
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx₁ _)
        (Real.rpow_nonneg hx₂ _))]
      exact Real.geom_mean_le_arith_mean2_weighted hα₀.le h1α.le hx₁ hx₂ (add_sub_cancel α 1)
    have hμ₂ : μ_ν ≪ volume := withDensity_absolutelyContinuous volume _
    have hrn1 : μ_ρ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (ρ x) :=
      Measure.rnDeriv_withDensity₀ volume
        (ENNReal.measurable_ofReal.comp_aemeasurable hρ.aemeasurable)
    have hrn2 : μ_ν.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (ν x) :=
      Measure.rnDeriv_withDensity₀ volume
        (ENNReal.measurable_ofReal.comp_aemeasurable hν.aemeasurable)
    rw [InformationTheory.densityPowerAffinity_def,
      ofReal_integral_eq_lintegral_ofReal hpow hnn,
      InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul
        (μ := μ_ρ) (ν := μ_ν) (ρ := volume) hμ₂ hα₀ hα₁]
    refine lintegral_congr_ae ?_
    filter_upwards [hrn1, hrn2, hρ.ae_nonneg, hν.ae_nonneg] with x hx₁ hx₂ hnn₁ hnn₂
    rw [hx₁, hx₂, ENNReal.ofReal_mul (Real.rpow_nonneg hnn₁ _),
      ENNReal.ofReal_rpow_of_nonneg hnn₁ hα₀.le,
      ENNReal.ofReal_rpow_of_nonneg hnn₂ h1α.le]
  have hhell_ne0 : InformationTheory.hellingerIntegral α μ_ρ μ_ν ≠ 0 := by
    rw [hhell]; exact (ENNReal.ofReal_pos.mpr haff_pos).ne'
  have hhell_top : InformationTheory.hellingerIntegral α μ_ρ μ_ν ≠ ∞ := by
    rw [hhell]; exact ENNReal.ofReal_ne_top
  have hren_eq : (InformationTheory.renyiDiv (ENNReal.ofReal α) μ_ρ μ_ν).toReal =
      (1 - α)⁻¹ * (-Real.log (InformationTheory.densityPowerAffinity volume α ρ ν)) := by
    rw [InformationTheory.renyiDiv_ofReal hα₀ hα₁.ne,
      ENNReal.log_pos_real hhell_ne0 hhell_top, hhell,
      ENNReal.toReal_ofReal haff_pos.le,
      show ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
    have hnn : 0 ≤ -((1 - α)⁻¹) *
        Real.log (InformationTheory.densityPowerAffinity volume α ρ ν) := by
      have hle1 := InformationTheory.densityPowerAffinity_le_one hα₀ hα₁ hρ hν
      have hlog_np := Real.log_nonpos haff_pos.le hle1
      nlinarith [inv_pos.mpr h1α]
    rw [ENNReal.toReal_ofReal hnn]
    ring
  rw [hren_eq, alphaDivergenceFunctional_def]
  have hmul : -(1 - α) *
      ((1 - α)⁻¹ * (-Real.log (InformationTheory.densityPowerAffinity volume α ρ ν))) =
      Real.log (InformationTheory.densityPowerAffinity volume α ρ ν) := by
    field_simp [h1α.ne']
  rw [hmul, Real.exp_log haff_pos]
  field_simp [hα₀.ne', h1α.ne']

end VariationalDivergences

end Papers.arxiv_2610_02081
