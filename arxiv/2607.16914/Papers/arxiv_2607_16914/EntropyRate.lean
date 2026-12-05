module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon,
   "Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
   Distribution Ambiguity", arXiv:2607.16914 (v1), https://arxiv.org/abs/2607.16914v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Relative Entropy Rate Bounds and Gaussian Quadratic Form Moments

This module formalizes the relative entropy (Kullback-Leibler divergence) time-rate
derivation and its closed-form second-order Gaussian surrogate approximation:

1. **Euclidean integration by parts and divergence theorem**: on `EuclideanSpace ℝ (Fin n)`,
   any `W^{1,1}` vector field has vanishing total divergence (`integral_divergence_eq_zero`),
   yielding integration by parts against scalar test functions.
2. **Fokker-Planck relative entropy dissipation and Young's inequality bound**: differentiating the
   relative entropy integral under the integral sign (`hasDerivAt_klDensityIntegral`), applying
   the Fokker-Planck equation and integration by parts (`fokkerPlanck_kl_dissipation_eq`), and
   bounding the drift-score pairing against the Fisher-information dissipation term via Young's
   inequality (`young_diffusion_inner_le`, `fokkerPlanck_kl_rate_le`) produces the nonnegative
   surrogate rate `klRateSurrogate` and cumulative upper bound `klCumulUpperBound`.
3. **Magnus fourth-moment formula and closed-form Gaussian rate**: expanding the squared
   quadratic form of a square matrix `S` against the Isserlis fourth-moment formula for a
   centered multivariate Gaussian yields `integral_quadForm_sq_multivariateGaussian_general` and
   its symmetric specialization `integral_quadForm_sq_multivariateGaussian_isHermitian`. Applying
   this identity to the second-order Taylor remainder around a Gaussian reference distribution
   under isotropic diffusion `D = σ^2 I` yields the closed-form nonnegative entropy rate
   `klRateGaussianClosedForm`.

## Main declarations

* `divergence`, `fderivGrad`, `integral_fderiv_single_eq_zero`, `integral_divergence_eq_zero`:
  Euclidean coordinate differentiation and divergence theorem on `EuclideanSpace ℝ (Fin n)`.
* `klDensityIntegrand`, `hasDerivAt_klDensityIntegrand`, `hasDerivAt_klDensityIntegral`:
  pointwise and integrated time derivatives of the relative entropy density.
* `fokkerPlanckOperator`, `fokkerPlanck_kl_dissipation_eq`, `young_diffusion_inner_le`,
  `fokkerPlanck_kl_rate_le`: Fokker-Planck relative entropy dissipation identity and Young's
  inequality upper bound.
* `klRateSurrogate`, `klRateSurrogate_nonneg`, `klCumulUpperBound`,
  `monotoneOn_klCumulUpperBound`: surrogate relative entropy rate and monotone cumulative bound.
* `integral_quadForm_sq_multivariateGaussian_general`,
  `integral_quadForm_sq_multivariateGaussian_isHermitian`: Magnus fourth-moment identities for
  multivariate Gaussian quadratic forms.
* `coordHessianMatrix`, `isHermitian_coordHessianMatrix`, `klRateGaussianClosedForm`,
  `klRateSurrogate_secondOrder_eq`, `klRateGaussianClosedForm_nonneg`: coordinate Hessians and
  closed-form second-order Gaussian relative entropy rate bound.

## Source correspondence

Formalizes Section 3.2 ("Relative Entropy Steering" and "Simplification with a Gaussian
Reference", `eqn:entropy_rate_ub` and `eqn:final_upper_bound`) of
`methods.tex` (`arXiv:2607.16914v1`).

## Formalization Notes

In `methods.tex` (`arXiv:2607.16914v1`), Section 3.2:
* In the general Fokker-Planck display for `q_t`, the diffusion term prints
  `\nabla \cdot (D \nabla \pi_t)` instead of `\nabla \cdot (D \nabla q_t)`;
  `fokkerPlanckOperator` uses the evolving density `p`.
* In the unnumbered relative-entropy dissipation display immediately preceding the Young's
  inequality step, the second integral omits the density factor `\pi_t` and writes
  `\nabla \hat{\pi}_t` instead of `\nabla \ln \hat{\pi}_t`. `fokkerPlanck_kl_dissipation_eq`
  formalizes the exact `\pi_t`-weighted Fisher-information dissipation term
  `-(1/2) \int p_t \langle \nabla \ln p_t - \nabla \ln q_t,`
  `D (\nabla \ln p_t - \nabla \ln q_t) \rangle`,
  which cancels with Young's inequality to yield the rate bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace MatrixOrder Topology Matrix

namespace Papers.arxiv_2607_16914

/-! ### Section 1: Euclidean Integration by Parts and Divergence Theorem -/

section EuclideanCalculus

variable {n : ℕ}

/-- The Euclidean divergence of a vector field
`V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`, defined as the sum of partial
derivatives `∑ i, ∂ᵢ (V · i) x`. -/
def divergence (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ V y i) x (EuclideanSpace.single i 1)

/-- The Euclidean gradient of a scalar function `p : EuclideanSpace ℝ (Fin n) → ℝ` at `x`,
constructed from the partial derivatives along standard basis vectors. -/
def fderivGrad (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun j ↦ fderiv ℝ p x (EuclideanSpace.single j 1))

@[simp]
theorem fderivGrad_apply (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderivGrad p x j = fderiv ℝ p x (EuclideanSpace.single j 1) :=
  rfl

private theorem sum_smul_euclideanSpace_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext k
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Pairing `fderivGrad p x` with any direction `v` recovers `fderiv ℝ p x v`. -/
theorem inner_fderivGrad (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderivGrad p x, v⟫ = fderiv ℝ p x v := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, fderivGrad_apply, ← smul_eq_mul,
    ← map_smul, ← map_sum, sum_smul_euclideanSpace_single]

/-- Linearity of `fderivGrad` under addition. -/
theorem fderivGrad_add {p q : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) :
    fderivGrad (fun y ↦ p y + q y) x = fderivGrad p x + fderivGrad q x := by
  ext j
  simp [fderivGrad_apply, fderiv_fun_add hp hq]

/-- Linearity of `fderivGrad` under subtraction. -/
theorem fderivGrad_sub {p q : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) :
    fderivGrad (fun y ↦ p y - q y) x = fderivGrad p x - fderivGrad q x := by
  ext j
  simp [fderivGrad_apply, fderiv_fun_sub hp hq]

/-- Chain rule for `fderivGrad (fun y ↦ Real.log (p y)) x` at a nonzero point of
differentiability. -/
theorem fderivGrad_log {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : DifferentiableAt ℝ p x) (hpx : p x ≠ 0) :
    fderivGrad (fun y ↦ Real.log (p y)) x = (p x)⁻¹ • fderivGrad p x := by
  ext j
  have hlog : HasFDerivAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • fderiv ℝ p x) x :=
    (Real.hasDerivAt_log hpx).comp_hasFDerivAt x hp.hasFDerivAt
  simp [fderivGrad_apply, hlog.fderiv]

/-- Quotient rule for `fderivGrad (fun y ↦ p y / q y) x` in terms of log-gradients. -/
theorem fderivGrad_div {p q : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) (hpx : p x ≠ 0) (hqx : q x ≠ 0) :
    fderivGrad (fun y ↦ p y / q y) x =
      (p x / q x) •
        (fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x) := by
  ext j
  have hinv : HasFDerivAt (fun y ↦ (q y)⁻¹) (-(q x ^ 2)⁻¹ • fderiv ℝ q x) x :=
    (hasDerivAt_inv hqx).comp_hasFDerivAt x hq.hasFDerivAt
  have hdiv : HasFDerivAt (fun y ↦ p y * (q y)⁻¹)
      (p x • (-(q x ^ 2)⁻¹ • fderiv ℝ q x) + (q x)⁻¹ • fderiv ℝ p x) x :=
    hp.hasFDerivAt.fun_mul hinv
  simp only [div_eq_mul_inv, fderivGrad_apply, fderivGrad_log hp hpx, fderivGrad_log hq hqx,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hdiv.fderiv, add_apply, smul_apply]
  field_simp [hpx, hqx]
  ring

/-- Product rule for the divergence of a scalar multiple of a vector field:
`divergence (fun y ↦ ψ y • W y) x = ⟪fderivGrad ψ x, W x⟫ + ψ x * divergence W x`. -/
theorem divergence_smul {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ x)
    (hW : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ W y i) x) :
    divergence (fun y ↦ ψ y • W y) x = ⟪fderivGrad ψ x, W x⟫ + ψ x * divergence W x := by
  unfold divergence
  rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : HasFDerivAt (fun y ↦ ψ y * W y i)
      (ψ x • fderiv ℝ (fun y ↦ W y i) x + W x i • fderiv ℝ ψ x) x :=
    hψ.hasFDerivAt.mul (hW i).hasFDerivAt
  simp only [PiLp.smul_apply, smul_eq_mul, hmul.fderiv, add_apply, smul_apply,
    RCLike.inner_apply, conj_trivial, fderivGrad_apply]
  ring

private noncomputable def splitCoordMeasurableEquiv (n : ℕ) (i : Fin n) :
    (Fin n → ℝ) ≃ᵐ ℝ × ({j : Fin n // j ≠ i} → ℝ) where
  toEquiv := Equiv.piSplitAt i (fun _ : Fin n ↦ ℝ)
  measurable_toFun :=
    (measurable_pi_apply i).prodMk
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simpa [Equiv.piSplitAt] using measurable_fst
    · simpa [Equiv.piSplitAt, hj] using
        measurable_pi_iff.1 measurable_snd (⟨j, hj⟩ : {k : Fin n // k ≠ i})

private theorem measurePreserving_splitCoord (n : ℕ) (i : Fin n) :
    MeasurePreserving (splitCoordMeasurableEquiv n i) volume
      (volume.prod (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ volume)) :=
  TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ (volume : Measure ℝ)) i

private theorem toLp_splitCoord_symm_eq (n : ℕ) (i : Fin n)
    (s : ℝ) (z : {j : Fin n // j ≠ i} → ℝ) :
    WithLp.toLp 2 ((splitCoordMeasurableEquiv n i).symm (s, z)) =
      WithLp.toLp 2 ((splitCoordMeasurableEquiv n i).symm (0, z)) +
        s • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [splitCoordMeasurableEquiv, Equiv.piSplitAt, EuclideanSpace.single]
  · simp [splitCoordMeasurableEquiv, Equiv.piSplitAt, EuclideanSpace.single, hj]

/-- **Euclidean integration by parts (single coordinate)**: if `F : EuclideanSpace ℝ (Fin n) → ℝ`
is differentiable everywhere with both `F` and its `i`-th partial derivative integrable with
respect to Lebesgue measure, then the integral of the `i`-th partial derivative vanishes. -/
theorem integral_fderiv_single_eq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ} (i : Fin n)
    (hF : Differentiable ℝ F) (hF_int : Integrable F volume)
    (hdF_int : Integrable (fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1)) volume) :
    ∫ x, fderiv ℝ F x (EuclideanSpace.single i 1) ∂volume = 0 := by
  let dF : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1)
  let e₁ : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let e₂ : (Fin n → ℝ) ≃ᵐ ℝ × ({j : Fin n // j ≠ i} → ℝ) :=
    splitCoordMeasurableEquiv n i
  let Φ : ℝ × ({j : Fin n // j ≠ i} → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ e₁ (e₂.symm p)
  let ν : Measure ({j : Fin n // j ≠ i} → ℝ) := Measure.pi fun _ ↦ volume
  have hmp₁ : MeasurePreserving e₁ volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hmp₂ : MeasurePreserving e₂.symm (volume.prod ν) volume :=
    (measurePreserving_splitCoord n i).symm
  have hmp : MeasurePreserving Φ (volume.prod ν) volume := hmp₁.comp hmp₂
  have hF_prod : Integrable (fun p ↦ F (Φ p)) (volume.prod ν) :=
    hmp.integrable_comp_of_integrable hF_int
  have hdF_prod : Integrable (fun p ↦ dF (Φ p)) (volume.prod ν) :=
    hmp.integrable_comp_of_integrable hdF_int
  have hF_slice : ∀ᵐ z ∂ν, Integrable (fun s ↦ F (Φ (s, z))) volume :=
    hF_prod.prod_left_ae
  have hdF_slice : ∀ᵐ z ∂ν, Integrable (fun s ↦ dF (Φ (s, z))) volume :=
    hdF_prod.prod_left_ae
  have hslice_int_zero : ∀ᵐ z ∂ν, ∫ s, dF (Φ (s, z)) ∂volume = 0 := by
    filter_upwards [hF_slice, hdF_slice] with z hFz hdFz
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ F (Φ (r, z))) (dF (Φ (s, z))) s := by
      intro s
      have hline : HasDerivAt (fun r : ℝ ↦ Φ (0, z) + r • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) s := by
        simpa using ((hasDerivAt_id s).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add (Φ (0, z))
      have hpt : Φ (0, z) + s • EuclideanSpace.single i (1 : ℝ) = Φ (s, z) :=
        (toLp_splitCoord_symm_eq n i s z).symm
      have hcomp :=
        (hF (Φ (0, z) + s • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
          s hline
      rw [hpt] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      exact congrArg F (toLp_splitCoord_symm_eq n i r z)
    have htop : Tendsto (fun s ↦ F (Φ (s, z))) atTop (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ))
        (fun s _ ↦ hderiv s) hdFz.integrableOn hFz.integrableOn
    have hbot : Tendsto (fun s ↦ F (Φ (s, z))) atBot (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := (0 : ℝ))
        (fun s _ ↦ hderiv s) hdFz.integrableOn hFz.integrableOn
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hdFz hbot htop
  have hae : AEStronglyMeasurable dF (Measure.map Φ (volume.prod ν)) := by
    rw [hmp.map_eq]
    exact hdF_int.aestronglyMeasurable
  have hmap_int : ∫ x, dF x ∂volume = ∫ p, dF (Φ p) ∂(volume.prod ν) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hae]
  rw [hmap_int, integral_prod_symm _ hdF_prod]
  simp [integral_congr_ae hslice_int_zero]

/-- **Euclidean divergence theorem**: if every component `y ↦ V y i` of a vector field `V` on
`EuclideanSpace ℝ (Fin n)` is differentiable everywhere, integrable, and has integrable `i`-th
partial derivative, then `∫ x, divergence V x ∂volume = 0`. -/
theorem integral_divergence_eq_zero
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ∀ i : Fin n, Differentiable ℝ (fun y ↦ V y i))
    (hV_int : ∀ i : Fin n, Integrable (fun y ↦ V y i) volume)
    (hdV_int : ∀ i : Fin n,
      Integrable (fun y ↦ fderiv ℝ (fun z ↦ V z i) y (EuclideanSpace.single i 1)) volume) :
    ∫ x, divergence V x ∂volume = 0 := by
  unfold divergence
  rw [integral_finsetSum _ fun i _ ↦ hdV_int i]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_fderiv_single_eq_zero i (hV i) (hV_int i) (hdV_int i)

/-- **Euclidean integration by parts against divergence**: for differentiable `ψ` and `W` whose
product flux `ψ • W` and product terms lie in `L¹`,
`∫ x, ψ x * divergence W x ∂volume = - ∫ x, ⟪fderivGrad ψ x, W x⟫ ∂volume`. -/
theorem integral_mul_divergence_eq_neg_inner_fderivGrad
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : Differentiable ℝ ψ)
    (hW : ∀ i : Fin n, Differentiable ℝ (fun y ↦ W y i))
    (hflux_int : ∀ i : Fin n, Integrable (fun x ↦ ψ x * W x i) volume)
    (hdflux_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ ψ y * W y i) x (EuclideanSpace.single i 1)) volume)
    (hprod_int : Integrable (fun x ↦ ψ x * divergence W x) volume) :
    ∫ x, ψ x * divergence W x ∂volume = - ∫ x, ⟪fderivGrad ψ x, W x⟫ ∂volume := by
  have hdiv_int : Integrable (fun x ↦ divergence (fun y ↦ ψ y • W y) x) volume := by
    unfold divergence
    exact integrable_finsetSum _ fun i _ ↦ hdflux_int i
  have hinner_eq : (fun x ↦ ⟪fderivGrad ψ x, W x⟫) =
      fun x ↦ divergence (fun y ↦ ψ y • W y) x - ψ x * divergence W x := by
    ext x
    rw [divergence_smul (hψ x) (fun i ↦ hW i x)]
    ring
  have hinner_int : Integrable (fun x ↦ ⟪fderivGrad ψ x, W x⟫) volume := by
    rw [hinner_eq]
    exact hdiv_int.sub hprod_int
  have hdiv_zero : ∫ x, divergence (fun y ↦ ψ y • W y) x ∂volume = 0 :=
    integral_divergence_eq_zero (fun i ↦ hψ.mul (hW i)) hflux_int hdflux_int
  have hsum : ∫ x, divergence (fun y ↦ ψ y • W y) x ∂volume =
      (∫ x, ⟪fderivGrad ψ x, W x⟫ ∂volume) + ∫ x, ψ x * divergence W x ∂volume := by
    rw [← integral_add hinner_int hprod_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ divergence_smul (hψ x) (fun i ↦ hW i x))
  linarith

end EuclideanCalculus

/-! ### Section 2: Relative Entropy Rate, Fokker-Planck Dissipation, and Young's Inequality -/

section FokkerPlanckKL

variable {n : ℕ}

/-- Pointwise relative entropy (Kullback-Leibler divergence) integrand `p x * Real.log (p x / q x)`
for two nonnegative densities `p` and `q` on `EuclideanSpace ℝ (Fin n)`. -/
def klDensityIntegrand (p q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p x * Real.log (p x / q x)

/-- Pointwise time derivative of the relative entropy integrand `t ↦ p t x * log (p t x / q t x)`
at a point where both densities are strictly positive and differentiable in time. -/
theorem hasDerivAt_klDensityIntegrand
    {p q : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {dp dq t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hp_pos : 0 < p t x) (hq_pos : 0 < q t x)
    (hp : HasDerivAt (fun r ↦ p r x) dp t)
    (hq : HasDerivAt (fun r ↦ q r x) dq t) :
    HasDerivAt (fun r ↦ klDensityIntegrand (p r) (q r) x)
      (dp * (Real.log (p t x) + 1 - Real.log (q t x)) - dq * (p t x / q t x)) t := by
  have hp_ev : ∀ᶠ r in 𝓝 t, 0 < p r x := hp.continuousAt.eventually (Ioi_mem_nhds hp_pos)
  have hq_ev : ∀ᶠ r in 𝓝 t, 0 < q r x := hq.continuousAt.eventually (Ioi_mem_nhds hq_pos)
  have hlog : HasDerivAt (fun r ↦ Real.log (p r x) - Real.log (q r x))
      (dp / p t x - dq / q t x) t :=
    (hp.log hp_pos.ne').sub (hq.log hq_pos.ne')
  have hmul : HasDerivAt (fun r ↦ p r x * (Real.log (p r x) - Real.log (q r x)))
      (dp * (Real.log (p t x) - Real.log (q t x)) +
        p t x * (dp / p t x - dq / q t x)) t :=
    hp.mul hlog
  have hval : dp * (Real.log (p t x) - Real.log (q t x)) +
      p t x * (dp / p t x - dq / q t x) =
      dp * (Real.log (p t x) + 1 - Real.log (q t x)) - dq * (p t x / q t x) := by
    field_simp [hp_pos.ne', hq_pos.ne']
    ring
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [hp_ev, hq_ev] with r hpr hqr
  simp only [klDensityIntegrand, Real.log_div hpr.ne' hqr.ne']

/-- Differentiating the relative entropy integral
`t ↦ ∫ x, klDensityIntegrand (p t) (q t) x ∂volume` under the integral sign via dominated
convergence. -/
theorem hasDerivAt_klDensityIntegral
    {p q dp dq : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {bound : EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hp_pos : ∀ t ∈ s, ∀ x, 0 < p t x)
    (hq_pos : ∀ t ∈ s, ∀ x, 0 < q t x)
    (hp_deriv : ∀ᵐ x ∂volume, ∀ t ∈ s, HasDerivAt (fun r ↦ p r x) (dp t x) t)
    (hq_deriv : ∀ᵐ x ∂volume, ∀ t ∈ s, HasDerivAt (fun r ↦ q r x) (dq t x) t)
    (h_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (klDensityIntegrand (p t) (q t)) volume)
    (h_int : Integrable (klDensityIntegrand (p t₀) (q t₀)) volume)
    (h'_meas : AEStronglyMeasurable
      (fun x ↦ dp t₀ x * (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) -
        dq t₀ x * (p t₀ x / q t₀ x)) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ t ∈ s,
      ‖dp t x * (Real.log (p t x) + 1 - Real.log (q t x)) -
        dq t x * (p t x / q t x)‖ ≤ bound x)
    (h_bound_int : Integrable bound volume) :
    HasDerivAt (fun t ↦ ∫ x, klDensityIntegrand (p t) (q t) x ∂volume)
      (∫ x, (dp t₀ x * (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) -
        dq t₀ x * (p t₀ x / q t₀ x)) ∂volume) t₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h_meas h_int
    h'_meas h_bound h_bound_int ?_).2
  filter_upwards [hp_deriv, hq_deriv] with x hpx hqx t ht
  exact hasDerivAt_klDensityIntegrand (hp_pos t ht x) (hq_pos t ht x) (hpx t ht) (hqx t ht)

/-- Separated two-integral version of `hasDerivAt_klDensityIntegral` when both integrand terms
are separately integrable at `t₀`. -/
theorem hasDerivAt_klDensityIntegral_sub
    {p q dp dq : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {bound : EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hp_pos : ∀ t ∈ s, ∀ x, 0 < p t x)
    (hq_pos : ∀ t ∈ s, ∀ x, 0 < q t x)
    (hp_deriv : ∀ᵐ x ∂volume, ∀ t ∈ s, HasDerivAt (fun r ↦ p r x) (dp t x) t)
    (hq_deriv : ∀ᵐ x ∂volume, ∀ t ∈ s, HasDerivAt (fun r ↦ q r x) (dq t x) t)
    (h_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (klDensityIntegrand (p t) (q t)) volume)
    (h_int : Integrable (klDensityIntegrand (p t₀) (q t₀)) volume)
    (h_int₁ : Integrable
      (fun x ↦ dp t₀ x * (Real.log (p t₀ x) + 1 - Real.log (q t₀ x))) volume)
    (h_int₂ : Integrable (fun x ↦ dq t₀ x * (p t₀ x / q t₀ x)) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ t ∈ s,
      ‖dp t x * (Real.log (p t x) + 1 - Real.log (q t x)) -
        dq t x * (p t x / q t x)‖ ≤ bound x)
    (h_bound_int : Integrable bound volume) :
    HasDerivAt (fun t ↦ ∫ x, klDensityIntegrand (p t) (q t) x ∂volume)
      ((∫ x, dp t₀ x * (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) ∂volume) -
        ∫ x, dq t₀ x * (p t₀ x / q t₀ x) ∂volume) t₀ := by
  rw [← integral_sub h_int₁ h_int₂]
  exact hasDerivAt_klDensityIntegral hs hp_pos hq_pos hp_deriv hq_deriv h_meas h_int
    (h_int₁.sub h_int₂).aestronglyMeasurable h_bound h_bound_int

/-- The Fokker-Planck differential operator acting on a density `p` with drift field `drift`
and diffusion matrix `D`:
`L_{D, drift} p (x) = -∇·(p drift)(x) + (1/2) ∇·(D ∇p)(x)`. -/
def fokkerPlanckOperator (D : Matrix (Fin n) (Fin n) ℝ)
    (drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n, fderiv ℝ (fun y ↦ p y * drift y i) x (EuclideanSpace.single i 1)) +
    (1 / 2 : ℝ) * ∑ i : Fin n,
      fderiv ℝ (fun y ↦ (D.toEuclideanLin (fderivGrad p y)) i) x (EuclideanSpace.single i 1)

theorem fokkerPlanckOperator_def (D : Matrix (Fin n) (Fin n) ℝ)
    (drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOperator D drift p x =
      -(∑ i : Fin n, fderiv ℝ (fun y ↦ p y * drift y i) x (EuclideanSpace.single i 1)) +
        (1 / 2 : ℝ) * ∑ i : Fin n,
          fderiv ℝ (fun y ↦ (D.toEuclideanLin (fderivGrad p y)) i) x (EuclideanSpace.single i 1) :=
  rfl

private theorem fokkerPlanckOperator_eq_neg_divergence (D : Matrix (Fin n) (Fin n) ℝ)
    (drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOperator D drift p x =
      -divergence (fun y ↦ p y • drift y) x +
        (1 / 2 : ℝ) * divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x :=
  rfl

private theorem differentiable_fderivGrad {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ContDiff ℝ 2 p) : Differentiable ℝ (fderivGrad p) := by
  have hp1 : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ p) := hp1.differentiable one_ne_zero
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun φ ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun j ↦ φ (EuclideanSpace.single j 1))
      map_add' := fun φ ψ ↦ by ext j; simp
      map_smul' := fun c φ ↦ by ext j; simp
      cont := by
        refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
        exact continuous_pi fun j ↦
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous }
  exact L.differentiable.comp hD

private theorem differentiable_matrix_mul_fderivGrad (D : Matrix (Fin n) (Fin n) ℝ)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : ContDiff ℝ 2 p) (i : Fin n) :
    Differentiable ℝ (fun y ↦ (D.toEuclideanLin (fderivGrad p y)) i) := by
  let M : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) D)
  have hM : (fun y ↦ (D.toEuclideanLin (fderivGrad p y)) i) = fun y ↦ M (fderivGrad p y) := by
    ext y
    simp [M, Matrix.toEuclideanCLM_apply]
  rw [hM]
  exact M.differentiable.comp (differentiable_fderivGrad hp)

/-- **Spatial Fokker-Planck relative entropy dissipation identity**: for two positive `C²`
densities `p` and `q` on `EuclideanSpace ℝ (Fin n)`, drift fields `phi` and `fHat`, and
diffusion matrix `D`, integrating the Fokker-Planck operators against the relative entropy
variations yields the drift-score inner product minus the `p`-weighted Fisher-information
dissipation term. -/
theorem fokkerPlanck_kl_spatial_identity
    (D : Matrix (Fin n) (Fin n) ℝ)
    (phi fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p q : EuclideanSpace ℝ (Fin n) → ℝ)
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_diff : ContDiff ℝ 2 p) (hq_diff : ContDiff ℝ 2 q)
    (hphi_diff : ∀ i : Fin n, Differentiable ℝ (fun y ↦ phi y i))
    (hfHat_diff : ∀ i : Fin n, Differentiable ℝ (fun y ↦ fHat y i))
    (hJ1_int : ∀ i : Fin n,
      Integrable (fun x ↦ (Real.log (p x) + 1 - Real.log (q x)) * (p x * phi x i)) volume)
    (hdJ1_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦
        (Real.log (p y) + 1 - Real.log (q y)) * (p y * phi y i)) x
        (EuclideanSpace.single i 1)) volume)
    (hP1_int : Integrable (fun x ↦
      (Real.log (p x) + 1 - Real.log (q x)) *
        divergence (fun y ↦ p y • phi y) x) volume)
    (hJ2_int : ∀ i : Fin n,
      Integrable (fun x ↦ (p x / q x) * (q x * fHat x i)) volume)
    (hdJ2_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (p y / q y) * (q y * fHat y i)) x
        (EuclideanSpace.single i 1)) volume)
    (hP2_int : Integrable (fun x ↦
      (p x / q x) * divergence (fun y ↦ q y • fHat y) x) volume)
    (hK1_int : ∀ i : Fin n,
      Integrable (fun x ↦ (Real.log (p x) + 1 - Real.log (q x)) *
        (D.toEuclideanLin (fderivGrad p x)) i) volume)
    (hdK1_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (Real.log (p y) + 1 - Real.log (q y)) *
        (D.toEuclideanLin (fderivGrad p y)) i) x (EuclideanSpace.single i 1)) volume)
    (hQ1_int : Integrable (fun x ↦
      (Real.log (p x) + 1 - Real.log (q x)) *
        divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x) volume)
    (hK2_int : ∀ i : Fin n,
      Integrable (fun x ↦ (p x / q x) * (D.toEuclideanLin (fderivGrad q x)) i) volume)
    (hdK2_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (p y / q y) *
        (D.toEuclideanLin (fderivGrad q y)) i) x (EuclideanSpace.single i 1)) volume)
    (hQ2_int : Integrable (fun x ↦
      (p x / q x) * divergence (fun y ↦ D.toEuclideanLin (fderivGrad q y)) x) volume) :
    ∫ x, fokkerPlanckOperator D phi p x * (Real.log (p x) + 1 - Real.log (q x)) -
      fokkerPlanckOperator D fHat q x * (p x / q x) ∂volume =
      (∫ x, p x * ⟪phi x - fHat x,
        fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x⟫ ∂volume) -
      (1 / 2 : ℝ) * ∫ x, p x *
        ⟪fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x,
          D.toEuclideanLin
            (fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x)⟫
        ∂volume := by
  have hp1 : Differentiable ℝ p := hp_diff.differentiable (by norm_num)
  have hq1 : Differentiable ℝ q := hq_diff.differentiable (by norm_num)
  let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (p x) + 1 - Real.log (q x)
  let ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ p x / q x
  let gradLogDiff : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x
  have hψ₁_diff : Differentiable ℝ ψ₁ :=
    fun x ↦ ((hp1 x).log (hp_pos x).ne').add_const 1 |>.sub ((hq1 x).log (hq_pos x).ne')
  have hψ₂_diff : Differentiable ℝ ψ₂ := fun x ↦ by
    have hinv : DifferentiableAt ℝ (fun y ↦ (q y)⁻¹) x :=
      ((hasDerivAt_inv (hq_pos x).ne').comp_hasFDerivAt x (hq1 x).hasFDerivAt).differentiableAt
    simpa only [ψ₂, div_eq_mul_inv] using (hp1 x).fun_mul hinv
  have hψ₁_grad : ∀ x, fderivGrad ψ₁ x = gradLogDiff x := by
    intro x
    ext j
    have hd : HasFDerivAt ψ₁
        ((p x)⁻¹ • fderiv ℝ p x - (q x)⁻¹ • fderiv ℝ q x) x := by
      have h1 : HasFDerivAt (fun y ↦ Real.log (p y) + 1) ((p x)⁻¹ • fderiv ℝ p x) x := by
        simpa using ((Real.hasDerivAt_log (hp_pos x).ne').comp_hasFDerivAt x
          (hp1 x).hasFDerivAt).add_const (1 : ℝ)
      have h2 : HasFDerivAt (fun y ↦ Real.log (q y)) ((q x)⁻¹ • fderiv ℝ q x) x :=
        (Real.hasDerivAt_log (hq_pos x).ne').comp_hasFDerivAt x (hq1 x).hasFDerivAt
      exact h1.sub h2
    simp [ψ₁, gradLogDiff, fderivGrad_log (hp1 x) (hp_pos x).ne',
      fderivGrad_log (hq1 x) (hq_pos x).ne', hd.fderiv]
  have hψ₂_grad : ∀ x, fderivGrad ψ₂ x = (p x / q x) • gradLogDiff x :=
    fun x ↦ fderivGrad_div (hp1 x) (hq1 x) (hp_pos x).ne' (hq_pos x).ne'
  have hp_grad : ∀ x, fderivGrad p x = p x • fderivGrad (fun y ↦ Real.log (p y)) x := by
    intro x
    rw [fderivGrad_log (hp1 x) (hp_pos x).ne', smul_smul, mul_inv_cancel₀ (hp_pos x).ne', one_smul]
  have hq_grad : ∀ x, fderivGrad q x = q x • fderivGrad (fun y ↦ Real.log (q y)) x := by
    intro x
    rw [fderivGrad_log (hq1 x) (hq_pos x).ne', smul_smul, mul_inv_cancel₀ (hq_pos x).ne', one_smul]
  have hI1 : ∫ x, ψ₁ x * divergence (fun y ↦ p y • phi y) x ∂volume =
      - ∫ x, ⟪fderivGrad ψ₁ x, p x • phi x⟫ ∂volume :=
    integral_mul_divergence_eq_neg_inner_fderivGrad hψ₁_diff
      (fun i ↦ hp1.mul (hphi_diff i)) hJ1_int hdJ1_int hP1_int
  have hI2 : ∫ x, ψ₂ x * divergence (fun y ↦ q y • fHat y) x ∂volume =
      - ∫ x, ⟪fderivGrad ψ₂ x, q x • fHat x⟫ ∂volume :=
    integral_mul_divergence_eq_neg_inner_fderivGrad hψ₂_diff
      (fun i ↦ hq1.mul (hfHat_diff i)) hJ2_int hdJ2_int hP2_int
  have hI3 : ∫ x, ψ₁ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x ∂volume =
      - ∫ x, ⟪fderivGrad ψ₁ x, D.toEuclideanLin (fderivGrad p x)⟫ ∂volume :=
    integral_mul_divergence_eq_neg_inner_fderivGrad hψ₁_diff
      (differentiable_matrix_mul_fderivGrad D hp_diff) hK1_int hdK1_int hQ1_int
  have hI4 : ∫ x, ψ₂ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad q y)) x ∂volume =
      - ∫ x, ⟪fderivGrad ψ₂ x, D.toEuclideanLin (fderivGrad q x)⟫ ∂volume :=
    integral_mul_divergence_eq_neg_inner_fderivGrad hψ₂_diff
      (differentiable_matrix_mul_fderivGrad D hq_diff) hK2_int hdK2_int hQ2_int
  have hT1_eq : (fun x ↦ ⟪fderivGrad ψ₁ x, p x • phi x⟫) =
      fun x ↦ p x * ⟪phi x, gradLogDiff x⟫ := by
    ext x
    rw [hψ₁_grad x, inner_smul_right, real_inner_comm]
  have hT2_eq : (fun x ↦ ⟪fderivGrad ψ₂ x, q x • fHat x⟫) =
      fun x ↦ p x * ⟪fHat x, gradLogDiff x⟫ := by
    ext x
    rw [hψ₂_grad x, inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm]
    have hqx : q x ≠ 0 := (hq_pos x).ne'
    field_simp [hqx]
  have hT3_eq : (fun x ↦ ⟪fderivGrad ψ₁ x, D.toEuclideanLin (fderivGrad p x)⟫) =
      fun x ↦ p x *
        ⟪gradLogDiff x, D.toEuclideanLin (fderivGrad (fun y ↦ Real.log (p y)) x)⟫ := by
    ext x
    rw [hψ₁_grad x, hp_grad x, map_smul, inner_smul_right]
  have hT4_eq : (fun x ↦ ⟪fderivGrad ψ₂ x, D.toEuclideanLin (fderivGrad q x)⟫) =
      fun x ↦ p x *
        ⟪gradLogDiff x, D.toEuclideanLin (fderivGrad (fun y ↦ Real.log (q y)) x)⟫ := by
    ext x
    rw [hψ₂_grad x, hq_grad x, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    have hqx : q x ≠ 0 := (hq_pos x).ne'
    field_simp [hqx]
  have hint_T1 : Integrable (fun x ↦ p x * ⟪phi x, gradLogDiff x⟫) volume := by
    rw [← hT1_eq]
    have hdiv1 : Integrable (fun x ↦ divergence (fun y ↦ ψ₁ y • (p y • phi y)) x) volume :=
      integrable_finsetSum _ fun i _ ↦ hdJ1_int i
    have heq : (fun x ↦ ⟪fderivGrad ψ₁ x, p x • phi x⟫) =
        fun x ↦ divergence (fun y ↦ ψ₁ y • (p y • phi y)) x -
          ψ₁ x * divergence (fun y ↦ p y • phi y) x := by
      ext x
      rw [divergence_smul (hψ₁_diff x) (fun i ↦ (hp1 x).mul (hphi_diff i x))]
      ring
    rw [heq]
    exact hdiv1.sub hP1_int
  have hint_T2 : Integrable (fun x ↦ p x * ⟪fHat x, gradLogDiff x⟫) volume := by
    rw [← hT2_eq]
    have hdiv2 : Integrable (fun x ↦ divergence (fun y ↦ ψ₂ y • (q y • fHat y)) x) volume :=
      integrable_finsetSum _ fun i _ ↦ hdJ2_int i
    have heq : (fun x ↦ ⟪fderivGrad ψ₂ x, q x • fHat x⟫) =
        fun x ↦ divergence (fun y ↦ ψ₂ y • (q y • fHat y)) x -
          ψ₂ x * divergence (fun y ↦ q y • fHat y) x := by
      ext x
      rw [divergence_smul (hψ₂_diff x) (fun i ↦ (hq1 x).mul (hfHat_diff i x))]
      ring
    rw [heq]
    exact hdiv2.sub hP2_int
  have hint_T3 : Integrable
      (fun x ↦ p x * ⟪gradLogDiff x, D.toEuclideanLin (fderivGrad (fun y ↦ Real.log (p y)) x)⟫)
      volume := by
    rw [← hT3_eq]
    have hdiv3 : Integrable
        (fun x ↦ divergence (fun y ↦ ψ₁ y • D.toEuclideanLin (fderivGrad p y)) x) volume :=
      integrable_finsetSum _ fun i _ ↦ hdK1_int i
    have heq : (fun x ↦ ⟪fderivGrad ψ₁ x, D.toEuclideanLin (fderivGrad p x)⟫) =
        fun x ↦ divergence (fun y ↦ ψ₁ y • D.toEuclideanLin (fderivGrad p y)) x -
          ψ₁ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x := by
      ext x
      rw [divergence_smul (hψ₁_diff x) (fun i ↦ differentiable_matrix_mul_fderivGrad D hp_diff i x)]
      ring
    rw [heq]
    exact hdiv3.sub hQ1_int
  have hint_T4 : Integrable
      (fun x ↦ p x * ⟪gradLogDiff x, D.toEuclideanLin (fderivGrad (fun y ↦ Real.log (q y)) x)⟫)
      volume := by
    rw [← hT4_eq]
    have hdiv4 : Integrable
        (fun x ↦ divergence (fun y ↦ ψ₂ y • D.toEuclideanLin (fderivGrad q y)) x) volume :=
      integrable_finsetSum _ fun i _ ↦ hdK2_int i
    have heq : (fun x ↦ ⟪fderivGrad ψ₂ x, D.toEuclideanLin (fderivGrad q x)⟫) =
        fun x ↦ divergence (fun y ↦ ψ₂ y • D.toEuclideanLin (fderivGrad q y)) x -
          ψ₂ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad q y)) x := by
      ext x
      rw [divergence_smul (hψ₂_diff x) (fun i ↦ differentiable_matrix_mul_fderivGrad D hq_diff i x)]
      ring
    rw [heq]
    exact hdiv4.sub hQ2_int
  have hlhs_eq :
      (fun x ↦ fokkerPlanckOperator D phi p x * ψ₁ x -
        fokkerPlanckOperator D fHat q x * ψ₂ x) =
      fun x ↦ (-(ψ₁ x * divergence (fun y ↦ p y • phi y) x) +
        (1 / 2 : ℝ) * (ψ₁ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x)) -
        (-(ψ₂ x * divergence (fun y ↦ q y • fHat y) x) +
        (1 / 2 : ℝ) * (ψ₂ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad q y)) x)) := by
    ext x
    simp only [fokkerPlanckOperator_eq_neg_divergence]
    ring
  have hP1_neg : Integrable
      (fun x ↦ -(ψ₁ x * divergence (fun y ↦ p y • phi y) x)) volume := hP1_int.neg
  have hP2_neg : Integrable
      (fun x ↦ -(ψ₂ x * divergence (fun y ↦ q y • fHat y) x)) volume := hP2_int.neg
  have hQ1_smul : Integrable
      (fun x ↦ (1 / 2 : ℝ) * (ψ₁ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x))
      volume := hQ1_int.const_mul _
  have hQ2_smul : Integrable
      (fun x ↦ (1 / 2 : ℝ) * (ψ₂ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad q y)) x))
      volume := hQ2_int.const_mul _
  have h1 : Integrable (fun x ↦ -(ψ₁ x * divergence (fun y ↦ p y • phi y) x) +
      (1 / 2 : ℝ) * (ψ₁ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad p y)) x)) volume :=
    hP1_neg.add hQ1_smul
  have h2 : Integrable (fun x ↦ -(ψ₂ x * divergence (fun y ↦ q y • fHat y) x) +
      (1 / 2 : ℝ) * (ψ₂ x * divergence (fun y ↦ D.toEuclideanLin (fderivGrad q y)) x)) volume :=
    hP2_neg.add hQ2_smul
  rw [hlhs_eq, integral_sub h1 h2,
    integral_add hP1_neg hQ1_smul, integral_add hP2_neg hQ2_smul,
    integral_neg, integral_neg, integral_const_mul, integral_const_mul,
    hI1, hI2, hI3, hI4, hT1_eq, hT2_eq, hT3_eq, hT4_eq]
  have hdrift_eq : (fun x ↦ p x * ⟪phi x - fHat x, gradLogDiff x⟫) =
      fun x ↦ p x * ⟪phi x, gradLogDiff x⟫ - p x * ⟪fHat x, gradLogDiff x⟫ := by
    ext x
    rw [inner_sub_left, mul_sub]
  have hdiff_eq : (fun x ↦ p x * ⟪gradLogDiff x, D.toEuclideanLin (gradLogDiff x)⟫) =
      fun x ↦ p x * ⟪gradLogDiff x, D.toEuclideanLin (fderivGrad (fun y ↦ Real.log (p y)) x)⟫ -
        p x * ⟪gradLogDiff x, D.toEuclideanLin (fderivGrad (fun y ↦ Real.log (q y)) x)⟫ := by
    ext x
    rw [map_sub, inner_sub_right, mul_sub]
  rw [hdrift_eq, hdiff_eq, integral_sub hint_T1 hint_T2, integral_sub hint_T3 hint_T4]
  ring

/-- **Fokker-Planck relative entropy dissipation identity**: for two time-evolving positive `C²`
probability densities `p` and `q` solving the Fokker-Planck equations with drifts `phi` and
`fHat`, diffusion matrix `D`, and vanishing boundary fluxes, the time derivative of
`∫ p_t log (p_t / q_t)` equals the expected drift-score pairing minus half the expected
`D`-weighted score difference norm squared. -/
theorem fokkerPlanck_kl_dissipation_eq
    (D : Matrix (Fin n) (Fin n) ℝ)
    (phi fHat : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p q : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (bound : EuclideanSpace ℝ (Fin n) → ℝ) {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hp_pos : ∀ t ∈ s, ∀ x, 0 < p t x)
    (hq_pos : ∀ t ∈ s, ∀ x, 0 < q t x)
    (hp_fp : ∀ᵐ x ∂volume, ∀ t ∈ s,
      HasDerivAt (fun r ↦ p r x) (fokkerPlanckOperator D (phi t) (p t) x) t)
    (hq_fp : ∀ᵐ x ∂volume, ∀ t ∈ s,
      HasDerivAt (fun r ↦ q r x) (fokkerPlanckOperator D (fHat t) (q t) x) t)
    (h_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (klDensityIntegrand (p t) (q t)) volume)
    (h_int : Integrable (klDensityIntegrand (p t₀) (q t₀)) volume)
    (h'_meas : AEStronglyMeasurable
      (fun x ↦ fokkerPlanckOperator D (phi t₀) (p t₀) x *
        (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) -
        fokkerPlanckOperator D (fHat t₀) (q t₀) x * (p t₀ x / q t₀ x)) volume)
    (h_bound : ∀ᵐ x ∂volume, ∀ t ∈ s,
      ‖fokkerPlanckOperator D (phi t) (p t) x *
        (Real.log (p t x) + 1 - Real.log (q t x)) -
        fokkerPlanckOperator D (fHat t) (q t) x * (p t x / q t x)‖ ≤ bound x)
    (h_bound_int : Integrable bound volume)
    (hp_diff : ContDiff ℝ 2 (p t₀)) (hq_diff : ContDiff ℝ 2 (q t₀))
    (hphi_diff : ∀ i : Fin n, Differentiable ℝ (fun y ↦ phi t₀ y i))
    (hfHat_diff : ∀ i : Fin n, Differentiable ℝ (fun y ↦ fHat t₀ y i))
    (hJ1_int : ∀ i : Fin n,
      Integrable (fun x ↦ (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) *
        (p t₀ x * phi t₀ x i)) volume)
    (hdJ1_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦
        (Real.log (p t₀ y) + 1 - Real.log (q t₀ y)) * (p t₀ y * phi t₀ y i)) x
        (EuclideanSpace.single i 1)) volume)
    (hP1_int : Integrable (fun x ↦
      (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) *
        divergence (fun y ↦ p t₀ y • phi t₀ y) x) volume)
    (hJ2_int : ∀ i : Fin n,
      Integrable (fun x ↦ (p t₀ x / q t₀ x) * (q t₀ x * fHat t₀ x i)) volume)
    (hdJ2_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (p t₀ y / q t₀ y) * (q t₀ y * fHat t₀ y i)) x
        (EuclideanSpace.single i 1)) volume)
    (hP2_int : Integrable (fun x ↦
      (p t₀ x / q t₀ x) * divergence (fun y ↦ q t₀ y • fHat t₀ y) x) volume)
    (hK1_int : ∀ i : Fin n,
      Integrable (fun x ↦ (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) *
        (D.toEuclideanLin (fderivGrad (p t₀) x)) i) volume)
    (hdK1_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (Real.log (p t₀ y) + 1 - Real.log (q t₀ y)) *
        (D.toEuclideanLin (fderivGrad (p t₀) y)) i) x (EuclideanSpace.single i 1)) volume)
    (hQ1_int : Integrable (fun x ↦
      (Real.log (p t₀ x) + 1 - Real.log (q t₀ x)) *
        divergence (fun y ↦ D.toEuclideanLin (fderivGrad (p t₀) y)) x) volume)
    (hK2_int : ∀ i : Fin n,
      Integrable (fun x ↦ (p t₀ x / q t₀ x) * (D.toEuclideanLin (fderivGrad (q t₀) x)) i) volume)
    (hdK2_int : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ (p t₀ y / q t₀ y) *
        (D.toEuclideanLin (fderivGrad (q t₀) y)) i) x (EuclideanSpace.single i 1)) volume)
    (hQ2_int : Integrable (fun x ↦
      (p t₀ x / q t₀ x) * divergence (fun y ↦ D.toEuclideanLin (fderivGrad (q t₀) y)) x) volume) :
    HasDerivAt (fun t ↦ ∫ x, klDensityIntegrand (p t) (q t) x ∂volume)
      ((∫ x, p t₀ x * ⟪phi t₀ x - fHat t₀ x,
        fderivGrad (fun y ↦ Real.log (p t₀ y)) x -
          fderivGrad (fun y ↦ Real.log (q t₀ y)) x⟫ ∂volume) -
      (1 / 2 : ℝ) * ∫ x, p t₀ x *
        ⟪fderivGrad (fun y ↦ Real.log (p t₀ y)) x - fderivGrad (fun y ↦ Real.log (q t₀ y)) x,
          D.toEuclideanLin
            (fderivGrad (fun y ↦ Real.log (p t₀ y)) x -
              fderivGrad (fun y ↦ Real.log (q t₀ y)) x)⟫ ∂volume) t₀ := by
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  have hd := hasDerivAt_klDensityIntegral hs hp_pos hq_pos hp_fp hq_fp h_meas h_int
    h'_meas h_bound h_bound_int
  have hid := fokkerPlanck_kl_spatial_identity D (phi t₀) (fHat t₀) (p t₀) (q t₀)
    (hp_pos t₀ ht₀) (hq_pos t₀ ht₀) hp_diff hq_diff hphi_diff hfHat_diff
    hJ1_int hdJ1_int hP1_int hJ2_int hdJ2_int hP2_int
    hK1_int hdK1_int hQ1_int hK2_int hdK2_int hQ2_int
  rwa [hid] at hd

private theorem isHermitian_cfcSqrt {D : Matrix (Fin n) (Fin n) ℝ} :
    (CFC.sqrt D).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg D)).isHermitian

private theorem isHermitian_inv_cfcSqrt {D : Matrix (Fin n) (Fin n) ℝ} :
    ((CFC.sqrt D)⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, isHermitian_cfcSqrt.eq]

/-- **Pointwise Young's inequality for positive-definite diffusion**: for `hD : D.PosDef` and
any vectors `u, v : EuclideanSpace ℝ (Fin n)`,
`⟪u, v⟫ - (1 / 2 : ℝ) * ⟪v, D.toEuclideanLin v⟫ ≤ (1 / 2 : ℝ) * ⟪u, D⁻¹.toEuclideanLin u⟫`. -/
theorem young_diffusion_inner_le {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ - (1 / 2 : ℝ) * ⟪v, D.toEuclideanLin v⟫ ≤
      (1 / 2 : ℝ) * ⟪u, D⁻¹.toEuclideanLin u⟫ := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt D
  let T : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt D)⁻¹
  let a : EuclideanSpace ℝ (Fin n) := T.toEuclideanLin u
  let b : EuclideanSpace ℝ (Fin n) := S.toEuclideanLin v
  have hS_herm : Sᴴ = S := isHermitian_cfcSqrt.eq
  have hT_herm : Tᴴ = T := isHermitian_inv_cfcSqrt.eq
  have hunit : IsUnit S := hD.isStrictlyPositive.isUnit_cfcSqrt D
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hunit)
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hTT : T * T = D⁻¹ := by
    rw [← Matrix.mul_inv_rev S S, hSS]
  have hab : ⟪a, b⟫ = ⟪u, v⟫ := by
    change ⟪T.toEuclideanLin u, S.toEuclideanLin v⟫ = ⟪u, v⟫
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT_herm]
    have hcomp : (T.toLpLin 2 2) ((S.toLpLin 2 2) v) = v := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hTS]
      simp
    exact congrArg (inner ℝ u) hcomp
  have hbb : ⟪b, b⟫ = ⟪v, D.toEuclideanLin v⟫ := by
    change ⟪S.toEuclideanLin v, S.toEuclideanLin v⟫ = ⟪v, D.toEuclideanLin v⟫
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS_herm]
    have hcomp : (S.toLpLin 2 2) ((S.toLpLin 2 2) v) = (D.toLpLin 2 2) v := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hSS]
    exact congrArg (inner ℝ v) hcomp
  have haa : ⟪a, a⟫ = ⟪u, D⁻¹.toEuclideanLin u⟫ := by
    change ⟪T.toEuclideanLin u, T.toEuclideanLin u⟫ = ⟪u, D⁻¹.toEuclideanLin u⟫
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT_herm]
    have hcomp : (T.toLpLin 2 2) ((T.toLpLin 2 2) u) = (D⁻¹.toLpLin 2 2) u := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hTT]
    exact congrArg (inner ℝ u) hcomp
  have hsq : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  simp only [← real_inner_self_eq_norm_sq] at hsq
  linarith

/-- **Instantaneous relative entropy rate upper bound**: integrating `young_diffusion_inner_le`
weighted by a nonnegative density `p` bounds the Fokker-Planck KL dissipation rate by
`(1 / 2) * ∫ x, p x * ⟪phi x - fHat x, D⁻¹.toEuclideanLin (phi x - fHat x)⟫ ∂volume`. -/
theorem fokkerPlanck_kl_rate_le
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (phi fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p q : EuclideanSpace ℝ (Fin n) → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (h_int₁ : Integrable (fun x ↦ p x * ⟪phi x - fHat x,
      fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x⟫) volume)
    (h_int₂ : Integrable (fun x ↦ p x *
      ⟪fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x,
        D.toEuclideanLin
          (fderivGrad (fun y ↦ Real.log (p y)) x -
            fderivGrad (fun y ↦ Real.log (q y)) x)⟫) volume)
    (h_int_ub : Integrable (fun x ↦
      (1 / 2 : ℝ) * (p x * ⟪phi x - fHat x, D⁻¹.toEuclideanLin (phi x - fHat x)⟫)) volume) :
    (∫ x, p x * ⟪phi x - fHat x,
      fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x⟫ ∂volume) -
    (1 / 2 : ℝ) * ∫ x, p x *
      ⟪fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x,
        D.toEuclideanLin
          (fderivGrad (fun y ↦ Real.log (p y)) x -
            fderivGrad (fun y ↦ Real.log (q y)) x)⟫ ∂volume ≤
      (1 / 2 : ℝ) * ∫ x, p x * ⟪phi x - fHat x, D⁻¹.toEuclideanLin (phi x - fHat x)⟫ ∂volume := by
  rw [← integral_const_mul, ← integral_sub h_int₁ (h_int₂.const_mul _), ← integral_const_mul]
  refine integral_mono (h_int₁.sub (h_int₂.const_mul _)) h_int_ub fun x ↦ ?_
  have hy := young_diffusion_inner_le hD (phi x - fHat x)
    (fderivGrad (fun y ↦ Real.log (p y)) x - fderivGrad (fun y ↦ Real.log (q y)) x)
  have hmul := mul_le_mul_of_nonneg_left hy (hp_nonneg x)
  linarith

/-- Surrogate relative entropy time-rate upper bound evaluated under a reference measure `piHat`:
`klRateSurrogate D phi fHat piHat =
(1 / 2) * ∫ x, ⟪phi x - fHat x, D⁻¹ (phi x - fHat x)⟫ ∂piHat`. -/
def klRateSurrogate (D : Matrix (Fin n) (Fin n) ℝ)
    (phi fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (piHat : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ⟪phi x - fHat x, D⁻¹.toEuclideanLin (phi x - fHat x)⟫ ∂piHat

/-- Equivalence of `klRateSurrogate` with `(1 / 2) * ∫ x, ‖D⁻¹/² (phi x - fHat x)‖² ∂piHat` for
positive-definite diffusion `D`. -/
theorem klRateSurrogate_eq_half_integral_norm_sq
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (phi fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (piHat : Measure (EuclideanSpace ℝ (Fin n))) :
    klRateSurrogate D phi fHat piHat =
      (1 / 2 : ℝ) * ∫ x, ‖(CFC.sqrt D)⁻¹.toEuclideanLin (phi x - fHat x)‖ ^ 2 ∂piHat := by
  unfold klRateSurrogate
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let T : Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt D)⁻¹
  have hT_herm : Tᴴ = T := isHermitian_inv_cfcSqrt.eq
  have hTT : T * T = D⁻¹ := by
    rw [← Matrix.mul_inv_rev (CFC.sqrt D) (CFC.sqrt D),
      CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
  rw [← real_inner_self_eq_norm_sq]
  change ⟪phi x - fHat x, D⁻¹.toEuclideanLin (phi x - fHat x)⟫ =
    ⟪T.toEuclideanLin (phi x - fHat x), T.toEuclideanLin (phi x - fHat x)⟫
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT_herm]
  have hcomp : (T.toLpLin 2 2) ((T.toLpLin 2 2) (phi x - fHat x)) =
      (D⁻¹.toLpLin 2 2) (phi x - fHat x) := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hTT]
  exact (congrArg (inner ℝ (phi x - fHat x)) hcomp).symm

/-- Nonnegativity of `klRateSurrogate` for any positive-definite diffusion matrix `D`. -/
theorem klRateSurrogate_nonneg
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (phi fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (piHat : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ klRateSurrogate D phi fHat piHat := by
  rw [klRateSurrogate_eq_half_integral_norm_sq hD]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x ↦ sq_nonneg _)

/-- Cumulative relative entropy upper bound at time `t`, obtained by integrating a rate profile
`rate` over `[0, t]` starting from initial relative entropy `R0`. -/
def klCumulUpperBound (R0 : ℝ) (rate : ℝ → ℝ) (t : ℝ) : ℝ :=
  R0 + ∫ τ in (0 : ℝ)..t, rate τ

@[simp]
theorem klCumulUpperBound_zero (R0 : ℝ) (rate : ℝ → ℝ) :
    klCumulUpperBound R0 rate 0 = R0 := by
  simp [klCumulUpperBound]

/-- Monotonicity of `klCumulUpperBound R0 rate` on `[0, ∞)` whenever `rate` is nonnegative and
locally interval-integrable on `[0, ∞)`. -/
theorem monotoneOn_klCumulUpperBound (R0 : ℝ) {rate : ℝ → ℝ}
    (hrate_nonneg : ∀ τ ∈ Set.Ici (0 : ℝ), 0 ≤ rate τ)
    (hrate_int : ∀ t ∈ Set.Ici (0 : ℝ), IntervalIntegrable rate volume 0 t) :
    MonotoneOn (klCumulUpperBound R0 rate) (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  unfold klCumulUpperBound
  have hsub : (∫ τ in (0 : ℝ)..b, rate τ) - (∫ τ in (0 : ℝ)..a, rate τ) =
      ∫ τ in a..b, rate τ :=
    intervalIntegral.integral_interval_sub_left (hrate_int b hb) (hrate_int a ha)
  have hint_nonneg : 0 ≤ ∫ τ in a..b, rate τ :=
    intervalIntegral.integral_nonneg hab fun τ hτ ↦ hrate_nonneg τ (ha.trans hτ.1)
  linarith

end FokkerPlanckKL

/-! ### Section 3: Magnus Fourth Moment of Gaussian Quadratic Forms & Closed-Form Rate -/

section MagnusGaussianMoment

variable {n : ℕ}

private theorem inner_toEuclideanLin_eq_sum (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, S.toEuclideanLin x⟫ = ∑ i : Fin n, ∑ j : Fin n, S i j * (x i * x j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem quadForm_sq_eq_sum (S : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, S.toEuclideanLin y⟫ ^ 2 =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        (S p.1 p.2.1 * S p.2.2.1 p.2.2.2) *
          (y p.1 * y p.2.1 * y p.2.2.1 * y p.2.2.2) := by
  rw [inner_toEuclideanLin_eq_sum, sq, Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private theorem integrable_quadForm_sq_multivariateGaussian
    (m : EuclideanSpace ℝ (Fin n)) (S Cov : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x ↦ ⟪x - m, S.toEuclideanLin (x - m)⟫ ^ 2) (multivariateGaussian m Cov) := by
  simp_rw [quadForm_sq_eq_sum]
  refine integrable_finsetSum _ fun p _ ↦ ?_
  refine Integrable.const_mul ?_ _
  have hprod : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (x - m) p.1 * (x - m) p.2.1 * (x - m) p.2.2.1 * (x - m) p.2.2.2) =
      fun x ↦ ∏ k : Fin 4,
        ((![EuclideanSpace.proj p.1, EuclideanSpace.proj p.2.1,
          EuclideanSpace.proj p.2.2.1, EuclideanSpace.proj p.2.2.2] k) x +
          ![-m p.1, -m p.2.1, -m p.2.2.1, -m p.2.2.2] k) := by
    ext x
    simp [Fin.prod_univ_four]
    ring
  rw [hprod]
  exact IsGaussian.integrable_prod_clm (multivariateGaussian m Cov)
    (Finset.univ : Finset (Fin 4))
    ![EuclideanSpace.proj p.1, EuclideanSpace.proj p.2.1,
      EuclideanSpace.proj p.2.2.1, EuclideanSpace.proj p.2.2.2]
    ![-m p.1, -m p.2.1, -m p.2.2.1, -m p.2.2.2]

/-- **Magnus fourth-moment formula (general square matrix)**: for any square matrix
`S : Matrix (Fin n) (Fin n) ℝ` and positive-semidefinite covariance `Cov`,
`∫ x, ⟪x, S.toEuclideanLin x⟫ ^ 2 ∂(multivariateGaussian 0 Cov)` equals
`(S * Cov).trace ^ 2 + ((S * Cov) ^ 2).trace + (S * Cov * Sᵀ * Cov).trace`. -/
theorem integral_quadForm_sq_multivariateGaussian_general
    (S : Matrix (Fin n) (Fin n) ℝ) {Cov : Matrix (Fin n) (Fin n) ℝ} (hCov : Cov.PosSemidef) :
    ∫ x, ⟪x, S.toEuclideanLin x⟫ ^ 2 ∂(multivariateGaussian 0 Cov) =
      (S * Cov).trace ^ 2 + ((S * Cov) ^ 2).trace + (S * Cov * Sᵀ * Cov).trace := by
  have hint_term : ∀ p : Fin n × Fin n × Fin n × Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (S p.1 p.2.1 * S p.2.2.1 p.2.2.2) *
          (x p.1 * x p.2.1 * x p.2.2.1 * x p.2.2.2)) (multivariateGaussian 0 Cov) := by
    intro p
    refine Integrable.const_mul ?_ _
    have hprod : (fun x : EuclideanSpace ℝ (Fin n) ↦
        x p.1 * x p.2.1 * x p.2.2.1 * x p.2.2.2) =
        fun x ↦ ∏ k : Fin 4,
          ((![EuclideanSpace.proj p.1, EuclideanSpace.proj p.2.1,
            EuclideanSpace.proj p.2.2.1, EuclideanSpace.proj p.2.2.2] k) x +
            (![0, 0, 0, 0] : Fin 4 → ℝ) k) := by
      ext x
      simp [Fin.prod_univ_four]
    rw [hprod]
    exact IsGaussian.integrable_prod_clm
      (multivariateGaussian 0 Cov) (Finset.univ : Finset (Fin 4))
      ![EuclideanSpace.proj p.1, EuclideanSpace.proj p.2.1,
        EuclideanSpace.proj p.2.2.1, EuclideanSpace.proj p.2.2.2]
      ![0, 0, 0, 0]
  simp_rw [quadForm_sq_eq_sum]
  rw [integral_finsetSum _ fun p _ ↦ hint_term p]
  simp_rw [integral_const_mul, TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hCov]
  have hCov_symm : ∀ a b : Fin n, Cov a b = Cov b a :=
    fun a b ↦ (hCov.isHermitian.apply a b).symm
  have htr1 : (S * Cov).trace ^ 2 =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        (S p.1 p.2.1 * S p.2.2.1 p.2.2.2) * (Cov p.1 p.2.1 * Cov p.2.2.1 p.2.2.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hCov_symm i j, hCov_symm k l]
    ring
  have htr2 : ((S * Cov) ^ 2).trace =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        (S p.1 p.2.1 * S p.2.2.1 p.2.2.2) * (Cov p.1 p.2.2.2 * Cov p.2.1 p.2.2.1) := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hCov_symm i l]
    ring
  have htr3 : (S * Cov * Sᵀ * Cov).trace =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        (S p.1 p.2.1 * S p.2.2.1 p.2.2.2) * (Cov p.1 p.2.2.1 * Cov p.2.1 p.2.2.2) := by
    rw [Matrix.mul_assoc (S * Cov) Sᵀ Cov]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hCov_symm i k]
    ring
  rw [htr1, htr2, htr3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- **Magnus fourth-moment formula (symmetric matrix)**: when `S : Matrix (Fin n) (Fin n) ℝ`
is symmetric (`hS : S.IsHermitian`) and `hCov : Cov.PosSemidef`,
`∫ x, ⟪x, S.toEuclideanLin x⟫ ^ 2 ∂(multivariateGaussian 0 Cov) =
(S * Cov).trace ^ 2 + 2 * ((S * Cov) ^ 2).trace`. -/
theorem integral_quadForm_sq_multivariateGaussian_isHermitian
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    {Cov : Matrix (Fin n) (Fin n) ℝ} (hCov : Cov.PosSemidef) :
    ∫ x, ⟪x, S.toEuclideanLin x⟫ ^ 2 ∂(multivariateGaussian 0 Cov) =
      (S * Cov).trace ^ 2 + 2 * ((S * Cov) ^ 2).trace := by
  rw [integral_quadForm_sq_multivariateGaussian_general S hCov]
  have hST : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq]
  have hmul : S * Cov * Sᵀ * Cov = (S * Cov) ^ 2 := by
    rw [hST, sq, Matrix.mul_assoc]
  rw [hmul]
  ring

/-- Shifted Magnus fourth-moment formula for a multivariate Gaussian `multivariateGaussian xStar P`
with mean `xStar` and positive-semidefinite covariance `P`. -/
theorem integral_quadForm_sub_sq_multivariateGaussian_isHermitian
    (xStar : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ∫ x, ⟪x - xStar, S.toEuclideanLin (x - xStar)⟫ ^ 2 ∂(multivariateGaussian xStar P) =
      (S * P).trace ^ 2 + 2 * ((S * P) ^ 2).trace := by
  have hmap : multivariateGaussian xStar P =
      (multivariateGaussian 0 P).map (fun ξ ↦ xStar + ξ) := by
    simp only [multivariateGaussian, zero_add]
    rw [Measure.map_map (measurable_const_add xStar) (by fun_prop)]
    rfl
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]
  exact integral_quadForm_sq_multivariateGaussian_isHermitian hS hP

/-- The `i`-th coordinate Hessian matrix of a vector field
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `xStar`, with entries
`H^i(x*)_{j,k} = ∂_j ∂_k f_i(x*)`. -/
def coordHessianMatrix (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z i) y (EuclideanSpace.single k 1)) xStar
      (EuclideanSpace.single j 1)

@[simp]
theorem coordHessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    coordHessianMatrix f xStar i j k =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z i) y (EuclideanSpace.single k 1)) xStar
        (EuclideanSpace.single j 1) :=
  rfl

/-- Symmetry (Hermitianness) of the coordinate Hessian matrix `coordHessianMatrix f xStar i`
when the `i`-th coordinate map `z ↦ f z i` is twice continuously differentiable at `xStar`. -/
theorem isHermitian_coordHessianMatrix
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hf : ContDiffAt ℝ 2 (fun z ↦ f z i) xStar) :
    (coordHessianMatrix f xStar i).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, coordHessianMatrix_apply]
  exact TauCeti.fderiv_fderiv_apply_comm hf (by simp)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

/-- Bilinear pairing of the second Fréchet derivative of `z ↦ f z i` at `xStar` with vectors
`v` and `w` in terms of `coordHessianMatrix f xStar i`. -/
theorem secondFDeriv_apply_eq_inner_coordHessianMatrix
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hf : ContDiffAt ℝ 2 (fun z ↦ f z i) xStar)
    (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) xStar v w =
      ⟪v, (coordHessianMatrix f xStar i).toEuclideanLin w⟫ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ f z i)) xStar :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  conv_lhs =>
    rw [← sum_smul_euclideanSpace_single v, ← sum_smul_euclideanSpace_single w]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hclm : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z i) y (EuclideanSpace.single k 1)) xStar
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ f z i)) xStar
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp
      xStar hD.hasFDerivAt).fderiv
    exact congrArg (fun φ ↦ φ (EuclideanSpace.single j 1)) hcomp
  simp only [coordHessianMatrix_apply, hclm]
  ring

/-- Closed-form second-order Gaussian relative entropy rate upper bound under isotropic diffusion
`D = σ^2 I`: `klRateGaussianClosedForm σ H P =
(1 / (8 * σ^2)) * ∑ i, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)`. -/
def klRateGaussianClosedForm (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (8 * σ ^ 2)) * ∑ i : Fin n, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace)

theorem klRateGaussianClosedForm_def (σ : ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    klRateGaussianClosedForm σ H P =
      (1 / (8 * σ ^ 2)) * ∑ i : Fin n, ((H i * P).trace ^ 2 + 2 * ((H i * P) ^ 2).trace) :=
  rfl

private theorem inv_smul_one_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem smul_one_toEuclideanLin {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin y = c • y := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- **Closed-form Gaussian relative entropy rate bound**: for isotropic diffusion
`D = (σ ^ 2) • 1` (`σ ≠ 0`), Gaussian reference distribution `multivariateGaussian xStar P`
(`hP : P.PosSemidef`), symmetric coordinate Hessians `hH : ∀ i, (H i).IsHermitian`, and
second-order Taylor remainder `q x = (1 / 2) [⟪x - x*, H^i (x - x*)⟫]ᵢ`,
`klRateSurrogate D (fun x ↦ fHat x + q x) fHat (multivariateGaussian xStar P) =
klRateGaussianClosedForm σ H P`. -/
theorem klRateSurrogate_secondOrder_eq
    {σ : ℝ} (hσ : σ ≠ 0)
    (xStar : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i : Fin n, (H i).IsHermitian)
    (fHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    let D : Matrix (Fin n) (Fin n) ℝ := (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm
        fun i ↦ (1 / 2 : ℝ) * ⟪x - xStar, (H i).toEuclideanLin (x - xStar)⟫
    klRateSurrogate D (fun x ↦ fHat x + q x) fHat (multivariateGaussian xStar P) =
      klRateGaussianClosedForm σ H P := by
  intro D q
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hD_inv : D⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := inv_smul_one_eq hσ2
  have hq_quad : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪(fHat x + q x) - fHat x, D⁻¹.toEuclideanLin ((fHat x + q x) - fHat x)⟫ =
        (σ ^ 2)⁻¹ * ((1 / 4 : ℝ) *
          ∑ i : Fin n, ⟪x - xStar, (H i).toEuclideanLin (x - xStar)⟫ ^ 2) := by
    intro x
    rw [add_sub_cancel_left, hD_inv, smul_one_toEuclideanLin, inner_smul_right, PiLp.inner_apply]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, q, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    ring
  unfold klRateSurrogate klRateGaussianClosedForm
  simp_rw [hq_quad, integral_const_mul]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_quadForm_sq_multivariateGaussian xStar (H i) P]
  have hconst : (1 / 2 : ℝ) * ((σ ^ 2)⁻¹ * ((1 / 4 : ℝ) *
      ∑ i : Fin n, ∫ x, ⟪x - xStar, (H i).toEuclideanLin (x - xStar)⟫ ^ 2
        ∂(multivariateGaussian xStar P))) =
      (1 / (8 * σ ^ 2)) *
      ∑ i : Fin n, ∫ x, ⟪x - xStar, (H i).toEuclideanLin (x - xStar)⟫ ^ 2
        ∂(multivariateGaussian xStar P) := by
    ring
  rw [hconst]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦
    integral_quadForm_sub_sq_multivariateGaussian_isHermitian xStar (hH i) hP

/-- Nonnegativity of `klRateGaussianClosedForm σ H P` whenever `H i` is symmetric for each `i`
and `P` is positive semidefinite. -/
theorem klRateGaussianClosedForm_nonneg (σ : ℝ)
    {H : Fin n → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i : Fin n, (H i).IsHermitian)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    0 ≤ klRateGaussianClosedForm σ H P := by
  unfold klRateGaussianClosedForm
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [← integral_quadForm_sq_multivariateGaussian_isHermitian (hH i) hP]
  exact integral_nonneg fun x ↦ sq_nonneg _

end MagnusGaussianMoment

end Papers.arxiv_2607_16914
