module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sun, "Gaussian Normalized Coordinates
   and Risk-Neutral CDF Deformations", arXiv:2609.14212 (v1), https://arxiv.org/abs/2609.14212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14212.GaussianDeformation
public import Papers.arxiv_2609_14212.BreedenLitzenberger
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bachelier Normalized Coordinates and Reciprocal-Scale Linearization

This module formalizes the Bachelier normalized-coordinate analysis from Jian Sun, *Gaussian
Normalized Coordinates and Risk-Neutral CDF Deformations* (`arXiv:2609.14212v1`, Section 3).

For a forward $F \in \mathbb{R}$ and total normal implied standard deviation $s(K) > 0$, the
Bachelier normalized coordinate is $y(K) = (K - F) / s(K)$, and the undiscounted Bachelier call and
put prices are $C(K) = s(K)\,c(y(K))$ and $P(K) = s(K)\,p(y(K))$ in terms of the unit-scale
kernels
$$c(y) = \phi(y) - y\,\Phi(-y), \qquad p(y) = \phi(y) + y\,\Phi(y).$$
In the inverse strike parameterization $K = K(y)$, differentiating $C(K)$ and combining with the
Breeden–Litzenberger identity shows that the Gaussian CDF deformation $\eta(y)$ is identically the
strike slope $s'(K(y))$ of total normal implied standard deviation:
$$h(y) = \mathbb{Q}(S_T \le K(y)) = \Phi(y) + \phi(y)\,\eta(y), \qquad
  \eta(y) = s'(K(y)).$$

Passing to the reciprocal implied scale $q(y) = 1 / s(K(y))$ so that $K(y) = F + y / q(y)$, the
increasing-coordinate condition $K'(y) > 0$ reads $q(y) - y\,q'(y) > 0$, and the Gaussian-relative
density deformation $\mathcal{M}_y(\eta)$ and call convexity $C''(K)$ linearize through the
second-order differential operator $\mathcal{L}q = q'' + y\,q' - q$:
$$\mathcal{M}_y(\eta) = -\frac{q(y)\,\mathcal{L}q(y)}{(q(y) - y\,q'(y))^2}, \qquad
  C''(K) = -\frac{\phi(y)\,q(y)^3}{(q(y) - y\,q'(y))^3}\,\mathcal{L}q(y).$$
Hence butterfly convexity $C''(K) \ge 0$ is equivalent to the linear differential inequality
$\mathcal{L}q \le 0$. Moreover, $c$ and $p$ form a fundamental pair for $\mathcal{L}q = 0$ with
Wronskian $W(c, p)(y) = \phi(y) > 0$, spanning all zero-density profiles on any nondegenerate
convex interval.

## Main declarations

- `bachelierCallKernel`, `bachelierPutKernel`, `bachelierCoord`, `bachelierCallPrice`,
  `bachelierPutPrice`: unit-scale Bachelier kernels, normalized coordinate, and option prices,
  together with put-call parity, closed-form representations, derivatives, and smoothness.
- `hasDerivAt_bachelierCallPrice`, `deriv_bachelierCallPrice`, `bachelier_cdf_deformation`,
  `bachelier_prob_cdf_deformation`: Bachelier call strike derivative and identification of the
  risk-neutral CDF deformation $\eta(y)$ with $s'(K(y))$.
- `bachelierLinearOp`, `bachelierStrikeFromQ`, `hasDerivAt_bachelierStrikeFromQ`,
  `bachelier_reciprocal_scale_of_inverse`, `bachelier_reciprocal_scale`,
  `bachelier_linear_butterfly_criterion`: reciprocal-scale operator $\mathcal{L}q$, explicit and
  implicit-function-theorem formulations of the density deformation and call convexity formulas,
  and equivalence between butterfly convexity and $\mathcal{L}q \le 0$.
- `bachelierLinearOp_bachelierCallKernel`, `bachelierLinearOp_bachelierPutKernel`,
  `wronskian_bachelierCallKernel_bachelierPutKernel`,
  `bachelierLinearOp_eq_zero_on_convex_iff`, `bachelierLinearOp_eq_zero_iff`: fundamental solutions,
  Wronskian identity, classification of solutions to $\mathcal{L}q = 0$, constant normal volatility
  benchmark, and an explicit non-Gaussian skewed witness.

## Source correspondence

`Gaussian_Normalized_Coordinates.tex` (`\label{sec:bachelier}`):
- `\label{eq:bachelier-implied-s}`, `\label{eq:bachelier-y}`, `\label{eq:bachelier-kernels}`:
  `bachelierCallKernel`, `bachelierPutKernel`, `bachelierCoord`, `bachelierCallPrice`,
  `bachelierPutPrice`, `bachelierPutKernel_sub_bachelierCallKernel`,
  `bachelierPutPrice_sub_bachelierCallPrice`, `bachelierCallPrice_eq`, `bachelierPutPrice_eq`.
- `\label{prop:bachelier-cdf}` and `\label{eq:bachelier-h-def}`–`\label{eq:bachelier-eta-cdf}`:
  `hasDerivAt_bachelierCallPrice`, `deriv_bachelierCallPrice`, `bachelier_cdf_deformation`,
  `bachelier_prob_cdf_deformation`.
- `\label{eq:K-y-q}`, `\label{eq:K-y-derivative}`, `\label{prop:bachelier-M}`
  (`\label{eq:bachelier-eta-q}`–`\label{eq:bachelier-density-q}`), `\label{thm:bachelier-linear}`,
  and `\label{eq:L-operator}`: `bachelierLinearOp`, `bachelierStrikeFromQ`,
  `hasDerivAt_bachelierStrikeFromQ`, `bachelier_reciprocal_scale_of_inverse`,
  `bachelier_reciprocal_scale`, `bachelier_linear_butterfly_criterion`.
- `\label{prop:bachelier-fundamental}` (`\label{eq:wronskian}`, `\label{eq:q-equality}`) and
  Example 3.5: `bachelierLinearOp_bachelierCallKernel`, `bachelierLinearOp_bachelierPutKernel`,
  `wronskian_bachelierCallKernel_bachelierPutKernel`, `bachelierLinearOp_eq_zero_on_convex_iff`,
  `bachelierLinearOp_eq_zero_iff`, `bachelier_const_volatility_example`,
  `bachelier_skewed_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2609_14212

/-! ### Unit-scale Bachelier kernels and prices -/

/-- Unit-scale Bachelier call kernel $c(y) = \phi(y) - y\,\Phi(-y)$. -/
def bachelierCallKernel (y : ℝ) : ℝ :=
  stdNormPDF y - y * stdNormCDF (-y)

/-- Defining formula for `bachelierCallKernel`. -/
theorem bachelierCallKernel_def (y : ℝ) :
    bachelierCallKernel y = stdNormPDF y - y * stdNormCDF (-y) :=
  rfl

/-- Unit-scale Bachelier put kernel $p(y) = \phi(y) + y\,\Phi(y)$. -/
def bachelierPutKernel (y : ℝ) : ℝ :=
  stdNormPDF y + y * stdNormCDF y

/-- Defining formula for `bachelierPutKernel`. -/
theorem bachelierPutKernel_def (y : ℝ) :
    bachelierPutKernel y = stdNormPDF y + y * stdNormCDF y :=
  rfl

/-- Bachelier normalized coordinate $y(K) = (K - F) / s(K)$ for forward $F$ and total normal
implied standard deviation $s(K)$. -/
def bachelierCoord (F : ℝ) (s : ℝ → ℝ) (K : ℝ) : ℝ :=
  (K - F) / s K

/-- Defining formula for `bachelierCoord`. -/
theorem bachelierCoord_def (F : ℝ) (s : ℝ → ℝ) (K : ℝ) :
    bachelierCoord F s K = (K - F) / s K :=
  rfl

/-- Undiscounted Bachelier call price $C(K) = s(K)\,c((K - F) / s(K))$. -/
def bachelierCallPrice (F : ℝ) (s : ℝ → ℝ) (K : ℝ) : ℝ :=
  s K * bachelierCallKernel (bachelierCoord F s K)

/-- Defining formula for `bachelierCallPrice`. -/
theorem bachelierCallPrice_def (F : ℝ) (s : ℝ → ℝ) (K : ℝ) :
    bachelierCallPrice F s K = s K * bachelierCallKernel (bachelierCoord F s K) :=
  rfl

/-- Undiscounted Bachelier put price $P(K) = s(K)\,p((K - F) / s(K))$. -/
def bachelierPutPrice (F : ℝ) (s : ℝ → ℝ) (K : ℝ) : ℝ :=
  s K * bachelierPutKernel (bachelierCoord F s K)

/-- Defining formula for `bachelierPutPrice`. -/
theorem bachelierPutPrice_def (F : ℝ) (s : ℝ → ℝ) (K : ℝ) :
    bachelierPutPrice F s K = s K * bachelierPutKernel (bachelierCoord F s K) :=
  rfl

/-- Unit-scale Bachelier put-call parity: $p(y) - c(y) = y$. -/
theorem bachelierPutKernel_sub_bachelierCallKernel (y : ℝ) :
    bachelierPutKernel y - bachelierCallKernel y = y := by
  rw [bachelierPutKernel_def, bachelierCallKernel_def, stdNormCDF_neg]
  ring

/-- Bachelier put-call parity: $P(K) - C(K) = K - F$ whenever $s(K) \ne 0$. -/
theorem bachelierPutPrice_sub_bachelierCallPrice {F : ℝ} {s : ℝ → ℝ} {K : ℝ} (hs : s K ≠ 0) :
    bachelierPutPrice F s K - bachelierCallPrice F s K = K - F := by
  rw [bachelierPutPrice_def, bachelierCallPrice_def, ← mul_sub,
    bachelierPutKernel_sub_bachelierCallKernel, bachelierCoord_def, mul_div_cancel₀ _ hs]

/-- Closed-form Bachelier call pricing formula:
$C(K) = (F - K)\,\Phi((F - K)/s(K)) + s(K)\,\phi((F - K)/s(K))$ whenever $s(K) \ne 0$. -/
theorem bachelierCallPrice_eq {F : ℝ} {s : ℝ → ℝ} {K : ℝ} (hs : s K ≠ 0) :
    bachelierCallPrice F s K =
      (F - K) * stdNormCDF ((F - K) / s K) + s K * stdNormPDF ((F - K) / s K) := by
  have hneg : -((K - F) / s K) = (F - K) / s K := by
    rw [← neg_div, neg_sub]
  have hpdf : stdNormPDF ((K - F) / s K) = stdNormPDF ((F - K) / s K) := by
    rw [← stdNormPDF_neg, hneg]
  rw [bachelierCallPrice_def, bachelierCallKernel_def, bachelierCoord_def, hneg, hpdf]
  field_simp [hs]
  ring

/-- Closed-form Bachelier put pricing formula:
$P(K) = (K - F)\,\Phi((K - F)/s(K)) + s(K)\,\phi((K - F)/s(K))$ whenever $s(K) \ne 0$. -/
theorem bachelierPutPrice_eq {F : ℝ} {s : ℝ → ℝ} {K : ℝ} (hs : s K ≠ 0) :
    bachelierPutPrice F s K =
      (K - F) * stdNormCDF ((K - F) / s K) + s K * stdNormPDF ((K - F) / s K) := by
  rw [bachelierPutPrice_def, bachelierPutKernel_def, bachelierCoord_def]
  field_simp [hs]
  ring

/-- First derivative of the unit-scale Bachelier call kernel: $c'(y) = -\Phi(-y)$. -/
theorem hasDerivAt_bachelierCallKernel (y : ℝ) :
    HasDerivAt bachelierCallKernel (-stdNormCDF (-y)) y := by
  have hcdf_neg : HasDerivAt (fun x ↦ stdNormCDF (-x)) (-stdNormPDF y) y := by
    have h0 := (hasDerivAt_stdNormCDF (-y)).comp y (hasDerivAt_neg y)
    rw [stdNormPDF_neg] at h0
    exact h0.congr_deriv (by ring)
  have hmul : HasDerivAt (fun x ↦ x * stdNormCDF (-x))
      (1 * stdNormCDF (-y) + y * (-stdNormPDF y)) y :=
    (hasDerivAt_id y).fun_mul hcdf_neg
  have hsub := (hasDerivAt_stdNormPDF y).fun_sub hmul
  rw [funext bachelierCallKernel_def]
  exact hsub.congr_deriv (by ring)

/-- Pointwise `deriv` formula for `bachelierCallKernel`. -/
@[simp]
theorem deriv_bachelierCallKernel (y : ℝ) :
    deriv bachelierCallKernel y = -stdNormCDF (-y) :=
  (hasDerivAt_bachelierCallKernel y).deriv

/-- Second derivative of the unit-scale Bachelier call kernel: $c''(y) = \phi(y)$. -/
theorem hasDerivAt_deriv_bachelierCallKernel (y : ℝ) :
    HasDerivAt (deriv bachelierCallKernel) (stdNormPDF y) y := by
  have h0 := ((hasDerivAt_stdNormCDF (-y)).comp y (hasDerivAt_neg y)).neg
  rw [stdNormPDF_neg] at h0
  rw [funext deriv_bachelierCallKernel]
  exact h0.congr_deriv (by ring)

/-- Pointwise second `deriv` formula for `bachelierCallKernel`. -/
@[simp]
theorem deriv_deriv_bachelierCallKernel (y : ℝ) :
    deriv (deriv bachelierCallKernel) y = stdNormPDF y :=
  (hasDerivAt_deriv_bachelierCallKernel y).deriv

/-- First derivative of the unit-scale Bachelier put kernel: $p'(y) = \Phi(y)$. -/
theorem hasDerivAt_bachelierPutKernel (y : ℝ) :
    HasDerivAt bachelierPutKernel (stdNormCDF y) y := by
  have hmul : HasDerivAt (fun x ↦ x * stdNormCDF x)
      (1 * stdNormCDF y + y * stdNormPDF y) y :=
    (hasDerivAt_id y).fun_mul (hasDerivAt_stdNormCDF y)
  have hadd := (hasDerivAt_stdNormPDF y).fun_add hmul
  rw [funext bachelierPutKernel_def]
  exact hadd.congr_deriv (by ring)

/-- Pointwise `deriv` formula for `bachelierPutKernel`. -/
@[simp]
theorem deriv_bachelierPutKernel (y : ℝ) :
    deriv bachelierPutKernel y = stdNormCDF y :=
  (hasDerivAt_bachelierPutKernel y).deriv

/-- Second derivative of the unit-scale Bachelier put kernel: $p''(y) = \phi(y)$. -/
theorem hasDerivAt_deriv_bachelierPutKernel (y : ℝ) :
    HasDerivAt (deriv bachelierPutKernel) (stdNormPDF y) y := by
  rw [funext deriv_bachelierPutKernel]
  exact hasDerivAt_stdNormCDF y

/-- Pointwise second `deriv` formula for `bachelierPutKernel`. -/
@[simp]
theorem deriv_deriv_bachelierPutKernel (y : ℝ) :
    deriv (deriv bachelierPutKernel) y = stdNormPDF y :=
  (hasDerivAt_deriv_bachelierPutKernel y).deriv

/-- Smoothness of `bachelierCallKernel` ($C^n$ for all $n \in \mathbb{N}_\infty$). -/
@[fun_prop]
theorem contDiff_bachelierCallKernel {n : ℕ∞} : ContDiff ℝ n bachelierCallKernel := by
  rw [funext bachelierCallKernel_def]
  exact (contDiff_stdNormPDF (n := n)).sub
    (contDiff_id.mul (contDiff_stdNormCDF.comp contDiff_neg))

/-- Differentiability of `bachelierCallKernel`. -/
@[fun_prop]
theorem differentiable_bachelierCallKernel : Differentiable ℝ bachelierCallKernel :=
  fun y ↦ (hasDerivAt_bachelierCallKernel y).differentiableAt

/-- Continuity of `bachelierCallKernel`. -/
@[fun_prop]
theorem continuous_bachelierCallKernel : Continuous bachelierCallKernel :=
  differentiable_bachelierCallKernel.continuous

/-- Smoothness of `bachelierPutKernel` ($C^n$ for all $n \in \mathbb{N}_\infty$). -/
@[fun_prop]
theorem contDiff_bachelierPutKernel {n : ℕ∞} : ContDiff ℝ n bachelierPutKernel := by
  rw [funext bachelierPutKernel_def]
  exact (contDiff_stdNormPDF (n := n)).add (contDiff_id.mul contDiff_stdNormCDF)

/-- Differentiability of `bachelierPutKernel`. -/
@[fun_prop]
theorem differentiable_bachelierPutKernel : Differentiable ℝ bachelierPutKernel :=
  fun y ↦ (hasDerivAt_bachelierPutKernel y).differentiableAt

/-- Continuity of `bachelierPutKernel`. -/
@[fun_prop]
theorem continuous_bachelierPutKernel : Continuous bachelierPutKernel :=
  differentiable_bachelierPutKernel.continuous

/-! ### Bachelier call derivative and CDF deformation -/

/-- Derivative of the Bachelier normalized coordinate $y(K) = (K - F) / s(K)$ with respect to
strike $K$. -/
theorem hasDerivAt_bachelierCoord {F : ℝ} {s : ℝ → ℝ} {K s' : ℝ}
    (hs : HasDerivAt s s' K) (hs_ne : s K ≠ 0) :
    HasDerivAt (bachelierCoord F s) ((s K - (K - F) * s') / s K ^ 2) K := by
  have hnum : HasDerivAt (fun x ↦ x - F) 1 K := (hasDerivAt_id K).sub_const F
  have hdiv := hnum.fun_div hs hs_ne
  rw [funext (bachelierCoord_def F s)]
  exact hdiv.congr_deriv (by ring)

/-- Strike derivative of the Bachelier call price:
$C'(K) = s'(K)\,\phi(y(K)) - \Phi(-y(K))$ whenever $s$ has derivative $s'$ at $K$ and
$s(K) \ne 0$. -/
theorem hasDerivAt_bachelierCallPrice {F : ℝ} {s : ℝ → ℝ} {K s' : ℝ}
    (hs : HasDerivAt s s' K) (hs_ne : s K ≠ 0) :
    HasDerivAt (bachelierCallPrice F s)
      (s' * stdNormPDF (bachelierCoord F s K) - stdNormCDF (-bachelierCoord F s K)) K := by
  have hcoord := hasDerivAt_bachelierCoord (F := F) hs hs_ne
  have hkern : HasDerivAt (fun x ↦ bachelierCallKernel (bachelierCoord F s x))
      (-stdNormCDF (-bachelierCoord F s K) * ((s K - (K - F) * s') / s K ^ 2)) K :=
    (hasDerivAt_bachelierCallKernel (bachelierCoord F s K)).comp K hcoord
  have hmul := hs.fun_mul hkern
  have hderiv_eq :
      s' * bachelierCallKernel (bachelierCoord F s K) +
        s K * (-stdNormCDF (-bachelierCoord F s K) * ((s K - (K - F) * s') / s K ^ 2)) =
      s' * stdNormPDF (bachelierCoord F s K) - stdNormCDF (-bachelierCoord F s K) := by
    rw [bachelierCallKernel_def, bachelierCoord_def]
    field_simp [hs_ne]
    ring
  rw [funext (bachelierCallPrice_def F s)]
  exact hmul.congr_deriv hderiv_eq

/-- Pointwise `deriv` formula for `bachelierCallPrice`:
`deriv (bachelierCallPrice F s) K = deriv s K * φ(y(K)) - Φ(-y(K))`. -/
theorem deriv_bachelierCallPrice {F : ℝ} {s : ℝ → ℝ} {K : ℝ}
    (hs : DifferentiableAt ℝ s K) (hs_ne : s K ≠ 0) :
    deriv (bachelierCallPrice F s) K =
      deriv s K * stdNormPDF (bachelierCoord F s K) - stdNormCDF (-bachelierCoord F s K) :=
  (hasDerivAt_bachelierCallPrice hs.hasDerivAt hs_ne).deriv

/-- Analytic Bachelier CDF deformation identity: for an inverse strike map $K(y)$ satisfying
$y(K(y)) = y$ and $\eta(y) = s'(K(y))$, the call-implied CDF $h(y) = 1 + C'(K(y))$ satisfies
$h(y) = \Phi(y) + \phi(y)\,\eta(y)$ and $\eta(y) = (h(y) - \Phi(y)) / \phi(y)$. -/
theorem bachelier_cdf_deformation {F : ℝ} {s K_of_y : ℝ → ℝ} {y : ℝ}
    (hs : DifferentiableAt ℝ s (K_of_y y)) (hs_ne : s (K_of_y y) ≠ 0)
    (hinv : bachelierCoord F s (K_of_y y) = y) :
    let η : ℝ → ℝ := fun u ↦ deriv s (K_of_y u)
    let h : ℝ → ℝ := fun u ↦ 1 + deriv (bachelierCallPrice F s) (K_of_y u)
    h y = cdfFromGaussianDeformation η y ∧ η y = gaussianCDFDeformation h y := by
  intro η h
  have hh : h y = cdfFromGaussianDeformation η y := by
    dsimp only [h, η]
    rw [deriv_bachelierCallPrice hs hs_ne, hinv, cdfFromGaussianDeformation_def, stdNormCDF_neg]
    ring
  exact ⟨hh, (cdfFromGaussianDeformation_eq_iff h η y).mp hh.symm⟩

/-- Measure-theoretic Bachelier risk-neutral CDF deformation identity: when the call expectation
`callExpectation Q S` matches the Bachelier call price formula (locally near $K(y)$ or globally),
the risk-neutral CDF $h(y) = \mathbb{Q}(S \le K(y))$ satisfies
$h(y) = \Phi(y) + \phi(y)\,\eta(y)$ and $\eta(y) = (h(y) - \Phi(y)) / \phi(y)$ with
$\eta(y) = s'(K(y))$. -/
theorem bachelier_prob_cdf_deformation_eventually {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q)
    {F : ℝ} {s K_of_y : ℝ → ℝ} {y : ℝ}
    (hprice : callExpectation Q S =ᶠ[nhds (K_of_y y)] bachelierCallPrice F s)
    (hs : DifferentiableAt ℝ s (K_of_y y)) (hs_ne : s (K_of_y y) ≠ 0)
    (hinv : bachelierCoord F s (K_of_y y) = y) :
    let η : ℝ → ℝ := fun u ↦ deriv s (K_of_y u)
    let h : ℝ → ℝ := fun u ↦ Q.real {ω | S ω ≤ K_of_y u}
    h y = cdfFromGaussianDeformation η y ∧ η y = gaussianCDFDeformation h y := by
  intro η h
  have hC_hasDeriv : HasDerivAt (callExpectation Q S)
      (deriv s (K_of_y y) * stdNormPDF (bachelierCoord F s (K_of_y y)) -
        stdNormCDF (-bachelierCoord F s (K_of_y y))) (K_of_y y) :=
    (hasDerivAt_bachelierCallPrice hs.hasDerivAt hs_ne).congr_of_eventuallyEq hprice
  have hprob : Q.real {ω | S ω ≤ K_of_y y} =
      1 + deriv (bachelierCallPrice F s) (K_of_y y) := by
    rw [← one_add_deriv_callExpectation_eq_prob hS (K_of_y y) hC_hasDeriv.differentiableAt,
      hC_hasDeriv.deriv, deriv_bachelierCallPrice hs hs_ne]
  have hmain := bachelier_cdf_deformation hs hs_ne hinv
  dsimp only at hmain
  have hh : h y = cdfFromGaussianDeformation η y := by
    dsimp only [h]
    rw [hprob]
    exact hmain.1
  exact ⟨hh, (cdfFromGaussianDeformation_eq_iff h η y).mp hh.symm⟩

/-- Global version of `bachelier_prob_cdf_deformation_eventually` when
`callExpectation Q S K = bachelierCallPrice F s K` holds for all strikes $K \in \mathbb{R}$. -/
theorem bachelier_prob_cdf_deformation {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q)
    {F : ℝ} {s K_of_y : ℝ → ℝ} {y : ℝ}
    (hprice : ∀ K, callExpectation Q S K = bachelierCallPrice F s K)
    (hs : DifferentiableAt ℝ s (K_of_y y)) (hs_ne : s (K_of_y y) ≠ 0)
    (hinv : bachelierCoord F s (K_of_y y) = y) :
    let η : ℝ → ℝ := fun u ↦ deriv s (K_of_y u)
    let h : ℝ → ℝ := fun u ↦ Q.real {ω | S ω ≤ K_of_y u}
    h y = cdfFromGaussianDeformation η y ∧ η y = gaussianCDFDeformation h y :=
  bachelier_prob_cdf_deformation_eventually hS (Eventually.of_forall hprice) hs hs_ne hinv

/-! ### Reciprocal implied scale and linear butterfly operator -/

/-- The second-order linear differential operator
$\mathcal{L}q(y) = q''(y) + y\,q'(y) - q(y)$ acting on reciprocal implied scale $q = 1 / s$. -/
def bachelierLinearOp (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv q) y + y * deriv q y - q y

/-- Defining formula for `bachelierLinearOp`. -/
theorem bachelierLinearOp_def (q : ℝ → ℝ) (y : ℝ) :
    bachelierLinearOp q y = deriv (deriv q) y + y * deriv q y - q y :=
  rfl

/-- Action of `bachelierLinearOp` on a constant function: $\mathcal{L}(c) = -c$. -/
@[simp]
theorem bachelierLinearOp_const (c y : ℝ) :
    bachelierLinearOp (fun _ ↦ c) y = -c := by
  rw [bachelierLinearOp_def, deriv_const', deriv_const', mul_zero, add_zero, zero_sub]

/-- Scalar homogeneity of `bachelierLinearOp`:
$\mathcal{L}(c\,q)(y) = c\,\mathcal{L}q(y)$. -/
theorem bachelierLinearOp_smul (c : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    bachelierLinearOp (fun x ↦ c * q x) y = c * bachelierLinearOp q y := by
  have h1 : deriv (fun x ↦ c * q x) = fun x ↦ c * deriv q x := by
    ext x
    exact deriv_const_mul_field c
  have h2 : deriv (deriv (fun x ↦ c * q x)) y = c * deriv (deriv q) y := by
    rw [h1]
    exact deriv_const_mul_field c
  rw [bachelierLinearOp_def, bachelierLinearOp_def, h2, h1]
  ring

/-- Additivity of `bachelierLinearOp` for functions differentiable near $y$ whose first
derivatives are differentiable at $y$. -/
theorem bachelierLinearOp_add {f g : ℝ → ℝ} {y : ℝ}
    (hf1 : ∀ᶠ x in nhds y, DifferentiableAt ℝ f x) (hf2 : DifferentiableAt ℝ (deriv f) y)
    (hg1 : ∀ᶠ x in nhds y, DifferentiableAt ℝ g x) (hg2 : DifferentiableAt ℝ (deriv g) y) :
    bachelierLinearOp (fun x ↦ f x + g x) y =
      bachelierLinearOp f y + bachelierLinearOp g y := by
  have hderiv_eq : deriv (fun x ↦ f x + g x) =ᶠ[nhds y] fun x ↦ deriv f x + deriv g x := by
    filter_upwards [hf1, hg1] with x hfx hgx
    exact deriv_add hfx hgx
  have h1 : deriv (fun x ↦ f x + g x) y = deriv f y + deriv g y :=
    deriv_add hf1.self_of_nhds hg1.self_of_nhds
  have h2 : deriv (deriv (fun x ↦ f x + g x)) y =
      deriv (deriv f) y + deriv (deriv g) y := by
    rw [hderiv_eq.deriv_eq]
    exact deriv_add hf2 hg2
  rw [bachelierLinearOp_def, bachelierLinearOp_def, bachelierLinearOp_def, h1, h2]
  ring

/-- Additivity of `bachelierLinearOp` for $C^2$ functions at $y$. -/
theorem bachelierLinearOp_add_of_contDiffAt {f g : ℝ → ℝ} {y : ℝ}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    bachelierLinearOp (fun x ↦ f x + g x) y =
      bachelierLinearOp f y + bachelierLinearOp g y := by
  have hf1 : ∀ᶠ x in nhds y, DifferentiableAt ℝ f x :=
    (hf.eventually (by decide)).mono fun x hx ↦ hx.differentiableAt (by decide)
  have hg1 : ∀ᶠ x in nhds y, DifferentiableAt ℝ g x :=
    (hg.eventually (by decide)).mono fun x hx ↦ hx.differentiableAt (by decide)
  have hf2 : DifferentiableAt ℝ (deriv f) y :=
    (hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hg2 : DifferentiableAt ℝ (deriv g) y :=
    (hg.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  exact bachelierLinearOp_add hf1 hf2 hg1 hg2

/-- Strike parameterization $K(y) = F + y / q(y)$ in terms of forward $F$ and reciprocal
implied scale $q(y) = 1 / s(y)$. -/
def bachelierStrikeFromQ (F : ℝ) (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  F + y / q y

/-- Defining formula for `bachelierStrikeFromQ`. -/
theorem bachelierStrikeFromQ_def (F : ℝ) (q : ℝ → ℝ) (y : ℝ) :
    bachelierStrikeFromQ F q y = F + y / q y :=
  rfl

/-- Derivative of $K(y) = F + y / q(y)$:
$K'(y) = (q(y) - y\,q'(y)) / q(y)^2$ whenever $q$ has derivative $q'$ at $y$ and $q(y) \ne 0$. -/
theorem hasDerivAt_bachelierStrikeFromQ {F : ℝ} {q : ℝ → ℝ} {y q' : ℝ}
    (hq : HasDerivAt q q' y) (hq_ne : q y ≠ 0) :
    HasDerivAt (bachelierStrikeFromQ F q) ((q y - y * q') / q y ^ 2) y := by
  have hdiv : HasDerivAt (fun u ↦ u / q u) ((1 * q y - y * q') / q y ^ 2) y :=
    (hasDerivAt_id y).fun_div hq hq_ne
  have hadd := hdiv.const_add F
  rw [funext (bachelierStrikeFromQ_def F q)]
  exact hadd.congr_deriv (by ring)

/-- Pointwise `deriv` formula for `bachelierStrikeFromQ`. -/
theorem deriv_bachelierStrikeFromQ {F : ℝ} {q : ℝ → ℝ} {y : ℝ}
    (hq : DifferentiableAt ℝ q y) (hq_ne : q y ≠ 0) :
    deriv (bachelierStrikeFromQ F q) y = (q y - y * deriv q y) / q y ^ 2 :=
  (hasDerivAt_bachelierStrikeFromQ hq.hasDerivAt hq_ne).deriv

/-- Strict derivative of $K(y) = F + y / q(y)$ when $q$ is $C^2$ at $y$ and $q(y) \ne 0$. -/
theorem hasStrictDerivAt_bachelierStrikeFromQ {F : ℝ} {q : ℝ → ℝ} {y : ℝ}
    (hq : ContDiffAt ℝ 2 q y) (hq_ne : q y ≠ 0) :
    HasStrictDerivAt (bachelierStrikeFromQ F q) ((q y - y * deriv q y) / q y ^ 2) y := by
  have hg_c2 : ContDiffAt ℝ 2 (bachelierStrikeFromQ F q) y := by
    rw [funext (bachelierStrikeFromQ_def F q)]
    exact contDiffAt_const.add (contDiffAt_id.div hq hq_ne)
  exact hg_c2.hasStrictDerivAt
    (hasDerivAt_bachelierStrikeFromQ (hq.differentiableAt (by decide)).hasDerivAt hq_ne) (by decide)

private lemma contDiffAt_localInverse_of_contDiffAt {g : ℝ → ℝ} {g' y₀ : ℝ}
    (hg_c2 : ContDiffAt ℝ 2 g y₀) (hg_strict : HasStrictDerivAt g g' y₀) (hg' : g' ≠ 0) :
    ContDiffAt ℝ 2 (hg_strict.localInverse g g' y₀ hg') (g y₀) := by
  have hfderiv := hg_strict.hasStrictFDerivAt_equiv hg'
  exact hg_c2.to_localInverse hfderiv.hasFDerivAt (by decide)

/-- Reciprocal-scale formulas for Bachelier implied-volatility slope $\eta$, Gaussian-relative
density deformation $\mathcal{M}_y(\eta)$, and call convexity $C''(K)$ given an explicit local
inverse coordinate map $y_{\mathrm{of\_K}}$. -/
theorem bachelier_reciprocal_scale_of_inverse {F : ℝ} {q y_of_K : ℝ → ℝ} {y₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q y₀) (hq_pos : 0 < q y₀)
    (horient : 0 < q y₀ - y₀ * deriv q y₀)
    (hy_c2 : ContDiffAt ℝ 2 y_of_K (bachelierStrikeFromQ F q y₀))
    (hy_left : ∀ᶠ u in nhds y₀, y_of_K (bachelierStrikeFromQ F q u) = u)
    (hy_right : ∀ᶠ K in nhds (bachelierStrikeFromQ F q y₀),
      bachelierStrikeFromQ F q (y_of_K K) = K) :
    let K₀ := bachelierStrikeFromQ F q y₀
    let s : ℝ → ℝ := fun K ↦ 1 / q (y_of_K K)
    let η : ℝ → ℝ := fun y ↦ deriv s (bachelierStrikeFromQ F q y)
    let C : ℝ → ℝ := bachelierCallPrice F s
    η y₀ = -deriv q y₀ / (q y₀ - y₀ * deriv q y₀) ∧
    gaussianDensityDeformation η y₀ =
      -q y₀ * bachelierLinearOp q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 ∧
    deriv (deriv C) K₀ =
      -stdNormPDF y₀ * q y₀ ^ 3 / (q y₀ - y₀ * deriv q y₀) ^ 3 *
        bachelierLinearOp q y₀ := by
  intro K₀ s η C
  set g := bachelierStrikeFromQ F q
  have hq_cont : ContinuousAt q y₀ := hq.continuousAt
  have hq_ev_pos : ∀ᶠ u in nhds y₀, 0 < q u := hq_cont.eventually (lt_mem_nhds hq_pos)
  have hq_ev_diff : ∀ᶠ u in nhds y₀, DifferentiableAt ℝ q u :=
    (hq.eventually (by decide)).mono fun u hu ↦ hu.differentiableAt (by decide)
  have hq_d1_c1 : ContDiffAt ℝ 1 (deriv q) y₀ := hq.derivWithin (by decide)
  have hq_d1_diff : DifferentiableAt ℝ (deriv q) y₀ := hq_d1_c1.differentiableAt (by decide)
  have hq_d1_cont : ContinuousAt (deriv q) y₀ := hq_d1_c1.continuousAt
  have horient_cont : ContinuousAt (fun u ↦ q u - u * deriv q u) y₀ :=
    hq_cont.sub (continuousAt_id.mul hq_d1_cont)
  have horient_ev : ∀ᶠ u in nhds y₀, 0 < q u - u * deriv q u :=
    horient_cont.eventually (lt_mem_nhds horient)
  have hg_cont : ContinuousAt g y₀ :=
    continuousAt_const.add (continuousAt_id.div hq_cont hq_pos.ne')
  have hy_ev_diff : ∀ᶠ K in nhds K₀, DifferentiableAt ℝ y_of_K K :=
    (hy_c2.eventually (by decide)).mono fun K hK ↦ hK.differentiableAt (by decide)
  have hy_ev_diff_at_g : ∀ᶠ u in nhds y₀, DifferentiableAt ℝ y_of_K (g u) :=
    hg_cont.eventually hy_ev_diff
  have hη_ev : ∀ᶠ u in nhds y₀, η u = -deriv q u / (q u - u * deriv q u) := by
    filter_upwards [hy_left, eventually_eventually_nhds.mpr hy_left, hq_ev_pos, hq_ev_diff,
      horient_ev, hy_ev_diff_at_g] with
      u hu_left hu_left_ev hu_pos hu_diff hu_or hy_diff
    have hy_val : y_of_K (g u) = u := hu_left
    have hg_deriv : HasDerivAt g ((q u - u * deriv q u) / q u ^ 2) u :=
      hasDerivAt_bachelierStrikeFromQ hu_diff.hasDerivAt hu_pos.ne'
    have hcomp_id : HasDerivAt (fun x ↦ y_of_K (g x)) 1 u :=
      (hasDerivAt_id u).congr_of_eventuallyEq hu_left_ev
    have hy_deriv_val : deriv y_of_K (g u) = q u ^ 2 / (q u - u * deriv q u) := by
      have hchain := (hy_diff.hasDerivAt.comp u hg_deriv).unique hcomp_id
      rw [eq_div_iff hu_or.ne']
      have hne_q : q u ≠ 0 := hu_pos.ne'
      calc
        deriv y_of_K (g u) * (q u - u * deriv q u)
            = (deriv y_of_K (g u) * ((q u - u * deriv q u) / q u ^ 2)) * q u ^ 2 := by
              field_simp [hne_q]
        _ = 1 * q u ^ 2 := by rw [hchain]
        _ = q u ^ 2 := one_mul _
    have hs_deriv : HasDerivAt s (-deriv q u / (q u - u * deriv q u)) (g u) := by
      have hinv_q : HasDerivAt (fun y ↦ (q y)⁻¹) (-deriv q u / q u ^ 2) (y_of_K (g u)) := by
        rw [hy_val]
        exact (hu_diff.hasDerivAt.inv hu_pos.ne').congr_deriv (by ring)
      have hcomp_s := hinv_q.comp (g u) hy_diff.hasDerivAt
      have hmul_eq : (-deriv q u / q u ^ 2) * deriv y_of_K (g u) =
          -deriv q u / (q u - u * deriv q u) := by
        rw [hy_deriv_val]
        field_simp [hu_pos.ne', hu_or.ne']
      have hs_eq : s =ᶠ[nhds (g u)] (fun y ↦ (q y)⁻¹) ∘ y_of_K :=
        Eventually.of_forall fun K ↦ one_div (q (y_of_K K))
      exact (hcomp_s.congr_deriv hmul_eq).congr_of_eventuallyEq hs_eq
    dsimp only [η]
    exact hs_deriv.deriv
  have hη0 : η y₀ = -deriv q y₀ / (q y₀ - y₀ * deriv q y₀) := hη_ev.self_of_nhds
  have hq_diff0 : DifferentiableAt ℝ q y₀ := hq.differentiableAt (by decide)
  have hη_deriv0 : HasDerivAt η
      (-q y₀ * deriv (deriv q) y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2) y₀ := by
    have hnum : HasDerivAt (fun u ↦ -deriv q u) (-deriv (deriv q) y₀) y₀ :=
      hq_d1_diff.hasDerivAt.neg
    have hden : HasDerivAt (fun u ↦ q u - u * deriv q u)
        (deriv q y₀ - (1 * deriv q y₀ + y₀ * deriv (deriv q) y₀)) y₀ :=
      hq_diff0.hasDerivAt.sub ((hasDerivAt_id y₀).mul hq_d1_diff.hasDerivAt)
    have hdiv := hnum.div hden horient.ne'
    have hderiv_eq :
        (-deriv (deriv q) y₀ * (q y₀ - y₀ * deriv q y₀) -
          -deriv q y₀ * (deriv q y₀ - (1 * deriv q y₀ + y₀ * deriv (deriv q) y₀))) /
          (q y₀ - y₀ * deriv q y₀) ^ 2 =
        -q y₀ * deriv (deriv q) y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 := by
      field_simp [horient.ne']
      ring
    exact (hdiv.congr_deriv hderiv_eq).congr_of_eventuallyEq hη_ev
  have hm0 : gaussianDensityDeformation η y₀ =
      -q y₀ * bachelierLinearOp q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 := by
    rw [gaussianDensityDeformation_def, hη_deriv0.deriv, hη0, bachelierLinearOp_def]
    field_simp [horient.ne']
    ring
  have hy0_val : y_of_K K₀ = y₀ := hy_left.self_of_nhds
  have hq_ev_pos_K : ∀ᶠ K in nhds K₀, 0 < q (y_of_K K) := by
    have hcont_comp : ContinuousAt (fun K ↦ q (y_of_K K)) K₀ :=
      hq_cont.comp_of_eq hy_c2.continuousAt hy0_val
    exact hcont_comp.eventually (lt_mem_nhds (by simpa [hy0_val] using hq_pos))
  have hq_ev_diff_K : ∀ᶠ K in nhds K₀, DifferentiableAt ℝ q (y_of_K K) := by
    have htend : Tendsto y_of_K (nhds K₀) (nhds y₀) := by
      have h := hy_c2.continuousAt.tendsto
      rwa [hy0_val] at h
    exact htend.eventually hq_ev_diff
  have hC_deriv_ev : (fun K ↦ deriv C K) =ᶠ[nhds K₀]
      fun K ↦ cdfFromGaussianDeformation η (y_of_K K) - 1 := by
    filter_upwards [hy_right, hy_ev_diff, hq_ev_pos_K, hq_ev_diff_K] with
      K hK_right hK_ydiff hK_qpos hK_qdiff
    have hsK_diff : DifferentiableAt ℝ s K := by
      have hinv : DifferentiableAt ℝ (fun y ↦ (q y)⁻¹) (y_of_K K) :=
        hK_qdiff.inv hK_qpos.ne'
      simpa only [s, one_div, Function.comp_def] using hinv.comp K hK_ydiff
    have hsK_ne : s K ≠ 0 := by
      dsimp only [s]
      exact one_div_ne_zero hK_qpos.ne'
    have hcoordK : bachelierCoord F s K = y_of_K K := by
      have hK_eq : K - F = y_of_K K / q (y_of_K K) := by
        have h := hK_right
        change F + y_of_K K / q (y_of_K K) = K at h
        linarith
      rw [bachelierCoord_def, hK_eq]
      dsimp only [s]
      have hqK_ne : q (y_of_K K) ≠ 0 := hK_qpos.ne'
      field_simp [hqK_ne]
    have hdsK : deriv s K = η (y_of_K K) := by
      change deriv s K = deriv s (g (y_of_K K))
      rw [hK_right]
    dsimp only [C]
    rw [deriv_bachelierCallPrice hsK_diff hsK_ne, hcoordK, hdsK,
      cdfFromGaussianDeformation_def, stdNormCDF_neg]
    ring
  have hy_deriv0 : HasDerivAt y_of_K (q y₀ ^ 2 / (q y₀ - y₀ * deriv q y₀)) K₀ := by
    have hstrict0 := hasStrictDerivAt_bachelierStrikeFromQ (F := F) hq hq_pos.ne'
    have hcomp_id0 : HasDerivAt (fun x ↦ y_of_K (g x)) 1 y₀ :=
      (hasDerivAt_id y₀).congr_of_eventuallyEq hy_left
    have hyK_diff0 : DifferentiableAt ℝ y_of_K K₀ := hy_c2.differentiableAt (by decide)
    have hchain0 := (hyK_diff0.hasDerivAt.comp y₀ hstrict0.hasDerivAt).unique hcomp_id0
    have hderiv_val0 : deriv y_of_K K₀ = q y₀ ^ 2 / (q y₀ - y₀ * deriv q y₀) := by
      rw [eq_div_iff horient.ne']
      calc
        deriv y_of_K K₀ * (q y₀ - y₀ * deriv q y₀)
            = (deriv y_of_K K₀ * ((q y₀ - y₀ * deriv q y₀) / q y₀ ^ 2)) * q y₀ ^ 2 := by
              field_simp [hq_pos.ne']
        _ = 1 * q y₀ ^ 2 := by rw [hchain0]
        _ = q y₀ ^ 2 := one_mul _
    rw [← hderiv_val0]
    exact hyK_diff0.hasDerivAt
  have hcdf_deriv0 : HasDerivAt (cdfFromGaussianDeformation η)
      (stdNormPDF y₀ * gaussianDensityDeformation η y₀) (y_of_K K₀) := by
    have h0 := hasDerivAt_cdfFromGaussianDeformation hη_deriv0
    rw [hy0_val, gaussianDensityDeformation_def, hη_deriv0.deriv]
    exact h0
  have hC2_deriv : HasDerivAt (fun K ↦ cdfFromGaussianDeformation η (y_of_K K) - 1)
      ((stdNormPDF y₀ * gaussianDensityDeformation η y₀) *
        (q y₀ ^ 2 / (q y₀ - y₀ * deriv q y₀))) K₀ :=
    (hcdf_deriv0.comp K₀ hy_deriv0).sub_const 1
  have hC2_val : deriv (deriv C) K₀ =
      -stdNormPDF y₀ * q y₀ ^ 3 / (q y₀ - y₀ * deriv q y₀) ^ 3 *
        bachelierLinearOp q y₀ := by
    rw [hC_deriv_ev.deriv_eq, hC2_deriv.deriv, hm0]
    field_simp [horient.ne']
  exact ⟨hη0, hm0, hC2_val⟩

/-- Reciprocal-scale representation of Bachelier implied-volatility slope $\eta(y)$,
Gaussian-relative density deformation $m(y) = \mathcal{M}_y(\eta)$, and call second strike
derivative $C''(K)$ via the Inverse Function Theorem on $K(y) = F + y / q(y)$. -/
theorem bachelier_reciprocal_scale {F : ℝ} {q : ℝ → ℝ} {y₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q y₀) (hq_pos : 0 < q y₀)
    (horient : 0 < q y₀ - y₀ * deriv q y₀) :
    let g := bachelierStrikeFromQ F q
    let g' := (q y₀ - y₀ * deriv q y₀) / q y₀ ^ 2
    let hg_strict := hasStrictDerivAt_bachelierStrikeFromQ (F := F) hq hq_pos.ne'
    let hg'_ne : g' ≠ 0 := (div_pos horient (sq_pos_of_pos hq_pos)).ne'
    let y_of_K := hg_strict.localInverse g g' y₀ hg'_ne
    let K₀ := g y₀
    let s : ℝ → ℝ := fun K ↦ 1 / q (y_of_K K)
    let η : ℝ → ℝ := fun y ↦ deriv s (g y)
    let C : ℝ → ℝ := bachelierCallPrice F s
    η y₀ = -deriv q y₀ / (q y₀ - y₀ * deriv q y₀) ∧
    gaussianDensityDeformation η y₀ =
      -q y₀ * bachelierLinearOp q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 ∧
    deriv (deriv C) K₀ =
      -stdNormPDF y₀ * q y₀ ^ 3 / (q y₀ - y₀ * deriv q y₀) ^ 3 *
        bachelierLinearOp q y₀ := by
  intro g g' hg_strict hg'_ne y_of_K K₀ s η C
  have hg_c2 : ContDiffAt ℝ 2 (bachelierStrikeFromQ F q) y₀ := by
    rw [funext (bachelierStrikeFromQ_def F q)]
    exact contDiffAt_const.add (contDiffAt_id.div hq hq_pos.ne')
  have hy_c2 : ContDiffAt ℝ 2 y_of_K K₀ :=
    contDiffAt_localInverse_of_contDiffAt hg_c2 hg_strict hg'_ne
  have hy_left : ∀ᶠ u in nhds y₀, y_of_K (bachelierStrikeFromQ F q u) = u :=
    hg_strict.eventually_left_inverse hg'_ne
  have hy_right : ∀ᶠ K in nhds K₀, bachelierStrikeFromQ F q (y_of_K K) = K :=
    hg_strict.eventually_right_inverse hg'_ne
  exact bachelier_reciprocal_scale_of_inverse hq hq_pos horient hy_c2 hy_left hy_right

/-- **Bachelier linear butterfly criterion**: under $q(y_0) > 0$ and $q(y_0) - y_0 q'(y_0) > 0$,
butterfly convexity $C''(K_0) \ge 0$ and density nonnegativity $\mathcal{M}_{y_0}(\eta) \ge 0$ are
both equivalent to the linear differential inequality
$\mathcal{L}q(y_0) = q''(y_0) + y_0 q'(y_0) - q(y_0) \le 0$. -/
theorem bachelier_linear_butterfly_criterion {F : ℝ} {q : ℝ → ℝ} {y₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q y₀) (hq_pos : 0 < q y₀)
    (horient : 0 < q y₀ - y₀ * deriv q y₀) :
    let g := bachelierStrikeFromQ F q
    let g' := (q y₀ - y₀ * deriv q y₀) / q y₀ ^ 2
    let hg_strict := hasStrictDerivAt_bachelierStrikeFromQ (F := F) hq hq_pos.ne'
    let hg'_ne : g' ≠ 0 := (div_pos horient (sq_pos_of_pos hq_pos)).ne'
    let y_of_K := hg_strict.localInverse g g' y₀ hg'_ne
    let s : ℝ → ℝ := fun K ↦ 1 / q (y_of_K K)
    (0 ≤ deriv (deriv (bachelierCallPrice F s)) (g y₀) ↔
      bachelierLinearOp q y₀ ≤ 0) ∧
    (0 ≤ gaussianDensityDeformation (fun y ↦ deriv s (g y)) y₀ ↔
      bachelierLinearOp q y₀ ≤ 0) := by
  intro g g' hg_strict hg'_ne y_of_K s
  obtain ⟨_, hm_eq, hC2_eq⟩ := bachelier_reciprocal_scale (F := F) hq hq_pos horient
  have hφ_pos : 0 < stdNormPDF y₀ := stdNormPDF_pos y₀
  have hfacC : 0 < stdNormPDF y₀ * q y₀ ^ 3 / (q y₀ - y₀ * deriv q y₀) ^ 3 := by positivity
  have hfacM : 0 < q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 := by positivity
  constructor
  · rw [hC2_eq]
    have hrew : -stdNormPDF y₀ * q y₀ ^ 3 / (q y₀ - y₀ * deriv q y₀) ^ 3 *
        bachelierLinearOp q y₀ =
        -(stdNormPDF y₀ * q y₀ ^ 3 / (q y₀ - y₀ * deriv q y₀) ^ 3) *
          bachelierLinearOp q y₀ := by ring
    rw [hrew]
    constructor <;> intro h <;> nlinarith
  · rw [hm_eq]
    have hrew : -q y₀ * bachelierLinearOp q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 =
        -(q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2) * bachelierLinearOp q y₀ := by ring
    rw [hrew]
    constructor <;> intro h <;> nlinarith

/-! ### Fundamental solutions of the Bachelier equality equation -/

/-- The unit-scale Bachelier call kernel $c(y) = \phi(y) - y\,\Phi(-y)$ solves the homogeneous
linear equation $\mathcal{L}c = 0$ everywhere on $\mathbb{R}$. -/
theorem bachelierLinearOp_bachelierCallKernel (y : ℝ) :
    bachelierLinearOp bachelierCallKernel y = 0 := by
  rw [bachelierLinearOp_def, deriv_deriv_bachelierCallKernel, deriv_bachelierCallKernel,
    bachelierCallKernel_def]
  ring

/-- The unit-scale Bachelier put kernel $p(y) = \phi(y) + y\,\Phi(y)$ solves the homogeneous
linear equation $\mathcal{L}p = 0$ everywhere on $\mathbb{R}$. -/
theorem bachelierLinearOp_bachelierPutKernel (y : ℝ) :
    bachelierLinearOp bachelierPutKernel y = 0 := by
  rw [bachelierLinearOp_def, deriv_deriv_bachelierPutKernel, deriv_bachelierPutKernel,
    bachelierPutKernel_def]
  ring

/-- Wronskian of the fundamental pair $(c, p)$:
$W(c, p)(y) = c(y)\,p'(y) - c'(y)\,p(y) = \phi(y)$. -/
theorem wronskian_bachelierCallKernel_bachelierPutKernel (y : ℝ) :
    bachelierCallKernel y * deriv bachelierPutKernel y -
      deriv bachelierCallKernel y * bachelierPutKernel y = stdNormPDF y := by
  rw [bachelierCallKernel_def, bachelierPutKernel_def, deriv_bachelierCallKernel,
    deriv_bachelierPutKernel, stdNormCDF_neg]
  ring

/-- The Wronskian $W(c, p)(y)$ is strictly positive everywhere on $\mathbb{R}$. -/
theorem wronskian_bachelierCallKernel_bachelierPutKernel_pos (y : ℝ) :
    0 < bachelierCallKernel y * deriv bachelierPutKernel y -
      deriv bachelierCallKernel y * bachelierPutKernel y := by
  rw [wronskian_bachelierCallKernel_bachelierPutKernel]
  exact stdNormPDF_pos y

/-- Classification of solutions to $\mathcal{L}q = 0$ on any nondegenerate convex interval
$I \subseteq \mathbb{R}$: for twice-differentiable $q$ on $I$, $\mathcal{L}q(y) = 0$ on $I$ if
and only if $q(y) = A\,c(y) + B\,p(y)$ on $I$ for constants $A, B \in \mathbb{R}$. -/
theorem bachelierLinearOp_eq_zero_on_convex_iff {q : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hIne : I.Nontrivial)
    (hq1 : ∀ y ∈ I, DifferentiableAt ℝ q y)
    (hq2 : ∀ y ∈ I, DifferentiableAt ℝ (deriv q) y) :
    (∀ y ∈ I, bachelierLinearOp q y = 0) ↔
      ∃ A B : ℝ, ∀ y ∈ I, q y = A * bachelierCallKernel y + B * bachelierPutKernel y := by
  constructor
  · intro hLq
    let Wqp : ℝ → ℝ := fun y ↦
      q y * deriv bachelierPutKernel y - deriv q y * bachelierPutKernel y
    let Wcq : ℝ → ℝ := fun y ↦
      bachelierCallKernel y * deriv q y - deriv bachelierCallKernel y * q y
    let A : ℝ → ℝ := fun y ↦ Wqp y / stdNormPDF y
    let B : ℝ → ℝ := fun y ↦ Wcq y / stdNormPDF y
    have hA_zero : ∀ y ∈ I, HasDerivWithinAt A 0 I y := by
      intro y hy
      have hW_deriv : HasDerivAt Wqp (-y * Wqp y) y := by
        have hp1 : HasDerivAt bachelierPutKernel (deriv bachelierPutKernel y) y := by
          rw [deriv_bachelierPutKernel]
          exact hasDerivAt_bachelierPutKernel y
        have hp2 : HasDerivAt (deriv bachelierPutKernel) (deriv (deriv bachelierPutKernel) y) y :=
          by rw [deriv_deriv_bachelierPutKernel]; exact hasDerivAt_deriv_bachelierPutKernel y
        have hLp : deriv (deriv bachelierPutKernel) y =
            bachelierPutKernel y - y * deriv bachelierPutKernel y := by
          have := bachelierLinearOp_bachelierPutKernel y
          rw [bachelierLinearOp_def] at this
          linarith
        have hLq_y : deriv (deriv q) y = q y - y * deriv q y := by
          have := hLq y hy
          rw [bachelierLinearOp_def] at this
          linarith
        have hderiv_eq :
            (deriv q y * deriv bachelierPutKernel y +
              q y * deriv (deriv bachelierPutKernel) y) -
              (deriv (deriv q) y * bachelierPutKernel y +
                deriv q y * deriv bachelierPutKernel y) = -y * Wqp y := by
          dsimp only [Wqp]
          rw [hLp, hLq_y]
          ring
        have h1' : HasDerivAt (fun x ↦ q x * deriv bachelierPutKernel x)
            (deriv q y * deriv bachelierPutKernel y +
              q y * deriv (deriv bachelierPutKernel) y) y :=
          (hq1 y hy).hasDerivAt.fun_mul hp2
        have h2' : HasDerivAt (fun x ↦ deriv q x * bachelierPutKernel x)
            (deriv (deriv q) y * bachelierPutKernel y +
              deriv q y * deriv bachelierPutKernel y) y :=
          (hq2 y hy).hasDerivAt.fun_mul hp1
        exact (h1'.sub h2').congr_deriv hderiv_eq
      have hdiv := hW_deriv.div (hasDerivAt_stdNormPDF y) (stdNormPDF_ne_zero y)
      have hdiv_zero : (-y * Wqp y * stdNormPDF y - Wqp y * (-y * stdNormPDF y)) /
          stdNormPDF y ^ 2 = 0 := by
        ring
      exact (hdiv.congr_deriv hdiv_zero).hasDerivWithinAt
    have hB_zero : ∀ y ∈ I, HasDerivWithinAt B 0 I y := by
      intro y hy
      have hW_deriv : HasDerivAt Wcq (-y * Wcq y) y := by
        have hc1 : HasDerivAt bachelierCallKernel (deriv bachelierCallKernel y) y := by
          rw [deriv_bachelierCallKernel]
          exact hasDerivAt_bachelierCallKernel y
        have hc2 :
            HasDerivAt (deriv bachelierCallKernel) (deriv (deriv bachelierCallKernel) y) y := by
          rw [deriv_deriv_bachelierCallKernel]
          exact hasDerivAt_deriv_bachelierCallKernel y
        have hLc : deriv (deriv bachelierCallKernel) y =
            bachelierCallKernel y - y * deriv bachelierCallKernel y := by
          have := bachelierLinearOp_bachelierCallKernel y
          rw [bachelierLinearOp_def] at this
          linarith
        have hLq_y : deriv (deriv q) y = q y - y * deriv q y := by
          have := hLq y hy
          rw [bachelierLinearOp_def] at this
          linarith
        have h1' : HasDerivAt (fun x ↦ bachelierCallKernel x * deriv q x)
            (deriv bachelierCallKernel y * deriv q y +
              bachelierCallKernel y * deriv (deriv q) y) y :=
          hc1.fun_mul (hq2 y hy).hasDerivAt
        have h2' : HasDerivAt (fun x ↦ deriv bachelierCallKernel x * q x)
            (deriv (deriv bachelierCallKernel) y * q y +
              deriv bachelierCallKernel y * deriv q y) y :=
          hc2.fun_mul (hq1 y hy).hasDerivAt
        have hderiv_eq :
            (deriv bachelierCallKernel y * deriv q y +
              bachelierCallKernel y * deriv (deriv q) y) -
              (deriv (deriv bachelierCallKernel) y * q y +
                deriv bachelierCallKernel y * deriv q y) = -y * Wcq y := by
          dsimp only [Wcq]
          rw [hLc, hLq_y]
          ring
        exact (h1'.sub h2').congr_deriv hderiv_eq
      have hdiv := hW_deriv.div (hasDerivAt_stdNormPDF y) (stdNormPDF_ne_zero y)
      have hdiv_zero : (-y * Wcq y * stdNormPDF y - Wcq y * (-y * stdNormPDF y)) /
          stdNormPDF y ^ 2 = 0 := by
        ring
      exact (hdiv.congr_deriv hdiv_zero).hasDerivWithinAt
    obtain ⟨y₀, hy₀⟩ := hIne.nonempty
    refine ⟨A y₀, B y₀, fun y hy ↦ ?_⟩
    have hA_eq : A y = A y₀ := by
      have hle : ‖A y - A y₀‖ ≤ 0 * ‖y - y₀‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hA_zero
          (fun _ _ ↦ by simp) hI hy₀ hy
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
      exact hle
    have hB_eq : B y = B y₀ := by
      have hle : ‖B y - B y₀‖ ≤ 0 * ‖y - y₀‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hB_zero
          (fun _ _ ↦ by simp) hI hy₀ hy
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
      exact hle
    rw [← hA_eq, ← hB_eq]
    have hW := wronskian_bachelierCallKernel_bachelierPutKernel y
    have hφ : stdNormPDF y ≠ 0 := stdNormPDF_ne_zero y
    dsimp only [A, B, Wqp, Wcq]
    have hnum_eq :
        (q y * deriv bachelierPutKernel y - deriv q y * bachelierPutKernel y) *
            bachelierCallKernel y +
          (bachelierCallKernel y * deriv q y - deriv bachelierCallKernel y * q y) *
            bachelierPutKernel y =
        q y * (bachelierCallKernel y * deriv bachelierPutKernel y -
          deriv bachelierCallKernel y * bachelierPutKernel y) := by
      ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum_eq, hW,
      mul_div_cancel_right₀ _ hφ]
  · rintro ⟨A, B, hAB⟩ y hy
    let f : ℝ → ℝ := fun x ↦ A * bachelierCallKernel x + B * bachelierPutKernel x
    let g : ℝ → ℝ := fun x ↦
      A * deriv bachelierCallKernel x + B * deriv bachelierPutKernel x
    have hU : UniqueDiffOn ℝ I :=
      uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.1 hIne)
    have hf1 : ∀ x, HasDerivAt f (g x) x := by
      intro x
      have hc := (hasDerivAt_bachelierCallKernel x).const_mul A
      have hp := (hasDerivAt_bachelierPutKernel x).const_mul B
      rw [← deriv_bachelierCallKernel x] at hc
      rw [← deriv_bachelierPutKernel x] at hp
      exact hc.add hp
    have hderiv1_eq : ∀ x ∈ I, deriv q x = g x := by
      intro x hx
      have h1 : HasDerivWithinAt q (deriv q x) I x := (hq1 x hx).hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt q (g x) I x :=
        (hf1 x).hasDerivWithinAt.congr (fun u hu ↦ hAB u hu) (hAB x hx)
      exact (hU x hx).eq_deriv I h1 h2
    have hderiv2_eq : deriv (deriv q) y =
        A * deriv (deriv bachelierCallKernel) y + B * deriv (deriv bachelierPutKernel) y := by
      have hf2 : HasDerivAt g
          (A * deriv (deriv bachelierCallKernel) y + B * deriv (deriv bachelierPutKernel) y) y := by
        have hc := (hasDerivAt_deriv_bachelierCallKernel y).const_mul A
        have hp := (hasDerivAt_deriv_bachelierPutKernel y).const_mul B
        rw [← deriv_deriv_bachelierCallKernel y] at hc
        rw [← deriv_deriv_bachelierPutKernel y] at hp
        exact hc.add hp
      have h1 : HasDerivWithinAt (deriv q) (deriv (deriv q) y) I y :=
        (hq2 y hy).hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt (deriv q)
          (A * deriv (deriv bachelierCallKernel) y + B * deriv (deriv bachelierPutKernel) y) I y :=
        hf2.hasDerivWithinAt.congr (fun u hu ↦ hderiv1_eq u hu) (hderiv1_eq y hy)
      exact (hU y hy).eq_deriv I h1 h2
    rw [bachelierLinearOp_def, hderiv2_eq, hderiv1_eq y hy, hAB y hy]
    dsimp only [g]
    have hLc := bachelierLinearOp_bachelierCallKernel y
    have hLp := bachelierLinearOp_bachelierPutKernel y
    rw [bachelierLinearOp_def] at hLc hLp
    linear_combination A * hLc + B * hLp

/-- Global classification of solutions to $\mathcal{L}q = 0$ on $\mathbb{R}$: for twice
differentiable $q$, $\mathcal{L}q(y) = 0$ for all $y \in \mathbb{R}$ if and only if
$q(y) = A\,c(y) + B\,p(y)$ for constants $A, B \in \mathbb{R}$. -/
theorem bachelierLinearOp_eq_zero_iff {q : ℝ → ℝ}
    (hq1 : Differentiable ℝ q) (hq2 : Differentiable ℝ (deriv q)) :
    (∀ y, bachelierLinearOp q y = 0) ↔
      ∃ A B : ℝ, ∀ y, q y = A * bachelierCallKernel y + B * bachelierPutKernel y := by
  have huniv : (Set.univ : Set ℝ).Nontrivial :=
    ⟨0, Set.mem_univ _, 1, Set.mem_univ _, zero_ne_one⟩
  simpa using bachelierLinearOp_eq_zero_on_convex_iff (I := Set.univ) convex_univ
    huniv (fun y _ ↦ hq1 y) (fun y _ ↦ hq2 y)

/-! ### Constant normal volatility benchmark and non-Gaussian skewed witness -/

/-- Constant normal volatility example: for constant $s(y) \equiv s_0 > 0$ and
$q(y) \equiv 1 / s_0$, we have $\mathcal{L}q(y) = -q(y) < 0$, $\eta \equiv 0$, and
$\mathcal{M}_y(\eta) \equiv 1$. -/
theorem bachelier_const_volatility_example {s₀ : ℝ} (hs₀ : 0 < s₀) (y : ℝ) :
    let q : ℝ → ℝ := fun _ ↦ 1 / s₀
    bachelierLinearOp q y = -q y ∧
      bachelierLinearOp q y < 0 ∧
      gaussianDensityDeformation (fun _ ↦ 0) y = 1 := by
  intro q
  refine ⟨bachelierLinearOp_const (1 / s₀) y, ?_, gaussianDensityDeformation_zero y⟩
  rw [bachelierLinearOp_const]
  exact neg_neg_of_pos (one_div_pos.mpr hs₀)

/-- Non-Gaussian skewed Bachelier reciprocal-scale witness
$q(y) = 1 + \frac{1}{8} \arctan y$: satisfies $C^2$ regularity, positive implied scale $q(y) > 0$,
strictly increasing strike coordinate $q(y) - y\,q'(y) > 0$, strictly positive risk-neutral density
$\mathcal{L}q(y) < 0$, and non-zero implied-volatility skew $\eta(y) \ne 0$ everywhere on
$\mathbb{R}$. -/
theorem bachelier_skewed_witness (y : ℝ) :
    let q : ℝ → ℝ := fun u ↦ 1 + (1 / 8 : ℝ) * Real.arctan u
    ContDiffAt ℝ 2 q y ∧
      0 < q y ∧
      0 < q y - y * deriv q y ∧
      bachelierLinearOp q y < 0 ∧
      -deriv q y / (q y - y * deriv q y) ≠ 0 := by
  intro q
  have hq_c2 : ContDiffAt ℝ 2 q y :=
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan (n := 2)))).contDiffAt
  have hq1_eq : deriv q = fun u ↦ (1 / 8 : ℝ) * (1 + u ^ 2)⁻¹ := by
    ext u
    have hd : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + (1 / 8 : ℝ) * Real.arctan x)
        ((1 / 8 : ℝ) * (1 + u ^ 2)⁻¹) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_add
        ((Real.hasDerivAt_arctan u).const_mul (1 / 8 : ℝ))).congr_deriv (by ring)
    exact hd.deriv
  have hq2_eq : deriv (deriv q) y = (1 / 8 : ℝ) * (-(2 * y) / (1 + y ^ 2) ^ 2) := by
    rw [hq1_eq]
    have hden : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    have hpow : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have hinv : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (-(2 * y) / (1 + y ^ 2) ^ 2) y :=
      hpow.inv hden
    exact (hinv.const_mul (1 / 8 : ℝ)).deriv
  have harctan_lb : -(1 / 4 : ℝ) < (1 / 8 : ℝ) * Real.arctan y := by
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have ha : -(Real.pi / 2) < Real.arctan y := Real.neg_pi_div_two_lt_arctan y
    linarith
  have harctan_ub : (1 / 8 : ℝ) * Real.arctan y < 1 / 4 := by
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have ha : Real.arctan y < Real.pi / 2 := Real.arctan_lt_pi_div_two y
    linarith
  have hq_pos : 0 < q y := by
    dsimp only [q]
    linarith
  have habs_y_le : |y| ≤ (1 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have hden_ge_one : (1 : ℝ) ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
  have hden_pos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hy_div_bound : |y / (1 + y ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    linarith
  have hq'_val : deriv q y = (1 / 8 : ℝ) * (1 + y ^ 2)⁻¹ := by
    rw [hq1_eq]
  have hq'_pos : 0 < deriv q y := by
    rw [hq'_val]
    positivity
  have horient : 0 < q y - y * deriv q y := by
    rw [hq'_val]
    have hprod : y * ((1 / 8 : ℝ) * (1 + y ^ 2)⁻¹) = (1 / 8 : ℝ) * (y / (1 + y ^ 2)) := by
      ring
    have hle : (1 / 8 : ℝ) * (y / (1 + y ^ 2)) ≤ 1 / 16 := by
      linarith [(abs_le.mp hy_div_bound).2]
    dsimp only [q]
    linarith
  have hL_neg : bachelierLinearOp q y < 0 := by
    rw [bachelierLinearOp_def, hq2_eq, hq'_val]
    have hterm1 : (1 / 8 : ℝ) * (-(2 * y) / (1 + y ^ 2) ^ 2) ≤ 1 / 8 := by
      have h1 : -(y / (1 + y ^ 2)) ≤ 1 / 2 := by linarith [(abs_le.mp hy_div_bound).1]
      have h2 : -(2 * y) / (1 + y ^ 2) ^ 2 =
          2 * (-(y / (1 + y ^ 2))) * (1 + y ^ 2)⁻¹ := by
        field_simp [hden_pos.ne']
      have hinv_le : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden_ge_one
      have hinv_nn : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      have hneg_le : -(2 * y) / (1 + y ^ 2) ^ 2 ≤ 1 := by
        rw [h2]
        calc
          2 * (-(y / (1 + y ^ 2))) * (1 + y ^ 2)⁻¹
              ≤ 2 * (1 / 2) * (1 + y ^ 2)⁻¹ := by
                gcongr
          _ = (1 + y ^ 2)⁻¹ := by ring
          _ ≤ 1 := hinv_le
      linarith
    have hterm2 : y * ((1 / 8 : ℝ) * (1 + y ^ 2)⁻¹) ≤ 1 / 16 := by
      have hprod : y * ((1 / 8 : ℝ) * (1 + y ^ 2)⁻¹) = (1 / 8 : ℝ) * (y / (1 + y ^ 2)) := by
        ring
      rw [hprod]
      linarith [(abs_le.mp hy_div_bound).2]
    dsimp only [q]
    linarith
  have hη_ne : -deriv q y / (q y - y * deriv q y) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hq'_pos.ne') horient.ne'
  exact ⟨hq_c2, hq_pos, horient, hL_neg, hη_ne⟩

end Papers.arxiv_2609_14212

