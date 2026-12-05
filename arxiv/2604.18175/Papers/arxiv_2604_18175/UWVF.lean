module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Moiola, Nicola Galante, Emile
   Parolin, "Trefftz methods with evanescent plane waves", arXiv:2604.18175,
   https://arxiv.org/abs/2604.18175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2604_18175.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Ultraweak Variational Formulation and Truncated SVD Regularization (`arXiv:2604.18175`, §5)

This module formalizes the mathematical theory of Section 5 of Andrea Moiola,
Nicola Galante, and Emile Parolin, *Trefftz methods with evanescent plane waves*,
`arXiv:2604.18175`, using standard Lean axioms:

1. **Robin trace operators** ($\gamma_\pm^K v = \pm \partial_{\mathbf{n}_K} v - i \kappa \sigma v$):
   linearity, Dirichlet/Neumann trace reconstruction, pointwise bilinear and quadratic Robin
   flux-polarization identities, and the local Green-isometry identity for Helmholtz Trefftz
   functions.
2. **Ultraweak Variational Formulation (`\eqref{eq:UWVF}`)**:
   conjugate symmetry and positivity of the local diagonal integrand, mesh-level sesquilinear
   form and right-hand side over a finite element partition, consistency with the Helmholtz
   impedance boundary value problem (`\eqref{eq:BVP}`), and skeleton-norm coercivity.
3. **Algebraic UWVF system and block-diagonal inversion**:
   equivalence of $(\mathbf{D} - \mathbf{C}) \mathbf{u} = \mathbf{b}$ with
   $(\mathbf{I} - \mathbf{D}^{-1} \mathbf{C}) \mathbf{u} = \mathbf{D}^{-1} \mathbf{b}$, and
   elementwise Hermiticity, positive definiteness, and inversion of block-diagonal matrices.
4. **Oversampled regularised UWVF (`\eqref{eq:LSEreg}`) and truncated SVD pseudo-inverse**:
   stability bounds and algebra of `truncatedSingularInv`, rectangular diagonal matrix identities
   for `svdSigmaMatrix` and `truncatedSigmaPinverse` under oversampling
   $N_K^{\mathrm{test}} \ge N_K^{\mathrm{trial}}$, Moore–Penrose generalized inverse identities
   for `truncatedBlockPinverse`, and exact recovery of the unregularised UWVF system when all
   singular values exceed $\epsilon \sigma_1$.
-/

public section

namespace Papers.arxiv_2604_18175

open MeasureTheory Complex
open scoped Matrix ComplexOrder

/-! ## §5.1. Robin Trace Operators and Local Flux-Polarization Identities -/

/-- The positive Robin trace `robinTracePlus` is additive in `(dn_v, v)`. -/
theorem robinTracePlus_add {X : Type*} (κ : ℝ) (σ : X → ℝ) (dn_u u dn_v v : X → ℂ) (x : X) :
    robinTracePlus κ σ (dn_u + dn_v) (u + v) x =
      robinTracePlus κ σ dn_u u x + robinTracePlus κ σ dn_v v x := by
  simp only [robinTracePlus_apply, Pi.add_apply]
  ring

/-- The positive Robin trace `robinTracePlus` is homogeneous in `(dn_v, v)`. -/
theorem robinTracePlus_smul {X : Type*} (κ : ℝ) (σ : X → ℝ) (c : ℂ) (dn_v v : X → ℂ) (x : X) :
    robinTracePlus κ σ (c • dn_v) (c • v) x = c * robinTracePlus κ σ dn_v v x := by
  simp only [robinTracePlus_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The positive Robin trace of the zero pair vanishes identically. -/
theorem robinTracePlus_zero {X : Type*} (κ : ℝ) (σ : X → ℝ) (x : X) :
    robinTracePlus κ σ 0 0 x = 0 := by
  simp only [robinTracePlus_apply, Pi.zero_apply]
  ring

/-- The negative Robin trace `robinTraceMinus` is additive in `(dn_v, v)`. -/
theorem robinTraceMinus_add {X : Type*} (κ : ℝ) (σ : X → ℝ) (dn_u u dn_v v : X → ℂ) (x : X) :
    robinTraceMinus κ σ (dn_u + dn_v) (u + v) x =
      robinTraceMinus κ σ dn_u u x + robinTraceMinus κ σ dn_v v x := by
  simp only [robinTraceMinus_apply, Pi.add_apply]
  ring

/-- The negative Robin trace `robinTraceMinus` is homogeneous in `(dn_v, v)`. -/
theorem robinTraceMinus_smul {X : Type*} (κ : ℝ) (σ : X → ℝ) (c : ℂ) (dn_v v : X → ℂ) (x : X) :
    robinTraceMinus κ σ (c • dn_v) (c • v) x = c * robinTraceMinus κ σ dn_v v x := by
  simp only [robinTraceMinus_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The negative Robin trace of the zero pair vanishes identically. -/
theorem robinTraceMinus_zero {X : Type*} (κ : ℝ) (σ : X → ℝ) (x : X) :
    robinTraceMinus κ σ 0 0 x = 0 := by
  simp only [robinTraceMinus_apply, Pi.zero_apply]
  ring

/-- Reversing the outward normal swaps the negative and positive Robin traces:
$\gamma_-^{K_1} u = \gamma_+^{K_2} u$ whenever $\partial_{\mathbf{n}_{K_1}} u =
-\partial_{\mathbf{n}_{K_2}} u$. -/
theorem robinTraceMinusVal_eq_plusVal_neg (κ σ : ℝ) (dn_v v : ℂ) :
    robinTraceMinusVal κ σ dn_v v = robinTracePlusVal κ σ (-dn_v) v := by
  rw [robinTraceMinusVal_def, robinTracePlusVal_def]

/-- Reconstruction of the Dirichlet trace $v$ from the sum of the two Robin traces:
$\gamma_+^K v + \gamma_-^K v = -2 i \kappa \sigma v$. -/
theorem robinTracePlusVal_add_robinTraceMinusVal (κ σ : ℝ) (dn_v v : ℂ) :
    robinTracePlusVal κ σ dn_v v + robinTraceMinusVal κ σ dn_v v =
      -2 * Complex.I * (κ : ℂ) * (σ : ℂ) * v := by
  rw [robinTracePlusVal_def, robinTraceMinusVal_def]
  ring

/-- Reconstruction of the Neumann trace $\partial_{\mathbf{n}_K} v$ from the difference of the
two Robin traces: $\gamma_+^K v - \gamma_-^K v = 2 \partial_{\mathbf{n}_K} v$. -/
theorem robinTracePlusVal_sub_robinTraceMinusVal (κ σ : ℝ) (dn_v v : ℂ) :
    robinTracePlusVal κ σ dn_v v - robinTraceMinusVal κ σ dn_v v = 2 * dn_v := by
  rw [robinTracePlusVal_def, robinTraceMinusVal_def]
  ring

/-- Bilinear Robin flux-polarization identity relating the incoming and outgoing Robin trace
pairings to the boundary Wronskian $u \overline{\partial_{\mathbf{n}_K} v} -
\partial_{\mathbf{n}_K} u \, \bar{v}$. -/
theorem robinTraceMinusVal_mul_conj_sub_plusVal (κ σ : ℝ) (dn_u u dn_v v : ℂ) :
    robinTraceMinusVal κ σ dn_u u * starRingEnd ℂ (robinTraceMinusVal κ σ dn_v v) -
      robinTracePlusVal κ σ dn_u u * starRingEnd ℂ (robinTracePlusVal κ σ dn_v v) =
      2 * Complex.I * (κ : ℂ) * (σ : ℂ) *
        (u * starRingEnd ℂ dn_v - dn_u * starRingEnd ℂ v) := by
  simp only [robinTraceMinusVal_def, robinTracePlusVal_def, map_sub, map_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Weighted bilinear Robin flux-polarization identity with weight $\sigma^{-1}$
($\sigma \ne 0$). -/
theorem sigma_inv_robinTraceMinusVal_mul_conj_sub_plusVal (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (dn_u u dn_v v : ℂ) :
    ((σ : ℂ))⁻¹ * robinTraceMinusVal κ σ dn_u u *
        starRingEnd ℂ (robinTraceMinusVal κ σ dn_v v) -
      ((σ : ℂ))⁻¹ * robinTracePlusVal κ σ dn_u u *
        starRingEnd ℂ (robinTracePlusVal κ σ dn_v v) =
      2 * Complex.I * (κ : ℂ) * (u * starRingEnd ℂ dn_v - dn_u * starRingEnd ℂ v) := by
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hpol := robinTraceMinusVal_mul_conj_sub_plusVal κ σ dn_u u dn_v v
  have h1 :
      ((σ : ℂ))⁻¹ * robinTraceMinusVal κ σ dn_u u *
          starRingEnd ℂ (robinTraceMinusVal κ σ dn_v v) -
        ((σ : ℂ))⁻¹ * robinTracePlusVal κ σ dn_u u *
          starRingEnd ℂ (robinTracePlusVal κ σ dn_v v) =
        ((σ : ℂ))⁻¹ *
          (robinTraceMinusVal κ σ dn_u u * starRingEnd ℂ (robinTraceMinusVal κ σ dn_v v) -
            robinTracePlusVal κ σ dn_u u * starRingEnd ℂ (robinTracePlusVal κ σ dn_v v)) := by
    ring
  rw [h1, hpol]
  field_simp [hσC]

/-- Pointwise quadratic Robin energy/flux polarization identity:
$|\gamma_-^K v|^2 - |\gamma_+^K v|^2 = 4 \kappa \sigma \, \Im(\partial_{\mathbf{n}_K} v \,
\bar{v})$. -/
theorem norm_sq_robinTraceMinusVal_sub_plusVal (κ σ : ℝ) (dn_v v : ℂ) :
    ‖robinTraceMinusVal κ σ dn_v v‖ ^ 2 - ‖robinTracePlusVal κ σ dn_v v‖ ^ 2 =
      4 * κ * σ * (dn_v * starRingEnd ℂ v).im := by
  have hpol := robinTraceMinusVal_mul_conj_sub_plusVal κ σ dn_v v dn_v v
  have hcast :
      ((‖robinTraceMinusVal κ σ dn_v v‖ ^ 2 - ‖robinTracePlusVal κ σ dn_v v‖ ^ 2 : ℝ) : ℂ) =
        ((4 * κ * σ * (dn_v * starRingEnd ℂ v).im : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', hpol]
    have him :
        v * starRingEnd ℂ dn_v - dn_v * starRingEnd ℂ v =
          -2 * Complex.I * ((dn_v * starRingEnd ℂ v).im : ℂ) := by
      have hconj : starRingEnd ℂ (dn_v * starRingEnd ℂ v) = v * starRingEnd ℂ dn_v := by
        simp [mul_comm]
      have hsub := Complex.sub_conj (dn_v * starRingEnd ℂ v)
      rw [hconj] at hsub
      push_cast at hsub
      linear_combination -hsub
    rw [him]
    ring_nf
    simp [Complex.I_sq]
  exact Complex.ofReal_injective hcast

/-- Weighted quadratic Robin energy/flux polarization identity with weight $\sigma^{-1}$
($\sigma \ne 0$). -/
theorem sigma_inv_norm_sq_robinTraceMinusVal_sub_plusVal (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (dn_v v : ℂ) :
    σ⁻¹ * ‖robinTraceMinusVal κ σ dn_v v‖ ^ 2 - σ⁻¹ * ‖robinTracePlusVal κ σ dn_v v‖ ^ 2 =
      4 * κ * (dn_v * starRingEnd ℂ v).im := by
  have h := norm_sq_robinTraceMinusVal_sub_plusVal κ σ dn_v v
  calc
    σ⁻¹ * ‖robinTraceMinusVal κ σ dn_v v‖ ^ 2 - σ⁻¹ * ‖robinTracePlusVal κ σ dn_v v‖ ^ 2
        = σ⁻¹ * (‖robinTraceMinusVal κ σ dn_v v‖ ^ 2 - ‖robinTracePlusVal κ σ dn_v v‖ ^ 2) := by
          ring
    _ = σ⁻¹ * (4 * κ * σ * (dn_v * starRingEnd ℂ v).im) := by rw [h]
    _ = 4 * κ * (dn_v * starRingEnd ℂ v).im := by field_simp [hσ]

/-- Local Green-isometry consequence for Trefftz solutions: whenever the imaginary boundary flux
$\int_{\partial K} \Im(\partial_{\mathbf{n}_K} v \, \bar{v}) \, d\mu$ vanishes (which holds by
Green's identity for solutions of $\Delta v + \kappa^2 v = 0$), the weighted incoming and outgoing
Robin trace $L^2(\partial K)$ energies are equal. -/
theorem local_robin_energy_isometry {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (bdry : Set X) (κ : ℝ) (σ : X → ℝ) (dn_v v : X → ℂ)
    (hσ : ∀ᵐ x ∂(μ.restrict bdry), σ x ≠ 0)
    (hint_minus :
      Integrable (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v x) (v x)‖ ^ 2)
        (μ.restrict bdry))
    (hint_plus :
      Integrable (fun x ↦ (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v x) (v x)‖ ^ 2)
        (μ.restrict bdry))
    (hflux : ∫ x in bdry, (dn_v x * starRingEnd ℂ (v x)).im ∂μ = 0) :
    ∫ x in bdry, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v x) (v x)‖ ^ 2 ∂μ =
      ∫ x in bdry, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v x) (v x)‖ ^ 2 ∂μ := by
  have hsub :
      (∫ x in bdry, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v x) (v x)‖ ^ 2 ∂μ) -
        (∫ x in bdry, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v x) (v x)‖ ^ 2 ∂μ) = 0 := by
    rw [← integral_sub hint_minus hint_plus]
    have hae :
        (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v x) (v x)‖ ^ 2 -
            (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v x) (v x)‖ ^ 2) =ᵐ[μ.restrict bdry]
          (fun x ↦ (4 * κ) * (dn_v x * starRingEnd ℂ (v x)).im) := by
      filter_upwards [hσ] with x hx
      rw [sigma_inv_norm_sq_robinTraceMinusVal_sub_plusVal κ hx, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul, hflux, mul_zero]
  exact sub_eq_zero.mp hsub

/-- Local bilinear Green-isometry identity for Trefftz functions $u, v \in T(K)$: when the boundary
Wronskian integral $\int_{\partial K} (u \overline{\partial_{\mathbf{n}_K} v} -
\partial_{\mathbf{n}_K} u \, \bar{v}) \, d\mu$ vanishes, the incoming and outgoing Robin trace
pairings coincide. -/
theorem local_robin_bilinear_isometry {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ : ℝ) (σ : X → ℝ) (dn_u u dn_v v : X → ℂ)
    (hσ : ∀ᵐ x ∂μ, σ x ≠ 0)
    (hint_minus :
      Integrable (fun x ↦ uwvfLocalDiagIntegrand κ (σ x) (dn_u x) (u x) (dn_v x) (v x)) μ)
    (hint_plus :
      Integrable
        (fun x ↦ ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u x) (u x) *
          starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v x) (v x))) μ)
    (hgreen : ∫ x, (u x * starRingEnd ℂ (dn_v x) - dn_u x * starRingEnd ℂ (v x)) ∂μ = 0) :
    ∫ x, uwvfLocalDiagIntegrand κ (σ x) (dn_u x) (u x) (dn_v x) (v x) ∂μ =
      ∫ x, ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u x) (u x) *
        starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v x) (v x)) ∂μ := by
  have hsub :
      (∫ x, uwvfLocalDiagIntegrand κ (σ x) (dn_u x) (u x) (dn_v x) (v x) ∂μ) -
        (∫ x, ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u x) (u x) *
          starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v x) (v x)) ∂μ) = 0 := by
    rw [← integral_sub hint_minus hint_plus]
    have hae :
        (fun x ↦ uwvfLocalDiagIntegrand κ (σ x) (dn_u x) (u x) (dn_v x) (v x) -
            ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u x) (u x) *
              starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v x) (v x))) =ᵐ[μ]
          (fun x ↦ (2 * Complex.I * (κ : ℂ)) *
            (u x * starRingEnd ℂ (dn_v x) - dn_u x * starRingEnd ℂ (v x))) := by
      filter_upwards [hσ] with x hx
      rw [uwvfLocalDiagIntegrand_def,
        sigma_inv_robinTraceMinusVal_mul_conj_sub_plusVal κ hx]
    rw [integral_congr_ae hae, integral_const_mul, hgreen, mul_zero]
  exact sub_eq_zero.mp hsub

/-! ## §5.2. Ultraweak Variational Formulation (`\eqref{eq:UWVF}`): Consistency and Coercivity -/

/-- Conjugate symmetry of the local diagonal UWVF integrand. -/
theorem uwvfLocalDiagIntegrand_conj_symm (κ σ : ℝ) (dn_u u dn_v v : ℂ) :
    starRingEnd ℂ (uwvfLocalDiagIntegrand κ σ dn_u u dn_v v) =
      uwvfLocalDiagIntegrand κ σ dn_v v dn_u u := by
  rw [uwvfLocalDiagIntegrand_def, uwvfLocalDiagIntegrand_def]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Self-pairing formula for the local diagonal UWVF integrand:
$\sigma^{-1} \gamma_-^K u \, \overline{\gamma_-^K u} = \sigma^{-1} |\gamma_-^K u|^2$. -/
theorem uwvfLocalDiagIntegrand_self (κ σ : ℝ) (dn_u u : ℂ) :
    uwvfLocalDiagIntegrand κ σ dn_u u dn_u u =
      ((σ⁻¹ * ‖robinTraceMinusVal κ σ dn_u u‖ ^ 2 : ℝ) : ℂ) := by
  rw [uwvfLocalDiagIntegrand_def, mul_assoc, Complex.mul_conj']
  push_cast
  rfl

/-- Nonnegativity of the real part of the diagonal self-pairing for $\sigma \ge 0$. -/
theorem uwvfLocalDiagIntegrand_self_re_nonneg (κ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (dn_u u : ℂ) :
    0 ≤ (uwvfLocalDiagIntegrand κ σ dn_u u dn_u u).re := by
  rw [uwvfLocalDiagIntegrand_self, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr hσ) (sq_nonneg _)

/-- Strict positivity of the diagonal self-pairing when $\sigma > 0$ and
$\gamma_-^K u \ne 0$. -/
theorem uwvfLocalDiagIntegrand_self_re_pos (κ : ℝ) {σ : ℝ} (hσ : 0 < σ) {dn_u u : ℂ}
    (hne : robinTraceMinusVal κ σ dn_u u ≠ 0) :
    0 < (uwvfLocalDiagIntegrand κ σ dn_u u dn_u u).re := by
  rw [uwvfLocalDiagIntegrand_self, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr hσ) (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Pointwise identity underlying UWVF coercivity:
$\sigma^{-1} |\gamma_-^{K_1} v|^2 + \sigma^{-1} |\gamma_+^{K_2} v|^2 -
2 \Re(\sigma^{-1} \gamma_-^{K_1} v \, \overline{\gamma_+^{K_2} v}) =
\sigma^{-1} |\gamma_-^{K_1} v - \gamma_+^{K_2} v|^2$. -/
theorem uwvf_jump_norm_sq_identity (κ σ : ℝ) (dn_v1 v1 dn_v2 v2 : ℂ) :
    σ⁻¹ * ‖robinTraceMinusVal κ σ dn_v1 v1‖ ^ 2 +
      σ⁻¹ * ‖robinTracePlusVal κ σ dn_v2 v2‖ ^ 2 -
      2 * (uwvfCouplingIntegrand κ σ dn_v1 v1 dn_v2 v2).re =
      σ⁻¹ * ‖robinTraceMinusVal κ σ dn_v1 v1 - robinTracePlusVal κ σ dn_v2 v2‖ ^ 2 := by
  set a := robinTraceMinusVal κ σ dn_v1 v1
  set b := robinTracePlusVal κ σ dn_v2 v2
  rw [uwvfCouplingIntegrand_def, mul_assoc]
  have hre : (((σ : ℂ))⁻¹ * (a * starRingEnd ℂ b)).re = σ⁻¹ * (a * starRingEnd ℂ b).re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre]
  have hnorm : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * starRingEnd ℂ b).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  rw [hnorm]
  ring

/-- The local diagonal part of the mesh-level UWVF sesquilinear form:
$\sum_{K \in \mathcal{T}} \int_{\partial K} \sigma^{-1} \gamma_-^K u \,
\overline{\gamma_-^K v}$ (`\eqref{eq:UWVF}`). -/
noncomputable def uwvfDiagForm {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_bdry : Mesh → Measure X) (dn_u u dn_v v : Mesh → X → ℂ) : ℂ :=
  ∑ K : Mesh, ∫ x, uwvfLocalDiagIntegrand κ (σ x) (dn_u K x) (u K x) (dn_v K x) (v K x)
    ∂(μ_bdry K)

theorem uwvfDiagForm_def {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_bdry : Mesh → Measure X) (dn_u u dn_v v : Mesh → X → ℂ) :
    uwvfDiagForm κ σ μ_bdry dn_u u dn_v v =
      ∑ K : Mesh, ∫ x, uwvfLocalDiagIntegrand κ (σ x) (dn_u K x) (u K x) (dn_v K x) (v K x)
        ∂(μ_bdry K) := by rfl

/-- The inter-element coupling part of the mesh-level UWVF sesquilinear form:
$\sum_{K_1 \in \mathcal{T}} \sum_{K_2 \in \mathcal{T}} \int_{\partial K_1 \cap \partial K_2}
\sigma^{-1} \gamma_-^{K_1} u \, \overline{\gamma_+^{K_2} v}$ (`\eqref{eq:UWVF}`). -/
noncomputable def uwvfCouplingForm {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_int : Mesh → Mesh → Measure X) (dn_u u dn_v v : Mesh → X → ℂ) : ℂ :=
  ∑ K₁ : Mesh, ∑ K₂ : Mesh,
    ∫ x, uwvfCouplingIntegrand κ (σ x) (dn_u K₁ x) (u K₁ x) (dn_v K₂ x) (v K₂ x)
      ∂(μ_int K₁ K₂)

theorem uwvfCouplingForm_def {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_int : Mesh → Mesh → Measure X) (dn_u u dn_v v : Mesh → X → ℂ) :
    uwvfCouplingForm κ σ μ_int dn_u u dn_v v =
      ∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, uwvfCouplingIntegrand κ (σ x) (dn_u K₁ x) (u K₁ x) (dn_v K₂ x) (v K₂ x)
          ∂(μ_int K₁ K₂) := by rfl

/-- The full mesh-level UWVF sesquilinear form
$a_{\mathrm{UWVF}}(u, v) = \sum_K \int_{\partial K} \sigma^{-1} \gamma_-^K u \,
\overline{\gamma_-^K v} - \sum_{K_1, K_2} \int_{\partial K_1 \cap \partial K_2} \sigma^{-1}
\gamma_-^{K_1} u \, \overline{\gamma_+^{K_2} v}$ (`\eqref{eq:UWVF}`). -/
noncomputable def uwvfForm {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_bdry : Mesh → Measure X) (μ_int : Mesh → Mesh → Measure X)
    (dn_u u dn_v v : Mesh → X → ℂ) : ℂ :=
  uwvfDiagForm κ σ μ_bdry dn_u u dn_v v - uwvfCouplingForm κ σ μ_int dn_u u dn_v v

theorem uwvfForm_def {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_bdry : Mesh → Measure X) (μ_int : Mesh → Mesh → Measure X)
    (dn_u u dn_v v : Mesh → X → ℂ) :
    uwvfForm κ σ μ_bdry μ_int dn_u u dn_v v =
      uwvfDiagForm κ σ μ_bdry dn_u u dn_v v - uwvfCouplingForm κ σ μ_int dn_u u dn_v v := by rfl

/-- The mesh-level UWVF right-hand side functional
$\ell_{\mathrm{UWVF}}(v) = \sum_{K \in \mathcal{T}} \int_{\partial K \cap \partial\Omega}
\sigma^{-1} g \, \overline{\gamma_+^K v}$ (`\eqref{eq:UWVF}`). -/
noncomputable def uwvfRhs {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_ext : Mesh → Measure X) (g : X → ℂ) (dn_v v : Mesh → X → ℂ) : ℂ :=
  ∑ K : Mesh, ∫ x, uwvfRhsIntegrand κ (σ x) (g x) (dn_v K x) (v K x) ∂(μ_ext K)

theorem uwvfRhs_def {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (μ_ext : Mesh → Measure X) (g : X → ℂ) (dn_v v : Mesh → X → ℂ) :
    uwvfRhs κ σ μ_ext g dn_v v =
      ∑ K : Mesh, ∫ x, uwvfRhsIntegrand κ (σ x) (g x) (dn_v K x) (v K x) ∂(μ_ext K) := by rfl

private lemma integrable_finset_sum_measure_iff {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {s : Finset ι} {ν : ι → Measure X} {f : X → E} :
    Integrable f (∑ i ∈ s, ν i) ↔ ∀ i ∈ s, Integrable f (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure, ih]
    simp [Finset.mem_insert, forall_eq_or_imp]

private lemma integral_finset_sum_measure {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {ν : ι → Measure X} {f : X → E}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable f (ν a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable f (ν i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure hfa (integrable_finset_sum_measure_iff.mpr hfs), ih hfs]

/-- Partitioning a boundary integral over $\partial K = \big(\bigcup_{K_2} (\partial K \cap
\partial K_2)\big) \cup (\partial K \cap \partial\Omega)$ into interior interface integrals and
the exterior boundary integral. -/
theorem integral_partition_bdry {Mesh X E : Type*} [Fintype Mesh] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ_bdry : Mesh → Measure X) (μ_int : Mesh → Mesh → Measure X) (μ_ext : Mesh → Measure X)
    (hpart : ∀ K, μ_bdry K = (∑ K₂ : Mesh, μ_int K K₂) + μ_ext K)
    (K : Mesh) (f : X → E) (hf : Integrable f (μ_bdry K)) :
    ∫ x, f x ∂(μ_bdry K) =
      (∑ K₂ : Mesh, ∫ x, f x ∂(μ_int K K₂)) + ∫ x, f x ∂(μ_ext K) := by
  have hf_sum : Integrable f (∑ K₂ : Mesh, μ_int K K₂) := by
    rw [hpart K] at hf
    exact hf.left_of_add_measure
  have hf_ext : Integrable f (μ_ext K) := by
    rw [hpart K] at hf
    exact hf.right_of_add_measure
  have hf_int : ∀ K₂ ∈ (Finset.univ : Finset Mesh), Integrable f (μ_int K K₂) :=
    integrable_finset_sum_measure_iff.mp hf_sum
  rw [hpart K, integral_add_measure hf_sum hf_ext, integral_finset_sum_measure hf_int]

/-- **UWVF Consistency with the Helmholtz impedance BVP (`\eqref{eq:BVP}`, `\eqref{eq:UWVF}`)**:
If an exact BVP solution $u$ and any Trefftz test function $v$ satisfy Green's second identity
on each mesh element $K$, $u$ satisfies inter-element transmission continuity
($u|_{K_1} = u|_{K_2}$ and $\partial_{\mathbf{n}_{K_1}} u = -\partial_{\mathbf{n}_{K_2}} u$,
hence $\gamma_-^{K_1} u = \gamma_+^{K_2} u$) on each interior interface
$\partial K_1 \cap \partial K_2$, and $u$ satisfies the impedance boundary condition
$\gamma_+^K u = \partial_{\mathbf{n}_K} u - i \kappa \sigma u = g$ on
$\partial K \cap \partial\Omega$, then $u$ solves the UWVF variational equation `\eqref{eq:UWVF}`
against $v$. -/
theorem uwvf_consistent {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ) (g : X → ℂ)
    (μ_bdry : Mesh → Measure X) (μ_int : Mesh → Mesh → Measure X) (μ_ext : Mesh → Measure X)
    (dn_u u dn_v v : Mesh → X → ℂ)
    (hpart : ∀ K, μ_bdry K = (∑ K₂ : Mesh, μ_int K K₂) + μ_ext K)
    (hμ_symm : ∀ K₁ K₂, μ_int K₁ K₂ = μ_int K₂ K₁)
    (hσ : ∀ K, ∀ᵐ x ∂(μ_bdry K), σ x ≠ 0)
    (hint_minus : ∀ K, Integrable
      (fun x ↦ uwvfLocalDiagIntegrand κ (σ x) (dn_u K x) (u K x) (dn_v K x) (v K x))
      (μ_bdry K))
    (hint_plus : ∀ K, Integrable
      (fun x ↦ ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u K x) (u K x) *
        starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v K x) (v K x)))
      (μ_bdry K))
    (hgreen : ∀ K,
      ∫ x, (u K x * starRingEnd ℂ (dn_v K x) - dn_u K x * starRingEnd ℂ (v K x))
        ∂(μ_bdry K) = 0)
    (htrans : ∀ K₁ K₂, ∀ᵐ x ∂(μ_int K₁ K₂), u K₁ x = u K₂ x ∧ dn_u K₁ x = -dn_u K₂ x)
    (hbc : ∀ K, ∀ᵐ x ∂(μ_ext K),
      robinTracePlusVal κ (σ x) (dn_u K x) (u K x) = g x) :
    uwvfForm κ σ μ_bdry μ_int dn_u u dn_v v = uwvfRhs κ σ μ_ext g dn_v v := by
  rw [uwvfForm_def, uwvfDiagForm_def, uwvfCouplingForm_def, uwvfRhs_def]
  have hdiag :
      (∑ K : Mesh, ∫ x, uwvfLocalDiagIntegrand κ (σ x) (dn_u K x) (u K x) (dn_v K x) (v K x)
        ∂(μ_bdry K)) =
        (∑ K₂ : Mesh, ∑ K₁ : Mesh,
          ∫ x, ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u K₂ x) (u K₂ x) *
            starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)) ∂(μ_int K₂ K₁)) +
        ∑ K : Mesh,
          ∫ x, ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u K x) (u K x) *
            starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v K x) (v K x)) ∂(μ_ext K) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [local_robin_bilinear_isometry (μ_bdry K) κ σ (dn_u K) (u K) (dn_v K) (v K)
      (hσ K) (hint_minus K) (hint_plus K) (hgreen K)]
    exact integral_partition_bdry μ_bdry μ_int μ_ext hpart K _ (hint_plus K)
  have hint_eq :
      (∑ K₂ : Mesh, ∑ K₁ : Mesh,
        ∫ x, ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u K₂ x) (u K₂ x) *
          starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)) ∂(μ_int K₂ K₁)) =
      ∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, uwvfCouplingIntegrand κ (σ x) (dn_u K₁ x) (u K₁ x) (dn_v K₂ x) (v K₂ x)
          ∂(μ_int K₁ K₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K₁ _ ↦ Finset.sum_congr rfl fun K₂ _ ↦ ?_
    rw [hμ_symm K₂ K₁]
    refine integral_congr_ae ?_
    filter_upwards [htrans K₁ K₂] with x ⟨hu, hdn⟩
    rw [uwvfCouplingIntegrand_def, hu, hdn, robinTraceMinusVal_eq_plusVal_neg, neg_neg]
  have hext_eq :
      (∑ K : Mesh,
        ∫ x, ((σ x : ℂ))⁻¹ * robinTracePlusVal κ (σ x) (dn_u K x) (u K x) *
          starRingEnd ℂ (robinTracePlusVal κ (σ x) (dn_v K x) (v K x)) ∂(μ_ext K)) =
      ∑ K : Mesh, ∫ x, uwvfRhsIntegrand κ (σ x) (g x) (dn_v K x) (v K x) ∂(μ_ext K) := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [hbc K] with x hx
    rw [uwvfRhsIntegrand_def, hx]
  rw [hdiag, hint_eq, hext_eq]
  ring

/-- **UWVF Skeleton-Norm Identity**: Assuming symmetric interior interface measures and the
local Green isometry for a Trefftz test function $v$, twice the real part of the UWVF form
$a_{\mathrm{UWVF}}(v, v)$ decomposes into the squared inter-element Robin jump norm plus the
exterior boundary Robin trace energies. -/
theorem two_mul_re_uwvfForm_self {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ)
    (μ_bdry : Mesh → Measure X) (μ_int : Mesh → Mesh → Measure X) (μ_ext : Mesh → Measure X)
    (dn_v v : Mesh → X → ℂ)
    (hpart : ∀ K, μ_bdry K = (∑ K₂ : Mesh, μ_int K K₂) + μ_ext K)
    (hμ_symm : ∀ K₁ K₂, μ_int K₁ K₂ = μ_int K₂ K₁)
    (hint_minus : ∀ K, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) (μ_bdry K))
    (hint_plus : ∀ K, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) (μ_bdry K))
    (hint_coup : ∀ K₁ K₂, Integrable
      (fun x ↦ uwvfCouplingIntegrand κ (σ x) (dn_v K₁ x) (v K₁ x) (dn_v K₂ x) (v K₂ x))
      (μ_int K₁ K₂))
    (hiso :
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_bdry K)) =
      ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_bdry K)) :
    2 * (uwvfForm κ σ μ_bdry μ_int dn_v v dn_v v).re =
      (∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, (σ x)⁻¹ *
          ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x) -
            robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2 ∂(μ_int K₁ K₂)) +
      ∑ K : Mesh,
        ∫ x, (σ x)⁻¹ *
          (‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2 +
            ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) ∂(μ_ext K) := by
  have hre_diag :
      (uwvfDiagForm κ σ μ_bdry dn_v v dn_v v).re =
        ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
          ∂(μ_bdry K) := by
    rw [uwvfDiagForm_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hfun :
        (fun x ↦ uwvfLocalDiagIntegrand κ (σ x) (dn_v K x) (v K x) (dn_v K x) (v K x)) =
          fun x ↦ (((σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      exact uwvfLocalDiagIntegrand_self κ (σ x) (dn_v K x) (v K x)
    rw [hfun]
    have hcomm :=
      Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp (hint_minus K))
    simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] using hcomm.symm
  have hre_coup :
      (uwvfCouplingForm κ σ μ_int dn_v v dn_v v).re =
        ∑ K₁ : Mesh, ∑ K₂ : Mesh,
          ∫ x, (uwvfCouplingIntegrand κ (σ x) (dn_v K₁ x) (v K₁ x) (dn_v K₂ x) (v K₂ x)).re
            ∂(μ_int K₁ K₂) := by
    rw [uwvfCouplingForm_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun K₂ _ ↦ ?_
    exact (Complex.reCLM.integral_comp_comm (hint_coup K₁ K₂)).symm
  have hpart_minus :
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_bdry K)) =
        (∑ K₁ : Mesh, ∑ K₂ : Mesh,
          ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x)‖ ^ 2
            ∂(μ_int K₁ K₂)) +
        ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
          ∂(μ_ext K) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ ↦
      integral_partition_bdry μ_bdry μ_int μ_ext hpart K _ (hint_minus K)
  have hpart_plus :
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_bdry K)) =
        (∑ K₁ : Mesh, ∑ K₂ : Mesh,
          ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2
            ∂(μ_int K₁ K₂)) +
        ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
          ∂(μ_ext K) := by
    have hstep :
        (∑ K₂ : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2
          ∂(μ_bdry K₂)) =
          (∑ K₂ : Mesh, ∑ K₁ : Mesh,
            ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2
              ∂(μ_int K₂ K₁)) +
          ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
            ∂(μ_ext K) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ ↦
        integral_partition_bdry μ_bdry μ_int μ_ext hpart K _ (hint_plus K)
    rw [hstep]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K₁ _ ↦ Finset.sum_congr rfl fun K₂ _ ↦ ?_
    rw [hμ_symm K₂ K₁]
  have htwo_diag :
      2 * (uwvfDiagForm κ σ μ_bdry dn_v v dn_v v).re =
        (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
          ∂(μ_bdry K)) +
        ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
          ∂(μ_bdry K) := by
    rw [hre_diag, hiso]
    ring
  have hint_m_int : ∀ K₁ K₂, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x)‖ ^ 2)
      (μ_int K₁ K₂) := fun K₁ K₂ ↦ by
    have h := hint_minus K₁
    rw [hpart K₁] at h
    exact integrable_finset_sum_measure_iff.mp h.left_of_add_measure K₂ (Finset.mem_univ K₂)
  have hint_p_int : ∀ K₁ K₂, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2)
      (μ_int K₁ K₂) := fun K₁ K₂ ↦ by
    rw [hμ_symm K₁ K₂]
    have h := hint_plus K₂
    rw [hpart K₂] at h
    exact integrable_finset_sum_measure_iff.mp h.left_of_add_measure K₁ (Finset.mem_univ K₁)
  have hint_m_ext : ∀ K, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2)
      (μ_ext K) := fun K ↦ by
    have h := hint_minus K; rw [hpart K] at h; exact h.right_of_add_measure
  have hint_p_ext : ∀ K, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2)
      (μ_ext K) := fun K ↦ by
    have h := hint_plus K; rw [hpart K] at h; exact h.right_of_add_measure
  have hjump_sum :
      (∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x)‖ ^ 2 ∂(μ_int K₁ K₂)) +
      (∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2 ∂(μ_int K₁ K₂)) -
      2 * (∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, (uwvfCouplingIntegrand κ (σ x) (dn_v K₁ x) (v K₁ x) (dn_v K₂ x) (v K₂ x)).re
          ∂(μ_int K₁ K₂)) =
      ∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, (σ x)⁻¹ *
          ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x) -
            robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2 ∂(μ_int K₁ K₂) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K₂ _ ↦ ?_
    have hre_int : Integrable
        (fun x ↦ (uwvfCouplingIntegrand κ (σ x) (dn_v K₁ x) (v K₁ x) (dn_v K₂ x) (v K₂ x)).re)
        (μ_int K₁ K₂) :=
      Complex.reCLM.integrable_comp (hint_coup K₁ K₂)
    have hadd : Integrable
        (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x)‖ ^ 2 +
          (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2) (μ_int K₁ K₂) :=
      (hint_m_int K₁ K₂).add (hint_p_int K₁ K₂)
    rw [← integral_add (hint_m_int K₁ K₂) (hint_p_int K₁ K₂),
      ← integral_const_mul, ← integral_sub hadd (hre_int.const_mul 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact uwvf_jump_norm_sq_identity κ (σ x) (dn_v K₁ x) (v K₁ x) (dn_v K₂ x) (v K₂ x)
  have hext_sum :
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_ext K)) +
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_ext K)) =
      ∑ K : Mesh,
        ∫ x, (σ x)⁻¹ *
          (‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2 +
            ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) ∂(μ_ext K) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← integral_add (hint_m_ext K) (hint_p_ext K)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [uwvfForm_def, Complex.sub_re, mul_sub, htwo_diag, hpart_minus, hpart_plus, hre_coup]
  linarith [hjump_sum, hext_sum]

/-- **UWVF Coercivity in the Skeleton Norm**: For positive impedance parameter $\sigma > 0$, the
real part of the UWVF sesquilinear form is bounded below by half the exterior Robin trace energy
(and in particular is nonnegative). -/
theorem uwvfForm_coercive {Mesh X : Type*} [Fintype Mesh] [MeasurableSpace X]
    (κ : ℝ) (σ : X → ℝ)
    (μ_bdry : Mesh → Measure X) (μ_int : Mesh → Mesh → Measure X) (μ_ext : Mesh → Measure X)
    (dn_v v : Mesh → X → ℂ)
    (hpart : ∀ K, μ_bdry K = (∑ K₂ : Mesh, μ_int K K₂) + μ_ext K)
    (hμ_symm : ∀ K₁ K₂, μ_int K₁ K₂ = μ_int K₂ K₁)
    (hσ : ∀ x, 0 ≤ σ x)
    (hint_minus : ∀ K, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) (μ_bdry K))
    (hint_plus : ∀ K, Integrable
      (fun x ↦ (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) (μ_bdry K))
    (hint_coup : ∀ K₁ K₂, Integrable
      (fun x ↦ uwvfCouplingIntegrand κ (σ x) (dn_v K₁ x) (v K₁ x) (dn_v K₂ x) (v K₂ x))
      (μ_int K₁ K₂))
    (hiso :
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_bdry K)) =
      ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_bdry K)) :
    (1 / 2 : ℝ) * (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_ext K)) ≤ (uwvfForm κ σ μ_bdry μ_int dn_v v dn_v v).re ∧
      0 ≤ (uwvfForm κ σ μ_bdry μ_int dn_v v dn_v v).re := by
  have hid := two_mul_re_uwvfForm_self κ σ μ_bdry μ_int μ_ext dn_v v
    hpart hμ_symm hint_minus hint_plus hint_coup hiso
  have hjump_nonneg :
      0 ≤ ∑ K₁ : Mesh, ∑ K₂ : Mesh,
        ∫ x, (σ x)⁻¹ *
          ‖robinTraceMinusVal κ (σ x) (dn_v K₁ x) (v K₁ x) -
            robinTracePlusVal κ (σ x) (dn_v K₂ x) (v K₂ x)‖ ^ 2 ∂(μ_int K₁ K₂) :=
    Finset.sum_nonneg fun K₁ _ ↦ Finset.sum_nonneg fun K₂ _ ↦
      integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr (hσ x)) (sq_nonneg _)
  have hext_ge :
      (∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_ext K)) ≤
      ∑ K : Mesh,
        ∫ x, (σ x)⁻¹ *
          (‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2 +
            ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) ∂(μ_ext K) := by
    refine Finset.sum_le_sum fun K _ ↦ ?_
    have hm_ext : Integrable
        (fun x ↦ (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) (μ_ext K) := by
      have h := hint_minus K; rw [hpart K] at h; exact h.right_of_add_measure
    have hp_ext : Integrable
        (fun x ↦ (σ x)⁻¹ * ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2) (μ_ext K) := by
      have h := hint_plus K; rw [hpart K] at h; exact h.right_of_add_measure
    have hsum_int : Integrable
        (fun x ↦ (σ x)⁻¹ * (‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2 +
          ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2)) (μ_ext K) := by
      refine (hm_ext.add hp_ext).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]
      ring
    refine integral_mono hm_ext hsum_int fun x ↦ ?_
    have hinv := inv_nonneg.mpr (hσ x)
    nlinarith [sq_nonneg ‖robinTracePlusVal κ (σ x) (dn_v K x) (v K x)‖]
  have hext_nonneg :
      0 ≤ ∑ K : Mesh, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal κ (σ x) (dn_v K x) (v K x)‖ ^ 2
        ∂(μ_ext K) :=
    Finset.sum_nonneg fun K _ ↦
      integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr (hσ x)) (sq_nonneg _)
  constructor <;> linarith

/-! ## §5.3. Algebraic UWVF System $(\mathbf{D} - \mathbf{C}) \mathbf{u} = \mathbf{b}$ and
Local Block-Diagonal Inversion -/

/-- Equivalence between the algebraic UWVF system $(\mathbf{D} - \mathbf{C}) \mathbf{u} =
\mathbf{b}$ and its left-preconditioned form $(\mathbf{I} - \mathbf{D}^{-1} \mathbf{C})
\mathbf{u} = \mathbf{D}^{-1} \mathbf{b}$ for any invertible diagonal block matrix $\mathbf{D}$. -/
theorem uwvf_linear_system_equiv {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (D C : Matrix Idx Idx ℂ) (hD : IsUnit D.det) (u b : Idx → ℂ) :
    (D - C).mulVec u = b ↔
      ((1 : Matrix Idx Idx ℂ) - D⁻¹ * C).mulVec u = D⁻¹.mulVec b := by
  have hmul : D⁻¹ * (D - C) = (1 : Matrix Idx Idx ℂ) - D⁻¹ * C := by
    rw [mul_sub, Matrix.nonsing_inv_mul D hD]
  have hmul' : D * ((1 : Matrix Idx Idx ℂ) - D⁻¹ * C) = D - C := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD, one_mul]
  constructor
  · intro h
    have := congrArg D⁻¹.mulVec h
    simpa only [Matrix.mulVec_mulVec, hmul] using this
  · intro h
    have := congrArg D.mulVec h
    simpa only [Matrix.mulVec_mulVec, hmul', Matrix.mul_nonsing_inv D hD,
      Matrix.one_mulVec] using this

/-- Corollary of `uwvf_linear_system_equiv` when $\mathbf{D}$ is Hermitian positive-definite. -/
theorem uwvf_linear_system_equiv_of_posDef {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (D C : Matrix Idx Idx ℂ) (hD : D.PosDef) (u b : Idx → ℂ) :
    (D - C).mulVec u = b ↔
      ((1 : Matrix Idx Idx ℂ) - D⁻¹ * C).mulVec u = D⁻¹.mulVec b :=
  uwvf_linear_system_equiv D C ((Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit) u b

/-- The conjugate transpose of a block-diagonal matrix is computed elementwise. -/
theorem blockDiagonal_conjTranspose {Mesh Loc : Type*} [DecidableEq Mesh]
    (D_block : Mesh → Matrix Loc Loc ℂ) :
    (Matrix.blockDiagonal D_block)ᴴ = Matrix.blockDiagonal (fun K ↦ (D_block K)ᴴ) := by
  ext ⟨i, K₁⟩ ⟨j, K₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply]
  split_ifs with h₁ h₂ h₂
  · subst h₁; rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

/-- A block-diagonal matrix $\mathbf{D}$ is Hermitian if and only if each element block
$\mathbf{D}_K$ is Hermitian. -/
theorem blockDiagonal_isHermitian_iff {Mesh Loc : Type*} [DecidableEq Mesh]
    (D_block : Mesh → Matrix Loc Loc ℂ) :
    (Matrix.blockDiagonal D_block).IsHermitian ↔ ∀ K, (D_block K).IsHermitian := by
  rw [Matrix.IsHermitian, blockDiagonal_conjTranspose]
  constructor
  · intro h K
    rw [Matrix.IsHermitian]
    ext i j
    have hij := congrFun (congrFun h (i, K)) (j, K)
    simpa only [Matrix.blockDiagonal_apply_eq] using hij
  · intro h
    ext ⟨i, K₁⟩ ⟨j, K₂⟩
    simp only [Matrix.blockDiagonal_apply]
    split_ifs with hK
    · subst hK
      exact congrFun (congrFun (h K₁).eq i) j
    · rfl

/-- The determinant of a block-diagonal matrix is a unit if and only if every element block has
unit determinant. -/
theorem blockDiagonal_isUnit_det_iff {Mesh Loc : Type*} [Fintype Mesh] [DecidableEq Mesh]
    [Fintype Loc] [DecidableEq Loc] (D_block : Mesh → Matrix Loc Loc ℂ) :
    IsUnit (Matrix.blockDiagonal D_block).det ↔ ∀ K, IsUnit (D_block K).det := by
  rw [Matrix.det_blockDiagonal, IsUnit.prod_iff]
  simp

/-- Inversion of a nonsingular block-diagonal matrix $\mathbf{D}$ is a local (elementwise)
operation: $(\mathrm{blockDiag}_K \mathbf{D}_K)^{-1} =
\mathrm{blockDiag}_K (\mathbf{D}_K^{-1})$. -/
theorem blockDiagonal_inv {Mesh Loc : Type*} [Fintype Mesh] [DecidableEq Mesh]
    [Fintype Loc] [DecidableEq Loc] (D_block : Mesh → Matrix Loc Loc ℂ)
    (hD : ∀ K, IsUnit (D_block K).det) :
    (Matrix.blockDiagonal D_block)⁻¹ = Matrix.blockDiagonal (fun K ↦ (D_block K)⁻¹) := by
  have hunit : IsUnit (Matrix.blockDiagonal D_block).det :=
    (blockDiagonal_isUnit_det_iff D_block).mpr hD
  have hmul :
      Matrix.blockDiagonal (fun K ↦ (D_block K)⁻¹) * Matrix.blockDiagonal D_block = 1 := by
    rw [← Matrix.blockDiagonal_mul]
    have hfun : (fun K ↦ (D_block K)⁻¹ * D_block K) = (1 : Mesh → Matrix Loc Loc ℂ) := by
      ext K i j
      simp [Matrix.nonsing_inv_mul (D_block K) (hD K)]
    rw [hfun, Matrix.blockDiagonal_one]
  calc
    (Matrix.blockDiagonal D_block)⁻¹
        = 1 * (Matrix.blockDiagonal D_block)⁻¹ := (one_mul _).symm
    _ = (Matrix.blockDiagonal (fun K ↦ (D_block K)⁻¹) * Matrix.blockDiagonal D_block) *
          (Matrix.blockDiagonal D_block)⁻¹ := by rw [hmul]
    _ = Matrix.blockDiagonal (fun K ↦ (D_block K)⁻¹) *
          (Matrix.blockDiagonal D_block * (Matrix.blockDiagonal D_block)⁻¹) :=
          Matrix.mul_assoc _ _ _
    _ = Matrix.blockDiagonal (fun K ↦ (D_block K)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hunit, mul_one]

/-- A block-diagonal matrix $\mathbf{D}$ is Hermitian positive-definite if and only if every
element block $\mathbf{D}_K$ is positive-definite. -/
theorem blockDiagonal_posDef_iff {Mesh Loc : Type*} [Finite Mesh] [DecidableEq Mesh]
    [Finite Loc] (D_block : Mesh → Matrix Loc Loc ℂ) :
    (Matrix.blockDiagonal D_block).PosDef ↔ ∀ K, (D_block K).PosDef := by
  classical
  have : Fintype Mesh := Fintype.ofFinite Mesh
  have : Fintype Loc := Fintype.ofFinite Loc
  simp only [Matrix.posDef_iff_dotProduct_mulVec, blockDiagonal_isHermitian_iff]
  constructor
  · rintro ⟨hH, hpos⟩ K
    refine ⟨hH K, fun x hx ↦ ?_⟩
    let y : Loc × Mesh → ℂ := fun p ↦ if p.2 = K then x p.1 else 0
    have hy : y ≠ 0 := by
      intro hy0; apply hx; ext i
      have hi := congrFun hy0 (i, K)
      simpa [y] using hi
    have hquad :
        star y ⬝ᵥ (Matrix.blockDiagonal D_block *ᵥ y) = star x ⬝ᵥ (D_block K *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type_right]
      have hterm :
          ∀ K' : Mesh,
            (∑ i : Loc, star (y (i, K')) *
              ∑ p : Loc × Mesh, Matrix.blockDiagonal D_block (i, K') p * y p) =
            if K' = K then ∑ i : Loc, star (x i) * ∑ j : Loc, D_block K i j * x j else 0 := by
        intro K'
        split_ifs with hK
        · subst hK
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [y, ↓reduceIte]
          congr 1
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single K']
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.blockDiagonal_apply_eq]
          · intro K'' _ hne
            exact Finset.sum_eq_zero fun j _ ↦ by simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ K') hmem
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [y, hK]
      simp_rw [hterm]
      simp
    rw [← hquad]
    exact hpos hy
  · intro h
    refine ⟨fun K ↦ (h K).1, fun y hy ↦ ?_⟩
    have hex : ∃ K : Mesh, (fun i : Loc ↦ y (i, K)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy
      ext ⟨i, K⟩
      exact congrFun (hall K) i
    have hsplit :
        star y ⬝ᵥ (Matrix.blockDiagonal D_block *ᵥ y) =
          ∑ K : Mesh, star (fun i ↦ y (i, K)) ⬝ᵥ (D_block K *ᵥ fun i ↦ y (i, K)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single K]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.blockDiagonal_apply_eq]
      · intro K' _ hne
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [Matrix.blockDiagonal_apply_ne _ _ _ hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ K) hmem
    rw [hsplit]
    obtain ⟨K₀, hK₀⟩ := hex
    refine Finset.sum_pos' (fun K _ ↦ ?_) ⟨K₀, Finset.mem_univ K₀, (h K₀).2 hK₀⟩
    by_cases hK : (fun i : Loc ↦ y (i, K)) = 0
    · simp [hK]
    · exact le_of_lt ((h K).2 hK)

/-! ## §5.4. Oversampled Regularised UWVF and Truncated SVD Pseudo-Inverse (`\eqref{eq:LSEreg}`) -/

/-- When $\sigma_q \ge \epsilon \sigma_1$, the truncated reciprocal singular value equals
$\sigma_q^{-1}$. -/
theorem truncatedSingularInv_of_ge {ε σ₁ σ_q : ℝ} (h : ε * σ₁ ≤ σ_q) :
    truncatedSingularInv ε σ₁ σ_q = σ_q⁻¹ := by
  rw [truncatedSingularInv_def, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

/-- When $\sigma_q < \epsilon \sigma_1$, the truncated reciprocal singular value is $0$. -/
theorem truncatedSingularInv_of_lt {ε σ₁ σ_q : ℝ} (h : σ_q < ε * σ₁) :
    truncatedSingularInv ε σ₁ σ_q = 0 := by
  rw [truncatedSingularInv_def, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le.mpr h)

/-- The truncated reciprocal singular value is nonnegative for $\epsilon > 0$ and $\sigma_1 > 0$. -/
theorem truncatedSingularInv_nonneg {ε σ₁ σ_q : ℝ} (hε : 0 < ε) (hσ₁ : 0 < σ₁) :
    0 ≤ truncatedSingularInv ε σ₁ σ_q := by
  rw [truncatedSingularInv_def]
  split_ifs with h
  · exact inv_nonneg.mpr (le_trans (mul_pos hε hσ₁).le h)
  · exact le_refl 0

/-- **Regularization stability bound**: Every truncated reciprocal singular value is bounded in
magnitude by $(\epsilon \sigma_1)^{-1}$. -/
theorem abs_truncatedSingularInv_le {ε σ₁ : ℝ} (hε : 0 < ε) (hσ₁ : 0 < σ₁) (σ_q : ℝ) :
    |truncatedSingularInv ε σ₁ σ_q| ≤ (ε * σ₁)⁻¹ := by
  have hpos : 0 < ε * σ₁ := mul_pos hε hσ₁
  rw [abs_of_nonneg (truncatedSingularInv_nonneg hε hσ₁), truncatedSingularInv_def]
  split_ifs with h
  · exact inv_anti₀ hpos h
  · exact inv_nonneg.mpr hpos.le

/-- Product of the truncated reciprocal singular value with the singular value $\sigma_q$:
equals $1$ if $\sigma_q \ge \epsilon \sigma_1$ and $0$ otherwise. -/
theorem truncatedSingularInv_mul_self {ε σ₁ σ_q : ℝ} (hε : 0 < ε) (hσ₁ : 0 < σ₁) :
    truncatedSingularInv ε σ₁ σ_q * σ_q = if ε * σ₁ ≤ σ_q then 1 else 0 := by
  rw [truncatedSingularInv_def]
  split_ifs with h
  · exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le (mul_pos hε hσ₁) h))
  · simp

/-- Scalar Moore–Penrose idempotence for the truncated reciprocal singular value. -/
theorem truncatedSingularInv_mul_self_mul_inv {ε σ₁ σ_q : ℝ} (hε : 0 < ε) (hσ₁ : 0 < σ₁) :
    truncatedSingularInv ε σ₁ σ_q * σ_q * truncatedSingularInv ε σ₁ σ_q =
      truncatedSingularInv ε σ₁ σ_q := by
  rw [truncatedSingularInv_mul_self hε hσ₁, truncatedSingularInv_def]
  split_ifs <;> simp

/-- Rectangular diagonal product
$\mathbf{\Sigma}_{K,\epsilon}^\dagger \mathbf{\Sigma}_K =
\mathrm{diag}(\mathbf{1}_{\sigma_q \ge \epsilon \sigma_1})$ under oversampling
$N_K^{\mathrm{trial}} \le N_K^{\mathrm{test}}$. -/
theorem truncatedSigmaPinverse_mul_svdSigmaMatrix {N_trial N_test : ℕ} {ε σ₁ : ℝ}
    (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁) (σ : Fin N_trial → ℝ) :
    truncatedSigmaPinverse N_trial N_test ε σ₁ σ * svdSigmaMatrix N_trial N_test σ =
      Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, truncatedSigmaPinverse_apply, svdSigmaMatrix_apply,
    Matrix.diagonal_apply]
  have hlt : q₁.1 < N_test := lt_of_lt_of_le q₁.2 hN
  rw [Finset.sum_eq_single (⟨q₁.1, hlt⟩ : Fin N_test)]
  · simp only [↓reduceIte]
    by_cases hq : q₁ = q₂
    · subst hq
      simp only [↓reduceIte]
      have hmul := truncatedSingularInv_mul_self (σ_q := σ q₁) hε hσ₁
      have hcast : ((truncatedSingularInv ε σ₁ (σ q₁) : ℂ) * (σ q₁ : ℂ)) =
          ((truncatedSingularInv ε σ₁ (σ q₁) * σ q₁ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hmul]
      split_ifs <;> simp
    · have hne : q₁.1 ≠ q₂.1 := fun h ↦ hq (Fin.ext h)
      simp [hq, hne]
  · intro r _ hr
    have hne : q₁.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- In the well-conditioned regime where every singular value satisfies
$\sigma_q \ge \epsilon \sigma_1$, $\mathbf{\Sigma}_{K,\epsilon}^\dagger$ is an exact left inverse
of $\mathbf{\Sigma}_K$. -/
theorem truncatedSigmaPinverse_mul_svdSigmaMatrix_eq_one {N_trial N_test : ℕ} {ε σ₁ : ℝ}
    (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁) (σ : Fin N_trial → ℝ)
    (hcond : ∀ q : Fin N_trial, ε * σ₁ ≤ σ q) :
    truncatedSigmaPinverse N_trial N_test ε σ₁ σ * svdSigmaMatrix N_trial N_test σ = 1 := by
  rw [truncatedSigmaPinverse_mul_svdSigmaMatrix hN hε hσ₁ σ]
  have hfun : (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) = fun _ ↦ 1 := by
    ext q
    simp [hcond q]
  rw [hfun, Matrix.diagonal_one]

/-- In the square well-conditioned regime ($N_K^{\mathrm{trial}} = N_K^{\mathrm{test}}$ and
$\sigma_q \ge \epsilon \sigma_1$ for all $q$), $\mathbf{\Sigma}_{K,\epsilon}^\dagger$ is also an
exact right inverse of $\mathbf{\Sigma}_K$. -/
theorem svdSigmaMatrix_mul_truncatedSigmaPinverse_eq_one {N : ℕ} {ε σ₁ : ℝ}
    (hε : 0 < ε) (hσ₁ : 0 < σ₁) (σ : Fin N → ℝ) (hcond : ∀ q : Fin N, ε * σ₁ ≤ σ q) :
    svdSigmaMatrix N N σ * truncatedSigmaPinverse N N ε σ₁ σ = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, svdSigmaMatrix_apply, truncatedSigmaPinverse_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single r₁]
  · simp only [↓reduceIte]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte]
      have hne : σ r₁ ≠ 0 := ne_of_gt (lt_of_lt_of_le (mul_pos hε hσ₁) (hcond r₁))
      rw [truncatedSingularInv_of_ge (hcond r₁)]
      exact_mod_cast mul_inv_cancel₀ hne
    · have hne : r₁.1 ≠ r₂.1 := fun h ↦ hr (Fin.ext h)
      simp [hr, hne]
  · intro q _ hq
    have hne : r₁.1 ≠ q.1 := fun h ↦ hq (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Product $\mathbf{D}_{K,\epsilon}^\dagger \mathbf{D}_K$ in terms of the right singular vectors
$\mathbf{V}_K$ and the truncated spectral projector. -/
theorem truncatedBlockPinverse_mul_svd {N_trial N_test : ℕ}
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    {ε σ₁ : ℝ} (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N_trial → ℝ) (hU : Uᴴ * U = 1) :
    truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
      (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) =
      V * Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) * Vᴴ := by
  rw [truncatedBlockPinverse_def]
  calc
    V * truncatedSigmaPinverse N_trial N_test ε σ₁ σ * Uᴴ *
        (U * svdSigmaMatrix N_trial N_test σ * Vᴴ)
        = V * (truncatedSigmaPinverse N_trial N_test ε σ₁ σ * (Uᴴ * U)) *
            svdSigmaMatrix N_trial N_test σ * Vᴴ := by
          simp only [Matrix.mul_assoc]
    _ = V * (truncatedSigmaPinverse N_trial N_test ε σ₁ σ * svdSigmaMatrix N_trial N_test σ) *
          Vᴴ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) * Vᴴ := by
          rw [truncatedSigmaPinverse_mul_svdSigmaMatrix hN hε hσ₁ σ]

/-- **Moore–Penrose reflexive generalized inverse identity**:
$\mathbf{D}_{K,\epsilon}^\dagger \mathbf{D}_K \mathbf{D}_{K,\epsilon}^\dagger =
\mathbf{D}_{K,\epsilon}^\dagger$. -/
theorem truncatedBlockPinverse_mul_svd_mul_pinverse {N_trial N_test : ℕ}
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    {ε σ₁ : ℝ} (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N_trial → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
      (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) *
      truncatedBlockPinverse N_trial N_test U V ε σ₁ σ =
      truncatedBlockPinverse N_trial N_test U V ε σ₁ σ := by
  rw [truncatedBlockPinverse_mul_svd U V hN hε hσ₁ σ hU, truncatedBlockPinverse_def]
  have hdiag_mul :
      Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) *
        truncatedSigmaPinverse N_trial N_test ε σ₁ σ =
      truncatedSigmaPinverse N_trial N_test ε σ₁ σ := by
    ext q r
    rw [Matrix.diagonal_mul]
    simp only [truncatedSigmaPinverse_apply]
    split_ifs with h₁ h₂
    · simp
    · simp
    · rw [truncatedSingularInv_of_lt (not_le.mp h₁)]
      simp
    · simp
  calc
    V * Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) * Vᴴ *
        (V * truncatedSigmaPinverse N_trial N_test ε σ₁ σ * Uᴴ)
        = V * (Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) *
            (Vᴴ * V)) * truncatedSigmaPinverse N_trial N_test ε σ₁ σ * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) *
          truncatedSigmaPinverse N_trial N_test ε σ₁ σ) * Uᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = V * truncatedSigmaPinverse N_trial N_test ε σ₁ σ * Uᴴ := by rw [hdiag_mul]

/-- **Truncated SVD reconstruction identity**:
$\mathbf{D}_K \mathbf{D}_{K,\epsilon}^\dagger \mathbf{D}_K$ equals the truncated SVD
$\mathbf{U}_K \mathbf{\Sigma}_{K,\epsilon} \mathbf{V}_K^*$ keeping only singular values
$\sigma_q \ge \epsilon \sigma_1$. -/
theorem svd_mul_truncatedBlockPinverse_mul_svd {N_trial N_test : ℕ}
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    {ε σ₁ : ℝ} (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N_trial → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) *
      truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
      (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) =
      U * svdSigmaMatrix N_trial N_test (fun q ↦ if ε * σ₁ ≤ σ q then σ q else 0) * Vᴴ := by
  have hmul_diag :
      svdSigmaMatrix N_trial N_test σ *
        Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) =
      svdSigmaMatrix N_trial N_test (fun q ↦ if ε * σ₁ ≤ σ q then σ q else 0) := by
    ext r q
    rw [Matrix.mul_diagonal]
    simp only [svdSigmaMatrix_apply]
    split_ifs <;> simp
  calc
    (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) *
        truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
        (U * svdSigmaMatrix N_trial N_test σ * Vᴴ)
        = (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) *
            (truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
              (U * svdSigmaMatrix N_trial N_test σ * Vᴴ)) := by
          simp only [Matrix.mul_assoc]
    _ = (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) *
          (V * Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) *
            Vᴴ) := by
          rw [truncatedBlockPinverse_mul_svd U V hN hε hσ₁ σ hU]
    _ = U * (svdSigmaMatrix N_trial N_test σ * (Vᴴ * V)) *
          Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) * Vᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (svdSigmaMatrix N_trial N_test σ *
          Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0)) * Vᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * svdSigmaMatrix N_trial N_test (fun q ↦ if ε * σ₁ ≤ σ q then σ q else 0) * Vᴴ := by
          rw [hmul_diag]

/-- **Moore–Penrose Hermitian projector property**:
$\mathbf{D}_{K,\epsilon}^\dagger \mathbf{D}_K$ is Hermitian. -/
theorem isHermitian_truncatedBlockPinverse_mul_svd {N_trial N_test : ℕ}
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    {ε σ₁ : ℝ} (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N_trial → ℝ) (hU : Uᴴ * U = 1) :
    (truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
      (U * svdSigmaMatrix N_trial N_test σ * Vᴴ)).IsHermitian := by
  rw [truncatedBlockPinverse_mul_svd U V hN hε hσ₁ σ hU, Matrix.IsHermitian]
  have hdiag :
      (Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0))ᴴ =
      Matrix.diagonal (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext q
    by_cases h : ε * σ₁ ≤ σ q <;> simp [h]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hdiag, Matrix.mul_assoc]

/-- **Exact left-inverse recovery in the well-conditioned regime**: when all singular values
satisfy $\sigma_q \ge \epsilon \sigma_1$, $\mathbf{D}_{K,\epsilon}^\dagger \mathbf{D}_K =
\mathbf{I}$. -/
theorem truncatedBlockPinverse_mul_svd_eq_one {N_trial N_test : ℕ}
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    {ε σ₁ : ℝ} (hN : N_trial ≤ N_test) (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N_trial → ℝ) (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1)
    (hcond : ∀ q : Fin N_trial, ε * σ₁ ≤ σ q) :
    truncatedBlockPinverse N_trial N_test U V ε σ₁ σ *
      (U * svdSigmaMatrix N_trial N_test σ * Vᴴ) = 1 := by
  rw [truncatedBlockPinverse_mul_svd U V hN hε hσ₁ σ hU]
  have hfun : (fun q : Fin N_trial ↦ if ε * σ₁ ≤ σ q then (1 : ℂ) else 0) = fun _ ↦ 1 := by
    ext q
    simp [hcond q]
  rw [hfun, Matrix.diagonal_one, Matrix.mul_one, hV]

/-- In the square well-conditioned regime ($N_K^{\mathrm{trial}} = N_K^{\mathrm{test}}$),
$\mathbf{D}_K \mathbf{D}_{K,\epsilon}^\dagger = \mathbf{I}$. -/
theorem svd_mul_truncatedBlockPinverse_eq_one {N : ℕ}
    (U V : Matrix (Fin N) (Fin N) ℂ) {ε σ₁ : ℝ} (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N → ℝ) (hU : U * Uᴴ = 1) (hV : Vᴴ * V = 1)
    (hcond : ∀ q : Fin N, ε * σ₁ ≤ σ q) :
    (U * svdSigmaMatrix N N σ * Vᴴ) * truncatedBlockPinverse N N U V ε σ₁ σ = 1 := by
  rw [truncatedBlockPinverse_def]
  calc
    U * svdSigmaMatrix N N σ * Vᴴ * (V * truncatedSigmaPinverse N N ε σ₁ σ * Uᴴ)
        = U * (svdSigmaMatrix N N σ * (Vᴴ * V)) * truncatedSigmaPinverse N N ε σ₁ σ * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (svdSigmaMatrix N N σ * truncatedSigmaPinverse N N ε σ₁ σ) * Uᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Uᴴ := by
          rw [svdSigmaMatrix_mul_truncatedSigmaPinverse_eq_one hε hσ₁ σ hcond, Matrix.mul_one]
    _ = 1 := hU

/-- **Exact equivalence of the regularised UWVF system (`\eqref{eq:LSEreg}`) and the unregularised
UWVF system in the square well-conditioned regime**: when $N_K^{\mathrm{trial}} =
N_K^{\mathrm{test}}$ and every singular value satisfies $\sigma_q \ge \epsilon \sigma_1$, a vector
$\mathbf{u}$ solves $(\mathbf{I} - \mathbf{D}_\epsilon^\dagger \mathbf{C}) \mathbf{u} =
\mathbf{D}_\epsilon^\dagger \mathbf{b}$ if and only if
$(\mathbf{D} - \mathbf{C}) \mathbf{u} = \mathbf{b}$. -/
theorem isRegularizedUWVFSolution_iff_exact {N : ℕ}
    (U V C : Matrix (Fin N) (Fin N) ℂ) {ε σ₁ : ℝ} (hε : 0 < ε) (hσ₁ : 0 < σ₁)
    (σ : Fin N → ℝ) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hV₁ : V * Vᴴ = 1) (hV₂ : Vᴴ * V = 1)
    (hcond : ∀ q : Fin N, ε * σ₁ ≤ σ q) (b u : Fin N → ℂ) :
    IsRegularizedUWVFSolution (truncatedBlockPinverse N N U V ε σ₁ σ) C b u ↔
      (U * svdSigmaMatrix N N σ * Vᴴ - C).mulVec u = b := by
  set D_K := U * svdSigmaMatrix N N σ * Vᴴ
  set D_pinv := truncatedBlockPinverse N N U V ε σ₁ σ
  have hleft : D_pinv * D_K = 1 :=
    truncatedBlockPinverse_mul_svd_eq_one U V (le_refl N) hε hσ₁ σ hU₁ hV₁ hcond
  have hright : D_K * D_pinv = 1 :=
    svd_mul_truncatedBlockPinverse_eq_one U V hε hσ₁ σ hU₂ hV₂ hcond
  rw [isRegularizedUWVFSolution_iff, regularizedUWVFLhs_def, regularizedUWVFRhs_def]
  constructor
  · intro h
    have hmul := congrArg D_K.mulVec h
    have hlhs : D_K * ((1 : Matrix (Fin N) (Fin N) ℂ) - D_pinv * C) = D_K - C := by
      rw [mul_sub, mul_one, ← Matrix.mul_assoc, hright, one_mul]
    simpa only [Matrix.mulVec_mulVec, hlhs, hright, Matrix.one_mulVec] using hmul
  · intro h
    have hmul := congrArg D_pinv.mulVec h
    have hlhs : D_pinv * (D_K - C) = (1 : Matrix (Fin N) (Fin N) ℂ) - D_pinv * C := by
      rw [mul_sub, hleft]
    simpa only [Matrix.mulVec_mulVec, hlhs] using hmul

/-! ## §5.5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the oversampled truncated SVD regularization ($N_{\mathrm{trial}} = 2$,
$N_{\mathrm{test}} = 3$, $\epsilon = 10^{-2}$, $\sigma_1 = 2$, $\sigma_2 = 10^{-3} < \epsilon
\sigma_1$): the truncated pseudo-inverse retains the well-conditioned singular value and zeroes the
small one while satisfying the Moore–Penrose reflexive identity. -/
theorem nonvacuity_oversampled_truncated_svd :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
      (ε σ₁ : ℝ) (σ : Fin 2 → ℝ),
      0 < ε ∧ 0 < σ₁ ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        truncatedBlockPinverse 2 3 U V ε σ₁ σ * (U * svdSigmaMatrix 2 3 σ * Vᴴ) *
          truncatedBlockPinverse 2 3 U V ε σ₁ σ =
          truncatedBlockPinverse 2 3 U V ε σ₁ σ ∧
        truncatedSingularInv ε σ₁ (σ 0) = (2 : ℝ)⁻¹ ∧
        truncatedSingularInv ε σ₁ (σ 1) = 0 := by
  refine ⟨1, 1, 1 / 100, 2, ![2, 1 / 1000], by norm_num, by norm_num, by simp, by simp, ?_, ?_,
    ?_⟩
  · exact truncatedBlockPinverse_mul_svd_mul_pinverse 1 1 (by decide) (by norm_num) (by norm_num)
      ![2, 1 / 1000] (by simp) (by simp)
  · exact truncatedSingularInv_of_ge (by norm_num)
  · exact truncatedSingularInv_of_lt (by norm_num)

/-- Non-vacuity witness for the mesh-level UWVF consistency and coercivity hypotheses on a
two-element mesh with one interior interface point and two exterior boundary points. -/
theorem nonvacuity_uwvf_two_element_mesh :
    ∃ (κ : ℝ) (σ : Fin 3 → ℝ) (g : Fin 3 → ℂ)
      (μ_bdry : Fin 2 → Measure (Fin 3)) (μ_int : Fin 2 → Fin 2 → Measure (Fin 3))
      (μ_ext : Fin 2 → Measure (Fin 3)) (dn_u u : Fin 2 → Fin 3 → ℂ),
      (∀ x, 0 < σ x) ∧
      (∀ K, μ_bdry K = (∑ K₂ : Fin 2, μ_int K K₂) + μ_ext K) ∧
      (∀ K₁ K₂, μ_int K₁ K₂ = μ_int K₂ K₁) ∧
      uwvfForm κ σ μ_bdry μ_int dn_u u dn_u u = uwvfRhs κ σ μ_ext g dn_u u ∧
      0 < (uwvfForm κ σ μ_bdry μ_int dn_u u dn_u u).re := by
  let μ_int : Fin 2 → Fin 2 → Measure (Fin 3) := fun K₁ K₂ ↦
    if K₁ ≠ K₂ then Measure.dirac (1 : Fin 3) else 0
  let μ_ext : Fin 2 → Measure (Fin 3) := fun K ↦
    if K = 0 then Measure.dirac (0 : Fin 3) else Measure.dirac (2 : Fin 3)
  let μ_bdry : Fin 2 → Measure (Fin 3) := fun K ↦ (∑ K₂ : Fin 2, μ_int K K₂) + μ_ext K
  let σ : Fin 3 → ℝ := fun _ ↦ 1
  let u : Fin 2 → Fin 3 → ℂ := fun _ _ ↦ 1
  let dn_u : Fin 2 → Fin 3 → ℂ := fun _ _ ↦ 0
  let g : Fin 3 → ℂ := fun _ ↦ -Complex.I
  have hfin_int : ∀ K₁ K₂, IsFiniteMeasure (μ_int K₁ K₂) := fun K₁ K₂ ↦ by
    dsimp only [μ_int]
    split_ifs <;> infer_instance
  have hfin_ext : ∀ K, IsFiniteMeasure (μ_ext K) := fun K ↦ by
    dsimp only [μ_ext]
    split_ifs <;> infer_instance
  have hfin_bdry : ∀ K, IsFiniteMeasure (μ_bdry K) := fun K ↦ by
    dsimp only [μ_bdry]
    rw [Fin.sum_univ_two]
    infer_instance
  refine ⟨1, σ, g, μ_bdry, μ_int, μ_ext, dn_u, u, fun _ ↦ zero_lt_one, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro K₁ K₂
    simp only [μ_int, ne_comm]
  · refine uwvf_consistent 1 σ g μ_bdry μ_int μ_ext dn_u u dn_u u
      (fun _ ↦ rfl) (fun K₁ K₂ ↦ by simp only [μ_int, ne_comm])
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ one_ne_zero)
      (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
      (fun K ↦ by simp [u, dn_u])
      (fun K₁ K₂ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [u, dn_u])
      (fun K ↦ Filter.Eventually.of_forall fun _ ↦ by
        rw [robinTracePlusVal_def]
        simp [σ, u, dn_u, g])
  · have hcoerc := uwvfForm_coercive 1 σ μ_bdry μ_int μ_ext dn_u u
      (fun _ ↦ rfl) (fun K₁ K₂ ↦ by simp only [μ_int, ne_comm])
      (fun _ ↦ zero_le_one) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
      (fun _ _ ↦ Integrable.of_finite)
      (by
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [robinTracePlusVal_def, robinTraceMinusVal_def]
        simp [dn_u])
    have hext_pos :
        0 < ∑ K : Fin 2, ∫ x, (σ x)⁻¹ * ‖robinTraceMinusVal 1 (σ x) (dn_u K x) (u K x)‖ ^ 2
          ∂(μ_ext K) := by
      rw [Fin.sum_univ_two]
      simp [μ_ext, σ, dn_u, u, robinTraceMinusVal_def]
    linarith [hcoerc.1]

end Papers.arxiv_2604_18175
