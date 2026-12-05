module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Radial Inversion Building Blocks and Annular Energy Estimates

This module formalizes the radial annular inversion building blocks $\Phi_B^{\mathbf{z}, t}$ and
$\Psi_B^{\mathbf{z}, t}$ used in Section 2 of Stanislav Hencl and Yi Ru-Ya Zhang, *Bounded
Continuous weak quasiregular mappings that fail to be quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`, lines 367–553):

1. **Radial inversion map and single-ball piecewise step**
   (`Papers.«arxiv-2605.01535».radialInversion`, `Papers.«arxiv-2605.01535».annularStepMap`):
   $$\Phi_{y, r}^{\mathbf{z}, t, \alpha}(\mathbf{x})
     := \mathbf{z} + t \left(\frac{r}{\|\mathbf{x} - \mathbf{y}\|}\right)^\alpha
        (\mathbf{x} - \mathbf{y}),$$
   which specializes to $\Phi_B^{\mathbf{z}, t}$ when $\alpha = 1 + 1/K$ and to
   $\Psi_B^{\mathbf{z}, t}$ when $\alpha = 1 + K$, together with the continuous, globally
   Lipschitz single-ball truncation `annularStepMap` matching $\mathbf{x} \mapsto \mathbf{z} +
   t(\mathbf{x} - \mathbf{y})$ outside $B(\mathbf{y}, r)$ and $\mathbf{x} \mapsto \mathbf{z} +
   t a^{-\alpha}(\mathbf{x} - \mathbf{y})$ inside $B(\mathbf{y}, a r)$.
2. **Exact Fréchet derivative, singular values, and negative Jacobian determinant**
   (`Papers.«arxiv-2605.01535».radialInversionDeriv`,
   `Papers.«arxiv-2605.01535».hasFDerivAt_radialInversion`,
   `Papers.«arxiv-2605.01535».radialInversionDeriv_sphere_bound`,
   `Papers.«arxiv-2605.01535».det_radialInversionDeriv`):
   for $\alpha > 1$ and $t > 0$, the directional stretching on $\mathbb{S}^{n-1}$ lies between
   $\min\{1, \alpha - 1\} t (r/\|\mathbf{x} - \mathbf{y}\|)^\alpha$ and
   $\max\{1, \alpha - 1\} t (r/\|\mathbf{x} - \mathbf{y}\|)^\alpha$ (giving dilatation $K$ for
   both $\alpha = 1 + 1/K$ and $\alpha = 1 + K$), while
   $$\det D\Phi(\mathbf{x})
     = -(\alpha - 1)\left(t \left(\frac{r}{\|\mathbf{x} - \mathbf{y}\|}\right)^\alpha\right)^n
     < 0.$$
3. **Annular $L^p$-energy bound**
   (`Papers.«arxiv-2605.01535».setIntegral_opNorm_radialInversion_le`) in the subcritical regime
   $p \alpha < n$, and **antisymmetric $L^1$ lower bound**
   (`Papers.«arxiv-2605.01535».setIntegral_norm_annularStepMap_ge`) for Theorem 1.3.

## Main declarations

* `Papers.«arxiv-2605.01535».radialInversion`,
  `Papers.«arxiv-2605.01535».radialInversion_def`,
  `Papers.«arxiv-2605.01535».annularStepMap`,
  `Papers.«arxiv-2605.01535».lipschitzWith_annularStepMap`.
* `Papers.«arxiv-2605.01535».radialInversionDeriv`,
  `Papers.«arxiv-2605.01535».hasFDerivAt_radialInversion`,
  `Papers.«arxiv-2605.01535».opNorm_radialInversionDeriv_le`,
  `Papers.«arxiv-2605.01535».radialInversionDeriv_sphere_bound`,
  `Papers.«arxiv-2605.01535».det_radialInversionDeriv`.
* `Papers.«arxiv-2605.01535».setIntegral_opNorm_radialInversion_le`,
  `Papers.«arxiv-2605.01535».setIntegral_norm_annularStepMap_ge`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 367–413, 421–423 (`\eqref{image}`): `radialInversion`, `annularStepMap`,
    `lipschitzWith_annularStepMap`, `norm_annularStepMap_sub_le`.
  * Lines 446–456 (`\eqref{energy in one}`): `hasFDerivAt_radialInversion`,
    `opNorm_radialInversionDeriv_le`, `setIntegral_opNorm_radialInversion_le`.
  * Lines 476–478, 539–552: $\Psi_B^{\mathbf{z}, t}$ ($\alpha = 1 + K$) and
    `setIntegral_norm_annularStepMap_ge`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section RadialInversionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Radial annular inversion mapping** $\Phi_{y, r}^{z, t, \alpha}$:
`x ↦ z + (t * (r / ‖x - y‖) ^ α) • (x - y)`.
With `α = 1 + 1 / K` this is `Φ_B^{z, t}` from Theorem 1.2; with `α = 1 + K` this is
`Ψ_B^{z, t}` from Theorem 1.3. -/
def radialInversion (y : E) (r : ℝ) (z : E) (t α : ℝ) (x : E) : E :=
  z + (t * (r / ‖x - y‖) ^ α) • (x - y)

/-- Unfolding identity for `radialInversion`. -/
theorem radialInversion_def (y : E) (r : ℝ) (z : E) (t α : ℝ) (x : E) :
    radialInversion y r z t α x = z + (t * (r / ‖x - y‖) ^ α) • (x - y) := rfl

/-- Boundary value of `radialInversion` on the outer sphere `‖x - y‖ = r` (`0 < r`). -/
theorem radialInversion_of_norm_sub_eq {y : E} {r : ℝ} (hr : 0 < r) (z : E) (t α : ℝ)
    {x : E} (hx : ‖x - y‖ = r) :
    radialInversion y r z t α x = z + t • (x - y) := by
  simp [radialInversion, hx, div_self hr.ne']

/-- Boundary value of `radialInversion` on the inner sphere `‖x - y‖ = a * r`
(`0 < r`, `0 < a`). -/
theorem radialInversion_of_norm_sub_eq_mul {y : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (z : E) (t α : ℝ) {x : E} (hx : ‖x - y‖ = a * r) :
    radialInversion y r z t α x = z + (t * a ^ (-α)) • (x - y) := by
  have har : a * r ≠ 0 := mul_ne_zero ha.ne' hr.ne'
  have hdiv : r / (a * r) = a⁻¹ := by
    rw [div_eq_iff har]
    calc r = (a⁻¹ * a) * r := by rw [inv_mul_cancel₀ ha.ne', one_mul]
      _ = a⁻¹ * (a * r) := mul_assoc _ _ _
  rw [radialInversion, hx, hdiv, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]

/-- Sharp norm bound on `radialInversion y r z t α x - z` inside `a * r ≤ ‖x - y‖`
(`0 < r`, `0 < a`, `0 ≤ t`, `1 ≤ α`). -/
theorem norm_radialInversion_sub_le {y : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (z : E) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) {x : E} (hx : a * r ≤ ‖x - y‖) :
    ‖radialInversion y r z t α x - z‖ ≤ t * r * a ^ (1 - α) := by
  have hpos : 0 < ‖x - y‖ := (mul_pos ha hr).trans_le hx
  rw [radialInversion, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht (Real.rpow_nonneg (div_nonneg hr.le hpos.le) _))]
  have hsplit : (r / ‖x - y‖) ^ α * ‖x - y‖ = r * (r / ‖x - y‖) ^ (α - 1) := by
    have hα_eq : α = 1 + (α - 1) := by ring
    conv_lhs => rw [hα_eq, Real.rpow_add (div_pos hr hpos), Real.rpow_one]
    calc (r / ‖x - y‖) * (r / ‖x - y‖) ^ (α - 1) * ‖x - y‖
        = ((r / ‖x - y‖) * ‖x - y‖) * (r / ‖x - y‖) ^ (α - 1) := by ring
      _ = r * (r / ‖x - y‖) ^ (α - 1) := by rw [div_mul_cancel₀ _ hpos.ne']
  have h1 : r / ‖x - y‖ ≤ a⁻¹ := by
    rw [div_le_iff₀ hpos]
    calc r = a⁻¹ * (a * r) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ a⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 ha.le)
  have hsub_le : (r / ‖x - y‖) ^ (α - 1) ≤ a ^ (1 - α) := by
    have hexp : 1 - α = -(α - 1) := by ring
    rw [hexp, Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
    exact Real.rpow_le_rpow (div_nonneg hr.le hpos.le) h1 (sub_nonneg.2 hα)
  rw [mul_assoc, hsplit]
  calc t * (r * (r / ‖x - y‖) ^ (α - 1))
      ≤ t * (r * a ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le hr.le) ht
    _ = t * r * a ^ (1 - α) := by ring

/-- Weakened norm bound `‖radialInversion y r z t α x - z‖ ≤ t * r * a ^ (-α)` when `a ≤ 1`. -/
theorem norm_radialInversion_sub_le_neg_rpow {y : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (ha1 : a ≤ 1) (z : E) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) {x : E} (hx : a * r ≤ ‖x - y‖) :
    ‖radialInversion y r z t α x - z‖ ≤ t * r * a ^ (-α) := by
  refine (norm_radialInversion_sub_le hr ha z ht hα hx).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht hr.le)
  exact Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)

/-- Single-ball piecewise radial inversion step: equals `radialInversion y r z t α` on the
annulus `a * r ≤ ‖x - y‖ < r`, the dilated affine map `x ↦ z + (t * a ^ (-α)) • (x - y)` on
the inner ball `‖x - y‖ < a * r`, and `x ↦ z + t • (x - y)` outside `ball y r`. -/
def annularStepMap (y : E) (r : ℝ) (z : E) (t α a : ℝ) (x : E) : E :=
  if ‖x - y‖ < r then
    if a * r ≤ ‖x - y‖ then
      radialInversion y r z t α x
    else
      z + (t * a ^ (-α)) • (x - y)
  else
    z + t • (x - y)

theorem annularStepMap_of_norm_sub_ge {y : E} {r : ℝ} (z : E) (t α a : ℝ)
    {x : E} (hx : r ≤ ‖x - y‖) :
    annularStepMap y r z t α a x = z + t • (x - y) := by
  simp [annularStepMap, not_lt.2 hx]

theorem annularStepMap_of_annulus {y : E} {r a : ℝ} (z : E) (t α : ℝ)
    {x : E} (hx_lo : a * r ≤ ‖x - y‖) (hx_hi : ‖x - y‖ < r) :
    annularStepMap y r z t α a x = radialInversion y r z t α x := by
  simp [annularStepMap, hx_hi, hx_lo]

theorem annularStepMap_of_norm_sub_lt {y : E} {r a : ℝ} (ha1 : a ≤ 1) (hr : 0 < r)
    (z : E) (t α : ℝ) {x : E} (hx : ‖x - y‖ < a * r) :
    annularStepMap y r z t α a x = z + (t * a ^ (-α)) • (x - y) := by
  have hlt : ‖x - y‖ < r := hx.trans_le (mul_le_of_le_one_left hr.le ha1)
  simp [annularStepMap, hlt, not_le.2 hx]

theorem annularStepMap_of_norm_sub_le {y : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (z : E) (t α : ℝ) {x : E} (hx : ‖x - y‖ ≤ a * r) :
    annularStepMap y r z t α a x = z + (t * a ^ (-α)) • (x - y) := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact annularStepMap_of_norm_sub_lt ha1 hr z t α hlt
  · have hle : ‖x - y‖ ≤ r := hx.trans (mul_le_of_le_one_left hr.le ha1)
    rcases lt_or_eq_of_le hle with hr_lt | hr_eq
    · rw [annularStepMap_of_annulus z t α (le_of_eq heq.symm) hr_lt]
      exact radialInversion_of_norm_sub_eq_mul hr ha z t α heq
    · rw [annularStepMap_of_norm_sub_ge z t α a (le_of_eq hr_eq.symm)]
      have ha_eq : a = 1 := mul_right_cancel₀ hr.ne' (by linarith)
      simp [ha_eq]

theorem annularStepMap_of_annulus_closed {y : E} {r a : ℝ} (hr : 0 < r)
    (z : E) (t α : ℝ) {x : E} (hx_lo : a * r ≤ ‖x - y‖) (hx_hi : ‖x - y‖ ≤ r) :
    annularStepMap y r z t α a x = radialInversion y r z t α x := by
  rcases lt_or_eq_of_le hx_hi with hlt | heq
  · exact annularStepMap_of_annulus z t α hx_lo hlt
  · rw [annularStepMap_of_norm_sub_ge z t α a (le_of_eq heq.symm),
      radialInversion_of_norm_sub_eq hr z t α heq]

/-- Image containment for `annularStepMap` on `closedBall y r` (`0 < r`, `0 < a ≤ 1`, `0 ≤ t`,
`1 ≤ α`): `‖annularStepMap y r z t α a x - z‖ ≤ t * r * a ^ (-α)`. -/
theorem norm_annularStepMap_sub_le {y : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (z : E) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) {x : E} (hx : ‖x - y‖ ≤ r) :
    ‖annularStepMap y r z t α a x - z‖ ≤ t * r * a ^ (-α) := by
  by_cases h_in : ‖x - y‖ ≤ a * r
  · rw [annularStepMap_of_norm_sub_le hr ha ha1 z t α h_in, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht (Real.rpow_nonneg ha.le _))]
    calc t * a ^ (-α) * ‖x - y‖
        ≤ t * a ^ (-α) * (a * r) :=
          mul_le_mul_of_nonneg_left h_in (mul_nonneg ht (Real.rpow_nonneg ha.le _))
      _ = t * r * (a ^ (-α) * a) := by ring
      _ ≤ t * r * a ^ (-α) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht hr.le)
          calc a ^ (-α) * a ≤ a ^ (-α) * 1 :=
                mul_le_mul_of_nonneg_left ha1 (Real.rpow_nonneg ha.le _)
            _ = a ^ (-α) := mul_one _
  · rw [not_le] at h_in
    rw [annularStepMap_of_annulus_closed hr z t α h_in.le hx]
    exact norm_radialInversion_sub_le_neg_rpow hr ha ha1 z ht hα h_in.le

private lemma abs_rpow_sub_rpow_le {r a α s₁ s₂ : ℝ} (hr : 0 < r) (ha : 0 < a) (hα : 1 ≤ α)
    (hs₁ : a * r ≤ s₁) (hs₂ : a * r ≤ s₂) :
    |(r / s₁) ^ α - (r / s₂) ^ α| ≤ α * a ^ (-α - 1) * r⁻¹ * |s₁ - s₂| := by
  have har : 0 < a * r := mul_pos ha hr
  have hderiv : ∀ s ∈ Ici (a * r),
      HasDerivWithinAt (fun u : ℝ ↦ (r / u) ^ α)
        (-α * r ^ α * s ^ (-α - 1)) (Ici (a * r)) s := by
    intro s hs
    have hs_pos : 0 < s := har.trans_le hs
    have heq : (fun u : ℝ ↦ (r / u) ^ α) =ᶠ[𝓝[Ici (a * r)] s]
        (fun u : ℝ ↦ r ^ α * u ^ (-α)) := by
      filter_upwards [eventually_mem_nhdsWithin] with u hu
      have hu_pos : 0 < u := har.trans_le hu
      rw [Real.div_rpow hr.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_ heq ?_
    · have hd0 : HasDerivAt (fun u : ℝ ↦ u ^ (-α)) (-α * s ^ (-α - 1)) s := by
        simpa only [id_eq, one_mul] using
          (hasDerivAt_id s).rpow_const (p := -α) (Or.inl hs_pos.ne')
      have hd : HasDerivAt (fun u : ℝ ↦ r ^ α * u ^ (-α))
          (r ^ α * (-α * s ^ (-α - 1))) s := hd0.const_mul (r ^ α)
      refine (hd.hasDerivWithinAt).congr_deriv ?_
      ring
    · rw [Real.div_rpow hr.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
  have hbound : ∀ s ∈ Ici (a * r),
      ‖-α * r ^ α * s ^ (-α - 1)‖ ≤ α * a ^ (-α - 1) * r⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := har.trans_le hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (zero_le_one.trans hα),
      abs_of_nonneg (Real.rpow_nonneg hr.le _),
      abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
    have hspow : s ^ (-α - 1) ≤ (a * r) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos har hs (by linarith)
    calc α * r ^ α * s ^ (-α - 1)
        ≤ α * r ^ α * (a * r) ^ (-α - 1) :=
          mul_le_mul_of_nonneg_left hspow
            (mul_nonneg (zero_le_one.trans hα) (Real.rpow_nonneg hr.le _))
      _ = α * a ^ (-α - 1) * (r ^ α * r ^ (-α - 1)) := by
          rw [Real.mul_rpow ha.le hr.le]; ring
      _ = α * a ^ (-α - 1) * r⁻¹ := by
          rw [← Real.rpow_add hr, show α + (-α - 1) = -1 by ring, Real.rpow_neg_one]
  simpa [Real.norm_eq_abs] using
    (convex_Ici (a * r)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hs₂ hs₁

private lemma norm_radialInversion_sub_radialInversion_le {y : E} {r a : ℝ} (z : E) {t α : ℝ}
    (hr : 0 < r) (ha : 0 < a) (ht : 0 ≤ t) (hα : 1 ≤ α)
    {x₁ x₂ : E} (hx₁_lo : a * r ≤ ‖x₁ - y‖) (hx₂_lo : a * r ≤ ‖x₂ - y‖) (hx₂_hi : ‖x₂ - y‖ ≤ r) :
    ‖radialInversion y r z t α x₁ - radialInversion y r z t α x₂‖ ≤
      t * a ^ (-α) * (1 + α * a⁻¹) * ‖x₁ - x₂‖ := by
  have hx₁_pos : 0 < ‖x₁ - y‖ := (mul_pos ha hr).trans_le hx₁_lo
  rw [radialInversion, radialInversion, add_sub_add_left_eq_sub]
  set c₁ := t * (r / ‖x₁ - y‖) ^ α
  set c₂ := t * (r / ‖x₂ - y‖) ^ α
  have hdecomp : c₁ • (x₁ - y) - c₂ • (x₂ - y) =
      c₁ • (x₁ - x₂) + (c₁ - c₂) • (x₂ - y) := by
    module
  rw [hdecomp]
  have hc₁_nonneg : 0 ≤ c₁ := mul_nonneg ht (Real.rpow_nonneg (div_nonneg hr.le hx₁_pos.le) _)
  have hc₁_le : c₁ ≤ t * a ^ (-α) := by
    have hdiv : r / ‖x₁ - y‖ ≤ a⁻¹ := by
      rw [div_le_iff₀ hx₁_pos]
      calc r = a⁻¹ * (a * r) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
        _ ≤ a⁻¹ * ‖x₁ - y‖ := mul_le_mul_of_nonneg_left hx₁_lo (inv_nonneg.2 ha.le)
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
    exact Real.rpow_le_rpow (div_nonneg hr.le hx₁_pos.le) hdiv (zero_le_one.trans hα)
  have hc_diff : |c₁ - c₂| * ‖x₂ - y‖ ≤ t * a ^ (-α) * (α * a⁻¹) * ‖x₁ - x₂‖ := by
    have habs : |c₁ - c₂| = t * |(r / ‖x₁ - y‖) ^ α - (r / ‖x₂ - y‖) ^ α| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    have hdiff_norm : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
    have hpow_split : a ^ (-α - 1) = a ^ (-α) * a⁻¹ := by
      rw [show -α - 1 = -α + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one]
    calc |c₁ - c₂| * ‖x₂ - y‖
        ≤ (t * (α * a ^ (-α - 1) * r⁻¹ * |‖x₁ - y‖ - ‖x₂ - y‖|)) * r := by
          rw [habs]
          refine mul_le_mul ?_ hx₂_hi (norm_nonneg _) (mul_nonneg ht (by positivity))
          exact mul_le_mul_of_nonneg_left
            (abs_rpow_sub_rpow_le hr ha hα hx₁_lo hx₂_lo) ht
      _ ≤ (t * (α * a ^ (-α - 1) * r⁻¹ * ‖x₁ - x₂‖)) * r := by
          refine mul_le_mul_of_nonneg_right ?_ hr.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiff_norm (by positivity)) ht
      _ = t * a ^ (-α - 1) * α * (r⁻¹ * r) * ‖x₁ - x₂‖ := by ring
      _ = t * a ^ (-α) * (α * a⁻¹) * ‖x₁ - x₂‖ := by
          rw [inv_mul_cancel₀ hr.ne', mul_one, hpow_split]; ring
  calc ‖c₁ • (x₁ - x₂) + (c₁ - c₂) • (x₂ - y)‖
      ≤ ‖c₁ • (x₁ - x₂)‖ + ‖(c₁ - c₂) • (x₂ - y)‖ := norm_add_le _ _
    _ = c₁ * ‖x₁ - x₂‖ + |c₁ - c₂| * ‖x₂ - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁_nonneg, Real.norm_eq_abs]
    _ ≤ t * a ^ (-α) * ‖x₁ - x₂‖ + t * a ^ (-α) * (α * a⁻¹) * ‖x₁ - x₂‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hc₁_le (norm_nonneg _)) hc_diff
    _ = t * a ^ (-α) * (1 + α * a⁻¹) * ‖x₁ - x₂‖ := by ring

private lemma exists_segment_norm_eq {y : E} {x₁ x₂ : E} {c : ℝ}
    (h1 : ‖x₁ - y‖ ≤ c) (h2 : c ≤ ‖x₂ - y‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖((1 - s) • x₁ + s • x₂) - y‖ = c := by
  let φ : ℝ → ℝ := fun s ↦ ‖((1 - s) • x₁ + s • x₂) - y‖
  have hcont : Continuous φ := by fun_prop
  have h0 : φ 0 ≤ c := by simpa [φ] using h1
  have h1' : c ≤ φ 1 := by simpa [φ] using h2
  exact intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0, h1'⟩

private lemma segment_norm_add {x₁ x₂ : E} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖x₁ - ((1 - s) • x₁ + s • x₂)‖ + ‖((1 - s) • x₁ + s • x₂) - x₂‖ = ‖x₁ - x₂‖ := by
  have heq1 : x₁ - ((1 - s) • x₁ + s • x₂) = s • (x₁ - x₂) := by module
  have heq2 : ((1 - s) • x₁ + s • x₂) - x₂ = (1 - s) • (x₁ - x₂) := by module
  rw [heq1, heq2, norm_smul, norm_smul, Real.norm_of_nonneg hs0,
    Real.norm_of_nonneg (sub_nonneg.2 hs1), ← add_mul]
  ring

/-- Global Lipschitz continuity of `annularStepMap y r z t α a` for `0 < r`, `0 < a ≤ 1`, `0 ≤ t`,
`1 ≤ α`. -/
theorem lipschitzWith_annularStepMap {y : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (z : E) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) :
    LipschitzWith (⟨t * a ^ (-α) * (1 + α * a⁻¹), by positivity⟩ : ℝ≥0)
      (annularStepMap y r z t α a) := by
  set L := t * a ^ (-α) * (1 + α * a⁻¹)
  have hL_nonneg : 0 ≤ L := by positivity
  have hL_in : t * a ^ (-α) ≤ L := by
    have h2 : 1 ≤ 1 + α * a⁻¹ := by linarith [show 0 ≤ α * a⁻¹ by positivity]
    calc t * a ^ (-α) = t * a ^ (-α) * 1 := (mul_one _).symm
      _ ≤ L := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht (Real.rpow_nonneg ha.le _))
  have hL_out : t ≤ L := by
    have h1 : 1 ≤ a ^ (-α) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (by linarith)
    calc t = t * 1 := (mul_one _).symm
      _ ≤ t * a ^ (-α) := mul_le_mul_of_nonneg_left h1 ht
      _ ≤ L := hL_in
  have h_in : ∀ {u v : E}, ‖u - y‖ ≤ a * r → ‖v - y‖ ≤ a * r →
      ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖ := by
    intro u v hu hv
    rw [annularStepMap_of_norm_sub_le hr ha ha1 z t α hu,
      annularStepMap_of_norm_sub_le hr ha ha1 z t α hv,
      add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht (Real.rpow_nonneg ha.le _)), sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right hL_in (norm_nonneg (u - v))
  have h_ann : ∀ {u v : E}, a * r ≤ ‖u - y‖ → ‖u - y‖ ≤ r →
      a * r ≤ ‖v - y‖ → ‖v - y‖ ≤ r →
      ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖ := by
    intro u v hu1 hu2 hv1 hv2
    rw [annularStepMap_of_annulus_closed hr z t α hu1 hu2,
      annularStepMap_of_annulus_closed hr z t α hv1 hv2]
    exact norm_radialInversion_sub_radialInversion_le z hr ha ht hα hu1 hv1 hv2
  have h_out : ∀ {u v : E}, r ≤ ‖u - y‖ → r ≤ ‖v - y‖ →
      ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖ := by
    intro u v hu hv
    rw [annularStepMap_of_norm_sub_ge z t α a hu,
      annularStepMap_of_norm_sub_ge z t α a hv,
      add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht,
      sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right hL_out (norm_nonneg (u - v))
  have h_in_ann : ∀ {u v : E}, ‖u - y‖ ≤ a * r → a * r ≤ ‖v - y‖ → ‖v - y‖ ≤ r →
      ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖ := by
    intro u v hu hv1 hv2
    obtain ⟨s, ⟨hs0, hs1⟩, hsm⟩ := exists_segment_norm_eq hu hv1
    set m := (1 - s) • u + s • v
    calc ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖
        ≤ ‖annularStepMap y r z t α a u - annularStepMap y r z t α a m‖ +
            ‖annularStepMap y r z t α a m - annularStepMap y r z t α a v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖u - m‖ + L * ‖m - v‖ :=
          add_le_add (h_in hu (le_of_eq hsm)) (h_ann (le_of_eq hsm.symm)
            ((le_of_eq hsm).trans (mul_le_of_le_one_left hr.le ha1)) hv1 hv2)
      _ = L * (‖u - m‖ + ‖m - v‖) := (mul_add _ _ _).symm
      _ = L * ‖u - v‖ := by rw [segment_norm_add hs0 hs1]
  have h_ann_out : ∀ {u v : E}, a * r ≤ ‖u - y‖ → ‖u - y‖ ≤ r → r ≤ ‖v - y‖ →
      ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖ := by
    intro u v hu1 hu2 hv
    obtain ⟨s, ⟨hs0, hs1⟩, hsm⟩ := exists_segment_norm_eq hu2 hv
    set m := (1 - s) • u + s • v
    calc ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖
        ≤ ‖annularStepMap y r z t α a u - annularStepMap y r z t α a m‖ +
            ‖annularStepMap y r z t α a m - annularStepMap y r z t α a v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖u - m‖ + L * ‖m - v‖ :=
          add_le_add (h_ann hu1 hu2
            ((mul_le_of_le_one_left hr.le ha1).trans (le_of_eq hsm.symm)) (le_of_eq hsm))
            (h_out (le_of_eq hsm.symm) hv)
      _ = L * (‖u - m‖ + ‖m - v‖) := (mul_add _ _ _).symm
      _ = L * ‖u - v‖ := by rw [segment_norm_add hs0 hs1]
  have h_in_out : ∀ {u v : E}, ‖u - y‖ ≤ a * r → r ≤ ‖v - y‖ →
      ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖ := by
    intro u v hu hv
    obtain ⟨s, ⟨hs0, hs1⟩, hsm⟩ := exists_segment_norm_eq
      (hu.trans (mul_le_of_le_one_left hr.le ha1)) hv
    set m := (1 - s) • u + s • v
    calc ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖
        ≤ ‖annularStepMap y r z t α a u - annularStepMap y r z t α a m‖ +
            ‖annularStepMap y r z t α a m - annularStepMap y r z t α a v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖u - m‖ + L * ‖m - v‖ :=
          add_le_add (h_in_ann hu
            ((mul_le_of_le_one_left hr.le ha1).trans (le_of_eq hsm.symm)) (le_of_eq hsm))
            (h_out (le_of_eq hsm.symm) hv)
      _ = L * (‖u - m‖ + ‖m - v‖) := (mul_add _ _ _).symm
      _ = L * ‖u - v‖ := by rw [segment_norm_add hs0 hs1]
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖annularStepMap y r z t α a u - annularStepMap y r z t α a v‖ ≤ L * ‖u - v‖
  by_cases hu1 : ‖u - y‖ ≤ a * r
  · by_cases hv1 : ‖v - y‖ ≤ a * r
    · exact h_in hu1 hv1
    · rw [not_le] at hv1
      by_cases hv2 : ‖v - y‖ ≤ r
      · exact h_in_ann hu1 hv1.le hv2
      · rw [not_le] at hv2
        exact h_in_out hu1 hv2.le
  · rw [not_le] at hu1
    by_cases hu2 : ‖u - y‖ ≤ r
    · by_cases hv1 : ‖v - y‖ ≤ a * r
      · simpa only [norm_sub_rev] using h_in_ann hv1 hu1.le hu2
      · rw [not_le] at hv1
        by_cases hv2 : ‖v - y‖ ≤ r
        · exact h_ann hu1.le hu2 hv1.le hv2
        · rw [not_le] at hv2
          exact h_ann_out hu1.le hu2 hv2.le
    · rw [not_le] at hu2
      by_cases hv1 : ‖v - y‖ ≤ a * r
      · simpa only [norm_sub_rev] using h_in_out hv1 hu2.le
      · rw [not_le] at hv1
        by_cases hv2 : ‖v - y‖ ≤ r
        · simpa only [norm_sub_rev] using h_ann_out hv1.le hv2 hu2.le
        · rw [not_le] at hv2
          exact h_out hu2.le hv2.le

end RadialInversionDefs

section RadialInversionDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact Fréchet derivative of `radialInversion y r z t α` at `x ≠ y`:
`DΦ(x) v = t * (r / ‖x - y‖) ^ α * (v - (α / ‖x - y‖ ^ 2) ⟪x - y, v⟫ (x - y))`. -/
def radialInversionDeriv (y : E) (r t α : ℝ) (x : E) : E →L[ℝ] E :=
  let u := x - y
  let c := t * (r / ‖u‖) ^ α
  c • (ContinuousLinearMap.id ℝ E -
    (α / ‖u‖ ^ 2) • (innerSL ℝ u).smulRight u)

theorem radialInversionDeriv_apply (y : E) (r t α : ℝ) (x v : E) :
    radialInversionDeriv y r t α x v =
      (t * (r / ‖x - y‖) ^ α) •
        (v - ((α / ‖x - y‖ ^ 2) * ⟪x - y, v⟫_ℝ) • (x - y)) := by
  simp only [radialInversionDeriv, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Action of `radialInversionDeriv` along the radial direction `u = x - y` (`x ≠ y`). -/
theorem radialInversionDeriv_self_sub (y : E) (r t α : ℝ) {x : E} (hx : x ≠ y) :
    radialInversionDeriv y r t α x (x - y) =
      (t * (r / ‖x - y‖) ^ α * (1 - α)) • (x - y) := by
  have hu : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [radialInversionDeriv_apply, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
  conv_lhs => enter [2, 1]; rw [← one_smul ℝ (x - y)]
  rw [← sub_smul, smul_smul]

/-- Action of `radialInversionDeriv` on any vector `w` orthogonal to `x - y`. -/
theorem radialInversionDeriv_of_inner_eq_zero (y : E) (r t α : ℝ) (x : E)
    {w : E} (hw : ⟪x - y, w⟫_ℝ = 0) :
    radialInversionDeriv y r t α x w = (t * (r / ‖x - y‖) ^ α) • w := by
  simp [radialInversionDeriv_apply, hw]

/-- `radialInversion y r z t α` is Fréchet differentiable at every `x ≠ y` (`0 < r`) with
derivative `radialInversionDeriv y r t α x`. -/
theorem hasFDerivAt_radialInversion {y : E} {r : ℝ} (hr : 0 < r) (z : E) (t α : ℝ)
    {x : E} (hx : x ≠ y) :
    HasFDerivAt (radialInversion y r z t α) (radialInversionDeriv y r t α x) x := by
  have hu_ne : x - y ≠ 0 := sub_ne_zero.2 hx
  have hu_pos : 0 < ‖x - y‖ := norm_pos_iff.2 hu_ne
  have hu_sq_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hu_pos
  have hu : HasFDerivAt (fun x' ↦ x' - y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const y
  have hnorm_sq : HasFDerivAt (fun x' ↦ ‖x' - y‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E)) x :=
    hu.norm_sq
  have hrpow0 : HasDerivAt (fun s : ℝ ↦ s ^ (-α / 2))
      ((-α / 2) * (‖x - y‖ ^ 2) ^ (-α / 2 - 1)) (‖x - y‖ ^ 2) := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id (‖x - y‖ ^ 2)).rpow_const (p := -α / 2) (Or.inl hu_sq_pos.ne')
  have hrpow1 : HasDerivAt (fun s : ℝ ↦ t * r ^ α * s ^ (-α / 2))
      (t * r ^ α * ((-α / 2) * (‖x - y‖ ^ 2) ^ (-α / 2 - 1))) (‖x - y‖ ^ 2) :=
    hrpow0.const_mul (t * r ^ α)
  have hcoeff1 : HasFDerivAt (fun x' ↦ t * r ^ α * (‖x' - y‖ ^ 2) ^ (-α / 2))
      ((t * r ^ α * ((-α / 2) * (‖x - y‖ ^ 2) ^ (-α / 2 - 1))) •
        (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E))) x :=
    HasDerivAt.comp_hasFDerivAt x (h₂ := fun s : ℝ ↦ t * r ^ α * s ^ (-α / 2)) hrpow1 hnorm_sq
  have hcoeff : HasFDerivAt (fun x' ↦ t * (r / ‖x' - y‖) ^ α)
      ((t * r ^ α * ((-α / 2) * (‖x - y‖ ^ 2) ^ (-α / 2 - 1))) •
        (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E))) x := by
    refine hcoeff1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with x' hx'
    have hx'_pos : 0 < ‖x' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx')
    rw [Real.div_rpow hr.le hx'_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx'_pos.le,
      ← Real.rpow_natCast ‖x' - y‖ 2, ← Real.rpow_mul hx'_pos.le, mul_assoc]
    congr 2
    ring_nf
  have hprod := hcoeff.smul hu
  have htot := hprod.const_add z
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, radialInversionDeriv_apply]
  have hpow_rel : (‖x - y‖ ^ 2) ^ (-α / 2 - 1) = ‖x - y‖ ^ (-α) * (‖x - y‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ‖x - y‖ 2, Nat.cast_ofNat, ← Real.rpow_mul hu_pos.le,
      show (2 : ℝ) * (-α / 2 - 1) = -α + -(2 : ℝ) by ring,
      Real.rpow_add hu_pos, Real.rpow_neg hu_pos.le, Real.rpow_neg hu_pos.le, Real.rpow_two]
  have hc_eq : t * (r / ‖x - y‖) ^ α = t * r ^ α * ‖x - y‖ ^ (-α) := by
    rw [Real.div_rpow hr.le hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, mul_assoc]
  have hscalar :
      (t * r ^ α * ((-α / 2) * (‖x - y‖ ^ 2) ^ (-α / 2 - 1))) * (2 * ⟪x - y, v⟫_ℝ) =
        -((t * (r / ‖x - y‖) ^ α) * ((α / ‖x - y‖ ^ 2) * ⟪x - y, v⟫_ℝ)) := by
    rw [hc_eq, hpow_rel, div_eq_mul_inv]
    ring
  rw [hscalar]
  module

/-- Pythagorean norm identity for `radialInversionDeriv`: decomposing `v` into its radial
projection along `u = x - y` and its orthogonal complement gives
`‖L v‖ ^ 2 = c ^ 2 * ((1 - α) ^ 2 * ‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2)`. -/
theorem norm_sq_radialInversionDeriv_apply (y : E) (r t α : ℝ) {x : E} (hx : x ≠ y) (v : E) :
    let u := x - y
    let c := t * (r / ‖u‖) ^ α
    let v_rad := (⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u
    let v_orth := v - v_rad
    ‖radialInversionDeriv y r t α x v‖ ^ 2 =
      c ^ 2 * ((1 - α) ^ 2 * ‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2) := by
  intro u c v_rad v_orth
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have horth : ⟪v_rad, v_orth⟫_ℝ = 0 := by
    dsimp [v_rad, v_orth]
    rw [real_inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hu_ne), sub_self, mul_zero]
  have hact : radialInversionDeriv y r t α x v = (c * (1 - α)) • v_rad + c • v_orth := by
    have hv_split : v = v_rad + v_orth := by simp [v_orth]
    conv_lhs => rw [hv_split, map_add]
    have hrad : radialInversionDeriv y r t α x v_rad = (c * (1 - α)) • v_rad := by
      dsimp [v_rad, c, u]
      rw [map_smul, radialInversionDeriv_self_sub y r t α hx, smul_smul, smul_smul, mul_comm]
    have horth_inner : ⟪u, v_orth⟫_ℝ = 0 := by
      dsimp [v_orth, v_rad]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hu_ne), sub_self]
    have horth_act : radialInversionDeriv y r t α x v_orth = c • v_orth :=
      radialInversionDeriv_of_inner_eq_zero y r t α x horth_inner
    rw [hrad, horth_act]
  have horth_scaled : ⟪(c * (1 - α)) • v_rad, c • v_orth⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  rw [hact, norm_add_sq_real, horth_scaled, mul_zero, add_zero]
  have h1 : ‖(c * (1 - α)) • v_rad‖ ^ 2 = c ^ 2 * ((1 - α) ^ 2 * ‖v_rad‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h2 : ‖c • v_orth‖ ^ 2 = c ^ 2 * ‖v_orth‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, h2]
  ring

/-- Operator norm bound for `radialInversionDeriv` (`0 < r`, `0 ≤ t`, `1 ≤ α`, `x ≠ y`). -/
theorem opNorm_radialInversionDeriv_le {y : E} {r : ℝ} (hr : 0 < r) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 1 ≤ α) {x : E} (hx : x ≠ y) :
    ‖radialInversionDeriv y r t α x‖ ≤
      max 1 (α - 1) * t * (r / ‖x - y‖) ^ α := by
  have hu_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set c := t * (r / ‖x - y‖) ^ α
  have hc : 0 ≤ c := mul_nonneg ht (Real.rpow_nonneg (div_nonneg hr.le hu_pos.le) _)
  set M := max 1 (α - 1)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  rw [mul_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM hc) fun v ↦ ?_
  set u := x - y
  set v_rad := (⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u
  set v_orth := v - v_rad
  have horth : ⟪v_rad, v_orth⟫_ℝ = 0 := by
    dsimp [v_rad, v_orth]
    rw [real_inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hu_pos.ne'), sub_self, mul_zero]
  have hv_sq : ‖v‖ ^ 2 = ‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2 := by
    have hv_split : v = v_rad + v_orth := by simp [v_orth]
    conv_lhs => rw [hv_split, norm_add_sq_real, horth, mul_zero, add_zero]
  have hsq := norm_sq_radialInversionDeriv_apply y r t α hx v
  have h1a : (1 - α) ^ 2 ≤ M ^ 2 := by
    have habs : |1 - α| ≤ M := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      exact le_max_right _ _
    have hsq_abs : |1 - α| ^ 2 = (1 - α) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (1 - α)]
  have h1 : 1 ≤ M ^ 2 := by nlinarith [le_max_left (1 : ℝ) (α - 1)]
  have hsq_le : ‖radialInversionDeriv y r t α x v‖ ^ 2 ≤ (M * c * ‖v‖) ^ 2 := by
    rw [hsq]
    calc c ^ 2 * ((1 - α) ^ 2 * ‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2)
        ≤ c ^ 2 * (M ^ 2 * ‖v_rad‖ ^ 2 + M ^ 2 * ‖v_orth‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_right h1a (sq_nonneg _)
          · simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (M * c) ^ 2 * (‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2) := by ring
      _ = (M * c * ‖v‖) ^ 2 := by rw [← hv_sq]; ring
  nlinarith [norm_nonneg (radialInversionDeriv y r t α x v),
    mul_nonneg (mul_nonneg hM hc) (norm_nonneg v)]

/-- Lower bound on directional stretching `min 1 (α - 1) * c * ‖v‖ ≤ ‖radialInversionDeriv v‖`
(`0 < r`, `0 ≤ t`, `1 < α`, `x ≠ y`). -/
theorem le_norm_radialInversionDeriv_apply {y : E} {r : ℝ} (hr : 0 < r) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 1 < α) {x : E} (hx : x ≠ y) (v : E) :
    min 1 (α - 1) * t * (r / ‖x - y‖) ^ α * ‖v‖ ≤
      ‖radialInversionDeriv y r t α x v‖ := by
  have hu_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set c := t * (r / ‖x - y‖) ^ α
  have hc : 0 ≤ c := mul_nonneg ht (Real.rpow_nonneg (div_nonneg hr.le hu_pos.le) _)
  set m := min 1 (α - 1)
  have hm : 0 ≤ m := le_min zero_le_one (by linarith)
  set u := x - y
  set v_rad := (⟪u, v⟫_ℝ / ‖u‖ ^ 2) • u
  set v_orth := v - v_rad
  have horth : ⟪v_rad, v_orth⟫_ℝ = 0 := by
    dsimp [v_rad, v_orth]
    rw [real_inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hu_pos.ne'), sub_self, mul_zero]
  have hv_sq : ‖v‖ ^ 2 = ‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2 := by
    have hv_split : v = v_rad + v_orth := by simp [v_orth]
    conv_lhs => rw [hv_split, norm_add_sq_real, horth, mul_zero, add_zero]
  have hsq := norm_sq_radialInversionDeriv_apply y r t α hx v
  have h1a : m ^ 2 ≤ (1 - α) ^ 2 := by
    have hm_le : m ≤ α - 1 := min_le_right _ _
    have hsq_eq : (1 - α) ^ 2 = (α - 1) ^ 2 := by ring
    rw [hsq_eq]
    nlinarith
  have h1 : m ^ 2 ≤ 1 := by
    have hm_le : m ≤ 1 := min_le_left _ _
    nlinarith
  have hsq_ge : (m * c * ‖v‖) ^ 2 ≤ ‖radialInversionDeriv y r t α x v‖ ^ 2 := by
    rw [hsq]
    calc (m * c * ‖v‖) ^ 2
        = (m * c) ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow]
      _ = (m * c) ^ 2 * (‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2) := by rw [hv_sq]
      _ = c ^ 2 * (m ^ 2 * ‖v_rad‖ ^ 2 + m ^ 2 * ‖v_orth‖ ^ 2) := by ring
      _ ≤ c ^ 2 * ((1 - α) ^ 2 * ‖v_rad‖ ^ 2 + ‖v_orth‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_right h1a (sq_nonneg _)
          · simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  rw [mul_assoc (min 1 (α - 1)) t]
  nlinarith [norm_nonneg (radialInversionDeriv y r t α x v),
    mul_nonneg (mul_nonneg hm hc) (norm_nonneg v)]

/-- Spherical dilatation bound for `radialInversionDeriv`: for all unit vectors `ξ, η ∈ sphere 0 1`,
`‖L ξ‖ ≤ (max 1 (α - 1) / min 1 (α - 1)) * ‖L η‖` (`0 < r`, `0 ≤ t`, `1 < α`, `x ≠ y`). -/
theorem radialInversionDeriv_sphere_bound {y : E} {r : ℝ} (hr : 0 < r) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 1 < α) {x : E} (hx : x ≠ y)
    {ξ η : E} (hξ : ξ ∈ sphere (0 : E) 1) (hη : η ∈ sphere (0 : E) 1) :
    ‖radialInversionDeriv y r t α x ξ‖ ≤
      (max 1 (α - 1) / min 1 (α - 1)) * ‖radialInversionDeriv y r t α x η‖ := by
  have hm_pos : 0 < min 1 (α - 1) := lt_min zero_lt_one (by linarith)
  have hM_nonneg : 0 ≤ max 1 (α - 1) := le_trans zero_le_one (le_max_left _ _)
  have hup : ‖radialInversionDeriv y r t α x ξ‖ ≤
      max 1 (α - 1) * t * (r / ‖x - y‖) ^ α := by
    simpa [mem_sphere_zero_iff_norm.1 hξ] using
      (radialInversionDeriv y r t α x).le_opNorm ξ |>.trans
        (by simpa [mem_sphere_zero_iff_norm.1 hξ] using
          opNorm_radialInversionDeriv_le hr ht hα.le hx)
  have hlo : min 1 (α - 1) * t * (r / ‖x - y‖) ^ α ≤
      ‖radialInversionDeriv y r t α x η‖ := by
    simpa [mem_sphere_zero_iff_norm.1 hη] using
      le_norm_radialInversionDeriv_apply hr ht hα hx η
  calc ‖radialInversionDeriv y r t α x ξ‖
      ≤ max 1 (α - 1) * t * (r / ‖x - y‖) ^ α := hup
    _ = (max 1 (α - 1) / min 1 (α - 1)) * (min 1 (α - 1) * t * (r / ‖x - y‖) ^ α) := by
        field_simp [hm_pos.ne']
    _ ≤ (max 1 (α - 1) / min 1 (α - 1)) * ‖radialInversionDeriv y r t α x η‖ :=
        mul_le_mul_of_nonneg_left hlo (div_nonneg hM_nonneg hm_pos.le)

/-- Dilatation ratio identity for Theorem 1.2 (`α = 1 + 1 / K`, `1 ≤ K`). -/
theorem max_div_min_one_add_inv {K : ℝ} (hK : 1 ≤ K) :
    max 1 ((1 + 1 / K) - 1) / min 1 ((1 + 1 / K) - 1) = K := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hinv_le : 1 / K ≤ 1 := by rw [div_le_one hK_pos]; exact hK
  have hsub : (1 + 1 / K) - 1 = 1 / K := by ring
  rw [hsub, max_eq_left hinv_le, min_eq_right hinv_le, one_div_one_div]

/-- Dilatation ratio identity for Theorem 1.3 (`α = 1 + K`, `1 ≤ K`). -/
theorem max_div_min_one_add {K : ℝ} (hK : 1 ≤ K) :
    max 1 ((1 + K) - 1) / min 1 ((1 + K) - 1) = K := by
  have hsub : (1 + K) - 1 = K := by ring
  rw [hsub, max_eq_right hK, min_eq_left hK, div_one]

/-- Exact Jacobian determinant of `radialInversionDeriv` in dimension `n = finrank ℝ E ≥ 1`:
`det DΦ(x) = -(α - 1) * (t * (r / ‖x - y‖) ^ α) ^ n`. -/
theorem det_radialInversionDeriv [FiniteDimensional ℝ E] (h1 : 1 ≤ finrank ℝ E)
    (y : E) (r t α : ℝ) {x : E} (hx : x ≠ y) :
    (radialInversionDeriv y r t α x).det =
      -(α - 1) * (t * (r / ‖x - y‖) ^ α) ^ finrank ℝ E := by
  have hpos_dim : 0 < finrank ℝ E := Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  set u := x - y
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  set c := t * (r / ‖u‖) ^ α
  let i₀ : Fin (finrank ℝ E) := ⟨0, hpos_dim⟩
  let u₀ : E := ‖u‖⁻¹ • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hu_ne]
  have horth : Orthonormal ℝ (domRestrict {i₀} (fun _ : Fin (finrank ℝ E) ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    intro a b'
    have hab : a = b' := Subsingleton.elim a b'
    subst hab
    simp [domRestrict, hu₀_norm]
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin (finrank ℝ E)).symm
  have hb_i₀ : b i₀ = u₀ := hb0 i₀ (Set.mem_singleton i₀)
  have hdiag_i₀ : radialInversionDeriv y r t α x (b i₀) = (c * (1 - α)) • b i₀ := by
    rw [hb_i₀]
    dsimp [u₀, c, u]
    rw [map_smul, radialInversionDeriv_self_sub y r t α hx, smul_smul, smul_smul, mul_comm]
  have hdiag_ne : ∀ i : Fin (finrank ℝ E), i ≠ i₀ →
      radialInversionDeriv y r t α x (b i) = c • b i := by
    intro i hi
    have hinner0 : ⟪u₀, b i⟫_ℝ = 0 := by
      rw [← hb_i₀]
      exact b.orthonormal.2 hi.symm
    have hu_inner0 : ⟪u, b i⟫_ℝ = 0 := by
      have hsmul : ⟪‖u‖⁻¹ • u, b i⟫_ℝ = 0 := hinner0
      rw [real_inner_smul_left] at hsmul
      exact (mul_eq_zero.1 hsmul).resolve_left (inv_ne_zero hu_ne)
    exact radialInversionDeriv_of_inner_eq_zero y r t α x hu_inner0
  let d : Fin (finrank ℝ E) → ℝ := fun i ↦ if i = i₀ then c * (1 - α) else c
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      (radialInversionDeriv y r t α x).toLinearMap = Matrix.diagonal d := by
    ext r' c'
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, Matrix.diagonal_apply]
    by_cases hc' : c' = i₀
    · subst hc'
      rw [hdiag_i₀, map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← OrthonormalBasis.coe_toBasis b, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hr' : i₀ = r'
      · subst hr'
        simp [d]
      · simp [d, hr', Ne.symm hr']
    · rw [hdiag_ne c' hc', map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← OrthonormalBasis.coe_toBasis b, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hr' : c' = r'
      · subst hr'
        simp [d, hc']
      · simp [d, hr', Ne.symm hr']
  change LinearMap.det (radialInversionDeriv y r t α x).toLinearMap = _
  rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hd_i₀ : d i₀ = c * (1 - α) := by simp [d]
  have hprod_rest : ∏ i ∈ Finset.univ.erase i₀, d i = c ^ (finrank ℝ E - 1) := by
    have hcongr : ∀ i ∈ Finset.univ.erase i₀, d i = c := by
      intro i hi
      simp [d, (Finset.mem_erase.1 hi).1]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hd_i₀, hprod_rest]
  have hpow_split : c ^ finrank ℝ E = c * c ^ (finrank ℝ E - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  rw [hpow_split]
  ring

end RadialInversionDeriv

section AnnularIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Annular $L^p$ derivative bound** (eq. (2.5) / `\eqref{energy in one}`):
for `2 ≤ finrank ℝ E`, `0 < r`, `0 < a < 1`, `0 ≤ t`, `1 ≤ α`, and `0 ≤ p` with
`p * α < finrank ℝ E`,
$$\int_{B(y, r) \setminus \overline{B}(y, a r)} \|D\Phi_{y, r}^{z, t, \alpha}(x)\|^p \, dx
  \le \frac{n \omega_n \max\{1, \alpha - 1\}^p}{n - p \alpha} \, t^p r^n.$$ -/
theorem setIntegral_opNorm_radialInversion_le (h2 : 2 ≤ finrank ℝ E)
    (y : E) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1)
    {t α p : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) (hp : 0 ≤ p) (hpα : p * α < finrank ℝ E) :
    ∫ x in ball y r \ closedBall y (a * r),
        ‖radialInversionDeriv y r t α x‖ ^ p ≤
      ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) * max 1 (α - 1) ^ p /
          ((finrank ℝ E : ℝ) - p * α)) * t ^ p * r ^ finrank ℝ E := by
  have hpos_dim : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos_dim
  set n : ℝ := (finrank ℝ E : ℝ)
  set M := max 1 (α - 1)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 ≤ ω := measureReal_nonneg
  -- Dominate on `ball y r` by the truncated radial function `g`.
  let g : E → ℝ := fun x ↦
    if a * r < ‖x - y‖ then (M * t * (r / ‖x - y‖) ^ α) ^ p else 0
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]
    split_ifs with h
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hg_meas : Measurable g := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const (by fun_prop)
    · exact (((measurable_const.div (by fun_prop)).pow_const α).const_mul (M * t)).pow_const p
  have hg_bdd : ∀ x ∈ ball y r, ‖g x‖ ≤ (M * t * a ^ (-α)) ^ p := by
    intro x _
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    dsimp [g]
    split_ifs with hx
    · refine Real.rpow_le_rpow (by positivity) ?_ hp
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM ht)
      have hdiv : r / ‖x - y‖ ≤ a⁻¹ := by
        have hx_pos : 0 < ‖x - y‖ := (mul_pos ha hr).trans hx
        rw [div_le_iff₀ hx_pos]
        calc r = a⁻¹ * (a * r) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
          _ ≤ a⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left hx.le (inv_nonneg.2 ha.le)
      rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
      exact Real.rpow_le_rpow (div_nonneg hr.le ((mul_pos ha hr).trans hx).le) hdiv
        (zero_le_one.trans hα)
    · exact Real.rpow_nonneg (by positivity) _
  have hg_int : IntegrableOn g (ball y r) :=
    IntegrableOn.of_bound measure_ball_lt_top hg_meas.aestronglyMeasurable
      ((M * t * a ^ (-α)) ^ p) ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hg_bdd x hx)
  have hsub : ball y r \ closedBall y (a * r) ⊆ ball y r := sdiff_subset
  have hs_meas : MeasurableSet (ball y r \ closedBall y (a * r)) :=
    measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hderiv_aesm :
      AEStronglyMeasurable (fun x ↦ ‖radialInversionDeriv y r t α x‖ ^ p)
        (volume.restrict (ball y r \ closedBall y (a * r))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hs_meas
    have hsmulR_cont : Continuous (fun x : E ↦ (innerSL ℝ (x - y)).smulRight (x - y)) := by
      have hcomp : (fun x : E ↦ (innerSL ℝ (x - y)).smulRight (x - y)) =
          fun x : E ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (x - y)) (x - y) := by
        ext x v; simp [sub_smul]
      rw [hcomp]
      exact (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
        (((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).prodMk
          (continuous_id.sub continuous_const))
    have hnorm_ne : ∀ x ∈ ball y r \ closedBall y (a * r), ‖x - y‖ ≠ 0 := by
      intro x hx h0
      have hnot := hx.2
      rw [mem_closedBall, dist_eq_norm, h0, not_le] at hnot
      linarith [mul_pos ha hr]
    have hc_cont : ContinuousOn (fun x ↦ t * (r / ‖x - y‖) ^ α)
        (ball y r \ closedBall y (a * r)) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_)
      · exact continuousOn_const.div (by fun_prop) hnorm_ne
      · intro x hx; exact Or.inr (zero_le_one.trans hα)
    have hcoef_cont : ContinuousOn (fun x ↦ α / ‖x - y‖ ^ 2)
        (ball y r \ closedBall y (a * r)) :=
      continuousOn_const.div (by fun_prop) fun x hx ↦ pow_ne_zero 2 (hnorm_ne x hx)
    have hderiv_cont : ContinuousOn (radialInversionDeriv y r t α)
        (ball y r \ closedBall y (a * r)) := by
      unfold radialInversionDeriv
      exact hc_cont.smul
        (continuousOn_const.sub (hcoef_cont.smul hsmulR_cont.continuousOn))
    exact hderiv_cont.norm.rpow_const fun _ _ ↦ Or.inr hp
  have hle_ball : ∫ x in ball y r \ closedBall y (a * r),
        ‖radialInversionDeriv y r t α x‖ ^ p ≤ ∫ x in ball y r, g x := by
    calc ∫ x in ball y r \ closedBall y (a * r), ‖radialInversionDeriv y r t α x‖ ^ p
        ≤ ∫ x in ball y r \ closedBall y (a * r), g x := by
          refine setIntegral_mono_on ?_ (hg_int.mono_set hsub) hs_meas fun x hx ↦ ?_
          · refine (hg_int.mono_set hsub).mono' hderiv_aesm ?_
            filter_upwards [ae_restrict_mem hs_meas] with x hx
            have hxa : a * r < ‖x - y‖ := by
              have hnot := hx.2
              rw [mem_closedBall, dist_eq_norm, not_le] at hnot
              exact hnot
            have hxy : x ≠ y := by
              intro hxy
              rw [hxy, sub_self, norm_zero] at hxa
              linarith [mul_pos ha hr]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            simp only [g, hxa, ↓reduceIte]
            exact Real.rpow_le_rpow (norm_nonneg _)
              (opNorm_radialInversionDeriv_le hr ht (by linarith : 1 ≤ α) hxy) hp
          · have hxa : a * r < ‖x - y‖ := by
              have hnot := hx.2
              rw [mem_closedBall, dist_eq_norm, not_le] at hnot
              exact hnot
            have hxy : x ≠ y := by
              intro hxy
              rw [hxy, sub_self, norm_zero] at hxa
              linarith [mul_pos ha hr]
            simp only [g, hxa, ↓reduceIte]
            exact Real.rpow_le_rpow (norm_nonneg _)
              (opNorm_radialInversionDeriv_le hr ht (by linarith : 1 ≤ α) hxy) hp
      _ ≤ ∫ x in ball y r, g x :=
          setIntegral_mono_set hg_int (ae_of_all _ hg_nonneg) (Eventually.of_forall hsub)
  -- Evaluate `∫ x in ball y r, g x` in polar coordinates.
  rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere y r hg_int] at hle_ball
  let h_rad : ℝ → ℝ := fun s ↦
    if a * r < s then (M * t * (r / s) ^ α) ^ p else 0
  have hsphere_eval : ∀ s ∈ Ioo (0 : ℝ) r,
      ∫ z in sphere y s, g z ∂μHE[finrank ℝ E - 1] =
        (n * ω * s ^ (finrank ℝ E - 1)) * h_rad s := by
    intro s hs
    have hconst : EqOn g (fun _ ↦ h_rad s) (sphere y s) := by
      intro z hz
      have hzy : ‖z - y‖ = s := mem_sphere_iff_norm.1 hz
      simp [g, h_rad, hzy]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hconst,
      setIntegral_const, smul_eq_mul]
    congr 1
    change (μHE[finrank ℝ E - 1] (sphere y s)).toReal = _
    rw [TauCeti.euclideanHausdorffMeasure_sphere y hs.1,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.1.le]
    rfl
  have har_pos : 0 < a * r := mul_pos ha hr
  have har_lt : a * r < r := mul_lt_of_lt_one_left hr ha1
  have hIoo_split : Ioo (0 : ℝ) r = Ioc (0 : ℝ) (a * r) ∪ Ioo (a * r) r :=
    (Ioc_union_Ioo_eq_Ioo har_pos.le har_lt).symm
  have hIoo_disj : Disjoint (Ioc (0 : ℝ) (a * r)) (Ioo (a * r) r) :=
    disjoint_iff_inter_eq_empty.2 (by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro _ h1 h2; linarith)
  have hint_Ioo : IntegrableOn (fun s ↦ (n * ω * s ^ (finrank ℝ E - 1)) * h_rad s) (Ioo 0 r) := by
    refine (TauCeti.integrableOn_Ioi_setIntegral_sphere y
      (hg_int.integrable_indicator measurableSet_ball)).mono_set Ioo_subset_Ioi_self |>.congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioo
    have hind : ∫ z in sphere y s, (ball y r).indicator g z ∂μHE[finrank ℝ E - 1] =
        ∫ z in sphere y s, g z ∂μHE[finrank ℝ E - 1] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun z hz ↦ indicator_of_mem ?_ g
      rw [mem_ball, mem_sphere.1 hz]
      exact hs.2
    dsimp only
    rw [hind, hsphere_eval s hs]
  have hpolar_eq : ∫ s in Ioo (0 : ℝ) r, ∫ z in sphere y s, g z ∂μHE[finrank ℝ E - 1] =
      ∫ s in Ioo (a * r) r,
        (n * ω * (M * t * r ^ α) ^ p) * s ^ (n - 1 - p * α) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hsphere_eval, hIoo_split,
      setIntegral_union hIoo_disj measurableSet_Ioo
        (hint_Ioo.mono_set (hIoo_split ▸ subset_union_left))
        (hint_Ioo.mono_set (hIoo_split ▸ subset_union_right))]
    have hzero_part : ∫ s in Ioc (0 : ℝ) (a * r),
        (n * ω * s ^ (finrank ℝ E - 1)) * h_rad s = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp [h_rad, not_lt.2 hs.2]
    rw [hzero_part, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < s := har_pos.trans hs.1
    simp only [h_rad, hs.1, ↓reduceIte]
    have hrpow_s : (M * t * (r / s) ^ α) ^ p = (M * t * r ^ α) ^ p * s ^ (-p * α) := by
      rw [Real.div_rpow hr.le hs_pos.le, ← mul_div_assoc,
        Real.div_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
        div_eq_mul_inv, ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg hs_pos.le]
      ring_nf
    have hspow_nat : s ^ (finrank ℝ E - 1) = s ^ (n - 1) := by
      rw [← Real.rpow_natCast s (finrank ℝ E - 1), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrpow_s, hspow_nat]
    calc (n * ω * s ^ (n - 1)) * ((M * t * r ^ α) ^ p * s ^ (-p * α))
        = (n * ω * (M * t * r ^ α) ^ p) * (s ^ (n - 1) * s ^ (-p * α)) := by ring
      _ = (n * ω * (M * t * r ^ α) ^ p) * s ^ (n - 1 - p * α) := by
          rw [← Real.rpow_add hs_pos, show n - 1 + -p * α = n - 1 - p * α by ring]
  -- Evaluate the 1D power integral on `Ioo (a * r) r`.
  have hexp_gt : -1 < n - 1 - p * α := by linarith
  have h1d : ∫ s in Ioo (a * r) r, s ^ (n - 1 - p * α) ≤ r ^ (n - p * α) / (n - p * α) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le har_lt.le,
      integral_rpow (Or.inl hexp_gt)]
    have hexp_simpl : n - 1 - p * α + 1 = n - p * α := by ring
    rw [hexp_simpl]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    linarith [Real.rpow_nonneg har_pos.le (n - p * α)]
  refine hle_ball.trans ?_
  rw [hpolar_eq, integral_const_mul]
  have hconst_nonneg : 0 ≤ n * ω * (M * t * r ^ α) ^ p := by positivity
  calc (n * ω * (M * t * r ^ α) ^ p) * ∫ s in Ioo (a * r) r, s ^ (n - 1 - p * α)
      ≤ (n * ω * (M * t * r ^ α) ^ p) * (r ^ (n - p * α) / (n - p * α)) :=
        mul_le_mul_of_nonneg_left h1d hconst_nonneg
    _ = (n * ω * M ^ p / (n - p * α)) * t ^ p *
          ((r ^ α) ^ p * r ^ (n - p * α)) := by
        rw [Real.mul_rpow (mul_nonneg hM ht) (Real.rpow_nonneg hr.le _),
          Real.mul_rpow hM ht]
        ring
    _ = (n * ω * M ^ p / (n - p * α)) * t ^ p * r ^ finrank ℝ E := by
        congr 1
        rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr,
          show α * p + (n - p * α) = n by ring, Real.rpow_natCast]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Antisymmetric identity for `annularStepMap` under point reflection `x ↦ (y + y) - x` across
the ball center `y`. -/
theorem annularStepMap_reflect (y : E) (r : ℝ) (z : E) (t α a : ℝ) (x : E) :
    annularStepMap y r z t α a ((y + y) - x) + annularStepMap y r z t α a x = z + z := by
  have hsub : ((y + y) - x) - y = -(x - y) := by abel
  have hnorm : ‖((y + y) - x) - y‖ = ‖x - y‖ := by rw [hsub, norm_neg]
  unfold annularStepMap radialInversion
  rw [hnorm, hsub, smul_neg]
  split_ifs <;> module

/-- **Antisymmetric $L^1$ lower bound on a ball** (Section 2, lines 548–550 of `arXiv:2605.01535`):
because `annularStepMap y r z t α a` is antisymmetric about `z` under reflection across `y`,
$$\int_{B(y, r)} \|\mathrm{annularStepMap}_{y, r}^{z, t, \alpha, a}(x)\| \, dx
  \ge \|z\| \cdot |B(y, r)|.$$ -/
theorem setIntegral_norm_annularStepMap_ge (y : E) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (ha1 : a ≤ 1) (z : E) {t α : ℝ} (ht : 0 ≤ t) (hα : 1 ≤ α) :
    ‖z‖ * volume.real (ball y r) ≤
      ∫ x in ball y r, ‖annularStepMap y r z t α a x‖ := by
  let f := annularStepMap y r z t α a
  have hflip := lipschitzWith_annularStepMap (y := y) hr ha ha1 z ht hα
  have hf_cont : Continuous f := hflip.continuous
  have hf_int : IntegrableOn (fun x ↦ ‖f x‖) (ball y r) := by
    refine IntegrableOn.of_bound measure_ball_lt_top hf_cont.norm.aestronglyMeasurable
      (‖f y‖ + (t * a ^ (-α) * (1 + α * a⁻¹)) * r) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hdist : ‖f x - f y‖ ≤ (t * a ^ (-α) * (1 + α * a⁻¹)) * r := by
      have hl0 := hflip.dist_le_mul x y
      rw [dist_eq_norm, dist_eq_norm] at hl0
      have hl : ‖f x - f y‖ ≤ (t * a ^ (-α) * (1 + α * a⁻¹)) * ‖x - y‖ := hl0
      rw [mem_ball, dist_eq_norm] at hx
      exact hl.trans (mul_le_mul_of_nonneg_left hx.le (by positivity))
    calc ‖f x‖ = ‖f y + (f x - f y)‖ := by congr 1; abel
      _ ≤ ‖f y‖ + ‖f x - f y‖ := norm_add_le _ _
      _ ≤ ‖f y‖ + (t * a ^ (-α) * (1 + α * a⁻¹)) * r := add_le_add_right hdist _
  let refl : E → E := fun x ↦ (y + y) - x
  have hrefl_mp : MeasurePreserving refl volume volume :=
    Measure.measurePreserving_sub_left volume (y + y)
  have hrefl_pre : refl ⁻¹' ball y r = ball y r := by
    ext x
    simp only [refl, mem_preimage, mem_ball, dist_eq_norm]
    have hsub : ((y + y) - x) - y = -(x - y) := by abel
    rw [hsub, norm_neg]
  have hrefl_eq : ∫ x in ball y r, ‖f (refl x)‖ = ∫ x in ball y r, ‖f x‖ := by
    have h := hrefl_mp.setIntegral_preimage_emb
      (Homeomorph.subLeft (y + y)).toMeasurableEquiv.measurableEmbedding
      (fun x ↦ ‖f x‖) (ball y r)
    simpa only [hrefl_pre] using h
  have hpt : ∀ x : E, 2 * ‖z‖ ≤ ‖f x‖ + ‖f (refl x)‖ := by
    intro x
    have hsum := annularStepMap_reflect y r z t α a x
    calc 2 * ‖z‖ = ‖z + z‖ := by
          rw [← two_smul ℝ z, norm_smul, Real.norm_of_nonneg zero_le_two]
      _ = ‖f (refl x) + f x‖ := by rw [hsum]
      _ ≤ ‖f (refl x)‖ + ‖f x‖ := norm_add_le _ _
      _ = ‖f x‖ + ‖f (refl x)‖ := add_comm _ _
  have hrefl_int : IntegrableOn (fun x ↦ ‖f (refl x)‖) (ball y r) := by
    have h := (hrefl_mp.integrableOn_comp_preimage
      (Homeomorph.subLeft (y + y)).toMeasurableEquiv.measurableEmbedding).2 hf_int
    rw [hrefl_pre] at h
    exact h
  have hsum_int : 2 * (‖z‖ * volume.real (ball y r)) ≤
      2 * ∫ x in ball y r, ‖f x‖ := by
    calc 2 * (‖z‖ * volume.real (ball y r))
        = ∫ _x in ball y r, (2 * ‖z‖) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
      _ ≤ ∫ x in ball y r, (‖f x‖ + ‖f (refl x)‖) :=
          setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
            (hf_int.add hrefl_int) measurableSet_ball fun x _ ↦ hpt x
      _ = (∫ x in ball y r, ‖f x‖) + (∫ x in ball y r, ‖f (refl x)‖) :=
          integral_add hf_int hrefl_int
      _ = 2 * ∫ x in ball y r, ‖f x‖ := by rw [hrefl_eq]; ring
  linarith

end AnnularIntegrals

end Papers.arxiv_2605_01535
