module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Boundary Value Correction for the Boundary Element Method", arXiv:2609.31555,
   https://arxiv.org/abs/2609.31555. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31555.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normal-Ray Taylor Expansion, Remainder Estimates, and Ellipsoid Offset Bound

Formalization of the geometric Taylor expansion, surface $L^2(\Gamma_h)$ and $H^3(\Omega)$
remainder bounds, discrete flux inverse estimate, and ellipsoid support-function offset bound from
Erik Burman, Peter Hansbo, and Mats G. Larson, *Boundary Value Correction for the Boundary Element
Method* (`arXiv:2609.31555`):

1. **One-dimensional Taylor identity along panel normal rays** (Section 3.1, `\eqref{eq:Taylor}`):
   `taylor_along_normal_ray` proves
   $u(p(x)) = u^\Gamma(x) + \rho(x)\lambda^\Gamma(x) + r_h(x)$ by fundamental-theorem-of-calculus
   integration by parts along $t \mapsto x + t\,\mathbf{n}_h(x)$.
2. **Pointwise Cauchy--Schwarz remainder bound** (Section 4.3, `\eqref{eq:cs_rem}`):
   `integral_sub_sq_eq_cube_div_three` and `normalTaylorRemainder_sq_le` bound $|r_h(x)|^2$ by
   $\frac{\rho(x)^3}{3}\int_0^{\rho(x)} |D^2 u(x + t\mathbf{n}_h(x))[\mathbf{n}_h(x),
   \mathbf{n}_h(x)]|^2\,dt$.
3. **Surface $L^2(\Gamma_h)$ and bulk $H^3(\Omega)$ remainder bounds** (Section 4.3,
   `\eqref{eq:gamma_term}` and `\eqref{eq:bhL_est}`): `weighted_normalTaylorRemainder_le_hessian`,
   `weighted_normalTaylorRemainder_le_H3`, and `exists_weighted_normalTaylorRemainder_le_H3` combine
   the normal-ray overlap bound `\eqref{eq:ray-bound}` with the tubular strip inequality
   `\eqref{eq:strip-bound}` and $H^3(\Omega)$ trace estimate.
4. **Discrete flux inverse estimate** (Appendix A.3, Lemma `lem:app-inverse`,
   `\eqref{eq:inverse_ineq}`): `h_half_flux_inverse` and `discrete_flux_inverse_estimate` formalize
   N\'ed\'elec's panelwise bubble-duality bound
   $\|\gamma^{-1/2}\mu_h\|_{\Gamma_h} \le C\|\mu_h\|_{H^{-1/2}(\Gamma_h)}$.
5. **Ellipsoid support-function offset bound** (Section 6.1, `\eqref{eq:num-offset-bound}`):
   `ellipsoid_normal_offset_le_support_bound` and `ellipsoid_max_offset_le_support_bound` deduce
   $\rho(x) \le \sqrt{\sum_{i=1}^3 a_i^2 n_{T,i}^2} - d_T$ via Cauchy--Schwarz.

## Main declarations

* `Papers.arxiv_2609_31555.taylor_along_normal_ray`
* `Papers.arxiv_2609_31555.integral_sub_sq_eq_cube_div_three`
* `Papers.arxiv_2609_31555.normalTaylorRemainder_sq_le`
* `Papers.arxiv_2609_31555.weighted_normalTaylorRemainder_le_hessian`
* `Papers.arxiv_2609_31555.weighted_normalTaylorRemainder_le_H3`
* `Papers.arxiv_2609_31555.exists_weighted_normalTaylorRemainder_le_H3`
* `Papers.arxiv_2609_31555.h_half_flux_inverse`
* `Papers.arxiv_2609_31555.discrete_flux_inverse_estimate`
* `Papers.arxiv_2609_31555.ellipsoid_normal_offset_le_support_bound`
* `Papers.arxiv_2609_31555.ellipsoid_max_offset_le_support_bound`

## Source correspondence

* `method_v5.tex`
* `analysis_v5.tex`
  (–)
* `technical_results_v5.tex`
* `numerical_experiments_v7.tex`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2609_31555

/-! ### 1. One-Dimensional Taylor Identity along Panel Normal Rays -/

section NormalRayTaylor

private lemma hasDerivAt_ray (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

private lemma inner_gradient_eq_fderiv (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (y v : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradient u y, v⟫_ℝ = fderiv ℝ u y v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

private lemma hasDerivAt_ray_value {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 3 u) (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (x + s • v)) ⟪gradient u (x + t • v), v⟫_ℝ t := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by decide)
  have h1 : HasFDerivAt u (fderiv ℝ u (x + t • v)) (x + t • v) := hdiff.differentiableAt.hasFDerivAt
  have h2 := h1.comp_hasDerivAt t (hasDerivAt_ray x v t)
  rw [← inner_gradient_eq_fderiv u] at h2
  exact h2

private lemma hasDerivAt_ray_directional {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 3 u) (x v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪gradient u (x + s • v), v⟫_ℝ)
      (fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := by
  have hfun : (fun s : ℝ ↦ ⟪gradient u (x + s • v), v⟫_ℝ) =
      fun s : ℝ ↦ fderiv ℝ u (x + s • v) v := by
    ext s
    exact inner_gradient_eq_fderiv u (x + s • v) v
  rw [hfun]
  have hf1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by decide)
  have hf1_diff : Differentiable ℝ (fderiv ℝ u) := hf1.differentiable (by decide)
  have happ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ u y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) (x + t • v)))
      (x + t • v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp (x + t • v)
      hf1_diff.differentiableAt.hasFDerivAt
  exact happ.comp_hasDerivAt t (hasDerivAt_ray x v t)

private lemma continuous_ray_second_deriv {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 3 u) (x v : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (x + t • v) v v) := by
  have hf1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by decide)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ u)) := hf1.continuous_fderiv (by decide)
  have hray : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h1 : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (x + t • v)) := hf2.comp hray
  exact (h1.clm_apply continuous_const).clm_apply continuous_const

/-- First-order Taylor expansion along the panel normal ray (`\eqref{eq:Taylor}`):
$u(p(x)) = u^\Gamma(x) + \rho(x)\lambda^\Gamma(x) + r_h(x)$ for $u \in C^3(\mathbb{R}^3)$ and
$\rho(x) \ge 0$. -/
theorem taylor_along_normal_ray
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 3 u)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (_hρ : 0 ≤ ρ x) :
    u (normalRayLift ρ nh x) =
      surrogateDirichletTrace u x + ρ x * surrogateNormalFlux u nh x +
        normalTaylorRemainder u ρ nh x := by
  set r := ρ x
  set v := nh x
  have hcont_first : Continuous (fun t : ℝ ↦ ⟪gradient u (x + t • v), v⟫_ℝ) := by
    have hfun : (fun t : ℝ ↦ ⟪gradient u (x + t • v), v⟫_ℝ) =
        fun t : ℝ ↦ fderiv ℝ u (x + t • v) v := by
      ext t
      exact inner_gradient_eq_fderiv u (x + t • v) v
    rw [hfun]
    have hf1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
    have hray : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hf1.comp hray).clm_apply continuous_const
  have hcont_second : Continuous (fun t : ℝ ↦ (r - t) * fderiv ℝ (fderiv ℝ u) (x + t • v) v v) :=
    (continuous_const.sub continuous_id).mul (continuous_ray_second_deriv hu x v)
  have hftc1 :
      (∫ t in (0 : ℝ)..r, ⟪gradient u (x + t • v), v⟫_ℝ) = u (x + r • v) - u x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_ray_value hu x v t) (hcont_first.intervalIntegrable 0 r)
    simpa using h
  have hderiv_ibp : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ -(r - s) * ⟪gradient u (x + s • v), v⟫_ℝ)
        (⟪gradient u (x + t • v), v⟫_ℝ - (r - t) * fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ -(r - s)) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const r)
    have hprod := hlin.mul (hasDerivAt_ray_directional hu x v t)
    convert hprod using 1
    ring
  have hftc2 :
      (∫ t in (0 : ℝ)..r,
        (⟪gradient u (x + t • v), v⟫_ℝ - (r - t) * fderiv ℝ (fderiv ℝ u) (x + t • v) v v)) =
      r * ⟪gradient u x, v⟫_ℝ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv_ibp t) ((hcont_first.sub hcont_second).intervalIntegrable 0 r)
    simpa using h
  rw [intervalIntegral.integral_sub (hcont_first.intervalIntegrable 0 r)
    (hcont_second.intervalIntegrable 0 r), hftc1] at hftc2
  rw [normalRayLift_def, surrogateDirichletTrace_def, surrogateNormalFlux_def,
    normalTaylorRemainder_def]
  dsimp only [r, v] at hftc2
  linarith

end NormalRayTaylor

/-! ### 2. Pointwise Cauchy--Schwarz Remainder Bound -/

section PointwiseRemainder

/-- Exact polynomial integral $\int_0^r (r - t)^2\,dt = \frac{r^3}{3}$ for $r \ge 0$. -/
theorem integral_sub_sq_eq_cube_div_three {r : ℝ} (_hr : 0 ≤ r) :
    (∫ t in (0 : ℝ)..r, (r - t) ^ 2) = r ^ 3 / 3 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(r - s) ^ 3 / 3) ((r - t) ^ 2) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ r - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub r
    have hpow := (hlin.pow 3).neg.div_const 3
    convert hpow using 1
    norm_num
  have hcont : Continuous (fun t : ℝ ↦ (r - t) ^ 2) :=
    (continuous_const.sub continuous_id).pow 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 r)
  rw [h]
  ring

private lemma intervalIntegral_mul_sq_le {f g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..r, f t * g t) ^ 2 ≤
      (∫ t in (0 : ℝ)..r, f t ^ 2) * (∫ t in (0 : ℝ)..r, g t ^ 2) := by
  set F2 := ∫ t in (0 : ℝ)..r, f t ^ 2
  set G2 := ∫ t in (0 : ℝ)..r, g t ^ 2
  set FG := ∫ t in (0 : ℝ)..r, f t * g t
  have hF2_int : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 r :=
    (hf.pow 2).intervalIntegrable 0 r
  have hG2_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 r :=
    (hg.pow 2).intervalIntegrable 0 r
  have hFG_int : IntervalIntegrable (fun t ↦ f t * g t) volume 0 r :=
    (hf.mul hg).intervalIntegrable 0 r
  have hG2_nn : 0 ≤ G2 := intervalIntegral.integral_nonneg hr (fun t _ ↦ sq_nonneg (g t))
  have hquad : ∀ A B : ℝ,
      0 ≤ A ^ 2 * F2 - 2 * A * B * FG + B ^ 2 * G2 := by
    intro A B
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..r, (A * f t - B * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hr (fun t _ ↦ sq_nonneg _)
    have hexp : (fun t : ℝ ↦ (A * f t - B * g t) ^ 2) =
        fun t : ℝ ↦ A ^ 2 * f t ^ 2 - 2 * A * B * (f t * g t) + B ^ 2 * g t ^ 2 := by
      ext t
      ring
    rw [hexp, intervalIntegral.integral_add
      ((hF2_int.const_mul (A ^ 2)).sub (hFG_int.const_mul (2 * A * B)))
      (hG2_int.const_mul (B ^ 2)),
      intervalIntegral.integral_sub (hF2_int.const_mul (A ^ 2)) (hFG_int.const_mul (2 * A * B)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnonneg
    exact hnonneg
  rcases eq_or_lt_of_le hG2_nn with hG2_zero | hG2_pos
  · rw [← hG2_zero, mul_zero]
    by_cases hFG0 : FG = 0
    · simp [hFG0]
    · exfalso
      have h1 := hquad 1 ((F2 + 1) / (2 * FG))
      rw [← hG2_zero] at h1
      have hcalc : 1 ^ 2 * F2 - 2 * 1 * ((F2 + 1) / (2 * FG)) * FG +
          ((F2 + 1) / (2 * FG)) ^ 2 * 0 = -1 := by
        field_simp [hFG0]
        ring
      linarith
  · have h1 := hquad G2 FG
    have hfactor : G2 * (F2 * G2 - FG ^ 2) =
        G2 ^ 2 * F2 - 2 * G2 * FG ^ 2 + FG ^ 2 * G2 := by ring
    have hpos : 0 ≤ G2 * (F2 * G2 - FG ^ 2) := by
      linarith [h1, hfactor]
    nlinarith

/-- Pointwise Cauchy--Schwarz bound on the normal Taylor remainder (`\eqref{eq:cs_rem}`):
$|r_h(x)|^2 \le \frac{\rho(x)^3}{3}\int_0^{\rho(x)}
|D^2 u(x + t\mathbf{n}_h(x))[\mathbf{n}_h(x), \mathbf{n}_h(x)]|^2\,dt$. -/
theorem normalTaylorRemainder_sq_le
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 3 u)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hρ : 0 ≤ ρ x) :
    (normalTaylorRemainder u ρ nh x) ^ 2 ≤
      (ρ x ^ 3 / 3) *
        ∫ t in (0 : ℝ)..ρ x, (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2 := by
  rw [normalTaylorRemainder_def]
  have hf : Continuous (fun t : ℝ ↦ ρ x - t) := continuous_const.sub continuous_id
  have hg : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) :=
    continuous_ray_second_deriv hu x (nh x)
  have hcs := intervalIntegral_mul_sq_le hρ hf hg
  rwa [integral_sub_sq_eq_cube_div_three hρ] at hcs

end PointwiseRemainder

/-! ### 3. Surface $L^2(\Gamma_h)$ Remainder and Strip Bounds -/

section SurfaceRemainderBounds

/-- Surface $L^2(\Gamma_h)$ Taylor remainder bound in terms of the Hessian strip integral
(`\eqref{eq:gamma_term}`):
$\gamma^{1/2}\|r_h\|_{L^2(\Gamma_h)} \le \sqrt{C_{\mathrm{ray}}/3}\,\gamma^{1/2}\,\delta^{3/2}\,
\|D^2 u\|_{U_\delta}$. -/
theorem weighted_normalTaylorRemainder_le_hessian
    {μΓh : Measure (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 3 u)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {rhL2 : Lp ℝ 2 μΓh}
    (hrh_ae : (rhL2 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μΓh] normalTaylorRemainder u ρ nh)
    {γ δ C_ray hessianStripNormSq : ℝ}
    (_hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hC_ray : 0 ≤ C_ray)
    (hRay_int : Integrable
      (fun x ↦ ∫ t in (0 : ℝ)..ρ x, (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2)
      μΓh)
    (hRay : (∫ x, (∫ t in (0 : ℝ)..ρ x,
      (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2) ∂μΓh) ≤
      C_ray * hessianStripNormSq) :
    Real.sqrt γ * ‖rhL2‖ ≤
      Real.sqrt (C_ray / 3) * Real.sqrt γ * (δ * Real.sqrt δ) * Real.sqrt hessianStripNormSq := by
  have hrh_int : Integrable (fun x ↦ (rhL2 x) ^ 2) μΓh :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable rhL2)).mp (Lp.memLp rhL2)
  have h_ae_sq : ∀ᵐ x ∂μΓh, (rhL2 x) ^ 2 ≤
      (δ ^ 3 / 3) *
        ∫ t in (0 : ℝ)..ρ x, (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2 := by
    filter_upwards [hrh_ae, hρ_nonneg, hρ_le] with x hrx hρ0 hρδ
    rw [hrx]
    have hpt := normalTaylorRemainder_sq_le hu ρ nh x hρ0
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..ρ x,
        (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2 :=
      intervalIntegral.integral_nonneg hρ0 (fun t _ ↦ sq_nonneg _)
    have hpow : ρ x ^ 3 / 3 ≤ δ ^ 3 / 3 := by
      gcongr
    exact hpt.trans (mul_le_mul_of_nonneg_right hpow hint_nn)
  have h_int_le : (∫ x, (rhL2 x) ^ 2 ∂μΓh) ≤ (C_ray / 3) * δ ^ 3 * hessianStripNormSq := by
    have h1 := integral_mono_ae hrh_int (hRay_int.const_mul (δ ^ 3 / 3)) h_ae_sq
    rw [integral_const_mul] at h1
    have h2 : (δ ^ 3 / 3) *
        (∫ x, (∫ t in (0 : ℝ)..ρ x,
          (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2) ∂μΓh) ≤
        (δ ^ 3 / 3) * (C_ray * hessianStripNormSq) :=
      mul_le_mul_of_nonneg_left hRay (by positivity)
    linarith [show (δ ^ 3 / 3) * (C_ray * hessianStripNormSq) =
      (C_ray / 3) * δ ^ 3 * hessianStripNormSq by ring]
  have h_norm_sq : ‖rhL2‖ ^ 2 = ∫ x, (rhL2 x) ^ 2 ∂μΓh := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [← h_norm_sq] at h_int_le
  have h_sqrt := Real.sqrt_le_sqrt h_int_le
  rw [Real.sqrt_sq (norm_nonneg rhL2),
    Real.sqrt_mul (mul_nonneg (div_nonneg hC_ray (by norm_num)) (pow_nonneg hδ 3)),
    Real.sqrt_mul (div_nonneg hC_ray (by norm_num))] at h_sqrt
  have h_sqrt_cube : Real.sqrt (δ ^ 3) = δ * Real.sqrt δ := by
    rw [show δ ^ 3 = δ ^ 2 * δ by ring, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]
  rw [h_sqrt_cube] at h_sqrt
  calc Real.sqrt γ * ‖rhL2‖
    _ ≤ Real.sqrt γ *
        (Real.sqrt (C_ray / 3) * (δ * Real.sqrt δ) * Real.sqrt hessianStripNormSq) :=
        mul_le_mul_of_nonneg_left h_sqrt (Real.sqrt_nonneg γ)
    _ = Real.sqrt (C_ray / 3) * Real.sqrt γ * (δ * Real.sqrt δ) * Real.sqrt hessianStripNormSq := by
        ring

/-- Combined strip and trace estimate for the Taylor remainder (`\eqref{eq:bhL_est}`):
$\gamma^{1/2}\|r_h\|_{L^2(\Gamma_h)} \le C\,\gamma^{1/2}\,\delta^2\,\|u\|_{H^3(\Omega)}$, valid
for all $0 \le \delta \le \delta_{\max}$ including $\delta = 0$. -/
theorem weighted_normalTaylorRemainder_le_H3
    {μΓh : Measure (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 3 u)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {rhL2 : Lp ℝ 2 μΓh}
    (hrh_ae : (rhL2 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μΓh] normalTaylorRemainder u ρ nh)
    {γ δ δ_max C_ray C_strip C_tr3 hessianStripNormSq hessianTraceNormSq normH3 : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδ_le : δ ≤ δ_max)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hC_ray : 0 ≤ C_ray) (hC_strip : 0 ≤ C_strip)
    (hnormH3 : 0 ≤ normH3)
    (hRay_int : Integrable
      (fun x ↦ ∫ t in (0 : ℝ)..ρ x, (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2)
      μΓh)
    (hRay : (∫ x, (∫ t in (0 : ℝ)..ρ x,
      (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2) ∂μΓh) ≤
      C_ray * hessianStripNormSq)
    (hStrip : hessianStripNormSq ≤ C_strip * (δ * hessianTraceNormSq + δ ^ 2 * normH3 ^ 2))
    (hTrace : hessianTraceNormSq ≤ C_tr3 ^ 2 * normH3 ^ 2) :
    Real.sqrt γ * ‖rhL2‖ ≤
      (Real.sqrt (C_ray / 3) * Real.sqrt (C_strip * (C_tr3 ^ 2 + δ_max))) *
        Real.sqrt γ * δ ^ 2 * normH3 := by
  have h1 := weighted_normalTaylorRemainder_le_hessian hu hrh_ae hγ hδ hρ_nonneg hρ_le hC_ray
    hRay_int hRay
  have hStrip_le : hessianStripNormSq ≤ (C_strip * (C_tr3 ^ 2 + δ_max)) * δ * normH3 ^ 2 := by
    calc hessianStripNormSq
      _ ≤ C_strip * (δ * hessianTraceNormSq + δ ^ 2 * normH3 ^ 2) := hStrip
      _ ≤ C_strip * (δ * (C_tr3 ^ 2 * normH3 ^ 2) + δ ^ 2 * normH3 ^ 2) := by
          gcongr
      _ = C_strip * (C_tr3 ^ 2 + δ) * δ * normH3 ^ 2 := by ring
      _ ≤ C_strip * (C_tr3 ^ 2 + δ_max) * δ * normH3 ^ 2 := by
          gcongr
  have hStrip_sqrt : Real.sqrt hessianStripNormSq ≤
      Real.sqrt (C_strip * (C_tr3 ^ 2 + δ_max)) * Real.sqrt δ * normH3 := by
    have hsq := Real.sqrt_le_sqrt hStrip_le
    have hδ_max_nn : 0 ≤ δ_max := hδ.trans hδ_le
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hC_strip (by positivity)) hδ),
      Real.sqrt_mul (mul_nonneg hC_strip (by positivity)),
      Real.sqrt_sq hnormH3] at hsq
    exact hsq
  calc Real.sqrt γ * ‖rhL2‖
    _ ≤ Real.sqrt (C_ray / 3) * Real.sqrt γ * (δ * Real.sqrt δ) * Real.sqrt hessianStripNormSq :=
        h1
    _ ≤ Real.sqrt (C_ray / 3) * Real.sqrt γ * (δ * Real.sqrt δ) *
          (Real.sqrt (C_strip * (C_tr3 ^ 2 + δ_max)) * Real.sqrt δ * normH3) := by
        gcongr
    _ = (Real.sqrt (C_ray / 3) * Real.sqrt (C_strip * (C_tr3 ^ 2 + δ_max))) *
          Real.sqrt γ * (δ * (Real.sqrt δ * Real.sqrt δ)) * normH3 := by
        ring
    _ = (Real.sqrt (C_ray / 3) * Real.sqrt (C_strip * (C_tr3 ^ 2 + δ_max))) *
          Real.sqrt γ * δ ^ 2 * normH3 := by
        rw [Real.mul_self_sqrt hδ, show δ * δ = δ ^ 2 by ring]

/-- Existential form of `weighted_normalTaylorRemainder_le_H3` with a uniform constant independent
of $\delta \in [0, \delta_{\max}]$. -/
theorem exists_weighted_normalTaylorRemainder_le_H3
    {μΓh : Measure (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 3 u)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {nh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {rhL2 : Lp ℝ 2 μΓh}
    (hrh_ae : (rhL2 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[μΓh] normalTaylorRemainder u ρ nh)
    {γ δ δ_max C_ray C_strip C_tr3 hessianStripNormSq hessianTraceNormSq normH3 : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hδ_le : δ ≤ δ_max)
    (hρ_nonneg : ∀ᵐ x ∂μΓh, 0 ≤ ρ x)
    (hρ_le : ∀ᵐ x ∂μΓh, ρ x ≤ δ)
    (hC_ray : 0 ≤ C_ray) (hC_strip : 0 ≤ C_strip)
    (hnormH3 : 0 ≤ normH3)
    (hRay_int : Integrable
      (fun x ↦ ∫ t in (0 : ℝ)..ρ x, (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2)
      μΓh)
    (hRay : (∫ x, (∫ t in (0 : ℝ)..ρ x,
      (fderiv ℝ (fderiv ℝ u) (x + t • nh x) (nh x) (nh x)) ^ 2) ∂μΓh) ≤
      C_ray * hessianStripNormSq)
    (hStrip : hessianStripNormSq ≤ C_strip * (δ * hessianTraceNormSq + δ ^ 2 * normH3 ^ 2))
    (hTrace : hessianTraceNormSq ≤ C_tr3 ^ 2 * normH3 ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ Real.sqrt γ * ‖rhL2‖ ≤ C * Real.sqrt γ * δ ^ 2 * normH3 :=
  ⟨Real.sqrt (C_ray / 3) * Real.sqrt (C_strip * (C_tr3 ^ 2 + δ_max)), by positivity,
    weighted_normalTaylorRemainder_le_H3 hu hrh_ae hγ hδ hδ_le hρ_nonneg hρ_le hC_ray hC_strip
      hnormH3 hRay_int hRay hStrip hTrace⟩

end SurfaceRemainderBounds

/-! ### 4. Discrete Flux Inverse Estimate (Lemma `lem:app-inverse`) -/

section DiscreteFluxInverse

variable {Γh : Type*} [MeasurableSpace Γh] {μΓh : Measure Γh}
  {HminusHalf Hhalf : Type*}
  [NormedAddCommGroup HminusHalf] [NormedSpace ℝ HminusHalf]
  [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]

/-- Half-order surface inverse estimate $h^{1/2}\|\mu_h\|_{L^2(\Gamma_h)} \le
(C_b / c_b)\|\iota_{-1/2}\mu_h\|_{H^{-1/2}(\Gamma_h)}$ via N\'ed\'elec's panelwise bubble test
function (Lemma `lem:app-inverse`). -/
theorem h_half_flux_inverse
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (bubble : Lp ℝ 2 μΓh → Hhalf)
    {c_b C_b h : ℝ} (hc_b : 0 < c_b) (hC_b : 0 ≤ C_b) (hh : 0 < h)
    (h_bubble_lb : ∀ muh : Lp ℝ 2 μΓh, c_b * h * ‖muh‖ ^ 2 ≤ duality (ιMinus muh) (bubble muh))
    (h_bubble_ub : ∀ muh : Lp ℝ 2 μΓh, ‖bubble muh‖ ≤ C_b * Real.sqrt h * ‖muh‖)
    (h_dual_bound : ∀ (φ : HminusHalf) (v : Hhalf), |duality φ v| ≤ ‖φ‖ * ‖v‖)
    (muh : Lp ℝ 2 μΓh) :
    Real.sqrt h * ‖muh‖ ≤ (C_b / c_b) * ‖ιMinus muh‖ := by
  rcases eq_or_lt_of_le (norm_nonneg muh) with hmu0 | hmu_pos
  · rw [← hmu0, mul_zero]
    positivity
  · have hpair : c_b * h * ‖muh‖ ^ 2 ≤ C_b * ‖ιMinus muh‖ * (Real.sqrt h * ‖muh‖) := by
      calc c_b * h * ‖muh‖ ^ 2
        _ ≤ duality (ιMinus muh) (bubble muh) := h_bubble_lb muh
        _ ≤ |duality (ιMinus muh) (bubble muh)| := le_abs_self _
        _ ≤ ‖ιMinus muh‖ * ‖bubble muh‖ := h_dual_bound (ιMinus muh) (bubble muh)
        _ ≤ ‖ιMinus muh‖ * (C_b * Real.sqrt h * ‖muh‖) :=
            mul_le_mul_of_nonneg_left (h_bubble_ub muh) (norm_nonneg _)
        _ = C_b * ‖ιMinus muh‖ * (Real.sqrt h * ‖muh‖) := by ring
    have hrew : c_b * h * ‖muh‖ ^ 2 = (c_b * (Real.sqrt h * ‖muh‖)) * (Real.sqrt h * ‖muh‖) := by
      calc c_b * h * ‖muh‖ ^ 2
        _ = c_b * (Real.sqrt h * Real.sqrt h) * (‖muh‖ * ‖muh‖) := by
            rw [Real.mul_self_sqrt hh.le, sq]
        _ = (c_b * (Real.sqrt h * ‖muh‖)) * (Real.sqrt h * ‖muh‖) := by ring
    rw [hrew] at hpair
    have hpos : 0 < Real.sqrt h * ‖muh‖ := mul_pos (Real.sqrt_pos.mpr hh) hmu_pos
    have hcancel := le_of_mul_le_mul_right hpair hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_b]
    linarith

/-- Discrete flux inverse estimate (`\eqref{eq:inverse_ineq}`, Lemma `lem:app-inverse`):
$\|\gamma^{-1/2}\mu_h\|_{L^2(\Gamma_h)} \le
\frac{C_b}{c_b\sqrt{c_\gamma^-}}\|\iota_{-1/2}\mu_h\|_{H^{-1/2}(\Gamma_h)}$ under
$c_\gamma^- h^{-1} \le \gamma$. -/
theorem discrete_flux_inverse_estimate
    (duality : HminusHalf →L[ℝ] Hhalf →L[ℝ] ℝ)
    (ιMinus : Lp ℝ 2 μΓh →L[ℝ] HminusHalf)
    (bubble : Lp ℝ 2 μΓh → Hhalf)
    {c_b C_b c_γ_min h γ : ℝ} (hc_b : 0 < c_b) (hC_b : 0 ≤ C_b)
    (hc_γ_min : 0 < c_γ_min) (hh : 0 < h)
    (hγ_lb : c_γ_min * h⁻¹ ≤ γ)
    (h_bubble_lb : ∀ muh : Lp ℝ 2 μΓh, c_b * h * ‖muh‖ ^ 2 ≤ duality (ιMinus muh) (bubble muh))
    (h_bubble_ub : ∀ muh : Lp ℝ 2 μΓh, ‖bubble muh‖ ≤ C_b * Real.sqrt h * ‖muh‖)
    (h_dual_bound : ∀ (φ : HminusHalf) (v : Hhalf), |duality φ v| ≤ ‖φ‖ * ‖v‖)
    (muh : Lp ℝ 2 μΓh) :
    Real.sqrt γ⁻¹ * ‖muh‖ ≤ (C_b / (c_b * Real.sqrt c_γ_min)) * ‖ιMinus muh‖ := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (mul_pos hc_γ_min (inv_pos.mpr hh)) hγ_lb
  have hinv_le : γ⁻¹ ≤ h / c_γ_min := by
    rw [inv_le_comm₀ hγ_pos (div_pos hh hc_γ_min), inv_div]
    linarith [show c_γ_min / h = c_γ_min * h⁻¹ by rw [div_eq_mul_inv]]
  have hsqrt_inv : Real.sqrt γ⁻¹ ≤ Real.sqrt h / Real.sqrt c_γ_min := by
    calc Real.sqrt γ⁻¹
      _ ≤ Real.sqrt (h / c_γ_min) := Real.sqrt_le_sqrt hinv_le
      _ = Real.sqrt h / Real.sqrt c_γ_min := Real.sqrt_div hh.le c_γ_min
  have hhalf := h_half_flux_inverse duality ιMinus bubble hc_b hC_b hh
    h_bubble_lb h_bubble_ub h_dual_bound muh
  have hsqrt_c_pos : 0 < Real.sqrt c_γ_min := Real.sqrt_pos.mpr hc_γ_min
  calc Real.sqrt γ⁻¹ * ‖muh‖
    _ ≤ (Real.sqrt h / Real.sqrt c_γ_min) * ‖muh‖ :=
        mul_le_mul_of_nonneg_right hsqrt_inv (norm_nonneg muh)
    _ = (Real.sqrt h * ‖muh‖) / Real.sqrt c_γ_min := by ring
    _ ≤ ((C_b / c_b) * ‖ιMinus muh‖) / Real.sqrt c_γ_min :=
        div_le_div_of_nonneg_right hhalf hsqrt_c_pos.le
    _ = (C_b / (c_b * Real.sqrt c_γ_min)) * ‖ιMinus muh‖ := by ring

end DiscreteFluxInverse

/-! ### 5. Ellipsoid Support-Function Offset Upper Bound -/

section EllipsoidSupportBound

private lemma euclid3_inner_eq_sum (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Pointwise ellipsoid support-function upper bound (`\eqref{eq:num-offset-bound}`): if
$y = x + \rho(x)\,\mathbf{n}_T$ lies on the ellipsoid $\sum_{i=1}^3 y_i^2 / a_i^2 = 1$ and
$\|\mathbf{n}_T\| = 1$, then $\rho(x) \le \sqrt{\sum_{i=1}^3 a_i^2 n_{T,i}^2} -
\langle \mathbf{n}_T, x\rangle$. -/
theorem ellipsoid_normal_offset_le_support_bound
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x nT : EuclideanSpace ℝ (Fin 3)) (hnT : ‖nT‖ = 1)
    (ρx : ℝ)
    (hy : ∑ i : Fin 3, ((x + ρx • nT) i) ^ 2 / (a i) ^ 2 = 1) :
    ρx ≤ Real.sqrt (∑ i : Fin 3, (a i * nT i) ^ 2) - ⟪nT, x⟫_ℝ := by
  set y := x + ρx • nT
  have hinner_y : ⟪nT, y⟫_ℝ = ⟪nT, x⟫_ℝ + ρx := by
    simp only [y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hnT, one_pow,
      mul_one]
  have hcs : ⟪nT, y⟫_ℝ ^ 2 ≤ ∑ i : Fin 3, (a i * nT i) ^ 2 := by
    have hsum_eq : ⟪nT, y⟫_ℝ = ∑ i : Fin 3, (a i * nT i) * (y i / a i) := by
      rw [euclid3_inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hai : a i ≠ 0 := (ha i).ne'
      field_simp [hai]
    rw [hsum_eq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i ↦ a i * nT i) (fun i ↦ y i / a i)
    have hy_div : (∑ i : Fin 3, (y i / a i) ^ 2) = 1 := by
      simpa only [div_pow] using hy
    rw [hy_div, mul_one] at h
    exact h
  have h_le_sqrt : ⟪nT, y⟫_ℝ ≤ Real.sqrt (∑ i : Fin 3, (a i * nT i) ^ 2) := by
    calc ⟪nT, y⟫_ℝ
      _ ≤ |⟪nT, y⟫_ℝ| := le_abs_self _
      _ = Real.sqrt (⟪nT, y⟫_ℝ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ i : Fin 3, (a i * nT i) ^ 2) := Real.sqrt_le_sqrt hcs
  linarith

/-- Panelwise maximum ellipsoid support-function bound (`\eqref{eq:num-offset-bound}`): if every
point $x$ belongs to some panel $T \in \mathcal{T}_h$ with outward unit normal $\mathbf{n}_T$,
panel plane offset $d_T = \langle \mathbf{n}_T, x \rangle$, and lifted point
$x + \rho(x)\mathbf{n}_T$ on the ellipsoid, then
$\rho(x) \le \max_T\big(\sqrt{\sum_{i=1}^3 a_i^2 n_{T,i}^2} - d_T\big)$. -/
theorem ellipsoid_max_offset_le_support_bound
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (nT : ι → EuclideanSpace ℝ (Fin 3)) (hnT : ∀ T, ‖nT T‖ = 1)
    (dT : ι → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hpanel : ∃ T : ι, dT T = ⟪nT T, x⟫_ℝ ∧
      ∑ i : Fin 3, ((x + ρ x • nT T) i) ^ 2 / (a i) ^ 2 = 1) :
    ρ x ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun T ↦ Real.sqrt (∑ i : Fin 3, (a i * nT T i) ^ 2) - dT T) := by
  obtain ⟨T, hdT, hy⟩ := hpanel
  have hpt := ellipsoid_normal_offset_le_support_bound a ha x (nT T) (hnT T) (ρ x) hy
  rw [← hdT] at hpt
  exact hpt.trans (Finset.le_sup'
    (fun S ↦ Real.sqrt (∑ i : Fin 3, (a i * nT S i) ^ 2) - dT S) (Finset.mem_univ T))

end EllipsoidSupportBound

end Papers.arxiv_2609_31555
