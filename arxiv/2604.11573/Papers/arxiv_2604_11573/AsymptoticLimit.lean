module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.HigherOrderAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pointwise Zero-Mach Limit Extraction and End-to-End Asymptotic Consistency

This module completes Sections 2.4, 3.2, and 3.3 of Artiano, Ranocha, and Samantaray,
*Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the Anelastic Limit of
the Isentropic Euler Equations with Gravity* (`arXiv:2604.11573`), providing:
- pointwise $\varepsilon \to 0$ pressure-gradient, mass-divergence, and momentum-flux limits;
- rigorous $\mathcal{O}(\varepsilon^{-2})$ and $\mathcal{O}(\varepsilon^0)$ extraction from
  the first-order and IMEX-RK semi-discrete schemes;
- end-to-end asymptotic preservation theorems directly on the semi-discrete schemes;
- the Section 3.3 mass-normalization counterexample (`dpA121Tableau 1`).

## Main declarations

- `Papers.arxiv_2604_11573.tendsto_gradient_isentropicPressure_add_sq`.
- `Papers.arxiv_2604_11573.tendsto_gradient_isentropicPressure_diff_div_sq`.
- `Papers.arxiv_2604_11573.tendsto_divergence_smul_add`.
- `Papers.arxiv_2604_11573.tendsto_momentumFluxDivergence_add`.
- `Papers.arxiv_2604_11573.firstOrder_asymptoticLimit_of_tendsto`.
- `Papers.arxiv_2604_11573.higherOrder_asymptoticStageLimit_of_tendsto`.
- `Papers.arxiv_2604_11573.firstOrder_weak_asymptotic_consistency_of_scheme`.
- `Papers.arxiv_2604_11573.higherOrder_weak_asymptotic_consistency_of_scheme`.
- `Papers.arxiv_2604_11573.higherOrder_weak_asymptotic_consistency_of_typeCK_scheme`.
- `Papers.arxiv_2604_11573.higherOrder_strong_asymptotic_consistency_two_steps_of_scheme`.
- `Papers.arxiv_2604_11573.strong_asymptotic_consistency_requires_mass_normalization`.
-/

open Filter MeasureTheory
open scoped Gradient Topology

namespace Papers.arxiv_2604_11573

public section

section PointwiseLimits

variable {d : ℕ}

private lemma gradient_add_mul {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ₀ : DifferentiableAt ℝ ρ₀ x)
    (hρ₂ : DifferentiableAt ℝ ρ₂ x) (t : ℝ) :
    ∇ (fun y ↦ ρ₀ y + t * ρ₂ y) x = ∇ ρ₀ x + t • ∇ ρ₂ x := by
  have h1 : (fun y ↦ ρ₀ y + t * ρ₂ y) = ρ₀ + t • ρ₂ := by ext y; simp [smul_eq_mul]
  rw [h1, TauCeti.gradient_add hρ₀ (hρ₂.const_smul t), TauCeti.gradient_const_smul]; simp

private lemma gradient_isentropicPressure_add_mul {γ : ℝ}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀_diff : DifferentiableAt ℝ ρ₀ x) (hρ₂_diff : DifferentiableAt ℝ ρ₂ x)
    {t : ℝ} (ht : 0 < ρ₀ x + t * ρ₂ x) :
    ∇ (fun y ↦ isentropicPressure γ (ρ₀ y + t * ρ₂ y)) x =
      isentropicPressureDeriv γ (ρ₀ x + t * ρ₂ x) • (∇ ρ₀ x + t • ∇ ρ₂ x) := by
  have hcomp := (hasDerivAt_isentropicPressure γ ht).comp_hasGradientAt
    (g := fun y ↦ ρ₀ y + t * ρ₂ y) (hρ₀_diff.add (hρ₂_diff.const_mul t)).hasGradientAt
  have hgrad := hcomp.gradient
  change ∇ (fun y ↦ isentropicPressure γ (ρ₀ y + t * ρ₂ y)) x =
    isentropicPressureDeriv γ (ρ₀ x + t * ρ₂ x) • ∇ (fun y ↦ ρ₀ y + t * ρ₂ y) x at hgrad
  rw [hgrad, gradient_add_mul hρ₀_diff hρ₂_diff t]

private lemma gradient_isentropicPressure_at {γ : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : 0 < ρ₀ x) (hρ₀_diff : DifferentiableAt ℝ ρ₀ x) :
    ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x = isentropicPressureDeriv γ (ρ₀ x) • ∇ ρ₀ x := by
  simpa using gradient_isentropicPressure_add_mul (γ := γ) hρ₀_diff (differentiableAt_const 0)
    (t := 0) (by simpa using hρ₀)

private lemma tendsto_sq_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ ε ^ 2) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_sq_nhdsNE_zero : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_sq_zero, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact pow_ne_zero 2 hε

private lemma tendsto_add_sq_real (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ a + ε ^ 2 * b) (𝓝[≠] 0) (𝓝 a) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ a + ε ^ 2 * b) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Pointwise convergence of the pressure gradient $\nabla P(\rho_0 + \varepsilon^2 \rho_2)(x)
\to \nabla P(\rho_0)(x)$ as $\varepsilon \to 0$ when $\rho_0(x) > 0$ and $\rho_0, \rho_2$ are
differentiable at $x$. -/
theorem tendsto_gradient_isentropicPressure_add_sq
    {γ : ℝ} {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : 0 < ρ₀ x) (hρ₀_diff : DifferentiableAt ℝ ρ₀ x)
    (hρ₂_diff : DifferentiableAt ℝ ρ₂ x) :
    Tendsto (fun ε : ℝ ↦ ∇ (fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y)) x)
      (𝓝[≠] 0) (𝓝 (∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x)) := by
  have harg_tend := tendsto_add_sq_real (ρ₀ x) (ρ₂ x)
  have hev : (fun ε : ℝ ↦ ∇ (fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y)) x) =ᶠ[𝓝[≠] 0]
      (fun ε : ℝ ↦ isentropicPressureDeriv γ (ρ₀ x + ε ^ 2 * ρ₂ x) •
        (∇ ρ₀ x + ε ^ 2 • ∇ ρ₂ x)) :=
    (harg_tend.eventually (eventually_gt_nhds hρ₀)).mono fun ε hε ↦
      gradient_isentropicPressure_add_mul hρ₀_diff hρ₂_diff hε
  have hrpow_cont : ContinuousAt (isentropicPressureDeriv γ) (ρ₀ x) := by
    change ContinuousAt (fun r : ℝ ↦ γ * r ^ (γ - 1)) (ρ₀ x)
    exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hρ₀.ne'))
  have hv_tend : Tendsto (fun ε : ℝ ↦ ∇ ρ₀ x + ε ^ 2 • ∇ ρ₂ x) (𝓝[≠] 0) (𝓝 (∇ ρ₀ x)) := by
    simpa using (tendsto_const_nhds (x := ∇ ρ₀ x)).add
      (tendsto_sq_zero.smul (tendsto_const_nhds (x := ∇ ρ₂ x)))
  rw [tendsto_congr' hev, gradient_isentropicPressure_at hρ₀ hρ₀_diff]
  exact (hrpow_cont.tendsto.comp harg_tend).smul hv_tend

private lemma gradient_mul_isentropicPressureDeriv {γ : ℝ}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : 0 < ρ₀ x) (hρ₀_diff : DifferentiableAt ℝ ρ₀ x)
    (hρ₂_diff : DifferentiableAt ℝ ρ₂ x) :
    ∇ (fun y ↦ ρ₂ y * isentropicPressureDeriv γ (ρ₀ y)) x =
      isentropicPressureDeriv γ (ρ₀ x) • ∇ ρ₂ x +
        (γ * ((γ - 1) * ρ₀ x ^ ((γ - 1) - 1)) * ρ₂ x) • ∇ ρ₀ x := by
  have hpow : HasDerivAt (isentropicPressureDeriv γ)
      (γ * ((γ - 1) * ρ₀ x ^ ((γ - 1) - 1))) (ρ₀ x) :=
    (Real.hasDerivAt_rpow_const (Or.inl hρ₀.ne')).const_mul γ
  have hfd1 := hasGradientAt_iff_hasFDerivAt.mp (hpow.comp_hasGradientAt hρ₀_diff.hasGradientAt)
  have hfd2 := hasGradientAt_iff_hasFDerivAt.mp hρ₂_diff.hasGradientAt
  have hgrad : HasGradientAt (fun y ↦ ρ₂ y * isentropicPressureDeriv γ (ρ₀ y))
      (isentropicPressureDeriv γ (ρ₀ x) • ∇ ρ₂ x +
        (γ * ((γ - 1) * ρ₀ x ^ ((γ - 1) - 1)) * ρ₂ x) • ∇ ρ₀ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hfd2.mul hfd1).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, Function.comp_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul, inner_add_left]
    ring
  exact hgrad.gradient

private lemma hasDerivAt_pressureGradCurve {γ r₀ r₂ : ℝ} (hr₀ : 0 < r₀)
    (v₀ v₂ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ isentropicPressureDeriv γ (r₀ + t * r₂) • (v₀ + t • v₂))
      (isentropicPressureDeriv γ r₀ • v₂ +
        (γ * ((γ - 1) * r₀ ^ ((γ - 1) - 1)) * r₂) • v₀) 0 := by
  have harg : HasDerivAt (fun t : ℝ ↦ r₀ + t * r₂) r₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r₂).const_add r₀
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (γ - 1))
      ((γ - 1) * r₀ ^ ((γ - 1) - 1)) ((fun t : ℝ ↦ r₀ + t * r₂) 0) := by
    simpa using Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hr₀.ne')
  have hd1 : HasDerivAt (fun t : ℝ ↦ isentropicPressureDeriv γ (r₀ + t * r₂))
      (γ * ((γ - 1) * r₀ ^ ((γ - 1) - 1)) * r₂) 0 := by
    simp_rw [isentropicPressureDeriv_apply]
    refine ((hpow.comp (0 : ℝ) harg).const_mul γ).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ v₀ + t • v₂) v₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add v₀
  refine (hd1.smul hd2).congr_deriv ?_
  simp only [zero_mul, add_zero, zero_smul]

/-- Pointwise convergence of the divided pressure-gradient difference
$\varepsilon^{-2} (\nabla P(\rho_0 + \varepsilon^2 \rho_2)(x) - \nabla P(\rho_0)(x)) \to
\nabla(\rho_2 P'(\rho_0))(x)$ as $\varepsilon \to 0$ when $\rho_0(x) > 0$ and $\rho_0, \rho_2$ are
differentiable at $x$. -/
theorem tendsto_gradient_isentropicPressure_diff_div_sq
    {γ : ℝ} {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : 0 < ρ₀ x) (hρ₀_diff : DifferentiableAt ℝ ρ₀ x)
    (hρ₂_diff : DifferentiableAt ℝ ρ₂ x) :
    Tendsto
      (fun ε : ℝ ↦ (1 / ε ^ 2) •
        (∇ (fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y)) x -
          ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x))
      (𝓝[≠] 0)
      (𝓝 (∇ (fun y ↦ ρ₂ y * isentropicPressureDeriv γ (ρ₀ y)) x)) := by
  have hpos_ev : ∀ᶠ ε in 𝓝[≠] 0, 0 < ρ₀ x + ε ^ 2 * ρ₂ x :=
    (tendsto_add_sq_real (ρ₀ x) (ρ₂ x)).eventually (eventually_gt_nhds hρ₀)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_pressureGradCurve (γ := γ) (r₂ := ρ₂ x) hρ₀ (∇ ρ₀ x) (∇ ρ₂ x))).comp
    tendsto_sq_nhdsNE_zero
  have hev : (fun ε : ℝ ↦ (1 / ε ^ 2) •
        (∇ (fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y)) x -
          ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x)) =ᶠ[𝓝[≠] 0]
      (fun ε : ℝ ↦ slope (fun t ↦ isentropicPressureDeriv γ (ρ₀ x + t * ρ₂ x) •
        (∇ ρ₀ x + t • ∇ ρ₂ x)) 0 (ε ^ 2)) := by
    filter_upwards [hpos_ev] with ε hε
    rw [slope_def_module, sub_zero, one_div,
      gradient_isentropicPressure_add_mul hρ₀_diff hρ₂_diff hε,
      gradient_isentropicPressure_at hρ₀ hρ₀_diff]
    simp only [zero_mul, add_zero, zero_smul]
  rw [gradient_mul_isentropicPressureDeriv hρ₀ hρ₀_diff hρ₂_diff]
  exact (tendsto_congr' hev).mpr hslope

private lemma divergence_add_smul {c : ℝ}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hq₁ : DifferentiableAt ℝ q₁ x)
    (hq₂ : DifferentiableAt ℝ q₂ x) :
    divergence (fun y ↦ q₁ y + c • q₂ y) x = divergence q₁ x + c * divergence q₂ x := by
  have hq2c : DifferentiableAt ℝ (fun y ↦ c • q₂ y) x := hq₂.const_smul c
  rw [divergence_add hq₁ hq2c, divergence_const_smul c hq₂]

/-- Pointwise convergence of the mass-flux divergence
$\nabla \cdot ((\rho_0 + \varepsilon^2 \rho_2)(\mathbf{u}_0 + \varepsilon \mathbf{u}_1))(x)
\to \nabla \cdot (\rho_0 \mathbf{u}_0)(x)$ as $\varepsilon \to 0$ when $\rho_0, \rho_2,
\mathbf{u}_0, \mathbf{u}_1$ are differentiable at $x$. -/
theorem tendsto_divergence_smul_add
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀_diff : DifferentiableAt ℝ ρ₀ x) (hρ₂_diff : DifferentiableAt ℝ ρ₂ x)
    (hu₀_diff : DifferentiableAt ℝ u₀ x) (hu₁_diff : DifferentiableAt ℝ u₁ x) :
    Tendsto (fun ε : ℝ ↦
      divergence (fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)) x)
      (𝓝[≠] 0) (𝓝 (divergence (fun y ↦ ρ₀ y • u₀ y) x)) := by
  have hd00 : DifferentiableAt ℝ (fun y ↦ ρ₀ y • u₀ y) x := hρ₀_diff.smul hu₀_diff
  have hd01 : DifferentiableAt ℝ (fun y ↦ ρ₀ y • u₁ y) x := hρ₀_diff.smul hu₁_diff
  have hd20 : DifferentiableAt ℝ (fun y ↦ ρ₂ y • u₀ y) x := hρ₂_diff.smul hu₀_diff
  have hd21 : DifferentiableAt ℝ (fun y ↦ ρ₂ y • u₁ y) x := hρ₂_diff.smul hu₁_diff
  have hexp : ∀ ε : ℝ,
      divergence (fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)) x =
        divergence (fun y ↦ ρ₀ y • u₀ y) x + ε * divergence (fun y ↦ ρ₀ y • u₁ y) x +
          ε ^ 2 * divergence (fun y ↦ ρ₂ y • u₀ y) x +
          ε ^ 3 * divergence (fun y ↦ ρ₂ y • u₁ y) x := fun ε ↦ by
    have hfun : (fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)) =
        (fun y ↦ ((ρ₀ y • u₀ y + ε • (ρ₀ y • u₁ y)) + ε ^ 2 • (ρ₂ y • u₀ y)) +
          ε ^ 3 • (ρ₂ y • u₁ y)) := by
      ext y i; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    have h01 : DifferentiableAt ℝ (fun y ↦ ρ₀ y • u₀ y + ε • (ρ₀ y • u₁ y)) x :=
      hd00.add (hd01.const_smul ε)
    have h012 : DifferentiableAt ℝ
        (fun y ↦ (ρ₀ y • u₀ y + ε • (ρ₀ y • u₁ y)) + ε ^ 2 • (ρ₂ y • u₀ y)) x :=
      h01.add (hd20.const_smul (ε ^ 2))
    rw [hfun, divergence_add_smul h012 hd21, divergence_add_smul h01 hd20,
      divergence_add_smul hd00 hd01]
  simp_rw [hexp]
  have hcont : ContinuousAt (fun ε : ℝ ↦
      divergence (fun y ↦ ρ₀ y • u₀ y) x + ε * divergence (fun y ↦ ρ₀ y • u₁ y) x +
        ε ^ 2 * divergence (fun y ↦ ρ₂ y • u₀ y) x +
        ε ^ 3 * divergence (fun y ↦ ρ₂ y • u₁ y) x) 0 := by fun_prop
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Pointwise convergence of the convective momentum flux divergence
$\nabla \cdot \left(\frac{\mathbf{q}_\varepsilon \otimes \mathbf{q}_\varepsilon}
{\rho_\varepsilon}\right)(x) \to \nabla \cdot (\rho_0 \mathbf{u}_0 \otimes \mathbf{u}_0)(x)$
as $\varepsilon \to 0$ when $\rho_0(x) > 0$ and $\rho_0, \rho_2, \mathbf{u}_0, \mathbf{u}_1$ are
differentiable at $x$. -/
theorem tendsto_momentumFluxDivergence_add
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : 0 < ρ₀ x) (hρ₀_diff : DifferentiableAt ℝ ρ₀ x)
    (hρ₂_diff : DifferentiableAt ℝ ρ₂ x)
    (hu₀_diff : DifferentiableAt ℝ u₀ x) (hu₁_diff : DifferentiableAt ℝ u₁ x) :
    Tendsto (fun ε : ℝ ↦
      momentumFluxDivergence (fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y)
        (fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)) x)
      (𝓝[≠] 0) (𝓝 (tensorDivergence ρ₀ u₀ x)) := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    (hρ₀_diff.continuousAt.eventually (eventually_gt_nhds (half_lt_self hρ₀)))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hρ₂_diff.continuousAt.abs.eventually (eventually_lt_nhds (lt_add_one |ρ₂ x|)))
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hsqmul : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (|ρ₂ x| + 1)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_sq_zero.mul_const (|ρ₂ x| + 1)
  have hε_ev := hsqmul.eventually (eventually_lt_nhds (half_pos hρ₀))
  have hflux_ev : ∀ᶠ ε in 𝓝[≠] 0,
      momentumFluxDivergence (fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y)
        (fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)) x =
      tensorDivergence (fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y) (fun y ↦ u₀ y + ε • u₁ y) x := by
    filter_upwards [hε_ev] with ε hε
    ext i
    simp only [momentumFluxDivergence_apply, tensorDivergence_apply, divergence_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ (WithLp.toLp 2 fun k ↦
          (((ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)).ofLp i *
            ((ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y)).ofLp k) /
          (ρ₀ y + ε ^ 2 * ρ₂ y)).ofLp j) =ᶠ[nhds x]
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          (((ρ₀ y + ε ^ 2 * ρ₂ y) * (u₀ y + ε • u₁ y).ofLp i) •
            (u₀ y + ε • u₁ y)).ofLp j) := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hr) fun y hy ↦ ?_
      have hy1 : ρ₀ x / 2 < ρ₀ y := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy)
      have hy2 : |ρ₂ y| < |ρ₂ x| + 1 := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
      have hprod : |ε ^ 2 * ρ₂ y| < ρ₀ x / 2 := by
        rw [abs_mul, abs_sq]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy2.le (sq_nonneg ε)) hε
      have hne : ρ₀ y + ε ^ 2 * ρ₂ y ≠ 0 := by linarith [(abs_lt.mp hprod).1]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hne]
    rw [hev.fderiv_eq]
  rw [tendsto_congr' hflux_ev]
  let eL : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have hcomp_lim : ∀ i : Fin d, Tendsto (fun ε : ℝ ↦
      (tensorDivergence (fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y) (fun y ↦ u₀ y + ε • u₁ y) x).ofLp i)
      (𝓝[≠] 0) (𝓝 ((tensorDivergence ρ₀ u₀ x).ofLp i)) := fun i ↦ by
    have hu₀i := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu₀_diff
    have hu₁i := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu₁_diff
    let g₀ := fun y ↦ (ρ₀ y * (u₀ y).ofLp i) • u₀ y
    let g₁ := fun y ↦ (ρ₀ y * (u₀ y).ofLp i) • u₁ y + (ρ₀ y * (u₁ y).ofLp i) • u₀ y
    let g₂ := fun y ↦ (ρ₀ y * (u₁ y).ofLp i) • u₁ y + (ρ₂ y * (u₀ y).ofLp i) • u₀ y
    let g₃ := fun y ↦ (ρ₂ y * (u₀ y).ofLp i) • u₁ y + (ρ₂ y * (u₁ y).ofLp i) • u₀ y
    let g₄ := fun y ↦ (ρ₂ y * (u₁ y).ofLp i) • u₁ y
    have hg₀ : DifferentiableAt ℝ g₀ x := (hρ₀_diff.mul hu₀i).smul hu₀_diff
    have hg₁ : DifferentiableAt ℝ g₁ x :=
      ((hρ₀_diff.mul hu₀i).smul hu₁_diff).add ((hρ₀_diff.mul hu₁i).smul hu₀_diff)
    have hg₂ : DifferentiableAt ℝ g₂ x :=
      ((hρ₀_diff.mul hu₁i).smul hu₁_diff).add ((hρ₂_diff.mul hu₀i).smul hu₀_diff)
    have hg₃ : DifferentiableAt ℝ g₃ x :=
      ((hρ₂_diff.mul hu₀i).smul hu₁_diff).add ((hρ₂_diff.mul hu₁i).smul hu₀_diff)
    have hg₄ : DifferentiableAt ℝ g₄ x := (hρ₂_diff.mul hu₁i).smul hu₁_diff
    have hexp : ∀ ε : ℝ,
        (tensorDivergence (fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y) (fun y ↦ u₀ y + ε • u₁ y) x).ofLp i =
          divergence g₀ x + ε * divergence g₁ x + ε ^ 2 * divergence g₂ x +
            ε ^ 3 * divergence g₃ x + ε ^ 4 * divergence g₄ x := fun ε ↦ by
      rw [tensorDivergence_apply]
      have hfun : (fun y ↦ ((ρ₀ y + ε ^ 2 * ρ₂ y) * (u₀ y + ε • u₁ y).ofLp i) •
            (u₀ y + ε • u₁ y)) =
          (fun y ↦ (((g₀ y + ε • g₁ y) + ε ^ 2 • g₂ y) + ε ^ 3 • g₃ y) + ε ^ 4 • g₄ y) := by
        ext y j; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, g₀, g₁, g₂, g₃, g₄]; ring
      have hg01 : DifferentiableAt ℝ (fun y ↦ g₀ y + ε • g₁ y) x := hg₀.add (hg₁.const_smul ε)
      have hg012 : DifferentiableAt ℝ (fun y ↦ (g₀ y + ε • g₁ y) + ε ^ 2 • g₂ y) x :=
        hg01.add (hg₂.const_smul (ε ^ 2))
      have hg0123 : DifferentiableAt ℝ
          (fun y ↦ ((g₀ y + ε • g₁ y) + ε ^ 2 • g₂ y) + ε ^ 3 • g₃ y) x :=
        hg012.add (hg₃.const_smul (ε ^ 3))
      rw [hfun, divergence_add_smul hg0123 hg₄, divergence_add_smul hg012 hg₃,
        divergence_add_smul hg01 hg₂, divergence_add_smul hg₀ hg₁]
    simp_rw [hexp]
    have hcont : ContinuousAt (fun ε : ℝ ↦
        divergence g₀ x + ε * divergence g₁ x + ε ^ 2 * divergence g₂ x +
          ε ^ 3 * divergence g₃ x + ε ^ 4 * divergence g₄ x) 0 := by fun_prop
    simpa [tensorDivergence_apply, g₀] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht := eL.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcomp_lim)
  have heq : eL (tensorDivergence ρ₀ u₀ x).ofLp = tensorDivergence ρ₀ u₀ x := by ext; rfl
  rw [heq] at ht
  exact ht.congr fun _ ↦ by ext; rfl

end PointwiseLimits

section AsymptoticExtraction

variable {d s : ℕ}

private lemma tendsto_finset_sum_nhds {ι E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (S : Finset ι) {f : ι → ℝ → E} {g : ι → E}
    {L : Filter ℝ} (hf : ∀ i ∈ S, Tendsto (f i) L (𝓝 (g i))) :
    Tendsto (fun ε ↦ ∑ i ∈ S, f i ε) L (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_rho_of_dec {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hdec : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (x : EuclideanSpace ℝ (Fin d)) : Tendsto (fun ε : ℝ ↦ ρ ε x) (𝓝[≠] 0) (𝓝 (ρ₀ x)) := by
  simp_rw [hdec]; exact tendsto_add_sq_real (ρ₀ x) (ρ₂ x)

private lemma tendsto_q_of_dec {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y) (hu : ∀ ε y, u ε y = u₀ y + ε • u₁ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε : ℝ ↦ ρ ε x • u ε x) (𝓝[≠] 0) (𝓝 (ρ₀ x • u₀ x)) := by
  simp_rw [hρ, hu]
  have hu_tend : Tendsto (fun ε : ℝ ↦ u₀ x + ε • u₁ x) (𝓝[≠] 0) (𝓝 (u₀ x)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ u₀ x + ε • u₁ x) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (tendsto_add_sq_real (ρ₀ x) (ρ₂ x)).smul hu_tend

private lemma tendsto_divergence_of_dec {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hu : ∀ ε y, u ε y = u₀ y + ε • u₁ y) (hρ₀ : DifferentiableAt ℝ ρ₀ x)
    (hρ₂ : DifferentiableAt ℝ ρ₂ x) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hu₁ : DifferentiableAt ℝ u₁ x) :
    Tendsto (fun ε : ℝ ↦ divergence (fun y ↦ ρ ε y • u ε y) x)
      (𝓝[≠] 0) (𝓝 (divergence (fun y ↦ ρ₀ y • u₀ y) x)) := by
  have hq : ∀ ε, (fun y ↦ ρ ε y • u ε y) = fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y) :=
    fun ε ↦ funext fun y ↦ by rw [hρ ε y, hu ε y]
  simp_rw [hq]; exact tendsto_divergence_smul_add hρ₀ hρ₂ hu₀ hu₁

private lemma tendsto_momentumFluxDivergence_of_dec {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hu : ∀ ε y, u ε y = u₀ y + ε • u₁ y) (hρ₀_pos : 0 < ρ₀ x) (hρ₀ : DifferentiableAt ℝ ρ₀ x)
    (hρ₂ : DifferentiableAt ℝ ρ₂ x) (hu₀ : DifferentiableAt ℝ u₀ x)
    (hu₁ : DifferentiableAt ℝ u₁ x) :
    Tendsto (fun ε : ℝ ↦ momentumFluxDivergence (ρ ε) (fun y ↦ ρ ε y • u ε y) x)
      (𝓝[≠] 0) (𝓝 (tensorDivergence ρ₀ u₀ x)) := by
  have h1 : ∀ ε, ρ ε = fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y := fun ε ↦ funext (hρ ε)
  have h2 : ∀ ε, (fun y ↦ ρ ε y • u ε y) = fun y ↦ (ρ₀ y + ε ^ 2 * ρ₂ y) • (u₀ y + ε • u₁ y) :=
    fun ε ↦ funext fun y ↦ by rw [hρ ε y, hu ε y]
  simp_rw [h2, h1]; exact tendsto_momentumFluxDivergence_add hρ₀_pos hρ₀ hρ₂ hu₀ hu₁

private lemma tendsto_gradient_isentropicPressure_of_dec {γ : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hρ₀_pos : 0 < ρ₀ x) (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) :
    Tendsto (fun ε : ℝ ↦ ∇ (fun y ↦ isentropicPressure γ (ρ ε y)) x)
      (𝓝[≠] 0) (𝓝 (∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x)) := by
  have hp : ∀ ε, (fun y ↦ isentropicPressure γ (ρ ε y)) =
      fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y) := fun ε ↦ funext fun y ↦ by rw [hρ ε y]
  simp_rw [hp]; exact tendsto_gradient_isentropicPressure_add_sq hρ₀_pos hρ₀ hρ₂

private lemma linearBalance_add_sq {ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) (ε : ℝ) :
    ∇ (ρ ε) x - (ρ ε x / ρeq x) • ∇ ρeq x =
      (∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x) + ε ^ 2 • (∇ ρ₂ x - (ρ₂ x / ρeq x) • ∇ ρeq x) := by
  have hgrad : ∇ (ρ ε) x = ∇ ρ₀ x + ε ^ 2 • ∇ ρ₂ x := by
    rw [show ρ ε = fun y ↦ ρ₀ y + ε ^ 2 * ρ₂ y from funext (hρ ε)]
    exact gradient_add_mul hρ₀ hρ₂ (ε ^ 2)
  rw [hgrad, hρ ε x, add_div, add_smul, mul_div_assoc, mul_smul]; module

private lemma tendsto_linearBalance_of_dec {ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) :
    Tendsto (fun ε : ℝ ↦ ∇ (ρ ε) x - (ρ ε x / ρeq x) • ∇ ρeq x)
      (𝓝[≠] 0) (𝓝 (∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x)) := by
  simp_rw [linearBalance_add_sq hρ hρ₀ hρ₂]
  simpa using (tendsto_const_nhds (x := ∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x)).add
    (tendsto_sq_zero.smul (tendsto_const_nhds (x := ∇ ρ₂ x - (ρ₂ x / ρeq x) • ∇ ρeq x)))

private lemma linearBalance_sub_div_sq {ε : ℝ} (hε : ε ≠ 0)
    (ρeq : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hρ : ∀ ε' y, ρ ε' y = ρ₀ y + ε' ^ 2 * ρ₂ y)
    (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) :
    (1 / ε ^ 2) • (∇ (ρ ε) x - (ρ ε x / ρeq x) • ∇ ρeq x) -
      (1 / ε ^ 2) • (∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x) =
    ∇ ρ₂ x - (ρ₂ x / ρeq x) • ∇ ρeq x := by
  rw [linearBalance_add_sq hρ hρ₀ hρ₂ ε, smul_add, add_sub_cancel_left, smul_smul,
    one_div_mul_cancel (pow_ne_zero 2 hε), one_smul]

private lemma phiGrad_sub_div_sq {ε : ℝ} (hε : ε ≠ 0) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hρ : ∀ ε' y, ρ ε' y = ρ₀ y + ε' ^ 2 * ρ₂ y) :
    (1 / ε ^ 2) • (ρ ε x • ∇ φ x) - (1 / ε ^ 2) • (ρ₀ x • ∇ φ x) = ρ₂ x • ∇ φ x := by
  rw [hρ ε x, add_smul, smul_add, add_sub_cancel_left, smul_smul (1 / ε ^ 2) (ε ^ 2 * ρ₂ x),
    ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hε), one_mul]

private lemma smul_dt_sum {α : Type*} {S : Finset α} (a b : ℝ) (c : α → ℝ)
    (f : α → EuclideanSpace ℝ (Fin d)) :
    a • (b • ∑ ℓ ∈ S, c ℓ • f ℓ) = b • ∑ ℓ ∈ S, c ℓ • (a • f ℓ) := by
  rw [smul_comm a b, Finset.smul_sum]
  exact congrArg (b • ·) (Finset.sum_congr rfl fun ℓ _ ↦ smul_comm a (c ℓ) (f ℓ))

private lemma explicitMomentumTendency_sub_leading {γ ε : ℝ} (hε : ε ≠ 0)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hdec : ∀ ε' y, ρ ε' y = ρ₀ y + ε' ^ 2 * ρ₂ y)
    (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) :
    explicitMomentumTendency γ ε φ ρeq (ρ ε) q x -
      (1 / ε ^ 2) • ((∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x + ρ₀ x • ∇ φ x) -
        (∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x)) =
    momentumFluxDivergence (ρ ε) q x +
      ((1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y)) x -
        ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x) + ρ₂ x • ∇ φ x) -
      (∇ ρ₂ x - (ρ₂ x / ρeq x) • ∇ ρeq x) := by
  have hp : (fun y ↦ isentropicPressure γ (ρ ε y)) =
      fun y ↦ isentropicPressure γ (ρ₀ y + ε ^ 2 * ρ₂ y) := funext fun y ↦ by rw [hdec ε y]
  rw [explicitMomentumTendency_def, hp, ← phiGrad_sub_div_sq hε φ ρ ρ₀ ρ₂ x hdec,
    ← linearBalance_sub_div_sq hε ρeq ρ ρ₀ ρ₂ x hdec hρ₀ hρ₂]
  simp only [smul_add, smul_sub]; abel

private lemma tendsto_explicitMomentumTendency_mul_sq {γ : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hu : ∀ ε y, u ε y = u₀ y + ε • u₁ y) (hρ₀_pos : 0 < ρ₀ x)
    (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x)
    (hu₀ : DifferentiableAt ℝ u₀ x) (hu₁ : DifferentiableAt ℝ u₁ x) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 • explicitMomentumTendency γ ε φ ρeq (ρ ε)
        (fun y ↦ ρ ε y • u ε y) x)
      (𝓝[≠] 0) (𝓝 ((∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x + ρ₀ x • ∇ φ x) -
        (∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x))) := by
  have hev : (fun ε : ℝ ↦ ε ^ 2 • explicitMomentumTendency γ ε φ ρeq (ρ ε)
        (fun y ↦ ρ ε y • u ε y) x) =ᶠ[𝓝[≠] 0]
      fun ε ↦ ε ^ 2 • momentumFluxDivergence (ρ ε) (fun y ↦ ρ ε y • u ε y) x +
        (∇ (fun y ↦ isentropicPressure γ (ρ ε y)) x + ρ ε x • ∇ φ x) -
        (∇ (ρ ε) x - (ρ ε x / ρeq x) • ∇ ρeq x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0
    rw [explicitMomentumTendency_def, smul_sub, smul_add, smul_smul (ε ^ 2),
      mul_one_div_cancel hε2, one_smul, smul_smul (ε ^ 2), mul_one_div_cancel hε2, one_smul]
  have h1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 • momentumFluxDivergence (ρ ε)
      (fun y ↦ ρ ε y • u ε y) x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_sq_zero.smul
      (tendsto_momentumFluxDivergence_of_dec hρ hu hρ₀_pos hρ₀ hρ₂ hu₀ hu₁)
  rw [tendsto_congr' hev]
  simpa using (h1.add ((tendsto_gradient_isentropicPressure_of_dec (γ := γ) hρ hρ₀_pos hρ₀
    hρ₂).add ((tendsto_rho_of_dec hρ x).smul (tendsto_const_nhds (x := ∇ φ x))))).sub
    (tendsto_linearBalance_of_dec (ρeq := ρeq) hρ hρ₀ hρ₂)

private lemma tendsto_stiffMomentumTendency_mul_sq {ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ∀ ε y, ρ ε y = ρ₀ y + ε ^ 2 * ρ₂ y)
    (hρ₀ : DifferentiableAt ℝ ρ₀ x) (hρ₂ : DifferentiableAt ℝ ρ₂ x) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 • stiffMomentumTendency ε ρeq (ρ ε) x)
      (𝓝[≠] 0) (𝓝 (∇ ρ₀ x - (ρ₀ x / ρeq x) • ∇ ρeq x)) := by
  have hev : (fun ε : ℝ ↦ ε ^ 2 • stiffMomentumTendency ε ρeq (ρ ε) x) =ᶠ[𝓝[≠] 0]
      fun ε ↦ ∇ (ρ ε) x - (ρ ε x / ρeq x) • ∇ ρeq x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    rw [stiffMomentumTendency_def, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hε0), one_smul]
  rw [tendsto_congr' hev]; exact tendsto_linearBalance_of_dec (ρeq := ρeq) hρ hρ₀ hρ₂

private lemma higherOrder_mom_cancel {T : IMEXButcherTableau (s + 1)} (k : Fin (s + 1)) (dt c : ℝ)
    (q qₙ : EuclideanSpace ℝ (Fin d)) (E E₀ E₂ I I₀ I₂ : Fin (s + 1) → EuclideanSpace ℝ (Fin d))
    (hq : q = qₙ - dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • E ℓ -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • I ℓ)
    (hE : ∀ ℓ, E ℓ - c • E₀ ℓ = E₂ ℓ) (hI : ∀ ℓ, I ℓ - c • I₀ ℓ = I₂ ℓ)
    (h0 : ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • E₀ ℓ +
      ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • I₀ ℓ = 0) :
    q - (qₙ - dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • E₂ ℓ -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • I₂ ℓ) = 0 := by
  have hz : ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • (dt • c • E₀ ℓ) +
      ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • (dt • c • I₀ ℓ) = 0 := by
    simpa only [smul_zero, smul_add, Finset.smul_sum, smul_comm c (T.explicit.matrix k _),
      smul_comm c (T.implicit.matrix k _), smul_comm dt (T.explicit.matrix k _),
      smul_comm dt (T.implicit.matrix k _)] using congrArg (dt • c • ·) h0
  have hid : (qₙ - dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • E ℓ -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • I ℓ) +
      (∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • (dt • c • E₀ ℓ) +
        ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • (dt • c • I₀ ℓ)) =
      qₙ - dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • E₂ ℓ -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ • I₂ ℓ := by
    simp only [Finset.smul_sum, smul_sub, ← hE, ← hI, Finset.sum_sub_distrib,
      smul_comm dt (T.explicit.matrix k _), smul_comm dt (T.implicit.matrix k _)]
    abel
  rw [hq, ← hid, hz, add_zero, sub_self]

/-- Pointwise asymptotic extraction for the first-order time semi-discrete scheme
(`IsFirstOrderTimeSemiDiscrete` $\to$ `IsFirstOrderAsymptoticLimit`) as $\varepsilon \to 0$
in $\mathcal{N}_{\neq 0}(0)$. -/
theorem firstOrder_asymptoticLimit_of_tendsto
    {γ dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hdec_ρₙ : ∀ ε y, ρₙ ε y = ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y)
    (hdec_uₙ : ∀ ε y, uₙ ε y = u₀ₙ y + ε • u₁ₙ y)
    (hdec_ρₙ₁ : ∀ ε y, ρₙ₁ ε y = ρ₀ₙ₁ y + ε ^ 2 * ρ₂ₙ₁ y)
    (hdec_uₙ₁ : ∀ ε y, uₙ₁ ε y = u₀ₙ₁ y + ε • u₁ₙ₁ y)
    (hρ₀ₙ_pos : 0 < ρ₀ₙ x)
    (hρ₀ₙ_diff : DifferentiableAt ℝ ρ₀ₙ x) (hρ₂ₙ_diff : DifferentiableAt ℝ ρ₂ₙ x)
    (hu₀ₙ_diff : DifferentiableAt ℝ u₀ₙ x) (hu₁ₙ_diff : DifferentiableAt ℝ u₁ₙ x)
    (hρ₀ₙ₁_diff : DifferentiableAt ℝ ρ₀ₙ₁ x) (hρ₂ₙ₁_diff : DifferentiableAt ℝ ρ₂ₙ₁ x)
    (hu₀ₙ₁_diff : DifferentiableAt ℝ u₀ₙ₁ x) (hu₁ₙ₁_diff : DifferentiableAt ℝ u₁ₙ₁ x)
    (hscheme : ∀ᶠ ε in 𝓝[≠] 0,
      IsFirstOrderTimeSemiDiscrete γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
        (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y) x) :
    IsFirstOrderAsymptoticLimit γ dt φ ρeq ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁ x := by
  have hmass_ev := hscheme.mono fun _ h ↦ (isFirstOrderTimeSemiDiscrete_iff.mp h).1
  have hmom_ev := hscheme.mono fun _ h ↦ (isFirstOrderTimeSemiDiscrete_iff.mp h).2
  have hqₙ_lim := tendsto_q_of_dec hdec_ρₙ hdec_uₙ x
  have hqₙ₁_lim := tendsto_q_of_dec hdec_ρₙ₁ hdec_uₙ₁ x
  have hflux_lim := tendsto_momentumFluxDivergence_of_dec hdec_ρₙ hdec_uₙ hρ₀ₙ_pos
    hρ₀ₙ_diff hρ₂ₙ_diff hu₀ₙ_diff hu₁ₙ_diff
  have h_oepsm2 : (∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x + ρ₀ₙ x • ∇ φ x) -
      (∇ ρ₀ₙ x - (ρ₀ₙ x / ρeq x) • ∇ ρeq x) + (∇ ρ₀ₙ₁ x - (ρ₀ₙ₁ x / ρeq x) • ∇ ρeq x) = 0 := by
    have hscaled_ev : (fun ε : ℝ ↦
        ε ^ 2 • ((1 / dt) • (ρₙ₁ ε x • uₙ₁ ε x - ρₙ ε x • uₙ ε x) +
          momentumFluxDivergence (ρₙ ε) (fun y ↦ ρₙ ε y • uₙ ε y) x) +
        (∇ (fun y ↦ isentropicPressure γ (ρₙ ε y)) x + ρₙ ε x • ∇ φ x) -
        (∇ (ρₙ ε) x - (ρₙ ε x / ρeq x) • ∇ ρeq x) +
        (∇ (ρₙ₁ ε) x - (ρₙ₁ ε x / ρeq x) • ∇ ρeq x)) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
      filter_upwards [hmom_ev, self_mem_nhdsWithin] with ε hε hε0
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0
      have hmul := congrArg (ε ^ 2 • ·) hε
      rwa [smul_zero, smul_add, smul_sub, smul_add, smul_smul (ε ^ 2), mul_one_div_cancel hε2,
        one_smul, smul_smul (ε ^ 2), mul_one_div_cancel hε2, one_smul,
        smul_smul (ε ^ 2), mul_one_div_cancel hε2, one_smul] at hmul
    have h1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 •
        ((1 / dt) • (ρₙ₁ ε x • uₙ₁ ε x - ρₙ ε x • uₙ ε x) +
          momentumFluxDivergence (ρₙ ε) (fun y ↦ ρₙ ε y • uₙ ε y) x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_sq_zero.smul
        (((hqₙ₁_lim.sub hqₙ_lim).const_smul (1 / dt)).add hflux_lim)
    have hconv := ((h1.add ((tendsto_gradient_isentropicPressure_of_dec (γ := γ) hdec_ρₙ
      hρ₀ₙ_pos hρ₀ₙ_diff hρ₂ₙ_diff).add
      ((tendsto_rho_of_dec hdec_ρₙ x).smul (tendsto_const_nhds (x := ∇ φ x))))).sub
      (tendsto_linearBalance_of_dec (ρeq := ρeq) hdec_ρₙ hρ₀ₙ_diff hρ₂ₙ_diff)).add
      (tendsto_linearBalance_of_dec (ρeq := ρeq) hdec_ρₙ₁ hρ₀ₙ₁_diff hρ₂ₙ₁_diff)
    rw [zero_add] at hconv
    exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr' (hscaled_ev.mono fun _ h ↦ h.symm))
  have h_mass : (ρ₀ₙ₁ x - ρ₀ₙ x) / dt + divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 :=
    tendsto_nhds_unique
      ((((tendsto_rho_of_dec hdec_ρₙ₁ x).sub (tendsto_rho_of_dec hdec_ρₙ x)).div_const dt).add
        (tendsto_divergence_of_dec hdec_ρₙ₁ hdec_uₙ₁
          hρ₀ₙ₁_diff hρ₂ₙ₁_diff hu₀ₙ₁_diff hu₁ₙ₁_diff))
      (tendsto_const_nhds.congr' (hmass_ev.mono fun _ h ↦ h.symm))
  have h_mom : (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) + tensorDivergence ρ₀ₙ u₀ₙ x +
      (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
      ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x + ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x = 0 := by
    have hrew : (fun ε : ℝ ↦
        (1 / dt) • (ρₙ₁ ε x • uₙ₁ ε x - ρₙ ε x • uₙ ε x) +
          momentumFluxDivergence (ρₙ ε) (fun y ↦ ρₙ ε y • uₙ ε y) x +
          ((1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y)) x -
            ∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x) + ρ₂ₙ x • ∇ φ x) -
          (∇ ρ₂ₙ x - (ρ₂ₙ x / ρeq x) • ∇ ρeq x) +
          (∇ ρ₂ₙ₁ x - (ρ₂ₙ₁ x / ρeq x) • ∇ ρeq x)) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
      filter_upwards [hmom_ev, self_mem_nhdsWithin] with ε hε hε0
      have h0 : (1 / ε ^ 2) • ((∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x + ρ₀ₙ x • ∇ φ x) -
          (∇ ρ₀ₙ x - (ρ₀ₙ x / ρeq x) • ∇ ρeq x) +
          (∇ ρ₀ₙ₁ x - (ρ₀ₙ₁ x / ρeq x) • ∇ ρeq x)) = 0 := by rw [h_oepsm2, smul_zero]
      have hp : (fun y ↦ isentropicPressure γ (ρₙ ε y)) =
          fun y ↦ isentropicPressure γ (ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y) :=
        funext fun y ↦ by rw [hdec_ρₙ ε y]
      rw [← sub_eq_zero.mpr (hε.trans h0.symm), ← hp,
        ← phiGrad_sub_div_sq hε0 φ ρₙ ρ₀ₙ ρ₂ₙ x hdec_ρₙ,
        ← linearBalance_sub_div_sq hε0 ρeq ρₙ ρ₀ₙ ρ₂ₙ x hdec_ρₙ hρ₀ₙ_diff hρ₂ₙ_diff,
        ← linearBalance_sub_div_sq hε0 ρeq ρₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ x hdec_ρₙ₁ hρ₀ₙ₁_diff hρ₂ₙ₁_diff]
      simp only [smul_add, smul_sub]; abel
    have hlim_all := ((((hqₙ₁_lim.sub hqₙ_lim).const_smul (1 / dt)).add hflux_lim).add
        ((tendsto_gradient_isentropicPressure_diff_div_sq (γ := γ) hρ₀ₙ_pos hρ₀ₙ_diff
          hρ₂ₙ_diff).add (tendsto_const_nhds (x := ρ₂ₙ x • ∇ φ x)))).sub
        (tendsto_const_nhds (x := ∇ ρ₂ₙ x - (ρ₂ₙ x / ρeq x) • ∇ ρeq x)) |>.add
        (tendsto_const_nhds (x := ∇ ρ₂ₙ₁ x - (ρ₂ₙ₁ x / ρeq x) • ∇ ρeq x))
    have hgrad_sub : (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) + tensorDivergence ρ₀ₙ u₀ₙ x +
          (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
          ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x + ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x =
        (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) + tensorDivergence ρ₀ₙ u₀ₙ x +
          (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
          (∇ ρ₂ₙ x - (ρ₂ₙ x / ρeq x) • ∇ ρeq x) + (∇ ρ₂ₙ₁ x - (ρ₂ₙ₁ x / ρeq x) • ∇ ρeq x) := by
      change _ - ∇ (ρ₂ₙ - ρ₂ₙ₁) x + _ = _
      rw [TauCeti.gradient_sub hρ₂ₙ_diff hρ₂ₙ₁_diff, sub_div, sub_smul]; abel
    rw [hgrad_sub]
    exact tendsto_nhds_unique hlim_all (tendsto_const_nhds.congr' (hrew.mono fun _ h ↦ h.symm))
  exact isFirstOrderAsymptoticLimit_iff.mpr ⟨h_oepsm2, h_mass, h_mom⟩

private lemma higherOrder_asymptotic_oepsm2 {T : IMEXButcherTableau (s + 1)} {γ dt : ℝ}
    (hdt : dt ≠ 0) {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ₙ ρ₂ₙ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {u₀ₙ u₁ₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρstg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ustg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg u₁stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdec_ρₙ : ∀ ε y, ρₙ ε y = ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y)
    (hdec_uₙ : ∀ ε y, uₙ ε y = u₀ₙ y + ε • u₁ₙ y)
    (hdec_ρstg : ∀ ε ℓ y, ρstg ε ℓ y = ρ₀stg ℓ y + ε ^ 2 * ρ₂stg ℓ y)
    (hdec_ustg : ∀ ε ℓ y, ustg ε ℓ y = u₀stg ℓ y + ε • u₁stg ℓ y)
    (hρ₀stg_pos : ∀ ℓ, 0 < ρ₀stg ℓ x) (hρ₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₀stg ℓ) x)
    (hρ₂stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₂stg ℓ) x)
    (hu₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₀stg ℓ) x)
    (hu₁stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₁stg ℓ) x)
    (hscheme : ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
      (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
      (ρstg ε) (fun ℓ y ↦ ρstg ε ℓ y • ustg ε ℓ y) x) :
    ∀ k : Fin (s + 1),
      ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ •
        ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
          (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) +
      ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) = 0 := by
  intro k
  let S : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ ε ^ 2 • (ρstg ε k x • ustg ε k x) -
    (ε ^ 2 • (ρₙ ε x • uₙ ε x) - dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ •
        (ε ^ 2 • explicitMomentumTendency γ ε φ ρeq (ρstg ε ℓ)
          (fun y ↦ ρstg ε ℓ y • ustg ε ℓ y) x) -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (ε ^ 2 • stiffMomentumTendency ε ρeq (ρstg ε ℓ) x))
  have hS_zero : S =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := hscheme.mono fun ε hε ↦ by
    have hmul := congrArg (ε ^ 2 • ·) ((isHigherOrderStageSystem_iff.mp hε).2.1 k)
    rw [smul_sub, smul_sub, smul_dt_sum, smul_dt_sum] at hmul; exact sub_eq_zero.mpr hmul
  have hlhs : Tendsto (fun ε : ℝ ↦ ε ^ 2 • (ρstg ε k x • ustg ε k x)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_sq_zero.smul
      (tendsto_q_of_dec (fun ε y ↦ hdec_ρstg ε k y) (fun ε y ↦ hdec_ustg ε k y) x)
  have hq0 : Tendsto (fun ε : ℝ ↦ ε ^ 2 • (ρₙ ε x • uₙ ε x)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_sq_zero.smul (tendsto_q_of_dec hdec_ρₙ hdec_uₙ x)
  have hsumE := tendsto_finset_sum_nhds (Finset.univ.filter (· < k)) fun ℓ _ ↦
    (tendsto_explicitMomentumTendency_mul_sq (γ := γ) (φ := φ) (ρeq := ρeq)
      (fun ε y ↦ hdec_ρstg ε ℓ y) (fun ε y ↦ hdec_ustg ε ℓ y) (hρ₀stg_pos ℓ)
      (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ) (hu₀stg_diff ℓ) (hu₁stg_diff ℓ)).const_smul
      (T.explicit.matrix k ℓ)
  have hsumI := tendsto_finset_sum_nhds (Finset.univ.filter (· ≤ k)) fun ℓ _ ↦
    (tendsto_stiffMomentumTendency_mul_sq (ρeq := ρeq) (fun ε y ↦ hdec_ρstg ε ℓ y)
      (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ)).const_smul (T.implicit.matrix k ℓ)
  have hS_lim : Tendsto S (𝓝[≠] 0) (𝓝 (dt •
      (∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ •
        ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
          (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) +
       ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)))) := by
    convert hlhs.sub ((hq0.sub (hsumE.const_smul dt)).sub (hsumI.const_smul dt)) using 2
    simp only [zero_sub, smul_add]; abel
  exact (smul_eq_zero.mp (tendsto_nhds_unique hS_lim
    (tendsto_const_nhds.congr' (hS_zero.mono fun _ h ↦ h.symm)))).resolve_left hdt

private lemma higherOrder_asymptotic_mass {T : IMEXButcherTableau (s + 1)} {γ dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ₙ ρ₂ₙ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {ρstg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ustg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg u₁stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdec_ρₙ : ∀ ε y, ρₙ ε y = ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y)
    (hdec_ρstg : ∀ ε ℓ y, ρstg ε ℓ y = ρ₀stg ℓ y + ε ^ 2 * ρ₂stg ℓ y)
    (hdec_ustg : ∀ ε ℓ y, ustg ε ℓ y = u₀stg ℓ y + ε • u₁stg ℓ y)
    (hρ₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₀stg ℓ) x)
    (hρ₂stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₂stg ℓ) x)
    (hu₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₀stg ℓ) x)
    (hu₁stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₁stg ℓ) x)
    (hscheme : ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
      (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
      (ρstg ε) (fun ℓ y ↦ ρstg ε ℓ y • ustg ε ℓ y) x) :
    ∀ k : Fin (s + 1), ρ₀stg k x = ρ₀ₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
      T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x := by
  intro k
  have hdiff_ev : (fun ε : ℝ ↦ ρstg ε k x - (ρₙ ε x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
      T.implicit.matrix k ℓ * divergence (fun y ↦ ρstg ε ℓ y • ustg ε ℓ y) x)) =ᶠ[𝓝[≠] 0]
      fun _ ↦ 0 :=
    hscheme.mono fun _ hε ↦ sub_eq_zero.mpr ((isHigherOrderStageSystem_iff.mp hε).1 k)
  have hsum := tendsto_finset_sum_nhds (Finset.univ.filter (· ≤ k)) fun ℓ _ ↦
    (tendsto_divergence_of_dec (fun ε y ↦ hdec_ρstg ε ℓ y) (fun ε y ↦ hdec_ustg ε ℓ y)
      (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ) (hu₀stg_diff ℓ) (hu₁stg_diff ℓ)).const_mul
      (T.implicit.matrix k ℓ)
  have hlim := (tendsto_rho_of_dec (fun ε y ↦ hdec_ρstg ε k y) x).sub
    ((tendsto_rho_of_dec hdec_ρₙ x).sub (hsum.const_mul dt))
  exact sub_eq_zero.mp
    (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hdiff_ev.mono fun _ h ↦ h.symm)))

private lemma higherOrder_asymptotic_mom {T : IMEXButcherTableau (s + 1)} {γ dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ₙ ρ₂ₙ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {u₀ₙ u₁ₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρstg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ustg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg u₁stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdec_ρₙ : ∀ ε y, ρₙ ε y = ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y)
    (hdec_uₙ : ∀ ε y, uₙ ε y = u₀ₙ y + ε • u₁ₙ y)
    (hdec_ρstg : ∀ ε ℓ y, ρstg ε ℓ y = ρ₀stg ℓ y + ε ^ 2 * ρ₂stg ℓ y)
    (hdec_ustg : ∀ ε ℓ y, ustg ε ℓ y = u₀stg ℓ y + ε • u₁stg ℓ y)
    (hρ₀stg_pos : ∀ ℓ, 0 < ρ₀stg ℓ x) (hρ₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₀stg ℓ) x)
    (hρ₂stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₂stg ℓ) x)
    (hu₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₀stg ℓ) x)
    (hu₁stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₁stg ℓ) x)
    (h_oepsm2 : ∀ k : Fin (s + 1),
      ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ •
        ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
          (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) +
      ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) = 0)
    (hscheme : ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
      (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
      (ρstg ε) (fun ℓ y ↦ ρstg ε ℓ y • ustg ε ℓ y) x) :
    ∀ k : Fin (s + 1), ρ₀stg k x • u₀stg k x = ρ₀ₙ x • u₀ₙ x -
      dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ •
        (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
          (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x + ρ₂stg ℓ x • ∇ φ x) -
          (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x) := by
  intro k
  let E_res : Fin (s + 1) → ℝ → EuclideanSpace ℝ (Fin d) := fun ℓ ε ↦
    momentumFluxDivergence (ρstg ε ℓ) (fun y ↦ ρstg ε ℓ y • ustg ε ℓ y) x +
      ((1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y + ε ^ 2 * ρ₂stg ℓ y)) x -
        ∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x) + ρ₂stg ℓ x • ∇ φ x) -
      (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)
  have hE_lim : ∀ ℓ, Tendsto (E_res ℓ) (𝓝[≠] 0) (𝓝 (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
      (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x + ρ₂stg ℓ x • ∇ φ x) -
      (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x))) := fun ℓ ↦
    ((tendsto_momentumFluxDivergence_of_dec (fun ε y ↦ hdec_ρstg ε ℓ y)
        (fun ε y ↦ hdec_ustg ε ℓ y) (hρ₀stg_pos ℓ) (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ)
        (hu₀stg_diff ℓ) (hu₁stg_diff ℓ)).add
      ((tendsto_gradient_isentropicPressure_diff_div_sq (γ := γ) (hρ₀stg_pos ℓ)
        (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ)).add (tendsto_const_nhds (x := ρ₂stg ℓ x • ∇ φ x)))).sub
      (tendsto_const_nhds (x := ∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x))
  have hrew : (fun ε : ℝ ↦ ρstg ε k x • ustg ε k x - (ρₙ ε x • uₙ ε x -
      dt • ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ • E_res ℓ ε -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x))) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
    filter_upwards [hscheme, self_mem_nhdsWithin] with ε hε hε0
    have hE_sub : ∀ ℓ, explicitMomentumTendency γ ε φ ρeq (ρstg ε ℓ)
          (fun y ↦ ρstg ε ℓ y • ustg ε ℓ y) x -
          (1 / ε ^ 2) • ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
            (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) = E_res ℓ ε := fun ℓ ↦
      explicitMomentumTendency_sub_leading hε0 φ ρeq (fun ε' ↦ ρstg ε' ℓ)
        (fun y ↦ ρstg ε ℓ y • ustg ε ℓ y) (ρ₀stg ℓ) (ρ₂stg ℓ) x
        (fun ε' y ↦ hdec_ρstg ε' ℓ y) (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ)
    have hI_sub : ∀ ℓ, stiffMomentumTendency ε ρeq (ρstg ε ℓ) x -
          (1 / ε ^ 2) • (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) =
          ∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x := fun ℓ ↦ by
      rw [stiffMomentumTendency_def]
      exact linearBalance_sub_div_sq hε0 ρeq (fun ε' ↦ ρstg ε' ℓ) (ρ₀stg ℓ) (ρ₂stg ℓ) x
        (fun ε' y ↦ hdec_ρstg ε' ℓ y) (hρ₀stg_diff ℓ) (hρ₂stg_diff ℓ)
    exact higherOrder_mom_cancel k dt (1 / ε ^ 2) (ρstg ε k x • ustg ε k x) (ρₙ ε x • uₙ ε x)
      (fun ℓ ↦ explicitMomentumTendency γ ε φ ρeq (ρstg ε ℓ) (fun y ↦ ρstg ε ℓ y • ustg ε ℓ y) x)
      (fun ℓ ↦ (∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
        (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x))
      (fun ℓ ↦ E_res ℓ ε) (fun ℓ ↦ stiffMomentumTendency ε ρeq (ρstg ε ℓ) x)
      (fun ℓ ↦ ∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)
      (fun ℓ ↦ ∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)
      ((isHigherOrderStageSystem_iff.mp hε).2.1 k) hE_sub hI_sub (h_oepsm2 k)
  have hsumE := tendsto_finset_sum_nhds (Finset.univ.filter (· < k))
    fun ℓ _ ↦ (hE_lim ℓ).const_smul (T.explicit.matrix k ℓ)
  have hlim := (tendsto_q_of_dec (fun ε y ↦ hdec_ρstg ε k y) (fun ε y ↦ hdec_ustg ε k y) x).sub
    (((tendsto_q_of_dec hdec_ρₙ hdec_uₙ x).sub (hsumE.const_smul dt)).sub
      (tendsto_const_nhds (x := dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k), T.implicit.matrix k ℓ •
        (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x))))
  exact sub_eq_zero.mp
    (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hrew.mono fun _ h ↦ h.symm)))

/-- Pointwise asymptotic extraction for the $(s + 1)$-stage IMEX-RK time semi-discrete scheme
(`IsHigherOrderStageSystem` $\to$ `IsHigherOrderAsymptoticStageLimit`) as $\varepsilon \to 0$
in $\mathcal{N}_{\neq 0}(0)$. -/
theorem higherOrder_asymptoticStageLimit_of_tendsto {T : IMEXButcherTableau (s + 1)}
    {γ dt : ℝ} (hdt : dt ≠ 0) {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρstg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ustg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg u₁stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdec_ρₙ : ∀ ε y, ρₙ ε y = ρ₀ₙ y + ε ^ 2 * ρ₂ₙ y)
    (hdec_uₙ : ∀ ε y, uₙ ε y = u₀ₙ y + ε • u₁ₙ y)
    (hdec_ρₙ₁ : ∀ ε y, ρₙ₁ ε y = ρ₀ₙ₁ y + ε ^ 2 * ρ₂ₙ₁ y)
    (hdec_uₙ₁ : ∀ ε y, uₙ₁ ε y = u₀ₙ₁ y + ε • u₁ₙ₁ y)
    (hdec_ρstg : ∀ ε ℓ y, ρstg ε ℓ y = ρ₀stg ℓ y + ε ^ 2 * ρ₂stg ℓ y)
    (hdec_ustg : ∀ ε ℓ y, ustg ε ℓ y = u₀stg ℓ y + ε • u₁stg ℓ y)
    (hρ₀stg_pos : ∀ ℓ, 0 < ρ₀stg ℓ x) (hρ₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₀stg ℓ) x)
    (hρ₂stg_diff : ∀ ℓ, DifferentiableAt ℝ (ρ₂stg ℓ) x)
    (hu₀stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₀stg ℓ) x)
    (hu₁stg_diff : ∀ ℓ, DifferentiableAt ℝ (u₁stg ℓ) x)
    (hscheme : ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
      (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
      (ρstg ε) (fun ℓ y ↦ ρstg ε ℓ y • ustg ε ℓ y) x) :
    IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
      ρ₀stg ρ₂stg u₀stg x := by
  have h_oepsm2 := higherOrder_asymptotic_oepsm2 hdt hdec_ρₙ hdec_uₙ hdec_ρstg hdec_ustg
    hρ₀stg_pos hρ₀stg_diff hρ₂stg_diff hu₀stg_diff hu₁stg_diff hscheme
  have h_mass := higherOrder_asymptotic_mass hdec_ρₙ hdec_ρstg hdec_ustg
    hρ₀stg_diff hρ₂stg_diff hu₀stg_diff hu₁stg_diff hscheme
  have h_mom := higherOrder_asymptotic_mom hdec_ρₙ hdec_uₙ hdec_ρstg hdec_ustg
    hρ₀stg_pos hρ₀stg_diff hρ₂stg_diff hu₀stg_diff hu₁stg_diff h_oepsm2 hscheme
  have h_rho0_last : ρ₀ₙ₁ x = ρ₀stg (Fin.last s) x := by
    have hev := hscheme.mono fun _ hε ↦ sub_eq_zero.mpr (isHigherOrderStageSystem_iff.mp hε).2.2.1
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((tendsto_rho_of_dec hdec_ρₙ₁ x).sub (tendsto_rho_of_dec (fun ε y ↦ hdec_ρstg ε _ y) x))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)))
  have h_rho2_last : ρ₂ₙ₁ x = ρ₂stg (Fin.last s) x := by
    obtain ⟨ε, hε, hε0⟩ := (hscheme.and self_mem_nhdsWithin).exists
    have hlast := (isHigherOrderStageSystem_iff.mp hε).2.2.1
    rw [hdec_ρₙ₁ ε x, hdec_ρstg ε (Fin.last s) x, h_rho0_last] at hlast
    exact mul_left_cancel₀ (pow_ne_zero 2 hε0) (add_left_cancel hlast)
  have h_u0_last : u₀ₙ₁ x = u₀stg (Fin.last s) x := by
    have hev := hscheme.mono fun _ hε ↦ sub_eq_zero.mpr (isHigherOrderStageSystem_iff.mp hε).2.2.2
    have hq_eq : ρ₀ₙ₁ x • u₀ₙ₁ x = ρ₀stg (Fin.last s) x • u₀stg (Fin.last s) x :=
      sub_eq_zero.mp (tendsto_nhds_unique ((tendsto_q_of_dec hdec_ρₙ₁ hdec_uₙ₁ x).sub
        (tendsto_q_of_dec (fun ε y ↦ hdec_ρstg ε (Fin.last s) y)
          (fun ε y ↦ hdec_ustg ε (Fin.last s) y) x))
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)))
    rw [h_rho0_last] at hq_eq
    have hinv := congrArg ((ρ₀stg (Fin.last s) x)⁻¹ • ·) hq_eq
    have hne := (hρ₀stg_pos (Fin.last s)).ne'
    rwa [inv_smul_smul₀ hne, inv_smul_smul₀ hne] at hinv
  exact isHigherOrderAsymptoticStageLimit_iff.mpr
    ⟨h_oepsm2, h_mass, h_mom, h_rho0_last, h_rho2_last, h_u0_last⟩

end AsymptoticExtraction

section EndToEndAP

variable {d s : ℕ}

/-- End-to-end weak asymptotic consistency directly from the first-order time semi-discrete
scheme (`IsFirstOrderTimeSemiDiscrete`) as $\varepsilon \to 0$. -/
theorem firstOrder_weak_asymptotic_consistency_of_scheme
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a b : Fin (d + 1) → ℝ} (hlt : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    (hΩU : WithLp.toLp 2 '' Set.Icc a b ⊆ U)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared U ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, 0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq (WithLp.toLp 2 '' Set.Icc a b))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₂ₙ_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρ₂ₙ x)
    (hu₀ₙ_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ u₀ₙ x)
    (hu₁ₙ_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ u₁ₙ x)
    (hρ₀ₙ₁_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρ₀ₙ₁ x)
    (hρ₂ₙ₁_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρ₂ₙ₁ x)
    (hu₀ₙ₁_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ u₀ₙ₁ x)
    (hu₁ₙ₁_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ u₁ₙ₁ x)
    (hq_c1 : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      ContDiffAt ℝ 1 (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x)
    (hbc :
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hscheme : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ∀ᶠ ε in 𝓝[≠] 0,
      IsFirstOrderTimeSemiDiscrete γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
        (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y) x) :
    (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ρ₀ₙ₁ x = ρeq x) ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0) ∧
    IsWellPrepared (WithLp.toLp 2 '' Set.Icc a b) ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) +
        tensorDivergence ρ₀ₙ u₀ₙ x +
        (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
        ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x +
        ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x = 0) := by
  refine firstOrder_weak_asymptotic_consistency hdt hlt hU hΩU hwp_n hdec_rho hdec_u
    hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀ₙ₁_diff hq_c1 hbc fun x hx ↦ ?_
  have hρ₀ₙ_pos : 0 < ρ₀ₙ x := by rw [hwp_n.2.2.1 x (hΩU hx)]; exact hρeq_pos x hx
  have hρ₀ₙ_diff : DifferentiableAt ℝ ρ₀ₙ x :=
    (hρeq_diff x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds (hΩU hx)) hwp_n.2.2.1)
  exact firstOrder_asymptoticLimit_of_tendsto hwp_n.1 hwp_n.2.1 hdec_rho hdec_u
    hρ₀ₙ_pos hρ₀ₙ_diff (hρ₂ₙ_diff x hx)
    (hu₀ₙ_diff x hx) (hu₁ₙ_diff x hx) (hρ₀ₙ₁_diff x hx) (hρ₂ₙ₁_diff x hx)
    (hu₀ₙ₁_diff x hx) (hu₁ₙ₁_diff x hx) (hscheme x hx)

/-- End-to-end weak asymptotic consistency directly from the higher-order Type-A DIRK-GSA
time semi-discrete scheme (`IsHigherOrderStageSystem`) as $\varepsilon \to 0$. -/
theorem higherOrder_weak_asymptotic_consistency_of_scheme
    {T : IMEXButcherTableau (s + 1)} (hdirk : T.IsDIRKExplicit) (htypeA : IsTypeAIMEX T)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρstg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ustg : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg u₁stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hdec_ρstg : ∀ ε k x, ρstg ε k x = ρ₀stg k x + ε ^ 2 * ρ₂stg k x)
    (hdec_ustg : ∀ ε k x, ustg ε k x = u₀stg k x + ε • u₁stg k x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀stg_pos : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      0 < ρ₀stg k x)
    (hρ₀stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₀stg k) x)
    (hρ₂stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₂stg k) x)
    (hu₀stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₀stg k) x)
    (hu₁stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₁stg k) x)
    (hq_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg k y • u₀stg k y) x)
    (hbc : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hscheme : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
        (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
        (ρstg ε) (fun k y ↦ ρstg ε k y • ustg ε k y) x) :
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      ρ₀ₙ₁ x • u₀ₙ₁ x = ρ₀ₙ x • u₀ₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last s),
          T.explicit.matrix (Fin.last s) ℓ •
            (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
              (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                ρ₂stg ℓ x • ∇ φ x) -
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last s),
          T.implicit.matrix (Fin.last s) ℓ •
            (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) :=
  higherOrder_weak_asymptotic_consistency hdirk htypeA hdt ha'a hlt hbb' hwp_n
    hdec_rho hdec_u hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀stg_diff hq_c1 hbc
    fun x hx ↦ higherOrder_asymptoticStageLimit_of_tendsto hdt hwp_n.1 hwp_n.2.1 hdec_rho
      hdec_u hdec_ρstg hdec_ustg (fun ℓ ↦ hρ₀stg_pos ℓ x hx) (fun ℓ ↦ hρ₀stg_diff ℓ x hx)
      (fun ℓ ↦ hρ₂stg_diff ℓ x hx) (fun ℓ ↦ hu₀stg_diff ℓ x hx)
      (fun ℓ ↦ hu₁stg_diff ℓ x hx) (hscheme x hx)

/-- End-to-end weak asymptotic consistency directly from the higher-order Type-CK DIRK-GSA
time semi-discrete scheme (`IsHigherOrderStageSystem`) as $\varepsilon \to 0$. -/
theorem higherOrder_weak_asymptotic_consistency_of_typeCK_scheme
    {T : IMEXButcherTableau (s + 2)} (hdirk : T.IsDIRKExplicit) (htypeCK : IsTypeCKIMEX T)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρstg : ℝ → Fin (s + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ustg : ℝ → Fin (s + 2) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg u₁stg : Fin (s + 2) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hdec_ρstg : ∀ ε k x, ρstg ε k x = ρ₀stg k x + ε ^ 2 * ρ₂stg k x)
    (hdec_ustg : ∀ ε k x, ustg ε k x = u₀stg k x + ε • u₁stg k x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀stg_pos : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      0 < ρ₀stg k x)
    (hρ₀stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₀stg k) x)
    (hρ₂stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₂stg k) x)
    (hu₀stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₀stg k) x)
    (hu₁stg_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₁stg k) x)
    (hq_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg k y • u₀stg k y) x)
    (hbc : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hscheme : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
        (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
        (ρstg ε) (fun k y ↦ ρstg ε k y • ustg ε k y) x) :
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      ρ₀ₙ₁ x • u₀ₙ₁ x = ρ₀ₙ x • u₀ₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last (s + 1)),
          T.explicit.matrix (Fin.last (s + 1)) ℓ •
            (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
              (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                ρ₂stg ℓ x • ∇ φ x) -
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last (s + 1)),
          T.implicit.matrix (Fin.last (s + 1)) ℓ •
            (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) :=
  higherOrder_weak_asymptotic_consistency_of_typeCK hdirk htypeCK hdt ha'a hlt hbb'
    hwp_n hdec_rho hdec_u hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hρ₀stg_diff hq_c1 hbc
    fun x hx ↦ higherOrder_asymptoticStageLimit_of_tendsto hdt hwp_n.1 hwp_n.2.1 hdec_rho
      hdec_u hdec_ρstg hdec_ustg (fun ℓ ↦ hρ₀stg_pos ℓ x hx) (fun ℓ ↦ hρ₀stg_diff ℓ x hx)
      (fun ℓ ↦ hρ₂stg_diff ℓ x hx) (fun ℓ ↦ hu₀stg_diff ℓ x hx)
      (fun ℓ ↦ hu₁stg_diff ℓ x hx) (hscheme x hx)

/-- End-to-end two-step strong asymptotic consistency directly from the higher-order Type-A
DIRK-GSA time semi-discrete scheme (`IsHigherOrderStageSystem`) starting from ill-prepared initial
data (`IsIllPrepared`) with matching total leading mass. -/
theorem higherOrder_strong_asymptotic_consistency_two_steps_of_scheme
    {T : IMEXButcherTableau (s + 1)} (hdirk : T.IsDIRKExplicit) (htypeA : IsTypeAIMEX T)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ ρₙ₂ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ uₙ₂ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ ρ₀ₙ₂ ρ₂ₙ₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ u₀ₙ₂ u₁ₙ₂ :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρstg₁ ρstg₂ : ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ustg₁ ustg₂ :
      ℝ → Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg₁ ρ₂stg₁ ρ₀stg₂ ρ₂stg₂ : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg₁ u₁stg₁ u₀stg₂ u₁stg₂ :
      Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hill_n : IsIllPrepared a b ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho₁ : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u₁ : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hdec_rho₂ : ∀ ε x, ρₙ₂ ε x = ρ₀ₙ₂ x + ε ^ 2 * ρ₂ₙ₂ x)
    (hdec_u₂ : ∀ ε x, uₙ₂ ε x = u₀ₙ₂ x + ε • u₁ₙ₂ x)
    (hdec_ρstg₁ : ∀ ε k x, ρstg₁ ε k x = ρ₀stg₁ k x + ε ^ 2 * ρ₂stg₁ k x)
    (hdec_ustg₁ : ∀ ε k x, ustg₁ ε k x = u₀stg₁ k x + ε • u₁stg₁ k x)
    (hdec_ρstg₂ : ∀ ε k x, ρstg₂ ε k x = ρ₀stg₂ k x + ε ^ 2 * ρ₂stg₂ k x)
    (hdec_ustg₂ : ∀ ε k x, ustg₂ ε k x = u₀stg₂ k x + ε • u₁stg₂ k x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hmass_init :
      (∫ x in Set.Icc a b, ρ₀ₙ (WithLp.toLp 2 x)) =
      (∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x)))
    (hρ₀stg₁_pos : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      0 < ρ₀stg₁ k x)
    (hρ₀stg₂_pos : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      0 < ρ₀stg₂ k x)
    (hρ₀stg₁_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₀stg₁ k) x)
    (hρ₂stg₁_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₂stg₁ k) x)
    (hu₀stg₁_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₀stg₁ k) x)
    (hu₁stg₁_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₁stg₁ k) x)
    (hρ₀stg₂_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₀stg₂ k) x)
    (hρ₂stg₂_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (ρ₂stg₂ k) x)
    (hu₀stg₂_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₀stg₂ k) x)
    (hu₁stg₂_diff : ∀ k x, x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
      DifferentiableAt ℝ (u₁stg₂ k) x)
    (hq₁_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg₁ k y • u₀stg₁ k y) x)
    (hq₂_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg₂ k y • u₀stg₂ k y) x)
    (hbc₁ : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₁ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hbc₂ : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg₂ k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hscheme₁ : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
        (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y)
        (ρstg₁ ε) (fun k y ↦ ρstg₁ ε k y • ustg₁ ε k y) x)
    (hscheme₂ : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      ∀ᶠ ε in 𝓝[≠] 0, IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ₁ ε) (ρₙ₂ ε)
        (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y) (fun y ↦ ρₙ₂ ε y • uₙ₂ ε y)
        (ρstg₂ ε) (fun k y ↦ ρstg₂ ε k y • ustg₂ ε k y) x) :
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)), ρ₀ₙ₁ x = ρeq x) ∧
    IsWellPrepared (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)))
      ρeq ρₙ₂ uₙ₂ ρ₀ₙ₂ ρ₂ₙ₂ u₀ₙ₂ u₁ₙ₂ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      divergence (fun y ↦ ρ₀ₙ₂ y • u₀ₙ₂ y) x = 0 ∧
      ρ₀ₙ₂ x • u₀ₙ₂ x = ρ₀ₙ₁ x • u₀ₙ₁ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < Fin.last s),
          T.explicit.matrix (Fin.last s) ℓ •
            (tensorDivergence (ρ₀stg₂ ℓ) (u₀stg₂ ℓ) x +
              (∇ (fun y ↦ ρ₂stg₂ ℓ y * isentropicPressureDeriv γ (ρ₀stg₂ ℓ y)) x +
                ρ₂stg₂ ℓ x • ∇ φ x) -
              (∇ (ρ₂stg₂ ℓ) x - (ρ₂stg₂ ℓ x / ρeq x) • ∇ ρeq x)) -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ Fin.last s),
          T.implicit.matrix (Fin.last s) ℓ •
            (∇ (ρ₂stg₂ ℓ) x - (ρ₂stg₂ ℓ x / ρeq x) • ∇ ρeq x)) :=
  higherOrder_strong_asymptotic_consistency_two_steps hdirk htypeA hdt ha'a hlt hbb'
    hill_n hdec_rho₂ hdec_u₂ hρeq_pos hρeq_cont hρeq_diff hρeq_hb hρeq_lhb hmass_init
    hρ₀stg₁_diff hρ₀stg₂_diff hq₁_c1 hq₂_c1 hbc₁ hbc₂
    (fun x hx ↦ higherOrder_asymptoticStageLimit_of_tendsto hdt hill_n.1 hill_n.2.1
      hdec_rho₁ hdec_u₁ hdec_ρstg₁ hdec_ustg₁ (fun ℓ ↦ hρ₀stg₁_pos ℓ x hx)
      (fun ℓ ↦ hρ₀stg₁_diff ℓ x hx) (fun ℓ ↦ hρ₂stg₁_diff ℓ x hx)
      (fun ℓ ↦ hu₀stg₁_diff ℓ x hx) (fun ℓ ↦ hu₁stg₁_diff ℓ x hx) (hscheme₁ x hx))
    (fun x hx ↦ higherOrder_asymptoticStageLimit_of_tendsto hdt hdec_rho₁ hdec_u₁
      hdec_rho₂ hdec_u₂ hdec_ρstg₂ hdec_ustg₂ (fun ℓ ↦ hρ₀stg₂_pos ℓ x hx)
      (fun ℓ ↦ hρ₀stg₂_diff ℓ x hx) (fun ℓ ↦ hρ₂stg₂_diff ℓ x hx)
      (fun ℓ ↦ hu₀stg₂_diff ℓ x hx) (fun ℓ ↦ hu₁stg₂_diff ℓ x hx) (hscheme₂ x hx))

end EndToEndAP

section MassNormalizationCounterexample

/-- Section 3.3 counterexample (`ex_article.tex:566–594`): without total leading mass matching
$\int_\Omega \rho^n_{(0)} = \int_\Omega \rho_{\mathrm{eq}}$, even a Type-A DIRK-GSA scheme
(`dpA121Tableau 1`) starting from ill-prepared data (`IsIllPrepared`) and satisfying both the
$\varepsilon$-dependent stage equations (`IsHigherOrderStageSystem` for all $\varepsilon \neq 0$)
and the zero-Mach limit equations (`IsHigherOrderAsymptoticStageLimit`) with periodic and no-flux
boundary conditions need not become well-prepared after one or two time steps. -/
theorem strong_asymptotic_consistency_requires_mass_normalization :
    let T : IMEXButcherTableau 2 := dpA121Tableau 1
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let a' : Fin 1 → ℝ := fun _ ↦ -1
    let b' : Fin 1 → ℝ := fun _ ↦ 2
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 '' Set.Icc a b
    let γ : ℝ := 2
    let dt : ℝ := 1
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let ρeq : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let ρ₀ₙ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 2
    let ρ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let u₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ρₙ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 2
    let ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 2
    let ρₙ₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 2
    let ufn : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let ρstg : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 2
    let ρ₂stg : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let ustg : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    T.IsDIRKExplicit ∧ T.IsStifflyAccurate ∧ IsTypeAIMEX T ∧
    (∀ i, a' i < a i ∧ a i < b i ∧ b i < b' i) ∧
    (∀ x ∈ U, 0 < ρeq x ∧ IsHydrostaticBalance γ φ ρeq x ∧
      IsLinearHydrostaticBalance ρeq ρeq x) ∧
    IsIllPrepared a b ρₙ ufn ρ₀ₙ ρ₂ u₀ u₀ ∧
    (∀ ε : ℝ, ε ≠ 0 → ∀ x ∈ U,
      IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ ε) (ρₙ₁ ε)
        (fun y ↦ ρₙ ε y • ufn ε y) (fun y ↦ ρₙ₁ ε y • ufn ε y)
        (fun k y ↦ ρstg k y) (fun k y ↦ ρstg k y • ustg k y) x ∧
      IsHigherOrderStageSystem T γ ε dt φ ρeq (ρₙ₁ ε) (ρₙ₂ ε)
        (fun y ↦ ρₙ₁ ε y • ufn ε y) (fun y ↦ ρₙ₂ ε y • ufn ε y)
        (fun k y ↦ ρstg k y) (fun k y ↦ ρstg k y • ustg k y) x) ∧
    (∀ x ∈ U,
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ ρ₂ u₀ u₀ ρstg ρ₂stg ustg x ∧
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ ρ₂ u₀ u₀ ρstg ρ₂stg ustg x) ∧
    (∀ k : Fin 2, ∀ (i : Fin 1) (y : Fin 0 → ℝ),
      ((ρstg k (WithLp.toLp 2 (Fin.insertNth i (b i) y)) •
        ustg k (WithLp.toLp 2 (Fin.insertNth i (b i) y))).ofLp i =
        (ρstg k (WithLp.toLp 2 (Fin.insertNth i (a i) y)) •
          ustg k (WithLp.toLp 2 (Fin.insertNth i (a i) y))).ofLp i) ∧
      ((ρstg k (WithLp.toLp 2 (Fin.insertNth i (b i) y)) •
        ustg k (WithLp.toLp 2 (Fin.insertNth i (b i) y))).ofLp i = 0 ∧
      (ρstg k (WithLp.toLp 2 (Fin.insertNth i (a i) y)) •
        ustg k (WithLp.toLp 2 (Fin.insertNth i (a i) y))).ofLp i = 0)) ∧
    ¬ IsWellPrepared Ω ρeq ρₙ₁ ufn ρ₀ₙ ρ₂ u₀ u₀ ∧
    ¬ IsWellPrepared Ω ρeq ρₙ₂ ufn ρ₀ₙ ρ₂ u₀ u₀ ∧
    ¬ IsWellPrepared U ρeq ρₙ₁ ufn ρ₀ₙ ρ₂ u₀ u₀ ∧
    ¬ IsWellPrepared U ρeq ρₙ₂ ufn ρ₀ₙ ρ₂ u₀ u₀ := by
  dsimp only
  have hprop := dpA121Tableau_properties (by norm_num : (1 : ℝ) ≠ 0)
  have htdiv0 : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)), tensorDivergence
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x = 0 :=
    fun c x ↦ by ext i; simp [tensorDivergence_apply]
  have hmflux0 : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)), momentumFluxDivergence
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x = 0 :=
    fun c x ↦ by
      ext i; have h0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext j; simp
      simp [momentumFluxDivergence_apply, h0]
  have hill : IsIllPrepared (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ _ ↦ (2 : ℝ))
      (fun _ _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    refine ⟨fun _ _ ↦ by ring, fun _ _ ↦ by simp, memLp_const (2 : ℝ), by simp⟩
  have hnot : ∀ S : Set (EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 (fun _ ↦ (0 : ℝ)) ∈ S →
      ¬ IsWellPrepared S (fun _ ↦ 1) (fun _ _ ↦ 2) (fun _ _ ↦ 0) (fun _ ↦ 2)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := fun S hS hwp ↦ by
    have h0 := hwp.2.2.1 _ hS; norm_num at h0
  have hnot_omega := hnot (WithLp.toLp 2 '' Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))
    ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
  have hnot_u := hnot (WithLp.toLp 2 '' Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (-1 : ℝ) 2)
    ⟨fun _ ↦ 0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  have hstep : ∀ ε : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      IsHigherOrderStageSystem (dpA121Tableau 1) 2 ε 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)
        (fun _ ↦ 2) (fun y ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)))
        (fun y ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))) (fun _ _ ↦ 2)
        (fun _ y ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))) x := fun ε x ↦ by
    rw [isHigherOrderStageSystem_iff]
    refine ⟨fun k ↦ by simp, fun k ↦ ?_, rfl, rfl⟩
    simp [explicitMomentumTendency_def, stiffMomentumTendency_def, hmflux0]
  have hlim : ∀ x : EuclideanSpace ℝ (Fin 1),
      IsHigherOrderAsymptoticStageLimit (dpA121Tableau 1) 2 1 (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x := fun x ↦ by
    rw [isHigherOrderAsymptoticStageLimit_iff]
    refine ⟨fun k ↦ by simp, fun k ↦ by simp, fun k ↦ ?_, rfl, rfl, rfl⟩
    simp [htdiv0, gradient]
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.2, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
    fun x _ ↦ ⟨zero_lt_one, by simp [isHydrostaticBalance_iff],
      by simp [isLinearHydrostaticBalance_iff]⟩,
    hill, fun ε _ x _ ↦ ⟨hstep ε x, hstep ε x⟩, fun x _ ↦ ⟨hlim x, hlim x⟩,
    fun k i y ↦ by simp, hnot_omega, hnot_omega, hnot_u, hnot_u⟩

end MassNormalizationCounterexample

end

end Papers.arxiv_2604_11573
