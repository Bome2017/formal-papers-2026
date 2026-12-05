module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Ilin, Jingwei Hu, "A Neural
   Score-Based Particle Method for the Vlasov-Maxwell-Landau System", arXiv:2603.25832 (v1),
   https://arxiv.org/abs/2603.25832v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_25832.Kernels
public import Papers.arxiv_2603_25832.TorusCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 3D Maxwellian Distributions, Landau Collision Operator, and VML Kinetic Uniformity

Analytical foundations and steady-state characterization Steps 1--3 for the three-dimensional
Vlasov--Maxwell--Landau (VML) and Vlasov--Poisson--Landau (VPL) systems on
$\mathbb{T}^3 \times \mathbb{R}^3$ (`UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3)`):

1. **Three-dimensional Maxwellians and Gaussian moments**: definition of
   $$M_{\rho, u, T}(v) = \frac{\rho}{(2\pi T)^{3/2}} \exp\!\left(-\frac{\|v - u\|^2}{2T}\right),$$
   strict positivity, smoothness, mass $\int_{\mathbb{R}^3} M\,dv = \rho$, momentum
   $\int_{\mathbb{R}^3} v M\,dv = \rho u$, second moment
   $\int_{\mathbb{R}^3} \|v\|^2 M\,dv = \rho (3T + \|u\|^2)$, finite Boltzmann entropy
   $M \log M \in L^1(\mathbb{R}^3)$, and exponential-quadratic characterization.
2. **Macroscopic fluid moments and energies**: charge density $\rho(x)$, current density $J(x)$,
   kinetic energy $\mathcal{E}_K$, VML total energy $\mathcal{E}_{\mathrm{VML}}$, and VPL total
   energy $\mathcal{E}_{\mathrm{VPL}}$.
3. **Velocity calculus and Landau collision operator $Q[f, f]$**: velocity gradient $\nabla_v$,
   divergence $\nabla_v \cdot$, score $s(x, v) = \nabla_v \log f(x, v)$, collision flux, vanishing
   $Q[M, M] = 0$ on local Maxwellians, and the H-theorem null-space characterization forcing any
   zero-dissipation distribution to be a local Maxwellian.
4. **Steady-state VML and VPL systems (Steps 1--3)**: stationary PDE predicates
   `IsSteadyVMLSolution` and `IsSteadyVPLSolution`, vanishing of spatial entropy production
   $\int_{\mathbb{R}^3} Q[f, f] \log f\,dv = 0$, polynomial matching in $v$, constancy of
   temperature $T_\infty$ and bulk velocity $u_\infty$, and the force-balance equation
   $\nabla_x \log \rho = T_\infty^{-1}(E + u_\infty \times B)$.

## Main declarations

- **Maxwellians & moments**: `maxwellian3D`, `maxwellian3D_def`, `maxwellian3D_pos`,
  `contDiff_maxwellian3D`, `differentiable_maxwellian3D`, `integrable_maxwellian3D`,
  `integral_maxwellian3D`, `integrable_smul_maxwellian3D`, `integral_smul_maxwellian3D`,
  `integrable_norm_sq_mul_maxwellian3D`, `integral_norm_sq_mul_maxwellian3D`,
  `integrable_maxwellian3D_mul_log`, `eq_maxwellian3D_of_log_eq_quadratic_coeffs`,
  `eq_maxwellian3D_of_log_eq_quadratic`.
- **Fluid moments & Landau operator**: `macroDensity`, `macroCurrent`, `kineticEnergy`,
  `vmlTotalEnergy`, `vplTotalEnergy`, `macroDensity_maxwellian3D`, `macroCurrent_maxwellian3D`,
  `kineticEnergy_maxwellian3D`, `velPartial`, `velGrad`, `velDiv`, `landauScore`, `landauFlux`,
  `landauOperator`, `velGrad_maxwellian3D`, `landauOperator_maxwellian3D`,
  `landauOperator_eq_zero_of_slice_maxwellian3D`, `isLocalMaxwellian_of_landauDissipation_zero`.
- **Steady-state uniformity**: `IsSteadyVMLSolution`, `IsSteadyVPLSolution`,
  `vml_steady_entropy_dissipation_eq_zero`, `vpl_steady_entropy_dissipation_eq_zero`,
  `vml_steady_local_maxwellian_uniform`, `vpl_steady_local_maxwellian_uniform`.

## Source correspondence

- Reference: V. Ilin and J. Hu, `arXiv:2603.25832v1`, `sections/background-method.tex` and
  `sections/appendix-proofs.tex`.
- `\eqref{eq:vlasov}`--`\eqref{eq:maxwell_full}`, `\eqref{eq:vpl_1}`--`\eqref{eq:vpl_2}`:
  `macroDensity`, `macroCurrent`, `IsSteadyVMLSolution`, `IsSteadyVPLSolution`.
- `\eqref{eq:landau}`, `\eqref{eq:landau_score1}`: `velPartial`, `velGrad`, `velDiv`,
  `landauScore`, `landauFlux`, `landauOperator`.
- `\eqref{eq:equilibrium}`, `\eqref{eq:T_infty_statement}`, `\eqref{eq:equilibrium_vpl}`,
  `\eqref{eq:u_T_vpl_statement}`: `maxwellian3D`, `kineticEnergy`, `vmlTotalEnergy`,
  `vplTotalEnergy`, and Gaussian moment theorems.
- `\eqref{eq:steady_vlasov}`--`\eqref{eq:force_balance}`, `\eqref{eq:force_balance_vpl}`:
  `vml_steady_entropy_dissipation_eq_zero`, `vpl_steady_entropy_dissipation_eq_zero`,
  `vml_steady_local_maxwellian_uniform`, `vpl_steady_local_maxwellian_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_25832

/-! ### Section 1: 3D Maxwellian Distribution, Gaussian Moments, and Entropy -/

section Maxwellian3D

/-- Three-dimensional Maxwellian velocity distribution on $\mathbb{R}^3$ with macroscopic density
$\rho$, bulk drift velocity $u \in \mathbb{R}^3$, and temperature $T$:
$$M_{\rho, u, T}(v) = \frac{\rho}{(2\pi T)^{3/2}} \exp\!\left(-\frac{\|v - u\|^2}{2T}\right).$$ -/
noncomputable def maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)) * Real.exp (- ‖v - u‖ ^ 2 / (2 * T))

/-- Definitional unfolding of `maxwellian3D`. -/
lemma maxwellian3D_def (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellian3D ρ u T v =
      (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)) * Real.exp (- ‖v - u‖ ^ 2 / (2 * T)) := rfl

/-- Strict positivity of `maxwellian3D ρ u T v` whenever $\rho > 0$ and $T > 0$. -/
lemma maxwellian3D_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u v : EuclideanSpace ℝ (Fin 3)) :
    0 < maxwellian3D ρ u T v := by
  rw [maxwellian3D_def]
  exact mul_pos (div_pos hρ (Real.rpow_pos_of_pos (mul_pos (by positivity) hT) _)) (Real.exp_pos _)

private lemma norm_sq_eq_sum_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Smoothness ($C^\infty$) of `maxwellian3D ρ u T` as a function of velocity
$v \in \mathbb{R}^3$. -/
lemma contDiff_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    ContDiff ℝ ⊤ (maxwellian3D ρ u T) := by
  have heq : maxwellian3D ρ u T = fun v ↦ (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)) *
      Real.exp (-(((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) + (v 2 - u 2) ^ 2) / (2 * T)) := by
    ext v; rw [maxwellian3D_def, norm_sq_eq_sum_three, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
  rw [heq]; refine contDiff_const.mul (Real.contDiff_exp.comp ((ContDiff.neg ?_).div_const (2 * T)))
  exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const).pow 2).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub contDiff_const).pow 2)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const).pow 2)

/-- Fréchet differentiability of `maxwellian3D ρ u T` on $\mathbb{R}^3$. -/
lemma differentiable_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    Differentiable ℝ (maxwellian3D ρ u T) :=
  (contDiff_maxwellian3D ρ u T).differentiable (by simp)

private lemma integrable_piLp_prod_three {g : Fin 3 → ℝ → ℝ} (hg : ∀ j : Fin 3, Integrable (g j)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ ∏ j : Fin 3, g j (w j)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  exact Integrable.fintype_prod hg

private lemma integral_piLp_prod_three (g : Fin 3 → ℝ → ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin 3), ∏ j : Fin 3, g j (w j) = ∏ j : Fin 3, ∫ t : ℝ, g j t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ ∏ j : Fin 3, g j (w j))]
  exact integral_fintype_prod_volume_eq_prod g

private lemma exp_neg_mul_norm_sq_eq_prod {α : ℝ} (w : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (-α * ‖w‖ ^ 2) = ∏ j : Fin 3, Real.exp (-α * w j ^ 2) := by
  rw [norm_sq_eq_sum_three, Finset.mul_sum, Real.exp_sum]

/-- Integrability of `maxwellian3D ρ u T` on $\mathbb{R}^3$ for $T > 0$. -/
theorem integrable_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T) :
    Integrable (maxwellian3D ρ u T) := by
  have hα : 0 < (2 * T)⁻¹ := inv_pos.mpr (by positivity)
  have h0 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖w‖ ^ 2 / (2 * T))) :=
    (integrable_piLp_prod_three fun _ ↦ integrable_exp_neg_mul_sq hα).congr
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [← exp_neg_mul_norm_sq_eq_prod]; ring_nf)
  exact (h0.comp_sub_right u).const_mul _

/-- Total mass of `maxwellian3D ρ u T`: $\int_{\mathbb{R}^3} M_{\rho, u, T}(v)\,dv = \rho$. -/
theorem integral_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T) :
    ∫ v : EuclideanSpace ℝ (Fin 3), maxwellian3D ρ u T v = ρ := by
  have hα : 0 < (2 * T)⁻¹ := inv_pos.mpr (by positivity)
  have hpow_ne : (2 * Real.pi * T) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (by positivity) hT) _).ne'
  simp_rw [maxwellian3D_def]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖w‖ ^ 2 / (2 * T)))]
  have hrew : (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖w‖ ^ 2 / (2 * T))) =
      fun w ↦ Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) := by ext w; ring_nf
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 3)) hα
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 = (3 / 2 : ℝ) := by
    simp [finrank_euclideanSpace]
  have hpi : Real.pi / (2 * T)⁻¹ = 2 * Real.pi * T := by field_simp
  rw [hrew, hg, hfin, hpi, div_mul_cancel₀ _ hpow_ne]

private lemma integrable_coord_mul_exp_neg_mul_norm_sq_three {α : ℝ} (hα : 0 < α) (i : Fin 3) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ |w i| * Real.exp (-α * ‖w‖ ^ 2)) := by
  let g : Fin 3 → ℝ → ℝ := fun j t ↦
    if j = i then |t| * Real.exp (-α * t ^ 2) else Real.exp (-α * t ^ 2)
  have hg : ∀ j : Fin 3, Integrable (g j) := fun j ↦ by
    by_cases hj : j = i
    · simpa [g, hj] using (integrable_mul_exp_neg_mul_sq hα).norm
    · simpa [g, hj] using integrable_exp_neg_mul_sq hα
  refine (integrable_piLp_prod_three hg).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [exp_neg_mul_norm_sq_eq_prod, Fin.prod_univ_three, Fin.prod_univ_three]
  fin_cases i <;> simp [g] <;> ring

private lemma norm_le_sum_abs_three (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ ∑ i : Fin 3, |w i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have h0 := abs_nonneg (w 0); have h1 := abs_nonneg (w 1); have h2 := abs_nonneg (w 2)
  nlinarith

/-- Integrability of the momentum density $v \mapsto M_{\rho, u, T}(v) v$ on $\mathbb{R}^3$. -/
theorem integrable_smul_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ u T v • v) := by
  have hα : 0 < (2 * T)⁻¹ := inv_pos.mpr (by positivity)
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ 0 T w • w) :=
    ((contDiff_maxwellian3D ρ 0 T).continuous).smul continuous_id
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      |ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)| *
        ∑ i : Fin 3, |w i| * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) :=
    (((integrable_coord_mul_exp_neg_mul_norm_sq_three hα 0).add
      (integrable_coord_mul_exp_neg_mul_norm_sq_three hα 1)).add
      (integrable_coord_mul_exp_neg_mul_norm_sq_three hα 2)).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [Fin.sum_univ_three, add_assoc]) |>.const_mul _
  have h0 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ 0 T w • w) := by
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, maxwellian3D_def, sub_zero, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hrew : Real.exp (-‖w‖ ^ 2 / (2 * T)) = Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) := by ring_nf
    rw [hrew, ← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_sum_abs_three w) (Real.exp_pos _).le
  have hshift : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      maxwellian3D ρ u T v • (v - u)) :=
    (h0.comp_sub_right u).congr (Filter.Eventually.of_forall fun v ↦ by simp [maxwellian3D_def])
  exact (hshift.add ((integrable_maxwellian3D ρ u hT).smul_const u)).congr
    (Filter.Eventually.of_forall fun v ↦ by simp only [Pi.add_apply, ← smul_add, sub_add_cancel])

/-- First velocity moment of `maxwellian3D ρ u T`:
$\int_{\mathbb{R}^3} M_{\rho, u, T}(v)\,v\,dv = \rho u$. -/
theorem integral_smul_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    ∫ v : EuclideanSpace ℝ (Fin 3), maxwellian3D ρ u T v • v = ρ • u := by
  have h0_zero : ∫ w : EuclideanSpace ℝ (Fin 3), maxwellian3D ρ 0 T w • w = 0 := by
    have hmp : MeasurePreserving (Homeomorph.neg (EuclideanSpace ℝ (Fin 3))) volume volume :=
      Measure.measurePreserving_neg volume
    have hneg := hmp.integral_comp (Homeomorph.neg (EuclideanSpace ℝ (Fin 3))).measurableEmbedding
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ 0 T w • w)
    have hodd : (fun w : EuclideanSpace ℝ (Fin 3) ↦
        maxwellian3D ρ 0 T (Homeomorph.neg _ w) • (Homeomorph.neg _ w)) =
        fun w ↦ -(maxwellian3D ρ 0 T w • w) := by ext w; simp [maxwellian3D_def]
    rw [hodd, integral_neg] at hneg
    have h2 : (2 : ℝ) • ∫ w : EuclideanSpace ℝ (Fin 3), maxwellian3D ρ 0 T w • w = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hshift : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      maxwellian3D ρ u T v • (v - u)) :=
    ((integrable_smul_maxwellian3D ρ 0 hT).comp_sub_right u).congr
      (Filter.Eventually.of_forall fun v ↦ by simp [maxwellian3D_def])
  have hshift_zero : ∫ v : EuclideanSpace ℝ (Fin 3), maxwellian3D ρ u T v • (v - u) = 0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ u T v • (v - u)) =
        fun v ↦ (fun w ↦ maxwellian3D ρ 0 T w • w) (v - u) := by ext v; simp [maxwellian3D_def]
    rw [heq, integral_sub_right_eq_self (fun w ↦ maxwellian3D ρ 0 T w • w) u, h0_zero]
  have hdecomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ u T v • v) =
      fun v ↦ maxwellian3D ρ u T v • (v - u) + maxwellian3D ρ u T v • u := by
    ext v; rw [← smul_add, sub_add_cancel]
  rw [hdecomp, integral_add hshift ((integrable_maxwellian3D ρ u hT).smul_const u),
    hshift_zero, zero_add, integral_smul_const, integral_maxwellian3D ρ u hT]

private lemma integral_sq_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-α * t ^ 2) = (2 * α)⁻¹ * √(Real.pi / α) := by
  let F : ℝ → ℝ := fun t ↦ -(2 * α)⁻¹ * t * Real.exp (-α * t ^ 2)
  let F' : ℝ → ℝ := fun t ↦ -(2 * α)⁻¹ * Real.exp (-α * t ^ 2) + t ^ 2 * Real.exp (-α * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * α)⁻¹ * s) (-(2 * α)⁻¹) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 * α)⁻¹)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s ^ 2))
        (Real.exp (-α * t ^ 2) * (-α * (2 * t))) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul (-α)).exp)
    convert h1.mul h2 using 1; dsimp only [F']; field_simp
  have hint1 : Integrable (fun t : ℝ ↦ -(2 * α)⁻¹ * Real.exp (-α * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hα).const_mul _
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-α * t ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hα 1).tendsto_div_nhds_zero
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h0' : Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-α * t ^ 2)) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ (by simpa using h0.mul hexp)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t _
      have h1 : t * Real.exp (-α * t ^ 2) = t * Real.exp (-(α * t ^ 2)) := by ring_nf
      rw [h1]
    simpa [F, mul_assoc] using h0'.const_mul (-(2 * α)⁻¹)
  have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ F (-t)) Filter.atTop (nhds 0) := by
      have hneg : (fun t : ℝ ↦ F (-t)) = fun t ↦ -F t := by ext t; simp [F]
      rw [hneg]; simpa using htop.neg
    simpa [Filter.tendsto_comp_neg_atTop_iff] using h1
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint2) hbot htop
  rw [integral_add hint1 hint2, integral_const_mul, integral_gaussian α, sub_self] at hftc
  linarith

private lemma integrable_coord_sq_mul_exp_neg_mul_norm_sq_three {α : ℝ} (hα : 0 < α) (i : Fin 3) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) := by
  let g : Fin 3 → ℝ → ℝ := fun j t ↦
    if j = i then t ^ 2 * Real.exp (-α * t ^ 2) else Real.exp (-α * t ^ 2)
  have hg : ∀ j : Fin 3, Integrable (g j) := fun j ↦ by
    by_cases hj : j = i
    · simpa [g, hj] using integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
    · simpa [g, hj] using integrable_exp_neg_mul_sq hα
  refine (integrable_piLp_prod_three hg).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [exp_neg_mul_norm_sq_eq_prod, Fin.prod_univ_three, Fin.prod_univ_three]
  fin_cases i <;> simp [g] <;> ring

private lemma integral_coord_sq_mul_exp_neg_mul_norm_sq_three {α : ℝ} (hα : 0 < α) (i : Fin 3) :
    ∫ w : EuclideanSpace ℝ (Fin 3), w i ^ 2 * Real.exp (-α * ‖w‖ ^ 2) =
      (2 * α)⁻¹ * (Real.pi / α) ^ (3 / 2 : ℝ) := by
  let g : Fin 3 → ℝ → ℝ := fun j t ↦
    if j = i then t ^ 2 * Real.exp (-α * t ^ 2) else Real.exp (-α * t ^ 2)
  have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) =
      fun w ↦ ∏ j : Fin 3, g j (w j) := by
    ext w; rw [exp_neg_mul_norm_sq_eq_prod, Fin.prod_univ_three, Fin.prod_univ_three]
    fin_cases i <;> simp [g] <;> ring
  rw [heq, integral_piLp_prod_three, Fin.prod_univ_three]
  have hpow3 : √(Real.pi / α) ^ 3 = (Real.pi / α) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (div_pos Real.pi_pos hα).le]; norm_num
  fin_cases i <;>
    simp only [g, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, one_ne_zero, zero_ne_one,
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
      integral_sq_mul_exp_neg_mul_sq hα, integral_gaussian α] <;>
    calc _ = (2 * α)⁻¹ * √(Real.pi / α) ^ 3 := by ring_nf
      _ = (2 * α)⁻¹ * (Real.pi / α) ^ (3 / 2 : ℝ) := by rw [hpow3]

private lemma integrable_centered_smul_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ u T v • (v - u)) :=
  ((integrable_smul_maxwellian3D ρ 0 hT).comp_sub_right u).congr
    (Filter.Eventually.of_forall fun v ↦ by simp [maxwellian3D_def])

private lemma integrable_centered_norm_sq_mul_maxwellian3D (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v - u‖ ^ 2 * maxwellian3D ρ u T v) := by
  have hα : 0 < (2 * T)⁻¹ := inv_pos.mpr (by positivity)
  have h0 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 * maxwellian3D ρ 0 T w) :=
    ((((integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 0).add
      (integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 1)).add
      (integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 2)).const_mul
      (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ))).congr (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; simp only [Pi.add_apply]
        have hrew : Real.exp (-‖w‖ ^ 2 / (2 * T)) = Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) := by ring_nf
        rw [maxwellian3D_def, sub_zero, hrew, norm_sq_eq_sum_three, Fin.sum_univ_three]; ring)
  exact (h0.comp_sub_right u).congr (Filter.Eventually.of_forall fun v ↦ by simp [maxwellian3D_def])

private lemma integrable_centered_inner_mul_maxwellian3D (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (2 : ℝ) * inner ℝ (v - u) u * maxwellian3D ρ u T v) :=
  (((innerSL ℝ u).integrable_comp (integrable_centered_smul_maxwellian3D ρ u hT)).const_mul 2).congr
    (Filter.Eventually.of_forall fun v ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm u (v - u)]; ring)

/-- Integrability of the second velocity moment $v \mapsto \|v\|^2 M_{\rho, u, T}(v)$
on $\mathbb{R}^3$. -/
theorem integrable_norm_sq_mul_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 * maxwellian3D ρ u T v) := by
  refine (((integrable_centered_norm_sq_mul_maxwellian3D ρ u hT).add
    (integrable_centered_inner_mul_maxwellian3D ρ u hT)).add
    ((integrable_maxwellian3D ρ u hT).const_mul (‖u‖ ^ 2))).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hv : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + (2 : ℝ) * inner ℝ (v - u) u + ‖u‖ ^ 2 := by
    simpa [sub_add_cancel] using norm_add_sq_real (v - u) u
  simp only [Pi.add_apply, hv]; ring

/-- Second velocity moment of `maxwellian3D ρ u T`:
$\int_{\mathbb{R}^3} \|v\|^2 M_{\rho, u, T}(v)\,dv = \rho (3T + \|u\|^2)$. -/
theorem integral_norm_sq_mul_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * maxwellian3D ρ u T v =
      ρ * (3 * T + ‖u‖ ^ 2) := by
  have hα : 0 < (2 * T)⁻¹ := inv_pos.mpr (by positivity)
  have hpow_ne : (2 * Real.pi * T) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (by positivity) hT) _).ne'
  have h0_val : ∫ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ^ 2 * maxwellian3D ρ 0 T w = ρ * (3 * T) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 * maxwellian3D ρ 0 T w) =
        fun w ↦ (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)) *
          ((w 0 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) +
            w 1 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) +
            w 2 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) := by
      ext w
      have hrew : Real.exp (-‖w‖ ^ 2 / (2 * T)) = Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) := by ring_nf
      rw [maxwellian3D_def, sub_zero, hrew, norm_sq_eq_sum_three, Fin.sum_univ_three]; ring
    have hadd012 : ∫ w : EuclideanSpace ℝ (Fin 3),
        ((w 0 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) +
          w 1 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) +
          w 2 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) =
        (∫ w : EuclideanSpace ℝ (Fin 3), w 0 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) +
        (∫ w : EuclideanSpace ℝ (Fin 3), w 1 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) +
        (∫ w : EuclideanSpace ℝ (Fin 3), w 2 ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) := by
      refine (integral_add ((integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 0).add
          (integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 1))
        (integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 2)).trans ?_
      congr 1; exact integral_add (integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 0)
        (integrable_coord_sq_mul_exp_neg_mul_norm_sq_three hα 1)
    rw [heq, integral_const_mul, hadd012]
    simp only [integral_coord_sq_mul_exp_neg_mul_norm_sq_three hα]
    have hpi : Real.pi / (2 * T)⁻¹ = 2 * Real.pi * T := by field_simp
    have hinv : (2 * (2 * T)⁻¹)⁻¹ = T := by field_simp
    rw [hpi, hinv]; linear_combination (3 * T) * div_mul_cancel₀ ρ hpow_ne
  have hterm1 := integrable_centered_norm_sq_mul_maxwellian3D ρ u hT
  have hterm1_val : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v - u‖ ^ 2 * maxwellian3D ρ u T v =
      ρ * (3 * T) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2 * maxwellian3D ρ u T v) =
        fun v ↦ (fun w ↦ ‖w‖ ^ 2 * maxwellian3D ρ 0 T w) (v - u) := by
      ext v; simp [maxwellian3D_def]
    rw [heq, integral_sub_right_eq_self (fun w ↦ ‖w‖ ^ 2 * maxwellian3D ρ 0 T w) u, h0_val]
  have hsub := integrable_centered_smul_maxwellian3D ρ u hT
  have hsub_zero : ∫ v : EuclideanSpace ℝ (Fin 3), maxwellian3D ρ u T v • (v - u) = 0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ maxwellian3D ρ u T v • (v - u)) =
        fun v ↦ (fun w ↦ maxwellian3D ρ 0 T w • w) (v - u) := by ext v; simp [maxwellian3D_def]
    rw [heq, integral_sub_right_eq_self (fun w ↦ maxwellian3D ρ 0 T w • w) u]
    simpa using integral_smul_maxwellian3D ρ 0 hT
  have hterm2 := integrable_centered_inner_mul_maxwellian3D ρ u hT
  have hterm2_val : ∫ v : EuclideanSpace ℝ (Fin 3),
      (2 : ℝ) * inner ℝ (v - u) u * maxwellian3D ρ u T v = 0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        (2 : ℝ) * inner ℝ (v - u) u * maxwellian3D ρ u T v) =
        fun v ↦ (2 : ℝ) * (innerSL ℝ u) (maxwellian3D ρ u T v • (v - u)) := by
      ext v; simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm u (v - u)]; ring
    rw [heq, integral_const_mul, (innerSL ℝ u).integral_comp_comm hsub, hsub_zero,
      map_zero, mul_zero]
  have hdecomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 * maxwellian3D ρ u T v) =
      fun v ↦ (‖v - u‖ ^ 2 * maxwellian3D ρ u T v +
        (2 : ℝ) * inner ℝ (v - u) u * maxwellian3D ρ u T v) +
        ‖u‖ ^ 2 * maxwellian3D ρ u T v := by
    ext v
    have hv : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + (2 : ℝ) * inner ℝ (v - u) u + ‖u‖ ^ 2 := by
      simpa [sub_add_cancel] using norm_add_sq_real (v - u) u
    rw [hv]; ring
  have hsum_int : ∫ v : EuclideanSpace ℝ (Fin 3),
      (‖v - u‖ ^ 2 * maxwellian3D ρ u T v +
        (2 : ℝ) * inner ℝ (v - u) u * maxwellian3D ρ u T v) +
        ‖u‖ ^ 2 * maxwellian3D ρ u T v =
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖v - u‖ ^ 2 * maxwellian3D ρ u T v) +
      (∫ v : EuclideanSpace ℝ (Fin 3), (2 : ℝ) * inner ℝ (v - u) u * maxwellian3D ρ u T v) +
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖u‖ ^ 2 * maxwellian3D ρ u T v) := by
    refine (integral_add (hterm1.add hterm2)
      ((integrable_maxwellian3D ρ u hT).const_mul _)).trans ?_
    congr 1; exact integral_add hterm1 hterm2
  rw [hdecomp, hsum_int, hterm1_val, hterm2_val, integral_const_mul, integral_maxwellian3D ρ u hT]
  ring

/-- Finite Boltzmann entropy $M_{\rho, u, T} \log M_{\rho, u, T} \in L^1(\mathbb{R}^3)$ for any
positive Maxwellian ($\rho > 0$, $T > 0$). -/
theorem integrable_maxwellian3D_mul_log {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      maxwellian3D ρ u T v * Real.log (maxwellian3D ρ u T v)) := by
  have hc_pos : 0 < ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ) :=
    div_pos hρ (Real.rpow_pos_of_pos (mul_pos (by positivity) hT) _)
  let c₀ : ℝ := Real.log (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ))
  refine (((integrable_maxwellian3D ρ u hT).const_mul c₀).add
    ((integrable_centered_norm_sq_mul_maxwellian3D ρ u hT).const_mul (-(2 * T)⁻¹))).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hlog : Real.log (maxwellian3D ρ u T v) = c₀ + (-(2 * T)⁻¹) * ‖v - u‖ ^ 2 := by
    rw [maxwellian3D_def, Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [c₀]; ring
  simp only [Pi.add_apply, hlog]; ring

end Maxwellian3D

/-! ### Section 2: Exponential Quadratic Integrability Characterization -/

section QuadraticLogCharacterization

private lemma volume_slab_eq_top (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ s * v 0 ∧ |v 1| ≤ 1 ∧ |v 2| ≤ 1} = ⊤ := by
  let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | 0 ≤ s * x 0 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1}
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ s * v 0 ∧ |v 1| ≤ 1 ∧ |v 2| ≤ 1} = S := rfl
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding, hpre]
  let S₀ : Set ℝ := {t : ℝ | 0 ≤ s * t}
  let S₁ : Set ℝ := Set.Icc (-1) 1
  let F : Fin 3 → Set ℝ := fun i ↦ if i = 0 then S₀ else S₁
  have hS_eq : S = Set.univ.pi F := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, abs_le]
    refine ⟨fun ⟨h0, h1, h2⟩ i ↦ ?_, fun h ↦ ⟨by simpa [F, S₀] using h 0,
      by simpa [F, S₁] using h 1, by simpa [F, S₁] using h 2⟩⟩
    fin_cases i <;> simp [F, S₀, S₁, h0, h1, h2]
  rw [hS_eq, volume_pi_pi, Fin.prod_univ_three]
  simp only [F, ↓reduceIte, one_ne_zero, (by decide : (2 : Fin 3) ≠ 0)]
  have hS₀_top : volume S₀ = ⊤ := by
    rcases hs with rfl | rfl
    · have hS₀ : S₀ = Set.Ici 0 := by ext t; simp [S₀]
      rw [hS₀, Real.volume_Ici]
    · have hS₀ : S₀ = Set.Iic 0 := by ext t; simp [S₀]
      rw [hS₀, Real.volume_Iic]
  have hS₁_pos : volume S₁ ≠ 0 := by rw [Real.volume_Icc]; norm_num
  rw [hS₀_top, ENNReal.top_mul hS₁_pos, ENNReal.top_mul hS₁_pos]

/-- Explicit coefficient form of the exponential-quadratic characterization: if $f > 0$ is
integrable on $\mathbb{R}^3$ and $\log f(v) = a + \langle b, v \rangle + c \|v\|^2$, then
$c < 0$ and $f = M_{\rho, u, T}$ with $\rho = \int f\,dv > 0$, $T = -(2c)^{-1} > 0$, and
$u = T b$. -/
theorem eq_maxwellian3D_of_log_eq_quadratic_coeffs
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f)
    {a : ℝ} {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (hlog : ∀ v, Real.log (f v) = a + inner ℝ b v + c * ‖v‖ ^ 2) :
    c < 0 ∧ 0 < ∫ v, f v ∧ 0 < -(2 * c)⁻¹ ∧
      ∀ v, f v = maxwellian3D (∫ w, f w) (-(2 * c)⁻¹ • b) (-(2 * c)⁻¹) v := by
  have hc_neg : c < 0 := by
    by_contra! hc
    let s : ℝ := if 0 ≤ b 0 then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hsb : 0 ≤ s * b 0 := by dsimp only [s]; split_ifs with hb0 <;> linarith
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ s * v 0 ∧ |v 1| ≤ 1 ∧ |v 2| ≤ 1}
    let m : ℝ := Real.exp (a - |b 1| - |b 2|)
    have hbound : ∀ v ∈ S, ENNReal.ofReal m ≤ ‖f v‖₊ := by
      intro v ⟨hv0, hv1, hv2⟩
      rw [Real.nnNorm_of_nonneg (hf_pos v).le, ← ENNReal.ofReal_coe_nnreal]
      dsimp only [NNReal.coe_mk]
      rw [ENNReal.ofReal_le_ofReal_iff (hf_pos v).le, ← Real.exp_log (hf_pos v), hlog v]
      refine Real.exp_le_exp.mpr ?_
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      have hs2 : s * s = 1 := by rcases hs with hs1 | hs2 <;> [rw [hs1]; rw [hs2]] <;> norm_num
      have h0 : 0 ≤ b 0 * v 0 := by
        calc 0 ≤ (s * b 0) * (s * v 0) := mul_nonneg hsb hv0
          _ = (s * s) * (b 0 * v 0) := by ring
          _ = b 0 * v 0 := by rw [hs2, one_mul]
      have h1 : -|b 1| ≤ b 1 * v 1 := by
        have := mul_le_of_le_one_right (abs_nonneg (b 1)) hv1
        rw [← abs_mul] at this; linarith [neg_abs_le (b 1 * v 1)]
      have h2 : -|b 2| ≤ b 2 * v 2 := by
        have := mul_le_of_le_one_right (abs_nonneg (b 2)) hv2
        rw [← abs_mul] at this; linarith [neg_abs_le (b 2 * v 2)]
      have hc2 : 0 ≤ c * ‖v‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
      linarith
    have hS_closed : IsClosed S :=
      (isClosed_le continuous_const
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).inter
        ((isClosed_le
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
          (isClosed_le
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const))
    have hinf : ∫⁻ v : EuclideanSpace ℝ (Fin 3), ‖f v‖₊ = ⊤ := by
      refine eq_top_mono ((setLIntegral_mono' hS_closed.measurableSet hbound).trans
        (setLIntegral_le_lintegral S _)) ?_
      rw [setLIntegral_const, volume_slab_eq_top s hs,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))]
    exact hf_int.2.ne hinf
  let T : ℝ := -(2 * c)⁻¹
  have hT_pos : 0 < T := by dsimp only [T]; exact neg_pos.mpr (inv_lt_zero.mpr (by linarith))
  let u : EuclideanSpace ℝ (Fin 3) := T • b
  let C : ℝ := Real.exp (a + (T / 2) * ‖b‖ ^ 2) * (2 * Real.pi * T) ^ (3 / 2 : ℝ)
  have hC_pos : 0 < C :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos (by positivity) hT_pos) _)
  have hshape : ∀ v : EuclideanSpace ℝ (Fin 3), f v = C * maxwellian3D 1 u T v := fun v ↦ by
    have hfv : f v = Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2) := by
      rw [← hlog v, Real.exp_log (hf_pos v)]
    have hsq : -‖v - u‖ ^ 2 / (2 * T) = inner ℝ b v + c * ‖v‖ ^ 2 - (T / 2) * ‖b‖ ^ 2 := by
      have hnorm : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * T * inner ℝ b v + T ^ 2 * ‖b‖ ^ 2 := by
        dsimp only [u]; rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v b,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hc_eq : c = -(2 * T)⁻¹ := by
        dsimp only [T]; rw [mul_neg, inv_neg, neg_neg, mul_inv, inv_inv, ← mul_assoc,
          inv_mul_cancel₀ two_ne_zero, one_mul]
      rw [hnorm, hc_eq]; field_simp [hT_pos.ne']; ring
    have h2piT_ne : (2 * Real.pi * T) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (by positivity) hT_pos) _).ne'
    rw [hfv, maxwellian3D_def, hsq]; dsimp only [C]
    field_simp [h2piT_ne]; rw [← Real.exp_add]; congr 1; ring
  have hρ_eq : ∫ v : EuclideanSpace ℝ (Fin 3), f v = C := by
    simp_rw [hshape]; rw [integral_const_mul, integral_maxwellian3D 1 u hT_pos, mul_one]
  refine ⟨hc_neg, hρ_eq ▸ hC_pos, hT_pos, fun v ↦ ?_⟩
  rw [hshape v, hρ_eq]; simp only [maxwellian3D_def]; ring

/-- Exponential-quadratic integrability characterization of 3D Maxwellians: any positive
integrable function $f : \mathbb{R}^3 \to \mathbb{R}$ whose logarithm is a quadratic polynomial
$a + \langle b, v \rangle + c \|v\|^2$ equals `maxwellian3D ρ u T` for unique $\rho > 0$,
$u \in \mathbb{R}^3$, and $T > 0$. -/
theorem eq_maxwellian3D_of_log_eq_quadratic
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f)
    (hlog : ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      ∀ v, Real.log (f v) = a + inner ℝ b v + c * ‖v‖ ^ 2) :
    ∃ (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ),
      0 < ρ ∧ 0 < T ∧ ρ = ∫ v, f v ∧ ∀ v, f v = maxwellian3D ρ u T v := by
  rcases hlog with ⟨a, b, c, hlog⟩
  obtain ⟨_, hρ_pos, hT_pos, hmaxw⟩ :=
    eq_maxwellian3D_of_log_eq_quadratic_coeffs hf_pos hf_int hlog
  exact ⟨∫ v, f v, -(2 * c)⁻¹ • b, -(2 * c)⁻¹, hρ_pos, hT_pos, rfl, hmaxw⟩

end QuadraticLogCharacterization

/-! ### Section 3: Macroscopic Fluid Moments and Total Energies -/

section MacroscopicMoments

/-- Macroscopic charge/mass density $\rho(x) = \int_{\mathbb{R}^3} f(x, v)\,dv$. -/
noncomputable def macroDensity (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), f x v

lemma macroDensity_def (f) (x) : macroDensity f x = ∫ v : EuclideanSpace ℝ (Fin 3), f x v := rfl

/-- Macroscopic current density $J(x) = \int_{\mathbb{R}^3} v\,f(x, v)\,dv$. -/
noncomputable def macroCurrent (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ v : EuclideanSpace ℝ (Fin 3), f x v • v

lemma macroCurrent_def (f) (x) : macroCurrent f x = ∫ v : EuclideanSpace ℝ (Fin 3), f x v • v := rfl

/-- Total kinetic energy $\mathcal{E}_K(f) = \iint_{\mathbb{T}^3 \times \mathbb{R}^3}
\frac{1}{2} \|v\|^2 f(x, v)\,dv\,dx$. -/
noncomputable def kineticEnergy (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin 3), ∫ v : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖v‖ ^ 2 * f x v

lemma kineticEnergy_def (f) : kineticEnergy f =
    ∫ x : UnitAddTorus (Fin 3), ∫ v : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖v‖ ^ 2 * f x v := rfl

/-- Total VML energy $\mathcal{E}_{\mathrm{VML}}(f, E, B) = \mathcal{E}_K(f) +
\frac{1}{2} \int_{\mathbb{T}^3} (\|E(x)\|^2 + \|B(x)\|^2)\,dx$. -/
noncomputable def vmlTotalEnergy (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kineticEnergy f + (1 / 2 : ℝ) * ∫ x : UnitAddTorus (Fin 3), (‖E x‖ ^ 2 + ‖B x‖ ^ 2)

lemma vmlTotalEnergy_def (f) (E B) : vmlTotalEnergy f E B =
    kineticEnergy f + (1 / 2 : ℝ) * ∫ x : UnitAddTorus (Fin 3), (‖E x‖ ^ 2 + ‖B x‖ ^ 2) := rfl

/-- Total VPL electrostatic energy $\mathcal{E}_{\mathrm{VPL}}(f, E) = \mathcal{E}_K(f) +
\frac{1}{2} \int_{\mathbb{T}^3} \|E(x)\|^2\,dx$. -/
noncomputable def vplTotalEnergy (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kineticEnergy f + (1 / 2 : ℝ) * ∫ x : UnitAddTorus (Fin 3), ‖E x‖ ^ 2

lemma vplTotalEnergy_def (f) (E) : vplTotalEnergy f E =
    kineticEnergy f + (1 / 2 : ℝ) * ∫ x : UnitAddTorus (Fin 3), ‖E x‖ ^ 2 := rfl

/-- Macroscopic density of a local Maxwellian equals $\rho(x)$. -/
theorem macroDensity_maxwellian3D (ρ : UnitAddTorus (Fin 3) → ℝ)
    (u : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : UnitAddTorus (Fin 3) → ℝ) {x : UnitAddTorus (Fin 3)} (hT : 0 < T x) :
    macroDensity (fun y v ↦ maxwellian3D (ρ y) (u y) (T y) v) x = ρ x :=
  integral_maxwellian3D (ρ x) (u x) hT

/-- Macroscopic current of a local Maxwellian equals $\rho(x) u(x)$. -/
theorem macroCurrent_maxwellian3D (ρ : UnitAddTorus (Fin 3) → ℝ)
    (u : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : UnitAddTorus (Fin 3) → ℝ) {x : UnitAddTorus (Fin 3)} (hT : 0 < T x) :
    macroCurrent (fun y v ↦ maxwellian3D (ρ y) (u y) (T y) v) x = ρ x • u x :=
  integral_smul_maxwellian3D (ρ x) (u x) hT

/-- Kinetic energy of a spatially uniform Maxwellian on $\mathbb{T}^3$:
$\mathcal{E}_K(M_{\rho, u, T}) = \frac{1}{2} \rho (3T + \|u\|^2)$. -/
theorem kineticEnergy_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    kineticEnergy (fun _ v ↦ maxwellian3D ρ u T v) = (1 / 2 : ℝ) * ρ * (3 * T + ‖u‖ ^ 2) := by
  rw [kineticEnergy_def]
  simp_rw [mul_assoc (1 / 2 : ℝ), integral_const_mul, integral_norm_sq_mul_maxwellian3D ρ u hT,
    integral_const, volume_real_unitAddTorus_three, one_smul]

end MacroscopicMoments

/-! ### Section 4: Velocity Calculus, Landau Operator, and Local Maxwellians -/

section LandauOperator

/-- Coordinate partial derivative $\partial_{v_i} g(v)$ along the $i$-th standard velocity
basis vector `EuclideanSpace.single i 1`. -/
noncomputable def velPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → F) (v : EuclideanSpace ℝ (Fin 3)) : F :=
  fderiv ℝ g v (EuclideanSpace.single i 1)

lemma velPartial_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → F) (v : EuclideanSpace ℝ (Fin 3)) :
    velPartial i g v = fderiv ℝ g v (EuclideanSpace.single i 1) := rfl

/-- Velocity gradient $\nabla_v g(v) \in \mathbb{R}^3$ of a scalar function
$g : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def velGrad (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ velPartial i g v

lemma velGrad_def (g) (v) : velGrad g v = WithLp.toLp 2 fun i ↦ velPartial i g v := rfl

@[simp] lemma velGrad_apply (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : velGrad g v i = velPartial i g v := rfl

/-- Velocity divergence $\nabla_v \cdot G(v) = \sum_{i=0}^2 \partial_{v_i} G_i(v)$ of a vector
field $G : \mathbb{R}^3 \to \mathbb{R}^3$. -/
noncomputable def velDiv (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, velPartial i (fun w ↦ G w i) v

lemma velDiv_def (G) (v) : velDiv G v = ∑ i : Fin 3, velPartial i (fun w ↦ G w i) v := rfl

/-- Velocity score function $s(x, v) = \nabla_v \log f(x, v)$. -/
noncomputable def landauScore (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  velGrad (fun w ↦ Real.log (f x w)) v

lemma landauScore_def (f) (x) (v) : landauScore f x v = velGrad (fun w ↦ Real.log (f x w)) v := rfl

/-- Landau collision flux vector
$\int_{\mathbb{R}^3} A(v - w) [f(x, w)\nabla_v f(x, v) - f(x, v)\nabla_w f(x, w)]\,dw$. -/
noncomputable def landauFlux (γ : ℝ)
    (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ w : EuclideanSpace ℝ (Fin 3),
    landauKernelApply γ (v - w) (f x w • velGrad (f x) v - f x v • velGrad (f x) w)

lemma landauFlux_def (γ) (f) (x) (v) : landauFlux γ f x v =
    ∫ w : EuclideanSpace ℝ (Fin 3),
      landauKernelApply γ (v - w) (f x w • velGrad (f x) v - f x v • velGrad (f x) w) := rfl

/-- Landau collision operator
$Q[f, f](x, v) = \nabla_v \cdot (\text{landauFlux } \gamma\, f\, x)(v)$. -/
noncomputable def landauOperator (γ : ℝ)
    (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  velDiv (landauFlux γ f x) v

lemma landauOperator_def (γ) (f) (x) (v) :
    landauOperator γ f x v = velDiv (landauFlux γ f x) v := rfl

private lemma single_three_apply (i j : Fin 3) :
    (EuclideanSpace.single i (1 : ℝ)) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

/-- Velocity gradient of a 3D Maxwellian:
$\nabla_v M_{\rho, u, T}(v) = -\frac{1}{T} M_{\rho, u, T}(v) (v - u)$. -/
lemma velGrad_maxwellian3D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    velGrad (maxwellian3D ρ u T) v = (-(1 / T) * maxwellian3D ρ u T v) • (v - u) := by
  ext i
  rw [velGrad_apply, velPartial_def]
  have hj (j : Fin 3) : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w j - u j) ^ 2)
      (((2 * (v j - u j) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) j) v := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := v)).sub_const (u j)
    convert h1.mul h1 using 1
    · ext w; simp [sq]
    · ext z; simp; ring
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w - u‖ ^ 2)
      ((((2 * (v 0 - u 0) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        ((2 * (v 1 - u 1) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
        ((2 * (v 2 - u 2) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) v := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w - u‖ ^ 2) =
        fun w ↦ ((w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2) + (w 2 - u 2) ^ 2 := by
      ext w; rw [norm_sq_eq_sum_three, Fin.sum_univ_three]; simp only [PiLp.sub_apply]
    rw [heq]; exact ((hj 0).add (hj 1)).add (hj 2)
  have hexp_arg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -‖w - u‖ ^ 2 / (2 * T))
      ((-(2 * T)⁻¹) •
        ((((2 * (v 0 - u 0) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          ((2 * (v 1 - u 1) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
          ((2 * (v 2 - u 2) : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) v := by
    convert ((hnorm.const_mul (2 * T)⁻¹).neg) using 1
    · ext w; simp; ring
    · rw [neg_smul]
  have hfull := (hexp_arg.exp.const_mul (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)))
  have hmaxw_eq : maxwellian3D ρ u T = fun y ↦
      (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)) * Real.exp (-‖y - u‖ ^ 2 / (2 * T)) :=
    funext (maxwellian3D_def ρ u T)
  rw [hmaxw_eq, hfull.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply]
  change (ρ / (2 * Real.pi * T) ^ (3 / 2 : ℝ)) * (Real.exp (-‖v - u‖ ^ 2 / (2 * T)) *
    (-(2 * T)⁻¹ * (2 * (v 0 - u 0) * (EuclideanSpace.single i (1 : ℝ)) 0 +
      2 * (v 1 - u 1) * (EuclideanSpace.single i (1 : ℝ)) 1 +
      2 * (v 2 - u 2) * (EuclideanSpace.single i (1 : ℝ)) 2))) = _
  fin_cases i <;> simp [EuclideanSpace.single] <;> ring

/-- The Landau collision operator vanishes identically on any local Maxwellian distribution:
$Q[M, M](x, v) = 0$. -/
theorem landauOperator_maxwellian3D (γ : ℝ) (ρ : UnitAddTorus (Fin 3) → ℝ)
    (u : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : UnitAddTorus (Fin 3) → ℝ)
    (x : UnitAddTorus (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    landauOperator γ (fun y w ↦ maxwellian3D (ρ y) (u y) (T y) w) x v = 0 := by
  let f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y w ↦ maxwellian3D (ρ y) (u y) (T y) w
  have hflux : landauFlux γ f x = fun _ ↦ 0 := by
    ext v'
    rw [landauFlux_def]
    have hint0 : ∀ w : EuclideanSpace ℝ (Fin 3),
        landauKernelApply γ (v' - w)
          (f x w • velGrad (f x) v' - f x v' • velGrad (f x) w) = 0 := fun w ↦ by
      rw [velGrad_maxwellian3D, velGrad_maxwellian3D]
      have hdiff : f x w • ((-(1 / T x) * f x v') • (v' - u x)) -
          f x v' • ((-(1 / T x) * f x w) • (w - u x)) =
          (-(1 / T x) * f x v' * f x w) • (v' - w) := by
        ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdiff, landauKernelApply_smul, landauKernelApply_self, smul_zero]
    have h0 : ∫ w : EuclideanSpace ℝ (Fin 3),
        landauKernelApply γ (v' - w)
          (f x w • velGrad (f x) v' - f x v' • velGrad (f x) w) =
        ∫ _ : EuclideanSpace ℝ (Fin 3), (0 : EuclideanSpace ℝ (Fin 3)) :=
      integral_congr_ae (Filter.Eventually.of_forall hint0)
    rw [h0, integral_zero]
  rw [landauOperator_def, hflux, velDiv_def]; simp [velPartial_def]

/-- Velocity-slice invariance of `landauOperator`: if `f x` agrees with `maxwellian3D r u T`
at $x \in \mathbb{T}^3$, then $Q[f, f](x, v) = 0$. -/
lemma landauOperator_eq_zero_of_slice_maxwellian3D (γ r : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (T : ℝ) {f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : UnitAddTorus (Fin 3)} (hfx : ∀ w, f x w = maxwellian3D r u T w)
    (v : EuclideanSpace ℝ (Fin 3)) :
    landauOperator γ f x v = 0 := by
  have heq : f x = maxwellian3D r u T := funext hfx
  have h1 : landauOperator γ f x v =
      landauOperator γ (fun _ w ↦ maxwellian3D r u T w) x v := by
    simp only [landauOperator_def, velDiv_def, velPartial_def, landauFlux_def, heq]
  rw [h1, landauOperator_maxwellian3D]

private lemma linear_field_of_diff_parallel
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ0 : φ 0 = 0)
    (hpar : ∀ v w, v ≠ w → ∃ α : ℝ, φ v - φ w = α • (v - w)) :
    ∃ κ : ℝ, ∀ v, φ v = κ • v := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have he_ne0 : ∀ i : Fin 3, e i ≠ 0 := fun i h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) i; simp [e] at this
  have he_inj : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun i j hij h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) i
    change (e i) i = (e j) i at h0
    simp only [e, single_three_apply, ↓reduceIte, hij.symm] at h0; exact one_ne_zero h0
  have hsingle : ∀ i : Fin 3, ∃ κᵢ : ℝ, φ (e i) = κᵢ • e i := fun i ↦ by
    obtain ⟨κᵢ, hκᵢ⟩ := hpar (e i) 0 (he_ne0 i)
    exact ⟨κᵢ, by simpa [hφ0] using hκᵢ⟩
  choose κs hκs using hsingle
  have hκ_eq : ∀ i j : Fin 3, κs i = κs j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨β, hβ⟩ := hpar (e i) (e j) (he_inj i j hij)
      rw [hκs i, hκs j] at hβ
      have hi := congr_fun (congr_arg WithLp.ofLp hβ) i
      have hj := congr_fun (congr_arg WithLp.ofLp hβ) j
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, single_three_apply,
        ↓reduceIte, hij, Ne.symm hij] at hi hj
      linarith
  refine ⟨κs 0, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [hφ0]
  · obtain ⟨α, hα0⟩ := hpar v 0 hv
    have hαv : φ v = α • v := by simpa [hφ0] using hα0
    have hex : ∃ i : Fin 3, v i ≠ 0 := by by_contra! hall; exact hv (by ext i; exact hall i)
    obtain ⟨i, hvi⟩ := hex
    let j : Fin 3 := i + 1
    have hij : i ≠ j := by fin_cases i <;> decide
    have hv_ne_ej : v ≠ e j := fun h ↦ by
      have h0 := congr_fun (congr_arg WithLp.ofLp h) i
      change v i = (e j) i at h0
      simp only [e, single_three_apply, hij.symm, ↓reduceIte] at h0; exact hvi h0
    obtain ⟨β, hβ⟩ := hpar v (e j) hv_ne_ej
    rw [hαv, hκs j] at hβ
    have hi := congr_fun (congr_arg WithLp.ofLp hβ) i
    have hj := congr_fun (congr_arg WithLp.ofLp hβ) j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, single_three_apply,
      ↓reduceIte, hij.symm] at hi hj
    have hαβ : α = β := mul_right_cancel₀ hvi (by linarith)
    have hκjβ : κs j = β := by linear_combination -hj + v j * hαβ
    rw [hαv, hαβ, ← hκjβ, hκ_eq j 0]

/-- Step 1 local Maxwellian characterization (Landau H-theorem null space): any positive,
differentiable, integrable velocity distribution $g : \mathbb{R}^3 \to \mathbb{R}$ with zero
Landau entropy dissipation is a 3D Maxwellian. -/
theorem isLocalMaxwellian_of_landauDissipation_zero {γ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_pos : ∀ v, 0 < g v)
    (hg_diff : Differentiable ℝ g) (hg_int : Integrable g)
    (hdiss : ∀ v w, g v * g w *
      inner ℝ (velGrad (Real.log ∘ g) v - velGrad (Real.log ∘ g) w)
        (landauKernelApply γ (v - w)
          (velGrad (Real.log ∘ g) v - velGrad (Real.log ∘ g) w)) = 0) :
    ∃ (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T : ℝ),
      0 < ρ ∧ 0 < T ∧ ∀ v, g v = maxwellian3D ρ u T v := by
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := Real.log ∘ g
  let s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := velGrad h
  have hh_diff : Differentiable ℝ h := hg_diff.log fun v ↦ (hg_pos v).ne'
  have hpar : ∀ v w, v ≠ w → ∃ α : ℝ, s v - s w = α • (v - w) := fun v w hvw ↦ by
    have hinner0 : inner ℝ (s v - s w) (landauKernelApply γ (v - w) (s v - s w)) = 0 :=
      (mul_eq_zero.mp (hdiss v w)).resolve_left (mul_ne_zero (hg_pos v).ne' (hg_pos w).ne')
    exact (inner_landauKernelApply_eq_zero_iff (sub_ne_zero.mpr hvw)).mp hinner0
  obtain ⟨κ, hκ⟩ := linear_field_of_diff_parallel (φ := fun v ↦ s v - s 0) (sub_self _)
    (fun v w hvw ↦ by simpa only [sub_sub_sub_cancel_right] using hpar v w hvw)
  let c : ℝ := κ / 2
  have hs_eq : ∀ v, s v = s 0 + (2 * c) • v := fun v ↦ by
    have h1 := sub_eq_iff_eq_add'.mp (hκ v)
    dsimp only [c]; rw [mul_div_cancel₀ κ two_ne_zero]; exact h1
  have hfderiv_eq : ∀ w v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ h w v = inner ℝ (s w) v := fun w v ↦ by
    have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; rw [Fin.sum_univ_three]; fin_cases j <;> simp
    conv_lhs => rw [hv]
    rw [map_sum, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      s, velGrad_apply, velPartial_def]
  have hlog_quad : ∀ v : EuclideanSpace ℝ (Fin 3),
      Real.log (g v) = Real.log (g 0) + inner ℝ (s 0) v + c * ‖v‖ ^ 2 := fun v ↦ by
    let ψ : ℝ → ℝ := fun t ↦ h (t • v)
    let P : ℝ → ℝ := fun t ↦ h 0 + inner ℝ (s 0) v * t + c * ‖v‖ ^ 2 * t ^ 2
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (inner ℝ (s 0) v + 2 * c * ‖v‖ ^ 2 * t) t := fun t ↦ by
      have hd := (hh_diff (t • v)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
      have heq_val : fderiv ℝ h (t • v) ((1 : ℝ) • v) = inner ℝ (s 0) v + 2 * c * ‖v‖ ^ 2 * t := by
        rw [one_smul, hfderiv_eq, hs_eq, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      have hψ_eq : ψ = h ∘ fun y : ℝ ↦ id y • v := rfl
      rw [hψ_eq, ← heq_val]; exact hd
    have hP_deriv : ∀ t : ℝ, HasDerivAt P (inner ℝ (s 0) v + 2 * c * ‖v‖ ^ 2 * t) t := fun t ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ h 0 + inner ℝ (s 0) v * r) (inner ℝ (s 0) v) t := by
        simpa using ((hasDerivAt_id t).const_mul (inner ℝ (s 0) v)).const_add (h 0)
      have h2 : HasDerivAt (fun r : ℝ ↦ c * ‖v‖ ^ 2 * r ^ 2) (c * ‖v‖ ^ 2 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (c * ‖v‖ ^ 2)
      convert h1.add h2 using 1; ring
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ ((hψ_deriv t).sub (hP_deriv t)).differentiableAt)
      (fun t ↦ by rw [((hψ_deriv t).sub (hP_deriv t)).deriv, sub_self]) 1 0
    have h10 : h ((1 : ℝ) • v) - (h 0 + inner ℝ (s 0) v * 1 + c * ‖v‖ ^ 2 * 1 ^ 2) =
        h ((0 : ℝ) • v) - (h 0 + inner ℝ (s 0) v * 0 + c * ‖v‖ ^ 2 * 0 ^ 2) := hconst
    simp only [one_smul, zero_smul, mul_one, mul_zero, add_zero, one_pow] at h10
    dsimp only [h, Function.comp_apply] at h10; linarith
  obtain ⟨ρ, u, T, hρ, hT, _, hmaxw⟩ :=
    eq_maxwellian3D_of_log_eq_quadratic hg_pos hg_int ⟨Real.log (g 0), s 0, c, hlog_quad⟩
  exact ⟨ρ, u, T, hρ, hT, hmaxw⟩

end LandauOperator

/-! ### Section 5: Steady-State VML/VPL Systems and Kinetic Uniformity (Steps 1--3) -/

section SteadyStateUniformity

/-- Steady-state solution predicate for the Vlasov--Maxwell--Landau (VML) system
(`\eqref{eq:vlasov}`--`\eqref{eq:maxwell_full}` with $\partial_t = 0$) on
$\mathbb{T}^3 \times \mathbb{R}^3$. -/
structure IsSteadyVMLSolution (γ ν ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  nu_pos : 0 < ν
  rho_ion_pos : 0 < ρ_ion
  f_pos : ∀ x v, 0 < f x v
  f_spatial_c2 : ∀ v, IsTorusC2 (fun x ↦ f x v)
  f_vel_diff : ∀ x, Differentiable ℝ (f x)
  f_vel_int : ∀ x, Integrable (f x)
  E_c2 : IsTorusC2 E
  B_c2 : IsTorusC2 B
  vlasov_eq : ∀ x v, inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) +
    inner ℝ (E x + cross3 v (B x)) (velGrad (f x) v) = ν * landauOperator γ f x v
  ampere_eq : ∀ x, torusCurl B x = macroCurrent f x
  faraday_eq : ∀ x, torusCurl E x = 0
  gauss_eq : ∀ x, torusDiv E x = macroDensity f x - ρ_ion
  div_B_eq : ∀ x, torusDiv B x = 0
  integrable_transport_entropy :
    Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2))
  integrable_lorentz_entropy :
    Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ (E p.1 + cross3 p.2 (B p.1)) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2))
  vel_ibp_entropy : ∀ x, ∫ v : EuclideanSpace ℝ (Fin 3),
    inner ℝ (E x + cross3 v (B x)) (velGrad (f x) v) * Real.log (f x v) = 0
  landau_entropy_cont : Continuous (fun x : UnitAddTorus (Fin 3) ↦
    ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v))
  landau_entropy_nonpos : ∀ x,
    ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) ≤ 0
  landau_dissipation_eq_zero_of_entropy_eq_zero : ∀ x,
    (∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v)) = 0 →
    ∀ v w, f x v * f x w * inner ℝ (landauScore f x v - landauScore f x w)
      (landauKernelApply γ (v - w) (landauScore f x v - landauScore f x w)) = 0
  mean_B_conserved : ∫ x : UnitAddTorus (Fin 3), B x = ∫ x : UnitAddTorus (Fin 3), B_init x
  energy_conserved : vmlTotalEnergy f E B = vmlTotalEnergy f_init E_init B_init

/-- Steady-state solution predicate for the electrostatic Vlasov--Poisson--Landau (VPL) system
(`\eqref{eq:vpl_1}`--`\eqref{eq:vpl_2}` with $\partial_t = 0$) on
$\mathbb{T}^3 \times \mathbb{R}^3$. -/
structure IsSteadyVPLSolution (γ ν ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ : UnitAddTorus (Fin 3) → ℝ) : Prop where
  nu_pos : 0 < ν
  rho_ion_pos : 0 < ρ_ion
  f_pos : ∀ x v, 0 < f x v
  f_spatial_c2 : ∀ v, IsTorusC2 (fun x ↦ f x v)
  f_vel_diff : ∀ x, Differentiable ℝ (f x)
  f_vel_int : ∀ x, Integrable (f x)
  E_c2 : IsTorusC2 E
  phi_c2 : IsTorusC2 φ
  vlasov_eq : ∀ x v, inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) +
    inner ℝ (E x) (velGrad (f x) v) = ν * landauOperator γ f x v
  potential_eq : ∀ x, E x = -unitTorusGrad φ x
  poisson_eq : ∀ x, -unitTorusLaplacian φ x = macroDensity f x - ρ_ion
  integrable_transport_entropy :
    Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2))
  integrable_electric_entropy :
    Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ (E p.1) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2))
  vel_ibp_entropy : ∀ x,
    ∫ v : EuclideanSpace ℝ (Fin 3), inner ℝ (E x) (velGrad (f x) v) * Real.log (f x v) = 0
  landau_entropy_cont : Continuous (fun x : UnitAddTorus (Fin 3) ↦
    ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v))
  landau_entropy_nonpos : ∀ x,
    ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) ≤ 0
  landau_dissipation_eq_zero_of_entropy_eq_zero : ∀ x,
    (∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v)) = 0 →
    ∀ v w, f x v * f x w * inner ℝ (landauScore f x v - landauScore f x w)
      (landauKernelApply γ (v - w) (landauScore f x v - landauScore f x w)) = 0
  momentum_conserved :
    ∫ x : UnitAddTorus (Fin 3), macroCurrent f x = ∫ x : UnitAddTorus (Fin 3), macroCurrent f_init x
  energy_conserved : vplTotalEnergy f E = vplTotalEnergy f_init E_init

private lemma integral_torus_transport_log_eq_zero
    {f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_pos : ∀ x v, 0 < f x v) (hf_c1 : ∀ v, IsTorusC1 (fun x ↦ f x v))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : UnitAddTorus (Fin 3),
      inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) * Real.log (f x v) = 0 := by
  have hint_i (i : Fin 3) :
      ∫ x : UnitAddTorus (Fin 3), torusPartial i (fun y ↦ f y v) x * Real.log (f x v) = 0 := by
    let u : UnitAddTorus (Fin 3) → ℝ := fun x ↦ f x v * Real.log (f x v) - f x v
    have hu_c1 : IsTorusC1 u := fun x₀ ↦ by
      have hlift := hf_c1 v x₀
      exact (hlift.mul (hlift.log fun h ↦ (hf_pos _ v).ne')).sub hlift
    have hpart : ∀ x : UnitAddTorus (Fin 3),
        torusPartial i u x = torusPartial i (fun y ↦ f y v) x * Real.log (f x v) := fun x ↦ by
      rw [torusPartial_def, torusFDeriv_def]
      let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun h ↦ f (x + toUnitAddTorus h) v
      have hg_diff : DifferentiableAt ℝ g 0 := (hf_c1 v x).differentiable one_ne_zero 0
      have hg_pos0 : 0 < g 0 := by simpa [g] using hf_pos x v
      have hlog : HasFDerivAt (fun h ↦ Real.log (g h)) ((g 0)⁻¹ • fderiv ℝ g 0) 0 :=
        (Real.hasDerivAt_log hg_pos0.ne').comp_hasFDerivAt 0 hg_diff.hasFDerivAt
      have hsub := (hg_diff.hasFDerivAt.mul hlog).sub hg_diff.hasFDerivAt
      have hu_lift : (fun h ↦ u (x + toUnitAddTorus h)) = (g * fun h ↦ Real.log (g h)) - g := rfl
      rw [hu_lift, hsub.fderiv]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, g, add_zero, toUnitAddTorus_zero]
      have hf0_ne : f x v ≠ 0 := (hf_pos x v).ne'
      rw [torusPartial_def, torusFDeriv_def]; field_simp [hf0_ne]; ring
    simpa [hpart] using integral_torusPartial_eq_zero hu_c1 i
  have heq : (fun x : UnitAddTorus (Fin 3) ↦
      inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) * Real.log (f x v)) =
      fun x ↦ (v 0 * (torusPartial 0 (fun y ↦ f y v) x * Real.log (f x v)) +
        v 1 * (torusPartial 1 (fun y ↦ f y v) x * Real.log (f x v))) +
        v 2 * (torusPartial 2 (fun y ↦ f y v) x * Real.log (f x v)) := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, unitTorusGrad_apply_eq_torusPartial]; ring
  have hint_term (i : Fin 3) : Integrable (fun x : UnitAddTorus (Fin 3) ↦
      v i * (torusPartial i (fun y ↦ f y v) x * Real.log (f x v))) volume :=
    (continuous_const.mul (((hf_c1 v).continuous_torusPartial i).mul
      ((hf_c1 v).continuous.log fun x ↦ (hf_pos x v).ne'))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm0 (i : Fin 3) : ∫ x : UnitAddTorus (Fin 3),
      v i * (torusPartial i (fun y ↦ f y v) x * Real.log (f x v)) = 0 := by
    rw [integral_const_mul, hint_i i, mul_zero]
  have hadd012 : ∫ x : UnitAddTorus (Fin 3),
      (v 0 * (torusPartial 0 (fun y ↦ f y v) x * Real.log (f x v)) +
        v 1 * (torusPartial 1 (fun y ↦ f y v) x * Real.log (f x v))) +
        v 2 * (torusPartial 2 (fun y ↦ f y v) x * Real.log (f x v)) =
      (∫ x, v 0 * (torusPartial 0 (fun y ↦ f y v) x * Real.log (f x v))) +
      (∫ x, v 1 * (torusPartial 1 (fun y ↦ f y v) x * Real.log (f x v))) +
      (∫ x, v 2 * (torusPartial 2 (fun y ↦ f y v) x * Real.log (f x v))) := by
    refine (integral_add ((hint_term 0).add (hint_term 1)) (hint_term 2)).trans ?_
    congr 1; exact integral_add (hint_term 0) (hint_term 1)
  rw [heq, hadd012, hterm0 0, hterm0 1, hterm0 2]; ring

private lemma pointwise_eq_zero_of_nonpos_integral_eq_zero
    {g : UnitAddTorus (Fin 3) → ℝ} (hg_cont : Continuous g)
    (hg_nonpos : ∀ x, g x ≤ 0) (hg_int : ∫ x : UnitAddTorus (Fin 3), g x = 0) :
    ∀ x, g x = 0 := by
  have hint : Integrable (fun x : UnitAddTorus (Fin 3) ↦ -g x) volume :=
    hg_cont.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : (fun x : UnitAddTorus (Fin 3) ↦ -g x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ neg_nonneg.mpr (hg_nonpos x)) hint).mp
      (by rw [integral_neg, hg_int, neg_zero])
  have : Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 3))) :=
    isOpenPosMeasure_of_addLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  exact fun x ↦ neg_eq_zero.mp
    (congr_fun ((hg_cont.neg.ae_eq_iff_eq (μ := volume) continuous_const).mp hae) x)

private lemma entropy_dissipation_eq_zero_of_steady_vlasov {γ ν : ℝ} (hν : 0 < ν)
    {f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf_pos : ∀ x v, 0 < f x v) (hf_c1 : ∀ v, IsTorusC1 (fun x ↦ f x v))
    (hvlasov : ∀ x v, inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) +
      inner ℝ (F x v) (velGrad (f x) v) = ν * landauOperator γ f x v)
    (hint1 : Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2)))
    (hint2 : Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ (F p.1 p.2) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2)))
    (hibp : ∀ x, ∫ v : EuclideanSpace ℝ (Fin 3),
      inner ℝ (F x v) (velGrad (f x) v) * Real.log (f x v) = 0)
    (hcont : Continuous (fun x : UnitAddTorus (Fin 3) ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v)))
    (hnonpos : ∀ x,
      ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) ≤ 0) :
    ∀ x, ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) = 0 := by
  have hp1_zero : ∫ p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3),
      inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2)
      ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm _ hint1]
    simp_rw [integral_torus_transport_log_eq_zero hf_pos hf_c1]; exact integral_zero _ _
  have hp2_zero : ∫ p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3),
      inner ℝ (F p.1 p.2) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2)
      ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hint2]; simp_rw [hibp]; exact integral_zero _ _
  have hsum_eq : ∀ p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3),
      inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2) +
        inner ℝ (F p.1 p.2) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2) =
      ν * (landauOperator γ f p.1 p.2 * Real.log (f p.1 p.2)) := fun p ↦ by
    have hv := congr_arg (· * Real.log (f p.1 p.2)) (hvlasov p.1 p.2); linear_combination hv
  have hint_rhs : Integrable (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      landauOperator γ f p.1 p.2 * Real.log (f p.1 p.2)) :=
    ((hint1.add hint2).const_mul ν⁻¹).congr (Filter.Eventually.of_forall fun p ↦ by
      simp only [Pi.add_apply, hsum_eq p, inv_mul_cancel_left₀ hν.ne'])
  have hp_add : ∫ p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3),
      (inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2) +
        inner ℝ (F p.1 p.2) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2))
      ∂(volume.prod volume) =
      (∫ p, inner ℝ p.2 (unitTorusGrad (fun y ↦ f y p.2) p.1) * Real.log (f p.1 p.2)
        ∂(volume.prod volume)) +
      (∫ p, inner ℝ (F p.1 p.2) (velGrad (f p.1) p.2) * Real.log (f p.1 p.2)
        ∂(volume.prod volume)) := integral_add hint1 hint2
  have hp_rhs : ν * ∫ x : UnitAddTorus (Fin 3), ∫ v : EuclideanSpace ℝ (Fin 3),
      landauOperator γ f x v * Real.log (f x v) = 0 := by
    rw [← integral_prod _ hint_rhs, ← integral_const_mul,
      ← integral_congr_ae (Filter.Eventually.of_forall hsum_eq),
      hp_add, hp1_zero, hp2_zero, add_zero]
  exact pointwise_eq_zero_of_nonpos_integral_eq_zero hcont hnonpos
    ((mul_eq_zero.mp hp_rhs).resolve_left hν.ne')

/-- Step 1 for VML: every steady-state VML solution has identically vanishing Landau entropy
dissipation $\int_{\mathbb{R}^3} Q[f, f](x, v) \log f(x, v)\,dv = 0$ at every $x \in \mathbb{T}^3$.
-/
theorem vml_steady_entropy_dissipation_eq_zero {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B) :
    ∀ x, ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) = 0 :=
  entropy_dissipation_eq_zero_of_steady_vlasov hsol.nu_pos hsol.f_pos
    (fun v ↦ (hsol.f_spatial_c2 v).isTorusC1) hsol.vlasov_eq
    hsol.integrable_transport_entropy hsol.integrable_lorentz_entropy
    hsol.vel_ibp_entropy hsol.landau_entropy_cont hsol.landau_entropy_nonpos

/-- Step 1 for VPL: every steady-state VPL solution has identically vanishing Landau entropy
dissipation $\int_{\mathbb{R}^3} Q[f, f](x, v) \log f(x, v)\,dv = 0$ at every $x \in \mathbb{T}^3$.
-/
theorem vpl_steady_entropy_dissipation_eq_zero {γ ν ρ_ion f_init E_init f E φ}
    (hsol : IsSteadyVPLSolution γ ν ρ_ion f_init E_init f E φ) :
    ∀ x, ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) = 0 :=
  entropy_dissipation_eq_zero_of_steady_vlasov hsol.nu_pos hsol.f_pos
    (fun v ↦ (hsol.f_spatial_c2 v).isTorusC1) hsol.vlasov_eq
    hsol.integrable_transport_entropy hsol.integrable_electric_entropy
    hsol.vel_ibp_entropy hsol.landau_entropy_cont hsol.landau_entropy_nonpos

private lemma vandermonde_cubic_eq_zero {p3 p2 p1 p0 : ℝ}
    (ht : ∀ t : ℝ, p3 * t ^ 3 + p2 * t ^ 2 + p1 * t + p0 = 0) :
    p3 = 0 ∧ p2 = 0 ∧ p1 = 0 ∧ p0 = 0 := by
  have h0 := ht 0; have h1 := ht 1; have hm1 := ht (-1); have h2 := ht 2
  norm_num at h0 h1 hm1 h2; refine ⟨?_, ?_, ?_, h0⟩ <;> linarith

private lemma uniform_local_maxwellian_of_steady_vlasov {γ : ℝ}
    {f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {E B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf_pos : ∀ x v, 0 < f x v) (hf_c2 : ∀ v, IsTorusC2 (fun x ↦ f x v))
    (hf_diff : ∀ x, Differentiable ℝ (f x)) (hf_int : ∀ x, Integrable (f x))
    (hvlasov : ∀ x v,
      inner ℝ v (MeasureTheory.unitTorusGrad (fun y ↦ f y v) x) +
        inner ℝ (E x + cross3 v (B x)) (velGrad (f x) v) = 0)
    (hdiss0 : ∀ x v w, f x v * f x w *
      inner ℝ (landauScore f x v - landauScore f x w)
        (landauKernelApply γ (v - w) (landauScore f x v - landauScore f x w)) = 0) :
    ∃ (ρ : UnitAddTorus (Fin 3) → ℝ) (u_inf : EuclideanSpace ℝ (Fin 3)) (T_inf : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < T_inf ∧ IsTorusC2 ρ ∧
      (∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v) ∧
      (∀ x, MeasureTheory.unitTorusGrad (fun y ↦ Real.log (ρ y)) x =
        (1 / T_inf) • (E x + cross3 u_inf (B x))) := by
  have hloc : ∀ x, ∃ (r : ℝ) (vel : EuclideanSpace ℝ (Fin 3)) (temp : ℝ),
      0 < r ∧ 0 < temp ∧ ∀ v, f x v = maxwellian3D r vel temp v := fun x ↦
    isLocalMaxwellian_of_landauDissipation_zero (hf_pos x) (hf_diff x) (hf_int x) (hdiss0 x)
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let c : UnitAddTorus (Fin 3) → ℝ := fun x ↦
    (Real.log (f x e0) + Real.log (f x (-e0)) - 2 * Real.log (f x 0)) / 2
  let b : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    WithLp.toLp 2 fun i ↦ Real.log (f x (EuclideanSpace.single i 1)) - Real.log (f x 0) - c x
  let a : UnitAddTorus (Fin 3) → ℝ := fun x ↦ Real.log (f x 0)
  have hquad_params : ∀ x, ∃ (r : ℝ) (vel : EuclideanSpace ℝ (Fin 3)) (temp : ℝ),
      0 < r ∧ 0 < temp ∧ (∀ w, f x w = maxwellian3D r vel temp w) ∧
      (∀ w, Real.log (f x w) = a x + inner ℝ (b x) w + c x * ‖w‖ ^ 2) ∧
      b x = (1 / temp) • vel ∧ c x = -(2 * temp)⁻¹ := fun x ↦ by
    obtain ⟨r, vel, temp, hr, htemp, hfx⟩ := hloc x
    have hc_pos : 0 < r / (2 * Real.pi * temp) ^ (3 / 2 : ℝ) :=
      div_pos hr (Real.rpow_pos_of_pos (mul_pos (by positivity) htemp) _)
    let a₀ : ℝ := Real.log (r / (2 * Real.pi * temp) ^ (3 / 2 : ℝ)) - ‖vel‖ ^ 2 / (2 * temp)
    let b₀ : EuclideanSpace ℝ (Fin 3) := (1 / temp) • vel
    let c₀ : ℝ := -(2 * temp)⁻¹
    have hexact : ∀ w : EuclideanSpace ℝ (Fin 3),
        Real.log (f x w) = a₀ + inner ℝ b₀ w + c₀ * ‖w‖ ^ 2 := fun w ↦ by
      have hcomm : inner ℝ w vel = inner ℝ vel w := real_inner_comm _ _
      rw [hfx w, maxwellian3D_def, Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
        norm_sub_sq_real, hcomm]; dsimp only [a₀, b₀, c₀]
      rw [real_inner_smul_left]; field_simp [htemp.ne']; ring
    have ha_eq : a x = a₀ := by simpa [a] using hexact 0
    have hc_eq : c x = c₀ := by
      have h1 := hexact e0; have h2 := hexact (-e0); have h0 := hexact 0
      have he0 : ‖e0‖ ^ 2 = 1 := by simp [e0]
      have hne0 : ‖-e0‖ ^ 2 = 1 := by simp [e0]
      rw [he0] at h1; rw [hne0, inner_neg_right] at h2
      simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero] at h0
      dsimp only [c]; linarith
    have hb_eq : b x = b₀ := by
      ext i
      have hi := hexact (EuclideanSpace.single i 1); have h0 := hexact 0
      have hei : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by simp
      rw [hei] at hi
      simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero] at h0
      have hinner_i : inner ℝ b₀ (EuclideanSpace.single i (1 : ℝ)) = b₀ i := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases i <;> simp
      rw [hinner_i] at hi; simp only [b, hc_eq]; linarith
    exact ⟨r, vel, temp, hr, htemp, hfx,
      fun w ↦ by rw [ha_eq, hb_eq, hc_eq, hexact w], hb_eq, hc_eq⟩
  have hquad : ∀ x v, Real.log (f x v) = a x + inner ℝ (b x) v + c x * ‖v‖ ^ 2 := fun x v ↦ by
    obtain ⟨_, _, _, _, _, _, hq, _, _⟩ := hquad_params x; exact hq v
  have ha_c2 : IsTorusC2 a := (hf_c2 0).log fun x ↦ hf_pos x 0
  have hc_c2 : IsTorusC2 c := fun x₀ ↦
    ((((hf_c2 e0).log fun x ↦ hf_pos x e0) x₀).add
      (((hf_c2 (-e0)).log fun x ↦ hf_pos x (-e0)) x₀) |>.sub
        (contDiff_const.mul (((hf_c2 0).log fun x ↦ hf_pos x 0) x₀))).div_const 2
  have hb_c2 : IsTorusC2 b := fun x₀ ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦
        ((((hf_c2 (EuclideanSpace.single i 1)).log fun x ↦ hf_pos x _) x₀).sub (ha_c2 x₀)).sub
          (hc_c2 x₀))
  have hpoly : ∀ x v,
      inner ℝ v (unitTorusGrad c x) * ‖v‖ ^ 2 +
        (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * torusPartial i (fun y ↦ b y j) x) +
        inner ℝ v (unitTorusGrad a x + (2 * c x) • E x + cross3 (B x) (b x)) +
        inner ℝ (E x) (b x) = 0 := fun x v ↦ by
    have hlog_part (i : Fin 3) : torusPartial i (fun y ↦ f y v) x =
        f x v * (torusPartial i a x +
          (∑ j : Fin 3, v j * torusPartial i (fun y ↦ b y j) x) +
          torusPartial i c x * ‖v‖ ^ 2) := by
      have hexp_eq : (fun y ↦ f y v) =
          fun y ↦ Real.exp (a y + (∑ j ∈ Finset.univ, v j * b y j) + c y * ‖v‖ ^ 2) := by
        ext y; rw [← Real.exp_log (hf_pos y v), hquad y v, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      rw [hexp_eq]; simp only [torusPartial_def, torusFDeriv_def]
      let φ_lift : EuclideanSpace ℝ (Fin 3) → ℝ := fun h ↦
        a (x + toUnitAddTorus h) +
          (∑ j ∈ Finset.univ, v j * b (x + toUnitAddTorus h) j) +
          c (x + toUnitAddTorus h) * ‖v‖ ^ 2
      have hda : HasFDerivAt (fun h ↦ a (x + toUnitAddTorus h)) (torusFDeriv a x) 0 := by
        rw [torusFDeriv_def]; exact ((ha_c2.isTorusC1 x).differentiable one_ne_zero 0).hasFDerivAt
      have hdc : HasFDerivAt (fun h ↦ c (x + toUnitAddTorus h) * ‖v‖ ^ 2)
          ((‖v‖ ^ 2) • torusFDeriv c x) 0 := by
        rw [torusFDeriv_def]
        simpa [mul_comm] using
          (((hc_c2.isTorusC1 x).differentiable one_ne_zero 0).hasFDerivAt).mul_const (‖v‖ ^ 2)
      have hdbj (j : Fin 3) : HasFDerivAt (fun h ↦ v j * b (x + toUnitAddTorus h) j)
          ((v j) • torusFDeriv (fun y ↦ b y j) x) 0 := by
        rw [torusFDeriv_def]
        simpa using
          (((hb_c2.coord j).isTorusC1 x).differentiable one_ne_zero 0).hasFDerivAt.const_mul (v j)
      have hdb : HasFDerivAt (fun h ↦ ∑ j ∈ Finset.univ, v j * b (x + toUnitAddTorus h) j)
          (∑ j ∈ Finset.univ, (v j) • torusFDeriv (fun y ↦ b y j) x) 0 := by
        have h1 : (fun h ↦ ∑ j ∈ Finset.univ, v j * b (x + toUnitAddTorus h) j) =
            fun h ↦ (v 0 * b (x + toUnitAddTorus h) 0 + v 1 * b (x + toUnitAddTorus h) 1) +
              v 2 * b (x + toUnitAddTorus h) 2 := by ext h; rw [Fin.sum_univ_three]
        rw [h1, Fin.sum_univ_three]; exact ((hdbj 0).add (hdbj 1)).add (hdbj 2)
      have hsum_d : HasFDerivAt φ_lift ((torusFDeriv a x +
          ∑ j ∈ Finset.univ, (v j) • torusFDeriv (fun y ↦ b y j) x) +
          (‖v‖ ^ 2) • torusFDeriv c x) 0 := (hda.add hdb).add hdc
      have hexp_d := (Real.hasDerivAt_exp (φ_lift 0)).comp_hasFDerivAt 0 hsum_d
      have hφ0_eq : Real.exp (φ_lift 0) = f x v := by
        have h1 := congr_fun hexp_eq x; simpa [φ_lift] using h1.symm
      change (fderiv ℝ (Real.exp ∘ φ_lift) 0) (EuclideanSpace.single i 1) = _
      rw [hexp_d.fderiv, smul_apply, smul_eq_mul, hφ0_eq]
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, torusFDeriv_def,
        mul_comm (f x v)]; ring
    have hspatial : inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) =
        f x v * (inner ℝ v (unitTorusGrad c x) * ‖v‖ ^ 2 +
          (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * torusPartial i (fun y ↦ b y j) x) +
          inner ℝ v (unitTorusGrad a x)) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, unitTorusGrad_apply_eq_torusPartial,
        hlog_part, Fin.sum_univ_three]; ring
    have hvel : velGrad (f x) v = f x v • (b x + (2 * c x) • v) := by
      obtain ⟨r, vel, temp, _, htemp, hfx, _, hb_eq, hc_eq⟩ := hquad_params x
      have heq : f x = maxwellian3D r vel temp := funext hfx
      rw [heq, velGrad_maxwellian3D, ← hfx v, hb_eq, hc_eq]
      ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [htemp.ne']; ring
    have hlorentz : inner ℝ (E x + cross3 v (B x)) (velGrad (f x) v) =
        f x v * (inner ℝ v ((2 * c x) • E x + cross3 (B x) (b x)) + inner ℝ (E x) (b x)) := by
      have hcr0 : inner ℝ (cross3 v (B x)) v = 0 := by
        rw [real_inner_comm]; exact inner_cross3_left v (B x)
      rw [hvel, inner_smul_right]; congr 1
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        hcr0, inner_cross3_swap, inner_add_right, inner_smul_right, real_inner_comm (E x) v]; ring
    have hv := hvlasov x v; rw [hspatial, hlorentz] at hv
    have hfac : f x v * (inner ℝ v (unitTorusGrad c x) * ‖v‖ ^ 2 +
        (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * torusPartial i (fun y ↦ b y j) x) +
        inner ℝ v (unitTorusGrad a x + (2 * c x) • E x + cross3 (B x) (b x)) +
        inner ℝ (E x) (b x)) = 0 := by
      rw [add_assoc (unitTorusGrad a x), inner_add_right]; linarith
    exact (mul_eq_zero.mp hfac).resolve_left (hf_pos x v).ne'
  have hdeg : ∀ x v,
      inner ℝ v (MeasureTheory.unitTorusGrad c x) * ‖v‖ ^ 2 = 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * torusPartial i (fun y ↦ b y j) x) = 0 ∧
      inner ℝ v (MeasureTheory.unitTorusGrad a x + (2 * c x) • E x + cross3 (B x) (b x)) = 0 :=
    fun x v ↦ by
      obtain ⟨h3, h2, h1, _⟩ := vandermonde_cubic_eq_zero
        (p3 := inner ℝ v (MeasureTheory.unitTorusGrad c x) * ‖v‖ ^ 2)
        (p2 := ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * torusPartial i (fun y ↦ b y j) x)
        (p1 := inner ℝ v (MeasureTheory.unitTorusGrad a x + (2 * c x) • E x + cross3 (B x) (b x)))
        (p0 := inner ℝ (E x) (b x))
        (fun t ↦ by
          have htv := hpoly x (t • v)
          simp only [inner_smul_left, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at htv ⊢
          linear_combination htv)
      exact ⟨h3, h2, h1⟩
  have inner_single_three (i : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) w = w i := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases i <;> simp
  have hc_const : ∀ x y, c x = c y :=
    eq_const_of_torusPartial_eq_zero hc_c2.isTorusC1 fun i x ↦ by
      have h3 := (hdeg x (EuclideanSpace.single i 1)).1
      have hn1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by simp
      rw [hn1, mul_one, inner_single_three, unitTorusGrad_apply_eq_torusPartial] at h3; exact h3
  have hb_diag0 : ∀ i x, torusPartial i (fun y ↦ b y i) x = 0 := fun i x ↦ by
    have h2 := (hdeg x (EuclideanSpace.single i 1)).2.1
    simp only [Fin.sum_univ_three, single_three_apply] at h2
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, one_ne_zero, zero_ne_one,
        (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
        one_mul, zero_mul, add_zero, zero_add] at h2 <;>
      exact h2
  have hb_killing : ∀ i j x,
      torusPartial i (fun y ↦ b y j) x + torusPartial j (fun y ↦ b y i) x = 0 := fun i j x ↦ by
    by_cases hij : i = j
    · subst hij; linarith [hb_diag0 i x]
    · have h2 := (hdeg x (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)).2.1
      have hdi := hb_diag0 i x; have hdj := hb_diag0 j x
      simp only [Fin.sum_univ_three, PiLp.add_apply, single_three_apply] at h2
      fin_cases i <;> fin_cases j <;> simp at hij h2 hdi hdj ⊢ <;> linarith
  have hb_part0 : ∀ i j x, torusPartial i (fun y ↦ b y j) x = 0 := fun i j x ↦ by
    have hibp1 := integral_torusPartial_mul
      ((hb_c2.isTorusC1).coord i) ((hb_c2.coord j).isTorusC1_torusPartial j) i
    have hibp2 := integral_torusPartial_mul
      ((hb_c2.isTorusC1).coord i) ((hb_c2.coord j).isTorusC1_torusPartial i) j
    have hcomm : (fun y ↦ b y i * torusPartial i (torusPartial j (fun z ↦ b z j)) y) =
        fun y ↦ b y i * torusPartial j (torusPartial i (fun z ↦ b z j)) y :=
      funext fun y ↦ by rw [torusPartial_comm (hb_c2.coord j) i j y]
    have hdiag_int : ∫ y : UnitAddTorus (Fin 3),
        torusPartial i (fun z ↦ b z j) y * torusPartial j (fun z ↦ b z i) y = 0 := by
      have h0 : ∫ y : UnitAddTorus (Fin 3),
          torusPartial i (fun z ↦ b z i) y * torusPartial j (fun z ↦ b z j) y = 0 := by
        simp [hb_diag0]
      have hmul : (fun y : UnitAddTorus (Fin 3) ↦
          torusPartial i (fun z ↦ b z j) y * torusPartial j (fun z ↦ b z i) y) =
          fun y ↦ torusPartial j (fun z ↦ b z i) y * torusPartial i (fun z ↦ b z j) y :=
        funext fun _ ↦ mul_comm _ _
      rw [h0, hcomm] at hibp1; rw [hmul, hibp2, ← hibp1]
    have hsq_eq : (fun y : UnitAddTorus (Fin 3) ↦ (torusPartial i (fun z ↦ b z j) y) ^ 2) =
        fun y ↦ -(torusPartial i (fun z ↦ b z j) y * torusPartial j (fun z ↦ b z i) y) :=
      funext fun y ↦ by
        have hk := hb_killing i j y; linear_combination torusPartial i (fun z ↦ b z j) y * hk
    have hpt := pointwise_eq_zero_of_nonpos_integral_eq_zero
      (((hb_c2.isTorusC1.coord j).continuous_torusPartial i).pow 2).neg
      (fun y ↦ neg_nonpos.mpr (sq_nonneg _))
      (by simp only [Pi.neg_apply, Pi.pow_apply, integral_neg, hsq_eq, hdiag_int, neg_zero]) x
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp hpt)
  have hb_const : ∀ x y, b x = b y := fun x y ↦ by
    ext j; exact eq_const_of_torusPartial_eq_zero (hb_c2.isTorusC1.coord j) (hb_part0 · j) x y
  obtain ⟨_, _, temp₀, _, htemp₀, _, _, _, hc0_eq⟩ := hquad_params 0
  let T_inf : ℝ := -(2 * c 0)⁻¹
  have hT_inf_pos : 0 < T_inf := by
    dsimp only [T_inf]; rw [hc0_eq]; have : -(2 * -(2 * temp₀)⁻¹)⁻¹ = temp₀ := by field_simp
    linarith
  let u_inf : EuclideanSpace ℝ (Fin 3) := T_inf • b 0
  let ρ : UnitAddTorus (Fin 3) → ℝ := fun x ↦
    Real.exp (a x + (T_inf / 2) * ‖b 0‖ ^ 2) * (2 * Real.pi * T_inf) ^ (3 / 2 : ℝ)
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos (by positivity) hT_inf_pos) _)
  have hρ_c2 : IsTorusC2 ρ := fun x₀ ↦
    (Real.contDiff_exp.comp ((ha_c2 x₀).add contDiff_const)).mul contDiff_const
  have hc0_ne : c 0 ≠ 0 := by rw [hc0_eq]; exact neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hmaxw_all : ∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v := fun x v ↦ by
    have hfv : f x v = Real.exp (a x + inner ℝ (b 0) v + c 0 * ‖v‖ ^ 2) := by
      rw [← hb_const x 0, ← hc_const x 0, ← hquad x v, Real.exp_log (hf_pos x v)]
    have hsq : -‖v - u_inf‖ ^ 2 / (2 * T_inf) =
        inner ℝ (b 0) v + c 0 * ‖v‖ ^ 2 - (T_inf / 2) * ‖b 0‖ ^ 2 := by
      have hnorm : ‖v - u_inf‖ ^ 2 = ‖v‖ ^ 2 - 2 * T_inf * inner ℝ (b 0) v +
          T_inf ^ 2 * ‖b 0‖ ^ 2 := by
        dsimp only [u_inf]; rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v (b 0),
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hc0_T : c 0 = -(2 * T_inf)⁻¹ := by dsimp only [T_inf]; field_simp [hc0_ne]
      rw [hnorm, hc0_T]; field_simp [hT_inf_pos.ne']; ring
    have h2piT_ne : (2 * Real.pi * T_inf) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (by positivity) hT_inf_pos) _).ne'
    rw [hfv, maxwellian3D_def, hsq]; dsimp only [ρ]
    rw [mul_div_cancel_right₀ _ h2piT_ne, ← Real.exp_add]; congr 1; ring
  have hforce : ∀ x, unitTorusGrad (fun y ↦ Real.log (ρ y)) x =
      (1 / T_inf) • (E x + cross3 u_inf (B x)) := fun x ↦ by
    ext i
    have hgrad_i : unitTorusGrad a x i + ((2 * c x) • E x + cross3 (B x) (b x)) i = 0 := by
      have h1 := (hdeg x (EuclideanSpace.single i 1)).2.2
      rw [inner_single_three, add_assoc (unitTorusGrad a x), PiLp.add_apply] at h1; exact h1
    have hlogρ : (fun y ↦ Real.log (ρ y)) = fun y ↦ a y +
        ((T_inf / 2) * ‖b 0‖ ^ 2 + Real.log ((2 * Real.pi * T_inf) ^ (3 / 2 : ℝ))) :=
      funext fun y ↦ by
        dsimp only [ρ]
        rw [Real.log_mul (Real.exp_pos _).ne'
          (Real.rpow_pos_of_pos (mul_pos (by positivity) hT_inf_pos) _).ne', Real.log_exp]; ring
    have hgrad_logρ : unitTorusGrad (fun y ↦ Real.log (ρ y)) x i = unitTorusGrad a x i := by
      rw [hlogρ]; simp only [unitTorusGrad_apply_eq_torusPartial, torusPartial_def, torusFDeriv_def]
      rw [((((ha_c2.isTorusC1 x).differentiable one_ne_zero 0).hasFDerivAt).add_const _).fderiv]
    have hc_val : 2 * c x = -(1 / T_inf) := by
      rw [hc_const x 0]; dsimp only [T_inf]; field_simp [hc0_ne]
    have hb_val : b x = (1 / T_inf) • u_inf := by
      rw [hb_const x 0]; dsimp only [u_inf]
      rw [smul_smul, one_div_mul_cancel hT_inf_pos.ne', one_smul]
    have hcross_val : cross3 (B x) (b x) = -((1 / T_inf) • cross3 u_inf (B x)) := by
      rw [hb_val, cross3_smul_right, ← cross3_anticomm, smul_neg]
    rw [hgrad_logρ]; rw [hc_val, hcross_val] at hgrad_i
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hgrad_i ⊢; linarith
  exact ⟨ρ, u_inf, T_inf, hρ_pos, hT_inf_pos, hρ_c2, hmaxw_all, hforce⟩

private lemma steady_vlasov_uniform_of_entropy_zero {γ ν : ℝ}
    {f : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {E B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf_pos : ∀ x v, 0 < f x v) (hf_c2 : ∀ v, IsTorusC2 (fun x ↦ f x v))
    (hf_diff : ∀ x, Differentiable ℝ (f x)) (hf_int : ∀ x, Integrable (f x))
    (hvlasov : ∀ x v, inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) +
      inner ℝ (E x + cross3 v (B x)) (velGrad (f x) v) = ν * landauOperator γ f x v)
    (hent : ∀ x, ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) = 0)
    (hdiss_of_ent : ∀ x,
      (∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v)) = 0 →
      ∀ v w, f x v * f x w * inner ℝ (landauScore f x v - landauScore f x w)
        (landauKernelApply γ (v - w) (landauScore f x v - landauScore f x w)) = 0) :
    ∃ (ρ : UnitAddTorus (Fin 3) → ℝ) (u_inf : EuclideanSpace ℝ (Fin 3)) (T_inf : ℝ),
      (∀ x, 0 < ρ x) ∧ 0 < T_inf ∧ IsTorusC2 ρ ∧
      (∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v) ∧
      (∀ x, unitTorusGrad (fun y ↦ Real.log (ρ y)) x =
        (1 / T_inf) • (E x + cross3 u_inf (B x))) := by
  have hdiss0 := fun x ↦ hdiss_of_ent x (hent x)
  have hloc := fun x ↦ isLocalMaxwellian_of_landauDissipation_zero (hf_pos x)
    (hf_diff x) (hf_int x) (hdiss0 x)
  have hvlasov0 : ∀ x v, inner ℝ v (unitTorusGrad (fun y ↦ f y v) x) +
      inner ℝ (E x + cross3 v (B x)) (velGrad (f x) v) = 0 := fun x v ↦ by
    obtain ⟨r, vel, temp, _, _, hfx⟩ := hloc x
    rw [hvlasov x v, landauOperator_eq_zero_of_slice_maxwellian3D γ r vel temp hfx v, mul_zero]
  exact uniform_local_maxwellian_of_steady_vlasov hf_pos hf_c2 hf_diff hf_int hvlasov0 hdiss0

/-- Steps 1--3 for the Vlasov--Maxwell--Landau system: every steady-state VML solution has
identically vanishing Landau entropy dissipation and is a local Maxwellian with spatially uniform
temperature $T_\infty > 0$ and uniform bulk velocity $u_\infty \in \mathbb{R}^3$ satisfying the
force-balance law $\nabla_x \log \rho = T_\infty^{-1}(E + u_\infty \times B)$. -/
theorem vml_steady_local_maxwellian_uniform {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B) :
    (∀ x, ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) = 0) ∧
      ∃ (ρ : UnitAddTorus (Fin 3) → ℝ) (u_inf : EuclideanSpace ℝ (Fin 3)) (T_inf : ℝ),
        (∀ x, 0 < ρ x) ∧ 0 < T_inf ∧ IsTorusC2 ρ ∧
        (∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v) ∧
        (∀ x, unitTorusGrad (fun y ↦ Real.log (ρ y)) x =
          (1 / T_inf) • (E x + cross3 u_inf (B x))) :=
  ⟨vml_steady_entropy_dissipation_eq_zero hsol,
    steady_vlasov_uniform_of_entropy_zero hsol.f_pos hsol.f_spatial_c2 hsol.f_vel_diff
      hsol.f_vel_int hsol.vlasov_eq (vml_steady_entropy_dissipation_eq_zero hsol)
      hsol.landau_dissipation_eq_zero_of_entropy_eq_zero⟩

/-- Steps 1--3 for the electrostatic Vlasov--Poisson--Landau system: every steady-state VPL
solution has identically vanishing Landau entropy dissipation and is a local Maxwellian with
spatially uniform temperature $T_\infty > 0$ and uniform bulk velocity $u_\infty \in \mathbb{R}^3$
satisfying the electrostatic force-balance law $\nabla_x \log \rho = T_\infty^{-1} E$. -/
theorem vpl_steady_local_maxwellian_uniform {γ ν ρ_ion f_init E_init f E φ}
    (hsol : IsSteadyVPLSolution γ ν ρ_ion f_init E_init f E φ) :
    (∀ x, ∫ v : EuclideanSpace ℝ (Fin 3), landauOperator γ f x v * Real.log (f x v) = 0) ∧
      ∃ (ρ : UnitAddTorus (Fin 3) → ℝ) (u_inf : EuclideanSpace ℝ (Fin 3)) (T_inf : ℝ),
        (∀ x, 0 < ρ x) ∧ 0 < T_inf ∧ IsTorusC2 ρ ∧
        (∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v) ∧
        (∀ x, unitTorusGrad (fun y ↦ Real.log (ρ y)) x = (1 / T_inf) • E x) := by
  have hent := vpl_steady_entropy_dissipation_eq_zero hsol
  obtain ⟨ρ, u_inf, T_inf, hρ, hT, hρ_c2, hmaxw, hforce⟩ :=
    steady_vlasov_uniform_of_entropy_zero (B := fun _ ↦ 0) hsol.f_pos hsol.f_spatial_c2
      hsol.f_vel_diff hsol.f_vel_int
      (fun x v ↦ by rw [cross3_zero_right, add_zero]; exact hsol.vlasov_eq x v)
      hent hsol.landau_dissipation_eq_zero_of_entropy_eq_zero
  exact ⟨hent, ρ, u_inf, T_inf, hρ, hT, hρ_c2, hmaxw,
    fun x ↦ by rw [hforce x, cross3_zero_right, add_zero]⟩

end SteadyStateUniformity
end Papers.arxiv_2603_25832
