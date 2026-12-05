module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2605_01873.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Twist versus Transverse Amplitude Sheath and Zero-Twist Integrable Vorticity

Formalizes the geometric coupling between longitudinal vorticity-magnitude variation and
directional twist for divergence-free three-dimensional vector fields, the two-sided comparison of
the critical dissipative layer-cake functional $\widehat{\mathfrak{Q}}_{3/2,I}^{\mathrm{diss}}$
against the directional twist functional $\mathcal{T}$ and transverse amplitude sheath functional
$\mathcal{S}_\perp$, and the Liouville-type rigidity theorem showing that every continuous
$L^q(\mathbb{R}^3)$ ($1 \le q < \infty$) distributionally divergence-free vector field with
vanishing directional gradient on $\{f > 0\}$ vanishes identically (`arXiv:2605.01873v3`).

## Main declarations
* `inner_vorticityDirVec_grad_norm_eq_neg_mul_spatialDiv`,
  `inner_vorticityDir_grad_vorticityMag`
* `sq_spatialDiv_vorticityDirVec_le_two_mul_velGradNormSq`,
  `sq_spatialDiv_vorticityDir_le_two_mul_velGradNormSq`
* `gradParallel`, `gradPerp`, `inner_gradParallel_gradPerp_eq_zero`,
  `norm_grad_vorticityMag_sq_eq`, `norm_gradParallel_sq_le`
* `twistFunctional`, `twistFunctionalReal`, `perpSheathFunctional`, `perpSheathFunctionalReal`
* `twist_sheath_dissipative_bounds`, `dissipativeLayerCake_three_halves_ne_top_iff`,
  `twist_sheath_dissipative_bounds_real`
* `eq_zero_of_continuous_memLp_divFree_weakZeroTwist`,
  `eq_zero_of_continuous_memLp_divFree_zero_twist`,
  `isDistributionalDivFreeOn_univ_of_spatialDiv_eq_zero`,
  `eq_zero_of_contDiff_memLp_spatialDiv_eq_zero_zero_twist`,
  `exists_contDiff_divFree_zero_twist_ne_zero`

## Source correspondence
* `\label{prop:twist-sheath}` — `inner_vorticityDirVec_grad_norm_eq_neg_mul_spatialDiv`,
  `inner_vorticityDir_grad_vorticityMag`,
  `sq_spatialDiv_vorticityDirVec_le_two_mul_velGradNormSq`,
  `sq_spatialDiv_vorticityDir_le_two_mul_velGradNormSq`, `gradParallel`, `gradPerp`,
  `norm_grad_vorticityMag_sq_eq`, `twistFunctional`, `twistFunctionalReal`,
  `perpSheathFunctional`, `perpSheathFunctionalReal`, `twist_sheath_dissipative_bounds`,
  `twist_sheath_dissipative_bounds_real`
* `\label{lem:zerotwist}` — `eq_zero_of_continuous_memLp_divFree_weakZeroTwist`,
  `eq_zero_of_continuous_memLp_divFree_zero_twist`,
  `eq_zero_of_contDiff_memLp_spatialDiv_eq_zero_zero_twist`,
  `exists_contDiff_divFree_zero_twist_ne_zero`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace
  Topology

/-! ### 1. Pointwise longitudinal-amplitude identity and unit-direction divergence bound -/

private lemma norm_vorticityDirVec_eq_one {Ω : Vec3 → Vec3} {x : Vec3} (hpos : 0 < ‖Ω x‖) :
    ‖vorticityDirVec Ω x‖ = 1 := by
  rw [vorticityDirVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private lemma differentiableAt_vorticityDirVec {Ω : Vec3 → Vec3} {x : Vec3}
    (hΩ : ContDiff ℝ 1 Ω) (hpos : 0 < ‖Ω x‖) :
    DifferentiableAt ℝ (vorticityDirVec Ω) x := by
  have hΩd : DifferentiableAt ℝ Ω x := (hΩ.differentiable one_ne_zero) x
  have hnd := hasFDerivAt_norm_comp_of_ne_zero hΩd (norm_pos_iff.mp hpos)
  have heq : vorticityDirVec Ω = fun y ↦ (‖Ω y‖)⁻¹ • Ω y := funext (vorticityDirVec_def Ω)
  rw [heq]
  exact (hnd.differentiableAt.inv hpos.ne').smul hΩd

/-- For any $C^1$ vector field $\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ satisfying
$\mathrm{div}\,\Omega(x) = 0$ and $\|\Omega(x)\| > 0$, the directional derivative of the amplitude
$y \mapsto \|\Omega(y)\|$ along the unit direction $\xi(x) = \|\Omega(x)\|^{-1}\Omega(x)$ satisfies
$\langle \xi(x), \nabla\|\Omega\|(x) \rangle = -\|\Omega(x)\|\,\mathrm{div}\,\xi(x)$. -/
theorem inner_vorticityDirVec_grad_norm_eq_neg_mul_spatialDiv {Ω : Vec3 → Vec3} {x : Vec3}
    (hΩ : ContDiff ℝ 1 Ω) (hdiv : spatialDiv Ω x = 0) (hpos : 0 < ‖Ω x‖) :
    ⟪vorticityDirVec Ω x, ∇ (fun y ↦ ‖Ω y‖) x⟫ =
      -‖Ω x‖ * spatialDiv (vorticityDirVec Ω) x := by
  have hΩd : DifferentiableAt ℝ Ω x := (hΩ.differentiable one_ne_zero) x
  have hnd : DifferentiableAt ℝ (fun y ↦ ‖Ω y‖) x :=
    (hasFDerivAt_norm_comp_of_ne_zero hΩd (norm_pos_iff.mp hpos)).differentiableAt
  have hdir_d : DifferentiableAt ℝ (vorticityDirVec Ω) x :=
    differentiableAt_vorticityDirVec hΩ hpos
  have hopen : IsOpen {y : Vec3 | 0 < ‖Ω y‖} :=
    isOpen_lt continuous_const (continuous_norm.comp hΩ.continuous)
  have hnhds : {y : Vec3 | 0 < ‖Ω y‖} ∈ 𝓝 x := hopen.mem_nhds hpos
  have hprod : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ Ω y i) x (single i 1) =
        vorticityDirVec Ω x i * ∇ (fun y ↦ ‖Ω y‖) x i +
          ‖Ω x‖ * fderiv ℝ (fun y ↦ vorticityDirVec Ω y i) x (single i 1) := fun i ↦ by
    have hev : (fun y ↦ Ω y i) =ᶠ[𝓝 x] fun y ↦ ‖Ω y‖ * vorticityDirVec Ω y i := by
      filter_upwards [hnhds] with y (hy : 0 < ‖Ω y‖)
      rw [vorticityDirVec_apply, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
    have hdir_i : DifferentiableAt ℝ (fun y ↦ vorticityDirVec Ω y i) x :=
      (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hdir_d
    rw [hev.fderiv_eq, fderiv_fun_mul hnd hdir_i]
    simp only [add_apply, smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
    ring
  have hsum := hdiv
  rw [spatialDiv_apply] at hsum
  simp_rw [hprod] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← spatialDiv_apply] at hsum
  have hinner : ⟪vorticityDirVec Ω x, ∇ (fun y ↦ ‖Ω y‖) x⟫ =
      ∑ i : Fin 3, vorticityDirVec Ω x i * ∇ (fun y ↦ ‖Ω y‖) x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  linarith

/-- Space-time vorticity specialization of the longitudinal-amplitude identity: for any $C^2$
velocity field $u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ and space-time point $z$ with
$f(z) = \|\omega(z)\| > 0$, one has
$\langle \xi(z), \nabla_x f(z) \rangle = -f(z)\,\mathrm{div}_x \xi(z)$. -/
theorem inner_vorticityDir_grad_vorticityMag {u : Spacetime3 → Vec3} {z : Spacetime3}
    (hu : ContDiff ℝ 2 u) (hpos : 0 < vorticityMag u z) :
    ⟪vorticityDir u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ =
      -vorticityMag u z * spatialDiv (fun y ↦ vorticityDir u (y, z.2)) z.1 := by
  have hu_slice : ContDiff ℝ 2 (fun y ↦ u (y, z.2)) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  let ωs : Vec3 → Vec3 := vecCurl (fun y ↦ u (y, z.2))
  have hω_cd : ContDiff ℝ 1 ωs := hu_slice.vecCurl (m := 1) (by norm_num)
  have hω_div : spatialDiv ωs z.1 = 0 := spatialDiv_vecCurl_eq_zero hu_slice z.1
  have hω_eq : (fun y ↦ vorticity u (y, z.2)) = ωs := funext fun y ↦ vorticity_def u (y, z.2)
  have hmag_eq : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖ωs y‖ :=
    funext fun y ↦ (vorticityMag_def u (y, z.2)).trans (congr_arg norm (vorticity_def u (y, z.2)))
  have hdir_eq : (fun y ↦ vorticityDir u (y, z.2)) = vorticityDirVec ωs :=
    funext fun y ↦ (vorticityDir_eq_vorticityDirVec u (y, z.2)).trans (by rw [hω_eq])
  have hpos_ω : 0 < ‖ωs z.1‖ := by
    have hz : vorticityMag u z = ‖ωs z.1‖ := congr_fun hmag_eq z.1
    rwa [← hz]
  have hid := inner_vorticityDirVec_grad_norm_eq_neg_mul_spatialDiv hω_cd hω_div hpos_ω
  have hdir_z : vorticityDir u z = vorticityDirVec ωs z.1 := congr_fun hdir_eq z.1
  have hmag_z : vorticityMag u z = ‖ωs z.1‖ := congr_fun hmag_eq z.1
  rwa [← hdir_z, ← hmag_eq, ← hmag_z, ← hdir_eq] at hid

/-- Pointwise divergence–gradient inequality for normalized direction fields in $\mathbb{R}^3$:
for any $C^1$ vector field $\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ with $\|\Omega(x)\| > 0$,
$(\mathrm{div}\,\xi(x))^2 \le 2\,\|\nabla\xi(x)\|_{\mathrm{HS}}^2$ where
$\xi = \|\Omega\|^{-1}\Omega$. -/
theorem sq_spatialDiv_vorticityDirVec_le_two_mul_velGradNormSq {Ω : Vec3 → Vec3} {x : Vec3}
    (hΩ : ContDiff ℝ 1 Ω) (hpos : 0 < ‖Ω x‖) :
    spatialDiv (vorticityDirVec Ω) x ^ 2 ≤
      2 * velGradNormSq (spatialGradVec (vorticityDirVec Ω) x) := by
  let ξ : Vec3 := vorticityDirVec Ω x
  let M : VelGrad3 := spatialGradVec (vorticityDirVec Ω) x
  have hdir_d : DifferentiableAt ℝ (vorticityDirVec Ω) x :=
    differentiableAt_vorticityDirVec hΩ hpos
  have hunit_sq : ∑ i : Fin 3, ξ i ^ 2 = 1 := by
    have hn : ‖ξ‖ ^ 2 = 1 := by rw [norm_vorticityDirVec_eq_one hpos, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]] at hn
  have hopen : IsOpen {y : Vec3 | 0 < ‖Ω y‖} :=
    isOpen_lt continuous_const (continuous_norm.comp hΩ.continuous)
  have hnhds : {y : Vec3 | 0 < ‖Ω y‖} ∈ 𝓝 x := hopen.mem_nhds hpos
  have horth : ∀ j : Fin 3, ∑ i : Fin 3, ξ i * M i j = 0 := fun j ↦ by
    have hev : (fun y ↦ ∑ i : Fin 3, vorticityDirVec Ω y i ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hnhds] with y (hy : 0 < ‖Ω y‖)
      have hn : ‖vorticityDirVec Ω y‖ ^ 2 = 1 := by rw [norm_vorticityDirVec_eq_one hy, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]] at hn
    have hdir_i : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ vorticityDirVec Ω y i) x := fun i ↦
      (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hdir_d
    have hfd0 : fderiv ℝ (fun y ↦ ∑ i : Fin 3, vorticityDirVec Ω y i ^ 2) x (single j 1) = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [fderiv_fun_sum fun i _ ↦ (hdir_i i).fun_pow 2, sum_apply] at hfd0
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ vorticityDirVec Ω y i ^ 2) x (single j 1) =
          2 * (ξ i * M i j) := fun i ↦ by
      have hsq : (fun y ↦ vorticityDirVec Ω y i ^ 2) =
          fun y ↦ vorticityDirVec Ω y i * vorticityDirVec Ω y i := funext fun y ↦ sq _
      rw [hsq, fderiv_fun_mul (hdir_i i) (hdir_i i)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hm : M i j = fderiv ℝ (fun y ↦ vorticityDirVec Ω y i) x (single j 1) := by
        change spatialGradVec (vorticityDirVec Ω) x i j = _
        rw [spatialGradVec_apply, gradient_apply_eq_fderiv]
      rw [← hm]
      change vorticityDirVec Ω x i * M i j + vorticityDirVec Ω x i * M i j = 2 * (ξ i * M i j)
      ring
    simp_rw [hterm, ← Finset.mul_sum] at hfd0
    linarith
  let P : Fin 3 × Fin 3 → ℝ := fun p ↦ (if p.1 = p.2 then (1 : ℝ) else 0) - ξ p.1 * ξ p.2
  let Q : Fin 3 × Fin 3 → ℝ := fun p ↦ M p.1 p.2
  have hdiv_eq : spatialDiv (vorticityDirVec Ω) x = ∑ p : Fin 3 × Fin 3, P p * Q p := by
    rw [Fintype.sum_prod_type]
    have hdiag : spatialDiv (vorticityDirVec Ω) x = ∑ i : Fin 3, M i i := by
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = spatialGradVec (vorticityDirVec Ω) x i i
      rw [spatialGradVec_apply, gradient_apply_eq_fderiv]
    rw [hdiag]
    have hsub : (∑ x_1 : Fin 3, ∑ x_2 : Fin 3, P (x_1, x_2) * Q (x_1, x_2)) =
        (∑ i : Fin 3, M i i) - ∑ j : Fin 3, ξ j * (∑ i : Fin 3, ξ i * M i j) := by
      simp only [P, Q, Fin.sum_univ_three, Fin.isValue]
      norm_num
      ring
    rw [hsub]
    simp_rw [horth, mul_zero, Finset.sum_const_zero, sub_zero]
  have hP_sq : ∑ p : Fin 3 × Fin 3, P p ^ 2 = 2 := by
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_three] at hunit_sq
    simp only [P, Fin.sum_univ_three, Fin.isValue]
    norm_num
    nlinarith [hunit_sq]
  have hQ_sq : ∑ p : Fin 3 × Fin 3, Q p ^ 2 = velGradNormSq M := by
    rw [Fintype.sum_prod_type, velGradNormSq_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3)) P Q
  rwa [← hdiv_eq, hP_sq, hQ_sq] at hcs

/-- Space-time specialization of the unit-direction divergence–gradient inequality: for any $C^2$
velocity field $u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ and space-time point $z$ with
$f(z) = \|\omega(z)\| > 0$,
$(\mathrm{div}_x \xi(z))^2 \le 2\,\|\nabla_x \xi(z)\|_{\mathrm{HS}}^2$. -/
theorem sq_spatialDiv_vorticityDir_le_two_mul_velGradNormSq {u : Spacetime3 → Vec3}
    {z : Spacetime3} (hu : ContDiff ℝ 2 u) (hpos : 0 < vorticityMag u z) :
    spatialDiv (fun y ↦ vorticityDir u (y, z.2)) z.1 ^ 2 ≤
      2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  have hu_slice : ContDiff ℝ 2 (fun y ↦ u (y, z.2)) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  let ωs : Vec3 → Vec3 := vecCurl (fun y ↦ u (y, z.2))
  have hω_cd : ContDiff ℝ 1 ωs := hu_slice.vecCurl (m := 1) (by norm_num)
  have hω_eq : (fun y ↦ vorticity u (y, z.2)) = ωs := funext fun y ↦ vorticity_def u (y, z.2)
  have hdir_eq : (fun y ↦ vorticityDir u (y, z.2)) = vorticityDirVec ωs :=
    funext fun y ↦ (vorticityDir_eq_vorticityDirVec u (y, z.2)).trans (by rw [hω_eq])
  have hpos_ω : 0 < ‖ωs z.1‖ := by
    have hz : vorticityMag u z = ‖ωs z.1‖ :=
      (vorticityMag_def u z).trans (congr_arg norm (vorticity_def u z))
    rwa [← hz]
  rw [hdir_eq, spatialVelGrad_eq_spatialGradVec, hdir_eq]
  exact sq_spatialDiv_vorticityDirVec_le_two_mul_velGradNormSq hω_cd hpos_ω

/-! ### 2. Longitudinal/transverse amplitude gradients and critical dissipation bounds -/

/-- Longitudinal spatial vorticity-amplitude gradient
$\nabla_\parallel f(z) = \langle \xi(z), \nabla_x f(z) \rangle \xi(z)$ along the vorticity
direction $\xi(z)$ at $z = (x, t) \in \mathbb{R}^3 \times \mathbb{R}$. -/
def gradParallel (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  ⟪vorticityDir u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ • vorticityDir u z

lemma gradParallel_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    gradParallel u z =
      ⟪vorticityDir u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ • vorticityDir u z := rfl

@[simp, grind =] lemma gradParallel_apply (u : Spacetime3 → Vec3) (z : Spacetime3) (i : Fin 3) :
    gradParallel u z i =
      ⟪vorticityDir u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ * vorticityDir u z i := rfl

/-- Transverse spatial vorticity-amplitude gradient
$\nabla_\perp f(z) = \nabla_x f(z) - \nabla_\parallel f(z) =
(I - \xi(z) \otimes \xi(z))\nabla_x f(z)$ orthogonal to the vorticity direction $\xi(z)$ at
$z = (x, t) \in \mathbb{R}^3 \times \mathbb{R}$. -/
def gradPerp (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 - gradParallel u z

lemma gradPerp_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    gradPerp u z = ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 - gradParallel u z := rfl

@[simp, grind =] lemma gradPerp_apply (u : Spacetime3 → Vec3) (z : Spacetime3) (i : Fin 3) :
    gradPerp u z i = ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 i - gradParallel u z i := rfl

/-- Pointwise orthogonality $\langle \nabla_\parallel f(z), \nabla_\perp f(z) \rangle = 0$ at every
space-time point $z \in \mathbb{R}^3 \times \mathbb{R}$ (including points where $f(z) = 0$). -/
theorem inner_gradParallel_gradPerp_eq_zero (u : Spacetime3 → Vec3) (z : Spacetime3) :
    ⟪gradParallel u z, gradPerp u z⟫ = 0 := by
  by_cases h0 : vorticity u z = 0
  · have hmag_eq : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖vorticity u (y, z.2)‖ :=
      funext fun y ↦ vorticityMag_def u (y, z.2)
    have hg0 : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 = 0 := by
      rw [hmag_eq]
      exact gradient_norm_eq_zero_of_eq_zero h0
    rw [gradPerp_def, gradParallel_def, hg0]
    simp
  · have hunit : ⟪vorticityDir u z, vorticityDir u z⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, vorticityDir_def, vorticityMag_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_pow]
    rw [gradPerp_def, gradParallel_def, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, hunit]
    ring

/-- Pointwise Pythagorean decomposition
$\|\nabla_x f(z)\|^2 = \|\nabla_\parallel f(z)\|^2 + \|\nabla_\perp f(z)\|^2$ at every space-time
point $z \in \mathbb{R}^3 \times \mathbb{R}$, holding unconditionally across both $\{f > 0\}$ and
$\{f = 0\}$. -/
theorem norm_grad_vorticityMag_sq_eq (u : Spacetime3 → Vec3) (z : Spacetime3) :
    ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 =
      ‖gradParallel u z‖ ^ 2 + ‖gradPerp u z‖ ^ 2 := by
  have hsum : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 = gradParallel u z + gradPerp u z := by
    rw [gradPerp_def, add_sub_cancel]
  rw [hsum, norm_add_sq_real, inner_gradParallel_gradPerp_eq_zero]
  ring

/-- Pointwise bound $\|\nabla_\parallel f(z)\|^2 \le 2 f(z)^2 \|\nabla_x \xi(z)\|_{\mathrm{HS}}^2$
at every space-time point $z \in \mathbb{R}^3 \times \mathbb{R}$ for any $C^2$ velocity field
$u$. -/
theorem norm_gradParallel_sq_le {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) (z : Spacetime3) :
    ‖gradParallel u z‖ ^ 2 ≤
      2 * vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  by_cases h0 : vorticity u z = 0
  · have hmag_eq : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖vorticity u (y, z.2)‖ :=
      funext fun y ↦ vorticityMag_def u (y, z.2)
    have hg0 : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 = 0 := by
      rw [hmag_eq]
      exact gradient_norm_eq_zero_of_eq_zero h0
    rw [gradParallel_def, hg0, vorticityMag_def, h0]
    simp
  · have hpos : 0 < vorticityMag u z := by
      rw [vorticityMag_def]
      exact norm_pos_iff.mpr h0
    have hunit : ‖vorticityDir u z‖ = 1 := by
      rw [vorticityDir_def, vorticityMag_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    rw [gradParallel_def, norm_smul, hunit, mul_one, Real.norm_eq_abs, sq_abs,
      inner_vorticityDir_grad_vorticityMag hu hpos]
    calc
      (-vorticityMag u z * spatialDiv (fun y ↦ vorticityDir u (y, z.2)) z.1) ^ 2
        = vorticityMag u z ^ 2 * spatialDiv (fun y ↦ vorticityDir u (y, z.2)) z.1 ^ 2 := by ring
      _ ≤ vorticityMag u z ^ 2 *
          (2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) :=
        mul_le_mul_of_nonneg_left (sq_spatialDiv_vorticityDir_le_two_mul_velGradNormSq hu hpos)
          (sq_nonneg _)
      _ = 2 * vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by ring

/-- Extended nonnegative directional twist functional
$\mathcal{T} =
\iint_{\mathbb{R}^3 \times [t_0, t_1]} f(z)^{3/2} \|\nabla_x \xi(z)\|_{\mathrm{HS}}^2$
valued in $[0, \infty]$. -/
def twistFunctional (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spacetimeSlab t₀ t₁,
    ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
      velGradNormSq (spatialVelGrad (vorticityDir u) z))

lemma twistFunctional_def (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    twistFunctional u t₀ t₁ =
      ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
          velGradNormSq (spatialVelGrad (vorticityDir u) z)) := rfl

@[simp, grind =] lemma twistFunctional_apply (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    twistFunctional u t₀ t₁ =
      ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
          velGradNormSq (spatialVelGrad (vorticityDir u) z)) := rfl

/-- Real-valued Bochner directional twist functional
$\int_{\mathbb{R}^3 \times [t_0, t_1]} f(z)^{3/2} \|\nabla_x \xi(z)\|_{\mathrm{HS}}^2
\in \mathbb{R}$. -/
def twistFunctionalReal (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ :=
  ∫ z in spacetimeSlab t₀ t₁,
    vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z)

lemma twistFunctionalReal_def (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    twistFunctionalReal u t₀ t₁ =
      ∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z) := rfl

@[simp, grind =] lemma twistFunctionalReal_apply (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    twistFunctionalReal u t₀ t₁ =
      ∫ z in spacetimeSlab t₀ t₁,
        vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z) := rfl

/-- Extended nonnegative transverse amplitude sheath functional
$\mathcal{S}_\perp = \iint_{\mathbb{R}^3 \times [t_0, t_1]} f(z)^{-1/2} \|\nabla_\perp f(z)\|^2$
valued in $[0, \infty]$. -/
def perpSheathFunctional (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spacetimeSlab t₀ t₁,
    ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2)

lemma perpSheathFunctional_def (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    perpSheathFunctional u t₀ t₁ =
      ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2) := rfl

@[simp, grind =] lemma perpSheathFunctional_apply (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    perpSheathFunctional u t₀ t₁ =
      ∫⁻ z in spacetimeSlab t₀ t₁,
        ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2) := rfl

/-- Real-valued Bochner transverse amplitude sheath functional
$\int_{\mathbb{R}^3 \times [t_0, t_1]} f(z)^{-1/2} \|\nabla_\perp f(z)\|^2 \in \mathbb{R}$. -/
def perpSheathFunctionalReal (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ :=
  ∫ z in spacetimeSlab t₀ t₁, vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2

lemma perpSheathFunctionalReal_def (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    perpSheathFunctionalReal u t₀ t₁ =
      ∫ z in spacetimeSlab t₀ t₁, vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2 := rfl

@[simp, grind =] lemma perpSheathFunctionalReal_apply (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    perpSheathFunctionalReal u t₀ t₁ =
      ∫ z in spacetimeSlab t₀ t₁, vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2 := rfl

private lemma contDiff_one_vorticity {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (vorticity u) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3),
      fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
        fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
  change ContDiff ℝ 1 (fun w : Spacetime3 ↦
    fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
      fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1))
  simp_rw [hsf]
  exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const))

private lemma measurable_spatial_grad_scalar {f : Spacetime3 → ℝ} (hf : Continuous f) :
    Measurable (fun z : Spacetime3 ↦ ∇ (fun y ↦ f (y, z.2)) z.1) := by
  have hcoord : ∀ j : Fin 3,
      Measurable (fun z : Spacetime3 ↦ ∇ (fun y ↦ f (y, z.2)) z.1 j) := fun j ↦ by
    have hg_cont : Continuous (fun p : ℝ × Vec3 ↦ f (p.2, p.1)) :=
      hf.comp (continuous_snd.prodMk continuous_fst)
    have hm : Measurable (fun z : Spacetime3 ↦
        fderiv ℝ (fun y ↦ f (y, z.2)) z.1 (single j 1)) :=
      (measurable_fderiv_apply_const_with_param ℝ
        (f := fun (t : ℝ) (y : Vec3) ↦ f (y, t)) hg_cont (single j 1)).comp
        (measurable_snd.prodMk measurable_fst)
    have heq : (fun z : Spacetime3 ↦ ∇ (fun y ↦ f (y, z.2)) z.1 j) =
        fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ f (y, z.2)) z.1 (single j 1) :=
      funext fun z ↦ gradient_apply_eq_fderiv (fun y ↦ f (y, z.2)) z.1 j
    rwa [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr hcoord)

private lemma measurable_spatial_grad_vorticityMag {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Measurable (fun z : Spacetime3 ↦ ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1) := by
  have hmag_cont : Continuous (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact continuous_norm.comp (contDiff_one_vorticity hu).continuous
  exact measurable_spatial_grad_scalar hmag_cont

private lemma measurable_vorticityDir {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Measurable (vorticityDir u) := by
  have hv_cont : Continuous (vorticity u) := (contDiff_one_vorticity hu).continuous
  have hmag_meas : Measurable (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact (continuous_norm.comp hv_cont).measurable
  rw [funext (vorticityDir_def u)]
  exact hmag_meas.inv.smul hv_cont.measurable

private lemma measurable_of_continuousOn_of_compl_eq_zero {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {U : Set X} (hU : IsOpen U) {g : X → Y} (hg : ContinuousOn g U)
    (h0 : ∀ x, x ∉ U → g x = 0) : Measurable g := by
  refine measurable_of_isOpen fun W hW ↦ ?_
  have hUW : IsOpen (U ∩ g ⁻¹' W) := hg.isOpen_inter_preimage hU hW
  by_cases h0W : (0 : Y) ∈ W
  · have heq : g ⁻¹' W = Uᶜ ∪ (U ∩ g ⁻¹' W) := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h0W]
    rw [heq]
    exact hU.isClosed_compl.measurableSet.union hUW.measurableSet
  · have heq : g ⁻¹' W = U ∩ g ⁻¹' W := by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h0, h0W]
    rw [heq]
    exact hUW.measurableSet

private lemma measurable_twist_integrand {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Measurable (fun z : Spacetime3 ↦
      vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  have hv_cd : ContDiff ℝ 1 (vorticity u) := contDiff_one_vorticity hu
  have hmag_cont : Continuous (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact continuous_norm.comp hv_cd.continuous
  let U : Set Spacetime3 := {z : Spacetime3 | 0 < vorticityMag u z}
  have hU : IsOpen U := isOpen_lt continuous_const hmag_cont
  have hdir_cd : ContDiffOn ℝ 1 (vorticityDir u) U := by
    rw [funext (vorticityDir_def u)]
    have hnorm_cd : ContDiffOn ℝ 1 (vorticityMag u) U := by
      rw [funext (vorticityMag_def u)]
      intro z hz
      have hz_ne : vorticity u z ≠ 0 := by
        rw [← norm_pos_iff, ← vorticityMag_def]
        exact hz
      exact ((contDiffAt_norm ℝ hz_ne).comp z hv_cd.contDiffAt).contDiffWithinAt
    exact (hnorm_cd.inv fun z (hz : 0 < vorticityMag u z) ↦ hz.ne').smul hv_cd.contDiffOn
  have hgrad_cont : ∀ i j : Fin 3,
      ContinuousOn (fun z : Spacetime3 ↦ spatialVelGrad (vorticityDir u) z i j) U := fun i j ↦ by
    have heq : EqOn (fun z : Spacetime3 ↦ spatialVelGrad (vorticityDir u) z i j)
        (fun z : Spacetime3 ↦
          fderiv ℝ (fun q : Spacetime3 ↦ vorticityDir u q i) z (single j 1, 0)) U := by
      intro z hz
      dsimp only
      have hdir_at : ContDiffAt ℝ 1 (vorticityDir u) z := hdir_cd.contDiffAt (hU.mem_nhds hz)
      have hdi : DifferentiableAt ℝ (fun q : Spacetime3 ↦ vorticityDir u q i) z :=
        ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffAt z hdir_at).differentiableAt one_ne_zero
      have hc : HasFDerivAt (fun x : Vec3 ↦ (x, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
      exact congr_arg (· (single j 1)) (hdi.hasFDerivAt.comp z.1 hc).fderiv
    refine ContinuousOn.congr ?_ heq
    have hcd_i : ContDiffOn ℝ 1 (fun q : Spacetime3 ↦ vorticityDir u q i) U :=
      (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hdir_cd
    have hfd_cont : ContinuousOn
        (fun q : Spacetime3 ↦ fderivWithin ℝ (fun p : Spacetime3 ↦ vorticityDir u p i) U q
          (single j 1, 0)) U :=
      ((hcd_i.fderivWithin hU.uniqueDiffOn (m := 0) (by norm_num)).clm_apply
        contDiffOn_const).continuousOn
    exact hfd_cont.congr fun z hz ↦ by
      dsimp only
      rw [fderivWithin_of_isOpen hU hz]
  have hnormSq_cont :
      ContinuousOn (fun z : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) z)) U := by
    have heq : (fun z : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
        fun z : Spacetime3 ↦ ∑ i : Fin 3, ∑ j : Fin 3, spatialVelGrad (vorticityDir u) z i j ^ 2 :=
      funext fun z ↦ velGradNormSq_apply _
    rw [heq]
    have hrow : ∀ i : Fin 3,
        ContinuousOn (fun z : Spacetime3 ↦ ∑ j : Fin 3, spatialVelGrad (vorticityDir u) z i j ^ 2)
          U := fun i ↦ by
      simp_rw [Fin.sum_univ_three]
      exact (((hgrad_cont i 0).pow 2).fun_add ((hgrad_cont i 1).pow 2)).fun_add
        ((hgrad_cont i 2).pow 2)
    have hout : (fun z : Spacetime3 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        spatialVelGrad (vorticityDir u) z i j ^ 2) = fun z : Spacetime3 ↦
        (∑ j : Fin 3, spatialVelGrad (vorticityDir u) z 0 j ^ 2) +
          (∑ j : Fin 3, spatialVelGrad (vorticityDir u) z 1 j ^ 2) +
          (∑ j : Fin 3, spatialVelGrad (vorticityDir u) z 2 j ^ 2) :=
      funext fun z ↦ Fin.sum_univ_three _
    rw [hout]
    exact ((hrow 0).fun_add (hrow 1)).fun_add (hrow 2)
  refine measurable_of_continuousOn_of_compl_eq_zero hU ?_ fun z hz ↦ ?_
  · exact (hmag_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul hnormSq_cont
  · have h0 : vorticityMag u z = 0 :=
      le_antisymm (not_lt.mp hz) (by rw [vorticityMag_def]; exact norm_nonneg _)
    rw [h0, Real.zero_rpow (by norm_num), zero_mul]

private lemma rpow_neg_half_mul_norm_gradParallel_sq_le {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) (z : Spacetime3) :
    vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2 ≤
      2 * (vorticityMag u z ^ (3 / 2 : ℝ) *
        velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  by_cases h0 : vorticityMag u z = 0
  · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    simp
  · have hpos : 0 < vorticityMag u z :=
      lt_of_le_of_ne (by rw [vorticityMag_def]; exact norm_nonneg _) (Ne.symm h0)
    have hpow : vorticityMag u z ^ (-(1 / 2 : ℝ)) * vorticityMag u z ^ 2 =
        vorticityMag u z ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (vorticityMag u z) 2, ← Real.rpow_add hpos]
      norm_num
    calc
      vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2
        ≤ vorticityMag u z ^ (-(1 / 2 : ℝ)) *
            (2 * vorticityMag u z ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) z)) :=
          mul_le_mul_of_nonneg_left (norm_gradParallel_sq_le hu z) (Real.rpow_nonneg hpos.le _)
      _ = 2 * ((vorticityMag u z ^ (-(1 / 2 : ℝ)) * vorticityMag u z ^ 2) *
            velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by ring
      _ = 2 * (vorticityMag u z ^ (3 / 2 : ℝ) *
            velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by rw [hpow]

/-- Exact critical layer-cake decomposition into twist, longitudinal amplitude gradient, and
transverse amplitude sheath in $[0, \infty]$ for $\nu > 0$ and any $C^2$ velocity field $u$. -/
private lemma inv_visc_mul_dissipativeLayerCake_three_halves_eq {ν t₀ t₁ : ℝ}
    {u : Spacetime3 → Vec3} (hν : 0 < ν) (hu : ContDiff ℝ 2 u) :
    ENNReal.ofReal ν⁻¹ * dissipativeLayerCake ν (3 / 2) u t₀ t₁ =
      2 * twistFunctional u t₀ t₁ +
        (∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2)) +
        perpSheathFunctional u t₀ t₁ := by
  rw [dissipativeLayerCake_def, mul_add, ← mul_assoc, ← mul_assoc]
  have hc1 : ENNReal.ofReal ν⁻¹ * ENNReal.ofReal (ν / (3 / 2 - 1 : ℝ)) = 2 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hν.le),
      show ν⁻¹ * (ν / (3 / 2 - 1 : ℝ)) = 2 by field_simp [hν.ne']; ring]
    norm_num
  have hc2 : ENNReal.ofReal ν⁻¹ * ENNReal.ofReal ν = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hν.le), inv_mul_cancel₀ hν.ne', ENNReal.ofReal_one]
  rw [hc1, hc2, one_mul, ← twistFunctional_def]
  have hexp : (3 / 2 - 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  simp_rw [hexp, norm_grad_vorticityMag_sq_eq u, mul_add]
  have hsplit : ∀ z : Spacetime3,
      ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2 +
          vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2) =
        ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2) +
          ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradPerp u z‖ ^ 2) := fun z ↦ by
    have hnn : 0 ≤ vorticityMag u z ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _
    exact ENNReal.ofReal_add (mul_nonneg hnn (sq_nonneg _)) (mul_nonneg hnn (sq_nonneg _))
  simp_rw [hsplit]
  have hm_mag : Measurable (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact (continuous_norm.comp (contDiff_one_vorticity hu).continuous).measurable
  have hm_par : Measurable (gradParallel u) := by
    rw [funext (gradParallel_def u)]
    have hm_in : Measurable (fun z : Spacetime3 ↦
        ⟪vorticityDir u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫) :=
      continuous_inner.measurable.comp
        ((measurable_vorticityDir hu).prodMk (measurable_spatial_grad_vorticityMag hu))
    exact hm_in.smul (measurable_vorticityDir hu)
  have hm_f : Measurable (fun z : Spacetime3 ↦
      ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hm_mag.pow_const _).mul ((continuous_norm.measurable.comp hm_par).pow_const 2))
  rw [lintegral_add_left hm_f, ← perpSheathFunctional_def, ← add_assoc]

/-- Critical twist–sheath two-sided dissipation inequality in $[0, \infty]$: for any viscosity
$\nu > 0$ and $C^2$ velocity field $u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$,
$2\mathcal{T} + \mathcal{S}_\perp \le \nu^{-1}\widehat{\mathfrak{Q}}_{3/2,I}^{\mathrm{diss}}
\le 4\mathcal{T} + \mathcal{S}_\perp$. -/
theorem twist_sheath_dissipative_bounds {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 < ν) (hu : ContDiff ℝ 2 u) :
    2 * twistFunctional u t₀ t₁ + perpSheathFunctional u t₀ t₁ ≤
        ENNReal.ofReal ν⁻¹ * dissipativeLayerCake ν (3 / 2) u t₀ t₁ ∧
      ENNReal.ofReal ν⁻¹ * dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≤
        4 * twistFunctional u t₀ t₁ + perpSheathFunctional u t₀ t₁ := by
  rw [inv_visc_mul_dissipativeLayerCake_three_halves_eq hν hu]
  refine ⟨?_, ?_⟩
  · gcongr
    exact le_self_add
  · have hpar_le :
        (∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2)) ≤
          2 * twistFunctional u t₀ t₁ := by
      calc
        (∫⁻ z in spacetimeSlab t₀ t₁,
            ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2))
          ≤ ∫⁻ z in spacetimeSlab t₀ t₁,
              2 * ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
                velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
            refine lintegral_mono fun z ↦ ?_
            have hle := ENNReal.ofReal_le_ofReal (rpow_neg_half_mul_norm_gradParallel_sq_le hu z)
            rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hle
        _ = 2 * twistFunctional u t₀ t₁ := by
            rw [lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top, ← twistFunctional_def]
    calc
      (2 * twistFunctional u t₀ t₁ +
          ∫⁻ z in spacetimeSlab t₀ t₁,
            ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖gradParallel u z‖ ^ 2)) +
          perpSheathFunctional u t₀ t₁
        ≤ (2 * twistFunctional u t₀ t₁ + 2 * twistFunctional u t₀ t₁) +
            perpSheathFunctional u t₀ t₁ := by gcongr
      _ = 4 * twistFunctional u t₀ t₁ + perpSheathFunctional u t₀ t₁ := by
          rw [← add_mul]
          norm_num

/-- Finiteness equivalence for the critical dissipative layer-cake functional: for $\nu > 0$ and
$C^2$ velocity field $u$, $\widehat{\mathfrak{Q}}_{3/2,I}^{\mathrm{diss}} < \infty$ if and only if
both $\mathcal{T} < \infty$ and $\mathcal{S}_\perp < \infty$. -/
theorem dissipativeLayerCake_three_halves_ne_top_iff {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 < ν) (hu : ContDiff ℝ 2 u) :
    dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≠ ⊤ ↔
      twistFunctional u t₀ t₁ ≠ ⊤ ∧ perpSheathFunctional u t₀ t₁ ≠ ⊤ := by
  obtain ⟨hlow, hupp⟩ := twist_sheath_dissipative_bounds (t₀ := t₀) (t₁ := t₁) hν hu
  have hν_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ν⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hν)
  constructor
  · intro hd
    have hprod_lt : ENNReal.ofReal ν⁻¹ * dissipativeLayerCake ν (3 / 2) u t₀ t₁ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hd)
    have hsum_lt : 2 * twistFunctional u t₀ t₁ + perpSheathFunctional u t₀ t₁ < ⊤ :=
      lt_of_le_of_lt hlow hprod_lt
    rw [ENNReal.add_lt_top] at hsum_lt
    refine ⟨?_, hsum_lt.2.ne⟩
    intro hT
    have : 2 * twistFunctional u t₀ t₁ = ⊤ := by rw [hT]; simp
    exact hsum_lt.1.ne this
  · rintro ⟨hT, hS⟩
    have hrhs_lt : 4 * twistFunctional u t₀ t₁ + perpSheathFunctional u t₀ t₁ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr hT),
        lt_top_iff_ne_top.mpr hS⟩
    have hprod_lt : ENNReal.ofReal ν⁻¹ * dissipativeLayerCake ν (3 / 2) u t₀ t₁ < ⊤ :=
      lt_of_le_of_lt hupp hrhs_lt
    intro hd
    rw [hd, ENNReal.mul_top hν_pos.ne'] at hprod_lt
    exact lt_irrefl ⊤ hprod_lt

/-- Real-valued Bochner critical twist–sheath two-sided dissipation inequality: when $\nu > 0$,
$u$ is $C^2$, and $\mathcal{T}, \mathcal{S}_\perp < \infty$, the real integrals satisfy
$2\mathcal{T} + \mathcal{S}_\perp \le \nu^{-1}\widehat{\mathfrak{Q}}_{3/2,I}^{\mathrm{diss}}
\le 4\mathcal{T} + \mathcal{S}_\perp$. -/
theorem twist_sheath_dissipative_bounds_real {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 < ν) (hu : ContDiff ℝ 2 u)
    (hT : twistFunctional u t₀ t₁ ≠ ⊤) (hS : perpSheathFunctional u t₀ t₁ ≠ ⊤) :
    2 * twistFunctionalReal u t₀ t₁ + perpSheathFunctionalReal u t₀ t₁ ≤
        ν⁻¹ * dissipativeLayerCakeReal ν (3 / 2) u t₀ t₁ ∧
      ν⁻¹ * dissipativeLayerCakeReal ν (3 / 2) u t₀ t₁ ≤
        4 * twistFunctionalReal u t₀ t₁ + perpSheathFunctionalReal u t₀ t₁ := by
  obtain ⟨hlow, hupp⟩ := twist_sheath_dissipative_bounds (t₀ := t₀) (t₁ := t₁) hν hu
  have hd_ne : dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≠ ⊤ :=
    (dissipativeLayerCake_three_halves_ne_top_iff hν hu).mpr ⟨hT, hS⟩
  have hm_mag : Measurable (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact (continuous_norm.comp (contDiff_one_vorticity hu).continuous).measurable
  have hm_grad : Measurable (fun z : Spacetime3 ↦ ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1) :=
    measurable_spatial_grad_vorticityMag hu
  have hm_perp : Measurable (gradPerp u) := by
    rw [funext (gradPerp_def u), funext (gradParallel_def u)]
    have hm_in : Measurable (fun z : Spacetime3 ↦
        ⟪vorticityDir u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫) :=
      continuous_inner.measurable.comp ((measurable_vorticityDir hu).prodMk hm_grad)
    exact hm_grad.sub (hm_in.smul (measurable_vorticityDir hu))
  have hT_real : twistFunctionalReal u t₀ t₁ = (twistFunctional u t₀ t₁).toReal := by
    rw [twistFunctionalReal_def, twistFunctional_def]
    refine integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦
      mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
        (velGradNormSq_nonneg _)) ?_
    exact (measurable_twist_integrand hu).aestronglyMeasurable
  have hS_real : perpSheathFunctionalReal u t₀ t₁ = (perpSheathFunctional u t₀ t₁).toReal := by
    rw [perpSheathFunctionalReal_def, perpSheathFunctional_def]
    refine integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦
      mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
        (sq_nonneg _)) ?_
    exact ((hm_mag.pow_const _).mul ((continuous_norm.measurable.comp hm_perp).pow_const 2))
      |>.aestronglyMeasurable
  have hG_ne : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
      (vorticityMag u z ^ (3 / 2 - 2 : ℝ) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)) ≠ ⊤ := by
    have hd_lt : dissipativeLayerCake ν (3 / 2) u t₀ t₁ < ⊤ := lt_top_iff_ne_top.mpr hd_ne
    rw [dissipativeLayerCake_def, ENNReal.add_lt_top] at hd_lt
    intro htop
    have hν_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ν := ENNReal.ofReal_pos.mpr hν
    rw [htop, ENNReal.mul_top hν_pos.ne'] at hd_lt
    exact lt_irrefl ⊤ hd_lt.2
  have hG_real : (∫ z in spacetimeSlab t₀ t₁,
      vorticityMag u z ^ (3 / 2 - 2 : ℝ) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
      (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
        (vorticityMag u z ^ (3 / 2 - 2 : ℝ) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦
      mul_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
        (sq_nonneg _)) ?_
    exact ((hm_mag.pow_const _).mul ((continuous_norm.measurable.comp hm_grad).pow_const 2))
      |>.aestronglyMeasurable
  have hD_real : dissipativeLayerCakeReal ν (3 / 2) u t₀ t₁ =
      (dissipativeLayerCake ν (3 / 2) u t₀ t₁).toReal := by
    rw [dissipativeLayerCakeReal_def, dissipativeLayerCake_def, ← twistFunctional_def]
    have h1_ne : ENNReal.ofReal (ν / (3 / 2 - 1 : ℝ)) * twistFunctional u t₀ t₁ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
    have h2_ne : ENNReal.ofReal ν * (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
        (vorticityMag u z ^ (3 / 2 - 2 : ℝ) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_ne
    rw [ENNReal.toReal_add h1_ne h2_ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hν.le (by norm_num)), ENNReal.toReal_ofReal hν.le,
      ← twistFunctionalReal_def, hT_real, hG_real]
  have hprod_ne : ENNReal.ofReal ν⁻¹ * dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd_ne
  have hrhs_ne : 4 * twistFunctional u t₀ t₁ + perpSheathFunctional u t₀ t₁ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hT, hS⟩
  have hlow_r := ENNReal.toReal_mono hprod_ne hlow
  have hupp_r := ENNReal.toReal_mono hrhs_ne hupp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hT) hS,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hν.le), ← hT_real, ← hS_real, ← hD_real] at hlow_r
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hT) hS,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hν.le), ← hT_real, ← hS_real, ← hD_real] at hupp_r
  exact ⟨hlow_r, hupp_r⟩

/-! ### 3. Zero-twist integrable vorticity and sharpness of the $L^q$ hypothesis -/

/-- If a continuous scalar function $f : \mathbb{R}^3 \to \mathbb{R}$ has zero weak directional
derivative along a unit vector $e$ on an open set $O \subseteq \mathbb{R}^3$, then $f$ is constant
along every connected component of the line section $\{t \in \mathbb{R} \mid y + t e \in O\}$. -/
private lemma eq_along_line_connectedComponentIn_of_hasWeakLineDerivOn_zero
    {f : Vec3 → ℝ} {O : Set Vec3} {e : Vec3} (hf : Continuous f) (hO : IsOpen O) (he : ‖e‖ = 1)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨O, hO⟩ f 0 e)
    (y : Vec3) {t₀ t : ℝ} (ht₀ : y + t₀ • e ∈ O)
    (ht : t ∈ connectedComponentIn {s : ℝ | y + s • e ∈ O} t₀) :
    f (y + t • e) = f (y + t₀ • e) := by
  let S : Set ℝ := {s : ℝ | y + s • e ∈ O}
  let I : Set ℝ := connectedComponentIn S t₀
  have hI_conv : Convex ℝ I := isPreconnected_connectedComponentIn.convex
  have ht₀_I : t₀ ∈ I := mem_connectedComponentIn ht₀
  have hseg_S : uIcc t₀ t ⊆ S :=
    (hI_conv.ordConnected.uIcc_subset ht₀_I ht).trans (connectedComponentIn_subset S t₀)
  let γ : ℝ → Vec3 := fun s ↦ y + s • e
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hK_cpt : IsCompact (γ '' uIcc t₀ t) := isCompact_uIcc.image hγ_cont
  have hK_sub : γ '' uIcc t₀ t ⊆ O := by
    rintro z ⟨s, hs, rfl⟩
    exact hseg_S hs
  obtain ⟨δ, hδ_pos, hKδ⟩ := hK_cpt.exists_cthickening_subset_open hO hK_sub
  -- For bump radius `r < δ / 2`, the mollification is constant on `(min t₀ t - η, max t₀ t + η)`.
  let φ : ℕ → ContDiffBump (0 : Vec3) := fun n ↦
    ⟨δ / (4 * ((n : ℝ) + 1)), δ / (2 * ((n : ℝ) + 1)), by positivity,
      div_lt_div_of_pos_left hδ_pos (by positivity)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hrOut : ∀ n : ℕ, (φ n).rOut = δ / (2 * ((n : ℝ) + 1)) := fun _ ↦ rfl
  have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
    simp_rw [hrOut]
    exact tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)))
  let fn : ℕ → Vec3 → ℝ := fun n ↦
    f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume
  have hfn_eq : ∀ n : ℕ, fn n (γ t) = fn n (γ t₀) := fun n ↦ by
    let η : ℝ := δ / 4
    have hη_pos : 0 < η := by positivity
    let J : Set ℝ := Ioo (min t₀ t - η) (max t₀ t + η)
    have hJ_conv : Convex ℝ J := convex_Ioo _ _
    have ht₀_J : t₀ ∈ J := ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
    have ht_J : t ∈ J := ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
    have hderiv_J : ∀ s ∈ J, HasDerivAt (fun τ : ℝ ↦ fn n (γ τ)) 0 s := fun s hs ↦ by
      -- Find the nearest point `s'` in `uIcc t₀ t` so `|s - s'| < η = δ / 4`.
      obtain ⟨s', hs'_seg, hss'⟩ : ∃ s' ∈ uIcc t₀ t, |s - s'| < η := by
        rw [← Icc_min_max]
        rcases lt_trichotomy s (min t₀ t) with hlt | heq | hgt
        · refine ⟨min t₀ t, left_mem_Icc.mpr min_le_max, ?_⟩
          rw [abs_of_neg (sub_neg.mpr hlt)]
          linarith [hs.1]
        · exact ⟨min t₀ t, left_mem_Icc.mpr min_le_max, by simpa [heq] using hη_pos⟩
        · by_cases hle : s ≤ max t₀ t
          · exact ⟨s, ⟨hgt.le, hle⟩, by simpa using hη_pos⟩
          · refine ⟨max t₀ t, right_mem_Icc.mpr min_le_max, ?_⟩
            rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))]
            linarith [hs.2]
      have hsupp : ∀ w ∈ tsupport ((φ n).normed volume), γ s - w ∈ O := fun w hw ↦ by
        apply hKδ
        refine Metric.mem_cthickening_of_dist_le (γ s - w) (γ s') δ (γ '' uIcc t₀ t)
          (mem_image_of_mem γ hs'_seg) ?_
        rw [(φ n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hw
        have hr_le : (φ n).rOut ≤ δ / 2 := by
          rw [hrOut]
          exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
            (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        have hd1 : dist (γ s - w) (γ s') ≤ |s - s'| + ‖w‖ := by
          rw [dist_eq_norm]
          have hvec : (γ s - w) - γ s' = ((s - s') • e) - w := by
            dsimp [γ]
            rw [sub_smul]
            abel_nf
          rw [hvec]
          calc
            ‖(s - s') • e - w‖ ≤ ‖(s - s') • e‖ + ‖w‖ := norm_sub_le _ _
            _ = |s - s'| + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
        dsimp [η] at hss'
        linarith
      have hld := hw.hasLineDerivAt_convolution_right hf.locallyIntegrable
        ((φ n).normed volume) (φ n).contDiff_normed (φ n).hasCompactSupport_normed (γ s) hsupp
      have hzero_conv : ((0 : Vec3 → ℝ) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
          (φ n).normed volume) (γ s) = 0 := by simp [convolution_def]
      rw [hzero_conv] at hld
      have hhd0 : HasDerivAt (fun h : ℝ ↦ fn n (γ s + h • e)) 0 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        simpa [fn] using hasLineDerivAt_iff_isLittleO_nhds_zero.mp hld
      have hhd : HasDerivAt (fun h : ℝ ↦ fn n (γ s + h • e)) 0 ((fun τ : ℝ ↦ τ - s) s) := by
        simpa [sub_self] using hhd0
      have hshift : HasDerivAt (fun τ : ℝ ↦ τ - s) 1 s := (hasDerivAt_id s).sub_const s
      have hcomp := HasDerivAt.comp (h₂ := fun h : ℝ ↦ fn n (γ s + h • e))
        (h := fun τ : ℝ ↦ τ - s) s hhd hshift
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
      dsimp [γ]
      rw [sub_smul]
      abel_nf
    have hdiff_J : DifferentiableOn ℝ (fun τ : ℝ ↦ fn n (γ τ)) J :=
      fun s hs ↦ (hderiv_J s hs).differentiableAt.differentiableWithinAt
    have hfderiv_J : ∀ s ∈ J, fderivWithin ℝ (fun τ : ℝ ↦ fn n (γ τ)) J s = 0 := fun s hs ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hderiv_J s hs).hasFDerivAt.fderiv]
      ext; simp
    exact hJ_conv.is_const_of_fderivWithin_eq_zero hdiff_J hfderiv_J ht_J ht₀_J
  have hlim : ∀ x : Vec3, Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 (f x)) := fun x ↦ by
    simpa only [fn, convolution_flip] using
      ContDiffBump.convolution_tendsto_right_of_continuous hφ_lim hf x
  exact tendsto_nhds_unique (hlim (γ t)) ((hlim (γ t₀)).congr fun n ↦ (hfn_eq n).symm)

/-- A connected component of an open set in a locally connected space contains none of its
external boundary points inside the ambient open set: any point in `closure O \ O` lies outside the
ambient open set `U`. -/
private lemma notMem_of_mem_closure_connectedComponentIn_of_notMem {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {x₀ z : X}
    (hx₀ : x₀ ∈ U) (hzc : z ∈ closure (connectedComponentIn U x₀))
    (hz_not : z ∉ connectedComponentIn U x₀) : z ∉ U := by
  intro hzU
  obtain ⟨V, hVU, hV_open, hzV, hV_conn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) z U (hU.mem_nhds hzU)
  obtain ⟨w, hwV, hwO⟩ := mem_closure_iff.mp hzc V hV_open hzV
  have hpre : IsPreconnected (connectedComponentIn U x₀ ∪ V) :=
    isPreconnected_connectedComponentIn.union w hwO hwV hV_conn.isPreconnected
  have hsub : connectedComponentIn U x₀ ∪ V ⊆ connectedComponentIn U x₀ :=
    hpre.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx₀))
      (union_subset (connectedComponentIn_subset U x₀) hVU)
  exact hz_not (hsub (Or.inr hzV))

/-- Any continuous vector field $\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ bounded below in norm by
$b > 0$ along every infinite line through a positive-radius transverse ball in $(e)^\perp$ fails to
belong to $L^q(\mathbb{R}^3)$ for every $1 \le q < \infty$. -/
private lemma not_memLp_of_norm_ge_on_orthogonal_tube {Ω : Vec3 → Vec3} {q b r : ℝ}
    {e : Vec3} (hq : 1 ≤ q) (hb : 0 < b) (hr : 0 < r) (he : ‖e‖ = 1) (hcont : Continuous Ω)
    (y₀ : (ℝ ∙ e)ᗮ) (hge : ∀ y ∈ ball y₀ r, ∀ s : ℝ, b ≤ ‖Ω ((y : Vec3) + s • e)‖) :
    ¬ MemLp Ω (ENNReal.ofReal q) volume := by
  intro hLp
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp_ne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin : ∫⁻ z : Vec3, ‖Ω z‖ₑ ^ q < ⊤ := by
    have heLp := hLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hLp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le] at heLp
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq_pos)] at heLp
    exact lt_irrefl ⊤ heLp
  have hg_meas : AEMeasurable (fun z : Vec3 ↦ ‖Ω z‖ₑ ^ q) volume :=
    ((hcont.measurable.eNorm).pow_const q).aemeasurable
  have htonelli := TauCeti.lintegral_eq_lintegral_lintegral_line e he hg_meas
  let a₀ : ℝ≥0∞ := ENNReal.ofReal b ^ q
  have ha₀_ne_zero : a₀ ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hb) ENNReal.ofReal_ne_top).ne'
  have hinner_top : ∀ y ∈ ball y₀ r,
      (∫⁻ s : ℝ, ‖Ω ((y : Vec3) + s • e)‖ₑ ^ q) = ⊤ := fun y hy ↦ by
    rw [← top_le_iff]
    calc
      (⊤ : ℝ≥0∞) = a₀ * volume (univ : Set ℝ) := by
        rw [Real.volume_univ, ENNReal.mul_top ha₀_ne_zero]
      _ = ∫⁻ _ : ℝ, a₀ := (lintegral_const a₀).symm
      _ ≤ ∫⁻ s : ℝ, ‖Ω ((y : Vec3) + s • e)‖ₑ ^ q := by
        refine lintegral_mono fun s ↦ ?_
        have hle : ENNReal.ofReal b ≤ ‖Ω ((y : Vec3) + s • e)‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hge y hy s)
        exact ENNReal.rpow_le_rpow hle hq_pos.le
  have hvol_pos : 0 < volume (ball y₀ r) := Metric.measure_ball_pos volume y₀ hr
  have houter_top : (∫⁻ z : Vec3, ‖Ω z‖ₑ ^ q) = ⊤ := by
    rw [← top_le_iff, htonelli]
    calc
      (⊤ : ℝ≥0∞) = ⊤ * volume (ball y₀ r) := (ENNReal.top_mul hvol_pos.ne').symm
      _ = ∫⁻ _ in ball y₀ r, (⊤ : ℝ≥0∞) := (setLIntegral_const _ ⊤).symm
      _ = ∫⁻ y in ball y₀ r, ∫⁻ s : ℝ, ‖Ω ((y : Vec3) + s • e)‖ₑ ^ q :=
          setLIntegral_congr_fun measurableSet_ball fun y hy ↦ (hinner_top y hy).symm
      _ ≤ ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ s : ℝ, ‖Ω ((y : Vec3) + s • e)‖ₑ ^ q :=
          setLIntegral_le_lintegral _ _
  exact hfin.ne houter_top

/-- Core rigidity lemma: if $\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ is continuous, belongs to
$L^q(\mathbb{R}^3)$ for some $1 \le q < \infty$, is distributionally divergence-free on
$\mathbb{R}^3$, and its unit direction $\xi = \|\Omega\|^{-1}\Omega$ is constant on each connected
component of $\{x \in \mathbb{R}^3 \mid \|\Omega(x)\| > 0\}$, then $\Omega \equiv 0$. -/
private lemma eq_zero_of_continuous_memLp_divFree_const_on_components {Ω : Vec3 → Vec3} {q : ℝ}
    (hq : 1 ≤ q) (hcont : Continuous Ω) (hLp : MemLp Ω (ENNReal.ofReal q) volume)
    (hdiv : IsDistributionalDivFreeOn Set.univ Ω)
    (hconst : ∀ x : Vec3, 0 < ‖Ω x‖ →
      ∀ z ∈ connectedComponentIn {w : Vec3 | 0 < ‖Ω w‖} x,
        vorticityDirVec Ω z = vorticityDirVec Ω x) :
    ∀ x : Vec3, Ω x = 0 := by
  intro x
  by_contra hx_ne
  let f : Vec3 → ℝ := fun z ↦ ‖Ω z‖
  have hf_cont : Continuous f := continuous_norm.comp hcont
  let U : Set Vec3 := {z : Vec3 | 0 < f z}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont
  have hxU : x ∈ U := norm_pos_iff.mpr hx_ne
  let O : Set Vec3 := connectedComponentIn U x
  have hO_open : IsOpen O := hU_open.connectedComponentIn
  have hxO : x ∈ O := mem_connectedComponentIn hxU
  have hOU : O ⊆ U := connectedComponentIn_subset U x
  -- Step 1: `vorticityDirVec Ω` is constant on the connected component `O`.
  let e : Vec3 := vorticityDirVec Ω x
  have he : ‖e‖ = 1 := norm_vorticityDirVec_eq_one hxU
  have hdir_const : ∀ z ∈ O, vorticityDirVec Ω z = e := hconst x hxU
  have hΩ_eq_fe : ∀ z ∈ O, Ω z = f z • e := fun z hz ↦ by
    have hz_pos : 0 < ‖Ω z‖ := hOU hz
    have h1 := hdir_const z hz
    rw [vorticityDirVec_def] at h1
    calc
      Ω z = ‖Ω z‖ • ((‖Ω z‖)⁻¹ • Ω z) := by rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      _ = f z • e := by rw [h1]
  -- Step 2: `f` has zero weak directional derivative along `e` on `O`.
  have hw_f : TauCeti.HasWeakLineDerivOn volume ⟨O, hO_open⟩ f 0 e := by
    refine (TauCeti.hasWeakLineDerivOn_iff (hf_cont.locallyIntegrable.locallyIntegrableOn O)
      locallyIntegrableOn_zero).mpr fun φ hφ hφ_cs hφ_sub ↦ ?_
    simp only [smul_zero, integral_zero, neg_zero]
    have hpt : ∀ z : Vec3, lineDeriv ℝ φ z e • f z = ⟪Ω z, ∇ φ z⟫ := fun z ↦ by
      by_cases hzO : z ∈ O
      · rw [((hφ.differentiable (by simp)) z).lineDeriv_eq_fderiv, ← inner_gradient_left,
          hΩ_eq_fe z hzO, real_inner_smul_left, real_inner_comm, smul_eq_mul, mul_comm]
      · have hz_not : z ∉ tsupport φ := fun hm ↦ hzO (hφ_sub hm)
        have hev : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not
        have hld0 : lineDeriv ℝ φ z e = 0 := by
          rw [((hφ.differentiable (by simp)) z).lineDeriv_eq_fderiv, hev.fderiv_eq]
          simp
        rw [hld0, zero_smul, TauCeti.gradient_of_notMem_tsupport hz_not, inner_zero_right]
    simp_rw [hpt]
    have hdiv_iff := (isDistributionalDivFreeOn_iff.mp hdiv).2 φ hφ hφ_cs (subset_univ _)
    simpa [Measure.restrict_univ] using hdiv_iff
  -- Step 3: Find a small ball around `x` in `O` where `f ≥ c₀ / 2`.
  let c₀ : ℝ := f x
  have hc₀_pos : 0 < c₀ := hxU
  have hball_nhds : O ∩ {z : Vec3 | c₀ / 2 < f z} ∈ 𝓝 x :=
    Filter.inter_mem (hO_open.mem_nhds hxO)
      ((isOpen_lt continuous_const hf_cont).mem_nhds (half_lt_self hc₀_pos))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  -- Step 4: Decompose `Vec3` into `(ℝ ∙ e)ᗮ × ℝ` and show infinite lines lie in `O`.
  let L := TauCeti.orthogonalLineEquiv e he
  let y₀ : (ℝ ∙ e)ᗮ := (L.symm x).1
  let s₀ : ℝ := (L.symm x).2
  have hx_decomp : (y₀ : Vec3) + s₀ • e = x := by
    simp [L, y₀, s₀]
  have hline_ge : ∀ y ∈ ball y₀ (r₀ / 2), ∀ s : ℝ, c₀ / 2 ≤ f ((y : Vec3) + s • e) := by
    intro y hy
    have hy_ball : (y : Vec3) + s₀ • e ∈ ball x r₀ := by
      rw [mem_ball, ← hx_decomp, dist_eq_norm]
      have hdiff_vec :
          ((y : Vec3) + s₀ • e) - ((y₀ : Vec3) + s₀ • e) = ((y - y₀ : (ℝ ∙ e)ᗮ) : Vec3) := by
        simp
      rw [hdiff_vec, Submodule.norm_coe]
      have hy_dist : ‖y - y₀‖ < r₀ / 2 := by rwa [mem_ball, dist_eq_norm] at hy
      linarith
    have hyO : (y : Vec3) + s₀ • e ∈ O := (hr₀_sub hy_ball).1
    have hy_ge : c₀ / 2 ≤ f ((y : Vec3) + s₀ • e) := (hr₀_sub hy_ball).2.le
    let Sy : Set ℝ := {s : ℝ | (y : Vec3) + s • e ∈ O}
    let Iy : Set ℝ := connectedComponentIn Sy s₀
    have hSy_open : IsOpen Sy :=
      hO_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hIy_open : IsOpen Iy := hSy_open.connectedComponentIn
    have hs₀_Iy : s₀ ∈ Iy := mem_connectedComponentIn hyO
    have hconst_Iy : ∀ s ∈ Iy, f ((y : Vec3) + s • e) = f ((y : Vec3) + s₀ • e) := fun s hs ↦
      eq_along_line_connectedComponentIn_of_hasWeakLineDerivOn_zero hf_cont hO_open he hw_f
        (y : Vec3) hyO hs
    have hIy_univ : Iy = univ := by
      refine IsClopen.eq_univ ⟨?_, hIy_open⟩ ⟨s₀, hs₀_Iy⟩
      by_contra hnot_closed
      have hcl_ne : closure Iy ≠ Iy := fun heq ↦ hnot_closed (heq ▸ isClosed_closure)
      obtain ⟨s_star, hs_cl, hs_not_Iy⟩ : ∃ s_star, s_star ∈ closure Iy ∧ s_star ∉ Iy := by
        by_contra hno
        push Not at hno
        exact hcl_ne (Subset.antisymm hno subset_closure)
      have hs_not_Sy : s_star ∉ Sy :=
        notMem_of_mem_closure_connectedComponentIn_of_notMem hSy_open hyO hs_cl hs_not_Iy
      have hγ_cont : Continuous (fun s : ℝ ↦ (y : Vec3) + s • e) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hz_clO : (y : Vec3) + s_star • e ∈ closure O := by
        have himg : (y : Vec3) + s_star • e ∈ (fun s : ℝ ↦ (y : Vec3) + s • e) '' closure Iy :=
          mem_image_of_mem _ hs_cl
        exact closure_mono (show (fun s : ℝ ↦ (y : Vec3) + s • e) '' Iy ⊆ O by
          rintro z ⟨s, hs, rfl⟩; exact connectedComponentIn_subset Sy s₀ hs)
          (image_closure_subset_closure_image hγ_cont himg)
      have hz_not_U : (y : Vec3) + s_star • e ∉ U :=
        notMem_of_mem_closure_connectedComponentIn_of_notMem hU_open hxU hz_clO hs_not_Sy
      have hf_zero : f ((y : Vec3) + s_star • e) = 0 :=
        le_antisymm (not_lt.mp hz_not_U) (norm_nonneg _)
      have hclosed_ge : IsClosed {s : ℝ | c₀ / 2 ≤ f ((y : Vec3) + s • e)} :=
        isClosed_le continuous_const (hf_cont.comp hγ_cont)
      have hIy_ge : Iy ⊆ {s : ℝ | c₀ / 2 ≤ f ((y : Vec3) + s • e)} := fun s hs ↦ by
        rw [Set.mem_ofPred_eq, hconst_Iy s hs]
        exact hy_ge
      have hstar_ge : c₀ / 2 ≤ f ((y : Vec3) + s_star • e) :=
        closure_minimal hIy_ge hclosed_ge hs_cl
      linarith
    intro s
    have hs_Iy : s ∈ Iy := hIy_univ ▸ mem_univ s
    rw [hconst_Iy s hs_Iy]
    exact hy_ge
  exact not_memLp_of_norm_ge_on_orthogonal_tube hq (half_pos hc₀_pos) (half_pos hr₀_pos)
    he hcont y₀ hline_ge hLp

/-- Distributional zero-twist integrable vorticity theorem: if $\Omega : \mathbb{R}^3 \to
\mathbb{R}^3$ is continuous, belongs to $L^q(\mathbb{R}^3)$ for some $1 \le q < \infty$, is
distributionally divergence-free on $\mathbb{R}^3$, and its normalized direction
$\xi = \|\Omega\|^{-1}\Omega$ has vanishing weak spatial gradient on each connected component of
$\{x \in \mathbb{R}^3 \mid \|\Omega(x)\| > 0\}$, then $\Omega \equiv 0$ on $\mathbb{R}^3$. -/
theorem eq_zero_of_continuous_memLp_divFree_weakZeroTwist {Ω : Vec3 → Vec3} {q : ℝ}
    (hq : 1 ≤ q) (hcont : Continuous Ω) (hLp : MemLp Ω (ENNReal.ofReal q) volume)
    (hdiv : IsDistributionalDivFreeOn Set.univ Ω)
    (htwist : ∀ x : Vec3, 0 < ‖Ω x‖ →
      HasWeakVelGradOn (connectedComponentIn {w : Vec3 | 0 < ‖Ω w‖} x) (vorticityDirVec Ω) 0) :
    ∀ x : Vec3, Ω x = 0 := by
  refine eq_zero_of_continuous_memLp_divFree_const_on_components hq hcont hLp hdiv fun x hxU ↦ ?_
  let U : Set Vec3 := {w : Vec3 | 0 < ‖Ω w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp hcont)
  let O : Set Vec3 := connectedComponentIn U x
  have hO_open : IsOpen O := hU_open.connectedComponentIn
  have hO_pre : IsPreconnected O := isPreconnected_connectedComponentIn
  have hxO : x ∈ O := mem_connectedComponentIn hxU
  have hOU : O ⊆ U := connectedComponentIn_subset U x
  let g : Fin 3 → Vec3 → ℝ := fun i w ↦ vorticityDirVec Ω w i
  have hg_meas : ∀ i : Fin 3, Measurable (g i) := fun i ↦ by
    dsimp [g]
    exact ((continuous_norm.comp hcont).measurable.inv).mul
      ((proj i : Vec3 →L[ℝ] ℝ).measurable.comp hcont.measurable)
  have hg_loc : ∀ i : Fin 3, LocallyIntegrable (g i) volume := fun i x₀ ↦ by
    obtain ⟨s, hs_nhds, hs_int⟩ := locallyIntegrable_const (1 : ℝ) (μ := volume) x₀
    refine ⟨s, hs_nhds, hs_int.mono' (hg_meas i).aestronglyMeasurable.restrict
      (Eventually.of_forall fun w ↦ ?_)⟩
    by_cases hw0 : ‖Ω w‖ = 0
    · simp [g, hw0]
    · have hw_pos : 0 < ‖Ω w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      calc
        ‖g i w‖ ≤ ‖vorticityDirVec Ω w‖ := PiLp.norm_apply_le (vorticityDirVec Ω w) i
        _ = 1 := norm_vorticityDirVec_eq_one hw_pos
  have hw_coord : ∀ i : Fin 3, TauCeti.HasWeakFDerivOn volume ⟨O, hO_open⟩ (g i) 0 := fun i ↦ by
    have hw := (hasWeakVelGradOn_iff_hasWeakFDerivOn hO_open).mp (htwist x hxU) i
    have hzero : (fun w : Vec3 ↦ innerSL ℝ (WithLp.toLp 2 ((0 : Vec3 → VelGrad3) w i))) = 0 := by
      ext w v
      simp
    simpa only [hzero] using hw
  have hg_contAt : ∀ i : Fin 3, ∀ z ∈ O, ContinuousAt (g i) z := fun i z hz ↦ by
    have hz_pos : 0 < ‖Ω z‖ := hOU hz
    dsimp [g]
    exact (((continuous_norm.comp hcont).continuousAt.inv₀ hz_pos.ne').mul
      (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hcont).continuousAt))
  have hloc_const : ∀ z₀ ∈ O, ∃ r > 0, ball z₀ r ⊆ O ∧
      ∀ w ∈ ball z₀ r, vorticityDirVec Ω w = vorticityDirVec Ω z₀ := fun z₀ hz₀ ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hO_open.mem_nhds hz₀)
    refine ⟨δ / 2, half_pos hδ_pos, (ball_subset_ball (by linarith)).trans hδ_sub, fun w hw ↦ ?_⟩
    ext i
    let φ : ℕ → ContDiffBump (0 : Vec3) := fun n ↦
      ⟨δ / (8 * ((n : ℝ) + 1)), δ / (4 * ((n : ℝ) + 1)), by positivity,
        div_lt_div_of_pos_left hδ_pos (by positivity)
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
    have hrOut : ∀ n : ℕ, (φ n).rOut = δ / (4 * ((n : ℝ) + 1)) := fun _ ↦ rfl
    have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
      simp_rw [hrOut]
      exact tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 4)))
    let gn : ℕ → Vec3 → ℝ := fun n ↦
      g i ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume
    have hgn_eq : ∀ n : ℕ, gn n w = gn n z₀ := fun n ↦ by
      have hfderiv0 : ∀ p ∈ ball z₀ (δ / 2), HasFDerivAt (gn n) 0 p := fun p hp ↦ by
        have hsupp : ∀ v ∈ tsupport ((φ n).normed volume), p - v ∈ O := fun v hv ↦ by
          apply hδ_sub
          rw [mem_ball, dist_eq_norm]
          rw [(φ n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hv
          have hr_le : (φ n).rOut ≤ δ / 4 := by
            rw [hrOut]
            exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
              (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          have hp_dist : ‖p - z₀‖ < δ / 2 := by rwa [mem_ball, dist_eq_norm] at hp
          have hvec : (p - v) - z₀ = (p - z₀) - v := by abel
          rw [hvec]
          calc
            ‖(p - z₀) - v‖ ≤ ‖p - z₀‖ + ‖v‖ := norm_sub_le _ _
            _ < δ := by linarith
        have hfd := (hw_coord i).hasFDerivAt_convolution_right (hg_loc i)
          (locallyIntegrable_const 0) ((φ n).normed volume) (φ n).contDiff_normed
          (φ n).hasCompactSupport_normed p hsupp
        have hconv0 : ((0 : Vec3 → Vec3 →L[ℝ] ℝ) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
            (φ n).normed volume) p = 0 := by simp [convolution_def]
        rwa [hconv0] at hfd
      have hdiff_B : DifferentiableOn ℝ (gn n) (ball z₀ (δ / 2)) :=
        fun p hp ↦ (hfderiv0 p hp).differentiableAt.differentiableWithinAt
      have hfd_B : ∀ p ∈ ball z₀ (δ / 2), fderivWithin ℝ (gn n) (ball z₀ (δ / 2)) p = 0 :=
        fun p hp ↦ by rw [fderivWithin_of_isOpen isOpen_ball hp, (hfderiv0 p hp).fderiv]
      exact (convex_ball z₀ (δ / 2)).is_const_of_fderivWithin_eq_zero hdiff_B hfd_B hw
        (mem_ball_self (half_pos hδ_pos))
    have hlim : ∀ p ∈ O, Tendsto (fun n : ℕ ↦ gn n p) atTop (𝓝 (g i p)) := fun p hp ↦ by
      simpa only [gn, convolution_flip] using
        ContDiffBump.convolution_tendsto_right hφ_lim
          (Eventually.of_forall fun _ ↦ (hg_meas i).aestronglyMeasurable)
          (((hg_contAt i p hp).tendsto).comp tendsto_snd) tendsto_const_nhds
    have hwO : w ∈ O := hδ_sub (ball_subset_ball (by linarith) hw)
    exact tendsto_nhds_unique (hlim w hwO) ((hlim z₀ hz₀).congr fun n ↦ (hgn_eq n).symm)
  let S : Set Vec3 := {z ∈ O | vorticityDirVec Ω z = vorticityDirVec Ω x}
  let S' : Set Vec3 := {z ∈ O | vorticityDirVec Ω z ≠ vorticityDirVec Ω x}
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun z₀ hz₀ ↦ by
    obtain ⟨r, hr_pos, hr_sub, hr_eq⟩ := hloc_const z₀ hz₀.1
    exact ⟨r, hr_pos, fun w hw ↦ ⟨hr_sub hw, (hr_eq w hw).trans hz₀.2⟩⟩
  have hS'_open : IsOpen S' := Metric.isOpen_iff.mpr fun z₀ hz₀ ↦ by
    obtain ⟨r, hr_pos, hr_sub, hr_eq⟩ := hloc_const z₀ hz₀.1
    exact ⟨r, hr_pos, fun w hw ↦ ⟨hr_sub hw, fun hc ↦ hz₀.2 ((hr_eq w hw).symm.trans hc)⟩⟩
  intro z hz
  by_contra hne
  have hsub : O ⊆ S ∪ S' := fun w hw ↦
    if h : vorticityDirVec Ω w = vorticityDirVec Ω x then Or.inl ⟨hw, h⟩ else Or.inr ⟨hw, h⟩
  obtain ⟨w, -, hwS, hwS'⟩ :=
    hO_pre S S' hS_open hS'_open hsub ⟨x, hxO, hxO, rfl⟩ ⟨z, hz, hz, hne⟩
  exact hwS'.2 hwS.2

/-- Zero-twist integrable vorticity theorem: if $\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ is
continuous, belongs to $L^q(\mathbb{R}^3)$ for some $1 \le q < \infty$, is distributionally
divergence-free on $\mathbb{R}^3$, and its normalized direction $\xi = \|\Omega\|^{-1}\Omega$ is
differentiable on $\{x \in \mathbb{R}^3 \mid \|\Omega(x)\| > 0\}$ with vanishing Fréchet derivative
there, then $\Omega \equiv 0$ on $\mathbb{R}^3$. -/
theorem eq_zero_of_continuous_memLp_divFree_zero_twist {Ω : Vec3 → Vec3} {q : ℝ}
    (hq : 1 ≤ q) (hcont : Continuous Ω) (hLp : MemLp Ω (ENNReal.ofReal q) volume)
    (hdiv : IsDistributionalDivFreeOn Set.univ Ω)
    (hdiff : DifferentiableOn ℝ (vorticityDirVec Ω) {x : Vec3 | 0 < ‖Ω x‖})
    (htwist : ∀ x : Vec3, 0 < ‖Ω x‖ → fderiv ℝ (vorticityDirVec Ω) x = 0) :
    ∀ x : Vec3, Ω x = 0 := by
  refine eq_zero_of_continuous_memLp_divFree_const_on_components hq hcont hLp hdiv fun x hxU ↦ ?_
  let U : Set Vec3 := {w : Vec3 | 0 < ‖Ω w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp hcont)
  let O : Set Vec3 := connectedComponentIn U x
  have hO_open : IsOpen O := hU_open.connectedComponentIn
  have hO_pre : IsPreconnected O := isPreconnected_connectedComponentIn
  have hxO : x ∈ O := mem_connectedComponentIn hxU
  have hOU : O ⊆ U := connectedComponentIn_subset U x
  obtain ⟨a, ha⟩ := hO_open.exists_is_const_of_fderiv_eq_zero hO_pre (hdiff.mono hOU)
    (fun z hz ↦ htwist z (hOU hz))
  exact fun z hz ↦ (ha z hz).trans (ha x hxO).symm

/-- Every $C^1$ vector field $\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ with classically vanishing
divergence everywhere is distributionally divergence-free on $\mathbb{R}^3$. -/
theorem isDistributionalDivFreeOn_univ_of_spatialDiv_eq_zero {Ω : Vec3 → Vec3}
    (hΩ : ContDiff ℝ 1 Ω) (hdiv : ∀ x : Vec3, spatialDiv Ω x = 0) :
    IsDistributionalDivFreeOn Set.univ Ω := by
  rw [isDistributionalDivFreeOn_iff]
  refine ⟨locallyIntegrableOn_univ.mpr hΩ.continuous.locallyIntegrable, fun φ hφ hφ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  let φ_tf : 𝓓((⊤ : Opens Vec3), ℝ) := ⟨φ, hφ, hφ_cs, subset_univ _⟩
  have hw := (hasWeakVelGradOn_iff_hasWeakFDerivOn isOpen_univ).mp
    (hasWeakVelGradOn_of_contDiffOn isOpen_univ hΩ.contDiffOn)
  have hcoord : ∀ i : Fin 3,
      ∫ x : Vec3, Ω x i * ∇ φ x i =
        -∫ x : Vec3, φ x * fderiv ℝ (fun y ↦ Ω y i) x (single i 1) := fun i ↦ by
    have hld := (hw i).hasWeakLineDerivOn (single i 1)
    have hibp := hld.integral_lineDeriv_smul_eq_neg_integral_smul φ_tf
    have hlhs : (fun x : Vec3 ↦ lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single i 1) • Ω x i) =
        fun x : Vec3 ↦ Ω x i * ∇ φ x i := funext fun x ↦ by
      change lineDeriv ℝ φ x (single i 1) * Ω x i = Ω x i * ∇ φ x i
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, gradient_apply_eq_fderiv, mul_comm]
    have hrhs : (fun x : Vec3 ↦ (φ_tf : Vec3 → ℝ) x •
        innerSL ℝ (WithLp.toLp 2 fun j ↦ ∇ (fun y ↦ Ω y i) x j) (single i 1)) =
        fun x : Vec3 ↦ φ x * fderiv ℝ (fun y ↦ Ω y i) x (single i 1) := funext fun x ↦ by
      change φ x * innerSL ℝ (WithLp.toLp 2 fun j ↦ ∇ (fun y ↦ Ω y i) x j) (single i 1) = _
      rw [innerSL_apply_apply, PiLp.inner_apply]
      simp [gradient_apply_eq_fderiv]
    simpa only [hlhs, hrhs] using hibp
  have hint_l : ∀ i : Fin 3, Integrable (fun x : Vec3 ↦ Ω x i * ∇ φ x i) volume := fun i ↦
    ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hΩ).continuous.locallyIntegrable
      |>.integrable_smul_right_of_hasCompactSupport
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (hφ.gradient_right (m := ∞) (by simp))).continuous)
        (hφ_cs.gradient.comp_left (map_zero (proj i : Vec3 →L[ℝ] ℝ)))
  have hint_r : ∀ i : Fin 3,
      Integrable (fun x : Vec3 ↦ φ x * fderiv ℝ (fun y ↦ Ω y i) x (single i 1)) volume := fun i ↦
    ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hΩ).fderiv_right (m := 0) (by norm_num)).clm_apply
      contDiff_const).continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hφ_cs
  have hinner_eq : (fun x : Vec3 ↦ ⟪Ω x, ∇ φ x⟫) =
      fun x : Vec3 ↦ ∑ i : Fin 3, Ω x i * ∇ φ x i := funext fun x ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner_eq, integral_finsetSum _ fun i _ ↦ hint_l i]
  simp_rw [hcoord, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_r i,
    ← Finset.mul_sum, ← spatialDiv_apply, hdiv, mul_zero, integral_zero, neg_zero]

/-- Classical $C^1$ specialization of the zero-twist integrable vorticity theorem: if
$\Omega : \mathbb{R}^3 \to \mathbb{R}^3$ is $C^1$, belongs to $L^q(\mathbb{R}^3)$ for some
$1 \le q < \infty$, satisfies $\mathrm{div}\,\Omega = 0$ everywhere, and its normalized direction
$\xi = \|\Omega\|^{-1}\Omega$ satisfies $\nabla\xi = 0$ on $\{\|\Omega\| > 0\}$, then
$\Omega \equiv 0$. -/
theorem eq_zero_of_contDiff_memLp_spatialDiv_eq_zero_zero_twist {Ω : Vec3 → Vec3} {q : ℝ}
    (hΩ : ContDiff ℝ 1 Ω) (hq : 1 ≤ q) (hLp : MemLp Ω (ENNReal.ofReal q) volume)
    (hdiv : ∀ x : Vec3, spatialDiv Ω x = 0)
    (htwist : ∀ x : Vec3, 0 < ‖Ω x‖ → spatialGradVec (vorticityDirVec Ω) x = 0) :
    ∀ x : Vec3, Ω x = 0 := by
  refine eq_zero_of_continuous_memLp_divFree_zero_twist hq hΩ.continuous hLp
    (isDistributionalDivFreeOn_univ_of_spatialDiv_eq_zero hΩ hdiv)
    (fun x (hx : 0 < ‖Ω x‖) ↦ (differentiableAt_vorticityDirVec hΩ hx).differentiableWithinAt)
    fun x hx ↦ ?_
  have hdir_d := differentiableAt_vorticityDirVec hΩ hx
  have hbasis : ∀ j : Fin 3, fderiv ℝ (vorticityDirVec Ω) x (single j 1) = 0 := fun j ↦ by
    ext i
    rw [← spatialGradVec_apply_eq_fderiv hdir_d i j, htwist x hx]
    rfl
  ext v i
  have hv : v = ∑ j : Fin 3, v j • single j (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three]
  rw [hv, map_sum]
  simp [hbasis]

/-- Sharpness witness for the $L^q(\mathbb{R}^3)$ integrability hypothesis in the zero-twist
vorticity theorem: the nonzero constant vector field $\Omega(x) = e_2 = (0, 0, 1)$ is smooth,
classically and distributionally divergence-free on $\mathbb{R}^3$, has smooth unit direction with
identically zero Fréchet and Jacobian derivatives on $\{\|\Omega\| > 0\}$, yet never vanishes. -/
theorem exists_contDiff_divFree_zero_twist_ne_zero :
    ∃ Ω : Vec3 → Vec3, ContDiff ℝ ∞ Ω ∧
      (∀ x : Vec3, spatialDiv Ω x = 0) ∧
      IsDistributionalDivFreeOn Set.univ Ω ∧
      DifferentiableOn ℝ (vorticityDirVec Ω) {x : Vec3 | 0 < ‖Ω x‖} ∧
      (∀ x : Vec3, 0 < ‖Ω x‖ → fderiv ℝ (vorticityDirVec Ω) x = 0) ∧
      (∀ x : Vec3, 0 < ‖Ω x‖ → spatialGradVec (vorticityDirVec Ω) x = 0) ∧
      ∀ x : Vec3, Ω x ≠ 0 := by
  let e₂ : Vec3 := single (2 : Fin 3) (1 : ℝ)
  let Ω : Vec3 → Vec3 := fun _ ↦ e₂
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have hΩ_ne : ∀ x : Vec3, Ω x ≠ 0 := fun x h0 ↦ by
    have hc := congr_arg (fun v : Vec3 ↦ v 2) h0
    simp [Ω, e₂] at hc
  have hdir_eq : vorticityDirVec Ω = Ω := funext fun x ↦ by
    rw [vorticityDirVec_def]
    simp [Ω, he₂_norm]
  have hdiv : ∀ x : Vec3, spatialDiv Ω x = 0 := fun x ↦ by
    rw [spatialDiv_apply]
    simp [Ω]
  refine ⟨Ω, contDiff_const, hdiv,
    isDistributionalDivFreeOn_univ_of_spatialDiv_eq_zero contDiff_const hdiv,
    ?_, ?_, ?_, hΩ_ne⟩
  · rw [hdir_eq]
    exact differentiable_const e₂ |>.differentiableOn
  · intro x _
    rw [hdir_eq]
    simp [Ω]
  · intro x _
    ext i j
    rw [hdir_eq, spatialGradVec_apply, gradient_apply_eq_fderiv]
    simp [Ω]

end Papers.arxiv_2605_01873
