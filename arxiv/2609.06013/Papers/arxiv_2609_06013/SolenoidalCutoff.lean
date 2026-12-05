module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.StationaryNavierStokes
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2609_06013.Defs
public import TauCeti.Analysis.Distribution.TestFunction.Integral

import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rescaled Radial Cutoffs, Solenoidal Mollification, and Local Cubic Convective Identity

This module constructs the rescaled smooth radial cutoff $\zeta_R \in C_c^\infty(B_R)$ supported
in the open ball $B_R$ with $\zeta_R \equiv 1$ on $B_{R/2}$, derivative and Laplacian supported
in the dyadic spherical shell $A_R = \{x \in \mathbb{R}^3 : R / 2 < \|x\| < R\}$, and scaling
estimates $\|D\zeta_R\| \lesssim R^{-1}$ and $|\Delta \zeta_R| \lesssim R^{-2}$. It also defines
smooth divergence-free mollifications $v_n = \rho_n * v$ for weakly divergence-free velocity fields
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, proves $L^6$ and $\dot{H}^1$ convergence together
with local $L^2$ and $L^3$ integral convergence on finite-measure sets, and establishes the local
cubic convective integration-by-parts identity
$\int \theta \langle D v(v), v \rangle\,dx = -\frac{1}{2} \int (D\theta(v)) \|v\|^2\,dx$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.radialCutoff`: rescaled smooth radial bump
  $\zeta_R \in C_c^\infty(B_R)$ equal to $1$ on $B_{R/2}$ with derivative supported in
  `annulusAR R`.
* `Papers.arxiv_2609_06013.tsupport_fderiv_radialCutoff_subset_annulusAR`,
  `Papers.arxiv_2609_06013.exists_norm_fderiv_radialCutoff_le`,
  `Papers.arxiv_2609_06013.exists_norm_laplacian_radialCutoff_le`: support confinement to $A_R$
  and scaling bounds $\|D\zeta_R\| \le C_\zeta R^{-1}$ and $|\Delta\zeta_R| \le C_\Delta R^{-2}$.
* `Papers.arxiv_2609_06013.mollifyVec3`,
  `Papers.arxiv_2609_06013.isClassicalDivergenceFreeOn_mollifyVec3`,
  `Papers.arxiv_2609_06013.integral_fderiv_radialCutoff_mollifyVec3_eq_zero`: smooth
  divergence-free convolution approximation of $\dot{H}^1$ solenoidal vector fields and zero-mean
  compatibility of $D\zeta_R(v_n)$ for Bogovskiĭ pressure testing.
* `Papers.arxiv_2609_06013.tendsto_eLpNorm_mollifyVec3_sub_six`,
  `Papers.arxiv_2609_06013.tendsto_eLpNorm_fderiv_mollifyVec3_sub_two`: strong convergence of
  `mollifyVec3` in $L^6(\mathbb{R}^3)$ and $\dot{H}^1(\mathbb{R}^3)$ along with local $L^2$/$L^3$
  set-integral corollaries.
* `Papers.arxiv_2609_06013.integral_cutoff_convection_self_eq`: local cubic convective
  integration by parts for weakly divergence-free fields in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`), Section 3 (`Proof of main
  result`, lines 535–544):
  * Radial cutoff $\zeta \in C_c^\infty(B_R)$ and derivative scaling (lines 535–539):
    `radialCutoff`, `contDiff_radialCutoff`, `tsupport_radialCutoff_subset_ball`,
    `radialCutoff_eq_one_of_mem_ball`, `tsupport_fderiv_radialCutoff_subset_annulusAR`,
    `exists_norm_fderiv_radialCutoff_le`, `exists_norm_laplacian_radialCutoff_le`.
  * Solenoidal regularization and local energy/convective testing (lines 540–544):
    `mollifyVec3`, `isClassicalDivergenceFreeOn_mollifyVec3`,
    `pointwiseDiv_radialCutoff_smul_mollifyVec3`,
    `integral_fderiv_radialCutoff_mollifyVec3_eq_zero`,
    `integral_cutoff_convection_self_eq`, `integral_radialCutoff_convection_self_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Rescaled Smooth Radial Cutoff $\zeta_R \in C_c^\infty(B_R)$ -/

/-- Reference smooth radial bump on $\mathbb{R}^3$ equal to $1$ on $\overline{B}_{5/8}$ and
supported in $B_{7/8}$. -/
def unitRadialBump : ContDiffBump (0 : Vec3) :=
  ⟨5 / 8, 7 / 8, by norm_num, by norm_num⟩

/-- Inner radius of `unitRadialBump`. -/
@[simp]
theorem unitRadialBump_rIn : unitRadialBump.rIn = 5 / 8 := by rfl

/-- Outer radius of `unitRadialBump`. -/
@[simp]
theorem unitRadialBump_rOut : unitRadialBump.rOut = 7 / 8 := by rfl

/-- Rescaled smooth radial cutoff $\zeta_R(x) := \chi_0(R^{-1} x)$ for $R > 0$ (and $0$ for
$R \le 0$), supported in $B_R$ and equal to $1$ on $B_{R/2}$. -/
def radialCutoff (R : ℝ) (x : Vec3) : ℝ :=
  if 0 < R then unitRadialBump (R⁻¹ • x) else 0

/-- Defining formula for `radialCutoff`. -/
theorem radialCutoff_def (R : ℝ) (x : Vec3) :
    radialCutoff R x = if 0 < R then unitRadialBump (R⁻¹ • x) else 0 := by rfl

/-- Pointwise evaluation of `radialCutoff R` for $R > 0$. -/
@[simp]
theorem radialCutoff_of_pos {R : ℝ} (hR : 0 < R) (x : Vec3) :
    radialCutoff R x = unitRadialBump (R⁻¹ • x) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hR hn

/-- Pointwise evaluation of `radialCutoff R` for $R \le 0$. -/
@[simp]
theorem radialCutoff_of_nonpos {R : ℝ} (hR : R ≤ 0) (x : Vec3) :
    radialCutoff R x = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hR)

private lemma radialCutoff_eq_fun_of_pos {R : ℝ} (hR : 0 < R) :
    radialCutoff R = fun x : Vec3 ↦ unitRadialBump (R⁻¹ • x) := by
  ext x; exact radialCutoff_of_pos hR x

/-- Smoothness ($C^\infty$) of `radialCutoff R` for $R > 0$. -/
theorem contDiff_radialCutoff {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (radialCutoff R) := by
  rw [radialCutoff_eq_fun_of_pos hR]
  exact unitRadialBump.contDiff.comp (contDiff_id.const_smul R⁻¹)

/-- Compact support of `radialCutoff R` for $R > 0$. -/
theorem hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff R) := by
  rw [radialCutoff_eq_fun_of_pos hR]
  exact unitRadialBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

/-- The topological support of `radialCutoff R` is strictly contained in $B_R(0)$ for $R > 0$. -/
theorem tsupport_radialCutoff_subset_ball {R : ℝ} (hR : 0 < R) :
    tsupport (radialCutoff R) ⊆ Metric.ball (0 : Vec3) R := by
  have hsub_closed : tsupport (radialCutoff R) ⊆ Metric.closedBall (0 : Vec3) (7 * R / 8) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support, radialCutoff_of_pos hR, ← Function.mem_support,
      unitRadialBump.support_eq, Metric.mem_ball, dist_zero_right, unitRadialBump_rOut,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR] at hx
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  exact hsub_closed.trans (Metric.closedBall_subset_ball (by linarith))

/-- Nonnegativity $0 \le \zeta_R(x)$ for $R > 0$. -/
theorem radialCutoff_nonneg {R : ℝ} (hR : 0 < R) (x : Vec3) : 0 ≤ radialCutoff R x := by
  rw [radialCutoff_of_pos hR]; exact unitRadialBump.nonneg

/-- Upper bound $\zeta_R(x) \le 1$ for $R > 0$. -/
theorem radialCutoff_le_one {R : ℝ} (hR : 0 < R) (x : Vec3) : radialCutoff R x ≤ 1 := by
  rw [radialCutoff_of_pos hR]; exact unitRadialBump.le_one

/-- Identity $\zeta_R(x) = 1$ on the inner open ball $B_{R/2}(0)$ for $R > 0$. -/
theorem radialCutoff_eq_one_of_mem_ball {R : ℝ} (hR : 0 < R) {x : Vec3}
    (hx : x ∈ Metric.ball (0 : Vec3) (R / 2)) : radialCutoff R x = 1 := by
  rw [radialCutoff_of_pos hR]
  refine unitRadialBump.one_of_mem_closedBall ?_
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_zero_right, unitRadialBump_rIn, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR]
  linarith

/-- Vanishing $\zeta_R(x) = 0$ outside the open ball $B_R(0)$ for $R > 0$. -/
theorem radialCutoff_eq_zero_of_notMem_ball {R : ℝ} (hR : 0 < R) {x : Vec3}
    (hx : x ∉ Metric.ball (0 : Vec3) R) : radialCutoff R x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (tsupport_radialCutoff_subset_ball hR hmem)

/-- Packaging of `radialCutoff R` ($R > 0$) as a scalar test function
$\zeta_R \in \mathcal{D}(\mathbb{R}^3, \mathbb{R})$. -/
def radialCutoffTestFunction {R : ℝ} (hR : 0 < R) : 𝓓((⊤ : Opens Vec3), ℝ) :=
  ⟨radialCutoff R, contDiff_radialCutoff hR, hasCompactSupport_radialCutoff hR, subset_univ _⟩

/-- Underlying function of `radialCutoffTestFunction`. -/
@[simp]
theorem coe_radialCutoffTestFunction {R : ℝ} (hR : 0 < R) :
    ((radialCutoffTestFunction hR : 𝓓((⊤ : Opens Vec3), ℝ)) : Vec3 → ℝ) = radialCutoff R := by rfl

/-- The topological support of $D\zeta_R$ is contained in `annulusAR R` for $R > 0$. -/
theorem tsupport_fderiv_radialCutoff_subset_annulusAR {R : ℝ} (hR : 0 < R) :
    tsupport (fderiv ℝ (radialCutoff R)) ⊆ annulusAR R := by
  let S : Set Vec3 := { x : Vec3 | 5 * R / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 7 * R / 8 }
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hS_sub : S ⊆ annulusAR R := fun x hx ↦ by
    rw [mem_annulusAR]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine (closure_minimal (fun x hx ↦ ?_) hS_closed).trans hS_sub
  rw [Function.mem_support] at hx
  by_contra hxS
  rcases lt_or_ge ‖x‖ (5 * R / 8) with hlt | hge
  · have heq : radialCutoff R =ᶠ[𝓝 x] fun _ : Vec3 ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with y hy
      rw [radialCutoff_of_pos hR]
      refine unitRadialBump.one_of_mem_closedBall ?_
      rw [mem_ball_zero_iff] at hy
      rw [mem_closedBall_zero_iff, unitRadialBump_rIn, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hR, inv_mul_le_iff₀ hR]
      linarith
    exact hx (by simpa using heq.fderiv_eq)
  · have hgt : 7 * R / 8 < ‖x‖ := lt_of_not_ge fun h2 ↦ hxS ⟨hge, h2⟩
    have heq : radialCutoff R =ᶠ[𝓝 x] (0 : Vec3 → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      rw [radialCutoff_of_pos hR]
      refine unitRadialBump.zero_of_le_dist ?_
      rw [dist_zero_right, unitRadialBump_rOut, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hR, le_inv_mul_iff₀ hR]
      linarith [show 7 * R / 8 < ‖y‖ from hy]
    exact hx (by simpa using heq.fderiv_eq)

/-- The topological support of $\Delta \zeta_R$ is contained in `annulusAR R` for $R > 0$. -/
theorem tsupport_laplacian_radialCutoff_subset_annulusAR {R : ℝ} (hR : 0 < R) :
    tsupport (Δ (radialCutoff R)) ⊆ annulusAR R := by
  have hsub : tsupport (Δ (radialCutoff R)) ⊆ tsupport (fderiv ℝ (radialCutoff R)) := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    rw [Function.mem_support, TauCeti.laplacian_eq_traceL] at hx
    have hf2 : x ∈ Function.support (fderiv ℝ (fderiv ℝ (radialCutoff R))) :=
      fun h0 ↦ hx (by simp [h0])
    exact tsupport_fderiv_subset ℝ (subset_tsupport _ hf2)
  exact hsub.trans (tsupport_fderiv_radialCutoff_subset_annulusAR hR)

/-- Uniform first-derivative scaling bound $\|D\zeta_R(x)\| \le C_\zeta R^{-1}$ for $R > 0$. -/
theorem exists_norm_fderiv_radialCutoff_le :
    ∃ Cζ : ℝ, 0 < Cζ ∧ ∀ {R : ℝ}, 0 < R → ∀ x : Vec3,
      ‖fderiv ℝ (radialCutoff R) x‖ ≤ Cζ * R⁻¹ := by
  have hb : ContDiff ℝ ∞ (unitRadialBump : Vec3 → ℝ) := unitRadialBump.contDiff
  obtain ⟨C₁, hC₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (unitRadialBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max C₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {R} hR x ↦ ?_⟩
  rw [radialCutoff_eq_fun_of_pos hR]
  have hd : HasFDerivAt (fun y : Vec3 ↦ unitRadialBump (R⁻¹ • y))
      ((fderiv ℝ unitRadialBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Vec3)) x :=
    (hb.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [hd.fderiv]
  calc ‖(fderiv ℝ unitRadialBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Vec3)‖
      ≤ ‖fderiv ℝ unitRadialBump (R⁻¹ • x)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ Vec3‖ :=
        opNorm_comp_le _ _
    _ ≤ max C₁ 1 * R⁻¹ := by
        refine mul_le_mul ((hC₁ _).trans (le_max_left _ _)) ?_ (norm_nonneg _) (by positivity)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) norm_id_le

/-- Uniform Laplacian scaling bound $\|\Delta \zeta_R(x)\| \le C_\Delta (R^2)^{-1}$ for $R > 0$. -/
theorem exists_norm_laplacian_radialCutoff_le :
    ∃ CΔ : ℝ, 0 < CΔ ∧ ∀ {R : ℝ}, 0 < R → ∀ x : Vec3,
      ‖Δ (radialCutoff R) x‖ ≤ CΔ * (R ^ 2)⁻¹ := by
  have hb2 : ContDiff ℝ 2 (unitRadialBump : Vec3 → ℝ) := unitRadialBump.contDiff
  have hcont : Continuous (Δ (unitRadialBump : Vec3 → ℝ)) :=
    continuousOn_univ.mp (hb2.contDiffOn.continuousOn_laplacian isOpen_univ)
  obtain ⟨C₂, hC₂⟩ := hcont.bounded_above_of_compact_support
    (unitRadialBump.hasCompactSupport.mono'
      ((subset_tsupport _).trans (TauCeti.tsupport_laplacian_subset _)))
  refine ⟨max C₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {R} hR x ↦ ?_⟩
  rw [radialCutoff_eq_fun_of_pos hR, TauCeti.laplacian_comp_smul_right, norm_smul,
    Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hR, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC₂ _).trans (le_max_left _ _)) (by positivity)

/-! ### 2. Smooth Divergence-Free Mollification in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ -/

/-- Smooth radial bump kernels on $\mathbb{R}^3$ with outer radius $\frac{1}{n + 1}$. -/
def mollifierBump (n : ℕ) : ContDiffBump (0 : Vec3) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

/-- Inner radius of `mollifierBump n`. -/
@[simp]
theorem mollifierBump_rIn (n : ℕ) : (mollifierBump n).rIn = 1 / (2 * ((n : ℝ) + 1)) := by rfl

/-- Outer radius of `mollifierBump n`. -/
@[simp]
theorem mollifierBump_rOut (n : ℕ) : (mollifierBump n).rOut = 1 / ((n : ℝ) + 1) := by rfl

private lemma tendsto_rOut_mollifierBump :
    Filter.Tendsto (fun n : ℕ ↦ (mollifierBump n).rOut) Filter.atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Smooth convolution regularization $v_n := \rho_n * v$ of $v : \mathbb{R}^3 \to \mathbb{R}^3$
against the unit-mass radial bump `(mollifierBump n).normed volume`. -/
def mollifyVec3 (n : ℕ) (v : Vec3 → Vec3) : Vec3 → Vec3 :=
  (mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v

/-- Defining convolution formula for `mollifyVec3`. -/
theorem mollifyVec3_def (n : ℕ) (v : Vec3 → Vec3) :
    mollifyVec3 n v =
      (mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v := by rfl

/-- Smoothness ($C^\infty$) of `mollifyVec3 n v` for
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem contDiff_mollifyVec3 {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyVec3 n v) :=
  (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifierBump n).contDiff_normed hv.locallyIntegrable

/-- The classical Fréchet derivative of `mollifyVec3 n v` equals the convolution of the normalized
bump kernel with the weak Fréchet derivative $D v$. -/
theorem fderiv_mollifyVec3 {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) (n : ℕ) :
    fderiv ℝ (mollifyVec3 n v) =
      (mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dv := by
  have hflip : mollifyVec3 n v =
      v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (mollifierBump n).normed volume := by
    rw [mollifyVec3_def, MeasureTheory.convolution_flip]
  ext1 x
  rw [hflip, hDv.fderiv_convolution_right hv.locallyIntegrable
    ((hv.memLp_weakFDeriv hDv).locallyIntegrable (by norm_num)) ((mollifierBump n).normed volume)
    (mollifierBump n).contDiff_normed (mollifierBump n).hasCompactSupport_normed x
    (fun _ _ ↦ trivial), MeasureTheory.convolution_flip]

/-- If $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ is weakly divergence-free on $\mathbb{R}^3$,
then every mollification `mollifyVec3 n v` is classically divergence-free on $\mathbb{R}^3$. -/
theorem isClassicalDivergenceFreeOn_mollifyVec3 {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ v) (n : ℕ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (mollifyVec3 n v) := by
  obtain ⟨Dv, hDv, hDv_lp, _⟩ := hv.exists_hasWeakFDerivOn
  refine ⟨((contDiff_mollifyVec3 hv n).differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
  rw [TauCeti.PDE.pointwiseDiv_apply, ← TauCeti.traceCLM_apply, fderiv_mollifyVec3 hv hDv n]
  have hint : Integrable
      (fun t : Vec3 ↦ (mollifierBump n).normed volume t • Dv (x - t)) volume :=
    ((mollifierBump n).hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((mollifierBump n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
      (hDv_lp.locallyIntegrable (by norm_num)) x).integrable
  change (TauCeti.traceCLM ℝ Vec3)
      (∫ t : Vec3, (mollifierBump n).normed volume t • Dv (x - t)) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  have hmp : MeasurePreserving (fun t : Vec3 ↦ x - t) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (μ := (volume : Measure Vec3)) x).comp
        (Measure.measurePreserving_neg (volume : Measure Vec3))
  have hae : ∀ᵐ t : Vec3 ∂volume,
      LinearMap.trace ℝ Vec3 (Dv (x - t) : Vec3 →ₗ[ℝ] Vec3) = 0 :=
    hmp.quasiMeasurePreserving.ae
      (IncompressibleNavierStokes.ae_trace_eq_zero_of_isWeakDivergenceFreeOn hdiv hDv)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with t ht
  simp [map_smul, TauCeti.traceCLM_apply, ht]

/-- Pointwise divergence formula $\mathrm{div}(\zeta_R v_n)(x) = D\zeta_R(x)(v_n(x))$ for the
cutoff solenoidal mollification when $R > 0$. -/
theorem pointwiseDiv_radialCutoff_smul_mollifyVec3 {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ v)
    {R : ℝ} (hR : 0 < R) (n : ℕ) (x : Vec3) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ radialCutoff R y • mollifyVec3 n v y) x =
      fderiv ℝ (radialCutoff R) x (mollifyVec3 n v x) := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.trace_fderiv_smul ((contDiff_radialCutoff hR).differentiable (by simp) x)
      ((contDiff_mollifyVec3 hv n).differentiable (by simp) x)]
  have h0 : LinearMap.trace ℝ Vec3 (fderiv ℝ (mollifyVec3 n v) x : Vec3 →ₗ[ℝ] Vec3) = 0 := by
    rw [← TauCeti.PDE.pointwiseDiv_apply]
    exact (isClassicalDivergenceFreeOn_mollifyVec3 hv hdiv n).pointwiseDiv_eq_zero (mem_univ x)
  rw [h0, mul_zero, zero_add]

/-- Zero-integral compatibility $\int_{\mathbb{R}^3} D\zeta_R(x)(v_n(x))\,dx = 0$ for $R > 0$ and
weakly divergence-free $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem integral_fderiv_radialCutoff_mollifyVec3_eq_zero {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ v)
    {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∫ x, fderiv ℝ (radialCutoff R) x (mollifyVec3 n v x) = 0 := by
  let Φ : 𝓓((⊤ : Opens Vec3), Vec3) :=
    ⟨fun y ↦ radialCutoff R y • mollifyVec3 n v y,
      (contDiff_radialCutoff hR).smul (contDiff_mollifyVec3 hv n),
      (hasCompactSupport_radialCutoff hR).smul_right, subset_univ _⟩
  have hzero := TestFunction.integral_divergenceCLM_eq_zero (μ := (volume : Measure Vec3)) Φ
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hzero
  rw [← pointwiseDiv_radialCutoff_smul_mollifyVec3 hv hdiv hR n x,
    TauCeti.PDE.pointwiseDiv_apply, TestFunction.divergenceCLM_apply]
  rfl

/-- Global $L^6(\mathbb{R}^3)$ convergence `eLpNorm (mollifyVec3 n v - v) 6 volume → 0` for
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem tendsto_eLpNorm_mollifyVec3_sub_six {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) :
    Filter.Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) 6 volume) Filter.atTop (𝓝 0) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  exact TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num)
    tendsto_rOut_mollifierBump hv.memLp_six

/-- Global $L^2(\mathbb{R}^3)$ gradient convergence
`eLpNorm (fderiv ℝ (mollifyVec3 n v) - Dv) 2 volume → 0` for $v \in \dot{H}^1(\mathbb{R}^3;
\mathbb{R}^3)$ with weak derivative $D v$. -/
theorem tendsto_eLpNorm_fderiv_mollifyVec3_sub_two
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) :
    Filter.Tendsto (fun n ↦ eLpNorm (fderiv ℝ (mollifyVec3 n v) - Dv) 2 volume)
      Filter.atTop (𝓝 0) := by
  have hlim := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by norm_num)
    tendsto_rOut_mollifierBump (hv.memLp_weakFDeriv hDv)
  exact hlim.congr fun n ↦ by rw [← fderiv_mollifyVec3 hv hDv n]

private lemma memLp_mollifyVec3_six {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (n : ℕ) :
    MemLp (mollifyVec3 n v) 6 volume := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  exact (TauCeti.eLpNorm_normed_convolution_le (by norm_num) (mollifierBump n)
    hv.memLp_six).trans_lt hv.memLp_six.eLpNorm_lt_top

private lemma tendsto_eLpNorm_restrict_mollifyVec3_sub
    {v : Vec3 → Vec3} (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    {S : Set Vec3} (hS_fin : volume S < ⊤) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp6 : p ≤ 6) :
    Filter.Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) p (volume.restrict S))
      Filter.atTop (𝓝 0) := by
  have h6_res : Filter.Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) 6 (volume.restrict S))
      Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_mollifyVec3_sub_six hv) (fun _ ↦ zero_le)
      (fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hexp : 0 ≤ 1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top (by norm_num) hp6))
      (ENNReal.toReal_mono (by norm_num) hp6)
  let c : ℝ≥0∞ := (volume.restrict S Set.univ) ^ (1 / p.toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hc_ne : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp (by simpa using hS_fin.ne)
  have hmul : Filter.Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) 6 (volume.restrict S) * c)
      Filter.atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h6_res (Or.inr hc_ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp6 (pos_iff_ne_zero.mpr hp0)

private lemma norm_toLp_cube_eq_setIntegral {S : Set Vec3} {w : Vec3 → Vec3}
    (hw : MemLp w 3 (volume.restrict S)) :
    ‖hw.toLp w‖ ^ 3 = ∫ x in S, ‖w x‖ ^ 3 := by
  have h1 : ∫ x in S, ‖(hw.toLp w : Vec3 → Vec3) x‖ ^ 3 = ‖hw.toLp w‖ ^ 3 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      Lp.integral_norm_rpow_eq_norm_rpow (p := (3 : ℝ≥0∞)) (by norm_num) (by norm_num) (hw.toLp w)
  refine h1.symm.trans (integral_congr_ae (hw.coeFn_toLp.mono fun x hx ↦ ?_))
  dsimp only
  rw [hx]

/-- Convergence of $\int_S \|v_n\|^2 \to \int_S \|v\|^2$ on any finite-measure set $S$. -/
theorem tendsto_setIntegral_norm_sq_mollifyVec3 {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {S : Set Vec3} (hS_fin : volume S < ⊤) :
    Filter.Tendsto (fun n ↦ ∫ x in S, ‖mollifyVec3 n v x‖ ^ 2)
      Filter.atTop (𝓝 (∫ x in S, ‖v x‖ ^ 2)) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  exact tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    ((hv.memLp_six.restrict S).mono_exponent (by norm_num))
    (fun n ↦ ((memLp_mollifyVec3_six hv n).restrict S).mono_exponent (by norm_num))
    (tendsto_eLpNorm_restrict_mollifyVec3_sub hv hS_fin (by norm_num) (by norm_num))

/-- Convergence of $\int_S \|v_n\|^3 \to \int_S \|v\|^3$ on any finite-measure set $S$. -/
theorem tendsto_setIntegral_norm_cube_mollifyVec3 {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {S : Set Vec3} (hS_fin : volume S < ⊤) :
    Filter.Tendsto (fun n ↦ ∫ x in S, ‖mollifyVec3 n v x‖ ^ 3)
      Filter.atTop (𝓝 (∫ x in S, ‖v x‖ ^ 3)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  have hv3 : MemLp v 3 (volume.restrict S) :=
    (hv.memLp_six.restrict S).mono_exponent (by norm_num)
  have hmn3 : ∀ n, MemLp (mollifyVec3 n v) 3 (volume.restrict S) := fun n ↦
    ((memLp_mollifyVec3_six hv n).restrict S).mono_exponent (by norm_num)
  have hLp : Filter.Tendsto (fun n ↦ (hmn3 n).toLp (mollifyVec3 n v))
      Filter.atTop (𝓝 (hv3.toLp v)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using
      tendsto_eLpNorm_restrict_mollifyVec3_sub hv hS_fin (by norm_num) (by norm_num)
  simpa only [norm_toLp_cube_eq_setIntegral] using (hLp.norm).pow 3

/-- Convergence of $\int_S \|v_n - v\|^3 \to 0$ on any finite-measure set $S$. -/
theorem tendsto_setIntegral_norm_mollifyVec3_sub_three {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {S : Set Vec3} (hS_fin : volume S < ⊤) :
    Filter.Tendsto (fun n ↦ ∫ x in S, ‖mollifyVec3 n v x - v x‖ ^ 3) Filter.atTop (𝓝 0) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  have hv3 : MemLp v 3 (volume.restrict S) :=
    (hv.memLp_six.restrict S).mono_exponent (by norm_num)
  have hd3 : ∀ n, MemLp (mollifyVec3 n v - v) 3 (volume.restrict S) := fun n ↦
    (((memLp_mollifyVec3_six hv n).restrict S).mono_exponent (by norm_num)).sub hv3
  have hLp : Filter.Tendsto (fun n ↦ (hd3 n).toLp (mollifyVec3 n v - v))
      Filter.atTop (𝓝 (0 : Lp Vec3 3 (volume.restrict S))) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hed : ∀ n, edist ((hd3 n).toLp (mollifyVec3 n v - v)) 0 =
        eLpNorm (mollifyVec3 n v - v) 3 (volume.restrict S) := fun _ ↦ by simp
    simpa only [hed] using
      tendsto_eLpNorm_restrict_mollifyVec3_sub hv hS_fin (by norm_num) (by norm_num)
  have hpow : Filter.Tendsto (fun n ↦ ‖(hd3 n).toLp (mollifyVec3 n v - v)‖ ^ 3)
      Filter.atTop (𝓝 0) := by
    simpa using (hLp.norm).pow 3
  exact hpow.congr fun n ↦ norm_toLp_cube_eq_setIntegral (hd3 n)

/-- Global $L^2$ gradient integral convergence $\int_{\mathbb{R}^3} \|D v_n - D v\|^2 \to 0$. -/
theorem tendsto_integral_fderiv_mollifyVec3_sub_sq
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) :
    Filter.Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2)
      Filter.atTop (𝓝 0) := by
  have hDv2 : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hmn2 : ∀ n, MemLp (fderiv ℝ (mollifyVec3 n v) - Dv) 2 volume := fun n ↦ by
    have hf : MemLp (fderiv ℝ (mollifyVec3 n v)) 2 volume := by
      rw [MemLp, fderiv_mollifyVec3 hv hDv n]
      exact (TauCeti.eLpNorm_normed_convolution_le (by norm_num) (mollifierBump n)
        hDv2).trans_lt hDv2.eLpNorm_lt_top
    exact hf.sub hDv2
  have hlim := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub MemLp.zero hmn2
    (by simpa using tendsto_eLpNorm_fderiv_mollifyVec3_sub_two hv hDv)
  simpa using hlim

/-! ### 3. Local Cubic Convective Integration by Parts -/

private lemma ennreal_cubic_holder_bounds :
    (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ ∧
    (2 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ = (((3 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ ∧
    (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = (((3 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ ∧
    (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
    (2 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
    (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 ∧
    (3 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
    (((3 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ + (6 : ℝ≥0∞)⁻¹ ≤ 1 ∧
    (3 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
  have h6 : (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := rfl
  have h3 : (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) := rfl
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h6, h3, h2, h1, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num)]
  simp only [← ENNReal.coe_add, ENNReal.coe_inj, ENNReal.coe_le_coe, ← NNReal.coe_inj,
    ← NNReal.coe_le_coe]
  push_cast; norm_num

/-- Local cubic convective integration by parts for weakly divergence-free fields in
$\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$: for every smooth compactly supported scalar cutoff
$\theta \in \mathcal{D}(\mathbb{R}^3, \mathbb{R})$,
$\int \theta(x) \langle D v(x)(v(x)), v(x) \rangle\,dx =
-\frac{1}{2} \int (D\theta(x)(v(x))) \|v(x)\|^2\,dx$. -/
theorem integral_cutoff_convection_self_eq
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (θ : 𝓓((⊤ : Opens Vec3), ℝ)) :
    ∫ x, (θ : Vec3 → ℝ) x * ⟪Dv x (v x), v x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x, (fderiv ℝ (θ : Vec3 → ℝ) x (v x)) * ‖v x‖ ^ 2 := by
  let q32 : ℝ≥0∞ := ((3 / 2 : ℝ≥0) : ℝ≥0∞)
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ q32) := ⟨by
    change ((1 : ℝ≥0) : ℝ≥0∞) ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast; norm_num⟩
  have hb := ennreal_cubic_holder_bounds
  have hv_lp : MemLp v 6 volume := hv.memLp_six
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  let B₁ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  have hψ_weak := hDv.bilin_of_memLp B₁ (p := 6) (p' := 2) (q := 6) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hDv
    (fun K _ _ ↦ hv_lp.restrict K) (fun K _ _ ↦ hDv_lp.restrict K)
    (fun K _ _ ↦ hv_lp.restrict K) (fun K _ _ ↦ hDv_lp.restrict K)
  set ψ : Vec3 → ℝ := fun x ↦ B₁ (v x) (v x)
  set Dψ : Vec3 → (Vec3 →L[ℝ] ℝ) := fun x ↦
    B₁.precompL Vec3 (Dv x) (v x) + B₁.precompR Vec3 (v x) (Dv x)
  have htr66 : ENNReal.HolderTriple 6 6 3 := ⟨hb.1⟩
  have htr26 : ENNReal.HolderTriple 2 6 q32 := ⟨hb.2.1⟩
  have htr62 : ENNReal.HolderTriple 6 2 q32 := ⟨hb.2.2.1⟩
  have hψ_lp : MemLp ψ 3 volume := B₁.memLp_of_bilin 3 hv_lp hv_lp
  have hDψ_lp : MemLp Dψ q32 volume :=
    ((B₁.precompL Vec3).memLp_of_bilin q32 hDv_lp hv_lp).add
      ((B₁.precompR Vec3).memLp_of_bilin q32 hv_lp hDv_lp)
  let B₂ : ℝ →L[ℝ] Vec3 →L[ℝ] Vec3 := ContinuousLinearMap.lsmul ℝ ℝ
  have hu₃_weak := hψ_weak.bilin_of_memLp B₂ (p := 3) (p' := q32) (q := 6) (q' := 2)
    (by norm_num) ENNReal.coe_ne_top (by norm_num) (by norm_num)
    hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2 hDv
    (fun K _ _ ↦ hψ_lp.restrict K) (fun K _ _ ↦ hDψ_lp.restrict K)
    (fun K _ _ ↦ hv_lp.restrict K) (fun K _ _ ↦ hDv_lp.restrict K)
  set u₃ : Vec3 → Vec3 := fun x ↦ B₂ (ψ x) (v x)
  set Du₃ : Vec3 → (Vec3 →L[ℝ] Vec3) := fun x ↦
    B₂.precompL Vec3 (Dψ x) (v x) + B₂.precompR Vec3 (ψ x) (Dv x)
  have hibp := hu₃_weak.integral_inner_gradient_eq_neg_integral_smul_trace θ
  have hlhs : ∫ x, ⟪∇ (θ : Vec3 → ℝ) x, u₃ x⟫_ℝ =
      ∫ x, (fderiv ℝ (θ : Vec3 → ℝ) x (v x)) * ‖v x‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hψx : ψ x = ‖v x‖ ^ 2 := by
      dsimp only [ψ, B₁]
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    change ⟪∇ (θ : Vec3 → ℝ) x, ψ x • v x⟫_ℝ = _
    rw [inner_smul_right, inner_gradient_left, hψx, mul_comm]
  have hrhs_ae : ∀ᵐ x ∂volume,
      (θ : Vec3 → ℝ) x • LinearMap.trace ℝ Vec3 (Du₃ x : Vec3 →ₗ[ℝ] Vec3) =
        2 * ((θ : Vec3 → ℝ) x * ⟪Dv x (v x), v x⟫_ℝ) := by
    filter_upwards [IncompressibleNavierStokes.ae_trace_eq_zero_of_isWeakDivergenceFreeOn hdiv hDv]
      with x hxtr
    have hlin : (Du₃ x : Vec3 →ₗ[ℝ] Vec3) =
        (Dψ x : Vec3 →ₗ[ℝ] ℝ).smulRight (v x) + ψ x • (Dv x : Vec3 →ₗ[ℝ] Vec3) := by
      ext y; simp [Du₃, B₂]
    have hDψ_self : Dψ x (v x) = 2 * ⟪Dv x (v x), v x⟫_ℝ := by
      dsimp only [Dψ, B₁]
      simp only [add_apply, precompL_apply, precompR_apply, comp_apply, compL_apply]
      rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm (v x)]
      ring
    rw [hlin, map_add, LinearMap.trace_smulRight, map_smul, hxtr, smul_zero, add_zero,
      ContinuousLinearMap.coe_coe, hDψ_self, smul_eq_mul]
    ring
  rw [hlhs, integral_congr_ae hrhs_ae, integral_const_mul] at hibp
  linarith

/-- Specialization of `integral_cutoff_convection_self_eq` to the rescaled radial cutoff
`radialCutoff R` for $R > 0$. -/
theorem integral_radialCutoff_convection_self_eq
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    {R : ℝ} (hR : 0 < R) :
    ∫ x, radialCutoff R x * ⟪Dv x (v x), v x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x, (fderiv ℝ (radialCutoff R) x (v x)) * ‖v x‖ ^ 2 :=
  integral_cutoff_convection_self_eq hv hdiv hDv (radialCutoffTestFunction hR)

end Papers.arxiv_2609_06013

end
