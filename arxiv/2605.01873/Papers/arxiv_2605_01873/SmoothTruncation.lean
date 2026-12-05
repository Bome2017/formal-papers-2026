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
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Papers.arxiv_2605_01873.Defs
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Moving-Window Cutoffs and Smooth Convex Threshold Truncations

Develops the uniform spatial compact-support predicate on slabs, the moving-window cutoff calculus,
the normalized smooth bump mollifier and smooth convex positive-part family
$\Phi_{a,\varepsilon}$, the pointwise smooth-truncation vorticity-magnitude evolution equation,
spatial divergence and Green second-identity integrations by parts, and the localized
smooth-truncation finite-interval slab balance for `arXiv:2605.01873v3`.

## Main declarations
* `HasCompactSpatialSupportOn`, `hasCompactSpatialSupportOn_of_hasCompactSupport`
* `movingWindowCoord`, `movingWindowCutoff`, `timeDeriv_movingWindowCutoff`,
  `convection_movingWindowCutoff`, `materialDeriv_movingWindowCutoff`,
  `laplacian_movingWindowCutoff`, `hasCompactSpatialSupportOn_movingWindowCutoff`
* `stdMollifier`, `scaledMollifier`, `smoothStep`, `smoothPosPart`
* `smoothPosPart_vorticityMag_evolution_eq`, `localized_smooth_threshold_slab_eq`

## Source correspondence
* `\label{eq:smooth-threshold}` — `stdMollifier`, `scaledMollifier`, `smoothStep`,
  `smoothPosPart`, `smoothPosPart_vorticityMag_evolution_eq`,
  `localized_smooth_threshold_slab_eq`
* `\label{thm:localized-threshold}` — `HasCompactSpatialSupportOn`,
  `hasCompactSpatialSupportOn_of_hasCompactSupport`, `movingWindowCoord`, `movingWindowCutoff`,
  `timeDeriv_movingWindowCutoff`, `convection_movingWindowCutoff`,
  `materialDeriv_movingWindowCutoff`, `laplacian_movingWindowCutoff`,
  `hasCompactSpatialSupportOn_movingWindowCutoff`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace InnerProductSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter
open TopologicalSpace
open scoped ContDiff ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Spatial compact support on slabs and moving-window cutoff calculus -/

/-- Uniform spatial compact support of a space-time function $\varphi$ on the slab
$\mathbb{R}^3 \times [t_0, t_1]$: there exists $R > 0$ such that $\varphi(x, t) = 0$ whenever
$t \in [t_0, t_1]$ and $R \le \|x\|$. -/
def HasCompactSpatialSupportOn (t₀ t₁ : ℝ) (φ : Spacetime3 → ℝ) : Prop :=
  ∃ R > 0, ∀ z : Spacetime3, z.2 ∈ Set.Icc t₀ t₁ → R ≤ ‖z.1‖ → φ z = 0

lemma hasCompactSpatialSupportOn_def (t₀ t₁ : ℝ) (φ : Spacetime3 → ℝ) :
    HasCompactSpatialSupportOn t₀ t₁ φ =
      (∃ R > 0, ∀ z : Spacetime3, z.2 ∈ Set.Icc t₀ t₁ → R ≤ ‖z.1‖ → φ z = 0) := rfl

@[simp, grind =]
lemma hasCompactSpatialSupportOn_iff {t₀ t₁ : ℝ} {φ : Spacetime3 → ℝ} :
    HasCompactSpatialSupportOn t₀ t₁ φ ↔
      ∃ R > 0, ∀ z : Spacetime3, z.2 ∈ Set.Icc t₀ t₁ → R ≤ ‖z.1‖ → φ z = 0 := Iff.rfl

/-- Every compactly supported space-time function has uniform spatial compact support on any slab
$\mathbb{R}^3 \times [t_0, t_1]$. -/
theorem hasCompactSpatialSupportOn_of_hasCompactSupport {t₀ t₁ : ℝ} {φ : Spacetime3 → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSpatialSupportOn t₀ t₁ φ := by
  obtain ⟨R, hR, hbound⟩ := hφ.isBounded.exists_pos_norm_lt
  refine ⟨R, hR, fun z _ hz ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  exact (hz.trans (norm_fst_le z)).not_gt (hbound z hmem)

/-- Rescaled moving-window spatial coordinate $y(x, t) = R(t)^{-1} (x - X(t))$ centered at
$X(t) \in \mathbb{R}^3$ with spatial scale $R(t) \in \mathbb{R}$. -/
def movingWindowCoord (X : ℝ → Vec3) (R : ℝ → ℝ) (z : Spacetime3) : Vec3 :=
  (R z.2)⁻¹ • (z.1 - X z.2)

lemma movingWindowCoord_def (X : ℝ → Vec3) (R : ℝ → ℝ) (z : Spacetime3) :
    movingWindowCoord X R z = (R z.2)⁻¹ • (z.1 - X z.2) := rfl

@[simp, grind =]
lemma movingWindowCoord_apply (X : ℝ → Vec3) (R : ℝ → ℝ) (z : Spacetime3) :
    movingWindowCoord X R z = (R z.2)⁻¹ • (z.1 - X z.2) := rfl

/-- Moving-window space-time cutoff $\varphi(x, t) = \eta(R(t)^{-1} (x - X(t)))$ built from a
spatial profile $\eta : \mathbb{R}^3 \to \mathbb{R}$, center trajectory $X : \mathbb{R} \to
\mathbb{R}^3$, and scale $R : \mathbb{R} \to \mathbb{R}$. -/
def movingWindowCutoff (η : Vec3 → ℝ) (X : ℝ → Vec3) (R : ℝ → ℝ) (z : Spacetime3) : ℝ :=
  η (movingWindowCoord X R z)

lemma movingWindowCutoff_def (η : Vec3 → ℝ) (X : ℝ → Vec3) (R : ℝ → ℝ) (z : Spacetime3) :
    movingWindowCutoff η X R z = η (movingWindowCoord X R z) := rfl

@[simp, grind =]
lemma movingWindowCutoff_apply (η : Vec3 → ℝ) (X : ℝ → Vec3) (R : ℝ → ℝ) (z : Spacetime3) :
    movingWindowCutoff η X R z = η (movingWindowCoord X R z) := rfl

/-- Temporal partial derivative of the moving-window cutoff
$\partial_t \varphi = -R^{-1} \langle \dot{X}, \nabla\eta(y) \rangle - (\dot{R}/R) \langle y,
\nabla\eta(y) \rangle$ when $R(t) > 0$. -/
theorem timeDeriv_movingWindowCutoff {η : Vec3 → ℝ} {X : ℝ → Vec3} {R : ℝ → ℝ}
    {z : Spacetime3} (hX : ContDiff ℝ 1 X) (hR : ContDiff ℝ 1 R) (hη : ContDiff ℝ 1 η)
    (hRpos : 0 < R z.2) :
    deriv (fun s ↦ movingWindowCutoff η X R (z.1, s)) z.2 =
      -(R z.2)⁻¹ * ⟪deriv X z.2, ∇ η (movingWindowCoord X R z)⟫ -
        (deriv R z.2 / R z.2) * ⟪movingWindowCoord X R z, ∇ η (movingWindowCoord X R z)⟫ := by
  have hRne : R z.2 ≠ 0 := hRpos.ne'
  have hRd : HasDerivAt R (deriv R z.2) z.2 := ((hR.differentiable one_ne_zero) z.2).hasDerivAt
  have hXd : HasDerivAt X (deriv X z.2) z.2 := ((hX.differentiable one_ne_zero) z.2).hasDerivAt
  have hinv : HasDerivAt (fun s ↦ (R s)⁻¹) (-(deriv R z.2) / R z.2 ^ 2) z.2 := hRd.inv hRne
  have hsub : HasDerivAt (fun s ↦ z.1 - X s) (-deriv X z.2) z.2 := hXd.const_sub z.1
  have hy : HasDerivAt (fun s ↦ movingWindowCoord X R (z.1, s))
      ((R z.2)⁻¹ • (-deriv X z.2) + (-(deriv R z.2) / R z.2 ^ 2) • (z.1 - X z.2)) z.2 :=
    hinv.smul hsub
  have hηg : HasFDerivAt η (toDual ℝ Vec3 (∇ η (movingWindowCoord X R z)))
      (movingWindowCoord X R z) :=
    (((hη.differentiable one_ne_zero) (movingWindowCoord X R z)).hasGradientAt).hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ movingWindowCutoff η X R (z.1, s))
      (toDual ℝ Vec3 (∇ η (movingWindowCoord X R z))
        ((R z.2)⁻¹ • (-deriv X z.2) + (-(deriv R z.2) / R z.2 ^ 2) • (z.1 - X z.2))) z.2 :=
    hηg.comp_hasDerivAt z.2 hy
  rw [hcomp.deriv, toDual_apply_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_neg_right, movingWindowCoord_def, real_inner_smul_left,
    real_inner_comm (∇ η _) (deriv X z.2), real_inner_comm (∇ η _) (z.1 - X z.2)]
  field_simp [hRne]
  ring

/-- Spatial convective derivative of the moving-window cutoff
$\langle u(z), \nabla_x \varphi(z) \rangle = R(t)^{-1} \langle u(z), \nabla\eta(y) \rangle$. -/
theorem convection_movingWindowCutoff (u : Spacetime3 → Vec3) {η : Vec3 → ℝ} (X : ℝ → Vec3)
    (R : ℝ → ℝ) (z : Spacetime3) (hη : ContDiff ℝ 1 η) :
    ⟪u z, ∇ (fun x ↦ movingWindowCutoff η X R (x, z.2)) z.1⟫ =
      (R z.2)⁻¹ * ⟪u z, ∇ η (movingWindowCoord X R z)⟫ := by
  have hy : HasFDerivAt (fun x : Vec3 ↦ movingWindowCoord X R (x, z.2))
      ((R z.2)⁻¹ • ContinuousLinearMap.id ℝ Vec3) z.1 := by
    convert (((hasFDerivAt_id (𝕜 := ℝ) z.1).sub_const (X z.2)).const_smul (R z.2)⁻¹) using 1
    ext x; simp
  have hηg : HasFDerivAt η (toDual ℝ Vec3 (∇ η (movingWindowCoord X R z)))
      (movingWindowCoord X R z) :=
    (((hη.differentiable one_ne_zero) (movingWindowCoord X R z)).hasGradientAt).hasFDerivAt
  change ⟪u z, ∇ (η ∘ fun x ↦ movingWindowCoord X R (x, z.2)) z.1⟫ = _
  rw [real_inner_comm, inner_gradient_left, (hηg.comp z.1 hy).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, toDual_apply_apply, real_inner_smul_right,
    real_inner_comm (∇ η _) (u z)]

/-- Material transport derivative of the moving-window cutoff
$(\partial_t + u \cdot \nabla_x)\varphi = R^{-1} \langle u - \dot{X}, \nabla\eta(y) \rangle -
(\dot{R}/R) \langle y, \nabla\eta(y) \rangle$ into center-motion and scale-motion fluxes. -/
theorem materialDeriv_movingWindowCutoff (u : Spacetime3 → Vec3) {η : Vec3 → ℝ}
    {X : ℝ → Vec3} {R : ℝ → ℝ} {z : Spacetime3} (hX : ContDiff ℝ 1 X) (hR : ContDiff ℝ 1 R)
    (hη : ContDiff ℝ 1 η) (hRpos : 0 < R z.2) :
    deriv (fun s ↦ movingWindowCutoff η X R (z.1, s)) z.2 +
        ⟪u z, ∇ (fun x ↦ movingWindowCutoff η X R (x, z.2)) z.1⟫ =
      (R z.2)⁻¹ * ⟪u z - deriv X z.2, ∇ η (movingWindowCoord X R z)⟫ -
        (deriv R z.2 / R z.2) * ⟪movingWindowCoord X R z, ∇ η (movingWindowCoord X R z)⟫ := by
  rw [timeDeriv_movingWindowCutoff hX hR hη hRpos, convection_movingWindowCutoff u X R z hη,
    inner_sub_left]
  ring

/-- Spatial Laplacian of the moving-window cutoff
$\Delta_x \varphi(x, t) = R(t)^{-2} \Delta_y \eta(y)$. -/
theorem laplacian_movingWindowCutoff (η : Vec3 → ℝ) (X : ℝ → Vec3) (R : ℝ → ℝ)
    (z : Spacetime3) :
    Δ (fun x ↦ movingWindowCutoff η X R (x, z.2)) z.1 =
      (R z.2)⁻¹ ^ 2 * Δ η (movingWindowCoord X R z) := by
  have hfun : (fun x : Vec3 ↦ movingWindowCutoff η X R (x, z.2)) =
      fun x : Vec3 ↦ (fun w : Vec3 ↦ η ((R z.2)⁻¹ • w)) (x + -X z.2) := by
    funext x; simp [sub_eq_add_neg]
  have h1 := congr_fun (TauCeti.laplacian_comp_add_right
    (fun w : Vec3 ↦ η ((R z.2)⁻¹ • w)) (-X z.2)) z.1
  have h2 := congr_fun (TauCeti.laplacian_comp_smul_right (R z.2)⁻¹ η) (z.1 + -X z.2)
  rw [hfun]
  exact h1.trans (by simpa [movingWindowCoord_def, sub_eq_add_neg] using h2)

/-- A moving-window cutoff with compactly supported profile $\eta$, continuous center $X$, and
continuous positive scale $R$ on $[t_0, t_1]$ has uniform spatial compact support on
$\mathbb{R}^3 \times [t_0, t_1]$. -/
theorem hasCompactSpatialSupportOn_movingWindowCutoff {t₀ t₁ : ℝ} {η : Vec3 → ℝ}
    {X : ℝ → Vec3} {R : ℝ → ℝ} (ht : t₀ ≤ t₁) (hX : ContinuousOn X (Icc t₀ t₁))
    (hR : ContinuousOn R (Icc t₀ t₁)) (hRpos : ∀ t ∈ Icc t₀ t₁, 0 < R t)
    (hη : HasCompactSupport η) :
    HasCompactSpatialSupportOn t₀ t₁ (movingWindowCutoff η X R) := by
  obtain ⟨K, hKpos, hK⟩ := hη.isBounded.exists_pos_norm_lt
  have hne : (Icc t₀ t₁).Nonempty := nonempty_Icc.mpr ht
  obtain ⟨tX, htX, hmaxX⟩ := isCompact_Icc.exists_isMaxOn hne hX.norm
  obtain ⟨tR, htR, hmaxR⟩ := isCompact_Icc.exists_isMaxOn hne hR
  have hMR_pos : 0 < R tR := hRpos tR htR
  let R₀ : ℝ := ‖X tX‖ + K * R tR + 1
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ ‖X tX‖ := norm_nonneg _
    have : 0 < K * R tR := mul_pos hKpos hMR_pos
    dsimp [R₀]; linarith
  refine ⟨R₀, hR₀_pos, fun z hz hnorm ↦ ?_⟩
  rw [movingWindowCutoff_def]
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hy_lt : ‖movingWindowCoord X R z‖ < K := hK _ hmem
  have hRz_pos : 0 < R z.2 := hRpos z.2 hz
  have hRz_le : R z.2 ≤ R tR := hmaxR hz
  have hXz_le : ‖X z.2‖ ≤ ‖X tX‖ := hmaxX hz
  have hy_norm : ‖movingWindowCoord X R z‖ = (R z.2)⁻¹ * ‖z.1 - X z.2‖ := by
    rw [movingWindowCoord_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRz_pos.le)]
  have htri : ‖z.1‖ - ‖X z.2‖ ≤ ‖z.1 - X z.2‖ := norm_sub_norm_le z.1 (X z.2)
  have hdiff : K * R z.2 < ‖z.1 - X z.2‖ := by
    have hKR : K * R z.2 ≤ K * R tR := mul_le_mul_of_nonneg_left hRz_le hKpos.le
    dsimp [R₀] at hnorm
    linarith
  have hK_lt : K < ‖movingWindowCoord X R z‖ := by
    rw [hy_norm, lt_inv_mul_iff₀ hRz_pos]
    linarith
  exact hy_lt.not_gt hK_lt

/-! ### 2. Smooth mollifier, smooth step, and convex truncation functions -/

/-- Canonical normalized even smooth bump mollifier $\rho \in C_c^\infty((-1, 1))$ equal to a
constant on $[-1/2, 1/2]$ and normalized so that $\int_{\mathbb{R}} \rho = 1$. -/
def stdMollifier : ℝ → ℝ :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).normed volume

lemma stdMollifier_def :
    stdMollifier =
      (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).normed volume := rfl

/-- Rescaled smooth mollifier $\rho_\varepsilon(s) = \varepsilon^{-1} \rho(s / \varepsilon)$ on
$\mathbb{R}$. -/
def scaledMollifier (ε s : ℝ) : ℝ :=
  ε⁻¹ * stdMollifier (s / ε)

lemma scaledMollifier_def (ε s : ℝ) : scaledMollifier ε s = ε⁻¹ * stdMollifier (s / ε) := rfl

@[simp, grind =]
lemma scaledMollifier_apply (ε s : ℝ) : scaledMollifier ε s = ε⁻¹ * stdMollifier (s / ε) := rfl

/-- Smooth step function $H_\varepsilon(s) = \int_{-1}^{s/\varepsilon} \rho(\sigma)\,d\sigma$
interpolating monotonically from $0$ on $(-\infty, -\varepsilon]$ to $1$ on
$[\varepsilon, \infty)$ for $\varepsilon > 0$. -/
def smoothStep (ε s : ℝ) : ℝ :=
  ∫ σ in (-1 : ℝ)..(s / ε), stdMollifier σ

lemma smoothStep_def (ε s : ℝ) : smoothStep ε s = ∫ σ in (-1 : ℝ)..(s / ε), stdMollifier σ := rfl

@[simp, grind =]
lemma smoothStep_apply (ε s : ℝ) :
    smoothStep ε s = ∫ σ in (-1 : ℝ)..(s / ε), stdMollifier σ := rfl

/-- Smooth convex positive-part approximation
$\Phi_{a,\varepsilon}(s) = \int_0^s H_\varepsilon(\sigma - a)\,d\sigma$ at threshold $a \in
\mathbb{R}$ and smoothing scale $\varepsilon > 0$. -/
def smoothPosPart (a ε s : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..s, smoothStep ε (σ - a)

lemma smoothPosPart_def (a ε s : ℝ) :
    smoothPosPart a ε s = ∫ σ in (0 : ℝ)..s, smoothStep ε (σ - a) := rfl

@[simp, grind =]
lemma smoothPosPart_apply (a ε s : ℝ) :
    smoothPosPart a ε s = ∫ σ in (0 : ℝ)..s, smoothStep ε (σ - a) := rfl

private lemma contDiff_stdMollifier : ContDiff ℝ ∞ stdMollifier := by
  rw [stdMollifier_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).contDiff_normed

private lemma stdMollifier_nonneg (s : ℝ) : 0 ≤ stdMollifier s := by
  rw [stdMollifier_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).nonneg_normed s

private lemma stdMollifier_neg (s : ℝ) : stdMollifier (-s) = stdMollifier s := by
  rw [stdMollifier_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).normed_neg s

private lemma integrable_stdMollifier : Integrable stdMollifier volume := by
  rw [stdMollifier_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).integrable_normed

private lemma stdMollifier_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : stdMollifier s = 0 := by
  by_contra hne
  have hmem : s ∈ Function.support stdMollifier := hne
  rw [stdMollifier_def, (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).support_normed_eq,
    ContDiffBump.rOut_shrinking] at hmem
  simp only [Nat.cast_zero, zero_add, div_one, mem_ball, Real.dist_eq, sub_zero] at hmem
  linarith

private lemma integral_stdMollifier_Icc : ∫ σ in (-1 : ℝ)..(1 : ℝ), stdMollifier σ = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have heq : ∫ σ in Ioc (-1 : ℝ) 1, stdMollifier σ = ∫ σ, stdMollifier σ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun σ hσ ↦ ?_
    apply stdMollifier_eq_zero_of_one_le_abs
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hσ
    rcases hσ with hle | hlt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hlt.le
  rw [heq, stdMollifier_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0).integral_normed

/-- Nonnegativity of $\rho_\varepsilon(s)$ for $\varepsilon \ge 0$. -/
theorem scaledMollifier_nonneg {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    0 ≤ scaledMollifier ε s :=
  mul_nonneg (inv_nonneg.mpr hε) (stdMollifier_nonneg _)

/-- Evenness $\rho_\varepsilon(-s) = \rho_\varepsilon(s)$ of the rescaled mollifier. -/
theorem scaledMollifier_neg (ε s : ℝ) :
    scaledMollifier ε (-s) = scaledMollifier ε s := by
  rw [scaledMollifier_def, scaledMollifier_def, neg_div, stdMollifier_neg]

/-- Smoothness of the rescaled mollifier $\rho_\varepsilon$. -/
theorem contDiff_scaledMollifier (ε : ℝ) : ContDiff ℝ ∞ (scaledMollifier ε) :=
  contDiff_const.mul (contDiff_stdMollifier.comp (contDiff_id.div_const ε))

/-- Support bound $\rho_\varepsilon(s) = 0$ whenever $|s| \ge \varepsilon > 0$. -/
theorem scaledMollifier_eq_zero_of_le {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ |s|) :
    scaledMollifier ε s = 0 := by
  rw [scaledMollifier_def, stdMollifier_eq_zero_of_one_le_abs, mul_zero]
  rw [abs_div, abs_of_pos hε, one_le_div hε]
  exact hs

private lemma hasDerivAt_smoothStep (ε s : ℝ) :
    HasDerivAt (smoothStep ε) (scaledMollifier ε s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ∫ σ in (-1 : ℝ)..u, stdMollifier σ)
      (stdMollifier (s / ε)) (s / ε) :=
    intervalIntegral.integral_hasDerivAt_right
      (contDiff_stdMollifier.continuous.intervalIntegrable _ _)
      (contDiff_stdMollifier.continuous.stronglyMeasurableAtFilter _ _)
      contDiff_stdMollifier.continuous.continuousAt
  have h2 : HasDerivAt (fun u : ℝ ↦ u / ε) ε⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const ε⁻¹
  have hc := h1.comp s h2
  rw [scaledMollifier_def, mul_comm]
  exact hc

private lemma deriv_smoothStep (ε : ℝ) :
    deriv (smoothStep ε) = scaledMollifier ε :=
  funext fun s ↦ (hasDerivAt_smoothStep ε s).deriv

/-- Smoothness of the step function $H_\varepsilon$. -/
theorem contDiff_smoothStep (ε : ℝ) : ContDiff ℝ ∞ (smoothStep ε) :=
  contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_smoothStep ε s).differentiableAt,
    by rw [deriv_smoothStep ε]; exact contDiff_scaledMollifier ε⟩

/-- Vanishing $H_\varepsilon(s) = 0$ on $(-\infty, -\varepsilon]$ for $\varepsilon > 0$. -/
theorem smoothStep_eq_zero_of_le {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ -ε) :
    smoothStep ε s = 0 := by
  have hdiv : s / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
  rw [smoothStep_def, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hdiv]
  have hzero : ∀ σ ∈ Ioc (s / ε) (-1), stdMollifier σ = 0 := fun σ hσ ↦
    stdMollifier_eq_zero_of_one_le_abs (by rw [abs_of_neg (by linarith [hσ.2])]; linarith [hσ.2])
  rw [(setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ stdMollifier_nonneg _)
    integrable_stdMollifier.integrableOn).mpr
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hzero)), neg_zero]

/-- Saturation $H_\varepsilon(s) = 1$ on $[\varepsilon, \infty)$ for $\varepsilon > 0$. -/
theorem smoothStep_eq_one_of_le {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ s) :
    smoothStep ε s = 1 := by
  have hdiv : 1 ≤ s / ε := (one_le_div hε).mpr hs
  rw [smoothStep_def, ← intervalIntegral.integral_add_adjacent_intervals
    (b := (1 : ℝ)) (contDiff_stdMollifier.continuous.intervalIntegrable _ _)
    (contDiff_stdMollifier.continuous.intervalIntegrable _ _), integral_stdMollifier_Icc]
  have htail : ∫ σ in (1 : ℝ)..(s / ε), stdMollifier σ = 0 := by
    rw [intervalIntegral.integral_of_le hdiv]
    refine (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ stdMollifier_nonneg _)
      integrable_stdMollifier.integrableOn).mpr ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun σ hσ ↦
      stdMollifier_eq_zero_of_one_le_abs (by rw [abs_of_pos (by linarith [hσ.1])]; linarith [hσ.1]))
  rw [htail, add_zero]

/-- Range enclosure $0 \le H_\varepsilon(s) \le 1$ for $\varepsilon > 0$. -/
theorem smoothStep_mem_Icc {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    smoothStep ε s ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt s (-ε) with hs | hs
  · rw [smoothStep_eq_zero_of_le hε hs]; exact ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt ε s with hs' | hs'
  · rw [smoothStep_eq_one_of_le hε hs']; exact ⟨zero_le_one, le_rfl⟩
  have hlo : -1 ≤ s / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hhi : s / ε ≤ 1 := (div_le_one hε).mpr hs'.le
  refine ⟨?_, ?_⟩
  · rw [smoothStep_def]
    exact intervalIntegral.integral_nonneg hlo fun σ _ ↦ stdMollifier_nonneg σ
  · rw [smoothStep_def]
    exact (intervalIntegral.integral_mono_interval le_rfl hlo hhi
      (Eventually.of_forall fun σ ↦ stdMollifier_nonneg σ)
      (contDiff_stdMollifier.continuous.intervalIntegrable _ _)).trans_eq integral_stdMollifier_Icc

private lemma hasDerivAt_smoothPosPart (a ε s : ℝ) :
    HasDerivAt (smoothPosPart a ε) (smoothStep ε (s - a)) s := by
  have hc : Continuous (fun σ : ℝ ↦ smoothStep ε (σ - a)) :=
    (contDiff_smoothStep ε).continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma deriv_smoothPosPart (a ε : ℝ) :
    deriv (smoothPosPart a ε) = fun s ↦ smoothStep ε (s - a) :=
  funext fun s ↦ (hasDerivAt_smoothPosPart a ε s).deriv

private lemma deriv2_smoothPosPart (a ε s : ℝ) :
    deriv (deriv (smoothPosPart a ε)) s = scaledMollifier ε (s - a) := by
  rw [deriv_smoothPosPart]
  exact (((hasDerivAt_smoothStep ε (s - a)).comp s
    ((hasDerivAt_id s).sub_const a)).congr_deriv (mul_one _)).deriv

private lemma contDiff_smoothPosPart (a ε : ℝ) :
    ContDiff ℝ ∞ (smoothPosPart a ε) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_smoothPosPart a ε s).differentiableAt,
    ?_⟩
  rw [deriv_smoothPosPart]
  exact (contDiff_smoothStep ε).comp (contDiff_id.sub contDiff_const)

/-- Vanishing $\Phi_{a,\varepsilon}(s) = 0$ on $(-\infty, a / 2]$ whenever
$0 < \varepsilon < a / 2$. -/
theorem smoothPosPart_eq_zero_of_le {a ε s : ℝ} (hε : 0 < ε)
    (hεa : ε < a / 2) (hs : s ≤ a / 2) :
    smoothPosPart a ε s = 0 := by
  rw [smoothPosPart_def]
  have hcongr : ∫ σ in (0 : ℝ)..s, smoothStep ε (σ - a) = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ_le : σ ≤ a / 2 := (mem_uIcc.mp hσ).elim (fun h ↦ h.2.trans hs) (fun h ↦ by linarith)
    exact smoothStep_eq_zero_of_le hε (by linarith)
  rw [hcongr, intervalIntegral.integral_zero]

/-- Nonnegativity $\Phi_{a,\varepsilon}(s) \ge 0$ for $s \ge 0$ and $\varepsilon > 0$. -/
theorem smoothPosPart_nonneg_of_nonneg {a ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    0 ≤ smoothPosPart a ε s := by
  rw [smoothPosPart_def]
  exact intervalIntegral.integral_nonneg hs fun σ _ ↦ (smoothStep_mem_Icc hε (σ - a)).1

/-- Uniform domination $\Phi_{a,\varepsilon}(s) \le (s - a / 2)_+$ whenever
$0 < \varepsilon < a / 2$. -/
theorem smoothPosPart_le_posPart {a ε s : ℝ} (hε : 0 < ε) (hεa : ε < a / 2) :
    smoothPosPart a ε s ≤ posPart (s - a / 2) := by
  rcases le_or_gt s (a / 2) with hsa | hsa
  · rw [smoothPosPart_eq_zero_of_le hε hεa hsa]
    exact posPart_nonneg _
  · have hc : Continuous (fun σ : ℝ ↦ smoothStep ε (σ - a)) :=
      (contDiff_smoothStep ε).continuous.comp (continuous_id.sub continuous_const)
    rw [smoothPosPart_def, ← intervalIntegral.integral_add_adjacent_intervals (b := a / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ σ in (0 : ℝ)..(a / 2), smoothStep ε (σ - a) = 0 :=
      smoothPosPart_eq_zero_of_le hε hεa le_rfl
    rw [h1, zero_add, posPart_of_nonneg (by linarith : 0 ≤ s - a / 2)]
    calc
      ∫ σ in (a / 2)..s, smoothStep ε (σ - a) ≤ ∫ _ in (a / 2)..s, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hsa.le (hc.intervalIntegrable _ _)
          intervalIntegrable_const fun σ _ ↦ (smoothStep_mem_Icc hε (σ - a)).2
      _ = s - a / 2 := by simp

/-- Uniform error bound $|\Phi_{a,\varepsilon}(s) - (s - a)_+| \le 2\varepsilon$ for $s \ge 0$
and $0 < \varepsilon < a / 2$. -/
theorem abs_smoothPosPart_sub_posPart_le {a ε s : ℝ} (hε : 0 < ε)
    (hεa : ε < a / 2) (hs : 0 ≤ s) :
    |smoothPosPart a ε s - posPart (s - a)| ≤ 2 * ε := by
  have hc : Continuous (fun σ : ℝ ↦ smoothStep ε (σ - a)) :=
    (contDiff_smoothStep ε).continuous.comp (continuous_id.sub continuous_const)
  have hpp : posPart (s - a) = ∫ σ in Ioc (0 : ℝ) s, (Ioi a).indicator (1 : ℝ → ℝ) σ := by
    rw [integral_indicator measurableSet_Ioi]
    simp only [Pi.one_apply, Measure.restrict_restrict measurableSet_Ioi, setIntegral_const,
      smul_eq_mul, mul_one]
    have hinter : Ioi a ∩ Ioc 0 s = Ioc a s := by
      ext σ; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
    rw [hinter]
    by_cases hle : a ≤ s
    · rw [Real.volume_real_Ioc_of_le hle, posPart_of_nonneg (by linarith)]
    · rw [Ioc_eq_empty (fun hlt ↦ hle hlt.le), measureReal_empty, posPart_of_nonpos (by linarith)]
  have hsp : smoothPosPart a ε s = ∫ σ in Ioc (0 : ℝ) s, smoothStep ε (σ - a) := by
    rw [smoothPosPart_def, intervalIntegral.integral_of_le hs]
  have hind_int : IntegrableOn ((Ioi a).indicator (1 : ℝ → ℝ)) (Ioc (0 : ℝ) s) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioi
  have hstep_int : IntegrableOn (fun σ ↦ smoothStep ε (σ - a)) (Ioc (0 : ℝ) s) volume :=
    (hc.intervalIntegrable 0 s).1
  rw [hsp, hpp, ← integral_sub hstep_int hind_int]
  have hpt : ∀ σ : ℝ, |smoothStep ε (σ - a) - (Ioi a).indicator (1 : ℝ → ℝ) σ| ≤
      (Ioo (a - ε) (a + ε)).indicator (1 : ℝ → ℝ) σ := fun σ ↦ by
    rcases le_or_gt σ (a - ε) with hlo | hlo
    · rw [smoothStep_eq_zero_of_le hε (by linarith),
        indicator_of_notMem (fun h : σ ∈ Ioi a ↦ by simp only [mem_Ioi] at h; linarith),
        indicator_of_notMem (fun h : σ ∈ Ioo (a - ε) (a + ε) ↦ h.1.not_ge hlo),
        sub_zero, abs_zero]
    rcases le_or_gt (a + ε) σ with hhi | hhi
    · rw [smoothStep_eq_one_of_le hε (by linarith),
        indicator_of_mem (show σ ∈ Ioi a by simp only [mem_Ioi]; linarith),
        indicator_of_notMem (fun h : σ ∈ Ioo (a - ε) (a + ε) ↦ h.2.not_ge hhi),
        Pi.one_apply, sub_self, abs_zero]
    · rw [indicator_of_mem (show σ ∈ Ioo (a - ε) (a + ε) from ⟨hlo, hhi⟩), Pi.one_apply]
      have hm := smoothStep_mem_Icc hε (σ - a)
      by_cases hσa : a < σ
      · rw [indicator_of_mem hσa, Pi.one_apply, abs_of_nonpos (by linarith [hm.2])]
        linarith [hm.1]
      · rw [indicator_of_notMem hσa, sub_zero, abs_of_nonneg hm.1]
        exact hm.2
  have hwin : Integrable ((Ioo (a - ε) (a + ε)).indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  calc
    |∫ σ in Ioc (0 : ℝ) s, (smoothStep ε (σ - a) - (Ioi a).indicator (1 : ℝ → ℝ) σ)|
      ≤ ∫ σ in Ioc (0 : ℝ) s, |smoothStep ε (σ - a) - (Ioi a).indicator (1 : ℝ → ℝ) σ| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (Ioc (0 : ℝ) s))
          (fun σ ↦ smoothStep ε (σ - a) - (Ioi a).indicator (1 : ℝ → ℝ) σ)
    _ ≤ ∫ σ in Ioc (0 : ℝ) s, (Ioo (a - ε) (a + ε)).indicator (1 : ℝ → ℝ) σ :=
        setIntegral_mono (hstep_int.sub hind_int).abs hwin.integrableOn hpt
    _ ≤ ∫ σ, (Ioo (a - ε) (a + ε)).indicator (1 : ℝ → ℝ) σ :=
        setIntegral_le_integral hwin (Eventually.of_forall fun σ ↦ indicator_nonneg
          (fun _ _ ↦ zero_le_one) σ)
    _ = 2 * ε := by
        rw [integral_indicator measurableSet_Ioo]
        simp [Real.volume_real_Ioo_of_le (by linarith : a - ε ≤ a + ε)]
        ring

/-- Identification of $\rho_{(n+1)^{-1}}$ with the normalized shrinking bump kernel
`ContDiffBump.shrinking` at scale $(n + 1)^{-1}$. -/
theorem scaledMollifier_inv_nat_eq_shrinking (n : ℕ) (s : ℝ) :
    scaledMollifier (((n : ℝ) + 1)⁻¹) s =
      (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n).normed volume s := by
  let b0 := ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one 0
  set S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by positivity
  have hI : ∫ t, (ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one n) t =
      S⁻¹ * ∫ t, b0 t := by
    simp_rw [ContDiffBump.shrinking_apply_eq zero_lt_one n]
    simpa [b0, S, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ) b0 S (hR := hS.le)
  have hI0 : ∫ t, b0 t ≠ 0 := b0.integral_pos.ne'
  rw [scaledMollifier_def, stdMollifier_def, ContDiffBump.normed_def,
    ContDiffBump.normed_def, hI, ContDiffBump.shrinking_apply_eq zero_lt_one n]
  change S⁻¹⁻¹ * (b0 (s / S⁻¹) / ∫ t, b0 t) = b0 (S * s) / (S⁻¹ * ∫ t, b0 t)
  have harg : s / S⁻¹ = S * s := by field_simp [hS.ne']
  rw [harg]
  field_simp [hS.ne', hI0]

/-! ### 3. Smooth-truncation evolution identity and spatial/temporal integration by parts -/

/-- Space-time smoothness of the vorticity field $\omega = \nabla \times u$ of a smooth velocity
field $u$. -/
theorem contDiff_vorticity_of_smooth {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (vorticity u) := by
  have heq : vorticity u = fun w : Spacetime3 ↦
      WithLp.toLp 2 fun m ↦
        fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
          fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1) :=
    funext fun w ↦ by rw [vorticity_def, vecCurl_def]
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3),
      fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
        fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by simp) w).hasFDerivAt).comp w.1 hc).fderiv
  simp_rw [hsf]
  exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const))

/-- Space-time continuity of the vorticity magnitude $f = \|\omega\|$ for smooth $u$. -/
theorem continuous_vorticityMag {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) :
    Continuous (vorticityMag u) := by
  have heq : vorticityMag u = fun z ↦ ‖vorticity u z‖ := funext (vorticityMag_def u)
  rw [heq]
  exact (contDiff_vorticity_of_smooth hu).continuous.norm

/-- Local space-time smoothness of $f = \|\omega\|$ wherever $f(z) > 0$. -/
theorem contDiffAt_vorticityMag_of_pos {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {z : Spacetime3} (hpos : 0 < vorticityMag u z) :
    ContDiffAt ℝ ∞ (vorticityMag u) z := by
  have hnez : vorticity u z ≠ 0 := by
    rw [vorticityMag_def] at hpos; exact norm_pos_iff.mp hpos
  have heq : vorticityMag u = fun w ↦ ‖vorticity u w‖ := funext (vorticityMag_def u)
  rw [heq]
  exact (contDiffAt_norm ℝ hnez).comp z (contDiff_vorticity_of_smooth hu).contDiffAt

/-- Global space-time smoothness of $\Phi_{a,\varepsilon}(f(z))$ for $0 < \varepsilon < a / 2$
and smooth velocity $u$. -/
theorem contDiff_smoothPosPart_vorticityMag {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {a ε : ℝ} (hε : 0 < ε) (hεa : ε < a / 2) :
    ContDiff ℝ ∞ (fun z ↦ smoothPosPart a ε (vorticityMag u z)) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  rcases lt_or_ge (vorticityMag u z) (a / 2) with hlt | hge
  · have hev : (fun w ↦ smoothPosPart a ε (vorticityMag u w)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt (continuous_vorticityMag hu) continuous_const).mem_nhds hlt]
        with w hw
      exact smoothPosPart_eq_zero_of_le hε hεa hw.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < vorticityMag u z := by linarith
    exact (contDiff_smoothPosPart a ε).contDiffAt.comp z
      (contDiffAt_vorticityMag_of_pos hu hpos)

/-- Vanishing of the spatial gradient of a scalar field locally equal to a constant. -/
theorem gradient_eq_zero_of_eventuallyEq_const {g : Vec3 → ℝ} {x : Vec3} {c : ℝ}
    (hev : g =ᶠ[𝓝 x] fun _ ↦ c) : ∇ g x = 0 := by
  rw [gradient, hev.fderiv_eq, (hasFDerivAt_const c x).fderiv, map_zero]

/-- Vanishing of the spatial Laplacian of a scalar field locally equal to a constant. -/
theorem laplacian_eq_zero_of_eventuallyEq_const {g : Vec3 → ℝ} {x : Vec3} {c : ℝ}
    (hev : g =ᶠ[𝓝 x] fun _ ↦ c) : Δ g x = 0 := by
  rw [(laplacian_congr_nhds hev).eq_of_nhds]
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply]

/-- Pointwise advection-diffusion equation for the smooth convex truncation
$\Phi_{a,\varepsilon}(f(z))$ across $\mathbb{R}^3 \times [t_0, t_1]$ when
$0 < \varepsilon < a / 2$. -/
theorem smoothPosPart_vorticityMag_evolution_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {p : Spacetime3 → ℝ} {z : Spacetime3} {a ε : ℝ} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p)
    (hz : z.2 ∈ Icc t₀ t₁) (hε : 0 < ε) (hεa : ε < a / 2) :
    deriv (fun s ↦ smoothPosPart a ε (vorticityMag u (z.1, s))) z.2 +
        ⟪u z, ∇ (fun y ↦ smoothPosPart a ε (vorticityMag u (y, z.2))) z.1⟫ -
        ν * Δ (fun y ↦ smoothPosPart a ε (vorticityMag u (y, z.2))) z.1 =
      smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z -
        ν * smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
          velGradNormSq (spatialVelGrad (vorticityDir u) z) -
        ν * scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  rcases lt_or_ge (vorticityMag u z) (a / 2) with hlt | hge
  · have hopen : IsOpen {w : Spacetime3 | vorticityMag u w < a / 2} :=
      isOpen_lt (continuous_vorticityMag hu) continuous_const
    have hev_t : (fun s : ℝ ↦ smoothPosPart a ε (vorticityMag u (z.1, s))) =ᶠ[𝓝 z.2]
        fun _ ↦ (0 : ℝ) := by
      have ht_open : IsOpen {s : ℝ | vorticityMag u (z.1, s) < a / 2} :=
        hopen.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [ht_open.mem_nhds hlt] with s hs
      exact smoothPosPart_eq_zero_of_le hε hεa hs.le
    have hev_x : (fun y : Vec3 ↦ smoothPosPart a ε (vorticityMag u (y, z.2))) =ᶠ[𝓝 z.1]
        fun _ ↦ (0 : ℝ) := by
      have hx_open : IsOpen {y : Vec3 | vorticityMag u (y, z.2) < a / 2} :=
        hopen.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hx_open.mem_nhds hlt] with y hy
      exact smoothPosPart_eq_zero_of_le hε hεa hy.le
    have hd_t : deriv (fun s ↦ smoothPosPart a ε (vorticityMag u (z.1, s))) z.2 = 0 := by
      rw [hev_t.deriv_eq, deriv_const]
    have hg_x := gradient_eq_zero_of_eventuallyEq_const hev_x
    have hl_x := laplacian_eq_zero_of_eventuallyEq_const hev_x
    have hstep0 : smoothStep ε (vorticityMag u z - a) = 0 :=
      smoothStep_eq_zero_of_le hε (by linarith)
    have hmoll0 : scaledMollifier ε (vorticityMag u z - a) = 0 :=
      scaledMollifier_eq_zero_of_le hε (by rw [abs_of_neg (by linarith)]; linarith)
    rw [hd_t, hg_x, hl_x, hstep0, hmoll0]
    simp
  · have hpos : 0 < vorticityMag u z := by linarith
    have hmag_cd' : ContDiffAt ℝ ∞ (vorticityMag u) (z.1, z.2) :=
      contDiffAt_vorticityMag_of_pos hu hpos
    have hqt_cd : ContDiffAt ℝ ∞ (fun s : ℝ ↦ vorticityMag u (z.1, s)) z.2 := by
      change ContDiffAt ℝ ∞ (vorticityMag u ∘ fun s : ℝ ↦ (z.1, s)) z.2
      exact hmag_cd'.comp z.2
        ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ z.1).prodMk contDiff_id).contDiffAt
    have hqx_cd : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ vorticityMag u (y, z.2)) z.1 := by
      change ContDiffAt ℝ ∞ (vorticityMag u ∘ fun y : Vec3 ↦ (y, z.2)) z.1
      exact hmag_cd'.comp z.1
        (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ z.2)).contDiffAt
    have hd_t : deriv (fun s ↦ smoothPosPart a ε (vorticityMag u (z.1, s))) z.2 =
        smoothStep ε (vorticityMag u z - a) * deriv (fun s ↦ vorticityMag u (z.1, s)) z.2 := by
      have hc := (hasDerivAt_smoothPosPart a ε (vorticityMag u (z.1, z.2))).comp z.2
        (hqt_cd.differentiableAt (by simp)).hasDerivAt
      rw [Prod.mk.eta] at hc
      exact hc.deriv
    have hconv_x : ⟪u z, ∇ (fun y ↦ smoothPosPart a ε (vorticityMag u (y, z.2))) z.1⟫ =
        smoothStep ε (vorticityMag u z - a) *
          ⟪u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ := by
      have hc := (hasDerivAt_smoothPosPart a ε (vorticityMag u (z.1, z.2))).comp_hasFDerivAt z.1
        (hqx_cd.differentiableAt (by simp)).hasFDerivAt
      change ⟪u z, ∇ (smoothPosPart a ε ∘ fun y ↦ vorticityMag u (y, z.2)) z.1⟫ = _
      rw [real_inner_comm, inner_gradient_left, hc.fderiv, smul_apply, smul_eq_mul,
        ← inner_gradient_left, real_inner_comm]
    have hlap_x : Δ (fun y ↦ smoothPosPart a ε (vorticityMag u (y, z.2))) z.1 =
        scaledMollifier ε (vorticityMag u z - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
          smoothStep ε (vorticityMag u z - a) *
            Δ (fun y ↦ vorticityMag u (y, z.2)) z.1 := by
      have hc := ((contDiff_smoothPosPart a ε).of_le (by simp)).contDiffAt.laplacian_comp
        (hqx_cd.of_le (by simp))
      change Δ (fun y ↦ smoothPosPart a ε (vorticityMag u (y, z.2))) z.1 = _ at hc
      rw [Prod.mk.eta, deriv2_smoothPosPart, deriv_smoothPosPart] at hc
      exact hc
    have hev := vorticityMag_evolution_eq hns hz hpos
    rw [hd_t, hconv_x, hlap_x]
    linear_combination smoothStep ε (vorticityMag u z - a) * hev

/-- Joint space-time continuity of the smooth-step stretching, bulk directional dissipation, and
mollified magnitude-gradient densities for $0 < \varepsilon < a / 2$. -/
theorem continuous_smoothStep_stretching {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    {a ε : ℝ} (hε : 0 < ε) (hεa : ε < a / 2) :
    Continuous (fun z : Spacetime3 ↦
      smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z) ∧
    Continuous (fun z : Spacetime3 ↦
      smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
        velGradNormSq (spatialVelGrad (vorticityDir u) z)) ∧
    Continuous (fun z : Spacetime3 ↦
      scaledMollifier ε (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
  have hlow_open : IsOpen {z : Spacetime3 | vorticityMag u z < a / 2} :=
    isOpen_lt (continuous_vorticityMag hu) continuous_const
  have hdir_cd_at : ∀ z : Spacetime3, 0 < vorticityMag u z →
      ContDiffAt ℝ ∞ (vorticityDir u) z := fun z hz ↦ by
    have heq : vorticityDir u = fun w ↦ (vorticityMag u w)⁻¹ • vorticity u w :=
      funext (vorticityDir_def u)
    rw [heq]
    exact ((contDiffAt_vorticityMag_of_pos hu hz).inv hz.ne').smul
      (contDiff_vorticity_of_smooth hu).contDiffAt
  refine ⟨continuous_iff_continuousAt.mpr fun z ↦ ?_,
    continuous_iff_continuousAt.mpr fun z ↦ ?_,
    continuous_iff_continuousAt.mpr fun z ↦ ?_⟩
  · rcases lt_or_ge (vorticityMag u z) (a / 2) with hlow | hge
    · have hev : (fun w ↦ smoothStep ε (vorticityMag u w - a) * stretchingRate u w *
          vorticityMag u w) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hlow_open.mem_nhds hlow] with w hw
        have h0 : smoothStep ε (vorticityMag u w - a) = 0 :=
          smoothStep_eq_zero_of_le hε (by change vorticityMag u w < a / 2 at hw; linarith)
        change smoothStep ε (vorticityMag u w - a) * stretchingRate u w * vorticityMag u w = 0
        rw [h0, zero_mul, zero_mul]
      exact continuousAt_const.congr hev.symm
    · have hpos : 0 < vorticityMag u z := by linarith
      have hsr : ContinuousAt (stretchingRate u) z := by
        have heq : stretchingRate u = fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            vorticityDir u w i * ((1 / 2 : ℝ) *
              (fderiv ℝ (fun q ↦ u q i) w (single j 1, 0) +
                fderiv ℝ (fun q ↦ u q j) w (single i 1, 0))) * vorticityDir u w j := by
          ext w
          rw [stretchingRate_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hsvg : ∀ k b : Fin 3, spatialVelGrad u w k b =
              fderiv ℝ (fun q ↦ u q k) w (single b 1, 0) := fun k b ↦ by
            rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
            have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2))
                (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
              (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
            exact congr_arg (· (single b 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp
              hu).differentiable (by simp) w).hasFDerivAt).comp w.1 hc).fderiv
          rw [strainTensor_apply, hsvg i j, hsvg j i]
        rw [heq]
        simp_rw [Fin.sum_univ_three]
        have hdi : ∀ i : Fin 3, ContinuousAt (fun w ↦ vorticityDir u w i) z := fun i ↦
          (proj i : Vec3 →L[ℝ] ℝ).continuous.continuousAt.comp (hdir_cd_at z hpos).continuousAt
        have hvg : ∀ i j : Fin 3, ContinuousAt
            (fun w : Spacetime3 ↦ fderiv ℝ (fun q ↦ u q i) w (single j 1, 0)) z := fun i j ↦
          ((((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := ∞)
            (by simp)).clm_apply contDiff_const).continuous.continuousAt
        have hterm : ∀ i j : Fin 3, ContinuousAt (fun w ↦
            vorticityDir u w i * ((1 / 2 : ℝ) *
              (fderiv ℝ (fun q ↦ u q i) w (single j 1, 0) +
                fderiv ℝ (fun q ↦ u q j) w (single i 1, 0))) * vorticityDir u w j) z :=
          fun i j ↦ ((hdi i).mul (continuousAt_const.mul
            ((hvg i j).fun_add (hvg j i)))).mul (hdi j)
        exact ((((hterm 0 0).fun_add (hterm 0 1)).fun_add (hterm 0 2)).fun_add
          (((hterm 1 0).fun_add (hterm 1 1)).fun_add (hterm 1 2))).fun_add
          (((hterm 2 0).fun_add (hterm 2 1)).fun_add (hterm 2 2))
      exact ((((contDiff_smoothStep ε).continuous.comp
        ((continuous_vorticityMag hu).sub continuous_const)).continuousAt.mul hsr).mul
        (continuous_vorticityMag hu).continuousAt)
  · rcases lt_or_ge (vorticityMag u z) (a / 2) with hlow | hge
    · have hev : (fun w ↦ smoothStep ε (vorticityMag u w - a) * vorticityMag u w *
          velGradNormSq (spatialVelGrad (vorticityDir u) w)) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hlow_open.mem_nhds hlow] with w hw
        have h0 : smoothStep ε (vorticityMag u w - a) = 0 :=
          smoothStep_eq_zero_of_le hε (by change vorticityMag u w < a / 2 at hw; linarith)
        change smoothStep ε (vorticityMag u w - a) * vorticityMag u w *
          velGradNormSq (spatialVelGrad (vorticityDir u) w) = 0
        rw [h0, zero_mul, zero_mul]
      exact continuousAt_const.congr hev.symm
    · have hpos : 0 < vorticityMag u z := by linarith
      have hvgn : ContinuousAt (fun w ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) z := by
        have hdir_cd2 : ContDiffAt ℝ 2 (vorticityDir u) z :=
          (hdir_cd_at z hpos).of_le (by simp)
        have heq : (fun w ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) =ᶠ[𝓝 z]
            fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3,
              (fderiv ℝ (fun q ↦ vorticityDir u q i) w (single j 1, 0)) ^ 2 := by
          filter_upwards [hdir_cd2.eventually (by simp)] with w hw
          rw [velGradNormSq_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2))
              (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
            (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
          have h1 : fderiv ℝ (fun x ↦ vorticityDir u (x, w.2) i) w.1 (single j 1) =
              fderiv ℝ (fun q ↦ vorticityDir u q i) w (single j 1, 0) :=
            congr_arg (· (single j 1))
              ((((((proj i : Vec3 →L[ℝ] ℝ).contDiff.of_le le_rfl).contDiffAt.comp w
                hw).differentiableAt (by norm_num)).hasFDerivAt).comp w.1 hc).fderiv
          rw [h1]
        refine ContinuousAt.congr ?_ heq.symm
        simp_rw [Fin.sum_univ_three]
        have hterm : ∀ i j : Fin 3, ContinuousAt
            (fun w ↦ (fderiv ℝ (fun q ↦ vorticityDir u q i) w (single j 1, 0)) ^ 2) z :=
          fun i j ↦ by
            have hcd_i : ContDiffAt ℝ ∞ (fun q ↦ vorticityDir u q i) z :=
              (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z (hdir_cd_at z hpos)
            exact (((hcd_i.fderiv_right (m := 1) (by simp)).clm_apply
              contDiffAt_const).continuousAt).pow 2
        exact ((((hterm 0 0).fun_add (hterm 0 1)).fun_add (hterm 0 2)).fun_add
          (((hterm 1 0).fun_add (hterm 1 1)).fun_add (hterm 1 2))).fun_add
          (((hterm 2 0).fun_add (hterm 2 1)).fun_add (hterm 2 2))
      exact ((((contDiff_smoothStep ε).continuous.comp
        ((continuous_vorticityMag hu).sub continuous_const)).continuousAt.mul
        (continuous_vorticityMag hu).continuousAt).mul hvgn)
  · rcases lt_or_ge (vorticityMag u z) (a / 2) with hlow | hge
    · have hev : (fun w : Spacetime3 ↦ scaledMollifier ε (vorticityMag u w - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hlow_open.mem_nhds hlow] with w hw
        have h0 : scaledMollifier ε (vorticityMag u w - a) = 0 :=
          scaledMollifier_eq_zero_of_le hε (by
            change vorticityMag u w < a / 2 at hw
            rw [abs_of_neg (by linarith)]; linarith)
        change scaledMollifier ε (vorticityMag u w - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2 = 0
        rw [h0, zero_mul]
      exact continuousAt_const.congr hev.symm
    · have hpos : 0 < vorticityMag u z := by linarith
      have hmag_z := contDiffAt_vorticityMag_of_pos hu hpos
      have hmag_z2 : ContDiffAt ℝ 2 (vorticityMag u) z := hmag_z.of_le (by simp)
      have hgn : ContinuousAt (fun w : Spacetime3 ↦
          ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2) z := by
        have hev : (fun w : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2) =ᶠ[𝓝 z]
            fun w ↦ ∑ j : Fin 3, (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2 := by
          filter_upwards [hmag_z2.eventually (by simp)] with w hw
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2))
              (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
            (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
          have h1 : fderiv ℝ (fun y ↦ vorticityMag u (y, w.2)) w.1 (single j 1) =
              fderiv ℝ (vorticityMag u) w (single j 1, 0) :=
            congr_arg (· (single j 1))
              (((hw.differentiableAt (by norm_num)).hasFDerivAt).comp w.1 hc).fderiv
          rw [h1]
        refine ContinuousAt.congr ?_ hev.symm
        simp_rw [Fin.sum_univ_three]
        have hterm : ∀ j : Fin 3, ContinuousAt
            (fun w ↦ (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2) z := fun j ↦
          (((hmag_z.fderiv_right (m := 1) (by simp)).clm_apply
            contDiffAt_const).continuousAt).pow 2
        exact ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)
      exact (((contDiff_scaledMollifier ε).continuous.comp
        ((continuous_vorticityMag hu).sub continuous_const)).continuousAt.mul hgn)

/-- Joint space-time continuity of $\partial_t g$, $\nabla_x g$, and $\Delta_x g$ for any
$g \in C^\infty(\mathbb{R}^3 \times \mathbb{R})$. -/
theorem continuous_spacetime_partials {g : Spacetime3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (fun z : Spacetime3 ↦ deriv (fun s ↦ g (z.1, s)) z.2) ∧
      Continuous (fun z : Spacetime3 ↦ ∇ (fun y ↦ g (y, z.2)) z.1) ∧
      Continuous (fun z : Spacetime3 ↦ Δ (fun y ↦ g (y, z.2)) z.1) := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun z : Spacetime3 ↦ deriv (fun s ↦ g (z.1, s)) z.2) =
        fun z ↦ fderiv ℝ g z (0, 1) := funext fun z ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, 1) z.2 := by
        simpa using ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).hasDerivAt
      exact (((hg.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.2 hc).deriv
    rw [heq]
    exact ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  · have heq : (fun z : Spacetime3 ↦ ∇ (fun y ↦ g (y, z.2)) z.1) =
        fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦ fderiv ℝ g z (single j 1, 0) := funext fun z ↦ by
      ext j
      rw [gradient_apply_eq_fderiv]
      have hc : HasFDerivAt (fun y : Vec3 ↦ (y, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      exact congr_arg (· (single j 1))
        ((((hg.differentiable (by simp) z).hasFDerivAt).comp z.1 hc).fderiv)
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
      (continuous_pi fun j ↦
        ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
  · let b := basisFun (Fin 3) ℝ
    have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
    have heq : (fun z : Spacetime3 ↦ Δ (fun y ↦ g (y, z.2)) z.1) =
        fun z ↦ ∑ j : Fin 3,
          fderiv ℝ (fun w ↦ fderiv ℝ g w (single j 1, 0)) z (single j 1, 0) := funext fun z ↦ by
      have hg_s : ContDiff ℝ ∞ (fun y : Vec3 ↦ g (y, z.2)) :=
        hg.comp (contDiff_id.prodMk (contDiff_const (c := z.2)))
      have hf' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ g (y, z.2))) z.1 :=
        (hg_s.fderiv_right (m := 1) (by simp)).differentiable (by simp) z.1
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (x := z.1) hf']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb j]
      have h1 : (fun y : Vec3 ↦ fderiv ℝ (fun p ↦ g (p, z.2)) y (single j 1)) =
          fun y ↦ fderiv ℝ g (y, z.2) (single j 1, 0) := funext fun y ↦ by
        have hcy : HasFDerivAt (fun p : Vec3 ↦ (p, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const z.2 y)
        exact congr_arg (· (single j 1))
          ((((hg.differentiable (by simp) (y, z.2)).hasFDerivAt).comp y hcy).fderiv)
      rw [h1]
      have hcz : HasFDerivAt (fun y : Vec3 ↦ (y, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      have hd_g1 : ContDiff ℝ ∞ (fun w : Spacetime3 ↦ fderiv ℝ g w (single j 1, 0)) :=
        (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact congr_arg (· (single j 1))
        ((((hd_g1.differentiable (by simp) z).hasFDerivAt).comp z.1 hcz).fderiv)
    rw [heq]
    simp_rw [Fin.sum_univ_three]
    have hterm : ∀ j : Fin 3, Continuous
        (fun z : Spacetime3 ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w (single j 1, 0)) z (single j 1, 0)) :=
      fun j ↦ ((((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)

private lemma hasCompactSupport_gradient {g : Vec3 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (∇ g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg fun x hx ↦ ?_
  by_contra hng
  have hf0 : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ hng
  exact hx (by simp [gradient, hf0])

private lemma integral_spatialDiv_eq_zero {W : Vec3 → Vec3} (hW : ContDiff ℝ 1 W)
    (hc : HasCompactSupport W) :
    Integrable (spatialDiv W) volume ∧ ∫ x : Vec3, spatialDiv W x = 0 := by
  let eL : (Fin 3 → ℝ) ≃L[ℝ] Vec3 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm
  let W₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := eL.symm ∘ W ∘ eL
  have hW₀ : ContDiff ℝ 1 W₀ := eL.symm.contDiff.comp (hW.comp eL.contDiff)
  have hc₀ : HasCompactSupport W₀ :=
    (hc.comp_homeomorph eL.toHomeomorph).comp_left (map_zero eL.symm)
  obtain ⟨hInt₀, hZero₀⟩ := MeasureTheory.integral_divergence_eq_zero hW₀ hc₀
  have hdiv_eq : (fun y : Fin 3 → ℝ ↦ ∑ i : Fin 3, fderiv ℝ W₀ y (Pi.single i 1) i) =
      fun y : Fin 3 → ℝ ↦ spatialDiv W (WithLp.toLp 2 y) := funext fun y ↦ by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj : ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘ W₀) =
        (fun x : Vec3 ↦ W x i) ∘ eL := rfl
    have hd1 : HasFDerivAt ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘ W₀)
        ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ W₀ y)) y :=
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y
        (hW₀.differentiable one_ne_zero y).hasFDerivAt
    have hd2 : HasFDerivAt ((fun x : Vec3 ↦ W x i) ∘ eL)
        ((fderiv ℝ (fun x : Vec3 ↦ W x i) (eL y)).comp (eL : (Fin 3 → ℝ) →L[ℝ] Vec3)) y :=
      (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hW).differentiable one_ne_zero (eL y)).hasFDerivAt
        |>.comp y eL.hasFDerivAt
    rw [hproj] at hd1
    have heq := congr_arg (· (Pi.single i (1 : ℝ))) (hd1.unique hd2)
    have hsingle : eL (Pi.single i 1) = single i (1 : ℝ) := by ext j; simp [eL]
    simpa [hsingle, eL] using heq
  rw [hdiv_eq] at hInt₀ hZero₀
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  refine ⟨(hmp.integrable_comp_emb hemb).mp hInt₀, ?_⟩
  rw [← hmp.integral_comp hemb (spatialDiv W)]
  exact hZero₀

/-- Spatial integration by parts for advection by a divergence-free $C^1$ vector field against a
compactly supported $C^1$ weight. -/
theorem integral_mul_convection_eq_neg {u_s : Vec3 → Vec3} {g h : Vec3 → ℝ}
    (hu_s : ContDiff ℝ 1 u_s) (hdiv : ∀ x, spatialDiv u_s x = 0)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hh : ContDiff ℝ 1 h) :
    ∫ x : Vec3, g x * ⟪u_s x, ∇ h x⟫ = -∫ x : Vec3, h x * ⟪u_s x, ∇ g x⟫ := by
  let W : Vec3 → Vec3 := fun x ↦ (g x * h x) • u_s x
  have hW_cd : ContDiff ℝ 1 W := (hg.mul hh).smul hu_s
  have hW_cs : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact hgc fun x hx ↦ ?_
    by_contra hng
    exact hx (by simp [W, image_eq_zero_of_notMem_tsupport hng])
  have hdivW : ∀ x : Vec3,
      spatialDiv W x = g x * ⟪u_s x, ∇ h x⟫ + h x * ⟪u_s x, ∇ g x⟫ := fun x ↦ by
    have hgd : DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x
    have hhd : DifferentiableAt ℝ h x := hh.differentiable one_ne_zero x
    have hud : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ u_s y i) x :=
      fun i ↦ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu_s).differentiable one_ne_zero) x
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ W y i) x (single i 1) =
          g x * (u_s x i * ∇ h x i) + h x * (u_s x i * ∇ g x i) +
            (g x * h x) * fderiv ℝ (fun y ↦ u_s y i) x (single i 1) := fun i ↦ by
      have hd_prod : HasFDerivAt (fun y : Vec3 ↦ (g y * h y) * u_s y i)
          ((g x * h x) • fderiv ℝ (fun y ↦ u_s y i) x +
            u_s x i • (g x • fderiv ℝ h x + h x • fderiv ℝ g x)) x :=
        ((hgd.hasFDerivAt.mul hhd.hasFDerivAt).mul (hud i).hasFDerivAt)
      change fderiv ℝ (fun y ↦ (g y * h y) * u_s y i) x (single i 1) = _
      rw [hd_prod.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
      ring
    rw [spatialDiv_apply]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 := hdiv x
    rw [spatialDiv_apply] at h0
    rw [h0, mul_zero, add_zero, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hint1 : Integrable (fun x ↦ g x * ⟪u_s x, ∇ h x⟫) volume := by
    have hgh_c : Continuous (∇ h) := (hh.gradient_right (m := 0) (by norm_num)).continuous
    have hc : Continuous (fun x ↦ g x * ⟪u_s x, ∇ h x⟫) :=
      hg.continuous.mul (hu_s.continuous.inner hgh_c)
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgc fun x hx ↦ ?_)
    by_contra hng
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
  have hint2 : Integrable (fun x ↦ h x * ⟪u_s x, ∇ g x⟫) volume := by
    have hgg_c : Continuous (∇ g) := (hg.gradient_right (m := 0) (by norm_num)).continuous
    have hc : Continuous (fun x ↦ h x * ⟪u_s x, ∇ g x⟫) :=
      hh.continuous.mul (hu_s.continuous.inner hgg_c)
    have hgrad_cs := hasCompactSupport_gradient hgc
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgrad_cs fun x hx ↦ ?_)
    by_contra hng
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
  have hzero := (integral_spatialDiv_eq_zero hW_cd hW_cs).2
  simp_rw [hdivW] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- Green's second identity on $\mathbb{R}^3$ for $C^3$ scalar fields when $g$ has compact
support. -/
theorem integral_mul_laplacian_eq {g h : Vec3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hgc : HasCompactSupport g) (hh : ContDiff ℝ 3 h) :
    ∫ x : Vec3, g x * Δ h x = ∫ x : Vec3, h x * Δ g x := by
  let W : Vec3 → Vec3 := fun x ↦ g x • ∇ h x - h x • ∇ g x
  have hgrad_g : ContDiff ℝ 2 (∇ g) := hg.gradient_right (by norm_num)
  have hgrad_h : ContDiff ℝ 2 (∇ h) := hh.gradient_right (by norm_num)
  have hW_cd : ContDiff ℝ 1 W :=
    ((hg.of_le (by norm_num)).smul (hgrad_h.of_le (by norm_num))).sub
      ((hh.of_le (by norm_num)).smul (hgrad_g.of_le (by norm_num)))
  have hW_cs : HasCompactSupport W := by
    have hc1 : HasCompactSupport (fun x ↦ g x • ∇ h x) :=
      HasCompactSupport.of_support_subset_isCompact hgc fun x hx ↦ by
        by_contra hng; exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
    have hc2 : HasCompactSupport (fun x ↦ h x • ∇ g x) :=
      HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_gradient hgc) fun x hx ↦ by
        by_contra hng; exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
    exact hc1.sub hc2
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
  have hdiv_grad : ∀ (q : Vec3 → ℝ), ContDiff ℝ 3 q → ∀ x : Vec3,
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ ∇ q y i) x (single i 1)) = Δ q x := fun q hq x ↦ by
    have hf' : DifferentiableAt ℝ (fderiv ℝ q) x :=
      ((hq.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero x
    have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (x := x) hf'
    rw [hlap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hb i, gradient_apply_eq_fderiv]
  have hdivW : ∀ x : Vec3, spatialDiv W x = g x * Δ h x - h x * Δ g x := fun x ↦ by
    have hgd : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)) x
    have hhd : DifferentiableAt ℝ h x := (hh.differentiable (by norm_num)) x
    have hggi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ ∇ g y i) x :=
      fun i ↦ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hgrad_g).differentiable (by norm_num)) x
    have hhgi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ ∇ h y i) x :=
      fun i ↦ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hgrad_h).differentiable (by norm_num)) x
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ W y i) x (single i 1) =
          g x * fderiv ℝ (fun y ↦ ∇ h y i) x (single i 1) -
            h x * fderiv ℝ (fun y ↦ ∇ g y i) x (single i 1) := fun i ↦ by
      have hd_sub : HasFDerivAt (fun y : Vec3 ↦ g y * ∇ h y i - h y * ∇ g y i)
          ((g x • fderiv ℝ (fun y ↦ ∇ h y i) x + ∇ h x i • fderiv ℝ g x) -
            (h x • fderiv ℝ (fun y ↦ ∇ g y i) x + ∇ g x i • fderiv ℝ h x)) x :=
        (hgd.hasFDerivAt.mul (hhgi i).hasFDerivAt).sub (hhd.hasFDerivAt.mul (hggi i).hasFDerivAt)
      change fderiv ℝ (fun y ↦ g y * ∇ h y i - h y * ∇ g y i) x (single i 1) = _
      rw [hd_sub.fderiv]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
      ring
    rw [spatialDiv_apply]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv_grad h hh x, hdiv_grad g hg x]
  have hint1 : Integrable (fun x ↦ g x * Δ h x) volume := by
    have hc : Continuous (fun x ↦ g x * Δ h x) :=
      hg.continuous.mul (hh.of_le (by norm_num)).continuous_laplacian
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgc fun x hx ↦ ?_)
    by_contra hng; exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
  have hint2 : Integrable (fun x ↦ h x * Δ g x) volume := by
    have hc : Continuous (fun x ↦ h x * Δ g x) :=
      hh.continuous.mul (hg.of_le (by norm_num)).continuous_laplacian
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgc.laplacian fun x hx ↦ ?_)
    by_contra hng; exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
  have hzero := (integral_spatialDiv_eq_zero hW_cd hW_cs).2
  simp_rw [hdivW] at hzero
  rw [integral_sub hint1 hint2] at hzero
  linarith

/-- Space-time slab integrability of any continuous function $H$ vanishing outside a spatial ball
of radius $R$ across $[t_0, t_1]$. -/
theorem integrableOn_slab_of_vanish_outside {t₀ t₁ R : ℝ} {H : Spacetime3 → ℝ}
    (hH_cont : Continuous H)
    (hH_zero : ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, H (x, t) = 0) :
    IntegrableOn H (spacetimeSlab t₀ t₁) volume := by
  let B : Set Spacetime3 := closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁
  have hBc : IsCompact B := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hIntB : IntegrableOn H B volume := hH_cont.continuousOn.integrableOn_compact hBc
  have hind : ∀ p : Spacetime3, B.indicator H p = (spacetimeSlab t₀ t₁).indicator H p := fun p ↦ by
    rcases p with ⟨x, t⟩
    by_cases ht : t ∈ Icc t₀ t₁
    · rw [indicator_of_mem (mem_spacetimeSlab_iff.mpr ht)]
      by_cases hx : x ∈ closedBall (0 : Vec3) R
      · rw [indicator_of_mem (show (x, t) ∈ B from ⟨hx, ht⟩)]
      · rw [indicator_of_notMem (fun h : (x, t) ∈ B ↦ hx h.1)]
        have hxR : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
        exact (hH_zero x hxR.le t ht).symm
    · rw [indicator_of_notMem (fun h : (x, t) ∈ B ↦ ht h.2),
        indicator_of_notMem (fun h ↦ ht (mem_spacetimeSlab_iff.mp h))]
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) :=
    by rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hm_B : MeasurableSet B := measurableSet_closedBall.prod measurableSet_Icc
  exact (integrable_indicator_iff hm_slab).mp
    (((integrable_indicator_iff hm_B).mpr hIntB).congr (Eventually.of_forall hind))

/-- Localized smooth-truncation finite-interval identity on $\mathbb{R}^3 \times [t_0, t_1]$ for
$t_0 < t_1$, smooth cutoff $\varphi$ with uniform spatial compact support, and
$0 < \varepsilon < a / 2$. -/
theorem localized_smooth_threshold_slab_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    {p : Spacetime3 → ℝ} {φ : Spacetime3 → ℝ} {a ε : ℝ}
    (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (ht : t₀ < t₁) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSpatialSupportOn t₀ t₁ φ) (hε : 0 < ε) (hεa : ε < a / 2) :
    (∫ z in spacetimeSlab t₀ t₁,
        φ z * smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z) -
      ((∫ x : Vec3, φ (x, t₁) * smoothPosPart a ε (vorticityMag u (x, t₁))) -
        ∫ x : Vec3, φ (x, t₀) * smoothPosPart a ε (vorticityMag u (x, t₀))) +
      ∫ z in spacetimeSlab t₀ t₁, smoothPosPart a ε (vorticityMag u z) *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
          ν * Δ (fun y ↦ φ (y, z.2)) z.1) =
    ν * (∫ z in spacetimeSlab t₀ t₁, φ z * smoothStep ε (vorticityMag u z - a) *
        vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
      ν * ∫ z in spacetimeSlab t₀ t₁, φ z * scaledMollifier ε (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
  obtain ⟨hu, _, hdiv, _⟩ := isSmoothNavierStokesOn_iff.mp hns
  obtain ⟨R, _, hφ_zero⟩ := hasCompactSpatialSupportOn_iff.mp hφ_cs
  let R₁ : ℝ := R + 1
  let F : Spacetime3 → ℝ := fun z ↦ smoothPosPart a ε (vorticityMag u z)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_smoothPosPart_vorticityMag hu hε hεa
  obtain ⟨hstretch_cont, hbulk_cont, hmoll_cont⟩ := continuous_smoothStep_stretching hu hε hεa
  obtain ⟨hdt_F, hgx_F, hlx_F⟩ := continuous_spacetime_partials hF_cd
  obtain ⟨hdt_φ, hgx_φ, hlx_φ⟩ := continuous_spacetime_partials hφ_cd
  have hφ_vanish : ∀ x : Vec3, R₁ ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁,
      φ (x, t) = 0 ∧ deriv (fun s ↦ φ (x, s)) t = 0 ∧
        ∇ (fun y ↦ φ (y, t)) x = 0 ∧ Δ (fun y ↦ φ (y, t)) x = 0 := fun x hx t ht_mem ↦ by
    have hxR : R < ‖x‖ := by dsimp [R₁] at hx; linarith
    have hφ0 : φ (x, t) = 0 := hφ_zero (x, t) ht_mem hxR.le
    have hev_x : (fun y : Vec3 ↦ φ (y, t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with y hy
      exact hφ_zero (y, t) ht_mem hy.le
    have hg0 := gradient_eq_zero_of_eventuallyEq_const hev_x
    have hl0 := laplacian_eq_zero_of_eventuallyEq_const hev_x
    have hd_cont : Continuous (fun s : ℝ ↦ deriv (fun τ ↦ φ (x, τ)) s) :=
      hdt_φ.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hd_Ioo : ∀ s ∈ Ioo t₀ t₁, deriv (fun τ ↦ φ (x, τ)) s = 0 := fun s hs ↦ by
      have hev_s : (fun τ : ℝ ↦ φ (x, τ)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
        exact hφ_zero (x, τ) (Ioo_subset_Icc_self hτ) hxR.le
      rw [hev_s.deriv_eq, deriv_const]
    have hd0 : deriv (fun s ↦ φ (x, s)) t = 0 := by
      have hcl : t ∈ closure (Ioo t₀ t₁) := by rwa [closure_Ioo ht.ne]
      exact closure_minimal (fun s hs ↦ hd_Ioo s hs)
        (isClosed_singleton.preimage hd_cont) hcl
    exact ⟨hφ0, hd0, hg0, hl0⟩
  have hφ_slice_cs : ∀ t ∈ Icc t₀ t₁, HasCompactSupport (fun x : Vec3 ↦ φ (x, t)) := fun t ht_m ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      have hxR : R < ‖x‖ := lt_of_not_ge hlt
      exact hx (hφ_zero (x, t) ht_m hxR.le)
  -- Integrability of all slab pieces
  have hint_dt1 : IntegrableOn (fun z : Spacetime3 ↦ φ z * deriv (fun s ↦ F (z.1, s)) z.2)
      (spacetimeSlab t₀ t₁) volume :=
    integrableOn_slab_of_vanish_outside (hφ_cd.continuous.mul hdt_F)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).1, zero_mul]
  have hint_dt2 : IntegrableOn (fun z : Spacetime3 ↦ F z * deriv (fun s ↦ φ (z.1, s)) z.2)
      (spacetimeSlab t₀ t₁) volume :=
    integrableOn_slab_of_vanish_outside (hF_cd.continuous.mul hdt_φ)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).2.1, mul_zero]
  have hint_conv1 : IntegrableOn
      (fun z : Spacetime3 ↦ φ z * ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫)
      (spacetimeSlab t₀ t₁) volume :=
    integrableOn_slab_of_vanish_outside (hφ_cd.continuous.mul (hu.continuous.inner hgx_F))
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).1, zero_mul]
  have hint_conv2 : IntegrableOn
      (fun z : Spacetime3 ↦ F z * ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫)
      (spacetimeSlab t₀ t₁) volume :=
    integrableOn_slab_of_vanish_outside (hF_cd.continuous.mul (hu.continuous.inner hgx_φ))
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).2.2.1, inner_zero_right, mul_zero]
  have hint_lap1 : IntegrableOn (fun z : Spacetime3 ↦ φ z * Δ (fun y ↦ F (y, z.2)) z.1)
      (spacetimeSlab t₀ t₁) volume :=
    integrableOn_slab_of_vanish_outside (hφ_cd.continuous.mul hlx_F)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).1, zero_mul]
  have hint_lap2 : IntegrableOn (fun z : Spacetime3 ↦ F z * Δ (fun y ↦ φ (y, z.2)) z.1)
      (spacetimeSlab t₀ t₁) volume :=
    integrableOn_slab_of_vanish_outside (hF_cd.continuous.mul hlx_φ)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).2.2.2, mul_zero]
  have hint_str : IntegrableOn
      (fun z : Spacetime3 ↦ φ z * smoothStep ε (vorticityMag u z - a) * stretchingRate u z *
        vorticityMag u z) (spacetimeSlab t₀ t₁) volume := by
    have heq : (fun z : Spacetime3 ↦ φ z * smoothStep ε (vorticityMag u z - a) *
        stretchingRate u z * vorticityMag u z) =
        fun z ↦ φ z * (smoothStep ε (vorticityMag u z - a) * stretchingRate u z *
          vorticityMag u z) := funext fun _ ↦ by ring
    rw [heq]
    exact integrableOn_slab_of_vanish_outside (hφ_cd.continuous.mul hstretch_cont)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).1, zero_mul]
  have hint_bulk : IntegrableOn
      (fun z : Spacetime3 ↦ φ z * smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
        velGradNormSq (spatialVelGrad (vorticityDir u) z)) (spacetimeSlab t₀ t₁) volume := by
    have heq : (fun z : Spacetime3 ↦ φ z * smoothStep ε (vorticityMag u z - a) *
        vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
        fun z ↦ φ z * (smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
          velGradNormSq (spatialVelGrad (vorticityDir u) z)) := funext fun _ ↦ by ring
    rw [heq]
    exact integrableOn_slab_of_vanish_outside (hφ_cd.continuous.mul hbulk_cont)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).1, zero_mul]
  have hint_moll : IntegrableOn
      (fun z : Spacetime3 ↦ φ z * scaledMollifier ε (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) (spacetimeSlab t₀ t₁) volume := by
    have heq : (fun z : Spacetime3 ↦ φ z * scaledMollifier ε (vorticityMag u z - a) *
        ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
        fun z ↦ φ z * (scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := funext fun _ ↦ by ring
    rw [heq]
    exact integrableOn_slab_of_vanish_outside (hφ_cd.continuous.mul hmoll_cont)
      fun x hx t ht_m ↦ by rw [(hφ_vanish x hx t ht_m).1, zero_mul]
  -- Helper: Fubini slice swap on `spacetimeSlab t₀ t₁`
  have hprod_xt : ∀ {G : Spacetime3 → ℝ}, IntegrableOn G (spacetimeSlab t₀ t₁) volume →
      (∫ z in spacetimeSlab t₀ t₁, G z) = ∫ x : Vec3, ∫ t in Icc t₀ t₁, G (x, t) := fun {G} hG ↦ by
    have hG' : IntegrableOn G (univ ×ˢ Icc t₀ t₁) ((volume : Measure Vec3).prod volume) := by
      rwa [← Measure.volume_eq_prod, ← spacetimeSlab_def]
    rw [spacetimeSlab_def, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod G hG']
    simp only [Measure.restrict_univ]
  have hprod_tx : ∀ {G : Spacetime3 → ℝ}, IntegrableOn G (spacetimeSlab t₀ t₁) volume →
      (∫ z in spacetimeSlab t₀ t₁, G z) = ∫ t in Icc t₀ t₁, ∫ x : Vec3, G (x, t) := fun {G} hG ↦ by
    have hG' : IntegrableOn (G ∘ Prod.swap) (Icc t₀ t₁ ×ˢ (univ : Set Vec3))
        ((volume : Measure ℝ).prod (volume : Measure Vec3)) := by
      have h1 : IntegrableOn G (univ ×ˢ Icc t₀ t₁) ((volume : Measure Vec3).prod volume) := by
        rwa [← Measure.volume_eq_prod, ← spacetimeSlab_def]
      exact h1.swap
    rw [spacetimeSlab_def, Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_swap]
    change ∫ z in Icc t₀ t₁ ×ˢ (univ : Set Vec3), (G ∘ Prod.swap) z
      ∂(volume : Measure ℝ).prod (volume : Measure Vec3) = _
    rw [MeasureTheory.setIntegral_prod _ hG']
    simp only [Measure.restrict_univ, Function.comp_apply, Prod.swap_prod_mk]
  -- 1. Time IBP
  have htime_ibp : (∫ z in spacetimeSlab t₀ t₁, φ z * deriv (fun s ↦ F (z.1, s)) z.2) +
      (∫ z in spacetimeSlab t₀ t₁, F z * deriv (fun s ↦ φ (z.1, s)) z.2) =
      (∫ x : Vec3, φ (x, t₁) * F (x, t₁)) - ∫ x : Vec3, φ (x, t₀) * F (x, t₀) := by
    have hsum : (∫ z in spacetimeSlab t₀ t₁, φ z * deriv (fun s ↦ F (z.1, s)) z.2) +
        (∫ z in spacetimeSlab t₀ t₁, F z * deriv (fun s ↦ φ (z.1, s)) z.2) =
        ∫ z in spacetimeSlab t₀ t₁,
          (φ z * deriv (fun s ↦ F (z.1, s)) z.2 + F z * deriv (fun s ↦ φ (z.1, s)) z.2) :=
      (integral_add hint_dt1 hint_dt2).symm
    have hint_dt_sum : IntegrableOn
        (fun z : Spacetime3 ↦ φ z * deriv (fun s ↦ F (z.1, s)) z.2 +
          F z * deriv (fun s ↦ φ (z.1, s)) z.2) (spacetimeSlab t₀ t₁) volume :=
      hint_dt1.add hint_dt2
    rw [hsum, hprod_xt hint_dt_sum]
    have hftc : ∀ x : Vec3,
        (∫ t in Icc t₀ t₁, (φ (x, t) * deriv (fun s ↦ F (x, s)) t +
          F (x, t) * deriv (fun s ↦ φ (x, s)) t)) =
          φ (x, t₁) * F (x, t₁) - φ (x, t₀) * F (x, t₀) := fun x ↦ by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
      have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ φ (x, τ) * F (x, τ))
          (φ (x, s) * deriv (fun τ ↦ F (x, τ)) s + F (x, s) * deriv (fun τ ↦ φ (x, τ)) s) s :=
        fun s ↦ by
          have h1 : HasDerivAt (fun τ ↦ φ (x, τ)) (deriv (fun τ ↦ φ (x, τ)) s) s :=
            (((hφ_cd.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ x).prodMk
              contDiff_id)).differentiable (by simp) s).hasDerivAt)
          have h2 : HasDerivAt (fun τ ↦ F (x, τ)) (deriv (fun τ ↦ F (x, τ)) s) s :=
            (((hF_cd.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ x).prodMk
              contDiff_id)).differentiable (by simp) s).hasDerivAt)
          exact (h1.mul h2).congr_deriv (by ring)
      have hint_iv : IntervalIntegrable
          (fun t ↦ φ (x, t) * deriv (fun s ↦ F (x, s)) t +
            F (x, t) * deriv (fun s ↦ φ (x, s)) t) volume t₀ t₁ := by
        have hc : Continuous (fun t ↦ φ (x, t) * deriv (fun s ↦ F (x, s)) t +
            F (x, t) * deriv (fun s ↦ φ (x, s)) t) :=
          ((hφ_cd.continuous.mul hdt_F).add
            (hF_cd.continuous.mul hdt_φ)).comp ((continuous_const (y := x)).prodMk continuous_id)
        exact hc.intervalIntegrable t₀ t₁
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint_iv
    simp_rw [hftc]
    have hint_end1 : Integrable (fun x : Vec3 ↦ φ (x, t₁) * F (x, t₁)) volume := by
      have hc : Continuous (fun x : Vec3 ↦ φ (x, t₁) * F (x, t₁)) :=
        (hφ_cd.continuous.mul hF_cd.continuous).comp
          (continuous_id.prodMk (continuous_const (y := t₁)))
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hφ_slice_cs t₁ ⟨ht.le, le_rfl⟩)
          fun x hx ↦ ?_)
      by_contra hng; exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
    have hint_end0 : Integrable (fun x : Vec3 ↦ φ (x, t₀) * F (x, t₀)) volume := by
      have hc : Continuous (fun x : Vec3 ↦ φ (x, t₀) * F (x, t₀)) :=
        (hφ_cd.continuous.mul hF_cd.continuous).comp
          (continuous_id.prodMk (continuous_const (y := t₀)))
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hφ_slice_cs t₀ ⟨le_rfl, ht.le⟩)
          fun x hx ↦ ?_)
      by_contra hng; exact hx (by simp [image_eq_zero_of_notMem_tsupport hng])
    exact integral_sub hint_end1 hint_end0
  -- 2. Spatial transport IBP
  have hconv_ibp : (∫ z in spacetimeSlab t₀ t₁, φ z * ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫) =
      -∫ z in spacetimeSlab t₀ t₁, F z * ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ := by
    rw [hprod_tx hint_conv1, hprod_tx hint_conv2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht_m ↦ ?_
    have hu_t : ContDiff ℝ 1 (fun x : Vec3 ↦ u (x, t)) :=
      (hu.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    have hφ_t : ContDiff ℝ 1 (fun x : Vec3 ↦ φ (x, t)) :=
      (hφ_cd.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    have hF_t : ContDiff ℝ 1 (fun x : Vec3 ↦ F (x, t)) :=
      (hF_cd.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    exact integral_mul_convection_eq_neg
      (u_s := fun x ↦ u (x, t)) (g := fun x ↦ φ (x, t)) (h := fun x ↦ F (x, t))
      hu_t (fun x ↦ hdiv (x, t) ht_m) hφ_t (hφ_slice_cs t ht_m) hF_t
  -- 3. Spatial Laplacian IBP
  have hlap_ibp : (∫ z in spacetimeSlab t₀ t₁, φ z * Δ (fun y ↦ F (y, z.2)) z.1) =
      ∫ z in spacetimeSlab t₀ t₁, F z * Δ (fun y ↦ φ (y, z.2)) z.1 := by
    rw [hprod_tx hint_lap1, hprod_tx hint_lap2]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht_m ↦ ?_
    have hφ_t3 : ContDiff ℝ 3 (fun x : Vec3 ↦ φ (x, t)) :=
      (hφ_cd.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    have hF_t3 : ContDiff ℝ 3 (fun x : Vec3 ↦ F (x, t)) :=
      (hF_cd.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Vec3 ↦ t))).of_le
        (by simp)
    exact integral_mul_laplacian_eq (g := fun x ↦ φ (x, t)) (h := fun x ↦ F (x, t))
      hφ_t3 (hφ_slice_cs t ht_m) hF_t3
  -- 4. Combine pointwise smooth PDE on `spacetimeSlab t₀ t₁`
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) :=
    by rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hpde_int :
      (∫ z in spacetimeSlab t₀ t₁, φ z * deriv (fun s ↦ F (z.1, s)) z.2) +
        (∫ z in spacetimeSlab t₀ t₁, φ z * ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫) -
        ν * (∫ z in spacetimeSlab t₀ t₁, φ z * Δ (fun y ↦ F (y, z.2)) z.1) =
      (∫ z in spacetimeSlab t₀ t₁, φ z * smoothStep ε (vorticityMag u z - a) *
          stretchingRate u z * vorticityMag u z) -
        ν * (∫ z in spacetimeSlab t₀ t₁, φ z * smoothStep ε (vorticityMag u z - a) *
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) -
        ν * ∫ z in spacetimeSlab t₀ t₁, φ z * scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
    have hL : (∫ z in spacetimeSlab t₀ t₁, φ z * deriv (fun s ↦ F (z.1, s)) z.2) +
        (∫ z in spacetimeSlab t₀ t₁, φ z * ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫) -
        ν * (∫ z in spacetimeSlab t₀ t₁, φ z * Δ (fun y ↦ F (y, z.2)) z.1) =
        ∫ z in spacetimeSlab t₀ t₁,
          ((φ z * deriv (fun s ↦ F (z.1, s)) z.2 + φ z * ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫) -
            ν * (φ z * Δ (fun y ↦ F (y, z.2)) z.1)) := by
      have hi12 : IntegrableOn
          (fun z : Spacetime3 ↦ φ z * deriv (fun s ↦ F (z.1, s)) z.2 +
            φ z * ⟪u z, ∇ (fun y ↦ F (y, z.2)) z.1⟫) (spacetimeSlab t₀ t₁) volume :=
        hint_dt1.add hint_conv1
      have hi3 : IntegrableOn
          (fun z : Spacetime3 ↦ ν * (φ z * Δ (fun y ↦ F (y, z.2)) z.1))
          (spacetimeSlab t₀ t₁) volume := hint_lap1.const_mul ν
      rw [integral_sub hi12 hi3, integral_add hint_dt1 hint_conv1, integral_const_mul]
    have hR : (∫ z in spacetimeSlab t₀ t₁, φ z * smoothStep ε (vorticityMag u z - a) *
          stretchingRate u z * vorticityMag u z) -
        ν * (∫ z in spacetimeSlab t₀ t₁, φ z * smoothStep ε (vorticityMag u z - a) *
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) -
        ν * (∫ z in spacetimeSlab t₀ t₁, φ z * scaledMollifier ε (vorticityMag u z - a) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
        ∫ z in spacetimeSlab t₀ t₁,
          ((φ z * smoothStep ε (vorticityMag u z - a) * stretchingRate u z * vorticityMag u z -
              ν * (φ z * smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
                velGradNormSq (spatialVelGrad (vorticityDir u) z))) -
            ν * (φ z * scaledMollifier ε (vorticityMag u z - a) *
              ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)) := by
      have hi_b : IntegrableOn
          (fun z : Spacetime3 ↦ ν * (φ z * smoothStep ε (vorticityMag u z - a) *
            vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)))
          (spacetimeSlab t₀ t₁) volume := hint_bulk.const_mul ν
      have hi_sb : IntegrableOn
          (fun z : Spacetime3 ↦ φ z * smoothStep ε (vorticityMag u z - a) *
            stretchingRate u z * vorticityMag u z -
            ν * (φ z * smoothStep ε (vorticityMag u z - a) * vorticityMag u z *
              velGradNormSq (spatialVelGrad (vorticityDir u) z)))
          (spacetimeSlab t₀ t₁) volume := hint_str.sub hi_b
      have hi_m : IntegrableOn
          (fun z : Spacetime3 ↦ ν * (φ z * scaledMollifier ε (vorticityMag u z - a) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2))
          (spacetimeSlab t₀ t₁) volume := hint_moll.const_mul ν
      rw [integral_sub hi_sb hi_m, integral_sub hint_str hi_b, integral_const_mul,
        integral_const_mul]
    rw [hL, hR]
    refine setIntegral_congr_fun hm_slab fun z hz ↦ ?_
    have hpde := congr_arg (φ z * ·)
      (smoothPosPart_vorticityMag_evolution_eq hns (mem_spacetimeSlab_iff.mp hz) hε hεa)
    dsimp only [F]
    linear_combination hpde
  have hcutoff_comb :
      (∫ z in spacetimeSlab t₀ t₁, F z *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
          ν * Δ (fun y ↦ φ (y, z.2)) z.1)) =
      (∫ z in spacetimeSlab t₀ t₁, F z * deriv (fun s ↦ φ (z.1, s)) z.2) +
        (∫ z in spacetimeSlab t₀ t₁, F z * ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫) +
        ν * ∫ z in spacetimeSlab t₀ t₁, F z * Δ (fun y ↦ φ (y, z.2)) z.1 := by
    have heq : (fun z : Spacetime3 ↦ F z *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
          ν * Δ (fun y ↦ φ (y, z.2)) z.1)) =
        fun z ↦ (F z * deriv (fun s ↦ φ (z.1, s)) z.2 +
          F z * ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫) +
          ν * (F z * Δ (fun y ↦ φ (y, z.2)) z.1) := funext fun _ ↦ by ring
    have hi12 : IntegrableOn
        (fun z : Spacetime3 ↦ F z * deriv (fun s ↦ φ (z.1, s)) z.2 +
          F z * ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫)
        (spacetimeSlab t₀ t₁) volume := hint_dt2.add hint_conv2
    have hi3 : IntegrableOn
        (fun z : Spacetime3 ↦ ν * (F z * Δ (fun y ↦ φ (y, z.2)) z.1))
        (spacetimeSlab t₀ t₁) volume := hint_lap2.const_mul ν
    rw [heq, integral_add hi12 hi3, integral_add hint_dt2 hint_conv2, integral_const_mul]
  dsimp only [F] at htime_ibp hconv_ibp hlap_ibp hpde_int hcutoff_comb
  linear_combination -hpde_int + htime_ibp + hconv_ibp - ν * hlap_ibp + hcutoff_comb

end Papers.arxiv_2605_01873
