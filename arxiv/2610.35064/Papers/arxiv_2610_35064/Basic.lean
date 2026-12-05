/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Basic Definitions for Generalized Anisotropic Gage Area-Preserving Flows

Foundational geometric objects, anisotropy functions, Wulff shapes, curve functionals, and the
tangential-angle PDE formulation of the generalized anisotropic Gage area-preserving flow

`∂_t X = (κ_σ^α - λ(t)) N`  (`0 < α ≤ 1`)

for immersed locally convex closed plane curves of rotation index `m ≥ 1`.

## Main declarations

* `Papers.«arxiv-2610.35064».period`: fundamental angle period `2 * m * π`.
* `Papers.«arxiv-2610.35064».unitTangent`, `Papers.«arxiv-2610.35064».innerNormal`: moving
  orthonormal frame `T(θ) = (cos θ, sin θ)` and `N(θ) = (-sin θ, cos θ)` in `ℝ²`.
* `Papers.«arxiv-2610.35064».Anisotropy`: smooth `2mπ`-periodic positive anisotropy `σ` with
  `φ = σ + σ'' > 0`, Wulff curve `∂W_σ = -σ N + σ' T`, and Wulff signed area `|W_σ| > 0`.
* `Papers.«arxiv-2610.35064».curveLength`, `Papers.«arxiv-2610.35064».signedArea`,
  `Papers.«arxiv-2610.35064».anisotropicLength`: Euclidean length, signed area, and anisotropic
  length of `2mπ`-periodic plane curves.
* `Papers.«arxiv-2610.35064».nonlocalTerm`, `Papers.«arxiv-2610.35064».nonlocalTerm_le_rpow_div`:
  nonlocal speed `λ(t) = L(t)⁻¹ ∫_{X_t} κ_σ^α ds` and Jensen upper bound `λ(t) ≤ (K_σ / L(t))^α`.
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow`, `Papers.«arxiv-2610.35064».IsMaximalFlow`:
  smooth locally convex solutions and maximal finite-time continuation characterization.
* `Papers.«arxiv-2610.35064».Anisotropy.isotropic`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.stationaryWulff`: non-vacuity witnesses.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`).
* Section 1.1 (`\eqref{eq:general-flow}`–`\eqref{eq:lambda-upper}`) and Section 2.1
  (`\eqref{eq:X-fixed}`–`\eqref{eq:Lprime-basic}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Real

/-! ### Periodicity and planar moving frame -/

/-- Fundamental angle period `2 * m * π` for closed plane curves of rotation index `m`. -/
@[expose] def period (m : ℕ) : ℝ := 2 * (m : ℝ) * Real.pi

theorem period_def (m : ℕ) : period m = 2 * (m : ℝ) * Real.pi := rfl

lemma period_pos {m : ℕ} (hm : 0 < m) : 0 < period m := by
  unfold period
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

lemma period_nonneg (m : ℕ) : 0 ≤ period m := by
  unfold period
  positivity

private def e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private def e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Unit tangent vector `T(θ) = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Inner unit normal `N(θ) = (-sin θ, cos θ) = R_{π/2} T(θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def innerNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

@[simp] lemma unitTangent_zero (θ : ℝ) : unitTangent θ 0 = Real.cos θ := rfl
@[simp] lemma unitTangent_one (θ : ℝ) : unitTangent θ 1 = Real.sin θ := rfl
@[simp] lemma innerNormal_zero (θ : ℝ) : innerNormal θ 0 = -Real.sin θ := rfl
@[simp] lemma innerNormal_one (θ : ℝ) : innerNormal θ 1 = Real.cos θ := rfl

private lemma unitTangent_eq_smul (θ : ℝ) :
    unitTangent θ = Real.cos θ • e₀ + Real.sin θ • e₁ := by
  ext i
  fin_cases i <;> simp [unitTangent, e₀, e₁]

private lemma innerNormal_eq_smul (θ : ℝ) :
    innerNormal θ = (-Real.sin θ) • e₀ + Real.cos θ • e₁ := by
  ext i
  fin_cases i <;> simp [innerNormal, e₀, e₁]

lemma inner_unitTangent_self (θ : ℝ) : inner ℝ (unitTangent θ) (unitTangent θ) = 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, unitTangent_zero, unitTangent_one,
    RCLike.inner_apply, conj_trivial]
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma inner_innerNormal_self (θ : ℝ) : inner ℝ (innerNormal θ) (innerNormal θ) = 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, innerNormal_zero, innerNormal_one,
    RCLike.inner_apply, conj_trivial]
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma inner_unitTangent_innerNormal (θ : ℝ) : inner ℝ (unitTangent θ) (innerNormal θ) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, unitTangent_zero, unitTangent_one,
    innerNormal_zero, innerNormal_one, RCLike.inner_apply, conj_trivial]
  ring

lemma inner_innerNormal_unitTangent (θ : ℝ) : inner ℝ (innerNormal θ) (unitTangent θ) = 0 := by
  rw [real_inner_comm, inner_unitTangent_innerNormal]

@[simp] lemma norm_unitTangent (θ : ℝ) : ‖unitTangent θ‖ = 1 := by
  have h : ‖unitTangent θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitTangent_self]
  nlinarith [norm_nonneg (unitTangent θ)]

@[simp] lemma norm_innerNormal (θ : ℝ) : ‖innerNormal θ‖ = 1 := by
  have h : ‖innerNormal θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_innerNormal_self]
  nlinarith [norm_nonneg (innerNormal θ)]

lemma unitTangent_periodic (m : ℕ) : Periodic unitTangent (period m) := by
  intro θ
  ext i
  fin_cases i
  · simp [period, show θ + 2 * (m : ℝ) * Real.pi = θ + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  · simp [period, show θ + 2 * (m : ℝ) * Real.pi = θ + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

lemma innerNormal_periodic (m : ℕ) : Periodic innerNormal (period m) := by
  intro θ
  ext i
  fin_cases i
  · simp [period, show θ + 2 * (m : ℝ) * Real.pi = θ + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  · simp [period, show θ + 2 * (m : ℝ) * Real.pi = θ + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]

lemma hasDerivAt_unitTangent (θ : ℝ) : HasDerivAt unitTangent (innerNormal θ) θ := by
  have h1 : HasDerivAt (fun x ↦ Real.cos x • e₀ + Real.sin x • e₁)
      ((-Real.sin θ) • e₀ + Real.cos θ • e₁) θ :=
    ((Real.hasDerivAt_cos θ).smul_const e₀).add ((Real.hasDerivAt_sin θ).smul_const e₁)
  have heq : (fun x ↦ Real.cos x • e₀ + Real.sin x • e₁) = unitTangent :=
    funext fun x ↦ (unitTangent_eq_smul x).symm
  rw [heq, ← innerNormal_eq_smul] at h1
  exact h1

lemma hasDerivAt_innerNormal (θ : ℝ) : HasDerivAt innerNormal (-unitTangent θ) θ := by
  have h1 : HasDerivAt (fun x ↦ (-Real.sin x) • e₀ + Real.cos x • e₁)
      ((-Real.cos θ) • e₀ + (-Real.sin θ) • e₁) θ :=
    (((Real.hasDerivAt_sin θ).neg).smul_const e₀).add ((Real.hasDerivAt_cos θ).smul_const e₁)
  have heq : (fun x ↦ (-Real.sin x) • e₀ + Real.cos x • e₁) = innerNormal :=
    funext fun x ↦ (innerNormal_eq_smul x).symm
  have hrhs : (-Real.cos θ) • e₀ + (-Real.sin θ) • e₁ = -unitTangent θ := by
    rw [unitTangent_eq_smul]
    module
  rw [heq, hrhs] at h1
  exact h1

lemma contDiff_unitTangent : ContDiff ℝ ∞ unitTangent := by
  have heq : unitTangent = fun x ↦ Real.cos x • e₀ + Real.sin x • e₁ :=
    funext unitTangent_eq_smul
  rw [heq]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma contDiff_innerNormal : ContDiff ℝ ∞ innerNormal := by
  have heq : innerNormal = fun x ↦ (-Real.sin x) • e₀ + Real.cos x • e₁ :=
    funext innerNormal_eq_smul
  rw [heq]
  exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

/-! ### Anisotropy functions and Wulff curves -/

/-- Smooth `2mπ`-periodic positive anisotropy `σ` with `φ(θ):= σ(θ) + σ''(θ) > 0`. -/
@[ext]
structure Anisotropy (m : ℕ) where
  /-- Anisotropy energy density `σ : ℝ → ℝ`. -/
  σ : ℝ → ℝ
  /-- Smoothness `σ ∈ C^∞(ℝ)`. -/
  smooth : ContDiff ℝ ∞ σ
  /-- `2mπ`-periodicity of `σ`. -/
  periodic : Periodic σ (period m)
  /-- Strict positivity `σ(θ) > 0`. -/
  pos : ∀ θ, 0 < σ θ
  /-- Strict convexity condition `φ(θ) = σ(θ) + σ''(θ) > 0`. -/
  φ_pos : ∀ θ, 0 < σ θ + deriv (deriv σ) θ

namespace Anisotropy

variable {m : ℕ} (a : Anisotropy m)

/-- Induced curvature weight `φ(θ) := σ(θ) + σ''(θ)`. -/
@[expose] def φ (θ : ℝ) : ℝ := a.σ θ + deriv (deriv a.σ) θ

theorem φ_def (θ : ℝ) : a.φ θ = a.σ θ + deriv (deriv a.σ) θ := rfl

lemma φ_smooth : ContDiff ℝ ∞ a.φ :=
  a.smooth.add ((a.smooth.iterate_deriv 1).iterate_deriv 1)

lemma deriv_σ_periodic : Periodic (deriv a.σ) (period m) := by
  intro θ
  have hcomp : deriv (a.σ ∘ fun x ↦ x + period m) θ = deriv a.σ (θ + period m) := by
    have hd := ((a.smooth.differentiable (by simp) (θ + period m)).hasDerivAt.comp θ
      ((hasDerivAt_id θ).add_const (period m)))
    simpa using hd.deriv
  have heq : (a.σ ∘ fun x ↦ x + period m) = a.σ := funext a.periodic
  rw [← hcomp, heq]

lemma φ_periodic : Periodic a.φ (period m) := by
  intro θ
  unfold φ
  have h2 : deriv (deriv a.σ) (θ + period m) = deriv (deriv a.σ) θ := by
    have hcomp : deriv (deriv a.σ ∘ fun x ↦ x + period m) θ =
        deriv (deriv a.σ) (θ + period m) := by
      have hd := (((a.smooth.iterate_deriv 1).differentiable (by simp)
        (θ + period m)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const (period m)))
      simpa using hd.deriv
    have heq : (deriv a.σ ∘ fun x ↦ x + period m) = deriv a.σ := funext a.deriv_σ_periodic
    rw [← hcomp, heq]
  rw [a.periodic θ, h2]

/-- Total anisotropic curvature `K_σ:= ∫_0^{2mπ} φ(θ) dθ`. -/
@[expose] def totalAnisotropicCurvature : ℝ :=
  ∫ θ in (0 : ℝ)..period m, a.φ θ

theorem totalAnisotropicCurvature_def :
    a.totalAnisotropicCurvature = ∫ θ in (0 : ℝ)..period m, a.φ θ := rfl

lemma totalAnisotropicCurvature_pos (hm : 0 < m) : 0 < a.totalAnisotropicCurvature := by
  unfold totalAnisotropicCurvature
  have hP := period_pos hm
  exact intervalIntegral.integral_pos hP a.φ_smooth.continuous.continuousOn
    (fun θ _ ↦ (a.φ_pos θ).le)
    ⟨period m / 2, ⟨(half_pos hP).le, half_le_self hP.le⟩, a.φ_pos _⟩

lemma integral_σ_eq_totalAnisotropicCurvature :
    (∫ θ in (0 : ℝ)..period m, a.σ θ) = a.totalAnisotropicCurvature := by
  have hd1 : ContDiff ℝ ∞ (deriv a.σ) := by
    simpa using a.smooth.iterate_deriv 1
  have hd2 : ContDiff ℝ ∞ (deriv (deriv a.σ)) := by
    simpa using hd1.iterate_deriv 1
  have hftc : (∫ θ in (0 : ℝ)..period m, deriv (deriv a.σ) θ) =
      deriv a.σ (period m) - deriv a.σ 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun θ _ ↦ hd1.differentiable (by simp) θ)
      (hd2.continuous.intervalIntegrable _ _)
  have hper : deriv a.σ (period m) = deriv a.σ 0 := by
    simpa using a.deriv_σ_periodic 0
  have heq : a.φ = fun θ ↦ a.σ θ + deriv (deriv a.σ) θ := rfl
  unfold totalAnisotropicCurvature
  rw [heq, intervalIntegral.integral_add (a.smooth.continuous.intervalIntegrable _ _)
    (hd2.continuous.intervalIntegrable _ _), hftc, hper, sub_self, add_zero]

/-- Parametrization of the Wulff curve `∂W_σ(θ) = -σ(θ) N(θ) + σ'(θ) T(θ)`. -/
@[expose] def wulffCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(a.σ θ) • innerNormal θ + deriv a.σ θ • unitTangent θ

theorem wulffCurve_def (θ : ℝ) :
    a.wulffCurve θ = -(a.σ θ) • innerNormal θ + deriv a.σ θ • unitTangent θ := rfl

lemma wulffCurve_smooth : ContDiff ℝ ∞ a.wulffCurve :=
  (a.smooth.neg.smul contDiff_innerNormal).add
    ((a.smooth.iterate_deriv 1).smul contDiff_unitTangent)

lemma wulffCurve_periodic : Periodic a.wulffCurve (period m) := by
  intro θ
  simp only [wulffCurve, a.periodic θ, a.deriv_σ_periodic θ, innerNormal_periodic m θ,
    unitTangent_periodic m θ]

lemma hasDerivAt_wulffCurve (θ : ℝ) :
    HasDerivAt a.wulffCurve (a.φ θ • unitTangent θ) θ := by
  have hd1 : ContDiff ℝ ∞ (deriv a.σ) := by
    simpa using a.smooth.iterate_deriv 1
  have h1 : HasDerivAt (fun x ↦ -(a.σ x) • innerNormal x)
      (-(a.σ θ) • (-unitTangent θ) + (-(deriv a.σ θ)) • innerNormal θ) θ :=
    ((a.smooth.differentiable (by simp) θ).hasDerivAt.neg).smul (hasDerivAt_innerNormal θ)
  have h2 : HasDerivAt (fun x ↦ deriv a.σ x • unitTangent x)
      (deriv a.σ θ • innerNormal θ + deriv (deriv a.σ) θ • unitTangent θ) θ :=
    ((hd1.differentiable (by simp) θ).hasDerivAt).smul (hasDerivAt_unitTangent θ)
  have hsum := h1.add h2
  change HasDerivAt a.wulffCurve _ θ at hsum
  convert hsum using 1
  unfold φ
  module

/-- Signed area `|W_σ| = (1/2) ∫_0^{2mπ} σ(θ) φ(θ) dθ` of the Wulff curve. -/
@[expose] def wulffArea : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, a.σ θ * a.φ θ

theorem wulffArea_def :
    a.wulffArea = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, a.σ θ * a.φ θ := rfl

lemma wulffArea_pos (hm : 0 < m) : 0 < a.wulffArea := by
  unfold wulffArea
  have hP := period_pos hm
  refine mul_pos (by norm_num) ?_
  exact intervalIntegral.integral_pos hP
    (a.smooth.continuous.mul a.φ_smooth.continuous).continuousOn
    (fun θ _ ↦ (mul_pos (a.pos θ) (a.φ_pos θ)).le)
    ⟨period m / 2, ⟨(half_pos hP).le, half_le_self hP.le⟩, mul_pos (a.pos _) (a.φ_pos _)⟩

/-- Positive uniform lower and upper bounds `0 < σ_min ≤ σ(θ) ≤ σ_max` on `ℝ`. -/
lemma exists_σ_bounds (hm : 0 < m) :
    ∃ σ_min σ_max : ℝ, 0 < σ_min ∧ ∀ θ, σ_min ≤ a.σ θ ∧ a.σ θ ≤ σ_max := by
  have hne : (Icc (0 : ℝ) (period m)).Nonempty := nonempty_Icc.mpr (period_nonneg m)
  obtain ⟨θ₁, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne a.smooth.continuous.continuousOn
  obtain ⟨θ₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne a.smooth.continuous.continuousOn
  refine ⟨a.σ θ₁, a.σ θ₂, a.pos θ₁, fun θ ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := a.periodic.exists_mem_Ico (period_pos hm) θ 0
  rw [zero_add] at hy
  rw [hy_eq]
  exact ⟨hmin (Ico_subset_Icc_self hy), hmax (Ico_subset_Icc_self hy)⟩

/-- Positive uniform lower and upper bounds `0 < φ_min ≤ φ(θ) ≤ φ_max` on `ℝ`. -/
lemma exists_φ_bounds (hm : 0 < m) :
    ∃ φ_min φ_max : ℝ, 0 < φ_min ∧ ∀ θ, φ_min ≤ a.φ θ ∧ a.φ θ ≤ φ_max := by
  have hne : (Icc (0 : ℝ) (period m)).Nonempty := nonempty_Icc.mpr (period_nonneg m)
  obtain ⟨θ₁, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne a.φ_smooth.continuous.continuousOn
  obtain ⟨θ₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne a.φ_smooth.continuous.continuousOn
  refine ⟨a.φ θ₁, a.φ θ₂, a.φ_pos θ₁, fun θ ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := a.φ_periodic.exists_mem_Ico (period_pos hm) θ 0
  rw [zero_add] at hy
  rw [hy_eq]
  exact ⟨hmin (Ico_subset_Icc_self hy), hmax (Ico_subset_Icc_self hy)⟩

/-- Uniform bound on `|φ'(θ)|` on `ℝ`. -/
lemma exists_deriv_φ_bound (hm : 0 < m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, |deriv a.φ θ| ≤ M := by
  have hne : (Icc (0 : ℝ) (period m)).Nonempty := nonempty_Icc.mpr (period_nonneg m)
  have hdφ : ContDiff ℝ ∞ (deriv a.φ) := by
    simpa using a.φ_smooth.iterate_deriv 1
  have hcont : Continuous (fun θ ↦ |deriv a.φ θ|) := hdφ.continuous.abs
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hper : Periodic (fun θ ↦ |deriv a.φ θ|) (period m) := by
    intro θ
    have hcomp : deriv (a.φ ∘ fun x ↦ x + period m) θ = deriv a.φ (θ + period m) := by
      have hd := ((a.φ_smooth.differentiable (by simp) (θ + period m)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).add_const (period m)))
      simpa using hd.deriv
    have heq : (a.φ ∘ fun x ↦ x + period m) = a.φ := funext a.φ_periodic
    dsimp only
    rw [← hcomp, heq]
  refine ⟨|deriv a.φ θ₀|, abs_nonneg _, fun θ ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := hper.exists_mem_Ico (period_pos hm) θ 0
  rw [zero_add] at hy
  rw [hy_eq]
  exact hmax (Ico_subset_Icc_self hy)

/-- Canonical isotropic anisotropy `σ ≡ 1` (`φ ≡ 1`) for any `m ≥ 1`. -/
@[expose] def isotropic (m : ℕ) : Anisotropy m where
  σ := fun _ ↦ 1
  smooth := contDiff_const
  periodic := fun _ ↦ rfl
  pos := fun _ ↦ zero_lt_one
  φ_pos := fun _ ↦ by simp

@[simp] lemma isotropic_σ (m : ℕ) (θ : ℝ) : (isotropic m).σ θ = 1 := rfl

@[simp] lemma isotropic_φ (m : ℕ) (θ : ℝ) : (isotropic m).φ θ = 1 := by
  simp [φ, isotropic]

lemma isotropic_wulffArea (m : ℕ) : (isotropic m).wulffArea = (m : ℝ) * Real.pi := by
  simp [wulffArea, period]
  ring

end Anisotropy

/-! ### Curve functionals and nonlocal curvature speed -/

/-- Euclidean length `L(X) = ∫_0^{2mπ} ‖X'(θ)‖ dθ`. -/
@[expose] def curveLength (m : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ θ in (0 : ℝ)..period m, ‖deriv X θ‖

theorem curveLength_def (m : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveLength m X = ∫ θ in (0 : ℝ)..period m, ‖deriv X θ‖ := rfl

/-- Signed area `A(X) = -(1/2) ∫_0^{2mπ} ⟨X(θ), N(θ)⟩ ‖X'(θ)‖ dθ`. -/
@[expose] def signedArea (m : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, inner ℝ (X θ) (innerNormal θ) * ‖deriv X θ‖

theorem signedArea_def (m : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin 2)) :
    signedArea m X =
      -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, inner ℝ (X θ) (innerNormal θ) * ‖deriv X θ‖ := rfl

/-- Anisotropic length `L_σ(X) = ∫_0^{2mπ} σ(θ) ‖X'(θ)‖ dθ`. -/
@[expose] def anisotropicLength (m : ℕ) (a : Anisotropy m) (X : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ θ in (0 : ℝ)..period m, a.σ θ * ‖deriv X θ‖

theorem anisotropicLength_def (m : ℕ) (a : Anisotropy m) (X : ℝ → EuclideanSpace ℝ (Fin 2)) :
    anisotropicLength m a X = ∫ θ in (0 : ℝ)..period m, a.σ θ * ‖deriv X θ‖ := rfl

lemma anisotropicLength_wulffCurve {m : ℕ} (a : Anisotropy m) :
    anisotropicLength m a a.wulffCurve = 2 * a.wulffArea := by
  unfold anisotropicLength Anisotropy.wulffArea
  have hderiv : ∀ θ, deriv a.wulffCurve θ = a.φ θ • unitTangent θ := fun θ ↦
    (a.hasDerivAt_wulffCurve θ).deriv
  have heq : (fun θ ↦ a.σ θ * ‖deriv a.wulffCurve θ‖) = fun θ ↦ a.σ θ * a.φ θ := by
    funext θ
    have hφ_nn : 0 ≤ a.φ θ := (a.φ_pos θ).le
    rw [hderiv θ, norm_smul, Real.norm_of_nonneg hφ_nn, norm_unitTangent, mul_one]
  rw [heq]
  ring

lemma signedArea_wulffCurve {m : ℕ} (a : Anisotropy m) :
    signedArea m a.wulffCurve = a.wulffArea := by
  unfold signedArea Anisotropy.wulffArea
  have hderiv : ∀ θ, deriv a.wulffCurve θ = a.φ θ • unitTangent θ := fun θ ↦
    (a.hasDerivAt_wulffCurve θ).deriv
  have heq : (fun θ ↦ inner ℝ (a.wulffCurve θ) (innerNormal θ) * ‖deriv a.wulffCurve θ‖) =
      fun θ ↦ -(a.σ θ * a.φ θ) := by
    funext θ
    have hφ_nn : 0 ≤ a.φ θ := (a.φ_pos θ).le
    rw [hderiv θ, norm_smul, Real.norm_of_nonneg hφ_nn, norm_unitTangent, mul_one]
    have hinner : inner ℝ (a.wulffCurve θ) (innerNormal θ) = -a.σ θ := by
      simp only [Anisotropy.wulffCurve, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_innerNormal_self, inner_unitTangent_innerNormal]
      ring
    rw [hinner]
    ring
  rw [heq, intervalIntegral.integral_neg]
  ring

/-- Numerator `J(v):= ∫_0^{2mπ} φ(θ) v(θ)^{1 - 1/α} dθ`. -/
@[expose] def nonlocalNumerator (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..period m, a.φ θ * (v θ) ^ (1 - 1 / α)

theorem nonlocalNumerator_def (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) :
    nonlocalNumerator m a α v = ∫ θ in (0 : ℝ)..period m, a.φ θ * (v θ) ^ (1 - 1 / α) := rfl

/-- Angle-parametrized Euclidean length `L(v):= ∫_0^{2mπ} φ(θ) / v(θ)^{1/α} dθ`. -/
@[expose] def angleLength (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..period m, a.φ θ / (v θ) ^ (1 / α)

theorem angleLength_def (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) :
    angleLength m a α v = ∫ θ in (0 : ℝ)..period m, a.φ θ / (v θ) ^ (1 / α) := rfl

/-- Angle-parametrized anisotropic length `L_σ(v):= ∫_0^{2mπ} σ(θ) φ(θ) / v(θ)^{1/α} dθ`. -/
@[expose] def angleAnisotropicLength (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..period m, a.σ θ * a.φ θ / (v θ) ^ (1 / α)

theorem angleAnisotropicLength_def (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) :
    angleAnisotropicLength m a α v =
      ∫ θ in (0 : ℝ)..period m, a.σ θ * a.φ θ / (v θ) ^ (1 / α) := rfl

/-- Nonlocal curvature forcing `λ(v):= J(v) / L(v)`. -/
@[expose] def nonlocalTerm (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) : ℝ :=
  nonlocalNumerator m a α v / angleLength m a α v

theorem nonlocalTerm_def (m : ℕ) (a : Anisotropy m) (α : ℝ) (v : ℝ → ℝ) :
    nonlocalTerm m a α v = nonlocalNumerator m a α v / angleLength m a α v := rfl

lemma angleLength_eq_curveLength {m : ℕ} {a : Anisotropy m} {α : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {v : ℝ → ℝ}
    (hv : ∀ θ, 0 < v θ)
    (hX : ∀ θ, deriv X θ = (a.φ θ / (v θ) ^ (1 / α)) • unitTangent θ) :
    angleLength m a α v = curveLength m X := by
  unfold angleLength curveLength
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpos : 0 ≤ a.φ θ / (v θ) ^ (1 / α) :=
    div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (hv θ).le _)
  rw [hX θ, norm_smul, Real.norm_of_nonneg hpos, norm_unitTangent, mul_one]

lemma angleAnisotropicLength_eq_anisotropicLength {m : ℕ} {a : Anisotropy m} {α : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 2)} {v : ℝ → ℝ}
    (hv : ∀ θ, 0 < v θ)
    (hX : ∀ θ, deriv X θ = (a.φ θ / (v θ) ^ (1 / α)) • unitTangent θ) :
    angleAnisotropicLength m a α v = anisotropicLength m a X := by
  unfold angleAnisotropicLength anisotropicLength
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpos : 0 ≤ a.φ θ / (v θ) ^ (1 / α) :=
    div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (hv θ).le _)
  rw [hX θ, norm_smul, Real.norm_of_nonneg hpos, norm_unitTangent, mul_one, mul_div_assoc]

lemma angleLength_pos {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (α : ℝ) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ θ, 0 < v θ) :
    0 < angleLength m a α v := by
  unfold angleLength
  have hP := period_pos hm
  have hcont : ContinuousOn (fun θ ↦ a.φ θ / (v θ) ^ (1 / α)) (Icc 0 (period m)) :=
    (a.φ_smooth.continuous.div (hv_cont.rpow_const (fun θ ↦ Or.inl (hv_pos θ).ne'))
      (fun θ ↦ (Real.rpow_pos_of_pos (hv_pos θ) _).ne')).continuousOn
  have hpos : ∀ θ, 0 < a.φ θ / (v θ) ^ (1 / α) := fun θ ↦
    div_pos (a.φ_pos θ) (Real.rpow_pos_of_pos (hv_pos θ) _)
  exact intervalIntegral.integral_pos hP hcont (fun θ _ ↦ (hpos θ).le)
    ⟨period m / 2, ⟨(half_pos hP).le, half_le_self hP.le⟩, hpos _⟩

lemma nonlocalNumerator_pos {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (α : ℝ) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ θ, 0 < v θ) :
    0 < nonlocalNumerator m a α v := by
  unfold nonlocalNumerator
  have hP := period_pos hm
  have hcont : ContinuousOn (fun θ ↦ a.φ θ * (v θ) ^ (1 - 1 / α)) (Icc 0 (period m)) :=
    (a.φ_smooth.continuous.mul
      (hv_cont.rpow_const (fun θ ↦ Or.inl (hv_pos θ).ne'))).continuousOn
  have hpos : ∀ θ, 0 < a.φ θ * (v θ) ^ (1 - 1 / α) := fun θ ↦
    mul_pos (a.φ_pos θ) (Real.rpow_pos_of_pos (hv_pos θ) _)
  exact intervalIntegral.integral_pos hP hcont (fun θ _ ↦ (hpos θ).le)
    ⟨period m / 2, ⟨(half_pos hP).le, half_le_self hP.le⟩, hpos _⟩

lemma nonlocalTerm_pos {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (α : ℝ) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ θ, 0 < v θ) :
    0 < nonlocalTerm m a α v :=
  div_pos (nonlocalNumerator_pos hm a α hv_cont hv_pos) (angleLength_pos hm a α hv_cont hv_pos)

/-- Upper bound `λ(v) ≤ M` whenever `v(θ) ≤ M` on `[0, 2mπ]` (since `λ` is the arc-length
average of `v`). -/
lemma nonlocalTerm_le_of_le {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (α : ℝ) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ θ, 0 < v θ) {M : ℝ}
    (hv_le : ∀ θ ∈ Icc (0 : ℝ) (period m), v θ ≤ M) :
    nonlocalTerm m a α v ≤ M := by
  have hL_pos := angleLength_pos hm a α hv_cont hv_pos
  unfold nonlocalTerm
  rw [div_le_iff₀ hL_pos]
  have hL_eq : M * angleLength m a α v =
      ∫ θ in (0 : ℝ)..period m, M * (a.φ θ / (v θ) ^ (1 / α)) := by
    unfold angleLength
    rw [← intervalIntegral.integral_const_mul]
  rw [hL_eq]
  refine intervalIntegral.integral_mono_on (period_nonneg m) ?_ ?_ fun θ hθ ↦ ?_
  · exact (a.φ_smooth.continuous.mul
      (hv_cont.rpow_const (fun θ ↦ Or.inl (hv_pos θ).ne'))).intervalIntegrable _ _
  · exact (continuous_const.mul (a.φ_smooth.continuous.div
      (hv_cont.rpow_const (fun θ ↦ Or.inl (hv_pos θ).ne'))
      (fun θ ↦ (Real.rpow_pos_of_pos (hv_pos θ) _).ne'))).intervalIntegrable _ _
  · have hv0 := hv_pos θ
    have hsplit : a.φ θ * (v θ) ^ (1 - 1 / α) = v θ * (a.φ θ / (v θ) ^ (1 / α)) := by
      rw [sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_one, Real.rpow_neg hv0.le, div_eq_mul_inv]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hv_le θ hθ)
      (div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg hv0.le _))

/-- Jensen's inequality upper bound `λ(v) ≤ (K_σ / L(v))^α` for `0 < α ≤ 1`. -/
lemma nonlocalTerm_le_rpow_div {m : ℕ} (hm : 0 < m) (a : Anisotropy m) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ θ, 0 < v θ) :
    nonlocalTerm m a α v ≤ (a.totalAnisotropicCurvature / angleLength m a α v) ^ α := by
  have hL_pos := angleLength_pos hm a α hv_cont hv_pos
  have hK_pos := a.totalAnisotropicCurvature_pos hm
  rcases eq_or_lt_of_le hα_le with rfl | hα_lt
  · have hJ_eq : nonlocalNumerator m a 1 v = a.totalAnisotropicCurvature := by
      unfold nonlocalNumerator Anisotropy.totalAnisotropicCurvature
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp
    simp [nonlocalTerm, hJ_eq]
  · set κ : ℝ → ℝ := fun θ ↦ (v θ) ^ (1 / α)
    have hκ_pos : ∀ θ, 0 < κ θ := fun θ ↦ Real.rpow_pos_of_pos (hv_pos θ) _
    have hκ_cont : Continuous κ := hv_cont.rpow_const (fun θ ↦ Or.inl (hv_pos θ).ne')
    have hκ_rpow : ∀ θ, (κ θ) ^ α = v θ := fun θ ↦ by
      dsimp only [κ]
      rw [← Real.rpow_mul (hv_pos θ).le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hL_rew : angleLength m a α v = ∫ θ in (0 : ℝ)..period m, a.φ θ / κ θ := rfl
    have hJ_rew : nonlocalNumerator m a α v =
        ∫ θ in (0 : ℝ)..period m, (κ θ) ^ α * (a.φ θ / κ θ) := by
      unfold nonlocalNumerator
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hv0 := hv_pos θ
      rw [hκ_rpow θ, sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_one, Real.rpow_neg hv0.le]
      simp only [κ, div_eq_mul_inv]
      ring
    have hK_rew : a.totalAnisotropicCurvature =
        ∫ θ in (0 : ℝ)..period m, κ θ * (a.φ θ / κ θ) := by
      unfold Anisotropy.totalAnisotropicCurvature
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [mul_div_cancel₀ _ (hκ_pos θ).ne']
    set r : ℝ := a.totalAnisotropicCurvature / angleLength m a α v
    have hr_pos : 0 < r := div_pos hK_pos hL_pos
    have hpoint : ∀ θ, (κ θ) ^ α ≤ α * r ^ (α - 1) * κ θ + (1 - α) * r ^ α := fun θ ↦ by
      have hsub : 0 < 1 - α := sub_pos.mpr hα_lt
      have hy := Real.geom_mean_le_arith_mean2_weighted hα_pos.le hsub.le
        (div_nonneg (hκ_pos θ).le hr_pos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, Real.div_rpow (hκ_pos θ).le hr_pos.le] at hy
      have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hr_pos.le α)
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr_pos α).ne', mul_add] at hmul
      have hterm1 : r ^ α * (α * (κ θ / r)) = α * r ^ (α - 1) * κ θ := by
        rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg hr_pos.le, Real.rpow_one]
        ring
      have hterm2 : r ^ α * ((1 - α) * 1) = (1 - α) * r ^ α := by ring
      rw [hterm1, hterm2] at hmul
      exact hmul
    have hint_J :
        IntervalIntegrable (fun θ ↦ (κ θ) ^ α * (a.φ θ / κ θ)) volume 0 (period m) := by
      have heq : (fun θ ↦ (κ θ) ^ α * (a.φ θ / κ θ)) = fun θ ↦ a.φ θ * (v θ) ^ (1 - 1 / α) := by
        funext θ
        have hv0 := hv_pos θ
        rw [hκ_rpow θ, sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_one, Real.rpow_neg hv0.le,
          div_eq_mul_inv]
        dsimp only [κ]
        ring
      rw [heq]
      exact (a.φ_smooth.continuous.mul
        (hv_cont.rpow_const (fun θ ↦ Or.inl (hv_pos θ).ne'))).intervalIntegrable _ _
    have hint_K : IntervalIntegrable (fun θ ↦ κ θ * (a.φ θ / κ θ)) volume 0 (period m) := by
      have heq : (fun θ ↦ κ θ * (a.φ θ / κ θ)) = a.φ := funext fun θ ↦
        mul_div_cancel₀ _ (hκ_pos θ).ne'
      rw [heq]
      exact a.φ_smooth.continuous.intervalIntegrable _ _
    have hint_L : IntervalIntegrable (fun θ ↦ a.φ θ / κ θ) volume 0 (period m) :=
      (a.φ_smooth.continuous.div hκ_cont (fun θ ↦ (hκ_pos θ).ne')).intervalIntegrable _ _
    have hint_rhs : IntervalIntegrable
        (fun θ ↦ (α * r ^ (α - 1) * κ θ + (1 - α) * r ^ α) * (a.φ θ / κ θ))
        volume 0 (period m) := by
      have heq : (fun θ ↦ (α * r ^ (α - 1) * κ θ + (1 - α) * r ^ α) * (a.φ θ / κ θ)) =
          fun θ ↦ (α * r ^ (α - 1)) * (κ θ * (a.φ θ / κ θ)) +
            ((1 - α) * r ^ α) * (a.φ θ / κ θ) := by
        funext θ; ring
      rw [heq]
      exact (hint_K.const_mul _).add (hint_L.const_mul _)
    have hint_le := intervalIntegral.integral_mono_on (period_nonneg m) hint_J hint_rhs
      fun θ _ ↦ mul_le_mul_of_nonneg_right (hpoint θ)
        (div_nonneg (a.φ_pos θ).le (hκ_pos θ).le)
    have hrhs_eval : (∫ θ in (0 : ℝ)..period m,
        (α * r ^ (α - 1) * κ θ + (1 - α) * r ^ α) * (a.φ θ / κ θ)) =
        (α * r ^ (α - 1)) * a.totalAnisotropicCurvature +
          ((1 - α) * r ^ α) * angleLength m a α v := by
      have heq : (fun θ ↦ (α * r ^ (α - 1) * κ θ + (1 - α) * r ^ α) * (a.φ θ / κ θ)) =
          fun θ ↦ (α * r ^ (α - 1)) * (κ θ * (a.φ θ / κ θ)) +
            ((1 - α) * r ^ α) * (a.φ θ / κ θ) := by
        funext θ; ring
      rw [heq, intervalIntegral.integral_add (hint_K.const_mul _) (hint_L.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← hK_rew, ← hL_rew]
    rw [← hJ_rew, hrhs_eval] at hint_le
    unfold nonlocalTerm
    rw [div_le_iff₀ hL_pos]
    have hK_eq : a.totalAnisotropicCurvature = r * angleLength m a α v := by
      dsimp only [r]
      rw [div_mul_cancel₀ _ hL_pos.ne']
    calc nonlocalNumerator m a α v
        ≤ (α * r ^ (α - 1)) * (r * angleLength m a α v) +
            ((1 - α) * r ^ α) * angleLength m a α v := by
          rw [← hK_eq]; exact hint_le
      _ = r ^ α * angleLength m a α v := by
          have hr1 : r ^ (α - 1) * r = r ^ α := by
            rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg hr_pos.le, Real.rpow_one,
              inv_mul_cancel_right₀ hr_pos.ne']
          calc (α * r ^ (α - 1)) * (r * angleLength m a α v) +
                ((1 - α) * r ^ α) * angleLength m a α v
              = α * (r ^ (α - 1) * r) * angleLength m a α v +
                  (1 - α) * r ^ α * angleLength m a α v := by ring
            _ = α * r ^ α * angleLength m a α v +
                  (1 - α) * r ^ α * angleLength m a α v := by rw [hr1]
            _ = r ^ α * angleLength m a α v := by ring

/-! ### Generalized anisotropic Gage area-preserving flow -/

/-- Smooth immersed locally convex solution of the generalized anisotropic Gage area-preserving flow
in the tangential-angle parametrization and on `[0, T)` for `0 < α ≤ 1`. -/
structure AnisotropicGageFlow (m : ℕ) (a : Anisotropy m) (α T : ℝ) where
  /-- Positive rotation index `m ≥ 1` (`m ≥ 2` for immersed locally convex curves). -/
  hm : 0 < m
  /-- Lower exponent bound `0 < α`. -/
  hα_pos : 0 < α
  /-- Upper exponent bound `α ≤ 1` (slow curvature speed regime). -/
  hα_le : α ≤ 1
  /-- Positive existence horizon `0 < T`. -/
  hT_pos : 0 < T
  /-- Curve parametrization `X(θ, t)` by tangential angle `θ`. -/
  X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Curvature speed variable `v(θ, t) = κ_σ(θ, t)^α`. -/
  v : ℝ → ℝ → ℝ
  /-- Joint smoothness of `X` on `ℝ × [0, T)`. -/
  X_smooth : ContDiffOn ℝ ∞ (uncurry X) (univ ×ˢ Ico 0 T)
  /-- Joint smoothness of `v` on `ℝ × [0, T)`. -/
  v_smooth : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ Ico 0 T)
  /-- `2mπ`-periodicity of `X(·, t)`. -/
  X_periodic : ∀ t ∈ Ico 0 T, Periodic (fun θ ↦ X θ t) (period m)
  /-- `2mπ`-periodicity of `v(·, t)`. -/
  v_periodic : ∀ t ∈ Ico 0 T, Periodic (fun θ ↦ v θ t) (period m)
  /-- Strict local convexity `v(θ, t) > 0` (`κ > 0`) on `ℝ × [0, T)`. -/
  v_pos : ∀ θ, ∀ t ∈ Ico 0 T, 0 < v θ t
  /-- Tangential-angle arc-length relation `X_θ = (φ / v^{1/α}) T`. -/
  X_tangent : ∀ θ, ∀ t ∈ Ico 0 T,
    deriv (fun θ' ↦ X θ' t) θ = (a.φ θ / (v θ t) ^ (1 / α)) • unitTangent θ
  /-- Fixed-angle curve evolution: `X_t = (v - λ) N - v_θ T`. -/
  X_evol : ∀ θ, ∀ t ∈ Ioo 0 T,
    deriv (X θ) t =
      (v θ t - nonlocalTerm m a α (fun θ' ↦ v θ' t)) • innerNormal θ -
        deriv (fun θ' ↦ v θ' t) θ • unitTangent θ
  /-- Curvature-speed PDE: `v_t = (α / φ) v^p (v_{θθ} + v - λ(t))`. -/
  v_evol : ∀ θ, ∀ t ∈ Ioo 0 T,
    deriv (v θ) t =
      (α / a.φ θ) * (v θ t) ^ (1 + 1 / α) *
        (deriv (deriv (fun θ' ↦ v θ' t)) θ + v θ t - nonlocalTerm m a α (fun θ' ↦ v θ' t))

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

/-- Nonlinearity exponent `p := 1 + 1 / α ≥ 2`. -/
@[expose] def p (_flow : AnisotropicGageFlow m a α T) : ℝ := 1 + 1 / α

theorem p_def : flow.p = 1 + 1 / α := rfl

lemma two_le_p : 2 ≤ flow.p := by
  unfold p
  have h1 : 1 ≤ 1 / α := (one_le_div flow.hα_pos).mpr flow.hα_le
  linarith

/-- Anisotropic curvature `κ_σ(θ, t) = v(θ, t)^{1/α}`. -/
@[expose] def κσ (θ t : ℝ) : ℝ := (flow.v θ t) ^ (1 / α)

theorem κσ_def (θ t : ℝ) : flow.κσ θ t = (flow.v θ t) ^ (1 / α) := rfl

/-- Euclidean curvature `κ(θ, t) = κ_σ(θ, t) / φ(θ)`. -/
@[expose] def κ (θ t : ℝ) : ℝ := flow.κσ θ t / a.φ θ

theorem κ_def (θ t : ℝ) : flow.κ θ t = flow.κσ θ t / a.φ θ := rfl

/-- Nonlocal forcing `λ(t)` along the flow. -/
@[expose] def lam (t : ℝ) : ℝ := nonlocalTerm m a α (fun θ ↦ flow.v θ t)

theorem lam_def (t : ℝ) : flow.lam t = nonlocalTerm m a α (fun θ ↦ flow.v θ t) := rfl

/-- Euclidean length `L(t)` along the flow. -/
@[expose] def L (t : ℝ) : ℝ := angleLength m a α (fun θ ↦ flow.v θ t)

theorem L_def (t : ℝ) : flow.L t = angleLength m a α (fun θ ↦ flow.v θ t) := rfl

/-- Anisotropic length `L_σ(t)` along the flow. -/
@[expose] def Ls (t : ℝ) : ℝ := angleAnisotropicLength m a α (fun θ ↦ flow.v θ t)

theorem Ls_def (t : ℝ) : flow.Ls t = angleAnisotropicLength m a α (fun θ ↦ flow.v θ t) := rfl

/-- Signed area `A(t)` along the flow. -/
@[expose] def A (t : ℝ) : ℝ := signedArea m (fun θ ↦ flow.X θ t)

theorem A_def (t : ℝ) : flow.A t = signedArea m (fun θ ↦ flow.X θ t) := rfl

lemma κσ_pos {θ t : ℝ} (ht : t ∈ Ico 0 T) : 0 < flow.κσ θ t :=
  Real.rpow_pos_of_pos (flow.v_pos θ t ht) _

lemma κ_pos {θ t : ℝ} (ht : t ∈ Ico 0 T) : 0 < flow.κ θ t :=
  div_pos (flow.κσ_pos ht) (a.φ_pos θ)

lemma v_slice_smooth {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun θ ↦ flow.v θ t) := by
  have hmap : ContDiff ℝ ∞ (fun θ : ℝ ↦ (θ, t)) := contDiff_id.prodMk contDiff_const
  exact flow.v_smooth.comp_contDiff (s := univ ×ˢ Ico 0 T) hmap fun θ ↦ ⟨mem_univ θ, ht⟩

lemma X_slice_smooth {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun θ ↦ flow.X θ t) := by
  have hmap : ContDiff ℝ ∞ (fun θ : ℝ ↦ (θ, t)) := contDiff_id.prodMk contDiff_const
  exact flow.X_smooth.comp_contDiff (s := univ ×ˢ Ico 0 T) hmap fun θ ↦ ⟨mem_univ θ, ht⟩

lemma L_eq_curveLength {t : ℝ} (ht : t ∈ Ico 0 T) : flow.L t = curveLength m (fun θ ↦ flow.X θ t) :=
  angleLength_eq_curveLength (fun θ ↦ flow.v_pos θ t ht) (fun θ ↦ flow.X_tangent θ t ht)

lemma Ls_eq_anisotropicLength {t : ℝ} (ht : t ∈ Ico 0 T) :
    flow.Ls t = anisotropicLength m a (fun θ ↦ flow.X θ t) :=
  angleAnisotropicLength_eq_anisotropicLength (fun θ ↦ flow.v_pos θ t ht)
    (fun θ ↦ flow.X_tangent θ t ht)

lemma L_pos {t : ℝ} (ht : t ∈ Ico 0 T) : 0 < flow.L t :=
  angleLength_pos flow.hm a α (flow.v_slice_smooth ht).continuous (fun θ ↦ flow.v_pos θ t ht)

lemma lam_pos {t : ℝ} (ht : t ∈ Ico 0 T) : 0 < flow.lam t :=
  nonlocalTerm_pos flow.hm a α (flow.v_slice_smooth ht).continuous (fun θ ↦ flow.v_pos θ t ht)

lemma lam_le_rpow_div {t : ℝ} (ht : t ∈ Ico 0 T) :
    flow.lam t ≤ (a.totalAnisotropicCurvature / flow.L t) ^ α :=
  nonlocalTerm_le_rpow_div flow.hm a flow.hα_pos flow.hα_le (flow.v_slice_smooth ht).continuous
    (fun θ ↦ flow.v_pos θ t ht)

/-- Normal velocity identity `⟨∂_t X, N⟩ = κ_σ^α - λ(t)`. -/
lemma normal_speed_eq {θ t : ℝ} (ht : t ∈ Ioo 0 T) :
    inner ℝ (deriv (flow.X θ) t) (innerNormal θ) = (flow.κσ θ t) ^ α - flow.lam t := by
  rw [flow.X_evol θ t ht, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, inner_innerNormal_self, inner_unitTangent_innerNormal]
  have hv_eq : (flow.κσ θ t) ^ α = flow.v θ t := by
    unfold κσ
    rw [← Real.rpow_mul (flow.v_pos θ t ⟨ht.1.le, ht.2⟩).le, one_div_mul_cancel flow.hα_pos.ne',
      Real.rpow_one]
  rw [hv_eq]
  unfold lam
  ring

/-- Continuation criterion: a finite maximal existence time `T` implies that the curvature `κ` is
unbounded on `ℝ × [0, T)`. -/
@[expose] def IsMaximalFlow : Prop :=
  ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ θ : ℝ, M < flow.κ θ t

theorem isMaximalFlow_def :
    flow.IsMaximalFlow ↔ ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ θ : ℝ, M < flow.κ θ t := Iff.rfl

/-- Non-vacuity witness: for every anisotropy `a : Anisotropy m` (`m ≥ 1`) and `0 < α ≤ 1`,
the Wulff curve `∂W_σ` with `v ≡ 1` and `λ ≡ 1` is a stationary solution of
`AnisotropicGageFlow`. -/
def stationaryWulff (hm : 0 < m) (a : Anisotropy m) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) : AnisotropicGageFlow m a α 1 where
  hm := hm
  hα_pos := hα_pos
  hα_le := hα_le
  hT_pos := zero_lt_one
  X := fun θ _ ↦ a.wulffCurve θ
  v := fun _ _ ↦ 1
  X_smooth := (ContDiff.comp a.wulffCurve_smooth contDiff_fst).contDiffOn
  v_smooth := contDiff_const.contDiffOn
  X_periodic := fun _ _ ↦ a.wulffCurve_periodic
  v_periodic := fun _ _ _ ↦ rfl
  v_pos := fun _ _ _ ↦ zero_lt_one
  X_tangent := fun θ _ _ ↦ by
    simp [(a.hasDerivAt_wulffCurve θ).deriv]
  X_evol := fun θ _ _ ↦ by
    have hlam : nonlocalTerm m a α (fun _ ↦ (1 : ℝ)) = 1 := by
      have hL : angleLength m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [angleLength, Anisotropy.totalAnisotropicCurvature]
      have hJ : nonlocalNumerator m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [nonlocalNumerator, Anisotropy.totalAnisotropicCurvature]
      simp [nonlocalTerm, hJ, hL, (a.totalAnisotropicCurvature_pos hm).ne']
    simp [hlam]
  v_evol := fun θ _ _ ↦ by
    have hlam : nonlocalTerm m a α (fun _ ↦ (1 : ℝ)) = 1 := by
      have hL : angleLength m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [angleLength, Anisotropy.totalAnisotropicCurvature]
      have hJ : nonlocalNumerator m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [nonlocalNumerator, Anisotropy.totalAnisotropicCurvature]
      simp [nonlocalTerm, hJ, hL, (a.totalAnisotropicCurvature_pos hm).ne']
    simp [hlam]

end AnisotropicGageFlow

end Papers.arxiv_2610_35064

end
