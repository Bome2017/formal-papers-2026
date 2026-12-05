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

public import Papers.arxiv_2610_35064.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Initial Curves Near the Wulff Curve with Finite-Time Type-II Singularities

Formalization of Subsection 5.2 and Remark 1.4 of Ye--Wang (`arXiv:2610.35064`), constructing
smooth locally convex closed plane curves arbitrarily `C^∞`-close to `∂W_σ` satisfying
`0 < L_σ^2 < 4 |W_σ| A`, and proving persistence under small non-symmetric perturbations.

## Source correspondence
* Remark 1.4 (`\label{rem:wulff-perturbation}`, lines 337--339) and Subsection 5.2
  (`\label{subsec:wulff-examples}`, lines 1091--1131) of `arXiv:2610.35064`.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Real

/-! ### Periodic calculus and integration-by-parts helpers -/

private lemma contDiff_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  simpa using hf.iterate_deriv 1

private lemma ii_mul {f g : ℝ → ℝ} {P : ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun θ ↦ f θ * g θ) volume 0 P := (hf.mul hg).intervalIntegrable _ _

private lemma ii_cmul (c : ℝ) {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun θ ↦ c * f θ) volume 0 P :=
  (continuous_const.mul hf).intervalIntegrable _ _

private lemma ii_sq {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun θ ↦ (f θ) ^ 2) volume 0 P := (hf.pow 2).intervalIntegrable _ _

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Differentiable ℝ f) (hper : Periodic f T) :
    Periodic (deriv f) T := fun θ ↦ by
  have hd : HasDerivAt (f ∘ fun x : ℝ ↦ x + T) ((1 : ℝ) • deriv f (θ + T)) θ :=
    (hf (θ + T)).hasDerivAt.scomp θ (by simpa using (hasDerivAt_id θ).add_const T)
  rw [one_smul] at hd; rw [← hd.deriv, show (f ∘ fun x ↦ x + T) = f from funext hper]

private lemma periodic_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f T) (k : ℕ) :
    Periodic (iteratedDeriv k f) T := by
  induction k with
  | zero => simpa using hper
  | succ k ih =>
      have hk : ContDiff ℝ ∞ (iteratedDeriv k f) := by
        simpa [iteratedDeriv_eq_iterate] using hf.iterate_deriv k
      rw [iteratedDeriv_succ]; exact periodic_deriv (hk.differentiable (by simp)) ih

private lemma periodic_bound_of_continuous {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : 0 < m) {f : ℝ → E} (hf : Continuous f) (hper : Periodic f (period m)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ‖f θ‖ ≤ M := by
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (period_nonneg m)) hf.norm.continuousOn
  refine ⟨‖f θ₀‖, norm_nonneg _, fun θ ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := hper.exists_mem_Ico (period_pos hm) θ 0
  rw [zero_add] at hy; rw [hy_eq]; exact hmax (Ico_subset_Icc_self hy)

private lemma uniform_C_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hper : Periodic f (period m))
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ N, ∀ θ : ℝ, ‖iteratedDeriv j f θ‖ ≤ C := by
  induction N with
  | zero =>
      obtain ⟨C₀, hnn, hC₀⟩ := periodic_bound_of_continuous hm
        (hf.continuous_iteratedDeriv 0 (by simp)) (periodic_iteratedDeriv hf hper 0)
      exact ⟨C₀, hnn, fun j hj θ ↦ by rw [Nat.le_zero.mp hj]; exact hC₀ θ⟩
  | succ N ih =>
      obtain ⟨C₁, hnn, hC₁⟩ := ih
      obtain ⟨C₂, _, hC₂⟩ := periodic_bound_of_continuous hm
        (hf.continuous_iteratedDeriv (N + 1) (by simp)) (periodic_iteratedDeriv hf hper (N + 1))
      refine ⟨max C₁ C₂, le_max_of_le_left hnn, fun j hj θ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact (hC₁ j (Nat.lt_succ_iff.mp hlt) θ).trans (le_max_left _ _)
      · exact (hC₂ θ).trans (le_max_right _ _)

private lemma periodic_ibp {u v : ℝ → ℝ} {P : ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (hu' : Continuous (deriv u)) (hv' : Continuous (deriv v))
    (hu_per : Periodic u P) (hv_per : Periodic v P) :
    (∫ θ in (0 : ℝ)..P, u θ * deriv v θ) = -(∫ θ in (0 : ℝ)..P, deriv u θ * v θ) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := P)
    (fun θ _ ↦ (hu θ).hasDerivAt) (fun θ _ ↦ (hv θ).hasDerivAt)
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  rw [show u P = u 0 by simpa using hu_per 0, show v P = v 0 by simpa using hv_per 0,
    sub_self] at hibp
  linarith

private lemma integral_mul_add_second_deriv {u v : ℝ → ℝ} {P : ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hu_per : Periodic u P) (hv_per : Periodic v P) :
    (∫ θ in (0 : ℝ)..P, u θ * (v θ + deriv (deriv v) θ)) =
      ∫ θ in (0 : ℝ)..P, (u θ + deriv (deriv u) θ) * v θ := by
  have hu1 := contDiff_deriv hu; have hu2 := contDiff_deriv hu1
  have hv1 := contDiff_deriv hv; have hv2 := contDiff_deriv hv1
  have h1 := periodic_ibp (hu.differentiable (by simp)) (hv1.differentiable (by simp))
    hu1.continuous hv2.continuous hu_per (periodic_deriv (hv.differentiable (by simp)) hv_per)
  have h2 := periodic_ibp (hu1.differentiable (by simp)) (hv.differentiable (by simp))
    hu2.continuous hv1.continuous (periodic_deriv (hu.differentiable (by simp)) hu_per) hv_per
  rw [show (fun θ ↦ u θ * (v θ + deriv (deriv v) θ)) =
        fun θ ↦ u θ * v θ + u θ * deriv (deriv v) θ from funext fun _ ↦ by ring,
    show (fun θ ↦ (u θ + deriv (deriv u) θ) * v θ) =
        fun θ ↦ u θ * v θ + deriv (deriv u) θ * v θ from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (ii_mul hu.continuous hv.continuous)
      (ii_mul hu.continuous hv2.continuous),
    intervalIntegral.integral_add (ii_mul hu.continuous hv.continuous)
      (ii_mul hu2.continuous hv.continuous), h1, h2, neg_neg]

private lemma integral_mul_add_second_deriv_self {h : ℝ → ℝ} {P : ℝ} (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h P) :
    (∫ θ in (0 : ℝ)..P, h θ * (h θ + deriv (deriv h) θ)) =
      ∫ θ in (0 : ℝ)..P, ((h θ) ^ 2 - (deriv h θ) ^ 2) := by
  have hh1 := contDiff_deriv hh; have hh2 := contDiff_deriv hh1
  have hibp : (∫ θ in (0 : ℝ)..P, h θ * deriv (deriv h) θ) =
      -(∫ θ in (0 : ℝ)..P, (deriv h θ) ^ 2) := by
    simpa [sq] using periodic_ibp (hh.differentiable (by simp)) (hh1.differentiable (by simp))
      hh1.continuous hh2.continuous hper (periodic_deriv (hh.differentiable (by simp)) hper)
  rw [show (fun θ ↦ h θ * (h θ + deriv (deriv h) θ)) =
        fun θ ↦ (h θ) ^ 2 + h θ * deriv (deriv h) θ from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (ii_sq hh.continuous) (ii_mul hh.continuous hh2.continuous),
    intervalIntegral.integral_sub (ii_sq hh.continuous) (ii_sq hh1.continuous), hibp,
    sub_eq_add_neg]

/-! ### Support-function parametrization of locally convex curves -/

/-- Support-function parametrization `X(θ) = -h(θ) N(θ) + h'(θ) T(θ)`. -/
@[expose] def supportCurve (h : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(h θ) • innerNormal θ + deriv h θ • unitTangent θ

theorem supportCurve_def (h : ℝ → ℝ) :
    supportCurve h = fun θ ↦ -(h θ) • innerNormal θ + deriv h θ • unitTangent θ := rfl

@[simp] theorem supportCurve_apply (h : ℝ → ℝ) (θ : ℝ) :
    supportCurve h θ = -(h θ) • innerNormal θ + deriv h θ • unitTangent θ := rfl

lemma supportCurve_wulff {m : ℕ} (a : Anisotropy m) : supportCurve a.σ = a.wulffCurve := by
  ext θ i; simp only [supportCurve_apply, Anisotropy.wulffCurve_def]

lemma supportCurve_smooth {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (supportCurve h) := by
  rw [supportCurve_def]
  exact (hh.neg.smul contDiff_innerNormal).add ((contDiff_deriv hh).smul contDiff_unitTangent)

lemma supportCurve_periodic {m : ℕ} {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hper : Periodic h (period m)) : Periodic (supportCurve h) (period m) := fun θ ↦ by
  simp only [supportCurve_apply, hper θ, periodic_deriv hh hper θ, innerNormal_periodic m θ,
    unitTangent_periodic m θ]

lemma inner_supportCurve_innerNormal (h : ℝ → ℝ) (θ : ℝ) :
    inner ℝ (supportCurve h θ) (innerNormal θ) = -(h θ) := by
  simp only [supportCurve_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_innerNormal_self, inner_unitTangent_innerNormal]; ring

lemma inner_supportCurve_unitTangent (h : ℝ → ℝ) (θ : ℝ) :
    inner ℝ (supportCurve h θ) (unitTangent θ) = deriv h θ := by
  simp only [supportCurve_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_innerNormal_unitTangent, inner_unitTangent_self]; ring

/-- Reconstruction of a curve from `h(θ) = -⟨X(θ), N(θ)⟩` when `X'(θ)` is parallel to `T(θ)`. -/
lemma supportCurve_of_tangential {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : Differentiable ℝ X)
    (htan : ∀ θ, ∃ ρ : ℝ, deriv X θ = ρ • unitTangent θ) (θ : ℝ) :
    supportCurve (fun θ' ↦ -inner ℝ (X θ') (innerNormal θ')) θ = X θ := by
  have hd : HasDerivAt (fun θ' ↦ -inner ℝ (X θ') (innerNormal θ'))
      (inner ℝ (X θ) (unitTangent θ)) θ := by
    have h1 := ((hX θ).hasDerivAt).inner ℝ (hasDerivAt_innerNormal θ)
    obtain ⟨ρ, hρ⟩ := htan θ
    have htan0 : inner ℝ (deriv X θ) (innerNormal θ) = 0 := by
      rw [hρ, inner_smul_left, RCLike.conj_to_real, inner_unitTangent_innerNormal, mul_zero]
    convert h1.neg using 1
    rw [← (hX θ).hasDerivAt.deriv, htan0, inner_neg_right, real_inner_comm]; ring
  rw [supportCurve_apply, hd.deriv]; ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, innerNormal_zero, innerNormal_one, unitTangent_zero, unitTangent_one,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  · calc _ = X θ 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = X θ 0 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · calc _ = X θ 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = X θ 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]

lemma supportCurve_add {h₁ h₂ : ℝ → ℝ} (h1 : Differentiable ℝ h₁) (h2 : Differentiable ℝ h₂)
    (θ : ℝ) : supportCurve (h₁ + h₂) θ = supportCurve h₁ θ + supportCurve h₂ θ := by
  simp only [supportCurve_apply, Pi.add_apply, deriv_add (h1 θ) (h2 θ)]; module

lemma supportCurve_smul (c : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    supportCurve (fun x ↦ c * h x) θ = c • supportCurve h θ := by
  simp only [supportCurve_apply, deriv_const_mul_field c]; module

lemma hasDerivAt_supportCurve {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (θ : ℝ) :
    HasDerivAt (supportCurve h) ((h θ + deriv (deriv h) θ) • unitTangent θ) θ := by
  have h1 := ((hh.differentiable (by simp) θ).hasDerivAt.neg).smul (hasDerivAt_innerNormal θ)
  have h2 := (((contDiff_deriv hh).differentiable (by simp) θ).hasDerivAt).smul
    (hasDerivAt_unitTangent θ)
  have hsum := h1.add h2; change HasDerivAt (supportCurve h) _ θ at hsum
  convert hsum using 1; simp only [Pi.neg_apply]; module

lemma anisotropicLength_supportCurve {m : ℕ} (a : Anisotropy m) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hconv : ∀ θ, 0 ≤ h θ + deriv (deriv h) θ) :
    anisotropicLength m a (supportCurve h) =
      ∫ θ in (0 : ℝ)..period m, a.σ θ * (h θ + deriv (deriv h) θ) := by
  rw [anisotropicLength_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [(hasDerivAt_supportCurve hh θ).deriv, norm_smul, Real.norm_of_nonneg (hconv θ),
    norm_unitTangent, mul_one]

lemma anisotropicLength_supportCurve_eq_integral_φ {m : ℕ} (a : Anisotropy m) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hper : Periodic h (period m))
    (hconv : ∀ θ, 0 ≤ h θ + deriv (deriv h) θ) :
    anisotropicLength m a (supportCurve h) = ∫ θ in (0 : ℝ)..period m, a.φ θ * h θ := by
  rw [anisotropicLength_supportCurve a hh hconv,
    integral_mul_add_second_deriv a.smooth hh a.periodic hper]; rfl

lemma signedArea_supportCurve {m : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hconv : ∀ θ, 0 ≤ h θ + deriv (deriv h) θ) :
    signedArea m (supportCurve h) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, h θ * (h θ + deriv (deriv h) θ) := by
  rw [signedArea_def]
  have heq : (fun θ ↦ inner ℝ (supportCurve h θ) (innerNormal θ) * ‖deriv (supportCurve h) θ‖) =
      fun θ ↦ -(h θ * (h θ + deriv (deriv h) θ)) := funext fun θ ↦ by
    rw [inner_supportCurve_innerNormal, (hasDerivAt_supportCurve hh θ).deriv, norm_smul,
      Real.norm_of_nonneg (hconv θ), norm_unitTangent, mul_one]; ring
  rw [heq, intervalIntegral.integral_neg]; ring

lemma signedArea_supportCurve_eq {m : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h (period m)) (hconv : ∀ θ, 0 ≤ h θ + deriv (deriv h) θ) :
    signedArea m (supportCurve h) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, ((h θ) ^ 2 - (deriv h θ) ^ 2) := by
  rw [signedArea_supportCurve hh hconv, integral_mul_add_second_deriv_self hh hper]

/-- Curvature speed `v₀(θ) = (φ(θ) / (h(θ) + h''(θ)))^α`. -/
@[expose] def supportCurvatureSpeed {m : ℕ} (a : Anisotropy m) (α : ℝ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (a.φ θ / (h θ + deriv (deriv h) θ)) ^ α

theorem supportCurvatureSpeed_def {m : ℕ} (a : Anisotropy m) (α : ℝ) (h : ℝ → ℝ) :
    supportCurvatureSpeed a α h = fun θ ↦ (a.φ θ / (h θ + deriv (deriv h) θ)) ^ α := rfl

@[simp] theorem supportCurvatureSpeed_apply {m : ℕ} (a : Anisotropy m) (α : ℝ)
    (h : ℝ → ℝ) (θ : ℝ) :
    supportCurvatureSpeed a α h θ = (a.φ θ / (h θ + deriv (deriv h) θ)) ^ α := rfl

lemma supportCurvatureSpeed_pos {m : ℕ} (a : Anisotropy m) (α : ℝ) {h : ℝ → ℝ}
    (hconv : ∀ θ, 0 < h θ + deriv (deriv h) θ) (θ : ℝ) :
    0 < supportCurvatureSpeed a α h θ :=
  Real.rpow_pos_of_pos (div_pos (a.φ_pos θ) (hconv θ)) α

lemma supportCurvatureSpeed_periodic {m : ℕ} (a : Anisotropy m) (α : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hper : Periodic h (period m)) :
    Periodic (supportCurvatureSpeed a α h) (period m) := by
  have hd2 := periodic_deriv ((contDiff_deriv hh).differentiable (by simp))
    (periodic_deriv (hh.differentiable (by simp)) hper)
  exact fun θ ↦ by simp only [supportCurvatureSpeed_apply, a.φ_periodic θ, hper θ, hd2 θ]

lemma supportCurvatureSpeed_smooth {m : ℕ} (a : Anisotropy m) (α : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hconv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    ContDiff ℝ ∞ (supportCurvatureSpeed a α h) := by
  have hdiv := a.φ_smooth.div (hh.add (contDiff_deriv (contDiff_deriv hh))) (fun θ ↦ (hconv θ).ne')
  rw [supportCurvatureSpeed_def]
  exact hdiv.rpow_const_of_ne (fun θ ↦ (div_pos (a.φ_pos θ) (hconv θ)).ne')

lemma deriv_supportCurve_eq_speed {m : ℕ} (a : Anisotropy m) {α : ℝ} (hα : α ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hconv : ∀ θ, 0 < h θ + deriv (deriv h) θ) (θ : ℝ) :
    deriv (supportCurve h) θ =
      (a.φ θ / (supportCurvatureSpeed a α h θ) ^ (1 / α)) • unitTangent θ := by
  rw [(hasDerivAt_supportCurve hh θ).deriv]
  have hq : 0 < a.φ θ / (h θ + deriv (deriv h) θ) := div_pos (a.φ_pos θ) (hconv θ)
  have hφ : a.φ θ ≠ 0 := (a.φ_pos θ).ne'
  rw [supportCurvatureSpeed_apply, ← Real.rpow_mul hq.le, mul_one_div_cancel hα,
    Real.rpow_one, div_div_cancel₀ hφ]

lemma angleLength_supportCurvatureSpeed {m : ℕ} (a : Anisotropy m) {α : ℝ} (hα : α ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hconv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    angleLength m a α (supportCurvatureSpeed a α h) = curveLength m (supportCurve h) :=
  angleLength_eq_curveLength (supportCurvatureSpeed_pos a α hconv)
    (deriv_supportCurve_eq_speed a hα hh hconv)

lemma angleAnisotropicLength_supportCurvatureSpeed {m : ℕ} (a : Anisotropy m) {α : ℝ}
    (hα : α ≠ 0) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hconv : ∀ θ, 0 < h θ + deriv (deriv h) θ) :
    angleAnisotropicLength m a α (supportCurvatureSpeed a α h) =
      anisotropicLength m a (supportCurve h) :=
  angleAnisotropicLength_eq_anisotropicLength (supportCurvatureSpeed_pos a α hconv)
    (deriv_supportCurve_eq_speed a hα hh hconv)

/-! ### Explicit perturbation family near `∂W_σ` -/

private lemma period_div_nat {m : ℕ} (hm : 0 < m) : period m / (m : ℝ) = 2 * Real.pi := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; rw [period_def]; field_simp [hm']

private lemma hasDerivAt_sin_div (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (x / (m : ℝ))) (Real.cos (θ / (m : ℝ)) / (m : ℝ)) θ := by
  have h := (Real.hasDerivAt_sin (θ / (m : ℝ))).comp θ ((hasDerivAt_id θ).div_const (m : ℝ))
  change HasDerivAt (fun x ↦ Real.sin (x / (m : ℝ))) _ θ at h; convert h using 1; ring

private lemma hasDerivAt_cos_div (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (x / (m : ℝ))) (-(Real.sin (θ / (m : ℝ)) / (m : ℝ))) θ := by
  have h := (Real.hasDerivAt_cos (θ / (m : ℝ))).comp θ ((hasDerivAt_id θ).div_const (m : ℝ))
  change HasDerivAt (fun x ↦ Real.cos (x / (m : ℝ))) _ θ at h; convert h using 1; ring

private lemma integral_comp_div_period {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..period m, f (θ / (m : ℝ))) = (m : ℝ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x := by
  rw [intervalIntegral.integral_comp_div f (Nat.cast_ne_zero.mpr hm.ne'), zero_div,
    period_div_nat hm, smul_eq_mul]

/-- Weighted mean `c₀:= (∫_0^{2mπ} φ(θ) cos(θ / m) dθ) / K_σ`. -/
@[expose] def wulffPerturbMean {m : ℕ} (a : Anisotropy m) : ℝ :=
  (∫ θ in (0 : ℝ)..period m, a.φ θ * Real.cos (θ / (m : ℝ))) / a.totalAnisotropicCurvature

theorem wulffPerturbMean_def {m : ℕ} (a : Anisotropy m) :
    wulffPerturbMean a = (∫ θ in (0 : ℝ)..period m, a.φ θ * Real.cos (θ / (m : ℝ))) /
      a.totalAnisotropicCurvature := rfl

/-- Zero-weighted-mean perturbation `f(θ):= cos(θ / m) - c₀`. -/
@[expose] def wulffPerturbFn {m : ℕ} (a : Anisotropy m) (θ : ℝ) : ℝ :=
  Real.cos (θ / (m : ℝ)) - wulffPerturbMean a

theorem wulffPerturbFn_def {m : ℕ} (a : Anisotropy m) :
    wulffPerturbFn a = fun θ ↦ Real.cos (θ / (m : ℝ)) - wulffPerturbMean a := rfl

@[simp] theorem wulffPerturbFn_apply {m : ℕ} (a : Anisotropy m) (θ : ℝ) :
    wulffPerturbFn a θ = Real.cos (θ / (m : ℝ)) - wulffPerturbMean a := rfl

lemma wulffPerturbFn_smooth {m : ℕ} (a : Anisotropy m) : ContDiff ℝ ∞ (wulffPerturbFn a) := by
  rw [wulffPerturbFn_def]
  exact (Real.contDiff_cos.comp (contDiff_id.div_const (m : ℝ))).sub contDiff_const

lemma wulffPerturbFn_periodic {m : ℕ} (a : Anisotropy m) :
    Periodic (wulffPerturbFn a) (period m) := fun θ ↦ by
  simp only [wulffPerturbFn_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [period_def]
  · rw [add_div, period_div_nat hm, Real.cos_add_two_pi]

lemma deriv_wulffPerturbFn {m : ℕ} (a : Anisotropy m) (θ : ℝ) :
    deriv (wulffPerturbFn a) θ = -(Real.sin (θ / (m : ℝ)) / (m : ℝ)) :=
  ((hasDerivAt_cos_div m θ).sub_const (wulffPerturbMean a)).deriv

lemma deriv_deriv_wulffPerturbFn {m : ℕ} (a : Anisotropy m) (θ : ℝ) :
    deriv (deriv (wulffPerturbFn a)) θ = -(Real.cos (θ / (m : ℝ)) / (m : ℝ) ^ 2) := by
  rw [show deriv (wulffPerturbFn a) = fun x ↦ -(Real.sin (x / (m : ℝ)) / (m : ℝ)) from
    funext (deriv_wulffPerturbFn a)]
  have hd := ((hasDerivAt_sin_div m θ).div_const (m : ℝ)).neg
  change HasDerivAt (fun x ↦ -(Real.sin (x / (m : ℝ)) / (m : ℝ))) _ θ at hd
  rw [hd.deriv]; ring

lemma integral_φ_mul_wulffPerturbFn {m : ℕ} (hm : 0 < m) (a : Anisotropy m) :
    (∫ θ in (0 : ℝ)..period m, a.φ θ * wulffPerturbFn a θ) = 0 := by
  have hc : Continuous (fun θ : ℝ ↦ Real.cos (θ / (m : ℝ))) :=
    Real.continuous_cos.comp (continuous_id.div_const _)
  rw [show (fun θ ↦ a.φ θ * wulffPerturbFn a θ) =
        fun θ ↦ a.φ θ * Real.cos (θ / (m : ℝ)) - a.φ θ * wulffPerturbMean a from
      funext fun θ ↦ by simp only [wulffPerturbFn_apply]; ring,
    intervalIntegral.integral_sub (ii_mul a.φ_smooth.continuous hc)
      (ii_mul a.φ_smooth.continuous continuous_const),
    intervalIntegral.integral_mul_const, ← a.totalAnisotropicCurvature_def, wulffPerturbMean_def,
    mul_div_cancel₀ _ (a.totalAnisotropicCurvature_pos hm).ne', sub_self]

lemma integral_wulffPerturbFn_sq_sub_deriv_sq {m : ℕ} (hm : 0 < m) (a : Anisotropy m) :
    (∫ θ in (0 : ℝ)..period m, ((wulffPerturbFn a θ) ^ 2 - (deriv (wulffPerturbFn a) θ) ^ 2)) =
      (m : ℝ) * Real.pi * (1 - 1 / (m : ℝ) ^ 2) +
        2 * (m : ℝ) * Real.pi * (wulffPerturbMean a) ^ 2 := by
  have hc : Continuous (fun θ : ℝ ↦ Real.cos (θ / (m : ℝ))) :=
    Real.continuous_cos.comp (continuous_id.div_const _)
  have hs : Continuous (fun θ : ℝ ↦ Real.sin (θ / (m : ℝ))) :=
    Real.continuous_sin.comp (continuous_id.div_const _)
  have h1 := ii_sq (P := period m) hc
  have h2 := ii_cmul (P := period m) (2 * wulffPerturbMean a) hc
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ (wulffPerturbMean a) ^ 2) volume 0 (period m) :=
    continuous_const.intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun θ ↦ (1 / (m : ℝ) ^ 2) * Real.sin (θ / (m : ℝ)) ^ 2)
      volume 0 (period m) := (continuous_const.mul (hs.pow 2)).intervalIntegrable _ _
  have hcos0 : (∫ θ in (0 : ℝ)..period m, Real.cos (θ / (m : ℝ))) = 0 := by
    rw [integral_comp_div_period hm Real.cos, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_self, mul_zero]
  have hcos2 : (∫ θ in (0 : ℝ)..period m, Real.cos (θ / (m : ℝ)) ^ 2) = (m : ℝ) * Real.pi := by
    rw [integral_comp_div_period hm (fun x ↦ Real.cos x ^ 2), integral_cos_sq]; simp
  have hsin2 : (∫ θ in (0 : ℝ)..period m, Real.sin (θ / (m : ℝ)) ^ 2) = (m : ℝ) * Real.pi := by
    rw [integral_comp_div_period hm (fun x ↦ Real.sin x ^ 2), integral_sin_sq]; simp
  rw [show (fun θ ↦ (wulffPerturbFn a θ) ^ 2 - (deriv (wulffPerturbFn a) θ) ^ 2) = fun θ ↦
        (Real.cos (θ / (m : ℝ)) ^ 2 - 2 * wulffPerturbMean a * Real.cos (θ / (m : ℝ)) +
          (wulffPerturbMean a) ^ 2) - (1 / (m : ℝ) ^ 2) * Real.sin (θ / (m : ℝ)) ^ 2 from
      funext fun θ ↦ by rw [wulffPerturbFn_apply, deriv_wulffPerturbFn]; ring,
    intervalIntegral.integral_sub ((h1.sub h2).add h3) h4,
    intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, hcos2, hcos0, hsin2, period_def]
  ring

lemma integral_wulffPerturbFn_sq_sub_deriv_sq_pos {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m) :
    0 < ∫ θ in (0 : ℝ)..period m,
      ((wulffPerturbFn a θ) ^ 2 - (deriv (wulffPerturbFn a) θ) ^ 2) := by
  rw [integral_wulffPerturbFn_sq_sub_deriv_sq (by omega) a]
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : 0 < 1 - 1 / (m : ℝ) ^ 2 := by rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  linarith [show 0 < (m : ℝ) * Real.pi * (1 - 1 / (m : ℝ) ^ 2) by positivity,
    show 0 ≤ 2 * (m : ℝ) * Real.pi * (wulffPerturbMean a) ^ 2 by positivity]

/-- Perturbed support function `h_ε(θ) = σ(θ) + ε f(θ)`. -/
@[expose] def wulffPerturbSupport {m : ℕ} (a : Anisotropy m) (ε θ : ℝ) : ℝ :=
  a.σ θ + ε * wulffPerturbFn a θ

theorem wulffPerturbSupport_def {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    wulffPerturbSupport a ε = fun θ ↦ a.σ θ + ε * wulffPerturbFn a θ := rfl

theorem wulffPerturbSupport_apply {m : ℕ} (a : Anisotropy m) (ε θ : ℝ) :
    wulffPerturbSupport a ε θ = a.σ θ + ε * wulffPerturbFn a θ := rfl

lemma wulffPerturbSupport_smooth {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    ContDiff ℝ ∞ (wulffPerturbSupport a ε) := by
  rw [wulffPerturbSupport_def]; exact a.smooth.add (contDiff_const.mul (wulffPerturbFn_smooth a))

lemma wulffPerturbSupport_periodic {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    Periodic (wulffPerturbSupport a ε) (period m) := fun θ ↦ by
  simp only [wulffPerturbSupport_apply, a.periodic θ, wulffPerturbFn_periodic a θ]

private lemma wulffPerturbSupport_add_second_deriv {m : ℕ} (a : Anisotropy m) (ε θ : ℝ) :
    wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ =
      a.φ θ + ε * (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ) := by
  have h1 : deriv (wulffPerturbSupport a ε) =
      fun x ↦ deriv a.σ x + ε * deriv (wulffPerturbFn a) x := funext fun x ↦
    ((a.smooth.differentiable (by simp) x).hasDerivAt.add
      (((wulffPerturbFn_smooth a).differentiable (by simp) x).hasDerivAt.const_mul ε)).deriv
  have h2 : deriv (deriv (wulffPerturbSupport a ε)) θ =
      deriv (deriv a.σ) θ + ε * deriv (deriv (wulffPerturbFn a)) θ := by
    rw [h1]
    exact (((contDiff_deriv a.smooth).differentiable (by simp) θ).hasDerivAt.add
      (((contDiff_deriv (wulffPerturbFn_smooth a)).differentiable
        (by simp) θ).hasDerivAt.const_mul ε)).deriv
  rw [wulffPerturbSupport_apply, h2, a.φ_def]; ring

/-- Perturbed closed curve `X_ε = -h_ε N + h_ε' T` near `∂W_σ`. -/
@[expose] def wulffPerturbCurve {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) := supportCurve (wulffPerturbSupport a ε)

theorem wulffPerturbCurve_def {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    wulffPerturbCurve a ε = supportCurve (wulffPerturbSupport a ε) := rfl

theorem wulffPerturbCurve_apply {m : ℕ} (a : Anisotropy m) (ε θ : ℝ) :
    wulffPerturbCurve a ε θ = supportCurve (wulffPerturbSupport a ε) θ := rfl

lemma wulffPerturbCurve_smooth {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    ContDiff ℝ ∞ (wulffPerturbCurve a ε) := supportCurve_smooth (wulffPerturbSupport_smooth a ε)

lemma wulffPerturbCurve_periodic {m : ℕ} (a : Anisotropy m) (ε : ℝ) :
    Periodic (wulffPerturbCurve a ε) (period m) :=
  supportCurve_periodic ((wulffPerturbSupport_smooth a ε).differentiable (by simp))
    (wulffPerturbSupport_periodic a ε)

lemma wulffPerturbCurve_sub_wulffCurve {m : ℕ} (a : Anisotropy m) (ε θ : ℝ) :
    wulffPerturbCurve a ε θ - a.wulffCurve θ = ε • supportCurve (wulffPerturbFn a) θ := by
  have heq : wulffPerturbSupport a ε = a.σ + fun x ↦ ε * wulffPerturbFn a x := rfl
  rw [wulffPerturbCurve_apply, heq, supportCurve_add (a.smooth.differentiable (by simp))
      (((wulffPerturbFn_smooth a).differentiable (by simp)).const_mul ε),
    supportCurve_smul, supportCurve_wulff]; abel

/-! ### Convexity, length, area, and blow-up inequality for `X_ε` -/

lemma exists_wulffPerturb_strictConvex {m : ℕ} (hm : 0 < m) (a : Anisotropy m) :
    ∃ ε₀ > 0, ∀ ε, |ε| < ε₀ →
      ∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ := by
  obtain ⟨φ_min, _, hφ_min, hφ_b⟩ := a.exists_φ_bounds hm
  set M := 2 + |wulffPerturbMean a|
  refine ⟨φ_min / M, div_pos hφ_min (by positivity), fun ε hε θ ↦ ?_⟩
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hf_le : |wulffPerturbFn a θ| ≤ 1 + |wulffPerturbMean a| :=
    (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (θ / (m : ℝ))])
  have hf2_le : |deriv (deriv (wulffPerturbFn a)) θ| ≤ 1 := by
    rw [deriv_deriv_wulffPerturbFn, abs_neg, abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
    exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans (by nlinarith)) (by positivity)
  have hprod : |ε * (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ)| < φ_min := by
    rw [abs_mul]
    calc |ε| * |wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ|
        ≤ |ε| * M := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith))
            (abs_nonneg ε)
      _ < (φ_min / M) * M := mul_lt_mul_of_pos_right hε (by positivity)
      _ = φ_min := div_mul_cancel₀ _ (by positivity)
  rw [wulffPerturbSupport_add_second_deriv]; linarith [(abs_lt.mp hprod).1, (hφ_b θ).1]

lemma anisotropicLength_wulffPerturbCurve {m : ℕ} (hm : 0 < m) (a : Anisotropy m) {ε : ℝ}
    (hconv : ∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ) :
    anisotropicLength m a (wulffPerturbCurve a ε) = 2 * a.wulffArea := by
  rw [wulffPerturbCurve_def, anisotropicLength_supportCurve_eq_integral_φ a
    (wulffPerturbSupport_smooth a ε) (wulffPerturbSupport_periodic a ε) (fun θ ↦ (hconv θ).le),
    show (fun θ ↦ a.φ θ * wulffPerturbSupport a ε θ) =
        fun θ ↦ a.φ θ * a.σ θ + ε * (a.φ θ * wulffPerturbFn a θ) from
      funext fun θ ↦ by simp only [wulffPerturbSupport_apply]; ring,
    intervalIntegral.integral_add (ii_mul a.φ_smooth.continuous a.smooth.continuous)
      (ii_cmul (f := fun θ ↦ a.φ θ * wulffPerturbFn a θ) ε
        (a.φ_smooth.continuous.mul (wulffPerturbFn_smooth a).continuous)),
    intervalIntegral.integral_const_mul, integral_φ_mul_wulffPerturbFn hm a, mul_zero, add_zero,
    a.wulffArea_def,
    show (fun θ ↦ a.φ θ * a.σ θ) = fun θ ↦ a.σ θ * a.φ θ from funext fun _ ↦ mul_comm _ _]
  ring

lemma signedArea_wulffPerturbCurve {m : ℕ} (hm : 0 < m) (a : Anisotropy m) {ε : ℝ}
    (hconv : ∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ) :
    signedArea m (wulffPerturbCurve a ε) = a.wulffArea + (ε ^ 2 / 2) *
      ((m : ℝ) * Real.pi * (1 - 1 / (m : ℝ) ^ 2) +
        2 * (m : ℝ) * Real.pi * (wulffPerturbMean a) ^ 2) := by
  rw [wulffPerturbCurve_def, signedArea_supportCurve (wulffPerturbSupport_smooth a ε)
    (fun θ ↦ (hconv θ).le)]
  have hf := wulffPerturbFn_smooth a
  have hfs := (hf.add (contDiff_deriv (contDiff_deriv hf))).continuous
  have hlin_c : Continuous (fun θ ↦ a.φ θ * wulffPerturbFn a θ +
      a.σ θ * (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ)) :=
    (a.φ_smooth.continuous.mul hf.continuous).add (a.smooth.continuous.mul hfs)
  have hlin : (∫ θ in (0 : ℝ)..period m, (a.φ θ * wulffPerturbFn a θ +
      a.σ θ * (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ))) = 0 := by
    rw [intervalIntegral.integral_add (ii_mul a.φ_smooth.continuous hf.continuous)
      (ii_mul a.smooth.continuous hfs), integral_φ_mul_wulffPerturbFn hm a,
      integral_mul_add_second_deriv a.smooth hf a.periodic (wulffPerturbFn_periodic a)]
    simp_rw [← a.φ_def]
    rw [integral_φ_mul_wulffPerturbFn hm a, add_zero]
  have hquad : (∫ θ in (0 : ℝ)..period m,
      wulffPerturbFn a θ * (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ)) =
      (m : ℝ) * Real.pi * (1 - 1 / (m : ℝ) ^ 2) +
        2 * (m : ℝ) * Real.pi * (wulffPerturbMean a) ^ 2 := by
    rw [integral_mul_add_second_deriv_self hf (wulffPerturbFn_periodic a),
      integral_wulffPerturbFn_sq_sub_deriv_sq hm a]
  rw [show (fun θ ↦ wulffPerturbSupport a ε θ *
        (wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ)) =
      fun θ ↦ (a.σ θ * a.φ θ + ε * (a.φ θ * wulffPerturbFn a θ +
        a.σ θ * (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ))) +
        ε ^ 2 * (wulffPerturbFn a θ *
          (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ)) from
      funext fun θ ↦ by rw [wulffPerturbSupport_add_second_deriv, wulffPerturbSupport_apply]; ring,
    intervalIntegral.integral_add ((ii_mul a.smooth.continuous a.φ_smooth.continuous).add
        (ii_cmul ε hlin_c))
      (ii_cmul (f := fun θ ↦ wulffPerturbFn a θ *
          (wulffPerturbFn a θ + deriv (deriv (wulffPerturbFn a)) θ))
        (ε ^ 2) (hf.continuous.mul hfs)),
    intervalIntegral.integral_add (ii_mul a.smooth.continuous a.φ_smooth.continuous)
      (ii_cmul ε hlin_c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlin, hquad,
    show (∫ θ in (0 : ℝ)..period m, a.σ θ * a.φ θ) = 2 * a.wulffArea by rw [a.wulffArea_def]; ring]
  ring

/-- Strict anisoperimetric inequality `0 < L_σ(X_ε)^2 < 4 |W_σ| A(X_ε)` for the perturbed Wulff
curve `X_ε` when `m ≥ 2` and `ε ≠ 0`. -/
theorem wulffPerturbCurve_satisfies_blowup_ineq {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m)
    {ε : ℝ} (hε : ε ≠ 0)
    (hconv : ∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ) :
    0 < (anisotropicLength m a (wulffPerturbCurve a ε)) ^ 2 ∧
      (anisotropicLength m a (wulffPerturbCurve a ε)) ^ 2 <
        4 * a.wulffArea * signedArea m (wulffPerturbCurve a ε) := by
  have hm_pos : 0 < m := by omega
  have hB_pos : 0 < a.wulffArea := a.wulffArea_pos hm_pos
  have hI_pos : 0 < (m : ℝ) * Real.pi * (1 - 1 / (m : ℝ) ^ 2) +
      2 * (m : ℝ) * Real.pi * (wulffPerturbMean a) ^ 2 := by
    rw [← integral_wulffPerturbFn_sq_sub_deriv_sq hm_pos a]
    exact integral_wulffPerturbFn_sq_sub_deriv_sq_pos hm a
  rw [anisotropicLength_wulffPerturbCurve hm_pos a hconv,
    signedArea_wulffPerturbCurve hm_pos a hconv]
  refine ⟨by positivity, ?_⟩
  have hgt : a.wulffArea < a.wulffArea + (ε ^ 2 / 2) *
      ((m : ℝ) * Real.pi * (1 - 1 / (m : ℝ) ^ 2) +
        2 * (m : ℝ) * Real.pi * (wulffPerturbMean a) ^ 2) :=
    lt_add_of_pos_right _ (mul_pos (div_pos (sq_pos_of_ne_zero hε) two_pos) hI_pos)
  nlinarith

/-- Existence of `ε₀ > 0` such that `X_ε` is strictly locally convex and satisfies `0 < L_σ(X_ε)^2 <
4 |W_σ| A(X_ε)` for all `0 < |ε| < ε₀`. -/
theorem exists_wulffPerturbCurve_blowup {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m) :
    ∃ ε₀ > 0, ∀ ε, |ε| < ε₀ → ε ≠ 0 →
      (∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ) ∧
        0 < (anisotropicLength m a (wulffPerturbCurve a ε)) ^ 2 ∧
        (anisotropicLength m a (wulffPerturbCurve a ε)) ^ 2 <
          4 * a.wulffArea * signedArea m (wulffPerturbCurve a ε) := by
  obtain ⟨ε₀, hε₀, hconv⟩ := exists_wulffPerturb_strictConvex (by omega) a
  exact ⟨ε₀, hε₀, fun ε hε hnz ↦ ⟨hconv ε hε,
    wulffPerturbCurve_satisfies_blowup_ineq hm a hnz (hconv ε hε)⟩⟩

/-! ### Smooth `C^∞` convergence and perturbation persistence (`Remark 1.4`) -/

lemma iteratedDeriv_wulffPerturbCurve_sub {m : ℕ} (a : Anisotropy m) (ε : ℝ) (k : ℕ) (θ : ℝ) :
    iteratedDeriv k (fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ') θ =
      ε • iteratedDeriv k (supportCurve (wulffPerturbFn a)) θ := by
  rw [show (fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ') =
        ε • supportCurve (wulffPerturbFn a) from funext (wulffPerturbCurve_sub_wulffCurve a ε),
    iteratedDeriv_const_smul_field]

private lemma bound_support_wulffPerturbFn {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, ‖iteratedDeriv k (supportCurve (wulffPerturbFn a)) θ‖ ≤ C := by
  have hs := supportCurve_smooth (wulffPerturbFn_smooth a)
  exact periodic_bound_of_continuous hm (hs.continuous_iteratedDeriv k (by simp))
    (periodic_iteratedDeriv hs (supportCurve_periodic
      ((wulffPerturbFn_smooth a).differentiable (by simp)) (wulffPerturbFn_periodic a)) k)

/-- Uniform `C^k` convergence of `wulffPerturbCurve a ε` to `∂W_σ` as `ε → 0` for every derivative
order `k`. -/
theorem wulffPerturbCurve_tendsto_Cinfty {m : ℕ} (hm : 0 < m) (a : Anisotropy m) (k : ℕ) :
    ∀ δ > 0, ∃ η > 0, ∀ ε, |ε| < η → ∀ θ : ℝ,
      ‖iteratedDeriv k (fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ') θ‖ < δ := by
  obtain ⟨C, _, hC⟩ := bound_support_wulffPerturbFn hm a k
  refine fun δ hδ ↦ ⟨δ / (C + 1), div_pos hδ (by positivity), fun ε hε θ ↦ ?_⟩
  rw [iteratedDeriv_wulffPerturbCurve_sub, norm_smul, Real.norm_eq_abs]
  calc |ε| * ‖iteratedDeriv k (supportCurve (wulffPerturbFn a)) θ‖
      ≤ |ε| * (C + 1) := mul_le_mul_of_nonneg_left (by linarith [hC θ]) (abs_nonneg ε)
    _ < (δ / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hε (by positivity)
    _ = δ := div_mul_cancel₀ _ (by positivity)

/-- Supremum-norm `C^k` convergence `sup_θ ‖∂_θ^k (wulffPerturbCurve a ε θ - ∂W_σ(θ))‖ → 0` as `ε →
0`. -/
theorem tendsto_iSup_iteratedDeriv_wulffPerturbCurve {m : ℕ} (hm : 0 < m) (a : Anisotropy m)
    (k : ℕ) :
    Tendsto (fun ε ↦ ⨆ θ : ℝ,
        ‖iteratedDeriv k (fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ') θ‖)
      (𝓝 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := bound_support_wulffPerturbFn hm a k
  have ht : Continuous (fun ε : ℝ ↦ |ε| * C) := continuous_abs.mul continuous_const
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ht.continuousAt (x := (0 : ℝ))).tendsto)
    (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun ε ↦ ciSup_le fun θ ↦ ?_
  rw [iteratedDeriv_wulffPerturbCurve_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC θ) (abs_nonneg ε)

/-- Persistence of strict local convexity and `0 < L_σ^2 < 4 |W_σ| A` under small `C^2`
perturbations of a support function `h₀`. -/
theorem perturbation_persistence_of_support {m : ℕ} (hm : 0 < m) (a : Anisotropy m)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀) (hh₀_per : Periodic h₀ (period m))
    (hh₀_conv : ∀ θ, 0 < h₀ θ + deriv (deriv h₀) θ)
    (hh₀_ineq : 0 < anisotropicLength m a (supportCurve h₀) ^ 2 ∧
      anisotropicLength m a (supportCurve h₀) ^ 2 <
        4 * a.wulffArea * signedArea m (supportCurve h₀)) :
    ∃ η > 0, ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Periodic g (period m) →
      (∀ θ, |g θ| ≤ η ∧ |deriv g θ| ≤ η ∧ |deriv (deriv g) θ| ≤ η) →
      (∀ θ, 0 < (h₀ + g) θ + deriv (deriv (h₀ + g)) θ) ∧
        0 < anisotropicLength m a (supportCurve (h₀ + g)) ^ 2 ∧
        anisotropicLength m a (supportCurve (h₀ + g)) ^ 2 <
          4 * a.wulffArea * signedArea m (supportCurve (h₀ + g)) := by
  have hh₀_1 := contDiff_deriv hh₀; have hh₀_2 := contDiff_deriv hh₀_1
  have hper1 := periodic_deriv (hh₀.differentiable (by simp)) hh₀_per
  have hper2 := periodic_deriv (hh₀_1.differentiable (by simp)) hper1
  obtain ⟨θ_c, _, hmin_c⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (period_nonneg m)) (hh₀.continuous.add hh₀_2.continuous).continuousOn
  set δ₀ := h₀ θ_c + deriv (deriv h₀) θ_c
  have hconv_lb : ∀ θ, δ₀ ≤ h₀ θ + deriv (deriv h₀) θ := fun θ ↦ by
    have hcomb : Periodic (fun x ↦ h₀ x + deriv (deriv h₀) x) (period m) :=
      fun x ↦ by dsimp; rw [hh₀_per x, hper2 x]
    obtain ⟨y, hy, hy_eq⟩ := hcomb.exists_mem_Ico (period_pos hm) θ 0
    rw [zero_add] at hy; change δ₀ ≤ h₀ θ + deriv (deriv h₀) θ
    rw [hy_eq]; exact hmin_c (Ico_subset_Icc_self hy)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := periodic_bound_of_continuous hm hh₀.continuous hh₀_per
  obtain ⟨M₁, _, hM₁⟩ := periodic_bound_of_continuous hm hh₀_1.continuous hper1
  set M := max M₀ M₁; have hM_nn : 0 ≤ M := le_max_of_le_left hM₀_nn
  set L₀ := anisotropicLength m a (supportCurve h₀); set A₀ := signedArea m (supportCurve h₀)
  set B := a.wulffArea; set K := a.totalAnisotropicCurvature
  have hB_pos : 0 < B := a.wulffArea_pos hm
  have hK_pos : 0 < K := a.totalAnisotropicCurvature_pos hm
  have hL₀_pos : 0 < L₀ := by
    have hnn : 0 ≤ L₀ := by
      dsimp only [L₀]; rw [anisotropicLength_supportCurve a hh₀ (fun θ ↦ (hh₀_conv θ).le)]
      exact intervalIntegral.integral_nonneg (period_nonneg m) fun θ _ ↦
        mul_nonneg (a.pos θ).le (hh₀_conv θ).le
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hh₀_ineq; simp at hh₀_ineq
  set Δ := 4 * B * A₀ - L₀ ^ 2; have hΔ : 0 < Δ := sub_pos.mpr hh₀_ineq.2
  set C_gap := 4 * B * (period m * (2 * M + 1)) + K * (2 * L₀ + K)
  have hC_gap_pos : 0 < C_gap := by have hP := period_nonneg m; positivity
  set η := min (min (δ₀ / 4) 1) (min (L₀ / (2 * K)) (Δ / (2 * C_gap)))
  have hη_pos : 0 < η := lt_min (lt_min (div_pos (hh₀_conv θ_c) (by norm_num)) one_pos)
    (lt_min (div_pos hL₀_pos (mul_pos two_pos hK_pos)) (div_pos hΔ (mul_pos two_pos hC_gap_pos)))
  have hη_δ : η ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_one : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_L : η ≤ L₀ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_Δ : η ≤ Δ / (2 * C_gap) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη_pos, fun g hg hg_per hg_b ↦ ?_⟩
  have hg1 := contDiff_deriv hg; have hh_sum : ContDiff ℝ ∞ (h₀ + g) := hh₀.add hg
  have hp_sum : Periodic (h₀ + g) (period m) := hh₀_per.add hg_per
  have hh_sum1 := contDiff_deriv hh_sum
  have hd_sum : deriv (h₀ + g) = deriv h₀ + deriv g :=
    funext fun θ ↦ deriv_add (hh₀.differentiable (by simp) θ) (hg.differentiable (by simp) θ)
  have hconv : ∀ θ, 0 < (h₀ + g) θ + deriv (deriv (h₀ + g)) θ := fun θ ↦ by
    have hd2 : deriv (deriv (h₀ + g)) θ = deriv (deriv h₀) θ + deriv (deriv g) θ := by
      rw [hd_sum]
      exact deriv_add (hh₀_1.differentiable (by simp) θ) (hg1.differentiable (by simp) θ)
    rw [Pi.add_apply, hd2]
    linarith [hconv_lb θ, (abs_le.mp (hg_b θ).1).1, (abs_le.mp (hg_b θ).2.2).1]
  set L₁ := anisotropicLength m a (supportCurve (h₀ + g))
  set A₁ := signedArea m (supportCurve (h₀ + g))
  have hL_diff : |L₁ - L₀| ≤ K * η := by
    dsimp only [L₁, L₀]
    rw [anisotropicLength_supportCurve_eq_integral_φ a hh_sum hp_sum (fun θ ↦ (hconv θ).le),
      anisotropicLength_supportCurve_eq_integral_φ a hh₀ hh₀_per (fun θ ↦ (hh₀_conv θ).le),
      ← intervalIntegral.integral_sub (ii_mul a.φ_smooth.continuous hh_sum.continuous)
        (ii_mul a.φ_smooth.continuous hh₀.continuous),
      show (fun θ ↦ a.φ θ * (h₀ + g) θ - a.φ θ * h₀ θ) = fun θ ↦ a.φ θ * g θ from
        funext fun θ ↦ by simp only [Pi.add_apply]; ring]
    calc |∫ θ in (0 : ℝ)..period m, a.φ θ * g θ|
        ≤ ∫ θ in (0 : ℝ)..period m, |a.φ θ * g θ| :=
          intervalIntegral.abs_integral_le_integral_abs (period_nonneg m)
      _ ≤ ∫ θ in (0 : ℝ)..period m, a.φ θ * η := intervalIntegral.integral_mono_on (period_nonneg m)
          ((a.φ_smooth.continuous.mul hg.continuous).abs.intervalIntegrable _ _)
          (ii_mul a.φ_smooth.continuous continuous_const) fun θ _ ↦ by
            have hφ : 0 < a.φ θ := a.φ_pos θ
            rw [abs_mul, abs_of_pos hφ]; exact mul_le_mul_of_nonneg_left (hg_b θ).1 hφ.le
      _ = K * η := by rw [intervalIntegral.integral_mul_const, ← a.totalAnisotropicCurvature_def]
  have hL₁_pos : 0 < L₁ := by
    have hKη : K * η ≤ L₀ / 2 :=
      (mul_le_mul_of_nonneg_left hη_L hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
    linarith [(abs_le.mp hL_diff).1]
  have hL_sq_ub : L₁ ^ 2 - L₀ ^ 2 ≤ K * (2 * L₀ + K) * η := by
    rcases le_total L₀ L₁ with hle | hle
    · have h1 : L₁ - L₀ ≤ K * η := (abs_le.mp hL_diff).2
      have h2 : L₁ + L₀ ≤ 2 * L₀ + K := by linarith [mul_le_mul_of_nonneg_left hη_one hK_pos.le]
      calc L₁ ^ 2 - L₀ ^ 2 = (L₁ - L₀) * (L₁ + L₀) := by ring
        _ ≤ (K * η) * (2 * L₀ + K) :=
          mul_le_mul h1 h2 (add_pos hL₁_pos hL₀_pos).le (mul_pos hK_pos hη_pos).le
        _ = K * (2 * L₀ + K) * η := by ring
    · have hnonpos : L₁ ^ 2 - L₀ ^ 2 ≤ 0 := by nlinarith [hL₁_pos, hL₀_pos]
      exact hnonpos.trans (mul_nonneg (mul_nonneg hK_pos.le (by linarith)) hη_pos.le)
  have hA_diff : |A₁ - A₀| ≤ period m * (2 * M + 1) * η := by
    dsimp only [A₁, A₀]
    rw [signedArea_supportCurve_eq hh_sum hp_sum (fun θ ↦ (hconv θ).le),
      signedArea_supportCurve_eq hh₀ hh₀_per (fun θ ↦ (hh₀_conv θ).le), ← mul_sub,
      ← intervalIntegral.integral_sub
        (f := fun θ ↦ (h₀ + g) θ ^ 2 - deriv (h₀ + g) θ ^ 2)
        (g := fun θ ↦ h₀ θ ^ 2 - deriv h₀ θ ^ 2)
        ((ii_sq hh_sum.continuous).sub (ii_sq hh_sum1.continuous))
        ((ii_sq hh₀.continuous).sub (ii_sq hh₀_1.continuous))]
    set D : ℝ → ℝ := fun θ ↦ g θ * (2 * h₀ θ + g θ) - deriv g θ * (2 * deriv h₀ θ + deriv g θ)
    have heq : (fun θ ↦ ((h₀ + g) θ ^ 2 - deriv (h₀ + g) θ ^ 2) -
        (h₀ θ ^ 2 - deriv h₀ θ ^ 2)) = D :=
      funext fun θ ↦ by simp only [D, Pi.add_apply, hd_sum]; ring
    have hb : ∀ x y : ℝ, |x| ≤ M → |y| ≤ η → |y * (2 * x + y)| ≤ (2 * M + 1) * η := fun x y hx hy ↦
      by rw [abs_mul]; exact (mul_le_mul hy ((abs_add_le _ _).trans (by
          rw [abs_mul, Nat.abs_ofNat]; linarith [hy.trans hη_one])) (abs_nonneg _)
        hη_pos.le).trans_eq (mul_comm _ _)
    have hpt : ∀ θ, |D θ| ≤ 2 * (2 * M + 1) * η := fun θ ↦ (abs_sub _ _).trans (by
      linarith [hb _ _ ((Real.norm_eq_abs _ ▸ hM₀ θ).trans (le_max_left _ _)) (hg_b θ).1,
        hb _ _ ((Real.norm_eq_abs _ ▸ hM₁ θ).trans (le_max_right _ _)) (hg_b θ).2.1])
    have hD_cont : Continuous D :=
      (hg.continuous.mul ((continuous_const.mul hh₀.continuous).add hg.continuous)).sub
        (hg1.continuous.mul ((continuous_const.mul hh₀_1.continuous).add hg1.continuous))
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    calc (1 / 2 : ℝ) * |∫ θ in (0 : ℝ)..period m, D θ|
        ≤ (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, |D θ| := mul_le_mul_of_nonneg_left
            (intervalIntegral.abs_integral_le_integral_abs (period_nonneg m)) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∫ _ in (0 : ℝ)..period m, 2 * (2 * M + 1) * η :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (period_nonneg m)
            (hD_cont.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            fun θ _ ↦ hpt θ) (by positivity)
      _ = period m * (2 * M + 1) * η := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hCη : C_gap * η ≤ Δ / 2 :=
    (mul_le_mul_of_nonneg_left hη_Δ hC_gap_pos.le).trans_eq (by field_simp [hC_gap_pos.ne'])
  have hA_lb : A₀ - A₁ ≤ period m * (2 * M + 1) * η := by linarith [(abs_le.mp hA_diff).1]
  refine ⟨hconv, sq_pos_of_pos hL₁_pos, ?_⟩
  dsimp only [Δ, C_gap] at *; nlinarith

/-- Persistence under arbitrary small smooth `2mπ`-periodic perturbations around `X_ε`. -/
theorem wulffPerturb_perturbation_persistence {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m)
    {ε : ℝ} (hε : ε ≠ 0)
    (hconv : ∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ) :
    ∃ η > 0, ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Periodic g (period m) →
      (∀ θ, |g θ| ≤ η ∧ |deriv g θ| ≤ η ∧ |deriv (deriv g) θ| ≤ η) →
      (∀ θ, 0 < (wulffPerturbSupport a ε + g) θ + deriv (deriv (wulffPerturbSupport a ε + g)) θ) ∧
        0 < anisotropicLength m a (supportCurve (wulffPerturbSupport a ε + g)) ^ 2 ∧
        anisotropicLength m a (supportCurve (wulffPerturbSupport a ε + g)) ^ 2 <
          4 * a.wulffArea * signedArea m (supportCurve (wulffPerturbSupport a ε + g)) := by
  have hineq := wulffPerturbCurve_satisfies_blowup_ineq hm a hε hconv
  rw [wulffPerturbCurve_def] at hineq
  exact perturbation_persistence_of_support (by omega) a (wulffPerturbSupport_smooth a ε)
    (wulffPerturbSupport_periodic a ε) hconv hineq

private lemma exists_avoid_two_lines {a b c d r₀ : ℝ} (hr₀ : 0 < r₀) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ a + r * b ≠ 0 ∧ c + r * d ≠ 0 := by
  by_contra! hall
  have huniq : ∀ x y : ℝ, x ≠ y → a + x * b = 0 → a + y * b ≠ 0 := fun x y hxy hx hy ↦
    hxy (mul_right_cancel₀ hb (by linarith))
  have huniq' : ∀ x y : ℝ, x ≠ y → c + x * d = 0 → c + y * d ≠ 0 := fun x y hxy hx hy ↦
    hxy (mul_right_cancel₀ hd (by linarith))
  have h1 := hall r₀ hr₀ le_rfl; have h2 := hall (r₀ / 2) (by linarith) (by linarith)
  have h3 := hall (r₀ / 3) (by linarith) (by linarith)
  by_cases ha1 : a + r₀ * b = 0
  · exact huniq' (r₀ / 2) (r₀ / 3) (by linarith) (h2 (huniq _ _ (by linarith) ha1))
      (h3 (huniq _ _ (by linarith) ha1))
  · exact huniq (r₀ / 2) (r₀ / 3) (by linarith)
      (by_contra fun ha2 ↦ huniq' r₀ (r₀ / 2) (by linarith) (h1 ha1) (h2 ha2))
      (by_contra fun ha3 ↦ huniq' r₀ (r₀ / 3) (by linarith) (h1 ha1) (h3 ha3))

/-- Existence of non-symmetric smooth locally convex curves arbitrarily `C^k`-close to `∂W_σ`
satisfying `0 < L_σ^2 < 4 |W_σ| A`. -/
theorem exists_nonsymmetric_wulffPerturb_blowup {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h (period m) ∧
      (¬ Periodic h (2 * Real.pi)) ∧ (¬ ∀ θ, h (-θ) = h θ) ∧
      (∀ θ, 0 < h θ + deriv (deriv h) θ) ∧
      (∀ j ≤ k, ∀ θ,
        ‖iteratedDeriv j (fun θ' ↦ supportCurve h θ' - a.wulffCurve θ') θ‖ < δ) ∧
      0 < anisotropicLength m a (supportCurve h) ^ 2 ∧
      anisotropicLength m a (supportCurve h) ^ 2 <
        4 * a.wulffArea * signedArea m (supportCurve h) := by
  have hm_pos : 0 < m := by omega
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  obtain ⟨Cf, _, hCf⟩ := uniform_C_bound hm_pos (supportCurve_smooth (wulffPerturbFn_smooth a))
    (supportCurve_periodic ((wulffPerturbFn_smooth a).differentiable (by simp))
      (wulffPerturbFn_periodic a)) k
  obtain ⟨ε₀, hε₀, hconv₀⟩ := exists_wulffPerturb_strictConvex hm_pos a
  set ε := min ε₀ (δ / (2 * (Cf + 1))) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_min : ε < min ε₀ (δ / (2 * (Cf + 1))) := half_lt_self (lt_min hε₀ (by positivity))
  have hε_lt₀ : |ε| < ε₀ := (abs_of_pos hε_pos).symm ▸ hε_lt_min.trans_le (min_le_left _ _)
  have hε_lt_δ : |ε| < δ / (2 * (Cf + 1)) :=
    (abs_of_pos hε_pos).symm ▸ hε_lt_min.trans_le (min_le_right _ _)
  have hclose_ε : ∀ j ≤ k, ∀ θ : ℝ,
      ‖iteratedDeriv j (fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ') θ‖ < δ / 2 := by
    intro j hj θ; rw [iteratedDeriv_wulffPerturbCurve_sub, norm_smul, Real.norm_eq_abs]
    calc |ε| * ‖iteratedDeriv j (supportCurve (wulffPerturbFn a)) θ‖
        ≤ |ε| * Cf := mul_le_mul_of_nonneg_left (hCf j hj θ) (abs_nonneg ε)
      _ < (δ / (2 * (Cf + 1))) * (Cf + 1) := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
          hε_lt_δ (by linarith) (abs_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp [(by positivity : 0 < Cf + 1)]
  obtain ⟨η, hη_pos, hpers⟩ :=
    wulffPerturb_perturbation_persistence hm a hε_pos.ne' (hconv₀ ε hε_lt₀)
  set s : ℝ → ℝ := fun θ ↦ Real.sin (θ / (m : ℝ))
  have hs_smooth : ContDiff ℝ ∞ s := Real.contDiff_sin.comp (contDiff_id.div_const (m : ℝ))
  have hs_per : Periodic s (period m) := fun θ ↦ by
    dsimp only [s]; rw [add_div, period_div_nat hm_pos, Real.sin_add_two_pi]
  have hs_curve_smooth := supportCurve_smooth hs_smooth
  obtain ⟨Cs, hCs_nn, hCs⟩ := uniform_C_bound hm_pos hs_curve_smooth
    (supportCurve_periodic (hs_smooth.differentiable (by simp)) hs_per) k
  set θ_refl := (m : ℝ) * Real.pi / 2; set θ_rot := if m = 2 then Real.pi else 0
  have hsin_refl : s θ_refl - s (-θ_refl) ≠ 0 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'; dsimp only [s, θ_refl]
    rw [show ((m : ℝ) * Real.pi / 2) / (m : ℝ) = Real.pi / 2 by field_simp [hm'],
      show (-((m : ℝ) * Real.pi / 2)) / (m : ℝ) = -(Real.pi / 2) by field_simp [hm'],
      Real.sin_neg, Real.sin_pi_div_two]; norm_num
  have hsin_rot : s (θ_rot + 2 * Real.pi) - s θ_rot ≠ 0 := by
    dsimp only [s, θ_rot]; split_ifs with hm2
    · subst hm2; norm_num
      rw [show (Real.pi + 2 * Real.pi) / (2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]; norm_num
    · have hm3 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_le_of_ne hm (Ne.symm hm2)
      have hlt : 2 * Real.pi / (m : ℝ) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      rw [zero_add, zero_div, Real.sin_zero, sub_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt).ne'
  set h₀ := wulffPerturbSupport a ε
  obtain ⟨r, hr_pos, hr_le, hne_refl, hne_rot⟩ :=
    exists_avoid_two_lines (lt_min hη_pos (by positivity) : 0 < min η (δ / (4 * (Cs + 1))))
      hsin_refl hsin_rot (a := h₀ θ_refl - h₀ (-θ_refl)) (c := h₀ (θ_rot + 2 * Real.pi) - h₀ θ_rot)
  set g : ℝ → ℝ := fun θ ↦ r * s θ
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_const.mul hs_smooth
  have hg_per : Periodic g (period m) := fun θ ↦ by dsimp only [g]; rw [hs_per θ]
  have hr_η : r ≤ η := hr_le.trans (min_le_left _ _)
  have hg_b : ∀ θ, |g θ| ≤ η ∧ |deriv g θ| ≤ η ∧ |deriv (deriv g) θ| ≤ η := fun θ ↦ by
    have hds : deriv s = fun x ↦ Real.cos (x / (m : ℝ)) / (m : ℝ) :=
      funext fun x ↦ (hasDerivAt_sin_div m x).deriv
    have hd2s : deriv (deriv s) θ = -(Real.sin (θ / (m : ℝ)) / (m : ℝ) ^ 2) := by
      rw [hds]; exact ((hasDerivAt_cos_div m θ).div_const (m : ℝ)).deriv.trans (by ring)
    have hdg : deriv g = fun x ↦ r * deriv s x := funext fun _ ↦ deriv_const_mul_field r
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [g]; rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one _)).trans hr_η
    · rw [hdg, hds, abs_mul, abs_of_pos hr_pos, abs_div, abs_of_nonneg hm_nn]
      exact (mul_le_of_le_one_right hr_pos.le
        (div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hm_ge) hm_nn)).trans hr_η
    · rw [hdg, deriv_const_mul_field r, hd2s, abs_mul, abs_of_pos hr_pos, abs_neg, abs_div,
        abs_of_nonneg (sq_nonneg (m : ℝ))]
      exact (mul_le_of_le_one_right hr_pos.le (div_le_one_of_le₀
        ((Real.abs_sin_le_one _).trans (by nlinarith)) (sq_nonneg (m : ℝ)))).trans hr_η
  obtain ⟨hconv, hL_pos, hineq⟩ := hpers g hg_smooth hg_per hg_b
  refine ⟨h₀ + g, (wulffPerturbSupport_smooth a ε).add hg_smooth,
    (wulffPerturbSupport_periodic a ε).add hg_per,
    fun hper2 ↦ hne_rot (by have h := hper2 θ_rot; simp only [Pi.add_apply, g] at h; linarith),
    fun heven ↦ hne_refl (by have h := heven θ_refl; simp only [Pi.add_apply, g] at h; linarith),
    hconv, fun j hj θ ↦ ?_, hL_pos, hineq⟩
  have hd_split : (fun θ' ↦ supportCurve (h₀ + g) θ' - a.wulffCurve θ') =
      (fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ') + r • supportCurve s :=
    funext fun θ' ↦ by
      rw [supportCurve_add ((wulffPerturbSupport_smooth a ε).differentiable (by simp))
        (hg_smooth.differentiable (by simp)) θ', supportCurve_smul r s θ',
        ← wulffPerturbCurve_apply]
      simp only [Pi.add_apply, Pi.smul_apply]; abel
  rw [hd_split, iteratedDeriv_add (f := fun θ' ↦ wulffPerturbCurve a ε θ' - a.wulffCurve θ')
    (g := r • supportCurve s)
    (((wulffPerturbCurve_smooth a ε).sub a.wulffCurve_smooth).contDiffAt.of_le (by simp))
    ((contDiff_const.smul hs_curve_smooth : ContDiff ℝ ∞ (r • supportCurve s)).contDiffAt.of_le
      (by simp)),
    iteratedDeriv_const_smul_field]
  have hnorm2 : ‖r • iteratedDeriv j (supportCurve s) θ‖ < δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    calc r * ‖iteratedDeriv j (supportCurve s) θ‖
        ≤ r * Cs := mul_le_mul_of_nonneg_left (hCs j hj θ) hr_pos.le
      _ ≤ (δ / (4 * (Cs + 1))) * Cs :=
          mul_le_mul_of_nonneg_right (hr_le.trans (min_le_right _ _)) hCs_nn
      _ < (δ / (4 * (Cs + 1))) * (Cs + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = δ / 4 := by field_simp [(by positivity : 0 < Cs + 1)]
      _ < δ / 2 := by linarith
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hclose_ε j hj θ) hnorm2).trans_eq (add_halves δ))

end Papers.arxiv_2610_35064
end
