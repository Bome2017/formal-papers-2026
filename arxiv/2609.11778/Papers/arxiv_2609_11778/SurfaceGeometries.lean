module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_11778.AxisymmetricSurface

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Axisymmetric Benchmark Geometries

This module formalizes profile regularity (`IsSmoothAxisymmetricProfile`), equatorial reflection
symmetry (`IsEquatorialSymmetric`), and concrete intended-domain particle geometries (spheroids,
Type 1 and Type 2 prolate spheroids, spheres, and smooth capsules) in `EuclideanSpace ℝ (Fin 3)`
for Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`), proved under standard Lean axioms.

## Main declarations

* `IsSmoothAxisymmetricProfile`, `IsEquatorialSymmetric`, `not_isSmoothAxisymmetricProfile_zero`.
* `isSmoothAxisymmetricProfile_spheroid`, `axisymmetricSurfaceSet_spheroid`,
  `axisymmetricSolidSet_spheroid`, `isSmoothAxisymmetricProfile_type1Spheroid`,
  `isSmoothAxisymmetricProfile_type2Spheroid`: spheroid regularity and implicit loci.
* `isSmoothAxisymmetricProfile_sphere`, `axisymmetricSurfaceSet_sphere`,
  `axisymmetricSolidSet_sphere`, `axisymmetricJacobian_sphere`, `axisymmetricUnitNormal_sphere`.
* `tanhDivSelf`, `capsuleRadialScale`, `capsuleAxialScale`, `axisymmetricParam_capsule`,
  `isSmoothAxisymmetricProfile_capsule`, `isSmoothAxisymmetricProfile_benchmarkCapsule`.

## Source correspondence

* `\label{ss:tabulation}`, and Section 5.1 spheroid setups.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace Papers.arxiv_2609_11778

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-! ### Section 4: Profile Regularity and Concrete Intended-Domain Geometries -/

/-- Smooth non-degenerate axisymmetric profile condition: $a, c \in C^2(\mathbb{R})$,
$a(\vartheta) > 0$ and $c(\vartheta) > 0$ on $[0, \pi]$, and
$\tilde{a}'(\vartheta)^2 + \tilde{c}'(\vartheta)^2 \ne 0$ on $[0, \pi]$. -/
def IsSmoothAxisymmetricProfile (a c : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 a ∧ ContDiff ℝ 2 c ∧ (∀ ϑ ∈ Icc 0 Real.pi, 0 < a ϑ ∧ 0 < c ϑ) ∧
    (∀ ϑ ∈ Icc 0 Real.pi, deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2 ≠ 0)

theorem isSmoothAxisymmetricProfile_def (a c : ℝ → ℝ) :
    IsSmoothAxisymmetricProfile a c ↔ ContDiff ℝ 2 a ∧ ContDiff ℝ 2 c ∧
      (∀ ϑ ∈ Icc 0 Real.pi, 0 < a ϑ ∧ 0 < c ϑ) ∧
      (∀ ϑ ∈ Icc 0 Real.pi, deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2 ≠ 0) :=
  Iff.rfl
@[simp, grind =] theorem isSmoothAxisymmetricProfile_iff {a c : ℝ → ℝ} :
    IsSmoothAxisymmetricProfile a c ↔ ContDiff ℝ 2 a ∧ ContDiff ℝ 2 c ∧
      (∀ ϑ ∈ Icc 0 Real.pi, 0 < a ϑ ∧ 0 < c ϑ) ∧
      (∀ ϑ ∈ Icc 0 Real.pi, deriv (radialProfile a) ϑ ^ 2 + deriv (axialProfile c) ϑ ^ 2 ≠ 0) :=
  Iff.rfl

/-- Negative non-vacuity witness: $(0, 0)$ is not a smooth positive axisymmetric profile. -/
theorem not_isSmoothAxisymmetricProfile_zero : ¬ IsSmoothAxisymmetricProfile 0 0 := fun h ↦
  lt_irrefl (0 : ℝ) (h.2.2.1 0 ⟨le_rfl, Real.pi_pos.le⟩).1

/-- Equatorial reflection symmetry: $a(\pi - \vartheta) = a(\vartheta)$ and
$c(\pi - \vartheta) = c(\vartheta)$ for all $\vartheta \in \mathbb{R}$. -/
def IsEquatorialSymmetric (a c : ℝ → ℝ) : Prop :=
  ∀ ϑ : ℝ, a (Real.pi - ϑ) = a ϑ ∧ c (Real.pi - ϑ) = c ϑ

theorem isEquatorialSymmetric_def (a c : ℝ → ℝ) :
    IsEquatorialSymmetric a c ↔ ∀ ϑ : ℝ, a (Real.pi - ϑ) = a ϑ ∧ c (Real.pi - ϑ) = c ϑ := Iff.rfl
@[simp, grind =] theorem isEquatorialSymmetric_iff {a c : ℝ → ℝ} :
    IsEquatorialSymmetric a c ↔ ∀ ϑ : ℝ, a (Real.pi - ϑ) = a ϑ ∧ c (Real.pi - ϑ) = c ϑ := Iff.rfl

/-- Under `IsEquatorialSymmetric a c`, $\vartheta \mapsto \pi - \vartheta$ reflects
`axisymmetricParam` across $x_2 = 0$. -/
theorem IsEquatorialSymmetric.axisymmetricParam_pi_sub {a c : ℝ → ℝ}
    (hsym : IsEquatorialSymmetric a c) (ϑ φ : ℝ) :
    axisymmetricParam a c (Real.pi - ϑ) φ =
      !₂[axisymmetricParam a c ϑ φ 0, axisymmetricParam a c ϑ φ 1,
        -axisymmetricParam a c ϑ φ 2] := by
  rcases hsym ϑ with ⟨ha, hc⟩
  refine vec3_ext ?_ ?_ ?_ <;>
    simp [ha, hc, Real.sin_pi_sub, Real.cos_pi_sub]

/-! #### Spheroid and Benchmark Prolate Spheroids (Types 1 and 2) -/

/-- Constant positive semi-axes $(a_0, c_0)$ define a smooth axisymmetric spheroid profile. -/
theorem isSmoothAxisymmetricProfile_spheroid {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) :
    IsSmoothAxisymmetricProfile (fun _ ↦ a₀) (fun _ ↦ c₀) := by
  refine ⟨contDiff_const, contDiff_const, fun _ _ ↦ ⟨ha₀, hc₀⟩, fun ϑ _ h0 ↦ ?_⟩
  have hra : deriv (radialProfile fun _ ↦ a₀) ϑ = a₀ * Real.cos ϑ := by
    simpa using deriv_radialProfile (differentiableAt_const a₀)
  have hax : deriv (axialProfile fun _ ↦ c₀) ϑ = -c₀ * Real.sin ϑ := by
    simpa [neg_mul] using deriv_axialProfile (differentiableAt_const c₀)
  rw [hra, hax] at h0
  have h1 : a₀ * Real.cos ϑ = 0 := by
    nlinarith [sq_nonneg (a₀ * Real.cos ϑ), sq_nonneg (-c₀ * Real.sin ϑ)]
  have h2 : -c₀ * Real.sin ϑ = 0 := by
    nlinarith [sq_nonneg (a₀ * Real.cos ϑ), sq_nonneg (-c₀ * Real.sin ϑ)]
  have hcos : Real.cos ϑ = 0 := (mul_eq_zero.mp h1).resolve_left ha₀.ne'
  have hsin : Real.sin ϑ = 0 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hc₀.ne')
  have hcs := Real.sin_sq_add_cos_sq ϑ; rw [hsin, hcos] at hcs; linarith

/-- Every constant spheroid profile $(a_0, c_0)$ is equatorially symmetric. -/
theorem isEquatorialSymmetric_spheroid (a₀ c₀ : ℝ) :
    IsEquatorialSymmetric (fun _ ↦ a₀) (fun _ ↦ c₀) := fun _ ↦ ⟨rfl, rfl⟩

/-- Exact implicit surface locus of a spheroid with semi-axes $a_0 > 0$ and $c_0 > 0$. -/
theorem axisymmetricSurfaceSet_spheroid {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) :
    axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ c₀) =
      {x | (x 0 ^ 2 + x 1 ^ 2) / a₀ ^ 2 + x 2 ^ 2 / c₀ ^ 2 = 1} := by
  ext x; rw [mem_axisymmetricSurfaceSet_iff_exists_real]
  constructor
  · rintro ⟨ϑ, _, φ, rfl⟩
    rw [mem_ofPred_eq, axisymmetricParam_apply_zero, axisymmetricParam_apply_one,
      axisymmetricParam_apply_two]
    have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀.ne'
    have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀.ne'
    calc
      ((a₀ * Real.sin ϑ * Real.cos φ) ^ 2 + (a₀ * Real.sin ϑ * Real.sin φ) ^ 2) / a₀ ^ 2 +
          (c₀ * Real.cos ϑ) ^ 2 / c₀ ^ 2
        = a₀ ^ 2 * Real.sin ϑ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) / a₀ ^ 2 +
            c₀ ^ 2 * Real.cos ϑ ^ 2 / c₀ ^ 2 := by ring
      _ = 1 := by
        rw [Real.cos_sq_add_sin_sq, mul_one, mul_div_cancel_left₀ _ ha2,
          mul_div_cancel_left₀ _ hc2, Real.sin_sq_add_cos_sq]
  · intro hx; rw [mem_ofPred_eq] at hx
    have hz_sq : (x 2 / c₀) ^ 2 ≤ 1 := by
      have hnonneg : 0 ≤ (x 0 ^ 2 + x 1 ^ 2) / a₀ ^ 2 := by positivity
      rw [div_pow]; linarith
    let ϑ := Real.arccos (x 2 / c₀)
    have hcos : Real.cos ϑ = x 2 / c₀ := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hsin : a₀ * Real.sin ϑ = cylRadius x := by
      rw [Real.sin_arccos, cylRadius_def]
      have h1 : 1 - (x 2 / c₀) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / a₀ ^ 2 := by rw [div_pow]; linarith
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha₀.le, mul_div_cancel₀ _ ha₀.ne']
    refine ⟨ϑ, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, targetAzimuth x, vec3_ext ?_ ?_ ?_⟩
    · rw [axisymmetricParam_apply_zero, hsin, cylRadius_mul_cos_targetAzimuth]
    · rw [axisymmetricParam_apply_one, hsin, cylRadius_mul_sin_targetAzimuth]
    · rw [axisymmetricParam_apply_two, hcos, mul_div_cancel₀ _ hc₀.ne']

/-- Exact implicit closed solid region of a spheroid with semi-axes $a_0 > 0$ and $c_0 > 0$. -/
theorem axisymmetricSolidSet_spheroid {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) :
    axisymmetricSolidSet (fun _ ↦ a₀) (fun _ ↦ c₀) =
      {x | (x 0 ^ 2 + x 1 ^ 2) / a₀ ^ 2 + x 2 ^ 2 / c₀ ^ 2 ≤ 1} := by
  ext x; rw [mem_axisymmetricSolidSet_iff_exists_real]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, ϑ, _, φ, rfl⟩
    rw [mem_ofPred_eq]; dsimp
    have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀.ne'
    have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀.ne'
    have hs_sq : s ^ 2 ≤ 1 := by nlinarith
    calc
      ((s * (a₀ * Real.sin ϑ) * Real.cos φ) ^ 2 +
          (s * (a₀ * Real.sin ϑ) * Real.sin φ) ^ 2) / a₀ ^ 2 + (c₀ * Real.cos ϑ) ^ 2 / c₀ ^ 2
        = a₀ ^ 2 * (s ^ 2 * Real.sin ϑ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2)) / a₀ ^ 2 +
            c₀ ^ 2 * Real.cos ϑ ^ 2 / c₀ ^ 2 := by ring
      _ = s ^ 2 * Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one, mul_div_cancel_left₀ _ ha2,
          mul_div_cancel_left₀ _ hc2]
      _ ≤ 1 * Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2 := by gcongr
      _ = 1 := by rw [one_mul, Real.sin_sq_add_cos_sq]
  · intro hx; rw [mem_ofPred_eq] at hx
    have hz_sq : (x 2 / c₀) ^ 2 ≤ 1 := by
      have hnonneg : 0 ≤ (x 0 ^ 2 + x 1 ^ 2) / a₀ ^ 2 := by positivity
      rw [div_pow]; linarith
    let ϑ := Real.arccos (x 2 / c₀)
    have hϑ : ϑ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos : Real.cos ϑ = x 2 / c₀ := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hsin_nn : 0 ≤ Real.sin ϑ := Real.sin_nonneg_of_mem_Icc hϑ
    have hrad_le : cylRadius x ≤ a₀ * Real.sin ϑ := by
      have hsq : cylRadius x ^ 2 ≤ (a₀ * Real.sin ϑ) ^ 2 := by
        rw [cylRadius_sq, mul_pow, Real.sin_arccos, Real.sq_sqrt (by linarith), div_pow]
        have hmul := (div_le_iff₀ (sq_pos_of_pos ha₀)).mp
          (show (x 0 ^ 2 + x 1 ^ 2) / a₀ ^ 2 ≤ 1 - x 2 ^ 2 / c₀ ^ 2 by linarith)
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg ha₀.le hsin_nn)
    by_cases hsin0 : Real.sin ϑ = 0
    · rcases cylRadius_eq_zero_iff.mp
        (le_antisymm (by simpa [hsin0] using hrad_le) (cylRadius_nonneg x)) with ⟨hx0, hx1⟩
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ϑ, hϑ, 0, vec3_ext (by dsimp; simp [hx0])
        (by dsimp; simp [hx1]) ?_⟩
      dsimp; rw [hcos, mul_div_cancel₀ _ hc₀.ne']
    · have hsin_pos : 0 < a₀ * Real.sin ϑ := mul_pos ha₀ (lt_of_le_of_ne hsin_nn (Ne.symm hsin0))
      let s := cylRadius x / (a₀ * Real.sin ϑ)
      have hs : s ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (cylRadius_nonneg x) hsin_pos.le, (div_le_one hsin_pos).mpr hrad_le⟩
      have hs_mul : s * (a₀ * Real.sin ϑ) = cylRadius x := div_mul_cancel₀ _ hsin_pos.ne'
      refine ⟨s, hs, ϑ, hϑ, targetAzimuth x, vec3_ext ?_ ?_ ?_⟩
      · dsimp; rw [hs_mul, cylRadius_mul_cos_targetAzimuth]
      · dsimp; rw [hs_mul, cylRadius_mul_sin_targetAzimuth]
      · dsimp; rw [hcos, mul_div_cancel₀ _ hc₀.ne']

/-- Type 1 prolate spheroid ($a_0 = 1/20, c_0 = 1/10$) is a smooth axisymmetric profile. -/
theorem isSmoothAxisymmetricProfile_type1Spheroid :
    IsSmoothAxisymmetricProfile (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 10) :=
  isSmoothAxisymmetricProfile_spheroid (by positivity) (by positivity)

/-- Type 1 prolate spheroid ($a_0 = 1/20, c_0 = 1/10$) is equatorially symmetric. -/
theorem isEquatorialSymmetric_type1Spheroid :
    IsEquatorialSymmetric (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 10) := isEquatorialSymmetric_spheroid _ _

/-- Type 2 prolate spheroid ($a_0 = 1/10, c_0 = 1/2$) is a smooth axisymmetric profile. -/
theorem isSmoothAxisymmetricProfile_type2Spheroid :
    IsSmoothAxisymmetricProfile (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 2) :=
  isSmoothAxisymmetricProfile_spheroid (by positivity) (by positivity)

/-- Type 2 prolate spheroid ($a_0 = 1/10, c_0 = 1/2$) is equatorially symmetric. -/
theorem isEquatorialSymmetric_type2Spheroid :
    IsEquatorialSymmetric (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 2) := isEquatorialSymmetric_spheroid _ _

/-! #### Sphere -/

/-- Equal constant positive semi-axes $(a_0, a_0)$ define a smooth axisymmetric sphere profile. -/
theorem isSmoothAxisymmetricProfile_sphere {a₀ : ℝ} (ha₀ : 0 < a₀) :
    IsSmoothAxisymmetricProfile (fun _ ↦ a₀) (fun _ ↦ a₀) :=
  isSmoothAxisymmetricProfile_spheroid ha₀ ha₀

/-- Every sphere profile $(a_0, a_0)$ is equatorially symmetric. -/
theorem isEquatorialSymmetric_sphere (a₀ : ℝ) :
    IsEquatorialSymmetric (fun _ ↦ a₀) (fun _ ↦ a₀) := isEquatorialSymmetric_spheroid a₀ a₀

/-- For $a_0 > 0$, the sphere surface set equals `Metric.sphere 0 a₀`. -/
theorem axisymmetricSurfaceSet_sphere {a₀ : ℝ} (ha₀ : 0 < a₀) :
    axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ a₀) = Metric.sphere 0 a₀ := by
  rw [axisymmetricSurfaceSet_spheroid ha₀ ha₀, EuclideanSpace.sphere_zero_eq a₀ ha₀.le]
  ext x; simp only [mem_ofPred_eq, Fin.sum_univ_three]
  rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 ha₀.ne')]

/-- For $a_0 > 0$, the sphere solid set equals `Metric.closedBall 0 a₀`. -/
theorem axisymmetricSolidSet_sphere {a₀ : ℝ} (ha₀ : 0 < a₀) :
    axisymmetricSolidSet (fun _ ↦ a₀) (fun _ ↦ a₀) = Metric.closedBall 0 a₀ := by
  rw [axisymmetricSolidSet_spheroid ha₀ ha₀, EuclideanSpace.closedBall_zero_eq a₀ ha₀.le]
  ext x; simp only [mem_ofPred_eq, Fin.sum_univ_three]
  rw [← add_div, div_le_one (sq_pos_of_pos ha₀)]

/-- On $[0, \pi]$ for $a_0 \ge 0$, the sphere Jacobian equals $a_0^2 \sin\vartheta$. -/
theorem axisymmetricJacobian_sphere {a₀ ϑ : ℝ} (ha₀ : 0 ≤ a₀) (hϑ : ϑ ∈ Icc 0 Real.pi)
    (φ : ℝ) : axisymmetricJacobian (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ = a₀ ^ 2 * Real.sin ϑ := by
  rw [axisymmetricJacobian_eq_of_nonneg _ ha₀ hϑ φ]
  have hra : deriv (radialProfile fun _ ↦ a₀) ϑ = a₀ * Real.cos ϑ := by
    simpa using deriv_radialProfile (differentiableAt_const a₀)
  have hax : deriv (axialProfile fun _ ↦ a₀) ϑ = -a₀ * Real.sin ϑ := by
    simpa [neg_mul] using deriv_axialProfile (differentiableAt_const a₀)
  have hsq : (a₀ * Real.cos ϑ) ^ 2 + (-a₀ * Real.sin ϑ) ^ 2 = a₀ ^ 2 := by
    linear_combination a₀ ^ 2 * Real.cos_sq_add_sin_sq ϑ
  rw [hra, hax, hsq, Real.sqrt_sq ha₀]; ring

/-- On $(0, \pi)$ for $a_0 > 0$, the sphere outward unit normal equals
$a_0^{-1} \boldsymbol{\gamma}(\vartheta, \varphi)$. -/
theorem axisymmetricUnitNormal_sphere {a₀ ϑ : ℝ} (ha₀ : 0 < a₀) (hϑ : ϑ ∈ Ioo 0 Real.pi)
    (φ : ℝ) :
    axisymmetricUnitNormal (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ =
      a₀⁻¹ • axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ := by
  have hJ := axisymmetricJacobian_sphere ha₀.le (Ioo_subset_Icc_self hϑ) φ
  have hra : deriv (radialProfile fun _ ↦ a₀) ϑ = a₀ * Real.cos ϑ := by
    simpa using deriv_radialProfile (differentiableAt_const a₀)
  have hax : deriv (axialProfile fun _ ↦ a₀) ϑ = -a₀ * Real.sin ϑ := by
    simpa [neg_mul] using deriv_axialProfile (differentiableAt_const a₀)
  have hsin : Real.sin ϑ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hϑ.1 hϑ.2).ne'
  have ha0 : a₀ ≠ 0 := ha₀.ne'
  refine vec3_ext ?_ ?_ ?_
  · rw [axisymmetricUnitNormal_apply_zero, hJ, axisymmetricNormalVec_apply_zero,
      radialProfile_apply, hax, PiLp.smul_apply, smul_eq_mul, axisymmetricParam_apply_zero]
    field_simp
  · rw [axisymmetricUnitNormal_apply_one, hJ, axisymmetricNormalVec_apply_one,
      radialProfile_apply, hax, PiLp.smul_apply, smul_eq_mul, axisymmetricParam_apply_one]
    field_simp
  · rw [axisymmetricUnitNormal_apply_two, hJ, axisymmetricNormalVec_apply_two,
      radialProfile_apply, hra, PiLp.smul_apply, smul_eq_mul, axisymmetricParam_apply_two]
    field_simp

/-! #### Smooth Axisymmetric Capsule -/

private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]; have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq x; field_simp; linarith

/-- Smooth even positive extension $\int_0^1 \mathrm{sech}^2(s u)\,ds$ of $\tanh(u) / u$. -/
def tanhDivSelf (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (Real.cosh (s * u))⁻¹ ^ 2

theorem tanhDivSelf_def (u : ℝ) :
    tanhDivSelf u = ∫ s in (0 : ℝ)..1, (Real.cosh (s * u))⁻¹ ^ 2 := rfl
@[simp, grind =] theorem tanhDivSelf_zero : tanhDivSelf 0 = 1 := by simp [tanhDivSelf_def]
@[simp, grind =] theorem tanhDivSelf_neg (u : ℝ) : tanhDivSelf (-u) = tanhDivSelf u := by
  simp [tanhDivSelf_def, mul_neg, Real.cosh_neg]

/-- For $u \ne 0$, `tanhDivSelf u = Real.tanh u / u`. -/
theorem tanhDivSelf_eq_div {u : ℝ} (hu : u ≠ 0) : tanhDivSelf u = Real.tanh u / u := by
  rw [tanhDivSelf_def]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.tanh (t * u) / u) ((Real.cosh (s * u))⁻¹ ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have h2 : HasDerivAt (fun t ↦ Real.tanh (t * u)) (u * (Real.cosh (s * u))⁻¹ ^ 2) s := by
      simpa only [Function.comp_def, smul_eq_mul] using (hasDerivAt_tanh_real (s * u)).scomp s h1
    exact (h2.div_const u).congr_deriv (mul_div_cancel_left₀ _ hu)
  have hint : IntervalIntegrable (fun s ↦ (Real.cosh (s * u))⁻¹ ^ 2) volume 0 1 :=
    (((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).inv₀
      fun _ ↦ (Real.cosh_pos _).ne').pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

/-- Unconditional identity `tanhDivSelf u * u = Real.tanh u` for all $u \in \mathbb{R}$. -/
theorem tanhDivSelf_mul_self (u : ℝ) : tanhDivSelf u * u = Real.tanh u := by
  by_cases hu : u = 0; · simp [hu]
  · rw [tanhDivSelf_eq_div hu, div_mul_cancel₀ _ hu]

/-- Strict positivity `0 < tanhDivSelf u` for all $u \in \mathbb{R}$. -/
theorem tanhDivSelf_pos (u : ℝ) : 0 < tanhDivSelf u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [tanhDivSelf_eq_div hu.ne, Real.tanh_eq_sinh_div_cosh]
    exact div_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hu) (Real.cosh_pos u)) hu
  · simp
  · rw [tanhDivSelf_eq_div hu.ne', Real.tanh_eq_sinh_div_cosh]
    exact div_pos (div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)) hu

/-- `tanhDivSelf` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_tanhDivSelf : ContDiff ℝ 2 tanhDivSelf := by
  let g : ℝ → ℝ → ℝ := fun u s ↦ (Real.cosh (s * u))⁻¹ ^ 2
  have heq : tanhDivSelf = fun u ↦ ∫ s in Ioc (0 : ℝ) 1, g u s := by
    ext u; rw [tanhDivSelf_def, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  have htop : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ ∫ s in Ioc (0 : ℝ) 1, g u s) := by
    refine ContDiff.parametric_integral (f := g) (k := Icc (0 : ℝ) 1) (n := (⊤ : ℕ∞))
      isCompact_Icc Ioc_subset_Icc_self (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) ?_
    exact ((Real.contDiff_cosh.comp (contDiff_snd.mul contDiff_fst)).inv
      fun _ ↦ (Real.cosh_pos _).ne').pow 2
  exact htop.of_le (by simp)

/-- Radial scale function $a(\vartheta) = R\,\mathrm{tanhDivSelf}(C \sin\vartheta)$ for the smooth
axisymmetric capsule. -/
def capsuleRadialScale (R C ϑ : ℝ) : ℝ := R * tanhDivSelf (C * Real.sin ϑ)

theorem capsuleRadialScale_def (R C : ℝ) :
    capsuleRadialScale R C = fun ϑ ↦ R * tanhDivSelf (C * Real.sin ϑ) := rfl
@[simp, grind =] theorem capsuleRadialScale_apply (R C ϑ : ℝ) :
    capsuleRadialScale R C ϑ = R * tanhDivSelf (C * Real.sin ϑ) := rfl

/-- Axial scale function $c(\vartheta) = L / 2$ for the smooth axisymmetric capsule. -/
def capsuleAxialScale (L _ : ℝ) : ℝ := L / 2

theorem capsuleAxialScale_def (L : ℝ) : capsuleAxialScale L = fun _ ↦ L / 2 := rfl
@[simp, grind =] theorem capsuleAxialScale_apply (L ϑ : ℝ) : capsuleAxialScale L ϑ = L / 2 := rfl

/-- For $C \ne 0$, the capsule radial profile equals $(R / C) \tanh(C \sin\vartheta)$. -/
theorem radialProfile_capsuleRadialScale {R C : ℝ} (hC : C ≠ 0) (ϑ : ℝ) :
    radialProfile (capsuleRadialScale R C) ϑ = (R / C) * Real.tanh (C * Real.sin ϑ) := by
  calc
    radialProfile (capsuleRadialScale R C) ϑ
      = (R / C) * (tanhDivSelf (C * Real.sin ϑ) * (C * Real.sin ϑ)) := by
        simp only [radialProfile_apply, capsuleRadialScale_apply]; field_simp
    _ = (R / C) * Real.tanh (C * Real.sin ϑ) := by rw [tanhDivSelf_mul_self]

/-- For $C \ne 0$, `axisymmetricParam` of `(capsuleRadialScale R C, capsuleAxialScale L)` matches
$\bigl((R/C)\tanh(C\sin\vartheta)\cos\varphi,\, (R/C)\tanh(C\sin\vartheta)\sin\varphi,\,
(L/2)\cos\vartheta\bigr)$. -/
theorem axisymmetricParam_capsule {R L C : ℝ} (hC : C ≠ 0) (ϑ φ : ℝ) :
    axisymmetricParam (capsuleRadialScale R C) (capsuleAxialScale L) ϑ φ =
      !₂[(R / C) * Real.tanh (C * Real.sin ϑ) * Real.cos φ,
        (R / C) * Real.tanh (C * Real.sin ϑ) * Real.sin φ, (L / 2) * Real.cos ϑ] := by
  rw [axisymmetricParam_eq_profiles, radialProfile_capsuleRadialScale hC]; rfl

/-- For $R > 0$, $L > 0$, and $C > 0$, `(capsuleRadialScale R C, capsuleAxialScale L)` satisfies
`IsSmoothAxisymmetricProfile`. -/
theorem isSmoothAxisymmetricProfile_capsule {R L C : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C) :
    IsSmoothAxisymmetricProfile (capsuleRadialScale R C) (capsuleAxialScale L) := by
  refine ⟨contDiff_const.mul (contDiff_tanhDivSelf.comp (contDiff_const.mul Real.contDiff_sin)),
    contDiff_const, fun _ _ ↦ ⟨mul_pos hR (tanhDivSelf_pos _), half_pos hL⟩, fun ϑ _ h0 ↦ ?_⟩
  have hra : deriv (radialProfile (capsuleRadialScale R C)) ϑ =
      R * (Real.cosh (C * Real.sin ϑ))⁻¹ ^ 2 * Real.cos ϑ := by
    rw [funext (radialProfile_capsuleRadialScale hC.ne')]
    have htanh : HasDerivAt (fun t ↦ Real.tanh (C * Real.sin t))
        ((C * Real.cos ϑ) * (Real.cosh (C * Real.sin ϑ))⁻¹ ^ 2) ϑ := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (hasDerivAt_tanh_real (C * Real.sin ϑ)).scomp ϑ ((Real.hasDerivAt_sin ϑ).const_mul C)
    rw [(htanh.const_mul (R / C)).deriv]; have hC0 : C ≠ 0 := hC.ne'; field_simp
  have hax : deriv (axialProfile (capsuleAxialScale L)) ϑ = -(L / 2) * Real.sin ϑ := by
    rw [capsuleAxialScale_def]
    simpa [neg_mul] using deriv_axialProfile (differentiableAt_const (L / 2))
  rw [hra, hax] at h0
  have hpos : 0 < R * (Real.cosh (C * Real.sin ϑ))⁻¹ ^ 2 :=
    mul_pos hR (pow_pos (inv_pos.mpr (Real.cosh_pos _)) 2)
  have hsq1 : -(L / 2) * Real.sin ϑ = 0 := by
    nlinarith [sq_nonneg (R * (Real.cosh (C * Real.sin ϑ))⁻¹ ^ 2 * Real.cos ϑ),
      sq_nonneg (-(L / 2) * Real.sin ϑ)]
  have hsq2 : R * (Real.cosh (C * Real.sin ϑ))⁻¹ ^ 2 * Real.cos ϑ = 0 := by
    nlinarith [sq_nonneg (R * (Real.cosh (C * Real.sin ϑ))⁻¹ ^ 2 * Real.cos ϑ),
      sq_nonneg (-(L / 2) * Real.sin ϑ)]
  have hsin : Real.sin ϑ = 0 :=
    (mul_eq_zero.mp hsq1).resolve_left (neg_ne_zero.mpr (half_pos hL).ne')
  have hcos : Real.cos ϑ = 0 := (mul_eq_zero.mp hsq2).resolve_left hpos.ne'
  have hcs := Real.sin_sq_add_cos_sq ϑ; rw [hsin, hcos] at hcs; linarith

/-- The smooth axisymmetric capsule profile is equatorially symmetric. -/
theorem isEquatorialSymmetric_capsule (R L C : ℝ) :
    IsEquatorialSymmetric (capsuleRadialScale R C) (capsuleAxialScale L) := fun ϑ ↦ by
  simp [Real.sin_pi_sub]

/-- Benchmark capsule ($R = 1, L = 6, C = 3$) satisfies `IsSmoothAxisymmetricProfile`. -/
theorem isSmoothAxisymmetricProfile_benchmarkCapsule :
    IsSmoothAxisymmetricProfile (capsuleRadialScale 1 3) (capsuleAxialScale 6) :=
  isSmoothAxisymmetricProfile_capsule zero_lt_one (by linarith) (by linarith)

/-- Benchmark capsule ($R = 1, L = 6, C = 3$) is equatorially symmetric. -/
theorem isEquatorialSymmetric_benchmarkCapsule :
    IsEquatorialSymmetric (capsuleRadialScale 1 3) (capsuleAxialScale 6) :=
  isEquatorialSymmetric_capsule 1 6 3

end Papers.arxiv_2609_11778

end
