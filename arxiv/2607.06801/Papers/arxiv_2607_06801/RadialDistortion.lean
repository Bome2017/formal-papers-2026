module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Hana Dal Poz
   Kourimska, Arijit Ghosh, Mathijs Wintraecken, "Simplicial subdivision of simplices of
   arbitrary dimension in spaces of constant curvature with bounded quality", arXiv:2607.06801
   (v1), https://arxiv.org/abs/2607.06801v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2607_06801.RadialProjection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Volume and Metric Distortion Bounds of Radial Projection

This module formalizes Parts Two and Three of Lemma 2.6 (`eq:bounds_rho`, `eq:bounds_metric`) and
Corollary 2.7 (`eq:bounds_rho_inverse`) of Boissonnat, Dal Poz Kourimska, Ghosh, and Wintraecken
(arXiv:2607.06801v1): the closed-form determinant $\det(g_{ij})$ of the induced Riemannian metric
tensor, the volume distortion $\mathrm{VDis}(\rho)$ and inverse volume distortion
$\mathrm{VDis}(\rho^{-1})$ with their two-sided pointwise and integrated bounds, and the
quadratic line element $\sum_{i,j} g_{ij} v_i v_j$ and geodesic arc-length distortion bounds.

## Main declarations

* `det_radialMetricMatrix_pos_curv`, `det_radialMetricMatrix_neg_curv`: closed-form determinant
  $\det(g_{ij})$ for $\kappa > 0$ and $\kappa < 0$.
* `radialVolDistortion`, `radialInvVolDistortion`, `radialCapVolume`: volume distortion
  $\mathrm{VDis}(\rho)$, inverse volume distortion $\mathrm{VDis}(\rho^{-1})$, and Riemannian cap
  volume $\mathrm{vol}_C(\rho(A))$.
* `radialVolDistortion_bounds_pos_curv`, `radialVolDistortion_bounds_neg_curv`,
  `radialCapVolume_bounds_pos_curv`, `radialCapVolume_bounds_neg_curv`: two-sided volume
  distortion bounds (`eq:bounds_rho`).
* `radialInvVolDistortion_bounds_pos_curv`, `radialInvVolDistortion_bounds_neg_curv`,
  `radialCapVolume_inv_bounds_pos_curv`, `radialCapVolume_inv_bounds_neg_curv`: two-sided inverse
  volume distortion bounds (`eq:bounds_rho_inverse`).
* `radialLineElementSq`, `radialSegmentLength`, `radialLineElementSq_le_pos_curv`,
  `radialLineElementSq_le_neg_curv`, `radialSegmentLength_le_pos_curv`,
  `radialSegmentLength_le_neg_curv`: quadratic line element, geodesic segment arc length, and
  metric distortion bounds (`eq:bounds_metric`).

## Source correspondence

* `mainArXiv.tex`, Section 2, Lemma 2.6 (`eq:bounds_rho`, `eq:bounds_metric`) and Corollary 2.7
  (`eq:bounds_rho_inverse`), lines 330–441.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators Matrix
open Set MeasureTheory

namespace Papers.arxiv_2607_06801

/-! ### 1. Metric Determinant and Volume Distortion Bounds (Lemma 2.6 & Corollary 2.7) -/

private theorem dotProduct_self_euclideanSpace {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    (p.ofLp ⬝ᵥ p.ofLp) = ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private theorem det_scalar_sub_vecMulVec {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    (α • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec p.ofLp p.ofLp).det =
      α ^ d * (1 - α⁻¹ * ‖p‖ ^ 2) := by
  have hmat : α • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec p.ofLp p.ofLp =
      α • ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec (α⁻¹ • p.ofLp) p.ofLp) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hα]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, TauCeti.det_one_sub_vecMulVec]
  congr 1
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_self_euclideanSpace]

private theorem det_scalar_add_vecMulVec {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (p : EuclideanSpace ℝ (Fin d)) :
    (β • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec p.ofLp p.ofLp).det =
      β ^ d * (1 + β⁻¹ * ‖p‖ ^ 2) := by
  have hmat : β • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec p.ofLp p.ofLp =
      β • ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec ((-β⁻¹) • p.ofLp) p.ofLp) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hβ]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, TauCeti.det_one_sub_vecMulVec]
  congr 1
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_self_euclideanSpace]
  ring

/-- Closed-form determinant of the induced Riemannian metric tensor $(g_{ij})$ in positive
curvature $\kappa > 0$:
$$\det(g_{ij}) = \frac{1}{\kappa^d (\|p\|^2 + h^2)^d} \cdot \frac{h^2}{\|p\|^2 + h^2}.$$ -/
theorem det_radialMetricMatrix_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (p : EuclideanSpace ℝ (Fin d)) :
    (radialMetricMatrix κ h p).det =
      (1 / (κ ^ d * (‖p‖ ^ 2 + h ^ 2) ^ d)) * (h ^ 2 / (‖p‖ ^ 2 + h ^ 2)) := by
  rw [radialMetricMatrix_eq_pos hκ hh p, Matrix.det_smul, Fintype.card_fin]
  set S := ‖p‖ ^ 2 + h ^ 2 with hS_def
  have hS : 0 < S := by positivity
  have hS_ne : S ≠ 0 := ne_of_gt hS
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  rw [det_scalar_sub_vecMulVec hS_ne p]
  have hnorm : ‖p‖ ^ 2 = S - h ^ 2 := by rw [hS_def]; ring
  rw [hnorm]
  have h1 : 1 - S⁻¹ * (S - h ^ 2) = h ^ 2 / S := by
    field_simp [hS_ne]
    ring
  rw [h1]
  have hpow : (1 / (κ * S ^ 2)) ^ d * S ^ d = 1 / (κ ^ d * S ^ d) := by
    have h1' : (1 / (κ * S ^ 2)) * S = 1 / (κ * S) := by field_simp [hκ_ne, hS_ne]
    rw [← mul_pow, h1', one_div, one_div, inv_pow, mul_pow]
  calc (1 / (κ * S ^ 2)) ^ d * (S ^ d * (h ^ 2 / S))
      = ((1 / (κ * S ^ 2)) ^ d * S ^ d) * (h ^ 2 / S) := by ring
    _ = (1 / (κ ^ d * S ^ d)) * (h ^ 2 / S) := by rw [hpow]

/-- Closed-form determinant of the induced Riemannian metric tensor $(g_{ij})$ in negative
curvature $\kappa < 0$:
$$\det(g_{ij}) = \frac{1}{|\kappa|^d (-\|p\|^2 + h^2)^d} \cdot \frac{h^2}{-\|p\|^2 + h^2}.$$ -/
theorem det_radialMetricMatrix_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    (radialMetricMatrix κ h p).det =
      (1 / (|κ| ^ d * (-‖p‖ ^ 2 + h ^ 2) ^ d)) * (h ^ 2 / (-‖p‖ ^ 2 + h ^ 2)) := by
  rw [radialMetricMatrix_eq_neg hκ hp, Matrix.det_smul, Fintype.card_fin]
  have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hS_pos : 0 < h ^ 2 - ‖p‖ ^ 2 := by
    have : 0 < 1 / |κ| := by positivity
    linarith [hb.1]
  have hS_ne : h ^ 2 - ‖p‖ ^ 2 ≠ 0 := ne_of_gt hS_pos
  have hκ_ne : |κ| ≠ 0 := ne_of_gt hκpos
  rw [det_scalar_add_vecMulVec hS_ne p]
  set S := -‖p‖ ^ 2 + h ^ 2 with hS_def
  have hSS : h ^ 2 - ‖p‖ ^ 2 = S := by rw [hS_def]; ring
  rw [hSS] at hS_ne ⊢
  have hnorm : ‖p‖ ^ 2 = h ^ 2 - S := by rw [hS_def]; ring
  rw [hnorm]
  have h1 : 1 + S⁻¹ * (h ^ 2 - S) = h ^ 2 / S := by
    field_simp [hS_ne]
    ring
  rw [h1]
  have hpow : (1 / (|κ| * S ^ 2)) ^ d * S ^ d = 1 / (|κ| ^ d * S ^ d) := by
    have h1' : (1 / (|κ| * S ^ 2)) * S = 1 / (|κ| * S) := by field_simp [hκ_ne, hS_ne]
    rw [← mul_pow, h1', one_div, one_div, inv_pow, mul_pow]
  calc (1 / (|κ| * S ^ 2)) ^ d * (S ^ d * (h ^ 2 / S))
      = ((1 / (|κ| * S ^ 2)) ^ d * S ^ d) * (h ^ 2 / S) := by ring
    _ = (1 / (|κ| ^ d * S ^ d)) * (h ^ 2 / S) := by rw [hpow]

/-- The volume distortion $\mathrm{VDis}(\rho)(p) = \sqrt{\det(g_{ij}(p))}$ of the radial
projection $\rho : D \to C$. -/
noncomputable def radialVolDistortion {d : ℕ} (κ h : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (radialMetricMatrix κ h p).det

theorem radialVolDistortion_def {d : ℕ} (κ h : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    radialVolDistortion κ h p = Real.sqrt (radialMetricMatrix κ h p).det := by rfl

/-- The volume distortion $\mathrm{VDis}(\rho^{-1})(y) = \mathrm{VDis}(\rho)(\rho^{-1}(y))^{-1}$
of the inverse radial projection $\rho^{-1} : C \to D$. -/
noncomputable def radialInvVolDistortion {d : ℕ} (κ h : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (radialVolDistortion κ h (radialProjInv h y))⁻¹

theorem radialInvVolDistortion_def {d : ℕ} (κ h : ℝ)
    (y : EuclideanSpace ℝ (Fin d) × ℝ) :
    radialInvVolDistortion κ h y = (radialVolDistortion κ h (radialProjInv h y))⁻¹ := by rfl

theorem radialInvVolDistortion_radialProj {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    radialInvVolDistortion κ h (radialProj κ h p) = (radialVolDistortion κ h p)⁻¹ := by
  rw [radialInvVolDistortion_def, radialProjInv_radialProj hadm hp]

/-- Two-sided pointwise volume distortion bounds (`eq:bounds_rho`) in positive curvature
$\kappa > 0$:
$$\sqrt{\kappa} h \le \mathrm{VDis}(\rho)(p) \le \frac{1}{(\sqrt{\kappa} h)^d}.$$ -/
theorem radialVolDistortion_bounds_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    Real.sqrt κ * h ≤ radialVolDistortion κ h p ∧
      radialVolDistortion κ h p ≤ 1 / (Real.sqrt κ * h) ^ d := by
  rw [radialVolDistortion_def, det_radialMetricMatrix_pos_curv hκ hh p]
  have hb := norm_sq_add_sq_bounds_of_mem_projDiscCoord_pos hκ hp
  set S := ‖p‖ ^ 2 + h ^ 2 with hS_def
  have hS : 0 < S := by positivity
  have hκS_pos : 0 < κ * S := mul_pos hκ hS
  have hκS_le : κ * S ≤ 1 := by
    calc κ * S ≤ κ * (1 / κ) := mul_le_mul_of_nonneg_left hb.2 (le_of_lt hκ)
      _ = 1 := mul_one_div_cancel (ne_of_gt hκ)
  have hκh_le : κ * h ^ 2 ≤ κ * S := mul_le_mul_of_nonneg_left hb.1 (le_of_lt hκ)
  have hκh_pos : 0 < κ * h ^ 2 := by positivity
  have hdet_lower : (Real.sqrt κ * h) ^ 2 ≤ (1 / (κ ^ d * S ^ d)) * (h ^ 2 / S) := by
    have hsq : (Real.sqrt κ * h) ^ 2 = κ * h ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hκ)]
    rw [hsq]
    have hpow_le : (κ * S) ^ d ≤ 1 := pow_le_one₀ (le_of_lt hκS_pos) hκS_le
    have hinv_ge : 1 ≤ 1 / (κ ^ d * S ^ d) := by
      rw [← mul_pow]
      exact one_le_one_div (pow_pos hκS_pos d) hpow_le
    have h2 : h ^ 2 / S = (κ * h ^ 2) / (κ * S) := by
      field_simp [ne_of_gt hκ, ne_of_gt hS]
    rw [h2]
    calc κ * h ^ 2 = 1 * ((κ * h ^ 2) / 1) := by ring
      _ ≤ (1 / (κ ^ d * S ^ d)) * ((κ * h ^ 2) / (κ * S)) := by gcongr
  have hdet_upper : (1 / (κ ^ d * S ^ d)) * (h ^ 2 / S) ≤
      (1 / (Real.sqrt κ * h) ^ d) ^ 2 := by
    have hsq : (1 / (Real.sqrt κ * h) ^ d) ^ 2 = 1 / (κ * h ^ 2) ^ d := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm d 2, pow_mul, mul_pow,
        Real.sq_sqrt (le_of_lt hκ)]
    rw [hsq]
    have hdiv_le : h ^ 2 / S ≤ 1 := (div_le_one hS).mpr hb.1
    have hpow_ge : (κ * h ^ 2) ^ d ≤ κ ^ d * S ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt hκh_pos) hκh_le d
    calc (1 / (κ ^ d * S ^ d)) * (h ^ 2 / S)
        ≤ (1 / (κ ^ d * S ^ d)) * 1 := by gcongr
      _ = 1 / (κ ^ d * S ^ d) := mul_one _
      _ ≤ 1 / (κ * h ^ 2) ^ d := one_div_le_one_div_of_le (pow_pos hκh_pos d) hpow_ge
  refine ⟨?_, ?_⟩
  · calc Real.sqrt κ * h = Real.sqrt ((Real.sqrt κ * h) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((1 / (κ ^ d * S ^ d)) * (h ^ 2 / S)) := Real.sqrt_le_sqrt hdet_lower
  · calc Real.sqrt ((1 / (κ ^ d * S ^ d)) * (h ^ 2 / S))
        ≤ Real.sqrt ((1 / (Real.sqrt κ * h) ^ d) ^ 2) := Real.sqrt_le_sqrt hdet_upper
      _ = 1 / (Real.sqrt κ * h) ^ d := Real.sqrt_sq (by positivity)

/-- Two-sided pointwise volume distortion bounds (`eq:bounds_rho`) in negative curvature
$\kappa < 0$:
$$\frac{1}{(\sqrt{|\kappa|} h)^d} \le \mathrm{VDis}(\rho)(p) \le \sqrt{|\kappa|} h.$$ -/
theorem radialVolDistortion_bounds_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h) :
    1 / (Real.sqrt |κ| * h) ^ d ≤ radialVolDistortion κ h p ∧
      radialVolDistortion κ h p ≤ Real.sqrt |κ| * h := by
  rw [radialVolDistortion_def, det_radialMetricMatrix_neg_curv hκ hp]
  have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  set S := -‖p‖ ^ 2 + h ^ 2 with hS_def
  have hb1 : 1 / |κ| ≤ S := by rw [hS_def]; linarith [hb.1]
  have hb2 : S ≤ h ^ 2 := by rw [hS_def]; linarith [hb.2]
  have hS : 0 < S := lt_of_lt_of_le (by positivity) hb1
  have hκS_ge : 1 ≤ |κ| * S := by
    calc 1 = |κ| * (1 / |κ|) := (mul_one_div_cancel (ne_of_gt hκpos)).symm
      _ ≤ |κ| * S := mul_le_mul_of_nonneg_left hb1 (le_of_lt hκpos)
  have hκS_le : |κ| * S ≤ |κ| * h ^ 2 := mul_le_mul_of_nonneg_left hb2 (le_of_lt hκpos)
  have hκS_pos : 0 < |κ| * S := mul_pos hκpos hS
  have hdet_lower : (1 / (Real.sqrt |κ| * h) ^ d) ^ 2 ≤
      (1 / (|κ| ^ d * S ^ d)) * (h ^ 2 / S) := by
    have hsq : (1 / (Real.sqrt |κ| * h) ^ d) ^ 2 = 1 / (|κ| * h ^ 2) ^ d := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm d 2, pow_mul, mul_pow,
        Real.sq_sqrt (le_of_lt hκpos)]
    rw [hsq]
    have hdiv_ge : 1 ≤ h ^ 2 / S := (one_le_div hS).mpr hb2
    have hpow_le : |κ| ^ d * S ^ d ≤ (|κ| * h ^ 2) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt hκS_pos) hκS_le d
    calc 1 / (|κ| * h ^ 2) ^ d
        ≤ 1 / (|κ| ^ d * S ^ d) := one_div_le_one_div_of_le (by positivity) hpow_le
      _ = (1 / (|κ| ^ d * S ^ d)) * 1 := (mul_one _).symm
      _ ≤ (1 / (|κ| ^ d * S ^ d)) * (h ^ 2 / S) := by gcongr
  have hdet_upper : (1 / (|κ| ^ d * S ^ d)) * (h ^ 2 / S) ≤
      (Real.sqrt |κ| * h) ^ 2 := by
    have hsq : (Real.sqrt |κ| * h) ^ 2 = |κ| * h ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hκpos)]
    rw [hsq]
    have hpow_ge : 1 ≤ (|κ| * S) ^ d := one_le_pow₀ hκS_ge
    have hinv_le : 1 / (|κ| ^ d * S ^ d) ≤ 1 := by
      rw [← mul_pow]
      exact div_le_one_of_le₀ hpow_ge (by positivity)
    have h2 : h ^ 2 / S = (|κ| * h ^ 2) / (|κ| * S) := by
      field_simp [ne_of_gt hκpos, ne_of_gt hS]
    rw [h2]
    calc (1 / (|κ| ^ d * S ^ d)) * ((|κ| * h ^ 2) / (|κ| * S))
        ≤ 1 * ((|κ| * h ^ 2) / 1) := by gcongr
      _ = |κ| * h ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · calc 1 / (Real.sqrt |κ| * h) ^ d
        = Real.sqrt ((1 / (Real.sqrt |κ| * h) ^ d) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((1 / (|κ| ^ d * S ^ d)) * (h ^ 2 / S)) := Real.sqrt_le_sqrt hdet_lower
  · calc Real.sqrt ((1 / (|κ| ^ d * S ^ d)) * (h ^ 2 / S))
        ≤ Real.sqrt ((Real.sqrt |κ| * h) ^ 2) := Real.sqrt_le_sqrt hdet_upper
      _ = Real.sqrt |κ| * h := Real.sqrt_sq (by positivity)

/-- Corollary 2.7 (`eq:bounds_rho_inverse`) in positive curvature $\kappa > 0$:
$$(\sqrt{\kappa} h)^d \le \mathrm{VDis}(\rho^{-1})(y) \le \frac{1}{\sqrt{\kappa} h}.$$ -/
theorem radialInvVolDistortion_bounds_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin d) × ℝ} (hy : y ∈ projCap d κ h) :
    (Real.sqrt κ * h) ^ d ≤ radialInvVolDistortion κ h y ∧
      radialInvVolDistortion κ h y ≤ 1 / (Real.sqrt κ * h) := by
  have hp := radialVolDistortion_bounds_pos_curv hκ hh
    (radialProjInv_mem_projDiscCoord_pos hκ hh hy)
  rw [radialInvVolDistortion_def]
  have hsqrtκh : 0 < Real.sqrt κ * h := mul_pos (Real.sqrt_pos.mpr hκ) hh
  have hv_pos : 0 < radialVolDistortion κ h (radialProjInv h y) :=
    lt_of_lt_of_le hsqrtκh hp.1
  refine ⟨?_, ?_⟩
  · have h1 := inv_anti₀ hv_pos hp.2
    simpa [one_div] using h1
  · have h1 := inv_anti₀ hsqrtκh hp.1
    simpa [one_div] using h1

/-- Corollary 2.7 (`eq:bounds_rho_inverse`) in negative curvature $\kappa < 0$:
$$\frac{1}{\sqrt{|\kappa|} h} \le \mathrm{VDis}(\rho^{-1})(y) \le (\sqrt{|\kappa|} h)^d.$$ -/
theorem radialInvVolDistortion_bounds_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {y : EuclideanSpace ℝ (Fin d) × ℝ} (hy : y ∈ projCap d κ h) :
    1 / (Real.sqrt |κ| * h) ≤ radialInvVolDistortion κ h y ∧
      radialInvVolDistortion κ h y ≤ (Real.sqrt |κ| * h) ^ d := by
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hp := radialVolDistortion_bounds_neg_curv hκ hh
    (radialProjInv_mem_projDiscCoord_neg hκ hh_pos hy)
  rw [radialInvVolDistortion_def]
  have hsqrtκh : 0 < Real.sqrt |κ| * h := mul_pos (Real.sqrt_pos.mpr hκpos) hh_pos
  have hv_pos : 0 < radialVolDistortion κ h (radialProjInv h y) :=
    lt_of_lt_of_le (by positivity) hp.1
  refine ⟨?_, ?_⟩
  · have h1 := inv_anti₀ hv_pos hp.2
    simpa [one_div] using h1
  · have h1 := inv_anti₀ (by positivity) hp.1
    simpa [one_div] using h1

/-- The Riemannian volume of the radial projection $\rho(A) \subseteq C$ of a subset
$A \subseteq D$, defined by integrating the volume element $\mathrm{VDis}(\rho)(p)\,dp$ over
$A$. -/
noncomputable def radialCapVolume {d : ℕ} (κ h : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ p in A, radialVolDistortion κ h p

theorem radialCapVolume_def {d : ℕ} (κ h : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    radialCapVolume κ h A = ∫ p in A, radialVolDistortion κ h p := by rfl

/-- Continuity of `radialVolDistortion κ h` on `projDiscCoord d κ h` under admissible curvature and
height. -/
theorem continuousOn_radialVolDistortion {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h)) :
    ContinuousOn (radialVolDistortion κ h) (projDiscCoord d κ h) := by
  rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, hh⟩
  · have heq : Set.EqOn (radialVolDistortion κ h)
        (fun p ↦ Real.sqrt ((1 / (κ ^ d * (‖p‖ ^ 2 + h ^ 2) ^ d)) *
          (h ^ 2 / (‖p‖ ^ 2 + h ^ 2)))) (projDiscCoord d κ h) := by
      intro p _
      rw [radialVolDistortion_def, det_radialMetricMatrix_pos_curv hκ hh p]
    refine ContinuousOn.congr ?_ heq
    fun_prop (disch := intro p _; positivity)
  · have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
    have heq : Set.EqOn (radialVolDistortion κ h)
        (fun p ↦ Real.sqrt ((1 / (|κ| ^ d * (-‖p‖ ^ 2 + h ^ 2) ^ d)) *
          (h ^ 2 / (-‖p‖ ^ 2 + h ^ 2)))) (projDiscCoord d κ h) := by
      intro p hp
      rw [radialVolDistortion_def, det_radialMetricMatrix_neg_curv hκ hp]
    refine ContinuousOn.congr ?_ heq
    have hS_pos : ∀ p ∈ projDiscCoord d κ h, 0 < -‖p‖ ^ 2 + h ^ 2 := by
      intro p hp
      have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
      have : 0 < 1 / |κ| := by positivity
      linarith [hb.1]
    fun_prop (disch := intro p hp; have := hS_pos p hp; positivity)

private theorem integrableOn_radialVolDistortion {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A ⊆ projDiscCoord d κ h) :
    IntegrableOn (radialVolDistortion κ h) A :=
  ((continuousOn_radialVolDistortion hadm).integrableOn_compact
    (isCompact_projDiscCoord d κ h)).mono_set hA

/-- Integrated two-sided volume distortion bounds (`eq:bounds_rho`) in positive curvature
$\kappa > 0$: for every measurable subset $A \subseteq D$,
$$\sqrt{\kappa} h \cdot \mathrm{vol}(A) \le \mathrm{vol}_C(\rho(A)) \le
  \frac{1}{(\sqrt{\kappa} h)^d} \cdot \mathrm{vol}(A).$$ -/
theorem radialCapVolume_bounds_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ projDiscCoord d κ h) :
    Real.sqrt κ * h * volume.real A ≤ radialCapVolume κ h A ∧
      radialCapVolume κ h A ≤ (1 / (Real.sqrt κ * h) ^ d) * volume.real A := by
  have hint := integrableOn_radialVolDistortion (Or.inl ⟨hκ, hh⟩) hA
  have hfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_projDiscCoord d κ h).measure_lt_top.ne (measure_mono hA)
  have hconst_int (c : ℝ) : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) A :=
    integrableOn_const (hs := hfin)
  rw [radialCapVolume_def]
  refine ⟨?_, ?_⟩
  · have hmono := setIntegral_mono_on (hconst_int (Real.sqrt κ * h)) hint hAm
      (fun p hp ↦ (radialVolDistortion_bounds_pos_curv hκ hh (hA hp)).1)
    simpa [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] using hmono
  · have hmono := setIntegral_mono_on hint (hconst_int (1 / (Real.sqrt κ * h) ^ d)) hAm
      (fun p hp ↦ (radialVolDistortion_bounds_pos_curv hκ hh (hA hp)).2)
    simpa [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] using hmono

/-- Integrated Corollary 2.7 (`eq:bounds_rho_inverse`) in positive curvature $\kappa > 0$:
$$(\sqrt{\kappa} h)^d \cdot \mathrm{vol}_C(\rho(A)) \le \mathrm{vol}(A) \le
  \frac{1}{\sqrt{\kappa} h} \cdot \mathrm{vol}_C(\rho(A)).$$ -/
theorem radialCapVolume_inv_bounds_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ projDiscCoord d κ h) :
    (Real.sqrt κ * h) ^ d * radialCapVolume κ h A ≤ volume.real A ∧
      volume.real A ≤ (1 / (Real.sqrt κ * h)) * radialCapVolume κ h A := by
  obtain ⟨hlo, hhi⟩ := radialCapVolume_bounds_pos_curv hκ hh hAm hA
  have hpos : 0 < Real.sqrt κ * h := mul_pos (Real.sqrt_pos.mpr hκ) hh
  have hpow_pos : 0 < (Real.sqrt κ * h) ^ d := pow_pos hpos d
  refine ⟨?_, ?_⟩
  · calc (Real.sqrt κ * h) ^ d * radialCapVolume κ h A
        ≤ (Real.sqrt κ * h) ^ d * ((1 / (Real.sqrt κ * h) ^ d) * volume.real A) :=
          mul_le_mul_of_nonneg_left hhi (le_of_lt hpow_pos)
      _ = volume.real A := by field_simp [ne_of_gt hpow_pos]
  · calc volume.real A
        = (1 / (Real.sqrt κ * h)) * (Real.sqrt κ * h * volume.real A) := by
          field_simp [ne_of_gt hpos]
      _ ≤ (1 / (Real.sqrt κ * h)) * radialCapVolume κ h A :=
          mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Integrated two-sided volume distortion bounds (`eq:bounds_rho`) in negative curvature
$\kappa < 0$: for every measurable subset $A \subseteq D$,
$$\frac{1}{(\sqrt{|\kappa|} h)^d} \cdot \mathrm{vol}(A) \le \mathrm{vol}_C(\rho(A)) \le
  \sqrt{|\kappa|} h \cdot \mathrm{vol}(A).$$ -/
theorem radialCapVolume_bounds_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ projDiscCoord d κ h) :
    (1 / (Real.sqrt |κ| * h) ^ d) * volume.real A ≤ radialCapVolume κ h A ∧
      radialCapVolume κ h A ≤ Real.sqrt |κ| * h * volume.real A := by
  have hint := integrableOn_radialVolDistortion (Or.inr ⟨hκ, hh⟩) hA
  have hfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_projDiscCoord d κ h).measure_lt_top.ne (measure_mono hA)
  have hconst_int (c : ℝ) : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) A :=
    integrableOn_const (hs := hfin)
  rw [radialCapVolume_def]
  refine ⟨?_, ?_⟩
  · have hmono := setIntegral_mono_on (hconst_int (1 / (Real.sqrt |κ| * h) ^ d)) hint hAm
      (fun p hp ↦ (radialVolDistortion_bounds_neg_curv hκ hh (hA hp)).1)
    simpa [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] using hmono
  · have hmono := setIntegral_mono_on hint (hconst_int (Real.sqrt |κ| * h)) hAm
      (fun p hp ↦ (radialVolDistortion_bounds_neg_curv hκ hh (hA hp)).2)
    simpa [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] using hmono

/-- Integrated Corollary 2.7 (`eq:bounds_rho_inverse`) in negative curvature $\kappa < 0$:
$$\frac{1}{\sqrt{|\kappa|} h} \cdot \mathrm{vol}_C(\rho(A)) \le \mathrm{vol}(A) \le
  (\sqrt{|\kappa|} h)^d \cdot \mathrm{vol}_C(\rho(A)).$$ -/
theorem radialCapVolume_inv_bounds_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hA : A ⊆ projDiscCoord d κ h) :
    (1 / (Real.sqrt |κ| * h)) * radialCapVolume κ h A ≤ volume.real A ∧
      volume.real A ≤ (Real.sqrt |κ| * h) ^ d * radialCapVolume κ h A := by
  obtain ⟨hlo, hhi⟩ := radialCapVolume_bounds_neg_curv hκ hh hAm hA
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hpos : 0 < Real.sqrt |κ| * h := mul_pos (Real.sqrt_pos.mpr hκpos) hh_pos
  have hpow_pos : 0 < (Real.sqrt |κ| * h) ^ d := pow_pos hpos d
  refine ⟨?_, ?_⟩
  · calc (1 / (Real.sqrt |κ| * h)) * radialCapVolume κ h A
        ≤ (1 / (Real.sqrt |κ| * h)) * (Real.sqrt |κ| * h * volume.real A) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = volume.real A := by field_simp [ne_of_gt hpos]
  · calc volume.real A
        = (Real.sqrt |κ| * h) ^ d * ((1 / (Real.sqrt |κ| * h) ^ d) * volume.real A) := by
          field_simp [ne_of_gt hpow_pos]
      _ ≤ (Real.sqrt |κ| * h) ^ d * radialCapVolume κ h A :=
          mul_le_mul_of_nonneg_left hlo (le_of_lt hpow_pos)

/-! ### 2. Line Element and Metric Distortion Bounds (Lemma 2.6, Equation `eq:bounds_metric`) -/

/-- The squared infinitesimal Riemannian line element $\sum_{i,j} g_{ij}(p) v_i v_j$ induced by
the radial projection at $p \in D$ in direction $v \in \mathbb{R}^d$. -/
noncomputable def radialLineElementSq {d : ℕ} (κ h : ℝ)
    (p v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, radialMetricMatrix κ h p i j * (v i * v j)

theorem radialLineElementSq_def {d : ℕ} (κ h : ℝ) (p v : EuclideanSpace ℝ (Fin d)) :
    radialLineElementSq κ h p v =
      ∑ i : Fin d, ∑ j : Fin d, radialMetricMatrix κ h p i j * (v i * v j) := by rfl

/-- Closed-form quadratic expression for `radialLineElementSq` in positive curvature $\kappa > 0$:
$$\sum_{i,j} g_{ij}(p) v_i v_j = \frac{1}{\kappa (\|p\|^2 + h^2)^2}
  \left((\|p\|^2 + h^2) \|v\|^2 - \langle p, v \rangle^2\right).$$ -/
theorem radialLineElementSq_eq_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (p v : EuclideanSpace ℝ (Fin d)) :
    radialLineElementSq κ h p v =
      (1 / (κ * (‖p‖ ^ 2 + h ^ 2) ^ 2)) *
        ((‖p‖ ^ 2 + h ^ 2) * ‖v‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2) := by
  rw [radialLineElementSq_def]
  simp_rw [radialMetricMatrix_apply_pos hκ hh p]
  have hinner : ∑ i : Fin d, ∑ j : Fin d,
      ((‖p‖ ^ 2 + h ^ 2) * (if i = j then (1 : ℝ) else 0) - p i * p j) * (v i * v j) =
      (‖p‖ ^ 2 + h ^ 2) * ‖v‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2 := by
    have hdiag : ∑ i : Fin d, ∑ j : Fin d,
        (‖p‖ ^ 2 + h ^ 2) * (if i = j then (1 : ℝ) else 0) * (v i * v j) =
        (‖p‖ ^ 2 + h ^ 2) * ‖v‖ ^ 2 := by
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← sq, ← dotProduct_self_euclideanSpace,
        dotProduct]
    have hrank : ∑ i : Fin d, ∑ j : Fin d, (p i * p j) * (v i * v j) = ⟪p, v⟫_ℝ ^ 2 := by
      have hpv : ⟪p, v⟫_ℝ = ∑ i : Fin d, p i * v i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hpv, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hdiag, hrank]
  calc ∑ i : Fin d, ∑ j : Fin d,
        (1 / (κ * (‖p‖ ^ 2 + h ^ 2) ^ 2)) *
          ((‖p‖ ^ 2 + h ^ 2) * (if i = j then 1 else 0) - p i * p j) * (v i * v j)
      = (1 / (κ * (‖p‖ ^ 2 + h ^ 2) ^ 2)) *
          ∑ i : Fin d, ∑ j : Fin d,
            ((‖p‖ ^ 2 + h ^ 2) * (if i = j then 1 else 0) - p i * p j) * (v i * v j) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = (1 / (κ * (‖p‖ ^ 2 + h ^ 2) ^ 2)) *
          ((‖p‖ ^ 2 + h ^ 2) * ‖v‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2) := by rw [hinner]

/-- Closed-form quadratic expression for `radialLineElementSq` in negative curvature $\kappa < 0$:
$$\sum_{i,j} g_{ij}(p) v_i v_j = \frac{1}{|\kappa| (h^2 - \|p\|^2)^2}
  \left((h^2 - \|p\|^2) \|v\|^2 + \langle p, v \rangle^2\right).$$ -/
theorem radialLineElementSq_eq_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h)
    (v : EuclideanSpace ℝ (Fin d)) :
    radialLineElementSq κ h p v =
      (1 / (|κ| * (h ^ 2 - ‖p‖ ^ 2) ^ 2)) *
        ((h ^ 2 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) := by
  rw [radialLineElementSq_def]
  simp_rw [radialMetricMatrix_apply_neg hκ hp]
  have hinner : ∑ i : Fin d, ∑ j : Fin d,
      (-((‖p‖ ^ 2 - h ^ 2) * (if i = j then (1 : ℝ) else 0) - p i * p j)) * (v i * v j) =
      (h ^ 2 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 := by
    have hdiag : ∑ i : Fin d, ∑ j : Fin d,
        (h ^ 2 - ‖p‖ ^ 2) * (if i = j then (1 : ℝ) else 0) * (v i * v j) =
        (h ^ 2 - ‖p‖ ^ 2) * ‖v‖ ^ 2 := by
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← sq, ← dotProduct_self_euclideanSpace,
        dotProduct]
    have hrank : ∑ i : Fin d, ∑ j : Fin d, (p i * p j) * (v i * v j) = ⟪p, v⟫_ℝ ^ 2 := by
      have hpv : ⟪p, v⟫_ℝ = ∑ i : Fin d, p i * v i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hpv, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hrew : ∑ i : Fin d, ∑ j : Fin d,
        (-((‖p‖ ^ 2 - h ^ 2) * (if i = j then (1 : ℝ) else 0) - p i * p j)) * (v i * v j) =
        ∑ i : Fin d, ∑ j : Fin d,
          ((h ^ 2 - ‖p‖ ^ 2) * (if i = j then (1 : ℝ) else 0) * (v i * v j) +
            (p i * p j) * (v i * v j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    simp_rw [Finset.sum_add_distrib]
    rw [hdiag, hrank]
  calc ∑ i : Fin d, ∑ j : Fin d,
        (-1 / (|κ| * (-‖p‖ ^ 2 + h ^ 2) ^ 2)) *
          ((‖p‖ ^ 2 - h ^ 2) * (if i = j then 1 else 0) - p i * p j) * (v i * v j)
      = (1 / (|κ| * (h ^ 2 - ‖p‖ ^ 2) ^ 2)) *
          ∑ i : Fin d, ∑ j : Fin d,
            (-((‖p‖ ^ 2 - h ^ 2) * (if i = j then 1 else 0) - p i * p j)) * (v i * v j) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 / (|κ| * (h ^ 2 - ‖p‖ ^ 2) ^ 2)) *
          ((h ^ 2 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) := by rw [hinner]

/-- Metric distortion bound (`eq:bounds_metric`) for the squared line element in positive curvature
$\kappa > 0$: $\sum_{i,j} g_{ij}(p) v_i v_j \le \frac{2}{\kappa h^2} \|v\|^2$. -/
theorem radialLineElementSq_le_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialLineElementSq κ h p v ∧
      radialLineElementSq κ h p v ≤ (2 / (κ * h ^ 2)) * ‖v‖ ^ 2 := by
  rw [radialLineElementSq_eq_pos_curv hκ hh p v]
  have hb := norm_sq_add_sq_bounds_of_mem_projDiscCoord_pos hκ hp
  set S := ‖p‖ ^ 2 + h ^ 2 with hS_def
  have hS : 0 < S := by positivity
  have hcs : ⟪p, v⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm p v
    calc ⟪p, v⟫_ℝ ^ 2 = |⟪p, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖p‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖p‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
  have hnonneg : 0 ≤ S * ‖v‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2 := by
    have : ‖p‖ ^ 2 * ‖v‖ ^ 2 ≤ S * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hS_def]; linarith [sq_nonneg h]) (sq_nonneg ‖v‖)
    linarith
  refine ⟨mul_nonneg (by positivity) hnonneg, ?_⟩
  calc (1 / (κ * S ^ 2)) * (S * ‖v‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2)
      ≤ (1 / (κ * S ^ 2)) * (S * ‖v‖ ^ 2) := by
        gcongr
        linarith [sq_nonneg ⟪p, v⟫_ℝ]
    _ = (1 / (κ * S)) * ‖v‖ ^ 2 := by field_simp [ne_of_gt hκ, ne_of_gt hS]
    _ ≤ (1 / (κ * h ^ 2)) * ‖v‖ ^ 2 := by
        gcongr
        exact hb.1
    _ ≤ (2 / (κ * h ^ 2)) * ‖v‖ ^ 2 := by
        gcongr
        norm_num

/-- Metric distortion bound (`eq:bounds_metric`) for the squared line element in negative curvature
$\kappa < 0$: $\sum_{i,j} g_{ij}(p) v_i v_j \le |\kappa| h^2 \|v\|^2$. -/
theorem radialLineElementSq_le_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ projDiscCoord d κ h)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialLineElementSq κ h p v ∧
      radialLineElementSq κ h p v ≤ |κ| * h ^ 2 * ‖v‖ ^ 2 := by
  rw [radialLineElementSq_eq_neg_curv hκ hp v]
  have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ hp
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  set S := h ^ 2 - ‖p‖ ^ 2 with hS_def
  have hb1 : 1 / |κ| ≤ S := hb.1
  have hS : 0 < S := lt_of_lt_of_le (by positivity) hb1
  have hcs : ⟪p, v⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm p v
    calc ⟪p, v⟫_ℝ ^ 2 = |⟪p, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖p‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖p‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
  have hnonneg : 0 ≤ S * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 := by positivity
  have hnum : S * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 ≤ h ^ 2 * ‖v‖ ^ 2 := by
    calc S * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2
        ≤ S * ‖v‖ ^ 2 + ‖p‖ ^ 2 * ‖v‖ ^ 2 := add_le_add_right hcs _
      _ = (S + ‖p‖ ^ 2) * ‖v‖ ^ 2 := by ring
      _ = h ^ 2 * ‖v‖ ^ 2 := by rw [hS_def]; ring
  have hinv_le : 1 / (|κ| * S ^ 2) ≤ |κ| := by
    have h1 : 1 ≤ (|κ| * S) ^ 2 := by
      have hge : 1 ≤ |κ| * S := by
        calc 1 = |κ| * (1 / |κ|) := (mul_one_div_cancel (ne_of_gt hκpos)).symm
          _ ≤ |κ| * S := mul_le_mul_of_nonneg_left hb1 (le_of_lt hκpos)
      exact one_le_pow₀ hge
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ (|κ| * S) ^ 2 := h1
      _ = |κ| * (|κ| * S ^ 2) := by ring
  refine ⟨mul_nonneg (by positivity) hnonneg, ?_⟩
  calc (1 / (|κ| * S ^ 2)) * (S * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2)
      ≤ (1 / (|κ| * S ^ 2)) * (h ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤ |κ| * (h ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = |κ| * h ^ 2 * ‖v‖ ^ 2 := by ring

/-- The Riemannian arc length of the radially projected segment $\rho([p, q]) \subseteq C$ for
$p, q \in D$, given by $\int_0^1 \sqrt{\sum_{i,j} g_{ij}((1-t)p + tq)(q_i - p_i)(q_j - p_j)}\,dt$.
-/
noncomputable def radialSegmentLength {d : ℕ} (κ h : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p))

theorem radialSegmentLength_def {d : ℕ} (κ h : ℝ) (p q : EuclideanSpace ℝ (Fin d)) :
    radialSegmentLength κ h p q =
      ∫ t in (0 : ℝ)..1, Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)) := by
  rfl

private theorem intervalIntegrable_radialLineElement {d : ℕ} {κ h : ℝ}
    (hadm : (0 < κ ∧ 0 < h) ∨ (κ < 0 ∧ 1 / Real.sqrt |κ| ≤ h))
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ projDiscCoord d κ h) (hq : q ∈ projDiscCoord d κ h) :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
      volume 0 1 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ projDiscCoord d κ h := by
    intro t ht
    exact convex_projDiscCoord d κ h hp hq (by linarith [ht.2]) ht.1 (by ring)
  rcases hadm with ⟨hκ, hh⟩ | ⟨hκ, _⟩
  · have heq : Set.EqOn
        (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
        (fun t : ℝ ↦ Real.sqrt ((1 / (κ * (‖(1 - t) • p + t • q‖ ^ 2 + h ^ 2) ^ 2)) *
          ((‖(1 - t) • p + t • q‖ ^ 2 + h ^ 2) * ‖q - p‖ ^ 2 -
            ⟪(1 - t) • p + t • q, q - p⟫_ℝ ^ 2)))
        (Set.uIcc 0 1) := by
      intro t _
      dsimp only
      rw [radialLineElementSq_eq_pos_curv hκ hh]
    refine (ContinuousOn.intervalIntegrable ?_).congr
      (fun t ht ↦ (heq (Set.uIoc_subset_uIcc ht)).symm)
    fun_prop (disch := intro t _; positivity)
  · have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
    have heq : Set.EqOn
        (fun t : ℝ ↦ Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)))
        (fun t : ℝ ↦ Real.sqrt ((1 / (|κ| * (h ^ 2 - ‖(1 - t) • p + t • q‖ ^ 2) ^ 2)) *
          ((h ^ 2 - ‖(1 - t) • p + t • q‖ ^ 2) * ‖q - p‖ ^ 2 +
            ⟪(1 - t) • p + t • q, q - p⟫_ℝ ^ 2)))
        (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [radialLineElementSq_eq_neg_curv hκ (hseg t ht)]
    refine (ContinuousOn.intervalIntegrable ?_).congr
      (fun t ht ↦ (heq (Set.uIoc_subset_uIcc ht)).symm)
    have hS_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < h ^ 2 - ‖(1 - t) • p + t • q‖ ^ 2 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hb := sq_sub_norm_sq_bounds_of_mem_projDiscCoord_neg hκ (hseg t ht)
      have : 0 < 1 / |κ| := by positivity
      linarith [hb.1]
    fun_prop (disch := intro t ht; have := hS_pos t ht; positivity)

/-- Integrated metric distortion bound (`eq:bounds_metric`) in positive curvature $\kappa > 0$:
$$\mathrm{length}(\rho([p, q])) \le \frac{\sqrt{2}}{\sqrt{\kappa} h} \|p - q\|.$$ -/
theorem radialSegmentLength_le_pos_curv {d : ℕ} {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ projDiscCoord d κ h) (hq : q ∈ projDiscCoord d κ h) :
    radialSegmentLength κ h p q ≤ (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖p - q‖ := by
  have hint := intervalIntegrable_radialLineElement (Or.inl ⟨hκ, hh⟩) hp hq
  rw [radialSegmentLength_def]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)) ≤
        (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖p - q‖ := by
    intro t ht
    have hptq : (1 - t) • p + t • q ∈ projDiscCoord d κ h :=
      convex_projDiscCoord d κ h hp hq (by linarith [ht.2]) ht.1 (by ring)
    have hle := (radialLineElementSq_le_pos_curv hκ hh hptq (q - p)).2
    have hsqrt_eq : Real.sqrt ((2 / (κ * h ^ 2)) * ‖q - p‖ ^ 2) =
        (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖p - q‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
        Real.sqrt_mul (le_of_lt hκ), Real.sqrt_sq (le_of_lt hh),
        Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
    calc Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p))
        ≤ Real.sqrt ((2 / (κ * h ^ 2)) * ‖q - p‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖p - q‖ := hsqrt_eq
  calc ∫ t in (0 : ℝ)..1, Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p))
      ≤ ∫ _t in (0 : ℝ)..1, (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖p - q‖ :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hbound
    _ = (Real.sqrt 2 / (Real.sqrt κ * h)) * ‖p - q‖ := by simp

/-- Integrated metric distortion bound (`eq:bounds_metric`) in negative curvature $\kappa < 0$:
$$\mathrm{length}(\rho([p, q])) \le \sqrt{|\kappa|} h \|p - q\|.$$ -/
theorem radialSegmentLength_le_neg_curv {d : ℕ} {κ h : ℝ} (hκ : κ < 0)
    (hh : 1 / Real.sqrt |κ| ≤ h)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ projDiscCoord d κ h) (hq : q ∈ projDiscCoord d κ h) :
    radialSegmentLength κ h p q ≤ Real.sqrt |κ| * h * ‖p - q‖ := by
  have hint := intervalIntegrable_radialLineElement (Or.inr ⟨hκ, hh⟩) hp hq
  have hκpos : 0 < |κ| := abs_pos.mpr (ne_of_lt hκ)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh
  rw [radialSegmentLength_def]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p)) ≤
        Real.sqrt |κ| * h * ‖p - q‖ := by
    intro t ht
    have hptq : (1 - t) • p + t • q ∈ projDiscCoord d κ h :=
      convex_projDiscCoord d κ h hp hq (by linarith [ht.2]) ht.1 (by ring)
    have hle := (radialLineElementSq_le_neg_curv hκ hptq (q - p)).2
    have hsqrt_eq : Real.sqrt (|κ| * h ^ 2 * ‖q - p‖ ^ 2) =
        Real.sqrt |κ| * h * ‖p - q‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (le_of_lt hκpos),
        Real.sqrt_sq (le_of_lt hh_pos), Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
    calc Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p))
        ≤ Real.sqrt (|κ| * h ^ 2 * ‖q - p‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt |κ| * h * ‖p - q‖ := hsqrt_eq
  calc ∫ t in (0 : ℝ)..1, Real.sqrt (radialLineElementSq κ h ((1 - t) • p + t • q) (q - p))
      ≤ ∫ _t in (0 : ℝ)..1, Real.sqrt |κ| * h * ‖p - q‖ :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hbound
    _ = Real.sqrt |κ| * h * ‖p - q‖ := by simp

end Papers.arxiv_2607_06801
