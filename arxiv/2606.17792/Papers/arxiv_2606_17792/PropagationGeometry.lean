module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Early, Stanislav Volkov, "The Loss of
   Tension in an Infinite Membrane with Holes of Decaying Spatial Density", arXiv:2606.17792,
   https://arxiv.org/abs/2606.17792. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17792.PlanarGeometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Outer-Rim Propagation Geometry and Forbidden Cone Area

This module formalizes the deterministic multi-scale annular-sector propagation step and the
forbidden-cone area estimate from Early and Volkov (`arXiv:2606.17792`, Section 2):

- `Papers.«arxiv-2606.17792».norm_segment_gt_of_outer_vertices`: minimum distance from the origin
  along any chord joining two outer polygon vertices at radii `ρ₁, ρ₂ ≥ u + 1 / 2` separated by
  angle `|β₂ - β₁| ≤ 4π / (9 √u)`.
- `Papers.«arxiv-2606.17792».closedBall_subset_tensionStep_of_annular_sector_hits`: deterministic
  propagation step (`Lemma 2.7` / `\label{lem2}`) showing that hitting all `⌊10 √u⌋` annular
  sectors of `Q_u(z₀)` with unit discs expands `B_{u - 1}(z₀)` to `B_u(z₀)` in one `tensionStep`.
- `Papers.«arxiv-2606.17792».forbiddenCone`: the forbidden cone `F_ν(z₀)` around `z₀`
  (`Definition 2.6`).
- `Papers.«arxiv-2606.17792».volume_forbiddenCone_inter_annulus_le`: Lebesgue area bound
  `volume (Q_u(z₀) ∩ F_ν(z₀)) ≤ 4 u^{(1 - ν) / 2}` (`Lemma 2.8` / `\label{lem3}`).

## Source correspondence

- `article.tex`:
  - `Definition 2.6`: `Papers.«arxiv-2606.17792».forbiddenCone`.
  - `Lemma 2.7` (`\label{lem2}`):
    `Papers.«arxiv-2606.17792».norm_segment_gt_of_outer_vertices`,
    `Papers.«arxiv-2606.17792».closedBall_subset_tensionStep_of_annular_sector_hits`.
  - `Lemma 2.8` (`\label{lem3}`, forbidden-cone area bound):
    `Papers.«arxiv-2606.17792».volume_forbiddenCone_inter_annulus_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2606_17792

/-! ### Chord distance from the origin for outer rim vertices -/

private lemma norm_sq_add_smul_unitVec (a b β₁ β₂ : ℝ) :
    ‖a • unitVec β₁ + b • unitVec β₂‖ ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (β₂ - β₁) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, unitVec_apply_zero, unitVec_apply_one,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have htrig1 : Real.cos β₁ ^ 2 + Real.sin β₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq β₁
  have htrig2 : Real.cos β₂ ^ 2 + Real.sin β₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq β₂
  have htrig12 : Real.cos β₂ * Real.cos β₁ + Real.sin β₂ * Real.sin β₁ =
      Real.cos (β₂ - β₁) := (Real.cos_sub β₂ β₁).symm
  calc
    (a * Real.cos β₁ + b * Real.cos β₂) ^ 2 + (a * Real.sin β₁ + b * Real.sin β₂) ^ 2 =
        a ^ 2 * (Real.cos β₁ ^ 2 + Real.sin β₁ ^ 2) +
          b ^ 2 * (Real.cos β₂ ^ 2 + Real.sin β₂ ^ 2) +
          2 * a * b * (Real.cos β₂ * Real.cos β₁ + Real.sin β₂ * Real.sin β₁) := by ring
    _ = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (β₂ - β₁) := by
        rw [htrig1, htrig2, htrig12]; ring

/-- Any convex combination of two planar vectors at radii `ρ₁, ρ₂ ≥ u + 1 / 2` separated by an
angle `|β₂ - β₁| ≤ α ≤ 4π / (9 √u)` (with `u ≥ 100`) lies strictly outside the closed disc of
radius `u` around the origin. -/
theorem norm_segment_gt_of_outer_vertices {u α ρ₁ ρ₂ β₁ β₂ γ : ℝ}
    (hu : 100 ≤ u) (hα : α ≤ 4 * Real.pi / (9 * Real.sqrt u))
    (hρ₁ : u + 1 / 2 ≤ ρ₁) (hρ₂ : u + 1 / 2 ≤ ρ₂)
    (hβ : |β₂ - β₁| ≤ α) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    u < ‖γ • (ρ₁ • unitVec β₁) + (1 - γ) • (ρ₂ • unitVec β₂)‖ := by
  have hupos : 0 < u := by linarith
  have hsqrt10 : 10 ≤ Real.sqrt u := by
    have h100 : (10 : ℝ) ^ 2 ≤ u := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using Real.sqrt_le_sqrt h100
  have hsqrt_pos : 0 < Real.sqrt u := by linarith
  have hα_nonneg : 0 ≤ α := (abs_nonneg _).trans hβ
  have hα_sq : α ^ 2 ≤ (4 * Real.pi / (9 * Real.sqrt u)) ^ 2 :=
    pow_le_pow_left₀ hα_nonneg hα 2
  have huα_sq : u * α ^ 2 ≤ 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq_eq : (4 * Real.pi / (9 * Real.sqrt u)) ^ 2 = 16 * Real.pi ^ 2 / (81 * u) := by
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hupos.le
      calc
        (4 * Real.pi / (9 * Real.sqrt u)) ^ 2 =
            16 * Real.pi ^ 2 / (81 * Real.sqrt u ^ 2) := by ring
        _ = 16 * Real.pi ^ 2 / (81 * u) := by rw [hsq]
    have hmul : u * (4 * Real.pi / (9 * Real.sqrt u)) ^ 2 = 16 * Real.pi ^ 2 / 81 := by
      rw [hsq_eq]
      field_simp [hupos.ne']
    have hbound : 16 * Real.pi ^ 2 / 81 ≤ 2 := by nlinarith [Real.pi_pos]
    have hmul_le : u * α ^ 2 ≤ u * (4 * Real.pi / (9 * Real.sqrt u)) ^ 2 :=
      mul_le_mul_of_nonneg_left hα_sq hupos.le
    linarith
  have hα_sq_le : α ^ 2 ≤ 1 / 50 := by nlinarith
  have hβ_sq : (β₂ - β₁) ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have hcos : 1 - α ^ 2 / 2 ≤ Real.cos (β₂ - β₁) := by
    have h1 : 1 - (β₂ - β₁) ^ 2 / 2 ≤ Real.cos (β₂ - β₁) :=
      Real.one_sub_sq_div_two_le_cos
    linarith
  have hcos_pos : 0 ≤ Real.cos (β₂ - β₁) := by linarith
  have hsmul_eq : γ • (ρ₁ • unitVec β₁) + (1 - γ) • (ρ₂ • unitVec β₂) =
      (γ * ρ₁) • unitVec β₁ + ((1 - γ) * ρ₂) • unitVec β₂ := by
    rw [smul_smul, smul_smul]
  have hnorm_sq : ‖γ • (ρ₁ • unitVec β₁) + (1 - γ) • (ρ₂ • unitVec β₂)‖ ^ 2 =
      (γ * ρ₁) ^ 2 + ((1 - γ) * ρ₂) ^ 2 +
        2 * (γ * ρ₁) * ((1 - γ) * ρ₂) * Real.cos (β₂ - β₁) := by
    rw [hsmul_eq]
    exact norm_sq_add_smul_unitVec (γ * ρ₁) ((1 - γ) * ρ₂) β₁ β₂
  have hR_pos : 0 ≤ u + 1 / 2 := by linarith
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hγρ₁ : γ * (u + 1 / 2) ≤ γ * ρ₁ := mul_le_mul_of_nonneg_left hρ₁ hγ₀
  have hγρ₂ : (1 - γ) * (u + 1 / 2) ≤ (1 - γ) * ρ₂ := mul_le_mul_of_nonneg_left hρ₂ h1γ
  have hsq₁ : (γ * (u + 1 / 2)) ^ 2 ≤ (γ * ρ₁) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ₀ hR_pos) hγρ₁ 2
  have hsq₂ : ((1 - γ) * (u + 1 / 2)) ^ 2 ≤ ((1 - γ) * ρ₂) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1γ hR_pos) hγρ₂ 2
  have hcross : 2 * (γ * (u + 1 / 2)) * ((1 - γ) * (u + 1 / 2)) * (1 - α ^ 2 / 2) ≤
      2 * (γ * ρ₁) * ((1 - γ) * ρ₂) * Real.cos (β₂ - β₁) := by
    have hb : 2 * (γ * (u + 1 / 2)) * ((1 - γ) * (u + 1 / 2)) ≤
        2 * (γ * ρ₁) * ((1 - γ) * ρ₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hγρ₁ zero_le_two) hγρ₂
        (mul_nonneg h1γ hR_pos) (mul_nonneg zero_le_two (mul_nonneg hγ₀ (by linarith)))
    have hcos1_nonneg : 0 ≤ 1 - α ^ 2 / 2 := by linarith
    have hprod2_nonneg : 0 ≤ 2 * (γ * ρ₁) * ((1 - γ) * ρ₂) :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hγ₀ (by linarith)))
        (mul_nonneg h1γ (by linarith))
    exact mul_le_mul hb hcos hcos1_nonneg hprod2_nonneg
  have hquad_γ : γ * (1 - γ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * γ - 1)]
  have hR_factor : (γ * (u + 1 / 2)) ^ 2 + ((1 - γ) * (u + 1 / 2)) ^ 2 +
      2 * (γ * (u + 1 / 2)) * ((1 - γ) * (u + 1 / 2)) * (1 - α ^ 2 / 2) =
      (u + 1 / 2) ^ 2 * (1 - γ * (1 - γ) * α ^ 2) := by ring
  have hR_lower : (u + 1 / 2) ^ 2 * (1 - α ^ 2 / 4) ≤
      (u + 1 / 2) ^ 2 * (1 - γ * (1 - γ) * α ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg α]) (sq_nonneg (u + 1 / 2))
  have hR_expand : (u + 1 / 2) ^ 2 * (1 - α ^ 2 / 4) =
      u ^ 2 + u + 1 / 4 - (u * α ^ 2) * u / 4 - (u * α ^ 2) / 4 - α ^ 2 / 16 := by ring
  have huα_u : (u * α ^ 2) * u ≤ 2 * u :=
    mul_le_mul_of_nonneg_right huα_sq hupos.le
  have hsq_gt : u ^ 2 < ‖γ • (ρ₁ • unitVec β₁) + (1 - γ) • (ρ₂ • unitVec β₂)‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (γ • (ρ₁ • unitVec β₁) + (1 - γ) • (ρ₂ • unitVec β₂))]

/-! ### Deterministic annular-sector propagation step (`Lemma 2.7`) -/

private lemma unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  rw [unitVec_def, unitVec_def]
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma unitVec_sub_two_pi (θ : ℝ) : unitVec (θ - 2 * Real.pi) = unitVec θ := by
  rw [unitVec_def, unitVec_def]
  simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma sin_interp_unitVec (β₁ β₂ φ : ℝ) :
    Real.sin (β₂ - φ) • unitVec β₁ + Real.sin (φ - β₁) • unitVec β₂ =
      Real.sin (β₂ - β₁) • unitVec φ := by
  rw [unitVec_def, unitVec_def, unitVec_def]
  ext i
  fin_cases i <;> simp [Real.sin_sub] <;> ring

private lemma closedBall_zero_subset_tensionStep_of_annular_sector_hits
    {u : ℝ} (hu : 100 ≤ u) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hhit : ∀ j : Fin ⌊10 * Real.sqrt u⌋₊,
      (X ∩ annularSector 0 (u - 1 / 2) u ⌊10 * Real.sqrt u⌋₊ j).Nonempty) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) u ⊆
      tensionStep (Metric.closedBall 0 (u - 1) ∪ ⋃ z ∈ X, Metric.closedBall z 1) := by
  set M := ⌊10 * Real.sqrt u⌋₊
  have hupos : 0 < u := by linarith
  have hsqrt10 : 10 ≤ Real.sqrt u := by
    have h100 : (10 : ℝ) ^ 2 ≤ u := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using Real.sqrt_le_sqrt h100
  have hM_gt : 10 * Real.sqrt u - 1 < (M : ℝ) := Nat.sub_one_lt_floor (10 * Real.sqrt u)
  have hM_ge_9sqrt : 9 * Real.sqrt u ≤ (M : ℝ) := by linarith
  have hM_ge_90 : (90 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_span : 4 * Real.pi / (M : ℝ) ≤ 4 * Real.pi / (9 * Real.sqrt u) := by
    have hpi_nonneg : 0 ≤ 4 * Real.pi := by positivity
    exact div_le_div_of_nonneg_left hpi_nonneg (by positivity) hM_ge_9sqrt
  choose z hzX hzSec using hhit
  have hz_bounds : ∀ j : Fin M,
      u - 1 / 2 ≤ ‖z j‖ ∧ ‖z j‖ ≤ u ∧
        sectorArg (z j) ∈ Set.Ioc (sectorAngleLow M j) (sectorAngleHigh M j) := by
    intro j
    simpa [mem_annularSector_iff] using hzSec j
  have hz_pos : ∀ j : Fin M, 0 < ‖z j‖ := by
    intro j; linarith [(hz_bounds j).1]
  let zTilde : Fin M → EuclideanSpace ℝ (Fin 2) := fun j ↦ ((‖z j‖ + 1) / ‖z j‖) • z j
  have hzTilde_polar : ∀ j : Fin M, zTilde j = (‖z j‖ + 1) • unitVec (sectorArg (z j)) := by
    intro j
    dsimp [zTilde]
    conv_lhs =>
      rhs
      rw [eq_norm_smul_unitVec_sectorArg (z j)]
    rw [smul_smul, div_mul_cancel₀ _ (hz_pos j).ne']
  have hzTilde_mem_ball : ∀ j : Fin M, zTilde j ∈ Metric.closedBall (z j) 1 := by
    intro j
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : zTilde j - z j = (1 / ‖z j‖) • z j := by
      dsimp [zTilde]
      have hne : ‖z j‖ ≠ 0 := (hz_pos j).ne'
      have hc : (‖z j‖ + 1) / ‖z j‖ - 1 = 1 / ‖z j‖ := by field_simp [hne]; ring
      calc
        ((‖z j‖ + 1) / ‖z j‖) • z j - z j = ((‖z j‖ + 1) / ‖z j‖ - 1) • z j := by module
        _ = (1 / ‖z j‖) • z j := by rw [hc]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hz_pos j)),
      one_div_mul_cancel (hz_pos j).ne']
  have hinter_inner : ∀ j : Fin M,
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u - 1) ∩
        Metric.closedBall (z j) 1).Nonempty := by
    intro j
    let w := ((‖z j‖ - 1) / ‖z j‖) • z j
    have hzne : ‖z j‖ ≠ 0 := (hz_pos j).ne'
    have hzn1 : 0 ≤ ‖z j‖ - 1 := by linarith [(hz_bounds j).1]
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hzn1 (hz_pos j).le),
        div_mul_cancel₀ _ hzne]
      linarith [(hz_bounds j).2.1]
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : w - z j = (-1 / ‖z j‖) • z j := by
        dsimp [w]
        have hc : (‖z j‖ - 1) / ‖z j‖ - 1 = -1 / ‖z j‖ := by field_simp [hzne]; ring
        calc
          ((‖z j‖ - 1) / ‖z j‖) • z j - z j = ((‖z j‖ - 1) / ‖z j‖ - 1) • z j := by module
          _ = (-1 / ‖z j‖) • z j := by rw [hc]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_pos (hz_pos j), one_div_mul_cancel hzne]
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u - 1) ∪
    ⋃ w ∈ X, Metric.closedBall w 1
  let U := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u - 1) ∪
    ⋃ j : Fin M, Metric.closedBall (z j) 1
  have hhull_sub : convexHull ℝ U ⊆ tensionStep A := by
    refine convexHull_union_subset_tensionStep subset_union_left
      ⟨⟨0, Metric.mem_closedBall_self (by linarith)⟩,
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u - 1)).isPreconnected⟩
      (fun j ↦ (subset_biUnion_of_mem (u := fun w ↦ Metric.closedBall w 1) (hzX j)).trans
        subset_union_right)
      (fun j ↦ ⟨⟨z j, Metric.mem_closedBall_self zero_le_one⟩,
        (convex_closedBall (z j) 1).isPreconnected⟩)
      hinter_inner
  have hzero_hull : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ U :=
    subset_convexHull ℝ U (Or.inl (Metric.mem_closedBall_self (by linarith)))
  have hzTilde_hull : ∀ j : Fin M, zTilde j ∈ convexHull ℝ U := fun j ↦
    subset_convexHull ℝ U (Or.inr (mem_iUnion.mpr ⟨j, hzTilde_mem_ball j⟩))
  intro x hx
  apply hhull_sub
  by_cases hx0 : x = 0
  · rw [hx0]; exact hzero_hull
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_le : ‖x‖ ≤ u := by simpa [Metric.mem_closedBall] using hx
    let φ := sectorArg x
    let p := (u / ‖x‖) • x
    have hp_norm : ‖p‖ = u := by
      dsimp [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hupos hx_pos),
        div_mul_cancel₀ _ hx_pos.ne']
    have hp_arg : sectorArg p = φ := by
      have hscale : 0 < u / ‖x‖ := div_pos hupos hx_pos
      simp only [sectorArg_def, p, PiLp.smul_apply, smul_eq_mul, φ]
      have htc : ((u / ‖x‖ * x 0 : ℝ) : ℂ) + ((u / ‖x‖ * x 1 : ℝ) : ℂ) * Complex.I =
          ((u / ‖x‖ : ℝ) : ℂ) * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := by
        push_cast; ring
      rw [htc, Complex.arg_real_mul _ hscale]
    have hp_ann : p ∈ annulus 0 (u - 1 / 2) u := by
      rw [mem_annulus_iff, sub_zero, hp_norm]
      exact ⟨by linarith, le_rfl⟩
    obtain ⟨j₁, hj₁⟩ := mem_iUnion.mp
      (annulus_subset_iUnion_annularSector (by linarith) hM_pos hp_ann)
    rw [mem_annularSector_iff, sub_zero, hp_arg] at hj₁
    have hφ_mem : φ ∈ Set.Ioc (sectorAngleLow M j₁) (sectorAngleHigh M j₁) := hj₁.2.2
    have hbrack : ∃ (jL jR : Fin M) (βL βR : ℝ),
        zTilde jL = (‖z jL‖ + 1) • unitVec βL ∧
        zTilde jR = (‖z jR‖ + 1) • unitVec βR ∧
        βL < φ ∧ φ ≤ βR ∧ βR - βL ≤ 4 * Real.pi / (M : ℝ) := by
      by_cases hφ_le : φ ≤ sectorArg (z j₁)
      · by_cases hj0 : (j₁ : ℕ) = 0
        · let jL : Fin M := ⟨M - 1, by omega⟩
          refine ⟨jL, j₁, sectorArg (z jL) - 2 * Real.pi, sectorArg (z j₁), ?_, ?_, ?_, ?_, ?_⟩
          · rw [unitVec_sub_two_pi]; exact hzTilde_polar jL
          · exact hzTilde_polar j₁
          · have hhigh_jL : sectorAngleHigh M jL = Real.pi := by
              simp only [sectorAngleHigh_def, jL]
              have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
              rw [hcast, mul_div_cancel_right₀ _ hM_real_pos.ne']
              ring
            have hlow_j₁ : sectorAngleLow M j₁ = -Real.pi := by
              simp [sectorAngleLow_def, hj0]
            linarith [(hz_bounds jL).2.2.2, hφ_mem.1]
          · exact hφ_le
          · have hspanL := sectorAngleHigh_sub_low hM_pos jL
            have hspanR := sectorAngleHigh_sub_low hM_pos j₁
            have hhigh_jL : sectorAngleHigh M jL = Real.pi := by
              simp only [sectorAngleHigh_def, jL]
              have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
              rw [hcast, mul_div_cancel_right₀ _ hM_real_pos.ne']
              ring
            have hlow_j₁ : sectorAngleLow M j₁ = -Real.pi := by
              simp [sectorAngleLow_def, hj0]
            have h4 : 4 * Real.pi / (M : ℝ) = 2 * Real.pi / (M : ℝ) + 2 * Real.pi / (M : ℝ) := by
              ring
            linarith [(hz_bounds jL).2.2.1, (hz_bounds j₁).2.2.2]
        · let jL : Fin M := ⟨(j₁ : ℕ) - 1, by omega⟩
          have hhigh_eq : sectorAngleHigh M jL = sectorAngleLow M j₁ := by
            simp only [sectorAngleHigh_def, sectorAngleLow_def, jL]
            have hcast : (((j₁ : ℕ) - 1 : ℕ) : ℝ) + 1 = (j₁ : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
            rw [hcast]
          refine ⟨jL, j₁, sectorArg (z jL), sectorArg (z j₁),
            hzTilde_polar jL, hzTilde_polar j₁, ?_, hφ_le, ?_⟩
          · linarith [(hz_bounds jL).2.2.2, hφ_mem.1]
          · have hspanL := sectorAngleHigh_sub_low hM_pos jL
            have hspanR := sectorAngleHigh_sub_low hM_pos j₁
            have h4 : 4 * Real.pi / (M : ℝ) = 2 * Real.pi / (M : ℝ) + 2 * Real.pi / (M : ℝ) := by
              ring
            linarith [(hz_bounds jL).2.2.1, (hz_bounds j₁).2.2.2]
      · push Not at hφ_le
        by_cases hjM : (j₁ : ℕ) + 1 = M
        · let jR : Fin M := ⟨0, hM_pos⟩
          refine ⟨j₁, jR, sectorArg (z j₁), sectorArg (z jR) + 2 * Real.pi, ?_, ?_, ?_, ?_, ?_⟩
          · exact hzTilde_polar j₁
          · rw [unitVec_add_two_pi]; exact hzTilde_polar jR
          · exact hφ_le
          · have hhigh_j₁ : sectorAngleHigh M j₁ = Real.pi := by
              simp only [sectorAngleHigh_def]
              have hcast : (j₁ : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hjM
              rw [hcast, mul_div_cancel_right₀ _ hM_real_pos.ne']
              ring
            have hlow_jR : sectorAngleLow M jR = -Real.pi := by
              simp [sectorAngleLow_def, jR]
            linarith [hφ_mem.2, (hz_bounds jR).2.2.1]
          · have hspanL := sectorAngleHigh_sub_low hM_pos j₁
            have hspanR := sectorAngleHigh_sub_low hM_pos jR
            have hhigh_j₁ : sectorAngleHigh M j₁ = Real.pi := by
              simp only [sectorAngleHigh_def]
              have hcast : (j₁ : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hjM
              rw [hcast, mul_div_cancel_right₀ _ hM_real_pos.ne']
              ring
            have hlow_jR : sectorAngleLow M jR = -Real.pi := by
              simp [sectorAngleLow_def, jR]
            have h4 : 4 * Real.pi / (M : ℝ) = 2 * Real.pi / (M : ℝ) + 2 * Real.pi / (M : ℝ) := by
              ring
            linarith [(hz_bounds j₁).2.2.1, (hz_bounds jR).2.2.2]
        · let jR : Fin M := ⟨(j₁ : ℕ) + 1, by omega⟩
          have hlow_eq : sectorAngleLow M jR = sectorAngleHigh M j₁ := by
            simp only [sectorAngleLow_def, sectorAngleHigh_def, jR, Nat.cast_add, Nat.cast_one]
          refine ⟨j₁, jR, sectorArg (z j₁), sectorArg (z jR),
            hzTilde_polar j₁, hzTilde_polar jR, hφ_le, ?_, ?_⟩
          · linarith [hφ_mem.2, (hz_bounds jR).2.2.1]
          · have hspanL := sectorAngleHigh_sub_low hM_pos j₁
            have hspanR := sectorAngleHigh_sub_low hM_pos jR
            have h4 : 4 * Real.pi / (M : ℝ) = 2 * Real.pi / (M : ℝ) + 2 * Real.pi / (M : ℝ) := by
              ring
            linarith [(hz_bounds j₁).2.2.1, (hz_bounds jR).2.2.2]
    obtain ⟨jL, jR, βL, βR, hzL, hzR, hβLφ, hφβR, hβ_diff⟩ := hbrack
    have hdiff_pos : 0 < βR - βL := by linarith
    have hdiff_lt_pi : βR - βL < Real.pi := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h4M : 4 * Real.pi / (M : ℝ) ≤ 4 * Real.pi / 90 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge_90
      linarith [Real.pi_pos]
    have hsin_denom_pos : 0 < Real.sin (βR - βL) :=
      Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt_pi
    have hsin_a_nonneg : 0 ≤ Real.sin (βR - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_b_nonneg : 0 ≤ Real.sin (φ - βL) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    let a := Real.sin (βR - φ) / Real.sin (βR - βL)
    let b := Real.sin (φ - βL) / Real.sin (βR - βL)
    have ha_nonneg : 0 ≤ a := div_nonneg hsin_a_nonneg hsin_denom_pos.le
    have hb_nonneg : 0 ≤ b := div_nonneg hsin_b_nonneg hsin_denom_pos.le
    have hab_vec : a • unitVec βL + b • unitVec βR = unitVec φ := by
      dsimp [a, b]
      rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add,
        sin_interp_unitVec, smul_smul, inv_mul_cancel₀ hsin_denom_pos.ne', one_smul]
    have hab_ge_one : 1 ≤ a + b := by
      calc
        1 = ‖unitVec φ‖ := (norm_unitVec φ).symm
        _ = ‖a • unitVec βL + b • unitVec βR‖ := by rw [hab_vec]
        _ ≤ ‖a • unitVec βL‖ + ‖b • unitVec βR‖ := norm_add_le _ _
        _ = a + b := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nonneg, abs_of_nonneg hb_nonneg]
    let ρ₁ := ‖z jL‖ + 1
    let ρ₂ := ‖z jR‖ + 1
    have hρ₁ : u + 1 / 2 ≤ ρ₁ := by dsimp [ρ₁]; linarith [(hz_bounds jL).1]
    have hρ₂ : u + 1 / 2 ≤ ρ₂ := by dsimp [ρ₂]; linarith [(hz_bounds jR).1]
    have hρ₁_pos : 0 < ρ₁ := by linarith
    have hρ₂_pos : 0 < ρ₂ := by linarith
    let D := a / ρ₁ + b / ρ₂
    have hD_pos : 0 < D := by
      have h1 : a / max ρ₁ ρ₂ ≤ a / ρ₁ :=
        div_le_div_of_nonneg_left ha_nonneg hρ₁_pos (le_max_left _ _)
      have h2 : b / max ρ₁ ρ₂ ≤ b / ρ₂ :=
        div_le_div_of_nonneg_left hb_nonneg hρ₂_pos (le_max_right _ _)
      have hmax_pos : 0 < max ρ₁ ρ₂ := lt_of_lt_of_le hρ₁_pos (le_max_left _ _)
      have hsum_pos : 0 < (a + b) / max ρ₁ ρ₂ := div_pos (by linarith) hmax_pos
      have hadd : (a + b) / max ρ₁ ρ₂ = a / max ρ₁ ρ₂ + b / max ρ₁ ρ₂ := add_div _ _ _
      dsimp [D]; linarith
    let γ := (a / ρ₁) / D
    let s := 1 / D
    have hγ₀ : 0 ≤ γ := div_nonneg (div_nonneg ha_nonneg hρ₁_pos.le) hD_pos.le
    have hγ₁ : γ ≤ 1 := by
      dsimp [γ]
      rw [div_le_one hD_pos]
      have hb_div : 0 ≤ b / ρ₂ := div_nonneg hb_nonneg hρ₂_pos.le
      dsimp [D]; linarith
    have h1γ : 1 - γ = (b / ρ₂) / D := by
      dsimp [γ]
      rw [← div_self hD_pos.ne', ← sub_div]
      dsimp [D]
      ring
    have hseg_eq : γ • zTilde jL + (1 - γ) • zTilde jR = s • unitVec φ := by
      rw [hzL, hzR, h1γ]
      have hc₁ : (a / ρ₁) / D * ρ₁ = s * a := by
        dsimp [s]; field_simp [hD_pos.ne', hρ₁_pos.ne']
      have hc₂ : (b / ρ₂) / D * ρ₂ = s * b := by
        dsimp [s]; field_simp [hD_pos.ne', hρ₂_pos.ne']
      calc
        ((a / ρ₁) / D) • (ρ₁ • unitVec βL) + ((b / ρ₂) / D) • (ρ₂ • unitVec βR) =
            (((a / ρ₁) / D) * ρ₁) • unitVec βL + (((b / ρ₂) / D) * ρ₂) • unitVec βR := by
          rw [smul_smul, smul_smul]
        _ = (s * a) • unitVec βL + (s * b) • unitVec βR := by rw [hc₁, hc₂]
        _ = s • (a • unitVec βL + b • unitVec βR) := by
          rw [smul_add, smul_smul, smul_smul]
        _ = s • unitVec φ := by rw [hab_vec]
    have hs_pos : 0 < s := one_div_pos.mpr hD_pos
    have hu_lt_s : u < s := by
      have hgt := norm_segment_gt_of_outer_vertices (u := u)
        (α := 4 * Real.pi / (9 * Real.sqrt u)) hu le_rfl hρ₁ hρ₂
        (by rw [abs_of_pos hdiff_pos]; exact hβ_diff.trans hM_span) hγ₀ hγ₁
      have hseg_outer : γ • (ρ₁ • unitVec βL) + (1 - γ) • (ρ₂ • unitVec βR) = s • unitVec φ := by
        rw [← hzL, ← hzR]; exact hseg_eq
      rw [hseg_outer, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, norm_unitVec,
        mul_one] at hgt
      exact hgt
    have hs_hull : s • unitVec φ ∈ convexHull ℝ U := by
      rw [← hseg_eq, ← (convex_convexHull ℝ U).convexHull_eq]
      exact segment_subset_convexHull (hzTilde_hull jL) (hzTilde_hull jR)
        ⟨γ, 1 - γ, hγ₀, by linarith, by ring, rfl⟩
    let t := ‖x‖ / s
    have ht₀ : 0 ≤ t := div_nonneg hx_pos.le hs_pos.le
    have ht₁ : t ≤ 1 := (div_le_one hs_pos).mpr (hx_le.trans hu_lt_s.le)
    have hx_combo : t • (s • unitVec φ) + (1 - t) • (0 : EuclideanSpace ℝ (Fin 2)) = x := by
      rw [smul_zero, add_zero, smul_smul]
      have hts : t * s = ‖x‖ := div_mul_cancel₀ _ hs_pos.ne'
      rw [hts]
      exact (eq_norm_smul_unitVec_sectorArg x).symm
    rw [← hx_combo, ← (convex_convexHull ℝ U).convexHull_eq]
    exact segment_subset_convexHull hs_hull hzero_hull
      ⟨t, 1 - t, ht₀, by linarith, by ring, rfl⟩

/-- Deterministic annular-sector propagation step: for `u ≥ 100`, if each of the `⌊10 √u⌋`
equal annular sectors of `annulus z₀ (u - 1 / 2) u` contains a point of `X`, then
`B_u(z₀) ⊆ tensionStep (B_{u - 1}(z₀) ∪ ⋃ z ∈ X, B_1(z))`. -/
theorem closedBall_subset_tensionStep_of_annular_sector_hits
    {z₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (hu : 100 ≤ u)
    {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hhit : ∀ j : Fin ⌊10 * Real.sqrt u⌋₊,
      (X ∩ annularSector z₀ (u - 1 / 2) u ⌊10 * Real.sqrt u⌋₊ j).Nonempty) :
    Metric.closedBall z₀ u ⊆
      tensionStep (Metric.closedBall z₀ (u - 1) ∪ ⋃ z ∈ X, Metric.closedBall z 1) := by
  let X₀ : Set (EuclideanSpace ℝ (Fin 2)) := {w | z₀ + w ∈ X}
  have hhit₀ : ∀ j : Fin ⌊10 * Real.sqrt u⌋₊,
      (X₀ ∩ annularSector 0 (u - 1 / 2) u ⌊10 * Real.sqrt u⌋₊ j).Nonempty := by
    intro j
    obtain ⟨z, hzX, hzSec⟩ := hhit j
    refine ⟨z - z₀, ?_, ?_⟩
    · change z₀ + (z - z₀) ∈ X
      simpa [add_sub_cancel] using hzX
    · simpa [annularSector_def] using hzSec
  have hsub₀ := closedBall_zero_subset_tensionStep_of_annular_sector_hits hu hhit₀
  have hball_u : z₀ +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) u =
      Metric.closedBall z₀ u := by
    ext y
    simp only [mem_vadd_set, vadd_eq_add, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact ⟨fun ⟨w, hw, hwy⟩ ↦ by rw [← hwy, add_sub_cancel_left]; exact hw,
      fun hy ↦ ⟨y - z₀, hy, add_sub_cancel z₀ y⟩⟩
  have hset_eq : z₀ +ᵥ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u - 1) ∪
      ⋃ w ∈ X₀, Metric.closedBall w 1) =
      Metric.closedBall z₀ (u - 1) ∪ ⋃ z ∈ X, Metric.closedBall z 1 := by
    ext y
    simp only [mem_vadd_set, vadd_eq_add, mem_union, mem_iUnion, exists_prop,
      Metric.mem_closedBall, dist_eq_norm, sub_zero, X₀, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw | ⟨v, hvX, hvw⟩, rfl⟩
      · left; simpa [add_sub_cancel_left] using hw
      · right
        refine ⟨z₀ + v, hvX, ?_⟩
        have hdiff : (z₀ + w) - (z₀ + v) = w - v := by abel
        rwa [hdiff]
    · rintro (hy | ⟨z, hzX, hyz⟩)
      · exact ⟨y - z₀, Or.inl hy, add_sub_cancel z₀ y⟩
      · refine ⟨y - z₀, Or.inr ⟨z - z₀, ?_, ?_⟩, add_sub_cancel z₀ y⟩
        · simpa [add_sub_cancel] using hzX
        · have hdiff : (y - z₀) - (z - z₀) = y - z := by abel
          rwa [hdiff]
  rw [← hball_u, ← hset_eq, tensionStep_vadd]
  exact vadd_set_mono hsub₀

/-! ### Forbidden cone and annular intersection area (`Definition 2.6` and `Lemma 2.8`) -/

/-- The forbidden cone `F_ν(z₀) = {(x, y) ∈ ℝ² : |y - y₀| < |x - x₀|^((1 - ν) / 2)}`
around `z₀ = (x₀, y₀)`. -/
def forbiddenCone (ν : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 1 - z₀ 1| < |z 0 - z₀ 0| ^ ((1 - ν) / 2)}

/-- Defining equation for `forbiddenCone`. -/
theorem forbiddenCone_def (ν : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    forbiddenCone ν z₀ = {z | |z 1 - z₀ 1| < |z 0 - z₀ 0| ^ ((1 - ν) / 2)} := by
  simp only [forbiddenCone]

/-- Membership characterization for `forbiddenCone`. -/
@[simp]
theorem mem_forbiddenCone_iff {ν : ℝ} {z₀ z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ forbiddenCone ν z₀ ↔ |z 1 - z₀ 1| < |z 0 - z₀ 0| ^ ((1 - ν) / 2) := by
  simp only [forbiddenCone_def, mem_ofPred_eq]

/-- Every forbidden cone `forbiddenCone ν z₀` is Borel measurable. -/
@[measurability]
theorem measurableSet_forbiddenCone (ν : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (forbiddenCone ν z₀) := by
  have h1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1 - z₀ 1|) := by fun_prop
  have h2 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0 - z₀ 0| ^ ((1 - ν) / 2)) := by
    fun_prop
  rw [forbiddenCone_def]
  exact measurableSet_lt h1 h2

private def planeMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma volume_preserving_planeMeasEquiv :
    MeasurePreserving planeMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma volume_forbiddenCone_inter_annulus_zero_le
    {ν u : ℝ} (hν₁ : ν < 1) (hu : 16 ≤ u) (huν : u ^ (1 - ν) ≤ u - 3 / 4) :
    volume (annulus 0 (u - 1 / 2) u ∩ forbiddenCone ν 0) ≤
      ENNReal.ofReal (4 * u ^ ((1 - ν) / 2)) := by
  have hupos : 0 < u := by linarith
  have hexp_nonneg : 0 ≤ (1 - ν) / 2 := by linarith
  let h := u ^ ((1 - ν) / 2)
  have hh_nonneg : 0 ≤ h := Real.rpow_nonneg hupos.le _
  have hh_sq : h ^ 2 = u ^ (1 - ν) := by
    dsimp [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]
    congr 1
    ring
  let I₀ : Set ℝ := Set.Icc (-u) (-(u - 1)) ∪ Set.Icc (u - 1) u
  let I₁ : Set ℝ := Set.Icc (-h) h
  have hsub : annulus 0 (u - 1 / 2) u ∩ forbiddenCone ν 0 ⊆ planeMeasEquiv ⁻¹' (I₀ ×ˢ I₁) := by
    intro z ⟨hann, hcone⟩
    rw [mem_annulus_iff, sub_zero] at hann
    simp only [mem_forbiddenCone_iff, PiLp.zero_apply, sub_zero] at hcone
    have hnorm_sq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [sq_abs]
    have hz0_sq_le : z 0 ^ 2 ≤ u ^ 2 := by
      have : ‖z‖ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hann.2 2
      nlinarith [sq_nonneg (z 1)]
    have hz0_abs_le : |z 0| ≤ u := by
      have hsq : |z 0| ^ 2 ≤ u ^ 2 := by simpa [sq_abs] using hz0_sq_le
      nlinarith [abs_nonneg (z 0)]
    have hz1_abs_le : |z 1| ≤ h :=
      hcone.le.trans (Real.rpow_le_rpow (abs_nonneg _) hz0_abs_le hexp_nonneg)
    have hz1_sq_le : z 1 ^ 2 ≤ u ^ (1 - ν) := by
      have hsq : |z 1| ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz1_abs_le 2
      simpa [sq_abs, hh_sq] using hsq
    have hz0_sq_ge : (u - 1) ^ 2 ≤ z 0 ^ 2 := by
      have hlo : (u - 1 / 2) ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hann.1 2
      have halg : (u - 1) ^ 2 = (u - 1 / 2) ^ 2 - (u - 3 / 4) := by ring
      linarith
    have hz0_abs_ge : u - 1 ≤ |z 0| := by
      have hsq : (u - 1) ^ 2 ≤ |z 0| ^ 2 := by simpa [sq_abs] using hz0_sq_ge
      nlinarith [abs_nonneg (z 0)]
    simp only [mem_preimage, mem_prod, planeMeasEquiv, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply]
    refine ⟨?_, ?_⟩
    · dsimp [I₀]
      rcases le_total 0 (z 0) with h0 | h0
      · right
        rw [abs_of_nonneg h0] at hz0_abs_ge hz0_abs_le
        exact ⟨hz0_abs_ge, hz0_abs_le⟩
      · left
        rw [abs_of_nonpos h0] at hz0_abs_ge hz0_abs_le
        exact ⟨by linarith, by linarith⟩
    · dsimp [I₁]
      rw [abs_le] at hz1_abs_le
      exact hz1_abs_le
  have hI₀_vol : volume I₀ ≤ ENNReal.ofReal 2 := by
    calc
      volume I₀ ≤ volume (Set.Icc (-u) (-(u - 1))) + volume (Set.Icc (u - 1) u) :=
        measure_union_le _ _
      _ = ENNReal.ofReal (-(u - 1) - -u) + ENNReal.ofReal (u - (u - 1)) := by
        rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal 2 := by
        have h1 : -(u - 1) - -u = 1 := by ring
        have h2 : u - (u - 1) = 1 := by ring
        rw [h1, h2, ← ENNReal.ofReal_add zero_le_one zero_le_one]
        norm_num
  have hI₁_vol : volume I₁ = ENNReal.ofReal (2 * h) := by
    dsimp [I₁]
    rw [Real.volume_Icc]
    congr 1
    ring
  calc
    volume (annulus 0 (u - 1 / 2) u ∩ forbiddenCone ν 0) ≤
        volume (planeMeasEquiv ⁻¹' (I₀ ×ˢ I₁)) := measure_mono hsub
    _ = volume (I₀ ×ˢ I₁) :=
        volume_preserving_planeMeasEquiv.measure_preimage
          ((MeasurableSet.union measurableSet_Icc measurableSet_Icc).prod
            measurableSet_Icc).nullMeasurableSet
    _ = volume I₀ * volume I₁ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * h) := by
        rw [hI₁_vol]
        exact mul_le_mul_of_nonneg_right hI₀_vol zero_le
    _ = ENNReal.ofReal (4 * h) := by
        rw [← ENNReal.ofReal_mul zero_le_two]
        congr 1
        ring

/-- Upper bound on the Lebesgue area of the intersection of the outer annulus
`annulus z₀ (u - 1 / 2) u` with the forbidden cone `forbiddenCone ν z₀`. -/
theorem volume_forbiddenCone_inter_annulus_le (z₀ : EuclideanSpace ℝ (Fin 2))
    {ν u : ℝ} (_hν₀ : 0 < ν) (hν₁ : ν < 1) (hu : 16 ≤ u)
    (huν : u ^ (1 - ν) ≤ u - 3 / 4) :
    volume (annulus z₀ (u - 1 / 2) u ∩ forbiddenCone ν z₀) ≤
      ENNReal.ofReal (4 * u ^ ((1 - ν) / 2)) := by
  have heq : annulus z₀ (u - 1 / 2) u ∩ forbiddenCone ν z₀ =
      (fun z ↦ z - z₀) ⁻¹' (annulus 0 (u - 1 / 2) u ∩ forbiddenCone ν 0) := by
    ext z
    simp [annulus_def, forbiddenCone_def]
  have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - z₀) = fun z ↦ z + (-z₀) :=
    funext fun z ↦ sub_eq_add_neg z z₀
  rw [heq, hsub,
    measure_preimage_add_right volume (-z₀) (annulus 0 (u - 1 / 2) u ∩ forbiddenCone ν 0)]
  exact volume_forbiddenCone_inter_annulus_zero_le hν₁ hu huν

end Papers.arxiv_2606_17792
