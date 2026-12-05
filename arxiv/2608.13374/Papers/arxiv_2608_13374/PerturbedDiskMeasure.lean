module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13374.Defs
public import Papers.arxiv_2608_13374.DiskPerturbation

import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Perturbed Disk Signed Measures and Support Properties

This module constructs the normal-direction perturbed disk signed measure
$\lambda^{(\rho)}_{(u, z, r)} := \int_{-1}^1 g(s) (\tau_{s \rho u})_\# \lambda_{(u, z, r)}\,ds$
associated to a moment-vanishing weight function $g$ for `arXiv:2608.13374v1`, together with its
slab support, total variation, disk-nullity, and Lipschitz integral APIs.

## Main declarations

- `diskSlab`: closed cylindrical slab $D(u, z, r) + [-\rho, \rho] u$ carrying the
  perturbed disk measure and its difference with $\lambda_{(u, z, r)}$.
- `diskPerturbedPosMeasure`, `diskPerturbedNegMeasure`, `diskPerturbedSignedMeasure`: positive and
  negative shift-mixture measures and the signed measure $\lambda^{(\rho)}_{(u, z, r)}$, with
  set-evaluation, unit-mass, support, total variation, disk-nullity, and Lipschitz integral APIs.

## Source correspondence

- Section 2.2 (`\label{sec:sharp_prelim}`), Equation (2.11) and slab support inclusions:
  `diskSlab`, `diskPerturbedPosMeasure`, `diskPerturbedNegMeasure`,
  `diskPerturbedSignedMeasure`, `diskPerturbedSignedMeasure_univ`,
  `diskPerturbedSignedMeasure_sub_diskMeasure_univ`,
  `totalVariation_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero`,
  `totalVariation_diskPerturbedSignedMeasure_univ_le`,
  `totalVariation_diskPerturbedSignedMeasure_diskSet_eq_zero`,
  `totalVariation_diskPerturbedSignedMeasure_diskSet_nonparallel_eq_zero`,
  `integral_posPart_sub_negPart_diskPerturbedSignedMeasure_sub`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Nat Topology

namespace Papers.arxiv_2608_13374

/-! ### Cylindrical disk slabs and perturbed disk signed measures -/

section DiskSlab

/-- Closed cylindrical slab
$D(u, z, r) + [-\rho, \rho] u = \{y + (s \rho) u : y \in D(u, z, r),\, s \in [-1, 1]\}$
in `EuclideanSpace ℝ (Fin d)`. -/
def diskSlab (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ y ∈ diskSet d u z r, ∃ s ∈ Icc (-1 : ℝ) 1,
    x = y + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))}

/-- Definitional equation for `diskSlab`. -/
theorem diskSlab_def (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) :
    diskSlab d u z r ρ =
      {x | ∃ y ∈ diskSet d u z r, ∃ s ∈ Icc (-1 : ℝ) 1,
        x = y + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))} := by rw [diskSlab]

@[simp, grind =]
theorem mem_diskSlab_iff {d : ℕ} {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z x : EuclideanSpace ℝ (Fin d)} {r ρ : ℝ} :
    x ∈ diskSlab d u z r ρ ↔
      ∃ y ∈ diskSet d u z r, ∃ s ∈ Icc (-1 : ℝ) 1,
        x = y + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)) := by rw [diskSlab_def]; rfl

/-- `diskSet d u z r` is contained in `diskSlab d u z r ρ` (taking $s = 0$). -/
theorem diskSet_subset_diskSlab (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : diskSet d u z r ⊆ diskSlab d u z r ρ :=
  fun x hx ↦ ⟨x, hx, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- Compactness of `diskSlab`. -/
theorem isCompact_diskSlab (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : IsCompact (diskSlab d u z r ρ) := by
  have heq : diskSlab d u z r ρ =
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        p.1 + (p.2 * ρ) • (u : EuclideanSpace ℝ (Fin d))) ''
        (diskSet d u z r ×ˢ Icc (-1 : ℝ) 1) := by
    ext x; simp only [mem_diskSlab_iff, mem_image, Prod.exists, mem_prod]; tauto
  exact heq ▸ ((isCompact_diskSet d u z r).prod isCompact_Icc).image (by fun_prop)

/-- Closedness of `diskSlab`. -/
theorem isClosed_diskSlab (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : IsClosed (diskSlab d u z r ρ) :=
  (isCompact_diskSlab d u z r ρ).isClosed

/-- Boundedness of `diskSlab`. -/
theorem isBounded_diskSlab (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : Bornology.IsBounded (diskSlab d u z r ρ) :=
  (isCompact_diskSlab d u z r ρ).isBounded

/-- Measurability of `diskSlab`. -/
theorem measurableSet_diskSlab (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : MeasurableSet (diskSlab d u z r ρ) :=
  (isClosed_diskSlab d u z r ρ).measurableSet

/-- Every point of `diskSlab d u z r ρ` lies in the closed ball around `z` of radius `r + |ρ|`. -/
theorem diskSlab_subset_closedBall_center (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) :
    diskSlab d u z r ρ ⊆ Metric.closedBall z (r + |ρ|) := by
  rintro x ⟨y, hy, s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hy_norm : ‖y - z‖ ≤ r := (mem_diskSet_iff.mp hy).2
  have hs_abs : |s| ≤ 1 := abs_le.mpr hs
  calc ‖y + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)) - z‖
      = ‖(y - z) + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))‖ := by abel_nf
    _ ≤ ‖y - z‖ + ‖(s * ρ) • (u : EuclideanSpace ℝ (Fin d))‖ := norm_add_le _ _
    _ = ‖y - z‖ + |s| * |ρ| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_eq_of_mem_sphere u, mul_one]
    _ ≤ r + 1 * |ρ| := by gcongr
    _ = r + |ρ| := by ring

/-- When `‖z‖ ≤ 1 / 4`, `0 ≤ ρ`, and `r + ρ ≤ 3 / 4`, the slab `diskSlab d u z r ρ` is
contained in the unit ball `Metric.closedBall 0 1`. -/
theorem diskSlab_subset_closedBall_zero_one (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ 1 / 4)
    {r ρ : ℝ} (hρ : 0 ≤ ρ) (hrρ : r + ρ ≤ 3 / 4) :
    diskSlab d u z r ρ ⊆ Metric.closedBall 0 1 := by
  intro x hx
  have hx' := diskSlab_subset_closedBall_center d u z r ρ hx
  rw [Metric.mem_closedBall, dist_eq_norm, abs_of_nonneg hρ] at hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
    _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (r + ρ) + 1 / 4 := add_le_add hx' hz
    _ ≤ 1 := by linarith

end DiskSlab

section PerturbedSignedMeasure

private def diskShiftMap (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ρ : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  p.1 + (p.2 * ρ) • (u : EuclideanSpace ℝ (Fin d))

@[fun_prop]
private lemma measurable_diskShiftMap (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ρ : ℝ) :
    Measurable (diskShiftMap d u ρ) := by unfold diskShiftMap; fun_prop

private def shiftWeightMeasure (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (max (w s) 0))

private lemma shiftWeightMeasure_univ_eq_ofReal_integral {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc (-1 : ℝ) 1)) :
    shiftWeightMeasure w Set.univ = ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, max (w s) 0) := by
  have hw_max : IntegrableOn (fun s ↦ max (w s) 0) (Icc (-1 : ℝ) 1) :=
    hw.sup (integrableOn_const (by simp))
  rw [shiftWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_max
      (Filter.Eventually.of_forall fun s ↦ le_max_right (w s) 0)]

private lemma isFiniteMeasure_shiftWeightMeasure {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc (-1 : ℝ) 1)) : IsFiniteMeasure (shiftWeightMeasure w) :=
  ⟨by rw [shiftWeightMeasure_univ_eq_ofReal_integral hw]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_shiftWeightMeasure {w : ℝ → ℝ} (hw : IntegrableOn w (Icc (-1 : ℝ) 1))
    (k : ℝ → ℝ) : ∫ s, k s ∂shiftWeightMeasure w = ∫ s in Icc (-1 : ℝ) 1, max (w s) 0 * k s := by
  have hw_max : IntegrableOn (fun s ↦ max (w s) 0) (Icc (-1 : ℝ) 1) :=
    hw.sup (integrableOn_const (by simp))
  rw [shiftWeightMeasure, integral_withDensity_eq_integral_toReal_smul₀
      hw_max.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right (w s) 0)]

/-- Positive shift-mixture measure
$\int_{-1}^1 \max(g(s), 0)\,(\tau_{s \rho u})_\# \lambda_{(u, z, r)}\,ds$ on
`EuclideanSpace ℝ (Fin d)`. -/
def diskPerturbedPosMeasure (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((diskMeasure d hd u z r hr).prod
    ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun s ↦ ENNReal.ofReal (max (g s) 0)))).map
    (fun p ↦ p.1 + (p.2 * ρ) • (u : EuclideanSpace ℝ (Fin d)))

/-- Definitional equation for `diskPerturbedPosMeasure`. -/
theorem diskPerturbedPosMeasure_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedPosMeasure d hd g u z r hr ρ =
      ((diskMeasure d hd u z r hr).prod
        ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
          (fun s ↦ ENNReal.ofReal (max (g s) 0)))).map
        (fun p ↦ p.1 + (p.2 * ρ) • (u : EuclideanSpace ℝ (Fin d))) := by
  rw [diskPerturbedPosMeasure]

/-- Negative shift-mixture measure
$\int_{-1}^1 \max(-g(s), 0)\,(\tau_{s \rho u})_\# \lambda_{(u, z, r)}\,ds$ on
`EuclideanSpace ℝ (Fin d)`. -/
def diskPerturbedNegMeasure (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((diskMeasure d hd u z r hr).prod
    ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun s ↦ ENNReal.ofReal (max (-g s) 0)))).map
    (fun p ↦ p.1 + (p.2 * ρ) • (u : EuclideanSpace ℝ (Fin d)))

/-- Definitional equation for `diskPerturbedNegMeasure`. -/
theorem diskPerturbedNegMeasure_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedNegMeasure d hd g u z r hr ρ =
      ((diskMeasure d hd u z r hr).prod
        ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
          (fun s ↦ ENNReal.ofReal (max (-g s) 0)))).map
        (fun p ↦ p.1 + (p.2 * ρ) • (u : EuclideanSpace ℝ (Fin d))) := by
  rw [diskPerturbedNegMeasure]

private lemma diskPerturbedPosMeasure_eq_map_shiftWeight (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedPosMeasure d hd g u z r hr ρ =
      ((diskMeasure d hd u z r hr).prod (shiftWeightMeasure g)).map (diskShiftMap d u ρ) := by
  rw [diskPerturbedPosMeasure_def]; rfl

private lemma diskPerturbedNegMeasure_eq_map_shiftWeight (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedNegMeasure d hd g u z r hr ρ =
      ((diskMeasure d hd u z r hr).prod (shiftWeightMeasure (-g))).map (diskShiftMap d u ρ) := by
  rw [diskPerturbedNegMeasure_def]; rfl

private lemma shiftWeight_map_univ (d : ℕ) (hd : 2 ≤ d) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    ((diskMeasure d hd u z r hr).prod (shiftWeightMeasure w)).map (diskShiftMap d u ρ) Set.univ =
      ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, max (w s) 0) := by
  let _ := isFiniteMeasure_shiftWeightMeasure hw
  rw [Measure.map_apply (measurable_diskShiftMap d u ρ) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    shiftWeightMeasure_univ_eq_ofReal_integral hw]

/-- Total mass of `diskPerturbedPosMeasure` when `g` is integrable on `[-1, 1]`. -/
theorem diskPerturbedPosMeasure_univ (d : ℕ) (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedPosMeasure d hd g u z r hr ρ Set.univ =
      ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, max (g s) 0) := by
  rw [diskPerturbedPosMeasure_eq_map_shiftWeight, shiftWeight_map_univ d hd hg]

/-- Total mass of `diskPerturbedNegMeasure` when `g` is integrable on `[-1, 1]`. -/
theorem diskPerturbedNegMeasure_univ (d : ℕ) (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedNegMeasure d hd g u z r hr ρ Set.univ =
      ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, max (-g s) 0) := by
  rw [diskPerturbedNegMeasure_eq_map_shiftWeight, shiftWeight_map_univ d hd hg.neg]; rfl

/-- Finiteness of `diskPerturbedPosMeasure` for a moment-vanishing weight function `g`. -/
theorem isFiniteMeasure_diskPerturbedPosMeasure (d : ℕ) (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    IsFiniteMeasure (diskPerturbedPosMeasure d hd g u z r hr ρ) :=
  ⟨by rw [diskPerturbedPosMeasure_univ d hd hg.integrableOn_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- Finiteness of `diskPerturbedNegMeasure` for a moment-vanishing weight function `g`. -/
theorem isFiniteMeasure_diskPerturbedNegMeasure (d : ℕ) (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    IsFiniteMeasure (diskPerturbedNegMeasure d hd g u z r hr ρ) :=
  ⟨by rw [diskPerturbedNegMeasure_univ d hd hg.integrableOn_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- The perturbed disk signed measure
$\lambda^{(\rho)}_{(u, z, r)} := \int_{-1}^1 g(s)\,(\tau_{s \rho u})_\# \lambda_{(u, z, r)}\,ds$
on `EuclideanSpace ℝ (Fin d)`, defined as the difference of the positive and negative shift-mixture
measures associated to `g`. -/
def diskPerturbedSignedMeasure (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  (diskPerturbedPosMeasure d hd g u z r hr ρ).toSignedMeasure -
    (diskPerturbedNegMeasure d hd g u z r hr ρ).toSignedMeasure

/-- Definitional equation for `diskPerturbedSignedMeasure`. -/
theorem diskPerturbedSignedMeasure_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ =
      let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
      let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
      (diskPerturbedPosMeasure d hd g u z r hr ρ).toSignedMeasure -
        (diskPerturbedNegMeasure d hd g u z r hr ρ).toSignedMeasure := by
  rw [diskPerturbedSignedMeasure]

private lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg]

private lemma max_add_max_neg (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (by linarith), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_add, abs_of_neg (by linarith)]

/-- Set evaluation formula for `diskPerturbedSignedMeasure` on any measurable set
`A`: $\lambda^{(\rho)}_{(u, z, r)}(A) = \int_{-1}^1 g(s)\,
((\tau_{s \rho u})_\# \lambda_{(u, z, r)})(A)\,ds$. -/
theorem diskPerturbedSignedMeasure_apply (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ A =
      ∫ s in Icc (-1 : ℝ) 1, g s *
        (((diskMeasure d hd u z r hr).map
          (fun x ↦ x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) A).toReal := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  have hmeas_pre : MeasurableSet (diskShiftMap d u ρ ⁻¹' A) :=
    hA.preimage (measurable_diskShiftMap d u ρ)
  let m : ℝ → ℝ := fun s ↦
    (((diskMeasure d hd u z r hr).map
      (fun x ↦ x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) A).toReal
  have hm_eq : ∀ s : ℝ,
      (diskMeasure d hd u z r hr ((fun x ↦ (x, s)) ⁻¹' (diskShiftMap d u ρ ⁻¹' A))).toReal =
        m s := fun s ↦ by dsimp only [m]; rw [Measure.map_apply (by fun_prop) hA]; rfl
  have hm_meas : Measurable m := by
    simpa only [hm_eq] using
      (measurable_measure_prodMk_right (μ := diskMeasure d hd u z r hr) hmeas_pre).ennreal_toReal
  have hm_bound : ∀ s : ℝ, ‖m s‖ ≤ 1 := fun s ↦ by
    have : IsProbabilityMeasure ((diskMeasure d hd u z r hr).map
        (fun x ↦ x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).2
        inferInstance
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (s := A))
  have h_eval : ∀ (w : ℝ → ℝ) (hw : IntegrableOn w (Icc (-1 : ℝ) 1)),
      (((diskMeasure d hd u z r hr).prod (shiftWeightMeasure w)).map
        (diskShiftMap d u ρ) A).toReal = ∫ s in Icc (-1 : ℝ) 1, max (w s) 0 * m s := by
    intro w hw; let _ := isFiniteMeasure_shiftWeightMeasure hw
    rw [Measure.map_apply (measurable_diskShiftMap d u ρ) hA, Measure.prod_apply_symm hmeas_pre]
    have hm_int : Integrable m (shiftWeightMeasure w) :=
      Integrable.of_bound hm_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hm_bound)
    have hlin : (∫⁻ s, diskMeasure d hd u z r hr
        ((fun x ↦ (x, s)) ⁻¹' (diskShiftMap d u ρ ⁻¹' A)) ∂shiftWeightMeasure w) =
        ENNReal.ofReal (∫ s, m s ∂shiftWeightMeasure w) := by
      rw [ofReal_integral_eq_lintegral_ofReal hm_int
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      refine lintegral_congr fun s ↦ ?_
      dsimp [m]; rw [ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.map_apply (by fun_prop) hA]
      rfl
    rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      integral_shiftWeightMeasure hw m]
  rw [diskPerturbedSignedMeasure_def, Measure.toSignedMeasure_sub_apply hA,
    measureReal_def, measureReal_def, diskPerturbedPosMeasure_eq_map_shiftWeight d hd g,
    diskPerturbedNegMeasure_eq_map_shiftWeight d hd g,
    h_eval g hg.integrableOn_Icc, h_eval (-g) hg.integrableOn_Icc.neg]
  have hint : ∀ (w : ℝ → ℝ) (hw : Continuous w),
      IntegrableOn (fun s ↦ max (w s) 0 * m s) (Icc (-1 : ℝ) 1) := fun w hw ↦ by
    refine Integrable.mono' (hw.abs.integrableOn_Icc)
      ((hw.max continuous_const).aestronglyMeasurable.mul hm_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (le_max_right (w s) 0)]
    calc max (w s) 0 * ‖m s‖ ≤ max (w s) 0 * 1 := by gcongr; exact hm_bound s
      _ ≤ |w s| := by rw [mul_one]; exact max_le (le_abs_self _) (abs_nonneg _)
  rw [← integral_sub (hint g hg.continuous) (hint (-g) hg.continuous.neg)]
  refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ ?_)
  change max (g s) 0 * m s - max (-g s) 0 * m s = g s * m s
  rw [← sub_mul, max_sub_max_neg]

/-- Unit total mass $\lambda^{(\rho)}_{(u, z, r)}(\mathbb{R}^d) = 1$. -/
@[simp, grind =]
theorem diskPerturbedSignedMeasure_univ (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ Set.univ = 1 := by
  rw [diskPerturbedSignedMeasure_apply d hd g hg u z r hr ρ MeasurableSet.univ]
  have hprob : ∀ s : ℝ,
      (((diskMeasure d hd u z r hr).map
        (fun x ↦ x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) Set.univ).toReal = 1 := fun s ↦ by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ,
      ENNReal.toReal_one]
  simp_rw [hprob, mul_one]; exact hg.integral_eq_one

/-- Zero total mass of the perturbation difference
$(\lambda^{(\rho)}_{(u, z, r)} - \lambda_{(u, z, r)})(\mathbb{R}^d) = 0$. -/
@[grind =]
theorem diskPerturbedSignedMeasure_sub_diskMeasure_univ (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure) Set.univ = 0 := by
  rw [_root_.sub_apply, diskPerturbedSignedMeasure_univ,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def, measure_univ,
    ENNReal.toReal_one, sub_self]

/-- `diskPerturbedPosMeasure` assigns mass `0` to the complement of `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem diskPerturbedPosMeasure_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedPosMeasure d hd g u z r hr ρ (diskSlab d u z r ρ)ᶜ = 0 := by
  let _ : IsFiniteMeasure (shiftWeightMeasure g) := isFiniteMeasure_shiftWeightMeasure hg
  rw [diskPerturbedPosMeasure_eq_map_shiftWeight,
    Measure.map_apply (measurable_diskShiftMap d u ρ) (measurableSet_diskSlab d u z r ρ).compl]
  have hsub : diskShiftMap d u ρ ⁻¹' (diskSlab d u z r ρ)ᶜ ⊆
      (diskSet d u z r)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Icc (-1 : ℝ) 1)ᶜ := by
    rintro ⟨y, s⟩ hys
    simp only [mem_preimage, mem_compl_iff, mem_diskSlab_iff, diskShiftMap] at hys
    by_cases hy : y ∈ diskSet d u z r
    · exact Or.inr ⟨trivial, fun hs ↦ hys ⟨y, hy, s, hs, rfl⟩⟩
    · exact Or.inl ⟨hy, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, diskMeasure_compl_diskSet_eq_zero, zero_mul]
  · rw [Measure.prod_prod, shiftWeightMeasure, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- `diskPerturbedNegMeasure` assigns mass `0` to the complement of `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem diskPerturbedNegMeasure_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedNegMeasure d hd g u z r hr ρ (diskSlab d u z r ρ)ᶜ = 0 :=
  diskPerturbedPosMeasure_compl_diskSlab_eq_zero d hd (-g) hg.neg u z r hr ρ

private lemma totalVariation_le_add_of_eq_toSignedMeasure_sub {X : Type*} [MeasurableSpace X]
    {σ : SignedMeasure X} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hσ : σ = μ.toSignedMeasure - ν.toSignedMeasure) : σ.totalVariation ≤ μ + ν := by
  subst hσ
  rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

private lemma diskPerturbedSignedMeasure_sub_eq (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    [IsFiniteMeasure (diskPerturbedPosMeasure d hd g u z r hr ρ)]
    [IsFiniteMeasure (diskPerturbedNegMeasure d hd g u z r hr ρ)] :
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure =
      (diskPerturbedPosMeasure d hd g u z r hr ρ).toSignedMeasure -
        (diskPerturbedNegMeasure d hd g u z r hr ρ +
          diskMeasure d hd u z r hr).toSignedMeasure := by
  rw [Measure.toSignedMeasure_add, diskPerturbedSignedMeasure_def, sub_sub]

/-- The total variation of `diskPerturbedSignedMeasure` is bounded above by the sum of
`diskPerturbedPosMeasure` and `diskPerturbedNegMeasure`. -/
theorem totalVariation_diskPerturbedSignedMeasure_le (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).totalVariation ≤
      diskPerturbedPosMeasure d hd g u z r hr ρ +
        diskPerturbedNegMeasure d hd g u z r hr ρ := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  exact totalVariation_le_add_of_eq_toSignedMeasure_sub rfl

private lemma ofReal_pos_add_neg_integral_eq {g : ℝ → ℝ} (hg : Continuous g) :
    ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, max (g s) 0) +
      ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, max (-g s) 0) =
      ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, |g s|) := by
  have hpos_int : IntegrableOn (fun s ↦ max (g s) 0) (Icc (-1 : ℝ) 1) :=
    (hg.max continuous_const).integrableOn_Icc
  have hneg_int : IntegrableOn (fun s ↦ max (-g s) 0) (Icc (-1 : ℝ) 1) :=
    (hg.neg.max continuous_const).integrableOn_Icc
  rw [← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Icc fun s _ ↦ le_max_right (g s) 0)
      (setIntegral_nonneg measurableSet_Icc fun s _ ↦ le_max_right (-g s) 0),
    ← integral_add hpos_int hneg_int]
  simp_rw [max_add_max_neg]

/-- Total variation upper bound
$|\lambda^{(\rho)}_{(u, z, r)}|(\mathbb{R}^d) \le \int_{-1}^1 |g(s)|\,ds$. -/
theorem totalVariation_diskPerturbedSignedMeasure_univ_le (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).totalVariation Set.univ ≤
      ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, |g s|) := by
  refine (totalVariation_diskPerturbedSignedMeasure_le d hd g hg u z r hr ρ Set.univ).trans ?_
  rw [add_apply, diskPerturbedPosMeasure_univ d hd hg.integrableOn_Icc,
    diskPerturbedNegMeasure_univ d hd hg.integrableOn_Icc,
    ofReal_pos_add_neg_integral_eq hg.continuous]

/-- Total variation upper bound for the difference
$|\lambda^{(\rho)}_{(u, z, r)} - \lambda_{(u, z, r)}|(\mathbb{R}^d) \le
1 + \int_{-1}^1 |g(s)|\,ds$. -/
theorem totalVariation_diskPerturbedSignedMeasure_sub_univ_le (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure).totalVariation Set.univ ≤
      1 + ENNReal.ofReal (∫ s in Icc (-1 : ℝ) 1, |g s|) := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  refine (totalVariation_le_add_of_eq_toSignedMeasure_sub
    (diskPerturbedSignedMeasure_sub_eq d hd g hg u z r hr ρ) Set.univ).trans ?_
  rw [add_apply, add_apply, diskPerturbedPosMeasure_univ d hd hg.integrableOn_Icc,
    diskPerturbedNegMeasure_univ d hd hg.integrableOn_Icc, measure_univ,
    ← ofReal_pos_add_neg_integral_eq hg.continuous]
  abel_nf; rfl

/-- The total variation of `diskPerturbedSignedMeasure` vanishes outside `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem totalVariation_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).totalVariation
      (diskSlab d u z r ρ)ᶜ = 0 := by
  refine nonpos_iff_eq_zero.mp
    ((totalVariation_diskPerturbedSignedMeasure_le d hd g hg u z r hr ρ _).trans ?_)
  rw [add_apply, diskPerturbedPosMeasure_compl_diskSlab_eq_zero d hd g hg.integrableOn_Icc,
    diskPerturbedNegMeasure_compl_diskSlab_eq_zero d hd g hg.integrableOn_Icc, add_zero]

/-- Positive Jordan part of `diskPerturbedSignedMeasure` vanishes outside `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem posPart_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).toJordanDecomposition.posPart
      (diskSlab d u z r ρ)ᶜ = 0 := by
  have h := totalVariation_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero d hd g hg u z r hr ρ
  rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at h; exact h.1

/-- Negative Jordan part of `diskPerturbedSignedMeasure` vanishes outside `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem negPart_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).toJordanDecomposition.negPart
      (diskSlab d u z r ρ)ᶜ = 0 := by
  have h := totalVariation_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero d hd g hg u z r hr ρ
  rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at h; exact h.2

/-- The total variation of `diskPerturbedSignedMeasure - diskMeasure.toSignedMeasure` vanishes
outside `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem totalVariation_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure).totalVariation
      (diskSlab d u z r ρ)ᶜ = 0 := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  refine nonpos_iff_eq_zero.mp
    ((totalVariation_le_add_of_eq_toSignedMeasure_sub
      (diskPerturbedSignedMeasure_sub_eq d hd g hg u z r hr ρ) _).trans ?_)
  have hdisk_compl : diskMeasure d hd u z r hr (diskSlab d u z r ρ)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (diskSet_subset_diskSlab d u z r ρ))
      (diskMeasure_compl_diskSet_eq_zero d hd u z r hr)
  rw [add_apply, add_apply,
    diskPerturbedPosMeasure_compl_diskSlab_eq_zero d hd g hg.integrableOn_Icc,
    diskPerturbedNegMeasure_compl_diskSlab_eq_zero d hd g hg.integrableOn_Icc,
    hdisk_compl, add_zero, add_zero]

/-- Positive Jordan part of `diskPerturbedSignedMeasure - diskMeasure.toSignedMeasure` vanishes
outside `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem posPart_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure).toJordanDecomposition.posPart
      (diskSlab d u z r ρ)ᶜ = 0 := by
  have h := totalVariation_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero
    d hd g hg u z r hr ρ
  rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at h; exact h.1

/-- Negative Jordan part of `diskPerturbedSignedMeasure - diskMeasure.toSignedMeasure` vanishes
outside `diskSlab d u z r ρ`. -/
@[simp, grind =]
theorem negPart_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure).toJordanDecomposition.negPart
      (diskSlab d u z r ρ)ᶜ = 0 := by
  have h := totalVariation_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero
    d hd g hg u z r hr ρ
  rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at h; exact h.2

private lemma ae_mem_of_measure_compl_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (h : μ sᶜ = 0) : ∀ᵐ x ∂μ, x ∈ s := ae_iff.mpr h

/-- Finite `p`-moment of `diskMeasure`. -/
theorem hasFiniteMoment_diskMeasure (p : ℝ≥0∞) (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    TauCeti.HasFiniteMoment p (diskMeasure d hd u z r hr) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isCompact_diskSet d u z r).isBounded
    (ae_mem_of_measure_compl_eq_zero (diskMeasure_compl_diskSet_eq_zero d hd u z r hr))

/-- Finite `p`-moment of `diskPerturbedPosMeasure`. -/
theorem hasFiniteMoment_diskPerturbedPosMeasure (p : ℝ≥0∞) (d : ℕ) (hd : 2 ≤ d)
    {g : ℝ → ℝ} (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    TauCeti.HasFiniteMoment p (diskPerturbedPosMeasure d hd g u z r hr ρ) := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_diskSlab d u z r ρ)
    (ae_mem_of_measure_compl_eq_zero
      (diskPerturbedPosMeasure_compl_diskSlab_eq_zero d hd g hg.integrableOn_Icc u z r hr ρ))

/-- Finite `p`-moment of `diskPerturbedNegMeasure`. -/
theorem hasFiniteMoment_diskPerturbedNegMeasure (p : ℝ≥0∞) (d : ℕ) (hd : 2 ≤ d)
    {g : ℝ → ℝ} (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    TauCeti.HasFiniteMoment p (diskPerturbedNegMeasure d hd g u z r hr ρ) := by
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_diskSlab d u z r ρ)
    (ae_mem_of_measure_compl_eq_zero
      (diskPerturbedNegMeasure_compl_diskSlab_eq_zero d hd g hg.integrableOn_Icc u z r hr ρ))

/-- Finite `p`-moment of the total variation of `diskPerturbedSignedMeasure`. -/
theorem hasFiniteMoment_totalVariation_diskPerturbedSignedMeasure (p : ℝ≥0∞) (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    TauCeti.HasFiniteMoment p
      (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).totalVariation :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_diskSlab d u z r ρ)
    (ae_mem_of_measure_compl_eq_zero
      (totalVariation_diskPerturbedSignedMeasure_compl_diskSlab_eq_zero d hd g hg u z r hr ρ))

/-- Finite `p`-moment of the total variation of
`diskPerturbedSignedMeasure - diskMeasure.toSignedMeasure`. -/
theorem hasFiniteMoment_totalVariation_diskPerturbedSignedMeasure_sub (p : ℝ≥0∞) (d : ℕ)
    (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    TauCeti.HasFiniteMoment p
      (diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
        (diskMeasure d hd u z r hr).toSignedMeasure).totalVariation :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_diskSlab d u z r ρ)
    (ae_mem_of_measure_compl_eq_zero
      (totalVariation_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero d hd g hg u z r hr ρ))

/-- For `ρ ≠ 0`, `diskPerturbedPosMeasure` assigns mass `0` to the base disk `diskSet d u z r`. -/
theorem diskPerturbedPosMeasure_diskSet_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    diskPerturbedPosMeasure d hd g u z r hr ρ (diskSet d u z r) = 0 := by
  let _ : IsFiniteMeasure (shiftWeightMeasure g) := isFiniteMeasure_shiftWeightMeasure hg
  rw [diskPerturbedPosMeasure_eq_map_shiftWeight,
    Measure.map_apply (measurable_diskShiftMap d u ρ) (measurableSet_diskSet d u z r)]
  have hsub : diskShiftMap d u ρ ⁻¹' diskSet d u z r ⊆
      (diskSet d u z r)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ ({0} : Set ℝ) := by
    rintro ⟨y, s⟩ hys; simp only [mem_preimage, mem_diskSet_iff, diskShiftMap] at hys
    by_cases hy : y ∈ diskSet d u z r
    · refine Or.inr ⟨trivial, ?_⟩
      have hcalc : ⟪(u : EuclideanSpace ℝ (Fin d)),
          y + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)) - z⟫_ℝ = s * ρ := by
        rw [show y + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)) - z =
              (y - z) + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)) by abel,
          inner_add_right, real_inner_smul_right, (mem_diskSet_iff.mp hy).1,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]; ring
      exact (mul_eq_zero.mp (hcalc.symm.trans hys.1)).resolve_right hρ
    · exact Or.inl ⟨hy, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, diskMeasure_compl_diskSet_eq_zero, zero_mul]
  · rw [Measure.prod_prod, shiftWeightMeasure, withDensity_apply _ (measurableSet_singleton 0)]
    have h0 : (volume.restrict (Icc (-1 : ℝ) 1)) ({0} : Set ℝ) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure, mul_zero]

/-- For `ρ ≠ 0`, `diskPerturbedNegMeasure` assigns mass `0` to the base disk `diskSet d u z r`. -/
theorem diskPerturbedNegMeasure_diskSet_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    diskPerturbedNegMeasure d hd g u z r hr ρ (diskSet d u z r) = 0 :=
  diskPerturbedPosMeasure_diskSet_eq_zero d hd (-g) hg.neg u z r hr hρ

/-- For `ρ ≠ 0`, the total variation of `diskPerturbedSignedMeasure` assigns mass `0` to
`diskSet d u z r`. -/
theorem totalVariation_diskPerturbedSignedMeasure_diskSet_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).totalVariation (diskSet d u z r) = 0 := by
  refine nonpos_iff_eq_zero.mp
    ((totalVariation_diskPerturbedSignedMeasure_le d hd g hg u z r hr ρ _).trans ?_)
  rw [add_apply, diskPerturbedPosMeasure_diskSet_eq_zero d hd g hg.integrableOn_Icc u z r hr hρ,
    diskPerturbedNegMeasure_diskSet_eq_zero d hd g hg.integrableOn_Icc u z r hr hρ, add_zero]

/-- For `ρ ≠ 0`, `diskPerturbedSignedMeasure` assigns `0` to `diskSet d u z r`. -/
theorem diskPerturbedSignedMeasure_diskSet_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ (diskSet d u z r) = 0 :=
  SignedMeasure.null_of_totalVariation_zero _
    (totalVariation_diskPerturbedSignedMeasure_diskSet_eq_zero d hd g hg u z r hr hρ)

/-- Non-parallel disk nullity for `diskPerturbedPosMeasure`: when `v ≠ u ∧ v ≠ -u`, the shifted
mixture assigns mass `0` to `diskSet d v w r'`. -/
theorem diskPerturbedPosMeasure_diskSet_nonparallel_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hvu : v ≠ u ∧ v ≠ -u)
    (z w : EuclideanSpace ℝ (Fin d)) (r r' : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedPosMeasure d hd g u z r hr ρ (diskSet d v w r') = 0 := by
  let _ : IsFiniteMeasure (shiftWeightMeasure g) := isFiniteMeasure_shiftWeightMeasure hg
  have hmeas_hyp : MeasurableSet
      {y : EuclideanSpace ℝ (Fin d) | ⟪(v : EuclideanSpace ℝ (Fin d)), y - w⟫_ℝ = 0} :=
    (isClosed_eq (continuous_const.inner (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  refine measure_mono_null (s := diskSet d v w r')
    (t := {y : EuclideanSpace ℝ (Fin d) | ⟪(v : EuclideanSpace ℝ (Fin d)), y - w⟫_ℝ = 0})
    (fun y hy ↦ (mem_diskSet_iff.mp hy).1) ?_
  rw [diskPerturbedPosMeasure_eq_map_shiftWeight,
    Measure.map_apply (measurable_diskShiftMap d u ρ) hmeas_hyp,
    Measure.prod_apply_symm (hmeas_hyp.preimage (measurable_diskShiftMap d u ρ))]
  have hzero : ∀ s : ℝ, diskMeasure d hd u z r hr
      ((fun x ↦ (x, s)) ⁻¹' (diskShiftMap d u ρ ⁻¹'
        {y : EuclideanSpace ℝ (Fin d) | ⟪(v : EuclideanSpace ℝ (Fin d)), y - w⟫_ℝ = 0})) = 0 := by
    intro s; have hmap := diskMeasure_inter_nonparallel_eq_zero d hd u v hvu z w r hr (s * ρ)
    rwa [Measure.map_apply (by fun_prop) hmeas_hyp] at hmap
  simpa using lintegral_congr hzero

/-- Non-parallel disk nullity for `diskPerturbedNegMeasure`: when `v ≠ u ∧ v ≠ -u`, the shifted
mixture assigns mass `0` to `diskSet d v w r'`. -/
theorem diskPerturbedNegMeasure_diskSet_nonparallel_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc (-1 : ℝ) 1))
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hvu : v ≠ u ∧ v ≠ -u)
    (z w : EuclideanSpace ℝ (Fin d)) (r r' : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedNegMeasure d hd g u z r hr ρ (diskSet d v w r') = 0 :=
  diskPerturbedPosMeasure_diskSet_nonparallel_eq_zero d hd (-g) hg.neg u v hvu z w r r' hr ρ

/-- Non-parallel disk nullity for the total variation of `diskPerturbedSignedMeasure`. -/
theorem totalVariation_diskPerturbedSignedMeasure_diskSet_nonparallel_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hvu : v ≠ u ∧ v ≠ -u)
    (z w : EuclideanSpace ℝ (Fin d)) (r r' : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (diskPerturbedSignedMeasure d hd g hg u z r hr ρ).totalVariation (diskSet d v w r') = 0 := by
  refine nonpos_iff_eq_zero.mp
    ((totalVariation_diskPerturbedSignedMeasure_le d hd g hg u z r hr ρ _).trans ?_)
  rw [add_apply,
    diskPerturbedPosMeasure_diskSet_nonparallel_eq_zero d hd g hg.integrableOn_Icc
      u v hvu z w r r' hr ρ,
    diskPerturbedNegMeasure_diskSet_nonparallel_eq_zero d hd g hg.integrableOn_Icc
      u v hvu z w r r' hr ρ, add_zero]

/-- Non-parallel disk nullity for `diskPerturbedSignedMeasure`. -/
theorem diskPerturbedSignedMeasure_diskSet_nonparallel_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hvu : v ≠ u ∧ v ≠ -u)
    (z w : EuclideanSpace ℝ (Fin d)) (r r' : ℝ) (hr : 0 < r) (ρ : ℝ) :
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ (diskSet d v w r') = 0 :=
  SignedMeasure.null_of_totalVariation_zero _
    (totalVariation_diskPerturbedSignedMeasure_diskSet_nonparallel_eq_zero
      d hd g hg u v hvu z w r r' hr ρ)

private lemma integral_posPart_sub_negPart_of_sub {X : Type*} [MeasurableSpace X]
    {σ : SignedMeasure X} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hσ : σ = μ.toSignedMeasure - ν.toSignedMeasure) {f : X → ℝ}
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart =
      ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  subst hσ
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have hsub := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ) (ν := ν)
  have hadd_sm : ((μ - ν) + ν).toSignedMeasure = ((ν - μ) + μ).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, add_comm (ν - μ).toSignedMeasure]
    exact (sub_eq_sub_iff_add_eq_add.mp hsub).symm
  have hint := congr_arg (fun κ : Measure X ↦ ∫ x, f x ∂κ)
    (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hadd_sm)
  rw [integral_add_measure (hfμ.mono_measure Measure.sub_le) hfν,
    integral_add_measure (hfν.mono_measure Measure.sub_le) hfμ] at hint
  linarith

private lemma integrable_prod_shiftWeight {d : ℕ} (hd : 2 ≤ d)
    {w : ℝ → ℝ} (hw : Continuous w) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f (diskShiftMap d u ρ p))
      ((diskMeasure d hd u z r hr).prod (shiftWeightMeasure w)) := by
  let _ := isFiniteMeasure_shiftWeightMeasure hw.integrableOn_Icc
  have hcompl : (((diskMeasure d hd u z r hr).prod (shiftWeightMeasure w)).map
      (diskShiftMap d u ρ)) (diskSlab d u z r ρ)ᶜ = 0 := by
    simpa only [diskPerturbedPosMeasure_eq_map_shiftWeight] using
      diskPerturbedPosMeasure_compl_diskSlab_eq_zero d hd w hw.integrableOn_Icc u z r hr ρ
  have hpos_mom : TauCeti.HasFiniteMoment 1
      (((diskMeasure d hd u z r hr).prod (shiftWeightMeasure w)).map (diskShiftMap d u ρ)) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_diskSlab d u z r ρ)
      (ae_mem_of_measure_compl_eq_zero hcompl)
  exact (integrable_map_measure hf.continuous.aestronglyMeasurable
    (measurable_diskShiftMap d u ρ).aemeasurable).mp (hpos_mom.integrable_of_lipschitzWith hf)

private lemma integral_shiftWeight_sub_neg {d : ℕ} {g : ℝ → ℝ}
    (hg : Continuous g) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (ρ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf_cont : Continuous f) (x : EuclideanSpace ℝ (Fin d)) :
    let _ := isFiniteMeasure_shiftWeightMeasure hg.integrableOn_Icc
    let _ := isFiniteMeasure_shiftWeightMeasure hg.integrableOn_Icc.neg
    (∫ y : ℝ, f (diskShiftMap d u ρ (x, y)) ∂shiftWeightMeasure g) -
      (∫ y : ℝ, f (diskShiftMap d u ρ (x, y)) ∂shiftWeightMeasure (-g)) =
      ∫ s in Icc (-1 : ℝ) 1, g s * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))) := by
  have hx_cont : Continuous (fun s : ℝ ↦ f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) :=
    hf_cont.comp (by fun_prop)
  have hi₁ : IntegrableOn (fun s ↦ max (g s) 0 * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))))
      (Icc (-1 : ℝ) 1) := ((hg.max continuous_const).mul hx_cont).integrableOn_Icc
  have hi₂ : IntegrableOn
      (fun s ↦ max ((-g) s) 0 * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))))
      (Icc (-1 : ℝ) 1) := ((hg.neg.max continuous_const).mul hx_cont).integrableOn_Icc
  change ∫ y, f (x + (y * ρ) • (u : EuclideanSpace ℝ (Fin d))) ∂shiftWeightMeasure g -
    ∫ y, f (x + (y * ρ) • (u : EuclideanSpace ℝ (Fin d))) ∂shiftWeightMeasure (-g) = _
  rw [integral_shiftWeightMeasure hg.integrableOn_Icc,
    integral_shiftWeightMeasure hg.integrableOn_Icc.neg, ← integral_sub hi₁ hi₂]
  refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ ?_)
  change max (g s) 0 * _ - max (-g s) 0 * _ = g s * _
  rw [← sub_mul, max_sub_max_neg]

/-- Integral of a Lipschitz function against `diskPerturbedSignedMeasure`:
$\int f\,d\lambda^{(\rho)}_{(u, z, r)} = \int_{\mathbb{R}^d} \bigl(\int_{-1}^1 g(s)
f(x + (s \rho) u)\,ds\bigr)\,d\lambda_{(u, z, r)}(x)$. -/
theorem integral_posPart_sub_negPart_diskPerturbedSignedMeasure (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    ∫ x, f x ∂(diskPerturbedSignedMeasure d hd g hg u z r hr ρ).toJordanDecomposition.posPart -
      ∫ x, f x ∂(diskPerturbedSignedMeasure d hd g hg u z r hr ρ).toJordanDecomposition.negPart =
      ∫ x, (∫ s in Icc (-1 : ℝ) 1,
        g s * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) ∂diskMeasure d hd u z r hr := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_shiftWeightMeasure hg.integrableOn_Icc
  let _ := isFiniteMeasure_shiftWeightMeasure hg.integrableOn_Icc.neg
  rw [integral_posPart_sub_negPart_of_sub (diskPerturbedSignedMeasure_def d hd g hg u z r hr ρ)
    ((hasFiniteMoment_diskPerturbedPosMeasure 1 d hd hg u z r hr ρ).integrable_of_lipschitzWith hf)
    ((hasFiniteMoment_diskPerturbedNegMeasure 1 d hd hg u z r hr ρ).integrable_of_lipschitzWith hf)]
  have h_one : ∀ (w : ℝ → ℝ) (hw : Continuous w),
      have := isFiniteMeasure_shiftWeightMeasure hw.integrableOn_Icc
      ∫ x, f x ∂((diskMeasure d hd u z r hr).prod (shiftWeightMeasure w)).map
        (diskShiftMap d u ρ) =
      ∫ x, (∫ y : ℝ, f (diskShiftMap d u ρ (x, y)) ∂shiftWeightMeasure w)
        ∂diskMeasure d hd u z r hr := fun w hw ↦ by
    let _ := isFiniteMeasure_shiftWeightMeasure hw.integrableOn_Icc
    rw [integral_map (measurable_diskShiftMap d u ρ).aemeasurable
      hf.continuous.aestronglyMeasurable,
      integral_prod _ (integrable_prod_shiftWeight hd hw u z r hr ρ hf)]
  rw [diskPerturbedPosMeasure_eq_map_shiftWeight, diskPerturbedNegMeasure_eq_map_shiftWeight,
    h_one g hg.continuous, h_one (-g) hg.continuous.neg,
    ← integral_sub
      ((integrable_prod_shiftWeight hd hg.continuous u z r hr ρ hf).integral_prod_left)
      ((integrable_prod_shiftWeight hd hg.continuous.neg u z r hr ρ hf).integral_prod_left)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    integral_shiftWeight_sub_neg hg.continuous u ρ f hf.continuous x)

/-- Integral of a Lipschitz function against
`diskPerturbedSignedMeasure - diskMeasure.toSignedMeasure`:
$\int f\,d(\lambda^{(\rho)}_{(u, z, r)} - \lambda_{(u, z, r)}) =
\int_{\mathbb{R}^d} \bigl(\int_{-1}^1 g(s)\,(f(x + (s \rho) u) - f(x))\,ds\bigr)
\,d\lambda_{(u, z, r)}(x)$. -/
theorem integral_posPart_sub_negPart_diskPerturbedSignedMeasure_sub (d : ℕ) (hd : 2 ≤ d)
    (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    ∫ x, f x ∂(diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
        (diskMeasure d hd u z r hr).toSignedMeasure).toJordanDecomposition.posPart -
      ∫ x, f x ∂(diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
        (diskMeasure d hd u z r hr).toSignedMeasure).toJordanDecomposition.negPart =
      ∫ x, (∫ s in Icc (-1 : ℝ) 1,
        g s * (f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))) - f x))
        ∂diskMeasure d hd u z r hr := by
  let _ := isFiniteMeasure_diskPerturbedPosMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_diskPerturbedNegMeasure d hd hg u z r hr ρ
  let _ := isFiniteMeasure_shiftWeightMeasure hg.integrableOn_Icc
  let _ := isFiniteMeasure_shiftWeightMeasure hg.integrableOn_Icc.neg
  have hi_pos := (hasFiniteMoment_diskPerturbedPosMeasure 1 d hd hg u z r hr ρ
    ).integrable_of_lipschitzWith hf
  have hi_neg := (hasFiniteMoment_diskPerturbedNegMeasure 1 d hd hg u z r hr ρ
    ).integrable_of_lipschitzWith hf
  have hi_disk := (hasFiniteMoment_diskMeasure 1 d hd u z r hr).integrable_of_lipschitzWith hf
  rw [integral_posPart_sub_negPart_of_sub
      (diskPerturbedSignedMeasure_sub_eq d hd g hg u z r hr ρ) hi_pos (hi_neg.add_measure hi_disk),
    integral_add_measure hi_neg hi_disk, ← sub_sub,
    ← integral_posPart_sub_negPart_of_sub
      (diskPerturbedSignedMeasure_def d hd g hg u z r hr ρ) hi_pos hi_neg,
    integral_posPart_sub_negPart_diskPerturbedSignedMeasure d hd g hg u z r hr ρ hf]
  have h_inner_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in Icc (-1 : ℝ) 1, g s * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))))
      (diskMeasure d hd u z r hr) :=
    ((integrable_prod_shiftWeight hd hg.continuous u z r hr ρ hf).integral_prod_left.sub
      (integrable_prod_shiftWeight hd hg.continuous.neg u z r hr ρ hf).integral_prod_left).congr
      (Filter.Eventually.of_forall fun x ↦
        integral_shiftWeight_sub_neg hg.continuous u ρ f hf.continuous x)
  rw [← integral_sub h_inner_int hi_disk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp
  have hconst : f x = ∫ s in Icc (-1 : ℝ) 1, g s * f x := by
    rw [integral_mul_const, hg.integral_eq_one, one_mul]
  conv_lhs => rw [hconst]
  have hx_cont : Continuous (fun s : ℝ ↦ f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) :=
    hf.continuous.comp (by fun_prop)
  have hint : (∫ s in Icc (-1 : ℝ) 1, g s * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d))) -
      g s * f x) = (∫ s in Icc (-1 : ℝ) 1, g s * f (x + (s * ρ) • (u : EuclideanSpace ℝ (Fin d)))) -
      (∫ s in Icc (-1 : ℝ) 1, g s * f x) :=
    integral_sub ((hg.continuous.mul hx_cont).integrableOn_Icc)
      (hg.integrableOn_Icc.mul_const (f x))
  rw [← hint]
  refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ ?_)
  ring

/-- Integral of a Lipschitz function `ψ : ℝ → ℝ` against the `1`-dimensional slice pushforward
`((diskPerturbedSignedMeasure - diskMeasure.toSignedMeasure).map (euclideanSliceMap d θ))`. -/
theorem integral_posPart_sub_negPart_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub
    (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (θ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    {K : ℝ≥0} {ψ : ℝ → ℝ} (hψ : LipschitzWith K ψ) :
    ∫ t, ψ t ∂(SignedMeasure.toJordanDecomposition
        ((diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
          (diskMeasure d hd u z r hr).toSignedMeasure).map (euclideanSliceMap d θ))).posPart -
      ∫ t, ψ t ∂(SignedMeasure.toJordanDecomposition
        ((diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
          (diskMeasure d hd u z r hr).toSignedMeasure).map (euclideanSliceMap d θ))).negPart =
      ∫ x, (∫ s in Icc (-1 : ℝ) 1,
        g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
          s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
          ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ))
        ∂diskMeasure d hd u z r hr := by
  set σ : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
    diskPerturbedSignedMeasure d hd g hg u z r hr ρ -
      (diskMeasure d hd u z r hr).toSignedMeasure
  obtain ⟨hpos_mom, hneg_mom⟩ := (hasFiniteMoment_totalVariation_iff 1 σ).mp
    (hasFiniteMoment_totalVariation_diskPerturbedSignedMeasure_sub 1 d hd g hg u z r hr ρ)
  have hm_slice := measurable_euclideanSliceMap d θ
  have hlip_slice := lipschitzWith_euclideanSliceMap d θ
  have hmap_measure : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
      (μ.toSignedMeasure.map (euclideanSliceMap d θ) : SignedMeasure ℝ) =
        (μ.map (euclideanSliceMap d θ)).toSignedMeasure := fun μ _ ↦ by
    ext A hA
    rw [VectorMeasure.map_apply _ hm_slice hA,
      Measure.toSignedMeasure_apply_measurable (hm_slice hA),
      Measure.toSignedMeasure_apply_measurable hA, Measure.real, Measure.real,
      Measure.map_apply hm_slice hA]
  have hdecomp : (σ.map (euclideanSliceMap d θ) : SignedMeasure ℝ) =
      (σ.toJordanDecomposition.posPart.map (euclideanSliceMap d θ)).toSignedMeasure -
        (σ.toJordanDecomposition.negPart.map (euclideanSliceMap d θ)).toSignedMeasure := by
    conv_lhs => rw [← σ.toSignedMeasure_toJordanDecomposition]
    change ((σ.toJordanDecomposition.posPart.toSignedMeasure -
      σ.toJordanDecomposition.negPart.toSignedMeasure).map (euclideanSliceMap d θ) :
      SignedMeasure ℝ) = _
    have hsub : ∀ (v₁ v₂ : SignedMeasure (EuclideanSpace ℝ (Fin d))),
        ((v₁ - v₂).map (euclideanSliceMap d θ) : SignedMeasure ℝ) =
          v₁.map (euclideanSliceMap d θ) - v₂.map (euclideanSliceMap d θ) := fun v₁ v₂ ↦ by
      ext A hA; simp [VectorMeasure.map_apply _ hm_slice hA]
    rw [hsub, hmap_measure, hmap_measure]
  have hcomp_lip : LipschitzWith (K * 1) (ψ ∘ euclideanSliceMap d θ) := hψ.comp hlip_slice
  rw [integral_posPart_sub_negPart_of_sub hdecomp
      ((integrable_map_measure hψ.continuous.aestronglyMeasurable hm_slice.aemeasurable).mpr
        (hpos_mom.integrable_of_lipschitzWith hcomp_lip))
      ((integrable_map_measure hψ.continuous.aestronglyMeasurable hm_slice.aemeasurable).mpr
        (hneg_mom.integrable_of_lipschitzWith hcomp_lip)),
    integral_map hm_slice.aemeasurable hψ.continuous.aestronglyMeasurable,
    integral_map hm_slice.aemeasurable hψ.continuous.aestronglyMeasurable]
  refine (integral_posPart_sub_negPart_diskPerturbedSignedMeasure_sub
    d hd g hg u z r hr ρ hcomp_lip).trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun _ _ ↦ ?_)))
  simp only [Function.comp_apply, euclideanSliceMap_apply, inner_add_right, real_inner_smul_right]

end PerturbedSignedMeasure

end Papers.arxiv_2608_13374
