module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr phenomenon for analytic and harmonic mappings on shifted disks",
   arXiv:2603.16834 (arXiv:2603.16834v1), https://arxiv.org/abs/2603.16834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Shifted Disks, Bounded Analytic Class, Shifted Power Series, and Bohr Radii

Foundational geometric and complex-analytic definitions and power-series bridges in Lean with
standard axioms for Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr phenomenon for analytic
and harmonic mappings on shifted disks* (`arXiv:2603.16834v1` / `arXiv:2603.16834`):

1. **Shifted disk geometry and affine conformal equivalences**: centers `shiftedCenter γ`, radii
   `shiftedRadius γ`, open shifted disks `shiftedDisk γ` (with nestedness `shiftedDisk_mono`),
   boundary circles `shiftedCircle γ` (with common right tangency point `one_mem_shiftedCircle` and
   left real intercept `neg_intercept_mem_shiftedCircle`), concentric subdisks
   `shiftedSubdisk γ ρ`, and mutually inverse complex-affine maps `fromUnitDisk γ`
   ($\Phi_\gamma(\xi) = (\xi - \gamma)/(1 - \gamma)$) and `toUnitDisk γ`
   ($\Psi_\gamma(z) = \gamma + (1 - \gamma)z$).
2. **Bounded analytic class, shifted Taylor coefficients, majorants, and Bohr radii**: the bounded
   holomorphic class `IsBoundedAnalyticOn Ω f`, maximum-modulus constancy dichotomy on
   `shiftedDisk γ`, `domainBohrRadius`, `shiftedDiskUnitBohrRadius`, `unitDiskL2Tail`, shifted
   Taylor coefficients `shiftedTaylorCoeff γ f n`, bidirectional power-series bridges on
   `Metric.ball (0 : ℂ) 1` and `shiftedDisk γ`, `shiftedMajorant`, and `shiftedBohrRadius`.

## Main declarations

* `Papers.arxiv_2603_16834.shiftedCenter`, `Papers.arxiv_2603_16834.shiftedRadius`,
  `Papers.arxiv_2603_16834.shiftedDisk`, `Papers.arxiv_2603_16834.shiftedDisk_mono`,
  `Papers.arxiv_2603_16834.shiftedCircle`, `Papers.arxiv_2603_16834.one_mem_shiftedCircle`,
  `Papers.arxiv_2603_16834.neg_intercept_mem_shiftedCircle`,
  `Papers.arxiv_2603_16834.shiftedSubdisk`, `Papers.arxiv_2603_16834.fromUnitDisk`,
  `Papers.arxiv_2603_16834.toUnitDisk`, `Papers.arxiv_2603_16834.shiftedAffineHomeomorph`.
* `Papers.arxiv_2603_16834.IsBoundedAnalyticOn`, `Papers.arxiv_2603_16834.domainBohrRadius`,
  `Papers.arxiv_2603_16834.shiftedDiskUnitBohrRadius`, `Papers.arxiv_2603_16834.unitDiskL2Tail`,
  `Papers.arxiv_2603_16834.shiftedTaylorCoeff`, `Papers.arxiv_2603_16834.shiftedMajorant`,
  `Papers.arxiv_2603_16834.shiftedBohrRadius`,
  `Papers.arxiv_2603_16834.differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk`,
  `Papers.arxiv_2603_16834.differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum`,
  `Papers.arxiv_2603_16834.differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex`:

* Section 1 (`Introduction and Preliminaries`, lines 85–162): `shiftedCenter`, `shiftedRadius`,
  `shiftedDisk`, `shiftedDisk_mono`, `shiftedCircle`, `one_mem_shiftedCircle`,
  `neg_intercept_mem_shiftedCircle`, `IsBoundedAnalyticOn`, `domainBohrRadius`,
  `shiftedDiskUnitBohrRadius`, `unitDiskL2Tail`.
* Section 2 (`Main results`, lines 163–234): `shiftedSubdisk`, `fromUnitDisk`, `toUnitDisk`,
  `shiftedTaylorCoeff`, `shiftedMajorant`, `shiftedBohrRadius`.

## Formalization Notes

See `README.md#formalization-notes` for full analysis of surveyed and main-section statements;
all definitions in this module use genuine complex-analytic carriers.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Shifted Disk Geometry and Affine Conformal Equivalences -/

section ShiftedDiskGeometry

private lemma one_sub_ofReal_ne_zero {γ : ℝ} (hγ : γ ≠ 1) : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
  have hsub : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  exact_mod_cast hsub

/-- Center $-\gamma / (1 - \gamma) \in \mathbb{C}$ of the shifted disk $\Omega_\gamma$. -/
noncomputable def shiftedCenter (γ : ℝ) : ℂ := ((-γ / (1 - γ) : ℝ) : ℂ)

/-- Definitional formula for `shiftedCenter`. -/
theorem shiftedCenter_def (γ : ℝ) : shiftedCenter γ = ((-γ / (1 - γ) : ℝ) : ℂ) := rfl

/-- At $\gamma = 0$, the shifted center is the origin. -/
@[simp, grind =]
theorem shiftedCenter_zero : shiftedCenter 0 = 0 := by
  simp [shiftedCenter]

/-- Subtracting `shiftedCenter γ` rewrites $z - c_\gamma$ as $z + \gamma / (1 - \gamma)$. -/
theorem sub_shiftedCenter_eq (γ : ℝ) (z : ℂ) :
    z - shiftedCenter γ = z + (γ : ℂ) / (1 - (γ : ℂ)) := by
  rw [shiftedCenter_def]
  push_cast
  ring

/-- Radius $1 / (1 - \gamma)$ of the shifted disk $\Omega_\gamma$. -/
noncomputable def shiftedRadius (γ : ℝ) : ℝ := 1 / (1 - γ)

/-- Definitional formula for `shiftedRadius`. -/
theorem shiftedRadius_def (γ : ℝ) : shiftedRadius γ = 1 / (1 - γ) := rfl

/-- At $\gamma = 0$, the shifted radius equals $1$. -/
@[simp, grind =]
theorem shiftedRadius_zero : shiftedRadius 0 = 1 := by
  simp [shiftedRadius]

/-- For $\gamma < 1$, the shifted radius $1 / (1 - \gamma)$ is strictly positive. -/
theorem shiftedRadius_pos {γ : ℝ} (hγ : γ < 1) : 0 < shiftedRadius γ :=
  div_pos one_pos (sub_pos.mpr hγ)

/-- The open shifted disk
$\Omega_\gamma = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| < 1 / (1 - \gamma)\}$. -/
noncomputable def shiftedDisk (γ : ℝ) : Set ℂ :=
  Metric.ball (shiftedCenter γ) (1 / (1 - γ))

/-- Definitional formula for `shiftedDisk`. -/
theorem shiftedDisk_def (γ : ℝ) :
    shiftedDisk γ = Metric.ball (shiftedCenter γ) (1 / (1 - γ)) := rfl

/-- Membership characterization for `shiftedDisk γ`. -/
@[simp, grind =]
theorem mem_shiftedDisk_iff {γ : ℝ} {z : ℂ} :
    z ∈ shiftedDisk γ ↔ ‖z - shiftedCenter γ‖ < 1 / (1 - γ) := by
  rw [shiftedDisk_def, Metric.mem_ball, dist_eq_norm]

/-- Additive membership characterization $|z + \gamma / (1 - \gamma)| < 1 / (1 - \gamma)$ for
`shiftedDisk γ`. -/
theorem mem_shiftedDisk_iff_add {γ : ℝ} {z : ℂ} :
    z ∈ shiftedDisk γ ↔ ‖z + (γ : ℂ) / (1 - (γ : ℂ))‖ < 1 / (1 - γ) := by
  rw [mem_shiftedDisk_iff, sub_shiftedCenter_eq]

/-- At $\gamma = 0$, `shiftedDisk 0` is the open unit disk `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem shiftedDisk_zero : shiftedDisk 0 = Metric.ball (0 : ℂ) 1 := by
  simp [shiftedDisk_def]

/-- Every shifted disk `shiftedDisk γ` is open in `ℂ`. -/
theorem isOpen_shiftedDisk (γ : ℝ) : IsOpen (shiftedDisk γ) :=
  Metric.isOpen_ball

/-- For $\gamma < 1$, `shiftedCenter γ` belongs to `shiftedDisk γ`. -/
theorem shiftedCenter_mem_shiftedDisk {γ : ℝ} (hγ : γ < 1) :
    shiftedCenter γ ∈ shiftedDisk γ :=
  Metric.mem_ball_self (div_pos one_pos (sub_pos.mpr hγ))

/-- For $\gamma \in [0, 1)$, the origin belongs to `shiftedDisk γ`. -/
theorem zero_mem_shiftedDisk {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    (0 : ℂ) ∈ shiftedDisk γ := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [mem_shiftedDisk_iff_add, zero_add,
    show (γ : ℂ) / (1 - (γ : ℂ)) = ((γ / (1 - γ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (div_nonneg hγ.1 hden.le)]
  exact div_lt_div_of_pos_right hγ.2 hden

/-- Monotonicity (nestedness) of `shiftedDisk`: for $\gamma_1 \le \gamma_2 < 1$,
`shiftedDisk γ₁ ⊆ shiftedDisk γ₂`. -/
theorem shiftedDisk_mono {γ₁ γ₂ : ℝ} (h₁₂ : γ₁ ≤ γ₂) (h₂ : γ₂ < 1) :
    shiftedDisk γ₁ ⊆ shiftedDisk γ₂ := by
  intro z hz
  have h₁ : γ₁ < 1 := h₁₂.trans_lt h₂
  have hden₁ : 0 < 1 - γ₁ := sub_pos.mpr h₁
  have hden₂ : 0 < 1 - γ₂ := sub_pos.mpr h₂
  have hz₁ : ‖z - shiftedCenter γ₁‖ < 1 / (1 - γ₁) := mem_shiftedDisk_iff.mp hz
  have hcdiff : shiftedCenter γ₁ - shiftedCenter γ₂ =
      (((γ₂ - γ₁) / ((1 - γ₁) * (1 - γ₂)) : ℝ) : ℂ) := by
    rw [shiftedCenter_def, shiftedCenter_def]
    push_cast
    field_simp [one_sub_ofReal_ne_zero h₁.ne, one_sub_ofReal_ne_zero h₂.ne]
    ring
  have hcnorm : ‖shiftedCenter γ₁ - shiftedCenter γ₂‖ =
      (γ₂ - γ₁) / ((1 - γ₁) * (1 - γ₂)) := by
    rw [hcdiff,
      Complex.norm_of_nonneg (div_nonneg (sub_nonneg.mpr h₁₂) (mul_pos hden₁ hden₂).le)]
  rw [mem_shiftedDisk_iff]
  calc
    ‖z - shiftedCenter γ₂‖
        = ‖(z - shiftedCenter γ₁) + (shiftedCenter γ₁ - shiftedCenter γ₂)‖ :=
          congrArg norm (by ring)
    _ ≤ ‖z - shiftedCenter γ₁‖ + ‖shiftedCenter γ₁ - shiftedCenter γ₂‖ := norm_add_le _ _
    _ < 1 / (1 - γ₁) + (γ₂ - γ₁) / ((1 - γ₁) * (1 - γ₂)) := by linarith [hz₁, hcnorm]
    _ = 1 / (1 - γ₂) := by field_simp [hden₁.ne', hden₂.ne']; ring

/-- For $\gamma \in [0, 1)$, the open unit disk is contained in `shiftedDisk γ`. -/
theorem unitDisk_subset_shiftedDisk {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Metric.ball (0 : ℂ) 1 ⊆ shiftedDisk γ := by
  rw [← shiftedDisk_zero]
  exact shiftedDisk_mono hγ.1 hγ.2

/-- Boundary circle
$C_\gamma = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| = 1 / (1 - \gamma)\}$ of
`shiftedDisk γ`. -/
noncomputable def shiftedCircle (γ : ℝ) : Set ℂ :=
  Metric.sphere (shiftedCenter γ) (1 / (1 - γ))

/-- Definitional formula for `shiftedCircle`. -/
theorem shiftedCircle_def (γ : ℝ) :
    shiftedCircle γ = Metric.sphere (shiftedCenter γ) (1 / (1 - γ)) := rfl

/-- Membership characterization for `shiftedCircle γ`. -/
@[simp, grind =]
theorem mem_shiftedCircle_iff {γ : ℝ} {z : ℂ} :
    z ∈ shiftedCircle γ ↔ ‖z - shiftedCenter γ‖ = 1 / (1 - γ) := by
  rw [shiftedCircle_def, Metric.mem_sphere, dist_eq_norm]

/-- At $\gamma = 0$, `shiftedCircle 0` is the unit circle `Metric.sphere (0 : ℂ) 1`. -/
@[simp]
theorem shiftedCircle_zero : shiftedCircle 0 = Metric.sphere (0 : ℂ) 1 := by
  simp [shiftedCircle_def]

/-- For $\gamma < 1$, the topological frontier of `shiftedDisk γ` is `shiftedCircle γ`. -/
theorem frontier_shiftedDisk_eq_shiftedCircle {γ : ℝ} (hγ : γ < 1) :
    frontier (shiftedDisk γ) = shiftedCircle γ :=
  frontier_ball (shiftedCenter γ) (div_pos one_pos (sub_pos.mpr hγ)).ne'

/-- For $\gamma < 1$, the point $1$ lies on `shiftedCircle γ` as the common right tangency point of
the family of boundary circles. -/
theorem one_mem_shiftedCircle {γ : ℝ} (hγ : γ < 1) :
    (1 : ℂ) ∈ shiftedCircle γ := by
  have hsub : (1 : ℂ) - shiftedCenter γ = ((1 / (1 - γ) : ℝ) : ℂ) := by
    rw [shiftedCenter_def]
    push_cast
    field_simp [one_sub_ofReal_ne_zero hγ.ne]
    ring
  rw [mem_shiftedCircle_iff, hsub,
    Complex.norm_of_nonneg (div_pos one_pos (sub_pos.mpr hγ)).le]

/-- For $\gamma < 1$, the left real intercept $-(1 + \gamma) / (1 - \gamma)$ lies on
`shiftedCircle γ`. -/
theorem neg_intercept_mem_shiftedCircle {γ : ℝ} (hγ : γ < 1) :
    ((-(1 + γ) / (1 - γ) : ℝ) : ℂ) ∈ shiftedCircle γ := by
  have hsub : ((-(1 + γ) / (1 - γ) : ℝ) : ℂ) - shiftedCenter γ =
      -((1 / (1 - γ) : ℝ) : ℂ) := by
    rw [shiftedCenter_def]
    push_cast
    ring
  rw [mem_shiftedCircle_iff, hsub, norm_neg,
    Complex.norm_of_nonneg (div_pos one_pos (sub_pos.mpr hγ)).le]

/-- Concentric shifted subdisk
$\Omega_{\gamma, \rho} = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| < \rho / (1 - \gamma)\}$
corresponding to $|\gamma + (1 - \gamma) z| < \rho$. -/
noncomputable def shiftedSubdisk (γ ρ : ℝ) : Set ℂ :=
  Metric.ball (shiftedCenter γ) (ρ / (1 - γ))

/-- Definitional formula for `shiftedSubdisk`. -/
theorem shiftedSubdisk_def (γ ρ : ℝ) :
    shiftedSubdisk γ ρ = Metric.ball (shiftedCenter γ) (ρ / (1 - γ)) := rfl

/-- Membership characterization for `shiftedSubdisk γ ρ`. -/
@[simp, grind =]
theorem mem_shiftedSubdisk_iff {γ ρ : ℝ} {z : ℂ} :
    z ∈ shiftedSubdisk γ ρ ↔ ‖z - shiftedCenter γ‖ < ρ / (1 - γ) := by
  rw [shiftedSubdisk_def, Metric.mem_ball, dist_eq_norm]

/-- At $\gamma = 0$, `shiftedSubdisk 0 ρ` is `Metric.ball (0 : ℂ) ρ`. -/
@[simp]
theorem shiftedSubdisk_zero_left (ρ : ℝ) : shiftedSubdisk 0 ρ = Metric.ball (0 : ℂ) ρ := by
  simp [shiftedSubdisk_def]

/-- At $\rho = 1$, `shiftedSubdisk γ 1` coincides with `shiftedDisk γ`. -/
@[simp]
theorem shiftedSubdisk_one_right (γ : ℝ) : shiftedSubdisk γ 1 = shiftedDisk γ := rfl

/-- For $\gamma < 1$ and $\rho \le 0$, `shiftedSubdisk γ ρ` is empty. -/
theorem shiftedSubdisk_of_nonpos {γ ρ : ℝ} (hγ : γ < 1) (hρ : ρ ≤ 0) :
    shiftedSubdisk γ ρ = ∅ :=
  Metric.ball_eq_empty.mpr (div_nonpos_of_nonpos_of_nonneg hρ (sub_pos.mpr hγ).le)

/-- For $\gamma < 1$ and $\rho \le 1$, `shiftedSubdisk γ ρ ⊆ shiftedDisk γ`. -/
theorem shiftedSubdisk_subset_shiftedDisk {γ ρ : ℝ} (hγ : γ < 1) (hρ : ρ ≤ 1) :
    shiftedSubdisk γ ρ ⊆ shiftedDisk γ :=
  Metric.ball_subset_ball (div_le_div_of_nonneg_right hρ (sub_pos.mpr hγ).le)

/-- Affine map $\Phi_\gamma(\xi) = (\xi - \gamma) / (1 - \gamma)$ sending $\mathbb{D}$ onto
$\Omega_\gamma$. -/
noncomputable def fromUnitDisk (γ : ℝ) (ξ : ℂ) : ℂ :=
  (ξ - (γ : ℂ)) / (1 - (γ : ℂ))

/-- Function-level formula for `fromUnitDisk`. -/
theorem fromUnitDisk_def (γ : ℝ) :
    fromUnitDisk γ = fun ξ : ℂ ↦ (ξ - (γ : ℂ)) / (1 - (γ : ℂ)) := rfl

/-- Pointwise evaluation of `fromUnitDisk`. -/
@[simp, grind =]
theorem fromUnitDisk_apply (γ : ℝ) (ξ : ℂ) :
    fromUnitDisk γ ξ = (ξ - (γ : ℂ)) / (1 - (γ : ℂ)) := rfl

/-- At $\gamma = 0$, `fromUnitDisk 0` is the identity on `ℂ`. -/
theorem fromUnitDisk_zero_left (ξ : ℂ) : fromUnitDisk 0 ξ = ξ := by
  simp [fromUnitDisk_apply]

/-- `fromUnitDisk γ` maps the origin to `shiftedCenter γ`. -/
theorem fromUnitDisk_zero_right (γ : ℝ) : fromUnitDisk γ 0 = shiftedCenter γ := by
  rw [fromUnitDisk_apply, shiftedCenter_def]
  push_cast
  ring

/-- `fromUnitDisk γ` maps $\gamma$ to $0$. -/
theorem fromUnitDisk_self (γ : ℝ) : fromUnitDisk γ (γ : ℂ) = 0 := by
  simp [fromUnitDisk_apply]

/-- Displacement identity `fromUnitDisk γ ξ - shiftedCenter γ = ξ / (1 - γ)`. -/
theorem fromUnitDisk_sub_shiftedCenter (γ : ℝ) (ξ : ℂ) :
    fromUnitDisk γ ξ - shiftedCenter γ = ξ / (1 - (γ : ℂ)) := by
  rw [sub_shiftedCenter_eq, fromUnitDisk_apply]
  ring

/-- Inverse affine map $\Psi_\gamma(z) = \gamma + (1 - \gamma) z$ sending $\Omega_\gamma$ onto
$\mathbb{D}$. -/
noncomputable def toUnitDisk (γ : ℝ) (z : ℂ) : ℂ :=
  (γ : ℂ) + (1 - (γ : ℂ)) * z

/-- Function-level formula for `toUnitDisk`. -/
theorem toUnitDisk_def (γ : ℝ) :
    toUnitDisk γ = fun z : ℂ ↦ (γ : ℂ) + (1 - (γ : ℂ)) * z := rfl

/-- Pointwise evaluation of `toUnitDisk`. -/
@[simp, grind =]
theorem toUnitDisk_apply (γ : ℝ) (z : ℂ) :
    toUnitDisk γ z = (γ : ℂ) + (1 - (γ : ℂ)) * z := rfl

/-- At $\gamma = 0$, `toUnitDisk 0` is the identity on `ℂ`. -/
theorem toUnitDisk_zero_left (z : ℂ) : toUnitDisk 0 z = z := by
  simp [toUnitDisk_apply]

/-- `toUnitDisk γ` maps $0$ to $\gamma$. -/
theorem toUnitDisk_zero_right (γ : ℝ) : toUnitDisk γ 0 = (γ : ℂ) := by
  simp [toUnitDisk_apply]

/-- For $\gamma \ne 1$, `toUnitDisk γ` maps `shiftedCenter γ` to $0$. -/
theorem toUnitDisk_shiftedCenter {γ : ℝ} (hγ : γ ≠ 1) :
    toUnitDisk γ (shiftedCenter γ) = 0 := by
  have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := one_sub_ofReal_ne_zero hγ
  rw [toUnitDisk_apply, shiftedCenter_def]
  push_cast
  field_simp [h1]
  ring

/-- For $\gamma \ne 1$, `toUnitDisk γ z = (1 - γ) * (z - shiftedCenter γ)`. -/
theorem toUnitDisk_eq_mul_sub_shiftedCenter {γ : ℝ} (hγ : γ ≠ 1) (z : ℂ) :
    toUnitDisk γ z = (1 - (γ : ℂ)) * (z - shiftedCenter γ) := by
  have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := one_sub_ofReal_ne_zero hγ
  rw [toUnitDisk_apply, sub_shiftedCenter_eq]
  field_simp [h1]
  ring

/-- Left-inverse identity $\Psi_\gamma(\Phi_\gamma(\xi)) = \xi$ for $\gamma \ne 1$. -/
theorem toUnitDisk_fromUnitDisk {γ : ℝ} (hγ : γ ≠ 1) (ξ : ℂ) :
    toUnitDisk γ (fromUnitDisk γ ξ) = ξ := by
  have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := one_sub_ofReal_ne_zero hγ
  rw [toUnitDisk_apply, fromUnitDisk_apply]
  field_simp [h1]
  ring

/-- Right-inverse identity $\Phi_\gamma(\Psi_\gamma(z)) = z$ for $\gamma \ne 1$. -/
theorem fromUnitDisk_toUnitDisk {γ : ℝ} (hγ : γ ≠ 1) (z : ℂ) :
    fromUnitDisk γ (toUnitDisk γ z) = z := by
  have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := one_sub_ofReal_ne_zero hγ
  rw [fromUnitDisk_apply, toUnitDisk_apply]
  field_simp [h1]
  ring

/-- Global affine homeomorphism of `ℂ` induced by `fromUnitDisk γ` and `toUnitDisk γ` for
$\gamma \ne 1$. -/
noncomputable def shiftedAffineHomeomorph (γ : ℝ) (hγ : γ ≠ 1) : ℂ ≃ₜ ℂ where
  toFun := fromUnitDisk γ
  invFun := toUnitDisk γ
  left_inv := by intro ξ; exact toUnitDisk_fromUnitDisk hγ ξ
  right_inv := by intro z; exact fromUnitDisk_toUnitDisk hγ z
  continuous_toFun := by
    rw [fromUnitDisk_def]
    exact (continuous_id.sub continuous_const).div_const _
  continuous_invFun := by
    rw [toUnitDisk_def]
    exact continuous_const.add (continuous_const.mul continuous_id)

/-- Forward evaluation of `shiftedAffineHomeomorph`. -/
@[simp]
theorem shiftedAffineHomeomorph_apply (γ : ℝ) (hγ : γ ≠ 1) (ξ : ℂ) :
    shiftedAffineHomeomorph γ hγ ξ = fromUnitDisk γ ξ := rfl

/-- Inverse evaluation of `shiftedAffineHomeomorph`. -/
@[simp]
theorem shiftedAffineHomeomorph_symm_apply (γ : ℝ) (hγ : γ ≠ 1) (z : ℂ) :
    (shiftedAffineHomeomorph γ hγ).symm z = toUnitDisk γ z := rfl

/-- For $\gamma < 1$, `‖toUnitDisk γ z‖ = (1 - γ) * ‖z - shiftedCenter γ‖`. -/
theorem norm_toUnitDisk_eq {γ : ℝ} (hγ : γ < 1) (z : ℂ) :
    ‖toUnitDisk γ z‖ = (1 - γ) * ‖z - shiftedCenter γ‖ := by
  rw [toUnitDisk_eq_mul_sub_shiftedCenter hγ.ne, norm_mul,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (sub_pos.mpr hγ).le]

/-- For $\gamma < 1$, membership in `shiftedSubdisk γ ρ` is equivalent to `‖toUnitDisk γ z‖ < ρ`. -/
theorem mem_shiftedSubdisk_iff_norm_toUnitDisk_lt {γ ρ : ℝ} (hγ : γ < 1) {z : ℂ} :
    z ∈ shiftedSubdisk γ ρ ↔ ‖toUnitDisk γ z‖ < ρ := by
  rw [mem_shiftedSubdisk_iff, norm_toUnitDisk_eq hγ, lt_div_iff₀ (sub_pos.mpr hγ), mul_comm]

/-- For $\gamma < 1$, membership in `shiftedDisk γ` is equivalent to
`toUnitDisk γ z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mem_shiftedDisk_iff_mem_unitDisk {γ : ℝ} (hγ : γ < 1) {z : ℂ} :
    z ∈ shiftedDisk γ ↔ toUnitDisk γ z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [← shiftedSubdisk_one_right, mem_shiftedSubdisk_iff_norm_toUnitDisk_lt hγ, mem_ball_zero_iff]

/-- For $\gamma < 1$, `fromUnitDisk γ` maps `Metric.ball (0 : ℂ) ρ` into `shiftedSubdisk γ ρ`. -/
theorem mapsTo_fromUnitDisk_shiftedSubdisk {γ ρ : ℝ} (hγ : γ < 1) :
    Set.MapsTo (fromUnitDisk γ) (Metric.ball (0 : ℂ) ρ) (shiftedSubdisk γ ρ) := by
  intro ξ hξ
  rw [mem_shiftedSubdisk_iff_norm_toUnitDisk_lt hγ, toUnitDisk_fromUnitDisk hγ.ne]
  exact mem_ball_zero_iff.mp hξ

/-- For $\gamma < 1$, `toUnitDisk γ` maps `shiftedSubdisk γ ρ` into `Metric.ball (0 : ℂ) ρ`. -/
theorem mapsTo_toUnitDisk_ball {γ ρ : ℝ} (hγ : γ < 1) :
    Set.MapsTo (toUnitDisk γ) (shiftedSubdisk γ ρ) (Metric.ball (0 : ℂ) ρ) := by
  intro z hz
  exact mem_ball_zero_iff.mpr ((mem_shiftedSubdisk_iff_norm_toUnitDisk_lt hγ).mp hz)

/-- For $\gamma < 1$, `fromUnitDisk γ` maps `Metric.ball (0 : ℂ) 1` into `shiftedDisk γ`. -/
theorem mapsTo_fromUnitDisk_shiftedDisk {γ : ℝ} (hγ : γ < 1) :
    Set.MapsTo (fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) (shiftedDisk γ) :=
  mapsTo_fromUnitDisk_shiftedSubdisk (ρ := 1) hγ

/-- For $\gamma < 1$, `toUnitDisk γ` maps `shiftedDisk γ` into `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_toUnitDisk_unitDisk {γ : ℝ} (hγ : γ < 1) :
    Set.MapsTo (toUnitDisk γ) (shiftedDisk γ) (Metric.ball (0 : ℂ) 1) :=
  mapsTo_toUnitDisk_ball (ρ := 1) hγ

/-- For $\gamma < 1$, `fromUnitDisk γ` restricts to a bijection between `Metric.ball (0 : ℂ) ρ` and
`shiftedSubdisk γ ρ`. -/
theorem bijOn_fromUnitDisk_shiftedSubdisk {γ ρ : ℝ} (hγ : γ < 1) :
    Set.BijOn (fromUnitDisk γ) (Metric.ball (0 : ℂ) ρ) (shiftedSubdisk γ ρ) :=
  ⟨mapsTo_fromUnitDisk_shiftedSubdisk hγ,
    (shiftedAffineHomeomorph γ hγ.ne).injective.injOn,
    fun z hz ↦ ⟨toUnitDisk γ z, mapsTo_toUnitDisk_ball hγ hz, fromUnitDisk_toUnitDisk hγ.ne z⟩⟩

/-- For $\gamma < 1$, `fromUnitDisk γ` restricts to a bijection between `Metric.ball (0 : ℂ) 1` and
`shiftedDisk γ`. -/
theorem bijOn_fromUnitDisk_shiftedDisk {γ : ℝ} (hγ : γ < 1) :
    Set.BijOn (fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) (shiftedDisk γ) :=
  bijOn_fromUnitDisk_shiftedSubdisk (ρ := 1) hγ

/-- For $\gamma < 1$, the image of `Metric.ball (0 : ℂ) ρ` under `fromUnitDisk γ` is
`shiftedSubdisk γ ρ`. -/
theorem image_fromUnitDisk_ball {γ : ℝ} (hγ : γ < 1) (ρ : ℝ) :
    fromUnitDisk γ '' Metric.ball (0 : ℂ) ρ = shiftedSubdisk γ ρ :=
  (bijOn_fromUnitDisk_shiftedSubdisk hγ).image_eq

/-- For $\gamma < 1$, the image of `Metric.ball (0 : ℂ) 1` under `fromUnitDisk γ` is
`shiftedDisk γ`. -/
theorem image_fromUnitDisk_unitDisk {γ : ℝ} (hγ : γ < 1) :
    fromUnitDisk γ '' Metric.ball (0 : ℂ) 1 = shiftedDisk γ :=
  image_fromUnitDisk_ball hγ 1

/-- Complex differentiability of `fromUnitDisk γ` on `ℂ`. -/
theorem differentiable_fromUnitDisk (γ : ℝ) : Differentiable ℂ (fromUnitDisk γ) := by
  rw [fromUnitDisk_def]
  exact (differentiable_id.sub (differentiable_const (γ : ℂ))).div_const (1 - (γ : ℂ))

/-- Complex differentiability of `toUnitDisk γ` on `ℂ`. -/
theorem differentiable_toUnitDisk (γ : ℝ) : Differentiable ℂ (toUnitDisk γ) := by
  rw [toUnitDisk_def]
  exact (differentiable_const (γ : ℂ)).add (differentiable_id.const_mul (1 - (γ : ℂ)))

/-- Complex derivative of `fromUnitDisk γ`: $\Phi_\gamma'(\xi) = (1 - \gamma)^{-1}$. -/
theorem deriv_fromUnitDisk (γ : ℝ) (ξ : ℂ) :
    deriv (fromUnitDisk γ) ξ = (1 - (γ : ℂ))⁻¹ := by
  have hd : HasDerivAt (fromUnitDisk γ) ((1 - (γ : ℂ))⁻¹) ξ := by
    rw [fromUnitDisk_def]
    simpa [one_div] using ((hasDerivAt_id ξ).sub_const (γ : ℂ)).div_const (1 - (γ : ℂ))
  exact hd.deriv

/-- Complex derivative of `toUnitDisk γ`: $\Psi_\gamma'(z) = 1 - \gamma$. -/
theorem deriv_toUnitDisk (γ : ℝ) (z : ℂ) :
    deriv (toUnitDisk γ) z = 1 - (γ : ℂ) := by
  have hd : HasDerivAt (toUnitDisk γ) (1 - (γ : ℂ)) z := by
    rw [toUnitDisk_def]
    simpa using ((hasDerivAt_id z).const_mul (1 - (γ : ℂ))).const_add (γ : ℂ)
  exact hd.deriv

end ShiftedDiskGeometry

/-! ### 2. Bounded Analytic Class $\mathcal{B}(\Omega)$, Shifted Series, Majorants & Bohr Radii -/

section BoundedAnalyticAndSeries

/-- The class $\mathcal{B}(\Omega)$ of functions complex-differentiable on $\Omega$ with modulus at
most $1$ throughout $\Omega$. -/
def IsBoundedAnalyticOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1

/-- Definitional formula for `IsBoundedAnalyticOn`. -/
theorem isBoundedAnalyticOn_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    IsBoundedAnalyticOn Ω f = (DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1) := rfl

/-- Equivalence characterization of `IsBoundedAnalyticOn`. -/
@[simp, grind =]
theorem isBoundedAnalyticOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsBoundedAnalyticOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, ‖f z‖ ≤ 1 := Iff.rfl

/-- Complex differentiability projection for `IsBoundedAnalyticOn`. -/
theorem IsBoundedAnalyticOn.differentiableOn {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω f) : DifferentiableOn ℂ f Ω := hf.1

/-- Pointwise modulus bound `‖f z‖ ≤ 1` for `IsBoundedAnalyticOn`. -/
theorem IsBoundedAnalyticOn.norm_le_one {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω f) {z : ℂ} (hz : z ∈ Ω) : ‖f z‖ ≤ 1 := hf.2 z hz

/-- Domain monotonicity of `IsBoundedAnalyticOn`. -/
theorem IsBoundedAnalyticOn.mono {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω₂ f) (hsub : Ω₁ ⊆ Ω₂) : IsBoundedAnalyticOn Ω₁ f :=
  ⟨hf.1.mono hsub, fun z hz ↦ hf.2 z (hsub hz)⟩

/-- Congruence of `IsBoundedAnalyticOn` under equality on $\Omega$. -/
theorem IsBoundedAnalyticOn.congr {Ω : Set ℂ} {f g : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn Ω f) (hfg : Set.EqOn f g Ω) : IsBoundedAnalyticOn Ω g :=
  ⟨hf.1.congr hfg.symm, fun z hz ↦ hfg hz ▸ hf.2 z hz⟩

/-- On the open unit disk, `IsBoundedAnalyticOn` coincides with `Complex.IsBoundedByOneOnDisc`. -/
theorem isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc {f : ℂ → ℂ} :
    IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f ↔ Complex.IsBoundedByOneOnDisc f := by
  rw [isBoundedAnalyticOn_iff, Complex.isBoundedByOneOnDisc_iff]
  exact and_congr_right' ⟨fun h z hz ↦ mem_closedBall_zero_iff.mpr (h z hz),
    fun h z hz ↦ mem_closedBall_zero_iff.mp (h hz)⟩

/-- On the open unit disk, `IsBoundedAnalyticOn` coincides with `Complex.IsDiskSchur`. -/
theorem isBoundedAnalyticOn_unitDisk_iff_isDiskSchur {f : ℂ → ℂ} :
    IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f ↔ Complex.IsDiskSchur f := by
  rw [isBoundedAnalyticOn_iff, Complex.isDiskSchur_iff]

/-- Pullback equivalence: for $\gamma < 1$, `f ∘ fromUnitDisk γ` belongs to
`Complex.IsBoundedByOneOnDisc` if and only if `f` belongs to
`IsBoundedAnalyticOn (shiftedDisk γ)`. -/
theorem isBoundedByOneOnDisc_comp_fromUnitDisk_iff {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} :
    Complex.IsBoundedByOneOnDisc (f ∘ fromUnitDisk γ) ↔
      IsBoundedAnalyticOn (shiftedDisk γ) f := by
  rw [← isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc]
  constructor
  · intro hcomp
    have hpull : IsBoundedAnalyticOn (shiftedDisk γ) ((f ∘ fromUnitDisk γ) ∘ toUnitDisk γ) :=
      ⟨hcomp.1.comp (differentiable_toUnitDisk γ).differentiableOn (mapsTo_toUnitDisk_unitDisk hγ),
        fun z hz ↦ hcomp.2 _ (mapsTo_toUnitDisk_unitDisk hγ hz)⟩
    exact hpull.congr fun z _ ↦ by
      simp only [Function.comp_apply, fromUnitDisk_toUnitDisk hγ.ne]
  · intro hf
    exact ⟨hf.1.comp (differentiable_fromUnitDisk γ).differentiableOn
      (mapsTo_fromUnitDisk_shiftedDisk hγ),
      fun ξ hξ ↦ hf.2 _ (mapsTo_fromUnitDisk_shiftedDisk hγ hξ)⟩

/-- Strict maximum-modulus principle on `shiftedDisk γ` ($\gamma < 1$): if `‖f z₀‖ = 1` at an
interior point `z₀ ∈ shiftedDisk γ`, then `f` is constant on `shiftedDisk γ`. -/
theorem IsBoundedAnalyticOn.eqOn_const_of_norm_eq_one_shiftedDisk {γ : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) {z₀ : ℂ} (hz₀ : z₀ ∈ shiftedDisk γ)
    (hmax : ‖f z₀‖ = 1) :
    Set.EqOn f (Function.const ℂ (f z₀)) (shiftedDisk γ) :=
  Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (shiftedCenter γ) (1 / (1 - γ))).isPreconnected isOpen_ball hf.1 hz₀ fun z hz ↦ by
      simp only [Set.mem_ofPred_eq]
      exact (hf.2 z hz).trans_eq hmax.symm

/-- Maximum-modulus dichotomy on `shiftedDisk γ` ($\gamma < 1$): for `f` in
`IsBoundedAnalyticOn (shiftedDisk γ)`, either `‖f z‖ < 1` everywhere on `shiftedDisk γ`, or `f`
agrees on `shiftedDisk γ` with a unimodular constant. -/
theorem IsBoundedAnalyticOn.norm_lt_one_or_eqOn_const_shiftedDisk {γ : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) :
    (∀ z ∈ shiftedDisk γ, ‖f z‖ < 1) ∨
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisk γ) := by
  by_cases hlt : ∀ z ∈ shiftedDisk γ, ‖f z‖ < 1
  · exact Or.inl hlt
  · push Not at hlt
    obtain ⟨z₀, hz₀, hge⟩ := hlt
    have heq : ‖f z₀‖ = 1 := le_antisymm (hf.2 z₀ hz₀) hge
    exact Or.inr ⟨f z₀, heq, hf.eqOn_const_of_norm_eq_one_shiftedDisk hz₀ heq⟩

/-- Any constant function with `‖c‖ ≤ 1` belongs to `IsBoundedAnalyticOn Ω`. -/
theorem isBoundedAnalyticOn_const (Ω : Set ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsBoundedAnalyticOn Ω (fun _ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc⟩

/-- Non-constant positive witness: for $\gamma < 1$, `toUnitDisk γ` belongs to
`IsBoundedAnalyticOn (shiftedDisk γ)`. -/
theorem isBoundedAnalyticOn_toUnitDisk {γ : ℝ} (hγ : γ < 1) :
    IsBoundedAnalyticOn (shiftedDisk γ) (toUnitDisk γ) :=
  ⟨(differentiable_toUnitDisk γ).differentiableOn, fun _ hz ↦
    (mem_ball_zero_iff.mp ((mem_shiftedDisk_iff_mem_unitDisk hγ).mp hz)).le⟩

/-- Negative witness: the constant map $2$ does not belong to `IsBoundedAnalyticOn Ω` on any
nonempty set $\Omega$. -/
theorem not_isBoundedAnalyticOn_const_two {Ω : Set ℂ} (hne : Ω.Nonempty) :
    ¬ IsBoundedAnalyticOn Ω (fun _ : ℂ ↦ (2 : ℂ)) := by
  intro h
  obtain ⟨z, hz⟩ := hne
  have hle := h.norm_le_one hz
  norm_num at hle

/-- Positive non-vacuity witness for `IsBoundedAnalyticOn (shiftedDisk γ)` when $\gamma < 1$. -/
theorem exists_isBoundedAnalyticOn_shiftedDisk {γ : ℝ} (hγ : γ < 1) :
    ∃ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) f :=
  ⟨toUnitDisk γ, isBoundedAnalyticOn_toUnitDisk hγ⟩

/-- Negative non-tautology witness for `IsBoundedAnalyticOn (shiftedDisk γ)` when $\gamma < 1$. -/
theorem exists_not_isBoundedAnalyticOn_shiftedDisk {γ : ℝ} (hγ : γ < 1) :
    ∃ f : ℂ → ℂ, ¬ IsBoundedAnalyticOn (shiftedDisk γ) f :=
  ⟨fun _ ↦ 2,
    not_isBoundedAnalyticOn_const_two ⟨shiftedCenter γ, shiftedCenter_mem_shiftedDisk hγ⟩⟩

/-- Fournier–Ruscheweyh domain Bohr radius $B_\Omega$ of $\mathcal{B}(\Omega)$ with respect to
origin-centered Maclaurin series on $\mathbb{D}$. -/
noncomputable def domainBohrRadius (Ω : Set ℂ) : ℝ :=
  sSup {ρ : ℝ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ f : ℂ → ℂ, IsBoundedAnalyticOn Ω f → Complex.bohrMajorant f ρ ≤ 1}

/-- Definitional formula for `domainBohrRadius`. -/
theorem domainBohrRadius_def (Ω : Set ℂ) :
    domainBohrRadius Ω =
      sSup {ρ : ℝ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ f : ℂ → ℂ, IsBoundedAnalyticOn Ω f → Complex.bohrMajorant f ρ ≤ 1} := rfl

/-- Fournier–Ruscheweyh unit-disk Bohr radius $\rho_\gamma = (1 + \gamma) / (3 + \gamma)$ for
$\mathcal{B}(\Omega_\gamma)$ restricted to $\mathbb{D}$. -/
noncomputable def shiftedDiskUnitBohrRadius (γ : ℝ) : ℝ :=
  (1 + γ) / (3 + γ)

/-- Definitional formula for `shiftedDiskUnitBohrRadius`. -/
theorem shiftedDiskUnitBohrRadius_def (γ : ℝ) :
    shiftedDiskUnitBohrRadius γ = (1 + γ) / (3 + γ) := rfl

/-- At $\gamma = 0$, `shiftedDiskUnitBohrRadius 0 = 1 / 3`. -/
@[simp]
theorem shiftedDiskUnitBohrRadius_zero : shiftedDiskUnitBohrRadius 0 = 1 / 3 := by
  norm_num [shiftedDiskUnitBohrRadius]

/-- For $\gamma \in [0, 1)$, `0 < shiftedDiskUnitBohrRadius γ`. -/
theorem shiftedDiskUnitBohrRadius_pos {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    0 < shiftedDiskUnitBohrRadius γ := by
  rw [shiftedDiskUnitBohrRadius_def]
  exact div_pos (by linarith [hγ.1]) (by linarith [hγ.1])

/-- For $\gamma \in [0, 1)$, `shiftedDiskUnitBohrRadius γ < 1 / 2`. -/
theorem shiftedDiskUnitBohrRadius_lt_half {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    shiftedDiskUnitBohrRadius γ < 1 / 2 := by
  rw [shiftedDiskUnitBohrRadius_def, div_lt_div_iff₀ (by linarith [hγ.1]) two_pos]
  linarith [hγ.2]

/-- For $\gamma \in [0, 1)$, `1 / 3 ≤ shiftedDiskUnitBohrRadius γ`. -/
theorem one_third_le_shiftedDiskUnitBohrRadius {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    1 / 3 ≤ shiftedDiskUnitBohrRadius γ := by
  rw [shiftedDiskUnitBohrRadius_def, div_le_div_iff₀ (by positivity) (by linarith [hγ.1])]
  linarith [hγ.1]

/-- Squared radial $L^2$ tail $\|f_0\|_\rho = \sum_{n=1}^\infty |\alpha_n|^2 \rho^{2n}$ of an
origin-centered Maclaurin series. -/
noncomputable def unitDiskL2Tail (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))

/-- Definitional formula for `unitDiskL2Tail`. -/
theorem unitDiskL2Tail_def (f : ℂ → ℂ) (ρ : ℝ) :
    unitDiskL2Tail f ρ =
      ∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) := rfl

/-- At $\rho = 0$, `unitDiskL2Tail f 0 = 0`. -/
@[simp, grind =]
theorem unitDiskL2Tail_zero (f : ℂ → ℂ) : unitDiskL2Tail f 0 = 0 := by
  simp [unitDiskL2Tail_def]

/-- `unitDiskL2Tail f ρ` is always nonnegative. -/
theorem unitDiskL2Tail_nonneg (f : ℂ → ℂ) (ρ : ℝ) : 0 ≤ unitDiskL2Tail f ρ :=
  tsum_nonneg fun n ↦ by rw [pow_mul]; positivity

/-- The $n$-th Taylor coefficient $(n!)^{-1} f^{(n)}(-\gamma / (1 - \gamma))$ of `f : ℂ → ℂ`
centered at `shiftedCenter γ`. -/
noncomputable def shiftedTaylorCoeff (γ : ℝ) (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f (shiftedCenter γ)

/-- Definitional formula for `shiftedTaylorCoeff`. -/
theorem shiftedTaylorCoeff_def (γ : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    shiftedTaylorCoeff γ f n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f (shiftedCenter γ) := rfl

/-- The $0$-th shifted Taylor coefficient of `f` is `f (shiftedCenter γ)`. -/
@[simp, grind =]
theorem shiftedTaylorCoeff_zero (γ : ℝ) (f : ℂ → ℂ) :
    shiftedTaylorCoeff γ f 0 = f (shiftedCenter γ) := by
  simp [shiftedTaylorCoeff]

/-- The $1$-st shifted Taylor coefficient of `f` is `deriv f (shiftedCenter γ)`. -/
@[simp, grind =]
theorem shiftedTaylorCoeff_one (γ : ℝ) (f : ℂ → ℂ) :
    shiftedTaylorCoeff γ f 1 = deriv f (shiftedCenter γ) := by
  simp [shiftedTaylorCoeff]

/-- At $\gamma = 0$, `shiftedTaylorCoeff 0 f n` coincides with `Complex.taylorCoeffAtZero f n`. -/
@[simp]
theorem shiftedTaylorCoeff_zero_left (f : ℂ → ℂ) (n : ℕ) :
    shiftedTaylorCoeff 0 f n = Complex.taylorCoeffAtZero f n := by
  rw [shiftedTaylorCoeff_def, shiftedCenter_zero, Complex.taylorCoeffAtZero_def]

/-- For $\gamma < 1$, functions agreeing on `shiftedDisk γ` have identical shifted Taylor
coefficients. -/
theorem shiftedTaylorCoeff_congr {γ : ℝ} (hγ : γ < 1) {f₁ f₂ : ℂ → ℂ}
    (h : Set.EqOn f₁ f₂ (shiftedDisk γ)) (n : ℕ) :
    shiftedTaylorCoeff γ f₁ n = shiftedTaylorCoeff γ f₂ n := by
  have hev : f₁ =ᶠ[𝓝 (shiftedCenter γ)] f₂ :=
    eventuallyEq_of_mem ((isOpen_shiftedDisk γ).mem_nhds (shiftedCenter_mem_shiftedDisk hγ)) h
  rw [shiftedTaylorCoeff_def, shiftedTaylorCoeff_def, (hev.iteratedDeriv n).eq_of_nhds]

/-- Taylor series expansion of a function holomorphic on `shiftedDisk γ` around
`shiftedCenter γ`. -/
theorem hasSum_shiftedTaylorCoeff {γ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    HasSum (fun n : ℕ ↦ shiftedTaylorCoeff γ f n * (z - shiftedCenter γ) ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ by
    simp only [shiftedTaylorCoeff_def, smul_eq_mul]
    ring

/-- Additive-shift Taylor series expansion
$f(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n$ on `shiftedDisk γ`. -/
theorem hasSum_shiftedTaylorCoeff_add {γ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    HasSum (fun n : ℕ ↦ shiftedTaylorCoeff γ f n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z) := by
  simpa only [← sub_shiftedCenter_eq] using hasSum_shiftedTaylorCoeff hf hz

/-- Converse power-series bridge on `Metric.ball (0 : ℂ) 1`: if
$\sum_{n=0}^\infty c_n z^n$ converges to $f(z)$ for every $z \in \mathbb{D}$, then $f$ is complex
differentiable on $\mathbb{D}$ and its Maclaurin coefficients equal $c_n$. -/
theorem differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ n : ℕ, Complex.taylorCoeffAtZero f n = c n := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ ?_
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr1
    have hr_mem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg r.coe_nonneg]
      exact hr_lt
    have hlim : Tendsto (fun n : ℕ ↦ ‖c n * ((r : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_norm_zero.comp (h _ hr_mem).summable.tendsto_atTop_zero
    have hev : ∀ᶠ n : ℕ in atTop, ‖p n‖ * (r : ℝ) ^ n ≤ 1 := by
      filter_upwards [(tendsto_order.mp hlim).2 1 one_pos] with n hn
      simpa [p, norm_mul, norm_pow, Complex.norm_of_nonneg r.coe_nonneg] using hn.le
    exact p.le_radius_of_eventually_le 1 hev
  have hp : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext w
    rw [Metric.mem_eball, edist_dist, dist_zero_right, mem_ball_zero_iff,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have heq : Set.EqOn p.sum f (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hpsum : HasSum (fun n : ℕ ↦ c n * z ^ n) (p.sum z) := by
      simpa [p, zero_add, smul_eq_mul, mul_comm] using hp.hasSum (heball.symm ▸ hz)
    exact hpsum.unique (h z hz)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (heball ▸ hp.analyticOnNhd.differentiableOn).congr heq.symm
  refine ⟨hf_diff, fun n ↦ ?_⟩
  rw [← Complex.taylorCoeffAtZero_congr heq n]
  have hp0 : HasFPowerSeriesAt p.sum p 0 := hp.hasFPowerSeriesAt
  simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff n)
    (hp0.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp0)

/-- Pullback identity relating Maclaurin coefficients of `f ∘ fromUnitDisk γ` to
`shiftedTaylorCoeff γ f` for $\gamma < 1$. -/
theorem taylorCoeffAtZero_comp_fromUnitDisk {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (n : ℕ) :
    Complex.taylorCoeffAtZero (f ∘ fromUnitDisk γ) n =
      shiftedTaylorCoeff γ f n / (1 - (γ : ℂ)) ^ n := by
  refine (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk
    (f := f ∘ fromUnitDisk γ)
    (c := fun k ↦ shiftedTaylorCoeff γ f k / (1 - (γ : ℂ)) ^ k) fun ξ hξ ↦ ?_).2 n
  have hz : fromUnitDisk γ ξ ∈ shiftedDisk γ := mapsTo_fromUnitDisk_shiftedDisk hγ hξ
  refine (hasSum_shiftedTaylorCoeff hf hz).congr_fun fun k ↦ ?_
  rw [fromUnitDisk_sub_shiftedCenter, div_pow]
  ring

/-- Modulus form of `taylorCoeffAtZero_comp_fromUnitDisk` for $\gamma < 1$. -/
theorem norm_taylorCoeffAtZero_comp_fromUnitDisk {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (n : ℕ) :
    ‖Complex.taylorCoeffAtZero (f ∘ fromUnitDisk γ) n‖ =
      ‖shiftedTaylorCoeff γ f n‖ / (1 - γ) ^ n := by
  rw [taylorCoeffAtZero_comp_fromUnitDisk hγ hf n, norm_div, norm_pow,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (sub_pos.mpr hγ).le]

/-- Converse power-series bridge on `shiftedDisk γ` ($\gamma < 1$): if
$\sum_{n=0}^\infty c_n (z + \gamma / (1 - \gamma))^n$ converges to $f(z)$ for every
$z \in \Omega_\gamma$, then $f$ is complex differentiable on $\Omega_\gamma$ and
`shiftedTaylorCoeff γ f n = c n` for all $n$. -/
theorem differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    {c : ℕ → ℂ}
    (h : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ c n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z)) :
    DifferentiableOn ℂ f (shiftedDisk γ) ∧ ∀ n : ℕ, shiftedTaylorCoeff γ f n = c n := by
  have hpull : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (c n / (1 - (γ : ℂ)) ^ n) * ξ ^ n) ((f ∘ fromUnitDisk γ) ξ) := by
    intro ξ hξ
    have hz : fromUnitDisk γ ξ ∈ shiftedDisk γ := mapsTo_fromUnitDisk_shiftedDisk hγ hξ
    refine (h (fromUnitDisk γ ξ) hz).congr_fun fun n ↦ ?_
    rw [← sub_shiftedCenter_eq, fromUnitDisk_sub_shiftedCenter, div_pow]
    ring
  obtain ⟨hφ_diff, hφ_coeff⟩ := differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hpull
  have hf_diff : DifferentiableOn ℂ f (shiftedDisk γ) :=
    (hφ_diff.comp (differentiable_toUnitDisk γ).differentiableOn
      (mapsTo_toUnitDisk_unitDisk hγ)).congr fun z _ ↦ by
        simp only [Function.comp_apply, fromUnitDisk_toUnitDisk hγ.ne]
  refine ⟨hf_diff, fun n ↦ ?_⟩
  have hpow_ne : ((1 : ℂ) - (γ : ℂ)) ^ n ≠ 0 := pow_ne_zero n (one_sub_ofReal_ne_zero hγ.ne)
  have hcoeff := (taylorCoeffAtZero_comp_fromUnitDisk hγ hf_diff n).symm.trans (hφ_coeff n)
  exact (div_left_inj₀ hpow_ne).mp hcoeff

/-- Positive-degree power-series bridge on `shiftedDisk γ` ($\gamma < 1$): if
$\sum_{n=1}^\infty b_n (z + \gamma / (1 - \gamma))^n$ converges to $g(z)$ for every
$z \in \Omega_\gamma$, then $g$ is complex differentiable on $\Omega_\gamma$,
$g(c_\gamma) = 0$, and `shiftedTaylorCoeff γ g (n + 1) = b (n + 1)` for all $n$. -/
theorem differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ {γ : ℝ} (hγ : γ < 1)
    {g : ℂ → ℂ} {b : ℕ → ℂ}
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z)) :
    DifferentiableOn ℂ g (shiftedDisk γ) ∧
      g (shiftedCenter γ) = 0 ∧
      ∀ n : ℕ, shiftedTaylorCoeff γ g (n + 1) = b (n + 1) := by
  let b' : ℕ → ℂ := fun n ↦ if n = 0 then 0 else b n
  have hfull : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b' n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (g z) := fun z hz ↦ by
    refine (hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ b' n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) 1).mp ?_
    simpa [b', Finset.sum_range_one] using hg_sum z hz
  obtain ⟨hg_diff, hcoeff⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hfull
  have hg0 : g (shiftedCenter γ) = 0 := by
    simpa [b', shiftedTaylorCoeff_zero] using hcoeff 0
  exact ⟨hg_diff, hg0, fun n ↦ by simpa [b'] using hcoeff (n + 1)⟩

/-- Shifted Bohr majorant series
$M_f^\gamma(\rho) = \sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n$ associated with expansions
around `shiftedCenter γ`. -/
noncomputable def shiftedMajorant (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (‖shiftedTaylorCoeff γ f n‖ / (1 - γ) ^ n) * ρ ^ n

/-- Definitional formula for `shiftedMajorant`. -/
theorem shiftedMajorant_def (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedMajorant γ f ρ = ∑' n : ℕ, (‖shiftedTaylorCoeff γ f n‖ / (1 - γ) ^ n) * ρ ^ n := rfl

/-- Equivalent quotient-power form $\sum_{n=0}^\infty |a_n| (\rho / (1 - \gamma))^n$ of
`shiftedMajorant`. -/
theorem shiftedMajorant_eq_tsum_div_pow (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedMajorant γ f ρ = ∑' n : ℕ, ‖shiftedTaylorCoeff γ f n‖ * (ρ / (1 - γ)) ^ n := by
  rw [shiftedMajorant_def]
  refine tsum_congr fun n ↦ ?_
  rw [div_pow]
  ring

/-- At $\gamma = 0$, `shiftedMajorant 0 f ρ` coincides with `Complex.bohrMajorant f ρ`. -/
@[simp]
theorem shiftedMajorant_zero_left (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedMajorant 0 f ρ = Complex.bohrMajorant f ρ := by
  simp [shiftedMajorant_def, Complex.bohrMajorant_def]

/-- Pullback bridge: for $\gamma < 1$ and $f$ holomorphic on `shiftedDisk γ`,
`shiftedMajorant γ f ρ = Complex.bohrMajorant (f ∘ fromUnitDisk γ) ρ`. -/
theorem shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (ρ : ℝ) :
    shiftedMajorant γ f ρ = Complex.bohrMajorant (f ∘ fromUnitDisk γ) ρ := by
  rw [shiftedMajorant_def, Complex.bohrMajorant_def]
  exact tsum_congr fun n ↦ (congrArg (· * ρ ^ n)
    (norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hf n)).symm

/-- Summability of the `shiftedMajorant` series for $\gamma < 1$, $0 \le \rho < 1$, and $f$
holomorphic on `shiftedDisk γ`. -/
theorem summable_shiftedMajorant {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ (‖shiftedTaylorCoeff γ f n‖ / (1 - γ) ^ n) * ρ ^ n := by
  have hcomp : DifferentiableOn ℂ (f ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hf.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  exact (Complex.summable_norm_taylorCoeffAtZero_mul_pow hcomp
    (by rwa [abs_of_nonneg hρ0])).congr fun n ↦ by
      rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hf n]

/-- Shifted-disk Bohr radius $B_{\Omega_\gamma}$ of $\mathcal{B}(\Omega_\gamma)$ with respect to
series centered at `shiftedCenter γ`. -/
noncomputable def shiftedBohrRadius (γ : ℝ) : ℝ :=
  sSup {ρ : ℝ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) f → shiftedMajorant γ f ρ ≤ 1}

/-- Definitional formula for `shiftedBohrRadius`. -/
theorem shiftedBohrRadius_def (γ : ℝ) :
    shiftedBohrRadius γ =
      sSup {ρ : ℝ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) f → shiftedMajorant γ f ρ ≤ 1} := rfl

end BoundedAnalyticAndSeries

end Papers.arxiv_2603_16834
