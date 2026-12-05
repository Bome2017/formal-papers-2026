module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2608_22640.RadialLinearBVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Global Well-Posedness and Expansion Dynamics of the Radial Free-Boundary Problem

Global existence, uniqueness, `C²` regularity, and long-time expansion dynamics for the
dimensionless radial moving-boundary problem of an expanding bacterial colony
(`arXiv:2608.22640v1`).

## Main declarations

* `radialTotalFlux`, `radialSpeed`: total outer boundary flux `S(R) = R c_R'(R)` and radial
  expansion speed `H(R) = c_R'(R) = S(R) / R`, with global `3 / 2`-Lipschitz continuity on `ℝ`
  and `C¹((0, ∞))` smoothness (`abs_radialSpeed_sub_lt`, `lipschitzWith_radialSpeed`,
  `contDiffOn_radialSpeed`).
* `radialMovingRadius`, `radialMovingConc`, `radialMovingPressure`: canonical global radial
  free-boundary radius `R(t)`, nutrient concentration `c(r, t)`, and pressure `p(r, t)`.
* `IsRadialMovingSol`, `IsRadialPressureMovingSol`, `isRadialPressureMovingSol_iff`: solution
  predicates for the compact and pressure-coupled radial moving-boundary systems and their exact
  equivalence via `p = c₀ - c`.
* `isRadialMovingSol_radialMoving`, `isRadialMovingSol_unique`, `existsUnique_isRadialMovingSol`:
  global existence, `C²` regularity, and uniqueness of `(c, R)`.
* `deriv_radialMoving_bounds`, `radialMoving_dynamics`, `radialMoving_diskArea_dynamics`,
  `radialMoving_benchmark_nonvacuous`: uniform speed bounds `C₁ ≤ R'(t) ≤ C₂`, linear radius
  growth `R(t) = O(t)`, strict monotonicity and `O(t)` growth of `([R(t)]²)'` and disk-area rate
  `(π [R(t)]²)'`, and concrete intended-domain non-vacuity.
* `radialSpeed_lt_sqrt`, `tendsto_radialSpeed_atTop`, `tendsto_radialSpeed_boundaryLayer`,
  `deriv_of_isRadialMovingSol_lt_sqrt`, `tendsto_deriv_of_isRadialMovingSol_atTop`,
  `tendsto_deriv_of_isRadialMovingSol_boundaryLayer`, `tendsto_deriv_radialMovingRadius_atTop`:
  strict sub-asymptotic velocity bound `R'(t) < √(2 Λ(c₀))` and exact large-time speed
  convergence `lim_{t → ∞} R'(t) = √(2 Λ(c₀)) = -c̄'(0)` (`\eqref{exact_asymptotics}`).

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 4.1 (`\label{vfbp2d-nondim}`, lines 3384–3412):
    `IsRadialPressureMovingSol`, `IsRadialMovingSol`, `isRadialPressureMovingSol_iff`.
  - Section 4.2 (`\label{bar_bar_C}`, lines 3483–3522):
    `radialSpeed_lt_sqrt`, `tendsto_radialSpeed_atTop`, `tendsto_radialSpeed_boundaryLayer`,
    `deriv_of_isRadialMovingSol_lt_sqrt`, `tendsto_deriv_of_isRadialMovingSol_atTop`,
    `tendsto_deriv_of_isRadialMovingSol_boundaryLayer`, `tendsto_deriv_radialMovingRadius_atTop`.
  - Section 4.4 (`\label{thm:hfbp-wellposed}`, lines 4220–4232, 4297–4448):
    `radialTotalFlux`, `radialSpeed`, `abs_radialSpeed_sub_lt`, `lipschitzWith_radialSpeed`,
    `contDiffOn_radialSpeed`, `radialMovingRadius`, `radialMovingConc`, `radialMovingPressure`,
    `isRadialMovingSol_radialMoving`, `isRadialMovingSol_unique`, `existsUnique_isRadialMovingSol`.
  - Section 4.4 (`\label{t:dynamics}`, lines 4452–4483): `deriv_radialMoving_bounds`,
    `strictMonoOn_deriv_sq_radialMoving`, `isBigO_deriv_sq_radialMoving`, `radialMoving_dynamics`,
    `radialMoving_diskArea_dynamics`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff NNReal

namespace Papers.arxiv_2608_22640

/-! ### Total boundary flux `S(R)` and radial expansion speed `H(R)` -/

/-- Total outer radial nutrient flux `S(R) = R c_R'(R)` for `R > 0`, extended by `0` for `R ≤ 0`. -/
def radialTotalFlux (c₀ R : ℝ) : ℝ :=
  if 0 < R then R * derivWithin (radialSteadySol R c₀) (Icc 0 R) R else 0

/-- Unfolds `radialTotalFlux`. -/
theorem radialTotalFlux_def (c₀ R : ℝ) :
    radialTotalFlux c₀ R =
      if 0 < R then R * derivWithin (radialSteadySol R c₀) (Icc 0 R) R else 0 := by rfl

/-- Evaluation of `radialTotalFlux` for `0 < R`. -/
theorem radialTotalFlux_of_pos {c₀ R : ℝ} (hR : 0 < R) :
    radialTotalFlux c₀ R = R * derivWithin (radialSteadySol R c₀) (Icc 0 R) R := by
  simp [radialTotalFlux, hR]

/-- Evaluation of `radialTotalFlux` for `R ≤ 0`. -/
theorem radialTotalFlux_of_nonpos {c₀ R : ℝ} (hR : R ≤ 0) : radialTotalFlux c₀ R = 0 := by
  simp [radialTotalFlux, not_lt.mpr hR]

/-- Integral representation `S(R) = ∫₀ᴿ r λ(c_R(r)) dr` for `0 < c₀` and `0 < R`. -/
theorem radialTotalFlux_eq_integral {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    radialTotalFlux c₀ R = ∫ r in (0 : ℝ)..R, r * monodRate (radialSteadySol R c₀ r) := by
  rw [radialTotalFlux_of_pos hR, radius_mul_derivWithin_radialSteadySol_eq_integral hR hc₀]

/-- Rescaled unit-disk representation `S(R) = ĉ_R'(1)` for `0 < c₀` and `0 < R`. -/
theorem radialTotalFlux_eq_derivWithin_radialUnitSol_one {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    radialTotalFlux c₀ R = derivWithin (radialUnitSol R c₀) (Icc 0 1) 1 := by
  rw [radialTotalFlux_of_pos hR, derivWithin_radialUnitSol_one hR hc₀]

/-- Positivity `0 < radialTotalFlux c₀ R` for `0 < c₀` and `0 < R`. -/
theorem radialTotalFlux_pos {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) : 0 < radialTotalFlux c₀ R := by
  rw [radialTotalFlux_of_pos hR]
  exact mul_pos hR (derivWithin_radialSteadySol_at_radius_pos hR hc₀)

/-- Strict monotonicity of `R ↦ radialTotalFlux c₀ R` on `(0, ∞)` for `0 < c₀`. -/
theorem strictMonoOn_radialTotalFlux {c₀ : ℝ} (hc₀ : 0 < c₀) :
    StrictMonoOn (radialTotalFlux c₀) (Ioi 0) := fun R₁ hR₁ R₂ _ hlt ↦ by
  rw [radialTotalFlux_of_pos hR₁, radialTotalFlux_of_pos (hR₁.trans hlt)]
  exact mul_derivWithin_radialSteadySol_lt_of_lt hc₀ hR₁ hlt

private lemma integral_id_eq_sq_sub (a b : ℝ) :
    (∫ r in a..b, r) = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun s ↦ s ^ 2 / 2) r r := fun r ↦
    (((hasDerivAt_id' r).pow 2).div_const 2).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
    (continuous_id'.intervalIntegrable a b)]; ring

/-- Strict upper bound `radialTotalFlux c₀ R < R² / 2` for `0 < c₀` and `0 < R`. -/
theorem radialTotalFlux_lt_sq_div_two {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    radialTotalFlux c₀ R < R ^ 2 / 2 := by
  rw [radialTotalFlux_eq_integral hc₀ hR]
  have hid : R ^ 2 / 2 = ∫ r in (0 : ℝ)..R, r := by rw [integral_id_eq_sq_sub]; ring
  rw [hid, ← sub_pos, ← intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 R)
    ((continuousOn_mul_monodRate_radialSteadySol hR hc₀).intervalIntegrable_of_Icc (μ := volume)
      hR.le)]
  refine intervalIntegral.integral_pos hR
    (continuousOn_id.sub (continuousOn_mul_monodRate_radialSteadySol hR hc₀)) (fun r hr ↦ ?_)
    ⟨R / 2, ⟨(half_pos hR).le, by linarith⟩, ?_⟩
  · have hm : monodRate (radialSteadySol R c₀ r) ≤ 1 := by
      rw [monodRate_def]
      exact div_le_one_of_le₀ (by linarith [radialSteadySol_pos (r := r) hR hc₀])
        (by linarith [radialSteadySol_pos (r := r) hR hc₀])
    nlinarith [hr.1]
  · have hm : monodRate (radialSteadySol R c₀ (R / 2)) < 1 := by
      rw [monodRate_def, div_lt_one (by linarith [radialSteadySol_pos (r := R / 2) hR hc₀])]
      linarith
    nlinarith [half_pos hR]

/-- Upper bound `radialTotalFlux c₀ R ≤ R² / 2` for `0 < c₀` and `0 < R`. -/
theorem radialTotalFlux_le_sq_div_two {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    radialTotalFlux c₀ R ≤ R ^ 2 / 2 :=
  (radialTotalFlux_lt_sq_div_two hc₀ hR).le

/-- Increment bound `0 < S(R₂) - S(R₁) < (R₁ + R₂) (R₂ - R₁) / 2` for `0 < R₁ < R₂`. -/
theorem radialTotalFlux_sub_lt {c₀ R₁ R₂ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    0 < radialTotalFlux c₀ R₂ - radialTotalFlux c₀ R₁ ∧
      radialTotalFlux c₀ R₂ - radialTotalFlux c₀ R₁ < (R₁ + R₂) * (R₂ - R₁) / 2 := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  refine ⟨sub_pos.mpr (strictMonoOn_radialTotalFlux hc₀ hR₁ hR₂ hR₁₂), ?_⟩
  rw [radialTotalFlux_eq_integral hc₀ hR₂, radialTotalFlux_eq_integral hc₀ hR₁]
  have hc₂ := continuousOn_mul_monodRate_radialSteadySol hR₂ hc₀
  have hc₁ := continuousOn_mul_monodRate_radialSteadySol hR₁ hc₀
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((hc₂.mono (Icc_subset_Icc_right hR₁₂.le)).intervalIntegrable_of_Icc (μ := volume) hR₁.le)
    ((hc₂.mono (Icc_subset_Icc_left hR₁.le)).intervalIntegrable_of_Icc (μ := volume) hR₁₂.le)).symm
  rw [hsplit]
  have hle_first : (∫ r in (0 : ℝ)..R₁, r * monodRate (radialSteadySol R₂ c₀ r)) ≤
      ∫ r in (0 : ℝ)..R₁, r * monodRate (radialSteadySol R₁ c₀ r) := by
    refine intervalIntegral.integral_mono_on hR₁.le
      ((hc₂.mono (Icc_subset_Icc_right hR₁₂.le)).intervalIntegrable_of_Icc (μ := volume) hR₁.le)
      (hc₁.intervalIntegrable_of_Icc (μ := volume) hR₁.le) fun r hr ↦
        mul_le_mul_of_nonneg_left ?_ hr.1
    exact (strictMonoOn_monodRate
      (mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := r) hR₂ hc₀]))
      (mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := r) hR₁ hc₀]))
      (radialSteadySol_lt_of_lt hc₀ hR₁ hR₁₂ r hr)).le
  have hlt_tail : (∫ r in R₁..R₂, r * monodRate (radialSteadySol R₂ c₀ r)) <
      (R₁ + R₂) * (R₂ - R₁) / 2 := by
    have hid : (R₁ + R₂) * (R₂ - R₁) / 2 = ∫ r in R₁..R₂, r := by
      rw [integral_id_eq_sq_sub]; ring
    rw [hid, ← sub_pos, ← intervalIntegral.integral_sub (continuous_id'.intervalIntegrable R₁ R₂)
      ((hc₂.mono (Icc_subset_Icc_left hR₁.le)).intervalIntegrable_of_Icc (μ := volume) hR₁₂.le)]
    refine intervalIntegral.integral_pos hR₁₂
      (continuousOn_id.sub (hc₂.mono (Icc_subset_Icc_left hR₁.le))) (fun r hr ↦ ?_)
      ⟨(R₁ + R₂) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · have hm : monodRate (radialSteadySol R₂ c₀ r) ≤ 1 := by
        rw [monodRate_def]
        exact div_le_one_of_le₀ (by linarith [radialSteadySol_pos (r := r) hR₂ hc₀])
          (by linarith [radialSteadySol_pos (r := r) hR₂ hc₀])
      nlinarith [hR₁, hr.1]
    · have hm : monodRate (radialSteadySol R₂ c₀ ((R₁ + R₂) / 2)) < 1 := by
        rw [monodRate_def,
          div_lt_one (by linarith [radialSteadySol_pos (r := (R₁ + R₂) / 2) hR₂ hc₀])]
        linarith
      nlinarith [hR₁, hR₁₂]
  linarith

/-- Radial colony boundary expansion speed `H(R) = c_R'(R) = S(R) / R` for `R > 0`, extended by `0`
for `R ≤ 0`. -/
def radialSpeed (c₀ R : ℝ) : ℝ :=
  if 0 < R then derivWithin (radialSteadySol R c₀) (Icc 0 R) R else 0

/-- Unfolds `radialSpeed`. -/
theorem radialSpeed_def (c₀ R : ℝ) :
    radialSpeed c₀ R =
      if 0 < R then derivWithin (radialSteadySol R c₀) (Icc 0 R) R else 0 := by rfl

/-- Evaluation of `radialSpeed` for `0 < R`. -/
theorem radialSpeed_of_pos {c₀ R : ℝ} (hR : 0 < R) :
    radialSpeed c₀ R = derivWithin (radialSteadySol R c₀) (Icc 0 R) R := by
  simp [radialSpeed, hR]

/-- Evaluation of `radialSpeed` for `R ≤ 0`. -/
theorem radialSpeed_of_nonpos {c₀ R : ℝ} (hR : R ≤ 0) : radialSpeed c₀ R = 0 := by
  simp [radialSpeed, not_lt.mpr hR]

/-- Quotient representation `H(R) = S(R) / R` for `0 < R`. -/
theorem radialSpeed_eq_div_radialTotalFlux {c₀ R : ℝ} (hR : 0 < R) :
    radialSpeed c₀ R = radialTotalFlux c₀ R / R := by
  rw [radialSpeed_of_pos hR, radialTotalFlux_of_pos hR, mul_div_cancel_left₀ _ hR.ne']

/-- Integral representation `H(R) = R⁻¹ ∫₀ᴿ r λ(c_R(r)) dr` for `0 < c₀` and `0 < R`. -/
theorem radialSpeed_eq_inv_mul_integral {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    radialSpeed c₀ R = R⁻¹ * ∫ r in (0 : ℝ)..R, r * monodRate (radialSteadySol R c₀ r) := by
  rw [radialSpeed_eq_div_radialTotalFlux hR, radialTotalFlux_eq_integral hc₀ hR, div_eq_inv_mul]

/-- Positivity `0 < radialSpeed c₀ R` for `0 < c₀` and `0 < R`. -/
theorem radialSpeed_pos {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) : 0 < radialSpeed c₀ R := by
  rw [radialSpeed_of_pos hR]; exact derivWithin_radialSteadySol_at_radius_pos hR hc₀

/-- Nonnegativity `0 ≤ radialSpeed c₀ R` for `0 < c₀` and all `R : ℝ`. -/
theorem radialSpeed_nonneg {c₀ : ℝ} (hc₀ : 0 < c₀) (R : ℝ) : 0 ≤ radialSpeed c₀ R := by
  rcases lt_or_ge 0 R with hR | hR
  · exact (radialSpeed_pos hc₀ hR).le
  · simp [radialSpeed_of_nonpos hR]

/-- Strict linear bound `radialSpeed c₀ R < R / 2` for `0 < c₀` and `0 < R`. -/
theorem radialSpeed_lt_half {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) : radialSpeed c₀ R < R / 2 := by
  rw [radialSpeed_eq_div_radialTotalFlux hR, div_lt_iff₀ hR]
  exact (radialTotalFlux_lt_sq_div_two hc₀ hR).trans_eq (by ring)

/-- Strict `(3 / 2)`-Lipschitz bound `|H(R₁) - H(R₂)| < (3 / 2) * |R₁ - R₂|` on `(0, ∞)`. -/
theorem abs_radialSpeed_sub_lt {c₀ R₁ R₂ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hne : R₁ ≠ R₂) :
    |radialSpeed c₀ R₁ - radialSpeed c₀ R₂| < (3 / 2) * |R₁ - R₂| := by
  wlog hlt : R₁ < R₂ generalizing R₁ R₂
  · rw [abs_sub_comm, abs_sub_comm R₁ R₂]
    exact this hR₂ hR₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  obtain ⟨hS_pos, hS_lt⟩ := radialTotalFlux_sub_lt hc₀ hR₁ hlt
  have hS1_pos := radialTotalFlux_pos hc₀ hR₁
  have hS1_lt := radialTotalFlux_lt_sq_div_two hc₀ hR₁
  have hsplit : radialSpeed c₀ R₁ - radialSpeed c₀ R₂ =
      (R₁⁻¹ - R₂⁻¹) * radialTotalFlux c₀ R₁ +
        R₂⁻¹ * (radialTotalFlux c₀ R₁ - radialTotalFlux c₀ R₂) := by
    rw [radialSpeed_eq_div_radialTotalFlux hR₁, radialSpeed_eq_div_radialTotalFlux hR₂,
      div_eq_inv_mul, div_eq_inv_mul]; ring
  have ht1 : |(R₁⁻¹ - R₂⁻¹) * radialTotalFlux c₀ R₁| < (1 / 2) * (R₂ - R₁) := by
    have hid : R₁⁻¹ - R₂⁻¹ = (R₂ - R₁) / (R₁ * R₂) := by field_simp [hR₁.ne', hR₂.ne']
    rw [hid, abs_mul, abs_of_pos (div_pos (sub_pos.mpr hlt) (mul_pos hR₁ hR₂)), abs_of_pos hS1_pos]
    calc (R₂ - R₁) / (R₁ * R₂) * radialTotalFlux c₀ R₁
        < (R₂ - R₁) / (R₁ * R₂) * (R₁ ^ 2 / 2) :=
          mul_lt_mul_of_pos_left hS1_lt (div_pos (sub_pos.mpr hlt) (mul_pos hR₁ hR₂))
      _ = (R₁ / (2 * R₂)) * (R₂ - R₁) := by field_simp [hR₁.ne', hR₂.ne']
      _ < (1 / 2) * (R₂ - R₁) := mul_lt_mul_of_pos_right
          ((div_lt_iff₀ (by positivity)).mpr (by linarith)) (sub_pos.mpr hlt)
  have ht2 : |R₂⁻¹ * (radialTotalFlux c₀ R₁ - radialTotalFlux c₀ R₂)| < R₂ - R₁ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hR₂), abs_sub_comm, abs_of_pos hS_pos]
    calc R₂⁻¹ * (radialTotalFlux c₀ R₂ - radialTotalFlux c₀ R₁)
        < R₂⁻¹ * ((R₁ + R₂) * (R₂ - R₁) / 2) :=
          mul_lt_mul_of_pos_left hS_lt (inv_pos.mpr hR₂)
      _ = ((R₁ + R₂) / (2 * R₂)) * (R₂ - R₁) := by field_simp [hR₂.ne']
      _ < 1 * (R₂ - R₁) := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith)) (sub_pos.mpr hlt)
      _ = R₂ - R₁ := one_mul _
  rw [abs_sub_comm R₁ R₂, abs_of_pos (sub_pos.mpr hlt)]
  linarith [hsplit ▸ abs_add_le ((R₁⁻¹ - R₂⁻¹) * radialTotalFlux c₀ R₁)
    (R₂⁻¹ * (radialTotalFlux c₀ R₁ - radialTotalFlux c₀ R₂))]

/-- Global `(3 / 2)`-Lipschitz bound `|radialSpeed c₀ R₁ - radialSpeed c₀ R₂| ≤ (3 / 2) * |R₁ - R₂|`
on all of `ℝ`. -/
theorem abs_radialSpeed_sub_le {c₀ : ℝ} (hc₀ : 0 < c₀) (R₁ R₂ : ℝ) :
    |radialSpeed c₀ R₁ - radialSpeed c₀ R₂| ≤ (3 / 2) * |R₁ - R₂| := by
  rcases eq_or_ne R₁ R₂ with rfl | hne; · simp
  wlog hle : R₁ ≤ R₂ generalizing R₁ R₂
  · rw [abs_sub_comm, abs_sub_comm R₁ R₂]; exact this R₂ R₁ hne.symm (le_of_not_ge hle)
  have hlt : R₁ < R₂ := lt_of_le_of_ne hle hne
  rcases lt_or_ge 0 R₁ with hR₁ | hR₁
  · exact (abs_radialSpeed_sub_lt hc₀ hR₁ (hR₁.trans hlt) hne).le
  · rcases lt_or_ge 0 R₂ with hR₂ | hR₂
    · rw [radialSpeed_of_nonpos hR₁, zero_sub, abs_neg, abs_of_pos (radialSpeed_pos hc₀ hR₂),
        abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      linarith [radialSpeed_lt_half hc₀ hR₂]
    · simp [radialSpeed_of_nonpos hR₁, radialSpeed_of_nonpos hR₂]

/-- `radialSpeed c₀` is globally `LipschitzWith (3 / 2)` on `ℝ`. -/
theorem lipschitzWith_radialSpeed {c₀ : ℝ} (hc₀ : 0 < c₀) :
    LipschitzWith (3 / 2 : ℝ≥0) (radialSpeed c₀) :=
  lipschitzWith_iff_dist_le_mul.mpr fun R₁ R₂ ↦ by
    simpa [Real.dist_eq] using abs_radialSpeed_sub_le hc₀ R₁ R₂

/-- `radialSpeed c₀` is continuous on all of `ℝ`. -/
theorem continuous_radialSpeed {c₀ : ℝ} (hc₀ : 0 < c₀) : Continuous (radialSpeed c₀) :=
  (lipschitzWith_radialSpeed hc₀).continuous

/-- `radialSpeed c₀` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_radialSpeed {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ContDiffOn ℝ 1 (radialSpeed c₀) (Ioi 0) := by
  have hinv : ContDiffOn ℝ 1 (fun R : ℝ ↦ R⁻¹) (Ioi 0) :=
    contDiffOn_id.inv fun R hR ↦ ne_of_gt hR
  refine (hinv.mul (contDiffOn_derivWithin_radialUnitSol_one hc₀)).congr fun R hR ↦ ?_
  rw [radialSpeed_eq_div_radialTotalFlux hR,
    radialTotalFlux_eq_derivWithin_radialUnitSol_one hc₀ hR, div_eq_inv_mul]

/-! ### Global ODE IVP `R'(t) = H(R(t))` and moving-boundary solution construction -/

private lemma integral_three_half_exp (b : ℝ) :
    (∫ s in (0 : ℝ)..b, (3 / 2 : ℝ) * Real.exp (3 * s)) = (Real.exp (3 * b) - 1) / 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.exp (3 * x) / 2)
      ((3 / 2 : ℝ) * Real.exp (3 * s)) s := fun s ↦
    (((hasDerivAt_id' s).const_mul 3).exp.div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable 0 b)]
  simp [sub_div]

private lemma integral_three_half_exp_neg (a : ℝ) :
    (∫ s in a..0, (3 / 2 : ℝ) * Real.exp (-3 * s)) = (Real.exp (-3 * a) - 1) / 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ -(Real.exp (-3 * x) / 2))
      ((3 / 2 : ℝ) * Real.exp (-3 * s)) s := fun s ↦
    ((((hasDerivAt_id' s).const_mul (-3)).exp.div_const 2).neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable a 0)]
  simp [sub_div]; ring

private lemma abs_integral_three_half_exp_le {T t M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : t ∈ Icc (-T) T) {g : ℝ → ℝ}
    (hg_le : ∀ s ∈ Icc (-T) T, |g s| ≤ ((3 / 2 : ℝ) * Real.exp (3 * |s|)) * M) :
    |∫ s in (0 : ℝ)..t, g s| ≤ (Real.exp (3 * |t|) / 2) * M := by
  have hmaj_cont : Continuous fun s : ℝ ↦ ((3 / 2 : ℝ) * Real.exp (3 * |s|)) * M :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      continuous_const)
  rcases le_or_gt 0 t with ht0 | ht0
  · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht0
      (Eventually.of_forall fun s hs ↦ Real.norm_eq_abs _ ▸
        hg_le s ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩)
      (hmaj_cont.intervalIntegrable 0 t)
    have hcongr : (∫ s in (0 : ℝ)..t, ((3 / 2 : ℝ) * Real.exp (3 * |s|)) * M) =
        (∫ s in (0 : ℝ)..t, (3 / 2 : ℝ) * Real.exp (3 * s)) * M := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht0] at hs; rw [abs_of_nonneg hs.1]
    rw [Real.norm_eq_abs, hcongr, integral_three_half_exp t] at hle
    rw [abs_of_nonneg ht0]; nlinarith
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_neg ht0, show 3 * -t = -3 * t by ring]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht0.le
      (Eventually.of_forall fun s hs ↦ Real.norm_eq_abs _ ▸
        hg_le s ⟨ht.1.trans hs.1.le, hs.2.trans hT⟩)
      (hmaj_cont.intervalIntegrable t 0)
    have hcongr : (∫ s in t..0, ((3 / 2 : ℝ) * Real.exp (3 * |s|)) * M) =
        (∫ s in t..0, (3 / 2 : ℝ) * Real.exp (-3 * s)) * M := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht0.le] at hs; rw [abs_of_nonpos hs.2, show 3 * -s = -3 * s by ring]
    rw [Real.norm_eq_abs, hcongr, integral_three_half_exp_neg t] at hle
    nlinarith

private lemma eqOn_Icc_symm_of_integral_radialSpeed {c₀ R₀ T : ℝ} (hc₀ : 0 < c₀) (hT : 0 ≤ T)
    {y₁ y₂ : ℝ → ℝ} (hy₁_cont : ContinuousOn y₁ (Icc (-T) T))
    (hy₂_cont : ContinuousOn y₂ (Icc (-T) T))
    (hy₁_int : ∀ t ∈ Icc (-T) T, y₁ t = R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (y₁ s))
    (hy₂_int : ∀ t ∈ Icc (-T) T, y₂ t = R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (y₂ s)) :
    EqOn y₁ y₂ (Icc (-T) T) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-3 * |t|) * |y₁ t - y₂ t|
  have hw_cont : ContinuousOn w (Icc (-T) T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn.mul
      (hy₁_cont.sub hy₂_cont).norm
  have hne : (Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
  have hbdd : BddAbove (w '' Icc (-T) T) := (isCompact_Icc.image_of_continuousOn hw_cont).bddAbove
  let M : ℝ := sSup (w '' Icc (-T) T)
  have hM_nn : 0 ≤ M := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans
    (le_csSup hbdd ⟨0, ⟨by linarith, hT⟩, rfl⟩)
  have hpt : ∀ t ∈ Icc (-T) T, w t ≤ M / 2 := fun t ht ↦ by
    have hint_diff : y₁ t - y₂ t =
        ∫ s in (0 : ℝ)..t, (radialSpeed c₀ (y₁ s) - radialSpeed c₀ (y₂ s)) := by
      have hc1 : ContinuousOn (fun s ↦ radialSpeed c₀ (y₁ s)) (uIcc 0 t) :=
        (continuous_radialSpeed hc₀).comp_continuousOn
          (hy₁_cont.mono (uIcc_subset_Icc ⟨by linarith, hT⟩ ht))
      have hc2 : ContinuousOn (fun s ↦ radialSpeed c₀ (y₂ s)) (uIcc 0 t) :=
        (continuous_radialSpeed hc₀).comp_continuousOn
          (hy₂_cont.mono (uIcc_subset_Icc ⟨by linarith, hT⟩ ht))
      rw [hy₁_int t ht, hy₂_int t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume))
          (hc2.intervalIntegrable (μ := volume))]
    have habs_le : |y₁ t - y₂ t| ≤ (Real.exp (3 * |t|) / 2) * M := by
      rw [hint_diff]
      refine abs_integral_three_half_exp_le hT hM_nn ht fun s hs ↦ ?_
      have hws : w s ≤ M := le_csSup hbdd ⟨s, hs, rfl⟩
      have hexp_id : |y₁ s - y₂ s| = Real.exp (3 * |s|) * w s := by
        dsimp [w]; rw [← mul_assoc, ← Real.exp_add, show 3 * |s| + -3 * |s| = 0 by ring,
          Real.exp_zero, one_mul]
      calc |radialSpeed c₀ (y₁ s) - radialSpeed c₀ (y₂ s)|
          ≤ (3 / 2) * |y₁ s - y₂ s| := abs_radialSpeed_sub_le hc₀ (y₁ s) (y₂ s)
        _ = (3 / 2) * Real.exp (3 * |s|) * w s := by rw [hexp_id]; ring
        _ ≤ (3 / 2) * Real.exp (3 * |s|) * M :=
          mul_le_mul_of_nonneg_left hws (by positivity)
    dsimp [w]
    calc Real.exp (-3 * |t|) * |y₁ t - y₂ t|
        ≤ Real.exp (-3 * |t|) * ((Real.exp (3 * |t|) / 2) * M) :=
          mul_le_mul_of_nonneg_left habs_le (Real.exp_pos _).le
      _ = M / 2 := by
          rw [← mul_assoc, show Real.exp (-3 * |t|) * (Real.exp (3 * |t|) / 2) =
            (Real.exp (-3 * |t|) * Real.exp (3 * |t|)) / 2 by ring, ← Real.exp_add,
            show -3 * |t| + 3 * |t| = 0 by ring, Real.exp_zero]; ring
  have hM_le : M ≤ M / 2 := csSup_le (hne.image w) fun _ ⟨t, ht, hval⟩ ↦ hval ▸ hpt t ht
  have hM0 : M = 0 := by linarith
  intro t ht
  have hwt : w t ≤ 0 := hM0 ▸ le_csSup hbdd ⟨t, ht, rfl⟩
  have habs0 : |y₁ t - y₂ t| ≤ 0 := by
    dsimp [w] at hwt; exact nonpos_of_mul_nonpos_right hwt (Real.exp_pos _)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

private lemma eqOn_Icc_nonneg_of_integral_radialSpeed {c₀ R₀ T : ℝ} (hc₀ : 0 < c₀) (hT : 0 ≤ T)
    {y₁ y₂ : ℝ → ℝ} (hy₁_cont : ContinuousOn y₁ (Icc 0 T))
    (hy₂_cont : ContinuousOn y₂ (Icc 0 T))
    (hy₁_int : ∀ t ∈ Icc 0 T, y₁ t = R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (y₁ s))
    (hy₂_int : ∀ t ∈ Icc 0 T, y₂ t = R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (y₂ s)) :
    EqOn y₁ y₂ (Icc 0 T) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-3 * t) * |y₁ t - y₂ t|
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hy₁_cont.sub hy₂_cont).norm
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  have hbdd : BddAbove (w '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn hw_cont).bddAbove
  let M : ℝ := sSup (w '' Icc 0 T)
  have hM_nn : 0 ≤ M := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans
    (le_csSup hbdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
  have hpt : ∀ t ∈ Icc 0 T, w t ≤ M / 2 := fun t ht ↦ by
    have hc1 : ContinuousOn (fun s ↦ radialSpeed c₀ (y₁ s)) (Icc 0 t) :=
      (continuous_radialSpeed hc₀).comp_continuousOn (hy₁_cont.mono (Icc_subset_Icc_right ht.2))
    have hc2 : ContinuousOn (fun s ↦ radialSpeed c₀ (y₂ s)) (Icc 0 t) :=
      (continuous_radialSpeed hc₀).comp_continuousOn (hy₂_cont.mono (Icc_subset_Icc_right ht.2))
    have hint_diff : y₁ t - y₂ t =
        ∫ s in (0 : ℝ)..t, (radialSpeed c₀ (y₁ s) - radialSpeed c₀ (y₂ s)) := by
      rw [hy₁_int t ht, hy₂_int t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc (μ := volume) ht.1)
          (hc2.intervalIntegrable_of_Icc (μ := volume) ht.1)]
    have hmaj_cont : Continuous fun s : ℝ ↦ ((3 / 2 : ℝ) * Real.exp (3 * s)) * M :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        continuous_const)
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun s ↦ radialSpeed c₀ (y₁ s) - radialSpeed c₀ (y₂ s))
      (g := fun s ↦ ((3 / 2 : ℝ) * Real.exp (3 * s)) * M) ht.1
      (Eventually.of_forall fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hws : w s ≤ M := le_csSup hbdd ⟨s, hs_Icc, rfl⟩
        have hexp_id : |y₁ s - y₂ s| = Real.exp (3 * s) * w s := by
          dsimp [w]; rw [← mul_assoc, ← Real.exp_add, show 3 * s + -3 * s = 0 by ring,
            Real.exp_zero, one_mul]
        rw [Real.norm_eq_abs]
        calc |radialSpeed c₀ (y₁ s) - radialSpeed c₀ (y₂ s)|
            ≤ (3 / 2) * (Real.exp (3 * s) * w s) :=
              hexp_id ▸ abs_radialSpeed_sub_le hc₀ _ _
          _ ≤ (3 / 2) * (Real.exp (3 * s) * M) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hws (Real.exp_pos _).le) (by positivity)
          _ = ((3 / 2 : ℝ) * Real.exp (3 * s)) * M := by ring)
      (hmaj_cont.intervalIntegrable 0 t)
    rw [Real.norm_eq_abs, ← hint_diff, intervalIntegral.integral_mul_const,
      integral_three_half_exp t] at hle
    have habs_le : |y₁ t - y₂ t| ≤ (Real.exp (3 * t) / 2) * M := by nlinarith
    dsimp [w]
    calc Real.exp (-3 * t) * |y₁ t - y₂ t|
        ≤ Real.exp (-3 * t) * ((Real.exp (3 * t) / 2) * M) :=
          mul_le_mul_of_nonneg_left habs_le (Real.exp_pos _).le
      _ = M / 2 := by
          rw [← mul_assoc, show Real.exp (-3 * t) * (Real.exp (3 * t) / 2) =
            (Real.exp (-3 * t) * Real.exp (3 * t)) / 2 by ring, ← Real.exp_add,
            show -3 * t + 3 * t = 0 by ring, Real.exp_zero]; ring
  have hM_le : M ≤ M / 2 := csSup_le (hne.image w) fun _ ⟨t, ht, hval⟩ ↦ hval ▸ hpt t ht
  have hM0 : M = 0 := by linarith
  intro t ht
  have hwt : w t ≤ 0 := hM0 ▸ le_csSup hbdd ⟨t, ht, rfl⟩
  have habs0 : |y₁ t - y₂ t| ≤ 0 := by
    dsimp [w] at hwt; exact nonpos_of_mul_nonpos_right hwt (Real.exp_pos _)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

private abbrev odeBox (N : ℕ) : Set ℝ := Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)

private lemma odeBox_le (N : ℕ) : -((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
  linarith [Nat.cast_nonneg (α := ℝ) N]

private lemma zero_mem_odeBox (N : ℕ) : (0 : ℝ) ∈ odeBox N :=
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], by positivity⟩

private def odeUnweight (N : ℕ) (w : C(odeBox N, ℝ)) (s : ℝ) : ℝ :=
  Real.exp (3 * |s|) * IccExtend (odeBox_le N) w s

private lemma continuous_odeUnweight (N : ℕ) (w : C(odeBox N, ℝ)) :
    Continuous (odeUnweight N w) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
    (continuous_IccExtend_iff.mpr w.continuous)

private def odeRaw (c₀ R₀ : ℝ) (N : ℕ) (w : C(odeBox N, ℝ)) (t : ℝ) : ℝ :=
  R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (odeUnweight N w s)

private lemma hasDerivAt_odeRaw {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) (N : ℕ) (w : C(odeBox N, ℝ))
    (t : ℝ) :
    HasDerivAt (odeRaw c₀ R₀ N w) (radialSpeed c₀ (odeUnweight N w t)) t := by
  have hc : Continuous fun s : ℝ ↦ radialSpeed c₀ (odeUnweight N w s) :=
    (continuous_radialSpeed hc₀).comp (continuous_odeUnweight N w)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add R₀

private def odeOp {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) (N : ℕ) (w : C(odeBox N, ℝ)) :
    C(odeBox N, ℝ) :=
  ⟨fun t ↦ Real.exp (-3 * |(t : ℝ)|) * odeRaw c₀ R₀ N w t,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val.abs)).mul
      ((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_odeRaw hc₀ R₀ N w s).continuousAt).comp continuous_subtype_val)⟩

private lemma contractingWith_odeOp {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) (N : ℕ) :
    ContractingWith (1 / 2 : ℝ≥0) (odeOp hc₀ R₀ N) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
  simp only [ContinuousMap.sub_apply, odeOp, ContinuousMap.coe_mk, Real.norm_eq_abs, ← mul_sub,
    odeRaw, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc (w : C(odeBox N, ℝ)) : Continuous fun s : ℝ ↦ radialSpeed c₀ (odeUnweight N w s) :=
    (continuous_radialSpeed hc₀).comp (continuous_odeUnweight N w)
  rw [← intervalIntegral.integral_sub ((hc w₁).intervalIntegrable 0 t)
    ((hc w₂).intervalIntegrable 0 t)]
  have hint_le : |∫ s in (0 : ℝ)..t,
      (radialSpeed c₀ (odeUnweight N w₁ s) - radialSpeed c₀ (odeUnweight N w₂ s))| ≤
      (Real.exp (3 * |t|) / 2) * ‖w₁ - w₂‖ := by
    refine abs_integral_three_half_exp_le (by positivity) (norm_nonneg _) ht fun s hs ↦ ?_
    have hunw : |odeUnweight N w₁ s - odeUnweight N w₂ s| ≤
        Real.exp (3 * |s|) * ‖w₁ - w₂‖ := by
      dsimp [odeUnweight]
      rw [IccExtend_of_mem (odeBox_le N) w₁ hs, IccExtend_of_mem (odeBox_le N) w₂ hs,
        ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (w₁ - w₂) ⟨s, hs⟩)
        (Real.exp_pos _).le
    exact (abs_radialSpeed_sub_le hc₀ _ _).trans
      ((mul_le_mul_of_nonneg_left hunw (by positivity)).trans_eq (by ring))
  calc Real.exp (-3 * |t|) * |∫ s in (0 : ℝ)..t,
        (radialSpeed c₀ (odeUnweight N w₁ s) - radialSpeed c₀ (odeUnweight N w₂ s))|
      ≤ Real.exp (-3 * |t|) * ((Real.exp (3 * |t|) / 2) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = (1 / 2) * ‖w₁ - w₂‖ := by
        rw [← mul_assoc, show Real.exp (-3 * |t|) * (Real.exp (3 * |t|) / 2) =
          (Real.exp (-3 * |t|) * Real.exp (3 * |t|)) / 2 by ring, ← Real.exp_add,
          show -3 * |t| + 3 * |t| = 0 by ring, Real.exp_zero]

private def odeLocalSol {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) (N : ℕ) : ℝ → ℝ :=
  odeRaw c₀ R₀ N (ContractingWith.fixedPoint (odeOp hc₀ R₀ N) (contractingWith_odeOp hc₀ R₀ N))

private lemma odeLocalSol_props {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) (N : ℕ) :
    Continuous (odeLocalSol hc₀ R₀ N) ∧
      (∀ t ∈ odeBox N,
        odeLocalSol hc₀ R₀ N t =
          R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (odeLocalSol hc₀ R₀ N s)) ∧
      ∀ t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1),
        HasDerivAt (odeLocalSol hc₀ R₀ N) (radialSpeed c₀ (odeLocalSol hc₀ R₀ N t)) t := by
  let w := ContractingWith.fixedPoint (odeOp hc₀ R₀ N) (contractingWith_odeOp hc₀ R₀ N)
  have hfp : odeOp hc₀ R₀ N w = w :=
    ContractingWith.fixedPoint_isFixedPt (contractingWith_odeOp hc₀ R₀ N)
  have hunw : ∀ s ∈ odeBox N, odeUnweight N w s = odeLocalSol hc₀ R₀ N s := fun s hs ↦ by
    have hpt := congr_arg (fun g : C(odeBox N, ℝ) ↦ g ⟨s, hs⟩) hfp
    simp only [odeOp, ContinuousMap.coe_mk] at hpt; dsimp [odeUnweight, odeLocalSol]
    rw [IccExtend_of_mem (odeBox_le N) w hs, ← hpt, ← mul_assoc, ← Real.exp_add,
      show 3 * |s| + -3 * |s| = 0 by ring, Real.exp_zero, one_mul]
  refine ⟨continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_odeRaw hc₀ R₀ N w t).continuousAt,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [show odeLocalSol hc₀ R₀ N t = odeRaw c₀ R₀ N w t from rfl]; dsimp only [odeRaw]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hunw s (uIcc_subset_Icc (zero_mem_odeBox N) ht hs)]
  · have hd := hasDerivAt_odeRaw hc₀ R₀ N w t
    rwa [hunw t (Ioo_subset_Icc_self ht)] at hd

private lemma odeLocalSol_eq_of_mem {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) {N K : ℕ} {t : ℝ}
    (htN : t ∈ odeBox N) (htK : t ∈ odeBox K) :
    odeLocalSol hc₀ R₀ N t = odeLocalSol hc₀ R₀ K t := by
  wlog hle : N ≤ K generalizing N K
  · exact (this htK htN (le_of_not_ge hle)).symm
  have hsub : odeBox N ⊆ odeBox K := fun s hs ↦ by
    have hNK : (N : ℝ) ≤ K := Nat.cast_le.mpr hle
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hN_c, hN_i, _⟩ := odeLocalSol_props hc₀ R₀ N
  obtain ⟨hK_c, hK_i, _⟩ := odeLocalSol_props hc₀ R₀ K
  exact eqOn_Icc_symm_of_integral_radialSpeed hc₀ (by positivity) hN_c.continuousOn
    hK_c.continuousOn hN_i (fun s hs ↦ hK_i s (hsub hs)) htN

/-- Canonical global radius trajectory `radialMovingRadius c₀ R₀` solving
`R'(t) = radialSpeed c₀ (R t)` with `R(0) = R₀`. -/
def radialMovingRadius (c₀ R₀ t : ℝ) : ℝ :=
  if hc₀ : 0 < c₀ then odeLocalSol hc₀ R₀ (Nat.floor |t|) t else R₀

/-- Canonical nutrient concentration `c(r, t) = radialSteadySol (R(t)) c₀ r` of the radial
free-boundary problem. -/
def radialMovingConc (c₀ R₀ r t : ℝ) : ℝ :=
  radialSteadySol (radialMovingRadius c₀ R₀ t) c₀ r

/-- Canonical pressure `p(r, t) = c₀ - c(r, t)` of the radial free-boundary problem. -/
def radialMovingPressure (c₀ R₀ r t : ℝ) : ℝ :=
  c₀ - radialMovingConc c₀ R₀ r t

/-- Unfolds `radialMovingConc`. -/
theorem radialMovingConc_def (c₀ R₀ r t : ℝ) :
    radialMovingConc c₀ R₀ r t = radialSteadySol (radialMovingRadius c₀ R₀ t) c₀ r := by rfl

/-- Unfolds `radialMovingPressure`. -/
theorem radialMovingPressure_def (c₀ R₀ r t : ℝ) :
    radialMovingPressure c₀ R₀ r t = c₀ - radialMovingConc c₀ R₀ r t := by rfl

private lemma radialMovingRadius_eq_odeLocalSol {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (N : ℕ) {t : ℝ}
    (ht : t ∈ odeBox N) : radialMovingRadius c₀ R₀ t = odeLocalSol hc₀ R₀ N t := by
  simp only [radialMovingRadius, hc₀, ↓reduceDIte]
  have hlt : |t| < (Nat.floor |t| : ℝ) + 1 := Nat.lt_floor_add_one |t|
  exact odeLocalSol_eq_of_mem hc₀ R₀ ⟨by linarith [(abs_lt.mp hlt).1],
    by linarith [(abs_lt.mp hlt).2]⟩ ht

/-- Initial condition `radialMovingRadius c₀ R₀ 0 = R₀`. -/
@[simp]
theorem radialMovingRadius_zero (c₀ R₀ : ℝ) : radialMovingRadius c₀ R₀ 0 = R₀ := by
  by_cases hc₀ : 0 < c₀
  · rw [radialMovingRadius_eq_odeLocalSol hc₀ 0 ⟨by norm_num, by norm_num⟩,
      (odeLocalSol_props hc₀ R₀ 0).2.1 0 ⟨by norm_num, by norm_num⟩,
      intervalIntegral.integral_same, add_zero]
  · simp [radialMovingRadius, hc₀]

/-- `radialMovingRadius c₀ R₀` satisfies `R'(t) = radialSpeed c₀ (R(t))` at every `t : ℝ`. -/
theorem hasDerivAt_radialMovingRadius {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ t : ℝ) :
    HasDerivAt (radialMovingRadius c₀ R₀) (radialSpeed c₀ (radialMovingRadius c₀ R₀ t)) t := by
  let N : ℕ := Nat.floor |t| + 1
  have hlt : |t| < (N : ℝ) + 1 := by
    have := Nat.lt_floor_add_one |t|; push_cast [N]; linarith
  have ht_Ioo : t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := abs_lt.mp hlt
  have hev : radialMovingRadius c₀ R₀ =ᶠ[𝓝 t] odeLocalSol hc₀ R₀ N :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦
      radialMovingRadius_eq_odeLocalSol hc₀ N (Ioo_subset_Icc_self hs)
  have hd := (odeLocalSol_props hc₀ R₀ N).2.2 t ht_Ioo
  rw [← radialMovingRadius_eq_odeLocalSol hc₀ N (Ioo_subset_Icc_self ht_Ioo)] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Global `C¹` regularity of `radialMovingRadius c₀ R₀` on `ℝ`. -/
theorem contDiff_one_radialMovingRadius {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) :
    ContDiff ℝ 1 (radialMovingRadius c₀ R₀) := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_radialMovingRadius hc₀ R₀ t).differentiableAt, by simp, ?_⟩
  have hcont : Continuous (radialMovingRadius c₀ R₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_radialMovingRadius hc₀ R₀ t).continuousAt
  exact contDiff_zero.mpr (((continuous_radialSpeed hc₀).comp hcont).congr fun t ↦
    ((hasDerivAt_radialMovingRadius hc₀ R₀ t).deriv).symm)

/-- Monotonicity of `radialMovingRadius c₀ R₀` on `ℝ` for `0 < c₀`. -/
theorem monotone_radialMovingRadius {c₀ : ℝ} (hc₀ : 0 < c₀) (R₀ : ℝ) :
    Monotone (radialMovingRadius c₀ R₀) :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_radialMovingRadius hc₀ R₀ t).differentiableAt)
    fun t ↦ by rw [(hasDerivAt_radialMovingRadius hc₀ R₀ t).deriv]; exact radialSpeed_nonneg hc₀ _

/-- Lower bound `R₀ ≤ radialMovingRadius c₀ R₀ t` for `0 < c₀` and `0 ≤ t`. -/
theorem le_radialMovingRadius_of_nonneg {c₀ R₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 ≤ t) :
    R₀ ≤ radialMovingRadius c₀ R₀ t :=
  calc R₀ = radialMovingRadius c₀ R₀ 0 := (radialMovingRadius_zero c₀ R₀).symm
    _ ≤ radialMovingRadius c₀ R₀ t := monotone_radialMovingRadius hc₀ R₀ ht

/-- Positivity `0 < radialMovingRadius c₀ R₀ t` for `0 < c₀`, `0 < R₀`, and `0 ≤ t`. -/
theorem radialMovingRadius_pos {c₀ R₀ t : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) (ht : 0 ≤ t) :
    0 < radialMovingRadius c₀ R₀ t :=
  hR₀.trans_le (le_radialMovingRadius_of_nonneg hc₀ ht)

/-- Strict monotonicity of `radialMovingRadius c₀ R₀` on `[0, ∞)` for `0 < c₀` and `0 < R₀`. -/
theorem strictMonoOn_radialMovingRadius {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    StrictMonoOn (radialMovingRadius c₀ R₀) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_one_radialMovingRadius hc₀ R₀).continuous.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_radialMovingRadius hc₀ R₀ t).deriv]
  exact radialSpeed_pos hc₀ (radialMovingRadius_pos hc₀ hR₀ ht.le)

/-- `C²([0, ∞))` regularity of `radialMovingRadius c₀ R₀` for `0 < c₀` and `0 < R₀`. -/
theorem contDiffOn_two_radialMovingRadius {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    ContDiffOn ℝ 2 (radialMovingRadius c₀ R₀) (Ici 0) := by
  let R := radialMovingRadius c₀ R₀
  have hR_c1 : ContDiff ℝ 1 R := contDiff_one_radialMovingRadius hc₀ R₀
  let U : Set ℝ := {t : ℝ | 0 < R t}
  have hU_open : IsOpen U := isOpen_lt continuous_const hR_c1.continuous
  have hsub : Ici 0 ⊆ U := fun t ht ↦ radialMovingRadius_pos hc₀ hR₀ ht
  have hc2_U : ContDiffOn ℝ 2 R U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun t _ ↦ (hasDerivAt_radialMovingRadius hc₀ R₀ t).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    exact ((contDiffOn_radialSpeed hc₀).comp hR_c1.contDiffOn fun t ht ↦ ht).congr fun t _ ↦
      (hasDerivAt_radialMovingRadius hc₀ R₀ t).deriv
  exact hc2_U.mono hsub

/-! ### Solution predicates, pressure bridge, and global well-posedness -/

/-- Solution predicate for the compact dimensionless radial free-boundary problem:
`R ∈ C²([0, ∞))`, `R(t) > 0` and `c(·, t) ∈ C²([0, R(t)])` nonnegative for `t ≥ 0`,
`c(·, t)` solves `IsRadialSteadySol (R t) c₀` and `R'(t) = ∂_r c(R(t), t)` for `t > 0`, and
`R(0) = R₀`. -/
def IsRadialMovingSol (c₀ R₀ : ℝ) (c : ℝ → ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 R (Ici 0) ∧ (∀ t ≥ 0, 0 < R t) ∧
    (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ c r t) (Icc 0 (R t))) ∧
    (∀ t ≥ 0, ∀ r ∈ Icc 0 (R t), 0 ≤ c r t) ∧
    (∀ t > 0, IsRadialSteadySol (R t) c₀ (fun r ↦ c r t)) ∧
    (∀ t > 0, deriv R t = derivWithin (fun r ↦ c r t) (Icc 0 (R t)) (R t)) ∧
    R 0 = R₀

/-- Unfolds `IsRadialMovingSol`. -/
theorem isRadialMovingSol_def (c₀ R₀ : ℝ) (c : ℝ → ℝ → ℝ) (R : ℝ → ℝ) :
    IsRadialMovingSol c₀ R₀ c R = (ContDiffOn ℝ 2 R (Ici 0) ∧ (∀ t ≥ 0, 0 < R t) ∧
      (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ c r t) (Icc 0 (R t))) ∧
      (∀ t ≥ 0, ∀ r ∈ Icc 0 (R t), 0 ≤ c r t) ∧
      (∀ t > 0, IsRadialSteadySol (R t) c₀ (fun r ↦ c r t)) ∧
      (∀ t > 0, deriv R t = derivWithin (fun r ↦ c r t) (Icc 0 (R t)) (R t)) ∧
      R 0 = R₀) := by rfl

/-- Equivalence form of `IsRadialMovingSol`. -/
theorem isRadialMovingSol_iff {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ} :
    IsRadialMovingSol c₀ R₀ c R ↔ ContDiffOn ℝ 2 R (Ici 0) ∧ (∀ t ≥ 0, 0 < R t) ∧
      (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ c r t) (Icc 0 (R t))) ∧
      (∀ t ≥ 0, ∀ r ∈ Icc 0 (R t), 0 ≤ c r t) ∧
      (∀ t > 0, IsRadialSteadySol (R t) c₀ (fun r ↦ c r t)) ∧
      (∀ t > 0, deriv R t = derivWithin (fun r ↦ c r t) (Icc 0 (R t)) (R t)) ∧
      R 0 = R₀ := by rfl

/-- Solution predicate for the pressure-coupled dimensionless radial free-boundary problem with
`R'(t) = -∂_r p(R(t), t)` for `t > 0` and `R(0) = R₀`. -/
def IsRadialPressureMovingSol (c₀ R₀ : ℝ) (c p : ℝ → ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 R (Ici 0) ∧ (∀ t ≥ 0, 0 < R t) ∧
    (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ c r t) (Icc 0 (R t))) ∧
    (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ p r t) (Icc 0 (R t))) ∧
    (∀ t ≥ 0, ∀ r ∈ Icc 0 (R t), 0 ≤ c r t) ∧
    (∀ t > 0, IsRadialPressureCoupledSol (R t) c₀ (fun r ↦ c r t) (fun r ↦ p r t)) ∧
    (∀ t > 0, deriv R t = -derivWithin (fun r ↦ p r t) (Icc 0 (R t)) (R t)) ∧
    R 0 = R₀

/-- Unfolds `IsRadialPressureMovingSol`. -/
theorem isRadialPressureMovingSol_def (c₀ R₀ : ℝ) (c p : ℝ → ℝ → ℝ) (R : ℝ → ℝ) :
    IsRadialPressureMovingSol c₀ R₀ c p R = (ContDiffOn ℝ 2 R (Ici 0) ∧ (∀ t ≥ 0, 0 < R t) ∧
      (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ c r t) (Icc 0 (R t))) ∧
      (∀ t ≥ 0, ContDiffOn ℝ 2 (fun r ↦ p r t) (Icc 0 (R t))) ∧
      (∀ t ≥ 0, ∀ r ∈ Icc 0 (R t), 0 ≤ c r t) ∧
      (∀ t > 0, IsRadialPressureCoupledSol (R t) c₀ (fun r ↦ c r t) (fun r ↦ p r t)) ∧
      (∀ t > 0, deriv R t = -derivWithin (fun r ↦ p r t) (Icc 0 (R t)) (R t)) ∧
      R 0 = R₀) := by rfl

/-- Exact bridge between the pressure-coupled radial free-boundary problem and the compact
pressure-eliminated free-boundary problem via `p(r, t) = c₀ - c(r, t)`. -/
theorem isRadialPressureMovingSol_iff {c₀ R₀ : ℝ} {c p : ℝ → ℝ → ℝ} {R : ℝ → ℝ} :
    IsRadialPressureMovingSol c₀ R₀ c p R ↔
      IsRadialMovingSol c₀ R₀ c R ∧ ContDiffOn ℝ 2 (fun r ↦ p r 0) (Icc 0 (R 0)) ∧
        ∀ t > 0, ∀ r ∈ Icc 0 (R t), p r t = c₀ - c r t := by
  constructor
  · rintro ⟨hR₂, hR_pos, hc₂, hp₂, hc_nn, hcoup, hvel, hR0⟩
    refine ⟨⟨hR₂, hR_pos, hc₂, hc_nn, fun t ht ↦ ((isRadialPressureCoupledSol_iff
      (hR_pos t ht.le)).mp (hcoup t ht)).1, fun t ht ↦ ?_, hR0⟩, hp₂ 0 le_rfl,
      fun t ht ↦ ((isRadialPressureCoupledSol_iff (hR_pos t ht.le)).mp (hcoup t ht)).2⟩
    rw [hvel t ht, neg_derivWithin_pressure_eq_of_coupled (hR_pos t ht.le) (hcoup t ht)]
  · rintro ⟨⟨hR₂, hR_pos, hc₂, hc_nn, hsteady, hvel, hR0⟩, hp₀, hp_eq⟩
    have hcoup : ∀ t > 0, IsRadialPressureCoupledSol (R t) c₀ (fun r ↦ c r t) (fun r ↦ p r t) :=
      fun t ht ↦ (isRadialPressureCoupledSol_iff (hR_pos t ht.le)).mpr ⟨hsteady t ht, hp_eq t ht⟩
    refine ⟨hR₂, hR_pos, hc₂, fun t ht ↦ ?_, hc_nn, hcoup, fun t ht ↦ ?_, hR0⟩
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact hp₀
      · exact (contDiffOn_const.sub (hc₂ t ht)).congr (hp_eq t ht_pos)
    · rw [hvel t ht, ← neg_derivWithin_pressure_eq_of_coupled (hR_pos t ht.le) (hcoup t ht)]

/-- For `0 < c₀` and `0 < R₀`, `(radialMovingConc c₀ R₀, radialMovingRadius c₀ R₀)` solves
`IsRadialMovingSol c₀ R₀`, and `c(·, t)` solves `IsRadialSteadySol (R t) c₀` for all `t ≥ 0`
including `t = 0`. -/
theorem isRadialMovingSol_radialMoving {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    IsRadialMovingSol c₀ R₀ (radialMovingConc c₀ R₀) (radialMovingRadius c₀ R₀) ∧
      (∀ t ≥ 0, IsRadialSteadySol (radialMovingRadius c₀ R₀ t) c₀
        (fun r ↦ radialMovingConc c₀ R₀ r t)) ∧
      derivWithin (radialMovingRadius c₀ R₀) (Ici 0) 0 =
        derivWithin (fun r ↦ radialMovingConc c₀ R₀ r 0) (Icc 0 R₀) R₀ := by
  have hpos : ∀ t ≥ 0, 0 < radialMovingRadius c₀ R₀ t :=
    fun _ ht ↦ radialMovingRadius_pos hc₀ hR₀ ht
  refine ⟨⟨contDiffOn_two_radialMovingRadius hc₀ hR₀, hpos,
    fun t ht ↦ contDiffOn_radialSteadySol_Icc (hpos t ht) hc₀,
    fun t ht _ _ ↦ radialSteadySol_nonneg (hpos t ht) hc₀,
    fun t ht ↦ isRadialSteadySol_radialSteadySol (hpos t ht.le) hc₀,
    fun t ht ↦ ?_, radialMovingRadius_zero c₀ R₀⟩,
    fun t ht ↦ isRadialSteadySol_radialSteadySol (hpos t ht) hc₀, ?_⟩
  · rw [(hasDerivAt_radialMovingRadius hc₀ R₀ t).deriv, radialSpeed_of_pos (hpos t ht.le)]
    rfl
  · rw [(hasDerivAt_radialMovingRadius hc₀ R₀ 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl), radialMovingRadius_zero, radialSpeed_of_pos hR₀]
    simp [radialMovingConc]

/-- For `0 < c₀` and `0 < R₀`, the canonical triple
`(radialMovingConc c₀ R₀, radialMovingPressure c₀ R₀, radialMovingRadius c₀ R₀)` solves the
pressure-coupled radial free-boundary problem `IsRadialPressureMovingSol c₀ R₀`. -/
theorem isRadialPressureMovingSol_radialMoving {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    IsRadialPressureMovingSol c₀ R₀ (radialMovingConc c₀ R₀) (radialMovingPressure c₀ R₀)
      (radialMovingRadius c₀ R₀) := by
  rw [isRadialPressureMovingSol_iff]
  refine ⟨(isRadialMovingSol_radialMoving hc₀ hR₀).1, ?_, fun _ _ _ _ ↦ rfl⟩
  rw [radialMovingRadius_zero]
  exact ((contDiffOn_const (c := c₀)).sub (contDiffOn_radialSteadySol_Icc hR₀ hc₀)).congr
    fun r _ ↦ by simp [radialMovingPressure, radialMovingConc]

/-- Every solution `(c, R)` of `IsRadialMovingSol c₀ R₀` satisfies
`c(r, t) = radialSteadySol (R t) c₀ r` on `[0, R(t)]` and `R'(t) = radialSpeed c₀ (R t)` for all
`t > 0`. -/
theorem conc_and_deriv_of_isRadialMovingSol {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    (∀ t > 0, ∀ r ∈ Icc 0 (R t), c r t = radialSteadySol (R t) c₀ r) ∧
      ∀ t > 0, deriv R t = radialSpeed c₀ (R t) := by
  have hc_eq : ∀ t > 0, ∀ r ∈ Icc 0 (R t), c r t = radialSteadySol (R t) c₀ r := fun t ht r hr ↦
    eq_radialSteadySol_of_isRadialSteadySol (hsol.2.1 t ht.le) hc₀ (hsol.2.2.2.2.1 t ht)
      (hsol.2.2.2.1 t ht.le) hr
  refine ⟨hc_eq, fun t ht ↦ ?_⟩
  have hRt : 0 < R t := hsol.2.1 t ht.le
  rw [hsol.2.2.2.2.2.1 t ht, radialSpeed_of_pos hRt]
  exact derivWithin_congr (hc_eq t ht) (hc_eq t ht (R t) ⟨hRt.le, le_rfl⟩)

/-- Global uniqueness of solutions to `IsRadialMovingSol c₀ R₀`: any solution coincides with
`(radialMovingConc c₀ R₀, radialMovingRadius c₀ R₀)` for `R` on `[0, ∞)` and `c` on
`{(r, t) | t > 0, r ∈ [0, R(t)]}`. -/
theorem eq_radialMoving_of_isRadialMovingSol {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    (∀ t ≥ 0, R t = radialMovingRadius c₀ R₀ t) ∧
      ∀ t > 0, ∀ r ∈ Icc 0 (R t), c r t = radialMovingConc c₀ R₀ r t := by
  obtain ⟨hc_eq, hd_eq⟩ := conc_and_deriv_of_isRadialMovingSol hc₀ hsol
  have hR_eq : ∀ t ≥ 0, R t = radialMovingRadius c₀ R₀ t := fun T hT ↦ by
    have hR_cont : ContinuousOn R (Ici 0) := hsol.1.continuousOn
    have hR_diff : ∀ s > 0, HasDerivAt R (radialSpeed c₀ (R s)) s := fun s hs ↦ by
      have hd : DifferentiableAt ℝ R s :=
        ((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hs)
      exact (hd_eq s hs) ▸ hd.hasDerivAt
    have hR_int : ∀ t ∈ Icc 0 T, R t = R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (R s) :=
      fun t ht ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hR_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hR_diff s hs.1)
          (((continuous_radialSpeed hc₀).comp_continuousOn
            (hR_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) ht.1)
        linarith [hsol.2.2.2.2.2.2]
    have hcan_int : ∀ t ∈ Icc 0 T, radialMovingRadius c₀ R₀ t =
        R₀ + ∫ s in (0 : ℝ)..t, radialSpeed c₀ (radialMovingRadius c₀ R₀ s) := fun t ht ↦ by
      let N : ℕ := Nat.floor T
      have hTN : T ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one T).le
      have ht_box : t ∈ odeBox N :=
        ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) N], ht.2.trans hTN⟩
      rw [radialMovingRadius_eq_odeLocalSol hc₀ N ht_box, (odeLocalSol_props hc₀ R₀ N).2.1 t ht_box]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [radialMovingRadius_eq_odeLocalSol hc₀ N
          (uIcc_subset_Icc (zero_mem_odeBox N) ht_box hs)]
    exact eqOn_Icc_nonneg_of_integral_radialSpeed hc₀ hT (hR_cont.mono Icc_subset_Ici_self)
      (contDiff_one_radialMovingRadius hc₀ R₀).continuous.continuousOn hR_int hcan_int
      ⟨hT, le_rfl⟩
  exact ⟨hR_eq, fun t ht r hr ↦ by
    rw [hc_eq t ht r hr, radialMovingConc_def, hR_eq t ht.le]⟩

/-- Any two solutions of `IsRadialMovingSol c₀ R₀` have identical radii on `[0, ∞)` and identical
nutrient concentrations for all `t > 0` and `r ∈ [0, R(t)]`. -/
theorem isRadialMovingSol_unique {c₀ R₀ : ℝ} {c₁ c₂ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ → ℝ}
    (hc₀ : 0 < c₀) (h₁ : IsRadialMovingSol c₀ R₀ c₁ R₁) (h₂ : IsRadialMovingSol c₀ R₀ c₂ R₂) :
    (∀ t ≥ 0, R₁ t = R₂ t) ∧ ∀ t > 0, ∀ r ∈ Icc 0 (R₁ t), c₁ r t = c₂ r t := by
  obtain ⟨hR₁, hc₁⟩ := eq_radialMoving_of_isRadialMovingSol hc₀ h₁
  obtain ⟨hR₂, hc₂⟩ := eq_radialMoving_of_isRadialMovingSol hc₀ h₂
  refine ⟨fun t ht ↦ (hR₁ t ht).trans (hR₂ t ht).symm, fun t ht r hr ↦ ?_⟩
  have hR_eq : R₁ t = R₂ t := (hR₁ t ht.le).trans (hR₂ t ht.le).symm
  exact (hc₁ t ht r hr).trans (hc₂ t ht r (hR_eq ▸ hr)).symm

/-- If two solutions of `IsRadialMovingSol c₀ R₀` also satisfy the radial steady-state BVP at
`t = 0`, then their nutrient concentrations agree for all `t ≥ 0` and `r ∈ [0, R(t)]`. -/
theorem isRadialMovingSol_unique_Ici {c₀ R₀ : ℝ} {c₁ c₂ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ → ℝ}
    (hc₀ : 0 < c₀) (h₁ : IsRadialMovingSol c₀ R₀ c₁ R₁) (h₂ : IsRadialMovingSol c₀ R₀ c₂ R₂)
    (h₁0 : IsRadialSteadySol (R₁ 0) c₀ (fun r ↦ c₁ r 0))
    (h₂0 : IsRadialSteadySol (R₂ 0) c₀ (fun r ↦ c₂ r 0)) :
    (∀ t ≥ 0, R₁ t = R₂ t) ∧ ∀ t ≥ 0, ∀ r ∈ Icc 0 (R₁ t), c₁ r t = c₂ r t := by
  obtain ⟨hR_eq, hc_pos⟩ := isRadialMovingSol_unique hc₀ h₁ h₂
  refine ⟨hR_eq, fun t ht r hr ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hR0_eq : R₁ 0 = R₂ 0 := hR_eq 0 le_rfl
    have hc1 := eq_radialSteadySol_of_isRadialSteadySol (h₁.2.1 0 le_rfl) hc₀ h₁0
      (h₁.2.2.2.1 0 le_rfl) hr
    have hc2 := eq_radialSteadySol_of_isRadialSteadySol (h₂.2.1 0 le_rfl) hc₀ h₂0
      (h₂.2.2.2.1 0 le_rfl) (hR0_eq ▸ hr)
    rw [hc1, hc2, hR0_eq]
  · exact hc_pos t ht_pos r hr

/-- Global existence, `C²` regularity, and uniqueness of the solution `(c, R)` to the compact
radial free-boundary problem for `0 < c₀` and `0 < R₀`. -/
theorem existsUnique_isRadialMovingSol {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    (∃ c : ℝ → ℝ → ℝ, ∃ R : ℝ → ℝ, IsRadialMovingSol c₀ R₀ c R ∧
      ∀ t ≥ 0, IsRadialSteadySol (R t) c₀ (fun r ↦ c r t)) ∧
    ∀ c₁ c₂ : ℝ → ℝ → ℝ, ∀ R₁ R₂ : ℝ → ℝ,
      IsRadialMovingSol c₀ R₀ c₁ R₁ → IsRadialMovingSol c₀ R₀ c₂ R₂ →
      (∀ t ≥ 0, R₁ t = R₂ t) ∧ ∀ t > 0, ∀ r ∈ Icc 0 (R₁ t), c₁ r t = c₂ r t :=
  ⟨⟨radialMovingConc c₀ R₀, radialMovingRadius c₀ R₀,
      (isRadialMovingSol_radialMoving hc₀ hR₀).1, (isRadialMovingSol_radialMoving hc₀ hR₀).2.1⟩,
    fun _ _ _ _ h₁ h₂ ↦ isRadialMovingSol_unique hc₀ h₁ h₂⟩

/-! ### Expansion speed bounds, `O(t)` radius growth, and quadratic area dynamics -/

/-- Strict monotonicity of `R` on `[0, ∞)` for any solution `(c, R)` of
`IsRadialMovingSol c₀ R₀`. -/
theorem strictMonoOn_of_isRadialMovingSol {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    StrictMonoOn R (Ici 0) := by
  have hR₀ : 0 < R₀ := hsol.2.2.2.2.2.2 ▸ hsol.2.1 0 le_rfl
  exact (strictMonoOn_radialMovingRadius hc₀ hR₀).congr
    fun t ht ↦ (eq_radialMoving_of_isRadialMovingSol hc₀ hsol).1 t ht |>.symm

/-- Uniform positive speed bounds `radialFluxLower c₀ ≤ R'(t) ≤ radialFluxUpper c₀` for all `t > 0`
when `0 < c₀` and `1 < R₀`. -/
theorem deriv_radialMoving_bounds {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hR₀ : 1 < R₀) (hsol : IsRadialMovingSol c₀ R₀ c R) {t : ℝ} (ht : 0 < t) :
    radialFluxLower c₀ ≤ deriv R t ∧ deriv R t ≤ radialFluxUpper c₀ := by
  have hRt_gt : 1 < R t := hR₀.trans (hsol.2.2.2.2.2.2 ▸
    strictMonoOn_of_isRadialMovingSol hc₀ hsol le_rfl ht.le ht)
  rw [(conc_and_deriv_of_isRadialMovingSol hc₀ hsol).2 t ht,
    radialSpeed_of_pos (zero_lt_one.trans hRt_gt)]
  exact derivWithin_radialSteadySol_at_radius_bounds hc₀ hRt_gt

/-- Two-sided affine radius bounds `R₀ + C₁ t ≤ R(t) ≤ R₀ + C₂ t` for all `t ≥ 0` when `0 < c₀` and
`1 < R₀`. -/
theorem radialMoving_affine_bounds {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hR₀ : 1 < R₀) (hsol : IsRadialMovingSol c₀ R₀ c R) {t : ℝ} (ht : 0 ≤ t) :
    R₀ + radialFluxLower c₀ * t ≤ R t ∧ R t ≤ R₀ + radialFluxUpper c₀ * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hsol.2.2.2.2.2.2]
  · obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope R (deriv R) ht_pos
      (hsol.1.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦
        (((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
          (Ici_mem_nhds hs.1)).hasDerivAt
    obtain ⟨hlo, hhi⟩ := deriv_radialMoving_bounds hc₀ hR₀ hsol hs.1
    rw [hslope, sub_zero, hsol.2.2.2.2.2.2] at hlo hhi
    rw [le_div_iff₀ ht_pos] at hlo; rw [div_le_iff₀ ht_pos] at hhi
    exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_sq_comp {R : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt R d t) :
    HasDerivAt (fun s ↦ (R s) ^ 2) (2 * R t * d) t :=
  ((h.mul h).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (R s))).congr_deriv (by ring)

/-- Formula `deriv (fun s ↦ (R s) ^ 2) t = 2 * radialTotalFlux c₀ (R t)` for all `t > 0`. -/
theorem deriv_sq_of_isRadialMovingSol {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ (R s) ^ 2) t = 2 * radialTotalFlux c₀ (R t) := by
  have hd : DifferentiableAt ℝ R t :=
    ((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht)
  have hRt : 0 < R t := hsol.2.1 t ht.le
  rw [(hasDerivAt_sq_comp hd.hasDerivAt).deriv,
    (conc_and_deriv_of_isRadialMovingSol hc₀ hsol).2 t ht, radialSpeed_of_pos hRt,
    radialTotalFlux_of_pos hRt]; ring

/-- Strict monotonicity of `([R(t)]²)'` on `(0, ∞)` for any solution of
`IsRadialMovingSol c₀ R₀`. -/
theorem strictMonoOn_deriv_sq_radialMoving {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    StrictMonoOn (deriv (fun t ↦ (R t) ^ 2)) (Ioi 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  rw [deriv_sq_of_isRadialMovingSol hc₀ hsol ht₁, deriv_sq_of_isRadialMovingSol hc₀ hsol ht₂]
  have hRt_lt : R t₁ < R t₂ := strictMonoOn_of_isRadialMovingSol hc₀ hsol ht₁.le ht₂.le hlt
  linarith [strictMonoOn_radialTotalFlux hc₀ (hsol.2.1 t₁ ht₁.le) (hsol.2.1 t₂ ht₂.le) hRt_lt]

/-- Asymptotic linear growth `([R(t)]²)' = O(t)` as `t → ∞` when `0 < c₀` and `1 < R₀`. -/
theorem isBigO_deriv_sq_radialMoving {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hR₀ : 1 < R₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    Asymptotics.IsBigO atTop (deriv (fun t ↦ (R t) ^ 2)) id := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (R₀ + radialFluxUpper c₀) * radialFluxUpper c₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hd_R : DifferentiableAt ℝ R t :=
    ((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht_pos)
  obtain ⟨hC1, hC2⟩ := deriv_radialMoving_bounds hc₀ hR₀ hsol ht_pos
  have hR_hi := (radialMoving_affine_bounds hc₀ hR₀ hsol ht_pos.le).2
  have hRt_pos : 0 < R t := hsol.2.1 t ht_pos.le
  have hd_pos : 0 ≤ deriv R t := (radialFluxLower_pos hc₀).le.trans hC1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos ht_pos,
    (hasDerivAt_sq_comp hd_R.hasDerivAt).deriv, abs_of_nonneg (by positivity)]
  have hC2_pos := radialFluxUpper_pos hc₀
  have hR_le_lin : R t ≤ (R₀ + radialFluxUpper c₀) * t := by nlinarith
  calc 2 * R t * deriv R t
      ≤ 2 * ((R₀ + radialFluxUpper c₀) * t) * radialFluxUpper c₀ :=
        mul_le_mul (by linarith) hC2 hd_pos (by positivity)
    _ = 2 * (R₀ + radialFluxUpper c₀) * radialFluxUpper c₀ * t := by ring

/-- Complete long-time expansion dynamics for `0 < c₀` and `1 < R₀`: uniform speed bounds
`C₁ ≤ R'(t) ≤ C₂` for `t > 0`, `R(t) → ∞`, `R(t) = O(t)`, strict monotonicity of `([R(t)]²)'` on
`(0, ∞)`, and `([R(t)]²)' = O(t)` as `t → ∞`. -/
theorem radialMoving_dynamics {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hR₀ : 1 < R₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    (∀ t > 0, radialFluxLower c₀ ≤ deriv R t ∧ deriv R t ≤ radialFluxUpper c₀) ∧
      Tendsto R atTop atTop ∧ Asymptotics.IsBigO atTop R id ∧
      StrictMonoOn (deriv (fun t ↦ (R t) ^ 2)) (Ioi 0) ∧
      Asymptotics.IsBigO atTop (deriv (fun t ↦ (R t) ^ 2)) id := by
  refine ⟨fun _ ht ↦ deriv_radialMoving_bounds hc₀ hR₀ hsol ht, ?_, ?_,
    strictMonoOn_deriv_sq_radialMoving hc₀ hsol, isBigO_deriv_sq_radialMoving hc₀ hR₀ hsol⟩
  · refine tendsto_atTop.mpr fun B ↦ ?_
    have hC1 : 0 < radialFluxLower c₀ := radialFluxLower_pos hc₀
    filter_upwards [eventually_ge_atTop (max 0 ((B - R₀) / radialFluxLower c₀))] with t ht
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have hdiv : (B - R₀) / radialFluxLower c₀ ≤ t := le_trans (le_max_right _ _) ht
    have hB : B - R₀ ≤ radialFluxLower c₀ * t := by
      rwa [div_le_iff₀ hC1, mul_comm] at hdiv
    linarith [(radialMoving_affine_bounds hc₀ hR₀ hsol ht0).1]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨R₀ + radialFluxUpper c₀, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos (hsol.2.1 t ht0),
      abs_of_pos (zero_lt_one.trans_le ht)]
    nlinarith [(radialMoving_affine_bounds hc₀ hR₀ hsol ht0).2, radialFluxUpper_pos hc₀]

/-- Colony disk-area growth dynamics for `A(t) = π [R(t)]²`: `A(t) → ∞`, `A'(t)` is strictly
increasing on `(0, ∞)`, `A'(t) = O(t)`, and `A'(t)` satisfies explicit two-sided linear-in-time
bounds for all `t > 0`. -/
theorem radialMoving_diskArea_dynamics {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hR₀ : 1 < R₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    Tendsto (fun t ↦ Real.pi * (R t) ^ 2) atTop atTop ∧
      StrictMonoOn (deriv (fun t ↦ Real.pi * (R t) ^ 2)) (Ioi 0) ∧
      Asymptotics.IsBigO atTop (deriv (fun t ↦ Real.pi * (R t) ^ 2)) id ∧
      ∀ t > 0,
        2 * Real.pi * radialFluxLower c₀ * (R₀ + radialFluxLower c₀ * t) ≤
          deriv (fun s ↦ Real.pi * (R s) ^ 2) t ∧
        deriv (fun s ↦ Real.pi * (R s) ^ 2) t ≤
          2 * Real.pi * radialFluxUpper c₀ * (R₀ + radialFluxUpper c₀ * t) := by
  obtain ⟨hvel, hR_top, _, hsq_mono, hsq_bigO⟩ := radialMoving_dynamics hc₀ hR₀ hsol
  have hd_area : ∀ t > 0, deriv (fun s ↦ Real.pi * (R s) ^ 2) t =
      Real.pi * (2 * R t * deriv R t) := fun t ht ↦ by
    have hd_R : DifferentiableAt ℝ R t :=
      ((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht)
    exact ((hasDerivAt_sq_comp hd_R.hasDerivAt).const_mul Real.pi).deriv
  have hd_area_eq : ∀ t > 0, deriv (fun s ↦ Real.pi * (R s) ^ 2) t =
      Real.pi * deriv (fun s ↦ (R s) ^ 2) t := fun t ht ↦ by
    have hd_R : DifferentiableAt ℝ R t :=
      ((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht)
    rw [hd_area t ht, (hasDerivAt_sq_comp hd_R.hasDerivAt).deriv]
  refine ⟨((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hR_top).const_mul_atTop Real.pi_pos,
    fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hd_area_eq t₁ ht₁, hd_area_eq t₂ ht₂]
    exact mul_lt_mul_of_pos_left (hsq_mono ht₁ ht₂ hlt) Real.pi_pos
  · rw [Asymptotics.isBigO_iff] at hsq_bigO ⊢
    obtain ⟨C, hC⟩ := hsq_bigO
    refine ⟨Real.pi * |C|, ?_⟩
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with t htC ht_pos
    rw [hd_area_eq t ht_pos, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
    have h1 : |deriv (fun s ↦ (R s) ^ 2) t| ≤ |C| * ‖id t‖ :=
      (Real.norm_eq_abs _ ▸ htC).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  · obtain ⟨hC1, hC2⟩ := hvel t ht
    obtain ⟨hR_lo, hR_hi⟩ := radialMoving_affine_bounds hc₀ hR₀ hsol ht.le
    rw [hd_area t ht]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
    have hC1_pos := radialFluxLower_pos hc₀
    have hC2_pos := radialFluxUpper_pos hc₀
    have hRt_pos : 0 < R t := hsol.2.1 t ht.le
    constructor
    · calc 2 * Real.pi * radialFluxLower c₀ * (R₀ + radialFluxLower c₀ * t)
          = Real.pi * (2 * (R₀ + radialFluxLower c₀ * t) * radialFluxLower c₀) := by ring
        _ ≤ Real.pi * (2 * R t * deriv R t) := mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hC1 hC1_pos.le (by positivity)) hpi.le
    · calc Real.pi * (2 * R t * deriv R t)
          ≤ Real.pi * (2 * (R₀ + radialFluxUpper c₀ * t) * radialFluxUpper c₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) hC2 (hC1_pos.le.trans hC1) (by positivity)) hpi.le
        _ = 2 * Real.pi * radialFluxUpper c₀ * (R₀ + radialFluxUpper c₀ * t) := by ring

/-- Concrete intended-domain non-vacuity check at `c₀ = 2`, `R₀ = 2`: the canonical radial
moving-boundary triple solves the pressure-coupled and compact systems with uniform positive speed
bounds and strictly increasing disk-area expansion rate. -/
theorem radialMoving_benchmark_nonvacuous :
    ∃ c p : ℝ → ℝ → ℝ, ∃ R : ℝ → ℝ,
      IsRadialMovingSol 2 2 c R ∧ IsRadialPressureMovingSol 2 2 c p R ∧
        (∀ t > 0, 0 < radialFluxLower 2 ∧ radialFluxLower 2 ≤ deriv R t ∧
          deriv R t ≤ radialFluxUpper 2) ∧
        Tendsto R atTop atTop ∧
        StrictMonoOn (deriv (fun t ↦ Real.pi * (R t) ^ 2)) (Ioi 0) := by
  have hc₀ : (0 : ℝ) < 2 := by norm_num
  have hR₁ : (1 : ℝ) < 2 := by norm_num
  have hR₀ : (0 : ℝ) < 2 := by norm_num
  have hsol := (isRadialMovingSol_radialMoving hc₀ hR₀).1
  obtain ⟨hvel, htop, _, _, _⟩ := radialMoving_dynamics hc₀ hR₁ hsol
  obtain ⟨_, harea_mono, _, _⟩ := radialMoving_diskArea_dynamics hc₀ hR₁ hsol
  exact ⟨radialMovingConc 2 2, radialMovingPressure 2 2, radialMovingRadius 2 2, hsol,
    isRadialPressureMovingSol_radialMoving hc₀ hR₀,
    fun t ht ↦ ⟨radialFluxLower_pos hc₀, (hvel t ht).1, (hvel t ht).2⟩, htop, harea_mono⟩

/-! ### Exact large-time velocity convergence `\eqref{exact_asymptotics}` -/

/-- Strict upper bound `radialSpeed c₀ R < √(2 Λ(c₀))` for `0 < c₀` and any `R : ℝ`. -/
theorem radialSpeed_lt_sqrt {c₀ : ℝ} (hc₀ : 0 < c₀) (R : ℝ) :
    radialSpeed c₀ R < Real.sqrt (2 * monodPotential c₀) := by
  rcases lt_or_ge 0 R with hR | hR
  · rw [radialSpeed_of_pos hR]
    exact derivWithin_radialSteadySol_at_radius_lt_sqrt hR hc₀
  · rw [radialSpeed_of_nonpos hR]
    have hP_pos : 0 < monodPotential c₀ := (monodPotential_pos_iff (by linarith)).mpr hc₀.ne'
    exact Real.sqrt_pos.mpr (by linarith)

/-- Exact large-radius expansion-speed limit `lim_{R → ∞} H(R) = √(2 Λ(c₀))` for `0 < c₀`. -/
theorem tendsto_radialSpeed_atTop {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (radialSpeed c₀) atTop (𝓝 (Real.sqrt (2 * monodPotential c₀))) := by
  refine (tendsto_derivWithin_radialSteadySol_at_radius_atTop hc₀).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (radialSpeed_of_pos hR).symm

/-- Exact large-radius expansion-speed limit in terms of the boundary-layer slope:
`lim_{R → ∞} H(R) = -c̄'(0)` for `0 < c₀`. -/
theorem tendsto_radialSpeed_boundaryLayer {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (radialSpeed c₀) atTop (𝓝 (-derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0)) := by
  rw [neg_derivWithin_radialBoundaryLayerSol_zero hc₀]
  exact tendsto_radialSpeed_atTop hc₀

private lemma tendsto_of_isRadialMovingSol_atTop {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) : Tendsto R atTop atTop := by
  have hR₀ : 0 < R₀ := hsol.2.2.2.2.2.2 ▸ hsol.2.1 0 le_rfl
  have hmono := strictMonoOn_of_isRadialMovingSol hc₀ hsol
  refine tendsto_atTop.mpr fun M ↦ ?_
  set M' : ℝ := max M R₀
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨R₀, le_rfl, le_max_right M R₀⟩
    (continuous_radialSpeed hc₀).continuousOn
  set δ : ℝ := radialSpeed c₀ r₀
  have hδ : 0 < δ := radialSpeed_pos hc₀ (lt_of_lt_of_le hR₀ hr₀.1)
  set T : ℝ := (M' - R₀) / δ + 1
  have hT : 0 < T := by
    have := div_nonneg (sub_nonneg.mpr (le_max_right M R₀)) hδ.le; linarith
  have hRT : M' ≤ R T := by
    by_contra! hlt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope R (deriv R) hT
      (hsol.1.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦
        (((hsol.1.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
          (Ici_mem_nhds hs.1)).hasDerivAt
    have hRs_mem : R s ∈ Icc R₀ M' :=
      ⟨hsol.2.2.2.2.2.2 ▸ hmono.monotoneOn le_rfl hs.1.le hs.1.le,
        (hmono.monotoneOn hs.1.le hT.le hs.2.le).trans hlt.le⟩
    have hδ_le : δ ≤ deriv R s := by
      rw [(conc_and_deriv_of_isRadialMovingSol hc₀ hsol).2 s hs.1]
      exact isMinOn_iff.mp hmin (R s) hRs_mem
    rw [hslope, sub_zero, hsol.2.2.2.2.2.2, le_div_iff₀ hT] at hδ_le
    have hcalc : δ * T = M' - R₀ + δ := by dsimp [T]; field_simp [hδ.ne']
    linarith
  exact eventually_atTop.mpr ⟨T, fun t ht ↦
    (le_max_left M R₀).trans (hRT.trans (hmono.monotoneOn hT.le (hT.le.trans ht) ht))⟩

/-- Strict sub-asymptotic velocity bound `R'(t) < √(2 Λ(c₀))` for all `t > 0` and any solution
`(c, R)` of `IsRadialMovingSol c₀ R₀`. -/
theorem deriv_of_isRadialMovingSol_lt_sqrt {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) {t : ℝ} (ht : 0 < t) :
    deriv R t < Real.sqrt (2 * monodPotential c₀) := by
  rw [(conc_and_deriv_of_isRadialMovingSol hc₀ hsol).2 t ht]
  exact radialSpeed_lt_sqrt hc₀ (R t)

/-- Exact large-time moving-boundary velocity convergence `\eqref{exact_asymptotics}`:
`lim_{t → ∞} R'(t) = √(2 Λ(c₀))` for any `0 < c₀` and any solution `(c, R)` of
`IsRadialMovingSol c₀ R₀`. -/
theorem tendsto_deriv_of_isRadialMovingSol_atTop {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    Tendsto (deriv R) atTop (𝓝 (Real.sqrt (2 * monodPotential c₀))) := by
  refine ((tendsto_radialSpeed_atTop hc₀).comp
    (tendsto_of_isRadialMovingSol_atTop hc₀ hsol)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact ((conc_and_deriv_of_isRadialMovingSol hc₀ hsol).2 t ht).symm

/-- Exact large-time moving-boundary velocity convergence `\eqref{exact_asymptotics}` in terms of
the boundary-layer slope: `lim_{t → ∞} R'(t) = -c̄'(0)` for any `0 < c₀` and any solution
`(c, R)` of `IsRadialMovingSol c₀ R₀`. -/
theorem tendsto_deriv_of_isRadialMovingSol_boundaryLayer {c₀ R₀ : ℝ} {c : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hsol : IsRadialMovingSol c₀ R₀ c R) :
    Tendsto (deriv R) atTop (𝓝 (-derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0)) := by
  rw [neg_derivWithin_radialBoundaryLayerSol_zero hc₀]
  exact tendsto_deriv_of_isRadialMovingSol_atTop hc₀ hsol

/-- Exact large-time velocity convergence `lim_{t → ∞} R'(t) = √(2 Λ(c₀))` for the canonical
free-boundary radius `radialMovingRadius c₀ R₀` whenever `0 < c₀` and `0 < R₀`. -/
theorem tendsto_deriv_radialMovingRadius_atTop {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    Tendsto (deriv (radialMovingRadius c₀ R₀)) atTop (𝓝 (Real.sqrt (2 * monodPotential c₀))) :=
  tendsto_deriv_of_isRadialMovingSol_atTop hc₀ (isRadialMovingSol_radialMoving hc₀ hR₀).1

/-- Exact large-time velocity convergence `lim_{t → ∞} R'(t) = -c̄'(0)` for the canonical
free-boundary radius `radialMovingRadius c₀ R₀` whenever `0 < c₀` and `0 < R₀`. -/
theorem tendsto_deriv_radialMovingRadius_boundaryLayer {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    Tendsto (deriv (radialMovingRadius c₀ R₀)) atTop
      (𝓝 (-derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0)) :=
  tendsto_deriv_of_isRadialMovingSol_boundaryLayer hc₀ (isRadialMovingSol_radialMoving hc₀ hR₀).1

end Papers.arxiv_2608_22640

end
