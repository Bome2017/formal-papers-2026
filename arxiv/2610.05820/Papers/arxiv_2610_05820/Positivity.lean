module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2610_05820.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Density and Pressure Positivity Preservation

Fully discrete positivity preservation of density, conservative potential temperature, and
thermodynamic pressure under explicit forward-Euler and Strong Stability Preserving (SSP)
Runge–Kutta time integration for the compressible Euler equations in vector-invariant form from
`arXiv:2610.05820` (`2_vector_invariant_form.tex`, Section 4),
proved under standard Lean axioms.

## Main declarations

* **Admissible set convexity and pressure characterization**: `convex_admissibleSet1D`,
  `convex_admissibleSet2D`, `convex_admissibleAugSet2D`, `mem_admissibleSet1D_pressure_pos`,
  `mem_admissibleSet1D_iff_pressure_pos`.
* **Explicit Euler updates, three-term decomposition, and positivity**: `fvRhoThetaEulerUpdate`,
  `fvDensityEulerUpdate`, `fvDensityEulerUpdate_eq_fvRhoThetaEulerUpdate`,
  `fvRhoThetaEulerUpdate_decomp`, `fvRhoThetaEulerUpdate_pos`, `thm_positivity`, `cfl_div_iff`,
  `thm_positivity_div_cfl`, `esThetaFluxVal_mem_Icc`, `thm_positivity_esThetaFlux`,
  `positivity_esThetaFlux_distinct_states`, `fvDensityEulerUpdate_pos`,
  `cor_positivity_density`, `cor_positivity_density_div_cfl`.
* **Periodic finite-volume operator and multi-stage SSP Runge–Kutta positivity**:
  `periodicFV1DOp`, `forwardEulerStep_periodicFV1DOp_mem_admissibleSet1D`,
  `shuOsherStages_periodicFV1DOp_mem_admissibleSet1D`,
  `shuOsherRK3_periodicFV1DOp_mem_admissibleSet1D`.

## Source correspondence

* `2_vector_invariant_form.tex`, Section 4: admissible state set convexity, three-term upwind
  explicit Euler
  decomposition, Theorem 4.1, Corollary 4.2, and multi-stage Shu–Osher SSP Runge–Kutta positivity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05820

/-! ### 1. Convexity and Pressure Characterization of Admissible State Sets -/

private lemma convex_combo_pos {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

/-- The one-dimensional admissible state set `{ u = (ρ, v, ρθ) | 0 < ρ ∧ 0 < ρθ }` is convex. -/
theorem convex_admissibleSet1D : Convex ℝ admissibleSet1D := by
  intro u hu v hv a b ha hb hab
  rw [mem_admissibleSet1D_iff] at hu hv ⊢
  exact ⟨convex_combo_pos hu.1 hv.1 ha hb hab, convex_combo_pos hu.2 hv.2 ha hb hab⟩

/-- The two-dimensional prognostic admissible state set is convex. -/
theorem convex_admissibleSet2D : Convex ℝ admissibleSet2D := by
  intro u hu v hv a b ha hb hab
  rw [mem_admissibleSet2D_iff] at hu hv ⊢
  exact ⟨convex_combo_pos hu.1 hv.1 ha hb hab, convex_combo_pos hu.2 hv.2 ha hb hab⟩

/-- The two-dimensional geopotential-augmented admissible state set is convex. -/
theorem convex_admissibleAugSet2D : Convex ℝ admissibleAugSet2D := by
  intro u hu v hv a b ha hb hab
  rw [mem_admissibleAugSet2D_iff] at hu hv ⊢
  exact ⟨convex_combo_pos hu.1 hv.1 ha hb hab, convex_combo_pos hu.2 hv.2 ha hb hab⟩

/-- Every state in `admissibleSet1D` has strictly positive density and thermodynamic pressure. -/
theorem mem_admissibleSet1D_pressure_pos {cp cv p0 : ℝ} {u : Fin 3 → ℝ}
    (hcp : cv < cp) (hp0 : 0 < p0) (hu : u ∈ admissibleSet1D) :
    0 < u 0 ∧ 0 < pressure cp cv p0 (u 2) := by
  rw [mem_admissibleSet1D_iff] at hu
  exact ⟨hu.1, pressure_pos hcp hp0 hu.2⟩

/-- On states with `0 < ρ` and `0 ≤ ρθ`, membership in `admissibleSet1D` is equivalent to strict
positivity of the thermodynamic pressure when `0 < cv`, `cv < cp`, and `0 < p0`. -/
theorem mem_admissibleSet1D_iff_pressure_pos {cp cv p0 : ℝ} {u : Fin 3 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hu0 : 0 < u 0) (hu2 : 0 ≤ u 2) :
    u ∈ admissibleSet1D ↔ 0 < pressure cp cv p0 (u 2) := by
  rw [mem_admissibleSet1D_iff]
  refine ⟨fun h ↦ pressure_pos hcp hp0 h.2, fun hp ↦ ⟨hu0, ?_⟩⟩
  rcases hu2.eq_or_lt with h0 | hpos
  · exfalso
    rw [← h0, pressure_apply, zero_mul, zero_div,
      Real.zero_rpow (heatRatio_pos hcv hcp).ne', mul_zero] at hp
    exact lt_irrefl 0 hp
  · exact hpos

/-! ### 2. Explicit Euler Finite-Volume Updates and Positivity Preservation -/

/-- Explicit forward-Euler cell update for conservative potential temperature `ρθ` using the
upwind density flux and interface potential-temperature values `θNumL`, `θNumR`. -/
noncomputable def fvRhoThetaEulerUpdate (Δt Δx : ℝ) (uLm uC uRp : Fin 3 → ℝ)
    (vNumL vNumR θNumL θNumR : ℝ) : ℝ :=
  uC 2 - (Δt / Δx) *
    (upwindDensityFlux (uC 0) (uRp 0) vNumR * θNumR -
      upwindDensityFlux (uLm 0) (uC 0) vNumL * θNumL)

theorem fvRhoThetaEulerUpdate_def :
    fvRhoThetaEulerUpdate = fun Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR ↦
      uC 2 - (Δt / Δx) *
        (upwindDensityFlux (uC 0) (uRp 0) vNumR * θNumR -
          upwindDensityFlux (uLm 0) (uC 0) vNumL * θNumL) := by rfl

@[simp, grind =]
theorem fvRhoThetaEulerUpdate_apply (Δt Δx : ℝ) (uLm uC uRp : Fin 3 → ℝ)
    (vNumL vNumR θNumL θNumR : ℝ) :
    fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR =
      uC 2 - (Δt / Δx) *
        (upwindDensityFlux (uC 0) (uRp 0) vNumR * θNumR -
          upwindDensityFlux (uLm 0) (uC 0) vNumL * θNumL) := by rfl

/-- Explicit forward-Euler cell update for density `ρ` using the upwind density flux. -/
noncomputable def fvDensityEulerUpdate (Δt Δx : ℝ) (uLm uC uRp : Fin 3 → ℝ)
    (vNumL vNumR : ℝ) : ℝ :=
  uC 0 - (Δt / Δx) * (upwindDensityFlux (uC 0) (uRp 0) vNumR -
    upwindDensityFlux (uLm 0) (uC 0) vNumL)

theorem fvDensityEulerUpdate_def :
    fvDensityEulerUpdate = fun Δt Δx uLm uC uRp vNumL vNumR ↦
      uC 0 - (Δt / Δx) * (upwindDensityFlux (uC 0) (uRp 0) vNumR -
        upwindDensityFlux (uLm 0) (uC 0) vNumL) := by rfl

@[simp, grind =]
theorem fvDensityEulerUpdate_apply (Δt Δx : ℝ) (uLm uC uRp : Fin 3 → ℝ) (vNumL vNumR : ℝ) :
    fvDensityEulerUpdate Δt Δx uLm uC uRp vNumL vNumR =
      uC 0 - (Δt / Δx) * (upwindDensityFlux (uC 0) (uRp 0) vNumR -
        upwindDensityFlux (uLm 0) (uC 0) vNumL) := by rfl

/-- The upwind density explicit Euler update coincides with `fvRhoThetaEulerUpdate` evaluated on
unit-potential-temperature states `![u 0, u 1, u 0]` with `θNumL = 1` and `θNumR = 1`. -/
theorem fvDensityEulerUpdate_eq_fvRhoThetaEulerUpdate (Δt Δx : ℝ) (uLm uC uRp : Fin 3 → ℝ)
    (vNumL vNumR : ℝ) :
    fvDensityEulerUpdate Δt Δx uLm uC uRp vNumL vNumR =
      fvRhoThetaEulerUpdate Δt Δx ![uLm 0, uLm 1, uLm 0] ![uC 0, uC 1, uC 0]
        ![uRp 0, uRp 1, uRp 0] vNumL vNumR 1 1 := by
  simp [fvDensityEulerUpdate_apply, fvRhoThetaEulerUpdate_apply]

private lemma abs_min_zero (v : ℝ) : |min v 0| = -min v 0 :=
  abs_of_nonpos (min_le_right v 0)

/-- Three-term positive decomposition of the upwind explicit Euler update for `ρθ` into the
central cell retention term and the two inflow contributions from neighboring cells. -/
theorem fvRhoThetaEulerUpdate_decomp {Δt Δx : ℝ} {uLm uC uRp : Fin 3 → ℝ}
    (vNumL vNumR θNumL θNumR : ℝ) (hρC : uC 0 ≠ 0) (hmθC : uC 2 ≠ 0) :
    fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR =
      uC 2 * (1 - (Δt / Δx) *
          (max vNumR 0 * (θNumR / potentialTemp (uC 0) (uC 2)) +
            |min vNumL 0| * (θNumL / potentialTemp (uC 0) (uC 2)))) +
        (Δt / Δx) * |min vNumR 0| * uRp 0 * θNumR +
        (Δt / Δx) * max vNumL 0 * uLm 0 * θNumL := by
  rw [fvRhoThetaEulerUpdate_apply, upwindDensityFlux_eq_max_min, upwindDensityFlux_eq_max_min,
    abs_min_zero vNumL, abs_min_zero vNumR, potentialTemp_apply]
  have h1 : uC 2 * (θNumR / (uC 2 / uC 0)) = uC 0 * θNumR := by field_simp
  have h2 : uC 2 * (θNumL / (uC 2 / uC 0)) = uC 0 * θNumL := by field_simp
  linear_combination
    (Δt / Δx) * max vNumR 0 * h1 + (Δt / Δx) * (-min vNumL 0) * h2

/-- Strict positivity of the explicit Euler `ρθ` update under interface `[θ_min, θ_max]` bounds
and the CFL condition `2 * lam * Δt < Δx`. -/
theorem fvRhoThetaEulerUpdate_pos {Δt Δx lam vNumL vNumR θNumL θNumR : ℝ}
    {uLm uC uRp : Fin 3 → ℝ}
    (huLm : uLm ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huRp : uRp ∈ admissibleSet1D)
    (hθL : θNumL ∈ Set.Icc
      (min (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)))
      (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2))))
    (hθR : θNumR ∈ Set.Icc
      (min (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)))
      (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2))))
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hlam : max
      (max vNumR 0 *
        (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) /
          potentialTemp (uC 0) (uC 2)))
      (|min vNumL 0| *
        (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) /
          potentialTemp (uC 0) (uC 2))) ≤ lam)
    (hcfl : 2 * lam * Δt < Δx) :
    0 < fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR := by
  rw [mem_admissibleSet1D_iff] at huLm huC huRp
  have hθLm_pos : 0 < potentialTemp (uLm 0) (uLm 2) := potentialTemp_pos huLm.1 huLm.2
  have hθC_pos : 0 < potentialTemp (uC 0) (uC 2) := potentialTemp_pos huC.1 huC.2
  have hθRp_pos : 0 < potentialTemp (uRp 0) (uRp 2) := potentialTemp_pos huRp.1 huRp.2
  have hθL_nonneg : 0 ≤ θNumL := (lt_min hθLm_pos hθC_pos).le.trans hθL.1
  have hθR_nonneg : 0 ≤ θNumR := (lt_min hθC_pos hθRp_pos).le.trans hθR.1
  have hratio : 0 ≤ Δt / Δx := div_nonneg hΔt hΔx.le
  rw [fvRhoThetaEulerUpdate_decomp vNumL vNumR θNumL θNumR huC.1.ne' huC.2.ne']
  have hR_le : max vNumR 0 * (θNumR / potentialTemp (uC 0) (uC 2)) ≤ lam := by
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hθR.2 hθC_pos.le) (le_max_right vNumR 0)).trans ?_
    exact (le_max_left _ _).trans hlam
  have hL_le : |min vNumL 0| * (θNumL / potentialTemp (uC 0) (uC 2)) ≤ lam := by
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hθL.2 hθC_pos.le) (abs_nonneg _)).trans ?_
    exact (le_max_right _ _).trans hlam
  have hcfl_div : (Δt / Δx) *
      (max vNumR 0 * (θNumR / potentialTemp (uC 0) (uC 2)) +
        |min vNumL 0| * (θNumL / potentialTemp (uC 0) (uC 2))) < 1 := by
    calc
      (Δt / Δx) * (max vNumR 0 * (θNumR / potentialTemp (uC 0) (uC 2)) +
          |min vNumL 0| * (θNumL / potentialTemp (uC 0) (uC 2)))
          ≤ (Δt / Δx) * (2 * lam) :=
        mul_le_mul_of_nonneg_left (by linarith) hratio
      _ = 2 * lam * Δt / Δx := by ring
      _ < 1 := (div_lt_one hΔx).mpr hcfl
  have hterm1 : 0 < uC 2 * (1 - (Δt / Δx) *
      (max vNumR 0 * (θNumR / potentialTemp (uC 0) (uC 2)) +
        |min vNumL 0| * (θNumL / potentialTemp (uC 0) (uC 2)))) :=
    mul_pos huC.2 (sub_pos.mpr hcfl_div)
  have hterm2 : 0 ≤ (Δt / Δx) * |min vNumR 0| * uRp 0 * θNumR :=
    mul_nonneg (mul_nonneg (mul_nonneg hratio (abs_nonneg _)) huRp.1.le) hθR_nonneg
  have hterm3 : 0 ≤ (Δt / Δx) * max vNumL 0 * uLm 0 * θNumL :=
    mul_nonneg (mul_nonneg (mul_nonneg hratio (le_max_right vNumL 0)) huLm.1.le) hθL_nonneg
  linarith

/-- Positivity of conservative potential temperature `ρθ` and thermodynamic pressure `p` after one
explicit Euler step under `[θ_min, θ_max]` interface bounds and `2 * lam * Δt < Δx`. -/
theorem thm_positivity {cp cv p0 Δt Δx lam vNumL vNumR θNumL θNumR : ℝ}
    {uLm uC uRp : Fin 3 → ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (huLm : uLm ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huRp : uRp ∈ admissibleSet1D)
    (hθL : θNumL ∈ Set.Icc
      (min (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)))
      (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2))))
    (hθR : θNumR ∈ Set.Icc
      (min (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)))
      (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2))))
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hlam : max
      (max vNumR 0 *
        (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) /
          potentialTemp (uC 0) (uC 2)))
      (|min vNumL 0| *
        (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) /
          potentialTemp (uC 0) (uC 2))) ≤ lam)
    (hcfl : 2 * lam * Δt < Δx) :
    0 < fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR ∧
      0 < pressure cp cv p0
        (fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR) := by
  have hmθ := fvRhoThetaEulerUpdate_pos huLm huC huRp hθL hθR hΔt hΔx hlam hcfl
  exact ⟨hmθ, pressure_pos hcp hp0 hmθ⟩

/-- Equivalence between the quotient CFL condition `Δt < Δx / (2 * lam)` and `2 * lam * Δt < Δx`
for positive wave-speed bound `0 < lam`. -/
theorem cfl_div_iff {Δt Δx lam : ℝ} (hlam : 0 < lam) :
    Δt < Δx / (2 * lam) ↔ 2 * lam * Δt < Δx := by
  rw [lt_div_iff₀ (mul_pos two_pos hlam), mul_comm Δt (2 * lam)]

/-- Quotient-form CFL positivity of `ρθ` and thermodynamic pressure under `0 < lam` and
`Δt < Δx / (2 * lam)`. -/
theorem thm_positivity_div_cfl {cp cv p0 Δt Δx lam vNumL vNumR θNumL θNumR : ℝ}
    {uLm uC uRp : Fin 3 → ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (huLm : uLm ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huRp : uRp ∈ admissibleSet1D)
    (hθL : θNumL ∈ Set.Icc
      (min (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)))
      (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2))))
    (hθR : θNumR ∈ Set.Icc
      (min (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)))
      (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2))))
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hlam_pos : 0 < lam)
    (hlam : max
      (max vNumR 0 *
        (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) /
          potentialTemp (uC 0) (uC 2)))
      (|min vNumL 0| *
        (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) /
          potentialTemp (uC 0) (uC 2))) ≤ lam)
    (hcfl : Δt < Δx / (2 * lam)) :
    0 < fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR ∧
      0 < pressure cp cv p0
        (fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR) :=
  thm_positivity hcp hp0 huLm huC huRp hθL hθR hΔt hΔx hlam ((cfl_div_iff hlam_pos).mp hcfl)

private lemma sign_mem_Icc (x : ℝ) : Real.sign x ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos hpos]; norm_num

/-- For positive left and right potential temperatures `θL`, `θR` and any mass flux `fRho`, the
entropy-stable potential-temperature flux `esThetaFluxVal θL θR fRho` lies in
`[min θL θR, max θL θR]`. -/
theorem esThetaFluxVal_mem_Icc {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR) (fRho : ℝ) :
    esThetaFluxVal θL θR fRho ∈ Set.Icc (min θL θR) (max θL θR) := by
  have hmem := Real.inv_logMean_inv_mem_Icc_of_upwind hL hR (sign_mem_Icc fRho)
  have h2mean : 2 * twoPointMean θL θR = θL + θR := by rw [twoPointMean_apply]; ring
  rwa [esThetaFluxVal_apply, invLogThetaMean_apply, h2mean, twoPointJump_apply]

/-- Direct positivity of `ρθ` and thermodynamic pressure for the entropy-stable potential
temperature interface flux `esThetaFluxVal` without external `[θ_min, θ_max]` hypotheses. -/
theorem thm_positivity_esThetaFlux {cp cv p0 Δt Δx lam vNumL vNumR fRhoL fRhoR : ℝ}
    {uLm uC uRp : Fin 3 → ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (huLm : uLm ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huRp : uRp ∈ admissibleSet1D)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hlam : max
      (max vNumR 0 *
        (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) /
          potentialTemp (uC 0) (uC 2)))
      (|min vNumL 0| *
        (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) /
          potentialTemp (uC 0) (uC 2))) ≤ lam)
    (hcfl : 2 * lam * Δt < Δx) :
    let θNumL := esThetaFluxVal (potentialTemp (uLm 0) (uLm 2))
      (potentialTemp (uC 0) (uC 2)) fRhoL
    let θNumR := esThetaFluxVal (potentialTemp (uC 0) (uC 2))
      (potentialTemp (uRp 0) (uRp 2)) fRhoR
    0 < fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR ∧
      0 < pressure cp cv p0
        (fvRhoThetaEulerUpdate Δt Δx uLm uC uRp vNumL vNumR θNumL θNumR) := by
  have hLm := (mem_admissibleSet1D_iff.mp huLm)
  have hC := (mem_admissibleSet1D_iff.mp huC)
  have hRp := (mem_admissibleSet1D_iff.mp huRp)
  exact thm_positivity hcp hp0 huLm huC huRp
    (esThetaFluxVal_mem_Icc (potentialTemp_pos hLm.1 hLm.2) (potentialTemp_pos hC.1 hC.2) fRhoL)
    (esThetaFluxVal_mem_Icc (potentialTemp_pos hC.1 hC.2) (potentialTemp_pos hRp.1 hRp.2) fRhoR)
    hΔt hΔx hlam hcfl

/-- Concrete non-vacuity instantiation of `thm_positivity_esThetaFlux` on three pairwise distinct
admissible states with distinct densities `(2, 1, 3)`, distinct potential temperatures `(1, 2, 3)`,
and strictly positive timestep `Δt = 1 / 10`. -/
theorem positivity_esThetaFlux_distinct_states :
    let uLm : Fin 3 → ℝ := ![2, -1, 2]
    let uC : Fin 3 → ℝ := ![1, 0, 2]
    let uRp : Fin 3 → ℝ := ![3, 1, 9]
    let θNumL := esThetaFluxVal (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) (-1)
    let θNumR := esThetaFluxVal (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) 1
    uLm ∈ admissibleSet1D ∧ uC ∈ admissibleSet1D ∧ uRp ∈ admissibleSet1D ∧
      uLm ≠ uC ∧ uC ≠ uRp ∧ uLm ≠ uRp ∧
      0 < fvRhoThetaEulerUpdate (1 / 10) 1 uLm uC uRp (-1) 1 θNumL θNumR ∧
      0 < pressure (7 / 2) (5 / 2) 1
        (fvRhoThetaEulerUpdate (1 / 10) 1 uLm uC uRp (-1) 1 θNumL θNumR) := by
  intro uLm uC uRp θNumL θNumR
  have huLm : uLm ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [uLm]
  have huC : uC ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [uC]
  have huRp : uRp ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [uRp]
  have hne1 : uLm ≠ uC := fun h ↦ by have := congrFun h 0; norm_num [uLm, uC] at this
  have hne2 : uC ≠ uRp := fun h ↦ by have := congrFun h 0; norm_num [uC, uRp] at this
  have hne3 : uLm ≠ uRp := fun h ↦ by have := congrFun h 0; norm_num [uLm, uRp] at this
  have hpos := thm_positivity_esThetaFlux (cp := 7 / 2) (cv := 5 / 2) (p0 := 1)
    (Δt := 1 / 10) (Δx := 1) (lam := 3) (vNumL := -1) (vNumR := 1) (fRhoL := -1) (fRhoR := 1)
    (by norm_num) (by norm_num) huLm huC huRp (by norm_num) (by norm_num)
    (by simp only [uLm, uC, uRp, Matrix.cons_val_zero, Matrix.cons_val, potentialTemp_apply]
        norm_num)
    (by norm_num)
  exact ⟨huLm, huC, huRp, hne1, hne2, hne3, hpos.1, hpos.2⟩

/-- Positivity of the explicit Euler density update `fvDensityEulerUpdate` on positive-density
states, proved by specializing `fvRhoThetaEulerUpdate_pos` to `![u 0, u 1, u 0]` with `θ = 1`. -/
theorem fvDensityEulerUpdate_pos {Δt Δx lam vNumL vNumR : ℝ} {uLm uC uRp : Fin 3 → ℝ}
    (hρLm : 0 < uLm 0) (hρC : 0 < uC 0) (hρRp : 0 < uRp 0)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hlam : max (max vNumR 0) |min vNumL 0| ≤ lam) (hcfl : 2 * lam * Δt < Δx) :
    0 < fvDensityEulerUpdate Δt Δx uLm uC uRp vNumL vNumR := by
  rw [fvDensityEulerUpdate_eq_fvRhoThetaEulerUpdate]
  let wLm : Fin 3 → ℝ := ![uLm 0, uLm 1, uLm 0]
  let wC : Fin 3 → ℝ := ![uC 0, uC 1, uC 0]
  let wRp : Fin 3 → ℝ := ![uRp 0, uRp 1, uRp 0]
  have hwLm : wLm ∈ admissibleSet1D := mem_admissibleSet1D_iff.mpr ⟨hρLm, hρLm⟩
  have hwC : wC ∈ admissibleSet1D := mem_admissibleSet1D_iff.mpr ⟨hρC, hρC⟩
  have hwRp : wRp ∈ admissibleSet1D := mem_admissibleSet1D_iff.mpr ⟨hρRp, hρRp⟩
  have hθLm : potentialTemp (wLm 0) (wLm 2) = 1 := by simp [wLm, hρLm.ne']
  have hθC : potentialTemp (wC 0) (wC 2) = 1 := by simp [wC, hρC.ne']
  have hθRp : potentialTemp (wRp 0) (wRp 2) = 1 := by simp [wRp, hρRp.ne']
  refine fvRhoThetaEulerUpdate_pos hwLm hwC hwRp ?_ ?_ hΔt hΔx ?_ hcfl
  · rw [hθLm, hθC]; simp
  · rw [hθC, hθRp]; simp
  · rwa [hθLm, hθC, hθRp, max_self, div_one, mul_one, mul_one]

/-- Explicit Euler density positivity on `admissibleSet1D` under the upwind velocity CFL condition
`2 * max (max vNumR 0) |min vNumL 0| * Δt < Δx`. -/
theorem cor_positivity_density {Δt Δx vNumL vNumR : ℝ} {uLm uC uRp : Fin 3 → ℝ}
    (huLm : uLm ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huRp : uRp ∈ admissibleSet1D)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hcfl : 2 * max (max vNumR 0) |min vNumL 0| * Δt < Δx) :
    0 < fvDensityEulerUpdate Δt Δx uLm uC uRp vNumL vNumR :=
  fvDensityEulerUpdate_pos (mem_admissibleSet1D_iff.mp huLm).1 (mem_admissibleSet1D_iff.mp huC).1
    (mem_admissibleSet1D_iff.mp huRp).1 hΔt hΔx le_rfl hcfl

/-- Quotient-form CFL density positivity under `0 < lam`, `max (max vNumR 0) |min vNumL 0| ≤ lam`,
and `Δt < Δx / (2 * lam)`. -/
theorem cor_positivity_density_div_cfl {Δt Δx lam vNumL vNumR : ℝ} {uLm uC uRp : Fin 3 → ℝ}
    (huLm : uLm ∈ admissibleSet1D) (huC : uC ∈ admissibleSet1D) (huRp : uRp ∈ admissibleSet1D)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hlam_pos : 0 < lam)
    (hlam : max (max vNumR 0) |min vNumL 0| ≤ lam) (hcfl : Δt < Δx / (2 * lam)) :
    0 < fvDensityEulerUpdate Δt Δx uLm uC uRp vNumL vNumR :=
  fvDensityEulerUpdate_pos (mem_admissibleSet1D_iff.mp huLm).1 (mem_admissibleSet1D_iff.mp huC).1
    (mem_admissibleSet1D_iff.mp huRp).1 hΔt hΔx hlam ((cfl_div_iff hlam_pos).mp hcfl)

/-! ### 3. Periodic Finite-Volume Operator and Multi-Stage SSP Runge–Kutta Positivity -/

/-- One-dimensional periodic `M`-cell finite-volume spatial semi-discretization operator with
upwind density and `ρθ` fluxes and an arbitrary momentum semi-discretization `momRHS` in slot `1`.
-/
noncomputable def periodicFV1DOp {M : ℕ} [NeZero M] (Δx : ℝ)
    (vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ)
    (U : Fin M → Fin 3 → ℝ) (i : Fin M) : Fin 3 → ℝ :=
  let uLm := U (i - 1)
  let uC := U i
  let uRp := U (i + 1)
  let fRhoR := upwindDensityFlux (uC 0) (uRp 0) (vNum uC uRp)
  let fRhoL := upwindDensityFlux (uLm 0) (uC 0) (vNum uLm uC)
  ![-(1 / Δx) * (fRhoR - fRhoL),
    momRHS U i,
    -(1 / Δx) * (fRhoR * θNum uC uRp - fRhoL * θNum uLm uC)]

theorem periodicFV1DOp_def {M : ℕ} [NeZero M] (Δx : ℝ)
    (vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ) (U : Fin M → Fin 3 → ℝ) (i : Fin M) :
    periodicFV1DOp Δx vNum θNum momRHS U i =
      let uLm := U (i - 1)
      let uC := U i
      let uRp := U (i + 1)
      let fRhoR := upwindDensityFlux (uC 0) (uRp 0) (vNum uC uRp)
      let fRhoL := upwindDensityFlux (uLm 0) (uC 0) (vNum uLm uC)
      ![-(1 / Δx) * (fRhoR - fRhoL),
        momRHS U i,
        -(1 / Δx) * (fRhoR * θNum uC uRp - fRhoL * θNum uLm uC)] := by rfl

@[simp, grind =]
theorem periodicFV1DOp_zero {M : ℕ} [NeZero M] (Δx : ℝ)
    (vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ) (U : Fin M → Fin 3 → ℝ) (i : Fin M) :
    periodicFV1DOp Δx vNum θNum momRHS U i 0 =
      -(1 / Δx) * (upwindDensityFlux (U i 0) (U (i + 1) 0) (vNum (U i) (U (i + 1))) -
        upwindDensityFlux (U (i - 1) 0) (U i 0) (vNum (U (i - 1)) (U i))) := by rfl

@[simp, grind =]
theorem periodicFV1DOp_one {M : ℕ} [NeZero M] (Δx : ℝ)
    (vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ) (U : Fin M → Fin 3 → ℝ) (i : Fin M) :
    periodicFV1DOp Δx vNum θNum momRHS U i 1 = momRHS U i := by rfl

@[simp, grind =]
theorem periodicFV1DOp_two {M : ℕ} [NeZero M] (Δx : ℝ)
    (vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ) (U : Fin M → Fin 3 → ℝ) (i : Fin M) :
    periodicFV1DOp Δx vNum θNum momRHS U i 2 =
      -(1 / Δx) *
        (upwindDensityFlux (U i 0) (U (i + 1) 0) (vNum (U i) (U (i + 1))) *
            θNum (U i) (U (i + 1)) -
          upwindDensityFlux (U (i - 1) 0) (U i 0) (vNum (U (i - 1)) (U i)) *
            θNum (U (i - 1)) (U i)) := by rfl

private lemma density_speed_le_rhoTheta_speed {uLm uC uRp : Fin 3 → ℝ} (huC : uC ∈ admissibleSet1D)
    (vNumL vNumR : ℝ) :
    max (max vNumR 0) |min vNumL 0| ≤
      max
        (max vNumR 0 *
          (max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) /
            potentialTemp (uC 0) (uC 2)))
        (|min vNumL 0| *
          (max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) /
            potentialTemp (uC 0) (uC 2))) := by
  obtain ⟨hρC, hmθC⟩ := mem_admissibleSet1D_iff.mp huC
  have hθC : 0 < potentialTemp (uC 0) (uC 2) := potentialTemp_pos hρC hmθC
  have h1R : 1 ≤ max (potentialTemp (uC 0) (uC 2)) (potentialTemp (uRp 0) (uRp 2)) /
      potentialTemp (uC 0) (uC 2) :=
    (one_le_div hθC).mpr (le_max_left _ _)
  have h1L : 1 ≤ max (potentialTemp (uLm 0) (uLm 2)) (potentialTemp (uC 0) (uC 2)) /
      potentialTemp (uC 0) (uC 2) :=
    (one_le_div hθC).mpr (le_max_right _ _)
  refine max_le ?_ ?_
  · exact (le_mul_of_one_le_right (le_max_right vNumR 0) h1R).trans (le_max_left _ _)
  · exact (le_mul_of_one_le_right (abs_nonneg _) h1L).trans (le_max_right _ _)

/-- One explicit forward-Euler step of `periodicFV1DOp` maps `admissibleSet1D^M` into
`admissibleSet1D^M` whenever `θNum` satisfies the two-point `[θ_min, θ_max]` bound on
`admissibleSet1D` and `τ` satisfies the cellwise `ρθ` CFL condition `2 * lam i * τ < Δx`. -/
theorem forwardEulerStep_periodicFV1DOp_mem_admissibleSet1D {M : ℕ} [NeZero M]
    {Δx τ : ℝ} {vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    {momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ} {U : Fin M → Fin 3 → ℝ} {lam : Fin M → ℝ}
    (hU : ∀ i : Fin M, U i ∈ admissibleSet1D)
    (hθ : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      θNum uL uR ∈ Set.Icc
        (min (potentialTemp (uL 0) (uL 2)) (potentialTemp (uR 0) (uR 2)))
        (max (potentialTemp (uL 0) (uL 2)) (potentialTemp (uR 0) (uR 2))))
    (hτ : 0 ≤ τ) (hΔx : 0 < Δx)
    (hlam : ∀ i : Fin M,
      max
        (max (vNum (U i) (U (i + 1))) 0 *
          (max (potentialTemp (U i 0) (U i 2)) (potentialTemp (U (i + 1) 0) (U (i + 1) 2)) /
            potentialTemp (U i 0) (U i 2)))
        (|min (vNum (U (i - 1)) (U i)) 0| *
          (max (potentialTemp (U (i - 1) 0) (U (i - 1) 2)) (potentialTemp (U i 0) (U i 2)) /
            potentialTemp (U i 0) (U i 2))) ≤ lam i)
    (hcfl : ∀ i : Fin M, 2 * lam i * τ < Δx) :
    ∀ i : Fin M,
      forwardEulerStep (periodicFV1DOp Δx vNum θNum momRHS) τ U i ∈ admissibleSet1D := by
  intro i
  rw [mem_admissibleSet1D_iff]
  have heq0 : forwardEulerStep (periodicFV1DOp Δx vNum θNum momRHS) τ U i 0 =
      fvDensityEulerUpdate τ Δx (U (i - 1)) (U i) (U (i + 1))
        (vNum (U (i - 1)) (U i)) (vNum (U i) (U (i + 1))) := by
    simp only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      periodicFV1DOp_zero, fvDensityEulerUpdate_apply]
    ring
  have heq2 : forwardEulerStep (periodicFV1DOp Δx vNum θNum momRHS) τ U i 2 =
      fvRhoThetaEulerUpdate τ Δx (U (i - 1)) (U i) (U (i + 1))
        (vNum (U (i - 1)) (U i)) (vNum (U i) (U (i + 1)))
        (θNum (U (i - 1)) (U i)) (θNum (U i) (U (i + 1))) := by
    simp only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      periodicFV1DOp_two, fvRhoThetaEulerUpdate_apply]
    ring
  rw [heq0, heq2]
  exact ⟨fvDensityEulerUpdate_pos (mem_admissibleSet1D_iff.mp (hU (i - 1))).1
      (mem_admissibleSet1D_iff.mp (hU i)).1 (mem_admissibleSet1D_iff.mp (hU (i + 1))).1 hτ hΔx
      ((density_speed_le_rhoTheta_speed (hU i) _ _).trans (hlam i)) (hcfl i),
    fvRhoThetaEulerUpdate_pos (hU (i - 1)) (hU i) (hU (i + 1))
      (hθ _ (hU (i - 1)) _ (hU i)) (hθ _ (hU i) _ (hU (i + 1))) hτ hΔx (hlam i) (hcfl i)⟩

/-- Multi-stage Strong Stability Preserving (SSP) Shu–Osher Runge–Kutta positivity preservation on
periodic 1D finite-volume grids: if every active Euler substep `Δt * β r k / α r k` satisfies the
stage-`k` CFL bound, then every stage `r ≤ s` remains in `admissibleSet1D` with strictly positive
pressure across all cells `i : Fin M`. -/
theorem shuOsherStages_periodicFV1DOp_mem_admissibleSet1D {M s : ℕ} [NeZero M]
    {cp cv p0 Δx Δt : ℝ} {α β : ℕ → ℕ → ℝ}
    {vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    {momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ}
    {U₀ : Fin M → Fin 3 → ℝ} {lam : ℕ → Fin M → ℝ}
    (hcp : cv < cp) (hp0 : 0 < p0)
    (hU₀ : ∀ i : Fin M, U₀ i ∈ admissibleSet1D)
    (hθ : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      θNum uL uR ∈ Set.Icc
        (min (potentialTemp (uL 0) (uL 2)) (potentialTemp (uR 0) (uR 2)))
        (max (potentialTemp (uL 0) (uL 2)) (potentialTemp (uR 0) (uR 2))))
    (hα_nonneg : ∀ r, 1 ≤ r → r ≤ s → ∀ k : Fin r, 0 ≤ α r k)
    (hα_sum : ∀ r, 1 ≤ r → r ≤ s → (∑ k : Fin r, α r k) = 1)
    (hβ_nonneg : ∀ r, 1 ≤ r → r ≤ s → ∀ k : Fin r, 0 ≤ β r k)
    (hα_zero : ∀ r, 1 ≤ r → r ≤ s → ∀ k : Fin r, α r k = 0 → β r k = 0)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hlam : ∀ k < s,
      let Uk := shuOsherStages α β (periodicFV1DOp Δx vNum θNum momRHS) Δt U₀ k
      (∀ i : Fin M, Uk i ∈ admissibleSet1D) →
      ∀ i : Fin M,
        max
          (max (vNum (Uk i) (Uk (i + 1))) 0 *
            (max (potentialTemp (Uk i 0) (Uk i 2)) (potentialTemp (Uk (i + 1) 0) (Uk (i + 1) 2)) /
              potentialTemp (Uk i 0) (Uk i 2)))
          (|min (vNum (Uk (i - 1)) (Uk i)) 0| *
            (max (potentialTemp (Uk (i - 1) 0) (Uk (i - 1) 2))
                (potentialTemp (Uk i 0) (Uk i 2)) /
              potentialTemp (Uk i 0) (Uk i 2))) ≤ lam k i)
    (hcfl : ∀ r, 1 ≤ r → r ≤ s → ∀ k : Fin r, 0 < α r k →
      ∀ i : Fin M, 2 * lam k i * (Δt * β r k / α r k) < Δx) :
    ∀ r ≤ s, ∀ i : Fin M,
      shuOsherStages α β (periodicFV1DOp Δx vNum θNum momRHS) Δt U₀ r i ∈ admissibleSet1D ∧
        0 < pressure cp cv p0
          (shuOsherStages α β (periodicFV1DOp Δx vNum θNum momRHS) Δt U₀ r i 2) := by
  let L := periodicFV1DOp Δx vNum θNum momRHS
  have hmem : ∀ r ≤ s, ∀ i : Fin M, shuOsherStages α β L Δt U₀ r i ∈ admissibleSet1D := by
    intro r hr
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      cases r with
      | zero => simpa using hU₀
      | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        let τ : Fin (m + 1) → ℝ := fun k ↦
          if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k
        have hterm : ∀ k : Fin (m + 1),
            α (m + 1) k • shuOsherStages α β L Δt U₀ k +
                (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt U₀ k) =
              α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt U₀ k) := fun k ↦ by
          by_cases hα0 : α (m + 1) k = 0
          · simp [τ, hα0, hα_zero (m + 1) hm1 hr k hα0]
          · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
            rw [mul_div_cancel₀ _ hα0]
        intro i
        have hstage_i : shuOsherStages α β L Δt U₀ (m + 1) i =
            ∑ k : Fin (m + 1),
              α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt U₀ k) i := by
          rw [shuOsherStages_succ, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_apply]
          rfl
        rw [hstage_i]
        refine convex_admissibleSet1D.sum_mem (fun k _ ↦ hα_nonneg (m + 1) hm1 hr k)
          (hα_sum (m + 1) hm1 hr) fun k _ ↦ ?_
        have hk_le : (k : ℕ) ≤ s := (Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hr)
        have hk_lt : (k : ℕ) < s := lt_of_lt_of_le k.2 hr
        have hUk : ∀ j : Fin M, shuOsherStages α β L Δt U₀ k j ∈ admissibleSet1D :=
          ih k k.2 hk_le
        rcases (hα_nonneg (m + 1) hm1 hr k).eq_or_lt with hα0 | hα_pos
        · simp [τ, ← hα0, hUk i]
        · have hτ_nonneg : 0 ≤ τ k := by
            simp only [τ, hα_pos.ne', ↓reduceIte]
            exact div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hr k)) hα_pos.le
          have hτ_cfl : ∀ j : Fin M, 2 * lam k j * τ k < Δx := fun j ↦ by
            simpa [τ, hα_pos.ne'] using hcfl (m + 1) hm1 hr k hα_pos j
          exact forwardEulerStep_periodicFV1DOp_mem_admissibleSet1D hUk hθ hτ_nonneg hΔx
            (hlam k hk_lt hUk) hτ_cfl i
  intro r hr i
  exact ⟨hmem r hr i, (mem_admissibleSet1D_pressure_pos hcp hp0 (hmem r hr i)).2⟩

private lemma shuOsherRK3_props (r k : ℕ) :
    0 ≤ shuOsherRK3Alpha r k ∧ 0 ≤ shuOsherRK3Beta r k ∧
      shuOsherRK3Beta r k ≤ shuOsherRK3Alpha r k := by
  match r, k with
  | 1, 0 => change 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num
  | 2, 0 => change 0 ≤ (3 / 4 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 3 / 4; norm_num
  | 2, 1 => change 0 ≤ (1 / 4 : ℝ) ∧ 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 / 4; norm_num
  | 3, 0 => change 0 ≤ (1 / 3 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 / 3; norm_num
  | 3, 2 => change 0 ≤ (2 / 3 : ℝ) ∧ 0 ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) ≤ 2 / 3; norm_num
  | 0, _ | 1, _ + 1 | 2, _ + 2 | 3, 1 | 3, _ + 3 | _ + 4, _ =>
    change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0; norm_num

private lemma shuOsherRK3_sum {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    (∑ k : Fin r, shuOsherRK3Alpha r k) = 1 := by
  interval_cases r
  · rw [Fin.sum_univ_one]; change (1 : ℝ) = 1; rfl
  · rw [Fin.sum_univ_two]; change (3 / 4 : ℝ) + 1 / 4 = 1; norm_num
  · rw [Fin.sum_univ_three]; change (1 / 3 : ℝ) + 0 + 2 / 3 = 1; norm_num

/-- Specialization to the optimal 3-stage, 3rd-order Gottlieb–Shu–Osher SSP Runge–Kutta scheme
(`shuOsherRK3Alpha`, `shuOsherRK3Beta`): under `2 * lam k i * Δt < Δx` (`0 ≤ lam k i`) at stages
`k < 3`, all stages `r ≤ 3` (including the 3rd-order output `r = 3`) preserve positive density,
`ρθ`, and thermodynamic pressure. -/
theorem shuOsherRK3_periodicFV1DOp_mem_admissibleSet1D {M : ℕ} [NeZero M]
    {cp cv p0 Δx Δt : ℝ} {vNum θNum : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    {momRHS : (Fin M → Fin 3 → ℝ) → Fin M → ℝ}
    {U₀ : Fin M → Fin 3 → ℝ} {lam : ℕ → Fin M → ℝ}
    (hcp : cv < cp) (hp0 : 0 < p0)
    (hU₀ : ∀ i : Fin M, U₀ i ∈ admissibleSet1D)
    (hθ : ∀ uL ∈ admissibleSet1D, ∀ uR ∈ admissibleSet1D,
      θNum uL uR ∈ Set.Icc
        (min (potentialTemp (uL 0) (uL 2)) (potentialTemp (uR 0) (uR 2)))
        (max (potentialTemp (uL 0) (uL 2)) (potentialTemp (uR 0) (uR 2))))
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx)
    (hlam : ∀ k < 3,
      let Uk := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (periodicFV1DOp Δx vNum θNum momRHS) Δt U₀ k
      (∀ i : Fin M, Uk i ∈ admissibleSet1D) →
      ∀ i : Fin M,
        max
          (max (vNum (Uk i) (Uk (i + 1))) 0 *
            (max (potentialTemp (Uk i 0) (Uk i 2)) (potentialTemp (Uk (i + 1) 0) (Uk (i + 1) 2)) /
              potentialTemp (Uk i 0) (Uk i 2)))
          (|min (vNum (Uk (i - 1)) (Uk i)) 0| *
            (max (potentialTemp (Uk (i - 1) 0) (Uk (i - 1) 2))
                (potentialTemp (Uk i 0) (Uk i 2)) /
              potentialTemp (Uk i 0) (Uk i 2))) ≤ lam k i)
    (hlam_nonneg : ∀ k < 3, ∀ i : Fin M, 0 ≤ lam k i)
    (hcfl : ∀ k < 3, ∀ i : Fin M, 2 * lam k i * Δt < Δx) :
    ∀ r ≤ 3, ∀ i : Fin M,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (periodicFV1DOp Δx vNum θNum momRHS) Δt U₀ r i ∈ admissibleSet1D ∧
        0 < pressure cp cv p0
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
            (periodicFV1DOp Δx vNum θNum momRHS) Δt U₀ r i 2) := by
  refine shuOsherStages_periodicFV1DOp_mem_admissibleSet1D hcp hp0 hU₀ hθ
    (fun r _ _ k ↦ (shuOsherRK3_props r k).1)
    (fun _ hr1 hr3 ↦ shuOsherRK3_sum hr1 hr3)
    (fun r _ _ k ↦ (shuOsherRK3_props r k).2.1)
    (fun r _ _ k hα0 ↦ le_antisymm ((shuOsherRK3_props r k).2.2.trans_eq hα0)
      (shuOsherRK3_props r k).2.1)
    hΔt hΔx hlam fun r _ hr3 k hα_pos i ↦ ?_
  have hk3 : (k : ℕ) < 3 := lt_of_lt_of_le k.2 hr3
  have hdiv_le : Δt * shuOsherRK3Beta r k / shuOsherRK3Alpha r k ≤ Δt := by
    rw [div_le_iff₀ hα_pos]
    exact mul_le_mul_of_nonneg_left (shuOsherRK3_props r k).2.2 hΔt
  exact (mul_le_mul_of_nonneg_left hdiv_le
    (mul_nonneg zero_le_two (hlam_nonneg k hk3 i))).trans_lt (hcfl k hk3 i)

end Papers.arxiv_2610_05820
