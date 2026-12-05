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

public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Papers.arxiv_2610_05820.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Total-Energy-Conservative, Entropy-Conservative, and Entropy-Stable Fluxes

Total-energy-conservative (TEC), thermodynamic-entropy-conservative (EC), and thermodynamic
entropy-stable (ES) two-point fluctuation-form discretizations for the compressible Euler
equations in vector-invariant and conservative forms from `arXiv:2610.05820`
(`2_vector_invariant_form.tex`, Subsections 2.2–2.3 and
Section 3), proved under standard Lean axioms.

## Main declarations

* **Entropy potential identities**: `consThermoEntropyFlux2D`, `fluxPotential_totalEnergy2D`,
  `fluxPotential_thermoEntropy2D`, `fluxPotential_consThermoEntropy2D`.
* **Total energy conservation**: `nonconsTadmorLHS_totalEnergy_x1_eq`,
  `nonconsTadmorLHS_tecFlux_viNonconsMatFrom`, `tecFlux_tadmor_potential_eq`, `tecFlux_tadmor_eq`,
  `isConsistentFlux_tecFlux`, `isConsistentFlux_tecNonconsMat`, `isSymmetricFlux_tecFlux`,
  `isSymmetricFlux_tecNonconsMat`, `thm_tec`, `isNonconsEntropyConservative_tecFlux`,
  `isNonconsEntropyConservative_etecFlux_totalEnergy`, `remark_tec_decoupling`,
  `remark_tec_vorticity_skew`.
* **Thermodynamic entropy conservation**: `thermoEntropy_tadmor_reduction`,
  `thermoEntropy_tadmor_viNonconsMatFrom`, `thermoEntropy_tadmor_eq_zero_iff`, `thm_ec`,
  `isNonconsEntropyConservative_thermoEntropy`,
  `isNonconsEntropyConservative_etecFlux_thermoEntropy`, `remark_ec_conservative`,
  `isNonconsEntropyConservative_consThermoEntropy`.
* **Thermodynamic entropy stability and interface bounds**: `twoPointJump_inv_eq`,
  `esThetaFluxVal_entropy_dissipation`, `esThetaFluxVal_entropy_dissipation_nonpos`,
  `esThetaFluxVal_entropy_dissipation_neg_iff`, `harmonicMean_le_invLogThetaMean`,
  `invLogThetaMean_le_geomMean`, `geomMean_le_two_twoPointMean_sub_harmonicMean`,
  `esThetaFluxVal_bounds`, `fv_thermoEntropy_stable_of_esThetaFluxVal`, `thm_es`,
  `simpleEsThetaFluxVal_entropy_dissipation`, `remark_simple_es_theta_flux_stable`,
  `simpleEsThetaFluxVal_not_mem_Icc`, `fv_consThermoEntropy_stable_of_esThetaFluxVal`,
  `thm_es_conservative`, `tec_esThetaFluxVal_dryAir_witness`.

## Source correspondence

* `2_vector_invariant_form.tex`:
  - Subsection 2.2 (`\label{sec:tec}`, L205–253): `\eqref{eq:tec_entropy_variables}`
    (`fluxPotential_totalEnergy2D`), `\eqref{eq:tec_condition}`
    (`nonconsTadmorLHS_totalEnergy_x1_eq`), Theorem 2.2 `\label{th:tec}` (`thm_tec`,
    `tecFlux_tadmor_eq`, `isNonconsEntropyConservative_tecFlux`), Remark 2.3
    (`remark_tec_decoupling`), Remark 2.4 (`remark_tec_vorticity_skew`).
  - Subsection 2.3 (`\label{sec:ec}`, L255–288): `\eqref{eq:ec_entropy_variables}` and vanishing
    entropy potential (`fluxPotential_thermoEntropy2D`), `\eqref{eq:ec_condition}`
    (`thermoEntropy_tadmor_reduction`, `thermoEntropy_tadmor_eq_zero_iff`), Theorem 2.5
    `\label{th:ec}` (`thm_ec`, `isNonconsEntropyConservative_thermoEntropy`), Remark 2.6
    (`consThermoEntropyFlux2D`, `fluxPotential_consThermoEntropy2D`, `remark_ec_conservative`,
    `isNonconsEntropyConservative_consThermoEntropy`).
  - Section 3 (`\label{sec:entropy_stability}`, L289–375): Theorem 3.1 `\label{th:es}` (`thm_es`,
    `fv_thermoEntropy_stable_of_esThetaFluxVal`), dissipation algebra L308–321
    (`twoPointJump_inv_eq`, `esThetaFluxVal_entropy_dissipation`), Stolarsky/harmonic/geometric
    mean chain L324–361 (`harmonicMean_le_invLogThetaMean`, `invLogThetaMean_le_geomMean`,
    `geomMean_le_two_twoPointMean_sub_harmonicMean`, `esThetaFluxVal_bounds`), Remark 3.2
    (`simpleEsThetaFluxVal_entropy_dissipation`, `remark_simple_es_theta_flux_stable`,
    `simpleEsThetaFluxVal_not_mem_Icc`), Remark 3.3 (`thm_es_conservative`,
    `fv_consThermoEntropy_stable_of_esThetaFluxVal`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05820

open NumericalAnalysis.SummationByParts

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma fin_five_ext {x y : Fin 5 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) : x = y := by
  ext c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma dirVel2D_same (j : Fin 2) (v : ℝ) : dirVel2D j v v = v := by
  rcases fin_two_cases j with rfl | rfl <;> simp

/-! ### 1. Conservative Entropy Flux and Exact Entropy Potential Identities -/

/-- Directional thermodynamic entropy flux `U_{ρs} * (ρv_j / ρ)` on conservative augmented states
`q = (ρ, ρv₁, ρv₃, ρθ, φ)`. -/
noncomputable def consThermoEntropyFlux2D (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) : ℝ :=
  thermoEntropy2D cp cv p0 q * dirVel2D j (q 1 / q 0) (q 2 / q 0)

theorem consThermoEntropyFlux2D_def : consThermoEntropyFlux2D = fun cp cv p0 j q ↦
    thermoEntropy2D cp cv p0 q * dirVel2D j (q 1 / q 0) (q 2 / q 0) := by rfl

@[simp, grind =]
theorem consThermoEntropyFlux2D_apply (cp cv p0 : ℝ) (j : Fin 2) (q : Fin 5 → ℝ) :
    consThermoEntropyFlux2D cp cv p0 j q =
      thermoEntropy2D cp cv p0 q * dirVel2D j (q 1 / q 0) (q 2 / q 0) := by rfl

/-- Exact entropy potential of the total-energy pair for the 2D vector-invariant Euler system:
`ω_{ρE}(u) ⬝ᵥ f^j(u) - F^j_{ρE}(u) = ρ * K * v_j` on admissible states. -/
theorem fluxPotential_totalEnergy2D {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) {u : Fin 5 → ℝ} (hu : u ∈ admissibleAugSet2D) :
    fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
      (totalEnergyEntropyVars cp cv p0) u = totalEnergyPotential2D j u := by
  have hmθ : 0 < u 3 := (mem_admissibleAugSet2D_iff.mp hu).2
  have hγ1 : heatRatio cp cv - 1 ≠ 0 := (heatRatio_sub_one_pos hcv hcp).ne'
  have hcp_ex := cp_mul_mθ_mul_exnerPressure hcv hcp hp0 hmθ
  rw [fluxPotential_apply, totalEnergyFlux2D_apply, totalEnergy2D_apply,
    totalEnergyPotential2D_apply]
  rcases fin_two_cases j with rfl | rfl
  · simp only [dotProduct, Fin.sum_univ_five, totalEnergyEntropyVars_zero,
      totalEnergyEntropyVars_one, totalEnergyEntropyVars_two, totalEnergyEntropyVars_three,
      totalEnergyEntropyVars_four, viPhysFlux_zero, viPhysFlux_one, viPhysFlux_two,
      viPhysFlux_three, viPhysFlux_four, dirVel2D_zero, ↓reduceIte, mul_zero, add_zero]
    have h3 : cp * exnerPressure cp cv p0 (u 3) * (u 3 * u 1) =
        (cp * u 3 * exnerPressure cp cv p0 (u 3)) * u 1 := by ring
    rw [h3, hcp_ex]; field_simp [hγ1]; ring
  · simp only [dotProduct, Fin.sum_univ_five, totalEnergyEntropyVars_zero,
      totalEnergyEntropyVars_one, totalEnergyEntropyVars_two, totalEnergyEntropyVars_three,
      totalEnergyEntropyVars_four, viPhysFlux_zero, viPhysFlux_one, viPhysFlux_two,
      viPhysFlux_three, viPhysFlux_four, dirVel2D_one, one_ne_zero, ↓reduceIte, mul_zero,
      add_zero]
    have h3 : cp * exnerPressure cp cv p0 (u 3) * (u 3 * u 2) =
        (cp * u 3 * exnerPressure cp cv p0 (u 3)) * u 2 := by ring
    rw [h3, hcp_ex]; field_simp [hγ1]; ring

/-- The thermodynamic entropy potential vanishes identically on admissible states for the 2D
vector-invariant Euler system: `ω_{ρs}(u) ⬝ᵥ f^j(u) - F^j_{ρs}(u) = 0`. -/
theorem fluxPotential_thermoEntropy2D (cp cv p0 : ℝ) (j : Fin 2) {u : Fin 5 → ℝ}
    (hu : u ∈ admissibleAugSet2D) :
    fluxPotential (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
      (thermoEntropyVars cp cv p0) u = 0 := by
  have hmθ : u 3 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).2.ne'
  rw [fluxPotential_apply, thermoEntropyFlux2D_apply, thermoEntropy2D_apply]
  simp only [dotProduct, Fin.sum_univ_five, thermoEntropyVars_zero, thermoEntropyVars_one,
    thermoEntropyVars_two, thermoEntropyVars_three, thermoEntropyVars_four, viPhysFlux_zero,
    viPhysFlux_three, zero_mul, add_zero]
  have hcancel : (u 0 / u 3) * (u 3 * dirVel2D j (u 1) (u 2)) =
      u 0 * dirVel2D j (u 1) (u 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hmθ]
  linear_combination -(heatRatio cp cv / (heatRatio cp cv - 1)) * hcancel

/-- The thermodynamic entropy potential also vanishes identically on admissible states for the
conservative 2D Euler system: `ω_{ρs}(q) ⬝ᵥ f^j_{cons}(q) - F^j_{ρs,cons}(q) = 0`. -/
theorem fluxPotential_consThermoEntropy2D (cp cv p0 : ℝ) (j : Fin 2) {q : Fin 5 → ℝ}
    (hq : q ∈ admissibleAugSet2D) :
    fluxPotential (consPhysFlux cp cv p0 j) (consThermoEntropyFlux2D cp cv p0 j)
      (thermoEntropyVars cp cv p0) q = 0 := by
  have hρ : q 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hq).1.ne'
  have hmθ : q 3 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hq).2.ne'
  rw [fluxPotential_apply, consThermoEntropyFlux2D_apply, thermoEntropy2D_apply]
  simp only [dotProduct, Fin.sum_univ_five, thermoEntropyVars_zero, thermoEntropyVars_one,
    thermoEntropyVars_two, thermoEntropyVars_three, thermoEntropyVars_four, consPhysFlux_zero,
    consPhysFlux_three, zero_mul, add_zero]
  have hmass : (if j = 0 then q 1 else q 2) = q 0 * dirVel2D j (q 1 / q 0) (q 2 / q 0) := by
    rcases fin_two_cases j with rfl | rfl <;> simp [mul_div_cancel₀ _ hρ]
  have hcancel : (q 0 / q 3) * (q 3 * dirVel2D j (q 1 / q 0) (q 2 / q 0)) =
      q 0 * dirVel2D j (q 1 / q 0) (q 2 / q 0) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hmθ]
  rw [hmass]
  linear_combination -(heatRatio cp cv / (heatRatio cp cv - 1)) * hcancel

/-! ### 2. Total Energy Conservation -/

/-- Explicit jump-mean expansion of the generalized Tadmor left-hand side for total energy in the
`x₁`-direction (`j = 0`) when the transverse-velocity and geopotential conservative flux slots
vanish (`fNum uL uR 2 = 0` and `fNum uL uR 4 = 0`). -/
theorem nonconsTadmorLHS_totalEnergy_x1_eq (cp cv p0 : ℝ)
    (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (v1Num v3Num θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (uL uR : Fin 5 → ℝ)
    (hf2 : fNum uL uR 2 = 0) (hf4 : fNum uL uR 4 = 0) :
    nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 0) fNum
      (fun a b ↦ viNonconsMatFrom cp 0 (v1Num a b) (v3Num a b) (θNum a b)) uL uR =
      twoPointJump (kineticEnergy2D (uL 1) (uL 2)) (kineticEnergy2D (uR 1) (uR 2)) *
          fNum uL uR 0 +
        twoPointJump (uL 4) (uR 4) * fNum uL uR 0 +
        twoPointJump (uL 0 * uL 1) (uR 0 * uR 1) * fNum uL uR 1 +
        cp * twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) *
          fNum uL uR 3 +
        twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) * v3Num uL uR * twoPointJump (uL 2) (uR 2) -
        twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) * v1Num uL uR * twoPointJump (uL 2) (uR 2) -
        twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) *
          (cp * θNum uL uR *
            twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
            twoPointJump (uL 4) (uR 4)) := by
  rw [nonconsTadmorLHS_apply]
  simp only [dotProduct, Fin.sum_univ_five, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    totalEnergyEntropyVars_zero, totalEnergyEntropyVars_one, totalEnergyEntropyVars_two,
    totalEnergyEntropyVars_three, totalEnergyEntropyVars_four, viNonconsMatFrom_mulVec_zero,
    viNonconsMatFrom_mulVec_one, viNonconsMatFrom_mulVec_two, viNonconsMatFrom_mulVec_three,
    viNonconsMatFrom_mulVec_four, viPhysNonconsVec_zero, viPhysNonconsVec_one,
    viPhysNonconsVec_two, ↓reduceIte, hf2, hf4, twoPointJump_apply, twoPointMean_apply]
  ring

/-- General two-point total-energy Tadmor residual for `tecFlux θNum j` paired with arbitrary
interface velocities `(v1Num, v3Num)` in `viNonconsMatFrom`. -/
theorem nonconsTadmorLHS_tecFlux_viNonconsMatFrom (cp cv p0 : ℝ)
    (v1Num v3Num θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j)
      (tecFlux θNum j) (fun a b ↦ viNonconsMatFrom cp j (v1Num a b) (v3Num a b) (θNum a b))
      uL uR - (totalEnergyPotential2D j uR - totalEnergyPotential2D j uL) =
      (twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) * v3Num uL uR -
        twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) * v1Num uL uR) *
        if j = 0 then twoPointJump (uL 2) (uR 2) else -twoPointJump (uL 1) (uR 1) := by
  rw [nonconsTadmorLHS_apply, totalEnergyPotential2D_apply, totalEnergyPotential2D_apply]
  rcases fin_two_cases j with rfl | rfl
  · simp only [dotProduct, Fin.sum_univ_five, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, totalEnergyEntropyVars_zero, totalEnergyEntropyVars_one,
      totalEnergyEntropyVars_two, totalEnergyEntropyVars_three, totalEnergyEntropyVars_four,
      tecFlux_zero, tecFlux_one, tecFlux_two, tecFlux_three, tecFlux_four,
      viNonconsMatFrom_mulVec_zero, viNonconsMatFrom_mulVec_one, viNonconsMatFrom_mulVec_two,
      viNonconsMatFrom_mulVec_three, viNonconsMatFrom_mulVec_four, viPhysNonconsVec_zero,
      viPhysNonconsVec_one, viPhysNonconsVec_two, dirVel2D_zero, ↓reduceIte,
      twoPointMean_apply, twoPointJump_apply]
    ring
  · simp only [dotProduct, Fin.sum_univ_five, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, totalEnergyEntropyVars_zero, totalEnergyEntropyVars_one,
      totalEnergyEntropyVars_two, totalEnergyEntropyVars_three, totalEnergyEntropyVars_four,
      tecFlux_zero, tecFlux_one, tecFlux_two, tecFlux_three, tecFlux_four,
      viNonconsMatFrom_mulVec_zero, viNonconsMatFrom_mulVec_one, viNonconsMatFrom_mulVec_two,
      viNonconsMatFrom_mulVec_three, viNonconsMatFrom_mulVec_four, viPhysNonconsVec_zero,
      viPhysNonconsVec_one, viPhysNonconsVec_two, dirVel2D_one, one_ne_zero, ↓reduceIte,
      twoPointMean_apply, twoPointJump_apply]
    ring

/-- Exact polynomial total-energy Tadmor identity for `(tecFlux θNum j, tecNonconsMat cp θNum j)`
for any potential-temperature discretization `θNum` (no symmetry of `θNum` required). -/
theorem tecFlux_tadmor_potential_eq (cp cv p0 : ℝ) (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j)
      (tecFlux θNum j) (tecNonconsMat cp θNum j) uL uR =
      totalEnergyPotential2D j uR - totalEnergyPotential2D j uL := by
  have hres := nonconsTadmorLHS_tecFlux_viNonconsMatFrom cp cv p0 (densityWeightedVel 0)
    (densityWeightedVel 1) θNum j uL uR
  have hmat : (fun a b ↦ viNonconsMatFrom cp j (densityWeightedVel 0 a b)
      (densityWeightedVel 1 a b) (θNum a b)) = tecNonconsMat cp θNum j := by
    ext a b row col; rw [tecNonconsMat_apply]
  rw [hmat] at hres
  simp only [densityWeightedVel_apply, dirVel2D_zero, dirVel2D_one] at hres
  have hzero : twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) *
      (twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) / twoPointMean (uL 0) (uR 0)) -
      twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) *
        (twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) / twoPointMean (uL 0) (uR 0)) = 0 := by ring
  rw [hzero, zero_mul, sub_eq_zero] at hres
  exact hres

/-- Exact total-energy Tadmor identity in terms of `fluxPotential` on `admissibleAugSet2D` for
any interface potential-temperature function `θNum`. -/
theorem tecFlux_tadmor_eq {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (j : Fin 2) {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ admissibleAugSet2D) (huR : uR ∈ admissibleAugSet2D) :
    nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j)
      (tecFlux θNum j) (tecNonconsMat cp θNum j) uL uR =
      fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
        (totalEnergyEntropyVars cp cv p0) uR -
      fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
        (totalEnergyEntropyVars cp cv p0) uL := by
  rw [tecFlux_tadmor_potential_eq, fluxPotential_totalEnergy2D hcv hcp hp0 j huR,
    fluxPotential_totalEnergy2D hcv hcp hp0 j huL]

/-- Consistency of `tecFlux θNum j` with `viPhysFlux j` on `admissibleAugSet2D` whenever `θNum`
is consistent with `potentialTemp`. -/
theorem isConsistentFlux_tecFlux {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ} (j : Fin 2)
    (hθ : ∀ u ∈ admissibleAugSet2D, θNum u u = potentialTemp (u 0) (u 3)) :
    IsConsistentFlux admissibleAugSet2D (viPhysFlux j) (tecFlux θNum j) := by
  rw [isConsistentFlux_iff]
  intro u hu
  have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
  refine fin_five_ext ?_ ?_ ?_ ?_ ?_
  · rw [tecFlux_zero, viPhysFlux_zero, twoPointMean_self]
  · rw [tecFlux_one, viPhysFlux_one, twoPointMean_self]
  · rw [tecFlux_two, viPhysFlux_two, twoPointMean_self]
  · rw [tecFlux_three, viPhysFlux_three, twoPointMean_self, hθ u hu, potentialTemp_apply]
    field_simp [hρ]
  · rw [tecFlux_four, viPhysFlux_four]

/-- Consistency of `tecNonconsMat cp θNum j` with `viPhysNonconsMat cp j` on `admissibleAugSet2D`
whenever `θNum` is consistent with `potentialTemp`. -/
theorem isConsistentFlux_tecNonconsMat (cp : ℝ) {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ}
    (j : Fin 2) (hθ : ∀ u ∈ admissibleAugSet2D, θNum u u = potentialTemp (u 0) (u 3)) :
    IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j) (tecNonconsMat cp θNum j) := by
  rw [isConsistentFlux_iff]
  intro u hu
  have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
  rw [tecNonconsMat_apply, viPhysNonconsMat_apply, densityWeightedVel_self 0 hρ,
    densityWeightedVel_self 1 hρ, dirVel2D_zero, dirVel2D_one, hθ u hu]

/-- Symmetry of `tecFlux θNum j` on `admissibleAugSet2D` when `θNum` is symmetric. -/
theorem isSymmetricFlux_tecFlux {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ} (j : Fin 2)
    (hθ : IsSymmetricFlux admissibleAugSet2D θNum) :
    IsSymmetricFlux admissibleAugSet2D (tecFlux θNum j) := by
  rw [isSymmetricFlux_iff]
  intro uL huL uR huR
  refine fin_five_ext ?_ ?_ ?_ ?_ ?_
  · rw [tecFlux_zero, tecFlux_zero, twoPointMean_comm]
  · rw [tecFlux_one, tecFlux_one, twoPointMean_comm]
  · rw [tecFlux_two, tecFlux_two, twoPointMean_comm]
  · rw [tecFlux_three, tecFlux_three, twoPointMean_comm, hθ.apply huL huR]
  · rw [tecFlux_four, tecFlux_four]

/-- Symmetry of `tecNonconsMat cp θNum j` on `admissibleAugSet2D` when `θNum` is symmetric. -/
theorem isSymmetricFlux_tecNonconsMat (cp : ℝ) {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ} (j : Fin 2)
    (hθ : IsSymmetricFlux admissibleAugSet2D θNum) :
    IsSymmetricFlux admissibleAugSet2D (tecNonconsMat cp θNum j) := by
  rw [isSymmetricFlux_iff]
  intro uL huL uR huR
  rw [tecNonconsMat_apply, tecNonconsMat_apply, densityWeightedVel_comm 0 uL uR,
    densityWeightedVel_comm 1 uL uR, hθ.apply huL huR]

/-- Total-energy conservation for the vector-invariant Euler TEC family: for any consistent
potential-temperature discretization `θNum`, `(tecFlux θNum j, tecNonconsMat cp θNum j)` is
consistent, satisfies the exact generalized Tadmor equality for total energy, and admits a
consistent numerical total-energy flux conserving total energy cellwise in finite-volume
fluctuation form. -/
theorem thm_tec {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ} (j : Fin 2)
    (hθ : ∀ u ∈ admissibleAugSet2D, θNum u u = potentialTemp (u 0) (u 3)) :
    IsConsistentFlux admissibleAugSet2D (viPhysFlux j) (tecFlux θNum j) ∧
      IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j) (tecNonconsMat cp θNum j) ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j)
          (tecFlux θNum j) (tecNonconsMat cp θNum j) uL uR =
          fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
            (totalEnergyEntropyVars cp cv p0) uR -
          fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
            (totalEnergyEntropyVars cp cv p0) uL) ∧
      (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ,
        IsConsistentFlux admissibleAugSet2D (totalEnergyFlux2D cp cv p0 j) Fhat ∧
        ∀ uL ∈ admissibleAugSet2D, ∀ uC ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
          totalEnergyEntropyVars cp cv p0 uC ⬝ᵥ
            fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) (tecFlux θNum j)
              (tecNonconsMat cp θNum j) uL uC uR = Fhat uC uR - Fhat uL uC) := by
  have hcf := isConsistentFlux_tecFlux j hθ
  have hcH := isConsistentFlux_tecNonconsMat cp j hθ
  have htad : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j)
        (tecFlux θNum j) (tecNonconsMat cp θNum j) uL uR =
        fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
          (totalEnergyEntropyVars cp cv p0) uR -
        fluxPotential (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
          (totalEnergyEntropyVars cp cv p0) uL :=
    fun _ huL _ huR ↦ tecFlux_tadmor_eq hcv hcp hp0 θNum j huL huR
  exact ⟨hcf, hcH, htad, (exists_consistent_entropyFlux_eq_iff_tadmor hcf).mpr htad⟩

/-- When `θNum` is both consistent and symmetric on `admissibleAugSet2D`, the pair
`(tecFlux θNum j, tecNonconsMat cp θNum j)` satisfies `IsNonconsEntropyConservative` for total
energy. -/
theorem isNonconsEntropyConservative_tecFlux {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ} (j : Fin 2)
    (hθ_cons : ∀ u ∈ admissibleAugSet2D, θNum u u = potentialTemp (u 0) (u 3))
    (hθ_sym : IsSymmetricFlux admissibleAugSet2D θNum) :
    IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
      (totalEnergyEntropyVars cp cv p0) (viPhysNonconsMat cp j) (viPhysNonconsVec cp cv p0 j)
      (tecFlux θNum j) (tecNonconsMat cp θNum j) := by
  rw [isNonconsEntropyConservative_iff]
  exact ⟨isConsistentFlux_tecFlux j hθ_cons, isSymmetricFlux_tecFlux j hθ_sym,
    isConsistentFlux_tecNonconsMat cp j hθ_cons, isSymmetricFlux_tecNonconsMat cp j hθ_sym,
    fun _ huL _ huR ↦ tecFlux_tadmor_eq hcv hcp hp0 θNum j huL huR⟩

/-- The volume pair `(etecFlux j, etecNonconsMat cp j)` is nonconservative entropy-conservative
for total energy on `admissibleAugSet2D`. -/
theorem isNonconsEntropyConservative_etecFlux_totalEnergy {cp cv p0 : ℝ} (hcv : 0 < cv)
    (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2) :
    IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
      (totalEnergyEntropyVars cp cv p0) (viPhysNonconsMat cp j) (viPhysNonconsVec cp cv p0 j)
      (etecFlux j) (etecNonconsMat cp j) := by
  have hf : etecFlux j = tecFlux etecThetaFlux j := by ext uL uR c; rw [etecFlux_apply]
  have hH : etecNonconsMat cp j = tecNonconsMat cp etecThetaFlux j := by
    ext uL uR r c; rw [etecNonconsMat_apply]
  rw [hf, hH]
  exact isNonconsEntropyConservative_tecFlux hcv hcp hp0 j (fun u _ ↦ etecThetaFlux_self u)
    ((isSymmetricFlux_iff _ _).mpr fun uL _ uR _ ↦ etecThetaFlux_comm uL uR)

/-- Decoupling condition for interface velocities in the TEC vorticity discretization:
(1) in the `x₁`-direction (`j = 0`), the exact TEC Tadmor equality holds iff
`({{ρv₁}} * v3Num - {{ρv₃}} * v1Num) * ⟦v₃⟧ = 0`;
(2) in any direction `j`, `{{ρv₁}} * v3Num = {{ρv₃}} * v1Num` suffices for exact TEC; and
(3) choosing `v_i^{num} = {{ρv_i}} / ρNum` for any consistent density mean `ρNum` satisfies both
the decoupling relation everywhere and consistency with `viPhysNonconsMat` on
`admissibleAugSet2D`. -/
theorem remark_tec_decoupling (cp cv p0 : ℝ)
    (v1Num v3Num θNum ρNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) :
    (∀ uL uR : Fin 5 → ℝ,
      nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 0)
        (tecFlux θNum 0) (fun a b ↦ viNonconsMatFrom cp 0 (v1Num a b) (v3Num a b) (θNum a b))
        uL uR = totalEnergyPotential2D 0 uR - totalEnergyPotential2D 0 uL ↔
      (twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) * v3Num uL uR -
        twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) * v1Num uL uR) *
        twoPointJump (uL 2) (uR 2) = 0) ∧
    (∀ j : Fin 2, ∀ uL uR : Fin 5 → ℝ,
      twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) * v3Num uL uR =
        twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) * v1Num uL uR →
      nonconsTadmorLHS (totalEnergyEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j)
        (tecFlux θNum j) (fun a b ↦ viNonconsMatFrom cp j (v1Num a b) (v3Num a b) (θNum a b))
        uL uR = totalEnergyPotential2D j uR - totalEnergyPotential2D j uL) ∧
    ((∀ u ∈ admissibleAugSet2D, ρNum u u = u 0) →
      (∀ u ∈ admissibleAugSet2D, θNum u u = potentialTemp (u 0) (u 3)) →
      ∀ j : Fin 2,
        (∀ uL uR : Fin 5 → ℝ,
          twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) *
              (twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) / ρNum uL uR) =
            twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) *
              (twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) / ρNum uL uR)) ∧
        IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j)
          (fun a b ↦ viNonconsMatFrom cp j
            (twoPointMean (a 0 * a 1) (b 0 * b 1) / ρNum a b)
            (twoPointMean (a 0 * a 2) (b 0 * b 2) / ρNum a b) (θNum a b))) := by
  refine ⟨fun uL uR ↦ ?_, fun j uL uR hdec ↦ ?_, fun hρ_cons hθ_cons j ↦ ⟨fun uL uR ↦ by ring, ?_⟩⟩
  · have h := nonconsTadmorLHS_tecFlux_viNonconsMatFrom cp cv p0 v1Num v3Num θNum 0 uL uR
    simp only [↓reduceIte] at h
    constructor <;> intro h0 <;> linarith
  · have h := nonconsTadmorLHS_tecFlux_viNonconsMatFrom cp cv p0 v1Num v3Num θNum j uL uR
    have hsub : twoPointMean (uL 0 * uL 1) (uR 0 * uR 1) * v3Num uL uR -
        twoPointMean (uL 0 * uL 2) (uR 0 * uR 2) * v1Num uL uR = 0 := sub_eq_zero.mpr hdec
    rw [hsub, zero_mul, sub_eq_zero] at h
    exact h
  · rw [isConsistentFlux_iff]
    intro u hu
    have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
    rw [viPhysNonconsMat_apply, hρ_cons u hu, hθ_cons u hu, twoPointMean_self, twoPointMean_self,
      mul_div_cancel_left₀ _ hρ, mul_div_cancel_left₀ _ hρ]

/-- Freedom of the potential-temperature flux inside the TEC family: choosing the central
arithmetic mean `θCentral uL uR = {{θ}}` recovers the central product `f^{ρθ,j} = {{ρv_j}} * {{θ}}`
while conserving total energy, yet `etecThetaFlux` gives a strictly different total-energy
conservative `ρθ`-flux whenever `θL ≠ θR` and `{{ρv_j}} ≠ 0`. -/
theorem remark_tec_vorticity_skew {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) :
    let θCentral : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ :=
      fun uL uR ↦ twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
    (∀ uL uR : Fin 5 → ℝ,
      tecFlux θCentral j uL uR 3 =
        twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2)) *
          twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))) ∧
    IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j) (totalEnergyFlux2D cp cv p0 j)
      (totalEnergyEntropyVars cp cv p0) (viPhysNonconsMat cp j) (viPhysNonconsVec cp cv p0 j)
      (tecFlux θCentral j) (tecNonconsMat cp θCentral j) ∧
    (∃ uL ∈ admissibleAugSet2D, ∃ uR ∈ admissibleAugSet2D,
      tecFlux θCentral j uL uR 3 ≠ etecFlux j uL uR 3) := by
  intro θCentral
  refine ⟨fun uL uR ↦ tecFlux_three θCentral j uL uR,
    isNonconsEntropyConservative_tecFlux hcv hcp hp0 j (fun u _ ↦ twoPointMean_self _)
      ((isSymmetricFlux_iff _ _).mpr fun _ _ _ _ ↦ twoPointMean_comm _ _), ?_⟩
  let uL : Fin 5 → ℝ := fun _ ↦ 1
  let uR : Fin 5 → ℝ := fun i ↦ if i = 3 then 4 else 1
  refine ⟨uL, mem_admissibleAugSet2D_iff.mpr ⟨zero_lt_one, zero_lt_one⟩,
    uR, mem_admissibleAugSet2D_iff.mpr ⟨zero_lt_one, by change (0 : ℝ) < 4; norm_num⟩, ?_⟩
  rw [etecFlux_apply, tecFlux_three, tecFlux_three]
  have huL0 : uL 0 = 1 := rfl
  have huL1 : uL 1 = 1 := rfl
  have huL2 : uL 2 = 1 := rfl
  have huL3 : uL 3 = 1 := rfl
  have huR0 : uR 0 = 1 := rfl
  have huR1 : uR 1 = 1 := rfl
  have huR2 : uR 2 = 1 := rfl
  have huR3 : uR 3 = 4 := rfl
  have hlt : invLogThetaMean 1 4 < √((1 : ℝ) * 4) := by
    rw [invLogThetaMean_apply]
    exact Real.harmonicMean_lt_inv_logMean_inv_lt_sqrt_mul_one_four.2
  have hsqrt : √((1 : ℝ) * 4) = 2 := by
    rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simp only [θCentral, etecThetaFlux_apply, huL0, huL1, huL2, huL3, huR0, huR1, huR2, huR3,
    dirVel2D_same, one_mul, twoPointMean_self, potentialTemp_apply, div_one, twoPointMean_apply]
  linarith

/-! ### 3. Thermodynamic Entropy Conservation -/

private lemma invLogThetaMean_mul_jump_inv_eq_jump_log_inv {θL θR : ℝ}
    (hL : 0 < θL) (hR : 0 < θR) :
    invLogThetaMean θL θR * twoPointJump θL⁻¹ θR⁻¹ =
      twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) := by
  rw [invLogThetaMean_mul_twoPointJump_inv hL hR, twoPointJump_apply, twoPointJump_apply,
    Real.log_inv, Real.log_inv]
  ring

private lemma thermoEntropyVars_mean_dot_eq_zero {r : ℕ} (cp cv p0 : ℝ)
    (uL uR : Fin 5 → ℝ) (H : Matrix (Fin 5) (Fin r) ℝ) (dg : Fin r → ℝ)
    (hH : ∀ col : Fin r, H 0 col = 0 ∧ H 3 col = 0) :
    ((2⁻¹ : ℝ) • (thermoEntropyVars cp cv p0 uL + thermoEntropyVars cp cv p0 uR)) ⬝ᵥ
      (H *ᵥ dg) = 0 := by
  have h0 : (H *ᵥ dg) 0 = 0 := by
    simp [Matrix.mulVec, dotProduct, fun col ↦ (hH col).1]
  have h3 : (H *ᵥ dg) 3 = 0 := by
    simp [Matrix.mulVec, dotProduct, fun col ↦ (hH col).2]
  simp [dotProduct, Fin.sum_univ_five, h0, h3]

/-- Exact reduction of `nonconsTadmorLHS` for thermodynamic entropy: whenever rows `0` and `3` of
`HNum` vanish (so the nonconservative momentum/gravity terms drop out against `ω_{ρs}`), the
generalized Tadmor left-hand side reduces solely to the density and `ρθ` components. -/
theorem thermoEntropy_tadmor_reduction {r : ℕ} {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (g : (Fin 5 → ℝ) → (Fin r → ℝ)) (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin r) ℝ) {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ admissibleAugSet2D) (huR : uR ∈ admissibleAugSet2D)
    (hH : ∀ col : Fin r, HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR =
      (heatRatio cp cv / (heatRatio cp cv - 1)) *
        (twoPointJump (Real.log (potentialTemp (uL 0) (uL 3))⁻¹)
            (Real.log (potentialTemp (uR 0) (uR 3))⁻¹) * fNum uL uR 0 -
          twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹
            (potentialTemp (uR 0) (uR 3))⁻¹ * fNum uL uR 3) := by
  rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
  rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
  rw [nonconsTadmorLHS_apply,
    thermoEntropyVars_mean_dot_eq_zero cp cv p0 uL uR (HNum uL uR) (g uR - g uL) hH, sub_zero]
  simp only [dotProduct, Fin.sum_univ_five, Pi.sub_apply, thermoEntropyVars_zero,
    thermoEntropyVars_one, thermoEntropyVars_two, thermoEntropyVars_three, thermoEntropyVars_four,
    sub_zero, zero_mul, add_zero]
  have hs := specificEntropy_sub_eq hcp hp0 hρL hmθL hρR hmθR
  have hw0 : -(specificEntropy cp cv p0 (uR 0) (uR 3) - heatRatio cp cv) / (heatRatio cp cv - 1) -
      -(specificEntropy cp cv p0 (uL 0) (uL 3) - heatRatio cp cv) / (heatRatio cp cv - 1) =
      -(specificEntropy cp cv p0 (uR 0) (uR 3) - specificEntropy cp cv p0 (uL 0) (uL 3)) /
        (heatRatio cp cv - 1) := by ring
  rw [hw0, hs, twoPointJump_apply, twoPointJump_apply, Real.log_inv, Real.log_inv,
    potentialTemp_apply, potentialTemp_apply, inv_div, inv_div]
  ring

/-- Specialization of `thermoEntropy_tadmor_reduction` to any vector-invariant nonconservative
matrix built from `viNonconsMatFrom`. -/
theorem thermoEntropy_tadmor_viNonconsMatFrom {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (v1Num v3Num θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ admissibleAugSet2D) (huR : uR ∈ admissibleAugSet2D) :
    nonconsTadmorLHS (thermoEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j) fNum
      (fun a b ↦ viNonconsMatFrom cp j (v1Num a b) (v3Num a b) (θNum a b)) uL uR =
      (heatRatio cp cv / (heatRatio cp cv - 1)) *
        (twoPointJump (Real.log (potentialTemp (uL 0) (uL 3))⁻¹)
            (Real.log (potentialTemp (uR 0) (uR 3))⁻¹) * fNum uL uR 0 -
          twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹
            (potentialTemp (uR 0) (uR 3))⁻¹ * fNum uL uR 3) :=
  thermoEntropy_tadmor_reduction hcp hp0 (viPhysNonconsVec cp cv p0 j) fNum _ huL huR fun col ↦
    ⟨viNonconsMatFrom_row_zero cp j _ _ _ col, viNonconsMatFrom_row_three cp j _ _ _ col⟩

/-- Necessary and sufficient scalar two-point characterization of thermodynamic entropy
conservation when rows `0` and `3` of `HNum` vanish. -/
theorem thermoEntropy_tadmor_eq_zero_iff {r : ℕ} {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (g : (Fin 5 → ℝ) → (Fin r → ℝ))
    (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin r) ℝ) {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ admissibleAugSet2D) (huR : uR ∈ admissibleAugSet2D)
    (hH : ∀ col : Fin r, HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR = 0 ↔
      twoPointJump (Real.log (potentialTemp (uL 0) (uL 3))⁻¹)
          (Real.log (potentialTemp (uR 0) (uR 3))⁻¹) * fNum uL uR 0 -
        twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹
          (potentialTemp (uR 0) (uR 3))⁻¹ * fNum uL uR 3 = 0 := by
  have hfac : heatRatio cp cv / (heatRatio cp cv - 1) ≠ 0 :=
    (div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)).ne'
  rw [thermoEntropy_tadmor_reduction hcp hp0 g fNum HNum huL huR hH, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hfac, fun h ↦ Or.inr h⟩

private lemma isConsistent_thermoNumericalEntropyFlux {r : ℕ} (cp cv p0 : ℝ)
    (f : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (F : (Fin 5 → ℝ) → ℝ) (g : (Fin 5 → ℝ) → (Fin r → ℝ))
    (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin r) ℝ)
    (hpot : ∀ u ∈ admissibleAugSet2D, fluxPotential f F (thermoEntropyVars cp cv p0) u = 0)
    (hf0 : ∀ u ∈ admissibleAugSet2D, fNum u u 0 = f u 0)
    (hf3 : ∀ u ∈ admissibleAugSet2D, fNum u u 3 = f u 3) :
    IsConsistentFlux admissibleAugSet2D F
      (nonconsNumericalEntropyFlux f F (thermoEntropyVars cp cv p0) g fNum HNum) := by
  rw [isConsistentFlux_iff]
  intro u hu
  have hpot_u := hpot u hu
  rw [fluxPotential_apply] at hpot_u
  rw [nonconsNumericalEntropyFlux_apply, hpot u hu]
  have hw : (2⁻¹ : ℝ) • (thermoEntropyVars cp cv p0 u + thermoEntropyVars cp cv p0 u) =
      thermoEntropyVars cp cv p0 u := by
    rw [← two_smul ℝ (thermoEntropyVars cp cv p0 u), smul_smul]; norm_num
  rw [hw]
  have hdot : thermoEntropyVars cp cv p0 u ⬝ᵥ fNum u u = thermoEntropyVars cp cv p0 u ⬝ᵥ f u := by
    simp [dotProduct, Fin.sum_univ_five, hf0 u hu, hf3 u hu]
  simp only [sub_self, zero_dotProduct, mul_zero, sub_zero, add_zero, hdot]
  linarith

private lemma thermoEntropy_ec_core {r : ℕ} {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (f : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (F : (Fin 5 → ℝ) → ℝ) (g : (Fin 5 → ℝ) → (Fin r → ℝ))
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin r) ℝ}
    (hpot : ∀ u ∈ admissibleAugSet2D, fluxPotential f F (thermoEntropyVars cp cv p0) u = 0)
    (hphys3 : ∀ u ∈ admissibleAugSet2D, potentialTemp (u 0) (u 3) * f u 0 = f u 3)
    (hf0 : ∀ u ∈ admissibleAugSet2D, fNum u u 0 = f u 0)
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = invLogThetaMean (potentialTemp (uL 0) (uL 3))
        (potentialTemp (uR 0) (uR 3)) * fNum uL uR 0)
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin r,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    (∀ u ∈ admissibleAugSet2D, fNum u u 3 = f u 3) ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR = 0) ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR =
          fluxPotential f F (thermoEntropyVars cp cv p0) uR -
          fluxPotential f F (thermoEntropyVars cp cv p0) uL) ∧
      (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ,
        IsConsistentFlux admissibleAugSet2D F Fhat ∧
        ∀ uL ∈ admissibleAugSet2D, ∀ uC ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
          thermoEntropyVars cp cv p0 uC ⬝ᵥ fvNonconsFluxDiff g fNum HNum uL uC uR =
            Fhat uC uR - Fhat uL uC) := by
  have hf3_diag : ∀ u ∈ admissibleAugSet2D, fNum u u 3 = f u 3 := fun u hu ↦ by
    rw [hf3 u hu u hu, invLogThetaMean_self, hf0 u hu, hphys3 u hu]
  have htad0 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR = 0 := by
    intro uL huL uR huR
    rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
    rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
    rw [thermoEntropy_tadmor_reduction hcp hp0 g fNum HNum huL huR (hH uL huL uR huR),
      hf3 uL huL uR huR, ← mul_assoc, mul_comm (twoPointJump _ _) (invLogThetaMean _ _),
      invLogThetaMean_mul_jump_inv_eq_jump_log_inv (potentialTemp_pos hρL hmθL)
        (potentialTemp_pos hρR hmθR), sub_self, mul_zero]
  have htad : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR =
        fluxPotential f F (thermoEntropyVars cp cv p0) uR -
        fluxPotential f F (thermoEntropyVars cp cv p0) uL := fun uL huL uR huR ↦ by
    rw [htad0 uL huL uR huR, hpot uR huR, hpot uL huL, sub_self]
  refine ⟨hf3_diag, htad0, htad,
    ⟨nonconsNumericalEntropyFlux f F (thermoEntropyVars cp cv p0) g fNum HNum,
    isConsistent_thermoNumericalEntropyFlux cp cv p0 f F g fNum HNum hpot hf0 hf3_diag,
    fun uL huL uC huC uR huR ↦ ?_⟩⟩
  have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux f F (thermoEntropyVars cp cv p0) g
    fNum HNum uL uC uR
  rw [htad uC huC uR huR, htad uL huL uC huC] at hid
  linarith

/-- Thermodynamic entropy conservation for the 2D vector-invariant Euler equations: for any
numerical flux whose density component is consistent with `ρ * v_j` and whose `ρθ`-component is
`invLogThetaMean θL θR * f^{ρ,j}`, paired with any `HNum` having vanishing rows `0` and `3`, the
pair is consistent in `f^{ρθ,j}`, satisfies the exact generalized Tadmor equality for
thermodynamic entropy, and conserves thermodynamic entropy cellwise in finite-volume fluctuation
form regardless of the momentum discretization. -/
theorem thm_ec {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2)
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ}
    (hf0 : ∀ u ∈ admissibleAugSet2D, fNum u u 0 = u 0 * dirVel2D j (u 1) (u 2))
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = invLogThetaMean (potentialTemp (uL 0) (uL 3))
        (potentialTemp (uR 0) (uR 3)) * fNum uL uR 0)
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin 3,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    (∀ u ∈ admissibleAugSet2D, fNum u u 3 = viPhysFlux j u 3) ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j) fNum HNum
          uL uR = 0) ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j) fNum HNum
          uL uR =
          fluxPotential (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
            (thermoEntropyVars cp cv p0) uR -
          fluxPotential (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
            (thermoEntropyVars cp cv p0) uL) ∧
      (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ,
        IsConsistentFlux admissibleAugSet2D (thermoEntropyFlux2D cp cv p0 j) Fhat ∧
        ∀ uL ∈ admissibleAugSet2D, ∀ uC ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
          thermoEntropyVars cp cv p0 uC ⬝ᵥ
            fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) fNum HNum uL uC uR =
            Fhat uC uR - Fhat uL uC) :=
  thermoEntropy_ec_core hcp hp0 (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
    (viPhysNonconsVec cp cv p0 j) (fun _ hu ↦ fluxPotential_thermoEntropy2D cp cv p0 j hu)
    (fun u hu ↦ by
      have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
      rw [viPhysFlux_zero, viPhysFlux_three, potentialTemp_apply]; field_simp [hρ])
    (fun u hu ↦ by rw [hf0 u hu, viPhysFlux_zero]) hf3 hH

/-- When `(fNum, HNum)` are consistent and symmetric on `admissibleAugSet2D` (with vanishing rows
`0` and `3` of `HNum`) and `fNum uL uR 3 = invLogThetaMean θL θR * fNum uL uR 0`, the pair
satisfies `IsNonconsEntropyConservative` for thermodynamic entropy. -/
theorem isNonconsEntropyConservative_thermoEntropy {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ}
    (hcf : IsConsistentFlux admissibleAugSet2D (viPhysFlux j) fNum)
    (hsf : IsSymmetricFlux admissibleAugSet2D fNum)
    (hcH : IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j) HNum)
    (hsH : IsSymmetricFlux admissibleAugSet2D HNum)
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = invLogThetaMean (potentialTemp (uL 0) (uL 3))
        (potentialTemp (uR 0) (uR 3)) * fNum uL uR 0)
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin 3,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j)
      (thermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0) (viPhysNonconsMat cp j)
      (viPhysNonconsVec cp cv p0 j) fNum HNum := by
  have h := thm_ec hcp hp0 j (fun u hu ↦ by rw [hcf.apply hu, viPhysFlux_zero]) hf3 hH
  rw [isNonconsEntropyConservative_iff]
  exact ⟨hcf, hsf, hcH, hsH, h.2.2.1⟩

/-- The volume pair `(etecFlux j, etecNonconsMat cp j)` is nonconservative entropy-conservative
for thermodynamic entropy on `admissibleAugSet2D`. -/
theorem isNonconsEntropyConservative_etecFlux_thermoEntropy {cp cv p0 : ℝ} (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) :
    IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j)
      (thermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0) (viPhysNonconsMat cp j)
      (viPhysNonconsVec cp cv p0 j) (etecFlux j) (etecNonconsMat cp j) := by
  have hf : etecFlux j = tecFlux etecThetaFlux j := by ext uL uR c; rw [etecFlux_apply]
  have hH : etecNonconsMat cp j = tecNonconsMat cp etecThetaFlux j := by
    ext uL uR r c; rw [etecNonconsMat_apply]
  have hθ_cons : ∀ u ∈ admissibleAugSet2D, etecThetaFlux u u = potentialTemp (u 0) (u 3) :=
    fun u _ ↦ etecThetaFlux_self u
  have hθ_sym : IsSymmetricFlux admissibleAugSet2D etecThetaFlux :=
    (isSymmetricFlux_iff _ _).mpr fun uL _ uR _ ↦ etecThetaFlux_comm uL uR
  rw [hf, hH]
  refine isNonconsEntropyConservative_thermoEntropy hcp hp0 j
    (isConsistentFlux_tecFlux j hθ_cons) (isSymmetricFlux_tecFlux j hθ_sym)
    (isConsistentFlux_tecNonconsMat cp j hθ_cons) (isSymmetricFlux_tecNonconsMat cp j hθ_sym)
    (fun uL _ uR _ ↦ ?_) (fun uL _ uR _ col ↦ ?_)
  · rw [tecFlux_three, tecFlux_zero, etecThetaFlux_apply, mul_comm]
  · rw [tecNonconsMat_apply]
    exact ⟨viNonconsMatFrom_row_zero cp j _ _ _ col, viNonconsMatFrom_row_three cp j _ _ _ col⟩

/-- Conservative-Euler counterpart of thermodynamic entropy conservation: any consistent density
flux paired with `f^{ρθ,j} = invLogThetaMean θL θR * f^{ρ,j}` and any gravity coupling matrix with
vanishing rows `0` and `3` (such as `consGravityMatFrom`) conserves thermodynamic entropy both in
Tadmor form and cellwise in finite-volume fluctuation form. -/
theorem remark_ec_conservative {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2)
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 1) ℝ}
    (hf0 : ∀ q ∈ admissibleAugSet2D, fNum q q 0 = consPhysFlux cp cv p0 j q 0)
    (hf3 : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
      fNum qL qR 3 = invLogThetaMean (potentialTemp (qL 0) (qL 3))
        (potentialTemp (qR 0) (qR 3)) * fNum qL qR 0)
    (hH : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, ∀ col : Fin 1,
      HNum qL qR 0 col = 0 ∧ HNum qL qR 3 col = 0) :
    (∀ q ∈ admissibleAugSet2D, fNum q q 3 = consPhysFlux cp cv p0 j q 3) ∧
      (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) consPhysGravityVec fNum HNum qL qR = 0) ∧
      (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) consPhysGravityVec fNum HNum qL qR =
          fluxPotential (consPhysFlux cp cv p0 j) (consThermoEntropyFlux2D cp cv p0 j)
            (thermoEntropyVars cp cv p0) qR -
          fluxPotential (consPhysFlux cp cv p0 j) (consThermoEntropyFlux2D cp cv p0 j)
            (thermoEntropyVars cp cv p0) qL) ∧
      (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ,
        IsConsistentFlux admissibleAugSet2D (consThermoEntropyFlux2D cp cv p0 j) Fhat ∧
        ∀ qL ∈ admissibleAugSet2D, ∀ qC ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
          thermoEntropyVars cp cv p0 qC ⬝ᵥ
            fvNonconsFluxDiff consPhysGravityVec fNum HNum qL qC qR =
            Fhat qC qR - Fhat qL qC) :=
  thermoEntropy_ec_core hcp hp0 (consPhysFlux cp cv p0 j) (consThermoEntropyFlux2D cp cv p0 j)
    consPhysGravityVec (fun _ hq ↦ fluxPotential_consThermoEntropy2D cp cv p0 j hq)
    (fun q _ ↦ by
      rw [consPhysFlux_zero, consPhysFlux_three, potentialTemp_apply]
      rcases fin_two_cases j with rfl | rfl <;>
        (simp only [dirVel2D_zero, dirVel2D_one, ↓reduceIte, one_ne_zero]; ring))
    hf0 hf3 hH

/-- Symmetric consistent conservative-Euler numerical fluxes satisfying
`f^{ρθ,j} = invLogThetaMean θL θR * f^{ρ,j}` and paired with a symmetric consistent gravity matrix
having zero rows `0` and `3` satisfy `IsNonconsEntropyConservative`. -/
theorem isNonconsEntropyConservative_consThermoEntropy {cp cv p0 : ℝ} (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 1) ℝ}
    (hcf : IsConsistentFlux admissibleAugSet2D (consPhysFlux cp cv p0 j) fNum)
    (hsf : IsSymmetricFlux admissibleAugSet2D fNum)
    (hcH : IsConsistentFlux admissibleAugSet2D (consPhysGravityMat j) HNum)
    (hsH : IsSymmetricFlux admissibleAugSet2D HNum)
    (hf3 : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
      fNum qL qR 3 = invLogThetaMean (potentialTemp (qL 0) (qL 3))
        (potentialTemp (qR 0) (qR 3)) * fNum qL qR 0)
    (hH : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, ∀ col : Fin 1,
      HNum qL qR 0 col = 0 ∧ HNum qL qR 3 col = 0) :
    IsNonconsEntropyConservative admissibleAugSet2D (consPhysFlux cp cv p0 j)
      (consThermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0) (consPhysGravityMat j)
      consPhysGravityVec fNum HNum := by
  have h := remark_ec_conservative hcp hp0 j (fun q hq ↦ by rw [hcf.apply hq]) hf3 hH
  rw [isNonconsEntropyConservative_iff]
  exact ⟨hcf, hsf, hcH, hsH, h.2.2.1⟩

/-! ### 4. Entropy Stability -/

private lemma mul_sign_eq_abs (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring

private lemma sign_mem_Icc (x : ℝ) : Real.sign x ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]; exact ⟨le_rfl, by norm_num⟩
  · rw [Real.sign_zero]; exact ⟨by norm_num, by norm_num⟩
  · rw [Real.sign_of_pos hpos]; exact ⟨by norm_num, le_rfl⟩

/-- Jump of the reciprocal potential temperature expressed via the product (squared geometric
mean): `⟦1 / θ⟧ = -⟦θ⟧ / (θL * θR)`. -/
theorem twoPointJump_inv_eq {θL θR : ℝ} (hL : θL ≠ 0) (hR : θR ≠ 0) :
    twoPointJump θL⁻¹ θR⁻¹ = -twoPointJump θL θR / (θL * θR) := by
  rw [twoPointJump_apply, twoPointJump_apply, Real.sub_inv_eq_neg_div_mul hR hL, mul_comm θR θL]

/-- Exact scalar entropy dissipation produced by the bounded upwind potential-temperature value
`esThetaFluxVal`:
`⟦log(1/θ)⟧ * fRho - ⟦1/θ⟧ * (fRho * esThetaFluxVal θL θR fRho)`
`= -(min(θL, θR) / (2 * {{θ}})) * (⟦θ⟧^2 / (θL * θR)) * |fRho|`. -/
theorem esThetaFluxVal_entropy_dissipation {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR) (fRho : ℝ) :
    twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * fRho -
        twoPointJump θL⁻¹ θR⁻¹ * (fRho * esThetaFluxVal θL θR fRho) =
      -(min θL θR / (2 * twoPointMean θL θR)) *
        (twoPointJump θL θR ^ 2 / (θL * θR)) * |fRho| := by
  have hlog := invLogThetaMean_mul_jump_inv_eq_jump_log_inv hL hR
  have hinv := twoPointJump_inv_eq hL.ne' hR.ne'
  have hsgn := mul_sign_eq_abs fRho
  rw [esThetaFluxVal_apply]
  calc
    twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * fRho -
        twoPointJump θL⁻¹ θR⁻¹ *
          (fRho * (invLogThetaMean θL θR -
            min θL θR / (2 * twoPointMean θL θR) * twoPointJump θL θR * Real.sign fRho))
      = (twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) -
          invLogThetaMean θL θR * twoPointJump θL⁻¹ θR⁻¹) * fRho +
        twoPointJump θL⁻¹ θR⁻¹ * (min θL θR / (2 * twoPointMean θL θR)) *
          twoPointJump θL θR * (fRho * Real.sign fRho) := by ring
    _ = 0 * fRho + (-twoPointJump θL θR / (θL * θR)) *
          (min θL θR / (2 * twoPointMean θL θR)) * twoPointJump θL θR * |fRho| := by
        rw [hlog, sub_self, hinv, hsgn]
    _ = -(min θL θR / (2 * twoPointMean θL θR)) *
          (twoPointJump θL θR ^ 2 / (θL * θR)) * |fRho| := by ring

/-- Nonpositivity of the scalar entropy production of `esThetaFluxVal` for positive `θL, θR`. -/
theorem esThetaFluxVal_entropy_dissipation_nonpos {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR)
    (fRho : ℝ) :
    twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * fRho -
      twoPointJump θL⁻¹ θR⁻¹ * (fRho * esThetaFluxVal θL θR fRho) ≤ 0 := by
  rw [esThetaFluxVal_entropy_dissipation hL hR fRho]
  have hmin : 0 < min θL θR := lt_min hL hR
  have hmean : 0 < 2 * twoPointMean θL θR := by rw [twoPointMean_apply]; linarith
  have hprod : 0 < θL * θR := mul_pos hL hR
  have hterm : 0 ≤ (min θL θR / (2 * twoPointMean θL θR)) *
      (twoPointJump θL θR ^ 2 / (θL * θR)) * |fRho| :=
    mul_nonneg (mul_nonneg (div_nonneg hmin.le hmean.le) (div_nonneg (sq_nonneg _) hprod.le))
      (abs_nonneg _)
  linarith

/-- The scalar entropy production of `esThetaFluxVal` is strictly negative if and only if
`θL ≠ θR` and `fRho ≠ 0`. -/
theorem esThetaFluxVal_entropy_dissipation_neg_iff {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR)
    {fRho : ℝ} :
    twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * fRho -
        twoPointJump θL⁻¹ θR⁻¹ * (fRho * esThetaFluxVal θL θR fRho) < 0 ↔
      θL ≠ θR ∧ fRho ≠ 0 := by
  rw [esThetaFluxVal_entropy_dissipation hL hR fRho]
  have hmin : 0 < min θL θR := lt_min hL hR
  have hmean : 0 < 2 * twoPointMean θL θR := by rw [twoPointMean_apply]; linarith
  have hprod : 0 < θL * θR := mul_pos hL hR
  have hc : 0 < min θL θR / (2 * twoPointMean θL θR) := div_pos hmin hmean
  constructor
  · intro hlt
    have hpos : 0 < (min θL θR / (2 * twoPointMean θL θR)) *
        (twoPointJump θL θR ^ 2 / (θL * θR)) * |fRho| := by linarith
    refine ⟨fun heq ↦ ?_, fun hf0 ↦ ?_⟩
    · subst heq; simp at hpos
    · subst hf0; simp at hpos
  · rintro ⟨hne, hf0⟩
    have hj : twoPointJump θL θR ≠ 0 := by
      rw [twoPointJump_apply]; exact sub_ne_zero.mpr hne.symm
    have hpos : 0 < (min θL θR / (2 * twoPointMean θL θR)) *
        (twoPointJump θL θR ^ 2 / (θL * θR)) * |fRho| :=
      mul_pos (mul_pos hc (div_pos (sq_pos_of_ne_zero hj) hprod)) (abs_pos.mpr hf0)
    linarith

/-- Lower bound of `invLogThetaMean` by the harmonic mean `2 * a * b / (a + b)`. -/
theorem harmonicMean_le_invLogThetaMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * a * b / (a + b) ≤ invLogThetaMean a b := by
  rw [invLogThetaMean_apply]
  exact Real.harmonicMean_le_inv_logMean_inv ha hb

/-- Upper bound of `invLogThetaMean` by the geometric mean `√(a * b)`. -/
theorem invLogThetaMean_le_geomMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    invLogThetaMean a b ≤ Real.sqrt (a * b) := by
  rw [invLogThetaMean_apply]
  exact Real.inv_logMean_inv_le_sqrt_mul ha hb

/-- Geometric–antiharmonic mean inequality in two-point mean form:
`√(a * b) ≤ 2 * {{a, b}} - 2 * a * b / (a + b)`. -/
theorem geomMean_le_two_twoPointMean_sub_harmonicMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ 2 * twoPointMean a b - 2 * a * b / (a + b) := by
  have hne : a + b ≠ 0 := (add_pos ha hb).ne'
  have hid : (a ^ 2 + b ^ 2) / (a + b) = 2 * twoPointMean a b - 2 * a * b / (a + b) := by
    rw [twoPointMean_apply]; field_simp [hne]; ring
  rw [← hid]
  exact Real.sqrt_mul_le_sq_add_sq_div_add ha hb

/-- Local maximum-principle enclosure for `esThetaFluxVal`: for any `0 < θL`, `0 < θR`, and
`fRho : ℝ`, `esThetaFluxVal θL θR fRho ∈ [min θL θR, max θL θR]`. -/
theorem esThetaFluxVal_bounds {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR) (fRho : ℝ) :
    esThetaFluxVal θL θR fRho ∈ Set.Icc (min θL θR) (max θL θR) := by
  have h2mean : 2 * twoPointMean θL θR = θL + θR := by rw [twoPointMean_apply]; ring
  rw [esThetaFluxVal_apply, invLogThetaMean_apply, h2mean, twoPointJump_apply]
  exact Real.inv_logMean_inv_mem_Icc_of_upwind hL hR (sign_mem_Icc fRho)

private lemma thermoEntropy_es_core {r : ℕ} {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (f : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (F : (Fin 5 → ℝ) → ℝ)
    (g : (Fin 5 → ℝ) → (Fin r → ℝ)) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin r) ℝ}
    (hpot : ∀ u ∈ admissibleAugSet2D, fluxPotential f F (thermoEntropyVars cp cv p0) u = 0)
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = fNum uL uR 0 *
        esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
          (fNum uL uR 0))
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin r,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR ≤
        fluxPotential f F (thermoEntropyVars cp cv p0) uR -
        fluxPotential f F (thermoEntropyVars cp cv p0) uL) ∧
    (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) g fNum HNum uL uR =
        -(heatRatio cp cv / (heatRatio cp cv - 1)) *
          (min (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) /
            (2 * twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)))) *
          (twoPointJump (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) ^ 2 /
            (potentialTemp (uL 0) (uL 3) * potentialTemp (uR 0) (uR 3))) *
          |fNum uL uR 0|) ∧
    (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
        (fNum uL uR 0) ∈
        Set.Icc (min (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)))
          (max (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)))) := by
  refine ⟨fun uL huL uR huR ↦ ?_, fun uL huL uR huR ↦ ?_, fun uL huL uR huR ↦ ?_⟩
  · rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
    rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
    rw [thermoEntropy_tadmor_reduction hcp hp0 g fNum HNum huL huR (hH uL huL uR huR),
      hf3 uL huL uR huR, hpot uR huR, hpot uL huL, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)).le
      (esThetaFluxVal_entropy_dissipation_nonpos (potentialTemp_pos hρL hmθL)
        (potentialTemp_pos hρR hmθR) _)
  · rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
    rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
    rw [thermoEntropy_tadmor_reduction hcp hp0 g fNum HNum huL huR (hH uL huL uR huR),
      hf3 uL huL uR huR, esThetaFluxVal_entropy_dissipation (potentialTemp_pos hρL hmθL)
        (potentialTemp_pos hρR hmθR)]
    ring
  · rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
    rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
    exact esThetaFluxVal_bounds (potentialTemp_pos hρL hmθL) (potentialTemp_pos hρR hmθR) _

/-- Cellwise finite-volume thermodynamic entropy stability for the vector-invariant Euler system
assuming only consistency of the density flux `f^{ρ,j}` and vanishing rows `0` and `3` of `HNum`
(with no assumptions on the momentum discretization). -/
theorem fv_thermoEntropy_stable_of_esThetaFluxVal {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ}
    (hf0 : ∀ u ∈ admissibleAugSet2D, fNum u u 0 = u 0 * dirVel2D j (u 1) (u 2))
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = fNum uL uR 0 *
        esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
          (fNum uL uR 0))
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin 3,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    ∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ,
      IsConsistentFlux admissibleAugSet2D (thermoEntropyFlux2D cp cv p0 j) Fhat ∧
      ∀ uL ∈ admissibleAugSet2D, ∀ uC ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        Fhat uC uR - Fhat uL uC ≤
          thermoEntropyVars cp cv p0 uC ⬝ᵥ
            fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) fNum HNum uL uC uR := by
  have hcore := thermoEntropy_es_core hcv hcp hp0 (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
    (viPhysNonconsVec cp cv p0 j) (fun _ hu ↦ fluxPotential_thermoEntropy2D cp cv p0 j hu) hf3 hH
  have hf3_diag : ∀ u ∈ admissibleAugSet2D, fNum u u 3 = viPhysFlux j u 3 := fun u hu ↦ by
    have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
    rw [hf3 u hu u hu, esThetaFluxVal_self, hf0 u hu, viPhysFlux_three, potentialTemp_apply]
    field_simp [hρ]
  refine ⟨nonconsNumericalEntropyFlux (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
      (thermoEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j) fNum HNum,
    isConsistent_thermoNumericalEntropyFlux cp cv p0 (viPhysFlux j)
      (thermoEntropyFlux2D cp cv p0 j) (viPhysNonconsVec cp cv p0 j) fNum HNum
      (fun u hu ↦ fluxPotential_thermoEntropy2D cp cv p0 j hu)
      (fun u hu ↦ by rw [hf0 u hu, viPhysFlux_zero]) hf3_diag,
    fun uL huL uC huC uR huR ↦ ?_⟩
  have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux (viPhysFlux j)
    (thermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0)
    (viPhysNonconsVec cp cv p0 j) fNum HNum uL uC uR
  linarith [hcore.1 uC huC uR huR, hcore.1 uL huL uC huC]

/-- Entropy stability and local `[min θ, max θ]` boundedness for any consistent vector-invariant
Euler discretization `(fNum, HNum)` (with vanishing rows `0` and `3` of `HNum`) using the upwind
potential-temperature flux `f^{ρθ,j} = f^{ρ,j} * esThetaFluxVal θL θR f^{ρ,j}`. -/
theorem thm_es {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2)
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ}
    (hcf : IsConsistentFlux admissibleAugSet2D (viPhysFlux j) fNum)
    (hcH : IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j) HNum)
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = fNum uL uR 0 *
        esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
          (fNum uL uR 0))
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin 3,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    IsNonconsEntropyStable admissibleAugSet2D (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
      (thermoEntropyVars cp cv p0) (viPhysNonconsMat cp j) (viPhysNonconsVec cp cv p0 j)
      fNum HNum ∧
    (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j) fNum HNum
        uL uR =
        -(heatRatio cp cv / (heatRatio cp cv - 1)) *
          (min (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) /
            (2 * twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)))) *
          (twoPointJump (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) ^ 2 /
            (potentialTemp (uL 0) (uL 3) * potentialTemp (uR 0) (uR 3))) *
          |fNum uL uR 0|) ∧
    (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
        (fNum uL uR 0) ∈
        Set.Icc (min (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)))
          (max (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)))) := by
  have hcore := thermoEntropy_es_core hcv hcp hp0 (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
    (viPhysNonconsVec cp cv p0 j) (fun _ hu ↦ fluxPotential_thermoEntropy2D cp cv p0 j hu) hf3 hH
  exact ⟨(isNonconsEntropyStable_iff _ _ _ _ _ _ _ _).mpr ⟨hcf, hcH, hcore.1⟩, hcore.2.1, hcore.2.2⟩

/-- Exact scalar entropy dissipation of the unweighted potential-temperature value
`simpleEsThetaFluxVal θL θR fRho = 1 / {{1 / θ}}_log - (⟦θ⟧ / 2) * sign(fRho)`:
`⟦log(1/θ)⟧ * fRho - ⟦1/θ⟧ * (fRho * simpleEsThetaFluxVal θL θR fRho)`
`= -(⟦θ⟧^2 / (2 * θL * θR)) * |fRho| ≤ 0`. -/
theorem simpleEsThetaFluxVal_entropy_dissipation {θL θR : ℝ} (hL : 0 < θL) (hR : 0 < θR)
    (fRho : ℝ) :
    twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * fRho -
        twoPointJump θL⁻¹ θR⁻¹ * (fRho * simpleEsThetaFluxVal θL θR fRho) =
      -(twoPointJump θL θR ^ 2 / (2 * θL * θR)) * |fRho| ∧
    -(twoPointJump θL θR ^ 2 / (2 * θL * θR)) * |fRho| ≤ 0 := by
  have hlog := invLogThetaMean_mul_jump_inv_eq_jump_log_inv hL hR
  have hinv := twoPointJump_inv_eq hL.ne' hR.ne'
  have hsgn := mul_sign_eq_abs fRho
  refine ⟨?_, ?_⟩
  · rw [simpleEsThetaFluxVal_apply]
    calc
      twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * fRho -
          twoPointJump θL⁻¹ θR⁻¹ *
            (fRho * (invLogThetaMean θL θR - twoPointJump θL θR / 2 * Real.sign fRho))
        = (twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) -
            invLogThetaMean θL θR * twoPointJump θL⁻¹ θR⁻¹) * fRho +
          twoPointJump θL⁻¹ θR⁻¹ * (twoPointJump θL θR / 2) * (fRho * Real.sign fRho) := by ring
      _ = 0 * fRho + (-twoPointJump θL θR / (θL * θR)) * (twoPointJump θL θR / 2) * |fRho| := by
          rw [hlog, sub_self, hinv, hsgn]
      _ = -(twoPointJump θL θR ^ 2 / (2 * θL * θR)) * |fRho| := by ring
  · have hterm : 0 ≤ (twoPointJump θL θR ^ 2 / (2 * θL * θR)) * |fRho| :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (abs_nonneg _)
    linarith

/-- Any consistent vector-invariant Euler discretization `(fNum, HNum)` (with vanishing rows `0`
and `3` of `HNum`) using the unweighted upwind formula
`f^{ρθ,j} = f^{ρ,j} * simpleEsThetaFluxVal θL θR f^{ρ,j}` is also nonconservative entropy-stable. -/
theorem remark_simple_es_theta_flux_stable {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ}
    (hcf : IsConsistentFlux admissibleAugSet2D (viPhysFlux j) fNum)
    (hcH : IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j) HNum)
    (hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      fNum uL uR 3 = fNum uL uR 0 *
        simpleEsThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
          (fNum uL uR 0))
    (hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin 3,
      HNum uL uR 0 col = 0 ∧ HNum uL uR 3 col = 0) :
    IsNonconsEntropyStable admissibleAugSet2D (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
      (thermoEntropyVars cp cv p0) (viPhysNonconsMat cp j) (viPhysNonconsVec cp cv p0 j)
      fNum HNum ∧
    (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) (viPhysNonconsVec cp cv p0 j) fNum HNum
        uL uR =
        -(heatRatio cp cv / (heatRatio cp cv - 1)) *
          (twoPointJump (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) ^ 2 /
            (2 * potentialTemp (uL 0) (uL 3) * potentialTemp (uR 0) (uR 3))) *
          |fNum uL uR 0|) := by
  refine ⟨(isNonconsEntropyStable_iff _ _ _ _ _ _ _ _).mpr ⟨hcf, hcH, fun uL huL uR huR ↦ ?_⟩,
    fun uL huL uR huR ↦ ?_⟩
  · rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
    rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
    have hd := simpleEsThetaFluxVal_entropy_dissipation (potentialTemp_pos hρL hmθL)
      (potentialTemp_pos hρR hmθR) (fNum uL uR 0)
    rw [thermoEntropy_tadmor_reduction hcp hp0 _ fNum HNum huL huR (hH uL huL uR huR),
      hf3 uL huL uR huR, hd.1, fluxPotential_thermoEntropy2D cp cv p0 j huR,
      fluxPotential_thermoEntropy2D cp cv p0 j huL, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)).le hd.2
  · rcases mem_admissibleAugSet2D_iff.mp huL with ⟨hρL, hmθL⟩
    rcases mem_admissibleAugSet2D_iff.mp huR with ⟨hρR, hmθR⟩
    have hd := simpleEsThetaFluxVal_entropy_dissipation (potentialTemp_pos hρL hmθL)
      (potentialTemp_pos hρR hmθR) (fNum uL uR 0)
    rw [thermoEntropy_tadmor_reduction hcp hp0 _ fNum HNum huL huR (hH uL huL uR huR),
      hf3 uL huL uR huR, hd.1]
    ring

/-- Explicit counterexample showing that `simpleEsThetaFluxVal` fails the local `[min θ, max θ]`
enclosure (at `(θL, θR, fRho) = (1, 4, 1)`) and can even become strictly negative for positive
potential temperatures (at `(θL, θR, fRho) = (1, 9, 1)`). -/
theorem simpleEsThetaFluxVal_not_mem_Icc :
    simpleEsThetaFluxVal 1 4 1 ∉ Set.Icc (min (1 : ℝ) 4) (max (1 : ℝ) 4) ∧
      simpleEsThetaFluxVal 1 9 1 < 0 := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hge : (1 : ℝ) ≤ simpleEsThetaFluxVal 1 4 1 := by
      have hmin : min (1 : ℝ) 4 = 1 := min_eq_left (by norm_num)
      linarith [hmem.1]
    have hub : invLogThetaMean 1 4 ≤ √((1 : ℝ) * 4) :=
      invLogThetaMean_le_geomMean zero_lt_one (by norm_num)
    have hsqrt : √((1 : ℝ) * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [simpleEsThetaFluxVal_apply, twoPointJump_apply, Real.sign_of_pos zero_lt_one] at hge
    linarith
  · have hub : invLogThetaMean 1 9 ≤ √((1 : ℝ) * 9) :=
      invLogThetaMean_le_geomMean zero_lt_one (by norm_num)
    have hsqrt : √((1 : ℝ) * 9) = 3 := by
      rw [one_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [simpleEsThetaFluxVal_apply, twoPointJump_apply, Real.sign_of_pos zero_lt_one]
    linarith

/-- Cellwise finite-volume thermodynamic entropy stability for the conservative Euler equations
assuming only consistency of the density flux `f^{ρ,j}` and vanishing rows `0` and `3` of `HNum`. -/
theorem fv_consThermoEntropy_stable_of_esThetaFluxVal {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 1) ℝ}
    (hf0 : ∀ q ∈ admissibleAugSet2D, fNum q q 0 = consPhysFlux cp cv p0 j q 0)
    (hf3 : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
      fNum qL qR 3 = fNum qL qR 0 *
        esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3))
          (fNum qL qR 0))
    (hH : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, ∀ col : Fin 1,
      HNum qL qR 0 col = 0 ∧ HNum qL qR 3 col = 0) :
    ∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ,
      IsConsistentFlux admissibleAugSet2D (consThermoEntropyFlux2D cp cv p0 j) Fhat ∧
      ∀ qL ∈ admissibleAugSet2D, ∀ qC ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
        Fhat qC qR - Fhat qL qC ≤
          thermoEntropyVars cp cv p0 qC ⬝ᵥ
            fvNonconsFluxDiff consPhysGravityVec fNum HNum qL qC qR := by
  have hcore := thermoEntropy_es_core hcv hcp hp0 (consPhysFlux cp cv p0 j)
    (consThermoEntropyFlux2D cp cv p0 j) consPhysGravityVec
    (fun _ hq ↦ fluxPotential_consThermoEntropy2D cp cv p0 j hq) hf3 hH
  have hf3_diag : ∀ q ∈ admissibleAugSet2D, fNum q q 3 = consPhysFlux cp cv p0 j q 3 :=
    fun q hq ↦ by
      rw [hf3 q hq q hq, esThetaFluxVal_self, hf0 q hq, consPhysFlux_zero, consPhysFlux_three,
        potentialTemp_apply]
      rcases fin_two_cases j with rfl | rfl <;>
        (simp only [dirVel2D_zero, dirVel2D_one, ↓reduceIte, one_ne_zero]; ring)
  refine ⟨nonconsNumericalEntropyFlux (consPhysFlux cp cv p0 j)
      (consThermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0)
      consPhysGravityVec fNum HNum,
    isConsistent_thermoNumericalEntropyFlux cp cv p0 (consPhysFlux cp cv p0 j)
      (consThermoEntropyFlux2D cp cv p0 j) consPhysGravityVec fNum HNum
      (fun q hq ↦ fluxPotential_consThermoEntropy2D cp cv p0 j hq) hf0 hf3_diag,
    fun qL hqL qC hqC qR hqR ↦ ?_⟩
  have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux (consPhysFlux cp cv p0 j)
    (consThermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0)
    consPhysGravityVec fNum HNum qL qC qR
  linarith [hcore.1 qC hqC qR hqR, hcore.1 qL hqL qC hqC]

/-- Conservative-Euler counterpart of entropy stability and `[min θ, max θ]` interface boundedness:
any consistent conservative-form discretization `(fNum, HNum)` (with vanishing rows `0` and `3` of
`HNum`, such as `consGravityMatFrom`) using `f^{ρθ,j} = f^{ρ,j} * esThetaFluxVal θL θR f^{ρ,j}` is
nonconservative entropy-stable. -/
theorem thm_es_conservative {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 1) ℝ}
    (hcf : IsConsistentFlux admissibleAugSet2D (consPhysFlux cp cv p0 j) fNum)
    (hcH : IsConsistentFlux admissibleAugSet2D (consPhysGravityMat j) HNum)
    (hf3 : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
      fNum qL qR 3 = fNum qL qR 0 *
        esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3))
          (fNum qL qR 0))
    (hH : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, ∀ col : Fin 1,
      HNum qL qR 0 col = 0 ∧ HNum qL qR 3 col = 0) :
    IsNonconsEntropyStable admissibleAugSet2D (consPhysFlux cp cv p0 j)
      (consThermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0) (consPhysGravityMat j)
      consPhysGravityVec fNum HNum ∧
    (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars cp cv p0) consPhysGravityVec fNum HNum qL qR =
        -(heatRatio cp cv / (heatRatio cp cv - 1)) *
          (min (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)) /
            (2 * twoPointMean (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)))) *
          (twoPointJump (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)) ^ 2 /
            (potentialTemp (qL 0) (qL 3) * potentialTemp (qR 0) (qR 3))) *
          |fNum qL qR 0|) ∧
    (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
      esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3))
        (fNum qL qR 0) ∈
        Set.Icc (min (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)))
          (max (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3)))) := by
  have hcore := thermoEntropy_es_core hcv hcp hp0 (consPhysFlux cp cv p0 j)
    (consThermoEntropyFlux2D cp cv p0 j) consPhysGravityVec
    (fun _ hq ↦ fluxPotential_consThermoEntropy2D cp cv p0 j hq) hf3 hH
  exact ⟨(isNonconsEntropyStable_iff _ _ _ _ _ _ _ _).mpr ⟨hcf, hcH, hcore.1⟩, hcore.2.1, hcore.2.2⟩

/-- Concrete dry-air witness (`cp = 1004`, `cv = 717`, `p0 = 100000`) instantiating `thm_es` with
`tecFlux` + `esThetaFluxVal` and exhibiting strictly negative Tadmor entropy production across a
non-uniform admissible interface. -/
theorem tec_esThetaFluxVal_dryAir_witness (j : Fin 2) :
    let θES : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ := fun uL uR ↦
      esThetaFluxVal (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3))
        (twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2)))
    IsNonconsEntropyStable admissibleAugSet2D (viPhysFlux j) (thermoEntropyFlux2D 1004 717 100000 j)
      (thermoEntropyVars 1004 717 100000) (viPhysNonconsMat 1004 j)
      (viPhysNonconsVec 1004 717 100000 j) (tecFlux θES j) (tecNonconsMat 1004 θES j) ∧
    ∃ uL ∈ admissibleAugSet2D, ∃ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars 1004 717 100000) (viPhysNonconsVec 1004 717 100000 j)
        (tecFlux θES j) (tecNonconsMat 1004 θES j) uL uR < 0 := by
  intro θES
  have hcv : (0 : ℝ) < 717 := by norm_num
  have hcp : (717 : ℝ) < 1004 := by norm_num
  have hp0 : (0 : ℝ) < 100000 := by norm_num
  have hθ_cons : ∀ u ∈ admissibleAugSet2D, θES u u = potentialTemp (u 0) (u 3) :=
    fun u _ ↦ esThetaFluxVal_self _ _
  have hes := thm_es hcv hcp hp0 j (isConsistentFlux_tecFlux j hθ_cons)
    (isConsistentFlux_tecNonconsMat 1004 j hθ_cons)
    (fun uL _ uR _ ↦ by rw [tecFlux_three, tecFlux_zero])
    (fun uL _ uR _ col ↦ by
      rw [tecNonconsMat_apply]
      exact ⟨viNonconsMatFrom_row_zero 1004 j _ _ _ col,
        viNonconsMatFrom_row_three 1004 j _ _ _ col⟩)
  let uL : Fin 5 → ℝ := fun _ ↦ 1
  let uR : Fin 5 → ℝ := fun i ↦ if i = 0 then 2 else if i = 3 then 8 else 1
  have huL : uL ∈ admissibleAugSet2D := mem_admissibleAugSet2D_iff.mpr ⟨zero_lt_one, zero_lt_one⟩
  have huR : uR ∈ admissibleAugSet2D := mem_admissibleAugSet2D_iff.mpr
    ⟨by change (0 : ℝ) < 2; norm_num, by change (0 : ℝ) < 8; norm_num⟩
  refine ⟨hes.1, uL, huL, uR, huR, ?_⟩
  · have hmatH : ∀ col : Fin 3,
        tecNonconsMat 1004 θES j uL uR 0 col = 0 ∧ tecNonconsMat 1004 θES j uL uR 3 col = 0 := by
      intro col
      rw [tecNonconsMat_apply]
      exact ⟨viNonconsMatFrom_row_zero 1004 j _ _ _ col,
        viNonconsMatFrom_row_three 1004 j _ _ _ col⟩
    have hred : nonconsTadmorLHS (thermoEntropyVars 1004 717 100000)
        (viPhysNonconsVec 1004 717 100000 j) (tecFlux θES j) (tecNonconsMat 1004 θES j) uL uR =
        (heatRatio 1004 717 / (heatRatio 1004 717 - 1)) *
          (twoPointJump (Real.log (potentialTemp (uL 0) (uL 3))⁻¹)
              (Real.log (potentialTemp (uR 0) (uR 3))⁻¹) * tecFlux θES j uL uR 0 -
            twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹
              (potentialTemp (uR 0) (uR 3))⁻¹ * tecFlux θES j uL uR 3) :=
      thermoEntropy_tadmor_reduction hcp hp0 _ (tecFlux θES j) (tecNonconsMat 1004 θES j) huL huR
        hmatH
    rw [hred, tecFlux_three]
    have hfac : 0 < heatRatio 1004 717 / (heatRatio 1004 717 - 1) :=
      div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)
    have hfRho : tecFlux θES j uL uR 0 = 3 / 2 := by
      rw [tecFlux_zero]
      change twoPointMean (1 * dirVel2D j 1 1) (2 * dirVel2D j 1 1) = 3 / 2
      rw [dirVel2D_same, twoPointMean_apply]
      norm_num
    have hθES_eq : θES uL uR = esThetaFluxVal (potentialTemp (uL 0) (uL 3))
        (potentialTemp (uR 0) (uR 3)) (tecFlux θES j uL uR 0) := by
      rw [tecFlux_zero]
    rw [hθES_eq, hfRho]
    have hm0 : twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2))
        (uR 0 * dirVel2D j (uR 1) (uR 2)) = 3 / 2 := by
      rw [← tecFlux_zero θES j uL uR, hfRho]
    rw [hm0]
    change heatRatio 1004 717 / (heatRatio 1004 717 - 1) *
      (twoPointJump (Real.log (potentialTemp 1 1)⁻¹) (Real.log (potentialTemp 2 8)⁻¹) * (3 / 2) -
        twoPointJump (potentialTemp 1 1)⁻¹ (potentialTemp 2 8)⁻¹ *
          ((3 / 2) * esThetaFluxVal (potentialTemp 1 1) (potentialTemp 2 8) (3 / 2))) < 0
    have hdiss : twoPointJump (Real.log (potentialTemp 1 1)⁻¹)
          (Real.log (potentialTemp 2 8)⁻¹) * (3 / 2 : ℝ) -
        twoPointJump (potentialTemp 1 1)⁻¹ (potentialTemp 2 8)⁻¹ *
          ((3 / 2 : ℝ) * esThetaFluxVal (potentialTemp 1 1)
            (potentialTemp 2 8) (3 / 2)) < 0 := by
      rw [esThetaFluxVal_entropy_dissipation_neg_iff (potentialTemp_pos zero_lt_one zero_lt_one)
        (potentialTemp_pos (by norm_num) (by norm_num))]
      rw [potentialTemp_apply, potentialTemp_apply]
      exact ⟨by norm_num, by norm_num⟩
    exact mul_neg_of_pos_of_neg hfac hdiss

end Papers.arxiv_2610_05820
