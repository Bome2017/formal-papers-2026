module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "Quantum vortex in a fluid
   flow: negative effective mass and a novel mechanism for turbulence formation",
   arXiv:2606.15803 (v1), https://arxiv.org/abs/2606.15803. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15803.Defs
public import Mathlib.Algebra.CubicDiscriminant
public import PaperLib.Analysis.Polynomial.CubicRoots.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Stationary Points, Effective Mass Signs, and Bifurcation Regimes

Formalization of Section 3 of `arXiv:2606.15803v1` (`Talalov_14_June_26.tex`, lines 474–570)
and the bifurcation regimes of Figures 2, 3, and 5:

* Unified energy `energyModel`, cubic `stationaryCubic`, derivative `stationaryCubicDeriv`,
  smoothness (`energyModel_contDiff`), derivatives to order 3, and physical scaling
  (`effectiveMassInv_trueEnergy`, `effectiveMassInv_repairedTrueEnergy`).
* Cardano discriminant bridge `cardanoDiscr`, three-root effective mass signs (`r₁ < r₂ < r₃` with
  `M_eff⁻¹(r₂) < 0`), unique-root (`P.discr < 0`) and inflection (`P.discr = 0`) regimes, triple
  root `stationaryCubic_tripleRoot_iff`, large-shift asymptotics, and threshold existence.
* Velocity branches `branchVelocity` (`\label{p_v_con2}`, `\label{p_v_con3}`),
  `besselZero_one_bounds` (`2 < ζ^{(0)}_1 < 5/2`), `highCoreFlowMedium`, and `sampleMedium` /
  `highCoreFlowMedium` certifications.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15803

open Real Polynomial Filter Set
open scoped Nat Topology

/-! ### Unified Energy Family, Stationary Cubic, and Derivatives -/

/-- Unified four-parameter dimensionless energy family
`κ ↦ √((κ - κ₀)² + z) / D * (A + B * κ²)`, specializing to both `dimensionlessEnergy` and
`repairedDimensionlessEnergy` (`\label{E_dim_less}`). -/
def energyModel (A B D z κ₀ κ : ℝ) : ℝ :=
  Real.sqrt ((κ - κ₀) ^ 2 + z) / D * (A + B * κ ^ 2)

theorem energyModel_def (A B D z κ₀ κ : ℝ) :
    energyModel A B D z κ₀ κ = Real.sqrt ((κ - κ₀) ^ 2 + z) / D * (A + B * κ ^ 2) := by rfl
theorem dimensionlessEnergy_eq_energyModel (ω σphSq : ℝ) (m n : ℕ) (κ κ₀ : ℝ) :
    dimensionlessEnergy ω σphSq m n κ κ₀ =
      energyModel (ω * ((n : ℝ) + 1 / 2) + σphSq * besselZero m ^ 2) σphSq
        ((1 + σphSq * ((n : ℝ) + 1 / 2)) ^ 2) (besselZero m ^ 2) κ₀ κ := by
  rw [dimensionlessEnergy_def, energyModel_def]; ring
theorem repairedDimensionlessEnergy_eq_energyModel (ω σphSq : ℝ) (m n : ℕ) (κ κ₀ : ℝ) :
    repairedDimensionlessEnergy ω σphSq m n κ κ₀ =
      energyModel (ω * ((n : ℝ) + 1 / 2) + 2 * σphSq * besselZero m ^ 2) (2 * σphSq)
        ((1 + σphSq * ((n : ℝ) + 1 / 2)) ^ 2) (besselZero m ^ 2) κ₀ κ := by
  rw [repairedDimensionlessEnergy_def, energyModel_def]; ring
theorem trueEnergy_eq_mul_energyModel (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    trueEnergy P m n p p₀ = P.quantumEnergyScale *
      energyModel (P.ω * ((n : ℝ) + 1 / 2) + P.oscillatorCouplingSq * besselZero m ^ 2)
        P.oscillatorCouplingSq ((1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2)
        (besselZero m ^ 2) (P.dimlessMomentum p₀) (P.dimlessMomentum p) := by
  rw [trueEnergy_def, dimensionlessEnergy_eq_energyModel]
theorem repairedTrueEnergy_eq_mul_energyModel (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    repairedTrueEnergy P m n p p₀ = P.quantumEnergyScale *
      energyModel (P.ω * ((n : ℝ) + 1 / 2) + 2 * P.oscillatorCouplingSq * besselZero m ^ 2)
        (2 * P.oscillatorCouplingSq) ((1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2)
        (besselZero m ^ 2) (P.dimlessMomentum p₀) (P.dimlessMomentum p) := by
  rw [repairedTrueEnergy_def, repairedDimensionlessEnergy_eq_energyModel]

/-- Numerator cubic polynomial governing the stationary points `∂ℰ/∂κ = 0` of `energyModel`. -/
def stationaryCubic (A B z κ₀ : ℝ) : Cubic ℝ :=
  ⟨3 * B, -5 * B * κ₀, A + 2 * B * (κ₀ ^ 2 + z), -A * κ₀⟩

theorem stationaryCubic_def (A B z κ₀ : ℝ) : stationaryCubic A B z κ₀ =
    ⟨3 * B, -5 * B * κ₀, A + 2 * B * (κ₀ ^ 2 + z), -A * κ₀⟩ := by rfl
@[simp] theorem stationaryCubic_a (A B z κ₀ : ℝ) : (stationaryCubic A B z κ₀).a = 3 * B := by rfl
@[simp]
theorem stationaryCubic_b (A B z κ₀ : ℝ) : (stationaryCubic A B z κ₀).b = -5 * B * κ₀ := by rfl
@[simp] theorem stationaryCubic_c (A B z κ₀ : ℝ) :
    (stationaryCubic A B z κ₀).c = A + 2 * B * (κ₀ ^ 2 + z) := by rfl
@[simp]
theorem stationaryCubic_d (A B z κ₀ : ℝ) : (stationaryCubic A B z κ₀).d = -A * κ₀ := by rfl
theorem stationaryCubic_eval (A B z κ₀ κ : ℝ) :
    (stationaryCubic A B z κ₀).toPoly.eval κ =
      3 * B * κ ^ 3 - 5 * B * κ₀ * κ ^ 2 + (A + 2 * B * (κ₀ ^ 2 + z)) * κ - A * κ₀ := by
  rw [Cubic.eval_toPoly]
  simp only [stationaryCubic_a, stationaryCubic_b, stationaryCubic_c, stationaryCubic_d]; ring
theorem stationaryCubic_deltaZero (A B z κ₀ : ℝ) :
    (stationaryCubic A B z κ₀).deltaZero = B * (7 * B * κ₀ ^ 2 - 9 * A - 18 * B * z) := by
  rw [Cubic.deltaZero_def]
  simp only [stationaryCubic_a, stationaryCubic_b, stationaryCubic_c]; ring
theorem stationaryCubic_deltaOne (A B z κ₀ : ℝ) :
    (stationaryCubic A B z κ₀).deltaOne =
      2 * B ^ 2 * κ₀ * (10 * B * κ₀ ^ 2 - 54 * A + 135 * B * z) := by
  rw [Cubic.deltaOne_def]
  simp only [stationaryCubic_a, stationaryCubic_b, stationaryCubic_c, stationaryCubic_d]; ring
theorem stationaryCubic_discr_zero_shift (A B z : ℝ) :
    (stationaryCubic A B z 0).discr = -12 * B * (A + 2 * B * z) ^ 3 := by
  rw [stationaryCubic_def, Cubic.discr_mk]; ring

/-- Derivative polynomial `N'(κ) = 9 B κ² - 10 B κ₀ κ + (A + 2 B (κ₀² + z))` of the
stationary-point cubic `stationaryCubic`. -/
def stationaryCubicDeriv (A B z κ₀ κ : ℝ) : ℝ :=
  9 * B * κ ^ 2 - 10 * B * κ₀ * κ + (A + 2 * B * (κ₀ ^ 2 + z))

theorem stationaryCubicDeriv_def (A B z κ₀ κ : ℝ) : stationaryCubicDeriv A B z κ₀ κ =
    9 * B * κ ^ 2 - 10 * B * κ₀ * κ + (A + 2 * B * (κ₀ ^ 2 + z)) := by rfl
theorem stationaryCubicDeriv_eq_eval_derivative (A B z κ₀ κ : ℝ) :
    stationaryCubicDeriv A B z κ₀ κ = (stationaryCubic A B z κ₀).toPoly.derivative.eval κ := by
  rw [stationaryCubic_def, Cubic.toPoly, stationaryCubicDeriv_def]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero, eval_one]; ring
theorem hasDerivAt_eval_stationaryCubic (A B z κ₀ κ : ℝ) :
    HasDerivAt (fun x ↦ (stationaryCubic A B z κ₀).toPoly.eval x)
      (stationaryCubicDeriv A B z κ₀ κ) κ := by
  rw [show (fun x ↦ (stationaryCubic A B z κ₀).toPoly.eval x) = _ from
      funext (stationaryCubic_eval A B z κ₀), stationaryCubicDeriv_def]
  exact (((((hasDerivAt_pow 3 κ).const_mul (3 * B)).sub ((hasDerivAt_pow 2 κ).const_mul
    (5 * B * κ₀))).add ((hasDerivAt_id' κ).const_mul (A + 2 * B * (κ₀ ^ 2 + z)))).sub_const
    (A * κ₀)).congr_deriv (by simp; ring)
theorem hasDerivAt_stationaryCubicDeriv (A B z κ₀ κ : ℝ) :
    HasDerivAt (stationaryCubicDeriv A B z κ₀) (18 * B * κ - 10 * B * κ₀) κ := by
  rw [show stationaryCubicDeriv A B z κ₀ = _ from funext (stationaryCubicDeriv_def A B z κ₀)]
  exact ((((hasDerivAt_pow 2 κ).const_mul (9 * B)).sub ((hasDerivAt_id' κ).const_mul
    (10 * B * κ₀))).add_const (A + 2 * B * (κ₀ ^ 2 + z))).congr_deriv (by simp; ring)

private lemma rad_pos {z : ℝ} (hz : 0 < z) (κ₀ κ : ℝ) : 0 < (κ - κ₀) ^ 2 + z := by positivity
private lemma rad_ne_zero {z : ℝ} (hz : 0 < z) (κ₀ κ : ℝ) : (κ - κ₀) ^ 2 + z ≠ 0 :=
  (rad_pos hz κ₀ κ).ne'
private lemma rad_den_pos {D z : ℝ} (hD : 0 < D) (hz : 0 < z) (κ₀ r : ℝ) :
    0 < D * Real.sqrt ((r - κ₀) ^ 2 + z) := mul_pos hD (Real.sqrt_pos.mpr (rad_pos hz κ₀ r))
private lemma hasDerivAt_rad (z κ₀ κ : ℝ) :
    HasDerivAt (fun x ↦ (x - κ₀) ^ 2 + z) (2 * (κ - κ₀)) κ :=
  ((((hasDerivAt_id' κ).sub_const κ₀).fun_pow' 2).add_const z).congr_deriv
    (by simp [Finset.sum_range_succ]; ring)
private lemma hasDerivAt_sqrt_rad {z : ℝ} (hz : 0 < z) (κ₀ κ : ℝ) :
    HasDerivAt (fun x ↦ Real.sqrt ((x - κ₀) ^ 2 + z))
      ((κ - κ₀) / Real.sqrt ((κ - κ₀) ^ 2 + z)) κ :=
  ((Real.hasDerivAt_sqrt (rad_ne_zero hz κ₀ κ)).comp κ (hasDerivAt_rad z κ₀ κ)).congr_deriv
    (by ring)

/-- Smoothness (`C^∞`) of the unified energy family `energyModel` on `ℝ` whenever `0 < z`. -/
theorem energyModel_contDiff (A B D z κ₀ : ℝ) (hz : 0 < z) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (energyModel A B D z κ₀) := by
  rw [show energyModel A B D z κ₀ = _ from funext (energyModel_def A B D z κ₀)]
  exact (ContDiff.div_const (ContDiff.sqrt (((contDiff_id.sub contDiff_const).pow 2).add
    contDiff_const) (rad_ne_zero hz κ₀)) D).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
theorem dimensionlessEnergy_contDiff (ω σphSq : ℝ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (κ₀ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun κ ↦ dimensionlessEnergy ω σphSq m n κ κ₀) := by
  rw [show (fun κ ↦ dimensionlessEnergy ω σphSq m n κ κ₀) = _ from
    funext fun κ ↦ dimensionlessEnergy_eq_energyModel ω σphSq m n κ κ₀]
  exact energyModel_contDiff _ _ _ _ _ (sq_pos_of_pos (besselZero_pos hm))
theorem repairedDimensionlessEnergy_contDiff (ω σphSq : ℝ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (κ₀ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun κ ↦ repairedDimensionlessEnergy ω σphSq m n κ κ₀) := by
  rw [show (fun κ ↦ repairedDimensionlessEnergy ω σphSq m n κ κ₀) = _ from
    funext fun κ ↦ repairedDimensionlessEnergy_eq_energyModel ω σphSq m n κ κ₀]
  exact energyModel_contDiff _ _ _ _ _ (sq_pos_of_pos (besselZero_pos hm))

/-- Exact first derivative of `energyModel` as the stationary cubic divided by
`D * √((κ - κ₀)² + z)`. -/
theorem hasDerivAt_energyModel {A B D z κ₀ : ℝ} (hz : 0 < z) (κ : ℝ) :
    HasDerivAt (energyModel A B D z κ₀)
      ((stationaryCubic A B z κ₀).toPoly.eval κ / (D * Real.sqrt ((κ - κ₀) ^ 2 + z))) κ := by
  rw [show energyModel A B D z κ₀ = fun x ↦ (Real.sqrt ((x - κ₀) ^ 2 + z) * (A + B * x ^ 2)) / D
    from funext fun x ↦ by rw [energyModel_def, div_mul_eq_mul_div]]
  have hs := rad_pos hz κ₀ κ; have hsr := Real.sqrt_pos.mpr hs
  have hq : HasDerivAt (fun x ↦ A + B * x ^ 2) (2 * B * κ) κ :=
    (((hasDerivAt_pow 2 κ).const_mul B).const_add A).congr_deriv (by simp; ring)
  refine (((hasDerivAt_sqrt_rad hz κ₀ κ).mul hq).div_const D).congr_deriv ?_
  rw [stationaryCubic_eval]; field_simp [hsr.ne']; rw [Real.sq_sqrt hs.le]; ring
theorem deriv_energyModel {A B D z κ₀ : ℝ} (hz : 0 < z) (κ : ℝ) :
    deriv (energyModel A B D z κ₀) κ =
      (stationaryCubic A B z κ₀).toPoly.eval κ / (D * Real.sqrt ((κ - κ₀) ^ 2 + z)) :=
  (hasDerivAt_energyModel hz κ).deriv
theorem deriv_energyModel_eq_zero_iff {A B D z κ₀ : ℝ} (hz : 0 < z) (hD : D ≠ 0) (κ : ℝ) :
    deriv (energyModel A B D z κ₀) κ = 0 ↔ (stationaryCubic A B z κ₀).toPoly.eval κ = 0 := by
  rw [deriv_energyModel hz κ, div_eq_zero_iff]
  simp [mul_ne_zero hD (Real.sqrt_pos.mpr (rad_pos hz κ₀ κ)).ne']

/-- Closed-form second derivative `∂²(energyModel)/∂κ²` at every `κ : ℝ` when `0 < z`. -/
theorem secondDeriv_energyModel_eq {A B D z κ₀ : ℝ} (hz : 0 < z) (κ : ℝ) :
    iteratedDeriv 2 (energyModel A B D z κ₀) κ =
      (stationaryCubicDeriv A B z κ₀ κ * ((κ - κ₀) ^ 2 + z) -
        (stationaryCubic A B z κ₀).toPoly.eval κ * (κ - κ₀)) /
        (D * ((κ - κ₀) ^ 2 + z) * Real.sqrt ((κ - κ₀) ^ 2 + z)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (energyModel A B D z κ₀) = _ from
    funext (deriv_energyModel hz)]
  rcases eq_or_ne D 0 with rfl | hD; · simp
  have hs := rad_pos hz κ₀ κ; have hsr := Real.sqrt_pos.mpr hs
  rw [((hasDerivAt_eval_stationaryCubic A B z κ₀ κ).fun_div
    ((hasDerivAt_sqrt_rad hz κ₀ κ).const_mul D) (mul_ne_zero hD hsr.ne')).deriv]
  field_simp [hD, hsr.ne', hs.ne']; rw [Real.sq_sqrt hs.le]

/-- Simplified second derivative formula at any stationary point `κ` of `energyModel`
(`\label{M_def}`). -/
theorem secondDeriv_energyModel_at_stationary {A B D z κ₀ κ : ℝ} (hz : 0 < z)
    (hκ : (stationaryCubic A B z κ₀).toPoly.eval κ = 0) :
    iteratedDeriv 2 (energyModel A B D z κ₀) κ =
      stationaryCubicDeriv A B z κ₀ κ / (D * Real.sqrt ((κ - κ₀) ^ 2 + z)) := by
  rw [secondDeriv_energyModel_eq hz κ, hκ, zero_mul, sub_zero]
  rcases eq_or_ne D 0 with rfl | hD; · simp
  field_simp [hD, rad_ne_zero hz κ₀ κ, (Real.sqrt_pos.mpr (rad_pos hz κ₀ κ)).ne']

/-- Exact third derivative formula at any degenerate stationary (inflection) point where both
`stationaryCubic` and `stationaryCubicDeriv` vanish. -/
theorem thirdDeriv_energyModel_at_inflection {A B D z κ₀ κ : ℝ} (hz : 0 < z)
    (hκ : (stationaryCubic A B z κ₀).toPoly.eval κ = 0)
    (hκ' : stationaryCubicDeriv A B z κ₀ κ = 0) :
    iteratedDeriv 3 (energyModel A B D z κ₀) κ =
      (18 * B * κ - 10 * B * κ₀) / (D * Real.sqrt ((κ - κ₀) ^ 2 + z)) := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (energyModel A B D z κ₀) = _ from
    funext (secondDeriv_energyModel_eq hz)]
  rcases eq_or_ne D 0 with rfl | hD; · simp
  have hs := rad_pos hz κ₀ κ; have hsr := Real.sqrt_pos.mpr hs; have hrad := hasDerivAt_rad z κ₀ κ
  have hlin : HasDerivAt (fun x ↦ x - κ₀) 1 κ := by simpa using (hasDerivAt_id' κ).sub_const κ₀
  have hnum := ((hasDerivAt_stationaryCubicDeriv A B z κ₀ κ).fun_mul hrad).fun_sub
    ((hasDerivAt_eval_stationaryCubic A B z κ₀ κ).fun_mul hlin)
  have hden := (hrad.const_mul D).fun_mul (hasDerivAt_sqrt_rad hz κ₀ κ)
  rw [(hnum.fun_div hden (mul_ne_zero (mul_ne_zero hD hs.ne') hsr.ne')).deriv, hκ, hκ']
  simp only [zero_mul, sub_zero, add_zero, mul_one]; field_simp [hD, hs.ne', hsr.ne']

private lemma effectiveMassInv_pipe (P : PipeMedium) (g : ℝ → ℝ) (p : ℝ) :
    effectiveMassInv (fun q ↦ P.quantumEnergyScale * g (P.dimlessMomentum q)) p =
      (P.quantumEnergyScale / P.momentumScale ^ 2) * iteratedDeriv 2 g (P.dimlessMomentum p) := by
  rw [show (fun q ↦ P.quantumEnergyScale * g (P.dimlessMomentum q)) =
      fun q ↦ P.quantumEnergyScale * g (P.momentumScale⁻¹ * q) from
      funext fun q ↦ by rw [PipeMedium.dimlessMomentum_def, div_eq_inv_mul],
    effectiveMassInv_def, iteratedDeriv_const_mul_field,
    congr_fun (TauCeti.iteratedDeriv_comp_mul_left 2 P.momentumScale⁻¹ g) p, smul_eq_mul,
    PipeMedium.dimlessMomentum_def P p, div_eq_inv_mul p P.momentumScale]
  ring

/-- Scaling relation between physical `effectiveMassInv` of `trueEnergy` and the second
derivative of `dimensionlessEnergy` (`\label{M_def}`). -/
theorem effectiveMassInv_trueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    effectiveMassInv (fun q ↦ trueEnergy P m n q p₀) p =
      (P.quantumEnergyScale / P.momentumScale ^ 2) * iteratedDeriv 2
        (fun κ ↦ dimensionlessEnergy P.ω P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀))
        (P.dimlessMomentum p) := by
  rw [show (fun q ↦ trueEnergy P m n q p₀) = _ from funext fun q ↦ trueEnergy_def P m n q p₀]
  exact effectiveMassInv_pipe P
    (fun κ ↦ dimensionlessEnergy P.ω P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) p

/-- Repaired scaling relation between physical `effectiveMassInv` of `repairedTrueEnergy` and the
second derivative of `repairedDimensionlessEnergy`. -/
theorem effectiveMassInv_repairedTrueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    effectiveMassInv (fun q ↦ repairedTrueEnergy P m n q p₀) p =
      (P.quantumEnergyScale / P.momentumScale ^ 2) * iteratedDeriv 2
        (fun κ ↦ repairedDimensionlessEnergy P.ω P.oscillatorCouplingSq m n κ
          (P.dimlessMomentum p₀))
        (P.dimlessMomentum p) := by
  rw [show (fun q ↦ repairedTrueEnergy P m n q p₀) = _ from
    funext fun q ↦ repairedTrueEnergy_def P m n q p₀]
  exact effectiveMassInv_pipe P (fun κ ↦
    repairedDimensionlessEnergy P.ω P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) p

/-! ### Cardano Discriminant Bridge and Root Positivity -/

/-- Cardano depressed-cubic discriminant `(q / 2)² + (p / 3)³ = -P.discr / (108 a⁴)`. -/
def cardanoDiscr (P : Cubic ℝ) : ℝ := -P.discr / (108 * P.a ^ 4)

theorem cardanoDiscr_def (P : Cubic ℝ) : cardanoDiscr P = -P.discr / (108 * P.a ^ 4) := by rfl
theorem cardanoDiscr_eq_depressed {P : Cubic ℝ} (ha : P.a ≠ 0) :
    cardanoDiscr P = (P.deltaOne / (54 * P.a ^ 3)) ^ 2 + (-P.deltaZero / (9 * P.a ^ 2)) ^ 3 := by
  have hid : P.discr = (4 * P.deltaZero ^ 3 - P.deltaOne ^ 2) / (27 * P.a ^ 2) := by
    field_simp [ha]; linarith [Cubic.twentySeven_mul_sq_mul_discr P]
  rw [cardanoDiscr_def, hid]; field_simp [ha]; ring
theorem cardanoDiscr_neg_iff {P : Cubic ℝ} (ha : P.a ≠ 0) : cardanoDiscr P < 0 ↔ 0 < P.discr := by
  rw [cardanoDiscr_def, div_lt_iff₀ (by positivity : 0 < 108 * P.a ^ 4), zero_mul]
  exact neg_lt_zero
theorem cardanoDiscr_pos_iff {P : Cubic ℝ} (ha : P.a ≠ 0) : 0 < cardanoDiscr P ↔ P.discr < 0 := by
  rw [cardanoDiscr_def, lt_div_iff₀ (by positivity : 0 < 108 * P.a ^ 4), zero_mul]; exact neg_pos
theorem cardanoDiscr_eq_zero_iff {P : Cubic ℝ} (ha : P.a ≠ 0) :
    cardanoDiscr P = 0 ↔ P.discr = 0 := by
  rw [cardanoDiscr_def, div_eq_zero_iff]; simp [(by positivity : 108 * P.a ^ 4 ≠ 0)]

/-- Strict negativity of `stationaryCubic` on `(-∞, 0]` when `0 < A, B, κ₀` and `0 ≤ z`. -/
theorem stationaryCubic_eval_neg_of_nonpos {A B z κ₀ κ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hz : 0 ≤ z) (hκ₀ : 0 < κ₀) (hκ : κ ≤ 0) :
    (stationaryCubic A B z κ₀).toPoly.eval κ < 0 := by
  rw [stationaryCubic_eval]
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3 * B)
    (Odd.pow_nonpos (by decide : Odd 3) hκ)
  have h3 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ A + 2 * B * (κ₀ ^ 2 + z)) hκ
  linarith [mul_pos hA hκ₀, (by positivity : 0 ≤ 5 * B * κ₀ * κ ^ 2)]
theorem stationaryCubic_root_pos {A B z κ₀ κ : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 ≤ z)
    (hκ₀ : 0 < κ₀) (hroot : (stationaryCubic A B z κ₀).toPoly.eval κ = 0) : 0 < κ := by
  by_contra hle; exact (stationaryCubic_eval_neg_of_nonpos hA hB hz hκ₀ (not_lt.mp hle)).ne hroot

/-! ### Three-Root Regime (`0 < P.discr`) and Effective Mass Signs -/

theorem stationaryCubic_roots_lt {A B z κ₀ : ℝ} (hB : 0 < B)
    (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    (stationaryCubic A B z κ₀).realRoot1 < (stationaryCubic A B z κ₀).realRoot2 ∧
      (stationaryCubic A B z κ₀).realRoot2 < (stationaryCubic A B z κ₀).realRoot3 :=
  ⟨Cubic.realRoot1_lt_realRoot2_of_discr_pos (by simp; linarith) hdisc,
    Cubic.realRoot2_lt_realRoot3_of_discr_pos (by simp; linarith) hdisc⟩
theorem stationaryCubic_realRoot1_pos {A B z κ₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 ≤ z)
    (hκ₀ : 0 < κ₀) (hdisc : 0 ≤ (stationaryCubic A B z κ₀).discr)
    (hΔ₀ : 0 < (stationaryCubic A B z κ₀).deltaZero) :
    0 < (stationaryCubic A B z κ₀).realRoot1 :=
  stationaryCubic_root_pos hA hB hz hκ₀
    (Cubic.eval_toPoly_realRoot1 (by simp; linarith) hdisc hΔ₀)
theorem deriv_energyModel_eq_zero_iff_mem_realRoots {A B D z κ₀ : ℝ} (hB : 0 < B) (hz : 0 < z)
    (hD : D ≠ 0) (hdisc : 0 ≤ (stationaryCubic A B z κ₀).discr)
    (hΔ₀ : 0 < (stationaryCubic A B z κ₀).deltaZero) (κ : ℝ) :
    deriv (energyModel A B D z κ₀) κ = 0 ↔
      κ = (stationaryCubic A B z κ₀).realRoot1 ∨
        κ = (stationaryCubic A B z κ₀).realRoot2 ∨
          κ = (stationaryCubic A B z κ₀).realRoot3 := by
  rw [deriv_energyModel_eq_zero_iff hz hD κ]
  exact Cubic.eval_toPoly_eq_zero_iff (by simp; linarith) hdisc hΔ₀
theorem stationarySet_eq_triple {A B D z κ₀ : ℝ} (hB : 0 < B) (hz : 0 < z) (hD : D ≠ 0)
    (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    {κ : ℝ | deriv (energyModel A B D z κ₀) κ = 0} =
      {(stationaryCubic A B z κ₀).realRoot1, (stationaryCubic A B z κ₀).realRoot2,
        (stationaryCubic A B z κ₀).realRoot3} := by
  ext κ; simpa [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
    deriv_energyModel_eq_zero_iff_mem_realRoots hB hz hD hdisc.le
      (Cubic.deltaZero_pos_of_discr_pos (by simp; linarith) hdisc) κ

private lemma stationaryCubic_sum_realRoots {A B z κ₀ : ℝ} (hB : 0 < B) :
    3 * B * ((stationaryCubic A B z κ₀).realRoot1 + (stationaryCubic A B z κ₀).realRoot2 +
      (stationaryCubic A B z κ₀).realRoot3) = 5 * B * κ₀ := by
  have ha : 0 < (stationaryCubic A B z κ₀).a := by simp; linarith
  have h := Cubic.sum_realRoots ha
  rw [stationaryCubic_a, stationaryCubic_b, eq_div_iff (by positivity : (3 * B : ℝ) ≠ 0)] at h
  linarith
private lemma stationaryCubicDeriv_at_roots {A B z κ₀ : ℝ} (hB : 0 < B)
    (hΔ₀ : 0 < (stationaryCubic A B z κ₀).deltaZero) :
    let P := stationaryCubic A B z κ₀
    stationaryCubicDeriv A B z κ₀ P.realRoot1 =
        3 * B * ((P.realRoot1 - P.realRoot2) * (P.realRoot1 - P.realRoot3)) ∧
      stationaryCubicDeriv A B z κ₀ P.realRoot2 =
        3 * B * ((P.realRoot2 - P.realRoot1) * (P.realRoot2 - P.realRoot3)) ∧
      stationaryCubicDeriv A B z κ₀ P.realRoot3 =
        3 * B * ((P.realRoot3 - P.realRoot1) * (P.realRoot3 - P.realRoot2)) := by
  have ha : 0 < (stationaryCubic A B z κ₀).a := by simp; linarith
  have hsum := stationaryCubic_sum_realRoots (A := A) (z := z) (κ₀ := κ₀) hB
  have hmul := Cubic.mul_add_mul_realRoots ha hΔ₀
  rw [stationaryCubic_a, stationaryCubic_c, eq_div_iff (by positivity : (3 * B : ℝ) ≠ 0)] at hmul
  have hfac : ∀ κ : ℝ, stationaryCubicDeriv A B z κ₀ κ = 3 * B *
      ((κ - (stationaryCubic A B z κ₀).realRoot2) * (κ - (stationaryCubic A B z κ₀).realRoot3) +
        (κ - (stationaryCubic A B z κ₀).realRoot1) * (κ - (stationaryCubic A B z κ₀).realRoot3) +
        (κ - (stationaryCubic A B z κ₀).realRoot1) *
          (κ - (stationaryCubic A B z κ₀).realRoot2)) :=
    fun κ ↦ by rw [stationaryCubicDeriv_def]; linear_combination 2 * κ * hsum - hmul
  refine ⟨?_, ?_, ?_⟩ <;> rw [hfac] <;> ring
private lemma secondDeriv_energyModel_realRoots_signs {A B D z κ₀ : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hz : 0 < z) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    0 < iteratedDeriv 2 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot1 ∧
      iteratedDeriv 2 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot2 < 0 ∧
      0 < iteratedDeriv 2 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot3 := by
  have ha : 0 < (stationaryCubic A B z κ₀).a := by simp; linarith
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc
  obtain ⟨h12, h23⟩ := stationaryCubic_roots_lt hB hdisc
  obtain ⟨hd1, hd2, hd3⟩ := stationaryCubicDeriv_at_roots hB hΔ₀
  rw [secondDeriv_energyModel_at_stationary hz (Cubic.eval_toPoly_realRoot1 ha hdisc.le hΔ₀),
    secondDeriv_energyModel_at_stationary hz (Cubic.eval_toPoly_realRoot2 ha hdisc.le hΔ₀),
    secondDeriv_energyModel_at_stationary hz (Cubic.eval_toPoly_realRoot3 ha hdisc.le hΔ₀),
    hd1, hd2, hd3]
  refine ⟨div_pos (mul_pos (by positivity) (mul_pos_of_neg_of_neg (sub_neg.mpr h12)
      (sub_neg.mpr (h12.trans h23)))) (rad_den_pos hD hz _ _),
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (sub_pos.mpr h12) (sub_neg.mpr h23))) (rad_den_pos hD hz _ _),
    div_pos (mul_pos (by positivity) (mul_pos (sub_pos.mpr (h12.trans h23)) (sub_pos.mpr h23)))
      (rad_den_pos hD hz _ _)⟩

/-- Positive inverse effective mass `M_eff⁻¹ > 0` at `realRoot1` (`F_main` local minimum). -/
theorem secondDeriv_energyModel_realRoot1_pos {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hz : 0 < z) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    0 < iteratedDeriv 2 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot1 :=
  (secondDeriv_energyModel_realRoots_signs hB hD hz hdisc).1
/-- Negative inverse effective mass `M_eff⁻¹ < 0` at `realRoot2` (`F_2`, `\label{M_def}`). -/
theorem secondDeriv_energyModel_realRoot2_neg {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hz : 0 < z) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    iteratedDeriv 2 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot2 < 0 :=
  (secondDeriv_energyModel_realRoots_signs hB hD hz hdisc).2.1
/-- Positive inverse effective mass `M_eff⁻¹ > 0` at `realRoot3` (`F_1` local minimum). -/
theorem secondDeriv_energyModel_realRoot3_pos {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hz : 0 < z) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    0 < iteratedDeriv 2 (energyModel A B D z κ₀) (stationaryCubic A B z κ₀).realRoot3 :=
  (secondDeriv_energyModel_realRoots_signs hB hD hz hdisc).2.2

/-! ### One-Root Regime (`P.discr < 0`) -/

private lemma cubic_factor_at_root (P : Cubic ℝ) {r : ℝ} (hr : P.toPoly.eval r = 0) (x : ℝ) :
    P.toPoly.eval x =
      (x - r) * (P.a * x ^ 2 + (P.b + P.a * r) * x + (P.c + P.a * r ^ 2 + P.b * r)) := by
  rw [Cubic.eval_toPoly] at hr ⊢; linear_combination hr
theorem cubic_discr_eq_quadratic_mul (P : Cubic ℝ) {r : ℝ} (hr : P.toPoly.eval r = 0) :
    let u := P.b + P.a * r; let v := P.c + P.a * r ^ 2 + P.b * r
    P.discr = (P.a * r ^ 2 + u * r + v) ^ 2 * (u ^ 2 - 4 * P.a * v) := by
  intro u v; rw [Cubic.eval_toPoly] at hr
  have hd : P.d = -(P.a * r ^ 3 + P.b * r ^ 2 + P.c * r) := by linarith
  rw [Cubic.discr_mk, hd]; dsimp only [u, v]; ring
private lemma quadratic_pos_of_cubic_discr_neg {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr < 0)
    {r : ℝ} (hr : P.toPoly.eval r = 0) (y : ℝ) :
    0 < P.a * y ^ 2 + (P.b + P.a * r) * y + (P.c + P.a * r ^ 2 + P.b * r) := by
  have hdisc_eq := cubic_discr_eq_quadratic_mul P hr
  set u := P.b + P.a * r; set v := P.c + P.a * r ^ 2 + P.b * r
  have hq_neg : u ^ 2 - 4 * P.a * v < 0 := by
    by_contra hge
    linarith [mul_nonneg (sq_nonneg (P.a * r ^ 2 + u * r + v)) (not_lt.mp hge), hdisc_eq]
  nlinarith [sq_nonneg (2 * P.a * y + u),
    show 4 * P.a * (P.a * y ^ 2 + u * y + v) = (2 * P.a * y + u) ^ 2 - (u ^ 2 - 4 * P.a * v)
      by ring]

/-- Existence and uniqueness of the real root of a cubic `P : Cubic ℝ` with `0 < P.a` and
`P.discr < 0`. -/
theorem existsUnique_root_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr < 0) :
    ∃! r : ℝ, P.toPoly.eval r = 0 := by
  have hcont : Continuous (fun x : ℝ ↦ P.toPoly.eval x) := by
    simp only [Cubic.eval_toPoly]; fun_prop
  set M : ℝ := 1 + (|P.b| + |P.c| + |P.d|) / P.a
  have h1M : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM_pos : 0 < M := one_pos.trans_le h1M
  have hlead : |P.b| + |P.c| + |P.d| < P.a * M := by dsimp [M]; field_simp [ha.ne']; linarith
  have hdom : |P.b| * M ^ 2 + |P.c| * M + |P.d| < P.a * M ^ 3 := by
    have hrem : |P.b| * M ^ 2 + |P.c| * M + |P.d| ≤ (|P.b| + |P.c| + |P.d|) * M ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show M ≤ M ^ 2 by nlinarith) (abs_nonneg P.c),
        mul_le_mul_of_nonneg_left (show 1 ≤ M ^ 2 by nlinarith) (abs_nonneg P.d)]
    nlinarith [sq_pos_of_pos hM_pos]
  have hpos_M : 0 < P.toPoly.eval M := by
    rw [Cubic.eval_toPoly]; nlinarith [neg_abs_le P.b, neg_abs_le P.c, neg_abs_le P.d]
  have hneg_M : P.toPoly.eval (-M) < 0 := by
    rw [Cubic.eval_toPoly]
    nlinarith [le_abs_self P.b, neg_le_abs P.c, le_abs_self P.d,
      show P.a * (-M) ^ 3 = -(P.a * M ^ 3) by ring]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hcont.continuousOn
    ⟨hneg_M.le, hpos_M.le⟩
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  have hq := quadratic_pos_of_cubic_discr_neg ha hdisc hr y
  have hfac := cubic_factor_at_root P hr y; rw [hy] at hfac
  exact (mul_eq_zero.mp hfac.symm).elim sub_eq_zero.mp fun hqz ↦ by linarith

/-- Strict positivity of `P.toPoly.derivative.eval r` at the unique root `r` when `0 < P.a` and
`P.discr < 0`. -/
theorem eval_derivative_pos_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr < 0)
    {r : ℝ} (hr : P.toPoly.eval r = 0) : 0 < P.toPoly.derivative.eval r := by
  have hq := quadratic_pos_of_cubic_discr_neg ha hdisc hr r
  rwa [show P.toPoly.derivative.eval r =
      P.a * r ^ 2 + (P.b + P.a * r) * r + (P.c + P.a * r ^ 2 + P.b * r) by
    rw [Cubic.toPoly]; simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X, zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero,
      eval_one]; ring]
theorem existsUnique_stationaryPoint_of_discr_neg {A B D z κ₀ : ℝ} (hB : 0 < B) (hz : 0 < z)
    (hD : D ≠ 0) (hdisc : (stationaryCubic A B z κ₀).discr < 0) :
    ∃! κ : ℝ, deriv (energyModel A B D z κ₀) κ = 0 := by
  simp_rw [deriv_energyModel_eq_zero_iff hz hD]
  exact existsUnique_root_of_discr_neg (by simp; linarith) hdisc
theorem stationaryPoint_pos_and_secondDeriv_pos_of_discr_neg {A B D z κ₀ κ : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hD : 0 < D) (hz : 0 < z) (hκ₀ : 0 < κ₀)
    (hdisc : (stationaryCubic A B z κ₀).discr < 0)
    (hstat : deriv (energyModel A B D z κ₀) κ = 0) :
    0 < κ ∧ 0 < iteratedDeriv 2 (energyModel A B D z κ₀) κ := by
  have hroot := (deriv_energyModel_eq_zero_iff hz hD.ne' κ).mp hstat
  have hd_pos : 0 < stationaryCubicDeriv A B z κ₀ κ := by
    rw [stationaryCubicDeriv_eq_eval_derivative]
    exact eval_derivative_pos_of_discr_neg (by simp; linarith) hdisc hroot
  rw [secondDeriv_energyModel_at_stationary hz hroot]
  exact ⟨stationaryCubic_root_pos hA hB hz.le hκ₀ hroot, div_pos hd_pos (rad_den_pos hD hz _ _)⟩

/-! ### Bifurcation / Inflection Point (`P.discr = 0`) and Critical Thresholds -/

/-- Upper double-root bifurcation (`P.discr = 0`, `0 < P.deltaOne`): `r₁ < r₂ = r₃`, with
`M_eff⁻¹(r₁) > 0`, `M_eff⁻¹(r₂) = 0`, and `∂³ℰ/∂κ³(r₂) > 0`. -/
theorem inflection_upper_of_discr_eq_zero_of_deltaOne_pos {A B D z κ₀ : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hz : 0 < z) (hdisc : (stationaryCubic A B z κ₀).discr = 0)
    (hΔ₁ : 0 < (stationaryCubic A B z κ₀).deltaOne) :
    let P := stationaryCubic A B z κ₀
    P.realRoot1 < P.realRoot2 ∧ P.realRoot2 = P.realRoot3 ∧
      0 < iteratedDeriv 2 (energyModel A B D z κ₀) P.realRoot1 ∧
      iteratedDeriv 2 (energyModel A B D z κ₀) P.realRoot2 = 0 ∧
      0 < iteratedDeriv 3 (energyModel A B D z κ₀) P.realRoot2 := by
  set P := stationaryCubic A B z κ₀; have ha : 0 < P.a := by simp [P]; linarith
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne'
  obtain ⟨h12, h23⟩ := Cubic.realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos ha hdisc hΔ₁
  have hr1 := Cubic.eval_toPoly_realRoot1 ha hdisc.ge hΔ₀
  have hr2 := Cubic.eval_toPoly_realRoot2 ha hdisc.ge hΔ₀
  have hd1 : 0 < stationaryCubicDeriv A B z κ₀ P.realRoot1 := by
    rw [(stationaryCubicDeriv_at_roots hB hΔ₀).1, ← h23, ← sq]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h12.ne))
  have hd2 : stationaryCubicDeriv A B z κ₀ P.realRoot2 = 0 := by
    rw [(stationaryCubicDeriv_at_roots hB hΔ₀).2.1, ← h23]; ring
  have hsum := stationaryCubic_sum_realRoots (A := A) (z := z) (κ₀ := κ₀) hB
  have hthird : 0 < 18 * B * P.realRoot2 - 10 * B * κ₀ := by
    dsimp [P] at h23 ⊢; rw [h23] at hsum; nlinarith
  exact ⟨h12, h23,
    by rw [secondDeriv_energyModel_at_stationary hz hr1]
       exact div_pos hd1 (rad_den_pos hD hz _ _),
    by rw [secondDeriv_energyModel_at_stationary hz hr2, hd2, zero_div],
    by rw [thirdDeriv_energyModel_at_inflection hz hr2 hd2]
       exact div_pos hthird (rad_den_pos hD hz _ _)⟩

/-- Lower double-root bifurcation (`P.discr = 0`, `P.deltaOne < 0`): `r₁ = r₂ < r₃`, with
`M_eff⁻¹(r₂) = 0`, `∂³ℰ/∂κ³(r₂) < 0`, and `M_eff⁻¹(r₃) > 0`. -/
theorem inflection_lower_of_discr_eq_zero_of_deltaOne_neg {A B D z κ₀ : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hz : 0 < z) (hdisc : (stationaryCubic A B z κ₀).discr = 0)
    (hΔ₁ : (stationaryCubic A B z κ₀).deltaOne < 0) :
    let P := stationaryCubic A B z κ₀
    P.realRoot1 = P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      iteratedDeriv 2 (energyModel A B D z κ₀) P.realRoot2 = 0 ∧
      iteratedDeriv 3 (energyModel A B D z κ₀) P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 (energyModel A B D z κ₀) P.realRoot3 := by
  set P := stationaryCubic A B z κ₀; have ha : 0 < P.a := by simp [P]; linarith
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_eq_zero_of_deltaOne_ne_zero hdisc hΔ₁.ne
  obtain ⟨h12, h23⟩ := Cubic.realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg ha hdisc hΔ₁
  have hr2 := Cubic.eval_toPoly_realRoot2 ha hdisc.ge hΔ₀
  have hr3 := Cubic.eval_toPoly_realRoot3 ha hdisc.ge hΔ₀
  have hd2 : stationaryCubicDeriv A B z κ₀ P.realRoot2 = 0 := by
    rw [(stationaryCubicDeriv_at_roots hB hΔ₀).2.1, ← h12]; ring
  have hd3 : 0 < stationaryCubicDeriv A B z κ₀ P.realRoot3 := by
    rw [(stationaryCubicDeriv_at_roots hB hΔ₀).2.2, h12, ← sq]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h23.ne'))
  have hsum := stationaryCubic_sum_realRoots (A := A) (z := z) (κ₀ := κ₀) hB
  have hthird : 18 * B * P.realRoot2 - 10 * B * κ₀ < 0 := by dsimp [P] at h12 h23 ⊢; nlinarith
  exact ⟨h12, h23,
    by rw [secondDeriv_energyModel_at_stationary hz hr2, hd2, zero_div],
    by rw [thirdDeriv_energyModel_at_inflection hz hr2 hd2]
       exact div_neg_of_neg_of_pos hthird (rad_den_pos hD hz _ _),
    by rw [secondDeriv_energyModel_at_stationary hz hr3]
       exact div_pos hd3 (rad_den_pos hD hz _ _)⟩

/-- Exact triple-root characterization (`deltaZero = 0 ∧ deltaOne = 0`): occurs if and only if
`κ₀² = 243 / 32 * z` and `A = 125 / 32 * B * z`, with coalesced root `κ_c = 5 / 9 * κ₀`. -/
theorem stationaryCubic_tripleRoot_iff {A B z κ₀ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hz : 0 < z) :
    ((stationaryCubic A B z κ₀).deltaZero = 0 ∧ (stationaryCubic A B z κ₀).deltaOne = 0) ↔
      κ₀ ^ 2 = 243 / 32 * z ∧ A = 125 / 32 * B * z := by
  rw [stationaryCubic_deltaZero, stationaryCubic_deltaOne]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨hκsq, hA_eq⟩ ↦ ⟨by rw [hκsq, hA_eq]; ring,
    by rw [hA_eq]; linear_combination 2 * B ^ 2 * κ₀ * (10 * B * hκsq)⟩⟩
  have h0' : 7 * B * κ₀ ^ 2 - 9 * A - 18 * B * z = 0 := (mul_eq_zero.mp h0).resolve_left hB.ne'
  have hκ₀_ne : κ₀ ≠ 0 := fun hzero ↦ by rw [hzero] at h0'; nlinarith
  have h1' : 10 * B * κ₀ ^ 2 - 54 * A + 135 * B * z = 0 :=
    (mul_eq_zero.mp h1).resolve_left (by positivity : 2 * B ^ 2 * κ₀ ≠ 0)
  have hκsq : κ₀ ^ 2 = 243 / 32 * z := by
    have := (mul_eq_zero.mp (by linear_combination 6 * h0' - h1' :
      B * (32 * κ₀ ^ 2 - 243 * z) = 0)).resolve_left hB.ne'
    linarith
  exact ⟨hκsq, by rw [hκsq] at h0'; linarith⟩
theorem stationaryCubic_tripleRoot_eval {A B z κ₀ : ℝ} (hκsq : κ₀ ^ 2 = 243 / 32 * z)
    (hA_eq : A = 125 / 32 * B * z) (κ : ℝ) :
    (stationaryCubic A B z κ₀).toPoly.eval κ = 3 * B * (κ - 5 / 9 * κ₀) ^ 3 := by
  have hz_eq : z = 32 / 243 * κ₀ ^ 2 := by linarith
  rw [stationaryCubic_eval, hA_eq, hz_eq]; ring
theorem stationaryCubic_tripleRoot_realRoots {A B z κ₀ : ℝ} (hB : 0 < B)
    (hκsq : κ₀ ^ 2 = 243 / 32 * z) (hA_eq : A = 125 / 32 * B * z) :
    let P := stationaryCubic A B z κ₀
    P.realRoot1 = 5 / 9 * κ₀ ∧ P.realRoot2 = 5 / 9 * κ₀ ∧ P.realRoot3 = 5 / 9 * κ₀ := by
  intro P; have hΔ₀ : P.deltaZero = 0 := by rw [stationaryCubic_deltaZero, hκsq, hA_eq]; ring
  rw [Cubic.realRoot1_def, Cubic.realRoot2_def, Cubic.realRoot3_def, hΔ₀, Real.sqrt_zero]
  simp only [P, stationaryCubic_a, stationaryCubic_b]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hB.ne'] <;> ring

private lemma stationaryCubic_discr_expansion (A B z κ₀ : ℝ) :
    (stationaryCubic A B z κ₀).discr = 4 * B ^ 4 * κ₀ ^ 6 + (-4 * B ^ 3 * A - 88 * B ^ 4 * z) *
        κ₀ ^ 4 + B ^ 2 * (-20 * A ^ 2 + 352 * A * B * z - 188 * B ^ 2 * z ^ 2) * κ₀ ^ 2 -
      12 * B * (A + 2 * B * z) ^ 3 := by
  rw [stationaryCubic_def, Cubic.discr_mk]; ring
private lemma continuous_discr_stationaryCubic (A B z : ℝ) :
    Continuous (fun κ₀ ↦ (stationaryCubic A B z κ₀).discr) := by
  rw [show (fun κ₀ ↦ (stationaryCubic A B z κ₀).discr) = _ from
    funext (stationaryCubic_discr_expansion A B z)]
  fun_prop
private lemma ivt_Ioo_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by rw [← h] at hfx; linarith,
    lt_of_le_of_ne hx.2 fun h ↦ by rw [h] at hfx; linarith⟩, hfx⟩

/-- Asymptotic growth `(stationaryCubic A B z κ₀).discr → +∞` as `κ₀ → +∞` for any `0 < B`. -/
theorem tendsto_discr_stationaryCubic_atTop (A B z : ℝ) (hB : 0 < B) :
    Tendsto (fun κ₀ ↦ (stationaryCubic A B z κ₀).discr) atTop atTop := by
  set c₄ := -4 * B ^ 3 * A - 88 * B ^ 4 * z
  set c₂ := B ^ 2 * (-20 * A ^ 2 + 352 * A * B * z - 188 * B ^ 2 * z ^ 2)
  set c₀ := 12 * B * (A + 2 * B * z) ^ 3
  have hcongr : (fun κ₀ ↦ κ₀ ^ 6 *
      (4 * B ^ 4 + c₄ * (κ₀⁻¹) ^ 2 + c₂ * (κ₀⁻¹) ^ 4 - c₀ * (κ₀⁻¹) ^ 6)) =ᶠ[atTop]
      fun κ₀ ↦ (stationaryCubic A B z κ₀).discr := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ₀ hκ₀
    rw [stationaryCubic_discr_expansion]; field_simp [(by linarith : κ₀ ≠ 0)]; ring
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun κ₀ ↦
      4 * B ^ 4 + c₄ * (κ₀⁻¹) ^ 2 + c₂ * (κ₀⁻¹) ^ 4 - c₀ * (κ₀⁻¹) ^ 6) atTop (𝓝 (4 * B ^ 4)) := by
    simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))).add
      (tendsto_const_nhds.mul (hinv.pow 4))).sub (tendsto_const_nhds.mul (hinv.pow 6))
  exact ((tendsto_pow_atTop (by decide : 6 ≠ 0)).atTop_mul_pos (by positivity) hlim).congr' hcongr

/-- Existence of a positive critical momentum-shift threshold `κ₀_c > 0` where `P.discr = 0`
for any `0 < A`, `0 < B`, and `0 ≤ z`. -/
theorem exists_criticalShift_discr_eq_zero {A B z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 ≤ z) :
    ∃ κ₀_c > 0, (stationaryCubic A B z κ₀_c).discr = 0 := by
  have h0 : (stationaryCubic A B z 0).discr < 0 := by
    rw [stationaryCubic_discr_zero_shift]
    nlinarith [pow_pos (by positivity : 0 < A + 2 * B * z) 3]
  obtain ⟨M, hM⟩ :=
    (tendsto_atTop.mp (tendsto_discr_stationaryCubic_atTop A B z hB) 1).exists_forall_of_atTop
  obtain ⟨κ₀_c, hIoo, hzero⟩ := ivt_Ioo_of_neg_pos (one_pos.trans_le (le_max_right M 1)).le
    (continuous_discr_stationaryCubic A B z) h0 (by linarith [hM (max M 1) (le_max_left M 1)])
  exact ⟨κ₀_c, hIoo.1, hzero⟩

/-! ### Velocity-Momentum Relation `v = p₀ M_eff⁻¹(p₀)` -/

/-- Dimensionless branch velocity `κ₀ * ∂²ℰ/∂κ²` corresponding to `v / v_ℏ`
(`\label{p_v_con2}`, `\label{p_v_con3}`). -/
def branchVelocity (A B D z κ₀ κ : ℝ) : ℝ :=
  κ₀ * iteratedDeriv 2 (energyModel A B D z κ₀) κ

theorem branchVelocity_def (A B D z κ₀ κ : ℝ) :
    branchVelocity A B D z κ₀ κ = κ₀ * iteratedDeriv 2 (energyModel A B D z κ₀) κ := by rfl
theorem physicalBranchVelocity_trueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    p₀ * effectiveMassInv (fun q ↦ trueEnergy P m n q p₀) p =
      P.velocityScale * branchVelocity
        (P.ω * ((n : ℝ) + 1 / 2) + P.oscillatorCouplingSq * besselZero m ^ 2)
        P.oscillatorCouplingSq ((1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2)
        (besselZero m ^ 2) (P.dimlessMomentum p₀) (P.dimlessMomentum p) := by
  rw [effectiveMassInv_trueEnergy, show (fun κ ↦ dimensionlessEnergy P.ω P.oscillatorCouplingSq
      m n κ (P.dimlessMomentum p₀)) = _ from funext fun κ ↦ dimensionlessEnergy_eq_energyModel
      P.ω P.oscillatorCouplingSq m n κ _, branchVelocity_def, PipeMedium.velocityScale_def,
    PipeMedium.dimlessMomentum_def]; field_simp [P.momentumScale_pos.ne']
theorem physicalBranchVelocity_repairedTrueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    p₀ * effectiveMassInv (fun q ↦ repairedTrueEnergy P m n q p₀) p =
      P.velocityScale * branchVelocity
        (P.ω * ((n : ℝ) + 1 / 2) + 2 * P.oscillatorCouplingSq * besselZero m ^ 2)
        (2 * P.oscillatorCouplingSq) ((1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) ^ 2)
        (besselZero m ^ 2) (P.dimlessMomentum p₀) (P.dimlessMomentum p) := by
  rw [effectiveMassInv_repairedTrueEnergy, show (fun κ ↦ repairedDimensionlessEnergy P.ω
      P.oscillatorCouplingSq m n κ (P.dimlessMomentum p₀)) = _ from funext fun κ ↦
      repairedDimensionlessEnergy_eq_energyModel P.ω P.oscillatorCouplingSq m n κ _,
    branchVelocity_def, PipeMedium.velocityScale_def, PipeMedium.dimlessMomentum_def]
  field_simp [P.momentumScale_pos.ne']
theorem branchVelocity_realRoot1_pos {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D) (hz : 0 < z)
    (hκ₀ : 0 < κ₀) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    0 < branchVelocity A B D z κ₀ (stationaryCubic A B z κ₀).realRoot1 :=
  mul_pos hκ₀ (secondDeriv_energyModel_realRoot1_pos hB hD hz hdisc)
theorem branchVelocity_realRoot2_neg {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D) (hz : 0 < z)
    (hκ₀ : 0 < κ₀) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    branchVelocity A B D z κ₀ (stationaryCubic A B z κ₀).realRoot2 < 0 :=
  mul_neg_of_pos_of_neg hκ₀ (secondDeriv_energyModel_realRoot2_neg hB hD hz hdisc)
theorem branchVelocity_realRoot3_pos {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D) (hz : 0 < z)
    (hκ₀ : 0 < κ₀) (hdisc : 0 < (stationaryCubic A B z κ₀).discr) :
    0 < branchVelocity A B D z κ₀ (stationaryCubic A B z κ₀).realRoot3 :=
  mul_pos hκ₀ (secondDeriv_energyModel_realRoot3_pos hB hD hz hdisc)
theorem branchVelocity_inflection_eq_zero {A B D z κ₀ : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hz : 0 < z) (hdisc : (stationaryCubic A B z κ₀).discr = 0)
    (hΔ₁ : (stationaryCubic A B z κ₀).deltaOne ≠ 0) :
    branchVelocity A B D z κ₀ (stationaryCubic A B z κ₀).realRoot2 = 0 := by
  rw [branchVelocity_def]; rcases hΔ₁.lt_or_gt with hneg | hpos
  · rw [(inflection_lower_of_discr_eq_zero_of_deltaOne_neg hB hD hz hdisc hneg).2.2.1, mul_zero]
  · rw [(inflection_upper_of_discr_eq_zero_of_deltaOne_pos hB hD hz hdisc hpos).2.2.2.1, mul_zero]
theorem stationaryPoint_eq_zero_of_shift_eq_zero {A B D z : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hz : 0 < z) (κ : ℝ) :
    (deriv (energyModel A B D z 0) κ = 0 ↔ κ = 0) ∧
      0 < iteratedDeriv 2 (energyModel A B D z 0) 0 ∧ branchVelocity A B D z 0 0 = 0 := by
  have hderiv_iff : deriv (energyModel A B D z 0) κ = 0 ↔ κ = 0 := by
    rw [deriv_energyModel_eq_zero_iff hz hD.ne' κ, stationaryCubic_eval,
      show 3 * B * κ ^ 3 - 5 * B * 0 * κ ^ 2 + (A + 2 * B * (0 ^ 2 + z)) * κ - A * 0 =
        κ * (3 * B * κ ^ 2 + (A + 2 * B * z)) by ring, mul_eq_zero]
    simp [(by positivity : 0 < 3 * B * κ ^ 2 + (A + 2 * B * z)).ne']
  have hroot0 : (stationaryCubic A B z 0).toPoly.eval 0 = 0 := by rw [stationaryCubic_eval]; ring
  have hd2_pos : 0 < iteratedDeriv 2 (energyModel A B D z 0) 0 := by
    rw [secondDeriv_energyModel_at_stationary hz hroot0, stationaryCubicDeriv_def,
      show 9 * B * 0 ^ 2 - 10 * B * 0 * 0 + (A + 2 * B * (0 ^ 2 + z)) = A + 2 * B * z by ring]
    exact div_pos (by positivity) (rad_den_pos hD hz 0 0)
  exact ⟨hderiv_iff, hd2_pos, by rw [branchVelocity_def, zero_mul]⟩

/-! ### Bessel Zero Bounds (`2 < ζ^{(0)}_1 < 5/2`) -/

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    abel
private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), f j =
      f 0 + ∑ k ∈ Finset.range m, (f (2 * k + 1) + f (2 * k + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; abel
private lemma besselJ_zero_pair_add (x : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / ((m ! : ℝ) * (m ! : ℝ)) +
        (-1 : ℝ) ^ (m + 1) * (x / 2) ^ (2 * (m + 1)) / (((m + 1)! : ℝ) * ((m + 1)! : ℝ)) =
      (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / ((m ! : ℝ) * (m ! : ℝ)) *
        (1 - (x / 2) ^ 2 / (m + 1 : ℝ) ^ 2) := by
  have hfact : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hden : (0 : ℝ) < (m ! : ℝ) * (m ! : ℝ) := by positivity
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) ^ 2 := by positivity
  rw [pow_succ', hfact, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  field_simp [hden.ne', hm1.ne']; ring
private lemma besselJ_zero_pos_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    0 < Real.besselJ 0 x := by
  rcases hx.1.eq_or_lt with rfl | hx_pos; · rw [Real.besselJ_zero_zero]; exact one_pos
  have hsum := Real.hasSum_besselJ_natCast 0 x; simp only [Nat.cast_zero, add_zero] at hsum
  set f := fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))
  have hsub := hsum.tendsto_sum_nat.comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ : Tendsto (fun K ↦ 2 * (K + 2)) _ _)
  have hsq : (x / 2) ^ 2 ≤ 1 := by nlinarith [hx.2]
  have hpair : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := fun k ↦ by
    dsimp only [f]; rw [besselJ_zero_pair_add, Even.neg_one_pow ⟨k, Nat.two_mul k⟩]
    have hge1 : (1 : ℝ) ≤ (2 * k + 1 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * k + 1 := by norm_cast; omega
      nlinarith
    push_cast
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hsq.trans hge1)))
  have h23_pos : 0 < f 2 + f 3 := by
    have hpow4 : 0 < (x / 2) ^ 4 := pow_pos (by linarith) 4
    dsimp [f]; norm_num [Nat.factorial]
    nlinarith [mul_le_of_le_one_right hpow4.le hsq,
      show (x / 2) ^ 6 = (x / 2) ^ 4 * (x / 2) ^ 2 by ring]
  have hbound : ∀ K : ℕ, f 2 + f 3 ≤ ∑ j ∈ Finset.range (2 * (K + 2)), f j := fun K ↦ by
    rw [sum_range_two_mul]
    simpa using Finset.single_le_sum (f := fun k ↦ f (2 * k) + f (2 * k + 1))
      (fun k _ ↦ hpair k) (Finset.mem_range.mpr (by omega : 1 < K + 2))
  exact lt_of_lt_of_le h23_pos (ge_of_tendsto hsub (Filter.Eventually.of_forall hbound))
private lemma besselJ_zero_five_halves_neg : Real.besselJ 0 (5 / 2) < 0 := by
  have hsum := Real.hasSum_besselJ_natCast 0 (5 / 2); simp only [Nat.cast_zero, add_zero] at hsum
  set f := fun j : ℕ ↦ (-1 : ℝ) ^ j * ((5 / 2 : ℝ) / 2) ^ (2 * j) / ((j ! : ℝ) * (j ! : ℝ))
  have hsub := hsum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    : Tendsto (fun K ↦ 2 * (K + 2) + 1) _ _)
  have hpair_nonpos : ∀ k : ℕ, 2 ≤ k → f (2 * k + 1) + f (2 * k + 2) ≤ 0 := fun k hk ↦ by
    dsimp only [f]; rw [besselJ_zero_pair_add, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul, neg_div]
    have hk36 : (36 : ℝ) ≤ ((2 * k + 1 : ℕ) + 1 : ℝ) ^ 2 := by
      have : (6 : ℝ) ≤ (2 * k + 1 : ℕ) + 1 := by norm_cast; omega
      nlinarith
    have hle : ((5 / 2 : ℝ) / 2) ^ 2 / ((2 * k + 1 : ℕ) + 1 : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; norm_num at hk36 ⊢; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hle)
  have hS4_neg : ∑ j ∈ Finset.range 5, f j < 0 := by
    dsimp [f]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hbound : ∀ K : ℕ, ∑ j ∈ Finset.range (2 * (K + 2) + 1), f j ≤ ∑ j ∈ Finset.range 5, f j :=
    fun K ↦ by
      rw [sum_range_two_mul_add_one, show (5 : ℕ) = 2 * 2 + 1 by rfl, sum_range_two_mul_add_one,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ K + 2)]
      linarith [Finset.sum_nonpos (s := Finset.Ico 2 (K + 2))
        fun k hk ↦ hpair_nonpos k (Finset.mem_Ico.mp hk).1]
  exact lt_of_le_of_lt (le_of_tendsto hsub (Filter.Eventually.of_forall hbound)) hS4_neg

/-- Tight rational enclosure `2 < ζ^{(0)}_1 < 5/2` for the first positive zero of `J₀`
(`Talalov_14_June_26.tex`, Section 3). -/
theorem besselZero_one_bounds : 2 < besselZero 1 ∧ besselZero 1 < 5 / 2 := by
  have h2_lt : 2 < besselZero 1 := by
    by_contra hle
    exact (besselJ_zero_pos_of_mem_Icc ⟨(besselZero_pos (le_refl 1)).le, not_lt.mp hle⟩).ne'
      (besselJ_zero_at_besselZero (le_refl 1))
  have hj2 := besselJ_zero_pos_of_mem_Icc ⟨by norm_num, le_rfl⟩
  have hj52 := besselJ_zero_five_halves_neg
  obtain ⟨x, hxIcc, hx_root⟩ := intermediate_value_Icc' (show (2 : ℝ) ≤ 5 / 2 by norm_num)
    (by simpa using Real.continuous_besselJ_natCast 0 :
      Continuous (fun x : ℝ ↦ Real.besselJ 0 x)).continuousOn ⟨hj52.le, hj2.le⟩
  have hx_lt : x < 5 / 2 := lt_of_le_of_ne hxIcc.2 fun h ↦ by rw [h] at hx_root; linarith
  obtain ⟨k, hk1, hxk⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero
    (lt_of_lt_of_le (by norm_num) hxIcc.1)).mp hx_root
  exact ⟨h2_lt, lt_of_le_of_lt
    (by rw [besselZero_def, hxk]; exact Real.strictMono_besselJZero.monotone hk1) hx_lt⟩

/-! ### High-Core-Flow Medium and Numerical Regime Certifications (Figs. 2, 3, 5) -/

/-- Second non-degenerate physical parameter realization achieving `ω = 10⁻³` and `σ_ph² = 10⁻⁶`
as in Figure 5 (`Talalov_14_June_26.tex`, lines 667, 685–689). -/
def highCoreFlowMedium : PipeMedium :=
  { R₀ := 1, Rf := 1 / 10, ϱ₀ := 1, v₀ := 1, μ₀ := 500000, ℏ := 1, ω := 1 / 1000,
    hR₀ := by norm_num, hRf := by norm_num, hRf_le := by norm_num, hϱ₀ := by norm_num,
    hv₀ := by norm_num, hμ₀ := by norm_num, hℏ := by norm_num, hω := by norm_num }

@[simp] theorem highCoreFlowMedium_R₀ : highCoreFlowMedium.R₀ = 1 := by rfl
@[simp] theorem highCoreFlowMedium_Rf : highCoreFlowMedium.Rf = 1 / 10 := by rfl
@[simp] theorem highCoreFlowMedium_ϱ₀ : highCoreFlowMedium.ϱ₀ = 1 := by rfl
@[simp] theorem highCoreFlowMedium_v₀ : highCoreFlowMedium.v₀ = 1 := by rfl
@[simp] theorem highCoreFlowMedium_μ₀ : highCoreFlowMedium.μ₀ = 500000 := by rfl
@[simp] theorem highCoreFlowMedium_ℏ : highCoreFlowMedium.ℏ = 1 := by rfl
@[simp] theorem highCoreFlowMedium_ω : highCoreFlowMedium.ω = 1 / 1000 := by rfl
@[simp] theorem highCoreFlowMedium_oscillatorCouplingSq :
    highCoreFlowMedium.oscillatorCouplingSq = 1 / 1000000 := by
  rw [PipeMedium.oscillatorCouplingSq_def, PipeMedium.energyScale_def, PipeMedium.timeScale_def]
  simp; norm_num

/-- Stationary-point cubic associated with `dimensionlessEnergy ω σphSq m n · κ₀`. -/
def paperStationaryCubic (ω σphSq : ℝ) (m n : ℕ) (κ₀ : ℝ) : Cubic ℝ :=
  stationaryCubic (ω * ((n : ℝ) + 1 / 2) + σphSq * besselZero m ^ 2) σphSq
    (besselZero m ^ 2) κ₀
theorem paperStationaryCubic_def (ω σphSq : ℝ) (m n : ℕ) (κ₀ : ℝ) :
    paperStationaryCubic ω σphSq m n κ₀ = stationaryCubic
      (ω * ((n : ℝ) + 1 / 2) + σphSq * besselZero m ^ 2) σphSq (besselZero m ^ 2) κ₀ := by rfl

/-- Stationary-point cubic associated with `repairedDimensionlessEnergy ω σphSq m n · κ₀`. -/
def repairedStationaryCubic (ω σphSq : ℝ) (m n : ℕ) (κ₀ : ℝ) : Cubic ℝ :=
  stationaryCubic (ω * ((n : ℝ) + 1 / 2) + 2 * σphSq * besselZero m ^ 2) (2 * σphSq)
    (besselZero m ^ 2) κ₀
theorem repairedStationaryCubic_def (ω σphSq : ℝ) (m n : ℕ) (κ₀ : ℝ) :
    repairedStationaryCubic ω σphSq m n κ₀ = stationaryCubic
      (ω * ((n : ℝ) + 1 / 2) + 2 * σphSq * besselZero m ^ 2) (2 * σphSq)
      (besselZero m ^ 2) κ₀ := by rfl

private lemma continuous_paperCubic_discr (ω σphSq : ℝ) (m n : ℕ) :
    Continuous (fun κ₀ ↦ (paperStationaryCubic ω σphSq m n κ₀).discr) := by
  simp_rw [paperStationaryCubic_def]; exact continuous_discr_stationaryCubic _ _ _
private lemma continuous_repairedCubic_discr (ω σphSq : ℝ) (m n : ℕ) :
    Continuous (fun κ₀ ↦ (repairedStationaryCubic ω σphSq m n κ₀).discr) := by
  simp_rw [repairedStationaryCubic_def]; exact continuous_discr_stationaryCubic _ _ _
private lemma discr_stationaryCubic_neg_of_deltaZero_neg {A B z κ₀ : ℝ} (hB : 0 < B)
    (hΔ₀ : (stationaryCubic A B z κ₀).deltaZero < 0) :
    (stationaryCubic A B z κ₀).discr < 0 := by
  set P := stationaryCubic A B z κ₀; have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
  have ha_pos : 0 < 27 * P.a ^ 2 := by simp only [P, stationaryCubic_a]; positivity
  nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hΔ₀.ne) hΔ₀, sq_nonneg P.deltaOne]
private lemma discr_stationaryCubic_pos_of_bounds {A B z κ₀ : ℝ} (hB : 0 < B) (d0 d1 : ℝ)
    (hd0 : 0 < d0) (hΔ₀ : d0 ≤ (stationaryCubic A B z κ₀).deltaZero)
    (hΔ₁ : |(stationaryCubic A B z κ₀).deltaOne| ≤ d1) (hgap : d1 ^ 2 < 4 * d0 ^ 3) :
    0 < (stationaryCubic A B z κ₀).discr := by
  set P := stationaryCubic A B z κ₀; have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
  have ha_pos : 0 < 27 * P.a ^ 2 := by simp only [P, stationaryCubic_a]; positivity
  have hcube : d0 ^ 3 ≤ P.deltaZero ^ 3 := pow_le_pow_left₀ hd0.le hΔ₀ 3
  have hsq1 : P.deltaOne ^ 2 ≤ d1 ^ 2 := by
    rw [← sq_abs P.deltaOne]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ₁ 2
  nlinarith
private lemma besselZero_one_sq_mem_Ioo : besselZero 1 ^ 2 ∈ Set.Ioo (4 : ℝ) (25 / 4) :=
  ⟨by nlinarith [besselZero_one_bounds], by nlinarith [besselZero_one_bounds]⟩

private lemma oneRoot_regime_of_deltaZero_neg {ω σphSq κ₀ : ℝ} (hω : 0 < ω) (hB : 0 < σphSq)
    (hκ : 0 < κ₀) (hΔ₀ : (paperStationaryCubic ω σphSq 1 1 κ₀).deltaZero < 0)
    (hΔ₀r : (repairedStationaryCubic ω σphSq 1 1 κ₀).deltaZero < 0) :
    let P := paperStationaryCubic ω σphSq 1 1 κ₀
    let Pr := repairedStationaryCubic ω σphSq 1 1 κ₀
    let E := fun x ↦ dimensionlessEnergy ω σphSq 1 1 x κ₀
    let Er := fun x ↦ repairedDimensionlessEnergy ω σphSq 1 1 x κ₀
    P.discr < 0 ∧ (∃! κ : ℝ, deriv E κ = 0) ∧
      (∀ κ : ℝ, deriv E κ = 0 → 0 < κ ∧ 0 < iteratedDeriv 2 E κ) ∧
      Pr.discr < 0 ∧ (∃! κ : ℝ, deriv Er κ = 0) := by
  dsimp only; have hz : 0 < besselZero 1 ^ 2 := sq_pos_of_pos (besselZero_pos (le_refl 1))
  have hD : 0 < (1 + σphSq * ((1 : ℕ) + 1 / 2 : ℝ)) ^ 2 := by positivity
  have hA : 0 < ω * ((1 : ℕ) + 1 / 2 : ℝ) + σphSq * besselZero 1 ^ 2 := by positivity
  rw [paperStationaryCubic_def] at hΔ₀; rw [repairedStationaryCubic_def] at hΔ₀r
  have hdisc := discr_stationaryCubic_neg_of_deltaZero_neg hB hΔ₀
  have hdiscr := discr_stationaryCubic_neg_of_deltaZero_neg (B := 2 * σphSq) (by positivity) hΔ₀r
  rw [paperStationaryCubic_def, repairedStationaryCubic_def,
    show (fun x ↦ dimensionlessEnergy ω σphSq 1 1 x κ₀) = _ from
      funext fun x ↦ dimensionlessEnergy_eq_energyModel ω σphSq 1 1 x κ₀,
    show (fun x ↦ repairedDimensionlessEnergy ω σphSq 1 1 x κ₀) = _ from
      funext fun x ↦ repairedDimensionlessEnergy_eq_energyModel ω σphSq 1 1 x κ₀]
  exact ⟨hdisc, existsUnique_stationaryPoint_of_discr_neg hB hz hD.ne' hdisc,
    fun κ h ↦ stationaryPoint_pos_and_secondDeriv_pos_of_discr_neg hA hB hD hz hκ hdisc h,
    hdiscr, existsUnique_stationaryPoint_of_discr_neg (by positivity) hz hD.ne' hdiscr⟩

private lemma paperThreeRoot_of_discr_pos {ω σphSq κ₀ : ℝ} (hω : 0 < ω) (hB : 0 < σphSq)
    (hκ : 0 < κ₀) (hdisc : 0 < (paperStationaryCubic ω σphSq 1 1 κ₀).discr) :
    let P := paperStationaryCubic ω σphSq 1 1 κ₀
    let E := fun x ↦ dimensionlessEnergy ω σphSq 1 1 x κ₀
    0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 := by
  dsimp only; have hD : 0 < (1 + σphSq * ((1 : ℕ) + 1 / 2 : ℝ)) ^ 2 := by positivity
  have hz : 0 < besselZero 1 ^ 2 := sq_pos_of_pos (besselZero_pos (le_refl 1))
  have hA : 0 < ω * ((1 : ℕ) + 1 / 2 : ℝ) + σphSq * besselZero 1 ^ 2 := by positivity
  rw [paperStationaryCubic_def] at hdisc ⊢
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos (by simp; linarith) hdisc
  rw [show (fun x ↦ dimensionlessEnergy ω σphSq 1 1 x κ₀) = _ from
    funext fun x ↦ dimensionlessEnergy_eq_energyModel ω σphSq 1 1 x κ₀]
  have ⟨h12, h23⟩ := stationaryCubic_roots_lt hB hdisc
  exact ⟨stationaryCubic_realRoot1_pos hA hB hz.le hκ hdisc.le hΔ₀, h12, h23,
    secondDeriv_energyModel_realRoot1_pos hB hD hz hdisc,
    secondDeriv_energyModel_realRoot2_neg hB hD hz hdisc,
    secondDeriv_energyModel_realRoot3_pos hB hD hz hdisc⟩

/-- Figure 2 green curve (`ω = 10⁻⁹`, `σ_ph² = 10⁻⁶`, `m = n = 1`, `κ₀ = 3`):
negative discriminant `discr < 0` and unique positive stationary point with `M_eff⁻¹ > 0`. -/
theorem sampleMedium_kappa0_3_regime :
    let P := paperStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 3
    let Pr := repairedStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 3
    let E := fun x ↦ dimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x 3
    let Er := fun x ↦
      repairedDimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x 3
    P.discr < 0 ∧ (∃! κ : ℝ, deriv E κ = 0) ∧
      (∀ κ : ℝ, deriv E κ = 0 → 0 < κ ∧ 0 < iteratedDeriv 2 E κ) ∧
      Pr.discr < 0 ∧ (∃! κ : ℝ, deriv Er κ = 0) := by
  have ⟨hz_gt, _⟩ := besselZero_one_sq_mem_Ioo
  refine oneRoot_regime_of_deltaZero_neg sampleMedium.hω sampleMedium.oscillatorCouplingSq_pos
    (by norm_num) ?_ ?_
  · rw [paperStationaryCubic_def, stationaryCubic_deltaZero]
    simp only [sampleMedium_ω, sampleMedium_oscillatorCouplingSq]; norm_num; linarith
  · rw [repairedStationaryCubic_def, stationaryCubic_deltaZero]
    simp only [sampleMedium_ω, sampleMedium_oscillatorCouplingSq]; norm_num; linarith

private lemma sampleMedium_pos_discr_and_deltaOne {A B κ₀ : ℝ} (hB : 0 < B)
    (hA_lo : B * besselZero 1 ^ 2 ≤ A) (hA_hi : A ≤ B * (besselZero 1 ^ 2 + 1 / 500))
    (hκ_lo : 12 ≤ κ₀) :
    0 < (stationaryCubic A B (besselZero 1 ^ 2) κ₀).discr ∧
      0 < (stationaryCubic A B (besselZero 1 ^ 2) κ₀).deltaOne := by
  have ⟨hz_gt, hz_lt⟩ := besselZero_one_sq_mem_Ioo
  set u := κ₀ ^ 2; have hu : 144 ≤ u := by nlinarith
  have hBz_lo : 4 * B ≤ B * besselZero 1 ^ 2 := by nlinarith
  have hBz_hi : B * besselZero 1 ^ 2 ≤ 25 / 4 * B := by nlinarith
  have hΔ₀_lo :
      B ^ 2 * (7 * u - 170) ≤ (stationaryCubic A B (besselZero 1 ^ 2) κ₀).deltaZero := by
    rw [stationaryCubic_deltaZero]
    have h1 : B * (7 * u - 170) ≤ 7 * B * u - 9 * A - 18 * B * besselZero 1 ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    dsimp [u] at h2 ⊢; linarith [show B * (B * (7 * κ₀ ^ 2 - 170)) =
      B ^ 2 * (7 * κ₀ ^ 2 - 170) by ring]
  have hL_pos : 0 < 10 * B * u - 54 * A + 135 * B * besselZero 1 ^ 2 := by
    have : 144 * B ≤ B * u := by nlinarith
    linarith
  have hΔ₁_pos : 0 < (stationaryCubic A B (besselZero 1 ^ 2) κ₀).deltaOne := by
    rw [stationaryCubic_deltaOne]; dsimp [u] at hL_pos; exact mul_pos (by positivity) hL_pos
  have hΔ₁_hi : |(stationaryCubic A B (besselZero 1 ^ 2) κ₀).deltaOne| ≤
      B ^ 3 * (2 * κ₀ * (10 * u + 507)) := by
    rw [abs_of_pos hΔ₁_pos, stationaryCubic_deltaOne]
    have hL_hi : 10 * B * u - 54 * A + 135 * B * besselZero 1 ^ 2 ≤ B * (10 * u + 507) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left hL_hi (by positivity : 0 ≤ 2 * B ^ 2 * κ₀)
    dsimp [u] at h2 ⊢
    linarith [show 2 * B ^ 2 * κ₀ * (B * (10 * κ₀ ^ 2 + 507)) =
      B ^ 3 * (2 * κ₀ * (10 * κ₀ ^ 2 + 507)) by ring]
  have hgap : (B ^ 3 * (2 * κ₀ * (10 * u + 507))) ^ 2 < 4 * (B ^ 2 * (7 * u - 170)) ^ 3 := by
    have hquad : 0 < u * (243 * u - 138) + 329979 := by nlinarith
    have hpos := mul_pos (pow_pos hB 6)
      (by nlinarith : 0 < 4 * ((u - 144) * (u * (243 * u - 138) + 329979) + 42603976))
    linarith [hpos, show 4 * (B ^ 2 * (7 * u - 170)) ^ 3 -
      (B ^ 3 * (2 * κ₀ * (10 * u + 507))) ^ 2 =
      B ^ 6 * (4 * ((u - 144) * (u * (243 * u - 138) + 329979) + 42603976)) by dsimp [u]; ring]
  exact ⟨discr_stationaryCubic_pos_of_bounds hB _ _ (mul_pos (sq_pos_of_pos hB) (by nlinarith))
    hΔ₀_lo hΔ₁_hi hgap, hΔ₁_pos⟩

private lemma sampleMedium_regime_at {κ₀ : ℝ} (hκ_lo : 12 ≤ κ₀) :
    let P := paperStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 κ₀
    let Pr := repairedStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 κ₀
    let E := fun x ↦
      dimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x κ₀
    let Er := fun x ↦
      repairedDimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x κ₀
    0 < P.discr ∧ 0 < P.deltaOne ∧
      0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 ∧
      0 < Pr.discr ∧ 0 < Pr.deltaOne ∧ iteratedDeriv 2 Er Pr.realRoot2 < 0 := by
  dsimp only; have hB := sampleMedium.oscillatorCouplingSq_pos
  have hD : 0 < (1 + sampleMedium.oscillatorCouplingSq * ((1 : ℕ) + 1 / 2 : ℝ)) ^ 2 := by
    positivity
  have hz : 0 < besselZero 1 ^ 2 := sq_pos_of_pos (besselZero_pos (le_refl 1))
  have ⟨hdisc, hΔ₁⟩ : 0 < (paperStationaryCubic sampleMedium.ω
      sampleMedium.oscillatorCouplingSq 1 1 κ₀).discr ∧
      0 < (paperStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀).deltaOne := by
    rw [paperStationaryCubic_def]
    exact sampleMedium_pos_discr_and_deltaOne hB (by linarith [sampleMedium.hω])
      (by simp only [sampleMedium_ω, sampleMedium_oscillatorCouplingSq]; norm_num; linarith) hκ_lo
  have ⟨hdiscr, hΔ₁r⟩ : 0 < (repairedStationaryCubic sampleMedium.ω
      sampleMedium.oscillatorCouplingSq 1 1 κ₀).discr ∧
      0 < (repairedStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀).deltaOne := by
    rw [repairedStationaryCubic_def]
    exact sampleMedium_pos_discr_and_deltaOne (by positivity) (by linarith [sampleMedium.hω])
      (by simp only [sampleMedium_ω, sampleMedium_oscillatorCouplingSq]; norm_num; linarith) hκ_lo
  obtain ⟨hr1, h12, h23, hd1, hd2, hd3⟩ :=
    paperThreeRoot_of_discr_pos sampleMedium.hω hB (by linarith) hdisc
  refine ⟨hdisc, hΔ₁, hr1, h12, h23, hd1, hd2, hd3, hdiscr, hΔ₁r, ?_⟩
  rw [show (fun x ↦ repairedDimensionlessEnergy sampleMedium.ω
      sampleMedium.oscillatorCouplingSq 1 1 x κ₀) = _ from
      funext fun x ↦ repairedDimensionlessEnergy_eq_energyModel _ _ 1 1 x κ₀,
    repairedStationaryCubic_def]
  exact secondDeriv_energyModel_realRoot2_neg (by positivity) hD hz
    (by rwa [← repairedStationaryCubic_def])

/-- Figure 2 red dash-dot curve (`ω = 10⁻⁹`, `σ_ph² = 10⁻⁶`, `m = n = 1`, `κ₀ = 12`):
three positive stationary points with `M_eff⁻¹(r₂) < 0` and `0 < deltaOne`. -/
theorem sampleMedium_kappa0_12_regime :
    let P := paperStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 12
    let Pr := repairedStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 12
    let E := fun x ↦
      dimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x 12
    let Er := fun x ↦
      repairedDimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x 12
    0 < P.discr ∧ 0 < P.deltaOne ∧
      0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 ∧
      0 < Pr.discr ∧ 0 < Pr.deltaOne ∧ iteratedDeriv 2 Er Pr.realRoot2 < 0 :=
  sampleMedium_regime_at (by norm_num)

/-- Figure 2 blue dashed curve (`ω = 10⁻⁹`, `σ_ph² = 10⁻⁶`, `m = n = 1`, `κ₀ = 22`):
three positive stationary points with `M_eff⁻¹(r₂) < 0` and `0 < deltaOne`. -/
theorem sampleMedium_kappa0_22_regime :
    let P := paperStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 22
    let Pr := repairedStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 22
    let E := fun x ↦
      dimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x 22
    let Er := fun x ↦
      repairedDimensionlessEnergy sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 x 22
    0 < P.discr ∧ 0 < P.deltaOne ∧
      0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 ∧
      0 < Pr.discr ∧ 0 < Pr.deltaOne ∧ iteratedDeriv 2 Er Pr.realRoot2 < 0 :=
  sampleMedium_regime_at (by norm_num)

/-- Existence of the bifurcation threshold `κ₀_c ∈ (3, 12)` on `sampleMedium` where `discr = 0`
and `0 < deltaOne` (for both `dimensionlessEnergy` and `repairedDimensionlessEnergy`). -/
theorem sampleMedium_exists_critical_kappa0 :
    (∃ κ₀_c ∈ Set.Ioo (3 : ℝ) 12,
      (paperStationaryCubic sampleMedium.ω sampleMedium.oscillatorCouplingSq 1 1 κ₀_c).discr = 0 ∧
      0 < (paperStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀_c).deltaOne) ∧
    (∃ κ₀_r ∈ Set.Ioo (3 : ℝ) 12,
      (repairedStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀_r).discr = 0 ∧
      0 < (repairedStationaryCubic sampleMedium.ω
        sampleMedium.oscillatorCouplingSq 1 1 κ₀_r).deltaOne) := by
  have ⟨hz_gt, _⟩ := besselZero_one_sq_mem_Ioo
  have h3 := sampleMedium_kappa0_3_regime; have h12 := sampleMedium_kappa0_12_regime
  obtain ⟨κc, hκc_Ioo, hκc_eq⟩ := ivt_Ioo_of_neg_pos (by norm_num : (3 : ℝ) ≤ 12)
    (continuous_paperCubic_discr _ _ _ _) h3.1 h12.1
  obtain ⟨κr, hκr_Ioo, hκr_eq⟩ := ivt_Ioo_of_neg_pos (by norm_num : (3 : ℝ) ≤ 12)
    (continuous_repairedCubic_discr _ _ _ _) h3.2.2.2.1 h12.2.2.2.2.2.2.2.2.1
  refine ⟨⟨κc, hκc_Ioo, hκc_eq, ?_⟩, ⟨κr, hκr_Ioo, hκr_eq, ?_⟩⟩
  · rw [paperStationaryCubic_def, stationaryCubic_deltaOne]
    simp only [sampleMedium_ω, sampleMedium_oscillatorCouplingSq]
    nlinarith [hκc_Ioo.1, (by linarith [hκc_Ioo.1] : 0 < κc)]
  · rw [repairedStationaryCubic_def, stationaryCubic_deltaOne]
    simp only [sampleMedium_ω, sampleMedium_oscillatorCouplingSq]
    nlinarith [hκr_Ioo.1, (by linarith [hκr_Ioo.1] : 0 < κr)]

/-- Figure 5 green curve (`ω = 10⁻³`, `σ_ph² = 10⁻⁶`, `m = n = 1`, `κ₀ = 5`):
single positive stationary point with `M_eff⁻¹ > 0` (`discr < 0`). -/
theorem highCoreFlowMedium_kappa0_5_regime :
    let P := paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 5
    let Pr := repairedStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 5
    let E := fun x ↦
      dimensionlessEnergy highCoreFlowMedium.ω highCoreFlowMedium.oscillatorCouplingSq 1 1 x 5
    P.discr < 0 ∧ (∃! κ : ℝ, deriv E κ = 0) ∧
      (∀ κ : ℝ, deriv E κ = 0 → 0 < κ ∧ 0 < iteratedDeriv 2 E κ) ∧ Pr.discr < 0 := by
  have ⟨hz_gt, _⟩ := besselZero_one_sq_mem_Ioo
  have h := oneRoot_regime_of_deltaZero_neg highCoreFlowMedium.hω
    highCoreFlowMedium.oscillatorCouplingSq_pos (by norm_num : (0 : ℝ) < 5)
    (by rw [paperStationaryCubic_def, stationaryCubic_deltaZero]
        simp only [highCoreFlowMedium_ω, highCoreFlowMedium_oscillatorCouplingSq]
        norm_num; linarith)
    (by rw [repairedStationaryCubic_def, stationaryCubic_deltaZero]
        simp only [highCoreFlowMedium_ω, highCoreFlowMedium_oscillatorCouplingSq]
        norm_num; linarith)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma highCoreFlow_threeRoot_of_bounds {κ₀ d0 d1 : ℝ} (hκ : 0 < κ₀) (hd0 : 0 < d0)
    (h0 : d0 ≤ 7 * κ₀ ^ 2 - 27 * besselZero 1 ^ 2 - 13500)
    (h1 : |2 * κ₀ * (10 * κ₀ ^ 2 - 81000 + 81 * besselZero 1 ^ 2)| ≤ d1)
    (hgap : d1 ^ 2 < 4 * d0 ^ 3) :
    let P := paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀
    let E := fun x ↦
      dimensionlessEnergy highCoreFlowMedium.ω highCoreFlowMedium.oscillatorCouplingSq 1 1 x κ₀
    0 < P.discr ∧ 0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 := by
  have hdisc : 0 < (paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀).discr := by
    have hΔ₀ : (paperStationaryCubic highCoreFlowMedium.ω
        highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀).deltaZero =
        (1 / 1000000 : ℝ) ^ 2 * (7 * κ₀ ^ 2 - 27 * besselZero 1 ^ 2 - 13500) := by
      rw [paperStationaryCubic_def, stationaryCubic_deltaZero, highCoreFlowMedium_ω,
        highCoreFlowMedium_oscillatorCouplingSq]; norm_num; ring
    have hΔ₁ : (paperStationaryCubic highCoreFlowMedium.ω
        highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀).deltaOne = (1 / 1000000 : ℝ) ^ 3 *
        (2 * κ₀ * (10 * κ₀ ^ 2 - 81000 + 81 * besselZero 1 ^ 2)) := by
      rw [paperStationaryCubic_def, stationaryCubic_deltaOne, highCoreFlowMedium_ω,
        highCoreFlowMedium_oscillatorCouplingSq]; norm_num; ring
    rw [paperStationaryCubic_def]
    refine discr_stationaryCubic_pos_of_bounds highCoreFlowMedium.oscillatorCouplingSq_pos
      ((1 / 1000000 : ℝ) ^ 2 * d0) ((1 / 1000000 : ℝ) ^ 3 * d1) (by positivity)
      (by rw [← paperStationaryCubic_def, hΔ₀]; gcongr)
      (by rw [← paperStationaryCubic_def, hΔ₁, abs_mul, abs_of_pos (by positivity)]; gcongr) ?_
    nlinarith [show ((1 / 1000000 : ℝ) ^ 3 * d1) ^ 2 = (1 / 1000000 : ℝ) ^ 6 * d1 ^ 2 by ring,
      show 4 * ((1 / 1000000 : ℝ) ^ 2 * d0) ^ 3 = (1 / 1000000 : ℝ) ^ 6 * (4 * d0 ^ 3) by ring,
      show (0 : ℝ) < (1 / 1000000 : ℝ) ^ 6 by positivity]
  exact ⟨hdisc, paperThreeRoot_of_discr_pos highCoreFlowMedium.hω
    highCoreFlowMedium.oscillatorCouplingSq_pos hκ hdisc⟩

/-- Figure 5 red dash-dot curve (`ω = 10⁻³`, `σ_ph² = 10⁻⁶`, `m = n = 1`, `κ₀ = 75`):
three positive stationary points with `0 < discr`, negative effective mass `M_eff⁻¹(r₂) < 0`,
and **negative** `deltaOne < 0` (left-side double-root unfolding). -/
theorem highCoreFlowMedium_kappa0_75_regime :
    let P := paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 75
    let E := fun x ↦
      dimensionlessEnergy highCoreFlowMedium.ω highCoreFlowMedium.oscillatorCouplingSq 1 1 x 75
    0 < P.discr ∧ P.deltaOne < 0 ∧
      0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 := by
  have ⟨hz_gt, hz_lt⟩ := besselZero_one_sq_mem_Ioo
  have hΔ₁_neg : (paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 75).deltaOne < 0 := by
    rw [paperStationaryCubic_def, stationaryCubic_deltaOne, highCoreFlowMedium_ω,
      highCoreFlowMedium_oscillatorCouplingSq]; norm_num; linarith
  have hmain := highCoreFlow_threeRoot_of_bounds (κ₀ := 75) (d0 := 25700) (d1 := 3675000)
    (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num)
  exact ⟨hmain.1, hΔ₁_neg, hmain.2⟩

/-- Figure 5 blue dashed curve (`ω = 10⁻³`, `σ_ph² = 10⁻⁶`, `m = n = 1`, `κ₀ = 150`):
three positive stationary points with `0 < discr`, negative effective mass `M_eff⁻¹(r₂) < 0`,
and **positive** `0 < deltaOne`. -/
theorem highCoreFlowMedium_kappa0_150_regime :
    let P := paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 150
    let E := fun x ↦
      dimensionlessEnergy highCoreFlowMedium.ω highCoreFlowMedium.oscillatorCouplingSq 1 1 x 150
    0 < P.discr ∧ 0 < P.deltaOne ∧
      0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      0 < iteratedDeriv 2 E P.realRoot1 ∧ iteratedDeriv 2 E P.realRoot2 < 0 ∧
      0 < iteratedDeriv 2 E P.realRoot3 := by
  have ⟨hz_gt, hz_lt⟩ := besselZero_one_sq_mem_Ioo
  have hΔ₁_pos : 0 < (paperStationaryCubic highCoreFlowMedium.ω
      highCoreFlowMedium.oscillatorCouplingSq 1 1 150).deltaOne := by
    rw [paperStationaryCubic_def, stationaryCubic_deltaOne, highCoreFlowMedium_ω,
      highCoreFlowMedium_oscillatorCouplingSq]; norm_num; linarith
  have hmain := highCoreFlow_threeRoot_of_bounds (κ₀ := 150) (d0 := 143800) (d1 := 43380000)
    (by norm_num) (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num)
  exact ⟨hmain.1, hΔ₁_pos, hmain.2⟩

/-- Existence of the bifurcation threshold `κ₀_c ∈ (5, 75)` on `highCoreFlowMedium` where
`discr = 0` and `deltaOne < 0`. -/
theorem highCoreFlowMedium_exists_critical_kappa0 :
    ∃ κ₀_c ∈ Set.Ioo (5 : ℝ) 75,
      (paperStationaryCubic highCoreFlowMedium.ω
        highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀_c).discr = 0 ∧
      (paperStationaryCubic highCoreFlowMedium.ω
        highCoreFlowMedium.oscillatorCouplingSq 1 1 κ₀_c).deltaOne < 0 := by
  have ⟨_, hz_lt⟩ := besselZero_one_sq_mem_Ioo
  have h5 := highCoreFlowMedium_kappa0_5_regime; have h75 := highCoreFlowMedium_kappa0_75_regime
  obtain ⟨κc, hκc_Ioo, hκc_eq⟩ := ivt_Ioo_of_neg_pos (by norm_num : (5 : ℝ) ≤ 75)
    (continuous_paperCubic_discr _ _ _ _) h5.1 h75.1
  refine ⟨κc, hκc_Ioo, hκc_eq, ?_⟩
  rw [paperStationaryCubic_def, stationaryCubic_deltaOne]
  simp only [highCoreFlowMedium_ω, highCoreFlowMedium_oscillatorCouplingSq]
  have hκc_pos : 0 < κc := by linarith [hκc_Ioo.1]
  have hκc_sq : κc ^ 2 < 75 ^ 2 := by nlinarith [hκc_Ioo.1, hκc_Ioo.2]
  nlinarith

end Papers.arxiv_2606_15803
