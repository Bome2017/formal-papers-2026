module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.SimilarityCalculus
public import Papers.arxiv_2608_00960.EnthalpyInverse
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equal-Density Mushy Stefan Similarity ODEs and Closed-Form Solutions

Zero-velocity enthalpy–heat PDE equivalences, closed-form solid/mushy/liquid similarity
temperature profiles, boundary and initial limit laws, global continuity and strict monotonicity,
$C^2$ similarity ODE uniqueness via Gaussian integrating factors, and unique characterization of
the melting isotherm coordinate for the 1D equal-density mushy Stefan problem under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2608_00960.enthalpy_eq_heat_solid_iff`, `enthalpy_eq_heat_mush_iff`,
  `enthalpy_eq_heat_liquid_iff`
- `Papers.arxiv_2608_00960.thetaSolid`, `thetaMush`, `thetaLiquidEqual`,
  `matchedSimilarityTemp`, `tendsto_thetaLiquidEqual_atTop`,
  `tendsto_matchedSimilarityTemp_atTop`, `tendsto_matchedSimilarityTemp_initial`,
  `continuous_matchedSimilarityTemp`, `strictMono_thetaSolid`, `strictMono_thetaMush`,
  `strictMono_thetaLiquidEqual`, `strictMono_matchedSimilarityTemp`
- `Papers.arxiv_2608_00960.thetaSolidDeriv`, `thetaMushDeriv`, `thetaLiquidEqualDeriv`,
  `thetaSolid_satisfies_ode`, `thetaMush_satisfies_ode`, `thetaLiquidEqual_satisfies_ode`,
  `eq_affine_erf_of_ode`, `eq_thetaSolid_of_ode`, `eq_thetaMush_of_ode`,
  `eq_thetaLiquidEqual_of_ode`
- `Papers.arxiv_2608_00960.lambdaMMatched`, `lambdas_lt_lambdaMMatched`,
  `lambdaMMatched_lt_lambdal`, `existsUnique_thetaMush_eq_Tm`,
  `existsUnique_matchedSimilarityTemp_eq_Tm`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`,
`subsec_matched_density_mushy_stefan`):
- `\label{eqn_heat_solid_matched}`,
  `\label{eqn_heat_equations_matched_summary}`: `enthalpy_eq_heat_solid_iff`,
  `enthalpy_eq_heat_mush_iff`, `enthalpy_eq_heat_liquid_iff`.
- `\label{eqn_similarity_odes_matched}`,
  `\label{eqn_theta_solutions_matched}`: `thetaSolid`, `thetaMush`, `thetaLiquidEqual`,
  `matchedSimilarityTemp`, boundary/initial conditions, continuity, strict monotonicity,
  derivatives, ODE satisfaction, and $C^2$ uniqueness (`eq_affine_erf_of_ode`,
  `eq_thetaSolid_of_ode`, `eq_thetaMush_of_ode`, `eq_thetaLiquidEqual_of_ode`).
- `\label{eqn_st_pc}`: `lambdaMMatched`, `lambdas_lt_lambdaMMatched`, `lambdaMMatched_lt_lambdal`,
  `existsUnique_thetaMush_eq_Tm`, `existsUnique_matchedSimilarityTemp_eq_Tm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set TauCeti.Real
open scoped Topology

/-! ### 1. Zero-Velocity Enthalpy–Heat PDE Equivalences -/

/-- Equivalence of the zero-velocity enthalpy equation and the solid heat equation
$\rho^{\mathrm{S}} C^{\mathrm{S}} \partial_t T = \kappa^{\mathrm{S}} \partial_{xx} T$
when $T(x, t) < T^{\mathrm{sol}}$. -/
theorem enthalpy_eq_heat_solid_iff (p : ThermophysicalParams) {T : ℝ → ℝ → ℝ} {x t : ℝ}
    (hT : T x t < p.Tsol) (hdT : DifferentiableAt ℝ (fun s ↦ T x s) t) :
    (deriv (fun s ↦ p.ρS * p.enthalpyImproved (T x s)) t =
        p.κS * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) ↔
      (p.ρS * p.CS * deriv (fun s ↦ T x s) t =
        p.κS * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) := by
  have hcomp := ((p.hasDerivAt_enthalpyImproved_of_lt hT).comp t hdT.hasDerivAt).const_mul p.ρS
  change HasDerivAt (fun s ↦ p.ρS * p.enthalpyImproved (T x s)) _ t at hcomp
  rw [hcomp.deriv, p.enthalpyDeriv_of_lt hT, mul_assoc]

/-- Equivalence of the zero-velocity equal-density enthalpy equation and the mushy heat equation
$\rho^{\mathrm{S}} (\bar{C} + L/\Delta T) \partial_t T = \kappa^{\mathrm{M}} \partial_{xx} T$
when $T(x, t) \in (T^{\mathrm{sol}}, T^{\mathrm{liq}})$ and $\rho^{\mathrm{S}} =
\rho^{\mathrm{L}}$. -/
theorem enthalpy_eq_heat_mush_iff (p : ThermophysicalParams) (hρ : p.ρS = p.ρL)
    {T : ℝ → ℝ → ℝ} {x t : ℝ} (hT : T x t ∈ Ioo p.Tsol p.Tliq)
    (hdT : DifferentiableAt ℝ (fun s ↦ T x s) t) :
    (deriv (fun s ↦ p.ρS * p.enthalpyImproved (T x s)) t =
        p.κM * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) ↔
      (p.ρS * p.effectiveHeatCap * deriv (fun s ↦ T x s) t =
        p.κM * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) := by
  have hcomp := ((p.hasDerivAt_enthalpyImproved_of_mem hT).comp t hdT.hasDerivAt).const_mul p.ρS
  change HasDerivAt (fun s ↦ p.ρS * p.enthalpyImproved (T x s)) _ t at hcomp
  rw [hcomp.deriv, p.enthalpyDeriv_eq_effectiveHeatCap_of_eq_density hρ hT.1.le hT.2, mul_assoc]

/-- Equivalence of the zero-velocity equal-density enthalpy equation and the liquid heat equation
$\rho^{\mathrm{S}} C^{\mathrm{L}} \partial_t T = \kappa^{\mathrm{L}} \partial_{xx} T$
when $T(x, t) > T^{\mathrm{liq}}$ and $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$. -/
theorem enthalpy_eq_heat_liquid_iff (p : ThermophysicalParams) (hρ : p.ρS = p.ρL)
    {T : ℝ → ℝ → ℝ} {x t : ℝ} (hT : p.Tliq < T x t)
    (hdT : DifferentiableAt ℝ (fun s ↦ T x s) t) :
    (deriv (fun s ↦ p.ρL * p.enthalpyImproved (T x s)) t =
        p.κL * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) ↔
      (p.ρS * p.CL * deriv (fun s ↦ T x s) t =
        p.κL * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) := by
  have hcomp := ((p.hasDerivAt_enthalpyImproved_of_gt hT).comp t hdT.hasDerivAt).const_mul p.ρL
  change HasDerivAt (fun s ↦ p.ρL * p.enthalpyImproved (T x s)) _ t at hcomp
  rw [hcomp.deriv, p.enthalpyDeriv_of_ge hT.le, ← hρ, mul_assoc]

/-! ### 2. Closed-Form Similarity Profiles and Boundary/Initial Conditions -/

/-- Solid-region similarity temperature solution $\Theta^{\mathrm{S}}(\eta)$. -/
noncomputable def thetaSolid (p : BoundaryTempParams) (lambdas η : ℝ) : ℝ :=
  p.T0 + (p.Tsol - p.T0) * erf (η / Real.sqrt p.αS) / erf (lambdas / Real.sqrt p.αS)
lemma thetaSolid_def (p : BoundaryTempParams) (lambdas η : ℝ) : thetaSolid p lambdas η =
    p.T0 + (p.Tsol - p.T0) * erf (η / Real.sqrt p.αS) / erf (lambdas / Real.sqrt p.αS) := by rfl

/-- Mushy-region similarity temperature solution $\Theta^{\mathrm{M}}(\eta)$. -/
noncomputable def thetaMush (p : BoundaryTempParams) (lambdas lambdal η : ℝ) : ℝ :=
  p.Tsol + p.ΔT * (erf (η / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) /
    (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))
lemma thetaMush_def (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    thetaMush p lambdas lambdal η = p.Tsol + p.ΔT *
      (erf (η / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) /
        (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) := by rfl

/-- Equal-density liquid-region similarity temperature solution $\Theta^{\mathrm{L}}(\eta)$. -/
noncomputable def thetaLiquidEqual (p : BoundaryTempParams) (lambdal η : ℝ) : ℝ :=
  p.Ti + (p.Tliq - p.Ti) * erfc (η / Real.sqrt p.αL) / erfc (lambdal / Real.sqrt p.αL)
lemma thetaLiquidEqual_def (p : BoundaryTempParams) (lambdal η : ℝ) :
    thetaLiquidEqual p lambdal η = p.Ti + (p.Tliq - p.Ti) * erfc (η / Real.sqrt p.αL) /
      erfc (lambdal / Real.sqrt p.αL) := by rfl

/-- Piecewise global similarity temperature profile $\Theta(\eta)$. -/
noncomputable def matchedSimilarityTemp (p : BoundaryTempParams) (lambdas lambdal η : ℝ) : ℝ :=
  if η < lambdas then thetaSolid p lambdas η
  else if η < lambdal then thetaMush p lambdas lambdal η else thetaLiquidEqual p lambdal η
lemma matchedSimilarityTemp_def (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    matchedSimilarityTemp p lambdas lambdal η = if η < lambdas then thetaSolid p lambdas η
      else if η < lambdal then thetaMush p lambdas lambdal η
      else thetaLiquidEqual p lambdal η := by rfl

lemma matchedSimilarityTemp_of_lt (p : BoundaryTempParams) {lambdas lambdal η : ℝ}
    (hη : η < lambdas) : matchedSimilarityTemp p lambdas lambdal η = thetaSolid p lambdas η := by
  rw [matchedSimilarityTemp_def, ite_eq_left_iff.mpr fun h ↦ absurd hη h]
lemma matchedSimilarityTemp_of_mem (p : BoundaryTempParams) {lambdas lambdal η : ℝ}
    (hlo : lambdas ≤ η) (hhi : η < lambdal) :
    matchedSimilarityTemp p lambdas lambdal η = thetaMush p lambdas lambdal η := by
  rw [matchedSimilarityTemp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]
lemma matchedSimilarityTemp_of_ge (p : BoundaryTempParams) {lambdas lambdal η : ℝ}
    (hlam : lambdas ≤ lambdal) (hη : lambdal ≤ η) :
    matchedSimilarityTemp p lambdas lambdal η = thetaLiquidEqual p lambdal η := by
  rw [matchedSimilarityTemp_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hlam.trans hη)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hη)]

@[simp] lemma thetaSolid_zero (p : BoundaryTempParams) (lambdas : ℝ) :
    thetaSolid p lambdas 0 = p.T0 := by
  rw [thetaSolid_def, zero_div, erf_zero, mul_zero, zero_div, add_zero]
@[simp] lemma thetaSolid_lambdas (p : BoundaryTempParams) {lambdas : ℝ} (hlam : lambdas ≠ 0) :
    thetaSolid p lambdas lambdas = p.Tsol := by
  rw [thetaSolid_def]
  have herf : erf (lambdas / Real.sqrt p.αS) ≠ 0 := fun h ↦
    div_ne_zero hlam (Real.sqrt_pos.mpr p.αS_pos).ne'
      (strictMono_erf.injective (h.trans erf_zero.symm))
  rw [mul_div_assoc, div_self herf, mul_one]; ring
@[simp] lemma thetaMush_lambdas (p : BoundaryTempParams) (lambdas lambdal : ℝ) :
    thetaMush p lambdas lambdal lambdas = p.Tsol := by
  rw [thetaMush_def, sub_self, mul_zero, zero_div, add_zero]
@[simp] lemma thetaMush_lambdal (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : thetaMush p lambdas lambdal lambdal = p.Tliq := by
  rw [thetaMush_def]
  have hdiff : erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM) ≠ 0 :=
    (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam
      (Real.sqrt_pos.mpr p.αM_pos)))).ne'
  rw [mul_div_assoc, div_self hdiff, mul_one, p.ΔT_def]; ring
@[simp] lemma thetaLiquidEqual_lambdal (p : BoundaryTempParams) (lambdal : ℝ) :
    thetaLiquidEqual p lambdal lambdal = p.Tliq := by
  rw [thetaLiquidEqual_def, mul_div_assoc, div_self (erfc_pos _).ne', mul_one]; ring

/-- Far-field boundary condition $\Theta^{\mathrm{L}}(\eta) \to T_i$ as $\eta \to +\infty$. -/
theorem tendsto_thetaLiquidEqual_atTop (p : BoundaryTempParams) (lambdal : ℝ) :
    Tendsto (thetaLiquidEqual p lambdal) atTop (𝓝 p.Ti) := by
  have herfc := tendsto_erfc_atTop.comp (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr p.αL_pos))
  have hlim : Tendsto (fun η : ℝ ↦
      p.Ti + (p.Tliq - p.Ti) * erfc (η / Real.sqrt p.αL) / erfc (lambdal / Real.sqrt p.αL))
      atTop (𝓝 (p.Ti + (p.Tliq - p.Ti) * 0 / erfc (lambdal / Real.sqrt p.αL))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul herfc).div_const _)
  rw [funext (thetaLiquidEqual_def p lambdal)]; simpa using hlim

@[simp] lemma matchedSimilarityTemp_zero (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) : matchedSimilarityTemp p lambdas lambdal 0 = p.T0 := by
  rw [matchedSimilarityTemp_of_lt p hs, thetaSolid_zero]
@[simp] lemma matchedSimilarityTemp_lambdas (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : matchedSimilarityTemp p lambdas lambdal lambdas = p.Tsol := by
  rw [matchedSimilarityTemp_of_mem p le_rfl hlam, thetaMush_lambdas]
@[simp] lemma matchedSimilarityTemp_lambdal (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas ≤ lambdal) : matchedSimilarityTemp p lambdas lambdal lambdal = p.Tliq := by
  rw [matchedSimilarityTemp_of_ge p hlam le_rfl, thetaLiquidEqual_lambdal]

/-- Far-field limit of the global similarity temperature profile as $\eta \to +\infty$. -/
theorem tendsto_matchedSimilarityTemp_atTop (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas ≤ lambdal) :
    Tendsto (matchedSimilarityTemp p lambdas lambdal) atTop (𝓝 p.Ti) :=
  (tendsto_thetaLiquidEqual_atTop p lambdal).congr'
    (by filter_upwards [eventually_ge_atTop lambdal] with η hη using
      (matchedSimilarityTemp_of_ge p hlam hη).symm)

/-- Initial condition at $t \to 0^+$: for any fixed $x > 0$, $\Theta(\eta(x, t)) \to T_i$. -/
theorem tendsto_matchedSimilarityTemp_initial (p : BoundaryTempParams) {lambdas lambdal x : ℝ}
    (hlam : lambdas ≤ lambdal) (hx : 0 < x) :
    Tendsto (fun t ↦ matchedSimilarityTemp p lambdas lambdal (similarityVar x t))
      (𝓝[>] 0) (𝓝 p.Ti) :=
  (tendsto_matchedSimilarityTemp_atTop p hlam).comp (tendsto_similarityVar_initial_atTop hx)

/-! ### 3. Global Continuity and Strict Monotonicity -/

/-- Global continuity of the piecewise similarity temperature profile on $\mathbb{R}$. -/
theorem continuous_matchedSimilarityTemp (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) :
    Continuous (matchedSimilarityTemp p lambdas lambdal) := by
  rw [funext (matchedSimilarityTemp_def p lambdas lambdal)]
  refine continuous_piecewise_three hlam ?_ ?_ ?_
    (by rw [thetaSolid_lambdas p hs.ne', thetaMush_lambdas])
    (by rw [thetaMush_lambdal p hlam, thetaLiquidEqual_lambdal])
  · rw [funext (thetaSolid_def p lambdas)]
    exact (continuous_const.add ((continuous_const.mul
      (continuous_erf.comp (continuous_id.div_const _))).div_const _)).continuousOn
  · rw [funext (thetaMush_def p lambdas lambdal)]
    exact (continuous_const.add ((continuous_const.mul ((continuous_erf.comp
      (continuous_id.div_const _)).sub continuous_const)).div_const _)).continuousOn
  · rw [funext (thetaLiquidEqual_def p lambdal)]
    exact (continuous_const.add ((continuous_const.mul
      (continuous_erfc.comp (continuous_id.div_const _))).div_const _)).continuousOn

/-- Strict monotonicity of `thetaSolid` on $\mathbb{R}$ when $\lambda^{\mathrm{S}} > 0$. -/
theorem strictMono_thetaSolid (p : BoundaryTempParams) {lambdas : ℝ} (hs : 0 < lambdas) :
    StrictMono (thetaSolid p lambdas) := by
  intro a b hab; rw [thetaSolid_def, thetaSolid_def]
  have herf_pos := erf_pos (div_pos hs (Real.sqrt_pos.mpr p.αS_pos))
  have hlt := strictMono_erf (div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr p.αS_pos))
  linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (sub_pos.mpr p.hT0)) herf_pos]

/-- Strict monotonicity of `thetaMush` on $\mathbb{R}$ when
$\lambda^{\mathrm{S}} < \lambda^{\mathrm{L}}$. -/
theorem strictMono_thetaMush (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : StrictMono (thetaMush p lambdas lambdal) := by
  intro a b hab; rw [thetaMush_def, thetaMush_def]
  have hden := sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam
    (Real.sqrt_pos.mpr p.αM_pos)))
  have hlt := sub_lt_sub_right (strictMono_erf (div_lt_div_of_pos_right hab
    (Real.sqrt_pos.mpr p.αM_pos))) (erf (lambdas / Real.sqrt p.αM))
  linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt p.ΔT_pos) hden]

/-- Strict monotonicity of `thetaLiquidEqual` on $\mathbb{R}$. -/
theorem strictMono_thetaLiquidEqual (p : BoundaryTempParams) (lambdal : ℝ) :
    StrictMono (thetaLiquidEqual p lambdal) := by
  intro a b hab; rw [thetaLiquidEqual_def, thetaLiquidEqual_def]
  have hlt := strictAnti_erfc (div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr p.αL_pos))
  linarith [div_lt_div_of_pos_right (mul_lt_mul_of_neg_left hlt (sub_neg.mpr p.hTi))
    (erfc_pos (lambdal / Real.sqrt p.αL))]

/-- Strict monotonicity of the global similarity temperature profile on $\mathbb{R}$. -/
theorem strictMono_matchedSimilarityTemp (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) :
    StrictMono (matchedSimilarityTemp p lambdas lambdal) := by
  refine strictMono_three_pieces hlam ?_ ?_ ?_
  · intro x hx y hy hxy; rw [matchedSimilarityTemp_of_lt p (lt_of_lt_of_le hxy hy)]
    rcases eq_or_lt_of_le hy with rfl | hylt
    · rw [matchedSimilarityTemp_lambdas p hlam, ← thetaSolid_lambdas p hs.ne']
      exact strictMono_thetaSolid p hs hxy
    · rw [matchedSimilarityTemp_of_lt p hylt]; exact strictMono_thetaSolid p hs hxy
  · intro x hx y hy hxy; rw [matchedSimilarityTemp_of_mem p hx.1 (hxy.trans_le hy.2)]
    rcases eq_or_lt_of_le hy.2 with rfl | hylt
    · rw [matchedSimilarityTemp_lambdal p hlam.le, ← thetaMush_lambdal p hlam]
      exact strictMono_thetaMush p hlam hxy
    · rw [matchedSimilarityTemp_of_mem p hy.1 hylt]; exact strictMono_thetaMush p hlam hxy
  · intro x hx y hy hxy
    rw [matchedSimilarityTemp_of_ge p hlam.le hx, matchedSimilarityTemp_of_ge p hlam.le hy]
    exact strictMono_thetaLiquidEqual p lambdal hxy

/-! ### 4. Similarity Profile Derivatives, ODE Satisfaction, and Uniqueness -/

/-- First derivative of `thetaSolid` with respect to $\eta$. -/
noncomputable def thetaSolidDeriv (p : BoundaryTempParams) (lambdas η : ℝ) : ℝ :=
  (p.Tsol - p.T0) / erf (lambdas / Real.sqrt p.αS) *
    (2 / (Real.sqrt Real.pi * Real.sqrt p.αS) * Real.exp (-(η ^ 2 / p.αS)))
lemma thetaSolidDeriv_def (p : BoundaryTempParams) (lambdas η : ℝ) : thetaSolidDeriv p lambdas η =
    (p.Tsol - p.T0) / erf (lambdas / Real.sqrt p.αS) *
      (2 / (Real.sqrt Real.pi * Real.sqrt p.αS) * Real.exp (-(η ^ 2 / p.αS))) := by rfl

/-- First derivative of `thetaMush` with respect to $\eta$. -/
noncomputable def thetaMushDeriv (p : BoundaryTempParams) (lambdas lambdal η : ℝ) : ℝ :=
  p.ΔT / (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) *
    (2 / (Real.sqrt Real.pi * Real.sqrt p.αM) * Real.exp (-(η ^ 2 / p.αM)))
lemma thetaMushDeriv_def (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    thetaMushDeriv p lambdas lambdal η =
      p.ΔT / (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) *
        (2 / (Real.sqrt Real.pi * Real.sqrt p.αM) * Real.exp (-(η ^ 2 / p.αM))) := by rfl

/-- First derivative of `thetaLiquidEqual` with respect to $\eta$. -/
noncomputable def thetaLiquidEqualDeriv (p : BoundaryTempParams) (lambdal η : ℝ) : ℝ :=
  (p.Ti - p.Tliq) / erfc (lambdal / Real.sqrt p.αL) *
    (2 / (Real.sqrt Real.pi * Real.sqrt p.αL) * Real.exp (-(η ^ 2 / p.αL)))
lemma thetaLiquidEqualDeriv_def (p : BoundaryTempParams) (lambdal η : ℝ) :
    thetaLiquidEqualDeriv p lambdal η = (p.Ti - p.Tliq) / erfc (lambdal / Real.sqrt p.αL) *
      (2 / (Real.sqrt Real.pi * Real.sqrt p.αL) * Real.exp (-(η ^ 2 / p.αL))) := by rfl

/-- Derivative of $\eta \mapsto \mathrm{erf}(\eta / \sqrt{\alpha})$ for $\alpha > 0$. -/
theorem hasDerivAt_erf_div_sqrt {α : ℝ} (hα : 0 < α) (η : ℝ) :
    HasDerivAt (fun z ↦ erf (z / Real.sqrt α))
      (2 / (Real.sqrt Real.pi * Real.sqrt α) * Real.exp (-(η ^ 2 / α))) η := by
  have hcomp := (hasDerivAt_erf (η / Real.sqrt α)).comp η
    ((hasDerivAt_id η).div_const (Real.sqrt α))
  change HasDerivAt (fun z ↦ erf (z / Real.sqrt α)) _ η at hcomp
  convert hcomp using 1; rw [div_pow, Real.sq_sqrt hα.le]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hα).ne']

/-- Derivative of $\eta \mapsto \exp(-\eta^2 / \alpha)$. -/
theorem hasDerivAt_exp_neg_sq_div (α η : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (-(z ^ 2 / α))) (-(2 * η / α) * Real.exp (-(η ^ 2 / α))) η := by
  have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * η) η := by simpa using hasDerivAt_pow 2 η
  have hneg : HasDerivAt (fun z ↦ -(z ^ 2 / α)) (-(2 * η / α)) η := (hsq.div_const α).neg
  simpa only [mul_comm (Real.exp _)] using hneg.exp

/-- First derivative identity for `thetaSolid`. -/
theorem hasDerivAt_thetaSolid (p : BoundaryTempParams) (lambdas η : ℝ) :
    HasDerivAt (thetaSolid p lambdas) (thetaSolidDeriv p lambdas η) η := by
  have h2 := (((hasDerivAt_erf_div_sqrt p.αS_pos η).const_mul (p.Tsol - p.T0)).div_const
    (erf (lambdas / Real.sqrt p.αS))).const_add p.T0
  convert h2 using 1 <;> [funext z; skip] <;>
    [rw [thetaSolid_def]; (rw [thetaSolidDeriv_def]; ring)]

/-- First derivative identity for `thetaSolidDeriv`. -/
theorem hasDerivAt_thetaSolidDeriv (p : BoundaryTempParams) (lambdas η : ℝ) :
    HasDerivAt (thetaSolidDeriv p lambdas) (-(2 * η / p.αS) * thetaSolidDeriv p lambdas η) η := by
  have h1 := (hasDerivAt_exp_neg_sq_div p.αS η).const_mul ((p.Tsol - p.T0) /
    erf (lambdas / Real.sqrt p.αS) * (2 / (Real.sqrt Real.pi * Real.sqrt p.αS)))
  convert h1 using 1 <;> [funext z; skip] <;> rw [thetaSolidDeriv_def] <;> ring

/-- `thetaSolid` satisfies $\alpha^{\mathrm{S}} \Theta'' + 2\eta \Theta' = 0$ on $\mathbb{R}$. -/
theorem thetaSolid_satisfies_ode (p : BoundaryTempParams) (lambdas η : ℝ) :
    p.αS * deriv (thetaSolidDeriv p lambdas) η + 2 * η * thetaSolidDeriv p lambdas η = 0 := by
  rw [(hasDerivAt_thetaSolidDeriv p lambdas η).deriv]; field_simp [p.αS_ne_zero]; ring

/-- First derivative identity for `thetaMush`. -/
theorem hasDerivAt_thetaMush (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    HasDerivAt (thetaMush p lambdas lambdal) (thetaMushDeriv p lambdas lambdal η) η := by
  have h2 := ((((hasDerivAt_erf_div_sqrt p.αM_pos η).sub_const
    (erf (lambdas / Real.sqrt p.αM))).const_mul p.ΔT).div_const
    (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))).const_add p.Tsol
  convert h2 using 1 <;> [funext z; skip] <;>
    [rw [thetaMush_def]; (rw [thetaMushDeriv_def]; ring)]

/-- First derivative identity for `thetaMushDeriv`. -/
theorem hasDerivAt_thetaMushDeriv (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    HasDerivAt (thetaMushDeriv p lambdas lambdal)
      (-(2 * η / p.αM) * thetaMushDeriv p lambdas lambdal η) η := by
  have h1 := (hasDerivAt_exp_neg_sq_div p.αM η).const_mul (p.ΔT /
    (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) *
      (2 / (Real.sqrt Real.pi * Real.sqrt p.αM)))
  convert h1 using 1 <;> [funext z; skip] <;> rw [thetaMushDeriv_def] <;> ring

/-- `thetaMush` satisfies $\alpha^{\mathrm{M}} \Theta'' + 2\eta \Theta' = 0$ on $\mathbb{R}$. -/
theorem thetaMush_satisfies_ode (p : BoundaryTempParams) (lambdas lambdal η : ℝ) :
    p.αM * deriv (thetaMushDeriv p lambdas lambdal) η +
      2 * η * thetaMushDeriv p lambdas lambdal η = 0 := by
  rw [(hasDerivAt_thetaMushDeriv p lambdas lambdal η).deriv]; field_simp [p.αM_ne_zero]; ring

/-- First derivative identity for `thetaLiquidEqual`. -/
theorem hasDerivAt_thetaLiquidEqual (p : BoundaryTempParams) (lambdal η : ℝ) :
    HasDerivAt (thetaLiquidEqual p lambdal) (thetaLiquidEqualDeriv p lambdal η) η := by
  have herfc : HasDerivAt (fun z ↦ erfc (z / Real.sqrt p.αL))
      (-(2 / (Real.sqrt Real.pi * Real.sqrt p.αL) * Real.exp (-(η ^ 2 / p.αL)))) η := by
    have hcomp := (hasDerivAt_erfc (η / Real.sqrt p.αL)).comp η
      ((hasDerivAt_id η).div_const (Real.sqrt p.αL))
    change HasDerivAt (fun z ↦ erfc (z / Real.sqrt p.αL)) _ η at hcomp
    convert hcomp using 1; rw [div_pow, Real.sq_sqrt p.αL_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr p.αL_pos).ne']
  have h1 := ((herfc.const_mul (p.Tliq - p.Ti)).div_const
    (erfc (lambdal / Real.sqrt p.αL))).const_add p.Ti
  convert h1 using 1 <;> [funext z; skip] <;>
    [rw [thetaLiquidEqual_def]; (rw [thetaLiquidEqualDeriv_def]; ring)]

/-- First derivative identity for `thetaLiquidEqualDeriv`. -/
theorem hasDerivAt_thetaLiquidEqualDeriv (p : BoundaryTempParams) (lambdal η : ℝ) :
    HasDerivAt (thetaLiquidEqualDeriv p lambdal)
      (-(2 * η / p.αL) * thetaLiquidEqualDeriv p lambdal η) η := by
  have h1 := (hasDerivAt_exp_neg_sq_div p.αL η).const_mul ((p.Ti - p.Tliq) /
    erfc (lambdal / Real.sqrt p.αL) * (2 / (Real.sqrt Real.pi * Real.sqrt p.αL)))
  convert h1 using 1 <;> [funext z; skip] <;> rw [thetaLiquidEqualDeriv_def] <;> ring

/-- `thetaLiquidEqual` satisfies $\alpha^{\mathrm{L}} \Theta'' + 2\eta \Theta' = 0$. -/
theorem thetaLiquidEqual_satisfies_ode (p : BoundaryTempParams) (lambdal η : ℝ) :
    p.αL * deriv (thetaLiquidEqualDeriv p lambdal) η +
      2 * η * thetaLiquidEqualDeriv p lambdal η = 0 := by
  rw [(hasDerivAt_thetaLiquidEqualDeriv p lambdal η).deriv]; field_simp [p.αL_ne_zero]; ring

/-- General integrating-factor classification of $C^2$ solutions to $\alpha y'' + 2\eta y' = 0$
on $[a, b]$ as affine functions of $\mathrm{erf}(\eta / \sqrt{\alpha})$. -/
theorem eq_affine_erf_of_ode {α a b : ℝ} (hα : 0 < α) (hab : a < b) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy1 : ∀ η ∈ Ioo a b, HasDerivAt y (y' η) η)
    (hy2 : ∀ η ∈ Ioo a b, DifferentiableAt ℝ y' η)
    (hode : ∀ η ∈ Ioo a b, α * deriv y' η + 2 * η * y' η = 0) :
    ∃ C D : ℝ, ∀ η ∈ Icc a b, y η = D + C * erf (η / Real.sqrt α) := by
  let g : ℝ → ℝ := fun η ↦ Real.exp (η ^ 2 / α) * y' η
  have hg_deriv : ∀ η ∈ Ioo a b, HasDerivAt g 0 η := fun η hη ↦ by
    have hexp := ((by simpa using hasDerivAt_pow 2 η :
      HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * η) η).div_const α).exp
    convert hexp.mul (hy2 η hη).hasDerivAt using 1
    rw [show deriv y' η = -(2 * η / α) * y' η by
      have := hode η hη; field_simp [hα.ne']; linarith]; ring
  let η0 : ℝ := (a + b) / 2
  have hη0 : η0 ∈ Ioo a b := ⟨by dsimp [η0]; linarith, by dsimp [η0]; linarith⟩
  let K : ℝ := g η0
  have hg_const : ∀ η ∈ Ioo a b, g η = K := fun η hη ↦ by
    have hsub : ∀ {u v : ℝ}, u ∈ Ioo a b → v ∈ Ioo a b → u ≤ v → g v = g u := fun hu hv huv ↦
      eq_of_continuousOn_deriv_zero huv
        (fun z hz ↦ (hg_deriv z ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩).continuousAt
          |>.continuousWithinAt)
        (fun z hz ↦ (hg_deriv z ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩).differentiableAt
          |>.differentiableWithinAt)
        (fun z hz ↦ (hg_deriv z ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩).deriv)
    rcases le_total η η0 with hle | hle
    · exact (hsub hη hη0 hle).symm
    · exact hsub hη0 hη hle
  let C : ℝ := K * (Real.sqrt Real.pi * Real.sqrt α / 2)
  have hdiff_deriv : ∀ η ∈ Ioo a b,
      HasDerivAt (fun z ↦ y z - C * erf (z / Real.sqrt α)) 0 η := fun η hη ↦ by
    convert (hy1 η hη).sub ((hasDerivAt_erf_div_sqrt hα η).const_mul C) using 1
    have hK : y' η = K * Real.exp (-(η ^ 2 / α)) := by
      have hgk := hg_const η hη; change Real.exp (η ^ 2 / α) * y' η = K at hgk
      rw [← hgk, Real.exp_neg, mul_comm (Real.exp (η ^ 2 / α)), mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    rw [hK]; simp only [C]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hα).ne']; ring
  have hcont_sub : ContinuousOn (fun z ↦ y z - C * erf (z / Real.sqrt α)) (Icc a b) :=
    hy_cont.sub
      (continuous_const.mul (continuous_erf.comp (continuous_id.div_const _))).continuousOn
  refine ⟨C, y a - C * erf (a / Real.sqrt α), fun η hη ↦ ?_⟩
  have heq := eq_of_continuousOn_deriv_zero hη.1 (hcont_sub.mono (Icc_subset_Icc_right hη.2))
    (fun z hz ↦
      (hdiff_deriv z ⟨hz.1, hz.2.trans_le hη.2⟩).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hdiff_deriv z ⟨hz.1, hz.2.trans_le hη.2⟩).deriv)
  linarith

/-- Uniqueness of the solid-region similarity ODE solution on $[0, \lambda^{\mathrm{S}}]$. -/
theorem eq_thetaSolid_of_ode (p : BoundaryTempParams) {lambdas : ℝ} (hs : 0 < lambdas)
    {y y' : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 lambdas))
    (hy1 : ∀ η ∈ Ioo 0 lambdas, HasDerivAt y (y' η) η)
    (hy2 : ∀ η ∈ Ioo 0 lambdas, DifferentiableAt ℝ y' η)
    (hode : ∀ η ∈ Ioo 0 lambdas, p.αS * deriv y' η + 2 * η * y' η = 0)
    (hbc0 : y 0 = p.T0) (hbcs : y lambdas = p.Tsol) :
    ∀ η ∈ Icc 0 lambdas, y η = thetaSolid p lambdas η := by
  obtain ⟨C, D, hCD⟩ := eq_affine_erf_of_ode p.αS_pos hs hy_cont hy1 hy2 hode
  have hD : D = p.T0 := by
    have := hCD 0 ⟨le_rfl, hs.le⟩; simpa [hbc0] using this.symm
  have herf_ne := (erf_pos (div_pos hs (Real.sqrt_pos.mpr p.αS_pos))).ne'
  have hC : C = (p.Tsol - p.T0) / erf (lambdas / Real.sqrt p.αS) := by
    have := hCD lambdas ⟨hs.le, le_rfl⟩; rw [hbcs, hD] at this; rw [eq_div_iff herf_ne]; linarith
  intro η hη; rw [hCD η hη, hD, hC, thetaSolid_def]; ring

/-- Uniqueness of the mushy ODE solution on $[\lambda^{\mathrm{S}}, \lambda^{\mathrm{L}}]$. -/
theorem eq_thetaMush_of_ode (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) {y y' : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc lambdas lambdal))
    (hy1 : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt y (y' η) η)
    (hy2 : ∀ η ∈ Ioo lambdas lambdal, DifferentiableAt ℝ y' η)
    (hode : ∀ η ∈ Ioo lambdas lambdal, p.αM * deriv y' η + 2 * η * y' η = 0)
    (hbcs : y lambdas = p.Tsol) (hbcl : y lambdal = p.Tliq) :
    ∀ η ∈ Icc lambdas lambdal, y η = thetaMush p lambdas lambdal η := by
  obtain ⟨C, D, hCD⟩ := eq_affine_erf_of_ode p.αM_pos hlam hy_cont hy1 hy2 hode
  have h1 := hCD lambdas ⟨le_rfl, hlam.le⟩; have h2 := hCD lambdal ⟨hlam.le, le_rfl⟩
  rw [hbcs] at h1; rw [hbcl] at h2
  have hdiff_ne := (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam
    (Real.sqrt_pos.mpr p.αM_pos)))).ne'
  have hC : C = p.ΔT / (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)) := by
    rw [eq_div_iff hdiff_ne, p.ΔT_def]; linarith
  intro η hη; rw [hCD η hη, show D = p.Tsol - C * erf (lambdas / Real.sqrt p.αM) by linarith,
    hC, thetaMush_def]; ring

/-- Uniqueness of the liquid-region ODE solution on $[\lambda^{\mathrm{L}}, \infty)$. -/
theorem eq_thetaLiquidEqual_of_ode (p : BoundaryTempParams) (lambdal : ℝ) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici lambdal)) (hy1 : ∀ η ∈ Ioi lambdal, HasDerivAt y (y' η) η)
    (hy2 : ∀ η ∈ Ioi lambdal, DifferentiableAt ℝ y' η)
    (hode : ∀ η ∈ Ioi lambdal, p.αL * deriv y' η + 2 * η * y' η = 0)
    (hbcl : y lambdal = p.Tliq) (hbc_inf : Tendsto y atTop (𝓝 p.Ti)) :
    ∀ η ∈ Ici lambdal, y η = thetaLiquidEqual p lambdal η := by
  have h_on_Icc : ∀ M : ℝ, lambdal < M →
      ∃ C D : ℝ, ∀ η ∈ Icc lambdal M, y η = D + C * erf (η / Real.sqrt p.αL) := fun M hM ↦
    eq_affine_erf_of_ode p.αL_pos hM (hy_cont.mono Icc_subset_Ici_self)
      (fun η hη ↦ hy1 η hη.1) (fun η hη ↦ hy2 η hη.1) (fun η hη ↦ hode η hη.1)
  obtain ⟨C1, D1, h1⟩ := h_on_Icc (lambdal + 1) (by linarith)
  have h_global : ∀ η ∈ Ici lambdal, y η = D1 + C1 * erf (η / Real.sqrt p.αL) := fun η hη ↦ by
    rcases le_or_gt η (lambdal + 1) with hle | hgt
    · exact h1 η ⟨hη, hle⟩
    · obtain ⟨C2, D2, h2⟩ := h_on_Icc η (by linarith)
      have h_eq0 :=
        (h1 lambdal ⟨le_rfl, by linarith⟩).symm.trans (h2 lambdal ⟨le_rfl, by linarith⟩)
      have h_eq1 := (h1 (lambdal + 1) ⟨by linarith, le_rfl⟩).symm.trans
        (h2 (lambdal + 1) ⟨by linarith, hgt.le⟩)
      have h_erf_ne := (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right
        (by linarith : lambdal < lambdal + 1) (Real.sqrt_pos.mpr p.αL_pos)))).ne'
      have hC_eq : C1 = C2 := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : (C1 - C2) * _ = 0)).resolve_right h_erf_ne)
      rw [h2 η ⟨hη, le_rfl⟩, hC_eq, show D1 = D2 by rw [hC_eq] at h_eq0; linarith]
  have h_tendsto : Tendsto (fun η : ℝ ↦ D1 + C1 * erf (η / Real.sqrt p.αL)) atTop
      (𝓝 (D1 + C1)) := by
    simpa only [mul_one] using (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_erf_atTop.comp (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr p.αL_pos)))) :
      Tendsto (fun η : ℝ ↦ D1 + C1 * erf (η / Real.sqrt p.αL)) atTop (𝓝 (D1 + C1 * 1)))
  have hDC : D1 + C1 = p.Ti := tendsto_nhds_unique h_tendsto (hbc_inf.congr'
    (by filter_upwards [eventually_ge_atTop lambdal] with η hη using h_global η hη))
  have hlam := h_global lambdal le_rfl; rw [hbcl] at hlam
  have hC1 : C1 = (p.Ti - p.Tliq) / erfc (lambdal / Real.sqrt p.αL) := by
    rw [eq_div_iff (erfc_pos _).ne', erfc_def]; linarith
  intro η hη; rw [h_global η hη, show D1 = p.Ti - C1 by linarith, hC1, thetaLiquidEqual_def,
    erfc_def, erfc_def]; ring

/-! ### 5. Melting Isotherm Similarity Coordinate -/

/-- Closed-form similarity coordinate $\lambda_m$ of the melting isotherm $T = T_m$. -/
noncomputable def lambdaMMatched (p : BoundaryTempParams) (lambdas lambdal : ℝ) : ℝ :=
  Real.sqrt p.αM * Real.erfInv (erf (lambdas / Real.sqrt p.αM) +
    ((p.Tm - p.Tsol) / p.ΔT) * (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM)))
lemma lambdaMMatched_def (p : BoundaryTempParams) (lambdas lambdal : ℝ) :
    lambdaMMatched p lambdas lambdal = Real.sqrt p.αM * Real.erfInv
      (erf (lambdas / Real.sqrt p.αM) + ((p.Tm - p.Tsol) / p.ΔT) *
        (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))) := by rfl

private lemma lambdaMMatched_arg_mem_Ioo (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) :
    (erf (lambdas / Real.sqrt p.αM) + ((p.Tm - p.Tsol) / p.ΔT) *
      (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))) ∈ Ioo (-1) 1 := by
  have hfrac_pos : 0 < (p.Tm - p.Tsol) / p.ΔT := div_pos (sub_pos.mpr p.hTm_lo) p.ΔT_pos
  have hfrac_lt : (p.Tm - p.Tsol) / p.ΔT < 1 := by
    rw [div_lt_one p.ΔT_pos, p.ΔT_def]; linarith [p.hTm_hi]
  have hdiff_pos := sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam
    (Real.sqrt_pos.mpr p.αM_pos)))
  exact ⟨by linarith [neg_one_lt_erf (lambdas / Real.sqrt p.αM), mul_pos hfrac_pos hdiff_pos],
    by linarith [erf_lt_one (lambdal / Real.sqrt p.αM),
      mul_lt_mul_of_pos_right hfrac_lt hdiff_pos]⟩

/-- Strict ordering $\lambda^{\mathrm{S}} < \lambda_m$ for $\lambda^{\mathrm{S}} <
\lambda^{\mathrm{L}}$. -/
theorem lambdas_lt_lambdaMMatched (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : lambdas < lambdaMMatched p lambdas lambdal := by
  rw [lambdaMMatched_def, ← div_lt_iff₀' (Real.sqrt_pos.mpr p.αM_pos),
    Real.lt_erfInv_iff (lambdaMMatched_arg_mem_Ioo p hlam)]
  linarith [mul_pos (div_pos (sub_pos.mpr p.hTm_lo) p.ΔT_pos)
    (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam (Real.sqrt_pos.mpr p.αM_pos))))]

/-- Strict ordering $\lambda_m < \lambda^{\mathrm{L}}$ for $\lambda^{\mathrm{S}} <
\lambda^{\mathrm{L}}$. -/
theorem lambdaMMatched_lt_lambdal (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : lambdaMMatched p lambdas lambdal < lambdal := by
  rw [lambdaMMatched_def, ← lt_div_iff₀' (Real.sqrt_pos.mpr p.αM_pos),
    Real.erfInv_lt_iff (lambdaMMatched_arg_mem_Ioo p hlam)]
  have hfrac_lt : (p.Tm - p.Tsol) / p.ΔT < 1 := by
    rw [div_lt_one p.ΔT_pos, p.ΔT_def]; linarith [p.hTm_hi]
  linarith [mul_lt_mul_of_pos_right hfrac_lt
    (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam (Real.sqrt_pos.mpr p.αM_pos))))]

@[simp] theorem thetaMush_lambdaMMatched (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) :
    thetaMush p lambdas lambdal (lambdaMMatched p lambdas lambdal) = p.Tm := by
  rw [thetaMush_def, lambdaMMatched_def, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr p.αM_pos).ne',
    Real.erf_erfInv (lambdaMMatched_arg_mem_Ioo p hlam)]
  have hdiff_ne := (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hlam
    (Real.sqrt_pos.mpr p.αM_pos)))).ne'
  field_simp [hdiff_ne, p.ΔT_ne_zero]; ring
@[simp] theorem matchedSimilarityTemp_lambdaMMatched (p : BoundaryTempParams)
    {lambdas lambdal : ℝ} (hlam : lambdas < lambdal) :
    matchedSimilarityTemp p lambdas lambdal (lambdaMMatched p lambdas lambdal) = p.Tm := by
  rw [matchedSimilarityTemp_of_mem p (lambdas_lt_lambdaMMatched p hlam).le
    (lambdaMMatched_lt_lambdal p hlam), thetaMush_lambdaMMatched p hlam]

/-- Unique characterization of $\lambda_m$ as the root of $\Theta^{\mathrm{M}}(\eta) = T_m$. -/
theorem existsUnique_thetaMush_eq_Tm (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) : ∃! η : ℝ, thetaMush p lambdas lambdal η = p.Tm :=
  ⟨lambdaMMatched p lambdas lambdal, thetaMush_lambdaMMatched p hlam, fun _ hη ↦
    (strictMono_thetaMush p hlam).injective (hη.trans (thetaMush_lambdaMMatched p hlam).symm)⟩

/-- Unique characterization of $\lambda_m$ as the sole root of $\Theta(\eta) = T_m$. -/
theorem existsUnique_matchedSimilarityTemp_eq_Tm (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) :
    ∃! η : ℝ, matchedSimilarityTemp p lambdas lambdal η = p.Tm :=
  ⟨lambdaMMatched p lambdas lambdal, matchedSimilarityTemp_lambdaMMatched p hlam, fun _ hη ↦
    (strictMono_matchedSimilarityTemp p hs hlam).injective
      (hη.trans (matchedSimilarityTemp_lambdaMMatched p hlam).symm)⟩

end Papers.arxiv_2608_00960
