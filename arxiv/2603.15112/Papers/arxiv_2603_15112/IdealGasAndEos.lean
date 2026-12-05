module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.LogarithmicMean
public import Papers.arxiv_2603_15112.Defs
public import Papers.arxiv_2603_15112.DiscreteBalanceLaw
public import Papers.arxiv_2603_15112.DiscreteGradient
public import Papers.arxiv_2603_15112.HelmholtzThermodynamics
public import Papers.arxiv_2603_15112.RealGasEuler
public import Papers.arxiv_2603_15112.RealGasKeepFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ideal-Gas Specialization, Ranocha Flux, Real-Gas EoS, and 3D Non-Vacuity

Formalization of Proposition 4 (Appendix D.4), the Helmholtz energy expressions of Appendix E
(ideal gas, Van der Waals, and Peng-Robinson), the CO2 material parameters of Table 1, and the
density-wave and Taylor-Green vortex initial conditions of Section 5 of `arXiv:2603.15112v1` under
standard Lean axioms, together with a joint 3D non-vacuity witness for `keepDGFlux_geos_keep` and
`keepDGFlux_satisfiesTadmorCondition`.

## Main declarations

- `idealGasHelmholtz`, `contDiffOn_idealGasHelmholtz`, `idealGas_pressure`,
  `idealGas_internalEnergy`, `idealGas_gibbs`, `idealGas_soundSpeedSq`,
  `idealGas_specificVolume_snd_deriv_pos`: ideal-gas Helmholtz EoS.
- `siadg_zero_pBeta_idealGas`, `siadg_zero_gBeta_idealGas`, `densityMean_siadg_idealGas`,
  `siadg_one_pBeta_idealGas`, `siadg_one_gBeta_idealGas`, `internalEnergyMean_siadg_idealGas`,
  `ranochaFlux`, `keepDGFlux_idealGas_eq_ranochaFlux`,
  `keepDGFlux_idealGas_eq_ranochaFlux_unit`: Proposition 4 (ideal-gas KEEP-DG flux equals the
  Ranocha flux).
- `vanDerWaalsHelmholtz`, `vdwA`, `vdwB`, `vdw_pressure`, `vdw_specificVolume_snd_deriv_pos`,
  `pengRobinsonHelmholtz`, `prA`, `prB`, `prAlpha`, `co2Params`, `dwInitialCondition`,
  `tgvInitialCondition`, `densityWave_kineticEnergy_const`: real-gas EoS, CO2 parameters, and
  benchmark initial conditions.
- `idealGas_geos_keep_nonvacuous_3d`: joint 3D non-vacuity instantiation of
  `keepDGFlux_geos_keep` and `keepDGFlux_satisfiesTadmorCondition`.

## Source correspondence

- `shortened_sections/fluxes.tex`: Proposition 4 (lines 191–194).
- `shortened_appendix/prop_prfs.tex`: Appendix D.4 (lines 55–95).
- `shortened_appendix/eos.tex`: Appendix E.
- `shortened_sections/experiments.tex`: `\label{tab:eosparams}`,
  `\label{eq:tgv_initial}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15112

open CompressibleEuler NumericalAnalysis.SummationByParts
open scoped InnerProductSpace Topology

/-! ### 1. Ideal-Gas Helmholtz Equation of State -/

/-- Specific Helmholtz free energy of an ideal gas:
`A(ρ, T) = -R̄ T (1 + log(T^(1/(γ - 1)) / ρ))`. -/
def idealGasHelmholtz (Rbar γ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Rbar * τ 1 * (1 + Real.log (τ 1 ^ (1 / (γ - 1)) / τ 0))

/-- Definitional unfolding lemma for `idealGasHelmholtz`. -/
theorem idealGasHelmholtz_def (Rbar γ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    idealGasHelmholtz Rbar γ τ =
      -Rbar * τ 1 * (1 + Real.log (τ 1 ^ (1 / (γ - 1)) / τ 0)) := by rfl

/-- Evaluation formula for `idealGasHelmholtz`. -/
@[simp, grind =]
theorem idealGasHelmholtz_apply (Rbar γ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    idealGasHelmholtz Rbar γ τ =
      -Rbar * τ 1 * (1 + Real.log (τ 1 ^ (1 / (γ - 1)) / τ 0)) := by rfl

private lemma idealGasHelmholtz_eqOn_pos (Rbar γ : ℝ) :
    Set.EqOn (idealGasHelmholtz Rbar γ)
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        -Rbar * τ 1 * (1 + (1 / (γ - 1)) * Real.log (τ 1) - Real.log (τ 0)))
      {τ | 0 < τ 0 ∧ 0 < τ 1} := fun τ hτ ↦ by
  rw [idealGasHelmholtz_apply, Real.log_div (Real.rpow_pos_of_pos hτ.2 _).ne' hτ.1.ne',
    Real.log_rpow hτ.2]
  ring

theorem isOpen_posThermoDomain :
    IsOpen {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ 0 ∧ 0 < τ 1} :=
  (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private lemma contDiffOn_idealGasLogForm (Rbar γ : ℝ) :
    ContDiffOn ℝ 2
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        -Rbar * τ 1 * (1 + (1 / (γ - 1)) * Real.log (τ 1) - Real.log (τ 0)))
      {τ | 0 < τ 0 ∧ 0 < τ 1} := fun τ hτ ↦ by
  have hp0 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.of_le le_top
  have hp1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.of_le le_top
  have hlog0 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (w 0)) τ :=
    (Real.contDiffAt_log.mpr hτ.1.ne').comp τ (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hp0
  have hlog1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (w 1)) τ :=
    (Real.contDiffAt_log.mpr hτ.2.ne').comp τ (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hp1
  exact ((contDiffAt_const.mul hp1).mul
    ((contDiffAt_const.add (contDiffAt_const.mul hlog1)).sub hlog0)).contDiffWithinAt

/-- `C^2` regularity of `idealGasHelmholtz` on the positive thermodynamic quadrant
`{τ | 0 < τ 0 ∧ 0 < τ 1}`. -/
theorem contDiffOn_idealGasHelmholtz (Rbar γ : ℝ) :
    ContDiffOn ℝ 2 (idealGasHelmholtz Rbar γ) {τ | 0 < τ 0 ∧ 0 < τ 1} :=
  (contDiffOn_idealGasLogForm Rbar γ).congr (idealGasHelmholtz_eqOn_pos Rbar γ)

private lemma vec2_mem_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    vec2 ρ T ∈ {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ 0 ∧ 0 < τ 1} := by
  simp [vec2_zero, vec2_one, hρ, hT]

private lemma differentiableAt_partialSpace_of_contDiffAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (hAt : ContDiffAt ℝ 2 g τ) :
    DifferentiableAt ℝ (partialSpace i g) τ := by
  have hfun : partialSpace i g =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ g :=
    funext fun w ↦ partialSpace_apply i g w
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i
    (1 : ℝ))).contDiff.contDiffAt.comp τ (hAt.fderiv_right (m := 1) (by norm_num))).differentiableAt
    one_ne_zero

private lemma partialSpace_zero_vec2_eq_of_hasDerivAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ T v : ℝ} (hg : DifferentiableAt ℝ g (vec2 ρ T))
    (hd : HasDerivAt (fun r ↦ g (vec2 r T)) v ρ) : partialSpace 0 g (vec2 ρ T) = v := by
  have hline : HasDerivAt (fun r ↦ vec2 r T) (EuclideanSpace.single (0 : Fin 2) 1) ρ := by
    have hfun : (fun r ↦ vec2 r T) =
        fun r ↦ r • EuclideanSpace.single (0 : Fin 2) 1 +
          T • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext r j; fin_cases j <;> simp
    rw [hfun]
    simpa using ((hasDerivAt_id' ρ).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (T • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt ρ hline
  change HasDerivAt (fun r ↦ g (vec2 r T)) _ ρ at hcomp
  rw [partialSpace_apply, ← hcomp.deriv, hd.deriv]

private lemma partialSpace_one_vec2_eq_of_hasDerivAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ T v : ℝ} (hg : DifferentiableAt ℝ g (vec2 ρ T))
    (hd : HasDerivAt (fun t ↦ g (vec2 ρ t)) v T) : partialSpace 1 g (vec2 ρ T) = v := by
  have hline : HasDerivAt (fun t ↦ vec2 ρ t) (EuclideanSpace.single (1 : Fin 2) 1) T := by
    have hfun : (fun t ↦ vec2 ρ t) =
        fun t ↦ ρ • EuclideanSpace.single (0 : Fin 2) 1 +
          t • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext t j; fin_cases j <;> simp
    rw [hfun]
    simpa using (((hasDerivAt_id' T).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (ρ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt T hline
  change HasDerivAt (fun t ↦ g (vec2 ρ t)) _ T at hcomp
  rw [partialSpace_apply, ← hcomp.deriv, hd.deriv]

private lemma partialSpace_zero_idealGasHelmholtz (Rbar γ : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) :
    partialSpace 0 (idealGasHelmholtz Rbar γ) (vec2 ρ T) = Rbar * T / ρ := by
  have hdiff : DifferentiableAt ℝ (idealGasHelmholtz Rbar γ) (vec2 ρ T) :=
    ((contDiffOn_idealGasHelmholtz Rbar γ).contDiffAt
      (isOpen_posThermoDomain.mem_nhds (vec2_mem_pos hρ hT))).differentiableAt (by norm_num)
  have hev : (fun r ↦ idealGasHelmholtz Rbar γ (vec2 r T)) =ᶠ[𝓝 ρ]
      fun r ↦ -Rbar * T * (1 + (1 / (γ - 1)) * Real.log T - Real.log r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    simpa [vec2_zero, vec2_one] using idealGasHelmholtz_eqOn_pos Rbar γ (vec2_mem_pos hr hT)
  have hd_log : HasDerivAt (fun r ↦ -Rbar * T * (1 + (1 / (γ - 1)) * Real.log T - Real.log r))
      (Rbar * T / ρ) ρ := by
    have h1 := ((hasDerivAt_const ρ (1 + (1 / (γ - 1)) * Real.log T)).fun_sub
      (Real.hasDerivAt_log hρ.ne')).const_mul (-Rbar * T)
    refine h1.congr_deriv ?_; field_simp [hρ.ne']; ring
  exact partialSpace_zero_vec2_eq_of_hasDerivAt hdiff (hd_log.congr_of_eventuallyEq hev)

private lemma partialSpace_one_idealGasHelmholtz (Rbar γ : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) :
    partialSpace 1 (idealGasHelmholtz Rbar γ) (vec2 ρ T) =
      -Rbar * (1 + (1 / (γ - 1)) * Real.log T - Real.log ρ) - Rbar / (γ - 1) := by
  have hdiff : DifferentiableAt ℝ (idealGasHelmholtz Rbar γ) (vec2 ρ T) :=
    ((contDiffOn_idealGasHelmholtz Rbar γ).contDiffAt
      (isOpen_posThermoDomain.mem_nhds (vec2_mem_pos hρ hT))).differentiableAt (by norm_num)
  have hev : (fun t ↦ idealGasHelmholtz Rbar γ (vec2 ρ t)) =ᶠ[𝓝 T]
      fun t ↦ -Rbar * t * (1 + (1 / (γ - 1)) * Real.log t - Real.log ρ) := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    simpa [vec2_zero, vec2_one] using idealGasHelmholtz_eqOn_pos Rbar γ (vec2_mem_pos hρ ht)
  have hd_log : HasDerivAt (fun t ↦ -Rbar * t * (1 + (1 / (γ - 1)) * Real.log t - Real.log ρ))
      (-Rbar * (1 + (1 / (γ - 1)) * Real.log T - Real.log ρ) - Rbar / (γ - 1)) T := by
    have h1 := ((hasDerivAt_id' T).const_mul (-Rbar)).fun_mul
      (((hasDerivAt_const T (1 : ℝ)).fun_add ((Real.hasDerivAt_log hT.ne').const_mul
        (1 / (γ - 1)))).fun_sub (hasDerivAt_const T (Real.log ρ)))
    refine h1.congr_deriv ?_; field_simp [hT.ne']; ring
  exact partialSpace_one_vec2_eq_of_hasDerivAt hdiff (hd_log.congr_of_eventuallyEq hev)

private lemma partialSpace_zero_zero_idealGasHelmholtz (Rbar γ : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) :
    partialSpace 0 (partialSpace 0 (idealGasHelmholtz Rbar γ)) (vec2 ρ T) =
      -Rbar * T / ρ ^ 2 := by
  have hdiff0 := differentiableAt_partialSpace_of_contDiffAt 0
    ((contDiffOn_idealGasHelmholtz Rbar γ).contDiffAt
      (isOpen_posThermoDomain.mem_nhds (vec2_mem_pos hρ hT)))
  have hev : (fun r ↦ partialSpace 0 (idealGasHelmholtz Rbar γ) (vec2 r T)) =ᶠ[𝓝 ρ]
      fun r ↦ Rbar * T * r⁻¹ := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    rw [partialSpace_zero_idealGasHelmholtz Rbar γ hr hT, div_eq_mul_inv]
  have hd : HasDerivAt (fun r ↦ partialSpace 0 (idealGasHelmholtz Rbar γ) (vec2 r T))
      (-Rbar * T / ρ ^ 2) ρ := by
    refine (((hasDerivAt_inv hρ.ne').const_mul (Rbar * T)).congr_deriv ?_).congr_of_eventuallyEq
      hev
    ring
  exact partialSpace_zero_vec2_eq_of_hasDerivAt hdiff0 hd

private lemma partialSpace_one_zero_idealGasHelmholtz (Rbar γ : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) :
    partialSpace 1 (partialSpace 0 (idealGasHelmholtz Rbar γ)) (vec2 ρ T) = Rbar / ρ := by
  have hdiff0 := differentiableAt_partialSpace_of_contDiffAt 0
    ((contDiffOn_idealGasHelmholtz Rbar γ).contDiffAt
      (isOpen_posThermoDomain.mem_nhds (vec2_mem_pos hρ hT)))
  have hev : (fun t ↦ partialSpace 0 (idealGasHelmholtz Rbar γ) (vec2 ρ t)) =ᶠ[𝓝 T]
      fun t ↦ Rbar * t / ρ := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    exact partialSpace_zero_idealGasHelmholtz Rbar γ hρ ht
  have hd : HasDerivAt (fun t ↦ partialSpace 0 (idealGasHelmholtz Rbar γ) (vec2 ρ t))
      (Rbar / ρ) T := by
    have h1 := (((hasDerivAt_id' T).const_mul Rbar).div_const ρ).congr_deriv (by
      rw [mul_one, div_eq_mul_inv])
    exact h1.congr_of_eventuallyEq hev
  exact partialSpace_one_vec2_eq_of_hasDerivAt hdiff0 hd

private lemma partialSpace_one_one_idealGasHelmholtz (Rbar γ : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) :
    partialSpace 1 (partialSpace 1 (idealGasHelmholtz Rbar γ)) (vec2 ρ T) =
      -Rbar / ((γ - 1) * T) := by
  have hdiff1 := differentiableAt_partialSpace_of_contDiffAt 1
    ((contDiffOn_idealGasHelmholtz Rbar γ).contDiffAt
      (isOpen_posThermoDomain.mem_nhds (vec2_mem_pos hρ hT)))
  have hev : (fun t ↦ partialSpace 1 (idealGasHelmholtz Rbar γ) (vec2 ρ t)) =ᶠ[𝓝 T]
      fun t ↦ -Rbar * (1 + (1 / (γ - 1)) * Real.log t - Real.log ρ) - Rbar / (γ - 1) := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    exact partialSpace_one_idealGasHelmholtz Rbar γ hρ ht
  have hd : HasDerivAt (fun t ↦ partialSpace 1 (idealGasHelmholtz Rbar γ) (vec2 ρ t))
      (-Rbar / ((γ - 1) * T)) T := by
    have h1 := (((((hasDerivAt_const T (1 : ℝ)).fun_add
      ((Real.hasDerivAt_log hT.ne').const_mul (1 / (γ - 1)))).fun_sub
        (hasDerivAt_const T (Real.log ρ))).const_mul (-Rbar)).fun_sub
          (hasDerivAt_const T (Rbar / (γ - 1)))).congr_deriv (by
      rw [zero_add, sub_zero, sub_zero, one_div, ← mul_inv, ← div_eq_mul_inv])
    exact h1.congr_of_eventuallyEq hev
  exact partialSpace_one_vec2_eq_of_hasDerivAt hdiff1 hd

/-- Ideal-gas thermal equation of state `p(ρ, T) = ρ R̄ T`. -/
theorem idealGas_pressure (Rbar γ : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    helmholtzPressure (idealGasHelmholtz Rbar γ) (vec2 ρ T) = ρ * Rbar * T := by
  rw [helmholtzPressure_apply, vec2_zero, partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT]
  field_simp [hρ.ne']

/-- Ideal-gas caloric equation of state `e(ρ, T) = R̄ T / (γ - 1)`. -/
theorem idealGas_internalEnergy (Rbar γ : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hγ : γ ≠ 1) :
    helmholtzInternalEnergy (idealGasHelmholtz Rbar γ) (vec2 ρ T) = Rbar * T / (γ - 1) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [helmholtzInternalEnergy_apply, vec2_one, partialSpace_one_idealGasHelmholtz Rbar γ hρ hT,
    idealGasHelmholtz_eqOn_pos Rbar γ (vec2_mem_pos hρ hT)]
  dsimp only; rw [vec2_zero, vec2_one]; field_simp [hγ1]; ring

/-- Ideal-gas specific Gibbs free energy `g(ρ, T) = -(R̄ T / (γ - 1)) log T + R̄ T log ρ`. -/
theorem idealGas_gibbs (Rbar γ : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hγ : γ ≠ 1) :
    helmholtzGibbs (idealGasHelmholtz Rbar γ) (vec2 ρ T) =
      -(Rbar * T / (γ - 1)) * Real.log T + Rbar * T * Real.log ρ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [helmholtzGibbs_apply, vec2_zero, partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
    idealGasHelmholtz_eqOn_pos Rbar γ (vec2_mem_pos hρ hT)]
  dsimp only; rw [vec2_zero, vec2_one]; field_simp [hρ.ne', hγ1]; ring

/-- Ideal-gas squared speed of sound `c²(ρ, T) = γ R̄ T`. -/
theorem idealGas_soundSpeedSq (Rbar γ : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hγ : γ ≠ 1) :
    helmholtzSoundSpeedSq (idealGasHelmholtz Rbar γ) (vec2 ρ T) = γ * Rbar * T := by
  rw [helmholtzSoundSpeedSq_apply, vec2_zero, partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
    partialSpace_zero_zero_idealGasHelmholtz Rbar γ hρ hT,
    partialSpace_one_zero_idealGasHelmholtz Rbar γ hρ hT,
    partialSpace_one_one_idealGasHelmholtz Rbar γ hρ hT]
  by_cases hR : Rbar = 0
  · subst hR; simp
  · have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
    field_simp [hρ.ne', hT.ne', hR, hγ1]; ring

/-- Thermodynamic stability of the ideal-gas Helmholtz energy: `∂²A/∂(1/ρ)² > 0` for `ρ, T, R̄ > 0`.
-/
theorem idealGas_specificVolume_snd_deriv_pos {Rbar γ ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hR : 0 < Rbar) (hγ : γ ≠ 1) :
    0 < deriv (deriv (specificVolumeHelmholtz (idealGasHelmholtz Rbar γ) T)) ρ⁻¹ := by
  have _ := hγ
  rw [snd_deriv_specificVolumeHelmholtz isOpen_posThermoDomain (contDiffOn_idealGasHelmholtz Rbar γ)
    (vec2_mem_pos hρ hT) hρ.ne', partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
    partialSpace_zero_zero_idealGasHelmholtz Rbar γ hρ hT]
  have hsimp : ρ ^ 3 * (2 * (Rbar * T / ρ) + ρ * (-Rbar * T / ρ ^ 2)) = ρ ^ 2 * Rbar * T := by
    field_simp [hρ.ne']; ring
  rw [hsimp]
  positivity

/-! ### 2. Proposition 4: Ideal-Gas Behavior and the Ranocha Flux -/

private lemma pBeta_idealGas_eq (Rbar γ : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    pBetaOfRhoBeta (idealGasHelmholtz Rbar γ) (vec2 ρ T⁻¹) = ρ * Rbar := by
  rw [pBetaOfRhoBeta_apply, rhoBetaToRhoT_vec2, inv_inv, vec2_one, idealGas_pressure Rbar γ hρ hT]
  field_simp [hT.ne']

private lemma gBeta_idealGas_eq (Rbar γ : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hγ : γ ≠ 1) :
    gBetaOfRhoBeta (idealGasHelmholtz Rbar γ) (vec2 ρ T⁻¹) =
      -(Rbar / (γ - 1)) * Real.log T + Rbar * Real.log ρ := by
  rw [gBetaOfRhoBeta_apply, rhoBetaToRhoT_vec2, inv_inv, vec2_one,
    idealGas_gibbs Rbar γ hρ hT hγ]
  field_simp [hT.ne']

private lemma gBeta_idealGas_one (Rbar : ℝ) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    gBetaOfRhoBeta (idealGasHelmholtz Rbar 1) (vec2 ρ T⁻¹) = Rbar * Real.log ρ := by
  rw [gBetaOfRhoBeta_apply, rhoBetaToRhoT_vec2, inv_inv, vec2_one, helmholtzGibbs_apply,
    vec2_zero, partialSpace_zero_idealGasHelmholtz Rbar 1 hρ hT,
    idealGasHelmholtz_eqOn_pos Rbar 1 (vec2_mem_pos hρ hT)]
  dsimp only; rw [vec2_zero, vec2_one]
  simp only [sub_self, div_zero, zero_mul, add_zero]
  field_simp [hρ.ne', hT.ne']; ring

/-- `ρ`-component of `siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ))` equals `R̄`
(`shortened_appendix/prop_prfs.tex:69-73`). -/
theorem siadg_zero_pBeta_idealGas (Rbar γ : ℝ) {ρ₁ ρ₂ T₁ T₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹) 0 = Rbar := by
  have hd : ∀ ρ T : ℝ, 0 < ρ → 0 < T →
      partialSpace 0 (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ T⁻¹) = Rbar :=
    fun ρ T hρ hT ↦ by
    rw [partialSpace_zero_pBetaOfRhoBeta isOpen_posThermoDomain
      (contDiffOn_idealGasHelmholtz Rbar γ) (vec2_mem_pos hρ hT) hT.ne',
      partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
      partialSpace_zero_zero_idealGasHelmholtz Rbar γ hρ hT]
    field_simp [hρ.ne', hT.ne']; ring
  rw [siadg_zero_apply]; simp only [vec2_zero, vec2_one]
  by_cases hρ : ρ₁ = ρ₂
  · simp only [hρ, ↓reduceIte]; rw [hd ρ₂ T₁ hρ₂ hT₁, hd ρ₂ T₂ hρ₂ hT₂]; ring
  · simp only [hρ, ↓reduceIte, pBeta_idealGas_eq Rbar γ hρ₂ hT₁, pBeta_idealGas_eq Rbar γ hρ₁ hT₁,
      pBeta_idealGas_eq Rbar γ hρ₂ hT₂, pBeta_idealGas_eq Rbar γ hρ₁ hT₂]
    field_simp [sub_ne_zero.mpr (Ne.symm hρ)]; ring

/-- `ρ`-component of `siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ))` equals
`R̄ / Real.logarithmicMean ρ₁ ρ₂` (`shortened_appendix/prop_prfs.tex:74-79`). -/
theorem siadg_zero_gBeta_idealGas (Rbar γ : ℝ) {ρ₁ ρ₂ T₁ T₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹) 0 =
      Rbar / Real.logarithmicMean ρ₁ ρ₂ := by
  have hd : ∀ ρ T : ℝ, 0 < ρ → 0 < T →
      partialSpace 0 (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ T⁻¹) = Rbar / ρ :=
    fun ρ T hρ hT ↦ by
    rw [partialSpace_zero_gBetaOfRhoBeta isOpen_posThermoDomain
      (contDiffOn_idealGasHelmholtz Rbar γ) (vec2_mem_pos hρ hT) hT.ne',
      partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
      partialSpace_zero_zero_idealGasHelmholtz Rbar γ hρ hT]
    field_simp [hρ.ne', hT.ne']; ring
  rw [siadg_zero_apply]; simp only [vec2_zero, vec2_one]
  by_cases hρ : ρ₁ = ρ₂
  · subst hρ
    simp only [↓reduceIte]; rw [Real.logarithmicMean_self hρ₁.le, hd ρ₁ T₁ hρ₁ hT₁,
      hd ρ₁ T₂ hρ₁ hT₂]; ring
  · have hlog : Real.log ρ₁ - Real.log ρ₂ ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hρ (Real.log_injOn_pos hρ₁ hρ₂ h)
    rw [Real.logarithmicMean_of_pos_ne hρ₁ hρ₂ hρ]
    by_cases hγ : γ = 1
    · subst hγ
      simp only [hρ, ↓reduceIte, gBeta_idealGas_one Rbar hρ₂ hT₁, gBeta_idealGas_one Rbar hρ₁ hT₁,
        gBeta_idealGas_one Rbar hρ₂ hT₂, gBeta_idealGas_one Rbar hρ₁ hT₂]
      field_simp [sub_ne_zero.mpr (Ne.symm hρ), hlog]; ring
    · simp only [hρ, ↓reduceIte, gBeta_idealGas_eq Rbar γ hρ₂ hT₁ hγ,
        gBeta_idealGas_eq Rbar γ hρ₁ hT₁ hγ, gBeta_idealGas_eq Rbar γ hρ₂ hT₂ hγ,
        gBeta_idealGas_eq Rbar γ hρ₁ hT₂ hγ]
      field_simp [sub_ne_zero.mpr (Ne.symm hρ), hlog]; ring

/-- For the ideal-gas EoS and SIADG, the KEEP-DG density mean `densityMean` equals the logarithmic
mean `Real.logarithmicMean (consDensity u₁) (consDensity u₂)`
(`shortened_appendix/prop_prfs.tex:80-83`). -/
theorem densityMean_siadg_idealGas {d : ℕ} {Rbar γ : ℝ} (hR : Rbar ≠ 0)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ₁ : 0 < consDensity u₁) (hρ₂ : 0 < consDensity u₂)
    (hT₁ : 0 < T u₁) (hT₂ : 0 < T u₂) :
    densityMean (siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)))
      (siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ))) T u₁ u₂ =
      Real.logarithmicMean (consDensity u₁) (consDensity u₂) := by
  rw [densityMean_apply, rhoBetaOfState_apply, rhoBetaOfState_apply,
    siadg_zero_pBeta_idealGas Rbar γ hρ₁ hρ₂ hT₁ hT₂,
    siadg_zero_gBeta_idealGas Rbar γ hρ₁ hρ₂ hT₁ hT₂]
  have hlm : Real.logarithmicMean (consDensity u₁) (consDensity u₂) ≠ 0 :=
    (Real.logarithmicMean_pos hρ₁ hρ₂).ne'
  field_simp [hR, hlm]

/-- `β`-component of `siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ))` vanishes identically on
positive states (`shortened_appendix/prop_prfs.tex:84`). -/
theorem siadg_one_pBeta_idealGas (Rbar γ : ℝ) {ρ₁ ρ₂ T₁ T₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹) 1 = 0 := by
  have hd : ∀ ρ T : ℝ, 0 < ρ → 0 < T →
      partialSpace 1 (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ T⁻¹) = 0 :=
    fun ρ T hρ hT ↦ by
    rw [partialSpace_one_pBetaOfRhoBeta isOpen_posThermoDomain (contDiffOn_idealGasHelmholtz Rbar γ)
      (vec2_mem_pos hρ hT) hT.ne', partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
      partialSpace_one_zero_idealGasHelmholtz Rbar γ hρ hT]
    field_simp [hρ.ne']; ring
  rw [siadg_one_apply]; simp only [vec2_zero, vec2_one]
  by_cases hT : T₁⁻¹ = T₂⁻¹
  · have heq : T₁ = T₂ := inv_inj.mp hT
    subst heq
    simp only [↓reduceIte]; rw [hd ρ₁ T₁ hρ₁ hT₁, hd ρ₂ T₁ hρ₂ hT₁]; ring
  · simp only [hT, ↓reduceIte]
    rw [pBeta_idealGas_eq Rbar γ hρ₁ hT₂, pBeta_idealGas_eq Rbar γ hρ₁ hT₁,
      pBeta_idealGas_eq Rbar γ hρ₂ hT₂, pBeta_idealGas_eq Rbar γ hρ₂ hT₁]
    ring

/-- `β`-component of `siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ))` equals
`(R̄ / (γ - 1)) / Real.logarithmicMean T₁⁻¹ T₂⁻¹`
(`shortened_appendix/prop_prfs.tex:85-89`). -/
theorem siadg_one_gBeta_idealGas (Rbar γ : ℝ) {ρ₁ ρ₂ T₁ T₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹) 1 =
      (Rbar / (γ - 1)) / Real.logarithmicMean T₁⁻¹ T₂⁻¹ := by
  have hd : ∀ ρ T : ℝ, 0 < ρ → 0 < T →
      partialSpace 1 (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ)) (vec2 ρ T⁻¹) =
        Rbar * T / (γ - 1) := fun ρ T hρ hT ↦ by
    rw [partialSpace_one_gBetaOfRhoBeta isOpen_posThermoDomain (contDiffOn_idealGasHelmholtz Rbar γ)
      (vec2_mem_pos hρ hT) hT.ne', idealGasHelmholtz_eqOn_pos Rbar γ (vec2_mem_pos hρ hT)]
    dsimp only
    rw [vec2_zero, vec2_one, partialSpace_one_idealGasHelmholtz Rbar γ hρ hT,
      partialSpace_zero_idealGasHelmholtz Rbar γ hρ hT,
      partialSpace_one_zero_idealGasHelmholtz Rbar γ hρ hT]
    field_simp [hρ.ne']; ring
  rw [siadg_one_apply]; simp only [vec2_zero, vec2_one]
  by_cases hβ : T₁⁻¹ = T₂⁻¹
  · have hT : T₁ = T₂ := inv_inj.mp hβ
    subst hT
    simp only [↓reduceIte]
    rw [hd ρ₁ T₁ hρ₁ hT₁, hd ρ₂ T₁ hρ₂ hT₁, Real.logarithmicMean_self (inv_pos.mpr hT₁).le]
    field_simp [hT₁.ne']; ring
  · by_cases hγ : γ = 1
    · subst hγ
      simp only [hβ, ↓reduceIte, gBeta_idealGas_one Rbar hρ₁ hT₂, gBeta_idealGas_one Rbar hρ₁ hT₁,
        gBeta_idealGas_one Rbar hρ₂ hT₂, gBeta_idealGas_one Rbar hρ₂ hT₁]
      simp
    · simp only [hβ, ↓reduceIte, gBeta_idealGas_eq Rbar γ hρ₁ hT₂ hγ,
        gBeta_idealGas_eq Rbar γ hρ₁ hT₁ hγ, gBeta_idealGas_eq Rbar γ hρ₂ hT₂ hγ,
        gBeta_idealGas_eq Rbar γ hρ₂ hT₁ hγ,
        Real.logarithmicMean_of_pos_ne (inv_pos.mpr hT₁) (inv_pos.mpr hT₂) hβ, Real.log_inv]
      have hlog : Real.log T₁ - Real.log T₂ ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hβ (by rw [Real.log_injOn_pos hT₁ hT₂ h])
      have hTne : T₁ - T₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hβ (by rw [h])
      have hT21 : T₂ - T₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hTne (by linarith)
      have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
      field_simp [hT₁.ne', hT₂.ne', hTne, hT21, hlog, hγ1]; ring

/-- For the ideal-gas EoS and SIADG, the KEEP-DG specific internal-energy mean `internalEnergyMean`
equals `(R̄ / (γ - 1)) / Real.logarithmicMean (T u₁)⁻¹ (T u₂)⁻¹`
(`shortened_appendix/prop_prfs.tex:85-92`). -/
theorem internalEnergyMean_siadg_idealGas {d : ℕ} (Rbar γ : ℝ)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ₁ : 0 < consDensity u₁) (hρ₂ : 0 < consDensity u₂)
    (hT₁ : 0 < T u₁) (hT₂ : 0 < T u₂) :
    internalEnergyMean (siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)))
      (siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ))) T u₁ u₂ =
      (Rbar / (γ - 1)) / Real.logarithmicMean (T u₁)⁻¹ (T u₂)⁻¹ := by
  rw [internalEnergyMean_apply, rhoBetaOfState_apply, rhoBetaOfState_apply,
    siadg_one_gBeta_idealGas Rbar γ hρ₁ hρ₂ hT₁ hT₂,
    siadg_one_pBeta_idealGas Rbar γ hρ₁ hρ₂ hT₁ hT₂]
  simp

/-- Ideal-gas relation `(T w)⁻¹ = R̄ * ρ(w) / p(w)` (`shortened_appendix/prop_prfs.tex:90-92`). -/
theorem inv_temp_eq_idealGas_ratio {d : ℕ} {Rbar : ℝ} (hR : 0 < Rbar)
    {p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {w : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : 0 < consDensity w) (hT : 0 < T w)
    (hp : p w = consDensity w * Rbar * T w) :
    (T w)⁻¹ = Rbar * consDensity w / p w := by
  rw [hp]
  field_simp [hρ.ne', hR.ne', hT.ne']

/-- Internal-energy mean written in `(ρ, p)` variables (`shortened_appendix/prop_prfs.tex:92`). -/
theorem internalEnergyMean_siadg_idealGas_eq_pressure_ratio {d : ℕ} {Rbar γ : ℝ} (hR : 0 < Rbar)
    (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ₁ : 0 < consDensity u₁) (hρ₂ : 0 < consDensity u₂)
    (hT₁ : 0 < T u₁) (hT₂ : 0 < T u₂)
    (hp₁ : p u₁ = consDensity u₁ * Rbar * T u₁)
    (hp₂ : p u₂ = consDensity u₂ * Rbar * T u₂) :
    internalEnergyMean (siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)))
      (siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ))) T u₁ u₂ =
      (Rbar / (γ - 1)) /
        Real.logarithmicMean (Rbar * consDensity u₁ / p u₁) (Rbar * consDensity u₂ / p u₂) := by
  rw [internalEnergyMean_siadg_idealGas Rbar γ T hρ₁ hρ₂ hT₁ hT₂,
    inv_temp_eq_idealGas_ratio hR hρ₁ hT₁ hp₁,
    inv_temp_eq_idealGas_ratio hR hρ₂ hT₂ hp₂]

/-- Ranocha entropy- and kinetic-energy-preserving numerical flux for an ideal gas
(`shortened_sections/fluxes.tex:191-193`, `shortened_appendix/prop_prfs.tex:94`). -/
def ranochaFlux {d : ℕ} (Rbar γ : ℝ) (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  let fRho := Real.logarithmicMean (consDensity u) (consDensity v) *
    avg (fun w ↦ consVelocity w i) u v
  let fMom := fRho • avg consVelocity u v + avg p u v • EuclideanSpace.single i 1
  let fEng := fRho * ((Rbar / (γ - 1)) / Real.logarithmicMean (T u)⁻¹ (T v)⁻¹ +
      ‖avg consVelocity u v‖ ^ 2 - (1 / 2 : ℝ) * avg (fun w ↦ ‖consVelocity w‖ ^ 2) u v) +
    (2 * avg (fun w ↦ consVelocity w i) u v * avg p u v -
      avg (fun w ↦ consVelocity w i * p w) u v)
  consVec fRho fMom fEng

/-- Evaluation formula for `ranochaFlux`. -/
theorem ranochaFlux_apply {d : ℕ} (Rbar γ : ℝ) (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (i : Fin d) (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    ranochaFlux Rbar γ p T i u v =
      let fRho := Real.logarithmicMean (consDensity u) (consDensity v) *
        avg (fun w ↦ consVelocity w i) u v
      consVec fRho (fRho • avg consVelocity u v + avg p u v • EuclideanSpace.single i 1)
        (fRho * ((Rbar / (γ - 1)) / Real.logarithmicMean (T u)⁻¹ (T v)⁻¹ +
            ‖avg consVelocity u v‖ ^ 2 - (1 / 2 : ℝ) * avg (fun w ↦ ‖consVelocity w‖ ^ 2) u v) +
          (2 * avg (fun w ↦ consVelocity w i) u v * avg p u v -
            avg (fun w ↦ consVelocity w i * p w) u v)) := by rfl

/-- Density component of `ranochaFlux`. -/
@[simp, grind =]
theorem ranochaFlux_density {d : ℕ} (Rbar γ : ℝ) (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (i : Fin d) (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    consDensity (ranochaFlux Rbar γ p T i u v) =
      Real.logarithmicMean (consDensity u) (consDensity v) *
        avg (fun w ↦ consVelocity w i) u v := by
  rw [ranochaFlux_apply, consDensity_consVec]

/-- Momentum component of `ranochaFlux`. -/
@[simp, grind =]
theorem ranochaFlux_momentum {d : ℕ} (Rbar γ : ℝ) (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (i : Fin d) (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    consMomentum (ranochaFlux Rbar γ p T i u v) =
      consDensity (ranochaFlux Rbar γ p T i u v) • avg consVelocity u v +
        avg p u v • EuclideanSpace.single i 1 := by
  rw [ranochaFlux_apply, consMomentum_consVec, consDensity_consVec]

/-- Total-energy component of `ranochaFlux`. -/
@[simp, grind =]
theorem ranochaFlux_totalEnergy {d : ℕ} (Rbar γ : ℝ) (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (i : Fin d) (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy (ranochaFlux Rbar γ p T i u v) =
      consDensity (ranochaFlux Rbar γ p T i u v) *
          ((Rbar / (γ - 1)) / Real.logarithmicMean (T u)⁻¹ (T v)⁻¹ +
            ‖avg consVelocity u v‖ ^ 2 -
            (1 / 2 : ℝ) * avg (fun w ↦ ‖consVelocity w‖ ^ 2) u v) +
        (2 * avg (fun w ↦ consVelocity w i) u v * avg p u v -
          avg (fun w ↦ consVelocity w i * p w) u v) := by
  rw [ranochaFlux_apply, consTotalEnergy_consVec, consDensity_consVec]

/-- **Proposition 4 (Ideal gas behavior)**: for the ideal-gas EoS and SIADG, `keepDGFlux` agrees
identically with the Ranocha flux `ranochaFlux` for all `R̄ > 0`, `γ > 1`
(`shortened_sections/fluxes.tex:191-193`, `shortened_appendix/prop_prfs.tex:94`). -/
theorem keepDGFlux_idealGas_eq_ranochaFlux {d : ℕ} {Rbar γ : ℝ} (hR : 0 < Rbar) (hγ : 1 < γ)
    (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ₁ : 0 < consDensity u₁) (hρ₂ : 0 < consDensity u₂)
    (hT₁ : 0 < T u₁) (hT₂ : 0 < T u₂) :
    keepDGFlux p (siadg (pBetaOfRhoBeta (idealGasHelmholtz Rbar γ)))
        (siadg (gBetaOfRhoBeta (idealGasHelmholtz Rbar γ))) T i u₁ u₂ =
      ranochaFlux Rbar γ p T i u₁ u₂ := by
  have _ := hγ
  apply (consEquiv d).symm.injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← consDensity_def, ← consDensity_def, keepDGFlux_density, ranochaFlux_density,
      densityMean_siadg_idealGas hR.ne' T hρ₁ hρ₂ hT₁ hT₂]
  · rw [← consMomentum_def, ← consMomentum_def, keepDGFlux_momentum, ranochaFlux_momentum,
      keepDGFlux_density, ranochaFlux_density,
      densityMean_siadg_idealGas hR.ne' T hρ₁ hρ₂ hT₁ hT₂]
  · rw [← consTotalEnergy_def, ← consTotalEnergy_def, keepDGFlux_totalEnergy,
      ranochaFlux_totalEnergy, keepDGFlux_density, ranochaFlux_density,
      densityMean_siadg_idealGas hR.ne' T hρ₁ hρ₂ hT₁ hT₂,
      internalEnergyMean_siadg_idealGas Rbar γ T hρ₁ hρ₂ hT₁ hT₂]
    ring

/-- Unit-normalized (`R̄ = 1`) specialization of Proposition 4
(`shortened_appendix/prop_prfs.tex:94`). -/
theorem keepDGFlux_idealGas_eq_ranochaFlux_unit {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ₁ : 0 < consDensity u₁) (hρ₂ : 0 < consDensity u₂)
    (hT₁ : 0 < T u₁) (hT₂ : 0 < T u₂) :
    keepDGFlux p (siadg (pBetaOfRhoBeta (idealGasHelmholtz 1 γ)))
        (siadg (gBetaOfRhoBeta (idealGasHelmholtz 1 γ))) T i u₁ u₂ =
      ranochaFlux 1 γ p T i u₁ u₂ :=
  keepDGFlux_idealGas_eq_ranochaFlux zero_lt_one hγ p T i hρ₁ hρ₂ hT₁ hT₂

/-! ### 3. Van der Waals EoS, Peng-Robinson EoS, CO2 Parameters, and Initial Conditions -/

/-- Van der Waals attraction parameter `a = (27/64) R̄² Tc² / pc`
(`shortened_appendix/eos.tex:18`). -/
def vdwA (Rbar Tc pc : ℝ) : ℝ := (27 / 64 : ℝ) * Rbar ^ 2 * Tc ^ 2 / pc

@[simp, grind =]
theorem vdwA_apply (Rbar Tc pc : ℝ) : vdwA Rbar Tc pc = (27 / 64 : ℝ) * Rbar ^ 2 * Tc ^ 2 / pc :=
  by rfl

/-- Van der Waals co-volume parameter `b = (1/8) R̄ Tc / pc`
(`shortened_appendix/eos.tex:18`). -/
def vdwB (Rbar Tc pc : ℝ) : ℝ := (1 / 8 : ℝ) * Rbar * Tc / pc

@[simp, grind =]
theorem vdwB_apply (Rbar Tc pc : ℝ) : vdwB Rbar Tc pc = (1 / 8 : ℝ) * Rbar * Tc / pc := by rfl

/-- Specific Helmholtz energy of the Van der Waals EoS (`shortened_appendix/eos.tex:14`):
`A(ρ, T) = -R̄ T (1 + log((1 - ρ b) T^(ς / 2) / ρ)) - a ρ`. -/
def vanDerWaalsHelmholtz (Rbar a b ς : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Rbar * τ 1 * (1 + Real.log ((1 - τ 0 * b) * τ 1 ^ (ς / 2) / τ 0)) - a * τ 0

@[simp, grind =]
theorem vanDerWaalsHelmholtz_apply (Rbar a b ς : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    vanDerWaalsHelmholtz Rbar a b ς τ =
      -Rbar * τ 1 * (1 + Real.log ((1 - τ 0 * b) * τ 1 ^ (ς / 2) / τ 0)) - a * τ 0 := by rfl

private lemma vanDerWaalsHelmholtz_eqOn_pos (Rbar a b ς : ℝ) :
    Set.EqOn (vanDerWaalsHelmholtz Rbar a b ς)
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        -Rbar * τ 1 * (1 + Real.log (1 - τ 0 * b) + (ς / 2) * Real.log (τ 1) - Real.log (τ 0)) -
          a * τ 0)
      {τ | 0 < τ 0 ∧ 0 < 1 - τ 0 * b ∧ 0 < τ 1} := fun τ hτ ↦ by
  rw [vanDerWaalsHelmholtz_apply,
    Real.log_div (mul_pos hτ.2.1 (Real.rpow_pos_of_pos hτ.2.2 _)).ne' hτ.1.ne',
    Real.log_mul hτ.2.1.ne' (Real.rpow_pos_of_pos hτ.2.2 _).ne', Real.log_rpow hτ.2.2]
  ring

private lemma isOpen_vdwDomain (b : ℝ) :
    IsOpen {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ 0 ∧ 0 < 1 - τ 0 * b ∧ 0 < τ 1} := by
  have h1 : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ 0} :=
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h2 : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | 0 < 1 - τ 0 * b} :=
    isOpen_Ioi.preimage (continuous_const.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.mul continuous_const))
  have h3 : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ 1} :=
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact h1.inter (h2.inter h3)

/-- `C^2` regularity of `vanDerWaalsHelmholtz` on `{τ | 0 < τ 0 ∧ 0 < 1 - τ 0 * b ∧ 0 < τ 1}`. -/
theorem contDiffOn_vanDerWaalsHelmholtz (Rbar a b ς : ℝ) :
    ContDiffOn ℝ 2 (vanDerWaalsHelmholtz Rbar a b ς)
      {τ | 0 < τ 0 ∧ 0 < 1 - τ 0 * b ∧ 0 < τ 1} := by
  refine ContDiffOn.congr (fun τ hτ ↦ ?_) (vanDerWaalsHelmholtz_eqOn_pos Rbar a b ς)
  have hp0 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.of_le le_top
  have hp1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.of_le le_top
  have h1mb : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 - w 0 * b) τ :=
    contDiffAt_const.sub (hp0.mul contDiffAt_const)
  have hlog0 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (w 0)) τ :=
    (Real.contDiffAt_log.mpr hτ.1.ne').comp τ (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hp0
  have hlog1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (w 1)) τ :=
    (Real.contDiffAt_log.mpr hτ.2.2.ne').comp τ (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hp1
  have hlogb : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 - w 0 * b)) τ :=
    (Real.contDiffAt_log.mpr hτ.2.1.ne').comp τ
      (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 - w 0 * b) h1mb
  exact (((contDiffAt_const.mul hp1).mul
    (((contDiffAt_const.add hlogb).add (contDiffAt_const.mul hlog1)).sub hlog0)).sub
    (contDiffAt_const.mul hp0)).contDiffWithinAt

private lemma vec2_mem_vdw {b ρ T : ℝ} (hρ : 0 < ρ) (h1b : 0 < 1 - ρ * b) (hT : 0 < T) :
    vec2 ρ T ∈ {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ 0 ∧ 0 < 1 - τ 0 * b ∧ 0 < τ 1} := by
  simp [vec2_zero, vec2_one, hρ, hT, sub_pos.mp h1b]

private lemma partialSpace_zero_vdw (Rbar a b ς : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (h1b : 0 < 1 - ρ * b) (hT : 0 < T) :
    partialSpace 0 (vanDerWaalsHelmholtz Rbar a b ς) (vec2 ρ T) =
      Rbar * T * (b * (1 - ρ * b)⁻¹ + ρ⁻¹) - a := by
  have hdiff : DifferentiableAt ℝ (vanDerWaalsHelmholtz Rbar a b ς) (vec2 ρ T) :=
    ((contDiffOn_vanDerWaalsHelmholtz Rbar a b ς).contDiffAt
      ((isOpen_vdwDomain b).mem_nhds (vec2_mem_vdw hρ h1b hT))).differentiableAt (by norm_num)
  have hopen_r : IsOpen {r : ℝ | 0 < r ∧ 0 < 1 - r * b} :=
    isOpen_Ioi.inter
      (isOpen_Ioi.preimage (continuous_const.sub (continuous_id.mul continuous_const)))
  have hev : (fun r ↦ vanDerWaalsHelmholtz Rbar a b ς (vec2 r T)) =ᶠ[𝓝 ρ]
      fun r ↦ -Rbar * T * (1 + Real.log (1 - r * b) + (ς / 2) * Real.log T - Real.log r) -
        a * r := by
    filter_upwards [hopen_r.mem_nhds ⟨hρ, h1b⟩] with r hr
    simpa [vec2_zero, vec2_one] using
      vanDerWaalsHelmholtz_eqOn_pos Rbar a b ς (vec2_mem_vdw hr.1 hr.2 hT)
  have hlog_b : HasDerivAt (fun r ↦ Real.log (1 - r * b)) (-b * (1 - ρ * b)⁻¹) ρ := by
    have hlin : HasDerivAt (fun r ↦ 1 - r * b) (-b) ρ := by
      simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub ((hasDerivAt_id' ρ).mul_const b)
    refine ((Real.hasDerivAt_log h1b.ne').comp ρ hlin).congr_deriv ?_; ring
  have hd_log : HasDerivAt
      (fun r ↦ -Rbar * T * (1 + Real.log (1 - r * b) + (ς / 2) * Real.log T - Real.log r) -
        a * r)
      (Rbar * T * (b * (1 - ρ * b)⁻¹ + ρ⁻¹) - a) ρ := by
    have h1 := (((((hasDerivAt_const ρ (1 : ℝ)).fun_add hlog_b).fun_add
      (hasDerivAt_const ρ ((ς / 2) * Real.log T))).fun_sub
        (Real.hasDerivAt_log hρ.ne')).const_mul (-Rbar * T)).fun_sub
          ((hasDerivAt_id' ρ).const_mul a)
    refine h1.congr_deriv ?_; ring
  exact partialSpace_zero_vec2_eq_of_hasDerivAt hdiff (hd_log.congr_of_eventuallyEq hev)

private lemma partialSpace_zero_zero_vdw (Rbar a b ς : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (h1b : 0 < 1 - ρ * b) (hT : 0 < T) :
    partialSpace 0 (partialSpace 0 (vanDerWaalsHelmholtz Rbar a b ς)) (vec2 ρ T) =
      Rbar * T * (b ^ 2 * (1 - ρ * b)⁻¹ ^ 2 - ρ⁻¹ ^ 2) := by
  have hdiff0 := differentiableAt_partialSpace_of_contDiffAt 0
    ((contDiffOn_vanDerWaalsHelmholtz Rbar a b ς).contDiffAt
      ((isOpen_vdwDomain b).mem_nhds (vec2_mem_vdw hρ h1b hT)))
  have hopen_r : IsOpen {r : ℝ | 0 < r ∧ 0 < 1 - r * b} :=
    isOpen_Ioi.inter
      (isOpen_Ioi.preimage (continuous_const.sub (continuous_id.mul continuous_const)))
  have hev : (fun r ↦ partialSpace 0 (vanDerWaalsHelmholtz Rbar a b ς) (vec2 r T)) =ᶠ[𝓝 ρ]
      fun r ↦ Rbar * T * (b * (1 - r * b)⁻¹ + r⁻¹) - a := by
    filter_upwards [hopen_r.mem_nhds ⟨hρ, h1b⟩] with r hr
    exact partialSpace_zero_vdw Rbar a b ς hr.1 hr.2 hT
  have hinv_b : HasDerivAt (fun r ↦ (1 - r * b)⁻¹) (b * (1 - ρ * b)⁻¹ ^ 2) ρ := by
    have hlin : HasDerivAt (fun r ↦ 1 - r * b) (-b) ρ := by
      simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub ((hasDerivAt_id' ρ).mul_const b)
    exact ((hasDerivAt_inv h1b.ne').comp ρ hlin).congr_deriv (by rw [inv_pow]; ring)
  have hd_expr : HasDerivAt (fun r ↦ Rbar * T * (b * (1 - r * b)⁻¹ + r⁻¹) - a)
      (Rbar * T * (b ^ 2 * (1 - ρ * b)⁻¹ ^ 2 - ρ⁻¹ ^ 2)) ρ := by
    have h1 := (((hinv_b.const_mul b).fun_add (hasDerivAt_inv hρ.ne')).const_mul
      (Rbar * T)).fun_sub (hasDerivAt_const ρ a)
    refine h1.congr_deriv ?_; rw [inv_pow]; ring
  exact partialSpace_zero_vec2_eq_of_hasDerivAt hdiff0 (hd_expr.congr_of_eventuallyEq hev)

/-- Van der Waals pressure law `p(ρ, T) = ρ R̄ T / (1 - ρ b) - a ρ²`. -/
theorem vdw_pressure (Rbar a b ς : ℝ) {ρ T : ℝ}
    (hρ : 0 < ρ) (h1b : 0 < 1 - ρ * b) (hT : 0 < T) :
    helmholtzPressure (vanDerWaalsHelmholtz Rbar a b ς) (vec2 ρ T) =
      ρ * Rbar * T / (1 - ρ * b) - a * ρ ^ 2 := by
  rw [helmholtzPressure_apply, vec2_zero, partialSpace_zero_vdw Rbar a b ς hρ h1b hT]
  field_simp [hρ.ne', h1b.ne']; ring

/-- Thermodynamic stability of the Van der Waals EoS in the supercritical regime `T > Tc`,
`0 < ρ < 1 / b`: `∂²A/∂(1/ρ)² > 0`. -/
theorem vdw_specificVolume_snd_deriv_pos {Rbar Tc pc ς ρ T : ℝ}
    (hR : 0 < Rbar) (hTc : 0 < Tc) (hpc : 0 < pc)
    (hρ : 0 < ρ) (hb : ρ * vdwB Rbar Tc pc < 1) (hT : Tc < T) :
    0 < deriv (deriv (specificVolumeHelmholtz
      (vanDerWaalsHelmholtz Rbar (vdwA Rbar Tc pc) (vdwB Rbar Tc pc) ς) T)) ρ⁻¹ := by
  set a := vdwA Rbar Tc pc
  set b := vdwB Rbar Tc pc
  have h1b : 0 < 1 - ρ * b := sub_pos.mpr hb
  have hTpos : 0 < T := hTc.trans hT
  rw [snd_deriv_specificVolumeHelmholtz (isOpen_vdwDomain b)
    (contDiffOn_vanDerWaalsHelmholtz Rbar a b ς) (vec2_mem_vdw hρ h1b hTpos) hρ.ne',
    partialSpace_zero_vdw Rbar a b ς hρ h1b hTpos,
    partialSpace_zero_zero_vdw Rbar a b ς hρ h1b hTpos]
  have hid : ρ ^ 3 * (2 * (Rbar * T * (b * (1 - ρ * b)⁻¹ + ρ⁻¹) - a) +
      ρ * (Rbar * T * (b ^ 2 * (1 - ρ * b)⁻¹ ^ 2 - ρ⁻¹ ^ 2))) =
      Rbar * T * ρ ^ 2 / (1 - ρ * b) ^ 2 - 2 * a * ρ ^ 3 := by
    field_simp [hρ.ne', h1b.ne']; ring
  rw [hid]
  have h2a : 2 * a = (27 / 4 : ℝ) * Rbar * b * Tc := by
    simp only [a, b, vdwA_apply, vdwB_apply]
    field_simp [hpc.ne']; ring
  have hb_pos : 0 < b := by simp only [b, vdwB_apply]; positivity
  set x := ρ * b
  have hx_pos : 0 < x := mul_pos hρ hb_pos
  have hx_lt : x < 1 := hb
  have hpoly : 0 ≤ 4 - 27 * x * (1 - x) ^ 2 := by
    have hfac : 4 - 27 * x * (1 - x) ^ 2 = (4 - 3 * x) * (1 - 3 * x) ^ 2 := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hcrit : 2 * a * ρ ^ 3 ≤ Rbar * Tc * ρ ^ 2 / (1 - ρ * b) ^ 2 := by
    rw [h2a, le_div_iff₀ (sq_pos_of_pos h1b)]
    have hdiff : Rbar * Tc * ρ ^ 2 - (27 / 4 : ℝ) * Rbar * b * Tc * ρ ^ 3 * (1 - ρ * b) ^ 2 =
        (1 / 4 : ℝ) * Rbar * Tc * ρ ^ 2 * (4 - 27 * x * (1 - x) ^ 2) := by
      simp only [x]; ring
    linarith [mul_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * Rbar * Tc * ρ ^ 2) hpoly]
  have hstrict : Rbar * Tc * ρ ^ 2 / (1 - ρ * b) ^ 2 < Rbar * T * ρ ^ 2 / (1 - ρ * b) ^ 2 := by
    gcongr
  linarith

/-- Peng-Robinson temperature factor `α(T)` (`shortened_appendix/eos.tex:26`). -/
def prAlpha (a Tc θ T : ℝ) : ℝ :=
  a * (1 + (0.37464 + 1.54226 * θ - 0.26992 * θ ^ 2) * (1 - Real.sqrt (T / Tc)))

@[simp, grind =]
theorem prAlpha_apply (a Tc θ T : ℝ) :
    prAlpha a Tc θ T =
      a * (1 + (0.37464 + 1.54226 * θ - 0.26992 * θ ^ 2) * (1 - Real.sqrt (T / Tc))) := by rfl

/-- Peng-Robinson attraction parameter `a = 0.457235 R̄² Tc² / pc`
(`shortened_appendix/eos.tex:30`). -/
def prA (Rbar Tc pc : ℝ) : ℝ := 0.457235 * Rbar ^ 2 * Tc ^ 2 / pc

@[simp, grind =]
theorem prA_apply (Rbar Tc pc : ℝ) : prA Rbar Tc pc = 0.457235 * Rbar ^ 2 * Tc ^ 2 / pc := by rfl

/-- Peng-Robinson co-volume parameter `b = 0.077796 R̄ Tc / pc`
(`shortened_appendix/eos.tex:30`). -/
def prB (Rbar Tc pc : ℝ) : ℝ := 0.077796 * Rbar * Tc / pc

@[simp, grind =]
theorem prB_apply (Rbar Tc pc : ℝ) : prB Rbar Tc pc = 0.077796 * Rbar * Tc / pc := by rfl

/-- Specific Helmholtz energy of the Peng-Robinson EoS (`shortened_appendix/eos.tex:22`). -/
def pengRobinsonHelmholtz (Rbar b ς a Tc θ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Rbar * τ 1 * (1 + Real.log ((1 - τ 0 * b) * τ 1 ^ (ς / 2) / τ 0)) -
    (prAlpha a Tc θ (τ 1) / (2 * Real.sqrt 2 * b)) *
      Real.log ((1 + (1 + Real.sqrt 2) * b * τ 0) / (1 + (1 - Real.sqrt 2) * b * τ 0))

@[simp, grind =]
theorem pengRobinsonHelmholtz_apply (Rbar b ς a Tc θ : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    pengRobinsonHelmholtz Rbar b ς a Tc θ τ =
      -Rbar * τ 1 * (1 + Real.log ((1 - τ 0 * b) * τ 1 ^ (ς / 2) / τ 0)) -
        (prAlpha a Tc θ (τ 1) / (2 * Real.sqrt 2 * b)) *
          Real.log ((1 + (1 + Real.sqrt 2) * b * τ 0) / (1 + (1 - Real.sqrt 2) * b * τ 0)) := by
  rfl

/-- Material parameters of a real-gas fluid (`shortened_sections/experiments.tex`, Table 1). -/
structure FluidMaterialProperties where
  /-- Molar mass `M` (`kg · mol⁻¹`). -/
  molarMass : ℝ
  /-- Critical mass density `ρ_c` (`kg · m⁻³`). -/
  criticalDensity : ℝ
  /-- Critical temperature `T_c` (`K`). -/
  criticalTemp : ℝ
  /-- Critical pressure `p_c` (`Pa`). -/
  criticalPressure : ℝ
  /-- Number of molecular degrees of freedom `ς`. -/
  molecularDof : ℝ
  /-- Acentric factor `θ`. -/
  acentricFactor : ℝ
  /-- Positivity of molar mass. -/
  molarMass_pos : 0 < molarMass
  /-- Positivity of critical density. -/
  criticalDensity_pos : 0 < criticalDensity
  /-- Positivity of critical temperature. -/
  criticalTemp_pos : 0 < criticalTemp
  /-- Positivity of critical pressure. -/
  criticalPressure_pos : 0 < criticalPressure
  /-- Positivity of molecular degrees of freedom. -/
  molecularDof_pos : 0 < molecularDof

/-- Specific gas constant `R̄ = R / M` associated with `FluidMaterialProperties`
(`shortened_appendix/eos.tex:5`). -/
def FluidMaterialProperties.specificGasConstant (RUniv : ℝ)
    (mat : FluidMaterialProperties) : ℝ :=
  RUniv / mat.molarMass

@[simp, grind =]
theorem FluidMaterialProperties.specificGasConstant_apply (RUniv : ℝ)
    (mat : FluidMaterialProperties) :
    mat.specificGasConstant RUniv = RUniv / mat.molarMass := by rfl

/-- Carbon dioxide (`CO₂`) material properties from REFPROP 10.0
(`shortened_sections/experiments.tex`, Table 1). -/
def co2Params : FluidMaterialProperties where
  molarMass := 44.0098e-3
  criticalDensity := 467.5997
  criticalTemp := 304.1282
  criticalPressure := 7.3773e6
  molecularDof := 5
  acentricFactor := 0.22394
  molarMass_pos := by norm_num
  criticalDensity_pos := by norm_num
  criticalTemp_pos := by norm_num
  criticalPressure_pos := by norm_num
  molecularDof_pos := by norm_num

@[simp, grind =]
theorem co2Params_molarMass : co2Params.molarMass = 44.0098e-3 := by rfl

@[simp, grind =]
theorem co2Params_criticalDensity : co2Params.criticalDensity = 467.5997 := by rfl

@[simp, grind =]
theorem co2Params_criticalTemp : co2Params.criticalTemp = 304.1282 := by rfl

@[simp, grind =]
theorem co2Params_criticalPressure : co2Params.criticalPressure = 7.3773e6 := by rfl

@[simp, grind =]
theorem co2Params_molecularDof : co2Params.molecularDof = 5 := by rfl

@[simp, grind =]
theorem co2Params_acentricFactor : co2Params.acentricFactor = 0.22394 := by rfl

/-- 1D transcritical density-wave initial density profile
`ρ₀(x) = ρ_c (0.839 + 0.1 sin(2 π x))`. -/
def dwInitialDensity (rhoC x : ℝ) : ℝ := rhoC * (0.839 + 0.1 * Real.sin (2 * Real.pi * x))

@[simp, grind =]
theorem dwInitialDensity_apply (rhoC x : ℝ) :
    dwInitialDensity rhoC x = rhoC * (0.839 + 0.1 * Real.sin (2 * Real.pi * x)) := by rfl

/-- Positivity of `dwInitialDensity` whenever `0 < ρ_c`. -/
theorem dwInitialDensity_pos {rhoC : ℝ} (hρ : 0 < rhoC) (x : ℝ) :
    0 < dwInitialDensity rhoC x := by
  rw [dwInitialDensity_apply]
  have hsin : -1 ≤ Real.sin (2 * Real.pi * x) := Real.neg_one_le_sin _
  exact mul_pos hρ (by linarith)

/-- Smoothness of `dwInitialDensity`. -/
theorem contDiff_dwInitialDensity (rhoC : ℝ) : ContDiff ℝ 1 (dwInitialDensity rhoC) := by
  have hfun : dwInitialDensity rhoC =
      fun x ↦ rhoC * (0.839 + 0.1 * Real.sin (2 * Real.pi * x)) := rfl
  rw [hfun]
  have hsin : ContDiff ℝ 1 (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul hsin))

/-- 1D transcritical density-wave initial primitive state `(ρ₀(x), v₀(x), p₀(x))`
(`shortened_sections/experiments.tex`). -/
def dwInitialCondition (rhoC pC : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ × ℝ × ℝ :=
  (dwInitialDensity rhoC (x 0), 10, 1.758 * pC)

@[simp, grind =]
theorem dwInitialCondition_apply (rhoC pC : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dwInitialCondition rhoC pC x = (dwInitialDensity rhoC (x 0), 10, 1.758 * pC) := by rfl

/-- Exact kinetic energy identity for `densityWaveState`, and kinetic-energy balance / conservation
for constant `v₀, p₀` (`shortened_sections/experiments.tex:37-43, 85-90`). -/
theorem densityWave_kineticEnergy_const
    {ρ₀ : ℝ → ℝ} (hρ₀_C1 : ContDiff ℝ 1 ρ₀) (hρ₀_pos : ∀ s, 0 < ρ₀ s)
    {eIsobar : ℝ → ℝ} (he_C1 : ContDiff ℝ 1 eIsobar)
    (v₀ p₀ tf : ℝ) (htf : 0 < tf) :
    (∀ x t, consKineticEnergy (densityWaveState ρ₀ eIsobar v₀ x t) =
      (1 / 2 : ℝ) * densityWaveProfile ρ₀ v₀ x t * v₀ ^ 2) ∧
    SatisfiesSecondaryBalanceLaw consKineticEnergy kineticEnergyFlux (fun _ _ ↦ p₀)
      (fun i w ↦ consVelocity w i) tf (densityWaveState ρ₀ eIsobar v₀) ∧
    (∀ x, ∀ t ∈ Set.Ioc 0 tf,
      partialTimeWithin tf (fun τ ↦ consKineticEnergy (densityWaveState ρ₀ eIsobar v₀ x τ)) t +
        partialSpace 0 (fun y ↦ kineticEnergyFlux 0 (densityWaveState ρ₀ eIsobar v₀ y t)) x =
          0) := by
  have hke : ∀ x t, consKineticEnergy (densityWaveState ρ₀ eIsobar v₀ x t) =
      (1 / 2 : ℝ) * densityWaveProfile ρ₀ v₀ x t * v₀ ^ 2 := fun x t ↦ by
    have hρprof : densityWaveProfile ρ₀ v₀ x t ≠ 0 := by
      rw [densityWaveProfile_apply]; exact (hρ₀_pos _).ne'
    have hρne : consDensity (densityWaveState ρ₀ eIsobar v₀ x t) ≠ 0 := by
      rw [densityWaveState_density]; exact hρprof
    rw [consKineticEnergy_eq_half_mul_norm_sq hρne, densityWaveState_density,
      densityWaveState_velocity ρ₀ eIsobar v₀ hρprof]
    have hnorm : ‖(WithLp.toLp 2 ![v₀] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = v₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_one]
      simp [sq]
    rw [hnorm]
  let Upos : Set (EuclideanSpace ℝ (Fin 3)) := {u | 0 < consDensity u}
  have hUpos : IsOpen Upos := isOpen_Ioi.preimage contDiff_consDensity.continuous
  have hρU : ∀ u ∈ Upos, consDensity u ≠ 0 := fun _ h ↦ h.ne'
  have hpU : ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ p₀) Upos := contDiffOn_const
  have hsol := densityWave_isConservationLawSolution (U := Upos) hρ₀_C1 hρ₀_pos
    he_C1.contDiffOn (fun _ ↦ p₀) v₀ p₀ tf htf
    (fun _ _ _ ↦ by
      rw [Set.mem_ofPred_eq, densityWaveState_density, densityWaveProfile_apply]
      exact hρ₀_pos _)
    (fun _ _ _ ↦ rfl)
  have hbal := kineticEnergy_balance_law hUpos hρU hpU hsol
  refine ⟨hke, hbal, fun x t ht ↦ ?_⟩
  have hb := (satisfiesSecondaryBalanceLaw_iff consKineticEnergy kineticEnergyFlux (fun _ _ ↦ p₀)
    (fun i w ↦ consVelocity w i) tf (densityWaveState ρ₀ eIsobar v₀)).mp hbal x t ht
  have hpzero : partialSpace (0 : Fin 1) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ p₀) x = 0 := by
    rw [partialSpace_apply]; simp
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hpzero, mul_zero, add_zero] at hb
  exact hb

/-- For the 1-periodic density-wave profile `dwInitialDensity rhoC`, total kinetic energy over the
periodic unit domain `[0, 1]` is independent of time `t`
(`shortened_sections/experiments.tex:37, 88`). -/
theorem dwInitialDensity_kineticEnergy_integral_const (rhoC : ℝ) (hρ : 0 < rhoC)
    (eIsobar : ℝ → ℝ) (v₀ t : ℝ) :
    ∫ x in (0 : ℝ)..1, consKineticEnergy
        (densityWaveState (dwInitialDensity rhoC) eIsobar v₀ (WithLp.toLp 2 ![x]) t) =
      ∫ x in (0 : ℝ)..1, consKineticEnergy
        (densityWaveState (dwInitialDensity rhoC) eIsobar v₀ (WithLp.toLp 2 ![x]) 0) := by
  have hke : ∀ τ x : ℝ, consKineticEnergy
      (densityWaveState (dwInitialDensity rhoC) eIsobar v₀ (WithLp.toLp 2 ![x]) τ) =
      (1 / 2 : ℝ) * dwInitialDensity rhoC (x - v₀ * τ) * v₀ ^ 2 := fun τ x ↦ by
    have hpos_fac : 0 < 0.839 + 0.1 * Real.sin (2 * Real.pi * (x - v₀ * τ)) := by
      linarith [Real.neg_one_le_sin (2 * Real.pi * (x - v₀ * τ))]
    have hρprof : densityWaveProfile (dwInitialDensity rhoC) v₀ (WithLp.toLp 2 ![x]) τ ≠ 0 := by
      rw [densityWaveProfile_apply, dwInitialDensity_apply]
      exact mul_ne_zero hρ.ne' hpos_fac.ne'
    have hρne : consDensity
        (densityWaveState (dwInitialDensity rhoC) eIsobar v₀ (WithLp.toLp 2 ![x]) τ) ≠ 0 := by
      rw [densityWaveState_density]; exact hρprof
    rw [consKineticEnergy_eq_half_mul_norm_sq hρne, densityWaveState_density,
      densityWaveState_velocity (dwInitialDensity rhoC) eIsobar v₀ hρprof,
      densityWaveProfile_apply]
    have hnorm : ‖(WithLp.toLp 2 ![v₀] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = v₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_one]
      simp [sq]
    rw [hnorm]; rfl
  have hrew : ∀ τ : ℝ, (∫ x in (0 : ℝ)..1, consKineticEnergy
      (densityWaveState (dwInitialDensity rhoC) eIsobar v₀ (WithLp.toLp 2 ![x]) τ)) =
      (1 / 2 : ℝ) * rhoC * v₀ ^ 2 *
        ∫ x in (0 : ℝ)..1, (0.839 + 0.1 * Real.sin (2 * Real.pi * (x - v₀ * τ))) := fun τ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hke τ x, dwInitialDensity_apply]; ring
  have hsin_zero : ∀ τ : ℝ, ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (x - v₀ * τ)) = 0 := by
    intro τ
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * (s - v₀ * τ)))
          (Real.sin (2 * Real.pi * (x - v₀ * τ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - v₀ * τ)) (2 * Real.pi) x := by
        simpa using ((hasDerivAt_id' x).sub_const (v₀ * τ)).const_mul (2 * Real.pi)
      have hc := ((Real.hasDerivAt_cos (2 * Real.pi * (x - v₀ * τ))).comp x hlin).const_mul
        (-(2 * Real.pi)⁻¹)
      refine hc.congr_deriv ?_
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [hpi]
    have hcont : Continuous (fun x : ℝ ↦ Real.sin (2 * Real.pi * (x - v₀ * τ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have harg : 2 * Real.pi * (1 - v₀ * τ) = 2 * Real.pi * (0 - v₀ * τ) + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]; ring
  have hint : ∀ τ : ℝ,
      ∫ x in (0 : ℝ)..1, (0.839 + 0.1 * Real.sin (2 * Real.pi * (x - v₀ * τ))) = 0.839 := by
    intro τ
    have hc1 : Continuous (fun _ : ℝ ↦ (0.839 : ℝ)) := continuous_const
    have hc2 : Continuous (fun x : ℝ ↦ 0.1 * Real.sin (2 * Real.pi * (x - v₀ * τ))) := by
      fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hsin_zero τ]
    norm_num
  rw [hrew t, hrew 0, hint t, hint 0]

/-! ### 3b. TGV Initial Condition -/

/-- Velocity field `v₀(x)` of the 3D isothermal Taylor-Green vortex
(`shortened_sections/experiments.tex:115-117`). -/
def tgvInitialVelocity (V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    V₀ * Real.sin (x 0 / L) * Real.cos (x 1 / L) * Real.cos (x 2 / L),
    -V₀ * Real.cos (x 0 / L) * Real.sin (x 1 / L) * Real.cos (x 2 / L),
    0]

@[simp, grind =]
theorem tgvInitialVelocity_zero (V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tgvInitialVelocity V₀ L x 0 =
      V₀ * Real.sin (x 0 / L) * Real.cos (x 1 / L) * Real.cos (x 2 / L) := by rfl

@[simp, grind =]
theorem tgvInitialVelocity_one (V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tgvInitialVelocity V₀ L x 1 =
      -V₀ * Real.cos (x 0 / L) * Real.sin (x 1 / L) * Real.cos (x 2 / L) := by rfl

@[simp, grind =]
theorem tgvInitialVelocity_two (V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tgvInitialVelocity V₀ L x 2 = 0 := by rfl

/-- Divergence-free property `∇ · v₀ = 0` of the Taylor-Green vortex initial velocity field. -/
theorem tgvInitialVelocity_div_free (V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, partialSpace i (fun y ↦ tgvInitialVelocity V₀ L y i) x = 0 := by
  have hsin : ∀ k : Fin 3, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (y k / L)) :=
    fun k ↦ (Real.contDiff_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.div_const L)).of_le
      le_top
  have hcos : ∀ k : Fin 3, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (y k / L)) :=
    fun k ↦ (Real.contDiff_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.div_const L)).of_le
      le_top
  have hd0 : partialSpace 0 (fun y ↦ tgvInitialVelocity V₀ L y 0) x =
      (V₀ / L) * Real.cos (x 0 / L) * Real.cos (x 1 / L) * Real.cos (x 2 / L) := by
    have hfun : (fun s : ℝ ↦ tgvInitialVelocity V₀ L
          (x + s • EuclideanSpace.single (0 : Fin 3) 1) 0) =
        fun s ↦ (V₀ * Real.cos (x 1 / L) * Real.cos (x 2 / L)) *
          Real.sin ((x 0 + s) / L) := by
      ext s; simp [tgvInitialVelocity_zero, mul_assoc, mul_comm, mul_left_comm]
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (0 : Fin 3) 1)
        (EuclideanSpace.single (0 : Fin 3) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x
    have hdiff : DifferentiableAt ℝ (fun y ↦ tgvInitialVelocity V₀ L y 0) x := by
      have h0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ tgvInitialVelocity V₀ L y 0) =
          fun y ↦ V₀ * Real.sin (y 0 / L) * Real.cos (y 1 / L) * Real.cos (y 2 / L) := by
        ext y; exact tgvInitialVelocity_zero V₀ L y
      rw [h0]
      exact (((contDiff_const.mul (hsin 0)).mul (hcos 1)).mul (hcos 2)).differentiable
        one_ne_zero x
    have hf : HasFDerivAt (fun y ↦ tgvInitialVelocity V₀ L y 0)
        (fderiv ℝ (fun y ↦ tgvInitialVelocity V₀ L y 0) x)
        (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hpath
    change HasDerivAt (fun s : ℝ ↦ tgvInitialVelocity V₀ L
      (x + s • EuclideanSpace.single (0 : Fin 3) 1) 0) _ 0 at hcomp
    have hlin : HasDerivAt (fun s : ℝ ↦ (x 0 + s) / L) (1 / L) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id (0 : ℝ))).div_const L
    have hd := ((Real.hasDerivAt_sin ((x 0 + 0) / L)).comp 0 hlin).const_mul
      (V₀ * Real.cos (x 1 / L) * Real.cos (x 2 / L))
    dsimp only [Function.comp_def] at hd
    rw [← hfun] at hd
    rw [partialSpace_apply, ← hcomp.deriv, hd.deriv]
    simp; ring
  have hd1 : partialSpace 1 (fun y ↦ tgvInitialVelocity V₀ L y 1) x =
      -(V₀ / L) * Real.cos (x 0 / L) * Real.cos (x 1 / L) * Real.cos (x 2 / L) := by
    have hfun : (fun s : ℝ ↦ tgvInitialVelocity V₀ L
          (x + s • EuclideanSpace.single (1 : Fin 3) 1) 1) =
        fun s ↦ (-V₀ * Real.cos (x 0 / L) * Real.cos (x 2 / L)) *
          Real.sin ((x 1 + s) / L) := by
      ext s; simp [tgvInitialVelocity_one, mul_assoc, mul_comm, mul_left_comm]
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (1 : Fin 3) 1)
        (EuclideanSpace.single (1 : Fin 3) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add x
    have hdiff : DifferentiableAt ℝ (fun y ↦ tgvInitialVelocity V₀ L y 1) x := by
      have h1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ tgvInitialVelocity V₀ L y 1) =
          fun y ↦ -V₀ * Real.cos (y 0 / L) * Real.sin (y 1 / L) * Real.cos (y 2 / L) := by
        ext y; exact tgvInitialVelocity_one V₀ L y
      rw [h1]
      exact (((contDiff_const.mul (hcos 0)).mul (hsin 1)).mul (hcos 2)).differentiable
        one_ne_zero x
    have hf : HasFDerivAt (fun y ↦ tgvInitialVelocity V₀ L y 1)
        (fderiv ℝ (fun y ↦ tgvInitialVelocity V₀ L y 1) x)
        (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) 1) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hpath
    change HasDerivAt (fun s : ℝ ↦ tgvInitialVelocity V₀ L
      (x + s • EuclideanSpace.single (1 : Fin 3) 1) 1) _ 0 at hcomp
    have hlin : HasDerivAt (fun s : ℝ ↦ (x 1 + s) / L) (1 / L) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id (0 : ℝ))).div_const L
    have hd := ((Real.hasDerivAt_sin ((x 1 + 0) / L)).comp 0 hlin).const_mul
      (-V₀ * Real.cos (x 0 / L) * Real.cos (x 2 / L))
    dsimp only [Function.comp_def] at hd
    rw [← hfun] at hd
    rw [partialSpace_apply, ← hcomp.deriv, hd.deriv]
    simp; ring
  have hd2 : partialSpace 2 (fun y ↦ tgvInitialVelocity V₀ L y 2) x = 0 := by
    have h2 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ tgvInitialVelocity V₀ L y 2) = fun _ ↦ 0 := by
      ext y; exact tgvInitialVelocity_two V₀ L y
    rw [partialSpace_apply, h2]; simp
  rw [Fin.sum_univ_three, hd0, hd1, hd2]; ring

/-- Initial pressure field `p₀(x)` of the 3D isothermal Taylor-Green vortex
(`shortened_sections/experiments.tex:118`). -/
def tgvInitialPressure (p₀ ρ₀ V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p₀ + (ρ₀ * V₀ ^ 2 / 16) * (Real.cos (2 * x 0 / L) + Real.cos (2 * x 1 / L)) *
    (Real.cos (2 * x 2 / L) + 2)

@[simp, grind =]
theorem tgvInitialPressure_apply (p₀ ρ₀ V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tgvInitialPressure p₀ ρ₀ V₀ L x =
      p₀ + (ρ₀ * V₀ ^ 2 / 16) * (Real.cos (2 * x 0 / L) + Real.cos (2 * x 1 / L)) *
        (Real.cos (2 * x 2 / L) + 2) := by rfl

/-- Initial primitive state `(v₀(x), p₀(x), T₀)` of the 3D isothermal Taylor-Green vortex
(`shortened_sections/experiments.tex:114-120`). -/
def tgvInitialCondition (p₀ ρ₀ T₀ V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
  (tgvInitialVelocity V₀ L x, tgvInitialPressure p₀ ρ₀ V₀ L x, T₀)

@[simp, grind =]
theorem tgvInitialCondition_apply (p₀ ρ₀ T₀ V₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tgvInitialCondition p₀ ρ₀ T₀ V₀ L x =
      (tgvInitialVelocity V₀ L x, tgvInitialPressure p₀ ρ₀ V₀ L x, T₀) := by rfl

/-! ### 4. Joint Intended-Domain Non-Vacuity Theorem (3D Ideal Gas) -/

private lemma consInternalEnergyDensity_eq_sub (u : EuclideanSpace ℝ (Fin 5)) :
    consInternalEnergyDensity u = consTotalEnergy u - consKineticEnergy u := by
  linarith [consTotalEnergy_eq_internal_add_kinetic u]

private lemma mem_admissible_iff_euler_3d (u : EuclideanSpace ℝ (Fin 5)) :
    (0 < consDensity u ∧ 0 < consInternalEnergyDensity u) ↔
      (consEquiv 3).symm u ∈ eulerAdmissibleSet 3 := by
  rw [mem_eulerAdmissibleSet_iff, ← consDensity_def, ← consTotalEnergy_def, ← consMomentum_def,
    ← consKineticEnergy_eq_div, ← consInternalEnergyDensity_eq_sub]

/-- Openness of the 3D admissible conservative Euler state set
`{u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}`. -/
theorem isOpen_idealGas3DAdmissible :
    IsOpen ({u : EuclideanSpace ℝ (Fin 5) |
      0 < consDensity u ∧ 0 < consInternalEnergyDensity u}) := by
  have hU_eq : ({u : EuclideanSpace ℝ (Fin 5) |
        0 < consDensity u ∧ 0 < consInternalEnergyDensity u}) =
      (consEquiv 3).symm ⁻¹' eulerAdmissibleSet 3 := by
    ext u; exact mem_admissible_iff_euler_3d u
  rw [hU_eq]
  exact (isOpen_eulerAdmissibleSet 3).preimage (consEquiv 3).toContinuousLinearEquiv.symm.continuous

/-- `C^2` regularity of `consInternalEnergyDensity` on nonzero-density 3D states. -/
theorem contDiffOn_consInternalEnergyDensity_3d :
    ContDiffOn ℝ 2 (consInternalEnergyDensity (d := 3)) {u | consDensity u ≠ 0} := by
  have hfun : (consInternalEnergyDensity (d := 3)) =
      fun u ↦ consTotalEnergy u - consKineticEnergy u :=
    funext consInternalEnergyDensity_eq_sub
  rw [hfun]
  exact (contDiff_consTotalEnergy.contDiffOn.of_le le_top).sub contDiffOn_consKineticEnergy

/-- `C^2` regularity of the 3D ideal-gas temperature map on admissible states. -/
theorem contDiffOn_idealGas3DTemp :
    let γ : ℝ := 7 / 5
    let U : Set (EuclideanSpace ℝ (Fin 5)) :=
      {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
    ContDiffOn ℝ 2 (fun u ↦ (γ - 1) * consInternalEnergyDensity u / consDensity u) U :=
  (contDiffOn_const.mul
    (contDiffOn_consInternalEnergyDensity_3d.mono
      (fun _ (hu : _ ∈ {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}) ↦
        hu.1.ne'))).div
    (contDiff_consDensity.contDiffOn.of_le le_top) fun _ hu ↦ hu.1.ne'

/-- Strict convexity of the 3D ideal-gas mathematical entropy on admissible states (`γ = 7 / 5`). -/
theorem strictConvexOn_idealGas3DEntropy :
    StrictConvexOn ℝ {u : EuclideanSpace ℝ (Fin 5) |
        0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
      (realGasEntropy (idealGasHelmholtz 1 (7 / 5))
        (fun u ↦ (7 / 5 - 1) * consInternalEnergyDensity u / consDensity u)) := by
  set γ : ℝ := 7 / 5
  set A := idealGasHelmholtz 1 γ
  set U : Set (EuclideanSpace ℝ (Fin 5)) :=
    {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
  set T : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun u ↦ (γ - 1) * consInternalEnergyDensity u / consDensity u
  have hγ : (1 : ℝ) < γ := by norm_num [γ]
  have hγ1 : (0 : ℝ) < γ - 1 := sub_pos.mpr hγ
  have hU_conv : Convex ℝ U := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change 0 < consDensity (a • u₁ + b • u₂) ∧ 0 < consInternalEnergyDensity (a • u₁ + b • u₂)
    rw [mem_admissible_iff_euler_3d, map_add, map_smul, map_smul]
    exact convex_eulerAdmissibleSet 3 ((mem_admissible_iff_euler_3d u₁).mp hu₁)
      ((mem_admissible_iff_euler_3d u₂).mp hu₂) ha hb hab
  let c : ℝ := 1 + 1 / (γ - 1) + (1 / (γ - 1)) * Real.log (γ - 1)
  have hs_eq : ∀ u ∈ U, realGasEntropy A T u =
      (1 / (γ - 1)) * eulerMathEntropy γ ((consEquiv 3).symm u) - c * consDensity u := by
    intro u hu
    have hρ : 0 < consDensity u := hu.1
    have he : 0 < consInternalEnergyDensity u := hu.2
    have hT : 0 < T u := by dsimp [T]; positivity
    have hp_val : eulerPressureOfCons γ ((consEquiv 3).symm u) =
        (γ - 1) * consInternalEnergyDensity u := by
      rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons, ← consInternalEnergyDensity_def]
    have hp : 0 < eulerPressureOfCons γ ((consEquiv 3).symm u) := by rw [hp_val]; positivity
    rw [realGasEntropy_apply, helmholtzEntropy_apply,
      partialSpace_one_idealGasHelmholtz 1 γ hρ hT, eulerMathEntropy_def,
      ← consDensity_def u, idealGasEntropy_eq_log_decomp hγ hρ hp]
    have hTu : T u = eulerPressureOfCons γ ((consEquiv 3).symm u) / consDensity u := by
      dsimp [T]; rw [hp_val]
    rw [hTu, Real.log_div hp.ne' hρ.ne']
    dsimp only [c]
    field_simp [hγ1.ne']; ring
  refine ⟨hU_conv, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩
  have hsum : a • u₁ + b • u₂ ∈ U := hU_conv hu₁ hu₂ ha.le hb.le hab
  have hstrict := (strictConvexOn_eulerMathEntropy (d := 3) hγ).2
    ((mem_admissible_iff_euler_3d u₁).mp hu₁) ((mem_admissible_iff_euler_3d u₂).mp hu₂)
    (fun h ↦ hne ((consEquiv 3).symm.injective h)) ha hb hab
  have hlin : consDensity (a • u₁ + b • u₂) = a * consDensity u₁ + b * consDensity u₂ := by
    rw [consDensity_def, map_add, map_smul, map_smul]
    change a * ((consEquiv 3).symm u₁).1 + b * ((consEquiv 3).symm u₂).1 =
      a * consDensity u₁ + b * consDensity u₂
    rw [← consDensity_def, ← consDensity_def]
  rw [hs_eq _ hsum, hs_eq _ hu₁, hs_eq _ hu₂, map_add, map_smul, map_smul, hlin]
  have hmul := mul_lt_mul_of_pos_left hstrict (one_div_pos.mpr hγ1)
  simp only [smul_eq_mul] at hmul ⊢
  linarith

/-- `C^2` regularity of the 3D ideal-gas mathematical entropy on admissible states (`γ = 7 / 5`). -/
theorem contDiffOn_idealGas3DEntropy :
    ContDiffOn ℝ 2 (realGasEntropy (idealGasHelmholtz 1 (7 / 5))
        (fun u ↦ (7 / 5 - 1) * consInternalEnergyDensity u / consDensity u))
      {u : EuclideanSpace ℝ (Fin 5) |
        0 < consDensity u ∧ 0 < consInternalEnergyDensity u} := by
  let U : Set (EuclideanSpace ℝ (Fin 5)) :=
    {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
  let T : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun u ↦ ((7 / 5 : ℝ) - 1) * consInternalEnergyDensity u / consDensity u
  have hs_eq : ∀ w ∈ U, realGasEntropy (idealGasHelmholtz 1 (7 / 5)) T w =
      -consDensity w * (-(-1 * (1 + (1 / ((7 / 5 : ℝ) - 1)) * Real.log (T w) -
        Real.log (consDensity w)) - 1 / ((7 / 5 : ℝ) - 1))) := fun w hw ↦ by
    have hTw : 0 < T w := div_pos (mul_pos (by norm_num) hw.2) hw.1
    rw [realGasEntropy_apply, helmholtzEntropy_apply,
      partialSpace_one_idealGasHelmholtz 1 (7 / 5) hw.1 hTw]
  refine ContDiffOn.congr (fun w hw ↦ ?_) hs_eq
  have hρw : ContDiffWithinAt ℝ 2 (consDensity (d := 3)) U w :=
    contDiff_consDensity.contDiffWithinAt.of_le le_top
  have hTw : ContDiffWithinAt ℝ 2 T U w := contDiffOn_idealGas3DTemp w hw
  have hTw_pos : 0 < T w := div_pos (mul_pos (by norm_num) hw.2) hw.1
  have hlogT : ContDiffWithinAt ℝ 2 (fun u ↦ Real.log (T u)) U w :=
    (Real.contDiffAt_log.mpr hTw_pos.ne').comp_contDiffWithinAt w hTw
  have hlogρ : ContDiffWithinAt ℝ 2 (fun u ↦ Real.log (consDensity u)) U w :=
    (Real.contDiffAt_log.mpr hw.1.ne').comp_contDiffWithinAt w hρw
  exact hρw.neg.mul ((contDiffWithinAt_const.mul
    ((contDiffWithinAt_const.add (contDiffWithinAt_const.mul hlogT)).sub hlogρ)).sub
      contDiffWithinAt_const).neg

/-- Canonical 3D ideal-gas kinetic-energy `SecondaryStructure` (`γ = 7 / 5`). -/
def idealGas3DKineticEnergyStructure :
    let γ : ℝ := 7 / 5
    let U : Set (EuclideanSpace ℝ (Fin 5)) :=
      {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
    let p : EuclideanSpace ℝ (Fin 5) → ℝ := fun u ↦ (γ - 1) * consInternalEnergyDensity u
    SecondaryStructure U (realGasEulerFlux p) :=
  kineticEnergySecondaryStructure (d := 3)
    (U := {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u})
    isOpen_idealGas3DAdmissible (fun _ hu ↦ hu.1.ne')
    ((contDiffOn_const.mul (contDiffOn_consInternalEnergyDensity_3d.mono
      (fun _ (hu : _ ∈ {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}) ↦
        hu.1.ne'))).of_le (by norm_num))

/-- Canonical 3D ideal-gas `EntropyPair` (`γ = 7 / 5`, `R̄ = 1`). -/
def idealGas3DEntropyPair :
    let γ : ℝ := 7 / 5
    let U : Set (EuclideanSpace ℝ (Fin 5)) :=
      {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
    let p : EuclideanSpace ℝ (Fin 5) → ℝ := fun u ↦ (γ - 1) * consInternalEnergyDensity u
    EntropyPair U (realGasEulerFlux p) where
  s := realGasEntropy (idealGasHelmholtz 1 (7 / 5))
    (fun u ↦ (7 / 5 - 1) * consInternalEnergyDensity u / consDensity u)
  F := realGasEntropyFlux (idealGasHelmholtz 1 (7 / 5))
    (fun u ↦ (7 / 5 - 1) * consInternalEnergyDensity u / consDensity u)
  strictConvexOn_s := strictConvexOn_idealGas3DEntropy
  contDiffOn_s := contDiffOn_idealGas3DEntropy
  contDiffOn_F := contDiffOn_realGasEntropyFlux isOpen_idealGas3DAdmissible
    isOpen_posThermoDomain (fun _ hu ↦ hu.1.ne') (contDiffOn_idealGasHelmholtz 1 (7 / 5))
    (contDiffOn_idealGas3DTemp.of_le (by norm_num))
    (fun _ hu ↦ ⟨by simpa using hu.1,
      by simpa using div_pos (mul_pos (by norm_num) hu.2) hu.1⟩)
  primal_compat := realGasEntropy_primal_compat isOpen_idealGas3DAdmissible
    isOpen_posThermoDomain (contDiffOn_idealGasHelmholtz 1 (7 / 5))
    (fun _ hu ↦ hu.1.ne') (fun _ hu ↦ (div_pos (mul_pos (by norm_num) hu.2) hu.1).ne')
    (contDiffOn_idealGas3DTemp.of_le (by norm_num))
    (fun _ hu ↦ ⟨by simpa using hu.1,
      by simpa using div_pos (mul_pos (by norm_num) hu.2) hu.1⟩)
    (fun w hw ↦ by
      have hTw : 0 < (7 / 5 - 1 : ℝ) * consInternalEnergyDensity w / consDensity w :=
        div_pos (mul_pos (by norm_num) hw.2) hw.1
      rw [idealGas_internalEnergy 1 (7 / 5) hw.1 hTw (by norm_num)]
      field_simp [hw.1.ne'])
    (fun u hu ↦ by
      have hTu : 0 < (7 / 5 - 1 : ℝ) * consInternalEnergyDensity u / consDensity u :=
        div_pos (mul_pos (by norm_num) hu.2) hu.1
      rw [idealGas_pressure 1 (7 / 5) hu.1 hTu]
      field_simp [hu.1.ne'])

/-- Joint intended-domain non-vacuity witness for `keepDGFlux_geos_keep` and
`keepDGFlux_satisfiesTadmorCondition` on `d = 3`, `n = 5`, `γ = 7 / 5 = 1.4`, `R̄ = 1`, with SIADG
discrete gradients and concrete separated states `u₁ ≠ u₂` (`consDensity u₁ ≠ consDensity u₂`,
`T u₁ ≠ T u₂`, `consVelocity u₁ ≠ consVelocity u₂`). -/
theorem idealGas_geos_keep_nonvacuous_3d :
    let γ : ℝ := 7 / 5
    let A := idealGasHelmholtz 1 γ
    let U : Set (EuclideanSpace ℝ (Fin 5)) :=
      {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
    let T : EuclideanSpace ℝ (Fin 5) → ℝ :=
      fun u ↦ (γ - 1) * consInternalEnergyDensity u / consDensity u
    let p : EuclideanSpace ℝ (Fin 5) → ℝ :=
      fun u ↦ (γ - 1) * consInternalEnergyDensity u
    let TSet : Set (EuclideanSpace ℝ (Fin 2)) := {τ | 0 < τ 0 ∧ 0 < τ 1}
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1}
    let u₁ : EuclideanSpace ℝ (Fin 5) := consVec 1 (WithLp.toLp 2 ![1, 0, 0]) 3
    let u₂ : EuclideanSpace ℝ (Fin 5) := consVec 2 (WithLp.toLp 2 ![0, 2, 0]) 11
    u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ≠ u₂ ∧
      consDensity u₁ ≠ consDensity u₂ ∧ T u₁ ≠ T u₂ ∧ consVelocity u₁ ≠ consVelocity u₂ ∧
      IsOpen U ∧ IsOpen TSet ∧ ContDiffOn ℝ 2 A TSet ∧
      (∀ u ∈ U, consDensity u ≠ 0) ∧ (∀ u ∈ U, T u ≠ 0) ∧ ContDiffOn ℝ 1 T U ∧
      (∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet) ∧
      (∀ u ∈ U, rhoBetaOfState T u ∈ Z) ∧
      (∀ w ∈ U, consInternalEnergyDensity w =
        consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w))) ∧
      (∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u))) ∧
      IsSymmetricDiscreteGradientOn Z (pBetaOfRhoBeta A) (siadg (pBetaOfRhoBeta A)) ∧
      IsSymmetricDiscreteGradientOn Z (gBetaOfRhoBeta A) (siadg (gBetaOfRhoBeta A)) ∧
      (∀ u ∈ U, ∀ v ∈ U,
        siadg (pBetaOfRhoBeta A) (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0) ∧
      (∀ u ∈ U, ∀ v ∈ U,
        siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0) ∧
      (∀ u ∈ U, partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0) ∧
      (∀ i : Fin 3,
        IsSymmetricFlux U (keepDGFlux p (siadg (pBetaOfRhoBeta A))
          (siadg (gBetaOfRhoBeta A)) T i) ∧
        IsConsistentFlux U (realGasEulerFlux p i)
          (keepDGFlux p (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T i) ∧
        (∀ u ∈ U, ∀ v ∈ U,
          jump (realGasEntropyResidual A T i) u v =
            ⟪keepDGFlux p (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T i u v,
              jump (realGasEntropyVar A T) u v⟫_ℝ) ∧
        SatisfiesGeneralizedTadmor U (realGasEulerFlux p) idealGas3DKineticEnergyStructure
          i (keepDGFlux p (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T i)
          (kineticEnergyWorkTerm p i) ∧
        SatisfiesTadmorCondition U (realGasEulerFlux p) idealGas3DEntropyPair i
          (keepDGFlux p (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T i)) := by
  dsimp only
  set γ : ℝ := 7 / 5
  set A := idealGasHelmholtz 1 γ
  set U : Set (EuclideanSpace ℝ (Fin 5)) :=
    {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}
  set T : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun u ↦ (γ - 1) * consInternalEnergyDensity u / consDensity u
  set p : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun u ↦ (γ - 1) * consInternalEnergyDensity u
  set TSet : Set (EuclideanSpace ℝ (Fin 2)) := {τ | 0 < τ 0 ∧ 0 < τ 1}
  set Z : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1}
  set u₁ : EuclideanSpace ℝ (Fin 5) := consVec 1 (WithLp.toLp 2 ![1, 0, 0]) 3
  set u₂ : EuclideanSpace ℝ (Fin 5) := consVec 2 (WithLp.toLp 2 ![0, 2, 0]) 11
  have hU_open : IsOpen U := isOpen_idealGas3DAdmissible
  have hTSet_open : IsOpen TSet := isOpen_posThermoDomain
  have hA : ContDiffOn ℝ 2 A TSet := contDiffOn_idealGasHelmholtz 1 γ
  have hρ : ∀ u ∈ U, consDensity u ≠ 0 := fun _ hu ↦ hu.1.ne'
  have hT_pos : ∀ u ∈ U, 0 < T u := fun _ hu ↦ div_pos (mul_pos (by norm_num [γ]) hu.2) hu.1
  have hT : ∀ u ∈ U, T u ≠ 0 := fun u hu ↦ (hT_pos u hu).ne'
  have hTDiff : ContDiffOn ℝ 1 T U := contDiffOn_idealGas3DTemp.of_le (by norm_num)
  have hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet := fun u hu ↦
    ⟨by simpa using hu.1, by simpa using hT_pos u hu⟩
  have hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z := fun u hu ↦
    ⟨by simpa using hu.1, by simpa using inv_pos.mpr (hT_pos u hu)⟩
  have heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)) := fun w hw ↦ by
    rw [idealGas_internalEnergy 1 γ hw.1 (hT_pos w hw) (by norm_num [γ])]
    dsimp [T]; field_simp [hw.1.ne', (show (γ - 1 : ℝ) ≠ 0 by norm_num [γ])]
  have hp : ∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u)) := fun u hu ↦ by
    rw [idealGas_pressure 1 γ hu.1 (hT_pos u hu)]
    dsimp [T, p]; field_simp [hu.1.ne']
  have hZ_eq : Z = {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Ioi 0 ∧ z 1 ∈ Set.Ioi 0} := rfl
  have hZ_map : ∀ z ∈ Z, z 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet := fun z hz ↦
    ⟨hz.2.ne', ⟨by simpa using hz.1, by simpa using inv_pos.mpr hz.2⟩⟩
  have hdgP : IsSymmetricDiscreteGradientOn Z (pBetaOfRhoBeta A) (siadg (pBetaOfRhoBeta A)) := by
    rw [hZ_eq]
    exact isSymmetricDiscreteGradientOn_siadg isOpen_Ioi (convex_Ioi (0 : ℝ)) isOpen_Ioi
      (convex_Ioi (0 : ℝ)) (contDiffOn_pBetaOfRhoBeta hTSet_open hA hZ_map)
  have hdgG : IsSymmetricDiscreteGradientOn Z (gBetaOfRhoBeta A) (siadg (gBetaOfRhoBeta A)) := by
    rw [hZ_eq]
    exact isSymmetricDiscreteGradientOn_siadg isOpen_Ioi (convex_Ioi (0 : ℝ)) isOpen_Ioi
      (convex_Ioi (0 : ℝ)) (contDiffOn_gBetaOfRhoBeta hTSet_open hA hZ_map)
  have hP0 : ∀ u ∈ U, ∀ v ∈ U,
      siadg (pBetaOfRhoBeta A) (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0 :=
    fun u hu v hv ↦ by
      rw [rhoBetaOfState_apply, rhoBetaOfState_apply,
        siadg_zero_pBeta_idealGas 1 γ hu.1 hv.1 (hT_pos u hu) (hT_pos v hv)]
      exact one_ne_zero
  have hG0 : ∀ u ∈ U, ∀ v ∈ U,
      siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0 :=
    fun u hu v hv ↦ by
      rw [rhoBetaOfState_apply, rhoBetaOfState_apply,
        siadg_zero_gBeta_idealGas 1 γ hu.1 hv.1 (hT_pos u hu) (hT_pos v hv)]
      exact div_ne_zero one_ne_zero (Real.logarithmicMean_pos hu.1 hv.1).ne'
  have hdiag : ∀ u ∈ U, partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0 :=
    fun u hu ↦ by
      rw [rhoBetaOfState_apply]
      exact (partialSpace_zero_gBeta_pos hTSet_open hA (hTmem u hu) hu.1 (hT_pos u hu)
        (idealGas_specificVolume_snd_deriv_pos hu.1 (hT_pos u hu) one_pos
          (by norm_num [γ]))).ne'
  have hm₁ : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    norm_num
  have hm₂ : ‖(WithLp.toLp 2 ![0, 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    norm_num
  have hu₁_mem : u₁ ∈ U := by
    refine ⟨by simp [u₁], ?_⟩
    rw [consInternalEnergyDensity_eq_sub, consTotalEnergy_consVec, consKineticEnergy_eq_div,
      consDensity_consVec, consMomentum_consVec, hm₁]
    norm_num
  have hu₂_mem : u₂ ∈ U := by
    refine ⟨by simp [u₂], ?_⟩
    rw [consInternalEnergyDensity_eq_sub, consTotalEnergy_consVec, consKineticEnergy_eq_div,
      consDensity_consVec, consMomentum_consVec, hm₂]
    norm_num
  have hρ_ne : consDensity u₁ ≠ consDensity u₂ := by simp [u₁, u₂]
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hρ_ne (congrArg consDensity h)
  have hT_ne : T u₁ ≠ T u₂ := by
    dsimp [T]
    rw [consInternalEnergyDensity_eq_sub, consInternalEnergyDensity_eq_sub,
      consTotalEnergy_consVec, consTotalEnergy_consVec, consKineticEnergy_eq_div,
      consKineticEnergy_eq_div, consDensity_consVec, consDensity_consVec,
      consMomentum_consVec, consMomentum_consVec, hm₁, hm₂]
    norm_num [γ]
  have hv_ne : consVelocity u₁ ≠ consVelocity u₂ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [u₁, u₂, consVelocity_apply] at h0
  refine ⟨hu₁_mem, hu₂_mem, hu_ne, hρ_ne, hT_ne, hv_ne, hU_open, hTSet_open, hA, hρ, hT,
    hTDiff, hTmem, hZmem, heq, hp, hdgP, hdgG, hP0, hG0, hdiag, fun i ↦ ?_⟩
  have hgk := keepDGFlux_geos_keep hU_open hTSet_open hA hρ hT hTDiff hTmem hZmem heq hp
    hdgP hdgG hP0 hG0 hdiag i
  have htad := keepDGFlux_satisfiesTadmorCondition hU_open hTSet_open hA hρ hT hTDiff hTmem
    hZmem heq hp hdgP hdgG hP0 hG0 hdiag strictConvexOn_idealGas3DEntropy
    contDiffOn_idealGas3DEntropy i
  exact ⟨hgk.1, hgk.2.1, hgk.2.2.1, hgk.2.2.2, htad⟩

end Papers.arxiv_2603_15112
