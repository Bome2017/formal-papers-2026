module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiyan Wang, Melinda Wang, "Necessary and
   Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the
   Stochastic Ricker Equation", arXiv:2601.20523, https://arxiv.org/abs/2601.20523. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20523.Equilibrium
public import Papers.arxiv_2601_20523.SchurStability
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Witnesses, Lognormal Noise, and Concrete Equilibrium Stability

This module instantiates the Gamma moment-closure framework on genuine probabilistic and dynamical
carriers under standard Lean axioms, providing lognormal multiplicative noise laws, joint
Gamma $\times$ LogNormal one-step and stationary witnesses, concrete parameter-regime witnesses,
and an exact closed-form locally asymptotically stable equilibrium of `closureMap`.

## Main declarations

* `Papers.arxiv_2601_20523.logNormalNoiseMeasure`,
  `Papers.arxiv_2601_20523.logNormalNoiseMeasure_def`,
  `Papers.arxiv_2601_20523.isProbabilityMeasure_logNormalNoiseMeasure`,
  `Papers.arxiv_2601_20523.ae_pos_logNormalNoiseMeasure`,
  `Papers.arxiv_2601_20523.integral_id_logNormalNoiseMeasure`,
  `Papers.arxiv_2601_20523.integral_sq_logNormalNoiseMeasure`,
  `Papers.arxiv_2601_20523.variance_id_logNormalNoiseMeasure`,
  `Papers.arxiv_2601_20523.hasLaw_exp_mul_sub_of_gaussian_zero_one`,
  `Papers.arxiv_2601_20523.integral_exp_mul_sub_of_gaussian_zero_one`,
  `Papers.arxiv_2601_20523.integral_sq_exp_mul_sub_of_gaussian_zero_one`,
  `Papers.arxiv_2601_20523.variance_exp_mul_sub_of_gaussian_zero_one`:
  unit-mean lognormal multiplicative noise law with second moment $v \ge 1$ and Gaussian
  exponential realization $\exp(\sqrt{\ln v}\,Z - \tfrac{1}{2}\ln v)$.
* `Papers.arxiv_2601_20523.rickerGammaLogNormalMeasure`,
  `Papers.arxiv_2601_20523.rickerGammaLogNormalMeasure_def`,
  `Papers.arxiv_2601_20523.isProbabilityMeasure_rickerGammaLogNormalMeasure`,
  `Papers.arxiv_2601_20523.ricker_gamma_logNormal_moment_closure_witness`,
  `Papers.arxiv_2601_20523.exists_stationary_gamma_logNormal_witness`:
  joint Gamma $\times$ LogNormal product-space witnesses for the one-step moment-closure
  equations and stationary equilibria below `noiseThreshold r`.
* `Papers.arxiv_2601_20523.existsUnique_feasible_equilibrium_three_halves_two`,
  `Papers.arxiv_2601_20523.existsUnique_feasible_equilibrium_three_twentyfirst_twenty`,
  `Papers.arxiv_2601_20523.existsUnique_feasible_equilibrium_three_quarters_two`,
  `Papers.arxiv_2601_20523.not_exists_feasible_equilibrium_one_three`,
  `Papers.arxiv_2601_20523.not_exists_feasible_equilibrium_ten_four`:
  concrete feasible and unfeasible parameter-regime witnesses.
* `Papers.arxiv_2601_20523.closureJacobian`, `Papers.arxiv_2601_20523.closureJacobian_def`,
  `Papers.arxiv_2601_20523.closureJacobian_eq_of_hasFDerivAt`,
  `Papers.arxiv_2601_20523.isDiscreteLocallyAsymptoticallyStable_closureMap_of_schurInequalities`,
  `Papers.arxiv_2601_20523.isDiscreteAttractingPt_closureMap_of_schurInequalities`,
  `Papers.arxiv_2601_20523.isFeasibleEquilibrium_two_log_two`,
  `Papers.arxiv_2601_20523.hasFDerivAt_closureMap_two_log_two`,
  `Papers.arxiv_2601_20523.schurInequalities_closureJacobian_two_log_two`,
  `Papers.arxiv_2601_20523.isSchurStable_closureJacobian_two_log_two`,
  `Papers.arxiv_2601_20523.isDiscreteLocallyAsymptoticallyStable_closureMap_two_log_two`,
  `Papers.arxiv_2601_20523.isDiscreteAttractingPt_closureMap_two_log_two`:
  coordinate Jacobian of `closureMap`, Schur-Cohn stability criteria, and the exact closed-form
  locally asymptotically stable equilibrium at $r_0 = 2\ln 2$, $v_0 = 27/16$.

## Source correspondence

* `1-26-26-ricker.tex`:
  - Sections 2.2 and 4.2 (lognormal multiplicative noise $\varepsilon_n = \exp(\sigma Z_n -
    \sigma^2/2)$ with $\sigma^2 = \ln v$): `logNormalNoiseMeasure`, `logNormalNoiseMeasure_def`,
    `isProbabilityMeasure_logNormalNoiseMeasure`, `ae_pos_logNormalNoiseMeasure`,
    `integral_id_logNormalNoiseMeasure`, `integral_sq_logNormalNoiseMeasure`,
    `variance_id_logNormalNoiseMeasure`, `hasLaw_exp_mul_sub_of_gaussian_zero_one`,
    `integral_exp_mul_sub_of_gaussian_zero_one`, `integral_sq_exp_mul_sub_of_gaussian_zero_one`,
    `variance_exp_mul_sub_of_gaussian_zero_one`.
  - Section 2.1 and Section 3:
    `rickerGammaLogNormalMeasure`, `ricker_gamma_logNormal_moment_closure_witness`,
    `exists_stationary_gamma_logNormal_witness`.
  - Sections 3.2, 3.3, and 4.2:
    `existsUnique_feasible_equilibrium_three_halves_two`,
    `existsUnique_feasible_equilibrium_three_twentyfirst_twenty`,
    `existsUnique_feasible_equilibrium_three_quarters_two`,
    `not_exists_feasible_equilibrium_one_three`, `not_exists_feasible_equilibrium_ten_four`.
  - Section 4.1: `closureJacobian`,
    `isDiscreteLocallyAsymptoticallyStable_closureMap_of_schurInequalities`,
    `isDiscreteAttractingPt_closureMap_of_schurInequalities`,
    `isFeasibleEquilibrium_two_log_two`, `hasFDerivAt_closureMap_two_log_two`,
    `schurInequalities_closureJacobian_two_log_two`, `isSchurStable_closureJacobian_two_log_two`,
    `isDiscreteLocallyAsymptoticallyStable_closureMap_two_log_two`,
    `isDiscreteAttractingPt_closureMap_two_log_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20523

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology Matrix NNReal

/-! ### Section 1: Lognormal Multiplicative Noise -/

section LogNormalNoise

/-- Lognormal multiplicative noise distribution with second moment `v ≥ 1`, given by
`logNormalMeasure (-Real.log v / 2) (Real.toNNReal (Real.log v))`. -/
def logNormalNoiseMeasure (v : ℝ) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure (-Real.log v / 2) (Real.toNNReal (Real.log v))

/-- Definitional unfolding of `logNormalNoiseMeasure`. -/
theorem logNormalNoiseMeasure_def (v : ℝ) :
    logNormalNoiseMeasure v =
      TauCeti.Probability.logNormalMeasure (-Real.log v / 2) (Real.toNNReal (Real.log v)) :=
  rfl

/-- For every `v : ℝ`, `logNormalNoiseMeasure v` is a probability measure. -/
instance isProbabilityMeasure_logNormalNoiseMeasure (v : ℝ) :
    IsProbabilityMeasure (logNormalNoiseMeasure v) := by
  rw [logNormalNoiseMeasure_def]
  infer_instance

/-- A variable distributed according to `logNormalNoiseMeasure v` is almost surely positive. -/
theorem ae_pos_logNormalNoiseMeasure (v : ℝ) :
    ∀ᵐ x ∂logNormalNoiseMeasure v, 0 < x := by
  rw [logNormalNoiseMeasure_def]
  exact TauCeti.Probability.ae_pos_logNormalMeasure _ _

/-- For `1 ≤ v`, the mean of `logNormalNoiseMeasure v` equals `1`. -/
theorem integral_id_logNormalNoiseMeasure {v : ℝ} (hv : 1 ≤ v) :
    ∫ x, x ∂logNormalNoiseMeasure v = 1 := by
  have hlog : 0 ≤ Real.log v := Real.log_nonneg hv
  rw [logNormalNoiseMeasure_def, TauCeti.Probability.integral_id_logNormalMeasure,
    Real.coe_toNNReal _ hlog]
  have hexp : -Real.log v / 2 + Real.log v / 2 = 0 := by ring
  rw [hexp, Real.exp_zero]

/-- For `1 ≤ v`, the second moment of `logNormalNoiseMeasure v` equals `v`. -/
theorem integral_sq_logNormalNoiseMeasure {v : ℝ} (hv : 1 ≤ v) :
    ∫ x, x ^ 2 ∂logNormalNoiseMeasure v = v := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hlog : 0 ≤ Real.log v := Real.log_nonneg hv
  rw [logNormalNoiseMeasure_def, TauCeti.Probability.integral_sq_logNormalMeasure,
    Real.coe_toNNReal _ hlog]
  have hexp : 2 * (-Real.log v / 2) + 2 * Real.log v = Real.log v := by ring
  rw [hexp, Real.exp_log hv_pos]

/-- For `1 ≤ v`, the variance of `logNormalNoiseMeasure v` equals `v - 1`. -/
theorem variance_id_logNormalNoiseMeasure {v : ℝ} (hv : 1 ≤ v) :
    Var[id; logNormalNoiseMeasure v] = v - 1 := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hlog : 0 ≤ Real.log v := Real.log_nonneg hv
  rw [logNormalNoiseMeasure_def, TauCeti.Probability.variance_id_logNormalMeasure,
    Real.coe_toNNReal _ hlog, Real.exp_log hv_pos]
  have hexp : 2 * (-Real.log v / 2) + Real.log v = 0 := by ring
  rw [hexp, Real.exp_zero, mul_one]

/-- Gaussian-to-lognormal realization: if `Z` has standard normal law `gaussianReal 0 1` and
`1 ≤ v`, then `Real.exp (√(Real.log v) * Z - Real.log v / 2)` has law
`logNormalNoiseMeasure v`. -/
theorem hasLaw_exp_mul_sub_of_gaussian_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {v : ℝ} (hv : 1 ≤ v) :
    HasLaw (fun ω ↦ Real.exp (√(Real.log v) * Z ω - Real.log v / 2))
      (logNormalNoiseMeasure v) P := by
  have hlog : 0 ≤ Real.log v := Real.log_nonneg hv
  have hmul : HasLaw (fun ω ↦ √(Real.log v) * Z ω)
      (gaussianReal 0 (Real.toNNReal (Real.log v))) P := by
    have h := gaussianReal_const_mul hZ (√(Real.log v))
    have hmean : √(Real.log v) * 0 = 0 := mul_zero _
    have hvar :
        (NNReal.mk (√(Real.log v) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) : ℝ≥0) =
          Real.toNNReal (Real.log v) := by
      rw [mul_one]
      exact NNReal.eq ((Real.sq_sqrt hlog).trans (Real.coe_toNNReal _ hlog).symm)
    convert h using 2
    · exact hmean.symm
    · exact hvar.symm
  have hsub : HasLaw (fun ω ↦ √(Real.log v) * Z ω - Real.log v / 2)
      (gaussianReal (-Real.log v / 2) (Real.toNNReal (Real.log v))) P := by
    have h := gaussianReal_sub_const hmul (Real.log v / 2)
    have hmean : (0 : ℝ) - Real.log v / 2 = -Real.log v / 2 := by ring
    rwa [hmean] at h
  have hexp : HasLaw Real.exp (logNormalNoiseMeasure v)
      (gaussianReal (-Real.log v / 2) (Real.toNNReal (Real.log v))) := by
    refine ⟨measurable_exp.aemeasurable, ?_⟩
    rw [logNormalNoiseMeasure_def, TauCeti.Probability.logNormalMeasure_map_exp]
  exact hexp.fun_comp hsub

/-- Mean of the Gaussian-to-lognormal realization for `1 ≤ v`. -/
theorem integral_exp_mul_sub_of_gaussian_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {v : ℝ} (hv : 1 ≤ v) :
    ∫ ω, Real.exp (√(Real.log v) * Z ω - Real.log v / 2) ∂P = 1 := by
  rw [(hasLaw_exp_mul_sub_of_gaussian_zero_one hZ hv).integral_eq,
    integral_id_logNormalNoiseMeasure hv]

/-- Second moment of the Gaussian-to-lognormal realization for `1 ≤ v`. -/
theorem integral_sq_exp_mul_sub_of_gaussian_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {v : ℝ} (hv : 1 ≤ v) :
    ∫ ω, Real.exp (√(Real.log v) * Z ω - Real.log v / 2) ^ 2 ∂P = v := by
  have hcomp := (hasLaw_exp_mul_sub_of_gaussian_zero_one hZ hv).integral_comp
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simpa [Function.comp_def, integral_sq_logNormalNoiseMeasure hv] using hcomp

/-- Variance of the Gaussian-to-lognormal realization for `1 ≤ v`. -/
theorem variance_exp_mul_sub_of_gaussian_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {v : ℝ} (hv : 1 ≤ v) :
    Var[fun ω ↦ Real.exp (√(Real.log v) * Z ω - Real.log v / 2); P] = v - 1 := by
  rw [(hasLaw_exp_mul_sub_of_gaussian_zero_one hZ hv).variance_eq,
    variance_id_logNormalNoiseMeasure hv]

end LogNormalNoise

/-! ### Section 2: Joint Gamma × LogNormal Stochastic Ricker & Stationary Witnesses -/

section JointWitnesses

/-- Joint product probability measure `(Gamma(k, θ)) × LogNormalNoise(v)` on `ℝ × ℝ` with Gamma
mean `μ` and variance `s` and lognormal second moment `v`. -/
def rickerGammaLogNormalMeasure (μ s v : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gammaScaleMeasure (gammaShape μ s) (gammaScale μ s)).prod
    (logNormalNoiseMeasure v)

/-- Definitional unfolding of `rickerGammaLogNormalMeasure`. -/
theorem rickerGammaLogNormalMeasure_def (μ s v : ℝ) :
    rickerGammaLogNormalMeasure μ s v =
      (ProbabilityTheory.gammaScaleMeasure (gammaShape μ s) (gammaScale μ s)).prod
        (logNormalNoiseMeasure v) :=
  rfl

/-- For `0 < μ` and `0 < s`, `rickerGammaLogNormalMeasure μ s v` is a probability measure. -/
theorem isProbabilityMeasure_rickerGammaLogNormalMeasure {μ s v : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    IsProbabilityMeasure (rickerGammaLogNormalMeasure μ s v) := by
  have hk : 0 < gammaShape μ s := gammaShape_pos hμ hs
  have hθ : 0 < gammaScale μ s := gammaScale_pos hμ hs
  have : IsProbabilityMeasure (gammaScaleMeasure (gammaShape μ s) (gammaScale μ s)) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  rw [rickerGammaLogNormalMeasure_def]
  infer_instance

/-- **Joint Gamma × LogNormal moment-closure witness**: for `0 < r`, `1 < v`, `0 < μ`, `0 < s`, on
`(ℝ × ℝ, rickerGammaLogNormalMeasure μ s v)`, the coordinate projections are `AEMeasurable`,
independent, almost surely positive, realize the input moments `(μ, s)` and `(1, v)`, and update
by `closureMean r μ s` and `closureVar r v μ s`. -/
theorem ricker_gamma_logNormal_moment_closure_witness {r v μ s : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hμ : 0 < μ) (hs : 0 < s) :
    let P : Measure (ℝ × ℝ) := rickerGammaLogNormalMeasure μ s v
    IsProbabilityMeasure P ∧
      AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) P ∧
      AEMeasurable (Prod.snd : ℝ × ℝ → ℝ) P ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P ∧
      (∀ᵐ p ∂P, 0 < p.1) ∧
      (∀ᵐ p ∂P, 0 < p.2) ∧
      ∫ p, p.1 ∂P = μ ∧
      Var[Prod.fst; P] = s ∧
      ∫ p, p.2 ∂P = 1 ∧
      ∫ p, p.2 ^ 2 ∂P = v ∧
      ∫ p, rickerStep r p.1 p.2 ∂P = closureMean r μ s ∧
      Var[fun p ↦ rickerStep r p.1 p.2; P] = closureVar r v μ s := by
  intro P
  have hk : 0 < gammaShape μ s := gammaShape_pos hμ hs
  have hθ : 0 < gammaScale μ s := gammaScale_pos hμ hs
  let γ : Measure ℝ := gammaScaleMeasure (gammaShape μ s) (gammaScale μ s)
  let ν : Measure ℝ := logNormalNoiseMeasure v
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_rickerGammaLogNormalMeasure hμ hs
  have hP_eq : P = γ.prod ν := rickerGammaLogNormalMeasure_def μ s v
  have hfst_law : HasLaw (Prod.fst : ℝ × ℝ → ℝ) γ P := by
    rw [hP_eq]
    exact measurePreserving_fst.hasLaw
  have hsnd_law : HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν P := by
    rw [hP_eq]
    exact measurePreserving_snd.hasLaw
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst_law hsnd_law).mpr (by
      rw [hP_eq]
      exact HasLaw.id)
  have hfst_pos : ∀ᵐ p ∂P, 0 < p.1 := by
    have hγ_pos : ∀ᵐ x ∂γ, x ∈ Ioi (0 : ℝ) := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (gammaScaleMeasure_Iic_zero (gammaShape μ s)
        (gammaScale μ s))
      exact not_lt.mp hx
    exact (ae_map_iff hfst_law.aemeasurable measurableSet_Ioi).mp
      (by rwa [hfst_law.map_eq])
  have hsnd_pos : ∀ᵐ p ∂P, 0 < p.2 := by
    have hν_pos : ∀ᵐ y ∂ν, y ∈ Ioi (0 : ℝ) := ae_pos_logNormalNoiseMeasure v
    exact (ae_map_iff hsnd_law.aemeasurable measurableSet_Ioi).mp
      (by rwa [hsnd_law.map_eq])
  have hX_mean : ∫ p, p.1 ∂P = μ := by
    rw [gamma_mean_eq hk hθ hfst_law, gammaShape_mul_gammaScale hμ.ne' hs.ne']
  have hX_var : Var[Prod.fst; P] = s := by
    rw [gamma_var_eq hk hθ hfst_law, gammaShape_mul_gammaScale_sq hμ.ne' hs.ne']
  have hε_mean : ∫ p, p.2 ∂P = 1 := by
    rw [hsnd_law.integral_eq, integral_id_logNormalNoiseMeasure hv.le]
  have hε_sq : ∫ p, p.2 ^ 2 ∂P = v := by
    have hcomp := hsnd_law.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    simp only [Function.comp_def] at hcomp
    exact hcomp.trans (integral_sq_logNormalNoiseMeasure hv.le)
  have h_exp1 : ∀ τ > 0, ∫ p, p.1 * Real.exp (-(τ * p.1)) ∂P =
      μ / (1 + τ * gammaScale μ s) ^ (gammaShape μ s + 1) :=
    fun τ hτ ↦ gamma_expectation_id_mul_exp_of_mean_var hμ hs hτ hfst_law
  have h_exp2 : ∀ τ > 0, ∫ p, p.1 ^ 2 * Real.exp (-(τ * p.1)) ∂P =
      (μ ^ 2 + s) / (1 + τ * gammaScale μ s) ^ (gammaShape μ s + 2) :=
    fun τ hτ ↦ gamma_expectation_sq_mul_exp_of_mean_var hμ hs hτ hfst_law
  obtain ⟨hstep_mean, hstep_var⟩ := gamma_moment_closure_equations_of_mean_var
    hfst_law.aemeasurable hsnd_law.aemeasurable hindep hr hv hμ hs hε_mean hε_sq hX_mean hX_var
    h_exp1 h_exp2
  exact ⟨hP_prob, hfst_law.aemeasurable, hsnd_law.aemeasurable, hindep, hfst_pos, hsnd_pos,
    hX_mean, hX_var, hε_mean, hε_sq, hstep_mean, hstep_var⟩

/-- **Stationary Gamma × LogNormal stochastic Ricker witness**: whenever `0 < r`, `1 < v`, and
`v < noiseThreshold r`, there exists a unique `(μstar, sstar)` satisfying
`IsFeasibleEquilibrium r v μstar sstar` and realizing a stationary Gamma × LogNormal distribution
under `rickerGammaLogNormalMeasure μstar sstar v`. -/
theorem exists_stationary_gamma_logNormal_witness {r v : ℝ} (hr : 0 < r) (hv : 1 < v)
    (hcond : v < noiseThreshold r) :
    ∃! p : ℝ × ℝ, IsFeasibleEquilibrium r v p.1 p.2 ∧
      let P : Measure (ℝ × ℝ) := rickerGammaLogNormalMeasure p.1 p.2 v
      IsProbabilityMeasure P ∧
        IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P ∧
        (∀ᵐ q ∂P, 0 < q.1) ∧
        (∀ᵐ q ∂P, 0 < q.2) ∧
        ∫ q, q.1 ∂P = p.1 ∧
        Var[Prod.fst; P] = p.2 ∧
        ∫ q, q.2 ∂P = 1 ∧
        ∫ q, q.2 ^ 2 ∂P = v ∧
        ∫ q, rickerStep r q.1 q.2 ∂P = p.1 ∧
        Var[fun q ↦ rickerStep r q.1 q.2; P] = p.2 := by
  obtain ⟨p, hp_feas, hp_uniq⟩ := (existsUnique_feasible_equilibrium_iff hr hv).mpr hcond
  obtain ⟨hμ, hs, hmean, hvar⟩ := (isFeasibleEquilibrium_iff r v p.1 p.2).mp hp_feas
  obtain ⟨hP_prob, _, _, hindep, hfst_pos, hsnd_pos, hX_mean, hX_var, hε_mean, hε_sq, hstep_mean,
    hstep_var⟩ := ricker_gamma_logNormal_moment_closure_witness hr hv hμ hs
  refine ⟨p, ⟨hp_feas, hP_prob, hindep, hfst_pos, hsnd_pos, hX_mean, hX_var, hε_mean, hε_sq,
    hstep_mean.trans hmean, hstep_var.trans hvar⟩, fun q hq ↦ ?_⟩
  exact hp_uniq q hq.1

end JointWitnesses

/-! ### Section 3: Concrete Parameter-Regime & Sharpness Witnesses -/

section ParameterRegimes

/-- Concrete feasible equilibrium witness at `r = 3 / 2`, `v = 2`: `2 < noiseThreshold (3 / 2)`
and there exists a unique feasible positive equilibrium. -/
theorem existsUnique_feasible_equilibrium_three_halves_two :
    2 < noiseThreshold (3 / 2) ∧
      ∃! p : ℝ × ℝ, IsFeasibleEquilibrium (3 / 2) 2 p.1 p.2 := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_three_halves : (27 / 8 : ℝ) ≤ Real.exp (3 / 2) := by
    have hpow : ((3 / 2 : ℝ) ^ 3) ≤ Real.exp (1 / 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp_half 3
    have heq : Real.exp (1 / 2) ^ 3 = Real.exp (3 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    linarith [show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num]
  have hexp_neg : Real.exp (-(3 / 2)) ≤ 8 / 27 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hbase : (46 / 27 : ℝ) ≤ 2 - Real.exp (-(3 / 2)) := by linarith
  have hsq : (46 / 27 : ℝ) ^ 2 ≤ noiseThreshold (3 / 2) := by
    rw [noiseThreshold_def]
    exact pow_le_pow_left₀ (by norm_num) hbase 2
  have hcond : (2 : ℝ) < noiseThreshold (3 / 2) := by
    linarith [show (2 : ℝ) < (46 / 27 : ℝ) ^ 2 by norm_num]
  exact ⟨hcond, (existsUnique_feasible_equilibrium_iff (by norm_num) (by norm_num)).mpr hcond⟩

/-- Concrete feasible equilibrium witness at `r = 3`, `v = 21 / 20`:
`21 / 20 < noiseThreshold 3` and there exists a unique feasible positive equilibrium. -/
theorem existsUnique_feasible_equilibrium_three_twentyfirst_twenty :
    21 / 20 < noiseThreshold 3 ∧
      ∃! p : ℝ × ℝ, IsFeasibleEquilibrium 3 (21 / 20) p.1 p.2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
    have heq : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hexp_neg : Real.exp (-3) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hbase : (15 / 8 : ℝ) ≤ 2 - Real.exp (-3) := by linarith
  have hsq : (15 / 8 : ℝ) ^ 2 ≤ noiseThreshold 3 := by
    rw [noiseThreshold_def]
    exact pow_le_pow_left₀ (by norm_num) hbase 2
  have hcond : (21 / 20 : ℝ) < noiseThreshold 3 := by
    linarith [show (21 / 20 : ℝ) < (15 / 8 : ℝ) ^ 2 by norm_num]
  exact ⟨hcond, (existsUnique_feasible_equilibrium_iff (by norm_num) (by norm_num)).mpr hcond⟩

/-- Concrete feasible equilibrium witness at `r = 3 / 4`, `v = 2`: `2 < noiseThreshold (3 / 4)`
and there exists a unique feasible positive equilibrium. -/
theorem existsUnique_feasible_equilibrium_three_quarters_two :
    2 < noiseThreshold (3 / 4) ∧
      ∃! p : ℝ × ℝ, IsFeasibleEquilibrium (3 / 4) 2 p.1 p.2 := by
  have hexp_quarter : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hexp_three_quarters : (125 / 64 : ℝ) ≤ Real.exp (3 / 4) := by
    have hpow : ((5 / 4 : ℝ) ^ 3) ≤ Real.exp (1 / 4) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp_quarter 3
    have heq : Real.exp (1 / 4) ^ 3 = Real.exp (3 / 4) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    linarith [show (5 / 4 : ℝ) ^ 3 = 125 / 64 by norm_num]
  have hexp_neg : Real.exp (-(3 / 4)) ≤ 64 / 125 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  have hbase : (186 / 125 : ℝ) ≤ 2 - Real.exp (-(3 / 4)) := by linarith
  have hsq : (186 / 125 : ℝ) ^ 2 ≤ noiseThreshold (3 / 4) := by
    rw [noiseThreshold_def]
    exact pow_le_pow_left₀ (by norm_num) hbase 2
  have hcond : (2 : ℝ) < noiseThreshold (3 / 4) := by
    linarith [show (2 : ℝ) < (186 / 125 : ℝ) ^ 2 by norm_num]
  exact ⟨hcond, (existsUnique_feasible_equilibrium_iff (by norm_num) (by norm_num)).mpr hcond⟩

/-- Concrete unfeasible regime witness at `r = 1`, `v = 3`: `noiseThreshold 1 ≤ 3` and no
feasible positive equilibrium exists. -/
theorem not_exists_feasible_equilibrium_one_three :
    noiseThreshold 1 ≤ 3 ∧ ¬ ∃ μ s : ℝ, IsFeasibleEquilibrium 1 3 μ s := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have hbase_pos : 0 < 2 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hbase_lt : 2 - Real.exp (-1) < 5 / 3 := by linarith
  have hcond_lt : noiseThreshold 1 < 3 := by
    rw [noiseThreshold_def]
    have hsq : (2 - Real.exp (-1)) ^ 2 < (5 / 3 : ℝ) ^ 2 := by nlinarith
    linarith [show (5 / 3 : ℝ) ^ 2 < 3 by norm_num]
  have hcond : noiseThreshold 1 ≤ 3 := hcond_lt.le
  refine ⟨hcond, ?_⟩
  rw [exists_feasible_equilibrium_iff one_pos (by norm_num)]
  exact not_lt.mpr hcond

/-- Concrete strong-noise extinction witness at `r = 10`, `v = 4`: no feasible positive
equilibrium exists. -/
theorem not_exists_feasible_equilibrium_ten_four :
    ¬ ∃ μ s : ℝ, IsFeasibleEquilibrium 10 4 μ s :=
  not_exists_feasible_equilibrium_of_four_le (by norm_num) le_rfl

end ParameterRegimes

/-! ### Section 4: Jacobian of `closureMap` and Exact Local Asymptotic Stability Witness -/

section JacobianAndStability

/-- Coordinate Jacobian matrix of `closureMap r v` at `(μ, s)` with respect to the standard
ordered basis `((1, 0), (0, 1))` of `ℝ × ℝ`. -/
def closureJacobian (r v μ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := fderiv ℝ (closureMap r v) (μ, s)
  Matrix.of ![![(L (1, 0)).1, (L (0, 1)).1], ![(L (1, 0)).2, (L (0, 1)).2]]

/-- Definitional unfolding of `closureJacobian`. -/
theorem closureJacobian_def (r v μ s : ℝ) :
    closureJacobian r v μ s =
      let L := fderiv ℝ (closureMap r v) (μ, s)
      Matrix.of ![![(L (1, 0)).1, (L (0, 1)).1], ![(L (1, 0)).2, (L (0, 1)).2]] :=
  rfl

/-- Identification of `closureJacobian r v μ s` from an explicit Fréchet derivative `L`. -/
theorem closureJacobian_eq_of_hasFDerivAt {r v μ s : ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hF : HasFDerivAt (closureMap r v) L (μ, s)) :
    closureJacobian r v μ s =
      Matrix.of ![![(L (1, 0)).1, (L (0, 1)).1], ![(L (1, 0)).2, (L (0, 1)).2]] := by
  rw [closureJacobian_def, hF.fderiv]

private lemma linear_prod_apply_eq_jacobian (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (w : ℝ × ℝ) :
    L w =
      ((L (1, 0)).1 * w.1 + (L (0, 1)).1 * w.2,
       (L (1, 0)).2 * w.1 + (L (0, 1)).2 * w.2) := by
  have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  ext <;> simp [smul_eq_mul] <;> ring

/-- If `(μ, s)` is a feasible equilibrium of `closureMap r v` (`0 < r`) whose coordinate Jacobian
satisfies `schurInequalities`, then `(μ, s)` is discrete-time locally asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_closureMap_of_schurInequalities
    {r v μ s : ℝ} (hr : 0 < r) (hfeas : IsFeasibleEquilibrium r v μ s)
    (hJ : schurInequalities (closureJacobian r v μ s)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (closureMap r v) (μ, s) := by
  obtain ⟨hμ, hs, hmean, hvar⟩ := (isFeasibleEquilibrium_iff r v μ s).mp hfeas
  have hfix : closureMap r v (μ, s) = (μ, s) := by
    rw [closureMap_apply, hmean, hvar]
  have hF : HasFDerivAt (closureMap r v) (fderiv ℝ (closureMap r v) (μ, s)) (μ, s) :=
    (differentiableAt_closureMap hr hμ hs).hasFDerivAt
  refine isDiscreteLocallyAsymptoticallyStable_prod_of_schurInequalities hfix hF ?_ hJ
  intro w
  rw [closureJacobian_def]
  exact linear_prod_apply_eq_jacobian (fderiv ℝ (closureMap r v) (μ, s)) w

/-- If `(μ, s)` is a feasible equilibrium of `closureMap r v` (`0 < r`) whose coordinate Jacobian
satisfies `schurInequalities`, then `(μ, s)` is a discrete-time attracting fixed point. -/
theorem isDiscreteAttractingPt_closureMap_of_schurInequalities
    {r v μ s : ℝ} (hr : 0 < r) (hfeas : IsFeasibleEquilibrium r v μ s)
    (hJ : schurInequalities (closureJacobian r v μ s)) :
    Dynamics.IsDiscreteAttractingPt (closureMap r v) (μ, s) := by
  obtain ⟨hμ, hs, hmean, hvar⟩ := (isFeasibleEquilibrium_iff r v μ s).mp hfeas
  have hfix : closureMap r v (μ, s) = (μ, s) := by
    rw [closureMap_apply, hmean, hvar]
  have hF : HasFDerivAt (closureMap r v) (fderiv ℝ (closureMap r v) (μ, s)) (μ, s) :=
    (differentiableAt_closureMap hr hμ hs).hasFDerivAt
  refine isDiscreteAttractingPt_prod_of_schurInequalities hfix hF ?_ hJ
  intro w
  rw [closureJacobian_def]
  exact linear_prod_apply_eq_jacobian (fderiv ℝ (closureMap r v) (μ, s)) w

private lemma clm_prod_ext {L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ}
    (h1 : L₁ (1, 0) = L₂ (1, 0)) (h2 : L₁ (0, 1) = L₂ (0, 1)) : L₁ = L₂ := by
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

private lemma hasFDerivAt_div_real {f g : (ℝ × ℝ) → ℝ} {f' g' : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) (h0 : g p ≠ 0) :
    HasFDerivAt (fun q ↦ f q / g q) ((g p)⁻¹ • f' - (f p / g p ^ 2) • g') p := by
  have hinv : HasFDerivAt (fun q ↦ (g q)⁻¹) (-(g p ^ 2)⁻¹ • g') p := by
    refine ((hasFDerivAt_inv h0).comp p hg).congr_fderiv (clm_prod_ext ?_ ?_) <;>
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have hmul : HasFDerivAt (fun q ↦ f q * (g q)⁻¹)
      (f p • (-(g p ^ 2)⁻¹ • g') + (g p)⁻¹ • f') p :=
    hf.fun_mul hinv
  have heq : (fun q ↦ f q / g q) = fun q ↦ f q * (g q)⁻¹ := by
    ext q
    exact div_eq_mul_inv (f q) (g q)
  rw [heq]
  refine hmul.congr_fderiv (clm_prod_ext ?_ ?_) <;>
    · simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- Exact closed-form feasible equilibrium at `r₀ = 2 * Real.log 2`, `v₀ = 27 / 16`,
`μ₀ = 1 / (2 * Real.log 2)`, `s₀ = 1 / (4 * Real.log 2 ^ 2)` (corresponding to `z* = 1`, `k* = 1`,
and `noiseThreshold r₀ = 49 / 16`). -/
theorem isFeasibleEquilibrium_two_log_two :
    let r₀ : ℝ := 2 * Real.log 2
    let v₀ : ℝ := 27 / 16
    let μ₀ : ℝ := 1 / (2 * Real.log 2)
    let s₀ : ℝ := 1 / (4 * Real.log 2 ^ 2)
    0 < r₀ ∧ 1 < v₀ ∧ noiseThreshold r₀ = 49 / 16 ∧ v₀ < noiseThreshold r₀ ∧
      auxFunc 1 r₀ v₀ = 0 ∧ IsFeasibleEquilibrium r₀ v₀ μ₀ s₀ := by
  intro r₀ v₀ μ₀ s₀
  have ha_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr₀ : 0 < r₀ := by positivity
  have hv₀ : 1 < v₀ := by norm_num
  have hexp_r : Real.exp r₀ = 4 := by
    have hlog4 : r₀ = Real.log (2 ^ 2) := by
      rw [Real.log_pow]
      norm_num [r₀]
    rw [hlog4, Real.exp_log (by positivity)]
    norm_num
  have hexp_neg_r : Real.exp (-r₀) = 1 / 4 := by
    rw [Real.exp_neg, hexp_r]
    norm_num
  have hthresh : noiseThreshold r₀ = 49 / 16 := by
    rw [noiseThreshold_def, hexp_neg_r]
    norm_num
  have hv_lt : v₀ < noiseThreshold r₀ := by
    rw [hthresh]
    norm_num [v₀]
  have hlog27_16 : Real.log v₀ = 3 * Real.log 3 - 4 * Real.log 2 := by
    have hv_eq : v₀ = (3 : ℝ) ^ 3 / (2 : ℝ) ^ 4 := by norm_num [v₀]
    rw [hv_eq, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have haux : auxFunc 1 r₀ v₀ = 0 := by
    rw [auxFunc_def]
    have h12 : (1 : ℝ) + 1 = 2 := by norm_num
    have h13 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
    rw [h12, h13, hlog27_16]
    have hdiv : r₀ / Real.log 2 = 2 := by
      dsimp only [r₀]
      field_simp [ha_pos.ne']
    rw [hdiv]
    dsimp only [r₀]
    ring
  have hμ_eq : μ₀ = eqMeanFromZ 1 r₀ := by
    rw [eqMeanFromZ_def]
    dsimp only [r₀, μ₀]
    have h12 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h12]
    field_simp [ha_pos.ne']
    ring
  have hs_eq : s₀ = eqVarFromZ 1 r₀ := by
    rw [eqVarFromZ_def, ← hμ_eq]
    dsimp only [r₀, μ₀, s₀]
    field_simp [ha_pos.ne']
    ring
  have hlog_lt : Real.log (1 + 1) < r₀ := by
    have h12 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h12]
    dsimp only [r₀]
    linarith
  have hfeas : IsFeasibleEquilibrium r₀ v₀ μ₀ s₀ := by
    rw [hμ_eq, hs_eq]
    exact isFeasibleEquilibrium_of_auxFunc_eq_zero hr₀ (by positivity) one_pos hlog_lt haux
  exact ⟨hr₀, hv₀, hthresh, hv_lt, haux, hfeas⟩

/-- Explicit Fréchet derivative and Jacobian matrix of `closureMap` at the closed-form equilibrium
`r₀ = 2 * Real.log 2`, `v₀ = 27 / 16`, `μ₀ = 1 / (2 * Real.log 2)`, `s₀ = 1 / (4 * Real.log 2 ^ 2)`.
-/
theorem hasFDerivAt_closureMap_two_log_two :
    let r₀ : ℝ := 2 * Real.log 2
    let v₀ : ℝ := 27 / 16
    let μ₀ : ℝ := 1 / (2 * Real.log 2)
    let s₀ : ℝ := 1 / (4 * Real.log 2 ^ 2)
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![2 - 2 * Real.log 2, 2 * Real.log 2 * (Real.log 2 - 1)],
        ![(1 + 2 * Real.log 2 - 2 * Real.log 3) / Real.log 2,
          2 * Real.log 3 - 2 * Real.log 2 - 1]]
    let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (J₀ 0 0 • fst + J₀ 0 1 • snd).prod (J₀ 1 0 • fst + J₀ 1 1 • snd)
    HasFDerivAt (closureMap r₀ v₀) L₀ (μ₀, s₀) ∧ closureJacobian r₀ v₀ μ₀ s₀ = J₀ := by
  intro r₀ v₀ μ₀ s₀ fst snd J₀ L₀
  set a : ℝ := Real.log 2
  set b : ℝ := Real.log 3
  have ha_pos : 0 < a := Real.log_pos (by norm_num)
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hμ_pos : 0 < μ₀ := by positivity
  have hs_pos : 0 < s₀ := by positivity
  let p₀ : ℝ × ℝ := (μ₀, s₀)
  have hr₀_eq : r₀ = 2 * a := rfl
  have hexp_r : Real.exp r₀ = 4 := by
    have hlog4 : r₀ = Real.log (2 ^ 2) := by
      rw [Real.log_pow]
      norm_num [r₀]
    rw [hlog4, Real.exp_log (by positivity)]
    norm_num
  have hexp_2r : Real.exp (2 * r₀) = 16 := by
    have hlog16 : 2 * r₀ = Real.log (2 ^ 4) := by
      rw [Real.log_pow]
      dsimp only [r₀]
      push_cast
      ring
    rw [hlog16, Real.exp_log (by positivity)]
    norm_num
  have hv_exp2r : v₀ * Real.exp (2 * r₀) = 27 := by
    rw [hexp_2r]
    norm_num [v₀]
  have hk_val : gammaShape μ₀ s₀ = 1 := by
    rw [gammaShape_def]
    dsimp only [μ₀, s₀]
    field_simp [ha_ne]
    ring
  have hθ_val : gammaScale μ₀ s₀ = μ₀ := by
    rw [gammaScale_def]
    dsimp only [μ₀, s₀]
    field_simp [ha_ne]
    ring
  have hz_val : r₀ * gammaScale μ₀ s₀ = 1 := by
    rw [hθ_val]
    dsimp only [r₀, μ₀]
    field_simp [ha_ne]
  have ha_eq : Real.log 2 = a := rfl
  have hb_eq : Real.log 3 = b := rfl
  have hshape_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2) ((4 * a) • fst - (4 * a ^ 2) • snd) p₀ := by
    have heq : (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2) = fun p : ℝ × ℝ ↦ p.1 ^ 2 / p.2 := by
      ext p
      exact gammaShape_def p.1 p.2
    rw [heq]
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) ((2 * μ₀) • fst) p₀ := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀)).pow 2
      refine h.congr_fderiv (clm_prod_ext ?_ ?_) <;>
        simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, p₀, fst,
          Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    have hdiv := hasFDerivAt_div_real hnum (hasFDerivAt_snd (p := p₀)) hs_pos.ne'
    refine hdiv.congr_fderiv (clm_prod_ext ?_ ?_) <;>
      · dsimp only [p₀, fst, snd, μ₀, s₀]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [ha_eq]
        field_simp [ha_ne]
        ring
  have hscale_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ gammaScale p.1 p.2) ((2 * a) • snd - fst) p₀ := by
    have heq : (fun p : ℝ × ℝ ↦ gammaScale p.1 p.2) = fun p : ℝ × ℝ ↦ p.2 / p.1 := by
      ext p
      exact gammaScale_def p.1 p.2
    rw [heq]
    have hdiv := hasFDerivAt_div_real (hasFDerivAt_snd (p := p₀)) (hasFDerivAt_fst (p := p₀))
      hμ_pos.ne'
    refine hdiv.congr_fderiv (clm_prod_ext ?_ ?_) <;>
      · dsimp only [p₀, fst, snd, μ₀, s₀]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [ha_eq]
        field_simp [ha_ne]
        ring
  have hbase1_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ 1 + r₀ * gammaScale p.1 p.2)
        (-(2 * a) • fst + (4 * a ^ 2) • snd) p₀ := by
    have h := (hscale_deriv.const_mul r₀).const_add (1 : ℝ)
    refine h.congr_fderiv (clm_prod_ext ?_ ?_) <;>
      · dsimp only [fst, snd]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [hr₀_eq]
        ring
  have hpow1_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + r₀ * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 1))
        ((-8 * a + 16 * a ^ 2) • fst + (16 * a ^ 2 - 16 * a ^ 3) • snd) p₀ := by
    have hexp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2 + 1)
        ((4 * a) • fst - (4 * a ^ 2) • snd) p₀ :=
      hshape_deriv.add_const (1 : ℝ)
    have hbase1_val : (1 + r₀ * gammaScale p₀.1 p₀.2) = 2 := by
      dsimp only [p₀]
      rw [hz_val]
      norm_num
    have hexp1_val : gammaShape p₀.1 p₀.2 + 1 = 2 := by
      dsimp only [p₀]
      rw [hk_val]
      norm_num
    have hrpow := hbase1_deriv.rpow hexp1 (by rw [hbase1_val]; norm_num)
    refine hrpow.congr_fderiv ?_
    rw [hbase1_val, hexp1_val]
    have h2m1 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2m1, h22]
    refine clm_prod_ext ?_ ?_ <;>
      · dsimp only [fst, snd]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [ha_eq]
        ring
  have hmean_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ closureMean r₀ p.1 p.2)
        (J₀ 0 0 • fst + J₀ 0 1 • snd) p₀ := by
    have heq : (fun p : ℝ × ℝ ↦ closureMean r₀ p.1 p.2) =
        fun p : ℝ × ℝ ↦ Real.exp r₀ * (p.1 / (1 + r₀ * gammaScale p.1 p.2) ^
          (gammaShape p.1 p.2 + 1)) := by
      ext p
      exact closureMean_def r₀ p.1 p.2
    rw [heq]
    have hpow1_val : (1 + r₀ * gammaScale p₀.1 p₀.2) ^ (gammaShape p₀.1 p₀.2 + 1) = 4 := by
      dsimp only [p₀]
      rw [hz_val, hk_val]
      norm_num
    have hdiv := (hasFDerivAt_div_real (hasFDerivAt_fst (p := p₀)) hpow1_deriv
      (by rw [hpow1_val]; norm_num)).const_mul (Real.exp r₀)
    have hJ00 : J₀ 0 0 = 2 - 2 * a := by simp [J₀, a]
    have hJ01 : J₀ 0 1 = 2 * a * (a - 1) := by simp [J₀, a]
    refine hdiv.congr_fderiv ?_
    rw [hexp_r, hpow1_val, hJ00, hJ01]
    refine clm_prod_ext ?_ ?_ <;>
      · dsimp only [p₀, fst, snd, μ₀]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [ha_eq]
        field_simp [ha_ne]
        ring
  have hbase2_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ 1 + 2 * r₀ * gammaScale p.1 p.2)
        (-(4 * a) • fst + (8 * a ^ 2) • snd) p₀ := by
    have heq : (fun p : ℝ × ℝ ↦ 1 + 2 * r₀ * gammaScale p.1 p.2) =
        fun p : ℝ × ℝ ↦ 1 + (2 * r₀) * gammaScale p.1 p.2 := by
      ext p
      ring
    rw [heq]
    have h := (hscale_deriv.const_mul (2 * r₀)).const_add (1 : ℝ)
    refine h.congr_fderiv (clm_prod_ext ?_ ?_) <;>
      · dsimp only [fst, snd]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [hr₀_eq]
        ring
  have hpow2_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + 2 * r₀ * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 2))
        ((27 * (-4 * a + 4 * a * b)) • fst + (27 * (8 * a ^ 2 - 4 * a ^ 2 * b)) • snd) p₀ := by
    have hexp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ gammaShape p.1 p.2 + 2)
        ((4 * a) • fst - (4 * a ^ 2) • snd) p₀ :=
      hshape_deriv.add_const (2 : ℝ)
    have hbase2_val : 1 + 2 * r₀ * gammaScale p₀.1 p₀.2 = 3 := by
      dsimp only [p₀]
      rw [mul_assoc, hz_val]
      norm_num
    have hexp2_val : gammaShape p₀.1 p₀.2 + 2 = 3 := by
      dsimp only [p₀]
      rw [hk_val]
      norm_num
    have hrpow := hbase2_deriv.rpow hexp2 (by rw [hbase2_val]; norm_num)
    refine hrpow.congr_fderiv ?_
    rw [hbase2_val, hexp2_val]
    have h3m1 : (3 : ℝ) ^ ((3 : ℝ) - 1) = 9 := by norm_num
    have h33 : (3 : ℝ) ^ (3 : ℝ) = 27 := by norm_num
    rw [h3m1, h33]
    refine clm_prod_ext ?_ ?_ <;>
      · dsimp only [fst, snd]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [hb_eq]
        ring
  have hT₁_deriv :
      HasFDerivAt
        (fun p : ℝ × ℝ ↦
          v₀ * Real.exp (2 * r₀) *
            ((p.1 ^ 2 + p.2) / (1 + 2 * r₀ * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 2)))
        (((3 - 2 * b) / a) • fst + (2 * b - 3) • snd) p₀ := by
    have hnum1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) ((2 * μ₀) • fst) p₀ := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀)).pow 2
      refine h.congr_fderiv (clm_prod_ext ?_ ?_) <;>
        simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, p₀, fst,
          Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2) ((2 * μ₀) • fst + snd) p₀ :=
      hnum1.add (hasFDerivAt_snd (p := p₀))
    have hpow2_val : (1 + 2 * r₀ * gammaScale p₀.1 p₀.2) ^ (gammaShape p₀.1 p₀.2 + 2) = 27 := by
      dsimp only [p₀]
      rw [mul_assoc, hz_val, hk_val]
      norm_num
    have hdiv := (hasFDerivAt_div_real hnum hpow2_deriv
      (by rw [hpow2_val]; norm_num)).const_mul (v₀ * Real.exp (2 * r₀))
    refine hdiv.congr_fderiv ?_
    rw [hv_exp2r, hpow2_val]
    refine clm_prod_ext ?_ ?_ <;>
      · dsimp only [p₀, fst, snd, μ₀, s₀]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [ha_eq]
        field_simp [ha_ne]
        ring
  have hmean_sq_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ closureMean r₀ p.1 p.2 ^ 2)
        ((2 / a - 2) • fst + (2 * a - 2) • snd) p₀ := by
    have hsq := hmean_deriv.pow 2
    have hmean_val : closureMean r₀ p₀.1 p₀.2 = μ₀ := by
      dsimp only [p₀]
      rw [closureMean_def, hexp_r, hz_val, hk_val]
      norm_num
      ring
    have hJ00 : J₀ 0 0 = 2 - 2 * a := by simp [J₀, a]
    have hJ01 : J₀ 0 1 = 2 * a * (a - 1) := by simp [J₀, a]
    refine hsq.congr_fderiv ?_
    rw [hmean_val, hJ00, hJ01]
    refine clm_prod_ext ?_ ?_ <;>
      · dsimp only [fst, snd, μ₀]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
          Nat.cast_ofNat]
        rw [ha_eq]
        field_simp [ha_ne]
  have hT₂_ev :
      (fun p : ℝ × ℝ ↦
        Real.exp (2 * r₀) *
          (p.1 ^ 2 / (1 + r₀ * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1)))) =ᶠ[𝓝 p₀]
      fun p : ℝ × ℝ ↦ closureMean r₀ p.1 p.2 ^ 2 := by
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ 1 + r₀ * gammaScale p.1 p.2) p₀ := by
      have hheq : (fun p : ℝ × ℝ ↦ 1 + r₀ * gammaScale p.1 p.2) =
          fun p : ℝ × ℝ ↦ 1 + r₀ * (p.2 / p.1) := by
        ext p
        rw [gammaScale_def]
      rw [hheq]
      exact continuousAt_const.add
        (continuousAt_const.mul (continuousAt_snd.div continuousAt_fst hμ_pos.ne'))
    have hpos_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, 0 < 1 + r₀ * gammaScale p.1 p.2 := by
      refine hcont.eventually (Ioi_mem_nhds ?_)
      dsimp only [p₀]
      rw [hz_val]
      norm_num
    filter_upwards [hpos_ev] with p hp
    rw [closureMean_def, mul_pow, div_pow, ← Real.exp_nat_mul]
    have hexp_eq : (2 : ℕ) * r₀ = 2 * r₀ := by norm_num
    have hpow_eq :
        ((1 + r₀ * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 1)) ^ 2 =
          (1 + r₀ * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp.le]
      congr 1
      ring
    rw [hexp_eq, hpow_eq]
  have hT₂_deriv :
      HasFDerivAt
        (fun p : ℝ × ℝ ↦
          Real.exp (2 * r₀) *
            (p.1 ^ 2 / (1 + r₀ * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1))))
        ((2 / a - 2) • fst + (2 * a - 2) • snd) p₀ :=
    hmean_sq_deriv.congr_of_eventuallyEq hT₂_ev
  have hvar_deriv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ closureVar r₀ v₀ p.1 p.2)
        (J₀ 1 0 • fst + J₀ 1 1 • snd) p₀ := by
    have heq : (fun p : ℝ × ℝ ↦ closureVar r₀ v₀ p.1 p.2) =
        fun p : ℝ × ℝ ↦
          v₀ * Real.exp (2 * r₀) *
            ((p.1 ^ 2 + p.2) / (1 + 2 * r₀ * gammaScale p.1 p.2) ^ (gammaShape p.1 p.2 + 2)) -
          Real.exp (2 * r₀) *
            (p.1 ^ 2 / (1 + r₀ * gammaScale p.1 p.2) ^ (2 * (gammaShape p.1 p.2 + 1))) := by
      ext p
      exact closureVar_def r₀ v₀ p.1 p.2
    have hJ10 : J₀ 1 0 = (1 + 2 * a - 2 * b) / a := by simp [J₀, a, b]
    have hJ11 : J₀ 1 1 = 2 * b - 2 * a - 1 := by simp [J₀, a, b]
    rw [heq]
    refine (hT₁_deriv.sub hT₂_deriv).congr_fderiv ?_
    rw [hJ10, hJ11]
    refine clm_prod_ext ?_ ?_ <;>
      · dsimp only [fst, snd]
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [ha_ne]
        ring
  have hmap_deriv : HasFDerivAt (closureMap r₀ v₀) L₀ p₀ := by
    have heq : closureMap r₀ v₀ =
        fun p : ℝ × ℝ ↦ (closureMean r₀ p.1 p.2, closureVar r₀ v₀ p.1 p.2) :=
      funext fun p ↦ closureMap_def r₀ v₀ p
    rw [heq]
    exact hmean_deriv.prodMk hvar_deriv
  have hJ_eq : closureJacobian r₀ v₀ μ₀ s₀ = J₀ := by
    rw [closureJacobian_eq_of_hasFDerivAt hmap_deriv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L₀, fst, snd]
  exact ⟨hmap_deriv, hJ_eq⟩

/-- Trace, determinant, and Schur inequalities for the closed-form Jacobian at
`r₀ = 2 * Real.log 2`, `v₀ = 27 / 16`. -/
theorem schurInequalities_closureJacobian_two_log_two :
    let r₀ : ℝ := 2 * Real.log 2
    let v₀ : ℝ := 27 / 16
    let μ₀ : ℝ := 1 / (2 * Real.log 2)
    let s₀ : ℝ := 1 / (4 * Real.log 2 ^ 2)
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![2 - 2 * Real.log 2, 2 * Real.log 2 * (Real.log 2 - 1)],
        ![(1 + 2 * Real.log 2 - 2 * Real.log 3) / Real.log 2,
          2 * Real.log 3 - 2 * Real.log 2 - 1]]
    J₀.det = 0 ∧ J₀.trace = 1 + 2 * Real.log 3 - 4 * Real.log 2 ∧
      schurInequalities J₀ ∧ schurInequalities (closureJacobian r₀ v₀ μ₀ s₀) := by
  intro r₀ v₀ μ₀ s₀ J₀
  have ha_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdet : J₀.det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [J₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [ha_ne]
    ring
  have htrace : J₀.trace = 1 + 2 * Real.log 3 - 4 * Real.log 2 := by
    rw [Matrix.trace_fin_two]
    simp only [J₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hlog34 : 2 * Real.log 3 < 4 * Real.log 2 := by
    have h34 : (9 : ℝ) < 16 := by norm_num
    have h := Real.log_lt_log (by norm_num) h34
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hexp2 : (16 / 9 : ℝ) < Real.exp 2 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have hpow : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
      have heq : Real.exp 1 ^ 2 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith
  have hlog16_9 : 4 * Real.log 2 - 2 * Real.log 3 < 2 := by
    have h := Real.log_lt_log (by norm_num) hexp2
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow] at h
    norm_cast at h
  have hschur : schurInequalities J₀ := by
    rw [schurInequalities_iff, hdet, htrace]
    exact ⟨by linarith, by linarith, by norm_num⟩
  have hJ_eq := (hasFDerivAt_closureMap_two_log_two).2
  refine ⟨hdet, htrace, hschur, ?_⟩
  rwa [hJ_eq]

/-- Schur stability of the closed-form Jacobian at `r₀ = 2 * Real.log 2`, `v₀ = 27 / 16`. -/
theorem isSchurStable_closureJacobian_two_log_two :
    (closureJacobian (2 * Real.log 2) (27 / 16)
      (1 / (2 * Real.log 2)) (1 / (4 * Real.log 2 ^ 2))).IsSchurStable :=
  (isSchurStable_iff_schurInequalities _).mpr
    schurInequalities_closureJacobian_two_log_two.2.2.2

/-- **Exact closed-form locally asymptotically stable equilibrium witness**: at
`r₀ = 2 * Real.log 2`, `v₀ = 27 / 16`, the equilibrium
`(1 / (2 * Real.log 2), 1 / (4 * Real.log 2 ^ 2))` of `closureMap` is discrete-time locally
asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_closureMap_two_log_two :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (closureMap (2 * Real.log 2) (27 / 16))
      (1 / (2 * Real.log 2), 1 / (4 * Real.log 2 ^ 2)) :=
  isDiscreteLocallyAsymptoticallyStable_closureMap_of_schurInequalities
    isFeasibleEquilibrium_two_log_two.1
    isFeasibleEquilibrium_two_log_two.2.2.2.2.2
    schurInequalities_closureJacobian_two_log_two.2.2.2

/-- **Exact closed-form attracting equilibrium witness**: at `r₀ = 2 * Real.log 2`, `v₀ = 27 / 16`,
the equilibrium `(1 / (2 * Real.log 2), 1 / (4 * Real.log 2 ^ 2))` of `closureMap` is a
discrete-time attracting fixed point. -/
theorem isDiscreteAttractingPt_closureMap_two_log_two :
    Dynamics.IsDiscreteAttractingPt
      (closureMap (2 * Real.log 2) (27 / 16))
      (1 / (2 * Real.log 2), 1 / (4 * Real.log 2 ^ 2)) :=
  isDiscreteAttractingPt_closureMap_of_schurInequalities
    isFeasibleEquilibrium_two_log_two.1
    isFeasibleEquilibrium_two_log_two.2.2.2.2.2
    schurInequalities_closureJacobian_two_log_two.2.2.2

end JacobianAndStability

end

end Papers.arxiv_2601_20523
