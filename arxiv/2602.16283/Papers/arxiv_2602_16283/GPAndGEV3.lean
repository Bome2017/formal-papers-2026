module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Huet, Ilaria Prosdocimi, "Orthogonal
   parametrisations of Extreme-Value distributions", arXiv:2602.16283,
   https://arxiv.org/abs/2602.16283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16283.Preliminaries
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Generalized Pareto and Three-Parameter GEV Fisher Information and Orthogonality

This module formalizes the Fisher information matrices, analytical score-product derivations, and
Cox–Reid orthogonal reparametrisation results for the two- and three-parameter Generalised Pareto
(`GP`) distributions and the three-parameter Generalised Extreme-Value (`GEV`) distribution from
Nathan Huet and Ilaria Prosdocimi, *Orthogonal parametrisations of Extreme-Value distributions*
(`arXiv:2602.16283`).

## Main Contents

* **GP Fisher information matrices (Appendix A.4)**: `gp2FisherMatrix` (`Fin 2`, indices `(σ, ξ)`)
  and `gp3FisherMatrix` (`Fin 3`, indices `(μ, σ, ξ)`), independence of `μ`
  (`gp3FisherMatrix_independent_of_mu`), `(σ, ξ)` submatrix agreement
  (`gp3FisherMatrix_submatrix_sigma_xi`), and analytical score-product integral proofs on
  `TauCeti.Probability.generalizedParetoMeasure` (`gp2_fisher_sigma_sigma`, `gp2_fisher_sigma_xi`,
  `gp2_fisher_xi_xi`).
* **Remark 3.1 (`rem:GPD`)**: Cox–Reid PDE equivalence, orthogonality, and ODE uniqueness for the
  two-parameter GP transformed scale `C₃(ν) / (ξ + 1)` and transformed shape `C₄(ζ) - log σ / 2`,
  and the three-parameter GP coupled PDE system, determinant, orthogonality of
  `(C₆(μ, ν), C₅(μ, ν) / (ξ + 1), ξ)`, and uniqueness.
* **Three-parameter GEV Fisher matrix & Remark 3.2 (`rem:3-GEV`)**: `gevAuxP`, `gevAuxQ`,
  `gevFisherMatrix`, symmetry, `2 × 2` nuisance determinant, and instantiation of
  `coxReid_pde_two_cramer` (`gev3_orthogonal_pde_cramer`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2602_16283

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

public section

/-! ### Generalized Pareto Fisher Information Matrices -/

/-- Fisher information matrix of the two-parameter Generalised Pareto distribution `GP(σ, ξ)` in
coordinates `(0 = σ, 1 = ξ)` for `σ > 0` and `ξ > -1/2`. -/
noncomputable def gp2FisherMatrix (σ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (σ ^ 2 * (1 + 2 * ξ)), 1 / (σ * (1 + ξ) * (1 + 2 * ξ));
     1 / (σ * (1 + ξ) * (1 + 2 * ξ)), 2 / ((1 + ξ) * (1 + 2 * ξ))]

/-- Definitional unfolding of `gp2FisherMatrix`. -/
theorem gp2FisherMatrix_def (σ ξ : ℝ) :
    gp2FisherMatrix σ ξ =
      !![1 / (σ ^ 2 * (1 + 2 * ξ)), 1 / (σ * (1 + ξ) * (1 + 2 * ξ));
         1 / (σ * (1 + ξ) * (1 + 2 * ξ)), 2 / ((1 + ξ) * (1 + 2 * ξ))] := by
  rfl

/-- `(0, 0)` entry (`i_{σσ}`) of `gp2FisherMatrix`. -/
@[simp]
theorem gp2FisherMatrix_zero_zero (σ ξ : ℝ) :
    gp2FisherMatrix σ ξ 0 0 = 1 / (σ ^ 2 * (1 + 2 * ξ)) := by
  rfl

/-- `(0, 1)` entry (`i_{σξ}`) of `gp2FisherMatrix`. -/
@[simp]
theorem gp2FisherMatrix_zero_one (σ ξ : ℝ) :
    gp2FisherMatrix σ ξ 0 1 = 1 / (σ * (1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `(1, 0)` entry (`i_{ξσ}`) of `gp2FisherMatrix`. -/
@[simp]
theorem gp2FisherMatrix_one_zero (σ ξ : ℝ) :
    gp2FisherMatrix σ ξ 1 0 = 1 / (σ * (1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `(1, 1)` entry (`i_{ξξ}`) of `gp2FisherMatrix`. -/
@[simp]
theorem gp2FisherMatrix_one_one (σ ξ : ℝ) :
    gp2FisherMatrix σ ξ 1 1 = 2 / ((1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `gp2FisherMatrix σ ξ` is symmetric. -/
theorem gp2FisherMatrix_isSymm (σ ξ : ℝ) : (gp2FisherMatrix σ ξ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Fisher information matrix of the three-parameter Generalised Pareto distribution `GP(μ, σ, ξ)`
in coordinates `(0 = μ, 1 = σ, 2 = ξ)` for `σ > 0` and `ξ > -1/2`. -/
noncomputable def gp3FisherMatrix (_μ σ ξ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(ξ + 1) ^ 2 / (σ ^ 2 * (1 + 2 * ξ)), -ξ / (σ ^ 2 * (1 + 2 * ξ)),
       -ξ / (σ * (1 + ξ) * (1 + 2 * ξ));
     -ξ / (σ ^ 2 * (1 + 2 * ξ)), 1 / (σ ^ 2 * (1 + 2 * ξ)),
       1 / (σ * (1 + ξ) * (1 + 2 * ξ));
     -ξ / (σ * (1 + ξ) * (1 + 2 * ξ)), 1 / (σ * (1 + ξ) * (1 + 2 * ξ)),
       2 / ((1 + ξ) * (1 + 2 * ξ))]

/-- Definitional unfolding of `gp3FisherMatrix`. -/
theorem gp3FisherMatrix_def (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ =
      !![(ξ + 1) ^ 2 / (σ ^ 2 * (1 + 2 * ξ)), -ξ / (σ ^ 2 * (1 + 2 * ξ)),
           -ξ / (σ * (1 + ξ) * (1 + 2 * ξ));
         -ξ / (σ ^ 2 * (1 + 2 * ξ)), 1 / (σ ^ 2 * (1 + 2 * ξ)),
           1 / (σ * (1 + ξ) * (1 + 2 * ξ));
         -ξ / (σ * (1 + ξ) * (1 + 2 * ξ)), 1 / (σ * (1 + ξ) * (1 + 2 * ξ)),
           2 / ((1 + ξ) * (1 + 2 * ξ))] := by
  rfl

/-- `(0, 0)` entry (`i_{μμ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_zero_zero (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 0 0 = (ξ + 1) ^ 2 / (σ ^ 2 * (1 + 2 * ξ)) := by
  rfl

/-- `(0, 1)` entry (`i_{μσ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_zero_one (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 0 1 = -ξ / (σ ^ 2 * (1 + 2 * ξ)) := by
  rfl

/-- `(0, 2)` entry (`i_{μξ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_zero_two (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 0 2 = -ξ / (σ * (1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `(1, 0)` entry (`i_{σμ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_one_zero (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 1 0 = -ξ / (σ ^ 2 * (1 + 2 * ξ)) := by
  rfl

/-- `(1, 1)` entry (`i_{σσ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_one_one (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 1 1 = 1 / (σ ^ 2 * (1 + 2 * ξ)) := by
  rfl

/-- `(1, 2)` entry (`i_{σξ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_one_two (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 1 2 = 1 / (σ * (1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `(2, 0)` entry (`i_{ξμ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_two_zero (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 2 0 = -ξ / (σ * (1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `(2, 1)` entry (`i_{ξσ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_two_one (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 2 1 = 1 / (σ * (1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `(2, 2)` entry (`i_{ξξ}`) of `gp3FisherMatrix`. -/
@[simp]
theorem gp3FisherMatrix_two_two (μ σ ξ : ℝ) :
    gp3FisherMatrix μ σ ξ 2 2 = 2 / ((1 + ξ) * (1 + 2 * ξ)) := by
  rfl

/-- `gp3FisherMatrix μ σ ξ` is symmetric. -/
theorem gp3FisherMatrix_isSymm (μ σ ξ : ℝ) : (gp3FisherMatrix μ σ ξ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- All entries of `gp3FisherMatrix μ σ ξ` are independent of the location/threshold `μ`. -/
theorem gp3FisherMatrix_independent_of_mu (μ₁ μ₂ σ ξ : ℝ) :
    gp3FisherMatrix μ₁ σ ξ = gp3FisherMatrix μ₂ σ ξ := by
  rfl

/-- The `(σ, ξ)` `2 × 2` submatrix of `gp3FisherMatrix μ σ ξ` equals `gp2FisherMatrix σ ξ`. -/
theorem gp3FisherMatrix_submatrix_sigma_xi (μ σ ξ : ℝ) :
    (gp3FisherMatrix μ σ ξ).submatrix Fin.succ Fin.succ = gp2FisherMatrix σ ξ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Analytical Score-Product Derivation for `GP(σ, ξ)` -/

/-- Log-density of `GP(σ, ξ)` on its support `x > 0`, `1 + ξ * x / σ > 0` for `ξ ≠ 0`. -/
noncomputable def gp2LogDensity (σ ξ x : ℝ) : ℝ :=
  -Real.log σ + (-1 - 1 / ξ) * Real.log (1 + ξ * x / σ)

/-- Definitional unfolding of `gp2LogDensity`. -/
theorem gp2LogDensity_def (σ ξ x : ℝ) :
    gp2LogDensity σ ξ x = -Real.log σ + (-1 - 1 / ξ) * Real.log (1 + ξ * x / σ) := by
  rfl

/-- Scale score `∂_σ log f^{GP}(x; σ, ξ)`. -/
noncomputable def gp2ScoreSigma (σ ξ x : ℝ) : ℝ :=
  (x / σ - 1) / (σ * (1 + ξ * x / σ))

/-- Definitional unfolding of `gp2ScoreSigma`. -/
theorem gp2ScoreSigma_def (σ ξ x : ℝ) :
    gp2ScoreSigma σ ξ x = (x / σ - 1) / (σ * (1 + ξ * x / σ)) := by
  rfl

/-- Shape score `∂_ξ log f^{GP}(x; σ, ξ)`. -/
noncomputable def gp2ScoreXi (σ ξ x : ℝ) : ℝ :=
  Real.log (1 + ξ * x / σ) / ξ ^ 2 - (1 + 1 / ξ) * ((x / σ) / (1 + ξ * x / σ))

/-- Definitional unfolding of `gp2ScoreXi`. -/
theorem gp2ScoreXi_def (σ ξ x : ℝ) :
    gp2ScoreXi σ ξ x =
      Real.log (1 + ξ * x / σ) / ξ ^ 2 - (1 + 1 / ξ) * ((x / σ) / (1 + ξ * x / σ)) := by
  rfl

/-- On the support `{x | 0 < x ∧ 0 < 1 + ξ * x / σ}` with `0 < σ` and `ξ ≠ 0`, `gp2LogDensity`
equals `Real.log (generalizedParetoPDFReal σ ξ x)`. -/
theorem gp2LogDensity_eq_log_pdf {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hx : 0 < x) (hb : 0 < 1 + ξ * x / σ) :
    gp2LogDensity σ ξ x = Real.log (TauCeti.Probability.generalizedParetoPDFReal σ ξ x) := by
  rw [TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hσ hξ hx hb,
    gp2LogDensity_def]
  have hpow : 0 < (1 + ξ * x / σ) ^ (-ξ⁻¹ - 1) := Real.rpow_pos_of_pos hb _
  rw [Real.log_div hpow.ne' hσ.ne', Real.log_rpow hb]
  have hexp : -ξ⁻¹ - 1 = -1 - 1 / ξ := by
    field_simp [hξ]
    ring
  rw [hexp]
  ring

/-- Derivative of `gp2LogDensity` with respect to `σ`. -/
theorem hasDerivAt_gp2LogDensity_sigma {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hb : 0 < 1 + ξ * x / σ) :
    HasDerivAt (fun s ↦ gp2LogDensity s ξ x) (gp2ScoreSigma σ ξ x) σ := by
  have hfn : (fun s ↦ gp2LogDensity s ξ x) =
      fun s ↦ -Real.log s + (-1 - 1 / ξ) * Real.log (1 + ξ * x / s) :=
    funext fun s ↦ gp2LogDensity_def s ξ x
  rw [hfn, gp2ScoreSigma_def]
  have hd1 : HasDerivAt (fun s ↦ -Real.log s) (-σ⁻¹) σ :=
    (Real.hasDerivAt_log hσ.ne').neg
  have hdiv : HasDerivAt (fun s ↦ 1 + ξ * x / s) (-(ξ * x) / σ ^ 2) σ := by
    have hinv := ((hasDerivAt_id σ).inv hσ.ne').const_mul (ξ * x)
    convert hinv.const_add (1 : ℝ) using 1
    · funext s
      simp [div_eq_mul_inv]
    · simp only [id_eq]
      ring
  have hd2 : HasDerivAt (fun s ↦ (-1 - 1 / ξ) * Real.log (1 + ξ * x / s))
      ((-1 - 1 / ξ) * ((-(ξ * x) / σ ^ 2) / (1 + ξ * x / σ))) σ :=
    (hdiv.log hb.ne').const_mul (-1 - 1 / ξ)
  have hb' : σ + ξ * x ≠ 0 := by
    have hmul : σ * (1 + ξ * x / σ) = σ + ξ * x := by
      field_simp [hσ.ne']
    nlinarith [mul_pos hσ hb]
  have harg : 1 + ξ * x / σ = (σ + ξ * x) / σ := by
    field_simp [hσ.ne']
  convert hd1.add hd2 using 1
  rw [harg]
  field_simp [hσ.ne', hξ, hb']
  grind

/-- Derivative of `gp2LogDensity` with respect to `ξ`. -/
theorem hasDerivAt_gp2LogDensity_xi {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hb : 0 < 1 + ξ * x / σ) :
    HasDerivAt (fun z ↦ gp2LogDensity σ z x) (gp2ScoreXi σ ξ x) ξ := by
  have hfn : (fun z ↦ gp2LogDensity σ z x) =
      fun z ↦ -Real.log σ + (-1 - 1 / z) * Real.log (1 + z * x / σ) :=
    funext fun z ↦ gp2LogDensity_def σ z x
  rw [hfn, gp2ScoreXi_def]
  have hcoef : HasDerivAt (fun z : ℝ ↦ -1 - 1 / z) (1 / ξ ^ 2) ξ := by
    have hinv := (hasDerivAt_id ξ).inv hξ
    convert hinv.const_sub (-1 : ℝ) using 1
    · funext z
      simp [one_div]
    · simp only [id_eq]
      field_simp [hξ]
  have harg : HasDerivAt (fun z : ℝ ↦ 1 + z * x / σ) (x / σ) ξ := by
    have hmul := ((hasDerivAt_id ξ).mul_const x).div_const σ
    convert hmul.const_add (1 : ℝ) using 1
    · funext z
      simp [add_comm]
    · simp
  have hprod := hcoef.mul (harg.log hb.ne')
  convert hprod.const_add (-Real.log σ) using 1
  field_simp [hσ.ne', hξ, hb.ne']
  ring

private lemma gp2ScoreSigma_map {σ ξ e : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    gp2ScoreSigma σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e) =
      (1 - (ξ + 1) * Real.exp (-(ξ * e))) / (σ * ξ) := by
  rw [gp2ScoreSigma_def, TauCeti.Probability.one_add_mul_generalizedParetoMap_div hσ.ne' ξ e,
    TauCeti.Probability.generalizedParetoMap_of_shape_ne_zero hξ σ e]
  have hexp : Real.exp (ξ * e) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg (ξ * e)]
  field_simp [hσ.ne', hξ, hexp]
  ring

private lemma gp2ScoreXi_map {σ ξ e : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    gp2ScoreXi σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e) =
      (ξ * e - (ξ + 1) * (1 - Real.exp (-(ξ * e)))) / ξ ^ 2 := by
  rw [gp2ScoreXi_def, TauCeti.Probability.one_add_mul_generalizedParetoMap_div hσ.ne' ξ e,
    TauCeti.Probability.generalizedParetoMap_of_shape_ne_zero hξ σ e, Real.log_exp]
  have hexp : Real.exp (ξ * e) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg (ξ * e)]
  field_simp [hσ.ne', hξ, hexp]

private lemma integrable_pow_mul_exp_neg_expMeasure_one (n : ℕ) {α : ℝ} (hα : -1 < α) :
    Integrable (fun e : ℝ ↦ e ^ n * Real.exp (-(α * e))) (expMeasure 1) := by
  have hr : 0 < 1 + α := by linarith
  have hpow : IntegrableOn (fun e : ℝ ↦ ((1 + α) * Real.exp (-((1 + α) * e))) • e ^ n)
      (Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun e : ℝ ↦ e ^ n)).mp (TauCeti.Probability.integrable_pow_expMeasure hr n)
  refine (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos
    (fun e : ℝ ↦ e ^ n * Real.exp (-(α * e)))).mpr ?_
  refine IntegrableOn.congr_fun (hpow.smul (1 + α)⁻¹) (fun e _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.smul_apply, smul_eq_mul]
  have hadd : Real.exp (-(1 * e)) * Real.exp (-(α * e)) = Real.exp (-((1 + α) * e)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show 1 * Real.exp (-(1 * e)) * (e ^ n * Real.exp (-(α * e))) =
      e ^ n * (Real.exp (-(1 * e)) * Real.exp (-(α * e))) by ring, hadd]
  field_simp [hr.ne']

private lemma integral_pow_mul_exp_neg_expMeasure_one (n : ℕ) {α : ℝ} (hα : -1 < α) :
    ∫ e : ℝ, e ^ n * Real.exp (-(α * e)) ∂(expMeasure 1) =
      (Nat.factorial n : ℝ) / (1 + α) ^ (n + 1) := by
  have hr : 0 < 1 + α := by linarith
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  have hcongr :
      ∫ e in Ioi (0 : ℝ), (1 * Real.exp (-(1 * e))) • (e ^ n * Real.exp (-(α * e))) =
        ∫ e in Ioi (0 : ℝ), (1 + α)⁻¹ • (((1 + α) * Real.exp (-((1 + α) * e))) • e ^ n) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun e _ ↦ ?_
    simp only [smul_eq_mul]
    have hadd : Real.exp (-(1 * e)) * Real.exp (-(α * e)) = Real.exp (-((1 + α) * e)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show 1 * Real.exp (-(1 * e)) * (e ^ n * Real.exp (-(α * e))) =
        e ^ n * (Real.exp (-(1 * e)) * Real.exp (-(α * e))) by ring, hadd]
    field_simp [hr.ne']
  rw [hcongr, integral_smul, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr,
    TauCeti.Probability.integral_pow_expMeasure hr n, smul_eq_mul, pow_succ']
  field_simp [hr.ne']

private lemma integral_exp_lincomb_expMeasure_one {ξ : ℝ} (hξ : -1 / 2 < ξ)
    (c0 c1 c2 c3 c4 c5 : ℝ) :
    ∫ e : ℝ, (c0 + c1 * e + c2 * e ^ 2 + c3 * Real.exp (-(ξ * e)) +
        c4 * (e * Real.exp (-(ξ * e))) + c5 * Real.exp (-((2 * ξ) * e))) ∂(expMeasure 1) =
      c0 + c1 + 2 * c2 + c3 / (1 + ξ) + c4 / (1 + ξ) ^ 2 + c5 / (1 + 2 * ξ) := by
  have h1 : -1 < ξ := by linarith
  have h2 : -1 < 2 * ξ := by linarith
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hint0 : Integrable (fun _ : ℝ ↦ c0) (expMeasure 1) := integrable_const c0
  have hint1 : Integrable (fun e : ℝ ↦ c1 * e) (expMeasure 1) := by
    simpa [pow_one] using (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).const_mul c1
  have hint2 : Integrable (fun e : ℝ ↦ c2 * e ^ 2) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure one_pos 2).const_mul c2
  have hint3 : Integrable (fun e : ℝ ↦ c3 * Real.exp (-(ξ * e))) (expMeasure 1) := by
    simpa using (integrable_pow_mul_exp_neg_expMeasure_one 0 h1).const_mul c3
  have hint4 : Integrable (fun e : ℝ ↦ c4 * (e * Real.exp (-(ξ * e)))) (expMeasure 1) := by
    simpa using (integrable_pow_mul_exp_neg_expMeasure_one 1 h1).const_mul c4
  have hint5 : Integrable (fun e : ℝ ↦ c5 * Real.exp (-((2 * ξ) * e))) (expMeasure 1) := by
    simpa using (integrable_pow_mul_exp_neg_expMeasure_one 0 h2).const_mul c5
  have hint01 : Integrable (fun e : ℝ ↦ c0 + c1 * e) (expMeasure 1) := hint0.add hint1
  have hint012 : Integrable (fun e : ℝ ↦ c0 + c1 * e + c2 * e ^ 2) (expMeasure 1) :=
    hint01.add hint2
  have hint0123 :
      Integrable (fun e : ℝ ↦ c0 + c1 * e + c2 * e ^ 2 + c3 * Real.exp (-(ξ * e)))
        (expMeasure 1) :=
    hint012.add hint3
  have hint01234 :
      Integrable (fun e : ℝ ↦ c0 + c1 * e + c2 * e ^ 2 + c3 * Real.exp (-(ξ * e)) +
        c4 * (e * Real.exp (-(ξ * e)))) (expMeasure 1) :=
    hint0123.add hint4
  rw [integral_add hint01234 hint5, integral_add hint0123 hint4, integral_add hint012 hint3,
    integral_add hint01 hint2, integral_add hint0 hint1]
  have h0_eq : ∫ _ : ℝ, c0 ∂(expMeasure 1) = c0 := by simp
  have h1_eq : ∫ e : ℝ, c1 * e ∂(expMeasure 1) = c1 := by
    rw [integral_const_mul, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, mul_one]
  have h2_eq : ∫ e : ℝ, c2 * e ^ 2 ∂(expMeasure 1) = 2 * c2 := by
    rw [integral_const_mul, TauCeti.Probability.integral_sq_expMeasure one_pos]
    ring
  have h3_eq : ∫ e : ℝ, c3 * Real.exp (-(ξ * e)) ∂(expMeasure 1) = c3 / (1 + ξ) := by
    rw [integral_const_mul]
    have hi := integral_pow_mul_exp_neg_expMeasure_one 0 h1
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at hi
    rw [hi, mul_one_div]
  have h4_eq : ∫ e : ℝ, c4 * (e * Real.exp (-(ξ * e))) ∂(expMeasure 1) = c4 / (1 + ξ) ^ 2 := by
    rw [integral_const_mul]
    have hi := integral_pow_mul_exp_neg_expMeasure_one 1 h1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hi
    rw [hi, mul_one_div]
  have h5_eq : ∫ e : ℝ, c5 * Real.exp (-((2 * ξ) * e)) ∂(expMeasure 1) = c5 / (1 + 2 * ξ) := by
    rw [integral_const_mul]
    have hi := integral_pow_mul_exp_neg_expMeasure_one 0 h2
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at hi
    rw [hi, mul_one_div]
  rw [h0_eq, h1_eq, h2_eq, h3_eq, h4_eq, h5_eq]

private lemma gp2ScoreSigma_measurable (σ ξ : ℝ) : Measurable (gp2ScoreSigma σ ξ) := by
  refine Measurable.div ?_ ?_ <;> fun_prop

private lemma gp2ScoreXi_measurable (σ ξ : ℝ) : Measurable (gp2ScoreXi σ ξ) := by
  refine Measurable.sub ?_ ?_ <;> fun_prop

private lemma measurable_gp_map {σ ξ : ℝ} (hξ : ξ ≠ 0) :
    Measurable (TauCeti.Probability.generalizedParetoMap σ ξ) := by
  change Measurable (fun e ↦ TauCeti.Probability.generalizedParetoMap σ ξ e)
  simp_rw [TauCeti.Probability.generalizedParetoMap_of_shape_ne_zero hξ σ]
  fun_prop

/-- The `GP(σ, ξ)` scale score has mean zero under `generalizedParetoMeasure σ ξ` for `σ > 0`,
`ξ > -1/2`, `ξ ≠ 0`. -/
theorem gp2_score_sigma_integral_eq_zero {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ)
    (hξ0 : ξ ≠ 0) :
    ∫ x, gp2ScoreSigma σ ξ x ∂(TauCeti.Probability.generalizedParetoMeasure σ ξ) = 0 := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  rw [TauCeti.Probability.generalizedParetoMeasure_of_pos hσ,
    integral_map (measurable_gp_map hξ0).aemeasurable
      (gp2ScoreSigma_measurable σ ξ).aestronglyMeasurable]
  have hcongr :
      (fun e ↦ gp2ScoreSigma σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e)) =
        fun e ↦ (1 / (σ * ξ)) + (0 : ℝ) * e + (0 : ℝ) * e ^ 2 +
          (-(ξ + 1) / (σ * ξ)) * Real.exp (-(ξ * e)) +
          (0 : ℝ) * (e * Real.exp (-(ξ * e))) + (0 : ℝ) * Real.exp (-((2 * ξ) * e)) := by
    funext e
    rw [gp2ScoreSigma_map hσ hξ0]
    ring
  rw [hcongr, integral_exp_lincomb_expMeasure_one hξ]
  field_simp [hσ.ne', hξ0, h1x]
  ring

/-- The `GP(σ, ξ)` shape score has mean zero under `generalizedParetoMeasure σ ξ` for `σ > 0`,
`ξ > -1/2`, `ξ ≠ 0`. -/
theorem gp2_score_xi_integral_eq_zero {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ)
    (hξ0 : ξ ≠ 0) :
    ∫ x, gp2ScoreXi σ ξ x ∂(TauCeti.Probability.generalizedParetoMeasure σ ξ) = 0 := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  rw [TauCeti.Probability.generalizedParetoMeasure_of_pos hσ,
    integral_map (measurable_gp_map hξ0).aemeasurable
      (gp2ScoreXi_measurable σ ξ).aestronglyMeasurable]
  have hcongr :
      (fun e ↦ gp2ScoreXi σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e)) =
        fun e ↦ (-(ξ + 1) / ξ ^ 2) + (1 / ξ) * e + (0 : ℝ) * e ^ 2 +
          ((ξ + 1) / ξ ^ 2) * Real.exp (-(ξ * e)) +
          (0 : ℝ) * (e * Real.exp (-(ξ * e))) + (0 : ℝ) * Real.exp (-((2 * ξ) * e)) := by
    funext e
    rw [gp2ScoreXi_map hσ hξ0]
    field_simp [hξ0]
    ring
  rw [hcongr, integral_exp_lincomb_expMeasure_one hξ]
  field_simp [hξ0, h1x]
  ring

/-- Analytical derivation of `gp2FisherMatrix σ ξ 0 0` (`i_{σσ}`) from score-product integration
against `TauCeti.Probability.generalizedParetoMeasure σ ξ`. -/
theorem gp2_fisher_sigma_sigma {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) (hξ0 : ξ ≠ 0) :
    ∫ x, gp2ScoreSigma σ ξ x ^ 2 ∂(TauCeti.Probability.generalizedParetoMeasure σ ξ) =
      gp2FisherMatrix σ ξ 0 0 := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  rw [TauCeti.Probability.generalizedParetoMeasure_of_pos hσ,
    integral_map (measurable_gp_map hξ0).aemeasurable
      ((gp2ScoreSigma_measurable σ ξ).pow_const 2).aestronglyMeasurable]
  have hcongr :
      (fun e ↦ gp2ScoreSigma σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e) ^ 2) =
        fun e ↦ (1 / (σ ^ 2 * ξ ^ 2)) + (0 : ℝ) * e + (0 : ℝ) * e ^ 2 +
          (-(2 * (ξ + 1)) / (σ ^ 2 * ξ ^ 2)) * Real.exp (-(ξ * e)) +
          (0 : ℝ) * (e * Real.exp (-(ξ * e))) +
          ((ξ + 1) ^ 2 / (σ ^ 2 * ξ ^ 2)) * Real.exp (-((2 * ξ) * e)) := by
    funext e
    rw [gp2ScoreSigma_map hσ hξ0]
    have hexp2 : Real.exp (-(ξ * e)) ^ 2 = Real.exp (-((2 * ξ) * e)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linear_combination ((ξ + 1) ^ 2 / (σ ^ 2 * ξ ^ 2)) * hexp2
  rw [hcongr, integral_exp_lincomb_expMeasure_one hξ, gp2FisherMatrix_zero_zero]
  field_simp [hσ.ne', hξ0, h1x, h2x]
  grind

/-- Analytical derivation of `gp2FisherMatrix σ ξ 0 1` (`i_{σξ}`) from score-product integration
against `TauCeti.Probability.generalizedParetoMeasure σ ξ`. -/
theorem gp2_fisher_sigma_xi {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) (hξ0 : ξ ≠ 0) :
    ∫ x, gp2ScoreSigma σ ξ x * gp2ScoreXi σ ξ x
        ∂(TauCeti.Probability.generalizedParetoMeasure σ ξ) =
      gp2FisherMatrix σ ξ 0 1 := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  have hm_prod : Measurable (fun x : ℝ ↦ gp2ScoreSigma σ ξ x * gp2ScoreXi σ ξ x) :=
    (gp2ScoreSigma_measurable σ ξ).mul (gp2ScoreXi_measurable σ ξ)
  rw [TauCeti.Probability.generalizedParetoMeasure_of_pos hσ,
    integral_map (measurable_gp_map hξ0).aemeasurable
      hm_prod.aestronglyMeasurable]
  have hcongr :
      (fun e ↦ gp2ScoreSigma σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e) *
          gp2ScoreXi σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e)) =
        fun e ↦ (-(ξ + 1) / (σ * ξ ^ 3)) + (ξ / (σ * ξ ^ 3)) * e + (0 : ℝ) * e ^ 2 +
          ((ξ + 1) * (ξ + 2) / (σ * ξ ^ 3)) * Real.exp (-(ξ * e)) +
          (-(ξ * (ξ + 1)) / (σ * ξ ^ 3)) * (e * Real.exp (-(ξ * e))) +
          (-((ξ + 1) ^ 2) / (σ * ξ ^ 3)) * Real.exp (-((2 * ξ) * e)) := by
    funext e
    rw [gp2ScoreSigma_map hσ hξ0, gp2ScoreXi_map hσ hξ0]
    have hexp2 : Real.exp (-(ξ * e)) ^ 2 = Real.exp (-((2 * ξ) * e)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linear_combination -((ξ + 1) ^ 2 / (σ * ξ ^ 3)) * hexp2
  rw [hcongr, integral_exp_lincomb_expMeasure_one hξ, gp2FisherMatrix_zero_one]
  field_simp [hσ.ne', hξ0, h1x, h2x]
  grind

/-- Analytical derivation of `gp2FisherMatrix σ ξ 1 1` (`i_{ξξ}`) from score-product integration
against `TauCeti.Probability.generalizedParetoMeasure σ ξ`. -/
theorem gp2_fisher_xi_xi {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) (hξ0 : ξ ≠ 0) :
    ∫ x, gp2ScoreXi σ ξ x ^ 2 ∂(TauCeti.Probability.generalizedParetoMeasure σ ξ) =
      gp2FisherMatrix σ ξ 1 1 := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  rw [TauCeti.Probability.generalizedParetoMeasure_of_pos hσ,
    integral_map (measurable_gp_map hξ0).aemeasurable
      ((gp2ScoreXi_measurable σ ξ).pow_const 2).aestronglyMeasurable]
  have hcongr :
      (fun e ↦ gp2ScoreXi σ ξ (TauCeti.Probability.generalizedParetoMap σ ξ e) ^ 2) =
        fun e ↦ ((ξ + 1) ^ 2 / ξ ^ 4) + (-(2 * ξ * (ξ + 1)) / ξ ^ 4) * e +
          (ξ ^ 2 / ξ ^ 4) * e ^ 2 + (-(2 * (ξ + 1) ^ 2) / ξ ^ 4) * Real.exp (-(ξ * e)) +
          ((2 * ξ * (ξ + 1)) / ξ ^ 4) * (e * Real.exp (-(ξ * e))) +
          ((ξ + 1) ^ 2 / ξ ^ 4) * Real.exp (-((2 * ξ) * e)) := by
    funext e
    rw [gp2ScoreXi_map hσ hξ0]
    have hexp2 : Real.exp (-(ξ * e)) ^ 2 = Real.exp (-((2 * ξ) * e)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linear_combination ((ξ + 1) ^ 2 / ξ ^ 4) * hexp2
  rw [hcongr, integral_exp_lincomb_expMeasure_one hξ, gp2FisherMatrix_one_one]
  field_simp [hξ0, h1x, h2x]
  grind

/-! ### Remark 3.1: Orthogonal Reparametrisations for `GP(σ, ξ)` and `GP(μ, σ, ξ)` -/

private lemma gp2_swap_congr (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    (!![a, b; 1, 0])ᵀ * A * !![a, b; 1, 0] =
      (reparamJacobian ![a] !![b])ᵀ * A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) *
        reparamJacobian ![a] !![b] := by
  let J := reparamJacobian ![a] !![b]
  have h00 : J 0 0 = 1 := reparamJacobian_zero_zero _ _
  have h01 : J 0 1 = 0 := reparamJacobian_zero_succ _ _ 0
  have h10 : J 1 0 = a := reparamJacobian_succ_zero _ _ 0
  have h11 : J 1 1 = b := reparamJacobian_succ_succ _ _ 0 0
  change _ = Jᵀ * A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) * J
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h00, h01, h10, h11, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
    (repeat rw [Fin.sum_univ_two]) <;>
    simp only [Fin.isValue, h00, h01, h10, h11, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
    ring

/-- Cox–Reid PDE equivalence for the two-parameter `GP(σ, ξ)` distribution with transformed
scale `σ̃(ν, ξ)` and interest parameter `ξ > -1/2`. -/
theorem gp2_reparam_scale_pde_iff {σ ξ dσ_dξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) :
    gp2FisherMatrix σ ξ 0 0 * dσ_dξ = -gp2FisherMatrix σ ξ 0 1 ↔ dσ_dξ = -σ / (1 + ξ) := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  simp only [gp2FisherMatrix_zero_zero, gp2FisherMatrix_zero_one]
  constructor
  · intro h
    have hmul := congrArg (· * (σ ^ 2 * (1 + 2 * ξ))) h
    field_simp [hσ.ne', h1x, h2x] at hmul ⊢
    linarith
  · intro h
    rw [h]
    field_simp [hσ.ne', h1x, h2x]

/-- Orthogonality of the two-parameter GP reparametrisation `(ξ, ν) ↦ (C₃(ν)/(ξ + 1), ξ)`
(Remark 3.1): in `(ξ, ν)` coordinates the transformed Fisher matrix satisfies
`IsCoxReidOrthogonalMatrix`. -/
theorem gp2_reparam_scale_orthogonal (C₃ : ℝ → ℝ) {ν ξ dC₃ : ℝ}
    (hξ : -1 / 2 < ξ) (hσ : 0 < C₃ ν / (ξ + 1))
    (hC₃ : HasDerivAt C₃ dC₃ ν) (hdC₃ : dC₃ ≠ 0) :
    let tilde_σ : ℝ → ℝ → ℝ := fun n z ↦ C₃ n / (z + 1)
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      !![deriv (fun z ↦ tilde_σ ν z) ξ, deriv (fun n ↦ tilde_σ n ξ) ν; 1, 0]
    IsCoxReidOrthogonalMatrix (Kᵀ * gp2FisherMatrix (tilde_σ ν ξ) ξ * K) := by
  intro tilde_σ K
  have h1x : ξ + 1 ≠ 0 := by linarith
  have hdz : HasDerivAt (fun z ↦ tilde_σ ν z) (-(C₃ ν / (ξ + 1)) / (1 + ξ)) ξ := by
    have hinv := ((hasDerivAt_id ξ).add_const 1).inv h1x
    convert hinv.const_mul (C₃ ν) using 1
    · funext z
      simp [tilde_σ, div_eq_mul_inv]
    · simp only [id_eq]
      field_simp [h1x]
      grind
  have hdn : HasDerivAt (fun n ↦ tilde_σ n ξ) (dC₃ / (ξ + 1)) ν := hC₃.div_const (ξ + 1)
  have hd_xi : deriv (fun z ↦ tilde_σ ν z) ξ = -(tilde_σ ν ξ) / (1 + ξ) := hdz.deriv
  have hd_nu : deriv (fun n ↦ tilde_σ n ξ) ν = dC₃ / (ξ + 1) := hdn.deriv
  have hdet : (!![deriv (fun n ↦ tilde_σ n ξ) ν] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := by
    simp only [Matrix.of_apply, Matrix.cons_val_fin_one, hd_nu]
    exact div_ne_zero hdC₃ h1x
  dsimp only [K]
  rw [gp2_swap_congr, coxReid_pde_one_iff _ _ _ hdet]
  simp only [Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, gp2FisherMatrix_one_zero]
  exact (gp2_reparam_scale_pde_iff hσ hξ).mpr hd_xi

/-- Chavez–Demoulin & Davison orthogonal parametrisation `(ξ, ν) ↦ (ν/(ξ + 1), ξ)`
(`C₃(ν) = ν`). -/
theorem gp2_reparam_scale_orthogonal_chavez_davison {ν ξ : ℝ}
    (hξ : -1 / 2 < ξ) (hσ : 0 < ν / (ξ + 1)) :
    let tilde_σ : ℝ → ℝ → ℝ := fun n z ↦ n / (z + 1)
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      !![deriv (fun z ↦ tilde_σ ν z) ξ, deriv (fun n ↦ tilde_σ n ξ) ν; 1, 0]
    IsCoxReidOrthogonalMatrix (Kᵀ * gp2FisherMatrix (tilde_σ ν ξ) ξ * K) :=
  gp2_reparam_scale_orthogonal id hξ hσ (hasDerivAt_id ν) one_ne_zero

/-- Uniqueness of the orthogonal scale reparametrisation for `GP(σ, ξ)` on `(-1/2, ∞)`: any
positive differentiable solution `σ̃` of the Cox–Reid PDE has the form `C₃ / (ξ + 1)`. -/
theorem gp2_reparam_scale_unique {tilde_σ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ tilde_σ (Ioi (-1 / 2 : ℝ)))
    (hpos : ∀ ξ > -1 / 2, 0 < tilde_σ ξ)
    (hpde : ∀ ξ > -1 / 2,
      gp2FisherMatrix (tilde_σ ξ) ξ 0 0 * deriv tilde_σ ξ =
        -gp2FisherMatrix (tilde_σ ξ) ξ 0 1) :
    ∃ C₃ : ℝ, ∀ ξ > -1 / 2, tilde_σ ξ = C₃ / (ξ + 1) := by
  let g : ℝ → ℝ := fun ξ ↦ (ξ + 1) * tilde_σ ξ
  have hg_diff : DifferentiableOn ℝ g (Ioi (-1 / 2 : ℝ)) :=
    ((differentiableOn_id.add (differentiableOn_const 1)).mul hdiff)
  have hg_deriv : (Ioi (-1 / 2 : ℝ)).EqOn (deriv g) 0 := by
    intro ξ hξ
    have hξ' : -1 / 2 < ξ := mem_Ioi.mp hξ
    have h1x : 1 + ξ ≠ 0 := by linarith
    have hd_σ : HasDerivAt tilde_σ (deriv tilde_σ ξ) ξ :=
      ((hdiff ξ hξ).differentiableAt (isOpen_Ioi.mem_nhds hξ)).hasDerivAt
    have hd_g : HasDerivAt g (1 * tilde_σ ξ + (ξ + 1) * deriv tilde_σ ξ) ξ :=
      ((hasDerivAt_id ξ).add_const 1).mul hd_σ
    have hode : deriv tilde_σ ξ = -tilde_σ ξ / (1 + ξ) :=
      (gp2_reparam_scale_pde_iff (hpos ξ hξ') hξ').mp (hpde ξ hξ')
    rw [hd_g.deriv, hode, Pi.zero_apply]
    field_simp [h1x]
    ring
  obtain ⟨C₃, hC₃⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff hg_deriv
  refine ⟨C₃, fun ξ hξ ↦ ?_⟩
  have h1x : ξ + 1 ≠ 0 := by linarith
  have heq : (ξ + 1) * tilde_σ ξ = C₃ := hC₃ ξ hξ
  exact eq_div_of_mul_eq h1x (by linarith)

/-- Cox–Reid PDE equivalence for the two-parameter `GP(σ, ξ)` distribution with transformed
shape `ξ̃(σ, ζ)` and interest parameter `σ > 0`. -/
theorem gp2_reparam_shape_pde_iff {σ ξ dξ_dσ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) :
    gp2FisherMatrix σ ξ 1 1 * dξ_dσ = -gp2FisherMatrix σ ξ 0 1 ↔ dξ_dσ = -1 / (2 * σ) := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  simp only [gp2FisherMatrix_one_one, gp2FisherMatrix_zero_one]
  constructor
  · intro h
    have hmul := congrArg (· * ((1 + ξ) * (1 + 2 * ξ))) h
    field_simp [hσ.ne', h1x, h2x] at hmul ⊢
    linarith
  · intro h
    rw [h]
    field_simp [hσ.ne', h1x, h2x]

/-- Orthogonality of the two-parameter GP reparametrisation `(σ, ζ) ↦ (σ, C₄(ζ) - log σ / 2)`
(Remark 3.1). -/
theorem gp2_reparam_shape_orthogonal (C₄ : ℝ → ℝ) {σ ζ dC₄ : ℝ}
    (hσ : 0 < σ) (hξ : -1 / 2 < C₄ ζ - Real.log σ / 2)
    (hC₄ : HasDerivAt C₄ dC₄ ζ) (hdC₄ : dC₄ ≠ 0) :
    let tilde_ξ : ℝ → ℝ → ℝ := fun s z ↦ C₄ z - Real.log s / 2
    let J := reparamJacobian
      ![deriv (fun s ↦ tilde_ξ s ζ) σ] !![deriv (fun z ↦ tilde_ξ σ z) ζ]
    IsCoxReidOrthogonalMatrix (Jᵀ * gp2FisherMatrix σ (tilde_ξ σ ζ) * J) := by
  intro tilde_ξ J
  have hds : HasDerivAt (fun s ↦ tilde_ξ s ζ) (-1 / (2 * σ)) σ := by
    have hlog := ((Real.hasDerivAt_log hσ.ne').div_const 2).const_sub (C₄ ζ)
    convert hlog using 1
    field_simp [hσ.ne']
  have hdz : HasDerivAt (fun z ↦ tilde_ξ σ z) dC₄ ζ := hC₄.sub_const (Real.log σ / 2)
  have hd_s : deriv (fun s ↦ tilde_ξ s ζ) σ = -1 / (2 * σ) := hds.deriv
  have hd_z : deriv (fun z ↦ tilde_ξ σ z) ζ = dC₄ := hdz.deriv
  have hdet : (!![deriv (fun z ↦ tilde_ξ σ z) ζ] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := by
    simpa [hd_z] using hdC₄
  rw [coxReid_pde_one_iff _ _ _ hdet]
  exact (gp2_reparam_shape_pde_iff hσ hξ).mpr hd_s

/-- Standard orthogonal shape reparametrisation `(σ, ζ) ↦ (σ, ζ - log σ / 2)` (`C₄(ζ) = ζ`). -/
theorem gp2_reparam_shape_orthogonal_std {σ ζ : ℝ}
    (hσ : 0 < σ) (hξ : -1 / 2 < ζ - Real.log σ / 2) :
    let tilde_ξ : ℝ → ℝ → ℝ := fun s z ↦ z - Real.log s / 2
    let J := reparamJacobian
      ![deriv (fun s ↦ tilde_ξ s ζ) σ] !![deriv (fun z ↦ tilde_ξ σ z) ζ]
    IsCoxReidOrthogonalMatrix (Jᵀ * gp2FisherMatrix σ (tilde_ξ σ ζ) * J) :=
  gp2_reparam_shape_orthogonal id hσ hξ (hasDerivAt_id ζ) one_ne_zero

/-- Uniqueness of the orthogonal shape reparametrisation for `GP(σ, ξ)` on `(0, ∞)`: any
differentiable solution `ξ̃` with `ξ̃(σ) > -1/2` has the form `C₄ - log σ / 2`. -/
theorem gp2_reparam_shape_unique {tilde_ξ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ tilde_ξ (Ioi (0 : ℝ)))
    (hξ : ∀ σ > 0, -1 / 2 < tilde_ξ σ)
    (hpde : ∀ σ > 0,
      gp2FisherMatrix σ (tilde_ξ σ) 1 1 * deriv tilde_ξ σ =
        -gp2FisherMatrix σ (tilde_ξ σ) 0 1) :
    ∃ C₄ : ℝ, ∀ σ > 0, tilde_ξ σ = C₄ - Real.log σ / 2 := by
  let g : ℝ → ℝ := fun σ ↦ tilde_ξ σ + Real.log σ / 2
  have hg_diff : DifferentiableOn ℝ g (Ioi (0 : ℝ)) :=
    hdiff.add ((Real.differentiableOn_log.mono (fun _ h ↦ (mem_Ioi.mp h).ne')).div_const 2)
  have hg_deriv : (Ioi (0 : ℝ)).EqOn (deriv g) 0 := by
    intro σ hσ
    have hσ' : 0 < σ := mem_Ioi.mp hσ
    have hd_ξ : HasDerivAt tilde_ξ (deriv tilde_ξ σ) σ :=
      ((hdiff σ hσ).differentiableAt (isOpen_Ioi.mem_nhds hσ)).hasDerivAt
    have hd_g : HasDerivAt g (deriv tilde_ξ σ + σ⁻¹ / 2) σ :=
      hd_ξ.add ((Real.hasDerivAt_log hσ'.ne').div_const 2)
    have hode : deriv tilde_ξ σ = -1 / (2 * σ) :=
      (gp2_reparam_shape_pde_iff hσ' (hξ σ hσ')).mp (hpde σ hσ')
    rw [hd_g.deriv, hode, Pi.zero_apply]
    field_simp [hσ'.ne']
    ring
  obtain ⟨C₄, hC₄⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff hg_deriv
  refine ⟨C₄, fun σ hσ ↦ ?_⟩
  have heq : tilde_ξ σ + Real.log σ / 2 = C₄ := hC₄ σ hσ
  linarith

private def permSwap3 : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma permSwap3_matrix_congr (A : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    let K : Matrix (Fin 3) (Fin 3) ℝ := !![a, D 0 0, D 0 1; b, D 1 0, D 1 1; 1, 0, 0]
    Kᵀ * A * K =
      (reparamJacobian ![a, b] D)ᵀ * A.submatrix permSwap3 permSwap3 *
        reparamJacobian ![a, b] D := by
  have hK : !![a, D 0 0, D 0 1; b, D 1 0, D 1 1; 1, 0, 0] =
      (reparamJacobian ![a, b] D).submatrix permSwap3.symm id := by
    rw [reparamJacobian_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [permSwap3]
    all_goals rfl
  dsimp only
  rw [hK, Matrix.transpose_submatrix]
  have h1 : (reparamJacobian ![a, b] D)ᵀ.submatrix id permSwap3.symm * A =
      ((reparamJacobian ![a, b] D)ᵀ * A.submatrix permSwap3 id).submatrix id id := by
    rw [Matrix.submatrix_mul (reparamJacobian ![a, b] D)ᵀ (A.submatrix permSwap3 id)
      id permSwap3.symm id permSwap3.symm.bijective]
    congr 1
    ext i j
    simp
  rw [h1, Matrix.submatrix_id_id]
  have h2 : ((reparamJacobian ![a, b] D)ᵀ * A.submatrix permSwap3 id) *
      (reparamJacobian ![a, b] D).submatrix permSwap3.symm id =
      ((reparamJacobian ![a, b] D)ᵀ * A.submatrix permSwap3 permSwap3 *
        reparamJacobian ![a, b] D).submatrix id id := by
    rw [Matrix.submatrix_mul _ (reparamJacobian ![a, b] D)
      id permSwap3.symm id permSwap3.symm.bijective]
    congr 1
    ext i j
    simp [Matrix.mul_apply]
  rw [h2, Matrix.submatrix_id_id]

/-- Exact `2 × 2` nuisance minor determinant `i_{μσ}^2 - i_{σσ} i_{μμ}` of `gp3FisherMatrix`. -/
theorem gp3_mu_sigma_det (μ : ℝ) {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) :
    gp3FisherMatrix μ σ ξ 0 1 ^ 2 -
        gp3FisherMatrix μ σ ξ 1 1 * gp3FisherMatrix μ σ ξ 0 0 =
      -1 / (σ ^ 4 * (1 + 2 * ξ)) := by
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  simp only [gp3FisherMatrix_zero_one, gp3FisherMatrix_one_one, gp3FisherMatrix_zero_zero]
  field_simp [hσ.ne', h2x]
  grind

/-- Non-vanishing of the `2 × 2` nuisance minor determinant of `gp3FisherMatrix` for `σ > 0`
and `ξ > -1/2`. -/
theorem gp3_mu_sigma_det_ne_zero (μ : ℝ) {σ ξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) :
    gp3FisherMatrix μ σ ξ 0 1 ^ 2 -
      gp3FisherMatrix μ σ ξ 1 1 * gp3FisherMatrix μ σ ξ 0 0 ≠ 0 := by
  rw [gp3_mu_sigma_det μ hσ hξ]
  have hden : σ ^ 4 * (1 + 2 * ξ) ≠ 0 := mul_ne_zero (pow_ne_zero 4 hσ.ne') (by linarith)
  exact div_ne_zero (by norm_num) hden

/-- Equivalence for the coupled three-parameter GP Cox–Reid PDE system (`rem:GPD`, lines
638–650): the unique solution for `(∂_ξ μ̃, ∂_ξ σ̃)` is `(0, -σ / (1 + ξ))`. -/
theorem gp3_reparam_pde_iff (μ : ℝ) {σ ξ dμ_dξ dσ_dξ : ℝ} (hσ : 0 < σ) (hξ : -1 / 2 < ξ) :
    (gp3FisherMatrix μ σ ξ 0 0 * dμ_dξ + gp3FisherMatrix μ σ ξ 0 1 * dσ_dξ =
        -gp3FisherMatrix μ σ ξ 0 2 ∧
      gp3FisherMatrix μ σ ξ 0 1 * dμ_dξ + gp3FisherMatrix μ σ ξ 1 1 * dσ_dξ =
        -gp3FisherMatrix μ σ ξ 1 2) ↔
      (dσ_dξ = -σ / (1 + ξ) ∧ dμ_dξ = 0) := by
  have h1x : 1 + ξ ≠ 0 := by linarith
  have h2x : 1 + 2 * ξ ≠ 0 := by linarith
  let I_star := (gp3FisherMatrix μ σ ξ).submatrix permSwap3 permSwap3
  have hdet : I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1 ≠ 0 := by
    simpa [I_star, permSwap3] using gp3_mu_sigma_det_ne_zero μ hσ hξ
  have hcramer := coxReid_pde_two_cramer_iff I_star dμ_dξ dσ_dξ hdet
  have hiff :
      (gp3FisherMatrix μ σ ξ 0 0 * dμ_dξ + gp3FisherMatrix μ σ ξ 0 1 * dσ_dξ =
          -gp3FisherMatrix μ σ ξ 0 2 ∧
        gp3FisherMatrix μ σ ξ 0 1 * dμ_dξ + gp3FisherMatrix μ σ ξ 1 1 * dσ_dξ =
          -gp3FisherMatrix μ σ ξ 1 2) ↔
        (I_star 1 1 * dμ_dξ + I_star 1 2 * dσ_dξ = -I_star 0 1 ∧
          I_star 1 2 * dμ_dξ + I_star 2 2 * dσ_dξ = -I_star 0 2) := by
    simp [I_star, permSwap3]
  rw [hiff, hcramer]
  have hΔ : I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1 = -1 / (σ ^ 4 * (1 + 2 * ξ)) := by
    simpa [I_star, permSwap3] using gp3_mu_sigma_det μ hσ hξ
  have hnum1 : I_star 0 2 * I_star 1 1 - I_star 0 1 * I_star 1 2 =
      1 / (σ ^ 3 * (1 + ξ) * (1 + 2 * ξ)) := by
    simp only [I_star, Matrix.submatrix_apply, permSwap3, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      gp3FisherMatrix_two_one, gp3FisherMatrix_zero_zero, gp3FisherMatrix_two_zero,
      gp3FisherMatrix_zero_one]
    field_simp [hσ.ne', h1x, h2x]
    grind
  have hnum2 : I_star 0 1 * I_star 2 2 - I_star 0 2 * I_star 1 2 = 0 := by
    simp only [I_star, Matrix.submatrix_apply, permSwap3, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      gp3FisherMatrix_two_zero, gp3FisherMatrix_one_one, gp3FisherMatrix_two_one,
      gp3FisherMatrix_zero_one]
    field_simp [hσ.ne', h1x, h2x]
    ring
  rw [hΔ, hnum1, hnum2]
  have hΔ0 : (-1 / (σ ^ 4 * (1 + 2 * ξ))) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 4 hσ.ne') h2x)
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨?_, (mul_eq_zero.mp hm).resolve_left hΔ0⟩
    have hmul := congrArg (· * (-(σ ^ 4 * (1 + 2 * ξ)))) hs
    field_simp [hσ.ne', h1x, h2x] at hmul ⊢
    linarith
  · rintro ⟨hs, hm⟩
    rw [hs, hm]
    refine ⟨?_, mul_zero _⟩
    field_simp [hσ.ne', h1x, h2x]

/-- Orthogonality of the three-parameter GP reparametrisation
`(μ, ν, ξ) ↦ (C₆(μ, ν), C₅(μ, ν) / (ξ + 1), ξ)` (Remark 3.1): the nuisance Jacobian in `(μ, ν)`
is invertible and the transformed `3 × 3` Fisher matrix satisfies `IsCoxReidOrthogonalMatrix`. -/
theorem gp3_reparam_orthogonal (C₅ C₆ : ℝ → ℝ → ℝ) {μ ν ξ : ℝ}
    (hξ : -1 / 2 < ξ) (hσ : 0 < C₅ μ ν / (ξ + 1))
    (hC₅_mu : DifferentiableAt ℝ (fun m ↦ C₅ m ν) μ)
    (hC₅_nu : DifferentiableAt ℝ (fun n ↦ C₅ μ n) ν)
    (hdetC : (!![deriv (fun m ↦ C₆ m ν) μ, deriv (fun n ↦ C₆ μ n) ν;
        deriv (fun m ↦ C₅ m ν) μ, deriv (fun n ↦ C₅ μ n) ν]).det ≠ 0) :
    let tilde_μ : ℝ → ℝ → ℝ → ℝ := fun m n _ ↦ C₆ m n
    let tilde_σ : ℝ → ℝ → ℝ → ℝ := fun m n z ↦ C₅ m n / (z + 1)
    let d_munu : Matrix (Fin 2) (Fin 2) ℝ :=
      !![deriv (fun m ↦ tilde_μ m ν ξ) μ, deriv (fun n ↦ tilde_μ μ n ξ) ν;
         deriv (fun m ↦ tilde_σ m ν ξ) μ, deriv (fun n ↦ tilde_σ μ n ξ) ν]
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      !![deriv (fun z ↦ tilde_μ μ ν z) ξ, d_munu 0 0, d_munu 0 1;
         deriv (fun z ↦ tilde_σ μ ν z) ξ, d_munu 1 0, d_munu 1 1;
         1, 0, 0]
    IsUnit d_munu.det ∧
      IsCoxReidOrthogonalMatrix
        (Kᵀ * gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ * K) := by
  intro tilde_μ tilde_σ d_munu K
  have h1x : ξ + 1 ≠ 0 := by linarith
  have hdm : deriv (fun z ↦ tilde_μ μ ν z) ξ = 0 := (hasDerivAt_const ξ (C₆ μ ν)).deriv
  have hds : deriv (fun z ↦ tilde_σ μ ν z) ξ = -(tilde_σ μ ν ξ) / (1 + ξ) := by
    have hinv := ((hasDerivAt_id ξ).add_const 1).inv h1x
    have hder : HasDerivAt (fun z ↦ tilde_σ μ ν z) (-(C₅ μ ν / (ξ + 1)) / (1 + ξ)) ξ := by
      convert hinv.const_mul (C₅ μ ν) using 1
      · funext z
        simp [tilde_σ, div_eq_mul_inv]
      · simp only [id_eq]
        field_simp [h1x]
        grind
    exact hder.deriv
  have hd5m : deriv (fun m ↦ tilde_σ m ν ξ) μ = deriv (fun m ↦ C₅ m ν) μ / (ξ + 1) :=
    (hC₅_mu.hasDerivAt.div_const (ξ + 1)).deriv
  have hd5n : deriv (fun n ↦ tilde_σ μ n ξ) ν = deriv (fun n ↦ C₅ μ n) ν / (ξ + 1) :=
    (hC₅_nu.hasDerivAt.div_const (ξ + 1)).deriv
  have hdet_eq : d_munu.det =
      (!![deriv (fun m ↦ C₆ m ν) μ, deriv (fun n ↦ C₆ μ n) ν;
          deriv (fun m ↦ C₅ m ν) μ, deriv (fun n ↦ C₅ μ n) ν]).det / (ξ + 1) := by
    simp only [d_munu, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hd5m, hd5n]
    change deriv (fun m ↦ C₆ m ν) μ * (deriv (fun n ↦ C₅ μ n) ν / (ξ + 1)) -
        deriv (fun n ↦ C₆ μ n) ν * (deriv (fun m ↦ C₅ m ν) μ / (ξ + 1)) = _
    ring
  have hunit : IsUnit d_munu.det := by
    rw [hdet_eq]
    exact (div_ne_zero hdetC h1x).isUnit
  refine ⟨hunit, ?_⟩
  let I_star :=
    (gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ).submatrix permSwap3 permSwap3
  have hsymm : I_star.IsSymm := by
    ext i j
    have hs := (gp3FisherMatrix_isSymm (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ).apply
      (permSwap3 i) (permSwap3 j)
    simpa [I_star] using hs
  dsimp only [K]
  rw [permSwap3_matrix_congr, coxReid_pde_two_iff_of_isSymm I_star hsymm _ _ hunit]
  have hpde := (gp3_reparam_pde_iff (tilde_μ μ ν ξ) hσ hξ).mpr ⟨hds, hdm⟩
  have hsub : ∀ i j : Fin 3, I_star i j =
      gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ (permSwap3 i) (permSwap3 j) :=
    fun _ _ ↦ rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsub, permSwap3, Equiv.coe_fn_mk]
  change (gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ 0 0 *
          deriv (fun z ↦ tilde_μ μ ν z) ξ +
        gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ 0 1 *
          deriv (fun z ↦ tilde_σ μ ν z) ξ =
      -gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ 0 2 ∧
    gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ 0 1 *
          deriv (fun z ↦ tilde_μ μ ν z) ξ +
        gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ 1 1 *
          deriv (fun z ↦ tilde_σ μ ν z) ξ =
      -gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ 1 2)
  exact hpde

/-- Standard three-parameter GP orthogonal reparametrisation `(μ, ν, ξ) ↦ (μ, ν / (ξ + 1), ξ)`
(`C₆(μ, ν) = μ`, `C₅(μ, ν) = ν`), establishing zero Fisher cross-information between `ξ` and `μ`
and between `ξ` and `ν`. -/
theorem gp3_reparam_orthogonal_std {μ ν ξ : ℝ}
    (hξ : -1 / 2 < ξ) (hσ : 0 < ν / (ξ + 1)) :
    let tilde_μ : ℝ → ℝ → ℝ → ℝ := fun m _ _ ↦ m
    let tilde_σ : ℝ → ℝ → ℝ → ℝ := fun _ n z ↦ n / (z + 1)
    let d_munu : Matrix (Fin 2) (Fin 2) ℝ :=
      !![deriv (fun m ↦ tilde_μ m ν ξ) μ, deriv (fun n ↦ tilde_μ μ n ξ) ν;
         deriv (fun m ↦ tilde_σ m ν ξ) μ, deriv (fun n ↦ tilde_σ μ n ξ) ν]
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      !![deriv (fun z ↦ tilde_μ μ ν z) ξ, d_munu 0 0, d_munu 0 1;
         deriv (fun z ↦ tilde_σ μ ν z) ξ, d_munu 1 0, d_munu 1 1;
         1, 0, 0]
    IsUnit d_munu.det ∧
      IsCoxReidOrthogonalMatrix
        (Kᵀ * gp3FisherMatrix (tilde_μ μ ν ξ) (tilde_σ μ ν ξ) ξ * K) := by
  have hdetC : (!![deriv (fun m : ℝ ↦ m) μ, deriv (fun _ : ℝ ↦ μ) ν;
      deriv (fun _ : ℝ ↦ ν) μ, deriv (fun n : ℝ ↦ n) ν]).det ≠ 0 := by
    simp
  exact gp3_reparam_orthogonal (fun _ n ↦ n) (fun m _ ↦ m) hξ hσ
    (differentiableAt_const ν) differentiableAt_id hdetC

/-- Uniqueness of the three-parameter GP orthogonal reparametrisation along `ξ ∈ (-1/2, ∞)`:
any differentiable solution `(μ̃, σ̃)` with `σ̃ > 0` has `μ̃(ξ) = C₆` constant and
`σ̃(ξ) = C₅ / (ξ + 1)`. -/
theorem gp3_reparam_unique {tilde_μ tilde_σ : ℝ → ℝ}
    (hdiff_mu : DifferentiableOn ℝ tilde_μ (Ioi (-1 / 2 : ℝ)))
    (hdiff_sigma : DifferentiableOn ℝ tilde_σ (Ioi (-1 / 2 : ℝ)))
    (hpos : ∀ ξ > -1 / 2, 0 < tilde_σ ξ)
    (hpde : ∀ ξ > -1 / 2,
      gp3FisherMatrix (tilde_μ ξ) (tilde_σ ξ) ξ 0 0 * deriv tilde_μ ξ +
          gp3FisherMatrix (tilde_μ ξ) (tilde_σ ξ) ξ 0 1 * deriv tilde_σ ξ =
        -gp3FisherMatrix (tilde_μ ξ) (tilde_σ ξ) ξ 0 2 ∧
      gp3FisherMatrix (tilde_μ ξ) (tilde_σ ξ) ξ 0 1 * deriv tilde_μ ξ +
          gp3FisherMatrix (tilde_μ ξ) (tilde_σ ξ) ξ 1 1 * deriv tilde_σ ξ =
        -gp3FisherMatrix (tilde_μ ξ) (tilde_σ ξ) ξ 1 2) :
    (∃ C₆ : ℝ, ∀ ξ > -1 / 2, tilde_μ ξ = C₆) ∧
      (∃ C₅ : ℝ, ∀ ξ > -1 / 2, tilde_σ ξ = C₅ / (ξ + 1)) := by
  have hmu_deriv : (Ioi (-1 / 2 : ℝ)).EqOn (deriv tilde_μ) 0 := fun ξ hξ ↦
    ((gp3_reparam_pde_iff (tilde_μ ξ) (hpos ξ hξ) hξ).mp (hpde ξ hξ)).2
  have hsigma_pde : ∀ ξ > -1 / 2,
      gp2FisherMatrix (tilde_σ ξ) ξ 0 0 * deriv tilde_σ ξ =
        -gp2FisherMatrix (tilde_σ ξ) ξ 0 1 := fun ξ hξ ↦ by
    have hσ_eq := ((gp3_reparam_pde_iff (tilde_μ ξ) (hpos ξ hξ) hξ).mp (hpde ξ hξ)).1
    exact (gp2_reparam_scale_pde_iff (hpos ξ hξ) hξ).mpr hσ_eq
  exact ⟨isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff_mu hmu_deriv,
    gp2_reparam_scale_unique hdiff_sigma hpos hsigma_pde⟩

/-! ### Three-Parameter GEV Fisher Matrix (Appendix A.1) and Remark 3.2 (`rem:3-GEV`) -/

/-- Auxiliary function `p(ξ) = (1 + ξ)^2 Γ(1 + 2ξ)` in the three-parameter GEV Fisher
information matrix (Appendix A.1). -/
noncomputable def gevAuxP (ξ : ℝ) : ℝ :=
  (1 + ξ) ^ 2 * Real.Gamma (1 + 2 * ξ)

/-- Definitional unfolding of `gevAuxP`. -/
theorem gevAuxP_def (ξ : ℝ) : gevAuxP ξ = (1 + ξ) ^ 2 * Real.Gamma (1 + 2 * ξ) := by
  rfl

/-- Auxiliary function `q(ξ) = Γ(2 + ξ) (ψ(1 + ξ) + ξ⁻¹ + 1)` in the three-parameter GEV Fisher
information matrix (Appendix A.1). -/
noncomputable def gevAuxQ (ξ : ℝ) : ℝ :=
  Real.Gamma (2 + ξ) * (Real.digamma (1 + ξ) + ξ⁻¹ + 1)

/-- Definitional unfolding of `gevAuxQ`. -/
theorem gevAuxQ_def (ξ : ℝ) :
    gevAuxQ ξ = Real.Gamma (2 + ξ) * (Real.digamma (1 + ξ) + ξ⁻¹ + 1) := by
  rfl

/-- Fisher information matrix of the three-parameter Generalised Extreme-Value distribution
`GEV(μ, σ, ξ)` in coordinates `(0 = μ, 1 = σ, 2 = ξ)` (Prescott and Walden 1980, Appendix A.1). -/
noncomputable def gevFisherMatrix (σ ξ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![gevAuxP ξ / σ ^ 2,
     -(1 / (σ ^ 2 * ξ)) * (gevAuxP ξ - Real.Gamma (2 + ξ)),
     -(1 / (σ * ξ)) * (gevAuxQ ξ - gevAuxP ξ / ξ);
     -(1 / (σ ^ 2 * ξ)) * (gevAuxP ξ - Real.Gamma (2 + ξ)),
     (1 / (σ ^ 2 * ξ ^ 2)) * (1 - 2 * Real.Gamma (2 + ξ) + gevAuxP ξ),
     -(1 / (σ * ξ ^ 2)) * (1 - Real.eulerMascheroniConstant +
       (1 - Real.Gamma (2 + ξ)) / ξ - gevAuxQ ξ + gevAuxP ξ / ξ);
     -(1 / (σ * ξ)) * (gevAuxQ ξ - gevAuxP ξ / ξ),
     -(1 / (σ * ξ ^ 2)) * (1 - Real.eulerMascheroniConstant +
       (1 - Real.Gamma (2 + ξ)) / ξ - gevAuxQ ξ + gevAuxP ξ / ξ),
     (1 / ξ ^ 2) * (Real.pi ^ 2 / 6 + (1 - Real.eulerMascheroniConstant + 1 / ξ) ^ 2 -
       2 * gevAuxQ ξ / ξ + gevAuxP ξ / ξ ^ 2)]

/-- Definitional unfolding of `gevFisherMatrix`. -/
theorem gevFisherMatrix_def (σ ξ : ℝ) :
    gevFisherMatrix σ ξ =
      !![gevAuxP ξ / σ ^ 2,
         -(1 / (σ ^ 2 * ξ)) * (gevAuxP ξ - Real.Gamma (2 + ξ)),
         -(1 / (σ * ξ)) * (gevAuxQ ξ - gevAuxP ξ / ξ);
         -(1 / (σ ^ 2 * ξ)) * (gevAuxP ξ - Real.Gamma (2 + ξ)),
         (1 / (σ ^ 2 * ξ ^ 2)) * (1 - 2 * Real.Gamma (2 + ξ) + gevAuxP ξ),
         -(1 / (σ * ξ ^ 2)) * (1 - Real.eulerMascheroniConstant +
           (1 - Real.Gamma (2 + ξ)) / ξ - gevAuxQ ξ + gevAuxP ξ / ξ);
         -(1 / (σ * ξ)) * (gevAuxQ ξ - gevAuxP ξ / ξ),
         -(1 / (σ * ξ ^ 2)) * (1 - Real.eulerMascheroniConstant +
           (1 - Real.Gamma (2 + ξ)) / ξ - gevAuxQ ξ + gevAuxP ξ / ξ),
         (1 / ξ ^ 2) * (Real.pi ^ 2 / 6 + (1 - Real.eulerMascheroniConstant + 1 / ξ) ^ 2 -
           2 * gevAuxQ ξ / ξ + gevAuxP ξ / ξ ^ 2)] := by
  rfl

/-- `(0, 0)` entry (`i_{μμ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_zero_zero (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 0 0 = gevAuxP ξ / σ ^ 2 := by
  rfl

/-- `(0, 1)` entry (`i_{μσ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_zero_one (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 0 1 = -(1 / (σ ^ 2 * ξ)) * (gevAuxP ξ - Real.Gamma (2 + ξ)) := by
  rfl

/-- `(0, 2)` entry (`i_{μξ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_zero_two (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 0 2 = -(1 / (σ * ξ)) * (gevAuxQ ξ - gevAuxP ξ / ξ) := by
  rfl

/-- `(1, 0)` entry (`i_{σμ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_one_zero (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 1 0 = -(1 / (σ ^ 2 * ξ)) * (gevAuxP ξ - Real.Gamma (2 + ξ)) := by
  rfl

/-- `(1, 1)` entry (`i_{σσ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_one_one (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 1 1 =
      (1 / (σ ^ 2 * ξ ^ 2)) * (1 - 2 * Real.Gamma (2 + ξ) + gevAuxP ξ) := by
  rfl

/-- `(1, 2)` entry (`i_{σξ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_one_two (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 1 2 =
      -(1 / (σ * ξ ^ 2)) * (1 - Real.eulerMascheroniConstant +
        (1 - Real.Gamma (2 + ξ)) / ξ - gevAuxQ ξ + gevAuxP ξ / ξ) := by
  rfl

/-- `(2, 0)` entry (`i_{ξμ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_two_zero (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 2 0 = -(1 / (σ * ξ)) * (gevAuxQ ξ - gevAuxP ξ / ξ) := by
  rfl

/-- `(2, 1)` entry (`i_{ξσ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_two_one (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 2 1 =
      -(1 / (σ * ξ ^ 2)) * (1 - Real.eulerMascheroniConstant +
        (1 - Real.Gamma (2 + ξ)) / ξ - gevAuxQ ξ + gevAuxP ξ / ξ) := by
  rfl

/-- `(2, 2)` entry (`i_{ξξ}`) of `gevFisherMatrix`. -/
@[simp]
theorem gevFisherMatrix_two_two (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 2 2 =
      (1 / ξ ^ 2) * (Real.pi ^ 2 / 6 + (1 - Real.eulerMascheroniConstant + 1 / ξ) ^ 2 -
        2 * gevAuxQ ξ / ξ + gevAuxP ξ / ξ ^ 2) := by
  rfl

/-- `gevFisherMatrix σ ξ` is symmetric. -/
theorem gevFisherMatrix_isSymm (σ ξ : ℝ) : (gevFisherMatrix σ ξ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Simplified `2 × 2` nuisance determinant `i_{μσ}^2 - i_{σσ} i_{μμ}` of `gevFisherMatrix`. -/
theorem gev3_mu_sigma_det (σ ξ : ℝ) :
    gevFisherMatrix σ ξ 0 1 ^ 2 - gevFisherMatrix σ ξ 1 1 * gevFisherMatrix σ ξ 0 0 =
      (Real.Gamma (2 + ξ) ^ 2 - gevAuxP ξ) / (σ ^ 4 * ξ ^ 2) := by
  simp only [gevFisherMatrix_zero_one, gevFisherMatrix_one_one, gevFisherMatrix_zero_zero]
  ring

/-- Cramer's-rule elimination for the three-parameter GEV Cox–Reid PDE system (`rem:3-GEV`, lines
237–244), instantiating `coxReid_pde_two_cramer` from `Preliminaries`. -/
theorem gev3_orthogonal_pde_cramer (σ ξ dμ_dξ dσ_dξ : ℝ)
    (h1 : gevFisherMatrix σ ξ 0 0 * dμ_dξ + gevFisherMatrix σ ξ 0 1 * dσ_dξ =
      -gevFisherMatrix σ ξ 0 2)
    (h2 : gevFisherMatrix σ ξ 0 1 * dμ_dξ + gevFisherMatrix σ ξ 1 1 * dσ_dξ =
      -gevFisherMatrix σ ξ 1 2) :
    (gevFisherMatrix σ ξ 0 1 ^ 2 - gevFisherMatrix σ ξ 1 1 * gevFisherMatrix σ ξ 0 0) * dσ_dξ =
        gevFisherMatrix σ ξ 1 2 * gevFisherMatrix σ ξ 0 0 -
          gevFisherMatrix σ ξ 0 2 * gevFisherMatrix σ ξ 0 1 ∧
      (gevFisherMatrix σ ξ 0 1 ^ 2 - gevFisherMatrix σ ξ 1 1 * gevFisherMatrix σ ξ 0 0) * dμ_dξ =
        gevFisherMatrix σ ξ 0 2 * gevFisherMatrix σ ξ 1 1 -
          gevFisherMatrix σ ξ 1 2 * gevFisherMatrix σ ξ 0 1 := by
  let I_star := (gevFisherMatrix σ ξ).submatrix permSwap3 permSwap3
  have hc := coxReid_pde_two_cramer I_star dμ_dξ dσ_dξ (by simpa [I_star, permSwap3] using h1)
    (by simpa [I_star, permSwap3] using h2)
  simpa [I_star, permSwap3] using hc

/-- Equivalence between Cox–Reid orthogonality of a reparametrised three-parameter GEV model
`(ν, ρ, ξ) ↦ (μ̃(ν, ρ, ξ), σ̃(ν, ρ, ξ), ξ)` with invertible `(ν, ρ)`-Jacobian `D` and the
coupled PDE system of `rem:3-GEV`. -/
theorem gev3_orthogonal_iff_pde (σ ξ dμ_dξ dσ_dξ : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : IsUnit D.det) :
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      !![dμ_dξ, D 0 0, D 0 1; dσ_dξ, D 1 0, D 1 1; 1, 0, 0]
    IsCoxReidOrthogonalMatrix (Kᵀ * gevFisherMatrix σ ξ * K) ↔
      (gevFisherMatrix σ ξ 0 0 * dμ_dξ + gevFisherMatrix σ ξ 0 1 * dσ_dξ =
          -gevFisherMatrix σ ξ 0 2 ∧
        gevFisherMatrix σ ξ 0 1 * dμ_dξ + gevFisherMatrix σ ξ 1 1 * dσ_dξ =
          -gevFisherMatrix σ ξ 1 2) := by
  intro K
  let I_star := (gevFisherMatrix σ ξ).submatrix permSwap3 permSwap3
  have hsymm : I_star.IsSymm := by
    ext i j
    have hs := (gevFisherMatrix_isSymm σ ξ).apply (permSwap3 i) (permSwap3 j)
    simpa [I_star] using hs
  dsimp only [K]
  rw [permSwap3_matrix_congr, coxReid_pde_two_iff_of_isSymm I_star hsymm _ _ hdet]
  simp [I_star, permSwap3]

end

end Papers.arxiv_2602_16283
