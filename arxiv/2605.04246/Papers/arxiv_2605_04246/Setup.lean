module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2605_04246.Measures
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Reference Gaussian Pairs, Scalar Mass Optimization, Entropy, and Variational Objectives

This module builds on `Papers.arxiv_2605_04246.Measures` to establish:

1. **Reference Gaussian pairs and scalar mass optimization**: `ReferenceGaussianPair`, `uotPsi`,
   `optimalMassFormula`, `optimalMass_eval`, and global strict optimality over `[0, ∞)` without
   calculus.
2. **Multivariate differential entropy and kernel negative-entropy integrals**:
   `diffEntropyEuclidean`, the multivariate Gaussian Boltzmann–KL bridge, Gaussian differential
   entropy, translation invariance, Gaussian maximum-entropy optimality, and
   `expectedNegDiffEntropy`.
3. **Problem formulations**: `uotObjective`, `euotObjective`, `LinearControlSystem`,
   `ControlPolicy`, `stateTrajectory`, `IsAdmissibleUDC`, `udcObjective`, and
   `maxEntUDCObjective`.

## Main declarations

* `Papers.arxiv_2605_04246.ReferenceGaussianPair`,
  `Papers.arxiv_2605_04246.uotPsi`,
  `Papers.arxiv_2605_04246.optimalMassFormula`,
  `Papers.arxiv_2605_04246.optimalMass_eval`,
  `Papers.arxiv_2605_04246.strict_min_mass_objective`.
* `Papers.arxiv_2605_04246.diffEntropyEuclidean`,
  `Papers.arxiv_2605_04246.klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add`,
  `Papers.arxiv_2605_04246.diffEntropyEuclidean_multivariateGaussian`,
  `Papers.arxiv_2605_04246.diffEntropyEuclidean_map_add_const`,
  `Papers.arxiv_2605_04246.expectedNegDiffEntropy`,
  `Papers.arxiv_2605_04246.expectedNegDiffEntropy_eq_klDiv_sub`,
  `Papers.arxiv_2605_04246.expectedNegDiffEntropy_const_cov_gaussian`.
* `Papers.arxiv_2605_04246.uotObjective`,
  `Papers.arxiv_2605_04246.euotObjective`,
  `Papers.arxiv_2605_04246.LinearControlSystem`,
  `Papers.arxiv_2605_04246.ControlPolicy`,
  `Papers.arxiv_2605_04246.stateTrajectory`,
  `Papers.arxiv_2605_04246.IsAdmissibleUDC`,
  `Papers.arxiv_2605_04246.udcObjective`,
  `Papers.arxiv_2605_04246.maxEntUDCObjective`.

## Source correspondence

* `\label{eq:reference-measures}` in `sections/2-Problem_Setup.tex`: `ReferenceGaussianPair`.
* `\label{prob:uot}`, `\label{eq:uot}` in `sections/2-Problem_Setup.tex`: `uotObjective`.
* `\label{eq:dynamics}`, `\label{eq:udc}` in
  `sections/2-Problem_Setup.tex`: `LinearControlSystem`, `ControlPolicy`, `stateTrajectory`,
  `IsAdmissibleUDC`, `udcObjective`.
* `\label{eq:uot-def-of-m-c-psi}`, `\label{cor:uot-optimal-c}` in `sections/3-Glob_Sol_UOT.tex`
  and `\label{cor:udc-optimal-c}` in `sections/4-Glob_Sol_UDC.tex`: `uotPsi`,
  `optimalMassFormula`, `optimalMass_eval`, `strict_min_mass_objective`.
* `\label{prob:euot}` in `sections/3-Glob_Sol_UOT.tex`: `euotObjective`.
* `\label{prob:maxent_udc}` in `sections/5-MaxEnt.tex`: `expectedNegDiffEntropy`,
  `maxEntUDCObjective`, `maxEntUDCObjective_eq_udcObjective_add`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

/-! ### 1. Reference Gaussian pairs and closed-form scalar mass optimization -/

section ReferencePairAndMassOpt

/-- Prescribed positive-mass nondegenerate Gaussian endpoint data
`α = cα • N(mα, covα)` and `β = cβ • N(mβ, covβ)` on `EuclideanSpace ℝ (Fin d)`. -/
structure ReferenceGaussianPair (d : ℕ) where
  /-- Positive total mass of the source reference measure `α`. -/
  cα : ℝ
  /-- Positive total mass of the target reference measure `β`. -/
  cβ : ℝ
  /-- Positivity of `cα`. -/
  hcα : 0 < cα
  /-- Positivity of `cβ`. -/
  hcβ : 0 < cβ
  /-- Mean vector of the normalized source Gaussian. -/
  mα : EuclideanSpace ℝ (Fin d)
  /-- Mean vector of the normalized target Gaussian. -/
  mβ : EuclideanSpace ℝ (Fin d)
  /-- Covariance matrix of the normalized source Gaussian. -/
  covα : Matrix (Fin d) (Fin d) ℝ
  /-- Covariance matrix of the normalized target Gaussian. -/
  covβ : Matrix (Fin d) (Fin d) ℝ
  /-- Positive-definiteness of `covα`. -/
  hcovα : covα.PosDef
  /-- Positive-definiteness of `covβ`. -/
  hcovβ : covβ.PosDef

/-- Standard unit-mass isotropic Gaussian reference pair `(N(0, I), N(0, I))` in dimension `d`. -/
def ReferenceGaussianPair.std (d : ℕ) : ReferenceGaussianPair d :=
  ⟨1, 1, zero_lt_one, zero_lt_one, 0, 0, 1, 1, Matrix.PosDef.one, Matrix.PosDef.one⟩

/-- `ReferenceGaussianPair d` is inhabited for every dimension `d`. -/
instance instInhabitedReferenceGaussianPair (d : ℕ) : Inhabited (ReferenceGaussianPair d) :=
  ⟨ReferenceGaussianPair.std d⟩

/-- Source unbalanced Gaussian measure `ref.α = unbalancedGaussian ref.cα ref.mα ref.covα`. -/
noncomputable def ReferenceGaussianPair.α {d : ℕ} (ref : ReferenceGaussianPair d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  unbalancedGaussian ref.cα ref.mα ref.covα

/-- Definitional unfolding of `ReferenceGaussianPair.α`. -/
theorem ReferenceGaussianPair.α_def {d : ℕ} (ref : ReferenceGaussianPair d) :
    ref.α = unbalancedGaussian ref.cα ref.mα ref.covα := rfl

/-- Target unbalanced Gaussian measure `ref.β = unbalancedGaussian ref.cβ ref.mβ ref.covβ`. -/
noncomputable def ReferenceGaussianPair.β {d : ℕ} (ref : ReferenceGaussianPair d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  unbalancedGaussian ref.cβ ref.mβ ref.covβ

/-- Definitional unfolding of `ReferenceGaussianPair.β`. -/
theorem ReferenceGaussianPair.β_def {d : ℕ} (ref : ReferenceGaussianPair d) :
    ref.β = unbalancedGaussian ref.cβ ref.mβ ref.covβ := rfl

/-- `ref.α` is a finite measure. -/
instance instIsFiniteMeasureRefAlpha {d : ℕ} (ref : ReferenceGaussianPair d) :
    IsFiniteMeasure ref.α := by rw [ReferenceGaussianPair.α_def]; infer_instance

/-- `ref.β` is a finite measure. -/
instance instIsFiniteMeasureRefBeta {d : ℕ} (ref : ReferenceGaussianPair d) :
    IsFiniteMeasure ref.β := by rw [ReferenceGaussianPair.β_def]; infer_instance

@[simp, grind =]
theorem ReferenceGaussianPair.totalMass_α {d : ℕ} (ref : ReferenceGaussianPair d) :
    totalMass ref.α = ref.cα := totalMass_unbalancedGaussian ref.hcα.le ref.mα ref.covα

@[simp, grind =]
theorem ReferenceGaussianPair.totalMass_β {d : ℕ} (ref : ReferenceGaussianPair d) :
    totalMass ref.β = ref.cβ := totalMass_unbalancedGaussian ref.hcβ.le ref.mβ ref.covβ

@[grind =]
theorem ReferenceGaussianPair.klDiv_zero_α {d : ℕ} (ref : ReferenceGaussianPair d) :
    klDiv 0 ref.α = ENNReal.ofReal ref.cα := klDiv_zero_unbalancedGaussian ref.cα ref.mα ref.covα

@[grind =]
theorem ReferenceGaussianPair.klDiv_zero_β {d : ℕ} (ref : ReferenceGaussianPair d) :
    klDiv 0 ref.β = ENNReal.ofReal ref.cβ := klDiv_zero_unbalancedGaussian ref.cβ ref.mβ ref.covβ

/-- Endpoint log-determinant constant `L = log(det covα) + log(det covβ) - 2d`. -/
noncomputable def ReferenceGaussianPair.logDetConst {d : ℕ} (ref : ReferenceGaussianPair d) : ℝ :=
  Real.log ref.covα.det + Real.log ref.covβ.det - 2 * (d : ℝ)

/-- Definitional unfolding of `ReferenceGaussianPair.logDetConst`. -/
theorem ReferenceGaussianPair.logDetConst_def {d : ℕ} (ref : ReferenceGaussianPair d) :
    ref.logDetConst = Real.log ref.covα.det + Real.log ref.covβ.det - 2 * (d : ℝ) := rfl

/-- Scalar mass penalty functional
`ψ(c) = (c * γ / 2) * L + γ * φ_{cα}(c) + γ * φ_{cβ}(c)` shared across reduced UOT and UDC. -/
noncomputable def uotPsi {d : ℕ} (ref : ReferenceGaussianPair d) (γ c : ℝ) : ℝ :=
  c * γ / 2 * ref.logDetConst + γ * massKLTerm ref.cα c + γ * massKLTerm ref.cβ c

/-- Definitional unfolding of `uotPsi`. -/
theorem uotPsi_def {d : ℕ} (ref : ReferenceGaussianPair d) (γ c : ℝ) :
    uotPsi ref γ c =
      c * γ / 2 * ref.logDetConst + γ * massKLTerm ref.cα c + γ * massKLTerm ref.cβ c := rfl

@[simp, grind =]
theorem uotPsi_zero {d : ℕ} (ref : ReferenceGaussianPair d) (γ : ℝ) :
    uotPsi ref γ 0 = γ * (ref.cα + ref.cβ) := by simp [uotPsi_def]; ring

/-- Closed-form optimal mass `c* = √(cα * cβ) * exp(-p* / (2γ) - L / 4)`. -/
noncomputable def optimalMassFormula {d : ℕ} (ref : ReferenceGaussianPair d) (γ pStar : ℝ) : ℝ :=
  Real.sqrt (ref.cα * ref.cβ) * Real.exp (-pStar / (2 * γ) - ref.logDetConst / 4)

/-- Definitional unfolding of `optimalMassFormula`. -/
theorem optimalMassFormula_def {d : ℕ} (ref : ReferenceGaussianPair d) (γ pStar : ℝ) :
    optimalMassFormula ref γ pStar =
      Real.sqrt (ref.cα * ref.cβ) * Real.exp (-pStar / (2 * γ) - ref.logDetConst / 4) := rfl

/-- The optimal mass `optimalMassFormula ref γ pStar` is strictly positive. -/
theorem optimalMassFormula_pos {d : ℕ} (ref : ReferenceGaussianPair d) (γ pStar : ℝ) :
    0 < optimalMassFormula ref γ pStar := by
  rw [optimalMassFormula_def]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos ref.hcα ref.hcβ)) (Real.exp_pos _)

/-- Logarithm of `optimalMassFormula ref γ pStar`. -/
theorem log_optimalMassFormula {d : ℕ} (ref : ReferenceGaussianPair d) (γ pStar : ℝ) :
    Real.log (optimalMassFormula ref γ pStar) =
      2⁻¹ * Real.log (ref.cα * ref.cβ) - pStar / (2 * γ) - ref.logDetConst / 4 := by
  have hprod : 0 < ref.cα * ref.cβ := mul_pos ref.hcα ref.hcβ
  rw [optimalMassFormula_def, Real.log_mul (Real.sqrt_pos.mpr hprod).ne' (Real.exp_pos _).ne',
    Real.log_sqrt hprod.le, Real.log_exp]
  ring

/-- Exact algebraic representation of the scalar mass objective `c * pStar + uotPsi ref γ c` for
`0 < c` and `γ ≠ 0` in terms of `optimalMassFormula ref γ pStar`. -/
theorem mass_objective_eq {d : ℕ} (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : γ ≠ 0)
    (pStar : ℝ) {c : ℝ} (hc : 0 < c) :
    c * pStar + uotPsi ref γ c =
      γ * (ref.cα + ref.cβ) +
        2 * γ * c * (Real.log (c / optimalMassFormula ref γ pStar) - 1) := by
  set cStar := optimalMassFormula ref γ pStar
  have hcStar : 0 < cStar := optimalMassFormula_pos ref γ pStar
  have hlog_star : 2 * γ * Real.log cStar =
      γ * Real.log (ref.cα * ref.cβ) - pStar - γ / 2 * ref.logDetConst := by
    rw [log_optimalMassFormula]; field_simp [hγ]; ring
  rw [uotPsi_def, massKLTerm_def, massKLTerm_def,
    Real.log_div hc.ne' ref.hcα.ne', Real.log_div hc.ne' ref.hcβ.ne',
    Real.log_div hc.ne' hcStar.ne']
  have hlog_prod : Real.log (ref.cα * ref.cβ) = Real.log ref.cα + Real.log ref.cβ :=
    Real.log_mul ref.hcα.ne' ref.hcβ.ne'
  linear_combination c * hlog_star + c * γ * hlog_prod

/-- Closed-form minimum value of `c ↦ c * pStar + uotPsi ref γ c` at `optimalMassFormula`. -/
theorem optimalMass_eval {d : ℕ} (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ)
    (pStar : ℝ) :
    optimalMassFormula ref γ pStar * pStar + uotPsi ref γ (optimalMassFormula ref γ pStar) =
      γ * (ref.cα + ref.cβ) - 2 * γ * optimalMassFormula ref γ pStar := by
  have hcStar : 0 < optimalMassFormula ref γ pStar := optimalMassFormula_pos ref γ pStar
  rw [mass_objective_eq ref hγ.ne' pStar hcStar, div_self hcStar.ne', Real.log_one]; ring

/-- Global strict optimality of `optimalMassFormula ref γ pStar` over all `c ≥ 0` when `0 < γ`:
for every `c ≥ 0` with `c ≠ optimalMassFormula ref γ pStar`, the objective at `optimalMassFormula`
is strictly smaller than at `c`. -/
theorem strict_min_mass_objective {d : ℕ} (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ)
    (pStar : ℝ) {c : ℝ} (hc : 0 ≤ c) (hne : c ≠ optimalMassFormula ref γ pStar) :
    optimalMassFormula ref γ pStar * pStar + uotPsi ref γ (optimalMassFormula ref γ pStar) <
      c * pStar + uotPsi ref γ c := by
  set cStar := optimalMassFormula ref γ pStar
  have hcStar : 0 < cStar := optimalMassFormula_pos ref γ pStar
  rw [optimalMass_eval ref hγ pStar]
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_mul, zero_add, uotPsi_zero]; linarith [mul_pos hγ hcStar]
  · rw [mass_objective_eq ref hγ.ne' pStar hc_pos]
    have hdiv_ne : cStar / c ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hc_pos.ne').mp hd).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hcStar hc_pos) hdiv_ne
    have hrew : Real.log (c / cStar) = -Real.log (cStar / c) := by
      rw [Real.log_div hc_pos.ne' hcStar.ne', Real.log_div hcStar.ne' hc_pos.ne']; ring
    have hmul : 0 < 2 * γ * c * (cStar / c - 1 - Real.log (cStar / c)) :=
      mul_pos (by positivity) (by linarith)
    have hdiff : (γ * (ref.cα + ref.cβ) + 2 * γ * c * (Real.log (c / cStar) - 1)) -
        (γ * (ref.cα + ref.cβ) - 2 * γ * cStar) =
        2 * γ * c * (cStar / c - 1 - Real.log (cStar / c)) := by
      rw [hrew]; field_simp [hc_pos.ne']; ring
    linarith

/-- Global non-strict optimality of `optimalMassFormula ref γ pStar` over `c ≥ 0` when `0 < γ`. -/
theorem optimalMass_le_mass_objective {d : ℕ} (ref : ReferenceGaussianPair d) {γ : ℝ}
    (hγ : 0 < γ) (pStar : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    optimalMassFormula ref γ pStar * pStar + uotPsi ref γ (optimalMassFormula ref γ pStar) ≤
      c * pStar + uotPsi ref γ c := by
  rcases eq_or_ne c (optimalMassFormula ref γ pStar) with rfl | hne
  · exact le_rfl
  · exact (strict_min_mass_objective ref hγ pStar hc hne).le

/-- Unique attainment of the minimum of `c ↦ c * pStar + uotPsi ref γ c` on `[0, ∞)` for `0 < γ`. -/
theorem mass_objective_eq_optimal_iff {d : ℕ} (ref : ReferenceGaussianPair d) {γ : ℝ}
    (hγ : 0 < γ) (pStar : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * pStar + uotPsi ref γ c =
        optimalMassFormula ref γ pStar * pStar + uotPsi ref γ (optimalMassFormula ref γ pStar) ↔
      c = optimalMassFormula ref γ pStar :=
  ⟨fun heq ↦ by_contra fun hne ↦ (strict_min_mass_objective ref hγ pStar hc hne).ne' heq,
    fun h ↦ by rw [h]⟩

end ReferencePairAndMassOpt

/-! ### 2. Multivariate differential entropy and extended kernel negative-entropy integral -/

section MultivariateDiffEntropy

/-- Lebesgue differential entropy `H(μ) = -Ent_volume(μ) ∈ [-∞, +∞]` on `EuclideanSpace ℝ ι`. -/
noncomputable def diffEntropyEuclidean {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : EReal :=
  relDiffEntropy volume μ

/-- Definitional unfolding of `diffEntropyEuclidean` via `InformationTheory.relDiffEntropy`. -/
theorem diffEntropyEuclidean_def {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    diffEntropyEuclidean μ = relDiffEntropy volume μ := rfl

/-- Unfolding of `diffEntropyEuclidean` as `-TauCeti.boltzmannEntropy volume μ`. -/
theorem diffEntropyEuclidean_eq_neg_boltzmannEntropy {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    diffEntropyEuclidean μ = -TauCeti.boltzmannEntropy volume μ := rfl

@[simp, grind =]
theorem diffEntropyEuclidean_zero {ι : Type*} [Fintype ι] :
    diffEntropyEuclidean (0 : Measure (EuclideanSpace ℝ ι)) = 0 := by
  simp [diffEntropyEuclidean_def]

/-- Translation invariance of `diffEntropyEuclidean` on the right for any `σ`-finite measure `P`. -/
@[simp]
theorem diffEntropyEuclidean_map_add_const {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [SigmaFinite P] (v : EuclideanSpace ℝ ι) :
    diffEntropyEuclidean (P.map (· + v)) = diffEntropyEuclidean P := by
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.addRight v
  have hf : MeasurableEmbedding (· + v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    e.measurableEmbedding
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map (· + v) = volume :=
    map_add_right_eq_self volume v
  have := hf.sigmaFinite_map (μ := P)
  suffices TauCeti.boltzmannEntropy volume (P.map (· + v)) = TauCeti.boltzmannEntropy volume P by
    rw [diffEntropyEuclidean_eq_neg_boltzmannEntropy,
      diffEntropyEuclidean_eq_neg_boltzmannEntropy, this]
  conv_lhs => rw [← hvol]
  by_cases hac : P ≪ volume
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map P volume).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ P.map (· + v) ≪ (volume : Measure (EuclideanSpace ℝ ι)).map (· + v) :=
      fun h ↦ hac fun s hs ↦ by
        have hPs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
        rwa [hf.map_apply, hf.injective.preimage_image] at hPs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Translation invariance of `diffEntropyEuclidean` on the left for any `σ`-finite measure `P`. -/
@[simp]
theorem diffEntropyEuclidean_map_const_add {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [SigmaFinite P] (v : EuclideanSpace ℝ ι) :
    diffEntropyEuclidean (P.map (v + ·)) = diffEntropyEuclidean P := by
  rw [show (v + · : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = (· + v) from
    funext fun x ↦ add_comm v x, diffEntropyEuclidean_map_add_const]

private lemma tilted_volume_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
        Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2)) volume ∧
      (∫ x : EuclideanSpace ℝ ι,
          Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) =
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2)) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).tilted
          (fun x ↦ -⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) =
        multivariateGaussian m₀ S₀ := by
  set Z : ℝ := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2)
  have hdet : 0 < S₀.det := hS₀.det_pos
  have hZ_pos : 0 < Z := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hdet _)
  have hrpow₁ : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  have hrpow₂ : S₀.det ^ ((1 : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdet]; ring_nf; exact Real.rpow_zero _
  have hexp_eq : (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2)) =
      fun x ↦ Z * TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ x :=
    funext fun x ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only [Z]
      calc Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2)
          = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
              (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
            (S₀.det ^ ((1 : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) := by
              rw [hrpow₁, hrpow₂, one_mul, one_mul]
        _ = _ := by ring
  have hnn_pdf := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S₀
  have hlint_pdf : ∫⁻ x, ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ x) ∂volume = 1 := by
    have huniv : (multivariateGaussian m₀ S₀) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ m₀,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using huniv
  have hint_pdf : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ S₀).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hnn_pdf)).mpr
        (by rw [hlint_pdf]; exact ENNReal.one_lt_top)⟩
  have hint_pdf_one : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ x ∂volume = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint_pdf (.of_forall hnn_pdf)
    rw [hlint_pdf] at hof
    have := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg hnn_pdf), ENNReal.toReal_one] at this
  have hZ_int : ∫ x : EuclideanSpace ℝ ι,
      Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) = Z := by
    rw [hexp_eq, integral_const_mul, hint_pdf_one, mul_one]
  refine ⟨hexp_eq ▸ hint_pdf.const_mul Z, hZ_int, ?_⟩
  rw [Measure.tilted, hZ_int, TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ m₀]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [congrFun hexp_eq x, mul_div_cancel_left₀ _ hZ_pos.ne']

/-- **Multivariate Gaussian Boltzmann–relative-entropy bridge**: for any Borel probability measure
`P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P` and any nondegenerate Gaussian
`multivariateGaussian m₀ S₀` (`S₀.PosDef`), `(klDiv P (multivariateGaussian m₀ S₀) : EReal)`
splits into `-diffEntropyEuclidean P` plus the quadratic moment and Gaussian log-normalizer. -/
theorem klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (klDiv P (multivariateGaussian m₀ S₀) : EReal) =
      -diffEntropyEuclidean P +
        ((2⁻¹ * ∫ x, ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ ∂P +
          2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S₀.det) : ℝ) :
          EReal) := by
  obtain ⟨hf_exp, hZ, htilt⟩ := tilted_volume_eq_multivariateGaussian m₀ hS₀
  have hfP := (integrable_inner_toEuclideanLin_sub_of_memLp_two hP S₀⁻¹ m₀).neg.div_const 2
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (EuclideanSpace ℝ ι))) (μ := P) hf_exp hfP
  have hint_eq : (∫ x, -⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2 ∂P) =
      -(2⁻¹ * ∫ x, ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ ∂P) := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ -⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) =
      fun x ↦ -(2⁻¹ * ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫) from funext fun _ ↦ by ring,
      integral_neg, integral_const_mul]
  have hlogZ : Real.log ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2)) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S₀.det) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos hS₀.det_pos _).ne', Real.log_rpow (by positivity),
      Real.log_rpow hS₀.det_pos]
    ring
  rw [htilt, hZ, hlogZ, hint_eq, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg, add_assoc, ← EReal.coe_add] at hbridge
  rw [diffEntropyEuclidean_eq_neg_boltzmannEntropy, neg_neg, hbridge]

/-- Every square-integrable probability measure `P` on `EuclideanSpace ℝ ι` satisfies
`diffEntropyEuclidean P ≠ ⊤`. -/
theorem diffEntropyEuclidean_ne_top_of_memLp_two {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    diffEntropyEuclidean P ≠ ⊤ := by
  classical
  obtain ⟨hf_exp, _, _⟩ := tilted_volume_eq_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  have hfP := (integrable_inner_toEuclideanLin_sub_of_memLp_two hP
    (1 : Matrix ι ι ℝ)⁻¹ 0).neg.div_const 2
  have hne := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hf_exp hfP
  rw [diffEntropyEuclidean_eq_neg_boltzmannEntropy]
  exact fun htop ↦ hne (EReal.neg_eq_top_iff.mp htop)

/-- **Closed-form differential entropy of a nondegenerate multivariate Gaussian**:
`H(N(m, S)) = (1/2) * (log(det S) + card ι * (1 + log(2π)))`. -/
theorem diffEntropyEuclidean_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    diffEntropyEuclidean (multivariateGaussian m S) =
      ((2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) : ℝ) :
        EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add
    (P := multivariateGaussian m S) IsGaussian.memLp_two_id m hS
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hquad : ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂multivariateGaussian m S =
      (Fintype.card ι : ℝ) := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hS.inv.isHermitian m,
      integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian m
      hS.posSemidef, hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
  have hconst : 2⁻¹ * (Fintype.card ι : ℝ) +
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det) =
      2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) := by ring
  rw [klDiv_self, EReal.coe_ennreal_zero, hquad, hconst] at hbridge
  simpa [EReal.neg_sub_coe] using
    (congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)).symm

/-- **Multivariate Gaussian maximum-entropy bound under matching covariance**: for *every* Borel
probability measure `P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P` (without requiring
`(TauCeti.covMatrix P).PosDef`), `diffEntropyEuclidean P` is bounded above by the differential
entropy of any multivariate Gaussian with covariance `TauCeti.covMatrix P`. -/
theorem diffEntropyEuclidean_le_diffEntropyEuclidean_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m' : EuclideanSpace ℝ ι) :
    diffEntropyEuclidean P ≤
      diffEntropyEuclidean (multivariateGaussian m' (TauCeti.covMatrix P)) := by
  set S := TauCeti.covMatrix P
  by_cases hS : S.PosDef
  · set m := ∫ x, x ∂P
    have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add hP m hS
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have hquad : ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂P = (Fintype.card ι : ℝ) := by
      rw [integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian m,
        hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
    have hconst : 2⁻¹ * (Fintype.card ι : ℝ) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det) =
        2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) := by ring
    rw [hquad, hconst] at hbridge
    rw [diffEntropyEuclidean_multivariateGaussian m' hS]
    set C : ℝ := 2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi)))
    have hnonneg : (0 : EReal) ≤ (klDiv P (multivariateGaussian m S) : EReal) :=
      EReal.coe_ennreal_nonneg _
    rw [hbridge] at hnonneg
    rcases eq_bot_or_bot_lt (diffEntropyEuclidean P) with hbot | hbot_lt
    · rw [hbot]; exact bot_le
    · lift diffEntropyEuclidean P to ℝ
        using ⟨diffEntropyEuclidean_ne_top_of_memLp_two hP, hbot_lt.ne'⟩ with hval
      rw [← EReal.coe_neg, ← EReal.coe_add] at hnonneg
      have hreal : 0 ≤ -hval + C := by exact_mod_cast hnonneg
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have hnot_ac : ¬ P ≪ volume := fun hac ↦ hS (posDef_covMatrix_of_absolutelyContinuous_volume
      hP hac)
    rw [diffEntropyEuclidean_def, relDiffEntropy_of_not_absolutelyContinuous hnot_ac]
    exact bot_le

/-- Extended expectation `∫ (-H(U(· | x))) dμ(x) ∈ [-∞, +∞]` of the negative differential entropy
of a kernel `U : Kernel X (EuclideanSpace ℝ ι)` against a state measure `μ`, taking value `⊤`
whenever the positive part has infinite lower Lebesgue integral. -/
noncomputable def expectedNegDiffEntropy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (U : Kernel X (EuclideanSpace ℝ ι)) : EReal :=
  let g : X → EReal := fun x ↦ -diffEntropyEuclidean (U x)
  if ∫⁻ x, (g x).toENNReal ∂μ = ∞ then ⊤
  else ((∫⁻ x, (g x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-g x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `expectedNegDiffEntropy`. -/
theorem expectedNegDiffEntropy_def {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (U : Kernel X (EuclideanSpace ℝ ι)) :
    expectedNegDiffEntropy μ U =
      let g : X → EReal := fun x ↦ -diffEntropyEuclidean (U x)
      if ∫⁻ x, (g x).toENNReal ∂μ = ∞ then ⊤
      else ((∫⁻ x, (g x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-g x).toENNReal ∂μ : ℝ≥0∞) : EReal) := rfl

@[simp, grind =]
theorem expectedNegDiffEntropy_zero_measure {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (U : Kernel X (EuclideanSpace ℝ ι)) : expectedNegDiffEntropy (0 : Measure X) U = 0 := by
  simp [expectedNegDiffEntropy_def]

private lemma ereal_lintegral_eq_of_ae_sub_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → EReal} {D : X → ℝ≥0∞} {w : X → ℝ}
    (hD : Measurable D) (hw : Integrable w μ)
    (hae : ∀ᵐ x ∂μ, g x = (D x : EReal) - ((w x : ℝ) : EReal)) :
    (if ∫⁻ x, (g x).toENNReal ∂μ = ∞ then (⊤ : EReal)
      else ((∫⁻ x, (g x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-g x).toENNReal ∂μ : ℝ≥0∞) : EReal)) =
      ((∫⁻ x, D x ∂μ : ℝ≥0∞) : EReal) - ((∫ x, w x ∂μ : ℝ) : EReal) := by
  let g' : X → EReal := fun x ↦ (D x : EReal) - ((w x : ℝ) : EReal)
  have hpos_congr : ∫⁻ x, (g x).toENNReal ∂μ = ∫⁻ x, (g' x).toENNReal ∂μ :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by dsimp only [g']; rw [hx])
  have hneg_congr : ∫⁻ x, (-g x).toENNReal ∂μ = ∫⁻ x, (-g' x).toENNReal ∂μ :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by dsimp only [g']; rw [hx])
  rw [hpos_congr, hneg_congr]
  have hbound₁ : ∀ x, D x ≤ (g' x).toENNReal + ENNReal.ofReal (w x) := fun x ↦ by
    rcases eq_or_ne (D x) ∞ with htop | hfin
    · simp [g', htop]
    · have hD_eq : (D x : EReal) = ((D x).toReal : EReal) := (EReal.coe_ennreal_toReal hfin).symm
      have hsub : (g' x).toENNReal = ENNReal.ofReal ((D x).toReal - w x) := by
        simp [g', hD_eq, ← EReal.coe_sub]
      rw [hsub, ← ENNReal.ofReal_toReal hfin]
      simpa [sub_add_cancel] using ENNReal.ofReal_add_le (p := (D x).toReal - w x) (q := w x)
  have hbound₂ : ∀ x, (g' x).toENNReal ≤ D x + ENNReal.ofReal (-w x) := fun x ↦ by
    rcases eq_or_ne (D x) ∞ with htop | hfin
    · simp [g', htop]
    · have hD_eq : (D x : EReal) = ((D x).toReal : EReal) := (EReal.coe_ennreal_toReal hfin).symm
      have hsub : (g' x).toENNReal = ENNReal.ofReal ((D x).toReal + -w x) := by
        simp [g', hD_eq, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
      calc (g' x).toENNReal = ENNReal.ofReal ((D x).toReal + -w x) := hsub
        _ ≤ ENNReal.ofReal (D x).toReal + ENNReal.ofReal (-w x) := ENNReal.ofReal_add_le
        _ = D x + ENNReal.ofReal (-w x) := by rw [ENNReal.ofReal_toReal hfin]
  by_cases hD_top : ∫⁻ x, D x ∂μ = ∞
  · have hg'_top : ∫⁻ x, (g' x).toENNReal ∂μ = ∞ := by
      by_contra hne
      refine (lt_of_le_of_lt (lintegral_mono hbound₁) ?_).ne hD_top
      rw [lintegral_add_right' _ hw.aemeasurable.ennreal_ofReal]
      exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, hw.lintegral_lt_top⟩
    rw [ite_eq_left hg'_top, hD_top, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · have hg'_ne_top : ∫⁻ x, (g' x).toENNReal ∂μ ≠ ∞ := by
      refine (lt_of_le_of_lt (lintegral_mono hbound₂) ?_).ne
      rw [lintegral_add_left hD]
      exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hD_top, hw.neg.lintegral_lt_top⟩
    have hae_D : ∀ᵐ x ∂μ, D x < ∞ := ae_lt_top hD hD_top
    have hD_int : Integrable (fun x ↦ (D x).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top hD.aemeasurable hD_top
    let f : X → ℝ := fun x ↦ (D x).toReal - w x
    have hf_int : Integrable f μ := hD_int.sub hw
    have hpos_eq : ∫⁻ x, (g' x).toENNReal ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
      lintegral_congr_ae (hae_D.mono fun x hx ↦ by
        simp [g', f, (EReal.coe_ennreal_toReal hx.ne).symm, ← EReal.coe_sub])
    have hneg_eq : ∫⁻ x, (-g' x).toENNReal ∂μ = ∫⁻ x, ENNReal.ofReal (-f x) ∂μ :=
      lintegral_congr_ae (hae_D.mono fun x hx ↦ by
        simp [g', f, (EReal.coe_ennreal_toReal hx.ne).symm, ← EReal.coe_sub, ← EReal.coe_neg])
    have hf_pos_ne : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := hpos_eq ▸ hg'_ne_top
    rw [ite_eq_right hg'_ne_top, hpos_eq, hneg_eq,
      ← TauCeti.potentialEnergy_of_lintegral_ne_top hf_pos_ne,
      TauCeti.potentialEnergy_of_integrable hf_int, integral_sub hD_int hw,
      integral_toReal hD.aemeasurable hae_D, ← EReal.coe_ennreal_toReal hD_top, EReal.coe_sub]

/-- **Standard-Gaussian KL decomposition of `expectedNegDiffEntropy`**: for any finite measure `μ`
and Markov kernel `U : Kernel X (EuclideanSpace ℝ ι)` such that `(x, u) ↦ ‖u‖ ^ 2` is integrable
under `μ ⊗ₘ U`, `expectedNegDiffEntropy μ U` equals the integrated relative entropy against
`multivariateGaussian 0 1` minus the quadratic moment and Gaussian log-normalizer. -/
theorem expectedNegDiffEntropy_eq_klDiv_sub {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [DecidableEq ι] (μ : Measure X) [IsFiniteMeasure μ] (U : Kernel X (EuclideanSpace ℝ ι))
    [IsMarkovKernel U] (hint : Integrable (fun p : X × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2) (μ ⊗ₘ U)) :
    expectedNegDiffEntropy μ U =
      ((∫⁻ x, klDiv (U x) (multivariateGaussian 0 1) ∂μ : ℝ≥0∞) : EReal) -
        ((2⁻¹ * ∫ p, ‖p.2‖ ^ 2 ∂(μ ⊗ₘ U) +
          2⁻¹ * totalMass μ * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) : ℝ) : EReal) := by
  let N₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  let D : X → ℝ≥0∞ := fun x ↦ klDiv (U x) N₀
  let w : X → ℝ := fun x ↦
    2⁻¹ * (∫ u, ‖u‖ ^ 2 ∂U x) + 2⁻¹ * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi)
  have hD_meas : Measurable D := ProbabilityTheory.Kernel.measurable_klDiv U (Kernel.const X N₀)
  have hlint_lt : ∫⁻ x, (∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂U x) ∂μ < ∞ := by
    rw [← Measure.lintegral_compProd (f := fun p : X × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (‖p.2‖ ^ 2)) (by fun_prop)]
    exact hint.lintegral_lt_top
  have hkern_meas : Measurable fun x ↦ ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂U x :=
    Measurable.lintegral_kernel_prod_right' (f := fun p : X × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (‖p.2‖ ^ 2)) (by fun_prop)
  have hae_lt : ∀ᵐ x ∂μ, ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂U x < ∞ :=
    ae_lt_top hkern_meas hlint_lt.ne
  have hae_memLp : ∀ᵐ x ∂μ, MemLp id 2 (U x) := hae_lt.mono fun x hx ↦
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun u ↦ sq_nonneg ‖u‖)).mpr hx⟩
  have hint' : Integrable (fun p : X × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2)
      ((Kernel.const Unit μ ⊗ₖ U.prodMkLeft Unit) ()) := by
    simpa [Measure.compProd] using hint
  have hw_kern_int : Integrable (fun x ↦ ∫ u, ‖u‖ ^ 2 ∂U x) μ := by
    simpa [Kernel.const_apply, Kernel.prodMkLeft_apply] using hint'.integral_compProd
  have hw_int : Integrable w μ := (hw_kern_int.const_mul 2⁻¹).add (integrable_const _)
  have hw_integral : ∫ x, w x ∂μ =
      2⁻¹ * ∫ p, ‖p.2‖ ^ 2 ∂(μ ⊗ₘ U) +
        2⁻¹ * totalMass μ * (Fintype.card ι : ℝ) * Real.log (2 * Real.pi) := by
    dsimp only [w]
    rw [integral_add (hw_kern_int.const_mul 2⁻¹) (integrable_const _), integral_const_mul,
      Measure.compProd, ProbabilityTheory.integral_compProd hint']
    simp only [Kernel.const_apply, Kernel.prodMkLeft_apply, integral_const, smul_eq_mul,
      totalMass_def]
    ring
  have hae_eq : ∀ᵐ x ∂μ, -diffEntropyEuclidean (U x) = (D x : EReal) - ((w x : ℝ) : EReal) :=
    hae_memLp.mono fun x hUx ↦ by
      have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add
        (P := U x) hUx 0 Matrix.PosDef.one
      have hquad : (∫ u, ⟪u - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (u - 0)⟫ ∂U x) =
          ∫ u, ‖u‖ ^ 2 ∂U x := integral_congr_ae (.of_forall fun u ↦ by
        dsimp only
        rw [sub_zero, show (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin u = u by
          ext i; simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq])
      have hw_eq : 2⁻¹ * ∫ u, ‖u‖ ^ 2 ∂U x +
          2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi)) = w x := by
        dsimp only [w]; ring
      rw [hquad, Matrix.det_one, Real.log_one, add_zero, hw_eq] at hbridge
      dsimp only [D, N₀]
      exact (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge).symm
  rw [expectedNegDiffEntropy_def]; dsimp only
  rw [ereal_lintegral_eq_of_ae_sub_integrable hD_meas hw_int hae_eq, hw_integral]

/-- Under finite control second moment on `μ ⊗ₘ U`, `expectedNegDiffEntropy μ U` is never `⊥`. -/
theorem expectedNegDiffEntropy_ne_bot {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (U : Kernel X (EuclideanSpace ℝ ι)) [IsMarkovKernel U]
    (hint : Integrable (fun p : X × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2) (μ ⊗ₘ U)) :
    expectedNegDiffEntropy μ U ≠ ⊥ := by
  classical
  rw [expectedNegDiffEntropy_eq_klDiv_sub μ U hint]
  set A : ℝ≥0∞ := ∫⁻ x, klDiv (U x) (multivariateGaussian 0 1) ∂μ
  rcases eq_or_ne A ∞ with htop | hfin
  · rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe]; simp
  · rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub]; exact EReal.coe_ne_bot _

/-- Closed-form evaluation of `expectedNegDiffEntropy μ U` when `U x` is a multivariate Gaussian
with state-dependent mean `meanFn x` and constant positive-definite covariance `S`. -/
theorem expectedNegDiffEntropy_const_cov_gaussian {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    [DecidableEq ι] (μ : Measure X) [IsFiniteMeasure μ] (U : Kernel X (EuclideanSpace ℝ ι))
    (meanFn : X → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hU : ∀ x, U x = multivariateGaussian (meanFn x) S) :
    expectedNegDiffEntropy μ U =
      ((-totalMass μ * 2⁻¹ *
        (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) : ℝ) : EReal) := by
  set c₀ : ℝ := 2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi)))
  have hg : ∀ x, -diffEntropyEuclidean (U x) = ((-c₀ : ℝ) : EReal) := fun x ↦ by
    rw [hU x, diffEntropyEuclidean_multivariateGaussian (meanFn x) hS, EReal.coe_neg]
  have hpos_eq : (∫⁻ x, (-diffEntropyEuclidean (U x)).toENNReal ∂μ) =
      ∫⁻ _, ENNReal.ofReal (-c₀) ∂μ := lintegral_congr fun x ↦ by simp [hg x]
  have hneg_eq : (∫⁻ x, (- -diffEntropyEuclidean (U x)).toENNReal ∂μ) =
      ∫⁻ _, ENNReal.ofReal c₀ ∂μ := lintegral_congr fun x ↦ by simp [hg x, ← EReal.coe_neg]
  have hpos_ne : ∫⁻ _, ENNReal.ofReal (-c₀) ∂μ ≠ ∞ := by
    rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
  rw [expectedNegDiffEntropy_def]; dsimp only
  simp only [hpos_eq, hneg_eq, hpos_ne, ↓reduceIte]
  have hpot := TauCeti.potentialEnergy_of_integrable (integrable_const (-c₀) (μ := μ))
  rw [TauCeti.potentialEnergy_of_lintegral_ne_top hpos_ne, neg_neg] at hpot
  rw [hpot, integral_const, smul_eq_mul, totalMass_def]; congr 1; ring

end MultivariateDiffEntropy

/-! ### 3. Variational and dynamical objective functionals -/

section ProblemFormulations

/-- Static unbalanced optimal transport objective functional
`J₁(p) = ∫ ‖x₂ - x₁‖² dp + γ KL(p₁ ‖ α) + γ KL(p₂ ‖ β)`. -/
noncomputable def uotObjective {d : ℕ} (ref : ReferenceGaussianPair d) (γ : ℝ)
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p) +
    ENNReal.ofReal γ * klDiv p.fst ref.α + ENNReal.ofReal γ * klDiv p.snd ref.β

/-- Definitional unfolding of `uotObjective`. -/
theorem uotObjective_def {d : ℕ} (ref : ReferenceGaussianPair d) (γ : ℝ)
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    uotObjective ref γ p =
      (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p) +
        ENNReal.ofReal γ * klDiv p.fst ref.α + ENNReal.ofReal γ * klDiv p.snd ref.β := rfl

@[simp, grind =]
theorem uotObjective_zero {d : ℕ} (ref : ReferenceGaussianPair d) (γ : ℝ) :
    uotObjective ref γ 0 = ENNReal.ofReal (γ * (ref.cα + ref.cβ)) := by
  rw [uotObjective_def]
  simp only [lintegral_zero_measure, Measure.fst_zero, Measure.snd_zero,
    ReferenceGaussianPair.klDiv_zero_α, ReferenceGaussianPair.klDiv_zero_β, zero_add]
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_mul hγ,
      ← ENNReal.ofReal_add (mul_nonneg hγ ref.hcα.le) (mul_nonneg hγ ref.hcβ.le), mul_add]
  · simp [ENNReal.ofReal_eq_zero.mpr hγ.le,
      ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg hγ.le (add_pos ref.hcα ref.hcβ).le)]

/-- Strict feasibility of the zero transport plan for `uotObjective`. -/
theorem uotObjective_zero_ne_top {d : ℕ} (ref : ReferenceGaussianPair d) (γ : ℝ) :
    uotObjective ref γ 0 ≠ ⊤ := by rw [uotObjective_zero]; exact ENNReal.ofReal_ne_top

/-- Real-valued formula for `uotObjective` when `HasFiniteSecondMoment p`, `0 ≤ γ`, and
`uotObjective ref γ p ≠ ⊤`. -/
theorem toReal_uotObjective {d : ℕ} (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 ≤ γ)
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) (hfin : uotObjective ref γ p ≠ ⊤) :
    (uotObjective ref γ p).toReal =
      (∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) + γ * (klDiv p.fst ref.α).toReal +
        γ * (klDiv p.snd ref.β).toReal := by
  have hcost_lint : ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p =
      ENNReal.ofReal (∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) :=
    (ofReal_integral_eq_lintegral_ofReal hp.integrable_norm_sub_sq
      (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hcost_nn : 0 ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [uotObjective_def, ENNReal.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero,
      hcost_lint, ENNReal.toReal_ofReal hcost_nn]; ring
  · rw [uotObjective_def] at hfin ⊢
    obtain ⟨h12, h3⟩ := ENNReal.add_ne_top.mp hfin
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp h12
    rw [ENNReal.toReal_add h12 h3, ENNReal.toReal_add h1 h2, hcost_lint,
      ENNReal.toReal_ofReal hcost_nn, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hγ_pos.le]

/-- Entropic unbalanced optimal transport objective functional
`J₃(p) = ∫ ‖x₂ - x₁‖² dp + σ KL(p ‖ α ⊗ β) + γ KL(p₁ ‖ α) + γ KL(p₂ ‖ β)`. -/
noncomputable def euotObjective {d : ℕ} (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p) +
    ENNReal.ofReal σ * klDiv p (ref.α.prod ref.β) +
    ENNReal.ofReal γ * klDiv p.fst ref.α + ENNReal.ofReal γ * klDiv p.snd ref.β

/-- Definitional unfolding of `euotObjective`. -/
theorem euotObjective_def {d : ℕ} (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    euotObjective ref σ γ p =
      (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p) +
        ENNReal.ofReal σ * klDiv p (ref.α.prod ref.β) +
        ENNReal.ofReal γ * klDiv p.fst ref.α + ENNReal.ofReal γ * klDiv p.snd ref.β := rfl

/-- Decomposition of `euotObjective` as `uotObjective` plus the joint entropic penalty. -/
theorem euotObjective_eq_uotObjective_add {d : ℕ} (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    euotObjective ref σ γ p =
      uotObjective ref γ p + ENNReal.ofReal σ * klDiv p (ref.α.prod ref.β) := by
  rw [euotObjective_def, uotObjective_def]; ac_rfl

@[simp, grind =]
theorem euotObjective_zero {d : ℕ} (ref : ReferenceGaussianPair d) (σ γ : ℝ) :
    euotObjective ref σ γ 0 =
      ENNReal.ofReal (γ * (ref.cα + ref.cβ)) + ENNReal.ofReal (σ * (ref.cα * ref.cβ)) := by
  rw [euotObjective_eq_uotObjective_add, uotObjective_zero, klDiv_zero_left,
    ← Set.univ_prod_univ, Measure.prod_prod, ReferenceGaussianPair.α_def,
    ReferenceGaussianPair.β_def, unbalancedGaussian_def, unbalancedGaussian_def,
    smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, ← ENNReal.ofReal_mul ref.hcα.le]
  rcases le_or_gt 0 σ with hσ | hσ
  · rw [← ENNReal.ofReal_mul hσ]
  · simp [ENNReal.ofReal_eq_zero.mpr hσ.le,
      ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg hσ.le (mul_pos ref.hcα ref.hcβ).le)]

/-- Evaluation of `euotObjective` at `p = 0` when `0 ≤ σ` and `0 ≤ γ`. -/
theorem euotObjective_zero_of_nonneg {d : ℕ} (ref : ReferenceGaussianPair d) {σ γ : ℝ}
    (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) :
    euotObjective ref σ γ 0 =
      ENNReal.ofReal (σ * (ref.cα * ref.cβ) + γ * (ref.cα + ref.cβ)) := by
  rw [euotObjective_zero, ← ENNReal.ofReal_add (mul_nonneg hγ (add_pos ref.hcα ref.hcβ).le)
    (mul_nonneg hσ (mul_pos ref.hcα ref.hcβ).le), add_comm]

/-- Discrete-time linear control system `x_{t+1} = A x_t + B u_t` with nonsingular state matrix `A`
on `EuclideanSpace ℝ (Fin d)` and control input space `EuclideanSpace ℝ (Fin d')`. -/
structure LinearControlSystem (d d' : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{d × d}`. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Control input matrix `B ∈ ℝ^{d × d'}`. -/
  B : Matrix (Fin d) (Fin d') ℝ
  /-- Nonsingularity (`det A` is a unit) of the state transition matrix `A`. -/
  hA : IsUnit A.det

/-- Standard trivial-input identity dynamics `x_{t+1} = x_t` (`A = 1`, `B = 0`). -/
def LinearControlSystem.std (d d' : ℕ) : LinearControlSystem d d' := ⟨1, 0, by simp⟩

/-- `LinearControlSystem d d'` is inhabited for all dimensions `d, d'`. -/
instance instInhabitedLinearControlSystem (d d' : ℕ) : Inhabited (LinearControlSystem d d') :=
  ⟨LinearControlSystem.std d d'⟩

/-- One-step state-control linear map `(x, u) ↦ A x + B u` on Euclidean spaces. -/
noncomputable def LinearControlSystem.stepMap {d d' : ℕ} (sys : LinearControlSystem d d')
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')) : EuclideanSpace ℝ (Fin d) :=
  sys.A.toEuclideanLin p.1 + sys.B.toEuclideanLin p.2

/-- Definitional unfolding of `LinearControlSystem.stepMap`. -/
theorem LinearControlSystem.stepMap_def {d d' : ℕ} (sys : LinearControlSystem d d') :
    sys.stepMap = fun p ↦ sys.A.toEuclideanLin p.1 + sys.B.toEuclideanLin p.2 := rfl

@[simp, grind =]
theorem LinearControlSystem.stepMap_apply {d d' : ℕ} (sys : LinearControlSystem d d')
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')) :
    sys.stepMap p = sys.A.toEuclideanLin p.1 + sys.B.toEuclideanLin p.2 := rfl

/-- `sys.stepMap` as a bundled continuous linear map on the product space. -/
noncomputable def LinearControlSystem.stepCLM {d d' : ℕ} (sys : LinearControlSystem d d') :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  sys.A.toEuclideanLin.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d'))) +
    sys.B.toEuclideanLin.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d')))

@[simp]
theorem LinearControlSystem.coe_stepCLM {d d' : ℕ} (sys : LinearControlSystem d d') :
    (sys.stepCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')) →
      EuclideanSpace ℝ (Fin d)) = sys.stepMap := rfl

@[fun_prop]
theorem LinearControlSystem.continuous_stepMap {d d' : ℕ} (sys : LinearControlSystem d d') :
    Continuous sys.stepMap := sys.stepCLM.continuous

@[fun_prop]
theorem LinearControlSystem.measurable_stepMap {d d' : ℕ} (sys : LinearControlSystem d d') :
    Measurable sys.stepMap := sys.continuous_stepMap.measurable

/-- Randomized feedback control policy `{U_t}_{t = 0}^{T - 2}` over horizon `T`. -/
abbrev ControlPolicy (d d' T : ℕ) :=
  Fin (T - 1) → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d'))

/-- Initial time index `0` in `Fin T` for a positive horizon `T`. -/
def initialIdx (T : ℕ) [NeZero T] : Fin T := ⟨0, NeZero.pos T⟩

/-- Terminal time index `T - 1` in `Fin T` for a positive horizon `T`. -/
def terminalIdx (T : ℕ) [NeZero T] : Fin T := ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.zero_lt_one⟩

/-- Current state index `s.val` in `Fin T` associated with control step `s : Fin (T - 1)`. -/
def stepCurrIdx {T : ℕ} (s : Fin (T - 1)) : Fin T := ⟨s.val, by omega⟩

/-- Next state index `s.val + 1` in `Fin T` associated with control step `s : Fin (T - 1)`. -/
def stepNextIdx {T : ℕ} (s : Fin (T - 1)) : Fin T := ⟨s.val + 1, by omega⟩

@[simp, grind =] theorem val_initialIdx (T : ℕ) [NeZero T] : (initialIdx T).val = 0 := rfl
@[simp, grind =] theorem val_terminalIdx (T : ℕ) [NeZero T] : (terminalIdx T).val = T - 1 := rfl
@[simp, grind =]
theorem val_stepCurrIdx {T : ℕ} (s : Fin (T - 1)) : (stepCurrIdx s).val = s.val := rfl
@[simp, grind =]
theorem val_stepNextIdx {T : ℕ} (s : Fin (T - 1)) : (stepNextIdx s).val = s.val + 1 := rfl

theorem initialIdx_eq_zero (T : ℕ) [NeZero T] : initialIdx T = 0 := rfl

/-- Auxiliary bounded-recursion helper for `stateTrajectory`. -/
noncomputable def stateTrajectoryAux {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) :
    (n : ℕ) → n < T → Measure (EuclideanSpace ℝ (Fin d))
  | 0, _ => p1
  | n + 1, hn =>
    ((stateTrajectoryAux sys p1 U n (by omega)) ⊗ₘ U ⟨n, by omega⟩).map sys.stepMap

/-- State measure trajectory `{π_t}_{t : Fin T}` induced from initial state measure `p1` and
control policy `U` via `π_{t+1} = (Ax + Bu)_# (π_t ⊗ₘ U_t)`. -/
noncomputable def stateTrajectory {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) (t : Fin T) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  stateTrajectoryAux sys p1 U t.val t.isLt

@[simp, grind =]
theorem stateTrajectory_zero {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) (h : 0 < T) :
    stateTrajectory sys p1 U ⟨0, h⟩ = p1 := by
  simp [stateTrajectory, stateTrajectoryAux]

@[simp, grind =]
theorem stateTrajectory_initialIdx {d d' T : ℕ} [NeZero T] (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) :
    stateTrajectory sys p1 U (initialIdx T) = p1 :=
  stateTrajectory_zero sys p1 U (NeZero.pos T)

/-- One-step recursion `π_{s+1} = (π_s ⊗ₘ U_s).map sys.stepMap` for `s : Fin (T - 1)`. -/
theorem stateTrajectory_succ {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) (s : Fin (T - 1)) :
    stateTrajectory sys p1 U (stepNextIdx s) =
      (stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s).map sys.stepMap := by
  simp [stateTrajectory, stepNextIdx, stepCurrIdx, stateTrajectoryAux]

/-- Proof-irrelevant `Fin` index form of `stateTrajectory_succ`. -/
theorem stateTrajectory_succ_mk {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) (s : Fin (T - 1))
    (h₁ : s.val + 1 < T) (h₀ : s.val < T) :
    stateTrajectory sys p1 U ⟨s.val + 1, h₁⟩ =
      (stateTrajectory sys p1 U ⟨s.val, h₀⟩ ⊗ₘ U s).map sys.stepMap :=
  stateTrajectory_succ sys p1 U s

@[simp, grind =]
theorem stateTrajectory_zero_init {d d' T : ℕ} (sys : LinearControlSystem d d')
    (U : ControlPolicy d d' T) (t : Fin T) : stateTrajectory sys 0 U t = 0 := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => exact stateTrajectory_zero sys 0 U hn
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    rw [stateTrajectory_succ_mk sys 0 U s hn (by omega), ih (by omega), Measure.compProd_zero_left,
      Measure.map_zero]

/-- If `p1` is `SFinite` and every `U s` is a Markov kernel, then every state measure along
`stateTrajectory` is `SFinite` and preserves the `ℝ≥0∞` total mass `p1 Set.univ`. -/
theorem stateTrajectory_univ_eq {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) [SFinite p1] (U : ControlPolicy d d' T)
    (hU : ∀ s : Fin (T - 1), IsMarkovKernel (U s)) (t : Fin T) :
    stateTrajectory sys p1 U t Set.univ = p1 Set.univ := by
  suffices ∀ (n : ℕ) (hn : n < T), SFinite (stateTrajectory sys p1 U ⟨n, hn⟩) ∧
      stateTrajectory sys p1 U ⟨n, hn⟩ Set.univ = p1 Set.univ from (this t.val t.isLt).2
  intro n
  induction n with
  | zero =>
    intro hn
    rw [stateTrajectory_zero]
    exact ⟨inferInstance, rfl⟩
  | succ n ih =>
    intro hn
    let s : Fin (T - 1) := ⟨n, by omega⟩
    obtain ⟨hsf, huniv⟩ := ih (by omega)
    have := hU s
    rw [stateTrajectory_succ_mk sys p1 U s hn (by omega)]
    refine ⟨inferInstance, ?_⟩
    rw [Measure.map_apply sys.measurable_stepMap MeasurableSet.univ, Set.preimage_univ,
      Measure.compProd_apply_univ, huniv]

/-- Every state measure along `stateTrajectory` is finite when `p1` is finite and `U` is Markov. -/
theorem isFiniteMeasure_stateTrajectory {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p1] (U : ControlPolicy d d' T)
    (hU : ∀ s : Fin (T - 1), IsMarkovKernel (U s)) (t : Fin T) :
    IsFiniteMeasure (stateTrajectory sys p1 U t) :=
  ⟨stateTrajectory_univ_eq sys p1 U hU t ▸ measure_lt_top p1 Set.univ⟩

/-- Conservation of real-valued total mass `totalMass` along `stateTrajectory` under Markov
control kernels. -/
theorem totalMass_stateTrajectory {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) [SFinite p1] (U : ControlPolicy d d' T)
    (hU : ∀ s : Fin (T - 1), IsMarkovKernel (U s)) (t : Fin T) :
    totalMass (stateTrajectory sys p1 U t) = totalMass p1 := by
  simp [totalMass_def, measureReal_def, stateTrajectory_univ_eq sys p1 U hU t]

/-- Admissibility predicate `(p1, U) ∈ 𝒰` for the unbalanced density control problem: Markov
control kernels, finite second state moments across the horizon, and integrable quadratic control
effort at every step. -/
structure IsAdmissibleUDC {d d' T : ℕ} (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) : Prop where
  /-- Each control kernel `U s` is a Markov kernel. -/
  markov : ∀ s : Fin (T - 1), IsMarkovKernel (U s)
  /-- Every state measure `π_t` along the horizon has finite second moment. -/
  state_mem : ∀ t : Fin T, HasFiniteSecondMoment (stateTrajectory sys p1 U t)
  /-- Quadratic control effort `‖u‖ ^ 2` is integrable under `π_s ⊗ₘ U_s` at each step `s`. -/
  control_integrable : ∀ s : Fin (T - 1),
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦ ‖p.2‖ ^ 2)
      (stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)

/-- Convenient constructor for `IsAdmissibleUDC`: finite second moment of `p1`, Markov kernels,
and step-wise control square-integrability automatically propagate `HasFiniteSecondMoment` to all
state measures `π_t` (`t : Fin T`). -/
theorem IsAdmissibleUDC.of_init {d d' T : ℕ} {sys : LinearControlSystem d d'}
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hinit : HasFiniteSecondMoment p1)
    (hmarkov : ∀ s : Fin (T - 1), IsMarkovKernel (U s))
    (hctrl : ∀ s : Fin (T - 1),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦ ‖p.2‖ ^ 2)
        (stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) :
    IsAdmissibleUDC sys p1 U := by
  refine ⟨hmarkov, ?_, hctrl⟩
  intro ⟨n, hn⟩
  induction n with
  | zero => rw [stateTrajectory_zero]; exact hinit
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    have hcurr : HasFiniteSecondMoment (stateTrajectory sys p1 U (stepCurrIdx s)) :=
      ih (by omega)
    have := hcurr.isFiniteMeasure
    have := hmarkov s
    set μs := stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s
    have hfst_eq : μs.fst = stateTrajectory sys p1 U (stepCurrIdx s) :=
      Measure.fst_compProd (μ := stateTrajectory sys p1 U (stepCurrIdx s)) (κ := U s)
    have hmem_fst : MemLp Prod.fst 2 μs := by
      have h := hcurr.memLp_two
      rw [← hfst_eq] at h
      exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp h
    have hmem_snd : MemLp Prod.snd 2 μs :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (hctrl s)
    have hmem_step : MemLp sys.stepMap 2 μs :=
      (sys.A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hmem_fst).add
        (sys.B.toEuclideanLin.toContinuousLinearMap.comp_memLp' hmem_snd)
    have hfin_map : IsFiniteMeasure (μs.map sys.stepMap) := inferInstance
    rw [stateTrajectory_succ_mk sys p1 U s hn (by omega)]
    exact ⟨hfin_map,
      (memLp_map_measure_iff aestronglyMeasurable_id sys.measurable_stepMap.aemeasurable).mpr
        hmem_step⟩

/-- Constant standard-Gaussian Markov control policy `x ↦ N(0, I)` across the horizon. -/
noncomputable def stdGaussianPolicy (d d' T : ℕ) : ControlPolicy d d' T :=
  fun _ ↦ Kernel.const (EuclideanSpace ℝ (Fin d)) (multivariateGaussian 0 1)

/-- Pairing any finite-second-moment initial measure `p1` with `stdGaussianPolicy` yields an
admissible UDC pair. -/
theorem isAdmissibleUDC_stdGaussianPolicy {d d' T : ℕ} (sys : LinearControlSystem d d')
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} (hp1 : HasFiniteSecondMoment p1) :
    IsAdmissibleUDC sys p1 (stdGaussianPolicy d d' T) := by
  have := hp1.isFiniteMeasure
  have hmarkov : ∀ s : Fin (T - 1), IsMarkovKernel (stdGaussianPolicy d d' T s) := fun s ↦ by
    change IsMarkovKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) (multivariateGaussian 0 1))
    infer_instance
  refine IsAdmissibleUDC.of_init hp1 hmarkov fun s ↦ ?_
  have := isFiniteMeasure_stateTrajectory sys p1 (stdGaussianPolicy d d' T) hmarkov
    (stepCurrIdx s)
  rw [stdGaussianPolicy, Measure.compProd_const]
  simpa only [one_mul] using
    (integrable_const (1 : ℝ) (μ := stateTrajectory sys p1 (stdGaussianPolicy d d' T)
      (stepCurrIdx s))).mul_prod (hasFiniteSecondMoment_multivariateGaussian 0 1).integrable_norm_sq

/-- Nonemptiness of the admissible UDC policy class `𝒰` (witnessed with positive-mass Gaussian
initial law `multivariateGaussian 0 1` and `stdGaussianPolicy`). -/
theorem admissibleUDC_nonempty {d d' T : ℕ} (sys : LinearControlSystem d d') :
    ∃ (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T),
      IsAdmissibleUDC sys p1 U ∧ 0 < totalMass p1 :=
  ⟨multivariateGaussian 0 1, stdGaussianPolicy d d' T,
    isAdmissibleUDC_stdGaussianPolicy sys (hasFiniteSecondMoment_multivariateGaussian 0 1),
    by simp⟩

/-- Unbalanced density control objective functional
`J₂(p1, U) = ∑_{t=1}^{T-1} ∫ ‖u‖² d(π_t ⊗ₘ U_t) + γ KL(p1 ‖ α) + γ KL(π_T ‖ β)`. -/
noncomputable def udcObjective {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) (p1 : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ControlPolicy d d' T) : ℝ≥0∞ :=
  (∑ s : Fin (T - 1),
      ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) +
    ENNReal.ofReal γ * klDiv p1 ref.α +
    ENNReal.ofReal γ * klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β

/-- Definitional unfolding of `udcObjective`. -/
theorem udcObjective_def {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) (p1 : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ControlPolicy d d' T) :
    udcObjective ref sys γ p1 U =
      (∑ s : Fin (T - 1),
          ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) +
        ENNReal.ofReal γ * klDiv p1 ref.α +
        ENNReal.ofReal γ * klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β := rfl

@[simp, grind =]
theorem udcObjective_zero_init {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) (U : ControlPolicy d d' T) :
    udcObjective ref sys γ 0 U = ENNReal.ofReal (γ * (ref.cα + ref.cβ)) := by
  rw [udcObjective_def]
  simp only [stateTrajectory_zero_init, Measure.compProd_zero_left, lintegral_zero_measure,
    Finset.sum_const_zero, ReferenceGaussianPair.klDiv_zero_α, ReferenceGaussianPair.klDiv_zero_β,
    zero_add]
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_mul hγ,
      ← ENNReal.ofReal_add (mul_nonneg hγ ref.hcα.le) (mul_nonneg hγ ref.hcβ.le), mul_add]
  · simp [ENNReal.ofReal_eq_zero.mpr hγ.le,
      ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg hγ.le (add_pos ref.hcα ref.hcβ).le)]

/-- Real-valued formula for `udcObjective` on an admissible pair `(p1, U)` when `0 ≤ γ` and
`udcObjective ref sys γ p1 U ≠ ⊤`. -/
theorem toReal_udcObjective {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 ≤ γ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) (hfin : udcObjective ref sys γ p1 U ≠ ⊤) :
    (udcObjective ref sys γ p1 U).toReal =
      (∑ s : Fin (T - 1), ∫ p, ‖p.2‖ ^ 2 ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) +
        γ * (klDiv p1 ref.α).toReal +
        γ * (klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β).toReal := by
  have hsum_eq : (∑ s : Fin (T - 1),
      ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) =
      ENNReal.ofReal (∑ s : Fin (T - 1),
        ∫ p, ‖p.2‖ ^ 2 ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun s _ ↦
      (ofReal_integral_eq_lintegral_ofReal (hadm.control_integrable s)
        (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hsum_nn : 0 ≤ ∑ s : Fin (T - 1),
      ∫ p, ‖p.2‖ ^ 2 ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) :=
    Finset.sum_nonneg fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [udcObjective_def, ENNReal.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero, hsum_eq,
      ENNReal.toReal_ofReal hsum_nn]
    ring
  · rw [udcObjective_def] at hfin ⊢
    obtain ⟨h12, h3⟩ := ENNReal.add_ne_top.mp hfin
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp h12
    rw [ENNReal.toReal_add h12 h3, ENNReal.toReal_add h1 h2, hsum_eq,
      ENNReal.toReal_ofReal hsum_nn, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hγ_pos.le]

/-- Maximum-entropy unbalanced density control objective functional `J₄(p1, U)` combining
quadratic control effort, `-ε` times conditional differential entropy, and endpoint KL penalties. -/
noncomputable def maxEntUDCObjective {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (ε γ : ℝ) (p1 : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ControlPolicy d d' T) : EReal :=
  (∑ s : Fin (T - 1),
    (((∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) :
        ℝ≥0∞) : EReal) +
      (ε : EReal) * expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s))) +
    ((ENNReal.ofReal γ * klDiv p1 ref.α : ℝ≥0∞) : EReal) +
    ((ENNReal.ofReal γ * klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `maxEntUDCObjective`. -/
theorem maxEntUDCObjective_def {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (ε γ : ℝ) (p1 : Measure (EuclideanSpace ℝ (Fin d)))
    (U : ControlPolicy d d' T) :
    maxEntUDCObjective ref sys ε γ p1 U =
      (∑ s : Fin (T - 1),
        (((∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) :
            ℝ≥0∞) : EReal) +
          (ε : EReal) *
            expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s))) +
        ((ENNReal.ofReal γ * klDiv p1 ref.α : ℝ≥0∞) : EReal) +
        ((ENNReal.ofReal γ * klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β : ℝ≥0∞) :
          EReal) := rfl

@[simp, grind =]
theorem maxEntUDCObjective_zero_init {d d' T : ℕ} [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (ε γ : ℝ) (U : ControlPolicy d d' T) :
    maxEntUDCObjective ref sys ε γ 0 U =
      ((ENNReal.ofReal (γ * (ref.cα + ref.cβ)) : ℝ≥0∞) : EReal) := by
  have hudc := udcObjective_zero_init ref sys γ U
  rw [udcObjective_def] at hudc
  simp only [stateTrajectory_zero_init, Measure.compProd_zero_left, lintegral_zero_measure,
    Finset.sum_const_zero, zero_add] at hudc
  rw [maxEntUDCObjective_def]
  simp only [stateTrajectory_zero_init, Measure.compProd_zero_left, lintegral_zero_measure,
    EReal.coe_ennreal_zero, expectedNegDiffEntropy_zero_measure, mul_zero, add_zero,
    Finset.sum_const_zero, zero_add]
  rw [← EReal.coe_ennreal_add, hudc]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  intro h
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [hb] at h
  · lift a to ℝ using ⟨ha_top, ha⟩
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · simp at h
    · lift b to ℝ using ⟨hb_top, hb⟩
      rw [← EReal.coe_add] at h
      exact EReal.coe_ne_bot (a + b) h

private lemma ereal_add_assoc_of_ne_bot {a b c : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥) :
    a + b + c = a + (b + c) := by
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [hb, hc, ereal_add_ne_bot hb hc]
  · lift a to ℝ using ⟨ha_top, ha⟩
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · simp [hc]
    · lift b to ℝ using ⟨hb_top, hb⟩
      rcases eq_or_ne c ⊤ with rfl | hb_c
      · simp [← EReal.coe_add]
      · lift c to ℝ using ⟨hb_c, hc⟩; simp [← EReal.coe_add, add_assoc]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_sum_add_distrib_of_ne_bot {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) (hg : ∀ i ∈ s, g i ≠ ⊥) :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, g i ≠ ⊥ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_f := ereal_sum_ne_bot s hfs
    have hsum_g := ereal_sum_ne_bot s hgs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih hfs hgs,
      ereal_add_assoc_of_ne_bot hfa hga (ereal_add_ne_bot hsum_f hsum_g),
      ← ereal_add_assoc_of_ne_bot hga hsum_f hsum_g, add_comm (g a) (∑ i ∈ s, f i),
      ereal_add_assoc_of_ne_bot hsum_f hga hsum_g,
      ← ereal_add_assoc_of_ne_bot hfa hsum_f (ereal_add_ne_bot hga hsum_g)]

private lemma ereal_coe_mul_ne_bot {ε : ℝ} (hε : 0 ≤ ε) {x : EReal} (hx : x ≠ ⊥) :
    (ε : EReal) * x ≠ ⊥ := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · rcases eq_or_ne x ⊤ with rfl | hx_top
    · rw [EReal.coe_mul_top_of_pos hε_pos]; simp
    · lift x to ℝ using ⟨hx_top, hx⟩; rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_coe_mul_sum_of_ne_bot {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε)
    {f : ι → EReal} (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (∑ i ∈ s, (ε : EReal) * f i) = (ε : EReal) * (∑ i ∈ s, f i) := by
  classical
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum := ereal_sum_ne_bot s hfs
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih hfs]
      rcases eq_or_ne (f a) ⊤ with htop_a | hfin_a
      · rw [htop_a, EReal.coe_mul_top_of_pos hε_pos, EReal.top_add_of_ne_bot hsum,
          EReal.coe_mul_top_of_pos hε_pos,
          EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot hε_pos.le hsum)]
      · lift f a to ℝ using ⟨hfin_a, hfa⟩ with ra
        rcases eq_or_ne (∑ i ∈ s, f i) ⊤ with htop_s | hfin_s
        · rw [htop_s, EReal.add_top_of_ne_bot (EReal.coe_ne_bot ra),
            EReal.coe_mul_top_of_pos hε_pos, ← EReal.coe_mul,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        · lift (∑ i ∈ s, f i) to ℝ using ⟨hfin_s, hsum⟩ with rs
          simp [← EReal.coe_mul, ← EReal.coe_add, mul_add]

/-- **Decomposition `J₄ = J₂ + ε ∑ (-H)` on `IsAdmissibleUDC`**: for any admissible UDC pair
`(p1, U)` and `0 ≤ ε`, `maxEntUDCObjective` splits cleanly into `(udcObjective : EReal)` plus
`ε` times the sum of `expectedNegDiffEntropy` over the control horizon, and is never `⊥`. -/
theorem maxEntUDCObjective_eq_udcObjective_add {d d' T : ℕ} [NeZero T]
    (ref : ReferenceGaussianPair d) (sys : LinearControlSystem d d') {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) :
    maxEntUDCObjective ref sys ε γ p1 U =
      (udcObjective ref sys γ p1 U : EReal) +
        (ε : EReal) * ∑ s : Fin (T - 1),
          expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s) := by
  have hent_ne_bot : ∀ s : Fin (T - 1),
      expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s) ≠ ⊥ := fun s ↦ by
    have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure
    have := hadm.markov s
    exact expectedNegDiffEntropy_ne_bot _ _ (hadm.control_integrable s)
  have hf_ne_bot : ∀ s ∈ (Finset.univ : Finset (Fin (T - 1))),
      (((∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) :
        ℝ≥0∞) : EReal)) ≠ ⊥ := fun _ _ ↦ EReal.coe_ennreal_ne_bot _
  have hg_ne_bot : ∀ s ∈ (Finset.univ : Finset (Fin (T - 1))),
      (ε : EReal) * expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s) ≠ ⊥ :=
    fun s _ ↦ ereal_coe_mul_ne_bot hε (hent_ne_bot s)
  have hcast_sum : (∑ s : Fin (T - 1),
      (((∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) :
        ℝ≥0∞) : EReal))) =
      (((∑ s : Fin (T - 1),
        ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) :
        ℝ≥0∞) : EReal) := by
    classical
    induction (Finset.univ : Finset (Fin (T - 1))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]
  rw [maxEntUDCObjective_def, ereal_sum_add_distrib_of_ne_bot Finset.univ hf_ne_bot hg_ne_bot,
    ereal_coe_mul_sum_of_ne_bot Finset.univ hε (fun s _ ↦ hent_ne_bot s), hcast_sum,
    udcObjective_def, EReal.coe_ennreal_add, EReal.coe_ennreal_add]
  set C := (((∑ s : Fin (T - 1),
      ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s)) :
      ℝ≥0∞) : EReal)
  set E := (ε : EReal) * ∑ s : Fin (T - 1),
    expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s)
  set K₁ := ((ENNReal.ofReal γ * klDiv p1 ref.α : ℝ≥0∞) : EReal)
  set K₂ := ((ENNReal.ofReal γ * klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β :
      ℝ≥0∞) : EReal)
  have hC : C ≠ ⊥ := EReal.coe_ennreal_ne_bot _
  have hE : E ≠ ⊥ := ereal_coe_mul_ne_bot hε (ereal_sum_ne_bot Finset.univ fun s _ ↦ hent_ne_bot s)
  have hkl₁ : K₁ ≠ ⊥ := EReal.coe_ennreal_ne_bot _
  have hkl₂ : K₂ ≠ ⊥ := EReal.coe_ennreal_ne_bot _
  rw [ereal_add_assoc_of_ne_bot hC hE hkl₁, add_comm E K₁,
    ← ereal_add_assoc_of_ne_bot hC hkl₁ hE,
    ereal_add_assoc_of_ne_bot (ereal_add_ne_bot hC hkl₁) hE hkl₂, add_comm E K₂,
    ← ereal_add_assoc_of_ne_bot (ereal_add_ne_bot hC hkl₁) hkl₂ hE]

/-- On any admissible UDC pair `(p1, U)` with `0 ≤ ε`, `maxEntUDCObjective` expresses its
quadratic control effort via the Bochner integral `∫ p, ‖p.2‖ ^ 2`. -/
theorem maxEntUDCObjective_eq_bochner_sum_add {d d' T : ℕ} [NeZero T]
    (ref : ReferenceGaussianPair d) (sys : LinearControlSystem d d') (ε γ : ℝ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) :
    maxEntUDCObjective ref sys ε γ p1 U =
      (∑ s : Fin (T - 1),
        (((∫ p, ‖p.2‖ ^ 2 ∂(stateTrajectory sys p1 U (stepCurrIdx s) ⊗ₘ U s) : ℝ) : EReal) +
          (ε : EReal) *
            expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s))) +
        ((ENNReal.ofReal γ * klDiv p1 ref.α : ℝ≥0∞) : EReal) +
        ((ENNReal.ofReal γ * klDiv (stateTrajectory sys p1 U (terminalIdx T)) ref.β : ℝ≥0∞) :
          EReal) := by
  rw [maxEntUDCObjective_def]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hadm.control_integrable s)
    (.of_forall fun _ ↦ sq_nonneg _), EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- On any admissible UDC pair `(p1, U)` with `0 ≤ ε`, `maxEntUDCObjective` is never `⊥`. -/
theorem maxEntUDCObjective_ne_bot {d d' T : ℕ} [NeZero T]
    (ref : ReferenceGaussianPair d) (sys : LinearControlSystem d d') {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) :
    maxEntUDCObjective ref sys ε γ p1 U ≠ ⊥ := by
  rw [maxEntUDCObjective_eq_udcObjective_add ref sys hε γ hadm]
  refine ereal_add_ne_bot (EReal.coe_ennreal_ne_bot _) (ereal_coe_mul_ne_bot hε ?_)
  refine ereal_sum_ne_bot Finset.univ fun s _ ↦ ?_
  have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure
  have := hadm.markov s
  exact expectedNegDiffEntropy_ne_bot _ _ (hadm.control_integrable s)

end ProblemFormulations

end Papers.arxiv_2605_04246
