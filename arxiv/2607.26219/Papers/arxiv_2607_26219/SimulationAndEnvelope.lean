module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_26219.Defs
public import Papers.arxiv_2607_26219.OrthogonalityAndInvariance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Retrospective Orthogonal Design: Simulation Study, Rao Bound, and Operating Envelope

This module formalizes Section 4 of Lawrence V. Fulton, Christopher P. Fulton, Arvind Sharma,
and Aleksandar Tomić, *Retrospective Orthogonal Design: Response-Surface Reconstruction from
Observational Data* (`arXiv:2607.26219v1`) under standard Lean axioms:

* **Section 4 simulation DGPs and hurdle expectation** (`\label{sec-simulation-results}`,
  Table 1 `\label{tbl-dgp}`): the `6,480`-condition simulation count (`simConditionCount_eq`),
  nine DGP surfaces (`dgpLinearMean` through `dgpBumpMean` using canonical `Real.softplus` and
  `Real.sigmoid`), exact log-normal correction identity, and measure-theoretic conditional
  expectation `dgpHurdleObs_conditional_expectation` derived directly from
  `HasLaw u (uniformMeasure 0 1) P`, `HasLaw η (gaussianReal 0 1) P`, and `IndepFun u η P`.
* **Simulation correlation grid**: lexicographic pair-decay
  correlation matrices `simCorrMatrix k ρ`, symmetry, unit diagonal, strict diagonal dominance
  positive definiteness for `|ρ| ≤ 1 / 2`, and explicit `L D Lᵀ` positive-definiteness proofs
  across all 12 simulation conditions `k ∈ {3, 4, 5, 6}`, `ρ ∈ {0, 2 / 5, 4 / 5}`.
* **Rao strength-4 orthogonal array bound**: combinatorial
  proof of `raoLowerBound_le_card_rows` from `Matrix.IsOrthogonalArray` at strength `4` via
  degree-`≤ 2` Helmert tensor-product contrast vectors.
* **Canonical analyst operating envelope** (`\label{sec-operator-envelope}`, Table 4
  `\label{tbl-rao-corr}`): canonical Loewner ordering (`MatrixOrder`), relative information matrix
  `relativeInfoMatrix M₀ M_Sigma = M₀^{-1/2} M_Sigma M₀^{-1/2}` via `Matrix.posSemidefRpow`,
  minimum-eigenvalue equivalence via `Matrix.IsHermitian.minEigenvalue`, expected information
  matrix bridged to `ProbabilityTheory.infoMatrix` and `ProbabilityTheory.secondMomentMatrix`,
  equicorrelated spectrum `λ_min(Matrix.equicorr (Fin p) ρ) = 1 - ρ` (`equicorr_minEigenvalue`),
  and verification of all 16 × 3 × 2 Table 4 entries.

## Source correspondence

* `arXiv:2607.26219v1`, Section 4, Table 1,
  Section 4.4, and Table 4.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_26219

/-! ### Section 4: Simulation Grid, DGP Surfaces, and Hurdle Conditional Mean -/

/-- Total number of planned simulation conditions across `k ∈ {3, 4, 5, 6}`,
`n ∈ {0.5k, 2.5k, 10k, 50k, 150k, 500k}`, `ρ ∈ {0, 0.4, 0.8}`, `9` DGPs, and `10` replications. -/
theorem simConditionCount_eq : 4 * 6 * 3 * 9 * 10 = 6480 := by decide

/-! #### Conditional Mean Surfaces of the Nine Simulation DGPs -/

/-- Linear DGP (`LINEAR`): $\mu_{\mathrm{LINEAR}}(x_1, x_2) = 3 x_1 + 2 x_2$. -/
def dgpLinearMean (x₁ x₂ : ℝ) : ℝ := 3 * x₁ + 2 * x₂

theorem dgpLinearMean_def (x₁ x₂ : ℝ) : dgpLinearMean x₁ x₂ = 3 * x₁ + 2 * x₂ := by rfl

/-- Quadratic DGP (`QUAD`):
$\mu_{\mathrm{QUAD}}(x_1, x_2) = 3 x_1 + 2 x_2 + 1.5 x_1 x_2 + x_1^2$. -/
noncomputable def dgpQuadMean (x₁ x₂ : ℝ) : ℝ :=
  3 * x₁ + 2 * x₂ + (3 / 2) * x₁ * x₂ + x₁ ^ 2

theorem dgpQuadMean_def (x₁ x₂ : ℝ) :
    dgpQuadMean x₁ x₂ = 3 * x₁ + 2 * x₂ + (3 / 2) * x₁ * x₂ + x₁ ^ 2 := by rfl

/-- Log-saturation DGP (`LOGSAT`):
$\mu_{\mathrm{LOGSAT}}(x_1, x_2, x_3) = 3\,\mathrm{softplus}(x_1) + 2\,\mathrm{softplus}(x_2) +
0.5 x_3$. -/
noncomputable def dgpLogsatMean (x₁ x₂ x₃ : ℝ) : ℝ :=
  3 * Real.softplus x₁ + 2 * Real.softplus x₂ + (1 / 2) * x₃

theorem dgpLogsatMean_def (x₁ x₂ x₃ : ℝ) :
    dgpLogsatMean x₁ x₂ x₃ = 3 * Real.softplus x₁ + 2 * Real.softplus x₂ + (1 / 2) * x₃ := by rfl

/-- Exponential-growth DGP (`EXP`):
$\mu_{\mathrm{EXP}}(x_1, x_2, x_3) = 2\exp(0.35 x_1) + 1.5\exp(0.25 x_2) + 0.5 x_3$. -/
noncomputable def dgpExpMean (x₁ x₂ x₃ : ℝ) : ℝ :=
  2 * Real.exp ((7 / 20) * x₁) + (3 / 2) * Real.exp ((1 / 4) * x₂) + (1 / 2) * x₃

theorem dgpExpMean_def (x₁ x₂ x₃ : ℝ) :
    dgpExpMean x₁ x₂ x₃ =
      2 * Real.exp ((7 / 20) * x₁) + (3 / 2) * Real.exp ((1 / 4) * x₂) + (1 / 2) * x₃ := by rfl

/-- Piecewise-linear DGP (`PIECEWISE`):
$\mu_{\mathrm{PIECEWISE}}(x_1, x_2, x_3) = 1.5 x_1 + 2.5\max(x_1 - 0.5, 0) -
\max(-x_2 - 0.25, 0) + 0.5 x_3$. -/
noncomputable def dgpPiecewiseMean (x₁ x₂ x₃ : ℝ) : ℝ :=
  (3 / 2) * x₁ + (5 / 2) * max (x₁ - 1 / 2) 0 - max (-x₂ - 1 / 4) 0 + (1 / 2) * x₃

theorem dgpPiecewiseMean_def (x₁ x₂ x₃ : ℝ) :
    dgpPiecewiseMean x₁ x₂ x₃ =
      (3 / 2) * x₁ + (5 / 2) * max (x₁ - 1 / 2) 0 - max (-x₂ - 1 / 4) 0 + (1 / 2) * x₃ := by rfl

/-- Strong-threshold DGP (`THRESHOLD`):
$\mu_{\mathrm{THRESHOLD}}(x_1, x_2) = 3.0\,\mathbf{1}(x_1 > 0) + 2.5\,\mathbf{1}(x_2 > 0) +
2.0\,\mathbf{1}(x_1 > 0)\mathbf{1}(x_2 > 0)$. -/
noncomputable def dgpThresholdMean (x₁ x₂ : ℝ) : ℝ :=
  (if 0 < x₁ then 3 else 0) + (if 0 < x₂ then (5 / 2) else 0) +
    (if 0 < x₁ ∧ 0 < x₂ then 2 else 0)

theorem dgpThresholdMean_def (x₁ x₂ : ℝ) :
    dgpThresholdMean x₁ x₂ =
      (if 0 < x₁ then 3 else 0) + (if 0 < x₂ then (5 / 2) else 0) +
        (if 0 < x₁ ∧ 0 < x₂ then 2 else 0) := by rfl

theorem dgpThresholdMean_of_pos_pos {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) :
    dgpThresholdMean x₁ x₂ = 15 / 2 := by
  simp only [dgpThresholdMean_def, h₁, h₂, and_self, ↓reduceIte]; norm_num

theorem dgpThresholdMean_of_nonpos_nonpos {x₁ x₂ : ℝ} (h₁ : x₁ ≤ 0) (h₂ : x₂ ≤ 0) :
    dgpThresholdMean x₁ x₂ = 0 := by
  simp [dgpThresholdMean_def, not_lt.mpr h₁, not_lt.mpr h₂]

/-- Two-part hurdle DGP (`HURDLE`) positive-regime probability:
$p_+(x_1, x_2, x_3) = \mathrm{sigmoid}(x_1 - 0.75 x_2 + 0.5 x_3)$. -/
noncomputable def dgpHurdleProb (x₁ x₂ x₃ : ℝ) : ℝ :=
  Real.sigmoid (x₁ - (3 / 4) * x₂ + (1 / 2) * x₃)

theorem dgpHurdleProb_def (x₁ x₂ x₃ : ℝ) :
    dgpHurdleProb x₁ x₂ x₃ = Real.sigmoid (x₁ - (3 / 4) * x₂ + (1 / 2) * x₃) := by rfl

theorem dgpHurdleProb_pos (x₁ x₂ x₃ : ℝ) : 0 < dgpHurdleProb x₁ x₂ x₃ := Real.sigmoid_pos _

theorem dgpHurdleProb_lt_one (x₁ x₂ x₃ : ℝ) : dgpHurdleProb x₁ x₂ x₃ < 1 := Real.sigmoid_lt_one _

theorem dgpHurdleProb_mem_Ioo (x₁ x₂ x₃ : ℝ) : dgpHurdleProb x₁ x₂ x₃ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Two-part hurdle DGP (`HURDLE`) positive-regime scale:
$\mu_+(x_1, x_2) = \exp(0.50 + 0.55 x_1 + 0.25 x_2)$. -/
noncomputable def dgpHurdleMuPos (x₁ x₂ : ℝ) : ℝ :=
  Real.exp (1 / 2 + (11 / 20) * x₁ + (1 / 4) * x₂)

theorem dgpHurdleMuPos_def (x₁ x₂ : ℝ) :
    dgpHurdleMuPos x₁ x₂ = Real.exp (1 / 2 + (11 / 20) * x₁ + (1 / 4) * x₂) := by rfl

theorem dgpHurdleMuPos_pos (x₁ x₂ : ℝ) : 0 < dgpHurdleMuPos x₁ x₂ := Real.exp_pos _

/-- Two-part hurdle DGP (`HURDLE`) observation realization:
$y = \mathbf{1}(u < p_+) \mu_+ \exp(0.30\eta - 0.045) + 0.25\varepsilon$. -/
noncomputable def dgpHurdleObs (x₁ x₂ x₃ u η ε : ℝ) : ℝ :=
  (if u < dgpHurdleProb x₁ x₂ x₃ then 1 else 0) * dgpHurdleMuPos x₁ x₂ *
      Real.exp ((3 / 10) * η - 9 / 200) +
    (1 / 4) * ε

theorem dgpHurdleObs_def (x₁ x₂ x₃ u η ε : ℝ) :
    dgpHurdleObs x₁ x₂ x₃ u η ε =
      (if u < dgpHurdleProb x₁ x₂ x₃ then 1 else 0) * dgpHurdleMuPos x₁ x₂ *
          Real.exp ((3 / 10) * η - 9 / 200) +
        (1 / 4) * ε := by rfl

/-- XOR interaction DGP (`XOR`) conditional mean surface:
$\mu_{\mathrm{XOR}}(x_1, x_2, x_3) = 4.0\,\mathbf{1}\{\mathrm{sign}(x_1) = \mathrm{sign}(x_2)\} -
2.0 + 0.5 x_3$. -/
noncomputable def dgpXorMean (x₁ x₂ x₃ : ℝ) : ℝ :=
  4 * (if (0 < x₁ ∧ 0 < x₂) ∨ (x₁ < 0 ∧ x₂ < 0) ∨ (x₁ = 0 ∧ x₂ = 0) then 1 else 0) -
    2 + (1 / 2) * x₃

theorem dgpXorMean_def (x₁ x₂ x₃ : ℝ) :
    dgpXorMean x₁ x₂ x₃ =
      4 * (if (0 < x₁ ∧ 0 < x₂) ∨ (x₁ < 0 ∧ x₂ < 0) ∨ (x₁ = 0 ∧ x₂ = 0) then 1 else 0) -
        2 + (1 / 2) * x₃ := by rfl

theorem dgpXorMean_of_pos_pos {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) (x₃ : ℝ) :
    dgpXorMean x₁ x₂ x₃ = 2 + (1 / 2) * x₃ := by
  have hcond : (0 < x₁ ∧ 0 < x₂) ∨ (x₁ < 0 ∧ x₂ < 0) ∨ (x₁ = 0 ∧ x₂ = 0) := Or.inl ⟨h₁, h₂⟩
  simp only [dgpXorMean_def, hcond, ↓reduceIte]; ring

theorem dgpXorMean_of_pos_neg {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : x₂ < 0) (x₃ : ℝ) :
    dgpXorMean x₁ x₂ x₃ = -2 + (1 / 2) * x₃ := by
  have hcond : ¬ ((0 < x₁ ∧ 0 < x₂) ∨ (x₁ < 0 ∧ x₂ < 0) ∨ (x₁ = 0 ∧ x₂ = 0)) := by
    rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
  simp only [dgpXorMean_def, hcond, ↓reduceIte]; ring

/-- Localized Gaussian bump DGP (`BUMP`) conditional mean surface:
$\mu_{\mathrm{BUMP}}(x_1, x_2, x_3) = 5.0\exp(-((x_1 - 1)^2 + (x_2 + 1)^2)/0.5) + 0.5 x_3$. -/
noncomputable def dgpBumpMean (x₁ x₂ x₃ : ℝ) : ℝ :=
  5 * Real.exp (-(((x₁ - 1) ^ 2 + (x₂ + 1) ^ 2) / (1 / 2))) + (1 / 2) * x₃

theorem dgpBumpMean_def (x₁ x₂ x₃ : ℝ) :
    dgpBumpMean x₁ x₂ x₃ =
      5 * Real.exp (-(((x₁ - 1) ^ 2 + (x₂ + 1) ^ 2) / (1 / 2))) + (1 / 2) * x₃ := by rfl

/-- At the bump center $(x_1, x_2) = (1, -1)$, the bump DGP conditional mean achieves
$5 + 0.5 x_3$. -/
@[simp, grind =]
theorem dgpBumpMean_center (x₃ : ℝ) : dgpBumpMean 1 (-1) x₃ = 5 + (1 / 2) * x₃ := by
  rw [dgpBumpMean_def]; norm_num

/-- For all $(x_1, x_2, x_3)$, the bump DGP conditional mean is bounded above by its value at the
bump center $(1, -1)$. -/
theorem dgpBumpMean_le_center (x₁ x₂ x₃ : ℝ) :
    dgpBumpMean x₁ x₂ x₃ ≤ dgpBumpMean 1 (-1) x₃ := by
  rw [dgpBumpMean_def, dgpBumpMean_center]
  have hnonpos : -(((x₁ - 1) ^ 2 + (x₂ + 1) ^ 2) / (1 / 2)) ≤ 0 := by
    have hnn : 0 ≤ ((x₁ - 1) ^ 2 + (x₂ + 1) ^ 2) / (1 / 2) := by positivity
    linarith
  linarith [Real.exp_le_one_iff.mpr hnonpos]

/-! #### Hurdle Log-Normal Variance Correction and Measure-Theoretic Expectation -/

/-- Exact log-normal variance-correction exponent identity for the hurdle DGP:
$0.30^2 / 2 = 0.045 = 9 / 200$, so $\exp(0.30^2 / 2 - 0.045) = 1$. -/
theorem hurdle_lognormal_correction_identity :
    (3 / 10 : ℝ) ^ 2 / 2 = 9 / 200 ∧
      Real.exp ((3 / 10 : ℝ) ^ 2 / 2 - 9 / 200) = 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (3 / 10 : ℝ) ^ 2 / 2 - 9 / 200 = 0 by norm_num, Real.exp_zero]

private lemma hurdle_indicator_eq_comp (p : ℝ) :
    (fun x : ℝ ↦ if x < p then (1 : ℝ) else 0) = Set.indicator (Set.Iio p) (fun _ ↦ (1 : ℝ)) := by
  ext x; by_cases hx : x < p <;> simp [hx]

/-- For a $\mathrm{Uniform}(0, 1)$ random variable $u$ and any $p \in [0, 1]$, the indicator
$\mathbf{1}(u < p)$ is integrable and has expectation $\mathbb{E}[\mathbf{1}(u < p)] = p$. -/
theorem integral_indicator_lt_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u : Ω → ℝ} (hu : HasLaw u (TauCeti.Probability.uniformMeasure 0 1) P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun ω ↦ if u ω < p then (1 : ℝ) else 0) P ∧
      (∫ ω, (if u ω < p then (1 : ℝ) else 0) ∂P) = p := by
  let g : ℝ → ℝ := Set.indicator (Set.Iio p) (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iio
  have hg_int : Integrable g (TauCeti.Probability.uniformMeasure 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hcomp : (fun ω ↦ if u ω < p then (1 : ℝ) else 0) = g ∘ u := by
    ext ω; exact congrFun (hurdle_indicator_eq_comp p) (u ω)
  refine ⟨hcomp ▸ hu.integrable_comp hg_int, ?_⟩
  rw [hcomp, hu.integral_comp hg_meas.aestronglyMeasurable]
  change (∫ x, (Set.Iio p).indicator 1 x ∂TauCeti.Probability.uniformMeasure 0 1) = p
  rw [integral_indicator_one measurableSet_Iio, measureReal_def,
    TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1]
  simp only [sub_zero, div_one]
  exact ENNReal.toReal_ofReal hp0

/-- For a standard normal random variable $\eta \sim N(0, 1)$, the hurdle log-normal multiplier
$\exp(0.30\eta - 0.045)$ is integrable and has expectation $1$. -/
theorem integral_hurdle_lognormal_multiplier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℝ} (hη : HasLaw η (ProbabilityTheory.gaussianReal 0 1) P) :
    Integrable (fun ω ↦ Real.exp ((3 / 10 : ℝ) * η ω - 9 / 200)) P ∧
      (∫ ω, Real.exp ((3 / 10 : ℝ) * η ω - 9 / 200) ∂P) = 1 := by
  have hsplit : (fun ω ↦ Real.exp ((3 / 10 : ℝ) * η ω - 9 / 200)) =
      fun ω ↦ Real.exp (-(9 / 200 : ℝ)) * Real.exp ((3 / 10 : ℝ) * η ω) := by
    ext ω; rw [sub_eq_add_neg, add_comm, Real.exp_add]
  have hexp_int : Integrable (fun ω ↦ Real.exp ((3 / 10 : ℝ) * η ω)) P :=
    hη.integrable_comp (ProbabilityTheory.integrable_exp_mul_gaussianReal (3 / 10))
  refine ⟨hsplit ▸ hexp_int.const_mul _, ?_⟩
  rw [hsplit, integral_const_mul]
  have hmgf : (∫ ω, Real.exp ((3 / 10 : ℝ) * η ω) ∂P) = Real.exp ((3 / 10 : ℝ) ^ 2 / 2) := by
    change mgf η P (3 / 10) = _
    rw [ProbabilityTheory.mgf_gaussianReal hη (3 / 10)]
    simp [pow_two]
  rw [hmgf, ← Real.exp_add]
  simpa [add_comm, sub_eq_add_neg] using hurdle_lognormal_correction_identity.2

/-- Conditional expectation identity for the two-part hurdle DGP: when
$u \sim \mathrm{Uniform}(0, 1)$, $\eta \sim N(0, 1)$ are independent (`IndepFun u η P`), and
$\varepsilon$ is integrable with $\mathbb{E}[\varepsilon] = 0$, the expected hurdle observation
equals $\mathbb{E}[y \mid \mathbf{x}] = p_+ \mu_+$. -/
theorem dgpHurdleObs_conditional_expectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x₁ x₂ x₃ : ℝ) (u η ε : Ω → ℝ)
    (hu : HasLaw u (TauCeti.Probability.uniformMeasure 0 1) P)
    (hη : HasLaw η (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : IndepFun u η P) (hε_int : Integrable ε P) (hε_exp : (∫ ω, ε ω ∂P) = 0) :
    (∫ ω, dgpHurdleObs x₁ x₂ x₃ (u ω) (η ω) (ε ω) ∂P) =
      dgpHurdleProb x₁ x₂ x₃ * dgpHurdleMuPos x₁ x₂ := by
  let p := dgpHurdleProb x₁ x₂ x₃
  let d : Ω → ℝ := fun ω ↦ if u ω < p then 1 else 0
  let m : Ω → ℝ := fun ω ↦ Real.exp ((3 / 10 : ℝ) * η ω - 9 / 200)
  have hd := integral_indicator_lt_uniformMeasure hu
    (dgpHurdleProb_pos x₁ x₂ x₃).le (dgpHurdleProb_lt_one x₁ x₂ x₃).le
  have hm := integral_hurdle_lognormal_multiplier hη
  have hφ : Measurable (fun t : ℝ ↦ if t < p then (1 : ℝ) else 0) := by
    rw [hurdle_indicator_eq_comp]; exact measurable_const.indicator measurableSet_Iio
  have hψ : Measurable (fun t : ℝ ↦ Real.exp ((3 / 10 : ℝ) * t - 9 / 200)) :=
    (Real.continuous_exp.comp (by fun_prop)).measurable
  have hIndep_dm : IndepFun d m P := hIndep.comp hφ hψ
  have hdm_int : Integrable (fun ω ↦ d ω * m ω) P := hIndep_dm.integrable_mul hd.1 hm.1
  have hdm_exp : (∫ ω, d ω * m ω ∂P) = p := by
    change (∫ ω, (d * m) ω ∂P) = p
    rw [hIndep_dm.integral_mul_eq_mul_integral hd.1.1 hm.1.1, hd.2, hm.2, mul_one]
  have hrewrite :
      (fun ω ↦ dgpHurdleObs x₁ x₂ x₃ (u ω) (η ω) (ε ω)) =
        fun ω ↦ dgpHurdleMuPos x₁ x₂ * (d ω * m ω) + (1 / 4 : ℝ) * ε ω := by
    ext ω; rw [dgpHurdleObs_def]; dsimp only [d, m, p]; ring
  rw [hrewrite, integral_add (hdm_int.const_mul _) (hε_int.const_mul _),
    integral_const_mul, integral_const_mul, hdm_exp, hε_exp, mul_zero, add_zero, mul_comm]

/-! #### Simulation Correlation Matrix `simCorrMatrix` and Positive Definiteness Grid -/

/-- Row offset for lexicographical ordering of upper-triangular predictor pairs
$(0,1), (0,2), \ldots, (k-2, k-1)$: $\sum_{r=0}^{i-1} (k - 1 - r)$. -/
def upperPairRowOffset (k i : ℕ) : ℕ :=
  ∑ r ∈ Finset.range i, (k - 1 - r)

theorem upperPairRowOffset_def (k i : ℕ) :
    upperPairRowOffset k i = ∑ r ∈ Finset.range i, (k - 1 - r) := by rfl

private theorem upperPairRowOffset_succ (k i : ℕ) :
    upperPairRowOffset k (i + 1) = upperPairRowOffset k i + (k - 1 - i) := by
  rw [upperPairRowOffset_def, Finset.sum_range_succ, upperPairRowOffset_def]

private theorem upperPairRowOffset_mono {k i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    upperPairRowOffset k i₁ ≤ upperPairRowOffset k i₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hi)

/-- Lexicographical zero-based pair index of $(i, j)$ with $i < j$ in
$(0,1), \ldots, (k-2,k-1)$. -/
def upperPairIndex (k : ℕ) (i j : Fin k) : ℕ :=
  upperPairRowOffset k i.val + (j.val - i.val - 1)

theorem upperPairIndex_def (k : ℕ) (i j : Fin k) :
    upperPairIndex k i j = upperPairRowOffset k i.val + (j.val - i.val - 1) := by rfl

private theorem upperPairIndex_lt_succ_offset {k : ℕ} {i j : Fin k} (hij : i < j) :
    upperPairIndex k i j < upperPairRowOffset k (i.val + 1) := by
  rw [upperPairIndex_def, upperPairRowOffset_succ]
  have hi : i.val < j.val := hij
  have hj : j.val < k := j.isLt
  omega

private theorem upperPairIndex_injOn_lt (k : ℕ) :
    Set.InjOn (fun p : Fin k × Fin k ↦ upperPairIndex k p.1 p.2)
      {p : Fin k × Fin k | p.1 < p.2} := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  change upperPairIndex k i₁ j₁ = upperPairIndex k i₂ j₂ at heq
  change i₁ < j₁ at h₁
  change i₂ < j₂ at h₂
  rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
  · have hbound : upperPairIndex k i₁ j₁ < upperPairIndex k i₂ j₂ :=
      lt_of_lt_of_le (upperPairIndex_lt_succ_offset h₁)
        (le_trans (upperPairRowOffset_mono hlt) (Nat.le_add_right _ _))
    exact False.elim (hbound.ne heq)
  · have hi_eq : i₁ = i₂ := Fin.ext heqi
    subst hi_eq
    have h1 : i₁.val + 1 ≤ j₁.val := h₁
    have h2 : i₁.val + 1 ≤ j₂.val := h₂
    rw [upperPairIndex_def, upperPairIndex_def] at heq
    have hsub : j₁.val - i₁.val - 1 = j₂.val - i₁.val - 1 := Nat.add_left_cancel heq
    clear h₁ h₂ heq
    exact congrArg (Prod.mk i₁) (Fin.ext (by omega))
  · have hbound : upperPairIndex k i₂ j₂ < upperPairIndex k i₁ j₁ :=
      lt_of_lt_of_le (upperPairIndex_lt_succ_offset h₂)
        (le_trans (upperPairRowOffset_mono hgt) (Nat.le_add_right _ _))
    exact False.elim (hbound.ne' heq)

/-- Simulation predictor correlation matrix $\boldsymbol{\Sigma}_\rho \in \mathbb{R}^{k \times k}$
with unit diagonal and off-diagonal entries $\rho \cdot (1/2)^{\mathrm{idx}(i, j)}$ assigned
lexicographically to upper-triangular pairs $(0,1), \ldots, (k-2, k-1)$ and symmetrized. -/
noncomputable def simCorrMatrix (k : ℕ) (ρ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i < j then ρ * (1 / 2 : ℝ) ^ upperPairIndex k i j
    else ρ * (1 / 2 : ℝ) ^ upperPairIndex k j i

theorem simCorrMatrix_def (k : ℕ) (ρ : ℝ) :
    simCorrMatrix k ρ = Matrix.of fun i j ↦
      if i = j then 1
      else if i < j then ρ * (1 / 2 : ℝ) ^ upperPairIndex k i j
      else ρ * (1 / 2 : ℝ) ^ upperPairIndex k j i := by rfl

@[simp, grind =]
theorem simCorrMatrix_apply (k : ℕ) (ρ : ℝ) (i j : Fin k) :
    simCorrMatrix k ρ i j =
      if i = j then 1
      else if i < j then ρ * (1 / 2 : ℝ) ^ upperPairIndex k i j
      else ρ * (1 / 2 : ℝ) ^ upperPairIndex k j i := by rfl

theorem simCorrMatrix_diag (k : ℕ) (ρ : ℝ) (i : Fin k) : simCorrMatrix k ρ i i = 1 := by simp

theorem simCorrMatrix_isSymm (k : ℕ) (ρ : ℝ) : (simCorrMatrix k ρ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, simCorrMatrix_apply, simCorrMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij.ne', hij, not_lt.mpr hij.le]
  · simp
  · simp [hji.ne', hji.ne, hji, not_lt.mpr hji.le]

theorem simCorrMatrix_isHermitian (k : ℕ) (ρ : ℝ) : (simCorrMatrix k ρ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (simCorrMatrix_isSymm k ρ)

private lemma posDef_of_isSymm_strictDiagDominant {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hSymm : M.IsSymm) (hDom : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun {x} hx ↦ ?_
  rw [star_trivial]
  have hdiag_split : (∑ i : Fin k, x i * (M *ᵥ x) i) =
      ∑ i : Fin k, M i i * x i ^ 2 +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (x i * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ M i j * x j)
      (Finset.mem_univ i), mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * x j ^ 2) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * x i ^ 2 := by
    have hfull : ∀ (f : Fin k → Fin k → ℝ),
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin k, ∑ j : Fin k, if j = i then 0 else f i j := fun f ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else f i j)
          (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    simp_rw [hfull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hSymm.apply j i]
  have hoff_bound : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, -(M i j * (x i * x j))) ≤
      ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
    have hpair : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, 2 * -(M i j * (x i * x j))) ≤
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i ^ 2 + x j ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : -(M i j * (x i * x j)) ≤ |M i j * (x i * x j)| := neg_le_abs _
      have h2 : |M i j * (x i * x j)| = |M i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]
      have h3 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have h4 : 2 * (|M i j| * (|x i| * |x j|)) ≤ |M i j| * (x i ^ 2 + x j ^ 2) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      linarith
    have hsplit_rhs : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i ^ 2 + x j ^ 2)) =
        2 * ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← two_mul, Finset.sum_mul]
    have hfactor : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, 2 * -(M i j * (x i * x j))) =
        2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, -(M i j * (x i * x j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    rw [hfactor, hsplit_rhs] at hpair; linarith
  have hquad_lower :
      ∑ i : Fin k, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
    have hdot : x ⬝ᵥ (M *ᵥ x) = ∑ i : Fin k, x i * (M *ᵥ x) i := rfl
    rw [hdot, hdiag_split]; simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hneg : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, -(M i j * (x i * x j)) =
        -(∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * (x i * x j)) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg] at hoff_bound; linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (lt_of_lt_of_le
    (mul_pos (sub_pos.mpr (hDom i₀)) (sq_pos_of_ne_zero hi₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hDom i).le) (sq_nonneg _))
      (Finset.mem_univ i₀)))
    hquad_lower

private lemma sum_half_pow_lt_two (S : Finset ℕ) : ∑ m ∈ S, (1 / 2 : ℝ) ^ m < 2 := by
  let N : ℕ := S.sup id + 1
  have hsub : S ⊆ Finset.range N := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  have hle : ∑ m ∈ S, (1 / 2 : ℝ) ^ m ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hgeom : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- For all `k : ℕ` and `|ρ| ≤ 1 / 2` (covering `ρ = 0` and `ρ = 0.4`), `simCorrMatrix k ρ` is
strictly diagonally dominant and hence positive definite. -/
theorem simCorrMatrix_posDef_of_abs_le_half (k : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) :
    (simCorrMatrix k ρ).PosDef := by
  refine posDef_of_isSymm_strictDiagDominant (simCorrMatrix_isSymm k ρ) fun i ↦ ?_
  rw [simCorrMatrix_diag]
  let idx : Fin k → ℕ := fun j ↦ if i < j then upperPairIndex k i j else upperPairIndex k j i
  have hidx_inj : Set.InjOn idx (Finset.univ.erase i : Set (Fin k)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_erase] at hj₁ hj₂
    dsimp only [idx] at heq
    rcases lt_or_gt_of_ne hj₁.1.symm with hij₁ | hji₁ <;>
      rcases lt_or_gt_of_ne hj₂.1.symm with hij₂ | hji₂
    · simp only [hij₁, hij₂, ↓reduceIte] at heq
      exact congrArg Prod.snd
        (upperPairIndex_injOn_lt k (x₁ := (i, j₁)) hij₁ (x₂ := (i, j₂)) hij₂ heq)
    · simp only [hij₁, not_lt.mpr hji₂.le, ↓reduceIte] at heq
      exact False.elim (hj₂.1 (congrArg Prod.fst
        (upperPairIndex_injOn_lt k (x₁ := (i, j₁)) hij₁ (x₂ := (j₂, i)) hji₂ heq)).symm)
    · simp only [not_lt.mpr hji₁.le, hij₂, ↓reduceIte] at heq
      exact False.elim (hj₁.1 (congrArg Prod.fst
        (upperPairIndex_injOn_lt k (x₁ := (j₁, i)) hji₁ (x₂ := (i, j₂)) hij₂ heq)))
    · simp only [not_lt.mpr hji₁.le, not_lt.mpr hji₂.le, ↓reduceIte] at heq
      exact congrArg Prod.fst
        (upperPairIndex_injOn_lt k (x₁ := (j₁, i)) hji₁ (x₂ := (j₂, i)) hji₂ heq)
  have hsum_eq :
      (∑ j ∈ Finset.univ.erase i, |simCorrMatrix k ρ i j|) =
        |ρ| * ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) ^ idx j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rcases lt_or_gt_of_ne hne with hij | hji
    · simp [idx, hne, hij, abs_mul]
    · simp [idx, hne, not_lt.mpr hji.le, abs_mul]
  have himage :
      (∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) ^ idx j) =
        ∑ m ∈ (Finset.univ.erase i).image idx, (1 / 2 : ℝ) ^ m :=
    (Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ hidx_inj hj₁ hj₂ h).symm
  have hlt2 : ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) ^ idx j < 2 := by
    rw [himage]; exact sum_half_pow_lt_two _
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) ^ idx j :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hsum_eq]; nlinarith

private lemma unitLowerTriangular_vecMul_injective {k : ℕ} (L : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i : Fin k, L i i = 1) (hlower : ∀ i j : Fin k, i < j → L i j = 0) :
    Function.Injective L.vecMul := by
  intro v₁ v₂ h
  rw [← sub_eq_zero]
  by_contra hv0
  let v := v₁ - v₂
  have hv' : v₁ ᵥ* L = v₂ ᵥ* L := h
  have hv : v ᵥ* L = 0 := by rw [show v = v₁ - v₂ from rfl, Matrix.sub_vecMul, hv', sub_self]
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j₀ : Fin k := s.max' hs
  have hj₀_ne : v j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hcoord : (v ᵥ* L) j₀ = 0 := congrFun hv j₀
  have hsum : (v ᵥ* L) j₀ = v j₀ := by
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single j₀]
    · rw [hdiag j₀, mul_one]
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hlower i j₀ hlt, mul_zero]
      · have hvi : v i = 0 := by
          by_contra hne
          exact (Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)).not_gt hgt
        rw [hvi, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  rw [hsum] at hcoord
  exact hj₀_ne hcoord

private lemma posDef_of_ldlt {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hSymm : M.IsSymm)
    (L : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hdiag : ∀ i, L i i = 1) (hlower : ∀ i j, i < j → L i j = 0) (hd : ∀ i, 0 < d i)
    (hM : ∀ i j : Fin k, i ≤ j → M i j = ∑ m : Fin k, L i m * d m * L j m) :
    M.PosDef := by
  have hd_pos : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hL_inj : Function.Injective L.vecMul := unitLowerTriangular_vecMul_injective L hdiag hlower
  have hprod : M = L * Matrix.diagonal d * Lᴴ := by
    ext i j
    rcases le_total i j with hij | hji
    · rw [hM i j hij, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
    · rw [hSymm.apply j i, hM j i hji, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hprod]
  exact hd_pos.mul_mul_conjTranspose_same hL_inj

private lemma posDef_simCorrMatrix_four_fifths_of_ldlt {k : ℕ}
    (L : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ) (hd : ∀ i, 0 < d i)
    (hLM : ∀ i j : Fin k, i ≤ j →
      L i j = (if i = j then 1 else 0) ∧
        simCorrMatrix k (4 / 5) i j = ∑ m : Fin k, L i m * d m * L j m) :
    (simCorrMatrix k (4 / 5)).PosDef :=
  posDef_of_ldlt (simCorrMatrix_isSymm k (4 / 5)) L d
    (fun i ↦ by simpa using (hLM i i le_rfl).1)
    (fun i j hij ↦ by simpa [hij.ne] using (hLM i j hij.le).1)
    hd (fun i j hij ↦ (hLM i j hij).2)

/-- Positive definiteness of `simCorrMatrix k (4 / 5)` for `k ∈ {3, 4, 5, 6}` via explicit
`L D Lᵀ` factorizations. -/
theorem simCorrMatrix_posDef_four_fifths {k : ℕ} (hk : k ∈ ({3, 4, 5, 6} : Finset ℕ)) :
    (simCorrMatrix k (4 / 5)).PosDef := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  suffices h : ∃ (L : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ), (∀ i, 0 < d i) ∧
      (∀ i j : Fin k, i ≤ j →
        L i j = (if i = j then 1 else 0) ∧
          simCorrMatrix k (4 / 5) i j = ∑ m : Fin k, L i m * d m * L j m) by
    rcases h with ⟨L, d, hd, hLM⟩
    exact posDef_simCorrMatrix_four_fifths_of_ldlt L d hd hLM
  rcases hk with rfl | rfl | rfl | rfl <;>
    first
      | refine ⟨Matrix.of ![![1, 0, 0], ![4 / 5, 1, 0], ![2 / 5, -1 / 3, 1]],
          ![1, 9 / 25, 4 / 5], ?_, ?_⟩
      | refine ⟨Matrix.of ![![1, 0, 0, 0], ![4 / 5, 1, 0, 0],
          ![2 / 5, -11 / 18, 1, 0], ![1 / 5, -11 / 36, -22 / 127, 1]],
          ![1, 9 / 25, 127 / 180, 9197 / 10160], ?_, ?_⟩
      | refine ⟨Matrix.of ![![1, 0, 0, 0, 0], ![4 / 5, 1, 0, 0, 0], ![2 / 5, -3 / 4, 1, 0, 0],
          ![1 / 5, -3 / 8, -14 / 51, 1, 0], ![1 / 10, -3 / 16, -7 / 51, -1106 / 14057, 1]],
          ![1, 9 / 25, 51 / 80, 14057 / 16320, 3454655 / 3598592], ?_, ?_⟩
      | refine ⟨Matrix.of ![![1, 0, 0, 0, 0, 0], ![4 / 5, 1, 0, 0, 0, 0],
          ![2 / 5, -59 / 72, 1, 0, 0, 0], ![1 / 5, -59 / 144, -574 / 1723, 1, 0, 0],
          ![1 / 10, -59 / 288, -287 / 1723, -734147 / 7350020, 1, 0],
          ![1 / 20, -59 / 576, -287 / 3446, -734147 / 14700040, -626227391 / 23833163478, 1]],
          ![1, 9 / 25, 1723 / 2880, 367501 / 441088,
            35749745217 / 37632102400, 40139944099271 / 40675265669120], ?_, ?_⟩
  all_goals
    first
      | (intro i; fin_cases i <;> norm_num; done)
      | (intro i j hij; fin_cases i <;> fin_cases j <;>
          first
            | exact False.elim (by revert hij; decide)
            | norm_num [simCorrMatrix_apply, upperPairIndex_def, upperPairRowOffset_def,
                Finset.sum_range_succ, Fin.sum_univ_succ, Fin.sum_univ_zero])

/-- Positive definiteness of `simCorrMatrix k ρ` across all `12` simulation design conditions
`k ∈ {3, 4, 5, 6}` and `ρ ∈ {0, 0.4, 0.8}` (`doe.tex:463`). -/
theorem simCorrMatrix_posDef_grid (k : ℕ) (hk : k ∈ ({3, 4, 5, 6} : Finset ℕ))
    (ρ : ℝ) (hρ : ρ ∈ ({0, 2 / 5, 4 / 5} : Finset ℝ)) :
    (simCorrMatrix k ρ).PosDef := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
  rcases hρ with rfl | rfl | rfl
  · exact simCorrMatrix_posDef_of_abs_le_half k (by norm_num)
  · exact simCorrMatrix_posDef_of_abs_le_half k (by norm_num)
  · exact simCorrMatrix_posDef_four_fifths hk

theorem simCorrMatrix_posSemidef_grid (k : ℕ) (hk : k ∈ ({3, 4, 5, 6} : Finset ℕ))
    (ρ : ℝ) (hρ : ρ ∈ ({0, 2 / 5, 4 / 5} : Finset ℝ)) :
    (simCorrMatrix k ρ).PosSemidef :=
  (simCorrMatrix_posDef_grid k hk ρ hρ).posSemidef

/-! ### Section 4.4: Rao Lower Bound and Strength-4 Orthogonal Array Theorem -/

/-- Rao's orthogonal-array lower bound (Resolution V, strength $4$) for $k$ factors at $L$ equal
levels:
$$N_R = 1 + k(L - 1) + \binom{k}{2}(L - 1)^2.$$ -/
def raoLowerBound (k L : ℕ) : ℕ :=
  1 + k * (L - 1) + Nat.choose k 2 * (L - 1) ^ 2

theorem raoLowerBound_def (k L : ℕ) :
    raoLowerBound k L = 1 + k * (L - 1) + Nat.choose k 2 * (L - 1) ^ 2 := by rfl

/-- Resolution IV benchmark sample size reported in parentheses in the operating-envelope table:
$$N_{R,\mathrm{IV}} = 1 + k(L - 1) + (k - 1)(L - 1)^2.$$ -/
def raoLowerBoundResIV (k L : ℕ) : ℕ :=
  1 + k * (L - 1) + (k - 1) * (L - 1) ^ 2

theorem raoLowerBoundResIV_def (k L : ℕ) :
    raoLowerBoundResIV k L = 1 + k * (L - 1) + (k - 1) * (L - 1) ^ 2 := by rfl

/-- Rao's lower bound $N_R$ equals $1$ (the intercept degree of freedom) plus the order-$2$
retained nonintercept contrast count $p_L = k(L - 1) + \binom{k}{2}(L - 1)^2$. -/
theorem raoLowerBound_eq_one_add_retainedContrastCount (k L : ℕ) :
    raoLowerBound k L = 1 + retainedContrastCount k L 2 := by
  rw [raoLowerBound_def, retainedContrastCount_two, add_assoc]

/-- Rao's lower bound is always at least $1$. -/
theorem one_le_raoLowerBound (k L : ℕ) : 1 ≤ raoLowerBound k L := by
  rw [raoLowerBound_def]; omega

/-- For $k \ge 2$, the Resolution IV benchmark $N_{R,\mathrm{IV}}$ is at most the Resolution V Rao
lower bound $N_R$. -/
theorem raoLowerBoundResIV_le_raoLowerBound {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    raoLowerBoundResIV k L ≤ raoLowerBound k L := by
  rw [raoLowerBoundResIV_def, raoLowerBound_def]
  have hchoose : k - 1 ≤ Nat.choose k 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right ((L - 1) ^ 2) hchoose) (1 + k * (L - 1))

private lemma sigma_subtype_ext {α β : Type*} {P : Finset α → Prop}
    {S T : {U : Finset α // P U}} (h : S.1 = T.1) {f : S.1 → β} {g : T.1 → β}
    (hfg : ∀ (x : α) (hx : x ∈ S.1), f ⟨x, hx⟩ = g ⟨x, h ▸ hx⟩) :
    (⟨S, f⟩ : Σ U : {U : Finset α // P U}, (U.1 → β)) = ⟨T, g⟩ := by
  rcases S with ⟨S, hS⟩
  rcases T with ⟨T, hT⟩
  dsimp only at h
  subst h
  congr 1
  exact funext fun ⟨x, hx⟩ ↦ hfg x hx

private lemma activeFactors_ite {k L : ℕ} [NeZero L] (T : Finset (Fin k))
    (f : T → NonZeroLevel L) :
    activeFactors (fun j ↦ if hj : j ∈ T then (f ⟨j, hj⟩).1 else 0) = T := by
  ext j; rw [mem_activeFactors]
  by_cases hj : j ∈ T
  · simp [hj, (f ⟨j, hj⟩).2]
  · simp [hj]

private def contrastOrderEquivSigma (k L r : ℕ) [NeZero L] :
    {m : Fin k → Fin L // interactionOrder m ≤ r} ≃
      Σ T : {T : Finset (Fin k) // T.card ≤ r}, (T.1 → NonZeroLevel L) where
  toFun m := ⟨⟨activeFactors m.1, by rw [← interactionOrder_def]; exact m.2⟩,
    fun j ↦ ⟨m.1 j.1, (mem_activeFactors m.1 j.1).mp j.2⟩⟩
  invFun p :=
    ⟨fun j ↦ if hj : j ∈ p.1.1 then (p.2 ⟨j, hj⟩).1 else 0, by
      rw [interactionOrder_def, activeFactors_ite]; exact p.1.2⟩
  left_inv m := by
    ext j
    by_cases hj : (m.1 j).val = 0
    · have hnot : j ∉ activeFactors m.1 := by simp [hj]
      simp [hnot, hj]
    · simp [(mem_activeFactors m.1 j).mpr hj]
  right_inv p := by
    rcases p with ⟨⟨T, hT⟩, f⟩
    refine sigma_subtype_ext (activeFactors_ite T f) fun j hj ↦ ?_
    have hjT : j ∈ T := (activeFactors_ite T f) ▸ hj
    ext; simp [hjT]

/-- Number of tensor-product multi-indices `m : Fin k → Fin L` of interaction order at most `r`
equals `∑ d ∈ Finset.range (r + 1), Nat.choose k d * (L - 1) ^ d`. -/
theorem card_contrast_interactionOrder_le (k L r : ℕ) [NeZero L] :
    Fintype.card {m : Fin k → Fin L // interactionOrder m ≤ r} =
      ∑ d ∈ Finset.range (r + 1), Nat.choose k d * (L - 1) ^ d := by
  classical
  rw [Fintype.card_congr (contrastOrderEquivSigma k L r), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, card_nonZeroLevel]
  have hsum :
      (∑ T : {T : Finset (Fin k) // T.card ≤ r}, (L - 1) ^ T.1.card) =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ T.card ≤ r),
          (L - 1) ^ T.card := by
    symm
    exact Finset.sum_subtype
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ T.card ≤ r))
      (fun _ ↦ by simp) (fun T : Finset (Fin k) ↦ (L - 1) ^ T.card)
  rw [hsum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ T.card ≤ r))
    (t := Finset.range (r + 1)) (g := Finset.card)
    (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))
    (fun T ↦ (L - 1) ^ T.card)
  rw [← hfib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hfilt :
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ T.card ≤ r)).filter
          (fun T ↦ T.card = d) =
        Finset.univ.powersetCard d := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, and_comm]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.symm ▸ hd_le⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]

/-- Number of tensor-product multi-indices `m : Fin k → Fin L` of interaction order at most `2`
equals Rao's lower bound `raoLowerBound k L`. -/
theorem card_contrast_interactionOrder_le_two (k L : ℕ) [NeZero L] :
    Fintype.card {m : Fin k → Fin L // interactionOrder m ≤ 2} = raoLowerBound k L := by
  rw [card_contrast_interactionOrder_le, raoLowerBound_def]
  have hrange : Finset.range 3 = {0, 1, 2} := by decide
  rw [hrange]
  simp [Finset.sum_insert, Finset.sum_singleton]
  ring

/-- **Rao's (1947) orthogonal-array lower bound for strength 4**: any strength-`4` orthogonal
array `A : Matrix ρ (Fin k) α` with `L` levels has at least
$N_R = 1 + k(L - 1) + \binom{k}{2}(L - 1)^2$ rows. -/
theorem raoLowerBound_le_card_rows {ρ α : Type*} [Fintype ρ] [Fintype α]
    {lam k L : ℕ} {A : Matrix ρ (Fin k) α} (hA : A.IsOrthogonalArray lam k L 4) :
    raoLowerBound k L ≤ Fintype.card ρ := by
  classical
  have hL_pos : 0 < L := hA.pos_levels
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hk4 : 4 ≤ k := hA.le_cols
  let eα : α ≃ Fin L := Fintype.equivFinOfCardEq hA.card_levels
  let B : OrthonormalContrastBasis1D L := helmertContrastBasis1D L
  let M := {m : Fin k → Fin L // interactionOrder m ≤ 2}
  let v : M → (ρ → ℝ) := fun m r ↦ ∏ j : Fin k, B.factor1D (m.1 j) (eα (A r j))
  have hinner : ∀ m₁ m₂ : M,
      (∑ r : ρ, v m₁ r * v m₂ r) =
        if m₁ = m₂ then (lam : ℝ) * (L : ℝ) ^ (4 - interactionOrder m₁.1) else 0 := by
    intro m₁ m₂
    let U : Finset (Fin k) := activeFactors m₁.1 ∪ activeFactors m₂.1
    have hU_card : U.card ≤ 4 := by
      have h1 : (activeFactors m₁.1).card ≤ 2 := by rw [← interactionOrder_def]; exact m₁.2
      have h2 : (activeFactors m₂.1).card ≤ 2 := by rw [← interactionOrder_def]; exact m₂.2
      exact (Finset.card_union_le _ _).trans (by omega)
    have hcomp_card : 4 - U.card ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp_card
    have hUT_disj : Disjoint U T :=
      Finset.disjoint_left.mpr fun j hjU hjT ↦ (Finset.mem_sdiff.mp (hTsub hjT)).2 hjU
    let S : Finset (Fin k) := U ∪ T
    have hScard : S.card = 4 := by rw [Finset.card_union_of_disjoint hUT_disj, hTcard]; omega
    have hUsubS : U ⊆ S := Finset.subset_union_left
    have hprod_S : ∀ r : ρ, v m₁ r * v m₂ r =
        ∏ c : S, B.factor1D (m₁.1 c.1) (eα (A r c.1)) *
          B.factor1D (m₂.1 c.1) (eα (A r c.1)) := by
      intro r; dsimp only [v]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_subset (Finset.subset_univ S),
        ← Finset.prod_coe_sort S]
      intro j _ hjS
      have hjU : j ∉ U := fun h ↦ hjS (hUsubS h)
      have hj1 : (m₁.1 j).val = 0 := by
        by_contra hne; exact hjU (Finset.mem_union_left _ ((mem_activeFactors m₁.1 j).mpr hne))
      have hj2 : (m₂.1 j).val = 0 := by
        by_contra hne; exact hjU (Finset.mem_union_right _ ((mem_activeFactors m₂.1 j).mpr hne))
      simp [B.factor1D_of_val_eq_zero hj1, B.factor1D_of_val_eq_zero hj2]
    have hfib : (∑ r : ρ, v m₁ r * v m₂ r) = ∑ w : S → α, (lam : ℝ) *
        ∏ c : S, B.factor1D (m₁.1 c.1) (eα (w c)) * B.factor1D (m₂.1 c.1) (eα (w c)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ρ))
        (t := (Finset.univ : Finset (S → α))) (g := fun r (c : S) ↦ A r c.1)
        (fun _ _ ↦ Finset.mem_univ _) (fun r ↦ v m₁ r * v m₂ r)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hconst : ∀ r ∈ Finset.univ.filter (fun r : ρ ↦ (fun c : S ↦ A r c.1) = w),
          v m₁ r * v m₂ r =
            ∏ c : S, B.factor1D (m₁.1 c.1) (eα (w c)) * B.factor1D (m₂.1 c.1) (eα (w c)) := by
        intro r hr
        rw [hprod_S r]
        exact Finset.prod_congr rfl fun c _ ↦ by rw [congrFun (Finset.mem_filter.mp hr).2 c]
      have hcard : (Finset.univ.filter fun r : ρ ↦ (fun c : S ↦ A r c.1) = w).card = lam := by
        simpa [funext_iff] using hA.card_filter_eq hScard w
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hfib, ← Finset.mul_sum, (Fintype.prod_sum fun (c : S) (x : α) ↦
      B.factor1D (m₁.1 c.1) (eα x) * B.factor1D (m₂.1 c.1) (eα x)).symm]
    have hfac : ∀ c : S,
        (∑ x : α, B.factor1D (m₁.1 c.1) (eα x) * B.factor1D (m₂.1 c.1) (eα x)) =
          if m₁.1 c.1 = m₂.1 c.1 then (if (m₁.1 c.1).val = 0 then (L : ℝ) else 1) else 0 := by
      intro c
      rw [← Equiv.sum_comp eα.symm]
      simp only [Equiv.apply_symm_apply]
      exact B.sum_factor1D_mul_factor1D (m₁.1 c.1) (m₂.1 c.1)
    simp_rw [hfac]
    by_cases hm : m₁ = m₂
    · subst hm; simp only [↓reduceIte]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hcard_zero : (Finset.univ.filter (fun c : S ↦ (m₁.1 c.1).val = 0)).card =
          4 - interactionOrder m₁.1 := by
        have hact_sub : activeFactors m₁.1 ⊆ S :=
          Finset.Subset.trans Finset.subset_union_left hUsubS
        have hact_eq : (Finset.univ.filter (fun c : S ↦ ¬ (m₁.1 c.1).val = 0)).card =
            interactionOrder m₁.1 := by
          rw [interactionOrder_def]
          refine Finset.card_bij (fun c _ ↦ c.1)
            (fun c hc ↦ (mem_activeFactors m₁.1 c.1).mpr (Finset.mem_filter.mp hc).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, hact_sub hj⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (mem_activeFactors m₁.1 j).mp hj⟩, rfl⟩)
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
          (p := fun c : S ↦ (m₁.1 c.1).val = 0)
        rw [Finset.card_univ, Fintype.card_coe, hScard, hact_eq] at hpart; omega
      rw [hcard_zero]
    · simp only [hm, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun h ↦ hm (Subtype.ext h))
      have hj₀_mem : j₀ ∈ S := by
        apply hUsubS
        by_cases h1 : (m₁.1 j₀).val = 0
        · exact Finset.mem_union_right _
            ((mem_activeFactors m₂.1 j₀).mpr fun h2 ↦ hj₀ (Fin.ext (h1.trans h2.symm)))
        · exact Finset.mem_union_left _ ((mem_activeFactors m₁.1 j₀).mpr h1)
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀_mem⟩ : S)) (by simp [hj₀]), mul_zero]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m₀
    have hdot : ∑ m : M, c m * (∑ r : ρ, v m r * v m₀ r) = 0 := by
      have h0 : ∑ r : ρ, (∑ m : M, c m • v m) r * v m₀ r = 0 := by rw [hc]; simp
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h0
      rw [Finset.sum_comm] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hsingle : ∑ m : M, c m * (∑ r : ρ, v m r * v m₀ r) =
        c m₀ * ((lam : ℝ) * (L : ℝ) ^ (4 - interactionOrder m₀.1)) := by
      rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [hinner m m₀, hm])
        (fun h ↦ False.elim (h (Finset.mem_univ m₀)))]
      simp [hinner m₀ m₀]
    rw [hsingle] at hdot
    have hnorm_pos : (0 : ℝ) < (lam : ℝ) * (L : ℝ) ^ (4 - interactionOrder m₀.1) :=
      mul_pos (Nat.cast_pos.mpr hA.pos) (pow_pos (Nat.cast_pos.mpr hL_pos) _)
    exact (mul_eq_zero.mp hdot).resolve_right hnorm_pos.ne'
  have hle := hv_li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, card_contrast_interactionOrder_le_two] at hle
  exact hle

/-! ### Section 4.4: Canonical Operating Envelope and Expected Information Matrices -/

/-- Relative information matrix $R_{\Sigma} = M_0^{-1/2} M_{\Sigma} M_0^{-1/2}$ using the
canonical symmetric inverse square root `Matrix.posSemidefRpow (-1 / 2) M₀`. -/
noncomputable def relativeInfoMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ M_Sigma : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.posSemidefRpow (-1 / 2) M₀ * M_Sigma * Matrix.posSemidefRpow (-1 / 2) M₀

theorem relativeInfoMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ M_Sigma : Matrix ι ι ℝ) :
    relativeInfoMatrix M₀ M_Sigma =
      Matrix.posSemidefRpow (-1 / 2) M₀ * M_Sigma * Matrix.posSemidefRpow (-1 / 2) M₀ := by rfl

theorem relativeInfoMatrix_one_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    relativeInfoMatrix (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) = 1 := by
  rw [relativeInfoMatrix_def, Matrix.posSemidefRpow_one_matrix, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =]
theorem relativeInfoMatrix_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M_Sigma : Matrix ι ι ℝ) :
    relativeInfoMatrix (1 : Matrix ι ι ℝ) M_Sigma = M_Sigma := by
  rw [relativeInfoMatrix_def, Matrix.posSemidefRpow_one_matrix, Matrix.one_mul, Matrix.mul_one]

/-- If $M_{\Sigma}$ is symmetric (Hermitian), then $R_{\Sigma} = M_0^{-1/2} M_{\Sigma} M_0^{-1/2}$
is Hermitian. -/
theorem isHermitian_relativeInfoMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ : Matrix ι ι ℝ) {M_Sigma : Matrix ι ι ℝ} (hSigma : M_Sigma.IsHermitian) :
    (relativeInfoMatrix M₀ M_Sigma).IsHermitian := by
  rw [relativeInfoMatrix_def]
  have hS : (Matrix.posSemidefRpow (-1 / 2) M₀).IsHermitian :=
    Matrix.isHermitian_posSemidefRpow (-1 / 2) M₀
  simpa only [hS.eq] using Matrix.isHermitian_conjTranspose_mul_mul
    (Matrix.posSemidefRpow (-1 / 2) M₀) hSigma

/-- If $M_{\Sigma}$ is positive semidefinite, then $R_{\Sigma}$ is positive semidefinite. -/
theorem posSemidef_relativeInfoMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ : Matrix ι ι ℝ) {M_Sigma : Matrix ι ι ℝ} (hSigma : M_Sigma.PosSemidef) :
    (relativeInfoMatrix M₀ M_Sigma).PosSemidef := by
  rw [relativeInfoMatrix_def]
  have hS : (Matrix.posSemidefRpow (-1 / 2) M₀).IsHermitian :=
    Matrix.isHermitian_posSemidefRpow (-1 / 2) M₀
  simpa only [hS.eq] using hSigma.conjTranspose_mul_mul_same (Matrix.posSemidefRpow (-1 / 2) M₀)

/-- If $M_0$ and $M_{\Sigma}$ are positive definite, then $R_{\Sigma}$ is positive definite. -/
theorem posDef_relativeInfoMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M_Sigma : Matrix ι ι ℝ} (hM0 : M₀.PosDef) (hSigma : M_Sigma.PosDef) :
    (relativeInfoMatrix M₀ M_Sigma).PosDef := by
  rw [relativeInfoMatrix_def]
  have hS_pd : (Matrix.posSemidefRpow (-1 / 2) M₀).PosDef :=
    Matrix.posSemidefRpow_posDef hM0 (-1 / 2)
  simpa only [hS_pd.isHermitian.eq] using
    hSigma.conjTranspose_mul_mul_same hS_pd.mulVec_injective

/-- **Canonical Loewner congruence equivalence**: when $M_0$ is positive definite,
$c M_0 \preceq d M_{\Sigma}$ in `MatrixOrder` if and only if
$c I \preceq d R_{\Sigma}$. -/
theorem loewner_info_iff_relativeInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M_Sigma : Matrix ι ι ℝ} (hM0 : M₀.PosDef) (c d : ℝ) :
    c • M₀ ≤ d • M_Sigma ↔
      c • (1 : Matrix ι ι ℝ) ≤ d • relativeInfoMatrix M₀ M_Sigma := by
  let S : Matrix ι ι ℝ := Matrix.posSemidefRpow (-1 / 2) M₀
  let H : Matrix ι ι ℝ := Matrix.posSemidefRpow (1 / 2) M₀
  have hS_unit : IsUnit S := (Matrix.posSemidefRpow_posDef hM0 (-1 / 2)).isUnit
  have hS_star : star S = S := (Matrix.isHermitian_posSemidefRpow (-1 / 2) M₀).eq
  have hSH : S * H = 1 := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM0.posSemidef,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Matrix.posSemidefRpow_zero_of_posDef hM0]
  have hHS : H * S = 1 := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM0.posSemidef,
      show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Matrix.posSemidefRpow_zero_of_posDef hM0]
  have hHH : H * H = M₀ := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM0.posSemidef,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hM0.isHermitian]
  have hconj :
      star S * (d • M_Sigma - c • M₀) * S =
        d • relativeInfoMatrix M₀ M_Sigma - c • (1 : Matrix ι ι ℝ) := by
    rw [hS_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← relativeInfoMatrix_def, ← hHH,
      ← Matrix.mul_assoc S H H, hSH, Matrix.one_mul, hHS]
  rw [Matrix.le_iff, Matrix.le_iff, ← hconj]
  exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hS_unit).symm

/-- **Canonical E-optimality equivalence**: for a Hermitian matrix $R_{\Sigma}$ on a nonempty
finite index type and $n \ge 0$, $c I \preceq n R_{\Sigma}$ in `MatrixOrder` if and only if
$c \le n \lambda_{\min}(R_{\Sigma})$. -/
theorem loewner_one_le_iff_le_mul_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {R_Sigma : Matrix ι ι ℝ} (hR : R_Sigma.IsHermitian) {n : ℝ} (hn : 0 ≤ n)
    (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) ≤ n • R_Sigma ↔ c ≤ n * hR.minEigenvalue := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (n • R_Sigma - c • (1 : Matrix ι ι ℝ)).IsHermitian :=
    (hR.smul (IsSelfAdjoint.all n)).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  have hquad : ∀ v : ι → ℝ,
      star v ⬝ᵥ ((n • R_Sigma - c • (1 : Matrix ι ι ℝ)) *ᵥ v) =
        n * (v ⬝ᵥ (R_Sigma *ᵥ v)) - c * (v ⬝ᵥ v) := fun v ↦ by
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  constructor
  · rintro ⟨_, hpsd⟩
    obtain ⟨i, hi⟩ := hR.isLeast_range_eigenvalues_minEigenvalue.1
    let v₀ : ι → ℝ := ⇑(hR.eigenvectorBasis i)
    have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
      have h1 : ‖hR.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hR.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [v₀, dotProduct, Real.norm_eq_abs, sq] using h1
    have hv₀_eig : R_Sigma *ᵥ v₀ = hR.minEigenvalue • v₀ := by
      simpa [v₀, hi] using hR.mulVec_eigenvectorBasis i
    have h0 := hpsd v₀
    rw [hquad v₀, hv₀_eig, dotProduct_smul, smul_eq_mul, hv₀_norm, mul_one] at h0
    linarith
  · intro hle
    refine ⟨hHerm, fun v ↦ ?_⟩
    rw [hquad v]
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hstep1 : c * (v ⬝ᵥ v) ≤ (n * hR.minEigenvalue) * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right hle hv_nn
    have hstep2 : n * (hR.minEigenvalue * (v ⬝ᵥ v)) ≤ n * (v ⬝ᵥ (R_Sigma *ᵥ v)) :=
      mul_le_mul_of_nonneg_left (hR.minEigenvalue_mul_dotProduct_le v) hn
    linarith

/-- Dependence-adjusted sample size
$$N_{R,\Sigma} = \left\lceil \frac{N_R}{\lambda_{\min}(R_{\Sigma})} \right\rceil.$$ -/
noncomputable def dependenceAdjustedSampleSize (N_R : ℕ) (lamMin : ℝ) : ℕ :=
  Nat.ceil ((N_R : ℝ) / lamMin)

theorem dependenceAdjustedSampleSize_def (N_R : ℕ) (lamMin : ℝ) :
    dependenceAdjustedSampleSize N_R lamMin = Nat.ceil ((N_R : ℝ) / lamMin) := by rfl

/-- Under independence and orthonormal contrast coding ($\lambda_{\min}(R_{\Sigma}) = 1$), the
dependence-adjusted sample size reduces to Rao's lower bound $N_R$. -/
@[simp, grind =]
theorem dependenceAdjustedSampleSize_one (N_R : ℕ) :
    dependenceAdjustedSampleSize N_R 1 = N_R := by
  simp [dependenceAdjustedSampleSize_def]

/-- For $\lambda_{\min} > 0$, $N_R \le N_{R,\Sigma} \lambda_{\min}$. -/
theorem le_dependenceAdjustedSampleSize_mul (N_R : ℕ) {lamMin : ℝ} (hlam : 0 < lamMin) :
    (N_R : ℝ) ≤ (dependenceAdjustedSampleSize N_R lamMin : ℝ) * lamMin := by
  rw [dependenceAdjustedSampleSize_def, ← div_le_iff₀ hlam]
  exact Nat.le_ceil ((N_R : ℝ) / lamMin)

/-- For $\lambda_{\min} > 0$ and any $n \in \mathbb{N}$, $N_{R,\Sigma} \le n$ iff
$N_R \le n \lambda_{\min}$. -/
theorem dependenceAdjustedSampleSize_le_iff (N_R n : ℕ) {lamMin : ℝ} (hlam : 0 < lamMin) :
    dependenceAdjustedSampleSize N_R lamMin ≤ n ↔ (N_R : ℝ) ≤ (n : ℝ) * lamMin := by
  rw [dependenceAdjustedSampleSize_def, Nat.ceil_le, div_le_iff₀ hlam]

/-- **Full canonical operating-envelope characterization**: for positive definite $M_0$, Hermitian
$M_{\Sigma}$, and positive minimum relative eigenvalue $\lambda_{\min}(R_{\Sigma}) > 0$, a
sample size $n$ satisfies $n \ge N_{R,\Sigma}$ if and only if $(N_R : \mathbb{R}) M_0 \preceq
(n : \mathbb{R}) M_{\Sigma}$ in `MatrixOrder`. -/
theorem dependenceAdjustedSampleSize_le_iff_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M₀ M_Sigma : Matrix ι ι ℝ} (hM0 : M₀.PosDef) {hSigma : M_Sigma.IsHermitian}
    (hlam : 0 < (isHermitian_relativeInfoMatrix M₀ hSigma).minEigenvalue) (N_R n : ℕ) :
    dependenceAdjustedSampleSize N_R
        (isHermitian_relativeInfoMatrix M₀ hSigma).minEigenvalue ≤ n ↔
      (N_R : ℝ) • M₀ ≤ (n : ℝ) • M_Sigma := by
  rw [loewner_info_iff_relativeInfo hM0 (N_R : ℝ) (n : ℝ),
    loewner_one_le_iff_le_mul_minEigenvalue (isHermitian_relativeInfoMatrix M₀ hSigma)
      (Nat.cast_nonneg n) (N_R : ℝ),
    dependenceAdjustedSampleSize_le_iff N_R n hlam]

/-! #### Expected Information Matrix and Bridge to `ProbabilityTheory.infoMatrix` -/

section ExpectedInfoMatrix

open scoped Matrix.Norms.Elementwise

/-- Local elementwise `ContinuousENorm` instance on real matrices for Bochner integration. -/
local instance instContinuousENormMatrix {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  inferInstanceAs <| ContinuousENorm (m → n → ℝ)

private noncomputable def matEntryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def matQuadCLM {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
     map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] } :
      Matrix ι ι ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma integrable_elemInfoMatrix {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P) :
    Integrable (fun ω ↦ ProbabilityTheory.elemInfoMatrix (φ (Xrv ω))) P := by
  change Integrable (fun ω (i j : ι) ↦ ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) i j) P
  rw [integrable_pi_iff]
  intro i
  rw [integrable_pi_iff]
  intro j
  simpa [ProbabilityTheory.elemInfoMatrix_apply] using hInt i j

/-- Expected information matrix
$M = \mathbb{E}_P[\phi(X)\phi(X)^\top] = \int \phi(X(\omega))\phi(X(\omega))^\top \, dP(\omega)$
with respect to a probability measure $P$. -/
noncomputable def expectedInfoMatrix {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (φ : X → ι → ℝ) (Xrv : Ω → X) : Matrix ι ι ℝ :=
  ∫ ω, ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) ∂P

theorem expectedInfoMatrix_def {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (φ : X → ι → ℝ) (Xrv : Ω → X) :
    expectedInfoMatrix P φ Xrv = ∫ ω, ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) ∂P := by rfl

theorem expectedInfoMatrix_apply {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P) (i j : ι) :
    expectedInfoMatrix P φ Xrv i j = ∫ ω, φ (Xrv ω) i * φ (Xrv ω) j ∂P := by
  rw [expectedInfoMatrix_def]
  have hcomm : (matEntryCLM i j) (∫ ω, ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) ∂P) =
      ∫ ω, matEntryCLM i j (ProbabilityTheory.elemInfoMatrix (φ (Xrv ω))) ∂P :=
    (ContinuousLinearMap.integral_comp_comm (matEntryCLM i j)
      (integrable_elemInfoMatrix hInt)).symm
  change (matEntryCLM i j) (∫ ω, ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) ∂P) = _
  rw [hcomm]
  exact integral_congr_ae (ae_of_all P fun ω ↦ by
    change ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) i j = φ (Xrv ω) i * φ (Xrv ω) j
    rw [ProbabilityTheory.elemInfoMatrix_apply])

theorem expectedInfoMatrix_isHermitian {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P) :
    (expectedInfoMatrix P φ Xrv).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply, expectedInfoMatrix_apply hInt j i,
    expectedInfoMatrix_apply hInt i j]
  exact integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)

theorem expectedInfoMatrix_posSemidef {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P) :
    (expectedInfoMatrix P φ Xrv).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (expectedInfoMatrix_isHermitian hInt)
    fun v ↦ ?_
  rw [star_trivial, expectedInfoMatrix_def]
  have hcomm : (matQuadCLM v) (∫ ω, ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) ∂P) =
      ∫ ω, matQuadCLM v (ProbabilityTheory.elemInfoMatrix (φ (Xrv ω))) ∂P :=
    (ContinuousLinearMap.integral_comp_comm (matQuadCLM v) (integrable_elemInfoMatrix hInt)).symm
  change 0 ≤ (matQuadCLM v) (∫ ω, ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) ∂P)
  rw [hcomm]
  refine integral_nonneg fun ω ↦ ?_
  change 0 ≤ v ⬝ᵥ (ProbabilityTheory.elemInfoMatrix (φ (Xrv ω)) *ᵥ v)
  rw [ProbabilityTheory.dotProduct_elemInfoMatrix_mulVec]
  exact sq_nonneg _

/-- Under $L^2(P)$-orthonormal basis features, `expectedInfoMatrix P φ Xrv = 1`. -/
theorem expectedInfoMatrix_eq_one_of_orthonormal {Ω X ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P)
    (hOrtho : ∀ i j : ι, (∫ ω, φ (Xrv ω) i * φ (Xrv ω) j ∂P) = if i = j then 1 else 0) :
    expectedInfoMatrix P φ Xrv = 1 := by
  ext i j
  rw [expectedInfoMatrix_apply hInt i j, hOrtho i j, Matrix.one_apply]

/-- When feature coordinates are measurable, pairwise independent, mean-zero, and unit-variance
under $P$, `expectedInfoMatrix P φ Xrv = 1`. -/
theorem expectedInfoMatrix_eq_one_of_indepFun {Ω X ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hMeas : ∀ i : ι, AEStronglyMeasurable (fun ω ↦ φ (Xrv ω) i) P)
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P)
    (hIndep : ∀ i j : ι, i ≠ j → IndepFun (fun ω ↦ φ (Xrv ω) i) (fun ω ↦ φ (Xrv ω) j) P)
    (hMean : ∀ i : ι, (∫ ω, φ (Xrv ω) i ∂P) = 0)
    (hVar : ∀ i : ι, (∫ ω, (φ (Xrv ω) i) ^ 2 ∂P) = 1) :
    expectedInfoMatrix P φ Xrv = 1 := by
  refine expectedInfoMatrix_eq_one_of_orthonormal hInt fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa [sq] using hVar i
  · simp only [hij, ↓reduceIte]
    change (∫ ω, ((fun ω' ↦ φ (Xrv ω') i) * (fun ω' ↦ φ (Xrv ω') j)) ω ∂P) = 0
    rw [(hIndep i j hij).integral_mul_eq_mul_integral (hMeas i) (hMeas j), hMean i, hMean j,
      mul_zero]

/-- Under orthonormal independence of `φ ∘ Xrv` under `P`, `relativeInfoMatrix` with reference
matrix `expectedInfoMatrix P φ Xrv` equals `M_Sigma`. -/
theorem relativeInfoMatrix_expectedInfoMatrix_of_indepFun {Ω X ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hMeas : ∀ i : ι, AEStronglyMeasurable (fun ω ↦ φ (Xrv ω) i) P)
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P)
    (hIndep : ∀ i j : ι, i ≠ j → IndepFun (fun ω ↦ φ (Xrv ω) i) (fun ω ↦ φ (Xrv ω) j) P)
    (hMean : ∀ i : ι, (∫ ω, φ (Xrv ω) i ∂P) = 0)
    (hVar : ∀ i : ι, (∫ ω, (φ (Xrv ω) i) ^ 2 ∂P) = 1) (M_Sigma : Matrix ι ι ℝ) :
    relativeInfoMatrix (expectedInfoMatrix P φ Xrv) M_Sigma = M_Sigma := by
  rw [expectedInfoMatrix_eq_one_of_indepFun hMeas hInt hIndep hMean hVar,
    relativeInfoMatrix_one_left]

/-- Bridge connecting `expectedInfoMatrix` under `DiscreteDesign.toMeasure` to
`ProbabilityTheory.infoMatrix`. -/
theorem expectedInfoMatrix_discreteDesign {X ι : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype ι] (φ : X → ι → ℝ)
    (ξ : ProbabilityTheory.DiscreteDesign X) :
    expectedInfoMatrix ξ.toMeasure φ id = ProbabilityTheory.infoMatrix φ ξ := by
  rw [expectedInfoMatrix_def, ProbabilityTheory.DiscreteDesign.integral_toMeasure,
    ProbabilityTheory.infoMatrix_def]
  rfl

/-- Bridge connecting `expectedInfoMatrix` to `ProbabilityTheory.secondMomentMatrix`. -/
theorem expectedInfoMatrix_eq_secondMomentMatrix {Ω X ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {φ : X → ι → ℝ} {Xrv : Ω → X}
    (hInt : ∀ i j : ι, Integrable (fun ω ↦ φ (Xrv ω) i * φ (Xrv ω) j) P) :
    expectedInfoMatrix P φ Xrv =
      ProbabilityTheory.secondMomentMatrix P (fun ω ↦ WithLp.toLp 2 (φ (Xrv ω))) := by
  ext i j
  rw [expectedInfoMatrix_apply hInt i j, ProbabilityTheory.secondMomentMatrix_apply]

end ExpectedInfoMatrix

/-! #### Equicorrelated Minimum Eigenvalue and Full Table 4 Verification -/

private lemma dotProduct_equicorr_mulVec (p : ℕ) (ρ : ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (Matrix.equicorr (Fin p) ρ *ᵥ v) =
      (1 - ρ) * (v ⬝ᵥ v) + ρ * (∑ i : Fin p, v i) ^ 2 := by
  rw [Matrix.equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
  rw [← Finset.sum_mul, sq]

/-- For `2 ≤ p` and `0 ≤ ρ`, the minimum eigenvalue of `Matrix.equicorr (Fin p) ρ` equals
`1 - ρ`. -/
theorem equicorr_minEigenvalue {p : ℕ} (hp : 2 ≤ p) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    (Matrix.isHermitian_equicorr (Fin p) ρ).minEigenvalue = 1 - ρ := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let hE := Matrix.isHermitian_equicorr (Fin p) ρ
  apply le_antisymm
  · let i0 : Fin p := ⟨0, by omega⟩
    let i1 : Fin p := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v₀ : Fin p → ℝ := Pi.single i0 (1 : ℝ) - Pi.single i1 (1 : ℝ)
    have hv₀_sum : ∑ i : Fin p, v₀ i = 0 := by
      simp [v₀, Finset.sum_sub_distrib, Finset.sum_pi_single']
    have hv₀_dot : v₀ ⬝ᵥ v₀ = 2 := by
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_single, single_dotProduct,
        dotProduct_single, single_dotProduct]
      simp [hi01.symm]
      norm_num
    have hupper := hE.minEigenvalue_mul_dotProduct_le v₀
    rw [dotProduct_equicorr_mulVec, hv₀_dot, hv₀_sum] at hupper
    linarith
  · obtain ⟨i, hi⟩ := hE.isLeast_range_eigenvalues_minEigenvalue.1
    let u : Fin p → ℝ := ⇑(hE.eigenvectorBasis i)
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 : ‖hE.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hE.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [u, dotProduct, Real.norm_eq_abs, sq] using h1
    have hu_eig : Matrix.equicorr (Fin p) ρ *ᵥ u = hE.minEigenvalue • u := by
      simpa [u, hi] using hE.mulVec_eigenvectorBasis i
    have hq : u ⬝ᵥ (Matrix.equicorr (Fin p) ρ *ᵥ u) = hE.minEigenvalue := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
    rw [dotProduct_equicorr_mulVec, hu_norm, mul_one] at hq
    have h2 : 0 ≤ ρ * (∑ j : Fin p, u j) ^ 2 := mul_nonneg hρ0 (sq_nonneg _)
    linarith

theorem dependenceAdjustedSampleSize_equicorr {p : ℕ} (hp : 2 ≤ p) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (N_R : ℕ) :
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    dependenceAdjustedSampleSize N_R
        (Matrix.isHermitian_equicorr (Fin p) ρ).minEigenvalue =
      dependenceAdjustedSampleSize N_R (1 - ρ) := by
  have heig := equicorr_minEigenvalue hp hρ0
  dsimp only at heig ⊢
  rw [heig]

private lemma dependenceAdjustedSampleSize_equicorr_quarter (N : ℕ) :
    dependenceAdjustedSampleSize N (1 - (1 / 4 : ℝ)) = (4 * N + 2) / 3 := by
  rw [dependenceAdjustedSampleSize_def]
  rcases eq_or_ne N 0 with rfl | hN
  · norm_num
  · have hpos : (4 * N + 2) / 3 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hpos]
    have h1 : (3 : ℝ) * (((4 * N + 2) / 3 - 1 : ℕ) : ℝ) < 4 * (N : ℝ) := by
      exact_mod_cast (by omega : 3 * ((4 * N + 2) / 3 - 1) < 4 * N)
    have h2 : 4 * (N : ℝ) ≤ 3 * (((4 * N + 2) / 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 4 * N ≤ 3 * ((4 * N + 2) / 3))
    have hdiv : (N : ℝ) / (1 - (1 / 4 : ℝ)) = 4 * (N : ℝ) / 3 := by ring
    rw [hdiv]
    constructor <;> linarith

private lemma dependenceAdjustedSampleSize_equicorr_half (N : ℕ) :
    dependenceAdjustedSampleSize N (1 - (1 / 2 : ℝ)) = 2 * N := by
  rw [dependenceAdjustedSampleSize_def]
  rw [show (N : ℝ) / (1 - (1 / 2 : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]

private lemma dependenceAdjustedSampleSize_equicorr_three_quarters (N : ℕ) :
    dependenceAdjustedSampleSize N (1 - (3 / 4 : ℝ)) = 4 * N := by
  rw [dependenceAdjustedSampleSize_def]
  rw [show (N : ℝ) / (1 - (3 / 4 : ℝ)) = ((4 * N : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]

/-- Verification of the baseline (`ρ̄ = 0`) Table 4 operating-envelope benchmarks (`N_R` and
`N_{R,IV}`). -/
theorem raoLowerBound_table_benchmarks :
    raoLowerBound 5 5 = 181 ∧ raoLowerBoundResIV 5 5 = 85 ∧
    raoLowerBound 5 10 = 856 ∧ raoLowerBoundResIV 5 10 = 370 ∧
    raoLowerBound 5 15 = 2031 ∧ raoLowerBoundResIV 5 15 = 855 ∧
    raoLowerBound 5 20 = 3706 ∧ raoLowerBoundResIV 5 20 = 1540 ∧
    raoLowerBound 10 5 = 761 ∧ raoLowerBoundResIV 10 5 = 185 ∧
    raoLowerBound 10 10 = 3736 ∧ raoLowerBoundResIV 10 10 = 820 ∧
    raoLowerBound 10 15 = 8961 ∧ raoLowerBoundResIV 10 15 = 1905 ∧
    raoLowerBound 10 20 = 16436 ∧ raoLowerBoundResIV 10 20 = 3440 ∧
    raoLowerBound 15 5 = 1741 ∧ raoLowerBoundResIV 15 5 = 285 ∧
    raoLowerBound 15 10 = 8641 ∧ raoLowerBoundResIV 15 10 = 1270 ∧
    raoLowerBound 15 15 = 20791 ∧ raoLowerBoundResIV 15 15 = 2955 ∧
    raoLowerBound 15 20 = 38191 ∧ raoLowerBoundResIV 15 20 = 5340 ∧
    raoLowerBound 20 5 = 3121 ∧ raoLowerBoundResIV 20 5 = 385 ∧
    raoLowerBound 20 10 = 15571 ∧ raoLowerBoundResIV 20 10 = 1720 ∧
    raoLowerBound 20 15 = 37521 ∧ raoLowerBoundResIV 20 15 = 4005 ∧
    raoLowerBound 20 20 = 68971 ∧ raoLowerBoundResIV 20 20 = 7240 := by
  decide

/-- Full Table 4 verification across all `16 × 3` equicorrelated columns
(`ρ̄ ∈ {1/4, 1/2, 3/4}`) for both Resolution V (`raoLowerBound`) and Resolution IV
(`raoLowerBoundResIV`). -/
theorem table_four_dependence_adjusted_benchmarks :
    let adj := dependenceAdjustedSampleSize
    let q := (1 - (1 / 4 : ℝ))
    let h := (1 - (1 / 2 : ℝ))
    let t := (1 - (3 / 4 : ℝ))
    (adj (raoLowerBound 5 5) q = 242 ∧ adj (raoLowerBoundResIV 5 5) q = 114 ∧
     adj (raoLowerBound 5 10) q = 1142 ∧ adj (raoLowerBoundResIV 5 10) q = 494 ∧
     adj (raoLowerBound 5 15) q = 2708 ∧ adj (raoLowerBoundResIV 5 15) q = 1140 ∧
     adj (raoLowerBound 5 20) q = 4942 ∧ adj (raoLowerBoundResIV 5 20) q = 2054 ∧
     adj (raoLowerBound 10 5) q = 1015 ∧ adj (raoLowerBoundResIV 10 5) q = 247 ∧
     adj (raoLowerBound 10 10) q = 4982 ∧ adj (raoLowerBoundResIV 10 10) q = 1094 ∧
     adj (raoLowerBound 10 15) q = 11948 ∧ adj (raoLowerBoundResIV 10 15) q = 2540 ∧
     adj (raoLowerBound 10 20) q = 21915 ∧ adj (raoLowerBoundResIV 10 20) q = 4587 ∧
     adj (raoLowerBound 15 5) q = 2322 ∧ adj (raoLowerBoundResIV 15 5) q = 380 ∧
     adj (raoLowerBound 15 10) q = 11522 ∧ adj (raoLowerBoundResIV 15 10) q = 1694 ∧
     adj (raoLowerBound 15 15) q = 27722 ∧ adj (raoLowerBoundResIV 15 15) q = 3940 ∧
     adj (raoLowerBound 15 20) q = 50922 ∧ adj (raoLowerBoundResIV 15 20) q = 7120 ∧
     adj (raoLowerBound 20 5) q = 4162 ∧ adj (raoLowerBoundResIV 20 5) q = 514 ∧
     adj (raoLowerBound 20 10) q = 20762 ∧ adj (raoLowerBoundResIV 20 10) q = 2294 ∧
     adj (raoLowerBound 20 15) q = 50028 ∧ adj (raoLowerBoundResIV 20 15) q = 5340 ∧
     adj (raoLowerBound 20 20) q = 91962 ∧ adj (raoLowerBoundResIV 20 20) q = 9654) ∧
    (adj (raoLowerBound 5 5) h = 362 ∧ adj (raoLowerBoundResIV 5 5) h = 170 ∧
     adj (raoLowerBound 5 10) h = 1712 ∧ adj (raoLowerBoundResIV 5 10) h = 740 ∧
     adj (raoLowerBound 5 15) h = 4062 ∧ adj (raoLowerBoundResIV 5 15) h = 1710 ∧
     adj (raoLowerBound 5 20) h = 7412 ∧ adj (raoLowerBoundResIV 5 20) h = 3080 ∧
     adj (raoLowerBound 10 5) h = 1522 ∧ adj (raoLowerBoundResIV 10 5) h = 370 ∧
     adj (raoLowerBound 10 10) h = 7472 ∧ adj (raoLowerBoundResIV 10 10) h = 1640 ∧
     adj (raoLowerBound 10 15) h = 17922 ∧ adj (raoLowerBoundResIV 10 15) h = 3810 ∧
     adj (raoLowerBound 10 20) h = 32872 ∧ adj (raoLowerBoundResIV 10 20) h = 6880 ∧
     adj (raoLowerBound 15 5) h = 3482 ∧ adj (raoLowerBoundResIV 15 5) h = 570 ∧
     adj (raoLowerBound 15 10) h = 17282 ∧ adj (raoLowerBoundResIV 15 10) h = 2540 ∧
     adj (raoLowerBound 15 15) h = 41582 ∧ adj (raoLowerBoundResIV 15 15) h = 5910 ∧
     adj (raoLowerBound 15 20) h = 76382 ∧ adj (raoLowerBoundResIV 15 20) h = 10680 ∧
     adj (raoLowerBound 20 5) h = 6242 ∧ adj (raoLowerBoundResIV 20 5) h = 770 ∧
     adj (raoLowerBound 20 10) h = 31142 ∧ adj (raoLowerBoundResIV 20 10) h = 3440 ∧
     adj (raoLowerBound 20 15) h = 75042 ∧ adj (raoLowerBoundResIV 20 15) h = 8010 ∧
     adj (raoLowerBound 20 20) h = 137942 ∧ adj (raoLowerBoundResIV 20 20) h = 14480) ∧
    (adj (raoLowerBound 5 5) t = 724 ∧ adj (raoLowerBoundResIV 5 5) t = 340 ∧
     adj (raoLowerBound 5 10) t = 3424 ∧ adj (raoLowerBoundResIV 5 10) t = 1480 ∧
     adj (raoLowerBound 5 15) t = 8124 ∧ adj (raoLowerBoundResIV 5 15) t = 3420 ∧
     adj (raoLowerBound 5 20) t = 14824 ∧ adj (raoLowerBoundResIV 5 20) t = 6160 ∧
     adj (raoLowerBound 10 5) t = 3044 ∧ adj (raoLowerBoundResIV 10 5) t = 740 ∧
     adj (raoLowerBound 10 10) t = 14944 ∧ adj (raoLowerBoundResIV 10 10) t = 3280 ∧
     adj (raoLowerBound 10 15) t = 35844 ∧ adj (raoLowerBoundResIV 10 15) t = 7620 ∧
     adj (raoLowerBound 10 20) t = 65744 ∧ adj (raoLowerBoundResIV 10 20) t = 13760 ∧
     adj (raoLowerBound 15 5) t = 6964 ∧ adj (raoLowerBoundResIV 15 5) t = 1140 ∧
     adj (raoLowerBound 15 10) t = 34564 ∧ adj (raoLowerBoundResIV 15 10) t = 5080 ∧
     adj (raoLowerBound 15 15) t = 83164 ∧ adj (raoLowerBoundResIV 15 15) t = 11820 ∧
     adj (raoLowerBound 15 20) t = 152764 ∧ adj (raoLowerBoundResIV 15 20) t = 21360 ∧
     adj (raoLowerBound 20 5) t = 12484 ∧ adj (raoLowerBoundResIV 20 5) t = 1540 ∧
     adj (raoLowerBound 20 10) t = 62284 ∧ adj (raoLowerBoundResIV 20 10) t = 6880 ∧
     adj (raoLowerBound 20 15) t = 150084 ∧ adj (raoLowerBoundResIV 20 15) t = 16020 ∧
     adj (raoLowerBound 20 20) t = 275884 ∧ adj (raoLowerBoundResIV 20 20) t = 28960) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [dependenceAdjustedSampleSize_equicorr_quarter]; decide
  · simp only [dependenceAdjustedSampleSize_equicorr_half]; decide
  · simp only [dependenceAdjustedSampleSize_equicorr_three_quarters]; decide

end Papers.arxiv_2607_26219
