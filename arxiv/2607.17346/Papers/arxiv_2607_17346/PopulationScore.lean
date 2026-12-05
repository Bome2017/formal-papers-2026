module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritam Basu, "The Information Content of
   Krylov Observables: A Machine Learning Approach", arXiv:2607.17346 (v2),
   https://arxiv.org/abs/2607.17346, DOI: https://doi.org/10.1103/hqts-lp2n. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Probability.Moments.ConditionalCovariance
public import PaperLib.Probability.Decision.Admissibility.RaoBlackwell
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Population $R^2$ Score and Information-Theoretic Calibration Bounds

Formalization of Section 6.1 (`sec:mechr2`) of Ritam Basu, *The Information Content of Krylov
Observables: A Machine Learning Approach*, `arXiv:2607.17346v2`:

* `Papers.«arxiv-2607.17346».populationR2`: the population predictive score
  $R^2_\star(X \to Y) = 1 - \mathbb E[\mathrm{Var}(Y \mid X)] / \mathrm{Var}(Y)$
  (`\label{def:rstar}`, `\label{eq:rstar}`).
* `Papers.«arxiv-2607.17346».condExpGiven_minimizes_mse`,
  `Papers.«arxiv-2607.17346».integral_sub_condExpGiven_sq_eq`,
  `Papers.«arxiv-2607.17346».populationR2_eq_one_iff`,
  `Papers.«arxiv-2607.17346».populationR2_eq_one_iff_exists_measurable`,
  `Papers.«arxiv-2607.17346».populationR2_eq_zero_of_indepFun`,
  `Papers.«arxiv-2607.17346».mutualInfoRV_pos_of_populationR2_pos`: $L^2$ projection optimality and
  faithfulness (`\label{lem:r2}`(i)).
* `Papers.«arxiv-2607.17346».nonGaussianity`,
  `Papers.«arxiv-2607.17346».nonGaussianity_nonneg`,
  `Papers.«arxiv-2607.17346».mutualInfoRV_ge_calibration_bound`,
  `Papers.«arxiv-2607.17346».mutualInfoRV_gaussian_eq`: Gaussian calibration identity and
  marginal non-Gaussianity lower bound on mutual information (`\label{lem:r2}`(ii),
  `\label{eq:mibound}`).
* `Papers.«arxiv-2607.17346».populationR2_comp_le`,
  `Papers.«arxiv-2607.17346».populationR2_comp_equiv`: data-processing monotonicity and invariance
  under measurable reparametrizations (`\label{lem:r2}`(iii)).
* `Papers.«arxiv-2607.17346».predictorR2_le_populationR2`,
  `Papers.«arxiv-2607.17346».trainedGapDecomp`,
  `Papers.«arxiv-2607.17346».trained_gap_eq_pop_gap_add_delta`: predictor lower-bound principle
  and directional gap decomposition (`\label{rem:trained}`, `\label{eq:gapdecomp}`).
* `Papers.«arxiv-2607.17346».gaussianSumPairMeasure`,
  `Papers.«arxiv-2607.17346».mutualInfoRV_gaussianSumPairMeasure`: domain-authentic bivariate
  Gaussian calibration witness.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_17346

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory

/-! ### Population $R^2$ Score and Basic Properties -/

section PopulationR2

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-- The **population score** $R^2_\star(X \to Y) = 1 - \mathbb E[\mathrm{Var}(Y \mid X)] /
\mathrm{Var}(Y)$ of predicting a real-valued target $Y$ from an observable $X$ under $P$. -/
noncomputable def populationR2 (X : Ω → α) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  1 - (∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P) / Var[Y; P]

/-- Definitional unfolding of `populationR2`. -/
theorem populationR2_def (X : Ω → α) (Y : Ω → ℝ) (P : Measure Ω) :
    populationR2 X Y P = 1 - (∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P) / Var[Y; P] := by
  rfl

/-- By the law of total variance, when `0 < Var[Y; P]`, the population score equals the explained
variance ratio $\mathrm{Var}(\mathbb E[Y \mid X]) / \mathrm{Var}(Y)$. -/
theorem populationR2_eq_variance_condExpGiven_div {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P]) :
    populationR2 X Y P = Var[ProbabilityTheory.condExpGiven X Y P; P] / Var[Y; P] := by
  have htot := ProbabilityTheory.integral_condVarGiven_add_variance hX hY
  rw [populationR2_def]
  change 1 - P[ProbabilityTheory.condVarGiven X Y P] / Var[Y; P] = _
  have hsub : P[ProbabilityTheory.condVarGiven X Y P] =
      Var[Y; P] - Var[ProbabilityTheory.condExpGiven X Y P; P] := by linarith
  rw [hsub]
  field_simp [hVar.ne']
  ring

/-- When `0 < Var[Y; P]`, the population score is nonnegative. -/
theorem populationR2_nonneg {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P]) :
    0 ≤ populationR2 X Y P := by
  rw [populationR2_eq_variance_condExpGiven_div hX hY hVar]
  exact div_nonneg (variance_nonneg _ _) hVar.le

/-- The population score is always at most `1`. -/
theorem populationR2_le_one (X : Ω → α) (Y : Ω → ℝ) (P : Measure Ω) :
    populationR2 X Y P ≤ 1 := by
  rw [populationR2_def]
  have hnn : 0 ≤ ∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P :=
    integral_nonneg_of_ae (ProbabilityTheory.condVarGiven_nonneg X Y P)
  have hdiv : 0 ≤ (∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P) / Var[Y; P] :=
    div_nonneg hnn (variance_nonneg Y P)
  linarith

private lemma condVarGiven_affine_ae {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) (a b : ℝ) :
    ProbabilityTheory.condVarGiven X (fun ω ↦ a * Y ω + b) P =ᵐ[P]
      fun ω ↦ a ^ 2 * ProbabilityTheory.condVarGiven X Y P ω := by
  have hf : (fun ω ↦ a * Y ω + b) = (a • Y) + fun _ ↦ b := by
    ext ω; simp [smul_eq_mul]
  rw [ProbabilityTheory.condVarGiven_def, hf]
  have hadd := ProbabilityTheory.condVar_add_ae (m := MeasurableSpace.comap X ‹_›)
    (hY.const_smul a) (memLp_const b)
  have hcov : cov[a • Y, fun _ ↦ b; P | MeasurableSpace.comap X ‹_›] = 0 :=
    ProbabilityTheory.condCov_const_right hX.comap_le (a • Y) b
  have hvb : Var[fun _ ↦ b; P | MeasurableSpace.comap X ‹_›] = 0 :=
    condVar_const hX.comap_le b
  have hsmul := condVar_smul (m := MeasurableSpace.comap X ‹_›) (μ := P) a Y
  filter_upwards [hadd, hsmul] with ω h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1, hcov, hvb, h2]
  simp [ProbabilityTheory.condVarGiven_def]

/-- Invariance of the population score under nondegenerate affine transformations of the target. -/
theorem populationR2_affine_target {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    populationR2 X (fun ω ↦ a * Y ω + b) P = populationR2 X Y P := by
  rw [populationR2_def, populationR2_def]
  have hvar : Var[fun ω ↦ a * Y ω + b; P] = a ^ 2 * Var[Y; P] := by
    rw [variance_add_const (hY.aestronglyMeasurable.const_mul a) b, variance_const_mul]
  have hint : ∫ ω, ProbabilityTheory.condVarGiven X (fun ω ↦ a * Y ω + b) P ω ∂P =
      a ^ 2 * ∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P := by
    rw [integral_congr_ae (condVarGiven_affine_ae hX hY a b), integral_const_mul]
  rw [hint, hvar, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

end PopulationR2

/-! ### $L^2$ Projection Optimality and Faithfulness -/

section OptimalityAndFaithfulness

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-- The conditional expectation `condExpGiven X Y P` minimizes the mean-square prediction error
among all measurable predictors `f ∘ X` in `L²(P)`. -/
theorem condExpGiven_minimizes_mse {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P)
    {f : α → ℝ} (hf : Measurable f) (hfX : MemLp (f ∘ X) 2 P) :
    ∫ ω, (Y ω - ProbabilityTheory.condExpGiven X Y P ω) ^ 2 ∂P ≤
      ∫ ω, (Y ω - f (X ω)) ^ 2 ∂P := by
  rw [ProbabilityTheory.integral_sub_comp_sq_eq_add hX hY hf hfX]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The minimum mean-square error attained by `condExpGiven X Y P` equals
`(1 - populationR2 X Y P) * Var[Y; P]`. -/
theorem integral_sub_condExpGiven_sq_eq {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) :
    ∫ ω, (Y ω - ProbabilityTheory.condExpGiven X Y P ω) ^ 2 ∂P =
      (1 - populationR2 X Y P) * Var[Y; P] := by
  rw [← ProbabilityTheory.integral_condVarGiven hX Y, populationR2_def]
  rcases (variance_nonneg Y P).eq_or_lt with h0 | hpos
  · have htot := ProbabilityTheory.integral_condVarGiven_add_variance hX hY
    have hnn1 : 0 ≤ P[ProbabilityTheory.condVarGiven X Y P] :=
      integral_nonneg_of_ae (ProbabilityTheory.condVarGiven_nonneg X Y P)
    have hnn2 : 0 ≤ Var[ProbabilityTheory.condExpGiven X Y P; P] := variance_nonneg _ _
    have hc0 : ∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P = 0 := by
      change P[ProbabilityTheory.condVarGiven X Y P] = 0
      linarith
    rw [hc0, ← h0]
    simp
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hpos.ne']

/-- When `0 < Var[Y; P]`, the population score equals `1` if and only if `Y` agrees almost
everywhere with its conditional expectation given `X`. -/
theorem populationR2_eq_one_iff {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P]) :
    populationR2 X Y P = 1 ↔ Y =ᵐ[P] ProbabilityTheory.condExpGiven X Y P := by
  rw [populationR2_def]
  have h1 : (1 - (∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P) / Var[Y; P] = 1) ↔
      (∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P) / Var[Y; P] = 0 := by
    constructor <;> intro h <;> linarith
  rw [h1, div_eq_zero_iff, or_iff_left hVar.ne']
  have hint : Integrable (ProbabilityTheory.condVarGiven X Y P) P := by
    rw [ProbabilityTheory.condVarGiven_def]; exact integrable_condVar
  rw [integral_eq_zero_iff_of_nonneg_ae (ProbabilityTheory.condVarGiven_nonneg X Y P) hint,
    ProbabilityTheory.condVarGiven_def, ProbabilityTheory.condExpGiven_def]
  exact ProbabilityTheory.condVar_ae_eq_zero_iff hX.comap_le hY

/-- When `0 < Var[Y; P]`, the population score equals `1` if and only if `Y` agrees almost
everywhere with a measurable function of `X`. -/
theorem populationR2_eq_one_iff_exists_measurable {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P]) :
    populationR2 X Y P = 1 ↔ ∃ g : α → ℝ, Measurable g ∧ Y =ᵐ[P] g ∘ X := by
  rw [populationR2_eq_one_iff hX hY hVar]
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hEq⟩ ↦ ?_⟩
  · obtain ⟨g, hg, hce⟩ := ProbabilityTheory.exists_measurable_condExpGiven X Y P
    exact ⟨g, hg, h.trans (EventuallyEq.of_eq hce)⟩
  · have hgX_int : Integrable (g ∘ X) P := (integrable_congr hEq).mp (hY.integrable one_le_two)
    have hgX_sm : StronglyMeasurable[MeasurableSpace.comap X ‹_›] (g ∘ X) :=
      (hg.comp (comap_measurable X)).stronglyMeasurable
    have hce : ProbabilityTheory.condExpGiven X (g ∘ X) P = g ∘ X := by
      rw [ProbabilityTheory.condExpGiven_def]
      exact condExp_of_stronglyMeasurable hX.comap_le hgX_sm hgX_int
    have hcongr :
        ProbabilityTheory.condExpGiven X Y P =ᵐ[P]
          ProbabilityTheory.condExpGiven X (g ∘ X) P := by
      rw [ProbabilityTheory.condExpGiven_def, ProbabilityTheory.condExpGiven_def]
      exact condExp_congr_ae hEq
    exact hEq.trans (EventuallyEq.symm (hcongr.trans (EventuallyEq.of_eq hce)))

/-- Independent random variables have zero population score when `0 < Var[Y; P]`. -/
theorem populationR2_eq_zero_of_indepFun {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P)
    (hind : X ⟂ᵢ[P] Y) (hVar : 0 < Var[Y; P]) :
    populationR2 X Y P = 0 := by
  let Y' : Ω → ℝ := hY.aemeasurable.mk Y
  have hY'_meas : Measurable Y' := hY.aemeasurable.measurable_mk
  have hY_eq : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hind' : Y' ⟂ᵢ[P] X := (hind.congr .rfl hY_eq).symm
  have hindp : Indep (MeasurableSpace.comap Y' inferInstance)
      (MeasurableSpace.comap X ‹_›) P :=
    (IndepFun_iff_Indep Y' X P).mp hind'
  have hce' : P[Y' | MeasurableSpace.comap X ‹_›] =ᵐ[P] fun _ ↦ P[Y'] :=
    condExp_indep_eq hY'_meas.comap_le hX.comap_le
      (comap_measurable Y').stronglyMeasurable hindp
  have hce : ProbabilityTheory.condExpGiven X Y P =ᵐ[P] fun _ ↦ P[Y] := by
    rw [ProbabilityTheory.condExpGiven_def]
    refine (condExp_congr_ae hY_eq).trans (hce'.trans ?_)
    rw [integral_congr_ae hY_eq]
  have hvar0 : Var[ProbabilityTheory.condExpGiven X Y P; P] = 0 := by
    rw [variance_congr hce, variance_eq_integral measurable_const.aemeasurable]
    simp
  rw [populationR2_eq_variance_condExpGiven_div hX hY hVar, hvar0, zero_div]

/-- Positivity of `populationR2` implies strictly positive mutual information. -/
theorem mutualInfoRV_pos_of_populationR2_pos {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P)
    (hVar : 0 < Var[Y; P]) (hR2 : 0 < populationR2 X Y P) :
    0 < InformationTheory.mutualInfoRV X Y P := by
  rw [pos_iff_ne_zero]
  intro h0
  have hind : X ⟂ᵢ[P] Y :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX.aemeasurable hY.aemeasurable).mp h0
  have hzero := populationR2_eq_zero_of_indepFun hX hY hind hVar
  linarith

end OptimalityAndFaithfulness

/-! ### Gaussian Calibration and Non-Gaussianity Lower Bound -/

section Calibration

/-- The marginal **non-Gaussianity** (negentropy)
$c_Y = \tfrac12 \ln(2\pi e\,\mathrm{Var}(Y)) - h(Y)$ of a real random variable $Y$ under $P$. -/
noncomputable def nonGaussianity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[Y; P]) -
    (InformationTheory.diffEntropy (P.map Y)).toReal

/-- Definitional unfolding of `nonGaussianity`. -/
theorem nonGaussianity_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Y : Ω → ℝ) (P : Measure Ω) :
    nonGaussianity Y P =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[Y; P]) -
        (InformationTheory.diffEntropy (P.map Y)).toReal := by
  rfl

private lemma memLp_id_map_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : Ω → ℝ} {P : Measure Ω} (hY : MemLp Y 2 P) :
    MemLp (id : ℝ → ℝ) 2 (P.map Y) :=
  (memLp_map_measure_iff measurable_id.aestronglyMeasurable hY.aemeasurable).mpr hY

private lemma nonGaussianity_eq_toReal_klDiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P])
    (hBot : InformationTheory.diffEntropy (P.map Y) ≠ ⊥) :
    let νY := gaussianReal (∫ ω, Y ω ∂P) (Var[Y; P]).toNNReal
    klDiv (P.map Y) νY ≠ ∞ ∧ nonGaussianity Y P = (klDiv (P.map Y) νY).toReal := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have h2map : MemLp (id : ℝ → ℝ) 2 (P.map Y) := memLp_id_map_of_memLp hY
  have hVar_map : Var[id; P.map Y] = Var[Y; P] := variance_id_map hY.aemeasurable
  have hMean_map : ∫ y, y ∂(P.map Y) = ∫ ω, Y ω ∂P :=
    integral_map hY.aemeasurable measurable_id.aestronglyMeasurable
  have hbridge := InformationTheory.diffEntropy_eq_gaussian_sub_klDiv h2map (hVar_map ▸ hVar)
  rw [hVar_map, hMean_map] at hbridge
  set νY := gaussianReal (∫ ω, Y ω ∂P) (Var[Y; P]).toNNReal
  have hne_top : klDiv (P.map Y) νY ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hbridge
    exact hBot hbridge
  refine ⟨hne_top, ?_⟩
  rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_sub] at hbridge
  rw [nonGaussianity_def, hbridge, EReal.toReal_coe]
  ring

/-- The marginal non-Gaussianity `nonGaussianity Y P` is always nonnegative for square-integrable
nondegenerate targets with finite differential entropy. -/
theorem nonGaussianity_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P])
    (hBot : InformationTheory.diffEntropy (P.map Y) ≠ ⊥) :
    0 ≤ nonGaussianity Y P := by
  rw [(nonGaussianity_eq_toReal_klDiv hY hVar hBot).2]
  exact ENNReal.toReal_nonneg

private lemma memLp_id_condKernel_ae {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : MemLp Y 2 P) :
    let ρ := P.map fun ω ↦ (X ω, Y ω)
    ∀ᵐ x ∂ρ.fst, MemLp (id : ℝ → ℝ) 2 (ρ.condKernel x) := by
  intro ρ
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hint_sq : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ :=
    (integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable hXY).mpr
      hY.integrable_sq
  filter_upwards [hint_sq.condKernel_ae] with x hx
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hx

private lemma condKernel_integral_comp_ae_eq_condExp {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : AEMeasurable Y P) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hint : Integrable (φ ∘ Y) P) :
    let ρ := P.map fun ω ↦ (X ω, Y ω)
    let mφ : α → ℝ := fun x ↦ ∫ y, φ y ∂(ρ.condKernel x)
    AEStronglyMeasurable mφ ρ.fst ∧ Integrable mφ ρ.fst ∧
      mφ ∘ X =ᵐ[P] P[φ ∘ Y | MeasurableSpace.comap X ‹_›] := by
  intro ρ mφ
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX.aemeasurable hY
  have hf_int : Integrable (fun p : α × ℝ ↦ φ p.2) ρ :=
    (integrable_map_measure (hφ.comp measurable_snd).aestronglyMeasurable hXY).mpr hint
  have hm_aesm : AEStronglyMeasurable mφ ρ.fst := hf_int.1.integral_condKernel
  have hm_int : Integrable mφ ρ.fst := by
    refine hf_int.integral_norm_condKernel.mono hm_aesm (Eventually.of_forall fun x ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  refine ⟨hm_aesm, hm_int, ?_⟩
  have hm_map : AEStronglyMeasurable mφ (P.map X) := hfst ▸ hm_aesm
  let mφ' : α → ℝ := hm_map.mk mφ
  have hm_comp_ae : mφ ∘ X =ᵐ[P] mφ' ∘ X := ae_eq_comp hX.aemeasurable hm_map.ae_eq_mk
  have hm_sm_comap : AEStronglyMeasurable[MeasurableSpace.comap X ‹_›] (mφ ∘ X) P :=
    ⟨mφ' ∘ X, hm_map.stronglyMeasurable_mk.comp_measurable (comap_measurable X), hm_comp_ae⟩
  have hm_comp_int : Integrable (mφ ∘ X) P :=
    (integrable_map_measure hm_map hX.aemeasurable).mp (hfst ▸ hm_int)
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hint
    (fun s _ _ ↦ hm_comp_int.integrableOn) (fun s hs _ ↦ ?_) hm_sm_comap
  rcases hs with ⟨t, ht, rfl⟩
  have h_lhs : ∫ ω in X ⁻¹' t, (mφ ∘ X) ω ∂P = ∫ x in t, mφ x ∂ρ.fst := by
    rw [hfst]
    exact (setIntegral_map ht hm_map hX.aemeasurable).symm
  have h_rhs : ∫ ω in X ⁻¹' t, (φ ∘ Y) ω ∂P = ∫ p in t ×ˢ Set.univ, φ p.2 ∂ρ := by
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (t ×ˢ Set.univ) = X ⁻¹' t := by
      ext ω; simp
    rw [← hpre]
    exact (setIntegral_map (ht.prod MeasurableSet.univ)
      (hφ.comp measurable_snd).aestronglyMeasurable hXY).symm
  rw [h_lhs, h_rhs]
  exact Measure.setIntegral_condKernel_univ_right ht hf_int.integrableOn

private lemma condKernel_moments_ae_eq {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : MemLp Y 2 P) :
    let ρ := P.map fun ω ↦ (X ω, Y ω)
    let m : α → ℝ := fun x ↦ ∫ y, y ∂(ρ.condKernel x)
    let v : α → ℝ := fun x ↦ Var[id; ρ.condKernel x]
    AEStronglyMeasurable m ρ.fst ∧ AEStronglyMeasurable v ρ.fst ∧
      Integrable v ρ.fst ∧ Integrable (fun x ↦ (m x - ∫ ω, Y ω ∂P) ^ 2) ρ.fst ∧
      m ∘ X =ᵐ[P] ProbabilityTheory.condExpGiven X Y P ∧
      v ∘ X =ᵐ[P] ProbabilityTheory.condVarGiven X Y P := by
  intro ρ m v
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable
  obtain ⟨hm_aesm, _, hm_ce⟩ :=
    condKernel_integral_comp_ae_eq_condExp hX hY.aemeasurable measurable_id
      (hY.integrable one_le_two)
  obtain ⟨hm2_aesm, _, hm2_ce⟩ :=
    condKernel_integral_comp_ae_eq_condExp hX hY.aemeasurable (measurable_id.pow_const 2)
      hY.integrable_sq
  have hm_eq : m ∘ X =ᵐ[P] ProbabilityTheory.condExpGiven X Y P := by
    rw [ProbabilityTheory.condExpGiven_def]
    exact hm_ce
  have hv_ae_fst : ∀ᵐ x ∂ρ.fst, v x = (∫ y, id y ^ 2 ∂(ρ.condKernel x)) - (m x) ^ 2 := by
    filter_upwards [memLp_id_condKernel_ae hX hY] with x hx
    exact variance_eq_sub hx
  have hv_aesm : AEStronglyMeasurable v ρ.fst := by
    refine (hm2_aesm.sub (hm_aesm.pow 2)).congr ?_
    filter_upwards [hv_ae_fst] with x hx
    exact hx.symm
  have hv_ae_P : ∀ᵐ ω ∂P, v (X ω) = (∫ y, id y ^ 2 ∂(ρ.condKernel (X ω))) - (m (X ω)) ^ 2 :=
    ae_of_ae_map hX.aemeasurable (hfst ▸ hv_ae_fst)
  have hv_ce : v ∘ X =ᵐ[P] ProbabilityTheory.condVarGiven X Y P := by
    have hcv := ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp hX.comap_le hY
    filter_upwards [hv_ae_P, hm_ce, hm2_ce, hcv] with ω h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at h1 h2 h3 h4 ⊢
    rw [ProbabilityTheory.condVarGiven_def, h4, h1]
    dsimp only [m, ρ]
    rw [h2, h3]
    rfl
  have hv_int_P : Integrable (v ∘ X) P := by
    have hcv_eq : Var[Y; P | MeasurableSpace.comap X ‹_›] =ᵐ[P] v ∘ X := by
      rw [ProbabilityTheory.condVarGiven_def] at hv_ce
      exact hv_ce.symm
    exact integrable_condVar.congr hcv_eq
  have hv_int_fst : Integrable v ρ.fst := by
    rw [hfst]
    exact (integrable_map_measure (hfst ▸ hv_aesm) hX.aemeasurable).mpr hv_int_P
  have hm_sq_int_P : Integrable (fun ω ↦ (m (X ω) - ∫ ω', Y ω' ∂P) ^ 2) P := by
    have hce_sq : Integrable (fun ω ↦
        (ProbabilityTheory.condExpGiven X Y P ω - ∫ ω', Y ω' ∂P) ^ 2) P := by
      rw [ProbabilityTheory.condExpGiven_def]
      exact ((hY.condExp one_le_two).sub (memLp_const _)).integrable_sq
    refine hce_sq.congr ?_
    filter_upwards [hm_eq] with ω hω
    dsimp only [Function.comp_apply] at hω
    rw [hω]
  have hm_sq_aesm : AEStronglyMeasurable (fun x ↦ (m x - ∫ ω, Y ω ∂P) ^ 2) ρ.fst :=
    (hm_aesm.sub aestronglyMeasurable_const).pow 2
  have hm_sq_int_fst : Integrable (fun x ↦ (m x - ∫ ω, Y ω ∂P) ^ 2) ρ.fst := by
    rw [hfst]
    exact (integrable_map_measure (hfst ▸ hm_sq_aesm) hX.aemeasurable).mpr hm_sq_int_P
  exact ⟨hm_aesm, hv_aesm, hv_int_fst, hm_sq_int_fst, hm_eq, hv_ce⟩

private lemma klDiv_fst_prod_eq_lintegral_condKernel {α : Type*} [MeasurableSpace α]
    (ρ : Measure (α × ℝ)) [IsProbabilityMeasure ρ] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    klDiv ρ (ρ.fst.prod ν) = ∫⁻ x, klDiv (ρ.condKernel x) ν ∂ρ.fst := by
  have hfst_prod : (ρ.fst.prod ν).fst = ρ.fst := Measure.fst_prod
  have hprod : ρ.fst.prod ν = (ρ.fst.prod ν).fst ⊗ₘ Kernel.const α ν := by
    rw [hfst_prod]
    exact Measure.compProd_const.symm
  have hcond : ∀ᵐ x ∂ρ.fst, (ρ.fst.prod ν).condKernel x = ν := by
    have h := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (Kernel.const α ν) hprod
    rw [hfst_prod] at h
    filter_upwards [h] with x hx
    exact hx.symm
  have hchain := TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel (ρ := ρ) (σ := ρ.fst.prod ν)
  rw [hfst_prod, klDiv_self, zero_add] at hchain
  rw [hchain]
  refine lintegral_congr_ae ?_
  filter_upwards [hcond] with x hx
  rw [hx]

/-- **Information calibration lower bound**: for any square-integrable nondegenerate target $Y$
with finite differential entropy and $R^2_\star(X \to Y) < 1$,
$$I(X; Y) \ge -\tfrac12 \ln\!\big(1 - R^2_\star(X \to Y)\big) - c_Y.$$ -/
theorem mutualInfoRV_ge_calibration_bound {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : MemLp Y 2 P) (hVar : 0 < Var[Y; P])
    (hR2 : populationR2 X Y P < 1)
    (hBot : InformationTheory.diffEntropy (P.map Y) ≠ ⊥) :
    ENNReal.ofReal (-2⁻¹ * Real.log (1 - populationR2 X Y P) - nonGaussianity Y P) ≤
      InformationTheory.mutualInfoRV X Y P := by
  by_cases hmi : InformationTheory.mutualInfoRV X Y P = ∞
  · rw [hmi]; exact le_top
  let ρ : Measure (α × ℝ) := P.map fun ω ↦ (X ω, Y ω)
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable
  have hsnd : ρ.snd = P.map Y := Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable
  let mY : ℝ := ∫ ω, Y ω ∂P
  let vY : ℝ≥0 := (Var[Y; P]).toNNReal
  have hvY_coe : (vY : ℝ) = Var[Y; P] := Real.coe_toNNReal _ hVar.le
  have hvY_ne : vY ≠ 0 := (Real.toNNReal_pos.mpr hVar).ne'
  let νY : Measure ℝ := gaussianReal mY vY
  obtain ⟨hklY_ne_top, hcY_eq⟩ := nonGaussianity_eq_toReal_klDiv hY hVar hBot
  have hgolden := InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρ νY
  rw [hsnd, ← InformationTheory.mutualInfoRV_def] at hgolden
  have hkl_prod_ne_top : klDiv ρ (ρ.fst.prod νY) ≠ ∞ := by
    rw [hgolden]
    exact ENNReal.add_ne_top.mpr ⟨hmi, hklY_ne_top⟩
  have hchain := klDiv_fst_prod_eq_lintegral_condKernel ρ νY
  have hlin_lt_top : ∫⁻ x, klDiv (ρ.condKernel x) νY ∂ρ.fst < ∞ := by
    rw [← hchain]
    exact lt_top_iff_ne_top.mpr hkl_prod_ne_top
  have hK_meas : Measurable fun x ↦ klDiv (ρ.condKernel x) νY :=
    ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel (Kernel.const α νY)
  have hK_lt_ae : ∀ᵐ x ∂ρ.fst, klDiv (ρ.condKernel x) νY < ∞ :=
    ae_lt_top hK_meas hlin_lt_top.ne
  let m : α → ℝ := fun x ↦ ∫ y, y ∂(ρ.condKernel x)
  let v : α → ℝ := fun x ↦ Var[id; ρ.condKernel x]
  obtain ⟨_, _, hv_int, hmsq_int, hm_ce, hv_ce⟩ := condKernel_moments_ae_eq hX hY
  have hv_pos_ae : ∀ᵐ x ∂ρ.fst, 0 < v x := by
    filter_upwards [memLp_id_condKernel_ae hX hY, hK_lt_ae] with x hx2 hxK
    rcases (variance_nonneg id (ρ.condKernel x)).eq_or_lt with h0 | hpos
    · exfalso
      have hdir := InformationTheory.eq_dirac_of_variance_id_eq_zero hx2 h0.symm
      rw [hdir, ← gaussianReal_zero_var] at hxK
      exact hxK.ne (InformationTheory.klDiv_gaussianReal_zero_left _ mY hvY_ne)
    · exact hpos
  let Vcond : ℝ := ∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P
  have hVcond_pos : 0 < Vcond := by
    have hsub : 0 < Vcond / Var[Y; P] := by
      rw [populationR2_def] at hR2
      change 1 - Vcond / Var[Y; P] < 1 at hR2
      linarith
    exact (div_pos_iff_of_pos_right hVar).mp hsub
  have h1sub : 1 - populationR2 X Y P = Vcond / Var[Y; P] := by
    rw [populationR2_def]
    ring
  let lower : α → ℝ := fun x ↦
    -2⁻¹ * Real.log (1 - populationR2 X Y P) +
      2⁻¹ * ((v x + (m x - mY) ^ 2) / Var[Y; P] - v x / Vcond)
  have hpt_ae : ∀ᵐ x ∂ρ.fst, lower x ≤ (klDiv (ρ.condKernel x) νY).toReal := by
    filter_upwards [memLp_id_condKernel_ae hX hY, hv_pos_ae, hK_lt_ae] with x hx2 hvx hKx
    have hle_kl :
        klDiv (gaussianReal (m x) (v x).toNNReal) νY ≤ klDiv (ρ.condKernel x) νY :=
      InformationTheory.klDiv_gaussianReal_variance_le_klDiv hx2 hvx mY hvY_ne
    have hle_toReal := ENNReal.toReal_mono hKx.ne hle_kl
    have hvx_ne : (v x).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvx).ne'
    have hgauss := InformationTheory.toReal_klDiv_gaussianReal (m x) mY hvx_ne hvY_ne
    rw [Real.coe_toNNReal _ hvx.le, hvY_coe] at hgauss
    rw [hgauss] at hle_toReal
    have htan : 1 - v x / Vcond ≤ -Real.log (v x / Vcond) := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hvx hVcond_pos)]
    have hlog_id :
        Real.log (Var[Y; P] / v x) =
          -Real.log (1 - populationR2 X Y P) - Real.log (v x / Vcond) := by
      rw [h1sub, Real.log_div hVar.ne' hvx.ne', Real.log_div hVcond_pos.ne' hVar.ne',
        Real.log_div hvx.ne' hVcond_pos.ne']
      ring
    refine le_trans ?_ hle_toReal
    dsimp only [lower]
    rw [hlog_id]
    linarith
  have hK_int : Integrable (fun x ↦ (klDiv (ρ.condKernel x) νY).toReal) ρ.fst := by
    refine ⟨hK_meas.aemeasurable.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlin_lt_top
    simpa [Real.eNorm_of_nonneg ENNReal.toReal_nonneg] using ENNReal.ofReal_toReal_le
  have hlower_int : Integrable lower ρ.fst := by
    have hlin : Integrable (fun x ↦
        (v x + (m x - mY) ^ 2) / Var[Y; P] - v x / Vcond) ρ.fst :=
      ((hv_int.add hmsq_int).div_const _).sub (hv_int.div_const _)
    exact (integrable_const _).add (hlin.const_mul 2⁻¹)
  have hint_mono := integral_mono_ae hlower_int hK_int hpt_ae
  have hv_int_eq : ∫ x, v x ∂ρ.fst = Vcond := by
    rw [hfst, integral_map hX.aemeasurable
      (hfst ▸ (condKernel_moments_ae_eq hX hY).2.1)]
    exact integral_congr_ae hv_ce
  have hmsq_int_eq : ∫ x, (m x - mY) ^ 2 ∂ρ.fst =
      Var[ProbabilityTheory.condExpGiven X Y P; P] := by
    have hmean_ce : ∫ ω, ProbabilityTheory.condExpGiven X Y P ω ∂P = mY := by
      rw [ProbabilityTheory.condExpGiven_def]
      exact integral_condExp hX.comap_le
    have hsub_ae : (fun ω ↦ (m (X ω) - mY) ^ 2) =ᵐ[P]
        fun ω ↦ (ProbabilityTheory.condExpGiven X Y P ω - mY) ^ 2 := by
      filter_upwards [hm_ce] with ω hω
      dsimp only [Function.comp_apply, m, ρ] at hω ⊢
      rw [hω]
    rw [hfst, integral_map hX.aemeasurable
      (hfst ▸ ((condKernel_moments_ae_eq hX hY).1.sub aestronglyMeasurable_const).pow 2)]
    rw [integral_congr_ae hsub_ae, ProbabilityTheory.condExpGiven_def,
      variance_eq_integral (hY.condExp one_le_two).aemeasurable,
      ← ProbabilityTheory.condExpGiven_def, hmean_ce]
  have hlower_eq : ∫ x, lower x ∂ρ.fst = -2⁻¹ * Real.log (1 - populationR2 X Y P) := by
    have hsum_int : Integrable (fun x ↦ v x + (m x - mY) ^ 2) ρ.fst := hv_int.add hmsq_int
    have hlin_int : Integrable (fun x ↦
        (v x + (m x - mY) ^ 2) / Var[Y; P] - v x / Vcond) ρ.fst :=
      (hsum_int.div_const _).sub (hv_int.div_const _)
    change ∫ x, (-2⁻¹ * Real.log (1 - populationR2 X Y P) +
      2⁻¹ * ((v x + (m x - mY) ^ 2) / Var[Y; P] - v x / Vcond)) ∂ρ.fst = _
    rw [integral_add (integrable_const _) (hlin_int.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul,
      integral_sub (hsum_int.div_const _) (hv_int.div_const _), integral_div, integral_div,
      integral_add hv_int hmsq_int, hv_int_eq, hmsq_int_eq,
      ProbabilityTheory.integral_condVarGiven_add_variance hX hY,
      div_self hVar.ne', div_self hVcond_pos.ne', sub_self, mul_zero, add_zero]
  have hK_eq : ∫ x, (klDiv (ρ.condKernel x) νY).toReal ∂ρ.fst =
      (InformationTheory.mutualInfoRV X Y P).toReal + nonGaussianity Y P := by
    rw [integral_toReal hK_meas.aemeasurable hK_lt_ae, ← hchain, hgolden,
      ENNReal.toReal_add hmi hklY_ne_top, hcY_eq]
  rw [hlower_eq, hK_eq] at hint_mono
  rw [← ENNReal.ofReal_toReal hmi]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Gaussian calibration identity**: when $Y \sim \mathcal N(m_Y, v_Y)$ with $v_Y > 0$ and the
conditional law of $Y$ given $X = x$ is $\mathcal N(m(x), v_c)$ almost surely with constant
conditional variance $v_c > 0$, mutual information equals $-\tfrac12 \ln(1 - R^2_\star(X \to Y))$.
-/
theorem mutualInfoRV_gaussian_eq {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : AEMeasurable Y P)
    (mY : ℝ) {vY : ℝ≥0} (hvY : 0 < vY) (hmapY : P.map Y = gaussianReal mY vY)
    (m : α → ℝ) {vc : ℝ≥0} (hvc : 0 < vc)
    (hcond : ∀ᵐ x ∂(P.map X),
      (P.map (fun ω ↦ (X ω, Y ω))).condKernel x = gaussianReal (m x) vc) :
    InformationTheory.mutualInfoRV X Y P =
      ENNReal.ofReal (-2⁻¹ * Real.log (1 - populationR2 X Y P)) := by
  have hY_memLp : MemLp Y 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hY).mp
      (hmapY ▸ memLp_id_gaussianReal 2)
  have hVar_eq : Var[Y; P] = vY := by
    rw [← variance_id_map hY, hmapY, variance_id_gaussianReal]
  have hMean_eq : ∫ ω, Y ω ∂P = mY := by
    have hm : ∫ y : ℝ, y ∂(P.map Y) = ∫ ω, Y ω ∂P :=
      integral_map hY aestronglyMeasurable_id
    rw [← hm, hmapY, integral_id_gaussianReal]
  let ρ : Measure (α × ℝ) := P.map fun ω ↦ (X ω, Y ω)
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX.aemeasurable hY
  have hsnd : ρ.snd = P.map Y := Measure.snd_map_prodMk₀ hX.aemeasurable hY
  let νY : Measure ℝ := gaussianReal mY vY
  have hgolden := InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρ νY
  rw [hsnd, hmapY, klDiv_self, add_zero, ← InformationTheory.mutualInfoRV_def] at hgolden
  have hchain := klDiv_fst_prod_eq_lintegral_condKernel ρ νY
  rw [← hgolden, hchain]
  have hm_eq_ae : ∀ᵐ x ∂ρ.fst, (∫ y, y ∂(ρ.condKernel x)) = m x := by
    rw [hfst]
    filter_upwards [hcond] with x hx
    rw [hx, integral_id_gaussianReal]
  have hv_eq_ae : ∀ᵐ x ∂ρ.fst, Var[id; ρ.condKernel x] = vc := by
    rw [hfst]
    filter_upwards [hcond] with x hx
    rw [hx, variance_id_gaussianReal]
  have hm_aesm := (condKernel_moments_ae_eq hX hY_memLp).1
  have hmsq_int := (condKernel_moments_ae_eq hX hY_memLp).2.2.2.1
  have hm_ce := (condKernel_moments_ae_eq hX hY_memLp).2.2.2.2.1
  have hv_ce := (condKernel_moments_ae_eq hX hY_memLp).2.2.2.2.2
  have hm_ce' : m ∘ X =ᵐ[P] ProbabilityTheory.condExpGiven X Y P := by
    have hm_X : m ∘ X =ᵐ[P] (fun x ↦ ∫ y, y ∂(ρ.condKernel x)) ∘ X :=
      (ae_of_ae_map hX.aemeasurable (hfst ▸ hm_eq_ae)).mono fun _ h ↦ h.symm
    exact hm_X.trans hm_ce
  have hv_ce' : (fun _ : Ω ↦ (vc : ℝ)) =ᵐ[P] ProbabilityTheory.condVarGiven X Y P := by
    have hv_X : (fun _ : Ω ↦ (vc : ℝ)) =ᵐ[P] (fun x ↦ Var[id; ρ.condKernel x]) ∘ X :=
      (ae_of_ae_map hX.aemeasurable (hfst ▸ hv_eq_ae)).mono fun _ h ↦ h.symm
    exact hv_X.trans hv_ce
  have hcondVar_int : ∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P = vc := by
    rw [integral_congr_ae hv_ce'.symm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hR2_eq : 1 - populationR2 X Y P = (vc : ℝ) / vY := by
    rw [populationR2_def, hcondVar_int, hVar_eq]
    ring
  have hmsq_m_int : Integrable (fun x ↦ (m x - mY) ^ 2) ρ.fst := by
    refine hmsq_int.congr ?_
    filter_upwards [hm_eq_ae] with x hx
    rw [hx, hMean_eq]
  have hmsq_m_eq : ∫ x, (m x - mY) ^ 2 ∂ρ.fst =
      Var[ProbabilityTheory.condExpGiven X Y P; P] := by
    have hm_aesm' : AEStronglyMeasurable m ρ.fst := hm_aesm.congr hm_eq_ae
    have hmean_ce : ∫ ω, ProbabilityTheory.condExpGiven X Y P ω ∂P = mY := by
      rw [ProbabilityTheory.condExpGiven_def, integral_condExp hX.comap_le, hMean_eq]
    have hsub_ae : (fun ω ↦ (m (X ω) - mY) ^ 2) =ᵐ[P]
        fun ω ↦ (ProbabilityTheory.condExpGiven X Y P ω - mY) ^ 2 := by
      filter_upwards [hm_ce'] with ω hω
      dsimp only [Function.comp_apply] at hω
      rw [hω]
    rw [hfst, integral_map hX.aemeasurable
      (hfst ▸ (hm_aesm'.sub aestronglyMeasurable_const).pow 2)]
    rw [integral_congr_ae hsub_ae, ProbabilityTheory.condExpGiven_def,
      variance_eq_integral (hY_memLp.condExp one_le_two).aemeasurable,
      ← ProbabilityTheory.condExpGiven_def, hmean_ce]
  have htot : (vc : ℝ) + Var[ProbabilityTheory.condExpGiven X Y P; P] = vY := by
    have h := ProbabilityTheory.integral_condVarGiven_add_variance hX hY_memLp
    change (∫ ω, ProbabilityTheory.condVarGiven X Y P ω ∂P) +
      Var[ProbabilityTheory.condExpGiven X Y P; P] = Var[Y; P] at h
    rw [hcondVar_int, hVar_eq] at h
    exact h
  let F : α → ℝ := fun x ↦
    2⁻¹ * (Real.log ((vY : ℝ) / vc) + (((vc : ℝ) + (m x - mY) ^ 2) / vY - 1))
  have hF_nn : 0 ≤ᵐ[ρ.fst] F := Eventually.of_forall fun x ↦ by
    dsimp only [F]
    rw [show Real.log ((vY : ℝ) / vc) + (((vc : ℝ) + (m x - mY) ^ 2) / vY - 1) =
      Real.log ((vY : ℝ) / vc) + ((vc : ℝ) + (m x - mY) ^ 2) / vY - 1 by ring]
    rw [← InformationTheory.toReal_klDiv_gaussianReal (m x) mY hvc.ne' hvY.ne']
    exact ENNReal.toReal_nonneg
  have hF_int : Integrable F ρ.fst := by
    have hlin : Integrable (fun x ↦ ((vc : ℝ) + (m x - mY) ^ 2) / vY - 1) ρ.fst :=
      (((integrable_const _).add hmsq_m_int).div_const _).sub (integrable_const _)
    dsimp only [F]
    exact ((integrable_const _).add hlin).const_mul _
  have hlint_eq : ∫⁻ x, klDiv (ρ.condKernel x) νY ∂ρ.fst =
      ∫⁻ x, ENNReal.ofReal (F x) ∂ρ.fst := by
    refine lintegral_congr_ae ?_
    rw [hfst]
    filter_upwards [hcond] with x hx
    dsimp only [F]
    rw [show Real.log ((vY : ℝ) / vc) + (((vc : ℝ) + (m x - mY) ^ 2) / vY - 1) =
      Real.log ((vY : ℝ) / vc) + ((vc : ℝ) + (m x - mY) ^ 2) / vY - 1 by ring]
    rw [hx, InformationTheory.klDiv_gaussianReal (m x) mY hvc.ne' hvY.ne']
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hF_int hF_nn]
  congr 1
  have hnum_int : Integrable (fun x ↦ (vc : ℝ) + (m x - mY) ^ 2) ρ.fst :=
    (integrable_const (vc : ℝ)).add hmsq_m_int
  have hdiv_int : Integrable (fun x ↦ ((vc : ℝ) + (m x - mY) ^ 2) / vY) ρ.fst :=
    hnum_int.div_const _
  have hlin : Integrable (fun x ↦ ((vc : ℝ) + (m x - mY) ^ 2) / vY - 1) ρ.fst :=
    hdiv_int.sub (integrable_const _)
  have hvY_pos' : (0 : ℝ) < vY := NNReal.coe_pos.mpr hvY
  have hvc_pos' : (0 : ℝ) < vc := NNReal.coe_pos.mpr hvc
  dsimp only [F]
  rw [integral_const_mul, integral_add (integrable_const _) hlin, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_sub hdiv_int (integrable_const _), integral_div,
    integral_add (integrable_const (vc : ℝ)) hmsq_m_int, integral_const, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [hmsq_m_eq, htot, div_self hvY_pos'.ne', sub_self, add_zero, hR2_eq,
    Real.log_div hvY_pos'.ne' hvc_pos'.ne', Real.log_div hvc_pos'.ne' hvY_pos'.ne']
  ring

end Calibration

/-! ### Data Processing Inequality -/

section DataProcessing

/-- **Data-processing inequality** for the population score: post-processing the predictor by any
measurable map `g : α → β` cannot increase `populationR2`. -/
theorem populationR2_comp_le {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : MemLp Y 2 P)
    {g : α → β} (hg : Measurable g) :
    populationR2 (g ∘ X) Y P ≤ populationR2 X Y P := by
  have hm : MeasurableSpace.comap (g ∘ X) ‹_› ≤ MeasurableSpace.comap X ‹_› :=
    (hg.comp (comap_measurable X)).comap_le
  have hanti := ProbabilityTheory.integral_condVar_anti hm hX.comap_le hY
  rw [populationR2_def, populationR2_def, ProbabilityTheory.condVarGiven_def,
    ProbabilityTheory.condVarGiven_def]
  change 1 - P[Var[Y; P | MeasurableSpace.comap (g ∘ X) ‹_›]] / Var[Y; P] ≤
    1 - P[Var[Y; P | MeasurableSpace.comap X ‹_›]] / Var[Y; P]
  have hdiv := div_le_div_of_nonneg_right hanti (variance_nonneg Y P)
  linarith

/-- **Reparametrization invariance**: composing the predictor with a measurable equivalence
`e : α ≃ᵐ β` preserves `populationR2` identically. -/
theorem populationR2_comp_equiv {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → ℝ) (P : Measure Ω)
    (e : α ≃ᵐ β) :
    populationR2 (e ∘ X) Y P = populationR2 X Y P := by
  have hm_eq : MeasurableSpace.comap (e ∘ X) ‹_› = MeasurableSpace.comap X ‹_› := by
    refine le_antisymm (e.measurable.comp (comap_measurable X)).comap_le ?_
    have hcomp : X = e.symm ∘ (e ∘ X) := by
      ext ω; simp
    conv_lhs => rw [hcomp]
    exact (e.symm.measurable.comp (comap_measurable (e ∘ X))).comap_le
  rw [populationR2_def, populationR2_def]
  simp only [ProbabilityTheory.condVarGiven_def, hm_eq]

end DataProcessing

/-! ### Trained Scores and Directional Gap Decomposition -/

section TrainedScores

/-- Any measurable predictor `f ∘ X` in `L²(P)` has test/predictor $R^2$ bounded above by
`populationR2 X Y P`. -/
theorem predictorR2_le_populationR2 {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {X : Ω → α} {Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : MemLp Y 2 P) {f : α → ℝ} (hf : Measurable f)
    (hfX : MemLp (f ∘ X) 2 P) :
    1 - (∫ ω, (Y ω - f (X ω)) ^ 2 ∂P) / Var[Y; P] ≤ populationR2 X Y P := by
  rw [populationR2_def, ProbabilityTheory.integral_condVarGiven hX Y]
  have hmse := condExpGiven_minimizes_mse hX hY hf hfX
  have hdiv := div_le_div_of_nonneg_right hmse (variance_nonneg Y P)
  linarith

/-- The differential approximation/estimation residual `δ` between a measured directional score
gap `r2TestYX - r2TestXY` and the population gap `r2PopYX - r2PopXY`. -/
def trainedGapDecomp (r2TestYX r2TestXY r2PopYX r2PopXY : ℝ) : ℝ :=
  (r2TestYX - r2TestXY) - (r2PopYX - r2PopXY)

/-- Definitional unfolding of `trainedGapDecomp`. -/
theorem trainedGapDecomp_def (r2TestYX r2TestXY r2PopYX r2PopXY : ℝ) :
    trainedGapDecomp r2TestYX r2TestXY r2PopYX r2PopXY =
      (r2TestYX - r2TestXY) - (r2PopYX - r2PopXY) := by
  rfl

/-- Exact decomposition of a measured directional $R^2$ gap as the population gap plus the
differential approximation/estimation residual `trainedGapDecomp`. -/
theorem trained_gap_eq_pop_gap_add_delta (r2TestYX r2TestXY r2PopYX r2PopXY : ℝ) :
    r2TestYX - r2TestXY =
      (r2PopYX - r2PopXY) + trainedGapDecomp r2TestYX r2TestXY r2PopYX r2PopXY := by
  rw [trainedGapDecomp_def]
  ring

/-- Lower bound on the population gap from the measured directional gap minus the absolute
residual `|δ|`. -/
theorem sub_abs_trainedGapDecomp_le (r2TestYX r2TestXY r2PopYX r2PopXY : ℝ) :
    (r2TestYX - r2TestXY) - |trainedGapDecomp r2TestYX r2TestXY r2PopYX r2PopXY| ≤
      r2PopYX - r2PopXY := by
  rw [trainedGapDecomp_def]
  linarith [le_abs_self ((r2TestYX - r2TestXY) - (r2PopYX - r2PopXY))]

end TrainedScores

/-! ### Domain-Authentic Bivariate Gaussian Calibration Witness -/

section Witnesses

/-- Standard bivariate Gaussian product law `gaussianReal 0 1 × gaussianReal 0 1` used to witness
exact calibration for `(X, Y) = (Z₁, Z₁ + Z₂)`. -/
noncomputable def gaussianSumPairMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Definitional unfolding of `gaussianSumPairMeasure`. -/
theorem gaussianSumPairMeasure_def :
    gaussianSumPairMeasure = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rfl

instance instIsProbabilityMeasureGaussianSumPairMeasure :
    IsProbabilityMeasure gaussianSumPairMeasure := by
  rw [gaussianSumPairMeasure_def]
  infer_instance

private lemma gaussianSumPairMeasure_map_sum :
    gaussianSumPairMeasure.map (fun p : ℝ × ℝ ↦ p.1 + p.2) = gaussianReal 0 2 := by
  rw [gaussianSumPairMeasure_def]
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[(gaussianReal 0 1).prod (gaussianReal 0 1)] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hadd : (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) = fun p ↦ p.1 + p.2 := by
    ext p; simp
  rw [hadd] at hsum
  simpa [add_zero, one_add_one_eq_two] using hsum

private lemma gaussianSumPairMeasure_condKernel_ae :
    ∀ᵐ x ∂(gaussianSumPairMeasure.map (Prod.fst : ℝ × ℝ → ℝ)),
      (gaussianSumPairMeasure.map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))).condKernel x =
        gaussianReal x 1 := by
  have hκ_meas : Measurable fun x : ℝ ↦ gaussianReal x 1 := by
    simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
      measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  let κ : Kernel ℝ ℝ := ⟨fun x ↦ gaussianReal x 1, hκ_meas⟩
  have hκ_eq : ∀ x : ℝ, κ x = gaussianReal x 1 := fun _ ↦ rfl
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun x ↦ by rw [hκ_eq x]; infer_instance⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.1 + p.2)
  have hg : Measurable g := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  let ρ : Measure (ℝ × ℝ) := gaussianSumPairMeasure.map g
  have hρ_eq : ρ = ρ.fst ⊗ₘ κ := by
    have hfst : ρ.fst = gaussianReal 0 1 := by
      dsimp only [ρ, g]
      rw [Measure.fst, Measure.map_map measurable_fst hg]
      change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = gaussianReal 0 1
      simp [Measure.map_fst_prod]
    ext s hs
    dsimp only [ρ]
    rw [hfst, Measure.compProd_apply hs, Measure.map_apply hg hs, gaussianSumPairMeasure_def,
      Measure.prod_apply (hs.preimage hg)]
    refine lintegral_congr fun x ↦ ?_
    rw [hκ_eq x]
    dsimp only [g]
    rw [← zero_add x, ← gaussianReal_map_add_const, zero_add,
      Measure.map_apply (measurable_add_const x) (hs.preimage measurable_prodMk_left)]
    congr 1
    ext y
    simp [add_comm]
  have huniq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hρ_eq
  have hfst_eq : ρ.fst = gaussianSumPairMeasure.map (Prod.fst : ℝ × ℝ → ℝ) := by
    dsimp only [ρ, g]
    rw [Measure.fst, Measure.map_map measurable_fst hg]
    rfl
  rw [hfst_eq] at huniq
  filter_upwards [huniq] with x hx
  exact hx.symm.trans (hκ_eq x)

/-- Exact evaluation on the bivariate Gaussian witness `(Z₁, Z₁ + Z₂)`: `populationR2 = 1 / 2` and
`mutualInfoRV = ENNReal.ofReal (2⁻¹ * Real.log 2) > 0`. -/
theorem mutualInfoRV_gaussianSumPairMeasure :
    populationR2 (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ p.1 + p.2) gaussianSumPairMeasure = 2⁻¹ ∧
      InformationTheory.mutualInfoRV (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ p.1 + p.2)
        gaussianSumPairMeasure = ENNReal.ofReal (2⁻¹ * Real.log 2) ∧
      0 < InformationTheory.mutualInfoRV (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ p.1 + p.2)
        gaussianSumPairMeasure := by
  have hX : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hY : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hmi := mutualInfoRV_gaussian_eq hX hY.aemeasurable 0 (by norm_num : (0 : ℝ≥0) < 2)
    gaussianSumPairMeasure_map_sum id (by norm_num : (0 : ℝ≥0) < 1)
    gaussianSumPairMeasure_condKernel_ae
  let ρ : Measure (ℝ × ℝ) := gaussianSumPairMeasure.map fun p ↦ (p.1, p.1 + p.2)
  have hY_memLp : MemLp (fun p : ℝ × ℝ ↦ p.1 + p.2) 2 gaussianSumPairMeasure :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hY.aemeasurable).mp
      (gaussianSumPairMeasure_map_sum ▸ memLp_id_gaussianReal 2)
  have hfst : ρ.fst = gaussianSumPairMeasure.map Prod.fst :=
    Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable
  have hv_ce := (condKernel_moments_ae_eq hX hY_memLp).2.2.2.2.2
  have hv_ae : (fun _ : ℝ × ℝ ↦ (1 : ℝ)) =ᵐ[gaussianSumPairMeasure]
      ProbabilityTheory.condVarGiven Prod.fst (fun p ↦ p.1 + p.2) gaussianSumPairMeasure := by
    have h1 : ∀ᵐ x ∂ρ.fst, Var[id; ρ.condKernel x] = 1 := by
      rw [hfst]
      filter_upwards [gaussianSumPairMeasure_condKernel_ae] with x hx
      rw [hx, variance_id_gaussianReal]
      simp
    have h2 : (fun _ : ℝ × ℝ ↦ (1 : ℝ)) =ᵐ[gaussianSumPairMeasure]
        (fun x ↦ Var[id; ρ.condKernel x]) ∘ Prod.fst :=
      (ae_of_ae_map hX.aemeasurable (hfst ▸ h1)).mono fun _ h ↦ h.symm
    exact h2.trans hv_ce
  have hcondVar : ∫ p, ProbabilityTheory.condVarGiven Prod.fst (fun p ↦ p.1 + p.2)
      gaussianSumPairMeasure p ∂gaussianSumPairMeasure = 1 := by
    rw [integral_congr_ae hv_ae.symm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hVar : Var[fun p : ℝ × ℝ ↦ p.1 + p.2; gaussianSumPairMeasure] = 2 := by
    rw [← variance_id_map hY.aemeasurable, gaussianSumPairMeasure_map_sum, variance_id_gaussianReal]
    norm_num
  have hR2 : populationR2 (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ p.1 + p.2) gaussianSumPairMeasure =
      2⁻¹ := by
    rw [populationR2_def, hcondVar, hVar]
    norm_num
  have hmi_eq : InformationTheory.mutualInfoRV (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ p.1 + p.2)
      gaussianSumPairMeasure = ENNReal.ofReal (2⁻¹ * Real.log 2) := by
    rw [hmi, hR2]
    congr 1
    rw [show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  refine ⟨hR2, hmi_eq, ?_⟩
  rw [hmi_eq, ENNReal.ofReal_pos]
  exact mul_pos (by positivity) (Real.log_pos one_lt_two)

end Witnesses

end Papers.arxiv_2607_17346
