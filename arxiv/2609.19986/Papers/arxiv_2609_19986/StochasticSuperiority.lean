module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makito Oku, "Revisiting the Brunner-Munzel
   test from the viewpoint of local linear approximation", arXiv:2609.19986 (2026),
   https://arxiv.org/abs/2609.19986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import TauCeti.Probability.Distributions.Beta.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Density

/-!
# Population and Sample Stochastic Superiority, Midrank Stieltjes Integrals, and Examples

Measure-theoretic and finite-sample formalization of population stochastic superiority `θ` and
sample stochastic superiority `θ̂` underlying the Brunner–Munzel test:

1. **Population stochastic superiority** (`Papers.arxiv_2609_19986.stochasticSuperiority`):
   expectation of `rocIndicator p.2 p.1` under `Fx.prod Fy`, identification with
   `distributionalAuc Fy Fx`, `[0, 1]` bounds, swap complement, self-comparison `1 / 2`,
   random-variable identity `ℙ(X < Y) + (1 / 2) * ℙ(X = Y)`, tie-tolerant null symmetry
   `θ = 1 / 2 ↔ ℙ(X < Y) = ℙ(Y < X)`, atomless reduction, and strict-monotone pushforward
   invariance.
2. **Midrank distribution function and Stieltjes/density integrals**
   (`Papers.arxiv_2609_19986.midrankCdf`): normalized distribution function
   `μ((-∞, y)) + (1 / 2) μ{y}`, general Lebesgue–Stieltjes formula
   `stochasticSuperiority Fx Fy = ∫ y, midrankCdf Fx y ∂Fy`, atomless `cdf` reduction,
   `Measure.dirac 0` witness, mixture bilinearity, and density formulas.
3. **Gaussian null calibration**: `stochasticSuperiority_gaussianReal`, alternating Taylor bounds
   `erf_taylor_bounds`, and `|stochasticSuperiority fig2XLaw fig2YLaw - 1 / 2| < 1 / 1000`.
4. **Equal-median Beta-mixture counterexample**: `fig1XLaw` and `fig1YLaw` with median `1`
   (`cdf = 1 / 2`, `Measure.quantile = 1`), four-quadrant decomposition, and exact evaluation
   `stochasticSuperiority fig1XLaw fig1YLaw = 1349 / 1848 > 1 / 2`.
5. **Heaviside kernel, sample stochastic superiority, ROC-AUC, and non-transitivity**
   (`Papers.arxiv_2609_19986.heaviside`, `Papers.arxiv_2609_19986.sampleStochasticSuperiority`):
   tie-adjusted step function, `empiricalAuc` and empirical-measure bridges, trapezoidal ROC
   polyline area, and three-sample non-transitivity (`![1, 6, 8]`, `![2, 4, 9]`, `![3, 5, 7]`, all
   `5 / 9 > 1 / 2`).

## Main declarations

- `Papers.arxiv_2609_19986.stochasticSuperiority`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_self`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_eq_distributionalAuc`,
  `Papers.arxiv_2609_19986.measureReal_lt_add_half_eq_eq_stochasticSuperiority`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_eq_half_iff_measureReal_lt_eq`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_add_swap`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_mem_Icc`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_map_strictMono`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_eq_measureReal_lt`.
- `Papers.arxiv_2609_19986.midrankCdf`,
  `Papers.arxiv_2609_19986.midrankCdf_eq_cdf_of_singleton_eq_zero`,
  `Papers.arxiv_2609_19986.midrankCdf_eq_cdf_of_noAtoms`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_eq_integral_midrankCdf`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_eq_integral_cdf_of_noAtoms`,
  `Papers.arxiv_2609_19986.dirac_zero_integral_cdf_ne_stochasticSuperiority`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_withDensity_eq_integral_cdf_mul`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_withDensity_eq_integral_setIntegral_Iic_mul`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_withDensity_eq_setIntegral_lt`.
- `Papers.arxiv_2609_19986.stochasticSuperiority_gaussianReal`,
  `Papers.arxiv_2609_19986.erf_taylor_bounds`, `Papers.arxiv_2609_19986.fig2XLaw`,
  `Papers.arxiv_2609_19986.fig2YLaw`, `Papers.arxiv_2609_19986.stochasticSuperiority_fig2`,
  `Papers.arxiv_2609_19986.abs_stochasticSuperiority_fig2_sub_half_lt`.
- `Papers.arxiv_2609_19986.fig1XLaw`, `Papers.arxiv_2609_19986.fig1YLaw`,
  `Papers.arxiv_2609_19986.cdf_fig1XLaw_one`, `Papers.arxiv_2609_19986.cdf_fig1YLaw_one`,
  `Papers.arxiv_2609_19986.quantile_fig1XLaw_half`,
  `Papers.arxiv_2609_19986.quantile_fig1YLaw_half`,
  `Papers.arxiv_2609_19986.fig1_quadrant_probs`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_beta25_beta52`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_fig1`,
  `Papers.arxiv_2609_19986.half_lt_stochasticSuperiority_fig1`.
- `Papers.arxiv_2609_19986.heaviside`,
  `Papers.arxiv_2609_19986.heaviside_sub_eq_rocIndicator`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority_eq_empiricalAuc`,
  `Papers.arxiv_2609_19986.exists_trapezoidalRocArea_eq_sampleStochasticSuperiority`,
  `Papers.arxiv_2609_19986.stochasticSuperiority_empiricalMeasureOfFintype`,
  `Papers.arxiv_2609_19986.sampleStochasticSuperiority_nonTransitive`,
  `Papers.arxiv_2609_19986.not_isTrans_sampleStochasticSuperiority`,
  `Papers.arxiv_2609_19986.not_isTrans_stochasticSuperiority`.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 2 (`main.tex`, lines 37–100):
- Lines 37–41: `stochasticSuperiority`, `measureReal_lt_add_half_eq_eq_stochasticSuperiority`,
  `stochasticSuperiority_eq_half_iff_measureReal_lt_eq`.
- Line 43, : `fig1XLaw`, `fig1YLaw`, `cdf_fig1XLaw_one`, `cdf_fig1YLaw_one`,
  `quantile_fig1XLaw_half`, `quantile_fig1YLaw_half`, `fig1_quadrant_probs`,
  `stochasticSuperiority_beta25_shift_beta52`, `stochasticSuperiority_shift_beta25_beta52`,
  `stochasticSuperiority_beta25_beta52`, `stochasticSuperiority_shift_beta25_shift_beta52`,
  `stochasticSuperiority_fig1_quadrant_decomp`, `stochasticSuperiority_fig1`,
  `half_lt_stochasticSuperiority_fig1`.
- Lines 52–63, , : `midrankCdf`,
  `stochasticSuperiority_eq_integral_midrankCdf`,
  `stochasticSuperiority_eq_integral_cdf_of_noAtoms`,
  `dirac_zero_integral_cdf_ne_stochasticSuperiority`,
  `stochasticSuperiority_withDensity_eq_integral_cdf_mul`,
  `stochasticSuperiority_withDensity_eq_integral_setIntegral_Iic_mul`,
  `stochasticSuperiority_withDensity_eq_setIntegral_lt`, `stochasticSuperiority_gaussianReal`,
  `erf_taylor_bounds`, `fig2XLaw`, `fig2YLaw`, `stochasticSuperiority_fig2`,
  `abs_stochasticSuperiority_fig2_sub_half_lt`.
- Lines 72–100, , , , :
  `heaviside`, `sampleStochasticSuperiority`, `sampleStochasticSuperiority_eq_empiricalAuc`,
  `trapezoidalRocArea_eq_sampleStochasticSuperiority`,
  `exists_trapezoidalRocArea_eq_sampleStochasticSuperiority`,
  `stochasticSuperiority_empiricalMeasureOfFintype`, `sampleStochasticSuperiority_nonTransitive`,
  `not_isTrans_sampleStochasticSuperiority`, `not_isTrans_stochasticSuperiority`.

## Formalization notes

In `θ = ∫ F_x dF_y` cited from Brunner, Bathke, and Konietschke (2018), `F_x` denotes the
normalized distribution function `midrankCdf Fx`, coinciding with right-continuous `cdf Fx` on
atomless laws (`midrankCdf_eq_cdf_of_noAtoms`) and differing at atoms
(`dirac_zero_integral_cdf_ne_stochasticSuperiority`).
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_19986

private lemma measureReal_eq_zero_of_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (h : μ s = 0) : μ.real s = 0 := by simp [measureReal_def, h]

/-! ### 1. Population stochastic superiority -/

section PopulationStochasticSuperiority

/-- Population stochastic superiority `θ(F_x, F_y)` of `Fy` over `Fx`: the product-measure integral
of `rocIndicator p.2 p.1` under `Fx.prod Fy`, equal to `ℙ(X < Y) + (1 / 2) * ℙ(X = Y)` for
independent `X ~ Fx` and `Y ~ Fy`. -/
noncomputable def stochasticSuperiority (Fx Fy : Measure ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, rocIndicator p.2 p.1 ∂(Fx.prod Fy)

/-- Unfolding formula for `stochasticSuperiority`. -/
theorem stochasticSuperiority_def (Fx Fy : Measure ℝ) :
    stochasticSuperiority Fx Fy = ∫ p : ℝ × ℝ, rocIndicator p.2 p.1 ∂(Fx.prod Fy) := rfl

/-- For `SFinite` Borel measures `Fx` and `Fy`, `stochasticSuperiority Fx Fy` equals
`distributionalAuc Fy Fx` (`Fy` positive class, `Fx` negative class). -/
theorem stochasticSuperiority_eq_distributionalAuc (Fx Fy : Measure ℝ) [SFinite Fx] [SFinite Fy] :
    stochasticSuperiority Fx Fy = distributionalAuc Fy Fx := by
  rw [stochasticSuperiority_def, distributionalAuc_def]
  exact integral_prod_swap (μ := Fy) (ν := Fx) (fun p : ℝ × ℝ ↦ rocIndicator p.1 p.2)

/-- `stochasticSuperiority` is nonnegative for arbitrary Borel measures `Fx` and `Fy`. -/
theorem stochasticSuperiority_nonneg (Fx Fy : Measure ℝ) : 0 ≤ stochasticSuperiority Fx Fy := by
  rw [stochasticSuperiority_def]; exact integral_nonneg fun p ↦ rocIndicator_nonneg p.2 p.1

/-- For probability measures `Fx` and `Fy`, `stochasticSuperiority Fx Fy ≤ 1`. -/
theorem stochasticSuperiority_le_one (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] : stochasticSuperiority Fx Fy ≤ 1 := by
  rw [stochasticSuperiority_eq_distributionalAuc]; exact distributionalAuc_le_one Fy Fx

/-- For probability measures `Fx` and `Fy`, `stochasticSuperiority Fx Fy` lies in `[0, 1]`. -/
theorem stochasticSuperiority_mem_Icc (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] :
    stochasticSuperiority Fx Fy ∈ Set.Icc 0 1 :=
  ⟨stochasticSuperiority_nonneg Fx Fy, stochasticSuperiority_le_one Fx Fy⟩

/-- Swapping the two probability distributions reflects `stochasticSuperiority` across `1 / 2`. -/
theorem stochasticSuperiority_add_swap (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy] :
    stochasticSuperiority Fx Fy + stochasticSuperiority Fy Fx = 1 := by
  rw [stochasticSuperiority_eq_distributionalAuc, stochasticSuperiority_eq_distributionalAuc,
    add_comm]
  exact distributionalAuc_add_swap Fx Fy

/-- Comparing any probability distribution against itself yields `1 / 2`. -/
@[simp, grind =]
theorem stochasticSuperiority_self (F : Measure ℝ) [IsProbabilityMeasure F] :
    stochasticSuperiority F F = 1 / 2 := by
  rw [stochasticSuperiority_eq_distributionalAuc]; exact distributionalAuc_self F

/-- Product-measure decomposition of `stochasticSuperiority` into strict-inequality mass plus half
the diagonal tie mass. -/
theorem stochasticSuperiority_eq_measureReal_lt_add_half_eq (Fx Fy : Measure ℝ)
    [IsFiniteMeasure Fx] [IsFiniteMeasure Fy] :
    stochasticSuperiority Fx Fy =
      (Fx.prod Fy).real {p : ℝ × ℝ | p.1 < p.2} +
        (1 / 2 : ℝ) * (Fx.prod Fy).real {p : ℝ × ℝ | p.1 = p.2} := by
  have hlt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have heq : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  have hswap := (Measure.measurePreserving_swap (μ := Fx) (ν := Fy)).map_eq
  rw [stochasticSuperiority_eq_distributionalAuc, distributionalAuc_eq_measureReal_lt_add_half_eq,
    ← hswap, map_measureReal_apply measurable_swap hlt, map_measureReal_apply measurable_swap heq]
  rfl

/-- When `Fx` is atomless (`NullSingletonClass Fx`), the tie diagonal has zero product measure, so
`stochasticSuperiority Fx Fy = (Fx.prod Fy).real {p | p.1 < p.2}`. -/
theorem stochasticSuperiority_eq_measureReal_lt (Fx Fy : Measure ℝ)
    [IsFiniteMeasure Fx] [NullSingletonClass Fx] [IsFiniteMeasure Fy] :
    stochasticSuperiority Fx Fy = (Fx.prod Fy).real {p : ℝ × ℝ | p.1 < p.2} := by
  have heq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag : (Fx.prod Fy) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply_symm heq]
    have hsing : ∀ y : ℝ, (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} :=
      fun y ↦ by ext x; simp
    simp [hsing]
  rw [stochasticSuperiority_eq_measureReal_lt_add_half_eq, measureReal_eq_zero_of_eq_zero hdiag,
    mul_zero, add_zero]

/-- Strict-monotone pushforwards preserve `stochasticSuperiority` (with finite `Fy`). -/
theorem stochasticSuperiority_map_strictMono (Fx Fy : Measure ℝ) [IsFiniteMeasure Fy]
    {f : ℝ → ℝ} (hf : StrictMono f) :
    stochasticSuperiority (Fx.map f) (Fy.map f) = stochasticSuperiority Fx Fy := by
  have hfm : Measurable f := hf.monotone.measurable
  have hms : Measurable (fun p : ℝ × ℝ ↦ rocIndicator p.2 p.1) :=
    measurable_rocIndicator.comp measurable_swap
  rw [stochasticSuperiority_def, stochasticSuperiority_def, Measure.map_prod_map Fx Fy hfm hfm,
    integral_map (hfm.prodMap hfm).aemeasurable hms.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ rocIndicator_comp_strictMono hf p.2 p.1)

/-- For independent real random variables `X ~ Fx` and `Y ~ Fy` on a finite measure space `(Ω, P)`,
`P.real {ω | X ω < Y ω} + (1 / 2) * P.real {ω | X ω = Y ω} = stochasticSuperiority Fx Fy`. -/
theorem measureReal_lt_add_half_eq_eq_stochasticSuperiority
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {Fx Fy : Measure ℝ}
    (hX : HasLaw X Fx P) (hY : HasLaw Y Fy P) (hXY : IndepFun X Y P) :
    P.real {ω | X ω < Y ω} + (1 / 2 : ℝ) * P.real {ω | X ω = Y ω} =
      stochasticSuperiority Fx Fy := by
  have hFx : IsFiniteMeasure Fx := hX.isFiniteMeasure_iff.mp inferInstance
  have hFy : IsFiniteMeasure Fy := hY.isFiniteMeasure_iff.mp inferInstance
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (Fx.prod Fy) P := hXY.hasLaw_prod hX hY
  have hlt := hprod.measureReal_eq (p := fun p : ℝ × ℝ ↦ p.1 < p.2)
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have heq := hprod.measureReal_eq (p := fun p : ℝ × ℝ ↦ p.1 = p.2)
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [stochasticSuperiority_eq_measureReal_lt_add_half_eq]
  simpa using congrArg₂ (fun a b : ℝ ↦ a + (1 / 2 : ℝ) * b) hlt heq

/-- Tie-tolerant null symmetry: for independent `X ~ Fx` and `Y ~ Fy` on a probability space
`(Ω, P)`, `stochasticSuperiority Fx Fy = 1 / 2` iff
`P.real {ω | X ω < Y ω} = P.real {ω | Y ω < X ω}`. -/
theorem stochasticSuperiority_eq_half_iff_measureReal_lt_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {Fx Fy : Measure ℝ}
    (hX : HasLaw X Fx P) (hY : HasLaw Y Fy P) (hXY : IndepFun X Y P) :
    stochasticSuperiority Fx Fy = 1 / 2 ↔
      P.real {ω | X ω < Y ω} = P.real {ω | Y ω < X ω} := by
  have hFx : IsProbabilityMeasure Fx := hX.isProbabilityMeasure_iff.mp inferInstance
  have hFy : IsProbabilityMeasure Fy := hY.isProbabilityMeasure_iff.mp inferInstance
  have h1 := measureReal_lt_add_half_eq_eq_stochasticSuperiority hX hY hXY
  have h2 := measureReal_lt_add_half_eq_eq_stochasticSuperiority hY hX hXY.symm
  have htie : {ω | Y ω = X ω} = {ω | X ω = Y ω} := by ext ω; exact eq_comm
  rw [htie] at h2
  have hsum := stochasticSuperiority_add_swap Fx Fy
  constructor <;> intro h <;> linarith

end PopulationStochasticSuperiority

/-! ### 2. Midrank distribution function, Stieltjes integral, and density integrals -/

section MidrankAndDensity

/-- Normalized (midrank) cumulative distribution function `μ((-∞, y)) + (1 / 2) * μ({y})`. -/
noncomputable def midrankCdf (μ : Measure ℝ) (y : ℝ) : ℝ :=
  μ.real (Set.Iio y) + (1 / 2 : ℝ) * μ.real {y}

/-- Unfolding formula for `midrankCdf`. -/
theorem midrankCdf_def (μ : Measure ℝ) (y : ℝ) :
    midrankCdf μ y = μ.real (Set.Iio y) + (1 / 2 : ℝ) * μ.real {y} := rfl

/-- `midrankCdf` is nonnegative. -/
theorem midrankCdf_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ midrankCdf μ y := by
  rw [midrankCdf_def]; positivity

/-- For a probability measure `μ`, `midrankCdf μ y = (1 / 2) * (μ.real (Set.Iio y) + cdf μ y)`. -/
theorem midrankCdf_eq_half_measureReal_Iio_add_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (y : ℝ) : midrankCdf μ y = (1 / 2 : ℝ) * (μ.real (Set.Iio y) + cdf μ y) := by
  have hIic : cdf μ y = μ.real (Set.Iio y) + μ.real {y} := by
    rw [cdf_eq_real, ← Set.Iio_union_right,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl y))
        (measurableSet_singleton y)]
  rw [midrankCdf_def, hIic]; ring

private lemma integrable_rocIndicator_right (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Integrable (fun x : ℝ ↦ rocIndicator y x) μ := by
  refine Integrable.of_bound
    (measurable_rocIndicator.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    1 ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (rocIndicator_nonneg y x)]; exact rocIndicator_le_one y x

/-- Integral representation `midrankCdf μ y = ∫ x, rocIndicator y x ∂μ`. -/
theorem midrankCdf_eq_integral_rocIndicator (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    midrankCdf μ y = ∫ x : ℝ, rocIndicator y x ∂μ := by
  have hdecomp : ∀ x : ℝ, rocIndicator y x =
      (Set.Iio y).indicator (fun _ ↦ (1 : ℝ)) x +
        ({y} : Set ℝ).indicator (fun _ ↦ (1 / 2 : ℝ)) x := fun x ↦ by
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_singleton_iff]
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, ne_of_lt h]
    · simp [rocIndicator_self]
    · simp [rocIndicator_of_gt h, not_lt.mpr h.le, ne_of_gt h]
  simp_rw [hdecomp]
  rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
    ((integrable_const (1 / 2 : ℝ)).indicator (measurableSet_singleton y)),
    integral_indicator_const _ measurableSet_Iio,
    integral_indicator_const _ (measurableSet_singleton y),
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ (1 / 2 : ℝ), midrankCdf_def]

/-- For a finite measure `μ`, `midrankCdf μ y ≤ μ.real Set.univ`. -/
theorem midrankCdf_le_measureReal_univ (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    midrankCdf μ y ≤ μ.real Set.univ := by
  rw [midrankCdf_eq_integral_rocIndicator]
  simpa using integral_mono (integrable_rocIndicator_right μ y) (integrable_const (1 : ℝ))
    fun x ↦ rocIndicator_le_one y x

/-- For a probability measure `μ`, `midrankCdf μ y ≤ 1`. -/
theorem midrankCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    midrankCdf μ y ≤ 1 := by simpa using midrankCdf_le_measureReal_univ μ y

/-- For a finite measure `μ`, `midrankCdf μ` is monotone on `ℝ`. -/
theorem midrankCdf_monotone (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (midrankCdf μ) :=
  fun y₁ y₂ hy ↦ by
    rw [midrankCdf_eq_integral_rocIndicator, midrankCdf_eq_integral_rocIndicator]
    exact integral_mono (integrable_rocIndicator_right μ y₁) (integrable_rocIndicator_right μ y₂)
      fun _ ↦ rocIndicator_mono_left hy

/-- For a finite measure `μ`, `midrankCdf μ` is Borel measurable. -/
@[fun_prop]
theorem measurable_midrankCdf (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (midrankCdf μ) :=
  (midrankCdf_monotone μ).measurable

/-- At any continuity point `y` (`μ {y} = 0`) of a probability measure `μ`,
`midrankCdf μ y = cdf μ y`. -/
theorem midrankCdf_eq_cdf_of_singleton_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y : ℝ} (hy : μ {y} = 0) : midrankCdf μ y = cdf μ y := by
  rw [midrankCdf_def, measureReal_eq_zero_of_eq_zero hy, mul_zero, add_zero,
    measureReal_congr (Iio_ae_eq_Iic' hy), cdf_eq_real]

/-- For an atomless probability measure `μ` (`NullSingletonClass μ`), `midrankCdf μ` equals
`cdf μ` everywhere. -/
@[simp, grind =]
theorem midrankCdf_eq_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (y : ℝ) : midrankCdf μ y = cdf μ y :=
  midrankCdf_eq_cdf_of_singleton_eq_zero μ (measure_singleton y)

/-- **Lebesgue–Stieltjes Representation of Stochastic Superiority**: for arbitrary finite Borel
measures `Fx` and `Fy` on `ℝ`, `stochasticSuperiority Fx Fy = ∫ y, midrankCdf Fx y ∂Fy`. -/
theorem stochasticSuperiority_eq_integral_midrankCdf (Fx Fy : Measure ℝ)
    [IsFiniteMeasure Fx] [IsFiniteMeasure Fy] :
    stochasticSuperiority Fx Fy = ∫ y : ℝ, midrankCdf Fx y ∂Fy := by
  rw [stochasticSuperiority_eq_distributionalAuc, distributionalAuc_def,
    integral_prod _ (integrable_rocIndicator Fy Fx)]
  simp_rw [← midrankCdf_eq_integral_rocIndicator]

/-- When `Fx` is an atomless probability measure and `Fy` is finite,
`stochasticSuperiority Fx Fy = ∫ y, cdf Fx y ∂Fy`. -/
theorem stochasticSuperiority_eq_integral_cdf_of_noAtoms (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [NullSingletonClass Fx] [IsFiniteMeasure Fy] :
    stochasticSuperiority Fx Fy = ∫ y : ℝ, cdf Fx y ∂Fy := by
  rw [stochasticSuperiority_eq_integral_midrankCdf]; simp_rw [midrankCdf_eq_cdf_of_noAtoms]

/-- Formalization note witness: for `Measure.dirac 0`, integrating Mathlib's right-continuous `cdf`
yields `1`, whereas `stochasticSuperiority` (integrating `midrankCdf`) equals `1 / 2`. -/
theorem dirac_zero_integral_cdf_ne_stochasticSuperiority :
    (∫ y : ℝ, cdf (Measure.dirac (0 : ℝ)) y ∂(Measure.dirac (0 : ℝ))) ≠
      stochasticSuperiority (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  have hcdf_int : (∫ y : ℝ, cdf (Measure.dirac (0 : ℝ)) y ∂(Measure.dirac (0 : ℝ))) = 1 := by
    rw [integral_dirac' _ _ (monotone_cdf _).measurable.stronglyMeasurable, cdf_eq_real]
    simp [measureReal_def]
  rw [hcdf_int, stochasticSuperiority_self]; norm_num

private lemma integrable_midrankCdf (Fx μ : Measure ℝ) [IsFiniteMeasure Fx] [IsFiniteMeasure μ] :
    Integrable (midrankCdf Fx) μ := by
  refine Integrable.of_bound (measurable_midrankCdf Fx).aestronglyMeasurable (Fx.real Set.univ) ?_
  filter_upwards with y; rw [Real.norm_of_nonneg (midrankCdf_nonneg Fx y)]
  exact midrankCdf_le_measureReal_univ Fx y

private lemma isFiniteMeasure_smul_of_ne_top {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a : ℝ≥0∞} (ha : a ≠ ⊤) : IsFiniteMeasure (a • μ) :=
  ⟨by simp only [_root_.smul_apply, smul_eq_mul]; finiteness⟩
private lemma isFiniteMeasure_smul_add {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    IsFiniteMeasure (a • μ₁ + b • μ₂) :=
  ⟨by simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; finiteness⟩
private lemma isProbabilityMeasure_smul_add {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ₁ + b • μ₂) := ⟨by simp [hab]⟩

/-- Right linearity of `stochasticSuperiority` across finite weighted sums of finite measures. -/
theorem stochasticSuperiority_smul_add_right (Fx μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure Fx] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    stochasticSuperiority Fx (a • μ₁ + b • μ₂) =
      a.toReal * stochasticSuperiority Fx μ₁ + b.toReal * stochasticSuperiority Fx μ₂ := by
  have hfin : IsFiniteMeasure (a • μ₁ + b • μ₂) := isFiniteMeasure_smul_add ha hb
  have ha_fin : IsFiniteMeasure (a • μ₁) := isFiniteMeasure_smul_of_ne_top ha
  have hb_fin : IsFiniteMeasure (b • μ₂) := isFiniteMeasure_smul_of_ne_top hb
  rw [stochasticSuperiority_eq_integral_midrankCdf, stochasticSuperiority_eq_integral_midrankCdf,
    stochasticSuperiority_eq_integral_midrankCdf,
    integral_add_measure (integrable_midrankCdf Fx _) (integrable_midrankCdf Fx _),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Left linearity of `stochasticSuperiority` across finite weighted sums of finite measures. -/
theorem stochasticSuperiority_smul_add_left (μ₁ μ₂ Fy : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure Fy]
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    stochasticSuperiority (a • μ₁ + b • μ₂) Fy =
      a.toReal * stochasticSuperiority μ₁ Fy + b.toReal * stochasticSuperiority μ₂ Fy := by
  have hfin : IsFiniteMeasure (a • μ₁ + b • μ₂) := isFiniteMeasure_smul_add ha hb
  have hmid : ∀ y : ℝ, midrankCdf (a • μ₁ + b • μ₂) y =
      a.toReal * midrankCdf μ₁ y + b.toReal * midrankCdf μ₂ y := fun y ↦ by
    simp only [midrankCdf_def, measureReal_def, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha (measure_ne_top μ₁ _))
      (ENNReal.mul_ne_top hb (measure_ne_top μ₂ _)),
      ENNReal.toReal_add (ENNReal.mul_ne_top ha (measure_ne_top μ₁ _))
      (ENNReal.mul_ne_top hb (measure_ne_top μ₂ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    ring
  rw [stochasticSuperiority_eq_integral_midrankCdf, stochasticSuperiority_eq_integral_midrankCdf,
    stochasticSuperiority_eq_integral_midrankCdf]
  simp_rw [hmid]
  rw [integral_add ((integrable_midrankCdf μ₁ Fy).const_mul _)
    ((integrable_midrankCdf μ₂ Fy).const_mul _), integral_const_mul, integral_const_mul]

/-- **First Density Integral Representation**: when `Fx` is a probability measure with Lebesgue
density `fX` and `Fy` has nonnegative integrable density `fY`,
`stochasticSuperiority Fx Fy = ∫ y, cdf Fx y * fY y`. -/
theorem stochasticSuperiority_withDensity_eq_integral_cdf_mul
    {Fx Fy : Measure ℝ} [IsProbabilityMeasure Fx] {fX fY : ℝ → ℝ}
    (hFx : Fx = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hFy : Fy = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfY_int : Integrable fY) (hfY_nn : ∀ y, 0 ≤ fY y) :
    stochasticSuperiority Fx Fy = ∫ y : ℝ, cdf Fx y * fY y := by
  have hnoAtoms : NullSingletonClass Fx := by rw [hFx]; infer_instance
  have hfinY : IsFiniteMeasure Fy := hFy ▸ isFiniteMeasure_withDensity_ofReal hfY_int.2
  rw [stochasticSuperiority_eq_integral_cdf_of_noAtoms Fx Fy, hFy,
    TauCeti.Probability.integral_withDensity_ofReal hfY_int.aemeasurable (ae_of_all _ hfY_nn)]
  simp_rw [smul_eq_mul, mul_comm]

/-- **Iterated Density Integral Representation**: for probability law `Fx` and law `Fy` with
nonnegative integrable Lebesgue densities `fX` and `fY`,
`stochasticSuperiority Fx Fy = ∫ y, (∫ x in Set.Iic y, fX x) * fY y`. -/
theorem stochasticSuperiority_withDensity_eq_integral_setIntegral_Iic_mul
    {Fx Fy : Measure ℝ} [IsProbabilityMeasure Fx] {fX fY : ℝ → ℝ}
    (hFx : Fx = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hFy : Fy = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfX_int : Integrable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfY_int : Integrable fY) (hfY_nn : ∀ y, 0 ≤ fY y) :
    stochasticSuperiority Fx Fy = ∫ y : ℝ, (∫ x in Set.Iic y, fX x) * fY y := by
  rw [stochasticSuperiority_withDensity_eq_integral_cdf_mul hFx hFy hfY_int hfY_nn]
  congr 1; ext y
  rw [cdf_eq_real, hFx, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ hfX_nn) measurableSet_Iic hfX_int.aemeasurable.restrict]

/-- **Joint Half-Plane Density Integral Representation**: when `Fx` and `Fy` have nonnegative
integrable Lebesgue densities `fX` and `fY`,
`stochasticSuperiority Fx Fy = ∫ p in {p : ℝ × ℝ | p.1 < p.2}, fX p.1 * fY p.2`. -/
theorem stochasticSuperiority_withDensity_eq_setIntegral_lt
    {Fx Fy : Measure ℝ} {fX fY : ℝ → ℝ}
    (hFx : Fx = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hFy : Fy = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfX_int : Integrable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfY_int : Integrable fY) (hfY_nn : ∀ y, 0 ≤ fY y) :
    stochasticSuperiority Fx Fy = ∫ p in {p : ℝ × ℝ | p.1 < p.2}, fX p.1 * fY p.2 := by
  have hfinX : IsFiniteMeasure Fx := hFx ▸ isFiniteMeasure_withDensity_ofReal hfX_int.2
  have hfinY : IsFiniteMeasure Fy := hFy ▸ isFiniteMeasure_withDensity_ofReal hfY_int.2
  have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hmid : ∀ y : ℝ, midrankCdf Fx y = ∫ x in Set.Iio y, fX x := fun y ↦ by
    have hsing : Fx {y} = 0 := by rw [hFx]; exact measure_singleton y
    rw [midrankCdf_def, measureReal_eq_zero_of_eq_zero hsing, mul_zero, add_zero, hFx,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ hfX_nn) measurableSet_Iio hfX_int.aemeasurable.restrict]
  rw [stochasticSuperiority_eq_integral_midrankCdf Fx Fy]; simp_rw [hmid]
  rw [hFy, TauCeti.Probability.integral_withDensity_ofReal
    hfY_int.aemeasurable (ae_of_all _ hfY_nn)]
  have hg_int := (hfX_int.mul_prod hfY_int).indicator hlt
  rw [← integral_indicator hlt, Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hg_int]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  have hslice : (fun x : ℝ ↦
      Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p : ℝ × ℝ ↦ fX p.1 * fY p.2) (x, y)) =
      fun x : ℝ ↦ fY y * (Set.Iio y).indicator fX x := by
    ext x; by_cases hxy : x < y <;> simp [hxy, mul_comm]
  rw [hslice, integral_const_mul, integral_indicator measurableSet_Iio, smul_eq_mul]

end MidrankAndDensity

/-! ### 3. Gaussian stochastic superiority, `erf` Taylor bounds, and null calibration -/

section GaussianAndFig2

/-- Closed-form population stochastic superiority between Gaussian laws `gaussianReal m₁ v₁` and
`gaussianReal m₂ v₂` with `v₁ + v₂ ≠ 0`. -/
theorem stochasticSuperiority_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv : v₁ + v₂ ≠ 0) :
    stochasticSuperiority (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      cdf (gaussianReal 0 1) ((m₂ - m₁) / √((v₁ : ℝ) + v₂)) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal m₁ v₁).prod (gaussianReal m₂ v₂)
  have hX := (measurePreserving_fst (μ := gaussianReal m₁ v₁) (ν := gaussianReal m₂ v₂)).hasLaw
  have hY := (measurePreserving_snd (μ := gaussianReal m₁ v₁) (ν := gaussianReal m₂ v₂)).hasLaw
  have hindep : IndepFun Prod.fst (fun p : ℝ × ℝ ↦ -p.2) P :=
    (indepFun_prod (μ := gaussianReal m₁ v₁) (ν := gaussianReal m₂ v₂)
      measurable_id measurable_id).comp measurable_id measurable_neg
  have hmap : P.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal (m₁ - m₂) (v₁ + v₂) := by
    simpa [Pi.add_def, sub_eq_add_neg] using
      gaussianReal_add_gaussianReal_of_indepFun hindep hX (gaussianReal_neg hY)
  have hZ : HasLaw (fun p : ℝ × ℝ ↦ p.1 - p.2) (gaussianReal (m₁ - m₂) (v₁ + v₂)) P :=
    ⟨(measurable_fst.sub measurable_snd).aemeasurable, hmap⟩
  have hnoAtoms := nullSingletonClass_gaussianReal (μ := m₁ - m₂) hv
  have hdiag : P.real {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hset : {p : ℝ × ℝ | p.1 = p.2} = {p : ℝ × ℝ | p.1 - p.2 = 0} := by
      ext p; simp [sub_eq_zero]
    rw [hset, hZ.measureReal_eq (p := fun z : ℝ ↦ z = 0) (measurableSet_singleton 0)]
    change (gaussianReal (m₁ - m₂) (v₁ + v₂)).real {0} = 0; simp [measureReal_def]
  have hlt : P.real {p : ℝ × ℝ | p.1 < p.2} = cdf (gaussianReal (m₁ - m₂) (v₁ + v₂)) 0 := by
    have hset : {p : ℝ × ℝ | p.1 < p.2} = {p : ℝ × ℝ | p.1 - p.2 < 0} := by ext p; simp
    rw [hset, hZ.measureReal_eq (p := fun z : ℝ ↦ z < 0) measurableSet_Iio]
    change (gaussianReal (m₁ - m₂) (v₁ + v₂)).real (Set.Iio 0) = _
    rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  rw [stochasticSuperiority_eq_measureReal_lt_add_half_eq]
  change P.real {p : ℝ × ℝ | p.1 < p.2} + (1 / 2 : ℝ) * P.real {p : ℝ × ℝ | p.1 = p.2} = _
  rw [hdiag, mul_zero, add_zero, hlt,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (m₁ - m₂) hv 0,
    zero_sub, neg_sub, NNReal.coe_add]

private lemma exp_neg_alternating_taylor_nonneg :
    ∀ (n : ℕ) {u : ℝ}, 0 ≤ u →
      0 ≤ (-1 : ℝ) ^ n *
        (_root_.Real.exp (-u) - ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ))
  | 0, u, _ => by simp [(_root_.Real.exp_pos (-u)).le]
  | n + 1, u, hu => by
    let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (n + 1) *
      (_root_.Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (k.factorial : ℝ))
    let g' : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ n *
      (_root_.Real.exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ _root_.Real.exp (-s)) (-_root_.Real.exp (-t)) t :=
        ((_root_.Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      have hterm : ∀ k : ℕ, HasDerivAt (fun s : ℝ ↦ (-s) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (-((-t) ^ k / (k.factorial : ℝ))) t := fun k ↦ by
        have hp := ((hasDerivAt_neg t).fun_pow (k + 1)).congr_deriv (by rw [Nat.add_sub_cancel])
        refine (hp.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-s) ^ k / (k.factorial : ℝ))
          (0 + ∑ k ∈ Finset.range n, -((-t) ^ k / (k.factorial : ℝ))) t := by
        have hsplit : (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-s) ^ k / (k.factorial : ℝ)) =
            fun s : ℝ ↦ 1 + ∑ k ∈ Finset.range n, (-s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          ext s; rw [Finset.sum_range_succ']; simp [add_comm]
        rw [hsplit]
        exact (hasDerivAt_const t (1 : ℝ)).fun_add (HasDerivAt.fun_sum fun k _ ↦ hterm k)
      refine ((hexp.sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv ?_
      simp only [g', zero_add, Finset.sum_neg_distrib, pow_succ]; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hderiv t).hasDerivWithinAt)
        (fun t ht ↦ exp_neg_alternating_taylor_nonneg n (interior_subset ht))
    simpa [g, Finset.sum_range_succ'] using hmono (Set.mem_Ici.mpr le_rfl) hu hu

/-- Alternating Taylor polynomial bounds for `Real.erf x` on `0 ≤ x`: even partial sums bound
`Real.erf x` from below and odd partial sums bound `Real.erf x` from above. -/
theorem erf_taylor_bounds {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (2 / √_root_.Real.pi) *
        (∑ k ∈ Finset.range (2 * m),
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))) ≤
      Real.erf x ∧
    Real.erf x ≤
      (2 / √_root_.Real.pi) *
        ∑ k ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1)) := by
  have hpoly_int : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range n, (-(t ^ 2)) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1)) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 x)
        ((by fun_prop : Continuous fun t : ℝ ↦
          (-(t ^ 2)) ^ k / (k.factorial : ℝ)).intervalIntegrable 0 x), ih]
      congr 1
      have hterm : (fun t : ℝ ↦ (-(t ^ 2)) ^ k / (k.factorial : ℝ)) =
          fun t : ℝ ↦ ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) := by
        ext t; rw [neg_eq_neg_one_mul (t ^ 2), mul_pow, ← pow_mul]; ring
      rw [hterm, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hkf, h2k]
  have hlow_pt : ∀ t : ℝ, ∑ k ∈ Finset.range (2 * m), (-(t ^ 2)) ^ k / (k.factorial : ℝ) ≤
      _root_.Real.exp (-t ^ 2) := fun t ↦ by
    have h := exp_neg_alternating_taylor_nonneg (2 * m) (sq_nonneg t)
    rwa [pow_mul, neg_one_sq, one_pow, one_mul, sub_nonneg] at h
  have hhigh_pt : ∀ t : ℝ, _root_.Real.exp (-t ^ 2) ≤
      ∑ k ∈ Finset.range (2 * m + 1), (-(t ^ 2)) ^ k / (k.factorial : ℝ) := fun t ↦ by
    have h := exp_neg_alternating_taylor_nonneg (2 * m + 1) (sq_nonneg t)
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h; linarith
  have hlow_int := hpoly_int (2 * m) ▸ intervalIntegral.integral_mono_on hx
    ((by fun_prop : Continuous _).intervalIntegrable 0 x)
    ((by fun_prop : Continuous fun t : ℝ ↦ _root_.Real.exp (-t ^ 2)).intervalIntegrable 0 x)
    fun t _ ↦ hlow_pt t
  have hhigh_int := hpoly_int (2 * m + 1) ▸ intervalIntegral.integral_mono_on hx
    ((by fun_prop : Continuous fun t : ℝ ↦ _root_.Real.exp (-t ^ 2)).intervalIntegrable 0 x)
    ((by fun_prop : Continuous _).intervalIntegrable 0 x) fun t _ ↦ hhigh_pt t
  have hconst : 0 ≤ 2 / √_root_.Real.pi := by positivity
  rw [Real.erf_def]
  exact ⟨mul_le_mul_of_nonneg_left hlow_int hconst, mul_le_mul_of_nonneg_left hhigh_int hconst⟩

/-- First-group law `N(0, 4)` in the Gaussian vs Gaussian-mixture null example. -/
noncomputable def fig2XLaw : Measure ℝ := gaussianReal 0 4
/-- Unfolding formula for `fig2XLaw`. -/
theorem fig2XLaw_def : fig2XLaw = gaussianReal 0 4 := rfl
/-- `fig2XLaw` is a probability measure. -/
scoped instance instIsProbabilityMeasureFig2XLaw : IsProbabilityMeasure fig2XLaw := by
  rw [fig2XLaw_def]; infer_instance

/-- Second-group Gaussian-mixture law `0.7 * N(-1, 1) + 0.3 * N(2.9, 1)`. -/
noncomputable def fig2YLaw : Measure ℝ :=
  (7 / 10 : ℝ≥0∞) • gaussianReal (-1) 1 + (3 / 10 : ℝ≥0∞) • gaussianReal (29 / 10) 1
/-- Unfolding formula for `fig2YLaw`. -/
theorem fig2YLaw_def :
    fig2YLaw =
      (7 / 10 : ℝ≥0∞) • gaussianReal (-1) 1 + (3 / 10 : ℝ≥0∞) • gaussianReal (29 / 10) 1 := rfl
/-- `fig2YLaw` is a probability measure. -/
scoped instance instIsProbabilityMeasureFig2YLaw : IsProbabilityMeasure fig2YLaw := by
  rw [fig2YLaw_def]; refine isProbabilityMeasure_smul_add ?_
  rw [← ENNReal.add_div, show (7 : ℝ≥0∞) + 3 = 10 by norm_num]
  exact ENNReal.div_self (by norm_num) (by finiteness)

/-- Exact closed-form evaluation of `stochasticSuperiority fig2XLaw fig2YLaw`. -/
theorem stochasticSuperiority_fig2 :
    stochasticSuperiority fig2XLaw fig2YLaw =
      (7 / 10 : ℝ) * cdf (gaussianReal 0 1) (-1 / √5) +
        (3 / 10 : ℝ) * cdf (gaussianReal 0 1) (29 / 10 / √5) := by
  rw [fig2XLaw_def, fig2YLaw_def,
    stochasticSuperiority_smul_add_right _ _ _ (by finiteness) (by finiteness),
    stochasticSuperiority_gaussianReal 0 (-1) (by norm_num),
    stochasticSuperiority_gaussianReal 0 (29 / 10) (by norm_num)]
  have h7 : ((7 / 10 : ℝ≥0∞)).toReal = 7 / 10 := by norm_num
  have h3 : ((3 / 10 : ℝ≥0∞)).toReal = 3 / 10 := by norm_num
  rw [h7, h3]; norm_num

private lemma div_sqrt_ten_pow_odd (c : ℝ) (k : ℕ) :
    (c / √10) ^ (2 * k + 1) = (c / √10) * (c ^ 2 / 10) ^ k := by
  rw [pow_succ', pow_mul, div_pow, _root_.Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

/-- Numerical verification that `stochasticSuperiority fig2XLaw fig2YLaw` lies within `1 / 1000`
of `1 / 2`. -/
theorem abs_stochasticSuperiority_fig2_sub_half_lt :
    |stochasticSuperiority fig2XLaw fig2YLaw - 1 / 2| < 1 / 1000 := by
  have hsqrt52 : √(5 : ℝ) * √2 = √10 := by
    rw [← _root_.Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hdiff : stochasticSuperiority fig2XLaw fig2YLaw - 1 / 2 =
      (1 / 20 : ℝ) * (3 * Real.erf ((29 / 10) / √10) - 7 * Real.erf (1 / √10)) := by
    rw [stochasticSuperiority_fig2, TauCeti.Probability.cdf_gaussianReal_zero_one (-1 / √5),
      TauCeti.Probability.cdf_gaussianReal_zero_one (29 / 10 / √5), div_div, div_div, hsqrt52,
      neg_div, Real.erf_neg]; ring
  have ha_bounds := erf_taylor_bounds (x := 1 / √10) (by positivity) 1
  have hb_bounds := erf_taylor_bounds (x := (29 / 10) / √10) (by positivity) 2
  simp only [div_sqrt_ten_pow_odd] at ha_bounds hb_bounds
  let s : ℝ := (2 / √_root_.Real.pi) * (1 / √10)
  have hs_pos : 0 < s := by positivity
  have ha_low : s * (29 / 30) ≤ Real.erf (1 / √10) := by
    refine le_trans ?_ ha_bounds.1
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    ring_nf; exact le_rfl
  have ha_high : Real.erf (1 / √10) ≤ s * (2903 / 3000) := by
    refine le_trans ha_bounds.2 ?_
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    ring_nf; exact le_rfl
  let termB : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * (29 / 10) * ((29 / 10 : ℝ) ^ 2 / 10) ^ k / ((k.factorial : ℝ) * (2 * k + 1))
  have hb_low : s * (∑ k ∈ Finset.range 4, termB k) ≤ Real.erf ((29 / 10) / √10) := by
    refine le_trans (le_of_eq ?_) hb_bounds.1
    simp only [s, termB, mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb_high : Real.erf ((29 / 10) / √10) ≤ s * (∑ k ∈ Finset.range 5, termB k) := by
    refine le_trans hb_bounds.2 (le_of_eq ?_)
    simp only [s, termB, mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnum_low : -(1 / 20 : ℝ) < 3 * (∑ k ∈ Finset.range 4, termB k) - 7 * (2903 / 3000) := by
    simp only [termB, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hnum_high : 3 * (∑ k ∈ Finset.range 5, termB k) - 7 * (29 / 30) < (1 / 20 : ℝ) := by
    simp only [termB, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hdenom_gt : (5 : ℝ) < √_root_.Real.pi * √10 := by
    calc (5 : ℝ) = √((5 : ℝ) ^ 2) := (_root_.Real.sqrt_sq (by norm_num)).symm
      _ < √(_root_.Real.pi * 10) :=
        _root_.Real.sqrt_lt_sqrt (by norm_num) (by linarith [_root_.Real.pi_gt_three])
      _ = √_root_.Real.pi * √10 := _root_.Real.sqrt_mul _root_.Real.pi_pos.le 10
  have hprod_lt : (1 / 20 : ℝ) * (s * (1 / 20)) < 1 / 1000 := by
    have hpos : 0 < √_root_.Real.pi * √10 := by positivity
    rw [show (1 / 20 : ℝ) * (s * (1 / 20)) = (1 / 200 : ℝ) / (√_root_.Real.pi * √10) by
      simp only [s]; field_simp; ring]
    rw [div_lt_iff₀ hpos]; linarith
  have hcomb_low : -(s * (1 / 20)) < 3 * Real.erf ((29 / 10) / √10) - 7 * Real.erf (1 / √10) :=
    calc -(s * (1 / 20)) = s * -(1 / 20) := by ring
      _ < s * (3 * (∑ k ∈ Finset.range 4, termB k) - 7 * (2903 / 3000)) :=
        mul_lt_mul_of_pos_left hnum_low hs_pos
      _ ≤ 3 * Real.erf ((29 / 10) / √10) - 7 * Real.erf (1 / √10) := by linarith [hb_low, ha_high]
  have hcomb_high : 3 * Real.erf ((29 / 10) / √10) - 7 * Real.erf (1 / √10) < s * (1 / 20) :=
    calc 3 * Real.erf ((29 / 10) / √10) - 7 * Real.erf (1 / √10)
        ≤ s * (3 * (∑ k ∈ Finset.range 5, termB k) - 7 * (29 / 30)) := by linarith [hb_high, ha_low]
      _ < s * (1 / 20) := mul_lt_mul_of_pos_left hnum_high hs_pos
  rw [hdiff, abs_lt]; exact ⟨by linarith, by linarith⟩

end GaussianAndFig2

/-! ### 4. Equal-median Beta-mixture counterexample (`θ = 1349 / 1848 > 1 / 2`) -/

section BetaMixtureFig1

private noncomputable def repeatedBetaMeasure (a b : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • betaMeasure a b + (1 / 2 : ℝ≥0∞) • (betaMeasure a b).map (fun x ↦ x + 1)

/-- Equal-weight mixture `(1 / 2) • Beta(2, 5) + (1 / 2) • (Beta(2, 5) + 1)` on `[0, 2]`. -/
noncomputable def fig1XLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • betaMeasure 2 5 + (1 / 2 : ℝ≥0∞) • (betaMeasure 2 5).map (fun x ↦ x + 1)
/-- Unfolding formula for `fig1XLaw`. -/
theorem fig1XLaw_def :
    fig1XLaw =
      (1 / 2 : ℝ≥0∞) • betaMeasure 2 5 +
        (1 / 2 : ℝ≥0∞) • (betaMeasure 2 5).map (fun x ↦ x + 1) := rfl

/-- Equal-weight mixture `(1 / 2) • Beta(5, 2) + (1 / 2) • (Beta(5, 2) + 1)` on `[0, 2]`. -/
noncomputable def fig1YLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • betaMeasure 5 2 + (1 / 2 : ℝ≥0∞) • (betaMeasure 5 2).map (fun y ↦ y + 1)
/-- Unfolding formula for `fig1YLaw`. -/
theorem fig1YLaw_def :
    fig1YLaw =
      (1 / 2 : ℝ≥0∞) • betaMeasure 5 2 +
        (1 / 2 : ℝ≥0∞) • (betaMeasure 5 2).map (fun y ↦ y + 1) := rfl

private lemma fig1XLaw_eq_repeated : fig1XLaw = repeatedBetaMeasure 2 5 := rfl
private lemma fig1YLaw_eq_repeated : fig1YLaw = repeatedBetaMeasure 5 2 := rfl

private lemma isProbabilityMeasure_repeatedBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (repeatedBetaMeasure a b) := by
  have hbeta : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  refine isProbabilityMeasure_smul_add ?_
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.div_self (by norm_num) (by finiteness)

/-- `fig1XLaw` is a probability measure. -/
scoped instance instIsProbabilityMeasureFig1XLaw : IsProbabilityMeasure fig1XLaw := by
  rw [fig1XLaw_eq_repeated]; exact isProbabilityMeasure_repeatedBeta (by norm_num) (by norm_num)
/-- `fig1YLaw` is a probability measure. -/
scoped instance instIsProbabilityMeasureFig1YLaw : IsProbabilityMeasure fig1YLaw := by
  rw [fig1YLaw_eq_repeated]; exact isProbabilityMeasure_repeatedBeta (by norm_num) (by norm_num)

private lemma cdf_repeatedBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    cdf (repeatedBetaMeasure a b) z =
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta a b z +
        (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta a b (z - 1) := by
  have hprob : IsProbabilityMeasure (repeatedBetaMeasure a b) :=
    isProbabilityMeasure_repeatedBeta ha hb
  have hbeta : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Iic z = Set.Iic (z - 1) := by
    ext x; simp [le_sub_iff_add_le]
  rw [cdf_eq_real]
  simp only [repeatedBetaMeasure, measureReal_def, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← measureReal_def, ← measureReal_def,
    TauCeti.Probability.measureReal_Iic_betaMeasure ha hb z,
    TauCeti.Probability.measureReal_Iic_betaMeasure ha hb (z - 1)]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [hhalf]

private lemma cdf_and_quantile_repeatedBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cdf (repeatedBetaMeasure a b) 1 = 1 / 2 ∧ (repeatedBetaMeasure a b).quantile (1 / 2) = 1 := by
  let μ := repeatedBetaMeasure a b
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_repeatedBeta ha hb
  have hcdf1 : cdf μ 1 = 1 / 2 := by
    rw [cdf_repeatedBeta ha hb 1, sub_self,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl]; norm_num
  refine ⟨hcdf1, le_antisymm ((Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mpr hcdf1.ge)
    ?_⟩
  by_contra! hlt
  have hle : (1 / 2 : ℝ) ≤ cdf μ (μ.quantile (1 / 2)) := Measure.le_cdf_quantile μ (by norm_num)
  have hval := cdf_repeatedBeta ha hb (μ.quantile (1 / 2))
  have hlt1 := (TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mpr hlt
  have hzero := TauCeti.regularizedIncompleteBeta_eq_zero_of_neg a b
    (by linarith : μ.quantile (1 / 2) - 1 < 0)
  linarith

/-- `fig1XLaw` has cumulative mass `1 / 2` at `1` (median `1`). -/
@[simp, grind =]
theorem cdf_fig1XLaw_one : cdf fig1XLaw 1 = 1 / 2 := by
  rw [fig1XLaw_eq_repeated]
  exact (cdf_and_quantile_repeatedBeta (by norm_num) (by norm_num)).1
/-- `fig1YLaw` has cumulative mass `1 / 2` at `1` (median `1`). -/
@[simp, grind =]
theorem cdf_fig1YLaw_one : cdf fig1YLaw 1 = 1 / 2 := by
  rw [fig1YLaw_eq_repeated]
  exact (cdf_and_quantile_repeatedBeta (by norm_num) (by norm_num)).1
/-- The median (`2⁻¹`-quantile) of `fig1XLaw` equals `1`. -/
@[simp, grind =]
theorem quantile_fig1XLaw_half : fig1XLaw.quantile 2⁻¹ = 1 := by
  rw [fig1XLaw_eq_repeated, ← one_div]
  exact (cdf_and_quantile_repeatedBeta (by norm_num) (by norm_num)).2
/-- The median (`2⁻¹`-quantile) of `fig1YLaw` equals `1`. -/
@[simp, grind =]
theorem quantile_fig1YLaw_half : fig1YLaw.quantile 2⁻¹ = 1 := by
  rw [fig1YLaw_eq_repeated, ← one_div]
  exact (cdf_and_quantile_repeatedBeta (by norm_num) (by norm_num)).2

private lemma measure_Iio_and_Ioi_one_repeatedBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (repeatedBetaMeasure a b).real (Set.Iio 1) = 1 / 2 ∧
    (repeatedBetaMeasure a b).real (Set.Ioi 1) = 1 / 2 := by
  have hprob : IsProbabilityMeasure (repeatedBetaMeasure a b) :=
    isProbabilityMeasure_repeatedBeta ha hb
  have hsing : repeatedBetaMeasure a b {1} = 0 := by
    have h1 : betaMeasure a b {1} = 0 := by
      rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]; exact measure_singleton 1
    have h2 : (betaMeasure a b).map (fun x ↦ x + 1) {1} = 0 := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]
      have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' {(1 : ℝ)} = {0} := by ext x; simp
      rw [hpre, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]; exact measure_singleton 0
    simp [repeatedBetaMeasure, h1, h2]
  have hcdf1 := (cdf_and_quantile_repeatedBeta ha hb).1
  exact ⟨by rw [measureReal_congr (Iio_ae_eq_Iic' hsing), ← cdf_eq_real]; exact hcdf1,
    by rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf1]; norm_num⟩

/-- Equal `1 / 4` quadrant probabilities around the shared median `1` under
`fig1XLaw.prod fig1YLaw`. -/
theorem fig1_quadrant_probs :
    (fig1XLaw.prod fig1YLaw).real {p : ℝ × ℝ | p.1 < 1 ∧ 1 < p.2} = 1 / 4 ∧
    (fig1XLaw.prod fig1YLaw).real {p : ℝ × ℝ | 1 < p.1 ∧ p.2 < 1} = 1 / 4 ∧
    (fig1XLaw.prod fig1YLaw).real {p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1} = 1 / 4 ∧
    (fig1XLaw.prod fig1YLaw).real {p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2} = 1 / 4 := by
  have hprod : ∀ s t : Set ℝ, (fig1XLaw.prod fig1YLaw).real (s ×ˢ t) =
      fig1XLaw.real s * fig1YLaw.real t := fun s t ↦ by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  obtain ⟨hx_lt, hx_gt⟩ := measure_Iio_and_Ioi_one_repeatedBeta (a := 2) (b := 5)
    (by norm_num) (by norm_num)
  obtain ⟨hy_lt, hy_gt⟩ := measure_Iio_and_Ioi_one_repeatedBeta (a := 5) (b := 2)
    (by norm_num) (by norm_num)
  change (fig1XLaw.prod fig1YLaw).real (Set.Iio 1 ×ˢ Set.Ioi 1) = 1 / 4 ∧
    (fig1XLaw.prod fig1YLaw).real (Set.Ioi 1 ×ˢ Set.Iio 1) = 1 / 4 ∧
    (fig1XLaw.prod fig1YLaw).real (Set.Iio 1 ×ˢ Set.Iio 1) = 1 / 4 ∧
    (fig1XLaw.prod fig1YLaw).real (Set.Ioi 1 ×ˢ Set.Ioi 1) = 1 / 4
  rw [hprod, hprod, hprod, hprod, fig1XLaw_eq_repeated, fig1YLaw_eq_repeated,
    hx_lt, hx_gt, hy_lt, hy_gt]
  norm_num

private lemma stochasticSuperiority_eq_one_of_ae_lt {Fx Fy : Measure ℝ}
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (hFx : ∀ᵐ x ∂Fx, x < 1) (hFy : ∀ᵐ y ∂Fy, 1 < y) : stochasticSuperiority Fx Fy = 1 := by
  rw [stochasticSuperiority_def]
  have hae : ∀ᵐ p ∂Fx.prod Fy, rocIndicator p.2 p.1 = 1 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hFx] with x hx; filter_upwards [hFy] with y hy
      exact rocIndicator_of_lt (lt_trans hx hy)
    · exact (measurable_rocIndicator.comp measurable_swap) (measurableSet_singleton 1)
  rw [integral_congr_ae hae]; simp

private lemma ae_lt_one_betaMeasure (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x < 1 := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with x hx using hx.2
private lemma ae_one_lt_map_add_one_betaMeasure (a b : ℝ) :
    ∀ᵐ y ∂(betaMeasure a b).map (fun x ↦ x + 1), 1 < y := by
  rw [ae_map_iff (by fun_prop) (p := fun y : ℝ ↦ 1 < y) measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with x hx using by linarith [hx.1]

/-- Quadrant (1) stochastic superiority (`X` on `(0, 1)`, `Y` on `(1, 2)`): `= 1`. -/
theorem stochasticSuperiority_beta25_shift_beta52 :
    stochasticSuperiority (betaMeasure 2 5) ((betaMeasure 5 2).map (fun y ↦ y + 1)) = 1 := by
  have h1 := isProbabilityMeasureBeta (α := 2) (β := 5) (by norm_num) (by norm_num)
  have h2 := isProbabilityMeasureBeta (α := 5) (β := 2) (by norm_num) (by norm_num)
  exact stochasticSuperiority_eq_one_of_ae_lt (ae_lt_one_betaMeasure 2 5)
    (ae_one_lt_map_add_one_betaMeasure 5 2)

/-- Quadrant (2) stochastic superiority (`X` on `(1, 2)`, `Y` on `(0, 1)`): `= 0`. -/
theorem stochasticSuperiority_shift_beta25_beta52 :
    stochasticSuperiority ((betaMeasure 2 5).map (fun x ↦ x + 1)) (betaMeasure 5 2) = 0 := by
  have h1 := isProbabilityMeasureBeta (α := 2) (β := 5) (by norm_num) (by norm_num)
  have h2 := isProbabilityMeasureBeta (α := 5) (β := 2) (by norm_num) (by norm_num)
  have hswap := stochasticSuperiority_eq_one_of_ae_lt (ae_lt_one_betaMeasure 5 2)
    (ae_one_lt_map_add_one_betaMeasure 2 5)
  linarith [stochasticSuperiority_add_swap ((betaMeasure 2 5).map (fun x ↦ x + 1))
    (betaMeasure 5 2)]

/-- Quadrant (3) stochastic superiority (`X ~ Beta(2, 5)` vs `Y ~ Beta(5, 2)` on `(0, 1)`):
`stochasticSuperiority (betaMeasure 2 5) (betaMeasure 5 2) = 887 / 924`. -/
theorem stochasticSuperiority_beta25_beta52 :
    stochasticSuperiority (betaMeasure 2 5) (betaMeasure 5 2) = 887 / 924 := by
  have hp25 := isProbabilityMeasureBeta (α := 2) (β := 5) (by norm_num) (by norm_num)
  have hp52 := isProbabilityMeasureBeta (α := 5) (β := 2) (by norm_num) (by norm_num)
  have hnoAtoms : NullSingletonClass (betaMeasure 2 5) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]; infer_instance
  have hbeta15 : beta 1 5 = 1 / 5 := by
    rw [beta, show (1 : ℝ) + 5 = (5 : ℕ) + 1 by norm_num,
      show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, _root_.Real.Gamma_one,
      _root_.Real.Gamma_nat_eq_factorial 4, _root_.Real.Gamma_nat_eq_factorial 5]
    norm_num [Nat.factorial]
  have hcdf_ae : ∀ᵐ y ∂betaMeasure 5 2, cdf (betaMeasure 2 5) y =
      (1 - 6 * (y ^ (0 : ℝ) * (1 - y) ^ (5 : ℝ))) + 5 * (y ^ (0 : ℝ) * (1 - y) ^ (6 : ℝ)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 5 2] with y hy
    rw [TauCeti.Probability.cdf_betaMeasure_eq (by norm_num) (by norm_num) y,
      show (2 : ℝ) = 1 + 1 by norm_num,
      TauCeti.regularizedIncompleteBeta_add_one_left one_pos (by norm_num) hy.1.le hy.2.le,
      TauCeti.regularizedIncompleteBeta_one_left (by norm_num) hy.1.le hy.2.le,
      hbeta15, _root_.Real.rpow_one, _root_.Real.rpow_zero, one_mul, one_mul,
      show (6 : ℝ) = 5 + 1 by norm_num, _root_.Real.rpow_add_one (sub_pos.mpr hy.2).ne' 5]; ring
  have hint5 : Integrable (fun y : ℝ ↦ y ^ (0 : ℝ) * (1 - y) ^ (5 : ℝ)) (betaMeasure 5 2) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hint6 : Integrable (fun y : ℝ ↦ y ^ (0 : ℝ) * (1 - y) ^ (6 : ℝ)) (betaMeasure 5 2) :=
    (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have h12 : Integrable (fun y : ℝ ↦ 1 - 6 * (y ^ (0 : ℝ) * (1 - y) ^ (5 : ℝ)))
      (betaMeasure 5 2) := (integrable_const (1 : ℝ)).sub (hint5.const_mul 6)
  rw [stochasticSuperiority_eq_integral_cdf_of_noAtoms, integral_congr_ae hcdf_ae,
    integral_add h12 (hint6.const_mul 5),
    integral_sub (integrable_const (1 : ℝ)) (hint5.const_mul 6),
    integral_const, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [probReal_univ, smul_eq_mul, mul_one, add_zero, beta]
  rw [show (5 : ℝ) + (2 + 5) = (11 : ℕ) + 1 by norm_num,
    show (5 : ℝ) + (2 + 6) = (12 : ℕ) + 1 by norm_num,
    show (5 : ℝ) + 2 = (6 : ℕ) + 1 by norm_num, show (2 : ℝ) + 5 = (6 : ℕ) + 1 by norm_num,
    show (2 : ℝ) + 6 = (7 : ℕ) + 1 by norm_num, show (5 : ℝ) = (4 : ℕ) + 1 by norm_num,
    show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, _root_.Real.Gamma_nat_eq_factorial 11,
    _root_.Real.Gamma_nat_eq_factorial 12, _root_.Real.Gamma_nat_eq_factorial 6,
    _root_.Real.Gamma_nat_eq_factorial 4, _root_.Real.Gamma_nat_eq_factorial 7,
    _root_.Real.Gamma_nat_eq_factorial 1]
  norm_num [Nat.factorial]

/-- Quadrant (3) strict superiority (`1 / 2 < θ(Beta(2, 5), Beta(5, 2))`). -/
theorem half_lt_stochasticSuperiority_beta25_beta52 :
    1 / 2 < stochasticSuperiority (betaMeasure 2 5) (betaMeasure 5 2) := by
  rw [stochasticSuperiority_beta25_beta52]; norm_num

/-- Quadrant (4) stochastic superiority (`X ~ Beta(2, 5) + 1` vs `Y ~ Beta(5, 2) + 1` on `(1, 2)`),
equal to `887 / 924`. -/
theorem stochasticSuperiority_shift_beta25_shift_beta52 :
    stochasticSuperiority ((betaMeasure 2 5).map (fun x ↦ x + 1))
      ((betaMeasure 5 2).map (fun y ↦ y + 1)) = 887 / 924 := by
  have hp52 := isProbabilityMeasureBeta (α := 5) (β := 2) (by norm_num) (by norm_num)
  have hmono : StrictMono (fun t : ℝ ↦ t + 1) := fun a b hab ↦ by linarith
  rw [stochasticSuperiority_map_strictMono _ _ hmono, stochasticSuperiority_beta25_beta52]

/-- Four-quadrant decomposition of `stochasticSuperiority fig1XLaw fig1YLaw`. -/
theorem stochasticSuperiority_fig1_quadrant_decomp :
    stochasticSuperiority fig1XLaw fig1YLaw =
      (1 / 4 : ℝ) *
        (stochasticSuperiority (betaMeasure 2 5) ((betaMeasure 5 2).map (fun y ↦ y + 1)) +
          stochasticSuperiority ((betaMeasure 2 5).map (fun x ↦ x + 1)) (betaMeasure 5 2) +
          stochasticSuperiority (betaMeasure 2 5) (betaMeasure 5 2) +
          stochasticSuperiority ((betaMeasure 2 5).map (fun x ↦ x + 1))
            ((betaMeasure 5 2).map (fun y ↦ y + 1))) := by
  have hp25 := isProbabilityMeasureBeta (α := 2) (β := 5) (by norm_num) (by norm_num)
  have hp52 := isProbabilityMeasureBeta (α := 5) (β := 2) (by norm_num) (by norm_num)
  rw [fig1XLaw_def, stochasticSuperiority_smul_add_left _ _ _ (by finiteness) (by finiteness),
    fig1YLaw_def, stochasticSuperiority_smul_add_right _ _ _ (by finiteness) (by finiteness),
    stochasticSuperiority_smul_add_right _ _ _ (by finiteness) (by finiteness)]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [hhalf]; ring

/-- Exact rational evaluation `stochasticSuperiority fig1XLaw fig1YLaw = 1349 / 1848`. -/
theorem stochasticSuperiority_fig1 : stochasticSuperiority fig1XLaw fig1YLaw = 1349 / 1848 := by
  rw [stochasticSuperiority_fig1_quadrant_decomp, stochasticSuperiority_beta25_shift_beta52,
    stochasticSuperiority_shift_beta25_beta52, stochasticSuperiority_beta25_beta52,
    stochasticSuperiority_shift_beta25_shift_beta52]; norm_num

/-- Despite having identical medians (`1`), `1 / 2 < stochasticSuperiority fig1XLaw fig1YLaw`. -/
theorem half_lt_stochasticSuperiority_fig1 : 1 / 2 < stochasticSuperiority fig1XLaw fig1YLaw := by
  rw [stochasticSuperiority_fig1]; norm_num

end BetaMixtureFig1

/-! ### 5. Heaviside step function, sample stochastic superiority, ROC-AUC, and non-transitivity -/

section SampleStochasticSuperiority

/-- Tie-adjusted Heaviside step function (`1` for `0 < v`, `1 / 2` for `v = 0`, `0` for `v < 0`). -/
noncomputable def heaviside (v : ℝ) : ℝ := if 0 < v then 1 else if v = 0 then 1 / 2 else 0
/-- Unfolding formula for `heaviside`. -/
theorem heaviside_def (v : ℝ) :
    heaviside v = if 0 < v then 1 else if v = 0 then 1 / 2 else 0 := rfl

@[simp, grind =]
theorem heaviside_of_pos {v : ℝ} (hv : 0 < v) : heaviside v = 1 := by simp [heaviside_def, hv]
@[simp, grind =]
theorem heaviside_zero : heaviside 0 = 1 / 2 := by simp [heaviside_def]
@[simp, grind =]
theorem heaviside_of_neg {v : ℝ} (hv : v < 0) : heaviside v = 0 := by
  simp [heaviside_def, not_lt.mpr hv.le, hv.ne]

/-- Complementary reflection symmetry `heaviside v + heaviside (-v) = 1`. -/
theorem heaviside_add_neg (v : ℝ) : heaviside v + heaviside (-v) = 1 := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [heaviside_of_neg hv, heaviside_of_pos (neg_pos.mpr hv)]; norm_num
  · rw [neg_zero, heaviside_zero]; norm_num
  · rw [heaviside_of_pos hv, heaviside_of_neg (neg_lt_zero.mpr hv)]; norm_num

/-- `heaviside (y - x)` coincides with `rocIndicator y x`. -/
@[simp, grind =]
theorem heaviside_sub_eq_rocIndicator (y x : ℝ) : heaviside (y - x) = rocIndicator y x := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [heaviside_of_pos (sub_pos.mpr h), rocIndicator_of_lt h]
  · rw [sub_self, heaviside_zero, rocIndicator_self]
  · rw [heaviside_of_neg (sub_neg.mpr h), rocIndicator_of_gt h]

/-- `heaviside` is nonnegative. -/
theorem heaviside_nonneg (v : ℝ) : 0 ≤ heaviside v := by
  rw [← sub_zero v, heaviside_sub_eq_rocIndicator]; exact rocIndicator_nonneg v 0
/-- `heaviside` is bounded above by `1`. -/
theorem heaviside_le_one (v : ℝ) : heaviside v ≤ 1 := by
  rw [← sub_zero v, heaviside_sub_eq_rocIndicator]; exact rocIndicator_le_one v 0
/-- `heaviside` takes values in `[0, 1]`. -/
theorem heaviside_mem_Icc (v : ℝ) : heaviside v ∈ Set.Icc 0 1 :=
  ⟨heaviside_nonneg v, heaviside_le_one v⟩

/-- `heaviside` is monotone non-decreasing on `ℝ`. -/
theorem heaviside_monotone : Monotone heaviside := fun v₁ v₂ hv ↦ by
  rw [← sub_zero v₁, ← sub_zero v₂, heaviside_sub_eq_rocIndicator, heaviside_sub_eq_rocIndicator]
  exact rocIndicator_mono_left hv
/-- For fixed `x`, `y ↦ heaviside (y - x)` is monotone non-decreasing. -/
theorem heaviside_monotone_sub_left (x : ℝ) : Monotone (fun y ↦ heaviside (y - x)) :=
  fun _ _ hy ↦ heaviside_monotone (sub_le_sub_right hy x)
/-- For fixed `y`, `x ↦ heaviside (y - x)` is antitone non-increasing. -/
theorem heaviside_antitone_sub_right (y : ℝ) : Antitone (fun x ↦ heaviside (y - x)) :=
  fun _ _ hx ↦ heaviside_monotone (sub_le_sub_left hx y)
/-- `heaviside` is Borel measurable. -/
@[fun_prop]
theorem measurable_heaviside : Measurable heaviside := heaviside_monotone.measurable

section FiniteSamples

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Sample stochastic superiority `θ̂(x, y)` comparing finite samples `x : ι₁ → ℝ` and
`y : ι₂ → ℝ`: `(∑ i, ∑ j, heaviside (y j - x i)) / (card ι₁ * card ι₂)`. -/
noncomputable def sampleStochasticSuperiority (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (∑ i : ι₁, ∑ j : ι₂, heaviside (y j - x i)) / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))
/-- Unfolding formula for `sampleStochasticSuperiority`. -/
theorem sampleStochasticSuperiority_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y =
      (∑ i : ι₁, ∑ j : ι₂, heaviside (y j - x i)) /
        ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := rfl

/-- `sampleStochasticSuperiority x y` equals `empiricalAuc y x` (`y` positive, `x` negative). -/
theorem sampleStochasticSuperiority_eq_empiricalAuc (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y = empiricalAuc y x := by
  rw [sampleStochasticSuperiority_def, empiricalAuc_def,
    mul_comm (Fintype.card ι₁ : ℝ) (Fintype.card ι₂ : ℝ), Finset.sum_comm]
  simp_rw [heaviside_sub_eq_rocIndicator]

/-- `sampleStochasticSuperiority` is nonnegative. -/
theorem sampleStochasticSuperiority_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    0 ≤ sampleStochasticSuperiority x y := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc]; exact empiricalAuc_nonneg y x
/-- `sampleStochasticSuperiority` is bounded above by `1`. -/
theorem sampleStochasticSuperiority_le_one (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y ≤ 1 := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc]; exact empiricalAuc_le_one y x
/-- `sampleStochasticSuperiority` takes values in `[0, 1]`. -/
theorem sampleStochasticSuperiority_mem_Icc (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y ∈ Set.Icc 0 1 :=
  ⟨sampleStochasticSuperiority_nonneg x y, sampleStochasticSuperiority_le_one x y⟩

/-- Swapping two nonempty samples reflects `sampleStochasticSuperiority` across `1 / 2`. -/
theorem sampleStochasticSuperiority_add_swap [Nonempty ι₁] [Nonempty ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority x y + sampleStochasticSuperiority y x = 1 := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc, sampleStochasticSuperiority_eq_empiricalAuc,
    add_comm]
  exact empiricalAuc_add_swap x y

/-- Comparing any nonempty sample against itself yields `1 / 2`. -/
@[simp, grind =]
theorem sampleStochasticSuperiority_self [Nonempty ι₁] (x : ι₁ → ℝ) :
    sampleStochasticSuperiority x x = 1 / 2 := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc]; exact empiricalAuc_self x

/-- Strictly increasing transformations leave `sampleStochasticSuperiority` invariant. -/
theorem sampleStochasticSuperiority_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority (f ∘ x) (f ∘ y) = sampleStochasticSuperiority x y := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc, sampleStochasticSuperiority_eq_empiricalAuc]
  exact empiricalAuc_comp_strictMono hf y x

/-- Reindexing either sample leaves `sampleStochasticSuperiority` invariant. -/
theorem sampleStochasticSuperiority_comp_equiv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    sampleStochasticSuperiority (x ∘ e₁) (y ∘ e₂) = sampleStochasticSuperiority x y := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc, sampleStochasticSuperiority_eq_empiricalAuc]
  exact empiricalAuc_comp_equiv e₂ e₁ y x

/-- **ROC Curve Area Identification**: on any strictly increasing threshold grid `t` covering `x`
and separating distinct `(y j, x i)` pairs, `trapezoidalRocArea y x t` equals
`sampleStochasticSuperiority x y`. -/
theorem trapezoidalRocArea_eq_sampleStochasticSuperiority (x : ι₁ → ℝ) (y : ι₂ → ℝ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (hmono : StrictMono t)
    (hx : ∀ i, t 0 < x i ∧ x i ≤ t (Fin.last m))
    (hsep : ∀ k : Fin m, ∀ j i, t k.castSucc < y j → y j ≤ t k.succ →
      t k.castSucc < x i → x i ≤ t k.succ → y j = x i) :
    trapezoidalRocArea y x t = sampleStochasticSuperiority x y := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc]
  exact trapezoidalRocArea_eq_empiricalAuc y x t hmono hx hsep

/-- For any finite samples `x` (negative cases) and `y` (positive cases), there exists a strictly
increasing separating threshold grid `t` with
`trapezoidalRocArea y x t = sampleStochasticSuperiority x y`. -/
theorem exists_trapezoidalRocArea_eq_sampleStochasticSuperiority (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
      StrictMono t ∧ (∀ j, t 0 < y j ∧ y j ≤ t (Fin.last m)) ∧
      (∀ i, t 0 < x i ∧ x i ≤ t (Fin.last m)) ∧
      (∀ k : Fin m, ∀ j i, t k.castSucc < y j → y j ≤ t k.succ →
        t k.castSucc < x i → x i ≤ t k.succ → y j = x i) ∧
      trapezoidalRocArea y x t = sampleStochasticSuperiority x y := by
  rw [sampleStochasticSuperiority_eq_empiricalAuc]
  exact exists_trapezoidalRocArea_eq_empiricalAuc y x

/-- Population `stochasticSuperiority` on empirical probability measures of nonempty finite samples
recovers `sampleStochasticSuperiority`. -/
theorem stochasticSuperiority_empiricalMeasureOfFintype [Nonempty ι₁] [Nonempty ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    stochasticSuperiority
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) =
      sampleStochasticSuperiority x y := by
  rw [stochasticSuperiority_eq_distributionalAuc, distributionalAuc_empiricalMeasureOfFintype,
    sampleStochasticSuperiority_eq_empiricalAuc]

end FiniteSamples

/-! ### Non-transitivity of sample and population stochastic superiority -/

private lemma eval_sampleStochasticSuperiority_fin3 (x y : Fin 3 → ℝ) :
    sampleStochasticSuperiority x y =
      (heaviside (y 0 - x 0) + heaviside (y 1 - x 0) + heaviside (y 2 - x 0) +
        (heaviside (y 0 - x 1) + heaviside (y 1 - x 1) + heaviside (y 2 - x 1)) +
        (heaviside (y 0 - x 2) + heaviside (y 1 - x 2) + heaviside (y 2 - x 2))) / 9 := by
  rw [sampleStochasticSuperiority_def]; simp only [Fin.sum_univ_three, Fintype.card_fin]; norm_num

/-- Pairwise evaluation `θ̂(x, y) = 5 / 9` for `x = (1, 6, 8)` and `y = (2, 4, 9)`. -/
theorem sampleStochasticSuperiority_fig5_xy :
    sampleStochasticSuperiority (![1, 6, 8] : Fin 3 → ℝ) (![2, 4, 9] : Fin 3 → ℝ) = 5 / 9 := by
  rw [eval_sampleStochasticSuperiority_fin3]; norm_num [heaviside_def]
/-- Pairwise evaluation `θ̂(y, z) = 5 / 9` for `y = (2, 4, 9)` and `z = (3, 5, 7)`. -/
theorem sampleStochasticSuperiority_fig5_yz :
    sampleStochasticSuperiority (![2, 4, 9] : Fin 3 → ℝ) (![3, 5, 7] : Fin 3 → ℝ) = 5 / 9 := by
  rw [eval_sampleStochasticSuperiority_fin3]; norm_num [heaviside_def]
/-- Pairwise evaluation `θ̂(z, x) = 5 / 9` for `z = (3, 5, 7)` and `x = (1, 6, 8)`. -/
theorem sampleStochasticSuperiority_fig5_zx :
    sampleStochasticSuperiority (![3, 5, 7] : Fin 3 → ℝ) (![1, 6, 8] : Fin 3 → ℝ) = 5 / 9 := by
  rw [eval_sampleStochasticSuperiority_fin3]; norm_num [heaviside_def]

/-- Explicit three-sample non-transitive cycle `x = (1, 6, 8)`, `y = (2, 4, 9)`, `z = (3, 5, 7)`:
each cyclic comparison achieves `5 / 9 > 1 / 2`, so `x ≺ z` fails (`= 4 / 9 < 1 / 2`). -/
theorem sampleStochasticSuperiority_nonTransitive :
    let x : Fin 3 → ℝ := ![1, 6, 8]
    let y : Fin 3 → ℝ := ![2, 4, 9]
    let z : Fin 3 → ℝ := ![3, 5, 7]
    sampleStochasticSuperiority x y = 5 / 9 ∧ sampleStochasticSuperiority y z = 5 / 9 ∧
    sampleStochasticSuperiority z x = 5 / 9 ∧ 1 / 2 < sampleStochasticSuperiority x y ∧
    1 / 2 < sampleStochasticSuperiority y z ∧ 1 / 2 < sampleStochasticSuperiority z x ∧
    ¬ (1 / 2 < sampleStochasticSuperiority x z) := by
  dsimp only
  have hxz : sampleStochasticSuperiority (![1, 6, 8] : Fin 3 → ℝ) (![3, 5, 7] : Fin 3 → ℝ) =
      4 / 9 := by
    linarith [sampleStochasticSuperiority_add_swap (![1, 6, 8] : Fin 3 → ℝ)
      (![3, 5, 7] : Fin 3 → ℝ), sampleStochasticSuperiority_fig5_zx]
  rw [sampleStochasticSuperiority_fig5_xy, sampleStochasticSuperiority_fig5_yz,
    sampleStochasticSuperiority_fig5_zx, hxz]; norm_num

/-- Strict sample superiority `x ≺ y ↔ 1 / 2 < sampleStochasticSuperiority x y` is not transitive
on `Fin 3 → ℝ`. -/
theorem not_isTrans_sampleStochasticSuperiority :
    ¬ IsTrans (Fin 3 → ℝ) (fun x y ↦ 1 / 2 < sampleStochasticSuperiority x y) := by
  intro htrans
  obtain ⟨_, _, _, hxy, hyz, _, hnot_xz⟩ := sampleStochasticSuperiority_nonTransitive
  exact hnot_xz (htrans.trans _ _ _ hxy hyz)

/-- Strict population superiority `Fx ≺ Fy ↔ 1 / 2 < stochasticSuperiority Fx Fy` is not
transitive on Borel probability measures `ProbabilityMeasure ℝ`. -/
theorem not_isTrans_stochasticSuperiority :
    ¬ IsTrans (ProbabilityMeasure ℝ)
      (fun Fx Fy ↦ 1 / 2 < stochasticSuperiority (Fx : Measure ℝ) (Fy : Measure ℝ)) := by
  intro htrans
  refine not_isTrans_sampleStochasticSuperiority ⟨fun x y z hxy hyz ↦ ?_⟩
  rw [← stochasticSuperiority_empiricalMeasureOfFintype] at hxy hyz ⊢
  exact htrans.trans
    (TauCeti.Probability.empiricalMeasureOfFintype x)
    (TauCeti.Probability.empiricalMeasureOfFintype y)
    (TauCeti.Probability.empiricalMeasureOfFintype z) hxy hyz

end SampleStochasticSuperiority

end Papers.arxiv_2609_19986
