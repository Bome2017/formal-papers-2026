module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Truncated Chi-Squared Concentration and Moments (Liu–Gao–Samworth Lemmas 5, 6, 7)

This module develops the truncated chi-squared centering `nuTau`, the per-coordinate statistic
`truncSqTerm`, standard Gaussian tail bounds, and the exponential-tail, expectation, and variance
bounds of Liu–Gao–Samworth (2021), *Minimax rates in sparse, high-dimensional change point
detection*, Ann. Statist. 49(2), 1081–1112, Lemmas 5, 6, and 7.

## Main declarations

* `Papers.arxiv_2605_09569.nuTau`, `Papers.arxiv_2605_09569.truncSqTerm` — centering
  constant `E[Z ^ 2 | |Z| > τ]` and centered truncated square `(x ^ 2 - nuTau τ) * 1_{|x| > τ}`.
* `Papers.arxiv_2605_09569.measureReal_Ioi_gaussianReal_zero_one_lt`,
  `Papers.arxiv_2605_09569.lt_measureReal_Ioi_gaussianReal_zero_one` — Gaussian tail bounds.
* `Papers.arxiv_2605_09569.tau_sq_add_one_lt_nuTau`,
  `Papers.arxiv_2605_09569.tau_sq_lt_nuTau`,
  `Papers.arxiv_2605_09569.nuTau_lt_tau_sq_add_two`, `Papers.arxiv_2605_09569.nuTau_le` —
  two-sided bounds on `nuTau τ`.
* `Papers.arxiv_2605_09569.hasSubGammaMGF_truncSqTerm`,
  `Papers.arxiv_2605_09569.lgs_lemma5_le`, `Papers.arxiv_2605_09569.lgs_lemma5` —
  sub-gamma MGF bound and null exponential tail inequality.
* `Papers.arxiv_2605_09569.lgs_lemma6_single`, `Papers.arxiv_2605_09569.lgs_lemma6` —
  expectation lower bounds under nonzero mean `3 * τ ≤ |m|`.
* `Papers.arxiv_2605_09569.lgs_lemma7_zero`,
  `Papers.arxiv_2605_09569.lgs_lemma7_single`, `Papers.arxiv_2605_09569.lgs_lemma7`,
  `Papers.arxiv_2605_09569.lgs_lemma7_general` — variance upper bounds.

## Source correspondence

* `arxiv-May182026.tex`: equation `\eqref{eq:betatau}`, test
  statistics `\eqref{eq_trunc_lin}` and `\eqref{eq_trunc_max}`, and applications of
  Liu–Gao–Samworth (2021) Lemmas 5, 6, and 7 in Lemma `\ref{lem:linear-trunc-test}`, Lemma
  `\ref{lem:max-trunc-test}`, Lemma `\ref{lem_ub_ada_linear}`, and Lemma `\ref{lem_ub_ada_max}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_09569

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Definitions, measurability, and integrability -/

/-- Conditional second moment `E[Z ^ 2 | |Z| > τ]` of a standard Gaussian random variable. -/
noncomputable def nuTau (τ : ℝ) : ℝ :=
  ∫ x, x ^ 2 ∂(TauCeti.Probability.truncatedNormalMeasure 0 1 {x | τ < |x|})

/-- Definitional unfolding of `nuTau`. -/
lemma nuTau_def (τ : ℝ) :
    nuTau τ = ∫ x, x ^ 2 ∂(TauCeti.Probability.truncatedNormalMeasure 0 1 {x | τ < |x|}) := by
  rw [nuTau]

/-- Centered truncated square term `(x ^ 2 - nuTau τ) * 1_{|x| > τ}`. -/
noncomputable def truncSqTerm (τ x : ℝ) : ℝ :=
  if τ < |x| then x ^ 2 - nuTau τ else 0

/-- Definitional unfolding of `truncSqTerm`. -/
lemma truncSqTerm_def (τ x : ℝ) :
    truncSqTerm τ x = if τ < |x| then x ^ 2 - nuTau τ else 0 := by
  rw [truncSqTerm]

/-- Evaluation of `truncSqTerm` on the truncation region `τ < |x|`. -/
@[simp]
lemma truncSqTerm_of_lt {τ x : ℝ} (h : τ < |x|) : truncSqTerm τ x = x ^ 2 - nuTau τ := by
  rw [truncSqTerm_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Evaluation of `truncSqTerm` off the truncation region (`|x| ≤ τ`). -/
@[simp]
lemma truncSqTerm_of_le {τ x : ℝ} (h : |x| ≤ τ) : truncSqTerm τ x = 0 := by
  rw [truncSqTerm_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- Symmetry of `truncSqTerm` under negation. -/
@[simp]
lemma truncSqTerm_neg (τ x : ℝ) : truncSqTerm τ (-x) = truncSqTerm τ x := by
  simp only [truncSqTerm_def, abs_neg, neg_sq]

/-- Indicator representation of `truncSqTerm`. -/
lemma truncSqTerm_eq_indicator (τ x : ℝ) :
    truncSqTerm τ x = {y : ℝ | τ < |y|}.indicator (fun y ↦ y ^ 2 - nuTau τ) x := by
  classical
  rw [truncSqTerm_def, Set.indicator_apply]; rfl

private lemma measurableSet_abs_gt (τ : ℝ) : MeasurableSet {x : ℝ | τ < |x|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

/-- Measurability of `truncSqTerm τ`. -/
@[fun_prop]
theorem measurable_truncSqTerm (τ : ℝ) : Measurable (truncSqTerm τ) :=
  Measurable.ite (measurableSet_abs_gt τ) (by fun_prop) measurable_const

/-- Strong measurability of `truncSqTerm τ`. -/
theorem stronglyMeasurable_truncSqTerm (τ : ℝ) : StronglyMeasurable (truncSqTerm τ) :=
  (measurable_truncSqTerm τ).stronglyMeasurable

private lemma gaussianReal_zero_one_abs_gt_pos (τ : ℝ) :
    0 < gaussianReal 0 1 {x : ℝ | τ < |x|} := by
  have hsub : Real.toEReal ⁻¹' Set.Ioo (max τ 0 : ℝ) ⊤ ⊆ {x : ℝ | τ < |x|} := fun x hx ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_top,
      and_true] at hx
    exact (le_max_left τ 0).trans_lt (hx.trans_le (le_abs_self x))
  exact (TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero (by simp)).trans_le
    (measure_mono hsub)

private lemma measureReal_gaussianReal_zero_one_abs_gt_pos (τ : ℝ) :
    0 < (gaussianReal 0 1).real {x : ℝ | τ < |x|} :=
  ENNReal.toReal_pos (gaussianReal_zero_one_abs_gt_pos τ).ne' (measure_ne_top _ _)

/-- For every threshold `τ`, the conditioned standard Gaussian law on `{x | τ < |x|}` is a
probability measure. -/
theorem isProbabilityMeasure_truncatedNormalMeasure_abs_gt (τ : ℝ) :
    IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure 0 1 {x | τ < |x|}) :=
  TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure
    (gaussianReal_zero_one_abs_gt_pos τ).ne'

/-- Nonnegativity of `nuTau τ` for every real threshold `τ`. -/
theorem nuTau_nonneg (τ : ℝ) : 0 ≤ nuTau τ := by
  rw [nuTau_def]; exact integral_nonneg fun x ↦ sq_nonneg x

/-- Under `gaussianReal m 1`, `truncSqTerm τ` lies in `L²`. -/
theorem memLp_truncSqTerm_gaussianReal (τ m : ℝ) :
    MemLp (truncSqTerm τ) 2 (gaussianReal m 1) := by
  refine (memLp_two_iff_integrable_sq (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable).2 ?_
  have hdom : Integrable (fun x : ℝ ↦ 2 * x ^ 4 + 2 * (nuTau τ) ^ 2) (gaussianReal m 1) :=
    ((TauCeti.integrable_pow_gaussianReal m 1 4).const_mul 2).add (integrable_const _)
  refine hdom.mono' ((measurable_truncSqTerm τ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rcases lt_or_ge τ |x| with h | h
  · rw [truncSqTerm_of_lt h]; nlinarith [sq_nonneg (x ^ 2 + nuTau τ)]
  · rw [truncSqTerm_of_le h]; have := nuTau_nonneg τ; norm_num; positivity

/-- Under `gaussianReal m 1`, `truncSqTerm τ` is integrable. -/
theorem integrable_truncSqTerm_gaussianReal (τ m : ℝ) :
    Integrable (truncSqTerm τ) (gaussianReal m 1) :=
  (memLp_truncSqTerm_gaussianReal τ m).integrable one_le_two

/-- Under `gaussianReal m 1`, `(truncSqTerm τ) ^ 2` is integrable. -/
theorem integrable_sq_truncSqTerm_gaussianReal (τ m : ℝ) :
    Integrable (fun x ↦ truncSqTerm τ x ^ 2) (gaussianReal m 1) :=
  (memLp_truncSqTerm_gaussianReal τ m).integrable_sq

/-- If `Z ~ N(m, 1)`, then `truncSqTerm τ ∘ Z` lies in `L²(P)`. -/
theorem memLp_truncSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {m : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (τ : ℝ) :
    MemLp (fun ω ↦ truncSqTerm τ (Z ω)) 2 P :=
  hZ.memLp_fun_comp (memLp_truncSqTerm_gaussianReal τ m)

/-- If `Z ~ N(m, 1)`, then `truncSqTerm τ ∘ Z` is `P`-integrable. -/
theorem integrable_truncSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {m : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (τ : ℝ) :
    Integrable (fun ω ↦ truncSqTerm τ (Z ω)) P :=
  hZ.integrable_fun_comp (integrable_truncSqTerm_gaussianReal τ m)

/-- If `Z ~ N(m, 1)`, then `(truncSqTerm τ ∘ Z) ^ 2` is `P`-integrable. -/
theorem integrable_sq_truncSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {m : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (τ : ℝ) :
    Integrable (fun ω ↦ truncSqTerm τ (Z ω) ^ 2) P :=
  (memLp_truncSqTerm hZ τ).integrable_sq

/-! ### 2. Gaussian tail bounds, exact formula, and bounds for `nuTau` -/

private lemma abs_gt_eq_Iio_union_Ioi (τ : ℝ) :
    {x : ℝ | τ < |x|} = Set.Iio (-τ) ∪ Set.Ioi τ := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg]
  tauto

private lemma disjoint_Iio_neg_Ioi {τ : ℝ} (hτ : 0 ≤ τ) :
    Disjoint (Set.Iio (-τ)) (Set.Ioi τ) :=
  Set.disjoint_left.mpr fun x h1 h2 ↦ by rw [Set.mem_Iio] at h1; rw [Set.mem_Ioi] at h2; linarith

private lemma setIntegral_Iio_neg_eq_Ioi_of_even {f : ℝ → ℝ} (hf : Measurable f)
    (heven : ∀ x, f (-x) = f x) (τ : ℝ) :
    ∫ x in Set.Iio (-τ), f x ∂gaussianReal 0 1 = ∫ x in Set.Ioi τ, f x ∂gaussianReal 0 1 := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  conv_lhs => rw [show gaussianReal (0 : ℝ) 1 = (gaussianReal 0 1).map Neg.neg from by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1)).symm]
  rw [integral_map (by fun_prop) (hf.indicator measurableSet_Iio).aestronglyMeasurable]
  congr 1 with x; simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]
  split_ifs <;> simp [heven x]

private lemma setIntegral_gaussianReal_zero_one_eq {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℝ) :
    ∫ x in s, f x ∂gaussianReal 0 1 = ∫ x in s, gaussianPDFReal 0 1 x * f x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← Set.indicator_mul_right]; exact integral_indicator hs

private lemma integral_gaussianReal_zero_one_of_even_vanish {f : ℝ → ℝ} {τ : ℝ}
    (hf : Measurable f) (heven : ∀ x, f (-x) = f x) (hvan : ∀ x, |x| ≤ τ → f x = 0)
    (hint : Integrable f (gaussianReal 0 1)) (hτ : 0 ≤ τ) :
    ∫ x, f x ∂gaussianReal 0 1 = 2 * ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * f x := by
  classical
  have hind : f = {x : ℝ | τ < |x|}.indicator f := by
    ext x; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hx
    · rfl
    · exact hvan x (not_lt.mp hx)
  conv_lhs => rw [hind]
  rw [integral_indicator (measurableSet_abs_gt τ), abs_gt_eq_Iio_union_Ioi,
    setIntegral_union (disjoint_Iio_neg_Ioi hτ) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, setIntegral_Iio_neg_eq_Ioi_of_even hf heven τ, ← two_mul,
    setIntegral_gaussianReal_zero_one_eq measurableSet_Ioi]

private lemma measureReal_Ioi_gaussianReal_zero_one_eq (τ : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi τ) = ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _)]

private lemma measureReal_abs_gt_gaussianReal_zero_one {τ : ℝ} (hτ : 0 ≤ τ) :
    (gaussianReal 0 1).real {x : ℝ | τ < |x|} = 2 * (gaussianReal 0 1).real (Set.Ioi τ) := by
  have hneg : (gaussianReal 0 1).real (Set.Iio (-τ)) = (gaussianReal 0 1).real (Set.Ioi τ) := by
    conv_lhs =>
      rw [measureReal_def, show gaussianReal (0 : ℝ) 1 = (gaussianReal 0 1).map Neg.neg from by
        simpa using (gaussianReal_map_neg (μ := 0) (v := 1)).symm,
        Measure.map_apply measurable_neg measurableSet_Iio,
        show Neg.neg ⁻¹' Set.Iio (-τ) = Set.Ioi τ by ext x; simp]
    rw [measureReal_def]
  rw [abs_gt_eq_Iio_union_Ioi, measureReal_union (disjoint_Iio_neg_Ioi hτ) measurableSet_Ioi,
    hneg, two_mul]

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num))
  have hc : Tendsto (fun _ : ℝ ↦ (√(2 * Real.pi))⁻¹) atTop (𝓝 (√(2 * Real.pi))⁻¹) :=
    tendsto_const_nhds
  rw [show gaussianPDFReal 0 1 = fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) from
    funext TauCeti.Probability.gaussianPDFReal_zero_one]
  have hlim := hc.mul hexp
  rwa [mul_zero] at hlim

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
  have h1 := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at h1
  refine h1.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact (mul_comm _ _).le

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (τ : ℝ) :
    ∫ x in Set.Ioi τ, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 τ := by
  have hderiv : ∀ x ∈ Set.Ici τ,
      HasDerivAt (fun y ↦ -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg using 1; simp
  have hlim : Tendsto (fun y ↦ -gaussianPDFReal 0 1 y) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal_zero_one.integrableOn hlim
  linarith

private lemma setIntegral_Ioi_pos_of_Ioc_le {f : ℝ → ℝ} {τ a b c : ℝ} (hc : 0 < c)
    (hab : a ≤ b) (hba : b - a = 1) (hsub : Set.Ioc a b ⊆ Set.Ioi τ)
    (hint : IntegrableOn f (Set.Ioi τ)) (hnonneg : ∀ x ∈ Set.Ioi τ, 0 ≤ f x)
    (hIoc : ∀ x ∈ Set.Ioc a b, c ≤ f x) : 0 < ∫ x in Set.Ioi τ, f x := by
  have hge : c ≤ ∫ x in Set.Ioc a b, f x := by
    rw [show c = c * volume.real (Set.Ioc a b) by
      rw [Real.volume_real_Ioc_of_le hab, hba, mul_one]]
    exact setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
      hIoc (hint.mono_set hsub)
  exact hc.trans_le (hge.trans (setIntegral_mono_set hint
    ((ae_restrict_mem measurableSet_Ioi).mono hnonneg) hsub.eventuallySubset))

/-- Strict standard Gaussian upper tail bound: for `τ > 0`, `P(Z > τ) < φ(τ) / τ`. -/
theorem measureReal_Ioi_gaussianReal_zero_one_lt {τ : ℝ} (hτ : 0 < τ) :
    (gaussianReal 0 1).real (Set.Ioi τ) < gaussianPDFReal 0 1 τ / τ := by
  have hint1 := integrable_mul_gaussianPDFReal_zero_one.integrableOn (s := Set.Ioi τ)
  have hint2 := (integrable_gaussianPDFReal 0 1).integrableOn (s := Set.Ioi τ) |>.const_mul τ
  have hint_diff : IntegrableOn (fun x ↦ (x - τ) * gaussianPDFReal 0 1 x) (Set.Ioi τ) :=
    (hint1.sub hint2).congr_fun (fun x _ ↦ by dsimp; ring) measurableSet_Ioi
  have hsub : Set.Ioc (τ + 1) (τ + 2) ⊆ Set.Ioi τ := fun x hx ↦ by
    rw [Set.mem_Ioc] at hx; rw [Set.mem_Ioi]; linarith
  have hpos : 0 < ∫ x in Set.Ioi τ, (x - τ) * gaussianPDFReal 0 1 x :=
    setIntegral_Ioi_pos_of_Ioc_le (a := τ + 1) (b := τ + 2) (c := gaussianPDFReal 0 1 (τ + 2))
      (gaussianPDFReal_pos 0 1 (τ + 2) one_ne_zero) (by linarith) (by ring) hsub hint_diff
      (fun x hx ↦ mul_nonneg (sub_nonneg.mpr hx.out.le) (gaussianPDFReal_nonneg 0 1 x))
      fun x hx ↦ by
        rw [Set.mem_Ioc] at hx
        have h2 := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
          (Set.mem_Ici.mpr (by linarith [hx.1, hτ])) (Set.mem_Ici.mpr (by linarith [hτ])) hx.2
        nlinarith [hx.1, gaussianPDFReal_nonneg 0 1 (τ + 2)]
  have heq : ∫ x in Set.Ioi τ, (x - τ) * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 τ - τ * (gaussianReal 0 1).real (Set.Ioi τ) := by
    simp_rw [sub_mul]; rw [integral_sub hint1 hint2, integral_Ioi_mul_gaussianPDFReal_zero_one,
      integral_const_mul, measureReal_Ioi_gaussianReal_zero_one_eq]
  rw [lt_div_iff₀ hτ, mul_comm]; linarith

/-- Standard Gaussian upper tail bound: for `τ > 0`, `P(Z > τ) ≤ φ(τ) / τ`. -/
theorem measureReal_Ioi_gaussianReal_zero_one_le {τ : ℝ} (hτ : 0 < τ) :
    (gaussianReal 0 1).real (Set.Ioi τ) ≤ gaussianPDFReal 0 1 τ / τ :=
  (measureReal_Ioi_gaussianReal_zero_one_lt hτ).le

/-- Strict Mills-ratio standard Gaussian lower tail bound: for `τ > 0`,
`(τ / (τ ^ 2 + 1)) * φ(τ) < P(Z > τ)`. -/
theorem lt_measureReal_Ioi_gaussianReal_zero_one {τ : ℝ} (hτ : 0 < τ) :
    τ / (τ ^ 2 + 1) * gaussianPDFReal 0 1 τ < (gaussianReal 0 1).real (Set.Ioi τ) := by
  let g : ℝ → ℝ := fun x ↦ x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x
  let g' : ℝ → ℝ := fun x ↦ -((x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2) *
    gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Set.Ici τ, HasDerivAt g (g' x) x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const 1).congr_deriv (by ring)
    have h1 := (hasDerivAt_id' x).div hd (by positivity : 0 < x ^ 2 + 1).ne'
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    convert h1.mul h2 using 1; dsimp [g']; field_simp; ring
  have hint_g' : IntegrableOn g' (Set.Ioi τ) := by
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    have hden : 0 < (x ^ 2 + 1) ^ 2 := by positivity
    have hbd : |((x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
      constructor <;> nlinarith [sq_nonneg x]
    dsimp [g']; rw [abs_mul, abs_neg, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    simpa using mul_le_mul_of_nonneg_right hbd (gaussianPDFReal_nonneg 0 1 x)
  have hlim : Tendsto g atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) tendsto_gaussianPDFReal_zero_one_atTop
    have hbd : |x / (x ^ 2 + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + 1), div_le_one (by positivity)]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    dsimp [g]; rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    simpa using mul_le_mul_of_nonneg_right hbd (gaussianPDFReal_nonneg 0 1 x)
  have hdiff_eq : ∀ x : ℝ, g' x + gaussianPDFReal 0 1 x =
      2 / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x := fun x ↦ by dsimp [g']; field_simp; ring
  have hint_pos : 0 < ∫ x in Set.Ioi τ, (g' x + gaussianPDFReal 0 1 x) :=
    setIntegral_Ioi_pos_of_Ioc_le (a := τ) (b := τ + 1)
      (c := 2 / ((τ + 1) ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 (τ + 1))
      (by positivity [gaussianPDFReal_pos 0 1 (τ + 1) one_ne_zero]) (by linarith) (by ring)
      Set.Ioc_subset_Ioi_self (hint_g'.add (integrable_gaussianPDFReal 0 1).integrableOn)
      (fun x _ ↦ by rw [hdiff_eq]; positivity [gaussianPDFReal_nonneg 0 1 x])
      fun x hx ↦ by
        rw [Set.mem_Ioc] at hx; rw [hdiff_eq]
        have h1 : 2 / ((τ + 1) ^ 2 + 1) ^ 2 ≤ 2 / (x ^ 2 + 1) ^ 2 := by
          have hx0 : 0 ≤ x := by linarith [hx.1, hτ]
          gcongr; exact hx.2
        exact mul_le_mul h1 (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
          (Set.mem_Ici.mpr (by linarith [hx.1, hτ])) (Set.mem_Ici.mpr (by linarith [hτ])) hx.2)
          (gaussianPDFReal_nonneg 0 1 _) (by positivity)
  rw [integral_add hint_g' (integrable_gaussianPDFReal 0 1).integrableOn,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g' hlim, zero_sub,
    ← measureReal_Ioi_gaussianReal_zero_one_eq] at hint_pos
  dsimp [g] at hint_pos; linarith

/-- Mills-ratio standard Gaussian lower tail bound: for `τ > 0`,
`(τ / (τ ^ 2 + 1)) * φ(τ) ≤ P(Z > τ)`. -/
theorem le_measureReal_Ioi_gaussianReal_zero_one {τ : ℝ} (hτ : 0 < τ) :
    τ / (τ ^ 2 + 1) * gaussianPDFReal 0 1 τ ≤ (gaussianReal 0 1).real (Set.Ioi τ) :=
  (lt_measureReal_Ioi_gaussianReal_zero_one hτ).le

private lemma integral_Ioi_sq_gaussianPDFReal_zero_one (τ : ℝ) :
    ∫ x in Set.Ioi τ, x ^ 2 * gaussianPDFReal 0 1 x =
      (gaussianReal 0 1).real (Set.Ioi τ) + τ * gaussianPDFReal 0 1 τ := by
  have hderiv : ∀ x ∈ Set.Ici τ,
      HasDerivAt (fun y ↦ -y * gaussianPDFReal 0 1 y)
        ((x ^ 2 - 1) * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    convert ((hasDerivAt_id' x).neg).mul h2 using 1; simp; ring
  have hint_sq : IntegrableOn (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 x) (Set.Ioi τ) := by
    have h2 := TauCeti.integrable_pow_gaussianReal 0 1 2
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h2
    simpa only [smul_eq_mul, mul_comm] using h2.integrableOn
  have hint : IntegrableOn (fun x ↦ (x ^ 2 - 1) * gaussianPDFReal 0 1 x) (Set.Ioi τ) :=
    (hint_sq.sub (integrable_gaussianPDFReal 0 1).integrableOn).congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hlim : Tendsto (fun y ↦ -y * gaussianPDFReal 0 1 y) atTop (𝓝 0) := by
    have h0 := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact
    simpa [neg_zero] using h0.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp_rw [sub_mul, one_mul] at hftc
  rw [integral_sub hint_sq (integrable_gaussianPDFReal 0 1).integrableOn,
    ← measureReal_Ioi_gaussianReal_zero_one_eq] at hftc
  linarith

private lemma measureReal_abs_gt_mul_nuTau (τ : ℝ) :
    (gaussianReal 0 1).real {x | τ < |x|} * nuTau τ =
      ∫ x in {x : ℝ | τ < |x|}, x ^ 2 ∂gaussianReal 0 1 := by
  rw [nuTau_def, TauCeti.Probability.truncatedNormalMeasure_def, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  exact mul_inv_cancel_left₀ (measureReal_gaussianReal_zero_one_abs_gt_pos τ).ne' _

/-- Exact identity for `nuTau τ` when `0 ≤ τ`: `nuTau τ = 1 + τ * φ(τ) / P(Z > τ)`. -/
theorem nuTau_eq {τ : ℝ} (hτ : 0 ≤ τ) :
    nuTau τ = 1 + τ * gaussianPDFReal 0 1 τ / (gaussianReal 0 1).real (Set.Ioi τ) := by
  have hint_sq := TauCeti.integrable_pow_gaussianReal 0 1 2
  have h_num : ∫ x in {x : ℝ | τ < |x|}, x ^ 2 ∂gaussianReal 0 1 =
      2 * ((gaussianReal 0 1).real (Set.Ioi τ) + τ * gaussianPDFReal 0 1 τ) := by
    rw [abs_gt_eq_Iio_union_Ioi, setIntegral_union (disjoint_Iio_neg_Ioi hτ) measurableSet_Ioi
        hint_sq.integrableOn hint_sq.integrableOn,
      setIntegral_Iio_neg_eq_Ioi_of_even (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
        (fun _ ↦ neg_sq _) τ, ← two_mul, setIntegral_gaussianReal_zero_one_eq measurableSet_Ioi,
      show ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * x ^ 2 =
          ∫ x in Set.Ioi τ, x ^ 2 * gaussianPDFReal 0 1 x from by congr 1 with x; ring,
      integral_Ioi_sq_gaussianPDFReal_zero_one τ]
  have hpos_Ioi : 0 < (gaussianReal 0 1).real (Set.Ioi τ) := by
    have hm := measureReal_gaussianReal_zero_one_abs_gt_pos τ
    rw [measureReal_abs_gt_gaussianReal_zero_one hτ] at hm; linarith
  have hcond : nuTau τ =
      (∫ x in {x : ℝ | τ < |x|}, x ^ 2 ∂gaussianReal 0 1) /
        (gaussianReal 0 1).real {x | τ < |x|} := by
    rw [eq_div_iff (measureReal_gaussianReal_zero_one_abs_gt_pos τ).ne', mul_comm,
      measureReal_abs_gt_mul_nuTau]
  rw [hcond, h_num, measureReal_abs_gt_gaussianReal_zero_one hτ]; field_simp [hpos_Ioi.ne']

/-- For every `τ : ℝ`, `1 ≤ nuTau τ`. -/
theorem one_le_nuTau (τ : ℝ) : 1 ≤ nuTau τ := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [nuTau_eq hτ]
    have h1 : 0 ≤ τ * gaussianPDFReal 0 1 τ := mul_nonneg hτ (gaussianPDFReal_nonneg 0 1 τ)
    linarith [div_nonneg h1 (measureReal_nonneg (μ := gaussianReal 0 1) (s := Set.Ioi τ))]
  · have huniv : {x : ℝ | τ < |x|} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hτ.trans_le (abs_nonneg x)
    rw [nuTau_def, huniv, TauCeti.Probability.truncatedNormalMeasure_univ,
      TauCeti.Probability.integral_sq_gaussianReal]; norm_num

/-- Strict lower bound `τ ^ 2 + 1 < nuTau τ` for `0 < τ`. -/
theorem tau_sq_add_one_lt_nuTau {τ : ℝ} (hτ : 0 < τ) : τ ^ 2 + 1 < nuTau τ := by
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioi τ) := by
    have hm := measureReal_gaussianReal_zero_one_abs_gt_pos τ
    rw [measureReal_abs_gt_gaussianReal_zero_one hτ.le] at hm; linarith
  have htail := measureReal_Ioi_gaussianReal_zero_one_lt hτ
  have hlt : τ < gaussianPDFReal 0 1 τ / (gaussianReal 0 1).real (Set.Ioi τ) :=
    (lt_div_iff₀ hpos).2 (by rwa [lt_div_iff₀ hτ, mul_comm] at htail)
  rw [nuTau_eq hτ.le, mul_div_assoc]; nlinarith

/-- Strict lower bound `τ ^ 2 < nuTau τ` for `0 ≤ τ`. -/
theorem tau_sq_lt_nuTau {τ : ℝ} (hτ : 0 ≤ τ) : τ ^ 2 < nuTau τ := by
  rcases hτ.eq_or_lt with rfl | hpos
  · linarith [one_le_nuTau 0]
  · linarith [tau_sq_add_one_lt_nuTau hpos]

/-- Strict upper bound `nuTau τ < τ ^ 2 + 2` for `0 ≤ τ`. -/
theorem nuTau_lt_tau_sq_add_two {τ : ℝ} (hτ : 0 ≤ τ) : nuTau τ < τ ^ 2 + 2 := by
  rcases hτ.eq_or_lt with rfl | hpos
  · rw [nuTau_eq le_rfl]; norm_num
  have htail := lt_measureReal_Ioi_gaussianReal_zero_one hpos
  have hpos_tail : 0 < (gaussianReal 0 1).real (Set.Ioi τ) := by
    have hm := measureReal_gaussianReal_zero_one_abs_gt_pos τ
    rw [measureReal_abs_gt_gaussianReal_zero_one hpos.le] at hm; linarith
  have hlt : τ * gaussianPDFReal 0 1 τ / (gaussianReal 0 1).real (Set.Ioi τ) < τ ^ 2 + 1 := by
    rw [div_lt_iff₀ hpos_tail]
    have hmul := mul_lt_mul_of_pos_left htail (by positivity : 0 < τ ^ 2 + 1)
    have hid : (τ ^ 2 + 1) * (τ / (τ ^ 2 + 1) * gaussianPDFReal 0 1 τ) =
        τ * gaussianPDFReal 0 1 τ := by field_simp
    linarith
  rw [nuTau_eq hpos.le]; linarith

/-- Upper bound `nuTau τ ≤ τ ^ 2 + 3` for `1 ≤ τ`. -/
theorem nuTau_le {τ : ℝ} (hτ : 1 ≤ τ) : nuTau τ ≤ τ ^ 2 + 3 := by
  linarith [nuTau_lt_tau_sq_add_two (zero_le_one.trans hτ)]

/-- Centered expectation property: `E[truncSqTerm τ Z] = 0` under `Z ~ N(0, 1)`. -/
theorem integral_truncSqTerm_gaussianReal_zero (τ : ℝ) :
    ∫ x, truncSqTerm τ x ∂gaussianReal 0 1 = 0 := by
  have hint_sq := (TauCeti.integrable_pow_gaussianReal 0 1 2).integrableOn (s := {x | τ < |x|})
  have hint_c :=
    (integrable_const (μ := gaussianReal 0 1) (nuTau τ)).integrableOn (s := {x | τ < |x|})
  calc ∫ x, truncSqTerm τ x ∂gaussianReal 0 1
      = ∫ x, {y : ℝ | τ < |y|}.indicator (fun y ↦ y ^ 2 - nuTau τ) x ∂gaussianReal 0 1 := by
          simp_rw [truncSqTerm_eq_indicator]
    _ = ∫ x in {x : ℝ | τ < |x|}, (x ^ 2 - nuTau τ) ∂gaussianReal 0 1 :=
          integral_indicator (measurableSet_abs_gt τ)
    _ = (∫ x in {x : ℝ | τ < |x|}, x ^ 2 ∂gaussianReal 0 1) -
          (gaussianReal 0 1).real {x : ℝ | τ < |x|} * nuTau τ := by
          rw [integral_sub hint_sq hint_c, setIntegral_const, smul_eq_mul, mul_comm]
    _ = 0 := by rw [measureReal_abs_gt_mul_nuTau, sub_self]

/-- Centered expectation property for any random variable `Z ~ N(0, 1)`. -/
theorem integral_truncSqTerm_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) (τ : ℝ) :
    ∫ ω, truncSqTerm τ (Z ω) ∂P = 0 := by
  change P[(truncSqTerm τ) ∘ Z] = 0
  rw [hZ.integral_comp (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable,
    integral_truncSqTerm_gaussianReal_zero]

/-! ### 3. Sub-Gamma MGF and null exponential tail (Liu–Gao–Samworth Lemma 5) -/

private lemma exp_sub_one_sub_le_sq_div_two_mul_exp {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - 1 - y ≤ y ^ 2 / 2 * Real.exp y := by
  have hs : HasSum (fun n : ℕ ↦ y ^ n / Nat.factorial n) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have hs2 : HasSum (fun n : ℕ ↦ y ^ (n + 2) / Nat.factorial (n + 2)) (Real.exp y - 1 - y) := by
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hs
  refine hasSum_le (fun n ↦ ?_) hs2 (hs.mul_left (y ^ 2 / 2))
  have hfac : (2 * Nat.factorial n : ℝ) ≤ Nat.factorial (n + 2) := by
    have hnat : 2 * Nat.factorial n ≤ Nat.factorial (n + 2) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact_mod_cast hnat
  rw [pow_add, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc y ^ n * y ^ 2 * (2 * Nat.factorial n) = y ^ 2 * y ^ n * (2 * Nat.factorial n) := by ring
    _ ≤ y ^ 2 * y ^ n * Nat.factorial (n + 2) := by gcongr

private lemma integral_Ioi_mul_add_sq_exp {a c τ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hτ : 0 ≤ τ) :
    IntegrableOn
        (fun x : ℝ ↦ x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
        (Set.Ioi τ) ∧
      ∫ x in Set.Ioi τ, x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) =
        a / (2 * c) + 1 / c ^ 3 := by
  let F : ℝ → ℝ := fun x ↦
    -(a / (2 * c) + (x ^ 2 - τ ^ 2) ^ 2 / (2 * c) + (x ^ 2 - τ ^ 2) / c ^ 2 + 1 / c ^ 3) *
      Real.exp (-c * (x ^ 2 - τ ^ 2))
  have hderiv : ∀ x ∈ Set.Ici τ,
      HasDerivAt F (x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) x := by
    intro x _
    have hu : HasDerivAt (fun y : ℝ ↦ y ^ 2 - τ ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).sub_const (τ ^ 2)).congr_deriv (by ring)
    have hp : HasDerivAt
        (fun y : ℝ ↦ -(a / (2 * c) + (y ^ 2 - τ ^ 2) ^ 2 / (2 * c) +
          (y ^ 2 - τ ^ 2) / c ^ 2 + 1 / c ^ 3))
        (-((2 * (x ^ 2 - τ ^ 2) * (2 * x)) / (2 * c) + (2 * x) / c ^ 2)) x := by
      convert (((((hu.pow 2).div_const (2 * c)).const_add
        (a / (2 * c))).add (hu.div_const (c ^ 2))).add_const (1 / c ^ 3)).neg using 1
      simp [pow_one]
    convert hp.mul ((hu.const_mul (-c)).exp) using 1; field_simp; ring
  have hnonneg : ∀ x ∈ Set.Ioi τ,
      0 ≤ x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := fun x hx ↦ by
    have hx0 : 0 ≤ x := hτ.trans hx.out.le; positivity
  have hcu : Tendsto (fun x : ℝ ↦ c * (x ^ 2 - τ ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add
      (tendsto_const_nhds (x := -(τ ^ 2)))).const_mul_atTop hc
  have hlim0 : Tendsto (fun x : ℝ ↦ Real.exp (-c * (x ^ 2 - τ ^ 2))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcu).congr fun x ↦ by simp [neg_mul]
  have hlim1 : Tendsto (fun x : ℝ ↦ (x ^ 2 - τ ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcu).const_mul c⁻¹
    rw [mul_zero] at h
    exact h.congr fun x ↦ by simp only [Function.comp_apply, pow_one, neg_mul]; field_simp
  have hlim2 : Tendsto (fun x : ℝ ↦ (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (-c * (x ^ 2 - τ ^ 2)))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hcu).const_mul (c ^ 2)⁻¹
    rw [mul_zero] at h
    exact h.congr fun x ↦ by simp only [Function.comp_apply, neg_mul]; field_simp
  have hlimF : Tendsto F atTop (𝓝 0) := by
    have hsum := (((hlim0.const_mul (-(a / (2 * c) + 1 / c ^ 3))).sub
      (hlim2.const_mul (1 / (2 * c)))).sub (hlim1.const_mul (1 / c ^ 2)))
    simpa only [sub_zero, mul_zero] using hsum.congr fun x ↦ by dsimp [F]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlimF, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlimF, zero_sub]
  dsimp [F]; simp [sub_self]

private lemma integral_Ioi_add_sq_exp_le {a c τ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hτ : 1 ≤ τ) :
    IntegrableOn (fun x : ℝ ↦ (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
        (Set.Ioi τ) ∧
      ∫ x in Set.Ioi τ, (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) ≤
        a / (2 * c) + 1 / c ^ 3 := by
  obtain ⟨hint, heq⟩ := integral_Ioi_mul_add_sq_exp ha hc (zero_le_one.trans hτ)
  have hpt : ∀ x ∈ Set.Ioi τ,
      (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) ≤
        x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := fun x hx ↦ by
    have hx1 : 1 ≤ x := hτ.trans hx.out.le
    calc (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))
        = 1 * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := by ring
      _ ≤ x * (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := by gcongr
  have hint' : IntegrableOn
      (fun x : ℝ ↦ (a + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) (Set.Ioi τ) :=
    hint.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x hx)
  exact ⟨hint', heq ▸ setIntegral_mono_on hint' hint measurableSet_Ioi hpt⟩

private lemma inv_sqrt_two_pi_le_half : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have hsqrt : (2 : ℝ) < √(2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt.le

private lemma truncSqTerm_mgf_rem_le {τ t x : ℝ} (hτ : 1 ≤ τ) (ht : 0 ≤ t) (hx : τ < x) :
    Real.exp (t * truncSqTerm τ x) - 1 - t * truncSqTerm τ x ≤
      2 * t ^ 2 + (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) := by
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  rw [truncSqTerm_of_lt (hx.trans_le (le_abs_self x))]
  rcases le_or_gt (x ^ 2) (nuTau τ) with hle | hgt
  · have hexp := Real.exp_le_one_add_add_sq_div_two_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hle))
    have hdiff : (x ^ 2 - nuTau τ) ^ 2 ≤ 4 := by
      have : τ ^ 2 < x ^ 2 := by nlinarith
      have h1 : 0 ≤ nuTau τ - x ^ 2 := sub_nonneg.mpr hle
      have h2 : nuTau τ - x ^ 2 ≤ 2 := by linarith [nuTau_lt_tau_sq_add_two hτ0]
      nlinarith
    have hsq : (t * (x ^ 2 - nuTau τ)) ^ 2 / 2 ≤ 2 * t ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg t]
    have : 0 ≤ (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) := by positivity
    linarith
  · have h1 : x ^ 2 - nuTau τ ≤ x ^ 2 - τ ^ 2 := by linarith [tau_sq_lt_nuTau hτ0]
    have h2 : 0 ≤ x ^ 2 - nuTau τ := sub_nonneg.mpr hgt.le
    have hpow : (t * (x ^ 2 - nuTau τ)) ^ 2 / 2 ≤ (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 := by
      rw [mul_pow, mul_div_right_comm]; gcongr
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 ht)
    calc Real.exp (t * (x ^ 2 - nuTau τ)) - 1 - t * (x ^ 2 - nuTau τ)
        ≤ (t * (x ^ 2 - nuTau τ)) ^ 2 / 2 * Real.exp (t * (x ^ 2 - nuTau τ)) :=
          exp_sub_one_sub_le_sq_div_two_mul_exp (mul_nonneg ht h2)
      _ ≤ (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) :=
          mul_le_mul hpow hexp_le (Real.exp_nonneg _) (by positivity)
      _ ≤ 2 * t ^ 2 + (t ^ 2 / 2) * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)) := by
          linarith [sq_nonneg t]

/-- **Sub-gamma MGF bound** for `truncSqTerm τ` under `gaussianReal 0 1`: for `1 ≤ τ`,
`truncSqTerm τ` has a right-tail sub-gamma MGF with `v = 40 * exp (-τ ^ 2 / 2)` and `c = 9`. -/
theorem hasSubGammaMGF_truncSqTerm {τ : ℝ} (hτ : 1 ≤ τ) :
    HasSubGammaMGF (truncSqTerm τ) ⟨40 * Real.exp (-τ ^ 2 / 2), by positivity⟩ 9
      (gaussianReal 0 1) := by
  have hint_exp : ∀ t : ℝ, 0 ≤ t → (9 : ℝ) * t < 1 →
      Integrable (fun x ↦ Real.exp (t * truncSqTerm τ x)) (gaussianReal 0 1) := by
    intro t ht h9t
    have hsq_mem : t ∈ integrableExpSet (fun x : ℝ ↦ 1 * x ^ 2) (gaussianReal 0 1) := by
      rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]; linarith
    have hnu : 0 ≤ nuTau τ := nuTau_nonneg τ
    refine hsq_mem.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    rcases lt_or_ge τ |x| with h | h
    · rw [truncSqTerm_of_lt h]; dsimp only; nlinarith
    · rw [truncSqTerm_of_le h, mul_zero]; dsimp only; positivity
  refine hasSubGammaMGF_iff.mpr ⟨hint_exp, fun t ht h9t ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have h9t' : (9 : ℝ) * t < 1 := by simpa only [NNReal.coe_ofNat] using h9t
  have h1_2t : 0 < (1 - 2 * t) / 2 := by linarith
  let R : ℝ → ℝ := fun x ↦ Real.exp (t * truncSqTerm τ x) - 1 - t * truncSqTerm τ x
  have hint1 : Integrable (fun x ↦ Real.exp (t * truncSqTerm τ x) - 1) (gaussianReal 0 1) :=
    (hint_exp t ht h9t).sub (integrable_const 1)
  have hR_int : Integrable R (gaussianReal 0 1) :=
    hint1.sub ((integrable_truncSqTerm_gaussianReal τ 0).const_mul t)
  have hmgf_sub : mgf (truncSqTerm τ) (gaussianReal 0 1) t - 1 = ∫ x, R x ∂gaussianReal 0 1 := by
    rw [mgf, integral_sub (f := fun x ↦ Real.exp (t * truncSqTerm τ x) - 1)
        (g := fun x ↦ t * truncSqTerm τ x) hint1
        ((integrable_truncSqTerm_gaussianReal τ 0).const_mul t),
      integral_sub (f := fun x ↦ Real.exp (t * truncSqTerm τ x)) (g := fun _ : ℝ ↦ (1 : ℝ))
        (hint_exp t ht h9t) (integrable_const 1),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      integral_const_mul, integral_truncSqTerm_gaussianReal_zero, mul_zero, sub_zero]
  have hR_split : ∫ x, R x ∂gaussianReal 0 1 =
      2 * ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * R x :=
    integral_gaussianReal_zero_one_of_even_vanish (by fun_prop) (fun x ↦ by simp [R])
      (fun x hx ↦ by simp [R, truncSqTerm_of_le hx]) hR_int (zero_le_one.trans hτ)
  let c : ℝ := (1 - 2 * t) / 2
  let M : ℝ → ℝ := fun x ↦ 2 * t ^ 2 * gaussianPDFReal 0 1 x +
    (t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
      ((0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
  obtain ⟨hM_int2, hM_bd2⟩ := integral_Ioi_add_sq_exp_le le_rfl h1_2t hτ
  have hM_int : IntegrableOn M (Set.Ioi τ) :=
    ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _).add (hM_int2.const_mul _)
  have hpt : ∀ x ∈ Set.Ioi τ, gaussianPDFReal 0 1 x * R x ≤ M x := fun x hx ↦ by
    refine (mul_le_mul_of_nonneg_left (truncSqTerm_mgf_rem_le hτ ht hx.out)
      (gaussianPDFReal_nonneg 0 1 x)).trans_eq ?_
    have hexp_eq : gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - τ ^ 2)) =
        (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]
      congr 2; dsimp [c]; ring
    dsimp [M]
    calc gaussianPDFReal 0 1 x *
          (2 * t ^ 2 + t ^ 2 / 2 * (x ^ 2 - τ ^ 2) ^ 2 * Real.exp (t * (x ^ 2 - τ ^ 2)))
        = 2 * t ^ 2 * gaussianPDFReal 0 1 x + t ^ 2 / 2 * (x ^ 2 - τ ^ 2) ^ 2 *
            (gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - τ ^ 2))) := by ring
      _ = _ := by rw [hexp_eq]; ring
  have hR_int_Ioi : IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * R x) (Set.Ioi τ) := by
    have h1 := hR_int
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h1
    exact h1.integrableOn
  have hmono2 : 2 * ∫ x in Set.Ioi τ, gaussianPDFReal 0 1 x * R x ≤
      2 * (2 * t ^ 2 * (gaussianReal 0 1).real (Set.Ioi τ) +
        (t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
          ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) := by
    refine mul_le_mul_of_nonneg_left
      ((setIntegral_mono_on hR_int_Ioi hM_int measurableSet_Ioi hpt).trans_eq ?_) zero_le_two
    dsimp [M]
    rw [integral_add ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
      (hM_int2.const_mul _), integral_const_mul, integral_const_mul,
      measureReal_Ioi_gaussianReal_zero_one_eq]
  have hterm1 : 2 * (2 * t ^ 2 * (gaussianReal 0 1).real (Set.Ioi τ)) ≤
      2 * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
    have htail := measureReal_Ioi_gaussianReal_zero_one_le (zero_lt_one.trans_le hτ)
    have hpdf : gaussianPDFReal 0 1 τ / τ ≤ 1 / 2 * Real.exp (-τ ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have h2 : (√(2 * Real.pi))⁻¹ * Real.exp (-(τ ^ 2 / 2)) ≤
          1 / 2 * Real.exp (-(τ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_half (Real.exp_nonneg _)
      have h1 : (√(2 * Real.pi))⁻¹ * Real.exp (-(τ ^ 2 / 2)) / τ ≤
          1 / 2 * Real.exp (-(τ ^ 2 / 2)) :=
        (div_le_div_of_nonneg_left (by positivity) zero_lt_one hτ).trans (by rwa [div_one])
      simpa [neg_div] using h1
    nlinarith [sq_nonneg t]
  have hterm2 : 2 * ((t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
      ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) ≤
      9 * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
    have hc_lo : (7 / 18 : ℝ) < c := by dsimp [c]; linarith
    have hc_pow : 1 / c ^ 3 ≤ (18 / 7 : ℝ) ^ 3 := by
      rw [one_div]
      exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hc_lo.le 3)).trans_eq
        (by norm_num)
    have hbd_val : ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)) ≤
        (18 / 7 : ℝ) ^ 3 := by linarith [hM_bd2, show (0 : ℝ) / (2 * c) = 0 from zero_div _]
    have hconst_bd : (√(2 * Real.pi))⁻¹ * (18 / 7 : ℝ) ^ 3 ≤ 9 := by
      nlinarith [inv_sqrt_two_pi_le_half]
    calc 2 * ((t ^ 2 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2) *
          ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2)))
        = t ^ 2 * Real.exp (-τ ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ *
            ∫ x in Set.Ioi τ, (0 + (x ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c * (x ^ 2 - τ ^ 2))) := by
          ring
      _ ≤ t ^ 2 * Real.exp (-τ ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * (18 / 7 : ℝ) ^ 3) := by gcongr
      _ ≤ t ^ 2 * Real.exp (-τ ^ 2 / 2) * 9 := by gcongr
      _ = 9 * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by ring
  have h11 : mgf (truncSqTerm τ) (gaussianReal 0 1) t - 1 ≤ 11 * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by
    rw [hmgf_sub, hR_split]; linarith
  have hden : 0 < 1 - (9 : ℝ) * t := by linarith
  have hle_sg : 11 * Real.exp (-τ ^ 2 / 2) * t ^ 2 ≤
      40 * Real.exp (-τ ^ 2 / 2) * t ^ 2 / (2 * (1 - 9 * t)) := by
    rw [le_div_iff₀ (by positivity)]
    have hcoef : 11 * (2 * (1 - 9 * t)) ≤ 40 := by linarith
    calc 11 * Real.exp (-τ ^ 2 / 2) * t ^ 2 * (2 * (1 - 9 * t))
        = (11 * (2 * (1 - 9 * t))) * (Real.exp (-τ ^ 2 / 2) * t ^ 2) := by ring
      _ ≤ 40 * (Real.exp (-τ ^ 2 / 2) * t ^ 2) := by gcongr
      _ = 40 * Real.exp (-τ ^ 2 / 2) * t ^ 2 := by ring
  have hsg := Real.add_one_le_exp (40 * Real.exp (-τ ^ 2 / 2) * t ^ 2 / (2 * (1 - 9 * t)))
  change mgf (truncSqTerm τ) (gaussianReal 0 1) t ≤
    Real.exp (40 * Real.exp (-τ ^ 2 / 2) * t ^ 2 / (2 * (1 - 9 * t)))
  linarith

/-- Sub-gamma MGF bound for `truncSqTerm τ ∘ Z` when `Z ~ N(0, 1)` and `1 ≤ τ`. -/
theorem hasSubGammaMGF_truncSqTerm_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {τ : ℝ} (hτ : 1 ≤ τ) :
    HasSubGammaMGF (fun ω ↦ truncSqTerm τ (Z ω))
      ⟨40 * Real.exp (-τ ^ 2 / 2), by positivity⟩ 9 P :=
  HasSubGammaMGF.of_map (X := truncSqTerm τ) hZ.aemeasurable
    (by rw [hZ.map_eq]; exact hasSubGammaMGF_truncSqTerm hτ)

/-- **Liu–Gao–Samworth Lemma 5 (weak tail form)**: for independent standard Gaussian variables
`Z_1, …, Z_d`, threshold `τ ≥ 1`, and `u ≥ 0`,
`P(9 * (√(d * exp(-τ^2/2) * u) + u) ≤ ∑ j, truncSqTerm τ (Z j)) ≤ exp (-u)`. -/
theorem lgs_lemma5_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Fin d → Ω → ℝ} (h_indep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P) {τ u : ℝ} (hτ : 1 ≤ τ) (hu : 0 ≤ u) :
    P.real {ω | 9 * (√((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤
        ∑ j, truncSqTerm τ (Z j ω)} ≤
      Real.exp (-u) := by
  let _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [CharP.cast_eq_zero, zero_mul, Real.sqrt_zero, zero_add, Finset.univ_eq_empty,
      Finset.sum_empty]
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp
    · have hempty : {ω : Ω | 9 * u ≤ 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; linarith
      rw [hempty, measureReal_empty]; exact (Real.exp_pos (-u)).le
  · have hindep_t := h_indep.comp (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
    set v0 : ℝ≥0 := ⟨40 * Real.exp (-τ ^ 2 / 2), by positivity⟩
    have hsum := HasSubGammaMGF.sum_of_iIndepFun hindep_t (v := fun _ ↦ v0) (c := fun _ ↦ 9)
      (s := Finset.univ) fun j _ ↦ hasSubGammaMGF_truncSqTerm_of_hasLaw (hZ j) hτ
    have hsup : (Finset.univ : Finset (Fin d)).sup (fun _ ↦ (9 : ℝ≥0)) = 9 :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin d ↦ (9 : ℝ≥0)) (Finset.mem_univ ⟨0, hd⟩))
    have hc_pos : (0 : ℝ≥0) < (Finset.univ : Finset (Fin d)).sup (fun _ ↦ (9 : ℝ≥0)) := by
      rw [hsup]; norm_num
    have hsub : {ω | 9 * (√((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤
          ∑ j, truncSqTerm τ (Z j ω)} ⊆
        {ω | √(2 * ((∑ _j : Fin d, v0 : ℝ≥0) : ℝ) * u) +
          (((Finset.univ : Finset (Fin d)).sup (fun _ ↦ (9 : ℝ≥0)) : ℝ≥0) : ℝ) * u ≤
            ∑ j, truncSqTerm τ (Z j ω)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsqrt : √(2 * ((∑ _j : Fin d, v0 : ℝ≥0) : ℝ) * u) ≤
          9 * √((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) := by
        have h9 : (9 : ℝ) = √81 := by
          rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hv_sum : ((∑ _j : Fin d, v0 : ℝ≥0) : ℝ) =
            (d : ℝ) * (40 * Real.exp (-τ ^ 2 / 2)) := by
          rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
        rw [h9, ← Real.sqrt_mul (by norm_num), hv_sum]; refine Real.sqrt_le_sqrt ?_
        calc 2 * ((d : ℝ) * (40 * Real.exp (-τ ^ 2 / 2))) * u
            = 80 * ((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) := by ring
          _ ≤ 81 * ((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) := by gcongr; norm_num
      rw [hsup, NNReal.coe_ofNat]; linarith [hsqrt]
    exact (measureReal_mono hsub).trans (hsum.measureReal_ge_quantile_le (Or.inr hc_pos) hu)

/-- **Liu–Gao–Samworth Lemma 5 (strict tail form)**: for independent standard Gaussian variables
`Z_1, …, Z_d`, threshold `τ ≥ 1`, and `u ≥ 0`,
`P(9 * (√(d * exp(-τ^2/2) * u) + u) < ∑ j, truncSqTerm τ (Z j)) ≤ exp (-u)`. -/
theorem lgs_lemma5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Fin d → Ω → ℝ} (h_indep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P) {τ u : ℝ} (hτ : 1 ≤ τ) (hu : 0 ≤ u) :
    P.real {ω | 9 * (√((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) <
        ∑ j, truncSqTerm τ (Z j ω)} ≤
      Real.exp (-u) := by
  let _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hsub : {ω | 9 * (√((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) <
        ∑ j, truncSqTerm τ (Z j ω)} ⊆
      {ω | 9 * (√((d : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤
        ∑ j, truncSqTerm τ (Z j ω)} := fun _ (h : _ < _) ↦ h.le
  exact (measureReal_mono hsub).trans (lgs_lemma5_le h_indep hZ hτ hu)

/-! ### 4. Expectation lower bound under signal (Liu–Gao–Samworth Lemma 6) -/

/-- Pointwise expectation lower bound `m ^ 2 - τ ^ 2 - 1 ≤ E[truncSqTerm τ Z]` for any
`Z ~ N(m, 1)` and `0 ≤ τ`. -/
theorem sub_tau_sq_sub_one_le_integral_truncSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) {τ : ℝ} (hτ : 0 ≤ τ) :
    m ^ 2 - τ ^ 2 - 1 ≤ ∫ ω, truncSqTerm τ (Z ω) ∂P := by
  have hnu : nuTau τ ≤ τ ^ 2 + 2 := (nuTau_lt_tau_sq_add_two hτ).le
  have hpt : ∀ x : ℝ, x ^ 2 - (τ ^ 2 + 2) ≤ truncSqTerm τ x := fun x ↦ by
    rcases lt_or_ge τ |x| with hx | hx
    · rw [truncSqTerm_of_lt hx]; linarith
    · rw [truncSqTerm_of_le hx]
      have hx2 : x ^ 2 ≤ τ ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      linarith
  have hmono : ∫ x : ℝ, (x ^ 2 - (τ ^ 2 + 2)) ∂gaussianReal m 1 ≤
      ∫ x : ℝ, truncSqTerm τ x ∂gaussianReal m 1 :=
    integral_mono ((TauCeti.integrable_pow_gaussianReal m 1 2).sub (integrable_const _))
      (integrable_truncSqTerm_gaussianReal τ m) hpt
  rw [integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ τ ^ 2 + 2)
      (TauCeti.integrable_pow_gaussianReal m 1 2) (integrable_const _),
    TauCeti.Probability.integral_sq_gaussianReal, integral_const] at hmono
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    NNReal.coe_one] at hmono
  rw [show ∫ ω, truncSqTerm τ (Z ω) ∂P = ∫ x, truncSqTerm τ x ∂gaussianReal m 1 from
    hZ.integral_comp (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable]
  linarith

/-- **Liu–Gao–Samworth Lemma 6 (single coordinate)**: if `Z ~ N(m, 1)` with `1 ≤ τ` and
`3 * τ ≤ |m|`, then `m ^ 2 / 2 ≤ E[truncSqTerm τ Z]`. -/
theorem lgs_lemma6_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ}
    (hZ : HasLaw Z (gaussianReal m 1) P) {τ : ℝ} (hτ : 1 ≤ τ) (hm : 3 * τ ≤ |m|) :
    m ^ 2 / 2 ≤ ∫ ω, truncSqTerm τ (Z ω) ∂P := by
  have hm2 : 9 * τ ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs m]; nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 3 * τ) hm]
  have htau2 : 1 ≤ τ ^ 2 := by nlinarith
  linarith [sub_tau_sq_sub_one_le_integral_truncSqTerm hZ (zero_le_one.trans hτ)]

/-- **Liu–Gao–Samworth Lemma 6 (sum over coordinates)**: for unit-variance Gaussian variables
`Z_j ~ N(m_j, 1)` supported on `S` with `3 * τ ≤ |m_j|` for `j ∈ S` and `τ ≥ 1`,
`(∑ j ∈ S, m j ^ 2) / 2 ≤ E[∑ j, truncSqTerm τ (Z j)]`. -/
theorem lgs_lemma6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {Z : Fin d → Ω → ℝ}
    {m : Fin d → ℝ} (hZ : ∀ j, HasLaw (Z j) (gaussianReal (m j) 1) P) {τ : ℝ} (hτ : 1 ≤ τ)
    (S : Finset (Fin d)) (hm_ge : ∀ j ∈ S, 3 * τ ≤ |m j|) (hm_zero : ∀ j ∉ S, m j = 0) :
    (∑ j ∈ S, m j ^ 2) / 2 ≤ ∫ ω, ∑ j, truncSqTerm τ (Z j ω) ∂P := by
  rw [integral_finsetSum _ fun j _ ↦ integrable_truncSqTerm (hZ j) τ]
  have hterm : ∀ j : Fin d, (if j ∈ S then m j ^ 2 / 2 else 0) ≤
      ∫ ω, truncSqTerm τ (Z j ω) ∂P := fun j ↦ by
    split_ifs with hj
    · exact lgs_lemma6_single (hZ j) hτ (hm_ge j hj)
    · rw [integral_truncSqTerm_zero (by simpa [hm_zero j hj] using hZ j) τ]
  calc (∑ j ∈ S, m j ^ 2) / 2
      = ∑ j ∈ S, m j ^ 2 / 2 := Finset.sum_div _ _ _
    _ = ∑ j : Fin d, if j ∈ S then m j ^ 2 / 2 else 0 := by simp [Finset.sum_ite_mem]
    _ ≤ ∑ j : Fin d, ∫ ω, truncSqTerm τ (Z j ω) ∂P := Finset.sum_le_sum fun j _ ↦ hterm j

/-! ### 5. Variance upper bounds (Liu–Gao–Samworth Lemma 7) -/

private lemma integral_poly4_gaussianReal_zero_one (a b c d e : ℝ) :
    ∫ y : ℝ, (a * y ^ 4 + b * y ^ 3 + c * y ^ 2 + d * y + e) ∂gaussianReal 0 1 =
      3 * a + c + e := by
  have hi (k : ℕ) (r : ℝ) : Integrable (fun y : ℝ ↦ r * y ^ k) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 k).const_mul r
  have h1 := (hi 4 a).add (hi 3 b)
  have h2 := h1.add (hi 2 c)
  have hd : Integrable (fun y : ℝ ↦ d * y) (gaussianReal 0 1) := by
    simpa [pow_one] using hi 1 d
  have h3 := h2.add hd
  have h4 : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have h3m : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have h2m : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [integral_add (f := fun y ↦ a * y ^ 4 + b * y ^ 3 + c * y ^ 2 + d * y) h3 (integrable_const e),
    integral_add (f := fun y ↦ a * y ^ 4 + b * y ^ 3 + c * y ^ 2) h2 hd,
    integral_add (f := fun y ↦ a * y ^ 4 + b * y ^ 3) h1 (hi 2 c),
    integral_add (f := fun y ↦ a * y ^ 4) (hi 4 a) (hi 3 b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    h4, h3m, h2m]
  simp only [integral_id_gaussianReal, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  ring

/-- Exact variance of `x ^ 2` under `gaussianReal m 1`: `Var[x ^ 2] = 4 * m ^ 2 + 2`. -/
theorem variance_sq_gaussianReal (m : ℝ) :
    variance (fun x : ℝ ↦ x ^ 2) (gaussianReal m 1) = 4 * m ^ 2 + 2 := by
  have hmem : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal m 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa [← pow_mul] using TauCeti.integrable_pow_gaussianReal m 1 4
  have hadd : (gaussianReal 0 1).map (fun y ↦ y + m) = gaussianReal m 1 := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := 1) m
  have h4 : ∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal m 1 = m ^ 4 + 6 * m ^ 2 + 3 := by
    rw [← hadd, integral_map (by fun_prop) (by fun_prop),
      show (fun y : ℝ ↦ ((y + m) ^ 2) ^ 2) =
        fun y ↦ 1 * y ^ 4 + (4 * m) * y ^ 3 + (6 * m ^ 2) * y ^ 2 + (4 * m ^ 3) * y + m ^ 4 from
        by ext y; ring,
      integral_poly4_gaussianReal_zero_one]
    ring
  rw [variance_eq_sub hmem,
    show ((fun x : ℝ ↦ x ^ 2) ^ 2 : ℝ → ℝ) = fun x ↦ (x ^ 2) ^ 2 from rfl, h4]
  simp only [TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one]
  ring

private lemma variance_sub_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    variance (fun ω ↦ A ω - B ω) P ≤ 2 * variance A P + 2 * variance B P := by
  have hsqA := hA.sub (memLp_const P[A])
  have hsqB := hB.sub (memLp_const P[B])
  have hmean : P[A - B] = P[A] - P[B] := integral_sub (hA.integrable one_le_two)
    (hB.integrable one_le_two)
  rw [show (fun ω ↦ A ω - B ω) = A - B from rfl, variance_eq_integral (hA.sub hB).aemeasurable,
    variance_eq_integral hA.aemeasurable, variance_eq_integral hB.aemeasurable]
  have hpt : ∀ ω : Ω, ((A - B) ω - P[A - B]) ^ 2 ≤
      2 * (A ω - P[A]) ^ 2 + 2 * (B ω - P[B]) ^ 2 := fun ω ↦ by
    rw [Pi.sub_apply, hmean]; nlinarith [sq_nonneg ((A ω - P[A]) + (B ω - P[B]))]
  calc ∫ ω, ((A - B) ω - P[A - B]) ^ 2 ∂P
      ≤ ∫ ω, (2 * (A ω - P[A]) ^ 2 + 2 * (B ω - P[B]) ^ 2) ∂P :=
        integral_mono (hA.sub hB |>.sub (memLp_const _)).integrable_sq
          ((hsqA.integrable_sq.const_mul 2).add (hsqB.integrable_sq.const_mul 2)) hpt
    _ = 2 * ∫ ω, (A ω - P[A]) ^ 2 ∂P + 2 * ∫ ω, (B ω - P[B]) ^ 2 ∂P := by
        rw [integral_add (f := fun ω ↦ 2 * (A ω - P[A]) ^ 2)
            (g := fun ω ↦ 2 * (B ω - P[B]) ^ 2) (hsqA.integrable_sq.const_mul 2)
            (hsqB.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]

private lemma truncSqTerm_sq_le_add {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    truncSqTerm τ x ^ 2 ≤ 4 + (x ^ 2 - τ ^ 2) ^ 2 := by
  have hnu_lo := tau_sq_lt_nuTau hτ
  have hnu_hi := nuTau_lt_tau_sq_add_two hτ
  rcases lt_or_ge τ |x| with hx | hx
  · rw [truncSqTerm_of_lt hx]
    rcases le_or_gt (x ^ 2) (nuTau τ) with hle | hgt
    · have : τ ^ 2 < x ^ 2 := by nlinarith [sq_abs x]
      have h1 : 0 ≤ nuTau τ - x ^ 2 := sub_nonneg.mpr hle
      have h2 : nuTau τ - x ^ 2 ≤ 2 := by linarith
      nlinarith [sq_nonneg (x ^ 2 - τ ^ 2)]
    · have h1 : 0 ≤ x ^ 2 - nuTau τ := sub_nonneg.mpr hgt.le
      have h2 : x ^ 2 - nuTau τ ≤ x ^ 2 - τ ^ 2 := by linarith
      nlinarith [sq_nonneg (x ^ 2 - nuTau τ)]
  · rw [truncSqTerm_of_le hx]; norm_num; positivity

private lemma integral_truncSqTerm_sq_gaussianReal_le {m τ c1 A : ℝ}
    (hτ : 1 ≤ τ) (hc1 : 0 < c1) (hA : 0 ≤ A)
    (hpdf : ∀ x : ℝ, τ < |x| →
      gaussianPDFReal m 1 x ≤ (√(2 * Real.pi))⁻¹ * A * Real.exp (-c1 * (x ^ 2 - τ ^ 2))) :
    ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 ≤ A * (4 / (2 * c1) + 1 / c1 ^ 3) := by
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  have hint2 := integrable_sq_truncSqTerm_gaussianReal τ m
  have hind : (fun x ↦ truncSqTerm τ x ^ 2) =
      {x : ℝ | τ < |x|}.indicator (fun x ↦ truncSqTerm τ x ^ 2) := by
    classical
    ext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hx
    · rfl
    · simp [truncSqTerm_of_le (not_lt.mp hx)]
  have hpdf_eq (s : Set ℝ) (hs : MeasurableSet s) :
      ∫ x in s, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 =
        ∫ x in s, gaussianPDFReal m 1 x * truncSqTerm τ x ^ 2 := by
    rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, ← Set.indicator_mul_right]; exact integral_indicator hs
  have hsplit : ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 =
      (∫ x in Set.Iio (-τ), gaussianPDFReal m 1 x * truncSqTerm τ x ^ 2) +
        ∫ x in Set.Ioi τ, gaussianPDFReal m 1 x * truncSqTerm τ x ^ 2 := by
    conv_lhs => rw [hind]
    rw [integral_indicator (measurableSet_abs_gt τ), abs_gt_eq_Iio_union_Ioi,
      setIntegral_union (disjoint_Iio_neg_Ioi hτ0) measurableSet_Ioi hint2.integrableOn
        hint2.integrableOn, hpdf_eq _ measurableSet_Iio, hpdf_eq _ measurableSet_Ioi]
  have hneg_eq : ∫ x in Set.Iio (-τ), gaussianPDFReal m 1 x * truncSqTerm τ x ^ 2 =
      ∫ y in Set.Ioi τ, gaussianPDFReal m 1 (-y) * truncSqTerm τ y ^ 2 := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (μ := volume)]
    congr 1 with y; simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]
    split_ifs <;> simp [truncSqTerm_neg]
  obtain ⟨hM_int, hM_bd⟩ := integral_Ioi_add_sq_exp_le (a := 4) (c := c1) (by norm_num) hc1 hτ
  have hhalf_le (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∫ y in Set.Ioi τ, gaussianPDFReal m 1 (s * y) * truncSqTerm τ y ^ 2 ≤
        (√(2 * Real.pi))⁻¹ * A *
          ∫ y in Set.Ioi τ, (4 + (y ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c1 * (y ^ 2 - τ ^ 2)) := by
    have hint_s : IntegrableOn (fun y ↦ gaussianPDFReal m 1 (s * y) * truncSqTerm τ y ^ 2)
        (Set.Ioi τ) := by
      have h1 := hint2
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at h1
      rcases hs with rfl | rfl
      · simpa using h1.integrableOn
      · simpa using (by simpa [truncSqTerm_neg] using h1.comp_neg :
          Integrable (fun y ↦ gaussianPDFReal m 1 (-y) * truncSqTerm τ y ^ 2)).integrableOn
    have hpt : ∀ y ∈ Set.Ioi τ, gaussianPDFReal m 1 (s * y) * truncSqTerm τ y ^ 2 ≤
        (√(2 * Real.pi))⁻¹ * A *
          ((4 + (y ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c1 * (y ^ 2 - τ ^ 2))) := fun y hy ↦ by
      have hy_abs : τ < |s * y| := by
        rw [abs_mul]; rcases hs with rfl | rfl <;> simpa using hy.out.trans_le (le_abs_self y)
      calc gaussianPDFReal m 1 (s * y) * truncSqTerm τ y ^ 2
          ≤ ((√(2 * Real.pi))⁻¹ * A * Real.exp (-c1 * ((s * y) ^ 2 - τ ^ 2))) *
              (4 + (y ^ 2 - τ ^ 2) ^ 2) :=
            mul_le_mul (hpdf (s * y) hy_abs) (truncSqTerm_sq_le_add hτ0 y)
              (sq_nonneg _) (by positivity)
        _ = (√(2 * Real.pi))⁻¹ * A *
              ((4 + (y ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c1 * (y ^ 2 - τ ^ 2))) := by
            rcases hs with rfl | rfl <;> ring_nf
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_s (hM_int.const_mul _) measurableSet_Ioi hpt
  rw [hsplit, hneg_eq]
  have h1 := hhalf_le 1 (Or.inl rfl)
  have h2 := hhalf_le (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at h1 h2
  calc (∫ y in Set.Ioi τ, gaussianPDFReal m 1 (-y) * truncSqTerm τ y ^ 2) +
        ∫ x in Set.Ioi τ, gaussianPDFReal m 1 x * truncSqTerm τ x ^ 2
      ≤ 2 * ((√(2 * Real.pi))⁻¹ * A *
          ∫ y in Set.Ioi τ, (4 + (y ^ 2 - τ ^ 2) ^ 2) * Real.exp (-c1 * (y ^ 2 - τ ^ 2))) := by
        linarith
    _ ≤ 2 * ((1 / 2) * A * (4 / (2 * c1) + 1 / c1 ^ 3)) := by
        gcongr; exact inv_sqrt_two_pi_le_half
    _ = A * (4 / (2 * c1) + 1 / c1 ^ 3) := by ring

/-- **Liu–Gao–Samworth Lemma 7 (zero-mean coordinate, exponential bound)**: if `Z ~ N(0, 1)`
and `1 ≤ τ`, then `Var[truncSqTerm τ Z] ≤ 12 * exp (-τ ^ 2 / 2)`. -/
theorem lgs_lemma7_zero_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {τ : ℝ} (hτ : 1 ≤ τ) :
    variance (fun ω ↦ truncSqTerm τ (Z ω)) P ≤ 12 * Real.exp (-τ ^ 2 / 2) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hvar_eq : variance (fun ω ↦ truncSqTerm τ (Z ω)) P =
      ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal 0 1 := by
    rw [show (fun ω ↦ truncSqTerm τ (Z ω)) = (truncSqTerm τ) ∘ Z from rfl,
      ← variance_map (measurable_truncSqTerm τ).aemeasurable hZ.aemeasurable, hZ.map_eq,
      variance_eq_sub (memLp_truncSqTerm_gaussianReal τ 0), integral_truncSqTerm_gaussianReal_zero]
    simp
  have hbd := integral_truncSqTerm_sq_gaussianReal_le (m := 0) (c1 := 1 / 2)
    (A := Real.exp (-τ ^ 2 / 2)) hτ (by norm_num) (by positivity) fun x _ ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
    refine le_of_eq (congrArg _ (congrArg Real.exp (by ring)))
  rw [show (4 : ℝ) / (2 * (1 / 2)) + 1 / (1 / 2 : ℝ) ^ 3 = 12 by norm_num] at hbd
  rw [hvar_eq]; linarith

/-- **Liu–Gao–Samworth Lemma 7 (zero-mean coordinate)**: if `Z ~ N(0, 1)` and `1 ≤ τ`, then
`Var[truncSqTerm τ Z] ≤ 12 * τ ^ 3 * exp (-τ ^ 2 / 2)`. -/
theorem lgs_lemma7_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {τ : ℝ} (hτ : 1 ≤ τ) :
    variance (fun ω ↦ truncSqTerm τ (Z ω)) P ≤ 12 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by
  have h1 : 1 ≤ τ ^ 3 := one_le_pow₀ hτ
  calc variance (fun ω ↦ truncSqTerm τ (Z ω)) P
      ≤ 12 * Real.exp (-τ ^ 2 / 2) := lgs_lemma7_zero_exp hZ hτ
    _ ≤ 12 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by nlinarith [Real.exp_pos (-τ ^ 2 / 2)]

private lemma variance_truncSqTerm_le_add (m : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    variance (truncSqTerm τ) (gaussianReal m 1) ≤ 16 * m ^ 2 + 20 := by
  let A : ℝ → ℝ := fun x ↦ max (x ^ 2 - τ ^ 2) 0
  let B : ℝ → ℝ := fun x ↦ (nuTau τ - τ ^ 2) * (if τ < |x| then 1 else 0)
  have hsplit : truncSqTerm τ = fun x ↦ A x - B x := by
    ext x
    rcases lt_or_ge τ |x| with hx | hx
    · have hx2 : 0 ≤ x ^ 2 - τ ^ 2 := by nlinarith [sq_abs x, hτ]
      rw [truncSqTerm_of_lt hx]; dsimp [A, B]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn, max_eq_left hx2, mul_one]; ring
    · have hx2 : x ^ 2 - τ ^ 2 ≤ 0 := sub_nonpos.mpr
        (by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
      rw [truncSqTerm_of_le hx]; dsimp [A, B]
      rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hx), max_eq_right hx2,
        mul_zero, sub_zero]
  have hA_meas : Measurable A := by fun_prop
  have hB_meas : Measurable B :=
    measurable_const.mul (Measurable.ite (measurableSet_abs_gt τ) measurable_const measurable_const)
  have hA_mem : MemLp A 2 (gaussianReal m 1) := by
    rw [memLp_two_iff_integrable_sq hA_meas.aestronglyMeasurable]
    refine ((TauCeti.integrable_pow_gaussianReal m 1 4).add (integrable_const (τ ^ 4))).mono'
      (hA_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp [A]
    rcases le_or_gt (x ^ 2 - τ ^ 2) 0 with h | h
    · rw [max_eq_right h]; norm_num; positivity
    · rw [max_eq_left h.le]; nlinarith [sq_nonneg (x ^ 2), sq_nonneg τ]
  have hB_bd : ∀ x : ℝ, |B x| ≤ 2 := fun x ↦ by
    dsimp [B]
    have hnu1 : 0 ≤ nuTau τ - τ ^ 2 := sub_nonneg.mpr (tau_sq_lt_nuTau hτ).le
    have hnu2 : nuTau τ - τ ^ 2 ≤ 2 := by linarith [nuTau_lt_tau_sq_add_two hτ]
    split_ifs
    · rw [mul_one, abs_of_nonneg hnu1]; exact hnu2
    · simp
  have hB_mem : MemLp B 2 (gaussianReal m 1) :=
    MemLp.of_bound hB_meas.aestronglyMeasurable 2
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB_bd x)
  have hvar_AB := variance_sub_le_two_mul hA_mem hB_mem
  have hvar_B : variance B (gaussianReal m 1) ≤ 4 := by
    refine (variance_le_expectation_sq hB_meas.aestronglyMeasurable).trans ?_
    calc ∫ x, B x ^ 2 ∂gaussianReal m 1 ≤ ∫ _ : ℝ, (4 : ℝ) ∂gaussianReal m 1 :=
          integral_mono hB_mem.integrable_sq (integrable_const _) fun x ↦ by
            rw [← sq_abs (B x)]; exact (pow_le_pow_left₀ (abs_nonneg _) (hB_bd x) 2).trans_eq
              (by norm_num)
      _ = 4 := by simp
  have hvar_A : variance A (gaussianReal m 1) ≤ 8 * m ^ 2 + 6 := by
    rw [← variance_sub_const hA_meas.aestronglyMeasurable (A m)]
    refine (variance_le_expectation_sq (hA_mem.sub (memLp_const _)).aestronglyMeasurable).trans ?_
    have hsub_map : (gaussianReal m 1).map (fun x ↦ x - m) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_sub_const (μ := m) (v := 1) m
    have hint_dom : Integrable (fun x : ℝ ↦ 8 * m ^ 2 * (x - m) ^ 2 + 2 * (x - m) ^ 4)
        (gaussianReal m 1) := by
      have h2 := (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (8 * m ^ 2)
      have h4 := (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 2
      have hint0 : Integrable (fun y : ℝ ↦ 8 * m ^ 2 * y ^ 2 + 2 * y ^ 4) (gaussianReal 0 1) :=
        h2.add h4
      rwa [← hsub_map, integrable_map_measure (by fun_prop) (by fun_prop)] at hint0
    have hpt : ∀ x : ℝ, (A x - A m) ^ 2 ≤ 8 * m ^ 2 * (x - m) ^ 2 + 2 * (x - m) ^ 4 :=
      fun x ↦ by
        have h1 : |A x - A m| ≤ |(x ^ 2 - τ ^ 2) - (m ^ 2 - τ ^ 2)| := by
          dsimp [A]; exact abs_max_sub_max_le_abs _ _ 0
        have h2 : |(x ^ 2 - τ ^ 2) - (m ^ 2 - τ ^ 2)| = |x - m| * |x + m| := by
          rw [show (x ^ 2 - τ ^ 2) - (m ^ 2 - τ ^ 2) = (x - m) * (x + m) by ring, abs_mul]
        have h3 : |x + m| ≤ |x - m| + 2 * |m| := by
          rw [show x + m = (x - m) + 2 * m by ring]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        have h4 : |A x - A m| ≤ 2 * |m| * |x - m| + (x - m) ^ 2 :=
          calc |A x - A m| ≤ |x - m| * (|x - m| + 2 * |m|) :=
                h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
            _ = 2 * |m| * |x - m| + (x - m) ^ 2 := by rw [mul_add]; nlinarith [sq_abs (x - m)]
        have h5 : (A x - A m) ^ 2 ≤ (2 * |m| * |x - m| + (x - m) ^ 2) ^ 2 := by
          rw [← sq_abs (A x - A m)]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        nlinarith [sq_nonneg (2 * |m| * |x - m| - (x - m) ^ 2), sq_abs m, sq_abs (x - m)]
    calc ∫ x, (A x - A m) ^ 2 ∂gaussianReal m 1
        ≤ ∫ x, (8 * m ^ 2 * (x - m) ^ 2 + 2 * (x - m) ^ 4) ∂gaussianReal m 1 :=
          integral_mono (hA_mem.sub (memLp_const _)).integrable_sq hint_dom hpt
      _ = ∫ y : ℝ, (2 * y ^ 4 + 0 * y ^ 3 + (8 * m ^ 2) * y ^ 2 + 0 * y + 0)
            ∂gaussianReal 0 1 := by
          rw [← hsub_map, integral_map (by fun_prop) (by fun_prop)]
          congr 1 with y; ring
      _ = 8 * m ^ 2 + 6 := by rw [integral_poly4_gaussianReal_zero_one]; ring
  rw [hsplit]; linarith

/-- **Liu–Gao–Samworth Lemma 7 (signal coordinate, `3 * τ ≤ |m|`)**: if `Z ~ N(m, 1)` with
`1 ≤ τ` and `3 * τ ≤ |m|`, then `Var[truncSqTerm τ Z] ≤ 36 * m ^ 2`. -/
theorem lgs_lemma7_single_of_le_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {m : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) {τ : ℝ} (hτ : 1 ≤ τ) (hm : 3 * τ ≤ |m|) :
    variance (fun ω ↦ truncSqTerm τ (Z ω)) P ≤ 36 * m ^ 2 := by
  have hm1 : 1 ≤ |m| := by linarith
  have hm_sq : 1 ≤ m ^ 2 := by nlinarith [sq_abs m]
  rw [show (fun ω ↦ truncSqTerm τ (Z ω)) = (truncSqTerm τ) ∘ Z from rfl,
    ← variance_map (measurable_truncSqTerm τ).aemeasurable hZ.aemeasurable, hZ.map_eq]
  linarith [variance_truncSqTerm_le_add m (zero_le_one.trans hτ)]

/-- **Liu–Gao–Samworth Lemma 7 (general single coordinate)**: for any `m : ℝ`, `τ ≥ 1`, and
`Z ~ N(m, 1)`, `Var[truncSqTerm τ Z] ≤ 4224 * (m ^ 2 + τ ^ 3 * exp (-τ ^ 2 / 2))`. -/
theorem lgs_lemma7_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {m : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) {τ : ℝ} (hτ : 1 ≤ τ) :
    variance (fun ω ↦ truncSqTerm τ (Z ω)) P ≤
      4224 * (m ^ 2 + τ ^ 3 * Real.exp (-τ ^ 2 / 2)) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hvar_map : variance (fun ω ↦ truncSqTerm τ (Z ω)) P =
      variance (truncSqTerm τ) (gaussianReal m 1) := by
    rw [show (fun ω ↦ truncSqTerm τ (Z ω)) = (truncSqTerm τ) ∘ Z from rfl,
      ← variance_map (measurable_truncSqTerm τ).aemeasurable hZ.aemeasurable, hZ.map_eq]
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ
  have hvar_le_sq : variance (truncSqTerm τ) (gaussianReal m 1) ≤
      ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 :=
    variance_le_expectation_sq (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable
  rcases le_or_gt 1 |m| with hm1 | hm1
  · have hm_sq : 1 ≤ m ^ 2 := by nlinarith [sq_abs m]
    have hexp_nn : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by positivity
    rw [hvar_map]; nlinarith [variance_truncSqTerm_le_add m hτ0]
  · rcases lt_or_ge τ 2 with hτ2 | hτ2
    · have hexp2 : Real.exp (τ ^ 2 / 2) ≤ 8 := by
        have h1 : τ ^ 2 / 2 ≤ 2 := by nlinarith
        have he : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
        calc Real.exp (τ ^ 2 / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr h1
          _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          _ ≤ 2.8 * 2.8 := mul_le_mul he.le he.le (Real.exp_pos _).le (by norm_num)
          _ ≤ 8 := by norm_num
      have h20 : 20 ≤ 160 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by
        have htau3 : 1 ≤ τ ^ 3 := one_le_pow₀ hτ
        have h8 : 1 ≤ 8 * Real.exp (-τ ^ 2 / 2) := by
          rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; linarith
        nlinarith [Real.exp_pos (-τ ^ 2 / 2)]
      rw [hvar_map]; nlinarith [variance_truncSqTerm_le_add m hτ0, sq_nonneg m]
    · rcases le_or_gt |m| (1 / τ) with hm_small | hm_med
      · have hbd := integral_truncSqTerm_sq_gaussianReal_le (m := m) (c1 := 3 / 8)
            (A := Real.exp 1 * Real.exp (-τ ^ 2 / 2)) hτ (by norm_num) (by positivity)
            fun x hx ↦ by
          rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc, mul_assoc, ← Real.exp_add,
            ← Real.exp_add]
          gcongr
          have hxm : -((x - m) ^ 2) / (2 * 1) ≤ -x ^ 2 / 2 + |m| * |x| := by
            have := le_abs_self (m * x); rw [abs_mul] at this; nlinarith [sq_nonneg m]
          have hmt : |m| * |x| ≤ |x| / τ := by
            rw [div_eq_mul_inv, mul_comm |x|]
            exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hm_small) (abs_nonneg x)
          have hxt : |x| / τ ≤ 1 + (x ^ 2 - τ ^ 2) / 8 := by
            rw [div_le_iff₀ (by linarith)]
            have hfac : 0 ≤ (|x| - τ) * (τ * |x| + τ ^ 2 - 8) :=
              mul_nonneg (sub_nonneg.mpr hx.le) (by nlinarith)
            rw [← sq_abs x]; linarith
          linarith
        have htau3 : 1 ≤ τ ^ 3 := one_le_pow₀ hτ
        have hexp_1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hnum : Real.exp 1 * Real.exp (-τ ^ 2 / 2) *
            (4 / (2 * (3 / 8)) + 1 / (3 / 8 : ℝ) ^ 3) ≤ 75 * Real.exp (-τ ^ 2 / 2) := by
          rw [show (4 : ℝ) / (2 * (3 / 8)) + 1 / (3 / 8 : ℝ) ^ 3 = 656 / 27 by norm_num]
          calc Real.exp 1 * Real.exp (-τ ^ 2 / 2) * (656 / 27)
              ≤ 3 * Real.exp (-τ ^ 2 / 2) * (656 / 27) := by gcongr
            _ ≤ 75 * Real.exp (-τ ^ 2 / 2) := by nlinarith [Real.exp_pos (-τ ^ 2 / 2)]
        rw [hvar_map]; nlinarith [hvar_le_sq, hbd, hnum, Real.exp_pos (-τ ^ 2 / 2), sq_nonneg m]
      · have hbd := integral_truncSqTerm_sq_gaussianReal_le (m := m) (c1 := 1 / 8)
            (A := Real.exp (-τ ^ 2 / 8)) hτ (by norm_num) (by positivity) fun x hx ↦ by
          rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
          gcongr
          have hxm : |x| / 2 ≤ |x - m| := by have := abs_sub_abs_le_abs_sub x m; linarith
          have hsq : x ^ 2 / 4 ≤ (x - m) ^ 2 := by
            rw [← sq_abs (x - m)]; nlinarith [sq_abs x, abs_nonneg x]
          linarith
        have htau2_exp : Real.exp (-τ ^ 2 / 8) ≤ 8 * m ^ 2 := by
          have hlin : τ ^ 2 / 8 ≤ Real.exp (τ ^ 2 / 8) := by
            linarith [Real.add_one_le_exp (τ ^ 2 / 8)]
          have hexp_inv : Real.exp (-τ ^ 2 / 8) ≤ 8 * (1 / τ ^ 2) := by
            rw [neg_div, Real.exp_neg, show 8 * (1 / τ ^ 2) = 8 / τ ^ 2 by ring,
              le_div_iff₀ (by positivity)]
            calc (Real.exp (τ ^ 2 / 8))⁻¹ * τ ^ 2
                = 8 * (τ ^ 2 / 8) * (Real.exp (τ ^ 2 / 8))⁻¹ := by ring
              _ ≤ 8 * Real.exp (τ ^ 2 / 8) * (Real.exp (τ ^ 2 / 8))⁻¹ := by gcongr
              _ = 8 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
          have hm_inv : 1 / τ ^ 2 ≤ m ^ 2 := by
            rw [← sq_abs m, one_div] at *
            nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ τ⁻¹) hm_med.le, inv_pow τ 2]
          linarith
        rw [show (4 : ℝ) / (2 * (1 / 8)) + 1 / (1 / 8 : ℝ) ^ 3 = 528 by norm_num] at hbd
        have hexp_nn : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by positivity
        rw [hvar_map]; nlinarith [hvar_le_sq, hbd, htau2_exp]

private lemma variance_sum_truncSqTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Fin d → Ω → ℝ} {m : Fin d → ℝ} (h_indep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal (m j) 1) P) (τ : ℝ) :
    variance (fun ω ↦ ∑ j, truncSqTerm τ (Z j ω)) P =
      ∑ j : Fin d, variance (fun ω ↦ truncSqTerm τ (Z j ω)) P := by
  have heq : (fun ω ↦ ∑ j, truncSqTerm τ (Z j ω)) = ∑ j, fun ω ↦ truncSqTerm τ (Z j ω) := by
    ext ω; simp [Finset.sum_apply]
  have hindep_t := h_indep.comp (fun _ ↦ truncSqTerm τ) (fun _ ↦ measurable_truncSqTerm τ)
  rw [heq]
  exact IndepFun.variance_sum (fun j _ ↦ memLp_truncSqTerm (hZ j) τ)
    fun _ _ _ _ hij ↦ hindep_t.indepFun hij

private lemma variance_compl_truncSqTerm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Fin d → Ω → ℝ} {m : Fin d → ℝ}
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal (m j) 1) P) {τ : ℝ} (hτ : 1 ≤ τ)
    (S : Finset (Fin d)) (hm_zero : ∀ j ∉ S, m j = 0) :
    ∑ j ∈ Sᶜ, variance (fun ω ↦ truncSqTerm τ (Z j ω)) P ≤
      12 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * ((d : ℝ) - S.card) := by
  have hcard : ((Sᶜ).card : ℝ) = (d : ℝ) - S.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ S)]
  calc ∑ j ∈ Sᶜ, variance (fun ω ↦ truncSqTerm τ (Z j ω)) P
      ≤ ∑ _j ∈ Sᶜ, 12 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j ∉ S := by simpa using hj
        exact lgs_lemma7_zero (by simpa [hm_zero j hj'] using hZ j) hτ
    _ = 12 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * ((d : ℝ) - S.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]

/-- **Liu–Gao–Samworth Lemma 7 (sum over coordinates, `3 * τ ≤ |m_j|` on support)**: for
independent `Z_j ~ N(m_j, 1)` supported on `S` with `3 * τ ≤ |m_j|` for `j ∈ S` and `τ ≥ 1`,
`Var[∑ j, truncSqTerm τ (Z j)] ≤ 36 * ∑ j ∈ S, m j ^ 2 + 36 * τ ^ 3 * exp (-τ ^ 2 / 2) * (d - |S|)`.
-/
theorem lgs_lemma7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {Z : Fin d → Ω → ℝ}
    {m : Fin d → ℝ} (h_indep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal (m j) 1) P) {τ : ℝ} (hτ : 1 ≤ τ)
    (S : Finset (Fin d)) (hm_ge : ∀ j ∈ S, 3 * τ ≤ |m j|) (hm_zero : ∀ j ∉ S, m j = 0) :
    variance (fun ω ↦ ∑ j, truncSqTerm τ (Z j ω)) P ≤
      36 * (∑ j ∈ S, m j ^ 2) + 36 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * ((d : ℝ) - S.card) := by
  rw [variance_sum_truncSqTerm h_indep hZ τ, ← Finset.sum_add_sum_compl S]
  have hS : ∑ j ∈ S, variance (fun ω ↦ truncSqTerm τ (Z j ω)) P ≤ 36 * ∑ j ∈ S, m j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ lgs_lemma7_single_of_le_abs (hZ j) hτ (hm_ge j hj)
  have hSc := variance_compl_truncSqTerm_le hZ hτ S hm_zero
  have hnn : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) * ((d : ℝ) - S.card) := by
    have : (S.card : ℝ) ≤ d := by exact_mod_cast (by simpa using Finset.card_le_univ S)
    positivity [zero_le_one.trans hτ]
  nlinarith

/-- **Liu–Gao–Samworth Lemma 7 (general sum over coordinates)**: for independent `Z_j ~ N(m_j, 1)`
supported on `S` and `τ ≥ 1`, without restriction on the nonzero means `m_j` (`j ∈ S`),
`Var[∑ j, truncSqTerm τ (Z j)] ≤ 4224 * ∑ j ∈ S, m j ^ 2 + 4224 * τ ^ 3 * exp (-τ ^ 2 / 2) * d`. -/
theorem lgs_lemma7_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Fin d → Ω → ℝ} {m : Fin d → ℝ} (h_indep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal (m j) 1) P) {τ : ℝ} (hτ : 1 ≤ τ)
    (S : Finset (Fin d)) (hm_zero : ∀ j ∉ S, m j = 0) :
    variance (fun ω ↦ ∑ j, truncSqTerm τ (Z j ω)) P ≤
      4224 * (∑ j ∈ S, m j ^ 2) + 4224 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d : ℝ) := by
  rw [variance_sum_truncSqTerm h_indep hZ τ, ← Finset.sum_add_sum_compl S]
  have hS : ∑ j ∈ S, variance (fun ω ↦ truncSqTerm τ (Z j ω)) P ≤
      4224 * (∑ j ∈ S, m j ^ 2) + 4224 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (S.card : ℝ) := by
    calc ∑ j ∈ S, variance (fun ω ↦ truncSqTerm τ (Z j ω)) P
        ≤ ∑ j ∈ S, 4224 * (m j ^ 2 + τ ^ 3 * Real.exp (-τ ^ 2 / 2)) :=
          Finset.sum_le_sum fun j _ ↦ lgs_lemma7_single (hZ j) hτ
      _ = 4224 * (∑ j ∈ S, m j ^ 2) + 4224 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (S.card : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]; ring
  have hSc := variance_compl_truncSqTerm_le hZ hτ S hm_zero
  have hnn : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) * ((d : ℝ) - S.card) := by
    have : (S.card : ℝ) ≤ d := by exact_mod_cast (by simpa using Finset.card_le_univ S)
    positivity [zero_le_one.trans hτ]
  nlinarith

/-! ### 6. Sub-threshold moment bounds (`16 * |m| ≤ τ`) -/

/-- When `Z ~ N(m, 1)` with `1 ≤ τ` and `16 * |m| ≤ τ`, the second moment of `truncSqTerm τ Z`
is bounded by `72 * exp (-7 * τ ^ 2 / 16)`. -/
theorem integral_truncSqTerm_sq_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m τ : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (hτ : 1 ≤ τ)
    (hm : 16 * |m| ≤ τ) :
    ∫ ω, truncSqTerm τ (Z ω) ^ 2 ∂P ≤ 72 * Real.exp (-7 * τ ^ 2 / 16) := by
  have heq : ∫ ω, truncSqTerm τ (Z ω) ^ 2 ∂P = ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 :=
    hZ.integral_comp ((stronglyMeasurable_truncSqTerm τ).pow 2).aestronglyMeasurable
  have hbd := integral_truncSqTerm_sq_gaussianReal_le (m := m) (c1 := 1 / 4)
      (A := Real.exp (-7 * τ ^ 2 / 16)) hτ (by norm_num) (by positivity) fun x hx ↦ by
    rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    gcongr
    have hxm : -((x - m) ^ 2) / (2 * 1) ≤ -x ^ 2 / 2 + |m| * |x| := by
      have := le_abs_self (m * x); rw [abs_mul] at this; nlinarith [sq_nonneg m]
    have hmx : |m| * |x| ≤ x ^ 2 / 16 := by
      have h1 : |m| ≤ |x| / 16 := by linarith [hx.le]
      calc |m| * |x| ≤ (|x| / 16) * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
        _ = x ^ 2 / 16 := by rw [div_mul_eq_mul_div, ← sq, sq_abs]
    have hxt : τ ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (by linarith) hx.le 2
    linarith
  rw [show (4 : ℝ) / (2 * (1 / 4)) + 1 / (1 / 4 : ℝ) ^ 3 = 72 by norm_num] at hbd
  linarith

/-- When `Z ~ N(m, 1)` with `1 ≤ τ` and `16 * |m| ≤ τ`, `Var[truncSqTerm τ Z] ≤
72 * exp (-7 * τ ^ 2 / 16)`. -/
theorem variance_truncSqTerm_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m τ : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (hτ : 1 ≤ τ)
    (hm : 16 * |m| ≤ τ) :
    variance (fun ω ↦ truncSqTerm τ (Z ω)) P ≤ 72 * Real.exp (-7 * τ ^ 2 / 16) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  exact (variance_le_expectation_sq (memLp_truncSqTerm hZ τ).aestronglyMeasurable).trans
    (integral_truncSqTerm_sq_le_of_abs_le hZ hτ hm)

/-- When `Z ~ N(m, 1)` with `1 ≤ τ` and `16 * |m| ≤ τ`, `E[truncSqTerm τ Z] ≤
74 * exp (-7 * τ ^ 2 / 16)`. -/
theorem integral_truncSqTerm_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m τ : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (hτ : 1 ≤ τ)
    (hm : 16 * |m| ≤ τ) :
    ∫ ω, truncSqTerm τ (Z ω) ∂P ≤ 74 * Real.exp (-7 * τ ^ 2 / 16) := by
  have heq : ∫ ω, truncSqTerm τ (Z ω) ∂P = ∫ x, truncSqTerm τ x ∂gaussianReal m 1 :=
    hZ.integral_comp (stronglyMeasurable_truncSqTerm τ).aestronglyMeasurable
  have hind_int : Integrable ({x : ℝ | τ < |x|}.indicator (1 : ℝ → ℝ)) (gaussianReal m 1) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_abs_gt τ)
  have hpt : ∀ x : ℝ, truncSqTerm τ x ≤
      {y : ℝ | τ < |y|}.indicator (1 : ℝ → ℝ) x + truncSqTerm τ x ^ 2 := fun x ↦ by
    classical
    rcases lt_or_ge τ |x| with hx | hx
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; nlinarith [sq_nonneg (truncSqTerm τ x - 1 / 2)]
    · rw [Set.indicator_of_notMem (not_lt.mpr hx), truncSqTerm_of_le hx]; norm_num
  have hmono : ∫ x, truncSqTerm τ x ∂gaussianReal m 1 ≤
      (gaussianReal m 1).real {x : ℝ | τ < |x|} + ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 :=
    (integral_mono (integrable_truncSqTerm_gaussianReal τ m)
      (hind_int.add (integrable_sq_truncSqTerm_gaussianReal τ m)) hpt).trans_eq <| by
        change ∫ x, {x : ℝ | τ < |x|}.indicator (1 : ℝ → ℝ) x + truncSqTerm τ x ^ 2
          ∂gaussianReal m 1 = _
        rw [integral_add hind_int (integrable_sq_truncSqTerm_gaussianReal τ m),
          integral_indicator_one (measurableSet_abs_gt τ)]
  let t : ℝ := 15 * τ / 16
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hsub : {x : ℝ | τ < |x|} ⊆ (fun x : ℝ ↦ x - m) ⁻¹' {y : ℝ | t < |y|} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hx ⊢
    have := abs_sub_abs_le_abs_sub x m; dsimp [t]; linarith
  have hmap : (gaussianReal m 1).map (fun x : ℝ ↦ x - m) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_sub_const (μ := m) (v := 1) m
  have hprob : (gaussianReal m 1).real {x : ℝ | τ < |x|} ≤ 2 * Real.exp (-7 * τ ^ 2 / 16) := by
    have h1 : (gaussianReal m 1).real {x : ℝ | τ < |x|} ≤
        (gaussianReal 0 1).real {y : ℝ | t < |y|} := by
      refine (measureReal_mono hsub).trans_eq ?_
      rw [← map_measureReal_apply (by fun_prop) (measurableSet_abs_gt t), hmap]
    rw [measureReal_abs_gt_gaussianReal_zero_one ht_pos.le] at h1
    have h2 := measureReal_Ioi_gaussianReal_zero_one_le ht_pos
    have hpdf : gaussianPDFReal 0 1 t / t ≤ Real.exp (-7 * τ ^ 2 / 16) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hcoef : (√(2 * Real.pi))⁻¹ / t ≤ 1 := by
        rw [div_le_one ht_pos]
        exact inv_sqrt_two_pi_le_half.trans (by dsimp [t]; linarith)
      have hexp : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-7 * τ ^ 2 / 16) := by
        rw [Real.exp_le_exp]; dsimp [t]; nlinarith
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) / t
          = ((√(2 * Real.pi))⁻¹ / t) * Real.exp (-(t ^ 2 / 2)) := by ring
        _ ≤ 1 * Real.exp (-7 * τ ^ 2 / 16) :=
            mul_le_mul hcoef hexp (Real.exp_nonneg _) zero_le_one
        _ = Real.exp (-7 * τ ^ 2 / 16) := one_mul _
    linarith
  have heq2 : ∫ ω, truncSqTerm τ (Z ω) ^ 2 ∂P = ∫ x, truncSqTerm τ x ^ 2 ∂gaussianReal m 1 :=
    hZ.integral_comp ((stronglyMeasurable_truncSqTerm τ).pow 2).aestronglyMeasurable
  have hsq := integral_truncSqTerm_sq_le_of_abs_le hZ hτ hm
  linarith

end Papers.arxiv_2605_09569
