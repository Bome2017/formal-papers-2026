module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Kimura, Youhei Akimoto, "Beyond
   IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces", arXiv:2606.17523,
   https://arxiv.org/abs/2606.17523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Truncated Gaussian Moments and Pairwise Covariance Bounds

This module develops the probabilistic inequalities, standard normal quantile parameters, and
multivariate truncated Gaussian moment asymptotics used in the convergence analysis of
Information-Geometric Optimization (IGO) on quadratic objectives under standard Lean axioms.

First, for an arbitrary probability space and measurable objective `f`, we establish the exact
product-measure expectation of `|I(x) - I(y)|` for sublevel indicators `I = 1_{f ≤ κ}`, the
improved Chebyshev covariance upper bound on `E[I(x) f(x)]`, and the fourth-moment lower bound
`2 √(μ₂³ / (μ₄ + 3 μ₂²)) ≤ E[|f(x) - f(y)|]` for independent copies.

Second, we define the standard normal density `stdNormalPdf`, cumulative distribution function
`stdNormalCdf`, `q`-quantile `alphaQuantile`, inverse Mills score `lambdaScore`, critical learning
rate `tauCrit`, and asymptotic trace-expansion coefficient `betaCoeff`, proving `0 < tauCrit q < 1`
for `q ∈ (0, 1 / 2)` and positivity of `betaCoeff q τ` on `(0, tauCrit q)`.

Third, on `EuclideanSpace ℝ ι` equipped with `ProbabilityTheory.stdGaussian`, we compute the exact
mass, first moment, and second-moment outer-product matrix of a half-space truncation event
`{z | ⟪e, z⟫ ≤ α_q}` for any unit vector `e`, and prove that quadratically perturbed truncation
regions `{z | ⟪e_t, z⟫ + ⟪z, K_t z⟫ ≤ α_t}` of fixed probability `q` with `‖K_t‖ → 0` have
thresholds converging to `alphaQuantile q`, indicator symmetric-difference mass converging to `0`,
and truncated first and second moments converging to their half-space counterparts.

## Main declarations

* `Papers.arxiv_2606_17523.integral_abs_indicator_sub_eq`
* `Papers.arxiv_2606_17523.integral_indicator_mul_le_sub_quarter`
* `Papers.arxiv_2606_17523.two_mul_sqrt_le_integral_abs_sub`
* `Papers.arxiv_2606_17523.stdNormalPdf`, `Papers.arxiv_2606_17523.stdNormalCdf`
* `Papers.arxiv_2606_17523.alphaQuantile`, `Papers.arxiv_2606_17523.lambdaScore`
* `Papers.arxiv_2606_17523.tauCrit`, `Papers.arxiv_2606_17523.betaCoeff`
* `Papers.arxiv_2606_17523.tauCrit_pos`, `Papers.arxiv_2606_17523.tauCrit_lt_one`,
  `Papers.arxiv_2606_17523.betaCoeff_pos`
* `Papers.arxiv_2606_17523.halfSpaceEvent`, `Papers.arxiv_2606_17523.perturbedHalfSpace`
* `Papers.arxiv_2606_17523.measureReal_halfSpaceEvent`,
  `Papers.arxiv_2606_17523.integral_halfSpaceEvent_smul`,
  `Papers.arxiv_2606_17523.integral_halfSpaceEvent_vecMulVec`
* `Papers.arxiv_2606_17523.tendsto_perturbed_threshold`,
  `Papers.arxiv_2606_17523.tendsto_measureReal_perturbed_symmDiff`,
  `Papers.arxiv_2606_17523.tendsto_perturbed_first_moment`,
  `Papers.arxiv_2606_17523.tendsto_perturbed_second_moment`

## Source correspondence

* `camera_ready/convergence_C.tex`: pairwise indicator norm identity, Chebyshev covariance
  inequality, and fourth-moment pairwise absolute-difference lower bound.
* `camera_ready/convergence_m.tex` and
  `camera_ready/lemma4_sketch.tex`: standard normal quantile
  parameters `α_q`, `λ_q`, `τ_crit(q)`, and `β_q(τ)`.
* `camera_ready/appendix.tex`: exact
  half-space truncated standard Gaussian moments and asymptotic linearization of quadratically
  perturbed truncation events.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_17523

/-! ### Pairwise covariance and moment inequalities -/

/-- For independent identically distributed draws from a probability measure `μ`, the expected
absolute difference of the sublevel indicator `1_{f ≤ κ}` equals `2 q (1 - q)`, where
`q = μ.real {x | f x ≤ κ}`. -/
theorem integral_abs_indicator_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (κ : ℝ) :
    (∫ p, |{x | f x ≤ κ}.indicator (1 : Ω → ℝ) p.1 -
        {x | f x ≤ κ}.indicator (1 : Ω → ℝ) p.2| ∂(μ.prod μ)) =
      2 * μ.real {x | f x ≤ κ} * (1 - μ.real {x | f x ≤ κ}) := by
  set A : Set Ω := {x | f x ≤ κ}
  have hA : MeasurableSet A := hf measurableSet_Iic
  set I : Ω → ℝ := A.indicator 1
  have hI_int : Integrable I μ := (integrable_const (1 : ℝ)).indicator hA
  have h1I_int : Integrable (fun x ↦ 1 - I x) μ := (integrable_const (1 : ℝ)).sub hI_int
  have hpt : ∀ p : Ω × Ω,
      |I p.1 - I p.2| = I p.1 * (1 - I p.2) + (1 - I p.1) * I p.2 := by
    intro ⟨x, y⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [I, hx, hy]
  have hint1 : Integrable (fun p : Ω × Ω ↦ I p.1 * (1 - I p.2)) (μ.prod μ) :=
    hI_int.mul_prod h1I_int
  have hint2 : Integrable (fun p : Ω × Ω ↦ (1 - I p.1) * I p.2) (μ.prod μ) :=
    h1I_int.mul_prod hI_int
  have hEI : ∫ x, I x ∂μ = μ.real A := integral_indicator_one hA
  have hE1I : ∫ x, (1 - I x) ∂μ = 1 - μ.real A := by
    rw [integral_sub (integrable_const (1 : ℝ)) hI_int, integral_const, probReal_univ,
      smul_eq_mul, mul_one, hEI]
  simp_rw [hpt]
  rw [integral_add hint1 hint2, integral_prod_mul I (fun y ↦ 1 - I y),
    integral_prod_mul (fun x ↦ 1 - I x) I, hEI, hE1I]
  ring

/-- Improved Chebyshev covariance upper bound for a sublevel indicator `I = 1_{f ≤ κ}` and an
integrable measurable function `f`: `E[I f]` is bounded above by `E[I] E[f]` minus one quarter of
the product of the pairwise expected absolute differences of `I` and `f`. -/
theorem integral_indicator_mul_le_sub_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MeasureTheory.Integrable f μ) (hfm : Measurable f) (κ : ℝ) :
    ∫ x, {y | f y ≤ κ}.indicator (1 : Ω → ℝ) x * f x ∂μ ≤
      (∫ x, {y | f y ≤ κ}.indicator (1 : Ω → ℝ) x ∂μ) * (∫ x, f x ∂μ) -
        (1 / 4 : ℝ) *
          (∫ p, |{y | f y ≤ κ}.indicator (1 : Ω → ℝ) p.1 -
              {y | f y ≤ κ}.indicator (1 : Ω → ℝ) p.2| ∂(μ.prod μ)) *
          (∫ p, |f p.1 - f p.2| ∂(μ.prod μ)) := by
  set A : Set Ω := {y | f y ≤ κ}
  have hA : MeasurableSet A := hfm measurableSet_Iic
  set I : Ω → ℝ := A.indicator 1
  set q : ℝ := μ.real A
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have hI_int : Integrable I μ := (integrable_const (1 : ℝ)).indicator hA
  have hEI : ∫ x, I x ∂μ = q := integral_indicator_one hA
  have hIf_int : Integrable (fun x ↦ I x * f x) μ := by
    have hIf_eq : (fun x ↦ I x * f x) = A.indicator f := by
      ext x; by_cases hx : x ∈ A <;> simp [I, hx]
    rw [hIf_eq]
    exact hf.indicator hA
  set u : Ω → ℝ := fun x ↦ I x * (κ - f x)
  set v : Ω → ℝ := fun x ↦ (1 - I x) * (f x - κ)
  have hu_pt : ∀ x, u x = I x * κ - I x * f x := fun x ↦ by dsimp [u]; ring
  have hv_pt : ∀ x, v x = (f x - κ) - (I x * f x - I x * κ) := fun x ↦ by dsimp [v]; ring
  have hv_sub1 : Integrable (fun x ↦ f x - κ) μ := hf.sub (integrable_const κ)
  have hv_sub2 : Integrable (fun x ↦ I x * f x - I x * κ) μ := hIf_int.sub (hI_int.mul_const κ)
  have hu_int : Integrable u μ := by
    rw [funext hu_pt]
    exact (hI_int.mul_const κ).sub hIf_int
  have hv_int : Integrable v μ := by
    rw [funext hv_pt]
    exact hv_sub1.sub hv_sub2
  have hu_nonneg : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ A
    · have hfx : f x ≤ κ := hx
      simp only [u, I, indicator_of_mem hx, Pi.one_apply, one_mul]; linarith
    · simp [u, I, hx]
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [v, I, hx]
    · have hfx : κ < f x := not_le.mp hx
      simp only [v, I, indicator_of_notMem hx, sub_zero, one_mul]; linarith
  have huv_abs : ∀ x, |f x - κ| = u x + v x := fun x ↦ by
    by_cases hx : x ∈ A
    · have hfx : f x ≤ κ := hx
      simp only [u, v, I, indicator_of_mem hx, Pi.one_apply, one_mul, sub_self, zero_mul, add_zero]
      rw [abs_of_nonpos (by linarith)]; ring
    · have hfx : κ < f x := not_le.mp hx
      simp only [u, v, I, indicator_of_notMem hx, zero_mul, sub_zero, one_mul, zero_add]
      exact abs_of_pos (by linarith)
  set CA : ℝ := ∫ x, u x ∂μ
  set CB : ℝ := ∫ x, v x ∂μ
  have hCA_nonneg : 0 ≤ CA := integral_nonneg hu_nonneg
  have hCB_nonneg : 0 ≤ CB := integral_nonneg hv_nonneg
  have hCA_val : CA = q * κ - ∫ x, I x * f x ∂μ := by
    change ∫ x, u x ∂μ = _
    simp_rw [hu_pt]
    rw [integral_sub (hI_int.mul_const κ) hIf_int, integral_mul_const, hEI]
  have hCB_val : CB = (∫ x, f x ∂μ - κ) - (∫ x, I x * f x ∂μ - q * κ) := by
    change ∫ x, v x ∂μ = _
    simp_rw [hv_pt]
    rw [integral_sub hv_sub1 hv_sub2, integral_sub hf (integrable_const κ), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_sub hIf_int (hI_int.mul_const κ),
      integral_mul_const, hEI]
  have habs_int : Integrable (fun x ↦ |f x - κ|) μ := hv_sub1.norm
  have habs_sum : ∫ x, |f x - κ| ∂μ = CA + CB := by
    simp_rw [huv_abs]
    exact integral_add hu_int hv_int
  have hprod_le : ∫ p, |f p.1 - f p.2| ∂(μ.prod μ) ≤ 2 * (CA + CB) := by
    have hdiff_int : Integrable (fun p : Ω × Ω ↦ |f p.1 - f p.2|) (μ.prod μ) :=
      ((hf.comp_fst μ).sub (hf.comp_snd μ)).norm
    have h1_int : Integrable (fun p : Ω × Ω ↦ |f p.1 - κ|) (μ.prod μ) := habs_int.comp_fst μ
    have h2_int : Integrable (fun p : Ω × Ω ↦ |f p.2 - κ|) (μ.prod μ) := habs_int.comp_snd μ
    have htri : ∀ p : Ω × Ω, |f p.1 - f p.2| ≤ |f p.1 - κ| + |f p.2 - κ| := fun p ↦ by
      calc |f p.1 - f p.2| = |(f p.1 - κ) - (f p.2 - κ)| := by ring_nf
        _ ≤ |f p.1 - κ| + |f p.2 - κ| := abs_sub _ _
    calc ∫ p, |f p.1 - f p.2| ∂(μ.prod μ)
        ≤ ∫ p, (|f p.1 - κ| + |f p.2 - κ|) ∂(μ.prod μ) :=
          integral_mono hdiff_int (h1_int.add h2_int) htri
      _ = (∫ p, |f p.1 - κ| ∂(μ.prod μ)) + ∫ p, |f p.2 - κ| ∂(μ.prod μ) :=
          integral_add h1_int h2_int
      _ = 2 * (CA + CB) := by
          rw [integral_fun_fst (fun x ↦ |f x - κ|), integral_fun_snd (fun y ↦ |f y - κ|),
            probReal_univ, one_smul, habs_sum]; ring
  rw [hEI, integral_abs_indicator_sub_eq hfm κ]
  have hqq : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hmul : q * (1 - q) * ∫ p, |f p.1 - f p.2| ∂(μ.prod μ) ≤ 2 * q * (1 - q) * (CA + CB) := by
    nlinarith [hprod_le]
  have hCA_q : q * (1 - q) * CA ≤ (1 - q) * CA := by
    have h := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hq1) hCA_nonneg) hq1
    linarith
  have hCB_q : q * (1 - q) * CB ≤ q * CB := by
    have h := mul_le_of_le_one_left (mul_nonneg hq0 hCB_nonneg) (by linarith : 1 - q ≤ 1)
    linarith
  have hcomb : (1 - q) * CA + q * CB = q * (∫ x, f x ∂μ) - ∫ x, I x * f x ∂μ := by
    rw [hCA_val, hCB_val]; ring
  linarith [hmul, hCA_q, hCB_q, hcomb]

/-- Lower bound on the expected absolute difference of two independent draws of an `L⁴` random
variable in terms of its second and fourth centered moments `μ₂` and `μ₄`. -/
theorem two_mul_sqrt_le_integral_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MeasureTheory.MemLp f 4 μ) :
    2 * Real.sqrt ((∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) ^ 3 /
        ((∫ x, (f x - ∫ y, f y ∂μ) ^ 4 ∂μ) +
          3 * (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) ^ 2)) ≤
      ∫ p, |f p.1 - f p.2| ∂(μ.prod μ) := by
  set m : ℝ := ∫ y, f y ∂μ
  set g : Ω → ℝ := fun x ↦ f x - m
  set μ₂ : ℝ := ∫ x, g x ^ 2 ∂μ
  set μ₄ : ℝ := ∫ x, g x ^ 4 ∂μ
  set D : Ω × Ω → ℝ := fun p ↦ f p.1 - f p.2
  have hf_int : Integrable f μ := (hf.mono_exponent (by norm_num)).integrable le_rfl
  have hg4 : MemLp g 4 μ := hf.sub (memLp_const m)
  have hg1_int : Integrable g μ := (hg4.mono_exponent (by norm_num)).integrable le_rfl
  have hg2_int : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa using (hg4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_norm_pow' (p := 2)
  have hg3_int : Integrable (fun x ↦ |g x| ^ 3) μ := by
    simpa using (hg4.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow' (p := 3)
  have hg3_raw : Integrable (fun x ↦ g x ^ 3) μ :=
    hg3_int.mono' (hg1_int.aestronglyMeasurable.pow 3) (ae_of_all _ fun x ↦ by simp)
  have hg4_int : Integrable (fun x ↦ g x ^ 4) μ := by
    have h := hg4.integrable_norm_pow' (p := 4)
    simpa [show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
      rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using h
  have hEg : ∫ x, g x ∂μ = 0 := by
    simp only [g]
    rw [integral_sub hf_int (integrable_const m), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hA_nonneg : 0 ≤ ∫ p, |D p| ∂(μ.prod μ) := integral_nonneg fun _ ↦ abs_nonneg _
  have hμ₂_nonneg : 0 ≤ μ₂ := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hμ₄_nonneg : 0 ≤ μ₄ := integral_nonneg fun x ↦ by positivity
  rcases hμ₂_nonneg.eq_or_lt with hμ₂0 | hμ₂_pos
  · rw [← hμ₂0]
    simpa using hA_nonneg
  have hD_eq : ∀ p : Ω × Ω, D p = g p.1 - g p.2 := fun p ↦ by simp [D, g]
  have hD1_int : Integrable (fun p ↦ |D p|) (μ.prod μ) :=
    ((hf_int.comp_fst μ).sub (hf_int.comp_snd μ)).norm
  have hj2_1 : Integrable (fun p : Ω × Ω ↦ g p.1 ^ 2) (μ.prod μ) := hg2_int.comp_fst μ
  have hj2_2 : Integrable (fun p : Ω × Ω ↦ 2 * (g p.1 * g p.2)) (μ.prod μ) :=
    (hg1_int.mul_prod hg1_int).const_mul 2
  have hj2_12 : Integrable (fun p : Ω × Ω ↦ g p.1 ^ 2 - 2 * (g p.1 * g p.2)) (μ.prod μ) :=
    hj2_1.sub hj2_2
  have hj2_3 : Integrable (fun p : Ω × Ω ↦ g p.2 ^ 2) (μ.prod μ) := hg2_int.comp_snd μ
  have hD2_pt : ∀ p : Ω × Ω, D p ^ 2 = (g p.1 ^ 2 - 2 * (g p.1 * g p.2)) + g p.2 ^ 2 := fun p ↦ by
    rw [hD_eq]; ring
  have hD2_int : Integrable (fun p ↦ D p ^ 2) (μ.prod μ) := by
    simp_rw [hD2_pt]; exact hj2_12.add hj2_3
  have hED2 : ∫ p, D p ^ 2 ∂(μ.prod μ) = 2 * μ₂ := by
    simp_rw [hD2_pt]
    rw [integral_add hj2_12 hj2_3, integral_sub hj2_1 hj2_2, integral_const_mul,
      integral_prod_mul g g, integral_fun_fst (fun x ↦ g x ^ 2),
      integral_fun_snd (fun y ↦ g y ^ 2), probReal_univ, one_smul, hEg]
    ring
  have hk1 : Integrable (fun p : Ω × Ω ↦ g p.1 ^ 4) (μ.prod μ) := hg4_int.comp_fst μ
  have hk2 : Integrable (fun p : Ω × Ω ↦ 4 * (g p.1 ^ 3 * g p.2)) (μ.prod μ) :=
    (hg3_raw.mul_prod hg1_int).const_mul 4
  have hk3 : Integrable (fun p : Ω × Ω ↦ 6 * (g p.1 ^ 2 * g p.2 ^ 2)) (μ.prod μ) :=
    (hg2_int.mul_prod hg2_int).const_mul 6
  have hk4 : Integrable (fun p : Ω × Ω ↦ 4 * (g p.1 * g p.2 ^ 3)) (μ.prod μ) :=
    (hg1_int.mul_prod hg3_raw).const_mul 4
  have hk5 : Integrable (fun p : Ω × Ω ↦ g p.2 ^ 4) (μ.prod μ) := hg4_int.comp_snd μ
  have hi1 : Integrable (fun p : Ω × Ω ↦ g p.1 ^ 4 - 4 * (g p.1 ^ 3 * g p.2)) (μ.prod μ) :=
    hk1.sub hk2
  have hi2 : Integrable (fun p : Ω × Ω ↦
      (g p.1 ^ 4 - 4 * (g p.1 ^ 3 * g p.2)) + 6 * (g p.1 ^ 2 * g p.2 ^ 2)) (μ.prod μ) :=
    hi1.add hk3
  have hi3 : Integrable (fun p : Ω × Ω ↦
      ((g p.1 ^ 4 - 4 * (g p.1 ^ 3 * g p.2)) + 6 * (g p.1 ^ 2 * g p.2 ^ 2)) -
        4 * (g p.1 * g p.2 ^ 3)) (μ.prod μ) :=
    hi2.sub hk4
  have hD4_pt : ∀ p : Ω × Ω, D p ^ 4 =
      (((g p.1 ^ 4 - 4 * (g p.1 ^ 3 * g p.2)) + 6 * (g p.1 ^ 2 * g p.2 ^ 2)) -
        4 * (g p.1 * g p.2 ^ 3)) + g p.2 ^ 4 := fun p ↦ by rw [hD_eq]; ring
  have hD4_int : Integrable (fun p ↦ D p ^ 4) (μ.prod μ) := by
    simp_rw [hD4_pt]; exact hi3.add hk5
  have hED4 : ∫ p, D p ^ 4 ∂(μ.prod μ) = 2 * (μ₄ + 3 * μ₂ ^ 2) := by
    simp_rw [hD4_pt]
    rw [integral_add hi3 hk5, integral_sub hi2 hk4, integral_add hi1 hk3, integral_sub hk1 hk2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (fun x ↦ g x ^ 3) g,
      integral_prod_mul (fun x ↦ g x ^ 2) (fun x ↦ g x ^ 2),
      integral_prod_mul g (fun x ↦ g x ^ 3),
      integral_fun_fst (fun x ↦ g x ^ 4), integral_fun_snd (fun y ↦ g y ^ 4),
      probReal_univ, one_smul, hEg]
    ring
  set A : ℝ := ∫ p, |D p| ∂(μ.prod μ)
  set S : ℝ := 2 * μ₂
  set B : ℝ := 2 * (μ₄ + 3 * μ₂ ^ 2)
  have hS_pos : 0 < S := by positivity
  have hB_pos : 0 < B := by positivity
  have hyoung : ∀ c : ℝ, 0 < c → 3 * c ^ 2 * S ≤ 2 * c ^ 3 * A + B := by
    intro c hc
    have hpt : ∀ p : Ω × Ω, 3 * c ^ 2 * D p ^ 2 ≤ 2 * c ^ 3 * |D p| + D p ^ 4 := fun p ↦ by
      have hx2 : |D p| ^ 2 = D p ^ 2 := sq_abs (D p)
      have hx4 : |D p| ^ 4 = D p ^ 4 := by
        rw [show 4 = 2 * 2 by rfl, pow_mul, hx2, ← pow_mul]
      have hpoly : 0 ≤ |D p| * (|D p| - c) ^ 2 * (|D p| + 2 * c) := by positivity
      nlinarith [hx2, hx4, hpoly]
    have h2A : Integrable (fun p : Ω × Ω ↦ 2 * c ^ 3 * |D p|) (μ.prod μ) :=
      hD1_int.const_mul (2 * c ^ 3)
    have h2A_D4 : Integrable (fun p : Ω × Ω ↦ 2 * c ^ 3 * |D p| + D p ^ 4) (μ.prod μ) :=
      h2A.add hD4_int
    have hmono := integral_mono (hD2_int.const_mul (3 * c ^ 2)) h2A_D4 hpt
    rw [integral_const_mul, integral_add h2A hD4_int, integral_const_mul, hED2, hED4] at hmono
    exact hmono
  have hA_pos : 0 < A := by
    rcases hA_nonneg.eq_or_lt with hA0 | hpos
    · exfalso
      let c : ℝ := Real.sqrt (B / S) + 1
      have hc : 0 < c := by positivity
      have hc2 : B / S ≤ c ^ 2 := by
        have h1 : Real.sqrt (B / S) ≤ c := by simp [c]
        have h2 : (Real.sqrt (B / S)) ^ 2 ≤ c ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hSc : B ≤ c ^ 2 * S := (div_le_iff₀ hS_pos).mp hc2
      have hy := hyoung c hc
      rw [← hA0, mul_zero, zero_add] at hy
      linarith
    · exact hpos
  let c₀ : ℝ := (B / A) ^ (1 / 3 : ℝ)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  have hc₀_cube : c₀ ^ 3 = B / A := by
    rw [← Real.rpow_natCast c₀ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hc₀S : c₀ ^ 2 * S ≤ B := by
    have hy := hyoung c₀ hc₀_pos
    have h2 : 2 * c₀ ^ 3 * A = 2 * B := by
      rw [hc₀_cube]; field_simp [hA_pos.ne']
    linarith
  have hcube : (c₀ ^ 2 * S) ^ 3 ≤ B ^ 3 :=
    pow_le_pow_left₀ (by positivity) hc₀S 3
  have hS3 : S ^ 3 ≤ B * A ^ 2 := by
    have hc6 : (c₀ ^ 2 * S) ^ 3 = (B / A) ^ 2 * S ^ 3 := by
      calc (c₀ ^ 2 * S) ^ 3 = (c₀ ^ 3) ^ 2 * S ^ 3 := by ring
        _ = (B / A) ^ 2 * S ^ 3 := by rw [hc₀_cube]
    rw [hc6, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hA_pos)] at hcube
    have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
    nlinarith
  have hdiv_le : 4 * (μ₂ ^ 3 / (μ₄ + 3 * μ₂ ^ 2)) ≤ A ^ 2 := by
    have hdenom : 0 < μ₄ + 3 * μ₂ ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hdenom]
    dsimp only [S, B] at hS3
    linarith
  have h2sqrt : 2 * Real.sqrt (μ₂ ^ 3 / (μ₄ + 3 * μ₂ ^ 2)) =
      Real.sqrt (4 * (μ₂ ^ 3 / (μ₄ + 3 * μ₂ ^ 2))) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h2sqrt]
  exact Real.sqrt_le_iff.mpr ⟨hA_nonneg, hdiv_le⟩

/-! ### Standard normal quantile and truncation parameters -/

/-- The probability density function `φ` of the standard normal distribution `N(0, 1)`. -/
def stdNormalPdf (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Unfolding identity for `stdNormalPdf`. -/
theorem stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = ProbabilityTheory.gaussianPDFReal 0 1 x := by rfl

/-- The cumulative distribution function `Φ` of the standard normal distribution `N(0, 1)`. -/
def stdNormalCdf (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Unfolding identity for `stdNormalCdf`. -/
theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- The `q`-quantile `α_q = Φ⁻¹(q)` of the standard normal distribution `N(0, 1)`. -/
def alphaQuantile (q : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile q

/-- Unfolding identity for `alphaQuantile`. -/
theorem alphaQuantile_def (q : ℝ) :
    alphaQuantile q = (ProbabilityTheory.gaussianReal 0 1).quantile q := by rfl

/-- The truncated standard normal score parameter `λ_q = φ(α_q) / q`. -/
def lambdaScore (q : ℝ) : ℝ := stdNormalPdf (alphaQuantile q) / q

/-- Unfolding identity for `lambdaScore`. -/
theorem lambdaScore_def (q : ℝ) :
    lambdaScore q = stdNormalPdf (alphaQuantile q) / q := by rfl

/-- The critical learning rate `τ_crit(q) = -α_q / λ_q` governing covariance growth versus collapse
in quantile-based IGO updates. -/
def tauCrit (q : ℝ) : ℝ := -alphaQuantile q / lambdaScore q

/-- Unfolding identity for `tauCrit`. -/
theorem tauCrit_def (q : ℝ) :
    tauCrit q = -alphaQuantile q / lambdaScore q := by rfl

/-- The asymptotic covariance-trace coefficient `β_q(τ) = -(τ α_q λ_q + τ² λ_q²)`. -/
def betaCoeff (q τ : ℝ) : ℝ :=
  -(τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2)

/-- Unfolding identity for `betaCoeff`. -/
theorem betaCoeff_def (q τ : ℝ) :
    betaCoeff q τ = -(τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) := by rfl

/-- At `0`, the standard normal cumulative distribution function takes the value `1 / 2`. -/
@[simp, grind =]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- At zero learning rate `τ = 0`, `betaCoeff q 0` vanishes. -/
@[simp, grind =]
theorem betaCoeff_zero_right (q : ℝ) : betaCoeff q 0 = 0 := by
  simp [betaCoeff_def]

/-- The standard normal cumulative distribution function is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal cumulative distribution function is continuous on `ℝ`. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- At any interior probability level `q ∈ (0, 1)`, `stdNormalCdf` evaluates at `alphaQuantile q`
to `q`. -/
@[simp, grind =]
theorem stdNormalCdf_alphaQuantile {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    stdNormalCdf (alphaQuantile q) = q :=
  MeasureTheory.Measure.cdf_quantile (gaussianReal 0 1) continuous_stdNormalCdf hq.1 hq.2

/-- For quantile levels `q ∈ (0, 1 / 2)`, the standard normal quantile `alphaQuantile q` is
strictly negative. -/
theorem alphaQuantile_neg {q : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) : alphaQuantile q < 0 := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  refine strictMono_stdNormalCdf.lt_iff_lt.mp ?_
  rw [stdNormalCdf_alphaQuantile hq1, stdNormalCdf_zero]
  exact hq.2

/-- For any interior quantile level `q ∈ (0, 1)`, the score parameter `lambdaScore q` is strictly
positive. -/
theorem lambdaScore_pos {q : ℝ} (hq : q ∈ Set.Ioo 0 1) : 0 < lambdaScore q := by
  rw [lambdaScore_def, stdNormalPdf_def]
  exact div_pos (gaussianPDFReal_pos 0 1 (alphaQuantile q) one_ne_zero) hq.1

/-- For quantile levels `q ∈ (0, 1 / 2)`, the critical learning rate `tauCrit q` is strictly
positive. -/
theorem tauCrit_pos {q : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) : 0 < tauCrit q := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  rw [tauCrit_def]
  exact div_pos (neg_pos.mpr (alphaQuantile_neg hq)) (lambdaScore_pos hq1)

private lemma integral_Iic_id_gaussianReal_zero_one (a : ℝ) :
    ∫ x in Set.Iic a, x ∂gaussianReal 0 1 = -stdNormalPdf a := by
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo ⊥ (a : EReal) ⊆ Set.Iic a := fun x hx ↦
    (EReal.coe_lt_coe_iff.mp hx.2).le
  have hs₂ : Set.Iic a ⊆ Real.toEReal ⁻¹' Set.Icc ⊥ (a : EReal) := fun x hx ↦
    ⟨bot_le, EReal.coe_le_coe_iff.mpr hx⟩
  have hZ_pos : 0 < (gaussianReal 0 1).real (Set.Iic a) :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero (EReal.bot_lt_coe a) hs₁
  have hmean := TauCeti.Probability.integral_id_truncatedNormalMeasure (m := 0) (v := 1)
    (s := Set.Iic a) (l := ⊥) (r := (a : EReal)) one_ne_zero (EReal.bot_lt_coe a) hs₁ hs₂
  rw [TauCeti.Probability.truncatedNormalMeasure_def, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul] at hmean
  simp only [zero_add, NNReal.coe_one, one_mul, TauCeti.Probability.gaussianPDFRealEReal_bot,
    TauCeti.Probability.gaussianPDFRealEReal_coe, zero_sub] at hmean
  rw [stdNormalPdf_def]
  have hZ_ne : (gaussianReal 0 1).real (Set.Iic a) ≠ 0 := hZ_pos.ne'
  field_simp [hZ_ne] at hmean
  linarith

private lemma integral_Iic_sq_gaussianReal_zero_one (a : ℝ) :
    ∫ x in Set.Iic a, x ^ 2 ∂gaussianReal 0 1 = stdNormalCdf a - a * stdNormalPdf a := by
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo ⊥ (a : EReal) ⊆ Set.Iic a := fun x hx ↦
    (EReal.coe_lt_coe_iff.mp hx.2).le
  have hs₂ : Set.Iic a ⊆ Real.toEReal ⁻¹' Set.Icc ⊥ (a : EReal) := fun x hx ↦
    ⟨bot_le, EReal.coe_le_coe_iff.mpr hx⟩
  have hZ_pos : 0 < (gaussianReal 0 1).real (Set.Iic a) :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero (EReal.bot_lt_coe a) hs₁
  have _ : IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iic a)) :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
      (EReal.bot_lt_coe a) hs₁
  have hvar := TauCeti.Probability.variance_id_truncatedNormalMeasure (m := 0) (v := 1)
    (s := Set.Iic a) (l := ⊥) (r := (a : EReal)) one_ne_zero (EReal.bot_lt_coe a) hs₁ hs₂
  have hmean := TauCeti.Probability.integral_id_truncatedNormalMeasure (m := 0) (v := 1)
    (s := Set.Iic a) (l := ⊥) (r := (a : EReal)) one_ne_zero (EReal.bot_lt_coe a) hs₁ hs₂
  rw [variance_eq_sub (TauCeti.Probability.memLp_id_truncatedNormalMeasure 0 1 (Set.Iic a) 2)]
    at hvar
  simp only [id_eq, Pi.pow_apply] at hvar
  rw [hmean] at hvar
  simp only [zero_add, sub_zero, NNReal.coe_one, one_mul, mul_zero, EReal.toReal_coe,
    TauCeti.Probability.gaussianPDFRealEReal_bot, TauCeti.Probability.gaussianPDFRealEReal_coe,
    zero_sub] at hvar
  have hsq : ∫ x, x ^ 2 ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iic a) =
      1 + -(a * gaussianPDFReal 0 1 a) / (gaussianReal 0 1).real (Set.Iic a) := by linarith
  rw [TauCeti.Probability.truncatedNormalMeasure_def, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul] at hsq
  have hcdf : (gaussianReal 0 1).real (Set.Iic a) = stdNormalCdf a := by
    rw [stdNormalCdf_def, cdf_eq_real]
  have hZ_ne : (gaussianReal 0 1).real (Set.Iic a) ≠ 0 := hZ_pos.ne'
  field_simp [hZ_ne] at hsq
  rw [hcdf] at hsq
  rw [stdNormalPdf_def]
  linarith

/-- For quantile levels `q ∈ (0, 1 / 2)`, the critical learning rate satisfies `tauCrit q < 1`. -/
theorem tauCrit_lt_one {q : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) : tauCrit q < 1 := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  set α : ℝ := alphaQuantile q
  have hlam_pos : 0 < lambdaScore q := lambdaScore_pos hq1
  rw [tauCrit_def, div_lt_one hlam_pos, lambdaScore_def, lt_div_iff₀ hq.1]
  let μ₀ := gaussianReal 0 1
  have hid_int : IntegrableOn (fun t : ℝ ↦ t) (Set.Iic α) μ₀ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl |>.integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ α) (Set.Iic α) μ₀ :=
    (integrable_const α).integrableOn
  have hdiff_eq : stdNormalPdf α - (-α) * q = ∫ t in Set.Iic α, (α - t) ∂μ₀ := by
    rw [integral_sub hconst_int hid_int, setIntegral_const, smul_eq_mul,
      integral_Iic_id_gaussianReal_zero_one α]
    have hmass : μ₀.real (Set.Iic α) = q := by
      rw [← cdf_eq_real, ← stdNormalCdf_def, stdNormalCdf_alphaQuantile hq1]
    rw [hmass]; ring
  have hsub_set : Set.Ioo (α - 2) (α - 1) ⊆ Set.Iic α := fun t ht ↦ ht.2.le.trans (by linarith)
  have hpos_mass : 0 < μ₀.real (Set.Ioo (α - 2) (α - 1)) := by
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((α - 2 : ℝ) : EReal)) (r := ((α - 1 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.mpr (by linarith)) fun t ht ↦
      ⟨EReal.coe_lt_coe_iff.mp ht.1, EReal.coe_lt_coe_iff.mp ht.2⟩
  have h1_le : μ₀.real (Set.Ioo (α - 2) (α - 1)) ≤
      ∫ t in Set.Ioo (α - 2) (α - 1), (α - t) ∂μ₀ := by
    calc μ₀.real (Set.Ioo (α - 2) (α - 1))
        = ∫ _ in Set.Ioo (α - 2) (α - 1), (1 : ℝ) ∂μ₀ := by simp
      _ ≤ ∫ t in Set.Ioo (α - 2) (α - 1), (α - t) ∂μ₀ :=
          setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
            ((hconst_int.sub hid_int).mono_set hsub_set) measurableSet_Ioo
            fun t ht ↦ by linarith [ht.2]
  have h2_le : ∫ t in Set.Ioo (α - 2) (α - 1), (α - t) ∂μ₀ ≤ ∫ t in Set.Iic α, (α - t) ∂μ₀ :=
    setIntegral_mono_set (hconst_int.sub hid_int)
      (ae_restrict_of_forall_mem measurableSet_Iic fun t (ht : t ≤ α) ↦ sub_nonneg.mpr ht)
      hsub_set.eventuallySubset
  linarith

/-- For `q ∈ (0, 1 / 2)` and learning rate `τ ∈ (0, tauCrit q)`, the asymptotic covariance-trace
coefficient `betaCoeff q τ` is strictly positive. -/
theorem betaCoeff_pos {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) : 0 < betaCoeff q τ := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hlam : 0 < lambdaScore q := lambdaScore_pos hq1
  have hlt : τ * lambdaScore q < -alphaQuantile q := by
    have h := hτ.2
    rwa [tauCrit_def, lt_div_iff₀ hlam] at h
  have hfac : betaCoeff q τ =
      τ * lambdaScore q * (-alphaQuantile q - τ * lambdaScore q) := by
    rw [betaCoeff_def]; ring
  rw [hfac]
  exact mul_pos (mul_pos hτ.1 hlam) (sub_pos.mpr hlt)

/-- Any learning rate strictly below `tauCrit q` at `q ∈ (0, 1 / 2)` is strictly less than `1`. -/
theorem tau_lt_one_of_lt_tauCrit {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ < tauCrit q) : τ < 1 :=
  hτ.trans (tauCrit_lt_one hq)

/-! ### Half-space and quadratically-perturbed truncated Gaussian moments -/

/-- The standardized Gaussian half-space truncation event `{z | ⟪e, z⟫ ≤ α_q}` in
`EuclideanSpace ℝ ι`. -/
def halfSpaceEvent {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι) (q : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {z | ⟪e, z⟫ ≤ alphaQuantile q}

/-- Unfolding identity for `halfSpaceEvent`. -/
theorem halfSpaceEvent_def {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι) (q : ℝ) :
    halfSpaceEvent e q = {z | ⟪e, z⟫ ≤ alphaQuantile q} := by rfl

/-- Membership characterization for `halfSpaceEvent`. -/
@[simp, grind =]
theorem mem_halfSpaceEvent {ι : Type*} [Fintype ι] {e z : EuclideanSpace ℝ ι} {q : ℝ} :
    z ∈ halfSpaceEvent e q ↔ ⟪e, z⟫ ≤ alphaQuantile q := by rfl

/-- The quadratically perturbed truncation event `{z | ⟪e, z⟫ + ⟪z, K z⟫ ≤ a}` in
`EuclideanSpace ℝ ι`. -/
def perturbedHalfSpace {ι : Type*} [Fintype ι] [DecidableEq ι] (e : EuclideanSpace ℝ ι)
    (K : Matrix ι ι ℝ) (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | ⟪e, z⟫ + ⟪z, K.toEuclideanLin z⟫ ≤ a}

/-- Unfolding identity for `perturbedHalfSpace`. -/
theorem perturbedHalfSpace_def {ι : Type*} [Fintype ι] [DecidableEq ι] (e : EuclideanSpace ℝ ι)
    (K : Matrix ι ι ℝ) (a : ℝ) :
    perturbedHalfSpace e K a = {z | ⟪e, z⟫ + ⟪z, K.toEuclideanLin z⟫ ≤ a} := by rfl

/-- Membership characterization for `perturbedHalfSpace`. -/
@[simp, grind =]
theorem mem_perturbedHalfSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e z : EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ} {a : ℝ} :
    z ∈ perturbedHalfSpace e K a ↔ ⟪e, z⟫ + ⟪z, K.toEuclideanLin z⟫ ≤ a := by rfl

private lemma map_inner_stdGaussian_unit {ι : Type*} [Fintype ι]
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ⟪e, z⟫) =
      ProbabilityTheory.gaussianReal 0 1 := by
  classical
  rw [← multivariateGaussian_zero_one,
    TauCeti.Probability.map_inner_multivariateGaussian 0 e Matrix.PosSemidef.one]
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin e = e := by simp
  rw [inner_zero_right, h1, real_inner_self_eq_norm_sq, he, one_pow, Real.toNNReal_one]

private lemma measureReal_inner_le_stdGaussian {ι : Type*} [Fintype ι]
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (c : ℝ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real {z | ⟪e, z⟫ ≤ c} =
      stdNormalCdf c := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪e, z⟫) := by fun_prop
  have hpre : {z : EuclideanSpace ℝ ι | ⟪e, z⟫ ≤ c} = (fun z ↦ ⟪e, z⟫) ⁻¹' Set.Iic c := rfl
  rw [hpre, ← map_measureReal_apply hm measurableSet_Iic, map_inner_stdGaussian_unit he,
    ← cdf_eq_real, ← stdNormalCdf_def]

/-- For any unit vector `e` and probability level `q ∈ (0, 1)`, the standard Gaussian measure of
`halfSpaceEvent e q` is `q`. -/
theorem measureReal_halfSpaceEvent {ι : Type*} [Fintype ι]
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real (halfSpaceEvent e q) = q := by
  rw [halfSpaceEvent_def, measureReal_inner_le_stdGaussian he, stdNormalCdf_alphaQuantile hq]

private lemma exists_orthonormalBasis_with_unit {ι : Type*} [Fintype ι]
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) :
    ∃ (i₀ : ι) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)), b i₀ = e := by
  have hne : Nonempty ι := by
    by_contra! h
    rw [Subsingleton.elim e 0, norm_zero] at he
    norm_num at he
  let i₀ : ι := Classical.arbitrary ι
  have horth : Orthonormal ℝ (({i₀} : Set ι).domRestrict (fun _ ↦ e)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [he]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι))
  exact ⟨i₀, b, hb i₀ (Set.mem_singleton i₀)⟩

private lemma inner_sum_orthonormalBasis_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (i₀ : ι) (x : ι → ℝ) :
    ⟪b i₀, ∑ i, x i • b i⟫ = x i₀ := by
  rw [inner_sum]
  simp_rw [real_inner_smul_right]
  rw [Finset.sum_eq_single i₀]
  · simp [b.orthonormal.1 i₀]
  · intro i _ hi; simp [b.orthonormal.2 hi.symm]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma sum_vecMulVec_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    ∑ i, Matrix.vecMulVec (b i).ofLp (b i).ofLp = (1 : Matrix ι ι ℝ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
  have hinner : ∀ u : EuclideanSpace ℝ ι, ∀ k : ι,
      u.ofLp k = ⟪EuclideanSpace.single k (1 : ℝ), u⟫ := fun u k ↦ by simp [PiLp.inner_apply]
  have hinner' : ∀ u : EuclideanSpace ℝ ι, ∀ k : ι,
      u.ofLp k = ⟪u, EuclideanSpace.single k (1 : ℝ)⟫ := fun u k ↦ by
    rw [real_inner_comm, hinner]
  calc ∑ i, (b i).ofLp r * (b i).ofLp s
      = ∑ i, ⟪EuclideanSpace.single r (1 : ℝ), b i⟫ *
          ⟪b i, EuclideanSpace.single s (1 : ℝ)⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hinner (b i) r, hinner' (b i) s]
    _ = ⟪EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single s (1 : ℝ)⟫ :=
        b.sum_inner_mul_inner _ _
    _ = if r = s then 1 else 0 := by
        simp [PiLp.inner_apply, eq_comm]

private lemma integrable_stdGaussian_norm_pow {ι : Type*} [Fintype ι] (p : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ p)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa using (IsGaussian.memLp_id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) p
    (by simp)).integrable_norm_pow' (p := p)

private lemma integrable_weight_pow_gaussianReal (q a : ℝ) :
    let w : ℝ → ℝ := fun t ↦ q⁻¹ * (Set.Iic a).indicator 1 t
    Integrable w (gaussianReal 0 1) ∧
      Integrable (fun t ↦ w t * t) (gaussianReal 0 1) ∧
      Integrable (fun t ↦ w t * t ^ 2) (gaussianReal 0 1) := by
  intro w
  let μ₀ := gaussianReal 0 1
  have hid : Integrable (fun t : ℝ ↦ t) μ₀ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) μ₀ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have h1 : (fun t : ℝ ↦ w t * t) = fun t ↦ q⁻¹ * (Set.Iic a).indicator id t := by
    ext t; by_cases ht : t ≤ a <;> simp [w, ht]
  have h2 : (fun t : ℝ ↦ w t * t ^ 2) = fun t ↦ q⁻¹ * (Set.Iic a).indicator (fun s ↦ s ^ 2) t := by
    ext t; by_cases ht : t ≤ a <;> simp [w, ht]
  refine ⟨((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul q⁻¹, ?_, ?_⟩
  · rw [h1]; exact (hid.indicator measurableSet_Iic).const_mul q⁻¹
  · rw [h2]; exact (hsq.indicator measurableSet_Iic).const_mul q⁻¹

/-- Exact first moment of a standard Gaussian vector conditioned on the half-space event
`halfSpaceEvent e q` for a unit vector `e` and level `q ∈ (0, 1)`. -/
theorem integral_halfSpaceEvent_smul {ι : Type*} [Fintype ι]
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∫ z, (q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • z
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      (-lambdaScore q) • e := by
  classical
  obtain ⟨i₀, b, hb⟩ := exists_orthonormalBasis_with_unit he
  let μ₀ := gaussianReal 0 1
  let ν := Measure.pi (fun _ : ι ↦ μ₀)
  let Φ : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ ∑ i, x i • b i
  let w : ℝ → ℝ := fun t ↦ q⁻¹ * (Set.Iic (alphaQuantile q)).indicator 1 t
  have hΦ_meas : Measurable Φ := Finset.measurable_sum _ fun i _ ↦ by fun_prop
  have hH_meas : MeasurableSet (halfSpaceEvent e q) := by
    rw [halfSpaceEvent_def]; exact measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hw_int, hwt_int, _⟩ := integrable_weight_pow_gaussianReal q (alphaQuantile q)
  have hid_int : Integrable (fun t : ℝ ↦ t) μ₀ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hind : ∀ x : ι → ℝ,
      q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) (Φ x) = w (x i₀) := by
    intro x
    have hin : ⟪e, Φ x⟫ = x i₀ := by rw [← hb]; exact inner_sum_orthonormalBasis_eq b i₀ x
    by_cases hx : x i₀ ≤ alphaQuantile q <;> simp [w, halfSpaceEvent_def, hin, hx]
  have hmap_int : Integrable (fun z : EuclideanSpace ℝ ι ↦
      (q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • z)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
    refine IsGaussian.integrable_fun_id.norm.const_mul |q⁻¹| |>.mono' ?_ ?_
    · exact ((measurable_const.mul ((measurable_const :
        Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator hH_meas)).smul
        measurable_id).aestronglyMeasurable
    · refine ae_of_all _ fun z ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ halfSpaceEvent e q
      · simp [hz]
      · simp only [indicator_of_notMem hz, abs_zero, mul_zero, zero_mul]; positivity
  rw [stdGaussian_eq_map_pi_orthonormalBasis b] at hmap_int ⊢
  rw [integral_map hΦ_meas.aemeasurable hmap_int.aestronglyMeasurable]
  simp_rw [hind, Φ, Finset.smul_sum, smul_smul]
  let f : ι → ι → ℝ → ℝ := fun i k ↦
    if k = i₀ then (if k = i then fun t ↦ w t * t else w)
    else (if k = i then fun t ↦ t else fun _ ↦ 1)
  have hf_eq : ∀ (i : ι) (x : ι → ℝ), w (x i₀) * x i = ∏ k, f i k (x k) := by
    intro i x
    have hpt : ∀ k : ι, f i k (x k) =
        (if k = i₀ then w (x k) else 1) * (if k = i then x k else 1) := by
      intro k; dsimp only [f]; split_ifs <;> simp
    simp_rw [hpt]
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hf_int : ∀ i k : ι, Integrable (f i k) μ₀ := by
    intro i k; dsimp only [f]; split_ifs
    · exact hwt_int
    · exact hw_int
    · exact hid_int
    · exact integrable_const 1
  have hterm_int : ∀ i : ι, Integrable (fun x : ι → ℝ ↦ (w (x i₀) * x i) • b i) ν := fun i ↦ by
    simp_rw [hf_eq i]; exact (Integrable.fintype_prod (hf_int i)).smul_const (b i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [integral_smul_const]
  have hEt : ∫ t : ℝ, t ∂μ₀ = 0 := by simp [μ₀]
  have hEwt : ∫ t : ℝ, w t * t ∂μ₀ = -lambdaScore q := by
    have hpt : (fun t : ℝ ↦ w t * t) =
        fun t ↦ q⁻¹ * (Set.Iic (alphaQuantile q)).indicator id t := by
      ext t; by_cases ht : t ≤ alphaQuantile q <;> simp [w, ht]
    rw [hpt, integral_const_mul, integral_indicator measurableSet_Iic]
    simp only [id_eq]
    rw [integral_Iic_id_gaussianReal_zero_one, lambdaScore_def]
    field_simp [hq.1.ne']
  have hcoord : ∀ i : ι, (∫ x : ι → ℝ, w (x i₀) * x i ∂ν) =
      if i = i₀ then -lambdaScore q else 0 := fun i ↦ by
    simp_rw [hf_eq i]
    rw [integral_fintype_prod_eq_prod (f i)]
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, Finset.prod_eq_single i]
      · dsimp only [f]; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hEwt
      · intro k _ hk; dsimp only [f]; rw [ite_eq_right hk, ite_eq_right hk]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right hi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp only [f]; rw [ite_eq_right hi, ite_eq_left rfl]; exact hEt
  simp_rw [hcoord, ite_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀), hb]

private lemma opNorm_vecMulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℝ ι) :
    ‖Matrix.vecMulVec z.ofLp z.ofLp‖ ≤ ‖z‖ ^ 2 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖z‖) fun w ↦ ?_
  have hact : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.vecMulVec z.ofLp z.ofLp) w =
      ⟪z, w⟫ • z := by
    ext r
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hact, norm_smul, Real.norm_eq_abs]
  calc |⟪z, w⟫| * ‖z‖ ≤ (‖z‖ * ‖w‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z w) (norm_nonneg z)
    _ = ‖z‖ ^ 2 * ‖w‖ := by ring

private lemma continuous_vecMulVec_ofLp {ι : Type*} :
    Continuous (fun z : EuclideanSpace ℝ ι ↦ Matrix.vecMulVec z.ofLp z.ofLp) := by
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
  simp only [Matrix.vecMulVec_apply]
  fun_prop

/-- Exact second-moment outer-product matrix of a standard Gaussian vector conditioned on the
half-space event `halfSpaceEvent e q` for a unit vector `e` and level `q ∈ (0, 1)`. -/
theorem integral_halfSpaceEvent_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∫ z, (q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) •
        Matrix.vecMulVec z.ofLp z.ofLp
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      1 - (alphaQuantile q * lambdaScore q) • Matrix.vecMulVec e.ofLp e.ofLp := by
  obtain ⟨i₀, b, hb⟩ := exists_orthonormalBasis_with_unit he
  let μ₀ := gaussianReal 0 1
  let ν := Measure.pi (fun _ : ι ↦ μ₀)
  let Φ : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ ∑ i, x i • b i
  let w : ℝ → ℝ := fun t ↦ q⁻¹ * (Set.Iic (alphaQuantile q)).indicator 1 t
  have hΦ_meas : Measurable Φ := Finset.measurable_sum _ fun i _ ↦ by fun_prop
  have hH_meas : MeasurableSet (halfSpaceEvent e q) := by
    rw [halfSpaceEvent_def]; exact measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hw_int, hwt_int, hwt2_int⟩ := integrable_weight_pow_gaussianReal q (alphaQuantile q)
  have hid_int : Integrable (fun t : ℝ ↦ t) μ₀ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) μ₀ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hind : ∀ x : ι → ℝ,
      q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) (Φ x) = w (x i₀) := by
    intro x
    have hin : ⟪e, Φ x⟫ = x i₀ := by rw [← hb]; exact inner_sum_orthonormalBasis_eq b i₀ x
    by_cases hx : x i₀ ≤ alphaQuantile q <;> simp [w, halfSpaceEvent_def, hin, hx]
  have hmap_int : Integrable (fun z : EuclideanSpace ℝ ι ↦
      (q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) •
        Matrix.vecMulVec z.ofLp z.ofLp)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
    refine ((integrable_stdGaussian_norm_pow 2).const_mul |q⁻¹|).mono' ?_ ?_
    · exact ((measurable_const.mul ((measurable_const :
        Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator hH_meas)).aestronglyMeasurable).smul
        continuous_vecMulVec_ofLp.aestronglyMeasurable
    · refine ae_of_all _ fun z ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ halfSpaceEvent e q
      · simp only [indicator_of_mem hz, Pi.one_apply, abs_one, mul_one]
        exact mul_le_mul_of_nonneg_left (opNorm_vecMulVec_le z) (abs_nonneg _)
      · simp only [indicator_of_notMem hz, abs_zero, mul_zero, zero_mul]; positivity
  rw [stdGaussian_eq_map_pi_orthonormalBasis b] at hmap_int ⊢
  rw [integral_map hΦ_meas.aemeasurable hmap_int.aestronglyMeasurable]
  have hexpand : ∀ x : ι → ℝ,
      (q⁻¹ * (halfSpaceEvent e q).indicator (1 : EuclideanSpace ℝ ι → ℝ) (Φ x)) •
          Matrix.vecMulVec (Φ x).ofLp (Φ x).ofLp =
        ∑ i : ι, ∑ j : ι,
          (w (x i₀) * x i * x j) • Matrix.vecMulVec (b i).ofLp (b j).ofLp := by
    intro x; rw [hind x]; ext r s
    simp only [Φ, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  let f : ι → ι → ι → ℝ → ℝ := fun i j k ↦
    if k = i₀ then
      (if k = i then (if k = j then fun t ↦ w t * t ^ 2 else fun t ↦ w t * t)
       else (if k = j then fun t ↦ w t * t else w))
    else
      (if k = i then (if k = j then fun t ↦ t ^ 2 else fun t ↦ t)
       else (if k = j then fun t ↦ t else fun _ ↦ 1))
  have hf_eq : ∀ (i j : ι) (x : ι → ℝ), w (x i₀) * x i * x j = ∏ k, f i j k (x k) := by
    intro i j x
    have hpt : ∀ k : ι, f i j k (x k) =
        (if k = i₀ then w (x k) else 1) * (if k = i then x k else 1) *
          (if k = j then x k else 1) := fun k ↦ by dsimp only [f]; split_ifs <;> ring
    simp_rw [hpt]
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hf_int : ∀ i j k : ι, Integrable (f i j k) μ₀ := fun i j k ↦ by
    dsimp only [f]; split_ifs
    exacts [hwt2_int, hwt_int, hwt_int, hw_int, hsq_int, hid_int, hid_int, integrable_const 1]
  have hterm_int : ∀ i j : ι,
      Integrable (fun x : ι → ℝ ↦
        (w (x i₀) * x i * x j) • Matrix.vecMulVec (b i).ofLp (b j).ofLp) ν := fun i j ↦ by
    simp_rw [hf_eq i j]; exact (Integrable.fintype_prod (hf_int i j)).smul_const _
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j, integral_smul_const]
  have hE1 : ∫ _ : ℝ, (1 : ℝ) ∂μ₀ = 1 := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hEw : ∫ t, w t ∂μ₀ = 1 := by
    simp only [w, integral_const_mul, integral_indicator_one measurableSet_Iic]
    have hmass : μ₀.real (Set.Iic (alphaQuantile q)) = q := by
      rw [← cdf_eq_real, ← stdNormalCdf_def, stdNormalCdf_alphaQuantile hq]
    rw [hmass, inv_mul_cancel₀ hq.1.ne']
  have hEt : ∫ t : ℝ, t ∂μ₀ = 0 := by simp [μ₀]
  have hEt2 : ∫ t : ℝ, t ^ 2 ∂μ₀ = 1 := by
    simpa [μ₀] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hEwt2 : ∫ t : ℝ, w t * t ^ 2 ∂μ₀ = 1 - alphaQuantile q * lambdaScore q := by
    have hpt : (fun t : ℝ ↦ w t * t ^ 2) =
        fun t ↦ q⁻¹ * (Set.Iic (alphaQuantile q)).indicator (fun s ↦ s ^ 2) t := by
      ext t; by_cases ht : t ≤ alphaQuantile q <;> simp [w, ht]
    rw [hpt, integral_const_mul, integral_indicator measurableSet_Iic,
      integral_Iic_sq_gaussianReal_zero_one, stdNormalCdf_alphaQuantile hq, lambdaScore_def]
    field_simp [hq.1.ne']
  have hcoord : ∀ i j : ι, (∫ x : ι → ℝ, w (x i₀) * x i * x j ∂ν) =
      if i = j then (if i = i₀ then 1 - alphaQuantile q * lambdaScore q else 1) else 0 := by
    intro i j; simp_rw [hf_eq i j]; rw [integral_fintype_prod_eq_prod (f i j)]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      by_cases hi0 : i = i₀
      · subst hi0; rw [ite_eq_left rfl, Finset.prod_eq_single i]
        · dsimp only [f]; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; exact hEwt2
        · intro k _ hk
          dsimp only [f]; rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; exact hE1
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right hi0, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
            (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
        have hrest : ∏ k ∈ (Finset.univ.erase i₀).erase i, ∫ t, f i i k t ∂μ₀ = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          dsimp only [f]; rw [ite_eq_right hk.2.1, ite_eq_right hk.1, ite_eq_right hk.1]; exact hE1
        have hf0 : ∫ t, f i i i₀ t ∂μ₀ = 1 := by
          dsimp only [f]; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hi0),
            ite_eq_right (Ne.symm hi0)]; exact hEw
        have hfi : ∫ t, f i i i t ∂μ₀ = 1 := by
          dsimp only [f]; rw [ite_eq_right hi0, ite_eq_left rfl, ite_eq_left rfl]; exact hEt2
        rw [hf0, hfi, hrest, mul_one, mul_one]
    · rw [ite_eq_right hij]
      by_cases hi0 : i = i₀
      · subst hi0; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        dsimp only [f]; rw [ite_eq_right (Ne.symm hij), ite_eq_right (Ne.symm hij),
          ite_eq_left rfl]; exact hEt
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [f]; rw [ite_eq_right hi0, ite_eq_left rfl, ite_eq_right hij]; exact hEt
  have hrow : ∀ i : ι,
      ∑ j : ι, (∫ x : ι → ℝ, w (x i₀) * x i * x j ∂ν) • Matrix.vecMulVec (b i).ofLp (b j).ofLp =
        (if i = i₀ then 1 - alphaQuantile q * lambdaScore q else 1) •
          Matrix.vecMulVec (b i).ofLp (b i).ofLp := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · rw [hcoord i i, ite_eq_left rfl]
    · intro j _ hji; rw [hcoord i j, ite_eq_right hji.symm, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  have hsplit : ∑ i : ι, (if i = i₀ then 1 - alphaQuantile q * lambdaScore q else 1) •
      Matrix.vecMulVec (b i).ofLp (b i).ofLp =
      (∑ i : ι, Matrix.vecMulVec (b i).ofLp (b i).ofLp) -
        (alphaQuantile q * lambdaScore q) • Matrix.vecMulVec (b i₀).ofLp (b i₀).ofLp := by
    calc ∑ i : ι, (if i = i₀ then 1 - alphaQuantile q * lambdaScore q else 1) •
          Matrix.vecMulVec (b i).ofLp (b i).ofLp
        = ∑ i : ι, (Matrix.vecMulVec (b i).ofLp (b i).ofLp -
            if i = i₀ then (alphaQuantile q * lambdaScore q) •
              Matrix.vecMulVec (b i).ofLp (b i).ofLp else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = i₀ <;> simp [hi, sub_smul]
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀)]
  rw [hsplit, sum_vecMulVec_orthonormalBasis b, hb]

private lemma abs_quad_le_opNorm_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    |⟪z, K.toEuclideanLin z⟫| ≤ ‖K‖ * ‖z‖ ^ 2 := by
  have heq : K.toEuclideanLin z = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) K z := rfl
  rw [heq]
  calc |⟪z, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) K z⟫|
      ≤ ‖z‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) K z‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) K‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) K).le_opNorm z)
          (norm_nonneg z)
    _ = ‖K‖ * ‖z‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private lemma tendsto_measureReal_quad_gt_zero {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {K : α → Matrix ι ι ℝ} (hK : Filter.Tendsto (fun t ↦ ‖K t‖) l (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun t ↦ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
      {z | ε < |⟪z, (K t).toEuclideanLin z⟫|}) l (nhds 0) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hnorm2_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) γ :=
    integrable_stdGaussian_norm_pow 2
  let C₂ : ℝ := ∫ z, ‖z‖ ^ 2 ∂γ
  have hupper : ∀ t : α,
      γ.real {z | ε < |⟪z, (K t).toEuclideanLin z⟫|} ≤ (C₂ / ε) * ‖K t‖ := by
    intro t
    set E : Set (EuclideanSpace ℝ ι) := {z | ε < |⟪z, (K t).toEuclideanLin z⟫|}
    have hcont : Continuous (fun z : EuclideanSpace ℝ ι ↦ |⟪z, (K t).toEuclideanLin z⟫|) := by
      have heq : (fun z : EuclideanSpace ℝ ι ↦ |⟪z, (K t).toEuclideanLin z⟫|) =
          fun z ↦ |⟪z, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (K t) z⟫| := rfl
      rw [heq]; fun_prop
    have hE_meas : MeasurableSet E := hcont.measurable measurableSet_Ioi
    have hpt : ∀ z : EuclideanSpace ℝ ι,
        E.indicator (1 : EuclideanSpace ℝ ι → ℝ) z ≤ (‖K t‖ / ε) * ‖z‖ ^ 2 := fun z ↦ by
      by_cases hz : z ∈ E
      · simp only [indicator_of_mem hz, Pi.one_apply]
        have hlt : ε < ‖K t‖ * ‖z‖ ^ 2 := lt_of_lt_of_le hz (abs_quad_le_opNorm_mul_sq (K t) z)
        rw [div_mul_eq_mul_div, one_le_div hε]; exact hlt.le
      · simp only [indicator_of_notMem hz]; positivity
    calc γ.real E = ∫ z, E.indicator (1 : EuclideanSpace ℝ ι → ℝ) z ∂γ :=
          (integral_indicator_one hE_meas).symm
      _ ≤ ∫ z, (‖K t‖ / ε) * ‖z‖ ^ 2 ∂γ :=
          integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
            (hnorm2_int.const_mul (‖K t‖ / ε)) hpt
      _ = (C₂ / ε) * ‖K t‖ := by rw [integral_const_mul]; dsimp only [C₂]; ring
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) hupper ?_
  simpa using hK.const_mul (C₂ / ε)

/-- If the quadratically perturbed half-spaces `perturbedHalfSpace (e t) (K t) (α_t t)` have unit
linear directions `e t`, vanishing quadratic operator norms `‖K t‖ → 0`, and constant standard
Gaussian probability `q ∈ (0, 1)`, then the thresholds `α_t` converge to `alphaQuantile q`. -/
theorem tendsto_perturbed_threshold {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {e : α → EuclideanSpace ℝ ι} {K : α → Matrix ι ι ℝ} {α_t : α → ℝ}
    (he : ∀ᶠ t in l, ‖e t‖ = 1)
    (hK : Filter.Tendsto (fun t ↦ ‖K t‖) l (nhds 0))
    (hmass : ∀ᶠ t in l,
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        (perturbedHalfSpace (e t) (K t) (α_t t)) = q) :
    Filter.Tendsto α_t l (nhds (alphaQuantile q)) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let c : ℝ := (a + alphaQuantile q) / 2
    let ε : ℝ := (alphaQuantile q - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hc_lt : c < alphaQuantile q := by dsimp [c]; linarith
    have hcdf_lt : stdNormalCdf c < q := by
      rw [← stdNormalCdf_alphaQuantile hq]; exact strictMono_stdNormalCdf hc_lt
    have htail := (tendsto_measureReal_quad_gt_zero hK hε).eventually
      (eventually_lt_nhds (sub_pos.mpr hcdf_lt))
    filter_upwards [he, hmass, htail] with t het hmt htt
    by_contra hle
    have hta : α_t t ≤ a := not_lt.mp hle
    have hsub : perturbedHalfSpace (e t) (K t) (α_t t) ⊆
        {z | ⟪e t, z⟫ ≤ c} ∪ {z | ε < |⟪z, (K t).toEuclideanLin z⟫|} := by
      intro z hz
      rw [mem_perturbedHalfSpace] at hz
      by_cases hR : ε < |⟪z, (K t).toEuclideanLin z⟫|
      · exact Or.inr hR
      · refine Or.inl ?_
        have hR' : -ε ≤ ⟪z, (K t).toEuclideanLin z⟫ := (abs_le.mp (not_lt.mp hR)).1
        change ⟪e t, z⟫ ≤ c
        dsimp [c, ε] at hR' ⊢; linarith
    have hbound : q ≤ γ.real {z | ⟪e t, z⟫ ≤ c} +
        γ.real {z | ε < |⟪z, (K t).toEuclideanLin z⟫|} := by
      rw [← hmt]; exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [measureReal_inner_le_stdGaussian het c] at hbound
    linarith
  · let c : ℝ := (alphaQuantile q + b) / 2
    let ε : ℝ := (b - alphaQuantile q) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hc_gt : alphaQuantile q < c := by dsimp [c]; linarith
    have hcdf_gt : q < stdNormalCdf c := by
      rw [← stdNormalCdf_alphaQuantile hq]; exact strictMono_stdNormalCdf hc_gt
    have htail := (tendsto_measureReal_quad_gt_zero hK hε).eventually
      (eventually_lt_nhds (sub_pos.mpr hcdf_gt))
    filter_upwards [he, hmass, htail] with t het hmt htt
    by_contra hge
    have htb : b ≤ α_t t := not_lt.mp hge
    have hsub : {z | ⟪e t, z⟫ ≤ c} ⊆
        perturbedHalfSpace (e t) (K t) (α_t t) ∪ {z | ε < |⟪z, (K t).toEuclideanLin z⟫|} := by
      intro z hz
      by_cases hR : ε < |⟪z, (K t).toEuclideanLin z⟫|
      · exact Or.inr hR
      · refine Or.inl ?_
        rw [mem_perturbedHalfSpace]
        have hR' : ⟪z, (K t).toEuclideanLin z⟫ ≤ ε := (abs_le.mp (not_lt.mp hR)).2
        have hzc : ⟪e t, z⟫ ≤ c := hz
        dsimp [c, ε] at hR' hzc; linarith
    have hbound : γ.real {z | ⟪e t, z⟫ ≤ c} ≤
        q + γ.real {z | ε < |⟪z, (K t).toEuclideanLin z⟫|} := by
      rw [← hmt]; exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [measureReal_inner_le_stdGaussian het c] at hbound
    linarith

/-- Under the hypotheses of `tendsto_perturbed_threshold`, the standard Gaussian probability that
the indicator of `perturbedHalfSpace (e t) (K t) (α_t t)` disagrees with the indicator of
`halfSpaceEvent (e t) q` converges to `0`. -/
theorem tendsto_measureReal_perturbed_symmDiff {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {e : α → EuclideanSpace ℝ ι} {K : α → Matrix ι ι ℝ} {α_t : α → ℝ}
    (he : ∀ᶠ t in l, ‖e t‖ = 1)
    (hK : Filter.Tendsto (fun t ↦ ‖K t‖) l (nhds 0))
    (hmass : ∀ᶠ t in l,
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        (perturbedHalfSpace (e t) (K t) (α_t t)) = q) :
    Filter.Tendsto
      (fun t ↦ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        {z | (perturbedHalfSpace (e t) (K t) (α_t t)).indicator
            (1 : EuclideanSpace ℝ ι → ℝ) z ≠
          (halfSpaceEvent (e t) q).indicator (1 : EuclideanSpace ℝ ι → ℝ) z})
      l (nhds 0) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hα := tendsto_perturbed_threshold hq he hK hmass
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg,
    fun η hη ↦ ?_⟩
  have hcont_diff : Continuous (fun δ : ℝ ↦
      stdNormalCdf (alphaQuantile q + δ) - stdNormalCdf (alphaQuantile q - δ)) :=
    (continuous_stdNormalCdf.comp (continuous_const.add continuous_id')).sub
      (continuous_stdNormalCdf.comp (continuous_const.sub continuous_id'))
  have hcdf_diff : Tendsto (fun δ : ℝ ↦
      stdNormalCdf (alphaQuantile q + δ) - stdNormalCdf (alphaQuantile q - δ))
      (nhds 0) (nhds 0) := by
    simpa using hcont_diff.tendsto 0
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.tendsto_nhds_nhds.mp hcdf_diff (η / 2) (half_pos hη)
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hr_cdf : stdNormalCdf (alphaQuantile q + r) - stdNormalCdf (alphaQuantile q - r) <
      η / 2 := by
    have hd : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      dsimp [r]; linarith
    have hb := hδ_ball hd
    rw [Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans_lt hb
  have hα_ev : ∀ᶠ t in l, |α_t t - alphaQuantile q| < r / 2 := by
    simpa [Real.dist_eq] using hα.eventually (Metric.ball_mem_nhds (alphaQuantile q)
      (half_pos hr_pos))
  have htail := (tendsto_measureReal_quad_gt_zero hK (half_pos hr_pos)).eventually
    (eventually_lt_nhds (half_pos hη))
  filter_upwards [he, hα_ev, htail] with t het hαt htt
  set S := perturbedHalfSpace (e t) (K t) (α_t t)
  set H := halfSpaceEvent (e t) q
  set Δ := {z : EuclideanSpace ℝ ι |
    S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z ≠ H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z}
  have hsub : Δ ⊆ {z | ⟪e t, z⟫ ≤ alphaQuantile q + r ∧ ¬(⟪e t, z⟫ ≤ alphaQuantile q - r)} ∪
      {z | r / 2 < |⟪z, (K t).toEuclideanLin z⟫|} := by
    intro z hz
    by_cases hR : r / 2 < |⟪z, (K t).toEuclideanLin z⟫|
    · exact Or.inr hR
    · refine Or.inl ?_
      obtain ⟨hR1, hR2⟩ := abs_le.mp (not_lt.mp hR)
      obtain ⟨hα1, hα2⟩ := abs_lt.mp hαt
      by_cases hzS : z ∈ S <;> by_cases hzH : z ∈ H
      · exfalso; exact hz (by simp [hzS, hzH])
      · rw [mem_perturbedHalfSpace] at hzS
        rw [mem_halfSpaceEvent, not_le] at hzH
        exact ⟨by linarith, not_le.mpr (by linarith)⟩
      · rw [mem_perturbedHalfSpace, not_le] at hzS
        rw [mem_halfSpaceEvent] at hzH
        exact ⟨by linarith, not_le.mpr (by linarith)⟩
      · exfalso; exact hz (by simp [hzS, hzH])
  have hstrip : γ.real
      {z | ⟪e t, z⟫ ≤ alphaQuantile q + r ∧ ¬(⟪e t, z⟫ ≤ alphaQuantile q - r)} =
      stdNormalCdf (alphaQuantile q + r) - stdNormalCdf (alphaQuantile q - r) := by
    have hset_eq : {z : EuclideanSpace ℝ ι |
        ⟪e t, z⟫ ≤ alphaQuantile q + r ∧ ¬(⟪e t, z⟫ ≤ alphaQuantile q - r)} =
        {z | ⟪e t, z⟫ ≤ alphaQuantile q + r} \ {z | ⟪e t, z⟫ ≤ alphaQuantile q - r} := rfl
    have hsub_strip : {z : EuclideanSpace ℝ ι | ⟪e t, z⟫ ≤ alphaQuantile q - r} ⊆
        {z | ⟪e t, z⟫ ≤ alphaQuantile q + r} := fun z hz ↦ by
      change ⟪e t, z⟫ ≤ alphaQuantile q + r
      have hz' : ⟪e t, z⟫ ≤ alphaQuantile q - r := hz
      linarith
    have hmeas_strip : MeasurableSet {z : EuclideanSpace ℝ ι | ⟪e t, z⟫ ≤ alphaQuantile q - r} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [hset_eq, measureReal_sdiff hsub_strip hmeas_strip (measure_ne_top γ _),
      measureReal_inner_le_stdGaussian het, measureReal_inner_le_stdGaussian het]
  calc γ.real Δ
      ≤ γ.real {z | ⟪e t, z⟫ ≤ alphaQuantile q + r ∧ ¬(⟪e t, z⟫ ≤ alphaQuantile q - r)} +
          γ.real {z | r / 2 < |⟪z, (K t).toEuclideanLin z⟫|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ < η / 2 + η / 2 := by rw [hstrip]; linarith
    _ = η := add_halves η

private lemma tendsto_perturbed_moment_diff {α ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter α} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {e : α → EuclideanSpace ℝ ι} {K : α → Matrix ι ι ℝ} {α_t : α → ℝ}
    (he : ∀ᶠ t in l, ‖e t‖ = 1)
    (hK : Filter.Tendsto (fun t ↦ ‖K t‖) l (nhds 0))
    (hmass : ∀ᶠ t in l,
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        (perturbedHalfSpace (e t) (K t) (α_t t)) = q)
    {g : EuclideanSpace ℝ ι → F}
    (hg_int : Integrable g (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))
    (hg2_int : Integrable (fun z ↦ ‖g z‖ ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))) :
    Filter.Tendsto
      (fun t ↦
        (∫ z, (q⁻¹ * (perturbedHalfSpace (e t) (K t) (α_t t)).indicator
            (1 : EuclideanSpace ℝ ι → ℝ) z) • g z
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))) -
        (∫ z, (q⁻¹ * (halfSpaceEvent (e t) q).indicator
            (1 : EuclideanSpace ℝ ι → ℝ) z) • g z
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))))
      l (nhds 0) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hsymm := tendsto_measureReal_perturbed_symmDiff hq he hK hmass
  have hq_pos : 0 < q := hq.1
  let M : ℝ := ∫ z, ‖g z‖ ^ 2 ∂γ
  have hM_nonneg : 0 ≤ M := integral_nonneg fun z ↦ sq_nonneg ‖g z‖
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  let ε : ℝ := (q * η) / (4 * (M + 1))
  have hε_pos : 0 < ε := div_pos (mul_pos hq_pos hη) (by positivity)
  have hεM : q⁻¹ * (ε * M) < η / 2 := by
    have h1 : q⁻¹ * (ε * (M + 1)) = η / 4 := by
      dsimp [ε]
      field_simp [hq_pos.ne', (by positivity : (M + 1) ≠ 0)]
    have h2 : q⁻¹ * (ε * M) ≤ q⁻¹ * (ε * (M + 1)) := by
      gcongr; linarith
    linarith
  have hcoef_pos : 0 < q⁻¹ / (4 * ε) := div_pos (inv_pos.mpr hq_pos) (by positivity)
  have hΔ_ev := hsymm.eventually (eventually_lt_nhds (div_pos (half_pos hη) hcoef_pos))
  filter_upwards [hΔ_ev] with t ht
  rw [dist_zero_right]
  set S := perturbedHalfSpace (e t) (K t) (α_t t)
  set H := halfSpaceEvent (e t) q
  set Δ := {z : EuclideanSpace ℝ ι |
    S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z ≠ H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z}
  have hS_meas : MeasurableSet S := by
    rw [show S = perturbedHalfSpace (e t) (K t) (α_t t) from rfl, perturbedHalfSpace_def]
    have hcont : Continuous (fun z : EuclideanSpace ℝ ι ↦
        ⟪e t, z⟫ + ⟪z, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (K t) z⟫) := by fun_prop
    exact measurableSet_le hcont.measurable measurable_const
  have hH_meas : MeasurableSet H := by
    rw [show H = halfSpaceEvent (e t) q from rfl, halfSpaceEvent_def]
    exact measurableSet_le (by fun_prop) measurable_const
  have hΔ_meas : MeasurableSet Δ := by
    have hΔ_eq : Δ = (fun z ↦ S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z -
        H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext z; simp [Δ, sub_eq_zero]
    rw [hΔ_eq]
    exact ((measurable_const.indicator hS_meas).sub (measurable_const.indicator hH_meas))
      (measurableSet_singleton (0 : ℝ)).compl
  have hInt_ind : ∀ E : Set (EuclideanSpace ℝ ι), MeasurableSet E →
      Integrable (fun z ↦ (q⁻¹ * E.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z) γ := by
    intro E hE
    refine (hg_int.norm.const_mul q⁻¹).mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_const.indicator hE)).aestronglyMeasurable).smul
        hg_int.aestronglyMeasurable
    · refine ae_of_all _ fun z ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]
      by_cases hz : z ∈ E
      · simp [hz]
      · simp only [indicator_of_notMem hz, abs_zero, mul_zero, zero_mul]
        positivity
  have hS_int := hInt_ind S hS_meas
  have hH_int := hInt_ind H hH_meas
  rw [← integral_sub hS_int hH_int]
  have hpt : ∀ z : EuclideanSpace ℝ ι,
      ‖(q⁻¹ * S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z -
          (q⁻¹ * H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z‖ ≤
        q⁻¹ * (ε * ‖g z‖ ^ 2 + (4 * ε)⁻¹ * Δ.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) := by
    intro z
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hq_pos), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hq_pos.le)
    by_cases hz : z ∈ Δ
    · have hind1 :
          |S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z -
              H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z| = 1 := by
        by_cases hzS : z ∈ S <;> by_cases hzH : z ∈ H
        · exfalso; exact hz (by simp [hzS, hzH])
        · simp [hzS, hzH]
        · simp [hzS, hzH]
        · exfalso; exact hz (by simp [hzS, hzH])
      rw [hind1, one_mul, indicator_of_mem hz, Pi.one_apply, mul_one]
      have hsq : 0 ≤ ε * (‖g z‖ - (2 * ε)⁻¹) ^ 2 := by positivity
      have hexp : ε * (‖g z‖ - (2 * ε)⁻¹) ^ 2 = ε * ‖g z‖ ^ 2 - ‖g z‖ + (4 * ε)⁻¹ := by
        field_simp [hε_pos.ne']; ring
      linarith
    · have hind0 : S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z =
          H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z := Classical.not_not.mp hz
      rw [hind0, sub_self, abs_zero, zero_mul, indicator_of_notMem hz, mul_zero, add_zero]
      positivity
  have h1_rhs : Integrable (fun z ↦ ε * ‖g z‖ ^ 2) γ := hg2_int.const_mul ε
  have h2_rhs : Integrable (fun z ↦ (4 * ε)⁻¹ * Δ.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) γ :=
    ((integrable_const (1 : ℝ)).indicator hΔ_meas).const_mul (4 * ε)⁻¹
  have hbound : ‖∫ z, ((q⁻¹ * S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z -
      (q⁻¹ * H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z) ∂γ‖ ≤
      q⁻¹ * (ε * M + (4 * ε)⁻¹ * γ.real Δ) := by
    calc ‖∫ z, ((q⁻¹ * S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z -
          (q⁻¹ * H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z) ∂γ‖
        ≤ ∫ z, ‖(q⁻¹ * S.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z -
            (q⁻¹ * H.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • g z‖ ∂γ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, q⁻¹ * (ε * ‖g z‖ ^ 2 + (4 * ε)⁻¹ * Δ.indicator (1 : EuclideanSpace ℝ ι → ℝ) z) ∂γ :=
          integral_mono (hS_int.sub hH_int).norm ((h1_rhs.add h2_rhs).const_mul q⁻¹) hpt
      _ = q⁻¹ * (ε * M + (4 * ε)⁻¹ * γ.real Δ) := by
          rw [integral_const_mul, integral_add h1_rhs h2_rhs, integral_const_mul,
            integral_const_mul, integral_indicator_one hΔ_meas]
  have hΔ_term : (q⁻¹ / (4 * ε)) * γ.real Δ < η / 2 := by
    rwa [lt_div_iff₀' hcoef_pos] at ht
  have hexp_rhs : q⁻¹ * (ε * M + (4 * ε)⁻¹ * γ.real Δ) =
      q⁻¹ * (ε * M) + (q⁻¹ / (4 * ε)) * γ.real Δ := by ring
  linarith

/-- Asymptotic truncated first moment: under the hypotheses of `tendsto_perturbed_threshold`, the
conditional expectation of `z` over `perturbedHalfSpace (e t) (K t) (α_t t)` differs from
`(-lambdaScore q) • e t` by `o(1)`. -/
theorem tendsto_perturbed_first_moment {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {e : α → EuclideanSpace ℝ ι} {K : α → Matrix ι ι ℝ} {α_t : α → ℝ}
    (he : ∀ᶠ t in l, ‖e t‖ = 1)
    (hK : Filter.Tendsto (fun t ↦ ‖K t‖) l (nhds 0))
    (hmass : ∀ᶠ t in l,
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        (perturbedHalfSpace (e t) (K t) (α_t t)) = q) :
    Filter.Tendsto
      (fun t ↦
        (∫ z, (q⁻¹ * (perturbedHalfSpace (e t) (K t) (α_t t)).indicator
            (1 : EuclideanSpace ℝ ι → ℝ) z) • z
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))) -
          (-lambdaScore q) • e t)
      l (nhds 0) := by
  have hg_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ z)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := IsGaussian.integrable_fun_id
  refine (tendsto_perturbed_moment_diff hq he hK hmass hg_int
    (integrable_stdGaussian_norm_pow 2)).congr' ?_
  filter_upwards [he] with t het
  rw [integral_halfSpaceEvent_smul het hq]

/-- Asymptotic truncated second moment: under the hypotheses of `tendsto_perturbed_threshold`, the
conditional expectation of `z zᵀ` over `perturbedHalfSpace (e t) (K t) (α_t t)` differs from
`I - (alphaQuantile q * lambdaScore q) • (e t)(e t)ᵀ` by `o(1)`. -/
theorem tendsto_perturbed_second_moment {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {e : α → EuclideanSpace ℝ ι} {K : α → Matrix ι ι ℝ} {α_t : α → ℝ}
    (he : ∀ᶠ t in l, ‖e t‖ = 1)
    (hK : Filter.Tendsto (fun t ↦ ‖K t‖) l (nhds 0))
    (hmass : ∀ᶠ t in l,
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        (perturbedHalfSpace (e t) (K t) (α_t t)) = q) :
    Filter.Tendsto
      (fun t ↦
        (∫ z, (q⁻¹ * (perturbedHalfSpace (e t) (K t) (α_t t)).indicator
            (1 : EuclideanSpace ℝ ι → ℝ) z) • Matrix.vecMulVec z.ofLp z.ofLp
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))) -
          (1 - (alphaQuantile q * lambdaScore q) • Matrix.vecMulVec (e t).ofLp (e t).ofLp))
      l (nhds 0) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hg_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ Matrix.vecMulVec z.ofLp z.ofLp) γ :=
    (integrable_stdGaussian_norm_pow 2).mono' continuous_vecMulVec_ofLp.aestronglyMeasurable
      (ae_of_all _ fun z ↦ opNorm_vecMulVec_le z)
  have hg2_int : Integrable
      (fun z : EuclideanSpace ℝ ι ↦ ‖Matrix.vecMulVec z.ofLp z.ofLp‖ ^ 2) γ := by
    refine (integrable_stdGaussian_norm_pow 4).mono'
      (continuous_vecMulVec_ofLp.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_vecMulVec_le z) 2
  refine (tendsto_perturbed_moment_diff hq he hK hmass hg_int hg2_int).congr' ?_
  filter_upwards [he] with t het
  rw [integral_halfSpaceEvent_vecMulVec het hq]

end Papers.arxiv_2606_17523
