module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_29835.EdgeworthCosine
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Edgeworth Remainder Decomposition and Tail, Central, and Decay Bounds

Formalizes standardized cumulant/moment ratios (`cumulantRatio`, `absMomentRatio`,
`absMomentRatio_mono_prod`), Edgeworth terms (`edgeworthRemainder`, `edgeworthUpperUm`,
`edgeworthUm`, `edgeworthLambda5'`--`7'`, `edgeworthLambda1`--`4`), remainder splitting
(`edgeworthRemainder_le_lambda1_add_lambda2`, `lambda1_le_lambda3_add_lambda4`), and Appendix E
bounds (`lemma_omega2`, `lemma_omega3`, `lemma_omega4`) from `arXiv:2606.29835v1`.

Source: `arxiv_sections/06_theory.tex`, `arxiv_sections/08_appendix.tex`.
Source discrepancies: See `README.md#formalization-notes` Item 3 (explicit threshold regime $0
\le c$ and
$c\sqrt{\log m} \le \pi B_m$ in `lemma_omega3` and `lemma_omega4`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Standardized cumulant and absolute moment ratios -/
section CumulantMoments

/-- Standardized $r$-th cumulant ratio $\lambda_r = \kappa_r / \kappa_2^{r/2}$ for
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$. -/
def cumulantRatio (r : ℕ) (σ : ℝ) : ℝ := cumulant (Int.cast : ℤ → ℝ) r
  (discreteGaussianMeasure 0 σ) / cumulant (Int.cast : ℤ → ℝ) 2
  (discreteGaussianMeasure 0 σ) ^ ((r : ℝ) / 2)
lemma cumulantRatio_def : cumulantRatio = fun (r : ℕ) (σ : ℝ) ↦ cumulant (Int.cast : ℤ → ℝ) r
  (discreteGaussianMeasure 0 σ) / cumulant (Int.cast : ℤ → ℝ) 2
  (discreteGaussianMeasure 0 σ) ^ ((r : ℝ) / 2) := rfl
@[simp] lemma cumulantRatio_apply (r : ℕ) (σ : ℝ) : cumulantRatio r σ =
  cumulant (Int.cast : ℤ → ℝ) r (discreteGaussianMeasure 0 σ) / cumulant (Int.cast : ℤ → ℝ) 2
  (discreteGaussianMeasure 0 σ) ^ ((r : ℝ) / 2) := rfl
/-- Standardized $r$-th absolute moment ratio $K_r = \mathbb{E}|X_1|^r / \kappa_2^{r/2}$ for
$\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$. -/
def absMomentRatio (r : ℕ) (σ : ℝ) : ℝ := (∫ k : ℤ, |(k : ℝ)| ^ r ∂discreteGaussianMeasure 0 σ) /
  cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ ((r : ℝ) / 2)
lemma absMomentRatio_def : absMomentRatio = fun (r : ℕ) (σ : ℝ) ↦
  (∫ k : ℤ, |(k : ℝ)| ^ r ∂discreteGaussianMeasure 0 σ) / cumulant (Int.cast : ℤ → ℝ) 2
  (discreteGaussianMeasure 0 σ) ^ ((r : ℝ) / 2) := rfl
@[simp] lemma absMomentRatio_apply (r : ℕ) (σ : ℝ) : absMomentRatio r σ =
  (∫ k : ℤ, |(k : ℝ)| ^ r ∂discreteGaussianMeasure 0 σ) / cumulant (Int.cast : ℤ → ℝ) 2
  (discreteGaussianMeasure 0 σ) ^ ((r : ℝ) / 2) := rfl
private lemma abs_pow_two_mul (x : ℝ) (p : ℕ) : |x| ^ (2 * p) = x ^ (2 * p) := by
  rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (even_two_mul p) x)]
private lemma integrable_abs_pow_dgauss (σ : ℝ) (r : ℕ) :
    Integrable (fun k : ℤ ↦ |(k : ℝ)| ^ r) (discreteGaussianMeasure 0 σ) := by
  simpa only [Real.norm_eq_abs, abs_pow] using
    (integrable_pow_intCast_discreteGaussianMeasure 0 σ r).norm
/-- For `σ > 0`, $\kappa_2(\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)) = \mathbb{E}[X_1^2]$. -/
theorem cumulant_two_discreteGaussian {σ : ℝ} (hσ : 0 < σ) : cumulant (Int.cast : ℤ → ℝ) 2
    (discreteGaussianMeasure 0 σ) = ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 σ := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  rw [cumulant_two_eq_centralMoment (by simp)]
  simp only [centralMoment, integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast 0 hσ
    (m := 0) (by norm_num), Pi.pow_apply, Pi.sub_apply, sub_zero]
/-- For `σ > 0`, $\kappa_2(\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)) > 0$. -/
theorem cumulant_two_discreteGaussian_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  rw [cumulant_two_eq_variance (by simp)]; exact variance_pos_discreteGaussianMeasure hσ
private lemma cumulant_two_discreteGaussian_nonneg (σ : ℝ) :
    0 ≤ cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) := by
  by_cases hσ : 0 < σ
  · exact (cumulant_two_discreteGaussian_pos hσ).le
  · simp [discreteGaussianMeasure_of_nonpos 0 (not_lt.mp hσ)]
/-- For `σ > 0`, $\kappa_4(\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)) = \mathbb{E}[X_1^4] -
3\kappa_2^2$. -/
theorem cumulant_four_discreteGaussian {σ : ℝ} (hσ : 0 < σ) : cumulant (Int.cast : ℤ → ℝ) 4
    (discreteGaussianMeasure 0 σ) = (∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 σ) - 3 *
    cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ 2 := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  rw [cumulant_four_eq_centralMoment (by simp), ← cumulant_two_eq_centralMoment (by simp)]
  simp only [centralMoment, integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast 0 hσ
    (m := 0) (by norm_num), Pi.pow_apply, Pi.sub_apply, sub_zero]
/-- For `σ > 0`, the standardized fourth cumulant $\lambda_4$ is strictly positive. -/
theorem cumulantRatio_four_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cumulantRatio 4 σ := by
  rw [cumulantRatio_apply]; exact div_pos (cumulant_four_pos_discreteGaussianMeasure hσ)
    (Real.rpow_pos_of_pos (cumulant_two_discreteGaussian_pos hσ) _)
/-- Every standardized absolute moment ratio $K_r$ is nonnegative. -/
theorem absMomentRatio_nonneg (r : ℕ) (σ : ℝ) : 0 ≤ absMomentRatio r σ := by
  rw [absMomentRatio_apply]; exact div_nonneg (integral_nonneg fun _ ↦ by positivity)
    (Real.rpow_nonneg (cumulant_two_discreteGaussian_nonneg σ) _)
/-- For `σ > 0`, $K_2(\sigma) = 1$. -/
theorem absMomentRatio_two_eq_one {σ : ℝ} (hσ : 0 < σ) : absMomentRatio 2 σ = 1 := by
  have hpos := cumulant_two_discreteGaussian_pos hσ
  rw [absMomentRatio_apply, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  simp_rw [sq_abs]; rw [← cumulant_two_discreteGaussian hσ, div_self hpos.ne']
/-- For `σ > 0`, $K_4(\sigma) = \lambda_4(\sigma) + 3$. -/
theorem absMomentRatio_four_eq {σ : ℝ} (hσ : 0 < σ) :
    absMomentRatio 4 σ = cumulantRatio 4 σ + 3 := by
  have hpos := cumulant_two_discreteGaussian_pos hσ
  rw [absMomentRatio_apply, cumulantRatio_apply]
  simp_rw [show ∀ k : ℤ, |(k : ℝ)| ^ 4 = (k : ℝ) ^ 4 from fun k ↦ abs_pow_two_mul k 2]
  rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast,
    cumulant_four_discreteGaussian hσ]; field_simp [hpos.ne']; ring
private lemma absMomentRatio_even_eq (σ : ℝ) (p : ℕ) : absMomentRatio (2 * p) σ =
    (∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 σ) /
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ p := by
  rw [absMomentRatio_apply, show ((2 * p : ℕ) : ℝ) / 2 = (p : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  simp_rw [show ∀ k : ℤ, |(k : ℝ)| ^ (2 * p) = (k : ℝ) ^ (2 * p) from fun k ↦ abs_pow_two_mul k p]
/-- **Moment-ratio product inequality**: for `σ > 0` and `k, l : ℕ`,
$K_k(\sigma) K_l(\sigma) \le K_{k+l}(\sigma)$ via $(|X|^k - |Y|^k)(|X|^l - |Y|^l) \ge 0$. -/
theorem absMomentRatio_mono_prod {σ : ℝ} (hσ : 0 < σ) (k l : ℕ) :
    absMomentRatio k σ * absMomentRatio l σ ≤ absMomentRatio (k + l) σ := by
  let μ := discreteGaussianMeasure 0 σ
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  let f (r : ℕ) (x : ℤ) : ℝ := |(x : ℝ)| ^ r
  have hi (r : ℕ) : Integrable (f r) μ := integrable_abs_pow_dgauss σ r
  have hdiff : 0 ≤ ∫ p : ℤ × ℤ, (f (k + l) p.1 + f (k + l) p.2 - (f k p.1 * f l p.2 + f l p.1
      * f k p.2)) ∂(μ.prod μ) := integral_nonneg fun p ↦ by
    rw [show f (k + l) p.1 + f (k + l) p.2 - (f k p.1 * f l p.2 + f l p.1 * f k p.2) =
      (f k p.1 - f k p.2) * (f l p.1 - f l p.2) by dsimp [f]; simp only [pow_add]; ring]
    rcases le_total |(p.1 : ℝ)| |(p.2 : ℝ)| with h | h <;>
      [refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_; refine mul_nonneg ?_ ?_] <;>
      simp only [sub_nonpos, sub_nonneg, f] <;> exact pow_le_pow_left₀ (abs_nonneg _) h _
  have hlhs : ∫ p : ℤ × ℤ, (f (k + l) p.1 + f (k + l) p.2) ∂(μ.prod μ) =
      2 * ∫ x : ℤ, f (k + l) x ∂μ := by
    rw [integral_add ((hi _).comp_fst μ) ((hi _).comp_snd μ), integral_fun_fst,
      integral_fun_snd, probReal_univ, one_smul]; ring
  have hrhs : ∫ p : ℤ × ℤ, (f k p.1 * f l p.2 + f l p.1 * f k p.2) ∂(μ.prod μ) =
      2 * ((∫ x : ℤ, f k x ∂μ) * (∫ x : ℤ, f l x ∂μ)) := by
    rw [integral_add ((hi k).mul_prod (hi l)) ((hi l).mul_prod (hi k)), integral_prod_mul,
      integral_prod_mul]; ring
  have hsub : ∫ p : ℤ × ℤ, (f (k + l) p.1 + f (k + l) p.2 -
        (f k p.1 * f l p.2 + f l p.1 * f k p.2)) ∂(μ.prod μ) =
      (∫ p : ℤ × ℤ, (f (k + l) p.1 + f (k + l) p.2) ∂(μ.prod μ)) -
        ∫ p : ℤ × ℤ, (f k p.1 * f l p.2 + f l p.1 * f k p.2) ∂(μ.prod μ) :=
    integral_sub (((hi _).comp_fst μ).add ((hi _).comp_snd μ))
      (((hi k).mul_prod (hi l)).add ((hi l).mul_prod (hi k)))
  rw [hsub, hlhs, hrhs] at hdiff
  have hκ := cumulant_two_discreteGaussian_pos hσ
  rw [absMomentRatio_apply, absMomentRatio_apply, absMomentRatio_apply, show ((k + l : ℕ) : ℝ) /
    2 = (k : ℝ) / 2 + (l : ℝ) / 2 by push_cast; ring, Real.rpow_add hκ, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
private lemma absMomentRatio_mul_two_le {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    absMomentRatio k σ ≤ absMomentRatio (k + 2) σ := by
  have h := absMomentRatio_mono_prod hσ k 2; rwa [absMomentRatio_two_eq_one hσ, mul_one] at h

end CumulantMoments

/-! ### Edgeworth remainder and Appendix E integral definitions -/
section EdgeworthDefs

/-- Local Edgeworth approximation error $R_m(y)$ for $S_m = \frac{1}{B_m} \sum_{i=1}^m X_i$. -/
def edgeworthRemainder (m : ℕ) (σ y : ℝ) : ℝ := |(Measure.pi fun _ : Fin m ↦
  discreteGaussianMeasure 0 σ).real {x : Fin m → ℤ | (∑ i : Fin m, (x i : ℝ)) / stdScale m σ = y}
  - (1 / stdScale m σ) * (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 + cumulantRatio 4
  σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))|
lemma edgeworthRemainder_def : edgeworthRemainder = fun (m : ℕ) (σ y : ℝ) ↦ |(Measure.pi fun _ :
  Fin m ↦ discreteGaussianMeasure 0 σ).real {x : Fin m → ℤ | (∑ i : Fin m, (x i : ℝ)) /
  stdScale m σ = y} - (1 / stdScale m σ) * (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
  (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))| := rfl
@[simp] lemma edgeworthRemainder_apply (m : ℕ) (σ y : ℝ) : edgeworthRemainder m σ y =
  |(Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ).real {x : Fin m → ℤ | (∑ i : Fin m,
  (x i : ℝ)) / stdScale m σ = y} - (1 / stdScale m σ) * (Real.exp (-y ^ 2 / 2) / Real.sqrt
  (2 * Real.pi)) * (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))| := rfl
/-- Uniform upper bound $U^m(c)$ on $|f_{X_1}(\zeta / B_m) - 1|$ over $[0, c\sqrt{\log m}]$. -/
def edgeworthUpperUm (m : ℕ) (σ c : ℝ) : ℝ := c ^ 2 * (Real.log m / (2 * (m : ℝ))) + c ^ 4 *
  (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 + c ^ 6 * (absMomentRatio 6 σ / 720) *
  (Real.log m / (m : ℝ)) ^ 3
lemma edgeworthUpperUm_def : edgeworthUpperUm = fun (m : ℕ) (σ c : ℝ) ↦ c ^ 2 * (Real.log m /
  (2 * (m : ℝ))) + c ^ 4 * (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 + c ^ 6 *
  (absMomentRatio 6 σ / 720) * (Real.log m / (m : ℝ)) ^ 3 := rfl
@[simp] lemma edgeworthUpperUm_apply (m : ℕ) (σ c : ℝ) : edgeworthUpperUm m σ c = c ^ 2 *
  (Real.log m / (2 * (m : ℝ))) + c ^ 4 * (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 +
  c ^ 6 * (absMomentRatio 6 σ / 720) * (Real.log m / (m : ℝ)) ^ 3 := rfl
/-- Pointwise quadratic remainder bound $U_m(\zeta)$ for $m |f_{X_1}(\zeta / B_m) - 1|^2$. -/
def edgeworthUm (m : ℕ) (σ ζ : ℝ) : ℝ := absMomentRatio 4 σ * ζ ^ 4 / (4 * (m : ℝ)) +
  absMomentRatio 6 σ * ζ ^ 6 / (24 * (m : ℝ) ^ 2) + absMomentRatio 8 σ * ζ ^ 8 / (320 * (m : ℝ)
  ^ 3) + absMomentRatio 10 σ * ζ ^ 10 / (8640 * (m : ℝ) ^ 4) + absMomentRatio 12 σ * ζ ^ 12 /
  (518400 * (m : ℝ) ^ 5)
lemma edgeworthUm_def : edgeworthUm = fun (m : ℕ) (σ ζ : ℝ) ↦ absMomentRatio 4 σ * ζ ^ 4 / (4 *
  (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 / (24 * (m : ℝ) ^ 2) + absMomentRatio 8 σ * ζ ^ 8 / (320 *
  (m : ℝ) ^ 3) + absMomentRatio 10 σ * ζ ^ 10 / (8640 * (m : ℝ) ^ 4) + absMomentRatio 12 σ *
  ζ ^ 12 / (518400 * (m : ℝ) ^ 5) := rfl
@[simp] lemma edgeworthUm_apply (m : ℕ) (σ ζ : ℝ) : edgeworthUm m σ ζ = absMomentRatio 4 σ *
  ζ ^ 4 / (4 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 / (24 * (m : ℝ) ^ 2) + absMomentRatio 8 σ *
  ζ ^ 8 / (320 * (m : ℝ) ^ 3) + absMomentRatio 10 σ * ζ ^ 10 / (8640 * (m : ℝ) ^ 4) +
  absMomentRatio 12 σ * ζ ^ 12 / (518400 * (m : ℝ) ^ 5) := rfl
/-- Linear error term $\Lambda_5'(m, \sigma, c, \zeta)$ in `lemma:omega3`. -/
def edgeworthLambda5' (m : ℕ) (σ c ζ : ℝ) : ℝ := ζ ^ 4 / (8 * (m : ℝ)) * (1 / (1 -
  edgeworthUpperUm m σ c) ^ 2 + 1) + absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) + (1 / (1 -
  edgeworthUpperUm m σ c) ^ 2) * (absMomentRatio 6 σ * ζ ^ 6 / (48 * (m : ℝ) ^ 2) + absMomentRatio
  8 σ * ζ ^ 8 / (640 * (m : ℝ) ^ 3) + absMomentRatio 10 σ * ζ ^ 10 / (17280 * (m : ℝ) ^ 4) +
  absMomentRatio 12 σ * ζ ^ 12 / (1036800 * (m : ℝ) ^ 5))
lemma edgeworthLambda5'_def : edgeworthLambda5' = fun (m : ℕ) (σ c ζ : ℝ) ↦ ζ ^ 4 / (8 * (m : ℝ))
  * (1 / (1 - edgeworthUpperUm m σ c) ^ 2 + 1) + absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2)
  + (1 / (1 - edgeworthUpperUm m σ c) ^ 2) * (absMomentRatio 6 σ * ζ ^ 6 / (48 * (m : ℝ) ^ 2) +
  absMomentRatio 8 σ * ζ ^ 8 / (640 * (m : ℝ) ^ 3) + absMomentRatio 10 σ * ζ ^ 10 / (17280 *
  (m : ℝ) ^ 4) + absMomentRatio 12 σ * ζ ^ 12 / (1036800 * (m : ℝ) ^ 5)) := rfl
@[simp] lemma edgeworthLambda5'_apply (m : ℕ) (σ c ζ : ℝ) : edgeworthLambda5' m σ c ζ = ζ ^ 4 /
  (8 * (m : ℝ)) * (1 / (1 - edgeworthUpperUm m σ c) ^ 2 + 1) + absMomentRatio 6 σ * ζ ^ 6 / (720 *
  (m : ℝ) ^ 2) + (1 / (1 - edgeworthUpperUm m σ c) ^ 2) * (absMomentRatio 6 σ * ζ ^ 6 / (48 *
  (m : ℝ) ^ 2) + absMomentRatio 8 σ * ζ ^ 8 / (640 * (m : ℝ) ^ 3) + absMomentRatio 10 σ * ζ ^ 10 /
  (17280 * (m : ℝ) ^ 4) + absMomentRatio 12 σ * ζ ^ 12 / (1036800 * (m : ℝ) ^ 5)) := rfl
/-- Quadratic error term $\Lambda_6'(m, \sigma, c, \zeta)$ in `lemma:omega3`. -/
def edgeworthLambda6' (m : ℕ) (σ c ζ : ℝ) : ℝ := (1 / 2) * (absMomentRatio 4 σ * ζ ^ 4 /
  (24 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) + edgeworthUm m σ ζ / (2 *
  (1 - edgeworthUpperUm m σ c) ^ 2)) ^ 2
lemma edgeworthLambda6'_def : edgeworthLambda6' = fun (m : ℕ) (σ c ζ : ℝ) ↦ (1 / 2) *
  (absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2)
  + edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)) ^ 2 := rfl
@[simp] lemma edgeworthLambda6'_apply (m : ℕ) (σ c ζ : ℝ) : edgeworthLambda6' m σ c ζ = (1 / 2) *
  (absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2)
  + edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)) ^ 2 := rfl
/-- Cubic remainder term $\Lambda_7'(m, \sigma, c, \zeta)$ in `lemma:omega3`. -/
def edgeworthLambda7' (m : ℕ) (σ c ζ : ℝ) : ℝ := (1 / 6) * Real.exp (c ^ 4 * absMomentRatio 4 σ /
  24 * (Real.log m ^ 2 / (m : ℝ)) + c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^
  2) + edgeworthUm m σ (c * Real.sqrt (Real.log m)) / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)) *
  (absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2)
  + edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)) ^ 3
lemma edgeworthLambda7'_def : edgeworthLambda7' = fun (m : ℕ) (σ c ζ : ℝ) ↦ (1 / 6) * Real.exp
  (c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) + c ^ 6 * absMomentRatio 6 σ / 720
  * (Real.log m ^ 3 / (m : ℝ) ^ 2) + edgeworthUm m σ (c * Real.sqrt (Real.log m)) / (2 * (1 -
  edgeworthUpperUm m σ c) ^ 2)) * (absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) + absMomentRatio 6
  σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) + edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)) ^
  3 := rfl
@[simp] lemma edgeworthLambda7'_apply (m : ℕ) (σ c ζ : ℝ) : edgeworthLambda7' m σ c ζ = (1 / 6) *
  Real.exp (c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) + c ^ 6 * absMomentRatio
  6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) + edgeworthUm m σ (c * Real.sqrt (Real.log m)) / (2 *
  (1 - edgeworthUpperUm m σ c) ^ 2)) * (absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) +
  absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) + edgeworthUm m σ ζ / (2 * (1 -
  edgeworthUpperUm m σ c) ^ 2)) ^ 3 := rfl
/-- Bounded-frequency error integral $\Lambda_1$ on $[0, \pi B_m]$. -/
def edgeworthLambda1 (m : ℕ) (σ : ℝ) : ℝ := (1 / (Real.pi * stdScale m σ)) * ∫ ζ in (0 : ℝ)..
  (Real.pi * stdScale m σ), |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 *
  (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ) ^ m).re|
lemma edgeworthLambda1_def : edgeworthLambda1 = fun (m : ℕ) (σ : ℝ) ↦ (1 / (Real.pi *
  stdScale m σ)) * ∫ ζ in (0 : ℝ)..(Real.pi * stdScale m σ), |Real.exp (-ζ ^ 2 / 2) * (1 +
  cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ)
  : ℂ) ^ m).re| := rfl
@[simp] lemma edgeworthLambda1_apply (m : ℕ) (σ : ℝ) : edgeworthLambda1 m σ = (1 / (Real.pi *
  stdScale m σ)) * ∫ ζ in (0 : ℝ)..(Real.pi * stdScale m σ), |Real.exp (-ζ ^ 2 / 2) * (1 +
  cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ)
  : ℂ) ^ m).re| := rfl
/-- High-frequency Edgeworth tail integral $\Lambda_2$ on $(\pi B_m, \infty)$. -/
def edgeworthLambda2 (m : ℕ) (σ y : ℝ) : ℝ := (1 / (Real.pi * stdScale m σ)) * ‖∫ ζ in Ioi
  (Real.pi * stdScale m σ), Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ)) * Complex.exp (-(ζ : ℂ) ^
  2 / 2) * (1 + (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ)))‖
lemma edgeworthLambda2_def : edgeworthLambda2 = fun (m : ℕ) (σ y : ℝ) ↦ (1 / (Real.pi *
  stdScale m σ)) * ‖∫ ζ in Ioi (Real.pi * stdScale m σ), Complex.exp (-Complex.I * (ζ : ℂ) *
  (y : ℂ)) * Complex.exp (-(ζ : ℂ) ^ 2 / 2) * (1 + (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 / (24 *
  (m : ℂ)))‖ := rfl
@[simp] lemma edgeworthLambda2_apply (m : ℕ) (σ y : ℝ) : edgeworthLambda2 m σ y = (1 / (Real.pi *
  stdScale m σ)) * ‖∫ ζ in Ioi (Real.pi * stdScale m σ), Complex.exp (-Complex.I * (ζ : ℂ) *
  (y : ℂ)) * Complex.exp (-(ζ : ℂ) ^ 2 / 2) * (1 + (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 / (24 *
  (m : ℂ)))‖ := rfl
/-- Central-region Edgeworth error integral $\Lambda_3$ on $[0, c\sqrt{\log m}]$. -/
def edgeworthLambda3 (m : ℕ) (σ c : ℝ) : ℝ := (1 / (Real.pi * stdScale m σ)) * ∫ ζ in (0 : ℝ)..
  (c * Real.sqrt (Real.log m)), |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 *
  (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ) ^ m).re|
lemma edgeworthLambda3_def : edgeworthLambda3 = fun (m : ℕ) (σ c : ℝ) ↦ (1 / (Real.pi *
  stdScale m σ)) * ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), |Real.exp (-ζ ^ 2 / 2) * (1 +
  cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ)
  : ℂ) ^ m).re| := rfl
@[simp] lemma edgeworthLambda3_apply (m : ℕ) (σ c : ℝ) : edgeworthLambda3 m σ c = (1 / (Real.pi *
  stdScale m σ)) * ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), |Real.exp (-ζ ^ 2 / 2) * (1 +
  cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ)
  : ℂ) ^ m).re| := rfl
/-- Intermediate-frequency Edgeworth error integral $\Lambda_4$ on $[c\sqrt{\log m}, \pi B_m]$. -/
def edgeworthLambda4 (m : ℕ) (σ c : ℝ) : ℝ := (1 / (Real.pi * stdScale m σ)) * ∫ ζ in
  (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ), |Real.exp (-ζ ^ 2 / 2) * (1 +
  cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ)
  : ℂ) ^ m).re|
lemma edgeworthLambda4_def : edgeworthLambda4 = fun (m : ℕ) (σ c : ℝ) ↦ (1 / (Real.pi *
  stdScale m σ)) * ∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ), |Real.exp (-ζ ^
  2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ /
  stdScale m σ : ℝ) : ℂ) ^ m).re| := rfl
@[simp] lemma edgeworthLambda4_apply (m : ℕ) (σ c : ℝ) : edgeworthLambda4 m σ c = (1 / (Real.pi *
  stdScale m σ)) * ∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ), |Real.exp (-ζ ^
  2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ /
  stdScale m σ : ℝ) : ℂ) ^ m).re| := rfl

end EdgeworthDefs

/-! ### Fourier remainder splitting and `lemma:omega2` -/
section FourierSplitting

private lemma integrable_abs_pow_mul_exp_neg_half_sq (n : ℕ) :
    Integrable fun x : ℝ ↦ |x| ^ n * Real.exp (-x ^ 2 / 2) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ |x| ^ n * Real.exp (-x ^ 2 / 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))).congr_fun
      (fun x hx ↦ by dsimp only; rw [Real.rpow_natCast, abs_of_pos hx]; ring_nf)
      measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hIoi
private lemma integrable_edgeworth_kernel (m : ℕ) (σ : ℝ) : Integrable fun ζ : ℝ ↦
    Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) := by
  have h0 : Integrable fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) := by
    simpa using integrable_abs_pow_mul_exp_neg_half_sq 0
  have h4 : Integrable fun ζ : ℝ ↦ ζ ^ 4 * Real.exp (-ζ ^ 2 / 2) :=
    (integrable_abs_pow_mul_exp_neg_half_sq 4).congr (Eventually.of_forall fun ζ ↦ by
      dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, abs_pow_two_mul ζ 2])
  exact (h0.add (h4.const_mul (cumulantRatio 4 σ / (24 * (m : ℝ))))).congr
    (Eventually.of_forall fun ζ ↦ by simp only [Pi.add_apply]; ring)
private lemma edgeworth_cexp_norm_eq (m : ℕ) (σ y ζ : ℝ) : Complex.exp (-Complex.I * (ζ : ℂ) *
    (y : ℂ)) * Complex.exp (-(ζ : ℂ) ^ 2 / 2) * (1 + (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 /
    (24 * (m : ℂ))) = Complex.exp (((-(ζ * y) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-ζ ^ 2 / 2) *
    (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) : ℝ) : ℂ) := by
  rw [mul_assoc, show Complex.exp (-(ζ : ℂ) ^ 2 / 2) = ((Real.exp (-ζ ^ 2 / 2) : ℝ) : ℂ) by
      rw [show -(ζ : ℂ) ^ 2 / 2 = ((-ζ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp],
    show -Complex.I * (ζ : ℂ) * (y : ℂ) = ((-(ζ * y) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  push_cast; ring
private lemma integrable_edgeworth_fourier_c (m : ℕ) (σ y : ℝ) : Integrable fun ζ : ℝ ↦
    Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ)) * Complex.exp (-(ζ : ℂ) ^ 2 / 2) * (1 +
    (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ))) :=
  (integrable_edgeworth_kernel m σ).abs.mono' (by fun_prop) (Eventually.of_forall fun ζ ↦ by
    rw [edgeworth_cexp_norm_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs])
private lemma continuous_edgeworth_diff (m : ℕ) {σ : ℝ} (hσ : 0 < σ) : Continuous fun ζ : ℝ ↦
    |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) -
      (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ) ^ m).re| :=
  (((by fun_prop : Continuous fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4
    / (24 * (m : ℝ)))).sub (Complex.continuous_re.comp
      (((differentiable_discreteGaussianCharFun hσ).continuous.comp
        (Complex.continuous_ofReal.comp (continuous_id.div_const _))).pow m))).abs)
private lemma charFun_eq_ofReal_re (σ t : ℝ) : discreteGaussianCharFun σ (t : ℂ) =
    (((discreteGaussianCharFun σ (t : ℂ)).re : ℝ) : ℂ) :=
  Complex.ext rfl (discreteGaussianCharFun_im_eq_zero σ t)
private lemma charFun_re_pow_eq (m : ℕ) (σ t : ℝ) :
    (discreteGaussianCharFun σ (t : ℂ) ^ m).re = (discreteGaussianCharFun σ (t : ℂ)).re ^ m := by
  conv_lhs => rw [charFun_eq_ofReal_re σ t, ← Complex.ofReal_pow, Complex.ofReal_re]
/-- **Remainder decomposition (`R_m ≤ Λ_1 + Λ_2`)**: for `m ≥ 1`, `σ > 0`, and $y = k / B_m$,
`edgeworthRemainder m σ y ≤ edgeworthLambda1 m σ + edgeworthLambda2 m σ y`. -/
theorem edgeworthRemainder_le_lambda1_add_lambda2 {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (k : ℤ) : edgeworthRemainder m σ ((k : ℝ) / stdScale m σ) ≤
      edgeworthLambda1 m σ + edgeworthLambda2 m σ ((k : ℝ) / stdScale m σ) := by
  let B := stdScale m σ; let y := (k : ℝ) / B; let lam4 := cumulantRatio 4 σ; let a := Real.pi * B
  let g : ℝ → ℝ := fun ζ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + lam4 * ζ ^ 4 / (24 * (m : ℝ)))
  let f : ℝ → ℝ := fun ζ ↦ (discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ) ^ m).re
  let Gc : ℝ → ℂ := fun ζ ↦ Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ)) *
    Complex.exp (-(ζ : ℂ) ^ 2 / 2) * (1 + (lam4 : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ)))
  have hB : 0 < B := stdScale_pos hm hσ
  have hGc_re (ζ : ℝ) : (Gc ζ).re = Real.cos (ζ * y) * g ζ := by
    dsimp only [Gc, g]; rw [edgeworth_cexp_norm_eq, Complex.re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  have hFc_re (ζ : ℝ) : (Complex.exp (-Complex.I * (ζ : ℂ) * (((k : ℝ) / stdScale m σ : ℝ) : ℂ)) *
      discreteGaussianCharFun σ ((ζ : ℂ) / (stdScale m σ : ℂ)) ^ m).re = Real.cos (ζ * y) * f ζ
      := by
    have hpow : discreteGaussianCharFun σ ((ζ : ℂ) / (stdScale m σ : ℂ)) ^ m =
        ((f ζ : ℝ) : ℂ) := by
      dsimp only [f, B]; rw [← Complex.ofReal_div, charFun_re_pow_eq]
      conv_lhs => rw [charFun_eq_ofReal_re, ← Complex.ofReal_pow]
    rw [hpow, show Complex.exp (-Complex.I * (ζ : ℂ) * (((k : ℝ) / stdScale m σ : ℝ) : ℂ)) =
        Complex.exp (((-(ζ * y) : ℝ) : ℂ) * Complex.I) by dsimp [y, B]; congr 1; push_cast; ring,
      Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  have hint_c := integrable_edgeworth_fourier_c m σ y
  have hint_re : Integrable fun ζ ↦ (Gc ζ).re := Complex.reCLM.integrable_comp hint_c
  have hIic_eq : ∫ ζ in Iic (-a), (Gc ζ).re = ∫ ζ in Ioi a, (Gc ζ).re := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun ζ ↦ (Gc ζ).re) (Iic (-a))
    rw [show Neg.neg ⁻¹' Iic (-a) = Ici a by ext ζ; simp] at hmp
    rw [← hmp, integral_Ici_eq_integral_Ioi]; refine setIntegral_congr_fun measurableSet_Ioi
      fun ζ _ ↦ by rw [hGc_re, hGc_re]; dsimp only [g]; rw [neg_mul, Real.cos_neg, neg_sq]; ring_nf
  have hsplit_all : ∫ ζ : ℝ, (Gc ζ).re = (∫ ζ in (-a)..a, (Gc ζ).re) + 2 * ∫ ζ in Ioi a,
      (Gc ζ).re := by
    linarith [intervalIntegral.integral_Iic_add_Ioi (b := a) hint_re.integrableOn
      hint_re.integrableOn, intervalIntegral.integral_Iic_sub_Iic hint_re.integrableOn
      hint_re.integrableOn (a := -a) (b := a), hIic_eq]
  have hedge := congrArg (· / B) (eqn_edgeworth_fourier_general hm y lam4)
  change (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-y ^ 2 / 2) * (1 + lam4 / (24 * (m : ℝ)) *
      (3 - 6 * y ^ 2 + y ^ 4)) / B = (1 / (2 * Real.pi)) * (∫ ζ : ℝ, (Gc ζ).re) / B at hedge
  rw [edgeworthRemainder_apply, eqn_discrete_fourier_general hm hσ k, show (1 / B) *
      (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 + lam4 / (24 * (m : ℝ)) *
      (3 - 6 * y ^ 2 + y ^ 4)) = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-y ^ 2 / 2) *
      (1 + lam4 / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4)) / B by ring, hedge, show
      (1 / (2 * Real.pi)) * (∫ ζ : ℝ, (Gc ζ).re) / B = (1 / (2 * Real.pi * B)) * ∫ ζ : ℝ,
      (Gc ζ).re by ring]
  simp_rw [hFc_re]; rw [show -Real.pi * B = -a by dsimp [a]; ring, show Real.pi * B = a by rfl,
    hsplit_all]
  have hint_Gf : IntervalIntegrable (fun ζ ↦ Real.cos (ζ * y) * g ζ) volume (-a) a :=
    (hint_re.congr (Eventually.of_forall hGc_re)).intervalIntegrable
  have hint_Ff : IntervalIntegrable (fun ζ ↦ Real.cos (ζ * y) * f ζ) volume (-a) a :=
    ((by fun_prop : Continuous fun ζ : ℝ ↦ Real.cos (ζ * y)).mul (Complex.continuous_re.comp
      (((differentiable_discreteGaussianCharFun hσ).continuous.comp
        (Complex.continuous_ofReal.comp (continuous_id.div_const _))).pow m))).intervalIntegrable
      _ _
  have hdiff_int : (∫ ζ in (-a)..a, Real.cos (ζ * y) * f ζ) - ((∫ ζ in (-a)..a, (Gc ζ).re) +
      2 * ∫ ζ in Ioi a, (Gc ζ).re) = (∫ ζ in (-a)..a, Real.cos (ζ * y) * (f ζ - g ζ)) -
      2 * ∫ ζ in Ioi a, (Gc ζ).re := by
    simp_rw [hGc_re, mul_sub]; rw [intervalIntegral.integral_sub hint_Ff hint_Gf]; ring
  rw [← mul_sub, hdiff_int, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi * B))]
  have hcont_abs := continuous_edgeworth_diff m hσ; have ha_nn : 0 ≤ a := by positivity
  have habs_mid : |∫ ζ in (-a)..a, Real.cos (ζ * y) * (f ζ - g ζ)| ≤
      2 * ∫ ζ in (0 : ℝ)..a, |g ζ - f ζ| := by
    have hle : |∫ ζ in (-a)..a, Real.cos (ζ * y) * (f ζ - g ζ)| ≤ ∫ ζ in (-a)..a, |g ζ - f ζ| :=
      (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith) ((hint_Ff.sub hint_Gf).congr_ae
          (Eventually.of_forall fun ζ ↦ by dsimp only; ring) |>.abs) (hcont_abs.intervalIntegrable
          (μ := volume) _ _) fun ζ _ ↦ by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    have hneg : ∫ ζ in (-a)..0, |g ζ - f ζ| = ∫ ζ in (0 : ℝ)..a, |g ζ - f ζ| := by
      have hc := intervalIntegral.integral_comp_neg (fun ζ : ℝ ↦ |g ζ - f ζ|) (a := 0) (b := a)
      simp only [neg_zero] at hc; rw [← hc]; refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
      have hf_even : f (-ζ) = f ζ := by
        dsimp only [f]; rw [neg_div, Complex.ofReal_neg, discreteGaussianCharFun_neg]
      dsimp only [g]; rw [hf_even, neg_sq, show (-ζ) ^ 4 = ζ ^ 4 by ring]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (μ := volume) (-a) 0)
      (hcont_abs.intervalIntegrable (μ := volume) 0 a)]
  have h2abs : |2 * ∫ ζ in Ioi a, (Gc ζ).re| ≤ 2 * ‖∫ ζ in Ioi a, Gc ζ‖ := by
    rw [abs_mul, abs_of_pos two_pos, show (∫ ζ in Ioi a, (Gc ζ).re) = (∫ ζ in Ioi a, Gc ζ).re by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_c.integrableOn]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
  have hmul := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add habs_mid h2abs))
    (by positivity : 0 ≤ 1 / (2 * Real.pi * B))
  rw [edgeworthLambda1_apply, edgeworthLambda2_apply]
  refine hmul.trans_eq ?_; dsimp only [a, B, g, f, Gc, y, lam4]; ring
/-- Splitting of $\Lambda_1$ into $\Lambda_3 + \Lambda_4$. -/
theorem lambda1_le_lambda3_add_lambda4 (m : ℕ) (σ c : ℝ) :
    edgeworthLambda1 m σ ≤ edgeworthLambda3 m σ c + edgeworthLambda4 m σ c := by
  have hcont : Continuous fun ζ : ℝ ↦ |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 /
      (24 * (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ) ^ m).re| := by
    by_cases hσ : 0 < σ
    · exact continuous_edgeworth_diff m hσ
    · simp_rw [discreteGaussianCharFun_of_nonpos (not_lt.mp hσ)]; fun_prop
  rw [edgeworthLambda1_apply, edgeworthLambda3_apply, edgeworthLambda4_apply, ← mul_add]
  exact le_of_eq (congrArg _ (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (c * Real.sqrt (Real.log m)))
    (hcont.intervalIntegrable (μ := volume) (c * Real.sqrt (Real.log m))
      (Real.pi * stdScale m σ))).symm)
/-- **Tail integral bound (`lemma:omega2`)**: for `m ≥ 1`, `σ > 0`, and `y : ℝ`,
$\Lambda_2(m, \sigma, y) \le \frac{1}{\pi B_m} \int_{\pi B_m}^\infty e^{-\zeta^2/2}
(1 + \frac{\lambda_4 \zeta^4}{24 m})\,d\zeta$. -/
theorem lemma_omega2 {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    edgeworthLambda2 m σ y ≤ (1 / (Real.pi * stdScale m σ)) * ∫ ζ in Ioi (Real.pi * stdScale m σ),
      Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) := by
  have hB := stdScale_pos hm hσ; have hlam := cumulantRatio_four_pos hσ
  rw [edgeworthLambda2_apply]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
    fun ζ _ ↦ ?_)
  have hnn : 0 ≤ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (by positivity))
  rw [edgeworth_cexp_norm_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hnn]

end FourierSplitting

/-! ### Central-region Taylor error bound (`lemma:omega3`) -/
section Omega3

private lemma nonneg_of_deriv {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦
    (hd t).continuousAt.continuousWithinAt) (fun t _ ↦
      (hd t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
        rw [(hd t).deriv]; exact hf' t (interior_subset ht)) (by simp : (0 : ℝ) ∈ Ici 0) hx hx)
private lemma abs_integral_zero_le_pow {f : ℝ → ℝ} {C x : ℝ} (n : ℕ)
    (hf : ContinuousOn f (uIcc 0 x)) (hb : ∀ t ∈ uIcc 0 x, |f t| ≤ C * |t| ^ n) :
    |∫ t in (0 : ℝ)..x, f t| ≤ C * |x| ^ (n + 1) / (n + 1) := by
  have hint : IntegrableOn (fun t ↦ C * |t - 0| ^ n) (Set.uIoc 0 x) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ C * |t - 0| ^ n).intervalIntegrable 0 x).def'
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (setIntegral_mono_on
    hf.norm.intervalIntegrable.def' hint measurableSet_uIoc fun t ht ↦ by
      simpa only [Real.norm_eq_abs, sub_zero] using hb t (uIoc_subset_uIcc ht))).trans_eq
    (by rw [integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, ← mul_div_assoc])
private lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
private lemma cos_taylor6_bounds (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x
    ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t ∧
      Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    simpa only [Real.cos_abs, sq_abs, abs_pow_two_mul x 2, abs_pow_two_mul x 3] using
      h |x| (abs_nonneg x)
  intro t ht
  have h4 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y :=
    nonneg_of_deriv (by simp) (fun u ↦ (((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2
      u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u))
      (fun u hu ↦ by norm_num [pow_one]; linarith [Real.sin_ge_sub_cube hu]) hy
  have h5 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y :=
    nonneg_of_deriv (by simp) (fun u ↦ (((hasDerivAt_id' u).sub ((hasDerivAt_pow 3
      u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u))
      (fun u hu ↦ by norm_num [pow_one]; linarith [h4 u hu]) hy
  have h6 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) :=
    nonneg_of_deriv (by simp) (fun u ↦ (Real.hasDerivAt_cos u).sub ((((hasDerivAt_const u 1).sub
      ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
      ((hasDerivAt_pow 6 u).div_const 720))) (fun u hu ↦ by
        norm_num [pow_one]; linarith [h5 u hu]) hy
  exact ⟨by linarith [h6 t ht], by linarith [h4 t ht]⟩
private lemma log_one_add_sub_abs_le {M u : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) (hu : |u| ≤ M) :
    |Real.log (1 + u) - u| ≤ u ^ 2 / (2 * (1 - M) ^ 2) := by
  have h1M : 0 < 1 - M := sub_pos.mpr hM1
  have hsub : uIcc 0 u ⊆ Icc (-M) M := uIcc_subset_Icc ⟨by linarith, by linarith⟩ (abs_le.mp hu)
  have hpos : ∀ t ∈ uIcc 0 u, 0 < 1 + t := fun t ht ↦ by linarith [(hsub ht).1, hM1]
  have hderiv : ∀ t ∈ uIcc 0 u, HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - x) (-t / (1 + t)) t :=
    fun t ht ↦ ((((hasDerivAt_id' t).const_add 1).log (hpos t ht).ne').sub
      (hasDerivAt_id' t)).congr_deriv (by field_simp [(hpos t ht).ne']; ring)
  have hcont : ContinuousOn (fun t : ℝ ↦ -t / (1 + t)) (uIcc 0 u) :=
    continuousOn_id.neg.div (continuousOn_const.add continuousOn_id) fun t ht ↦ (hpos t ht).ne'
  rw [show Real.log (1 + u) - u = ∫ t in (0 : ℝ)..u, (-t / (1 + t)) by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm]
  refine (abs_integral_zero_le_pow (C := 1 / (1 - M) ^ 2) (x := u) 1 hcont fun t ht ↦ by
    rw [abs_div, abs_neg, abs_of_pos (hpos t ht)]
    calc |t| / (1 + t) ≤ |t| / (1 - M) := div_le_div_of_nonneg_left (abs_nonneg t) h1M
          (by linarith [(hsub ht).1])
      _ ≤ |t| / (1 - M) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg t) (sq_pos_of_pos h1M)
          (by nlinarith)
      _ = (1 / (1 - M) ^ 2) * |t| ^ 1 := by rw [pow_one]; ring).trans_eq ?_
  rw [sq_abs]; field_simp [h1M.ne']; ring
private lemma exp_sub_quad_abs_le {B w : ℝ} (hB : 0 ≤ B) (hw : |w| ≤ B) :
    |Real.exp w - (1 + w + w ^ 2 / 2)| ≤ Real.exp B * |w| ^ 3 / 6 := by
  have h1 {x : ℝ} (hx : |x| ≤ B) : |Real.exp x - 1| ≤ Real.exp B * |x| := by
    have hsub := uIcc_subset_Icc ⟨by linarith, hB⟩ (abs_le.mp hx)
    rw [show Real.exp x - 1 = ∫ t in (0 : ℝ)..x, Real.exp t by
      simp [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_exp t)
        (Real.continuous_exp.intervalIntegrable 0 x)]]
    refine (abs_integral_zero_le_pow (C := Real.exp B) (x := x) 0 Real.continuous_exp.continuousOn
      fun t ht ↦ ?_).trans_eq (by simp)
    rw [pow_zero, mul_one, abs_of_pos (Real.exp_pos t)]; exact Real.exp_le_exp.mpr (hsub ht).2
  have h2 {x : ℝ} (hx : |x| ≤ B) : |Real.exp x - (1 + x)| ≤ Real.exp B * |x| ^ 2 / 2 := by
    have hsub := uIcc_subset_Icc ⟨by linarith, hB⟩ (abs_le.mp hx)
    rw [show Real.exp x - (1 + x) = ∫ t in (0 : ℝ)..x, (Real.exp t - 1) by
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        (Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).const_add 1))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp t - 1).intervalIntegrable 0 x)).symm]
    refine (abs_integral_zero_le_pow (C := Real.exp B) (x := x) 1 ((by fun_prop : Continuous fun
      t : ℝ ↦ Real.exp t - 1).continuousOn) fun t ht ↦ ?_).trans_eq (by norm_num)
    rw [pow_one]; exact h1 (abs_le.mpr (hsub ht))
  have hsub := uIcc_subset_Icc ⟨by linarith, hB⟩ (abs_le.mp hw)
  have hd : ∀ t ∈ uIcc 0 w,
      HasDerivAt (fun y : ℝ ↦ Real.exp y - (1 + y + y ^ 2 / 2)) (Real.exp t - (1 + t)) t :=
    fun t _ ↦ ((Real.hasDerivAt_exp t).sub (((hasDerivAt_id' t).const_add 1).add
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)
  rw [show Real.exp w - (1 + w + w ^ 2 / 2) = ∫ t in (0 : ℝ)..w, (Real.exp t - (1 + t)) by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun
      t : ℝ ↦ Real.exp t - (1 + t)).intervalIntegrable 0 w)).symm]
  refine (abs_integral_zero_le_pow (C := Real.exp B / 2) (x := w) 2 ((by fun_prop : Continuous
    fun t : ℝ ↦ Real.exp t - (1 + t)).continuousOn) fun t ht ↦ ?_).trans_eq (by norm_num; ring)
  simpa [mul_div_assoc, div_mul_eq_mul_div] using h2 (abs_le.mpr (hsub ht))
private lemma integral_cos_sin_discreteGaussian {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (discreteGaussianCharFun σ (t : ℂ)).re = ∫ k : ℤ, Real.cos (t * (k : ℝ))
      ∂discreteGaussianMeasure 0 σ ∧ (0 : ℝ) = ∫ k : ℤ, Real.sin (t * (k : ℝ))
      ∂discreteGaussianMeasure 0 σ := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hcf := discreteGaussianCharFun_real_eq_charFun hσ t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)] at hcf
  have hpt (k : ℤ) : Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have hint : Integrable (fun k : ℤ ↦ Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I))
      (discreteGaussianMeasure 0 σ) := Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun k ↦ by rw [hpt, Complex.norm_exp_ofReal_mul_I])
  refine ⟨?_, ?_⟩
  · have hre := congrArg Complex.re hcf
    rwa [show (∫ k : ℤ, Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I)
          ∂discreteGaussianMeasure 0 σ).re = ∫ k : ℤ, Real.cos (t * (k : ℝ))
          ∂discreteGaussianMeasure 0 σ by
      simpa only [Complex.reCLM_apply, hpt, Complex.exp_ofReal_mul_I_re] using
        (Complex.reCLM.integral_comp_comm hint).symm] at hre
  · have him0 := discreteGaussianCharFun_im_eq_zero σ t
    rw [hcf, show (∫ k : ℤ, Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I)
          ∂discreteGaussianMeasure 0 σ).im = ∫ k : ℤ, Real.sin (t * (k : ℝ))
          ∂discreteGaussianMeasure 0 σ by
      simpa only [Complex.imCLM_apply, hpt, Complex.exp_ofReal_mul_I_im] using
        (Complex.imCLM.integral_comp_comm hint).symm] at him0
    exact him0.symm
private lemma charFun_re_sub_one_bounds {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (ζ : ℝ) :
    let r := (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ)).re
    let a2 := ζ ^ 2 / (2 * (m : ℝ)); let a4 := absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ) ^ 2)
    let a6 := absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 3)
    (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ) ^ m).re = r ^ m ∧
      0 < r ∧ -a2 + a4 - a6 ≤ r - 1 ∧ r - 1 ≤ -a2 + a4 := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  let t := ζ / stdScale m σ; let r := (discreteGaussianCharFun σ (t : ℂ)).re
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hB_sq : stdScale m σ ^ 2 = (m : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2
      (discreteGaussianMeasure 0 σ) := by
    rw [stdScale_apply, Real.sq_sqrt (mul_nonneg hm_pos.le (variance_nonneg _ _)),
      cumulant_two_eq_variance (by simp)]
  have ha_even (p : ℕ) (d : ℝ) : (t ^ (2 * p) / d) * ∫ k : ℤ, (k : ℝ) ^ (2 * p)
      ∂discreteGaussianMeasure 0 σ = absMomentRatio (2 * p) σ * ζ ^ (2 * p) / (d * (m : ℝ) ^ p)
      := by
    rw [absMomentRatio_even_eq σ p]; dsimp only [t]
    rw [div_pow, show stdScale m σ ^ (2 * p) = (stdScale m σ ^ 2) ^ p by ring, hB_sq, mul_pow]
    field_simp [hm_pos.ne', hκ2_pos.ne']
  have ha2 := ha_even 1 2
  rw [mul_one, pow_one, absMomentRatio_two_eq_one hσ, one_mul] at ha2
  have hcos_int : Integrable (fun k : ℤ ↦ Real.cos (t * (k : ℝ)))
      (discreteGaussianMeasure 0 σ) := Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun k ↦ by simpa using Real.abs_cos_le_one (t * (k : ℝ)))
  have hu_eq : r - 1 = ∫ k : ℤ, (Real.cos (t * (k : ℝ)) - 1) ∂discreteGaussianMeasure 0 σ := by
    dsimp only [r]; rw [(integral_cos_sin_discreteGaussian hσ t).1,
      integral_sub hcos_int (integrable_const 1), integral_const, probReal_univ, one_smul]
  have hi2 := integrable_pow_intCast_discreteGaussianMeasure 0 σ 2
  have hi4 := integrable_pow_intCast_discreteGaussianMeasure 0 σ 4
  have hi6 := integrable_pow_intCast_discreteGaussianMeasure 0 σ 6
  have hi24 : Integrable (fun k : ℤ ↦ -(t ^ 2 / 2) * (k : ℝ) ^ 2 + (t ^ 4 / 24) * (k : ℝ) ^ 4)
      (discreteGaussianMeasure 0 σ) := (hi2.const_mul _).add (hi4.const_mul _)
  have h24_val : ∫ k : ℤ, (-(t ^ 2 / 2) * (k : ℝ) ^ 2 + (t ^ 4 / 24) * (k : ℝ) ^ 4)
      ∂discreteGaussianMeasure 0 σ =
      -(ζ ^ 2 / (2 * (m : ℝ))) + absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ) ^ 2) := by
    rw [integral_add (hi2.const_mul _) (hi4.const_mul _), integral_const_mul, integral_const_mul,
      neg_mul, ha2, show (4 : ℕ) = 2 * 2 from rfl, ha_even 2 24]
  have hu_lo : -(ζ ^ 2 / (2 * (m : ℝ))) + absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ) ^ 2) -
      absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 3) ≤ r - 1 := by
    have hl : ∫ k : ℤ, ((-(t ^ 2 / 2) * (k : ℝ) ^ 2 + (t ^ 4 / 24) * (k : ℝ) ^ 4) -
        (t ^ 6 / 720) * (k : ℝ) ^ 6) ∂discreteGaussianMeasure 0 σ ≤ r - 1 := by
      rw [hu_eq]; refine integral_mono (hi24.sub (hi6.const_mul _))
        (hcos_int.sub (integrable_const 1)) fun k ↦ ?_
      have hb := (cos_taylor6_bounds (t * (k : ℝ))).1; rw [mul_pow, mul_pow, mul_pow] at hb
      linarith
    rw [integral_sub hi24 (hi6.const_mul _), integral_const_mul, h24_val,
      show (6 : ℕ) = 2 * 3 from rfl, ha_even 3 720] at hl; exact hl
  have hu_hi : r - 1 ≤ -(ζ ^ 2 / (2 * (m : ℝ))) +
      absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ) ^ 2) := by
    rw [← h24_val, hu_eq]
    refine integral_mono (hcos_int.sub (integrable_const 1)) hi24 fun k ↦ ?_
    have hb := (cos_taylor6_bounds (t * (k : ℝ))).2; rw [mul_pow, mul_pow] at hb; linarith
  exact ⟨charFun_re_pow_eq m σ t, discreteGaussianCharFun_re_pos hσ t, hu_lo, hu_hi⟩
/-- **Central-region bound (`lemma:omega3`)**: for `m ≥ 1`, `σ > 0`, `c ≥ 0`, and $U^m(c) < 1$,
$\Lambda_3(m, \sigma, c) \le \frac{1}{\pi B_m} \int_0^{c\sqrt{\log m}} e^{-\zeta^2/2}
(\Lambda_5' + \Lambda_6' + \Lambda_7')\,d\zeta$. -/
theorem lemma_omega3 {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 ≤ c)
    (hUm : edgeworthUpperUm m σ c < 1) : edgeworthLambda3 m σ c ≤ (1 / (Real.pi * stdScale m σ)) *
      ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
        (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ + edgeworthLambda7' m σ c ζ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  let Z := c * Real.sqrt (Real.log m); have hZ_nn : 0 ≤ Z := mul_nonneg hc (Real.sqrt_nonneg _)
  have hk4 := absMomentRatio_nonneg 4 σ; have hk6 := absMomentRatio_nonneg 6 σ
  have hk8 := absMomentRatio_nonneg 8 σ; have hk10 := absMomentRatio_nonneg 10 σ
  have hk12 := absMomentRatio_nonneg 12 σ
  have hUm_nn : 0 ≤ edgeworthUpperUm m σ c := by rw [edgeworthUpperUm_apply]; positivity
  have hden_pos : 0 < 1 - edgeworthUpperUm m σ c := sub_pos.mpr hUm
  have h1_4 : 1 ≤ absMomentRatio 4 σ := by
    have h := absMomentRatio_mono_prod hσ 2 2; rwa [absMomentRatio_two_eq_one hσ, mul_one] at h
  have h4_6 := absMomentRatio_mul_two_le hσ 4; have h6_8 := absMomentRatio_mul_two_le hσ 6
  have h44_8 : absMomentRatio 4 σ ^ 2 ≤ absMomentRatio 8 σ := by
    rw [sq]; exact absMomentRatio_mono_prod hσ 4 4
  have h46_10 := absMomentRatio_mono_prod hσ 4 6
  have h66_12 : absMomentRatio 6 σ ^ 2 ≤ absMomentRatio 12 σ := by
    rw [sq]; exact absMomentRatio_mono_prod hσ 6 6
  have hpt : ∀ ζ ∈ Icc (0 : ℝ) Z, |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 *
      (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ) ^ m).re| ≤ Real.exp
      (-ζ ^ 2 / 2) * (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ +
      edgeworthLambda7' m σ c ζ) := by
    rintro ζ ⟨hζ0, hζZ⟩
    have hζ_sq : ζ ^ 2 ≤ c ^ 2 * Real.log m := by
      simpa only [Z, mul_pow, Real.sq_sqrt hlog_nn] using pow_le_pow_left₀ hζ0 hζZ 2
    have hζ4 : ζ ^ 4 ≤ c ^ 4 * Real.log m ^ 2 := by nlinarith [sq_nonneg ζ, hζ_sq]
    have hζ6 : ζ ^ 6 ≤ c ^ 6 * Real.log m ^ 3 := by nlinarith [pow_nonneg hζ0 4, hζ_sq, hζ4]
    obtain ⟨hr_eq, hr_pos, hu_lo, hu_hi⟩ := charFun_re_sub_one_bounds hm hσ ζ
    let r := (discreteGaussianCharFun σ ((ζ / stdScale m σ : ℝ) : ℂ)).re; let u := r - 1
    let a2 := ζ ^ 2 / (2 * (m : ℝ)); let a4 := absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ) ^ 2)
    let a6 := absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 3)
    have ⟨ha2_nn, ha4_nn, ha6_nn⟩ : 0 ≤ a2 ∧ 0 ≤ a4 ∧ 0 ≤ a6 :=
      ⟨by positivity, by positivity, by positivity⟩
    have ⟨hu_lo', hu_hi'⟩ : -a2 + a4 - a6 ≤ u ∧ u ≤ -a2 + a4 := ⟨hu_lo, hu_hi⟩
    have hu_abs : |u| ≤ a2 + a4 + a6 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha_Um : a2 + a4 + a6 ≤ edgeworthUpperUm m σ c := by
      rw [edgeworthUpperUm_apply, show c ^ 2 * (Real.log m / (2 * (m : ℝ))) + c ^ 4 *
          (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 + c ^ 6 * (absMomentRatio 6 σ /
          720) * (Real.log m / (m : ℝ)) ^ 3 = (c ^ 2 * Real.log m) / (2 * (m : ℝ)) +
          absMomentRatio 4 σ * (c ^ 4 * Real.log m ^ 2) / (24 * (m : ℝ) ^ 2) + absMomentRatio 6 σ
          * (c ^ 6 * Real.log m ^ 3) / (720 * (m : ℝ) ^ 3) by ring]
      dsimp only [a2, a4, a6]; gcongr
    have hlog := log_one_add_sub_abs_le hUm_nn hUm (hu_abs.trans ha_Um)
    let δ := Real.log (1 + u) - u; let w := (m : ℝ) * Real.log (1 + u) + ζ ^ 2 / 2
    have hrm_eq : r ^ m = Real.exp (-ζ ^ 2 / 2) * Real.exp w := by
      rw [show r = 1 + u by dsimp [u]; ring, ← Real.rpow_natCast (1 + u) m,
        Real.rpow_def_of_pos (by linarith), ← Real.exp_add]; congr 1; dsimp [w]; ring
    have hw_eq : w = (m : ℝ) * a4 + (m : ℝ) * (u + a2 - a4) + (m : ℝ) * δ := by
      dsimp only [w, δ, a2]; field_simp [hm_pos.ne']; ring
    have hma4 : (m : ℝ) * a4 = cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) +
        ζ ^ 4 / (8 * (m : ℝ)) := by
      dsimp only [a4]; rw [absMomentRatio_four_eq hσ]; field_simp [hm_pos.ne']; ring
    have hmu_sq : (m : ℝ) * u ^ 2 ≤ ζ ^ 4 / (4 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 /
        (24 * (m : ℝ) ^ 2) + absMomentRatio 8 σ * ζ ^ 8 / (320 * (m : ℝ) ^ 3) +
        absMomentRatio 10 σ * ζ ^ 10 / (8640 * (m : ℝ) ^ 4) +
        absMomentRatio 12 σ * ζ ^ 12 / (518400 * (m : ℝ) ^ 5) := by
      calc (m : ℝ) * u ^ 2 = (m : ℝ) * |u| ^ 2 := by rw [sq_abs]
        _ ≤ (m : ℝ) * (a2 + a4 + a6) ^ 2 := by gcongr
        _ = ζ ^ 4 / (4 * (m : ℝ)) + absMomentRatio 4 σ * ζ ^ 6 / (24 * (m : ℝ) ^ 2) +
            (absMomentRatio 4 σ ^ 2 / 576 + absMomentRatio 6 σ / 720) * ζ ^ 8 / (m : ℝ) ^ 3 +
            (absMomentRatio 4 σ * absMomentRatio 6 σ) * ζ ^ 10 / (8640 * (m : ℝ) ^ 4) +
            absMomentRatio 6 σ ^ 2 * ζ ^ 12 / (518400 * (m : ℝ) ^ 5) := by
              dsimp only [a2, a4, a6]; field_simp [hm_pos.ne']; ring
        _ ≤ _ := by
              rw [show absMomentRatio 8 σ * ζ ^ 8 / (320 * (m : ℝ) ^ 3) =
                (absMomentRatio 8 σ / 320) * ζ ^ 8 / (m : ℝ) ^ 3 by ring]
              gcongr; linarith
    have hmu_Um : (m : ℝ) * u ^ 2 ≤ edgeworthUm m σ ζ := by
      rw [edgeworthUm_apply, show ζ ^ 4 / (4 * (m : ℝ)) = 1 * ζ ^ 4 / (4 * (m : ℝ)) by ring] at *
      linarith [show 1 * ζ ^ 4 / (4 * (m : ℝ)) ≤ absMomentRatio 4 σ * ζ ^ 4 / (4 * (m : ℝ)) by
        gcongr]
    have hma6 : (m : ℝ) * |u + a2 - a4| ≤ absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩ : |u + a2 - a4| ≤ a6)
        hm_pos.le).trans_eq (by dsimp only [a6]; field_simp [hm_pos.ne'])
    have hmdelta : (m : ℝ) * |δ| ≤ ((m : ℝ) * u ^ 2) / (2 * (1 - edgeworthUpperUm m σ c) ^ 2) :=
      by simpa only [δ, mul_div_assoc'] using mul_le_mul_of_nonneg_left hlog hm_pos.le
    have hw_lam5 : |w - cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))| ≤
        edgeworthLambda5' m σ c ζ := by
      rw [show w - cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) =
        ζ ^ 4 / (8 * (m : ℝ)) + (m : ℝ) * (u + a2 - a4) + (m : ℝ) * δ by rw [hw_eq, hma4]; ring]
      have htri := abs_add_three (ζ ^ 4 / (8 * (m : ℝ))) ((m : ℝ) * (u + a2 - a4)) ((m : ℝ) * δ)
      rw [abs_of_nonneg (by positivity : 0 ≤ ζ ^ 4 / (8 * (m : ℝ))), abs_mul, abs_of_pos hm_pos,
        abs_mul, abs_of_pos hm_pos] at htri
      have hdiv : ((m : ℝ) * u ^ 2) / (2 * (1 - edgeworthUpperUm m σ c) ^ 2) ≤
          edgeworthLambda5' m σ c ζ - ζ ^ 4 / (8 * (m : ℝ)) -
            absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) := by
        rw [edgeworthLambda5'_apply]
        refine (div_le_div_of_nonneg_right hmu_sq (by positivity)).trans_eq ?_
        field_simp [hden_pos.ne', hm_pos.ne']; ring
      linarith
    let W := absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) + absMomentRatio 6 σ * ζ ^ 6 /
      (720 * (m : ℝ) ^ 2) + edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)
    have hW_nn : 0 ≤ W := by dsimp only [W]; rw [edgeworthUm_apply]; positivity
    have hw_abs : |w| ≤ W := by
      have h1 : (m : ℝ) * a4 = absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) := by
        dsimp only [a4]; field_simp [hm_pos.ne']
      have h3 := hmdelta.trans (div_le_div_of_nonneg_right hmu_Um (by positivity))
      have htri := abs_add_three ((m : ℝ) * a4) ((m : ℝ) * (u + a2 - a4)) ((m : ℝ) * δ)
      rw [← hw_eq, abs_of_nonneg (mul_nonneg hm_pos.le ha4_nn), abs_mul, abs_of_pos hm_pos,
        abs_mul, abs_of_pos hm_pos] at htri; dsimp only [W]; linarith
    let Wtop := c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) +
      c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) +
      edgeworthUm m σ Z / (2 * (1 - edgeworthUpperUm m σ c) ^ 2)
    have hW_top : W ≤ Wtop := by
      dsimp only [W, Wtop]
      rw [show c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) =
          absMomentRatio 4 σ * (c ^ 4 * Real.log m ^ 2) / (24 * (m : ℝ)) by ring,
        show c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) =
          absMomentRatio 6 σ * (c ^ 6 * Real.log m ^ 3) / (720 * (m : ℝ) ^ 2) by ring,
        edgeworthUm_apply, edgeworthUm_apply]; gcongr
    have hexp := exp_sub_quad_abs_le (hW_nn.trans hW_top) (hw_abs.trans hW_top)
    have hlam6 : w ^ 2 / 2 ≤ edgeworthLambda6' m σ c ζ := by
      rw [edgeworthLambda6'_apply, show w ^ 2 / 2 = (1 / 2) * |w| ^ 2 by rw [sq_abs]; ring]
      gcongr
    have hlam7 : Real.exp Wtop * |w| ^ 3 / 6 ≤ edgeworthLambda7' m σ c ζ := by
      rw [edgeworthLambda7'_apply, show Real.exp Wtop * |w| ^ 3 / 6 =
        (1 / 6) * Real.exp Wtop * |w| ^ 3 by ring]; gcongr
    have hdiff_exp : |Real.exp w - (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))| ≤
        edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ + edgeworthLambda7' m σ c ζ := by
      rw [show Real.exp w - (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) =
        (w - cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) + w ^ 2 / 2 +
          (Real.exp w - (1 + w + w ^ 2 / 2)) by ring]
      have htri := abs_add_three (w - cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) (w ^ 2 / 2)
        (Real.exp w - (1 + w + w ^ 2 / 2))
      rw [abs_of_nonneg (by positivity : 0 ≤ w ^ 2 / 2)] at htri; linarith
    rw [hr_eq, hrm_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hdiff_exp (Real.exp_pos _).le
  have hB := stdScale_pos hm hσ; rw [edgeworthLambda3_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcontR : Continuous fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) *
      (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ + edgeworthLambda7' m σ c ζ) := by
    simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
      edgeworthUm_apply]; fun_prop
  exact intervalIntegral.integral_mono_on hZ_nn
    ((continuous_edgeworth_diff m hσ).intervalIntegrable 0 Z) (hcontR.intervalIntegrable 0 Z) hpt

end Omega3

/-! ### Shevtsova decay bound (`lemma:omega4`) -/
section Omega4

private lemma abs_sub_cube_le (a b : ℝ) : |a - b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 3).trans
    (by nlinarith [sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b])
private lemma discreteGaussianCharFun_re_sq_eq {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (discreteGaussianCharFun σ (t : ℂ)).re ^ 2 = ∫ p : ℤ × ℤ, Real.cos (t * ((p.1 : ℝ) -
      (p.2 : ℝ))) ∂(discreteGaussianMeasure 0 σ).prod (discreteGaussianMeasure 0 σ) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  obtain ⟨hre, him⟩ := integral_cos_sin_discreteGaussian hσ t
  have hcos : Integrable (fun k : ℤ ↦ Real.cos (t * (k : ℝ))) (discreteGaussianMeasure 0 σ) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun k ↦ by
      simpa using Real.abs_cos_le_one (t * (k : ℝ)))
  have hsin : Integrable (fun k : ℤ ↦ Real.sin (t * (k : ℝ))) (discreteGaussianMeasure 0 σ) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun k ↦ by
      simpa using Real.abs_sin_le_one (t * (k : ℝ)))
  rw [show (fun p : ℤ × ℤ ↦ Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ)))) = fun p : ℤ × ℤ ↦
      Real.cos (t * (p.1 : ℝ)) * Real.cos (t * (p.2 : ℝ)) + Real.sin (t * (p.1 : ℝ)) *
      Real.sin (t * (p.2 : ℝ)) by ext p; rw [mul_sub, Real.cos_sub],
    integral_add (hcos.mul_prod hcos) (hsin.mul_prod hsin),
    integral_prod_mul (fun k : ℤ ↦ Real.cos (t * (k : ℝ))) (fun k : ℤ ↦ Real.cos (t * (k : ℝ))),
    integral_prod_mul (fun k : ℤ ↦ Real.sin (t * (k : ℝ))) (fun k : ℤ ↦ Real.sin (t * (k : ℝ))),
    ← hre, ← him]; ring
private lemma charFun_pow_le_exp_shevtsova {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (discreteGaussianCharFun σ (t : ℂ)).re ^ m ≤ Real.exp (-(m : ℝ) * cumulant (Int.cast : ℤ → ℝ)
      2 (discreteGaussianMeasure 0 σ) * t ^ 2 / 2 + (m : ℝ) * shevtsovaB theta0 * 8 *
      (∫ k : ℤ, |(k : ℝ)| ^ 3 ∂discreteGaussianMeasure 0 σ) * |t| ^ 3 / 2) := by
  let μ := discreteGaussianMeasure 0 σ; have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hcos_int : Integrable (fun p : ℤ × ℤ ↦ Real.cos (t * ((p.1 : ℝ) - (p.2 : ℝ))))
      (μ.prod μ) := Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
        simpa using Real.abs_cos_le_one _)
  have hi1 : Integrable (fun k : ℤ ↦ (k : ℝ)) μ := by
    simpa only [pow_one] using integrable_pow_intCast_discreteGaussianMeasure 0 σ 1
  have hi2 := integrable_pow_intCast_discreteGaussianMeasure 0 σ 2
  have ha3 := integrable_abs_pow_dgauss σ 3
  have hsq_int : Integrable (fun p : ℤ × ℤ ↦ ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2) (μ.prod μ) :=
    (((hi2.comp_fst μ).sub ((hi1.mul_prod hi1).const_mul 2)).add (hi2.comp_snd μ)).congr
      (Eventually.of_forall fun p ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hcb_int : Integrable (fun p : ℤ × ℤ ↦ |(p.1 : ℝ) - (p.2 : ℝ)| ^ 3) (μ.prod μ) :=
    (((ha3.comp_fst μ).add (ha3.comp_snd μ)).const_mul 4).mono' (by fun_prop)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact abs_sub_cube_le (p.1 : ℝ) (p.2 : ℝ))
  have hlin1 : Integrable (fun p : ℤ × ℤ ↦
      1 - shevtsovaA theta0 * t ^ 2 * ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2) (μ.prod μ) :=
    (integrable_const 1).sub (hsq_int.const_mul _)
  have hle_prod : (discreteGaussianCharFun σ (t : ℂ)).re ^ 2 ≤ ∫ p : ℤ × ℤ, (1 - shevtsovaA
      theta0 * t ^ 2 * ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 + shevtsovaB theta0 * |t| ^ 3 * |(p.1 : ℝ) -
      (p.2 : ℝ)| ^ 3) ∂(μ.prod μ) := by
    rw [discreteGaussianCharFun_re_sq_eq hσ t]
    refine integral_mono hcos_int (hlin1.add (hcb_int.const_mul _)) fun p ↦ ?_
    have hc := lemma_cos ⟨le_rfl, theta0_mem_Ioo.2.le⟩ (t * ((p.1 : ℝ) - (p.2 : ℝ)))
    rw [mul_pow, abs_mul] at hc; linarith
  have hsq_val : ∫ p : ℤ × ℤ, ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 ∂(μ.prod μ) =
      2 * cumulant (Int.cast : ℤ → ℝ) 2 μ := by
    have hm1 : ∫ k : ℤ, (k : ℝ) ∂μ = 0 :=
      integral_intCast_discreteGaussianMeasure_of_two_mul_eq_intCast 0 hσ (m := 0) (by norm_num)
    have h12 : Integrable (fun p : ℤ × ℤ ↦ (p.1 : ℝ) ^ 2 - 2 * ((p.1 : ℝ) * (p.2 : ℝ)))
        (μ.prod μ) := (hi2.comp_fst μ).sub ((hi1.mul_prod hi1).const_mul 2)
    rw [show (fun p : ℤ × ℤ ↦ ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2) = fun p : ℤ × ℤ ↦
        ((p.1 : ℝ) ^ 2 - 2 * ((p.1 : ℝ) * (p.2 : ℝ))) + (p.2 : ℝ) ^ 2 by ext p; ring,
      integral_add h12 (hi2.comp_snd μ), integral_sub (hi2.comp_fst μ)
        ((hi1.mul_prod hi1).const_mul 2), integral_const_mul,
      integral_fun_fst (fun k : ℤ ↦ (k : ℝ) ^ 2), integral_fun_snd (fun k : ℤ ↦ (k : ℝ) ^ 2),
      integral_prod_mul (fun k : ℤ ↦ (k : ℝ)) (fun k : ℤ ↦ (k : ℝ)), probReal_univ, one_smul,
      hm1, ← cumulant_two_discreteGaussian hσ]; ring
  have hcb_val : ∫ p : ℤ × ℤ, |(p.1 : ℝ) - (p.2 : ℝ)| ^ 3 ∂(μ.prod μ) ≤
      8 * ∫ k : ℤ, |(k : ℝ)| ^ 3 ∂μ := by
    have ha3s : Integrable (fun p : ℤ × ℤ ↦ |(p.1 : ℝ)| ^ 3 + |(p.2 : ℝ)| ^ 3) (μ.prod μ) :=
      (ha3.comp_fst μ).add (ha3.comp_snd μ)
    have hl := integral_mono hcb_int (ha3s.const_mul 4) fun p ↦
      abs_sub_cube_le (p.1 : ℝ) (p.2 : ℝ)
    rw [integral_const_mul, integral_add (ha3.comp_fst μ) (ha3.comp_snd μ), integral_fun_fst
      (fun k : ℤ ↦ |(k : ℝ)| ^ 3), integral_fun_snd (fun k : ℤ ↦ |(k : ℝ)| ^ 3), probReal_univ,
      one_smul] at hl; linarith
  rw [integral_add hlin1 (hcb_int.const_mul _), integral_sub (integrable_const 1)
    (hsq_int.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, hsq_val, shevtsovaA_theta0] at hle_prod
  have hmul_cb := mul_le_mul_of_nonneg_left hcb_val (mul_nonneg shevtsovaB_theta0_pos.le
    (by positivity : 0 ≤ |t| ^ 3))
  have hexp1 : (discreteGaussianCharFun σ (t : ℂ)).re ^ 2 ≤ Real.exp (-cumulant (Int.cast : ℤ → ℝ)
      2 μ * t ^ 2 + shevtsovaB theta0 * 8 * (∫ k : ℤ, |(k : ℝ)| ^ 3 ∂μ) * |t| ^ 3) :=
    (by linarith : (discreteGaussianCharFun σ (t : ℂ)).re ^ 2 ≤ (-cumulant (Int.cast : ℤ → ℝ) 2
      μ * t ^ 2 + shevtsovaB theta0 * 8 * (∫ k : ℤ, |(k : ℝ)| ^ 3 ∂μ) * |t| ^ 3) + 1).trans
      (Real.add_one_le_exp _)
  have hpowm : ((discreteGaussianCharFun σ (t : ℂ)).re ^ m) ^ 2 ≤ (Real.exp (-(m : ℝ) * cumulant
      (Int.cast : ℤ → ℝ) 2 μ * t ^ 2 / 2 + (m : ℝ) * shevtsovaB theta0 * 8 * (∫ k : ℤ, |(k : ℝ)| ^
      3 ∂μ) * |t| ^ 3 / 2)) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hexp1 m).trans_eq
      (by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring)
  have hr_nn : 0 ≤ (discreteGaussianCharFun σ (t : ℂ)).re ^ m :=
    pow_nonneg (discreteGaussianCharFun_re_pos hσ t).le m
  nlinarith [Real.exp_pos (-(m : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2 μ * t ^ 2 / 2 +
    (m : ℝ) * shevtsovaB theta0 * 8 * (∫ k : ℤ, |(k : ℝ)| ^ 3 ∂μ) * |t| ^ 3 / 2)]
/-- **Decay-region bound (`lemma:omega4`)**: for `m ≥ 1`, `σ > 0`, `c ≥ 0`, and
$c\sqrt{\log m} \le \pi B_m$, $\Lambda_4(m, \sigma, c)$ is bounded by the Edgeworth tail integral
on $[c\sqrt{\log m}, \pi B_m]$ plus the Shevtsova exponential decay term. -/
theorem lemma_omega4 {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 ≤ c)
    (hcb : c * Real.sqrt (Real.log m) ≤ Real.pi * stdScale m σ) : edgeworthLambda4 m σ c ≤
      ((1 / (Real.pi * stdScale m σ)) * ∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi *
        stdScale m σ), Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
      Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^
        3)) * 8 * c ^ 3 * absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ))) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  let B := stdScale m σ; let a := c * Real.sqrt (Real.log m); let b := Real.pi * B
  have hB : 0 < B := stdScale_pos hm hσ; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hB_sq : B ^ 2 = (m : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) := by
    dsimp only [B]; rw [stdScale_apply, Real.sq_sqrt (mul_nonneg hm_pos.le (variance_nonneg _ _)),
      cumulant_two_eq_variance (by simp)]
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have ha_nn : 0 ≤ a := mul_nonneg hc (Real.sqrt_nonneg _)
  let E := Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 *
    theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)))
  have hf_bound : ∀ ζ ∈ Icc a b, |(discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ) ^ m).re| ≤ E := by
    intro ζ hζ
    have hanti := (discreteGaussianCharFun_strictAntiOn_Icc hσ).antitoneOn
      ⟨div_nonneg ha_nn hB.le, (div_le_iff₀ hB).mpr hcb⟩
      ⟨div_nonneg (ha_nn.trans hζ.1) hB.le, (div_le_iff₀ hB).mpr hζ.2⟩
      (div_le_div_of_nonneg_right hζ.1 hB.le)
    have hpow_le : (discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ)).re ^ m ≤
        (discreteGaussianCharFun σ ((a / B : ℝ) : ℂ)).re ^ m :=
      pow_le_pow_left₀ (discreteGaussianCharFun_re_pos hσ _).le hanti m
    have hshev := charFun_pow_le_exp_shevtsova (m := m) hσ (a / B)
    have hB_cubed : B ^ 3 = ((m : ℝ) * Real.sqrt m) * cumulant (Int.cast : ℤ → ℝ) 2
        (discreteGaussianMeasure 0 σ) ^ ((3 : ℝ) / 2) := by
      have hr1 : Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ)) ^ 3 =
          cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ2_pos.le]; norm_num
      dsimp only [B]; rw [stdScale_apply, Real.sqrt_mul hm_pos.le, mul_pow,
        ← cumulant_two_eq_variance (by simp), show Real.sqrt (m : ℝ) ^ 3 = (m : ℝ) * Real.sqrt m
        by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt hm_pos.le], hr1]
    have hr_log : Real.sqrt (Real.log m) ^ 3 / Real.sqrt m = (Real.log m ^ 3 / (m : ℝ)) ^
        (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlog_nn,
        mul_comm, Real.rpow_mul hlog_nn, Real.rpow_natCast,
        ← Real.div_rpow (pow_nonneg hlog_nn 3) hm_pos.le]
    have hexp_eq : -(m : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) *
          (a / B) ^ 2 / 2 + (m : ℝ) * shevtsovaB theta0 * 8 * (∫ k : ℤ, |(k : ℝ)| ^ 3
          ∂discreteGaussianMeasure 0 σ) * |a / B| ^ 3 / 2 = -c ^ 2 / 2 * Real.log m +
          ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
            absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)) := by
      have ht1 : -(m : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) *
          (a / B) ^ 2 / 2 = -c ^ 2 / 2 * Real.log m := by
        dsimp only [a]; rw [div_pow, hB_sq, mul_pow, Real.sq_sqrt hlog_nn]
        field_simp [hm_pos.ne', hκ2_pos.ne']
      rw [ht1]; congr 1
      rw [abs_of_nonneg (div_nonneg ha_nn hB.le), shevtsovaB_theta0, absMomentRatio_apply,
        show ((3 : ℕ) : ℝ) / 2 = (3 : ℝ) / 2 by norm_num, div_pow, hB_cubed,
        show a ^ 3 = c ^ 3 * Real.sqrt (Real.log m) ^ 3 by dsimp only [a]; rw [mul_pow], ← hr_log]
      have hκ_rpow : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ ((3 : ℝ) / 2) ≠
          0 := (Real.rpow_pos_of_pos hκ2_pos _).ne'
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne', hκ_rpow]
    rw [charFun_re_pow_eq, abs_of_nonneg (pow_nonneg (discreteGaussianCharFun_re_pos hσ _).le m)]
    exact hpow_le.trans (hshev.trans_eq (congrArg Real.exp hexp_eq))
  have hlam4 := (cumulantRatio_four_pos hσ).le
  have hcontG : Continuous fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 /
      (24 * (m : ℝ))) := by fun_prop
  have hmono : ∫ ζ in a..b, |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 *
      (m : ℝ))) - (discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ) ^ m).re| ≤ (∫ ζ in a..b, Real.exp
      (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) + (b - a) * E := by
    have hm' := intervalIntegral.integral_mono_on hcb
      ((continuous_edgeworth_diff m hσ).intervalIntegrable (μ := volume) a b)
      ((hcontG.add continuous_const).intervalIntegrable (μ := volume) a b) fun ζ hζ ↦ by
        refine (abs_sub _ _).trans (add_le_add ?_ (hf_bound ζ hζ))
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (by
          positivity)))]
    change _ ≤ ∫ ζ in a..b, (Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 *
      (m : ℝ))) + E) at hm'
    rw [intervalIntegral.integral_add (hcontG.intervalIntegrable (μ := volume) a b)
      (continuous_const.intervalIntegrable (μ := volume) a b), intervalIntegral.integral_const,
      smul_eq_mul] at hm'; exact hm'
  have htail_le : (1 / (Real.pi * B)) * ((b - a) * E) ≤ E := by
    have h1 : (b - a) / b ≤ 1 := (div_le_one (mul_pos Real.pi_pos hB)).mpr (by
      dsimp [b]; linarith)
    calc (1 / (Real.pi * B)) * ((b - a) * E) = ((b - a) / b) * E := by dsimp [b]; ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = E := one_mul E
  rw [edgeworthLambda4_apply]
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / (Real.pi * B))
  rw [mul_add] at hmul; dsimp only [b, a, B, E] at hmul htail_le
  exact hmul.trans (add_le_add le_rfl htail_le)

end Omega4
end Papers.arxiv_2606_29835
end
