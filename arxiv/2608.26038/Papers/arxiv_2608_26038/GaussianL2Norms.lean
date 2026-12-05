module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.ScalarPermanentDuality

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.HasLaw

/-!
# Generating Integral `J_m^{(α)}` and Exact Gaussian `L²` Norms

Formalizes Section 3 of Feng and Yao (`arXiv:2608.26038`, lines 624–845): Lemma 3.1
(`\label{eq:J-alpha-generating}`, `\label{eq:J-alpha-value}`) and Theorem 3.2
(`\label{thm:common-L2}`, `\label{eq:common-L2}`).

## Main declarations

* `Papers.«arxiv-2608.26038».hasSum_JAlpha`,
  `Papers.«arxiv-2608.26038».JAlpha_eq`: Lemma 3.1 (`\label{eq:J-alpha-generating}`,
  `\label{eq:J-alpha-value}`).
* `Papers.«arxiv-2608.26038».integrable_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw`,
  `Papers.«arxiv-2608.26038».hasLaw_integrable_gaussL2Sq_rotatedPoly`,
  `Papers.«arxiv-2608.26038».integral_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw`,
  `Papers.«arxiv-2608.26038».hasLaw_integral_gaussL2Sq_rotatedPoly`: Theorem 3.2
  (`\label{thm:common-L2}`, `\label{eq:common-L2}`).

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`),
Section 3 (`\section{Exact Gaussian $L^2$ norms}`, lines 624–845).

-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open TauCeti Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2608_26038

/-! ### Lemma 3.1 (`\label{eq:J-alpha-generating}`, `\label{eq:J-alpha-value}`) -/

private def JAlphaGen (α : ℝ) (t : ℂ) : ℂ :=
  ∫ p : ℝ × ℝ × ℝ,
    ((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
      Complex.exp (t * ((p.1 : ℂ) - Complex.I * p.2.1) * ((p.1 : ℂ) - Complex.I * p.2.2))

private lemma integrable_JAlpha_dom {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-c * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) volume := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-c * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) =
      fun p : ℝ × (ℝ × ℝ) ↦
        Real.exp (-c * p.1 ^ 2) *
          (|p.2.1 - p.2.2| ^ α * Real.exp (-c * (p.2.1 ^ 2 + p.2.2 ^ 2))) := by
    ext p
    rw [show -c * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) =
      -c * p.1 ^ 2 + -c * (p.2.1 ^ 2 + p.2.2 ^ 2) by ring, Real.exp_add]
    ring
  rw [heq, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  exact (integrable_exp_neg_mul_sq hc).mul_prod (integrable_abs_sub_rpow_mul_exp_neg_sq hα hc)

private lemma hasSum_JAlpha_eq_JAlphaGen_and_abs {α : ℝ} (hα : -1 < α) :
    (∀ {t : ℂ}, ‖t‖ < 1 / 2 →
      HasSum (fun m : ℕ ↦ JAlpha α m * t ^ m / (m.factorial : ℂ)) (JAlphaGen α t)) ∧
    (∀ {r : ℝ}, 0 ≤ r → r < 1 / 2 →
      Summable (fun m : ℕ ↦ ‖JAlpha α m / (m.factorial : ℂ)‖ * r ^ m)) := by
  have hdom_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
      Summable (fun m : ℕ ↦ ∫ p : ℝ × ℝ × ℝ,
        (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
          ((r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ))) := by
    have hc : 0 < 1 - r := by linarith
    let bound : ℕ → ℝ × ℝ × ℝ → ℝ := fun m p ↦
      (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
        ((r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ))
    have hpt (p : ℝ × ℝ × ℝ) : HasSum (fun m ↦ bound m p)
        (Real.exp (-(1 - r) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) := by
      have hexp : HasSum (fun m : ℕ ↦
          (r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ))
          (Real.exp (r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      convert hexp.mul_left
        (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) using 1
      rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    have htsum : (fun p ↦ ∑' m, bound m p) = fun p : ℝ × ℝ × ℝ ↦
        Real.exp (-(1 - r) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α :=
      funext fun p ↦ (hpt p).tsum_eq
    have hmain := hasSum_integral_of_dominated_convergence bound
      (fun m ↦ (by dsimp only [bound]; fun_prop : Measurable (bound m)).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun p ↦ by
        dsimp only [bound]
        rw [Real.norm_of_nonneg (by positivity)])
      (Eventually.of_forall fun p ↦ (hpt p).summable)
      (htsum ▸ integrable_JAlpha_dom hα hc)
      (Eventually.of_forall hpt)
    exact hmain.summable
  have hF_le_pt (t : ℂ) (m : ℕ) (p : ℝ × ℝ × ℝ) :
      ‖(((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
        ((p.1 : ℂ) - Complex.I * p.2.1) ^ m * ((p.1 : ℂ) - Complex.I * p.2.2) ^ m) *
        (t ^ m / (m.factorial : ℂ))‖ ≤
      (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
        ((‖t‖ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ)) := by
    have hprod_le : ‖((p.1 : ℂ) - Complex.I * p.2.1) * ((p.1 : ℂ) - Complex.I * p.2.2)‖ ≤
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 :=
      (norm_sub_I_mul_prod_le p.1 p.2.1 p.2.2).trans
        (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
    rw [norm_mul, mul_assoc (((Real.exp _ * _ : ℝ) : ℂ)), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_pow, norm_pow, norm_div, norm_pow,
      Complex.norm_natCast, mul_assoc, ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left
      (a := Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) ?_ (by positivity)
    rw [← mul_pow, mul_comm ‖_‖ ‖t‖]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg t)) m) (Nat.cast_nonneg _)
  constructor
  · intro t ht
    have hc : 0 < 1 - ‖t‖ := by linarith
    let F : ℕ → ℝ × ℝ × ℝ → ℂ := fun m p ↦
      (((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
        ((p.1 : ℂ) - Complex.I * p.2.1) ^ m * ((p.1 : ℂ) - Complex.I * p.2.2) ^ m) *
        (t ^ m / (m.factorial : ℂ))
    let bound : ℕ → ℝ × ℝ × ℝ → ℝ := fun m p ↦
      (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
        ((‖t‖ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ))
    have hpt_b (p : ℝ × ℝ × ℝ) : HasSum (fun m ↦ bound m p)
        (Real.exp (-(1 - ‖t‖) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) := by
      have hexp : HasSum (fun m : ℕ ↦
          (‖t‖ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ))
          (Real.exp (‖t‖ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      convert hexp.mul_left
        (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) using 1
      rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    have htsum_b : (fun p ↦ ∑' m, bound m p) = fun p : ℝ × ℝ × ℝ ↦
        Real.exp (-(1 - ‖t‖) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α :=
      funext fun p ↦ (hpt_b p).tsum_eq
    have hpt_F (p : ℝ × ℝ × ℝ) : HasSum (fun m ↦ F m p)
        (((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
          Complex.exp (t * ((p.1 : ℂ) - Complex.I * p.2.1) * ((p.1 : ℂ) - Complex.I * p.2.2))) := by
      have hexp : HasSum (fun m : ℕ ↦
          (t * ((p.1 : ℂ) - Complex.I * p.2.1) * ((p.1 : ℂ) - Complex.I * p.2.2)) ^ m /
            (m.factorial : ℂ))
          (Complex.exp (t * ((p.1 : ℂ) - Complex.I * p.2.1) *
            ((p.1 : ℂ) - Complex.I * p.2.2))) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      refine (hexp.mul_left
        (((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ))).congr_fun
        fun m ↦ ?_
      dsimp only [F]
      rw [mul_pow, mul_pow]; ring
    have hmain := hasSum_integral_of_dominated_convergence bound
      (fun m ↦ (by dsimp only [F]; fun_prop : Measurable (F m)).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall (hF_le_pt t m))
      (Eventually.of_forall fun p ↦ (hpt_b p).summable)
      (htsum_b ▸ integrable_JAlpha_dom hα hc)
      (Eventually.of_forall hpt_F)
    refine hmain.congr_fun fun m ↦ ?_
    dsimp only [F]
    rw [integral_mul_const, ← JAlpha_def, mul_div_assoc]
  · intro r hr0 hr
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hdom_hasSum hr0 hr)
    have hint_b : Integrable (fun p : ℝ × ℝ × ℝ ↦
        (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
          ((r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ m / (m.factorial : ℝ))) volume := by
      let bound : ℕ → ℝ × ℝ × ℝ → ℝ := fun k p ↦
        (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
          ((r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) ^ k / (k.factorial : ℝ))
      have hle_sum (p : ℝ × ℝ × ℝ) : bound m p ≤
          Real.exp (-(1 - r) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α := by
        have hdiv := Real.pow_div_factorial_le_exp (r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))
          (by positivity) m
        calc bound m p
            ≤ (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α) *
                Real.exp (r * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = Real.exp (-(1 - r) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α := by
              rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      exact (integrable_JAlpha_dom hα (by linarith : 0 < 1 - r)).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hle_sum p)
    have hnorm_eq : ‖JAlpha α m / (m.factorial : ℂ)‖ * r ^ m =
        ‖∫ p : ℝ × ℝ × ℝ,
          (((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
            ((p.1 : ℂ) - Complex.I * p.2.1) ^ m * ((p.1 : ℂ) - Complex.I * p.2.2) ^ m) *
            (((r : ℂ) ^ m) / (m.factorial : ℂ))‖ := by
      rw [integral_mul_const, ← JAlpha_def, norm_mul, norm_div, norm_div, Complex.norm_natCast,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, div_mul_eq_mul_div,
        mul_div_assoc]
    rw [hnorm_eq]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_b (Eventually.of_forall fun p ↦ ?_))
    have h1 := hF_le_pt (r : ℂ) m p
    rwa [Complex.norm_real, Real.norm_of_nonneg hr0] at h1

private lemma JAlphaGen_ofReal {α : ℝ} (hα : -1 < α) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    JAlphaGen α (s : ℂ) =
      ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) /
        (1 - (s : ℂ) / 2) ^ ((1 + α / 2 : ℝ) : ℂ) := by
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hs2 : 0 < 1 - s / 2 := by linarith [hs.2]
  have hnorm_s : ‖(s : ℂ)‖ < 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hs.1], hs.2⟩
  have hc : 0 < 1 - ‖(s : ℂ)‖ := by linarith
  let g3 : ℝ × (ℝ × ℝ) → ℂ := fun p ↦
    ((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
      Complex.exp ((s : ℂ) * ((p.1 : ℂ) - Complex.I * p.2.1) * ((p.1 : ℂ) - Complex.I * p.2.2))
  have hg3_int : Integrable g3 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    refine (integrable_JAlpha_dom hα hc).mono'
      (by dsimp only [g3]; fun_prop : Measurable g3).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g3]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hre : ((s : ℂ) * ((p.1 : ℂ) - Complex.I * p.2.1) *
        ((p.1 : ℂ) - Complex.I * p.2.2)).re ≤
        ‖(s : ℂ)‖ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_I_mul_prod_le p.1 p.2.1 p.2.2).trans
          (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])) (norm_nonneg _)
    calc Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α *
          Real.exp (((s : ℂ) * ((p.1 : ℂ) - Complex.I * p.2.1) *
            ((p.1 : ℂ) - Complex.I * p.2.2)).re)
        ≤ Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α *
            Real.exp (‖(s : ℂ)‖ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
      _ = Real.exp (-(1 - ‖(s : ℂ)‖) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) *
            |p.2.1 - p.2.2| ^ α := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  rw [JAlphaGen, Measure.volume_eq_prod ℝ (ℝ × ℝ), integral_prod_symm g3 hg3_int]
  have hinner_X (b : ℝ × ℝ) :
      (∫ x : ℝ, g3 (x, b)) =
        ((Real.sqrt (Real.pi / (1 - s)) * |b.1 - b.2| ^ α *
          Real.exp (-(b.1 ^ 2 + b.2 ^ 2 + s * b.1 * b.2 +
            s ^ 2 * (b.1 + b.2) ^ 2 / (4 * (1 - s)))) : ℝ) : ℂ) := by
    have hrew (x : ℝ) : g3 (x, b) =
        ((|b.1 - b.2| ^ α : ℝ) : ℂ) *
          Complex.exp ((-((1 - s : ℝ) : ℂ)) * (x : ℂ) ^ 2 +
            (-Complex.I * (s : ℂ) * ((b.1 + b.2 : ℝ) : ℂ)) * (x : ℂ) +
            (-((b.1 ^ 2 + b.2 ^ 2 + s * b.1 * b.2 : ℝ) : ℂ))) := by
      dsimp only [g3]
      rw [Complex.ofReal_mul, Complex.ofReal_exp,
        mul_comm (Complex.exp _) ((|b.1 - b.2| ^ α : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      calc -((x : ℂ) ^ 2 + (b.1 : ℂ) ^ 2 + (b.2 : ℂ) ^ 2) +
            (s : ℂ) * ((x : ℂ) - Complex.I * (b.1 : ℂ)) * ((x : ℂ) - Complex.I * (b.2 : ℂ))
          = (-(1 - (s : ℂ))) * (x : ℂ) ^ 2 +
              (-Complex.I * (s : ℂ) * ((b.1 : ℂ) + (b.2 : ℂ))) * (x : ℂ) +
              (-((b.1 : ℂ) ^ 2 + (b.2 : ℂ) ^ 2 -
                (s : ℂ) * Complex.I ^ 2 * (b.1 : ℂ) * (b.2 : ℂ))) := by ring
        _ = (-(1 - (s : ℂ))) * (x : ℂ) ^ 2 +
              (-Complex.I * (s : ℂ) * ((b.1 : ℂ) + (b.2 : ℂ))) * (x : ℂ) +
              (-((b.1 : ℂ) ^ 2 + (b.2 : ℂ) ^ 2 + (s : ℂ) * (b.1 : ℂ) * (b.2 : ℂ))) := by
            rw [Complex.I_sq]; ring
    simp_rw [hrew]
    rw [integral_const_mul,
      integral_cexp_quadratic (show (-((1 - s : ℝ) : ℂ)).re < 0 by simp; linarith)]
    have hsqrt_c : ((Real.pi : ℂ) / - -((1 - s : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt (Real.pi / (1 - s)) : ℂ) := by
      rw [neg_neg, ← Complex.ofReal_div,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hs1.le), Real.sqrt_eq_rpow]
    have hexp_c :
        (-((b.1 ^ 2 + b.2 ^ 2 + s * b.1 * b.2 : ℝ) : ℂ) -
          (-Complex.I * (s : ℂ) * ((b.1 + b.2 : ℝ) : ℂ)) ^ 2 /
            (4 * -((1 - s : ℝ) : ℂ))) =
        (-((b.1 ^ 2 + b.2 ^ 2 + s * b.1 * b.2 +
          s ^ 2 * (b.1 + b.2) ^ 2 / (4 * (1 - s)) : ℝ) : ℂ)) := by
      have hs1_c : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1.ne'
      push_cast
      calc -((b.1 : ℂ) ^ 2 + (b.2 : ℂ) ^ 2 + (s : ℂ) * (b.1 : ℂ) * (b.2 : ℂ)) -
            (-Complex.I * (s : ℂ) * ((b.1 : ℂ) + (b.2 : ℂ))) ^ 2 / (4 * -(1 - (s : ℂ)))
          = -((b.1 : ℂ) ^ 2 + (b.2 : ℂ) ^ 2 + (s : ℂ) * (b.1 : ℂ) * (b.2 : ℂ)) +
              Complex.I ^ 2 * (s : ℂ) ^ 2 * ((b.1 : ℂ) + (b.2 : ℂ)) ^ 2 / (4 * (1 - (s : ℂ))) := by
            field_simp [hs1_c]; ring
        _ = -((b.1 : ℂ) ^ 2 + (b.2 : ℂ) ^ 2 + (s : ℂ) * (b.1 : ℂ) * (b.2 : ℂ) +
              (s : ℂ) ^ 2 * ((b.1 : ℂ) + (b.2 : ℂ)) ^ 2 / (4 * (1 - (s : ℂ)))) := by
            rw [Complex.I_sq]; field_simp [hs1_c]; ring
    rw [hsqrt_c, hexp_c, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast; ring
  simp_rw [hinner_X]
  rw [integral_complex_ofReal, integral_prod_orth2]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let c₁ : ℝ := (2 - s) / (2 * (1 - s))
  let c₂ : ℝ := 1 - s / 2
  have hc₁ : 0 < c₁ := div_pos (by linarith [hs.2]) (by positivity)
  have hsimp_u : (fun u : ℝ × ℝ ↦
      Real.sqrt (Real.pi / (1 - s)) *
        |(u.1 + u.2) / Real.sqrt 2 - (u.1 - u.2) / Real.sqrt 2| ^ α *
        Real.exp (-(((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((u.1 - u.2) / Real.sqrt 2) ^ 2 +
          s * ((u.1 + u.2) / Real.sqrt 2) * ((u.1 - u.2) / Real.sqrt 2) +
          s ^ 2 * ((u.1 + u.2) / Real.sqrt 2 + (u.1 - u.2) / Real.sqrt 2) ^ 2 /
            (4 * (1 - s))))) =
      fun u : ℝ × ℝ ↦
        (Real.sqrt (Real.pi / (1 - s)) * 2 ^ (α / 2) * Real.exp (-c₁ * u.1 ^ 2)) *
          (|u.2| ^ α * Real.exp (-c₂ * u.2 ^ 2)) := by
    ext u
    have hdiff : |(u.1 + u.2) / Real.sqrt 2 - (u.1 - u.2) / Real.sqrt 2| =
        Real.sqrt 2 * |u.2| := by
      have h1 : (u.1 + u.2) / Real.sqrt 2 - (u.1 - u.2) / Real.sqrt 2 =
          (2 / Real.sqrt 2) * u.2 := by ring
      have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff (by positivity), ← sq]; exact hsq2.symm
      rw [h1, h2, abs_mul, abs_of_pos (by positivity)]
    have hpow2 : (Real.sqrt 2) ^ α = 2 ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hquad :
        (((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((u.1 - u.2) / Real.sqrt 2) ^ 2 +
          s * ((u.1 + u.2) / Real.sqrt 2) * ((u.1 - u.2) / Real.sqrt 2) +
          s ^ 2 * ((u.1 + u.2) / Real.sqrt 2 + (u.1 - u.2) / Real.sqrt 2) ^ 2 /
            (4 * (1 - s))) =
        c₁ * u.1 ^ 2 + c₂ * u.2 ^ 2 := by
      have hs_sum : ((u.1 + u.2) / Real.sqrt 2 + (u.1 - u.2) / Real.sqrt 2) ^ 2 =
          2 * u.1 ^ 2 := by
        calc ((u.1 + u.2) / Real.sqrt 2 + (u.1 - u.2) / Real.sqrt 2) ^ 2
            = 4 * u.1 ^ 2 / Real.sqrt 2 ^ 2 := by ring
          _ = 2 * u.1 ^ 2 := by rw [hsq2]; ring
      have hs_sq : ((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((u.1 - u.2) / Real.sqrt 2) ^ 2 =
          u.1 ^ 2 + u.2 ^ 2 := by
        calc ((u.1 + u.2) / Real.sqrt 2) ^ 2 + ((u.1 - u.2) / Real.sqrt 2) ^ 2
            = 2 * (u.1 ^ 2 + u.2 ^ 2) / Real.sqrt 2 ^ 2 := by ring
          _ = u.1 ^ 2 + u.2 ^ 2 := by rw [hsq2]; ring
      have hs_prod : ((u.1 + u.2) / Real.sqrt 2) * ((u.1 - u.2) / Real.sqrt 2) =
          (u.1 ^ 2 - u.2 ^ 2) / 2 := by
        calc ((u.1 + u.2) / Real.sqrt 2) * ((u.1 - u.2) / Real.sqrt 2)
            = (u.1 ^ 2 - u.2 ^ 2) / Real.sqrt 2 ^ 2 := by ring
          _ = (u.1 ^ 2 - u.2 ^ 2) / 2 := by rw [hsq2]
      rw [hs_sq, mul_assoc s, hs_prod, hs_sum]
      dsimp only [c₁, c₂]
      field_simp [hs1.ne']; ring
    rw [hdiff, Real.mul_rpow (by positivity) (abs_nonneg _), hpow2, hquad,
      show -(c₁ * u.1 ^ 2 + c₂ * u.2 ^ 2) = -c₁ * u.1 ^ 2 + -c₂ * u.2 ^ 2 by ring, Real.exp_add]
    ring
  rw [hsimp_u, Measure.volume_eq_prod,
    integral_prod_mul
      (fun x : ℝ ↦ Real.sqrt (Real.pi / (1 - s)) * 2 ^ (α / 2) * Real.exp (-c₁ * x ^ 2))
      (fun y : ℝ ↦ |y| ^ α * Real.exp (-c₂ * y ^ 2)),
    integral_const_mul, integral_gaussian c₁, integral_even_rpow_mul_exp_neg_mul_sq hα hs2]
  have hsqrt_prod : Real.sqrt (Real.pi / (1 - s)) * Real.sqrt (Real.pi / c₁) =
      Real.pi * c₂ ^ (-(1 / 2 : ℝ)) := by
    have hmul_c : (Real.pi / (1 - s)) * (Real.pi / c₁) = Real.pi ^ 2 / c₂ := by
      dsimp only [c₁, c₂]; field_simp [hs1.ne', hs2.ne']
    rw [← Real.sqrt_mul (by positivity), hmul_c, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hs2.le]
  have hc₂_pos : 0 < c₂ := hs2
  have hc2_pow : c₂ ^ (-(1 / 2 : ℝ)) * c₂ ^ (-(α + 1) / 2) = c₂ ^ (-(1 + α / 2)) := by
    rw [← Real.rpow_add hc₂_pos]; congr 1; ring
  have hreal_val :
      Real.sqrt (Real.pi / (1 - s)) * 2 ^ (α / 2) * Real.sqrt (Real.pi / c₁) *
        (c₂ ^ (-(α + 1) / 2) * Real.Gamma ((α + 1) / 2)) =
      Real.sqrt Real.pi * ZAlphaBase α / c₂ ^ (1 + α / 2) := by
    rw [Real.rpow_neg hc₂_pos.le (1 + α / 2)] at hc2_pow
    rw [ZAlphaBase_eq hα]
    calc Real.sqrt (Real.pi / (1 - s)) * 2 ^ (α / 2) * Real.sqrt (Real.pi / c₁) *
          (c₂ ^ (-(α + 1) / 2) * Real.Gamma ((α + 1) / 2))
        = (Real.sqrt (Real.pi / (1 - s)) * Real.sqrt (Real.pi / c₁)) *
            (c₂ ^ (-(α + 1) / 2)) * 2 ^ (α / 2) * Real.Gamma ((α + 1) / 2) := by ring
      _ = Real.pi * (c₂ ^ (-(1 / 2 : ℝ)) * c₂ ^ (-(α + 1) / 2)) *
            2 ^ (α / 2) * Real.Gamma ((α + 1) / 2) := by rw [hsqrt_prod]; ring
      _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (c₂ ^ (1 + α / 2))⁻¹ *
            2 ^ (α / 2) * Real.Gamma ((α + 1) / 2) := by
          rw [hc2_pow, Real.mul_self_sqrt Real.pi_pos.le]
      _ = Real.sqrt Real.pi * (2 ^ (α / 2) * Real.sqrt Real.pi * Real.Gamma ((α + 1) / 2)) /
            c₂ ^ (1 + α / 2) := by rw [div_eq_mul_inv]; ring
  rw [hreal_val, Complex.ofReal_div, Complex.ofReal_cpow hs2.le]
  congr 2
  push_cast; ring

private lemma hasFPowerSeriesOnBall_JAlphaGen {α : ℝ} (hα : -1 < α) :
    HasFPowerSeriesOnBall (JAlphaGen α)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ JAlpha α m / (m.factorial : ℂ)) 0 (1 / 2) := by
  let pJ := FormalMultilinearSeries.ofScalars ℂ fun m ↦ JAlpha α m / (m.factorial : ℂ)
  have hboth := hasSum_JAlpha_eq_JAlphaGen_and_abs hα
  refine ⟨?_, by norm_num, ?_⟩
  · by_contra! hlt
    have hne_top : pJ.radius ≠ ⊤ := (hlt.trans_le le_top).ne
    let q : ℝ≥0 := pJ.radius.toNNReal
    have hq_eq : (q : ℝ≥0∞) = pJ.radius := ENNReal.coe_toNNReal hne_top
    have hq_lt : (q : ℝ) < 1 / 2 := by
      have h1 : (q : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := by
        rw [hq_eq, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        exact hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by simpa using h1)
    let r : ℝ≥0 := ⟨((q : ℝ) + 1 / 2) / 2, by positivity⟩
    have hr_lt : (r : ℝ) < 1 / 2 := by change ((q : ℝ) + 1 / 2) / 2 < 1 / 2; linarith
    have hsum_r : Summable (fun m : ℕ ↦ ‖pJ m‖ * (r : ℝ) ^ m) := by
      simp_rw [pJ, FormalMultilinearSeries.ofScalars_norm]
      exact hboth.2 r.2 hr_lt
    have hr_le : (r : ℝ≥0∞) ≤ pJ.radius := pJ.le_radius_of_summable hsum_r
    rw [← hq_eq, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hr_le
    change ((q : ℝ) + 1 / 2) / 2 ≤ (q : ℝ) at hr_le
    linarith
  · intro y hy
    have hy_lt : ‖y‖ < 1 / 2 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [hhalf] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
    rw [zero_add]
    refine (hboth.1 hy_lt).congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_mul_eq_mul_div]

private lemma hasFPowerSeriesOnBall_rhsGen (α : ℝ) :
    let aC : ℂ := ((1 + α / 2 : ℝ) : ℂ)
    HasFPowerSeriesOnBall
      (fun t : ℂ ↦ ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) / (1 - t / 2) ^ aC)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) *
          Ring.choose (aC + m - 1) m * (2⁻¹ : ℂ) ^ m) 0 (1 / 2) := by
  intro aC
  have hbin := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero aC
  let c₀ : ℂ := ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ)
  let p₀ := FormalMultilinearSeries.ofScalars ℂ fun m ↦ Ring.choose (aC + m - 1) m
  let pR := FormalMultilinearSeries.ofScalars ℂ fun m ↦
    c₀ * Ring.choose (aC + m - 1) m * (2⁻¹ : ℂ) ^ m
  refine ⟨?_, by norm_num, ?_⟩
  · have hsum_34 : Summable (fun m : ℕ ↦ ‖pR m‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ m) := by
      have hrad : ((1 / 4 : ℝ≥0) : ℝ≥0∞) < p₀.radius :=
        lt_of_lt_of_le (by norm_num : ((1 / 4 : ℝ≥0) : ℝ≥0∞) < 1) hbin.r_le
      have hs0 := p₀.summable_norm_mul_pow hrad
      refine (hs0.mul_left ‖c₀‖).congr fun m ↦ ?_
      dsimp only [p₀, pR]
      rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.ofScalars_norm,
        norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
      have hpow4 : (2 : ℝ)⁻¹ ^ m * ((1 / 2 : ℝ≥0) : ℝ) ^ m = ((1 / 4 : ℝ≥0) : ℝ) ^ m := by
        push_cast; rw [← mul_pow]; norm_num
      calc ‖c₀‖ * (‖Ring.choose (aC + ↑m - 1) m‖ * ((1 / 4 : ℝ≥0) : ℝ) ^ m)
          = ‖c₀‖ * ‖Ring.choose (aC + ↑m - 1) m‖ *
              ((2 : ℝ)⁻¹ ^ m * ((1 / 2 : ℝ≥0) : ℝ) ^ m) := by rw [hpow4]; ring
        _ = ‖c₀‖ * ‖Ring.choose (aC + ↑m - 1) m‖ * (2 : ℝ)⁻¹ ^ m *
              ((1 / 2 : ℝ≥0) : ℝ) ^ m := by ring
    exact le_trans (by norm_num : (1 / 2 : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞))
      (pR.le_radius_of_summable hsum_34)
  · intro y hy
    have hy_lt : ‖y‖ < 1 / 2 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [hhalf] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
    have hy2 : y / 2 ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hs := (hbin.hasSum hy2).mul_left c₀
    rw [zero_add, mul_one_div] at hs
    rw [zero_add]
    refine hs.congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_pow]
    ring

private lemma JAlphaGen_eq_rhsGen {α : ℝ} (hα : -1 < α) :
    EqOn (JAlphaGen α)
      (fun t : ℂ ↦ ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) /
        (1 - t / 2) ^ ((1 + α / 2 : ℝ) : ℂ))
      (Metric.ball (0 : ℂ) (1 / 2)) := by
  have hpJ := hasFPowerSeriesOnBall_JAlphaGen hα
  have hpR := hasFPowerSeriesOnBall_rhsGen α
  have hmem_eball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
      z ∈ Metric.eball (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hz
  have hanJ : AnalyticOnNhd ℂ (JAlphaGen α) (Metric.ball (0 : ℂ) (1 / 2)) :=
    fun z hz ↦ hpJ.analyticAt_of_mem (hmem_eball hz)
  have hanR : AnalyticOnNhd ℂ
      (fun t : ℂ ↦ ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) /
        (1 - t / 2) ^ ((1 + α / 2 : ℝ) : ℂ))
      (Metric.ball (0 : ℂ) (1 / 2)) :=
    fun z hz ↦ hpR.analyticAt_of_mem (hmem_eball hz)
  refine hanJ.eqOn_of_preconnected_of_frequently_eq hanR
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected (Metric.mem_ball_self (by positivity)) ?_
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, h0V, hVU⟩ := hU
  obtain ⟨δ, hδ, hballV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  let s : ℝ := min (δ / 2) (1 / 4)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by positivity)
  have hs_lt_δ : (s : ℂ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hs_Ioo : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith, (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨(s : ℂ), hVU ⟨hballV hs_lt_δ, Complex.ofReal_ne_zero.mpr hs_pos.ne'⟩,
    JAlphaGen_ofReal hα hs_Ioo⟩

/-- **Lemma 3.1, Part 1** (`\label{eq:J-alpha-generating}`): exponential generating series of
`J_m^{(α)}` on the open disk `‖t‖ < 1 / 2`:
`∑_{m=0}^∞ J_m^{(α)} t^m / m! = √π Z_α^∘ / (1 - t / 2)^{1 + α / 2}`. -/
theorem hasSum_JAlpha {α : ℝ} (hα : -1 < α) {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun m : ℕ ↦ JAlpha α m * t ^ m / (m.factorial : ℂ))
      (((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) /
        (1 - t / 2) ^ ((1 + α / 2 : ℝ) : ℂ)) := by
  have hmem : t ∈ Metric.ball (0 : ℂ) (1 / 2) := by rwa [Metric.mem_ball, dist_zero_right]
  have heq : JAlphaGen α t =
      ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) /
        (1 - t / 2) ^ ((1 + α / 2 : ℝ) : ℂ) := JAlphaGen_eq_rhsGen hα hmem
  rw [← heq]
  exact (hasSum_JAlpha_eq_JAlphaGen_and_abs hα).1 ht

/-- **Lemma 3.1, Part 2** (`\label{eq:J-alpha-value}`): closed-form Pochhammer evaluation
`J_m^{(α)} = 2^{-m} √π Z_α^∘ (1 + α / 2)_m` for all `-1 < α` and `m : ℕ`. -/
theorem JAlpha_eq {α : ℝ} (hα : -1 < α) (m : ℕ) :
    JAlpha α m =
      ((2 ^ (-(m : ℝ)) * Real.sqrt Real.pi * ZAlphaBase α *
        (ascPochhammer ℝ m).eval (1 + α / 2) : ℝ) : ℂ) := by
  have hpJ := (hasFPowerSeriesOnBall_JAlphaGen hα).hasFPowerSeriesAt
  have hpR := (hasFPowerSeriesOnBall_rhsGen α).hasFPowerSeriesAt
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), JAlphaGen α z =
      ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) /
        (1 - z / 2) ^ ((1 + α / 2 : ℝ) : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / 2)] with z hz
    exact JAlphaGen_eq_rhsGen hα hz
  have hser := hpJ.eq_formalMultilinearSeries_of_eventually hpR hev
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at hser
  have hm := congrFun hser m
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_eq_iff hfac_ne] at hm
  have hchoose_real :
      (m.factorial : ℝ) * Ring.choose ((1 + α / 2) + (m : ℝ) - 1) m =
        (ascPochhammer ℝ m).eval (1 + α / 2) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      show (1 + α / 2) + (m : ℝ) - 1 - (m : ℝ) + 1 = 1 + α / 2 by ring,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have hchoose_c :
      Ring.choose (((1 + α / 2 : ℝ) : ℂ) + (m : ℂ) - 1) m * (m.factorial : ℂ) =
        (((ascPochhammer ℝ m).eval (1 + α / 2) : ℝ) : ℂ) := by
    have harg : (((1 + α / 2 : ℝ) : ℂ) + (m : ℂ) - 1) =
        (((1 + α / 2) + (m : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_choose, mul_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      hchoose_real]
  have hpow2 : ((2⁻¹ : ℂ) ^ m) = ((2 ^ (-(m : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow]
    push_cast; rfl
  rw [hm]
  calc ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) *
        Ring.choose (((1 + α / 2 : ℝ) : ℂ) + (m : ℂ) - 1) m * (2⁻¹ : ℂ) ^ m * (m.factorial : ℂ)
      = ((Real.sqrt Real.pi * ZAlphaBase α : ℝ) : ℂ) *
          (Ring.choose (((1 + α / 2 : ℝ) : ℂ) + (m : ℂ) - 1) m * (m.factorial : ℂ)) *
          ((2⁻¹ : ℂ) ^ m) := by ring
    _ = ((2 ^ (-(m : ℝ)) * Real.sqrt Real.pi * ZAlphaBase α *
          (ascPochhammer ℝ m).eval (1 + α / 2) : ℝ) : ℂ) := by
        rw [hchoose_c, hpow2]; push_cast; ring

/-! ### Theorem 3.2 (`\label{thm:common-L2}`, `\label{eq:common-L2}`) -/

private lemma ae_isHermitian_gaussianEnsembleLaw (β N : ℕ) :
    ∀ᵐ A ∂(gaussianEnsembleLaw β N), A.IsHermitian := by
  have hclosed : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian} := by
    have heq : {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian} =
        {A | Aᴴ = A} := rfl
    rw [heq]
    refine isClosed_eq (continuous_matrix fun i j ↦ ?_) continuous_id
    exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  rw [ae_iff, gaussianEnsembleLaw_def]
  change (Measure.map (fun g ↦ TauCeti.Probability.gaussianEnsemble β N g) _)
      {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian}ᶜ = 0
  rw [Measure.map_apply (measurable_gaussianEnsemble β N) hclosed.measurableSet.compl]
  have hemp : (fun g ↦ TauCeti.Probability.gaussianEnsemble β N g) ⁻¹'
      {A : Matrix (Fin N) (Fin N) ℂ | A.IsHermitian}ᶜ = ∅ := by
    ext g
    simp [TauCeti.Probability.isHermitian_gaussianEnsemble β N g]
  simp [hemp]

private lemma integrable_rotNormSq_prod_gaussianEnsembleLaw {β N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
      ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ^ 2 *
        Real.exp (-((N : ℝ) * p.2 ^ 2 / 2)))
      ((gaussianEnsembleLaw β N).prod volume) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hcont : Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
      ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ^ 2 *
        Real.exp (-((N : ℝ) * p.2 ^ 2 / 2))) := by
    have heval (p : Matrix (Fin N) (Fin N) ℂ × ℝ) :
        ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ =
        ‖(permCharPoly p.1).eval (Complex.I * (p.2 : ℂ))‖ := by
      rw [eval_rotatedPoly, norm_mul, norm_zpow, Complex.norm_I, _root_.one_zpow, one_mul]
    simp_rw [heval]
    simp_rw [eval_permCharPoly, Matrix.permanent]
    have hexp_c : Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
        Real.exp (-((N : ℝ) * p.2 ^ 2 / 2))) :=
      Real.continuous_exp.comp
        (((continuous_const.mul (continuous_snd.pow 2)).div_const 2).neg)
    refine ((Continuous.norm (continuous_finsetSum _ fun σ _ ↦
      continuous_finsetProd _ fun i _ ↦ ?_)).pow 2).mul hexp_c
    refine Continuous.sub ?_
      ((continuous_apply i).comp ((continuous_apply (σ i)).comp continuous_fst))
    by_cases h : σ i = i
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, h]
      exact continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
      exact continuous_const
  let cF : ℝ := (N.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * N)
  have hint1 : Integrable (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
      cF * (|p.2| ^ ((2 * N : ℕ) : ℝ) * Real.exp (-((N : ℝ) / 2) * p.2 ^ 2)))
      ((gaussianEnsembleLaw β N).prod volume) :=
    (integrable_const cF (μ := gaussianEnsembleLaw β N)).mul_prod
      (integrable_even_rpow_mul_exp_neg_mul_sq
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * N)] : (-1 : ℝ) < ((2 * N : ℕ) : ℝ))
        (by positivity : 0 < (N : ℝ) / 2))
  have hint2 : Integrable (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
      (cF * (∑ q : Fin N × Fin N, ‖p.1 q.1 q.2‖) ^ (2 * N)) *
        Real.exp (-((N : ℝ) / 2) * p.2 ^ 2))
      ((gaussianEnsembleLaw β N).prod volume) :=
    ((integrable_entrySum_pow_gaussianEnsembleLaw hN (2 * N)).const_mul cF).mul_prod
      (integrable_exp_neg_mul_sq (by positivity : 0 < (N : ℝ) / 2))
  refine (hint1.add hint2).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have hrot_norm : ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ≤
      (N.factorial : ℝ) * (|p.2| + ∑ q : Fin N × Fin N, ‖p.1 q.1 q.2‖) ^ N := by
    rw [eval_rotatedPoly, norm_mul, norm_zpow, Complex.norm_I, _root_.one_zpow, one_mul]
    have hb := norm_eval_permCharPoly_le p.1 (Complex.I * p.2)
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hb
  set S : ℝ := ∑ q : Fin N × Fin N, ‖p.1 q.1 q.2‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hmax_pow : (|p.2| + S) ^ (2 * N) ≤
      (2 : ℝ) ^ (2 * N) * (|p.2| ^ (2 * N) + S ^ (2 * N)) := by
    rcases le_total |p.2| S with hle | hle
    · have h1 : (|p.2| + S) ^ (2 * N) ≤ (2 * S) ^ (2 * N) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (2 * N)
      rw [mul_pow] at h1
      have hnn : 0 ≤ (2 : ℝ) ^ (2 * N) * |p.2| ^ (2 * N) := by positivity
      linarith
    · have h1 : (|p.2| + S) ^ (2 * N) ≤ (2 * |p.2|) ^ (2 * N) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (2 * N)
      rw [mul_pow] at h1
      have hnn : 0 ≤ (2 : ℝ) ^ (2 * N) * S ^ (2 * N) := by positivity
      linarith
  have hsq : ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ^ 2 ≤
      cF * (|p.2| ^ ((2 * N : ℕ) : ℝ) + S ^ (2 * N)) := by
    calc ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ^ 2
        ≤ ((N.factorial : ℝ) * (|p.2| + S) ^ N) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hrot_norm 2
      _ = (N.factorial : ℝ) ^ 2 * (|p.2| + S) ^ (2 * N) := by
          rw [mul_pow, ← pow_mul, mul_comm N 2]
      _ ≤ (N.factorial : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * N) * (|p.2| ^ (2 * N) + S ^ (2 * N))) :=
          mul_le_mul_of_nonneg_left hmax_pow (sq_nonneg _)
      _ = cF * (|p.2| ^ ((2 * N : ℕ) : ℝ) + S ^ (2 * N)) := by
          rw [Real.rpow_natCast]; dsimp only [cF]; ring
  calc ‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ^ 2 *
        Real.exp (-((N : ℝ) * p.2 ^ 2 / 2))
      ≤ (cF * (|p.2| ^ ((2 * N : ℕ) : ℝ) + S ^ (2 * N))) *
          Real.exp (-((N : ℝ) / 2) * p.2 ^ 2) := by
        rw [show -((N : ℝ) * p.2 ^ 2 / 2) = -((N : ℝ) / 2) * p.2 ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
    _ = cF * (|p.2| ^ ((2 * N : ℕ) : ℝ) * Real.exp (-((N : ℝ) / 2) * p.2 ^ 2)) +
          cF * S ^ (2 * N) * Real.exp (-((N : ℝ) / 2) * p.2 ^ 2) := by ring

/-- Integrability of `H ↦ gaussL2Sq N (rotatedPoly N (permCharPoly H))` under
`gaussianEnsembleLaw β N` for `1 ≤ N`. -/
theorem integrable_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw {β N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      gaussL2Sq N (rotatedPoly N (permCharPoly H))) (gaussianEnsembleLaw β N) := by
  simpa only [gaussL2Sq_def] using
    (integrable_rotNormSq_prod_gaussianEnsembleLaw (β := β) hN).integral_prod_left

/-- `HasLaw` integrability of `ω ↦ gaussL2Sq N (rotatedPoly N (permCharPoly (H ω)))` for `1 ≤ N`. -/
theorem hasLaw_integrable_gaussL2Sq_rotatedPoly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β N : ℕ} (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : HasLaw H (gaussianEnsembleLaw β N) P) :
    Integrable (fun ω ↦ gaussL2Sq N (rotatedPoly N (permCharPoly (H ω)))) P := by
  have hint := integrable_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw (β := β) hN
  rw [← hH.map_eq] at hint
  exact hint.comp_aemeasurable hH.aemeasurable

/-- **Theorem 3.2** (`\label{thm:common-L2}`, `\label{eq:common-L2}`) on `gaussianEnsembleLaw β N`:
for `β ∈ {1, 2}` and `1 ≤ N`, the expected Gaussian `L²` norm squared of the rotated permanental
characteristic polynomial `R_N` satisfies both closed forms in `\eqref{eq:common-L2}`:
`𝔼[‖R_N‖_N^2] = √(2π) (1 + 2/β)_N / N^{N + 1/2} = κ_{β, N} h_N`. -/
theorem integral_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw {β N : ℕ}
    (hβ : β ∈ ({1, 2} : Set ℕ)) (hN : 1 ≤ N) :
    (∫ H, gaussL2Sq N (rotatedPoly N (permCharPoly H)) ∂(gaussianEnsembleLaw β N) =
      Real.sqrt (2 * Real.pi) * (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) /
        (N : ℝ) ^ ((N : ℝ) + 1 / 2)) ∧
    (∫ H, gaussL2Sq N (rotatedPoly N (permCharPoly H)) ∂(gaussianEnsembleLaw β N) =
      kappaBeta β N * hermiteN N) := by
  have hN0 : 0 < N := Nat.succ_le_iff.mp hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  let α : ℝ := 4 / (β : ℝ)
  have hα : -1 < α := by
    rcases hβ with rfl | rfl <;> dsimp only [α] <;> norm_num
  have h12_eq : 1 + α / 2 = 1 + 2 / (β : ℝ) := by dsimp only [α]; ring
  suffices hfirst :
      ∫ H, gaussL2Sq N (rotatedPoly N (permCharPoly H)) ∂(gaussianEnsembleLaw β N) =
        Real.sqrt (2 * Real.pi) * (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) /
          (N : ℝ) ^ ((N : ℝ) + 1 / 2) by
    refine ⟨hfirst, hfirst.trans ?_⟩
    rw [kappaBeta_def, hermiteN_def]
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp [hfac_ne]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [gaussL2Sq_def]
  have hprod_int := integrable_rotNormSq_prod_gaussianEnsembleLaw (β := β) hN
  have hswap :
      (∫ H, ((∫ x : ℝ, ‖(rotatedPoly N (permCharPoly H)).eval (x : ℂ)‖ ^ 2 *
        Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℝ) : ℂ) ∂(gaussianEnsembleLaw β N)) =
      ∫ x : ℝ, (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ) *
        ∫ H, ((‖(rotatedPoly N (permCharPoly H)).eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)
          ∂(gaussianEnsembleLaw β N) := by
    simp_rw [← integral_complex_ofReal]
    have hprod_c : Integrable (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
        ((‖(rotatedPoly N (permCharPoly p.1)).eval (p.2 : ℂ)‖ ^ 2 *
          Real.exp (-((N : ℝ) * p.2 ^ 2 / 2)) : ℝ) : ℂ))
        ((gaussianEnsembleLaw β N).prod volume) :=
      Complex.ofRealCLM.integrable_comp hprod_int
    rw [integral_integral_swap hprod_c]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp_rw [Complex.ofReal_mul, mul_comm _ (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ)]
    exact integral_const_mul _ _
  rw [hswap]
  have hinner_H (x : ℝ) :
      (∫ H, ((‖(rotatedPoly N (permCharPoly H)).eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)
        ∂(gaussianEnsembleLaw β N)) =
      ∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
        ∂(gammaPairLaw α N) := by
    have hcongr : (fun H : Matrix (Fin N) (Fin N) ℂ ↦
        ((‖(rotatedPoly N (permCharPoly H)).eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =ᵐ[gaussianEnsembleLaw β N]
        fun H ↦ (permCharPoly H).eval (Complex.I * x) * (permCharPoly H).eval (-Complex.I * x) := by
      filter_upwards [ae_isHermitian_gaussianEnsembleLaw β N] with H hH
      rw [Complex.ofReal_pow]
      exact normSq_eval_rotatedPoly_ofReal hH x
    rw [integral_congr_ae hcongr]
    exact integral_permCharPoly_ix_neg_ix_gaussianEnsembleLaw hβ hN x
  simp_rw [hinner_H]
  have hZpos : 0 < ZAlpha α N := ZAlpha_pos hα hN0
  have hm_dens : Measurable (fun y : ℝ × ℝ ↦
      ENNReal.ofReal ((ZAlpha α N)⁻¹ * gammaKernelWeight α N y)) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
    rw [funext (gammaKernelWeight_apply α N)]
    fun_prop
  have hunfold_gamma (x : ℝ) :
      (Real.exp (-((N : ℝ) * x ^ 2 / 2)) : ℂ) *
        (∫ y : ℝ × ℝ, ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N
          ∂(gammaPairLaw α N)) =
      ((ZAlpha α N)⁻¹ : ℂ) *
        ∫ y : ℝ × ℝ,
          ((Real.exp (-((N : ℝ) / 2) * (x ^ 2 + y.1 ^ 2 + y.2 ^ 2)) * |y.1 - y.2| ^ α : ℝ) : ℂ) *
            ((x : ℂ) - Complex.I * y.1) ^ N * ((x : ℂ) - Complex.I * y.2) ^ N := by
    rw [gammaPairLaw_def,
      integral_withDensity_eq_integral_toReal_smul hm_dens
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hnn : 0 ≤ (ZAlpha α N)⁻¹ * gammaKernelWeight α N y :=
      mul_nonneg (inv_nonneg.mpr hZpos.le) (by rw [gammaKernelWeight_apply]; positivity)
    rw [ENNReal.toReal_ofReal hnn, Complex.real_smul, gammaKernelWeight_apply,
      show -((N : ℝ) / 2) * (x ^ 2 + y.1 ^ 2 + y.2 ^ 2) =
        -((N : ℝ) * x ^ 2 / 2) + -((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2) by ring,
      Real.exp_add]
    push_cast; ring
  simp_rw [hunfold_gamma]
  rw [integral_const_mul]
  let a : ℝ := Real.sqrt ((N : ℝ) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = (N : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have ha_inv_sq : a⁻¹ ^ 2 = 2 / (N : ℝ) := by rw [inv_pow, ha_sq, inv_div]
  have ha_inv_rpow (r : ℝ) : a⁻¹ ^ r = (2 / (N : ℝ)) ^ (r / 2) := by
    rw [← ha_inv_sq, ← Real.rpow_natCast a⁻¹ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  let G : ℝ × ℝ × ℝ → ℂ := fun p ↦
    ((Real.exp (-((N : ℝ) / 2) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) :
      ℂ) * ((p.1 : ℂ) - Complex.I * p.2.1) ^ N * ((p.1 : ℂ) - Complex.I * p.2.2) ^ N
  have hscale_pt (X b₁ b₂ : ℝ) :
      G (a⁻¹ * X, a⁻¹ * b₁, a⁻¹ * b₂) =
        ((a⁻¹ ^ (α + (2 * N : ℝ)) : ℝ) : ℂ) *
          (((Real.exp (-(X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * |b₁ - b₂| ^ α : ℝ) : ℂ) *
            ((X : ℂ) - Complex.I * b₁) ^ N * ((X : ℂ) - Complex.I * b₂) ^ N) := by
    dsimp only [G]
    have hq_exp : -((N : ℝ) / 2) * ((a⁻¹ * X) ^ 2 + (a⁻¹ * b₁) ^ 2 + (a⁻¹ * b₂) ^ 2) =
        -(X ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
      calc -((N : ℝ) / 2) * ((a⁻¹ * X) ^ 2 + (a⁻¹ * b₁) ^ 2 + (a⁻¹ * b₂) ^ 2)
          = -((N : ℝ) / 2 * a⁻¹ ^ 2) * (X ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by ring
        _ = -(X ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
            rw [ha_inv_sq]; field_simp [hNpos.ne']
    have hq_abs : |a⁻¹ * b₁ - a⁻¹ * b₂| ^ α = a⁻¹ ^ α * |b₁ - b₂| ^ α := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha),
        Real.mul_rpow (by positivity) (abs_nonneg _)]
    have hq_lin (b : ℝ) : ((a⁻¹ * X : ℝ) : ℂ) - Complex.I * ((a⁻¹ * b : ℝ) : ℂ) =
        (a⁻¹ : ℂ) * ((X : ℂ) - Complex.I * (b : ℂ)) := by push_cast; ring
    have hpow_split : a⁻¹ ^ (α + (2 * N : ℝ)) = a⁻¹ ^ α * (a⁻¹ ^ N) ^ 2 := by
      rw [Real.rpow_add (inv_pos.mpr ha), ← pow_mul, mul_comm N 2, ← Real.rpow_natCast,
        Nat.cast_mul, Nat.cast_ofNat]
    rw [hq_exp, hq_abs, hq_lin b₁, hq_lin b₂, mul_pow, mul_pow, hpow_split]
    push_cast; ring
  have hJ_pt_le (X b₁ b₂ : ℝ) :
      ‖(((Real.exp (-(X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * |b₁ - b₂| ^ α : ℝ) : ℂ) *
        ((X : ℂ) - Complex.I * b₁) ^ N * ((X : ℂ) - Complex.I * b₂) ^ N)‖ ≤
        (2 : ℝ) ^ N * (N.factorial : ℝ) *
          (Real.exp (-(1 / 2) * (X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * |b₁ - b₂| ^ α) := by
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_pow, norm_pow]
    have hprod_le : ‖((X : ℂ) - Complex.I * b₁) * ((X : ℂ) - Complex.I * b₂)‖ ≤
        2 * ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2) := by
      have := norm_sub_I_mul_prod_le X b₁ b₂
      nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    have hdiv := Real.pow_div_factorial_le_exp ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2)
      (by positivity) N
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N)), mul_comm (Real.exp _)] at hdiv
    have hpow_le : ‖((X : ℂ) - Complex.I * b₁) * ((X : ℂ) - Complex.I * b₂)‖ ^ N ≤
        (2 : ℝ) ^ N * ((N.factorial : ℝ) * Real.exp ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2)) := by
      calc ‖((X : ℂ) - Complex.I * b₁) * ((X : ℂ) - Complex.I * b₂)‖ ^ N
          ≤ (2 * ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2)) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) hprod_le N
        _ = (2 : ℝ) ^ N * ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2) ^ N := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ N * ((N.factorial : ℝ) * Real.exp ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hexp_half :
        Real.exp (-(X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * Real.exp ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2) =
          Real.exp (-(1 / 2) * (X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * |b₁ - b₂| ^ α *
          ‖((X : ℂ) - Complex.I * b₁) * ((X : ℂ) - Complex.I * b₂)‖ ^ N
        ≤ Real.exp (-(X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * |b₁ - b₂| ^ α *
            ((2 : ℝ) ^ N * ((N.factorial : ℝ) * Real.exp ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 : ℝ) ^ N * (N.factorial : ℝ) *
            ((Real.exp (-(X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) *
              Real.exp ((X ^ 2 + b₁ ^ 2 + b₂ ^ 2) / 2)) * |b₁ - b₂| ^ α) := by ring
      _ = (2 : ℝ) ^ N * (N.factorial : ℝ) *
            (Real.exp (-(1 / 2) * (X ^ 2 + b₁ ^ 2 + b₂ ^ 2)) * |b₁ - b₂| ^ α) := by
          rw [hexp_half]
  have hG_scale :
      (∫ x : ℝ, ∫ y : ℝ × ℝ, G (x, y)) =
        ((a⁻¹ ^ (3 + α + (2 * N : ℝ)) : ℝ) : ℂ) * JAlpha α N := by
    have h1 (x : ℝ) : (∫ y : ℝ × ℝ, G (x, y)) =
        (a⁻¹ ^ 2 : ℝ) • ∫ b : ℝ × ℝ, G (x, a⁻¹ * b.1, a⁻¹ * b.2) := by
      have hy_int : Integrable (fun y : ℝ × ℝ ↦ G (x, y)) (volume.prod volume) := by
        let C₁ : ℝ := Real.exp (-((N : ℝ) / 2) * x ^ 2) * ((x ^ 2 + 1) * Real.exp 1) ^ N
        rw [← Measure.volume_eq_prod ℝ ℝ]
        refine ((integrable_abs_sub_rpow_mul_exp_neg_sq hα
            (by positivity : 0 < (N : ℝ) / 4)).const_mul C₁).mono'
          (by dsimp only [G]; fun_prop : Measurable fun y : ℝ × ℝ ↦ G (x, y)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only [G]
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← mul_pow, norm_pow,
          show -((N : ℝ) / 2) * (x ^ 2 + y.1 ^ 2 + y.2 ^ 2) =
            -((N : ℝ) / 2) * x ^ 2 + -((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2) by ring,
          Real.exp_add]
        have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_I_mul_prod_le x y.1 y.2) N
        have h1_exp := pow_add_mul_exp_neg_le (N := N) (x ^ 2) ((y.1 ^ 2 + y.2 ^ 2) / 2) 1
          (sq_nonneg x) (by positivity) zero_lt_one
        simp only [inv_one, one_mul, mul_one] at h1_exp
        have h2 := (mul_le_mul_of_nonneg_right h0 (Real.exp_nonneg _)).trans h1_exp
        rw [show -(N : ℝ) * ((y.1 ^ 2 + y.2 ^ 2) / 2) =
          -((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2) by ring,
          show -((N : ℝ) / 2) * ((y.1 ^ 2 + y.2 ^ 2) / 2) =
            -((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2) by ring] at h2
        calc Real.exp (-((N : ℝ) / 2) * x ^ 2) *
              Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2)) * |y.1 - y.2| ^ α *
              ‖((x : ℂ) - Complex.I * (y.1 : ℂ)) * ((x : ℂ) - Complex.I * (y.2 : ℂ))‖ ^ N
            = (Real.exp (-((N : ℝ) / 2) * x ^ 2) * |y.1 - y.2| ^ α) *
                (‖((x : ℂ) - Complex.I * (y.1 : ℂ)) * ((x : ℂ) - Complex.I * (y.2 : ℂ))‖ ^ N *
                  Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2))) := by ring
          _ ≤ (Real.exp (-((N : ℝ) / 2) * x ^ 2) * |y.1 - y.2| ^ α) *
                (((x ^ 2 + 1) * Real.exp 1) ^ N *
                  Real.exp (-((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = C₁ * (|y.1 - y.2| ^ α * Real.exp (-((N : ℝ) / 4) * (y.1 ^ 2 + y.2 ^ 2))) := by
              dsimp only [C₁]; ring
      have hb_int : Integrable (fun b : ℝ × ℝ ↦ G (x, a⁻¹ * b.1, a⁻¹ * b.2))
          (volume.prod volume) := by
        let X₀ : ℝ := a * x
        let C_b : ℝ := a⁻¹ ^ (α + (2 * N : ℝ)) * ((2 : ℝ) ^ N * (N.factorial : ℝ)) *
          Real.exp (-(1 / 2) * X₀ ^ 2)
        rw [← Measure.volume_eq_prod ℝ ℝ]
        refine ((integrable_abs_sub_rpow_mul_exp_neg_sq hα
            (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C_b).mono'
          (by dsimp only [G]; fun_prop : Measurable
            fun b : ℝ × ℝ ↦ G (x, a⁻¹ * b.1, a⁻¹ * b.2)).aestronglyMeasurable
          (Eventually.of_forall fun b ↦ ?_)
        have hx_eq : x = a⁻¹ * X₀ := by dsimp only [X₀]; rw [inv_mul_cancel_left₀ ha.ne']
        conv_lhs => rw [hx_eq]
        rw [hscale_pt X₀ b.1 b.2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (hJ_pt_le X₀ b.1 b.2) (by positivity)).trans_eq ?_
        dsimp only [C_b]
        rw [show -(1 / 2 : ℝ) * (X₀ ^ 2 + b.1 ^ 2 + b.2 ^ 2) =
          -(1 / 2 : ℝ) * X₀ ^ 2 + -(1 / 2 : ℝ) * (b.1 ^ 2 + b.2 ^ 2) by ring, Real.exp_add]
        ring
      rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hy_int]
      have inner2 (y₁ : ℝ) : (∫ y₂ : ℝ, G (x, y₁, y₂)) =
          a⁻¹ • ∫ b₂ : ℝ, G (x, y₁, a⁻¹ * b₂) := by
        have hcomp := MeasureTheory.Measure.integral_comp_mul_left
          (fun b₂ : ℝ ↦ G (x, y₁, a⁻¹ * b₂)) a
        simp only [inv_mul_cancel_left₀ ha.ne', abs_of_pos (inv_pos.mpr ha)] at hcomp
        exact hcomp
      simp_rw [inner2, integral_smul]
      have inner1 : (∫ y₁ : ℝ, ∫ b₂ : ℝ, G (x, y₁, a⁻¹ * b₂)) =
          a⁻¹ • ∫ b₁ : ℝ, ∫ b₂ : ℝ, G (x, a⁻¹ * b₁, a⁻¹ * b₂) := by
        have hcomp := MeasureTheory.Measure.integral_comp_mul_left
          (fun b₁ : ℝ ↦ ∫ b₂ : ℝ, G (x, a⁻¹ * b₁, a⁻¹ * b₂)) a
        simp only [inv_mul_cancel_left₀ ha.ne', abs_of_pos (inv_pos.mpr ha)] at hcomp
        exact hcomp
      rw [inner1, smul_smul, ← sq, ← integral_prod _ hb_int, ← Measure.volume_eq_prod ℝ ℝ]
    simp_rw [h1, integral_smul]
    have hx_scale :
        (∫ x : ℝ, ∫ b : ℝ × ℝ, G (x, a⁻¹ * b.1, a⁻¹ * b.2)) =
          a⁻¹ • ∫ X : ℝ, ∫ b : ℝ × ℝ, G (a⁻¹ * X, a⁻¹ * b.1, a⁻¹ * b.2) := by
      have hcomp := MeasureTheory.Measure.integral_comp_mul_left
        (fun X : ℝ ↦ ∫ b : ℝ × ℝ, G (a⁻¹ * X, a⁻¹ * b.1, a⁻¹ * b.2)) a
      simp only [inv_mul_cancel_left₀ ha.ne', abs_of_pos (inv_pos.mpr ha)] at hcomp
      exact hcomp
    rw [hx_scale, smul_smul]
    simp_rw [hscale_pt, integral_const_mul]
    have hJ_int : Integrable (fun q : ℝ × ℝ × ℝ ↦
        ((Real.exp (-(q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) * |q.2.1 - q.2.2| ^ α : ℝ) : ℂ) *
          ((q.1 : ℂ) - Complex.I * q.2.1) ^ N * ((q.1 : ℂ) - Complex.I * q.2.2) ^ N)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ (ℝ × ℝ)]
      exact ((integrable_JAlpha_dom hα (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        ((2 : ℝ) ^ N * (N.factorial : ℝ))).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ hJ_pt_le q.1 q.2.1 q.2.2)
    have hprod_J :
        (∫ X : ℝ, ∫ b : ℝ × ℝ,
          (((Real.exp (-(X ^ 2 + b.1 ^ 2 + b.2 ^ 2)) * |b.1 - b.2| ^ α : ℝ) : ℂ) *
            ((X : ℂ) - Complex.I * b.1) ^ N * ((X : ℂ) - Complex.I * b.2) ^ N)) =
        JAlpha α N := by
      rw [JAlpha_def, Measure.volume_eq_prod ℝ (ℝ × ℝ), integral_prod _ hJ_int]
    rw [hprod_J, Complex.real_smul]
    have ha3 : ((a⁻¹ ^ 2 * a⁻¹ : ℝ) : ℂ) * ((a⁻¹ ^ (α + (2 * N : ℝ)) : ℝ) : ℂ) =
        ((a⁻¹ ^ (3 + α + (2 * N : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hcube : a⁻¹ ^ 2 * a⁻¹ = a⁻¹ ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hcube, ← Real.rpow_add (inv_pos.mpr ha)]
      congr 1; ring
    rw [← mul_assoc, ha3]
  change ((ZAlpha α N)⁻¹ : ℂ) * (∫ x : ℝ, ∫ y : ℝ × ℝ, G (x, y)) = _
  rw [hG_scale, JAlpha_eq hα N, ZAlpha_eq_mul_ZAlphaBase hα hN0, h12_eq]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [ha_inv_rpow]
  have hZB_ne : ZAlphaBase α ≠ 0 := (ZAlphaBase_pos hα).ne'
  have h2N_pos : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hexp_diff :
      ((2 / (N : ℝ)) ^ (1 + 2 / (β : ℝ)))⁻¹ *
        (2 / (N : ℝ)) ^ ((3 + α + (2 * N : ℝ)) / 2) =
      (2 / (N : ℝ)) ^ ((N : ℝ) + 1 / 2) := by
    rw [← Real.rpow_neg h2N_pos.le, ← Real.rpow_add h2N_pos]
    congr 1; dsimp only [α]; ring
  have h2_cancel :
      (2 / (N : ℝ)) ^ ((N : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(N : ℝ)) * Real.sqrt Real.pi =
        Real.sqrt (2 * Real.pi) / (N : ℝ) ^ ((N : ℝ) + 1 / 2) := by
    have h2pow : (2 : ℝ) ^ ((N : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(N : ℝ)) = Real.sqrt 2 := by
      rw [← Real.rpow_add two_pos, show (N : ℝ) + 1 / 2 + -(N : ℝ) = 1 / 2 by ring,
        Real.sqrt_eq_rpow]
    rw [Real.div_rpow two_pos.le hNpos.le, div_mul_eq_mul_div, h2pow, div_mul_eq_mul_div,
      ← Real.sqrt_mul two_pos.le]
  calc ((2 / (N : ℝ)) ^ (1 + 2 / (β : ℝ)) * ZAlphaBase α)⁻¹ *
        ((2 / (N : ℝ)) ^ ((3 + α + (2 * N : ℝ)) / 2) *
          (2 ^ (-(N : ℝ)) * Real.sqrt Real.pi * ZAlphaBase α *
            (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ))))
      = (((2 / (N : ℝ)) ^ (1 + 2 / (β : ℝ)))⁻¹ *
          (2 / (N : ℝ)) ^ ((3 + α + (2 * N : ℝ)) / 2)) *
          ((ZAlphaBase α)⁻¹ * ZAlphaBase α) *
          (2 ^ (-(N : ℝ)) * Real.sqrt Real.pi) *
          (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) := by
        rw [mul_inv]; ring
    _ = ((2 / (N : ℝ)) ^ ((N : ℝ) + 1 / 2) * 2 ^ (-(N : ℝ)) * Real.sqrt Real.pi) *
          (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) := by
        rw [hexp_diff, inv_mul_cancel₀ hZB_ne]; ring
    _ = Real.sqrt (2 * Real.pi) * (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) /
          (N : ℝ) ^ ((N : ℝ) + 1 / 2) := by
        rw [h2_cancel, div_mul_eq_mul_div]

/-- **Theorem 3.2** (`\label{thm:common-L2}`, `\label{eq:common-L2}`), `HasLaw` form:
for any random matrix `H` on `(Ω, P)` with `HasLaw H (gaussianEnsembleLaw β N) P` (`β ∈ {1, 2}`,
`1 ≤ N`),
`𝔼[‖R_N‖_N^2] = √(2π) (1 + 2/β)_N / N^{N + 1/2} = κ_{β, N} h_N`. -/
theorem hasLaw_integral_gaussL2Sq_rotatedPoly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β N : ℕ} (hβ : β ∈ ({1, 2} : Set ℕ)) (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : HasLaw H (gaussianEnsembleLaw β N) P) :
    (∫ ω, gaussL2Sq N (rotatedPoly N (permCharPoly (H ω))) ∂P =
      Real.sqrt (2 * Real.pi) * (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) /
        (N : ℝ) ^ ((N : ℝ) + 1 / 2)) ∧
    (∫ ω, gaussL2Sq N (rotatedPoly N (permCharPoly (H ω))) ∂P =
      kappaBeta β N * hermiteN N) := by
  have hint := integrable_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw (β := β) hN
  have heq : (∫ ω, gaussL2Sq N (rotatedPoly N (permCharPoly (H ω))) ∂P) =
      ∫ A, gaussL2Sq N (rotatedPoly N (permCharPoly A)) ∂(gaussianEnsembleLaw β N) := by
    rw [← hH.map_eq,
      integral_map hH.aemeasurable (hH.map_eq ▸ hint.aestronglyMeasurable)]
  rw [heq]
  exact integral_gaussL2Sq_rotatedPoly_gaussianEnsembleLaw hβ hN

end Papers.arxiv_2608_26038
