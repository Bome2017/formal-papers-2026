module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert J. Kunsch, Marcin Wnuk, "Sharp
   bounds for non-adaptive randomized approximation of high-dimensional vectors",
   arXiv:2608.00148, https://arxiv.org/abs/2608.00148, DOI:
   https://doi.org/10.1016/j.jco.2026.102100. Original paper copyright (c) 2027 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Dimensional Gaussian Measures, Norm Expectations, and Concentration

This module formalizes Appendix A ("Gaussian measures in high dimensions") of Kunsch and Wnuk
(`arXiv:2608.00148`) under standard Lean axioms. For the standard `m`-dimensional Gaussian
distribution pushed forward to `ℓ_p^m` (`PiLp p (fun _ : Fin m ↦ ℝ)`), we establish:

1. **Expectation bounds for `ℓ_p` and `ℓ_∞` norms**: for `1 ≤ p < ∞`,
   `√(2 / π) * m ^ (1 / p) ≤ E ‖Z_m‖_p ≤ √p * m ^ (1 / p)` (with strict upper inequality when
   `2 ≤ p` and `1 ≤ m`), and for `m ≥ e`, `E ‖Z_m‖_∞ ≤ e * √(log m)`.
2. **Gaussian `ℓ_p`-norm concentration (`2 ≤ p < ∞`)**: upper and lower tail bounds
   `P(‖Z_m‖_p > (1 + t) E ‖Z_m‖_p) ≤ exp(-t^2 m^(2/p) / π)` and
   `P(‖Z_m‖_p < (1 - t) E ‖Z_m‖_p) ≤ exp(-t^2 m^(2/p) / π)` for `0 ≤ t`, derived from sharp
   Gaussian Lipschitz concentration and the `ℓ_2 ↪ ℓ_p` contractive embedding.
3. **Euclidean outer-shell mass**: `P(‖Z_m‖_2 ≥ √m / 2) ≥ 1 - exp(-(1 - √(π / 8))^2 m / π) → 1`
   as `m → ∞`, and `P(‖Z_m‖_2 ≥ √m / 2) ≥ 1 / 2` for `16 ≤ m`.
4. **Scaled Gaussian truncation tail bound**: for `2 ≤ p < ∞` and `ε > 0`, with
   `σ = (ε / (2 √p)) m^(-1/p)`, `P(‖σ • Z_m‖_p > ε) < exp(-m^(2/p) / π)`.

## Main declarations

* `Papers.arxiv_2608_00148.stdGaussianPi`, `Papers.arxiv_2608_00148.stdGaussianLp`,
  `Papers.arxiv_2608_00148.stdGaussianLp_two_eq`,
  `Papers.arxiv_2608_00148.integrable_norm_stdGaussianLp`,
  `Papers.arxiv_2608_00148.integrable_rpow_norm_stdGaussianLp`
* `Papers.arxiv_2608_00148.gaussianExBound_lower`,
  `Papers.arxiv_2608_00148.gaussianExBound_upper`,
  `Papers.arxiv_2608_00148.gaussianExBound_upper_strict`,
  `Papers.arxiv_2608_00148.gaussianExBound`
* `Papers.arxiv_2608_00148.gaussianExBound_top`
* `Papers.arxiv_2608_00148.gaussianConcentration_upper`,
  `Papers.arxiv_2608_00148.gaussianConcentration_lower`,
  `Papers.arxiv_2608_00148.gaussianConcentration`
* `Papers.arxiv_2608_00148.measureReal_stdGaussianLp_two_norm_ge_half_sqrt_ge`,
  `Papers.arxiv_2608_00148.tendsto_measureReal_stdGaussianLp_two_norm_ge_half_sqrt`,
  `Papers.arxiv_2608_00148.one_half_le_measureReal_stdGaussianLp_two_norm_ge_half_sqrt`
* `Papers.arxiv_2608_00148.truncationProb_lt`

## Source correspondence

Read against `paper4.tex` (Appendix A):

* `\label{eq:GaussianExBound}`: `gaussianExBound_lower`, `gaussianExBound_upper`,
  `gaussianExBound_upper_strict`, `gaussianExBound`.
* `\label{eq:GaussianExBoundoo}`: `gaussianExBound_top`.
* `\label{lem:GaussianConcentration}`: `gaussianConcentration_upper`,
  `gaussianConcentration_lower`, `gaussianConcentration`.
* `\label{eq:gauss-without-inner-ball}`: `measureReal_stdGaussianLp_two_norm_ge_half_sqrt_ge`,
  `tendsto_measureReal_stdGaussianLp_two_norm_ge_half_sqrt`.
* `\label{eq:P(|Z|>sqrt(n)/2}`: `one_half_le_measureReal_stdGaussianLp_two_norm_ge_half_sqrt`.
* `\label{lem:truncationprob}`: `truncationProb_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_00148

/-! ### 1. Standard `m`-dimensional Gaussian measures on `ℝ^m` and `ℓ_p^m` -/

/-- The standard `m`-dimensional product Gaussian measure `N(0, 1)^⊗m` on `Fin m → ℝ`. -/
def stdGaussianPi (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianPi`. -/
theorem stdGaussianPi_def (m : ℕ) :
    stdGaussianPi m = Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  rfl

/-- The standard `m`-dimensional product Gaussian measure is a probability measure. -/
instance isProbabilityMeasure_stdGaussianPi (m : ℕ) :
    IsProbabilityMeasure (stdGaussianPi m) := by
  rw [stdGaussianPi_def]
  infer_instance

/-- The standard `m`-dimensional Gaussian measure pushed forward to `ℓ_p^m`
(`PiLp p (fun _ : Fin m ↦ ℝ)`). -/
def stdGaussianLp (p : ℝ≥0∞) (m : ℕ) : Measure (PiLp p (fun _ : Fin m ↦ ℝ)) :=
  (stdGaussianPi m).map (WithLp.toLp p)

/-- Definitional unfolding of `stdGaussianLp`. -/
theorem stdGaussianLp_def (p : ℝ≥0∞) (m : ℕ) :
    stdGaussianLp p m = (stdGaussianPi m).map (WithLp.toLp p) := by
  rfl

/-- For every `p` and `m`, `stdGaussianLp p m` is a probability measure. -/
instance isProbabilityMeasure_stdGaussianLp (p : ℝ≥0∞) (m : ℕ) :
    IsProbabilityMeasure (stdGaussianLp p m) where
  measure_univ := by
    rw [stdGaussianLp_def, Measure.map_apply (WithLp.measurable_toLp p _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- At `p = 2`, `stdGaussianLp 2 m` coincides with `stdGaussian (EuclideanSpace ℝ (Fin m))`. -/
theorem stdGaussianLp_two_eq (m : ℕ) :
    stdGaussianLp 2 m = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  rw [stdGaussianLp_def, stdGaussianPi_def, map_pi_eq_stdGaussian]

private lemma rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ i ∈ s, b i) ^ θ ≤ ∑ i ∈ s, b i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hθ0.ne']
  | insert j t hjt ih =>
    have hbj : 0 ≤ b j := hb j (Finset.mem_insert_self j t)
    have hbt : ∀ i ∈ t, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    exact (Real.rpow_add_le_add_rpow hbj (Finset.sum_nonneg hbt) hθ0.le hθ1).trans
      (add_le_add_right (ih hbt) _)

private lemma norm_toLp_le_of_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {m : ℕ}
    (x : Fin m → ℝ) :
    ‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rw [PiLp.norm_toLp]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      PiLp.norm_apply_le (WithLp.toLp p x) i
  · have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (hp.trans hpq)).ne' hq_top
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hp_pos]
    have h4 : ((∑ i : Fin m, ‖x i‖ ^ q.toReal) ^ (p.toReal / q.toReal)) ^ (1 / p.toReal) =
        (∑ i : Fin m, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal) := by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        show p.toReal / q.toReal * (1 / p.toReal) = 1 / q.toReal by field_simp [hp_pos.ne']]
    rw [← h4]
    refine Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) ?_
      (by positivity)
    calc (∑ i : Fin m, ‖x i‖ ^ q.toReal) ^ (p.toReal / q.toReal)
        ≤ ∑ i : Fin m, (‖x i‖ ^ q.toReal) ^ (p.toReal / q.toReal) :=
          rpow_sum_le_sum_rpow_of_le_one Finset.univ (fun i ↦ ‖x i‖ ^ q.toReal)
            (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (div_pos hp_pos hq_pos)
            ((div_le_one hq_pos).mpr hpq_real)
      _ = ∑ i : Fin m, ‖x i‖ ^ p.toReal :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq_pos.ne']

private lemma integrable_exp_quarter_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  have hpdf_eq (x : ℝ) :
      gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 4) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_leb : Integrable
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  exact hint_leb.congr (.of_forall fun x ↦ (hpdf_eq x).symm)

private lemma integrable_rpow_abs_gaussianReal_zero_one {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · let q : ℝ := p / 2
    have hq_pos : 0 < q := by dsimp [q]; linarith
    refine (integrable_exp_quarter_sq_gaussianReal.const_mul ((2 * p) ^ q)).mono'
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
    let u : ℝ := x ^ 2 / 4
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have h1 : u / q ≤ Real.exp (u / q - 1) := by
      linarith [Real.add_one_le_exp (u / q - 1)]
    have h2 : (u / q) ^ q ≤ Real.exp u := by
      calc (u / q) ^ q ≤ (Real.exp (u / q - 1)) ^ q :=
            Real.rpow_le_rpow (div_nonneg hu0 hq_pos.le) h1 hq_pos.le
        _ = Real.exp (u - q) := by
            rw [← Real.exp_mul, show (u / q - 1) * q = u - q by field_simp [hq_pos.ne']]
        _ ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity : 0 ≤ 4 * q) q)
    have hlhs : (4 * q) ^ q * (u / q) ^ q = |x| ^ p := by
      rw [← Real.mul_rpow (by positivity) (div_nonneg hu0 hq_pos.le),
        show 4 * q * (u / q) = |x| ^ (2 : ℝ) by
          dsimp [u]; rw [Real.rpow_two, sq_abs]; field_simp [hq_pos.ne'],
        ← Real.rpow_mul (abs_nonneg x), show 2 * q = p by dsimp [q]; ring]
    have h4q : 4 * q = 2 * p := by dsimp [q]; ring
    rwa [hlhs, h4q] at h3

private lemma integrable_eval_rpow_abs_stdGaussianPi (m : ℕ) (i : Fin m) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : Fin m → ℝ ↦ |x i| ^ r) (stdGaussianPi m) := by
  have hmp : MeasurePreserving (Function.eval i) (stdGaussianPi m) (gaussianReal 0 1) := by
    rw [stdGaussianPi_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  have h1 := integrable_rpow_abs_gaussianReal_zero_one hr
  exact (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1

private lemma integral_eval_rpow_abs_stdGaussianPi (m : ℕ) (i : Fin m) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, |x i| ^ r ∂stdGaussianPi m = ∫ t, |t| ^ r ∂gaussianReal 0 1 := by
  have hmp : MeasurePreserving (Function.eval i) (stdGaussianPi m) (gaussianReal 0 1) := by
    rw [stdGaussianPi_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (continuous_abs.rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable]

/-- For every `1 ≤ p` and `0 ≤ r`, `z ↦ ‖z‖ ^ r` is integrable under `stdGaussianLp p m`. -/
theorem integrable_rpow_norm_stdGaussianLp {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z ↦ ‖z‖ ^ r) (stdGaussianLp p m) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [stdGaussianLp_def,
    integrable_map_measure (by fun_prop) (WithLp.measurable_toLp p _).aemeasurable]
  have hdom : Integrable (fun x : Fin m → ℝ ↦ 1 + (m : ℝ) ^ r * ∑ i : Fin m, |x i| ^ r)
      (stdGaussianPi m) :=
    (integrable_const 1).add <|
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_eval_rpow_abs_stdGaussianPi m i hr).const_mul _
  refine hdom.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  have hle1 : ‖WithLp.toLp p x‖ ≤ ∑ i : Fin m, |x i| := by
    simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using norm_toLp_le_of_le le_rfl hp x
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at hle1 ⊢
    exact Real.rpow_le_one (norm_nonneg _) (hle1.trans zero_le_one) hr
  · rcases le_or_gt r 1 with hr1 | hr1
    · rcases hr.eq_or_lt with rfl | hr0
      · simp only [Real.rpow_zero, one_mul, le_add_iff_nonneg_right]
        positivity
      · have hm1 : 1 ≤ (m : ℝ) ^ r :=
          Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0) hr
        have hsub := rpow_sum_le_sum_rpow_of_le_one Finset.univ (fun i : Fin m ↦ |x i|)
          (fun i _ ↦ abs_nonneg _) hr0 hr1
        have h3 : ‖WithLp.toLp p x‖ ^ r ≤ ∑ i : Fin m, |x i| ^ r :=
          (Real.rpow_le_rpow (norm_nonneg _) hle1 hr).trans hsub
        have h4 : ∑ i : Fin m, |x i| ^ r ≤ (m : ℝ) ^ r * ∑ i : Fin m, |x i| ^ r :=
          le_mul_of_one_le_left (Finset.sum_nonneg fun i _ ↦ by positivity) hm1
        linarith
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hw : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
        simp [Finset.sum_const, hm_pos.ne']
      have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ : Fin m ↦ 1 / (m : ℝ)) (fun i : Fin m ↦ |x i|)
        (fun _ _ ↦ by positivity) hw (fun i _ ↦ abs_nonneg _) hr1.le
      simp_rw [← Finset.mul_sum] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hm_pos.le r)
      rw [← Real.mul_rpow hm_pos.le (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)),
        ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul
      have hrhs : (m : ℝ) ^ r * (1 / (m : ℝ) * ∑ i : Fin m, |x i| ^ r) ≤
          (m : ℝ) ^ r * ∑ i : Fin m, |x i| ^ r := by
        gcongr
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ by positivity)
          ((div_le_one hm_pos).mpr hm1)
      have h3 : ‖WithLp.toLp p x‖ ^ r ≤ (m : ℝ) ^ r * ∑ i : Fin m, |x i| ^ r :=
        (Real.rpow_le_rpow (norm_nonneg _) hle1 hr).trans (hmul.trans hrhs)
      linarith

/-- For every `1 ≤ p`, the `ℓ_p` norm `z ↦ ‖z‖` is integrable under `stdGaussianLp p m`. -/
theorem integrable_norm_stdGaussianLp {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) :
    Integrable (fun z ↦ ‖z‖) (stdGaussianLp p m) := by
  simpa only [Real.rpow_one] using integrable_rpow_norm_stdGaussianLp hp m zero_le_one

/-! ### 2. Expectation bounds for `ℓ_p` and `ℓ_∞` norms of Gaussian vectors -/

/-- Lower bound on the expected `ℓ_p` norm of an `m`-dimensional standard Gaussian vector
(`1 ≤ p < ∞`): `√(2 / π) * m ^ (1 / p) ≤ E ‖Z_m‖_p`. -/
theorem gaussianExBound_lower {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p) ≤
      ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  let Y : (Fin m → ℝ) → PiLp q (fun _ : Fin m ↦ ℝ) :=
    fun x ↦ WithLp.toLp q (fun i ↦ |x i|)
  have hY_norm (x : Fin m → ℝ) : ‖Y x‖ = ‖WithLp.toLp q x‖ := by
    have hq_pos : 0 < q.toReal := by simpa [q, ENNReal.toReal_ofReal hp_pos.le] using hp_pos
    simp [Y, PiLp.norm_eq_sum hq_pos]
  have hY_int : Integrable Y (stdGaussianPi m) := by
    have hnorm_int : Integrable (fun x ↦ ‖WithLp.toLp q x‖) (stdGaussianPi m) := by
      have h := integrable_norm_stdGaussianLp hq1 m
      rw [stdGaussianLp_def, integrable_map_measure (by fun_prop)
        (WithLp.measurable_toLp q _).aemeasurable] at h
      exact h
    exact (Integrable.mono' hnorm_int (by fun_prop) (.of_forall fun x ↦ (hY_norm x).le))
  have hcoord (i : Fin m) :
      (∫ x, Y x ∂stdGaussianPi m) i = Real.sqrt (2 / Real.pi) := by
    let proj_i : PiLp q (fun _ : Fin m ↦ ℝ) →L[ℝ] ℝ := PiLp.proj q (fun _ : Fin m ↦ ℝ) i
    have hproj := proj_i.integral_comp_comm hY_int
    change proj_i (∫ x, Y x ∂stdGaussianPi m) = Real.sqrt (2 / Real.pi)
    rw [← hproj]
    have heval := integral_eval_rpow_abs_stdGaussianPi m i zero_le_one
    simp only [Real.rpow_one] at heval
    have habs : (∫ x, proj_i (Y x) ∂stdGaussianPi m) = ∫ x, |x i| ∂stdGaussianPi m := rfl
    rw [habs, heval, TauCeti.Probability.integral_abs_gaussianReal 1]
    simp
  have hint_eq : ∫ x, Y x ∂stdGaussianPi m =
      WithLp.toLp q (Function.const (Fin m) (Real.sqrt (2 / Real.pi))) :=
    PiLp.ext hcoord
  have hnorm_const :
      ‖WithLp.toLp q (Function.const (Fin m) (Real.sqrt (2 / Real.pi)))‖ =
        Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p) := by
    dsimp only [q]
    rw [PiLp.norm_toLp_const ENNReal.ofReal_ne_top]
    simp only [Fintype.card_fin, NNReal.coe_natCast, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  calc Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p)
      = ‖∫ x, Y x ∂stdGaussianPi m‖ := by rw [hint_eq, hnorm_const]
    _ ≤ ∫ x, ‖Y x‖ ∂stdGaussianPi m := norm_integral_le_integral_norm Y
    _ = ∫ x, ‖WithLp.toLp q x‖ ∂stdGaussianPi m :=
        integral_congr_ae (.of_forall hY_norm)
    _ = ∫ z, ‖z‖ ∂stdGaussianLp q m := by
        rw [stdGaussianLp_def, integral_map (WithLp.measurable_toLp q _).aemeasurable (by fun_prop)]

private lemma integral_exp_quarter_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 1 = Real.sqrt 2 := by
  have hpdf_eq (x : ℝ) :
      gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 4) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_leb : Integrable
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    exact hint_leb.congr (.of_forall fun x ↦ (hpdf_eq x).symm)
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_congr_ae (.of_forall hpdf_eq), integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
  have hdiv : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hsqrt4]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  calc (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (2 * Real.sqrt Real.pi)
      = 2 / Real.sqrt 2 := by field_simp [hpi, h2]
    _ = Real.sqrt 2 := by
        rw [div_eq_iff h2, Real.mul_self_sqrt zero_le_two]

private lemma integral_rpow_abs_gaussianReal_lt_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ∫ t, |t| ^ p ∂gaussianReal 0 1 < p ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  rcases le_or_gt p 4 with hp4 | hp4
  · let r : ℝ := 4 / p
    have hr1 : 1 ≤ r := (one_le_div hp_pos).mpr hp4
    have hu_int : Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) :=
      integrable_rpow_abs_gaussianReal_zero_one hp_pos.le
    have hpow4 (t : ℝ) : (|t| ^ p) ^ r = (t - 0) ^ 4 := by
      have hpr4 : p * r = (4 : ℕ) := by dsimp [r]; field_simp [hp_pos.ne']
      rw [← Real.rpow_mul (abs_nonneg t), hpr4, Real.rpow_natCast, sub_zero]
      have : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]
      ring
    have hu_r_int : Integrable ((fun u : ℝ ↦ u ^ r) ∘ fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) := by
      have h4 : Integrable (fun t : ℝ ↦ |t| ^ (4 : ℝ)) (gaussianReal 0 1) :=
        integrable_rpow_abs_gaussianReal_zero_one (by norm_num)
      refine h4.congr (.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← Real.rpow_mul (abs_nonneg t), show p * r = 4 by dsimp [r]; field_simp [hp_pos.ne']]
    have hjensen := (convexOn_rpow hr1).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hr1)) isClosed_Ici
      (.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg t) p) hu_int hu_r_int
    have hint4 : ∫ t, (|t| ^ p) ^ r ∂gaussianReal 0 1 = 3 := by
      calc ∫ t, (|t| ^ p) ^ r ∂gaussianReal 0 1
          = ∫ t, (t - 0) ^ 4 ∂gaussianReal 0 1 := integral_congr_ae (.of_forall hpow4)
        _ = 3 := by simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    rw [hint4] at hjensen
    have hM_nonneg : 0 ≤ ∫ t, |t| ^ p ∂gaussianReal 0 1 :=
      integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg t) p
    have hlt4 : (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ r < 4 := by linarith
    have hlt_pow := Real.rpow_lt_rpow (Real.rpow_nonneg hM_nonneg r) hlt4
      (div_pos hp_pos (by norm_num : (0 : ℝ) < 4))
    rw [← Real.rpow_mul hM_nonneg, show r * (p / 4) = 1 by dsimp [r]; field_simp [hp_pos.ne'],
      Real.rpow_one] at hlt_pow
    have h4_eq : (4 : ℝ) ^ (p / 4) = (2 : ℝ) ^ (p / 2) := by
      have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      conv_lhs => rw [h42]
      rw [← Real.rpow_mul zero_le_two]
      congr 1
      ring
    exact hlt_pow.trans_le (h4_eq.le.trans (Real.rpow_le_rpow zero_le_two hp (by positivity)))
  · let q : ℝ := p / 2
    have hq2 : 2 ≤ q := by dsimp [q]; linarith
    have hq_pos : 0 < q := by linarith
    have hpt (t : ℝ) : |t| ^ p ≤ (2 * p / Real.exp 1) ^ q * Real.exp (t ^ 2 / 4) := by
      let u : ℝ := t ^ 2 / 4
      have hu0 : 0 ≤ u := by dsimp [u]; positivity
      have h1 : u / q ≤ Real.exp (u / q - 1) := by
        linarith [Real.add_one_le_exp (u / q - 1)]
      have h2 : (u / q) ^ q ≤ Real.exp (u - q) := by
        calc (u / q) ^ q ≤ (Real.exp (u / q - 1)) ^ q :=
              Real.rpow_le_rpow (div_nonneg hu0 hq_pos.le) h1 hq_pos.le
          _ = Real.exp (u - q) := by
              rw [← Real.exp_mul, show (u / q - 1) * q = u - q by field_simp [hq_pos.ne']]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity : 0 ≤ 4 * q) q)
      have hlhs : (4 * q) ^ q * (u / q) ^ q = |t| ^ p := by
        rw [← Real.mul_rpow (by positivity) (div_nonneg hu0 hq_pos.le),
          show 4 * q * (u / q) = |t| ^ (2 : ℝ) by
            dsimp [u]; rw [Real.rpow_two, sq_abs]; field_simp [hq_pos.ne'],
          ← Real.rpow_mul (abs_nonneg t), show 2 * q = p by dsimp [q]; ring]
      have hrhs : (4 * q) ^ q * Real.exp (u - q) =
          (2 * p / Real.exp 1) ^ q * Real.exp (t ^ 2 / 4) := by
        have h4q : 4 * q = 2 * p := by dsimp [q]; ring
        have hexp_sub : Real.exp (u - q) = (Real.exp 1)⁻¹ ^ q * Real.exp u := by
          rw [sub_eq_neg_add, Real.exp_add, Real.inv_rpow (Real.exp_pos 1).le,
            ← Real.exp_mul, one_mul, Real.exp_neg]
        rw [h4q, hexp_sub, ← mul_assoc, ← Real.mul_rpow (by positivity)
          (inv_nonneg.mpr (Real.exp_pos 1).le), ← div_eq_mul_inv]
      rwa [hlhs, hrhs] at h3
    obtain ⟨hexp_int, hexp_val⟩ := integral_exp_quarter_sq_gaussianReal
    have hint_le := integral_mono
      (integrable_rpow_abs_gaussianReal_zero_one hp_pos.le)
      (hexp_int.const_mul ((2 * p / Real.exp 1) ^ q)) hpt
    rw [integral_const_mul, hexp_val] at hint_le
    have hsplit : (2 * p / Real.exp 1) ^ q * Real.sqrt 2 =
        (Real.sqrt 2 * (2 / Real.exp 1) ^ q) * p ^ q := by
      rw [show 2 * p / Real.exp 1 = (2 / Real.exp 1) * p by ring,
        Real.mul_rpow (div_nonneg zero_le_two (Real.exp_pos 1).le) hp_pos.le]
      ring
    rw [hsplit] at hint_le
    have hbase0 : 0 < 2 / Real.exp 1 := div_pos two_pos (Real.exp_pos 1)
    have hbase1 : 2 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr Real.exp_one_gt_two.le
    have hq_mono : (2 / Real.exp 1) ^ q ≤ (2 / Real.exp 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hq2
    have hcoef_lt : Real.sqrt 2 * (2 / Real.exp 1) ^ (2 : ℝ) < 1 := by
      rw [Real.rpow_two, div_pow]
      have hsqrt2 : Real.sqrt 2 < 1.5 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hexp_gt : 2.5 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp_sq : 6.25 < Real.exp 1 ^ 2 := by nlinarith
      rw [show Real.sqrt 2 * (2 ^ 2 / Real.exp 1 ^ 2) = 4 * Real.sqrt 2 / Real.exp 1 ^ 2 by ring,
        div_lt_one (by positivity)]
      linarith
    have hcoef_lt' : Real.sqrt 2 * (2 / Real.exp 1) ^ q < 1 :=
      (mul_le_mul_of_nonneg_left hq_mono (Real.sqrt_nonneg 2)).trans_lt hcoef_lt
    have hpq_lt : (Real.sqrt 2 * (2 / Real.exp 1) ^ q) * p ^ q < 1 * p ^ q :=
      mul_lt_mul_of_pos_right hcoef_lt' (Real.rpow_pos_of_pos hp_pos q)
    rw [one_mul] at hpq_lt
    exact hint_le.trans_lt hpq_lt

private lemma integral_rpow_abs_gaussianReal_le_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    ∫ t, |t| ^ p ∂gaussianReal 0 1 ≤ p ^ (p / 2) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · exact (integral_rpow_abs_gaussianReal_lt_of_two_le hp2).le
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    let r : ℝ := 2 / p
    have hr1 : 1 ≤ r := (one_le_div hp_pos).mpr hp2.le
    have hu_int : Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) :=
      integrable_rpow_abs_gaussianReal_zero_one hp_pos.le
    have hu_r_int : Integrable ((fun u : ℝ ↦ u ^ r) ∘ fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) := by
      have h2 : Integrable (fun t : ℝ ↦ |t| ^ (2 : ℝ)) (gaussianReal 0 1) :=
        integrable_rpow_abs_gaussianReal_zero_one zero_le_two
      refine h2.congr (.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← Real.rpow_mul (abs_nonneg t), show p * r = 2 by dsimp [r]; field_simp [hp_pos.ne']]
    have hjensen := (convexOn_rpow hr1).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hr1)) isClosed_Ici
      (.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg t) p) hu_int hu_r_int
    have hint2 : ∫ t, (|t| ^ p) ^ r ∂gaussianReal 0 1 = 1 := by
      have hcongr (t : ℝ) : (|t| ^ p) ^ r = t ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg t), show p * r = 2 by dsimp [r]; field_simp [hp_pos.ne'],
          Real.rpow_two, sq_abs]
      rw [integral_congr_ae (.of_forall hcongr), TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    rw [hint2] at hjensen
    have hM_nonneg : 0 ≤ ∫ t, |t| ^ p ∂gaussianReal 0 1 :=
      integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg t) p
    have hle1 :=
      Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg r) hjensen (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_mul hM_nonneg, show r * (p / 2) = 1 by dsimp [r]; field_simp [hp_pos.ne'],
      Real.rpow_one, Real.one_rpow] at hle1
    exact hle1.trans (Real.one_le_rpow hp (by positivity))

private lemma integral_norm_stdGaussianLp_le_moment {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m ≤
      (m : ℝ) ^ (1 / p) * (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hf_int : Integrable (fun z ↦ ‖z‖) (stdGaussianLp q m) := integrable_norm_stdGaussianLp hq1 m
  have hfp_int : Integrable ((fun u : ℝ ↦ u ^ p) ∘ fun z ↦ ‖z‖) (stdGaussianLp q m) :=
    integrable_rpow_norm_stdGaussianLp hq1 m hp_pos.le
  have hjensen := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le) isClosed_Ici
    (.of_forall fun z ↦ norm_nonneg z) hf_int hfp_int
  have hnorm_p (x : Fin m → ℝ) : ‖WithLp.toLp q x‖ ^ p = ∑ i : Fin m, |x i| ^ p := by
    have hq_pos : 0 < q.toReal := by simpa [q, ENNReal.toReal_ofReal hp_pos.le] using hp_pos
    rw [PiLp.norm_eq_sum hq_pos]
    simp only [q, ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hint_p : ∫ z, ‖z‖ ^ p ∂stdGaussianLp q m =
      (m : ℝ) * ∫ t, |t| ^ p ∂gaussianReal 0 1 := by
    rw [stdGaussianLp_def,
      integral_map (WithLp.measurable_toLp q _).aemeasurable (by fun_prop),
      integral_congr_ae (.of_forall hnorm_p),
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_eval_rpow_abs_stdGaussianPi m i hp_pos.le]
    simp [integral_eval_rpow_abs_stdGaussianPi m _ hp_pos.le]
  change (∫ z, ‖z‖ ∂stdGaussianLp q m) ^ p ≤ ∫ z, ‖z‖ ^ p ∂stdGaussianLp q m at hjensen
  rw [hint_p] at hjensen
  have hE_nonneg : 0 ≤ ∫ z, ‖z‖ ∂stdGaussianLp q m := integral_nonneg fun z ↦ norm_nonneg z
  have hM_nonneg : 0 ≤ ∫ t, |t| ^ p ∂gaussianReal 0 1 :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg t) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hE_nonneg p) hjensen
    (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul hE_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg m) hM_nonneg] at hpow

/-- Upper bound on the expected `ℓ_p` norm of an `m`-dimensional standard Gaussian vector
(`1 ≤ p < ∞`): `E ‖Z_m‖_p ≤ √p * m ^ (1 / p)`. -/
theorem gaussianExBound_upper {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m ≤
      Real.sqrt p * (m : ℝ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nonneg : 0 ≤ ∫ t, |t| ^ p ∂gaussianReal 0 1 :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg t) p
  have hM_bound : (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p) ≤ Real.sqrt p := by
    calc (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p)
        ≤ (p ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow hM_nonneg (integral_rpow_abs_gaussianReal_le_of_one_le hp)
            (one_div_nonneg.mpr hp_pos.le)
      _ = Real.sqrt p := by
          rw [← Real.rpow_mul hp_pos.le, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp_pos.ne'],
            ← Real.sqrt_eq_rpow]
  calc ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m
      ≤ (m : ℝ) ^ (1 / p) * (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p) :=
        integral_norm_stdGaussianLp_le_moment hp m
    _ ≤ (m : ℝ) ^ (1 / p) * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hM_bound (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    _ = Real.sqrt p * (m : ℝ) ^ (1 / p) := mul_comm _ _

/-- Strict upper bound on the expected `ℓ_p` norm of an `m`-dimensional standard Gaussian vector
for `2 ≤ p < ∞` and `1 ≤ m`: `E ‖Z_m‖_p < √p * m ^ (1 / p)`. -/
theorem gaussianExBound_upper_strict {p : ℝ} (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m <
      Real.sqrt p * (m : ℝ) ^ (1 / p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hM_nonneg : 0 ≤ ∫ t, |t| ^ p ∂gaussianReal 0 1 :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg t) p
  have hM_lt : (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p) < Real.sqrt p := by
    calc (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p)
        < (p ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_lt_rpow hM_nonneg (integral_rpow_abs_gaussianReal_lt_of_two_le hp)
            (one_div_pos.mpr hp_pos)
      _ = Real.sqrt p := by
          rw [← Real.rpow_mul hp_pos.le, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp_pos.ne'],
            ← Real.sqrt_eq_rpow]
  calc ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m
      ≤ (m : ℝ) ^ (1 / p) * (∫ t, |t| ^ p ∂gaussianReal 0 1) ^ (1 / p) :=
        integral_norm_stdGaussianLp_le_moment hp1 m
    _ < (m : ℝ) ^ (1 / p) * Real.sqrt p :=
        mul_lt_mul_of_pos_left hM_lt (Real.rpow_pos_of_pos hm_pos _)
    _ = Real.sqrt p * (m : ℝ) ^ (1 / p) := mul_comm _ _

/-- Two-sided expectation bounds for the `ℓ_p` norm of an `m`-dimensional standard Gaussian vector
(`1 ≤ p < ∞`): `√(2 / π) * m ^ (1 / p) ≤ E ‖Z_m‖_p ≤ √p * m ^ (1 / p)`. -/
theorem gaussianExBound {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p) ≤
        ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m ∧
      ∫ z, ‖z‖ ∂stdGaussianLp (ENNReal.ofReal p) m ≤
        Real.sqrt p * (m : ℝ) ^ (1 / p) :=
  ⟨gaussianExBound_lower hp m, gaussianExBound_upper hp m⟩

/-- Upper bound on the expected `ℓ_∞` norm of an `m`-dimensional standard Gaussian vector for
`e ≤ m`: `E ‖Z_m‖_∞ ≤ e * √(log m)`. -/
theorem gaussianExBound_top {m : ℕ} (hm : Real.exp 1 ≤ (m : ℝ)) :
    ∫ z, ‖z‖ ∂stdGaussianLp ⊤ m ≤ Real.exp 1 * Real.sqrt (Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := (Real.exp_pos 1).trans_le hm
  let p : ℝ := Real.log (m : ℝ)
  have hp1 : 1 ≤ p := by
    dsimp [p]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hm
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp1
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have htop_int : Integrable (fun x ↦ ‖WithLp.toLp ⊤ x‖) (stdGaussianPi m) := by
    have h := integrable_norm_stdGaussianLp (le_top : (1 : ℝ≥0∞) ≤ ⊤) m
    rw [stdGaussianLp_def, integrable_map_measure (by fun_prop)
      (WithLp.measurable_toLp ⊤ _).aemeasurable] at h
    exact h
  have hq_int : Integrable (fun x ↦ ‖WithLp.toLp q x‖) (stdGaussianPi m) := by
    have h := integrable_norm_stdGaussianLp hq1 m
    rw [stdGaussianLp_def, integrable_map_measure (by fun_prop)
      (WithLp.measurable_toLp q _).aemeasurable] at h
    exact h
  have hm_pow : (m : ℝ) ^ (1 / p) = Real.exp 1 := by
    have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rw [Real.rpow_def_of_pos hm_pos, mul_one_div_cancel hp_ne]
  calc ∫ z, ‖z‖ ∂stdGaussianLp ⊤ m
      = ∫ x, ‖WithLp.toLp ⊤ x‖ ∂stdGaussianPi m := by
          rw [stdGaussianLp_def,
            integral_map (WithLp.measurable_toLp ⊤ _).aemeasurable (by fun_prop)]
    _ ≤ ∫ x, ‖WithLp.toLp q x‖ ∂stdGaussianPi m :=
          integral_mono htop_int hq_int fun x ↦ norm_toLp_le_of_le hq1 le_top x
    _ = ∫ z, ‖z‖ ∂stdGaussianLp q m := by
          rw [stdGaussianLp_def,
            integral_map (WithLp.measurable_toLp q _).aemeasurable (by fun_prop)]
    _ ≤ Real.sqrt p * (m : ℝ) ^ (1 / p) := gaussianExBound_upper hp1 m
    _ = Real.exp 1 * Real.sqrt (Real.log (m : ℝ)) := by rw [hm_pow, mul_comm]

/-! ### 3. Concentration of `ℓ_p` norms of Gaussian vectors (`2 ≤ p < ∞`) -/

private lemma lipschitzWith_norm_toLp_of_two_le {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖WithLp.toLp (ENNReal.ofReal p) x.ofLp‖) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq2 : (2 : ℝ≥0∞) ≤ q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ q) := ⟨one_le_two.trans hq2⟩
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  calc |‖WithLp.toLp q x.ofLp‖ - ‖WithLp.toLp q y.ofLp‖|
      ≤ ‖WithLp.toLp q x.ofLp - WithLp.toLp q y.ofLp‖ := abs_norm_sub_norm_le _ _
    _ = ‖WithLp.toLp q (x - y).ofLp‖ := rfl
    _ ≤ ‖WithLp.toLp 2 (x - y).ofLp‖ := norm_toLp_le_of_le one_le_two hq2 (x - y).ofLp
    _ = ‖x - y‖ := rfl

private lemma exp_concentration_bound_le {p : ℝ} (hp : 1 ≤ p) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let E := ∫ w, ‖w‖ ∂stdGaussianLp (ENNReal.ofReal p) m
    Real.exp (-(t * E) ^ 2 / 2) ≤ Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) := by
  intro E
  have hlow : Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p) ≤ E := gaussianExBound_lower hp m
  have hprod_le : t * (Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p)) ≤ t * E :=
    mul_le_mul_of_nonneg_left hlow ht
  have hsq_le : (t * (Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p))) ^ 2 ≤ (t * E) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod_le 2
  have hsq_eq : (t * (Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / p))) ^ 2 / 2 =
      (t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi := by
    have hm_sq : ((m : ℝ) ^ (1 / p)) ^ 2 = (m : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
        show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi), hm_sq]
    field_simp [Real.pi_pos.ne']
  refine Real.exp_le_exp.mpr ?_
  have hdiv := div_le_div_of_nonneg_right hsq_le zero_le_two
  rw [hsq_eq] at hdiv
  rw [neg_div, neg_div]
  linarith

/-- Upper tail concentration bound for the `ℓ_p` norm of an `m`-dimensional standard Gaussian
vector (`2 ≤ p < ∞`, `0 ≤ t`):
`P(‖Z_m‖_p > (1 + t) E ‖Z_m‖_p) ≤ exp(-t^2 m^(2/p) / π)`. -/
theorem gaussianConcentration_upper {p : ℝ} (hp : 2 ≤ p) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianLp (ENNReal.ofReal p) m).real
        {z | (1 + t) * (∫ w, ‖w‖ ∂stdGaussianLp (ENNReal.ofReal p) m) < ‖z‖} ≤
      Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) := by
  have hp1 : 1 ≤ p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  let g : (Fin m → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp q x‖
  let E : ℝ := ∫ w, ‖w‖ ∂stdGaussianLp q m
  have hE_eq : E = ∫ y, g y ∂stdGaussianPi m := by
    dsimp [E, g]
    rw [stdGaussianLp_def, integral_map (WithLp.measurable_toLp q _).aemeasurable (by fun_prop)]
  have hE_nonneg : 0 ≤ E := integral_nonneg fun z ↦ norm_nonneg z
  have hε : 0 ≤ t * E := mul_nonneg ht hE_nonneg
  have hmeas : MeasurableSet {z : PiLp q (fun _ : Fin m ↦ ℝ) | (1 + t) * E < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hsub : (WithLp.toLp q ⁻¹' {z : PiLp q (fun _ : Fin m ↦ ℝ) | (1 + t) * E < ‖z‖}) ⊆
      {x : Fin m → ℝ | t * E ≤ g x - ∫ y, g y ∂stdGaussianPi m} := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hx
    rw [Set.mem_ofPred_eq, ← hE_eq]
    dsimp [g]
    linarith
  have hconc := ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := g) (lipschitzWith_norm_toLp_of_two_le hp m) hε
  simp only [NNReal.coe_one, one_pow, mul_one] at hconc
  calc (stdGaussianLp q m).real {z | (1 + t) * E < ‖z‖}
      = (stdGaussianPi m).real (WithLp.toLp q ⁻¹' {z | (1 + t) * E < ‖z‖}) := by
          rw [stdGaussianLp_def, map_measureReal_apply (WithLp.measurable_toLp q _) hmeas]
    _ ≤ (stdGaussianPi m).real {x | t * E ≤ g x - ∫ y, g y ∂stdGaussianPi m} :=
          measureReal_mono hsub
    _ ≤ Real.exp (-(t * E) ^ 2 / 2) := by
          simpa only [stdGaussianPi_def] using hconc
    _ ≤ Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) :=
          exp_concentration_bound_le hp1 m ht

/-- Lower tail concentration bound for the `ℓ_p` norm of an `m`-dimensional standard Gaussian
vector (`2 ≤ p < ∞`, `0 ≤ t`):
`P(‖Z_m‖_p < (1 - t) E ‖Z_m‖_p) ≤ exp(-t^2 m^(2/p) / π)`. -/
theorem gaussianConcentration_lower {p : ℝ} (hp : 2 ≤ p) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianLp (ENNReal.ofReal p) m).real
        {z | ‖z‖ < (1 - t) * (∫ w, ‖w‖ ∂stdGaussianLp (ENNReal.ofReal p) m)} ≤
      Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) := by
  have hp1 : 1 ≤ p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  let g : (Fin m → ℝ) → ℝ := fun x ↦ -‖WithLp.toLp q x‖
  let E : ℝ := ∫ w, ‖w‖ ∂stdGaussianLp q m
  have hE_eq : ∫ y, g y ∂stdGaussianPi m = -E := by
    dsimp [E, g]
    rw [integral_neg, stdGaussianLp_def,
      integral_map (WithLp.measurable_toLp q _).aemeasurable (by fun_prop)]
  have hE_nonneg : 0 ≤ E := integral_nonneg fun z ↦ norm_nonneg z
  have hε : 0 ≤ t * E := mul_nonneg ht hE_nonneg
  have hmeas : MeasurableSet {z : PiLp q (fun _ : Fin m ↦ ℝ) | ‖z‖ < (1 - t) * E} :=
    measurableSet_lt measurable_norm measurable_const
  have hsub : (WithLp.toLp q ⁻¹' {z : PiLp q (fun _ : Fin m ↦ ℝ) | ‖z‖ < (1 - t) * E}) ⊆
      {x : Fin m → ℝ | t * E ≤ g x - ∫ y, g y ∂stdGaussianPi m} := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hx
    rw [Set.mem_ofPred_eq, hE_eq]
    dsimp [g]
    linarith
  have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin m) ↦ g x.ofLp) := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    have h := (lipschitzWith_norm_toLp_of_two_le hp m).dist_le_mul x y
    simpa [g, Real.dist_eq, abs_sub_comm] using h
  have hconc := ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := g) hlip hε
  simp only [NNReal.coe_one, one_pow, mul_one] at hconc
  calc (stdGaussianLp q m).real {z | ‖z‖ < (1 - t) * E}
      = (stdGaussianPi m).real (WithLp.toLp q ⁻¹' {z | ‖z‖ < (1 - t) * E}) := by
          rw [stdGaussianLp_def, map_measureReal_apply (WithLp.measurable_toLp q _) hmeas]
    _ ≤ (stdGaussianPi m).real {x | t * E ≤ g x - ∫ y, g y ∂stdGaussianPi m} :=
          measureReal_mono hsub
    _ ≤ Real.exp (-(t * E) ^ 2 / 2) := by
          simpa only [stdGaussianPi_def] using hconc
    _ ≤ Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) :=
          exp_concentration_bound_le hp1 m ht

/-- Combined upper and lower tail concentration bounds for the `ℓ_p` norm of an `m`-dimensional
standard Gaussian vector (`2 ≤ p < ∞`, `0 ≤ t`). -/
theorem gaussianConcentration {p : ℝ} (hp : 2 ≤ p) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianLp (ENNReal.ofReal p) m).real
          {z | (1 + t) * (∫ w, ‖w‖ ∂stdGaussianLp (ENNReal.ofReal p) m) < ‖z‖} ≤
        Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) ∧
      (stdGaussianLp (ENNReal.ofReal p) m).real
          {z | ‖z‖ < (1 - t) * (∫ w, ‖w‖ ∂stdGaussianLp (ENNReal.ofReal p) m)} ≤
        Real.exp (-(t ^ 2 * (m : ℝ) ^ (2 / p)) / Real.pi) :=
  ⟨gaussianConcentration_upper hp m ht, gaussianConcentration_lower hp m ht⟩

/-! ### 4. Euclidean outer-shell probability estimates -/

/-- Lower bound on the standard Gaussian probability outside the Euclidean ball of radius `√m / 2`:
`1 - exp(-(1 - √(π / 8))^2 m / π) ≤ P(‖Z_m‖_2 ≥ √m / 2)`. -/
theorem measureReal_stdGaussianLp_two_norm_ge_half_sqrt_ge (m : ℕ) :
    1 - Real.exp (-((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi) ≤
      (stdGaussianLp 2 m).real {z | Real.sqrt (m : ℝ) / 2 ≤ ‖z‖} := by
  let t : ℝ := 1 - Real.sqrt (Real.pi / 8)
  have ht_pos : 0 < t := by
    dsimp [t]
    have hpi8 : Real.pi / 8 < 1 := by linarith [Real.pi_lt_four]
    have hsqrt_lt : Real.sqrt (Real.pi / 8) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hpi8)
    linarith
  have hofReal2 : ENNReal.ofReal (2 : ℝ) = 2 := ENNReal.ofReal_ofNat 2
  let E : ℝ := ∫ w, ‖w‖ ∂stdGaussianLp 2 m
  have hlow2 : Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / (2 : ℝ)) ≤ E := by
    have h := gaussianExBound_lower (p := 2) one_le_two m
    rwa [hofReal2] at h
  have hhalf_le : Real.sqrt (m : ℝ) / 2 ≤ (1 - t) * E := by
    have h1t : 1 - t = Real.sqrt (Real.pi / 8) := by dsimp [t]; ring
    have hprod : Real.sqrt (Real.pi / 8) * (Real.sqrt (2 / Real.pi) * (m : ℝ) ^ (1 / (2 : ℝ))) =
        Real.sqrt (m : ℝ) / 2 := by
      have hmul_pi : Real.pi / 8 * (2 / Real.pi) = (1 / 2 : ℝ) ^ 2 := by
        field_simp [Real.pi_pos.ne']
        ring
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 8), hmul_pi,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow]
      ring
    rw [h1t, ← hprod]
    exact mul_le_mul_of_nonneg_left hlow2 (Real.sqrt_nonneg _)
  let s : Set (PiLp 2 (fun _ : Fin m ↦ ℝ)) := {z | Real.sqrt (m : ℝ) / 2 ≤ ‖z‖}
  have hs_meas : MeasurableSet s := measurableSet_le measurable_const measurable_norm
  have hcompl_eq : (stdGaussianLp 2 m).real s = 1 - (stdGaussianLp 2 m).real sᶜ := by
    have h := measureReal_add_measureReal_compl (μ := stdGaussianLp 2 m) hs_meas
    have huniv : (stdGaussianLp 2 m).real Set.univ = 1 := by simp [Measure.real]
    linarith
  have hcompl_sub : sᶜ ⊆ {z : PiLp 2 (fun _ : Fin m ↦ ℝ) | ‖z‖ < (1 - t) * E} := by
    intro z hz
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
    exact Set.mem_ofPred_eq.mpr (hz.trans_le hhalf_le)
  have hconc : (stdGaussianLp 2 m).real {z | ‖z‖ < (1 - t) * E} ≤
      Real.exp (-(t ^ 2 * (m : ℝ)) / Real.pi) := by
    have h := gaussianConcentration_lower (p := 2) le_rfl m ht_pos.le
    rw [hofReal2, div_self (two_ne_zero' ℝ), Real.rpow_one] at h
    exact h
  have hcompl_le : (stdGaussianLp 2 m).real sᶜ ≤ Real.exp (-(t ^ 2 * (m : ℝ)) / Real.pi) :=
    (measureReal_mono hcompl_sub).trans hconc
  rw [hcompl_eq]
  linarith

/-- As the dimension `m → ∞`, the standard Gaussian mass outside the Euclidean ball of radius
`√m / 2` converges to `1`. -/
theorem tendsto_measureReal_stdGaussianLp_two_norm_ge_half_sqrt :
    Filter.Tendsto
      (fun m : ℕ ↦ (stdGaussianLp 2 m).real {z | Real.sqrt (m : ℝ) / 2 ≤ ‖z‖})
      Filter.atTop (nhds 1) := by
  let c : ℝ := (1 - Real.sqrt (Real.pi / 8)) ^ 2 / Real.pi
  have hc_pos : 0 < c := by
    dsimp [c]
    have hpi8 : Real.pi / 8 < 1 := by linarith [Real.pi_lt_four]
    have hsqrt_lt : Real.sqrt (Real.pi / 8) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hpi8)
    have hsub : 0 < 1 - Real.sqrt (Real.pi / 8) := by linarith
    positivity
  have hlin : Filter.Tendsto (fun m : ℕ ↦ c * (m : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto
      (fun m : ℕ ↦ Real.exp (-((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi))
      Filter.atTop (nhds 0) := by
    have hneg := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlin)
    refine hneg.congr fun m ↦ ?_
    dsimp [Function.comp_def, c]
    congr 1
    ring
  have hlow_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ 1 - Real.exp (-((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tendsto tendsto_const_nhds
    measureReal_stdGaussianLp_two_norm_ge_half_sqrt_ge fun m ↦ ?_
  calc (stdGaussianLp 2 m).real {z | Real.sqrt (m : ℝ) / 2 ≤ ‖z‖}
      ≤ (stdGaussianLp 2 m).real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real]

/-- For every dimension `16 ≤ m`, at least half of the standard Gaussian mass lies outside the
Euclidean ball of radius `√m / 2`: `1 / 2 ≤ P(‖Z_m‖_2 ≥ √m / 2)`. -/
theorem one_half_le_measureReal_stdGaussianLp_two_norm_ge_half_sqrt {m : ℕ} (hm : 16 ≤ m) :
    (1 : ℝ) / 2 ≤ (stdGaussianLp 2 m).real {z | Real.sqrt (m : ℝ) / 2 ≤ ‖z‖} := by
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsqrt_lt : Real.sqrt (Real.pi / 8) < 0.627 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have h1t_gt : 0.373 < 1 - Real.sqrt (Real.pi / 8) := by linarith
  have hsq_gt : 0.373 ^ 2 < (1 - Real.sqrt (Real.pi / 8)) ^ 2 := by nlinarith
  have hm_real : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hnum_gt : 0.373 ^ 2 * 16 ≤ (1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ) :=
    mul_le_mul hsq_gt.le hm_real (by norm_num) (sq_nonneg _)
  have hquot_gt : (0.373 ^ 2 * 16) / 3.1416 <
      ((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi := by
    calc (0.373 ^ 2 * 16) / 3.1416
        ≤ ((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / 3.1416 :=
          div_le_div_of_nonneg_right hnum_gt (by norm_num)
      _ < ((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi :=
          div_lt_div_of_pos_left (by positivity) Real.pi_pos hpi_lt
  have hlog2_lt : Real.log 2 < ((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi :=
    lt_trans Real.log_two_lt_d9 (lt_of_le_of_lt (by norm_num) hquot_gt)
  have hexp_lt : Real.exp (-((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi) < 1 / 2 := by
    have hneg_lt : -((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi < -Real.log 2 := by
      rw [neg_div]
      linarith
    calc Real.exp (-((1 - Real.sqrt (Real.pi / 8)) ^ 2 * (m : ℝ)) / Real.pi)
        < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hneg_lt
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  linarith [measureReal_stdGaussianLp_two_norm_ge_half_sqrt_ge m]

/-! ### 5. Truncation probability bound for scaled Gaussian measures -/

/-- Strict upper bound on the `ℓ_p`-ball truncation tail of a scaled `m`-dimensional Gaussian
vector (`2 ≤ p < ∞`, `0 < ε`): with `σ = (ε / (2 √p)) m^(-1/p)`,
`P(‖σ • Z_m‖_p > ε) < exp(-m^(2/p) / π)`. -/
theorem truncationProb_lt {p : ℝ} (hp : 2 ≤ p) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let σ : ℝ := (ε / (2 * Real.sqrt p)) * (m : ℝ) ^ (-(1 / p))
    (stdGaussianLp (ENNReal.ofReal p) m).real {z | ε < ‖σ • z‖} <
      Real.exp (-((m : ℝ) ^ (2 / p)) / Real.pi) := by
  intro σ
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hempty : {z : PiLp q (fun _ : Fin 0 ↦ ℝ) | ε < ‖σ • z‖} = ∅ := by
      ext z
      have hz0 : z = 0 := Subsingleton.elim z 0
      simp [hz0, hε.not_gt]
    rw [hempty, measureReal_empty]
    exact Real.exp_pos _
  · have hm1 : 1 ≤ m := hm_pos
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hsqrt_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hσ_pos : 0 < σ := by
      dsimp [σ]
      positivity
    have hσ_inv : σ * (2 * Real.sqrt p * (m : ℝ) ^ (1 / p)) = ε := by
      dsimp [σ]
      have hm_cancel : (m : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / p) = 1 := by
        rw [← Real.rpow_add hm_real, neg_add_cancel, Real.rpow_zero]
      calc ε / (2 * Real.sqrt p) * (m : ℝ) ^ (-(1 / p)) *
            (2 * Real.sqrt p * (m : ℝ) ^ (1 / p))
          = (ε / (2 * Real.sqrt p) * (2 * Real.sqrt p)) *
              ((m : ℝ) ^ (-(1 / p)) * (m : ℝ) ^ (1 / p)) := by ring
        _ = ε := by rw [hm_cancel, mul_one, div_mul_cancel₀ _ (by positivity)]
    let E : ℝ := ∫ w, ‖w‖ ∂stdGaussianLp q m
    have hE_pos : 0 < E := by
      refine lt_of_lt_of_le ?_ (gaussianExBound_lower hp1 m)
      positivity
    have hE_lt : E < Real.sqrt p * (m : ℝ) ^ (1 / p) :=
      gaussianExBound_upper_strict hp hm1
    let t : ℝ := 2 * Real.sqrt p * (m : ℝ) ^ (1 / p) / E - 1
    have ht_gt_one : 1 < t := by
      dsimp [t]
      have hdiv : 2 < 2 * Real.sqrt p * (m : ℝ) ^ (1 / p) / E := by
        rw [lt_div_iff₀ hE_pos]
        linarith
      linarith
    have h1t_E : (1 + t) * E = 2 * Real.sqrt p * (m : ℝ) ^ (1 / p) := by
      dsimp [t]
      rw [add_sub_cancel, div_mul_cancel₀ _ hE_pos.ne']
    have hset_eq : {z : PiLp q (fun _ : Fin m ↦ ℝ) | ε < ‖σ • z‖} =
        {z : PiLp q (fun _ : Fin m ↦ ℝ) | (1 + t) * E < ‖z‖} := by
      ext z
      simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, h1t_E]
      rw [← hσ_inv, mul_lt_mul_iff_right₀ hσ_pos]
    rw [hset_eq]
    have hconc := gaussianConcentration_upper hp m (zero_le_one.trans ht_gt_one.le)
    refine hconc.trans_lt (Real.exp_lt_exp.mpr ?_)
    have ht_sq : 1 < t ^ 2 := one_lt_pow₀ ht_gt_one two_ne_zero
    have hm_rpow_pos : 0 < (m : ℝ) ^ (2 / p) := Real.rpow_pos_of_pos hm_real _
    have hmul_lt : (m : ℝ) ^ (2 / p) < t ^ 2 * (m : ℝ) ^ (2 / p) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht_sq hm_rpow_pos
    have hdiv_lt := div_lt_div_of_pos_right hmul_lt Real.pi_pos
    rw [neg_div, neg_div]
    linarith

end Papers.arxiv_2608_00148
