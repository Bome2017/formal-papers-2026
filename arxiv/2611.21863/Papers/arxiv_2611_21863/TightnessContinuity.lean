module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_21863.LeCamBounds

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Hellinger Tightness, KL Continuity, and Concentration Estimation

This module formalizes Hellinger tightness bounds (`\label{prop:tight}`) and the concentration
estimation minimax lower bound (`\label{cor:estimation}`) from Section 4.3, together with the
KL continuity lemma (`\label{lem:continuity}`) from Appendix B, of Dharmawan and Chin,
*When Is Membership Graded? Identifiability and Resolution Limits of a Graded Gaussian Mixture
Model* (`arXiv:2611.21863v1`).

## Main definitions

- `Papers.arxiv_2611_21863.hellingerAffinity`: the general measure-theoretic Hellinger affinity
  `∫ √((dμ/d(μ+ν)) (dν/d(μ+ν))) d(μ+ν)`.
- `Papers.arxiv_2611_21863.symHellingerSq`: the squared Hellinger distance
  `H²(f_θ, G_θ) = (1 / 2) ∫ (√f_θ - √G_θ)²` between the symmetric graded model and its
  moment-matched look-alike.
- `Papers.arxiv_2611_21863.lrtTest`: the likelihood-ratio test
  `φ⋆(x) = decide (∏ i, f_θ(x_i) < ∏ i, G_θ(x_i))`.

## Main results

- `Papers.arxiv_2611_21863.hellingerAffinity_eq_integral_sqrt_mul_of_withDensity`,
  `Papers.arxiv_2611_21863.one_sub_symHellingerSq_eq_integral_sqrt_mul`,
  `Papers.arxiv_2611_21863.one_sub_symHellingerSq_eq_hellingerAffinity`,
  `Papers.arxiv_2611_21863.symHellingerSq_pos`,
  `Papers.arxiv_2611_21863.symHellingerSq_lt_one`,
  `Papers.arxiv_2611_21863.hellingerAffinity_pi_symG2M2_lookalike`,
  `Papers.arxiv_2611_21863.tight_lower_bound`,
  `Papers.arxiv_2611_21863.lrtTest_measurable`,
  `Papers.arxiv_2611_21863.tight_lrt_upper_bound`,
  `Papers.arxiv_2611_21863.tight_sample_size_lower_bound`,
  `Papers.arxiv_2611_21863.tight_sample_size_upper_bound` (`prop:tight`): Hellinger tightness
  bounds `(1 / 2)(1 - H²)²ⁿ ≤ Pⁿ(φ = 1) + Qⁿ(φ = 0)` and LRT error `≤ (1 - H²)ⁿ`, with the
  resulting logarithmic bracket on minimal sample sizes.
- `Papers.arxiv_2611_21863.tendsto_symG2M2Density_lookalike_nhdsGT_zero`,
  `Papers.arxiv_2611_21863.tendsto_klDiv_symG2M2_lookalike_nhdsGT_zero` (`lem:continuity`):
  continuity `KL(f_θ ‖ f_{θ_ε}) → KL(f_θ ‖ G_θ)` as `ε → 0⁺` in the platykurtic regime `γ₂ < 0`.
- `Papers.arxiv_2611_21863.estimation_concentration_lower_bound` (`cor:estimation`): two-point
  Le Cam minimax lower bound `1 / 4 - η` on estimating the concentration parameter `c = 2r`.

## Source correspondence

- `sections/graded_vs_hard.tex` (`\label{prop:tight}`,
  `\label{cor:estimation}`).
- `sections/appendix_proofs.tex` (`\label{lem:continuity}`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2611_21863

/-! ### Hellinger affinity, squared Hellinger distance, and `lrtTest` -/

/-- General measure-theoretic Hellinger affinity
`∫ x, √((dμ/d(μ+ν))(x) * (dν/d(μ+ν))(x)) d(μ+ν)`. -/
def hellingerAffinity {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν)

/-- Unfolding lemma for `hellingerAffinity`. -/
theorem hellingerAffinity_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    hellingerAffinity μ ν =
      ∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) :=
  (rfl)

/-- Squared Hellinger distance `H²(f_θ, G_θ) = (1 / 2) ∫ (√f_θ - √G_θ)²` (`prop:tight`). -/
def symHellingerSq (s r t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, (√(symG2M2Density s r t x) - √(lookalikeDensity s r t x)) ^ 2

/-- Unfolding lemma for `symHellingerSq`. -/
theorem symHellingerSq_def (s r t : ℝ) :
    symHellingerSq s r t =
      (1 / 2 : ℝ) * ∫ x, (√(symG2M2Density s r t x) - √(lookalikeDensity s r t x)) ^ 2 :=
  (rfl)

/-- Likelihood-ratio test `φ⋆(x) = decide (∏ i, f_θ(x_i) < ∏ i, G_θ(x_i))` (`prop:tight`). -/
def lrtTest (s r t : ℝ) (n : ℕ) (x : Fin n → ℝ) : Bool :=
  decide (∏ i, symG2M2Density s r t (x i) < ∏ i, lookalikeDensity s r t (x i))

/-- Unfolding lemma for `lrtTest`. -/
theorem lrtTest_def (s r t : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    lrtTest s r t n x =
      decide (∏ i, symG2M2Density s r t (x i) < ∏ i, lookalikeDensity s r t (x i)) :=
  (rfl)

/-! ### Hellinger tightness bounds (`prop:tight`) -/

private lemma integrable_and_integral_of_withDensity_prob {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    Integrable f ∧ ∫ x, f x = 1 := by
  have hmass : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have h := measure_univ (μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hint := (integrable_toReal_of_lintegral_ne_top hf_meas.ennreal_ofReal.aemeasurable
    (by rw [hmass]; exact ENNReal.one_ne_top)).congr
      (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hf_nn x))
  have hof : ENNReal.ofReal (∫ x, f x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn), hmass, ENNReal.ofReal_one]
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) zero_le_one).mp hof⟩

private lemma integrable_lookalikeDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Integrable (lookalikeDensity s r t) := by
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  have hprob :
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (lookalikeDensity s r t x)) :=
    by rw [← lookalikeMeasure_eq_withDensity hr ht]; infer_instance
  exact (integrable_and_integral_of_withDensity_prob
    (continuous_lookalikeDensity hr ht).measurable (lookalikeDensity_nonneg s r t) hprob).1

private lemma integral_lookalikeDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ x, lookalikeDensity s r t x = 1 := by
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  have hprob :
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (lookalikeDensity s r t x)) :=
    by rw [← lookalikeMeasure_eq_withDensity hr ht]; infer_instance
  exact (integrable_and_integral_of_withDensity_prob
    (continuous_lookalikeDensity hr ht).measurable (lookalikeDensity_nonneg s r t) hprob).2

private lemma integrable_symG2M2Density {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Integrable (symG2M2Density s r t) := by
  rw [show symG2M2Density s r t = g2m2Density s (-s) t t r r from
    funext fun x ↦ symG2M2Density_def s r t x]
  exact integrable_g2m2Density hr hr ht ht

private lemma integrable_sqrt_mul_of_integrable {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hfi : Integrable f ρ) (hgi : Integrable g ρ) :
    Integrable (fun x ↦ √(f x * g x)) ρ := by
  refine ((hfi.add hgi).div_const 2).mono' ((hf.mul hg).sqrt.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (hf0 x)]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (√(f x) - √(g x)), Real.sq_sqrt (hf0 x), Real.sq_sqrt (hg0 x)]

/-- For measures with nonnegative integrable densities `f, g` relative to a σ-finite reference
measure `ρ`, `hellingerAffinity` equals `∫ x, √(f x * g x) ∂ρ`. -/
theorem hellingerAffinity_eq_integral_sqrt_mul_of_withDensity {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [SigmaFinite ρ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfi : Integrable f ρ) (hgi : Integrable g ρ) :
    hellingerAffinity (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, √(f x * g x) ∂ρ := by
  let μ := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν := ρ.withDensity fun x ↦ ENNReal.ofReal (g x)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]
    exact ENNReal.ofReal_ne_top)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
    exact ENNReal.ofReal_ne_top)
  have hsum : μ + ν = ρ.withDensity fun x ↦ ENNReal.ofReal (f x + g x) := by
    rw [← withDensity_add_right _ hg.ennreal_ofReal]; congr 1; funext x
    exact (ENNReal.ofReal_add (hf0 x) (hg0 x)).symm
  have h1 := Measure.rnDeriv_mul_rnDeriv (κ := ρ)
    (Measure.AbsolutelyContinuous.rfl.add_right ν : μ ≪ μ + ν)
  have h2 := Measure.rnDeriv_mul_rnDeriv (κ := ρ)
    (Measure.AbsolutelyContinuous.rfl.add_right' μ : ν ≪ μ + ν)
  have hrn_μ := Measure.rnDeriv_withDensity ρ hf.ennreal_ofReal
  have hrn_ν := Measure.rnDeriv_withDensity ρ hg.ennreal_ofReal
  have hrn_sum : (μ + ν).rnDeriv ρ =ᵐ[ρ] fun x ↦ ENNReal.ofReal (f x + g x) := by
    rw [hsum]; exact Measure.rnDeriv_withDensity ρ (hf.add hg).ennreal_ofReal
  rw [hellingerAffinity_def,
    show (∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν)) =
      ∫ x, √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) ∂(
        ρ.withDensity fun x ↦ ENNReal.ofReal (f x + g x)) by rw [hsum],
    TauCeti.Probability.integral_withDensity_ofReal (ρ := fun x ↦ f x + g x)
      (hf.add hg).aemeasurable (ae_of_all _ fun x ↦ add_nonneg (hf0 x) (hg0 x))]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, hrn_μ, hrn_ν, hrn_sum] with x hx1 hx2 hfx hgx hsumx
  rw [smul_eq_mul]
  by_cases hpos : 0 < f x + g x
  · have ha1 : (μ.rnDeriv (μ + ν) x).toReal * (f x + g x) = f x := by
      simpa [Pi.mul_apply, ENNReal.toReal_mul, hsumx,
        ENNReal.toReal_ofReal (add_nonneg (hf0 x) (hg0 x)), ENNReal.toReal_ofReal (hf0 x)]
        using congrArg ENNReal.toReal (hx1.trans hfx)
    have ha2 : (ν.rnDeriv (μ + ν) x).toReal * (f x + g x) = g x := by
      simpa [Pi.mul_apply, ENNReal.toReal_mul, hsumx,
        ENNReal.toReal_ofReal (add_nonneg (hf0 x) (hg0 x)), ENNReal.toReal_ofReal (hg0 x)]
        using congrArg ENNReal.toReal (hx2.trans hgx)
    calc (f x + g x) * √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal)
        = √((f x + g x) ^ 2) *
            √((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal) := by
              rw [Real.sqrt_sq hpos.le]
      _ = √((f x + g x) ^ 2 *
            ((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal)) := by
              rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = √(((μ.rnDeriv (μ + ν) x).toReal * (f x + g x)) *
            ((ν.rnDeriv (μ + ν) x).toReal * (f x + g x))) := by ring_nf
      _ = √(f x * g x) := by rw [ha1, ha2]
  · simp [show f x = 0 by linarith [hf0 x, hg0 x], show g x = 0 by linarith [hf0 x, hg0 x]]

private lemma sym_sqrt_sub_lookalike_eq (s r t x : ℝ) :
    (√(symG2M2Density s r t x) - √(lookalikeDensity s r t x)) ^ 2 =
      (symG2M2Density s r t x + lookalikeDensity s r t x) -
        2 * √(symG2M2Density s r t x * lookalikeDensity s r t x) := by
  have h1 := Real.sq_sqrt (symG2M2Density_nonneg s r t x)
  have h2 := Real.sq_sqrt (lookalikeDensity_nonneg s r t x)
  have h3 := Real.sqrt_mul (symG2M2Density_nonneg s r t x) (lookalikeDensity s r t x)
  nlinarith

/-- Identity `1 - symHellingerSq s r t = ∫ x, √(f_θ(x) G_θ(x)) dx`. -/
theorem one_sub_symHellingerSq_eq_integral_sqrt_mul {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    1 - symHellingerSq s r t = ∫ x, √(symG2M2Density s r t x * lookalikeDensity s r t x) := by
  have hf_int := integrable_symG2M2Density (s := s) hr ht
  have hg_int := integrable_lookalikeDensity (s := s) hr ht
  have hfg_int := integrable_sqrt_mul_of_integrable (continuous_symG2M2Density hr ht).measurable
    (continuous_lookalikeDensity hr ht).measurable (symG2M2Density_nonneg s r t)
    (lookalikeDensity_nonneg s r t) hf_int hg_int
  have hint_sub : ∫ x, (symG2M2Density s r t x + lookalikeDensity s r t x -
        2 * √(symG2M2Density s r t x * lookalikeDensity s r t x)) =
      (∫ x, (symG2M2Density s r t x + lookalikeDensity s r t x)) -
        ∫ x, 2 * √(symG2M2Density s r t x * lookalikeDensity s r t x) :=
    integral_sub (hf_int.add hg_int) (hfg_int.const_mul 2)
  have hint_sum : ∫ x, (symG2M2Density s r t x + lookalikeDensity s r t x) = 2 := by
    rw [integral_add hf_int hg_int, integral_symG2M2Density hr ht, integral_lookalikeDensity hr ht]
    norm_num
  rw [symHellingerSq_def, funext (sym_sqrt_sub_lookalike_eq s r t),
    hint_sub, hint_sum, integral_const_mul]
  ring

/-- `1 - symHellingerSq s r t` equals the Hellinger affinity `hellingerAffinity P Q`
(`prop:tight`). -/
theorem one_sub_symHellingerSq_eq_hellingerAffinity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    1 - symHellingerSq s r t =
      hellingerAffinity (symG2M2Measure s r t) (lookalikeMeasure s r t) := by
  rw [one_sub_symHellingerSq_eq_integral_sqrt_mul hr ht,
    symG2M2Measure_eq_withDensity hr ht, lookalikeMeasure_eq_withDensity hr ht]
  exact (hellingerAffinity_eq_integral_sqrt_mul_of_withDensity
    (continuous_symG2M2Density hr ht).measurable (continuous_lookalikeDensity hr ht).measurable
    (symG2M2Density_nonneg s r t) (lookalikeDensity_nonneg s r t)
    (integrable_symG2M2Density hr ht) (integrable_lookalikeDensity hr ht)).symm

/-- For `r > 0` and `t > 0`, `0 < symHellingerSq s r t`. -/
theorem symHellingerSq_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) : 0 < symHellingerSq s r t := by
  have hnn : ∀ x, 0 ≤ (√(symG2M2Density s r t x) - √(lookalikeDensity s r t x)) ^ 2 :=
    fun _ ↦ sq_nonneg _
  have hint :
      Integrable (fun x ↦ (√(symG2M2Density s r t x) - √(lookalikeDensity s r t x)) ^ 2) := by
    have hf := integrable_symG2M2Density (s := s) hr ht
    have hg := integrable_lookalikeDensity (s := s) hr ht
    rw [funext (sym_sqrt_sub_lookalike_eq s r t)]
    exact (hf.add hg).sub ((integrable_sqrt_mul_of_integrable
      (continuous_symG2M2Density hr ht).measurable (continuous_lookalikeDensity hr ht).measurable
      (symG2M2Density_nonneg s r t) (lookalikeDensity_nonneg s r t) hf hg).const_mul 2)
  refine lt_of_le_of_ne
    (by rw [symHellingerSq_def]; exact mul_nonneg (by positivity) (integral_nonneg hnn))
    fun h0 ↦ ?_
  rw [eq_comm, symHellingerSq_def, mul_eq_zero, or_iff_right (by norm_num),
    integral_eq_zero_iff_of_nonneg hnn hint] at h0
  apply symG2M2Measure_ne_lookalikeMeasure (s := s) hr ht
  rw [symG2M2Measure_eq_withDensity hr ht, lookalikeMeasure_eq_withDensity hr ht]
  exact withDensity_congr_ae (h0.mono fun x hx ↦ by
    have hsq : √(symG2M2Density s r t x) = √(lookalikeDensity s r t x) := by
      nlinarith [sq_eq_zero_iff.mp
        (by simpa using hx : (√(symG2M2Density s r t x) - √(lookalikeDensity s r t x)) ^ 2 = 0)]
    dsimp only
    rw [(Real.sqrt_inj (symG2M2Density_nonneg s r t x) (lookalikeDensity_nonneg s r t x)).mp hsq])

/-- For `r > 0` and `t > 0`, `symHellingerSq s r t < 1`. -/
theorem symHellingerSq_lt_one {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    symHellingerSq s r t < 1 := by
  have h1 := one_sub_symHellingerSq_eq_integral_sqrt_mul (s := s) hr ht
  have hfg_int := integrable_sqrt_mul_of_integrable (continuous_symG2M2Density hr ht).measurable
    (continuous_lookalikeDensity hr ht).measurable (symG2M2Density_nonneg s r t)
    (lookalikeDensity_nonneg s r t)
    (integrable_symG2M2Density hr ht) (integrable_lookalikeDensity hr ht)
  have hpos : 0 < ∫ x, √(symG2M2Density s r t x * lookalikeDensity s r t x) := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ Real.sqrt_nonneg _) hfg_int).mpr ?_
    rw [show Function.support (fun x ↦ √(symG2M2Density s r t x * lookalikeDensity s r t x)) =
        Set.univ from by
      ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (Real.sqrt_pos.mpr
        (mul_pos (symG2M2Density_pos hr ht x) (lookalikeDensity_pos hr ht x))).ne']
    simp
  linarith

private lemma pi_withDensity_ofReal_eq {n : ℕ} {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    (Measure.pi fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      (volume : Measure (Fin n → ℝ)).withDensity fun x ↦ ENNReal.ofReal (∏ i, f (x i)) := by
  rw [TauCeti.pi_withDensity (fun _ ↦ volume) (fun _ ↦ hf_meas.ennreal_ofReal), volume_pi]
  congr 1; funext x; exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nn (x i)).symm

private lemma pi_symG2M2_eq_withDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t) =
      (volume : Measure (Fin n → ℝ)).withDensity fun x ↦
        ENNReal.ofReal (∏ i, symG2M2Density s r t (x i)) := by
  simp_rw [symG2M2Measure_eq_withDensity hr ht]
  exact pi_withDensity_ofReal_eq
    (continuous_symG2M2Density hr ht).measurable (symG2M2Density_nonneg s r t)

private lemma pi_lookalike_eq_withDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t) =
      (volume : Measure (Fin n → ℝ)).withDensity fun x ↦
        ENNReal.ofReal (∏ i, lookalikeDensity s r t (x i)) := by
  simp_rw [lookalikeMeasure_eq_withDensity hr ht]
  exact pi_withDensity_ofReal_eq
    (continuous_lookalikeDensity hr ht).measurable (lookalikeDensity_nonneg s r t)

private lemma sqrt_fin_prod {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    √(∏ i, a i) = ∏ i, √(a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Real.sqrt_mul (ha 0),
      ih (fun i ↦ a i.succ) (fun i ↦ ha _)]

private lemma pi_symG2M2_lookalike_props {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    let p : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, symG2M2Density s r t (x i)
    let q : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, lookalikeDensity s r t (x i)
    (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧ Measurable p ∧ Measurable q ∧
      Integrable p ∧ Integrable q ∧ (∫ x, p x = 1) ∧ (∫ x, q x = 1) := by
  have hf_int := integrable_symG2M2Density (s := s) hr ht
  have hg_int := integrable_lookalikeDensity (s := s) hr ht
  refine ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ symG2M2Density_nonneg s r t _,
    fun x ↦ Finset.prod_nonneg fun i _ ↦ lookalikeDensity_nonneg s r t _,
    Finset.measurable_prod Finset.univ fun i _ ↦
      (continuous_symG2M2Density hr ht).measurable.comp (measurable_pi_apply i),
    Finset.measurable_prod Finset.univ fun i _ ↦
      (continuous_lookalikeDensity hr ht).measurable.comp (measurable_pi_apply i),
    by rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ hf_int,
    by rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ hg_int, ?_, ?_⟩
  · rw [integral_fintype_prod_volume_eq_pow (symG2M2Density s r t),
      integral_symG2M2Density hr ht, one_pow]
  · rw [integral_fintype_prod_volume_eq_pow (lookalikeDensity s r t),
      integral_lookalikeDensity hr ht, one_pow]

/-- Tensorization of Hellinger affinity for `n`-fold i.i.d. products of `symG2M2Measure` and
`lookalikeMeasure` (`prop:tight`). -/
theorem hellingerAffinity_pi_symG2M2_lookalike {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    hellingerAffinity (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t)
        (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t) =
      (1 - symHellingerSq s r t) ^ n := by
  obtain ⟨hp_nn, hq_nn, hp_meas, hq_meas, hp_int, hq_int, _, _⟩ :=
    pi_symG2M2_lookalike_props (s := s) hr ht n
  rw [pi_symG2M2_eq_withDensity hr ht n, pi_lookalike_eq_withDensity hr ht n,
    hellingerAffinity_eq_integral_sqrt_mul_of_withDensity
      hp_meas hq_meas hp_nn hq_nn hp_int hq_int,
    one_sub_symHellingerSq_eq_integral_sqrt_mul hr ht]
  have hpt :
      (fun x : Fin n → ℝ ↦
        √((∏ i, symG2M2Density s r t (x i)) * ∏ i, lookalikeDensity s r t (x i))) =
      fun x ↦ ∏ i : Fin n, √(symG2M2Density s r t (x i) * lookalikeDensity s r t (x i)) := by
    ext x; rw [← Finset.prod_mul_distrib]
    exact sqrt_fin_prod _ fun i ↦
      mul_nonneg (symG2M2Density_nonneg s r t _) (lookalikeDensity_nonneg s r t _)
  rw [hpt]
  simpa [Fintype.card_fin] using integral_fintype_prod_volume_eq_pow (ι := Fin n)
    fun y : ℝ ↦ √(symG2M2Density s r t y * lookalikeDensity s r t y)

private lemma pi_symG2M2_lookalike_min_props {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    let p : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, symG2M2Density s r t (x i)
    let q : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, lookalikeDensity s r t (x i)
    Integrable (fun x ↦ min (p x) (q x)) ∧ Integrable (fun x ↦ max (p x) (q x)) ∧
      ∫ x, √(p x * q x) = (1 - symHellingerSq s r t) ^ n := by
  let p : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, symG2M2Density s r t (x i)
  let q : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, lookalikeDensity s r t (x i)
  obtain ⟨hp_nn, hq_nn, hp_meas, hq_meas, hp_int, hq_int, _, _⟩ :=
    pi_symG2M2_lookalike_props (s := s) hr ht n
  refine ⟨hp_int.mono' (hp_meas.min hq_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (le_min (hp_nn x) (hq_nn x))]; exact min_le_left _ _),
    (hp_int.add hq_int).mono' (hp_meas.max hq_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_of_le_left (hp_nn x))]; dsimp [Pi.add_apply]
      exact max_le (by linarith [hq_nn x]) (by linarith [hp_nn x])), ?_⟩
  have := hellingerAffinity_pi_symG2M2_lookalike (s := s) hr ht n
  rwa [pi_symG2M2_eq_withDensity hr ht n, pi_lookalike_eq_withDensity hr ht n,
    hellingerAffinity_eq_integral_sqrt_mul_of_withDensity
      hp_meas hq_meas hp_nn hq_nn hp_int hq_int] at this

/-- **Hellinger tightness lower bound (`prop:tight`):** For `r > 0`, `t > 0`, any `n`, and any
measurable Boolean test `φ : (Fin n → ℝ) → Bool`,
`(1 / 2)(1 - symHellingerSq s r t)^(2n) ≤ Pⁿ(φ = true) + Qⁿ(φ = false)`. -/
theorem tight_lower_bound {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ)
    {φ : (Fin n → ℝ) → Bool} (hφ : Measurable φ) :
    (1 / 2 : ℝ) * (1 - symHellingerSq s r t) ^ (2 * n) ≤
      (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | φ x = true} +
        (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | φ x = false} := by
  let p : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, symG2M2Density s r t (x i)
  let q : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, lookalikeDensity s r t (x i)
  obtain ⟨hp_nn, hq_nn, hp_meas, hq_meas, hp_int, hq_int, hp_one, hq_one⟩ :=
    pi_symG2M2_lookalike_props (s := s) hr ht n
  obtain ⟨hmin_int, hmax_int, h_aff⟩ := pi_symG2M2_lookalike_min_props (s := s) hr ht n
  have hA : MeasurableSet {x : Fin n → ℝ | φ x = true} := hφ (measurableSet_singleton true)
  have hcompl : {x : Fin n → ℝ | φ x = true}ᶜ = {x : Fin n → ℝ | φ x = false} := by
    ext x; cases φ x <;> simp
  have hPA : (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | φ x = true} =
      ∫ x in {x | φ x = true}, p x := by
    rw [pi_symG2M2_eq_withDensity hr ht n, Measure.real, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (ae_of_all _ hp_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hp_nn x)]
  have hQA : (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | φ x = false} =
      ∫ x in {x | φ x = true}ᶜ, q x := by
    rw [← hcompl, pi_lookalike_eq_withDensity hr ht n, Measure.real, withDensity_apply _ hA.compl,
      ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn (ae_of_all _ hq_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hq_nn x)]
  have hmin_le : ∫ x, min (p x) (q x) ≤
      (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | φ x = true} +
        (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | φ x = false} := by
    rw [hPA, hQA, ← integral_add_compl hA hmin_int]
    exact add_le_add
      (setIntegral_mono_on hmin_int.integrableOn hp_int.integrableOn hA fun x _ ↦ min_le_left _ _)
      (setIntegral_mono_on hmin_int.integrableOn hq_int.integrableOn hA.compl
        fun x _ ↦ min_le_right _ _)
  have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_two_iff_integrable_sq (hp_meas.min hq_meas).sqrt.aestronglyMeasurable |>.mpr
      (hmin_int.congr (ae_of_all _ fun x ↦ (Real.sq_sqrt (le_min (hp_nn x) (hq_nn x))).symm)))
    (memLp_two_iff_integrable_sq (hp_meas.max hq_meas).sqrt.aestronglyMeasurable |>.mpr
      (hmax_int.congr
        (ae_of_all _ fun x ↦ (Real.sq_sqrt (le_max_of_le_left (hp_nn x))).symm)))
  rw [show (fun x ↦ √(min (p x) (q x)) * √(max (p x) (q x))) = fun x ↦ √(p x * q x) by
        ext x; rw [← Real.sqrt_mul (le_min (hp_nn x) (hq_nn x)), min_mul_max],
    show (fun x ↦ √(min (p x) (q x)) ^ 2) = fun x ↦ min (p x) (q x) by
      ext x; exact Real.sq_sqrt (le_min (hp_nn x) (hq_nn x)),
    show (fun x ↦ √(max (p x) (q x)) ^ 2) = fun x ↦ max (p x) (q x) by
      ext x; exact Real.sq_sqrt (le_max_of_le_left (hp_nn x)), h_aff] at hCS
  have h_sum_minmax : (∫ x, min (p x) (q x)) + ∫ x, max (p x) (q x) = 2 := by
    rw [← integral_add hmin_int hmax_int,
      show (fun x ↦ min (p x) (q x) + max (p x) (q x)) = fun x ↦ p x + q x by
        ext x; exact min_add_max _ _,
      integral_add hp_int hq_int, hp_one, hq_one]
    norm_num
  have h2min : (1 - symHellingerSq s r t) ^ (2 * n) ≤ 2 * ∫ x, min (p x) (q x) := by
    have hmin_nn : 0 ≤ ∫ x, min (p x) (q x) :=
      integral_nonneg fun x ↦ le_min (hp_nn x : 0 ≤ p x) (hq_nn x : 0 ≤ q x)
    have hmax2 : ∫ x, max (p x) (q x) ≤ 2 := by linarith
    rw [show 2 * n = n * 2 by ring, pow_mul]
    calc ((1 - symHellingerSq s r t) ^ n) ^ 2
        ≤ (∫ x, min (p x) (q x)) * ∫ x, max (p x) (q x) := hCS
      _ ≤ (∫ x, min (p x) (q x)) * 2 := mul_le_mul_of_nonneg_left hmax2 hmin_nn
      _ = 2 * ∫ x, min (p x) (q x) := by ring
  linarith

/-- Measurability of `lrtTest s r t n`. -/
theorem lrtTest_measurable {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    Measurable (lrtTest s r t n) := by
  obtain ⟨_, _, hp, hq, _⟩ := pi_symG2M2_lookalike_props (s := s) hr ht n
  rw [show lrtTest s r t n = fun x ↦
      if (∏ i, symG2M2Density s r t (x i)) < (∏ i, lookalikeDensity s r t (x i))
      then true else false by ext x; simp [lrtTest_def]]
  exact Measurable.ite (measurableSet_lt hp hq) measurable_const measurable_const

/-- **Likelihood-ratio upper bound (`prop:tight`):** For `r > 0`, `t > 0`, and any `n`,
`Pⁿ(lrtTest = true) + Qⁿ(lrtTest = false) ≤ (1 - symHellingerSq s r t)^n`. -/
theorem tight_lrt_upper_bound {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | lrtTest s r t n x = true} +
      (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | lrtTest s r t n x = false} ≤
        (1 - symHellingerSq s r t) ^ n := by
  let p : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, symG2M2Density s r t (x i)
  let q : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i, lookalikeDensity s r t (x i)
  obtain ⟨hp_nn, hq_nn, hp_meas, hq_meas, hp_int, hq_int, _, _⟩ :=
    pi_symG2M2_lookalike_props (s := s) hr ht n
  obtain ⟨hmin_int, _, h_aff⟩ := pi_symG2M2_lookalike_min_props (s := s) hr ht n
  have hA : MeasurableSet {x : Fin n → ℝ | lrtTest s r t n x = true} :=
    (lrtTest_measurable hr ht n) (measurableSet_singleton true)
  have hcompl :
      {x : Fin n → ℝ | lrtTest s r t n x = true}ᶜ =
        {x : Fin n → ℝ | lrtTest s r t n x = false} := by
    ext x; cases lrtTest s r t n x <;> simp
  have hPA : (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | lrtTest s r t n x = true} =
      ∫ x in {x | lrtTest s r t n x = true}, min (p x) (q x) := by
    rw [pi_symG2M2_eq_withDensity hr ht n, Measure.real, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (ae_of_all _ hp_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hp_nn x)]
    exact setIntegral_congr_fun hA fun x hx ↦
      (min_eq_left (by simpa [lrtTest_def, p, q] using hx : p x < q x).le).symm
  have hQA :
      (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | lrtTest s r t n x = false} =
        ∫ x in {x | lrtTest s r t n x = true}ᶜ, min (p x) (q x) := by
    rw [← hcompl, pi_lookalike_eq_withDensity hr ht n, Measure.real, withDensity_apply _ hA.compl,
      ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn (ae_of_all _ hq_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hq_nn x)]
    exact setIntegral_congr_fun hA.compl fun x hx ↦
      (min_eq_right (by simpa [lrtTest_def, p, q] using hx : q x ≤ p x)).symm
  rw [hPA, hQA, integral_add_compl hA hmin_int, ← h_aff]
  refine integral_mono hmin_int
    (integrable_sqrt_mul_of_integrable hp_meas hq_meas hp_nn hq_nn hp_int hq_int)
    fun x ↦ Real.le_sqrt_of_sq_le ?_
  rcases le_total (p x) (q x) with h | h
  · rw [min_eq_left h, sq]; exact mul_le_mul_of_nonneg_left h (hp_nn x)
  · rw [min_eq_right h, sq]; exact mul_le_mul_of_nonneg_right h (hq_nn x)

/-- **Sample-size lower bound from Hellinger tightness (`prop:tight`):** Any measurable Boolean
test with error sum `≤ ε` (where `0 < ε < 1 / 2`) requires sample size
`n ≥ log (1 / (2 * ε)) / (-2 * log (1 - symHellingerSq s r t))`. -/
theorem tight_sample_size_lower_bound {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (n : ℕ) {φ : (Fin n → ℝ) → Bool} (hφ : Measurable φ)
    (herr : (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | φ x = true} +
      (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | φ x = false} ≤ ε) :
    Real.log (1 / (2 * ε)) / (-2 * Real.log (1 - symHellingerSq s r t)) ≤ (n : ℝ) := by
  have ha_pos : 0 < 1 - symHellingerSq s r t := by linarith [symHellingerSq_lt_one (s := s) hr ht]
  have hlog_neg := Real.log_neg ha_pos (by linarith [symHellingerSq_pos (s := s) hr ht])
  have h2ε_pos : 0 < 2 * ε := mul_pos two_pos hε0
  have hpow_le : (1 - symHellingerSq s r t) ^ (2 * n) ≤ 2 * ε := by
    linarith [tight_lower_bound (s := s) hr ht n hφ]
  by_cases hn0 : n = 0
  · subst hn0; norm_num at hpow_le; linarith
  · have hlog_le := Real.log_le_log (pow_pos ha_pos (2 * n)) hpow_le
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog_le
    rw [div_le_iff₀ (by linarith), one_div, Real.log_inv]
    nlinarith [Real.log_neg h2ε_pos (by linarith : 2 * ε < 1)]

/-- **Sample-size upper bound via LRT (`prop:tight`):** Whenever
`n ≥ log (1 / ε) / (-log (1 - symHellingerSq s r t))`, the likelihood-ratio test has error sum
at most `ε`. -/
theorem tight_sample_size_upper_bound {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {ε : ℝ} (hε0 : 0 < ε) (n : ℕ)
    (hn : Real.log (1 / ε) / (-Real.log (1 - symHellingerSq s r t)) ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real {x | lrtTest s r t n x = true} +
      (Measure.pi fun _ : Fin n ↦ lookalikeMeasure s r t).real {x | lrtTest s r t n x = false} ≤
        ε := by
  have ha_pos : 0 < 1 - symHellingerSq s r t := by linarith [symHellingerSq_lt_one (s := s) hr ht]
  have hlog_neg := Real.log_neg ha_pos (by linarith [symHellingerSq_pos (s := s) hr ht])
  have hmul := (div_le_iff₀ (by linarith : 0 < -Real.log (1 - symHellingerSq s r t))).mp hn
  rw [one_div, Real.log_inv] at hmul
  exact (tight_lrt_upper_bound hr ht n).trans ((Real.log_le_log_iff (pow_pos ha_pos n) hε0).mp
    (by rw [Real.log_pow]; nlinarith))

/-! ### Continuity of KL divergence (`lem:continuity`) and estimation bound (`cor:estimation`) -/

private lemma beta_sym_tail_prob {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hη14 : η ≤ 1 / 4) :
    let μ := betaMeasure (ε / 2) (ε / 2)
    μ.real (Icc η (1 - η)) ≤ ((1 / 4 : ℝ) * ε / (ε + 1)) / (η * (1 - η)) ∧
      μ.real (Ico 0 η) = μ.real (Ioc (1 - η) 1) ∧
      2 * μ.real (Ico 0 η) + μ.real (Icc η (1 - η)) = 1 := by
  have hrε : 0 < ε / 2 := half_pos hε0
  let μ := betaMeasure (ε / 2) (ε / 2)
  let _ := isProbabilityMeasureBeta hrε hrε
  have hη_prod : 0 < η * (1 - η) := by nlinarith
  have h_mem_Icc : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Icc_betaMeasure _ _
  have h_mid_prob : μ.real (Icc η (1 - η)) ≤ ((1 / 4 : ℝ) * ε / (ε + 1)) / (η * (1 - η)) := by
    have hi1 := TauCeti.Probability.integrable_pow_betaMeasure hrε hrε 1
    have hi2 := TauCeti.Probability.integrable_pow_betaMeasure hrε hrε 2
    have hsum : ε / 2 + ε / 2 = ε := by ring
    have hm1 : ∫ u, u ∂μ = 1 / 2 := by
      rw [TauCeti.Probability.integral_id_betaMeasure hrε hrε, hsum]; field_simp
    have hv_val : variance id μ = (1 / 4 : ℝ) / (ε + 1) := by
      rw [TauCeti.Probability.variance_id_betaMeasure hrε hrε, hsum]; field_simp; ring
    have hm2 : ∫ u, u ^ 2 ∂μ = 1 / 4 + (1 / 4 : ℝ) / (ε + 1) := by
      have h1 := variance_eq_sub
        (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr (by simpa using hi2))
      simp only [Pi.pow_apply, id_eq] at h1; rw [hm1, hv_val] at h1; linarith
    have h_int_u1u : ∫ u, u * (1 - u) ∂μ = (1 / 4 : ℝ) * ε / (ε + 1) := by
      rw [show (fun u : ℝ ↦ u * (1 - u)) = fun u ↦ u ^ 1 - u ^ 2 by ext u; ring,
        integral_sub hi1 hi2, show (∫ u, u ^ 1 ∂μ) = 1 / 2 by simpa using hm1, hm2]
      field_simp; ring
    have hi : Integrable (fun u : ℝ ↦ u * (1 - u)) μ := by
      rw [show (fun u : ℝ ↦ u * (1 - u)) = fun u ↦ u ^ 1 - u ^ 2 by ext u; ring]
      exact hi1.sub hi2
    have hset : (η * (1 - η)) * μ.real (Icc η (1 - η)) ≤ ∫ u in Icc η (1 - η), u * (1 - u) ∂μ := by
      have h := setIntegral_mono_on
        (integrableOn_const (C := η * (1 - η)) (hs := (measure_lt_top μ _).ne))
        hi.integrableOn measurableSet_Icc fun u hu ↦ by
          have : 0 ≤ (u - η) * (1 - η - u) := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
          nlinarith
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    rw [le_div_iff₀' hη_prod, h_int_u1u.symm]
    exact hset.trans (setIntegral_le_integral hi
      (by filter_upwards [h_mem_Icc] with u hu; exact mul_nonneg hu.1 (sub_nonneg.mpr hu.2)))
  have h_sym_prob : μ.real (Ico 0 η) = μ.real (Ioc (1 - η) 1) := by
    have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ico 0 η = Ioc (1 - η) 1 := by
      ext u; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro h <;> constructor <;>
        linarith
    have hsub := (volume.measurePreserving_sub_left 1).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft 1).measurableEmbedding (betaPDF (ε / 2) (ε / 2)) (Ico 0 η)
    have hpdf_eq : ∫⁻ u in Ioc (1 - η) 1, betaPDF (ε / 2) (ε / 2) (1 - u) =
        ∫⁻ u in Ioc (1 - η) 1, betaPDF (ε / 2) (ε / 2) u := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have h01 : 0 < u ∧ u < 1 ↔ 0 < 1 - u ∧ 1 - u < 1 :=
        ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
      by_cases hmem : 0 < u ∧ u < 1
      · simp only [betaPDF, betaPDFReal, ite_eq_left hmem, ite_eq_left (h01.mp hmem),
          sub_sub_cancel]
        congr 1; ring
      · simp only [betaPDF, betaPDFReal, ite_eq_right hmem,
          ite_eq_right (fun hc ↦ hmem (h01.mpr hc))]
    have hmeas : μ (Ico 0 η) = μ (Ioc (1 - η) 1) := by
      dsimp only [μ]
      rw [betaMeasure, withDensity_apply _ measurableSet_Ico,
        withDensity_apply _ measurableSet_Ioc, ← hsub]
      change ∫⁻ a in (fun u : ℝ ↦ 1 - u) ⁻¹' Ico 0 η, betaPDF (ε / 2) (ε / 2) (1 - a) = _
      rw [hpre, hpdf_eq]
    simp only [Measure.real, hmeas]
  have h_prob_sum : 2 * μ.real (Ico 0 η) + μ.real (Icc η (1 - η)) = 1 := by
    have h_compl : μ (Icc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp h_mem_Icc
    have h_uni : μ.real (Icc 0 1) = 1 := by
      have htot :=
        measureReal_add_measureReal_compl (μ := μ) (s := Icc (0 : ℝ) 1) measurableSet_Icc
      have hc0 : μ.real (Icc (0 : ℝ) 1)ᶜ = 0 := by rw [Measure.real, h_compl, ENNReal.toReal_zero]
      rw [probReal_univ, hc0, add_zero] at htot; exact htot
    have h_disj1 : Disjoint (Ico (0 : ℝ) η) (Icc η (1 - η)) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have h_disj2 : Disjoint (Icc (0 : ℝ) (1 - η)) (Ioc (1 - η) 1) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    rw [← Icc_union_Ioc_eq_Icc (by linarith : (0 : ℝ) ≤ 1 - η) (by linarith),
      measureReal_union h_disj2 measurableSet_Ioc, ← Ico_union_Icc_eq_Icc hη0.le (by linarith),
      measureReal_union h_disj1 measurableSet_Icc, ← h_sym_prob] at h_uni
    linarith
  exact ⟨h_mid_prob, h_sym_prob, h_prob_sum⟩

/-- Pointwise convergence of the graded mixture density toward the platykurtic two-point look-alike
density as `ε → 0⁺` (`lem:continuity`). -/
theorem tendsto_symG2M2Density_lookalike_nhdsGT_zero {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hγ : excessKurtosis (symG2M2Measure s r t) < 0) (x : ℝ) :
    Tendsto (fun ε ↦ symG2M2Density (lookalikeS s r t) (ε / 2) (lookalikeT s r t) x)
      (𝓝[>] 0) (𝓝 (lookalikeDensity s r t x)) := by
  have hlt : symKurtosis s r t < 0 := by rwa [← excessKurtosis_symG2M2Measure hr (Or.inl ht.ne')]
  have htG_pos : 0 < lookalikeT s r t := lookalikeT_pos_of_lt hr ht hlt
  let sG := lookalikeS s r t
  let tG := lookalikeT s r t
  let h : ℝ → ℝ := fun u ↦ gaussianPDFReal (u * sG + (1 - u) * -sG) (condVar tG tG u) x
  have h_cont : Continuous h := by
    have hfun : h = fun u ↦ (√(2 * π * (tG ^ 2 * (1 + (2 * u - 1) ^ 2) / 2)))⁻¹ *
        Real.exp
          (-(x - (u * sG + (1 - u) * -sG)) ^ 2 / (2 * (tG ^ 2 * (1 + (2 * u - 1) ^ 2) / 2))) := by
      ext u; dsimp only [h]; rw [gaussianPDFReal_def, coe_condVar_sym]
    rw [hfun]
    have hden : ∀ u : ℝ, 2 * (tG ^ 2 * (1 + (2 * u - 1) ^ 2) / 2) ≠ 0 := fun u ↦ by
      nlinarith [sq_nonneg (2 * u - 1), sq_pos_of_pos htG_pos]
    have hsqrt_ne : ∀ u : ℝ, √(2 * π * (tG ^ 2 * (1 + (2 * u - 1) ^ 2) / 2)) ≠ 0 := fun u ↦
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos)
        (by nlinarith [sq_nonneg (2 * u - 1), sq_pos_of_pos htG_pos]))).ne'
    fun_prop (disch := assumption)
  have h_ub : ∀ u, h u ≤ (√(2 * π * (tG ^ 2 / 2)))⁻¹ := fun u ↦ by
    have hcv : tG ^ 2 / 2 ≤ (condVar tG tG u : ℝ) := by
      rw [coe_condVar_sym]; nlinarith [sq_nonneg (2 * u - 1), sq_nonneg tG]
    have hinv : (√(2 * π * (condVar tG tG u : ℝ)))⁻¹ ≤ (√(2 * π * (tG ^ 2 / 2)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcv (by positivity)))
    have hexp :
        Real.exp (-(x - (u * sG + (1 - u) * -sG)) ^ 2 / (2 * (condVar tG tG u : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    dsimp only [h]; rw [gaussianPDFReal_def]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hinv
  have h_look : (1 / 2 : ℝ) * h 1 + (1 / 2 : ℝ) * h 0 = lookalikeDensity s r t x := by
    have h0 : condVar tG tG 0 = NNReal.mk (tG ^ 2) (sq_nonneg _) :=
      NNReal.coe_inj.mp (by rw [coe_condVar_sym]; dsimp; ring)
    have h1 : condVar tG tG 1 = NNReal.mk (tG ^ 2) (sq_nonneg _) :=
      NNReal.coe_inj.mp (by rw [coe_condVar_sym]; dsimp; ring)
    rw [lookalikeDensity_def, ite_eq_left hlt]; dsimp only [h, sG, tG]; rw [h0, h1]
    simp only [one_mul, sub_self, zero_mul, add_zero, zero_add, sub_zero]
    rw [mul_comm (1 / 2 : ℝ) (gaussianPDFReal (lookalikeS s r t) _ x),
      mul_comm (1 / 2 : ℝ) (gaussianPDFReal (-lookalikeS s r t) _ x)]
  rw [← h_look, Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  let M : ℝ := (√(2 * π * (tG ^ 2 / 2)))⁻¹ + |h 0| + |h 1| + 1
  have hM_pos : 0 < M := by positivity
  have h_bound : ∀ u, |h u| ≤ M := fun u ↦ by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    linarith [h_ub u, abs_nonneg (h 0), abs_nonneg (h 1)]
  obtain ⟨η₀, hη₀, hcont₀⟩ :=
    Metric.continuousAt_iff.mp (h_cont.continuousAt (x := 0)) (δ / 5) (by linarith)
  obtain ⟨η₁, hη₁, hcont₁⟩ :=
    Metric.continuousAt_iff.mp (h_cont.continuousAt (x := 1)) (δ / 5) (by linarith)
  let η : ℝ := min (1 / 4) (min η₀ η₁)
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hη₀ hη₁)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_prod : 0 < η * (1 - η) := by nlinarith
  let δ₀ : ℝ := (δ * (η * (1 - η))) / (5 * M)
  refine ⟨δ₀, by positivity, fun {ε} (hε0 : 0 < ε) hε_dist ↦ ?_⟩
  have hε_lt : ε < δ₀ := by simpa [Real.norm_of_nonneg hε0.le] using mem_ball_zero_iff.mp hε_dist
  have hrε : 0 < ε / 2 := half_pos hε0
  let μ := betaMeasure (ε / 2) (ε / 2)
  let _ := isProbabilityMeasureBeta hrε hrε
  rw [show symG2M2Density sG (ε / 2) tG x = ∫ u, h u ∂μ by rw [symG2M2Density_def, g2m2Density_def]]
  have h_int_h : Integrable h μ := (integrable_const M).mono' h_cont.measurable.aestronglyMeasurable
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using h_bound u)
  obtain ⟨h_mid_prob, h_sym_prob, h_prob_sum⟩ := beta_sym_tail_prob hε0 hη_pos hη_le
  have h_disj1 : Disjoint (Ico (0 : ℝ) η) (Icc η (1 - η)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have h_disj2 : Disjoint (Icc (0 : ℝ) (1 - η)) (Ioc (1 - η) 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have h_int_split : ∫ u, h u ∂μ =
      (∫ u in Ico 0 η, h u ∂μ) + (∫ u in Icc η (1 - η), h u ∂μ) +
        ∫ u in Ioc (1 - η) 1, h u ∂μ := by
    have h_Icc : ∫ u, h u ∂μ = ∫ u in Icc 0 1, h u ∂μ := by
      rw [← integral_indicator measurableSet_Icc]
      exact integral_congr_ae
        ((TauCeti.Probability.ae_mem_Icc_betaMeasure _ _).mono
          fun u hu ↦ (Set.indicator_of_mem hu h).symm)
    rw [h_Icc, ← Icc_union_Ioc_eq_Icc (by linarith : (0 : ℝ) ≤ 1 - η) (by linarith),
      setIntegral_union h_disj2 measurableSet_Ioc h_int_h.integrableOn h_int_h.integrableOn,
      ← Ico_union_Icc_eq_Icc hη_pos.le (by linarith),
      setIntegral_union h_disj1 measurableSet_Icc h_int_h.integrableOn h_int_h.integrableOn]
  have h_err0 : |∫ u in Ico 0 η, (h u - h 0) ∂μ| ≤ (δ / 5) * μ.real (Ico 0 η) := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (Ico 0 η)) fun u hu ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hcont₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        exact lt_of_lt_of_le hu.2 (le_trans (min_le_right _ _) (min_le_left _ _)))).le
  have h_err1 : |∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ| ≤ (δ / 5) * μ.real (Ioc (1 - η) 1) := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (Ioc (1 - η) 1)) fun u hu ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hcont₁ (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
        exact lt_of_lt_of_le (by linarith [hu.1])
          (le_trans (min_le_right _ _) (min_le_right _ _)))).le
  have h_errm : |∫ u in Icc η (1 - η), h u ∂μ| ≤ M * μ.real (Icc η (1 - η)) := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (Icc η (1 - η))) fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact h_bound u
  have h_id0 :
      ∫ u in Ico 0 η, h u ∂μ = (∫ u in Ico 0 η, (h u - h 0) ∂μ) + μ.real (Ico 0 η) * h 0 := by
    rw [integral_sub h_int_h.integrableOn
        (integrableOn_const (C := h 0) (hs := (measure_lt_top μ _).ne)),
      setIntegral_const, smul_eq_mul]; ring
  have h_id1 : ∫ u in Ioc (1 - η) 1, h u ∂μ =
      (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ) + μ.real (Ioc (1 - η) 1) * h 1 := by
    rw [integral_sub h_int_h.integrableOn
        (integrableOn_const (C := h 1) (hs := (measure_lt_top μ _).ne)),
      setIntegral_const, smul_eq_mul]; ring
  have h_small : M * μ.real (Icc η (1 - η)) < δ / 5 := by
    have h1 : ((1 / 4 : ℝ) * ε / (ε + 1)) / (η * (1 - η)) ≤ ε / (η * (1 - η)) := by
      refine div_le_div_of_nonneg_right ?_ hη_prod.le
      have hdiv : (1 / 4 : ℝ) * ε / (ε + 1) ≤ (1 / 4 : ℝ) * ε / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)
      linarith
    have h2 : M * (ε / (η * (1 - η))) < δ / 5 := by
      rw [show M * (ε / (η * (1 - η))) = (M / (η * (1 - η))) * ε by ring,
        ← lt_div_iff₀' (by positivity),
        show (δ / 5) / (M / (η * (1 - η))) = δ₀ by dsimp [δ₀]; field_simp]
      exact hε_lt
    exact (mul_le_mul_of_nonneg_left h_mid_prob hM_pos.le).trans_lt
      ((mul_le_mul_of_nonneg_left h1 hM_pos.le).trans_lt h2)
  have h_diff_eq : (∫ u, h u ∂μ) - ((1 / 2 : ℝ) * h 1 + (1 / 2 : ℝ) * h 0) =
      (∫ u in Ico 0 η, (h u - h 0) ∂μ) + (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ) +
        (∫ u in Icc η (1 - η), h u ∂μ) - (1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (h 0 + h 1) := by
    rw [h_int_split, h_id0, h_id1, ← h_sym_prob]
    have h_pdiff : μ.real (Ico 0 η) - 1 / 2 = -(1 / 2 : ℝ) * μ.real (Icc η (1 - η)) := by
      linarith [h_prob_sum]
    calc (∫ u in Ico 0 η, (h u - h 0) ∂μ) + μ.real (Ico 0 η) * h 0 +
          (∫ u in Icc η (1 - η), h u ∂μ) +
          ((∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ) + μ.real (Ico 0 η) * h 1) -
          ((1 / 2 : ℝ) * h 1 + (1 / 2 : ℝ) * h 0)
        = (∫ u in Ico 0 η, (h u - h 0) ∂μ) + (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ) +
            (∫ u in Icc η (1 - η), h u ∂μ) + (μ.real (Ico 0 η) - 1 / 2) * (h 0 + h 1) := by ring
      _ = _ := by rw [h_pdiff]; ring
  rw [Real.dist_eq, h_diff_eq]
  have h_tri1 : |((∫ u in Ico 0 η, (h u - h 0) ∂μ) + (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ) +
        (∫ u in Icc η (1 - η), h u ∂μ)) -
          (1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (h 0 + h 1)| ≤
      |∫ u in Ico 0 η, (h u - h 0) ∂μ| + |∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ| +
        |∫ u in Icc η (1 - η), h u ∂μ| +
        (1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (|h 0| + |h 1|) := by
    have h4 : |(1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (h 0 + h 1)| ≤
        (1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (|h 0| + |h 1|) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    linarith [abs_sub
        ((∫ u in Ico 0 η, (h u - h 0) ∂μ) + (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ) +
          (∫ u in Icc η (1 - η), h u ∂μ))
        ((1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (h 0 + h 1)),
      abs_add_le
        ((∫ u in Ico 0 η, (h u - h 0) ∂μ) + (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ))
        (∫ u in Icc η (1 - η), h u ∂μ),
      abs_add_le (∫ u in Ico 0 η, (h u - h 0) ∂μ) (∫ u in Ioc (1 - η) 1, (h u - h 1) ∂μ)]
  have h_half_comb :
      (1 / 2 : ℝ) * μ.real (Icc η (1 - η)) * (|h 0| + |h 1|) ≤ M * μ.real (Icc η (1 - η)) := by
    have hhh : |h 0| + |h 1| ≤ M := by
      dsimp only [M]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * π * (tG ^ 2 / 2)))]
    nlinarith [measureReal_nonneg (μ := μ) (s := Icc η (1 - η))]
  linarith [mul_le_mul_of_nonneg_left (by simp : μ.real (Ico 0 η) ≤ 1) (by positivity : 0 ≤ δ / 5),
    mul_le_mul_of_nonneg_left (by simp : μ.real (Ioc (1 - η) 1) ≤ 1) (by positivity : 0 ≤ δ / 5)]

/-- **Continuity of KL divergence (`lem:continuity`):** In the platykurtic regime `γ₂ < 0`,
`KL(f_θ ‖ f_{θ_ε}) → KL(f_θ ‖ G_θ)` as `ε → 0⁺`, where `θ_ε = (lookalikeS, ε/2, lookalikeT)`. -/
theorem tendsto_klDiv_symG2M2_lookalike_nhdsGT_zero {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hγ : excessKurtosis (symG2M2Measure s r t) < 0) :
    Tendsto (fun ε ↦ (klDiv (symG2M2Measure s r t)
        (symG2M2Measure (lookalikeS s r t) (ε / 2) (lookalikeT s r t))).toReal)
      (𝓝[>] 0) (𝓝 (klDiv (symG2M2Measure s r t) (lookalikeMeasure s r t)).toReal) := by
  have hlt : symKurtosis s r t < 0 := by rwa [← excessKurtosis_symG2M2Measure hr (Or.inl ht.ne')]
  have htG_pos : 0 < lookalikeT s r t := lookalikeT_pos_of_lt hr ht hlt
  let sG := lookalikeS s r t; let tG := lookalikeT s r t; let μ := symG2M2Measure s r t
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  let _ := isProbabilityMeasure_lookalikeMeasure (s := s) (r := r) (t := t) hr
  have h_kl_look : (klDiv μ (lookalikeMeasure s r t)).toReal =
      (∫ x, Real.log (symG2M2Density s r t x) ∂μ) -
        ∫ x, Real.log (lookalikeDensity s r t x) ∂μ :=
    (klDiv_withDensity_ne_top_and_toReal (symG2M2Measure_eq_withDensity hr ht)
      (lookalikeMeasure_eq_withDensity hr ht) (continuous_symG2M2Density hr ht).measurable
      (continuous_lookalikeDensity hr ht).measurable (symG2M2Density_pos hr ht)
      (lookalikeDensity_pos hr ht) (integrable_log_symG2M2Density hr ht hr ht)
      (integrable_log_lookalikeDensity hr ht)).2
  have h_kl_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (klDiv μ (symG2M2Measure sG (ε / 2) tG)).toReal =
      (∫ x, Real.log (symG2M2Density s r t x) ∂μ) -
        ∫ x, Real.log (symG2M2Density sG (ε / 2) tG x) ∂μ := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hrε : 0 < ε / 2 := half_pos hε
    let _ := isProbabilityMeasure_symG2M2Measure (s := sG) (r := ε / 2) (t := tG) hrε
    exact (klDiv_withDensity_ne_top_and_toReal (symG2M2Measure_eq_withDensity hr ht)
      (symG2M2Measure_eq_withDensity hrε htG_pos) (continuous_symG2M2Density hr ht).measurable
      (continuous_symG2M2Density hrε htG_pos).measurable (symG2M2Density_pos hr ht)
      (symG2M2Density_pos hrε htG_pos) (integrable_log_symG2M2Density hr ht hr ht)
      (integrable_log_symG2M2Density hr ht hrε htG_pos)).2
  have h_lim : Tendsto (fun ε ↦ ∫ x, Real.log (symG2M2Density sG (ε / 2) tG x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, Real.log (lookalikeDensity s r t x) ∂μ)) := by
    let C₁ : ℝ := Real.log ((√(2 * π * (tG ^ 2 / 2)))⁻¹)
    let C₂ : ℝ := Real.log ((√(2 * π * tG ^ 2))⁻¹) - 2 * sG ^ 2 / tG ^ 2
    let D : ℝ := 2 / tG ^ 2
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
      dsimp only [μ]; rw [symG2M2Measure_def]; exact integrable_pow_g2m2Measure hr hr 2
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (|C₁| + |C₂|) + D * x ^ 2)
      ?_ ?_ ((integrable_const (|C₁| + |C₂|)).add (hx2.const_mul D)) ?_
    · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((continuous_symG2M2Density (half_pos hε) htG_pos).log
        fun x ↦ (symG2M2Density_pos (half_pos hε) htG_pos x).ne').aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with x; rw [Real.norm_eq_abs]
      exact abs_log_symG2M2Density_le (s' := sG) (half_pos hε) htG_pos x
    · filter_upwards with x
      exact (Real.continuousAt_log (lookalikeDensity_pos hr ht x).ne').tendsto.comp
        (tendsto_symG2M2Density_lookalike_nhdsGT_zero hr ht hγ x)
  rw [h_kl_look]; exact (tendsto_const_nhds.sub h_lim).congr' (h_kl_eps.mono fun _ h ↦ h.symm)

/-- **Concentration estimation lower bound (`cor:estimation`):** In the platykurtic regime
`γ₂ < 0`, for any `n ≤ nHard s r t`, any measurable estimator `cHat`, and any `η > 0`, there is a
concentration `ε ∈ (0, 2r)` such that the worst-case probability of error `(2r - ε)/2` is at least
`1 / 4 - η`. -/
theorem estimation_concentration_lower_bound {s r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hγ : excessKurtosis (symG2M2Measure s r t) < 0) {n : ℕ} (hn : (n : ℝ) ≤ nHard s r t)
    {cHat : (Fin n → ℝ) → ℝ} (hcHat : Measurable cHat) {η : ℝ} (hη : 0 < η) :
    ∃ ε ∈ Ioo 0 (2 * r), (1 / 4 : ℝ) - η ≤
      max ((Measure.pi fun _ : Fin n ↦ symG2M2Measure s r t).real
            {x | (2 * r - ε) / 2 ≤ |cHat x - 2 * r|})
        ((Measure.pi fun _ : Fin n ↦ symG2M2Measure (lookalikeS s r t) (ε / 2)
            (lookalikeT s r t)).real {x | (2 * r - ε) / 2 ≤ |cHat x - ε|}) := by
  let μ := symG2M2Measure s r t; let ν := lookalikeMeasure s r t
  let sG := lookalikeS s r t; let tG := lookalikeT s r t
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  have htG_pos : 0 < tG :=
    lookalikeT_pos_of_lt hr ht (by rwa [← excessKurtosis_symG2M2Measure hr (Or.inl ht.ne')])
  have hlim_lb : Tendsto
      (fun ε ↦ 1 - (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ (symG2M2Measure sG (ε / 2) tG)).toReal))
      (𝓝[>] 0) (𝓝 (1 - (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ ν).toReal))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_klDiv_symG2M2_lookalike_nhdsGT_zero hr ht hγ)).sqrt))
  have h_le_half : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ ν).toReal) := by
    rw [show 2 * (n : ℝ) * (klDiv μ ν).toReal = (n : ℝ) / nHard s r t by
      rw [nHard_def, one_div, div_inv_eq_mul]; ring]
    linarith [Real.sqrt_le_one.mpr ((div_le_one (nHard_pos hr ht)).mpr hn)]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / 2 - 2 * η ≤
        1 - (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ (symG2M2Measure sG (ε / 2) tG)).toReal) :=
    hlim_lb.eventually (Ici_mem_nhds (by linarith : (1 / 2 - 2 * η : ℝ) <
      1 - (1 / 2 : ℝ) * √(2 * (n : ℝ) * (klDiv μ ν).toReal)))
  obtain ⟨ε, hε_pos, hε_lt, hε_lb⟩ :=
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * r))).and hev)).exists
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, ?_⟩
  have hrε : 0 < ε / 2 := half_pos hε_pos
  let μ_ε := symG2M2Measure sG (ε / 2) tG
  let _ := isProbabilityMeasure_symG2M2Measure (s := sG) (r := ε / 2) (t := tG) hrε
  let A : Set (Fin n → ℝ) := {x | (2 * r - ε) / 2 ≤ |cHat x - 2 * r|}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hcHat.sub measurable_const))
  have hA_compl : Aᶜ ⊆ {x | (2 * r - ε) / 2 ≤ |cHat x - ε|} := fun x hx ↦ by
    have hlt : |cHat x - 2 * r| < (2 * r - ε) / 2 := not_le.mp hx
    have htri : 2 * r - ε ≤ |cHat x - 2 * r| + |cHat x - ε| := by
      rw [← abs_of_pos (by linarith : 0 < 2 * r - ε)]
      calc |2 * r - ε| = |(cHat x - ε) - (cHat x - 2 * r)| := by ring_nf
        _ ≤ |cHat x - ε| + |cHat x - 2 * r| := abs_sub _ _
        _ = |cHat x - 2 * r| + |cHat x - ε| := add_comm _ _
    change (2 * r - ε) / 2 ≤ |cHat x - ε|; linarith
  have h_kl_fin : klDiv μ μ_ε ≠ ∞ :=
    (klDiv_withDensity_ne_top_and_toReal (symG2M2Measure_eq_withDensity hr ht)
      (symG2M2Measure_eq_withDensity hrε htG_pos) (continuous_symG2M2Density hr ht).measurable
      (continuous_symG2M2Density hrε htG_pos).measurable (symG2M2Density_pos hr ht)
      (symG2M2Density_pos hrε htG_pos) (integrable_log_symG2M2Density hr ht hr ht)
      (integrable_log_symG2M2Density hr ht hrε htG_pos)).1
  have h_sum : 1 / 2 - 2 * η ≤ (Measure.pi fun _ : Fin n ↦ μ).real A +
      (Measure.pi fun _ : Fin n ↦ μ_ε).real {x | (2 * r - ε) / 2 ≤ |cHat x - ε|} :=
    le_trans (by linarith)
      ((pinsker_pi_lower_bound n h_kl_fin hA).trans (add_le_add le_rfl (measureReal_mono hA_compl)))
  linarith [
    le_max_left ((Measure.pi fun _ : Fin n ↦ μ).real A)
      ((Measure.pi fun _ : Fin n ↦ μ_ε).real {x | (2 * r - ε) / 2 ≤ |cHat x - ε|}),
    le_max_right ((Measure.pi fun _ : Fin n ↦ μ).real A)
      ((Measure.pi fun _ : Fin n ↦ μ_ε).real {x | (2 * r - ε) / 2 ≤ |cHat x - ε|})]

end Papers.arxiv_2611_21863

end
