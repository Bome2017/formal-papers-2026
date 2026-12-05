module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Ram, Aaditya Ramdas, "An Asymptotic
   Law of the Iterated Logarithm for $\mathrm{KL}_{\inf}$", arXiv:2602.05259,
   https://arxiv.org/abs/2602.05259v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_05259.Defs
public import Papers.arxiv_2602_05259.TailEnvelopes

import PaperLib.Probability.Concentration.HartmanWintner.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Independence.InfinitePi

/-!
# Growing-Envelope LIL and Large-Envelope Collapse for $\mathrm{KL}_{\inf}^{(t)}$

This module formalizes the unbounded-support theory for `arXiv:2602.05259v1` in Lean with standard
axioms: the local quadratic equivalence and sharp asymptotic law of the iterated logarithm for the
envelope-constrained projection functional $\mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu)$ under
$B_t = o(\sqrt{t / \log\log t})$, end-to-end instantiations across subgaussian, subexponential,
and finite $p$-th moment ($p > 2$) tail regimes, collapse of the $\log\log t / t$ normalization
when $B_t / \sqrt{t / \log\log t} \to \infty$ (including `p2Envelope γ` for $\gamma > 1 / 2$), and
a concrete unbounded standard normal $\mathcal{N}(0, 1)$ sample-path witness exhibiting all four
regimes simultaneously.

## Main declarations

* `Papers.arxiv_2602_05259.ae_eventually_klInfEnv_le_one_add_mul_quadratic`,
  `ae_eventually_klInfEnv_ge_one_sub_mul_quadratic`: almost-sure local quadratic upper and lower
  asymptotic bounds on $\mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu)$ under an almost-sure
  $o(\sqrt{t / \log\log t})$ sample envelope.
* `Papers.arxiv_2602_05259.ae_limsup_lilEnvRatio_eq_one`,
  `prob_limsup_lilEnvRatio_eq_one`, `ae_limsup_toReal_lilEnvRatio_eq_one`: exact growing-envelope
  law of the iterated logarithm $\limsup_{t \to \infty} (t / \log\log t)
  \mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu) = 1$ almost surely, with probability one, and in
  real-valued `.toReal` form.
* `Papers.arxiv_2602_05259.ae_limsup_lilEnvRatio_subgaussianEnvelope_eq_one`,
  `prob_limsup_lilEnvRatio_subgaussianEnvelope_eq_one`,
  `ae_limsup_lilEnvRatio_subexpEnvelope_eq_one`,
  `prob_limsup_lilEnvRatio_subexpEnvelope_eq_one`,
  `ae_limsup_lilEnvRatio_momentEnvelope_eq_one`,
  `prob_limsup_lilEnvRatio_momentEnvelope_eq_one`: end-to-end sharp LIL corollaries for
  subgaussian, subexponential, and finite $p$-th moment ($p > 2$) i.i.d. sequences.
* `Papers.arxiv_2602_05259.tendsto_lilEnvRatio_zero_of_mem_envelopeEvent`,
  `limsup_lilEnvRatio_eq_zero_of_mem_envelopeEvent`,
  `ae_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop`,
  `prob_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop`,
  `ae_tendsto_toReal_lilEnvRatio_zero_of_tendsto_div_atTop`: deterministic and probabilistic
  collapse of the iterated-logarithm normalized $\mathrm{KL}_{\inf}^{(t)}$ cost when
  $B_t / \sqrt{t / \log\log t} \to \infty$.
* `Papers.arxiv_2602_05259.ae_limsup_lilEnvRatio_p2Envelope_eq_zero`,
  `prob_limsup_lilEnvRatio_p2Envelope_eq_zero`,
  `ae_limsup_toReal_lilEnvRatio_p2Envelope_eq_zero`: collapse of $\mathrm{KL}_{\inf}^{(t)}$ for the
  finite-variance envelope `p2Envelope γ` with $\gamma > 1 / 2$.
* `Papers.arxiv_2602_05259.stdNormalSampleMeasure`, `stdNormalProcess`,
  `ae_limsup_lilEnvRatio_subgaussian_stdNormal`, `ae_limsup_lilEnvRatio_subexp_stdNormal`,
  `ae_limsup_lilEnvRatio_moment_stdNormal`, `ae_limsup_lilEnvRatio_p2_stdNormal`,
  `ae_stdNormal_simultaneous_envelope_dichotomy`: concrete 1-indexed standard Gaussian i.i.d.
  witness simultaneously realizing `limsup = 1` on `subgaussianEnvelope 0 1 1`,
  `subexpEnvelope 0 1 1`, and `momentEnvelope 4 (1 / 2)` alongside `limsup = 0` on `p2Envelope 1`.

## Source correspondence

* `sec:beyond-bounded` and `thm:LIL-growing-envelope` (`colt/appendix_lil_kl_inf.tex`,
  `colt/omitted_proofs.tex`): `ae_eventually_klInfEnv_le_one_add_mul_quadratic`,
  `ae_eventually_klInfEnv_ge_one_sub_mul_quadratic`, `ae_limsup_lilEnvRatio_eq_one`,
  `prob_limsup_lilEnvRatio_eq_one`, `ae_limsup_toReal_lilEnvRatio_eq_one`.
* `sec:further-applications-beyond-bounded`, `lem:envelope-subG`, `lem:envelope-subexp`, and
  `lem:envelope-moment` (`colt/omitted_proofs.tex`):
  `ae_limsup_lilEnvRatio_subgaussianEnvelope_eq_one`,
  `prob_limsup_lilEnvRatio_subgaussianEnvelope_eq_one`,
  `ae_limsup_lilEnvRatio_subexpEnvelope_eq_one`,
  `prob_limsup_lilEnvRatio_subexpEnvelope_eq_one`,
  `ae_limsup_lilEnvRatio_momentEnvelope_eq_one`,
  `prob_limsup_lilEnvRatio_momentEnvelope_eq_one`.
* `sec:env-tightness`, `prop:large-envelope-collapse`, and `cor:p2-envelope-limsup0`
  (`colt/additional_cases.tex`): `tendsto_lilEnvRatio_zero_of_mem_envelopeEvent`,
  `limsup_lilEnvRatio_eq_zero_of_mem_envelopeEvent`,
  `ae_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop`,
  `prob_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop`,
  `ae_tendsto_toReal_lilEnvRatio_zero_of_tendsto_div_atTop`,
  `ae_limsup_lilEnvRatio_p2Envelope_eq_zero`,
  `prob_limsup_lilEnvRatio_p2Envelope_eq_zero`,
  `ae_limsup_toReal_lilEnvRatio_p2Envelope_eq_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05259

/-! ### Private Probability, Logarithmic-Scale, and 1-Indexed Hartman–Wintner Bridges -/

section PrivateHelpers

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    P {ω | p ω} = 1 := by
  let s : Set Ω := {ω | p ω}
  have hs0 : P sᶜ = 0 := mem_ae_iff.mp h
  have hA_meas : MeasurableSet (toMeasurable P sᶜ)ᶜ :=
    (measurableSet_toMeasurable P sᶜ).compl
  have hA_prob : P (toMeasurable P sᶜ)ᶜ = 1 := by
    rw [← prob_compl_eq_zero_iff hA_meas, compl_compl, measure_toMeasurable]
    exact hs0
  have hsub : (toMeasurable P sᶜ)ᶜ ⊆ s :=
    compl_subset_comm.mp (subset_toMeasurable P sᶜ)
  exact one_le_prob_iff.mp (hA_prob ▸ measure_mono hsub)

private lemma one_lt_log_natCast_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    1 < Real.log (t : ℝ) := by
  have hexp : Real.exp 1 < (t : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast ht)
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_log_natCast_pos_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    0 < Real.log (Real.log (t : ℝ)) :=
  Real.log_pos (one_lt_log_natCast_of_three_le ht)

private lemma one_le_sqrt_div_log_log_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    1 ≤ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) := by
  have ht_pos : 0 < (t : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le ht)
  have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_natCast_pos_of_three_le ht
  have hll_le_log : Real.log (Real.log (t : ℝ)) ≤ Real.log (t : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hlog_le_t : Real.log (t : ℝ) ≤ (t : ℝ) :=
    (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  have hdiv : 1 ≤ (t : ℝ) / Real.log (Real.log (t : ℝ)) :=
    (one_le_div hll_pos).mpr (hll_le_log.trans hlog_le_t)
  simpa using Real.sqrt_le_sqrt hdiv

private lemma tendsto_sqrt_log_log_div_atTop :
    Tendsto (fun t : ℕ ↦ Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ))) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun t ↦ by simp
  have hll_div : Tendsto (fun t : ℕ ↦ Real.log (Real.log (t : ℝ)) / (t : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with t ht
      have hll_pos := log_log_natCast_pos_of_three_le ht
      positivity
    · filter_upwards [eventually_ge_atTop 3] with t ht
      have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le ht)
      have hll_le : Real.log (Real.log (t : ℝ)) ≤ Real.log (t : ℝ) :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      exact div_le_div_of_nonneg_right hll_le (Nat.cast_nonneg t)
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hll_div

private lemma empiricalMean_sub_eq_sum_range_div {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) :
    empiricalMean X t ω - μ = (∑ j ∈ Finset.range t, (X (j + 1) ω - μ)) / (t : ℝ) := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalMean_eq_sum_range, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp [ht_ne]

private lemma sqrt_lil_mul_div_eq (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt (c * (t : ℝ) * Real.log (Real.log (t : ℝ))) / (t : ℝ) =
      Real.sqrt (c * Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1 : c * Real.log (Real.log (t : ℝ)) / (t : ℝ) =
      (c * (t : ℝ) * Real.log (Real.log (t : ℝ))) / (t : ℝ) ^ 2 := by field_simp [ht_pos.ne']
  rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq ht_pos.le]

private lemma ae_eventually_abs_empiricalMean_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      |empiricalMean X t ω - P[X 1]| ≤
        (1 + δ) * Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  filter_upwards [hindep.ae_eventually_abs_sum_range_sub_le hident hmem hδ] with ω hω
  filter_upwards [eventually_ge_atTop 1, hω] with t ht hsum
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [empiricalMean_sub_eq_sum_range_div X (P[X 1]) ht ω, abs_div, abs_of_pos ht_pos]
  calc |∑ j ∈ Finset.range t, (X (j + 1) ω - P[X 1])| / (t : ℝ)
      ≤ ((1 + δ) * Real.sqrt (2 * Var[X 1; P] * (t : ℝ) * Real.log (Real.log (t : ℝ)))) /
          (t : ℝ) := div_le_div_of_nonneg_right hsum ht_pos.le
    _ = (1 + δ) * (Real.sqrt (2 * Var[X 1; P] * (t : ℝ) * Real.log (Real.log (t : ℝ))) /
          (t : ℝ)) := mul_div_assoc _ _ _
    _ = (1 + δ) * Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by
          rw [sqrt_lil_mul_div_eq _ ht]

private lemma ae_frequently_meanDeficit_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℕ in atTop,
      (1 - δ) * Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) ≤
        meanDeficit X (P[X 1]) t ω := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  filter_upwards [hindep.ae_frequently_sum_range_sub_le_neg hident hmem hδ] with ω hω
  refine (hω.and_eventually (eventually_ge_atTop 3)).mono fun t ⟨hsum, ht3⟩ ↦ ?_
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hneg : (1 - δ) * Real.sqrt (2 * Var[X 1; P] * (t : ℝ) * Real.log (Real.log (t : ℝ))) ≤
      -(∑ j ∈ Finset.range t, (X (j + 1) ω - P[X 1])) := by linarith
  have hdiv : (1 - δ) * Real.sqrt (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) ≤
      P[X 1] - empiricalMean X t ω := by
    have h1 := div_le_div_of_nonneg_right hneg ht_pos.le
    rw [mul_div_assoc, sqrt_lil_mul_div_eq _ ht1, neg_div,
      ← empiricalMean_sub_eq_sum_range_div X (P[X 1]) ht1 ω, neg_sub] at h1
    exact h1
  rw [meanDeficit_def]
  exact hdiv.trans (le_max_right 0 _)

private lemma ae_tendsto_tiltRadius_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦ 2 * B t * meanDeficit X (P[X 1]) t ω / empiricalVar X t ω) atTop (𝓝 0) := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  filter_upwards [ae_eventually_abs_empiricalMean_sub_le hindep hident hvar zero_lt_one,
    tendsto_empiricalVar_ae hmem hindep hident] with ω hlil hσ
  have hnum : Tendsto (fun t : ℕ ↦ 2 * B t * meanDeficit X (P[X 1]) t ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let M : ℝ := 4 * Real.sqrt (2 * Var[X 1; P])
    have hM_pos : 0 < M := by positivity
    have hB_eta := hB.bound (show 0 < η / (2 * M) by positivity)
    filter_upwards [eventually_ge_atTop 3, hlil, hB_eta] with t ht3 hmean hBt
    rw [dist_zero_right, Real.norm_eq_abs]
    simp only [Real.norm_eq_abs] at hBt
    have ht_pos : 0 < (t : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_natCast_pos_of_three_le ht3
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hBt
    have hΔ_le : meanDeficit X (P[X 1]) t ω ≤
        2 * Real.sqrt (2 * Var[X 1; P]) * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by
      refine ((meanDeficit_le_abs X (P[X 1]) t ω).trans hmean).trans_eq ?_
      rw [show 2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ) =
          (2 * Var[X 1; P]) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)) by ring,
        Real.sqrt_mul (by positivity)]
      ring
    have hΔ_nn : 0 ≤ meanDeficit X (P[X 1]) t ω := meanDeficit_nonneg _ _ _ _
    have hprod_one : Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
        Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) = 1 := by
      have hinner : (t : ℝ) / Real.log (Real.log (t : ℝ)) *
          (Real.log (Real.log (t : ℝ)) / (t : ℝ)) = 1 := by
        field_simp [ht_pos.ne', hll_pos.ne']
      rw [← Real.sqrt_mul (div_nonneg ht_pos.le hll_pos.le), hinner, Real.sqrt_one]
    calc |2 * B t * meanDeficit X (P[X 1]) t ω|
        = 2 * |B t| * meanDeficit X (P[X 1]) t ω := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hΔ_nn]
      _ ≤ 2 * (η / (2 * M) * Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))) *
            (2 * Real.sqrt (2 * Var[X 1; P]) *
              Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ))) := by gcongr
      _ = (η / 2) * (Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) *
            Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ))) := by
          dsimp only [M]
          field_simp [hM_pos.ne', (Real.sqrt_pos.mpr (mul_pos zero_lt_two hvar)).ne']
          ring
      _ = η / 2 := by rw [hprod_one, mul_one]
      _ < η := half_lt_self hη
  have hdiv := hnum.div hσ hvar.ne'
  rw [zero_div] at hdiv
  exact hdiv.congr fun _ ↦ rfl

private lemma two_mul_div_three_sub_cube_le {r ε : ℝ} (hr0 : 0 ≤ r) (hr_half : r ≤ 1 / 2)
    (hr_eps : r ≤ ε / 6) :
    2 * r / (3 * (1 - r) ^ 3) ≤ ε := by
  have h1mr : 1 / 2 ≤ 1 - r := by linarith
  have hcube : (1 / 8 : ℝ) ≤ (1 - r) ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ (1 - r) ^ 3 := pow_le_pow_left₀ (by norm_num) h1mr 3
  have hden_pos : 0 < 3 * (1 - r) ^ 3 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hε0 : 0 ≤ ε := by linarith
  nlinarith

end PrivateHelpers

/-! ### Growing-Envelope Local Quadratic Asymptotics and Exact LIL -/

section GrowingEnvelopeLIL

/-- Under i.i.d. sampling with finite positive variance and an almost-sure sample envelope
$B_t = o(\sqrt{t / \log\log t})$, for every $\varepsilon > 0$, almost surely eventually
$\mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu) \le \mathrm{ofReal}((1 + \varepsilon)
\Delta_t^2 / (2 \widehat{\sigma}_t^2))$. -/
theorem ae_eventually_klInfEnv_le_one_add_mul_quadratic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) ≤
        ENNReal.ofReal ((1 + ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) :=
  by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  let η : ℝ := min (1 / 2) (ε / 6)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  filter_upwards [henv, tendsto_empiricalVar_ae hmem hindep hident,
    ae_tendsto_tiltRadius_zero hindep hident hvar hB] with ω hω_env hω_var hω_rad
  obtain ⟨T, hT⟩ := mem_envelopeEvent_iff.mp hω_env
  filter_upwards [eventually_ge_atTop (max T 1),
    hω_var.eventually (Ioi_mem_nhds hvar),
    hω_rad.eventually (Metric.ball_mem_nhds 0 hη)] with t ht hσ_pos hrad_lt
  have htT : T ≤ t := (le_max_left T 1).trans ht
  have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
  let _ := isProbabilityMeasure_empiricalMeasure_of_one_le X ht1 ω
  have hsupp : empiricalMeasure X t ω (Set.Icc (-B t) (B t))ᶜ = 0 :=
    empiricalMeasure_compl_Icc_eq_zero fun i hi1 hit ↦ abs_le.mp (hT t htT i hi1 hit)
  rcases lt_or_ge (empiricalMean X t ω) (P[X 1]) with hlt | hge
  · have hBt_nn : 0 ≤ B t := (abs_nonneg (X 1 ω)).trans (hT t htT 1 le_rfl ht1)
    have hΔ_eq : meanDeficit X (P[X 1]) t ω = P[X 1] - empiricalMean X t ω :=
      meanDeficit_of_lt hlt
    have hΔ_pos : 0 < meanDeficit X (P[X 1]) t ω := (meanDeficit_pos_iff _ _ _ _).mpr hlt
    rw [dist_zero_right, Real.norm_eq_abs] at hrad_lt
    set r : ℝ := (meanDeficit X (P[X 1]) t ω / empiricalVar X t ω) * (B t - -B t)
    have hr_eq : r = 2 * B t * meanDeficit X (P[X 1]) t ω / empiricalVar X t ω := by
      dsimp only [r]; ring
    have hr0 : 0 ≤ r := by rw [hr_eq]; positivity
    have hr_lt_eta : r < η := by rwa [← hr_eq, abs_of_nonneg hr0] at hrad_lt
    have hr_lt_one : r < 1 := hr_lt_eta.trans_le ((min_le_left _ _).trans (by norm_num))
    have hquad := klInf_le_quadratic_of_supp_Icc (empiricalMeasure X t ω) hsupp
      (by rwa [← empiricalMean_def]) (by rwa [← empiricalMean_def, ← empiricalVar_def])
      (by simpa only [← empiricalMean_def, ← empiricalVar_def, ← hΔ_eq] using hr_lt_one)
    dsimp only at hquad
    simp only [← empiricalMean_def, ← empiricalVar_def, ← hΔ_eq, ← show r =
      meanDeficit X (P[X 1]) t ω / empiricalVar X t ω * (B t - -B t) from rfl] at hquad
    rw [klInfEnv_def]
    refine hquad.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrem : 2 * r / (3 * (1 - r) ^ 3) ≤ ε :=
      two_mul_div_three_sub_cube_le hr0 (hr_lt_eta.le.trans (min_le_left _ _))
        (hr_lt_eta.le.trans (min_le_right _ _))
    have hQ_nn : 0 ≤ (meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω) := by positivity
    calc ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) *
          (1 + 2 * r / (3 * (1 - r) ^ 3))
        ≤ ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) * (1 + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hQ_nn
      _ = (1 + ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) := mul_comm _ _
  · rw [klInfEnv_eq_zero_of_le_integral hsupp (by rwa [← empiricalMean_def])]
    exact zero_le

/-- Under i.i.d. sampling with finite positive variance and an almost-sure sample envelope
$B_t = o(\sqrt{t / \log\log t})$, for every $\varepsilon > 0$, almost surely eventually
$\mathrm{ofReal}((1 - \varepsilon) \Delta_t^2 / (2 \widehat{\sigma}_t^2)) \le
\mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu)$. -/
theorem ae_eventually_klInfEnv_ge_one_sub_mul_quadratic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
      ENNReal.ofReal ((1 - ε) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω))) ≤
        klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  have hint : Integrable (X 1) P := hmem.integrable one_le_two
  let η_r : ℝ := min (1 / 2) (ε / 24)
  have hη_r : 0 < η_r := lt_min (by norm_num) (by positivity)
  let η_d : ℝ := min 1 (ε / 2)
  have hη_d : 0 < η_d := lt_min zero_lt_one (by positivity)
  filter_upwards [henv, tendsto_empiricalVar_ae hmem hindep hident,
    tendsto_meanDeficit_ae hint hindep hident,
    ae_tendsto_tiltRadius_zero hindep hident hvar hB] with ω hω_env hω_var hω_def hω_rad
  obtain ⟨T, hT⟩ := mem_envelopeEvent_iff.mp hω_env
  have hratio_zero : Tendsto
      (fun t : ℕ ↦ (meanDeficit X (P[X 1]) t ω) ^ 2 / empiricalVar X t ω) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℕ ↦ (meanDeficit X (P[X 1]) t ω) ^ 2) atTop (𝓝 0) := by
      have hp := hω_def.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at hp
      exact hp.congr fun _ ↦ rfl
    have hdiv := hsq.div hω_var hvar.ne'
    rw [zero_div] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  filter_upwards [eventually_ge_atTop (max T 1),
    hω_var.eventually (Ioi_mem_nhds hvar),
    hω_rad.eventually (Metric.ball_mem_nhds 0 hη_r),
    hratio_zero.eventually (Metric.ball_mem_nhds 0 hη_d)] with t ht hσ_pos hrad_lt hrat_lt
  have htT : T ≤ t := (le_max_left T 1).trans ht
  have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
  let _ := isProbabilityMeasure_empiricalMeasure_of_one_le X ht1 ω
  have hsupp : empiricalMeasure X t ω (Set.Icc (-B t) (B t))ᶜ = 0 :=
    empiricalMeasure_compl_Icc_eq_zero fun i hi1 hit ↦ abs_le.mp (hT t htT i hi1 hit)
  rcases lt_or_ge (empiricalMean X t ω) (P[X 1]) with hlt | hge
  · have hBt_nn : 0 ≤ B t := (abs_nonneg (X 1 ω)).trans (hT t htT 1 le_rfl ht1)
    have hΔ_eq : meanDeficit X (P[X 1]) t ω = P[X 1] - empiricalMean X t ω :=
      meanDeficit_of_lt hlt
    have hΔ_pos : 0 < meanDeficit X (P[X 1]) t ω := (meanDeficit_pos_iff _ _ _ _).mpr hlt
    rw [dist_zero_right, Real.norm_eq_abs] at hrad_lt hrat_lt
    set Δ : ℝ := meanDeficit X (P[X 1]) t ω
    set σ2 : ℝ := empiricalVar X t ω
    set r : ℝ := (Δ / σ2) * (B t - -B t)
    have hr_eq : r = 2 * B t * Δ / σ2 := by dsimp only [r]; ring
    have hr0 : 0 ≤ r := by rw [hr_eq]; positivity
    have hr_lt_eta : r < η_r := by rwa [← hr_eq, abs_of_nonneg hr0] at hrad_lt
    have hr_lt_one : r < 1 := hr_lt_eta.trans_le ((min_le_left _ _).trans (by norm_num))
    have hquad := klInf_ge_quadratic_of_supp_Icc' (empiricalMeasure X t ω) hsupp
      (by rwa [← empiricalMean_def]) (by rwa [← empiricalMean_def, ← empiricalVar_def])
      (by simpa only [← empiricalMean_def, ← empiricalVar_def, ← hΔ_eq] using hr_lt_one)
    dsimp only at hquad
    simp only [← empiricalMean_def, ← empiricalVar_def, ← hΔ_eq] at hquad
    rw [klInfEnv_def]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hquad
    change (1 - ε) * (Δ ^ 2 / (2 * σ2)) ≤
      Δ ^ 2 / σ2 - (1 / 2 + r / (3 * (1 - r) ^ 3)) * (Δ ^ 2 / σ2 + Δ ^ 4 / σ2 ^ 2)
    let δ : ℝ := Δ ^ 2 / σ2
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
    have hδ_lt : δ < η_d := by
      change |δ| < η_d at hrat_lt
      rwa [abs_of_nonneg hδ0] at hrat_lt
    have hδ_le1 : δ ≤ 1 := hδ_lt.le.trans (min_le_left _ _)
    have hδ_le_eps : δ ≤ ε / 2 := hδ_lt.le.trans (min_le_right _ _)
    have hα_le : 2 * r / (3 * (1 - r) ^ 3) ≤ ε / 4 :=
      two_mul_div_three_sub_cube_le hr0 (hr_lt_eta.le.trans (min_le_left _ _))
        (by linarith [hr_lt_eta.le.trans (min_le_right _ _)])
    have hα0 : 0 ≤ 2 * r / (3 * (1 - r) ^ 3) := by
      have : 0 < 1 - r := sub_pos.mpr hr_lt_one
      positivity
    have hσ_ne : σ2 ≠ 0 := hσ_pos.ne'
    have hid : Δ ^ 2 / σ2 - (1 / 2 + r / (3 * (1 - r) ^ 3)) * (Δ ^ 2 / σ2 + Δ ^ 4 / σ2 ^ 2) =
        (1 - (δ + (2 * r / (3 * (1 - r) ^ 3)) * (1 + δ))) * (Δ ^ 2 / (2 * σ2)) := by
      dsimp only [δ]; field_simp [hσ_ne]; ring
    rw [hid]
    have herr : δ + (2 * r / (3 * (1 - r) ^ 3)) * (1 + δ) ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hΔ0 : meanDeficit X (P[X 1]) t ω = 0 := (meanDeficit_eq_zero_iff _ _ _ _).mpr hge
    simp [hΔ0]

/-- Shared almost-sure `(1 + δ)^4` eventual upper and `(1 - δ)^4` frequent lower bounds on
`lilEnvRatio B X (P[X 1]) t ω` along countable precision levels `δ_k = 1 / (k + 2)`. -/
private lemma ae_bounds_lilEnvRatio_seq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))) :
    ∀ᵐ ω ∂P,
      (∀ᶠ t : ℕ in atTop, klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) < ⊤) ∧
      ∀ k : ℕ,
        (∀ᶠ t : ℕ in atTop,
          lilEnvRatio B X (P[X 1]) t ω ≤ ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 2)) ^ 4)) ∧
        (∃ᶠ t : ℕ in atTop,
          ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 4) ≤ lilEnvRatio B X (P[X 1]) t ω) := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_lt1 : ∀ k, δ k < 1 := fun k ↦ by
    dsimp [δ]
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hquad_up := ae_all_iff.mpr fun k ↦
    ae_eventually_klInfEnv_le_one_add_mul_quadratic hindep hident hvar henv hB (hδ_pos k)
  have hquad_lo := ae_all_iff.mpr fun k ↦
    ae_eventually_klInfEnv_ge_one_sub_mul_quadratic hindep hident hvar henv hB (hδ_pos k)
  have hlil_up := ae_all_iff.mpr fun k ↦
    ae_eventually_abs_empiricalMean_sub_le hindep hident hvar (hδ_pos k)
  have hlil_lo := ae_all_iff.mpr fun k ↦
    ae_frequently_meanDeficit_ge hindep hident hvar (hδ_pos k)
  filter_upwards [hquad_up, hquad_lo, hlil_up, hlil_lo,
    tendsto_empiricalVar_ae hmem hindep hident] with ω hqu hql hlu hll hσ
  have hfin : ∀ᶠ t : ℕ in atTop, klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) < ⊤ :=
    (hqu 0).mono fun _ ht ↦ ht.trans_lt ENNReal.ofReal_lt_top
  have hσ_rat : Tendsto (fun t : ℕ ↦ Var[X 1; P] / empiricalVar X t ω) atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x := Var[X 1; P])).div hσ hvar.ne'
    rw [div_self hvar.ne'] at hd
    exact hd.congr fun _ ↦ rfl
  refine ⟨hfin, fun k ↦ ⟨?_, ?_⟩⟩
  · have h1pd : 0 < 1 + δ k := by linarith [hδ_pos k]
    filter_upwards [eventually_ge_atTop 3, hqu k, hlu k,
      hσ.eventually (Ioi_mem_nhds hvar),
      hσ_rat.eventually (Iio_mem_nhds (by linarith [hδ_pos k] : 1 < 1 + δ k))]
      with t ht3 hq_t hl_t hσ_pos hrat_lt
    have ht_pos : 0 < (t : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_natCast_pos_of_three_le ht3
    have hΔ_sq : (meanDeficit X (P[X 1]) t ω) ^ 2 ≤
        (1 + δ k) ^ 2 * (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) := by
      have h2 := pow_le_pow_left₀ (meanDeficit_nonneg _ _ _ _)
        ((meanDeficit_le_abs X (P[X 1]) t ω).trans hl_t) 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
    rw [lilEnvRatio_def]
    refine (mul_le_mul_right hq_t _).trans ?_
    rw [mul_comm (ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ)))),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hid : (1 + δ k) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) *
        ((t : ℝ) / Real.log (Real.log (t : ℝ))) =
        (1 + δ k) * ((meanDeficit X (P[X 1]) t ω) ^ 2 /
          (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) *
          (Var[X 1; P] / empiricalVar X t ω) := by
      field_simp [hvar.ne', hσ_pos.ne', ht_pos.ne', hll_pos.ne']
    rw [hid]
    have hL_pos : 0 < 2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ) := by positivity
    have hΔ_div : (meanDeficit X (P[X 1]) t ω) ^ 2 /
        (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) ≤ (1 + δ k) ^ 2 :=
      (div_le_iff₀ hL_pos).mpr hΔ_sq
    calc (1 + δ k) * ((meanDeficit X (P[X 1]) t ω) ^ 2 /
          (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) *
          (Var[X 1; P] / empiricalVar X t ω)
        ≤ (1 + δ k) * (1 + δ k) ^ 2 * (1 + δ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΔ_div h1pd.le) hrat_lt.le
            (by positivity) (by positivity)
      _ = (1 + δ k) ^ 4 := by ring
  · have h1md : 0 < 1 - δ k := sub_pos.mpr (hδ_lt1 k)
    have hev := (eventually_ge_atTop 3).and <| (hql k).and <|
      (hσ.eventually (Ioi_mem_nhds hvar)).and
      (hσ_rat.eventually (Ioi_mem_nhds (by linarith [hδ_pos k] : 1 - δ k < 1)))
    refine ((hll k).and_eventually hev).mono fun t ⟨hl_t, ht3, hq_t, hσ_pos, hrat_gt⟩ ↦ ?_
    have ht_pos : 0 < (t : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_natCast_pos_of_three_le ht3
    have hΔ_sq : (1 - δ k) ^ 2 * (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) ≤
        (meanDeficit X (P[X 1]) t ω) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hl_t 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
    rw [lilEnvRatio_def]
    refine le_trans ?_ (mul_le_mul_right hq_t _)
    rw [mul_comm (ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ)))),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hid : (1 - δ k) * ((meanDeficit X (P[X 1]) t ω) ^ 2 / (2 * empiricalVar X t ω)) *
        ((t : ℝ) / Real.log (Real.log (t : ℝ))) =
        (1 - δ k) * ((meanDeficit X (P[X 1]) t ω) ^ 2 /
          (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) *
          (Var[X 1; P] / empiricalVar X t ω) := by
      field_simp [hvar.ne', hσ_pos.ne', ht_pos.ne', hll_pos.ne']
    rw [hid]
    have hL_pos : 0 < 2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ) := by positivity
    have hΔ_div : (1 - δ k) ^ 2 ≤ (meanDeficit X (P[X 1]) t ω) ^ 2 /
        (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ)) :=
      (le_div_iff₀ hL_pos).mpr hΔ_sq
    calc (1 - δ k) ^ 4
        = (1 - δ k) * (1 - δ k) ^ 2 * (1 - δ k) := by ring
      _ ≤ (1 - δ k) * ((meanDeficit X (P[X 1]) t ω) ^ 2 /
          (2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ))) *
          (Var[X 1; P] / empiricalVar X t ω) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΔ_div h1md.le) hrat_gt.le
            h1md.le (by positivity)

private lemma tendsto_one_add_inv_pow_four :
    Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 2)) ^ 4) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_def]; push_cast; ring
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 4
  rw [add_zero, one_pow] at h
  exact h.congr fun _ ↦ rfl

private lemma tendsto_one_sub_inv_pow_four :
    Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ 4) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_def]; push_cast; ring
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 4
  rw [sub_zero, one_pow] at h
  exact h.congr fun _ ↦ rfl

/-- Growing-envelope law of the iterated logarithm for $\mathrm{KL}_{\inf}^{(t)}$: if
$X_1, X_2, \dots$ are i.i.d. with positive finite variance and $(B_t)$ is an almost-sure sample
envelope satisfying $B_t = o(\sqrt{t / \log\log t})$, then almost surely
$\limsup_{t \to \infty} (t / \log\log t) \mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu) = 1$. -/
theorem ae_limsup_lilEnvRatio_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))) :
    ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilEnvRatio B X (P[X 1]) t ω) atTop = 1 := by
  filter_upwards [ae_bounds_lilEnvRatio_seq hindep hident hvar henv hB] with ω ⟨_, hbounds⟩
  have hup_tendsto :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 2)) ^ 4)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_add_inv_pow_four
  have hlo_tendsto :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ 4)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_sub_inv_pow_four
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' hup_tendsto fun k ↦ limsup_le_of_le (by isBoundedDefault) (hbounds k).1
  · exact le_of_tendsto' hlo_tendsto fun k ↦ le_limsup_of_frequently_le (hbounds k).2

/-- Probability-one form of the growing-envelope law of the iterated logarithm for
$\mathrm{KL}_{\inf}^{(t)}$:
$\mathbb{P}(\limsup_{t \to \infty} (t / \log\log t)
\mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu) = 1) = 1$. -/
theorem prob_limsup_lilEnvRatio_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))) :
    P {ω | limsup (fun t : ℕ ↦ lilEnvRatio B X (P[X 1]) t ω) atTop = 1} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilEnvRatio_eq_one hindep hident hvar henv hB)

/-- Real-valued `.toReal` companion to `ae_limsup_lilEnvRatio_eq_one`: almost surely,
$\mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu)$ is eventually finite, the real-valued normalized
sequence is bounded above and below along `atTop`, and its real `limsup` equals `1`. -/
theorem ae_limsup_toReal_lilEnvRatio_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : B =o[atTop] fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))) :
    ∀ᵐ ω ∂P,
      (∀ᶠ t : ℕ in atTop, klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) < ⊤) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) ∧
      limsup (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) atTop = 1 := by
  filter_upwards [ae_bounds_lilEnvRatio_seq hindep hident hvar henv hB] with ω ⟨hfin, hbounds⟩
  have hev_real_up : ∀ k : ℕ, ∀ᶠ t : ℕ in atTop,
      (lilEnvRatio B X (P[X 1]) t ω).toReal ≤ (1 + 1 / ((k : ℝ) + 2)) ^ 4 := fun k ↦
    (hbounds k).1.mono fun t ht ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) ht
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·)
      (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) :=
    ⟨(1 + 1 / (((0 : ℕ) : ℝ) + 2)) ^ 4, eventually_map.mpr (hev_real_up 0)⟩
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·)
      (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
  have hev_lt_top : ∀ᶠ t : ℕ in atTop, lilEnvRatio B X (P[X 1]) t ω < ⊤ :=
    (hbounds 0).1.mono fun _ ht ↦ ht.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, hbdd_le, hbdd_ge, le_antisymm ?_ ?_⟩
  · exact ge_of_tendsto' tendsto_one_add_inv_pow_four fun k ↦
      limsup_le_of_le hbdd_ge.isCoboundedUnder_le (hev_real_up k)
  · refine le_of_tendsto' tendsto_one_sub_inv_pow_four fun k ↦ ?_
    have hfreq : ∃ᶠ t : ℕ in atTop,
        (1 - 1 / ((k : ℝ) + 2)) ^ 4 ≤ (lilEnvRatio B X (P[X 1]) t ω).toReal :=
      ((hbounds k).2.and_eventually hev_lt_top).mono fun t ⟨hge, hlt_top⟩ ↦
        (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp hge
    exact le_limsup_of_frequently_le hfreq hbdd_le

end GrowingEnvelopeLIL

/-! ### End-to-End Tail-Regime LIL Corollaries -/

section TailRegimeCorollaries

/-- Sharp growing-envelope law of the iterated logarithm for i.i.d. observations with
$v$-subgaussian tails $\mathbb{P}(|X_1 - \mu| > x) \le 2 \exp(-x^2 / (2 v))$ under
`subgaussianEnvelope (P[X 1]) v ε`. -/
theorem ae_limsup_lilEnvRatio_subgaussianEnvelope_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (htail : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | x < |X 1 ω - P[X 1]|} ≤ 2 * Real.exp (-x ^ 2 / (2 * v))) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℕ ↦ lilEnvRatio (subgaussianEnvelope (P[X 1]) v ε) X (P[X 1]) t ω)
        atTop = 1 :=
  ae_limsup_lilEnvRatio_eq_one hindep hident hvar
    (ae_mem_envelopeEvent_subgaussianEnvelope hident hv hε htail)
    (isLittleO_subgaussianEnvelope (P[X 1]) v ε)

/-- Probability-one form of the growing-envelope LIL under subgaussian tails. -/
theorem prob_limsup_lilEnvRatio_subgaussianEnvelope_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (htail : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | x < |X 1 ω - P[X 1]|} ≤ 2 * Real.exp (-x ^ 2 / (2 * v))) :
    P {ω | limsup (fun t : ℕ ↦ lilEnvRatio (subgaussianEnvelope (P[X 1]) v ε) X (P[X 1]) t ω)
        atTop = 1} = 1 :=
  prob_eq_one_of_ae
    (ae_limsup_lilEnvRatio_subgaussianEnvelope_eq_one hindep hident hvar hv hε htail)

/-- Sharp growing-envelope law of the iterated logarithm for i.i.d. observations with
$(K, c)$-subexponential tails $\mathbb{P}(|X_1 - \mu| > x) \le K \exp(-c x)$ under
`subexpEnvelope (P[X 1]) c ε`. -/
theorem ae_limsup_lilEnvRatio_subexpEnvelope_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {K c ε : ℝ} (hK : 0 < K) (hc : 0 < c) (hε : 0 < ε)
    (htail : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | x < |X 1 ω - P[X 1]|} ≤ K * Real.exp (-c * x)) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℕ ↦ lilEnvRatio (subexpEnvelope (P[X 1]) c ε) X (P[X 1]) t ω)
        atTop = 1 :=
  ae_limsup_lilEnvRatio_eq_one hindep hident hvar
    (ae_mem_envelopeEvent_subexpEnvelope hident hK hc hε htail)
    (isLittleO_subexpEnvelope (P[X 1]) c ε)

/-- Probability-one form of the growing-envelope LIL under subexponential tails. -/
theorem prob_limsup_lilEnvRatio_subexpEnvelope_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {K c ε : ℝ} (hK : 0 < K) (hc : 0 < c) (hε : 0 < ε)
    (htail : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | x < |X 1 ω - P[X 1]|} ≤ K * Real.exp (-c * x)) :
    P {ω | limsup (fun t : ℕ ↦ lilEnvRatio (subexpEnvelope (P[X 1]) c ε) X (P[X 1]) t ω)
        atTop = 1} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilEnvRatio_subexpEnvelope_eq_one hindep hident hvar hK hc hε htail)

/-- Sharp growing-envelope law of the iterated logarithm for i.i.d. observations with finite
$p$-th absolute moment ($p > 2$, $\gamma > 1 / p$) under `momentEnvelope p γ`. -/
theorem ae_limsup_lilEnvRatio_momentEnvelope_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {p γ : ℝ} (hp : 2 < p) (hγ : 1 / p < γ)
    (hmom : Integrable (fun ω ↦ |X 1 ω| ^ p) P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilEnvRatio (momentEnvelope p γ) X (P[X 1]) t ω) atTop = 1 :=
  ae_limsup_lilEnvRatio_eq_one hindep hident hvar
    (ae_mem_envelopeEvent_momentEnvelope hident hp hγ hmom)
    (isLittleO_momentEnvelope hp hγ)

/-- Probability-one form of the growing-envelope LIL under finite $p$-th absolute moment
($p > 2$, $\gamma > 1 / p$). -/
theorem prob_limsup_lilEnvRatio_momentEnvelope_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {p γ : ℝ} (hp : 2 < p) (hγ : 1 / p < γ)
    (hmom : Integrable (fun ω ↦ |X 1 ω| ^ p) P) :
    P {ω | limsup (fun t : ℕ ↦ lilEnvRatio (momentEnvelope p γ) X (P[X 1]) t ω) atTop = 1} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilEnvRatio_momentEnvelope_eq_one hindep hident hvar hp hγ hmom)

end TailRegimeCorollaries

/-! ### Large-Envelope Collapse and Critical $p = 2$ Envelope Collapse -/

section LargeEnvelopeCollapse

private lemma tendsto_atTop_of_tendsto_div_lilScale {B : ℕ → ℝ}
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    Tendsto B atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.eventually_ge_atTop M')
  refine ⟨max N 3, fun t ht ↦ ?_⟩
  have htN : N ≤ t := (le_max_left N 3).trans ht
  have ht3 : 3 ≤ t := (le_max_right N 3).trans ht
  have h1 := one_le_sqrt_div_log_log_of_three_le ht3
  have hpos : 0 < Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) := zero_lt_one.trans_le h1
  have hBt : M' * Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) ≤ B t :=
    (le_div_iff₀ hpos).mp (hN t htN)
  calc M ≤ M' := le_max_left M 1
    _ ≤ M' * Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) :=
      le_mul_of_one_le_right hM'_pos.le h1
    _ ≤ B t := hBt

/-- Deterministic sample-path sprinkling bound when $B_t / \sqrt{t / \log\log t} \to \infty$: on
any outcome $\omega \in \mathcal{E}_B$ satisfying an iterated-logarithm upper bound on
$|\widehat{\mu}_t(\omega) - \mu|$, `klInfEnv` is eventually finite and `lilEnvRatio B X μ t ω`
is eventually bounded by `ofReal (u t)` for a nonnegative sequence `u t → 0`. -/
private lemma eventually_lilEnvRatio_le_of_mem_envelopeEvent {Ω : Type*} {B : ℕ → ℝ}
    {X : ℕ → Ω → ℝ} {μ : ℝ} {ω : Ω}
    (henv : ω ∈ envelopeEvent B X)
    (hlil : ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      |empiricalMean X t ω - μ| ≤ C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)))
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ (∀ᶠ t : ℕ in atTop, 0 ≤ u t) ∧
      ∀ᶠ t : ℕ in atTop, lilEnvRatio B X μ t ω ≤ ENNReal.ofReal (u t) := by
  obtain ⟨T_env, hT_env⟩ := mem_envelopeEvent_iff.mp henv
  obtain ⟨C₀, hC₀⟩ := hlil
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hB_top : Tendsto B atTop atTop := tendsto_atTop_of_tendsto_div_lilScale hB
  let q : ℕ → ℝ := fun t ↦ (B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))⁻¹
  have hq_zero : Tendsto q atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hB
  let u : ℕ → ℝ := fun t ↦ 4 * C * q t
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    simpa [u, mul_zero] using hq_zero.const_mul (4 * C)
  have hu_nn : ∀ᶠ t : ℕ in atTop, 0 ≤ u t := by
    filter_upwards [hB.eventually_ge_atTop 1] with t ht
    have hq_nn : 0 ≤ q t := inv_nonneg.mpr (zero_le_one.trans ht)
    exact mul_nonneg (by positivity) hq_nn
  have hmean_tendsto : Tendsto (fun t : ℕ ↦ C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_sqrt_log_log_div_atTop.const_mul C
  refine ⟨u, hu_zero, hu_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (max T_env 3), hC₀,
    hmean_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hB_top.eventually_ge_atTop (2 * (|μ| + 1))] with t ht hC₀_t hsmall hBt_ge
  have htT : T_env ≤ t := (le_max_left T_env 3).trans ht
  have ht3 : 3 ≤ t := (le_max_right T_env 3).trans ht
  have ht1 : 1 ≤ t := by omega
  let _ := isProbabilityMeasure_empiricalMeasure_of_one_le X ht1 ω
  have hsupp : empiricalMeasure X t ω (Set.Icc (-B t) (B t))ᶜ = 0 :=
    empiricalMeasure_compl_Icc_eq_zero fun i hi1 hit ↦ abs_le.mp (hT_env t htT i hi1 hit)
  have hdiff_le : |empiricalMean X t ω - μ| ≤
      C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) :=
    hC₀_t.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.sqrt_nonneg _))
  have hdiff_small : |empiricalMean X t ω - μ| < 1 / 8 := hdiff_le.trans_lt hsmall
  have hBt_pos : 0 < B t := by linarith [show 0 < 2 * (|μ| + 1) by positivity]
  rcases lt_or_ge (empiricalMean X t ω) μ with hlt | hge
  · have hμ_lt_B : μ < B t := by linarith [le_abs_self μ]
    have hmean_abs : |empiricalMean X t ω| ≤ |μ| + 1 := by
      have h1 := abs_add_le (empiricalMean X t ω - μ) μ
      rw [sub_add_cancel] at h1; linarith
    have hden_ge : B t / 2 ≤ B t - empiricalMean X t ω := by
      linarith [le_abs_self (empiricalMean X t ω)]
    have hm_mem : μ ∈ Set.Ioo (∫ x, x ∂empiricalMeasure X t ω) (B t) := by
      rw [← empiricalMean_def]; exact ⟨hlt, hμ_lt_B⟩
    have hsprink := klInf_le_sprinkling hBt_pos (empiricalMeasure X t ω) hsupp hm_mem
    set ε_t : ℝ := (μ - empiricalMean X t ω) / (B t - empiricalMean X t ω)
    have hε_nn : 0 ≤ ε_t := div_nonneg (sub_pos.mpr hlt).le (by linarith)
    have hε_le_two : ε_t ≤ 2 * (μ - empiricalMean X t ω) / B t :=
      (div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by positivity) hden_ge).trans_eq
        (by field_simp [hBt_pos.ne'])
    have hBt_ge1 : 1 ≤ B t := by linarith [abs_nonneg μ]
    have hε_half : ε_t ≤ 1 / 2 := by
      have hsub_lt : μ - empiricalMean X t ω < 1 / 8 := by linarith [(abs_lt.mp hdiff_small).1]
      exact hε_le_two.trans ((div_le_iff₀ hBt_pos).mpr (by linarith))
    have hlog_le : -Real.log (1 - ε_t) ≤
        4 * C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) / B t := by
      have h1 := neg_log_one_sub_le_two_mul ⟨hε_nn, hε_half⟩
      have hsub_le : μ - empiricalMean X t ω ≤
          C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) :=
        by linarith [(abs_le.mp hdiff_le).1]
      calc -Real.log (1 - ε_t) ≤ 2 * (2 * (μ - empiricalMean X t ω) / B t) :=
            h1.trans (mul_le_mul_of_nonneg_left hε_le_two zero_le_two)
        _ = 4 * (μ - empiricalMean X t ω) / B t := by ring
        _ ≤ 4 * (C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ))) / B t := by gcongr
        _ = 4 * C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) / B t := by ring
    have ht_pos : 0 < (t : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_natCast_pos_of_three_le ht3
    have hc_pos : 0 < (t : ℝ) / Real.log (Real.log (t : ℝ)) := div_pos ht_pos hll_pos
    rw [lilEnvRatio_def, klInfEnv_def]
    have hsprink' : klInf (-B t) (B t) (empiricalMeasure X t ω) μ ≤
        ENNReal.ofReal (-Real.log (1 - ε_t)) := by simpa only [← empiricalMean_def] using hsprink
    refine (mul_le_mul_right hsprink' _).trans ?_
    rw [← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hlog_le hc_pos.le).trans_eq ?_)
    dsimp only [u, q]
    rw [Real.sqrt_div hll_pos.le, Real.sqrt_div ht_pos.le]
    have hst := Real.mul_self_sqrt ht_pos.le
    have hsll := Real.mul_self_sqrt hll_pos.le
    field_simp [ht_pos.ne', hll_pos.ne', hBt_pos.ne',
      (Real.sqrt_pos.mpr ht_pos).ne', (Real.sqrt_pos.mpr hll_pos).ne']
    nlinarith [hst, hsll]
  · rw [lilEnvRatio_def, klInfEnv_eq_zero_of_le_integral hsupp (by rwa [← empiricalMean_def]),
      mul_zero]
    exact zero_le

/-- Deterministic sample-path collapse: on any outcome $\omega \in \mathcal{E}_B$ satisfying an
iterated-logarithm upper bound $|\widehat{\mu}_t(\omega) - \mu| \le C \sqrt{(\log\log t) / t}$ for
large $t$, if $B_t / \sqrt{t / \log\log t} \to \infty$, then
$(t / \log\log t) \mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t(\omega), \mu) \to 0$. -/
theorem tendsto_lilEnvRatio_zero_of_mem_envelopeEvent {Ω : Type*} {B : ℕ → ℝ}
    {X : ℕ → Ω → ℝ} {μ : ℝ} {ω : Ω}
    (henv : ω ∈ envelopeEvent B X)
    (hlil : ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      |empiricalMean X t ω - μ| ≤ C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)))
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    Tendsto (fun t : ℕ ↦ lilEnvRatio B X μ t ω) atTop (𝓝 0) := by
  obtain ⟨u, hu_zero, _, hle⟩ := eventually_lilEnvRatio_le_of_mem_envelopeEvent henv hlil hB
  have hofReal_zero : Tendsto (fun t : ℕ ↦ ENNReal.ofReal (u t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hofReal_zero
    (Eventually.of_forall fun _ ↦ zero_le) hle

/-- Deterministic sample-path `limsup = 0` collapse when $\omega \in \mathcal{E}_B$,
$|\widehat{\mu}_t(\omega) - \mu| = O(\sqrt{(\log\log t) / t})$, and
$B_t / \sqrt{t / \log\log t} \to \infty$. -/
theorem limsup_lilEnvRatio_eq_zero_of_mem_envelopeEvent {Ω : Type*} {B : ℕ → ℝ}
    {X : ℕ → Ω → ℝ} {μ : ℝ} {ω : Ω}
    (henv : ω ∈ envelopeEvent B X)
    (hlil : ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      |empiricalMean X t ω - μ| ≤ C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)))
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    limsup (fun t : ℕ ↦ lilEnvRatio B X μ t ω) atTop = 0 :=
  (tendsto_lilEnvRatio_zero_of_mem_envelopeEvent henv hlil hB).limsup_eq

/-- Almost-sure collapse of the iterated-logarithm normalized $\mathrm{KL}_{\inf}^{(t)}$ cost when
an almost-sure sample envelope satisfies $B_t / \sqrt{t / \log\log t} \to \infty$. -/
theorem ae_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilEnvRatio B X (P[X 1]) t ω) atTop = 0 := by
  filter_upwards [henv, ae_eventually_abs_empiricalMean_sub_le hindep hident hvar zero_lt_one]
    with ω hω_env hω_lil
  refine limsup_lilEnvRatio_eq_zero_of_mem_envelopeEvent hω_env
    ⟨2 * Real.sqrt (2 * Var[X 1; P]), hω_lil.mono fun t ht ↦ ht.trans_eq ?_⟩ hB
  rw [show 2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ) =
      (2 * Var[X 1; P]) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)) by ring,
    Real.sqrt_mul (by positivity)]
  ring

/-- Probability-one collapse of the iterated-logarithm normalized $\mathrm{KL}_{\inf}^{(t)}$ cost
when $B_t / \sqrt{t / \log\log t} \to \infty$. -/
theorem prob_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    P {ω | limsup (fun t : ℕ ↦ lilEnvRatio B X (P[X 1]) t ω) atTop = 0} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop hindep hident hvar henv hB)

/-- Real-valued `.toReal` companion for large-envelope collapse: almost surely
$(t / \log\log t) \mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu)$ is eventually finite, converges to
`0` in `ℝ`, and has real `limsup` equal to `0`. -/
theorem ae_tendsto_toReal_lilEnvRatio_zero_of_tendsto_div_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {B : ℕ → ℝ}
    (henv : ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X)
    (hB : Tendsto (fun t : ℕ ↦ B t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop) :
    ∀ᵐ ω ∂P,
      (∀ᶠ t : ℕ in atTop, klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) < ⊤) ∧
      Tendsto (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) atTop (𝓝 0) ∧
      limsup (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) atTop = 0 := by
  filter_upwards [henv, ae_eventually_abs_empiricalMean_sub_le hindep hident hvar zero_lt_one]
    with ω hω_env hω_lil
  have hlil' : ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      |empiricalMean X t ω - P[X 1]| ≤ C * Real.sqrt (Real.log (Real.log (t : ℝ)) / (t : ℝ)) :=
    ⟨2 * Real.sqrt (2 * Var[X 1; P]), hω_lil.mono fun t ht ↦ ht.trans_eq <| by
      rw [show 2 * Var[X 1; P] * Real.log (Real.log (t : ℝ)) / (t : ℝ) =
          (2 * Var[X 1; P]) * (Real.log (Real.log (t : ℝ)) / (t : ℝ)) by ring,
        Real.sqrt_mul (by positivity)]
      ring⟩
  obtain ⟨u, hu_zero, hu_nn, hle⟩ := eventually_lilEnvRatio_le_of_mem_envelopeEvent hω_env hlil' hB
  have hfin : ∀ᶠ t : ℕ in atTop, klInfEnv B t (empiricalMeasure X t ω) (P[X 1]) < ⊤ := by
    filter_upwards [eventually_ge_atTop 3, hle] with t ht3 ht_le
    have hc_pos : 0 < (t : ℝ) / Real.log (Real.log (t : ℝ)) :=
      div_pos (by positivity) (log_log_natCast_pos_of_three_le ht3)
    have hc_ne_zero : ENNReal.ofReal ((t : ℝ) / Real.log (Real.log (t : ℝ))) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hc_pos
    rw [lilEnvRatio_def] at ht_le
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top hc_ne_zero] at ht_le
    exact absurd ht_le (not_le_of_gt ENNReal.ofReal_lt_top)
  have htend : Tendsto (fun t : ℕ ↦ (lilEnvRatio B X (P[X 1]) t ω).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_zero
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      ((hu_nn.and hle).mono fun _ ⟨hunn, htle⟩ ↦ ENNReal.toReal_le_of_le_ofReal hunn htle)
  exact ⟨hfin, htend, htend.limsup_eq⟩

/-- Critical $p = 2$ envelope collapse: for i.i.d. observations with positive finite variance and
any $\gamma > 1 / 2$, the valid deterministic envelope `p2Envelope γ` forces
$\limsup_{t \to \infty} (t / \log\log t) \mathrm{KL}_{\inf}^{(t)}(\widehat{P}_t, \mu) = 0$ almost
surely. -/
theorem ae_limsup_lilEnvRatio_p2Envelope_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ lilEnvRatio (p2Envelope γ) X (P[X 1]) t ω) atTop = 0 := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  exact ae_limsup_lilEnvRatio_eq_zero_of_tendsto_div_atTop hindep hident hvar
    (ae_mem_envelopeEvent_p2Envelope hident hmem.integrable_sq hγ)
    (tendsto_p2Envelope_div_lilScale_atTop hγ)

/-- Probability-one form of `p2Envelope γ` collapse for $\gamma > 1 / 2$. -/
theorem prob_limsup_lilEnvRatio_p2Envelope_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {γ : ℝ} (hγ : 1 / 2 < γ) :
    P {ω | limsup (fun t : ℕ ↦ lilEnvRatio (p2Envelope γ) X (P[X 1]) t ω) atTop = 0} = 1 :=
  prob_eq_one_of_ae (ae_limsup_lilEnvRatio_p2Envelope_eq_zero hindep hident hvar hγ)

/-- Real-valued `.toReal` companion to `ae_limsup_lilEnvRatio_p2Envelope_eq_zero` for
$\gamma > 1 / 2$. -/
theorem ae_limsup_toReal_lilEnvRatio_p2Envelope_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : ℕ ↦ X (i + 1)) P)
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hvar : 0 < Var[X 1; P]) {γ : ℝ} (hγ : 1 / 2 < γ) :
    ∀ᵐ ω ∂P,
      (∀ᶠ t : ℕ in atTop,
        klInfEnv (p2Envelope γ) t (empiricalMeasure X t ω) (P[X 1]) < ⊤) ∧
      Tendsto (fun t : ℕ ↦ (lilEnvRatio (p2Envelope γ) X (P[X 1]) t ω).toReal) atTop (𝓝 0) ∧
      limsup (fun t : ℕ ↦ (lilEnvRatio (p2Envelope γ) X (P[X 1]) t ω).toReal) atTop = 0 := by
  have hmem : MemLp (X 1) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar.ne'
  exact ae_tendsto_toReal_lilEnvRatio_zero_of_tendsto_div_atTop hindep hident hvar
    (ae_mem_envelopeEvent_p2Envelope hident hmem.integrable_sq hγ)
    (tendsto_p2Envelope_div_lilScale_atTop hγ)

end LargeEnvelopeCollapse

/-! ### Concrete Unbounded Intended-Domain Witness: Standard Gaussian $\mathcal{N}(0, 1)$ -/

section StandardNormalWitness

/-- Infinite product probability measure $\bigotimes_{i \in \mathbb{N}} \mathcal{N}(0, 1)$ on
sample paths `ℕ → ℝ`. -/
noncomputable def stdNormalSampleMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional unfolding of `stdNormalSampleMeasure`. -/
theorem stdNormalSampleMeasure_def :
    stdNormalSampleMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

instance instIsProbabilityMeasureStdNormalSampleMeasure :
    IsProbabilityMeasure stdNormalSampleMeasure := by
  rw [stdNormalSampleMeasure_def]
  infer_instance

/-- Coordinate process $X_i(\omega) = \omega(i)$ on `(ℕ → ℝ, stdNormalSampleMeasure)`. -/
@[expose] def stdNormalProcess (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

/-- Definitional unfolding of `stdNormalProcess`. -/
theorem stdNormalProcess_def (i : ℕ) (ω : ℕ → ℝ) : stdNormalProcess i ω = ω i := by rfl

@[simp, grind =]
theorem stdNormalProcess_apply (i : ℕ) (ω : ℕ → ℝ) : stdNormalProcess i ω = ω i := rfl

private lemma identDistrib_stdNormalProcess_id (i : ℕ) :
    IdentDistrib (stdNormalProcess i) (id : ℝ → ℝ) stdNormalSampleMeasure (gaussianReal 0 1) :=
  ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
    have heval : stdNormalProcess i = fun x : ℕ → ℝ ↦ x i := rfl
    rw [stdNormalSampleMeasure_def, heval, Measure.infinitePi_map_eval, Measure.map_id]⟩

/-- Mutual independence of the 1-indexed standard normal sequence
`(stdNormalProcess (i + 1))_{i : ℕ}`. -/
theorem iIndepFun_stdNormalProcess :
    iIndepFun (fun i : ℕ ↦ stdNormalProcess (i + 1)) stdNormalSampleMeasure := by
  have hall : iIndepFun stdNormalProcess stdNormalSampleMeasure := by
    rw [stdNormalSampleMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  exact hall.precomp Nat.succ_injective

/-- Stationarity (identical distribution) of `(stdNormalProcess (i + 1))_{i : ℕ}`. -/
theorem identDistrib_stdNormalProcess (i : ℕ) :
    IdentDistrib (stdNormalProcess (i + 1)) (stdNormalProcess 1)
      stdNormalSampleMeasure stdNormalSampleMeasure := by
  rw [stdNormalSampleMeasure_def]
  exact Measure.identDistrib_eval_infinitePi (gaussianReal 0 1) (i + 1) 1

/-- `stdNormalProcess 1` has mean `0` under `stdNormalSampleMeasure`. -/
theorem integral_stdNormalProcess : stdNormalSampleMeasure[stdNormalProcess 1] = 0 := by
  rw [(identDistrib_stdNormalProcess_id 1).integral_eq]
  exact integral_id_gaussianReal

/-- `stdNormalProcess 1` has variance `1` under `stdNormalSampleMeasure`. -/
theorem variance_stdNormalProcess : Var[stdNormalProcess 1; stdNormalSampleMeasure] = 1 := by
  rw [(identDistrib_stdNormalProcess_id 1).variance_eq]
  simp

/-- `stdNormalProcess 1` belongs to $L^p(\mathrm{stdNormalSampleMeasure})$ for every finite
$p \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_stdNormalProcess (p : ℝ≥0) : MemLp (stdNormalProcess 1) p stdNormalSampleMeasure :=
  (identDistrib_stdNormalProcess_id 1).symm.memLp_snd (memLp_id_gaussianReal p)

/-- `stdNormalProcess 1` has a 1-subgaussian moment-generating function under
`stdNormalSampleMeasure`. -/
theorem hasSubgaussianMGF_stdNormalProcess :
    HasSubgaussianMGF (stdNormalProcess 1) 1 stdNormalSampleMeasure := by
  have hid : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    { integrable_exp_mul := fun t ↦ integrable_exp_mul_gaussianReal t
      mgf_le := fun t ↦ by
        rw [congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t]
        simp }
  exact hid.congr_identDistrib (identDistrib_stdNormalProcess_id 1).symm

private lemma subgaussian_tail_stdNormalProcess {x : ℝ} (hx : 0 ≤ x) :
    stdNormalSampleMeasure.real {ω | x < |stdNormalProcess 1 ω - 0|} ≤
      2 * Real.exp (-x ^ 2 / (2 * 1)) := by
  simp only [sub_zero]
  have hpos := hasSubgaussianMGF_stdNormalProcess.measure_ge_le hx
  have hneg := hasSubgaussianMGF_stdNormalProcess.neg.measure_ge_le hx
  have hsub : {ω | x < |stdNormalProcess 1 ω|} ⊆
      {ω | x ≤ stdNormalProcess 1 ω} ∪ {ω | x ≤ (-stdNormalProcess 1) ω} := fun ω hω ↦ by
    have hlt : x < |stdNormalProcess 1 ω| := hω
    rcases lt_abs.mp hlt with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  calc stdNormalSampleMeasure.real {ω | x < |stdNormalProcess 1 ω|}
      ≤ stdNormalSampleMeasure.real
          ({ω | x ≤ stdNormalProcess 1 ω} ∪ {ω | x ≤ (-stdNormalProcess 1) ω}) :=
        measureReal_mono hsub
    _ ≤ stdNormalSampleMeasure.real {ω | x ≤ stdNormalProcess 1 ω} +
          stdNormalSampleMeasure.real {ω | x ≤ (-stdNormalProcess 1) ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-x ^ 2 / (2 * (1 : ℝ≥0))) + Real.exp (-x ^ 2 / (2 * (1 : ℝ≥0))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-x ^ 2 / (2 * 1)) := by push_cast; ring

private lemma subexp_tail_stdNormalProcess {x : ℝ} (hx : 0 ≤ x) :
    stdNormalSampleMeasure.real {ω | x < |stdNormalProcess 1 ω - 0|} ≤
      (2 * Real.exp (1 / 2)) * Real.exp (-1 * x) := by
  refine (subgaussian_tail_stdNormalProcess hx).trans ?_
  have hexp : -x ^ 2 / (2 * 1) ≤ 1 / 2 + (-1 * x) := by nlinarith [sq_nonneg (x - 1)]
  calc 2 * Real.exp (-x ^ 2 / (2 * 1))
      ≤ 2 * Real.exp (1 / 2 + (-1 * x)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two
    _ = (2 * Real.exp (1 / 2)) * Real.exp (-1 * x) := by rw [Real.exp_add]; ring

/-- Concrete instantiation of the subgaussian growing-envelope LIL (`subgaussianEnvelope 0 1 1`) on
the unbounded standard normal i.i.d. process. -/
theorem ae_limsup_lilEnvRatio_subgaussian_stdNormal :
    ∀ᵐ ω ∂stdNormalSampleMeasure,
      limsup (fun t : ℕ ↦ lilEnvRatio (subgaussianEnvelope 0 1 1) stdNormalProcess 0 t ω)
        atTop = 1 := by
  have hvar : 0 < Var[stdNormalProcess 1; stdNormalSampleMeasure] := by
    rw [variance_stdNormalProcess]; exact zero_lt_one
  have h := ae_limsup_lilEnvRatio_subgaussianEnvelope_eq_one
    iIndepFun_stdNormalProcess identDistrib_stdNormalProcess hvar zero_lt_one zero_lt_one
    (fun x hx ↦ by rw [integral_stdNormalProcess]; exact subgaussian_tail_stdNormalProcess hx)
  simpa only [integral_stdNormalProcess] using h

/-- Probability-one subgaussian growing-envelope LIL on the standard normal i.i.d. process. -/
theorem prob_limsup_lilEnvRatio_subgaussian_stdNormal :
    stdNormalSampleMeasure
      {ω | limsup (fun t : ℕ ↦ lilEnvRatio (subgaussianEnvelope 0 1 1) stdNormalProcess 0 t ω)
        atTop = 1} = 1 :=
  prob_eq_one_of_ae ae_limsup_lilEnvRatio_subgaussian_stdNormal

/-- Concrete instantiation of the subexponential growing-envelope LIL (`subexpEnvelope 0 1 1`) on
the unbounded standard normal i.i.d. process. -/
theorem ae_limsup_lilEnvRatio_subexp_stdNormal :
    ∀ᵐ ω ∂stdNormalSampleMeasure,
      limsup (fun t : ℕ ↦ lilEnvRatio (subexpEnvelope 0 1 1) stdNormalProcess 0 t ω)
        atTop = 1 := by
  have hvar : 0 < Var[stdNormalProcess 1; stdNormalSampleMeasure] := by
    rw [variance_stdNormalProcess]; exact zero_lt_one
  have hK : 0 < 2 * Real.exp (1 / 2) := by positivity
  have h := ae_limsup_lilEnvRatio_subexpEnvelope_eq_one
    iIndepFun_stdNormalProcess identDistrib_stdNormalProcess hvar hK zero_lt_one zero_lt_one
    (fun x hx ↦ by rw [integral_stdNormalProcess]; exact subexp_tail_stdNormalProcess hx)
  simpa only [integral_stdNormalProcess] using h

/-- Probability-one subexponential growing-envelope LIL on the standard normal i.i.d. process. -/
theorem prob_limsup_lilEnvRatio_subexp_stdNormal :
    stdNormalSampleMeasure
      {ω | limsup (fun t : ℕ ↦ lilEnvRatio (subexpEnvelope 0 1 1) stdNormalProcess 0 t ω)
        atTop = 1} = 1 :=
  prob_eq_one_of_ae ae_limsup_lilEnvRatio_subexp_stdNormal

/-- Concrete instantiation of the finite-moment growing-envelope LIL
(`momentEnvelope 4 (1 / 2)`) on the unbounded standard normal i.i.d. process. -/
theorem ae_limsup_lilEnvRatio_moment_stdNormal :
    ∀ᵐ ω ∂stdNormalSampleMeasure,
      limsup (fun t : ℕ ↦ lilEnvRatio (momentEnvelope 4 (1 / 2)) stdNormalProcess 0 t ω)
        atTop = 1 := by
  have hvar : 0 < Var[stdNormalProcess 1; stdNormalSampleMeasure] := by
    rw [variance_stdNormalProcess]; exact zero_lt_one
  have hmom4 : Integrable (fun ω ↦ |stdNormalProcess 1 ω| ^ (4 : ℝ)) stdNormalSampleMeasure := by
    have hlp : MemLp (stdNormalProcess 1) (4 : ℝ≥0∞) stdNormalSampleMeasure :=
      memLp_stdNormalProcess 4
    simpa [Real.norm_eq_abs] using hlp.integrable_norm_rpow'
  have h := ae_limsup_lilEnvRatio_momentEnvelope_eq_one
    iIndepFun_stdNormalProcess identDistrib_stdNormalProcess hvar
    (by norm_num : (2 : ℝ) < 4) (by norm_num : (1 : ℝ) / 4 < 1 / 2) hmom4
  simpa only [integral_stdNormalProcess] using h

/-- Probability-one finite-moment growing-envelope LIL on the standard normal i.i.d. process. -/
theorem prob_limsup_lilEnvRatio_moment_stdNormal :
    stdNormalSampleMeasure
      {ω | limsup (fun t : ℕ ↦ lilEnvRatio (momentEnvelope 4 (1 / 2)) stdNormalProcess 0 t ω)
        atTop = 1} = 1 :=
  prob_eq_one_of_ae ae_limsup_lilEnvRatio_moment_stdNormal

/-- Concrete instantiation of the $p = 2$ large-envelope collapse (`p2Envelope 1`) on the unbounded
standard normal i.i.d. process. -/
theorem ae_limsup_lilEnvRatio_p2_stdNormal :
    ∀ᵐ ω ∂stdNormalSampleMeasure,
      limsup (fun t : ℕ ↦ lilEnvRatio (p2Envelope 1) stdNormalProcess 0 t ω) atTop = 0 := by
  have hvar : 0 < Var[stdNormalProcess 1; stdNormalSampleMeasure] := by
    rw [variance_stdNormalProcess]; exact zero_lt_one
  have h := ae_limsup_lilEnvRatio_p2Envelope_eq_zero
    iIndepFun_stdNormalProcess identDistrib_stdNormalProcess hvar (by norm_num : (1 : ℝ) / 2 < 1)
  simpa only [integral_stdNormalProcess] using h

/-- Probability-one $p = 2$ large-envelope collapse (`p2Envelope 1`) on the standard normal i.i.d.
process. -/
theorem prob_limsup_lilEnvRatio_p2_stdNormal :
    stdNormalSampleMeasure
      {ω | limsup (fun t : ℕ ↦ lilEnvRatio (p2Envelope 1) stdNormalProcess 0 t ω) atTop = 0} = 1 :=
  prob_eq_one_of_ae ae_limsup_lilEnvRatio_p2_stdNormal

/-- Simultaneous sample-path envelope dichotomy on the standard normal i.i.d. process: almost
surely, `subgaussianEnvelope 0 1 1`, `subexpEnvelope 0 1 1`, and `momentEnvelope 4 (1 / 2)` all
achieve the sharp iterated-logarithm constant `1`, whereas the supercritical envelope
`p2Envelope 1` collapses the normalized $\mathrm{KL}_{\inf}^{(t)}$ cost to `0`. -/
theorem ae_stdNormal_simultaneous_envelope_dichotomy :
    ∀ᵐ ω ∂stdNormalSampleMeasure,
      limsup (fun t : ℕ ↦ lilEnvRatio (subgaussianEnvelope 0 1 1) stdNormalProcess 0 t ω)
        atTop = 1 ∧
      limsup (fun t : ℕ ↦ lilEnvRatio (subexpEnvelope 0 1 1) stdNormalProcess 0 t ω)
        atTop = 1 ∧
      limsup (fun t : ℕ ↦ lilEnvRatio (momentEnvelope 4 (1 / 2)) stdNormalProcess 0 t ω)
        atTop = 1 ∧
      limsup (fun t : ℕ ↦ lilEnvRatio (p2Envelope 1) stdNormalProcess 0 t ω) atTop = 0 := by
  filter_upwards [ae_limsup_lilEnvRatio_subgaussian_stdNormal,
    ae_limsup_lilEnvRatio_subexp_stdNormal,
    ae_limsup_lilEnvRatio_moment_stdNormal,
    ae_limsup_lilEnvRatio_p2_stdNormal] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Probability-one simultaneous envelope dichotomy on the standard normal i.i.d. process. -/
theorem prob_stdNormal_simultaneous_envelope_dichotomy :
    stdNormalSampleMeasure
      {ω | limsup (fun t : ℕ ↦ lilEnvRatio (subgaussianEnvelope 0 1 1) stdNormalProcess 0 t ω)
            atTop = 1 ∧
          limsup (fun t : ℕ ↦ lilEnvRatio (subexpEnvelope 0 1 1) stdNormalProcess 0 t ω)
            atTop = 1 ∧
          limsup (fun t : ℕ ↦ lilEnvRatio (momentEnvelope 4 (1 / 2)) stdNormalProcess 0 t ω)
            atTop = 1 ∧
          limsup (fun t : ℕ ↦ lilEnvRatio (p2Envelope 1) stdNormalProcess 0 t ω) atTop = 0} = 1 :=
  prob_eq_one_of_ae ae_stdNormal_simultaneous_envelope_dichotomy

end StandardNormalWitness

end Papers.arxiv_2602_05259
