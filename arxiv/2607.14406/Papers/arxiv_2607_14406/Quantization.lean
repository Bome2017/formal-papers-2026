module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Fine Integer Quantization and Truncated Gaussian Limits

Fine integer quantization asymptotics for bounded, compactly supported, almost-everywhere
continuous probability densities on $\mathbb{R}$, plus exact mean, variance, and differential
entropy formulas and $L \to \infty$ limits for the symmetric truncated standard Gaussian on
$[-L, L]$, proved under standard Lean axioms.

## Main declarations

- Quantization setup: `quantizeLaw`, `quantizeLaw_def`, `isProbabilityMeasure_quantizeLaw`,
  `isProbabilityMeasure_withDensity_of_density`, `measurable_round`, `abs_round_sub_le`.
- Quantization limits: `abs_integral_quantizeLaw_sub_le`, `quantizeLaw_mean_sub_isBigO`,
  `quantizeLaw_second_moment_sub_isBigO`, `tendsto_quantizeLaw_shannonEntropy_sub_log`.
- Truncated standard Gaussian: `stdTruncatedNormal`, `stdTruncatedNormal_def`,
  `isProbabilityMeasure_stdTruncatedNormal`, `integral_id_stdTruncatedNormal`,
  `variance_id_stdTruncatedNormal`, `tendsto_variance_id_stdTruncatedNormal`,
  `diffEntropy_stdTruncatedNormal`, `tendsto_toReal_diffEntropy_stdTruncatedNormal`,
  `stdTruncatedNormal_density_hypotheses`.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`), Section 6.4 (lines
815--926): `\label[lemma]{lem:quantization}` and
`\eqref{eq:quant-entropy}`--`\eqref{eq:quant-second}` (lines 819--844); truncated standard Gaussian
entropy/variance formulas and limits (lines 863--920).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_14406

/-! ### Fine integer quantization setup and moment asymptotics -/

/-- Pushforward law of `S * Z` under an integer rounding map `roundFn : ℝ → ℤ`. -/
noncomputable def quantizeLaw (μ : Measure ℝ) (roundFn : ℝ → ℤ) (S : ℝ) : Measure ℤ :=
  μ.map (fun z ↦ roundFn (S * z))

/-- Definitional unfolding of `quantizeLaw`. -/
lemma quantizeLaw_def (μ : Measure ℝ) (roundFn : ℝ → ℤ) (S : ℝ) :
    quantizeLaw μ roundFn S = μ.map (fun z ↦ roundFn (S * z)) := rfl

/-- Quantizing a probability measure via a measurable rounding map yields a probability measure. -/
lemma isProbabilityMeasure_quantizeLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {roundFn : ℝ → ℤ} (hround : Measurable roundFn) (S : ℝ) :
    IsProbabilityMeasure (quantizeLaw μ roundFn S) :=
  (Measure.isProbabilityMeasure_map_iff
    (hround.comp (measurable_const_mul S)).aemeasurable).mpr inferInstance

/-- Any nonnegative real function integrating to `1` against Lebesgue measure defines a
probability measure via `volume.withDensity`. -/
lemma isProbabilityMeasure_withDensity_of_density {f : ℝ → ℝ}
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : ∫ x : ℝ, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
      (ae_of_all _ hf_nonneg), hf_int, ENNReal.ofReal_one]

/-- Mathlib's nearest-integer rounding map `_root_.round : ℝ → ℤ` is measurable. -/
lemma measurable_round : Measurable (round : ℝ → ℤ) := by
  rw [show (round : ℝ → ℤ) = fun x : ℝ ↦ ⌊x + 1 / 2⌋ from funext round_eq]
  exact Int.measurable_floor.comp (measurable_id.add_const (1 / 2))

/-- Mathlib's nearest-integer rounding map satisfies `|(round x : ℝ) - x| ≤ 1 / 2`. -/
lemma abs_round_sub_le (x : ℝ) : |(round x : ℝ) - x| ≤ 1 / 2 := by
  simpa [abs_sub_comm] using abs_sub_round x

private lemma integrable_pow_withDensity_of_supp {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : ∫ x : ℝ, f x = 1)
    (hf_supp : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B < |x| → f x = 0) (n : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ n) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  obtain ⟨B, _, hB_supp⟩ := hf_supp
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
    (ae_of_all _ hf_nonneg)]
  refine Integrable.mono' ((integrable_of_integral_eq_one hf_int).const_mul (B ^ n))
    (hf_meas.smul (measurable_id.pow_const n)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg z), abs_pow]
  by_cases hz : |z| ≤ B
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz n) (hf_nonneg z)
  · simp [hB_supp z (not_le.mp hz)]

private lemma integrable_round_mul_of_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable (fun z : ℝ ↦ z) μ) {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) (S : ℝ) :
    Integrable (fun z : ℝ ↦ (roundFn (S * z) : ℝ)) μ := by
  refine Integrable.mono' ((h_int.norm.const_mul |S|).add (integrable_const (1 / 2)))
    (measurable_from_top.comp (hround_meas.comp (measurable_const_mul S))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have htri := abs_add_le ((roundFn (S * z) : ℝ) - S * z) (S * z)
  rw [sub_add_cancel, abs_mul] at htri
  change |(roundFn (S * z) : ℝ)| ≤ |S| * ‖z‖ + 1 / 2
  rw [Real.norm_eq_abs]; linarith [hround_err (S * z)]

/-- Pointwise bound $|\mathbb{E}[Q_S] - S \mathbb{E}[Z]| \le 1/2$ for every scale
$S \in \mathbb{R}$. -/
theorem abs_integral_quantizeLaw_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable (fun z : ℝ ↦ z) μ) {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) (S : ℝ) :
    |(∫ k : ℤ, (k : ℝ) ∂(quantizeLaw μ roundFn S)) - S * (∫ z : ℝ, z ∂μ)| ≤ 1 / 2 := by
  have hround_int := integrable_round_mul_of_integrable h_int hround_meas hround_err S
  have hmap : ∫ k : ℤ, (k : ℝ) ∂(quantizeLaw μ roundFn S) =
      ∫ z : ℝ, (roundFn (S * z) : ℝ) ∂μ :=
    quantizeLaw_def μ roundFn S ▸ integral_map
      (hround_meas.comp (measurable_const_mul S)).aemeasurable
      measurable_from_top.aestronglyMeasurable
  rw [hmap, ← integral_const_mul, ← integral_sub hround_int (h_int.const_mul S)]
  exact (abs_integral_le_integral_abs.trans (integral_mono
    (hround_int.sub (h_int.const_mul S)).abs (integrable_const (1 / 2))
    fun z ↦ hround_err (S * z))).trans_eq (by simp)

/-- First-moment quantization asymptotic: $\mathbb{E}[Q_S] - S \mathbb{E}[Z] = O(1)$ as
$S \to \infty$. -/
theorem quantizeLaw_mean_sub_isBigO {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : ∫ x : ℝ, f x = 1)
    (hf_supp : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B < |x| → f x = 0)
    {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) :
    (fun S : ℝ ↦
      (∫ k : ℤ, (k : ℝ) ∂(quantizeLaw (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        roundFn S)) -
        S * (∫ z : ℝ, z ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)))) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_density hf_nonneg hf_int
  have h_int : Integrable (fun z : ℝ ↦ z) μ := by
    simpa using integrable_pow_withDensity_of_supp hf_meas hf_nonneg hf_int hf_supp 1
  refine isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall fun S ↦ ?_⟩
  simpa [Real.norm_eq_abs] using abs_integral_quantizeLaw_sub_le h_int hround_meas hround_err S

private lemma round_sq_err_bound {S z Δ : ℝ} (hS : 0 ≤ S) (hΔ : |Δ| ≤ 1 / 2) :
    |2 * S * z * Δ + Δ ^ 2| ≤ S * |z| + 1 / 4 := by
  have hterm : |2 * S * z * Δ| ≤ S * |z| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg hS]
    nlinarith [mul_nonneg hS (abs_nonneg z), abs_le.mp hΔ]
  exact (abs_add_le _ _).trans (add_le_add hterm
    (by rw [abs_of_nonneg (sq_nonneg Δ)]; nlinarith [abs_le.mp hΔ]))

/-- Second-moment quantization asymptotic: $\mathbb{E}[Q_S^2] - S^2 \mathbb{E}[Z^2] = O(S)$ as
$S \to \infty$. -/
theorem quantizeLaw_second_moment_sub_isBigO {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : ∫ x : ℝ, f x = 1)
    (hf_supp : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B < |x| → f x = 0)
    {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) :
    (fun S : ℝ ↦
      (∫ k : ℤ, ((k : ℝ) ^ 2) ∂(quantizeLaw (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        roundFn S)) -
        S ^ 2 * (∫ z : ℝ, z ^ 2 ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)))) =O[atTop]
      (fun S : ℝ ↦ S) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_density hf_nonneg hf_int
  have h_int1 : Integrable (fun z : ℝ ↦ z) μ := by
    simpa using integrable_pow_withDensity_of_supp hf_meas hf_nonneg hf_int hf_supp 1
  have h_int2 := integrable_pow_withDensity_of_supp hf_meas hf_nonneg hf_int hf_supp 2
  refine isBigO_iff.mpr ⟨∫ z : ℝ, (|z| + 1 / 4) ∂μ, eventually_atTop.mpr ⟨1, fun S hS ↦ ?_⟩⟩
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hmap : ∫ k : ℤ, ((k : ℝ) ^ 2) ∂(quantizeLaw μ roundFn S) =
      ∫ z : ℝ, (roundFn (S * z) : ℝ) ^ 2 ∂μ :=
    quantizeLaw_def μ roundFn S ▸ integral_map
      (hround_meas.comp (measurable_const_mul S)).aemeasurable
      (measurable_from_top.pow_const 2).aestronglyMeasurable
  let rem : ℝ → ℝ := fun z ↦
    2 * S * z * ((roundFn (S * z) : ℝ) - S * z) + ((roundFn (S * z) : ℝ) - S * z) ^ 2
  have hm1 : Measurable (fun z : ℝ ↦ (roundFn (S * z) : ℝ) - S * z) :=
    (measurable_from_top.comp (hround_meas.comp (measurable_const_mul S))).sub
      (measurable_const_mul S)
  have hrem_int : Integrable rem μ := Integrable.mono'
    ((h_int1.norm.const_mul S).add (integrable_const (1 / 4)))
    (((measurable_const.mul measurable_id).mul hm1).add (hm1.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ round_sq_err_bound hS0 (hround_err (S * z)))
  have hsq_int : Integrable (fun z : ℝ ↦ (roundFn (S * z) : ℝ) ^ 2) μ := by
    rw [show (fun z : ℝ ↦ (roundFn (S * z) : ℝ) ^ 2) = fun z ↦ S ^ 2 * z ^ 2 + rem z from
      funext fun z ↦ by dsimp only [rem]; ring]
    exact (h_int2.const_mul (S ^ 2)).add hrem_int
  rw [hmap, ← integral_const_mul, ← integral_sub hsq_int (h_int2.const_mul (S ^ 2)),
    show (fun z : ℝ ↦ (roundFn (S * z) : ℝ) ^ 2 - S ^ 2 * z ^ 2) = rem from
      funext fun z ↦ by dsimp only [rem]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS0]
  exact (abs_integral_le_integral_abs.trans (integral_mono hrem_int.abs
    ((h_int1.norm.add (integrable_const (1 / 4))).mul_const S) fun z ↦
      (round_sq_err_bound hS0 (hround_err (S * z))).trans (by
        simp only [Pi.add_apply, Real.norm_eq_abs]; linarith [hS]))).trans_eq
    (integral_mul_const S _)

/-! ### Quantized Shannon entropy convergence -/

private noncomputable def quantCell (S : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ioc (((k : ℝ) - 1 / 2) / S) (((k : ℝ) + 1 / 2) / S)

private noncomputable def quantCellIndex (S z : ℝ) : ℤ := ⌈S * z - 1 / 2⌉

private noncomputable def stepDensity (μ : Measure ℝ) (S z : ℝ) : ℝ :=
  S * μ.real (quantCell S (quantCellIndex S z))

private lemma mem_quantCell_iff {S : ℝ} (hS : 0 < S) (k : ℤ) (z : ℝ) :
    z ∈ quantCell S k ↔ quantCellIndex S z = k := by
  rw [quantCell, quantCellIndex, Set.mem_Ioc, Int.ceil_eq_iff, div_lt_iff₀ hS, le_div_iff₀ hS]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma volume_real_quantCell {S : ℝ} (hS : 0 < S) (k : ℤ) :
    volume.real (quantCell S k) = 1 / S := by
  rw [quantCell, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hS.le)]; ring

private lemma volume_quantCell_ne_top (S : ℝ) (k : ℤ) : volume (quantCell S k) ≠ ⊤ := by
  rw [quantCell, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

private lemma measureReal_quantCell_eq {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∫ x : ℝ, f x = 1) (S : ℝ) (k : ℤ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (quantCell S k) =
      ∫ u in quantCell S k, f u := by
  have hqc : MeasurableSet (quantCell S k) := measurableSet_Ioc
  rw [Measure.real, withDensity_apply _ hqc,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int).integrableOn
      (ae_of_all _ hf_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hqc fun u _ ↦ hf_nonneg u)]

private lemma quantCell_preimage_ae_eq {μ : Measure ℝ} (hμ : μ ≪ volume) {roundFn : ℝ → ℤ}
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) {S : ℝ} (hS : 0 < S) (k : ℤ) :
    (fun z : ℝ ↦ roundFn (S * z)) ⁻¹' {k} =ᵐ[μ] quantCell S k := by
  have hae : ∀ᵐ z ∂μ, z ≠ ((k : ℝ) - 1 / 2) / S ∧ z ≠ ((k : ℝ) + 1 / 2) / S := by
    have hset : {z : ℝ | ¬(z ≠ ((k : ℝ) - 1 / 2) / S ∧ z ≠ ((k : ℝ) + 1 / 2) / S)} =
        {((k : ℝ) - 1 / 2) / S, ((k : ℝ) + 1 / 2) / S} := by ext z; simp; tauto
    rw [ae_iff, hset]; exact hμ (Set.Finite.measure_zero (Set.toFinite _) volume)
  filter_upwards [hae] with z ⟨hz1, hz2⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, quantCell, Set.mem_Ioc]
  refine ⟨fun hround ↦ ?_, fun ⟨hzlo, hzhi⟩ ↦ ?_⟩
  · have hle := abs_sub_le_iff.mp (hround_err (S * z)); rw [hround] at hle
    exact ⟨lt_of_le_of_ne ((div_le_iff₀ hS).mpr (by linarith)) (Ne.symm hz1),
      (le_div_iff₀ hS).mpr (by linarith)⟩
  · have hlt2 : S * z < (k : ℝ) + 1 / 2 := lt_of_le_of_ne
      (by rw [mul_comm]; exact (le_div_iff₀ hS).mp hzhi)
      fun heq ↦ hz2 (by rw [← heq, mul_div_cancel_left₀ _ hS.ne'])
    have hlt1 : (k : ℝ) - 1 / 2 < S * z := by rw [mul_comm]; exact (div_lt_iff₀ hS).mp hzlo
    have hle := abs_sub_le_iff.mp (hround_err (S * z))
    have h1 : k - 1 < roundFn (S * z) := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
    have h2 : roundFn (S * z) < k + 1 := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
    omega

private lemma quantCell_real_eq_zero_of_notMem {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∫ x : ℝ, f x = 1) {B : ℝ} (hB_supp : ∀ x : ℝ, B < |x| → f x = 0)
    {S : ℝ} (hS : 0 < S) {k : ℤ} (hk : k ∉ Finset.Icc (-⌈S * B + 1⌉) ⌈S * B + 1⌉) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (quantCell S k) = 0 := by
  rw [measureReal_quantCell_eq hf_nonneg hf_int S k]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u ⟨hu1, hu2⟩ ↦ hB_supp u ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hceil : S * B + 1 ≤ (⌈S * B + 1⌉ : ℝ) := Int.le_ceil _
  rcases hk with hlow | hhigh
  · have hk1 : (k : ℝ) + 1 ≤ -⌈S * B + 1⌉ := by exact_mod_cast Int.lt_iff_add_one_le.mp hlow
    have hle := (le_div_iff₀ hS).mp hu2; exact lt_of_lt_of_le (by nlinarith) (neg_le_abs u)
  · have hk1 : (⌈S * B + 1⌉ : ℝ) + 1 ≤ k := by exact_mod_cast Int.lt_iff_add_one_le.mp hhigh
    have hlt := (div_lt_iff₀ hS).mp hu1; exact lt_of_lt_of_le (by nlinarith) (le_abs_self u)

private lemma integral_negMulLog_stepDensity {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∫ x : ℝ, f x = 1) {B : ℝ} (hB_supp : ∀ x : ℝ, B < |x| → f x = 0)
    {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) {S : ℝ} (hS : 0 < S) :
    ∫ z : ℝ, Real.negMulLog (stepDensity (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S z) =
      (shannonEntropy (quantizeLaw (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        roundFn S)).toReal - Real.log S := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_density hf_nonneg hf_int
  let Q := quantizeLaw μ roundFn S
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_quantizeLaw hround_meas S
  let I : Finset ℤ := Finset.Icc (-⌈S * B + 1⌉) ⌈S * B + 1⌉
  have hp_eq : ∀ k : ℤ, Q.real {k} = μ.real (quantCell S k) := fun k ↦ by
    have hm : Measurable (fun z : ℝ ↦ roundFn (S * z)) := hround_meas.comp (measurable_const_mul S)
    dsimp only [Q]
    rw [quantizeLaw_def, Measure.real, Measure.map_apply hm (measurableSet_singleton k),
      Measure.real]
    exact congrArg ENNReal.toReal (measure_congr
      (quantCell_preimage_ae_eq (withDensity_absolutelyContinuous volume _) hround_err hS k))
  have hzero : ∀ k : ℤ, k ∉ I → Q.real {k} = 0 := fun k hk ↦
    hp_eq k ▸ quantCell_real_eq_zero_of_notMem hf_nonneg hf_int hB_supp hS hk
  have hsum_p : ∑ k ∈ I, Q.real {k} = 1 := by
    have hcompl : Q (I : Set ℤ)ᶜ = 0 := by
      rw [show (I : Set ℤ)ᶜ = ⋃ k : {k : ℤ // k ∉ I}, ({k.1} : Set ℤ) from by ext k; simp]
      exact measure_iUnion_null fun k ↦ (ENNReal.toReal_eq_zero_iff (Q {k.1})).mp
        (hzero k.1 k.2) |>.resolve_right (measure_ne_top Q {k.1})
    have huniv := measure_add_measure_compl (μ := Q) (s := (I : Set ℤ)) (Finset.measurableSet I)
    rw [hcompl, add_zero, measure_univ,
      show (I : Set ℤ) = ⋃ k ∈ I, ({k} : Set ℤ) from by ext k; simp,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun k _ ↦ measurableSet_singleton k)] at huniv
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top Q _), huniv, ENNReal.toReal_one]
  have hH_eq : (shannonEntropy Q).toReal = ∑ k ∈ I, Real.negMulLog (Q.real {k}) := by
    rw [shannonEntropy_def, tsum_eq_sum (s := I) (fun k hk ↦ by simp [hzero k hk])]
    have hnn : ∀ k ∈ I, 0 ≤ Real.negMulLog (Q.real {k}) := fun k _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
  have hpt : (fun z : ℝ ↦ Real.negMulLog (stepDensity μ S z)) =
      fun z : ℝ ↦ ∑ k ∈ I, (quantCell S k).indicator (fun _ ↦ Real.negMulLog (S * Q.real {k})) z :=
    funext fun z ↦ by
      by_cases hz : quantCellIndex S z ∈ I
      · rw [Finset.sum_eq_single (quantCellIndex S z) (fun k _ hne ↦ Set.indicator_of_notMem
          (fun hmem ↦ hne ((mem_quantCell_iff hS k z).mp hmem).symm) _) (fun h ↦ absurd hz h),
          Set.indicator_of_mem ((mem_quantCell_iff hS _ z).mpr rfl), stepDensity, hp_eq _]
      · rw [show stepDensity μ S z = 0 by rw [stepDensity, ← hp_eq, hzero _ hz, mul_zero],
          Real.negMulLog_zero]
        exact (Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
          (fun hmem ↦ hz (((mem_quantCell_iff hS k z).mp hmem).symm ▸ hk)) _).symm
  change ∫ z : ℝ, Real.negMulLog (stepDensity μ S z) = (shannonEntropy Q).toReal - Real.log S
  rw [hpt, integral_finsetSum I fun k _ ↦
    (integrableOn_const (volume_quantCell_ne_top S k)).integrable_indicator measurableSet_Ioc]
  calc
    ∑ k ∈ I, ∫ z : ℝ, (quantCell S k).indicator (fun _ ↦ Real.negMulLog (S * Q.real {k})) z
        = ∑ k ∈ I, (1 / S) * Real.negMulLog (S * Q.real {k}) := Finset.sum_congr rfl fun k _ ↦ by
          have hm : MeasurableSet (quantCell S k) := measurableSet_Ioc
          rw [integral_indicator hm, setIntegral_const, smul_eq_mul, volume_real_quantCell hS k]
    _ = ∑ k ∈ I, (Real.negMulLog (Q.real {k}) - Q.real {k} * Real.log S) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.negMulLog_mul, Real.negMulLog_def]; field_simp [hS.ne']; ring
    _ = (shannonEntropy Q).toReal - Real.log S := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hH_eq, hsum_p, one_mul]

private lemma tendsto_stepDensity_of_continuousAt {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∫ x : ℝ, f x = 1) {z : ℝ} (hcont : ContinuousAt f z) :
    Tendsto (fun S : ℝ ↦ stepDensity (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S z)
      atTop (𝓝 (f z)) := by
  have hf_intbl : Integrable f volume := integrable_of_integral_eq_one hf_int
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨1 / δ + 1, fun S hS ↦ ?_⟩
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hinv_lt : 1 / S < δ := by rw [div_lt_iff₀ hS_pos]; nlinarith [div_mul_cancel₀ (1 : ℝ) hδ.ne']
  let k := quantCellIndex S z
  have hz_mem : z ∈ quantCell S k := (mem_quantCell_iff hS_pos k z).mpr rfl
  have hspan : ((k : ℝ) + 1 / 2) / S - ((k : ℝ) - 1 / 2) / S = 1 / S := by ring
  have hfz_int : IntegrableOn (fun _ : ℝ ↦ f z) (quantCell S k) volume :=
    integrableOn_const (volume_quantCell_ne_top S k)
  have hsub : stepDensity (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S z - f z =
      S * ∫ u in quantCell S k, (f u - f z) := by
    rw [stepDensity, measureReal_quantCell_eq hf_nonneg hf_int S k,
      integral_sub hf_intbl.integrableOn hfz_int, setIntegral_const, smul_eq_mul,
      volume_real_quantCell hS_pos k]
    field_simp [hS_pos.ne']
  have habs : |∫ u in quantCell S k, (f u - f z)| ≤ (1 / S) * (ε / 2) :=
    (abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (g := fun _ : ℝ ↦ ε / 2)
      (hf_intbl.integrableOn.sub hfz_int).abs
      (integrableOn_const (volume_quantCell_ne_top S k)) measurableSet_Ioc fun u hu ↦ by
        rw [quantCell, Set.mem_Ioc] at hu hz_mem
        have hdu : dist u z < δ := by
          rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hinv_lt
        exact (Real.dist_eq (f u) (f z) ▸ hδ_cont hdu).le)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, volume_real_quantCell hS_pos k])
  rw [Real.dist_eq, hsub, abs_mul, abs_of_nonneg hS_pos.le]
  calc
    S * |∫ u in quantCell S k, (f u - f z)| ≤ S * ((1 / S) * (ε / 2)) :=
      mul_le_mul_of_nonneg_left habs hS_pos.le
    _ = ε / 2 := by field_simp [hS_pos.ne']
    _ < ε := half_lt_self hε

private lemma stepDensity_bounds_and_support {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∫ x : ℝ, f x = 1) {M B : ℝ} (hM : ∀ x : ℝ, f x ≤ M)
    (hB_supp : ∀ x : ℝ, B < |x| → f x = 0) {S : ℝ} (hS : 1 ≤ S) (z : ℝ) :
    let d := stepDensity (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S z
    0 ≤ d ∧ d ≤ M ∧ (B + 1 < |z| → d = 0) := by
  have hS_pos : 0 < S := zero_lt_one.trans_le hS
  let k := quantCellIndex S z
  have hd_eq : stepDensity (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S z =
      S * ∫ u in quantCell S k, f u := by
    rw [stepDensity, measureReal_quantCell_eq hf_nonneg hf_int S k]
  refine ⟨hd_eq ▸ mul_nonneg hS_pos.le (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hf_nonneg u),
    hd_eq ▸ ?_, fun hz ↦ hd_eq ▸ ?_⟩
  · have hmono := setIntegral_mono_on (integrable_of_integral_eq_one hf_int).integrableOn
      (integrableOn_const (volume_quantCell_ne_top S k)) measurableSet_Ioc fun u _ ↦ hM u
    rw [setIntegral_const, smul_eq_mul, volume_real_quantCell hS_pos k] at hmono
    simpa [mul_assoc, hS_pos.ne'] using mul_le_mul_of_nonneg_left hmono hS_pos.le
  · have hz_mem : z ∈ quantCell S k := (mem_quantCell_iff hS_pos k z).mpr rfl
    have hspan : ((k : ℝ) + 1 / 2) / S - ((k : ℝ) - 1 / 2) / S = 1 / S := by ring
    rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      rw [quantCell, Set.mem_Ioc] at hu hz_mem
      have hdiff : |u - z| ≤ 1 :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (div_le_one_of_le₀ hS hS_pos.le)
      have htri := abs_add_le u (z - u)
      rw [add_sub_cancel, abs_sub_comm z u] at htri; exact hB_supp u (by linarith), mul_zero]

private lemma abs_negMulLog_le_indicator {B M C₀ : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → t ≤ M → |Real.negMulLog t| ≤ C₀)
    {g : ℝ → ℝ} (hpt : ∀ z : ℝ, 0 ≤ g z ∧ g z ≤ M ∧ (B + 1 < |z| → g z = 0)) (z : ℝ) :
    ‖Real.negMulLog (g z)‖ ≤ (Set.Icc (-(B + 1)) (B + 1)).indicator (fun _ ↦ C₀) z := by
  obtain ⟨h0, hM, hsupp⟩ := hpt z
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ Set.Icc (-(B + 1)) (B + 1)
  · rw [Set.indicator_of_mem hz]; exact hC _ h0 hM
  · rw [Set.indicator_of_notMem hz, Set.mem_Icc, not_and_or, not_le, not_le] at *
    have hgt : B + 1 < |z| := hz.elim (fun h ↦ (by linarith : B + 1 < -z).trans_le (neg_le_abs z))
      (fun h ↦ h.trans_le (le_abs_self z))
    rw [hsupp hgt, Real.negMulLog_zero, abs_zero]

/-- Quantized Shannon-entropy asymptotic: $H(Q_S) - \log S \to h(Z)$ as $S \to \infty$. -/
theorem tendsto_quantizeLaw_shannonEntropy_sub_log {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : ∫ x : ℝ, f x = 1)
    (hf_bdd : ∃ M : ℝ, ∀ x : ℝ, f x ≤ M)
    (hf_supp : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B < |x| → f x = 0)
    (hf_ae_cont : ∀ᵐ x ∂volume, ContinuousAt f x)
    {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) :
    Tendsto (fun S : ℝ ↦
      (shannonEntropy (quantizeLaw (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        roundFn S)).toReal - Real.log S)
      atTop (𝓝 (diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  obtain ⟨M, hM⟩ := hf_bdd; obtain ⟨B, _, hB_supp⟩ := hf_supp
  obtain ⟨C, hC⟩ := (isCompact_Icc.image Real.continuous_negMulLog.abs).bddAbove
  let C₀ : ℝ := max C 0
  let bound : ℝ → ℝ := (Set.Icc (-(B + 1)) (B + 1)).indicator (fun _ ↦ C₀)
  have hC_bound : ∀ t : ℝ, 0 ≤ t → t ≤ M → |Real.negMulLog t| ≤ C₀ := fun t ht0 htM ↦
    (hC ⟨t, ⟨ht0, htM⟩, rfl⟩).trans (le_max_left C 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hstep_meas : ∀ S : ℝ,
      AEStronglyMeasurable (fun z : ℝ ↦ Real.negMulLog (stepDensity μ S z)) volume := fun S ↦
    (Real.continuous_negMulLog.measurable.comp ((measurable_from_top
      (f := fun k : ℤ ↦ S * μ.real (quantCell S k))).comp
      (Int.measurable_ceil.comp
        ((measurable_const_mul S).sub_const (1 / 2))))).aestronglyMeasurable
  have hdom_bound : ∀ᶠ S : ℝ in atTop, ∀ᵐ z ∂volume,
      ‖Real.negMulLog (stepDensity μ S z)‖ ≤ bound z := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
    exact ae_of_all _ fun z ↦ abs_negMulLog_le_indicator hC_bound
      (fun w ↦ stepDensity_bounds_and_support hf_nonneg hf_int hM hB_supp hS w) z
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun S : ℝ ↦ Real.negMulLog (stepDensity μ S z)) atTop
        (𝓝 (Real.negMulLog (f z))) :=
    hf_ae_cont.mono fun _ hz ↦ (Real.continuous_negMulLog.continuousAt.tendsto).comp
      (tendsto_stepDensity_of_continuousAt hf_nonneg hf_int hz)
  have h_tend_int := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hstep_meas) hdom_bound hbound_int hlim
  have hdiff_eq : (diffEntropy μ).toReal = ∫ z : ℝ, Real.negMulLog (f z) := by
    have hae_rn : (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal *
        Real.log (μ.rnDeriv volume x).toReal) =ᵐ[volume] fun x ↦ -Real.negMulLog (f x) :=
      (Measure.rnDeriv_withDensity volume hf_meas.ennreal_ofReal).mono fun x hx ↦ by
        change (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal =
          -Real.negMulLog (f x)
        rw [hx, ENNReal.toReal_ofReal (hf_nonneg x), Real.negMulLog_def]; ring
    have hf_nml_int : Integrable (fun x : ℝ ↦ Real.negMulLog (f x)) volume :=
      Integrable.mono' hbound_int
        (Real.continuous_negMulLog.measurable.comp hf_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ abs_negMulLog_le_indicator hC_bound
          (fun w ↦ ⟨hf_nonneg w, hM w, fun hw ↦ hB_supp w (by linarith)⟩) x)
    have hdiff := relDiffEntropy_of_integrable (withDensity_absolutelyContinuous volume _)
      (hf_nml_int.neg.congr hae_rn.symm)
    rw [← diffEntropy_def, integral_congr_ae hae_rn, integral_neg, neg_neg] at hdiff
    rw [hdiff, EReal.toReal_coe]
  rw [hdiff_eq]
  refine h_tend_int.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  exact integral_negMulLog_stepDensity hf_nonneg hf_int hB_supp hround_meas hround_err hS

/-! ### Truncated standard Gaussian mean, variance, entropy, and limits -/

/-- Standard normal distribution $\mathcal{N}(0, 1)$ conditioned on the symmetric interval
$[-L, L]$. -/
noncomputable def stdTruncatedNormal (L : ℝ) : Measure ℝ :=
  truncatedNormalMeasure 0 1 (Set.Icc (-L) L)

/-- Definitional unfolding of `stdTruncatedNormal`. -/
lemma stdTruncatedNormal_def (L : ℝ) :
    stdTruncatedNormal L = truncatedNormalMeasure 0 1 (Set.Icc (-L) L) := rfl

/-- For any $L > 0$, `stdTruncatedNormal L` is a probability measure. -/
lemma isProbabilityMeasure_stdTruncatedNormal {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (stdTruncatedNormal L) := by
  rw [stdTruncatedNormal_def]
  refine isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
    (EReal.coe_lt_coe_iff.mpr (by linarith : -L < L)) ?_
  rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self

private lemma stdTruncatedNormal_eq_withDensity (L : ℝ) :
    stdTruncatedNormal L =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (truncatedNormalPDFReal 0 1 (Set.Icc (-L) L) x)) := by
  rw [stdTruncatedNormal_def, truncatedNormalMeasure_eq_withDensity 0 one_ne_zero measurableSet_Icc]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ truncatedNormalPDF_eq_ofReal 0 1 _ x)

/-- By symmetry, the mean of `stdTruncatedNormal L` is zero for every $L > 0$. -/
theorem integral_id_stdTruncatedNormal {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, x ∂(stdTruncatedNormal L) = 0 := by
  rw [stdTruncatedNormal_def,
    integral_id_truncatedNormalMeasure_eq_cdf_zero_one one_ne_zero (by linarith : -L < L)
      Ioo_subset_Icc_self subset_rfl]
  simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, gaussianPDFReal_zero_neg, sub_self,
    mul_zero, zero_div, add_zero]

/-- Exact variance of the symmetric truncated standard normal law on $[-L, L]$ for $L > 0$:
$\tau_L^2 = 1 - \frac{2 L \varphi(L)}{2 \Phi(L) - 1}$. -/
theorem variance_id_stdTruncatedNormal {L : ℝ} (hL : 0 < L) :
    variance id (stdTruncatedNormal L) =
      1 - 2 * L * gaussianPDFReal 0 1 L / (2 * cdf (gaussianReal 0 1) L - 1) := by
  rw [stdTruncatedNormal_def,
    variance_id_truncatedNormalMeasure_eq_cdf_zero_one one_ne_zero (by linarith : -L < L)
      Ioo_subset_Icc_self subset_rfl]
  simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, gaussianPDFReal_zero_neg, sub_self,
    zero_div, zero_pow two_ne_zero, one_mul, cdf_gaussianReal_zero_one_neg]
  ring

private lemma tendsto_two_mul_cdf_sub_one :
    Tendsto (fun L : ℝ ↦ 2 * cdf (gaussianReal 0 1) L - 1) atTop (𝓝 1) := by
  simpa only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using
    ((tendsto_cdf_atTop (gaussianReal 0 1)).const_mul (2 : ℝ)).sub_const (1 : ℝ)

/-- As $L \to \infty$, the variance of `stdTruncatedNormal L` converges to $1$. -/
theorem tendsto_variance_id_stdTruncatedNormal :
    Tendsto (fun L : ℝ ↦ variance id (stdTruncatedNormal L)) atTop (𝓝 1) := by
  have hnum : Tendsto (fun L : ℝ ↦ 2 * L * gaussianPDFReal 0 1 L) atTop (𝓝 0) := by
    have hmul := (tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact).const_mul (2 : ℝ)
    rw [mul_zero] at hmul; exact hmul.congr fun L ↦ by ring
  have hlim : Tendsto (fun L : ℝ ↦
      1 - 2 * L * gaussianPDFReal 0 1 L / (2 * cdf (gaussianReal 0 1) L - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hnum.div tendsto_two_mul_cdf_sub_one one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (variance_id_stdTruncatedNormal hL).symm

private lemma integral_truncatedNormalPDFReal_std {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, truncatedNormalPDFReal 0 1 (Set.Icc (-L) L) x = 1 := by
  have _ := isProbabilityMeasure_stdTruncatedNormal hL
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(stdTruncatedNormal L) = 1 := by simp
  rw [stdTruncatedNormal_eq_withDensity L, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_truncatedNormalPDFReal 0 1 (measurableSet_Icc (a := -L) (b := L))).aemeasurable
    (ae_of_all _ (truncatedNormalPDFReal_nonneg 0 1 _))] at h1
  simpa using h1

/-- Exact differential entropy of `stdTruncatedNormal L` for $L > 0$:
$h_L = \log(2\Phi(L) - 1) + \frac{1}{2}\log(2\pi) + \frac{1}{2}\mathrm{Var}(Z_L)$. -/
theorem diffEntropy_stdTruncatedNormal {L : ℝ} (hL : 0 < L) :
    diffEntropy (stdTruncatedNormal L) =
      ((Real.log (2 * cdf (gaussianReal 0 1) L - 1) + Real.log (2 * Real.pi) / 2 +
        variance id (stdTruncatedNormal L) / 2 : ℝ) : EReal) := by
  have _ := isProbabilityMeasure_stdTruncatedNormal hL
  let fL : ℝ → ℝ := truncatedNormalPDFReal 0 1 (Set.Icc (-L) L)
  let Z : ℝ := (gaussianReal 0 1).real (Set.Icc (-L) L)
  have hZ_eq : Z = 2 * cdf (gaussianReal 0 1) L - 1 := by
    dsimp only [Z]
    rw [measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith : -L ≤ L)
      Ioo_subset_Icc_self subset_rfl]
    simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, cdf_gaussianReal_zero_one_neg]
    ring
  have hZ_pos : 0 < Z :=
    measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.mpr (by linarith : -L < L))
      (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
  have hfL_meas : Measurable fL :=
    measurable_truncatedNormalPDFReal 0 1 (measurableSet_Icc (a := -L) (b := L))
  have hfL_nn : ∀ x : ℝ, 0 ≤ fL x := truncatedNormalPDFReal_nonneg 0 1 (Set.Icc (-L) L)
  have hfL_int : Integrable fL volume :=
    integrable_of_integral_eq_one (integral_truncatedNormalPDFReal_std hL)
  have hfL_sq_int : Integrable (fun x : ℝ ↦ fL x * x ^ 2) volume := by
    refine Integrable.mono' (hfL_int.const_mul (L ^ 2))
      (hfL_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfL_nn x), abs_of_nonneg (sq_nonneg x)]
    by_cases hx : x ∈ Set.Icc (-L) L
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (sq_le_sq' hx.1 hx.2) (hfL_nn x)
    · simp [fL, truncatedNormalPDFReal_of_notMem hx]
  have hvar_eq : ∫ x : ℝ, fL x * x ^ 2 = variance id (stdTruncatedNormal L) := by
    have h2 : MemLp id 2 (stdTruncatedNormal L) := by
      rw [stdTruncatedNormal_def]; exact memLp_id_truncatedNormalMeasure 0 1 (Set.Icc (-L) L) 2
    have hvar := variance_eq_sub h2
    simp only [id_eq, Pi.pow_apply, integral_id_stdTruncatedNormal hL, zero_pow two_ne_zero,
      sub_zero] at hvar
    rw [hvar, stdTruncatedNormal_eq_withDensity L,
      TauCeti.Probability.integral_withDensity_ofReal hfL_meas.aemeasurable (ae_of_all _ hfL_nn)]
    simp [smul_eq_mul, fL]
  have hid : ∀ x : ℝ, -(fL x * Real.log (fL x)) =
      (Real.log Z + Real.log (2 * Real.pi) / 2) * fL x + (1 / 2) * (fL x * x ^ 2) := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-L) L
    · have hf_val : fL x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) / Z := by
        dsimp only [fL, Z]; rw [truncatedNormalPDFReal_of_mem hx, gaussianPDFReal_zero_one]
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hexp_pos : 0 < Real.exp (-(x ^ 2 / 2)) := Real.exp_pos _
      rw [hf_val, Real.log_div (mul_pos (inv_pos.mpr hsqrt_pos) hexp_pos).ne' hZ_pos.ne',
        Real.log_mul (inv_pos.mpr hsqrt_pos).ne' hexp_pos.ne', Real.log_inv,
        Real.log_sqrt (by positivity), Real.log_exp]; ring
    · rw [show fL x = 0 from truncatedNormalPDFReal_of_notMem hx]; ring
  have hneg_int : Integrable (fun x : ℝ ↦ fL x * Real.log (fL x)) volume := by
    rw [show (fun x : ℝ ↦ fL x * Real.log (fL x)) = fun x ↦
        -((Real.log Z + Real.log (2 * Real.pi) / 2) * fL x + (1 / 2) * (fL x * x ^ 2)) from
      funext fun x ↦ by linarith [hid x]]
    exact ((hfL_int.const_mul _).add (hfL_sq_int.const_mul _)).neg
  have hae_log : (fun x : ℝ ↦ ((stdTruncatedNormal L).rnDeriv volume x).toReal *
      Real.log ((stdTruncatedNormal L).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x : ℝ ↦ fL x * Real.log (fL x) :=
    (stdTruncatedNormal_def L ▸ rnDeriv_truncatedNormalMeasure 0 measurableSet_Icc).mono fun x hx ↦
      by
        change ((stdTruncatedNormal L).rnDeriv volume x).toReal *
          Real.log ((stdTruncatedNormal L).rnDeriv volume x).toReal = fL x * Real.log (fL x)
        rw [hx, toReal_truncatedNormalPDF]
  have hdiff := relDiffEntropy_of_integrable
    (stdTruncatedNormal_eq_withDensity L ▸ withDensity_absolutelyContinuous volume _)
    (hneg_int.congr hae_log.symm)
  rw [← diffEntropy_def, integral_congr_ae hae_log] at hdiff
  have hint_neg : -(∫ x : ℝ, fL x * Real.log (fL x)) =
      Real.log Z + Real.log (2 * Real.pi) / 2 + variance id (stdTruncatedNormal L) / 2 := by
    rw [← integral_neg]; simp_rw [hid]
    rw [integral_add (hfL_int.const_mul _) (hfL_sq_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_truncatedNormalPDFReal_std hL, hvar_eq]; ring
  rw [hdiff, hint_neg, hZ_eq]

/-- As $L \to \infty$, the differential entropy of `stdTruncatedNormal L` converges to
$\frac{1}{2}\log(2\pi e)$. -/
theorem tendsto_toReal_diffEntropy_stdTruncatedNormal :
    Tendsto (fun L : ℝ ↦ (diffEntropy (stdTruncatedNormal L)).toReal)
      atTop (𝓝 (Real.log (2 * Real.pi * Real.exp 1) / 2)) := by
  have hlog_cdf : Tendsto (fun L : ℝ ↦ Real.log (2 * cdf (gaussianReal 0 1) L - 1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_two_mul_cdf_sub_one
  have hsum := (hlog_cdf.add_const (Real.log (2 * Real.pi) / 2)).add
    (tendsto_variance_id_stdTruncatedNormal.div_const 2)
  rw [show 0 + Real.log (2 * Real.pi) / 2 + 1 / 2 =
      Real.log (2 * Real.pi * Real.exp 1) / 2 by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [diffEntropy_stdTruncatedNormal hL, EReal.toReal_coe]

/-- For every $L > 0$, the truncated standard Gaussian density satisfies all hypotheses required
by fine integer quantization. -/
theorem stdTruncatedNormal_density_hypotheses {L : ℝ} (hL : 0 < L) :
    let f : ℝ → ℝ := truncatedNormalPDFReal 0 1 (Set.Icc (-L) L)
    Measurable f ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      (∫ x : ℝ, f x = 1) ∧
      (∃ M : ℝ, ∀ x : ℝ, f x ≤ M) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B < |x| → f x = 0) ∧
      (∀ᵐ x ∂volume, ContinuousAt f x) ∧
      stdTruncatedNormal L = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  have hZ_pos : 0 < (gaussianReal 0 1).real (Set.Icc (-L) L) :=
    measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.mpr (by linarith : -L < L))
      (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
  refine ⟨measurable_truncatedNormalPDFReal 0 1 measurableSet_Icc,
    truncatedNormalPDFReal_nonneg 0 1 (Set.Icc (-L) L),
    integral_truncatedNormalPDFReal_std hL, ?_, ?_, ?_, stdTruncatedNormal_eq_withDensity L⟩
  · refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ / (gaussianReal 0 1).real (Set.Icc (-L) L), fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc (-L) L
    · rw [truncatedNormalPDFReal_of_mem hx, gaussianPDFReal_zero_one]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x]))) hZ_pos.le
    · rw [truncatedNormalPDFReal_of_notMem hx]
      exact div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hZ_pos.le
  · exact ⟨L, hL, fun x hx ↦ truncatedNormalPDFReal_of_notMem fun hmem ↦
      by linarith [abs_le.mpr ⟨hmem.1, hmem.2⟩]⟩
  · have hae : ∀ᵐ x ∂volume, x ≠ -L ∧ x ≠ L := by
      have hset : {x : ℝ | ¬(x ≠ -L ∧ x ≠ L)} = {-L, L} := by ext x; simp; tauto
      rw [ae_iff, hset]; exact Set.Finite.measure_zero (Set.toFinite _) volume
    filter_upwards [hae] with x ⟨hx1, hx2⟩
    have hcont_g : Continuous fun y : ℝ ↦
        gaussianPDFReal 0 1 y / (gaussianReal 0 1).real (Set.Icc (-L) L) := by
      simp_rw [gaussianPDFReal_zero_one]; fun_prop
    by_cases hmem : x ∈ Set.Ioo (-L) L
    · exact hcont_g.continuousAt.congr (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem)
        fun y hy ↦ (truncatedNormalPDFReal_of_mem (Ioo_subset_Icc_self hy)).symm)
    · have hx_not : x ∉ Set.Icc (-L) L :=
        fun hc ↦ hmem ⟨lt_of_le_of_ne hc.1 (Ne.symm hx1), lt_of_le_of_ne hc.2 hx2⟩
      exact continuousAt_const.congr
        (Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx_not) fun y hy ↦
          (truncatedNormalPDFReal_of_notMem hy).symm)

end Papers.arxiv_2607_14406
