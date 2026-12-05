module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Deng, Kenneth W. Shum, "From Lecture
   Notes to Lean: Formalizing a Textbook on Probability Theory", arXiv:2607.27298,
   https://arxiv.org/abs/2607.27298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Analysis.PSeries
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Variance of a Discrete Probability Distribution and Totalization Discipline

Formalizes Section 3.2 of `main.tex` (`main.tex:271-303`,
`arXiv:2607.27298`):

* The explicit finite-mean witness `IsDiscretePmfMean p X m` certifies both integrability of `X`
  under `p.toMeasure` and `∫ i, X i ∂p.toMeasure = m` (`main.tex:295-296`).
* Combined with explicit integrability of the centered square `(X i - m)^2`, applying
  `PMF.integral_eq_tsum` and rewriting scalar multiplication recovers the textbook discrete
  variance formula `Var(X) = E[(X - m)^2] = ∑' i, (X i - m)^2 * p_i` (`main.tex:277-279`,
  `main.tex:296-299`).
* Without the integrability guard, Lean's totalized Bochner integral and real-valued `variance`
  return the fallback value `0` even when `evariance = ⊤` (`main.tex:283-294`), demonstrated
  explicitly on the discrete power-law PMF `p(n) ∝ (n + 1)^{-3}` having finite mean and infinite
  second moment.

## Main definitions

* `Papers.arxiv_2607_27298.IsDiscretePmfMean`: explicit witness that `m : ℝ` is the finite
  mean of `X : ι → ℝ` under `p : PMF ι`.

## Main results

* `Papers.arxiv_2607_27298.integrable_pmf_iff_summable`: integrability under `p.toMeasure` is
  equivalent to absolute summability `Summable (fun i ↦ |f i| * (p i).toReal)`.
* `Papers.arxiv_2607_27298.isDiscretePmfMean_iff_summable`: summability characterization of
  `IsDiscretePmfMean`.
* `Papers.arxiv_2607_27298.integral_sq_sub_mean_pmf_eq_tsum`: recovers the textbook sum via
  `PMF.integral_eq_tsum`.
* `Papers.arxiv_2607_27298.variance_pmf_eq_tsum`: discrete variance identity for general
  `p : PMF ι` and `X : ι → ℝ`.
* `Papers.arxiv_2607_27298.variance_pmf_nat_eq_tsum` and
  `Papers.arxiv_2607_27298.variance_pmf_int_eq_tsum`: integer- and natural-valued
  specializations `Var(X) = ∑' i, (i - m)^2 * p_i`.
* `Papers.arxiv_2607_27298.exists_pmf_finite_mean_infinite_variance_fallback_zero`:
  totalization-pitfall example with finite mean, infinite extended variance, and fallback real
  variance `0`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2607_27298

section GeneralDiscretePMF

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Explicit finite-mean witness for a discrete random variable `X : ι → ℝ` with probability
mass function `p : PMF ι`: certifies that `X` is integrable under `p.toMeasure` (preventing
totalized fallback values) and that its expectation equals `m` (`main.tex:295-296`). -/
def IsDiscretePmfMean (p : PMF ι) (X : ι → ℝ) (m : ℝ) : Prop :=
  Integrable X p.toMeasure ∧ ∫ i, X i ∂p.toMeasure = m

private theorem measurable_indicator_support (p : PMF ι) (f : ι → ℝ) :
    Measurable (p.support.indicator f) := by
  intro s _
  have hsupp : MeasurableSet p.support := p.support_countable.measurableSet
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : p.support.indicator f ⁻¹' s = p.supportᶜ ∪ (p.support ∩ f ⁻¹' s) := by
      ext i
      by_cases hi : i ∈ p.support
      · simp [hi]
      · simp [hi, h0]
    rw [hpre]
    exact hsupp.compl.union (p.support_countable.mono inter_subset_left).measurableSet
  · have hpre : p.support.indicator f ⁻¹' s = p.support ∩ f ⁻¹' s := by
      ext i
      by_cases hi : i ∈ p.support
      · simp [hi]
      · simp [hi, h0]
    rw [hpre]
    exact (p.support_countable.mono inter_subset_left).measurableSet

/-- Every real-valued function on a measurable space with measurable singletons is a.e. strongly
measurable with respect to any `PMF.toMeasure`, because the support of a `PMF` is countable. -/
theorem aestronglyMeasurable_of_pmf (p : PMF ι) (f : ι → ℝ) :
    AEStronglyMeasurable f p.toMeasure := by
  refine ⟨p.support.indicator f, (measurable_indicator_support p f).stronglyMeasurable, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {i | ¬ f i = p.support.indicator f i} ⊆ p.supportᶜ := by
    intro i hi hmem
    exact hi (by simp [Set.indicator_of_mem hmem])
  have hcompl : p.toMeasure p.supportᶜ = 0 := by
    rw [p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl]
    exact disjoint_compl_right
  exact measure_mono_null hsub hcompl

/-- Under `p.toMeasure`, integrability of `f : ι → ℝ` is equivalent to summability of
`i ↦ |f i| * (p i).toReal`. -/
theorem integrable_pmf_iff_summable (p : PMF ι) (f : ι → ℝ) :
    Integrable f p.toMeasure ↔ Summable (fun i ↦ |f i| * (p i).toReal) := by
  have hae : AEStronglyMeasurable f p.toMeasure := aestronglyMeasurable_of_pmf p f
  have hg_meas : Measurable (fun i ↦ ‖p.support.indicator f i‖ₑ) :=
    (measurable_indicator_support p f).eNorm
  have hlint : ∫⁻ i, ‖f i‖ₑ ∂p.toMeasure = ∑' i, ENNReal.ofReal (|f i| * (p i).toReal) := by
    have hcongr : (fun i ↦ ‖f i‖ₑ) =ᵐ[p.toMeasure] (fun i ↦ ‖p.support.indicator f i‖ₑ) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {i | ¬ ‖f i‖ₑ = ‖p.support.indicator f i‖ₑ} ⊆ p.supportᶜ := by
        intro i hi hmem
        exact hi (by simp [Set.indicator_of_mem hmem])
      have hcompl : p.toMeasure p.supportᶜ = 0 := by
        rw [p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl]
        exact disjoint_compl_right
      exact measure_mono_null hsub hcompl
    rw [lintegral_congr_ae hcongr, PMF.lintegral_toMeasure p hg_meas]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ p.support
    · rw [Set.indicator_of_mem hi, Real.eNorm_eq_ofReal_abs]
      conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top i)]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
    · have hpi : p i = 0 := (p.apply_eq_zero_iff i).mpr hi
      simp [hpi]
  constructor
  · intro hf
    have hfin : (∑' i, ENNReal.ofReal (|f i| * (p i).toReal)) ≠ ⊤ := by
      rw [← hlint]
      exact hf.hasFiniteIntegral.ne
    exact ENNReal.summable_toReal hfin |>.congr fun i ↦
      ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  · intro hsum
    refine ⟨hae, ?_⟩
    rw [HasFiniteIntegral, hlint, lt_top_iff_ne_top]
    have hne : (∑' i, ENNReal.ofReal (|f i| * (p i).toReal)) =
        ENNReal.ofReal (∑' i, |f i| * (p i).toReal) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
        hsum).symm
    rw [hne]
    exact ENNReal.ofReal_ne_top

/-- Summability characterization of `IsDiscretePmfMean`. -/
theorem isDiscretePmfMean_iff_summable (p : PMF ι) (X : ι → ℝ) (m : ℝ) :
    IsDiscretePmfMean p X m ↔
      Summable (fun i ↦ |X i| * (p i).toReal) ∧ ∑' i, X i * (p i).toReal = m := by
  constructor
  · rintro ⟨hint, hmean⟩
    refine ⟨(integrable_pmf_iff_summable p X).mp hint, ?_⟩
    rw [← hmean, PMF.integral_eq_tsum p X hint]
    refine tsum_congr fun i ↦ ?_
    rw [smul_eq_mul, mul_comm]
  · rintro ⟨hsum, hmean⟩
    have hint : Integrable X p.toMeasure := (integrable_pmf_iff_summable p X).mpr hsum
    refine ⟨hint, ?_⟩
    rw [PMF.integral_eq_tsum p X hint, ← hmean]
    refine tsum_congr fun i ↦ ?_
    rw [smul_eq_mul, mul_comm]

/-- Centered second-moment integral under a discrete PMF expressed as the textbook series via
`PMF.integral_eq_tsum` and scalar-multiplication rewriting (`main.tex:297-299`). -/
theorem integral_sq_sub_mean_pmf_eq_tsum (p : PMF ι) (X : ι → ℝ) (m : ℝ)
    (hsq : Integrable (fun i ↦ (X i - m) ^ 2) p.toMeasure) :
    ∫ i, (X i - m) ^ 2 ∂p.toMeasure = ∑' i, (X i - m) ^ 2 * (p i).toReal := by
  rw [PMF.integral_eq_tsum p (fun i ↦ (X i - m) ^ 2) hsq]
  refine tsum_congr fun i ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- **Discrete variance formula (general index type)**: given an explicit finite-mean witness
`IsDiscretePmfMean p X m` and integrability of `(X - m)^2`, Mathlib's `variance` equals both
`E[(X - m)^2]` and the textbook sum `∑' i, (X i - m)^2 * (p i).toReal` (`main.tex:273-302`). -/
theorem variance_pmf_eq_tsum (p : PMF ι) (X : ι → ℝ) (m : ℝ)
    (hm : IsDiscretePmfMean p X m)
    (hsq : Integrable (fun i ↦ (X i - m) ^ 2) p.toMeasure) :
    Var[X; p.toMeasure] = ∑' i, (X i - m) ^ 2 * (p i).toReal := by
  rw [ProbabilityTheory.variance_eq_integral (aestronglyMeasurable_of_pmf p X).aemeasurable,
    hm.2, integral_sq_sub_mean_pmf_eq_tsum p X m hsq]

/-- Under `IsDiscretePmfMean p X m` and integrability of `(X - m)^2`, the extended variance
`evariance` is finite and equals `ENNReal.ofReal` of the textbook variance series (confirming
that `variance_pmf_eq_tsum` is not a totalized fallback value). -/
theorem evariance_pmf_eq_ofReal_tsum (p : PMF ι) (X : ι → ℝ) (m : ℝ)
    (hm : IsDiscretePmfMean p X m)
    (hsq : Integrable (fun i ↦ (X i - m) ^ 2) p.toMeasure) :
    eVar[X; p.toMeasure] = ENNReal.ofReal (∑' i, (X i - m) ^ 2 * (p i).toReal) := by
  rw [ProbabilityTheory.evariance_eq_lintegral_ofReal, hm.2,
    ← integral_sq_sub_mean_pmf_eq_tsum p X m hsq,
    ← ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- **Discrete variance formula on `ℕ`**: `Var(X) = ∑' i : ℕ, (i - m)^2 * p_i`
(`main.tex:277-279`). -/
theorem variance_pmf_nat_eq_tsum (p : PMF ℕ) (m : ℝ)
    (hm : IsDiscretePmfMean p (fun i : ℕ ↦ (i : ℝ)) m)
    (hsq : Integrable (fun i : ℕ ↦ ((i : ℝ) - m) ^ 2) p.toMeasure) :
    Var[fun i : ℕ ↦ (i : ℝ); p.toMeasure] = ∑' i : ℕ, ((i : ℝ) - m) ^ 2 * (p i).toReal :=
  variance_pmf_eq_tsum p (fun i : ℕ ↦ (i : ℝ)) m hm hsq

/-- **Discrete variance formula on `ℤ`**: `Var(X) = ∑' i : ℤ, (i - m)^2 * p_i`
(`main.tex:277-279`). -/
theorem variance_pmf_int_eq_tsum (p : PMF ℤ) (m : ℝ)
    (hm : IsDiscretePmfMean p (fun i : ℤ ↦ (i : ℝ)) m)
    (hsq : Integrable (fun i : ℤ ↦ ((i : ℝ) - m) ^ 2) p.toMeasure) :
    Var[fun i : ℤ ↦ (i : ℝ); p.toMeasure] = ∑' i : ℤ, ((i : ℝ) - m) ^ 2 * (p i).toReal :=
  variance_pmf_eq_tsum p (fun i : ℤ ↦ (i : ℝ)) m hm hsq

end GeneralDiscretePMF

section ExamplesAndTotalizationPitfall

/-- Positive non-degenerate witness: a fair Bernoulli(1/2) PMF on `ℕ` supported on `{0, 1}`
satisfies `IsDiscretePmfMean` with `m = 1/2`, has integrable centered square, and achieves
variance `1/4`. -/
theorem bernoulli_half_nat_mean_and_variance :
    ∃ p : PMF ℕ,
      IsDiscretePmfMean p (fun i : ℕ ↦ (i : ℝ)) (1 / 2) ∧
      Integrable (fun i : ℕ ↦ ((i : ℝ) - 1 / 2) ^ 2) p.toMeasure ∧
      Var[fun i : ℕ ↦ (i : ℝ); p.toMeasure] = 1 / 4 := by
  let f : ℕ → ℝ≥0∞ := fun n ↦ if n = 0 ∨ n = 1 then (2 : ℝ≥0∞)⁻¹ else 0
  have hf_sum : HasSum f 1 := by
    have hfin : ∑ n ∈ ({0, 1} : Finset ℕ), f n = 1 := by
      simp only [f, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [true_or, or_true, ↓reduceIte]
      exact ENNReal.inv_two_add_inv_two
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [f, hn.1, hn.2]
  let p : PMF ℕ := ⟨f, hf_sum⟩
  have hp_val : ∀ n : ℕ, (p n).toReal = if n = 0 ∨ n = 1 then (1 : ℝ) / 2 else 0 := fun n ↦ by
    change (f n).toReal = _
    dsimp only [f]
    split_ifs <;> simp
  have hmean_sum : Summable (fun i : ℕ ↦ |(i : ℝ)| * (p i).toReal) := by
    refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hp_val, hn.1, hn.2]
  have hmean_val : ∑' i : ℕ, (i : ℝ) * (p i).toReal = 1 / 2 := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hp_val]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hp_val, hn.1, hn.2]
  have hm : IsDiscretePmfMean p (fun i : ℕ ↦ (i : ℝ)) (1 / 2) :=
    (isDiscretePmfMean_iff_summable p (fun i : ℕ ↦ (i : ℝ)) (1 / 2)).mpr ⟨hmean_sum, hmean_val⟩
  have hsq_sum : Summable (fun i : ℕ ↦ |((i : ℝ) - 1 / 2) ^ 2| * (p i).toReal) := by
    refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hp_val, hn.1, hn.2]
  have hsq : Integrable (fun i : ℕ ↦ ((i : ℝ) - 1 / 2) ^ 2) p.toMeasure :=
    (integrable_pmf_iff_summable p _).mpr hsq_sum
  have hvar : Var[fun i : ℕ ↦ (i : ℝ); p.toMeasure] = 1 / 4 := by
    rw [variance_pmf_nat_eq_tsum p (1 / 2) hm hsq,
      tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hp_val]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hp_val, hn.1, hn.2]
  exact ⟨p, hm, hsq, hvar⟩

private theorem summable_inv_nat_add_one_rpow {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ r)⁻¹) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  exact hbase.comp_injective Nat.succ_injective

/-- **Totalization pitfall for discrete variance (`main.tex:283-294`)**: there exists a discrete
probability mass function `p : PMF ℕ` (with `p(n) ∝ (n + 1)^{-3}`) and a finite mean `m : ℝ`
such that `IsDiscretePmfMean p (fun n ↦ (n : ℝ)) m` holds, yet `(n - m)^2` is not integrable,
the true extended variance is `eVar = ⊤`, and BOTH the totalized Bochner integral
`∫ n, (n - m)^2 ∂p.toMeasure` and Mathlib's real `Var` silently return the fallback value `0`. -/
theorem exists_pmf_finite_mean_infinite_variance_fallback_zero :
    ∃ (p : PMF ℕ) (m : ℝ),
      IsDiscretePmfMean p (fun n : ℕ ↦ (n : ℝ)) m ∧
      ¬ Integrable (fun n : ℕ ↦ ((n : ℝ) - m) ^ 2) p.toMeasure ∧
      eVar[fun n : ℕ ↦ (n : ℝ); p.toMeasure] = ⊤ ∧
      ∫ n, ((n : ℝ) - m) ^ 2 ∂p.toMeasure = 0 ∧
      Var[fun n : ℕ ↦ (n : ℝ); p.toMeasure] = 0 := by
  let w : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ by
    dsimp only [w]
    positivity
  have hw_sum : Summable w := summable_inv_nat_add_one_rpow (by norm_num : (1 : ℝ) < 3)
  let Z : ℝ := ∑' n, w n
  have hZ_pos : 0 < Z := by
    have h0 : w 0 ≤ Z := hw_sum.le_tsum 0 (fun n _ ↦ hw_nonneg n)
    have hw0 : w 0 = 1 := by simp [w]
    linarith
  have hprob_real : HasSum (fun n ↦ w n / Z) 1 := by
    have h1 : HasSum (fun n ↦ w n * Z⁻¹) (Z * Z⁻¹) := hw_sum.hasSum.mul_right Z⁻¹
    simpa [div_eq_mul_inv, mul_inv_cancel₀ hZ_pos.ne'] using h1
  have hprob_enn : HasSum (fun n ↦ ENNReal.ofReal (w n / Z)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ div_nonneg (hw_nonneg n) hZ_pos.le) hprob_real.summable, hprob_real.tsum_eq,
      ENNReal.ofReal_one]
  let p : PMF ℕ := ⟨fun n ↦ ENNReal.ofReal (w n / Z), hprob_enn⟩
  have hp_toReal : ∀ n : ℕ, (p n).toReal = w n / Z := fun n ↦
    ENNReal.toReal_ofReal (div_nonneg (hw_nonneg n) hZ_pos.le)
  -- Step 1: finite mean via comparison with `∑ (n + 1)^{-2} / Z`.
  have hmean_sum : Summable (fun n : ℕ ↦ |(n : ℝ)| * (p n).toReal) := by
    have hdom : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ / Z) :=
      (summable_inv_nat_add_one_rpow (by norm_num : (1 : ℝ) < 2)).div_const Z
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) (fun n ↦ ?_) hdom
    rw [hp_toReal, abs_of_nonneg (Nat.cast_nonneg n)]
    dsimp only [w]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle_n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have h3 : ((n + 1 : ℕ) : ℝ) ^ (3 : ℝ) = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
      have h32 : (3 : ℝ) = 1 + 2 := by norm_num
      rw [h32, Real.rpow_add hpos, Real.rpow_one]
    rw [h3, mul_inv, ← mul_div_assoc]
    gcongr
    calc (n : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹)
        ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
          gcongr
      _ = (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  let m : ℝ := ∑' n : ℕ, (n : ℝ) * (p n).toReal
  have hm : IsDiscretePmfMean p (fun n : ℕ ↦ (n : ℝ)) m :=
    (isDiscretePmfMean_iff_summable p (fun n : ℕ ↦ (n : ℝ)) m).mpr ⟨hmean_sum, rfl⟩
  -- Step 2: `(n - m)^2` is not integrable by comparison with the harmonic series.
  have hnot_int : ¬ Integrable (fun n : ℕ ↦ ((n : ℝ) - m) ^ 2) p.toMeasure := by
    rw [integrable_pmf_iff_summable]
    intro hsq_sum
    let N : ℕ := max 1 (Nat.ceil (2 * |m|))
    have htail_sum :
        Summable (fun k : ℕ ↦ |(((k + N : ℕ) : ℝ) - m) ^ 2| * (p (k + N)).toReal) :=
      hsq_sum.comp_injective (add_left_injective N)
    have hharm_tail : Summable (fun k : ℕ ↦ (1 / (16 * Z)) * (((k + N + 1 : ℕ) : ℝ))⁻¹) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) htail_sum
      rw [hp_toReal, abs_of_nonneg (sq_nonneg _)]
      dsimp only [w]
      have hkN_ge_1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
        have h1 : 1 ≤ k + N := le_trans (le_max_left 1 _) (Nat.le_add_left N k)
        exact_mod_cast h1
      have hkN_ge_2m : 2 * |m| ≤ ((k + N : ℕ) : ℝ) := by
        have h2 : Nat.ceil (2 * |m|) ≤ k + N :=
          le_trans (le_max_right 1 _) (Nat.le_add_left N k)
        exact (Nat.le_ceil (2 * |m|)).trans (by exact_mod_cast h2)
      have hhalf : ((k + N : ℕ) : ℝ) / 2 ≤ ((k + N : ℕ) : ℝ) - m := by
        have hm_le : m ≤ |m| := le_abs_self m
        linarith
      have hstep : (((k + N + 1 : ℕ) : ℝ)) / 4 ≤ ((k + N : ℕ) : ℝ) - m := by
        have hcast : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith
      have hsq_lb : (((k + N + 1 : ℕ) : ℝ)) ^ 2 / 16 ≤ (((k + N : ℕ) : ℝ) - m) ^ 2 := by
        have hnonneg : 0 ≤ (((k + N + 1 : ℕ) : ℝ)) / 4 := by positivity
        have hsq := mul_self_le_mul_self hnonneg hstep
        linarith
      have hpos : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
      have h3 : ((k + N + 1 : ℕ) : ℝ) ^ (3 : ℝ) =
          ((k + N + 1 : ℕ) : ℝ) ^ 2 * ((k + N + 1 : ℕ) : ℝ) := by
        have h3eq : (3 : ℝ) = (3 : ℕ) := by norm_num
        rw [h3eq, Real.rpow_natCast]
        ring
      have hdiv : (1 / (16 * Z)) * (((k + N + 1 : ℕ) : ℝ))⁻¹ =
          ((((k + N + 1 : ℕ) : ℝ)) ^ 2 / 16) *
            ((((k + N + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ / Z) := by
        rw [h3]
        field_simp [hpos.ne', hZ_pos.ne']
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right hsq_lb (div_nonneg (by positivity) hZ_pos.le)
    have hharm_shift : Summable (fun k : ℕ ↦ (((k + (N + 1) : ℕ) : ℝ))⁻¹) := by
      have hscale := hharm_tail.mul_left (16 * Z)
      refine hscale.congr fun k ↦ ?_
      have h16Z : (16 * Z) ≠ 0 := by positivity
      have hadd : k + N + 1 = k + (N + 1) := by omega
      rw [hadd]
      field_simp [h16Z]
    have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      (summable_nat_add_iff (N + 1)).mp hharm_shift
    exact Real.not_summable_natCast_inv hharm
  -- Step 3: deduce `evariance = ⊤` and fallback `0` for both Bochner integral and `variance`.
  have hevar : eVar[fun n : ℕ ↦ (n : ℝ); p.toMeasure] = ⊤ := by
    rw [ProbabilityTheory.evariance_eq_top_iff (aestronglyMeasurable_of_pmf p _)]
    intro hmem
    have hsub : MemLp (fun n : ℕ ↦ (n : ℝ) - m) 2 p.toMeasure := hmem.sub (memLp_const m)
    exact hnot_int hsub.integrable_sq
  have hint_zero : ∫ n, ((n : ℝ) - m) ^ 2 ∂p.toMeasure = 0 := integral_undef hnot_int
  have hvar_zero : Var[fun n : ℕ ↦ (n : ℝ); p.toMeasure] = 0 := by
    rw [ProbabilityTheory.variance, hevar, ENNReal.toReal_top]
  exact ⟨p, m, hm, hnot_int, hevar, hint_zero, hvar_zero⟩

end ExamplesAndTotalizationPitfall

end Papers.arxiv_2607_27298
