module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2610_21103.HeavyTailMcDiarmid

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Moment Sharpness and Infinite-Variance Pareto Witness for Heavy-Tailed McDiarmid Concentration

This module formalizes the moment sharpness result and its
infinite-variance corollary from Section 3 and Appendix A.2 of `arXiv:2610.21103` under standard
Lean axioms:

1. **Lower-moment $L^r$ corollary**: if $1 < p$, $0 < r \le p$, and
   `mcdiarmidVarianceENN P f p < ⊤`, then $f \in L^r(\mathrm{Measure.pi}\ P)$ and $|f|^r$ is
   integrable.
2. **Pareto$(1, q)$ tail and moment properties**: almost-sure lower bound $z \ge 1$, survival
   identity $\mathbb{P}(X > t) = t^{-q}$ for $t \ge 1$, positive mass on $[1, 1 + \varepsilon]$ for
   every $\varepsilon > 0$, integrability and strict positivity of $\mathbb{E}[(X - 1)^p]$ for
   $0 < p < q$, and divergence $\mathbb{E}[|X|^q] = \infty$.
3. **Sharpness on the negated empirical mean $f(x) = -\frac{1}{n} \sum_{i=1}^n x_i$**: under
   i.i.d. `paretoMeasure 1 q` marginals (`[NeZero n]`), the coordinate essential supremum is
   $-\frac{1}{n}(\sum_{i \ne k} x_i + 1)$, the coordinate upper gap is $\frac{x_k - 1}{n}$, and for
   $1 < p < q$ the uniform conditional $p$-th gap moment bound equals
   $V = n^{1 - p} \mathbb{E}[(X - 1)^p] \in (0, \infty)$, while the $q$-th absolute moment
   $\mathbb{E}[|f(X)|^q] = \infty$ diverges (`¬ MemLp f (ENNReal.ofReal q)`).
4. **Infinite-variance compatibility ($1 < p < q \le 2$, in particular $q = 2$)**: $f$ has
   infinite second moment $\mathbb{E}[f(X)^2] = \infty$ (`¬ MemLp f 2`) while simultaneously
   satisfying the exponential upper-tail and high-probability confidence bounds of
   `HeavyTailMcDiarmid`.

## Main declarations

* `Papers.arxiv_2610_21103.memLp_of_le_of_mcdiarmidVarianceENN_lt_top`
* `Papers.arxiv_2610_21103.ae_one_le_paretoMeasure`,
  `Papers.arxiv_2610_21103.paretoMeasure_Ioi_toReal_eq`,
  `Papers.arxiv_2610_21103.paretoMeasure_Icc_one_add_pos`,
  `Papers.arxiv_2610_21103.integrable_sub_one_rpow_paretoMeasure`,
  `Papers.arxiv_2610_21103.lintegral_rpow_paretoMeasure_eq_top`
* `Papers.arxiv_2610_21103.coordEssSup_neg_sampleMean_pareto`,
  `Papers.arxiv_2610_21103.coordEssSupReal_neg_sampleMean_pareto`,
  `Papers.arxiv_2610_21103.coordGap_neg_sampleMean_pareto`,
  `Papers.arxiv_2610_21103.condGapMoment_neg_sampleMean_pareto`,
  `Papers.arxiv_2610_21103.mcdiarmidVariance_neg_sampleMean_pareto`
* `Papers.arxiv_2610_21103.lintegral_rpow_abs_neg_sampleMean_pareto_eq_top`,
  `Papers.arxiv_2610_21103.not_memLp_neg_sampleMean_pareto`,
  `Papers.arxiv_2610_21103.pareto_neg_sampleMean_moment_sharpness`
* `Papers.arxiv_2610_21103.lintegral_sq_neg_sampleMean_pareto_eq_top`,
  `Papers.arxiv_2610_21103.not_memLp_two_neg_sampleMean_pareto`,
  `Papers.arxiv_2610_21103.pareto_infinite_variance_mcdiarmid_concentration`,
  `Papers.arxiv_2610_21103.pareto_three_halves_nonvacuity`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`): `\label{prop:McDiarmid's}`, and `\label{thm:heavy-tail}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

/-! ### Lower-Moment $L^r$ Membership under Finite Conditional Gap Moment Bound -/

section LowerMoments

/-- If $1 < p$, $0 < r \le p$, and `mcdiarmidVarianceENN P f p < ⊤`, then a measurable function `f`
on `Measure.pi P` belongs to $L^r(\mathrm{Measure.pi}\ P)$ and $|f|^r$ is integrable. -/
theorem memLp_of_le_of_mcdiarmidVarianceENN_lt_top
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p r : ℝ} (hp1 : 1 < p) (hr_pos : 0 < r) (hrp : r ≤ p)
    (hV : mcdiarmidVarianceENN P f p < ⊤) :
    MemLp f (ENNReal.ofReal r) (Measure.pi P) ∧
      Integrable (fun x ↦ |f x| ^ r) (Measure.pi P) := by
  have hmem : MemLp f (ENNReal.ofReal r) (Measure.pi P) :=
    (memLp_of_mcdiarmidVarianceENN_lt_top hf hp1 hV).mono_exponent (ENNReal.ofReal_le_ofReal hrp)
  have hr_ne_zero : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hmem, ?_⟩
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr_pos.le] using
    hmem.integrable_norm_rpow hr_ne_zero hr_ne_top

end LowerMoments

/-! ### Tail, Support, and Moment Properties of $\mathrm{Pareto}(1, q)$ -/

section ParetoMoments

/-- Under `paretoMeasure 1 q`, a random variable is almost surely at least `1`. -/
theorem ae_one_le_paretoMeasure (q : ℝ) : ∀ᵐ z ∂(paretoMeasure 1 q), 1 ≤ z :=
  TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 q

/-- For `0 < q` and `1 ≤ t`, the upper tail probability `((paretoMeasure 1 q) (Ioi t)).toReal`
equals `t ^ (-q)`. -/
theorem paretoMeasure_Ioi_toReal_eq {q t : ℝ} (hq : 0 < q) (ht : 1 ≤ t) :
    ((paretoMeasure 1 q) (Ioi t)).toReal = t ^ (-q) := by
  have : IsProbabilityMeasure (paretoMeasure 1 q) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hq
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcompl : Ioi t = (Iic t)ᶜ := (compl_Iic).symm
  have hcdf : ((paretoMeasure 1 q) (Iic t)).toReal = 1 - (1 / t) ^ q := by
    have h := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hq t
    rw [cdf_eq_real, measureReal_def, ite_eq_right (not_lt.mpr ht)] at h
    exact h
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hcdf]
  have hpow : (1 / t) ^ q = t ^ (-q) := by
    rw [one_div, Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
  linarith

/-- For `0 < q` and `0 < ε`, the interval `Icc 1 (1 + ε)` has strictly positive mass under
`paretoMeasure 1 q`, witnessing that `1` is the sharp essential infimum. -/
theorem paretoMeasure_Icc_one_add_pos {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    0 < (paretoMeasure 1 q) (Icc 1 (1 + ε)) := by
  rw [paretoMeasure, withDensity_apply _ measurableSet_Icc]
  let c : ℝ := q * (1 + ε) ^ (-(q + 1))
  have h1e_pos : 0 < 1 + ε := by linarith
  have hc_pos : 0 < c := mul_pos hq (Real.rpow_pos_of_pos h1e_pos _)
  have hle : ∀ z ∈ Icc 1 (1 + ε), ENNReal.ofReal c ≤ paretoPDF 1 q z := by
    intro z hz
    rw [paretoPDF_of_le hz.1, Real.one_rpow, mul_one]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hq.le)
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz.1
    rw [Real.rpow_neg hz_pos.le, Real.rpow_neg h1e_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hz_pos _)
      (Real.rpow_le_rpow hz_pos.le hz.2 (by linarith))
  have hvol : volume (Icc 1 (1 + ε)) = ENNReal.ofReal ε := by
    rw [Real.volume_Icc]
    ring_nf
  calc
    0 < ENNReal.ofReal c * ENNReal.ofReal ε :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' (ENNReal.ofReal_pos.mpr hε).ne'
    _ = ∫⁻ _ in Icc 1 (1 + ε), ENNReal.ofReal c := by
      rw [setLIntegral_const, hvol]
    _ ≤ ∫⁻ z in Icc 1 (1 + ε), paretoPDF 1 q z :=
      setLIntegral_mono' measurableSet_Icc hle

/-- For `0 < p < q`, `(z - 1) ^ p` is integrable with respect to `paretoMeasure 1 q` and its
expectation is strictly positive. -/
theorem integrable_sub_one_rpow_paretoMeasure {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    Integrable (fun z ↦ (z - 1) ^ p) (paretoMeasure 1 q) ∧
      0 < ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q) := by
  have hq : 0 < q := lt_trans hp hpq
  have hzp_int : Integrable (fun z : ℝ ↦ z ^ p) (paretoMeasure 1 q) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hq p).mpr hpq
  have hmeas : Measurable (fun z : ℝ ↦ (z - 1) ^ p) :=
    (measurable_id.sub measurable_const).pow_const p
  have hint : Integrable (fun z ↦ (z - 1) ^ p) (paretoMeasure 1 q) := by
    refine hzp_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_one_le_paretoMeasure q] with z hz
    have hsub_nn : 0 ≤ z - 1 := sub_nonneg.mpr hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hsub_nn p)]
    exact Real.rpow_le_rpow hsub_nn (by linarith) hp.le
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[paretoMeasure 1 q] fun z ↦ (z - 1) ^ p := by
    filter_upwards [ae_one_le_paretoMeasure q] with z hz
    exact Real.rpow_nonneg (sub_nonneg.mpr hz) p
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub_supp : Icc (2 : ℝ) 3 ⊆ Function.support (fun z : ℝ ↦ (z - 1) ^ p) := by
    intro z hz
    rw [Function.mem_support]
    exact (Real.rpow_pos_of_pos (by linarith [hz.1]) p).ne'
  have hpos_23 : 0 < (paretoMeasure 1 q) (Icc (2 : ℝ) 3) := by
    rw [paretoMeasure, withDensity_apply _ measurableSet_Icc]
    let c : ℝ := q * (3 : ℝ) ^ (-(q + 1))
    have hc_pos : 0 < c := mul_pos hq (Real.rpow_pos_of_pos (by norm_num) _)
    have hle : ∀ z ∈ Icc (2 : ℝ) 3, ENNReal.ofReal c ≤ paretoPDF 1 q z := by
      intro z hz
      rw [paretoPDF_of_le (by linarith [hz.1]), Real.one_rpow, mul_one]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hq.le)
      have hz_pos : 0 < z := by linarith [hz.1]
      rw [Real.rpow_neg hz_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hz_pos _)
        (Real.rpow_le_rpow hz_pos.le hz.2 (by linarith))
    have hvol : volume (Icc (2 : ℝ) 3) = 1 := by
      rw [Real.volume_Icc]
      norm_num
    calc
      0 < ENNReal.ofReal c * 1 := by simp [hc_pos]
      _ = ∫⁻ _ in Icc (2 : ℝ) 3, ENNReal.ofReal c := by rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ z in Icc (2 : ℝ) 3, paretoPDF 1 q z := setLIntegral_mono' measurableSet_Icc hle
  exact lt_of_lt_of_le hpos_23 (measure_mono hsub_supp)

/-- At the critical exponent `q > 0`, the `q`-th absolute moment of `paretoMeasure 1 q` is `⊤`. -/
theorem lintegral_rpow_paretoMeasure_eq_top {q : ℝ} (hq : 0 < q) :
    ∫⁻ z, ENNReal.ofReal (|z| ^ q) ∂(paretoMeasure 1 q) = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ z, ENNReal.ofReal (|z| ^ q) ∂(paretoMeasure 1 q) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hae_enorm : (fun z : ℝ ↦ ‖z ^ q‖ₑ) =ᵐ[paretoMeasure 1 q]
      fun z : ℝ ↦ ENNReal.ofReal (|z| ^ q) := by
    filter_upwards [ae_one_le_paretoMeasure q] with z hz
    have hz0 : 0 ≤ z := le_trans zero_le_one hz
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hz0 q), abs_of_nonneg hz0]
  have hint : Integrable (fun z : ℝ ↦ z ^ q) (paretoMeasure 1 q) := by
    refine ⟨(measurable_id.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_enorm]
    exact hlt
  have hqq : q < q :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hq q).mp hint
  exact lt_irrefl q hqq

end ParetoMoments

/-! ### Coordinate Gap Moments and Moment Sharpness for the Negated Sample Mean -/

section ParetoSampleMeanSharpness

private lemma neg_sampleMean_update_eq {n : ℕ} (k : Fin n) (x : Fin n → ℝ) (z : ℝ) :
    -sampleMean (Function.update x k z) =
      -(((∑ i ∈ Finset.univ.erase k, x i) + z) / (n : ℝ)) := by
  rw [sampleMean_apply, Fintype.card_fin, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self]
  have hsum : ∑ i ∈ Finset.univ.erase k, Function.update x k z i =
      ∑ i ∈ Finset.univ.erase k, x i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [hsum, add_comm]

private lemma neg_sampleMean_eq_erase {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    -sampleMean x = -(((∑ i ∈ Finset.univ.erase k, x i) + x k) / (n : ℝ)) := by
  simpa only [Function.update_eq_self] using neg_sampleMean_update_eq k x (x k)

private lemma measurable_neg_sampleMean {n : ℕ} :
    Measurable (fun x : Fin n → ℝ ↦ -sampleMean x) := by
  have hfun : (fun x : Fin n → ℝ ↦ -sampleMean x) =
      fun x : Fin n → ℝ ↦ -((∑ i : Fin n, x i) / (n : ℝ)) := by
    ext x
    simp [sampleMean_apply]
  rw [hfun]
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const
    (n : ℝ)).neg

/-- For `[NeZero n]` and `0 < q`, the `k`-th coordinate essential supremum in `EReal` of
`y ↦ -sampleMean y` under i.i.d. `paretoMeasure 1 q` marginals equals
`-(((∑ i ∈ Finset.univ.erase k, x i) + 1) / n)`. -/
theorem coordEssSup_neg_sampleMean_pareto {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (k : Fin n) (x : Fin n → ℝ) :
    coordEssSup (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k x =
      ((-(((∑ i ∈ Finset.univ.erase k, x i) + 1) / (n : ℝ)) : ℝ) : EReal) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 q) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let S : ℝ := ∑ i ∈ Finset.univ.erase k, x i
  let c : ℝ := -((S + 1) / (n : ℝ))
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le (c : EReal) ?_
    filter_upwards [ae_one_le_paretoMeasure q] with z hz
    rw [EReal.coe_le_coe_iff, neg_sampleMean_update_eq]
    dsimp only [c, S]
    have hdiv : (S + 1) / (n : ℝ) ≤ (S + z) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith
  · by_contra! hlt
    let s : EReal := coordEssSup (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k x
    have hs_bot : s ≠ ⊥ :=
      (bot_lt_coordEssSup (P := fun _ : Fin n ↦ paretoMeasure 1 q)
        (fun y ↦ -sampleMean y) k x).ne'
    have hs_top : s ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    let m : ℝ := s.toReal
    have hs_coe : ((m : ℝ) : EReal) = s := EReal.coe_toReal hs_top hs_bot
    have hmc : m < c := EReal.coe_lt_coe_iff.mp (hs_coe.symm ▸ hlt)
    let ε : ℝ := (n : ℝ) * (c - m) / 2
    have hε_pos : 0 < ε := div_pos (mul_pos hn_pos (sub_pos.mpr hmc)) zero_lt_two
    have hsub : Icc 1 (1 + ε) ⊆
        {z : ℝ | ¬ ((-sampleMean (Function.update x k z) : EReal) ≤ s)} := by
      intro z hz
      rw [mem_ofPred_eq, ← hs_coe, ← EReal.coe_neg, EReal.coe_le_coe_iff, not_le,
        neg_sampleMean_update_eq]
      have hdiff : c - (-((S + z) / (n : ℝ))) = (z - 1) / (n : ℝ) := by
        dsimp only [c]
        ring
      have hle_half : (z - 1) / (n : ℝ) ≤ (c - m) / 2 := by
        rw [div_le_iff₀ hn_pos]
        have : z - 1 ≤ ε := by linarith [hz.2]
        dsimp only [ε] at this
        linarith
      linarith
    have hnull : (paretoMeasure 1 q) (Icc 1 (1 + ε)) = 0 :=
      measure_mono_null hsub (ae_iff.mp ae_le_essSup)
    exact (paretoMeasure_Icc_one_add_pos hq hε_pos).ne' hnull

/-- For `[NeZero n]` and `0 < q`, the coordinate essential supremum of `-sampleMean` under
`paretoMeasure 1 q` is finite (`< ⊤`) and its real projection equals
`-(((∑ i ∈ Finset.univ.erase k, x i) + 1) / n)`. -/
theorem coordEssSupReal_neg_sampleMean_pareto {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (k : Fin n) (x : Fin n → ℝ) :
    coordEssSup (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k x < ⊤ ∧
      coordEssSupReal (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k x =
        -(((∑ i ∈ Finset.univ.erase k, x i) + 1) / (n : ℝ)) := by
  rw [coordEssSupReal_def, coordEssSup_neg_sampleMean_pareto hq k x]
  exact ⟨EReal.coe_lt_top _, EReal.toReal_coe _⟩

/-- For `[NeZero n]` and `0 < q`, the `k`-th real coordinate upper gap of `-sampleMean` under
`paretoMeasure 1 q` equals `(x k - 1) / n` at every `x : Fin n → ℝ`. -/
theorem coordGap_neg_sampleMean_pareto {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (k : Fin n) (x : Fin n → ℝ) :
    coordGap (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k x =
      (x k - 1) / (n : ℝ) := by
  rw [coordGap_def, (coordEssSupReal_neg_sampleMean_pareto hq k x).2, neg_sampleMean_eq_erase k x]
  ring

/-- For `[NeZero n]` and `0 < q`, the `ℝ≥0∞`-valued coordinate upper gap of `-sampleMean` under
`paretoMeasure 1 q` equals `ENNReal.ofReal ((x k - 1) / n)`. -/
theorem coordGapENN_neg_sampleMean_pareto {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (k : Fin n) (x : Fin n → ℝ) :
    coordGapENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k x =
      ENNReal.ofReal ((x k - 1) / (n : ℝ)) := by
  rw [coordGapENN_def, coordEssSup_neg_sampleMean_pareto hq k x, neg_sampleMean_eq_erase k x,
    ← EReal.coe_sub, EReal.real_coe_toENNReal]
  congr 1
  ring

/-- For `[NeZero n]` and `0 < p < q`, the `k`-th conditional `p`-th gap moment of `-sampleMean`
under `paretoMeasure 1 q` is the deterministic constant `(∫ z, (z - 1) ^ p) / n ^ p`. -/
theorem condGapMomentENN_neg_sampleMean_pareto {n : ℕ} [NeZero n] {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (k : Fin n) (x : Fin n → ℝ) :
    condGapMomentENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p k x =
      ENNReal.ofReal ((∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q)) / (n : ℝ) ^ p) := by
  have hq : 0 < q := lt_trans hp hpq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hint, _⟩ := integrable_sub_one_rpow_paretoMeasure hp hpq
  rw [condGapMomentENN_def]
  have hae : (fun z : ℝ ↦
      coordGapENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) k
        (Function.update x k z) ^ p) =ᵐ[paretoMeasure 1 q]
      fun z : ℝ ↦ ENNReal.ofReal ((n : ℝ) ^ (-p)) * ENNReal.ofReal ((z - 1) ^ p) := by
    filter_upwards [ae_one_le_paretoMeasure q] with z hz
    have hsub_nn : 0 ≤ z - 1 := sub_nonneg.mpr hz
    rw [coordGapENN_neg_sampleMean_pareto hq k (Function.update x k z), Function.update_self,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hsub_nn hn_pos.le) hp.le,
      Real.div_rpow hsub_nn hn_pos.le, div_eq_inv_mul, ← Real.rpow_neg hn_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hnn : 0 ≤ᵐ[paretoMeasure 1 q] fun z ↦ (z - 1) ^ p := by
    filter_upwards [ae_one_le_paretoMeasure q] with z hz
    exact Real.rpow_nonneg (sub_nonneg.mpr hz) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg hn_pos.le,
    inv_mul_eq_div]

/-- Real-valued conditional `p`-th gap moment formula for `-sampleMean` under
`paretoMeasure 1 q` (`0 < p < q`). -/
theorem condGapMoment_neg_sampleMean_pareto {n : ℕ} [NeZero n] {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (k : Fin n) (x : Fin n → ℝ) :
    condGapMoment (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p k x =
      (∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q)) / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨_, hpos⟩ := integrable_sub_one_rpow_paretoMeasure hp hpq
  rw [condGapMoment_def, condGapMomentENN_neg_sampleMean_pareto hp hpq k x]
  exact ENNReal.toReal_ofReal (div_nonneg hpos.le (Real.rpow_nonneg hn_pos.le p))

/-- Exact `ℝ≥0∞` evaluation of `mcdiarmidVarianceENN` for `-sampleMean` under i.i.d.
`paretoMeasure 1 q` marginals (`[NeZero n]`, `0 < p < q`). -/
theorem mcdiarmidVarianceENN_neg_sampleMean_pareto_eq {n : ℕ} [NeZero n] {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    mcdiarmidVarianceENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p =
      ENNReal.ofReal ((n : ℝ) ^ (1 - p) * ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q)) := by
  have hq : 0 < q := lt_trans hp hpq
  have : IsProbabilityMeasure (paretoMeasure 1 q) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let M : ℝ := ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q)
  have hsum : (fun x : Fin n → ℝ ↦ ∑ k : Fin n,
      condGapMomentENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p k x) =
      fun _ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 - p) * M) := by
    ext x
    have hk : ∀ k : Fin n,
        condGapMomentENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p k x =
          ENNReal.ofReal (M / (n : ℝ) ^ p) :=
      fun k ↦ condGapMomentENN_neg_sampleMean_pareto hp hpq k x
    simp_rw [hk]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    have hpow : (n : ℝ) / (n : ℝ) ^ p = (n : ℝ) ^ (1 - p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
    calc
      (n : ℝ) * (M / (n : ℝ) ^ p) = ((n : ℝ) / (n : ℝ) ^ p) * M := by ring
      _ = (n : ℝ) ^ (1 - p) * M := by rw [hpow]
  rw [mcdiarmidVarianceENN_def, hsum, essSup_const _ (IsProbabilityMeasure.ne_zero _)]

/-- For `[NeZero n]` and `0 < p < q`, `mcdiarmidVarianceENN` of `-sampleMean` under i.i.d.
`paretoMeasure 1 q` marginals is strictly positive, finite (`< ⊤`), and its real value equals
`n ^ (1 - p) * ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q)`. -/
theorem mcdiarmidVariance_neg_sampleMean_pareto {n : ℕ} [NeZero n] {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    0 < mcdiarmidVarianceENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p ∧
      mcdiarmidVarianceENN (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p < ⊤ ∧
      mcdiarmidVariance (fun _ : Fin n ↦ paretoMeasure 1 q) (fun y ↦ -sampleMean y) p =
        (n : ℝ) ^ (1 - p) * ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨_, hint_pos⟩ := integrable_sub_one_rpow_paretoMeasure hp hpq
  have hrhs_pos : 0 < (n : ℝ) ^ (1 - p) * ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 q) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) hint_pos
  rw [mcdiarmidVariance_def, mcdiarmidVarianceENN_neg_sampleMean_pareto_eq hp hpq]
  exact ⟨ENNReal.ofReal_pos.mpr hrhs_pos, ENNReal.ofReal_lt_top,
    ENNReal.toReal_ofReal hrhs_pos.le⟩

/-- For `[NeZero n]` and `0 < q`, the `q`-th absolute moment of `-sampleMean` under i.i.d.
`paretoMeasure 1 q` marginals is `⊤`. -/
theorem lintegral_rpow_abs_neg_sampleMean_pareto_eq_top {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ENNReal.ofReal (|(-sampleMean x)| ^ q)
      ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) = ⊤ := by
  have : IsProbabilityMeasure (paretoMeasure 1 q) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hae_all : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q), ∀ i : Fin n, 1 ≤ x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 q) i)
      |>.quasiMeasurePreserving.tendsto_ae.eventually (ae_one_le_paretoMeasure q)
  have hae_le : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q),
      ENNReal.ofReal ((n : ℝ) ^ (-q)) * ENNReal.ofReal (|x 0| ^ q) ≤
        ENNReal.ofReal (|(-sampleMean x)| ^ q) := by
    filter_upwards [hae_all] with x hx
    have hx0_nn : 0 ≤ x 0 := le_trans zero_le_one (hx 0)
    have hsum_ge : x 0 ≤ ∑ i : Fin n, x i :=
      Finset.single_le_sum (fun i _ ↦ le_trans zero_le_one (hx i)) (Finset.mem_univ 0)
    have hmean_ge : |x 0| / (n : ℝ) ≤ |(-sampleMean x)| := by
      rw [abs_neg, sampleMean_apply, Fintype.card_fin, abs_of_nonneg hx0_nn,
        abs_of_nonneg (div_nonneg (le_trans hx0_nn hsum_ge) hn_pos.le)]
      exact div_le_div_of_nonneg_right hsum_ge hn_pos.le
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (n : ℝ) ^ (-q) * |x 0| ^ q = (|x 0| / (n : ℝ)) ^ q := by
        rw [Real.div_rpow (abs_nonneg _) hn_pos.le, div_eq_inv_mul, ← Real.rpow_neg hn_pos.le]
      _ ≤ |(-sampleMean x)| ^ q :=
        Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hn_pos.le) hmean_ge hq.le
  have hcoord0 : ∫⁻ x, ENNReal.ofReal (|x 0| ^ q)
      ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) = ⊤ := by
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure 1 q) (0 : Fin n))
      |>.lintegral_comp (f := fun z : ℝ ↦ ENNReal.ofReal (|z| ^ q))
      ((continuous_abs.measurable.pow_const q).ennreal_ofReal)
    rw [hmp, lintegral_rpow_paretoMeasure_eq_top hq]
  have hc_ne_zero : ENNReal.ofReal ((n : ℝ) ^ (-q)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne'
  have hm_x0 : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (|x 0| ^ q)) :=
    ((continuous_abs.measurable.comp
      (measurable_pi_apply (0 : Fin n) : Measurable fun x : Fin n → ℝ ↦ x 0)).pow_const
      q).ennreal_ofReal
  refine top_unique ?_
  calc
    ⊤ = ENNReal.ofReal ((n : ℝ) ^ (-q)) * ⊤ := (ENNReal.mul_top hc_ne_zero).symm
    _ = ENNReal.ofReal ((n : ℝ) ^ (-q)) *
          ∫⁻ x, ENNReal.ofReal (|x 0| ^ q)
            ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) := by
      rw [hcoord0]
    _ = ∫⁻ x, ENNReal.ofReal ((n : ℝ) ^ (-q)) * ENNReal.ofReal (|x 0| ^ q)
          ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) :=
      (lintegral_const_mul _ hm_x0).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (|(-sampleMean x)| ^ q)
          ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) := lintegral_mono_ae hae_le

/-- For `[NeZero n]` and `0 < q`, `-sampleMean` does not belong to `L^q` under i.i.d.
`paretoMeasure 1 q` marginals. -/
theorem not_memLp_neg_sampleMean_pareto {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q) :
    ¬ MemLp (fun x : Fin n → ℝ ↦ -sampleMean x) (ENNReal.ofReal q)
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) := by
  intro hmem
  have hq_ne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hint := hmem.integrable_norm_rpow hq_ne_zero ENNReal.ofReal_ne_top
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] at hint
  have hlt : ∫⁻ x, ‖|(-sampleMean x)| ^ q‖ₑ
      ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) < ⊤ :=
    hasFiniteIntegral_iff_eNorm.mp hint.2
  have heq : (fun x : Fin n → ℝ ↦ ‖|(-sampleMean x)| ^ q‖ₑ) =
      fun x : Fin n → ℝ ↦ ENNReal.ofReal (|(-sampleMean x)| ^ q) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  rw [heq, lintegral_rpow_abs_neg_sampleMean_pareto_eq_top hq] at hlt
  exact lt_irrefl ⊤ hlt

/-- **Moment sharpness of the heavy-tailed McDiarmid condition**: for
`[NeZero n]` and `1 < p < q`, `f(x) = -sampleMean x` under i.i.d. `paretoMeasure 1 q` marginals
satisfies `0 < mcdiarmidVarianceENN ... p < ⊤` and belongs to `L^p`, while its `q`-th absolute
moment is infinite (`¬ MemLp f (ENNReal.ofReal q)`). -/
theorem pareto_neg_sampleMean_moment_sharpness {n : ℕ} [NeZero n] {p q : ℝ}
    (hp1 : 1 < p) (hpq : p < q) :
    let P : Fin n → Measure ℝ := fun _ ↦ paretoMeasure 1 q
    let f : (Fin n → ℝ) → ℝ := fun x ↦ -sampleMean x
    0 < mcdiarmidVarianceENN P f p ∧
      mcdiarmidVarianceENN P f p < ⊤ ∧
      MemLp f (ENNReal.ofReal p) (Measure.pi P) ∧
      ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂(Measure.pi P) = ⊤ ∧
      ¬ MemLp f (ENNReal.ofReal q) (Measure.pi P) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hq0 : 0 < q := lt_trans hp0 hpq
  have : IsProbabilityMeasure (paretoMeasure 1 q) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hq0
  obtain ⟨hpos, hlt, _⟩ := mcdiarmidVariance_neg_sampleMean_pareto (n := n) hp0 hpq
  exact ⟨hpos, hlt,
    memLp_of_mcdiarmidVarianceENN_lt_top measurable_neg_sampleMean hp1 hlt,
    lintegral_rpow_abs_neg_sampleMean_pareto_eq_top hq0,
    not_memLp_neg_sampleMean_pareto hq0⟩

end ParetoSampleMeanSharpness

/-! ### Infinite Second Moment and Compatibility with Exponential Upper-Tail Concentration -/

section InfiniteVarianceSpecialization

/-- For `[NeZero n]` and `0 < q ≤ 2`, `-sampleMean` does not belong to `L^2` under i.i.d.
`paretoMeasure 1 q` marginals. -/
theorem not_memLp_two_neg_sampleMean_pareto {n : ℕ} [NeZero n] {q : ℝ}
    (hq : 0 < q) (hq2 : q ≤ 2) :
    ¬ MemLp (fun x : Fin n → ℝ ↦ -sampleMean x) 2
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) := by
  have : IsProbabilityMeasure (paretoMeasure 1 q) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hq
  intro hmem2
  have hle : ENNReal.ofReal q ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq2
  exact not_memLp_neg_sampleMean_pareto hq (hmem2.mono_exponent hle)

/-- For `[NeZero n]` and `0 < q ≤ 2`, the raw second moment
`∫⁻ x, ENNReal.ofReal ((-sampleMean x) ^ 2)` under i.i.d. `paretoMeasure 1 q` marginals is `⊤`. -/
theorem lintegral_sq_neg_sampleMean_pareto_eq_top {n : ℕ} [NeZero n] {q : ℝ}
    (hq : 0 < q) (hq2 : q ≤ 2) :
    ∫⁻ x, ENNReal.ofReal ((-sampleMean x) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ x, ENNReal.ofReal ((-sampleMean x) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hmem2 : MemLp (fun x : Fin n → ℝ ↦ -sampleMean x) 2
      (Measure.pi fun _ : Fin n ↦ paretoMeasure 1 q) := by
    rw [memLp_two_iff_integrable_sq measurable_neg_sampleMean.aestronglyMeasurable]
    refine ⟨(measurable_neg_sampleMean.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x : Fin n → ℝ ↦ ‖(-sampleMean x) ^ 2‖ₑ) =
        fun x : Fin n → ℝ ↦ ENNReal.ofReal ((-sampleMean x) ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rwa [heq]
  exact not_memLp_two_neg_sampleMean_pareto hq hq2 hmem2

/-- **Infinite-variance heavy-tailed McDiarmid witness on $\mathrm{Pareto}(1, 2)$**: for
`[NeZero n]` and `1 < p < 2`, `f(x) = -sampleMean x` under i.i.d. `paretoMeasure 1 2` marginals
simultaneously has infinite second moment (`¬ MemLp f 2`) and satisfies both the exponential
upper-tail bound and the `1 - δ` high-probability confidence bound of `HeavyTailMcDiarmid`. -/
theorem pareto_infinite_variance_mcdiarmid_concentration {n : ℕ} [NeZero n] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) :
    let P : Fin n → Measure ℝ := fun _ ↦ paretoMeasure 1 2
    let f : (Fin n → ℝ) → ℝ := fun x ↦ -sampleMean x
    0 < mcdiarmidVarianceENN P f p ∧
      mcdiarmidVarianceENN P f p < ⊤ ∧
      mcdiarmidVariance P f p =
        (n : ℝ) ^ (1 - p) * ∫ z, (z - 1) ^ p ∂(paretoMeasure 1 2) ∧
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(Measure.pi P) = ⊤ ∧
      ¬ MemLp f 2 (Measure.pi P) ∧
      (∀ t > 0, ((Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)}).toReal ≤
        Real.exp (-(p - 1) / p *
          (t ^ (p / (p - 1)) / mcdiarmidVariance P f p ^ (1 / (p - 1))))) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ ((Measure.pi P) {x |
        f x - ∫ y, f y ∂(Measure.pi P) ≤
          mcdiarmidVariance P f p ^ (1 / p) *
            (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal) := by
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  obtain ⟨hV_pos, hV_lt, hV_eq⟩ := mcdiarmidVariance_neg_sampleMean_pareto (n := n) hp0 hp2
  refine ⟨hV_pos, hV_lt, hV_eq,
    lintegral_sq_neg_sampleMean_pareto_eq_top zero_lt_two le_rfl,
    not_memLp_two_neg_sampleMean_pareto zero_lt_two le_rfl,
    fun t ht ↦ probReal_sub_integral_ge_le_exp measurable_neg_sampleMean hp1 hp2.le hV_pos hV_lt ht,
    fun δ hδ ↦ probReal_sub_integral_le_confidence measurable_neg_sampleMean hp1 hp2.le hV_lt hδ⟩

/-- Concrete non-vacuity check at exponent `p = 3 / 2` on `Fin 2 → ℝ` with `paretoMeasure 1 2`
marginals, simultaneously exhibiting `0 < V < ⊤`, infinite second moment, exponential upper-tail
decay, and the `1 - δ` confidence bound at `δ = 1 / 4`. -/
theorem pareto_three_halves_nonvacuity :
    let P : Fin 2 → Measure ℝ := fun _ ↦ paretoMeasure 1 2
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ -sampleMean x
    0 < mcdiarmidVarianceENN P f (3 / 2) ∧
      mcdiarmidVarianceENN P f (3 / 2) < ⊤ ∧
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(Measure.pi P) = ⊤ ∧
      ¬ MemLp f 2 (Measure.pi P) ∧
      ((Measure.pi P) {x | 1 ≤ f x - ∫ y, f y ∂(Measure.pi P)}).toReal ≤
        Real.exp (-(3 / 2 - 1) / (3 / 2) *
          ((1 : ℝ) ^ ((3 / 2 : ℝ) / (3 / 2 - 1)) /
            mcdiarmidVariance P f (3 / 2) ^ ((1 : ℝ) / (3 / 2 - 1)))) ∧
      (3 / 4 : ℝ) ≤ ((Measure.pi P) {x |
        f x - ∫ y, f y ∂(Measure.pi P) ≤
          mcdiarmidVariance P f (3 / 2) ^ (1 / (3 / 2 : ℝ)) *
            ((3 / 2 : ℝ) / (3 / 2 - 1) * Real.log (1 / (1 / 4 : ℝ))) ^
              ((3 / 2 - 1) / (3 / 2 : ℝ))}).toReal := by
  obtain ⟨hpos, hlt, _, hsq, hnmem, htail, hconf⟩ :=
    pareto_infinite_variance_mcdiarmid_concentration (n := 2) (p := 3 / 2)
      (by norm_num) (by norm_num)
  refine ⟨hpos, hlt, hsq, hnmem, htail 1 zero_lt_one, ?_⟩
  have h := hconf (1 / 4) ⟨by norm_num, by norm_num⟩
  linarith

end InfiniteVarianceSpecialization

end Papers.arxiv_2610_21103

end

end
