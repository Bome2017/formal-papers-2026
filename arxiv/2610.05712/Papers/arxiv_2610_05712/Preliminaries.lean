module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Wanrong Zhang, Weitong Ruan,
Lav R. Varshney, Daniel Alabi, "SimpleMark: Fast Multi-Bit Text Watermarking under f-Divergence
Constraints", arXiv:2610.05712 (v1), https://arxiv.org/abs/2610.05712. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.Complexity.ComputationalIndistinguishability
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.ChannelCapacity.Converse
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.FDivergence.Finite

import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminaries, Sequence-Level Total-Variation Control, and Per-Key vs. Average-Key Security

This module formalizes Section 2 (`sections/prelims.tex`, lines 1–73), Appendix C.3
(`sections/appendix_theory.tex`, Lemma 1 `\label{lem:sequence-tv}` and Corollary 1
`\label{cor:uniform-sequence-tv}`, lines 1247–1394), and Appendix D
(`sections/appendix_theory.tex`, lines 1395–1628) of SimpleMark (`arXiv:2610.05712v1`):

1. **Discrete $f$-divergences and data-processing inequality** (`sections/prelims.tex`, lines 4–12):
   using canonical `InformationTheory.pmfFDiv` (`PaperLib.InformationTheory.FDivergence.Finite`),
   the Markov-kernel data-processing inequality
   $D_f(\kappa(P) \Vert \kappa(Q)) \le D_f(P \Vert Q)$ (`pmfFDiv_channelOutputPMF_le`) for convex
   $f : (0, \infty) \to \mathbb{R}$ with $f(1) = 0$, and specializations to total variation
   (`pmfFDiv_abs_sub_one_div_two_eq_ofReal_pmfTVDist`) and Kullback–Leibler divergence
   (`pmfFDiv_mul_log_eq_ofReal_discreteKLDiv`).
2. **Total variation distance and adversarial distinguishing advantage**
   (`sections/prelims.tex`, lines 14–36): using canonical `InformationTheory.pmfTVDist`
   (`PaperLib.InformationTheory.Entropy.FannesAudenaert`) and canonical
   `Computability.distinguishingAdvantage`
   (`PaperLib.Computability.Complexity.ComputationalIndistinguishability`), the event-supremum
   characterization $\sup_{A} |P(A) - Q(A)| = d_{\mathrm{TV}}(P, Q)$
   (`isGreatest_range_abs_toMeasure_real_sub`, `sSup_range_abs_toMeasure_real_sub`), Scheffé's
   minimum-overlap identity (`sum_min_toReal_eq_one_sub_pmfTVDist`), deterministic Boolean
   (`Computability.distinguishingAdvantage`) and `[0, 1]`-randomized (`pmfRandDistinguishingAdv`)
   distinguisher advantages, upper bounds by $d_{\mathrm{TV}}(P, Q)$, exact attainment by the
   likelihood-threshold test, and `IsGreatest` / `sSup` variational characterizations.
3. **Kullback–Leibler divergence and multiplicative perplexity inflation**
   (`sections/prelims.tex`, lines 39–50): expected base-model log-loss (`pmfExpectedLogLoss`) and
   its bridge to canonical `InformationTheory.pmfCrossEntropy`
   (`ofReal_pmfExpectedLogLoss_eq_pmfCrossEntropy`), perplexity (`pmfPerplexity`), excess log-loss
   decomposition $\mathbb{E}_{x \sim P}[-\log Q(x)] = H(P) + D_{\mathrm{KL}}(P \Vert Q)$
   (`pmfExpectedLogLoss_eq_add_discreteKLDiv`), and multiplicative perplexity inflation
   $\mathrm{PPL}(P, Q) = e^{H(P)}\, e^{D_{\mathrm{KL}}(P \Vert Q)}$
   (`pmfPerplexity_eq_exp_entropy_mul_exp_kl`).
4. **Watermarked distributions and uniform per-key $\varepsilon$-distortion-freeness**
   (`sections/prelims.tex`, lines 53–73): uniform per-key $f$-divergence and TV
   $\varepsilon$-distortion-freeness (`IsUniformPerKeyFDivDistortionFree`,
   `IsUniformPerKeyTVDistortionFree`), realizable-state and surjective state-factorization
   equivalences (`isUniformPerKeyFDivDistortionFree_realizable_state_iff`,
   `isUniformPerKeyFDivDistortionFree_state_iff`,
   `isUniformPerKeyTVDistortionFree_realizable_state_iff`,
   `isUniformPerKeyTVDistortionFree_state_iff`), and perfect distortion-freeness at
   $\varepsilon = 0$ (`isUniformPerKeyFDivDistortionFree_zero_iff`,
   `isUniformPerKeyTVDistortionFree_zero_iff`).
5. **Sequence-level TV bound from uniform per-step TV control** (Appendix C.3,
   Lemma 1 `\label{lem:sequence-tv}` and Corollary 1 `\label{cor:uniform-sequence-tv}`,
   lines 1247–1394): product-measure TV inequality (`pmfTVDist_pi_le_one_sub_prod`), per-step
   budget bound $1 - \prod_{t=1}^n (1 - \varepsilon_t)$ (`pmfTVDist_pi_le_of_step_le`), uniform
   per-step bounds $1 - (1 - \varepsilon)^n \le n \varepsilon$ (`pmfTVDist_pi_le_one_sub_pow`,
   `one_sub_pow_le_mul`, `pmfTVDist_pi_le_mul`), and Corollary 1 for uniformly per-key
   $\varepsilon$-TV distortion-free schemes (`pmfTVDist_pi_le_of_isUniformPerKeyTVDistortionFree`).
6. **Per-key vs. average-key distortion-freeness and keyed detection separation** (Appendix D,
   lines 1395–1628): average-key vs. per-key perfect distortion-freeness
   (`IsAverageKeyPerfectDistortionFree`, `IsPerKeyPerfectDistortionFree`), the binary counterexample
   (`isAverageKeyPerfectDistortionFree_bool_pure`, `not_isPerKeyPerfectDistortionFree_bool_pure`),
   and all four parts of Proposition `\label{prop:average-key-detectable}` on $\{1, \dots, N\}$
   (`channelOutputPMF_uniformFintype_pure`, `pmfTVDist_pure_uniformFintype`,
   `pmfTVDist_keyedWatermarkedJointPMF_keyedNullJointPMF`,
   `distinguishingAdvantage_keyedDiagonalTest`,
   `exists_averageKeyDistortionFree_keyedDetectionAdv_gt`).

## Main declarations

- `Papers.arxiv_2610_05712.pmfFDiv_channelOutputPMF_le`,
  `Papers.arxiv_2610_05712.pmfFDiv_abs_sub_one_div_two_eq_ofReal_pmfTVDist`,
  `Papers.arxiv_2610_05712.pmfFDiv_mul_log_eq_ofReal_discreteKLDiv`.
- `Papers.arxiv_2610_05712.pmfTVDist_eq_half_pmfL1Dist`,
  `Papers.arxiv_2610_05712.sum_min_toReal_eq_one_sub_pmfTVDist`,
  `Papers.arxiv_2610_05712.abs_toMeasure_real_sub_le_pmfTVDist`,
  `Papers.arxiv_2610_05712.isGreatest_range_abs_toMeasure_real_sub`,
  `Papers.arxiv_2610_05712.sSup_range_abs_toMeasure_real_sub`,
  `Papers.arxiv_2610_05712.distinguishingAdvantage_eq_abs_sum`,
  `Papers.arxiv_2610_05712.pmfRandDistinguishingAdv`,
  `Papers.arxiv_2610_05712.distinguishingAdvantage_le_pmfTVDist`,
  `Papers.arxiv_2610_05712.pmfRandDistinguishingAdv_le_pmfTVDist`,
  `Papers.arxiv_2610_05712.distinguishingAdvantage_optimal`,
  `Papers.arxiv_2610_05712.isGreatest_range_distinguishingAdvantage`,
  `Papers.arxiv_2610_05712.sSup_range_distinguishingAdvantage`,
  `Papers.arxiv_2610_05712.isGreatest_image_pmfRandDistinguishingAdv`,
  `Papers.arxiv_2610_05712.sSup_image_pmfRandDistinguishingAdv`.
- `Papers.arxiv_2610_05712.pmfExpectedLogLoss`,
  `Papers.arxiv_2610_05712.ofReal_pmfExpectedLogLoss_eq_pmfCrossEntropy`,
  `Papers.arxiv_2610_05712.pmfPerplexity`,
  `Papers.arxiv_2610_05712.pmfExpectedLogLoss_eq_add_discreteKLDiv`,
  `Papers.arxiv_2610_05712.pmfPerplexity_eq_exp_entropy_mul_exp_kl`.
- `Papers.arxiv_2610_05712.IsUniformPerKeyFDivDistortionFree`,
  `Papers.arxiv_2610_05712.IsUniformPerKeyTVDistortionFree`,
  `Papers.arxiv_2610_05712.isUniformPerKeyFDivDistortionFree_realizable_state_iff`,
  `Papers.arxiv_2610_05712.isUniformPerKeyFDivDistortionFree_state_iff`,
  `Papers.arxiv_2610_05712.isUniformPerKeyFDivDistortionFree_zero_iff`,
  `Papers.arxiv_2610_05712.isUniformPerKeyTVDistortionFree_realizable_state_iff`,
  `Papers.arxiv_2610_05712.isUniformPerKeyTVDistortionFree_state_iff`,
  `Papers.arxiv_2610_05712.isUniformPerKeyTVDistortionFree_zero_iff`.
- `Papers.arxiv_2610_05712.pmfTVDist_pi_le_one_sub_prod`,
  `Papers.arxiv_2610_05712.pmfTVDist_pi_le_of_step_le`,
  `Papers.arxiv_2610_05712.pmfTVDist_pi_le_one_sub_pow`,
  `Papers.arxiv_2610_05712.one_sub_pow_le_mul`,
  `Papers.arxiv_2610_05712.pmfTVDist_pi_le_mul`,
  `Papers.arxiv_2610_05712.pmfTVDist_pi_le_of_isUniformPerKeyTVDistortionFree`.
- `Papers.arxiv_2610_05712.IsAverageKeyPerfectDistortionFree`,
  `Papers.arxiv_2610_05712.IsPerKeyPerfectDistortionFree`,
  `Papers.arxiv_2610_05712.isAverageKeyPerfectDistortionFree_bool_pure`,
  `Papers.arxiv_2610_05712.not_isPerKeyPerfectDistortionFree_bool_pure`,
  `Papers.arxiv_2610_05712.keyedNullJointPMF`,
  `Papers.arxiv_2610_05712.keyedWatermarkedJointPMF`,
  `Papers.arxiv_2610_05712.keyedDiagonalTest`,
  `Papers.arxiv_2610_05712.channelOutputPMF_uniformFintype_pure`,
  `Papers.arxiv_2610_05712.pmfTVDist_pure_uniformFintype`,
  `Papers.arxiv_2610_05712.pmfTVDist_keyedWatermarkedJointPMF_keyedNullJointPMF`,
  `Papers.arxiv_2610_05712.distinguishingAdvantage_keyedDiagonalTest`,
  `Papers.arxiv_2610_05712.exists_averageKeyDistortionFree_keyedDetectionAdv_gt`.

## Source correspondence

- `sections/prelims.tex` (Section 2, lines 1–73).
- `sections/appendix_theory.tex` (Appendix C.3,
  Lemma 1 `\label{lem:sequence-tv}` and Corollary 1 `\label{cor:uniform-sequence-tv}`,
  lines 1247–1394; Appendix D and D.1, unlabelled Proposition and Proposition
  `\label{prop:average-key-detectable}`, lines 1395–1628).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Computability Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_05712

/-! ### 1. Discrete $f$-Divergence and Data-Processing Inequality -/

section FDivAndDataProcessing

variable {X Y : Type*}

/-- **Data-processing inequality for discrete $f$-divergences**: for any $f : \mathbb{R} \to
\mathbb{R}$ convex on $(0, \infty)$ with $f(1) = 0$, probability mass functions
$P, Q : \mathrm{PMF}\,X$ on a countable alphabet $X$, and discrete channel
$\kappa : \mathrm{DiscreteChannel}\,X\,Y$,
$D_f(\kappa(P) \Vert \kappa(Q)) \le D_f(P \Vert Q)$ (`sections/prelims.tex`, lines 4–11). -/
theorem pmfFDiv_channelOutputPMF_le [Countable X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : PMF X) (κ : DiscreteChannel X Y) :
    pmfFDiv f (channelOutputPMF P κ) (channelOutputPMF Q κ) ≤ pmfFDiv f P Q := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfFDiv_eq_fDiv, pmfFDiv_eq_fDiv, channelOutputPMF_def, channelOutputPMF_def,
    PMF.toMeasure_bind, PMF.toMeasure_bind]
  exact fDiv_comp_right_le hf hf1 P.toMeasure Q.toMeasure (Kernel.ofPMF κ)

/-- Bridge between canonical `InformationTheory.pmfTVDist` and `InformationTheory.pmfL1Dist`:
$d_{\mathrm{TV}}(P, Q) = \tfrac{1}{2} d_1(P, Q)$ (`sections/prelims.tex`, lines 17–21). -/
theorem pmfTVDist_eq_half_pmfL1Dist [Fintype X] (P Q : PMF X) :
    pmfTVDist P Q = (1 / 2 : ℝ) * pmfL1Dist P Q := by
  rw [pmfTVDist_def, pmfL1Dist_def]

/-- For $f(t) = |t - 1| / 2$ and $P \ll Q$ (`P.support ⊆ Q.support`), the canonical $f$-divergence
`pmfFDiv f P Q` equals `ENNReal.ofReal (pmfTVDist P Q)` (`sections/prelims.tex`, lines 11–21). -/
theorem pmfFDiv_abs_sub_one_div_two_eq_ofReal_pmfTVDist [Fintype X] {P Q : PMF X}
    (hsupp : P.support ⊆ Q.support) :
    pmfFDiv (fun t ↦ |t - 1| / 2) P Q = ENNReal.ofReal (pmfTVDist P Q) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsplit : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      linear_combination hab
    have habs : |a * x + b * y - 1| ≤ a * |x - 1| + b * |y - 1| := by
      rw [hsplit]
      calc |a * (x - 1) + b * (y - 1)|
          ≤ |a * (x - 1)| + |b * (y - 1)| := abs_add_le _ _
        _ = a * |x - 1| + b * |y - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hcont0 : Tendsto (fun t : ℝ ↦ |t - 1| / 2) (𝓝[>] 0) (𝓝 (|(0 : ℝ) - 1| / 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ |t - 1| / 2).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rw [pmfFDiv_eq_ofReal_sum hconv (by norm_num) hcont0 hsupp, pmfTVDist_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hQx : Q x = 0
  · have hPx : P x = 0 := by
      by_contra hne
      exact (hsupp ((P.mem_support_iff x).mpr hne)) hQx
    simp [hQx, hPx]
  · rw [ite_eq_right hQx]
    have hq_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hQx (Q.apply_ne_top x)
    have hsub : (Q x).toReal * ((P x).toReal / (Q x).toReal - 1) =
        (P x).toReal - (Q x).toReal := by
      rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one]
    calc (Q x).toReal * (|(P x).toReal / (Q x).toReal - 1| / 2)
        = (1 / 2 : ℝ) * (|(Q x).toReal| * |(P x).toReal / (Q x).toReal - 1|) := by
          rw [abs_of_pos hq_pos]
          ring
      _ = (1 / 2 : ℝ) * |(P x).toReal - (Q x).toReal| := by
          rw [← abs_mul, hsub]

/-- For $f(t) = t \log t$ and $P \ll Q$ (`P.support ⊆ Q.support`), the canonical $f$-divergence
`pmfFDiv f P Q` equals `ENNReal.ofReal (discreteKLDiv P Q)` (`sections/prelims.tex`,
lines 39–42). -/
theorem pmfFDiv_mul_log_eq_ofReal_discreteKLDiv [Fintype X] {P Q : PMF X}
    (hsupp : P.support ⊆ Q.support) :
    pmfFDiv (fun t ↦ t * Real.log t) P Q =
      ENNReal.ofReal (discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal)) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hcont0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 ((0 : ℝ) * Real.log 0)) :=
    Real.continuous_mul_log.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [pmfFDiv_eq_ofReal_sum hconv (by simp) hcont0 hsupp, discreteKLDiv_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hQx : Q x = 0
  · have hPx : P x = 0 := by
      by_contra hne
      exact (hsupp ((P.mem_support_iff x).mpr hne)) hQx
    simp [hQx, hPx]
  · rw [ite_eq_right hQx]
    have hq_ne : (Q x).toReal ≠ 0 := (ENNReal.toReal_pos hQx (Q.apply_ne_top x)).ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hq_ne]

end FDivAndDataProcessing

/-! ### 2. Total Variation Distance and Adversary Distinguishing Advantage -/

section TotalVariationAndDistinguishing

variable {X : Type*} [Fintype X]

/-- **Scheffé's minimum-overlap identity**: for any $P, Q : \mathrm{PMF}\,X$,
$\sum_{x \in X} \min(P(x), Q(x)) = 1 - d_{\mathrm{TV}}(P, Q)$. -/
theorem sum_min_toReal_eq_one_sub_pmfTVDist (P Q : PMF X) :
    (∑ x : X, min (P x).toReal (Q x).toReal) = 1 - pmfTVDist P Q := by
  have hmin : ∀ x : X, min (P x).toReal (Q x).toReal =
      ((P x).toReal + (Q x).toReal - |(P x).toReal - (Q x).toReal|) / 2 := fun x ↦ by
    rcases le_total (P x).toReal (Q x).toReal with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [hmin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    P.sum_toReal_eq_one, Q.sum_toReal_eq_one, pmfTVDist_def]
  ring

/-- Positive-part sum representation of total-variation distance:
$\sum_{x : Q(x) \le P(x)} (P(x) - Q(x)) = d_{\mathrm{TV}}(P, Q)$. -/
theorem sum_sub_filter_le_eq_pmfTVDist (P Q : PMF X) :
    (∑ x with (Q x).toReal ≤ (P x).toReal, ((P x).toReal - (Q x).toReal)) =
      pmfTVDist P Q := by
  have hpoint : ∀ x : X,
      (if (Q x).toReal ≤ (P x).toReal then (P x).toReal - (Q x).toReal else 0) =
        (P x).toReal - min (P x).toReal (Q x).toReal := fun x ↦ by
    split_ifs with h
    · rw [min_eq_right h]
    · rw [min_eq_left (le_of_not_ge h), sub_self]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun x _ ↦ hpoint x, Finset.sum_sub_distrib,
    P.sum_toReal_eq_one, sum_min_toReal_eq_one_sub_pmfTVDist]
  ring

/-- Finite-sum formula for canonical `Computability.distinguishingAdvantage`: on a finite alphabet
`X`, `distinguishingAdvantage P Q D` equals
$\bigl|\sum_{D(x)=\mathrm{true}} P(x) - \sum_{D(x)=\mathrm{true}} Q(x)\bigr|$
(`sections/prelims.tex`, lines 24–35). -/
theorem distinguishingAdvantage_eq_abs_sum (P Q : PMF X) (D : X → Bool) :
    distinguishingAdvantage P Q D =
      |(∑ x with D x = true, (P x).toReal) - ∑ x with D x = true, (Q x).toReal| := by
  have hmap : ∀ R : PMF X, ((R.map D) true).toReal = ∑ x with D x = true, (R x).toReal :=
    fun R ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp [R.apply_ne_top], Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : D x = true <;> simp [hx, eq_comm]
  rw [distinguishingAdvantage_def, hmap P, hmap Q]

/-- Distinguishing advantage
$\bigl|\mathbb{E}_{X \sim P}[D(X)] - \mathbb{E}_{X \sim Q}[D(X)]\bigr|$ of a randomized
distinguisher $D : X \to \mathbb{R}$ mapping each symbol $x \in X$ to its acceptance probability
$D(x) \in [0, 1]$ (`sections/prelims.tex`, lines 24–35). -/
def pmfRandDistinguishingAdv (P Q : PMF X) (D : X → ℝ) : ℝ :=
  |(∑ x : X, (P x).toReal * D x) - ∑ x : X, (Q x).toReal * D x|

/-- Definitional unfolding of `pmfRandDistinguishingAdv`. -/
theorem pmfRandDistinguishingAdv_def (P Q : PMF X) (D : X → ℝ) :
    pmfRandDistinguishingAdv P Q D =
      |(∑ x : X, (P x).toReal * D x) - ∑ x : X, (Q x).toReal * D x| := by rfl

/-- Every deterministic Boolean distinguisher $D : X \to \mathrm{Bool}$ corresponds to the
`{0, 1}`-valued randomized distinguisher `fun x ↦ if D x = true then 1 else 0`. -/
theorem distinguishingAdvantage_eq_pmfRandDistinguishingAdv (P Q : PMF X) (D : X → Bool) :
    distinguishingAdvantage P Q D =
      pmfRandDistinguishingAdv P Q (fun x ↦ if D x = true then 1 else 0) := by
  rw [distinguishingAdvantage_eq_abs_sum, pmfRandDistinguishingAdv_def]
  congr 1
  simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- **Randomized distinguishing advantage upper bound**: for any randomized distinguisher
$D : X \to [0, 1]$, its distinguishing advantage between $P$ and $Q$ is at most
$d_{\mathrm{TV}}(P, Q)$ (`sections/prelims.tex`, lines 24–35). -/
theorem pmfRandDistinguishingAdv_le_pmfTVDist (P Q : PMF X) {D : X → ℝ}
    (hD : ∀ x : X, D x ∈ Set.Icc 0 1) :
    pmfRandDistinguishingAdv P Q D ≤ pmfTVDist P Q := by
  have hupper : ∀ (A B : PMF X),
      (∑ x : X, (A x).toReal * D x) - (∑ x : X, (B x).toReal * D x) ≤ pmfTVDist A B :=
    fun A B ↦ by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ x : X,
          (A x).toReal * D x - (B x).toReal * D x ≤
            (A x).toReal - min (A x).toReal (B x).toReal := fun x ↦ by
        have hDx := hD x
        rcases le_total (A x).toReal (B x).toReal with hab | hba
        · rw [min_eq_left hab, sub_self]
          nlinarith [hDx.1]
        · rw [min_eq_right hba]
          nlinarith [hDx.2]
      refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
      rw [Finset.sum_sub_distrib, A.sum_toReal_eq_one,
        sum_min_toReal_eq_one_sub_pmfTVDist, sub_sub_cancel]
  rw [pmfRandDistinguishingAdv_def, abs_sub_le_iff]
  exact ⟨hupper P Q, (hupper Q P).trans_eq (pmfTVDist_comm Q P)⟩

/-- **Deterministic distinguishing advantage upper bound**: for any deterministic Boolean
distinguisher $D : X \to \mathrm{Bool}$, its distinguishing advantage between $P$ and $Q$ is at
most $d_{\mathrm{TV}}(P, Q)$ (`sections/prelims.tex`, lines 17–35). -/
theorem distinguishingAdvantage_le_pmfTVDist (P Q : PMF X) (D : X → Bool) :
    distinguishingAdvantage P Q D ≤ pmfTVDist P Q := by
  rw [distinguishingAdvantage_eq_pmfRandDistinguishingAdv]
  refine pmfRandDistinguishingAdv_le_pmfTVDist P Q fun x ↦ ?_
  split_ifs <;> constructor <;> norm_num

/-- **Likelihood-threshold distinguisher optimality**: the deterministic Boolean distinguisher
`fun x ↦ decide ((Q x).toReal ≤ (P x).toReal)` achieves distinguishing advantage equal to
$d_{\mathrm{TV}}(P, Q)$ (`sections/prelims.tex`, lines 17–35). -/
theorem distinguishingAdvantage_optimal (P Q : PMF X) :
    distinguishingAdvantage P Q (fun x ↦ decide ((Q x).toReal ≤ (P x).toReal)) =
      pmfTVDist P Q := by
  rw [distinguishingAdvantage_eq_abs_sum, ← Finset.sum_sub_distrib]
  simp only [decide_eq_true_eq]
  rw [sum_sub_filter_le_eq_pmfTVDist, abs_of_nonneg (pmfTVDist_nonneg P Q)]

/-- Total-variation distance $d_{\mathrm{TV}}(P, Q)$ is the greatest element of the range of
deterministic Boolean distinguishing advantages `Set.range (distinguishingAdvantage P Q)`
(`sections/prelims.tex`, lines 17–35). -/
theorem isGreatest_range_distinguishingAdvantage (P Q : PMF X) :
    IsGreatest (Set.range (distinguishingAdvantage P Q)) (pmfTVDist P Q) :=
  ⟨⟨fun x ↦ decide ((Q x).toReal ≤ (P x).toReal), distinguishingAdvantage_optimal P Q⟩,
    by rintro _ ⟨D, rfl⟩; exact distinguishingAdvantage_le_pmfTVDist P Q D⟩

/-- Variational characterization of total-variation distance via deterministic Boolean
distinguishers: $\sup_{D : X \to \mathrm{Bool}} \mathrm{Adv}_{P, Q}(D) = d_{\mathrm{TV}}(P, Q)$
(`sections/prelims.tex`, lines 17–35). -/
theorem sSup_range_distinguishingAdvantage (P Q : PMF X) :
    sSup (Set.range (distinguishingAdvantage P Q)) = pmfTVDist P Q :=
  (isGreatest_range_distinguishingAdvantage P Q).csSup_eq

/-- Total-variation distance $d_{\mathrm{TV}}(P, Q)$ is the greatest element of the set of
randomized distinguishing advantages over all $D : X \to [0, 1]$
(`sections/prelims.tex`, lines 24–35). -/
theorem isGreatest_image_pmfRandDistinguishingAdv (P Q : PMF X) :
    IsGreatest
      (pmfRandDistinguishingAdv P Q '' {D : X → ℝ | ∀ x : X, D x ∈ Set.Icc 0 1})
      (pmfTVDist P Q) := by
  refine ⟨⟨fun x ↦ if decide ((Q x).toReal ≤ (P x).toReal) = true then 1 else 0, ?_, ?_⟩, ?_⟩
  · intro x
    dsimp only
    split_ifs <;> constructor <;> norm_num
  · rw [← distinguishingAdvantage_eq_pmfRandDistinguishingAdv,
      distinguishingAdvantage_optimal]
  · rintro _ ⟨D, hD, rfl⟩
    exact pmfRandDistinguishingAdv_le_pmfTVDist P Q hD

/-- Variational characterization of total-variation distance via randomized distinguishers:
$\sup_{D : X \to [0, 1]} \mathrm{Adv}_{P, Q}(D) = d_{\mathrm{TV}}(P, Q)$
(`sections/prelims.tex`, lines 24–35). -/
theorem sSup_image_pmfRandDistinguishingAdv (P Q : PMF X) :
    sSup (pmfRandDistinguishingAdv P Q '' {D : X → ℝ | ∀ x : X, D x ∈ Set.Icc 0 1}) =
      pmfTVDist P Q :=
  (isGreatest_image_pmfRandDistinguishingAdv P Q).csSup_eq

private lemma pmf_toMeasure_real_eq_sum_filter [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF X) (A : Set X) [DecidablePred (· ∈ A)] :
    P.toMeasure.real A = ∑ x with x ∈ A, (P x).toReal := by
  have hmeas : MeasurableSet A := A.toFinite.measurableSet
  rw [Measure.real, P.toMeasure_apply hmeas, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx, P.apply_ne_top],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- **Event-probability bound by total variation**: for any event $A \subseteq X$,
$|P(A) - Q(A)| \le d_{\mathrm{TV}}(P, Q)$ (`sections/prelims.tex`, lines 17–21). -/
theorem abs_toMeasure_real_sub_le_pmfTVDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (P Q : PMF X) (A : Set X) :
    |P.toMeasure.real A - Q.toMeasure.real A| ≤ pmfTVDist P Q := by
  classical
  rw [pmf_toMeasure_real_eq_sum_filter P A, pmf_toMeasure_real_eq_sum_filter Q A]
  simpa [distinguishingAdvantage_eq_abs_sum] using
    distinguishingAdvantage_le_pmfTVDist P Q (fun x ↦ decide (x ∈ A))

/-- **Event-supremum characterization of total variation (`IsGreatest`)**: on a finite measurable
singleton space, $d_{\mathrm{TV}}(P, Q)$ is the maximum of $|P(A) - Q(A)|$ over all events
$A \subseteq X$ (`sections/prelims.tex`, lines 17–21). -/
theorem isGreatest_range_abs_toMeasure_real_sub [MeasurableSpace X] [MeasurableSingletonClass X]
    (P Q : PMF X) :
    IsGreatest (Set.range fun A : Set X ↦ |P.toMeasure.real A - Q.toMeasure.real A|)
      (pmfTVDist P Q) := by
  classical
  refine ⟨⟨{x : X | (Q x).toReal ≤ (P x).toReal}, ?_⟩, ?_⟩
  · dsimp only
    rw [pmf_toMeasure_real_eq_sum_filter, pmf_toMeasure_real_eq_sum_filter]
    simpa [distinguishingAdvantage_eq_abs_sum] using distinguishingAdvantage_optimal P Q
  · rintro _ ⟨A, rfl⟩
    exact abs_toMeasure_real_sub_le_pmfTVDist P Q A

/-- **Event-supremum characterization of total variation (`sSup`)**:
$\sup_{A \subseteq X} |P(A) - Q(A)| = d_{\mathrm{TV}}(P, Q)$ (`sections/prelims.tex`,
lines 17–21). -/
theorem sSup_range_abs_toMeasure_real_sub [MeasurableSpace X] [MeasurableSingletonClass X]
    (P Q : PMF X) :
    sSup (Set.range fun A : Set X ↦ |P.toMeasure.real A - Q.toMeasure.real A|) = pmfTVDist P Q :=
  (isGreatest_range_abs_toMeasure_real_sub P Q).csSup_eq

end TotalVariationAndDistinguishing

/-! ### 3. Kullback–Leibler Divergence and Multiplicative Perplexity Inflation -/

section KLAndPerplexity

variable {X : Type*} [Fintype X]

/-- Expected base-model log-loss $\mathbb{E}_{x \sim P}[-\log Q(x)] =
\sum_{x \in X} -P(x) \log Q(x)$ when text generated from $P$ is scored by the base model $Q$
(`sections/prelims.tex`, lines 43–48). -/
def pmfExpectedLogLoss (P Q : PMF X) : ℝ :=
  ∑ x : X, -(P x).toReal * Real.log (Q x).toReal

/-- Definitional unfolding of `pmfExpectedLogLoss`. -/
theorem pmfExpectedLogLoss_def (P Q : PMF X) :
    pmfExpectedLogLoss P Q = ∑ x : X, -(P x).toReal * Real.log (Q x).toReal := by rfl

/-- Under absolute continuity $P \ll Q$ (`∀ x, Q x = 0 → P x = 0`), the `ℝ≥0∞`-embedded expected
base-model log-loss coincides with canonical `InformationTheory.pmfCrossEntropy P Q`. -/
theorem ofReal_pmfExpectedLogLoss_eq_pmfCrossEntropy (P Q : PMF X)
    (hsupp : ∀ x : X, Q x = 0 → P x = 0) :
    ENNReal.ofReal (pmfExpectedLogLoss P Q) = pmfCrossEntropy P Q := by
  have hsub : P.support ⊆ Q.support := fun x hx ↦
    (Q.mem_support_iff x).mpr fun hQ0 ↦ (P.mem_support_iff x).mp hx (hsupp x hQ0)
  rw [pmfExpectedLogLoss_def, pmfCrossEntropy_fintype hsub]

/-- Base-model perplexity $\mathrm{PPL}(P, Q) = \exp(\mathbb{E}_{x \sim P}[-\log Q(x)])$ of text
generated from $P$ and scored under $Q$ (`sections/prelims.tex`, lines 46–50). -/
def pmfPerplexity (P Q : PMF X) : ℝ :=
  Real.exp (pmfExpectedLogLoss P Q)

/-- Definitional unfolding of `pmfPerplexity`. -/
theorem pmfPerplexity_def (P Q : PMF X) :
    pmfPerplexity P Q = Real.exp (pmfExpectedLogLoss P Q) := by rfl

/-- **Excess log-loss decomposition**: when $P \ll Q$ (`∀ x, Q x = 0 → P x = 0`), the expected
log-loss decomposes into the Shannon entropy of $P$ plus the Kullback–Leibler divergence of $P$
from $Q$:
$\mathbb{E}_{x \sim P}[-\log Q(x)] = H(P) + D_{\mathrm{KL}}(P \Vert Q)$
(`sections/prelims.tex`, lines 43–48). -/
theorem pmfExpectedLogLoss_eq_add_discreteKLDiv (P Q : PMF X)
    (hsupp : ∀ x : X, Q x = 0 → P x = 0) :
    pmfExpectedLogLoss P Q =
      pmfShannonEntropyReal P +
        discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) := by
  rw [pmfExpectedLogLoss_def, pmfShannonEntropyReal_def, discreteKLDiv_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hPx : (P x).toReal = 0
  · simp [hPx]
  · have hP_ne : P x ≠ 0 := fun hP0 ↦ hPx (by simp [hP0])
    have hQ_ne : Q x ≠ 0 := fun hQ0 ↦ hP_ne (hsupp x hQ0)
    have hQx : (Q x).toReal ≠ 0 :=
      (ENNReal.toReal_pos hQ_ne (Q.apply_ne_top x)).ne'
    rw [Real.negMulLog_def, Real.log_div hPx hQx]
    ring

/-- **Multiplicative perplexity inflation identity**: when $P \ll Q$ (`∀ x, Q x = 0 → P x = 0`),
$\mathrm{PPL}(P, Q) = e^{H(P)}\, e^{D_{\mathrm{KL}}(P \Vert Q)}$, so
$e^{D_{\mathrm{KL}}(P \Vert Q)}$ is the exact multiplicative perplexity inflation introduced by
watermarking (`sections/prelims.tex`, lines 46–50). -/
theorem pmfPerplexity_eq_exp_entropy_mul_exp_kl (P Q : PMF X)
    (hsupp : ∀ x : X, Q x = 0 → P x = 0) :
    pmfPerplexity P Q =
      Real.exp (pmfShannonEntropyReal P) *
        Real.exp (discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal)) := by
  rw [pmfPerplexity_def, pmfExpectedLogLoss_eq_add_discreteKLDiv P Q hsupp, Real.exp_add]

end KLAndPerplexity

/-! ### 4. Watermarked Distribution and Uniform Per-Key $\varepsilon$-Distortion-Freeness -/

section UniformPerKeyDistortionFreeness

variable {T M V Z X : Type*}

/-- Uniform per-key $\varepsilon$-distortion-freeness under a general $f$-divergence using
canonical `InformationTheory.pmfFDiv` (which returns `⊤` whenever `P t m v ≪ Q t` fails):
$\varepsilon \ge 0$ and $D_f(P_{X_t \mid M=m, V_t=v} \Vert Q_t) \le \varepsilon$ for every time
step $t \in T$, message $m \in M$, and realized key symbol $v \in V$ (`sections/prelims.tex`,
lines 54–61). -/
def IsUniformPerKeyFDivDistortionFree (f : ℝ → ℝ) (P : T → M → V → PMF X)
    (Q : T → PMF X) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ (t : T) (m : M) (v : V), pmfFDiv f (P t m v) (Q t) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsUniformPerKeyFDivDistortionFree`. -/
theorem isUniformPerKeyFDivDistortionFree_def (f : ℝ → ℝ) (P : T → M → V → PMF X)
    (Q : T → PMF X) (ε : ℝ) :
    IsUniformPerKeyFDivDistortionFree f P Q ε ↔
      0 ≤ ε ∧ ∀ (t : T) (m : M) (v : V), pmfFDiv f (P t m v) (Q t) ≤ ENNReal.ofReal ε := Iff.rfl

/-- Uniform per-key $\varepsilon$-TV distortion-freeness:
$d_{\mathrm{TV}}(P_{X_t \mid M=m, V_t=v}, Q_t) \le \varepsilon$ for every time step $t \in T$,
message $m \in M$, and realized key symbol $v \in V$ (`sections/prelims.tex`, lines 54–61;
Appendix C.3, Corollary 1 `\label{cor:uniform-sequence-tv}`). -/
def IsUniformPerKeyTVDistortionFree [Fintype X] (P : T → M → V → PMF X)
    (Q : T → PMF X) (ε : ℝ) : Prop :=
  ∀ (t : T) (m : M) (v : V), pmfTVDist (P t m v) (Q t) ≤ ε

/-- Definitional unfolding of `IsUniformPerKeyTVDistortionFree`. -/
theorem isUniformPerKeyTVDistortionFree_def [Fintype X] (P : T → M → V → PMF X)
    (Q : T → PMF X) (ε : ℝ) :
    IsUniformPerKeyTVDistortionFree P Q ε ↔
      ∀ (t : T) (m : M) (v : V), pmfTVDist (P t m v) (Q t) ≤ ε := Iff.rfl

/-- **Realizable-state factorization equivalence for uniform per-key $f$-divergence
distortion-freeness**: when $P_{X_t \mid M=m, V_t=v}$ depends on $(m, v)$ only through the state
$Z_t = z_t(m, v)$, uniform per-key $\varepsilon$-distortion-freeness is equivalent to
$D_f(P_{X_t \mid Z_t=z} \Vert Q_t) \le \varepsilon$ for every realizable state $z \in Z$ and every
$t \in T$ (`sections/prelims.tex`, lines 62–70). -/
theorem isUniformPerKeyFDivDistortionFree_realizable_state_iff (f : ℝ → ℝ)
    (P_Z : T → Z → PMF X) (z : T → M → V → Z) (Q : T → PMF X) (ε : ℝ) :
    IsUniformPerKeyFDivDistortionFree f (fun t m v ↦ P_Z t (z t m v)) Q ε ↔
      0 ≤ ε ∧ ∀ (t : T) (z₀ : Z), (∃ (m : M) (v : V), z t m v = z₀) →
        pmfFDiv f (P_Z t z₀) (Q t) ≤ ENNReal.ofReal ε := by
  refine ⟨fun ⟨hε, h⟩ ↦ ⟨hε, fun t z₀ ⟨m, v, hmv⟩ ↦ hmv ▸ h t m v⟩,
    fun ⟨hε, h⟩ ↦ ⟨hε, fun t m v ↦ h t (z t m v) ⟨m, v, rfl⟩⟩⟩

/-- **Surjective state-factorization equivalence for uniform per-key $f$-divergence
distortion-freeness**: when every state $z_0 \in Z$ is realizable at every time $t \in T$,
uniform per-key $\varepsilon$-distortion-freeness is equivalent to
$D_f(P_{X_t \mid Z_t=z_0} \Vert Q_t) \le \varepsilon$ for all $t \in T$ and $z_0 \in Z$
(`sections/prelims.tex`, lines 62–70). -/
theorem isUniformPerKeyFDivDistortionFree_state_iff (f : ℝ → ℝ)
    (P_Z : T → Z → PMF X) (z : T → M → V → Z)
    (hz : ∀ (t : T) (z₀ : Z), ∃ (m : M) (v : V), z t m v = z₀)
    (Q : T → PMF X) (ε : ℝ) :
    IsUniformPerKeyFDivDistortionFree f (fun t m v ↦ P_Z t (z t m v)) Q ε ↔
      0 ≤ ε ∧ ∀ (t : T) (z₀ : Z), pmfFDiv f (P_Z t z₀) (Q t) ≤ ENNReal.ofReal ε := by
  rw [isUniformPerKeyFDivDistortionFree_realizable_state_iff]
  exact and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun z₀ ↦ ⟨fun h ↦ h (hz t z₀), fun h _ ↦ h⟩

/-- **Realizable-state factorization equivalence for uniform per-key TV distortion-freeness**:
when $P_{X_t \mid M=m, V_t=v}$ depends on $(m, v)$ only through the state $Z_t = z_t(m, v)$,
uniform per-key $\varepsilon$-TV distortion-freeness is equivalent to
$d_{\mathrm{TV}}(P_{X_t \mid Z_t=z}, Q_t) \le \varepsilon$ for every realizable state $z \in Z$ and
every $t \in T$ (`sections/prelims.tex`, lines 62–70). -/
theorem isUniformPerKeyTVDistortionFree_realizable_state_iff [Fintype X]
    (P_Z : T → Z → PMF X) (z : T → M → V → Z) (Q : T → PMF X) (ε : ℝ) :
    IsUniformPerKeyTVDistortionFree (fun t m v ↦ P_Z t (z t m v)) Q ε ↔
      ∀ (t : T) (z₀ : Z), (∃ (m : M) (v : V), z t m v = z₀) →
        pmfTVDist (P_Z t z₀) (Q t) ≤ ε :=
  ⟨fun h t _ ⟨m, v, hmv⟩ ↦ hmv ▸ h t m v, fun h t m v ↦ h t (z t m v) ⟨m, v, rfl⟩⟩

/-- **Surjective state-factorization equivalence for uniform per-key TV distortion-freeness**:
when every state $z_0 \in Z$ is realizable at every time $t \in T$, uniform per-key
$\varepsilon$-TV distortion-freeness is equivalent to
$d_{\mathrm{TV}}(P_{X_t \mid Z_t=z_0}, Q_t) \le \varepsilon$ for all $t \in T$ and $z_0 \in Z$
(`sections/prelims.tex`, lines 62–70). -/
theorem isUniformPerKeyTVDistortionFree_state_iff [Fintype X]
    (P_Z : T → Z → PMF X) (z : T → M → V → Z)
    (hz : ∀ (t : T) (z₀ : Z), ∃ (m : M) (v : V), z t m v = z₀)
    (Q : T → PMF X) (ε : ℝ) :
    IsUniformPerKeyTVDistortionFree (fun t m v ↦ P_Z t (z t m v)) Q ε ↔
      ∀ (t : T) (z₀ : Z), pmfTVDist (P_Z t z₀) (Q t) ≤ ε := by
  rw [isUniformPerKeyTVDistortionFree_realizable_state_iff]
  exact forall_congr' fun t ↦ forall_congr' fun z₀ ↦ ⟨fun h ↦ h (hz t z₀), fun h _ ↦ h⟩

/-- **Perfect per-key $f$-divergence distortion-freeness characterization**: for any convex
$f : (0, \infty) \to \mathbb{R}$ with $f(1) = 0$ admitting a strict supporting line at $1$
(such as KL divergence $t \log t$ or $\chi^2$-divergence $(t - 1)^2$), uniform per-key
$0$-distortion-freeness holds if and only if $P_{X_t \mid M=m, V_t=v} = Q_t$ for all $t, m, v$
(`sections/prelims.tex`, line 73). -/
theorem isUniformPerKeyFDivDistortionFree_zero_iff {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hstrict : HasStrictSupportingLineAtOne f)
    {P : T → M → V → PMF X} {Q : T → PMF X} :
    IsUniformPerKeyFDivDistortionFree f P Q 0 ↔ ∀ (t : T) (m : M) (v : V), P t m v = Q t := by
  rw [isUniformPerKeyFDivDistortionFree_def, ENNReal.ofReal_zero]
  simp only [le_refl, true_and, nonpos_iff_eq_zero]
  exact forall_congr' fun t ↦ forall_congr' fun m ↦ forall_congr' fun v ↦
    pmfFDiv_eq_zero_iff hf hf1 hstrict

/-- **Perfect per-key TV distortion-freeness characterization**: at $\varepsilon = 0$, a scheme is
uniformly per-key $0$-TV distortion-free if and only if $P_{X_t \mid M=m, V_t=v} = Q_t$ for every
$t$, $m$, and $v$ (`sections/prelims.tex`, line 73). -/
@[simp, grind =]
theorem isUniformPerKeyTVDistortionFree_zero_iff [Fintype X]
    {P : T → M → V → PMF X} {Q : T → PMF X} :
    IsUniformPerKeyTVDistortionFree P Q 0 ↔ ∀ (t : T) (m : M) (v : V), P t m v = Q t := by
  rw [isUniformPerKeyTVDistortionFree_def]
  refine forall_congr' fun t ↦ forall_congr' fun m ↦ forall_congr' fun v ↦ ?_
  rw [← pmfTVDist_eq_zero_iff (P t m v) (Q t)]
  exact ⟨fun h ↦ le_antisymm h (pmfTVDist_nonneg _ _), fun h ↦ h.le⟩

end UniformPerKeyDistortionFreeness

/-! ### 5. Sequence-Level TV Bound from Uniform Per-Step TV Control (Appendix C.3) -/

section SequenceLevelTVBound

variable {n : ℕ} {M V X : Type*} [Fintype X]

/-- **Product-distribution total-variation bound**: for any independent sequence distributions
$\bigotimes_{t=1}^n P_t$ and $\bigotimes_{t=1}^n Q_t$ on $X^n$,
$d_{\mathrm{TV}}\!\left(\bigotimes_{t=1}^n P_t, \bigotimes_{t=1}^n Q_t\right) \le
1 - \prod_{t=1}^n \bigl(1 - d_{\mathrm{TV}}(P_t, Q_t)\bigr)$
(Appendix C.3, Lemma 1 `\label{lem:sequence-tv}`, lines 1290–1346). -/
theorem pmfTVDist_pi_le_one_sub_prod (P Q : Fin n → PMF X) :
    pmfTVDist (PMF.pi P) (PMF.pi Q) ≤
      1 - ∏ t : Fin n, (1 - pmfTVDist (P t) (Q t)) := by
  have hpoint : ∀ x : Fin n → X,
      (∏ t : Fin n, min (P t (x t)).toReal (Q t (x t)).toReal) ≤
        min (PMF.pi P x).toReal (PMF.pi Q x).toReal := fun x ↦ by
    have hP : (PMF.pi P x).toReal = ∏ t : Fin n, (P t (x t)).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    have hQ : (PMF.pi Q x).toReal = ∏ t : Fin n, (Q t (x t)).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    rw [hP, hQ]
    refine le_min ?_ ?_
    · exact Finset.prod_le_prod₀
        (fun t _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun t _ ↦ min_le_left _ _)
    · exact Finset.prod_le_prod₀
        (fun t _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (fun t _ ↦ min_le_right _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (x : Fin n → X) _ ↦ hpoint x
  have hprod_sum : (∏ t : Fin n, (1 - pmfTVDist (P t) (Q t))) =
      ∑ x : Fin n → X, ∏ t : Fin n, min (P t (x t)).toReal (Q t (x t)).toReal := by
    simp_rw [← sum_min_toReal_eq_one_sub_pmfTVDist]
    exact Fintype.prod_sum fun t x_t ↦ min (P t x_t).toReal (Q t x_t).toReal
  rw [← hprod_sum, sum_min_toReal_eq_one_sub_pmfTVDist] at hsum
  linarith

/-- **Lemma 1 (Sequence-level TV bound from per-step TV budgets)**:
if $d_{\mathrm{TV}}(P_t, Q_t) \le \varepsilon_t \le 1$ for every $t \in \mathrm{Fin}\,n$, then
$d_{\mathrm{TV}}\!\left(\bigotimes_{t=1}^n P_t, \bigotimes_{t=1}^n Q_t\right) \le
1 - \prod_{t=1}^n (1 - \varepsilon_t)$
(Appendix C.3, Lemma 1 `\label{lem:sequence-tv}`, lines 1249–1279). -/
theorem pmfTVDist_pi_le_of_step_le (P Q : Fin n → PMF X) {ε : Fin n → ℝ}
    (hstep : ∀ t : Fin n, pmfTVDist (P t) (Q t) ≤ ε t)
    (hε1 : ∀ t : Fin n, ε t ≤ 1) :
    pmfTVDist (PMF.pi P) (PMF.pi Q) ≤ 1 - ∏ t : Fin n, (1 - ε t) := by
  have hprod : (∏ t : Fin n, (1 - ε t)) ≤ ∏ t : Fin n, (1 - pmfTVDist (P t) (Q t)) :=
    Finset.prod_le_prod₀
      (fun t _ ↦ sub_nonneg.mpr (hε1 t))
      (fun t _ ↦ sub_le_sub_left (hstep t) 1)
  linarith [pmfTVDist_pi_le_one_sub_prod P Q]

/-- **Lemma 1 (Uniform per-step exponential TV bound)**:
if $d_{\mathrm{TV}}(P_t, Q_t) \le \varepsilon \le 1$ for all $t \in \mathrm{Fin}\,n$, then
$d_{\mathrm{TV}}\!\left(\bigotimes_{t=1}^n P_t, \bigotimes_{t=1}^n Q_t\right) \le
1 - (1 - \varepsilon)^n$
(Appendix C.3, Lemma 1 `\label{lem:sequence-tv}`, lines 1280–1285). -/
theorem pmfTVDist_pi_le_one_sub_pow (P Q : Fin n → PMF X) {ε : ℝ}
    (hstep : ∀ t : Fin n, pmfTVDist (P t) (Q t) ≤ ε) (hε1 : ε ≤ 1) :
    pmfTVDist (PMF.pi P) (PMF.pi Q) ≤ 1 - (1 - ε) ^ n := by
  refine (pmfTVDist_pi_le_of_step_le P Q hstep fun _ ↦ hε1).trans_eq ?_
  simp

/-- Bernoulli's inequality on $[0, 1]$: $1 - n \varepsilon \le (1 - \varepsilon)^n$ for
$\varepsilon \in [0, 1]$ and $n \in \mathbb{N}$
(Appendix C.3, Lemma 1 `\label{lem:sequence-tv}`, lines 1354–1358). -/
theorem one_sub_mul_le_one_sub_pow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε1)
    have hnn : 0 ≤ (k : ℝ) * (ε * ε) :=
      mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hε0 hε0)
    rw [pow_succ]
    linarith

/-- Linear upper bound $1 - (1 - \varepsilon)^n \le n \varepsilon$ for $\varepsilon \in [0, 1]$
and $n \in \mathbb{N}$ (Appendix C.3, Lemma 1 `\label{lem:sequence-tv}`, lines 1354–1363). -/
theorem one_sub_pow_le_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    1 - (1 - ε) ^ n ≤ (n : ℝ) * ε := by
  linarith [one_sub_mul_le_one_sub_pow hε0 hε1 n]

/-- **Lemma 1 (Linear sequence-level TV bound)**:
if $d_{\mathrm{TV}}(P_t, Q_t) \le \varepsilon$ for all $t \in \mathrm{Fin}\,n$, then
$d_{\mathrm{TV}}\!\left(\bigotimes_{t=1}^n P_t, \bigotimes_{t=1}^n Q_t\right) \le n \varepsilon$
(Appendix C.3, Lemma 1 `\label{lem:sequence-tv}`, lines 1280–1287). -/
theorem pmfTVDist_pi_le_mul (P Q : Fin n → PMF X) {ε : ℝ}
    (hstep : ∀ t : Fin n, pmfTVDist (P t) (Q t) ≤ ε) :
    pmfTVDist (PMF.pi P) (PMF.pi Q) ≤ (n : ℝ) * ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpi : PMF.pi P = PMF.pi Q := by
      ext x
      simp [PMF.pi_apply]
    simp [hpi]
  · rcases le_or_gt ε 1 with hε1 | hε1
    · have hε0 : 0 ≤ ε := (pmfTVDist_nonneg _ _).trans (hstep ⟨0, hn⟩)
      exact (pmfTVDist_pi_le_one_sub_pow P Q hstep hε1).trans (one_sub_pow_le_mul hε0 hε1 n)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      calc pmfTVDist (PMF.pi P) (PMF.pi Q)
          ≤ 1 := pmfTVDist_le_one _ _
        _ = 1 * 1 := (one_mul 1).symm
        _ ≤ (n : ℝ) * ε := mul_le_mul hn1 hε1.le zero_le_one (zero_le_one.trans hn1)

/-- **Corollary 1 (Uniform sequence-level TV guarantee,
exponential form)**: if $P : \mathrm{Fin}\,n \to M \to V \to \mathrm{PMF}\,X$ is uniformly per-key
$\varepsilon$-TV distortion-free with respect to $Q : \mathrm{Fin}\,n \to \mathrm{PMF}\,X$ for
$\varepsilon \le 1$, then for every message $m \in M$ and realized key sequence
$v : \mathrm{Fin}\,n \to V$,
$d_{\mathrm{TV}}\!\left(\bigotimes_{t=1}^n P_{X_t \mid M=m, V_t=v_t}, \bigotimes_{t=1}^n Q_t\right)
\le 1 - (1 - \varepsilon)^n$
(Appendix C.3, Corollary 1 `\label{cor:uniform-sequence-tv}`, lines 1366–1394). -/
theorem pmfTVDist_pi_le_one_sub_pow_of_isUniformPerKeyTVDistortionFree
    {P : Fin n → M → V → PMF X} {Q : Fin n → PMF X} {ε : ℝ}
    (hdf : IsUniformPerKeyTVDistortionFree P Q ε) (hε1 : ε ≤ 1)
    (m : M) (v : Fin n → V) :
    pmfTVDist (PMF.pi fun t ↦ P t m (v t)) (PMF.pi Q) ≤ 1 - (1 - ε) ^ n :=
  pmfTVDist_pi_le_one_sub_pow (fun t ↦ P t m (v t)) Q (fun t ↦ hdf t m (v t)) hε1

/-- **Corollary 1 (Uniform sequence-level TV guarantee,
linear form)**: if $P : \mathrm{Fin}\,n \to M \to V \to \mathrm{PMF}\,X$ is uniformly per-key
$\varepsilon$-TV distortion-free with respect to $Q : \mathrm{Fin}\,n \to \mathrm{PMF}\,X$, then
for every message $m \in M$ and realized key sequence $v : \mathrm{Fin}\,n \to V$,
$d_{\mathrm{TV}}\!\left(\bigotimes_{t=1}^n P_{X_t \mid M=m, V_t=v_t}, \bigotimes_{t=1}^n Q_t\right)
\le n \varepsilon$
(Appendix C.3, Corollary 1 `\label{cor:uniform-sequence-tv}`, lines 1366–1394). -/
theorem pmfTVDist_pi_le_mul_of_isUniformPerKeyTVDistortionFree
    {P : Fin n → M → V → PMF X} {Q : Fin n → PMF X} {ε : ℝ}
    (hdf : IsUniformPerKeyTVDistortionFree P Q ε)
    (m : M) (v : Fin n → V) :
    pmfTVDist (PMF.pi fun t ↦ P t m (v t)) (PMF.pi Q) ≤ (n : ℝ) * ε :=
  pmfTVDist_pi_le_mul (fun t ↦ P t m (v t)) Q (fun t ↦ hdf t m (v t))

/-- **Corollary 1 (Combined uniform sequence-level TV guarantee)**: under uniform per-key
$\varepsilon$-TV distortion-freeness
with $\varepsilon \le 1$, both the exact product bound $1 - (1 - \varepsilon)^n$ and the linear
bound $n \varepsilon$ hold for every message $m \in M$ and realized key sequence
$v : \mathrm{Fin}\,n \to V$
(Appendix C.3, Corollary 1 `\label{cor:uniform-sequence-tv}`, lines 1366–1394). -/
theorem pmfTVDist_pi_le_of_isUniformPerKeyTVDistortionFree
    {P : Fin n → M → V → PMF X} {Q : Fin n → PMF X} {ε : ℝ}
    (hdf : IsUniformPerKeyTVDistortionFree P Q ε) (hε1 : ε ≤ 1)
    (m : M) (v : Fin n → V) :
    pmfTVDist (PMF.pi fun t ↦ P t m (v t)) (PMF.pi Q) ≤ 1 - (1 - ε) ^ n ∧
      pmfTVDist (PMF.pi fun t ↦ P t m (v t)) (PMF.pi Q) ≤ (n : ℝ) * ε :=
  ⟨pmfTVDist_pi_le_one_sub_pow_of_isUniformPerKeyTVDistortionFree hdf hε1 m v,
    pmfTVDist_pi_le_mul_of_isUniformPerKeyTVDistortionFree hdf m v⟩

end SequenceLevelTVBound

/-! ### 6. Distortion-Freeness: Per-Key vs. On-Average (Appendix D) -/

section PerKeyVsAverageKey

variable {S M V X : Type*}

/-- Perfect distortion-freeness averaged over the secret key $S \sim P_S$:
$\mathbb{E}_{S \sim P_S}[P_{X \mid S, M=m}] = Q$ for every message $m \in M$
(Appendix D, lines 1404–1407). -/
def IsAverageKeyPerfectDistortionFree (P_S : PMF S) (P : M → S → PMF X) (Q : PMF X) : Prop :=
  ∀ m : M, channelOutputPMF P_S (P m) = Q

/-- Definitional unfolding of `IsAverageKeyPerfectDistortionFree`. -/
theorem isAverageKeyPerfectDistortionFree_def (P_S : PMF S) (P : M → S → PMF X) (Q : PMF X) :
    IsAverageKeyPerfectDistortionFree P_S P Q ↔ ∀ m : M, channelOutputPMF P_S (P m) = Q :=
  Iff.rfl

/-- Per-key perfect distortion-freeness: $P_{X \mid S=s, M=m} = Q$ for every message $m \in M$ and
realized secret key $s \in S$ (Appendix D, lines 1408–1410). -/
def IsPerKeyPerfectDistortionFree (P : M → S → PMF X) (Q : PMF X) : Prop :=
  ∀ (m : M) (s : S), P m s = Q

/-- Definitional unfolding of `IsPerKeyPerfectDistortionFree`. -/
theorem isPerKeyPerfectDistortionFree_def (P : M → S → PMF X) (Q : PMF X) :
    IsPerKeyPerfectDistortionFree P Q ↔ ∀ (m : M) (s : S), P m s = Q := Iff.rfl

/-- Per-key perfect distortion-freeness implies average-key perfect distortion-freeness under any
key distribution $P_S : \mathrm{PMF}\,S$. -/
theorem IsPerKeyPerfectDistortionFree.isAverageKeyPerfectDistortionFree
    {P : M → S → PMF X} {Q : PMF X} (h : IsPerKeyPerfectDistortionFree P Q) (P_S : PMF S) :
    IsAverageKeyPerfectDistortionFree P_S P Q := fun m ↦ by
  have hconst : P m = fun _ ↦ Q := funext (h m)
  rw [channelOutputPMF_def, hconst, PMF.bind_const]

/-- **Proposition `\label{prop:average-key-detectable}` (Claim 1: Average-key perfect
distortion-freeness of keyed identity embedding)**: when the secret key $V \sim
\mathrm{Unif}(V)$ and $P_{X \mid V=v} = \delta_v$, the key-averaged marginal distribution equals
$\mathrm{Unif}(V)$ (Appendix D.1, Proposition `\label{prop:average-key-detectable}`,
lines 1472–1473 and 1506–1516). -/
theorem channelOutputPMF_uniformFintype_pure (V : Type*) [Fintype V] [Nonempty V] :
    channelOutputPMF (PMF.uniformFintype V) PMF.pure = PMF.uniformFintype V :=
  PMF.bind_pure (PMF.uniformFintype V)

/-- For any message space $M$ and finite nonempty alphabet $V$, the keyed identity scheme
$P_{X \mid V=v, M=m} = \delta_v$ is perfectly distortion-free on average over a uniform key
$V \sim \mathrm{Unif}(V)$ with respect to $Q = \mathrm{Unif}(V)$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1472–1473). -/
theorem isAverageKeyPerfectDistortionFree_uniformFintype_pure (M V : Type*)
    [Fintype V] [Nonempty V] :
    IsAverageKeyPerfectDistortionFree (PMF.uniformFintype V)
      (fun (_ : M) (v : V) ↦ PMF.pure v) (PMF.uniformFintype V) :=
  fun _ ↦ channelOutputPMF_uniformFintype_pure V

/-- **Appendix D Proposition (Part 1)**: on the binary alphabet $\mathrm{Bool}$, the keyed identity
scheme $P_{X \mid S=s, M=m} = \delta_s$ is perfectly distortion-free on average over a uniform
secret key $S \sim \mathrm{Unif}(\mathrm{Bool})$ with respect to $Q = \mathrm{Unif}(\mathrm{Bool})$
(Appendix D, unlabelled Proposition, lines 1404–1439). -/
theorem isAverageKeyPerfectDistortionFree_bool_pure (M : Type*) :
    IsAverageKeyPerfectDistortionFree (PMF.uniformFintype Bool)
      (fun (_ : M) (s : Bool) ↦ PMF.pure s) (PMF.uniformFintype Bool) :=
  isAverageKeyPerfectDistortionFree_uniformFintype_pure M Bool

/-- **Appendix D Proposition (Part 2)**: on the binary alphabet $\mathrm{Bool}$ with a nonempty
message space $M$, the keyed identity scheme $P_{X \mid S=s, M=m} = \delta_s$ is NOT per-key
perfectly distortion-free with respect to $Q = \mathrm{Unif}(\mathrm{Bool})$, demonstrating that
average-key perfect distortion-freeness does not imply per-key perfect distortion-freeness
(Appendix D, unlabelled Proposition, lines 1404–1444). -/
theorem not_isPerKeyPerfectDistortionFree_bool_pure (M : Type*) [Nonempty M] :
    ¬ IsPerKeyPerfectDistortionFree
        (fun (_ : M) (s : Bool) ↦ PMF.pure s) (PMF.uniformFintype Bool) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  intro h
  have h0 := congrArg (fun p : PMF Bool ↦ (p false).toReal) (h m₀ true)
  norm_num [PMF.pure_apply, PMF.uniformFintype_apply] at h0

/-- **Proposition `\label{prop:average-key-detectable}` (Claim 2: Per-key total-variation
distortion)**: for any finite nonempty alphabet $V$ and realized key $v \in V$,
$d_{\mathrm{TV}}(\delta_v, \mathrm{Unif}(V)) = 1 - 1 / |V|$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1475–1477 and 1518–1542). -/
theorem pmfTVDist_pure_uniformFintype [Fintype V] [Nonempty V] (v : V) :
    pmfTVDist (PMF.pure v) (PMF.uniformFintype V) = 1 - 1 / (Fintype.card V : ℝ) := by
  classical
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hmin := sum_min_toReal_eq_one_sub_pmfTVDist (PMF.pure v) (PMF.uniformFintype V)
  rw [Finset.sum_eq_single v] at hmin
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, PMF.uniformFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at hmin
    rw [min_eq_right (inv_le_one_of_one_le₀ hcard_ge_one), ← one_div] at hmin
    linarith
  · intro x _ hxv
    simp [PMF.pure_apply, hxv]
  · intro hv
    exact False.elim (hv (Finset.mem_univ v))

/-- Joint distribution $P_{V, X}^{H_0}$ under the null hypothesis $H_0$ in Proposition
`\label{prop:average-key-detectable}`, where the secret key $V \sim \mathrm{Unif}(V)$ and token
$X \sim \mathrm{Unif}(V)$ are independent (Appendix D.1, line 1480). -/
def keyedNullJointPMF (V : Type*) [Fintype V] [Nonempty V] : PMF (V × V) :=
  channelJointPMF (PMF.uniformFintype V) (fun _ ↦ PMF.uniformFintype V)

/-- Definitional unfolding of `keyedNullJointPMF`. -/
theorem keyedNullJointPMF_def (V : Type*) [Fintype V] [Nonempty V] :
    keyedNullJointPMF V =
      channelJointPMF (PMF.uniformFintype V) (fun _ ↦ PMF.uniformFintype V) := by rfl

/-- Pointwise evaluation of `keyedNullJointPMF V` at `(v, x)` equals $|V|^{-1} \cdot |V|^{-1}$
(Appendix D.1, lines 1553–1557). -/
@[simp, grind =]
theorem keyedNullJointPMF_apply [Fintype V] [Nonempty V] (v x : V) :
    keyedNullJointPMF V (v, x) =
      (Fintype.card V : ℝ≥0∞)⁻¹ * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  simp [keyedNullJointPMF_def]

/-- Joint distribution $P_{V, X}^{H_1}$ under the watermarked hypothesis $H_1$ in Proposition
`\label{prop:average-key-detectable}`, where $V \sim \mathrm{Unif}(V)$ and $X = V$
(Appendix D.1, line 1482). -/
def keyedWatermarkedJointPMF (V : Type*) [Fintype V] [Nonempty V] : PMF (V × V) :=
  channelJointPMF (PMF.uniformFintype V) PMF.pure

/-- Definitional unfolding of `keyedWatermarkedJointPMF`. -/
theorem keyedWatermarkedJointPMF_def (V : Type*) [Fintype V] [Nonempty V] :
    keyedWatermarkedJointPMF V =
      channelJointPMF (PMF.uniformFintype V) PMF.pure := by rfl

/-- Pointwise evaluation of `keyedWatermarkedJointPMF V` at `(v, x)` equals $|V|^{-1}$ on the
diagonal $x = v$ and $0$ off the diagonal (Appendix D.1, lines 1545–1552). -/
@[simp, grind =]
theorem keyedWatermarkedJointPMF_apply [Fintype V] [Nonempty V] [DecidableEq V] (v x : V) :
    keyedWatermarkedJointPMF V (v, x) =
      if x = v then (Fintype.card V : ℝ≥0∞)⁻¹ else 0 := by
  rw [keyedWatermarkedJointPMF_def, channelJointPMF_apply, PMF.uniformFintype_apply,
    PMF.pure_apply]
  split_ifs <;> simp

/-- **Proposition `\label{prop:average-key-detectable}` (Claim 3a: Joint total-variation distance
between $H_1$ and $H_0$)**: when the detector observes both the token $X$ and the realized key $V$,
$d_{\mathrm{TV}}(P_{V, X}^{H_1}, P_{V, X}^{H_0}) = 1 - 1 / |V|$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1479–1486 and 1544–1604). -/
theorem pmfTVDist_keyedWatermarkedJointPMF_keyedNullJointPMF
    (V : Type*) [Fintype V] [Nonempty V] :
    pmfTVDist (keyedWatermarkedJointPMF V) (keyedNullJointPMF V) =
      1 - 1 / (Fintype.card V : ℝ) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ge_one : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hinv_le_one : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN_ge_one
  have hsq_le : N⁻¹ * N⁻¹ ≤ N⁻¹ := by
    nlinarith [inv_pos.mpr hN_pos]
  have hmin := sum_min_toReal_eq_one_sub_pmfTVDist
    (keyedWatermarkedJointPMF V) (keyedNullJointPMF V)
  rw [Fintype.sum_prod_type] at hmin
  have hrow : ∀ v : V,
      (∑ x : V, min (keyedWatermarkedJointPMF V (v, x)).toReal
        (keyedNullJointPMF V (v, x)).toReal) = N⁻¹ * N⁻¹ := fun v ↦ by
    rw [Finset.sum_eq_single v]
    · simp only [keyedWatermarkedJointPMF_apply, ite_true, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, keyedNullJointPMF_apply, ENNReal.toReal_mul]
      exact min_eq_right hsq_le
    · intro x _ hxv
      simp only [keyedWatermarkedJointPMF_apply, ite_eq_right hxv, ENNReal.toReal_zero]
      exact min_eq_left ENNReal.toReal_nonneg
    · intro hv
      exact False.elim (hv (Finset.mem_univ v))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmin
  have hcancel : N * (N⁻¹ * N⁻¹) = 1 / N := by
    field_simp [hN_pos.ne']
  linarith

/-- Keyed diagonal coincidence detector $\Phi(v, x) = \mathbf{1}\{v = x\}$ testing whether the
observed token matches the realized key symbol (Appendix D.1, Proposition
`\label{prop:average-key-detectable}`, line 1488). -/
def keyedDiagonalTest [DecidableEq V] (p : V × V) : Bool :=
  decide (p.1 = p.2)

/-- Definitional unfolding of `keyedDiagonalTest`. -/
theorem keyedDiagonalTest_def [DecidableEq V] (p : V × V) :
    keyedDiagonalTest p = decide (p.1 = p.2) := by rfl

/-- Under the watermarked joint law $H_1$, the diagonal coincidence detector accepts with
probability $1$: $\Pr_{H_1}[\Phi(V, X) = 1] = 1$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1491 and 1609–1612). -/
theorem sum_toReal_keyedWatermarkedJointPMF_keyedDiagonalTest
    (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] :
    (∑ p : V × V with keyedDiagonalTest p = true,
      (keyedWatermarkedJointPMF V p).toReal) = 1 := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : ∀ v : V,
      (∑ x : V, if keyedDiagonalTest (v, x) = true then
        (keyedWatermarkedJointPMF V (v, x)).toReal else 0) = N⁻¹ := fun v ↦ by
    rw [Finset.sum_eq_single v]
    · simp [keyedDiagonalTest_def, N]
    · intro x _ hxv
      simp [keyedDiagonalTest_def, Ne.symm hxv]
    · intro hv
      exact False.elim (hv (Finset.mem_univ v))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hN_pos.ne'

/-- Under the null joint law $H_0$, the diagonal coincidence detector accepts with probability
$1 / |V|$: $\Pr_{H_0}[\Phi(V, X) = 1] = 1 / |V|$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1493 and 1613–1622). -/
theorem sum_toReal_keyedNullJointPMF_keyedDiagonalTest
    (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] :
    (∑ p : V × V with keyedDiagonalTest p = true,
      (keyedNullJointPMF V p).toReal) = 1 / (Fintype.card V : ℝ) := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : ∀ v : V,
      (∑ x : V, if keyedDiagonalTest (v, x) = true then
        (keyedNullJointPMF V (v, x)).toReal else 0) = N⁻¹ * N⁻¹ := fun v ↦ by
    rw [Finset.sum_eq_single v]
    · simp [keyedDiagonalTest_def, N]
    · intro x _ hxv
      simp [keyedDiagonalTest_def, Ne.symm hxv]
    · intro hv
      exact False.elim (hv (Finset.mem_univ v))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change N * (N⁻¹ * N⁻¹) = 1 / N
  field_simp [hN_pos.ne']

/-- **Proposition `\label{prop:average-key-detectable}` (Claim 3b: Distinguishing advantage of the
diagonal coincidence detector)**: the deterministic test $\Phi(v, x) = \mathbf{1}\{v = x\}$ achieves
distinguishing advantage $1 - 1 / |V|$ between $H_1$ and $H_0$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1487–1495 and 1605–1627). -/
theorem distinguishingAdvantage_keyedDiagonalTest
    (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] :
    distinguishingAdvantage
        (keyedWatermarkedJointPMF V) (keyedNullJointPMF V) keyedDiagonalTest =
      1 - 1 / (Fintype.card V : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [distinguishingAdvantage_eq_abs_sum,
    sum_toReal_keyedWatermarkedJointPMF_keyedDiagonalTest,
    sum_toReal_keyedNullJointPMF_keyedDiagonalTest,
    abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hcard_ge_one hcard_pos.le))]

/-- **Proposition `\label{prop:average-key-detectable}` (Claim 4: Arbitrarily large keyed detection
advantage exceeding any per-key budget $\varepsilon < 1$)**: for every $\varepsilon < 1$, there
exists an alphabet size $N \ge 2$ such that on $\mathrm{Fin}\,N$, the keyed identity scheme
$P_{X \mid V=v, M=m} = \delta_v$ is perfectly distortion-free on average over a uniform secret key
$V \sim \mathrm{Unif}(\mathrm{Fin}\,N)$, yet its keyed diagonal-test distinguishing advantage
satisfies $\mathrm{Adv}_{H_1, H_0}(\Phi) = 1 - 1 / N > \varepsilon$
(Appendix D.1, Proposition `\label{prop:average-key-detectable}`, lines 1497–1503). -/
theorem exists_averageKeyDistortionFree_keyedDetectionAdv_gt
    (M : Type*) {ε : ℝ} (hε : ε < 1) :
    ∃ (N : ℕ) (_ : NeZero N),
      2 ≤ N ∧
      IsAverageKeyPerfectDistortionFree (PMF.uniformFintype (Fin N))
        (fun (_ : M) (v : Fin N) ↦ PMF.pure v) (PMF.uniformFintype (Fin N)) ∧
      ε < distinguishingAdvantage
        (keyedWatermarkedJointPMF (Fin N)) (keyedNullJointPMF (Fin N)) keyedDiagonalTest := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ε))
  let N : ℕ := max k 2
  have hN2 : 2 ≤ N := le_max_right k 2
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, inferInstance, hN2,
    isAverageKeyPerfectDistortionFree_uniformFintype_pure M (Fin N), ?_⟩
  rw [distinguishingAdvantage_keyedDiagonalTest, Fintype.card_fin]
  have hN_gt : 1 / (1 - ε) < (N : ℝ) :=
    hk.trans_le (Nat.cast_le.mpr (le_max_left k 2))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt : 1 / (N : ℝ) < 1 - ε := by
    rw [div_lt_iff₀ hN_pos]
    linarith [(div_lt_iff₀ h1ε).mp hN_gt]
  linarith

end PerKeyVsAverageKey

end Papers.arxiv_2610_05712

end
