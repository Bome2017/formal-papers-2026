module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis",
arXiv:2608.17305 (v1), https://arxiv.org/abs/2608.17305v1. Original paper copyright (c) 2026
Hassan Tavakoli, Thinh Nguyen, and Bella Bose, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_17305.BinaryChannels
public import Papers.arxiv_2608_17305.RatioExpansion

/-!
# Chi-Squared Geometry for DMCs: Binary Asymmetric Channel Phase Diagram

Formalization of Section IV.C of Tavakoli, Nguyen, and Bose, *"Chi-Squared
Geometry for Robust Finite-Blocklength Information and Dispersion Analysis"* (`arXiv:2608.17305v1`):

1. **Binary asymmetric channel $\mathrm{BAC}(p, b)$ and specializations**:
   uses canonical `InformationTheory.binaryAsymmetricChannel` (which reduces to
   `binarySymmetricChannel` on the diagonal $b = p$ via `binaryAsymmetricChannel_diag`) and its
   reduction to `zChannel` on the axis $p = 0$ (`binaryAsymmetricChannel_zero_left_eq_zChannel`).
2. **Closed-form mutual information, $\chi^2$, column means, conditional variances, within/between
   dispersion components, and phase boundary**: Theorem 4 formulas for $s_0, s_1, I, \chi^2,
   \mu_0, \mu_1, \sigma_0^2,
   \sigma_1^2, W(p, b), B(p, b)$, the phase boundary `bacPhaseBoundary`, vanishing of
   `bacBetweenDispersion` on the BSC diagonal $b = p$, behavior along the noiseless-output axes
   $p = 0$ and $b = 0$, continuity of $W$ and $B$ on $(0, 1)^2$, strict within-column dominance
   $B(p, p) < W(p, p)$ off $p = 1 / 2$ and on an open square around $(p, p)$
   (`exists_nhds_bsc_diag_within_gt_between`), existence of a strictly between-column-dominant
   interior point $W(p, b) < B(p, b)$, and non-vacuity `bacPhaseBoundary_nonempty` via the
   intermediate value theorem.
3. **Compiling counterexamples for Theorem 4 display discrepancies**:
   `toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false_ne_swapped` (for the
   swapped marginal display $s_0 = \bar b$),
   `colMean_uniformFintype_binaryAsymmetricChannel_ne_unnormalized` and
   `colMean_uniformFintype_binaryAsymmetricChannel_ne_swapped_unnormalized` (for the unnormalized
   `/ 1` column-mean displays, with both $s_0$ and literal $\bar b$), and
   `bacWithinDispersion_zero_half_ne_zero` (showing that $p = 0, b = \varepsilon$ gives the
   Z-channel with strictly positive within-column dispersion $W(0, \varepsilon) > 0$).

## Main declarations

- `Papers.arxiv_2608_17305.binaryAsymmetricChannel_zero_left_eq_zChannel`.
- `Papers.arxiv_2608_17305.toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false`,
  `Papers.arxiv_2608_17305.toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true`,
  `Papers.arxiv_2608_17305.natMutualInfo_uniformFintype_binaryAsymmetricChannel`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo_uniformFintype_binaryAsymmetricChannel`,
  `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryAsymmetricChannel_false`,
  `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryAsymmetricChannel_true`,
  `Papers.arxiv_2608_17305.colInfoVar_uniformFintype_binaryAsymmetricChannel_false`,
  `Papers.arxiv_2608_17305.colInfoVar_uniformFintype_binaryAsymmetricChannel_true`.
- `Papers.arxiv_2608_17305.bacMutualInfo`, `Papers.arxiv_2608_17305.bacColMeanFalse`,
  `Papers.arxiv_2608_17305.bacColMeanTrue`, `Papers.arxiv_2608_17305.bacWithinDispersion`,
  `Papers.arxiv_2608_17305.bacBetweenDispersion`, `Papers.arxiv_2608_17305.bacPhaseBoundary`,
  `Papers.arxiv_2608_17305.withinColDispersion_uniformFintype_binaryAsymmetricChannel`,
  `Papers.arxiv_2608_17305.betweenColDispersion_uniformFintype_binaryAsymmetricChannel`,
  `Papers.arxiv_2608_17305.channelDispersion_uniformFintype_binaryAsymmetricChannel`,
  `Papers.arxiv_2608_17305.bacBetweenDispersion_self`,
  `Papers.arxiv_2608_17305.bacWithinDispersion_self`.
- `Papers.arxiv_2608_17305.continuousOn_bacWithinDispersion`,
  `Papers.arxiv_2608_17305.continuousOn_bacBetweenDispersion`,
  `Papers.arxiv_2608_17305.bacBetweenDispersion_lt_bacWithinDispersion_self`,
  `Papers.arxiv_2608_17305.exists_nhds_bsc_diag_within_gt_between`,
  `Papers.arxiv_2608_17305.exists_bacWithinDispersion_lt_bacBetweenDispersion`,
  `Papers.arxiv_2608_17305.bacPhaseBoundary_nonempty`.
- Errata counterexamples (in `Papers.arxiv_2608_17305`):
  `toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false_ne_swapped`,
  `colMean_uniformFintype_binaryAsymmetricChannel_ne_unnormalized`,
  `colMean_uniformFintype_binaryAsymmetricChannel_ne_swapped_unnormalized`,
  `bacWithinDispersion_zero_left_pos`,
  `bacWithinDispersion_zero_half_ne_zero`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section IV.C:
  - `\label{thm:bac}`, `\label{rem:phase}`:
    `binaryAsymmetricChannel_zero_left_eq_zChannel`,
    `toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false`,
    `toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true`,
    `toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false_ne_swapped`,
    `natMutualInfo_uniformFintype_binaryAsymmetricChannel`,
    `natMutualInfo_uniformFintype_binaryAsymmetricChannel'`,
    `chiSqMutualInfo_uniformFintype_binaryAsymmetricChannel`,
    `colMean_uniformFintype_binaryAsymmetricChannel_false`,
    `colMean_uniformFintype_binaryAsymmetricChannel_true`,
    `colInfoVar_uniformFintype_binaryAsymmetricChannel_false`,
    `colInfoVar_uniformFintype_binaryAsymmetricChannel_true`,
    `bacMutualInfo`, `bacColMeanFalse`, `bacColMeanTrue`, `bacWithinDispersion`,
    `bacBetweenDispersion`, `bacPhaseBoundary`,
    `withinColDispersion_uniformFintype_binaryAsymmetricChannel`,
    `betweenColDispersion_uniformFintype_binaryAsymmetricChannel`,
    `channelDispersion_uniformFintype_binaryAsymmetricChannel`, `bacBetweenDispersion_self`,
    `bacWithinDispersion_self`, `bacWithinDispersion_zero_left`,
    `bacWithinDispersion_zero_right`, `continuousOn_bacWithinDispersion`,
    `continuousOn_bacBetweenDispersion`, `bacBetweenDispersion_lt_bacWithinDispersion_self`,
    `exists_nhds_bsc_diag_within_gt_between`,
    `exists_bacWithinDispersion_lt_bacBetweenDispersion`, `bacPhaseBoundary_nonempty`,
    `colMean_uniformFintype_binaryAsymmetricChannel_ne_unnormalized`,
    `colMean_uniformFintype_binaryAsymmetricChannel_ne_swapped_unnormalized`,
    `bacWithinDispersion_zero_left_pos`, `bacWithinDispersion_zero_half_ne_zero`.

## Formalization Notes

- In Theorem 4, the opening sentence defines $\bar p = (1 - p + b) / 2$ and
  $\bar b = (p + 1 - b) / 2 = 1 - \bar p$ and then writes $s_0 = \bar b$, $s_1 = \bar p$, whereas
  column $0$ has transitions $1 - p$ and $b$ so its output marginal under uniform input is
  $s_0 = (1 - p + b) / 2$ and column $1$ has output marginal $s_1 = (p + 1 - b) / 2$ (as used in
  the proof of Theorem 4, which writes $2 \bar b = 1 - p + b$ for the column-$0$ marginal;
  disproved at $(p, b) = (1 / 5, 2 / 5)$ by
  `toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false_ne_swapped`).
- Also in Theorem 4, the displayed expressions for $\mu_0$ and $\mu_1$ write
  $((1 - p)\ln((1 - p) / s_0) + b\ln(b / s_0)) / 1$ and
  $(p\ln(p / s_1) + (1 - b)\ln((1 - b) / s_1)) / 1$ with denominator $1$ (which equals
  $2\,\mathrm{JG}_0 = 2 s_0 \mu_0$ and $2\,\mathrm{JG}_1 = 2 s_1 \mu_1$) instead of the true
  posterior expectations dividing by $2 s_0 = 1 - p + b$ and $2 s_1 = p + 1 - b$ respectively
  (`colMean_uniformFintype_binaryAsymmetricChannel_false`,
  `colMean_uniformFintype_binaryAsymmetricChannel_true`, and the concrete counterexamples
  `colMean_uniformFintype_binaryAsymmetricChannel_ne_unnormalized` and
  `colMean_uniformFintype_binaryAsymmetricChannel_ne_swapped_unnormalized` at
  $(p, b) = (1 / 5, 2 / 5)$).
- At the end of Theorem 4, the text states that the BEC corresponds to
  $p = 0, b = \varepsilon$ (or $p = \varepsilon, b = 0$), where $W \equiv 0$. A $2 \times 2$
  channel with $p = 0, b = \varepsilon \in (0, 1)$ is instead the Z-channel $Z(\varepsilon)$, whose
  within-column dispersion is $W(0, \varepsilon) = \frac{\varepsilon}{2(1 + \varepsilon)}
  (\ln \varepsilon)^2 > 0$ (`bacWithinDispersion_zero_left`, `bacWithinDispersion_zero_left_pos`,
  `bacWithinDispersion_zero_half_ne_zero`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_17305

/-! ### 1. BAC dispersion components, phase boundary, and errata repairs (Section IV.C) -/

section BinaryAsymmetricChannelDispersion

/-- On the axis $p = 0$, `InformationTheory.binaryAsymmetricChannel 0 q` equals `zChannel q`. -/
theorem binaryAsymmetricChannel_zero_left_eq_zChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryAsymmetricChannel 0 q le_rfl zero_le_one hq0 hq1 = zChannel q hq0 hq1 := rfl

/-- **Theorem 4**: under uniform input, output `false` ($y_0$) of
`binaryAsymmetricChannel p b` has marginal probability $s_0 = (1 - p + b) / 2$. -/
theorem toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false (p b : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1) false).toReal = (1 - p + b) / 2 := by
  rw [toReal_channelOutputPMF_uniformFintype_bool]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp

/-- **Theorem 4**: under uniform input, output `true` ($y_1$) of
`binaryAsymmetricChannel p b` has marginal probability $s_1 = (p + 1 - b) / 2$. -/
theorem toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true (p b : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1) true).toReal = (p + 1 - b) / 2 := by
  rw [toReal_channelOutputPMF_uniformFintype_bool]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp
  ring

/-- **Compiling errata counterexample**: at $(p, b) = (1 / 5, 2 / 5) \in
(0, 1)^2$, the output marginal at `false` ($y_0$) is $s_0 = (1 - p + b) / 2 = 3 / 5$, which
disagrees with the swapped expression $(p + 1 - b) / 2 = 2 / 5$ written as $s_0 = \bar b$ in the
opening sentence of Theorem 4. -/
theorem toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false_ne_swapped :
    let p : ℝ := 1 / 5
    let b : ℝ := 2 / 5
    let W := InformationTheory.binaryAsymmetricChannel p b
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (channelOutputPMF (PMF.uniformFintype Bool) W false).toReal ≠ (p + 1 - b) / 2 := by
  dsimp only
  rw [toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false]
  norm_num

/-- Conditional output Shannon entropy of row `false` ($x_0$) of `binaryAsymmetricChannel p b`. -/
theorem pmfShannonEntropyReal_binaryAsymmetricChannel_false (p b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    pmfShannonEntropyReal (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1 false) =
      Real.binEntropy p := by
  rw [pmfShannonEntropyReal_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp

/-- Conditional output Shannon entropy of row `true` ($x_1$) of `binaryAsymmetricChannel p b`. -/
theorem pmfShannonEntropyReal_binaryAsymmetricChannel_true (p b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    pmfShannonEntropyReal (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1 true) =
      Real.binEntropy b := by
  rw [pmfShannonEntropyReal_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp [add_comm]

/-- **Theorem 4**: for `binaryAsymmetricChannel p b hp0 hp1 hb0 hb1` with
uniform input,
$$I(X; Y) = h_b\!\left(\frac{p + 1 - b}{2}\right) - \frac{1}{2} h_b(p) - \frac{1}{2} h_b(b).$$ -/
theorem natMutualInfo_uniformFintype_binaryAsymmetricChannel (p b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    natMutualInfo (PMF.uniformFintype Bool) (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1) =
      Real.binEntropy ((p + 1 - b) / 2) - (1 / 2) * Real.binEntropy p -
        (1 / 2) * Real.binEntropy b := by
  rw [natMutualInfo_eq_sub_pmfShannonEntropyReal]
  have hout : pmfShannonEntropyReal
      (channelOutputPMF (PMF.uniformFintype Bool)
        (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1)) =
      Real.binEntropy ((p + 1 - b) / 2) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
      toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true,
      toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (p + 1 - b) / 2 = (1 - p + b) / 2 by ring]
  rw [hout, Fintype.sum_bool,
    pmfShannonEntropyReal_binaryAsymmetricChannel_true,
    pmfShannonEntropyReal_binaryAsymmetricChannel_false]
  simp [PMF.uniformFintype_apply, Fintype.card_bool]
  ring

/-- Symmetry variant of `natMutualInfo_uniformFintype_binaryAsymmetricChannel` in terms of
$s_0 = (1 - p + b) / 2 = 1 - (p + 1 - b) / 2$. -/
theorem natMutualInfo_uniformFintype_binaryAsymmetricChannel' (p b : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    natMutualInfo (PMF.uniformFintype Bool) (binaryAsymmetricChannel p b hp0 hp1 hb0 hb1) =
      Real.binEntropy ((1 - p + b) / 2) - (1 / 2) * Real.binEntropy p -
        (1 / 2) * Real.binEntropy b := by
  rw [natMutualInfo_uniformFintype_binaryAsymmetricChannel,
    show (1 - p + b) / 2 = 1 - (p + 1 - b) / 2 by ring, Real.binEntropy_one_sub]

/-- **Theorem 4**: for `binaryAsymmetricChannel p b` ($p, b \in (0, 1)$) with
uniform input,
$$\chi^2(X; Y) = \frac{(1 - p - b)^2}{4 \cdot \frac{p + 1 - b}{2} \cdot \frac{1 - p + b}{2}}.$$ -/
theorem chiSqMutualInfo_uniformFintype_binaryAsymmetricChannel {p b : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    chiSqMutualInfo (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0.le hp1.le hb0.le hb1.le) =
      (1 - p - b) ^ 2 / (4 * ((p + 1 - b) / 2) * ((1 - p + b) / 2)) := by
  have hs0 : 1 - p + b ≠ 0 := by linarith
  have hs1 : p + 1 - b ≠ 0 := by linarith
  rw [chiSqMutualInfo_def, Fintype.sum_bool,
    colVar_uniformFintype_bool, colVar_uniformFintype_bool,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp only [↓reduceIte, Bool.false_eq_true]
  field_simp [hs0, hs1]
  ring

/-- **Theorem 4 (`\label{thm:bac}`, errata-corrected column-$0$ mean)**: for
`binaryAsymmetricChannel p b` ($p < 1$, $b > 0$) with uniform input,
$$\mu_0 = \frac{(1 - p)\ln\frac{1 - p}{(1 - p + b)/2} + b\ln\frac{b}{(1 - p + b)/2}}{1 - p + b}.$$
-/
theorem colMean_uniformFintype_binaryAsymmetricChannel_false {p b : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    colMean (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0 hp1.le hb0.le hb1) false =
      ((1 - p) * Real.log ((1 - p) / ((1 - p + b) / 2)) +
        b * Real.log (b / ((1 - p + b) / 2))) / (1 - p + b) := by
  have h := colMean_uniformFintype_bool
    (binaryAsymmetricChannel p b hp0 hp1.le hb0.le hb1) false (by
      simp_rw [toReal_binaryAsymmetricChannel_apply]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith)
  dsimp only at h
  rw [h]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp

/-- **Theorem 4 (`\label{thm:bac}`, errata-corrected column-$1$ mean)**: for
`binaryAsymmetricChannel p b` ($p > 0$, $b < 1$) with uniform input,
$$\mu_1 = \frac{p\ln\frac{p}{(p + 1 - b)/2} + (1 - b)\ln\frac{1 - b}{(p + 1 - b)/2}}{p + 1 - b}.$$
-/
theorem colMean_uniformFintype_binaryAsymmetricChannel_true {p b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    colMean (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0.le hp1 hb0 hb1.le) true =
      (p * Real.log (p / ((p + 1 - b) / 2)) +
        (1 - b) * Real.log ((1 - b) / ((p + 1 - b) / 2))) / (p + 1 - b) := by
  have h := colMean_uniformFintype_bool
    (binaryAsymmetricChannel p b hp0.le hp1 hb0 hb1.le) true (by
      simp_rw [toReal_binaryAsymmetricChannel_apply]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith)
  dsimp only at h
  rw [h]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp [add_sub_assoc]

/-- **Compiling errata counterexample**: at $(p, b) = (1 / 5, 2 / 5) \in
(0, 1)^2$, the column-$0$ mean `colMean (PMF.uniformFintype Bool) (binaryAsymmetricChannel p b ...)
false` strictly disagrees with the unnormalized `/ 1` expression
$((1 - p)\ln((1 - p) / s_0) + b\ln(b / s_0)) / 1$ displayed in Theorem 4. -/
theorem colMean_uniformFintype_binaryAsymmetricChannel_ne_unnormalized :
    let p : ℝ := 1 / 5
    let b : ℝ := 2 / 5
    let s₀ : ℝ := (1 - p + b) / 2
    let W := binaryAsymmetricChannel p b (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    colMean (PMF.uniformFintype Bool) W false ≠
      ((1 - p) * Real.log ((1 - p) / s₀) + b * Real.log (b / s₀)) / 1 := by
  dsimp only
  have hmean := colMean_uniformFintype_binaryAsymmetricChannel_false
    (p := 1 / 5) (b := 2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hout : channelOutputPMF (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel (1 / 5) (2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) false ≠ 0 := by
    intro h0
    have htr : (channelOutputPMF (PMF.uniformFintype Bool)
        (binaryAsymmetricChannel (1 / 5) (2 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)) false).toReal = 3 / 5 := by
      rw [toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false]
      norm_num
    rw [h0, ENNReal.toReal_zero] at htr
    norm_num at htr
  have htv : colTV (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel (1 / 5) (2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) false = 1 / 6 := by
    rw [colTV_def, Fintype.sum_bool]
    simp_rw [posteriorWeight_def,
      toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false,
      toReal_binaryAsymmetricChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool]
    norm_num
  have hpinsker := two_mul_colTV_sq_le_colMean (PMF.uniformFintype Bool)
    (binaryAsymmetricChannel (1 / 5) (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) false hout
  have hden : (1 - (1 / 5 : ℝ) + 2 / 5) = 6 / 5 := by norm_num
  rw [htv, hmean, hden] at hpinsker
  intro hcontra
  rw [hmean, hden] at hcontra
  linarith

/-- **Compiling errata counterexample (`\label{thm:bac}`, literal display with $\bar b$)**:
at $(p, b) = (1 / 5, 2 / 5) \in (0, 1)^2$ with $\bar b = (p + 1 - b) / 2$, `colMean` at `false`
strictly disagrees with $((1 - p)\ln((1 - p) / \bar b) + b\ln(b / \bar b)) / 1$. -/
theorem colMean_uniformFintype_binaryAsymmetricChannel_ne_swapped_unnormalized :
    let p : ℝ := 1 / 5
    let b : ℝ := 2 / 5
    let bbar : ℝ := (p + 1 - b) / 2
    let W := binaryAsymmetricChannel p b (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    colMean (PMF.uniformFintype Bool) W false ≠
      ((1 - p) * Real.log ((1 - p) / bbar) + b * Real.log (b / bbar)) / 1 := by
  dsimp only
  have hmean := colMean_uniformFintype_binaryAsymmetricChannel_false
    (p := 1 / 5) (b := 2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_hi : Real.log ((1 - (1 / 5 : ℝ)) / ((1 - 1 / 5 + 2 / 5) / 2)) ≤ 1 / 3 := by
    have harg : (1 - (1 / 5 : ℝ)) / ((1 - 1 / 5 + 2 / 5) / 2) = 4 / 3 := by norm_num
    rw [harg]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hlog_lo : Real.log ((2 / 5 : ℝ) / ((1 - 1 / 5 + 2 / 5) / 2)) ≤ -(1 / 3) := by
    have harg : (2 / 5 : ℝ) / ((1 - 1 / 5 + 2 / 5) / 2) = 2 / 3 := by norm_num
    rw [harg]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  have hlhs_le : colMean (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel (1 / 5) (2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) false ≤ 1 / 9 := by
    rw [hmean]
    have hden : (1 - (1 / 5 : ℝ) + 2 / 5) = 6 / 5 := by norm_num
    rw [hden]
    linarith
  have hrhs_eq :
      ((1 - (1 / 5 : ℝ)) * Real.log ((1 - 1 / 5) / ((1 / 5 + 1 - 2 / 5) / 2)) +
        (2 / 5 : ℝ) * Real.log ((2 / 5) / ((1 / 5 + 1 - 2 / 5) / 2))) / 1 =
      (4 / 5 : ℝ) * Real.log 2 := by
    have h1 : (1 - (1 / 5 : ℝ)) / ((1 / 5 + 1 - 2 / 5) / 2) = 2 := by norm_num
    have h2 : (2 / 5 : ℝ) / ((1 / 5 + 1 - 2 / 5) / 2) = 1 := by norm_num
    rw [h1, h2, Real.log_one]
    ring
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
  intro hcontra
  rw [hrhs_eq] at hcontra
  linarith

/-- **Theorem 4 (`\label{thm:bac}`, column-$0$ conditional information variance)**: for
`binaryAsymmetricChannel p b` ($p < 1$, $b > 0$) with uniform input,
$$\sigma_0^2 = \frac{(1 - p)b}{(1 - p + b)^2}\left(\ln\frac{1 - p}{b}\right)^2.$$ -/
theorem colInfoVar_uniformFintype_binaryAsymmetricChannel_false {p b : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    colInfoVar (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0 hp1.le hb0.le hb1) false =
      (1 - p) * b / (1 - p + b) ^ 2 * (Real.log ((1 - p) / b)) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h := colInfoVar_uniformFintype_bool
    (binaryAsymmetricChannel p b hp0 hp1.le hb0.le hb1) false
    (by rw [toReal_binaryAsymmetricChannel_apply]; exact h1p)
    (by rw [toReal_binaryAsymmetricChannel_apply]; exact hb0)
  dsimp only at h
  rw [h]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp

/-- **Theorem 4 (`\label{thm:bac}`, column-$1$ conditional information variance)**: for
`binaryAsymmetricChannel p b` ($p > 0$, $b < 1$) with uniform input,
$$\sigma_1^2 = \frac{p(1 - b)}{(p + 1 - b)^2}\left(\ln\frac{1 - b}{p}\right)^2.$$ -/
theorem colInfoVar_uniformFintype_binaryAsymmetricChannel_true {p b : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    colInfoVar (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0.le hp1 hb0 hb1.le) true =
      p * (1 - b) / (p + 1 - b) ^ 2 * (Real.log ((1 - b) / p)) ^ 2 := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have h := colInfoVar_uniformFintype_bool
    (binaryAsymmetricChannel p b hp0.le hp1 hb0 hb1.le) true
    (by rw [toReal_binaryAsymmetricChannel_apply]; exact hp0)
    (by rw [toReal_binaryAsymmetricChannel_apply]; exact h1b)
  dsimp only at h
  rw [h]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hlog : Real.log (p / (1 - b)) = -Real.log ((1 - b) / p) := by
    rw [Real.log_div hp0.ne' h1b.ne', Real.log_div h1b.ne' hp0.ne']
    ring
  rw [hlog, add_sub_assoc]
  ring

/-- Closed-form nat mutual information $I(p, b) = h_b((p + 1 - b)/2) - \frac{1}{2} h_b(p) -
\frac{1}{2} h_b(b)$ of $\mathrm{BAC}(p, b)$ under uniform input. -/
def bacMutualInfo (p b : ℝ) : ℝ :=
  Real.binEntropy ((p + 1 - b) / 2) - (1 / 2) * Real.binEntropy p - (1 / 2) * Real.binEntropy b

lemma bacMutualInfo_def (p b : ℝ) :
    bacMutualInfo p b =
      Real.binEntropy ((p + 1 - b) / 2) - (1 / 2) * Real.binEntropy p -
        (1 / 2) * Real.binEntropy b := rfl

/-- Closed-form column-$0$ mean $\mu_0(p, b)$ of $\mathrm{BAC}(p, b)$ under uniform input. -/
def bacColMeanFalse (p b : ℝ) : ℝ :=
  ((1 - p) * Real.log ((1 - p) / ((1 - p + b) / 2)) +
    b * Real.log (b / ((1 - p + b) / 2))) / (1 - p + b)

lemma bacColMeanFalse_def (p b : ℝ) :
    bacColMeanFalse p b =
      ((1 - p) * Real.log ((1 - p) / ((1 - p + b) / 2)) +
        b * Real.log (b / ((1 - p + b) / 2))) / (1 - p + b) := rfl

/-- Closed-form column-$1$ mean $\mu_1(p, b)$ of $\mathrm{BAC}(p, b)$ under uniform input. -/
def bacColMeanTrue (p b : ℝ) : ℝ :=
  (p * Real.log (p / ((p + 1 - b) / 2)) +
    (1 - b) * Real.log ((1 - b) / ((p + 1 - b) / 2))) / (p + 1 - b)

lemma bacColMeanTrue_def (p b : ℝ) :
    bacColMeanTrue p b =
      (p * Real.log (p / ((p + 1 - b) / 2)) +
        (1 - b) * Real.log ((1 - b) / ((p + 1 - b) / 2))) / (p + 1 - b) := rfl

/-- Within-column dispersion function
$W(p, b) = s_0\,\sigma_0^2 + s_1\,\sigma_1^2$ of $\mathrm{BAC}(p, b)$ under uniform input. -/
def bacWithinDispersion (p b : ℝ) : ℝ :=
  ((1 - p + b) / 2) * ((1 - p) * b / (1 - p + b) ^ 2 * (Real.log ((1 - p) / b)) ^ 2) +
    ((p + 1 - b) / 2) * (p * (1 - b) / (p + 1 - b) ^ 2 * (Real.log ((1 - b) / p)) ^ 2)

lemma bacWithinDispersion_def (p b : ℝ) :
    bacWithinDispersion p b =
      ((1 - p + b) / 2) * ((1 - p) * b / (1 - p + b) ^ 2 * (Real.log ((1 - p) / b)) ^ 2) +
        ((p + 1 - b) / 2) * (p * (1 - b) / (p + 1 - b) ^ 2 * (Real.log ((1 - b) / p)) ^ 2) := rfl

/-- Between-column dispersion function
$B(p, b) = s_0(\mu_0 - I)^2 + s_1(\mu_1 - I)^2$ of $\mathrm{BAC}(p, b)$ under uniform input. -/
def bacBetweenDispersion (p b : ℝ) : ℝ :=
  ((1 - p + b) / 2) * (bacColMeanFalse p b - bacMutualInfo p b) ^ 2 +
    ((p + 1 - b) / 2) * (bacColMeanTrue p b - bacMutualInfo p b) ^ 2

lemma bacBetweenDispersion_def (p b : ℝ) :
    bacBetweenDispersion p b =
      ((1 - p + b) / 2) * (bacColMeanFalse p b - bacMutualInfo p b) ^ 2 +
        ((p + 1 - b) / 2) * (bacColMeanTrue p b - bacMutualInfo p b) ^ 2 := rfl

/-- **Theorem 4**: the BAC dispersion phase
boundary $\mathcal{C} = \{(p, b) \in (0, 1)^2 : W(p, b) = B(p, b)\}$ separating the
within-column-dominant ($W > B$) and between-column-dominant ($B > W$) regimes. -/
def bacPhaseBoundary : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1 ∧
    bacWithinDispersion z.1 z.2 = bacBetweenDispersion z.1 z.2}

lemma bacPhaseBoundary_def :
    bacPhaseBoundary =
      {z : ℝ × ℝ | z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1 ∧
        bacWithinDispersion z.1 z.2 = bacBetweenDispersion z.1 z.2} := rfl

@[simp, grind =]
theorem mem_bacPhaseBoundary_iff {z : ℝ × ℝ} :
    z ∈ bacPhaseBoundary ↔
      z.1 ∈ Set.Ioo 0 1 ∧ z.2 ∈ Set.Ioo 0 1 ∧
        bacWithinDispersion z.1 z.2 = bacBetweenDispersion z.1 z.2 := Iff.rfl

/-- **Theorem 4**: for `binaryAsymmetricChannel p b` ($p, b \in (0, 1)$) with
uniform input, `withinColDispersion` equals `bacWithinDispersion p b`. -/
theorem withinColDispersion_uniformFintype_binaryAsymmetricChannel {p b : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    withinColDispersion (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0.le hp1.le hb0.le hb1.le) =
      bacWithinDispersion p b := by
  rw [withinColDispersion_def, Fintype.sum_bool,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false,
    colInfoVar_uniformFintype_binaryAsymmetricChannel_true hp0 hp1.le hb0.le hb1,
    colInfoVar_uniformFintype_binaryAsymmetricChannel_false hp0.le hp1 hb0 hb1.le,
    bacWithinDispersion_def, add_comm]

/-- **Theorem 4**: for `binaryAsymmetricChannel p b` ($p, b \in (0, 1)$) with
uniform input, `betweenColDispersion` equals `bacBetweenDispersion p b`. -/
theorem betweenColDispersion_uniformFintype_binaryAsymmetricChannel {p b : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    betweenColDispersion (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0.le hp1.le hb0.le hb1.le) =
      bacBetweenDispersion p b := by
  rw [betweenColDispersion_def, Fintype.sum_bool,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false,
    colMean_uniformFintype_binaryAsymmetricChannel_true hp0 hp1.le hb0.le hb1,
    colMean_uniformFintype_binaryAsymmetricChannel_false hp0.le hp1 hb0 hb1.le,
    natMutualInfo_uniformFintype_binaryAsymmetricChannel,
    bacBetweenDispersion_def, bacColMeanFalse_def, bacColMeanTrue_def, bacMutualInfo_def, add_comm]

/-- **Theorem 4**: for `binaryAsymmetricChannel p b` ($p, b \in (0, 1)$) with
uniform input, $V(X; Y) = W(p, b) + B(p, b)$. -/
theorem channelDispersion_uniformFintype_binaryAsymmetricChannel {p b : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    channelDispersion (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p b hp0.le hp1.le hb0.le hb1.le) =
      bacWithinDispersion p b + bacBetweenDispersion p b := by
  rw [channelDispersion_eq_withinColDispersion_add_betweenColDispersion,
    withinColDispersion_uniformFintype_binaryAsymmetricChannel hp0 hp1 hb0 hb1,
    betweenColDispersion_uniformFintype_binaryAsymmetricChannel hp0 hp1 hb0 hb1]

/-- On the BSC diagonal $b = p$, `bacMutualInfo p p = Real.log 2 - Real.binEntropy p`. -/
theorem bacMutualInfo_self (p : ℝ) :
    bacMutualInfo p p = Real.log 2 - Real.binEntropy p := by
  rw [bacMutualInfo_def, show (p + 1 - p) / 2 = (2 : ℝ)⁻¹ by ring, Real.binEntropy_two_inv]
  ring

private lemma mul_log_div_half_eq (x : ℝ) :
    x * Real.log (x / (1 / 2)) = x * Real.log 2 - Real.negMulLog x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [show x / (1 / 2 : ℝ) = 2 * x by ring, Real.log_mul two_ne_zero hx, Real.negMulLog_def]; ring

/-- On the BSC diagonal $b = p$, `bacColMeanFalse p p = Real.log 2 - Real.binEntropy p`. -/
theorem bacColMeanFalse_self (p : ℝ) :
    bacColMeanFalse p p = Real.log 2 - Real.binEntropy p := by
  rw [bacColMeanFalse_def, show 1 - p + p = (1 : ℝ) by ring, div_one, mul_log_div_half_eq (1 - p),
    mul_log_div_half_eq p, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- On the BSC diagonal $b = p$, `bacColMeanTrue p p = Real.log 2 - Real.binEntropy p`. -/
theorem bacColMeanTrue_self (p : ℝ) :
    bacColMeanTrue p p = Real.log 2 - Real.binEntropy p := by
  rw [bacColMeanTrue_def, show p + 1 - p = (1 : ℝ) by ring, div_one, mul_log_div_half_eq p,
    mul_log_div_half_eq (1 - p), Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- **Theorem 4**: on the BSC diagonal $b = p$, the between-column dispersion
component $B(p, p)$ vanishes identically. -/
@[simp, grind =]
theorem bacBetweenDispersion_self (p : ℝ) :
    bacBetweenDispersion p p = 0 := by
  simp [bacBetweenDispersion_def, bacColMeanFalse_self, bacColMeanTrue_self, bacMutualInfo_self]

/-- **Theorem 4**: on the BSC diagonal $b = p$, the within-column dispersion
component $W(p, p)$ reduces to the BSC dispersion formula $p(1 - p)(\ln((1 - p) / p))^2$. -/
theorem bacWithinDispersion_self (p : ℝ) :
    bacWithinDispersion p p = p * (1 - p) * (Real.log ((1 - p) / p)) ^ 2 := by
  rw [bacWithinDispersion_def, show 1 - p + p = (1 : ℝ) by ring, show p + 1 - p = (1 : ℝ) by ring]
  ring

/-- **Remark 4**: on the Z-channel axis $p = 0$, column $1$ has zero
conditional variance and $W(0, b)$ reduces to the column-$0$ contribution. -/
theorem bacWithinDispersion_zero_left (b : ℝ) :
    bacWithinDispersion 0 b = ((1 + b) / 2) * (b / (1 + b) ^ 2 * (Real.log b) ^ 2) := by
  simp [bacWithinDispersion_def, Real.log_inv]

/-- **Remark 4**: on the axis $b = 0$, column $0$ has zero conditional
variance and $W(p, 0)$ reduces to the column-$1$ contribution. -/
theorem bacWithinDispersion_zero_right (p : ℝ) :
    bacWithinDispersion p 0 = ((p + 1) / 2) * (p / (p + 1) ^ 2 * (Real.log p) ^ 2) := by
  simp [bacWithinDispersion_def, Real.log_inv]

/-- On the Z-channel axis $p = 0$ with $b \in (0, 1)$, `bacWithinDispersion 0 b` is strictly
positive. -/
theorem bacWithinDispersion_zero_left_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < bacWithinDispersion 0 b := by
  rw [bacWithinDispersion_zero_left]
  have hlog : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb0 hb1.ne
  exact mul_pos (by linarith) (mul_pos (div_pos hb0 (by positivity)) (sq_pos_of_ne_zero hlog))

/-- **Compiling errata counterexample**: at $(p, b) = (0, 1 / 2)$ (the
Z-channel $Z(1 / 2)$), `bacWithinDispersion 0 (1 / 2) ≠ 0`, refuting the remark at the end of
Theorem 4 that $W \equiv 0$ at $p = 0, b = \varepsilon$. -/
theorem bacWithinDispersion_zero_half_ne_zero :
    bacWithinDispersion 0 (1 / 2) ≠ 0 :=
  (bacWithinDispersion_zero_left_pos (by norm_num) (by norm_num)).ne'

/-- **Remark 4**: the within-column dispersion `bacWithinDispersion` is
continuous on the open parameter square $(0, 1)^2$. -/
theorem continuousOn_bacWithinDispersion :
    ContinuousOn (fun z : ℝ × ℝ ↦ bacWithinDispersion z.1 z.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ 1 - z.1 + z.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_fst).add continuousOn_snd
  have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ z.1 + 1 - z.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    (continuousOn_fst.add continuousOn_const).sub continuousOn_snd
  have hterm1 : ContinuousOn (fun z : ℝ × ℝ ↦
      ((1 - z.1 + z.2) / 2) *
        ((1 - z.1) * z.2 / (1 - z.1 + z.2) ^ 2 * (Real.log ((1 - z.1) / z.2)) ^ 2))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    refine (h1.div_const 2).mul ((((continuousOn_const.sub continuousOn_fst).mul
      continuousOn_snd).div (h1.pow 2) ?_).mul ((((continuousOn_const.sub continuousOn_fst).div
      continuousOn_snd ?_).log ?_).pow 2))
    · intro z hz; exact pow_ne_zero 2 (by linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2])
    · intro z hz; exact hz.2.1.ne'
    · intro z hz; exact (div_pos (sub_pos.mpr hz.1.2) hz.2.1).ne'
  have hterm2 : ContinuousOn (fun z : ℝ × ℝ ↦
      ((z.1 + 1 - z.2) / 2) *
        (z.1 * (1 - z.2) / (z.1 + 1 - z.2) ^ 2 * (Real.log ((1 - z.2) / z.1)) ^ 2))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    refine (h2.div_const 2).mul (((continuousOn_fst.mul
      (continuousOn_const.sub continuousOn_snd)).div (h2.pow 2) ?_).mul
      ((((continuousOn_const.sub continuousOn_snd).div continuousOn_fst ?_).log ?_).pow 2))
    · intro z hz; exact pow_ne_zero 2 (by linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2])
    · intro z hz; exact hz.1.1.ne'
    · intro z hz; exact (div_pos (sub_pos.mpr hz.2.2) hz.1.1).ne'
  simp only [bacWithinDispersion_def]
  exact hterm1.add hterm2

/-- **Remark 4**: the between-column dispersion `bacBetweenDispersion` is
continuous on the open parameter square $(0, 1)^2$. -/
theorem continuousOn_bacBetweenDispersion :
    ContinuousOn (fun z : ℝ × ℝ ↦ bacBetweenDispersion z.1 z.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ 1 - z.1 + z.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_fst).add continuousOn_snd
  have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ z.1 + 1 - z.2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    (continuousOn_fst.add continuousOn_const).sub continuousOn_snd
  have hI : ContinuousOn (fun z : ℝ × ℝ ↦ bacMutualInfo z.1 z.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    have hcont : Continuous (fun z : ℝ × ℝ ↦ bacMutualInfo z.1 z.2) := by
      simp only [bacMutualInfo_def]
      exact ((Real.binEntropy_continuous.comp
        (((continuous_fst.add continuous_const).sub continuous_snd).div_const 2)).sub
        (continuous_const.mul (Real.binEntropy_continuous.comp continuous_fst))).sub
        (continuous_const.mul (Real.binEntropy_continuous.comp continuous_snd))
    exact hcont.continuousOn
  have hμ0 : ContinuousOn (fun z : ℝ × ℝ ↦ bacColMeanFalse z.1 z.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    simp only [bacColMeanFalse_def]
    refine ((((continuousOn_const.sub continuousOn_fst).mul
      (((continuousOn_const.sub continuousOn_fst).div (h1.div_const 2) ?_).log ?_)).add
      (continuousOn_snd.mul
        ((continuousOn_snd.div (h1.div_const 2) ?_).log ?_))).div h1 ?_)
    · intro z hz; linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · intro z hz; exact (div_pos (sub_pos.mpr hz.1.2) (by linarith [hz.1.2, hz.2.1])).ne'
    · intro z hz; linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · intro z hz; exact (div_pos hz.2.1 (by linarith [hz.1.2, hz.2.1])).ne'
    · intro z hz; linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hμ1 : ContinuousOn (fun z : ℝ × ℝ ↦ bacColMeanTrue z.1 z.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    simp only [bacColMeanTrue_def]
    refine (((continuousOn_fst.mul
      ((continuousOn_fst.div (h2.div_const 2) ?_).log ?_)).add
      ((continuousOn_const.sub continuousOn_snd).mul
        (((continuousOn_const.sub continuousOn_snd).div (h2.div_const 2) ?_).log ?_))).div h2 ?_)
    · intro z hz; linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · intro z hz; exact (div_pos hz.1.1 (by linarith [hz.1.1, hz.2.2])).ne'
    · intro z hz; linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · intro z hz; exact (div_pos (sub_pos.mpr hz.2.2) (by linarith [hz.1.1, hz.2.2])).ne'
    · intro z hz; linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  simp only [bacBetweenDispersion_def]
  exact ((h1.div_const 2).mul ((hμ0.sub hI).pow 2)).add ((h2.div_const 2).mul ((hμ1.sub hI).pow 2))

/-- **Remark 4**: along the non-trivial BSC diagonal ($p = b \in (0, 1)$,
$p \ne 1 / 2$), dispersion is strictly within-column-dominant ($B(p, p) = 0 < W(p, p)$). -/
theorem bacBetweenDispersion_lt_bacWithinDispersion_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    bacBetweenDispersion p p < bacWithinDispersion p p := by
  rw [bacBetweenDispersion_self, bacWithinDispersion_self]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hratio_ne : (1 - p) / p ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hp0.ne'] at h
    exact hp_half (by linarith)
  have hlog : Real.log ((1 - p) / p) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (div_pos h1p hp0) hratio_ne
  exact mul_pos (mul_pos hp0 h1p) (sq_pos_of_ne_zero hlog)

/-- **Remark 4 (`\label{rem:phase}`, within-column dominance near the BSC diagonal)**: for every
$p \in (0, 1) \setminus \{1 / 2\}$, there exists $\delta > 0$ such that on the $\delta$-square
around $(p, p)$ in $(0, 1)^2$, dispersion is strictly within-column-dominant
($B(p', b') < W(p', b')$). -/
theorem exists_nhds_bsc_diag_within_gt_between {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p' b' : ℝ,
      |p' - p| < δ → |b' - p| < δ →
        0 < p' ∧ p' < 1 ∧ 0 < b' ∧ b' < 1 ∧
          bacBetweenDispersion p' b' < bacWithinDispersion p' b' := by
  let f : ℝ × ℝ → ℝ := fun z ↦ bacWithinDispersion z.1 z.2 - bacBetweenDispersion z.1 z.2
  have hf_on : ContinuousOn f (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
    continuousOn_bacWithinDispersion.sub continuousOn_bacBetweenDispersion
  have hmem : (p, p) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := ⟨⟨hp0, hp1⟩, ⟨hp0, hp1⟩⟩
  have hf_at : ContinuousAt f (p, p) :=
    hf_on.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
  have hf_pos : 0 < f (p, p) :=
    sub_pos.mpr (bacBetweenDispersion_lt_bacWithinDispersion_self hp0 hp1 hp_half)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf_at (f (p, p)) hf_pos
  refine ⟨min r (min p (1 - p)), lt_min hr_pos (lt_min hp0 (sub_pos.mpr hp1)), ?_⟩
  intro p' b' hp' hb'
  have hp'_r : |p' - p| < r := hp'.trans_le (min_le_left _ _)
  have hb'_r : |b' - p| < r := hb'.trans_le (min_le_left _ _)
  have hp'_p : |p' - p| < p := hp'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp'_1p : |p' - p| < 1 - p := hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb'_p : |b' - p| < p := hb'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb'_1p : |b' - p| < 1 - p := hb'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : dist (p', b') (p, p) < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hp'_r hb'_r
  have hbound := hr hdist
  rw [Real.dist_eq] at hbound
  have hneg : -(f (p', b') - f (p, p)) < f (p, p) := (neg_le_abs _).trans_lt hbound
  refine ⟨by linarith [(abs_lt.mp hp'_p).1], by linarith [(abs_lt.mp hp'_1p).2],
    by linarith [(abs_lt.mp hb'_p).1], by linarith [(abs_lt.mp hb'_1p).2], ?_⟩
  dsimp only [f] at hneg
  linarith

private lemma bacWithinDispersion_zero_one_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    bacWithinDispersion 0 (1 - δ) ≤ 2 * δ ^ 2 := by
  rw [bacWithinDispersion_zero_left]
  have h1δ : 0 < 1 - δ := by linarith
  have h2δ : 0 < 2 - δ := by linarith
  have hlog_nonpos : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ.le (by linarith)
  have hlog_bound : -Real.log (1 - δ) ≤ 2 * δ := by
    rw [← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ)
    have hfrac : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      have : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by
        field_simp [h1δ.ne']
        ring
      rw [this, div_le_iff₀ h1δ]
      nlinarith
    exact hle.trans hfrac
  have hsq : (Real.log (1 - δ)) ^ 2 ≤ 4 * δ ^ 2 := by
    nlinarith
  have hcoeff : ((1 + (1 - δ)) / 2) * ((1 - δ) / (1 + (1 - δ)) ^ 2) ≤ 1 / 2 := by
    have heq : ((1 + (1 - δ)) / 2) * ((1 - δ) / (1 + (1 - δ)) ^ 2) =
        (1 - δ) / (2 * (2 - δ)) := by
      field_simp [h2δ.ne']
      ring
    rw [heq, div_le_iff₀ (by linarith)]
    linarith
  calc ((1 + (1 - δ)) / 2) * ((1 - δ) / (1 + (1 - δ)) ^ 2 * (Real.log (1 - δ)) ^ 2)
      = (((1 + (1 - δ)) / 2) * ((1 - δ) / (1 + (1 - δ)) ^ 2)) * (Real.log (1 - δ)) ^ 2 := by ring
    _ ≤ (1 / 2) * (4 * δ ^ 2) := mul_le_mul hcoeff hsq (sq_nonneg _) (by positivity)
    _ = 2 * δ ^ 2 := by ring

private lemma bacColMeanTrue_zero_one_sub {δ : ℝ} (hδ0 : 0 < δ) :
    bacColMeanTrue 0 (1 - δ) = Real.log 2 := by
  rw [bacColMeanTrue_def]
  have hsub : (0 : ℝ) + 1 - (1 - δ) = δ := by ring
  have hsub2 : (1 : ℝ) - (1 - δ) = δ := by ring
  rw [hsub, hsub2, zero_mul, zero_add]
  have hdiv : δ / (δ / 2) = 2 := by field_simp [hδ0.ne']
  rw [hdiv]
  field_simp [hδ0.ne']

private lemma continuousWithinAt_mul_log_div_sq_zero {c : ℝ} (hc : 0 < c) :
    ContinuousWithinAt (fun p : ℝ ↦ p * (Real.log (c / p)) ^ 2) (Set.Ici 0) 0 := by
  let g : ℝ → ℝ := fun p ↦
    p * (Real.log c) ^ 2 - 2 * Real.log c * (p * Real.log p) +
      4 * (Real.sqrt p * Real.log (Real.sqrt p)) ^ 2
  have hg : Continuous g :=
    ((continuous_id.mul continuous_const).sub
      (continuous_const.mul (Real.Continuous.mul_log continuous_id))).add
      (continuous_const.mul ((Real.Continuous.mul_log Real.continuous_sqrt).pow 2))
  refine hg.continuousWithinAt.congr (fun p hp ↦ ?_) (by simp [g])
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hp) with rfl | hp_pos
  · simp [g]
  · dsimp only [g]
    rw [Real.log_div hc.ne' hp_pos.ne', Real.log_sqrt hp_pos.le]
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    calc p * (Real.log c - Real.log p) ^ 2
        = p * (Real.log c) ^ 2 - 2 * Real.log c * (p * Real.log p) +
          p * (Real.log p) ^ 2 := by ring
      _ = p * (Real.log c) ^ 2 - 2 * Real.log c * (p * Real.log p) +
          (Real.sqrt p) ^ 2 * (Real.log p) ^ 2 := by rw [hsq]
      _ = p * (Real.log c) ^ 2 - 2 * Real.log c * (p * Real.log p) +
          4 * (Real.sqrt p * (Real.log p / 2)) ^ 2 := by ring

private lemma continuousWithinAt_bacWithinDispersion_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousWithinAt (fun p ↦ bacWithinDispersion p b) (Set.Ici 0) 0 := by
  have h1 : ContinuousAt (fun p : ℝ ↦ 1 - p + b) 0 :=
    (continuousAt_const.sub continuousAt_id).add continuousAt_const
  have h2 : ContinuousAt (fun p : ℝ ↦ p + 1 - b) 0 :=
    (continuousAt_id.add continuousAt_const).sub continuousAt_const
  have hterm1 : ContinuousAt (fun p : ℝ ↦
      ((1 - p + b) / 2) * ((1 - p) * b / (1 - p + b) ^ 2 * (Real.log ((1 - p) / b)) ^ 2)) 0 := by
    refine (h1.div_const 2).mul ((((continuousAt_const.sub continuousAt_id).mul
      continuousAt_const).div (h1.pow 2) (pow_ne_zero 2 (by linarith))).mul
      ((((continuousAt_const.sub continuousAt_id).div_const b).log
        (div_pos (by norm_num) hb0).ne').pow 2))
  have hterm2_eq : ∀ p : ℝ,
      ((p + 1 - b) / 2) * (p * (1 - b) / (p + 1 - b) ^ 2 * (Real.log ((1 - b) / p)) ^ 2) =
        (((p + 1 - b) / 2) * ((1 - b) / (p + 1 - b) ^ 2)) *
          (p * (Real.log ((1 - b) / p)) ^ 2) := fun p ↦ by ring
  have hterm2 : ContinuousWithinAt (fun p : ℝ ↦
      ((p + 1 - b) / 2) *
        (p * (1 - b) / (p + 1 - b) ^ 2 * (Real.log ((1 - b) / p)) ^ 2)) (Set.Ici 0) 0 := by
    simp_rw [hterm2_eq]
    have hcoeff : ContinuousAt (fun p : ℝ ↦
        ((p + 1 - b) / 2) * ((1 - b) / (p + 1 - b) ^ 2)) 0 :=
      (h2.div_const 2).mul (continuousAt_const.div (h2.pow 2) (pow_ne_zero 2 (by linarith)))
    exact hcoeff.continuousWithinAt.mul (continuousWithinAt_mul_log_div_sq_zero (sub_pos.mpr hb1))
  simp only [bacWithinDispersion_def]
  exact hterm1.continuousWithinAt.add hterm2

private lemma continuousWithinAt_bacBetweenDispersion_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousWithinAt (fun p ↦ bacBetweenDispersion p b) (Set.Ici 0) 0 := by
  have h1 : ContinuousAt (fun p : ℝ ↦ 1 - p + b) 0 :=
    (continuousAt_const.sub continuousAt_id).add continuousAt_const
  have h2 : ContinuousAt (fun p : ℝ ↦ p + 1 - b) 0 :=
    (continuousAt_id.add continuousAt_const).sub continuousAt_const
  have hI : ContinuousAt (fun p : ℝ ↦ bacMutualInfo p b) 0 := by
    have hcont : Continuous (fun p : ℝ ↦ bacMutualInfo p b) := by
      simp only [bacMutualInfo_def]
      exact ((Real.binEntropy_continuous.comp
        (((continuous_id.add continuous_const).sub continuous_const).div_const 2)).sub
        (continuous_const.mul Real.binEntropy_continuous)).sub continuous_const
    exact hcont.continuousAt
  have hμ0 : ContinuousAt (fun p : ℝ ↦ bacColMeanFalse p b) 0 := by
    simp only [bacColMeanFalse_def]
    refine ((((continuousAt_const.sub continuousAt_id).mul
      (((continuousAt_const.sub continuousAt_id).div (h1.div_const 2) (by linarith)).log
        (div_pos (by norm_num) (by linarith)).ne')).add
      (continuousAt_const.mul
        ((continuousAt_const.div (h1.div_const 2) (by linarith)).log
          (div_pos hb0 (by linarith)).ne'))).div h1 (by linarith))
  have hplog : ContinuousWithinAt (fun p : ℝ ↦ p * Real.log (p / ((p + 1 - b) / 2)))
      (Set.Ici 0) 0 := by
    let g : ℝ → ℝ := fun p ↦ p * Real.log p - p * Real.log ((p + 1 - b) / 2)
    have hg : ContinuousAt g 0 :=
      (Real.Continuous.mul_log continuous_id).continuousAt.sub
        (continuousAt_id.mul ((h2.div_const 2).log (by linarith)))
    refine hg.continuousWithinAt.congr (fun p hp ↦ ?_) (by simp [g])
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hp) with rfl | hp_pos
    · simp [g]
    · dsimp only [g]
      have hden : (p + 1 - b) / 2 ≠ 0 := by linarith
      rw [Real.log_div hp_pos.ne' hden]
      ring
  have hμ1 : ContinuousWithinAt (fun p : ℝ ↦ bacColMeanTrue p b) (Set.Ici 0) 0 := by
    simp only [bacColMeanTrue_def]
    have hsecond : ContinuousAt (fun p : ℝ ↦
        (1 - b) * Real.log ((1 - b) / ((p + 1 - b) / 2))) 0 :=
      continuousAt_const.mul
        ((continuousAt_const.div (h2.div_const 2) (by linarith)).log
          (div_pos (sub_pos.mpr hb1) (by linarith)).ne')
    exact (hplog.add hsecond.continuousWithinAt).div h2.continuousWithinAt (by linarith)
  simp only [bacBetweenDispersion_def]
  exact ((h1.div_const 2).continuousWithinAt.mul ((hμ0.sub hI).continuousWithinAt.pow 2)).add
    ((h2.div_const 2).continuousWithinAt.mul ((hμ1.sub hI.continuousWithinAt).pow 2))

/-- **Remark 4**: there exists an interior point $(p, b) \in (0, 1)^2$ with
$0 < p < b < 1$ and $b > 1 / 2$ where dispersion is strictly between-column-dominant
($W(p, b) < B(p, b)$). -/
theorem exists_bacWithinDispersion_lt_bacBetweenDispersion :
    ∃ p b : ℝ, 0 < p ∧ p < b ∧ b < 1 ∧ 1 / 2 < b ∧
      bacWithinDispersion p b < bacBetweenDispersion p b := by
  have hI_cont : Continuous (fun δ : ℝ ↦ bacMutualInfo 0 (1 - δ)) := by
    simp only [bacMutualInfo_def]
    exact ((Real.binEntropy_continuous.comp
      (((continuous_const.add continuous_const).sub
        (continuous_const.sub continuous_id)).div_const 2)).sub continuous_const).sub
      (continuous_const.mul (Real.binEntropy_continuous.comp
        (continuous_const.sub continuous_id)))
  have hI_zero : bacMutualInfo 0 (1 - (0 : ℝ)) = 0 := by
    simp [bacMutualInfo_def, Real.binEntropy_zero, Real.binEntropy_one]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp hI_cont.continuousAt (Real.log 2 / 2) (half_pos hlog2)
  let δ : ℝ := min (r / 2) (min (1 / 4) ((Real.log 2) ^ 2 / 32))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hr_pos)
      (lt_min (by norm_num) (div_pos (sq_pos_of_pos hlog2) (by norm_num)))
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_log : δ ≤ (Real.log 2) ^ 2 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hI_lt : bacMutualInfo 0 (1 - δ) < Real.log 2 / 2 := by
    have hdist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt_r
    have hbound := hr hdist
    rw [hI_zero, Real.dist_eq, sub_zero] at hbound
    exact (le_abs_self _).trans_lt hbound
  let b : ℝ := 1 - δ
  have hb_half : 1 / 2 < b := by dsimp only [b]; linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hW_le : bacWithinDispersion 0 b ≤ 2 * δ ^ 2 :=
    bacWithinDispersion_zero_one_sub_le hδ_pos (by linarith)
  have hB_ge : (Real.log 2) ^ 2 / 8 * δ ≤ bacBetweenDispersion 0 b := by
    rw [bacBetweenDispersion_def]
    have hterm1_nn : 0 ≤ ((1 - 0 + b) / 2) * (bacColMeanFalse 0 b - bacMutualInfo 0 b) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hsub : (0 : ℝ) + 1 - b = δ := by dsimp only [b]; ring
    rw [hsub, bacColMeanTrue_zero_one_sub hδ_pos]
    have hdiff : Real.log 2 / 2 ≤ Real.log 2 - bacMutualInfo 0 b := by linarith
    have hsq : (Real.log 2 / 2) ^ 2 ≤ (Real.log 2 - bacMutualInfo 0 b) ^ 2 := by
      nlinarith
    have hterm2 : (Real.log 2) ^ 2 / 8 * δ ≤
        (δ / 2) * (Real.log 2 - bacMutualInfo 0 b) ^ 2 := by
      nlinarith
    linarith
  have hgap0 : bacWithinDispersion 0 b < bacBetweenDispersion 0 b := by
    have hstrict : 2 * δ ^ 2 < (Real.log 2) ^ 2 / 8 * δ := by
      nlinarith
    linarith
  have hdiff_cont : ContinuousWithinAt
      (fun p ↦ bacWithinDispersion p b - bacBetweenDispersion p b) (Set.Ici 0) 0 :=
    (continuousWithinAt_bacWithinDispersion_zero hb0 hb1).sub
      (continuousWithinAt_bacBetweenDispersion_zero hb0 hb1)
  let ε : ℝ := bacBetweenDispersion 0 b - bacWithinDispersion 0 b
  have hε_pos : 0 < ε := sub_pos.mpr hgap0
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.continuousWithinAt_iff.mp hdiff_cont ε hε_pos
  let p : ℝ := min (r' / 2) (b / 2)
  have hp0 : 0 < p := lt_min (half_pos hr'_pos) (half_pos hb0)
  have hpb : p < b := (min_le_right _ _).trans_lt (half_lt_self hb0)
  have hp_lt_r' : p < r' := (min_le_left _ _).trans_lt (half_lt_self hr'_pos)
  have hlt : bacWithinDispersion p b < bacBetweenDispersion p b := by
    have hdist : dist p 0 < r' := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp0]
      exact hp_lt_r'
    have hbound := hr' (Set.mem_Ici.mpr hp0.le) hdist
    rw [Real.dist_eq] at hbound
    have h1 := (le_abs_self _).trans_lt hbound
    dsimp only [ε] at h1
    linarith
  exact ⟨p, b, hp0, hpb, hb1, hb_half, hlt⟩

/-- **Remark 4**: the BAC dispersion phase
boundary `bacPhaseBoundary` is nonempty, separating the within-column-dominant BSC diagonal from
the between-column-dominant strongly asymmetric interior regime. -/
theorem bacPhaseBoundary_nonempty : bacPhaseBoundary.Nonempty := by
  obtain ⟨p, b, hp0, hpb, hb1, hb_half, hlt⟩ :=
    exists_bacWithinDispersion_lt_bacBetweenDispersion
  have hgt : bacBetweenDispersion b b < bacWithinDispersion b b :=
    bacBetweenDispersion_lt_bacWithinDispersion_self (by linarith) hb1 hb_half.ne'
  let f : ℝ → ℝ := fun t ↦ bacWithinDispersion t b - bacBetweenDispersion t b
  have hf_cont : ContinuousOn f (Set.Icc p b) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t, b)) (Set.Icc p b) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
      intro t ht
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith, hb1⟩⟩
    have hpair : ContinuousOn (fun t : ℝ ↦ (t, b)) (Set.Icc p b) :=
      continuousOn_id.prodMk continuousOn_const
    exact (continuousOn_bacWithinDispersion.comp hpair hmap).sub
      (continuousOn_bacBetweenDispersion.comp hpair hmap)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f p) (f b) := ⟨by dsimp only [f]; linarith,
    by dsimp only [f]; linarith⟩
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc hpb.le hf_cont h0_mem
  refine ⟨(t, b), ?_⟩
  rw [mem_bacPhaseBoundary_iff]
  exact ⟨⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ⟨by linarith, hb1⟩,
    sub_eq_zero.mp ht_zero⟩

end BinaryAsymmetricChannelDispersion

end Papers.arxiv_2608_17305

end
