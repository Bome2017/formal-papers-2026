module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Condrey, "Privacy-Preserving Proof of
   Human Authorship via Zero-Knowledge Process Attestation", arXiv:2603.00179 (v3),
   https://arxiv.org/abs/2603.00179. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.Clustering.Standardization
public import Papers.arxiv_2603_00179.Circuit
public import Papers.arxiv_2603_00179.Defs
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2603_00179.MinimumLeakage

/-!
# Adversarial Evaluation, Mahalanobis Augmentation, and Short-Session Bounds

Formalization of Section VII.B (AR(1) autocorrelation check, `paper.tex:610`), Section VIII.F
(`\label{sec:adversarial-eval}`, `paper.tex:816-859`, Lemma 1 `\label{lem:boundary}` and Table IX
`\label{tab:adversary-summary}`), and Section IX.D (short-session $k = 4$ SWF verification depth,
`paper.tex:907`) of `paper.tex` (`arXiv:2603.00179v3`), under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `truncatedNormalThreeSigmaPDF`, `truncatedNormalThreeSigmaMeasure`,
  `gaussianPDFReal_add_three_mul`, `gaussianPDFReal_sub_three_mul`,
  `gaussianReal_Icc_three_sigma_eq`, `gaussianPDFReal_zero_one_three_bounds`, `gaussianQ_three_lt`,
  `gaussianReal_zero_one_Icc_neg_three_three_bounds`,
  `exists_boundary_likelihood_ratio_lt_literal_lemma1`, `inv_truncatedNormalThreeSigmaPDF_gt`,
  `prod_clamped_likelihood_ratio_gt`: boundary-density scaling, Lemma 1 refutation, and repair.
* `IsRandomizedTest`, `testPower`, `IsMostPowerfulTest`, `npSingularTest`,
  `isMostPowerfulTest_npSingularTest`, `boundaryFace`,
  `pi_truncatedNormalThreeSigmaMeasure_boundaryFace_eq_zero`,
  `testPower_indicator_boundary_zero_and_mostPowerful`, `npSingularTest_boundary_power_ge`,
  `sessionBoundaryEvent`, `tendsto_session_boundary_detection_one`,
  `session_boundary_detection_of_iIndepSet`, `tendsto_testPower_of_falseNeg_le_pow`,
  `sessionOrTest`, `tendsto_testPower_sessionOrTest_pi`: Neyman–Pearson singular and
  multi-checkpoint power convergence theorems.
* `SatisfiesMahalanobisConstraint`, `satisfiesMahalanobisConstraint_iff_mem_quadraticEllipsoid`,
  `convex_satisfiesMahalanobisConstraint`, `mahalanobisForm_diagonal`,
  `mahalanobisForm_diagonal_clamped_ge`, `clamped_boundary_violates_mahalanobis_of_lt`,
  `empiricalCorrelation`, `lagOneAutocorrelation`, `SatisfiesAR1Consistency`,
  `SatisfiesAugmentedZKPoPCircuit`, `SatisfiesAugmentedSessionZKPoPCircuit`,
  `mahalanobisR1CS`, `ar1TemporalR1CS`, `augmentedExtensionR1CS`, `augmentedBasicCircuitR1CS`.
* `a1_marginal_acceptance_12_bounds`, `table9_current_session_bounds`,
  `table9_augmented_neff96_bounds`, `table9_augmented_120_bounds`,
  `short_session_k4_evasion_and_detection`.
* `augExamplePublicInput`, `augExampleWitness`, `exampleSigma`, `exampleClampedFeatures`,
  `example_mahalanobisForm_eq`, `example_satisfiesAugmentedZKPoPCircuit`,
  `examplePublicInput_satisfiesAugmentedZKPoPCircuit_of_mahalanobis`,
  `example_clampedFeatures_satisfiesRange_not_mahalanobis`,
  `example_lagOneAutocorrelation_witness`, `example_satisfiesAugmentedSessionZKPoPCircuit`.

## Formalization notes

Three quantitative/analytic statements in `arXiv:2603.00179v3` require precision adjustments:
1. Section VIII.F, Lemma 1 (`paper.tex:832-835`): for $\mathcal{N}(\mu, \sigma^2)$ truncated to
   $[\mu - 3\sigma, \mu + 3\sigma]$, $(p_{\mathrm{trunc}}(\mu \pm 3\sigma))^{-1} = \sigma \cdot
   (1 - 2Q(3)) / \phi(3) \approx 225.03\,\sigma$, scaling linearly with $\sigma$ in the numerator
   rather than $\sigma^{-1}$ and falling below $(0.0044)^{-1} \approx 227.27$ at $\sigma = 1$
   (`exists_boundary_likelihood_ratio_lt_literal_lemma1`). The repaired bound holds with
   $0.00445 / \sigma$ (`inv_truncatedNormalThreeSigmaPDF_gt`), while singular boundary mass gives
   level-0 Neyman–Pearson detection (`testPower_indicator_boundary_zero_and_mostPowerful`).
2. Section VIII.F, Table IX (`paper.tex:849, 852`): at $n_{\mathrm{eff}} = 96$,
   $0.942^{96} > 3 \times 10^{-3} > 10^{-3}$ ($\mathcal{A}_0$ current) and
   $0.671^{96} \in (10^{-17}, 10^{-16})$ ($\mathcal{A}_3$ augmented), whereas $< 10^{-3}$ and
   $< 10^{-17}$ hold at $n = 120$ and $< 10^{-12}$ holds across all augmented classes at both.
3. Section IX.D (`paper.tex:907`): at $f = 0.1$, $k = 4$, $n = 20$, $(0.9)^4 = 0.6561$ and both
   $1 - 0.9^{80}$ and $1 - 0.656^{20}$ lie in $(0.9997, 0.9998)$, below the stated $> 99.98\%$
   (`short_session_k4_evasion_and_detection`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_00179

/-! ### Section VIII.F: Truncated Normal Boundary Density and Lemma 1 Analysis -/

/-- Density of $\mathcal{N}(\mu, \sigma^2)$ truncated to $[\mu - 3\sigma, \mu + 3\sigma]$. -/
def truncatedNormalThreeSigmaPDF (μ σ : ℝ) (x : ℝ) : ℝ :=
  TauCeti.Probability.truncatedNormalPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    (Set.Icc (μ - 3 * σ) (μ + 3 * σ)) x

/-- Definitional unfolding of `truncatedNormalThreeSigmaPDF`. -/
lemma truncatedNormalThreeSigmaPDF_def (μ σ x : ℝ) :
    truncatedNormalThreeSigmaPDF μ σ x =
      TauCeti.Probability.truncatedNormalPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
        (Set.Icc (μ - 3 * σ) (μ + 3 * σ)) x := by rfl

/-- Measure of $\mathcal{N}(\mu, \sigma^2)$ truncated to $[\mu - 3\sigma, \mu + 3\sigma]$. -/
def truncatedNormalThreeSigmaMeasure (μ σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.truncatedNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    (Set.Icc (μ - 3 * σ) (μ + 3 * σ))

/-- Definitional unfolding of `truncatedNormalThreeSigmaMeasure`. -/
lemma truncatedNormalThreeSigmaMeasure_def (μ σ : ℝ) :
    truncatedNormalThreeSigmaMeasure μ σ =
      TauCeti.Probability.truncatedNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
        (Set.Icc (μ - 3 * σ) (μ + 3 * σ)) := by rfl

/-- `truncatedNormalThreeSigmaPDF` is everywhere nonnegative. -/
theorem truncatedNormalThreeSigmaPDF_nonneg (μ σ x : ℝ) :
    0 ≤ truncatedNormalThreeSigmaPDF μ σ x :=
  TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _

private lemma gaussianPDFReal_eq_div_sigma (μ : ℝ) {σ x : ℝ} (hσ : 0 < σ)
    (hx : |x - μ| = 3 * σ) :
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x = gaussianPDFReal 0 1 3 / σ := by
  have hsq : (x - μ) ^ 2 = 9 * σ ^ 2 := by
    calc (x - μ) ^ 2 = |x - μ| ^ 2 := (sq_abs _).symm
      _ = (3 * σ) ^ 2 := by rw [hx]
      _ = 9 * σ ^ 2 := by ring
  have hexp : -(x - μ) ^ 2 / (2 * σ ^ 2) = -(3 : ℝ) ^ 2 / 2 := by
    rw [hsq]; field_simp [hσ.ne']; ring
  have hrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero, hexp, hrt, mul_inv, div_eq_mul_inv]
  ring

/-- Upper $3\sigma$ density scaling: $\phi_{\mu,\sigma^2}(\mu + 3\sigma) = \phi(3)/\sigma$. -/
theorem gaussianPDFReal_add_three_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (μ + 3 * σ) =
      gaussianPDFReal 0 1 3 / σ :=
  gaussianPDFReal_eq_div_sigma μ hσ (by rw [add_sub_cancel_left, abs_of_pos (by positivity)])

/-- Lower $3\sigma$ density scaling: $\phi_{\mu,\sigma^2}(\mu - 3\sigma) = \phi(3)/\sigma$. -/
theorem gaussianPDFReal_sub_three_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (μ - 3 * σ) =
      gaussianPDFReal 0 1 3 / σ :=
  gaussianPDFReal_eq_div_sigma μ hσ
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)])

/-- Exact $3\sigma$ interval mass under $\mathcal{N}(\mu, \sigma^2)$:
$\mathbb{P}[\mu - 3\sigma \le X \le \mu + 3\sigma] = 1 - 2 Q(3)$ for $0 < \sigma$. -/
theorem gaussianReal_Icc_three_sigma_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real
        (Set.Icc (μ - 3 * σ) (μ + 3 * σ)) =
      1 - 2 * gaussianQ 3 := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := NNReal.ne_iff.mp (by simpa [v] using (sq_pos_of_pos hσ).ne')
  have hcdf := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ hv
    (by linarith : μ - 3 * σ ≤ μ + 3 * σ) Ioo_subset_Icc_self Subset.rfl
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hr : (μ + 3 * σ - μ) / √(v : ℝ) = 3 := by
    rw [hsqrt, add_sub_cancel_left, mul_div_cancel_right₀ _ hσ.ne']
  have hl : (μ - 3 * σ - μ) / √(v : ℝ) = -3 := by
    rw [hsqrt, sub_right_comm, sub_self, zero_sub, neg_mul_eq_neg_mul,
      mul_div_cancel_right₀ _ hσ.ne']
  have hq : gaussianQ 3 = cdf (gaussianReal 0 1) (-3) := gaussianQ_eq_cdf_neg 3
  have hneg := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 3
  change (gaussianReal μ v).real _ = _
  rw [hcdf, hr, hl]; linarith

/-- Sharp numerical bounds on $\phi(3) = (2\pi)^{-1/2} e^{-9/2}$:
$443/100000 < \phi(3) < 4433/1000000 < 444/100000$. -/
theorem gaussianPDFReal_zero_one_three_bounds :
    443 / 100000 < gaussianPDFReal 0 1 3 ∧
      gaussianPDFReal 0 1 3 < 4433 / 1000000 ∧
      gaussianPDFReal 0 1 3 < 444 / 100000 := by
  have hexp9_eq : Real.exp (9 / 2 : ℝ) ^ 2 = (Real.exp 1) ^ 9 := by
    rw [← Real.exp_nsmul, ← Real.exp_nsmul, nsmul_eq_mul, nsmul_eq_mul]; congr 1; norm_num
  have hprod_eq : √(2 * Real.pi) * Real.exp (9 / 2 : ℝ) = √(2 * Real.pi * (Real.exp 1) ^ 9) := by
    calc √(2 * Real.pi) * Real.exp (9 / 2 : ℝ)
        = √(2 * Real.pi) * √(Real.exp (9 / 2 : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (Real.exp_pos _).le]
      _ = √(2 * Real.pi * Real.exp (9 / 2 : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = √(2 * Real.pi * (Real.exp 1) ^ 9) := by rw [hexp9_eq]
  have hpdf_eq : gaussianPDFReal 0 1 3 = (√(2 * Real.pi * (Real.exp 1) ^ 9))⁻¹ := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -((3 : ℝ) ^ 2) / 2 = -(9 / 2 : ℝ) by norm_num, Real.exp_neg, ← hprod_eq, mul_inv]
  have he9_lo : (8103.0839 : ℝ) < (Real.exp 1) ^ 9 :=
    (by norm_num : (8103.0839 : ℝ) < (2.7182818283 : ℝ) ^ 9).trans
      (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by positivity) (by decide : 9 ≠ 0))
  have he9_hi : (Real.exp 1) ^ 9 < (8103.0840 : ℝ) :=
    (pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by decide : 9 ≠ 0)).trans
      (by norm_num : (2.7182818286 : ℝ) ^ 9 < 8103.0840)
  have hrad_lo : (1000000 / 4433 : ℝ) ^ 2 < 2 * Real.pi * (Real.exp 1) ^ 9 := by
    calc (1000000 / 4433 : ℝ) ^ 2 < 2 * (3.1415 : ℝ) * 8103.0839 := by norm_num
      _ < 2 * Real.pi * 8103.0839 := by linarith [Real.pi_gt_d4]
      _ < 2 * Real.pi * (Real.exp 1) ^ 9 := mul_lt_mul_of_pos_left he9_lo (by positivity)
  have hrad_hi : 2 * Real.pi * (Real.exp 1) ^ 9 < (100000 / 443 : ℝ) ^ 2 := by
    calc 2 * Real.pi * (Real.exp 1) ^ 9 < 2 * Real.pi * 8103.0840 :=
          mul_lt_mul_of_pos_left he9_hi (by positivity)
      _ < 2 * (3.1416 : ℝ) * 8103.0840 := by linarith [Real.pi_lt_d4]
      _ < (100000 / 443 : ℝ) ^ 2 := by norm_num
  have hsqrt_pos : 0 < √(2 * Real.pi * (Real.exp 1) ^ 9) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_gt : (1000000 / 4433 : ℝ) < √(2 * Real.pi * (Real.exp 1) ^ 9) :=
    (Real.lt_sqrt (by positivity)).mpr hrad_lo
  have hsqrt_lt : √(2 * Real.pi * (Real.exp 1) ^ 9) < (100000 / 443 : ℝ) :=
    (Real.sqrt_lt' (by positivity)).mpr hrad_hi
  have hlo : 443 / 100000 < gaussianPDFReal 0 1 3 := by
    rw [hpdf_eq, ← one_div, lt_div_iff₀ hsqrt_pos]
    exact (mul_lt_mul_of_pos_left hsqrt_lt (by norm_num)).trans_eq (by norm_num)
  have hhi : gaussianPDFReal 0 1 3 < 4433 / 1000000 := by
    rw [hpdf_eq, ← one_div, div_lt_iff₀ hsqrt_pos]
    exact (by norm_num : (1 : ℝ) = 4433 / 1000000 * (1000000 / 4433)).trans_lt
      (mul_lt_mul_of_pos_left hsqrt_gt (by norm_num))
  exact ⟨hlo, hhi, hhi.trans (by norm_num)⟩

/-- Upper tail bound at $3\sigma$ via Mitrinović's inequality: $Q(3) < 15 / 10000$. -/
theorem gaussianQ_three_lt : gaussianQ 3 < 15 / 10000 := by
  have hmit := gaussianQ_lt_mitrinovic (by norm_num : (0 : ℝ) < 3)
  have hdiv : (8 : ℝ) / (3.1416 : ℝ) < 8 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d4
  have hrad_gt : (339 / 100 : ℝ) < √((3 : ℝ) ^ 2 + 8 / Real.pi) :=
    (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hden : (639 / 100 : ℝ) < 3 + √((3 : ℝ) ^ 2 + 8 / Real.pi) := by linarith
  have hnum_lt : 2 * gaussianPDFReal 0 1 3 < 2 * (444 / 100000) := by
    linarith [gaussianPDFReal_zero_one_three_bounds.2.2]
  have hq : 2 * gaussianPDFReal 0 1 3 / (3 + √((3 : ℝ) ^ 2 + 8 / Real.pi)) <
      (2 * (444 / 100000)) / (639 / 100) :=
    div_lt_div₀ hnum_lt hden.le (by positivity) (by positivity)
  linarith

/-- The standard normal $3\sigma$ interval mass lies in $(0.997, 1)$. -/
theorem gaussianReal_zero_one_Icc_neg_three_three_bounds :
    997 / 1000 < (gaussianReal 0 1).real (Set.Icc (-3) 3) ∧
      (gaussianReal 0 1).real (Set.Icc (-3) 3) < 1 := by
  have hv1 : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := NNReal.eq (by simp)
  have heq := gaussianReal_Icc_three_sigma_eq 0 (by norm_num : (0 : ℝ) < 1)
  rw [hv1] at heq
  simp only [mul_one, zero_sub, zero_add] at heq
  rw [heq]; exact ⟨by linarith [gaussianQ_three_lt], by linarith [gaussianQ_pos 3]⟩

private lemma inv_truncatedNormalThreeSigmaPDF_eq (μ : ℝ) {σ x : ℝ} (hσ : 0 < σ)
    (hx : x = μ + 3 * σ ∨ x = μ - 3 * σ) :
    (truncatedNormalThreeSigmaPDF μ σ x)⁻¹ =
      σ * (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3 := by
  have hmem : x ∈ Set.Icc (μ - 3 * σ) (μ + 3 * σ) := by
    rcases hx with rfl | rfl <;> constructor <;> linarith
  have hpdf : gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x =
      gaussianPDFReal 0 1 3 / σ := by
    rcases hx with rfl | rfl
    · exact gaussianPDFReal_add_three_mul μ hσ
    · exact gaussianPDFReal_sub_three_mul μ hσ
  rw [truncatedNormalThreeSigmaPDF_def, TauCeti.Probability.truncatedNormalPDFReal_of_mem hmem,
    hpdf, gaussianReal_Icc_three_sigma_eq μ hσ, inv_div, div_div_eq_mul_div, mul_comm _ σ]

/-- **Counterexample refuting the literal Lemma 1 formula (`paper.tex:834`)**: for every $\mu$,
$0 < \sigma \le 1$, and $k^* \ge 1$, $(p_{\mathrm{trunc}}(\mu + 3\sigma))^{-1} <
(0.0044\,\sigma)^{-1}$ and the $k^*$-th power reverses identically. -/
theorem exists_boundary_likelihood_ratio_lt_literal_lemma1 (μ : ℝ) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) {kStar : ℕ} (hk : 1 ≤ kStar) :
    (truncatedNormalThreeSigmaPDF μ σ (μ + 3 * σ))⁻¹ < ((44 / 10000 : ℝ) * σ)⁻¹ ∧
      ((truncatedNormalThreeSigmaPDF μ σ (μ + 3 * σ))⁻¹) ^ kStar <
        (((44 / 10000 : ℝ) * σ)⁻¹) ^ kStar := by
  rw [inv_truncatedNormalThreeSigmaPDF_eq μ hσ0 (Or.inl rfl)]
  have hphi_pos : 0 < gaussianPDFReal 0 1 3 := gaussianPDFReal_pos 0 1 3 one_ne_zero
  have hnum_lt : σ * (1 - 2 * gaussianQ 3) < σ :=
    mul_lt_of_lt_one_right hσ0 (by linarith [gaussianQ_pos 3])
  have hinv_phi : (gaussianPDFReal 0 1 3)⁻¹ < (44 / 10000 : ℝ)⁻¹ :=
    (inv_lt_inv₀ hphi_pos (by norm_num)).mpr
      ((by norm_num : (44 / 10000 : ℝ) < 443 / 100000).trans
        gaussianPDFReal_zero_one_three_bounds.1)
  have hσ_le_inv : σ ≤ σ⁻¹ := by rw [← one_div, le_div_iff₀ hσ0]; nlinarith
  have hbase_pos : 0 < σ * (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3 :=
    div_pos (mul_pos hσ0 (by linarith [gaussianQ_three_lt])) hphi_pos
  have hlt : σ * (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3 < ((44 / 10000 : ℝ) * σ)⁻¹ := by
    calc σ * (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3
        < σ * (gaussianPDFReal 0 1 3)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_right hnum_lt (inv_pos.mpr hphi_pos)
      _ ≤ σ * (44 / 10000 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv_phi.le hσ0.le
      _ ≤ σ⁻¹ * (44 / 10000 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hσ_le_inv (by norm_num)
      _ = ((44 / 10000 : ℝ) * σ)⁻¹ := by rw [mul_inv, mul_comm σ⁻¹ _]
  exact ⟨hlt, pow_lt_pow_left₀ hlt hbase_pos.le (Nat.pos_iff_ne_zero.mp hk)⟩

/-- **Repaired Lemma 1 boundary-density lower bound**: for any $\mu$ and $\sigma > 0$,
$(0.00445 / \sigma)^{-1} < (p_{\mathrm{trunc}}(\mu \pm 3\sigma))^{-1}$. -/
theorem inv_truncatedNormalThreeSigmaPDF_gt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((445 / 100000 : ℝ) / σ)⁻¹ < (truncatedNormalThreeSigmaPDF μ σ (μ + 3 * σ))⁻¹ ∧
      ((445 / 100000 : ℝ) / σ)⁻¹ < (truncatedNormalThreeSigmaPDF μ σ (μ - 3 * σ))⁻¹ := by
  have hphi_pos : 0 < gaussianPDFReal 0 1 3 := gaussianPDFReal_pos 0 1 3 one_ne_zero
  have hconst_lt : (445 / 100000 : ℝ)⁻¹ < (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3 := by
    rw [lt_div_iff₀ hphi_pos]
    have hmul := mul_lt_mul_of_pos_left gaussianPDFReal_zero_one_three_bounds.2.1
      (by norm_num : (0 : ℝ) < (445 / 100000 : ℝ)⁻¹)
    linarith [gaussianQ_three_lt,
      show (445 / 100000 : ℝ)⁻¹ * (4433 / 1000000) < 997 / 1000 by norm_num]
  have hbound : ((445 / 100000 : ℝ) / σ)⁻¹ <
      σ * (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3 := by
    calc ((445 / 100000 : ℝ) / σ)⁻¹ = σ * (445 / 100000 : ℝ)⁻¹ := by
          rw [inv_div, div_eq_mul_inv]
      _ < σ * ((1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3) :=
          mul_lt_mul_of_pos_left hconst_lt hσ
      _ = σ * (1 - 2 * gaussianQ 3) / gaussianPDFReal 0 1 3 := by ring
  rw [inv_truncatedNormalThreeSigmaPDF_eq μ hσ (Or.inl rfl),
    inv_truncatedNormalThreeSigmaPDF_eq μ hσ (Or.inr rfl)]
  exact ⟨hbound, hbound⟩

/-- Repaired multi-coordinate product bound over $k^* \ge 1$ clamped boundary coordinates
$j \in s \subseteq \mathrm{Fin}\,m$ under adversary density $q_j \ge q_0 > 0$:
$(q_0 / 0.00445)^{k^*} \prod_{j \in s} \sigma_j < \prod_{j \in s} q_j /
p_{\mathrm{trunc}}(\mu_j, \sigma_j, f_j)$. -/
theorem prod_clamped_likelihood_ratio_gt {m kStar : ℕ} (s : Finset (Fin m))
    (hs : s.card = kStar) (hk : 1 ≤ kStar) {μ σ f q : Fin m → ℝ} {q₀ : ℝ}
    (hq₀ : 0 < q₀) (hσ : ∀ j ∈ s, 0 < σ j)
    (hf : ∀ j ∈ s, f j = μ j + 3 * σ j ∨ f j = μ j - 3 * σ j)
    (hq : ∀ j ∈ s, q₀ ≤ q j) :
    (q₀ / (445 / 100000)) ^ kStar * (∏ j ∈ s, σ j) <
      ∏ j ∈ s, q j / truncatedNormalThreeSigmaPDF (μ j) (σ j) (f j) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (hs ▸ hk)
  have hterm : ∀ j ∈ s, q₀ * (σ j / (445 / 100000)) <
      q j / truncatedNormalThreeSigmaPDF (μ j) (σ j) (f j) := by
    intro j hj
    have hre := inv_truncatedNormalThreeSigmaPDF_gt (μ j) (hσ j hj)
    rw [inv_div] at hre
    have hinv_gt : σ j / (445 / 100000) < (truncatedNormalThreeSigmaPDF (μ j) (σ j) (f j))⁻¹ := by
      rcases hf j hj with hfj | hfj <;> rw [hfj]
      · exact hre.1
      · exact hre.2
    have hpos_lhs : 0 < σ j / (445 / 100000) := div_pos (hσ j hj) (by norm_num)
    calc q₀ * (σ j / (445 / 100000))
        < q₀ * (truncatedNormalThreeSigmaPDF (μ j) (σ j) (f j))⁻¹ :=
          mul_lt_mul_of_pos_left hinv_gt hq₀
      _ ≤ q j * (truncatedNormalThreeSigmaPDF (μ j) (σ j) (f j))⁻¹ :=
          mul_le_mul_of_nonneg_right (hq j hj) (hpos_lhs.trans hinv_gt).le
      _ = q j / truncatedNormalThreeSigmaPDF (μ j) (σ j) (f j) := (div_eq_mul_inv _ _).symm
  have hprod_lt := Finset.prod_lt_prod_of_nonempty₀
    (fun j hj ↦ mul_pos hq₀ (div_pos (hσ j hj) (by norm_num))) hterm hsne
  have hlhs : ∏ j ∈ s, (q₀ * (σ j / (445 / 100000))) =
      (q₀ / (445 / 100000)) ^ kStar * (∏ j ∈ s, σ j) := by
    rw [show (fun j : Fin m ↦ q₀ * (σ j / (445 / 100000))) =
        fun j ↦ (q₀ / (445 / 100000)) * σ j by funext j; ring,
      Finset.prod_mul_distrib, Finset.prod_const, hs]
  rwa [hlhs] at hprod_lt

/-! ### Singular Neyman–Pearson Boundary Tests and Multi-Checkpoint Convergence -/

/-- A randomized statistical test $\varphi : X \to [0, 1]$ is a measurable map into $[0, 1]$. -/
def IsRandomizedTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `IsRandomizedTest`. -/
lemma isRandomizedTest_def {X : Type*} [MeasurableSpace X] (φ : X → ℝ) :
    IsRandomizedTest φ = (Measurable φ ∧ ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Logical characterization of `IsRandomizedTest`. -/
@[simp]
theorem isRandomizedTest_iff {X : Type*} [MeasurableSpace X] (φ : X → ℝ) :
    IsRandomizedTest φ ↔ Measurable φ ∧ ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := by rfl

lemma IsRandomizedTest.measurable {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) : Measurable φ := hφ.1

lemma IsRandomizedTest.mem_Icc {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (x : X) : φ x ∈ Set.Icc (0 : ℝ) 1 := hφ.2 x

lemma IsRandomizedTest.nonneg {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (x : X) : 0 ≤ φ x := (hφ.2 x).1

lemma IsRandomizedTest.le_one {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (x : X) : φ x ≤ 1 := (hφ.2 x).2

lemma isRandomizedTest_indicator_one {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : IsRandomizedTest (s.indicator (1 : X → ℝ)) :=
  ⟨measurable_const.indicator hs, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩

/-- Rejection power $\beta_\varphi(\mu) = \int_X \varphi(x)\,d\mu(x)$ of a test $\varphi$. -/
def testPower {X : Type*} [MeasurableSpace X] (φ : X → ℝ) (μ : Measure X) : ℝ :=
  ∫ x, φ x ∂μ

/-- Definitional unfolding of `testPower`. -/
lemma testPower_def {X : Type*} [MeasurableSpace X] (φ : X → ℝ) (μ : Measure X) :
    testPower φ μ = ∫ x, φ x ∂μ := by rfl

@[simp]
lemma testPower_indicator_one {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) (μ : Measure X) : testPower (s.indicator 1) μ = μ.real s := by
  rw [testPower_def, integral_indicator_one hs]

lemma IsRandomizedTest.integrable {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable φ μ :=
  Integrable.of_mem_Icc 0 1 hφ.measurable.aemeasurable (ae_of_all μ hφ.mem_Icc)

lemma IsRandomizedTest.testPower_le_one {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) [IsProbabilityMeasure μ] : testPower φ μ ≤ 1 :=
  (integral_mono (hφ.integrable μ) (integrable_const 1) hφ.le_one).trans_eq (by simp)

/-- Most powerful level-$\alpha$ test predicate for $H_0 : P_0$ against $H_1 : P_1$. -/
def IsMostPowerfulTest {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (α : ℝ) (φStar : X → ℝ) : Prop :=
  IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
    ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α → testPower φ P₁ ≤ testPower φStar P₁

/-- Definitional unfolding of `IsMostPowerfulTest`. -/
lemma isMostPowerfulTest_def {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (α : ℝ) (φStar : X → ℝ) :
    IsMostPowerfulTest P₀ P₁ α φStar = (IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
      ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α → testPower φ P₁ ≤ testPower φStar P₁) := by
  rfl

/-- Logical characterization of `IsMostPowerfulTest`. -/
@[simp]
theorem isMostPowerfulTest_iff {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} {α : ℝ} {φStar : X → ℝ} :
    IsMostPowerfulTest P₀ P₁ α φStar ↔ IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
      ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α → testPower φ P₁ ≤ testPower φStar P₁ := by
  rfl

/-- Singular-support Neyman–Pearson test $\mathbf{1}_{\{p_0 = 0 \wedge p_1 > 0\}}$ where
$p_i = \frac{d P_i}{d(P_0 + P_1)}$. -/
def npSingularTest {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (x : X) : ℝ :=
  if (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧ 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1 else 0

/-- Definitional unfolding of `npSingularTest`. -/
lemma npSingularTest_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    npSingularTest P₀ P₁ = fun x ↦
      if (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧ 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1 else 0 :=
  by rfl

@[simp]
lemma npSingularTest_apply {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (x : X) :
    npSingularTest P₀ P₁ x =
      if (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧ 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1 else 0 :=
  by rfl

private lemma ac_add_right {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁

private lemma ac_add_left {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    P₁ ≪ P₀ + P₁ := by
  rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀

/-- `npSingularTest P₀ P₁` is a randomized test. -/
theorem isRandomizedTest_npSingularTest {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    IsRandomizedTest (npSingularTest P₀ P₁) := by
  have hm0 := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
  have hm1 := (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
  refine ⟨Measurable.ite ((measurableSet_eq_fun hm0 measurable_const).inter
      (measurableSet_lt measurable_const hm1)) measurable_const measurable_const, fun x ↦ ?_⟩
  rw [npSingularTest_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `npSingularTest P₀ P₁` has exact Type I level $0$ under $P_0$. -/
theorem testPower_npSingularTest_left {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] : testPower (npSingularTest P₀ P₁) P₀ = 0 := by
  have hac := ac_add_right P₀ P₁
  have hpos : ∀ᵐ x ∂P₀, 0 < (P₀.rnDeriv (P₀ + P₁) x).toReal := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (P₀.rnDeriv_lt_top (P₀ + P₁))] with x hx0
      hxt
    exact ENNReal.toReal_pos hx0.ne' hxt.ne
  rw [testPower_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpos] with x hx
  simp [npSingularTest_apply, hx.ne']

/-- `npSingularTest P₀ P₁` is most powerful at level $\alpha = 0$. -/
theorem isMostPowerfulTest_npSingularTest {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] :
    IsMostPowerfulTest P₀ P₁ 0 (npSingularTest P₀ P₁) := by
  have hsing := isRandomizedTest_npSingularTest P₀ P₁
  refine ⟨hsing, (testPower_npSingularTest_left P₀ P₁).le, fun φ hφ hφ0 ↦ ?_⟩
  have h0_eq : ∫ x, φ x ∂P₀ = 0 := le_antisymm hφ0 (integral_nonneg hφ.nonneg)
  have hφ_mul_zero : (fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal * φ x) =ᵐ[P₀ + P₁] 0 := by
    have hint_mul := (integrable_toReal_rnDeriv_mul_iff (ac_add_right P₀ P₁)).2 (hφ.integrable P₀)
    refine (integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hφ.nonneg x)) hint_mul).1 ?_
    rw [integral_toReal_rnDeriv_mul (ac_add_right P₀ P₁), h0_eq]
  have hac1 := ac_add_left P₀ P₁
  rw [testPower_def, testPower_def, ← integral_toReal_rnDeriv_mul hac1,
    ← integral_toReal_rnDeriv_mul hac1]
  refine integral_mono_ae ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hφ.integrable P₁))
    ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hsing.integrable P₁)) ?_
  filter_upwards [hφ_mul_zero] with x hx
  dsimp only [Pi.zero_apply] at hx
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (P₁.rnDeriv (P₀ + P₁) x).toReal) with h1 | h1
  · simp [← h1]
  · rcases eq_or_lt_of_le
        (ENNReal.toReal_nonneg : 0 ≤ (P₀.rnDeriv (P₀ + P₁) x).toReal) with h0 | h0
    · rw [npSingularTest_apply, ite_eq_left_iff.mpr (fun hneg ↦ absurd ⟨h0.symm, h1⟩ hneg),
        mul_one]
      exact mul_le_of_le_one_right h1.le (hφ.le_one x)
    · rw [(mul_eq_zero.mp hx).resolve_left h0.ne', mul_zero, npSingularTest_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h0.ne'), mul_zero]

private lemma pi_preimage_eq_pi_update {X : Type*} {n : ℕ} (i : Fin n) (S : Set X) :
    (fun x : Fin n → X ↦ x i) ⁻¹' S = Set.univ.pi (Function.update (fun _ ↦ Set.univ) i S) := by
  classical
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa using hx i⟩
  by_cases hj : j = i
  · subst hj; simpa using hx
  · simp [Function.update_of_ne hj]

/-- When $0 < \sigma$, `truncatedNormalThreeSigmaMeasure μ σ` is a probability measure. -/
theorem isProbabilityMeasure_truncatedNormalThreeSigmaMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (truncatedNormalThreeSigmaMeasure μ σ) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
    NNReal.ne_iff.mp (by simpa using (sq_pos_of_pos hσ).ne')
  have hlt : ((μ - 3 * σ : ℝ) : EReal) < ((μ + 3 * σ : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv hlt
    (fun x hx ↦ Ioo_subset_Icc_self
      ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩)

/-- For $0 < \sigma$, `truncatedNormalThreeSigmaMeasure μ σ` assigns zero mass to
$\{\mu - 3\sigma, \mu + 3\sigma\}$. -/
theorem truncatedNormalThreeSigmaMeasure_boundary_eq_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    truncatedNormalThreeSigmaMeasure μ σ ({μ - 3 * σ, μ + 3 * σ} : Set ℝ) = 0 := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
    NNReal.ne_iff.mp (by simpa using (sq_pos_of_pos hσ).ne')
  let _ : NullSingletonClass (truncatedNormalThreeSigmaMeasure μ σ) :=
    TauCeti.Probability.nullSingletonClass_truncatedNormalMeasure μ hv _
  exact ((Set.finite_singleton _).insert _).measure_zero _

/-- Boundary face $\{\mathbf{f} \in \mathbb{R}^m \mid \exists j,\, f_j = \mu_j \pm 3\sigma_j\}$
targeted by clamping adversary $\mathcal{A}_2$. -/
def boundaryFace {m : ℕ} (μ σ : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {f | ∃ j : Fin m, f j = μ j - 3 * σ j ∨ f j = μ j + 3 * σ j}

/-- Definitional unfolding of `boundaryFace`. -/
lemma boundaryFace_def {m : ℕ} (μ σ : Fin m → ℝ) :
    boundaryFace μ σ = {f | ∃ j : Fin m, f j = μ j - 3 * σ j ∨ f j = μ j + 3 * σ j} := by rfl

/-- Measurability of `boundaryFace μ σ`. -/
theorem measurableSet_boundaryFace {m : ℕ} (μ σ : Fin m → ℝ) :
    MeasurableSet (boundaryFace μ σ) := by
  rw [show boundaryFace μ σ = ⋃ j : Fin m,
      (fun f : Fin m → ℝ ↦ f j) ⁻¹' ({μ j - 3 * σ j, μ j + 3 * σ j} : Set ℝ) by
    ext f; simp [boundaryFace_def]]
  exact MeasurableSet.iUnion fun j ↦
    ((measurableSet_singleton _).union (measurableSet_singleton _)).preimage
      (measurable_pi_apply j)

/-- Product of independent truncated-normal marginals assigns zero mass to `boundaryFace μ σ`. -/
theorem pi_truncatedNormalThreeSigmaMeasure_boundaryFace_eq_zero {m : ℕ} (μ : Fin m → ℝ)
    {σ : Fin m → ℝ} (hσ : ∀ j, 0 < σ j) :
    Measure.pi (fun j ↦ truncatedNormalThreeSigmaMeasure (μ j) (σ j)) (boundaryFace μ σ) = 0 := by
  let _ : ∀ j, IsProbabilityMeasure (truncatedNormalThreeSigmaMeasure (μ j) (σ j)) :=
    fun j ↦ isProbabilityMeasure_truncatedNormalThreeSigmaMeasure (μ j) (hσ j)
  rw [show boundaryFace μ σ = ⋃ j : Fin m,
      (fun f : Fin m → ℝ ↦ f j) ⁻¹' ({μ j - 3 * σ j, μ j + 3 * σ j} : Set ℝ) by
    ext f; simp [boundaryFace_def], measure_iUnion_null_iff]
  intro j
  rw [pi_preimage_eq_pi_update j _, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by
    simpa [Function.update_self] using truncatedNormalThreeSigmaMeasure_boundary_eq_zero (μ j)
      (hσ j))

/-- **Level-0 Neyman–Pearson optimality of the boundary indicator test**: if $P_0(B) = 0$ and
$P_1|_{B^c} \ll P_0$, then `B.indicator 1` has level $0$, power $P_1^{\mathrm{r}}(B)$, and is
most powerful at level $0$. -/
theorem testPower_indicator_boundary_zero_and_mostPowerful {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] {B : Set X}
    (hB : MeasurableSet B) (hP₀B : P₀ B = 0) (hP₁ac : P₁.restrict Bᶜ ≪ P₀) :
    testPower (B.indicator 1) P₀ = 0 ∧
      testPower (B.indicator 1) P₁ = P₁.real B ∧
      IsMostPowerfulTest P₀ P₁ 0 (B.indicator 1) := by
  have hpow0 : testPower (B.indicator 1) P₀ = 0 := by
    rw [testPower_indicator_one hB, Measure.real, hP₀B, ENNReal.toReal_zero]
  have hpow1 : testPower (B.indicator 1) P₁ = P₁.real B := testPower_indicator_one hB P₁
  refine ⟨hpow0, hpow1, isRandomizedTest_indicator_one hB, hpow0.le, fun φ hφ hφ0 ↦ ?_⟩
  have h0_eq : ∫ x, φ x ∂P₀ = 0 := le_antisymm hφ0 (integral_nonneg hφ.nonneg)
  have hφ_ae0 : φ =ᵐ[P₀] 0 := (integral_eq_zero_iff_of_nonneg hφ.nonneg (hφ.integrable P₀)).1 h0_eq
  have hint_compl : ∫ x in Bᶜ, φ x ∂P₁ = 0 := integral_eq_zero_of_ae (hP₁ac.ae_eq hφ_ae0)
  have hsplit := integral_add_compl hB (hφ.integrable P₁)
  rw [hint_compl, add_zero] at hsplit
  have hle_B : ∫ x in B, φ x ∂P₁ ≤ ∫ _ in B, (1 : ℝ) ∂P₁ :=
    setIntegral_mono_on (hφ.integrable P₁).integrableOn
      (integrableOn_const (measure_ne_top P₁ B)) hB fun x _ ↦ hφ.le_one x
  have hset1 : ∫ _ in B, (1 : ℝ) ∂P₁ = P₁.real B := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [testPower_def, ← hsplit, hpow1]
  exact hle_B.trans_eq hset1

/-- Level-0 singular Neyman–Pearson power lower bound via `npSingularTest`: whenever $P_0(B) = 0$,
`npSingularTest P₀ P₁` has level $0$, is most powerful at level $0$, and has power at least
$P_1^{\mathrm{r}}(B)$. -/
theorem npSingularTest_boundary_power_ge {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] {B : Set X}
    (hB : MeasurableSet B) (hP₀B : P₀ B = 0) :
    testPower (npSingularTest P₀ P₁) P₀ = 0 ∧
      IsMostPowerfulTest P₀ P₁ 0 (npSingularTest P₀ P₁) ∧
      P₁.real B ≤ testPower (npSingularTest P₀ P₁) P₁ := by
  have hmp := isMostPowerfulTest_npSingularTest P₀ P₁
  have hB_pow0 : testPower (B.indicator 1) P₀ = 0 := by
    rw [testPower_indicator_one hB, Measure.real, hP₀B, ENNReal.toReal_zero]
  refine ⟨testPower_npSingularTest_left P₀ P₁, hmp, ?_⟩
  rw [← testPower_indicator_one hB P₁]
  exact hmp.2.2 (B.indicator 1) (isRandomizedTest_indicator_one hB) hB_pow0.le

/-- Session-level boundary detection event across $n$ checkpoints: some coordinate lies in $B$. -/
def sessionBoundaryEvent {X : Type*} (n : ℕ) (B : Set X) : Set (Fin n → X) :=
  {x | ∃ i : Fin n, x i ∈ B}

/-- Definitional unfolding of `sessionBoundaryEvent`. -/
lemma sessionBoundaryEvent_def {X : Type*} (n : ℕ) (B : Set X) :
    sessionBoundaryEvent n B = {x | ∃ i : Fin n, x i ∈ B} := by rfl

/-- Measurability of `sessionBoundaryEvent n B`. -/
theorem measurableSet_sessionBoundaryEvent {X : Type*} [MeasurableSpace X] (n : ℕ) {B : Set X}
    (hB : MeasurableSet B) : MeasurableSet (sessionBoundaryEvent n B) := by
  rw [show sessionBoundaryEvent n B = ⋃ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' B by
    ext x; simp [sessionBoundaryEvent_def]]
  exact MeasurableSet.iUnion fun i ↦ hB.preimage (measurable_pi_apply i)

/-- Over $n$ independent checkpoints, `sessionBoundaryEvent n B` has level $0$ under $P_0^n$,
false-negative rate $(1 - p_{\mathrm{clamp}})^n$ under $P_1^n$, and power converging to $1$. -/
theorem tendsto_session_boundary_detection_one {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {B : Set X}
    (hB : MeasurableSet B) (hP₀B : P₀ B = 0) {p_clamp : ℝ} (hp : P₁.real B = p_clamp)
    (hp_pos : 0 < p_clamp) :
    (∀ n : ℕ,
      testPower ((sessionBoundaryEvent n B).indicator 1) (Measure.pi fun _ : Fin n ↦ P₀) = 0 ∧
      1 - (Measure.pi fun _ : Fin n ↦ P₁).real (sessionBoundaryEvent n B) =
        (1 - p_clamp) ^ n) ∧
    Filter.Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ P₁).real (sessionBoundaryEvent n B))
      Filter.atTop (𝓝 1) := by
  have hp_le_one : p_clamp ≤ 1 := hp ▸ measureReal_le_one
  have hmain : ∀ n : ℕ,
      testPower ((sessionBoundaryEvent n B).indicator 1) (Measure.pi fun _ : Fin n ↦ P₀) = 0 ∧
      1 - (Measure.pi fun _ : Fin n ↦ P₁).real (sessionBoundaryEvent n B) =
        (1 - p_clamp) ^ n := by
    intro n
    have hsn := measurableSet_sessionBoundaryEvent n hB
    have hpi0 : Measure.pi (fun _ : Fin n ↦ P₀) (sessionBoundaryEvent n B) = 0 := by
      rw [show sessionBoundaryEvent n B = ⋃ i : Fin n, (fun x : Fin n → X ↦ x i) ⁻¹' B by
        ext x; simp [sessionBoundaryEvent_def], measure_iUnion_null_iff]
      intro i
      rw [pi_preimage_eq_pi_update i B, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Function.update_self, hP₀B])
    have hpow0 :
        testPower ((sessionBoundaryEvent n B).indicator 1) (Measure.pi fun _ : Fin n ↦ P₀) = 0 := by
      rw [testPower_indicator_one hsn, Measure.real, hpi0, ENNReal.toReal_zero]
    have hcompl : (sessionBoundaryEvent n B)ᶜ = Set.univ.pi (fun _ : Fin n ↦ Bᶜ) := by
      ext x; simp [sessionBoundaryEvent_def]
    have hpi1_compl :
        (Measure.pi fun _ : Fin n ↦ P₁).real (sessionBoundaryEvent n B)ᶜ = (1 - p_clamp) ^ n := by
      rw [hcompl, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin,
        ENNReal.toReal_pow]
      have hc : (P₁ Bᶜ).toReal = 1 - p_clamp := by
        change P₁.real Bᶜ = 1 - p_clamp
        rw [measureReal_compl hB, probReal_univ, hp]
      rw [hc]
    rw [measureReal_compl hsn, probReal_univ] at hpi1_compl
    exact ⟨hpow0, by linarith⟩
  refine ⟨hmain, ?_⟩
  have hten := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp_le_one) (by linarith))
  rw [sub_zero] at hten
  exact hten.congr fun n ↦ by linarith [(hmain n).2]

/-- Mutually independent checkpoint boundary-avoidance corollary via `iIndepSet`: if
per-checkpoint non-boundary events $E_i$ satisfy $P^{\mathrm{r}}(E_i) \le 1 - p_{\mathrm{clamp}}$,
then session non-detection is at most $(1 - p_{\mathrm{clamp}})^n$. -/
theorem session_boundary_detection_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {E : Fin n → Set Ω} {p_clamp : ℝ} (hindep : ProbabilityTheory.iIndepSet E P)
    (hE : ∀ i : Fin n, P.real (E i) ≤ 1 - p_clamp) :
    1 - (1 - p_clamp) ^ n ≤ 1 - P.real (⋂ i : Fin n, E i) := by
  linarith [measureReal_iInter_le_pow_of_iIndepSet hindep hE]

/-- General multi-checkpoint detection convergence: if randomized tests $\varphi_n$ satisfy
$1 - \beta_{\varphi_n}(P_n) \le \beta^n$ with $\beta \in [0, 1)$, then
$\beta_{\varphi_n}(P_n) \to 1$. -/
theorem tendsto_testPower_of_falseNeg_le_pow {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (φ : ∀ n, Ω n → ℝ)
    (hφ : ∀ n, IsRandomizedTest (φ n)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hfn : ∀ n, 1 - testPower (φ n) (P n) ≤ β ^ n) :
    Filter.Tendsto (fun n : ℕ ↦ testPower (φ n) (P n)) Filter.atTop (𝓝 1) := by
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - β ^ n) Filter.atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1)
    rwa [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ by linarith [hfn n]) (fun n ↦ (hφ n).testPower_le_one (P n))

/-- Independent $n$-checkpoint OR-combined randomized test
$\psi_n(x_1, \dots, x_n) = 1 - \prod_{i=1}^n (1 - \varphi(x_i))$. -/
def sessionOrTest {X : Type*} (n : ℕ) (φ : X → ℝ) (x : Fin n → X) : ℝ :=
  1 - ∏ i : Fin n, (1 - φ (x i))

/-- Definitional unfolding of `sessionOrTest`. -/
lemma sessionOrTest_def {X : Type*} (n : ℕ) (φ : X → ℝ) (x : Fin n → X) :
    sessionOrTest n φ x = 1 - ∏ i : Fin n, (1 - φ (x i)) := by rfl

/-- `sessionOrTest n φ` is a randomized test whenever `φ` is a randomized test. -/
theorem isRandomizedTest_sessionOrTest {X : Type*} [MeasurableSpace X] (n : ℕ) {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) : IsRandomizedTest (sessionOrTest n φ) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · change Measurable fun x : Fin n → X ↦ 1 - ∏ i : Fin n, (1 - φ (x i))
    exact measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_const.sub (hφ.measurable.comp (measurable_pi_apply i)))
  · rw [sessionOrTest_def]
    have h0 := Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ sub_nonneg.mpr (hφ.le_one (x i))
    have h1 := Finset.prod_le_one₀ (s := Finset.univ)
      (fun i _ ↦ sub_nonneg.mpr (hφ.le_one (x i)))
      (fun i _ ↦ sub_le_self 1 (hφ.nonneg (x i)))
    exact ⟨by linarith, by linarith⟩

/-- Exact power of `sessionOrTest n φ` under $P^n$:
$\beta_{\psi_n}(P^n) = 1 - (1 - \beta_\varphi(P))^n$. -/
theorem testPower_sessionOrTest_pi {X : Type*} [MeasurableSpace X] (n : ℕ) (P : Measure X)
    [IsProbabilityMeasure P] {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    testPower (sessionOrTest n φ) (Measure.pi fun _ : Fin n ↦ P) =
      1 - (1 - testPower φ P) ^ n := by
  have hint_prod : Integrable (fun x : Fin n → X ↦ ∏ i : Fin n, (1 - φ (x i)))
      (Measure.pi fun _ : Fin n ↦ P) := by
    refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun x ↦ ⟨?_, ?_⟩)
    · exact (Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_const.sub (hφ.measurable.comp (measurable_pi_apply i))).aemeasurable
    · exact Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hφ.le_one (x i))
    · exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hφ.le_one (x i)))
        (fun i _ ↦ sub_le_self 1 (hφ.nonneg (x i)))
  rw [testPower_def]
  simp_rw [sessionOrTest_def]
  rw [integral_sub (integrable_const 1) hint_prod, integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_fintype_prod_eq_pow (fun y : X ↦ 1 - φ y), Fintype.card_fin,
    integral_sub (integrable_const 1) (hφ.integrable P), integral_const, probReal_univ, one_smul,
    testPower_def]

/-- Multi-checkpoint detection power convergence for any randomized test $\varphi$ with
$1 - \beta_\varphi(P_1) \le \beta < 1$. -/
theorem tendsto_testPower_sessionOrTest_pi {X : Type*} [MeasurableSpace X] (P₁ : Measure X)
    [IsProbabilityMeasure P₁] {φ : X → ℝ} (hφ : IsRandomizedTest φ) {β : ℝ} (hβ1 : β < 1)
    (hfn : 1 - testPower φ P₁ ≤ β) :
    Filter.Tendsto (fun n : ℕ ↦
        testPower (sessionOrTest n φ) (Measure.pi fun _ : Fin n ↦ P₁))
      Filter.atTop (𝓝 1) := by
  have hβ0 : 0 ≤ β := (sub_nonneg.mpr (hφ.testPower_le_one P₁)).trans hfn
  refine tendsto_testPower_of_falseNeg_le_pow (fun n ↦ Measure.pi fun _ : Fin n ↦ P₁)
    (fun n ↦ sessionOrTest n φ) (fun n ↦ isRandomizedTest_sessionOrTest n hφ) hβ0 hβ1 fun n ↦ ?_
  rw [testPower_sessionOrTest_pi n P₁ hφ]
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr (hφ.testPower_le_one P₁)) hfn n]

/-! ### Section VII.B & VIII.F: Mahalanobis Augmentation, AR(1) Check, and R1CS Counts -/

/-- Mahalanobis distance constraint (`paper.tex:837`):
$(\mathbf{f} - \boldsymbol{\mu})^\top \Sigma^{-1} (\mathbf{f} - \boldsymbol{\mu}) \le
\tau_{\mathrm{thresh}}$. -/
def SatisfiesMahalanobisConstraint {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold : ℝ) (f : EuclideanSpace ℝ (Fin m)) : Prop :=
  ProbabilityTheory.mahalanobisForm cov (f - μ) ≤ threshold

/-- Definitional unfolding of `SatisfiesMahalanobisConstraint`. -/
lemma satisfiesMahalanobisConstraint_def {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold : ℝ) (f : EuclideanSpace ℝ (Fin m)) :
    SatisfiesMahalanobisConstraint μ cov threshold f =
      (ProbabilityTheory.mahalanobisForm cov (f - μ) ≤ threshold) := by rfl

/-- Logical characterization of `SatisfiesMahalanobisConstraint`. -/
@[simp]
theorem satisfiesMahalanobisConstraint_iff {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold : ℝ) (f : EuclideanSpace ℝ (Fin m)) :
    SatisfiesMahalanobisConstraint μ cov threshold f ↔
      ProbabilityTheory.mahalanobisForm cov (f - μ) ≤ threshold := by rfl

private lemma inv_smul_matrix {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    (S : Matrix n n ℝ) : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
  by_cases hS : IsUnit S.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Matrix.nonsing_inv_mul _ hS]
  · have hcS : ¬ IsUnit (c • S).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
      exact Or.inr fun h ↦ hS (isUnit_iff_ne_zero.mpr h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcS, Matrix.nonsing_inv_apply_not_isUnit _ hS,
      smul_zero]

/-- Equivalence between `SatisfiesMahalanobisConstraint` and membership in
`Matrix.quadraticEllipsoid` for any positive threshold. -/
theorem satisfiesMahalanobisConstraint_iff_mem_quadraticEllipsoid {m : ℕ}
    (μ : EuclideanSpace ℝ (Fin m)) (cov : Matrix (Fin m) (Fin m) ℝ) {threshold : ℝ}
    (hthresh : 0 < threshold) (f : EuclideanSpace ℝ (Fin m)) :
    SatisfiesMahalanobisConstraint μ cov threshold f ↔
      f ∈ Matrix.quadraticEllipsoid μ (threshold • cov) := by
  have hlin : (threshold • cov)⁻¹.toEuclideanLin (f - μ) =
      threshold⁻¹ • cov⁻¹.toEuclideanLin (f - μ) := by
    rw [inv_smul_matrix hthresh.ne', map_smul, LinearMap.smul_apply]
  rw [satisfiesMahalanobisConstraint_iff, Matrix.mem_quadraticEllipsoid_iff, hlin,
    real_inner_smul_right, ← ProbabilityTheory.mahalanobisForm_def, inv_mul_le_one₀ hthresh]

/-- Convexity of the Mahalanobis acceptance ellipsoid whenever $\Sigma$ is positive definite. -/
theorem convex_satisfiesMahalanobisConstraint {m : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef) (threshold : ℝ) :
    Convex ℝ {f : EuclideanSpace ℝ (Fin m) | SatisfiesMahalanobisConstraint μ cov threshold f} := by
  rcases lt_trichotomy threshold 0 with ht | rfl | ht
  · have hemp : {f : EuclideanSpace ℝ (Fin m) | SatisfiesMahalanobisConstraint μ cov threshold f} =
        ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        satisfiesMahalanobisConstraint_iff]
      exact lt_of_lt_of_le ht (ProbabilityTheory.mahalanobisForm_nonneg hcov (f - μ))
    rw [hemp]; exact convex_empty
  · have hsing : {f : EuclideanSpace ℝ (Fin m) | SatisfiesMahalanobisConstraint μ cov 0 f} =
        {μ} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, satisfiesMahalanobisConstraint_iff]
      constructor
      · intro hf
        exact sub_eq_zero.mp ((ProbabilityTheory.mahalanobisForm_eq_zero_iff hcov (f - μ)).mp
          (le_antisymm hf (ProbabilityTheory.mahalanobisForm_nonneg hcov (f - μ))))
      · rintro rfl; simp
    rw [hsing]; exact convex_singleton μ
  · rw [show {f : EuclideanSpace ℝ (Fin m) | SatisfiesMahalanobisConstraint μ cov threshold f} =
        Matrix.quadraticEllipsoid μ (threshold • cov) by
      ext f; exact satisfiesMahalanobisConstraint_iff_mem_quadraticEllipsoid μ cov ht f]
    exact Matrix.convex_quadraticEllipsoid μ (hcov.smul ht)

/-- Sum-of-squares formula for `ProbabilityTheory.mahalanobisForm` under a nondegenerate diagonal
covariance matrix $\Sigma = \mathrm{diag}(\sigma_1^2, \dots, \sigma_m^2)$. -/
theorem mahalanobisForm_diagonal {m : ℕ} (μ : EuclideanSpace ℝ (Fin m)) {σ : Fin m → ℝ}
    (hσ : ∀ j, σ j ≠ 0) (f : EuclideanSpace ℝ (Fin m)) :
    ProbabilityTheory.mahalanobisForm (Matrix.diagonal fun j ↦ (σ j) ^ 2) (f - μ) =
      ∑ j : Fin m, ((f j - μ j) / σ j) ^ 2 := by
  have hinv : (Matrix.diagonal fun j : Fin m ↦ (σ j) ^ 2)⁻¹ =
      Matrix.diagonal fun j ↦ ((σ j) ^ 2)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal,
      show (fun j : Fin m ↦ (σ j) ^ 2 * ((σ j) ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) from
        funext fun j ↦ mul_inv_cancel₀ (pow_ne_zero 2 (hσ j)),
      Matrix.diagonal_one]
  rw [ProbabilityTheory.mahalanobisForm_def, Matrix.inner_toEuclideanLin_eq_dotProduct, hinv]
  simp only [dotProduct, Matrix.mulVec_diagonal, WithLp.ofLp_sub, Pi.sub_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (f j - μ j) * (((σ j) ^ 2)⁻¹ * (f j - μ j)) = ((f j - μ j) / σ j) ^ 2
  rw [← inv_pow, div_eq_mul_inv]
  ring

/-- Lower bound on diagonal Mahalanobis squared distance when $k^*$ coordinates sit on the
$3\sigma$-boundary: $9 k^* \le d_M^2(\mathbf{f}, \boldsymbol{\mu})$. -/
theorem mahalanobisForm_diagonal_clamped_ge {m kStar : ℕ} (μ : EuclideanSpace ℝ (Fin m))
    {σ : Fin m → ℝ} (hσ : ∀ j, 0 < σ j) (f : EuclideanSpace ℝ (Fin m))
    (s : Finset (Fin m)) (hs : s.card = kStar) (hf : ∀ j ∈ s, |f j - μ j| = 3 * σ j) :
    9 * (kStar : ℝ) ≤
      ProbabilityTheory.mahalanobisForm (Matrix.diagonal fun j ↦ (σ j) ^ 2) (f - μ) := by
  classical
  rw [mahalanobisForm_diagonal μ (fun j ↦ (hσ j).ne') f]
  have hsum_le : ∑ j ∈ s, ((f j - μ j) / σ j) ^ 2 ≤ ∑ j : Fin m, ((f j - μ j) / σ j) ^ 2 := by
    rw [show ∑ j ∈ s, ((f j - μ j) / σ j) ^ 2 =
        ∑ j : Fin m, if j ∈ s then ((f j - μ j) / σ j) ^ 2 else 0 by
      rw [← Finset.sum_filter]; congr 1; ext j; simp]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hterm : ∑ j ∈ s, ((f j - μ j) / σ j) ^ 2 = 9 * (kStar : ℝ) := by
    calc ∑ j ∈ s, ((f j - μ j) / σ j) ^ 2
        = ∑ _j ∈ s, (9 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
          rw [div_pow, ← sq_abs (f j - μ j), hf j hj]; field_simp [(hσ j).ne']; ring
      _ = 9 * (kStar : ℝ) := by rw [Finset.sum_const, hs, nsmul_eq_mul, mul_comm]
  linarith

/-- For $m = 12$ and diagonal $\Sigma = \mathrm{diag}(\sigma_j^2)$, clamping all $12$ coordinates to
$\mu_j \pm 3\sigma_j$ satisfies (C2) behavioral range yet has squared Mahalanobis distance $108$,
violating `SatisfiesMahalanobisConstraint` for every threshold $< 108$. -/
theorem clamped_boundary_violates_mahalanobis_of_lt (μ : EuclideanSpace ℝ (Fin 12))
    {σ : Fin 12 → ℝ} (hσ : ∀ j, 0 < σ j) (f : EuclideanSpace ℝ (Fin 12))
    (hf : ∀ j : Fin 12, f j = μ j + 3 * σ j ∨ f j = μ j - 3 * σ j)
    {threshold : ℝ} (ht : threshold < 108) :
    SatisfiesBehavioralRange μ.ofLp σ f.ofLp 3 ∧
      ProbabilityTheory.mahalanobisForm (Matrix.diagonal fun j ↦ (σ j) ^ 2) (f - μ) = 108 ∧
      ¬ SatisfiesMahalanobisConstraint μ (Matrix.diagonal fun j ↦ (σ j) ^ 2) threshold f := by
  have habs : ∀ j : Fin 12, |f j - μ j| = 3 * σ j := fun j ↦ by
    rcases hf j with hfj | hfj <;> rw [hfj]
    · rw [add_sub_cancel_left, abs_of_pos (mul_pos (by norm_num) (hσ j))]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (mul_pos (by norm_num) (hσ j))]
  have hrange : SatisfiesBehavioralRange μ.ofLp σ f.ofLp 3 :=
    (satisfiesBehavioralRange_iff_abs_sub_le _ _ _ _).mpr fun j ↦ (habs j).le
  have hmah :
      ProbabilityTheory.mahalanobisForm (Matrix.diagonal fun j ↦ (σ j) ^ 2) (f - μ) = 108 := by
    rw [mahalanobisForm_diagonal μ (fun j ↦ (hσ j).ne') f]
    calc ∑ j : Fin 12, ((f j - μ j) / σ j) ^ 2
        = ∑ _j : Fin 12, (9 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          rw [div_pow, ← sq_abs (f j - μ j), habs j]; field_simp [(hσ j).ne']; ring
      _ = 108 := by norm_num
  refine ⟨hrange, hmah, ?_⟩
  rw [satisfiesMahalanobisConstraint_iff, hmah]; linarith

/-- Empirical Pearson correlation coefficient of two finite real vectors `x, y : ι → ℝ` built
on `ProbabilityTheory.centerVec` and `ProbabilityTheory.centeredL2Norm`. -/
def empiricalCorrelation {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  (∑ i : ι, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) /
    (ProbabilityTheory.centeredL2Norm x * ProbabilityTheory.centeredL2Norm y)

/-- Definitional unfolding of `empiricalCorrelation`. -/
lemma empiricalCorrelation_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    empiricalCorrelation x y =
      (∑ i : ι, ProbabilityTheory.centerVec x i * ProbabilityTheory.centerVec y i) /
        (ProbabilityTheory.centeredL2Norm x * ProbabilityTheory.centeredL2Norm y) := by rfl

/-- Cauchy–Schwarz bound for `empiricalCorrelation`: $|r(x, y)| \le 1$. -/
theorem abs_empiricalCorrelation_le_one {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |empiricalCorrelation x y| ≤ 1 := by
  rw [empiricalCorrelation_def]
  have hden_nn : 0 ≤ ProbabilityTheory.centeredL2Norm x * ProbabilityTheory.centeredL2Norm y :=
    mul_nonneg (ProbabilityTheory.centeredL2Norm_nonneg x)
      (ProbabilityTheory.centeredL2Norm_nonneg y)
  rcases eq_or_lt_of_le hden_nn with h0 | hpos
  · rw [← h0, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (ProbabilityTheory.centerVec x) (ProbabilityTheory.centerVec y)
    rw [ProbabilityTheory.sum_sq_centerVec, ProbabilityTheory.sum_sq_centerVec, ← mul_pow] at hcs
    have hsqrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hden_nn] at hsqrt

/-- Any non-constant vector has self-correlation `1`. -/
theorem empiricalCorrelation_self {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) :
    empiricalCorrelation x x = 1 := by
  have hnorm_pos : 0 < ProbabilityTheory.centeredL2Norm x :=
    (ProbabilityTheory.centeredL2Norm_pos_iff_exists_ne x).mpr hx
  rw [empiricalCorrelation_def]
  simp_rw [← sq, ProbabilityTheory.sum_sq_centerVec, sq]
  exact div_self (mul_pos hnorm_pos hnorm_pos).ne'

/-- Constant-shift invariance in the second argument of `empiricalCorrelation`. -/
theorem empiricalCorrelation_add_const_right {ι : Type*} [Fintype ι] (x y : ι → ℝ) (c : ℝ) :
    empiricalCorrelation x (fun i ↦ y i + c) = empiricalCorrelation x y := by
  simp only [empiricalCorrelation_def, ProbabilityTheory.centerVec_add_const,
    ProbabilityTheory.centeredL2Norm_add_const]

/-- Empirical lag-1 autocorrelation $r_1$ of a real trajectory $x_0, \dots, x_n$. -/
def lagOneAutocorrelation {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  empiricalCorrelation (fun i : Fin n ↦ x i.castSucc) (fun i : Fin n ↦ x i.succ)

/-- Definitional unfolding of `lagOneAutocorrelation`. -/
lemma lagOneAutocorrelation_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lagOneAutocorrelation x =
      empiricalCorrelation (fun i : Fin n ↦ x i.castSucc) (fun i : Fin n ↦ x i.succ) := by rfl

/-- Any empirical lag-1 autocorrelation lies in $[-1, 1]$. -/
theorem abs_lagOneAutocorrelation_le_one {n : ℕ} (x : Fin (n + 1) → ℝ) :
    |lagOneAutocorrelation x| ≤ 1 :=
  abs_empiricalCorrelation_le_one _ _

/-- Constant trajectories have zero empirical lag-1 autocorrelation. -/
theorem lagOneAutocorrelation_const {n : ℕ} (c : ℝ) :
    lagOneAutocorrelation (fun _ : Fin (n + 1) ↦ c) = 0 := by
  rw [lagOneAutocorrelation_def, empiricalCorrelation_def,
    ProbabilityTheory.centeredL2Norm_const, zero_mul, div_zero]

/-- AR(1) temporal consistency constraint (`paper.tex:610, 837`): $r_{\min} \le r_1$. -/
def SatisfiesAR1Consistency {n : ℕ} (r_min : ℝ) (x : Fin (n + 1) → ℝ) : Prop :=
  r_min ≤ lagOneAutocorrelation x

/-- Definitional unfolding of `SatisfiesAR1Consistency`. -/
lemma satisfiesAR1Consistency_def {n : ℕ} (r_min : ℝ) (x : Fin (n + 1) → ℝ) :
    SatisfiesAR1Consistency r_min x = (r_min ≤ lagOneAutocorrelation x) := by rfl

/-- Logical characterization of `SatisfiesAR1Consistency`. -/
@[simp]
theorem satisfiesAR1Consistency_iff {n : ℕ} (r_min : ℝ) (x : Fin (n + 1) → ℝ) :
    SatisfiesAR1Consistency r_min x ↔ r_min ≤ lagOneAutocorrelation x := by rfl

/-- Augmented ZK-PoP checkpoint circuit predicate (`paper.tex:837`) combining
`SatisfiesZKPoPCircuit` (C1–C4) with `SatisfiesMahalanobisConstraint`. -/
def SatisfiesAugmentedZKPoPCircuit {Digest State G : Type*} [CommGroup G] {q m N : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold : ℝ)
    (x : CheckpointPublicInput Digest m) (w : CheckpointWitness Digest State (ZMod q) m N) :
    Prop :=
  SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
      x w ∧
    SatisfiesMahalanobisConstraint (WithLp.toLp 2 x.popMean) cov threshold
      (WithLp.toLp 2 w.features)

/-- Definitional unfolding of `SatisfiesAugmentedZKPoPCircuit`. -/
lemma satisfiesAugmentedZKPoPCircuit_def {Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    [NeZero N] (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold : ℝ)
    (x : CheckpointPublicInput Digest m) (w : CheckpointWitness Digest State (ZMod q) m N) :
    SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min
        kSigma cov threshold x w =
      (SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
          x w ∧
        SatisfiesMahalanobisConstraint (WithLp.toLp 2 x.popMean) cov threshold
          (WithLp.toLp 2 w.features)) := by rfl

/-- Logical characterization of `SatisfiesAugmentedZKPoPCircuit`. -/
@[simp]
theorem satisfiesAugmentedZKPoPCircuit_iff {Digest State G : Type*} [CommGroup G] {q m N : ℕ}
    [NeZero N] (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold : ℝ)
    (x : CheckpointPublicInput Digest m) (w : CheckpointWitness Digest State (ZMod q) m N) :
    SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min
        kSigma cov threshold x w ↔
      SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat k d_min kSigma
          x w ∧
        SatisfiesMahalanobisConstraint (WithLp.toLp 2 x.popMean) cov threshold
          (WithLp.toLp 2 w.features) := by rfl

/-- Any witness satisfying `SatisfiesAugmentedZKPoPCircuit` satisfies `SatisfiesZKPoPCircuit`. -/
theorem SatisfiesAugmentedZKPoPCircuit.satisfiesZKPoPCircuit {Digest State G : Type*}
    [CommGroup G] {q m N : ℕ} [NeZero N]
    {merkleRoot : (Fin (N + 1) → State) → Digest} {swfStep : State → State}
    {poseidonSample : Digest → ℕ → ℕ} {sha256 : Digest → Digest → G → Digest}
    {g h : G} {encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q)}
    {k : ℕ} {d_min : ℤ} {kSigma : ℝ}
    {cov : Matrix (Fin m) (Fin m) ℝ} {threshold : ℝ}
    {x : CheckpointPublicInput Digest m} {w : CheckpointWitness Digest State (ZMod q) m N}
    (haug : SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
      k d_min kSigma cov threshold x w) :
    SatisfiesZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
      k d_min kSigma x w :=
  ((satisfiesAugmentedZKPoPCircuit_iff ..).mp haug).1

/-- Session-level augmented ZK-PoP circuit predicate (`paper.tex:837, 858`) combining
per-checkpoint `SatisfiesAugmentedZKPoPCircuit` across $n + 1$ checkpoints with session-level
AR(1) temporal consistency `SatisfiesAR1Consistency` on `temporalTrace`. -/
def SatisfiesAugmentedSessionZKPoPCircuit {Digest State G : Type*} [CommGroup G]
    {q m N n nAR : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold r_min : ℝ)
    (xs : Fin (n + 1) → CheckpointPublicInput Digest m)
    (ws : Fin (n + 1) → CheckpointWitness Digest State (ZMod q) m N)
    (temporalTrace : Fin (nAR + 1) → ℝ) : Prop :=
  (∀ i : Fin (n + 1),
    SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
      k d_min kSigma cov threshold (xs i) (ws i)) ∧
    SatisfiesAR1Consistency r_min temporalTrace

/-- Definitional unfolding of `SatisfiesAugmentedSessionZKPoPCircuit`. -/
lemma satisfiesAugmentedSessionZKPoPCircuit_def {Digest State G : Type*} [CommGroup G]
    {q m N n nAR : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold r_min : ℝ)
    (xs : Fin (n + 1) → CheckpointPublicInput Digest m)
    (ws : Fin (n + 1) → CheckpointWitness Digest State (ZMod q) m N)
    (temporalTrace : Fin (nAR + 1) → ℝ) :
    SatisfiesAugmentedSessionZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
        k d_min kSigma cov threshold r_min xs ws temporalTrace =
      ((∀ i : Fin (n + 1),
        SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
          k d_min kSigma cov threshold (xs i) (ws i)) ∧
        SatisfiesAR1Consistency r_min temporalTrace) := by rfl

/-- Logical characterization of `SatisfiesAugmentedSessionZKPoPCircuit`. -/
theorem satisfiesAugmentedSessionZKPoPCircuit_iff {Digest State G : Type*} [CommGroup G]
    {q m N n nAR : ℕ} [NeZero N]
    (merkleRoot : (Fin (N + 1) → State) → Digest) (swfStep : State → State)
    (poseidonSample : Digest → ℕ → ℕ) (sha256 : Digest → Digest → G → Digest)
    (g h : G) (encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q))
    (k : ℕ) (d_min : ℤ) (kSigma : ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) (threshold r_min : ℝ)
    (xs : Fin (n + 1) → CheckpointPublicInput Digest m)
    (ws : Fin (n + 1) → CheckpointWitness Digest State (ZMod q) m N)
    (temporalTrace : Fin (nAR + 1) → ℝ) :
    SatisfiesAugmentedSessionZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
        k d_min kSigma cov threshold r_min xs ws temporalTrace ↔
      (∀ i : Fin (n + 1),
        SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
          k d_min kSigma cov threshold (xs i) (ws i)) ∧
        SatisfiesAR1Consistency r_min temporalTrace := by rfl

/-- Every checkpoint in a valid augmented session satisfies `SatisfiesAugmentedZKPoPCircuit`. -/
theorem SatisfiesAugmentedSessionZKPoPCircuit.satisfiesAugmentedZKPoPCircuit
    {Digest State G : Type*} [CommGroup G] {q m N n nAR : ℕ} [NeZero N]
    {merkleRoot : (Fin (N + 1) → State) → Digest} {swfStep : State → State}
    {poseidonSample : Digest → ℕ → ℕ} {sha256 : Digest → Digest → G → Digest}
    {g h : G} {encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q)}
    {k : ℕ} {d_min : ℤ} {kSigma : ℝ}
    {cov : Matrix (Fin m) (Fin m) ℝ} {threshold r_min : ℝ}
    {xs : Fin (n + 1) → CheckpointPublicInput Digest m}
    {ws : Fin (n + 1) → CheckpointWitness Digest State (ZMod q) m N}
    {temporalTrace : Fin (nAR + 1) → ℝ}
    (hsess : SatisfiesAugmentedSessionZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h
      encodeFeat k d_min kSigma cov threshold r_min xs ws temporalTrace)
    (i : Fin (n + 1)) :
    SatisfiesAugmentedZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h encodeFeat
      k d_min kSigma cov threshold (xs i) (ws i) :=
  ((satisfiesAugmentedSessionZKPoPCircuit_iff ..).mp hsess).1 i

/-- Any valid augmented session satisfies `SatisfiesAR1Consistency`. -/
theorem SatisfiesAugmentedSessionZKPoPCircuit.satisfiesAR1Consistency
    {Digest State G : Type*} [CommGroup G] {q m N n nAR : ℕ} [NeZero N]
    {merkleRoot : (Fin (N + 1) → State) → Digest} {swfStep : State → State}
    {poseidonSample : Digest → ℕ → ℕ} {sha256 : Digest → Digest → G → Digest}
    {g h : G} {encodeFeat : (Fin m → ℝ) → (Fin m → ZMod q)}
    {k : ℕ} {d_min : ℤ} {kSigma : ℝ}
    {cov : Matrix (Fin m) (Fin m) ℝ} {threshold r_min : ℝ}
    {xs : Fin (n + 1) → CheckpointPublicInput Digest m}
    {ws : Fin (n + 1) → CheckpointWitness Digest State (ZMod q) m N}
    {temporalTrace : Fin (nAR + 1) → ℝ}
    (hsess : SatisfiesAugmentedSessionZKPoPCircuit merkleRoot swfStep poseidonSample sha256 g h
      encodeFeat k d_min kSigma cov threshold r_min xs ws temporalTrace) :
    SatisfiesAR1Consistency r_min temporalTrace :=
  ((satisfiesAugmentedSessionZKPoPCircuit_iff ..).mp hsess).2

/-- R1CS constraint cost $12 m^2$ for the Mahalanobis quadratic form (`paper.tex:837`). -/
def mahalanobisR1CS (m : ℕ) : ℕ := 12 * m ^ 2
/-- R1CS constraint cost for the AR(1) temporal consistency check (`paper.tex:837`). -/
def ar1TemporalR1CS : ℕ := 1800
/-- Total R1CS extension cost for Mahalanobis + AR(1) at $m = 12$ (`paper.tex:837`). -/
def augmentedExtensionR1CS : ℕ := 3528
/-- Total R1CS constraint count for the augmented basic circuit (`paper.tex:837`). -/
def augmentedBasicCircuitR1CS : ℕ := basicCircuitR1CS + augmentedExtensionR1CS

/-- Definitional unfolding of `mahalanobisR1CS`. -/
lemma mahalanobisR1CS_def (m : ℕ) : mahalanobisR1CS m = 12 * m ^ 2 := by rfl

/-- Exact R1CS decomposition for the $m = 12$ Mahalanobis + AR(1) circuit extension. -/
theorem augmented_r1cs_decomposition :
    mahalanobisR1CS 12 = 1728 ∧
      mahalanobisR1CS 12 + ar1TemporalR1CS = augmentedExtensionR1CS ∧
      augmentedBasicCircuitR1CS = basicCircuitR1CS + 3528 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mahalanobisR1CS; decide
  · unfold mahalanobisR1CS ar1TemporalR1CS augmentedExtensionR1CS; decide
  · rfl

/-! ### Section VIII.F Table IX and Section IX.D Short-Session Bounds -/

/-- $\mathcal{A}_1$ marginal $3\sigma$ acceptance rate over $m = 12$ features (`paper.tex:824`):
$0.968 < 0.9973^{12} < 0.969$. -/
theorem a1_marginal_acceptance_12_bounds :
    968 / 1000 < (9973 / 10000 : ℝ) ^ 12 ∧ (9973 / 10000 : ℝ) ^ 12 < 969 / 1000 := by norm_num

/-- Table IX (`paper.tex:849-850`) current-system session bounds: $0.942^{120} < 10^{-3}$,
$0.968^{120} < 10^{-1}$, $0.968^{96} < 10^{-1}$, and $0.003 < 0.942^{96}$. -/
theorem table9_current_session_bounds :
    (942 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-3 : ℤ) ∧
      (968 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-1 : ℤ) ∧
      (968 / 1000 : ℝ) ^ 96 < (10 : ℝ) ^ (-1 : ℤ) ∧
      (3 / 1000 : ℝ) < (942 / 1000 : ℝ) ^ 96 := by
  have h942_120 : (942 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-3 : ℤ) := by
    have h15 : (942 / 1000 : ℝ) ^ 15 < 41 / 100 := by norm_num
    calc (942 / 1000 : ℝ) ^ 120 = ((942 / 1000 : ℝ) ^ 15) ^ 8 := by ring
      _ < (41 / 100 : ℝ) ^ 8 := pow_lt_pow_left₀ h15 (by positivity) (by decide)
      _ < (10 : ℝ) ^ (-3 : ℤ) := by norm_num
  have h968_12 : (968 / 1000 : ℝ) ^ 12 < 7 / 10 := by norm_num
  have h968_120 : (968 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-1 : ℤ) := by
    calc (968 / 1000 : ℝ) ^ 120 = ((968 / 1000 : ℝ) ^ 12) ^ 10 := by ring
      _ < (7 / 10 : ℝ) ^ 10 := pow_lt_pow_left₀ h968_12 (by positivity) (by decide)
      _ < (10 : ℝ) ^ (-1 : ℤ) := by norm_num
  have h968_96 : (968 / 1000 : ℝ) ^ 96 < (10 : ℝ) ^ (-1 : ℤ) := by
    calc (968 / 1000 : ℝ) ^ 96 = ((968 / 1000 : ℝ) ^ 12) ^ 8 := by ring
      _ < (7 / 10 : ℝ) ^ 8 := pow_lt_pow_left₀ h968_12 (by positivity) (by decide)
      _ < (10 : ℝ) ^ (-1 : ℤ) := by norm_num
  have h942_96 : (3 / 1000 : ℝ) < (942 / 1000 : ℝ) ^ 96 := by
    have h12 : (488 / 1000 : ℝ) < (942 / 1000 : ℝ) ^ 12 := by norm_num
    have h48 : (56 / 1000 : ℝ) < ((942 / 1000 : ℝ) ^ 12) ^ 4 :=
      (by norm_num : (56 / 1000 : ℝ) < (488 / 1000 : ℝ) ^ 4).trans
        (pow_lt_pow_left₀ h12 (by positivity) (by decide))
    calc (3 / 1000 : ℝ) < (56 / 1000 : ℝ) ^ 2 := by norm_num
      _ < (((942 / 1000 : ℝ) ^ 12) ^ 4) ^ 2 := pow_lt_pow_left₀ h48 (by positivity) (by decide)
      _ = (942 / 1000 : ℝ) ^ 96 := by ring
  exact ⟨h942_120, h968_120, h968_96, h942_96⟩

/-- Table IX (`paper.tex:849-853`) augmented-system session bounds at $n_{\mathrm{eff}} = 96$ and
$n = 120$. -/
theorem table9_augmented_neff96_bounds :
    (68 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-16 : ℤ) ∧
      (74 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-12 : ℤ) ∧
      (71 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-14 : ℤ) ∧
      (69 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-15 : ℤ) ∧
      ((10 : ℝ) ^ (-17 : ℤ) < (671 / 1000 : ℝ) ^ 96 ∧
        (671 / 1000 : ℝ) ^ 96 < (10 : ℝ) ^ (-16 : ℤ)) ∧
      (671 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-20 : ℤ) := by
  have h68 : (68 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-16 : ℤ) := by
    have h12 : (68 / 100 : ℝ) ^ 12 < (10 : ℝ) ^ (-2 : ℤ) := by norm_num
    calc (68 / 100 : ℝ) ^ 96 = ((68 / 100 : ℝ) ^ 12) ^ 8 := by ring
      _ < ((10 : ℝ) ^ (-2 : ℤ)) ^ 8 := pow_lt_pow_left₀ h12 (by positivity) (by decide)
      _ = (10 : ℝ) ^ (-16 : ℤ) := by norm_num
  have h74 : (74 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-12 : ℤ) := by
    have h8 : (74 / 100 : ℝ) ^ 8 < (10 : ℝ) ^ (-1 : ℤ) := by norm_num
    calc (74 / 100 : ℝ) ^ 96 = ((74 / 100 : ℝ) ^ 8) ^ 12 := by ring
      _ < ((10 : ℝ) ^ (-1 : ℤ)) ^ 12 := pow_lt_pow_left₀ h8 (by positivity) (by decide)
      _ = (10 : ℝ) ^ (-12 : ℤ) := by norm_num
  have h71 : (71 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-14 : ℤ) := by
    have h12 : (71 / 100 : ℝ) ^ 12 < 165 / 10000 := by norm_num
    have h48 : ((71 / 100 : ℝ) ^ 12) ^ 4 < (10 : ℝ) ^ (-7 : ℤ) :=
      (pow_lt_pow_left₀ h12 (by positivity) (by decide)).trans (by norm_num)
    calc (71 / 100 : ℝ) ^ 96 = (((71 / 100 : ℝ) ^ 12) ^ 4) ^ 2 := by ring
      _ < ((10 : ℝ) ^ (-7 : ℤ)) ^ 2 := pow_lt_pow_left₀ h48 (by positivity) (by decide)
      _ = (10 : ℝ) ^ (-14 : ℤ) := by norm_num
  have h69 : (69 / 100 : ℝ) ^ 96 < (10 : ℝ) ^ (-15 : ℤ) := by
    have h12 : (69 / 100 : ℝ) ^ 12 < 117 / 10000 := by norm_num
    have h48 : ((69 / 100 : ℝ) ^ 12) ^ 4 < 31 / 10 ^ 9 :=
      (pow_lt_pow_left₀ h12 (by positivity) (by decide)).trans (by norm_num)
    calc (69 / 100 : ℝ) ^ 96 = (((69 / 100 : ℝ) ^ 12) ^ 4) ^ 2 := by ring
      _ < (31 / 10 ^ 9 : ℝ) ^ 2 := pow_lt_pow_left₀ h48 (by positivity) (by decide)
      _ < (10 : ℝ) ^ (-15 : ℤ) := by norm_num
  have h671_lo : 833 / 10 ^ 5 < (671 / 1000 : ℝ) ^ 12 := by norm_num
  have h671_hi : (671 / 1000 : ℝ) ^ 12 < 84 / 10 ^ 4 := by norm_num
  have h671_96_lo : (10 : ℝ) ^ (-17 : ℤ) < (671 / 1000 : ℝ) ^ 96 := by
    have h48 : 48 / 10 ^ 10 < ((671 / 1000 : ℝ) ^ 12) ^ 4 :=
      (by norm_num : (48 / 10 ^ 10 : ℝ) < (833 / 10 ^ 5 : ℝ) ^ 4).trans
        (pow_lt_pow_left₀ h671_lo (by positivity) (by decide))
    calc (10 : ℝ) ^ (-17 : ℤ) < (48 / 10 ^ 10 : ℝ) ^ 2 := by norm_num
      _ < (((671 / 1000 : ℝ) ^ 12) ^ 4) ^ 2 := pow_lt_pow_left₀ h48 (by positivity) (by decide)
      _ = (671 / 1000 : ℝ) ^ 96 := by ring
  have h671_96_hi : (671 / 1000 : ℝ) ^ 96 < (10 : ℝ) ^ (-16 : ℤ) := by
    have h48 : ((671 / 1000 : ℝ) ^ 12) ^ 4 < 5 / 10 ^ 9 :=
      (pow_lt_pow_left₀ h671_hi (by positivity) (by decide)).trans (by norm_num)
    calc (671 / 1000 : ℝ) ^ 96 = (((671 / 1000 : ℝ) ^ 12) ^ 4) ^ 2 := by ring
      _ < (5 / 10 ^ 9 : ℝ) ^ 2 := pow_lt_pow_left₀ h48 (by positivity) (by decide)
      _ < (10 : ℝ) ^ (-16 : ℤ) := by norm_num
  have h671_120 : (671 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-20 : ℤ) := by
    have h24 : ((671 / 1000 : ℝ) ^ 12) ^ 2 < 71 / 10 ^ 6 :=
      (pow_lt_pow_left₀ h671_hi (by positivity) (by decide)).trans (by norm_num)
    calc (671 / 1000 : ℝ) ^ 120 = (((671 / 1000 : ℝ) ^ 12) ^ 2) ^ 5 := by ring
      _ < (71 / 10 ^ 6 : ℝ) ^ 5 := pow_lt_pow_left₀ h24 (by positivity) (by decide)
      _ < (10 : ℝ) ^ (-20 : ℤ) := by norm_num
  exact ⟨h68, h74, h71, h69, ⟨h671_96_lo, h671_96_hi⟩, h671_120⟩

/-- Table IX (`paper.tex:849-853`) augmented-system session bounds at $n = 120$ across all five
adversary classes: $(0.68)^{120} < 10^{-16}$, $(0.74)^{120} < 10^{-12}$,
$(0.71)^{120} < 10^{-14}$, $(0.69)^{120} < 10^{-15}$, and $(0.671)^{120} < 10^{-20}$. -/
theorem table9_augmented_120_bounds :
    (68 / 100 : ℝ) ^ 120 < (10 : ℝ) ^ (-16 : ℤ) ∧
      (74 / 100 : ℝ) ^ 120 < (10 : ℝ) ^ (-12 : ℤ) ∧
      (71 / 100 : ℝ) ^ 120 < (10 : ℝ) ^ (-14 : ℤ) ∧
      (69 / 100 : ℝ) ^ 120 < (10 : ℝ) ^ (-15 : ℤ) ∧
      (671 / 1000 : ℝ) ^ 120 < (10 : ℝ) ^ (-20 : ℤ) := by
  have h := table9_augmented_neff96_bounds
  refine ⟨?_, ?_, ?_, ?_, h.2.2.2.2.2⟩
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 96 ≤ 120)).trans_lt h.1
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 96 ≤ 120)).trans_lt h.2.1
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 96 ≤ 120)).trans_lt
      h.2.2.1
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 96 ≤ 120)).trans_lt
      h.2.2.2.1

/-- Section IX.D (`paper.tex:907`) short-session ($k = 4$, $f = 0.1$, $n = 20$) bounds:
$(0.9)^4 = 0.6561$, and both $1 - 0.9^{80}$ and $1 - 0.656^{20}$ lie in $(0.9997, 0.9998)$. -/
theorem short_session_k4_evasion_and_detection :
    swfCheckpointEvasionProb (1 / 10) 4 = 6561 / 10000 ∧
      9997 / 10000 < swfCumulativeDetectionProb (1 / 10) 4 20 ∧
      swfCumulativeDetectionProb (1 / 10) 4 20 < 9998 / 10000 ∧
      9997 / 10000 < 1 - (656 / 1000 : ℝ) ^ 20 ∧
      1 - (656 / 1000 : ℝ) ^ 20 < 9998 / 10000 := by
  have hev : swfCheckpointEvasionProb (1 / 10) 4 = 6561 / 10000 := by
    rw [swfCheckpointEvasionProb_def]; norm_num
  have h20_lo : 1215 / 10000 < ((9 / 10 : ℝ) ^ 10) ^ 2 :=
    (by norm_num : (1215 / 10000 : ℝ) < (3486 / 10000 : ℝ) ^ 2).trans
      (pow_lt_pow_left₀ (by norm_num : 3486 / 10000 < (9 / 10 : ℝ) ^ 10) (by positivity)
        (by decide))
  have h20_hi : ((9 / 10 : ℝ) ^ 10) ^ 2 < 1216 / 10000 :=
    (pow_lt_pow_left₀ (by norm_num : (9 / 10 : ℝ) ^ 10 < 3487 / 10000) (by positivity)
      (by decide)).trans (by norm_num)
  have h80_lo : 2 / 10000 < (9 / 10 : ℝ) ^ 80 := by
    calc (2 / 10000 : ℝ) < (1215 / 10000 : ℝ) ^ 4 := by norm_num
      _ < (((9 / 10 : ℝ) ^ 10) ^ 2) ^ 4 := pow_lt_pow_left₀ h20_lo (by positivity) (by decide)
      _ = (9 / 10 : ℝ) ^ 80 := by ring
  have h80_hi : (9 / 10 : ℝ) ^ 80 < 3 / 10000 := by
    calc (9 / 10 : ℝ) ^ 80 = (((9 / 10 : ℝ) ^ 10) ^ 2) ^ 4 := by ring
      _ < (1216 / 10000 : ℝ) ^ 4 := pow_lt_pow_left₀ h20_hi (by positivity) (by decide)
      _ < 3 / 10000 := by norm_num
  have h656_lo : 2 / 10000 < (656 / 1000 : ℝ) ^ 20 := by
    calc (2 / 10000 : ℝ) < (1214 / 10000 : ℝ) ^ 4 := by norm_num
      _ < ((656 / 1000 : ℝ) ^ 5) ^ 4 := pow_lt_pow_left₀
          (by norm_num : 1214 / 10000 < (656 / 1000 : ℝ) ^ 5) (by positivity) (by decide)
      _ = (656 / 1000 : ℝ) ^ 20 := by ring
  have h656_hi : (656 / 1000 : ℝ) ^ 20 < 3 / 10000 := by
    calc (656 / 1000 : ℝ) ^ 20 = ((656 / 1000 : ℝ) ^ 5) ^ 4 := by ring
      _ < (1215 / 10000 : ℝ) ^ 4 := pow_lt_pow_left₀
          (by norm_num : (656 / 1000 : ℝ) ^ 5 < 1215 / 10000) (by positivity) (by decide)
      _ < 3 / 10000 := by norm_num
  have hdet : swfCumulativeDetectionProb (1 / 10) 4 20 = 1 - (9 / 10 : ℝ) ^ 80 := by
    rw [swfCumulativeDetectionProb_def]; norm_num
  exact ⟨hev, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Intended-Domain Non-Vacuity Witnesses ($m = 12$) -/

/-- Concrete fixed-point field encoding mapping $12$ real features into $(\mathbb{Z}_7)^{12}$. -/
def augEncodeFeat (f : Fin 12 → ℝ) : Fin 12 → ZMod 7 := fun j ↦ ((⌊f j⌋ : ℤ) : ZMod 7)

/-- Concrete Poseidon-style Merkle root aggregator over $11$ SWF states. -/
def augMerkleRoot (s : Fin 11 → ℕ) : ℕ := ∑ j : Fin 11, s j

/-- Concrete SHA-256-style content hash combiner over `Multiplicative (ZMod 7)`. -/
def augSha256 (h_prev δ : ℕ) (C : Multiplicative (ZMod 7)) : ℕ :=
  h_prev + δ + (Multiplicative.toAdd C).val

/-- Concrete $m = 12$ public input ($\mu_j = 100, \sigma_j = 15$) wired to Pedersen commitments. -/
def augExamplePublicInput : CheckpointPublicInput ℕ 12 where
  checkpointHash := augSha256 100 12
    (pedersenSessionCommitZMod exampleGeneratorG exampleGeneratorH
      (fun _ : Fin 12 ↦ (5 : ZMod 7)) (fun _ : Fin 12 ↦ (2 : ZMod 7)))
  swfChainRoot := 55
  prevCheckpointHash := 100
  claimedDuration := 30
  popMean := fun _ ↦ 100
  popStd := fun _ ↦ 15

/-- Concrete $m = 12, N = 10$ private witness ($f_j = 110$, $s_j = j$, $\tau = 1000 \to 1030$). -/
def augExampleWitness : CheckpointWitness ℕ ℕ (ZMod 7) 12 10 where
  features := fun _ ↦ 110
  swfStates := fun j ↦ j.val
  prevTimestamp := 1000
  currTimestamp := 1030
  randomness := fun _ ↦ (2 : ZMod 7)
  contentDiffHash := 12

/-- Diagonal covariance matrix $\Sigma = \mathrm{diag}(\sigma_1^2, \dots, \sigma_{12}^2)$ for
`augExamplePublicInput`. -/
def exampleSigma : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.diagonal fun j ↦ (augExamplePublicInput.popStd j) ^ 2

/-- Clamped boundary vector $\mu_j + 3\sigma_j$ (`augExamplePublicInput`, $m = 12$). -/
def exampleClampedFeatures : Fin 12 → ℝ :=
  fun j ↦ augExamplePublicInput.popMean j + 3 * augExamplePublicInput.popStd j

/-- Positive definiteness of `exampleSigma` and squared Mahalanobis distance $16/3 \le 30$. -/
theorem example_mahalanobisForm_eq :
    exampleSigma.PosDef ∧
      ProbabilityTheory.mahalanobisForm exampleSigma
        (WithLp.toLp 2 augExampleWitness.features - WithLp.toLp 2 augExamplePublicInput.popMean) =
        16 / 3 := by
  have hpos : ∀ j : Fin 12, 0 < (augExamplePublicInput.popStd j) ^ 2 := fun j ↦ by
    change (0 : ℝ) < (15 : ℝ) ^ 2; norm_num
  refine ⟨Matrix.PosDef.diagonal hpos, ?_⟩
  rw [exampleSigma, mahalanobisForm_diagonal _ (fun j ↦ by change (15 : ℝ) ≠ 0; norm_num)]
  calc ∑ _j : Fin 12, ((110 - 100) / 15 : ℝ) ^ 2
      = 12 * ((10 / 15 : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 16 / 3 := by norm_num

/-- Non-vacuity witness: `augExamplePublicInput` and `augExampleWitness` satisfy the full
augmented circuit `SatisfiesAugmentedZKPoPCircuit` at threshold $30$ ($\approx \chi^2_{12,0.997}$).
-/
theorem example_satisfiesAugmentedZKPoPCircuit :
    SatisfiesAugmentedZKPoPCircuit augMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ)
      augSha256 exampleGeneratorG exampleGeneratorH augEncodeFeat 2 25 3
      exampleSigma 30 augExamplePublicInput augExampleWitness := by
  have hroot : augMerkleRoot augExampleWitness.swfStates = augExamplePublicInput.swfChainRoot := by
    change ∑ j : Fin 11, j.val = 55; decide
  have hfull : SatisfiesFullSWFChain (fun s : ℕ ↦ s + 1) augExampleWitness.swfStates :=
    (satisfiesFullSWFChain_iff ..).mpr fun _ ↦ rfl
  have henc : augEncodeFeat augExampleWitness.features = fun _ : Fin 12 ↦ (5 : ZMod 7) := by
    funext j
    change ((⌊(110 : ℝ)⌋ : ℤ) : ZMod 7) = 5
    rw [show ⌊(110 : ℝ)⌋ = (110 : ℤ) from Int.floor_ofNat 110]; decide
  refine (satisfiesAugmentedZKPoPCircuit_iff ..).mpr ⟨(satisfiesZKPoPCircuit_iff ..).mpr ?_, ?_⟩
  · refine ⟨hfull.satisfiesSWFMerkleChain hroot (fun r ℓ ↦ r + ℓ) 2,
      (satisfiesBehavioralRange_iff_abs_sub_le _ _ _ 3).mpr fun _ ↦ ?_,
      (satisfiesTemporalConsistency_iff ..).mpr ?_,
      (satisfiesPedersenContentBinding_iff ..).mpr ?_⟩
    · change |(110 : ℝ) - 100| ≤ 3 * 15; norm_num
    · change (25 : ℤ) ≤ 1030 - 1000; omega
    · rw [henc]; rfl
  · rw [satisfiesMahalanobisConstraint_iff, example_mahalanobisForm_eq.2]; norm_num

/-- Parametric bridge upgrading `Circuit.lean`'s `example_satisfiesZKPoPCircuit` witness to
`SatisfiesAugmentedZKPoPCircuit` whenever `SatisfiesMahalanobisConstraint` holds. -/
theorem examplePublicInput_satisfiesAugmentedZKPoPCircuit_of_mahalanobis
    {cov : Matrix (Fin 12) (Fin 12) ℝ} {threshold : ℝ}
    (hM : SatisfiesMahalanobisConstraint (WithLp.toLp 2 examplePublicInput.popMean) cov threshold
      (WithLp.toLp 2 exampleWitness.features)) :
    SatisfiesAugmentedZKPoPCircuit exampleMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ)
      exampleSha256 exampleGeneratorG exampleGeneratorH exampleEncodeFeat 2 25 3
      cov threshold examplePublicInput exampleWitness :=
  (satisfiesAugmentedZKPoPCircuit_iff ..).mpr ⟨example_satisfiesZKPoPCircuit.1, hM⟩

/-- Boundary separation witness ($m = 12$): `exampleClampedFeatures` satisfies (C2) behavioral
range yet attains Mahalanobis squared distance $108$ and is rejected at threshold $30$. -/
theorem example_clampedFeatures_satisfiesRange_not_mahalanobis :
    SatisfiesBehavioralRange augExamplePublicInput.popMean augExamplePublicInput.popStd
        exampleClampedFeatures 3 ∧
      ProbabilityTheory.mahalanobisForm exampleSigma
        (WithLp.toLp 2 exampleClampedFeatures - WithLp.toLp 2 augExamplePublicInput.popMean) =
        108 ∧
      ¬ SatisfiesMahalanobisConstraint (WithLp.toLp 2 augExamplePublicInput.popMean) exampleSigma 30
        (WithLp.toLp 2 exampleClampedFeatures) := by
  have hσ : ∀ j : Fin 12, 0 < augExamplePublicInput.popStd j := fun j ↦ by
    change (0 : ℝ) < 15; norm_num
  have hclamp : ∀ j : Fin 12,
      (WithLp.toLp 2 exampleClampedFeatures) j =
        (WithLp.toLp 2 augExamplePublicInput.popMean) j + 3 * augExamplePublicInput.popStd j ∨
      (WithLp.toLp 2 exampleClampedFeatures) j =
        (WithLp.toLp 2 augExamplePublicInput.popMean) j - 3 * augExamplePublicInput.popStd j :=
    fun _ ↦ Or.inl rfl
  simpa [exampleSigma, WithLp.ofLp_toLp] using clamped_boundary_violates_mahalanobis_of_lt
    (WithLp.toLp 2 augExamplePublicInput.popMean) hσ (WithLp.toLp 2 exampleClampedFeatures) hclamp
    (by norm_num : (30 : ℝ) < 108)

/-- Positive lag-1 autocorrelation witness separating a monotone trace (`![0, 1, 2, 3]`,
$r_1 = 1 > 0.111$) from a constant trace ($r_1 = 0 < 0.111$). -/
theorem example_lagOneAutocorrelation_witness :
    SatisfiesAR1Consistency (111 / 1000) (![0, 1, 2, 3] : Fin 4 → ℝ) ∧
      ¬ SatisfiesAR1Consistency (111 / 1000) (fun _ : Fin 4 ↦ (0 : ℝ)) := by
  have heq : (fun i : Fin 3 ↦ (![0, 1, 2, 3] : Fin 4 → ℝ) i.succ) =
      fun i : Fin 3 ↦ (![0, 1, 2, 3] : Fin 4 → ℝ) i.castSucc + 1 := by
    ext i; fin_cases i <;> norm_num
  have hr1 : lagOneAutocorrelation (![0, 1, 2, 3] : Fin 4 → ℝ) = 1 := by
    rw [lagOneAutocorrelation_def, heq, empiricalCorrelation_add_const_right,
      empiricalCorrelation_self ⟨0, 1, by norm_num⟩]
  refine ⟨?_, ?_⟩
  · rw [satisfiesAR1Consistency_iff, hr1]; norm_num
  · rw [satisfiesAR1Consistency_iff, lagOneAutocorrelation_const]; norm_num

/-- Non-vacuity witness ($m = 12$, $4$ checkpoints, $N = 10$): combining
`augExamplePublicInput` and `augExampleWitness` across checkpoints together with the monotone
trajectory `![0, 1, 2, 3]` ($r_1 = 1 > 0.111$) satisfies `SatisfiesAugmentedSessionZKPoPCircuit`.
-/
theorem example_satisfiesAugmentedSessionZKPoPCircuit :
    SatisfiesAugmentedSessionZKPoPCircuit augMerkleRoot (fun s : ℕ ↦ s + 1) (fun r ℓ ↦ r + ℓ)
      augSha256 exampleGeneratorG exampleGeneratorH augEncodeFeat 2 25 3
      exampleSigma 30 (111 / 1000)
      (fun _ : Fin 4 ↦ augExamplePublicInput) (fun _ : Fin 4 ↦ augExampleWitness)
      (![0, 1, 2, 3] : Fin 4 → ℝ) :=
  (satisfiesAugmentedSessionZKPoPCircuit_iff ..).mpr
    ⟨fun _ ↦ example_satisfiesAugmentedZKPoPCircuit, example_lagOneAutocorrelation_witness.1⟩

end Papers.arxiv_2603_00179

end
