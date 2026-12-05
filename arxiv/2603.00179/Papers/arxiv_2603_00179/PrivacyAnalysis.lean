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

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianCalibration
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Classification.ConfusionMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Differential Privacy for Aggregate Statistics, Quantization, and Utility Tradeoffs

Formalization of Section VI.B (`\label{sec:dp}`, Theorem 4 `\label{thm:dp}`), Section VI.C
(Theorem 5 `\label{thm:unlinkability}` duration-bin leakage bound), Section VI.D (Table II
`\label{tab:privacy-comparison}`), Section VIII.E (Table VII `\label{tab:accuracy}` and Table VIII
`\label{tab:sensitivity}`), Section IX.B, and Section IX.D (Limitations, fixed-point precision) of
`paper.tex`, under standard Lean axioms on canonical `PaperLib`
differential privacy, entropy, and statistics carriers (`ProbabilityTheory.sampleMean`,
`ProbabilityTheory.centeredL2Norm`, `InformationTheory.shannonEntropyRVReal`, and
`ProbabilityTheory.ConfusionMatrix.balancedAccuracy`).

## Main declarations

* `meanSensitivity`, `abs_sampleMean_sub_le_of_adjacentDatasets`,
  `exists_adjacentDatasets_abs_sampleMean_sub_eq`, `sampleVariance`, `sampleStdDev`,
  `sampleStdDev_const`, `stdSensitivity`, `abs_sampleStd_sub_le_of_adjacentDatasets`,
  `exists_adjacentDatasets_abs_sampleStd_sub_eq`, `jointMeanStdSensitivity`,
  `meanSensitivity_sq_add_stdSensitivity_sq`, `jointMeanStdVec`,
  `norm_jointMeanStdVec_sub_le_of_adjacentDatasets`.
* `dpGaussianNoiseMin`, `isApproxIndistinguishable_gaussianReal`,
  `sampleMean_gaussianMechanism_isDifferentiallyPrivate`,
  `sampleStd_gaussianMechanism_isDifferentiallyPrivate`,
  `sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate`,
  `jointMeanStd_multivariateGaussian_isDifferentiallyPrivate`,
  `multiFeature_sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate`,
  `multiFeature_jointMeanStd_multivariateGaussian_isDifferentiallyPrivate`.
* `exists_eps_gt_one_not_isApproxIndistinguishable_gaussianReal`,
  `exists_eps_gt_one_sampleMean_not_isDifferentiallyPrivate`,
  `exists_sampleStd_meanSensitivity_not_isDifferentiallyPrivate`,
  `dpGaussianNoiseMin_utility_10000_lt`, `dpGaussianNoiseMin_utility_10000_range_1000_gt`,
  `quantizeTimestamp`, `quantizationLeakageBits`, `zkpopLeakageBits`,
  `duration_bins_entropy_le_quantizationLeakageBits`, `balancedAccuracy_eq_avg_tpr_tnr`,
  `example_confusionMatrix_balancedAccuracy`, `accuracyLoss`, `table7_accuracy_losses`,
  `table8_sensitivity_spreads`, `fixedPointResolution`, `fixedPointResolution_1000_16_bounds`.

## Source correspondence & formalization notes

* Section VI.B (`\label{sec:dp}`, lines 528–546; Theorem 4 `\label{thm:dp}`, lines 533–544;
  utility, line 546): refutes and repairs two discrepancies in `arXiv:2603.00179v3`—(1) missing
  $\varepsilon \le 1$ in Eq. (9), refuted on Gaussian laws and directly on `IsDifferentiallyPrivate`
  (`exists_eps_gt_one_sampleMean_not_isDifferentiallyPrivate`, $\varepsilon = 20, \delta = 1/4$) and
  repaired for $\varepsilon \in (0, 1], \delta \in (0, 1)$; (2) using `meanSensitivity` for
  $\hat{\sigma}_j$, refuted at $N = 100, \varepsilon = 1, \delta = 1/4$ and repaired via
  `stdSensitivity`, `jointMeanStdSensitivity`, and `Measure.pi`—plus the $N = 10{,}000$ utility
  bound (`b - a ≤ 420` ms) and `[0, 1000]` ms counterexample (`paper.tex:546, 905`).
* Section VI.C (line 556), Section VI.D / Table II (lines 559–584), Section VIII.E / Tables VII–VIII
  (lines 776–814), Section IX.B (line 880), and Section IX.D (Limitations, line 905):
  `quantizeTimestamp`, `duration_bins_entropy_le_quantizationLeakageBits`,
  `zkpopLeakageBits_lt_quantizationLeakageBits`, `balancedAccuracy_eq_avg_tpr_tnr`,
  `table7_accuracy_losses`, `table8_sensitivity_spreads`, and `fixedPointResolution_1000_16_bounds`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_00179

/-! ### Sample Mean, Sample Standard Deviation, and Joint Sensitivity -/

/-- Sensitivity $\Delta_{\hat{\mu}} = (b - a) / N$ of the $N$-user sample mean over $[a, b]$. -/
def meanSensitivity (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

/-- Definitional unfolding of `meanSensitivity`. -/
theorem meanSensitivity_def (a b : ℝ) (N : ℕ) : meanSensitivity a b N = (b - a) / (N : ℝ) := by rfl

/-- Sensitivity of the sample mean is positive when $N > 0$ and $a < b$. -/
theorem meanSensitivity_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    0 < meanSensitivity a b N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- Adjacent-dataset sensitivity bound for `ProbabilityTheory.sampleMean`:
$|\hat{\mu}(f) - \hat{\mu}(f')| \le (b - a) / N$. -/
theorem abs_sampleMean_sub_le_of_adjacentDatasets {N : ℕ} {a b : ℝ} {f f' : Fin N → ℝ}
    (hf : ∀ i, f i ∈ Icc a b) (hf' : ∀ i, f' i ∈ Icc a b)
    (hadj : InformationTheory.AdjacentDatasets f f') :
    |sampleMean f - sampleMean f'| ≤ meanSensitivity a b N := by
  rcases (InformationTheory.adjacentDatasets_iff f f').mp hadj with ⟨i₀, hi₀⟩
  rw [sampleMean_apply, sampleMean_apply, Fintype.card_fin, meanSensitivity_def, ← sub_div,
    ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i₀ (fun i _ hne ↦ sub_eq_zero.mpr (hi₀ i hne))
      (fun h ↦ absurd (Finset.mem_univ i₀) h), abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
    ⟨by linarith [(hf i₀).2, (hf' i₀).1], by linarith [(hf' i₀).2, (hf i₀).1]⟩) (Nat.cast_nonneg N)

private lemma update_const_mem_Icc {N : ℕ} [NeZero N] {a b : ℝ} (hab : a ≤ b) (i : Fin N) :
    Function.update (fun _ : Fin N ↦ a) 0 b i ∈ Icc a b := by
  classical
  by_cases hi : i = 0 <;> simp [hi, hab]

/-- Tightness of `meanSensitivity`: adjacent datasets in $[a, b]$ achieve $(b - a) / N$. -/
theorem exists_adjacentDatasets_abs_sampleMean_sub_eq {N : ℕ} [NeZero N] {a b : ℝ} (hab : a ≤ b) :
    ∃ f f' : Fin N → ℝ, (∀ i, f i ∈ Icc a b) ∧ (∀ i, f' i ∈ Icc a b) ∧
      InformationTheory.AdjacentDatasets f f' ∧
      |sampleMean f - sampleMean f'| = meanSensitivity a b N := by
  classical
  let f : Fin N → ℝ := fun _ ↦ a
  let f' : Fin N → ℝ := Function.update f 0 b
  refine ⟨f, f', fun _ ↦ ⟨le_rfl, hab⟩, update_const_mem_Icc hab,
    InformationTheory.adjacentDatasets_update f 0 b, ?_⟩
  rw [sampleMean_apply, sampleMean_apply, Fintype.card_fin, meanSensitivity_def, ← sub_div,
    ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (0 : Fin N) (fun i _ hne ↦ by simp [f', f, Function.update_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp only [f', f, Function.update_self, abs_div, Nat.abs_cast, abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab)]

/-- Population-normalized finite-sample variance
$\hat{\sigma}^2(f) = \frac{1}{N} \sum_{i} (f_i - \hat{\mu}(f))^2$, expressed via canonical
`ProbabilityTheory.centeredL2Norm`. -/
def sampleVariance {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ProbabilityTheory.centeredL2Norm x ^ 2 / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `sampleVariance`. -/
theorem sampleVariance_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleVariance x = ProbabilityTheory.centeredL2Norm x ^ 2 / (Fintype.card ι : ℝ) := by rfl

/-- Population-normalized finite-sample standard deviation
$\hat{\sigma}(f) = \|\mathbf{f} - \hat{\mu}(f)\mathbf{1}\|_2 / \sqrt{N}$, defined via
canonical `ProbabilityTheory.centeredL2Norm`. -/
def sampleStdDev {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ProbabilityTheory.centeredL2Norm x / Real.sqrt (Fintype.card ι : ℝ)

/-- Definitional unfolding of `sampleStdDev`. -/
theorem sampleStdDev_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleStdDev x = ProbabilityTheory.centeredL2Norm x / Real.sqrt (Fintype.card ι : ℝ) := by rfl

/-- Sample standard deviation of a constant vector vanishes. -/
theorem sampleStdDev_const {ι : Type*} [Fintype ι] (c : ℝ) :
    sampleStdDev (fun _ : ι ↦ c) = 0 := by
  rw [sampleStdDev_def, ProbabilityTheory.centeredL2Norm_const, zero_div]

/-- Sensitivity $\Delta_{\hat{\sigma}} = \frac{\sqrt{N - 1}}{N} (b - a)$ of `sampleStdDev`. -/
def stdSensitivity (a b : ℝ) (N : ℕ) : ℝ := (Real.sqrt ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (b - a)

/-- Definitional unfolding of `stdSensitivity`. -/
theorem stdSensitivity_def (a b : ℝ) (N : ℕ) :
    stdSensitivity a b N = (Real.sqrt ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (b - a) := by rfl

/-- `stdSensitivity` is nonnegative whenever $a \le b$. -/
theorem stdSensitivity_nonneg {a b : ℝ} {N : ℕ} (hab : a ≤ b) : 0 ≤ stdSensitivity a b N :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg N)) (sub_nonneg.mpr hab)

/-- `stdSensitivity` is strictly positive whenever $a < b$ and $N \ge 2$. -/
theorem stdSensitivity_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 2 ≤ N) :
    0 < stdSensitivity a b N := by
  rw [stdSensitivity_def]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))) (sub_pos.mpr hab)

private lemma sum_sq_sub_sampleMean_of_eq_zero_ne {N : ℕ} (hN : 1 ≤ N)
    (g : Fin N → ℝ) (i₀ : Fin N) (h0 : ∀ i, i ≠ i₀ → g i = 0) :
    ∑ i : Fin N, (g i - sampleMean g) ^ 2 = (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (g i₀) ^ 2 := by
  classical
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hmean : sampleMean g = g i₀ / (N : ℝ) := by
    rw [sampleMean_apply, Fintype.card_fin,
      Finset.sum_eq_single i₀ (fun i _ hne ↦ h0 i hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  rw [hmean, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl fun i hi ↦ by rw [h0 i (Finset.ne_of_mem_erase hi), zero_sub, neg_sq],
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_fin, Nat.cast_sub hN, Nat.cast_one]
  field_simp [hN_ne]; ring

private lemma sampleStdDev_eq_norm_div_sqrt {N : ℕ} (f : Fin N → ℝ) :
    sampleStdDev f = ‖(WithLp.toLp 2 fun i : Fin N ↦ f i - sampleMean f :
      EuclideanSpace ℝ (Fin N))‖ / Real.sqrt (N : ℝ) := by
  rw [sampleStdDev_def, ProbabilityTheory.centeredL2Norm_apply, Fintype.card_fin,
    EuclideanSpace.norm_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ProbabilityTheory.centerVec_apply, Real.norm_eq_abs, sq_abs]

/-- Adjacent-dataset sensitivity bound for `sampleStdDev`: for $N \ge 1$ and
adjacent datasets in $[a, b]$,
$|\hat{\sigma}(f) - \hat{\sigma}(f')| \le \frac{\sqrt{N - 1}}{N} (b - a)$. -/
theorem abs_sampleStd_sub_le_of_adjacentDatasets {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    {f f' : Fin N → ℝ} (hf : ∀ i, f i ∈ Icc a b) (hf' : ∀ i, f' i ∈ Icc a b)
    (hadj : InformationTheory.AdjacentDatasets f f') :
    |sampleStdDev f - sampleStdDev f'| ≤ stdSensitivity a b N := by
  rcases (InformationTheory.adjacentDatasets_iff f f').mp hadj with ⟨i₀, hi₀⟩
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ f i - sampleMean f
  let u' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ f' i - sampleMean f'
  have hrev : |sampleStdDev f - sampleStdDev f'| ≤ ‖u - u'‖ / Real.sqrt (N : ℝ) := by
    rw [sampleStdDev_eq_norm_div_sqrt f, sampleStdDev_eq_norm_div_sqrt f', ← sub_div, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u u') (Real.sqrt_nonneg _)
  let g : Fin N → ℝ := fun i ↦ f i - f' i
  have hmean_g : sampleMean g = sampleMean f - sampleMean f' := by
    rw [sampleMean_apply, sampleMean_apply, sampleMean_apply, ← sub_div, ← Finset.sum_sub_distrib]
  have hnorm_diff : ‖u - u'‖ =
      Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * |f i₀ - f' i₀| := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin N, ‖(u - u') i‖ ^ 2 = (g i - sampleMean g) ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      have hsub : (u - u') i = g i - sampleMean g := by
        change (f i - sampleMean f) - (f' i - sampleMean f') = (f i - f' i) - sampleMean g
        rw [hmean_g]; ring
      rw [hsub]
    have hsum : ∑ i : Fin N, ‖(u - u') i‖ ^ 2 =
        (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (f i₀ - f' i₀) ^ 2 :=
      (Finset.sum_congr rfl fun i _ ↦ hcoord i).trans
        (sum_sq_sub_sampleMean_of_eq_zero_ne hN g i₀ (fun i hne ↦ sub_eq_zero.mpr (hi₀ i hne)))
    rw [hsum, Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      Real.sqrt_sq_eq_abs]
  have hfactor : Real.sqrt (((N - 1 : ℕ) : ℝ) / (N : ℝ)) / Real.sqrt (N : ℝ) =
      Real.sqrt ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hdiff_le : |f i₀ - f' i₀| ≤ b - a :=
    abs_sub_le_iff.mpr ⟨by linarith [(hf i₀).2, (hf' i₀).1],
      by linarith [(hf' i₀).2, (hf i₀).1]⟩
  calc |sampleStdDev f - sampleStdDev f'|
    _ ≤ ‖u - u'‖ / Real.sqrt (N : ℝ) := hrev
    _ = (Real.sqrt ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * |f i₀ - f' i₀| := by
          rw [hnorm_diff, mul_div_right_comm, hfactor]
    _ ≤ stdSensitivity a b N := by
          rw [stdSensitivity_def]
          exact mul_le_mul_of_nonneg_left hdiff_le
            (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))

private lemma sampleStdDev_update_const {N : ℕ} [NeZero N] {a b : ℝ} (hab : a ≤ b) :
    sampleStdDev (Function.update (fun _ : Fin N ↦ a) 0 b) = stdSensitivity a b N := by
  classical
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  let f' : Fin N → ℝ := Function.update (fun _ : Fin N ↦ a) 0 b
  let g : Fin N → ℝ := fun i ↦ f' i - a
  have hmean_g : sampleMean g = sampleMean f' - a := by
    rw [sampleMean_apply, sampleMean_apply, Fintype.card_fin, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ a (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  have hcongr : ∀ i : Fin N, (f' i - sampleMean f') ^ 2 = (g i - sampleMean g) ^ 2 := fun i ↦ by
    dsimp only [g]; rw [hmean_g]; ring
  have hsum : ∑ i : Fin N, (f' i - sampleMean f') ^ 2 =
      (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (b - a) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcongr i,
      sum_sq_sub_sampleMean_of_eq_zero_ne hN g 0
        (fun i hne ↦ by simp [g, f', Function.update_of_ne hne])]
    simp [g, f']
  change sampleStdDev f' = stdSensitivity a b N
  rw [sampleStdDev_def, ProbabilityTheory.centeredL2Norm_apply, Fintype.card_fin]
  simp only [ProbabilityTheory.centerVec_apply]
  rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_div (Nat.cast_nonneg _),
    Real.sqrt_sq (sub_nonneg.mpr hab), div_mul_eq_mul_div, div_div,
    Real.mul_self_sqrt (Nat.cast_nonneg _), stdSensitivity_def, div_mul_eq_mul_div]

/-- Tightness of `stdSensitivity`: for $N \ge 1$ and $a \le b$, adjacent datasets in $[a, b]$
achieve $|\hat{\sigma}(f) - \hat{\sigma}(f')| = \frac{\sqrt{N - 1}}{N} (b - a)$. -/
theorem exists_adjacentDatasets_abs_sampleStd_sub_eq {N : ℕ} [NeZero N] {a b : ℝ} (hab : a ≤ b) :
    ∃ f f' : Fin N → ℝ, (∀ i, f i ∈ Icc a b) ∧ (∀ i, f' i ∈ Icc a b) ∧
      InformationTheory.AdjacentDatasets f f' ∧
      |sampleStdDev f - sampleStdDev f'| = stdSensitivity a b N := by
  classical
  let f : Fin N → ℝ := fun _ ↦ a
  refine ⟨f, Function.update f 0 b, fun _ ↦ ⟨le_rfl, hab⟩, update_const_mem_Icc hab,
    InformationTheory.adjacentDatasets_update f 0 b, ?_⟩
  rw [sampleStdDev_const, sampleStdDev_update_const hab, zero_sub, abs_neg,
    abs_of_nonneg (stdSensitivity_nonneg hab)]

/-- Joint $\ell_2$-sensitivity $\Delta_{(\hat{\mu}, \hat{\sigma})} = (b - a) / \sqrt{N}$. -/
def jointMeanStdSensitivity (a b : ℝ) (N : ℕ) : ℝ := (b - a) / Real.sqrt (N : ℝ)

/-- Definitional unfolding of `jointMeanStdSensitivity`. -/
theorem jointMeanStdSensitivity_def (a b : ℝ) (N : ℕ) :
    jointMeanStdSensitivity a b N = (b - a) / Real.sqrt (N : ℝ) := by rfl

/-- `jointMeanStdSensitivity` is nonnegative whenever $a \le b$. -/
theorem jointMeanStdSensitivity_nonneg {a b : ℝ} {N : ℕ} (hab : a ≤ b) :
    0 ≤ jointMeanStdSensitivity a b N :=
  div_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)

/-- `jointMeanStdSensitivity` is strictly positive whenever $a < b$ and $N > 0$. -/
theorem jointMeanStdSensitivity_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    0 < jointMeanStdSensitivity a b N :=
  div_pos (sub_pos.mpr hab) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))

/-- Pythagorean identity:
$\Delta_{\hat{\mu}}^2 + \Delta_{\hat{\sigma}}^2 = \Delta_{(\hat{\mu}, \hat{\sigma})}^2$. -/
theorem meanSensitivity_sq_add_stdSensitivity_sq {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    (meanSensitivity a b N) ^ 2 + (stdSensitivity a b N) ^ 2 =
      (jointMeanStdSensitivity a b N) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [meanSensitivity_def, stdSensitivity_def, jointMeanStdSensitivity_def, mul_pow, div_pow,
    div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    Nat.cast_sub hN, Nat.cast_one]
  field_simp [hN_ne]; ring

/-- Two-dimensional Euclidean vector $(\hat{\mu}(f), \hat{\sigma}(f)) \in \mathbb{R}^2$. -/
def jointMeanStdVec {N : ℕ} (f : Fin N → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sampleMean f, sampleStdDev f]

/-- Definitional unfolding of `jointMeanStdVec`. -/
theorem jointMeanStdVec_def {N : ℕ} (f : Fin N → ℝ) :
    jointMeanStdVec f = WithLp.toLp 2 ![sampleMean f, sampleStdDev f] := by rfl

/-- Joint $\ell_2$-sensitivity bound for $(\hat{\mu}, \hat{\sigma})$:
$\|(\hat{\mu}(f), \hat{\sigma}(f)) - (\hat{\mu}(f'), \hat{\sigma}(f'))\|_2
\le (b - a) / \sqrt{N}$. -/
theorem norm_jointMeanStdVec_sub_le_of_adjacentDatasets {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    {f f' : Fin N → ℝ} (hf : ∀ i, f i ∈ Icc a b) (hf' : ∀ i, f' i ∈ Icc a b)
    (hadj : InformationTheory.AdjacentDatasets f f') :
    ‖jointMeanStdVec f - jointMeanStdVec f'‖ ≤ jointMeanStdSensitivity a b N := by
  have hab : a ≤ b := (hf ⟨0, hN⟩).1.trans (hf ⟨0, hN⟩).2
  have hmean_sq : (sampleMean f - sampleMean f') ^ 2 ≤ (meanSensitivity a b N) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sampleMean_sub_le_of_adjacentDatasets hf hf' hadj) 2
  have hstd_sq : (sampleStdDev f - sampleStdDev f') ^ 2 ≤ (stdSensitivity a b N) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sampleStd_sub_le_of_adjacentDatasets hN hf hf' hadj) 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
    show ‖(jointMeanStdVec f - jointMeanStdVec f') 0‖ ^ 2 = (sampleMean f - sampleMean f') ^ 2 by
      rw [Real.norm_eq_abs, sq_abs]; rfl,
    show ‖(jointMeanStdVec f - jointMeanStdVec f') 1‖ ^ 2 =
        (sampleStdDev f - sampleStdDev f') ^ 2 by
      rw [Real.norm_eq_abs, sq_abs]; rfl,
    ← Real.sqrt_sq (jointMeanStdSensitivity_nonneg (N := N) hab),
    ← meanSensitivity_sq_add_stdSensitivity_sq hN]
  exact Real.sqrt_le_sqrt (add_le_add hmean_sq hstd_sq)

/-! ### Gaussian Mechanism Differential Privacy and Multi-Feature Composition -/

/-- Minimum Gaussian noise standard deviation
$\sigma_{\min}(\Delta_f, \varepsilon, \delta) = \Delta_f \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$
for $(\varepsilon, \delta)$-differential privacy. -/
def dpGaussianNoiseMin (Δf ε δ : ℝ) : ℝ :=
  Δf * Real.sqrt (2 * Real.log (1.25 / δ)) / ε

/-- Definitional unfolding of `dpGaussianNoiseMin`. -/
theorem dpGaussianNoiseMin_def (Δf ε δ : ℝ) :
    dpGaussianNoiseMin Δf ε δ = Δf * Real.sqrt (2 * Real.log (1.25 / δ)) / ε := by rfl

private lemma kappa_spec_of_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.sqrt (2 * Real.log (1.25 / δ)) ∧
      2 * Real.log (1.25 / δ) ≤ Real.sqrt (2 * Real.log (1.25 / δ)) ^ 2 := by
  have hL : 0 < Real.log (1.25 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  exact ⟨Real.sqrt_pos.mpr (by linarith),
    (Real.sq_sqrt (by linarith : 0 ≤ 2 * Real.log (1.25 / δ))).ge⟩

/-- Measure-theoretic Dwork--Roth Gaussian mechanism theorem for all $\varepsilon \in (0, 1]$ and
all $\delta \in (0, 1)$: if $|\mu_1 - \mu_2| \le \Delta_f$ and
$\sqrt{v} \ge \sigma_{\min}(\Delta_f, \varepsilon, \delta)$, then $\mathcal{N}(\mu_1, v)$ and
$\mathcal{N}(\mu_2, v)$ are $(\varepsilon, \delta)$-approximately indistinguishable. -/
theorem isApproxIndistinguishable_gaussianReal {μ₁ μ₂ Δf ε δ : ℝ} {v : ℝ≥0}
    (hμ : |μ₁ - μ₂| ≤ Δf) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : dpGaussianNoiseMin Δf ε δ ≤ Real.sqrt (v : ℝ)) :
    InformationTheory.IsApproxIndistinguishable ε δ (gaussianReal μ₁ v) (gaussianReal μ₂ v) := by
  rcases ((abs_nonneg _).trans hμ).eq_or_lt with rfl | hΔ_pos
  · have hμ_eq : μ₁ = μ₂ := sub_eq_zero.mp (abs_nonpos_iff.mp hμ)
    subst hμ_eq
    exact InformationTheory.isApproxIndistinguishable_refl (gaussianReal μ₁ v) hε0.le hδ0.le
  · obtain ⟨hκ, hκ2⟩ := kappa_spec_of_mem_Ioo hδ0 hδ1
    have hσ' : Real.sqrt (2 * Real.log (1.25 / δ)) * Δf / ε ≤ Real.sqrt (v : ℝ) := by
      rw [mul_comm]; exact hσ
    rw [show v = ⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ from
      Subtype.ext (Real.sq_sqrt v.coe_nonneg).symm]
    exact InformationTheory.isApproxIndistinguishable_gaussianReal
      hμ hΔ_pos hε0 hε1 hδ0 hκ hκ2 hσ'

private lemma adjacentDatasets_subtypeVal {N : ℕ} {P : ℝ → Prop}
    {S S' : Fin N → Subtype P} (hadj : InformationTheory.AdjacentDatasets S S') :
    InformationTheory.AdjacentDatasets (fun i ↦ (S i).1) (fun i ↦ (S' i).1) := by
  rcases (InformationTheory.adjacentDatasets_iff S S').mp hadj with ⟨i₀, hi₀⟩
  exact (InformationTheory.adjacentDatasets_iff _ _).mpr
    ⟨i₀, fun i hi ↦ congr_arg Subtype.val (hi₀ i hi)⟩

/-- Differential privacy of the Gaussian sample-mean mechanism for all $\varepsilon \in (0, 1]$ and
all $\delta \in (0, 1)$ when $\sqrt{v} \ge \sigma_{\min}((b - a) / N, \varepsilon, \delta)$. -/
theorem sampleMean_gaussianMechanism_isDifferentiallyPrivate {N : ℕ}
    {a b ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {v : ℝ≥0} (hσ : dpGaussianNoiseMin (meanSensitivity a b N) ε δ ≤ Real.sqrt (v : ℝ)) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S : Fin N → Subtype (· ∈ Icc a b) ↦ gaussianReal (sampleMean (fun i ↦ (S i).1)) v)
      ε δ :=
  (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun S S' hadj ↦
    isApproxIndistinguishable_gaussianReal
      (abs_sampleMean_sub_le_of_adjacentDatasets (fun i ↦ (S i).2) (fun i ↦ (S' i).2)
        (adjacentDatasets_subtypeVal hadj))
      hε0 hε1 hδ0 hδ1 hσ

/-- Differential privacy of the Gaussian sample standard deviation mechanism for $N \ge 1$ and all
$\varepsilon \in (0, 1]$, $\delta \in (0, 1)$ when
$\sqrt{v} \ge \sigma_{\min}(\Delta_{\hat{\sigma}}, \varepsilon, \delta)$. -/
theorem sampleStd_gaussianMechanism_isDifferentiallyPrivate {N : ℕ} (hN : 1 ≤ N)
    {a b ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {v : ℝ≥0} (hσ : dpGaussianNoiseMin (stdSensitivity a b N) ε δ ≤ Real.sqrt (v : ℝ)) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S : Fin N → Subtype (· ∈ Icc a b) ↦ gaussianReal (sampleStdDev (fun i ↦ (S i).1)) v)
      ε δ :=
  (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr fun S S' hadj ↦
    isApproxIndistinguishable_gaussianReal
      (abs_sampleStd_sub_le_of_adjacentDatasets hN (fun i ↦ (S i).2) (fun i ↦ (S' i).2)
        (adjacentDatasets_subtypeVal hadj))
      hε0 hε1 hδ0 hδ1 hσ

/-- Joint $(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-differential privacy for
independently releasing the noisy sample mean and sample standard deviation via `Measure.prod`. -/
theorem sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate {N : ℕ} (hN : 1 ≤ N)
    {a b ε₁ ε₂ δ₁ δ₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1) {v₁ v₂ : ℝ≥0}
    (hσ₁ : dpGaussianNoiseMin (meanSensitivity a b N) ε₁ δ₁ ≤ Real.sqrt (v₁ : ℝ))
    (hσ₂ : dpGaussianNoiseMin (stdSensitivity a b N) ε₂ δ₂ ≤ Real.sqrt (v₂ : ℝ)) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S : Fin N → Subtype (· ∈ Icc a b) ↦
        (gaussianReal (sampleMean (fun i ↦ (S i).1)) v₁).prod
          (gaussianReal (sampleStdDev (fun i ↦ (S i).1)) v₂))
      (ε₁ + ε₂) (δ₁ + δ₂) :=
  InformationTheory.IsDifferentiallyPrivate.prod_of_isProbabilityMeasure
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (sampleMean_gaussianMechanism_isDifferentiallyPrivate hε₁0 hε₁1 hδ₁0 hδ₁1 hσ₁)
    (sampleStd_gaussianMechanism_isDifferentiallyPrivate hN hε₂0 hε₂1 hδ₂0 hδ₂1 hσ₂)

/-- Joint $(\varepsilon, \delta)$-differential privacy for the isotropic bivariate Gaussian
mechanism releasing $(\hat{\mu}, \hat{\sigma}) \in \mathbb{R}^2$ for $N \ge 1$ and all
$\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, and
$\sigma \ge \sigma_{\min}((b - a) / \sqrt{N}, \varepsilon, \delta)$. -/
theorem jointMeanStd_multivariateGaussian_isDifferentiallyPrivate {N : ℕ} (hN : 1 ≤ N)
    {a b ε δ σ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : dpGaussianNoiseMin (jointMeanStdSensitivity a b N) ε δ ≤ σ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S : Fin N → Subtype (· ∈ Icc a b) ↦
        multivariateGaussian (jointMeanStdVec (fun i ↦ (S i).1)) (σ ^ 2 • (1 : Matrix _ _ ℝ)))
      ε δ :=
  InformationTheory.isDifferentiallyPrivate_gaussianVector
    (Δ := jointMeanStdSensitivity a b N) hε0 hε1 hδ0 hδ1
    (by rw [dpGaussianNoiseMin_def] at hσ; exact hσ) fun S S' hadj ↦
      norm_jointMeanStdVec_sub_le_of_adjacentDatasets hN
        (fun i ↦ (S i).2) (fun i ↦ (S' i).2) (adjacentDatasets_subtypeVal hadj)

private lemma adjacentDatasets_proj {N m : ℕ} {a b : Fin m → ℝ}
    {S S' : Fin N → (j : Fin m) → Subtype (· ∈ Icc (a j) (b j))}
    (hadj : InformationTheory.AdjacentDatasets S S') (j : Fin m) :
    InformationTheory.AdjacentDatasets (fun i ↦ S i j) (fun i ↦ S' i j) := by
  rcases (InformationTheory.adjacentDatasets_iff S S').mp hadj with ⟨i₀, hi₀⟩
  exact (InformationTheory.adjacentDatasets_iff _ _).mpr
    ⟨i₀, fun i hi ↦ congr_fun (hi₀ i hi) j⟩

/-- Multi-feature $(\sum_j (\varepsilon_{1,j} + \varepsilon_{2,j}), \sum_j (\delta_{1,j} +
\delta_{2,j}))$-differential privacy for independently releasing $(\hat{\mu}_j, \hat{\sigma}_j)$
across all $m$ features via `Measure.pi` composition. -/
theorem multiFeature_sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate {N m : ℕ}
    (hN : 1 ≤ N) {a b ε₁ ε₂ δ₁ δ₂ : Fin m → ℝ}
    (hε₁0 : ∀ j, 0 < ε₁ j) (hε₁1 : ∀ j, ε₁ j ≤ 1)
    (hδ₁0 : ∀ j, 0 < δ₁ j) (hδ₁1 : ∀ j, δ₁ j < 1)
    (hε₂0 : ∀ j, 0 < ε₂ j) (hε₂1 : ∀ j, ε₂ j ≤ 1)
    (hδ₂0 : ∀ j, 0 < δ₂ j) (hδ₂1 : ∀ j, δ₂ j < 1) {v₁ v₂ : Fin m → ℝ≥0}
    (hσ₁ : ∀ j, dpGaussianNoiseMin (meanSensitivity (a j) (b j) N) (ε₁ j) (δ₁ j) ≤
      Real.sqrt (v₁ j : ℝ))
    (hσ₂ : ∀ j, dpGaussianNoiseMin (stdSensitivity (a j) (b j) N) (ε₂ j) (δ₂ j) ≤
      Real.sqrt (v₂ j : ℝ)) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S : Fin N → (j : Fin m) → Subtype (· ∈ Icc (a j) (b j)) ↦
        Measure.pi fun j : Fin m ↦
          (gaussianReal (sampleMean (fun i ↦ (S i j).1)) (v₁ j)).prod
            (gaussianReal (sampleStdDev (fun i ↦ (S i j).1)) (v₂ j)))
      (∑ j : Fin m, (ε₁ j + ε₂ j)) (∑ j : Fin m, (δ₁ j + δ₂ j)) :=
  InformationTheory.IsDifferentiallyPrivate.pi_of_isProbabilityMeasure
    (fun _ _ ↦ inferInstance) fun j ↦ (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr
      fun S S' hadj ↦ (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
        (sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate hN
          (hε₁0 j) (hε₁1 j) (hδ₁0 j) (hδ₁1 j) (hε₂0 j) (hε₂1 j) (hδ₂0 j) (hδ₂1 j)
          (hσ₁ j) (hσ₂ j))
        (fun i ↦ S i j) (fun i ↦ S' i j) (adjacentDatasets_proj hadj j)

/-- Multi-feature $(\sum_j \varepsilon_j, \sum_j \delta_j)$-differential privacy for releasing
isotropic bivariate Gaussian mechanisms for $(\hat{\mu}_j, \hat{\sigma}_j)$ across all $m$
features via `Measure.pi` composition. -/
theorem multiFeature_jointMeanStd_multivariateGaussian_isDifferentiallyPrivate {N m : ℕ}
    (hN : 1 ≤ N) {a b ε δ σ : Fin m → ℝ}
    (hε0 : ∀ j, 0 < ε j) (hε1 : ∀ j, ε j ≤ 1) (hδ0 : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j < 1)
    (hσ : ∀ j, dpGaussianNoiseMin (jointMeanStdSensitivity (a j) (b j) N) (ε j) (δ j) ≤ σ j) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S : Fin N → (j : Fin m) → Subtype (· ∈ Icc (a j) (b j)) ↦
        Measure.pi fun j : Fin m ↦
          multivariateGaussian (jointMeanStdVec (fun i ↦ (S i j).1))
            ((σ j) ^ 2 • (1 : Matrix _ _ ℝ)))
      (∑ j : Fin m, ε j) (∑ j : Fin m, δ j) :=
  InformationTheory.IsDifferentiallyPrivate.pi_of_isProbabilityMeasure
    (fun _ _ ↦ inferInstance) fun j ↦ (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mpr
      fun S S' hadj ↦ (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
        (jointMeanStd_multivariateGaussian_isDifferentiallyPrivate hN
          (hε0 j) (hε1 j) (hδ0 j) (hδ1 j) (hσ j))
        (fun i ↦ S i j) (fun i ↦ S' i j) (adjacentDatasets_proj hadj j)

/-! ### Theorem 4 Counterexamples and Utility Bound -/

private lemma not_isApproxIndistinguishable_gaussianReal_of_exp_bound
    {μ ε δ B : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hμ : 0 ≤ μ)
    (hB : -μ ^ 2 / (2 * (v : ℝ)) ≤ B) (hlt : Real.exp (ε + B) / 2 + δ < 1 / 2) :
    ¬ InformationTheory.IsApproxIndistinguishable ε δ (gaussianReal 0 v) (gaussianReal μ v) := by
  intro hInd
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hIic := (hInd.approxIndistinguishableReal (E := Iic (0 : ℝ)) measurableSet_Iic).1
  have hP0 : (gaussianReal 0 v).real (Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 hv]
  have hPμ : (gaussianReal μ v).real (Iic 0) ≤ Real.exp B / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv 0,
      show (0 - μ) / Real.sqrt (v : ℝ) = -(μ / Real.sqrt (v : ℝ)) by ring,
      ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
    have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg hμ (Real.sqrt_nonneg (v : ℝ)))
    rw [div_pow, Real.sq_sqrt hv_pos.le, neg_div, div_div, mul_comm (v : ℝ) 2, ← neg_div] at hq
    exact hq.trans (by rw [one_div, inv_mul_eq_div]; gcongr)
  have hmul : Real.exp ε * (gaussianReal μ v).real (Iic 0) ≤ Real.exp (ε + B) / 2 :=
    (mul_le_mul_of_nonneg_left hPμ (Real.exp_pos ε).le).trans_eq
      (by rw [← mul_div_assoc, ← Real.exp_add])
  linarith

private lemma log_five_lt_two : Real.log 5 < 2 := by
  have hsq : (5 / 2 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) two_ne_zero
  rw [sq (Real.exp 1), ← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-1), Real.exp_one_gt_d9]

/-- Counterexample showing necessity of $\varepsilon \le 1$: at $\Delta_f = 1$, $\delta = 1/4$,
and $\varepsilon = 20 > 1$, $\sigma = \sigma_{\min}(1, 20, 1/4)$ fails $(20, 1/4)$-DP. -/
theorem exists_eps_gt_one_not_isApproxIndistinguishable_gaussianReal :
    ∃ (ε δ : ℝ) (v : ℝ≥0), 1 < ε ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      dpGaussianNoiseMin 1 ε δ = Real.sqrt (v : ℝ) ∧
      ¬ InformationTheory.IsApproxIndistinguishable ε δ (gaussianReal 0 v) (gaussianReal 1 v) := by
  set σ : ℝ := dpGaussianNoiseMin 1 20 (1 / 4)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hσ_eq : σ = Real.sqrt (2 * Real.log 5) / 20 := by
    dsimp only [σ]; rw [dpGaussianNoiseMin_def, show (1.25 : ℝ) / (1 / 4) = 5 by norm_num, one_mul]
  have hσ_pos : 0 < σ := by rw [hσ_eq]; positivity
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ_pos.ne')
  refine ⟨20, 1 / 4, v, by norm_num, by norm_num, by norm_num, (Real.sqrt_sq hσ_pos.le).symm,
    not_isApproxIndistinguishable_gaussianReal_of_exp_bound hv_ne zero_le_one (B := -50) ?_ ?_⟩
  · have h2v : 2 * (v : ℝ) = Real.log 5 / 100 := by
      change 2 * σ ^ 2 = _; rw [hσ_eq, div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h2v, one_pow, neg_div, div_div_eq_mul_div, neg_le_neg_iff, le_div_iff₀ hlog5]
    linarith [log_five_lt_two]
  · linarith [(Real.exp_le_exp.mpr (by norm_num : (20 + (-50 : ℝ)) ≤ -1)).trans_lt
      exp_neg_one_lt_half]

/-- Refutation of Theorem 4 on `IsDifferentiallyPrivate` when $\varepsilon > 1$: for all $N \ge 1$,
the Gaussian sample-mean mechanism on $[0, N]$ with `dpGaussianNoiseMin (meanSensitivity 0 N N) ε δ`
fails $(\varepsilon, \delta)$-DP at $\varepsilon = 20 > 1, \delta = 1/4$. -/
theorem exists_eps_gt_one_sampleMean_not_isDifferentiallyPrivate {N : ℕ} [NeZero N] :
    ∃ (ε δ : ℝ) (v : ℝ≥0), 1 < ε ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      dpGaussianNoiseMin (meanSensitivity 0 N N) ε δ = Real.sqrt (v : ℝ) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
        (fun S : Fin N → Subtype (· ∈ Icc (0 : ℝ) (N : ℝ)) ↦
          gaussianReal (sampleMean (fun i ↦ (S i).1)) v) ε δ := by
  obtain ⟨ε, δ, v, hε, hδ0, hδ1, hv, hnot⟩ :=
    exists_eps_gt_one_not_isApproxIndistinguishable_gaussianReal
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨ε, δ, v, hε, hδ0, hδ1,
    by rw [meanSensitivity_def, sub_zero, div_self hN_ne]; exact hv, fun hDP ↦ ?_⟩
  let S : Fin N → Subtype (· ∈ Icc (0 : ℝ) (N : ℝ)) := fun _ ↦ ⟨0, le_rfl, Nat.cast_nonneg N⟩
  let S' := Function.update S 0 ⟨(N : ℝ), Nat.cast_nonneg N, le_rfl⟩
  have hInd := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP S S'
    (InformationTheory.adjacentDatasets_update S 0 _)
  have hmeanS : sampleMean (fun i ↦ (S i).1) = 0 := sampleMean_const (ι := Fin N) (0 : ℝ)
  have hmeanS' : sampleMean (fun i ↦ (S' i).1) = 1 := by
    rw [sampleMean_apply, Fintype.card_fin, Finset.sum_eq_single (0 : Fin N)
      (fun i _ hne ↦ by dsimp only [S']; rw [Function.update_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    dsimp only [S']; rw [Function.update_self]; exact div_self hN_ne
  rw [hmeanS, hmeanS'] at hInd; exact hnot hInd

/-- Counterexample showing that calibrating Gaussian noise for `sampleStdDev`
using `meanSensitivity` violates $(\varepsilon, \delta)$-DP even at
$\varepsilon = 1, \delta = 1/4, N = 100$. -/
theorem exists_sampleStd_meanSensitivity_not_isDifferentiallyPrivate :
    ∃ v : ℝ≥0,
      dpGaussianNoiseMin (meanSensitivity 0 1 100) 1 (1 / 4) = Real.sqrt (v : ℝ) ∧
      ¬ InformationTheory.IsDifferentiallyPrivate
        (fun S : Fin 100 → Subtype (· ∈ Icc (0 : ℝ) 1) ↦
          gaussianReal (sampleStdDev (fun i ↦ (S i).1)) v) 1 (1 / 4) := by
  classical
  set σ : ℝ := dpGaussianNoiseMin (meanSensitivity 0 1 100) 1 (1 / 4)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hσ_eq : σ = Real.sqrt (2 * Real.log 5) / 100 := by
    dsimp only [σ]
    rw [dpGaussianNoiseMin_def, meanSensitivity_def, show (1.25 : ℝ) / (1 / 4) = 5 by norm_num]
    ring
  have hσ_pos : 0 < σ := by rw [hσ_eq]; positivity
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ_pos.ne')
  refine ⟨v, (Real.sqrt_sq hσ_pos.le).symm, fun hDP ↦ ?_⟩
  let z0 : Subtype (· ∈ Icc (0 : ℝ) 1) := ⟨0, by norm_num, by norm_num⟩
  let z1 : Subtype (· ∈ Icc (0 : ℝ) 1) := ⟨1, by norm_num, by norm_num⟩
  let S : Fin 100 → Subtype (· ∈ Icc (0 : ℝ) 1) := fun _ ↦ z0
  let S' : Fin 100 → Subtype (· ∈ Icc (0 : ℝ) 1) := Function.update S 0 z1
  have hInd := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP S S'
    (InformationTheory.adjacentDatasets_update S 0 z1)
  have hval' : (fun i : Fin 100 ↦ (S' i).1) = Function.update (fun _ : Fin 100 ↦ (0 : ℝ)) 0 1 := by
    funext i; by_cases hi : i = 0 <;> simp [S', S, z0, z1, hi]
  rw [sampleStdDev_const 0,
    show sampleStdDev (fun i ↦ (S' i).1) = Real.sqrt 99 / 100 by
      rw [hval', sampleStdDev_update_const (by norm_num : (0 : ℝ) ≤ 1), stdSensitivity_def]
      norm_num]
    at hInd
  refine not_isApproxIndistinguishable_gaussianReal_of_exp_bound hv_ne (by positivity)
    (B := -12) ?_ ?_ hInd
  · have h2v : 2 * (v : ℝ) = Real.log 5 / 2500 := by
      change 2 * σ ^ 2 = _; rw [hσ_eq, div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [div_pow, Real.sq_sqrt (by norm_num), h2v, neg_div, neg_le_neg_iff,
      show (99 / (100 : ℝ) ^ 2) / (Real.log 5 / 2500) = 99 / (4 * Real.log 5) by
        field_simp [hlog5.ne']; ring, le_div_iff₀ (by positivity : 0 < 4 * Real.log 5)]
    linarith [log_five_lt_two]
  · linarith [(Real.exp_le_exp.mpr (by norm_num : (1 + (-12 : ℝ)) ≤ -1)).trans_lt
      exp_neg_one_lt_half]

/-- Utility bound for $N = 10{,}000, \varepsilon = 1, \delta = 10^{-5}$: achieving
$\sigma_{\min} < 0.21$ ms for the sample mean requires a bounded feature range $b - a \le 420$ ms.
-/
theorem dpGaussianNoiseMin_utility_10000_lt {a b : ℝ} (hab : a < b) (hrange : b - a ≤ 420) :
    dpGaussianNoiseMin (meanSensitivity a b 10000) 1 ((10 : ℝ) ^ (-5 : ℤ)) < 21 / 100 := by
  have hlog_lt : Real.log 125000 < 12 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    calc (125000 : ℝ) < (27 / 10 : ℝ) ^ 12 := by norm_num
      _ < Real.exp 1 ^ 12 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hsqrt_lt : Real.sqrt (2 * Real.log 125000) < 5 := by
    rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  rw [dpGaussianNoiseMin_def, meanSensitivity_def,
    show (1.25 : ℝ) / (10 : ℝ) ^ (-5 : ℤ) = 125000 by norm_num, div_one]
  calc (b - a) / (10000 : ℝ) * Real.sqrt (2 * Real.log 125000)
    _ < (b - a) / (10000 : ℝ) * 5 :=
        mul_lt_mul_of_pos_left hsqrt_lt (div_pos (sub_pos.mpr hab) (by norm_num))
    _ ≤ 21 / 100 := by linarith

/-- Counterexample over the $[0, 1000]$ ms feature range at $N = 10{,}000, \varepsilon = 1,
\delta = 10^{-5}$: the minimum Gaussian noise strictly exceeds $0.48$ ms for the sample mean and
strictly exceeds $48$ ms for the sample standard deviation, both exceeding $0.21$ ms. -/
theorem dpGaussianNoiseMin_utility_10000_range_1000_gt :
    (48 / 100 : ℝ) < dpGaussianNoiseMin (meanSensitivity 0 1000 10000) 1 ((10 : ℝ) ^ (-5 : ℤ)) ∧
      (48 : ℝ) < dpGaussianNoiseMin (stdSensitivity 0 1000 10000) 1 ((10 : ℝ) ^ (-5 : ℤ)) := by
  have hexp_lt : Real.exp (35 / 3) < 125000 := by
    have hpow : Real.exp (35 / 3) ^ 3 < (125000 : ℝ) ^ 3 := by
      calc Real.exp (35 / 3) ^ 3 = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 1 ^ 35 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (272 / 100 : ℝ) ^ 35 :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
        _ < (125000 : ℝ) ^ 3 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
  have hlog_gt : (35 / 3 : ℝ) < Real.log 125000 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
  have h125 : (1.25 : ℝ) / (10 : ℝ) ^ (-5 : ℤ) = 125000 := by norm_num
  have hsqrt_gt : (48 / 10 : ℝ) < Real.sqrt (2 * Real.log 125000) := by
    rw [show (48 / 10 : ℝ) = Real.sqrt ((48 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [dpGaussianNoiseMin_def, meanSensitivity_def, h125, div_one]
    linarith
  · rw [dpGaussianNoiseMin_def, stdSensitivity_def, h125, div_one]
    have hprod_gt : (480 : ℝ) < Real.sqrt 9999 * Real.sqrt (2 * Real.log 125000) := by
      rw [← Real.sqrt_mul (by norm_num),
        show (480 : ℝ) = Real.sqrt (480 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsimp : Real.sqrt ((10000 - 1 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) * (1000 - 0) *
        Real.sqrt (2 * Real.log 125000) =
        Real.sqrt 9999 * Real.sqrt (2 * Real.log 125000) / 10 := by
      rw [show ((10000 - 1 : ℕ) : ℝ) = 9999 by norm_num,
        show ((10000 : ℕ) : ℝ) = 10000 by norm_num]; ring
    rw [hsimp]; linarith

/-! ### Evidence Quantization, Balanced Accuracy, and Fixed-Point Precision -/

/-- Evidence timestamp quantization operator $Q_r(t) = \lfloor t / r \rfloor \cdot r$. -/
def quantizeTimestamp (r t : ℝ) : ℝ := ⌊t / r⌋ * r

/-- Definitional unfolding of `quantizeTimestamp`. -/
theorem quantizeTimestamp_def (r t : ℝ) : quantizeTimestamp r t = ⌊t / r⌋ * r := by rfl

/-- For resolution $r > 0$, $Q_r(t) \le t$. -/
theorem quantizeTimestamp_le {r : ℝ} (hr : 0 < r) (t : ℝ) : quantizeTimestamp r t ≤ t :=
  (le_div_iff₀ hr).mp (Int.floor_le (t / r))

/-- For resolution $r > 0$, $t < Q_r(t) + r$. -/
theorem lt_quantizeTimestamp_add {r : ℝ} (hr : 0 < r) (t : ℝ) :
    t < quantizeTimestamp r t + r := by
  have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / r)) hr
  rwa [div_mul_cancel₀ t hr.ne', add_mul, one_mul, ← quantizeTimestamp_def] at h

/-- For resolution $r > 0$, the quantization residual $t - Q_r(t)$ lies in $[0, r)$. -/
theorem quantizeTimestamp_error_mem_Ico {r : ℝ} (hr : 0 < r) (t : ℝ) :
    t - quantizeTimestamp r t ∈ Ico 0 r :=
  ⟨sub_nonneg.mpr (quantizeTimestamp_le hr t),
    sub_lt_iff_lt_add'.mpr (lt_quantizeTimestamp_add hr t)⟩

/-- Idempotence of evidence quantization: $Q_r(Q_r(t)) = Q_r(t)$ for $r > 0$. -/
@[simp]
theorem quantizeTimestamp_idem {r : ℝ} (hr : 0 < r) (t : ℝ) :
    quantizeTimestamp r (quantizeTimestamp r t) = quantizeTimestamp r t := by
  rw [quantizeTimestamp_def, quantizeTimestamp_def, mul_div_cancel_right₀ _ hr.ne',
    Int.floor_intCast]

/-- Monotonicity of $t \mapsto Q_r(t)$ for $r \ge 0$. -/
theorem quantizeTimestamp_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (quantizeTimestamp r) :=
  fun _ _ ht ↦ mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right ht hr))) hr

/-- Information leaked by evidence quantization over $[0, T_{\max}]$ at resolution $r$:
$\log_2(T_{\max} / r)$ bits. -/
def quantizationLeakageBits (Tmax r : ℝ) : ℝ := Real.logb 2 (Tmax / r)

/-- Definitional unfolding of `quantizationLeakageBits`. -/
theorem quantizationLeakageBits_def (Tmax r : ℝ) :
    quantizationLeakageBits Tmax r = Real.logb 2 (Tmax / r) := by rfl

/-- Information leaked by a single accept/reject attestation decision: $1$ bit. -/
def zkpopLeakageBits : ℝ := 1

/-- Definitional unfolding of `zkpopLeakageBits`. -/
theorem zkpopLeakageBits_def : zkpopLeakageBits = 1 := by rfl

/-- Whenever the quantization grid has more than $2$ bins ($2 r < T_{\max}$ with $r > 0$),
evidence quantization leaks strictly more than $1$ bit: $1 < \log_2(T_{\max} / r)$. -/
theorem zkpopLeakageBits_lt_quantizationLeakageBits {Tmax r : ℝ} (hr : 0 < r)
    (hT : 2 * r < Tmax) : zkpopLeakageBits < quantizationLeakageBits Tmax r := by
  rw [zkpopLeakageBits_def, quantizationLeakageBits_def,
    Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos (by linarith) hr), Real.rpow_one]
  exact (lt_div_iff₀ hr).mpr hT

/-- Discretized duration entropy on $1 \le K \le T_{\max} / r$ bins ($r > 0$) is at most
$\log_2(T_{\max} / r)$ bits (Theorem 5 proof, line 556). -/
theorem duration_bins_entropy_le_quantizationLeakageBits {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {Tmax r : ℝ} (D : Ω → Fin K) (P : Measure Ω) [IsProbabilityMeasure P]
    (hK : 1 ≤ K) (hr : 0 < r) (hKr : (K : ℝ) * r ≤ Tmax) :
    InformationTheory.shannonEntropyRVReal D P / Real.log 2 ≤
      quantizationLeakageBits Tmax r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : InformationTheory.shannonEntropyRVReal D P ≤ Real.log (K : ℝ) := by
    rw [InformationTheory.shannonEntropyRVReal_def]
    have h := InformationTheory.shannonEntropyReal_le_log_card (P.map D)
    rwa [Fintype.card_fin] at h
  rw [quantizationLeakageBits_def, Real.logb]
  exact div_le_div_of_nonneg_right
    (hcard.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) ((le_div_iff₀ hr).mpr hKr)))
    hlog2.le

/-- Balanced accuracy on a canonical `ProbabilityTheory.ConfusionMatrix` equals
$\frac{\mathrm{TPR} + \mathrm{TNR}}{2}$ and lies in $[0, 1]$. -/
theorem balancedAccuracy_eq_avg_tpr_tnr (cm : ConfusionMatrix) :
    cm.balancedAccuracy = (cm.truePositiveRate + cm.trueNegativeRate) / 2 ∧
      cm.balancedAccuracy ∈ Icc (0 : ℝ) 1 :=
  ⟨cm.balancedAccuracy_def, cm.balancedAccuracy_mem_Icc⟩

/-- Concrete `ProbabilityTheory.ConfusionMatrix` instantiation at the $94.2\%$ balanced-accuracy
operating point ($\mathrm{TPR} = \mathrm{TNR} = 942 / 1000$). -/
theorem example_confusionMatrix_balancedAccuracy :
    let cm : ConfusionMatrix := ⟨942, 58, 58, 942⟩
    cm.truePositiveRate = 942 / 1000 ∧ cm.trueNegativeRate = 942 / 1000 ∧
      cm.balancedAccuracy = 942 / 1000 := by
  simp only [ConfusionMatrix.truePositiveRate_mk, ConfusionMatrix.trueNegativeRate_mk,
    ConfusionMatrix.balancedAccuracy_mk]
  norm_num

/-- Accuracy loss relative to the non-private baseline. -/
def accuracyLoss (baselineAcc privateAcc : ℝ) : ℝ := baselineAcc - privateAcc

/-- Definitional unfolding of `accuracyLoss`. -/
theorem accuracyLoss_def (baselineAcc privateAcc : ℝ) :
    accuracyLoss baselineAcc privateAcc = baselineAcc - privateAcc := by rfl

/-- Accuracy losses relative to the $97.1\%$ non-private baseline: $0.3\%$ without DP,
$2.9\%$ at $\varepsilon = 1.0$ (strictly below $5\%$), and $7.4\%$ at $\varepsilon = 0.1$. -/
theorem table7_accuracy_losses :
    accuracyLoss (971 / 1000) (968 / 1000) = 3 / 1000 ∧
      accuracyLoss (971 / 1000) (942 / 1000) = 29 / 1000 ∧
      accuracyLoss (971 / 1000) (942 / 1000) < 5 / 100 ∧
      accuracyLoss (971 / 1000) (897 / 1000) = 74 / 1000 := by
  simp only [accuracyLoss_def]; norm_num

/-- Threshold sensitivity spreads across $k_\sigma \in [2.0, 4.0]$ in Table VIII: $8.1\%$ at
$m = 6$ ($92.8\%$ vs. $84.7\%$), $4.6\%$ at $m = 12$ ($96.1\%$ vs. $91.5\%$), and $3.6\%$ at
$m = 24$ ($97.4\%$ vs. $93.8\%$), strictly exceeding the $2.3\%$ prose lower bound (line 880). -/
theorem table8_sensitivity_spreads :
    accuracyLoss (928 / 1000) (847 / 1000) = 81 / 1000 ∧
      accuracyLoss (961 / 1000) (915 / 1000) = 46 / 1000 ∧
      accuracyLoss (974 / 1000) (938 / 1000) = 36 / 1000 ∧
      (23 / 1000 : ℝ) < accuracyLoss (974 / 1000) (938 / 1000) := by
  simp only [accuracyLoss_def]; norm_num

/-- Fixed-point circuit resolution $\mathrm{rangeMs} / 2^{\mathrm{bits}}$. -/
def fixedPointResolution (rangeMs : ℝ) (bits : ℕ) : ℝ := rangeMs / (2 : ℝ) ^ bits

/-- Definitional unfolding of `fixedPointResolution`. -/
theorem fixedPointResolution_def (rangeMs : ℝ) (bits : ℕ) :
    fixedPointResolution rangeMs bits = rangeMs / (2 : ℝ) ^ bits := by rfl

/-- For 16-bit fixed-point arithmetic over $[0, 1000]$ ms, the step size is
$1000 / 2^{16} = 125 / 8192 \in (0.015, 0.016)$ ms, and 32-bit divides it by $65536$. -/
theorem fixedPointResolution_1000_16_bounds :
    fixedPointResolution 1000 16 = 125 / 8192 ∧
      15 / 1000 < fixedPointResolution 1000 16 ∧
      fixedPointResolution 1000 16 < 16 / 1000 ∧
      fixedPointResolution 1000 32 = fixedPointResolution 1000 16 / 65536 := by
  simp only [fixedPointResolution_def]; norm_num

end Papers.arxiv_2603_00179

end
