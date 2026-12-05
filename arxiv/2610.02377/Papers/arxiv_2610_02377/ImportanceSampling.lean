module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Blechschmidt, Oliver G. Ernst, Moritz
   Poguntke, Björn Sprungk, "Flow Matching for Fast Posterior Sampling in Bayesian Inverse
   Problems", arXiv:2610.02377, https://arxiv.org/abs/2610.02377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Filtering.EnsembleFilter
public import Papers.arxiv_2610_02377.ImhDiagnostics
import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.Probability.Independence.InfinitePi

/-!
# Self-Normalized Importance Sampling Diagnostics and Asymptotic KL Bounds

This module formalizes the self-normalized importance sampling diagnostics of Blechschmidt,
Ernst, Poguntke, and Sprungk (`arXiv:2610.02377`), verified under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers (`ProbabilityTheory.normalizeWeights`,
`ProbabilityTheory.effectiveSampleSize`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.IndepFun`,
`InformationTheory.klDiv`, `InformationTheory.chiSqDiv`, `ProbabilityTheory.gaussianReal`, and
`MeasureTheory.Measure.infinitePi`).

## Main declarations

* `importanceRhoEst`, `sampleEfficiency`: self-normalized second-moment diagnostic
  $|\kappa| \sum_{i \in \kappa} \bar{W}_i^2$ and sample efficiency $\mathrm{ESS} / |\kappa|$,
  stated directly on `ProbabilityTheory.normalizeWeights` and
  `ProbabilityTheory.effectiveSampleSize`.
* `normalizeWeights_const_mul`, `effectiveSampleSize_normalizeWeights_const_mul`,
  `importanceRhoEst_const_mul`, `sampleEfficiency_const_mul`: scale invariance under nonzero
  constant rescaling of unnormalized weights (such as an unknown posterior normalizing constant).
* `importanceRhoEst_eq_mean_sq_div_sq_mean`, `one_le_importanceRhoEst`,
  `importanceRhoEst_le_card`, `log_importanceRhoEst_le_log_card`,
  `sampleEfficiency_eq_inv_importanceRhoEst`, `sampleEfficiency_le_one`,
  `inv_card_le_sampleEfficiency`, `importanceRhoEst_const`, `importanceRhoEst_single`:
  empirical-moment quotient identity, finite-sample bounds, and sharpness characterizations.
* `importanceRhoSeq`, `tendsto_importanceRhoSeq_ae`, `klDiv_le_lim_log_importanceRhoSeq`,
  `klDiv_bounds_imh_importanceRhoSeq`: strong law of large numbers convergence to
  $\rho = 1 + D_{\chi^2}(\pi_{\mathrm{post}} \| \pi_{\mathrm{flow}})$ and combined
  IMH–importance-sampling KL sandwich bounds.
* `gaussian_importanceRhoSeq_witness`: continuous intended-domain non-vacuity witness on
  `Measure.infinitePi` of i.i.d. standard Gaussian samples.

## Source correspondence

* `paper.tex` (`arXiv:2610.02377`):
  * Section 3.4 & `\label{eq:kl_bounds}` (lines 757–798): `importanceRhoEst`, `importanceRhoSeq`,
    `importanceRhoEst_const_mul`, `importanceRhoEst_eq_mean_sq_div_sq_mean`,
    `one_le_importanceRhoEst`, `importanceRhoEst_le_card`, `log_importanceRhoEst_le_log_card`,
    `tendsto_importanceRhoSeq_ae`, `klDiv_le_lim_log_importanceRhoSeq`,
    `klDiv_bounds_imh_importanceRhoSeq`.
  * Section 3.4 Remark on effective sample size and sample efficiency (lines 799–803):
    `sampleEfficiency`, `sampleEfficiency_eq_inv_importanceRhoEst`, `sampleEfficiency_le_one`,
    `inv_card_le_sampleEfficiency`, `importanceRhoEst_const`, `importanceRhoEst_single`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset
open scoped ENNReal NNReal Topology Function

namespace Papers.arxiv_2610_02377

/-! ### Second-moment diagnostic and sample efficiency -/

/-- Self-normalized second-moment importance sampling diagnostic
$|\kappa| \sum_{i \in \kappa} \bar{W}_i^2$ defined on `ProbabilityTheory.normalizeWeights`. -/
noncomputable def importanceRhoEst {κ : Type*} [Fintype κ] (W : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ) * ∑ i, normalizeWeights W i ^ 2

/-- Definitional unfolding of `importanceRhoEst`. -/
theorem importanceRhoEst_def {κ : Type*} [Fintype κ] (W : κ → ℝ) :
    importanceRhoEst W = (Fintype.card κ : ℝ) * ∑ i, normalizeWeights W i ^ 2 := by rfl

/-- Sample efficiency $\mathrm{ESS} / |\kappa|$ of a finite batch of importance weights, defined
on `ProbabilityTheory.effectiveSampleSize` and `ProbabilityTheory.normalizeWeights`. -/
noncomputable def sampleEfficiency {κ : Type*} [Fintype κ] (W : κ → ℝ) : ℝ :=
  effectiveSampleSize (normalizeWeights W) / (Fintype.card κ : ℝ)

/-- Definitional unfolding of `sampleEfficiency`. -/
theorem sampleEfficiency_def {κ : Type*} [Fintype κ] (W : κ → ℝ) :
    sampleEfficiency W = effectiveSampleSize (normalizeWeights W) / (Fintype.card κ : ℝ) := by rfl

/-! ### Scale invariance and empirical-moment quotient identity -/

/-- Scale invariance of normalized importance weights: multiplying all raw weights by a nonzero
constant `c` (such as an unknown posterior normalizing constant $Z(y)$) leaves
`normalizeWeights W i` unchanged. -/
theorem normalizeWeights_const_mul {κ : Type*} [Fintype κ] {W : κ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (i : κ) :
    normalizeWeights (fun j ↦ c * W j) i = normalizeWeights W i := by
  simp only [normalizeWeights_apply, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Scale invariance of `effectiveSampleSize (normalizeWeights W)` under nonzero rescaling of raw
weights. -/
theorem effectiveSampleSize_normalizeWeights_const_mul {κ : Type*} [Fintype κ] {W : κ → ℝ} {c : ℝ}
    (hc : c ≠ 0) :
    effectiveSampleSize (normalizeWeights (fun j ↦ c * W j)) =
      effectiveSampleSize (normalizeWeights W) := by
  simp only [effectiveSampleSize_apply, normalizeWeights_const_mul hc]

/-- Scale invariance of the second-moment diagnostic `importanceRhoEst` under nonzero rescaling
of raw weights. -/
theorem importanceRhoEst_const_mul {κ : Type*} [Fintype κ] {W : κ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    importanceRhoEst (fun j ↦ c * W j) = importanceRhoEst W := by
  simp only [importanceRhoEst_def, normalizeWeights_const_mul hc]

/-- Scale invariance of `sampleEfficiency` under nonzero rescaling of raw weights. -/
theorem sampleEfficiency_const_mul {κ : Type*} [Fintype κ] {W : κ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    sampleEfficiency (fun j ↦ c * W j) = sampleEfficiency W := by
  simp only [sampleEfficiency_def, effectiveSampleSize_normalizeWeights_const_mul hc]

/-- Empirical-moment quotient identity for the self-normalized second-moment estimator:
$n \sum_{i} \bar{W}_i^2 = (\frac{1}{n}\sum_{i} W_i^2) / (\frac{1}{n}\sum_{i} W_i)^2$. -/
theorem importanceRhoEst_eq_mean_sq_div_sq_mean {κ : Type*} [Fintype κ] {W : κ → ℝ}
    (hcard : Fintype.card κ ≠ 0) (hsum : ∑ j, W j ≠ 0) :
    importanceRhoEst W =
      ((∑ i, W i ^ 2) / (Fintype.card κ : ℝ)) / ((∑ i, W i) / (Fintype.card κ : ℝ)) ^ 2 := by
  rw [importanceRhoEst_def]
  simp_rw [normalizeWeights_apply, div_pow, ← Finset.sum_div]
  have hcard' : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  field_simp [hcard', hsum]

/-! ### Finite-sample Cauchy–Schwarz, cardinality, and sharpness bounds -/

/-- Cauchy–Schwarz lower bound: for any batch of weights with nonzero sum,
$1 \le |\kappa| \sum_{i \in \kappa} \bar{W}_i^2$. -/
theorem one_le_importanceRhoEst {κ : Type*} [Fintype κ] {W : κ → ℝ} (hsum : ∑ j, W j ≠ 0) :
    1 ≤ importanceRhoEst W := by
  have hcard : Fintype.card κ ≠ 0 := by
    intro h0
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    exact hsum (by simp)
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hsq : 0 ≤ ∑ i : κ, (normalizeWeights W i - (Fintype.card κ : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i : κ, (normalizeWeights W i - (Fintype.card κ : ℝ)⁻¹) ^ 2 =
      (∑ i : κ, normalizeWeights W i ^ 2) - (Fintype.card κ : ℝ)⁻¹ := by
    have hpt : ∀ i : κ, (normalizeWeights W i - (Fintype.card κ : ℝ)⁻¹) ^ 2 =
        normalizeWeights W i ^ 2 - 2 * (Fintype.card κ : ℝ)⁻¹ * normalizeWeights W i +
          ((Fintype.card κ : ℝ)⁻¹) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_normalizeWeights_eq_one hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
    ring
  rw [hexpand] at hsq
  rw [importanceRhoEst_def]
  have hmul :
      0 ≤ (Fintype.card κ : ℝ) * ((∑ i : κ, normalizeWeights W i ^ 2) - (Fintype.card κ : ℝ)⁻¹) :=
    mul_nonneg hcard_pos.le hsq
  rw [mul_sub, mul_inv_cancel₀ hcard_pos.ne'] at hmul
  linarith

/-- Finite-sample cardinality upper bound: for nonnegative weights,
$|\kappa| \sum_{i \in \kappa} \bar{W}_i^2 \le |\kappa|$. -/
theorem importanceRhoEst_le_card {κ : Type*} [Fintype κ] {W : κ → ℝ} (hW : ∀ i, 0 ≤ W i) :
    importanceRhoEst W ≤ (Fintype.card κ : ℝ) := by
  rw [importanceRhoEst_def]
  have hsum_sq_le : ∑ i : κ, normalizeWeights W i ^ 2 ≤ 1 := by
    by_cases hsum : ∑ j, W j = 0
    · simp [normalizeWeights_apply, hsum]
    · have hex : ∃ i : κ, 0 < W i := by
        by_contra hall
        push Not at hall
        have hzero : ∀ i : κ, W i = 0 := fun i ↦ le_antisymm (hall i) (hW i)
        exact hsum (by simp [hzero])
      have hess := one_le_effectiveSampleSize_normalizeWeights hW hex
      rw [effectiveSampleSize_apply] at hess
      have hpos : 0 < ∑ i : κ, normalizeWeights W i ^ 2 := by
        have h1 : 1 ≤ (Fintype.card κ : ℝ) * ∑ i : κ, normalizeWeights W i ^ 2 := by
          simpa [importanceRhoEst_def] using one_le_importanceRhoEst hsum
        have hnn : 0 ≤ ∑ i : κ, normalizeWeights W i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rcases hnn.eq_or_lt with h0 | hp
        · rw [← h0, mul_zero] at h1; linarith
        · exact hp
      exact (one_le_inv₀ hpos).mp hess
  calc (Fintype.card κ : ℝ) * ∑ i, normalizeWeights W i ^ 2
      ≤ (Fintype.card κ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _)
    _ = (Fintype.card κ : ℝ) := mul_one _

/-- Logarithmic finite-sample upper bound: the empirical upper bound
$\log(|\kappa| \sum_{i \in \kappa} \bar{W}_i^2)$ never exceeds $\log |\kappa|$. -/
theorem log_importanceRhoEst_le_log_card {κ : Type*} [Fintype κ] {W : κ → ℝ}
    (hW : ∀ i, 0 ≤ W i) (hsum : ∑ j, W j ≠ 0) :
    Real.log (importanceRhoEst W) ≤ Real.log (Fintype.card κ : ℝ) := by
  have hpos : 0 < importanceRhoEst W := lt_of_lt_of_le zero_lt_one (one_le_importanceRhoEst hsum)
  exact Real.log_le_log hpos (importanceRhoEst_le_card hW)

/-- Sample efficiency equals the reciprocal of the second-moment diagnostic:
$\mathrm{ESS} / |\kappa| = (|\kappa| \sum_{i \in \kappa} \bar{W}_i^2)^{-1}$. -/
theorem sampleEfficiency_eq_inv_importanceRhoEst {κ : Type*} [Fintype κ] (W : κ → ℝ) :
    sampleEfficiency W = (importanceRhoEst W)⁻¹ := by
  rw [sampleEfficiency_def, effectiveSampleSize_apply, importanceRhoEst_def, mul_inv,
    div_eq_mul_inv, mul_comm]

/-- Sample efficiency is at most `1` whenever the raw weights have nonzero sum. -/
theorem sampleEfficiency_le_one {κ : Type*} [Fintype κ] {W : κ → ℝ} (hsum : ∑ j, W j ≠ 0) :
    sampleEfficiency W ≤ 1 := by
  rw [sampleEfficiency_eq_inv_importanceRhoEst]
  exact inv_le_one_of_one_le₀ (one_le_importanceRhoEst hsum)

/-- Sample efficiency is at least $1 / |\kappa|$ for nonnegative weights with nonzero sum. -/
theorem inv_card_le_sampleEfficiency {κ : Type*} [Fintype κ] {W : κ → ℝ}
    (hW : ∀ i, 0 ≤ W i) (hsum : ∑ j, W j ≠ 0) :
    ((Fintype.card κ : ℝ))⁻¹ ≤ sampleEfficiency W := by
  rw [sampleEfficiency_eq_inv_importanceRhoEst]
  have hpos : 0 < importanceRhoEst W := lt_of_lt_of_le zero_lt_one (one_le_importanceRhoEst hsum)
  exact inv_anti₀ hpos (importanceRhoEst_le_card hW)

/-- Sharpness of the lower bound on `importanceRhoEst` and upper bound on `effectiveSampleSize`:
constant nonzero weights achieve `importanceRhoEst = 1` and `effectiveSampleSize = |κ|`. -/
theorem importanceRhoEst_const {κ : Type*} [Fintype κ] [Nonempty κ] {c : ℝ} (hc : c ≠ 0) :
    importanceRhoEst (fun _ : κ ↦ c) = 1 ∧
      effectiveSampleSize (normalizeWeights (fun _ : κ ↦ c)) = (Fintype.card κ : ℝ) := by
  have hcard' : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnw : ∀ i : κ, normalizeWeights (fun _ : κ ↦ c) i = (Fintype.card κ : ℝ)⁻¹ := fun i ↦ by
    rw [normalizeWeights_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard', hc]
  have hsq : ∑ i : κ, normalizeWeights (fun _ : κ ↦ c) i ^ 2 = (Fintype.card κ : ℝ)⁻¹ := by
    simp_rw [hnw]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard']
  refine ⟨?_, ?_⟩
  · rw [importanceRhoEst_def, hsq, mul_inv_cancel₀ hcard']
  · rw [effectiveSampleSize_apply, hsq, inv_inv]

/-- Sharpness of the upper bound on `importanceRhoEst` and lower bound on `effectiveSampleSize`:
a single nonzero weight achieves `importanceRhoEst = |κ|` and `effectiveSampleSize = 1`. -/
theorem importanceRhoEst_single {κ : Type*} [Fintype κ] [DecidableEq κ] (i₀ : κ)
    {c : ℝ} (hc : c ≠ 0) :
    importanceRhoEst (fun i : κ ↦ if i = i₀ then c else 0) = (Fintype.card κ : ℝ) ∧
      effectiveSampleSize (normalizeWeights (fun i : κ ↦ if i = i₀ then c else 0)) = 1 := by
  let W : κ → ℝ := fun i ↦ if i = i₀ then c else 0
  have hsum : ∑ j : κ, W j = c := by simp [W]
  have hnw : ∀ i : κ, normalizeWeights W i = if i = i₀ then 1 else 0 := fun i ↦ by
    rw [normalizeWeights_apply, hsum]
    by_cases hi : i = i₀
    · simp [W, hi, div_self hc]
    · simp [W, hi]
  have hsq : ∑ i : κ, normalizeWeights W i ^ 2 = 1 := by
    simp_rw [hnw]
    simp [ite_pow]
  refine ⟨?_, ?_⟩
  · change importanceRhoEst W = (Fintype.card κ : ℝ)
    rw [importanceRhoEst_def, hsq, mul_one]
  · change effectiveSampleSize (normalizeWeights W) = 1
    rw [effectiveSampleSize_apply, hsq, inv_one]

/-! ### Strong law of large numbers and asymptotic KL upper bound -/

/-- Sequence form of the self-normalized second-moment estimator for the first `n` weights
of an infinite sequence `W : ℕ → ℝ`. -/
noncomputable def importanceRhoSeq (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ∑ i ∈ Finset.range n, (W i / ∑ j ∈ Finset.range n, W j) ^ 2

/-- Definitional unfolding of `importanceRhoSeq`. -/
theorem importanceRhoSeq_def (W : ℕ → ℝ) :
    importanceRhoSeq W = fun n : ℕ ↦
      (n : ℝ) * ∑ i ∈ Finset.range n, (W i / ∑ j ∈ Finset.range n, W j) ^ 2 := by rfl

/-- Pointwise evaluation of `importanceRhoSeq`. -/
@[simp]
theorem importanceRhoSeq_apply (W : ℕ → ℝ) (n : ℕ) :
    importanceRhoSeq W n =
      (n : ℝ) * ∑ i ∈ Finset.range n, (W i / ∑ j ∈ Finset.range n, W j) ^ 2 := by rfl

/-- Identification of the sequence estimator `importanceRhoSeq` with the finite-batch estimator
`importanceRhoEst` on `Fin n`. -/
theorem importanceRhoSeq_eq_importanceRhoEst (W : ℕ → ℝ) (n : ℕ) :
    importanceRhoSeq W n = importanceRhoEst (fun i : Fin n ↦ W i) := by
  rw [importanceRhoSeq_apply, importanceRhoEst_def, Fintype.card_fin]
  simp_rw [normalizeWeights_apply, Fin.sum_univ_eq_sum_range W]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (W i / ∑ j ∈ Finset.range n, W j) ^ 2)]

/-- Empirical-moment quotient identity for `importanceRhoSeq`. -/
theorem importanceRhoSeq_eq_mean_sq_div_sq_mean (W : ℕ → ℝ) {n : ℕ}
    (hn : n ≠ 0) (hsum : ∑ j ∈ Finset.range n, W j ≠ 0) :
    importanceRhoSeq W n =
      ((∑ i ∈ Finset.range n, W i ^ 2) / (n : ℝ)) /
        ((∑ i ∈ Finset.range n, W i) / (n : ℝ)) ^ 2 := by
  rw [importanceRhoSeq_eq_importanceRhoEst]
  have hsum' : ∑ j : Fin n, W j ≠ 0 := by rwa [Fin.sum_univ_eq_sum_range W]
  have hcard : Fintype.card (Fin n) ≠ 0 := by simpa using hn
  rw [importanceRhoEst_eq_mean_sq_div_sq_mean hcard hsum', Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ W i ^ 2), Fin.sum_univ_eq_sum_range W]

/-- Strong law of large numbers for self-normalized importance sampling: for pairwise independent
identically distributed samples `X i` with law `πFlow` and finite $\chi^2$ divergence
$D_{\chi^2}(\pi_{\mathrm{post}} \,\Vert\, \pi_{\mathrm{flow}}) < \infty$, any positive constant
multiple `c > 0` of the Radon–Nikodym weights yields almost-sure convergence
$n \sum_{i=1}^n \bar{W}_i^2 \to 1 + D_{\chi^2}(\pi_{\mathrm{post}} \,\Vert\, \pi_{\mathrm{flow}})$
and $\log(n \sum_{i=1}^n \bar{W}_i^2) \to
\log(1 + D_{\chi^2}(\pi_{\mathrm{post}} \,\Vert\, \pi_{\mathrm{flow}}))$. -/
theorem tendsto_importanceRhoSeq_ae {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {πPost πFlow : Measure 𝒳}
    [IsProbabilityMeasure πPost] [IsProbabilityMeasure πFlow]
    (hχ : chiSqDiv πPost πFlow ≠ ∞) {X : ℕ → Ω → 𝒳}
    (hX_law : ∀ i, HasLaw (X i) πFlow P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ importanceRhoSeq
          (fun i ↦ c * (πPost.rnDeriv πFlow (X i ω)).toReal) n)
        atTop (𝓝 (1 + (chiSqDiv πPost πFlow).toReal)) ∧
      Tendsto (fun n ↦ Real.log (importanceRhoSeq
          (fun i ↦ c * (πPost.rnDeriv πFlow (X i ω)).toReal) n))
        atTop (𝓝 (Real.log (1 + (chiSqDiv πPost πFlow).toReal))) := by
  let r : 𝒳 → ℝ := fun x ↦ (πPost.rnDeriv πFlow x).toReal
  let g : 𝒳 → ℝ := fun x ↦ c * r x
  let g2 : 𝒳 → ℝ := fun x ↦ g x ^ 2
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv πPost πFlow).ennreal_toReal
  have hg_meas : Measurable g := measurable_const.mul hr_meas
  have hg2_meas : Measurable g2 := hg_meas.pow_const 2
  have hr_lp2 : MemLp r 2 πFlow :=
    InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
  have hr_int : Integrable r πFlow :=
    memLp_one_iff_integrable.mp (hr_lp2.mono_exponent one_le_two)
  have hg_int : Integrable g πFlow := hr_int.const_mul c
  have hr_sq_int : Integrable (fun x ↦ r x ^ 2) πFlow := hr_lp2.integrable_sq
  have hg2_int : Integrable g2 πFlow := by
    have hfun : g2 = fun x ↦ c ^ 2 * r x ^ 2 := by funext x; dsimp [g2, g]; ring
    rw [hfun]
    exact hr_sq_int.const_mul (c ^ 2)
  have hr_mean : ∫ x, r x ∂πFlow = 1 := by
    have h := InformationTheory.integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top
      (μ := πPost) (ν := πFlow) (f := fun _ ↦ (1 : ℝ)) hχ
    simpa [r] using h.symm
  have hg_mean : ∫ x, g x ∂πFlow = c := by
    simp only [g, integral_const_mul, hr_mean, mul_one]
  have hr_sq_mean : ∫ x, r x ^ 2 ∂πFlow = 1 + (chiSqDiv πPost πFlow).toReal := by
    rw [InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_comm]
  have hg2_mean : ∫ x, g2 x ∂πFlow = c ^ 2 * (1 + (chiSqDiv πPost πFlow).toReal) := by
    have hfun : g2 = fun x ↦ c ^ 2 * r x ^ 2 := by funext x; dsimp [g2, g]; ring
    rw [hfun, integral_const_mul, hr_sq_mean]
  have hidentX : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_law i).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law i).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hgX_int : Integrable (g ∘ X 0) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable (hX_law 0).aemeasurable).mp
      (by rwa [(hX_law 0).map_eq])
  have hg2X_int : Integrable (g2 ∘ X 0) P :=
    (integrable_map_measure hg2_meas.aestronglyMeasurable (hX_law 0).aemeasurable).mp
      (by rwa [(hX_law 0).map_eq])
  have hmean1 : ∫ ω, (g ∘ X 0) ω ∂P = c := by
    rw [← hg_mean, ← (hX_law 0).map_eq,
      integral_map (hX_law 0).aemeasurable hg_meas.aestronglyMeasurable]
    rfl
  have hmean2 : ∫ ω, (g2 ∘ X 0) ω ∂P = c ^ 2 * (1 + (chiSqDiv πPost πFlow).toReal) := by
    rw [← hg2_mean, ← (hX_law 0).map_eq,
      integral_map (hX_law 0).aemeasurable hg2_meas.aestronglyMeasurable]
    rfl
  have hslln1 := strong_law_ae_real (fun i ↦ g ∘ X i) hgX_int
    (fun i j hij ↦ (hindep hij).comp hg_meas hg_meas)
    (fun i ↦ (hidentX i).comp hg_meas)
  have hslln2 := strong_law_ae_real (fun i ↦ g2 ∘ X i) hg2X_int
    (fun i j hij ↦ (hindep hij).comp hg2_meas hg2_meas)
    (fun i ↦ (hidentX i).comp hg2_meas)
  rw [hmean1] at hslln1
  rw [hmean2] at hslln2
  filter_upwards [hslln1, hslln2] with ω hω1 hω2
  have hL_pos : 0 < 1 + (chiSqDiv πPost πFlow).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDiv πPost πFlow)]
  have hquot : Tendsto (fun n : ℕ ↦
        ((∑ i ∈ Finset.range n, (g (X i ω)) ^ 2) / (n : ℝ)) /
          ((∑ i ∈ Finset.range n, g (X i ω)) / (n : ℝ)) ^ 2)
      atTop (𝓝 (1 + (chiSqDiv πPost πFlow).toReal)) := by
    have hdiv := hω2.div (hω1.pow 2) (pow_ne_zero 2 hc.ne')
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne')] at hdiv
    exact hdiv
  have hev : ∀ᶠ n : ℕ in atTop,
      ((∑ i ∈ Finset.range n, (g (X i ω)) ^ 2) / (n : ℝ)) /
        ((∑ i ∈ Finset.range n, g (X i ω)) / (n : ℝ)) ^ 2 =
      importanceRhoSeq (fun i ↦ g (X i ω)) n := by
    filter_upwards [eventually_ne_atTop 0, hω1.eventually (Ioi_mem_nhds hc)] with n hn hpos
    have hsum : ∑ i ∈ Finset.range n, g (X i ω) ≠ 0 := by
      intro h0
      simp only [Function.comp_apply] at hpos
      rw [h0, zero_div] at hpos
      exact lt_irrefl 0 hpos
    exact (importanceRhoSeq_eq_mean_sq_div_sq_mean (fun i ↦ g (X i ω)) hn hsum).symm
  have hrho : Tendsto (fun n ↦ importanceRhoSeq (fun i ↦ g (X i ω)) n)
      atTop (𝓝 (1 + (chiSqDiv πPost πFlow).toReal)) := hquot.congr' hev
  exact ⟨hrho, (Real.continuousAt_log hL_pos.ne').tendsto.comp hrho⟩

/-- Asymptotic KL upper bound from self-normalized importance sampling: whenever
$D_{\chi^2}(\pi_{\mathrm{post}} \,\Vert\, \pi_{\mathrm{flow}}) < \infty$, the KL divergence is
finite and bounded above by $\log(1 + D_{\chi^2}(\pi_{\mathrm{post}} \,\Vert\,
\pi_{\mathrm{flow}}))$, which is the almost-sure limit of $\log(n \sum_{i=1}^n \bar{W}_i^2)$. -/
theorem klDiv_le_lim_log_importanceRhoSeq {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {πPost πFlow : Measure 𝒳}
    [IsProbabilityMeasure πPost] [IsProbabilityMeasure πFlow]
    (hχ : chiSqDiv πPost πFlow ≠ ∞) {X : ℕ → Ω → 𝒳}
    (hX_law : ∀ i, HasLaw (X i) πFlow P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {c : ℝ} (hc : 0 < c) :
    klDiv πPost πFlow ≠ ∞ ∧
      (klDiv πPost πFlow).toReal ≤ Real.log (1 + (chiSqDiv πPost πFlow).toReal) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Real.log (importanceRhoSeq
          (fun i ↦ c * (πPost.rnDeriv πFlow (X i ω)).toReal) n))
        atTop (𝓝 (Real.log (1 + (chiSqDiv πPost πFlow).toReal))) := by
  have hup_enn : klDiv πPost πFlow ≤
      ENNReal.ofReal (Real.log (1 + (chiSqDiv πPost πFlow).toReal)) :=
    InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ
  have hkl_ne_top : klDiv πPost πFlow ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup_enn
  have hlog_nn : 0 ≤ Real.log (1 + (chiSqDiv πPost πFlow).toReal) :=
    Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv πPost πFlow)])
  have hup : (klDiv πPost πFlow).toReal ≤ Real.log (1 + (chiSqDiv πPost πFlow).toReal) := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
    rwa [ENNReal.toReal_ofReal hlog_nn] at hmono
  have hae := (tendsto_importanceRhoSeq_ae hχ hX_law hindep hc).mono fun _ h ↦ h.2
  exact ⟨hkl_ne_top, hup, hae⟩

private lemma isProbabilityMeasure_withDensity_ofReal' {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hf1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ f)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn),
    hf1, ENNReal.ofReal_one]

/-- Combined IMH–Pinsker lower bound and asymptotic self-normalized importance sampling upper
bound on the KL divergence for nonnegative probability densities:
$\frac{1}{2}(1 - \bar{\alpha})^2 \le D_{\mathrm{KL}}(f\mu \,\Vert\, g\mu) \le \log \rho$, where
$\log(n \sum_{i=1}^n \bar{W}_i^2) \to \log \rho$ almost surely for unnormalized density ratios
$W_i = c f(X_i) / g(X_i)$. -/
theorem klDiv_bounds_imh_importanceRhoSeq {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1)
    (hχ : chiSqDiv (μ.withDensity (ENNReal.ofReal ∘ f))
      (μ.withDensity (ENNReal.ofReal ∘ g)) ≠ ∞)
    {P : Measure Ω} {X : ℕ → Ω → 𝒳}
    (hX_law : ∀ i, HasLaw (X i) (μ.withDensity (ENNReal.ofReal ∘ g)) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {c : ℝ} (hc : 0 < c) :
    let πt := μ.withDensity (ENNReal.ofReal ∘ f)
    let πq := μ.withDensity (ENNReal.ofReal ∘ g)
    let ρ := 1 + (chiSqDiv πt πq).toReal
    (1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2 ≤ (klDiv πt πq).toReal ∧
      (klDiv πt πq).toReal ≤ Real.log ρ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Real.log (importanceRhoSeq
          (fun i ↦ c * f (X i ω) / g (X i ω)) n))
        atTop (𝓝 (Real.log ρ)) := by
  let πt := μ.withDensity (ENNReal.ofReal ∘ f)
  let πq := μ.withDensity (ENNReal.ofReal ∘ g)
  have : IsProbabilityMeasure πt := isProbabilityMeasure_withDensity_ofReal' hf_nn hf_int hf1
  have : IsProbabilityMeasure πq := isProbabilityMeasure_withDensity_ofReal' hg_nn hg_int hg1
  have ⟨hρ, hlo, hup⟩ := klDiv_sandwich_imh_chiSq μ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1 hχ
  rw [hρ] at hup
  have hlim := (tendsto_importanceRhoSeq_ae hχ hX_law hindep hc).mono fun _ h ↦ h.2
  let r : 𝒳 → ℝ := fun x ↦ f x / g x
  have hr_meas : Measurable r := hf_meas.div hg_meas
  have hfm : Measurable (ENNReal.ofReal ∘ f) := hf_meas.ennreal_ofReal
  have hgm : Measurable (ENNReal.ofReal ∘ g) := hg_meas.ennreal_ofReal
  have hrm : Measurable (ENNReal.ofReal ∘ r) := hr_meas.ennreal_ofReal
  have hπt_ac : πt ≪ πq := InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top hχ
  let S : Set 𝒳 := {x : 𝒳 | g x = 0}
  have hS_meas : MeasurableSet S := hg_meas (measurableSet_singleton 0)
  have hπq_S : πq S = 0 := by
    rw [withDensity_apply _ hS_meas, setLIntegral_eq_zero_iff' hS_meas hgm.aemeasurable]
    exact Filter.Eventually.of_forall fun x hx ↦ by simp [S] at hx; simp [hx]
  have hπt_S : πt S = 0 := hπt_ac hπq_S
  have hf_zero_S : ∀ᵐ x ∂μ, x ∈ S → ENNReal.ofReal (f x) = 0 := by
    rw [withDensity_apply _ hS_meas, setLIntegral_eq_zero_iff' hS_meas hfm.aemeasurable] at hπt_S
    exact hπt_S
  have hπt_wd : πt = πq.withDensity (ENNReal.ofReal ∘ r) := by
    dsimp only [πt, πq]
    rw [← withDensity_mul μ hgm hrm]
    refine withDensity_congr_ae ?_
    filter_upwards [hf_zero_S] with x hx
    simp only [Pi.mul_apply, Function.comp_apply, r]
    by_cases hgx : g x = 0
    · rw [hx hgx, hgx, ENNReal.ofReal_zero, zero_mul]
    · rw [← ENNReal.ofReal_mul (hg_nn x), mul_div_cancel₀ _ hgx]
  have hrn : πt.rnDeriv πq =ᵐ[πq] ENNReal.ofReal ∘ r := by
    rw [hπt_wd]
    exact Measure.rnDeriv_withDensity πq hrm
  have hrn_real : ∀ᵐ x ∂πq, (πt.rnDeriv πq x).toReal = r x :=
    hrn.mono fun x hx ↦ by
      have hr_nn : 0 ≤ r x := div_nonneg (hf_nn x) (hg_nn x)
      simp only [hx, Function.comp_apply, ENNReal.toReal_ofReal hr_nn]
  have hmeas_eq : MeasurableSet {x : 𝒳 | (πt.rnDeriv πq x).toReal = r x} :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv πt πq).ennreal_toReal hr_meas
  have hae_all : ∀ᵐ ω ∂P, ∀ i : ℕ, (πt.rnDeriv πq (X i ω)).toReal = r (X i ω) := by
    rw [ae_all_iff]
    intro i
    have hmap : P.map (X i) = πq := (hX_law i).map_eq
    exact (ae_map_iff (hX_law i).aemeasurable hmeas_eq).mp (hmap.symm ▸ hrn_real)
  have hlim_ratio : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Real.log (importanceRhoSeq
      (fun i ↦ c * f (X i ω) / g (X i ω)) n))
      atTop (𝓝 (Real.log (1 + (chiSqDiv πt πq).toReal))) := by
    filter_upwards [hlim, hae_all] with ω hω hEq
    have hW : (fun i ↦ c * f (X i ω) / g (X i ω)) =
        fun i ↦ c * (πt.rnDeriv πq (X i ω)).toReal := by
      funext i
      rw [hEq i, mul_div_assoc]
    rwa [hW]
  exact ⟨hlo, hup, hlim_ratio⟩

/-! ### Intended-domain non-vacuity witness -/

/-- Continuous intended-domain non-vacuity witness: on the infinite product space of i.i.d.
standard Gaussian draws `P = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` with shifted
Gaussian posterior `πPost = gaussianReal 1 1`, all hypotheses of `tendsto_importanceRhoSeq_ae`
hold jointly with `0 < chiSqDiv πPost πFlow < ∞`, yielding almost-sure convergence for every
positive scale `c > 0`. -/
theorem gaussian_importanceRhoSeq_witness :
    let πPost : Measure ℝ := gaussianReal 1 1
    let πFlow : Measure ℝ := gaussianReal 0 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ πFlow)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      IsProbabilityMeasure πPost ∧
      IsProbabilityMeasure πFlow ∧
      0 < chiSqDiv πPost πFlow ∧
      chiSqDiv πPost πFlow < ∞ ∧
      (∀ i, HasLaw (X i) πFlow P) ∧
      Pairwise ((· ⟂ᵢ[P] ·) on X) ∧
      ∀ c : ℝ, 0 < c →
        ∀ᵐ ω ∂P,
          Tendsto (fun n ↦ importanceRhoSeq
              (fun i ↦ c * (πPost.rnDeriv πFlow (X i ω)).toReal) n)
            atTop (𝓝 (1 + (chiSqDiv πPost πFlow).toReal)) ∧
          Tendsto (fun n ↦ Real.log (importanceRhoSeq
              (fun i ↦ c * (πPost.rnDeriv πFlow (X i ω)).toReal) n))
            atTop (𝓝 (Real.log (1 + (chiSqDiv πPost πFlow).toReal))) := by
  let πPost : Measure ℝ := gaussianReal 1 1
  let πFlow : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ πFlow)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hw := gaussian_imh_kl_sandwich_witness
  have hπPost_eq : (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ gaussianPDFReal 1 1) =
      πPost := (gaussianReal_of_var_ne_zero 1 hv).symm
  have hπFlow_eq : (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ gaussianPDFReal 0 1) =
      πFlow := (gaussianReal_of_var_ne_zero 0 hv).symm
  have hχ_ne_top : chiSqDiv πPost πFlow ≠ ∞ := by
    rw [← hπPost_eq, ← hπFlow_eq]
    exact hw.2.2.2.2.2.2.2.2.1
  have hkl_pos : 0 < klDiv πPost πFlow := by
    rw [← hπPost_eq, ← hπFlow_eq]
    exact hw.2.2.2.2.2.2.2.2.2.2.1
  have hχ_pos : 0 < chiSqDiv πPost πFlow :=
    lt_of_lt_of_le hkl_pos (InformationTheory.klDiv_le_chiSqDiv (μ := πPost) (ν := πFlow))
  have hX_law : ∀ i, HasLaw (X i) πFlow P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ πFlow) i⟩
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun _ _ hij ↦
    (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).indepFun hij
  refine ⟨inferInstance, inferInstance, inferInstance, hχ_pos, lt_top_iff_ne_top.mpr hχ_ne_top,
    hX_law, hindep, fun c hc ↦ tendsto_importanceRhoSeq_ae hχ_ne_top hX_law hindep hc⟩

end Papers.arxiv_2610_02377
