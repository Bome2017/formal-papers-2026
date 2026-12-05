module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, "Minimax Quantile
Lower Bounds for Interactive Statistical Decision Making with Privacy", arXiv:2606.23096 (v1),
https://arxiv.org/abs/2606.23096. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2606_23096/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2606_23096.Defs
public import Papers.arxiv_2606_23096.GaussianPrivatization
public import Papers.arxiv_2606_23096.LeCam
public import Papers.arxiv_2606_23096.MIPrivacy
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Moments.Variance

/-!
# Classical and Coordinatewise Gaussian MI-Private Mean Estimation

This module formalizes Section VI.A (`\label{sec:nonprivate-mean}`, Theorem 6), Section VI.D
(`\label{sec:private-mean}`, Theorem 9), and the mean-estimation comparison in Section VI.F of
Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, and
Mikael Skoglund, *"Minimax Quantile Lower Bounds for Interactive Statistical Decision Making with
Privacy"* (`arXiv:2606.23096v1`).

## Main declarations

- `Papers.arxiv_2606_23096.gaussianSampleLaw`, `Papers.arxiv_2606_23096.MeanEstimator`,
  `Papers.arxiv_2606_23096.DetMeanEstimator`, `Papers.arxiv_2606_23096.meanEstSqLoss`:
  product Gaussian observation model, estimators, and squared estimation error.
- `Papers.arxiv_2606_23096.gaussian_mean_estimation_minimax_quantile`,
  `Papers.arxiv_2606_23096.det_gaussian_mean_estimation_minimax_quantile`: classical minimax
  quantile lower bound.
- `Papers.arxiv_2606_23096.GMeanEstRule`, `Papers.arxiv_2606_23096.gmiMeanEstJointSY`,
  `Papers.arxiv_2606_23096.mutualInfo_gmiMeanEstJointSY`: coordinatewise Gaussian MI-private
  estimation rules, joint raw and privatized law, and exact mutual-information identity.
- `Papers.arxiv_2606_23096.hasGaussianNoiseFloor_gmiMeanEst`,
  `Papers.arxiv_2606_23096.hasGaussianTwoPointHardness_gmiMeanEst`,
  `Papers.arxiv_2606_23096.private_gaussian_mean_estimation_minimax_quantile`: verification of
  Assumptions 1–2 and MI-private Gaussian mean estimation lower bound.
- `Papers.arxiv_2606_23096.antitoneOn_private_mean_lower_bound`,
  `Papers.arxiv_2606_23096.nonprivate_lt_private_mean_lower_bound`,
  `Papers.arxiv_2606_23096.tendsto_private_mean_lower_bound_atTop`: privacy-budget comparisons
  and infinite-budget recovery.

## Source correspondence

- `\label{sec:nonprivate-mean}` (Section VI.A) → `Papers.arxiv_2606_23096.gaussianSampleLaw`,
  `Papers.arxiv_2606_23096.MeanEstimator`, `Papers.arxiv_2606_23096.DetMeanEstimator`,
  `Papers.arxiv_2606_23096.meanEstOutcomeLaw`, `Papers.arxiv_2606_23096.detMeanEstOutcomeLaw`,
  `Papers.arxiv_2606_23096.detMeanEstOutcomeLaw_eq_meanEstOutcomeLaw`,
  `Papers.arxiv_2606_23096.meanEstSqLoss`
- `\label{thm:nonprivate-mean}` (Theorem 6) →
  `Papers.arxiv_2606_23096.gaussian_mean_estimation_minimax_quantile`,
  `Papers.arxiv_2606_23096.det_gaussian_mean_estimation_minimax_quantile`,
  `Papers.arxiv_2606_23096.gaussian_mean_estimation_nonvacuous`
- `\label{sec:private-mean}` (Section VI.D) → `Papers.arxiv_2606_23096.GMeanEstRule`,
  `Papers.arxiv_2606_23096.gmiMeanEstJointSY`, `Papers.arxiv_2606_23096.snd_gmiMeanEstJointSY`,
  `Papers.arxiv_2606_23096.mutualInfo_gmiMeanEstJointSY`,
  `Papers.arxiv_2606_23096.nonempty_miPrivateClass_gmiMeanEst`,
  `Papers.arxiv_2606_23096.hasGaussianNoiseFloor_gmiMeanEst`,
  `Papers.arxiv_2606_23096.hasGaussianTwoPointHardness_gmiMeanEst`
- `\label{thm:private-mean}` (Theorem 9) →
  `Papers.arxiv_2606_23096.private_gaussian_mean_estimation_minimax_quantile`,
  `Papers.arxiv_2606_23096.private_gaussian_mean_estimation_nonvacuous`
- `\label{sec:comparison}` (Section VI.F) →
  `Papers.arxiv_2606_23096.antitoneOn_private_mean_lower_bound`,
  `Papers.arxiv_2606_23096.nonprivate_lt_private_mean_lower_bound`,
  `Papers.arxiv_2606_23096.tendsto_private_mean_lower_bound_atTop`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23096

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

private lemma lt_top_of_ofReal_mul_le_ofReal {δ B : ℝ} (hδ : 0 < δ) {q : ℝ≥0∞}
    (hle : ENNReal.ofReal δ * q ≤ ENNReal.ofReal B) : q < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne', top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

private lemma snd_map_compProd_prodMkLeft {𝓢 𝓨 𝒵 : Type*} [MeasurableSpace 𝓢]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝒵] (ρ : Measure (𝓢 × 𝓨)) [IsProbabilityMeasure ρ]
    (κ : Kernel 𝓨 𝒵) [IsMarkovKernel κ] :
    (((ρ ⊗ₘ κ.prodMkLeft 𝓢).map fun p ↦ (p.1.1, (p.1.2, p.2)))).snd = ρ.snd ⊗ₘ κ := by
  have hmeas₁ : Measurable (fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.1, (p.1.2, p.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hmeas₂ : Measurable (fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [Measure.snd, Measure.map_map measurable_snd hmeas₁]
  change (ρ ⊗ₘ κ.prodMkLeft 𝓢).map (fun p ↦ (p.1.2, p.2)) = ρ.snd ⊗ₘ κ
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
  rintro _ ⟨u, hu, w, hw, rfl⟩
  rw [Measure.map_apply hmeas₂ (hu.prod hw), Measure.compProd_apply_prod hu hw]
  have hpre : (fun p : (𝓢 × 𝓨) × 𝒵 ↦ (p.1.2, p.2)) ⁻¹' (u ×ˢ w) = (univ ×ˢ u) ×ˢ w := by
    ext ⟨⟨_, _⟩, _⟩; simp
  rw [hpre, Measure.compProd_apply_prod (MeasurableSet.univ.prod hu) hw,
    ← lintegral_indicator (MeasurableSet.univ.prod hu), ← lintegral_indicator hu, Measure.snd,
    lintegral_map ((Kernel.measurable_coe κ hw).indicator hu) measurable_snd]
  refine lintegral_congr fun ⟨_, y⟩ ↦ ?_
  by_cases hy : y ∈ u <;> simp [hy]

/-! ### Classical Gaussian mean estimation -/

/-- Product Gaussian sample law `\mathcal{N}(\theta, 1)^{\otimes n}` on `Fin n → ℝ`. -/
noncomputable def gaussianSampleLaw (n : ℕ) (θ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal θ 1

theorem gaussianSampleLaw_def (n : ℕ) (θ : ℝ) :
    gaussianSampleLaw n θ = Measure.pi fun _ : Fin n ↦ gaussianReal θ 1 := by rfl

/-- `gaussianSampleLaw n θ` is a Borel probability measure on `Fin n → ℝ`. -/
instance instIsProbabilityMeasureGaussianSampleLaw (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (gaussianSampleLaw n θ) := by
  rw [gaussianSampleLaw_def]; infer_instance

/-- Exact KL divergence `\mathrm{KL}(\mathcal{N}(\theta_1, 1)^{\otimes n} \Vert
\mathcal{N}(\theta_2, 1)^{\otimes n}) = n (\theta_1 - \theta_2)^2 / 2`. -/
theorem klDiv_gaussianSampleLaw (n : ℕ) (θ₁ θ₂ : ℝ) :
    klDiv (gaussianSampleLaw n θ₁) (gaussianSampleLaw n θ₂) =
      ENNReal.ofReal ((n : ℝ) * (θ₁ - θ₂) ^ 2 / 2) := by
  rw [gaussianSampleLaw_def, gaussianSampleLaw_def,
    InformationTheory.klDiv_pi_gaussianReal (fun _ ↦ θ₁) (fun _ ↦ θ₂)
      (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
  congr 1
  simp only [NNReal.coe_one, div_self one_ne_zero, Real.log_one, zero_add, div_one,
    add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Randomized Markov-kernel mean estimator mapping `Fin n → ℝ` to a law on `ℝ`. -/
abbrev MeanEstimator (n : ℕ) : Type := {κ : Kernel (Fin n → ℝ) ℝ // IsMarkovKernel κ}

/-- Deterministic measurable mean estimator mapping `Fin n → ℝ` to `ℝ`. -/
abbrev DetMeanEstimator (n : ℕ) : Type := {f : (Fin n → ℝ) → ℝ // Measurable f}

/-- Joint outcome law of `(X_{1:n}, \hat{\theta})` under `θ` and `est : MeanEstimator n`. -/
noncomputable def meanEstOutcomeLaw (n : ℕ) (θ : ℝ) (est : MeanEstimator n) :
    Measure ((Fin n → ℝ) × ℝ) := gaussianSampleLaw n θ ⊗ₘ est.1

theorem meanEstOutcomeLaw_def (n : ℕ) (θ : ℝ) (est : MeanEstimator n) :
    meanEstOutcomeLaw n θ est = gaussianSampleLaw n θ ⊗ₘ est.1 := by rfl

/-- `meanEstOutcomeLaw n θ est` is a probability measure on `(Fin n → ℝ) × ℝ`. -/
instance instIsProbabilityMeasureMeanEstOutcomeLaw (n : ℕ) (θ : ℝ) (est : MeanEstimator n) :
    IsProbabilityMeasure (meanEstOutcomeLaw n θ est) := by
  have := est.2; rw [meanEstOutcomeLaw_def]; infer_instance

/-- Joint outcome law of `(X_{1:n}, f(X_{1:n}))` under `θ` and `f : DetMeanEstimator n`. -/
noncomputable def detMeanEstOutcomeLaw (n : ℕ) (θ : ℝ) (f : DetMeanEstimator n) :
    Measure ((Fin n → ℝ) × ℝ) := (gaussianSampleLaw n θ).map (fun x ↦ (x, f.1 x))

theorem detMeanEstOutcomeLaw_def (n : ℕ) (θ : ℝ) (f : DetMeanEstimator n) :
    detMeanEstOutcomeLaw n θ f = (gaussianSampleLaw n θ).map (fun x ↦ (x, f.1 x)) := by rfl

/-- `detMeanEstOutcomeLaw n θ f` is a probability measure on `(Fin n → ℝ) × ℝ`. -/
instance instIsProbabilityMeasureDetMeanEstOutcomeLaw (n : ℕ) (θ : ℝ) (f : DetMeanEstimator n) :
    IsProbabilityMeasure (detMeanEstOutcomeLaw n θ f) where
  measure_univ := by
    have hmeas : Measurable (fun x : Fin n → ℝ ↦ (x, f.1 x)) := measurable_id.prodMk f.2
    rw [detMeanEstOutcomeLaw_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
      measure_univ]

/-- Every deterministic measurable estimator `f` induces the same outcome law as its deterministic
Markov kernel `Kernel.deterministic f.1 f.2`. -/
theorem detMeanEstOutcomeLaw_eq_meanEstOutcomeLaw (n : ℕ) (θ : ℝ) (f : DetMeanEstimator n) :
    detMeanEstOutcomeLaw n θ f =
      meanEstOutcomeLaw n θ ⟨Kernel.deterministic f.1 f.2, inferInstance⟩ := by
  rw [detMeanEstOutcomeLaw_def, meanEstOutcomeLaw_def]
  exact (Measure.compProd_deterministic f.2).symm

/-- Squared-error loss `L(\theta, (x_{1:n}, \hat{\theta})) = (\hat{\theta} - \theta)^2`. -/
noncomputable def meanEstSqLoss {n : ℕ} (θ : ℝ) (y : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((y.2 - θ) ^ 2)

theorem meanEstSqLoss_def {n : ℕ} (θ : ℝ) (y : (Fin n → ℝ) × ℝ) :
    meanEstSqLoss θ y = ENNReal.ofReal ((y.2 - θ) ^ 2) := by rfl

/-- Measurability of `meanEstSqLoss θ` for every `θ : ℝ`. -/
theorem measurable_meanEstSqLoss {n : ℕ} (θ : ℝ) : Measurable (meanEstSqLoss (n := n) θ) := by
  rw [funext (meanEstSqLoss_def θ)]; fun_prop

/-- Symmetric two-point squared-error separation `2 u^2 \le (\hat{\theta} - u)^2 +
(\hat{\theta} + u)^2`. -/
theorem two_mul_sq_le_meanEstSqLoss_add_neg {n : ℕ} (u : ℝ) (y : (Fin n → ℝ) × ℝ) :
    ENNReal.ofReal (2 * u ^ 2) ≤ meanEstSqLoss u y + meanEstSqLoss (-u) y := by
  rw [meanEstSqLoss_def, meanEstSqLoss_def, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg y.2])

/-- Exact KL divergence `n (\theta_1 - \theta_2)^2 / 2` between outcome laws under `θ₁` and `θ₂`. -/
theorem klDiv_meanEstOutcomeLaw (n : ℕ) (θ₁ θ₂ : ℝ) (est : MeanEstimator n) :
    klDiv (meanEstOutcomeLaw n θ₁ est) (meanEstOutcomeLaw n θ₂ est) =
      ENNReal.ofReal ((n : ℝ) * (θ₁ - θ₂) ^ 2 / 2) := by
  have := est.2
  rw [meanEstOutcomeLaw_def, meanEstOutcomeLaw_def, klDiv_compProd_left, klDiv_gaussianSampleLaw]

/-- Exact KL divergence `2 n u^2` between outcome laws under symmetric means `+u` and `-u`. -/
theorem klDiv_meanEstOutcomeLaw_neg (n : ℕ) (u : ℝ) (est : MeanEstimator n) :
    klDiv (meanEstOutcomeLaw n u est) (meanEstOutcomeLaw n (-u) est) =
      ENNReal.ofReal (2 * (n : ℝ) * u ^ 2) := by
  rw [klDiv_meanEstOutcomeLaw]; congr 1; ring

/-- Classical Gaussian mean-estimation minimax quantile lower bound over randomized Markov-kernel
estimators: for `0 < n` and `\delta \in (0, 1 / 2)`, both `\mathfrak{M}_{-}(\delta)` and
`\mathfrak{M}(\delta)` are at least `(1 / (2 n)) \log(1 / (4 \delta (1 - \delta)))`. -/
theorem gaussian_mean_estimation_minimax_quantile {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal ((1 / (2 * (n : ℝ))) * lecamLogBound δ) ≤
        lowerMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ ∧
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) * lecamLogBound δ) ≤
        strictMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΛ : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  set C : ℝ := (1 / (2 * (n : ℝ))) * lecamLogBound δ
  have hC_pos : 0 < C := by positivity
  have hlower : ENNReal.ofReal C ≤
      lowerMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ := by
    have hstep : ∀ η ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - η) ^ 2 * C) ≤
          lowerMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ := by
      intro η hη
      set u : ℝ := (1 - η) * √C
      have hu_sq : u ^ 2 = (1 - η) ^ 2 * C := by rw [mul_pow, Real.sq_sqrt hC_pos.le]
      have hsep := two_mul_sq_le_meanEstSqLoss_add_neg (n := n) u
      have h1η_sq : (1 - η) ^ 2 < 1 := by nlinarith [hη.1, hη.2]
      have hkl_eq : 2 * (n : ℝ) * u ^ 2 = (1 - η) ^ 2 * lecamLogBound δ := by
        rw [hu_sq]; dsimp only [C]; field_simp [hn'.ne']
      have hkl : (⨆ est : MeanEstimator n,
          klDiv (meanEstOutcomeLaw n u est) (meanEstOutcomeLaw n (-u) est)) <
          ENNReal.ofReal (lecamLogBound δ) := by
        refine lt_of_le_of_lt (iSup_le fun est ↦ ?_)
          ((ENNReal.ofReal_lt_ofReal_iff hΛ).mpr (mul_lt_of_lt_one_left hΛ h1η_sq))
        rw [klDiv_meanEstOutcomeLaw_neg, hkl_eq]
      rw [← hu_sq]
      exact (hp_interactive_lecam_kl (meanEstOutcomeLaw n) measurable_meanEstSqLoss hδ hsep hkl).1
    have hcont : Continuous (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) ^ 2 * C)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) ^ 2 * C)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal C)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη using hstep η hη
  exact ⟨hlower, hlower.trans
    (lowerMinimaxQuantile_le_strictMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ)⟩

/-- Restricting from `MeanEstimator n` to `DetMeanEstimator n` cannot decrease
`lowerMinimaxQuantile`. -/
theorem lowerMinimaxQuantile_meanEstOutcomeLaw_le_det (n : ℕ) (δ : ℝ) :
    lowerMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ ≤
      lowerMinimaxQuantile (detMeanEstOutcomeLaw n) meanEstSqLoss δ := by
  rw [lowerMinimaxQuantile_def, lowerMinimaxQuantile_def]
  refine sInf_le_sInf fun r hr ↦ ?_
  simp only [mem_ofPred_eq] at hr ⊢
  refine (le_iInf fun f ↦ (iInf_le _ ⟨Kernel.deterministic f.1 f.2, inferInstance⟩).trans ?_).trans
    hr
  refine iSup_mono fun θ ↦ ?_; rw [detMeanEstOutcomeLaw_eq_meanEstOutcomeLaw]

/-- Restricting from `MeanEstimator n` to `DetMeanEstimator n` cannot decrease
`strictMinimaxQuantile`. -/
theorem strictMinimaxQuantile_meanEstOutcomeLaw_le_det (n : ℕ) (δ : ℝ) :
    strictMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ ≤
      strictMinimaxQuantile (detMeanEstOutcomeLaw n) meanEstSqLoss δ := by
  rw [strictMinimaxQuantile_def, strictMinimaxQuantile_def]
  refine le_iInf fun f ↦ (iInf_le _ ⟨Kernel.deterministic f.1 f.2, inferInstance⟩).trans ?_
  refine iSup_mono fun θ ↦ ?_; rw [detMeanEstOutcomeLaw_eq_meanEstOutcomeLaw]

/-- Classical Gaussian mean-estimation minimax quantile lower bound over deterministic measurable
estimators `DetMeanEstimator n`. -/
theorem det_gaussian_mean_estimation_minimax_quantile {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal ((1 / (2 * (n : ℝ))) * lecamLogBound δ) ≤
        lowerMinimaxQuantile (detMeanEstOutcomeLaw n) meanEstSqLoss δ ∧
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) * lecamLogBound δ) ≤
        strictMinimaxQuantile (detMeanEstOutcomeLaw n) meanEstSqLoss δ := by
  obtain ⟨hl, hs⟩ := gaussian_mean_estimation_minimax_quantile hn hδ
  exact ⟨hl.trans (lowerMinimaxQuantile_meanEstOutcomeLaw_le_det n δ),
    hs.trans (strictMinimaxQuantile_meanEstOutcomeLaw_le_det n δ)⟩

/-- Empirical sample mean `\bar{X}_n = (\sum_{i=1}^n X_i) / n` of `x : Fin n → ℝ`. -/
noncomputable def sampleMean (n : ℕ) (x : Fin n → ℝ) : ℝ := (∑ i : Fin n, x i) / (n : ℝ)

theorem sampleMean_def (n : ℕ) (x : Fin n → ℝ) :
    sampleMean n x = (∑ i : Fin n, x i) / (n : ℝ) := by rfl

/-- Measurability of the empirical sample mean `sampleMean n`. -/
theorem measurable_sampleMean (n : ℕ) : Measurable (sampleMean n) := by
  rw [funext (sampleMean_def n)]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const (n : ℝ)

/-- Canonical deterministic sample-mean estimator in `DetMeanEstimator n`. -/
noncomputable def sampleMeanDetEstimator (n : ℕ) : DetMeanEstimator n :=
  ⟨sampleMean n, measurable_sampleMean n⟩

/-- Canonical sample-mean estimator viewed as a Markov-kernel estimator in `MeanEstimator n`. -/
noncomputable def sampleMeanEstimator (n : ℕ) : MeanEstimator n :=
  ⟨Kernel.deterministic (sampleMean n) (measurable_sampleMean n), inferInstance⟩

/-- Exact mean squared error `v / n` of `sampleMean n` under `\mathcal{N}(\theta, v)^{\otimes n}`
when `0 < n`. -/
theorem lintegral_sampleMean_sq_pi_gaussianReal {n : ℕ} (hn : 0 < n) (θ : ℝ) (v : ℝ≥0) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((sampleMean n x - θ) ^ 2)
        ∂Measure.pi fun _ : Fin n ↦ gaussianReal θ v) =
      ENNReal.ofReal ((v : ℝ) / (n : ℝ)) := by
  set μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal θ v
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmem_coord : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ ↦ x i) 2 μ := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal θ v) i)
  have hint_coord : ∀ i : Fin n, ∫ x, x i ∂μ = θ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal θ v) i
    rw [← integral_id_gaussianReal (μ := θ) (v := v), ← hmp.map_eq]
    exact (integral_map hmp.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)).symm
  set S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, x i
  have hS_sum : (∑ i ∈ (Finset.univ : Finset (Fin n)), fun x : Fin n → ℝ ↦ x i) = S := by
    ext x; simp [S]
  have hmem_S : MemLp S 2 μ := by
    rw [← hS_sum]; exact memLp_finsetSum' Finset.univ fun i _ ↦ hmem_coord i
  have hint_S : ∫ x, S x ∂μ = (n : ℝ) * θ := by
    dsimp only [S]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem_coord i).integrable one_le_two]
    simp [hint_coord]
  have hvar_S : Var[S; μ] = (n : ℝ) * (v : ℝ) := by
    have hv := variance_sum_pi (μ := fun _ : Fin n ↦ gaussianReal θ v) (X := fun _ ↦ id)
      (fun _ ↦ memLp_id_gaussianReal 2)
    have hfun : (∑ i : Fin n, fun ω : Fin n → ℝ ↦ id (ω i)) = S := by ext ω; simp [S]
    rw [hfun] at hv; simpa [variance_id_gaussianReal] using hv
  have hsm_eq : sampleMean n = fun x ↦ (n : ℝ)⁻¹ * S x := by
    ext x; rw [sampleMean_def, div_eq_inv_mul]
  have hmem_sm : MemLp (sampleMean n) 2 μ := by rw [hsm_eq]; exact hmem_S.const_mul (n : ℝ)⁻¹
  have hint_sm : μ[sampleMean n] = θ := by
    rw [hsm_eq, integral_const_mul, hint_S, inv_mul_cancel_left₀ hn']
  have hvar_sm : Var[sampleMean n; μ] = (v : ℝ) / (n : ℝ) := by
    rw [hsm_eq, variance_const_mul, hvar_S]; field_simp [hn']
  calc
    ∫⁻ x, ENNReal.ofReal ((sampleMean n x - θ) ^ 2) ∂μ
      = ∫⁻ x, ENNReal.ofReal ((sampleMean n x - μ[sampleMean n]) ^ 2) ∂μ := by rw [hint_sm]
    _ = evariance (sampleMean n) μ := (evariance_eq_lintegral_ofReal (sampleMean n) μ).symm
    _ = ENNReal.ofReal (Var[sampleMean n; μ]) := hmem_sm.ofReal_variance_eq.symm
    _ = ENNReal.ofReal ((v : ℝ) / (n : ℝ)) := by rw [hvar_sm]

/-- For `0 < n` and every `θ : ℝ`, `sampleMeanEstimator n` has expected squared error `1 / n`. -/
theorem expectedLoss_sampleMeanEstimator {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    expectedLoss (meanEstOutcomeLaw n) meanEstSqLoss θ (sampleMeanEstimator n) =
      ENNReal.ofReal (1 / (n : ℝ)) := by
  have heq : meanEstOutcomeLaw n θ (sampleMeanEstimator n) =
      detMeanEstOutcomeLaw n θ (sampleMeanDetEstimator n) :=
    (detMeanEstOutcomeLaw_eq_meanEstOutcomeLaw n θ (sampleMeanDetEstimator n)).symm
  have hgraph : Measurable (fun x : Fin n → ℝ ↦ (x, (sampleMeanDetEstimator n).1 x)) :=
    measurable_id.prodMk (sampleMeanDetEstimator n).2
  rw [expectedLoss_def, heq, detMeanEstOutcomeLaw_def,
    lintegral_map (measurable_meanEstSqLoss θ) hgraph, gaussianSampleLaw_def]
  simpa [meanEstSqLoss_def, sampleMeanDetEstimator] using
    lintegral_sampleMean_sq_pi_gaussianReal hn θ 1

/-- Upper bound `minimaxRisk (meanEstOutcomeLaw n) meanEstSqLoss ≤ 1 / n` for `0 < n`. -/
theorem minimaxRisk_meanEstOutcomeLaw_le {n : ℕ} (hn : 0 < n) :
    minimaxRisk (meanEstOutcomeLaw n) meanEstSqLoss ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  refine (minimaxRisk_le_iSup (meanEstOutcomeLaw n) meanEstSqLoss (sampleMeanEstimator n)).trans ?_
  refine iSup_le fun θ ↦ ?_; rw [expectedLoss_sampleMeanEstimator hn θ]

/-- Intended-domain non-vacuity and finiteness for classical Gaussian mean estimation: for `0 < n`
and `\delta \in (0, 1 / 2)`, `0 < \mathfrak{M}_{-}(\delta)` and `\mathfrak{M}(\delta) < \top`. -/
theorem gaussian_mean_estimation_nonvacuous {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < lowerMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ ∧
      strictMinimaxQuantile (meanEstOutcomeLaw n) meanEstSqLoss δ < ⊤ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΛ : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  have hpos : 0 < ENNReal.ofReal ((1 / (2 * (n : ℝ))) * lecamLogBound δ) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨hpos.trans_le (gaussian_mean_estimation_minimax_quantile hn hδ).1, ?_⟩
  have hqe := (quantile_to_expectation (meanEstOutcomeLaw n) measurable_meanEstSqLoss δ).trans
    (minimaxRisk_meanEstOutcomeLaw_le hn)
  exact lt_top_of_ofReal_mul_le_ofReal hδ.1 hqe

/-! ### Coordinatewise Gaussian MI-private mean estimation -/

/-- Estimation procedure under coordinatewise Gaussian privatization for sample size `n`, pairing a
coordinatewise noise variance `σSq : ℝ≥0` with a post-processing Markov kernel `est`. -/
structure GMeanEstRule (n : ℕ) where
  /-- Coordinatewise additive Gaussian noise variance `\sigma^2`. -/
  σSq : ℝ≥0
  /-- Post-processing randomized estimator `\mathrm{ALG}(\widetilde{Y}_{1:n})`. -/
  est : Kernel (Fin n → ℝ) ℝ
  /-- Markov-kernel witness for `est`. -/
  isMarkov : IsMarkovKernel est

attribute [local instance] GMeanEstRule.isMarkov

/-- `GMeanEstRule n` is inhabited for every sample size `n`. -/
instance instNonemptyGMeanEstRule (n : ℕ) : Nonempty (GMeanEstRule n) :=
  ⟨⟨1, (sampleMeanEstimator n).1, (sampleMeanEstimator n).2⟩⟩

/-- Joint law of `(S, Y) = (X_{1:n}, (\widetilde{Y}_{1:n}, \hat{\theta}))` under `θ : ℝ` and
`rule : GMeanEstRule n`. -/
noncomputable def gmiMeanEstJointSY (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    Measure ((Fin n → ℝ) × ((Fin n → ℝ) × ℝ)) :=
  (((gaussianSampleLaw n θ ⊗ₘ coordGaussianKernel n rule.σSq) ⊗ₘ
      rule.est.prodMkLeft (Fin n → ℝ)).map fun p ↦ (p.1.1, (p.1.2, p.2)))

theorem gmiMeanEstJointSY_def (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    gmiMeanEstJointSY n θ rule =
      (((gaussianSampleLaw n θ ⊗ₘ coordGaussianKernel n rule.σSq) ⊗ₘ
          rule.est.prodMkLeft (Fin n → ℝ)).map fun p ↦ (p.1.1, (p.1.2, p.2))) := by rfl

/-- `gmiMeanEstJointSY n θ rule` is a probability measure for every `n`, `θ`, and `rule`. -/
instance instIsProbabilityMeasureGmiMeanEstJointSY (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    IsProbabilityMeasure (gmiMeanEstJointSY n θ rule) where
  measure_univ := by
    have hmeas : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ (p.1.1, (p.1.2, p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    rw [gmiMeanEstJointSY_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
      measure_univ]

/-- Sensitive first marginal `(gmiMeanEstJointSY n θ rule).fst = gaussianSampleLaw n θ`. -/
@[simp]
theorem fst_gmiMeanEstJointSY (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    (gmiMeanEstJointSY n θ rule).fst = gaussianSampleLaw n θ := by
  have hmeas : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ (p.1.1, (p.1.2, p.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [gmiMeanEstJointSY_def, Measure.fst, Measure.map_map measurable_fst hmeas]
  have hcomp : (Prod.fst ∘ fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ (p.1.1, (p.1.2, p.2))) =
      Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
  change (((gaussianSampleLaw n θ ⊗ₘ coordGaussianKernel n rule.σSq) ⊗ₘ
      rule.est.prodMkLeft (Fin n → ℝ)).fst).fst = gaussianSampleLaw n θ
  rw [Measure.fst_compProd, Measure.fst_compProd]

/-- Released marginal `(gmiMeanEstJointSY n θ rule).snd = \mathcal{N}(\theta, 1 + \sigma^2)^{\otimes
n} \otimes_{\mathrm{m}} \mathrm{est}`. -/
@[simp]
theorem snd_gmiMeanEstJointSY (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    (gmiMeanEstJointSY n θ rule).snd =
      (Measure.pi fun _ : Fin n ↦ gaussianReal θ (1 + rule.σSq)) ⊗ₘ rule.est := by
  rw [gmiMeanEstJointSY_def, snd_map_compProd_prodMkLeft, Measure.snd_compProd,
    gaussianSampleLaw_def, coordGaussianKernel_comp_pi_gaussianReal]

/-- Post-processing invariance `I(X_{1:n}; \widetilde{Y}_{1:n}, \hat{\theta}) =
I(X_{1:n}; \widetilde{Y}_{1:n})`. -/
theorem mutualInfo_gmiMeanEstJointSY_eq_coord (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    InformationTheory.mutualInfo (gmiMeanEstJointSY n θ rule) =
      InformationTheory.mutualInfo (gaussianSampleLaw n θ ⊗ₘ coordGaussianKernel n rule.σSq) := by
  rw [gmiMeanEstJointSY_def]; exact mutualInfo_compProd_prodMkLeft_eq _ rule.est

/-- Exact mutual information `I(S; Y) = n • scalarGaussianChannelMI rule.σSq`. -/
theorem mutualInfo_gmiMeanEstJointSY (n : ℕ) (θ : ℝ) (rule : GMeanEstRule n) :
    InformationTheory.mutualInfo (gmiMeanEstJointSY n θ rule) =
      n • scalarGaussianChannelMI rule.σSq := by
  rw [mutualInfo_gmiMeanEstJointSY_eq_coord, gaussianSampleLaw_def,
    mutualInfo_pi_coordGaussianKernel (fun _ : Fin n ↦ θ) rule.σSq]

/-- Canonical `ε`-MI-private sample-mean rule operating at variance
`Real.toNNReal (gaussianNoiseFloor ε n)`. -/
noncomputable def gmiSampleMeanRule (n : ℕ) (ε : ℝ) : GMeanEstRule n where
  σSq := Real.toNNReal (gaussianNoiseFloor ε n)
  est := (sampleMeanEstimator n).1
  isMarkov := (sampleMeanEstimator n).2

/-- `gmiSampleMeanRule n ε` satisfies `IsMIPrivateRule (gmiMeanEstJointSY n) ε` for `0 < n` and
`0 < ε`. -/
theorem isMIPrivateRule_gmiSampleMeanRule {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    IsMIPrivateRule (gmiMeanEstJointSY n) ε (gmiSampleMeanRule n ε) := by
  rw [isMIPrivateRule_iff]; intro θ; rw [mutualInfo_gmiMeanEstJointSY]
  exact (nsmul_scalarGaussianChannelMI_noiseFloor_eq hn hε).le

/-- Nonemptiness of `MIPrivateClass (gmiMeanEstJointSY n) ε` for `0 < n` and `0 < ε`. -/
theorem nonempty_miPrivateClass_gmiMeanEst {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    Nonempty (MIPrivateClass (gmiMeanEstJointSY n) ε) :=
  ⟨⟨gmiSampleMeanRule n ε, isMIPrivateRule_gmiSampleMeanRule hn hε⟩⟩

/-- Privacy-induced variance floor `gaussianNoiseFloor ε n ≤ rule.σSq` for `0 < n` and `0 < ε`. -/
theorem hasGaussianNoiseFloor_gmiMeanEst {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    HasGaussianNoiseFloor (gmiMeanEstJointSY n) GMeanEstRule.σSq ε (gaussianNoiseFloor ε n) := by
  rw [hasGaussianNoiseFloor_def]; intro alg
  have hmi := isMIPrivateRule_iff.mp alg.2 0
  rw [mutualInfo_gmiMeanEstJointSY] at hmi
  exact (le_gaussianNoiseFloor_of_nsmul_scalarGaussianChannelMI_le hn hε hmi).2

/-- Exact KL divergence `2 n u^2 / (1 + \sigma^2)` between released output laws under `+u` and
`-u`. -/
theorem klDiv_snd_gmiMeanEstJointSY_neg (n : ℕ) (u : ℝ) (rule : GMeanEstRule n) :
    klDiv (gmiMeanEstJointSY n u rule).snd (gmiMeanEstJointSY n (-u) rule).snd =
      ENNReal.ofReal (2 * (n : ℝ) * u ^ 2 / (1 + (rule.σSq : ℝ))) := by
  have hv : (1 + rule.σSq : ℝ≥0) ≠ 0 := by positivity
  have hv_real : ((1 + rule.σSq : ℝ≥0) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [snd_gmiMeanEstJointSY, snd_gmiMeanEstJointSY, klDiv_compProd_left,
    InformationTheory.klDiv_pi_gaussianReal (fun _ ↦ u) (fun _ ↦ -u) (fun _ ↦ hv) (fun _ ↦ hv)]
  congr 1
  have hsum : (∑ _ : Fin n,
      (Real.log (((1 + rule.σSq : ℝ≥0) : ℝ) / (1 + rule.σSq : ℝ≥0)) +
        (((1 + rule.σSq : ℝ≥0) : ℝ) + (u - -u) ^ 2) / (1 + rule.σSq : ℝ≥0) - 1)) =
      (n : ℝ) * (4 * u ^ 2 / (1 + (rule.σSq : ℝ))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
    rw [div_self hv_real, Real.log_one, zero_add]; push_cast; field_simp [hv_real]; ring
  rw [hsum]; ring

/-- Two-point Gaussian hardness for coordinatewise Gaussian MI-private mean estimation with KL
scale `a = 2 n` and separation `φ(u) = u^2`. -/
theorem hasGaussianTwoPointHardness_gmiMeanEst {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    HasGaussianTwoPointHardness (gmiMeanEstJointSY n) meanEstSqLoss GMeanEstRule.σSq ε
      (2 * (n : ℝ)) (fun u ↦ u ^ 2) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hasGaussianTwoPointHardness_def]
  refine ⟨by positivity, fun u _ ↦ sq_nonneg u,
    fun u₁ hu₁ _ _ h₁₂ ↦ pow_le_pow_left₀ hu₁ h₁₂ 2,
    fun _ _ ↦ (continuous_pow 2).continuousWithinAt, fun u _ ↦ ⟨u, -u, ?_, ?_⟩⟩
  · exact two_mul_sq_le_meanEstSqLoss_add_neg u
  · intro alg; rw [privateOutputLaw_def, privateOutputLaw_def, klDiv_snd_gmiMeanEstJointSY_neg]

/-- Minimax quantile lower bound for Gaussian mean estimation under coordinatewise Gaussian MI
privacy: for `0 < n`, `0 < ε`, and `\delta \in (0, 1 / 2)`, both
`\mathfrak{M}^{\mathrm{GMI}}_{-}(\delta; \varepsilon)` and
`\mathfrak{M}^{\mathrm{GMI}}(\delta; \varepsilon)` are at least
`((1 + \sigma_{\min}^2(\varepsilon, n)) / (2 n)) \log(1 / (4 \delta (1 - \delta)))`. -/
theorem private_gaussian_mean_estimation_minimax_quantile {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (((1 + gaussianNoiseFloor ε n) / (2 * (n : ℝ))) * lecamLogBound δ) ≤
        privateLowerMinimaxQuantile (gmiMeanEstJointSY n) meanEstSqLoss δ ε ∧
      ENNReal.ofReal (((1 + gaussianNoiseFloor ε n) / (2 * (n : ℝ))) * lecamLogBound δ) ≤
        privateStrictMinimaxQuantile (gmiMeanEstJointSY n) meanEstSqLoss δ ε := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfloor_pos : 0 < gaussianNoiseFloor ε n := gaussianNoiseFloor_pos hε hn
  have hΛ_pos : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  have h := gaussian_private_minimax_quantile (gmiMeanEstJointSY n) measurable_meanEstSqLoss
    (hasGaussianNoiseFloor_gmiMeanEst hn hε) (hasGaussianTwoPointHardness_gmiMeanEst hn ε) hδ
  rwa [Real.sq_sqrt (by positivity)] at h

/-! ### Privacy-budget comparison, vanishing-privacy limit, and private non-vacuity -/

/-- Antitonicity of the MI-private mean-estimation lower bound in `ε ∈ (0, ∞)` for `0 < n` and
`\delta \in (0, 1 / 2)`. -/
theorem antitoneOn_private_mean_lower_bound {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    AntitoneOn
      (fun ε : ℝ ↦ ((1 + gaussianNoiseFloor ε n) / (2 * (n : ℝ))) * lecamLogBound δ) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h₁₂
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfloor := antitoneOn_gaussianNoiseFloor hn hε₁ hε₂ h₁₂
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) (lecamLogBound_pos hδ).le

/-- Strict variance-inflation gap between the MI-private and classical mean-estimation lower bounds
for `0 < n`, `0 < ε`, and `\delta \in (0, 1 / 2)`. -/
theorem nonprivate_lt_private_mean_lower_bound {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    (1 / (2 * (n : ℝ))) * lecamLogBound δ <
      ((1 + gaussianNoiseFloor ε n) / (2 * (n : ℝ))) * lecamLogBound δ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfloor : 0 < gaussianNoiseFloor ε n := gaussianNoiseFloor_pos hε hn
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (by linarith) (by positivity)) (lecamLogBound_pos hδ)

/-- Infinite-budget limit `ε → ∞` recovering the classical non-private lower bound
`(1 / (2 n)) * lecamLogBound δ`. -/
theorem tendsto_private_mean_lower_bound_atTop {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ((1 + gaussianNoiseFloor ε n) / (2 * (n : ℝ))) * lecamLogBound δ)
      atTop (𝓝 ((1 / (2 * (n : ℝ))) * lecamLogBound δ)) := by
  simpa using
    (((tendsto_gaussianNoiseFloor_atTop hn).const_add 1).div_const (2 * (n : ℝ))).mul_const
      (lecamLogBound δ)

/-- Expected squared error `(1 + gaussianNoiseFloor ε n) / n` of `gmiSampleMeanRule n ε`. -/
theorem expectedLoss_gmiSampleMeanRule {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) (θ : ℝ) :
    expectedLoss (privateOutputLaw (gmiMeanEstJointSY n) (ε := ε)) meanEstSqLoss θ
        ⟨gmiSampleMeanRule n ε, isMIPrivateRule_gmiSampleMeanRule hn hε⟩ =
      ENNReal.ofReal ((1 + gaussianNoiseFloor ε n) / (n : ℝ)) := by
  have hfloor_pos : 0 < gaussianNoiseFloor ε n := gaussianNoiseFloor_pos hε hn
  set v₀ : ℝ≥0 := Real.toNNReal (gaussianNoiseFloor ε n)
  have hgraph : Measurable (fun a : Fin n → ℝ ↦ (a, sampleMean n a)) :=
    measurable_id.prodMk (measurable_sampleMean n)
  rw [expectedLoss_def, privateOutputLaw_def, snd_gmiMeanEstJointSY]
  change ∫⁻ y, meanEstSqLoss θ y ∂
      ((Measure.pi fun _ : Fin n ↦ gaussianReal θ (1 + v₀)) ⊗ₘ
        Kernel.deterministic (sampleMean n) (measurable_sampleMean n)) =
    ENNReal.ofReal ((1 + gaussianNoiseFloor ε n) / (n : ℝ))
  rw [Measure.compProd_deterministic (measurable_sampleMean n),
    lintegral_map (measurable_meanEstSqLoss θ) hgraph]
  have hint := lintegral_sampleMean_sq_pi_gaussianReal hn θ (1 + v₀)
  have hcoe : ((1 + v₀ : ℝ≥0) : ℝ) = 1 + gaussianNoiseFloor ε n := by
    rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hfloor_pos.le]
  rw [hcoe] at hint
  simpa [meanEstSqLoss_def] using hint

/-- Upper bound `privateMinimaxRisk ≤ (1 + gaussianNoiseFloor ε n) / n` for `0 < n` and `0 < ε`. -/
theorem privateMinimaxRisk_gmiMeanEst_le {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    privateMinimaxRisk (gmiMeanEstJointSY n) meanEstSqLoss ε ≤
      ENNReal.ofReal ((1 + gaussianNoiseFloor ε n) / (n : ℝ)) := by
  rw [privateMinimaxRisk_def]
  refine (minimaxRisk_le_iSup (privateOutputLaw (gmiMeanEstJointSY n) (ε := ε)) meanEstSqLoss
    ⟨gmiSampleMeanRule n ε, isMIPrivateRule_gmiSampleMeanRule hn hε⟩).trans ?_
  refine iSup_le fun θ ↦ ?_; rw [expectedLoss_gmiSampleMeanRule hn hε θ]

/-- Intended-domain non-vacuity and finiteness for coordinatewise Gaussian MI-private mean
estimation: for `0 < n`, `0 < ε`, and `\delta \in (0, 1 / 2)`,
`0 < \mathfrak{M}^{\mathrm{GMI}}_{-}(\delta; \varepsilon)` and
`\mathfrak{M}^{\mathrm{GMI}}(\delta; \varepsilon) < \top`. -/
theorem private_gaussian_mean_estimation_nonvacuous {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < privateLowerMinimaxQuantile (gmiMeanEstJointSY n) meanEstSqLoss δ ε ∧
      privateStrictMinimaxQuantile (gmiMeanEstJointSY n) meanEstSqLoss δ ε < ⊤ := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfloor : 0 < gaussianNoiseFloor ε n := gaussianNoiseFloor_pos hε hn
  have hΛ : 0 < lecamLogBound δ := lecamLogBound_pos hδ
  have hpos :
      0 < ENNReal.ofReal (((1 + gaussianNoiseFloor ε n) / (2 * (n : ℝ))) * lecamLogBound δ) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨hpos.trans_le (private_gaussian_mean_estimation_minimax_quantile hn hε hδ).1, ?_⟩
  have hqe :=
    (private_quantile_to_expectation (gmiMeanEstJointSY n) measurable_meanEstSqLoss δ ε).trans
      (privateMinimaxRisk_gmiMeanEst_le hn hε)
  exact lt_top_of_ofReal_mul_le_ofReal hδ.1 hqe

end Papers.arxiv_2606_23096
