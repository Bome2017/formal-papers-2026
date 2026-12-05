module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04199.GaussianBasicCases

import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bayesian Adversarial Privacy: Gaussian Benchmark Cases 5–6 and One-Bit Symmetry

Formalizes Supplementary Material Sections S6–S7 (Cases 5–6: noisy median release with Monte
Carlo histogram estimator, and one-bit release with exact mean-thresholding equivalence,
endpoint/special-threshold recovery, Bob's 1D Gaussian expectations, Eve's truncated-normal
mean-adversary formulas, and Eve's max-adversary Monte Carlo estimator) and the Section 5
$\tau \leftrightarrow 1 - \tau$ symmetry at $c_B = c_E = 0$ of `arXiv:2603.04199v2`
(`supp_body.tex:649-956`, `sections/gaussian_example_v5.tex:1-246`), under standard Lean axioms.

## Main declarations

- Section S6 (Case 5: Noisy median & histogram MC estimator): `gaussNoisyMedKernel`,
  `gaussMedAsympVar`, `gaussMedGridVar`, `gaussHistBin`, `gaussHistProbHat`, `gaussMcHistRisk`,
  `gaussNoisyMedKernel_one_eq_mean`, `gaussNoisyMedKernel_two_eq_mean`,
  `gaussNoisyMedKernel_three_ne_mean`, `gaussNoisyMedKernel_comp_shift`,
  `gaussNoisyMed_{bob,eveMean,eveMax}BayesRiskReal_mono`.
- Section S7 (Case 6: One-bit release): `gaussFullBobSuccessProb`, `gaussOneBitKernel`,
  `gaussOneBitThreshold`, `lt_gaussFullBobSuccessProb_iff`, `gaussOneBitKernel_eq_threshold`,
  `gaussOneBit_of_nonpos_eq_null`, `gaussOneBit_of_one_le_eq_null`,
  `gaussOneBit_half_dominates_full_{mean,max}`, `gaussOneBitFullDisclosureTau`,
  `gaussOneBitThreshold_fullDisclosure`, `gaussOneBit_fullDisclosure_eveMeanBayesRiskReal`,
  `gaussOneBit_comp_dataKernel_real_{true,false}`, `gaussOneBit_marginal_real_{true,false}`,
  `gaussOneBit_joint_bob_real_{true,false}`, `gaussOneBit_bobPosterior_eq_div`,
  `gaussOneBit_bobBayesRiskReal_decomp`, `gaussOneBit_eveMeanPosterior_{true,false}`,
  `gaussOneBit_eveMeanBayesRiskReal_{decomp,closedForm}`, `gaussMcOneBitCondProb`,
  `gaussMcOneBitMargProb`, `gaussMcOneBitRisk`.
- Section 5 symmetry at $c_B = c_E = 0$: `gaussOneBitThreshold_zero_one_sub`,
  `gaussOneBit_{bob,eveMean,aliceMean}BayesRiskReal_symm`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Function TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04199

/-! ### Internal Helpers -/

section PrivateHelpers

private lemma nnreal_mk_ne_zero {v : ℝ} (hv : 0 < v) : NNReal.mk v hv.le ≠ 0 :=
  fun h ↦ hv.ne' (congrArg NNReal.toReal h)

private lemma gaussBobLoss_le_one (c_B θ : ℝ) (d : Bool) : gaussBobLoss c_B θ d ≤ 1 := by
  rw [gaussBobLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma gaussEveMeanLoss_le_one {n : ℕ} (c_E : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (d : Bool) : gaussEveMeanLoss c_E x d ≤ 1 := by
  rw [gaussEveMeanLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma gaussEveMaxLoss_le_one {n : ℕ} (hn : 0 < n) (c_E : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool) : gaussEveMaxLoss hn c_E x d ≤ 1 := by
  rw [gaussEveMaxLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma toReal_lintegral_prob_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂μ).toReal = ∫ a, (f a).toReal ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal ((h1 a).trans_lt ENNReal.one_lt_top).ne).symm

private lemma bind_gaussianReal_affine (m₁ : ℝ) (v₁ : ℝ≥0) (c b : ℝ) (v₂ : ℝ≥0) :
    (gaussianReal m₁ v₁).bind (fun θ ↦ gaussianReal (c + b * θ) v₂) =
      gaussianReal (c + b * m₁) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₁ + v₂) := by
  have hconv : ((gaussianReal m₁ v₁).map (fun θ ↦ c + b * θ)) ∗ gaussianReal 0 v₂ =
      gaussianReal (c + b * m₁) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₁ + v₂) := by
    rw [gaussianReal_map_const_add_const_mul, gaussianReal_conv_gaussianReal, add_zero]
  rw [← hconv]; ext s hs
  have hmeas_g : Measurable (fun θ : ℝ ↦ gaussianReal (c + b * θ) v₂) :=
    measurable_gaussianReal.comp
      ((by fun_prop : Measurable fun θ : ℝ ↦ c + b * θ).prodMk measurable_const)
  rw [Measure.bind_apply hs hmeas_g.aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add),
    lintegral_map (measurable_measure_prodMk_left (hs.preimage measurable_add)) (by fun_prop)]
  refine lintegral_congr fun θ ↦ ?_
  rw [show gaussianReal (c + b * θ) v₂ = (gaussianReal 0 v₂).map (fun x ↦ c + b * θ + x) by
    rw [gaussianReal_map_const_add, zero_add], Measure.map_apply (measurable_const_add _) hs]; rfl

private lemma bayesRisk_le_one_ne_top {Ω H D : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace D] [Nonempty D] (L : Ω → D → ℝ) (κ : Kernel Ω H) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hL_bd : ∀ ω d, L ω d ≤ 1) :
    bayesRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ μ ≠ ⊤ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hle := bayesRisk_le_avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
    (Kernel.const H (Measure.dirac d₀)) μ
  have havg : avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
      (Kernel.const H (Measure.dirac d₀)) μ ≤ μ Set.univ := by
    rw [avgRisk]
    calc ∫⁻ ω, ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) ∂μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω ↦ by
          calc ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω)
              ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) :=
                lintegral_mono fun d ↦ by simpa using ENNReal.ofReal_le_ofReal (hL_bd ω d)
            _ = 1 := by simp
      _ = μ Set.univ := by simp
  exact ((hle.trans havg).trans_lt (measure_lt_top μ Set.univ)).ne

private lemma bobBayesRiskReal_mono_of_blackwell {Θ X H₁ H₂ D : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableSpace D]
    [Nonempty D] (L_B : Θ → D → ℝ) (p : Kernel Θ X) [IsMarkovKernel p]
    {q₁ : Kernel X H₁} {q₂ : Kernel X H₂} [IsMarkovKernel q₂]
    (hB : IsBlackwellSufficient q₁ q₂) (π : Measure Θ) [IsFiniteMeasure π]
    (hL_bd : ∀ θ d, L_B θ d ≤ 1) :
    bobBayesRiskReal L_B p q₁ π ≤ bobBayesRiskReal L_B p q₂ π := by
  rw [bobBayesRiskReal_def, bobBayesRiskReal_def]
  obtain ⟨M, _, hq₂⟩ := isBlackwellSufficient_iff.mp hB
  have hcomp : q₂ ∘ₖ p = M ∘ₖ (q₁ ∘ₖ p) := by rw [hq₂, Kernel.comp_assoc]
  have hle : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q₁ ∘ₖ p) π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q₂ ∘ₖ p) π := by
    rw [hcomp]; exact bayesRisk_le_bayesRisk_comp _ (q₁ ∘ₖ p) π M
  exact ENNReal.toReal_mono (bayesRisk_le_one_ne_top L_B (q₂ ∘ₖ p) π hL_bd) hle

private lemma eveBayesRiskReal_mono_of_blackwell {Θ X H₁ H₂ D : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableSpace D]
    [Nonempty D] (L_E : X → D → ℝ) (p : Kernel Θ X) [IsMarkovKernel p]
    {q₁ : Kernel X H₁} {q₂ : Kernel X H₂} [IsMarkovKernel q₂]
    (hB : IsBlackwellSufficient q₁ q₂) (π : Measure Θ) [IsFiniteMeasure π]
    (hL_bd : ∀ x d, L_E x d ≤ 1) :
    eveBayesRiskReal L_E p q₁ π ≤ eveBayesRiskReal L_E p q₂ π := by
  rw [eveBayesRiskReal_def, eveBayesRiskReal_def]
  exact ENNReal.toReal_mono (bayesRisk_le_one_ne_top L_E q₂ (p ∘ₘ π) hL_bd)
    (hB.bayesRisk_le _ (p ∘ₘ π))

private lemma constDirac_blackwell_null {X : Type*} [MeasurableSpace X] (b : Bool) :
    IsBlackwellSufficient (nullRelease X) (Kernel.const X (Measure.dirac b)) ∧
    IsBlackwellSufficient (Kernel.const X (Measure.dirac b)) (nullRelease X) := by
  refine ⟨isBlackwellSufficient_iff.mpr ⟨Kernel.const Unit (Measure.dirac b), inferInstance, ?_⟩,
    isBlackwellSufficient_iff.mpr ⟨Kernel.const Bool (Measure.dirac ()), inferInstance, ?_⟩⟩ <;>
  · ext x s hs; simp [nullRelease_def]

private lemma constDirac_risks_eq_null {n : ℕ} (hn : 0 < n) (σ₀ c_B c_E lam : ℝ) (b : Bool) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  obtain ⟨h1, h2⟩ := constDirac_blackwell_null (X := EuclideanSpace ℝ (Fin n)) b
  have hB : bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
      (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) :=
    le_antisymm
      (bobBayesRiskReal_mono_of_blackwell _ _ h2 _ (gaussBobLoss_le_one c_B))
      (bobBayesRiskReal_mono_of_blackwell _ _ h1 _ (gaussBobLoss_le_one c_B))
  have hEm : eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
      (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) :=
    le_antisymm
      (eveBayesRiskReal_mono_of_blackwell _ _ h2 _ (gaussEveMeanLoss_le_one c_E))
      (eveBayesRiskReal_mono_of_blackwell _ _ h1 _ (gaussEveMeanLoss_le_one c_E))
  have hEx : eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
      (Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac b)) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) :=
    le_antisymm
      (eveBayesRiskReal_mono_of_blackwell _ _ h2 _ (gaussEveMaxLoss_le_one hn c_E))
      (eveBayesRiskReal_mono_of_blackwell _ _ h1 _ (gaussEveMaxLoss_le_one hn c_E))
  exact ⟨hB, hEm, hEx, by rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hB, hEm],
    by rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hB, hEx]⟩

private lemma integral_bool_eq_add (ν : Measure Bool) [IsFiniteMeasure ν] (f : Bool → ℝ) :
    ∫ j : Bool, f j ∂ν = ν.real {false} * f false + ν.real {true} * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]
  simp [smul_eq_mul]

private lemma bool_posterior_real_eq_div {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α Bool) [IsMarkovKernel κ]
    {A : Set α} (hA : MeasurableSet A) {j : Bool} (hj : (κ ∘ₘ μ).real {j} ≠ 0) :
    ((κ†μ) j).real A = (μ ⊗ₘ κ).real (A ×ˢ {j}) / (κ ∘ₘ μ).real {j} := by
  have hswap := congrFun (congrArg DFunLike.coe (compProd_posterior_eq_map_swap (μ := μ) (κ := κ)))
    ({j} ×ˢ A)
  rw [Measure.compProd_apply_prod (measurableSet_singleton j) hA,
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    Measure.map_apply measurable_swap ((measurableSet_singleton j).prod hA),
    Set.preimage_swap_prod] at hswap
  have hreal := congrArg ENNReal.toReal hswap
  rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def,
    ← measureReal_def] at hreal
  exact eq_div_of_mul_eq hj hreal

private lemma quantile_gaussianReal_zero_one_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [quantile_gaussianReal_zero_one hu', quantile_gaussianReal_zero_one hu,
    show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, Real.erfInv_neg, mul_neg]

private lemma gaussianReal_mean_eq_of_eq {m₁ m₂ : ℝ} {v : ℝ≥0}
    (h : gaussianReal m₁ v = gaussianReal m₂ v) : m₁ = m₂ := by
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) h
  simpa [integral_id_gaussianReal] using hmean

private lemma gaussianReal_singleton_zero {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal 0 v {x} = 0 :=
  gaussianReal_absolutelyContinuous 0 hv Real.volume_singleton

private lemma compProd_deterministic_bool_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → Bool} (hf : Measurable f) {A : Set α} (hA : MeasurableSet A)
    (j : Bool) :
    (μ ⊗ₘ Kernel.deterministic f hf).real (A ×ˢ {j}) = μ.real (A ∩ f ⁻¹' {j}) := by
  rw [measureReal_def, Measure.compProd_apply_prod hA (measurableSet_singleton j)]
  have hfun : ∀ a : α, Kernel.deterministic f hf a {j} = (f ⁻¹' {j}).indicator (fun _ ↦ 1) a :=
    fun a ↦ by
      rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton j)]
      by_cases h : f a = j
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  simp_rw [hfun]
  rw [setLIntegral_indicator (hf (measurableSet_singleton j)), setLIntegral_one,
    Set.inter_comm, ← measureReal_def]

end PrivateHelpers

/-! ### Section S6 (Case 5): Noisy Median Release and Monte Carlo Histogram Estimator
(`supp_body.tex:649-764`) -/

section Case5NoisyMedian

/-- Section S6 (Case 5, noisy median release, `supp_body.tex:653-663`):
$q_\sigma^{\mathrm{med}}(\cdot \mid x) = \mathcal{N}(\mathrm{med}(x), \sigma^2)$. -/
def gaussNoisyMedKernel (n : ℕ) [NeZero n] (σ : ℝ) : Kernel (EuclideanSpace ℝ (Fin n)) ℝ :=
  Kernel.mk
    (fun x ↦ gaussianReal (centralSampleMedian x.ofLp) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) <|
    measurable_gaussianReal.comp
      ((measurable_centralSampleMedian.comp
        (by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ))).prodMk
        measurable_const)

lemma gaussNoisyMedKernel_def (n : ℕ) [NeZero n] (σ : ℝ) :
    (gaussNoisyMedKernel n σ : EuclideanSpace ℝ (Fin n) → Measure ℝ) =
      fun x ↦ gaussianReal (centralSampleMedian x.ofLp) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rfl

@[simp]
lemma gaussNoisyMedKernel_apply (n : ℕ) [NeZero n] (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussNoisyMedKernel n σ x =
      gaussianReal (centralSampleMedian x.ofLp) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

instance instIsMarkovKernelGaussNoisyMedKernel (n : ℕ) [NeZero n] (σ : ℝ) :
    IsMarkovKernel (gaussNoisyMedKernel n σ) :=
  ⟨fun _ ↦ by rw [gaussNoisyMedKernel_apply]; infer_instance⟩

/-- Standard normal asymptotic variance approximation $v_{\mathrm{med}} = \pi / (2 n)$ for
$\mathrm{Var}(\mathrm{med}(X) \mid \theta)$ (`supp_body.tex:727-729`). -/
def gaussMedAsympVar (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))

lemma gaussMedAsympVar_def (n : ℕ) : gaussMedAsympVar n = Real.pi / (2 * (n : ℝ)) := by rfl

lemma gaussMedAsympVar_pos {n : ℕ} (hn : 0 < n) : 0 < gaussMedAsympVar n := by
  rw [gaussMedAsympVar_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_pos Real.pi_pos (by positivity)

/-- Prior predictive variance scale $V_\eta = \sigma_0^2 + v_{\mathrm{med}} + \sigma^2$ used to
define the uniform histogram domain $[-L \sqrt{V_\eta}, L \sqrt{V_\eta}]$
(`supp_body.tex:721-725`). -/
def gaussMedGridVar (n : ℕ) (σ₀ σ : ℝ) : ℝ := σ₀ ^ 2 + gaussMedAsympVar n + σ ^ 2

lemma gaussMedGridVar_def (n : ℕ) (σ₀ σ : ℝ) :
    gaussMedGridVar n σ₀ σ = σ₀ ^ 2 + gaussMedAsympVar n + σ ^ 2 := by rfl

lemma gaussMedGridVar_pos {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) : 0 < gaussMedGridVar n σ₀ σ := by
  rw [gaussMedGridVar_def]; have := gaussMedAsympVar_pos hn; nlinarith [sq_nonneg σ₀, sq_nonneg σ]

/-- Uniform $K$-bin index on $[-W, W]$ (with $W = L \sqrt{V_\eta}$), clamped to the boundary bins
outside $[-W, W)$ (`supp_body.tex:721-730`). -/
def gaussHistBin (K : ℕ) (hK : 0 < K) (halfWidth η : ℝ) : Fin K :=
  ⟨min (K - 1) (Int.toNat ⌊((η + halfWidth) / (2 * halfWidth)) * (K : ℝ)⌋), by omega⟩

lemma gaussHistBin_def (K : ℕ) (hK : 0 < K) (halfWidth η : ℝ) :
    (gaussHistBin K hK halfWidth η : ℕ) =
      min (K - 1) (Int.toNat ⌊((η + halfWidth) / (2 * halfWidth)) * (K : ℝ)⌋) := by rfl

/-- On $[-W, W)$ with $W > 0$, `gaussHistBin` maps $\eta$ to the unique uniform bin
$[-W + k \cdot \frac{2W}{K},\, -W + (k + 1) \cdot \frac{2W}{K})$ containing $\eta$. -/
theorem gaussHistBin_mem_interval {K : ℕ} (hK : 0 < K) {halfWidth η : ℝ} (hW : 0 < halfWidth)
    (hη : η ∈ Set.Ico (-halfWidth) halfWidth) :
    η ∈ Set.Ico
      (-halfWidth + ((gaussHistBin K hK halfWidth η : ℕ) : ℝ) * (2 * halfWidth / (K : ℝ)))
      (-halfWidth + (((gaussHistBin K hK halfWidth η : ℕ) : ℝ) + 1) *
        (2 * halfWidth / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set t : ℝ := ((η + halfWidth) / (2 * halfWidth)) * (K : ℝ)
  have ht_nonneg : 0 ≤ t := by
    have h1 : 0 ≤ η + halfWidth := by linarith [hη.1]
    positivity
  have ht_lt : t < (K : ℝ) := by
    have hfrac : (η + halfWidth) / (2 * halfWidth) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [hη.2])
    simpa [t] using mul_lt_mul_of_pos_right hfrac hK_pos
  have hfl_nonneg : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht_nonneg
  have hfl_lt : ⌊t⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht_lt)
  have hnat_lt : Int.toNat ⌊t⌋ < K := by omega
  have hbin : (gaussHistBin K hK halfWidth η : ℕ) = Int.toNat ⌊t⌋ := by
    rw [gaussHistBin_def]; change min (K - 1) (Int.toNat ⌊t⌋) = Int.toNat ⌊t⌋
    exact min_eq_right (by omega)
  have hcast : ((Int.toNat ⌊t⌋ : ℕ) : ℝ) = (⌊t⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
  rw [hbin, hcast]
  have hstep : 0 < 2 * halfWidth / (K : ℝ) := by positivity
  have hmul_eq : t * (2 * halfWidth / (K : ℝ)) = η + halfWidth := by
    dsimp only [t]; field_simp [hW.ne', hK_pos.ne']
  exact ⟨by have h1 := mul_le_mul_of_nonneg_right (Int.floor_le t) hstep.le
            rw [hmul_eq] at h1; linarith,
         by have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one t) hstep
            rw [hmul_eq] at h2; linarith⟩

/-- Jeffreys-smoothed histogram regression estimator (`supp_body.tex:731-742`):
$$\widehat p_a(\eta) = \frac{\sum_{m : \eta^{(m)} \in I_k(\eta)} S_a^{(m)} + \alpha}
{\sum_{m : \eta^{(m)} \in I_k(\eta)} 1 + 2\alpha}$$
(with Jeffreys prior $\alpha = 1 / 2$ in the paper). -/
def gaussHistProbHat {M K : ℕ} (hK : 0 < K) (halfWidth α : ℝ)
    (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) (η : ℝ) : ℝ :=
  let binSet := Finset.univ.filter fun m : Fin M ↦
    gaussHistBin K hK halfWidth (ηSample m) = gaussHistBin K hK halfWidth η
  ((∑ m ∈ binSet, if indSample m then (1 : ℝ) else 0) + α) / ((binSet.card : ℝ) + 2 * α)

lemma gaussHistProbHat_def {M K : ℕ} (hK : 0 < K) (halfWidth α : ℝ)
    (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) (η : ℝ) :
    gaussHistProbHat hK halfWidth α ηSample indSample η =
      ((∑ m ∈ Finset.univ.filter (fun m : Fin M ↦
          gaussHistBin K hK halfWidth (ηSample m) = gaussHistBin K hK halfWidth η),
          if indSample m then (1 : ℝ) else 0) + α) /
        (((Finset.univ.filter (fun m : Fin M ↦
          gaussHistBin K hK halfWidth (ηSample m) = gaussHistBin K hK halfWidth η)).card : ℝ) +
          2 * α) := by rfl

/-- For any positive smoothing parameter $\alpha > 0$ (in particular $\alpha = 1 / 2$),
$0 < \widehat p_a(\eta)$. -/
theorem gaussHistProbHat_pos {M K : ℕ} (hK : 0 < K) (halfWidth : ℝ) {α : ℝ} (hα : 0 < α)
    (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) (η : ℝ) :
    0 < gaussHistProbHat hK halfWidth α ηSample indSample η := by
  rw [gaussHistProbHat_def]
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦
      gaussHistBin K hK halfWidth (ηSample m) = gaussHistBin K hK halfWidth η),
      if indSample m then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun m _ ↦ by split_ifs <;> norm_num
  exact div_pos (by linarith) (by positivity)

/-- For any positive smoothing parameter $\alpha > 0$, $\widehat p_a(\eta) < 1$. -/
theorem gaussHistProbHat_lt_one {M K : ℕ} (hK : 0 < K) (halfWidth : ℝ) {α : ℝ} (hα : 0 < α)
    (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) (η : ℝ) :
    gaussHistProbHat hK halfWidth α ηSample indSample η < 1 := by
  rw [gaussHistProbHat_def]
  set s := Finset.univ.filter fun m : Fin M ↦
    gaussHistBin K hK halfWidth (ηSample m) = gaussHistBin K hK halfWidth η
  have hsum_le : (∑ m ∈ s, if indSample m then (1 : ℝ) else 0) ≤ (s.card : ℝ) := by
    calc (∑ m ∈ s, if indSample m then (1 : ℝ) else 0)
        ≤ ∑ _m ∈ s, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by split_ifs <;> norm_num
      _ = (s.card : ℝ) := by simp
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Pointwise Bayes risk bounds $0 \le r(\widehat p_a(\eta)) \le 1 / 2$ for $\alpha > 0$. -/
theorem binaryBayesRiskFun_gaussHistProbHat_bounds {M K : ℕ} (hK : 0 < K) (halfWidth : ℝ)
    {α : ℝ} (hα : 0 < α) (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) (η : ℝ) :
    0 ≤ binaryBayesRiskFun (gaussHistProbHat hK halfWidth α ηSample indSample η) ∧
    binaryBayesRiskFun (gaussHistProbHat hK halfWidth α ηSample indSample η) ≤ 1 / 2 :=
  ⟨binaryBayesRiskFun_nonneg
      (gaussHistProbHat_pos hK halfWidth hα ηSample indSample η).le
      (gaussHistProbHat_lt_one hK halfWidth hα ηSample indSample η).le,
   binaryBayesRiskFun_le_half _⟩

/-- Monte Carlo histogram approximation of the integrated $0$-$1$ Bayes risk
(`supp_body.tex:747-756`):
$\widehat R_a = \frac{1}{M} \sum_{m=1}^M r(\widehat p_a(\eta^{(m)}))$. -/
def gaussMcHistRisk {M K : ℕ} (hK : 0 < K) (halfWidth α : ℝ)
    (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) : ℝ :=
  (∑ m : Fin M, binaryBayesRiskFun
    (gaussHistProbHat hK halfWidth α ηSample indSample (ηSample m))) / (M : ℝ)

lemma gaussMcHistRisk_def {M K : ℕ} (hK : 0 < K) (halfWidth α : ℝ)
    (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) :
    gaussMcHistRisk hK halfWidth α ηSample indSample =
      (∑ m : Fin M, binaryBayesRiskFun
        (gaussHistProbHat hK halfWidth α ηSample indSample (ηSample m))) / (M : ℝ) := by rfl

/-- The Monte Carlo histogram risk estimator satisfies $0 \le \widehat R_a \le 1 / 2$ for
$M > 0$ and $\alpha > 0$. -/
theorem gaussMcHistRisk_bounds {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (halfWidth : ℝ) {α : ℝ}
    (hα : 0 < α) (ηSample : Fin M → ℝ) (indSample : Fin M → Bool) :
    0 ≤ gaussMcHistRisk hK halfWidth α ηSample indSample ∧
    gaussMcHistRisk hK halfWidth α ηSample indSample ≤ 1 / 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [gaussMcHistRisk_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun m _ ↦
      (binaryBayesRiskFun_gaussHistProbHat_bounds hK halfWidth hα ηSample indSample _).1)
      hM_pos.le,
    (div_le_iff₀ hM_pos).mpr ?_⟩
  calc (∑ m : Fin M, binaryBayesRiskFun
        (gaussHistProbHat hK halfWidth α ηSample indSample (ηSample m)))
      ≤ ∑ _m : Fin M, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ ↦ binaryBayesRiskFun_le_half _
    _ = (1 / 2 : ℝ) * (M : ℝ) := by simp [mul_comm]

/-! #### Exact Comparison of Noisy Median vs. Noisy Mean -/

/-- For $n = 1$, noisy median release coincides identically with noisy mean release. -/
theorem gaussNoisyMedKernel_one_eq_mean (σ : ℝ) :
    gaussNoisyMedKernel 1 σ = gaussNoisyMeanKernel 1 σ := by
  ext x s hs
  rw [gaussNoisyMedKernel_apply, gaussNoisyMeanKernel_apply]
  have hx : x.ofLp = ![x 0] := by ext i; fin_cases i; rfl
  have hmed : centralSampleMedian x.ofLp = sampleMean x.ofLp := by
    rw [hx, centralSampleMedian_fin_one]; simp [sampleMean_apply]
  rw [hmed]

/-- For $n = 2$, noisy median release coincides identically with noisy mean release. -/
theorem gaussNoisyMedKernel_two_eq_mean (σ : ℝ) :
    gaussNoisyMedKernel 2 σ = gaussNoisyMeanKernel 2 σ := by
  ext x s hs
  rw [gaussNoisyMedKernel_apply, gaussNoisyMeanKernel_apply]
  have hx : x.ofLp = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, centralSampleMedian_fin_two_eq_sampleMean]

/-- For $n = 1$, noisy median and noisy mean yield identical Bob, Eve, and Alice Bayes risks. -/
theorem gaussNoisyMed_one_risks_eq_noisyMean (σ₀ σ c_B c_E lam : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel 1)
        (gaussNoisyMedKernel 1 σ) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel 1)
        (gaussNoisyMeanKernel 1 σ) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel 1)
        (gaussNoisyMedKernel 1 σ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel 1)
        (gaussNoisyMeanKernel 1 σ) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss Nat.zero_lt_one c_E) (gaussDataKernel 1)
        (gaussNoisyMedKernel 1 σ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss Nat.zero_lt_one c_E) (gaussDataKernel 1)
        (gaussNoisyMeanKernel 1 σ) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel 1)
        (gaussNoisyMedKernel 1 σ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel 1)
        (gaussNoisyMeanKernel 1 σ) lam (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss Nat.zero_lt_one c_E)
        (gaussDataKernel 1) (gaussNoisyMedKernel 1 σ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss Nat.zero_lt_one c_E)
        (gaussDataKernel 1) (gaussNoisyMeanKernel 1 σ) lam (gaussPrior σ₀) := by
  simp only [gaussNoisyMedKernel_one_eq_mean, and_self]

/-- For $n = 2$, noisy median and noisy mean yield identical Bob, Eve, and Alice Bayes risks. -/
theorem gaussNoisyMed_two_risks_eq_noisyMean (σ₀ σ c_B c_E lam : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel 2)
        (gaussNoisyMedKernel 2 σ) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel 2)
        (gaussNoisyMeanKernel 2 σ) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel 2)
        (gaussNoisyMedKernel 2 σ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel 2)
        (gaussNoisyMeanKernel 2 σ) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss Nat.zero_lt_two c_E) (gaussDataKernel 2)
        (gaussNoisyMedKernel 2 σ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss Nat.zero_lt_two c_E) (gaussDataKernel 2)
        (gaussNoisyMeanKernel 2 σ) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel 2)
        (gaussNoisyMedKernel 2 σ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel 2)
        (gaussNoisyMeanKernel 2 σ) lam (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss Nat.zero_lt_two c_E)
        (gaussDataKernel 2) (gaussNoisyMedKernel 2 σ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss Nat.zero_lt_two c_E)
        (gaussDataKernel 2) (gaussNoisyMeanKernel 2 σ) lam (gaussPrior σ₀) := by
  simp only [gaussNoisyMedKernel_two_eq_mean, and_self]

/-- For $n = 3$, noisy median release differs strictly from noisy mean release for every
$\sigma \in \mathbb{R}$. -/
theorem gaussNoisyMedKernel_three_ne_mean (σ : ℝ) :
    gaussNoisyMedKernel 3 σ ≠ gaussNoisyMeanKernel 3 σ := by
  intro heq
  obtain ⟨x, hx⟩ := exists_centralSampleMedian_ne_sampleMean
  have hval := congrFun (congrArg DFunLike.coe heq) (WithLp.toLp 2 x)
  rw [gaussNoisyMedKernel_apply, gaussNoisyMeanKernel_apply] at hval
  exact hx (gaussianReal_mean_eq_of_eq hval)

/-! #### Blackwell $\sigma$-Monotonicity for Noisy Median Release -/

/-- Additive Gaussian factorization of `gaussNoisyMedKernel` for $0 \le \sigma_1 \le \sigma_2$. -/
theorem gaussNoisyMedKernel_comp_shift (n : ℕ) [NeZero n] {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    gaussNoisyMedKernel n σ₂ =
      gaussShiftKernel (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith)) ∘ₖ
        gaussNoisyMedKernel n σ₁ := by
  ext x s hs
  rw [Kernel.comp_apply, gaussNoisyMedKernel_apply, gaussNoisyMedKernel_apply,
    gaussShiftKernel_def]
  have h' := bind_gaussianReal_affine (centralSampleMedian x.ofLp)
    (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁)) 0 1 (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith))
  simp only [zero_add, one_mul, one_pow] at h'
  have hbind : (gaussianReal (centralSampleMedian x.ofLp) (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))).bind
      (fun θ ↦ gaussianReal θ (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith))) =
      gaussianReal (centralSampleMedian x.ofLp) (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂)) := by
    rw [h']; congr 1; apply NNReal.coe_injective; simp
  exact congrFun (congrArg DFunLike.coe hbind.symm) s

/-- Blackwell sufficiency in noise level for `gaussNoisyMedKernel`. -/
theorem isBlackwellSufficient_gaussNoisyMedKernel (n : ℕ) [NeZero n] {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    IsBlackwellSufficient (gaussNoisyMedKernel n σ₁) (gaussNoisyMedKernel n σ₂) :=
  isBlackwellSufficient_iff.mpr ⟨gaussShiftKernel (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith)),
    inferInstance, gaussNoisyMedKernel_comp_shift n hσ₁ h⟩

/-- Bob's Bayes risk under `gaussNoisyMedKernel` is monotone nondecreasing in $\sigma \ge 0$. -/
theorem gaussNoisyMed_bobBayesRiskReal_mono (n : ℕ) [NeZero n] (σ₀ c_B : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMedKernel n σ₁) (gaussPrior σ₀) ≤
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMedKernel n σ₂) (gaussPrior σ₀) :=
  bobBayesRiskReal_mono_of_blackwell (gaussBobLoss c_B) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyMedKernel n hσ₁ h) (gaussPrior σ₀) (gaussBobLoss_le_one c_B)

/-- Eve's mean-adversary risk under `gaussNoisyMedKernel` is monotone nondecreasing in
$\sigma \ge 0$. -/
theorem gaussNoisyMed_eveMeanBayesRiskReal_mono (n : ℕ) [NeZero n] (σ₀ c_E : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMedKernel n σ₁) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMedKernel n σ₂) (gaussPrior σ₀) :=
  eveBayesRiskReal_mono_of_blackwell (gaussEveMeanLoss c_E) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyMedKernel n hσ₁ h) (gaussPrior σ₀)
    (gaussEveMeanLoss_le_one c_E)

/-- Eve's max-adversary risk under `gaussNoisyMedKernel` is monotone nondecreasing in
$\sigma \ge 0$. -/
theorem gaussNoisyMed_eveMaxBayesRiskReal_mono {n : ℕ} [NeZero n] (hn : 0 < n) (σ₀ c_E : ℝ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMedKernel n σ₁) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMedKernel n σ₂) (gaussPrior σ₀) :=
  eveBayesRiskReal_mono_of_blackwell (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyMedKernel n hσ₁ h) (gaussPrior σ₀)
    (gaussEveMaxLoss_le_one hn c_E)

end Case5NoisyMedian

/-! ### Section S7 (Case 6): One-Bit Release (`supp_body.tex:767-955`) -/

section Case6OneBitRelease

/-- Bob's full-data posterior success probability $p_B^{\mathrm{full}}(\bar X)
= \mathbb{P}(\theta > c_B \mid \bar X) = \Phi((m_X(\bar X) - c_B) / \sqrt{v_X})$
(`supp_body.tex:778-786`). -/
def gaussFullBobSuccessProb (n : ℕ) (σ₀ c_B xbar : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((gaussPostMeanFull n σ₀ xbar - c_B) / √(gaussPostVarFull n σ₀))

lemma gaussFullBobSuccessProb_def (n : ℕ) (σ₀ c_B xbar : ℝ) :
    gaussFullBobSuccessProb n σ₀ c_B xbar =
      cdf (gaussianReal 0 1) ((gaussPostMeanFull n σ₀ xbar - c_B) / √(gaussPostVarFull n σ₀)) := by
  rfl

/-- Complementary-CDF form $p_B^{\mathrm{full}}(\bar X) = 1 - \Phi((c_B - m_X(\bar X)) /
\sqrt{v_X})$ matching `supp_body.tex:779-785`. -/
theorem gaussFullBobSuccessProb_eq_compl (n : ℕ) (σ₀ c_B xbar : ℝ) :
    gaussFullBobSuccessProb n σ₀ c_B xbar =
      1 - cdf (gaussianReal 0 1)
        ((c_B - gaussPostMeanFull n σ₀ xbar) / √(gaussPostVarFull n σ₀)) := by
  rw [gaussFullBobSuccessProb_def, ← cdf_gaussianReal_zero_one_neg, ← neg_div, neg_sub]

theorem gaussFullBobSuccessProb_mem_Ioo (n : ℕ) (σ₀ c_B xbar : ℝ) :
    gaussFullBobSuccessProb n σ₀ c_B xbar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

lemma continuous_gaussFullBobSuccessProb (n : ℕ) (σ₀ c_B : ℝ) :
    Continuous (gaussFullBobSuccessProb n σ₀ c_B) := by
  rw [show gaussFullBobSuccessProb n σ₀ c_B = fun xbar ↦
      cdf (gaussianReal 0 1) ((gaussPostMeanFull n σ₀ xbar - c_B) / √(gaussPostVarFull n σ₀)) from
    funext (gaussFullBobSuccessProb_def n σ₀ c_B)]
  refine continuous_cdf_gaussianReal_zero_one.comp ?_
  simp only [gaussPostMeanFull_def]; fun_prop

/-- Section S7 (Case 6, one-bit release, `supp_body.tex:771-776`,
`sections/gaussian_example_v5.tex:84-86`): $q_\tau^{1\mathrm{bit}}$ deterministically releases
$\eta = \mathbbm{1}\{p_B^{\mathrm{full}}(\bar X) > \tau\}$. -/
def gaussOneBitKernel (n : ℕ) (σ₀ c_B τ : ℝ) : Kernel (EuclideanSpace ℝ (Fin n)) Bool :=
  Kernel.deterministic
    (fun x ↦ decide (τ < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp)))
    (measurable_decide_lt
      ((continuous_gaussFullBobSuccessProb n σ₀ c_B).measurable.comp
        (measurable_sampleMean_euclidean n)) τ)

lemma gaussOneBitKernel_def (n : ℕ) (σ₀ c_B τ : ℝ) :
    gaussOneBitKernel n σ₀ c_B τ =
      Kernel.deterministic
        (fun x ↦ decide (τ < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp)))
        (measurable_decide_lt
          ((continuous_gaussFullBobSuccessProb n σ₀ c_B).measurable.comp
            (measurable_sampleMean_euclidean n)) τ) := by rfl

@[simp]
lemma gaussOneBitKernel_apply (n : ℕ) (σ₀ c_B τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussOneBitKernel n σ₀ c_B τ x =
      Measure.dirac (decide (τ < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp))) := by
  rw [gaussOneBitKernel_def, Kernel.deterministic_apply]

instance instIsMarkovKernelGaussOneBitKernel (n : ℕ) (σ₀ c_B τ : ℝ) :
    IsMarkovKernel (gaussOneBitKernel n σ₀ c_B τ) := by
  rw [gaussOneBitKernel_def]; infer_instance

/-- Deterministic sample-mean threshold $t_\tau = (c_B - \sqrt{v_X}\,\Phi^{-1}(1 - \tau)) / (n v_X)$
(`supp_body.tex:795-801`). -/
def gaussOneBitThreshold (n : ℕ) (σ₀ c_B τ : ℝ) : ℝ :=
  (c_B - √(gaussPostVarFull n σ₀) * (gaussianReal 0 1).quantile (1 - τ)) /
    ((n : ℝ) * gaussPostVarFull n σ₀)

lemma gaussOneBitThreshold_def (n : ℕ) (σ₀ c_B τ : ℝ) :
    gaussOneBitThreshold n σ₀ c_B τ =
      (c_B - √(gaussPostVarFull n σ₀) * (gaussianReal 0 1).quantile (1 - τ)) /
        ((n : ℝ) * gaussPostVarFull n σ₀) := by rfl

/-- Exact mean-thresholding equivalence (`supp_body.tex:788-801`): for $n > 0$,
$\sigma_0 > 0$, and $\tau \in (0, 1)$,
$\tau < p_B^{\mathrm{full}}(\bar x) \iff t_\tau < \bar x$. -/
theorem lt_gaussFullBobSuccessProb_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (xbar : ℝ) :
    τ < gaussFullBobSuccessProb n σ₀ c_B xbar ↔ gaussOneBitThreshold n σ₀ c_B τ < xbar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < gaussPostVarFull n σ₀ := gaussPostVarFull_pos hn hσ₀
  have hsqv : 0 < √(gaussPostVarFull n σ₀) := Real.sqrt_pos.mpr hv
  have hnv : 0 < (n : ℝ) * gaussPostVarFull n σ₀ := mul_pos hn_pos hv
  rw [gaussFullBobSuccessProb_eq_compl,
    show τ < 1 - cdf (gaussianReal 0 1)
        ((c_B - gaussPostMeanFull n σ₀ xbar) / √(gaussPostVarFull n σ₀)) ↔
      cdf (gaussianReal 0 1)
        ((c_B - gaussPostMeanFull n σ₀ xbar) / √(gaussPostVarFull n σ₀)) < 1 - τ by
      constructor <;> intro h <;> linarith,
    ← Measure.lt_quantile_iff (gaussianReal 0 1) (sub_pos.mpr hτ.2) (sub_lt_self 1 hτ.1),
    div_lt_iff₀ hsqv, gaussPostMeanFull_def, gaussOneBitThreshold_def, div_lt_iff₀ hnv]
  constructor <;> intro h <;> nlinarith

/-- For $n > 0$, $\sigma_0 > 0$, and $\tau \in (0, 1)$, the one-bit kernel equals the
deterministic mean-thresholding kernel $\mathbbm{1}\{\bar X > t_\tau\}$. -/
theorem gaussOneBitKernel_eq_threshold {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    gaussOneBitKernel n σ₀ c_B τ =
      Kernel.deterministic
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          decide (gaussOneBitThreshold n σ₀ c_B τ < sampleMean x.ofLp))
        (measurable_decide_lt (measurable_sampleMean_euclidean n) _) := by
  ext x s hs
  rw [gaussOneBitKernel_apply, Kernel.deterministic_apply]
  have hdec : decide (τ < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp)) =
      decide (gaussOneBitThreshold n σ₀ c_B τ < sampleMean x.ofLp) := by
    simp only [decide_eq_decide]
    exact lt_gaussFullBobSuccessProb_iff hn hσ₀ c_B hτ (sampleMean x.ofLp)
  rw [hdec]

/-! #### Endpoints ($\tau \le 0$, $\tau \ge 1$), $\tau = 1/2$, and Full Disclosure $\tau^*$ -/

/-- For $\tau \le 0$ (in particular $\tau = 0$), the one-bit release is constant $\mathrm{true}$. -/
theorem gaussOneBitKernel_of_nonpos (n : ℕ) (σ₀ c_B : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    gaussOneBitKernel n σ₀ c_B τ =
      Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac true) := by
  ext x s hs
  rw [gaussOneBitKernel_apply, Kernel.const_apply,
    decide_eq_true (hτ.trans_lt (gaussFullBobSuccessProb_mem_Ioo n σ₀ c_B _).1)]

/-- For $\tau \ge 1$ (in particular $\tau = 1$), the one-bit release is constant
$\mathrm{false}$. -/
theorem gaussOneBitKernel_of_one_le (n : ℕ) (σ₀ c_B : ℝ) {τ : ℝ} (hτ : 1 ≤ τ) :
    gaussOneBitKernel n σ₀ c_B τ =
      Kernel.const (EuclideanSpace ℝ (Fin n)) (Measure.dirac false) := by
  ext x s hs
  rw [gaussOneBitKernel_apply, Kernel.const_apply,
    decide_eq_false (not_lt.mpr ((gaussFullBobSuccessProb_mem_Ioo n σ₀ c_B _).2.le.trans hτ))]

/-- Endpoint recovery at $\tau \le 0$ (`sections/gaussian_example_v5.tex:84-86, 100`,
`supp_body.tex:1220-1236`): $q_\tau^{1\mathrm{bit}}$ yields identical Bob, Eve (mean and max),
and Alice Bayes risks to the null release $q^\dagger$. -/
theorem gaussOneBit_of_nonpos_eq_null {n : ℕ} (hn : 0 < n) (σ₀ c_B c_E lam : ℝ) {τ : ℝ}
    (hτ : τ ≤ 0) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  rw [gaussOneBitKernel_of_nonpos n σ₀ c_B hτ]
  exact constDirac_risks_eq_null hn σ₀ c_B c_E lam true

/-- Endpoint recovery at $\tau \ge 1$ (`sections/gaussian_example_v5.tex:84-86, 100`,
`supp_body.tex:1220-1236`): $q_\tau^{1\mathrm{bit}}$ yields identical Bob, Eve (mean and max),
and Alice Bayes risks to the null release $q^\dagger$. -/
theorem gaussOneBit_of_one_le_eq_null {n : ℕ} (hn : 0 < n) (σ₀ c_B c_E lam : ℝ) {τ : ℝ}
    (hτ : 1 ≤ τ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  rw [gaussOneBitKernel_of_one_le n σ₀ c_B hτ]
  exact constDirac_risks_eq_null hn σ₀ c_B c_E lam false

private lemma gaussOneBit_half_isArgmin {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (gaussBobLoss c_B θ d))
      (gaussDataKernel n) (gaussPrior σ₀)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        decide ((1 / 2 : ℝ) < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp))) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      decide ((1 / 2 : ℝ) < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp))) :=
    measurable_decide_lt
      ((continuous_gaussFullBobSuccessProb n σ₀ c_B).measurable.comp
        (measurable_sampleMean_euclidean n)) (1 / 2)
  have harg := gaussBob_isArgminEstimator n σ₀ c_B (fullRelease (EuclideanSpace ℝ (Fin n)))
  have hcomp_id : fullRelease (EuclideanSpace ℝ (Fin n)) ∘ₖ gaussDataKernel n =
      gaussDataKernel n := by rw [fullRelease_def, Kernel.id_comp]
  have harg' : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (gaussBobLoss c_B θ d))
      (gaussDataKernel n) (gaussPrior σ₀)
      (fun x ↦ binaryMajorityRule
        ((((gaussDataKernel n)†(gaussPrior σ₀)) x).real (Set.Ioi c_B))) := by
    simpa only [hcomp_id, paramPosterior_apply] using harg
  have hv_ne := nnreal_mk_ne_zero (gaussPostVarFull_pos hn hσ₀)
  refine ⟨hmeas, ?_⟩
  filter_upwards [harg'.property, gaussDataKernel_posterior hn hσ₀] with x hx hpost
  have heq : decide ((1 / 2 : ℝ) < gaussFullBobSuccessProb n σ₀ c_B (sampleMean x.ofLp)) =
      binaryMajorityRule ((((gaussDataKernel n)†(gaussPrior σ₀)) x).real (Set.Ioi c_B)) := by
    rw [hpost, measureReal_Ioi_gaussianReal_eq_cdf _ hv_ne, binaryMajorityRule_def,
      gaussFullBobSuccessProb_def]; rfl
  rw [heq]; exact hx

/-- Special threshold $\tau = 1 / 2$ (`sections/gaussian_example_v5.tex:100, 168`,
`supp_body.tex:1132-1139`): $q_{1/2}^{1\mathrm{bit}}$ reveals Bob's optimal full-data decision
rule, preserving Bob's full-release Bayes risk and weakly dominating full release against the
mean adversary for all $\lambda \ge 0$. -/
theorem gaussOneBit_half_dominates_full_mean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) lam (gaussPrior σ₀) ≤
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  have hdom := optimalDecisionRelease_weak_dominance (gaussBobLoss c_B) (gaussEveMeanLoss c_E)
    (gaussDataKernel n) (gaussPrior σ₀) (measurable_gaussBobLoss c_B)
    (gaussOneBit_half_isArgmin hn hσ₀ c_B) hlam
    (bayesRisk_le_one_ne_top (gaussEveMeanLoss c_E) _ _ (gaussEveMeanLoss_le_one c_E))
  simpa only [← gaussOneBitKernel_def] using hdom

/-- Special threshold $\tau = 1 / 2$ (`sections/gaussian_example_v5.tex:100, 199`,
`supp_body.tex:1132-1139`): $q_{1/2}^{1\mathrm{bit}}$ preserves Bob's full-release Bayes risk
and weakly dominates full release against the maximum adversary for all $\lambda \ge 0$. -/
theorem gaussOneBit_half_dominates_full_max {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) lam (gaussPrior σ₀) ≤
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  have hdom := optimalDecisionRelease_weak_dominance (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E)
    (gaussDataKernel n) (gaussPrior σ₀) (measurable_gaussBobLoss c_B)
    (gaussOneBit_half_isArgmin hn hσ₀ c_B) hlam
    (bayesRisk_le_one_ne_top (gaussEveMaxLoss hn c_E) _ _ (gaussEveMaxLoss_le_one hn c_E))
  simpa only [← gaussOneBitKernel_def] using hdom

/-- Mean-adversary full-disclosure threshold $\tau^* = p_B^{\mathrm{full}}(c_E)$
(`supp_body.tex:788-801, 1224-1229` `\label{fig:supp-tau-mean}`,
`sections/gaussian_example_v5.tex:138`). -/
def gaussOneBitFullDisclosureTau (n : ℕ) (σ₀ c_B c_E : ℝ) : ℝ :=
  gaussFullBobSuccessProb n σ₀ c_B c_E

lemma gaussOneBitFullDisclosureTau_def (n : ℕ) (σ₀ c_B c_E : ℝ) :
    gaussOneBitFullDisclosureTau n σ₀ c_B c_E = gaussFullBobSuccessProb n σ₀ c_B c_E := by rfl

theorem gaussOneBitFullDisclosureTau_mem_Ioo (n : ℕ) (σ₀ c_B c_E : ℝ) :
    gaussOneBitFullDisclosureTau n σ₀ c_B c_E ∈ Set.Ioo (0 : ℝ) 1 :=
  gaussFullBobSuccessProb_mem_Ioo n σ₀ c_B c_E

/-- At $\tau^* = p_B^{\mathrm{full}}(c_E)$, the one-bit threshold equals $c_E$ exactly. -/
theorem gaussOneBitThreshold_fullDisclosure {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) :
    gaussOneBitThreshold n σ₀ c_B (gaussOneBitFullDisclosureTau n σ₀ c_B c_E) = c_E := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < gaussPostVarFull n σ₀ := gaussPostVarFull_pos hn hσ₀
  have hsqv : √(gaussPostVarFull n σ₀) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  rw [gaussOneBitThreshold_def, gaussOneBitFullDisclosureTau_def, gaussFullBobSuccessProb_eq_compl,
    sub_sub_cancel]
  have hq : (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) ((c_B - gaussPostMeanFull n σ₀ c_E) / √(gaussPostVarFull n σ₀))) =
      (c_B - gaussPostMeanFull n σ₀ c_E) / √(gaussPostVarFull n σ₀) :=
    Measure.quantile_cdf (gaussianReal 0 1)
      ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  rw [hq, gaussPostMeanFull_def]
  field_simp [hn_pos.ne', hv.ne', hsqv]; ring

/-- Mean-adversary full disclosure (`supp_body.tex:788-801, 883-905, 1224-1229`
`\label{fig:supp-tau-mean}`, `sections/gaussian_example_v5.tex:138`): at
$\tau^* = p_B^{\mathrm{full}}(c_E)$, the one-bit release reveals $\mathbbm{1}\{\bar X > c_E\}$
directly, so Eve's Bayes risk vanishes: $R_E(\pi, q_{\tau^*}^{1\mathrm{bit}}) = 0$. -/
theorem gaussOneBit_fullDisclosure_eveMeanBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (gaussOneBitFullDisclosureTau n σ₀ c_B c_E))
        (gaussPrior σ₀) = 0 := by
  rw [gaussOneBitKernel_eq_threshold hn hσ₀ c_B (gaussOneBitFullDisclosureTau_mem_Ioo n σ₀ c_B c_E),
    gaussOneBitThreshold_fullDisclosure hn hσ₀ c_B c_E, eveBayesRiskReal_def]
  set S : EuclideanSpace ℝ (Fin n) → Bool := fun x ↦ decide (c_E < sampleMean x.ofLp)
  have hS : Measurable S := measurable_decide_lt (measurable_sampleMean_euclidean n) c_E
  have hle : bayesRisk (fun x d ↦ ENNReal.ofReal (gaussEveMeanLoss c_E x d))
      (Kernel.deterministic S hS) (gaussDataKernel n ∘ₘ gaussPrior σ₀) ≤ 0 := by
    calc bayesRisk (fun x d ↦ ENNReal.ofReal (gaussEveMeanLoss c_E x d))
          (Kernel.deterministic S hS) (gaussDataKernel n ∘ₘ gaussPrior σ₀)
        ≤ avgRisk (fun x d ↦ ENNReal.ofReal (gaussEveMeanLoss c_E x d))
            (Kernel.deterministic S hS) Kernel.id (gaussDataKernel n ∘ₘ gaussPrior σ₀) :=
          bayesRisk_le_avgRisk _ _ Kernel.id _
      _ = 0 := by
          rw [avgRisk, Kernel.id_comp]
          have hzero : ∀ x : EuclideanSpace ℝ (Fin n),
              ∫⁻ d, ENNReal.ofReal (gaussEveMeanLoss c_E x d)
                ∂(Kernel.deterministic S hS x) = 0 := fun x ↦ by
            rw [Kernel.deterministic_apply, lintegral_dirac]; simp [gaussEveMeanLoss_def, S]
          simp [hzero]
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]

/-! #### Bob's 1D Gaussian Expectations (`supp_body.tex:804-874`) -/

/-- Conditional release probability given $\theta$ (`supp_body.tex:820-827`):
$\mathbb{P}(\eta = 1 \mid \theta) = \Phi(\sqrt{n}(\theta - t_\tau))$. -/
theorem gaussOneBit_comp_dataKernel_real_true {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    ((gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n) θ).real {true} =
      cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - gaussOneBitThreshold n σ₀ c_B τ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set t := gaussOneBitThreshold n σ₀ c_B τ
  have hmeas_dec := measurable_decide_lt (measurable_sampleMean_euclidean n) t
  rw [gaussOneBitKernel_eq_threshold hn hσ₀ c_B hτ,
    Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hmeas_dec,
    map_measureReal_apply hmeas_dec (measurableSet_singleton true)]
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ decide (t < sampleMean x.ofLp)) ⁻¹' {true} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi t := by ext x; simp
  rw [hpre, ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi,
    gaussDataKernel_map_sampleMean hn θ,
    measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (by positivity : (0 : ℝ) < 1 / n))]
  congr 1; simp only [NNReal.coe_mk, one_div, Real.sqrt_inv, div_inv_eq_mul, mul_comm]

/-- Complementary-CDF form $\mathbb{P}(\eta = 1 \mid \theta) = 1 - \Phi(\sqrt{n}(t_\tau - \theta))$
matching `supp_body.tex:826`. -/
theorem gaussOneBit_comp_dataKernel_real_true_compl {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    ((gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n) θ).real {true} =
      1 - cdf (gaussianReal 0 1) (√(n : ℝ) * (gaussOneBitThreshold n σ₀ c_B τ - θ)) := by
  rw [gaussOneBit_comp_dataKernel_real_true hn hσ₀ c_B hτ θ, ← cdf_gaussianReal_zero_one_neg]
  congr 1; ring

/-- Conditional probability $\mathbb{P}(\eta = 0 \mid \theta) = \Phi(\sqrt{n}(t_\tau - \theta))$
(`supp_body.tex:851-860`). -/
theorem gaussOneBit_comp_dataKernel_real_false {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    ((gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n) θ).real {false} =
      cdf (gaussianReal 0 1) (√(n : ℝ) * (gaussOneBitThreshold n σ₀ c_B τ - θ)) := by
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true),
    gaussOneBit_comp_dataKernel_real_true_compl hn hσ₀ c_B hτ θ, sub_sub_cancel]

/-- Marginal release probability as a 1D prior expectation (`supp_body.tex:829-839`):
$\mathbb{P}(\eta = 1) = \mathbb{E}_\theta[\Phi(\sqrt{n}(\theta - t_\tau))]$. -/
theorem gaussOneBit_marginal_real_true_eq_integral {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} =
      ∫ θ, cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - gaussOneBitThreshold n σ₀ c_B τ))
        ∂(gaussPrior σ₀) := by
  rw [Measure.comp_assoc, measureReal_def,
    Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
    toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ (measurableSet_singleton true))
      (fun _ ↦ prob_le_one)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only; rw [← measureReal_def]
  exact gaussOneBit_comp_dataKernel_real_true hn hσ₀ c_B hτ θ

/-- Marginal release probability for $\eta = 0$ as a 1D prior expectation:
$\mathbb{P}(\eta = 0) = \mathbb{E}_\theta[\Phi(\sqrt{n}(t_\tau - \theta))]$. -/
theorem gaussOneBit_marginal_real_false_eq_integral {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} =
      ∫ θ, cdf (gaussianReal 0 1) (√(n : ℝ) * (gaussOneBitThreshold n σ₀ c_B τ - θ))
        ∂(gaussPrior σ₀) := by
  rw [Measure.comp_assoc, measureReal_def,
    Measure.bind_apply (measurableSet_singleton false) (Kernel.aemeasurable _),
    toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ (measurableSet_singleton false))
      (fun _ ↦ prob_le_one)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only; rw [← measureReal_def]
  exact gaussOneBit_comp_dataKernel_real_false hn hσ₀ c_B hτ θ

/-- Closed-form marginal probability $\mathbb{P}(\eta = 1) = \Phi(-t_\tau / \sqrt{v_{\bar X}})$
(`supp_body.tex:883-893`). -/
theorem gaussOneBit_marginal_real_true {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} =
      cdf (gaussianReal 0 1) (-gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) := by
  set t := gaussOneBitThreshold n σ₀ c_B τ
  rw [gaussOneBitKernel_eq_threshold hn hσ₀ c_B hτ, Measure.deterministic_comp_eq_map,
    map_measureReal_apply (measurable_decide_lt (measurable_sampleMean_euclidean n) t)
      (measurableSet_singleton true)]
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ decide (t < sampleMean x.ofLp)) ⁻¹' {true} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi t := by ext x; simp
  rw [hpre, ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi,
    gaussDataKernel_comp_prior_map_sampleMean hn σ₀,
    measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (gaussMeanPredVar_pos hn σ₀))]
  simp only [zero_sub, NNReal.coe_mk]

/-- Closed-form marginal probability $\mathbb{P}(\eta = 0) = \Phi(t_\tau / \sqrt{v_{\bar X}})$
(`supp_body.tex:895-904`). -/
theorem gaussOneBit_marginal_real_false {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} =
      cdf (gaussianReal 0 1) (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) := by
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true),
    gaussOneBit_marginal_real_true hn hσ₀ c_B hτ, ← cdf_gaussianReal_zero_one_neg]
  congr 1; ring

/-- For $\tau \in (0, 1)$, both release values $j \in \{\mathrm{false}, \mathrm{true}\}$ have
strictly positive probability in $(0, 1)$. -/
theorem gaussOneBit_marginal_real_mem_Ioo {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (j : Bool) :
    (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {j} ∈
      Set.Ioo (0 : ℝ) 1 := by
  cases j
  · rw [gaussOneBit_marginal_real_false hn hσ₀ c_B hτ]
    exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  · rw [gaussOneBit_marginal_real_true hn hσ₀ c_B hτ]
    exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Joint probability $\mathbb{P}(\theta > c_B, \eta = 1)$ (`supp_body.tex:841-850`):
$\int_{\theta > c_B} \Phi(\sqrt{n}(\theta - t_\tau))\,\pi(\mathrm{d}\theta)$. -/
theorem gaussOneBit_joint_bob_real_true {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussPrior σ₀ ⊗ₘ (gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n)).real
        (Set.Ioi c_B ×ˢ {true}) =
      ∫ θ in Set.Ioi c_B,
        cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - gaussOneBitThreshold n σ₀ c_B τ))
        ∂(gaussPrior σ₀) := by
  rw [measureReal_def,
    Measure.compProd_apply_prod measurableSet_Ioi (measurableSet_singleton true),
    toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ (measurableSet_singleton true))
      (fun _ ↦ prob_le_one)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only; rw [← measureReal_def]
  exact gaussOneBit_comp_dataKernel_real_true hn hσ₀ c_B hτ θ

/-- Joint probability $\mathbb{P}(\theta > c_B, \eta = 0)$ (`supp_body.tex:851-860`):
$\int_{\theta > c_B} \Phi(\sqrt{n}(t_\tau - \theta))\,\pi(\mathrm{d}\theta)$. -/
theorem gaussOneBit_joint_bob_real_false {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussPrior σ₀ ⊗ₘ (gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n)).real
        (Set.Ioi c_B ×ˢ {false}) =
      ∫ θ in Set.Ioi c_B,
        cdf (gaussianReal 0 1) (√(n : ℝ) * (gaussOneBitThreshold n σ₀ c_B τ - θ))
        ∂(gaussPrior σ₀) := by
  rw [measureReal_def,
    Measure.compProd_apply_prod measurableSet_Ioi (measurableSet_singleton false),
    toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ (measurableSet_singleton false))
      (fun _ ↦ prob_le_one)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only; rw [← measureReal_def]
  exact gaussOneBit_comp_dataKernel_real_false hn hσ₀ c_B hτ θ

/-- Bayes' rule for Bob under one-bit release (`supp_body.tex:862-871`):
$\mathbb{P}(\theta > c_B \mid \eta = j) =
\mathbb{P}(\theta > c_B, \eta = j) / \mathbb{P}(\eta = j)$. -/
theorem gaussOneBit_bobPosterior_eq_div {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (j : Bool) :
    (paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) j).real
        (Set.Ioi c_B) =
      (gaussPrior σ₀ ⊗ₘ (gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n)).real
          (Set.Ioi c_B ×ˢ {j}) /
        (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {j} := by
  have hj : ((gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n) ∘ₘ gaussPrior σ₀).real {j} ≠
      0 := by
    rw [← Measure.comp_assoc]
    exact (gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ j).1.ne'
  rw [paramPosterior_apply,
    bool_posterior_real_eq_div (gaussPrior σ₀) (gaussOneBitKernel n σ₀ c_B τ ∘ₖ gaussDataKernel n)
      measurableSet_Ioi hj, Measure.comp_assoc]

/-- Discrete risk decomposition for Bob under one-bit release
(`supp_body.tex:806-815`):
$R_B(\pi, q_\tau^{1\mathrm{bit}}) = \sum_{j \in \{0, 1\}} \mathbb{P}(\eta = j)\,
r(\mathbb{P}(\theta > c_B \mid \eta = j))$. -/
theorem gaussOneBit_bobBayesRiskReal_decomp (n : ℕ) (σ₀ c_B τ : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} *
        binaryBayesRiskFun
          ((paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ)
            (gaussPrior σ₀) false).real (Set.Ioi c_B)) +
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} *
        binaryBayesRiskFun
          ((paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ)
            (gaussPrior σ₀) true).real (Set.Ioi c_B)) := by
  rw [gaussBobBayesRiskReal_eq_integral, integral_bool_eq_add]

/-! #### Eve (Mean Adversary): Closed-Form Truncated-Normal Formulas
(`supp_body.tex:880-918`) -/

/-- Eve's truncated-normal posterior probability given $\eta = 1$
(`supp_body.tex:884-893`):
$\mathbb{P}(\bar X > c_E \mid \eta = 1) =
\Phi(-\max\{c_E, t_\tau\} / \sqrt{v_{\bar X}}) / \Phi(-t_\tau / \sqrt{v_{\bar X}})$. -/
theorem gaussOneBit_eveMeanPosterior_true {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) true).real
        {x | c_E < sampleMean x.ofLp} =
      cdf (gaussianReal 0 1) (-max c_E (gaussOneBitThreshold n σ₀ c_B τ) /
          √(gaussMeanPredVar n σ₀)) /
        cdf (gaussianReal 0 1) (-gaussOneBitThreshold n σ₀ c_B τ /
          √(gaussMeanPredVar n σ₀)) := by
  set t := gaussOneBitThreshold n σ₀ c_B τ
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x | c_E < sampleMean x.ofLp}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_sampleMean_euclidean n)
  have hj : (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} ≠ 0 :=
    (gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ true).1.ne'
  rw [dataPosterior_apply,
    bool_posterior_real_eq_div (gaussDataKernel n ∘ₘ gaussPrior σ₀)
      (gaussOneBitKernel n σ₀ c_B τ) hA hj,
    gaussOneBit_marginal_real_true hn hσ₀ c_B hτ]
  congr 1
  rw [gaussOneBitKernel_eq_threshold hn hσ₀ c_B hτ,
    compProd_deterministic_bool_real _ (measurable_decide_lt (measurable_sampleMean_euclidean n) t)
      hA true,
    show A ∩ (fun x : EuclideanSpace ℝ (Fin n) ↦ decide (t < sampleMean x.ofLp)) ⁻¹' {true} =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi (max c_E t) by
      ext x; simp [A, max_lt_iff],
    ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi,
    gaussDataKernel_comp_prior_map_sampleMean hn σ₀,
    measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (gaussMeanPredVar_pos hn σ₀))]
  simp only [zero_sub, NNReal.coe_mk]

/-- Eve's truncated-normal posterior probability given $\eta = 0$
(`supp_body.tex:895-905`):
$\mathbb{P}(\bar X > c_E \mid \eta = 0) =
\max\{0, \Phi(t_\tau / \sqrt{v_{\bar X}}) - \Phi(c_E / \sqrt{v_{\bar X}})\} /
\Phi(t_\tau / \sqrt{v_{\bar X}})$. -/
theorem gaussOneBit_eveMeanPosterior_false {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) false).real
        {x | c_E < sampleMean x.ofLp} =
      max 0 (cdf (gaussianReal 0 1) (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) -
          cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) /
        cdf (gaussianReal 0 1) (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) := by
  set t := gaussOneBitThreshold n σ₀ c_B τ
  set vBarX := gaussMeanPredVar n σ₀
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x | c_E < sampleMean x.ofLp}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_sampleMean_euclidean n)
  have hj : (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} ≠ 0 :=
    (gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ false).1.ne'
  rw [dataPosterior_apply,
    bool_posterior_real_eq_div (gaussDataKernel n ∘ₘ gaussPrior σ₀)
      (gaussOneBitKernel n σ₀ c_B τ) hA hj,
    gaussOneBit_marginal_real_false hn hσ₀ c_B hτ]
  congr 1
  rw [gaussOneBitKernel_eq_threshold hn hσ₀ c_B hτ,
    compProd_deterministic_bool_real _ (measurable_decide_lt (measurable_sampleMean_euclidean n) t)
      hA false,
    show A ∩ (fun x : EuclideanSpace ℝ (Fin n) ↦ decide (t < sampleMean x.ofLp)) ⁻¹' {false} =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioc c_E t by
      ext x; simp [A, Set.Ioc],
    ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioc,
    gaussDataKernel_comp_prior_map_sampleMean hn σ₀]
  have hv_pos : 0 < vBarX := gaussMeanPredVar_pos hn σ₀
  have hsqv : 0 < √vBarX := Real.sqrt_pos.mpr hv_pos
  rcases le_or_gt c_E t with hle | hlt
  · rw [measureReal_gaussianReal_eq_cdf_zero_one 0 (nnreal_mk_ne_zero hv_pos) hle
      Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self]
    simp only [sub_zero, NNReal.coe_mk]
    have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (div_le_div_of_nonneg_right hle hsqv.le)
    exact (max_eq_right (sub_nonneg.mpr hmono)).symm
  · rw [Set.Ioc_eq_empty_of_le hlt.le, measureReal_empty]
    have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (div_le_div_of_nonneg_right hlt.le hsqv.le)
    exact (max_eq_left (sub_nonpos.mpr hmono)).symm

/-- Discrete risk decomposition for Eve (mean adversary) under one-bit release
(`supp_body.tex:908-918`). -/
theorem gaussOneBit_eveMeanBayesRiskReal_decomp (n : ℕ) (σ₀ c_B c_E τ : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} *
        binaryBayesRiskFun
          ((dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ)
            (gaussPrior σ₀) false).real {x | c_E < sampleMean x.ofLp}) +
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} *
        binaryBayesRiskFun
          ((dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B τ)
            (gaussPrior σ₀) true).real {x | c_E < sampleMean x.ofLp}) := by
  rw [gaussEveMeanBayesRiskReal_eq_integral, integral_bool_eq_add]

/-- Closed-form integrated Bayes risk for Eve (mean adversary) under one-bit release
(`supp_body.tex:883-918`). -/
theorem gaussOneBit_eveMeanBayesRiskReal_closedForm {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      cdf (gaussianReal 0 1) (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) *
        binaryBayesRiskFun
          (max 0 (cdf (gaussianReal 0 1)
              (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) -
              cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) /
            cdf (gaussianReal 0 1)
              (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀))) +
      cdf (gaussianReal 0 1) (-gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) *
        binaryBayesRiskFun
          (cdf (gaussianReal 0 1)
              (-max c_E (gaussOneBitThreshold n σ₀ c_B τ) / √(gaussMeanPredVar n σ₀)) /
            cdf (gaussianReal 0 1)
              (-gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀))) := by
  rw [gaussOneBit_eveMeanBayesRiskReal_decomp,
    gaussOneBit_marginal_real_false hn hσ₀ c_B hτ,
    gaussOneBit_marginal_real_true hn hσ₀ c_B hτ,
    gaussOneBit_eveMeanPosterior_false hn hσ₀ c_B c_E hτ,
    gaussOneBit_eveMeanPosterior_true hn hσ₀ c_B c_E hτ]

/-! #### Eve (Max Adversary): Monte Carlo Estimator (`supp_body.tex:920-955`) -/

/-- Empirical conditional probability $\widehat{\mathbb{P}}(S_E = 1 \mid \eta = j)$ within the
subsample $\{\eta^{(m)} = j\}$ (`supp_body.tex:933-942`). -/
def gaussMcOneBitCondProb {M : ℕ} (ηSample indSample : Fin M → Bool) (j : Bool) : ℝ :=
  (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ ηSample m = j),
      if indSample m then (1 : ℝ) else 0) /
    ((Finset.univ.filter (fun m : Fin M ↦ ηSample m = j)).card : ℝ)

lemma gaussMcOneBitCondProb_def {M : ℕ} (ηSample indSample : Fin M → Bool) (j : Bool) :
    gaussMcOneBitCondProb ηSample indSample j =
      (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ ηSample m = j),
          if indSample m then (1 : ℝ) else 0) /
        ((Finset.univ.filter (fun m : Fin M ↦ ηSample m = j)).card : ℝ) := by rfl

theorem gaussMcOneBitCondProb_nonneg {M : ℕ} (ηSample indSample : Fin M → Bool) (j : Bool) :
    0 ≤ gaussMcOneBitCondProb ηSample indSample j := by
  rw [gaussMcOneBitCondProb_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _)

theorem gaussMcOneBitCondProb_le_one {M : ℕ} (ηSample indSample : Fin M → Bool) (j : Bool) :
    gaussMcOneBitCondProb ηSample indSample j ≤ 1 := by
  rw [gaussMcOneBitCondProb_def]
  set s := Finset.univ.filter (fun m : Fin M ↦ ηSample m = j)
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · simp [h0]
  · have hsum_le : (∑ m ∈ s, if indSample m then (1 : ℝ) else 0) ≤ (s.card : ℝ) := by
      calc (∑ m ∈ s, if indSample m then (1 : ℝ) else 0)
          ≤ ∑ _m ∈ s, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by split_ifs <;> norm_num
        _ = (s.card : ℝ) := by simp
    exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr hsum_le

/-- Empirical marginal frequency $\widehat{\mathbb{P}}(\eta = j)$
(`supp_body.tex:946-955`). -/
def gaussMcOneBitMargProb {M : ℕ} (ηSample : Fin M → Bool) (j : Bool) : ℝ :=
  ((Finset.univ.filter (fun m : Fin M ↦ ηSample m = j)).card : ℝ) / (M : ℝ)

lemma gaussMcOneBitMargProb_def {M : ℕ} (ηSample : Fin M → Bool) (j : Bool) :
    gaussMcOneBitMargProb ηSample j =
      ((Finset.univ.filter (fun m : Fin M ↦ ηSample m = j)).card : ℝ) / (M : ℝ) := by rfl

theorem gaussMcOneBitMargProb_nonneg {M : ℕ} (ηSample : Fin M → Bool) (j : Bool) :
    0 ≤ gaussMcOneBitMargProb ηSample j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem gaussMcOneBitMargProb_add {M : ℕ} (hM : 0 < M) (ηSample : Fin M → Bool) :
    gaussMcOneBitMargProb ηSample false + gaussMcOneBitMargProb ηSample true = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [gaussMcOneBitMargProb_def, gaussMcOneBitMargProb_def, ← add_div]
  have hdisj : Disjoint
      (Finset.univ.filter (fun m : Fin M ↦ ηSample m = false))
      (Finset.univ.filter (fun m : Fin M ↦ ηSample m = true)) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
  have hunion :
      (Finset.univ.filter (fun m : Fin M ↦ ηSample m = false)) ∪
        (Finset.univ.filter (fun m : Fin M ↦ ηSample m = true)) = Finset.univ := by
    ext m; simp
  have hcard :
      (Finset.univ.filter (fun m : Fin M ↦ ηSample m = false)).card +
        (Finset.univ.filter (fun m : Fin M ↦ ηSample m = true)).card = M := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcast :
      ((Finset.univ.filter (fun m : Fin M ↦ ηSample m = false)).card : ℝ) +
        ((Finset.univ.filter (fun m : Fin M ↦ ηSample m = true)).card : ℝ) = (M : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, div_self hM_pos.ne']

/-- Monte Carlo one-bit risk estimator for Eve against the sample maximum
(`supp_body.tex:946-955`):
$\widehat R_E = \sum_{j=0}^1 \widehat{\mathbb{P}}(\eta = j)\,
r(\widehat{\mathbb{P}}(\max_i X_i > c_E \mid \eta = j))$. -/
def gaussMcOneBitRisk {M : ℕ} (ηSample indSample : Fin M → Bool) : ℝ :=
  gaussMcOneBitMargProb ηSample false *
      binaryBayesRiskFun (gaussMcOneBitCondProb ηSample indSample false) +
    gaussMcOneBitMargProb ηSample true *
      binaryBayesRiskFun (gaussMcOneBitCondProb ηSample indSample true)

lemma gaussMcOneBitRisk_def {M : ℕ} (ηSample indSample : Fin M → Bool) :
    gaussMcOneBitRisk ηSample indSample =
      gaussMcOneBitMargProb ηSample false *
          binaryBayesRiskFun (gaussMcOneBitCondProb ηSample indSample false) +
        gaussMcOneBitMargProb ηSample true *
          binaryBayesRiskFun (gaussMcOneBitCondProb ηSample indSample true) := by rfl

theorem gaussMcOneBitRisk_bounds {M : ℕ} (hM : 0 < M) (ηSample indSample : Fin M → Bool) :
    0 ≤ gaussMcOneBitRisk ηSample indSample ∧ gaussMcOneBitRisk ηSample indSample ≤ 1 / 2 := by
  rw [gaussMcOneBitRisk_def]
  refine ⟨add_nonneg
      (mul_nonneg (gaussMcOneBitMargProb_nonneg ηSample false)
        (binaryBayesRiskFun_nonneg (gaussMcOneBitCondProb_nonneg ηSample indSample false)
          (gaussMcOneBitCondProb_le_one ηSample indSample false)))
      (mul_nonneg (gaussMcOneBitMargProb_nonneg ηSample true)
        (binaryBayesRiskFun_nonneg (gaussMcOneBitCondProb_nonneg ηSample indSample true)
          (gaussMcOneBitCondProb_le_one ηSample indSample true))), ?_⟩
  calc gaussMcOneBitMargProb ηSample false *
          binaryBayesRiskFun (gaussMcOneBitCondProb ηSample indSample false) +
        gaussMcOneBitMargProb ηSample true *
          binaryBayesRiskFun (gaussMcOneBitCondProb ηSample indSample true)
      ≤ gaussMcOneBitMargProb ηSample false * (1 / 2) +
          gaussMcOneBitMargProb ηSample true * (1 / 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (binaryBayesRiskFun_le_half _)
            (gaussMcOneBitMargProb_nonneg ηSample false))
          (mul_le_mul_of_nonneg_left (binaryBayesRiskFun_le_half _)
            (gaussMcOneBitMargProb_nonneg ηSample true))
    _ = (gaussMcOneBitMargProb ηSample false + gaussMcOneBitMargProb ηSample true) * (1 / 2) := by
        ring
    _ = 1 / 2 := by rw [gaussMcOneBitMargProb_add hM ηSample, one_mul]

/-! #### Exact $\tau \leftrightarrow 1 - \tau$ Symmetry at $c_B = c_E = 0$
(Section S7, `supp_body.tex:795-801`; Section S11, `supp_body.tex:1220-1236`;
Section 5, `sections/gaussian_example_v5.tex:138`) -/

/-- Threshold antisymmetry at $c_B = 0$: $t_{1 - \tau} = -t_\tau$ for $\tau \in (0, 1)$. -/
theorem gaussOneBitThreshold_zero_one_sub (n : ℕ) (σ₀ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    gaussOneBitThreshold n σ₀ 0 (1 - τ) = -gaussOneBitThreshold n σ₀ 0 τ := by
  rw [gaussOneBitThreshold_def, gaussOneBitThreshold_def,
    show 1 - (1 - τ) = τ by ring, quantile_gaussianReal_zero_one_one_sub hτ]; ring

private lemma gaussPrior_integral_Ioi_neg {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (f : ℝ → ℝ)
    (hf : Continuous f) (hbd : ∀ θ, |f θ| ≤ 1) :
    ∫ θ in Set.Ioi (0 : ℝ), f (-θ) ∂(gaussPrior σ₀) =
      (∫ θ, f θ ∂(gaussPrior σ₀)) - ∫ θ in Set.Ioi (0 : ℝ), f θ ∂(gaussPrior σ₀) := by
  have hv_ne := nnreal_mk_ne_zero (sq_pos_of_pos hσ₀)
  have hmap : (gaussPrior σ₀).map (fun θ : ℝ ↦ -θ) = gaussPrior σ₀ := by
    rw [gaussPrior_def]; simpa using gaussianReal_map_neg (μ := (0 : ℝ))
      (v := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))
  have hint : Integrable f (gaussPrior σ₀) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by simpa using hbd θ)
  have hneg_ioi : ∫ θ in Set.Ioi (0 : ℝ), f (-θ) ∂(gaussPrior σ₀) =
      ∫ θ in Set.Iio (0 : ℝ), f θ ∂(gaussPrior σ₀) := by
    have hpre : (fun θ : ℝ ↦ -θ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext θ; simp
    have h1 := setIntegral_map (s := Set.Iio (0 : ℝ)) measurableSet_Iio hf.aestronglyMeasurable
      measurable_neg.aemeasurable (μ := gaussPrior σ₀)
    rw [hmap, hpre] at h1; exact h1.symm
  have hzero : gaussPrior σ₀ {(0 : ℝ)} = 0 := by
    rw [gaussPrior_def]; exact gaussianReal_singleton_zero hv_ne 0
  have huniv : ∫ θ in (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)), f θ ∂(gaussPrior σ₀) =
      ∫ θ, f θ ∂(gaussPrior σ₀) := by
    rw [← integral_indicator (measurableSet_Iio.union measurableSet_Ioi)]
    refine integral_congr_ae ?_
    have hmem : ∀ᵐ θ ∂(gaussPrior σ₀), θ ∈ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
      rw [ae_iff, show {θ : ℝ | ¬ θ ∈ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)} = {(0 : ℝ)} by
        ext θ; simp [le_antisymm_iff]]
      exact hzero
    filter_upwards [hmem] with θ hθ
    exact Set.indicator_of_mem hθ f
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hadd := setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn
  rw [huniv] at hadd; linarith [hneg_ioi, hadd]

/-- Bob's exact $\tau \leftrightarrow 1 - \tau$ symmetry at $c_B = 0$
(Section S7, `supp_body.tex:795-801`; Section S11, `supp_body.tex:1220-1236`;
Section 5, `sections/gaussian_example_v5.tex:138`):
$R_B(\pi, q_{1 - \tau}^{1\mathrm{bit}}) = R_B(\pi, q_\tau^{1\mathrm{bit}})$
for $\tau \in (0, 1)$. -/
theorem gaussOneBit_bobBayesRiskReal_symm {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    bobBayesRiskReal (gaussBobLoss 0) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ 0 (1 - τ)) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss 0) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ 0 τ) (gaussPrior σ₀) := by
  have hτ' : 1 - τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  set t := gaussOneBitThreshold n σ₀ 0 τ
  have ht' : gaussOneBitThreshold n σ₀ 0 (1 - τ) = -t :=
    gaussOneBitThreshold_zero_one_sub n σ₀ hτ
  have hp_f' : (gaussOneBitKernel n σ₀ 0 (1 - τ) ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real
      {false} =
      (gaussOneBitKernel n σ₀ 0 τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} := by
    rw [gaussOneBit_marginal_real_false hn hσ₀ 0 hτ', gaussOneBit_marginal_real_true hn hσ₀ 0 hτ,
      ht']
  have hp_t' : (gaussOneBitKernel n σ₀ 0 (1 - τ) ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real
      {true} =
      (gaussOneBitKernel n σ₀ 0 τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} := by
    rw [gaussOneBit_marginal_real_true hn hσ₀ 0 hτ', gaussOneBit_marginal_real_false hn hσ₀ 0 hτ,
      ht', neg_neg]
  have hp_t_ne : (gaussOneBitKernel n σ₀ 0 τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real
      {true} ≠ 0 := (gaussOneBit_marginal_real_mem_Ioo hn hσ₀ 0 hτ true).1.ne'
  have hp_f_ne : (gaussOneBitKernel n σ₀ 0 τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real
      {false} ≠ 0 := (gaussOneBit_marginal_real_mem_Ioo hn hσ₀ 0 hτ false).1.ne'
  have hpost_f' :
      (paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ 0 (1 - τ))
          (gaussPrior σ₀) false).real (Set.Ioi 0) =
        1 - (paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ 0 τ)
          (gaussPrior σ₀) true).real (Set.Ioi 0) := by
    rw [gaussOneBit_bobPosterior_eq_div hn hσ₀ 0 hτ' false,
      gaussOneBit_bobPosterior_eq_div hn hσ₀ 0 hτ true,
      hp_f', gaussOneBit_joint_bob_real_false hn hσ₀ 0 hτ',
      gaussOneBit_joint_bob_real_true hn hσ₀ 0 hτ, ht']
    have hnum : ∫ θ in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (√(n : ℝ) * (-t - θ))
          ∂(gaussPrior σ₀) =
        (gaussOneBitKernel n σ₀ 0 τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} -
          ∫ θ in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - t))
            ∂(gaussPrior σ₀) := by
      rw [show (fun θ : ℝ ↦ cdf (gaussianReal 0 1) (√(n : ℝ) * (-t - θ))) =
          fun θ : ℝ ↦ cdf (gaussianReal 0 1) (√(n : ℝ) * (-θ - t)) by funext θ; congr 1; ring,
        gaussOneBit_marginal_real_true_eq_integral hn hσ₀ 0 hτ]
      exact gaussPrior_integral_Ioi_neg hσ₀
        (fun θ ↦ cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - t)))
        (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop))
        (fun θ ↦ by rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    rw [hnum, sub_div, div_self hp_t_ne]
  have hpost_t' :
      (paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ 0 (1 - τ))
          (gaussPrior σ₀) true).real (Set.Ioi 0) =
        1 - (paramPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ 0 τ)
          (gaussPrior σ₀) false).real (Set.Ioi 0) := by
    rw [gaussOneBit_bobPosterior_eq_div hn hσ₀ 0 hτ' true,
      gaussOneBit_bobPosterior_eq_div hn hσ₀ 0 hτ false,
      hp_t', gaussOneBit_joint_bob_real_true hn hσ₀ 0 hτ',
      gaussOneBit_joint_bob_real_false hn hσ₀ 0 hτ, ht']
    have hnum : ∫ θ in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - -t))
          ∂(gaussPrior σ₀) =
        (gaussOneBitKernel n σ₀ 0 τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} -
          ∫ θ in Set.Ioi (0 : ℝ), cdf (gaussianReal 0 1) (√(n : ℝ) * (t - θ))
            ∂(gaussPrior σ₀) := by
      rw [show (fun θ : ℝ ↦ cdf (gaussianReal 0 1) (√(n : ℝ) * (θ - -t))) =
          fun θ : ℝ ↦ cdf (gaussianReal 0 1) (√(n : ℝ) * (t - (-θ))) by funext θ; congr 1; ring,
        gaussOneBit_marginal_real_false_eq_integral hn hσ₀ 0 hτ]
      exact gaussPrior_integral_Ioi_neg hσ₀
        (fun θ ↦ cdf (gaussianReal 0 1) (√(n : ℝ) * (t - θ)))
        (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop))
        (fun θ ↦ by rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    rw [hnum, sub_div, div_self hp_f_ne]
  rw [gaussOneBit_bobBayesRiskReal_decomp, gaussOneBit_bobBayesRiskReal_decomp,
    hp_f', hp_t', hpost_f', hpost_t', binaryBayesRiskFun_symm, binaryBayesRiskFun_symm, add_comm]

/-- Eve's exact $\tau \leftrightarrow 1 - \tau$ symmetry against the sample mean at
$c_B = c_E = 0$ (Section S7, `supp_body.tex:795-801`; Section S11,
`supp_body.tex:1220-1236`; Section 5, `sections/gaussian_example_v5.tex:138`):
$R_E(\pi, q_{1 - \tau}^{1\mathrm{bit}}) = R_E(\pi, q_\tau^{1\mathrm{bit}})$
for $\tau \in (0, 1)$. -/
theorem gaussOneBit_eveMeanBayesRiskReal_symm {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    eveBayesRiskReal (gaussEveMeanLoss 0) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ 0 (1 - τ)) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss 0) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ 0 τ) (gaussPrior σ₀) := by
  have hτ' : 1 - τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  set t := gaussOneBitThreshold n σ₀ 0 τ
  set s := √(gaussMeanPredVar n σ₀)
  have hs : 0 < s := Real.sqrt_pos.mpr (gaussMeanPredVar_pos hn σ₀)
  have ht' : gaussOneBitThreshold n σ₀ 0 (1 - τ) = -t :=
    gaussOneBitThreshold_zero_one_sub n σ₀ hτ
  have hswap : ∀ x : ℝ,
      max 0 (cdf (gaussianReal 0 1) (-x / s) - cdf (gaussianReal 0 1) (0 / s)) /
          cdf (gaussianReal 0 1) (-x / s) =
        1 - cdf (gaussianReal 0 1) (-max 0 x / s) / cdf (gaussianReal 0 1) (-x / s) := fun x ↦ by
    have hpos : cdf (gaussianReal 0 1) (-x / s) ≠ 0 :=
      (cdf_gaussianReal_pos 0 one_ne_zero _).ne'
    rw [zero_div, cdf_gaussianReal_self 0 one_ne_zero]
    rcases le_or_gt 0 x with hx | hx
    · have hle : cdf (gaussianReal 0 1) (-x / s) ≤ 1 / 2 := by
        rw [← cdf_gaussianReal_self (0 : ℝ) one_ne_zero]
        exact (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hs.le)
      rw [max_eq_right hx, max_eq_left (sub_nonpos.mpr hle), zero_div, div_self hpos, sub_self]
    · have hge : 1 / 2 ≤ cdf (gaussianReal 0 1) (-x / s) := by
        rw [← cdf_gaussianReal_self (0 : ℝ) one_ne_zero]
        exact (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (div_nonneg (neg_nonneg.mpr hx.le) hs.le)
      rw [max_eq_left hx.le, neg_zero, zero_div, cdf_gaussianReal_self 0 one_ne_zero,
        max_eq_right (sub_nonneg.mpr hge), sub_div, div_self hpos]
  rw [gaussOneBit_eveMeanBayesRiskReal_closedForm hn hσ₀ 0 0 hτ',
    gaussOneBit_eveMeanBayesRiskReal_closedForm hn hσ₀ 0 0 hτ, ht']
  have h1 := hswap t
  have h2 := hswap (-t); rw [neg_neg] at h2
  have h2' : cdf (gaussianReal 0 1) (-max 0 (-t) / s) / cdf (gaussianReal 0 1) (t / s) =
      1 - max 0 (cdf (gaussianReal 0 1) (t / s) - cdf (gaussianReal 0 1) (0 / s)) /
        cdf (gaussianReal 0 1) (t / s) := by linarith [h2]
  rw [neg_neg, h1, h2', binaryBayesRiskFun_symm, binaryBayesRiskFun_symm, add_comm]

/-- Alice's exact $\tau \leftrightarrow 1 - \tau$ symmetry against the sample mean at
$c_B = c_E = 0$ (Section S7, `supp_body.tex:795-801`; Section S11,
`supp_body.tex:1220-1236`; Section 5, `sections/gaussian_example_v5.tex:138`):
$R_A(\pi, q_{1 - \tau}^{1\mathrm{bit}}) = R_A(\pi, q_\tau^{1\mathrm{bit}})$
for $\tau \in (0, 1)$. -/
theorem gaussOneBit_aliceMeanBayesRiskReal_symm {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ) :
    aliceBayesRiskReal (gaussBobLoss 0) (gaussEveMeanLoss 0) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ 0 (1 - τ)) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss 0) (gaussEveMeanLoss 0) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ 0 τ) lam (gaussPrior σ₀) := by
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def,
    gaussOneBit_bobBayesRiskReal_symm hn hσ₀ hτ,
    gaussOneBit_eveMeanBayesRiskReal_symm hn hσ₀ hτ]

end Case6OneBitRelease

end Papers.arxiv_2603_04199
