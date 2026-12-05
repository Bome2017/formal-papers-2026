module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.DoublingCovariancePower
public import Papers.arxiv_2610_13916.LearningSampleRate

/-!
# Noisy Doubling Map Learning Assumptions and Instantiated KRR Rates

This module completes the noisy doubling map case study from Section 4
(`learning_guarantees.tex:134-155`) and Appendix B.4 (`expanding_map.tex:381-478`) of Kachaiev,
Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`):

1. **Learning problem assumptions (`krrLearningAssumptions_noisyDoubling`)**:
   verifies `KRRLearningAssumptions` for `noisyDoublingKernel doublingNoiseScale` and
   `PeriodicSobolevRKHS` on `[0, 1)` with source exponent `r ∈ [1/2, 1]`, capacity parameters
   `B = 5`, `b = 2` (`p = 1/2`), target `doublingTargetRKHS`, and source vector
   `doublingSourceRKHS r`.
2. **Joint non-vacuity (`noisyDoubling_krr_joint_witness`)**:
   instantiates all three assumption blocks together with a canonical stationary trajectory law
   `markovChainLaw volume (noisyDoublingKernel doublingNoiseScale)`.
3. **Instantiated KRR guarantees (`measureReal_excessRisk_trajKRREstimator_gt_le_noisyDoubling`,
   `exists_rpow_schedule_measureReal_excessRisk_gt_le_noisyDoubling`,
   `exists_rpow_schedule_le_measureReal_excessRisk_le_noisyDoubling`)**:
   applies `prop:krr-error-bound` and `thm:final-sample-rate` with explicit constants
   `ρ = 1/4`, `τ_rel = 4/3`, `M = 1`, `σ = 1/2`, `B = 5`, `b = 2`, and
   `ρ_α = (1/4)(8/5)^{α/2}` (or `1 / √10` at `α = 1`), yielding excess-risk rate
   `T^{-2r/(2r + 1/2)}`.

## Source correspondence

- `learning_guarantees.tex:134-155`, `expanding_map.tex:381-478`:
  `krrLearningAssumptions_noisyDoubling`, `noisyDoubling_krr_joint_witness`,
  `measureReal_norm_trajKRREstimator_sub_gt_le_noisyDoubling`,
  `measureReal_excessRisk_trajKRREstimator_gt_le_noisyDoubling`,
  `le_measureReal_excessRisk_trajKRREstimator_le_noisyDoubling`,
  `exists_rpow_schedule_measureReal_excessRisk_gt_le_noisyDoubling`,
  `exists_rpow_schedule_le_measureReal_excessRisk_le_noisyDoubling`,
  `measureReal_excessRisk_rpow_schedule_eventually_gt_le_noisyDoubling_of_half_lt`,
  `measureReal_excessRisk_rpow_schedule_eventually_gt_le_noisyDoubling_one`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Source condition, polynomial capacity decay, and joint non-vacuity -/

section DoublingLearningAssumptions

/-- **Assumption 4.3 (`ass:learning-problem`) for the noisy doubling map**
(`expanding_map.tex:381-429`, `learning_guarantees.tex:134-155`): for every $r \in [1/2, 1]$,
`PeriodicSobolevRKHS` and `noisyDoublingKernel doublingNoiseScale` satisfy `KRRLearningAssumptions`
with $B = 5$, $b = 2$ ($p = 1/2$), target $w_\star = \mathrm{doublingTargetRKHS}$, and source
vector $g_\star = \mathrm{doublingSourceRKHS}\,r$. -/
theorem krrLearningAssumptions_noisyDoubling {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    KRRLearningAssumptions PeriodicSobolevRKHS (noisyDoublingKernel doublingNoiseScale) volume
      Subtype.val r 5 2 doublingTargetRKHS (doublingSourceRKHS r) where
  r_ge_half := hr0
  r_le_one := hr1
  source_eq :=
    (periodicSobolevCovOp_def ▸ posOpPow_periodicSobolevCovOp_doublingSourceRKHS hr0).symm
  wellSpecified := .of_forall fun x ↦ by
    rw [oneStepTarget_apply, ← doublingRegression_def, doublingTargetRKHS_eq_doublingRegression]
  B_pos := by norm_num
  b_gt_one := by norm_num
  singularValue_le j := by
    simpa only [← periodicSobolevCovOp_def,
      show (-(2 : ℝ)) = (-2 : ℝ) by norm_num] using singularValue_periodicSobolevCovOp_le j

/-- **Joint non-vacuity witness (`expanding_map.tex:469-478`)**: on the canonical trajectory space
`ℕ → Set.Ico (0 : ℝ) 1` equipped with
`markovChainLaw volume (noisyDoublingKernel doublingNoiseScale)`, the Markov-chain, feature-map
($\alpha = 1$), and learning-problem ($r = 1$) assumptions hold simultaneously together with
`HasLaw`. -/
theorem noisyDoubling_krr_joint_witness :
    KRRMarkovAssumptions (noisyDoublingKernel doublingNoiseScale) volume Subtype.val 1 (1 / 2) ∧
      KRRFeatureAssumptions PeriodicSobolevRKHS (noisyDoublingKernel doublingNoiseScale) volume
        sobolevFeatureBound 1 (1 / Real.sqrt 10) (fourierScaleConst covKernelTorusWeight 1) ∧
      KRRLearningAssumptions PeriodicSobolevRKHS (noisyDoublingKernel doublingNoiseScale) volume
        Subtype.val 1 5 2 doublingTargetRKHS (doublingSourceRKHS 1) ∧
      HasLaw (fun (ω : ℕ → Set.Ico (0 : ℝ) 1) n ↦ ω n)
        (markovChainLaw volume (noisyDoublingKernel doublingNoiseScale))
        (markovChainLaw volume (noisyDoublingKernel doublingNoiseScale)) :=
  ⟨krrMarkovAssumptions_noisyDoubling,
    krrFeatureAssumptions_noisyDoubling_one,
    krrLearningAssumptions_noisyDoubling (by norm_num) le_rfl,
    ⟨aemeasurable_id, Measure.map_id⟩⟩

end DoublingLearningAssumptions

/-! ### 2. Instantiated finite-sample and asymptotic KRR bounds for the noisy doubling map -/

section DoublingLearningRates

/-- **Non-asymptotic $L^2(\pi)$ error bound (`prop:krr-error-bound`) for the noisy doubling map**:
for any $\alpha \in (1/2, 1]$ and $r \in [1/2, 1]$, whenever
$T \ge \max(1, \mathrm{krrSampleLowerBound})$ with $\tau_{\mathrm{rel}} = 4/3$, $M = 1$,
$\sigma = 1/2$, and $\rho_\alpha = \frac{1}{4}(8/5)^{\alpha/2}$, the KRR trajectory estimator
satisfies the explicit finite-sample $L^2([0, 1))$ error bound with probability at least
$1 - \delta$. -/
theorem measureReal_norm_trajKRREstimator_sub_gt_le_noisyDoubling
    {Ω : Type*} [MeasurableSpace Ω] {α r : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1)
    (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound sobolevFeatureBound ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2))
          (fourierScaleConst covKernelTorusWeight α) α (4 / 3 : ℝ)
          (periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam) lam δ ≤
        (T : ℝ)) :
    let effDim := periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam
    let L_δ := Real.log (8 / δ)
    let hf_star := memLp_oneStepTarget
      (invariant_noisyDoublingKernel_volume doublingNoiseScale_pos) measurable_subtype_coe
      krrMarkovAssumptions_noisyDoubling.memLp_resp
    μ.real {ω |
      krrErrorBound r ‖doublingSourceRKHS r‖ (1 / 2) sobolevFeatureBound (4 / 3) effDim lam 1
          L_δ T <
        ‖rkhsToL2 PeriodicSobolevRKHS volume
            (trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
          hf_star.toLp (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val)‖} ≤
      δ := by
  have hbound := measureReal_norm_trajKRREstimator_sub_gt_le PeriodicSobolevRKHS
    krrMarkovAssumptions_noisyDoubling (krrFeatureAssumptions_noisyDoubling hα_lo hα1)
    (krrLearningAssumptions_noisyDoubling hr0 hr1) hY hT hlam hδ0 hδ1 ?_
  · simpa only [markovRelaxationTime_noisyDoubling, ← periodicSobolevCovOp_def] using hbound
  · simpa only [markovRelaxationTime_noisyDoubling, ← periodicSobolevCovOp_def] using hT_lb

/-- **Non-asymptotic excess-risk tail bound (`prop:krr-error-bound`) for the noisy doubling map**.
-/
theorem measureReal_excessRisk_trajKRREstimator_gt_le_noisyDoubling
    {Ω : Type*} [MeasurableSpace Ω] {α r : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1)
    (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound sobolevFeatureBound ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2))
          (fourierScaleConst covKernelTorusWeight α) α (4 / 3 : ℝ)
          (periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam) lam δ ≤
        (T : ℝ)) :
    let effDim := periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam
    let L_δ := Real.log (8 / δ)
    μ.real {ω |
      krrErrorBound r ‖doublingSourceRKHS r‖ (1 / 2) sobolevFeatureBound (4 / 3) effDim lam 1
          L_δ T ^ 2 <
        populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
            ⇑(trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
          populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
            (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val)} ≤ δ := by
  have hbound := measureReal_excessRisk_trajKRREstimator_gt_le PeriodicSobolevRKHS
    krrMarkovAssumptions_noisyDoubling (krrFeatureAssumptions_noisyDoubling hα_lo hα1)
    (krrLearningAssumptions_noisyDoubling hr0 hr1) hY hT hlam hδ0 hδ1 ?_
  · simpa only [markovRelaxationTime_noisyDoubling, ← periodicSobolevCovOp_def] using hbound
  · simpa only [markovRelaxationTime_noisyDoubling, ← periodicSobolevCovOp_def] using hT_lb

/-- Complementary high-probability excess-risk form ($1 - \delta \le \mathbb{P}(\dots)$) of
`measureReal_excessRisk_trajKRREstimator_gt_le_noisyDoubling`. -/
theorem le_measureReal_excessRisk_trajKRREstimator_le_noisyDoubling
    {Ω : Type*} [MeasurableSpace Ω] {α r : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1)
    (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound sobolevFeatureBound ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2))
          (fourierScaleConst covKernelTorusWeight α) α (4 / 3 : ℝ)
          (periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam) lam δ ≤
        (T : ℝ)) :
    let effDim := periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam
    let L_δ := Real.log (8 / δ)
    1 - δ ≤ μ.real {ω |
      populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
          ⇑(trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
        populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
          (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val) ≤
      krrErrorBound r ‖doublingSourceRKHS r‖ (1 / 2) sobolevFeatureBound (4 / 3) effDim lam 1
        L_δ T ^ 2} := by
  have hbound := le_measureReal_excessRisk_trajKRREstimator_le PeriodicSobolevRKHS
    krrMarkovAssumptions_noisyDoubling (krrFeatureAssumptions_noisyDoubling hα_lo hα1)
    (krrLearningAssumptions_noisyDoubling hr0 hr1) hY hT hlam hδ0 hδ1 ?_
  · simpa only [markovRelaxationTime_noisyDoubling, ← periodicSobolevCovOp_def] using hbound
  · simpa only [markovRelaxationTime_noisyDoubling, ← periodicSobolevCovOp_def] using hT_lb

/-- **Theorem 4.4 (`thm:final-sample-rate`) instantiated on the noisy doubling map**
(`learning_guarantees.tex:134-155`, `expanding_map.tex:469-478`): for every $r \in [1/2, 1]$ and
$\delta \in (0, 1)$, there exist $c_\lambda > 0$ and $T_0 \ge 1$ such that for all $T \ge T_0$
with regularization schedule $\lambda_T = c_\lambda T^{-1/(2r + 1/2)}$, the trajectory KRR
excess risk is at most $C_{\mathrm{rate}} \log(8/\delta)^2 T^{-2r/(2r + 1/2)}$ except on an event
of probability at most $\delta$. -/
theorem exists_rpow_schedule_measureReal_excessRisk_gt_le_noisyDoubling
    {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p : ℝ := 1 / 2
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let C_rate := krrSampleRateConst r ‖doublingSourceRKHS r‖ (1 / 2) sobolevFeatureBound
          (4 / 3) 1 5 2 c_lam c_lam
        μ.real {ω |
          C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) <
            populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
                ⇑(trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
              populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
                (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val)} ≤ δ := by
  simpa only [one_div, markovRelaxationTime_noisyDoubling] using
    exists_rpow_schedule_measureReal_excessRisk_gt_le PeriodicSobolevRKHS
      krrMarkovAssumptions_noisyDoubling krrFeatureAssumptions_noisyDoubling_one
      (krrLearningAssumptions_noisyDoubling hr0 hr1) hY hδ0 hδ1

/-- Complementary high-probability excess-risk form ($1 - \delta \le \mathbb{P}(\dots)$) of
`exists_rpow_schedule_measureReal_excessRisk_gt_le_noisyDoubling`. -/
theorem exists_rpow_schedule_le_measureReal_excessRisk_le_noisyDoubling
    {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c_lam : ℝ, 0 < c_lam ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p : ℝ := 1 / 2
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let C_rate := krrSampleRateConst r ‖doublingSourceRKHS r‖ (1 / 2) sobolevFeatureBound
          (4 / 3) 1 5 2 c_lam c_lam
        1 - δ ≤ μ.real {ω |
          populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
              ⇑(trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
            populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
              (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val) ≤
          C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p)))} := by
  simpa only [one_div, markovRelaxationTime_noisyDoubling] using
    exists_rpow_schedule_le_measureReal_excessRisk_le PeriodicSobolevRKHS
      krrMarkovAssumptions_noisyDoubling krrFeatureAssumptions_noisyDoubling_one
      (krrLearningAssumptions_noisyDoubling hr0 hr1) hY hδ0 hδ1

/-- **Arbitrary-scale asymptotic rate for $1/2 < r \le 1$ on the noisy doubling map**: for any
fixed $c_\lambda > 0$, all sufficiently large horizons $T \ge T_0$ satisfy the excess-risk rate
$C_{\mathrm{rate}} \log(8/\delta)^2 T^{-2r/(2r + 1/2)}$ with probability at least $1 - \delta$. -/
theorem measureReal_excessRisk_rpow_schedule_eventually_gt_le_noisyDoubling_of_half_lt
    {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr_gt : 1 / 2 < r) (hr1 : r ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {δ c_lam : ℝ} (hc_lam : 0 < c_lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let p : ℝ := 1 / 2
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(1 / (2 * r + p)))
      ∀ hlam : 0 < lam,
        let C_rate := krrSampleRateConst r ‖doublingSourceRKHS r‖ (1 / 2) sobolevFeatureBound
          (4 / 3) 1 5 2 c_lam c_lam
        μ.real {ω |
          C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(2 * r / (2 * r + p))) <
            populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
                ⇑(trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
              populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
                (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val)} ≤ δ := by
  simpa only [one_div, markovRelaxationTime_noisyDoubling] using
    measureReal_excessRisk_rpow_schedule_eventually_gt_le_of_half_lt PeriodicSobolevRKHS
      krrMarkovAssumptions_noisyDoubling krrFeatureAssumptions_noisyDoubling_one
      (krrLearningAssumptions_noisyDoubling hr_gt.le hr1) hr_gt hY hc_lam hδ0 hδ1

/-- **Endpoint $r = 1$ optimal rate $T^{-4/5}$ (`learning_guarantees.tex:134-155`)** on the noisy
doubling map: for any $c_\lambda > 0$ and $\delta \in (0, 1)$, sufficiently large horizons achieve
excess risk at most $C_{\mathrm{rate}} \log(8/\delta)^2 T^{-4/5}$ with probability at least
$1 - \delta$. -/
theorem measureReal_excessRisk_rpow_schedule_eventually_gt_le_noisyDoubling_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → Set.Ico (0 : ℝ) 1}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw (volume : Measure (Set.Ico (0 : ℝ) 1))
        (noisyDoublingKernel doublingNoiseScale)) μ)
    {δ c_lam : ℝ} (hc_lam : 0 < c_lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ) (_hT : T₀ ≤ T),
      let lam : ℝ := c_lam * (T : ℝ) ^ (-(2 / 5 : ℝ))
      ∀ hlam : 0 < lam,
        let C_rate := krrSampleRateConst 1 ‖doublingSourceRKHS 1‖ (1 / 2) sobolevFeatureBound
          (4 / 3) 1 5 2 c_lam c_lam
        μ.real {ω |
          C_rate * Real.log (8 / δ) ^ 2 * (T : ℝ) ^ (-(4 / 5 : ℝ)) <
            populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
                ⇑(trajKRREstimator PeriodicSobolevRKHS (fun n ↦ Y n ω) Subtype.val T hlam) -
              populationRisk (noisyDoublingKernel doublingNoiseScale) volume Subtype.val
                (oneStepTarget (noisyDoublingKernel doublingNoiseScale) Subtype.val)} ≤ δ := by
  have hexp1 : (-(1 / (2 * (1 : ℝ) + 1 / 2)) : ℝ) = -(2 / 5 : ℝ) := by norm_num
  have hexp2 : (-(2 * (1 : ℝ) / (2 * (1 : ℝ) + 1 / 2)) : ℝ) = -(4 / 5 : ℝ) := by norm_num
  simpa only [hexp1, hexp2] using
    measureReal_excessRisk_rpow_schedule_eventually_gt_le_noisyDoubling_of_half_lt
      (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hY hc_lam hδ0 hδ1

end DoublingLearningRates

end Papers.arxiv_2610_13916
