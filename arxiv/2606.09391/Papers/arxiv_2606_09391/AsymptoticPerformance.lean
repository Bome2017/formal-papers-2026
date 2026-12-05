module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristos Tyralis, Georgia Papacharalampous,
   "Kling-Gupta linear regression", arXiv:2606.09391, https://arxiv.org/abs/2606.09391. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09391.AsymptoticEstimators
public import Papers.arxiv_2606_09391.TrainingPerformance

/-!
# Infinite-Sample Training Performance and Asymptotic Trade-Offs

Asymptotic training-set performance limits, structural trade-off inequalities, negative-efficiency
thresholds, and exact equality of infinite-training-set and independent test-set limits for
ordinary least squares (OLS) and Kling--Gupta linear regression, formalized under standard Lean
axioms.

## Main declarations

- `ae_tendsto_train_sampleMSEVec_ols`, `ae_tendsto_train_nse_ols`,
  `ae_tendsto_train_klingGuptaLoss_ols`, `ae_tendsto_train_kge_ols`: almost-sure convergence of
  multiple-predictor OLS training-set performance metrics as the training sample size tends to
  infinity.
- `ae_tendsto_train_sampleMSEVec_of_isKgMinimizer`, `ae_tendsto_train_nse_of_isKgMinimizer`,
  `ae_tendsto_train_klingGuptaLoss_of_isKgMinimizer`, `ae_tendsto_train_kge_of_isKgMinimizer`,
  `ae_tendsto_train_sampleMSEVec_kg`, `ae_tendsto_train_nse_kg`,
  `ae_tendsto_train_klingGuptaLoss_kg`, `ae_tendsto_train_kge_kg`: almost-sure convergence of
  multiple-predictor Kling--Gupta training-set performance metrics (covering both zero and nonzero
  cross-covariance regimes).
- `ae_tendsto_train_sampleMSEVec_olsFitted`, `ae_tendsto_train_nse_olsFitted`,
  `ae_tendsto_train_klingGuptaLoss_olsFitted`, `ae_tendsto_train_kge_olsFitted`,
  `ae_tendsto_train_sampleMSEVec_of_isMinOn_kg_affine`,
  `ae_tendsto_train_nse_of_isMinOn_kg_affine`,
  `ae_tendsto_train_klingGuptaLoss_of_isMinOn_kg_affine`,
  `ae_tendsto_train_kge_of_isMinOn_kg_affine`, `ae_tendsto_train_sampleMSEVec_kgFitted`,
  `ae_tendsto_train_nse_kgFitted`, `ae_tendsto_train_klingGuptaLoss_kgFitted`,
  `ae_tendsto_train_kge_kgFitted`: single-predictor infinite-training-data convergence for OLS
  and Kling--Gupta regression.
- `pop_nse_ols_sub_kg`, `pop_nse_kg_le_ols`, `pop_nse_kg_lt_ols_iff`, `pop_nse_kg_lt_zero_iff`,
  `pop_kge_ols_le_kg`, `pop_kge_ols_lt_kg_iff`, `pop_kge_ols_lt_zero_iff`,
  `ae_tendsto_train_and_test_ols_same_limits`,
  `ae_tendsto_train_and_test_kg_same_limits`: asymptotic NSE/KGE trade-offs, sign thresholds, and
  equivalence between infinite training-set and independent test-set limits.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Section 3.4 & Table 3
  (`tab:infinite-training-performance`): multiple-predictor and single-predictor infinite
  training-data limits (`ae_tendsto_train_sampleMSEVec_ols` through
  `ae_tendsto_train_kge_kgFitted`).
- Section 3.5, Section 3.5.1 (Figure 3),
  and Section 5.1(v): asymptotic trade-offs and sign thresholds (`pop_nse_ols_sub_kg` through
  `pop_kge_ols_lt_zero_iff`) and training/test limit equality
  (`ae_tendsto_train_and_test_ols_same_limits`, `ae_tendsto_train_and_test_kg_same_limits`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### Part 1: Multiple-Predictor Infinite Training-Data Performance -/

section MultipleInfiniteTraining

variable {Ω κ : Type*} [MeasurableSpace Ω]

private lemma ae_eventually_sampleMean_ne_zero {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, sampleMean (sampleVec Y n ω) ≠ 0 := by
  filter_upwards [ae_tendsto_sampleMean_vec hindep hident hint] with ω hω
  exact hω.eventually_ne hYmean

private lemma ae_eventually_sampleVariance_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hY2 : MemLp (Y 0) 2 P)
    (hYvar : 0 < Var[Y 0; P]) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, 0 < sampleVariance (sampleVec Y n ω) := by
  filter_upwards [ae_tendsto_sampleVariance_vec hindep hident hY2] with ω hω
  exact hω.eventually (Ioi_mem_nhds hYvar)

private lemma ae_eventually_sampleCrossCovVec_ne_zero [Finite κ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      sampleCrossCovVec (sampleDesign X n ω) (sampleVec Y n ω) ≠ 0 := by
  filter_upwards [ae_tendsto_sampleCrossCovVec hindep hident hX2 hY2] with ω hω
  exact hω.eventually_ne hcross

private lemma pairwise_indepFun_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P) :
    Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
  fun _ _ hij ↦ (hindep hij).comp measurable_fst measurable_fst

private lemma pairwise_indepFun_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P) :
    Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
  fun _ _ hij ↦ (hindep hij).comp measurable_snd measurable_snd

private lemma identDistrib_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (i : ℕ) :
    IdentDistrib (X i) (X 0) P P :=
  (hident i).comp measurable_fst

private lemma identDistrib_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (i : ℕ) :
    IdentDistrib (Y i) (Y 0) P P :=
  (hident i).comp measurable_snd

variable [Fintype κ] [DecidableEq κ]

/-- Almost-sure convergence of the multiple-predictor OLS training-set MSE to
$\mathrm{Var}[Y] (1 - \rho_{\mathrm{OLS}_{(0)}^*}^2)$ as $n \to \infty$ (covering both zero and
nonzero cross-covariance). -/
theorem ae_tendsto_train_sampleMSEVec_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleMSEVec
        (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (Var[Y 0; P] * (1 - popOlsCorrZero (X 0) (Y 0) P ^ 2))) := by
  filter_upwards
    [ae_eventually_fullRank_of_posDef (pairwise_indepFun_fst hindep) (identDistrib_fst hident)
      hX2 hCov,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hY2,
     ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar] with ω hfull hvar hρ
  have hlim : Filter.Tendsto
      (fun n ↦ sampleVariance (sampleVec Y n ω) *
        (1 - olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω) ^ 2))
      Filter.atTop (nhds (Var[Y 0; P] * (1 - popOlsCorrZero (X 0) (Y 0) P ^ 2))) :=
    hvar.mul (tendsto_const_nhds.sub (hρ.pow 2))
  refine hlim.congr' ?_
  filter_upwards [hfull] with n ⟨hX, h1⟩
  exact (sampleMSEVec_olsTrainPred hX h1).symm

/-- Almost-sure convergence of the multiple-predictor OLS training-set NSE to
$\rho_{\mathrm{OLS}_{(0)}^*}^2$ as $n \to \infty$. -/
theorem ae_tendsto_train_nse_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ nashSutcliffeEfficiency
        (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsCorrZero (X 0) (Y 0) P ^ 2)) := by
  filter_upwards
    [ae_eventually_fullRank_of_posDef (pairwise_indepFun_fst hindep) (identDistrib_fst hident)
      hX2 hCov,
     ae_eventually_sampleVariance_pos (pairwise_indepFun_snd hindep) (identDistrib_snd hident)
      hY2 hYvar,
     ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar] with ω hfull hvp hρ
  refine (hρ.pow 2).congr' ?_
  filter_upwards [hfull, hvp] with n ⟨hX, h1⟩ hyn
  exact (nashSutcliffeEfficiency_olsTrainPred hX h1 hyn).symm

private lemma ae_train_nonzero_events {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n in Filter.atTop,
        (Function.Injective (sampleDesign X n ω).mulVec ∧
          (fun _ : Fin n ↦ (1 : ℝ)) ∉ Set.range (sampleDesign X n ω).mulVec) ∧
        sampleMean (sampleVec Y n ω) ≠ 0 ∧
        sampleCrossCovVec (sampleDesign X n ω) (sampleVec Y n ω) ≠ 0) ∧
      Filter.Tendsto
        (fun n ↦ olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω))
        Filter.atTop (nhds (popOlsCorrZero (X 0) (Y 0) P)) := by
  filter_upwards
    [ae_eventually_fullRank_of_posDef (pairwise_indepFun_fst hindep) (identDistrib_fst hident)
      hX2 hCov,
     ae_eventually_sampleMean_ne_zero (pairwise_indepFun_snd hindep) (identDistrib_snd hident)
      (hY2.integrable one_le_two) hYmean,
     ae_eventually_sampleCrossCovVec_ne_zero hindep hident hX2 hY2 hcross,
     ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar] with ω hfull hmn hsn hρ
  exact ⟨hfull.and (hmn.and hsn), hρ⟩

private lemma ae_train_minimizer_events {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ : ℕ → Ω → (κ → ℝ) × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (θ n ω)) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n in Filter.atTop,
        (Function.Injective (sampleDesign X n ω).mulVec ∧
          (fun _ : Fin n ↦ (1 : ℝ)) ∉ Set.range (sampleDesign X n ω).mulVec) ∧
        sampleMean (sampleVec Y n ω) ≠ 0 ∧
        0 < sampleVariance (sampleVec Y n ω) ∧
        IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (θ n ω)) ∧
      Filter.Tendsto (fun n ↦ sampleVariance (sampleVec Y n ω))
        Filter.atTop (nhds Var[Y 0; P]) ∧
      Filter.Tendsto
        (fun n ↦ olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω))
        Filter.atTop (nhds (popOlsCorrZero (X 0) (Y 0) P)) := by
  filter_upwards
    [ae_eventually_fullRank_of_posDef (pairwise_indepFun_fst hindep) (identDistrib_fst hident)
      hX2 hCov,
     ae_eventually_sampleMean_ne_zero (pairwise_indepFun_snd hindep) (identDistrib_snd hident)
      (hY2.integrable one_le_two) hYmean,
     ae_eventually_sampleVariance_pos (pairwise_indepFun_snd hindep) (identDistrib_snd hident)
      hY2 hYvar,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hY2,
     ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar, hmin] with ω hfull hmn hvp hvar hρ hm
  exact ⟨hfull.and (hmn.and (hvp.and hm)), hvar, hρ⟩

/-- Almost-sure convergence of the multiple-predictor OLS training-set Kling--Gupta loss to
$2 (1 - \rho_{\mathrm{OLS}_{(0)}^*})^2$ when $\mathrm{Cov}(X, Y) \neq 0$ and $\mathbb{E}[Y] \neq 0$.
-/
theorem ae_tendsto_train_klingGuptaLoss_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaLoss
        (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (2 * (1 - popOlsCorrZero (X 0) (Y 0) P) ^ 2)) := by
  filter_upwards [ae_train_nonzero_events hindep hident hX2 hY2 hCov hYvar hYmean hcross]
    with ω ⟨hev, hρ⟩
  refine (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hρ).pow 2)).congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hsy⟩
  exact (klingGuptaLoss_olsTrainPred hX h1 hmy hsy).symm

/-- Almost-sure convergence of the multiple-predictor OLS training-set KGE to
$\sqrt{2}\,\rho_{\mathrm{OLS}_{(0)}^*} + 1 - \sqrt{2}$ when $\mathrm{Cov}(X, Y) \neq 0$ and
$\mathbb{E}[Y] \neq 0$. -/
theorem ae_tendsto_train_kge_ols {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaEfficiency
        (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (√2 * popOlsCorrZero (X 0) (Y 0) P + 1 - √2)) := by
  filter_upwards [ae_train_nonzero_events hindep hident hX2 hY2 hCov hYvar hYmean hcross]
    with ω ⟨hev, hρ⟩
  refine (((tendsto_const_nhds.mul hρ).add tendsto_const_nhds).sub tendsto_const_nhds).congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hsy⟩
  exact (klingGuptaEfficiency_olsTrainPred hX h1 hmy hsy).symm

/-- Almost-sure convergence of the training-set MSE for any sequence of multiple-predictor
Kling--Gupta minimizers to $2\,\mathrm{Var}[Y] (1 - \rho_{\mathrm{OLS}_{(0)}^*})$, covering both
zero and nonzero cross-covariance. -/
theorem ae_tendsto_train_sampleMSEVec_of_isKgMinimizer {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ : ℕ → Ω → (κ → ℝ) × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleMSEVec
        (linearPred (sampleDesign X n ω) (θ n ω).1 (θ n ω).2) (sampleVec Y n ω))
      Filter.atTop (nhds (2 * Var[Y 0; P] * (1 - popOlsCorrZero (X 0) (Y 0) P))) := by
  filter_upwards [ae_train_minimizer_events hindep hident hX2 hY2 hCov hYvar hYmean hmin]
    with ω ⟨hev, hvar, hρ⟩
  refine ((tendsto_const_nhds.mul hvar).mul (tendsto_const_nhds.sub hρ)).congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hyn, hθ⟩
  exact (sampleMSEVec_of_isKgMinimizer hX h1 hmy hyn hθ).symm

/-- Almost-sure convergence of the training-set NSE for any sequence of multiple-predictor
Kling--Gupta minimizers to $2 \rho_{\mathrm{OLS}_{(0)}^*} - 1$. -/
theorem ae_tendsto_train_nse_of_isKgMinimizer {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ : ℕ → Ω → (κ → ℝ) × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ nashSutcliffeEfficiency
        (linearPred (sampleDesign X n ω) (θ n ω).1 (θ n ω).2) (sampleVec Y n ω))
      Filter.atTop (nhds (2 * popOlsCorrZero (X 0) (Y 0) P - 1)) := by
  filter_upwards [ae_train_minimizer_events hindep hident hX2 hY2 hCov hYvar hYmean hmin]
    with ω ⟨hev, _, hρ⟩
  refine ((tendsto_const_nhds.mul hρ).sub tendsto_const_nhds).congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hyn, hθ⟩
  exact (nashSutcliffeEfficiency_of_isKgMinimizer hX h1 hmy hyn hθ).symm

/-- Almost-sure convergence of the training-set Kling--Gupta loss for any sequence of
multiple-predictor Kling--Gupta minimizers to $(1 - \rho_{\mathrm{OLS}_{(0)}^*})^2$. -/
theorem ae_tendsto_train_klingGuptaLoss_of_isKgMinimizer {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ : ℕ → Ω → (κ → ℝ) × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaLoss
        (linearPred (sampleDesign X n ω) (θ n ω).1 (θ n ω).2) (sampleVec Y n ω))
      Filter.atTop (nhds ((1 - popOlsCorrZero (X 0) (Y 0) P) ^ 2)) := by
  filter_upwards [ae_train_minimizer_events hindep hident hX2 hY2 hCov hYvar hYmean hmin]
    with ω ⟨hev, _, hρ⟩
  refine ((tendsto_const_nhds.sub hρ).pow 2).congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hyn, hθ⟩
  exact (klingGuptaLoss_of_isKgMinimizer hX h1 hmy hyn hθ).symm

/-- Almost-sure convergence of the training-set KGE for any sequence of multiple-predictor
Kling--Gupta minimizers to $\rho_{\mathrm{OLS}_{(0)}^*}$. -/
theorem ae_tendsto_train_kge_of_isKgMinimizer {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ} {θ : ℕ → Ω → (κ → ℝ) × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      IsKgMinimizer (sampleDesign X n ω) (sampleVec Y n ω) (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaEfficiency
        (linearPred (sampleDesign X n ω) (θ n ω).1 (θ n ω).2) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsCorrZero (X 0) (Y 0) P)) := by
  filter_upwards [ae_train_minimizer_events hindep hident hX2 hY2 hCov hYvar hYmean hmin]
    with ω ⟨hev, _, hρ⟩
  refine hρ.congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hyn, hθ⟩
  exact (klingGuptaEfficiency_of_isKgMinimizer hX h1 hmy hyn hθ).symm

/-- Almost-sure convergence of `kgTrainPred` training-set MSE to
$2\,\mathrm{Var}[Y](1 - \rho_{\mathrm{OLS}_{(0)}^*})$ when $\mathrm{Cov}(X, Y) \neq 0$. -/
theorem ae_tendsto_train_sampleMSEVec_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleMSEVec
        (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (2 * Var[Y 0; P] * (1 - popOlsCorrZero (X 0) (Y 0) P))) := by
  filter_upwards
    [ae_eventually_fullRank_of_posDef (pairwise_indepFun_fst hindep) (identDistrib_fst hident)
      hX2 hCov,
     ae_eventually_sampleCrossCovVec_ne_zero hindep hident hX2 hY2 hcross,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hY2,
     ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar] with ω hfull hsn hvar hρ
  have hlim : Filter.Tendsto
      (fun n ↦ 2 * sampleVariance (sampleVec Y n ω) *
        (1 - olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω)))
      Filter.atTop (nhds (2 * Var[Y 0; P] * (1 - popOlsCorrZero (X 0) (Y 0) P))) :=
    (tendsto_const_nhds.mul hvar).mul (tendsto_const_nhds.sub hρ)
  refine hlim.congr' ?_
  filter_upwards [hfull, hsn] with n ⟨hX, h1⟩ hsy
  exact (sampleMSEVec_kgTrainPred hX h1 hsy).symm

/-- Almost-sure convergence of `kgTrainPred` training-set NSE to
$2 \rho_{\mathrm{OLS}_{(0)}^*} - 1$ when $\mathrm{Cov}(X, Y) \neq 0$. -/
theorem ae_tendsto_train_nse_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ nashSutcliffeEfficiency
        (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (2 * popOlsCorrZero (X 0) (Y 0) P - 1)) := by
  filter_upwards
    [ae_eventually_fullRank_of_posDef (pairwise_indepFun_fst hindep) (identDistrib_fst hident)
      hX2 hCov,
     ae_eventually_sampleCrossCovVec_ne_zero hindep hident hX2 hY2 hcross,
     ae_tendsto_olsCorrZero hindep hident hX2 hY2 hCov hYvar] with ω hfull hsn hρ
  have hlim : Filter.Tendsto
      (fun n ↦ 2 * olsCorrZero (sampleDesign X n ω) (sampleVec Y n ω) - 1)
      Filter.atTop (nhds (2 * popOlsCorrZero (X 0) (Y 0) P - 1)) :=
    (tendsto_const_nhds.mul hρ).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hfull, hsn] with n ⟨hX, h1⟩ hsy
  exact (nashSutcliffeEfficiency_kgTrainPred hX h1 hsy).symm

/-- Almost-sure convergence of `kgTrainPred` training-set Kling--Gupta loss to
$(1 - \rho_{\mathrm{OLS}_{(0)}^*})^2$ when $\mathrm{Cov}(X, Y) \neq 0$ and $\mathbb{E}[Y] \neq 0$.
-/
theorem ae_tendsto_train_klingGuptaLoss_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaLoss
        (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds ((1 - popOlsCorrZero (X 0) (Y 0) P) ^ 2)) := by
  filter_upwards [ae_train_nonzero_events hindep hident hX2 hY2 hCov hYvar hYmean hcross]
    with ω ⟨hev, hρ⟩
  refine ((tendsto_const_nhds.sub hρ).pow 2).congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hsy⟩
  exact (klingGuptaLoss_kgTrainPred_eq_olsCorrZero hX h1 hmy hsy).symm

/-- Almost-sure convergence of `kgTrainPred` training-set KGE to $\rho_{\mathrm{OLS}_{(0)}^*}$ when
$\mathrm{Cov}(X, Y) \neq 0$ and $\mathbb{E}[Y] \neq 0$. -/
theorem ae_tendsto_train_kge_kg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → κ → ℝ} {Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaEfficiency
        (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω)) (sampleVec Y n ω))
      Filter.atTop (nhds (popOlsCorrZero (X 0) (Y 0) P)) := by
  filter_upwards [ae_train_nonzero_events hindep hident hX2 hY2 hCov hYvar hYmean hcross]
    with ω ⟨hev, hρ⟩
  refine hρ.congr' ?_
  filter_upwards [hev] with n ⟨⟨hX, h1⟩, hmy, hsy⟩
  exact (klingGuptaEfficiency_kgTrainPred hX h1 hmy hsy).symm

end MultipleInfiniteTraining

/-! ### Part 2: Single-Predictor Infinite Training-Data Performance -/

section SingleInfiniteTraining

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_eventually_empiricalCorrelation_ne_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω) ≠ 0 := by
  have hcorr_ne : popCorr (x 0) (y 0) P ≠ 0 := by
    rw [popCorr_def]
    exact div_ne_zero hcov (Real.sqrt_pos.mpr (mul_pos hxvar hyvar)).ne'
  filter_upwards [ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar] with ω hω
  exact hω.eventually_ne hcorr_ne

private lemma ae_single_nonzero_events {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P])
    (hymean : ∫ ω, y 0 ω ∂P ≠ 0) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n in Filter.atTop,
        0 < sampleVariance (sampleVec x n ω) ∧
        sampleMean (sampleVec y n ω) ≠ 0 ∧
        empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω) ≠ 0) ∧
      Filter.Tendsto
        (fun n ↦ empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω))
        Filter.atTop (nhds (popCorr (x 0) (y 0) P)) := by
  filter_upwards
    [ae_tendsto_sampleVariance_vec (pairwise_indepFun_fst hindep) (identDistrib_fst hident) hx2,
     ae_tendsto_sampleMean_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident)
      (hy2.integrable one_le_two),
     ae_eventually_empiricalCorrelation_ne_zero hindep hident hx2 hy2 hxvar hyvar hcov,
     ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar] with ω hvx hmy hρne hρ
  exact ⟨(hvx.eventually (Ioi_mem_nhds hxvar)).and ((hmy.eventually_ne hymean).and hρne), hρ⟩

private lemma ae_single_minimizer_events {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ} {θ : ℕ → Ω → ℝ × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hymean : ∫ ω, y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (θ n ω).1 ≠ 0 ∧
      IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss
        (fun i : Fin n ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
        {θ' | θ'.1 ≠ 0} (θ n ω)) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n in Filter.atTop,
        0 < sampleVariance (sampleVec x n ω) ∧
        0 < sampleVariance (sampleVec y n ω) ∧
        sampleMean (sampleVec y n ω) ≠ 0 ∧
        (θ n ω).1 ≠ 0 ∧
        IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss
          (fun i : Fin n ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
          {θ' | θ'.1 ≠ 0} (θ n ω)) ∧
      Filter.Tendsto (fun n ↦ sampleVariance (sampleVec y n ω))
        Filter.atTop (nhds Var[y 0; P]) ∧
      Filter.Tendsto
        (fun n ↦ empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω))
        Filter.atTop (nhds (popCorr (x 0) (y 0) P)) := by
  filter_upwards
    [ae_tendsto_sampleVariance_vec (pairwise_indepFun_fst hindep) (identDistrib_fst hident) hx2,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hy2,
     ae_tendsto_sampleMean_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident)
      (hy2.integrable one_le_two),
     ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar, hmin]
    with ω hvx hvy hmy hρ hm
  exact ⟨(hvx.eventually (Ioi_mem_nhds hxvar)).and
    ((hvy.eventually (Ioi_mem_nhds hyvar)).and ((hmy.eventually_ne hymean).and hm)), hvy, hρ⟩

/-- Almost-sure convergence of single-predictor OLS training-set MSE to
$\mathrm{Var}[y] (1 - \mathrm{Corr}(x, y)^2)$. -/
theorem ae_tendsto_train_sampleMSEVec_olsFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleMSEVec
        (olsFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds (Var[y 0; P] * (1 - popCorr (x 0) (y 0) P ^ 2))) := by
  filter_upwards
    [ae_tendsto_sampleVariance_vec (pairwise_indepFun_fst hindep) (identDistrib_fst hident) hx2,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hy2,
     ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar] with ω hvx hvy hρ
  have hlim : Filter.Tendsto
      (fun n ↦ sampleVariance (sampleVec y n ω) *
        (1 - empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω) ^ 2))
      Filter.atTop (nhds (Var[y 0; P] * (1 - popCorr (x 0) (y 0) P ^ 2))) :=
    hvy.mul (tendsto_const_nhds.sub (hρ.pow 2))
  refine hlim.congr' ?_
  filter_upwards [hvx.eventually (Ioi_mem_nhds hxvar)] with n hxn
  exact (sampleMSEVec_olsFitted hxn _).symm

/-- Almost-sure convergence of single-predictor OLS training-set NSE to $\mathrm{Corr}(x, y)^2$. -/
theorem ae_tendsto_train_nse_olsFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ nashSutcliffeEfficiency
        (olsFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds (popCorr (x 0) (y 0) P ^ 2)) := by
  filter_upwards
    [ae_tendsto_sampleVariance_vec (pairwise_indepFun_fst hindep) (identDistrib_fst hident) hx2,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hy2,
     ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar] with ω hvx hvy hρ
  refine (hρ.pow 2).congr' ?_
  filter_upwards [hvx.eventually (Ioi_mem_nhds hxvar), hvy.eventually (Ioi_mem_nhds hyvar)]
    with n hxn hyn
  exact (nashSutcliffeEfficiency_olsFitted hxn hyn).symm

/-- Almost-sure convergence of single-predictor OLS training-set Kling--Gupta loss to
$2 (1 - |\mathrm{Corr}(x, y)|)^2$ when $\mathrm{Cov}(x, y) \neq 0$ and $\mathbb{E}[y] \neq 0$. -/
theorem ae_tendsto_train_klingGuptaLoss_olsFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P])
    (hymean : ∫ ω, y 0 ω ∂P ≠ 0) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaLoss
        (olsFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds (2 * (1 - |popCorr (x 0) (y 0) P|) ^ 2)) := by
  filter_upwards [ae_single_nonzero_events hindep hident hx2 hy2 hxvar hyvar hymean hcov]
    with ω ⟨hev, hρ⟩
  refine (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hρ.abs).pow 2)).congr' ?_
  filter_upwards [hev] with n ⟨hxn, hmyn, hρn⟩
  exact (klingGuptaLoss_olsFitted hxn hmyn hρn).symm

/-- Almost-sure convergence of single-predictor OLS training-set KGE to
$\sqrt{2}\,|\mathrm{Corr}(x, y)| + 1 - \sqrt{2}$ when $\mathrm{Cov}(x, y) \neq 0$ and
$\mathbb{E}[y] \neq 0$. -/
theorem ae_tendsto_train_kge_olsFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P])
    (hymean : ∫ ω, y 0 ω ∂P ≠ 0) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaEfficiency
        (olsFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds (√2 * |popCorr (x 0) (y 0) P| + 1 - √2)) := by
  filter_upwards [ae_single_nonzero_events hindep hident hx2 hy2 hxvar hyvar hymean hcov]
    with ω ⟨hev, hρ⟩
  refine (((tendsto_const_nhds.mul hρ.abs).add tendsto_const_nhds).sub tendsto_const_nhds).congr' ?_
  filter_upwards [hev] with n ⟨hxn, hmyn, hρn⟩
  exact (klingGuptaEfficiency_olsFitted hxn hmyn hρn).symm

/-- Almost-sure convergence of the training-set MSE for any sequence of single-predictor
Kling--Gupta minimizers to $2\,\mathrm{Var}[y] (1 - |\mathrm{Corr}(x, y)|)$. -/
theorem ae_tendsto_train_sampleMSEVec_of_isMinOn_kg_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ} {θ : ℕ → Ω → ℝ × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hymean : ∫ ω, y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (θ n ω).1 ≠ 0 ∧
      IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss
        (fun i : Fin n ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
        {θ' | θ'.1 ≠ 0} (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleMSEVec
        (fun i : Fin n ↦ (θ n ω).1 * sampleVec x n ω i + (θ n ω).2) (sampleVec y n ω))
      Filter.atTop (nhds (2 * Var[y 0; P] * (1 - |popCorr (x 0) (y 0) P|))) := by
  filter_upwards [ae_single_minimizer_events hindep hident hx2 hy2 hxvar hyvar hymean hmin]
    with ω ⟨hev, hvy, hρ⟩
  refine ((tendsto_const_nhds.mul hvy).mul (tendsto_const_nhds.sub hρ.abs)).congr' ?_
  filter_upwards [hev] with n ⟨hxn, hyn, hmyn, hθ1, hθm⟩
  exact (sampleMSEVec_of_isMinOn_kg_affine hxn hmyn hyn hθ1 hθm).symm

/-- Almost-sure convergence of the training-set NSE for any sequence of single-predictor
Kling--Gupta minimizers to $2\,|\mathrm{Corr}(x, y)| - 1$. -/
theorem ae_tendsto_train_nse_of_isMinOn_kg_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ} {θ : ℕ → Ω → ℝ × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hymean : ∫ ω, y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (θ n ω).1 ≠ 0 ∧
      IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss
        (fun i : Fin n ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
        {θ' | θ'.1 ≠ 0} (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ nashSutcliffeEfficiency
        (fun i : Fin n ↦ (θ n ω).1 * sampleVec x n ω i + (θ n ω).2) (sampleVec y n ω))
      Filter.atTop (nhds (2 * |popCorr (x 0) (y 0) P| - 1)) := by
  filter_upwards [ae_single_minimizer_events hindep hident hx2 hy2 hxvar hyvar hymean hmin]
    with ω ⟨hev, _, hρ⟩
  refine ((tendsto_const_nhds.mul hρ.abs).sub tendsto_const_nhds).congr' ?_
  filter_upwards [hev] with n ⟨hxn, hyn, hmyn, hθ1, hθm⟩
  exact (nashSutcliffeEfficiency_of_isMinOn_kg_affine hxn hmyn hyn hθ1 hθm).symm

/-- Almost-sure convergence of the training-set Kling--Gupta loss for any sequence of
single-predictor Kling--Gupta minimizers to $(1 - |\mathrm{Corr}(x, y)|)^2$. -/
theorem ae_tendsto_train_klingGuptaLoss_of_isMinOn_kg_affine {P : Measure Ω}
    [IsProbabilityMeasure P] {x y : ℕ → Ω → ℝ} {θ : ℕ → Ω → ℝ × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hymean : ∫ ω, y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (θ n ω).1 ≠ 0 ∧
      IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss
        (fun i : Fin n ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
        {θ' | θ'.1 ≠ 0} (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaLoss
        (fun i : Fin n ↦ (θ n ω).1 * sampleVec x n ω i + (θ n ω).2) (sampleVec y n ω))
      Filter.atTop (nhds ((1 - |popCorr (x 0) (y 0) P|) ^ 2)) := by
  filter_upwards [ae_single_minimizer_events hindep hident hx2 hy2 hxvar hyvar hymean hmin]
    with ω ⟨hev, _, hρ⟩
  refine ((tendsto_const_nhds.sub hρ.abs).pow 2).congr' ?_
  filter_upwards [hev] with n ⟨hxn, hyn, hmyn, hθ1, hθm⟩
  exact (klingGuptaLoss_of_isMinOn_kg_affine hxn hmyn hyn hθ1 hθm).symm

/-- Almost-sure convergence of the training-set KGE for any sequence of single-predictor
Kling--Gupta minimizers to $|\mathrm{Corr}(x, y)|$. -/
theorem ae_tendsto_train_kge_of_isMinOn_kg_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ} {θ : ℕ → Ω → ℝ × ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hymean : ∫ ω, y 0 ω ∂P ≠ 0)
    (hmin : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, (θ n ω).1 ≠ 0 ∧
      IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss
        (fun i : Fin n ↦ θ'.1 * sampleVec x n ω i + θ'.2) (sampleVec y n ω))
        {θ' | θ'.1 ≠ 0} (θ n ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaEfficiency
        (fun i : Fin n ↦ (θ n ω).1 * sampleVec x n ω i + (θ n ω).2) (sampleVec y n ω))
      Filter.atTop (nhds |popCorr (x 0) (y 0) P|) := by
  filter_upwards [ae_single_minimizer_events hindep hident hx2 hy2 hxvar hyvar hymean hmin]
    with ω ⟨hev, _, hρ⟩
  refine hρ.abs.congr' ?_
  filter_upwards [hev] with n ⟨hxn, hyn, hmyn, hθ1, hθm⟩
  exact (klingGuptaEfficiency_of_isMinOn_kg_affine hxn hmyn hyn hθ1 hθm).symm

/-- Almost-sure convergence of `kgFitted` training-set MSE to
$2\,\mathrm{Var}[y] (1 - |\mathrm{Corr}(x, y)|)$ when $\mathrm{Cov}(x, y) \neq 0$. -/
theorem ae_tendsto_train_sampleMSEVec_kgFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ sampleMSEVec
        (kgFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds (2 * Var[y 0; P] * (1 - |popCorr (x 0) (y 0) P|))) := by
  filter_upwards
    [ae_tendsto_sampleVariance_vec (pairwise_indepFun_fst hindep) (identDistrib_fst hident) hx2,
     ae_tendsto_sampleVariance_vec (pairwise_indepFun_snd hindep) (identDistrib_snd hident) hy2,
     ae_eventually_empiricalCorrelation_ne_zero hindep hident hx2 hy2 hxvar hyvar hcov,
     ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar] with ω hvx hvy hρne hρ
  have hlim : Filter.Tendsto
      (fun n ↦ 2 * sampleVariance (sampleVec y n ω) *
        (1 - |empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω)|))
      Filter.atTop (nhds (2 * Var[y 0; P] * (1 - |popCorr (x 0) (y 0) P|))) :=
    (tendsto_const_nhds.mul hvy).mul (tendsto_const_nhds.sub hρ.abs)
  refine hlim.congr' ?_
  filter_upwards [hvx.eventually (Ioi_mem_nhds hxvar), hρne] with n hxn hρn
  exact (sampleMSEVec_kgFitted hxn hρn).symm

/-- Almost-sure convergence of `kgFitted` training-set NSE to $2\,|\mathrm{Corr}(x, y)| - 1$ when
$\mathrm{Cov}(x, y) \neq 0$. -/
theorem ae_tendsto_train_nse_kgFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P]) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ nashSutcliffeEfficiency
        (kgFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds (2 * |popCorr (x 0) (y 0) P| - 1)) := by
  filter_upwards
    [ae_tendsto_sampleVariance_vec (pairwise_indepFun_fst hindep) (identDistrib_fst hident) hx2,
     ae_eventually_empiricalCorrelation_ne_zero hindep hident hx2 hy2 hxvar hyvar hcov,
     ae_tendsto_empiricalCorrelation_vec hindep hident hx2 hy2 hxvar hyvar] with ω hvx hρne hρ
  have hlim : Filter.Tendsto
      (fun n ↦ 2 * |empiricalCorrelation (sampleVec x n ω) (sampleVec y n ω)| - 1)
      Filter.atTop (nhds (2 * |popCorr (x 0) (y 0) P| - 1)) :=
    (tendsto_const_nhds.mul hρ.abs).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hvx.eventually (Ioi_mem_nhds hxvar), hρne] with n hxn hρn
  exact (nashSutcliffeEfficiency_kgFitted hxn hρn).symm

/-- Almost-sure convergence of `kgFitted` training-set Kling--Gupta loss to
$(1 - |\mathrm{Corr}(x, y)|)^2$ when $\mathrm{Cov}(x, y) \neq 0$ and $\mathbb{E}[y] \neq 0$. -/
theorem ae_tendsto_train_klingGuptaLoss_kgFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P])
    (hymean : ∫ ω, y 0 ω ∂P ≠ 0) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaLoss
        (kgFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds ((1 - |popCorr (x 0) (y 0) P|) ^ 2)) := by
  filter_upwards [ae_single_nonzero_events hindep hident hx2 hy2 hxvar hyvar hymean hcov]
    with ω ⟨hev, hρ⟩
  refine ((tendsto_const_nhds.sub hρ.abs).pow 2).congr' ?_
  filter_upwards [hev] with n ⟨hxn, hmyn, hρn⟩
  exact (klingGuptaLoss_kgFitted hxn hmyn hρn).symm

/-- Almost-sure convergence of `kgFitted` training-set KGE to $|\mathrm{Corr}(x, y)|$ when
$\mathrm{Cov}(x, y) \neq 0$ and $\mathbb{E}[y] \neq 0$. -/
theorem ae_tendsto_train_kge_kgFitted {P : Measure Ω} [IsProbabilityMeasure P]
    {x y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x j ω, y j ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (x i ω, y i ω)) (fun ω ↦ (x 0 ω, y 0 ω)) P P)
    (hx2 : MemLp (x 0) 2 P) (hy2 : MemLp (y 0) 2 P)
    (hxvar : 0 < Var[x 0; P]) (hyvar : 0 < Var[y 0; P])
    (hymean : ∫ ω, y 0 ω ∂P ≠ 0) (hcov : cov[x 0, y 0; P] ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ klingGuptaEfficiency
        (kgFitted (sampleVec x n ω) (sampleVec y n ω)) (sampleVec y n ω))
      Filter.atTop (nhds |popCorr (x 0) (y 0) P|) := by
  filter_upwards [ae_single_nonzero_events hindep hident hx2 hy2 hxvar hyvar hymean hcov]
    with ω ⟨hev, hρ⟩
  refine hρ.abs.congr' ?_
  filter_upwards [hev] with n ⟨hxn, hmyn, hρn⟩
  exact (klingGuptaEfficiency_kgFitted hxn hmyn hρn).symm

end SingleInfiniteTraining

/-! ### Part 3: Asymptotic Trade-Offs and Training--Test Limit Equality -/

section AsymptoticTradeOffs

variable {Ω κ : Type*} [MeasurableSpace Ω]

private lemma popMeanVec_eq_of_identDistrib {P : Measure Ω} {X₁ X₂ : Ω → κ → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P P) :
    popMeanVec X₁ P = popMeanVec X₂ P := by
  ext j
  rw [popMeanVec_apply, popMeanVec_apply]
  exact ((h.comp measurable_fst).comp (measurable_pi_apply j)).integral_eq

private lemma integral_snd_eq_of_identDistrib {P : Measure Ω} {X₁ X₂ : Ω → κ → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P P) :
    ∫ ω, Y₁ ω ∂P = ∫ ω, Y₂ ω ∂P :=
  (h.comp measurable_snd).integral_eq

private lemma variance_snd_eq_of_identDistrib {P : Measure Ω} {X₁ X₂ : Ω → κ → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P P) :
    Var[Y₁; P] = Var[Y₂; P] :=
  (h.comp measurable_snd).variance_eq

private lemma popCovMatrix_eq_of_identDistrib {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → κ → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X₂ ω j) 2 P) :
    popCovMatrix X₁ P = popCovMatrix X₂ P := by
  ext j l
  have hpair : IdentDistrib (fun ω ↦ (X₁ ω j, X₁ ω l)) (fun ω ↦ (X₂ ω j, X₂ ω l)) P P :=
    (h.comp measurable_fst).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply l))
  have hj1 : MemLp (fun ω ↦ X₁ ω j) 2 P :=
    (hpair.comp measurable_fst).memLp_iff.mpr (hX2 j)
  have hl1 : MemLp (fun ω ↦ X₁ ω l) 2 P :=
    (hpair.comp measurable_snd).memLp_iff.mpr (hX2 l)
  rw [popCovMatrix_apply_eq_sub hj1 hl1, popCovMatrix_apply_eq_sub (hX2 j) (hX2 l),
    popMeanVec_eq_of_identDistrib h]
  congr 1
  exact (hpair.comp (measurable_fst.mul measurable_snd)).integral_eq

private lemma popCrossCovVec_eq_of_identDistrib {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → κ → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X₂ ω j) 2 P) (hY2 : MemLp Y₂ 2 P) :
    popCrossCovVec X₁ Y₁ P = popCrossCovVec X₂ Y₂ P := by
  ext j
  have hpair : IdentDistrib (fun ω ↦ (X₁ ω j, Y₁ ω)) (fun ω ↦ (X₂ ω j, Y₂ ω)) P P :=
    h.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
  have hj1 : MemLp (fun ω ↦ X₁ ω j) 2 P :=
    (hpair.comp measurable_fst).memLp_iff.mpr (hX2 j)
  have hY1 : MemLp Y₁ 2 P := (h.comp measurable_snd).memLp_iff.mpr hY2
  rw [popCrossCovVec_apply_eq_sub hj1 hY1, popCrossCovVec_apply_eq_sub (hX2 j) hY2,
    popMeanVec_eq_of_identDistrib h, integral_snd_eq_of_identDistrib h]
  congr 1
  exact (hpair.comp (measurable_fst.mul measurable_snd)).integral_eq

variable [Fintype κ] [DecidableEq κ]

/-- Exact asymptotic NSE gap between OLS and Kling--Gupta regression:
$\rho_{\mathrm{OLS}_{(0)}^*}^2 - (2 \rho_{\mathrm{OLS}_{(0)}^*} - 1) =
(1 - \rho_{\mathrm{OLS}_{(0)}^*})^2$. -/
theorem pop_nse_ols_sub_kg {P : Measure Ω} {X : Ω → κ → ℝ} {Y : Ω → ℝ} :
    popOlsCorrZero X Y P ^ 2 - (2 * popOlsCorrZero X Y P - 1) =
      (1 - popOlsCorrZero X Y P) ^ 2 := by
  ring

/-- Asymptotic NSE trade-off: for every second-moment model with positive-definite predictor
covariance, $2 \rho_{\mathrm{OLS}_{(0)}^*} - 1 \le \rho_{\mathrm{OLS}_{(0)}^*}^2$ with gap
$(1 - \rho_{\mathrm{OLS}_{(0)}^*})^2$. -/
theorem pop_nse_kg_le_ols {P : Measure Ω} {X : Ω → κ → ℝ} {Y : Ω → ℝ} :
    2 * popOlsCorrZero X Y P - 1 ≤ popOlsCorrZero X Y P ^ 2 := by
  nlinarith [sq_nonneg (1 - popOlsCorrZero X Y P)]

/-- Strict asymptotic NSE dominance of OLS over Kling--Gupta regression holds if and only if
$\rho_{\mathrm{OLS}_{(0)}^*} < 1$. -/
theorem pop_nse_kg_lt_ols_iff {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P)
    (hCov : (popCovMatrix X P).PosDef) :
    2 * popOlsCorrZero X Y P - 1 < popOlsCorrZero X Y P ^ 2 ↔
      popOlsCorrZero X Y P < 1 := by
  have hle := popOlsCorrZero_le_one hX2 hY2 hCov
  constructor
  · intro hlt
    by_contra hge
    have heq : popOlsCorrZero X Y P = 1 := le_antisymm hle (not_lt.mp hge)
    rw [heq] at hlt
    norm_num at hlt
  · intro hlt
    nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]

/-- Asymptotic Kling--Gupta NSE becomes strictly negative if and only if
$\rho_{\mathrm{OLS}_{(0)}^*} < 1 / 2$, whereas asymptotic OLS NSE is always nonnegative. -/
theorem pop_nse_kg_lt_zero_iff {P : Measure Ω} {X : Ω → κ → ℝ} {Y : Ω → ℝ} :
    2 * popOlsCorrZero X Y P - 1 < 0 ↔ popOlsCorrZero X Y P < 1 / 2 := by
  constructor <;> intro h <;> linarith

/-- Asymptotic KGE trade-off: $\sqrt{2}\,\rho_{\mathrm{OLS}_{(0)}^*} + 1 - \sqrt{2} \le
\rho_{\mathrm{OLS}_{(0)}^*}$ whenever $\rho_{\mathrm{OLS}_{(0)}^*} \le 1$. -/
theorem pop_kge_ols_le_kg {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P)
    (hCov : (popCovMatrix X P).PosDef) :
    √2 * popOlsCorrZero X Y P + 1 - √2 ≤ popOlsCorrZero X Y P := by
  have hle := popOlsCorrZero_le_one hX2 hY2 hCov
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  nlinarith

/-- Strict asymptotic KGE dominance of Kling--Gupta regression over OLS holds if and only if
$\rho_{\mathrm{OLS}_{(0)}^*} < 1$. -/
theorem pop_kge_ols_lt_kg_iff {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → κ → ℝ} {Y : Ω → ℝ}
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY2 : MemLp Y 2 P)
    (hCov : (popCovMatrix X P).PosDef) :
    √2 * popOlsCorrZero X Y P + 1 - √2 < popOlsCorrZero X Y P ↔
      popOlsCorrZero X Y P < 1 := by
  have hle := popOlsCorrZero_le_one hX2 hY2 hCov
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  constructor <;> intro h <;> nlinarith

/-- Asymptotic OLS KGE becomes strictly negative if and only if
$\rho_{\mathrm{OLS}_{(0)}^*} < 1 - 1 / \sqrt{2}$, whereas asymptotic Kling--Gupta KGE is always
nonnegative. -/
theorem pop_kge_ols_lt_zero_iff {P : Measure Ω} {X : Ω → κ → ℝ} {Y : Ω → ℝ} :
    √2 * popOlsCorrZero X Y P + 1 - √2 < 0 ↔ popOlsCorrZero X Y P < 1 - 1 / √2 := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : √2 * (1 - 1 / √2) = √2 - 1 := by
    field_simp [h2pos.ne']
  constructor <;> intro h <;> nlinarith

private lemma popOlsCorrZero_eq_of_identDistrib {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → κ → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X₂ ω j) 2 P) (hY2 : MemLp Y₂ 2 P) :
    popOlsCorrZero X₁ Y₁ P = popOlsCorrZero X₂ Y₂ P := by
  have hC := popCovMatrix_eq_of_identDistrib h hX2
  have hc := popCrossCovVec_eq_of_identDistrib h hX2 hY2
  have hV := variance_snd_eq_of_identDistrib h
  simp only [popOlsCorrZero_def, popOlsCorr_def, popOlsStdDev_def, popOlsSlopeVec_def, hC, hc, hV]

/-- Exact equality of infinite-training-set and independent test-set asymptotic OLS limits across
all four metrics (`MSE`, `NSE`, `L_KG`, `KGE`) when training and test data share the same joint
distribution. -/
theorem ae_tendsto_train_and_test_ols_same_limits {P : Measure Ω} [IsProbabilityMeasure P]
    {X Xtest : ℕ → Ω → κ → ℝ} {Y Ytest : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hindT : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hidT : ∀ i, IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hsame : IdentDistrib (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    let aOls := popOlsSlopeVec (X 0) (Y 0) P
    let bOls := popOlsInterceptVal (X 0) (Y 0) P
    let ρ := popOlsCorrZero (X 0) (Y 0) P
    ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n ↦ sampleMSEVec (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds (Var[Y 0; P] * (1 - ρ ^ 2))) ∧
      Filter.Tendsto
        (fun k ↦ sampleMSEVec (linearPred (sampleDesign Xtest k ω) aOls bOls)
          (sampleVec Ytest k ω)) Filter.atTop (nhds (Var[Y 0; P] * (1 - ρ ^ 2))) ∧
      Filter.Tendsto
        (fun n ↦ nashSutcliffeEfficiency (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds (ρ ^ 2)) ∧
      Filter.Tendsto
        (fun k ↦ nashSutcliffeEfficiency (linearPred (sampleDesign Xtest k ω) aOls bOls)
          (sampleVec Ytest k ω)) Filter.atTop (nhds (ρ ^ 2)) ∧
      Filter.Tendsto
        (fun n ↦ klingGuptaLoss (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds (2 * (1 - ρ) ^ 2)) ∧
      Filter.Tendsto
        (fun k ↦ klingGuptaLoss (linearPred (sampleDesign Xtest k ω) aOls bOls)
          (sampleVec Ytest k ω)) Filter.atTop (nhds (2 * (1 - ρ) ^ 2)) ∧
      Filter.Tendsto
        (fun n ↦ klingGuptaEfficiency (olsTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds (√2 * ρ + 1 - √2)) ∧
      Filter.Tendsto
        (fun k ↦ klingGuptaEfficiency (linearPred (sampleDesign Xtest k ω) aOls bOls)
          (sampleVec Ytest k ω)) Filter.atTop (nhds (√2 * ρ + 1 - √2)) := by
  intro aOls bOls ρ
  have hXT2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P := fun j ↦
    ((hsame.comp measurable_fst).comp (measurable_pi_apply j)).memLp_iff.mpr (hX2 j)
  have hYT2 : MemLp (Ytest 0) 2 P := (hsame.comp measurable_snd).memLp_iff.mpr hY2
  have hCovT : popCovMatrix (Xtest 0) P = popCovMatrix (X 0) P :=
    popCovMatrix_eq_of_identDistrib hsame hX2
  have hCrossT : popCrossCovVec (Xtest 0) (Ytest 0) P = popCrossCovVec (X 0) (Y 0) P :=
    popCrossCovVec_eq_of_identDistrib hsame hX2 hY2
  have hMeanXT : popMeanVec (Xtest 0) P = popMeanVec (X 0) P :=
    popMeanVec_eq_of_identDistrib hsame
  have hMeanYT : ∫ ω, Ytest 0 ω ∂P = ∫ ω, Y 0 ω ∂P :=
    integral_snd_eq_of_identDistrib hsame
  have hVarYT : Var[Ytest 0; P] = Var[Y 0; P] :=
    variance_snd_eq_of_identDistrib hsame
  have hRhoT : popOlsCorrZero (Xtest 0) (Ytest 0) P = ρ :=
    popOlsCorrZero_eq_of_identDistrib hsame hX2 hY2
  have haEq : popOlsSlopeVec (Xtest 0) (Ytest 0) P = aOls := by
    simp only [aOls, popOlsSlopeVec_def, hCovT, hCrossT]
  have hbEq : popOlsInterceptVal (Xtest 0) (Ytest 0) P = bOls := by
    rw [popOlsInterceptVal_def, hMeanYT, hMeanXT, haEq]
    exact (popOlsInterceptVal_def (X 0) (Y 0) P).symm
  have hCovPosT : (popCovMatrix (Xtest 0) P).PosDef := hCovT.symm ▸ hCov
  have hVarPosT : 0 < Var[Ytest 0; P] := hVarYT.symm ▸ hYvar
  have hMeanNeT : ∫ ω, Ytest 0 ω ∂P ≠ 0 := hMeanYT.symm ▸ hYmean
  have hCrossNeT : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0 := hCrossT.symm ▸ hcross
  filter_upwards
    [ae_tendsto_train_sampleMSEVec_ols hind hid hX2 hY2 hCov hYvar,
     ae_tendsto_test_sampleMSEVec_ols hindT hidT hXT2 hYT2 hCovPosT,
     ae_tendsto_train_nse_ols hind hid hX2 hY2 hCov hYvar,
     ae_tendsto_test_nse_ols hindT hidT hXT2 hYT2 hCovPosT hVarPosT,
     ae_tendsto_train_klingGuptaLoss_ols hind hid hX2 hY2 hCov hYvar hYmean hcross,
     ae_tendsto_test_klingGuptaLoss_ols hindT hidT hXT2 hYT2 hCovPosT hVarPosT hMeanNeT hCrossNeT,
     ae_tendsto_train_kge_ols hind hid hX2 hY2 hCov hYvar hYmean hcross,
     ae_tendsto_test_kge_ols hindT hidT hXT2 hYT2 hCovPosT hVarPosT hMeanNeT hCrossNeT]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [haEq, hbEq, hVarYT, hRhoT] at h2
  rw [haEq, hbEq, hRhoT] at h4 h6 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Exact equality of infinite-training-set and independent test-set asymptotic Kling--Gupta
limits across all four metrics (`MSE`, `NSE`, `L_KG`, `KGE`) when training and test data share the
same joint distribution. -/
theorem ae_tendsto_train_and_test_kg_same_limits {P : Measure Ω} [IsProbabilityMeasure P]
    {X Xtest : ℕ → Ω → κ → ℝ} {Y Ytest : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hindT : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P)
    (hidT : ∀ i, IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P)
    (hsame : IdentDistrib (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X 0 ω j) 2 P) (hY2 : MemLp (Y 0) 2 P)
    (hCov : (popCovMatrix (X 0) P).PosDef) (hYvar : 0 < Var[Y 0; P])
    (hYmean : ∫ ω, Y 0 ω ∂P ≠ 0) (hcross : popCrossCovVec (X 0) (Y 0) P ≠ 0) :
    let aKg := popKgSlopeVec (X 0) (Y 0) P
    let bKg := popKgInterceptVal (X 0) (Y 0) P
    let ρ := popOlsCorrZero (X 0) (Y 0) P
    ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n ↦ sampleMSEVec (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds (2 * Var[Y 0; P] * (1 - ρ))) ∧
      Filter.Tendsto
        (fun k ↦ sampleMSEVec (linearPred (sampleDesign Xtest k ω) aKg bKg)
          (sampleVec Ytest k ω)) Filter.atTop (nhds (2 * Var[Y 0; P] * (1 - ρ))) ∧
      Filter.Tendsto
        (fun n ↦ nashSutcliffeEfficiency (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds (2 * ρ - 1)) ∧
      Filter.Tendsto
        (fun k ↦ nashSutcliffeEfficiency (linearPred (sampleDesign Xtest k ω) aKg bKg)
          (sampleVec Ytest k ω)) Filter.atTop (nhds (2 * ρ - 1)) ∧
      Filter.Tendsto
        (fun n ↦ klingGuptaLoss (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds ((1 - ρ) ^ 2)) ∧
      Filter.Tendsto
        (fun k ↦ klingGuptaLoss (linearPred (sampleDesign Xtest k ω) aKg bKg)
          (sampleVec Ytest k ω)) Filter.atTop (nhds ((1 - ρ) ^ 2)) ∧
      Filter.Tendsto
        (fun n ↦ klingGuptaEfficiency (kgTrainPred (sampleDesign X n ω) (sampleVec Y n ω))
          (sampleVec Y n ω)) Filter.atTop (nhds ρ) ∧
      Filter.Tendsto
        (fun k ↦ klingGuptaEfficiency (linearPred (sampleDesign Xtest k ω) aKg bKg)
          (sampleVec Ytest k ω)) Filter.atTop (nhds ρ) := by
  intro aKg bKg ρ
  have hXT2 : ∀ j, MemLp (fun ω ↦ Xtest 0 ω j) 2 P := fun j ↦
    ((hsame.comp measurable_fst).comp (measurable_pi_apply j)).memLp_iff.mpr (hX2 j)
  have hYT2 : MemLp (Ytest 0) 2 P := (hsame.comp measurable_snd).memLp_iff.mpr hY2
  have hCovT : popCovMatrix (Xtest 0) P = popCovMatrix (X 0) P :=
    popCovMatrix_eq_of_identDistrib hsame hX2
  have hCrossT : popCrossCovVec (Xtest 0) (Ytest 0) P = popCrossCovVec (X 0) (Y 0) P :=
    popCrossCovVec_eq_of_identDistrib hsame hX2 hY2
  have hMeanXT : popMeanVec (Xtest 0) P = popMeanVec (X 0) P :=
    popMeanVec_eq_of_identDistrib hsame
  have hMeanYT : ∫ ω, Ytest 0 ω ∂P = ∫ ω, Y 0 ω ∂P :=
    integral_snd_eq_of_identDistrib hsame
  have hVarYT : Var[Ytest 0; P] = Var[Y 0; P] :=
    variance_snd_eq_of_identDistrib hsame
  have hRhoT : popOlsCorrZero (Xtest 0) (Ytest 0) P = ρ :=
    popOlsCorrZero_eq_of_identDistrib hsame hX2 hY2
  have haEq : popKgSlopeVec (Xtest 0) (Ytest 0) P = aKg := by
    simp only [aKg, popKgSlopeVec_def, popOlsStdDev_def, popOlsSlopeVec_def, hCovT, hCrossT, hVarYT]
  have hbEq : popKgInterceptVal (Xtest 0) (Ytest 0) P = bKg := by
    rw [popKgInterceptVal_def, hMeanYT, hMeanXT, haEq]
    exact (popKgInterceptVal_def (X 0) (Y 0) P).symm
  have hCovPosT : (popCovMatrix (Xtest 0) P).PosDef := hCovT.symm ▸ hCov
  have hVarPosT : 0 < Var[Ytest 0; P] := hVarYT.symm ▸ hYvar
  have hMeanNeT : ∫ ω, Ytest 0 ω ∂P ≠ 0 := hMeanYT.symm ▸ hYmean
  have hCrossNeT : popCrossCovVec (Xtest 0) (Ytest 0) P ≠ 0 := hCrossT.symm ▸ hcross
  filter_upwards
    [ae_tendsto_train_sampleMSEVec_kg hind hid hX2 hY2 hCov hYvar hcross,
     ae_tendsto_test_sampleMSEVec_kg hindT hidT hXT2 hYT2 hCovPosT hCrossNeT,
     ae_tendsto_train_nse_kg hind hid hX2 hY2 hCov hYvar hcross,
     ae_tendsto_test_nse_kg hindT hidT hXT2 hYT2 hCovPosT hVarPosT hCrossNeT,
     ae_tendsto_train_klingGuptaLoss_kg hind hid hX2 hY2 hCov hYvar hYmean hcross,
     ae_tendsto_test_klingGuptaLoss_kg hindT hidT hXT2 hYT2 hCovPosT hVarPosT hMeanNeT hCrossNeT,
     ae_tendsto_train_kge_kg hind hid hX2 hY2 hCov hYvar hYmean hcross,
     ae_tendsto_test_kge_kg hindT hidT hXT2 hYT2 hCovPosT hVarPosT hMeanNeT hCrossNeT]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [haEq, hbEq, hVarYT, hRhoT] at h2
  rw [haEq, hbEq, hRhoT] at h4 h6 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end AsymptoticTradeOffs

end Papers.arxiv_2606_09391
