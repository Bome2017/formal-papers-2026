module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.Consistency
public import Papers.arxiv_2603_16321.CausalDecomposition
public import Papers.arxiv_2603_16321.PairwiseTopology
public import Papers.arxiv_2603_16321.QuantumMediators
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Statistical Estimation, Cluster-Robust Inference, Bootstrap, and Model Validation

This module formalizes the pooled ordinary least squares (OLS) estimation procedure, sample-level
Eicker--Huber--White cluster-robust covariance and standard errors, paired nonparametric percentile
bootstrap confidence intervals, and model-validation diagnostics from Kesiku and Garcia-Zapirain
(`arXiv:2603.16321v1`).

## Main declarations

- **Stacked dataset & pooled OLS estimators**:
  `StackedObsIndex`, `card_stackedObsIndex`, `pooledDatasetTuple`, `pooledMediatorEstimate`,
  `pooledMediatorEstimate_pureState_relations`, `pooledMediatorEstimate_eq_olsTwo`,
  `mkOutcomeParams`, `outcomeIntercept`, `outcomeDirectEffect`, `outcomeMediatorSlope`,
  `mkOutcomeParams_eta`, `pairedClusterDesign`, `pooledOutcomeDesign`, `pooledOutcomeResponse`,
  `olsObjective_pooledOutcomeDesign`, `pooledOutcomeOlsEstimate`, `isMinOn_pooledOutcomeOls_iff`,
  `pooledOutcomeOlsEstimate_eq_pooledOlsEstimate`.
- **Cluster-robust standard errors**:
  `clusterResidualVec`, `clusterScoreVec`, `sum_clusterScoreVec_eq_zero_of_normalEq`,
  `clusterMeatMatrix`, `clusterMeatMatrix_eq_sum_sandwich`, `clusterMeatMatrix_isSymm`,
  `clusterMeatMatrix_posSemidef`, `clusterRobustCov`,
  `gramMatrix_mul_clusterRobustCov_mul_gramMatrix`, `clusterRobustCov_isSymm`,
  `clusterRobustCov_posSemidef`, `clusterRobustCov_diag_nonneg`,
  `clusterRobustCov_eq_zero_of_residuals_zero`, `clusterRobustSE`, `clusterRobustSE_nonneg`,
  `clusterRobustSE_sq`, `clusterRobustSE_eq_zero_of_residuals_zero`.
- **Nonparametric percentile bootstrap**:
  `bootstrapMediatorEstimate`, `bootstrapOutcomeEstimate`, `bootstrapIndirectReplicate`,
  `bootstrapTotalIndirectReplicate`, `bootstrapQuantileIndex`, `empiricalBootstrapQuantile`,
  `empiricalBootstrapQuantile_mono`, `percentileBootstrapCI`, `percentileBootstrapCI_fst_le_snd`,
  `percentileBootstrapCI_mem_sample_range`, `percentileBootstrapCI95`,
  `percentileBootstrapCI95_fst_le_snd`.
- **Model validation, normal-equation identity & interaction specification**:
  `relativeConsistencyError`, `passesGoodnessOfFit`, `pooledOls_empiricalATE_eq_decomp`,
  `relativeConsistencyError_eq_zero_of_normalEq`, `passesGoodnessOfFit_of_normalEq`,
  `passesGoodnessOfFit_pooledOutcomeOlsEstimate`, `mkAugmentedParams`,
  `augmentedInteractionDesign`, `augmentedInteractionDesign_mulVec_mkAugmentedParams`,
  `exists_interacting_dgp_passesGoodnessOfFit`.
- **End-to-end four-qubit quantum circuit causal mediation pipeline**:
  `fourQubitCircuitSampleState`, `fourQubitCircuitMediators`, `fourQubitCircuitOutcomes`,
  `fourQubit_deep_vs_pairwise_causal_pipeline`.

## Source correspondence

Source: `arXiv:2603.16321v1`:

- Section 4 (*Statistical Estimation and Inference*) and Appendix E.1 (`sec:inference`,
  Definitions *Stacked Dataset* and *OLS Estimators*): `StackedObsIndex`, `card_stackedObsIndex`,
  `pooledDatasetTuple`, `pooledMediatorEstimate`, `pooledMediatorEstimate_eq_olsTwo`,
  `pairedClusterDesign`, `pooledOutcomeDesign`, `olsObjective_pooledOutcomeDesign`,
  `pooledOutcomeOlsEstimate`.
- Section 4 and Appendix E.2 (Definition *Cluster-Robust Standard Errors*): `clusterResidualVec`,
  `clusterScoreVec`, `clusterMeatMatrix`, `clusterMeatMatrix_eq_sum_sandwich`, `clusterRobustCov`,
  `clusterRobustSE`.
- Section 4 and Appendix E.3 (Definition *Nonparametric Percentile Bootstrap*):
  `bootstrapMediatorEstimate`, `bootstrapOutcomeEstimate`, `bootstrapIndirectReplicate`,
  `bootstrapTotalIndirectReplicate`, `empiricalBootstrapQuantile`, `percentileBootstrapCI`,
  `percentileBootstrapCI95`.
- Section 4 (*Model Validation*) and Appendix E.4 (Definition *Relative Consistency Error* and
  Proposition *Goodness-of-Fit Criterion*): `relativeConsistencyError`, `passesGoodnessOfFit`,
  `pooledOls_empiricalATE_eq_decomp`, `augmentedInteractionDesign`,
  `exists_interacting_dgp_passesGoodnessOfFit`.

## Formalization notes

In `arXiv:2603.16321v1`, Section 4 (*Model Validation*) and Appendix E.4 define the relative
consistency error
$\epsilon_{\mathrm{rel}} =
\frac{|\widehat{\mathrm{ATE}} - (\hat{\tau} + \hat{\bm{\beta}}^\top \hat{\bm{\alpha}})|}
{|\widehat{\mathrm{ATE}}| + 10^{-12}}$
and propose $\epsilon_{\mathrm{rel}} < 0.05$ as a goodness-of-fit criterion confirming that the
linear additive model captures the causal structure without systematic bias. For any paired dataset
$(M, Y)$ with $0 < N$, the normal equations of the pooled OLS regression with an intercept column
$\mathbf{1}$ and binary treatment indicator $t \in \{0, 1\}$ force
$\widehat{\mathrm{ATE}} = \hat{\tau} + \hat{\bm{\beta}}^\top \hat{\bm{\alpha}}$ identically for
every normal-equation solution $(\hat{\tau}_0, \hat{\tau}, \hat{\bm{\beta}})$
(`pooledOls_empiricalATE_eq_decomp`), so $\epsilon_{\mathrm{rel}} = 0 < 0.05$ holds algebraically
(`relativeConsistencyError_eq_zero_of_normalEq`, `passesGoodnessOfFit_of_normalEq`) even when the
data-generating process contains strong treatment-mediator interactions $t \cdot M$ that bias
$\hat{\tau}$ away from the true natural direct effect
(`exists_interacting_dgp_passesGoodnessOfFit`). Testing `NoTreatmentMediatorInteraction` therefore
requires the augmented interaction specification
$Y_{s,t} = \tau_0 + \tau t + \bm{\beta}^\top \bm{M}_{s,t} + \bm{\gamma}^\top (t \bm{M}_{s,t}) +
u_{s,t}$ (`augmentedInteractionDesign`) also discussed in Section 4.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2603_16321

/-! ### 1. Stacked Dataset and Pooled OLS Estimators -/

section PooledOlsEstimators

/-- Index type `Fin N × Bool` of the pooled dataset across $N$ paired samples and binary treatment
arms $t \in \{\mathrm{false}, \mathrm{true}\}$. -/
abbrev StackedObsIndex (N : ℕ) : Type := Fin N × Bool

/-- The pooled dataset over $N$ paired samples contains $2N$ observations. -/
theorem card_stackedObsIndex (N : ℕ) : Fintype.card (StackedObsIndex N) = 2 * N := by
  simp [StackedObsIndex, mul_comm]

/-- Observation tuple $(t, \bm{M}_{s,t}, Y_{s,t})$ at index $p = (s, t)$ in the pooled dataset
$\mathcal{D}_{\mathrm{pooled}}$. -/
def pooledDatasetTuple {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    (p : StackedObsIndex N) : Bool × (Fin K → ℝ) × ℝ :=
  (p.2, M p.1 p.2, Y p.1 p.2)

lemma pooledDatasetTuple_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    (p : StackedObsIndex N) :
    pooledDatasetTuple M Y p = (p.2, M p.1 p.2, Y p.1 p.2) := by rfl

@[simp, grind =]
lemma pooledDatasetTuple_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    (p : StackedObsIndex N) :
    pooledDatasetTuple M Y p = (p.2, M p.1 p.2, Y p.1 p.2) := by rfl

/-- Pooled estimator $\hat{\bm{\alpha}} = N^{-1} \sum_{s=1}^N (\bm{M}_{s,1} - \bm{M}_{s,0})$ of the
architectural treatment effect on the $K$ mediators. -/
noncomputable def pooledMediatorEstimate {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, (M s true k - M s false k)

lemma pooledMediatorEstimate_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) :
    pooledMediatorEstimate M = fun k ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, (M s true k - M s false k) := by
  rfl

@[simp, grind =]
lemma pooledMediatorEstimate_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) (k : Fin K) :
    pooledMediatorEstimate M k = (N : ℝ)⁻¹ * ∑ s : Fin N, (M s true k - M s false k) := by rfl

lemma pooledMediatorEstimate_eq_empiricalATE {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (k : Fin K) :
    pooledMediatorEstimate M k = empiricalATE (fun s t ↦ M s t k) := by rfl

lemma pooledMediatorEstimate_seq_eq_sum_range {N K : ℕ} (M_seq : ℕ → Bool → Fin K → ℝ)
    (k : Fin K) :
    pooledMediatorEstimate (fun s : Fin N ↦ M_seq s) k =
      (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, (M_seq s true k - M_seq s false k) := by
  rw [pooledMediatorEstimate_apply,
    Fin.sum_univ_eq_sum_range (fun s ↦ M_seq s true k - M_seq s false k) N]

/-- For normalized pure bipartite states $\psi_{s,t}$, the empirical mediator shift vector
$\hat{\bm{\alpha}}$ inherits the linear pure-state relations
$\hat{\alpha}_3 = 2 \hat{\alpha}_0$ and $\hat{\alpha}_2 = -\hat{\alpha}_1$. -/
theorem pooledMediatorEstimate_pureState_relations {N n : ℕ}
    (ψ : Fin N → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ (s : Fin N) (t : Bool), QuantumInformation.IsNormalizedState (ψ s t)) :
    pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) 3 =
      2 * pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) 0 ∧
    pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) 2 =
      -pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) 1 := by
  constructor
  · simp only [pooledMediatorEstimate_apply, mediatorVector_three, mediatorVector_zero]
    have hterm : ∀ s : Fin N,
        bipartiteMutualInfo (ψ s true) - bipartiteMutualInfo (ψ s false) =
          2 * (entanglementEntropy (ψ s true) - entanglementEntropy (ψ s false)) := fun s ↦ by
      rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ s true),
        bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ s false)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  · simp only [pooledMediatorEstimate_apply, mediatorVector_two, mediatorVector_one]
    have hterm : ∀ s : Fin N,
        subsystemLinearEntropy (ψ s true) - subsystemLinearEntropy (ψ s false) =
          -(subsystemPurity (ψ s true) - subsystemPurity (ψ s false)) := fun s ↦ by
      rw [subsystemLinearEntropy_eq_one_sub_subsystemPurity,
        subsystemLinearEntropy_eq_one_sub_subsystemPurity]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    ring

/-- For $0 < N$, the paired difference estimator `pooledMediatorEstimate M k` coincides with the
OLS treatment slope from regressing $M_{s,t,k}$ on an intercept and binary treatment indicator over
`Fin N × Bool`. -/
theorem pooledMediatorEstimate_eq_olsTwo {N K : ℕ} (hN : 0 < N)
    (M : Fin N → Bool → Fin K → ℝ) (k : Fin K) :
    pooledMediatorEstimate M k =
      ProbabilityTheory.multipleOlsEstimate
        (ProbabilityTheory.designMatrixTwo
          (fun _ : Fin N × Bool ↦ (1 : ℝ))
          (fun p : Fin N × Bool ↦ if p.2 then 1 else 0))
        (fun p : Fin N × Bool ↦ M p.1 p.2 k) 1 := by
  let f₁ : Fin N × Bool → ℝ := fun _ ↦ 1
  let f₂ : Fin N × Bool → ℝ := fun p ↦ if p.2 then 1 else 0
  let y : Fin N × Bool → ℝ := fun p ↦ M p.1 p.2 k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hf1_sq : (∑ p : Fin N × Bool, f₁ p ^ 2) = 2 * (N : ℝ) := by
    rw [Fintype.sum_prod_type]; simp [f₁, mul_comm]
  have hf2_sq : (∑ p : Fin N × Bool, f₂ p ^ 2) = (N : ℝ) := by
    rw [Fintype.sum_prod_type]; simp [f₂]
  have hf12 : (∑ p : Fin N × Bool, f₁ p * f₂ p) = (N : ℝ) := by
    rw [Fintype.sum_prod_type]; simp [f₁, f₂]
  have hdet_eq : ProbabilityTheory.gramDetTwo f₁ f₂ = (N : ℝ) ^ 2 := by
    rw [ProbabilityTheory.gramDetTwo_def, hf1_sq, hf2_sq, hf12]; ring
  have hdet_pos : 0 < ProbabilityTheory.gramDetTwo f₁ f₂ := by
    rw [hdet_eq]; exact sq_pos_of_pos hN_pos
  rw [ProbabilityTheory.multipleOlsEstimate_designMatrixTwo_one hdet_pos y,
    ProbabilityTheory.olsTwoEstimate₂_def, hdet_eq, hf1_sq, hf12]
  have hf1y : (∑ p : Fin N × Bool, f₁ p * y p) =
      (∑ s : Fin N, M s true k) + ∑ s : Fin N, M s false k := by
    rw [Fintype.sum_prod_type]; simp [f₁, y, Finset.sum_add_distrib]
  have hf2y : (∑ p : Fin N × Bool, f₂ p * y p) = ∑ s : Fin N, M s true k := by
    rw [Fintype.sum_prod_type]; simp [f₂, y]
  rw [hf1y, hf2y, pooledMediatorEstimate_apply, Finset.sum_sub_distrib]
  field_simp
  ring

/-- Packs outcome regression parameters $(\tau_0, \tau, \bm{\beta})$ into `Fin (K + 2) → ℝ`. -/
def mkOutcomeParams {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) : Fin (K + 2) → ℝ :=
  Fin.cons τ₀ (Fin.cons τ β)

lemma mkOutcomeParams_def {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    mkOutcomeParams τ₀ τ β = Fin.cons τ₀ (Fin.cons τ β) := by rfl

@[simp, grind =]
lemma mkOutcomeParams_zero {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    mkOutcomeParams τ₀ τ β 0 = τ₀ := by rw [mkOutcomeParams_def, Fin.cons_zero]

@[simp, grind =]
lemma mkOutcomeParams_one {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    mkOutcomeParams τ₀ τ β 1 = τ := by rw [mkOutcomeParams_def, Fin.cons_one, Fin.cons_zero]

@[simp, grind =]
lemma mkOutcomeParams_succ_succ {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) (k : Fin K) :
    mkOutcomeParams τ₀ τ β k.succ.succ = β k := by
  rw [mkOutcomeParams_def, Fin.cons_succ, Fin.cons_succ]

/-- Extracts the intercept parameter $\tau_0 = \theta_0$ from $\theta \in \mathbb{R}^{K+2}$. -/
def outcomeIntercept {K : ℕ} (θ : Fin (K + 2) → ℝ) : ℝ := θ 0

lemma outcomeIntercept_def {K : ℕ} (θ : Fin (K + 2) → ℝ) : outcomeIntercept θ = θ 0 := by rfl

@[simp, grind =]
lemma outcomeIntercept_mkOutcomeParams {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    outcomeIntercept (mkOutcomeParams τ₀ τ β) = τ₀ := by
  rw [outcomeIntercept_def, mkOutcomeParams_zero]

/-- Extracts the direct treatment effect parameter $\tau = \theta_1$ from
$\theta \in \mathbb{R}^{K+2}$. -/
def outcomeDirectEffect {K : ℕ} (θ : Fin (K + 2) → ℝ) : ℝ := θ 1

lemma outcomeDirectEffect_def {K : ℕ} (θ : Fin (K + 2) → ℝ) :
    outcomeDirectEffect θ = θ 1 := by rfl

@[simp, grind =]
lemma outcomeDirectEffect_mkOutcomeParams {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    outcomeDirectEffect (mkOutcomeParams τ₀ τ β) = τ := by
  rw [outcomeDirectEffect_def, mkOutcomeParams_one]

/-- Extracts the $K$-vector of mediator slopes $\bm{\beta}$ from $\theta \in \mathbb{R}^{K+2}$. -/
def outcomeMediatorSlope {K : ℕ} (θ : Fin (K + 2) → ℝ) : Fin K → ℝ := fun k ↦ θ k.succ.succ

lemma outcomeMediatorSlope_def {K : ℕ} (θ : Fin (K + 2) → ℝ) :
    outcomeMediatorSlope θ = fun k ↦ θ k.succ.succ := by rfl

lemma outcomeMediatorSlope_apply {K : ℕ} (θ : Fin (K + 2) → ℝ) (k : Fin K) :
    outcomeMediatorSlope θ k = θ k.succ.succ := by rfl

@[simp, grind =]
lemma outcomeMediatorSlope_mkOutcomeParams {K : ℕ} (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    outcomeMediatorSlope (mkOutcomeParams τ₀ τ β) = β := by
  ext k; rw [outcomeMediatorSlope_apply, mkOutcomeParams_succ_succ]

/-- Eta-expansion reconstructing any parameter vector $\theta \in \mathbb{R}^{K+2}$ from its
intercept, direct-effect, and mediator-slope components. -/
theorem mkOutcomeParams_eta {K : ℕ} (θ : Fin (K + 2) → ℝ) :
    mkOutcomeParams (outcomeIntercept θ) (outcomeDirectEffect θ) (outcomeMediatorSlope θ) = θ := by
  ext j
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i) j
  · rw [mkOutcomeParams_zero, outcomeIntercept_def]
  · rw [Fin.succ_zero_eq_one, mkOutcomeParams_one, outcomeDirectEffect_def]
  · rw [mkOutcomeParams_succ_succ, outcomeMediatorSlope_apply]

private lemma sum_fin_succ_succ {K : ℕ} (f : Fin (K + 2) → ℝ) :
    (∑ j : Fin (K + 2), f j) = f 0 + f 1 + ∑ k : Fin K, f k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, add_assoc]

/-- Two-row $2 \times (K + 2)$ cluster design matrix $\bm{X}_s$ for paired sample $s$, with rows
$(1, \mathbf{1}_{t = \mathrm{true}}, \bm{M}_{s,t})$ indexed by $t \in \mathrm{Bool}$. -/
def pairedClusterDesign {K : ℕ} (M_s : Bool → Fin K → ℝ) : Matrix Bool (Fin (K + 2)) ℝ :=
  Matrix.of fun t ↦ mkOutcomeParams 1 (if t then 1 else 0) (M_s t)

lemma pairedClusterDesign_def {K : ℕ} (M_s : Bool → Fin K → ℝ) :
    pairedClusterDesign M_s =
      Matrix.of fun t ↦ mkOutcomeParams 1 (if t then 1 else 0) (M_s t) := by rfl

@[simp, grind =]
lemma pairedClusterDesign_apply {K : ℕ} (M_s : Bool → Fin K → ℝ) (t : Bool) (j : Fin (K + 2)) :
    pairedClusterDesign M_s t j = mkOutcomeParams 1 (if t then 1 else 0) (M_s t) j := by rfl

/-- Matrix-vector product of `pairedClusterDesign M_s` with any outcome parameter vector
$\theta \in \mathbb{R}^{K+2}$. -/
theorem pairedClusterDesign_mulVec {K : ℕ} (M_s : Bool → Fin K → ℝ)
    (θ : Fin (K + 2) → ℝ) (t : Bool) :
    (pairedClusterDesign M_s *ᵥ θ) t =
      outcomeIntercept θ + (if t then outcomeDirectEffect θ else 0) +
        ∑ k : Fin K, outcomeMediatorSlope θ k * M_s t k := by
  rw [Matrix.mulVec, dotProduct, sum_fin_succ_succ]
  simp only [pairedClusterDesign_apply, mkOutcomeParams_zero, mkOutcomeParams_one,
    mkOutcomeParams_succ_succ, outcomeIntercept_def, outcomeDirectEffect_def,
    outcomeMediatorSlope_apply, one_mul]
  cases t <;> simp only [↓reduceIte, Bool.false_eq_true, zero_mul, one_mul] <;>
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ mul_comm (M_s _ k) _)

@[simp]
theorem pairedClusterDesign_mulVec_mkOutcomeParams {K : ℕ} (M_s : Bool → Fin K → ℝ)
    (τ₀ τ : ℝ) (β : Fin K → ℝ) (t : Bool) :
    (pairedClusterDesign M_s *ᵥ mkOutcomeParams τ₀ τ β) t =
      τ₀ + (if t then τ else 0) + ∑ k : Fin K, β k * M_s t k := by
  rw [pairedClusterDesign_mulVec]; simp

/-- Stacked $2N \times (K + 2)$ pooled outcome design matrix $\bm{X}$ over `Fin N × Bool`. -/
def pooledOutcomeDesign {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) :
    Matrix (Fin N × Bool) (Fin (K + 2)) ℝ :=
  Matrix.of fun p ↦ pairedClusterDesign (M p.1) p.2

lemma pooledOutcomeDesign_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) :
    pooledOutcomeDesign M = Matrix.of fun p ↦ pairedClusterDesign (M p.1) p.2 := by rfl

@[simp, grind =]
lemma pooledOutcomeDesign_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (p : Fin N × Bool) (j : Fin (K + 2)) :
    pooledOutcomeDesign M p j = pairedClusterDesign (M p.1) p.2 j := by rfl

lemma pooledOutcomeDesign_mulVec {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (θ : Fin (K + 2) → ℝ) (p : Fin N × Bool) :
    (pooledOutcomeDesign M *ᵥ θ) p = (pairedClusterDesign (M p.1) *ᵥ θ) p.2 := by rfl

/-- Stacked $2N$-dimensional outcome response vector $\bm{Y}$ over `Fin N × Bool`. -/
def pooledOutcomeResponse {N : ℕ} (Y : Fin N → Bool → ℝ) : (Fin N × Bool) → ℝ :=
  fun p ↦ Y p.1 p.2

lemma pooledOutcomeResponse_def {N : ℕ} (Y : Fin N → Bool → ℝ) :
    pooledOutcomeResponse Y = fun p ↦ Y p.1 p.2 := by rfl

@[simp, grind =]
lemma pooledOutcomeResponse_apply {N : ℕ} (Y : Fin N → Bool → ℝ) (p : Fin N × Bool) :
    pooledOutcomeResponse Y p = Y p.1 p.2 := by rfl

/-- Least-squares objective of the pooled outcome regression:
$\sum_{s=1}^N \sum_{t \in \{0,1\}} (Y_{s,t} - \tau_0 - \tau t - \bm{\beta}^\top \bm{M}_{s,t})^2$.
-/
theorem olsObjective_pooledOutcomeDesign {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (τ₀ τ : ℝ) (β : Fin K → ℝ) :
    ProbabilityTheory.olsObjective (pooledOutcomeDesign M) (pooledOutcomeResponse Y)
        (mkOutcomeParams τ₀ τ β) =
      ∑ s : Fin N, ∑ t : Bool,
        (Y s t - τ₀ - (if t then τ else 0) - ∑ k : Fin K, β k * M s t k) ^ 2 := by
  rw [ProbabilityTheory.olsObjective_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pooledOutcomeResponse_apply, pooledOutcomeDesign_mulVec,
    pairedClusterDesign_mulVec_mkOutcomeParams]
  ring

/-- Pooled OLS estimator $\hat{\bm{\theta}} = (\hat{\tau}_0, \hat{\tau}, \hat{\bm{\beta}})$ on the
stacked $2N \times (K + 2)$ outcome regression design. -/
noncomputable def pooledOutcomeOlsEstimate {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) : Fin (K + 2) → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (pooledOutcomeDesign M) (pooledOutcomeResponse Y)

lemma pooledOutcomeOlsEstimate_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) :
    pooledOutcomeOlsEstimate M Y =
      ProbabilityTheory.multipleOlsEstimate (pooledOutcomeDesign M) (pooledOutcomeResponse Y) := by
  rfl

/-- Under full column rank (`IsUnit (gramMatrix (pooledOutcomeDesign M)).det`), a parameter vector
$\theta$ globally minimizes the pooled OLS objective if and only if
$\theta = \mathrm{pooledOutcomeOlsEstimate}\ M\ Y$. -/
theorem isMinOn_pooledOutcomeOls_iff {N K : ℕ} {M : Fin N → Bool → Fin K → ℝ}
    (hM : IsUnit (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det)
    (Y : Fin N → Bool → ℝ) (θ : Fin (K + 2) → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective (pooledOutcomeDesign M) (pooledOutcomeResponse Y))
      Set.univ θ ↔ θ = pooledOutcomeOlsEstimate M Y := by
  rw [pooledOutcomeOlsEstimate_def]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hM
    (pooledOutcomeResponse Y) θ

lemma pooledOutcomeDesign_eq_stackedDesignMatrix {N K : ℕ} (M_seq : ℕ → Bool → Fin K → ℝ) :
    pooledOutcomeDesign (fun s : Fin N ↦ M_seq s) =
      ProbabilityTheory.stackedDesignMatrix (fun s ↦ pairedClusterDesign (M_seq s)) N := by
  ext p j; simp

lemma pooledOutcomeResponse_eq_stackedResponseVec {N : ℕ} (Y_seq : ℕ → Bool → ℝ) :
    pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s) =
      ProbabilityTheory.stackedResponseVec Y_seq N := by
  ext p; simp

/-- For $0 < N$, `pooledOutcomeOlsEstimate` on the first $N$ clusters of `(M_seq, Y_seq)` coincides
with the cluster-averaged estimator `ProbabilityTheory.pooledOlsEstimate`. -/
theorem pooledOutcomeOlsEstimate_eq_pooledOlsEstimate {N K : ℕ} (hN : 0 < N)
    (M_seq : ℕ → Bool → Fin K → ℝ) (Y_seq : ℕ → Bool → ℝ) :
    pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s) (fun s : Fin N ↦ Y_seq s) =
      ProbabilityTheory.pooledOlsEstimate (fun s ↦ pairedClusterDesign (M_seq s)) Y_seq N := by
  rw [pooledOutcomeOlsEstimate_def, pooledOutcomeDesign_eq_stackedDesignMatrix,
    pooledOutcomeResponse_eq_stackedResponseVec,
    ProbabilityTheory.multipleOlsEstimate_stackedDesignMatrix_eq_pooledOlsEstimate _ _ hN]

end PooledOlsEstimators

/-! ### 2. Cluster-Robust Standard Errors -/

section ClusterRobustInference

/-- Paired two-element residual vector $\hat{\bm{u}}_s = \bm{Y}_s - \bm{X}_s \hat{\bm{\theta}}$ for
sample cluster $s$. -/
def clusterResidualVec {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (s : Fin N) : Bool → ℝ :=
  Y s - pairedClusterDesign (M s) *ᵥ θ_hat

lemma clusterResidualVec_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (s : Fin N) :
    clusterResidualVec M Y θ_hat s = Y s - pairedClusterDesign (M s) *ᵥ θ_hat := by rfl

@[simp, grind =]
lemma clusterResidualVec_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (s : Fin N) (t : Bool) :
    clusterResidualVec M Y θ_hat s t = Y s t - (pairedClusterDesign (M s) *ᵥ θ_hat) t := by rfl

/-- Sample-level cluster score vector $\bm{X}_s^\top \hat{\bm{u}}_s \in \mathbb{R}^{K+2}$ for
paired sample $s$. -/
def clusterScoreVec {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (s : Fin N) : Fin (K + 2) → ℝ :=
  (pairedClusterDesign (M s))ᵀ *ᵥ clusterResidualVec M Y θ_hat s

lemma clusterScoreVec_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (s : Fin N) :
    clusterScoreVec M Y θ_hat s =
      (pairedClusterDesign (M s))ᵀ *ᵥ clusterResidualVec M Y θ_hat s := by rfl

@[simp, grind =]
lemma clusterScoreVec_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (s : Fin N) (j : Fin (K + 2)) :
    clusterScoreVec M Y θ_hat s j =
      ((pairedClusterDesign (M s))ᵀ *ᵥ clusterResidualVec M Y θ_hat s) j := by rfl

/-- Cluster-score orthogonality: for any normal-equation solution $\hat{\bm{\theta}}$, the cluster
score vectors sum to zero across the $N$ paired samples. -/
theorem sum_clusterScoreVec_eq_zero_of_normalEq {N K : ℕ}
    (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    {θ_hat : Fin (K + 2) → ℝ}
    (h_norm : ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_hat =
      (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y) :
    (∑ s : Fin N, clusterScoreVec M Y θ_hat s) = 0 := by
  have hdiff : (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y -
      ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_hat = 0 :=
    sub_eq_zero.mpr h_norm.symm
  rw [ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec] at hdiff
  ext j
  have hj := congrFun hdiff j
  simp only [Pi.sub_apply, Pi.zero_apply, Finset.sum_apply, clusterScoreVec_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, clusterResidualVec_apply] at hj ⊢
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at hj
  rw [← hj]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [pooledOutcomeDesign_apply, pooledOutcomeResponse_apply]
  ring

/-- Cluster-summed outer-product ("meat") matrix
$\sum_{s=1}^N (\bm{X}_s^\top \hat{\bm{u}}_s)(\bm{X}_s^\top \hat{\bm{u}}_s)^\top$. -/
def clusterMeatMatrix {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    Matrix (Fin (K + 2)) (Fin (K + 2)) ℝ :=
  ∑ s : Fin N, Matrix.vecMulVec (clusterScoreVec M Y θ_hat s) (clusterScoreVec M Y θ_hat s)

lemma clusterMeatMatrix_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    clusterMeatMatrix M Y θ_hat =
      ∑ s : Fin N,
        Matrix.vecMulVec (clusterScoreVec M Y θ_hat s) (clusterScoreVec M Y θ_hat s) := by rfl

@[simp, grind =]
lemma clusterMeatMatrix_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (j l : Fin (K + 2)) :
    clusterMeatMatrix M Y θ_hat j l =
      ∑ s : Fin N, clusterScoreVec M Y θ_hat s j * clusterScoreVec M Y θ_hat s l := by
  simp [clusterMeatMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Equivalence between the outer-product score form of `clusterMeatMatrix` and the cluster
residual sandwich sum $\sum_{s=1}^N \bm{X}_s^\top \hat{\bm{u}}_s \hat{\bm{u}}_s^\top \bm{X}_s$. -/
theorem clusterMeatMatrix_eq_sum_sandwich {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    clusterMeatMatrix M Y θ_hat =
      ∑ s : Fin N,
        (pairedClusterDesign (M s))ᵀ *
          Matrix.vecMulVec (clusterResidualVec M Y θ_hat s) (clusterResidualVec M Y θ_hat s) *
          pairedClusterDesign (M s) := by
  ext j l
  rw [clusterMeatMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [clusterScoreVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Fintype.sum_bool]
  ring

private lemma posSemidef_vecMulVec_self {κ : Type*} [Finite κ] (v : κ → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  cases nonempty_fintype κ
  have heq : Matrix.vecMulVec v v =
      (Matrix.replicateRow (Fin 1) v)ᴴ * Matrix.replicateRow (Fin 1) v := by
    ext j l; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.replicateRow (Fin 1) v)

/-- The cluster meat matrix `clusterMeatMatrix M Y θ_hat` is symmetric. -/
theorem clusterMeatMatrix_isSymm {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    (clusterMeatMatrix M Y θ_hat).IsSymm := by
  ext j l; simp [Matrix.transpose_apply, clusterMeatMatrix_apply, mul_comm]

/-- The cluster meat matrix `clusterMeatMatrix M Y θ_hat` is positive semidefinite. -/
theorem clusterMeatMatrix_posSemidef {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    (clusterMeatMatrix M Y θ_hat).PosSemidef := by
  rw [clusterMeatMatrix_def]
  exact Matrix.posSemidef_sum Finset.univ fun s _ ↦
    posSemidef_vecMulVec_self (clusterScoreVec M Y θ_hat s)

/-- Sample-clustered Eicker--Huber--White sandwich covariance estimator
$\widehat{\mathrm{Var}}(\hat{\bm{\theta}}) = (\bm{X}^\top \bm{X})^{-1}
\left(\sum_{s=1}^N \bm{X}_s^\top \hat{\bm{u}}_s \hat{\bm{u}}_s^\top \bm{X}_s\right)
(\bm{X}^\top \bm{X})^{-1}$. -/
noncomputable def clusterRobustCov {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    Matrix (Fin (K + 2)) (Fin (K + 2)) ℝ :=
  (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹ *
    clusterMeatMatrix M Y θ_hat *
    (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹

lemma clusterRobustCov_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    clusterRobustCov M Y θ_hat =
      (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹ *
        clusterMeatMatrix M Y θ_hat *
        (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹ := by rfl

private lemma gramMatrix_inv_transpose {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) :
    ((ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹)ᵀ =
      (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, ProbabilityTheory.gramMatrix_transpose]

/-- The cluster-robust covariance matrix `clusterRobustCov M Y θ_hat` is symmetric. -/
theorem clusterRobustCov_isSymm {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    (clusterRobustCov M Y θ_hat).IsSymm := by
  rw [Matrix.IsSymm, clusterRobustCov_def, Matrix.transpose_mul, Matrix.transpose_mul,
    gramMatrix_inv_transpose, (clusterMeatMatrix_isSymm M Y θ_hat).eq, Matrix.mul_assoc]

/-- The cluster-robust covariance matrix `clusterRobustCov M Y θ_hat` is positive semidefinite. -/
theorem clusterRobustCov_posSemidef {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    (clusterRobustCov M Y θ_hat).PosSemidef := by
  have hconj : ((ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹)ᴴ =
      (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, gramMatrix_inv_transpose]
  rw [clusterRobustCov_def, ← hconj]
  simpa only [hconj] using
    (clusterMeatMatrix_posSemidef M Y θ_hat).conjTranspose_mul_mul_same
      (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M))⁻¹

/-- Every diagonal variance entry of `clusterRobustCov M Y θ_hat` is nonnegative. -/
theorem clusterRobustCov_diag_nonneg {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (j : Fin (K + 2)) :
    0 ≤ clusterRobustCov M Y θ_hat j j :=
  (clusterRobustCov_posSemidef M Y θ_hat).diag_nonneg

/-- Sample-clustered Eicker--Huber--White standard error
$\widehat{\mathrm{SE}}(\hat{\theta}_j) = \sqrt{\widehat{\mathrm{Var}}(\hat{\bm{\theta}})_{j,j}}$.
-/
noncomputable def clusterRobustSE {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (j : Fin (K + 2)) : ℝ :=
  Real.sqrt (clusterRobustCov M Y θ_hat j j)

lemma clusterRobustSE_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (j : Fin (K + 2)) :
    clusterRobustSE M Y θ_hat j = Real.sqrt (clusterRobustCov M Y θ_hat j j) := by rfl

/-- Cluster-robust standard errors are always nonnegative. -/
theorem clusterRobustSE_nonneg {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (j : Fin (K + 2)) :
    0 ≤ clusterRobustSE M Y θ_hat j := by
  rw [clusterRobustSE_def]; exact Real.sqrt_nonneg _

/-- Squaring `clusterRobustSE` recovers the $j$-th diagonal entry of `clusterRobustCov`. -/
theorem clusterRobustSE_sq {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) (j : Fin (K + 2)) :
    clusterRobustSE M Y θ_hat j ^ 2 = clusterRobustCov M Y θ_hat j j := by
  rw [clusterRobustSE_def]; exact Real.sq_sqrt (clusterRobustCov_diag_nonneg M Y θ_hat j)

/-- Under full column rank (`IsUnit (gramMatrix (pooledOutcomeDesign M)).det`), pre- and
post-multiplying `clusterRobustCov M Y θ_hat` by the Gram matrix recovers
`clusterMeatMatrix M Y θ_hat`. -/
theorem gramMatrix_mul_clusterRobustCov_mul_gramMatrix {N K : ℕ}
    {M : Fin N → Bool → Fin K → ℝ}
    (hM : IsUnit (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det)
    (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ) :
    ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) * clusterRobustCov M Y θ_hat *
      ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) =
      clusterMeatMatrix M Y θ_hat := by
  rw [clusterRobustCov_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hM, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]

/-- If all paired cluster residual vectors vanish, the cluster-robust covariance matrix
vanishes. -/
theorem clusterRobustCov_eq_zero_of_residuals_zero {N K : ℕ}
    (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ)
    (hres : ∀ s : Fin N, clusterResidualVec M Y θ_hat s = 0) :
    clusterRobustCov M Y θ_hat = 0 := by
  have hmeat : clusterMeatMatrix M Y θ_hat = 0 := by
    ext j l
    simp [clusterMeatMatrix_apply, clusterScoreVec_apply, hres]
  simp [clusterRobustCov_def, hmeat]

/-- If all paired cluster residual vectors vanish, all cluster-robust standard errors vanish. -/
theorem clusterRobustSE_eq_zero_of_residuals_zero {N K : ℕ}
    (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ) (θ_hat : Fin (K + 2) → ℝ)
    (hres : ∀ s : Fin N, clusterResidualVec M Y θ_hat s = 0) (j : Fin (K + 2)) :
    clusterRobustSE M Y θ_hat j = 0 := by
  rw [clusterRobustSE_def, clusterRobustCov_eq_zero_of_residuals_zero M Y θ_hat hres,
    Matrix.zero_apply, Real.sqrt_zero]

end ClusterRobustInference

/-! ### 3. Nonparametric Percentile Bootstrap -/

section PercentileBootstrap

/-- Paired bootstrap mediator estimator $\hat{\bm{\alpha}}^{(b)}$ obtained by resampling complete
sample pairs via `resample : Fin N → Fin N`. -/
noncomputable def bootstrapMediatorEstimate {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (resample : Fin N → Fin N) : Fin K → ℝ :=
  pooledMediatorEstimate (fun i ↦ M (resample i))

lemma bootstrapMediatorEstimate_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (resample : Fin N → Fin N) :
    bootstrapMediatorEstimate M resample = pooledMediatorEstimate (fun i ↦ M (resample i)) := by
  rfl

@[simp, grind =]
lemma bootstrapMediatorEstimate_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (resample : Fin N → Fin N) (k : Fin K) :
    bootstrapMediatorEstimate M resample k =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (M (resample i) true k - M (resample i) false k) := by
  rw [bootstrapMediatorEstimate_def, pooledMediatorEstimate_apply]

/-- Paired bootstrap outcome OLS estimator $\hat{\bm{\theta}}^{(b)}$ obtained by resampling
complete sample pairs via `resample : Fin N → Fin N`. -/
noncomputable def bootstrapOutcomeEstimate {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (resample : Fin N → Fin N) : Fin (K + 2) → ℝ :=
  pooledOutcomeOlsEstimate (fun i ↦ M (resample i)) (fun i ↦ Y (resample i))

lemma bootstrapOutcomeEstimate_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (resample : Fin N → Fin N) :
    bootstrapOutcomeEstimate M Y resample =
      pooledOutcomeOlsEstimate (fun i ↦ M (resample i)) (fun i ↦ Y (resample i)) := by rfl

/-- Bootstrap replicate $\hat{\theta}_k^{(b)} = \hat{\alpha}_k^{(b)} \hat{\beta}_k^{(b)}$ of the
$k$-th mediator-specific indirect effect across $B$ paired bootstrap resamples. -/
noncomputable def bootstrapIndirectReplicate {N K B : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (resamples : Fin B → Fin N → Fin N) (k : Fin K) (b : Fin B) : ℝ :=
  bootstrapMediatorEstimate M (resamples b) k *
    outcomeMediatorSlope (bootstrapOutcomeEstimate M Y (resamples b)) k

lemma bootstrapIndirectReplicate_def {N K B : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (resamples : Fin B → Fin N → Fin N) (k : Fin K) (b : Fin B) :
    bootstrapIndirectReplicate M Y resamples k b =
      bootstrapMediatorEstimate M (resamples b) k *
        outcomeMediatorSlope (bootstrapOutcomeEstimate M Y (resamples b)) k := by rfl

/-- Bootstrap replicate $\sum_{k=1}^K \hat{\alpha}_k^{(b)} \hat{\beta}_k^{(b)}$ of the total
indirect effect across $B$ paired bootstrap resamples. -/
noncomputable def bootstrapTotalIndirectReplicate {N K B : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (resamples : Fin B → Fin N → Fin N) (b : Fin B) : ℝ :=
  ∑ k : Fin K, bootstrapIndirectReplicate M Y resamples k b

lemma bootstrapTotalIndirectReplicate_def {N K B : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (Y : Fin N → Bool → ℝ) (resamples : Fin B → Fin N → Fin N) (b : Fin B) :
    bootstrapTotalIndirectReplicate M Y resamples b =
      ∑ k : Fin K, bootstrapIndirectReplicate M Y resamples k b := by rfl

/-- Clamped order-statistic rank $\min(B, \lfloor q B \rfloor_+)$ in `Fin (B + 1)` corresponding to
quantile level $q \in \mathbb{R}$. -/
noncomputable def bootstrapQuantileIndex (B : ℕ) (q : ℝ) : Fin (B + 1) :=
  ⟨min B ⌊q * (B : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.min_le_left B _)⟩

lemma bootstrapQuantileIndex_def (B : ℕ) (q : ℝ) :
    bootstrapQuantileIndex B q =
      ⟨min B ⌊q * (B : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.min_le_left B _)⟩ := by rfl

@[simp]
lemma val_bootstrapQuantileIndex (B : ℕ) (q : ℝ) :
    (bootstrapQuantileIndex B q : ℕ) = min B ⌊q * (B : ℝ)⌋₊ := by rfl

/-- Monotonicity of `bootstrapQuantileIndex B` in the quantile level $q$. -/
theorem bootstrapQuantileIndex_mono (B : ℕ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    bootstrapQuantileIndex B q₁ ≤ bootstrapQuantileIndex B q₂ := by
  rw [Fin.le_iff_val_le_val, val_bootstrapQuantileIndex, val_bootstrapQuantileIndex]
  exact min_le_min_left B (Nat.floor_mono (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg B)))

private lemma orderStatistic_mono {n : ℕ} (x : Fin n → ℝ) {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂) :
    TauCeti.orderStatistic k₁ x ≤ TauCeti.orderStatistic k₂ x := by
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hk

/-- Empirical quantile of `B + 1` bootstrap replicates at nominal level $q$, defined via the
sorted order statistic `TauCeti.orderStatistic`. -/
noncomputable def empiricalBootstrapQuantile {B : ℕ} (q : ℝ) (replicates : Fin (B + 1) → ℝ) : ℝ :=
  TauCeti.orderStatistic (bootstrapQuantileIndex B q) replicates

lemma empiricalBootstrapQuantile_def {B : ℕ} (q : ℝ) (replicates : Fin (B + 1) → ℝ) :
    empiricalBootstrapQuantile q replicates =
      TauCeti.orderStatistic (bootstrapQuantileIndex B q) replicates := by rfl

/-- Monotonicity of `empiricalBootstrapQuantile` in the quantile level $q$. -/
theorem empiricalBootstrapQuantile_mono {B : ℕ} {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
    (replicates : Fin (B + 1) → ℝ) :
    empiricalBootstrapQuantile q₁ replicates ≤ empiricalBootstrapQuantile q₂ replicates := by
  rw [empiricalBootstrapQuantile_def, empiricalBootstrapQuantile_def]
  exact orderStatistic_mono replicates (bootstrapQuantileIndex_mono B hq)

/-- Every empirical bootstrap quantile lies between the sample minimum and sample maximum of the
bootstrap replicates. -/
theorem empiricalBootstrapQuantile_mem_sample_range {B : ℕ} (q : ℝ)
    (replicates : Fin (B + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty replicates ≤ empiricalBootstrapQuantile q replicates ∧
      empiricalBootstrapQuantile q replicates ≤
        Finset.univ.sup' Finset.univ_nonempty replicates := by
  rw [← TauCeti.orderStatistic_zero replicates, ← TauCeti.orderStatistic_last replicates,
    empiricalBootstrapQuantile_def]
  exact ⟨orderStatistic_mono replicates (Fin.zero_le _),
    orderStatistic_mono replicates (Fin.le_last _)⟩

/-- Equal-tailed $(1 - \alpha_{\mathrm{sig}})$ nonparametric percentile bootstrap confidence
interval $[\hat{\theta}^{(\alpha_{\mathrm{sig}}/2)},
\hat{\theta}^{(1 - \alpha_{\mathrm{sig}}/2)}]$. -/
noncomputable def percentileBootstrapCI {B : ℕ} (α_sig : ℝ)
    (replicates : Fin (B + 1) → ℝ) : ℝ × ℝ :=
  (empiricalBootstrapQuantile (α_sig / 2) replicates,
    empiricalBootstrapQuantile (1 - α_sig / 2) replicates)

lemma percentileBootstrapCI_def {B : ℕ} (α_sig : ℝ) (replicates : Fin (B + 1) → ℝ) :
    percentileBootstrapCI α_sig replicates =
      (empiricalBootstrapQuantile (α_sig / 2) replicates,
        empiricalBootstrapQuantile (1 - α_sig / 2) replicates) := by rfl

@[simp]
lemma percentileBootstrapCI_fst {B : ℕ} (α_sig : ℝ) (replicates : Fin (B + 1) → ℝ) :
    (percentileBootstrapCI α_sig replicates).1 =
      empiricalBootstrapQuantile (α_sig / 2) replicates := by rfl

@[simp]
lemma percentileBootstrapCI_snd {B : ℕ} (α_sig : ℝ) (replicates : Fin (B + 1) → ℝ) :
    (percentileBootstrapCI α_sig replicates).2 =
      empiricalBootstrapQuantile (1 - α_sig / 2) replicates := by rfl

/-- For any significance level $\alpha_{\mathrm{sig}} \le 1$, the lower endpoint of
`percentileBootstrapCI` does not exceed the upper endpoint. -/
theorem percentileBootstrapCI_fst_le_snd {B : ℕ} {α_sig : ℝ} (hα : α_sig ≤ 1)
    (replicates : Fin (B + 1) → ℝ) :
    (percentileBootstrapCI α_sig replicates).1 ≤ (percentileBootstrapCI α_sig replicates).2 := by
  rw [percentileBootstrapCI_fst, percentileBootstrapCI_snd]
  exact empiricalBootstrapQuantile_mono (by linarith) replicates

/-- Both endpoints of `percentileBootstrapCI` lie within the empirical range
$[\min_b \hat{\theta}^{(b)}, \max_b \hat{\theta}^{(b)}]$ of the bootstrap sample. -/
theorem percentileBootstrapCI_mem_sample_range {B : ℕ} (α_sig : ℝ)
    (replicates : Fin (B + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty replicates ≤
      (percentileBootstrapCI α_sig replicates).1 ∧
    (percentileBootstrapCI α_sig replicates).1 ≤
      Finset.univ.sup' Finset.univ_nonempty replicates ∧
    Finset.univ.inf' Finset.univ_nonempty replicates ≤
      (percentileBootstrapCI α_sig replicates).2 ∧
    (percentileBootstrapCI α_sig replicates).2 ≤
      Finset.univ.sup' Finset.univ_nonempty replicates := by
  obtain ⟨h1_low, h1_high⟩ := empiricalBootstrapQuantile_mem_sample_range (α_sig / 2) replicates
  obtain ⟨h2_low, h2_high⟩ :=
    empiricalBootstrapQuantile_mem_sample_range (1 - α_sig / 2) replicates
  exact ⟨h1_low, h1_high, h2_low, h2_high⟩

/-- Nominal $95\%$ nonparametric percentile bootstrap confidence interval
$[\hat{\theta}^{(0.025)}, \hat{\theta}^{(0.975)}]$ ($\alpha_{\mathrm{sig}} = 0.05$). -/
noncomputable def percentileBootstrapCI95 {B : ℕ} (replicates : Fin (B + 1) → ℝ) : ℝ × ℝ :=
  percentileBootstrapCI (1 / 20) replicates

lemma percentileBootstrapCI95_def {B : ℕ} (replicates : Fin (B + 1) → ℝ) :
    percentileBootstrapCI95 replicates = percentileBootstrapCI (1 / 20) replicates := by rfl

/-- Explicit $2.5\%$ and $97.5\%$ quantile endpoints of `percentileBootstrapCI95`. -/
theorem percentileBootstrapCI95_eq_quantiles {B : ℕ} (replicates : Fin (B + 1) → ℝ) :
    percentileBootstrapCI95 replicates =
      (empiricalBootstrapQuantile (1 / 40) replicates,
        empiricalBootstrapQuantile (39 / 40) replicates) := by
  rw [percentileBootstrapCI95_def, percentileBootstrapCI_def]; norm_num

/-- The lower endpoint of `percentileBootstrapCI95` never exceeds its upper endpoint. -/
theorem percentileBootstrapCI95_fst_le_snd {B : ℕ} (replicates : Fin (B + 1) → ℝ) :
    (percentileBootstrapCI95 replicates).1 ≤ (percentileBootstrapCI95 replicates).2 := by
  rw [percentileBootstrapCI95_def]; exact percentileBootstrapCI_fst_le_snd (by norm_num) replicates

end PercentileBootstrap

/-! ### 4. Model Validation, Normal-Equation Identity, and Interaction Counterexample -/

section ModelValidation

/-- Relative consistency error
$\epsilon_{\mathrm{rel}} =
\frac{|\widehat{\mathrm{ATE}} - (\hat{\tau} + \sum_k \hat{\alpha}_k \hat{\beta}_k)|}
{|\widehat{\mathrm{ATE}}| + 10^{-12}}$ comparing the empirical total effect to the regression-based
sum of direct and indirect effects. -/
noncomputable def relativeConsistencyError (ate_hat τ_hat : ℝ) {K : ℕ}
    (α_hat β_hat : Fin K → ℝ) : ℝ :=
  |ate_hat - (τ_hat + ∑ k : Fin K, α_hat k * β_hat k)| / (|ate_hat| + (10 : ℝ) ^ (-12 : ℤ))

lemma relativeConsistencyError_def (ate_hat τ_hat : ℝ) {K : ℕ} (α_hat β_hat : Fin K → ℝ) :
    relativeConsistencyError ate_hat τ_hat α_hat β_hat =
      |ate_hat - (τ_hat + ∑ k : Fin K, α_hat k * β_hat k)| /
        (|ate_hat| + (10 : ℝ) ^ (-12 : ℤ)) := by rfl

lemma relativeConsistencyError_denom_pos (ate_hat : ℝ) :
    0 < |ate_hat| + (10 : ℝ) ^ (-12 : ℤ) := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (-12 : ℤ) := by positivity
  linarith [abs_nonneg ate_hat]

/-- Nonnegativity of `relativeConsistencyError`. -/
theorem relativeConsistencyError_nonneg (ate_hat τ_hat : ℝ) {K : ℕ} (α_hat β_hat : Fin K → ℝ) :
    0 ≤ relativeConsistencyError ate_hat τ_hat α_hat β_hat := by
  rw [relativeConsistencyError_def]
  exact div_nonneg (abs_nonneg _) (relativeConsistencyError_denom_pos ate_hat).le

/-- Goodness-of-fit criterion $\epsilon_{\mathrm{rel}} < 0.05$ ($5\%$ relative tolerance). -/
def passesGoodnessOfFit (ate_hat τ_hat : ℝ) {K : ℕ} (α_hat β_hat : Fin K → ℝ) : Prop :=
  relativeConsistencyError ate_hat τ_hat α_hat β_hat < 1 / 20

lemma passesGoodnessOfFit_def (ate_hat τ_hat : ℝ) {K : ℕ} (α_hat β_hat : Fin K → ℝ) :
    passesGoodnessOfFit ate_hat τ_hat α_hat β_hat =
      (relativeConsistencyError ate_hat τ_hat α_hat β_hat < 1 / 20) := by rfl

@[simp, grind =]
lemma passesGoodnessOfFit_iff (ate_hat τ_hat : ℝ) {K : ℕ} (α_hat β_hat : Fin K → ℝ) :
    passesGoodnessOfFit ate_hat τ_hat α_hat β_hat ↔
      relativeConsistencyError ate_hat τ_hat α_hat β_hat < 1 / 20 := by rfl

private lemma transpose_pooledOutcomeDesign_mulVec {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (v : Fin N × Bool → ℝ) (j : Fin (K + 2)) :
    ((pooledOutcomeDesign M)ᵀ *ᵥ v) j =
      ∑ s : Fin N, (pairedClusterDesign (M s) false j * v (s, false) +
        pairedClusterDesign (M s) true j * v (s, true)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [Matrix.transpose_apply, pooledOutcomeDesign_apply, add_comm]

/-- **Exact Pooled Normal-Equation Decomposition Identity**: for any $0 < N$, any paired dataset
$(M, Y)$, and any parameter vector $\hat{\bm{\theta}} \in \mathbb{R}^{K+2}$ satisfying the pooled
outcome normal equations $\bm{X}^\top \bm{X} \hat{\bm{\theta}} = \bm{X}^\top \bm{Y}$ (regardless of
whether $\bm{X}$ has full column rank), the empirical total effect equals
$\hat{\tau} + \sum_{k=1}^K \hat{\alpha}_k \hat{\beta}_k$ identically. -/
theorem pooledOls_empiricalATE_eq_decomp {N K : ℕ} (hN : 0 < N)
    (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    {θ_hat : Fin (K + 2) → ℝ}
    (h_norm : ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_hat =
      (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y) :
    empiricalATE Y =
      outcomeDirectEffect θ_hat +
        ∑ k : Fin K, pooledMediatorEstimate M k * outcomeMediatorSlope θ_hat k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_norm' : (pooledOutcomeDesign M)ᵀ *ᵥ (pooledOutcomeDesign M *ᵥ θ_hat) =
      (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y := by
    rwa [ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec] at h_norm
  have hrow0 := congrFun h_norm' 0
  have hrow1 := congrFun h_norm' 1
  rw [transpose_pooledOutcomeDesign_mulVec, transpose_pooledOutcomeDesign_mulVec] at hrow0 hrow1
  simp only [pairedClusterDesign_apply, mkOutcomeParams_zero, mkOutcomeParams_one,
    pooledOutcomeDesign_mulVec, pooledOutcomeResponse_apply, Bool.false_eq_true, ↓reduceIte,
    one_mul, zero_mul, zero_add] at hrow0 hrow1
  have hcomb : 2 * (∑ s : Fin N, Y s true) - ∑ s : Fin N, (Y s false + Y s true) =
      2 * (∑ s : Fin N, (pairedClusterDesign (M s) *ᵥ θ_hat) true) -
        ∑ s : Fin N, ((pairedClusterDesign (M s) *ᵥ θ_hat) false +
          (pairedClusterDesign (M s) *ᵥ θ_hat) true) := by
    rw [← hrow1, ← hrow0]
  have hlhs : 2 * (∑ s : Fin N, Y s true) - ∑ s : Fin N, (Y s false + Y s true) =
      ∑ s : Fin N, (Y s true - Y s false) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hrhs : 2 * (∑ s : Fin N, (pairedClusterDesign (M s) *ᵥ θ_hat) true) -
      ∑ s : Fin N, ((pairedClusterDesign (M s) *ᵥ θ_hat) false +
        (pairedClusterDesign (M s) *ᵥ θ_hat) true) =
      (N : ℝ) * outcomeDirectEffect θ_hat +
        ∑ k : Fin K, (∑ s : Fin N, (M s true k - M s false k)) * outcomeMediatorSlope θ_hat k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep : ∀ s : Fin N,
        2 * (pairedClusterDesign (M s) *ᵥ θ_hat) true -
          ((pairedClusterDesign (M s) *ᵥ θ_hat) false +
            (pairedClusterDesign (M s) *ᵥ θ_hat) true) =
        outcomeDirectEffect θ_hat +
          ∑ k : Fin K, (M s true k - M s false k) * outcomeMediatorSlope θ_hat k := fun s ↦ by
      rw [pairedClusterDesign_mulVec, pairedClusterDesign_mulVec]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hlin : 2 * (outcomeIntercept θ_hat + outcomeDirectEffect θ_hat +
            ∑ k : Fin K, outcomeMediatorSlope θ_hat k * M s true k) -
          (outcomeIntercept θ_hat + 0 + ∑ k : Fin K, outcomeMediatorSlope θ_hat k * M s false k +
            (outcomeIntercept θ_hat + outcomeDirectEffect θ_hat +
              ∑ k : Fin K, outcomeMediatorSlope θ_hat k * M s true k)) =
          outcomeDirectEffect θ_hat +
            ((∑ k : Fin K, outcomeMediatorSlope θ_hat k * M s true k) -
              ∑ k : Fin K, outcomeMediatorSlope θ_hat k * M s false k) := by ring
      rw [hlin, ← Finset.sum_sub_distrib]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ by ring)
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hlhs, hrhs] at hcomb
  rw [empiricalATE_apply, hcomb, mul_add, inv_mul_cancel_left₀ hN_ne, Finset.mul_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ by
    rw [pooledMediatorEstimate_apply, mul_assoc])

/-- For every normal-equation solution $\hat{\bm{\theta}}$ on $0 < N$ paired samples, the relative
consistency error $\epsilon_{\mathrm{rel}}$ vanishes identically. -/
theorem relativeConsistencyError_eq_zero_of_normalEq {N K : ℕ} (hN : 0 < N)
    (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    {θ_hat : Fin (K + 2) → ℝ}
    (h_norm : ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_hat =
      (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y) :
    relativeConsistencyError (empiricalATE Y) (outcomeDirectEffect θ_hat)
      (pooledMediatorEstimate M) (outcomeMediatorSlope θ_hat) = 0 := by
  rw [relativeConsistencyError_def, pooledOls_empiricalATE_eq_decomp hN M Y h_norm,
    sub_self, abs_zero, zero_div]

/-- Every normal-equation solution $\hat{\bm{\theta}}$ on $0 < N$ paired samples satisfies
`passesGoodnessOfFit` ($\epsilon_{\mathrm{rel}} = 0 < 0.05$). -/
theorem passesGoodnessOfFit_of_normalEq {N K : ℕ} (hN : 0 < N)
    (M : Fin N → Bool → Fin K → ℝ) (Y : Fin N → Bool → ℝ)
    {θ_hat : Fin (K + 2) → ℝ}
    (h_norm : ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_hat =
      (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y) :
    passesGoodnessOfFit (empiricalATE Y) (outcomeDirectEffect θ_hat)
      (pooledMediatorEstimate M) (outcomeMediatorSlope θ_hat) := by
  rw [passesGoodnessOfFit_iff, relativeConsistencyError_eq_zero_of_normalEq hN M Y h_norm]
  norm_num

/-- Under full column rank and $0 < N$, `pooledOutcomeOlsEstimate M Y` achieves
`relativeConsistencyError = 0` for any paired dataset $(M, Y)$. -/
theorem relativeConsistencyError_pooledOutcomeOlsEstimate {N K : ℕ} (hN : 0 < N)
    {M : Fin N → Bool → Fin K → ℝ}
    (hM : IsUnit (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det)
    (Y : Fin N → Bool → ℝ) :
    relativeConsistencyError (empiricalATE Y)
      (outcomeDirectEffect (pooledOutcomeOlsEstimate M Y))
      (pooledMediatorEstimate M)
      (outcomeMediatorSlope (pooledOutcomeOlsEstimate M Y)) = 0 := by
  refine relativeConsistencyError_eq_zero_of_normalEq hN M Y ?_
  rw [pooledOutcomeOlsEstimate_def]
  exact ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hM (pooledOutcomeResponse Y)

/-- Under full column rank and $0 < N$, `pooledOutcomeOlsEstimate M Y` satisfies
`passesGoodnessOfFit` for any paired dataset $(M, Y)$. -/
theorem passesGoodnessOfFit_pooledOutcomeOlsEstimate {N K : ℕ} (hN : 0 < N)
    {M : Fin N → Bool → Fin K → ℝ}
    (hM : IsUnit (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det)
    (Y : Fin N → Bool → ℝ) :
    passesGoodnessOfFit (empiricalATE Y)
      (outcomeDirectEffect (pooledOutcomeOlsEstimate M Y))
      (pooledMediatorEstimate M)
      (outcomeMediatorSlope (pooledOutcomeOlsEstimate M Y)) := by
  rw [passesGoodnessOfFit_iff, relativeConsistencyError_pooledOutcomeOlsEstimate hN hM Y]
  norm_num

/-- Packs augmented outcome regression parameters $(\tau_0, \tau, \bm{\beta}, \bm{\gamma})$
including treatment-mediator interaction slopes $\bm{\gamma}$ into `Fin (2 * K + 2) → ℝ`. -/
def mkAugmentedParams {K : ℕ} (τ₀ τ : ℝ) (β γ : Fin K → ℝ) : Fin (2 * K + 2) → ℝ :=
  Fin.cons τ₀ (Fin.cons τ fun i : Fin (2 * K) ↦
    if h : (i : ℕ) < K then β ⟨i, h⟩ else γ ⟨(i : ℕ) - K, by omega⟩)

lemma mkAugmentedParams_def {K : ℕ} (τ₀ τ : ℝ) (β γ : Fin K → ℝ) :
    mkAugmentedParams τ₀ τ β γ =
      Fin.cons τ₀ (Fin.cons τ fun i : Fin (2 * K) ↦
        if h : (i : ℕ) < K then β ⟨i, h⟩ else γ ⟨(i : ℕ) - K, by omega⟩) := by rfl

/-- Augmented $2N \times (2K + 2)$ pooled design matrix with columns
$(1, \mathbf{1}_{t = \mathrm{true}}, \bm{M}_{s,t}, \mathbf{1}_{t = \mathrm{true}} \bm{M}_{s,t})$ for
testing the null hypothesis $\bm{\gamma} = 0$ of no treatment-mediator interaction. -/
def augmentedInteractionDesign {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) :
    Matrix (Fin N × Bool) (Fin (2 * K + 2)) ℝ :=
  Matrix.of fun p ↦
    mkAugmentedParams 1 (if p.2 then 1 else 0) (M p.1 p.2)
      (fun k ↦ if p.2 then M p.1 p.2 k else 0)

lemma augmentedInteractionDesign_def {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ) :
    augmentedInteractionDesign M =
      Matrix.of fun p ↦
        mkAugmentedParams 1 (if p.2 then 1 else 0) (M p.1 p.2)
          (fun k ↦ if p.2 then M p.1 p.2 k else 0) := by rfl

@[simp, grind =]
lemma augmentedInteractionDesign_apply {N K : ℕ} (M : Fin N → Bool → Fin K → ℝ)
    (p : Fin N × Bool) (j : Fin (2 * K + 2)) :
    augmentedInteractionDesign M p j =
      mkAugmentedParams 1 (if p.2 then 1 else 0) (M p.1 p.2)
        (fun k ↦ if p.2 then M p.1 p.2 k else 0) j := by rfl

/-- Matrix-vector product of `augmentedInteractionDesign M` with `mkAugmentedParams τ₀ τ β γ`:
$\tau_0 + \tau t + \bm{\beta}^\top \bm{M}_{s,t} + \bm{\gamma}^\top (t \bm{M}_{s,t})$. -/
theorem augmentedInteractionDesign_mulVec_mkAugmentedParams {N K : ℕ}
    (M : Fin N → Bool → Fin K → ℝ) (τ₀ τ : ℝ) (β γ : Fin K → ℝ) (p : Fin N × Bool) :
    (augmentedInteractionDesign M *ᵥ mkAugmentedParams τ₀ τ β γ) p =
      τ₀ + (if p.2 then τ else 0) + (∑ k : Fin K, β k * M p.1 p.2 k) +
        ∑ k : Fin K, γ k * (if p.2 then M p.1 p.2 k else 0) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [augmentedInteractionDesign_apply, mkAugmentedParams_def, Fin.cons_zero,
    Fin.cons_succ, one_mul]
  let e : Fin K ⊕ Fin K ≃ Fin (2 * K) :=
    (finSumFinEquiv (m := K) (n := K)).trans (finCongr (by omega))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hleft : ∀ k : Fin K,
      (if h : (e (Sum.inl k) : ℕ) < K then M p.1 p.2 ⟨e (Sum.inl k), h⟩
        else if p.2 then M p.1 p.2 ⟨(e (Sum.inl k) : ℕ) - K, by omega⟩ else 0) *
      (if h : (e (Sum.inl k) : ℕ) < K then β ⟨e (Sum.inl k), h⟩
        else γ ⟨(e (Sum.inl k) : ℕ) - K, by omega⟩) =
      β k * M p.1 p.2 k := fun k ↦ by
    have hk : (e (Sum.inl k) : ℕ) = k := by simp [e]
    have hlt : (e (Sum.inl k) : ℕ) < K := by omega
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨e (Sum.inl k), hlt⟩ : Fin K) = k := Fin.ext hk
    rw [hfin, mul_comm]
  have hright : ∀ k : Fin K,
      (if h : (e (Sum.inr k) : ℕ) < K then M p.1 p.2 ⟨e (Sum.inr k), h⟩
        else if p.2 then M p.1 p.2 ⟨(e (Sum.inr k) : ℕ) - K, by omega⟩ else 0) *
      (if h : (e (Sum.inr k) : ℕ) < K then β ⟨e (Sum.inr k), h⟩
        else γ ⟨(e (Sum.inr k) : ℕ) - K, by omega⟩) =
      γ k * (if p.2 then M p.1 p.2 k else 0) := fun k ↦ by
    have hk : (e (Sum.inr k) : ℕ) = K + k := by simp [e, Nat.add_comm]
    have hlt : ¬ (e (Sum.inr k) : ℕ) < K := by omega
    simp only [hlt, ↓reduceDIte]
    have hsub : (e (Sum.inr k) : ℕ) - K = k := by omega
    have hfin : (⟨(e (Sum.inr k) : ℕ) - K, by omega⟩ : Fin K) = k := Fin.ext hsub
    rw [hfin, mul_comm]
  simp_rw [hleft, hright]
  cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, zero_mul] <;> ring

private lemma mkOutcomeParams_two_fin1 (τ₀ τ : ℝ) (β : Fin 1 → ℝ) :
    mkOutcomeParams τ₀ τ β 2 = β 0 :=
  mkOutcomeParams_succ_succ τ₀ τ β 0

private lemma integral_empiricalSampleMeasure_two_const (c : ℝ) :
    ∫ _ : Fin 2, c ∂empiricalSampleMeasure 2 = c := by
  have hprob : IsProbabilityMeasure (empiricalSampleMeasure 2) :=
    isProbabilityMeasure_empiricalSampleMeasure (by decide : 0 < 2)
  rw [integral_const, @probReal_univ (Fin 2) _ (empiricalSampleMeasure 2) hprob, one_smul]

/-- **Concrete Interacting DGP Counterexample**: there exists a full-rank paired dataset $(M, Y)$
with $N = 2$ samples and $K = 1$ mediator generated by a potential-outcome model
$Y_{\mathrm{pot}}(s, t, m) = \tau_0 + \mathbf{1}_{t} \tau + \beta_0 m_0 +
\mathbf{1}_{t} \gamma m_0$ with $\gamma \neq 0$ (violating `NoTreatmentMediatorInteraction` for
every slope $\bm{\beta}'$) such that `pooledOutcomeOlsEstimate M Y` achieves
`relativeConsistencyError = 0` and satisfies `passesGoodnessOfFit`, yet the pooled OLS direct
effect $\hat{\tau}$ and indirect effect $\hat{\alpha}_0 \hat{\beta}_0$ strictly disagree with the
true causal effects `empiricalNDE Y_pot M` and `empiricalNIE Y_pot M`. -/
theorem exists_interacting_dgp_passesGoodnessOfFit :
    ∃ (τ₀ τ : ℝ) (β : Fin 1 → ℝ) (γ : ℝ)
      (Y_pot : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ)
      (M : Fin 2 → Bool → Fin 1 → ℝ)
      (Y : Fin 2 → Bool → ℝ),
      γ ≠ 0 ∧
      (∀ (s : Fin 2) (t : Bool) (m : Fin 1 → ℝ),
        Y_pot s t m = τ₀ + (if t then τ else 0) + β 0 * m 0 + (if t then γ * m 0 else 0)) ∧
      (∀ (s : Fin 2) (t : Bool), Y s t = Y_pot s t (M s t)) ∧
      (∀ β' : Fin 1 → ℝ,
        ¬ NoTreatmentMediatorInteraction (fun t m s ↦ Y_pot s t m) β'
            (empiricalSampleMeasure 2)) ∧
      IsUnit (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det ∧
      relativeConsistencyError (empiricalATE Y)
        (outcomeDirectEffect (pooledOutcomeOlsEstimate M Y))
        (pooledMediatorEstimate M)
        (outcomeMediatorSlope (pooledOutcomeOlsEstimate M Y)) = 0 ∧
      passesGoodnessOfFit (empiricalATE Y)
        (outcomeDirectEffect (pooledOutcomeOlsEstimate M Y))
        (pooledMediatorEstimate M)
        (outcomeMediatorSlope (pooledOutcomeOlsEstimate M Y)) ∧
      outcomeDirectEffect (pooledOutcomeOlsEstimate M Y) ≠ empiricalNDE Y_pot M ∧
      (∑ k : Fin 1,
        pooledMediatorEstimate M k * outcomeMediatorSlope (pooledOutcomeOlsEstimate M Y) k) ≠
        empiricalNIE Y_pot M := by
  let β : Fin 1 → ℝ := ![1]
  let Y_pot : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ := fun _ t m ↦
    0 + (if t then (1 : ℝ) else 0) + β 0 * m 0 + (if t then 2 * m 0 else 0)
  let M : Fin 2 → Bool → Fin 1 → ℝ := fun s t _ ↦
    (if (s : ℕ) = 0 then (0 : ℝ) else 2) + (if t then 1 else 0)
  let Y : Fin 2 → Bool → ℝ := fun s t ↦ Y_pot s t (M s t)
  have hNoInt : ∀ β' : Fin 1 → ℝ,
      ¬ NoTreatmentMediatorInteraction (fun t m s ↦ Y_pot s t m) β'
          (empiricalSampleMeasure 2) := by
    intro β' h
    rw [noTreatmentMediatorInteraction_iff] at h
    have h0 := h false ![1] ![0]
    have h1 := h true ![1] ![0]
    simp only [Y_pot, β, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true, Fin.sum_univ_one,
      integral_empiricalSampleMeasure_two_const] at h0 h1
    linarith
  have hgram_det : (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det = 16 := by
    rw [Matrix.det_fin_three]
    simp only [ProbabilityTheory.gramMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fintype.sum_bool, pooledOutcomeDesign_apply, pairedClusterDesign_apply,
      mkOutcomeParams_zero, mkOutcomeParams_one, mkOutcomeParams_two_fin1, M,
      Fin.val_zero, Fin.val_one]
    norm_num
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M)).det := by
    rw [hgram_det]; norm_num
  have hθ_eq : pooledOutcomeOlsEstimate M Y = mkOutcomeParams (-1) 4 ![2] := by
    symm
    rw [← isMinOn_pooledOutcomeOls_iff hUnit Y, ProbabilityTheory.isMinOn_olsObjective_iff_normalEq]
    ext j
    have hstep : ∀ idx : Fin (1 + 2),
        (ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ mkOutcomeParams (-1) 4 ![2]) idx =
          ((pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y) idx := fun idx ↦ by
      refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i) idx <;>
        simp only [Fin.succ_zero_eq_one, ProbabilityTheory.gramMatrix_apply, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
          sum_fin_succ_succ, Fin.sum_univ_one, pooledOutcomeDesign_apply,
          pairedClusterDesign_apply, pooledOutcomeResponse_apply, mkOutcomeParams_zero,
          mkOutcomeParams_one, mkOutcomeParams_succ_succ, Matrix.cons_val_zero, M, Y, Y_pot, β,
          Fin.val_zero, Fin.val_one] <;>
        norm_num
    exact hstep j
  have hNDE : empiricalNDE Y_pot M = 3 := by
    simp [empiricalNDE_apply, potentialSampleNDE_apply, Fin.sum_univ_two, Y_pot, M, β]
    norm_num
  have hNIE : empiricalNIE Y_pot M = 3 := by
    simp [empiricalNIE_apply, potentialSampleNIE_apply, Fin.sum_univ_two, Y_pot, M, β]
    norm_num
  have hα : pooledMediatorEstimate M 0 = 1 := by
    simp [pooledMediatorEstimate_apply, M]
  refine ⟨0, 1, β, 2, Y_pot, M, Y, by norm_num, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl,
    hNoInt, hUnit,
    relativeConsistencyError_pooledOutcomeOlsEstimate (by decide) hUnit Y,
    passesGoodnessOfFit_pooledOutcomeOlsEstimate (by decide) hUnit Y, ?_, ?_⟩
  · rw [hθ_eq, outcomeDirectEffect_mkOutcomeParams, hNDE]; norm_num
  · rw [Fin.sum_univ_one, hα, hθ_eq, outcomeMediatorSlope_mkOutcomeParams, Matrix.cons_val_zero,
      hNIE]
    norm_num

end ModelValidation

/-! ### Section 5: End-to-End Four-Qubit Quantum Circuit Mediation & OLS Pipeline -/

section FourQubitCircuitMediationPipeline

/-- Paired four-qubit circuit states on $N$ labeled samples `y : Fin N → Bool` comparing the
baseline `pairwise` architecture (`t = false`, `pairwiseHalfParams`) against the entangling `deep`
architecture (`t = true`, `deepEntanglingParams`) on the same encoded inputs
`labelFeatureVec (y s)`. -/
noncomputable def fourQubitCircuitSampleState {N : ℕ} (y : Fin N → Bool) (s : Fin N)
    (t : Bool) : QuantumInformation.QubitSpace 4 :=
  if t then
    trainedCircuitState .deep 1 (labelFeatureVec (y s)) deepEntanglingParams
  else
    trainedCircuitState .pairwise 1 (labelFeatureVec (y s)) pairwiseHalfParams

/-- Definitional expansion of `fourQubitCircuitSampleState`. -/
lemma fourQubitCircuitSampleState_def {N : ℕ} (y : Fin N → Bool) (s : Fin N) (t : Bool) :
    fourQubitCircuitSampleState y s t =
      if t then
        trainedCircuitState .deep 1 (labelFeatureVec (y s)) deepEntanglingParams
      else
        trainedCircuitState .pairwise 1 (labelFeatureVec (y s)) pairwiseHalfParams := by rfl

/-- Baseline arm (`t = false`) of `fourQubitCircuitSampleState`. -/
@[simp, grind =] lemma fourQubitCircuitSampleState_false {N : ℕ} (y : Fin N → Bool) (s : Fin N) :
    fourQubitCircuitSampleState y s false =
      trainedCircuitState .pairwise 1 (labelFeatureVec (y s)) pairwiseHalfParams := by rfl

/-- Treatment arm (`t = true`) of `fourQubitCircuitSampleState`. -/
@[simp, grind =] lemma fourQubitCircuitSampleState_true {N : ℕ} (y : Fin N → Bool) (s : Fin N) :
    fourQubitCircuitSampleState y s true =
      trainedCircuitState .deep 1 (labelFeatureVec (y s)) deepEntanglingParams := by rfl

/-- Four-mediator observation tensor `M_{s,t} = mediatorVector (fourQubitCircuitSampleState y s t)`
extracted from the paired four-qubit circuit states. -/
noncomputable def fourQubitCircuitMediators {N : ℕ} (y : Fin N → Bool) (s : Fin N) (t : Bool) :
    Fin 4 → ℝ :=
  mediatorVector (fourQubitCircuitSampleState y s t)

/-- Definitional expansion of `fourQubitCircuitMediators`. -/
lemma fourQubitCircuitMediators_def {N : ℕ} (y : Fin N → Bool) (s : Fin N) (t : Bool) :
    fourQubitCircuitMediators y s t =
      mediatorVector (fourQubitCircuitSampleState y s t) := by rfl

/-- On the baseline `pairwise` arm (`t = false`), `fourQubitCircuitMediators` equals
`![0, 1, 0, 0]`. -/
@[simp] theorem fourQubitCircuitMediators_false {N : ℕ} (y : Fin N → Bool) (s : Fin N) :
    fourQubitCircuitMediators y s false = ![0, 1, 0, 0] := by
  rw [fourQubitCircuitMediators_def, fourQubitCircuitSampleState_false, mediatorVector_pairwise]

/-- On the entangling `deep` arm (`t = true`), `fourQubitCircuitMediators` equals
`![1, 1 / 2, 1 / 2, 2]`. -/
@[simp] theorem fourQubitCircuitMediators_true {N : ℕ} (y : Fin N → Bool) (s : Fin N) :
    fourQubitCircuitMediators y s true = ![1, 1 / 2, 1 / 2, 2] := by
  rw [fourQubitCircuitMediators_def, fourQubitCircuitSampleState_true,
    mediatorVector_deep_entangling]

/-- Directional classification outcome `Y_{s,t}^{\mathrm{dir}} = directionalOutcome (y s)
(predictedProb _ (fourQubitCircuitSampleState y s t))` computed from Pauli-$Z_0$ readout on the
paired four-qubit circuit states. -/
noncomputable def fourQubitCircuitOutcomes {N : ℕ} (y : Fin N → Bool) (s : Fin N) (t : Bool) :
    ℝ :=
  directionalOutcome (y s)
    (predictedProb (by decide : 0 < 4) (fourQubitCircuitSampleState y s t))

/-- Definitional expansion of `fourQubitCircuitOutcomes`. -/
lemma fourQubitCircuitOutcomes_def {N : ℕ} (y : Fin N → Bool) (s : Fin N) (t : Bool) :
    fourQubitCircuitOutcomes y s t =
      directionalOutcome (y s)
        (predictedProb (by decide : 0 < 4) (fourQubitCircuitSampleState y s t)) := by rfl

/-- On the baseline `pairwise` arm (`t = false`), `fourQubitCircuitOutcomes` equals $1 / 2$. -/
@[simp] theorem fourQubitCircuitOutcomes_false {N : ℕ} (y : Fin N → Bool) (s : Fin N) :
    fourQubitCircuitOutcomes y s false = 1 / 2 := by
  rw [fourQubitCircuitOutcomes_def, fourQubitCircuitSampleState_false,
    directionalOutcome_pairwise_half]

/-- On the entangling `deep` arm (`t = true`), `fourQubitCircuitOutcomes` equals $1$. -/
@[simp] theorem fourQubitCircuitOutcomes_true {N : ℕ} (y : Fin N → Bool) (s : Fin N) :
    fourQubitCircuitOutcomes y s true = 1 := by
  rw [fourQubitCircuitOutcomes_def, fourQubitCircuitSampleState_true,
    directionalOutcome_deep_entangling]

/-- **End-to-End Four-Qubit Quantum Circuit Mediation & OLS Pipeline**: for any $0 < N$ labeled
samples `y : Fin N → Bool`, evaluating the four-qubit `pairwise` (`t = false`) and `deep`
(`t = true`) circuits via `mediatorVector` and `directionalOutcome ∘ predictedProb` yields:
1. Non-zero mediator shifts `pooledMediatorEstimate M = ![1, -1 / 2, 1 / 2, 2]` satisfying the
   pure-state constraints $\hat{\alpha}_3 = 2\hat{\alpha}_0$ and $\hat{\alpha}_2 = -\hat{\alpha}_1$;
2. Strictly positive directional accuracy gain `empiricalATE Y = 1 / 2`;
3. An explicit zero-residual global OLS minimizer $\bm{\theta}^* = (1/2, 0, 1/2, 0, 0, 0)$ solving
   the pooled normal equations with `outcomeDirectEffect θ_star = 0` and mediated contribution
   $\sum_{k=1}^4 \hat{\alpha}_k \beta_k^* = 1 / 2$; and
4. Exact empirical ATE reconstruction and `passesGoodnessOfFit` ($\epsilon_{\mathrm{rel}} = 0$)
   across every normal-equation solution $\hat{\bm{\theta}}$. -/
theorem fourQubit_deep_vs_pairwise_causal_pipeline {N : ℕ} (hN : 0 < N) (y : Fin N → Bool) :
    let M := fourQubitCircuitMediators y
    let Y := fourQubitCircuitOutcomes y
    pooledMediatorEstimate M = ![1, -1 / 2, 1 / 2, 2] ∧
    empiricalATE Y = 1 / 2 ∧
    (∃ θ_star : Fin (4 + 2) → ℝ,
      IsMinOn
        (ProbabilityTheory.olsObjective (pooledOutcomeDesign M) (pooledOutcomeResponse Y))
        Set.univ θ_star ∧
      ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_star =
        (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y ∧
      outcomeDirectEffect θ_star = 0 ∧
      ∑ k : Fin 4, pooledMediatorEstimate M k * outcomeMediatorSlope θ_star k = 1 / 2) ∧
    (∀ θ_hat : Fin (4 + 2) → ℝ,
      ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_hat =
        (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y →
      outcomeDirectEffect θ_hat +
          ∑ k : Fin 4, pooledMediatorEstimate M k * outcomeMediatorSlope θ_hat k = 1 / 2 ∧
        passesGoodnessOfFit (empiricalATE Y) (outcomeDirectEffect θ_hat)
          (pooledMediatorEstimate M) (outcomeMediatorSlope θ_hat)) := by
  intro M Y
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM_est : pooledMediatorEstimate M = ![1, -1 / 2, 1 / 2, 2] := by
    ext k
    rw [pooledMediatorEstimate_apply]
    simp only [M, fourQubitCircuitMediators_true, fourQubitCircuitMediators_false,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]
    fin_cases k <;> simp; norm_num
  have hATE : empiricalATE Y = 1 / 2 := by
    rw [empiricalATE_apply]
    simp only [Y, fourQubitCircuitOutcomes_true, fourQubitCircuitOutcomes_false,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]
    norm_num
  refine ⟨hM_est, hATE, ?_, ?_⟩
  · let θ_star : Fin (4 + 2) → ℝ := mkOutcomeParams (1 / 2) 0 ![1 / 2, 0, 0, 0]
    have hfit : pooledOutcomeDesign M *ᵥ θ_star = pooledOutcomeResponse Y := by
      ext ⟨s, t⟩
      rw [pooledOutcomeDesign_mulVec, pooledOutcomeResponse_apply]
      dsimp only [θ_star]
      rw [pairedClusterDesign_mulVec_mkOutcomeParams, Fin.sum_univ_four]
      cases t <;>
        simp [M, Y, fourQubitCircuitMediators_false, fourQubitCircuitMediators_true,
          fourQubitCircuitOutcomes_false, fourQubitCircuitOutcomes_true];
        norm_num
    have hnorm_eq : ProbabilityTheory.gramMatrix (pooledOutcomeDesign M) *ᵥ θ_star =
        (pooledOutcomeDesign M)ᵀ *ᵥ pooledOutcomeResponse Y := by
      rw [ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec, hfit]
    have hmin : IsMinOn
        (ProbabilityTheory.olsObjective (pooledOutcomeDesign M) (pooledOutcomeResponse Y))
        Set.univ θ_star :=
      (ProbabilityTheory.isMinOn_olsObjective_iff_normalEq
        (pooledOutcomeDesign M) (pooledOutcomeResponse Y) θ_star).mpr hnorm_eq
    refine ⟨θ_star, hmin, hnorm_eq, ?_, ?_⟩
    · simp [θ_star]
    · rw [hM_est, Fin.sum_univ_four]
      simp [θ_star]
  · intro θ_hat h_norm
    refine ⟨?_, passesGoodnessOfFit_of_normalEq hN M Y h_norm⟩
    rw [← pooledOls_empiricalATE_eq_decomp hN M Y h_norm, hATE]

end FourQubitCircuitMediationPipeline

end Papers.arxiv_2603_16321
