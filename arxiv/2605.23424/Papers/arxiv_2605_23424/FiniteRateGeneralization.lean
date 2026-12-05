module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, "Sparse
   In-Network Learning via Shortest-Path Backpropagation and Finite-Rate Gating",
   arXiv:2605.23424 (v1), https://arxiv.org/abs/2605.23424. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.PacBayes.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2605_23424.ShortestPathTopology
public import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# Finite-Rate Gating, Rate-Distortion Trade-Off, and Population-Risk Generalization Bounds

This module formalizes Section III of `arXiv:2605.23424v1`:

1. **Finite-rate stochastic gating and KL-to-prior variational upper bounds**:
   achieved gating rate $R_g = I(Z; T)$ (`gatingRate`, `gatingRateRV`) in nats on genuine Markov
   kernels `ProbabilityTheory.Kernel Z_lat Gate` via `InformationTheory.channelMutualInfo`,
   vanishing on uninformed constant gates (`gatingRate_const`), and both joint-product and
   conditional-average KL-to-prior variational upper bounds (`gatingRate_le_klDiv_prod_prior`,
   `gatingRate_le_lintegral_klDiv_prior`, Section III line 121).
2. **Topology-dependent rate-distortion function (Equation (8))**:
   nonnegative rate-constrained feasible Markov gate channels
   $\{P(T \mid Z) : I(Z; T) \le R_g\}$ (`feasibleGateKernels`), nonemptiness for $R_g \ge 0$
   (`feasibleGateKernels_nonempty`), genuine expected gated loss
   $\mathbb{E}[\ell(\hat{Y}_{\mathcal{T}, T}, Y)]$ (`expectedGatedLoss`) and topology
   rate-distortion function $\mathsf{D}_{\mathcal{T}}(R_g)$ (`topologyRateDistortion`), $[0, 1]$
   bounds, and antitonicity (non-increasing property) in $R_g \ge 0$ (`topologyRateDistortion_anti`,
   Section III lines 123 and 151).
3. **Regularized finite-rate topology training objective (Equation (9))**:
   $\mathsf{R}_S(W_{\mathcal{T}}) + \lambda R_g(W_{\mathcal{T}}) + \mu \mathsf{B}_{\mathcal{T}}$
   (`trainingObjective`, `inlTrainingObjective`).
4. **Xu–Raginsky mutual-information generalization inequality, Markov-kernel DPI, and Proposition 2
   (`\label{prop-risk}`, Equations (10)–(11) `\label{eq:empcond}`)**:
   unconditional measure-theoretic proof of the mutual-information generalization bound for
   $[0, 1]$-bounded losses on i.i.d. product sample laws `Measure.pi (fun _ : Fin m ↦ μ)`
   (`abs_expected_populationRisk_sub_empiricalRisk_le_sqrt_half`,
   `abs_expected_populationRisk_sub_empiricalRisk_le`), Markov-chain data processing
   $S \to W_{\mathcal{T}} \to L$ for both stochastic Markov kernels
   (`mutualInfo_parallelComp_right_le`) and deterministic readouts
   (`mutualInfoRV_loss_le_mutualInfoRV_weights`), gate-averaged single-sample loss (`gatedLoss`),
   and Proposition 2 proving that under Equation (10)
   $\mathbb{E}[\mathsf{R}_S(W_{\mathcal{T}})] \le \mathsf{D}_{\mathcal{T}}(R_g) + \delta_m$,
   $$\mathbb{E}[\mathsf{R}(W_{\mathcal{T}})] \le
     \mathsf{D}_{\mathcal{T}}(R_g) + \delta_m + \sqrt{\frac{2}{m} I(S; W_{\mathcal{T}})}$$
   (`sparse_inl_population_risk_bound`, `sparse_inl_population_risk_bound_rv`).
5. **Near-saturation population-risk bound (Corollary 1, Equation (12)
   `\label{eq:sat_bound}`)**:
   under $R_g \le C_g$, $L_{\mathcal{T}}$-Lipschitz continuity of $\mathsf{D}_{\mathcal{T}}$ on
   $[C_g - \eta, C_g]$, and $\eta$-saturation $0 \le C_g - R_g \le \eta$, proves the intermediate
   distortion gap bound $\mathsf{D}_{\mathcal{T}}(R_g) \le \mathsf{D}_{\mathcal{T}}(C_g) +
   L_{\mathcal{T}}(C_g - R_g) \le \mathsf{D}_{\mathcal{T}}(C_g) + L_{\mathcal{T}}\eta$ and
   Equation (12):
   $$\mathbb{E}[\mathsf{R}(W_{\mathcal{T}})] \le
     \mathsf{D}_{\mathcal{T}}(C_g) + L_{\mathcal{T}}\eta + \delta_m +
     \sqrt{\frac{2}{m} I(S; W_{\mathcal{T}})}$$
   (`near_saturation_population_risk_bound`, `near_saturation_population_risk_bound_rv`).

## Main declarations

- `Papers.arxiv_2605_23424.gatingRate`, `Papers.arxiv_2605_23424.gatingRateRV`,
  `Papers.arxiv_2605_23424.gatingRate_const`,
  `Papers.arxiv_2605_23424.gatingRate_le_klDiv_prod_prior`,
  `Papers.arxiv_2605_23424.gatingRate_le_lintegral_klDiv_prior`
- `Papers.arxiv_2605_23424.feasibleGateKernels`,
  `Papers.arxiv_2605_23424.expectedGatedLoss`,
  `Papers.arxiv_2605_23424.topologyRateDistortion`,
  `Papers.arxiv_2605_23424.topologyRateDistortion_anti`
- `Papers.arxiv_2605_23424.trainingObjective`, `Papers.arxiv_2605_23424.inlTrainingObjective`
- `Papers.arxiv_2605_23424.abs_expected_populationRisk_sub_empiricalRisk_le_sqrt_half`,
  `Papers.arxiv_2605_23424.abs_expected_populationRisk_sub_empiricalRisk_le`,
  `Papers.arxiv_2605_23424.mutualInfo_parallelComp_right_le`,
  `Papers.arxiv_2605_23424.mutualInfoRV_loss_le_mutualInfoRV_weights`,
  `Papers.arxiv_2605_23424.gatedLoss`
- `Papers.arxiv_2605_23424.sparse_inl_population_risk_bound`,
  `Papers.arxiv_2605_23424.sparse_inl_population_risk_bound_rv`
- `Papers.arxiv_2605_23424.topologyRateDistortion_le_add_mul_of_lipschitz`,
  `Papers.arxiv_2605_23424.near_saturation_population_risk_bound`,
  `Papers.arxiv_2605_23424.near_saturation_population_risk_bound_rv`

## Source correspondence

- `main_sub.tex`:
  - Section III (`\label{sec:fin-rat}`, lines 108–155).
  - Equation (8) (`\label{eq:rd}`, line 113): `gatingRate`, `feasibleGateKernels`,
    `expectedGatedLoss`, `topologyRateDistortion`, `topologyRateDistortion_anti`.
  - Equation (9) (`\label{eq:objective}`, line 118) & KL-to-prior bound (line 121):
    `trainingObjective`, `inlTrainingObjective`, `gatingRate_le_klDiv_prod_prior`,
    `gatingRate_le_lintegral_klDiv_prior`.
  - Proposition 2 (`\label{prop-risk}`, Equations (10)–(11) `\label{eq:empcond}`, lines 125–140):
    `abs_expected_populationRisk_sub_empiricalRisk_le`,
    `mutualInfo_parallelComp_right_le`, `mutualInfoRV_loss_le_mutualInfoRV_weights`,
    `gatedLoss`, `sparse_inl_population_risk_bound`, `sparse_inl_population_risk_bound_rv`.
  - Corollary 1 (`\label{cor-saturation}`, Equation (12) `\label{eq:sat_bound}`, lines 142–152):
    `topologyRateDistortion_le_add_mul_of_lipschitz`,
    `near_saturation_population_risk_bound`, `near_saturation_population_risk_bound_rv`.
-/

@[expose] public section

namespace Papers.arxiv_2605_23424

open Finset Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Finite-Rate Stochastic Gating, Mutual Information Rate, and KL-to-Prior Bounds -/

section GatingRate

variable {Z_lat Gate Ω : Type*}
  [MeasurableSpace Z_lat] [MeasurableSpace Gate] [MeasurableSpace Ω]

/-- The achieved gating mutual-information rate $R_g = I(Z; T)$ (in nats) of a stochastic gate
channel `κ : Kernel Z_lat Gate` under latent input distribution `μZ : Measure Z_lat`, defined via
the canonical `InformationTheory.channelMutualInfo` (Section III, line 111). -/
noncomputable def gatingRate (μZ : Measure Z_lat) (κ : Kernel Z_lat Gate) : ℝ :=
  (channelMutualInfo μZ κ).toReal

/-- Definitional unfolding of `gatingRate`. -/
theorem gatingRate_def (μZ : Measure Z_lat) (κ : Kernel Z_lat Gate) :
    gatingRate μZ κ = (channelMutualInfo μZ κ).toReal := rfl

/-- `gatingRate` coincides with the real mutual information of the joint law `μZ ⊗ₘ κ`. -/
theorem gatingRate_eq_mutualInfo_compProd (μZ : Measure Z_lat) (κ : Kernel Z_lat Gate) :
    gatingRate μZ κ = (mutualInfo (μZ ⊗ₘ κ)).toReal := by
  rw [gatingRate_def, channelMutualInfo_def]

/-- Nonnegativity of the gating rate $R_g = I(Z; T) \ge 0$. -/
theorem gatingRate_nonneg (μZ : Measure Z_lat) (κ : Kernel Z_lat Gate) :
    0 ≤ gatingRate μZ κ :=
  ENNReal.toReal_nonneg

/-- The achieved gating rate $R_g = I(Z; T)$ (in nats) of random variables
$Z : \Omega \to Z_{\mathrm{lat}}$ and $T : \Omega \to \mathrm{Gate}$ under probability measure
$P$. -/
noncomputable def gatingRateRV (Z : Ω → Z_lat) (T : Ω → Gate) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z T P).toReal

/-- Definitional unfolding of `gatingRateRV`. -/
theorem gatingRateRV_def (Z : Ω → Z_lat) (T : Ω → Gate) (P : Measure Ω) :
    gatingRateRV Z T P = (mutualInfoRV Z T P).toReal := rfl

/-- An uninformed (constant) stochastic gate `Kernel.const Z_lat ν₀` has zero channel mutual
information with the latent input $Z$. -/
theorem mutualInfo_compProd_const (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (ν₀ : Measure Gate) [IsProbabilityMeasure ν₀] :
    mutualInfo (μZ ⊗ₘ Kernel.const Z_lat ν₀) = 0 := by
  rw [← channelMutualInfo_def, channelMutualInfo_const]

/-- An uninformed (constant) stochastic gate `Kernel.const Z_lat ν₀` achieves gating rate
$R_g = 0$. -/
@[simp, grind =]
theorem gatingRate_const (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (ν₀ : Measure Gate) [IsProbabilityMeasure ν₀] :
    gatingRate μZ (Kernel.const Z_lat ν₀) = 0 := by
  simp [gatingRate_def, channelMutualInfo_const]

/-- **KL-to-prior variational upper bound on gating rate (Section III, line 121)**: for any
stochastic gate `κ` and any prior probability distribution `prior` on `Gate`, the mutual
information $I(Z; T)$ is upper-bounded by the Kullback–Leibler divergence
$D(P_{Z, T} \Vert P_Z \otimes Q_{\mathrm{prior}})$ to the product of the latent marginal and the
prior. -/
theorem mutualInfo_compProd_le_klDiv_prod_prior (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (κ : Kernel Z_lat Gate) [IsMarkovKernel κ]
    (prior : Measure Gate) [IsProbabilityMeasure prior] :
    mutualInfo (μZ ⊗ₘ κ) ≤ klDiv (μZ ⊗ₘ κ) (μZ.prod prior) := by
  have hfst : (μZ ⊗ₘ κ).fst = μZ := Measure.fst_compProd μZ κ
  simpa [hfst] using mutualInfo_le_klDiv_fst_prod (ρ := μZ ⊗ₘ κ) prior

/-- Real-valued form of `mutualInfo_compProd_le_klDiv_prod_prior` when the KL divergence to the
prior is finite. -/
theorem gatingRate_le_klDiv_prod_prior (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (κ : Kernel Z_lat Gate) [IsMarkovKernel κ]
    (prior : Measure Gate) [IsProbabilityMeasure prior]
    (hfin : klDiv (μZ ⊗ₘ κ) (μZ.prod prior) ≠ ⊤) :
    gatingRate μZ κ ≤ (klDiv (μZ ⊗ₘ κ) (μZ.prod prior)).toReal := by
  rw [gatingRate_eq_mutualInfo_compProd]
  exact ENNReal.toReal_mono hfin (mutualInfo_compProd_le_klDiv_prod_prior μZ κ prior)

/-- **Average conditional KL-to-prior variational upper bound (Section III, line 121)**:
$I(Z; T) \le \int_z D_{\mathrm{KL}}(P(T \mid Z = z) \Vert Q_{\mathrm{prior}})\, dP_Z(z)$,
justifying variational estimation of $R_g$ by the expected KL divergence from the stochastic gate
to a fixed prior $Q_{\mathrm{prior}}$. -/
theorem gatingRate_le_lintegral_klDiv_prior
    [MeasurableSpace.CountableOrCountablyGenerated Z_lat Gate]
    (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (κ : Kernel Z_lat Gate) [IsMarkovKernel κ]
    (prior : Measure Gate) [IsProbabilityMeasure prior]
    (hfin : (∫⁻ z, klDiv (κ z) prior ∂μZ) ≠ ⊤) :
    gatingRate μZ κ ≤ (∫⁻ z, klDiv (κ z) prior ∂μZ).toReal :=
  ENNReal.toReal_mono hfin (channelMutualInfo_le_lintegral_klDiv μZ κ prior)

end GatingRate

/-! ### 2. Topology-Dependent Rate-Distortion Function (Equation (8)) -/

section TopologyRateDistortion

variable {Z_lat Y Y_hat Gate : Type*}
  [MeasurableSpace Z_lat] [MeasurableSpace Y] [MeasurableSpace Gate]

/-- The set of feasible stochastic gate channels $\{P(T \mid Z) : I(Z; T) \le R_g\}$ transmitting
at most $R_g \ge 0$ nats per sample under latent distribution `μZ` (Equation (8)).
Negative rate budgets $R_g < 0$ are explicitly infeasible (empty). -/
def feasibleGateKernels (μZ : Measure Z_lat) (R_g : ℝ) : Set (Kernel Z_lat Gate) :=
  {κ : Kernel Z_lat Gate |
    0 ≤ R_g ∧ IsMarkovKernel κ ∧ channelMutualInfo μZ κ ≤ ENNReal.ofReal R_g}

/-- Definitional unfolding of `feasibleGateKernels`. -/
theorem feasibleGateKernels_def (μZ : Measure Z_lat) (R_g : ℝ) :
    feasibleGateKernels (Gate := Gate) μZ R_g =
      {κ : Kernel Z_lat Gate |
        0 ≤ R_g ∧ IsMarkovKernel κ ∧ channelMutualInfo μZ κ ≤ ENNReal.ofReal R_g} := rfl

/-- Membership characterization for `feasibleGateKernels`. -/
@[simp, grind =]
theorem mem_feasibleGateKernels_iff {μZ : Measure Z_lat} {R_g : ℝ} {κ : Kernel Z_lat Gate} :
    κ ∈ feasibleGateKernels μZ R_g ↔
      0 ≤ R_g ∧ IsMarkovKernel κ ∧ channelMutualInfo μZ κ ≤ ENNReal.ofReal R_g := Iff.rfl

/-- For a negative rate budget $R_g < 0$, no stochastic gate channel is feasible. -/
theorem feasibleGateKernels_eq_empty_of_neg (μZ : Measure Z_lat) {R_g : ℝ} (hR : R_g < 0) :
    feasibleGateKernels (Gate := Gate) μZ R_g = ∅ := by
  ext κ
  simp only [mem_feasibleGateKernels_iff, mem_empty_iff_false, iff_false, not_and]
  intro h0
  linarith

/-- Every uninformed constant gate `Kernel.const Z_lat ν₀` lies in `feasibleGateKernels μZ R_g` for
any nonnegative rate budget $R_g \ge 0$. -/
theorem const_mem_feasibleGateKernels (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (ν₀ : Measure Gate) [IsProbabilityMeasure ν₀] {R_g : ℝ} (hR : 0 ≤ R_g) :
    Kernel.const Z_lat ν₀ ∈ feasibleGateKernels μZ R_g := by
  refine ⟨hR, inferInstance, ?_⟩
  rw [channelMutualInfo_const]
  exact _root_.zero_le

/-- Whenever `Gate` admits a probability measure `ν₀` and $R_g \ge 0$,
`feasibleGateKernels μZ R_g` is nonempty. -/
theorem feasibleGateKernels_nonempty (μZ : Measure Z_lat) [IsProbabilityMeasure μZ]
    (ν₀ : Measure Gate) [IsProbabilityMeasure ν₀] {R_g : ℝ} (hR : 0 ≤ R_g) :
    (feasibleGateKernels (Gate := Gate) μZ R_g).Nonempty :=
  ⟨Kernel.const Z_lat ν₀, const_mem_feasibleGateKernels μZ ν₀ hR⟩

/-- Increasing the rate budget $R_1 \le R_2$ enlarges the feasible gate-channel set. -/
@[gcongr]
theorem feasibleGateKernels_mono (μZ : Measure Z_lat) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    feasibleGateKernels (Gate := Gate) μZ R₁ ⊆ feasibleGateKernels (Gate := Gate) μZ R₂ :=
  fun _ ⟨h0, hM, hI⟩ ↦ ⟨h0.trans hR, hM, hI.trans (ENNReal.ofReal_le_ofReal hR)⟩

/-- Expected prediction loss $\mathbb{E}_{(Z, Y) \sim \mu_{ZY}, T \sim \kappa(\cdot \mid Z)}
[\ell(\hat{Y}_{\mathcal{T}, T}, Y)]$ evaluated under a stochastic gate Markov kernel
`κ : Kernel Z_lat Gate` (Equation (8)). -/
noncomputable def expectedGatedLoss (μZY : Measure (Z_lat × Y))
    (ℓ : Y_hat → Y → ℝ) (yHat_T : Z_lat → Gate → Y_hat)
    (κ : Kernel Z_lat Gate) : ℝ :=
  ∫ p : Z_lat × Y, (∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)) ∂μZY

/-- Definitional unfolding of `expectedGatedLoss`. -/
theorem expectedGatedLoss_def (μZY : Measure (Z_lat × Y))
    (ℓ : Y_hat → Y → ℝ) (yHat_T : Z_lat → Gate → Y_hat)
    (κ : Kernel Z_lat Gate) :
    expectedGatedLoss μZY ℓ yHat_T κ =
      ∫ p : Z_lat × Y, (∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)) ∂μZY := rfl

/-- Nonnegativity of `expectedGatedLoss` when the point loss $\ell \ge 0$. -/
theorem expectedGatedLoss_nonneg (μZY : Measure (Z_lat × Y))
    {ℓ : Y_hat → Y → ℝ} (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y)
    (yHat_T : Z_lat → Gate → Y_hat) (κ : Kernel Z_lat Gate) :
    0 ≤ expectedGatedLoss μZY ℓ yHat_T κ :=
  integral_nonneg fun p ↦ integral_nonneg fun t ↦ hℓ₀ (yHat_T p.1 t) p.2

/-- Upper bound `expectedGatedLoss ≤ 1` when $\mu_{ZY}$ is a probability measure, `κ` is a Markov
kernel, and the gated loss $\ell(\hat{Y}_{\mathcal{T}, T}, Y) \in [0, 1]$ is jointly measurable. -/
theorem expectedGatedLoss_le_one (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    {ℓ : Y_hat → Y → ℝ} {yHat_T : Z_lat → Gate → Y_hat}
    (hℓ_meas : Measurable (fun q : (Z_lat × Y) × Gate ↦ ℓ (yHat_T q.1.1 q.2) q.1.2))
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    (κ : Kernel Z_lat Gate) [IsMarkovKernel κ] :
    expectedGatedLoss μZY ℓ yHat_T κ ≤ 1 := by
  let κZY : Kernel (Z_lat × Y) Gate := κ.comap Prod.fst measurable_fst
  have hinner_meas : Measurable (fun p : Z_lat × Y ↦ ∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)) :=
    (hℓ_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κZY)).measurable
  have hinner_bdd : ∀ p : Z_lat × Y,
      0 ≤ (∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)) ∧
        (∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)) ≤ 1 := by
    intro p
    refine ⟨integral_nonneg fun t ↦ hℓ₀ _ _, ?_⟩
    have ht_meas : Measurable (fun t : Gate ↦ ℓ (yHat_T p.1 t) p.2) :=
      hℓ_meas.comp (measurable_const.prodMk measurable_id)
    have ht_int : Integrable (fun t : Gate ↦ ℓ (yHat_T p.1 t) p.2) (κ p.1) :=
      Integrable.of_mem_Icc 0 1 ht_meas.aemeasurable
        (ae_of_all _ fun t ↦ ⟨hℓ₀ _ _, hℓ₁ _ _⟩)
    calc ∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)
        ≤ ∫ _ : Gate, (1 : ℝ) ∂(κ p.1) := integral_mono ht_int (integrable_const 1) fun t ↦ hℓ₁ _ _
      _ = 1 := by simp
  have houter_int :
      Integrable (fun p : Z_lat × Y ↦ ∫ t : Gate, ℓ (yHat_T p.1 t) p.2 ∂(κ p.1)) μZY :=
    Integrable.of_mem_Icc 0 1 hinner_meas.aemeasurable (ae_of_all _ hinner_bdd)
  calc expectedGatedLoss μZY ℓ yHat_T κ
      ≤ ∫ _ : Z_lat × Y, (1 : ℝ) ∂μZY :=
        integral_mono houter_int (integrable_const 1) fun p ↦ (hinner_bdd p).2
    _ = 1 := by simp

/-- **Equation (8)**: Topology-dependent rate-distortion function
$$\mathsf{D}_{\mathcal{T}}(R_g) =
  \inf_{P(T \mid Z) : I(Z; T) \le R_g} \mathbb{E}\big[\ell(\hat{Y}_{\mathcal{T}, T}, Y)\big],$$
representing the minimum achievable expected prediction loss on topology $\mathcal{T}$ when the
local gate transmits at most $R_g$ nats per sample under latent marginal $\mu_{ZY}.\mathrm{fst}$. -/
noncomputable def topologyRateDistortion (μZY : Measure (Z_lat × Y))
    (ℓ : Y_hat → Y → ℝ) (yHat_T : Z_lat → Gate → Y_hat) (R_g : ℝ) : ℝ :=
  sInf (expectedGatedLoss μZY ℓ yHat_T '' feasibleGateKernels μZY.fst R_g)

/-- Definitional unfolding of `topologyRateDistortion`. -/
theorem topologyRateDistortion_def (μZY : Measure (Z_lat × Y))
    (ℓ : Y_hat → Y → ℝ) (yHat_T : Z_lat → Gate → Y_hat) (R_g : ℝ) :
    topologyRateDistortion μZY ℓ yHat_T R_g =
      sInf (expectedGatedLoss μZY ℓ yHat_T '' feasibleGateKernels μZY.fst R_g) := rfl

/-- When the point loss $\ell$ is nonnegative, the image of `feasibleGateKernels μZY.fst R_g`
under `expectedGatedLoss μZY ℓ yHat_T` is bounded below by `0`. -/
theorem bddBelow_image_feasibleGateKernels (μZY : Measure (Z_lat × Y))
    {ℓ : Y_hat → Y → ℝ} (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y)
    (yHat_T : Z_lat → Gate → Y_hat) (R_g : ℝ) :
    BddBelow (expectedGatedLoss μZY ℓ yHat_T '' feasibleGateKernels μZY.fst R_g) :=
  ⟨0, by rintro _ ⟨κ, -, rfl⟩; exact expectedGatedLoss_nonneg μZY hℓ₀ yHat_T κ⟩

/-- Any feasible gate channel $\kappa \in \mathrm{feasibleGateKernels}(\mu_{ZY}.\mathrm{fst}, R_g)$
upper-bounds $\mathsf{D}_{\mathcal{T}}(R_g)$ when $\ell \ge 0$. -/
theorem topologyRateDistortion_le_of_mem (μZY : Measure (Z_lat × Y))
    {ℓ : Y_hat → Y → ℝ} (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y)
    (yHat_T : Z_lat → Gate → Y_hat) {R_g : ℝ} {κ : Kernel Z_lat Gate}
    (hκ : κ ∈ feasibleGateKernels μZY.fst R_g) :
    topologyRateDistortion μZY ℓ yHat_T R_g ≤ expectedGatedLoss μZY ℓ yHat_T κ :=
  csInf_le (bddBelow_image_feasibleGateKernels μZY hℓ₀ yHat_T R_g) ⟨κ, hκ, rfl⟩

/-- Nonnegativity of $\mathsf{D}_{\mathcal{T}}(R_g)$ for nonnegative prediction losses. -/
theorem topologyRateDistortion_nonneg (μZY : Measure (Z_lat × Y))
    {ℓ : Y_hat → Y → ℝ} (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y)
    (yHat_T : Z_lat → Gate → Y_hat) (R_g : ℝ) :
    0 ≤ topologyRateDistortion μZY ℓ yHat_T R_g := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨κ, -, rfl⟩
  exact expectedGatedLoss_nonneg μZY hℓ₀ yHat_T κ

/-- Upper bound $\mathsf{D}_{\mathcal{T}}(R_g) \le 1$ for $[0, 1]$-bounded jointly measurable
prediction losses and nonnegative rate budget $R_g \ge 0$. -/
theorem topologyRateDistortion_le_one (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    (ν₀ : Measure Gate) [IsProbabilityMeasure ν₀]
    {ℓ : Y_hat → Y → ℝ} {yHat_T : Z_lat → Gate → Y_hat}
    (hℓ_meas : Measurable (fun q : (Z_lat × Y) × Gate ↦ ℓ (yHat_T q.1.1 q.2) q.1.2))
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    {R_g : ℝ} (hR : 0 ≤ R_g) :
    topologyRateDistortion μZY ℓ yHat_T R_g ≤ 1 :=
  (topologyRateDistortion_le_of_mem μZY hℓ₀ yHat_T
    (const_mem_feasibleGateKernels μZY.fst ν₀ hR)).trans
    (expectedGatedLoss_le_one μZY hℓ_meas hℓ₀ hℓ₁ (Kernel.const Z_lat ν₀))

/-- **Antitonicity of $\mathsf{D}_{\mathcal{T}}(R)$ (Section III, lines 123 and 151)**:
$\mathsf{D}_{\mathcal{T}}(R)$ is non-increasing in the gating rate budget $R \ge 0$, i.e., for
$0 \le R_1 \le R_2$, $\mathsf{D}_{\mathcal{T}}(R_2) \le \mathsf{D}_{\mathcal{T}}(R_1)$. -/
theorem topologyRateDistortion_anti (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    (ν₀ : Measure Gate) [IsProbabilityMeasure ν₀]
    {ℓ : Y_hat → Y → ℝ} (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y)
    (yHat_T : Z_lat → Gate → Y_hat)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    topologyRateDistortion μZY ℓ yHat_T R₂ ≤ topologyRateDistortion μZY ℓ yHat_T R₁ :=
  csInf_le_csInf (bddBelow_image_feasibleGateKernels μZY hℓ₀ yHat_T R₂)
    ((feasibleGateKernels_nonempty μZY.fst ν₀ hR₁).image (expectedGatedLoss μZY ℓ yHat_T))
    (Set.image_mono (feasibleGateKernels_mono μZY.fst hR))

end TopologyRateDistortion

/-! ### 3. Regularized Finite-Rate Topology Objective (Equation (9)) -/

section TrainingObjective

variable {V Z W Gate : Type*} [Fintype V] [MeasurableSpace Z] [MeasurableSpace Gate]

/-- **Equation (9)**: The regularized finite-rate topology objective
$\mathsf{R}_S(W_{\mathcal{T}}) + \lambda R_g(W_{\mathcal{T}}) + \mu \mathsf{B}_{\mathcal{T}}$
balancing empirical risk, finite-rate gating mutual information, and training exchange bandwidth. -/
def trainingObjective (lam mu R_S R_g B_T : ℝ) : ℝ :=
  R_S + lam * R_g + mu * B_T

/-- Definitional unfolding of `trainingObjective`. -/
theorem trainingObjective_def (lam mu R_S R_g B_T : ℝ) :
    trainingObjective lam mu R_S R_g B_T = R_S + lam * R_g + mu * B_T := rfl

/-- Concrete evaluation of the Equation (9) objective on a training sample `sample : Fin m → Z`,
training subgraph `T : Digraph V`, and model parameters `w : W`. -/
noncomputable def inlTrainingObjective {m : ℕ} (lam mu s q : ℝ) (d : V × V → ℝ)
    (L : W → Z → ℝ) (μZ : W → Measure Z) (κ : W → Kernel Z Gate)
    (sample : Fin m → Z) (T : Digraph V) (w : W) : ℝ :=
  trainingObjective lam mu (empiricalRisk L sample w)
    (gatingRate (μZ w) (κ w)) (trainingBandwidth s q d T)

/-- Definitional unfolding of `inlTrainingObjective`. -/
theorem inlTrainingObjective_def {m : ℕ} (lam mu s q : ℝ) (d : V × V → ℝ)
    (L : W → Z → ℝ) (μZ : W → Measure Z) (κ : W → Kernel Z Gate)
    (sample : Fin m → Z) (T : Digraph V) (w : W) :
    inlTrainingObjective lam mu s q d L μZ κ sample T w =
      empiricalRisk L sample w + lam * gatingRate (μZ w) (κ w) +
        mu * trainingBandwidth s q d T := rfl

/-- Nonnegativity of `inlTrainingObjective` under nonnegative regularization weights
$\lambda, \mu \ge 0$ and nonnegative loss and link parameters. -/
theorem inlTrainingObjective_nonneg {m : ℕ} {lam mu s q : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s) (hq : 0 ≤ q)
    {d : V × V → ℝ} (hd : ∀ e, 0 ≤ d e)
    {L : W → Z → ℝ} (hL : ∀ w z, 0 ≤ L w z)
    (μZ : W → Measure Z) (κ : W → Kernel Z Gate)
    (sample : Fin m → Z) (T : Digraph V) (w : W) :
    0 ≤ inlTrainingObjective lam mu s q d L μZ κ sample T w := by
  rw [inlTrainingObjective_def]
  have h1 : 0 ≤ empiricalRisk L sample w := empiricalRisk_nonneg hL sample w
  have h2 : 0 ≤ lam * gatingRate (μZ w) (κ w) := mul_nonneg hlam (gatingRate_nonneg _ _)
  have h3 : 0 ≤ mu * trainingBandwidth s q d T :=
    mul_nonneg hmu (trainingBandwidth_nonneg hs hq hd T)
  linarith

end TrainingObjective

/-! ### 4. Xu–Raginsky Mutual-Information Generalization Bound and Proposition 2 -/

section GeneralizationBound

variable {Z W Ω : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]

/-- Single-coordinate Hoeffding MGF bound for a `[0, 1]`-valued measurable function `g`:
for every $v \in \mathbb{R}$,
$\int_z \exp(v (\mathbb{E}[g] - g(z))) \, d\mu(z) \le \exp(v^2 / 8)$. -/
private lemma single_coord_centered_exp_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {g : Z → ℝ} (hg_meas : Measurable g) (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1)
    (v : ℝ) :
    ∫ z, Real.exp (v * ((∫ y, g y ∂μ) - g z)) ∂μ ≤ Real.exp (v ^ 2 / 8) := by
  let meanG : ℝ := ∫ y, g y ∂μ
  let X : Z → ℝ := fun z ↦ meanG - g z
  have hg_int : Integrable g μ :=
    Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable (ae_of_all _ fun z ↦ ⟨hg₀ z, hg₁ z⟩)
  have hX_meas : AEMeasurable X μ := (measurable_const.sub hg_meas).aemeasurable
  have hIcc : ∀ᵐ z ∂μ, X z ∈ Set.Icc (meanG - 1) meanG :=
    ae_of_all _ fun z ↦ ⟨by linarith [hg₁ z], by linarith [hg₀ z]⟩
  have hX_mean : ∫ z, X z ∂μ = 0 := by
    change ∫ z, (meanG - g z) ∂μ = 0
    rw [integral_sub (integrable_const meanG) hg_int, integral_const, probReal_univ, one_smul]
    exact sub_self meanG
  have hhoeff := InformationTheory.integral_exp_mul_le_of_mem_Icc hX_meas hIcc v
  refine hhoeff.trans_eq ?_
  rw [hX_mean]
  congr 1
  ring

/-- Multi-sample i.i.d. Hoeffding MGF bound on `Measure.pi (fun _ : Fin m ↦ μ)` for $m > 0$:
for any `[0, 1]`-valued measurable function `g : Z → ℝ` and any $\lambda \in \mathbb{R}$,
$\int_s \exp(\lambda (\mathbb{E}[g] - \frac{1}{m}\sum_{i=1}^m g(s_i))) \, d\mu^{\otimes m}(s)
\le \exp(\lambda^2 / (8 m))$. -/
private lemma pi_sample_centered_exp_le {m : ℕ} (hm : 0 < m)
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {g : Z → ℝ} (hg_meas : Measurable g) (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1)
    (lam : ℝ) :
    ∫ s : Fin m → Z,
        Real.exp (lam * ((∫ y, g y ∂μ) - (1 / (m : ℝ)) * ∑ i : Fin m, g (s i)))
        ∂(Measure.pi fun _ : Fin m ↦ μ) ≤
      Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let meanG : ℝ := ∫ y, g y ∂μ
  let f : Z → ℝ := fun z ↦ Real.exp ((lam / (m : ℝ)) * (meanG - g z))
  have hpoint : ∀ s : Fin m → Z,
      Real.exp (lam * ((∫ y, g y ∂μ) - (1 / (m : ℝ)) * ∑ i : Fin m, g (s i))) =
        ∏ i : Fin m, f (s i) := by
    intro s
    dsimp only [f]
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ i : Fin m, (lam / (m : ℝ)) * (meanG - g (s i)) =
        ∑ _ : Fin m, (lam / (m : ℝ)) * meanG -
          ∑ i : Fin m, (lam / (m : ℝ)) * g (s i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hm_ne]
    dsimp only [meanG]
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_fintype_prod_eq_pow, Fintype.card_fin]
  have hf_nonneg : 0 ≤ ∫ z, f z ∂μ :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hstep : ∫ z, f z ∂μ ≤ Real.exp ((lam / (m : ℝ)) ^ 2 / 8) :=
    single_coord_centered_exp_le μ hg_meas hg₀ hg₁ (lam / (m : ℝ))
  calc (∫ z, f z ∂μ) ^ m
      ≤ (Real.exp ((lam / (m : ℝ)) ^ 2 / 8)) ^ m := pow_le_pow_left₀ hf_nonneg hstep m
    _ = Real.exp ((m : ℝ) * ((lam / (m : ℝ)) ^ 2 / 8)) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by
        congr 1
        field_simp [hm_ne]

/-- Measurability of `populationRisk μ L` when `L` is jointly measurable. -/
theorem measurable_populationRisk (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : W → Z → ℝ} (hL_meas : Measurable (Function.uncurry L)) :
    Measurable (populationRisk μ L) :=
  hL_meas.stronglyMeasurable.integral_prod_right.measurable

/-- Joint measurability of `empiricalRisk L` on `(Fin m → Z) × W` when `L` is jointly measurable. -/
theorem measurable_empiricalRisk {m : ℕ} {L : W → Z → ℝ}
    (hL_meas : Measurable (Function.uncurry L)) :
    Measurable (fun p : (Fin m → Z) × W ↦ empiricalRisk L p.1 p.2) := by
  simp_rw [empiricalRisk_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact hL_meas.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

/-- **One-sided Donsker–Varadhan mutual-information generalization bound at temperature `lam > 0`**:
for any joint probability distribution $\rho$ on $(\mathrm{Fin}\ m \to Z) \times W$ with training
marginal $\rho_1 = \mu^{\otimes m}$, finite mutual information $I(\rho) < \infty$, and
$[0, 1]$-bounded measurable loss $L$,
$$\left|\int \mathsf{R}(w)\,d\rho - \int \mathsf{R}_S(s, w)\,d\rho\right|
  \le \frac{I(\rho) + \lambda^2 / (8 m)}{\lambda}.$$ -/
theorem abs_expected_populationRisk_sub_empiricalRisk_le_div_lam {m : ℕ} (hm : 0 < m)
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : W → Z → ℝ} (hL_meas : Measurable (Function.uncurry L))
    (hL₀ : ∀ w z, 0 ≤ L w z) (hL₁ : ∀ w z, L w z ≤ 1)
    (ρ : Measure ((Fin m → Z) × W)) [IsProbabilityMeasure ρ]
    (hρ_fst : ρ.fst = Measure.pi fun _ : Fin m ↦ μ)
    (hI : mutualInfo ρ ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) :
    |∫ p, populationRisk μ L p.2 ∂ρ - ∫ p, empiricalRisk L p.1 p.2 ∂ρ| ≤
      ((mutualInfo ρ).toReal + lam ^ 2 / (8 * (m : ℝ))) / lam := by
  have hkl : klDiv ρ (ρ.fst.prod ρ.snd) ≠ ⊤ := by rwa [← InformationTheory.mutualInfo_def]
  have hR_meas : Measurable (fun p : (Fin m → Z) × W ↦ populationRisk μ L p.2) :=
    (measurable_populationRisk μ hL_meas).comp measurable_snd
  have hRS_meas : Measurable (fun p : (Fin m → Z) × W ↦ empiricalRisk L p.1 p.2) :=
    measurable_empiricalRisk hL_meas
  have hL_int_w : ∀ w, Integrable (L w) μ := fun w ↦
    Integrable.of_mem_Icc 0 1 (hL_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun z ↦ ⟨hL₀ w z, hL₁ w z⟩)
  have hR_bdd : ∀ p : (Fin m → Z) × W, 0 ≤ populationRisk μ L p.2 ∧ populationRisk μ L p.2 ≤ 1 :=
    fun p ↦ ⟨populationRisk_nonneg μ hL₀ p.2, populationRisk_le_one μ hL_int_w hL₁ p.2⟩
  have hRS_bdd : ∀ p : (Fin m → Z) × W,
      0 ≤ empiricalRisk L p.1 p.2 ∧ empiricalRisk L p.1 p.2 ≤ 1 :=
    fun p ↦ ⟨empiricalRisk_nonneg hL₀ p.1 p.2, empiricalRisk_le_one hL₁ p.1 p.2⟩
  have hR_int : Integrable (fun p : (Fin m → Z) × W ↦ populationRisk μ L p.2) ρ :=
    Integrable.of_mem_Icc 0 1 hR_meas.aemeasurable (ae_of_all _ hR_bdd)
  have hRS_int : Integrable (fun p : (Fin m → Z) × W ↦ empiricalRisk L p.1 p.2) ρ :=
    Integrable.of_mem_Icc 0 1 hRS_meas.aemeasurable (ae_of_all _ hRS_bdd)
  have hone_side : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∫ p, sgn * (populationRisk μ L p.2 - empiricalRisk L p.1 p.2) ∂ρ ≤
        ((mutualInfo ρ).toReal + lam ^ 2 / (8 * (m : ℝ))) / lam := by
    intro sgn hsgn
    let f : (Fin m → Z) × W → ℝ :=
      fun p ↦ sgn * (populationRisk μ L p.2 - empiricalRisk L p.1 p.2)
    have hf_meas : Measurable f := measurable_const.mul (hR_meas.sub hRS_meas)
    have hf_abs : ∀ p, |f p| ≤ 1 := fun p ↦ by
      dsimp only [f]
      rw [abs_mul,
        show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_le]
      exact ⟨by linarith [(hR_bdd p).1, (hRS_bdd p).2],
        by linarith [(hR_bdd p).2, (hRS_bdd p).1]⟩
    have hf_int : Integrable f ρ :=
      Integrable.of_mem_Icc (-1) 1 hf_meas.aemeasurable
        (ae_of_all _ fun p ↦ abs_le.mp (hf_abs p))
    have hef_int : Integrable (fun p ↦ Real.exp (lam * f p)) (ρ.fst.prod ρ.snd) :=
      Integrable.of_mem_Icc 0 (Real.exp lam) ((hf_meas.const_mul lam).exp).aemeasurable
        (ae_of_all _ fun p ↦ ⟨(Real.exp_pos _).le,
          Real.exp_le_exp.mpr (by
            have h1 : f p ≤ 1 := (abs_le.mp (hf_abs p)).2
            nlinarith)⟩)
    have hdv := ProbabilityTheory.donskerVaradhan_mul_integral_le hf_int hlam hef_int hkl
    rw [← InformationTheory.mutualInfo_def] at hdv
    have hprod_le : ∫ p, Real.exp (lam * f p) ∂(ρ.fst.prod ρ.snd) ≤
        Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by
      rw [MeasureTheory.integral_prod_symm _ hef_int]
      have hw_le : ∀ w : W,
          ∫ s, Real.exp (lam * f (s, w)) ∂ρ.fst ≤ Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by
        intro w
        rw [hρ_fst]
        have hLw_meas : Measurable (L w) :=
          hL_meas.comp (measurable_const.prodMk measurable_id)
        have hstep := pi_sample_centered_exp_le hm μ hLw_meas (hL₀ w) (hL₁ w) (lam * sgn)
        have hsq : (lam * sgn) ^ 2 = lam ^ 2 := by
          rcases hsgn with rfl | rfl <;> ring
        rw [hsq] at hstep
        refine (le_of_eq ?_).trans hstep
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only [f]
        rw [populationRisk_def, empiricalRisk_def]
        congr 1
        ring
      calc ∫ w, (∫ s, Real.exp (lam * f (s, w)) ∂ρ.fst) ∂ρ.snd
          ≤ ∫ _ : W, Real.exp (lam ^ 2 / (8 * (m : ℝ))) ∂ρ.snd :=
            integral_mono_of_nonneg
              (ae_of_all _ fun w ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              (integrable_const _) (ae_of_all _ hw_le)
        _ = Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by simp
    have hlog_le : Real.log (∫ p, Real.exp (lam * f p) ∂(ρ.fst.prod ρ.snd)) ≤
        lam ^ 2 / (8 * (m : ℝ)) := by
      have hpos : 0 < ∫ p, Real.exp (lam * f p) ∂(ρ.fst.prod ρ.snd) :=
        InformationTheory.integral_exp_mul_pos_of_mem_Icc hf_meas.aemeasurable
          (ae_of_all _ fun p ↦ abs_le.mp (hf_abs p)) lam
      rw [← Real.log_exp (lam ^ 2 / (8 * (m : ℝ)))]
      exact Real.log_le_log hpos hprod_le
    refine hdv.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hlam.le
  rw [← integral_sub hR_int hRS_int, abs_le]
  refine ⟨?_, ?_⟩
  · have hneg := hone_side (-1) (Or.inr rfl)
    simp only [neg_one_mul, integral_neg] at hneg
    linarith
  · have hpos := hone_side 1 (Or.inl rfl)
    simpa only [one_mul] using hpos

/-- **Sharp sub-Gaussian mutual-information generalization inequality (Xu & Raginsky 2017,
Theorem 1 for $[0, 1]$-bounded losses)**: for $m > 0$, population law $\mu$, $[0, 1]$-bounded
measurable loss $L$, and joint distribution $\rho$ on $(\mathrm{Fin}\ m \to Z) \times W$ with
training marginal $\rho_1 = \mu^{\otimes m}$ and finite mutual information $I(\rho) < \infty$,
$$\left|\int \mathsf{R}(w)\,d\rho - \int \mathsf{R}_S(s, w)\,d\rho\right|
  \le \sqrt{\frac{1}{2 m} I(\rho)}.$$ -/
theorem abs_expected_populationRisk_sub_empiricalRisk_le_sqrt_half {m : ℕ} (hm : 0 < m)
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : W → Z → ℝ} (hL_meas : Measurable (Function.uncurry L))
    (hL₀ : ∀ w z, 0 ≤ L w z) (hL₁ : ∀ w z, L w z ≤ 1)
    (ρ : Measure ((Fin m → Z) × W)) [IsProbabilityMeasure ρ]
    (hρ_fst : ρ.fst = Measure.pi fun _ : Fin m ↦ μ)
    (hI : mutualInfo ρ ≠ ⊤) :
    |∫ p, populationRisk μ L p.2 ∂ρ - ∫ p, empiricalRisk L p.1 p.2 ∂ρ| ≤
      Real.sqrt ((1 / (2 * (m : ℝ))) * (mutualInfo ρ).toReal) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set I : ℝ := (mutualInfo ρ).toReal
  have hI_nonneg : 0 ≤ I := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hI_nonneg with hI_zero | hI_pos
  · rw [← hI_zero, mul_zero, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hlam_pos : 0 < 8 * (m : ℝ) * ε := by positivity
    have hbound := abs_expected_populationRisk_sub_empiricalRisk_le_div_lam hm μ hL_meas hL₀ hL₁
      ρ hρ_fst hI hlam_pos
    refine hbound.trans_eq ?_
    change (I + (8 * (m : ℝ) * ε) ^ 2 / (8 * (m : ℝ))) / (8 * (m : ℝ) * ε) = ε
    rw [← hI_zero, zero_add]
    field_simp [hm_pos.ne', hε.ne']
  · set lam : ℝ := Real.sqrt (8 * (m : ℝ) * I)
    have h8mI_pos : 0 < 8 * (m : ℝ) * I := by positivity
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr h8mI_pos
    have hbound := abs_expected_populationRisk_sub_empiricalRisk_le_div_lam hm μ hL_meas hL₀ hL₁
      ρ hρ_fst hI hlam_pos
    refine hbound.trans_eq ?_
    have hlam_sq : lam ^ 2 = 8 * (m : ℝ) * I := Real.sq_sqrt h8mI_pos.le
    change (I + lam ^ 2 / (8 * (m : ℝ))) / lam = Real.sqrt ((1 / (2 * (m : ℝ))) * I)
    rw [hlam_sq, mul_div_cancel_left₀ I (by positivity)]
    have hsq_eq : ((I + I) / lam) ^ 2 = (1 / (2 * (m : ℝ))) * I := by
      rw [div_pow, hlam_sq]
      field_simp [hm_pos.ne', hI_pos.ne']
      ring
    rw [← hsq_eq, Real.sqrt_sq (by positivity)]

/-- **Mutual-information generalization inequality (Proposition 2 proof, Section III line 139)**:
$$\left|\int \mathsf{R}(w)\,d\rho - \int \mathsf{R}_S(s, w)\,d\rho\right|
  \le \sqrt{\frac{2}{m} I(S; W_{\mathcal{T}})}.$$ -/
theorem abs_expected_populationRisk_sub_empiricalRisk_le {m : ℕ} (hm : 0 < m)
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : W → Z → ℝ} (hL_meas : Measurable (Function.uncurry L))
    (hL₀ : ∀ w z, 0 ≤ L w z) (hL₁ : ∀ w z, L w z ≤ 1)
    (ρ : Measure ((Fin m → Z) × W)) [IsProbabilityMeasure ρ]
    (hρ_fst : ρ.fst = Measure.pi fun _ : Fin m ↦ μ)
    (hI : mutualInfo ρ ≠ ⊤) :
    |∫ p, populationRisk μ L p.2 ∂ρ - ∫ p, empiricalRisk L p.1 p.2 ∂ρ| ≤
      Real.sqrt ((2 / (m : ℝ)) * (mutualInfo ρ).toReal) := by
  refine (abs_expected_populationRisk_sub_empiricalRisk_le_sqrt_half hm μ hL_meas hL₀ hL₁
    ρ hρ_fst hI).trans ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  linarith

/-- **Markov-kernel data-processing inequality for internal stochastic gates (Proposition 2 proof,
Section III line 140: $S \to W_{\mathcal{T}} \to L$)**: passing the second coordinate of a joint
law `ρ` on `A × B` through any Markov kernel `K : Kernel B C` (representing internal stochastic
gating and loss evaluation conditioned solely on $W_{\mathcal{T}}$) cannot increase mutual
information with the first coordinate: $I(S; L) \le I(S; W_{\mathcal{T}})$. -/
theorem mutualInfo_parallelComp_right_le {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ρ : Measure (A × B)) [IsProbabilityMeasure ρ]
    (K : Kernel B C) [IsMarkovKernel K] :
    mutualInfo ((Kernel.id ∥ₖ K) ∘ₘ ρ) ≤ mutualInfo ρ := by
  have hfst : ((Kernel.id ∥ₖ K) ∘ₘ ρ).fst = ρ.fst := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.fst_apply hs,
      Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
    have hpoint : ∀ p : A × B,
        ((Kernel.id : Kernel A A) ∥ₖ K) p (Prod.fst ⁻¹' s) = (Prod.fst ⁻¹' s).indicator 1 p := by
      intro p
      have hpre : (Prod.fst ⁻¹' s : Set (A × C)) = s ×ˢ Set.univ := by
        ext ⟨a, c⟩; simp
      rw [hpre, Kernel.parallelComp_apply, Measure.prod_prod, Kernel.id_apply,
        measure_univ, mul_one, Measure.dirac_apply' _ hs]
      by_cases hp : p.1 ∈ s
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp]
    simp_rw [hpoint]
    rw [lintegral_indicator_one (measurable_fst hs)]
  have hprod : ρ.fst.prod (K ∘ₘ ρ.snd) = (Kernel.id ∥ₖ K) ∘ₘ (ρ.fst.prod ρ.snd) := by
    rw [Measure.parallelComp_comp_prod, Measure.id_comp]
  calc mutualInfo ((Kernel.id ∥ₖ K) ∘ₘ ρ)
      ≤ klDiv ((Kernel.id ∥ₖ K) ∘ₘ ρ) (((Kernel.id ∥ₖ K) ∘ₘ ρ).fst.prod (K ∘ₘ ρ.snd)) :=
        mutualInfo_le_klDiv_fst_prod (ρ := (Kernel.id ∥ₖ K) ∘ₘ ρ) (K ∘ₘ ρ.snd)
    _ = klDiv ((Kernel.id ∥ₖ K) ∘ₘ ρ) ((Kernel.id ∥ₖ K) ∘ₘ (ρ.fst.prod ρ.snd)) := by
        rw [hfst, hprod]
    _ ≤ klDiv ρ (ρ.fst.prod ρ.snd) := InformationTheory.klDiv_comp_right_le ρ _ (Kernel.id ∥ₖ K)
    _ = mutualInfo ρ := (InformationTheory.mutualInfo_def ρ).symm

/-- **Deterministic-readout data-processing inequality along $S \to W_{\mathcal{T}} \to L$
(Proposition 2 proof, Section III line 140)**: any measurable test-loss readout
$\phi(W_{\mathcal{T}})$ satisfies $I(S; \phi(W_{\mathcal{T}})) \le I(S; W_{\mathcal{T}})$. -/
theorem mutualInfoRV_loss_le_mutualInfoRV_weights {m : ℕ}
    {S : Ω → Fin m → Z} {W_T : Ω → W} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : Measurable S) (hW : Measurable W_T)
    {φ : W → ℝ} (hφ : Measurable φ) :
    mutualInfoRV S (φ ∘ W_T) P ≤ mutualInfoRV S W_T P :=
  InformationTheory.mutualInfoRV_comp_le hS.aemeasurable hW.aemeasurable measurable_id hφ

/-- Single-sample gate-averaged loss
$\mathbb{E}_{T \sim \mathrm{gateKernel}(w, z)}[\ell(\hat{Y}_w(z, T), y)]$ wiring a learned model
predictor `yHat_w` and its internal stochastic gate Markov kernel `gateKernel : Kernel (W × Z_lat)
Gate` into the `gateAveragedLoss` functional of `SystemModel` (Section II, lines 50–54). -/
noncomputable def gatedLoss {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Gate]
    (gateKernel : Kernel (W × Z_lat) Gate)
    (ℓ : Y_hat → Y → ℝ) (yHat_w : W → Z_lat → Gate → Y_hat) :
    W → Z_lat × Y → ℝ :=
  gateAveragedLoss (fun w p ↦ gateKernel (w, p.1))
    (fun w t p ↦ ℓ (yHat_w w p.1 t) p.2)

/-- Definitional unfolding of `gatedLoss`. -/
theorem gatedLoss_def {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Gate]
    (gateKernel : Kernel (W × Z_lat) Gate)
    (ℓ : Y_hat → Y → ℝ) (yHat_w : W → Z_lat → Gate → Y_hat)
    (w : W) (p : Z_lat × Y) :
    gatedLoss gateKernel ℓ yHat_w w p =
      ∫ t : Gate, ℓ (yHat_w w p.1 t) p.2 ∂(gateKernel (w, p.1)) := rfl

private lemma measurable_gatedLoss {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Y] [MeasurableSpace Gate]
    (gateKernel : Kernel (W × Z_lat) Gate) [IsMarkovKernel gateKernel]
    {ℓ : Y_hat → Y → ℝ} {yHat_w : W → Z_lat → Gate → Y_hat}
    (hℓw_meas : Measurable
      (fun q : (W × (Z_lat × Y)) × Gate ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2)) :
    Measurable (Function.uncurry (gatedLoss gateKernel ℓ yHat_w)) := by
  let κ' : Kernel (W × (Z_lat × Y)) Gate :=
    gateKernel.comap (fun p : W × (Z_lat × Y) ↦ (p.1, p.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact measurable_gateAveragedLoss_kernel κ'
    (ℓ := fun w' t q ↦ ℓ (yHat_w w' q.1 t) q.2) hℓw_meas

private lemma gatedLoss_nonneg {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Gate]
    (gateKernel : Kernel (W × Z_lat) Gate)
    {ℓ : Y_hat → Y → ℝ} (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y)
    (yHat_w : W → Z_lat → Gate → Y_hat) (w : W) (p : Z_lat × Y) :
    0 ≤ gatedLoss gateKernel ℓ yHat_w w p := by
  rw [gatedLoss_def]
  exact integral_nonneg fun t ↦ hℓ₀ (yHat_w w p.1 t) p.2

private lemma gatedLoss_le_one {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Y] [MeasurableSpace Gate]
    (gateKernel : Kernel (W × Z_lat) Gate) [IsMarkovKernel gateKernel]
    {ℓ : Y_hat → Y → ℝ} {yHat_w : W → Z_lat → Gate → Y_hat}
    (hℓw_meas : Measurable
      (fun q : (W × (Z_lat × Y)) × Gate ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2))
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    (w : W) (p : Z_lat × Y) :
    gatedLoss gateKernel ℓ yHat_w w p ≤ 1 := by
  let κ' : Kernel (W × (Z_lat × Y)) Gate :=
    gateKernel.comap (fun p : W × (Z_lat × Y) ↦ (p.1, p.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact gateAveragedLoss_kernel_le_one κ'
    (ℓ := fun w' t q ↦ ℓ (yHat_w w' q.1 t) q.2) hℓw_meas
    (fun w' t q ↦ hℓ₀ (yHat_w w' q.1 t) q.2)
    (fun w' t q ↦ hℓ₁ (yHat_w w' q.1 t) q.2) w p

/-- **Proposition 2 (`\label{prop-risk}`, Equations (10)–(11) `\label{eq:empcond}`,
`\label{eq:bound}` — joint-distribution form)**:
Let $W_{\mathcal{T}}$ be learned from an $m$-sample i.i.d. training dataset
$S \sim \mu_{ZY}^{\otimes m}$ on a sparse topology $\mathcal{T}$ with $[0, 1]$-bounded loss $\ell$
and internal stochastic gate Markov kernel `gateKernel`. Suppose the empirical procedure satisfies
Equation (10):
$$\mathbb{E}[\mathsf{R}_S(W_{\mathcal{T}})] \le \mathsf{D}_{\mathcal{T}}(R_g) + \delta_m,$$
where $\mathsf{D}_{\mathcal{T}}(R_g)$ is the topology rate-distortion function of Equation (8) on
the same data law $\mu_{ZY}$ and loss $\ell$. Then Equation (11) holds:
$$\mathbb{E}[\mathsf{R}(W_{\mathcal{T}})] \le
  \mathsf{D}_{\mathcal{T}}(R_g) + \delta_m + \sqrt{\frac{2}{m} I(S; W_{\mathcal{T}})}.$$ -/
theorem sparse_inl_population_risk_bound {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Y] [MeasurableSpace Gate]
    {m : ℕ} (hm : 0 < m)
    (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    {ℓ : Y_hat → Y → ℝ}
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    (yHat_T : Z_lat → Gate → Y_hat)
    (yHat_w : W → Z_lat → Gate → Y_hat)
    (gateKernel : Kernel (W × Z_lat) Gate) [IsMarkovKernel gateKernel]
    (hℓw_meas : Measurable
      (fun q : (W × (Z_lat × Y)) × Gate ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2))
    (ρ : Measure ((Fin m → Z_lat × Y) × W)) [IsProbabilityMeasure ρ]
    (hρ_fst : ρ.fst = Measure.pi fun _ : Fin m ↦ μZY)
    (hI : mutualInfo ρ ≠ ⊤)
    (R_g δ_m : ℝ)
    (hemp : ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ ≤
      topologyRateDistortion μZY ℓ yHat_T R_g + δ_m) :
    ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ ≤
      topologyRateDistortion μZY ℓ yHat_T R_g + δ_m +
        Real.sqrt ((2 / (m : ℝ)) * (mutualInfo ρ).toReal) := by
  have hL_meas := measurable_gatedLoss gateKernel hℓw_meas
  have hL₀ := gatedLoss_nonneg gateKernel hℓ₀ yHat_w
  have hL₁ := gatedLoss_le_one gateKernel hℓw_meas hℓ₀ hℓ₁
  have hgen := abs_expected_populationRisk_sub_empiricalRisk_le hm μZY hL_meas hL₀ hL₁ ρ hρ_fst hI
  have hdiff : ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ -
      ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ ≤
      Real.sqrt ((2 / (m : ℝ)) * (mutualInfo ρ).toReal) :=
    (le_abs_self _).trans hgen
  linarith

/-- **Proposition 2 (`\label{prop-risk}`, Equations (10)–(11) `\label{eq:empcond}`,
`\label{eq:bound}` — random-variable form on $(\Omega, P)$)**:
For random variables $S : \Omega \to (\mathrm{Fin}\ m \to Z_{\mathrm{lat}} \times Y)$ and
$W_{\mathcal{T}} : \Omega \to W$ on a probability space $(\Omega, P)$ where $S$ has i.i.d. law
$\mu_{ZY}^{\otimes m}$ and $I_P(S; W_{\mathcal{T}}) < \infty$, if
$$\mathbb{E}_P[\mathsf{R}_S(S, W_{\mathcal{T}})] \le \mathsf{D}_{\mathcal{T}}(R_g) + \delta_m,$$
then
$$\mathbb{E}_P[\mathsf{R}(W_{\mathcal{T}})] \le
  \mathsf{D}_{\mathcal{T}}(R_g) + \delta_m + \sqrt{\frac{2}{m} I_P(S; W_{\mathcal{T}})}.$$ -/
theorem sparse_inl_population_risk_bound_rv {Z_lat Y Y_hat Gate : Type*}
    [MeasurableSpace Z_lat] [MeasurableSpace Y] [MeasurableSpace Gate]
    {m : ℕ} (hm : 0 < m)
    (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    {ℓ : Y_hat → Y → ℝ}
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    (yHat_T : Z_lat → Gate → Y_hat)
    (yHat_w : W → Z_lat → Gate → Y_hat)
    (gateKernel : Kernel (W × Z_lat) Gate) [IsMarkovKernel gateKernel]
    (hℓw_meas : Measurable
      (fun q : (W × (Z_lat × Y)) × Gate ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin m → Z_lat × Y} {W_T : Ω → W}
    (hS_meas : Measurable S) (hW_meas : Measurable W_T)
    (hS_law : P.map S = Measure.pi fun _ : Fin m ↦ μZY)
    (hI : mutualInfoRV S W_T P ≠ ⊤)
    (R_g δ_m : ℝ)
    (hemp : ∫ ω, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) (S ω) (W_T ω) ∂P ≤
      topologyRateDistortion μZY ℓ yHat_T R_g + δ_m) :
    ∫ ω, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) (W_T ω) ∂P ≤
      topologyRateDistortion μZY ℓ yHat_T R_g + δ_m +
        Real.sqrt ((2 / (m : ℝ)) * (mutualInfoRV S W_T P).toReal) := by
  let ρ : Measure ((Fin m → Z_lat × Y) × W) := P.map fun ω ↦ (S ω, W_T ω)
  have hSW_meas : Measurable (fun ω ↦ (S ω, W_T ω)) := hS_meas.prodMk hW_meas
  have _ : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hSW_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ_fst : ρ.fst = Measure.pi fun _ : Fin m ↦ μZY := by
    rw [Measure.fst, Measure.map_map measurable_fst hSW_meas]
    exact hS_law
  have hI_ρ : mutualInfo ρ ≠ ⊤ := by rwa [← InformationTheory.mutualInfoRV_def]
  have hL_meas := measurable_gatedLoss gateKernel hℓw_meas
  have hR_meas :
      Measurable (fun p : (Fin m → Z_lat × Y) × W ↦
        populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2) :=
    (measurable_populationRisk μZY hL_meas).comp measurable_snd
  have hRS_meas :
      Measurable (fun p : (Fin m → Z_lat × Y) × W ↦
        empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2) :=
    measurable_empiricalRisk hL_meas
  have hR_map :
      ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ =
        ∫ ω, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) (W_T ω) ∂P :=
    integral_map hSW_meas.aemeasurable hR_meas.aestronglyMeasurable
  have hRS_map :
      ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ =
        ∫ ω, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) (S ω) (W_T ω) ∂P :=
    integral_map hSW_meas.aemeasurable hRS_meas.aestronglyMeasurable
  rw [← hR_map, InformationTheory.mutualInfoRV_def]
  refine sparse_inl_population_risk_bound hm μZY hℓ₀ hℓ₁ yHat_T yHat_w gateKernel hℓw_meas
    ρ hρ_fst hI_ρ R_g δ_m ?_
  rwa [hRS_map]

end GeneralizationBound

/-! ### 5. Near-Saturation Bound (Corollary 1, Equation (12)) -/

section NearSaturation

variable {W Z_lat Y Y_hat Gate Ω : Type*}
  [MeasurableSpace W] [MeasurableSpace Z_lat]
  [MeasurableSpace Y] [MeasurableSpace Gate] [MeasurableSpace Ω]

/-- **Intermediate Lipschitz saturation inequality (Proof of Corollary 1, Section III line 151)**:
If $\mathsf{D}_{\mathcal{T}}$ is $L_{\mathcal{T}}$-Lipschitz on $[C_g - \eta, C_g]$ (i.e.
$|\mathsf{D}_{\mathcal{T}}(R) - \mathsf{D}_{\mathcal{T}}(R')| \le L_{\mathcal{T}} |R - R'|$ for
$R, R' \in [C_g - \eta, C_g]$) and the trained gate is $\eta$-saturated ($0 \le C_g - R_g \le \eta$
with $0 \le L_{\mathcal{T}}$), then
$$\mathsf{D}_{\mathcal{T}}(R_g) \le \mathsf{D}_{\mathcal{T}}(C_g) + L_{\mathcal{T}} (C_g - R_g)
  \le \mathsf{D}_{\mathcal{T}}(C_g) + L_{\mathcal{T}} \eta.$$ -/
theorem topologyRateDistortion_le_add_mul_of_lipschitz
    (μZY : Measure (Z_lat × Y)) (ℓ : Y_hat → Y → ℝ) (yHat_T : Z_lat → Gate → Y_hat)
    {R_g C_g η L_T : ℝ} (hL_T : 0 ≤ L_T)
    (hRC : R_g ≤ C_g) (hsat : C_g - R_g ≤ η)
    (hlip : ∀ R₁ ∈ Set.Icc (C_g - η) C_g, ∀ R₂ ∈ Set.Icc (C_g - η) C_g,
      |topologyRateDistortion μZY ℓ yHat_T R₁ - topologyRateDistortion μZY ℓ yHat_T R₂| ≤
        L_T * |R₁ - R₂|) :
    topologyRateDistortion μZY ℓ yHat_T R_g ≤
        topologyRateDistortion μZY ℓ yHat_T C_g + L_T * (C_g - R_g) ∧
      topologyRateDistortion μZY ℓ yHat_T C_g + L_T * (C_g - R_g) ≤
        topologyRateDistortion μZY ℓ yHat_T C_g + L_T * η := by
  have hη : 0 ≤ η := by linarith
  have hRg_mem : R_g ∈ Set.Icc (C_g - η) C_g := ⟨by linarith, hRC⟩
  have hCg_mem : C_g ∈ Set.Icc (C_g - η) C_g := ⟨by linarith, le_rfl⟩
  have h1 := (le_abs_self _).trans (hlip R_g hRg_mem C_g hCg_mem)
  have habs : |R_g - C_g| = C_g - R_g := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [habs] at h1
  have h2 : L_T * (C_g - R_g) ≤ L_T * η := mul_le_mul_of_nonneg_left hsat hL_T
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 1 (`\label{cor-saturation}`, Equation (12) `\label{eq:sat_bound}` —
joint-distribution form)**:
Assume $R_g \le C_g$ and $\mathsf{D}_{\mathcal{T}}(R)$ is $L_{\mathcal{T}}$-Lipschitz on
$[C_g - \eta, C_g]$ with $L_{\mathcal{T}} \ge 0$. If the trained gate is $\eta$-saturated, i.e.
$0 \le C_g - R_g \le \eta$, and the empirical risk condition (10) holds, then Equation (12) holds:
$$\mathbb{E}[\mathsf{R}(W_{\mathcal{T}})] \le
  \mathsf{D}_{\mathcal{T}}(C_g) + L_{\mathcal{T}}\eta + \delta_m +
    \sqrt{\frac{2}{m} I(S; W_{\mathcal{T}})}.$$ -/
theorem near_saturation_population_risk_bound
    {m : ℕ} (hm : 0 < m)
    (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    {ℓ : Y_hat → Y → ℝ}
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    (yHat_T : Z_lat → Gate → Y_hat)
    (yHat_w : W → Z_lat → Gate → Y_hat)
    (gateKernel : Kernel (W × Z_lat) Gate) [IsMarkovKernel gateKernel]
    (hℓw_meas : Measurable
      (fun q : (W × (Z_lat × Y)) × Gate ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2))
    (ρ : Measure ((Fin m → Z_lat × Y) × W)) [IsProbabilityMeasure ρ]
    (hρ_fst : ρ.fst = Measure.pi fun _ : Fin m ↦ μZY)
    (hI : mutualInfo ρ ≠ ⊤)
    {R_g C_g η L_T δ_m : ℝ} (hL_T : 0 ≤ L_T)
    (hRC : R_g ≤ C_g) (hsat : C_g - R_g ≤ η)
    (hlip : ∀ R₁ ∈ Set.Icc (C_g - η) C_g, ∀ R₂ ∈ Set.Icc (C_g - η) C_g,
      |topologyRateDistortion μZY ℓ yHat_T R₁ - topologyRateDistortion μZY ℓ yHat_T R₂| ≤
        L_T * |R₁ - R₂|)
    (hemp : ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ ≤
      topologyRateDistortion μZY ℓ yHat_T R_g + δ_m) :
    ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ ≤
      topologyRateDistortion μZY ℓ yHat_T C_g + L_T * η + δ_m +
        Real.sqrt ((2 / (m : ℝ)) * (mutualInfo ρ).toReal) := by
  have hprop2 := sparse_inl_population_risk_bound hm μZY hℓ₀ hℓ₁ yHat_T yHat_w gateKernel hℓw_meas
    ρ hρ_fst hI R_g δ_m hemp
  have ⟨hlip1, hlip2⟩ :=
    topologyRateDistortion_le_add_mul_of_lipschitz μZY ℓ yHat_T hL_T hRC hsat hlip
  linarith

/-- **Corollary 1 (`\label{cor-saturation}`, Equation (12) `\label{eq:sat_bound}` —
random-variable form on $(\Omega, P)$)**:
Under the hypotheses of `sparse_inl_population_risk_bound_rv`, if $R_g \le C_g$,
$\mathsf{D}_{\mathcal{T}}$ is $L_{\mathcal{T}}$-Lipschitz on $[C_g - \eta, C_g]$, and
$0 \le C_g - R_g \le \eta$, then
$$\mathbb{E}_P[\mathsf{R}(W_{\mathcal{T}})] \le
  \mathsf{D}_{\mathcal{T}}(C_g) + L_{\mathcal{T}}\eta + \delta_m +
    \sqrt{\frac{2}{m} I_P(S; W_{\mathcal{T}})}.$$ -/
theorem near_saturation_population_risk_bound_rv
    {m : ℕ} (hm : 0 < m)
    (μZY : Measure (Z_lat × Y)) [IsProbabilityMeasure μZY]
    {ℓ : Y_hat → Y → ℝ}
    (hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y) (hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1)
    (yHat_T : Z_lat → Gate → Y_hat)
    (yHat_w : W → Z_lat → Gate → Y_hat)
    (gateKernel : Kernel (W × Z_lat) Gate) [IsMarkovKernel gateKernel]
    (hℓw_meas : Measurable
      (fun q : (W × (Z_lat × Y)) × Gate ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2))
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin m → Z_lat × Y} {W_T : Ω → W}
    (hS_meas : Measurable S) (hW_meas : Measurable W_T)
    (hS_law : P.map S = Measure.pi fun _ : Fin m ↦ μZY)
    (hI : mutualInfoRV S W_T P ≠ ⊤)
    {R_g C_g η L_T δ_m : ℝ} (hL_T : 0 ≤ L_T)
    (hRC : R_g ≤ C_g) (hsat : C_g - R_g ≤ η)
    (hlip : ∀ R₁ ∈ Set.Icc (C_g - η) C_g, ∀ R₂ ∈ Set.Icc (C_g - η) C_g,
      |topologyRateDistortion μZY ℓ yHat_T R₁ - topologyRateDistortion μZY ℓ yHat_T R₂| ≤
        L_T * |R₁ - R₂|)
    (hemp : ∫ ω, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) (S ω) (W_T ω) ∂P ≤
      topologyRateDistortion μZY ℓ yHat_T R_g + δ_m) :
    ∫ ω, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) (W_T ω) ∂P ≤
      topologyRateDistortion μZY ℓ yHat_T C_g + L_T * η + δ_m +
        Real.sqrt ((2 / (m : ℝ)) * (mutualInfoRV S W_T P).toReal) := by
  have hprop2 := sparse_inl_population_risk_bound_rv hm μZY hℓ₀ hℓ₁ yHat_T yHat_w gateKernel
    hℓw_meas P hS_meas hW_meas hS_law hI R_g δ_m hemp
  have ⟨hlip1, hlip2⟩ :=
    topologyRateDistortion_le_add_mul_of_lipschitz μZY ℓ yHat_T hL_T hRC hsat hlip
  linarith

end NearSaturation

end Papers.arxiv_2605_23424
