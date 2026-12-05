module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.AugmentedPosterior

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Population Exchange–Gibbs Kernel, Theorem 3, and Proposition 2

This module constructs the general-prior exchange kernel and the concrete sequential $H$-chain
Algorithm 1 population exchange–Gibbs Markov kernel on
`Fin H → ChainState p` from Sections 2.4 and 3 of Han, Modisette, Li, and Haque
(`arXiv:2608.25280v1`). It proves **Theorem 3** and
the sharp $H$-chain **Proposition 2**. The multivariate
Gaussian innovation specialization $\epsilon \sim N_p(0, S)$ and the literal $L$-step auxiliary
ERGM kernel power $K_{\theta'}^L$ formulation appear in `GaussianAndAuxKernel.lean`.

## Main declarations

* `genAuxExpectedAcceptProb`, `genExchangeMCMCKernel`, `genIdealExchangeKernel`,
  `isReversible_genIdealExchangeKernel`, `invariant_condExchangeKernel_condThetaPosterior`,
  `tvDist_genExchangeMCMCKernel_le`: exchange-MCMC transition kernels for general positive priors
  (specializing to `condGaussPrior lam2 t_h` in Algorithm 1 line 9).
* `popStageOneCondKernel`, `popChainSliceKernel`, `idealPopChainSliceKernel`,
  `popChainSliceKernel_map_fst`, `popExchangeGibbsKernel`, `idealPopExchangeGibbsKernel`,
  `singleChainExchangeGibbsKernel`: concrete single-chain and sequential $H$-chain population
  exchange–Gibbs Markov kernels of Algorithm 1.
* `theorem_ideal_population_invariance`: **Theorem 3**, invariance of the $H$-fold product augmented
  posterior $\Pi_H$ under `idealPopExchangeGibbsKernel`.
* `prop_auxiliary_perturbation_one_step`, `prop_auxiliary_perturbation_one_step_single_chain`,
  `prop_auxiliary_perturbation_stationary_sequential`: sharp $H$-chain **Proposition 2**
  one-step bound $H \varepsilon_L$ (and $\varepsilon_L$ for
  $H = 1$) and sequential stationary-distribution bound $H \varepsilon_L / (1 - \tau(P))$.

## Source correspondence

* `main.tex` (`\label{sec:algorithms}`, Section 3):
  - Algorithm 1: `popStageOneCondKernel`, `popChainSliceKernel`,
    `popExchangeGibbsKernel`, `idealPopExchangeGibbsKernel`.
  - Theorem 3:
    `theorem_ideal_population_invariance`.
  - Proposition 2:
    `prop_auxiliary_perturbation_one_step`, `prop_auxiliary_perturbation_one_step_single_chain`,
    `prop_auxiliary_perturbation_stationary_sequential`.

## Formalization Notes

* Proposition 2 (`\label{prop:auxiliary-perturbation}`, Section 3, p. 11 of `arXiv:2608.25280v1`)
  states $\sup_z \|P_L(z, \cdot) - P(z, \cdot)\|_{\mathrm{TV}} \le \varepsilon_L$ and
  $\|\Pi_L - \Pi_H\|_{\mathrm{TV}} \le \varepsilon_L / (1 - \tau(P))$ for the sequential
  $H$-chain kernel ($H \ge 3$) without the factor $H$, and assumes $\tau(P) < 1$ on unbounded
  $\mathbb{R}^p$. Here `prop_auxiliary_perturbation_stationary_sequential` states the sharp
  $H$-chain stationary bound for any sequential coordinate-update kernel satisfying $\tau(P) < 1$,
  while `CompactDomainContraction.lean` provides a concrete Algorithm 1 compact-domain
  instantiation where $\tau(P) < 1$ holds; see `Papers/arxiv_2608_25280/README.md`
  (`## Formalization Notes`) and `PerturbationSharpness.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. General-Prior Exchange Kernel -/

/-- Expected exchange acceptance probability averaged over auxiliary law `μ_aux` for an arbitrary
positive prior density `π_prior : (Fin p → ℝ) → ℝ`. -/
def genAuxExpectedAcceptProb {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ)
    (θ θ' : Fin p → ℝ) : ℝ :=
  ∑ y' : 𝒴, μ_aux θ' y' * exchangeAcceptProb s y y' π_prior q θ θ'

theorem genAuxExpectedAcceptProb_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ)
    (θ θ' : Fin p → ℝ) :
    genAuxExpectedAcceptProb s y π_prior q μ_aux θ θ' =
      ∑ y' : 𝒴, μ_aux θ' y' * exchangeAcceptProb s y y' π_prior q θ θ' := rfl

theorem genAuxExpectedAcceptProb_nonneg {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ : ∀ θ, 0 < π_prior θ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq : ∀ θ θ', 0 ≤ q θ θ')
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ θ' y', 0 ≤ μ_aux θ' y') (θ θ' : Fin p → ℝ) :
    0 ≤ genAuxExpectedAcceptProb s y π_prior q μ_aux θ θ' :=
  Finset.sum_nonneg fun y' _ ↦ mul_nonneg (hμ θ' y')
    (exchangeAcceptProb_nonneg s y y' (hπ θ).le (hπ θ').le (hq θ θ') (hq θ' θ))

theorem genAuxExpectedAcceptProb_le_one {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ}
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (θ θ' : Fin p → ℝ) :
    genAuxExpectedAcceptProb s y π_prior q μ_aux θ θ' ≤ 1 := by
  rw [genAuxExpectedAcceptProb_def]
  calc ∑ y' : 𝒴, μ_aux θ' y' * exchangeAcceptProb s y y' π_prior q θ θ'
    _ ≤ ∑ y' : 𝒴, μ_aux θ' y' * 1 := Finset.sum_le_sum fun y' _ ↦
        mul_le_mul_of_nonneg_left (exchangeAcceptProb_le_one s y y' π_prior q θ θ') (hμ_nn θ' y')
    _ = 1 := by simp [hμ_sum θ']

private lemma measurable_exchangeAcceptProb_param {Ω 𝒴 : Type*} {p : ℕ}
    [MeasurableSpace Ω] (s : 𝒴 → Fin p → ℝ) (y : 𝒴)
    {π_fn : Ω → (Fin p → ℝ) → ℝ} (hπ : Measurable (Function.uncurry π_fn))
    {q_fn : Ω → (Fin p → ℝ) → (Fin p → ℝ) → ℝ}
    (hq : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.1.2 r.2)
    (y' : 𝒴) :
    Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      exchangeAcceptProb s y y' (π_fn r.1.1) (q_fn r.1.1) r.1.2 r.2 := by
  simp only [exchangeAcceptProb_def, exchangeRatio_def]
  have hπ1 : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ π_fn r.1.1 r.1.2 :=
    hπ.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
  have hπ2 : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ π_fn r.1.1 r.2 :=
    hπ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hq_rev : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.2 r.1.2 :=
    hq.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hdot : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      Real.exp (dotProduct (r.1.2 - r.2) (s y' - s y)) :=
    Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).mul measurable_const).comp
        ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact measurable_const.min ((hdot.mul (hπ2.div hπ1)).mul (hq_rev.div hq))

private lemma measurable_genAuxExpectedAcceptProb_param {Ω 𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    [MeasurableSpace Ω] (s : 𝒴 → Fin p → ℝ) (y : 𝒴)
    {π_fn : Ω → (Fin p → ℝ) → ℝ} (hπ : Measurable (Function.uncurry π_fn))
    {q_fn : Ω → (Fin p → ℝ) → (Fin p → ℝ) → ℝ}
    (hq : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.1.2 r.2)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y')) :
    Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      genAuxExpectedAcceptProb s y (π_fn r.1.1) (q_fn r.1.1) μ_aux r.1.2 r.2 := by
  simp only [genAuxExpectedAcceptProb_def]
  exact Finset.measurable_sum Finset.univ fun y' _ ↦
    ((hμ y').comp measurable_snd).mul (measurable_exchangeAcceptProb_param s y hπ hq y')

theorem measurable_genAuxExpectedAcceptProb {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ : Measurable π_prior)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq : Measurable (Function.uncurry q))
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y')) :
    Measurable (Function.uncurry (genAuxExpectedAcceptProb s y π_prior q μ_aux)) := by
  have hm := measurable_genAuxExpectedAcceptProb_param (Ω := Unit) s y
    (π_fn := fun _ ↦ π_prior) (hπ.comp measurable_snd)
    (q_fn := fun _ ↦ q) (hq.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    hμ
  exact hm.comp (((measurable_const (a := ())).prodMk measurable_fst).prodMk measurable_snd)

/-- Exchange-MCMC transition kernel on $\mathbb{R}^p$ for prior density `π_prior` and auxiliary
network law `μ_aux`. -/
def genExchangeMCMCKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) :
    Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  acceptRejectKernel (exchangeMCMCProposalKernel q)
    (fun θ θ' ↦ ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q μ_aux θ θ'))

theorem genExchangeMCMCKernel_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) :
    genExchangeMCMCKernel s y π_prior q μ_aux =
      acceptRejectKernel (exchangeMCMCProposalKernel q)
        (fun θ θ' ↦ ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q μ_aux θ θ')) := rfl

/-- Ideal exchange-MCMC transition kernel for prior density `π_prior` using exact auxiliary draws
`ergmProb s θ'`. -/
def genIdealExchangeKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) : Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  genExchangeMCMCKernel s y π_prior q (fun θ' y' ↦ ergmProb s θ' y')

theorem genIdealExchangeKernel_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (π_prior : (Fin p → ℝ) → ℝ)
    (q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ) :
    genIdealExchangeKernel s y π_prior q =
      genExchangeMCMCKernel s y π_prior q (fun θ' y' ↦ ergmProb s θ' y') := rfl

theorem isMarkovKernel_genExchangeMCMCKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ : Measurable π_prior)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    IsMarkovKernel (genExchangeMCMCKernel s y π_prior q μ_aux) := by
  have : IsMarkovKernel (exchangeMCMCProposalKernel q) :=
    isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
  refine isMarkovKernel_acceptRejectKernel _
    (ENNReal.measurable_ofReal.comp
      (measurable_genAuxExpectedAcceptProb s y hπ hq_meas hμ_meas))
    fun θ θ' ↦ ENNReal.ofReal_le_one.mpr
      (genAuxExpectedAcceptProb_le_one s y π_prior q hμ_nn hμ_sum θ θ')

private lemma gen_exchange_flux_symm {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ : ∀ θ, 0 < π_prior θ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) (θ θ' : Fin p → ℝ) :
    (ergmProb s θ y * π_prior θ) * q θ θ' *
        genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ θ' =
      (ergmProb s θ' y * π_prior θ') * q θ' θ *
        genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ' θ := by
  have hterm : ∀ u v : Fin p → ℝ, ∀ y' : 𝒴,
      (ergmProb s u y * π_prior u) * q u v *
        (ergmProb s v y' * exchangeAcceptProb s y y' π_prior q u v) =
      min ((ergmProb s u y * π_prior u) * q u v * ergmProb s v y')
        ((ergmProb s v y * π_prior v) * q v u * ergmProb s u y') := fun u v y' ↦ by
    rw [← mul_assoc, exchangeAcceptProb_def, exchangeRatio_def, mul_min_of_nonneg _ _
      (mul_nonneg (mul_nonneg (mul_nonneg (ergmProb_pos s u y).le (hπ u).le) (hq_nn u v))
        (ergmProb_pos s v y').le), mul_one]
    congr 1
    rcases eq_or_lt_of_le (hq_nn u v) with hq0 | hq_pos
    · simp [← hq0, ← hq_symm u v]
    · have hπu := (hπ u).ne'
      have hZu := ergmPartition_ne_zero s u; have hZv := ergmPartition_ne_zero s v
      have hexp_id :
          Real.exp (dotProduct (u - v) (s y' - s y)) *
            Real.exp (dotProduct u (s y)) * Real.exp (dotProduct v (s y')) =
          Real.exp (dotProduct v (s y)) * Real.exp (dotProduct u (s y')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
      rw [ergmProb_def, ergmProb_def, ergmProb_def, ergmProb_def]
      calc (Real.exp (dotProduct u (s y)) / ergmPartition s u * π_prior u) *
            q u v * (Real.exp (dotProduct v (s y')) / ergmPartition s v) *
            (Real.exp (dotProduct (u - v) (s y' - s y)) *
              (π_prior v / π_prior u) * (q v u / q u v))
        _ = (Real.exp (dotProduct (u - v) (s y' - s y)) *
              Real.exp (dotProduct u (s y)) * Real.exp (dotProduct v (s y'))) *
              π_prior v * q v u / (ergmPartition s u * ergmPartition s v) := by
            field_simp [hZu, hZv, hπu, hq_pos.ne']
        _ = (Real.exp (dotProduct v (s y)) / ergmPartition s v * π_prior v) *
              q v u * (Real.exp (dotProduct u (s y')) / ergmPartition s u) := by
            rw [hexp_id]; field_simp [hZu, hZv]
  simp_rw [genAuxExpectedAcceptProb_def, Finset.mul_sum, hterm]
  exact Finset.sum_congr rfl fun y' _ ↦ min_comm _ _

/-- Detailed balance of `genIdealExchangeKernel` with respect to
`volume.withDensity (fun θ ↦ ENNReal.ofReal (ergmProb s θ y * π_prior θ))`. -/
theorem isReversible_genIdealExchangeKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ_meas : Measurable π_prior)
    (hπ_pos : ∀ θ, 0 < π_prior θ) {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) :
    (genIdealExchangeKernel s y π_prior q).IsReversible
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (ergmProb s θ y * π_prior θ))) := by
  let qE : (Fin p → ℝ) → (Fin p → ℝ) → ℝ≥0∞ := fun θ θ' ↦ ENNReal.ofReal (q θ θ')
  let αE : (Fin p → ℝ) → (Fin p → ℝ) → ℝ≥0∞ := fun θ θ' ↦
    ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ θ')
  let wE : (Fin p → ℝ) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (ergmProb s θ y * π_prior θ)
  have hqE : Measurable (Function.uncurry qE) := ENNReal.measurable_ofReal.comp hq_meas
  have hαE : Measurable (Function.uncurry αE) := ENNReal.measurable_ofReal.comp
    (measurable_genAuxExpectedAcceptProb s y hπ_meas hq_meas fun y' ↦
      (continuous_ergmProb s y').measurable)
  have hwE : Measurable wE := ENNReal.measurable_ofReal.comp
    ((continuous_ergmProb s y).measurable.mul hπ_meas)
  have : IsSFiniteKernel (proposalDensityKernel volume qE) :=
    isSFiniteKernel_proposalDensityKernel volume (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [genIdealExchangeKernel_def, genExchangeMCMCKernel_def, exchangeMCMCProposalKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hαE fun A B hA hB ↦ ?_
  have h_inner : ∀ (S : Set (Fin p → ℝ)) (hS : MeasurableSet S) (θ : Fin p → ℝ),
      (∫⁻ θ' in S, αE θ θ' ∂(proposalDensityKernel volume qE θ)) =
        ∫⁻ θ' in S, qE θ θ' * αE θ θ' ∂volume := fun S hS θ ↦ by
    rw [proposalDensityKernel_apply volume hqE θ,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hqE.of_uncurry_left
        hαE.of_uncurry_left hS]; rfl
  have hm_int : ∀ (S : Set (Fin p → ℝ)),
      Measurable (fun θ ↦ ∫⁻ θ' in S, qE θ θ' * αE θ θ' ∂volume) :=
    fun S ↦ (hqE.mul hαE).lintegral_prod_right' (ν := volume.restrict S)
  have hpull : ∀ (S T : Set (Fin p → ℝ)),
      (∫⁻ θ in S, wE θ * ∫⁻ θ' in T, qE θ θ' * αE θ θ' ∂volume ∂volume) =
        ∫⁻ θ in S, ∫⁻ θ' in T, wE θ * qE θ θ' * αE θ θ' ∂volume ∂volume := fun S T ↦
    lintegral_congr fun θ ↦ by
      rw [← lintegral_const_mul (wE θ) (f := fun θ' ↦ qE θ θ' * αE θ θ')
        (hqE.of_uncurry_left.mul hαE.of_uncurry_left)]
      exact lintegral_congr fun θ' ↦ (mul_assoc _ _ _).symm
  rw [lintegral_congr fun θ ↦ h_inner B hB θ, lintegral_congr fun θ ↦ h_inner A hA θ,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hwE (hm_int B) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hwE (hm_int A) hB]
  simp only [Pi.mul_apply]; rw [hpull A B, hpull B A]
  rw [show (∫⁻ θ in A, ∫⁻ θ' in B, wE θ * qE θ θ' * αE θ θ' ∂volume ∂volume) =
      ∫⁻ θ in A, ∫⁻ θ' in B, wE θ' * qE θ' θ * αE θ' θ ∂volume ∂volume from
    lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦ by
      have hw_nn := mul_nonneg (ergmProb_pos s θ y).le (hπ_pos θ).le
      have hw'_nn := mul_nonneg (ergmProb_pos s θ' y).le (hπ_pos θ').le
      dsimp only [wE, qE, αE]
      rw [← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (mul_nonneg hw_nn (hq_nn θ θ')),
        ← ENNReal.ofReal_mul hw'_nn, ← ENNReal.ofReal_mul (mul_nonneg hw'_nn (hq_nn θ' θ)),
        gen_exchange_flux_symm s y hπ_pos hq_nn hq_symm θ θ']]
  exact lintegral_lintegral_swap
    ((((hwE.comp measurable_snd).mul (hqE.comp measurable_swap)).mul
      (hαE.comp measurable_swap)).aemeasurable)

/-- Stationarity of `condThetaPosteriorKernel s y lam2 t` under
`genIdealExchangeKernel s y (condGaussPrior lam2 t) q`. -/
theorem invariant_condExchangeKernel_condThetaPosterior {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (t : Fin p → ℝ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1) (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) :
    (genIdealExchangeKernel s y (condGaussPrior lam2 t) q).Invariant
      (condThetaPosteriorKernel s y lam2 t) := by
  have hπ_meas := (continuous_condGaussPrior lam2 t).measurable
  have hπ_pos := condGaussPrior_pos hlam2 t
  have : IsMarkovKernel (genIdealExchangeKernel s y (condGaussPrior lam2 t) q) :=
    isMarkovKernel_genExchangeMCMCKernel s y hπ_meas hq_meas hq_nn hq_int hq_one
      (fun y' ↦ (continuous_ergmProb s y').measurable)
      (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ')
  have hrev := isReversible_genIdealExchangeKernel s y hπ_meas hπ_pos hq_meas hq_nn hq_symm
  have hZ := condThetaNorm_pos s y hlam2 t
  have heq : condThetaPosteriorKernel s y lam2 t =
      ENNReal.ofReal (condThetaNorm s y lam2 t)⁻¹ •
        volume.withDensity (fun θ ↦ ENNReal.ofReal (ergmProb s θ y * condGaussPrior lam2 t θ)) := by
    have hm : Measurable (fun θ : Fin p → ℝ ↦
        ENNReal.ofReal (ergmProb s θ y * condGaussPrior lam2 t θ)) :=
      ENNReal.measurable_ofReal.comp ((continuous_ergmProb s y).measurable.mul hπ_meas)
    rw [← withDensity_smul _ hm]
    have hcond_meas : Measurable (Function.uncurry fun t' θ' : Fin p → ℝ ↦ ENNReal.ofReal
        ((ergmProb s θ' y * condGaussPrior lam2 t' θ') / condThetaNorm s y lam2 t')) :=
      ENNReal.measurable_ofReal.comp (Measurable.div
        (((continuous_ergmProb s y).measurable.comp measurable_snd).mul
          (measurable_condGaussPrior lam2))
        ((measurable_condThetaNorm s y lam2).comp measurable_fst))
    rw [condThetaPosteriorKernel_def, proposalDensityKernel_apply volume hcond_meas t]
    refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), div_eq_inv_mul]
  rw [heq]
  exact (isReversible_smul_measure hrev _).invariant

/-- One-step total-variation perturbation bound for `genExchangeMCMCKernel` under an approximate
auxiliary ERGM sampler `μ_L`. -/
theorem tvDist_genExchangeMCMCKernel_le {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ_meas : Measurable π_prior)
    (hπ_pos : ∀ θ, 0 < π_prior θ) {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_int : ∀ θ, Integrable (q θ)) (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : Fin p → ℝ,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ' y'), hμ_sum θ',
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ') ≤ ε_L)
    (θ : Fin p → ℝ) :
    tvDist (genExchangeMCMCKernel s y π_prior q μ_L θ)
      (genIdealExchangeKernel s y π_prior q θ) ≤ ε_L := by
  have : IsMarkovKernel (exchangeMCMCProposalKernel q) :=
    isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
  have hα₁_meas : Measurable (Function.uncurry fun θ θ' ↦
      ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q μ_L θ θ')) :=
    ENNReal.measurable_ofReal.comp (measurable_genAuxExpectedAcceptProb s y hπ_meas hq_meas hμ_meas)
  have hα₂_meas : Measurable (Function.uncurry fun θ θ' ↦
      ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ θ')) :=
    ENNReal.measurable_ofReal.comp (measurable_genAuxExpectedAcceptProb s y hπ_meas hq_meas
      fun y' ↦ (continuous_ergmProb s y').measurable)
  have hle₁ : ∀ θ θ', ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q μ_L θ θ') ≤ 1 :=
    fun θ θ' ↦ ENNReal.ofReal_le_one.mpr
      (genAuxExpectedAcceptProb_le_one s y π_prior q hμ_nn hμ_sum θ θ')
  have hle₂ : ∀ θ θ',
      ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ θ') ≤ 1 :=
    fun θ θ' ↦ ENNReal.ofReal_le_one.mpr (genAuxExpectedAcceptProb_le_one s y π_prior q
      (fun u v ↦ (ergmProb_pos s u v).le) (fun u ↦ sum_ergmProb s u) θ θ')
  have hdiff : ∀ θ θ',
      |(ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q μ_L θ θ')).toReal -
        (ENNReal.ofReal (genAuxExpectedAcceptProb s y π_prior q
          (fun u v ↦ ergmProb s u v) θ θ')).toReal| ≤ ε_L / 2 := fun θ θ' ↦ by
    rw [ENNReal.toReal_ofReal (genAuxExpectedAcceptProb_nonneg s y hπ_pos hq_nn hμ_nn θ θ'),
      ENNReal.toReal_ofReal (genAuxExpectedAcceptProb_nonneg s y hπ_pos hq_nn
        (fun u v ↦ (ergmProb_pos s u v).le) θ θ')]
    have hbound := abs_sum_mul_sub_le_half_tvDist (hμ_nn θ') (hμ_sum θ')
      (fun y' ↦ (ergmProb_pos s θ' y').le) (sum_ergmProb s θ')
      (fun y' ↦ exchangeAcceptProb_nonneg s y y' (hπ_pos θ).le (hπ_pos θ').le
        (hq_nn θ θ') (hq_nn θ' θ))
      (fun y' ↦ exchangeAcceptProb_le_one s y y' π_prior q θ θ')
    have hergm_eq : (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (ergmProb s θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ (ergmProb_pos s θ' y').le),
          sum_ergmProb s θ', ENNReal.ofReal_one])).toMeasure = ergmMeasure s θ' := rfl
    rw [hergm_eq] at hbound; exact hbound.trans (by linarith [htv_aux θ'])
  rw [genIdealExchangeKernel_def, genExchangeMCMCKernel_def, genExchangeMCMCKernel_def]
  exact (tvDist_acceptRejectKernel_le (exchangeMCMCProposalKernel q) hα₁_meas hα₂_meas
    hle₁ hle₂ (by positivity) hdiff θ).trans_eq (by ring)

/-! ### 2. Concrete Algorithm 1 Population Exchange–Gibbs Kernel, Theorem 3, and Proposition 2 -/

private lemma measurable_acceptRejectKernel_proposalDensity {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Θ} [SFinite μ]
    {q : Ω → Θ → Θ → ℝ≥0∞} (hq : Measurable fun p : (Ω × Θ) × Θ ↦ q p.1.1 p.1.2 p.2)
    (hq_fin : ∀ ω θ θ', q ω θ θ' ≠ ∞)
    {α : Ω → Θ → Θ → ℝ≥0∞} (hα : Measurable fun p : (Ω × Θ) × Θ ↦ α p.1.1 p.1.2 p.2) :
    Measurable fun p : Ω × Θ ↦
      acceptRejectKernel (proposalDensityKernel μ (q p.1)) (α p.1) p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have h1 : Measurable fun p : Ω × Θ ↦ ∫⁻ θ' in S, q p.1 p.2 θ' * α p.1 p.2 θ' ∂μ :=
    (hq.mul hα).lintegral_prod_right' (ν := μ.restrict S)
  have h2 : Measurable fun p : Ω × Θ ↦
      S.indicator (1 : Θ → ℝ≥0∞) p.2 * ∫⁻ θ', q p.1 p.2 θ' * (1 - α p.1 p.2 θ') ∂μ :=
    ((measurable_const.indicator hS).comp measurable_snd).mul
      ((hq.mul (measurable_const.sub hα)).lintegral_prod_right' (ν := μ))
  have heq : (fun p : Ω × Θ ↦
        acceptRejectKernel (proposalDensityKernel μ (q p.1)) (α p.1) p.2 S) =
      fun p : Ω × Θ ↦ (∫⁻ θ' in S, q p.1 p.2 θ' * α p.1 p.2 θ' ∂μ) +
        S.indicator (1 : Θ → ℝ≥0∞) p.2 * ∫⁻ θ', q p.1 p.2 θ' * (1 - α p.1 p.2 θ') ∂μ := by
    ext p
    have hq_p : Measurable (Function.uncurry (q p.1)) :=
      hq.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hα_p : Measurable (Function.uncurry (α p.1)) :=
      hα.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have : IsSFiniteKernel (proposalDensityKernel μ (q p.1)) :=
      isSFiniteKernel_proposalDensityKernel μ (hq_fin p.1)
    rw [acceptRejectKernel_apply' _ hα_p p.2 hS,
      proposalDensityKernel_apply μ hq_p p.2,
      setLIntegral_withDensity_eq_setLIntegral_mul μ (hq_p.of_uncurry_left (x := p.2))
        (hα_p.of_uncurry_left (x := p.2)) hS]
    have hl := lintegral_withDensity_eq_lintegral_mul μ (hq_p.of_uncurry_left (x := p.2))
      ((measurable_const (a := (1 : ℝ≥0∞))).sub (hα_p.of_uncurry_left (x := p.2)))
    simp only [Pi.mul_apply, Pi.sub_apply] at hl ⊢
    rw [hl]
  rw [heq]; exact h1.add h2

private lemma measurable_genExchangeMCMCKernel_param {Ω 𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    [MeasurableSpace Ω] (s : 𝒴 → Fin p → ℝ) (y : 𝒴)
    (π_fn : Ω → (Fin p → ℝ) → ℝ) (hπ : Measurable (Function.uncurry π_fn))
    (q_fn : Ω → (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    (hq_real : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.1.2 r.2)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y')) :
    Measurable fun r : Ω × (Fin p → ℝ) ↦
      genExchangeMCMCKernel s y (π_fn r.1) (q_fn r.1) μ_aux r.2 := by
  have hq : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      ENNReal.ofReal (q_fn r.1.1 r.1.2 r.2) :=
    ENNReal.measurable_ofReal.comp hq_real
  have hα : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      ENNReal.ofReal
        (genAuxExpectedAcceptProb s y (π_fn r.1.1) (q_fn r.1.1) μ_aux r.1.2 r.2) :=
    ENNReal.measurable_ofReal.comp
      (measurable_genAuxExpectedAcceptProb_param s y hπ hq_real hμ)
  simp_rw [genExchangeMCMCKernel_def, exchangeMCMCProposalKernel_def]
  exact measurable_acceptRejectKernel_proposalDensity
    (q := fun ω θ θ' ↦ ENNReal.ofReal (q_fn ω θ θ')) hq
    (fun _ _ _ ↦ ENNReal.ofReal_ne_top)
    (α := fun ω θ θ' ↦ ENNReal.ofReal
      (genAuxExpectedAcceptProb s y (π_fn ω) (q_fn ω) μ_aux θ θ'))
    hα

/-- Stage-1 conditional exchange kernel for chain `h` given population state `z` and latent
scales `t_h` (Algorithm 1 lines 6–9). -/
def popStageOneCondKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) (φ : (Fin p → ℝ) → ℝ)
    (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) (h : Fin H)
    (z : Fin H → ChainState p) (t_h : Fin p → ℝ) : Kernel (Fin p → ℝ) (Fin p → ℝ) :=
  genExchangeMCMCKernel s y (condGaussPrior lam2 t_h)
    (popDEProposalDensity γ φ (fun i ↦ (z i).1) h) μ_aux

theorem popStageOneCondKernel_def {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) (φ : (Fin p → ℝ) → ℝ)
    (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) (h : Fin H)
    (z : Fin H → ChainState p) (t_h : Fin p → ℝ) :
    popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h =
      genExchangeMCMCKernel s y (condGaussPrior lam2 t_h)
        (popDEProposalDensity γ φ (fun i ↦ (z i).1) h) μ_aux := rfl

private lemma measurable_popDEProposalDensity_uncurry {H p : ℕ} (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) :
    Measurable (Function.uncurry (popDEProposalDensity γ φ θpop h)) := by
  change Measurable fun r : (Fin p → ℝ) × (Fin p → ℝ) ↦ popDEProposalDensity γ φ θpop h r.1 r.2
  simp_rw [popDEProposalDensity_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
    hφ.comp ((measurable_snd.sub measurable_fst).sub measurable_const))

private lemma integrable_popDEProposalDensity {H p : ℕ} (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_int : Integrable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H)
    (θ : Fin p → ℝ) : Integrable (popDEProposalDensity γ φ θpop h θ) := by
  change Integrable fun θ' : Fin p → ℝ ↦ popDEProposalDensity γ φ θpop h θ θ'
  simp_rw [popDEProposalDensity_def]
  exact (MeasureTheory.integrable_finsetSum _ fun q _ ↦
    (hφ_int.comp_sub_right (γ • (θpop q.1 - θpop q.2))).comp_sub_right θ).const_mul _

private lemma measurable_popDEProposalDensity_param {p H : ℕ} (γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ : Measurable φ) (h : Fin H) :
    Measurable fun r : ((Fin H → ChainState p) × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      popDEProposalDensity γ φ (fun i ↦ (r.1.1 i).1) h r.1.2 r.2 := by
  simp_rw [popDEProposalDensity_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun q _ ↦ hφ.comp ?_)
  have h1 : Measurable fun r : ((Fin H → ChainState p) × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      (r.1.1 q.1).1 := by fun_prop
  have h2 : Measurable fun r : ((Fin H → ChainState p) × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      (r.1.1 q.2).1 := by fun_prop
  exact (measurable_snd.sub (measurable_snd.comp measurable_fst)).sub ((h1.sub h2).const_smul γ)

private lemma measurable_popStageOneCondKernel_joint {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ : Measurable φ)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (h : Fin H) :
    Measurable fun r : ((Fin H → ChainState p) × (Fin p → ℝ)) × (Fin p → ℝ) ↦
      popStageOneCondKernel s y lam2 γ φ μ_aux h r.1.1 r.1.2 r.2 := by
  let Ω := (Fin H → ChainState p) × (Fin p → ℝ)
  let π_fn : Ω → (Fin p → ℝ) → ℝ := fun ω ↦ condGaussPrior lam2 ω.2
  let q_fn : Ω → (Fin p → ℝ) → (Fin p → ℝ) → ℝ :=
    fun ω θ θ' ↦ popDEProposalDensity γ φ (fun i ↦ (ω.1 i).1) h θ θ'
  have hq_real : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.1.2 r.2 :=
    (measurable_popDEProposalDensity_param γ hφ h).comp
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hπ_real : Measurable (Function.uncurry π_fn) :=
    (measurable_condGaussPrior lam2).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  change Measurable fun r : Ω × (Fin p → ℝ) ↦
    genExchangeMCMCKernel s y (π_fn r.1) (q_fn r.1) μ_aux r.2
  exact measurable_genExchangeMCMCKernel_param s y π_fn hπ_real q_fn hq_real hμ

theorem measurable_popStageOneCondKernel_uncurry {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ : Measurable φ)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (h : Fin H) (z : Fin H → ChainState p) :
    Measurable (Function.uncurry fun t_h θ_h ↦
      popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h θ_h) := by
  let Ω := Fin p → ℝ
  let π_fn : Ω → (Fin p → ℝ) → ℝ := fun t_h ↦ condGaussPrior lam2 t_h
  let q_fn : Ω → (Fin p → ℝ) → (Fin p → ℝ) → ℝ :=
    fun _ ↦ popDEProposalDensity γ φ (fun i ↦ (z i).1) h
  have hq_unc : Measurable (Function.uncurry (popDEProposalDensity γ φ (fun i ↦ (z i).1) h)) :=
    measurable_popDEProposalDensity_uncurry γ hφ (fun i ↦ (z i).1) h
  have hq_real : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.1.2 r.2 :=
    hq_unc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  change Measurable fun r : Ω × (Fin p → ℝ) ↦
    genExchangeMCMCKernel s y (π_fn r.1) (q_fn r.1) μ_aux r.2
  exact measurable_genExchangeMCMCKernel_param s y π_fn (measurable_condGaussPrior lam2)
    q_fn hq_real hμ

theorem isMarkovKernel_popStageOneCondKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (h : Fin H) (z : Fin H → ChainState p) (t_h : Fin p → ℝ) :
    IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h) := by
  let θpop : Fin H → Fin p → ℝ := fun i ↦ (z i).1
  rw [popStageOneCondKernel_def]
  exact isMarkovKernel_genExchangeMCMCKernel s y (continuous_condGaussPrior lam2 t_h).measurable
    (measurable_popDEProposalDensity_uncurry γ hφ_meas θpop h)
    (popDEProposalDensity_nonneg γ hφ_nn θpop h)
    (integrable_popDEProposalDensity γ hφ_int θpop h)
    (integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one θpop h)
    hμ_meas hμ_nn hμ_sum

theorem measurable_uncurry_condLatentKernel {p : ℕ} (lam1 lam2 : ℝ) :
    Measurable (Function.uncurry fun θ (t : Fin p → ℝ) ↦
      Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ) t) := by
  simp only [Function.uncurry_def, Kernel.const_apply]
  exact (condLatentKernel lam1 lam2).measurable.comp measurable_fst

theorem isMarkovKernel_const_condLatentKernel {p : ℕ} {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (θ : Fin p → ℝ) :
    IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
  have : IsMarkovKernel (condLatentKernel (p := p) lam1 lam2) :=
    isMarkovKernel_condLatentKernel hlam1 hlam2
  ⟨fun _ ↦ by rw [Kernel.const_apply]; infer_instance⟩

/-- Single-chain Algorithm 1 conditional slice kernel updating $(\theta_h, t_h)$ given population
state `z` (Algorithm 1 lines 6–13). -/
def popChainSliceKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (h : Fin H) (z : Fin H → ChainState p) : Kernel (ChainState p) (ChainState p) :=
  have : ∀ t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h) :=
    isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z
  have : ∀ θ, IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  singleChainGibbsKernel
    (popStageOneCondKernel s y lam2 γ φ μ_aux h z)
    (measurable_popStageOneCondKernel_uncurry s y lam2 γ hφ_meas hμ_meas h z)
    (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
    (measurable_uncurry_condLatentKernel lam1 lam2)

theorem popChainSliceKernel_def {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (h : Fin H) (z : Fin H → ChainState p) :
    popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z =
      @singleChainGibbsKernel (Fin p → ℝ) (Fin p → ℝ) _ _
        (popStageOneCondKernel s y lam2 γ φ μ_aux h z)
        (isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum h z)
        (measurable_popStageOneCondKernel_uncurry s y lam2 γ hφ_meas hμ_meas h z)
        (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
        (isMarkovKernel_const_condLatentKernel hlam1 hlam2)
        (measurable_uncurry_condLatentKernel lam1 lam2) := rfl

/-- Ideal single-chain Algorithm 1 conditional slice kernel using exact auxiliary ERGM draws. -/
def idealPopChainSliceKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (h : Fin H) (z : Fin H → ChainState p) : Kernel (ChainState p) (ChainState p) :=
  popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') h z

theorem idealPopChainSliceKernel_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (h : Fin H) (z : Fin H → ChainState p) :
    idealPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one h z =
      popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        (fun y' ↦ (continuous_ergmProb s y').measurable)
        (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') h z := rfl

theorem isMarkovKernel_popChainSliceKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (h : Fin H) (z : Fin H → ChainState p) :
    IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z) := by
  have : ∀ t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h) :=
    isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z
  have : ∀ θ, IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  rw [popChainSliceKernel_def]
  exact isMarkovKernel_singleChainGibbsKernel _ _ _ _

/-- Projecting `popChainSliceKernel` onto the parameter coordinate $\theta_h$ yields the
Stage-1 conditional exchange kernel `popStageOneCondKernel` (Stage 2 leaves $\theta_h$ fixed). -/
theorem popChainSliceKernel_map_fst {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (h : Fin H) (z : Fin H → ChainState p) :
    (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z (z h)).map Prod.fst =
      popStageOneCondKernel s y lam2 γ φ μ_aux h z (z h).2 (z h).1 := by
  have : ∀ t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h) :=
    isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z
  have : ∀ θ, IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  have : IsMarkovKernel (condLatentKernel (p := p) lam1 lam2) :=
    isMarkovKernel_condLatentKernel hlam1 hlam2
  let K1 := stageOneThetaKernel (popStageOneCondKernel s y lam2 γ φ μ_aux h z)
    (measurable_popStageOneCondKernel_uncurry s y lam2 γ hφ_meas hμ_meas h z)
  let K2 := stageTwoLatentKernel
    (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
    (measurable_uncurry_condLatentKernel lam1 lam2)
  have : IsMarkovKernel K2 := isMarkovKernel_stageTwoLatentKernel _ _
  have hK2 : ∀ q : ChainState p, (K2 q).map Prod.fst = Measure.dirac q.1 := fun q ↦ by
    dsimp only [K2]
    rw [stageTwoLatentKernel_apply, Kernel.const_apply,
      Measure.map_map measurable_fst measurable_prodMk_left]
    change Measure.map (fun _ : Fin p → ℝ ↦ q.1) (condLatentKernel lam1 lam2 q.1) = _
    rw [Measure.map_const, measure_univ, one_smul]
  rw [popChainSliceKernel_def, singleChainGibbsKernel_def, Kernel.comp_apply]
  change (K2 ∘ₘ (K1 (z h))).map Prod.fst = _
  rw [Measure.map_bind K2.aemeasurable measurable_fst.aemeasurable]
  simp_rw [hK2]
  have hbind_fst : (K1 (z h)).bind (fun q : ChainState p ↦ Measure.dirac q.1) =
      (K1 (z h)).map Prod.fst := by
    ext S hS
    change ((Measure.dirac ∘ Prod.fst) ∘ₘ K1 (z h)) S = (Measure.map Prod.fst (K1 (z h))) S
    rw [Measure.bind_apply hS (Measure.measurable_dirac.comp measurable_fst).aemeasurable,
      Measure.map_apply measurable_fst hS, ← one_mul ((K1 (z h)) (Prod.fst ⁻¹' S)),
      ← lintegral_indicator_const (measurable_fst hS) 1]
    refine lintegral_congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [Measure.dirac_apply' _ hS]
    by_cases hq : q.1 ∈ S <;> simp [hq]
  rw [hbind_fst]
  dsimp only [K1]
  rw [stageOneThetaKernel_apply, Measure.map_map measurable_fst measurable_prodMk_right,
    show Prod.fst ∘ (fun θ' : Fin p → ℝ ↦ (θ', (z h).2)) = id from rfl, Measure.map_id]

theorem measurable_popChainSliceKernel_diag {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (h : Fin H) :
    Measurable fun z : Fin H → ChainState p ↦
      popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h z (z h) := by
  have hmk : ∀ z t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_aux h z t_h) :=
    fun z ↦ isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum h z
  have : ∀ θ, IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  have hM_meas : Measurable fun z : Fin H → ChainState p ↦
      popStageOneCondKernel s y lam2 γ φ μ_aux h z (z h).2 (z h).1 := by
    have hjoint := measurable_popStageOneCondKernel_joint s y lam2 γ hφ_meas hμ_meas h
    have harg : Measurable fun z : Fin H → ChainState p ↦ ((z, (z h).2), (z h).1) :=
      ((measurable_id (α := Fin H → ChainState p)).prodMk
        (measurable_snd.comp (measurable_pi_apply h))).prodMk
        (measurable_fst.comp (measurable_pi_apply h))
    have hcomp := hjoint.comp harg
    dsimp only [Function.comp_def] at hcomp
    exact hcomp
  let M : Kernel (Fin H → ChainState p) (Fin p → ℝ) := ⟨_, hM_meas⟩
  have : IsMarkovKernel M := ⟨fun z ↦ (hmk z (z h).2).isProbabilityMeasure (z h).1⟩
  have h1_diag : Measurable fun z : Fin H → ChainState p ↦
      (popStageOneCondKernel s y lam2 γ φ μ_aux h z (z h).2 (z h).1).map
        (fun θ' ↦ (θ', (z h).2)) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have hpre : ∀ z : Fin H → ChainState p,
        ((popStageOneCondKernel s y lam2 γ φ μ_aux h z (z h).2 (z h).1).map
          (fun θ' ↦ (θ', (z h).2))) S =
        ∫⁻ θ' : Fin p → ℝ, S.indicator (1 : ChainState p → ℝ≥0∞) (θ', (z h).2)
          ∂(M z) := fun z ↦ by
      rw [Measure.map_apply measurable_prodMk_right hS]
      change (M z) ((fun θ' : Fin p → ℝ ↦ (θ', (z h).2)) ⁻¹' S) = _
      rw [← one_mul ((M z) _), ← lintegral_indicator_const (measurable_prodMk_right hS) 1]
      refine lintegral_congr fun θ' ↦ ?_
      by_cases hθ : (θ', (z h).2) ∈ S <;> simp [hθ]
    simp_rw [hpre]
    have hF : Measurable fun q : (Fin H → ChainState p) × (Fin p → ℝ) ↦
        S.indicator (1 : ChainState p → ℝ≥0∞) (q.2, (q.1 h).2) :=
      (measurable_const.indicator hS).comp
        (measurable_snd.prodMk (measurable_snd.comp ((measurable_pi_apply h).comp measurable_fst)))
    exact hF.lintegral_kernel_prod_right' (κ := M)
  let K2 : Kernel (ChainState p) (ChainState p) :=
    stageTwoLatentKernel (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel lam1 lam2 θ))
      (measurable_uncurry_condLatentKernel lam1 lam2)
  let M1 : Kernel (Fin H → ChainState p) (ChainState p) :=
    ⟨fun z ↦ (popStageOneCondKernel s y lam2 γ φ μ_aux h z (z h).2 (z h).1).map
      (fun θ' ↦ (θ', (z h).2)), h1_diag⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq : (fun z : Fin H → ChainState p ↦
        popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum h z (z h) S) =
      fun z : Fin H → ChainState p ↦ ∫⁻ q : ChainState p, K2 q S ∂(M1 z) := by
    ext z
    rw [popChainSliceKernel_def, singleChainGibbsKernel_def,
      Kernel.comp_apply' _ _ _ hS]
    simp_rw [stageOneThetaKernel_apply]
    rfl
  rw [heq]; exact (K2.measurable_coe hS).lintegral_kernel (κ := M1)

/-- Concrete Algorithm 1 $H$-chain population exchange–Gibbs
transition kernel on `Fin H → ChainState p` with approximate auxiliary law `μ_aux`. -/
def popExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    Kernel (Fin H → ChainState p) (Fin H → ChainState p) :=
  have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one hμ_meas hμ_nn hμ_sum h z) :=
    isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum
  sequentialPopKernel
    (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμ_meas hμ_nn hμ_sum)
    (measurable_popChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum)
    (List.finRange H)

theorem popExchangeGibbsKernel_def {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum =
      @sequentialPopKernel H (ChainState p) _
        (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμ_meas hμ_nn hμ_sum)
        (isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum)
        (measurable_popChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum)
        (List.finRange H) := rfl

/-- Concrete ideal Algorithm 1 $H$-chain population exchange–Gibbs transition kernel using exact
auxiliary draws `ergmProb s θ'`. -/
def idealPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) :
    Kernel (Fin H → ChainState p) (Fin H → ChainState p) :=
  popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ')

theorem idealPopExchangeGibbsKernel_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) :
    idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one =
      popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        (fun y' ↦ (continuous_ergmProb s y').measurable)
        (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') := rfl

instance isMarkovKernel_popExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    IsMarkovKernel (popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum) := by
  have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one hμ_meas hμ_nn hμ_sum h z) :=
    isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum
  rw [popExchangeGibbsKernel_def]
  exact isMarkovKernel_sequentialPopKernel _ _ (List.finRange H)

instance isMarkovKernel_idealPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ u, 0 ≤ φ u) (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) :
    IsMarkovKernel (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one) :=
  isMarkovKernel_popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ')

/-- **Theorem 3**: for $\lambda_1, \lambda_2 > 0$,
$H \ge 3$ parallel chains, uniform admissible-pair differential-evolution proposals, symmetric
innovation density $\varphi(-u) = \varphi(u)$, and exact auxiliary draws
$\pi(\cdot \mid \theta'_h)$, the sequential population exchange–Gibbs transition kernel
`idealPopExchangeGibbsKernel` leaves the $H$-fold product augmented posterior
$\Pi_H(d\theta_{1:H}, dt_{1:H}) = \prod_{h=1}^H \pi(\theta_h, t_h \mid y, \lambda_1, \lambda_2)$
invariant. -/
theorem theorem_ideal_population_invariance {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (hφ_symm : ∀ u : Fin p → ℝ, φ (-u) = φ u) :
    (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one).Invariant
      (Measure.pi fun _ : Fin H ↦ ergmAugPosteriorMeasure s y lam1 lam2) := by
  let hμ_meas : ∀ y' : 𝒴, Measurable (fun θ' : Fin p → ℝ ↦ ergmProb s θ' y') :=
    fun y' ↦ (continuous_ergmProb s y').measurable
  let hμ_nn : ∀ θ' y', 0 ≤ ergmProb s θ' y' := fun θ' y' ↦ (ergmProb_pos s θ' y').le
  let hμ_sum : ∀ θ', ∑ y' : 𝒴, ergmProb s θ' y' = 1 := fun θ' ↦ sum_ergmProb s θ'
  have : IsProbabilityMeasure (ergmAugPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmAugPosteriorMeasure s y hlam1 hlam2
  have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one hμ_meas hμ_nn hμ_sum h z) :=
    isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum
  have hindep : ∀ (h : Fin H) (z : Fin H → ChainState p) (x : ChainState p),
      popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h (Function.update z h x) =
      popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h z := fun h z x ↦ by
    have hprop_eq : ∀ θh θh',
        popDEProposalDensity γ φ (fun i ↦ ((Function.update z h x) i).1) h θh θh' =
          popDEProposalDensity γ φ (fun i ↦ (z i).1) h θh θh' := fun θh θh' ↦ by
      rw [popDEProposalDensity_def, popDEProposalDensity_def]; congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [mem_admissiblePairs] at hq
      rw [Function.update_of_ne hq.2.1, Function.update_of_ne hq.2.2]
    have hcond_eq : popStageOneCondKernel s y lam2 γ φ (fun θ' y' ↦ ergmProb s θ' y') h
        (Function.update z h x) =
        popStageOneCondKernel s y lam2 γ φ (fun θ' y' ↦ ergmProb s θ' y') h z := by
      ext t_h θ_h S hS
      have hfn : popDEProposalDensity γ φ (fun i ↦ ((Function.update z h x) i).1) h =
          popDEProposalDensity γ φ (fun i ↦ (z i).1) h := funext fun u ↦ funext fun v ↦ hprop_eq u v
      simp only [popStageOneCondKernel_def, hfn]
    simp_rw [popChainSliceKernel_def, hcond_eq]
  have hinv_slice : ∀ (h : Fin H) (z : Fin H → ChainState p),
      (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h z).Invariant (ergmAugPosteriorMeasure s y lam1 lam2) := fun h z ↦ by
    let θpop : Fin H → Fin p → ℝ := fun i ↦ (z i).1
    have hq_meas := measurable_popDEProposalDensity_uncurry γ hφ_meas θpop h
    have hq_int := integrable_popDEProposalDensity γ hφ_int θpop h
    have : ∀ t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ
        (fun θ' y' ↦ ergmProb s θ' y') h z t_h) :=
      isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h z
    have : ∀ θ,
        IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
      isMarkovKernel_const_condLatentKernel hlam1 hlam2
    have : IsMarkovKernel (condLatentKernel (p := p) lam1 lam2) :=
      isMarkovKernel_condLatentKernel hlam1 hlam2
    have : IsProbabilityMeasure (latentMarginalPosteriorMeasure s y lam1 lam2) :=
      isProbabilityMeasure_latentMarginalPosteriorMeasure s y hlam1 hlam2
    have : IsMarkovKernel (condThetaPosteriorKernel s y lam2) :=
      isMarkovKernel_condThetaPosteriorKernel s y hlam2
    have : IsProbabilityMeasure (ergmPosteriorMeasure s y lam1 lam2) :=
      isProbabilityMeasure_ergmPosteriorMeasure s y hlam1 hlam2
    have h1 : (stageOneThetaKernel
        (popStageOneCondKernel s y lam2 γ φ (fun θ' y' ↦ ergmProb s θ' y') h z)
        (measurable_popStageOneCondKernel_uncurry s y lam2 γ hφ_meas hμ_meas h z)).Invariant
        (ergmAugPosteriorMeasure s y lam1 lam2) := by
      rw [ergmAugPosteriorMeasure_eq_swap_compProd s y hlam1 hlam2]
      refine invariant_stageOneThetaKernel _ fun t_h ↦ ?_
      exact invariant_condExchangeKernel_condThetaPosterior s y hlam2 t_h hq_meas
        (popDEProposalDensity_nonneg γ hφ_nn θpop h) hq_int
        (integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one θpop h)
        (popDEProposalDensity_symm γ hφ_symm θpop h)
    have h2 : (stageTwoLatentKernel
        (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
        (measurable_uncurry_condLatentKernel lam1 lam2)).Invariant
        (ergmAugPosteriorMeasure s y lam1 lam2) := by
      rw [ergmAugPosteriorMeasure_eq_compProd s y hlam1 hlam2]
      refine invariant_stageTwoLatentKernel _ fun θ ↦ ?_
      dsimp only [Kernel.Invariant]
      ext A hA
      rw [Measure.bind_apply hA (Kernel.const _ _).aemeasurable]
      simp_rw [Kernel.const_apply]
      rw [lintegral_const, measure_univ, mul_one]
    rw [popChainSliceKernel_def]
    exact invariant_singleChainGibbsKernel _ _ h1 h2
  rw [idealPopExchangeGibbsKernel_def, popExchangeGibbsKernel_def]
  exact invariant_sequentialPopKernel_pi _ _ hindep hinv_slice (List.finRange H)

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, sharp $H$-chain one-step perturbation
bound): if the $L$-step auxiliary ERGM MCMC law $\mu_L(\theta')$ approximates
$\pi(\cdot \mid \theta')$ within $\varepsilon_L \ge 0$ in total variation uniformly in $\theta'$,
then the concrete $H$-chain Algorithm 1 population exchange–Gibbs kernel $P_L$ and ideal kernel $P$
satisfy $\mathrm{tvDist}(P_L(z), P(z)) \le H\,\varepsilon_L$ for every population state $z$. -/
theorem prop_auxiliary_perturbation_one_step {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : Fin p → ℝ,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ' y'), hμ_sum θ',
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ') ≤ ε_L)
    (z : Fin H → ChainState p) :
    tvDist
      (popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum z)
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one z) ≤
      (H : ℝ) * ε_L := by
  let hμ_id_meas : ∀ y' : 𝒴, Measurable (fun θ' : Fin p → ℝ ↦ ergmProb s θ' y') :=
    fun y' ↦ (continuous_ergmProb s y').measurable
  let hμ_id_nn : ∀ θ' y', 0 ≤ ergmProb s θ' y' := fun θ' y' ↦ (ergmProb_pos s θ' y').le
  let hμ_id_sum : ∀ θ', ∑ y' : 𝒴, ergmProb s θ' y' = 1 := fun θ' ↦ sum_ergmProb s θ'
  have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one hμ_meas hμ_nn hμ_sum h z) :=
    isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum
  have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one hμ_id_meas hμ_id_nn hμ_id_sum h z) :=
    isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_id_meas hμ_id_nn hμ_id_sum
  have : ∀ θ,
      IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  have hslice_pert : ∀ (h : Fin H) (z : Fin H → ChainState p),
      tvDist
        (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum h z (z h))
        (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_id_meas hμ_id_nn hμ_id_sum h z (z h)) ≤ ε_L := fun h z ↦ by
    let θpop : Fin H → Fin p → ℝ := fun i ↦ (z i).1
    have hq_meas := measurable_popDEProposalDensity_uncurry γ hφ_meas θpop h
    have hq_int := integrable_popDEProposalDensity γ hφ_int θpop h
    let K2 : Kernel (ChainState p) (ChainState p) :=
      stageTwoLatentKernel
        (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
        (measurable_uncurry_condLatentKernel lam1 lam2)
    have : IsMarkovKernel K2 := isMarkovKernel_stageTwoLatentKernel _ _
    have h1_tv : tvDist
        ((popStageOneCondKernel s y lam2 γ φ μ_L h z (z h).2 (z h).1).map
          (fun θ' ↦ (θ', (z h).2)))
        ((popStageOneCondKernel s y lam2 γ φ (fun θ' y' ↦ ergmProb s θ' y') h z (z h).2 (z h).1).map
          (fun θ' ↦ (θ', (z h).2))) ≤ ε_L := by
      have : IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_L h z (z h).2) :=
        isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum h z (z h).2
      have : IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ
          (fun θ' y' ↦ ergmProb s θ' y') h z (z h).2) :=
        isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_id_meas hμ_id_nn hμ_id_sum h z (z h).2
      refine (tvDist_map_le _ _ measurable_prodMk_right).trans ?_
      exact tvDist_genExchangeMCMCKernel_le s y (continuous_condGaussPrior lam2 (z h).2).measurable
        (condGaussPrior_pos hlam2 (z h).2) hq_meas (popDEProposalDensity_nonneg γ hφ_nn θpop h)
        hq_int (integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one θpop h)
        hμ_meas hμ_nn hμ_sum hε htv_aux (z h).1
    have : ∀ t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ μ_L h z t_h) :=
      isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h z
    have : ∀ t_h, IsMarkovKernel (popStageOneCondKernel s y lam2 γ φ
        (fun θ' y' ↦ ergmProb s θ' y') h z t_h) :=
      isMarkovKernel_popStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_id_meas hμ_id_nn hμ_id_sum h z
    rw [popChainSliceKernel_def, popChainSliceKernel_def,
      singleChainGibbsKernel_def, singleChainGibbsKernel_def,
      Kernel.comp_apply, Kernel.comp_apply,
      stageOneThetaKernel_apply, stageOneThetaKernel_apply]
    exact (ProbabilityTheory.tvDist_comp_le K2 (by simp)).trans h1_tv
  rw [idealPopExchangeGibbsKernel_def, popExchangeGibbsKernel_def, popExchangeGibbsKernel_def]
  have hbound := tvDist_sequentialPopKernel_le
    (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum)
    (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_id_meas hμ_id_nn hμ_id_sum)
    (measurable_popChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum)
    (measurable_popChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_id_meas hμ_id_nn hμ_id_sum)
    hε hslice_pert (List.finRange H) z
  rwa [List.length_finRange] at hbound

theorem measurable_condGenExchangeKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y')) :
    Measurable (Function.uncurry fun t_h θ_h ↦
      genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q μ_aux θ_h) := by
  let Ω := Fin p → ℝ
  let π_fn : Ω → (Fin p → ℝ) → ℝ := fun t_h ↦ condGaussPrior lam2 t_h
  let q_fn : Ω → (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun _ ↦ q
  have hq_real : Measurable fun r : (Ω × (Fin p → ℝ)) × (Fin p → ℝ) ↦ q_fn r.1.1 r.1.2 r.2 :=
    hq_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  change Measurable fun r : Ω × (Fin p → ℝ) ↦
    genExchangeMCMCKernel s y (π_fn r.1) (q_fn r.1) μ_aux r.2
  exact measurable_genExchangeMCMCKernel_param s y π_fn (measurable_condGaussPrior lam2)
    q_fn hq_real hμ_meas

/-- Single-chain ($H = 1$) two-stage exchange–Gibbs transition kernel combining a conditional
exchange step on $\theta$ given $t$ with an exact latent-scale update on $t$ given $\theta$. -/
def singleChainExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    Kernel (ChainState p) (ChainState p) :=
  have : ∀ t_h, IsMarkovKernel (genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q μ_aux) :=
    fun t_h ↦ isMarkovKernel_genExchangeMCMCKernel s y
      (continuous_condGaussPrior lam2 t_h).measurable hq_meas hq_nn hq_int hq_one
      hμ_meas hμ_nn hμ_sum
  have : ∀ θ,
      IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  singleChainGibbsKernel
    (fun t_h ↦ genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q μ_aux)
    (measurable_condGenExchangeKernel s y lam2 hq_meas hμ_meas)
    (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
    (measurable_uncurry_condLatentKernel lam1 lam2)

theorem singleChainExchangeGibbsKernel_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    singleChainExchangeGibbsKernel s y hlam1 hlam2 hq_meas hq_nn hq_int hq_one
      hμ_meas hμ_nn hμ_sum =
      @singleChainGibbsKernel (Fin p → ℝ) (Fin p → ℝ) _ _
        (fun t_h ↦ genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q μ_aux)
        (fun t_h ↦ isMarkovKernel_genExchangeMCMCKernel s y
          (continuous_condGaussPrior lam2 t_h).measurable hq_meas hq_nn hq_int hq_one
          hμ_meas hμ_nn hμ_sum)
        (measurable_condGenExchangeKernel s y lam2 hq_meas hμ_meas)
        (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
        (isMarkovKernel_const_condLatentKernel hlam1 hlam2)
        (measurable_uncurry_condLatentKernel lam1 lam2) := rfl

instance isMarkovKernel_singleChainExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) :
    IsMarkovKernel (singleChainExchangeGibbsKernel s y hlam1 hlam2 hq_meas hq_nn hq_int hq_one
      hμ_meas hμ_nn hμ_sum) := by
  have : ∀ t_h, IsMarkovKernel (genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q μ_aux) :=
    fun t_h ↦ isMarkovKernel_genExchangeMCMCKernel s y
      (continuous_condGaussPrior lam2 t_h).measurable hq_meas hq_nn hq_int hq_one
      hμ_meas hμ_nn hμ_sum
  have : ∀ θ,
      IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  rw [singleChainExchangeGibbsKernel_def]
  exact isMarkovKernel_singleChainGibbsKernel _ _ _ _

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, single-chain $H = 1$ case):
for a single chain, the approximate and ideal two-stage exchange–Gibbs kernels satisfy
$\mathrm{tvDist}(P_{1, L}(\theta, t), P_1(\theta, t)) \le \varepsilon_L$. -/
theorem prop_auxiliary_perturbation_one_step_single_chain {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ') (hq_int : ∀ θ, Integrable (q θ))
    (hq_one : ∀ θ, ∫ θ', q θ θ' = 1)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : Fin p → ℝ,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ' y'), hμ_sum θ',
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ') ≤ ε_L)
    (θ t : Fin p → ℝ) :
    tvDist
      (singleChainExchangeGibbsKernel s y hlam1 hlam2 hq_meas hq_nn hq_int hq_one
        hμ_meas hμ_nn hμ_sum (θ, t))
      (singleChainExchangeGibbsKernel s y hlam1 hlam2 hq_meas hq_nn hq_int hq_one
        (fun y' ↦ (continuous_ergmProb s y').measurable)
        (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') (θ, t)) ≤ ε_L := by
  have : ∀ θ,
      IsMarkovKernel (Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ)) :=
    isMarkovKernel_const_condLatentKernel hlam1 hlam2
  let K2 : Kernel (ChainState p) (ChainState p) :=
    stageTwoLatentKernel
      (fun θ ↦ Kernel.const (Fin p → ℝ) (condLatentKernel (p := p) lam1 lam2 θ))
      (measurable_uncurry_condLatentKernel lam1 lam2)
  have : IsMarkovKernel K2 := isMarkovKernel_stageTwoLatentKernel _ _
  have : ∀ t_h, IsMarkovKernel (genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q μ_L) :=
    fun t_h ↦ isMarkovKernel_genExchangeMCMCKernel s y
      (continuous_condGaussPrior lam2 t_h).measurable hq_meas hq_nn hq_int hq_one
      hμ_meas hμ_nn hμ_sum
  have : ∀ t_h, IsMarkovKernel (genExchangeMCMCKernel s y (condGaussPrior lam2 t_h) q
      (fun θ' y' ↦ ergmProb s θ' y')) :=
    fun t_h ↦ isMarkovKernel_genExchangeMCMCKernel s y
      (continuous_condGaussPrior lam2 t_h).measurable hq_meas hq_nn hq_int hq_one
      (fun y' ↦ (continuous_ergmProb s y').measurable)
      (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ')
  have h1_tv : tvDist
      ((genExchangeMCMCKernel s y (condGaussPrior lam2 t) q μ_L θ).map (fun θ' ↦ (θ', t)))
      ((genExchangeMCMCKernel s y (condGaussPrior lam2 t) q
        (fun θ' y' ↦ ergmProb s θ' y') θ).map (fun θ' ↦ (θ', t))) ≤ ε_L :=
    (tvDist_map_le _ _ measurable_prodMk_right).trans
      (tvDist_genExchangeMCMCKernel_le s y (continuous_condGaussPrior lam2 t).measurable
        (condGaussPrior_pos hlam2 t) hq_meas hq_nn hq_int hq_one
        hμ_meas hμ_nn hμ_sum hε htv_aux θ)
  rw [singleChainExchangeGibbsKernel_def, singleChainExchangeGibbsKernel_def,
    singleChainGibbsKernel_def, singleChainGibbsKernel_def,
    Kernel.comp_apply, Kernel.comp_apply,
    stageOneThetaKernel_apply, stageOneThetaKernel_apply]
  exact (ProbabilityTheory.tvDist_comp_le K2 (by simp)).trans h1_tv

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, sharp sequential $H$-chain
stationary-law perturbation bound): for any two $H$-chain sequential coordinate-update kernels
$P_L = \mathrm{sequentialPopKernel}\;\kappa_{L}\;(\mathrm{List.finRange}\;H)$ and
$P = \mathrm{sequentialPopKernel}\;\kappa\;(\mathrm{List.finRange}\;H)$ whose slice kernels satisfy
$\mathrm{tvDist}(\kappa_L(h, z)(z_h), \kappa(h, z)(z_h)) \le \varepsilon_L$, if $\Pi_L$ and
$\Pi_H$ are invariant probability measures for $P_L$ and $P$ and
`ProbabilityTheory.dobrushinCoeff P < 1`, then
$\mathrm{tvDist}(\Pi_L, \Pi_H) \le \frac{H\,\varepsilon_L}{1 - \tau(P)}$. -/
theorem prop_auxiliary_perturbation_stationary_sequential {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κ_L κ : ∀ _ : Fin H, (Fin H → E) → Kernel E E)
    [∀ h z, IsMarkovKernel (κ_L h z)] [∀ h z, IsMarkovKernel (κ h z)]
    (hκ_L : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κ_L h z (z h)))
    (hκ : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κ h z (z h)))
    {PiL PiH : Measure (Fin H → E)} [IsProbabilityMeasure PiL] [IsProbabilityMeasure PiH]
    (hinv_L : (sequentialPopKernel κ_L hκ_L (List.finRange H)).Invariant PiL)
    (hinv_H : (sequentialPopKernel κ hκ (List.finRange H)).Invariant PiH)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (hpert : ∀ (h : Fin H) (z : Fin H → E), tvDist (κ_L h z (z h)) (κ h z (z h)) ≤ ε_L)
    (hτ : ProbabilityTheory.dobrushinCoeff
      (sequentialPopKernel κ hκ (List.finRange H)) < 1) :
    tvDist PiL PiH ≤
      ((H : ℝ) * ε_L) /
        (1 - ProbabilityTheory.dobrushinCoeff (sequentialPopKernel κ hκ (List.finRange H))) := by
  have : IsMarkovKernel (sequentialPopKernel κ_L hκ_L (List.finRange H)) :=
    isMarkovKernel_sequentialPopKernel κ_L hκ_L (List.finRange H)
  have : IsMarkovKernel (sequentialPopKernel κ hκ (List.finRange H)) :=
    isMarkovKernel_sequentialPopKernel κ hκ (List.finRange H)
  exact tvDist_invariant_le_of_kernel_perturbation hinv_H hinv_L
    (mul_nonneg (Nat.cast_nonneg H) hε)
    (fun z ↦ by
      have hbd := tvDist_sequentialPopKernel_le κ_L κ hκ_L hκ hε hpert (List.finRange H) z
      rwa [List.length_finRange] at hbd)
    hτ

end Papers.arxiv_2608_25280

end
