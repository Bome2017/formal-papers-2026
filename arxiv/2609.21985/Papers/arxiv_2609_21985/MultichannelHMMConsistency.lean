module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.MixtureConsistency

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Extension to Multichannel Hidden Markov Models

This module formalizes Section 4 of Ottavio Khalifa, *"Consistency of Optimal Matching-based
Clustering for Mixtures of Markov Chains"* (`arXiv:2609.21985v1`), extending convergence,
concentration, the diagonal convergence rate, and clustering consistency (bracketed/single-linkage
HAC, PAM, and profile-graph `K`-selection) to mixtures of multichannel Hidden Markov Models with
positively weighted multichannel Optimal Matching cost schemes, together with a concrete
non-degenerate separated multichannel HMM witness.

## Main declarations

- `mcOMCost_isMetric`: verification that positively weighted multichannel OM costs satisfy
  `IsMetricOMCost` when each channel satisfies `IsMetricOMCost`.
- `hmmCompPMF`, `hmmCompPMF_toMeasure`: length-`n` prefix law of an observed HMM process on a
  finite multichannel alphabet `\Sigma = \prod_{j \in \iota} \Sigma_j`.
- `finiteHorizonMeanGammaMC`, `finiteHorizonMeanGammaMC_symm`, `gammaMatrixMC`, `cStarMC`:
  multichannel finite-horizon mean matrix `\Gamma^{\mathrm{mc},(n)}_{k,k'}`, asymptotic limit
  matrix `\Gamma^{\mathrm{mc}}_{k,k'}`, and worst-case pairwise mixing constant
  `C^{\mathrm{mc},\star}`.
- `multichannel_hmm_convergence_concentration_rate`: convergence, exponential concentration, and
  diagonal rate (`prop:gen-concentration`, parts (i)–(iii)) for independent multichannel HMMs.
- `uniform_omDist_concentration_mc`: uniform exponential concentration of multichannel empirical
  OM distances around `\Gamma^{\mathrm{mc},(n)}`.
- `exists_hmm_mixture_bias_const`: uniform `O(\sqrt{\log n / n})` within- and between-component
  finite-horizon bias bound for multichannel HMM mixtures.
- `multichannel_hmm_clustering_consistency`: clustering consistency (`thm:gen-clustering`, parts
  (i)–(iii)) establishing asymptotic exact recovery for bracketed/single-linkage HAC, PAM, and
  `\hat K_{N,n}`.
- `exists_consistent_multichannel_hmm_witness`: concrete non-degenerate `2`-component `2`-channel
  noisy HMM mixture satisfying all assumptions of `thm:gen-clustering` jointly.

## Source correspondence

- `main.tex` (Section 4 and Section 6.3):
  - Multichannel metric cost closure: `mcOMCost_isMetric` (`isMetricOMCost_multichannel`).
  - `prop:gen-concentration` (i)–(iii): `multichannel_hmm_convergence_concentration_rate`.
  - `ass:mc-separation`: `IsSeparatedGamma (gammaMatrixMC ...)`.
  - `thm:gen-clustering` (i)–(iii): `multichannel_hmm_clustering_consistency`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Multichannel HMM Mixture Objects, Convergence, Concentration, and Diagonal Rate -/

section MultichannelHMMModel

/-- Positively weighted multichannel OM cost scheme preserves `IsMetricOMCost` on the product
alphabet `\Sigma = \prod_{j \in \iota} \Sigma_j` (Section 4). -/
theorem mcOMCost_isMetric {ι : Type*} [Fintype ι] [Nonempty ι] {β : ι → Type*}
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : ∀ j, IsMetricOMCost (cSub j) (δ j) (δ j)) :
    IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ) :=
  isMetricOMCost_multichannel hlam hcost

/-- Length-`n` prefix law (as a `PMF`) of the observed HMM process `X_t = \varphi(Z_t, \xi_t)`. -/
noncomputable def hmmCompPMF {Z U Alpha : Type*}
    [Fintype Z] [DecidableEq Z] [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (R : Matrix Z Z ℝ) (hR : IsStochasticMatrix R)
    (μ : Z → ℝ) (hμ : IsProbDist μ)
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Z × U → Alpha) (hφ : Measurable φ) (n : ℕ) : PMF (Fin n → Alpha) :=
  let P := hmmPathMeasure μ hμ R hR ν
  let πn : (ℕ → Z) × (ℕ → U) → (Fin n → Alpha) := fun ω i ↦ hmmObs φ ω i.1
  have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_hmmObs hφ i.1
  have : IsProbabilityMeasure (P.map πn) := isProbabilityMeasure_map_of_measurable P hπn
  (P.map πn).toPMF

/-- `toMeasure` of `hmmCompPMF` equals the length-`n` observed prefix pushforward of
`hmmPathMeasure`. -/
lemma hmmCompPMF_toMeasure {Z U Alpha : Type*}
    [Fintype Z] [DecidableEq Z] [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (R : Matrix Z Z ℝ) (hR : IsStochasticMatrix R)
    (μ : Z → ℝ) (hμ : IsProbDist μ)
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Z × U → Alpha) (hφ : Measurable φ) (n : ℕ) :
    (hmmCompPMF R hR μ hμ ν φ hφ n).toMeasure =
      (hmmPathMeasure μ hμ R hR ν).map (fun ω ↦ fun i : Fin n ↦ hmmObs φ ω i.1) := by
  let P := hmmPathMeasure μ hμ R hR ν
  let πn : (ℕ → Z) × (ℕ → U) → (Fin n → Alpha) := fun ω i ↦ hmmObs φ ω i.1
  have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_hmmObs hφ i.1
  have : IsProbabilityMeasure (P.map πn) := isProbabilityMeasure_map_of_measurable P hπn
  exact Measure.toPMF_toMeasure (μ := P.map πn)

/-- Finite-horizon expected normalized multichannel OM distance `\Gamma^{\mathrm{mc},(n)}_{k,k'}`
for two HMM mixture components. -/
noncomputable def finiteHorizonMeanGammaMC {Z U : Type*} {ι : Type*} [Fintype ι]
    {β : ι → Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ) (hR : ∀ k, IsStochasticMatrix (R k))
    (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j))
    (lam : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) (δ : ∀ j, β j → ℝ)
    (n : ℕ) (k k' : Fin K) : ℝ :=
  let P₁ := hmmPathMeasure (μ k) (hμ k) (R k) (hR k) ν
  let P₂ := hmmPathMeasure (μ k') (hμ k') (R k') (hR k') ν
  ∫ ω, omDistVec (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ)
      (fun i : Fin n ↦ hmmObs (φ k) ω.1 i.1) (fun j : Fin n ↦ hmmObs (φ k') ω.2 j.1) / (n : ℝ)
    ∂(P₁.prod P₂)

/-- Asymptotic multichannel OM distance matrix
`\Gamma^{\mathrm{mc}}_{k,k'} = \gamma^{\mathrm{mc}}(k,k')`. -/
noncomputable def gammaMatrixMC {Z U : Type*} {ι : Type*} [Fintype ι]
    {β : ι → Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ) (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j))
    (lam : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) (δ : ∀ j, β j → ℝ)
    (k k' : Fin K) : ℝ :=
  omGammaHMM (R k) (R k') ν ν (φ k) (φ k') (mcSubCost lam cSub) (mcInsCost lam δ)

/-- Worst-case pairwise mixing constant
`C^{\mathrm{mc},\star} = \max_{k,k'} 36 (M^{\mathrm{mc}})^2 t_{\mathrm{mix}}(R_k \otimes R_{k'})`.
-/
noncomputable def cStarMC {Z : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ)
    (lam : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty then
    Finset.univ.sup' h fun p : Fin K × Fin K ↦
      36 * maxSubst (mcSubCost lam cSub) ^ 2 *
        (tmix (R p.1 ⊗ₖ R p.2) (prodProbVec (stationaryDist (R p.1)) (stationaryDist (R p.2))) : ℝ)
  else 0

lemma cStarMC_ge {Z : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ)
    (lam : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) (k k' : Fin K) :
    36 * maxSubst (mcSubCost lam cSub) ^ 2 *
      (tmix (R k ⊗ₖ R k') (prodProbVec (stationaryDist (R k)) (stationaryDist (R k'))) : ℝ) ≤
      cStarMC R lam cSub := by
  have hne : (Finset.univ : Finset (Fin K × Fin K)).Nonempty := ⟨(k, k'), Finset.mem_univ _⟩
  simp only [cStarMC, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin K × Fin K ↦ 36 * maxSubst (mcSubCost lam cSub) ^ 2 *
    (tmix (R p.1 ⊗ₖ R p.2) (prodProbVec (stationaryDist (R p.1)) (stationaryDist (R p.2))) : ℝ))
    (Finset.mem_univ (k, k'))

lemma cStarMC_pos {Z : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {K : ℕ} (hK : 1 ≤ K) (R : Fin K → Matrix Z Z ℝ)
    (hR : ∀ k, IsIrredAperiodicStochastic (R k))
    (lam : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ)
    (hM : 0 < maxSubst (mcSubCost lam cSub)) :
    0 < cStarMC R lam cSub := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hk := isIrredAperiodicStochastic_kronecker (hR k₀) (hR k₀)
  have hst := stationaryDist_kronecker (hR k₀) (hR k₀)
  have ht : (1 : ℝ) ≤
      (tmix (R k₀ ⊗ₖ R k₀) (prodProbVec (stationaryDist (R k₀)) (stationaryDist (R k₀))) : ℝ) := by
    exact_mod_cast (hst ▸ one_le_tmix hk)
  have hsq : 0 < maxSubst (mcSubCost lam cSub) ^ 2 := sq_pos_of_pos hM
  exact lt_of_lt_of_le (by nlinarith) (cStarMC_ge R lam cSub k₀ k₀)

lemma finiteHorizonMeanGammaMC_eq_compPMF_integral
    {Z U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ) (hR : ∀ k, IsStochasticMatrix (R k))
    (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j)) (hφ : ∀ k, Measurable (φ k))
    (lam : ι → ℝ) (cSub : ∀ j, β j → β j → ℝ) (δ : ∀ j, β j → ℝ)
    (n : ℕ) (k k' : Fin K) :
    finiteHorizonMeanGammaMC R hR μ hμ ν φ lam cSub δ n k k' =
      ∫ p : (Fin n → ∀ j, β j) × (Fin n → ∀ j, β j),
        omDistVec (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ) p.1 p.2 / (n : ℝ)
        ∂((hmmCompPMF (R k) (hR k) (μ k) (hμ k) ν (φ k) (hφ k) n).toMeasure.prod
          (hmmCompPMF (R k') (hR k') (μ k') (hμ k') ν (φ k') (hφ k') n).toMeasure) := by
  let P₁ := hmmPathMeasure (μ k) (hμ k) (R k) (hR k) ν
  let P₂ := hmmPathMeasure (μ k') (hμ k') (R k') (hR k') ν
  let π₁ : (ℕ → Z) × (ℕ → U) → (Fin n → ∀ j, β j) := fun ω i ↦ hmmObs (φ k) ω i.1
  let π₂ : (ℕ → Z) × (ℕ → U) → (Fin n → ∀ j, β j) := fun ω i ↦ hmmObs (φ k') ω i.1
  have hπ₁ : Measurable π₁ := measurable_pi_iff.mpr fun i ↦ measurable_hmmObs (hφ k) i.1
  have hπ₂ : Measurable π₂ := measurable_pi_iff.mpr fun i ↦ measurable_hmmObs (hφ k') i.1
  have hprod := prod_map_eq_map_prodMap P₁ P₂ hπ₁ hπ₂
  have hf_meas : Measurable (fun p : (Fin n → ∀ j, β j) × (Fin n → ∀ j, β j) ↦
      omDistVec (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ) p.1 p.2 / (n : ℝ)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [hmmCompPMF_toMeasure, hmmCompPMF_toMeasure, hprod,
    integral_map (hπ₁.prodMap hπ₂).aemeasurable hf_meas.aestronglyMeasurable]; rfl

lemma finiteHorizonMeanGammaMC_symm
    {Z U : Type*} {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ j, Finite (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ) (hR : ∀ k, IsStochasticMatrix (R k))
    (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j)) (hφ : ∀ k, Measurable (φ k))
    {lam : ι → ℝ} {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ))
    (n : ℕ) (k k' : Fin K) :
    finiteHorizonMeanGammaMC R hR μ hμ ν φ lam cSub δ n k k' =
      finiteHorizonMeanGammaMC R hR μ hμ ν φ lam cSub δ n k' k := by
  classical
  have : ∀ j, Fintype (β j) := fun j ↦ Fintype.ofFinite (β j)
  rw [finiteHorizonMeanGammaMC_eq_compPMF_integral R hR μ hμ ν φ hφ,
    finiteHorizonMeanGammaMC_eq_compPMF_integral R hR μ hμ ν φ hφ]
  let ν₁ := (hmmCompPMF (R k) (hR k) (μ k) (hμ k) ν (φ k) (hφ k) n).toMeasure
  let ν₂ := (hmmCompPMF (R k') (hR k') (μ k') (hμ k') ν (φ k') (hφ k') n).toMeasure
  have : IsProbabilityMeasure ν₁ := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure ν₂ := PMF.toMeasure.isProbabilityMeasure _
  have hmp : MeasurePreserving Prod.swap (ν₁.prod ν₂) (ν₂.prod ν₁) := Measure.measurePreserving_swap
  have hf_meas : Measurable (fun p : (Fin n → ∀ j, β j) × (Fin n → ∀ j, β j) ↦
      omDistVec (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ) p.1 p.2 / (n : ℝ)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [← hmp.map_eq, integral_map measurable_swap.aemeasurable hf_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [omDistVec_def, omDissim_symm hcost]

/-- Multichannel HMM convergence, exponential concentration, and diagonal
`O(\sqrt{\log n / n})` rate (`prop:gen-concentration`) for independent multichannel Hidden Markov
Models. -/
theorem multichannel_hmm_convergence_concentration_rate
    {Z U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {R₁ R₂ : Matrix Z Z ℝ} (hR₁ : IsIrredAperiodicStochastic R₁)
    (hR₂ : IsIrredAperiodicStochastic R₂)
    {μ₁ μ₂ : Z → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    {ν : Measure U} [IsProbabilityMeasure ν]
    {φ₁ φ₂ : Z × U → (∀ j, β j)} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {lam : ι → ℝ} {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ)) :
    let cMC := mcSubCost lam cSub
    let δMC := mcInsCost lam δ
    let P₁ := hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν
    let P₂ := hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν
    let γMC := omGammaHMM R₁ R₂ ν ν φ₁ φ₂ cMC δMC
    let C_mc := 36 * maxSubst cMC ^ 2 *
      (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ)
    -- (i) Almost sure convergence to `\gamma^{\mathrm{mc}} = \inf_{n \ge 1}`
    ((∀ᵐ ω ∂(P₁.prod P₂), Tendsto (fun n : ℕ ↦
      omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) / (n : ℝ)) atTop (𝓝 γMC)) ∧
      γMC = ⨅ n : ℕ+, stationaryMeanOMHMM R₁ R₂ ν ν φ₁ φ₂ cMC δMC (n : ℕ) / ((n : ℕ) : ℝ)) ∧
    -- (ii) Exponential concentration around the finite-horizon mean
    (∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ}, 0 < s →
      (P₁.prod P₂).real {ω |
        s ≤ |omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) / (n : ℝ) -
          ∫ ω', omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs φ₁ ω'.1 i.1)
            (fun j : Fin n ↦ hmmObs φ₂ ω'.2 j.1) / (n : ℝ) ∂(P₁.prod P₂)|} ≤
        2 * Real.exp (-2 * s ^ 2 * (n : ℝ) / C_mc)) ∧
    -- (iii) Diagonal `O(\sqrt{\log n / n})` rate when `(R_1, \varphi_1) = (R_2, \varphi_2)`
    (∃ C_rate ≥ 0, ∀ (μ : Z → ℝ) (hμ : IsProbDist μ) {n : ℕ}, 2 ≤ n →
      let Pμ := hmmPathMeasure μ hμ R₁ hR₁.isStochasticMatrix ν
      |(∫ ω, omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ₁ ω.2 j.1) ∂(Pμ.prod Pμ)) / (n : ℝ) -
        omGammaHMM R₁ R₁ ν ν φ₁ φ₁ cMC δMC| ≤ C_rate * Real.sqrt (Real.log n / (n : ℝ))) := by
  classical
  refine ⟨⟨ae_tendsto_om_div_hmm hR₁.toIsIrredStochastic hR₂.toIsIrredStochastic hμ₁ hμ₂
      hφ₁ hφ₂ hcost, rfl⟩, ?_, ?_⟩
  · intro n hn s hs
    exact hmm_omDist_concentration_explicit hR₁ hR₂ hμ₁ hμ₂ hφ₁ hφ₂ hcost hn hs
  · exact hmm_diagonal_om_rate_gamma hR₁ hφ₁ hcost

end MultichannelHMMModel

/-! ### 2. Uniform Concentration, Bias Rate, and Clustering Consistency -/

section MultichannelConsistency

private lemma hmm_pair_concentration_cStarMC
    {Z U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K n : ℕ} (R : Fin K → Matrix Z Z ℝ) (hR : ∀ k, IsIrredAperiodicStochastic (R k))
    (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j)) (hφ : ∀ k, Measurable (φ k))
    {lam : ι → ℝ} {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (k k' : Fin K) :
    let compPMF := fun ℓ : Fin K ↦
      hmmCompPMF (R ℓ) (hR ℓ).isStochasticMatrix (μ ℓ) (hμ ℓ) ν (φ ℓ) (hφ ℓ) n
    ((compPMF k).toMeasure.prod (compPMF k').toMeasure).real
      {p : (Fin n → ∀ j, β j) × (Fin n → ∀ j, β j) |
        ε < |omDistVec (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ) p.1 p.2 / (n : ℝ) -
          finiteHorizonMeanGammaMC R (fun ℓ ↦ (hR ℓ).isStochasticMatrix) μ hμ ν φ lam cSub δ n
            k k'|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / cStarMC R lam cSub) := by
  dsimp only
  set cMC := mcSubCost lam cSub
  set δMC := mcInsCost lam δ
  by_cases hM : maxSubst cMC = 0
  · have hzero_dist : ∀ x y : Fin n → ∀ j, β j, omDistVec cMC δMC δMC x y = 0 := fun x y ↦
      le_antisymm
        (by rw [omDistVec_def]
            have h1 := omDissim_le_maxSubst_mul hcost.toIsOMCost
              (x := List.ofFn x) (y := List.ofFn y) List.length_ofFn List.length_ofFn
            rw [hM, zero_mul] at h1; exact h1)
        (omDissim_nonneg hcost.toIsOMCost _ _)
    have hΓ0 : finiteHorizonMeanGammaMC R (fun ℓ ↦ (hR ℓ).isStochasticMatrix) μ hμ ν φ lam cSub δ
        n k k' = 0 := by simp [finiteHorizonMeanGammaMC, cMC, δMC, hzero_dist]
    have hemp : {p : (Fin n → ∀ j, β j) × (Fin n → ∀ j, β j) |
        ε < |omDistVec cMC δMC δMC p.1 p.2 / (n : ℝ) -
          finiteHorizonMeanGammaMC R (fun ℓ ↦ (hR ℓ).isStochasticMatrix) μ hμ ν φ lam cSub δ n
            k k'|} = ∅ := by
      ext p; simp [hzero_dist, hΓ0, not_lt.mpr hε.le]
    rw [hemp, measureReal_empty]; positivity
  · have hM_pos : 0 < maxSubst cMC := lt_of_le_of_ne (maxSubst_nonneg hcost.toIsOMCost) (Ne.symm hM)
    let P₁ := hmmPathMeasure (μ k) (hμ k) (R k) (hR k).isStochasticMatrix ν
    let P₂ := hmmPathMeasure (μ k') (hμ k') (R k') (hR k').isStochasticMatrix ν
    let π₁ : (ℕ → Z) × (ℕ → U) → (Fin n → ∀ j, β j) := fun ω i ↦ hmmObs (φ k) ω i.1
    let π₂ : (ℕ → Z) × (ℕ → U) → (Fin n → ∀ j, β j) := fun ω i ↦ hmmObs (φ k') ω i.1
    have hπ₁ : Measurable π₁ := measurable_pi_iff.mpr fun i ↦ measurable_hmmObs (hφ k) i.1
    have hπ₂ : Measurable π₂ := measurable_pi_iff.mpr fun i ↦ measurable_hmmObs (hφ k') i.1
    have hprod := prod_map_eq_map_prodMap P₁ P₂ hπ₁ hπ₂
    let E : Set ((Fin n → ∀ j, β j) × (Fin n → ∀ j, β j)) :=
      {p | ε < |omDistVec cMC δMC δMC p.1 p.2 / (n : ℝ) -
        finiteHorizonMeanGammaMC R (fun ℓ ↦ (hR ℓ).isStochasticMatrix) μ hμ ν φ lam cSub δ n
          k k'|}
    rw [hmmCompPMF_toMeasure, hmmCompPMF_toMeasure, hprod, measureReal_def,
      Measure.map_apply (hπ₁.prodMap hπ₂) (Set.toFinite _).measurableSet, ← measureReal_def]
    have hsub : Prod.map π₁ π₂ ⁻¹' E ⊆
        {ω | ε ≤ |omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs (φ k) ω.1 i.1)
            (fun j : Fin n ↦ hmmObs (φ k') ω.2 j.1) / (n : ℝ) -
          ∫ ω', omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs (φ k) ω'.1 i.1)
            (fun j : Fin n ↦ hmmObs (φ k') ω'.2 j.1) / (n : ℝ) ∂(P₁.prod P₂)|} := fun ω hω ↦ by
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    refine (MeasureTheory.measureReal_mono hsub).trans ?_
    refine (hmm_omDist_concentration_explicit (hR k) (hR k') (hμ k) (hμ k')
      (hφ k) (hφ k') hcost hn hε).trans ?_
    set Ckk' : ℝ := 36 * maxSubst cMC ^ 2 *
      (tmix (R k ⊗ₖ R k') (prodProbVec (stationaryDist (R k)) (stationaryDist (R k'))) : ℝ)
    have hCkk'_pos : 0 < Ckk' := by
      have hk := isIrredAperiodicStochastic_kronecker (hR k) (hR k')
      have hst := stationaryDist_kronecker (hR k) (hR k')
      have ht : (1 : ℝ) ≤
          (tmix (R k ⊗ₖ R k')
            (prodProbVec (stationaryDist (R k)) (stationaryDist (R k'))) : ℝ) := by
        exact_mod_cast (hst ▸ one_le_tmix hk)
      have hsq : 0 < maxSubst cMC ^ 2 := sq_pos_of_pos hM_pos
      dsimp [Ckk']; nlinarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hdiv_le : 2 * ε ^ 2 * (n : ℝ) / cStarMC R lam cSub ≤ 2 * ε ^ 2 * (n : ℝ) / Ckk' :=
      div_le_div_of_nonneg_left (by positivity) hCkk'_pos (cStarMC_ge R lam cSub k k')
    simpa only [neg_mul, neg_div] using neg_le_neg hdiv_le

/-- Uniform exponential concentration of the multichannel empirical OM distance matrix around
`\Gamma^{\mathrm{mc},(n)}`. -/
theorem uniform_omDist_concentration_mc
    {Z U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {N K n : ℕ} (R : Fin K → Matrix Z Z ℝ) (hR : ∀ k, IsIrredAperiodicStochastic (R k))
    (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j)) (hφ : ∀ k, Measurable (φ k))
    (w : Fin K → ℝ) (hw : IsProbDist w)
    {lam : ι → ℝ} {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let compPMF := fun k : Fin K ↦
      hmmCompPMF (R k) (hR k).isStochasticMatrix (μ k) (hμ k) ν (φ k) (hφ k) n
    let Γ_n := finiteHorizonMeanGammaMC R (fun k ↦ (hR k).isStochasticMatrix) μ hμ ν φ lam cSub δ n
    (mixtureMeasure N w hw compPMF).real
        (uniformDistEvent (mcSubCost lam cSub) (mcInsCost lam δ) Γ_n ε)ᶜ ≤
      (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / cStarMC R lam cSub) :=
  uniform_omDist_concentration_of_pair_bounds w hw _ _
    fun k k' ↦ hmm_pair_concentration_cStarMC R hR μ hμ ν φ hφ hcost hn hε k k'

/-- Uniform `O(\sqrt{\log n / n})` within- and between-component finite-horizon bias bound for a
multichannel HMM mixture. -/
theorem exists_hmm_mixture_bias_const
    {Z U : Type*} {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ j, Finite (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K : ℕ} (R : Fin K → Matrix Z Z ℝ) (hR : ∀ k, IsIrredAperiodicStochastic (R k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j)) (hφ : ∀ k, Measurable (φ k))
    {lam : ι → ℝ} {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k)) {n : ℕ}, 2 ≤ n →
      (∀ k : Fin K,
        finiteHorizonMeanGammaMC R (fun ℓ ↦ (hR ℓ).isStochasticMatrix) μ hμ ν φ lam cSub δ n k k ≤
          gammaMatrixMC R ν φ lam cSub δ k k + B * Real.sqrt (Real.log n / (n : ℝ))) ∧
      (∀ k k' : Fin K, k ≠ k' →
        gammaMatrixMC R ν φ lam cSub δ k k' - B * Real.sqrt (Real.log n / (n : ℝ)) ≤
          finiteHorizonMeanGammaMC R (fun ℓ ↦ (hR ℓ).isStochasticMatrix) μ hμ ν φ lam cSub δ n
            k k') := by
  classical
  have : ∀ j, Fintype (β j) := fun j ↦ Fintype.ofFinite (β j)
  set cMC := mcSubCost lam cSub
  set δMC := mcInsCost lam δ
  have hdiag := fun k : Fin K ↦ hmm_diagonal_om_rate_gamma (hR k) (ν_emit := ν) (hφ k) hcost
  choose Bdiag hBdiag_nn hBdiag using hdiag
  have hoff : ∀ p : Fin K × Fin K, ∃ B_p ≥ 0,
      ∀ (μ₁ μ₂ : Z → ℝ) (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) {n : ℕ}, 2 ≤ n →
        |(∫ ω, omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs (φ p.1) ω.1 i.1)
              (fun j : Fin n ↦ hmmObs (φ p.2) ω.2 j.1)
            ∂((hmmPathMeasure μ₁ hμ₁ (R p.1) (hR p.1).isStochasticMatrix ν).prod
              (hmmPathMeasure μ₂ hμ₂ (R p.2) (hR p.2).isStochasticMatrix ν))) / (n : ℝ) -
         stationaryMeanOMHMM (R p.1) (R p.2) ν ν (φ p.1) (φ p.2) cMC δMC n / (n : ℝ)| ≤
          B_p * Real.sqrt (Real.log n / (n : ℝ)) := by
    intro p
    obtain ⟨B_p, hB_nn, hB⟩ := hmm_initial_law_bias_rate (hR p.1) (hR p.2)
      (ν₁ := ν) (ν₂ := ν) (hφ p.1) (hφ p.2)
      (fun n x y ↦ omDistVec cMC δMC δMC x y) (maxSubst_nonneg hcost.toIsOMCost)
      (fun n x y ↦ ⟨omDissim_nonneg hcost.toIsOMCost _ _,
        by rw [omDistVec_def]
           exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn⟩)
      (fun n x x' y ↦ by simpa [Finset.filter_false] using abs_omDistVec_sub_le hcost x x' y y)
      (fun n x y y' ↦ by simpa [Finset.filter_false] using abs_omDistVec_sub_le hcost x x y y')
    refine ⟨B_p, hB_nn, fun μ₁ μ₂ hμ₁ hμ₂ {n} hn ↦ ?_⟩
    have hst : stationaryMeanOMHMM (R p.1) (R p.2) ν ν (φ p.1) (φ p.2) cMC δMC n =
        ∫ ω, omDistVec cMC δMC δMC (fun i : Fin n ↦ hmmObs (φ p.1) ω.1 i.1)
          (fun j : Fin n ↦ hmmObs (φ p.2) ω.2 j.1)
          ∂((hmmPathMeasure (stationaryDist (R p.1))
              (isProbDist_stationaryDist (hR p.1).toIsIrredStochastic)
              (R p.1) (hR p.1).isStochasticMatrix ν).prod
            (hmmPathMeasure (stationaryDist (R p.2))
              (isProbDist_stationaryDist (hR p.2).toIsIrredStochastic)
              (R p.2) (hR p.2).isStochasticMatrix ν)) := by
      rw [stationaryMeanOMHMM_def,
        dite_eq_left ⟨(hR p.1).toIsIrredStochastic, (hR p.2).toIsIrredStochastic⟩]
    rw [hst]; exact hB μ₁ hμ₁ μ₂ hμ₂ hn
  choose Boff hBoff_nn hBoff using hoff
  let B : ℝ := (∑ k : Fin K, Bdiag k) + ∑ p : Fin K × Fin K, Boff p
  have hB_nn : 0 ≤ B := add_nonneg
    (Finset.sum_nonneg fun k _ ↦ hBdiag_nn k) (Finset.sum_nonneg fun p _ ↦ hBoff_nn p)
  refine ⟨B, hB_nn, fun μ hμ {n} hn ↦ ⟨?_, ?_⟩⟩
  · intro k
    have hle_B : Bdiag k ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ hBdiag_nn j) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ hBoff_nn p))
    have h1 := hBdiag k (μ k) (hμ k) hn
    rw [← integral_div] at h1
    have hmul : Bdiag k * Real.sqrt (Real.log n / (n : ℝ)) ≤
        B * Real.sqrt (Real.log n / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle_B (Real.sqrt_nonneg _)
    dsimp only [finiteHorizonMeanGammaMC, gammaMatrixMC]
    linarith [(abs_sub_le_iff.mp h1).1]
  · intro k k' _
    have hle_B : Boff (k, k') ≤ B :=
      (Finset.single_le_sum (fun q _ ↦ hBoff_nn q) (Finset.mem_univ (k, k'))).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hBdiag_nn j))
    have h1 := hBoff (k, k') (μ k) (μ k') (hμ k) (hμ k') hn
    rw [← integral_div] at h1
    have hinf_le : gammaMatrixMC R ν φ lam cSub δ k k' ≤
        stationaryMeanOMHMM (R k) (R k') ν ν (φ k) (φ k') cMC δMC n / (n : ℝ) :=
      (hmm_om_subadditive_convergence (hR k).toIsIrredStochastic (hR k').toIsIrredStochastic
        (hφ k) (hφ k') hcost).2.2.1 n (by omega)
    have hmul : Boff (k, k') * Real.sqrt (Real.log n / (n : ℝ)) ≤
        B * Real.sqrt (Real.log n / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle_B (Real.sqrt_nonneg _)
    dsimp only [finiteHorizonMeanGammaMC]
    linarith [(abs_sub_le_iff.mp h1).2]

/-- Consistency of multichannel OM-based clustering (`thm:gen-clustering`) for mixtures of Hidden
Markov Models under `ass:metric`, `ass:growth`, and `ass:mc-separation`: (i) single-linkage and
every bracketed HAC linkage, (ii) PAM (`K`-medoids), and (iii) profile-graph cluster-number
selection `\hat K_{N,n}`. -/
theorem multichannel_hmm_clustering_consistency
    {Z U : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]
    [∀ j, MeasurableSpace (β j)] [∀ j, MeasurableSingletonClass (β j)]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {K : ℕ} (hK : 2 ≤ K) (R : Fin K → Matrix Z Z ℝ)
    (hR : ∀ k, IsIrredAperiodicStochastic (R k))
    (μ : Fin K → Z → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (ν : Measure U) [IsProbabilityMeasure ν]
    (φ : Fin K → Z × U → (∀ j, β j)) (hφ : ∀ k, Measurable (φ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {lam : ι → ℝ} {cSub : ∀ j, β j → β j → ℝ} {δ : ∀ j, β j → ℝ}
    (hcost : IsMetricOMCost (mcSubCost lam cSub) (mcInsCost lam δ) (mcInsCost lam δ))
    (hsep : IsSeparatedGamma (gammaMatrixMC R ν φ lam cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq) :
    let cMC := mcSubCost lam cSub
    let δMC := mcInsCost lam δ
    let compPMF := fun n k ↦ hmmCompPMF (R k) (hR k).isStochasticMatrix (μ k) (hμ k) ν (φ k)
      (hφ k) n
    -- (i) Single linkage and every bracketed HAC linkage
    (Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | hacPartition (empOMDist cMC δMC (fun m ↦ (ω m).2)) singleLinkage K =
          truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1) ∧
      ∀ (L : ∀ N, (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ),
        (∀ N d, IsBracketedLinkage d (L N d)) →
        Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
          {ω | hacPartition (empOMDist cMC δMC (fun m ↦ (ω m).2)) (L (N_seq n)) K =
            truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1)) ∧
    -- (ii) PAM (K-medoids)
    (∀ (M₀ : ∀ n, (Fin (N_seq n) → Fin K × (Fin n → ∀ j, β j)) → Finset (Fin (N_seq n))),
      (∀ n, K ≤ N_seq n → ∀ ω, (M₀ n ω).card = K) →
      Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
        {ω | pamPartition (empOMDist cMC δMC (fun m ↦ (ω m).2))
          (pamMedoids (empOMDist cMC δMC (fun m ↦ (ω m).2)) K (M₀ n ω)) =
            truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1)) ∧
    -- (iii) Cluster-number selection `\hat K_{N,n} = K`
    Tendsto (fun n : ℕ ↦ (mixtureMeasure (N_seq n) w hw (compPMF n)).real
      {ω | kHatProfile (empOMDist cMC δMC (fun m ↦ (ω m).2))
        (Real.log (N_seq n : ℝ) / (n : ℝ)) = K}) atTop (𝓝 1) := by
  classical
  obtain ⟨B, hB_nn, hBias⟩ := exists_hmm_mixture_bias_const R hR ν φ hφ hcost
  have hΓ_nn : ∀ k : Fin K, 0 ≤ gammaMatrixMC R ν φ lam cSub δ k k := fun k ↦
    (hmm_om_subadditive_convergence (hR k).toIsIrredStochastic (hR k).toIsIrredStochastic
      (hφ k) (hφ k) hcost).1
  have hΓ_le : ∀ k k' : Fin K,
      gammaMatrixMC R ν φ lam cSub δ k k' ≤ maxSubst (mcSubCost lam cSub) := fun k k' ↦ by
    have h := (hmm_om_subadditive_convergence (hR k).toIsIrredStochastic
      (hR k').toIsIrredStochastic (ν₁ := ν) (ν₂ := ν) (hφ k) (hφ k') hcost).2.1
    rw [Subsingleton.elim (Fintype.ofFinite (∀ j, β j)) (inferInstance : Fintype (∀ j, β j))] at h
    exact h
  have hM_pos := maxSubst_pos_of_isSeparatedGamma hK hsep hΓ_nn hΓ_le
  have hC_pos := cStarMC_pos (by omega : 1 ≤ K) R hR lam cSub hM_pos
  obtain ⟨hHAC, hPAM, hKsel⟩ := generic_asymptotic_clustering_suite hK hcost w hw hw_pos
    (fun n k ↦ hmmCompPMF (R k) (hR k).isStochasticMatrix (μ k) (hμ k) ν (φ k) (hφ k) n)
    (gammaMatrixMC R ν φ lam cSub δ) hΓ_nn hsep
    (fun n ↦ finiteHorizonMeanGammaMC R (fun k ↦ (hR k).isStochasticMatrix) μ hμ ν φ lam cSub δ n)
    (fun n ↦ finiteHorizonMeanGammaMC_symm R _ μ hμ ν φ hφ hcost n)
    hB_nn hC_pos (fun hn ↦ hBias μ hμ hn)
    (fun hn hε ↦ uniform_omDist_concentration_mc R hR μ hμ ν φ hφ w hw hcost hn hε) hG
  exact ⟨⟨hHAC (fun _ ↦ singleLinkage) (fun _ ↦ isBracketedLinkage_singleLinkage), hHAC⟩,
    hPAM, hKsel⟩

end MultichannelConsistency

/-! ### 3. Concrete Non-Degenerate Multichannel HMM Witness -/

section MultichannelWitness

private lemma bool_two_row_isIrredAperiodic_mc {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    IsIrredAperiodicStochastic
      (Matrix.of fun a b : Bool ↦
        if a then (if b then p else 1 - p) else (if b then q else 1 - q)) := by
  let P : Matrix Bool Bool ℝ := Matrix.of fun a b : Bool ↦
    if a then (if b then p else 1 - p) else (if b then q else 1 - q)
  have hP_pos : ∀ a b : Bool, 0 < P a b := fun a b ↦ by
    cases a <;> cases b <;> simp [P, hp0, hq0, sub_pos.mpr hp1, sub_pos.mpr hq1]
  have hP_nn : ∀ a b : Bool, 0 ≤ P a b := fun a b ↦ (hP_pos a b).le
  have hrow : ∀ a : Bool, ∑ b : Bool, P a b = 1 := fun a ↦ by
    cases a <;> simp [P]
  have hstoch : ProbabilityTheory.IsStochasticMatrix P := ⟨hP_nn, hrow⟩
  have hprim : P.IsPrimitive := ⟨hP_nn, 1, Nat.one_pos, fun a b ↦ by simpa using hP_pos a b⟩
  exact ⟨hstoch, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hprim⟩

private lemma bool_two_row_stationaryDist_mc {p q πt πf : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hπt : 0 ≤ πt) (hπf : 0 ≤ πf) (hsum : πt + πf = 1)
    (hstat : πt * p + πf * q = πt) :
    stationaryDist
      (Matrix.of fun a b : Bool ↦
        if a then (if b then p else 1 - p) else (if b then q else 1 - q)) =
      fun b : Bool ↦ if b then πt else πf := by
  let P : Matrix Bool Bool ℝ := Matrix.of fun a b : Bool ↦
    if a then (if b then p else 1 - p) else (if b then q else 1 - q)
  let π : Bool → ℝ := fun b ↦ if b then πt else πf
  have hP := (bool_two_row_isIrredAperiodic_mc hp0 hp1 hq0 hq1).toIsIrredStochastic
  have hπ_prob : IsProbDist π :=
    ⟨fun b ↦ by cases b <;> simp [π, hπt, hπf], by simp [π, hsum]⟩
  have hπ_stat : IsStationaryMeasure P π := by
    ext b; simp only [Matrix.vecMul, dotProduct, P, π, Matrix.of_apply]
    cases b <;> simp <;> nlinarith
  exact (unique_stationaryDist hP hπ_prob hπ_stat).symm

private lemma abs_sum_sub_sum_le_zip_dBar_mc
    {Alpha : Type*} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} {h : Alpha → ℝ}
    (hsub : ∀ a b, |h a - h b| ≤ cSub a b) (hins : ∀ a, |h a| ≤ δ a) :
    ∀ {ax ay : List (Option Alpha)}, ax.length = ay.length →
      |(ax.map (Option.elim · 0 h)).sum - (ay.map (Option.elim · 0 h)).sum| ≤
        ((List.zip ax ay).map fun p ↦ dBar cSub δ p.1 p.2).sum
  | [], [], _ => by simp
  | _ :: _, [], hlen => by simp at hlen
  | [], _ :: _, hlen => by simp at hlen
  | a :: ax, b :: ay, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
    have hstep : |Option.elim a 0 h - Option.elim b 0 h| ≤ dBar cSub δ a b := by
      cases a with
      | none =>
        cases b with
        | none => simp
        | some v => simpa [zero_sub, abs_neg] using hins v
      | some u =>
        cases b with
        | none => simpa [sub_zero] using hins u
        | some v => simpa using hsub u v
    have hrec := abs_sum_sub_sum_le_zip_dBar_mc hsub hins hlen
    calc |(Option.elim a 0 h + (ax.map (Option.elim · 0 h)).sum) -
          (Option.elim b 0 h + (ay.map (Option.elim · 0 h)).sum)|
        = |(Option.elim a 0 h - Option.elim b 0 h) +
            ((ax.map (Option.elim · 0 h)).sum - (ay.map (Option.elim · 0 h)).sum)| := by ring_nf
      _ ≤ |Option.elim a 0 h - Option.elim b 0 h| +
            |(ax.map (Option.elim · 0 h)).sum - (ay.map (Option.elim · 0 h)).sum| := abs_add_le _ _
      _ ≤ dBar cSub δ a b + ((List.zip ax ay).map fun p ↦ dBar cSub δ p.1 p.2).sum :=
            add_le_add hstep hrec

private lemma list_sum_map_optionElim_mc {Alpha : Type*} (h : Alpha → ℝ)
    (L : List (Option Alpha)) :
    (L.map (Option.elim · 0 h)).sum = ((L.filterMap id).map h).sum := by
  induction L with
  | nil => simp
  | cons a t ih => cases a <;> simp [ih]

private lemma abs_fin_sum_sub_le_omDistVec_of_test
    {Alpha : Type*} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    (hcost : IsMetricOMCost cSub δ δ) {h : Alpha → ℝ}
    (hsub : ∀ a b, |h a - h b| ≤ cSub a b) (hins : ∀ a, |h a| ≤ δ a)
    {n : ℕ} (x y : Fin n → Alpha) :
    |(∑ i : Fin n, h (x i)) - (∑ j : Fin n, h (y j))| ≤ omDistVec cSub δ δ x y := by
  obtain ⟨ax, ay, hal, hcost_eq⟩ := exists_optimal_alignment hcost (List.ofFn x) (List.ofFn y)
  rw [omDistVec_def, ← hcost_eq, alignmentCost_def]
  have hx : (ax.map (Option.elim · 0 h)).sum = ∑ i : Fin n, h (x i) := by
    rw [list_sum_map_optionElim_mc, hal.filterMap_left, ← Fin.sum_ofFn]
    simp [List.map_ofFn, Function.comp_def]
  have hy : (ay.map (Option.elim · 0 h)).sum = ∑ j : Fin n, h (y j) := by
    rw [list_sum_map_optionElim_mc, hal.filterMap_right, ← Fin.sum_ofFn]
    simp [List.map_ofFn, Function.comp_def]
  rw [← hx, ← hy]
  exact abs_sum_sub_sum_le_zip_dBar_mc hsub hins hal.length_eq

private lemma integral_hmmObs_stationary
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredStochastic R)
    {ν : Measure U} [IsProbabilityMeasure ν]
    {φ : Z × U → Alpha} (hφ : Measurable φ) (h : Alpha → ℝ) (t : ℕ) :
    ∫ ω, h (hmmObs φ ω t) ∂(hmmPathMeasure (stationaryDist R)
        (isProbDist_stationaryDist hR) R hR.isStochasticMatrix ν) =
      ∫ p : Z × U, h (φ p) ∂((probDistToMeasure (stationaryDist R)
        (isProbDist_stationaryDist hR)).prod ν) := by
  let π_meas := probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR)
  let κR := stochasticToKernel R hR.isStochasticMatrix
  let mZ := markovChainLaw π_meas κR
  let mU := Measure.infinitePi fun _ : ℕ ↦ ν
  have hmpZ : MeasurePreserving (TauCeti.Probability.shift Z) mZ mZ :=
    Kernel.Invariant.measurePreserving_shift_markovChainLaw (invariant_stationaryDist_measure hR)
  have hmZ_eval : mZ.map (fun z : ℕ → Z ↦ z t) = π_meas := by
    have heq : (fun z : ℕ → Z ↦ z t) =
        (fun z : ℕ → Z ↦ z 0) ∘ (TauCeti.Probability.shift Z)^[t] := by
      ext z; dsimp; rw [shift_iterate_apply, zero_add]
    rw [heq, ← Measure.map_map (measurable_pi_apply 0) (hmpZ.iterate t).measurable,
      (hmpZ.iterate t).map_eq, TauCeti.Probability.markovChainLaw_map_eval_zero]
  have hmU_eval : mU.map (fun u : ℕ → U ↦ u t) = ν := Measure.infinitePi_map_eval _ t
  let eval_t : (ℕ → Z) × (ℕ → U) → Z × U := Prod.map (fun z ↦ z t) (fun u ↦ u t)
  have heval_meas : Measurable eval_t :=
    (measurable_pi_apply t).prodMap (measurable_pi_apply t)
  have hmap_prod : (mZ.prod mU).map eval_t = π_meas.prod ν := by
    dsimp only [eval_t]
    rw [← Measure.map_prod_map mZ mU (measurable_pi_apply t) (measurable_pi_apply t),
      hmZ_eval, hmU_eval]
  have hh : Measurable h := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hh_meas : Measurable (fun p : Z × U ↦ h (φ p)) := hh.comp hφ
  rw [hmmPathMeasure_def, ← hmap_prod,
    integral_map heval_meas.aemeasurable hh_meas.aestronglyMeasurable]
  rfl

private lemma abs_integral_sub_integral_le_omGammaHMM
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredStochastic R₁) (hR₂ : IsIrredStochastic R₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {h : Alpha → ℝ} (hsub : ∀ a b, |h a - h b| ≤ cSub a b) (hins : ∀ a, |h a| ≤ δ a) :
    |(∫ p : Z₁ × U₁, h (φ₁ p) ∂((probDistToMeasure (stationaryDist R₁)
        (isProbDist_stationaryDist hR₁)).prod ν₁)) -
      (∫ p : Z₂ × U₂, h (φ₂ p) ∂((probDistToMeasure (stationaryDist R₂)
        (isProbDist_stationaryDist hR₂)).prod ν₂))| ≤
      omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ := by
  let _ : Fintype Alpha := Fintype.ofFinite Alpha
  let P₁ := hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)
    R₁ hR₁.isStochasticMatrix ν₁
  let P₂ := hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)
    R₂ hR₂.isStochasticMatrix ν₂
  let E₁ : ℝ := ∫ p : Z₁ × U₁, h (φ₁ p) ∂((probDistToMeasure (stationaryDist R₁)
    (isProbDist_stationaryDist hR₁)).prod ν₁)
  let E₂ : ℝ := ∫ p : Z₂ × U₂, h (φ₂ p) ∂((probDistToMeasure (stationaryDist R₂)
    (isProbDist_stationaryDist hR₂)).prod ν₂)
  have hconv := hmm_om_subadditive_convergence hR₁ hR₂ (ν₁ := ν₁) (ν₂ := ν₂) hφ₁ hφ₂ hcost
  refine ge_of_tendsto hconv.2.2.2.1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hh_meas : Measurable h := fun _ _ ↦ (Set.toFinite _).measurableSet
  have h1_meas : ∀ i : Fin n,
      Measurable (fun ω₁ : (ℕ → Z₁) × (ℕ → U₁) ↦ h (hmmObs φ₁ ω₁ i.1)) :=
    fun i ↦ hh_meas.comp (measurable_hmmObs hφ₁ i.1)
  have h2_meas : ∀ j : Fin n,
      Measurable (fun ω₂ : (ℕ → Z₂) × (ℕ → U₂) ↦ h (hmmObs φ₂ ω₂ j.1)) :=
    fun j ↦ hh_meas.comp (measurable_hmmObs hφ₂ j.1)
  have hint_1 : ∀ i : Fin n,
      Integrable (fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
        h (hmmObs φ₁ ω.1 i.1)) (P₁.prod P₂) := fun i ↦
    Integrable.of_bound ((h1_meas i).comp measurable_fst).aestronglyMeasurable
      (∑ a : Alpha, |h a|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (h a)) (Finset.mem_univ _))
  have hint_2 : ∀ j : Fin n,
      Integrable (fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
        h (hmmObs φ₂ ω.2 j.1)) (P₁.prod P₂) := fun j ↦
    Integrable.of_bound ((h2_meas j).comp measurable_snd).aestronglyMeasurable
      (∑ a : Alpha, |h a|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (h a)) (Finset.mem_univ _))
  have hpair_1 : ∀ i : Fin n,
      ∫ ω, h (hmmObs φ₁ ω.1 i.1) ∂(P₁.prod P₂) = E₁ := fun i ↦ by
    rw [← integral_map measurable_fst.aemeasurable (h1_meas i).aestronglyMeasurable,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact integral_hmmObs_stationary hR₁ hφ₁ h i.1
  have hpair_2 : ∀ j : Fin n,
      ∫ ω, h (hmmObs φ₂ ω.2 j.1) ∂(P₁.prod P₂) = E₂ := fun j ↦ by
    rw [← integral_map measurable_snd.aemeasurable (h2_meas j).aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact integral_hmmObs_stationary hR₂ hφ₂ h j.1
  have hint_sum : ∀ (s : Finset (Fin n))
      (g : Fin n → ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) → ℝ),
      (∀ i ∈ s, Integrable (g i) (P₁.prod P₂)) →
      Integrable (fun ω ↦ ∑ i ∈ s, g i ω) (P₁.prod P₂) ∧
        (∫ ω, (∑ i ∈ s, g i ω) ∂(P₁.prod P₂) = ∑ i ∈ s, ∫ ω, g i ω ∂(P₁.prod P₂)) := by
    intro s g hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ih_s := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      have ha_int := hs a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨ha_int.add ih_s.1, (integral_add ha_int ih_s.1).trans (by rw [ih_s.2])⟩
  have hsum1 := hint_sum Finset.univ (fun i ω ↦ h (hmmObs φ₁ ω.1 i.1)) fun i _ ↦ hint_1 i
  have hsum2 := hint_sum Finset.univ (fun j ω ↦ h (hmmObs φ₂ ω.2 j.1)) fun j _ ↦ hint_2 j
  have hG_int : Integrable (fun ω ↦
      (∑ i : Fin n, h (hmmObs φ₁ ω.1 i.1)) - (∑ j : Fin n, h (hmmObs φ₂ ω.2 j.1)))
      (P₁.prod P₂) := hsum1.1.sub hsum2.1
  have hom_meas : Measurable (fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1)) := by
    change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦ omDistVec cSub δ δ p.1 p.2) ∘
      fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
        ((fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1), (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1)))
    exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
      ((measurable_pi_iff.mpr fun i : Fin n ↦
          (measurable_hmmObs hφ₁ i.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦ (measurable_hmmObs hφ₂ j.1).comp measurable_snd))
  have hom_int : Integrable (fun ω ↦ omDistVec cSub δ δ
      (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1) (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1))
      (P₁.prod P₂) := by
    refine Integrable.of_bound hom_meas.aestronglyMeasurable (maxSubst cSub * n)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [omDistVec_def, Real.norm_of_nonneg (omDissim_nonneg hcost.toIsOMCost _ _)]
    exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn
  have hG_exp : ∫ ω, ((∑ i : Fin n, h (hmmObs φ₁ ω.1 i.1)) -
        (∑ j : Fin n, h (hmmObs φ₂ ω.2 j.1))) ∂(P₁.prod P₂) = (n : ℝ) * (E₁ - E₂) := by
    rw [integral_sub hsum1.1 hsum2.1, hsum1.2, hsum2.2]
    simp_rw [hpair_1, hpair_2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle_mean : |(n : ℝ) * (E₁ - E₂)| ≤ stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ n := by
    rw [← hG_exp, stationaryMeanOMHMM_def, dite_eq_left ⟨hR₁, hR₂⟩]
    calc |∫ ω, ((∑ i : Fin n, h (hmmObs φ₁ ω.1 i.1)) -
            (∑ j : Fin n, h (hmmObs φ₂ ω.2 j.1))) ∂(P₁.prod P₂)|
        ≤ ∫ ω, |(∑ i : Fin n, h (hmmObs φ₁ ω.1 i.1)) -
            (∑ j : Fin n, h (hmmObs φ₂ ω.2 j.1))| ∂(P₁.prod P₂) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) ∂(P₁.prod P₂) :=
          integral_mono hG_int.abs hom_int fun ω ↦
            abs_fin_sum_sub_le_omDistVec_of_test hcost hsub hins _ _
  rw [abs_mul, abs_of_pos hnpos] at hle_mean
  exact (le_div_iff₀' hnpos).mpr hle_mean

private lemma omGammaHMM_le_integral_cSub
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredStochastic R₁) (hR₂ : IsIrredStochastic R₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ ≤
      ∫ p : (Z₁ × U₁) × (Z₂ × U₂), cSub (φ₁ p.1) (φ₂ p.2)
        ∂(((probDistToMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)).prod ν₁).prod
          ((probDistToMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)).prod ν₂)) := by
  let _ : Fintype Alpha := Fintype.ofFinite Alpha
  have h1 := (hmm_om_subadditive_convergence hR₁ hR₂ (ν₁ := ν₁) (ν₂ := ν₂)
    hφ₁ hφ₂ hcost).2.2.1 1 le_rfl
  rw [Nat.cast_one, div_one, stationaryMeanOMHMM_def, dite_eq_left ⟨hR₁, hR₂⟩] at h1
  let P₁ := hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)
    R₁ hR₁.isStochasticMatrix ν₁
  let P₂ := hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)
    R₂ hR₂.isStochasticMatrix ν₂
  have hpt1 : ∀ x y : Fin 1 → Alpha, omDistVec cSub δ δ x y ≤ cSub (x 0) (y 0) := fun x y ↦ by
    have hal : IsAlignment (List.ofFn x) (List.ofFn y) [some (x 0)] [some (y 0)] := by
      rw [isAlignment_iff]
      refine ⟨rfl, fun q hq ↦ by
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
        rw [hq]; simp, by simp [List.ofFn_succ], by simp [List.ofFn_succ]⟩
    rw [omDistVec_def, omDissim_eq_sInf_alignmentCost hcost]
    have hbdd : BddBelow {r : ℝ | ∃ ax ay,
        IsAlignment (List.ofFn x) (List.ofFn y) ax ay ∧ alignmentCost cSub δ ax ay = r} :=
      ⟨0, fun _ ⟨ax, ay, _, h'⟩ ↦ h' ▸ alignmentCost_nonneg hcost ax ay⟩
    exact (csInf_le hbdd ⟨[some (x 0)], [some (y 0)], hal, rfl⟩).trans_eq
      (by simp [alignmentCost_def])
  have hom_meas : Measurable (fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
      omDistVec cSub δ δ (fun i : Fin 1 ↦ hmmObs φ₁ ω.1 i.1)
        (fun j : Fin 1 ↦ hmmObs φ₂ ω.2 j.1)) := by
    change Measurable ((fun p : (Fin 1 → Alpha) × (Fin 1 → Alpha) ↦ omDistVec cSub δ δ p.1 p.2) ∘
      fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
        ((fun i : Fin 1 ↦ hmmObs φ₁ ω.1 i.1), (fun j : Fin 1 ↦ hmmObs φ₂ ω.2 j.1)))
    exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
      ((measurable_pi_iff.mpr fun i : Fin 1 ↦
          (measurable_hmmObs hφ₁ i.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j : Fin 1 ↦ (measurable_hmmObs hφ₂ j.1).comp measurable_snd))
  have hom_int : Integrable (fun ω ↦ omDistVec cSub δ δ
      (fun i : Fin 1 ↦ hmmObs φ₁ ω.1 i.1) (fun j : Fin 1 ↦ hmmObs φ₂ ω.2 j.1))
      (P₁.prod P₂) := by
    refine Integrable.of_bound hom_meas.aestronglyMeasurable (maxSubst cSub * (1 : ℕ))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [omDistVec_def, Real.norm_of_nonneg (omDissim_nonneg hcost.toIsOMCost _ _)]
    exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn
  have hcSub_f : Measurable (fun q : Alpha × Alpha ↦ cSub q.1 q.2) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hcSub_meas : Measurable (fun p : (Z₁ × U₁) × (Z₂ × U₂) ↦ cSub (φ₁ p.1) (φ₂ p.2)) :=
    hcSub_f.comp (hφ₁.prodMap hφ₂)
  let ev₁ : (ℕ → Z₁) × (ℕ → U₁) → Z₁ × U₁ := Prod.map (fun z ↦ z 0) (fun u ↦ u 0)
  let ev₂ : (ℕ → Z₂) × (ℕ → U₂) → Z₂ × U₂ := Prod.map (fun z ↦ z 0) (fun u ↦ u 0)
  have hev₁_meas : Measurable ev₁ := (measurable_pi_apply 0).prodMap (measurable_pi_apply 0)
  have hev₂_meas : Measurable ev₂ := (measurable_pi_apply 0).prodMap (measurable_pi_apply 0)
  have hcSub_pull_int : Integrable (fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
      cSub (φ₁ (ev₁ ω.1)) (φ₂ (ev₂ ω.2))) (P₁.prod P₂) :=
    Integrable.of_bound (hcSub_meas.comp (hev₁_meas.prodMap hev₂_meas)).aestronglyMeasurable
      (∑ p : Alpha × Alpha, |cSub p.1 p.2|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun p : Alpha × Alpha ↦ fun _ ↦ abs_nonneg (cSub p.1 p.2))
          (Finset.mem_univ (φ₁ (ev₁ ω.1), φ₂ (ev₂ ω.2))))
  refine h1.trans ((integral_mono hom_int hcSub_pull_int fun ω ↦ hpt1 _ _).trans_eq ?_)
  have hmap₁ : P₁.map ev₁ =
      (probDistToMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)).prod ν₁ := by
    dsimp only [P₁, ev₁]
    rw [hmmPathMeasure_def,
      ← Measure.map_prod_map _ _ (measurable_pi_apply 0) (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.infinitePi_map_eval]
  have hmap₂ : P₂.map ev₂ =
      (probDistToMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)).prod ν₂ := by
    dsimp only [P₂, ev₂]
    rw [hmmPathMeasure_def,
      ← Measure.map_prod_map _ _ (measurable_pi_apply 0) (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.infinitePi_map_eval]
  have hmap_prod : (P₁.prod P₂).map (Prod.map ev₁ ev₂) =
      ((probDistToMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)).prod ν₁).prod
        ((probDistToMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)).prod ν₂) := by
    rw [← Measure.map_prod_map P₁ P₂ hev₁_meas hev₂_meas, hmap₁, hmap₂]
  rw [← hmap_prod, integral_map (hev₁_meas.prodMap hev₂_meas).aemeasurable
    hcSub_meas.aestronglyMeasurable]
  rfl

private lemma integral_bool_prod_ν {π p₀ : Bool → ℝ} (hπ : IsProbDist π) (hp₀ : IsProbDist p₀)
    (g : Bool × (Bool × Bool) → ℝ) :
    ∫ p : Bool × (Bool × Bool), g p ∂((probDistToMeasure π hπ).prod
        ((probDistToMeasure p₀ hp₀).prod (probDistToMeasure p₀ hp₀))) =
      ∑ z : Bool, ∑ u₁ : Bool, ∑ u₂ : Bool, π z * p₀ u₁ * p₀ u₂ * g (z, (u₁, u₂)) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, Measure.real_def]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u₁ _ ↦
    Finset.sum_congr rfl fun u₂ _ ↦ ?_
  have hsing : ({(z, (u₁, u₂))} : Set (Bool × (Bool × Bool))) =
      ({z} : Set Bool) ×ˢ (({u₁} : Set Bool) ×ˢ ({u₂} : Set Bool)) := by
    ext ⟨a, ⟨b, c⟩⟩; simp
  rw [hsing, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
    probDistToMeasure_apply_singleton_toReal, probDistToMeasure_apply_singleton_toReal,
    probDistToMeasure_apply_singleton_toReal]
  simp [smul_eq_mul, mul_assoc]

private lemma sum_bool_proj₁ {π p₀ : Bool → ℝ} (hp₀ : p₀ true + p₀ false = 1)
    (g : Bool → Bool → ℝ) :
    (∑ z : Bool, ∑ u₁ : Bool, ∑ u₂ : Bool, π z * p₀ u₁ * p₀ u₂ * g z u₁) =
      ∑ z : Bool, ∑ u₁ : Bool, π z * p₀ u₁ * g z u₁ := by
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ ?_
  simp only [Fintype.sum_bool]
  calc π z * p₀ u₁ * p₀ true * g z u₁ + π z * p₀ u₁ * p₀ false * g z u₁
      = π z * p₀ u₁ * (p₀ true + p₀ false) * g z u₁ := by ring
    _ = π z * p₀ u₁ * g z u₁ := by rw [hp₀, mul_one]

private lemma sum_bool_proj₂ {π p₀ : Bool → ℝ} (hp₀ : p₀ true + p₀ false = 1)
    (g : Bool → Bool → ℝ) :
    (∑ z : Bool, ∑ u₁ : Bool, ∑ u₂ : Bool, π z * p₀ u₁ * p₀ u₂ * g z u₂) =
      ∑ z : Bool, ∑ u₂ : Bool, π z * p₀ u₂ * g z u₂ := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  calc (∑ u₁ : Bool, ∑ u₂ : Bool, π z * p₀ u₁ * p₀ u₂ * g z u₂)
      = ∑ u₂ : Bool, ∑ u₁ : Bool, π z * p₀ u₁ * p₀ u₂ * g z u₂ := Finset.sum_comm
    _ = ∑ u₂ : Bool, π z * p₀ u₂ * g z u₂ := Finset.sum_congr rfl fun u₂ _ ↦ by
        simp only [Fintype.sum_bool]
        calc π z * p₀ true * p₀ u₂ * g z u₂ + π z * p₀ false * p₀ u₂ * g z u₂
            = π z * (p₀ true + p₀ false) * p₀ u₂ * g z u₂ := by ring
          _ = π z * p₀ u₂ * g z u₂ := by rw [hp₀, mul_one]

/-- **Joint non-vacuity witness for Section 4**: a concrete non-degenerate `2`-component `2`-channel
noisy HMM mixture with non-constant-row hidden Markov chains `R_0, R_1` on `Bool`
(`\pi_0 = (4/5, 1/5)`, `\pi_1 = (1/5, 4/5)`), independent `10\%` binary flip emission noise
`\nu` on `Bool \times Bool`, `2`-channel observations `(Z \oplus \xi_1, \neg Z \oplus \xi_2)`,
weights `w = (1/2, 1/2)`, channel weights `\lambda = (1/2, 1/2)`, TraMineR channel costs, and
growth sequence `N_n = n + 3` satisfying every hypothesis of
`multichannel_hmm_clustering_consistency`. -/
theorem exists_consistent_multichannel_hmm_witness :
    ∃ (R : Fin 2 → Matrix Bool Bool ℝ) (_ : ∀ k, IsIrredAperiodicStochastic (R k))
      (ν : Measure (Bool × Bool)) (_ : IsProbabilityMeasure ν)
      (φ : Fin 2 → Bool × (Bool × Bool) → (Fin 2 → Bool)) (_ : ∀ k, Measurable (φ k))
      (w : Fin 2 → ℝ) (_ : IsProbDist w) (_ : ∀ k, 0 < w k)
      (lam : Fin 2 → ℝ) (_ : ∀ j, 0 < lam j)
      (cSub : ∀ _ : Fin 2, Bool → Bool → ℝ) (δ : ∀ _ : Fin 2, Bool → ℝ)
      (_ : ∀ j, IsMetricOMCost (cSub j) (δ j) (δ j))
      (N_seq : ℕ → ℕ),
      (∀ k, R k true ≠ R k false) ∧
      (∃ u₁ u₂ : Bool × Bool, u₁ ≠ u₂ ∧ 0 < ν {u₁} ∧ 0 < ν {u₂}) ∧
      (∀ k j, ∃ z u₁ u₂, φ k (z, u₁) j ≠ φ k (z, u₂) j) ∧
      (∀ k j, ∃ z₁ z₂ u, φ k (z₁, u) j ≠ φ k (z₂, u) j) ∧
      IsSeparatedGamma (gammaMatrixMC R ν φ lam cSub δ) ∧
      IsGrowthCondition N_seq := by
  let R0 : Matrix Bool Bool ℝ := Matrix.of fun a b : Bool ↦
    if a then (if b then (9 / 10 : ℝ) else 1 - 9 / 10)
    else (if b then (2 / 5 : ℝ) else 1 - 2 / 5)
  let R1 : Matrix Bool Bool ℝ := Matrix.of fun a b : Bool ↦
    if a then (if b then (3 / 5 : ℝ) else 1 - 3 / 5)
    else (if b then (1 / 10 : ℝ) else 1 - 1 / 10)
  let R : Fin 2 → Matrix Bool Bool ℝ := fun k ↦ if k = 0 then R0 else R1
  have hR0 : IsIrredAperiodicStochastic R0 :=
    bool_two_row_isIrredAperiodic_mc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR1 : IsIrredAperiodicStochastic R1 :=
    bool_two_row_isIrredAperiodic_mc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : ∀ k : Fin 2, IsIrredAperiodicStochastic (R k) := fun k ↦ by
    fin_cases k
    · simpa [R] using hR0
    · simpa [R] using hR1
  have hR_nonconst : ∀ k : Fin 2, R k true ≠ R k false := fun k h ↦ by
    have h1 := congrFun h true
    fin_cases k <;> simp [R, R0, R1] at h1 <;> norm_num at h1
  have hπ0 : stationaryDist R0 = fun b : Bool ↦ if b then (4 / 5 : ℝ) else 1 / 5 :=
    bool_two_row_stationaryDist_mc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hπ1 : stationaryDist R1 = fun b : Bool ↦ if b then (1 / 5 : ℝ) else 4 / 5 :=
    bool_two_row_stationaryDist_mc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p₀ : Bool → ℝ := fun b ↦ if b then 1 / 10 else 9 / 10
  have hp₀ : IsProbDist p₀ := ⟨fun b ↦ by cases b <;> norm_num [p₀], by simp [p₀]; norm_num⟩
  let ν₀ : Measure Bool := probDistToMeasure p₀ hp₀
  let ν : Measure (Bool × Bool) := ν₀.prod ν₀
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_nondirac : ∃ u₁ u₂ : Bool × Bool, u₁ ≠ u₂ ∧ 0 < ν {u₁} ∧ 0 < ν {u₂} := by
    refine ⟨(false, false), (true, true), by decide, ?_, ?_⟩
    · have hs : ({(false, false)} : Set (Bool × Bool)) = ({false} : Set Bool) ×ˢ {false} := by
        ext ⟨a, b⟩; simp
      rw [hs, Measure.prod_prod, ← ENNReal.ofReal_toReal (measure_ne_top ν₀ _),
        probDistToMeasure_apply_singleton_toReal]
      simp [p₀]
    · have hs : ({(true, true)} : Set (Bool × Bool)) = ({true} : Set Bool) ×ˢ {true} := by
        ext ⟨a, b⟩; simp
      rw [hs, Measure.prod_prod, ← ENNReal.ofReal_toReal (measure_ne_top ν₀ _),
        probDistToMeasure_apply_singleton_toReal]
      simp [p₀]
  let φ0 : Bool × (Bool × Bool) → (Fin 2 → Bool) :=
    fun p j ↦ if j = 0 then xor p.1 p.2.1 else xor (!p.1) p.2.2
  let φ : Fin 2 → Bool × (Bool × Bool) → (Fin 2 → Bool) := fun _ ↦ φ0
  have hφ : ∀ k : Fin 2, Measurable (φ k) := fun _ _ _ ↦ (Set.toFinite _).measurableSet
  have hφ_noise : ∀ k j, ∃ z u₁ u₂, φ k (z, u₁) j ≠ φ k (z, u₂) j := fun _ j ↦ by
    fin_cases j
    · exact ⟨false, (false, false), (true, false), by decide⟩
    · exact ⟨false, (false, false), (false, true), by decide⟩
  have hφ_signal : ∀ k j, ∃ z₁ z₂ u, φ k (z₁, u) j ≠ φ k (z₂, u) j := fun _ j ↦ by
    fin_cases j
    · exact ⟨false, true, (false, false), by decide⟩
    · exact ⟨false, true, (false, false), by decide⟩
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hw : IsProbDist w := ⟨fun _ ↦ by norm_num, by simp [w]⟩
  have hw_pos : ∀ k : Fin 2, 0 < w k := fun _ ↦ by norm_num
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hlam : ∀ j : Fin 2, 0 < lam j := fun _ ↦ by norm_num
  let cSub : ∀ _ : Fin 2, Bool → Bool → ℝ := fun _ a b ↦ if a = b then 0 else 2
  let δ : ∀ _ : Fin 2, Bool → ℝ := fun _ _ ↦ 1
  have hcost_ch : ∀ j : Fin 2, IsMetricOMCost (cSub j) (δ j) (δ j) := fun _ ↦
    ⟨⟨fun a b ↦ by dsimp [cSub]; split_ifs <;> norm_num, fun a ↦ by simp [cSub],
      fun a b ↦ by dsimp [cSub]; by_cases h : a = b <;> simp [h, eq_comm],
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
      fun _ ↦ rfl,
      fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [cSub],
      fun a b ↦ by cases a <;> cases b <;> simp [cSub, δ] <;> norm_num,
      fun a b ↦ by cases a <;> cases b <;> simp [cSub, δ],
      fun a b hab ↦ by simp [cSub, hab]⟩
  have hcost_mc := mcOMCost_isMetric hlam hcost_ch
  have hp₀_sum : p₀ true + p₀ false = 1 := by simp [p₀]; norm_num
  have hdiag_bd : ∀ {R_cur : Matrix Bool Bool ℝ} (hR_cur : IsIrredStochastic R_cur)
      {π_cur : Bool → ℝ} (hπ_eq : stationaryDist R_cur = π_cur),
      (∑ z₁ : Bool, ∑ u₁ : Bool, ∑ z₂ : Bool, ∑ u₂ : Bool,
        π_cur z₁ * p₀ u₁ * (π_cur z₂ * p₀ u₂) *
          (if xor z₁ u₁ = xor z₂ u₂ then (0 : ℝ) else 1)) +
      (∑ z₁ : Bool, ∑ u₁ : Bool, ∑ z₂ : Bool, ∑ u₂ : Bool,
        π_cur z₁ * p₀ u₁ * (π_cur z₂ * p₀ u₂) *
          (if xor (!z₁) u₁ = xor (!z₂) u₂ then (0 : ℝ) else 1)) ≤ 481 / 625 →
      omGammaHMM R_cur R_cur ν ν φ0 φ0 (mcSubCost lam cSub) (mcInsCost lam δ) ≤ 481 / 625 := by
    intro R_cur hR_cur π_cur hπ_eq hsum_le
    have hbd := omGammaHMM_le_integral_cSub hR_cur hR_cur (ν₁ := ν) (ν₂ := ν)
      (hφ 0) (hφ 0) hcost_mc
    refine hbd.trans (le_trans (le_of_eq ?_) hsum_le)
    let f₀ : Bool × (Bool × Bool) → Bool × (Bool × Bool) → ℝ :=
      fun p₁ p₂ ↦ if xor p₁.1 p₁.2.1 = xor p₂.1 p₂.2.1 then 0 else 1
    let f₁ : Bool × (Bool × Bool) → Bool × (Bool × Bool) → ℝ :=
      fun p₁ p₂ ↦ if xor (!p₁.1) p₁.2.2 = xor (!p₂.1) p₂.2.2 then 0 else 1
    have hmc_split : ∀ p₁ p₂ : Bool × (Bool × Bool),
        mcSubCost lam cSub (φ 0 p₁) (φ 0 p₂) = f₀ p₁ p₂ + f₁ p₁ p₂ := fun p₁ p₂ ↦ by
      have h0ne : ¬((1 : Fin 2) = 0) := by decide
      simp only [mcSubCost_def, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h0ne,
        lam, cSub, φ, φ0, f₀, f₁]
      have hc0 : (1 / 2 : ℝ) * (if (p₁.1 ^^ p₁.2.1) = (p₂.1 ^^ p₂.2.1) then 0 else 2) =
          if (p₁.1 ^^ p₁.2.1) = (p₂.1 ^^ p₂.2.1) then 0 else 1 := by
        split_ifs <;> norm_num
      have hc1 : (1 / 2 : ℝ) * (if (!p₁.1 ^^ p₁.2.2) = (!p₂.1 ^^ p₂.2.2) then 0 else 2) =
          if (!p₁.1 ^^ p₁.2.2) = (!p₂.1 ^^ p₂.2.2) then 0 else 1 := by
        split_ifs <;> norm_num
      rw [hc0, hc1]
    simp_rw [hmc_split]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    congr 1
    · rw [integral_prod _ Integrable.of_finite]
      have hinner : ∀ p₁ : Bool × (Bool × Bool),
          ∫ p₂ : Bool × (Bool × Bool), f₀ p₁ p₂ ∂((probDistToMeasure (stationaryDist R_cur)
              (isProbDist_stationaryDist hR_cur)).prod ν) =
            ∑ z₂ : Bool, ∑ u₂ : Bool, π_cur z₂ * p₀ u₂ *
              (if xor p₁.1 p₁.2.1 = xor z₂ u₂ then (0 : ℝ) else 1) := fun p₁ ↦ by
        dsimp only [ν, ν₀]
        rw [integral_bool_prod_ν (isProbDist_stationaryDist hR_cur) hp₀]
        simp_rw [hπ_eq]
        exact sum_bool_proj₁ hp₀_sum fun z₂ u₂ ↦
          if xor p₁.1 p₁.2.1 = xor z₂ u₂ then (0 : ℝ) else 1
      simp_rw [hinner]
      dsimp only [ν, ν₀]
      rw [integral_bool_prod_ν (isProbDist_stationaryDist hR_cur) hp₀]
      simp_rw [hπ_eq]
      rw [sum_bool_proj₁ hp₀_sum fun z₁ u₁ ↦ ∑ z₂ : Bool, ∑ u₂ : Bool,
        π_cur z₂ * p₀ u₂ * (if xor z₁ u₁ = xor z₂ u₂ then (0 : ℝ) else 1)]
      refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ ↦ by ring
    · rw [integral_prod _ Integrable.of_finite]
      have hinner : ∀ p₁ : Bool × (Bool × Bool),
          ∫ p₂ : Bool × (Bool × Bool), f₁ p₁ p₂ ∂((probDistToMeasure (stationaryDist R_cur)
              (isProbDist_stationaryDist hR_cur)).prod ν) =
            ∑ z₂ : Bool, ∑ u₂ : Bool, π_cur z₂ * p₀ u₂ *
              (if xor (!p₁.1) p₁.2.2 = xor (!z₂) u₂ then (0 : ℝ) else 1) := fun p₁ ↦ by
        dsimp only [ν, ν₀]
        rw [integral_bool_prod_ν (isProbDist_stationaryDist hR_cur) hp₀]
        simp_rw [hπ_eq]
        exact sum_bool_proj₂ hp₀_sum fun z₂ u₂ ↦
          if xor (!p₁.1) p₁.2.2 = xor (!z₂) u₂ then (0 : ℝ) else 1
      simp_rw [hinner]
      dsimp only [ν, ν₀]
      rw [integral_bool_prod_ν (isProbDist_stationaryDist hR_cur) hp₀]
      simp_rw [hπ_eq]
      rw [sum_bool_proj₂ hp₀_sum fun z₁ u₁ ↦ ∑ z₂ : Bool, ∑ u₂ : Bool,
        π_cur z₂ * p₀ u₂ * (if xor (!z₁) u₁ = xor (!z₂) u₂ then (0 : ℝ) else 1)]
      refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ ↦ by ring
  have hdiag0 : omGammaHMM R0 R0 ν ν φ0 φ0 (mcSubCost lam cSub) (mcInsCost lam δ) ≤ 481 / 625 := by
    refine hdiag_bd hR0.toIsIrredStochastic hπ0 ?_
    simp only [Fintype.sum_bool, p₀]; norm_num
  have hdiag1 : omGammaHMM R1 R1 ν ν φ0 φ0 (mcSubCost lam cSub) (mcInsCost lam δ) ≤ 481 / 625 := by
    refine hdiag_bd hR1.toIsIrredStochastic hπ1 ?_
    simp only [Fintype.sum_bool, p₀]; norm_num
  let hTest : (Fin 2 → Bool) → ℝ := fun x ↦
    (if x 0 then 1 else 0) + (if !x 1 then 1 else 0) - 1
  have hTest_sub : ∀ x y : Fin 2 → Bool, |hTest x - hTest y| ≤ mcSubCost lam cSub x y := by
    intro x y
    simp only [mcSubCost_def, Fin.sum_univ_two, hTest, lam, cSub]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      · simp only [↓reduceIte, Bool.not_true, Bool.not_false,
          Bool.true_eq_false, Bool.false_eq_true]
        norm_num
  have hTest_ins : ∀ x : Fin 2 → Bool, |hTest x| ≤ mcInsCost lam δ x := by
    intro x
    simp only [mcInsCost_def, Fin.sum_univ_two, hTest, lam, δ]
    cases x 0 <;> cases x 1 <;>
      · simp only [↓reduceIte, Bool.not_true, Bool.not_false]
        norm_num
  have hE0 : ∫ p : Bool × (Bool × Bool), hTest (φ0 p)
      ∂((probDistToMeasure (stationaryDist R0)
        (isProbDist_stationaryDist hR0.toIsIrredStochastic)).prod ν) = 12 / 25 := by
    dsimp only [ν, ν₀]
    rw [integral_bool_prod_ν (isProbDist_stationaryDist hR0.toIsIrredStochastic) hp₀]
    simp_rw [hπ0]
    simp only [Fintype.sum_bool, hTest, φ0, p₀]; norm_num
  have hE1 : ∫ p : Bool × (Bool × Bool), hTest (φ0 p)
      ∂((probDistToMeasure (stationaryDist R1)
        (isProbDist_stationaryDist hR1.toIsIrredStochastic)).prod ν) = -(12 / 25) := by
    dsimp only [ν, ν₀]
    rw [integral_bool_prod_ν (isProbDist_stationaryDist hR1.toIsIrredStochastic) hp₀]
    simp_rw [hπ1]
    simp only [Fintype.sum_bool, hTest, φ0, p₀]; norm_num
  have hoff01 : 24 / 25 ≤
      omGammaHMM R0 R1 ν ν φ0 φ0 (mcSubCost lam cSub) (mcInsCost lam δ) := by
    have h := abs_integral_sub_integral_le_omGammaHMM hR0.toIsIrredStochastic
      hR1.toIsIrredStochastic (ν₁ := ν) (ν₂ := ν) (hφ 0) (hφ 1) hcost_mc hTest_sub hTest_ins
    rw [hE0, hE1] at h; norm_num at h; exact h
  have hoff10 : 24 / 25 ≤
      omGammaHMM R1 R0 ν ν φ0 φ0 (mcSubCost lam cSub) (mcInsCost lam δ) := by
    have h := abs_integral_sub_integral_le_omGammaHMM hR1.toIsIrredStochastic
      hR0.toIsIrredStochastic (ν₁ := ν) (ν₂ := ν) (hφ 1) (hφ 0) hcost_mc hTest_sub hTest_ins
    rw [hE1, hE0] at h; norm_num at h; exact h
  let Γ := gammaMatrixMC R ν φ lam cSub δ
  have hgin : gammaIn Γ ≤ 481 / 625 := gammaIn_le_of_forall (by omega) fun k ↦ by
    fin_cases k
    · simpa [Γ, gammaMatrixMC, R, φ] using hdiag0
    · simpa [Γ, gammaMatrixMC, R, φ] using hdiag1
  have hgout : 24 / 25 ≤ gammaOut Γ := le_gammaOut_of_forall (by omega) fun k k' hkk' ↦ by
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk'
    · simpa [Γ, gammaMatrixMC, R, φ] using hoff01
    · simpa [Γ, gammaMatrixMC, R, φ] using hoff10
    · exact absurd rfl hkk'
  have hsep : IsSeparatedGamma Γ := by rw [isSeparatedGamma_iff, separationGap_def]; linarith
  let N_seq : ℕ → ℕ := fun n ↦ n + 3
  have hG : IsGrowthCondition N_seq := by
    refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [N_seq]; omega⟩, ?_⟩
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog' : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using hlog
    have hshift : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have hratio : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).add h3
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn0]
    have hprod := (hlog'.comp hshift).mul hratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [N_seq]; field_simp
  exact ⟨R, hR, ν, hν_prob, φ, hφ, w, hw, hw_pos, lam, hlam, cSub, δ, hcost_ch, N_seq,
    hR_nonconst, hν_nondirac, hφ_noise, hφ_signal, hsep, hG⟩

end MultichannelWitness

end Papers.arxiv_2609_21985
