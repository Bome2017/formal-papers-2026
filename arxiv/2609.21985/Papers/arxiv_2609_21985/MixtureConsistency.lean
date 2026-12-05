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

public import Papers.arxiv_2609_21985.MixtureConsistencyBase

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Consistency of Optimal Matching-Based Clustering for Mixtures of Markov Chains

This module formalizes Section 3 of Ottavio Khalifa, *"Consistency of Optimal Matching-based
Clustering for Mixtures of Markov Chains"* (`arXiv:2609.21985v1`), including uniform exponential
concentration of the empirical OM distance matrix (`lem:uniform`), single-linkage and bracketed
hierarchical clustering consistency (`thm:SL`, `rmk:other-linkages`), PAM one-medoid-per-cluster
recovery and consistency (`lem:kmedoid-one-per-cluster`, `thm:kmedoids`), profile-graph
cluster-number selection and unknown-`K` clustering (`thm:K-selection`, `rmk:unknown-K`), and a
concrete non-degenerate separated mixture witness.

## Main declarations

- `markovCompPMF`, `finiteHorizonMeanGamma`, `condExp_empOMDist_eq_finiteHorizonMeanGamma`:
  length-`n` prefix PMF, finite-horizon mean matrix `\Gamma^{(n)}_{k,k'}`, and conditional-
  expectation identity (`\eqref{eq:Gamma-n}`).
- `cStarMarkov`, `uniform_omDist_concentration`, `tendsto_prob_uniformDistEvent`: uniform
  exponential concentration of `\hat\gamma_n` around `\Gamma^{(n)}` (`lem:uniform`,
  `\eqref{eq:uniform-centered-bound}`).
- `exists_markov_mixture_bias_const`: uniform `O(\sqrt{\log n / n})` within- and between-cluster
  finite-horizon bias bound for Markov mixtures.
- `bracketed_linkage_finite_sample_bound`, `bracketed_linkage_consistency`,
  `single_linkage_finite_sample_bound`, `single_linkage_consistency`: finite-sample and asymptotic
  exact recovery for single linkage and any bracketed HAC linkage (`thm:SL`, `rmk:other-linkages`).
- `pam_one_medoid_per_cluster_on_event`, `pam_finite_sample_bound`, `pam_consistency`:
  one-medoid-per-cluster property and PAM exact-recovery consistency
  (`lem:kmedoid-one-per-cluster`, `thm:kmedoids`).
- `profile_k_selection_finite_sample_bound`, `profile_k_selection_consistency`,
  `unknown_k_hac_consistency`, `unknown_k_pam_consistency`: consistent cluster-number estimation
  `\hat K_{N,n} \to K` and two-stage unknown-`K` clustering consistency (`thm:K-selection`,
  `rmk:unknown-K`).
- `exists_consistent_markov_mixture_witness`: concrete non-degenerate `Fin 2` Markov mixture on
  `Bool` verifying joint non-vacuity of the metric, irreducible-aperiodic, separation, and weight
  hypotheses.

## Source correspondence

- `main.tex` (Section 3 and Section 6.2):
  - `\eqref{eq:Gamma-n}`: `finiteHorizonMeanGamma`, `condExp_empOMDist_eq_finiteHorizonMeanGamma`.
  - `lem:uniform` (`\eqref{eq:uniform-centered-bound}`): `cStarMarkov`,
    `uniform_omDist_concentration`, `tendsto_prob_uniformDistEvent`.
  - `thm:SL` and `rmk:other-linkages`: `single_linkage_finite_sample_bound`,
    `single_linkage_consistency`, `bracketed_linkage_finite_sample_bound`,
    `bracketed_linkage_consistency`.
  - `lem:kmedoid-one-per-cluster` and `thm:kmedoids`: `pam_one_medoid_per_cluster_on_event`,
    `pam_finite_sample_bound`, `pam_consistency`.
  - `thm:K-selection` and `rmk:unknown-K`: `profile_k_selection_finite_sample_bound`,
    `profile_k_selection_consistency`, `unknown_k_hac_consistency`, `unknown_k_pam_consistency`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Markov Mixture Model, Finite-Horizon Means, and Uniform Concentration -/

section MarkovMixtureModel

/-- Length-`n` prefix law (as a `PMF (Fin n → Alpha)`) of a Markov chain with transition matrix `P`
and initial distribution `\mu`. -/
noncomputable def markovCompPMF {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (P : Matrix Alpha Alpha ℝ) (hP : IsStochasticMatrix P)
    (μ : Alpha → ℝ) (hμ : IsProbDist μ) (n : ℕ) : PMF (Fin n → Alpha) :=
  let mP := markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP)
  let πn : (ℕ → Alpha) → (Fin n → Alpha) := fun z i ↦ z i.1
  have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have : IsProbabilityMeasure (mP.map πn) := isProbabilityMeasure_map_of_measurable mP hπn
  (mP.map πn).toPMF

/-- The `toMeasure` of `markovCompPMF` equals the prefix pushforward of `markovChainLaw`. -/
lemma markovCompPMF_toMeasure {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (P : Matrix Alpha Alpha ℝ) (hP : IsStochasticMatrix P)
    (μ : Alpha → ℝ) (hμ : IsProbDist μ) (n : ℕ) :
    (markovCompPMF P hP μ hμ n).toMeasure =
      (markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP)).map
        (fun z : ℕ → Alpha ↦ fun i : Fin n ↦ z i.1) := by
  let mP := markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP)
  let πn : (ℕ → Alpha) → (Fin n → Alpha) := fun z i ↦ z i.1
  have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have : IsProbabilityMeasure (mP.map πn) := isProbabilityMeasure_map_of_measurable mP hπn
  exact Measure.toPMF_toMeasure (μ := mP.map πn)

/-- Finite-horizon mean normalized OM distance `\Gamma^{(n)}_{k,k'}` for Markov mixture
components (`\eqref{eq:Gamma-n}`). -/
noncomputable def finiteHorizonMeanGamma {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsStochasticMatrix (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) (k k' : Fin K) : ℝ :=
  let mP := markovChainLaw (probDistToMeasure (μ k) (hμ k)) (stochasticToKernel (P k) (hP k))
  let mQ := markovChainLaw (probDistToMeasure (μ k') (hμ k')) (stochasticToKernel (P k') (hP k'))
  ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
    omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / (n : ℝ)
    ∂(mP.prod mQ)

/-- Equality between `finiteHorizonMeanGamma` and the expectation under the product of prefix
measures `(markovCompPMF ... k).toMeasure.prod (markovCompPMF ... k').toMeasure`. -/
lemma finiteHorizonMeanGamma_eq_compPMF_integral
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsStochasticMatrix (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) (k k' : Fin K) :
    finiteHorizonMeanGamma P hP μ hμ cSub δ n k k' =
      ∫ p : (Fin n → Alpha) × (Fin n → Alpha), omDistVec cSub δ δ p.1 p.2 / (n : ℝ)
        ∂((markovCompPMF (P k) (hP k) (μ k) (hμ k) n).toMeasure.prod
          (markovCompPMF (P k') (hP k') (μ k') (hμ k') n).toMeasure) := by
  let mP := markovChainLaw (probDistToMeasure (μ k) (hμ k)) (stochasticToKernel (P k) (hP k))
  let mQ := markovChainLaw (probDistToMeasure (μ k') (hμ k')) (stochasticToKernel (P k') (hP k'))
  let πn : (ℕ → Alpha) → (Fin n → Alpha) := fun z i ↦ z i.1
  have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hprod := prod_map_eq_map_prodMap mP mQ hπn hπn
  have hf_meas : Measurable (fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
      omDistVec cSub δ δ p.1 p.2 / (n : ℝ)) := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [markovCompPMF_toMeasure, markovCompPMF_toMeasure, hprod,
    integral_map (hπn.prodMap hπn).aemeasurable hf_meas.aestronglyMeasurable]; rfl

/-- Symmetry of the finite-horizon mean matrix: `\Gamma^{(n)}_{k,k'} = \Gamma^{(n)}_{k',k}`. -/
lemma finiteHorizonMeanGamma_symm {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsStochasticMatrix (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (n : ℕ) (k k' : Fin K) :
    finiteHorizonMeanGamma P hP μ hμ cSub δ n k k' =
      finiteHorizonMeanGamma P hP μ hμ cSub δ n k' k := by
  rw [finiteHorizonMeanGamma_eq_compPMF_integral, finiteHorizonMeanGamma_eq_compPMF_integral]
  let ν₁ := (markovCompPMF (P k) (hP k) (μ k) (hμ k) n).toMeasure
  let ν₂ := (markovCompPMF (P k') (hP k') (μ k') (hμ k') n).toMeasure
  have : IsProbabilityMeasure ν₁ := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure ν₂ := PMF.toMeasure.isProbabilityMeasure _
  have hmp : MeasurePreserving Prod.swap (ν₁.prod ν₂) (ν₂.prod ν₁) := Measure.measurePreserving_swap
  have hf_meas : Measurable (fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
      omDistVec cSub δ δ p.1 p.2 / (n : ℝ)) := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [← hmp.map_eq, integral_map measurable_swap.aemeasurable hf_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [omDistVec_def, omDissim_symm hcost]

/-- Conditional expectation identity (`\eqref{eq:Gamma-n}`): for any `i \neq j` and positive-weight
components `k, k'`, the conditional expectation of `\hat\gamma_n(i, j)` given `Z_i = k, Z_j = k'`
equals `\Gamma^{(n)}_{k, k'}`. -/
theorem condExp_empOMDist_eq_finiteHorizonMeanGamma
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsStochasticMatrix (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ)
    (n : ℕ) {i j : Fin N} (hij : i ≠ j) {k k' : Fin K} (hwk : 0 < w k) (hwk' : 0 < w k') :
    let compPMF := fun ℓ : Fin K ↦ markovCompPMF (P ℓ) (hP ℓ) (μ ℓ) (hμ ℓ) n
    let law := mixtureMeasure N w hw compPMF
    let A : Set (Fin N → Fin K × (Fin n → Alpha)) := {ω | (ω i).1 = k ∧ (ω j).1 = k'}
    (∫ ω in A, empOMDist cSub δ (fun m ↦ (ω m).2) i j ∂law) / law.real A =
      finiteHorizonMeanGamma P hP μ hμ cSub δ n k k' := by
  dsimp only
  let compPMF := fun ℓ : Fin K ↦ markovCompPMF (P ℓ) (hP ℓ) (μ ℓ) (hμ ℓ) n
  let law := mixtureMeasure N w hw compPMF
  let A : Set (Fin N → Fin K × (Fin n → Alpha)) := {ω | (ω i).1 = k ∧ (ω j).1 = k'}
  let ν := (compPMF k).toMeasure.prod (compPMF k').toMeasure
  have : IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure law := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure (compPMF k).toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure (compPMF k').toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure ν := Measure.prod.instIsProbabilityMeasure _ _
  have hlawA : law.real A = w k * w k' := by
    have h1 := prob_pair_given_labels (N := N) w hw compPMF hij k k' Set.univ
    have hA_eq : A = {ω | (ω i).1 = k ∧ (ω j).1 = k' ∧ ((ω i).2, (ω j).2) ∈ Set.univ} := by
      ext ω; simp [A]
    rw [MeasureTheory.measureReal_def, hA_eq, h1, measure_univ, mul_one,
      ENNReal.toReal_ofReal (mul_nonneg hwk.le hwk'.le)]
  have hwk_prod_pos : 0 < w k * w k' := mul_pos hwk hwk'
  rw [hlawA, finiteHorizonMeanGamma_eq_compPMF_integral]
  let φ : (Fin N → Fin K × (Fin n → Alpha)) → (Fin n → Alpha) × (Fin n → Alpha) :=
    fun ω ↦ ((ω i).2, (ω j).2)
  have hφ_meas : Measurable φ := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmap_restr : (law.restrict A).map φ = ENNReal.ofReal (w k * w k') • ν := by
    refine Measure.ext fun E _ ↦ ?_
    have hE_meas : MeasurableSet E := (Set.toFinite _).measurableSet
    rw [Measure.map_apply hφ_meas hE_meas, Measure.restrict_apply (hφ_meas hE_meas),
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hcap : φ ⁻¹' E ∩ A =
        {ω | (ω i).1 = k ∧ (ω j).1 = k' ∧ ((ω i).2, (ω j).2) ∈ E} := by
      ext ω; simp [φ, A]; tauto
    rw [hcap]
    exact prob_pair_given_labels (N := N) w hw compPMF hij k k' E
  have hf_meas : Measurable (fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
      omDistVec cSub δ δ p.1 p.2 / (n : ℝ)) := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hint_eq : (∫ ω in A, empOMDist cSub δ (fun m ↦ (ω m).2) i j ∂law) =
      (w k * w k') * ∫ p, omDistVec cSub δ δ p.1 p.2 / (n : ℝ) ∂ν := by
    have h1 : (∫ ω in A, empOMDist cSub δ (fun m ↦ (ω m).2) i j ∂law) =
        ∫ p, omDistVec cSub δ δ p.1 p.2 / (n : ℝ) ∂((law.restrict A).map φ) := by
      rw [integral_map hφ_meas.aemeasurable hf_meas.aestronglyMeasurable]; rfl
    rw [h1, hmap_restr, integral_smul_measure, ENNReal.toReal_ofReal hwk_prod_pos.le, smul_eq_mul]
  rw [hint_eq, mul_div_cancel_left₀ _ hwk_prod_pos.ne']

/-- Worst-case pairwise mixing constant
`C^\star = \max_{k, k'} 36 M^2 t_{\mathrm{mix}}(P_k \otimes P_{k'})` for a Markov mixture. -/
noncomputable def cStarMarkov {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    {K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (cSub : Alpha → Alpha → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K × Fin K)).Nonempty then
    Finset.univ.sup' h fun p : Fin K × Fin K ↦
      36 * maxSubst cSub ^ 2 *
        (tmix (P p.1 ⊗ₖ P p.2) (prodProbVec (stationaryDist (P p.1)) (stationaryDist (P p.2))) : ℝ)
  else 0

lemma cStarMarkov_ge {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    {K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (cSub : Alpha → Alpha → ℝ) (k k' : Fin K) :
    36 * maxSubst cSub ^ 2 *
      (tmix (P k ⊗ₖ P k') (prodProbVec (stationaryDist (P k)) (stationaryDist (P k'))) : ℝ) ≤
      cStarMarkov P cSub := by
  have hne : (Finset.univ : Finset (Fin K × Fin K)).Nonempty := ⟨(k, k'), Finset.mem_univ _⟩
  simp only [cStarMarkov, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin K × Fin K ↦ 36 * maxSubst cSub ^ 2 *
    (tmix (P p.1 ⊗ₖ P p.2) (prodProbVec (stationaryDist (P p.1)) (stationaryDist (P p.2))) : ℝ))
    (Finset.mem_univ (k, k'))

lemma cStarMarkov_pos {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    {K : ℕ} (hK : 1 ≤ K) {P : Fin K → Matrix Alpha Alpha ℝ}
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    {cSub : Alpha → Alpha → ℝ} (hM : 0 < maxSubst cSub) :
    0 < cStarMarkov P cSub := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hk := isIrredAperiodicStochastic_kronecker (hP k₀) (hP k₀)
  have hst := stationaryDist_kronecker (hP k₀) (hP k₀)
  have ht : (1 : ℝ) ≤
      (tmix (P k₀ ⊗ₖ P k₀) (prodProbVec (stationaryDist (P k₀)) (stationaryDist (P k₀))) : ℝ) := by
    exact_mod_cast (hst ▸ one_le_tmix hk)
  have hsq : 0 < maxSubst cSub ^ 2 := sq_pos_of_pos hM
  exact lt_of_lt_of_le (by nlinarith) (cStarMarkov_ge P cSub k₀ k₀)

private lemma map_prod_fst_punit {Alpha : Type*} [MeasurableSpace Alpha]
    (mP mQ : Measure (ℕ → Alpha)) [IsProbabilityMeasure mP] [IsProbabilityMeasure mQ] :
    (((mP.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (PUnit.unit : PUnit.{1}))).prod
      (mQ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (PUnit.unit : PUnit.{1})))).map
      (Prod.map Prod.fst Prod.fst)) = mP.prod mQ := by
  let uMeas : Measure (ℕ → PUnit.{1}) := Measure.infinitePi fun _ : ℕ ↦ Measure.dirac PUnit.unit
  have hfst : ∀ (m : Measure (ℕ → Alpha)), IsProbabilityMeasure m →
      (m.prod uMeas).map Prod.fst = m := fun m _ ↦ by
    simp only [Measure.map_fst_prod, measure_univ, one_smul]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hpre : Prod.map (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)
      (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha) ⁻¹' (s ×ˢ t) =
      (Prod.fst ⁻¹' s) ×ˢ (Prod.fst ⁻¹' t) := by ext; simp
  rw [Measure.map_apply (measurable_fst.prodMap measurable_fst) (hs.prod ht),
    hpre, Measure.prod_prod, ← Measure.map_apply measurable_fst hs,
    ← Measure.map_apply measurable_fst ht, hfst mP inferInstance, hfst mQ inferInstance]

private lemma markov_pair_concentration_cStar
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K n : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (k k' : Fin K) :
    let compPMF := fun ℓ : Fin K ↦
      markovCompPMF (P ℓ) (hP ℓ).isStochasticMatrix (μ ℓ) (hμ ℓ) n
    ((compPMF k).toMeasure.prod (compPMF k').toMeasure).real
      {p : (Fin n → Alpha) × (Fin n → Alpha) |
        ε < |omDistVec cSub δ δ p.1 p.2 / (n : ℝ) -
          finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k'|} ≤
      2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / cStarMarkov P cSub) := by
  dsimp only
  by_cases hM : maxSubst cSub = 0
  · have hzero_dist : ∀ x y : Fin n → Alpha, omDistVec cSub δ δ x y = 0 := fun x y ↦
      le_antisymm
        (by rw [omDistVec_def]
            have h1 := omDissim_le_maxSubst_mul hcost.toIsOMCost
              (x := List.ofFn x) (y := List.ofFn y) List.length_ofFn List.length_ofFn
            rw [hM, zero_mul] at h1; exact h1)
        (omDissim_nonneg hcost.toIsOMCost _ _)
    have hΓ0 : finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k' =
        0 := by simp [finiteHorizonMeanGamma, hzero_dist]
    have hemp : {p : (Fin n → Alpha) × (Fin n → Alpha) |
        ε < |omDistVec cSub δ δ p.1 p.2 / (n : ℝ) -
          finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k'|} =
        ∅ := by
      ext p; simp [hzero_dist, hΓ0, not_lt.mpr hε.le]
    rw [hemp, measureReal_empty]; positivity
  · have hM_pos : 0 < maxSubst cSub :=
      lt_of_le_of_ne (maxSubst_nonneg hcost.toIsOMCost) (Ne.symm hM)
    let mP := markovChainLaw (probDistToMeasure (μ k) (hμ k))
      (stochasticToKernel (P k) (hP k).isStochasticMatrix)
    let mQ := markovChainLaw (probDistToMeasure (μ k') (hμ k'))
      (stochasticToKernel (P k') (hP k').isStochasticMatrix)
    let πn : (ℕ → Alpha) → (Fin n → Alpha) := fun z i ↦ z i.1
    have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hprod := prod_map_eq_map_prodMap mP mQ hπn hπn
    let E : Set ((Fin n → Alpha) × (Fin n → Alpha)) :=
      {p | ε < |omDistVec cSub δ δ p.1 p.2 / (n : ℝ) -
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k'|}
    rw [markovCompPMF_toMeasure, markovCompPMF_toMeasure, hprod, measureReal_def,
      Measure.map_apply (hπn.prodMap hπn) (Set.toFinite _).measurableSet, ← measureReal_def]
    let P₁ := hmmPathMeasure (μ k) (hμ k) (P k) (hP k).isStochasticMatrix
      (Measure.dirac (PUnit.unit : PUnit.{1}))
    let P₂ := hmmPathMeasure (μ k') (hμ k') (P k') (hP k').isStochasticMatrix
      (Measure.dirac (PUnit.unit : PUnit.{1}))
    have hprod_unit : (P₁.prod P₂).map (Prod.map Prod.fst Prod.fst) = mP.prod mQ :=
      map_prod_fst_punit mP mQ
    have hm_f : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        omDistVec cSub δ δ (πn ω.1) (πn ω.2) / (n : ℝ)) := by
      change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
        omDistVec cSub δ δ p.1 p.2 / (n : ℝ)) ∘ Prod.map πn πn)
      exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet) (hπn.prodMap hπn)
    have hint_eq : (∫ ω', omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω'.1 i.1)
          (fun j : Fin n ↦ hmmObs Prod.fst ω'.2 j.1) / (n : ℝ) ∂(P₁.prod P₂)) =
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k' := by
      have h1 : ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), omDistVec cSub δ δ (πn ω.1) (πn ω.2) / (n : ℝ)
          ∂((P₁.prod P₂).map (Prod.map Prod.fst Prod.fst)) =
          ∫ ω', omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω'.1 i.1)
            (fun j : Fin n ↦ hmmObs Prod.fst ω'.2 j.1) / (n : ℝ) ∂(P₁.prod P₂) := by
        rw [integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
          hm_f.aestronglyMeasurable]; rfl
      rw [← h1, hprod_unit]; rfl
    let S : Set ((ℕ → Alpha) × (ℕ → Alpha)) :=
      {ω | ε ≤ |omDistVec cSub δ δ (πn ω.1) (πn ω.2) / (n : ℝ) -
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k'|}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const (hm_f.sub measurable_const).norm
    have hsub : Prod.map πn πn ⁻¹' E ⊆ S := fun ω hω ↦ by
      simp only [Set.mem_preimage, E, S, Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    refine (MeasureTheory.measureReal_mono hsub).trans ?_
    have hmeas_eq : (mP.prod mQ).real S =
        (P₁.prod P₂).real {ω | ε ≤ |omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω.1 i.1)
          (fun j : Fin n ↦ hmmObs Prod.fst ω.2 j.1) / (n : ℝ) -
          ∫ ω', omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω'.1 i.1)
            (fun j : Fin n ↦ hmmObs Prod.fst ω'.2 j.1) / (n : ℝ) ∂(P₁.prod P₂)|} := by
      rw [← hprod_unit, measureReal_def,
        Measure.map_apply (measurable_fst.prodMap measurable_fst) hS_meas, ← measureReal_def]
      congr 1; ext ω; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hint_eq]; rfl
    rw [hmeas_eq]
    refine (hmm_omDist_concentration_explicit (hP k) (hP k') (hμ k) (hμ k')
      (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1})) (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
      measurable_fst measurable_fst hcost hn hε).trans ?_
    set Ckk' : ℝ := 36 * maxSubst cSub ^ 2 *
      (tmix (P k ⊗ₖ P k') (prodProbVec (stationaryDist (P k)) (stationaryDist (P k'))) : ℝ)
    have hCkk'_pos : 0 < Ckk' := by
      have hk := isIrredAperiodicStochastic_kronecker (hP k) (hP k')
      have hst := stationaryDist_kronecker (hP k) (hP k')
      have ht : (1 : ℝ) ≤
          (tmix (P k ⊗ₖ P k')
            (prodProbVec (stationaryDist (P k)) (stationaryDist (P k'))) : ℝ) := by
        exact_mod_cast (hst ▸ one_le_tmix hk)
      have hsq : 0 < maxSubst cSub ^ 2 := sq_pos_of_pos hM_pos
      dsimp [Ckk']; nlinarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hdiv_le : 2 * ε ^ 2 * (n : ℝ) / cStarMarkov P cSub ≤ 2 * ε ^ 2 * (n : ℝ) / Ckk' :=
      div_le_div_of_nonneg_left (by positivity) hCkk'_pos (cStarMarkov_ge P cSub k k')
    simpa only [neg_mul, neg_div] using neg_le_neg hdiv_le

/-- **Uniform concentration of the empirical OM distance matrix** (`lem:uniform`,
`\eqref{eq:uniform-centered-bound}`): for every `n \ge 1` and `\varepsilon > 0`,
`\mathbb{P}(\mathcal{E}_{N,n}(\varepsilon)^c) \le N^2 \exp(-2 \varepsilon^2 n / C^\star)`. -/
theorem uniform_omDist_concentration
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K n : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let compPMF := fun k : Fin K ↦
      markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
    let Γ_n := finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n
    (mixtureMeasure N w hw compPMF).real (uniformDistEvent cSub δ Γ_n ε)ᶜ ≤
      (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / cStarMarkov P cSub) :=
  uniform_omDist_concentration_of_pair_bounds w hw _ _
    fun k k' ↦ markov_pair_concentration_cStar P hP μ hμ hcost hn hε k k'

/-- Asymptotic uniform concentration (`lem:uniform`): under `IsGrowthCondition`,
`\mathbb{P}(\mathcal{E}_{N_n,n}(\varepsilon)) \to 1` as `n \to \infty`. -/
theorem tendsto_prob_uniformDistEvent
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 1 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      let Γ_n := finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n
      (mixtureMeasure (N_seq n) w hw compPMF).real (uniformDistEvent cSub δ Γ_n ε))
      atTop (𝓝 1) := by
  have hcompl0 : Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      let Γ_n := finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n
      (mixtureMeasure (N_seq n) w hw compPMF).real (uniformDistEvent cSub δ Γ_n ε)ᶜ)
      atTop (𝓝 0) := by
    by_cases hM : maxSubst cSub = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp only
      have hzero_dist : ∀ x y : Fin n → Alpha, omDistVec cSub δ δ x y = 0 := fun x y ↦
        le_antisymm
          (by rw [omDistVec_def]
              have h1 := omDissim_le_maxSubst_mul hcost.toIsOMCost
                (x := List.ofFn x) (y := List.ofFn y) List.length_ofFn List.length_ofFn
              rw [hM, zero_mul] at h1; exact h1)
          (omDissim_nonneg hcost.toIsOMCost _ _)
      have hΓ0 : ∀ k k', finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ
          n k k' = 0 := fun k k' ↦ by simp [finiteHorizonMeanGamma, hzero_dist]
      have huniv : uniformDistEvent (N := N_seq n) (n := n) cSub δ
          (finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n) ε =
          Set.univ := by
        ext ω; simp [uniformDistEvent_def, empOMDist_def, hzero_dist, hΓ0, hε.le]
      simp [huniv]
    · have hM_pos : 0 < maxSubst cSub :=
        lt_of_le_of_ne (maxSubst_nonneg hcost.toIsOMCost) (Ne.symm hM)
      have hC_pos : 0 < cStarMarkov P cSub := cStarMarkov_pos hK hP hM_pos
      have hdecay := tendsto_sq_mul_exp_neg_of_growth hG (c := 2 * ε ^ 2 / cStarMarkov P cSub)
        (by positivity)
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only
      rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
      have hbd := uniform_omDist_concentration (N := N_seq n) P hP μ hμ w hw hcost hn hε
      have hexp_eq : -(2 * ε ^ 2 / cStarMarkov P cSub) * (n : ℝ) =
          -2 * ε ^ 2 * (n : ℝ) / cStarMarkov P cSub := by ring
      simpa [hexp_eq] using hbd
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hcompl0
  rw [sub_zero] at h1
  refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  let compPMF := fun k : Fin K ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
  let law := mixtureMeasure (N_seq n) w hw compPMF
  have : IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure law := Measure.pi.instIsProbabilityMeasure _
  rw [MeasureTheory.probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring

/-- Uniform `O(\sqrt{\log n / n})` finite-horizon bias constant `B \ge 0` for a Markov mixture. -/
theorem exists_markov_mixture_bias_const
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (P : Fin K → Matrix Alpha Alpha ℝ) (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (hcost : IsMetricOMCost cSub δ δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k)) {n : ℕ}, 2 ≤ n →
      (∀ k : Fin K,
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k ≤
          omGamma (P k) (P k) cSub δ + B * Real.sqrt (Real.log n / (n : ℝ))) ∧
      (∀ k k' : Fin K, k ≠ k' →
        omGamma (P k) (P k') cSub δ - B * Real.sqrt (Real.log n / (n : ℝ)) ≤
          finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k') := by
  have hdiag := fun k : Fin K ↦ om_diagonal_rate (hP k) hcost
  choose Bdiag hBdiag_nn hBdiag using hdiag
  have hoff : ∀ p : Fin K × Fin K, ∃ B_p ≥ 0,
      ∀ (μ₁ μ₂ : Alpha → ℝ) (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) {n : ℕ}, 2 ≤ n →
        |(∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω.1 i.1)
              (fun j : Fin n ↦ hmmObs Prod.fst ω.2 j.1)
            ∂((hmmPathMeasure μ₁ hμ₁ (P p.1) (hP p.1).isStochasticMatrix
                (Measure.dirac (PUnit.unit : PUnit.{1}))).prod
              (hmmPathMeasure μ₂ hμ₂ (P p.2) (hP p.2).isStochasticMatrix
                (Measure.dirac (PUnit.unit : PUnit.{1}))))) / (n : ℝ) -
         stationaryMeanOM (P p.1) (P p.2) cSub δ n / (n : ℝ)| ≤
          B_p * Real.sqrt (Real.log n / (n : ℝ)) := by
    intro p
    obtain ⟨B_p, hB_nn, hB⟩ := hmm_initial_law_bias_rate (hP p.1) (hP p.2)
      (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
      (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
      measurable_fst measurable_fst
      (fun n x y ↦ omDistVec cSub δ δ x y) (maxSubst_nonneg hcost.toIsOMCost)
      (fun n x y ↦ ⟨omDissim_nonneg hcost.toIsOMCost _ _,
        by rw [omDistVec_def]
           exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn⟩)
      (fun n x x' y ↦ by simpa [Finset.filter_false] using abs_omDistVec_sub_le hcost x x' y y)
      (fun n x y y' ↦ by simpa [Finset.filter_false] using abs_omDistVec_sub_le hcost x x y y')
    refine ⟨B_p, hB_nn, fun μ₁ μ₂ hμ₁ hμ₂ {n} hn ↦ ?_⟩
    have hst : stationaryMeanOM (P p.1) (P p.2) cSub δ n =
        ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω.1 i.1)
          (fun j : Fin n ↦ hmmObs Prod.fst ω.2 j.1)
          ∂((hmmPathMeasure (stationaryDist (P p.1))
              (isProbDist_stationaryDist (hP p.1).toIsIrredStochastic)
              (P p.1) (hP p.1).isStochasticMatrix (Measure.dirac (PUnit.unit : PUnit.{1}))).prod
            (hmmPathMeasure (stationaryDist (P p.2))
              (isProbDist_stationaryDist (hP p.2).toIsIrredStochastic)
              (P p.2) (hP p.2).isStochasticMatrix (Measure.dirac (PUnit.unit : PUnit.{1})))) := by
      rw [stationaryMeanOM_def, stationaryMeanOMHMM_def,
        dite_eq_left ⟨(hP p.1).toIsIrredStochastic, (hP p.2).toIsIrredStochastic⟩]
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
    dsimp only at h1; rw [← integral_div] at h1
    have hmul : Bdiag k * Real.sqrt (Real.log n / (n : ℝ)) ≤
        B * Real.sqrt (Real.log n / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle_B (Real.sqrt_nonneg _)
    change (∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / (n : ℝ) ∂_) ≤ _
    linarith [(abs_sub_le_iff.mp h1).1]
  · intro k k' _
    have hle_B : Boff (k, k') ≤ B :=
      (Finset.single_le_sum (fun q _ ↦ hBoff_nn q) (Finset.mem_univ (k, k'))).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hBdiag_nn j))
    have h1 := hBoff (k, k') (μ k) (μ k') (hμ k) (hμ k') hn
    let mP := markovChainLaw (probDistToMeasure (μ k) (hμ k))
      (stochasticToKernel (P k) (hP k).isStochasticMatrix)
    let mQ := markovChainLaw (probDistToMeasure (μ k') (hμ k'))
      (stochasticToKernel (P k') (hP k').isStochasticMatrix)
    let P₁ := hmmPathMeasure (μ k) (hμ k) (P k) (hP k).isStochasticMatrix
      (Measure.dirac (PUnit.unit : PUnit.{1}))
    let P₂ := hmmPathMeasure (μ k') (hμ k') (P k') (hP k').isStochasticMatrix
      (Measure.dirac (PUnit.unit : PUnit.{1}))
    have hprod_unit : (P₁.prod P₂).map (Prod.map Prod.fst Prod.fst) = mP.prod mQ :=
      map_prod_fst_punit mP mQ
    let πn : (ℕ → Alpha) → (Fin n → Alpha) := fun z i ↦ z i.1
    have hπn : Measurable πn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hm : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        omDistVec cSub δ δ (πn ω.1) (πn ω.2)) := by
      change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦ omDistVec cSub δ δ p.1 p.2) ∘
        Prod.map πn πn)
      exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet) (hπn.prodMap hπn)
    have hint_eq : (∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω.1 i.1)
          (fun j : Fin n ↦ hmmObs Prod.fst ω.2 j.1) ∂(P₁.prod P₂)) / (n : ℝ) =
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k' := by
      rw [finiteHorizonMeanGamma, integral_div]
      congr 1
      have hmap : ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), omDistVec cSub δ δ (πn ω.1) (πn ω.2)
          ∂((P₁.prod P₂).map (Prod.map Prod.fst Prod.fst)) =
          ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω.1 i.1)
            (fun j : Fin n ↦ hmmObs Prod.fst ω.2 j.1) ∂(P₁.prod P₂) := by
        rw [integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
          hm.aestronglyMeasurable]; rfl
      rw [← hmap, hprod_unit]
    rw [hint_eq] at h1
    have hinf_le : omGamma (P k) (P k') cSub δ ≤ stationaryMeanOM (P k) (P k') cSub δ n / (n : ℝ) :=
      (hmm_om_subadditive_convergence (hP k).toIsIrredStochastic (hP k').toIsIrredStochastic
        (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
        (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
        measurable_fst measurable_fst hcost).2.2.1 n (by omega)
    have hmul : Boff (k, k') * Real.sqrt (Real.log n / (n : ℝ)) ≤
        B * Real.sqrt (Real.log n / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle_B (Real.sqrt_nonneg _)
    linarith [(abs_sub_le_iff.mp h1).2]

end MarkovMixtureModel

/-! ### 2. Main Consistency Theorems for Markov Chain Mixtures (Sections 3.2–3.4) -/

section MainMarkovConsistency

private lemma omGamma_diag_nonneg
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} {P : Fin K → Matrix Alpha Alpha ℝ}
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (k : Fin K) : 0 ≤ omGamma (P k) (P k) cSub δ :=
  (hmm_om_subadditive_convergence (hP k).toIsIrredStochastic (hP k).toIsIrredStochastic
    (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
    (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
    measurable_fst measurable_fst hcost).1

private lemma cStarMarkov_pos_of_isSeparatedGamma
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ)) :
    0 < cStarMarkov P cSub := by
  have hΓ_nn := omGamma_diag_nonneg hP hcost
  have hΓ_le : ∀ k k' : Fin K, omGamma (P k) (P k') cSub δ ≤ maxSubst cSub := fun k k' ↦ by
    have h := (hmm_om_subadditive_convergence (hP k).toIsIrredStochastic
      (hP k').toIsIrredStochastic
      (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
      (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
      measurable_fst measurable_fst hcost).2.1
    rw [Subsingleton.elim (Fintype.ofFinite Alpha) (inferInstance : Fintype Alpha)] at h
    exact h
  exact cStarMarkov_pos (by omega : 1 ≤ K) hP
    (maxSubst_pos_of_isSeparatedGamma hK hsep hΓ_nn hΓ_le)

/-- **Finite-sample bound for any bracketed HAC linkage** (`thm:SL`, `rmk:other-linkages`). -/
theorem bracketed_linkage_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ)) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < cStarMarkov P cSub ∧
      ∀ (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
        (w : Fin K → ℝ) (hw : IsProbDist w) {N n : ℕ} (_ : K ≤ N) (_ : 2 ≤ n)
        {ε : ℝ} (_ : 0 < ε)
        (_ : B * Real.sqrt (Real.log n / (n : ℝ)) + ε <
          separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) / 2)
        (L : (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ)
        (_ : ∀ d : Fin N → Fin N → ℝ, IsBracketedLinkage d (L d)),
        let compPMF := fun k : Fin K ↦
          markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
        (mixtureMeasure N w hw compPMF).real
            {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) L K ≠
              truePartition (fun m ↦ (ω m).1)} ≤
          (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / cStarMarkov P cSub) +
            (K : ℝ) * (1 - minWeight w) ^ N := by
  have hC_pos := cStarMarkov_pos_of_isSeparatedGamma hK P hP hcost hsep
  obtain ⟨B, hB_nn, hBias⟩ := exists_markov_mixture_bias_const P hP cSub δ hcost
  refine ⟨B, hB_nn, hC_pos, fun μ hμ w hw {N n} hKN hn {ε} hε hgap L hL ↦ ?_⟩
  exact generic_bracketed_hac_finite_sample_bound hK hKN hcost w hw
    (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)
    (fun k k' ↦ omGamma (P k) (P k') cSub δ)
    (finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n)
    (omGamma_diag_nonneg hP hcost) (finiteHorizonMeanGamma_symm P _ μ hμ hcost n)
    hB_nn (minWeight_le w) (hBias μ hμ hn).1 (hBias μ hμ hn).2 hgap hε.le
    (uniform_omDist_concentration (N := N) P hP μ hμ w hw hcost (by omega) hε) L hL

/-- **Finite-sample bound for single-linkage clustering** (`thm:SL`). -/
theorem single_linkage_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ)) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < cStarMarkov P cSub ∧
      ∀ (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
        (w : Fin K → ℝ) (hw : IsProbDist w) {N n : ℕ} (_ : K ≤ N) (_ : 2 ≤ n)
        {ε : ℝ} (_ : 0 < ε)
        (_ : B * Real.sqrt (Real.log n / (n : ℝ)) + ε <
          separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) / 2),
        let compPMF := fun k : Fin K ↦
          markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
        (mixtureMeasure N w hw compPMF).real
            {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) singleLinkage K ≠
              truePartition (fun m ↦ (ω m).1)} ≤
          (N : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ) / cStarMarkov P cSub) +
            (K : ℝ) * (1 - minWeight w) ^ N := by
  obtain ⟨B, hB_nn, hC_pos, hbd⟩ := bracketed_linkage_finite_sample_bound hK P hP cSub δ hcost hsep
  exact ⟨B, hB_nn, hC_pos, fun μ hμ w hw {_ _} hKN hn {_} hε hgap ↦
    hbd μ hμ w hw hKN hn hε hgap singleLinkage isBracketedLinkage_singleLinkage⟩

/-- **One medoid per cluster on `\mathcal{E}_{N,n}(r - b_n) \cap \mathcal{W}_N(\delta_0)`**
(`lem:kmedoid-one-per-cluster`). -/
theorem pam_one_medoid_per_cluster_on_event
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {N K n : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {r δ₀ B : ℝ} {N₀ : ℕ}
    (hr_pos : 0 < r)
    (hr_lt : r < minWeight w * separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) / 16)
    (hδ₀ : δ₀ = minWeight w / 2)
    (hN₀ : N₀ = Nat.ceil (16 * (gammaIn (fun k k' ↦ omGamma (P k) (P k') cSub δ) + r) /
      (minWeight w * separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ))))
    (hN : max N₀ K ≤ N) (hB_nn : 0 ≤ B)
    (hBias_in : ∀ k : Fin K,
      finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k ≤
        omGamma (P k) (P k) cSub δ + B * Real.sqrt (Real.log n / (n : ℝ)))
    (hBias_out : ∀ k k' : Fin K, k ≠ k' →
      omGamma (P k) (P k') cSub δ - B * Real.sqrt (Real.log n / (n : ℝ)) ≤
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k')
    (hb_lt : B * Real.sqrt (Real.log n / (n : ℝ)) < r)
    {ω : Fin N → Fin K × (Fin n → Alpha)}
    (hE : ω ∈ uniformDistEvent cSub δ
      (finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n)
      (r - B * Real.sqrt (Real.log n / (n : ℝ))))
    (hW : labelFreqEvent (fun m ↦ (ω m).1) w δ₀)
    {M₀ : Finset (Fin N)} (hM₀ : M₀.card = K) :
    ∀ k : Fin K,
      (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K M₀ ∩
        clusterClass (fun m ↦ (ω m).1) k).card = 1 := by
  let Γ : Fin K → Fin K → ℝ := fun a b ↦ omGamma (P a) (P b) cSub δ
  set b_n : ℝ := B * Real.sqrt (Real.log n / (n : ℝ))
  have hΓ_in_bd : ∀ k : Fin K,
      finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k ≤
        gammaIn Γ + b_n := fun k ↦ (hBias_in k).trans (by linarith [le_gammaIn Γ k])
  have hΓ_out_bd : ∀ k k' : Fin K, k ≠ k' →
      gammaOut Γ - b_n ≤
        finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n k k' :=
    fun k k' hkk' ↦ (by linarith [gammaOut_le Γ hkk'] : gammaOut Γ - b_n ≤ Γ k k' - b_n).trans
      (hBias_out k k' hkk')
  exact one_medoid_per_cluster_of_isOneSwapLocalOpt
    (fun m ↦ (ω m).1) (empOMDist cSub δ (fun m ↦ (ω m).2))
    (finiteHorizonMeanGamma P (fun ℓ ↦ (hP ℓ).isStochasticMatrix) μ hμ cSub δ n) w
    hK (minWeight_pos (by omega) hw_pos) (minWeight_le_half hK hw)
    hsep rfl (gammaIn_nonneg (omGamma_diag_nonneg hP hcost)) hr_pos hr_lt hδ₀ hN₀ hN
    (mul_nonneg hB_nn (Real.sqrt_nonneg _)) hb_lt
    (empOMDist_nonneg hcost _) (empOMDist_self hcost _)
    (fun i j hij ↦ abs_empOMDist_sub_le_of_mem_uniformDistEvent hcost
      (finiteHorizonMeanGamma_symm P _ μ hμ hcost n) hE hij)
    hΓ_in_bd hΓ_out_bd (minWeight_le w) hW (isOneSwapLocalOpt_pamMedoids _ K M₀ hM₀)

/-- **Finite-sample bound for PAM (`K`-medoids)** (`thm:kmedoids`). -/
theorem pam_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
        (w : Fin K → ℝ) (hw : IsProbDist w) (_ : ∀ k, 0 < w k)
        {N n : ℕ} (_ : 2 ≤ n) {r δ₀ : ℝ} {N₀ : ℕ}
        (_ : 0 < r)
        (_ : r < minWeight w * separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) / 16)
        (_ : δ₀ = minWeight w / 2)
        (_ : N₀ = Nat.ceil (16 * (gammaIn (fun k k' ↦ omGamma (P k) (P k') cSub δ) + r) /
          (minWeight w * separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ))))
        (_ : max N₀ K ≤ N)
        (_ : B * Real.sqrt (Real.log n / (n : ℝ)) < r)
        (M₀ : (Fin N → Fin K × (Fin n → Alpha)) → Finset (Fin N))
        (_ : ∀ ω, (M₀ ω).card = K),
        let compPMF := fun k : Fin K ↦
          markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
        (mixtureMeasure N w hw compPMF).real
            {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
              (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ ω)) ≠
                truePartition (fun m ↦ (ω m).1)} ≤
          (N : ℝ) ^ 2 *
            Real.exp (-2 * (r - B * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 * (n : ℝ) /
              cStarMarkov P cSub) +
            2 * (K : ℝ) * Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) := by
  obtain ⟨B, hB_nn, hBias⟩ := exists_markov_mixture_bias_const P hP cSub δ hcost
  refine ⟨B, hB_nn, fun μ hμ w hw hw_pos {N n} hn {r δ₀ N₀} hr_pos hr_lt hδ₀ hN₀ hN hb_lt M₀ hM₀ ↦
    ?_⟩
  exact generic_pam_finite_sample_bound hK hcost w hw
    (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)
    (fun k k' ↦ omGamma (P k) (P k') cSub δ)
    (finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n)
    (omGamma_diag_nonneg hP hcost) (finiteHorizonMeanGamma_symm P _ μ hμ hcost n)
    (minWeight_pos (by omega) hw_pos) hsep hr_pos hr_lt hδ₀ hN₀ hN hB_nn
    (hBias μ hμ hn).1 (hBias μ hμ hn).2 hb_lt
    (uniform_omDist_concentration (N := N) P hP μ hμ w hw hcost (by omega) (by linarith))
    M₀ hM₀

/-- **Finite-sample bound for profile-graph cluster-number selection** (`thm:K-selection`). -/
theorem profile_k_selection_finite_sample_bound
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ)) :
    ∃ B : ℝ, 0 ≤ B ∧ 0 < cStarMarkov P cSub ∧
      ∀ (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
        (w : Fin K → ℝ) (hw : IsProbDist w) {N n : ℕ} (_ : 3 ≤ N) (_ : 2 ≤ n)
        (_ : 2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8) <
          (separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) -
            2 * B * Real.sqrt (Real.log n / (n : ℝ)) -
            2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) *
            (Real.log (N : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4))
        (_ : Real.sqrt (2 * maxSubst cSub * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) <
          separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) -
            2 * B * Real.sqrt (Real.log n / (n : ℝ)) -
            2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8))
        (_ : maxSubst cSub * (Real.log (N : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) <
          separationGap (fun k k' ↦ omGamma (P k) (P k') cSub δ) -
            2 * B * Real.sqrt (Real.log n / (n : ℝ)) -
            2 * (Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)),
        let compPMF := fun k : Fin K ↦
          markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
        (mixtureMeasure N w hw compPMF).real
            {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2))
              (Real.log (N : ℝ) / (n : ℝ)) ≠ K} ≤
          (N : ℝ) ^ 2 *
            Real.exp (-2 * ((Real.log (N : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 8)) ^ 2 * (n : ℝ) /
              cStarMarkov P cSub) +
            (K : ℝ) * ((1 - minWeight w) ^ N + (N : ℝ) * (1 - minWeight w) ^ (N - 1)) := by
  have hC_pos := cStarMarkov_pos_of_isSeparatedGamma hK P hP hcost hsep
  obtain ⟨B, hB_nn, hBias⟩ := exists_markov_mixture_bias_const P hP cSub δ hcost
  refine ⟨B, hB_nn, hC_pos, fun μ hμ w hw {N n} hN3 hn h1 h2 h3 ↦ ?_⟩
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hx_pos : 0 < Real.log (N : ℝ) / (n : ℝ) :=
    div_pos (Real.log_pos (by linarith)) (Nat.cast_pos.mpr (by omega))
  exact generic_profile_k_selection_finite_sample_bound hK hN3 hcost w hw
    (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)
    (fun k k' ↦ omGamma (P k) (P k') cSub δ)
    (finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n)
    (finiteHorizonMeanGamma_symm P _ μ hμ hcost n) (minWeight_le w)
    (hBias μ hμ hn).1 (hBias μ hμ hn).2 h1 h2 h3
    (uniform_omDist_concentration (N := N) P hP μ hμ w hw hcost (by omega)
      (Real.rpow_pos_of_pos hx_pos _))

private lemma markov_asymptotic_suite
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq) :
    (∀ (L : ∀ N, (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ),
      (∀ N d, IsBracketedLinkage d (L N d)) →
      Tendsto (fun n : ℕ ↦
        (mixtureMeasure (N_seq n) w hw
          (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)).real
          {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) (L (N_seq n)) K =
            truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1)) ∧
    (∀ (M₀ : ∀ n, (Fin (N_seq n) → Fin K × (Fin n → Alpha)) → Finset (Fin (N_seq n))),
      (∀ n, K ≤ N_seq n → ∀ ω, (M₀ n ω).card = K) →
      Tendsto (fun n : ℕ ↦
        (mixtureMeasure (N_seq n) w hw
          (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)).real
          {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
            (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ n ω)) =
              truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1)) ∧
    Tendsto (fun n : ℕ ↦
      (mixtureMeasure (N_seq n) w hw
        (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)).real
        {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2))
          (Real.log (N_seq n : ℝ) / (n : ℝ)) = K}) atTop (𝓝 1) := by
  obtain ⟨B, hB_nn, hBias⟩ := exists_markov_mixture_bias_const P hP cSub δ hcost
  have hΓ_nn := omGamma_diag_nonneg hP hcost
  have hC_pos := cStarMarkov_pos_of_isSeparatedGamma hK P hP hcost hsep
  exact generic_asymptotic_clustering_suite hK hcost w hw hw_pos
    (fun n k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)
    (fun k k' ↦ omGamma (P k) (P k') cSub δ) hΓ_nn hsep
    (fun n ↦ finiteHorizonMeanGamma P (fun k ↦ (hP k).isStochasticMatrix) μ hμ cSub δ n)
    (fun n ↦ finiteHorizonMeanGamma_symm P _ μ hμ hcost n)
    hB_nn hC_pos (fun hn ↦ hBias μ hμ hn)
    (fun hn hε ↦ uniform_omDist_concentration P hP μ hμ w hw hcost hn hε) hG

/-- **Consistency of bracketed hierarchical agglomerative clustering** (`rmk:other-linkages`). -/
theorem bracketed_linkage_consistency
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq)
    (L : ∀ N, (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hL : ∀ N d, IsBracketedLinkage d (L N d)) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      (mixtureMeasure (N_seq n) w hw compPMF).real
        {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) (L (N_seq n)) K =
          truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1) :=
  (markov_asymptotic_suite hK P hP μ hμ w hw hw_pos hcost hsep hG).1 L hL

/-- **Consistency of single-linkage clustering** (`thm:SL`). -/
theorem single_linkage_consistency
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      (mixtureMeasure (N_seq n) w hw compPMF).real
        {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) singleLinkage K =
          truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1) :=
  bracketed_linkage_consistency hK P hP μ hμ w hw hw_pos hcost hsep hG
    (fun _ ↦ singleLinkage) (fun _ ↦ isBracketedLinkage_singleLinkage)

/-- **Consistency of PAM (`K`-medoids)** (`thm:kmedoids`). -/
theorem pam_consistency
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq)
    (M₀ : ∀ n, (Fin (N_seq n) → Fin K × (Fin n → Alpha)) → Finset (Fin (N_seq n)))
    (hM₀ : ∀ n, K ≤ N_seq n → ∀ ω, (M₀ n ω).card = K) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      (mixtureMeasure (N_seq n) w hw compPMF).real
        {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
          (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ n ω)) =
            truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1) :=
  (markov_asymptotic_suite hK P hP μ hμ w hw hw_pos hcost hsep hG).2.1 M₀ hM₀

/-- **Consistency of the profile-graph cluster-number estimator `\hat K_{N,n}`**
(`thm:K-selection`). -/
theorem profile_k_selection_consistency
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      (mixtureMeasure (N_seq n) w hw compPMF).real
        {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2))
          (Real.log (N_seq n : ℝ) / (n : ℝ)) = K}) atTop (𝓝 1) :=
  (markov_asymptotic_suite hK P hP μ hμ w hw hw_pos hcost hsep hG).2.2

private lemma tendsto_inter_prob_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ∀ n, Set (Ω n)} (hA_meas : ∀ n, MeasurableSet (A n))
    (hB_meas : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have hcompl0 : Tendsto (fun n ↦ (μ n).real (A n ∩ B n)ᶜ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ (1 - (μ n).real (A n)) + (1 - (μ n).real (B n)))
        atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hA).add
        (tendsto_const_nhds (x := (1 : ℝ)).sub hB)
      simpa [sub_self] using h1
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hsum
    rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg, Set.compl_inter]
    refine (MeasureTheory.measureReal_union_le _ _).trans ?_
    rw [MeasureTheory.probReal_compl_eq_one_sub (hA_meas n),
      MeasureTheory.probReal_compl_eq_one_sub (hB_meas n)]
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hcompl0
  rw [sub_zero] at h1
  refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [MeasureTheory.probReal_compl_eq_one_sub ((hA_meas n).inter (hB_meas n))]; ring

/-- **Two-stage bracketed HAC consistency with unknown `K`** (`rmk:unknown-K`): first compute
`\hat K_{N,n}` from the profile graph, then cut the bracketed HAC dendrogram at `\hat K_{N,n}`. -/
theorem unknown_k_hac_consistency
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq)
    (L : ∀ N, (Fin N → Fin N → ℝ) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hL : ∀ N d, IsBracketedLinkage d (L N d)) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      (mixtureMeasure (N_seq n) w hw compPMF).real
        {ω | let d := empOMDist cSub δ (fun m ↦ (ω m).2)
             let kHat := kHatProfile d (Real.log (N_seq n : ℝ) / (n : ℝ))
             hacPartition d (L (N_seq n)) kHat = truePartition (fun m ↦ (ω m).1)})
      atTop (𝓝 1) := by
  let law : ∀ n, Measure (Fin (N_seq n) → Fin K × (Fin n → Alpha)) := fun n ↦
    mixtureMeasure (N_seq n) w hw
      (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)
  have hprob : ∀ n, IsProbabilityMeasure (law n) := fun n ↦ by
    have : IsProbabilityMeasure (singleSampleMeasure w hw
        (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)) :=
      PMF.toMeasure.isProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  let A : ∀ n, Set (Fin (N_seq n) → Fin K × (Fin n → Alpha)) := fun n ↦
    {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) (Real.log (N_seq n : ℝ) / (n : ℝ)) = K}
  let B : ∀ n, Set (Fin (N_seq n) → Fin K × (Fin n → Alpha)) := fun n ↦
    {ω | hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) (L (N_seq n)) K =
      truePartition (fun m ↦ (ω m).1)}
  have hinter := tendsto_inter_prob_one law (A := A) (B := B)
    (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ ↦ (Set.toFinite _).measurableSet)
    (profile_k_selection_consistency hK P hP μ hμ w hw hw_pos hcost hsep hG)
    (bracketed_linkage_consistency hK P hP μ hμ w hw hw_pos hcost hsep hG L hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinter tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · refine MeasureTheory.measureReal_mono fun ω hω ↦ ?_
    obtain ⟨hA, hB⟩ := hω
    change hacPartition (empOMDist cSub δ (fun m ↦ (ω m).2)) (L (N_seq n))
      (kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) (Real.log (N_seq n : ℝ) / (n : ℝ))) = _
    rw [hA]; exact hB
  · exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Two-stage PAM consistency with unknown `K`** (`rmk:unknown-K`): first compute `\hat K_{N,n}`
from the profile graph, then run PAM with `\hat K_{N,n}` medoids. -/
theorem unknown_k_pam_consistency
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {K : ℕ} (hK : 2 ≤ K) (P : Fin K → Matrix Alpha Alpha ℝ)
    (hP : ∀ k, IsIrredAperiodicStochastic (P k))
    (μ : Fin K → Alpha → ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (w : Fin K → ℝ) (hw : IsProbDist w) (hw_pos : ∀ k, 0 < w k)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    (hsep : IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ))
    {N_seq : ℕ → ℕ} (hG : IsGrowthCondition N_seq)
    (M₀ : ∀ n, ℕ → (Fin (N_seq n) → Fin K × (Fin n → Alpha)) → Finset (Fin (N_seq n)))
    (hM₀ : ∀ n k, k ≤ N_seq n → ∀ ω, (M₀ n k ω).card = k) :
    Tendsto (fun n : ℕ ↦
      let compPMF := fun k : Fin K ↦
        markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n
      (mixtureMeasure (N_seq n) w hw compPMF).real
        {ω | let d := empOMDist cSub δ (fun m ↦ (ω m).2)
             let kHat := kHatProfile d (Real.log (N_seq n : ℝ) / (n : ℝ))
             pamPartition d (pamMedoids d kHat (M₀ n kHat ω)) =
               truePartition (fun m ↦ (ω m).1)}) atTop (𝓝 1) := by
  let law : ∀ n, Measure (Fin (N_seq n) → Fin K × (Fin n → Alpha)) := fun n ↦
    mixtureMeasure (N_seq n) w hw
      (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)
  have hprob : ∀ n, IsProbabilityMeasure (law n) := fun n ↦ by
    have : IsProbabilityMeasure (singleSampleMeasure w hw
        (fun k ↦ markovCompPMF (P k) (hP k).isStochasticMatrix (μ k) (hμ k) n)) :=
      PMF.toMeasure.isProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  let A : ∀ n, Set (Fin (N_seq n) → Fin K × (Fin n → Alpha)) := fun n ↦
    {ω | kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) (Real.log (N_seq n : ℝ) / (n : ℝ)) = K}
  let B : ∀ n, Set (Fin (N_seq n) → Fin K × (Fin n → Alpha)) := fun n ↦
    {ω | pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
      (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2)) K (M₀ n K ω)) =
        truePartition (fun m ↦ (ω m).1)}
  have hinter := tendsto_inter_prob_one law (A := A) (B := B)
    (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ ↦ (Set.toFinite _).measurableSet)
    (profile_k_selection_consistency hK P hP μ hμ w hw hw_pos hcost hsep hG)
    (pam_consistency hK P hP μ hμ w hw hw_pos hcost hsep hG (fun n ↦ M₀ n K)
      (fun n hKN ↦ hM₀ n K hKN))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinter tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · refine MeasureTheory.measureReal_mono fun ω hω ↦ ?_
    obtain ⟨hA, hB⟩ := hω
    change pamPartition (empOMDist cSub δ (fun m ↦ (ω m).2))
      (pamMedoids (empOMDist cSub δ (fun m ↦ (ω m).2))
        (kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) (Real.log (N_seq n : ℝ) / (n : ℝ)))
        (M₀ n (kHatProfile (empOMDist cSub δ (fun m ↦ (ω m).2)) (Real.log (N_seq n : ℝ) / (n : ℝ)))
          ω)) = _
    rw [hA]; exact hB
  · exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end MainMarkovConsistency

/-! ### 3. Concrete Non-Degenerate Separated Markov Mixture Witness -/

section NonVacuityWitness

private lemma bool_two_row_isIrredAperiodic {p q : ℝ}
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
  have hstoch : IsStochasticMatrix P := ⟨hP_nn, hrow⟩
  have hprim : P.IsPrimitive := ⟨hP_nn, 1, Nat.one_pos, fun a b ↦ by simpa using hP_pos a b⟩
  exact ⟨hstoch, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hprim⟩

private lemma bool_two_row_stationaryDist {p q πt πf : ℝ}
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
  have hP := (bool_two_row_isIrredAperiodic hp0 hp1 hq0 hq1).toIsIrredStochastic
  have hπ_prob : IsProbDist π :=
    ⟨fun b ↦ by cases b <;> simp [π, hπt, hπf], by simp [π, hsum]⟩
  have hπ_stat : IsStationaryMeasure P π := by
    ext b; simp only [Matrix.vecMul, dotProduct, P, π, Matrix.of_apply]
    cases b <;> simp <;> nlinarith
  exact (unique_stationaryDist hP hπ_prob hπ_stat).symm

/-- **Joint non-vacuity witness for Section 3**: a concrete non-degenerate `2`-component mixture
of non-constant-row irreducible aperiodic Markov chains on `Bool` (`\pi_0 = (4/5, 1/5)` and
`\pi_1 = (1/5, 4/5)`) with TraMineR metric OM costs
(`c_{\mathrm{sub}}(a, b) = 2 \cdot \mathbf{1}_{a \neq b}`, `\delta \equiv 1`), uniform weights
`w = (1/2, 1/2)`, and growth sequence `N_n = n + 3` satisfying `IsMetricOMCost`,
`IsIrredAperiodicStochastic`, `IsProbDist`, `IsSeparatedGamma`, and `IsGrowthCondition`. -/
theorem exists_consistent_markov_mixture_witness :
    ∃ (P : Fin 2 → Matrix Bool Bool ℝ) (_ : ∀ k, IsIrredAperiodicStochastic (P k))
      (w : Fin 2 → ℝ) (_ : IsProbDist w) (_ : ∀ k, 0 < w k)
      (cSub : Bool → Bool → ℝ) (δ : Bool → ℝ) (_ : IsMetricOMCost cSub δ δ)
      (N_seq : ℕ → ℕ),
      (∀ k, P k true ≠ P k false) ∧
      IsSeparatedGamma (fun k k' ↦ omGamma (P k) (P k') cSub δ) ∧
      IsGrowthCondition N_seq := by
  let P0 : Matrix Bool Bool ℝ := Matrix.of fun a b : Bool ↦
    if a then (if b then (9 / 10 : ℝ) else 1 - 9 / 10)
    else (if b then (2 / 5 : ℝ) else 1 - 2 / 5)
  let P1 : Matrix Bool Bool ℝ := Matrix.of fun a b : Bool ↦
    if a then (if b then (3 / 5 : ℝ) else 1 - 3 / 5)
    else (if b then (1 / 10 : ℝ) else 1 - 1 / 10)
  let P : Fin 2 → Matrix Bool Bool ℝ := fun k ↦ if k = 0 then P0 else P1
  have hP0 : IsIrredAperiodicStochastic P0 :=
    bool_two_row_isIrredAperiodic (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP1 : IsIrredAperiodicStochastic P1 :=
    bool_two_row_isIrredAperiodic (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP : ∀ k : Fin 2, IsIrredAperiodicStochastic (P k) := fun k ↦ by
    fin_cases k
    · simpa [P] using hP0
    · simpa [P] using hP1
  have hP_nonconst : ∀ k : Fin 2, P k true ≠ P k false := fun k h ↦ by
    have h1 := congrFun h true
    fin_cases k <;> simp [P, P0, P1] at h1 <;> norm_num at h1
  have hπ0 : stationaryDist P0 = fun b : Bool ↦ if b then (4 / 5 : ℝ) else 1 / 5 :=
    bool_two_row_stationaryDist (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hπ1 : stationaryDist P1 = fun b : Bool ↦ if b then (1 / 5 : ℝ) else 4 / 5 :=
    bool_two_row_stationaryDist (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hw : IsProbDist w := ⟨fun _ ↦ by norm_num, by simp [w]⟩
  have hw_pos : ∀ k : Fin 2, 0 < w k := fun _ ↦ by norm_num
  let cSub : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 2
  let δ : Bool → ℝ := fun _ ↦ 1
  have hcost : IsMetricOMCost cSub δ δ := by
    refine ⟨⟨fun a b ↦ by dsimp [cSub]; split_ifs <;> norm_num, fun a ↦ by simp [cSub],
      fun a b ↦ by dsimp [cSub]; by_cases h : a = b <;> simp [h, eq_comm],
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
      fun _ ↦ rfl,
      fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [cSub],
      fun a b ↦ by cases a <;> cases b <;> simp [cSub, δ] <;> norm_num,
      fun a b ↦ by cases a <;> cases b <;> simp [cSub, δ],
      fun a b hab ↦ by simp [cSub, hab]⟩
  have hdiag0 : omGamma P0 P0 cSub δ ≤ 16 / 25 := by
    have hbd := (wasserstein_le_omGamma_and_le_prod hP0.toIsIrredStochastic
      hP0.toIsIrredStochastic hcost).2
    rw [hπ0] at hbd
    refine hbd.trans_eq ?_
    simp [cSub]; norm_num
  have hdiag1 : omGamma P1 P1 cSub δ ≤ 16 / 25 := by
    have hbd := (wasserstein_le_omGamma_and_le_prod hP1.toIsIrredStochastic
      hP1.toIsIrredStochastic hcost).2
    rw [hπ1] at hbd
    refine hbd.trans_eq ?_
    simp [cSub]; norm_num
  have hoff_lb : ∀ (Q₁ Q₂ : Matrix Bool Bool ℝ) (hQ₁ : IsIrredStochastic Q₁)
      (hQ₂ : IsIrredStochastic Q₂),
      2 * |stationaryDist Q₁ true - stationaryDist Q₂ true| ≤ omGamma Q₁ Q₂ cSub δ := by
    intro Q₁ Q₂ hQ₁ hQ₂
    have hbd := (wasserstein_le_omGamma_and_le_prod hQ₁ hQ₂ hcost).1
    let emb : Bool → GapAlphabet Bool cSub δ hcost := fun a ↦ ⟨some a⟩
    let μ₁ : Measure (GapAlphabet Bool cSub δ hcost) :=
      Measure.map emb (probDistToMeasure (stationaryDist Q₁) (isProbDist_stationaryDist hQ₁))
    let μ₂ : Measure (GapAlphabet Bool cSub δ hcost) :=
      Measure.map emb (probDistToMeasure (stationaryDist Q₂) (isProbDist_stationaryDist hQ₂))
    let fPos : GapAlphabet Bool cSub δ hcost → ℝ := fun g ↦
      match g.toOption with | some true => 2 | some false => 0 | none => 1
    let fNeg : GapAlphabet Bool cSub δ hcost → ℝ := fun g ↦ -fPos g
    have hfPos : LipschitzWith 1 fPos := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y; rcases x with ⟨a⟩; rcases y with ⟨b⟩
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
        simp [fPos, Real.dist_eq, cSub, δ] <;> norm_num
    have hfNeg : LipschitzWith 1 fNeg := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y; simpa [fNeg, Real.dist_eq, abs_sub_comm] using hfPos.dist_le_mul x y
    have hemb_meas : Measurable emb := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hint_eval : ∀ (Q : Matrix Bool Bool ℝ) (hQ : IsIrredStochastic Q)
        (g : GapAlphabet Bool cSub δ hcost → ℝ),
        ∫ x, g x ∂(Measure.map emb (probDistToMeasure (stationaryDist Q)
          (isProbDist_stationaryDist hQ))) =
        stationaryDist Q true * g ⟨some true⟩ + stationaryDist Q false * g ⟨some false⟩ := by
      intro Q hQ g
      rw [integral_map hemb_meas.aemeasurable (Measurable.of_discrete.aestronglyMeasurable),
        integral_fintype Integrable.of_finite]
      simp [Measure.real_def, smul_eq_mul, emb, add_comm]
    have hle_gamma : ∀ (g : GapAlphabet Bool cSub δ hcost → ℝ), LipschitzWith 1 g →
        ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ ≤ omGamma Q₁ Q₂ cSub δ := by
      intro g hg
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg
        Integrable.of_finite Integrable.of_finite (μ := μ₁) (ν := μ₂)
      have htot := hkr.trans hbd
      have hnn : 0 ≤ omGamma Q₁ Q₂ cSub δ :=
        (hmm_om_subadditive_convergence hQ₁ hQ₂
          (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
          (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
          measurable_fst measurable_fst hcost).1
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp htot
    have h1 := hle_gamma fPos hfPos
    have h2 := hle_gamma fNeg hfNeg
    rw [hint_eval Q₁ hQ₁ fPos, hint_eval Q₂ hQ₂ fPos] at h1
    rw [hint_eval Q₁ hQ₁ fNeg, hint_eval Q₂ hQ₂ fNeg] at h2
    simp only [fPos, fNeg, mul_zero, add_zero, neg_zero] at h1 h2
    cases le_or_gt (stationaryDist Q₁ true) (stationaryDist Q₂ true) with
    | inl hle => rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    | inr hgt => rw [abs_of_pos (sub_pos.mpr hgt)]; linarith
  have hoff01 : 6 / 5 ≤ omGamma P0 P1 cSub δ := by
    have h := hoff_lb P0 P1 hP0.toIsIrredStochastic hP1.toIsIrredStochastic
    rw [hπ0, hπ1] at h; norm_num at h; linarith
  have hoff10 : 6 / 5 ≤ omGamma P1 P0 cSub δ := by
    have h := hoff_lb P1 P0 hP1.toIsIrredStochastic hP0.toIsIrredStochastic
    rw [hπ0, hπ1] at h; norm_num at h; linarith
  let Γ : Fin 2 → Fin 2 → ℝ := fun k k' ↦ omGamma (P k) (P k') cSub δ
  have hgin : gammaIn Γ ≤ 16 / 25 := gammaIn_le_of_forall (by omega) fun k ↦ by
    fin_cases k
    · exact hdiag0
    · exact hdiag1
  have hgout : 6 / 5 ≤ gammaOut Γ := le_gammaOut_of_forall (by omega) fun k k' hkk' ↦ by
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk'
    · exact hoff01
    · exact hoff10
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
  exact ⟨P, hP, w, hw, hw_pos, cSub, δ, hcost, N_seq, hP_nonconst, hsep, hG⟩

end NonVacuityWitness

end Papers.arxiv_2609_21985
