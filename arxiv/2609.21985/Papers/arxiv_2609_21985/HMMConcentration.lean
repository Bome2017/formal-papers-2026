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

public import Papers.arxiv_2609_21985.MarkovStationaryMixing
public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Probability.Ergodic.MarkovErgodic

import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Hidden Markov Model Concentration, Ergodicity, and Initial-Law Absolute Continuity

This module formalizes the augmented Markov chain representation of finite-state Hidden Markov
Models (HMMs), mixing-time equality between augmented product chains and hidden product chains,
Paulin's bounded-difference concentration inequality for HMMs (`\eqref{eq:paulin-generic}`,
`prop:gen-concentration` (ii)), weak mixing and ergodicity of stationary Markov and HMM shifts,
and absolute continuity of arbitrary-initial-law path measures with respect to stationary path
measures.

## Main declarations

- `hmmPathMeasure`, `hmmObs`, `emitProb`, `hmmAugInit`, `hmmAugMatrix`, `hmmAugStat`: HMM path
  measure on `(ℕ → Z) × (ℕ → U)` and augmented Markov chain on `Z × Alpha`.
- `hasLaw_hmmAugChain`, `pow_hmmAugMatrix_eq`, `mixingDist_hmmAugMatrix_kronecker_eq`,
  `tmix_hmmAugMatrix_kronecker_eq`: exact law and mixing-time reduction for augmented HMM chains.
- `paulin_hmm_concentration`, `paulin_hmm_concentration_sep`: Paulin's bounded-difference
  concentration inequalities for pairs of independent HMMs.
- `isWeaklyMixing_shift_markovChainLaw`, `isWeaklyMixing_shift_hmm`, `ergodic_shift_hmm`:
  weak mixing and shift ergodicity under irreducibility and aperiodicity.
- `markovChainLaw_ac_stationary`, `hmmPathMeasure_ac_stationary`: absolute continuity of
  arbitrary-initial-law path measures with respect to stationary path measures.

## Source correspondence

- `main.tex` (Sections 2.2, 2.3, 4, 6.1, and 6.3):
  - `prop:convergence` Step 1 & Step 2: `isWeaklyMixing_shift_markovChainLaw`,
    `markovChainLaw_ac_stationary`.
  - `prop:gen-concentration` (i) & (ii): `ergodic_shift_hmm`, `hmmPathMeasure_ac_stationary`,
    `paulin_hmm_concentration`, `paulin_hmm_concentration_sep`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Hidden Markov Models: Augmented Chain, Mixing Time, and Concentration -/

section HiddenMarkovModels

/-- Joint path measure on `(ℕ → Z) × (ℕ → U)` for a Hidden Markov Model with hidden chain `(μ, R)`
and i.i.d. emission noises with marginal `ν_emit`. -/
noncomputable def hmmPathMeasure
    {Z U : Type*} [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] (μ : Z → ℝ) (hμ : IsProbDist μ) (R : Matrix Z Z ℝ)
    (hR : ProbabilityTheory.IsStochasticMatrix R) (ν_emit : Measure U)
    [IsProbabilityMeasure ν_emit] : Measure ((ℕ → Z) × (ℕ → U)) :=
  (markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel R hR)).prod
    (Measure.infinitePi fun _ : ℕ ↦
      (⟨ν_emit, ‹IsProbabilityMeasure ν_emit›⟩ : {ν : Measure U // IsProbabilityMeasure ν}).1)

lemma hmmPathMeasure_def
    {Z U : Type*} [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] (μ : Z → ℝ) (hμ : IsProbDist μ) (R : Matrix Z Z ℝ)
    (hR : ProbabilityTheory.IsStochasticMatrix R) (ν_emit : Measure U)
    [IsProbabilityMeasure ν_emit] : hmmPathMeasure μ hμ R hR ν_emit =
      (markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel R hR)).prod
        (Measure.infinitePi fun _ : ℕ ↦ ν_emit) := rfl

instance instIsProbabilityMeasureHmmPathMeasure
    {Z U : Type*} [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] (μ : Z → ℝ) (hμ : IsProbDist μ) (R : Matrix Z Z ℝ)
    (hR : ProbabilityTheory.IsStochasticMatrix R) (ν_emit : Measure U)
    [IsProbabilityMeasure ν_emit] :
    IsProbabilityMeasure (hmmPathMeasure μ hμ R hR ν_emit) := by
  rw [hmmPathMeasure_def]; infer_instance

/-- Observed emission sequence `X_t = φ(Z_t, ξ_t)` at time `t`. -/
def hmmObs {Z U Alpha : Type*} (φ : Z × U → Alpha) (ω : (ℕ → Z) × (ℕ → U)) (t : ℕ) : Alpha :=
  φ (ω.1 t, ω.2 t)

lemma hmmObs_def {Z U Alpha : Type*} (φ : Z × U → Alpha) :
    hmmObs φ = fun ω t ↦ φ (ω.1 t, ω.2 t) := rfl

@[simp, grind =] lemma hmmObs_apply {Z U Alpha : Type*} (φ : Z × U → Alpha)
    (ω : (ℕ → Z) × (ℕ → U)) (t : ℕ) : hmmObs φ ω t = φ (ω.1 t, ω.2 t) := rfl

lemma measurable_hmmObs {Z U Alpha : Type*}
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha]
    {φ : Z × U → Alpha} (hφ : Measurable φ) (t : ℕ) :
    Measurable (fun ω : (ℕ → Z) × (ℕ → U) ↦ hmmObs φ ω t) :=
  hφ.comp (((measurable_pi_apply t).comp measurable_fst).prodMk
    ((measurable_pi_apply t).comp measurable_snd))

/-- Single-step emission probability `ℙ(φ(z, ξ) = x)` for `ξ ~ ν_emit`. -/
noncomputable def emitProb {Z U Alpha : Type*} [MeasurableSpace U]
    (φ : Z × U → Alpha) (ν_emit : Measure U) (z : Z) (x : Alpha) : ℝ :=
  ν_emit.real {u : U | φ (z, u) = x}

lemma emitProb_def {Z U Alpha : Type*} [MeasurableSpace U]
    (φ : Z × U → Alpha) (ν_emit : Measure U) (z : Z) (x : Alpha) :
    emitProb φ ν_emit z x = ν_emit.real {u : U | φ (z, u) = x} := rfl

lemma emitProb_nonneg {Z U Alpha : Type*} [MeasurableSpace U]
    (φ : Z × U → Alpha) (ν_emit : Measure U) (z : Z) (x : Alpha) :
    0 ≤ emitProb φ ν_emit z x := measureReal_nonneg

lemma sum_emitProb_eq_one {Z U Alpha : Type*} [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ) (z : Z) :
    ∑ x : Alpha, emitProb φ ν_emit z x = 1 := by
  let S : Alpha → Set U := fun x ↦ {u : U | φ (z, u) = x}
  have hS_meas : ∀ x : Alpha, MeasurableSet (S x) := fun x ↦
    (measurableSet_singleton x).preimage (hφ.comp (measurable_const.prodMk measurable_id))
  have hS_disj : (↑(Finset.univ : Finset Alpha) : Set Alpha).PairwiseDisjoint S :=
    fun x _ y _ hxy ↦ Set.disjoint_left.mpr fun u hx hy ↦ hxy (hx.symm.trans hy)
  have hmeas_sum : ∑ x : Alpha, ν_emit (S x) = 1 := by
    rw [← measure_biUnion_finset hS_disj (fun x _ ↦ hS_meas x),
      show (⋃ x ∈ (Finset.univ : Finset Alpha), S x) = Set.univ from by ext u; simp [S],
      measure_univ]
  simp_rw [emitProb_def, measureReal_def]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν_emit (S x)), hmeas_sum, ENNReal.toReal_one]

/-- Initial joint distribution on `Z × Alpha` of `(Z_0, X_0)`. -/
noncomputable def hmmAugInit {Z U Alpha : Type*} [MeasurableSpace U]
    (μ : Z → ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) : Z × Alpha → ℝ :=
  fun p ↦ μ p.1 * emitProb φ ν_emit p.1 p.2

lemma hmmAugInit_def {Z U Alpha : Type*} [MeasurableSpace U]
    (μ : Z → ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) :
    hmmAugInit μ φ ν_emit = fun p ↦ μ p.1 * emitProb φ ν_emit p.1 p.2 := rfl

@[simp, grind =] lemma hmmAugInit_apply {Z U Alpha : Type*} [MeasurableSpace U]
    (μ : Z → ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) (p : Z × Alpha) :
    hmmAugInit μ φ ν_emit p = μ p.1 * emitProb φ ν_emit p.1 p.2 := rfl

lemma isProbDist_hmmAugInit {Z U Alpha : Type*} [Fintype Z] [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {μ : Z → ℝ} (hμ : IsProbDist μ) {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ) : IsProbDist (hmmAugInit μ φ ν_emit) := by
  refine ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (emitProb_nonneg φ ν_emit p.1 p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hmmAugInit_apply, ← Finset.mul_sum, sum_emitProb_eq_one hφ, mul_one, hμ.sum_eq_one]

/-- Transition matrix on `Z × Alpha` of the augmented Markov chain `(Z_t, X_t)`. -/
noncomputable def hmmAugMatrix {Z U Alpha : Type*} [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) :
    Matrix (Z × Alpha) (Z × Alpha) ℝ :=
  fun p q ↦ R p.1 q.1 * emitProb φ ν_emit q.1 q.2

lemma hmmAugMatrix_def {Z U Alpha : Type*} [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) :
    hmmAugMatrix R φ ν_emit = fun p q ↦ R p.1 q.1 * emitProb φ ν_emit q.1 q.2 := rfl

@[simp, grind =] lemma hmmAugMatrix_apply {Z U Alpha : Type*} [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) (p q : Z × Alpha) :
    hmmAugMatrix R φ ν_emit p q = R p.1 q.1 * emitProb φ ν_emit q.1 q.2 := rfl

theorem isStochasticMatrix_hmmAugMatrix {Z U Alpha : Type*} [Fintype Z] [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : ProbabilityTheory.IsStochasticMatrix R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ) :
    ProbabilityTheory.IsStochasticMatrix (hmmAugMatrix R φ ν_emit) := by
  refine ⟨fun p q ↦ mul_nonneg (hR.1 p.1 q.1) (emitProb_nonneg φ ν_emit q.1 q.2), fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hmmAugMatrix_apply, ← Finset.mul_sum, sum_emitProb_eq_one hφ, mul_one, hR.2 p.1]

/-- Stationary distribution on `Z × Alpha` of the augmented HMM chain. -/
noncomputable def hmmAugStat {Z U Alpha : Type*} [Fintype Z] [Nonempty Z] [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) : Z × Alpha → ℝ :=
  hmmAugInit (stationaryDist R) φ ν_emit

lemma hmmAugStat_def {Z U Alpha : Type*} [Fintype Z] [Nonempty Z] [MeasurableSpace U]
    (R : Matrix Z Z ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U) :
    hmmAugStat R φ ν_emit = hmmAugInit (stationaryDist R) φ ν_emit := rfl

@[simp, grind =] lemma hmmAugStat_apply {Z U Alpha : Type*} [Fintype Z] [Nonempty Z]
    [MeasurableSpace U] (R : Matrix Z Z ℝ) (φ : Z × U → Alpha) (ν_emit : Measure U)
    (p : Z × Alpha) :
    hmmAugStat R φ ν_emit p = stationaryDist R p.1 * emitProb φ ν_emit p.1 p.2 := rfl

theorem isProbDist_hmmAugStat {Z U Alpha : Type*} [Fintype Z] [Nonempty Z] [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredStochastic R) {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ) : IsProbDist (hmmAugStat R φ ν_emit) :=
  isProbDist_hmmAugInit (isProbDist_stationaryDist hR) hφ

theorem isStationaryMeasure_hmmAugStat {Z U Alpha : Type*} [Fintype Z] [Nonempty Z] [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredStochastic R) {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ) :
    IsStationaryMeasure (hmmAugMatrix R φ ν_emit) (hmmAugStat R φ ν_emit) := by
  ext q; simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hmmAugStat_apply,
    hmmAugMatrix_apply]
  have hinner : ∀ z : Z, ∑ x : Alpha,
      stationaryDist R z * emitProb φ ν_emit z x * (R z q.1 * emitProb φ ν_emit q.1 q.2) =
      (stationaryDist R z * R z q.1) * emitProb φ ν_emit q.1 q.2 := fun z ↦ by
    have h1 : (∑ x : Alpha, stationaryDist R z * emitProb φ ν_emit z x *
        (R z q.1 * emitProb φ ν_emit q.1 q.2)) = (stationaryDist R z * R z q.1 *
        emitProb φ ν_emit q.1 q.2) * ∑ x : Alpha, emitProb φ ν_emit z x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, sum_emitProb_eq_one hφ z, mul_one]
  simp_rw [hinner, ← Finset.sum_mul]
  have hstat := congrFun (isStationaryMeasure_stationaryDist hR) q.1
  simp only [Matrix.vecMul, dotProduct] at hstat; rw [hstat]

private lemma infinitePi_const_setOf_forall {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ) (S : Fin (n + 1) → Set U)
    (hS : ∀ i, MeasurableSet (S i)) :
    (Measure.infinitePi fun _ : ℕ ↦ ν) {u : ℕ → U | ∀ i : Fin (n + 1), u i ∈ S i} =
      ∏ i : Fin (n + 1), ν (S i) := by
  let T : ℕ → Set U := fun k ↦ if hk : k < n + 1 then S ⟨k, hk⟩ else Set.univ
  have hT_meas : ∀ k ∈ Finset.range (n + 1), MeasurableSet (T k) := fun k hk ↦ by
    rw [Finset.mem_range] at hk; simp only [T, hk, ↓reduceDIte]; exact hS ⟨k, hk⟩
  have hset : {u : ℕ → U | ∀ i : Fin (n + 1), u i ∈ S i} =
      Set.pi (Finset.range (n + 1)) T := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, T]
    exact ⟨fun h k hk ↦ by simp only [hk, ↓reduceDIte]; exact h ⟨k, hk⟩,
      fun h i ↦ by have hi := h i.1 i.2; simpa only [i.2, ↓reduceDIte] using hi⟩
  rw [hset, Measure.infinitePi_pi _ hT_meas, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [T, i.2, ↓reduceDIte]

/-- The augmented process `t ↦ (Z_t, hmmObs φ ω t)` under `hmmPathMeasure` has exact law
`markovChainLaw` of `hmmAugMatrix`. -/
theorem hasLaw_hmmAugChain
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {μ : Z → ℝ} (hμ : IsProbDist μ) {R : Matrix Z Z ℝ} (hR : ProbabilityTheory.IsStochasticMatrix R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit] {φ : Z × U → Alpha} (hφ : Measurable φ) :
    HasLaw (fun ω : (ℕ → Z) × (ℕ → U) ↦ fun t : ℕ ↦ (ω.1 t, hmmObs φ ω t))
      (markovChainLaw
        (probDistToMeasure (hmmAugInit μ φ ν_emit) (isProbDist_hmmAugInit hμ hφ))
        (stochasticToKernel (hmmAugMatrix R φ ν_emit) (isStochasticMatrix_hmmAugMatrix hR hφ)))
      (hmmPathMeasure μ hμ R hR ν_emit) := by
  let W : ℕ → ((ℕ → Z) × (ℕ → U)) → Z × Alpha := fun t ω ↦ (ω.1 t, hmmObs φ ω t)
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).prodMk (measurable_hmmObs hφ t)
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _
    (fun t ↦ (hW_meas t).aemeasurable)]
  intro n w
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure (fun t ↦ (hW_meas t).aemeasurable)]
  let A : Set (ℕ → Z) := {z : ℕ → Z | ∀ i : Fin (n + 1), z i = (w i).1}
  let S : Fin (n + 1) → Set U := fun i ↦ {u : U | φ ((w i).1, u) = (w i).2}
  let B : Set (ℕ → U) := {u : ℕ → U | ∀ i : Fin (n + 1), u i ∈ S i}
  have hevent : {ω : (ℕ → Z) × (ℕ → U) | ∀ i : Fin (n + 1), W i.1 ω = w i} = A ×ˢ B := by
    ext ⟨z, u⟩; simp only [Set.mem_ofPred_eq, W, hmmObs_apply, Prod.ext_iff, Set.mem_prod, A, B, S]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ by rw [← (h i).1]; exact (h i).2⟩,
      fun ⟨hz, hu⟩ i ↦ ⟨hz i, by rw [hz i]; exact hu i⟩⟩
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    (measurableSet_singleton (w i).2).preimage (hφ.comp (measurable_const.prodMk measurable_id))
  rw [hevent, hmmPathMeasure_def, Measure.prod_prod]
  have hA_eq : (markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel R hR)) A =
      probDistToMeasure μ hμ {(w 0).1} *
        ∏ i : Fin n, stochasticToKernel R hR ((w i.castSucc).1) {(w i.succ).1} := by
    have hpre := Measure.markovChainLaw_prefixLaw_singleton
      (probDistToMeasure μ hμ) (stochasticToKernel R hR) n (fun i ↦ (w i).1)
    rwa [TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun t ↦ (measurable_pi_apply t).aemeasurable)] at hpre
  have hB_eq : (Measure.infinitePi fun _ : ℕ ↦ ν_emit) B =
      ν_emit (S 0) * ∏ i : Fin n, ν_emit (S i.succ) := by
    rw [infinitePi_const_setOf_forall ν_emit n S hS_meas, Fin.prod_univ_succ]
  rw [hA_eq, hB_eq, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  · rw [probDistToMeasure_def, probDistToMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, hmmAugInit_apply, emitProb_def,
      ENNReal.ofReal_mul (hμ.nonneg _), ofReal_measureReal]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top ((stochasticToKernel R hR) _) _),
      ← ENNReal.ofReal_toReal (measure_ne_top ν_emit (S i.succ)),
      ← ENNReal.ofReal_toReal (measure_ne_top
        ((stochasticToKernel (hmmAugMatrix R φ ν_emit) _) _) _),
      stochasticToKernel_apply_singleton_toReal, stochasticToKernel_apply_singleton_toReal,
      hmmAugMatrix_apply, emitProb_def, ENNReal.ofReal_mul (hR.1 _ _), ofReal_measureReal,
      ENNReal.ofReal_toReal (measure_ne_top ν_emit (S i.succ))]

/-- Exact `t`-step matrix power identity for `hmmAugMatrix R φ ν_emit` for all `t ≥ 1`. -/
theorem pow_hmmAugMatrix_eq {Z U Alpha : Type*}
    [Fintype Z] [DecidableEq Z] [Fintype Alpha] [DecidableEq Alpha]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ) (R : Matrix Z Z ℝ)
    {t : ℕ} (ht : 1 ≤ t) (p q : Z × Alpha) :
    (hmmAugMatrix R φ ν_emit ^ t) p q = (R ^ t) p.1 q.1 * emitProb φ ν_emit q.1 q.2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; clear ht
  induction k generalizing p q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k + 1), pow_succ R (k + 1), Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    have hterm : ∀ z : Z, ∑ x : Alpha,
        (hmmAugMatrix R φ ν_emit ^ (k + 1)) p (z, x) * hmmAugMatrix R φ ν_emit (z, x) q =
        ((R ^ (k + 1)) p.1 z * R z q.1) * emitProb φ ν_emit q.1 q.2 := fun z ↦ by
      have h1 : (∑ x : Alpha, (hmmAugMatrix R φ ν_emit ^ (k + 1)) p (z, x) *
          hmmAugMatrix R φ ν_emit (z, x) q) = ((R ^ (k + 1)) p.1 z * R z q.1 *
          emitProb φ ν_emit q.1 q.2) * ∑ x : Alpha, emitProb φ ν_emit z x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ih p (z, x), hmmAugMatrix_apply]; ring
      rw [h1, sum_emitProb_eq_one hφ z, mul_one]
    simp_rw [hterm, ← Finset.sum_mul]

/-- Exact `t`-step mixing-distance equality (`t ≥ 1`) between the parallel product of two
augmented HMM chains and the parallel product of the two underlying Markov chains. -/
theorem mixingDist_hmmAugMatrix_kronecker_eq
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (R₁ : Matrix Z₁ Z₁ ℝ) (R₂ : Matrix Z₂ Z₂ ℝ)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.mixingDist
        (hmmAugMatrix R₁ φ₁ ν₁ ⊗ₖ hmmAugMatrix R₂ φ₂ ν₂)
        (prodProbVec (hmmAugStat R₁ φ₁ ν₁) (hmmAugStat R₂ φ₂ ν₂)) t =
      ProbabilityTheory.mixingDist
        (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) t := by
  have htv : ∀ (p₁ : Z₁ × Alpha) (p₂ : Z₂ × Alpha),
      tvDistVec (fun q : (Z₁ × Alpha) × (Z₂ × Alpha) ↦
          ((hmmAugMatrix R₁ φ₁ ν₁ ⊗ₖ hmmAugMatrix R₂ φ₂ ν₂) ^ t) (p₁, p₂) q)
        (prodProbVec (hmmAugStat R₁ φ₁ ν₁) (hmmAugStat R₂ φ₂ ν₂)) =
      tvDistVec (fun z : Z₁ × Z₂ ↦ ((R₁ ⊗ₖ R₂) ^ t) (p₁.1, p₂.1) z)
        (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) := fun p₁ p₂ ↦ by
    rw [tvDistVec_apply, tvDistVec_apply]; congr 1; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    have hpt : ∀ x₁ x₂ : Alpha,
        |((hmmAugMatrix R₁ φ₁ ν₁ ⊗ₖ hmmAugMatrix R₂ φ₂ ν₂) ^ t) (p₁, p₂) ((z₁, x₁), (z₂, x₂)) -
          prodProbVec (hmmAugStat R₁ φ₁ ν₁) (hmmAugStat R₂ φ₂ ν₂) ((z₁, x₁), (z₂, x₂))| =
        |((R₁ ⊗ₖ R₂) ^ t) (p₁.1, p₂.1) (z₁, z₂) -
          prodProbVec (stationaryDist R₁) (stationaryDist R₂) (z₁, z₂)| *
          (emitProb φ₁ ν₁ z₁ x₁ * emitProb φ₂ ν₂ z₂ x₂) := fun x₁ x₂ ↦ by
      rw [kronecker_pow, kronecker_pow, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
        pow_hmmAugMatrix_eq hφ₁ R₁ ht p₁ (z₁, x₁), pow_hmmAugMatrix_eq hφ₂ R₂ ht p₂ (z₂, x₂)]
      simp only [prodProbVec_apply, hmmAugStat_apply]
      rw [show (R₁ ^ t) p₁.1 z₁ * emitProb φ₁ ν₁ z₁ x₁ *
            ((R₂ ^ t) p₂.1 z₂ * emitProb φ₂ ν₂ z₂ x₂) -
            stationaryDist R₁ z₁ * emitProb φ₁ ν₁ z₁ x₁ *
            (stationaryDist R₂ z₂ * emitProb φ₂ ν₂ z₂ x₂) =
            ((R₁ ^ t) p₁.1 z₁ * (R₂ ^ t) p₂.1 z₂ - stationaryDist R₁ z₁ * stationaryDist R₂ z₂) *
            (emitProb φ₁ ν₁ z₁ x₁ * emitProb φ₂ ν₂ z₂ x₂) from by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (emitProb_nonneg φ₁ ν₁ z₁ x₁)
          (emitProb_nonneg φ₂ ν₂ z₂ x₂))]
    simp_rw [hpt, ← Finset.mul_sum, sum_emitProb_eq_one hφ₂ z₂, mul_one,
      sum_emitProb_eq_one hφ₁ z₁, mul_one]
  obtain ⟨x₀⟩ := ‹Nonempty Alpha›
  refine le_antisymm ?_ ?_
  · rw [mixingDist_le_iff (mixingDist_nonneg _ _ _)]
    rintro ⟨p₁, p₂⟩; rw [htv p₁ p₂]; exact tvDistVec_pow_le_mixingDist _ _ t (p₁.1, p₂.1)
  · rw [mixingDist_le_iff (mixingDist_nonneg _ _ _)]
    rintro ⟨z₁, z₂⟩; rw [← htv (z₁, x₀) (z₂, x₀)]
    exact tvDistVec_pow_le_mixingDist _ _ t ((z₁, x₀), (z₂, x₀))

theorem tmix_hmmAugMatrix_kronecker_eq
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (R₁ : Matrix Z₁ Z₁ ℝ) (R₂ : Matrix Z₂ Z₂ ℝ)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    tmix (hmmAugMatrix R₁ φ₁ ν₁ ⊗ₖ hmmAugMatrix R₂ φ₂ ν₂)
        (prodProbVec (hmmAugStat R₁ φ₁ ν₁) (hmmAugStat R₂ φ₂ ν₂)) =
      tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) := by
  simp only [tmix_def]; congr 1; ext t
  exact and_congr_right fun ht ↦ by rw [mixingDist_hmmAugMatrix_kronecker_eq R₁ R₂ hφ₁ hφ₂ ht]

/-- **Paulin's concentration inequality for two independent Hidden Markov Models**. -/
theorem paulin_hmm_concentration
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha] [Nonempty Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredAperiodicStochastic R₁) (hR₂ : IsIrredAperiodicStochastic R₂)
    {μ₁ : Z₁ → ℝ} {μ₂ : Z₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {n : ℕ} {f : (Fin n → Alpha) → (Fin n → Alpha) → ℝ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ x x' y y' : Fin n → Alpha, ∀ i : Fin n,
      (∀ j, j ≠ i → x j = x' j ∧ y j = y' j) → |f x y - f x' y'| ≤ c i)
    {s : ℝ} (hs : 0 < s) :
    let P₁ := hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁
    let P₂ := hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂
    let P := P₁.prod P₂
    P.real {ω | s ≤ |f (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1) -
      ∫ ω', f (fun i ↦ hmmObs φ₁ ω'.1 i.1) (fun i ↦ hmmObs φ₂ ω'.2 i.1) ∂P|} ≤
      2 * Real.exp (-2 * s ^ 2 / (9 *
        (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ) *
        ∑ i, c i ^ 2)) := by
  classical
  have := Fintype.ofFinite Alpha
  intro P₁ P₂ P
  let A₁ := hmmAugMatrix R₁ φ₁ ν₁; let A₂ := hmmAugMatrix R₂ φ₂ ν₂; let A := A₁ ⊗ₖ A₂
  have hA₁ := isStochasticMatrix_hmmAugMatrix (ν_emit := ν₁) hR₁.isStochasticMatrix hφ₁
  have hA₂ := isStochasticMatrix_hmmAugMatrix (ν_emit := ν₂) hR₂.isStochasticMatrix hφ₂
  have hA := isStochasticMatrix_kronecker hA₁ hA₂
  let μ₁_aug := hmmAugInit μ₁ φ₁ ν₁; let μ₂_aug := hmmAugInit μ₂ φ₂ ν₂
  have hμ₁_aug := isProbDist_hmmAugInit (ν_emit := ν₁) hμ₁ hφ₁
  have hμ₂_aug := isProbDist_hmmAugInit (ν_emit := ν₂) hμ₂ hφ₂
  let ν_aug := (probDistToMeasure μ₁_aug hμ₁_aug).prod (probDistToMeasure μ₂_aug hμ₂_aug)
  let κ_aug := stochasticToKernel A hA; let P_aug := markovChainLaw ν_aug κ_aug
  let Ψ₁ : (ℕ → Z₁) × (ℕ → U₁) → ℕ → Z₁ × Alpha := fun ω₁ t ↦ (ω₁.1 t, hmmObs φ₁ ω₁ t)
  let Ψ₂ : (ℕ → Z₂) × (ℕ → U₂) → ℕ → Z₂ × Alpha := fun ω₂ t ↦ (ω₂.1 t, hmmObs φ₂ ω₂ t)
  have hΨ₁_meas : Measurable Ψ₁ := measurable_pi_iff.mpr fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).prodMk (measurable_hmmObs hφ₁ t)
  have hΨ₂_meas : Measurable Ψ₂ := measurable_pi_iff.mpr fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).prodMk (measurable_hmmObs hφ₂ t)
  let zip : (ℕ → Z₁ × Alpha) × (ℕ → Z₂ × Alpha) → ℕ → (Z₁ × Alpha) × (Z₂ × Alpha) :=
    fun p t ↦ (p.1 t, p.2 t)
  have hzip_meas : Measurable zip := by fun_prop
  let Ψ := zip ∘ Prod.map Ψ₁ Ψ₂
  have hΨ_meas : Measurable Ψ := hzip_meas.comp (hΨ₁_meas.prodMap hΨ₂_meas)
  have hΨ_map : P.map Ψ = P_aug := by
    have hzip_eq :
        zip = fun ω : (ℕ → Z₁ × Alpha) × (ℕ → Z₂ × Alpha) ↦ fun t ↦ (ω.1 t, ω.2 t) := rfl
    rw [← Measure.map_map hzip_meas (hΨ₁_meas.prodMap hΨ₂_meas),
      ← Measure.map_prod_map P₁ P₂ hΨ₁_meas hΨ₂_meas,
      (hasLaw_hmmAugChain (ν_emit := ν₁) hμ₁ hR₁.isStochasticMatrix hφ₁).map_eq,
      (hasLaw_hmmAugChain (ν_emit := ν₂) hμ₂ hR₂.isStochasticMatrix hφ₂).map_eq, hzip_eq,
      (hasLaw_prod_markovChainLaw hA₁ hA₂ hμ₁_aug hμ₂_aug).map_eq]
  let g : (Fin n → (Z₁ × Alpha) × (Z₂ × Alpha)) → ℝ :=
    fun w ↦ f (fun i ↦ (w i).1.2) (fun i ↦ (w i).2.2)
  have hg_meas : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hg_bd : ∀ w w' : Fin n → (Z₁ × Alpha) × (Z₂ × Alpha), ∀ i : Fin n,
      (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i := fun w w' i hdiff ↦
    hbd (fun k ↦ (w k).1.2) (fun k ↦ (w' k).1.2) (fun k ↦ (w k).2.2) (fun k ↦ (w' k).2.2)
      i fun j hj ↦ ⟨congrArg (fun p : (Z₁ × Alpha) × (Z₂ × Alpha) ↦ p.1.2) (hdiff j hj),
        congrArg (fun p : (Z₁ × Alpha) × (Z₂ × Alpha) ↦ p.2.2) (hdiff j hj)⟩
  have hproj_meas :
      Measurable (fun η : ℕ → (Z₁ × Alpha) × (Z₂ × Alpha) ↦ fun i : Fin n ↦ η i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hg_proj :
      Measurable (fun η' : ℕ → (Z₁ × Alpha) × (Z₂ × Alpha) ↦ g (fun i ↦ η' i.1)) :=
    hg_meas.comp hproj_meas
  have hint_eq : ∫ ω', f (fun i ↦ hmmObs φ₁ ω'.1 i.1) (fun i ↦ hmmObs φ₂ ω'.2 i.1) ∂P =
      ∫ η', g (fun i ↦ η' i.1) ∂P_aug := by
    rw [← hΨ_map, integral_map hΨ_meas.aemeasurable hg_proj.aestronglyMeasurable]; rfl
  let E : Set (ℕ → (Z₁ × Alpha) × (Z₂ × Alpha)) :=
    {η | s ≤ |g (fun i ↦ η i.1) - ∫ η', g (fun i ↦ η' i.1) ∂P_aug|}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hg_proj.sub measurable_const))
  have hprob_eq : P.real {ω | s ≤ |f (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1) -
      ∫ ω', f (fun i ↦ hmmObs φ₁ ω'.1 i.1) (fun i ↦ hmmObs φ₂ ω'.2 i.1) ∂P|} =
      P_aug.real E := by
    have hpre : {ω | s ≤ |f (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1) -
        ∫ ω', f (fun i ↦ hmmObs φ₁ ω'.1 i.1) (fun i ↦ hmmObs φ₂ ω'.2 i.1) ∂P|} = Ψ ⁻¹' E := by
      rw [hint_eq]; rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hΨ_meas hE_meas, hΨ_map]; rfl
  rw [hprob_eq]
  by_cases hc_zero : ∑ i : Fin n, c i ^ 2 = 0
  · rw [markovChainLaw_measureReal_abs_sub_integral_ge_le_of_sum_sq_eq_zero _ _ hg_bd hc_zero hs]
    positivity
  · have hc_pos : 0 < ∑ i : Fin n, c i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)) (Ne.symm hc_zero)
    have hR₁₂ := isIrredAperiodicStochastic_kronecker hR₁ hR₂
    have ht_pos : 0 < tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) := by
      have h1 := one_le_tmix hR₁₂; rwa [stationaryDist_kronecker hR₁ hR₂] at h1
    have hmix_le : ProbabilityTheory.mixingDist A
        (prodProbVec (hmmAugStat R₁ φ₁ ν₁) (hmmAugStat R₂ φ₂ ν₂))
        (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂))) ≤ 1 / 4 := by
      rw [mixingDist_hmmAugMatrix_kronecker_eq R₁ R₂ hφ₁ hφ₂ ht_pos]
      have h2 := mixingDist_tmix_le hR₁₂; rwa [stationaryDist_kronecker hR₁ hR₂] at h2
    exact markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingDist_le_quarter
      ν_aug κ_aug (stochasticToKernel_apply_singleton_toReal A hA)
      ht_pos hmix_le hc hg_bd hs.le hc_pos

/-- Separate-coordinate bounded-difference variant of `paulin_hmm_concentration`. -/
theorem paulin_hmm_concentration_sep
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha] [Nonempty Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredAperiodicStochastic R₁) (hR₂ : IsIrredAperiodicStochastic R₂)
    {μ₁ : Z₁ → ℝ} {μ₂ : Z₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {n : ℕ} {f : (Fin n → Alpha) → (Fin n → Alpha) → ℝ} {c₁ c₂ : Fin n → ℝ}
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ i, 0 ≤ c₂ i)
    (hbd₁ : ∀ x x' y : Fin n → Alpha, ∀ i : Fin n,
      (∀ j, j ≠ i → x j = x' j) → |f x y - f x' y| ≤ c₁ i)
    (hbd₂ : ∀ x y y' : Fin n → Alpha, ∀ i : Fin n,
      (∀ j, j ≠ i → y j = y' j) → |f x y - f x y'| ≤ c₂ i)
    {s : ℝ} (hs : 0 < s) :
    let P₁ := hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁
    let P₂ := hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂
    let P := P₁.prod P₂
    P.real {ω | s ≤ |f (fun i ↦ hmmObs φ₁ ω.1 i.1) (fun i ↦ hmmObs φ₂ ω.2 i.1) -
      ∫ ω', f (fun i ↦ hmmObs φ₁ ω'.1 i.1) (fun i ↦ hmmObs φ₂ ω'.2 i.1) ∂P|} ≤
      2 * Real.exp (-2 * s ^ 2 / (9 *
        (tmix (R₁ ⊗ₖ R₂) (prodProbVec (stationaryDist R₁) (stationaryDist R₂)) : ℝ) *
        ∑ i, (c₁ i + c₂ i) ^ 2)) := by
  refine paulin_hmm_concentration hR₁ hR₂ hμ₁ hμ₂ hφ₁ hφ₂
    (fun i ↦ add_nonneg (hc₁ i) (hc₂ i)) (fun x x' y y' i hdiff ↦ ?_) hs
  calc |f x y - f x' y'|
      = |(f x y - f x' y) + (f x' y - f x' y')| := by ring_nf
    _ ≤ |f x y - f x' y| + |f x' y - f x' y'| := abs_add_le _ _
    _ ≤ c₁ i + c₂ i :=
        add_le_add (hbd₁ x x' y i fun j hj ↦ (hdiff j hj).1)
          (hbd₂ x' y y' i fun j hj ↦ (hdiff j hj).2)

end HiddenMarkovModels

/-! ### 2. Shift Ergodicity and Initial-Law Absolute Continuity -/

section ErgodicityAndAbsoluteContinuity

theorem isWeaklyMixing_shift_markovChainLaw
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {R : Matrix V V ℝ} (hR : IsIrredAperiodicStochastic R) :
    MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift V)
      (markovChainLaw
        (probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR.toIsIrredStochastic))
        (stochasticToKernel R hR.isStochasticMatrix)) := by
  let π := stationaryDist R
  have hπ := isProbDist_stationaryDist hR.toIsIrredStochastic
  let π_meas := probDistToMeasure π hπ; let κR := stochasticToKernel R hR.isStochasticMatrix
  let m := markovChainLaw π_meas κR
  have hinv : κR.Invariant π_meas := invariant_stationaryDist_measure hR.toIsIrredStochastic
  have hmp : MeasurePreserving (TauCeti.Probability.shift V) m m :=
    Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv
  rw [hmp.isWeaklyMixing_iff_ergodic_prod_self]
  let zip : (ℕ → V) × (ℕ → V) → (ℕ → V × V) := fun p t ↦ (p.1 t, p.2 t)
  let unzip : (ℕ → V × V) → (ℕ → V) × (ℕ → V) := fun ω ↦ (fun t ↦ (ω t).1, fun t ↦ (ω t).2)
  have hzip_meas : Measurable zip := by fun_prop
  have hunzip_meas : Measurable unzip := by fun_prop
  have hRR := isIrredAperiodicStochastic_kronecker hR hR
  have hinv_prod : (κR ∥ₖ κR).Invariant (π_meas.prod π_meas) := hinv.parallelComp hinv
  have hirr_prod : (κR ∥ₖ κR).IsIrreducible Measure.count := by
    rw [← toKernel_kronecker hR.isStochasticMatrix hR.isStochasticMatrix]
    exact isIrreducible_stochasticToKernel hRR.toIsIrredStochastic
  have herg_prod : Ergodic (TauCeti.Probability.shift (V × V))
      (markovChainLaw (π_meas.prod π_meas) (κR ∥ₖ κR)) :=
    hinv_prod.ergodic_markovChainLaw_of_isIrreducible
  have hmap_eq : (m.prod m).map zip = markovChainLaw (π_meas.prod π_meas) (κR ∥ₖ κR) :=
    (Measure.markovChainLaw_parallelComp π_meas π_meas κR κR).symm
  refine Ergodic.of_preimage_eq (hmp.prod hmp) fun s hs_meas hs_pre ↦ ?_
  have hmeas_im : MeasurableSet (unzip ⁻¹' s) := hs_meas.preimage hunzip_meas
  have hpre_image :
      TauCeti.Probability.shift (V × V) ⁻¹' (unzip ⁻¹' s) = unzip ⁻¹' s := by
    ext ω; simp only [Set.mem_preimage]
    have h1 : unzip (TauCeti.Probability.shift (V × V) ω) =
        Prod.map (TauCeti.Probability.shift V) (TauCeti.Probability.shift V) (unzip ω) := by
      ext t <;> rfl
    rw [h1]
    exact Eq.to_iff (congrArg (fun A : Set ((ℕ → V) × (ℕ → V)) ↦ unzip ω ∈ A) hs_pre)
  have hpre_ae :
      TauCeti.Probability.shift (V × V) ⁻¹' (unzip ⁻¹' s) =ᵐ[
          markovChainLaw (π_meas.prod π_meas) (κR ∥ₖ κR)]
        (unzip ⁻¹' s) := by
    rw [hpre_image]
  rcases herg_prod.measure_self_or_compl_eq_zero hmeas_im.nullMeasurableSet hpre_ae with h0 | h1
  · rw [← hmap_eq, Measure.map_apply hzip_meas hmeas_im] at h0
    change (m.prod m) s = 0 at h0
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · rw [← hmap_eq, Measure.map_apply hzip_meas hmeas_im.compl] at h1
    change (m.prod m) sᶜ = 0 at h1
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr h1))

theorem isWeaklyMixing_shift_hmm
    {Z U : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    (ν_emit : Measure U) [IsProbabilityMeasure ν_emit] :
    MeasureTheory.IsWeaklyMixing
      (Prod.map (TauCeti.Probability.shift Z) (TauCeti.Probability.shift U))
      (hmmPathMeasure (stationaryDist R) (isProbDist_stationaryDist hR.toIsIrredStochastic)
        R hR.isStochasticMatrix ν_emit) :=
  (isWeaklyMixing_shift_markovChainLaw hR).prod
    (Measure.isWeaklyMixing_shift_infinitePi_const ν_emit)

theorem ergodic_shift_hmm
    {Z U : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    (ν_emit : Measure U) [IsProbabilityMeasure ν_emit] :
    Ergodic
      (Prod.map (TauCeti.Probability.shift Z) (TauCeti.Probability.shift U))
      (hmmPathMeasure (stationaryDist R) (isProbDist_stationaryDist hR.toIsIrredStochastic)
        R hR.isStochasticMatrix ν_emit) :=
  (isWeaklyMixing_shift_hmm hR ν_emit).ergodic

theorem markovChainLaw_ac_stationary
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {R : Matrix V V ℝ} (hR : IsIrredStochastic R) {μ : V → ℝ} (hμ : IsProbDist μ) :
    markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel R hR.isStochasticMatrix) ≪
      markovChainLaw (probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR))
        (stochasticToKernel R hR.isStochasticMatrix) := by
  let π_meas := probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR)
  let κR := stochasticToKernel R hR.isStochasticMatrix
  intro s hs; by_contra hne
  obtain ⟨A, hsA, hA_meas, hA_zero⟩ := exists_measurable_superset_of_null hs
  have hμA : markovChainLaw (probDistToMeasure μ hμ) κR A = 0 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hA_meas κR.markovChainKernel.aemeasurable, lintegral_fintype]
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hA_meas κR.markovChainKernel.aemeasurable, lintegral_fintype] at hA_zero
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv_pos : π_meas {v} ≠ 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), probDistToMeasure_apply_singleton_toReal]
      exact ENNReal.ofReal_ne_zero_iff.mpr (stationaryDist_pos hR v)
    have hkv : κR.markovChainKernel v A = 0 :=
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hA_zero) v (Finset.mem_univ v))).resolve_right
        hv_pos
    rw [hkv, zero_mul]
  exact hne (measure_mono_null hsA hμA)

theorem hmmPathMeasure_ac_stationary
    {Z U : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    {R : Matrix Z Z ℝ} (hR : IsIrredStochastic R) {μ : Z → ℝ} (hμ : IsProbDist μ)
    (ν_emit : Measure U) [IsProbabilityMeasure ν_emit] :
    hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit ≪
      hmmPathMeasure (stationaryDist R) (isProbDist_stationaryDist hR)
        R hR.isStochasticMatrix ν_emit :=
  (markovChainLaw_ac_stationary hR hμ).prod Measure.AbsolutelyContinuous.rfl

end ErgodicityAndAbsoluteContinuity

end Papers.arxiv_2609_21985
