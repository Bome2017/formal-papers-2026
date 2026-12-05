module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03353.ErgodicCriteria
public import Papers.arxiv_2608_03353.EventualDensity
public import Papers.arxiv_2608_03353.GibbsRandomScan
public import Papers.arxiv_2608_03353.MetropolisHastings
public import Papers.arxiv_2608_03353.ParallelTempering

/-!
# Applied Ergodic Laws and Continuous-Domain Non-Vacuity Witnesses

This module synthesizes almost sure and `L^r` ergodic laws of large numbers across all five
reference-measure Markov chain settings (positive transition densities, Metropolis–Hastings,
eventually positive transition densities, random-scan and systematic-scan Gibbs samplers, and
parallel tempering), and constructs concrete non-degenerate continuous-domain witnesses on `ℝ²`
establishing joint satisfiability and strict separation of `(P) ∧ (S)` from `(D) ∨ (M) ∨ (E)`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.ae_tendsto_cesaro_pos_refDensityKernel`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_bounded_pos_refDensityKernel`, and
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_dominated_pos_refDensityKernel`.
* `Papers.arxiv_2608_03353.ae_tendsto_cesaro_mhKernel`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_bounded_mhKernel`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_dominated_mhKernel`, the `..._of_forall_pos`
  specializations, and
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_of_hasLaw_mhKernel_of_forall_pos`.
* `Papers.arxiv_2608_03353.ae_tendsto_cesaro_eventual_pos_refDensityKernel`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_bounded_eventual_pos_refDensityKernel`, and
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_dominated_eventual_pos_refDensityKernel`.
* `Papers.arxiv_2608_03353.ae_tendsto_cesaro_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_bounded_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_dominated_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_of_hasLaw_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_gibbsWeightedKernel`, and
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_gibbsSysScanKernel`.
* `Papers.arxiv_2608_03353.ae_tendsto_cesaro_parallelTempering`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_bounded_parallelTempering`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_dominated_parallelTempering`, and their
  `..._of_atomPlusDensity` specializations.
* `Papers.arxiv_2608_03353.bivarMixtureDensity`,
  `Papers.arxiv_2608_03353.not_exists_mul_bivarMixtureDensity`,
  `Papers.arxiv_2608_03353.bivariateGaussianMixture_gibbsRandScan_nonvacuity`,
  `Papers.arxiv_2608_03353.twoReplicaDensity`, `Papers.arxiv_2608_03353.twoReplicaWithinKernel`,
  and `Papers.arxiv_2608_03353.twoReplicaGaussian_parallelTempering_nonvacuity`.

## Source correspondence

* `\label{cor:llnintro}` and `\label{cor:lln}` applied to `\label{thm:posdens}`, and
  `\label{cor:tempering}` — the applied reference-measure ergodic law theorems above.
* `\label{lem:gibbssingular}`, and `\label{rem:comparison}` —
  `bivarMixtureDensity`, `not_exists_mul_bivarMixtureDensity`,
  `bivariateGaussianMixture_gibbsRandScan_nonvacuity`, `twoReplicaDensity`,
  `twoReplicaWithinKernel`, and `twoReplicaGaussian_parallelTempering_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Applied Ergodic Laws of Large Numbers with a Reference Measure -/

private theorem ae_tendsto_cesaro_of_hasLaw_of_tendsto_withDensity {𝓧 Ω : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace Ω] (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    (hπ : T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
    (hconv : ∀ μ : Measure 𝓧, IsProbabilityMeasure μ → Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0))
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω))
      atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
    isProbabilityMeasure_withDensity hp_int
  have hpt : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0) :=
    fun x ↦ by
      simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
        hconv (Measure.dirac x) inferInstance
  rw [← integral_withDensity_nnreal_eq_integral_mul hp f]
  exact ae_tendsto_cesaro_of_hasLaw_of_pointwise_tendsto T hπ hpt μ hX hf
    ((integrable_withDensity_nnreal_iff hp).mpr hi)

section RefDensityAndMHLLN

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {lam : Measure 𝓧} [SigmaFinite lam] {p : 𝓧 → ℝ≥0}

/-- Almost sure strong law of large numbers for `ProbabilityTheory.proposalDensityKernel` under
positive density. -/
theorem ae_tendsto_cesaro_pos_refDensityKernel (hp : Measurable p) (hp_pos : ∀ y : 𝓧, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0} (hτ : Measurable (Function.uncurry τ))
    (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    {f : 𝓧 → ℝ} (hf : Measurable f) (hi : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂(@markovChainLaw 𝓧 _ μ
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
      (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass
  have h := tendsto_supTVDist_and_unique_of_pos_refDensityKernel hp hp_pos hp_int hτ hmass hinv hpos
  exact ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int h.2.1 h.2.2.1 μ hf hi

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`ProbabilityTheory.proposalDensityKernel` under positive reference density. -/
theorem tendsto_cesaro_Lp_of_bounded_pos_refDensityKernel (hp : Measurable p)
    (hp_pos : ∀ y : 𝓧, 0 < p y) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    {f : 𝓧 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass
  have h := tendsto_supTVDist_and_unique_of_pos_refDensityKernel hp hp_pos hp_int hτ hmass hinv hpos
  exact tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity _ hp hp_int h.2.1 h.2.2.1 μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * p` a.e.) `L^r` ergodic law (`eLpNorm` and Bochner `r`-th
moment) for `ProbabilityTheory.proposalDensityKernel` under positive reference density. -/
theorem tendsto_cesaro_Lp_of_dominated_pos_refDensityKernel (hp : Measurable p)
    (hp_pos : ∀ y : 𝓧, 0 < p y) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ᵐ q ∂(lam.prod lam), 0 < τ q.1 q.2) {m : 𝓧 → ℝ≥0} (hm : Measurable m) {M : ℝ}
    (hM : 1 ≤ M) (hdom : ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ)) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf : Measurable f) (hi : Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) lam) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass
  have h := tendsto_supTVDist_and_unique_of_pos_refDensityKernel hp hp_pos hp_int hτ hmass hinv hpos
  exact tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity _ hp hp_int h.2.1 h.2.2.1 hm hM hdom
    hr hf hi

/-- Almost sure strong law of large numbers for `ProbabilityTheory.mhKernel` under
`(lam.prod lam)`-a.e. positive proposal `q` and everywhere positive bidirectional proposal mass. -/
theorem ae_tendsto_cesaro_mhKernel (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (hi : ∀ᵐ z ∂(lam.prod lam), 0 < q z.1 z.2)
    (hii : ∀ x : 𝓧, 0 < lam {y : 𝓧 | 0 < q x y ∧ 0 < q y x}) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂(@markovChainLaw 𝓧 _ μ
      (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
      (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
        hq_int)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel hp hp_pos hp_int hq hq_int hi hii
  exact ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 μ hf hf_int

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`ProbabilityTheory.mhKernel` under the general proposal support hypotheses. -/
theorem tendsto_cesaro_Lp_of_bounded_mhKernel (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (hi : ∀ᵐ z ∂(lam.prod lam), 0 < q z.1 z.2)
    (hii : ∀ x : 𝓧, 0 < lam {y : 𝓧 | 0 < q x y ∧ 0 < q y x}) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int)))
      atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel hp hp_pos hp_int hq hq_int hi hii
  exact tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * p` a.e.) `L^r` ergodic law (`eLpNorm` and Bochner `r`-th
moment) for `ProbabilityTheory.mhKernel` under the general proposal support hypotheses. -/
theorem tendsto_cesaro_Lp_of_dominated_mhKernel (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (hi : ∀ᵐ z ∂(lam.prod lam), 0 < q z.1 z.2)
    (hii : ∀ x : 𝓧, 0 < lam {y : 𝓧 | 0 < q x y ∧ 0 < q y x}) {m : 𝓧 → ℝ≥0} (hm : Measurable m)
    {M : ℝ} (hM : 1 ≤ M) (hdom : ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ)) {r : ℝ} (hr : 1 ≤ r)
    {f : 𝓧 → ℝ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) lam) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int))) atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel hp hp_pos hp_int hq hq_int hi hii
  exact tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 hm hM
    hdom hr hf hf_int

/-- Almost sure strong law of large numbers for `ProbabilityTheory.mhKernel` when `0 < q x y`
everywhere. -/
theorem ae_tendsto_cesaro_mhKernel_of_forall_pos (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (hq_pos : ∀ x y : 𝓧, 0 < q x y)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂(@markovChainLaw 𝓧 _ μ
      (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
      (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
        hq_int)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel_of_forall_pos hp hp_pos hp_int hq hq_int hq_pos
  exact ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 μ hf hf_int

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`ProbabilityTheory.mhKernel` when `0 < q x y` everywhere. -/
theorem tendsto_cesaro_Lp_of_bounded_mhKernel_of_forall_pos (hp : Measurable p)
    (hp_pos : ∀ x : 𝓧, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0}
    (hq : Measurable (Function.uncurry q)) (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1)
    (hq_pos : ∀ x y : 𝓧, 0 < q x y) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int)))
      atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel_of_forall_pos hp hp_pos hp_int hq hq_int hq_pos
  exact tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * p` a.e.) `L^r` ergodic law (`eLpNorm` and Bochner `r`-th
moment) for `ProbabilityTheory.mhKernel` when `0 < q x y` everywhere. -/
theorem tendsto_cesaro_Lp_of_dominated_mhKernel_of_forall_pos (hp : Measurable p)
    (hp_pos : ∀ x : 𝓧, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0}
    (hq : Measurable (Function.uncurry q)) (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1)
    (hq_pos : ∀ x y : 𝓧, 0 < q x y) {m : 𝓧 → ℝ≥0} (hm : Measurable m) {M : ℝ} (hM : 1 ≤ M)
    (hdom : ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ)) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) lam) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
        (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
          hq_int))) atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel_of_forall_pos hp hp_pos hp_int hq hq_int hq_pos
  exact tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 hm hM
    hdom hr hf hf_int

/-- Almost sure strong law along any trajectory process `(X_k)_{k ∈ ℕ}` with law
`markovChainLaw μ (ProbabilityTheory.mhKernel ...)` when `0 < q x y` everywhere. -/
theorem ae_tendsto_cesaro_of_hasLaw_mhKernel_of_forall_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (hq_pos : ∀ x y : 𝓧, 0 < q x y)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (@markovChainLaw 𝓧 _ μ
      (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞)) (fun x y ↦ (q x y : ℝ≥0∞)))
      (ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal
        hq_int)) P)
    {f : 𝓧 → ℝ} (hf : Measurable f) (hf_int : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω))
      atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal hq.coe_nnreal_ennreal hq_int
  have h := tendsto_supTVDist_and_unique_mhKernel_of_forall_pos hp hp_pos hp_int hq hq_int hq_pos
  exact ae_tendsto_cesaro_of_hasLaw_of_tendsto_withDensity _ hp hp_int h.2.2.1 h.2.2.2.1 μ hX hf
    hf_int

/-- Almost sure strong law of large numbers for `ProbabilityTheory.proposalDensityKernel` under
eventual `lam`-a.e. positivity of `ckRefDensity`. -/
theorem ae_tendsto_cesaro_eventual_pos_refDensityKernel (hp : Measurable p)
    (hp_pos : ∀ y : 𝓧, 0 < p y) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂(@markovChainLaw 𝓧 _ μ
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
      (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass
  have h := tendsto_supTVDist_and_unique_of_eventual_pos_refDensityKernel hp hp_pos hp_int hτ hmass
    hinv hpos
  exact ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int h.2.1 h.2.2.2.1 μ hf hi

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`ProbabilityTheory.proposalDensityKernel` under eventual positivity of `ckRefDensity`. -/
theorem tendsto_cesaro_Lp_of_bounded_eventual_pos_refDensityKernel (hp : Measurable p)
    (hp_pos : ∀ y : 𝓧, 0 < p y) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ μ
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass
  have h := tendsto_supTVDist_and_unique_of_eventual_pos_refDensityKernel hp hp_pos hp_int hτ hmass
    hinv hpos
  exact tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity _ hp hp_int h.2.1 h.2.2.2.1 μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * p` a.e.) `L^r` ergodic law (`eLpNorm` and Bochner `r`-th
moment) for `ProbabilityTheory.proposalDensityKernel` under eventual positivity of `ckRefDensity`.
-/
theorem tendsto_cesaro_Lp_of_dominated_eventual_pos_refDensityKernel (hp : Measurable p)
    (hp_pos : ∀ y : 𝓧, 0 < p y) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y)
    {m : 𝓧 → ℝ≥0} (hm : Measurable m) {M : ℝ} (hM : 1 ≤ M)
    (hdom : ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ)) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf : Measurable f) (hi : Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) lam) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(@markovChainLaw 𝓧 _ (lam.withDensity fun x ↦ (m x : ℝ≥0∞))
        (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
        (ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass)))
      atTop (𝓝 0) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hτ.coe_nnreal_ennreal hmass
  have h := tendsto_supTVDist_and_unique_of_eventual_pos_refDensityKernel hp hp_pos hp_int hτ hmass
    hinv hpos
  exact tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity _ hp hp_int h.2.1 h.2.2.2.1 hm hM
    hdom hr hf hi

end RefDensityAndMHLLN

section GibbsLLN

variable {d : ℕ} {𝓨 : Fin d → Type*} [∀ i, MeasurableSpace (𝓨 i)]
  (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
  (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
  (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)

/-- Almost sure strong law of large numbers for `gibbsRandScanKernel`. -/
theorem ae_tendsto_cesaro_gibbsRandScanKernel [NeZero d] (μ : Measure (∀ i : Fin d, 𝓨 i))
    [IsProbabilityMeasure μ] {f : (∀ i : Fin d, 𝓨 i) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) (Measure.pi lam)) :
    ∀ᵐ ω ∂(markovChainLaw μ (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂(Measure.pi lam))) :=
  ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (tendsto_supTVDist_and_unique_gibbsRandScanKernel lam p hp hp_pos hp_int hcond).1 μ hf hi

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`gibbsRandScanKernel`. -/
theorem tendsto_cesaro_Lp_of_bounded_gibbsRandScanKernel [NeZero d]
    (μ : Measure (∀ i : Fin d, 𝓨 i)) [IsProbabilityMeasure μ] {f : (∀ i : Fin d, 𝓨 i) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂(Measure.pi lam)) (ENNReal.ofReal r)
      (markovChainLaw μ (gibbsRandScanKernel lam p hp hp_pos hp_int hcond))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂(Measure.pi lam)| ^ r
      ∂(markovChainLaw μ (gibbsRandScanKernel lam p hp hp_pos hp_int hcond))) atTop (𝓝 0) :=
  tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity _ hp hp_int
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (tendsto_supTVDist_and_unique_gibbsRandScanKernel lam p hp hp_pos hp_int hcond).1 μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * p` `(Measure.pi lam)`-a.e.) `L^r` ergodic law (`eLpNorm` and
Bochner `r`-th moment) for `gibbsRandScanKernel`. -/
theorem tendsto_cesaro_Lp_of_dominated_gibbsRandScanKernel [NeZero d]
    {m : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hm : Measurable m) {M : ℝ} (hM : 1 ≤ M)
    (hdom : ∀ᵐ x ∂(Measure.pi lam), (m x : ℝ) ≤ M * (p x : ℝ)) {r : ℝ} (hr : 1 ≤ r)
    {f : (∀ i : Fin d, 𝓨 i) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) (Measure.pi lam)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂(Measure.pi lam)) (ENNReal.ofReal r)
      (markovChainLaw ((Measure.pi lam).withDensity fun x ↦ (m x : ℝ≥0∞))
        (gibbsRandScanKernel lam p hp hp_pos hp_int hcond))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂(Measure.pi lam)| ^ r
      ∂(markovChainLaw ((Measure.pi lam).withDensity fun x ↦ (m x : ℝ≥0∞))
        (gibbsRandScanKernel lam p hp hp_pos hp_int hcond))) atTop (𝓝 0) :=
  tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity _ hp hp_int
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (tendsto_supTVDist_and_unique_gibbsRandScanKernel lam p hp hp_pos hp_int hcond).1 hm hM hdom hr
    hf hi

/-- Almost sure strong law along any trajectory process `(X_k)_{k ∈ ℕ}` with law
`markovChainLaw μ (gibbsRandScanKernel ...)`. -/
theorem ae_tendsto_cesaro_of_hasLaw_gibbsRandScanKernel [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ∀ i : Fin d, 𝓨 i} (μ : Measure (∀ i : Fin d, 𝓨 i))
    [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω)
      (markovChainLaw μ (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)) P)
    {f : (∀ i : Fin d, 𝓨 i) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) (Measure.pi lam)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω))
      atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂(Measure.pi lam))) :=
  ae_tendsto_cesaro_of_hasLaw_of_tendsto_withDensity _ hp hp_int
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (tendsto_supTVDist_and_unique_gibbsRandScanKernel lam p hp hp_pos hp_int hcond).1 μ hX hf hi

/-- Almost sure strong law of large numbers for `gibbsWeightedKernel` with positive weights. -/
theorem ae_tendsto_cesaro_gibbsWeightedKernel (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (hω_pos : ∀ i : Fin d, 0 < ω i) (μ : Measure (∀ i : Fin d, 𝓨 i)) [IsProbabilityMeasure μ]
    {f : (∀ i : Fin d, 𝓨 i) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) (Measure.pi lam)) :
    ∀ᵐ traj ∂(markovChainLaw μ (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂(Measure.pi lam))) :=
  ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int
    (gibbsWeightedKernel_invariant lam p hp hp_pos hp_int hcond ω hω)
    (tendsto_supTVDist_and_unique_gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω hω_pos).1 μ
    hf hi

/-- Almost sure strong law of large numbers for `gibbsSysScanKernel`. -/
theorem ae_tendsto_cesaro_gibbsSysScanKernel (μ : Measure (∀ i : Fin d, 𝓨 i))
    [IsProbabilityMeasure μ] {f : (∀ i : Fin d, 𝓨 i) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) (Measure.pi lam)) :
    ∀ᵐ traj ∂(markovChainLaw μ (gibbsSysScanKernel lam p hp hp_pos hp_int hcond)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂(Measure.pi lam))) :=
  ae_tendsto_cesaro_of_tendsto_withDensity _ hp hp_int
    (gibbsSysScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (tendsto_supTVDist_and_unique_gibbsSysScanKernel lam p hp hp_pos hp_int hcond).1 μ hf hi

end GibbsLLN

section ParallelTemperingLLN

private theorem lintegral_temperingJointDensity_eq_one {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀] {p : Fin K → 𝓨 → ℝ≥0}
    (hp_meas : ∀ k, Measurable (p k)) (hp_int : ∀ k, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1) :
    ∫⁻ x, (temperingJointDensity p x : ℝ≥0∞) ∂(Measure.pi fun _ : Fin K ↦ lam₀) = 1 := by
  have heq : (fun x : Fin K → 𝓨 ↦ (temperingJointDensity p x : ℝ≥0∞)) =
      fun x ↦ ∏ k : Fin K, (p k (x k) : ℝ≥0∞) := by ext x; simp [temperingJointDensity_def]
  rw [heq, lintegral_fintype_prod_eq_prod (fun _ ↦ lam₀) (fun k y ↦ (p k y : ℝ≥0∞))
    (fun k ↦ (hp_meas k).coe_nnreal_ennreal)]
  exact Finset.prod_eq_one fun k _ ↦ hp_int k

variable {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]

/-- Almost sure strong law of large numbers for `parallelTemperingKernel` under replica minorants
`κ` with uniform moving-probability lower bound `temperingMinMovingProb > 0`. -/
theorem ae_tendsto_cesaro_parallelTempering (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k y, 0 < p k y) (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0} (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    (μ : Measure (Fin K → 𝓨)) [IsProbabilityMeasure μ] {f : (Fin K → 𝓨) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (temperingJointDensity p x : ℝ))
      (Measure.pi fun _ : Fin K ↦ lam₀)) :
    let _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
      isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
    ∀ᵐ traj ∂(markovChainLaw μ (parallelTemperingKernel R p hp_meas 𝓢 ω)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k))
        atTop (𝓝 (∫ x, f x * (temperingJointDensity p x : ℝ)
          ∂(Measure.pi fun _ : Fin K ↦ lam₀))) := by
  intro _
  have hinv := parallelTemperingKernel_invariant lam₀ hp_meas hp_pos hp_int hR_inv h𝓢 hω₀ hω₁
  have hconv := (tendsto_supTVDist_and_unique_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv
    hκ_meas hR_minor hκ_pos hθ_pos h𝓢 hω₀ hω₁).2.2.2.2.1
  rw [temperingTarget_eq_withDensity lam₀ p hp_meas] at hinv hconv
  exact ae_tendsto_cesaro_of_tendsto_withDensity _ (measurable_temperingJointDensity hp_meas)
    (lintegral_temperingJointDensity_eq_one lam₀ hp_meas hp_int) hinv hconv μ hf hi

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`parallelTemperingKernel` under replica minorants `κ`. -/
theorem tendsto_cesaro_Lp_of_bounded_parallelTempering (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k y, 0 < p k y) (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0} (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    (μ : Measure (Fin K → 𝓨)) [IsProbabilityMeasure μ] {f : (Fin K → 𝓨) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    let _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
      isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
    Tendsto (fun n : ℕ ↦ eLpNorm (fun traj ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀))
      (ENNReal.ofReal r) (markovChainLaw μ (parallelTemperingKernel R p hp_meas 𝓢 ω)))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ traj, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀)| ^ r
      ∂(markovChainLaw μ (parallelTemperingKernel R p hp_meas 𝓢 ω))) atTop (𝓝 0) := by
  intro _
  have hinv := parallelTemperingKernel_invariant lam₀ hp_meas hp_pos hp_int hR_inv h𝓢 hω₀ hω₁
  have hconv := (tendsto_supTVDist_and_unique_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv
    hκ_meas hR_minor hκ_pos hθ_pos h𝓢 hω₀ hω₁).2.2.2.2.1
  rw [temperingTarget_eq_withDensity lam₀ p hp_meas] at hinv hconv
  exact tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity _
    (measurable_temperingJointDensity hp_meas)
    (lintegral_temperingJointDensity_eq_one lam₀ hp_meas hp_int) hinv hconv μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * temperingJointDensity p` a.e.) `L^r` ergodic law (`eLpNorm`
and Bochner `r`-th moment) for `parallelTemperingKernel` under replica minorants `κ`. -/
theorem tendsto_cesaro_Lp_of_dominated_parallelTempering (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k y, 0 < p k y) (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0} (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0)
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    {m : (Fin K → 𝓨) → ℝ≥0} (hm : Measurable m) {M : ℝ} (hM : 1 ≤ M)
    (hdom : ∀ᵐ x ∂(Measure.pi fun _ : Fin K ↦ lam₀),
      (m x : ℝ) ≤ M * (temperingJointDensity p x : ℝ))
    {r : ℝ} (hr : 1 ≤ r) {f : (Fin K → 𝓨) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ |f x| ^ r * (temperingJointDensity p x : ℝ))
      (Measure.pi fun _ : Fin K ↦ lam₀)) :
    let _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
      isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
    Tendsto (fun n : ℕ ↦ eLpNorm (fun traj ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀))
      (ENNReal.ofReal r)
      (markovChainLaw ((Measure.pi fun _ : Fin K ↦ lam₀).withDensity fun x ↦ (m x : ℝ≥0∞))
        (parallelTemperingKernel R p hp_meas 𝓢 ω))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ traj, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀)| ^ r
      ∂(markovChainLaw ((Measure.pi fun _ : Fin K ↦ lam₀).withDensity fun x ↦ (m x : ℝ≥0∞))
        (parallelTemperingKernel R p hp_meas 𝓢 ω))) atTop (𝓝 0) := by
  intro _
  have hinv := parallelTemperingKernel_invariant lam₀ hp_meas hp_pos hp_int hR_inv h𝓢 hω₀ hω₁
  have hconv := (tendsto_supTVDist_and_unique_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv
    hκ_meas hR_minor hκ_pos hθ_pos h𝓢 hω₀ hω₁).2.2.2.2.1
  rw [temperingTarget_eq_withDensity lam₀ p hp_meas] at hinv hconv
  exact tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity _
    (measurable_temperingJointDensity hp_meas)
    (lintegral_temperingJointDensity_eq_one lam₀ hp_meas hp_int) hinv hconv hm hM hdom hr hf hi

/-- Almost sure strong law of large numbers for `parallelTemperingKernel` under
`HasAtomPlusDensityWith` on each replica. -/
theorem ae_tendsto_cesaro_parallelTempering_of_atomPlusDensity (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k y, 0 < p k y) (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hR_M : ∀ k : Fin K, HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k))
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    (μ : Measure (Fin K → 𝓨)) [IsProbabilityMeasure μ] {f : (Fin K → 𝓨) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (temperingJointDensity p x : ℝ))
      (Measure.pi fun _ : Fin K ↦ lam₀)) :
    let _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
      isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
    ∀ᵐ traj ∂(markovChainLaw μ (parallelTemperingKernel R p hp_meas 𝓢 ω)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k))
        atTop (𝓝 (∫ x, f x * (temperingJointDensity p x : ℝ)
          ∂(Measure.pi fun _ : Fin K ↦ lam₀))) := by
  let _ (k : Fin K) : IsProbabilityMeasure (replicaTarget lam₀ p k) :=
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have hM k := minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)
  exact ae_tendsto_cesaro_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv (fun k ↦ (hM k).1)
    (fun k ↦ (hM k).2.1) (fun k ↦ (hM k).2.2) hθ_pos h𝓢 hω₀ hω₁ μ hf hi

/-- Bounded-observable `L^r` ergodic law (`eLpNorm` and Bochner `r`-th moment) for
`parallelTemperingKernel` under `HasAtomPlusDensityWith` on each replica. -/
theorem tendsto_cesaro_Lp_of_bounded_parallelTempering_of_atomPlusDensity (lam₀ : Measure 𝓨)
    [SigmaFinite lam₀] {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k y, 0 < p k y) (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hR_M : ∀ k : Fin K, HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k))
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    (μ : Measure (Fin K → 𝓨)) [IsProbabilityMeasure μ] {f : (Fin K → 𝓨) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    let _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
      isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
    Tendsto (fun n : ℕ ↦ eLpNorm (fun traj ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀))
      (ENNReal.ofReal r) (markovChainLaw μ (parallelTemperingKernel R p hp_meas 𝓢 ω)))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ traj, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀)| ^ r
      ∂(markovChainLaw μ (parallelTemperingKernel R p hp_meas 𝓢 ω))) atTop (𝓝 0) := by
  let _ (k : Fin K) : IsProbabilityMeasure (replicaTarget lam₀ p k) :=
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have hM k := minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)
  exact tendsto_cesaro_Lp_of_bounded_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv
    (fun k ↦ (hM k).1) (fun k ↦ (hM k).2.1) (fun k ↦ (hM k).2.2) hθ_pos h𝓢 hω₀ hω₁ μ hf hC hr

/-- Dominated-initial-density (`m ≤ M * temperingJointDensity p` a.e.) `L^r` ergodic law (`eLpNorm`
and Bochner `r`-th moment) for `parallelTemperingKernel` under `HasAtomPlusDensityWith` on each
replica. -/
theorem tendsto_cesaro_Lp_of_dominated_parallelTempering_of_atomPlusDensity (lam₀ : Measure 𝓨)
    [SigmaFinite lam₀] {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k y, 0 < p k y) (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hR_M : ∀ k : Fin K, HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k))
    (hθ_pos : 0 < temperingMinMovingProb (replicaTarget lam₀ p) κ)
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    {m : (Fin K → 𝓨) → ℝ≥0} (hm : Measurable m) {M : ℝ} (hM : 1 ≤ M)
    (hdom : ∀ᵐ x ∂(Measure.pi fun _ : Fin K ↦ lam₀),
      (m x : ℝ) ≤ M * (temperingJointDensity p x : ℝ))
    {r : ℝ} (hr : 1 ≤ r) {f : (Fin K → 𝓨) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ |f x| ^ r * (temperingJointDensity p x : ℝ))
      (Measure.pi fun _ : Fin K ↦ lam₀)) :
    let _ : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
      isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
    Tendsto (fun n : ℕ ↦ eLpNorm (fun traj ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀))
      (ENNReal.ofReal r)
      (markovChainLaw ((Measure.pi fun _ : Fin K ↦ lam₀).withDensity fun x ↦ (m x : ℝ≥0∞))
        (parallelTemperingKernel R p hp_meas 𝓢 ω))) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ traj, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (traj k) -
      ∫ x, f x * (temperingJointDensity p x : ℝ) ∂(Measure.pi fun _ : Fin K ↦ lam₀)| ^ r
      ∂(markovChainLaw ((Measure.pi fun _ : Fin K ↦ lam₀).withDensity fun x ↦ (m x : ℝ≥0∞))
        (parallelTemperingKernel R p hp_meas 𝓢 ω))) atTop (𝓝 0) := by
  let _ (k : Fin K) : IsProbabilityMeasure (replicaTarget lam₀ p k) :=
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have hM' k := minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)
  exact tendsto_cesaro_Lp_of_dominated_parallelTempering lam₀ hp_meas hp_pos hp_int hR_inv
    (fun k ↦ (hM' k).1) (fun k ↦ (hM' k).2.1) (fun k ↦ (hM' k).2.2) hθ_pos h𝓢 hω₀ hω₁ hm hM hdom
    hr hf hi

end ParallelTemperingLLN

/-! ### Continuous-Domain Non-Vacuity and Strict Separation on `ℝ²` -/

section ContinuousGaussianWitnesses

private theorem lintegral_shifted_stdNormalDensity (c : ℝ) :
    ∫⁻ y : ℝ, (stdNormalDensity (y - c) : ℝ≥0∞) = 1 :=
  (lintegral_sub_right_eq_self (fun y : ℝ ↦ (stdNormalDensity y : ℝ≥0∞)) c).trans
    lintegral_stdNormalDensity

private theorem stdNormalDensity_neg_one_eq_one : stdNormalDensity (-1) = stdNormalDensity 1 :=
  Subtype.ext (by simp [stdNormalDensity_def, gaussianPDFReal_def])

private theorem stdNormalDensity_one_lt_zero : stdNormalDensity 1 < stdNormalDensity 0 := by
  rw [← NNReal.coe_lt_coe, stdNormalDensity_def, stdNormalDensity_def, gaussianPDFReal_def]
  have hpos0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  rw [gaussianPDFReal_def] at hpos0
  simp only [sub_zero, NNReal.coe_one, mul_one] at hpos0 ⊢
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by simpa using hpos0)

/-- Non-factorizable two-component bivariate Gaussian mixture density
`p(x) = (1 / 2) φ(x_0) φ(x_1) + (1 / 2) φ(x_0 - 1) φ(x_1 - 1)` on `Fin 2 → ℝ`. -/
noncomputable def bivarMixtureDensity (x : Fin 2 → ℝ) : ℝ≥0 :=
  (1 / 2 : ℝ≥0) * (stdNormalDensity (x 0) * stdNormalDensity (x 1)) +
    (1 / 2 : ℝ≥0) * (stdNormalDensity (x 0 - 1) * stdNormalDensity (x 1 - 1))

/-- Explicit formula for `bivarMixtureDensity`. -/
theorem bivarMixtureDensity_def (x : Fin 2 → ℝ) :
    bivarMixtureDensity x = (1 / 2 : ℝ≥0) * (stdNormalDensity (x 0) * stdNormalDensity (x 1)) +
      (1 / 2 : ℝ≥0) * (stdNormalDensity (x 0 - 1) * stdNormalDensity (x 1 - 1)) := rfl

/-- `bivarMixtureDensity` is measurable on `Fin 2 → ℝ`. -/
theorem measurable_bivarMixtureDensity : Measurable bivarMixtureDensity := by
  have hm0 : Measurable fun x : Fin 2 → ℝ ↦ stdNormalDensity (x 0) :=
    measurable_stdNormalDensity.comp (measurable_pi_apply 0)
  have hm1 : Measurable fun x : Fin 2 → ℝ ↦ stdNormalDensity (x 1) :=
    measurable_stdNormalDensity.comp (measurable_pi_apply 1)
  have hm0s : Measurable fun x : Fin 2 → ℝ ↦ stdNormalDensity (x 0 - 1) :=
    measurable_stdNormalDensity.comp ((measurable_pi_apply 0).sub measurable_const)
  have hm1s : Measurable fun x : Fin 2 → ℝ ↦ stdNormalDensity (x 1 - 1) :=
    measurable_stdNormalDensity.comp ((measurable_pi_apply 1).sub measurable_const)
  exact ((hm0.mul hm1).const_mul _).add ((hm0s.mul hm1s).const_mul _)

/-- `bivarMixtureDensity` is strictly positive everywhere on `Fin 2 → ℝ`. -/
theorem bivarMixtureDensity_pos (x : Fin 2 → ℝ) : 0 < bivarMixtureDensity x :=
  add_pos (mul_pos (by norm_num) (mul_pos (stdNormalDensity_pos _) (stdNormalDensity_pos _)))
    (mul_pos (by norm_num) (mul_pos (stdNormalDensity_pos _) (stdNormalDensity_pos _)))

private theorem lintegral_bivar_shifted_prod (c : ℝ) :
    ∫⁻ x : Fin 2 → ℝ, (stdNormalDensity (x 0 - c) : ℝ≥0∞) * (stdNormalDensity (x 1 - c) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) = 1 := by
  have hprod : (fun x : Fin 2 → ℝ ↦
        (stdNormalDensity (x 0 - c) : ℝ≥0∞) * (stdNormalDensity (x 1 - c) : ℝ≥0∞)) =
      fun x ↦ ∏ i : Fin 2, (stdNormalDensity (x i - c) : ℝ≥0∞) := by
    ext x; exact (Fin.prod_univ_two fun i : Fin 2 ↦ (stdNormalDensity (x i - c) : ℝ≥0∞)).symm
  rw [hprod, lintegral_fintype_prod_eq_prod (fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (fun _ y ↦ (stdNormalDensity (y - c) : ℝ≥0∞))
    (fun _ ↦ (measurable_stdNormalDensity.comp
      (measurable_id.sub (measurable_const (a := c)))).coe_nnreal_ennreal)]
  simp [lintegral_shifted_stdNormalDensity c]

/-- `bivarMixtureDensity` integrates to `1` over Lebesgue product measure on `Fin 2 → ℝ`. -/
theorem lintegral_bivarMixtureDensity :
    ∫⁻ x : Fin 2 → ℝ, (bivarMixtureDensity x : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) = 1 := by
  have hm_prod0 : Measurable fun x : Fin 2 → ℝ ↦
      (stdNormalDensity (x 0) : ℝ≥0∞) * (stdNormalDensity (x 1) : ℝ≥0∞) :=
    ((measurable_stdNormalDensity.comp (measurable_pi_apply 0)).coe_nnreal_ennreal).mul
      ((measurable_stdNormalDensity.comp (measurable_pi_apply 1)).coe_nnreal_ennreal)
  have hm_prod1 : Measurable fun x : Fin 2 → ℝ ↦
      (stdNormalDensity (x 0 - 1) : ℝ≥0∞) * (stdNormalDensity (x 1 - 1) : ℝ≥0∞) :=
    ((measurable_stdNormalDensity.comp
        ((measurable_pi_apply 0).sub measurable_const)).coe_nnreal_ennreal).mul
      ((measurable_stdNormalDensity.comp
        ((measurable_pi_apply 1).sub measurable_const)).coe_nnreal_ennreal)
  have heq : (fun x : Fin 2 → ℝ ↦ (bivarMixtureDensity x : ℝ≥0∞)) = fun x ↦
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((stdNormalDensity (x 0) : ℝ≥0∞) * (stdNormalDensity (x 1) : ℝ≥0∞)) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((stdNormalDensity (x 0 - 1) : ℝ≥0∞) *
        (stdNormalDensity (x 1 - 1) : ℝ≥0∞)) := by ext x; simp [bivarMixtureDensity_def]
  have h0 : ∫⁻ x : Fin 2 → ℝ, (stdNormalDensity (x 0) : ℝ≥0∞) * (stdNormalDensity (x 1) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) = 1 := by
    simpa only [sub_zero] using lintegral_bivar_shifted_prod 0
  rw [heq, lintegral_add_left (hm_prod0.const_mul _), lintegral_const_mul _ hm_prod0,
    lintegral_const_mul _ hm_prod1, h0, lintegral_bivar_shifted_prod 1, mul_one]
  norm_num; exact ENNReal.inv_two_add_inv_two

/-- Full conditional distributions exist everywhere on `Fin 2 → ℝ` for `bivarMixtureDensity`. -/
theorem hasFullConditionals_bivarMixtureDensity :
    HasFullConditionals (fun _ : Fin 2 ↦ (volume : Measure ℝ)) bivarMixtureDensity := by
  intro i x; rw [gibbsNorm_def]
  have hm0 : Measurable fun w : ℝ ↦ (stdNormalDensity w : ℝ≥0∞) :=
    measurable_stdNormalDensity.coe_nnreal_ennreal
  have hm1 : Measurable fun w : ℝ ↦ (stdNormalDensity (w - 1) : ℝ≥0∞) :=
    (measurable_stdNormalDensity.comp
      (measurable_id.sub (measurable_const (a := (1 : ℝ))))).coe_nnreal_ennreal
  have hlin (a b : ℝ≥0) : ∫⁻ w : ℝ, ((a : ℝ≥0∞) * (stdNormalDensity w : ℝ≥0∞) +
      (b : ℝ≥0∞) * (stdNormalDensity (w - 1) : ℝ≥0∞)) ∂volume < ⊤ := by
    rw [lintegral_add_left (hm0.const_mul _), lintegral_const_mul _ hm0, lintegral_const_mul _ hm1,
      lintegral_stdNormalDensity, lintegral_shifted_stdNormalDensity 1, mul_one, mul_one,
      ← ENNReal.coe_add]
    exact ENNReal.coe_lt_top
  fin_cases i
  · change ∫⁻ w : ℝ, (bivarMixtureDensity (Function.update x 0 w) : ℝ≥0∞) ∂volume < ⊤
    refine lt_of_eq_of_lt (lintegral_congr fun w ↦ ?_)
      (hlin ((1 / 2 : ℝ≥0) * stdNormalDensity (x 1)) ((1 / 2 : ℝ≥0) * stdNormalDensity (x 1 - 1)))
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [bivarMixtureDensity_def, Function.update_self, Function.update_of_ne h10,
      ENNReal.coe_add, ENNReal.coe_mul]; ring
  · change ∫⁻ w : ℝ, (bivarMixtureDensity (Function.update x 1 w) : ℝ≥0∞) ∂volume < ⊤
    refine lt_of_eq_of_lt (lintegral_congr fun w ↦ ?_)
      (hlin ((1 / 2 : ℝ≥0) * stdNormalDensity (x 0)) ((1 / 2 : ℝ≥0) * stdNormalDensity (x 0 - 1)))
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [bivarMixtureDensity_def, Function.update_self, Function.update_of_ne h01,
      ENNReal.coe_add, ENNReal.coe_mul]; ring

/-- `bivarMixtureDensity` does not factor as a product `g₀(x_0) * g₁(x_1)` of univariate factors. -/
theorem not_exists_mul_bivarMixtureDensity :
    ¬ ∃ g₀ g₁ : ℝ → ℝ≥0, ∀ x : Fin 2 → ℝ, bivarMixtureDensity x = g₀ (x 0) * g₁ (x 1) := by
  rintro ⟨g₀, g₁, hfac⟩
  let x₀₀ : Fin 2 → ℝ := fun _ ↦ 0
  let x₁₁ : Fin 2 → ℝ := fun _ ↦ 1
  let x₀₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let x₁₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hcross_nn : bivarMixtureDensity x₀₀ * bivarMixtureDensity x₁₁ =
      bivarMixtureDensity x₀₁ * bivarMixtureDensity x₁₀ := by
    have h00 := hfac x₀₀; have h11 := hfac x₁₁; have h01 := hfac x₀₁; have h10 := hfac x₁₀
    simp only [x₀₀, x₁₁, x₀₁, x₁₀, ↓reduceIte, h1ne0] at h00 h11 h01 h10
    rw [h00, h11, h01, h10]; ring
  have hcross : (bivarMixtureDensity x₀₀ : ℝ) * (bivarMixtureDensity x₁₁ : ℝ) =
      (bivarMixtureDensity x₀₁ : ℝ) * (bivarMixtureDensity x₁₀ : ℝ) := by exact_mod_cast hcross_nn
  set a : ℝ := (stdNormalDensity 0 : ℝ); set b : ℝ := (stdNormalDensity 1 : ℝ)
  have hneg : (stdNormalDensity (-1) : ℝ) = b :=
    congrArg NNReal.toReal stdNormalDensity_neg_one_eq_one
  have hv00 : (bivarMixtureDensity x₀₀ : ℝ) = (1 / 2 : ℝ) * (a * a) + (1 / 2 : ℝ) * (b * b) := by
    simp [bivarMixtureDensity_def, x₀₀, hneg, a]
  have hv11 : (bivarMixtureDensity x₁₁ : ℝ) = (1 / 2 : ℝ) * (b * b) + (1 / 2 : ℝ) * (a * a) := by
    simp [bivarMixtureDensity_def, x₁₁, a, b]
  have hv01 : (bivarMixtureDensity x₀₁ : ℝ) = (1 / 2 : ℝ) * (a * b) + (1 / 2 : ℝ) * (b * a) := by
    simp [bivarMixtureDensity_def, x₀₁, h1ne0, hneg, a, b]
  have hv10 : (bivarMixtureDensity x₁₀ : ℝ) = (1 / 2 : ℝ) * (b * a) + (1 / 2 : ℝ) * (a * b) := by
    simp [bivarMixtureDensity_def, x₁₀, h1ne0, hneg, a, b]
  rw [hv00, hv11, hv01, hv10] at hcross
  have ha : 0 < a := NNReal.coe_pos.mpr (stdNormalDensity_pos 0)
  have hb : 0 < b := NNReal.coe_pos.mpr (stdNormalDensity_pos 1)
  have hdiff_pos : 0 < (a - b) * (a + b) :=
    mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr stdNormalDensity_one_lt_zero)) (add_pos ha hb)
  have hsq_zero : ((a - b) * (a + b)) ^ 2 = 0 := by linear_combination 4 * hcross
  exact (pow_pos hdiff_pos 2).ne' hsq_zero

/-- Comprehensive continuous-domain joint non-vacuity and strict-separation witness on `Fin 2 → ℝ`:
for the non-product bivariate Gaussian mixture `bivarMixtureDensity`, `gibbsRandScanKernel` has
full conditionals, violates `(D)`, `(M)`, and `(E)`, satisfies `(P)` and `(S)` with
`singularMass ≤ 2 * (1 / 2) ^ n`, converges in `supTVDist` to the unique invariant probability
measure `π`, and satisfies the almost sure strong law of large numbers for every `π`-integrable
measurable observable. -/
theorem bivariateGaussianMixture_gibbsRandScan_nonvacuity :
    let lam : Fin 2 → Measure ℝ := fun _ ↦ volume
    let T := gibbsRandScanKernel lam bivarMixtureDensity measurable_bivarMixtureDensity
      bivarMixtureDensity_pos lintegral_bivarMixtureDensity hasFullConditionals_bivarMixtureDensity
    let π := gibbsTarget lam bivarMixtureDensity
    HasFullConditionals lam bivarMixtureDensity ∧
    (¬ HasPositiveDensity T π ∧ ¬ HasAtomPlusDensity T π ∧ ¬ HasEventualPositiveDensity T π) ∧
    (HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π) ∧
    (∀ n : ℕ, ∀ μ : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ →
      singularMass ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ μ) π ≤ 2 * (1 / 2 : ℝ) ^ n) ∧
    ((∀ μ : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ μ) π)
          atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin 2 → ℝ), IsProbabilityMeasure π' → T.Invariant π' → π' = π)) ∧
    (∀ (μ : Measure (Fin 2 → ℝ)), IsProbabilityMeasure μ → ∀ {f : (Fin 2 → ℝ) → ℝ},
      Measurable f → Integrable f π → ∀ᵐ ω ∂(markovChainLaw μ T),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
          atTop (𝓝 (∫ x, f x ∂π))) := by
  intro lam T π
  let _ : IsProbabilityMeasure π := isProbabilityMeasure_gibbsTarget lintegral_bivarMixtureDensity
  have hm := measurable_bivarMixtureDensity; have hp := bivarMixtureDensity_pos
  have hi := lintegral_bivarMixtureDensity; have hc := hasFullConditionals_bivarMixtureDensity
  have hP := hasMinorantDensity_gibbsRandScanKernel lam bivarMixtureDensity hm hp hi hc
  have hS := hasAsymptoticAbsCont_gibbsRandScanKernel lam bivarMixtureDensity hm hp hi hc
  have hinv := gibbsRandScanKernel_invariant lam bivarMixtureDensity hm hp hi hc
  refine ⟨hc, ⟨not_hasPositiveDensity_gibbsRandScanKernel lam bivarMixtureDensity hm hp hi hc
      (le_refl 2), not_hasAtomPlusDensity_gibbsRandScanKernel lam bivarMixtureDensity hm hp hi hc
      (le_refl 2), not_hasEventualPositiveDensity_gibbsRandScanKernel lam bivarMixtureDensity hm hp
      hi hc (le_refl 2)⟩, ⟨hP, hS⟩, fun n μ _ ↦ ?_,
    tendsto_supTVDist_and_unique_gibbsRandScanKernel lam bivarMixtureDensity hm hp hi hc,
    fun μ _ _ hf hint ↦ ae_tendsto_cesaro_markovChainLaw_of_PS T hinv hP hS μ hf hint⟩
  have hle := singularMass_gibbsRandScanKernel_pow_comp_le lam bivarMixtureDensity hm hp hi hc μ n
  norm_num at hle ⊢; exact hle

/-- Distinct shifted Gaussian replica target densities on `ℝ`: `N(0, 1)` and `N(1, 1)`. -/
noncomputable def twoReplicaDensity (k : Fin 2) (y : ℝ) : ℝ≥0 :=
  if k = 0 then stdNormalDensity y else stdNormalDensity (y - 1)

/-- Explicit formula for `twoReplicaDensity`. -/
theorem twoReplicaDensity_def (k : Fin 2) (y : ℝ) :
    twoReplicaDensity k y = if k = 0 then stdNormalDensity y else stdNormalDensity (y - 1) := rfl

/-- Each replica target density `twoReplicaDensity k` is measurable on `ℝ`. -/
theorem measurable_twoReplicaDensity (k : Fin 2) : Measurable (twoReplicaDensity k) := by
  by_cases hk : k = 0
  · have heq : twoReplicaDensity k = stdNormalDensity := by ext y; simp [twoReplicaDensity_def, hk]
    exact heq ▸ measurable_stdNormalDensity
  · have heq : twoReplicaDensity k = fun y : ℝ ↦ stdNormalDensity (y - 1) := by
      ext y; simp [twoReplicaDensity_def, hk]
    exact heq ▸ measurable_stdNormalDensity.comp
      (measurable_id.sub (measurable_const (a := (1 : ℝ))))

/-- Each replica target density `twoReplicaDensity k` is strictly positive everywhere on `ℝ`. -/
theorem twoReplicaDensity_pos (k : Fin 2) (y : ℝ) : 0 < twoReplicaDensity k y := by
  by_cases hk : k = 0 <;> simp [twoReplicaDensity_def, hk, stdNormalDensity_pos]

/-- Each replica target density `twoReplicaDensity k` integrates to `1` over Lebesgue measure. -/
theorem lintegral_twoReplicaDensity (k : Fin 2) :
    ∫⁻ y : ℝ, (twoReplicaDensity k y : ℝ≥0∞) ∂(volume : Measure ℝ) = 1 := by
  by_cases hk : k = 0
  · subst hk; simpa [twoReplicaDensity_def] using lintegral_stdNormalDensity
  · simpa [twoReplicaDensity_def, hk] using lintegral_shifted_stdNormalDensity 1

/-- The two replica target densities `twoReplicaDensity 0` and `twoReplicaDensity 1` are distinct.
-/
theorem twoReplicaDensity_zero_ne_one : twoReplicaDensity 0 ≠ twoReplicaDensity 1 := by
  intro heq; have h0 := congrFun heq 0; have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [twoReplicaDensity_def, ↓reduceIte, h1ne0, zero_sub,
    stdNormalDensity_neg_one_eq_one] at h0
  exact stdNormalDensity_one_lt_zero.ne' h0

/-- Joint measurability of the lazy `(1 / 2)`-refresh reference density for `twoReplicaDensity k`.
-/
theorem measurable_half_twoReplicaDensity (k : Fin 2) :
    Measurable (Function.uncurry fun (_x y : ℝ) ↦ (1 / 2 : ℝ≥0) * twoReplicaDensity k y) :=
  ((measurable_twoReplicaDensity k).comp measurable_snd).const_mul (1 / 2 : ℝ≥0)

private theorem lintegral_half_twoReplicaDensity_eq (k : Fin 2) :
    ∫⁻ y : ℝ, (((1 / 2 : ℝ≥0) * twoReplicaDensity k y : ℝ≥0) : ℝ≥0∞) ∂(volume : Measure ℝ) =
      (2 : ℝ≥0∞)⁻¹ := by
  have heq : (fun y : ℝ ↦ (((1 / 2 : ℝ≥0) * twoReplicaDensity k y : ℝ≥0) : ℝ≥0∞)) =
      fun y ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (twoReplicaDensity k y : ℝ≥0∞) := by ext y; simp
  rw [heq, lintegral_const_mul _ (measurable_twoReplicaDensity k).coe_nnreal_ennreal,
    lintegral_twoReplicaDensity k, mul_one]; norm_num

/-- Sub-probability mass bound `∫⁻ (1 / 2) p_k(y) dy ≤ 1` for `twoReplicaDensity k`. -/
theorem lintegral_half_twoReplicaDensity_le_one (k : Fin 2) :
    ∫⁻ y : ℝ, (((1 / 2 : ℝ≥0) * twoReplicaDensity k y : ℝ≥0) : ℝ≥0∞) ∂(volume : Measure ℝ) ≤ 1 := by
  rw [lintegral_half_twoReplicaDensity_eq k]; norm_num

/-- Lazy `(1 / 2)`-refresh within-chain Markov kernel `R_k(· | x) = (1 / 2) π_k + (1 / 2) δ_x`
constructed as an `atomRefKernel` on `(ℝ, volume)` for replica `k : Fin 2`. -/
noncomputable def twoReplicaWithinKernel (k : Fin 2) : Kernel ℝ ℝ :=
  atomRefKernel (volume : Measure ℝ) (fun _ y ↦ (1 / 2 : ℝ≥0) * twoReplicaDensity k y)
    (measurable_half_twoReplicaDensity k) (fun _ ↦ lintegral_half_twoReplicaDensity_le_one k)

/-- Explicit formula for `twoReplicaWithinKernel`. -/
theorem twoReplicaWithinKernel_def (k : Fin 2) :
    twoReplicaWithinKernel k =
      atomRefKernel (volume : Measure ℝ) (fun _ y ↦ (1 / 2 : ℝ≥0) * twoReplicaDensity k y)
        (measurable_half_twoReplicaDensity k)
        (fun _ ↦ lintegral_half_twoReplicaDensity_le_one k) := rfl

/-- `IsMarkovKernel` instance for each lazy within-chain kernel `twoReplicaWithinKernel k`. -/
instance instIsMarkovKernelTwoReplicaWithinKernel (k : Fin 2) :
    IsMarkovKernel (twoReplicaWithinKernel k) := by
  rw [twoReplicaWithinKernel_def]; infer_instance

/-- Each within-chain kernel `twoReplicaWithinKernel k` leaves `replicaTarget volume
twoReplicaDensity k` invariant. -/
theorem twoReplicaWithinKernel_invariant (k : Fin 2) :
    (twoReplicaWithinKernel k).Invariant (replicaTarget (volume : Measure ℝ) twoReplicaDensity k) :=
  (atomRef_isReversible_of_detailed_balance (measurable_twoReplicaDensity k)
    (measurable_half_twoReplicaDensity k)
    (fun x _ hA ↦ atomRefKernel_apply_measurable (volume : Measure ℝ) _ _ _ x hA)
    (Eventually.of_forall fun _ ↦ by simp only [ENNReal.coe_mul]; ring)).invariant

/-- Each within-chain kernel `twoReplicaWithinKernel k` satisfies `HasAtomPlusDensityWith` wrt
`replicaTarget volume twoReplicaDensity k` with constant moving density `1 / 2`. -/
theorem twoReplicaWithinKernel_hasAtomPlusDensityWith (k : Fin 2) :
    HasAtomPlusDensityWith (twoReplicaWithinKernel k)
      (replicaTarget (volume : Measure ℝ) twoReplicaDensity k) (fun _ _ ↦ (1 / 2 : ℝ≥0)) := by
  let _ : IsProbabilityMeasure (replicaTarget (volume : Measure ℝ) twoReplicaDensity k) :=
    replicaTarget_isProbabilityMeasure (volume : Measure ℝ) twoReplicaDensity k
      (lintegral_twoReplicaDensity k)
  have hmov_π : ∀ y : ℝ, movingProb (replicaTarget (volume : Measure ℝ) twoReplicaDensity k)
      (fun _ _ ↦ (1 / 2 : ℝ≥0)) y = (2 : ℝ≥0∞)⁻¹ := fun _ ↦ by
    rw [movingProb_def, lintegral_const, measure_univ, mul_one]; norm_num
  have hhold_π : ∀ y : ℝ, holdingProb (replicaTarget (volume : Measure ℝ) twoReplicaDensity k)
      (fun _ _ ↦ (1 / 2 : ℝ≥0)) y = 1 / 2 := fun _ ↦ by
    rw [holdingProb_def, lintegral_const, measure_univ, mul_one]; norm_num
  have hhold_vol : ∀ y : ℝ, holdingProb (volume : Measure ℝ)
      (fun _ z ↦ (1 / 2 : ℝ≥0) * twoReplicaDensity k z) y = 1 / 2 := fun _ ↦ by
    rw [holdingProb_def, lintegral_half_twoReplicaDensity_eq k]; norm_num
  rw [hasAtomPlusDensityWith_iff]
  refine ⟨measurable_const, fun y ↦ by rw [hmov_π y]; norm_num, fun y A hA ↦ ?_,
    fun y ↦ by rw [hmov_π y]; norm_num, Eventually.of_forall fun _ ↦ by norm_num⟩
  rw [twoReplicaWithinKernel_def,
    atomRefKernel_apply_measurable (volume : Measure ℝ) _ _ _ y hA, hhold_vol y, hhold_π y]
  congr 1
  rw [replicaTarget_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_twoReplicaDensity k).coe_nnreal_ennreal measurable_const hA]
  exact lintegral_congr fun _ ↦ by simp [mul_comm]

/-- `IsMarkovKernel` instance for the concrete two-replica Gaussian parallel tempering kernel on
`Fin 2 → ℝ` with swap graph `{s(0, 1)}` and swap weight `1 / 2`. -/
instance instIsMarkovKernelTwoReplicaTempering :
    IsMarkovKernel (parallelTemperingKernel twoReplicaWithinKernel twoReplicaDensity
      measurable_twoReplicaDensity {s((0 : Fin 2), 1)} (1 / 2)) :=
  isMarkovKernel_parallelTemperingKernel twoReplicaWithinKernel twoReplicaDensity
    measurable_twoReplicaDensity (Finset.singleton_nonempty _) (by norm_num) (by norm_num)

/-- Comprehensive continuous-domain joint non-vacuity and strict-separation witness for two-replica
parallel tempering on `Fin 2 → ℝ` (`K = 2`, distinct `N(0, 1)` and `N(1, 1)` replicas, lazy
`(1 / 2)`-refresh within-chain kernels, `𝓢 = {s(0, 1)}`, `ω = 1 / 2`): `T` violates `(D)`, `(M)`,
and `(E)`, satisfies `(P)` and `(S)`, converges in `supTVDist` from every initial probability
measure to the unique invariant probability measure `π`, and satisfies the almost sure strong law
of large numbers for every `π`-integrable measurable observable. -/
theorem twoReplicaGaussian_parallelTempering_nonvacuity :
    let T := parallelTemperingKernel twoReplicaWithinKernel twoReplicaDensity
      measurable_twoReplicaDensity {s((0 : Fin 2), 1)} (1 / 2)
    let π := temperingTarget (volume : Measure ℝ) twoReplicaDensity
    (¬ HasPositiveDensity T π ∧ ¬ HasAtomPlusDensity T π ∧ ¬ HasEventualPositiveDensity T π) ∧
    (HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π) ∧
    ((∀ μ : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ μ) π)
          atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin 2 → ℝ), IsProbabilityMeasure π' → T.Invariant π' → π' = π)) ∧
    (∀ (μ : Measure (Fin 2 → ℝ)), IsProbabilityMeasure μ → ∀ {f : (Fin 2 → ℝ) → ℝ},
      Measurable f → Integrable f π → ∀ᵐ ω ∂(markovChainLaw μ T),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
          atTop (𝓝 (∫ x, f x ∂π))) := by
  intro T π
  let _ : IsProbabilityMeasure π :=
    temperingTarget_isProbabilityMeasure (volume : Measure ℝ) lintegral_twoReplicaDensity
  let _ (k : Fin 2) : IsProbabilityMeasure
      (replicaTarget (volume : Measure ℝ) twoReplicaDensity k) :=
    replicaTarget_isProbabilityMeasure (volume : Measure ℝ) twoReplicaDensity k
      (lintegral_twoReplicaDensity k)
  have h𝓢 : ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2))).Nonempty := Finset.singleton_nonempty _
  have hdiag : ∀ e ∈ ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2))), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; decide
  have hsing := parallelTempering_singular (volume : Measure ℝ) twoReplicaDensity
    measurable_twoReplicaDensity twoReplicaDensity_pos lintegral_twoReplicaDensity
    twoReplicaWithinKernel h𝓢 hdiag (ω := 1 / 2) (by norm_num) (by norm_num)
  have hmov : ∀ (k : Fin 2) (y : ℝ),
      movingProb (replicaTarget (volume : Measure ℝ) twoReplicaDensity k)
        (fun _ _ ↦ (1 / 2 : ℝ≥0)) y = (2 : ℝ≥0∞)⁻¹ := fun _ _ ↦ by
    rw [movingProb_def, lintegral_const, measure_univ, mul_one]; norm_num
  have hθ_le1 : ∀ (k : Fin 2) (y : ℝ),
      movingProb (replicaTarget (volume : Measure ℝ) twoReplicaDensity k)
        (fun _ _ ↦ (1 / 2 : ℝ≥0)) y ≤ 1 := fun k y ↦ by rw [hmov k y]; norm_num
  have hθ_pos : 0 < temperingMinMovingProb
      (replicaTarget (volume : Measure ℝ) twoReplicaDensity) (fun _ _ _ ↦ (1 / 2 : ℝ≥0)) := by
    rw [temperingMinMovingProb_pos_iff hθ_le1]
    refine ⟨1 / 2, by norm_num, fun k y ↦ ?_⟩
    rw [hmov k y, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hconv := tendsto_supTVDist_and_unique_parallelTempering_of_atomPlusDensity
    (volume : Measure ℝ) measurable_twoReplicaDensity twoReplicaDensity_pos
    lintegral_twoReplicaDensity twoReplicaWithinKernel_invariant
    twoReplicaWithinKernel_hasAtomPlusDensityWith hθ_pos h𝓢 (ω := 1 / 2) (by norm_num) (by norm_num)
  have hinv : T.Invariant π :=
    parallelTemperingKernel_invariant (volume : Measure ℝ) measurable_twoReplicaDensity
      twoReplicaDensity_pos lintegral_twoReplicaDensity twoReplicaWithinKernel_invariant h𝓢
      (ω := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨hsing.2, ⟨hconv.2.1, hconv.2.2.1⟩, ⟨hconv.2.2.2.2.1, hconv.2.2.2.2.2⟩,
    fun μ _ _ hf hint ↦
      ae_tendsto_cesaro_markovChainLaw_of_PS T hinv hconv.2.1 hconv.2.2.1 μ hf hint⟩

end ContinuousGaussianWitnesses

end Papers.arxiv_2608_03353
