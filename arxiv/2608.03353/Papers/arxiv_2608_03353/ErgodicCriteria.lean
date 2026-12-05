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

public import Mathlib.MeasureTheory.SetAlgebra
public import Papers.arxiv_2608_03353.AsymptoticEquivalence
public import Papers.arxiv_2608_03353.ErgodicCore
public import Papers.arxiv_2608_03353.PositiveDensity
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Papers.arxiv_2608_03353.EventualDensity

/-!
# Ergodic Criteria, Domination Sharpness, and Reference-Measure Transfers

This module formalizes ergodicity of the stationary canonical Markov chain, strong and weak laws of
large numbers under the minorant-density criterion `(P) + (S)` and under asymptotic equivalence
`(J) + (L) + (S)`, necessity of the `M • π` domination hypothesis for `L^r` convergence,
measurability of the pointwise total-variation distance under a jointly measurable iterate density
or countable generation `(C)`, and the general reference-measure dictionaries and ergodic-average
transfer theorems for `lam.withDensity p`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.ergodic_shift_markovChainLaw_of_PS`,
  `Papers.arxiv_2608_03353.ergodic_shift_markovChainLaw_of_JLS`,
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_markovChainLaw_of_PS`,
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_markovChainLaw_of_JLS`, and the corresponding
  bounded/dominated `L^r`, `HasLaw`, and `L²`/in-probability weak laws.
* `Papers.arxiv_2608_03353.le_eLpNorm_cesaro_dirac_of_nonneg`,
  `Papers.arxiv_2608_03353.eLpNorm_cesaro_dirac_of_ae_zero`,
  `Papers.arxiv_2608_03353.zeroSpikeObs_lprestriction_family`, and
  `Papers.arxiv_2608_03353.dyadicSpikeObs_single_counterexample`: general Dirac Cesàro lower
  bounds and concrete `[0, 1]` counterexamples showing `μ ≤ M • π` is required in `L^r`.
* `Papers.arxiv_2608_03353.measurable_supTVDist_pow_of_density`,
  `Papers.arxiv_2608_03353.supTVDist_eq_iSup_generateSetAlgebra`, and
  `Papers.arxiv_2608_03353.measurable_supTVDist_pow_of_countablyGenerated`: measurability of
  `x ↦ supTVDist ((T ^ m) x) π`.
* `Papers.arxiv_2608_03353.integral_withDensity_nnreal_eq_integral_mul`,
  `Papers.arxiv_2608_03353.le_smul_withDensity_iff_exists_density_ae_le`,
  `Papers.arxiv_2608_03353.ae_tendsto_cesaro_of_tendsto_withDensity`,
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity`, and
  `Papers.arxiv_2608_03353.tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity`:
  reference-measure dictionaries and general ergodic-average transfer theorems.

## Source correspondence

* `\label{prop:ergodic}` and `\label{rem:ergodichyp}` — `ergodic_shift_markovChainLaw_of_PS`,
  `ergodic_shift_markovChainLaw_of_JLS`, and
  `ergodic_shift_markovChainLaw_of_countablyGenerated_LS`.
* `\label{cor:lln}` and `\label{cor:llnintro}` — `ae_tendsto_cesaro_markovChainLaw_of_PS`,
  `tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_PS`,
  `tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_PS`, the `(J) + (L) + (S)` and `HasLaw`
  variants, `integral_withDensity_nnreal_eq_integral_mul`,
  `le_smul_withDensity_iff_exists_density_ae_le`, and the `withDensity` transfer theorems.
* `\label{rem:lprestriction}` — `le_eLpNorm_cesaro_dirac_of_nonneg`,
  `eLpNorm_cesaro_dirac_of_ae_zero`, `zeroSpikeObs`, `zeroSpikeObs_lprestriction_family`,
  `dyadicSpikeObs`, `dyadicSpikeInitLaw`, and `dyadicSpikeObs_single_counterexample`.
* `\label{prop:weaklaw}` and `\label{rem:whybirkhoff}` —
  `tendsto_integral_abs_kernelObsIter_of_PS`, `tendsto_sq_integral_cesaro_markovChainLaw_of_PS`,
  `tendsto_eLpNorm_two_cesaro_markovChainLaw_of_PS`, `tendstoInMeasure_cesaro_markovChainLaw_of_PS`,
  and their `(J) + (L) + (S)` counterparts.
* `\label{rem:tvnotmeasurable}` — `supTVDist_pow_apply_eq_half_integral_abs_of_density`,
  `measurable_supTVDist_pow_of_density`, `signedSupNorm_eq_sSup_of_isSetAlgebra`,
  `supTVDist_eq_sSup_of_isSetAlgebra`, `supTVDist_eq_iSup_generateSetAlgebra`, and
  `measurable_supTVDist_pow_of_countablyGenerated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology symmDiff

/-! ### Ergodicity and Laws of Large Numbers under `(P) + (S)` and `(J) + (L) + (S)` -/

section ErgodicCriteriaPSAndJLS

variable {𝓧 : Type*} [MeasurableSpace 𝓧]
variable (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]

private theorem pointwise_tendsto_of_PS (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) :
    ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := fun x ↦ by
  simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
    tendsto_supTVDist_of_PS hπ hP hS (Measure.dirac x)

private theorem pointwise_tendsto_of_JLS (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π) :
    ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
  (asymptotic_equivalence_iff_forall_pointwise_tendsto_supTVDist hπ hJ).mp ⟨hS, hL⟩

/-- **Ergodicity of the stationary chain under `(A)`, `(P)`, and `(S)`**. -/
theorem ergodic_shift_markovChainLaw_of_PS (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) : Ergodic (shift 𝓧) (markovChainLaw π T) :=
  ergodic_shift_markovChainLaw_of_pointwise_tendsto T hπ (pointwise_tendsto_of_PS T hπ hP hS)

/-- **Ergodicity of the stationary chain under `(A)`, `(J)`, `(L)`, and `(S)`**. -/
theorem ergodic_shift_markovChainLaw_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) : Ergodic (shift 𝓧) (markovChainLaw π T) :=
  ergodic_shift_markovChainLaw_of_pointwise_tendsto T hπ (pointwise_tendsto_of_JLS T hπ hJ hL hS)

/-- **Ergodicity of the stationary chain under `(C)`, `(A)`, `(L)`, and `(S)`**. -/
theorem ergodic_shift_markovChainLaw_of_countablyGenerated_LS
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π) :
    Ergodic (shift 𝓧) (markovChainLaw π T) :=
  ergodic_shift_markovChainLaw_of_JLS T hπ (hasJointLebesgueDensity_of_countablyGenerated T π) hL hS

/-- **Strong law of large numbers (almost sure)** under `(A)`, `(P)`, and `(S)`. -/
theorem ae_tendsto_cesaro_markovChainLaw_of_PS (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f π) : ∀ᵐ ω ∂(markovChainLaw μ T),
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) μ hf_meas hf_int

/-- **Strong law of large numbers (`L^r` `eLpNorm`, bounded)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) μ hf_meas hf_bdd hr

/-- **Strong law of large numbers (`L^r` integral, bounded)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) μ hf_meas hf_bdd hr

/-- **Strong law of large numbers (`L^r` `eLpNorm`, dominated)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) {μ : Measure 𝓧} {M : ℝ}
    (hM : 1 ≤ M) (hμ_dom : μ ≤ ENNReal.ofReal M • π) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) hM hμ_dom hr hf_meas hf_mem

/-- **Strong law of large numbers (`L^r` integral, dominated)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) {μ : Measure 𝓧} {M : ℝ}
    (hM : 1 ≤ M) (hμ_dom : μ ≤ ENNReal.ofReal M • π) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) hM hμ_dom hr hf_meas hf_mem

/-- Almost sure strong law on any `HasLaw` realization under `(A)`, `(P)`, and `(S)`. -/
theorem ae_tendsto_cesaro_of_hasLaw_of_PS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f π) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)) atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_of_hasLaw_of_pointwise_tendsto T hπ (pointwise_tendsto_of_PS T hπ hP hS) μ hX
    hf_meas hf_int

/-- Bounded `L^r` (`eLpNorm`) law on any `HasLaw` realization under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_PS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) μ hX hf_meas hf_bdd hr

/-- Bounded `L^r` integral law on any `HasLaw` realization under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_of_bounded_of_hasLaw_of_PS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π| ^ r ∂P) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) μ hX hf_meas hf_bdd hr

/-- Dominated `L^r` (`eLpNorm`) law on any `HasLaw` realization under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_PS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) hM hμ_dom hX hr hf_meas hf_mem

/-- Dominated `L^r` integral law on any `HasLaw` realization under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_of_dominated_of_hasLaw_of_PS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hP : HasMinorantDensity T π)
    (hS : HasAsymptoticAbsCont T π) {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π| ^ r ∂P) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_PS T hπ hP hS) hM hμ_dom hX hr hf_meas hf_mem

/-- **Strong law of large numbers (almost sure)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem ae_tendsto_cesaro_markovChainLaw_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f π) : ∀ᵐ ω ∂(markovChainLaw μ T),
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hf_meas hf_int

/-- **Strong law (`L^r` `eLpNorm`, bounded)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hf_meas hf_bdd hr

/-- **Strong law (`L^r` integral, bounded)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hf_meas hf_bdd hr

/-- **Strong law (`L^r` `eLpNorm`, dominated)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) hM hμ_dom hr hf_meas hf_mem

/-- **Strong law (`L^r` integral, dominated)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M)
    (hμ_dom : μ ≤ ENNReal.ofReal M • π) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) hM hμ_dom hr hf_meas hf_mem

/-- Almost sure strong law on any `HasLaw` realization under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem ae_tendsto_cesaro_of_hasLaw_of_JLS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f π) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω)) atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hX hf_meas hf_int

/-- Bounded `L^r` (`eLpNorm`) law on any `HasLaw` realization under `(A)`, `(J)`, `(L)`, `(S)`. -/
theorem tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_JLS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hX hf_meas hf_bdd hr

/-- Bounded `L^r` integral law on any `HasLaw` realization under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_integral_rpow_cesaro_of_bounded_of_hasLaw_of_JLS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P)
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π| ^ r ∂P) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_of_bounded_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hX hf_meas hf_bdd hr

/-- Dominated `L^r` (`eLpNorm`) law on any `HasLaw` realization under `(A)`, `(J)`, `(L)`, `(S)`. -/
theorem tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_JLS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π)
    {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M) (hμ_dom : μ ≤ ENNReal.ofReal M • π)
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π) (ENNReal.ofReal r) P) atTop (𝓝 0) :=
  tendsto_eLpNorm_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) hM hμ_dom hX hr hf_meas hf_mem

/-- Dominated `L^r` integral law on any `HasLaw` realization under `(A)`, `(J)`, `(L)`, `(S)`. -/
theorem tendsto_integral_rpow_cesaro_of_dominated_of_hasLaw_of_JLS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → 𝓧} (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π)
    {μ : Measure 𝓧} {M : ℝ} (hM : 1 ≤ M) (hμ_dom : μ ≤ ENNReal.ofReal M • π)
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw μ T) P) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) (hf_mem : MemLp f (ENNReal.ofReal r) π) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (X k ω) -
      ∫ x, f x ∂π| ^ r ∂P) atTop (𝓝 0) :=
  tendsto_integral_rpow_cesaro_of_dominated_of_hasLaw_of_pointwise_tendsto T hπ
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) hM hμ_dom hX hr hf_meas hf_mem

/-- Countably generated specialization of the strong law of large numbers under `(L)` and `(S)`. -/
theorem ergodic_averages_of_countablyGenerated_LS [MeasurableSpace.CountablyGenerated 𝓧]
    (hπ : T.Invariant π) (hL : HasAsymptoticDomination T π) (hS : HasAsymptoticAbsCont T π) :
    (∀ (μ : Measure 𝓧), IsProbabilityMeasure μ → ∀ {f : 𝓧 → ℝ}, Measurable f → Integrable f π →
      ∀ᵐ ω ∂(markovChainLaw μ T),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
          atTop (𝓝 (∫ x, f x ∂π))) ∧
    (∀ (μ : Measure 𝓧), IsProbabilityMeasure μ → ∀ {f : 𝓧 → ℝ} {C r : ℝ},
      Measurable f → (∀ x, |f x| ≤ C) → 1 ≤ r →
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
        ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
        ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0)) ∧
    (∀ {μ : Measure 𝓧} {M r : ℝ} {f : 𝓧 → ℝ}, 1 ≤ M → μ ≤ ENNReal.ofReal M • π → 1 ≤ r →
      Measurable f → MemLp f (ENNReal.ofReal r) π →
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
        ∫ x, f x ∂π) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
        ∫ x, f x ∂π| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0)) := by
  have hJ := hasJointLebesgueDensity_of_countablyGenerated T π
  exact ⟨fun μ _ _ hf hi ↦ ae_tendsto_cesaro_markovChainLaw_of_JLS T hπ hJ hL hS μ hf hi,
    fun μ _ _ _ _ hf hC hr ↦
      ⟨tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_JLS T hπ hJ hL hS μ hf hC hr,
       tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_JLS T hπ hJ hL hS μ hf hC hr⟩,
    fun hM hdom hr hf hmem ↦
      ⟨tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_JLS T hπ hJ hL hS hM hdom hr hf hmem,
       tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_JLS T hπ hJ hL hS hM hdom hr hf
         hmem⟩⟩

private theorem abs_integral_sub_integral_le_two_mul_supTVDist' {α β : Measure 𝓧}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {φ : 𝓧 → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : |∫ x, φ x ∂α - ∫ x, φ x ∂β| ≤ 2 * C * supTVDist α β := by
  set s : SignedMeasure 𝓧 := α.toSignedMeasure - β.toSignedMeasure
  have hs0 : s Set.univ = 0 := by rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]; simp
  set p := s.toJordanDecomposition.posPart; set q := s.toJordanDecomposition.negPart
  have hadd : α + q = β + p := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp <| by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact (sub_eq_sub_iff_add_eq_add.mp s.toSignedMeasure_toJordanDecomposition.symm).trans
      (add_comm _ _)
  have hint : ∀ (ν : Measure 𝓧) [IsFiniteMeasure ν], Integrable φ ν := fun ν _ ↦
    (integrable_const C).mono' hφ.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)
  have hsum : ∫ x, φ x ∂α + ∫ x, φ x ∂q = ∫ x, φ x ∂β + ∫ x, φ x ∂p := by
    rw [← integral_add_measure (hint α) (hint q), hadd, integral_add_measure (hint β) (hint p)]
  have hbd : ∀ (ν : Measure 𝓧) [IsFiniteMeasure ν],
      ν.real Set.univ = supTVDist α β → |∫ x, φ x ∂ν| ≤ C * supTVDist α β := fun ν _ hm ↦
    abs_integral_le_integral_abs.trans <| (integral_mono (hint ν).abs (integrable_const C)
      hC).trans_eq (by rw [integral_const, smul_eq_mul, hm, mul_comm])
  have hp_bd := hbd p ((posPart_real_univ_eq_signedSupNorm hs0).trans
    (supTVDist_eq_signedSupNorm_sub α β).symm)
  have hq_bd := hbd q ((negPart_real_univ_eq_signedSupNorm hs0).trans
    (supTVDist_eq_signedSupNorm_sub α β).symm)
  rw [show ∫ x, φ x ∂α - ∫ x, φ x ∂β = ∫ x, φ x ∂p - ∫ x, φ x ∂q by linarith]
  exact (abs_sub _ _).trans (by linarith)

/-- For bounded `π`-centered measurable `f`, pointwise TV convergence implies
`∫ x, |kernelObsIter T m f x| ∂π → 0`. -/
theorem tendsto_integral_abs_kernelObsIter_of_pointwise_tendsto
    (hconv : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0))
    {f : 𝓧 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    (hf_zero : ∫ x, f x ∂π = 0) :
    Tendsto (fun m : ℕ ↦ ∫ x, |kernelObsIter T m f x| ∂π) atTop (𝓝 0) := by
  have hpt : ∀ x : 𝓧, Tendsto (fun m : ℕ ↦ |kernelObsIter T m f x|) atTop (𝓝 0) := fun x ↦ by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      (by simpa using (hconv x).const_mul (2 * C))
    rw [kernelObsIter_def]
    simpa only [hf_zero, sub_zero] using abs_integral_sub_integral_le_two_mul_supTVDist'
      hf_meas hf_bdd (α := (T ^ m : Kernel 𝓧 𝓧) x) (β := π)
  have hm : ∀ m : ℕ, AEStronglyMeasurable (fun x ↦ |kernelObsIter T m f x|) π := fun m ↦
    (continuous_abs.measurable.comp (measurable_kernelObsIter T m hf_meas)).aestronglyMeasurable
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    hm (integrable_const C) (fun m ↦ Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using abs_kernelObsIter_le T m hf_meas hf_bdd x)
    (Eventually.of_forall hpt)

/-- Decay `∫ x, |kernelObsIter T m f x| ∂π → 0` for bounded centered `f` under `(A)`, `(P)`, `(S)`.
-/
theorem tendsto_integral_abs_kernelObsIter_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (hf_zero : ∫ x, f x ∂π = 0) :
    Tendsto (fun m : ℕ ↦ ∫ x, |kernelObsIter T m f x| ∂π) atTop (𝓝 0) :=
  tendsto_integral_abs_kernelObsIter_of_pointwise_tendsto T (pointwise_tendsto_of_PS T hπ hP hS)
    hf_meas hf_bdd hf_zero

/-- Decay `∫ x, |kernelObsIter T m f x| ∂π → 0` for bounded centered `f` under `(A)`, `(J)`, `(L)`,
`(S)`. -/
theorem tendsto_integral_abs_kernelObsIter_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (hf_zero : ∫ x, f x ∂π = 0) :
    Tendsto (fun m : ℕ ↦ ∫ x, |kernelObsIter T m f x| ∂π) atTop (𝓝 0) :=
  tendsto_integral_abs_kernelObsIter_of_pointwise_tendsto T
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) hf_meas hf_bdd hf_zero

/-- **Weak law of large numbers (`L²` integral)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_sq_integral_cesaro_markovChainLaw_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) ^ 2 ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_sq_integral_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_PS T hπ hP hS) μ hf_meas hf_bdd

/-- **Weak law of large numbers (`L²` `eLpNorm`)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendsto_eLpNorm_two_cesaro_markovChainLaw_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) 2 (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_PS T hπ hP hS) μ hf_meas hf_bdd

/-- **Weak law of large numbers (convergence in probability)** under `(A)`, `(P)`, and `(S)`. -/
theorem tendstoInMeasure_cesaro_markovChainLaw_of_PS (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    TendstoInMeasure (markovChainLaw μ T)
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (fun _ ↦ ∫ x, f x ∂π) :=
  tendstoInMeasure_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_PS T hπ hP hS) μ hf_meas hf_bdd

/-- **Weak law of large numbers (`L²` integral)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_sq_integral_cesaro_markovChainLaw_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) ^ 2 ∂(markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_sq_integral_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hf_meas hf_bdd

/-- **Weak law of large numbers (`L²` `eLpNorm`)** under `(A)`, `(J)`, `(L)`, and `(S)`. -/
theorem tendsto_eLpNorm_two_cesaro_markovChainLaw_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x ∂π) 2 (markovChainLaw μ T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hf_meas hf_bdd

/-- **Weak law of large numbers (convergence in probability)** under `(A)`, `(J)`, `(L)`, `(S)`. -/
theorem tendstoInMeasure_cesaro_markovChainLaw_of_JLS (hπ : T.Invariant π)
    (hJ : HasJointLebesgueDensity T π) (hL : HasAsymptoticDomination T π)
    (hS : HasAsymptoticAbsCont T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    TendstoInMeasure (markovChainLaw μ T)
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop (fun _ ↦ ∫ x, f x ∂π) :=
  tendstoInMeasure_cesaro_markovChainLaw_of_pointwise_tendsto T
    (pointwise_tendsto_of_JLS T hπ hJ hL hS) μ hf_meas hf_bdd

end ErgodicCriteriaPSAndJLS

/-! ### Necessity of Domination in `L^r` and Measurability of Pointwise Total Variation -/

section LpRestrictionAndTVMeasurability

section LpRestrictionGeneral

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem ae_eval_zero_eq_of_dirac (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {f : 𝓧 → ℝ}
    (hf : Measurable f) (x : 𝓧) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) T), f (ω 0) = f x := by
  set E : Set 𝓧 := {y : 𝓧 | f y = f x}
  have hE : MeasurableSet E := hf (measurableSet_singleton (f x))
  rw [ae_iff]
  have hpre : {ω : ℕ → 𝓧 | ¬ f (ω 0) = f x} = pathCoord 0 ⁻¹' Eᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pathCoord 0) hE.compl,
    markovChainLaw_map_pathCoord, pow_zero, Kernel.one_def, Measure.id_comp,
    Measure.dirac_apply' x hE.compl, indicator_of_notMem (by simp [E])]

/-- For any nonnegative measurable observable `f : 𝓧 → ℝ`, starting state `x : 𝓧`, `1 ≤ n`, and
`1 ≤ r`, the `L^r(ℙ_{δ_x})` norm of the `n`-step Cesàro average is bounded below by
`(n : ℝ≥0∞)⁻¹ * ENNReal.ofReal |f x| = ENNReal.ofReal (|f x| / n)`. -/
theorem le_eLpNorm_cesaro_dirac_of_nonneg (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ} (hf : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (x : 𝓧) :
    (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal |f x| ≤
      eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        (ENNReal.ofReal r) (markovChainLaw (Measure.dirac x) T) := by
  set P := markovChainLaw (Measure.dirac x) T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlhs_eq : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal |f x| =
      ENNReal.ofReal ((n : ℝ)⁻¹ * |f x|) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
      ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
  have hr_ne : ENNReal.ofReal r ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le hr)
  have hconst : eLpNorm (fun _ : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * |f x|) (ENNReal.ofReal r) P =
      ENNReal.ofReal ((n : ℝ)⁻¹ * |f x|) := by
    rw [eLpNorm_const _ hr_ne (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.mpr hn_pos.le) (abs_nonneg _))]
  rw [hlhs_eq, ← hconst]
  refine eLpNorm_mono_ae measurable_const.aestronglyMeasurable ?_
  filter_upwards [ae_eval_zero_eq_of_dirac T hf x] with ω hω0
  have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hsum_ge : f x ≤ ∑ k ∈ Finset.range n, f (ω k) :=
    hω0 ▸ Finset.single_le_sum (fun k _ ↦ hf_nn (ω k)) h0_mem
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, f (ω k) := (hf_nn x).trans hsum_ge
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (abs_nonneg _)),
    abs_of_nonneg (hf_nn x),
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nn)]
  exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)

/-- When `T.Invariant π` and `T x ≪ π`, any measurable observable `f : 𝓧 → ℝ` (of arbitrary sign)
vanishing `π`-almost everywhere has exact `L^r(ℙ_{δ_x})` Cesàro norm `ENNReal.ofReal (|f x| / n)`
for every `1 ≤ n` and `1 ≤ r`, while `eLpNorm f (ENNReal.ofReal r) π = 0`. -/
theorem eLpNorm_cesaro_dirac_of_ae_zero {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} (hπ : T.Invariant π) {x : 𝓧}
    (hx_ac : T x ≪ π) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 ≤ r) {f : 𝓧 → ℝ}
    (hf : Measurable f) (hf0 : f =ᵐ[π] 0) :
    eLpNorm f (ENNReal.ofReal r) π = 0 ∧
      eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        (ENNReal.ofReal r) (markovChainLaw (Measure.dirac x) T) =
        ENNReal.ofReal (|f x| / (n : ℝ)) := by
  refine ⟨by simpa using eLpNorm_congr_ae hf0, ?_⟩
  set P := markovChainLaw (Measure.dirac x) T
  have hpow_ac : ∀ k : ℕ, 1 ≤ k → (T ^ k : Kernel 𝓧 𝓧) x ≪ π := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa only [pow_one] using hx_ac
    | succ m _ ih =>
      have hstep : (T ^ (m + 1) : Kernel 𝓧 𝓧) x = T ∘ₘ ((T ^ m : Kernel 𝓧 𝓧) x) := by
        rw [Nat.add_comm m 1, ProbabilityTheory.Kernel.pow_add, pow_one,
          ProbabilityTheory.Kernel.comp_apply]
      rw [hstep]
      exact ac_comp_of_invariant hπ ih
  have hk_zero : ∀ k : ℕ, 1 ≤ k → ∀ᵐ ω ∂P, f (ω k) = 0 := fun k hk ↦ by
    set Z : Set 𝓧 := {y : 𝓧 | f y ≠ 0}
    have hZ : MeasurableSet Z := (hf (measurableSet_singleton 0)).compl
    have hπZ : π Z = 0 := ae_iff.mp hf0
    rw [ae_iff]
    have hpre : {ω : ℕ → 𝓧 | ¬ f (ω k) = 0} = pathCoord k ⁻¹' Z := rfl
    rw [hpre, ← Measure.map_apply (measurable_pathCoord k) hZ,
      markovChainLaw_map_pathCoord, Measure.dirac_bind (T ^ k : Kernel 𝓧 𝓧).measurable x]
    exact hpow_ac k hk hπZ
  have hae_sum : (fun ω : ℕ → 𝓧 ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) =ᵐ[P]
      fun _ ↦ (n : ℝ)⁻¹ * f x := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.Ico 1 n, f (ω k) = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
        hk_zero k (Finset.mem_Ico.mp hk).1
    filter_upwards [ae_eval_zero_eq_of_dirac T hf x, hall] with ω hω0 hωk
    congr 1
    rw [Finset.sum_eq_single 0]
    · exact hω0
    · intro k hk hk0
      exact hωk k (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk0, Finset.mem_range.mp hk⟩)
    · exact fun h_abs ↦ absurd (Finset.mem_range.mpr hn) h_abs
  have hr_ne : ENNReal.ofReal r ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le hr)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eLpNorm_congr_ae hae_sum, eLpNorm_const _ hr_ne (IsProbabilityMeasure.ne_zero P),
    measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs,
    abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]

end LpRestrictionGeneral

section LpRestrictionConcrete

/-- Family of spike observables `f_m : [0, 1] → ℝ` (`f_m(0) = m`, `f_m(x) = 0` for `x ≠ 0`)
illustrating failure of uniform `L^r` control from `δ_0` without `μ ≤ M • π`. -/
noncomputable def zeroSpikeObs (m : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if x.1 = 0 then (m : ℝ) else 0

theorem zeroSpikeObs_def (m : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    zeroSpikeObs m x = if x.1 = 0 then (m : ℝ) else 0 := rfl

@[fun_prop]
theorem measurable_zeroSpikeObs (m : ℕ) : Measurable (zeroSpikeObs m) :=
  Measurable.ite (measurable_subtype_coe (measurableSet_singleton 0)) measurable_const
    measurable_const

/-- Concrete witness on `[0, 1]` for the necessity of `μ ≤ M • π` in the `L^r` ergodic theorem:
`T = Kernel.const _ unitIntervalLebesgue` and `π = unitIntervalLebesgue` satisfy `(A)`, `(D)`,
`(P)`, and `(S)`, and for every `m : ℕ` and `1 ≤ r`, `zeroSpikeObs m` lies in `L^r(π)` with
`eLpNorm (zeroSpikeObs m) (ENNReal.ofReal r) π = 0`, yet for every `n ≥ 1` the `L^r(ℙ_{δ_0})`
norm of the `n`-step Cesàro average equals `ENNReal.ofReal ((m : ℝ) / n)`. -/
theorem zeroSpikeObs_lprestriction_family :
    let π := unitIntervalLebesgue
    let T := Kernel.const (Set.Icc (0 : ℝ) 1) π
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    T.Invariant π ∧ HasPositiveDensity T π ∧ HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π ∧
      ∀ (m n : ℕ) {r : ℝ}, 1 ≤ n → 1 ≤ r →
        MemLp (zeroSpikeObs m) (ENNReal.ofReal r) π ∧
        eLpNorm (zeroSpikeObs m) (ENNReal.ofReal r) π = 0 ∧
        eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, zeroSpikeObs m (ω k))
          (ENNReal.ofReal r) (markovChainLaw (Measure.dirac x₀) T) =
          ENNReal.ofReal ((m : ℝ) / (n : ℝ)) := by
  intro π T x₀
  have hinv : T.Invariant π := by simp [Kernel.Invariant, T]
  have hD : HasPositiveDensity T π :=
    ⟨fun _ _ ↦ 1, measurable_const, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ by simp [T]⟩
  have hE : HasEventualPositiveDensity T π := hD.hasEventualPositiveDensity
  refine ⟨hinv, hD, hE.hasMinorantDensity, hE.hasAsymptoticAbsCont, fun m n {r} hn hr ↦ ?_⟩
  have hae0 : zeroSpikeObs m =ᵐ[π] 0 := by
    change ∀ᵐ x ∂π, zeroSpikeObs m x = 0
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton x₀)
    by_cases hx0 : x.1 = 0
    · exact Subtype.ext hx0
    · exact absurd (by simp [zeroSpikeObs, hx0] : zeroSpikeObs m x = 0) hx
  have hmem : MemLp (zeroSpikeObs m) (ENNReal.ofReal r) π := MemLp.zero.ae_eq hae0.symm
  obtain ⟨hnorm0, hdir⟩ := eLpNorm_cesaro_dirac_of_ae_zero hinv (x := x₀)
    (by simp [T, Measure.AbsolutelyContinuous.rfl]) hn hr (measurable_zeroSpikeObs m) hae0
  have hval : |zeroSpikeObs m x₀| = (m : ℝ) := by simp [zeroSpikeObs, x₀]
  rw [hval] at hdir
  exact ⟨hmem, hnorm0, hdir⟩

/-- The `m`-th dyadic point `2^{-(m+1)}` in `Set.Icc (0 : ℝ) 1`. -/
noncomputable def dyadicUnitPt (m : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 / 2 : ℝ) ^ (m + 1), ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩

theorem dyadicUnitPt_def (m : ℕ) :
    (dyadicUnitPt m).1 = (1 / 2 : ℝ) ^ (m + 1) := rfl

private theorem dyadicUnitPt_injective : Function.Injective dyadicUnitPt := fun m₁ m₂ h ↦ by
  have hval : ((1 / 2 : ℝ) ^ (m₁ + 1)) = (1 / 2 : ℝ) ^ (m₂ + 1) := congrArg Subtype.val h
  exact Nat.succ.inj (pow_right_injective₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hval)

/-- Single unbounded nonnegative measurable observable on `[0, 1]` supported on `{2^{-(m+1)}}` with
values `4^{m+1}`, vanishing `unitIntervalLebesgue`-almost everywhere. -/
noncomputable def dyadicSpikeObs (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  (⨆ m : ℕ, ({dyadicUnitPt m} : Set (Set.Icc (0 : ℝ) 1)).indicator
    (fun _ ↦ ((4 : ℝ≥0∞) ^ (m + 1))) x).toReal

theorem dyadicSpikeObs_def (x : Set.Icc (0 : ℝ) 1) :
    dyadicSpikeObs x = (⨆ m : ℕ, ({dyadicUnitPt m} : Set (Set.Icc (0 : ℝ) 1)).indicator
      (fun _ ↦ ((4 : ℝ≥0∞) ^ (m + 1))) x).toReal := rfl

@[fun_prop]
theorem measurable_dyadicSpikeObs : Measurable dyadicSpikeObs :=
  (Measurable.iSup fun m ↦ measurable_const.indicator
    (measurableSet_singleton (dyadicUnitPt m))).ennreal_toReal

/-- Atomic initial probability law `∑_{m ≥ 0} 2^{-(m+1)} δ_{2^{-(m+1)}}` on `[0, 1]`. -/
noncomputable def dyadicSpikeInitLaw : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.sum fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (dyadicUnitPt m)

theorem dyadicSpikeInitLaw_def :
    dyadicSpikeInitLaw =
      Measure.sum fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (dyadicUnitPt m) := rfl

/-- Single-observable counterexample showing that the `M • π` domination hypothesis in the `L^r`
ergodic theorem cannot be dropped: on `[0, 1]` with `T = Kernel.const _ unitIntervalLebesgue` and
`π = unitIntervalLebesgue`, `dyadicSpikeInitLaw` is a probability measure and `dyadicSpikeObs`
belongs to `L^r(π)` with `∫ dyadicSpikeObs dπ = 0` and `eLpNorm dyadicSpikeObs r π = 0`, yet for
every `1 ≤ n` and `1 ≤ r` the `L^r(markovChainLaw dyadicSpikeInitLaw T)` norm of the `n`-step
Cesàro average is `⊤`, so `L^r` convergence fails. -/
theorem dyadicSpikeObs_single_counterexample :
    let π := unitIntervalLebesgue
    let T := Kernel.const (Set.Icc (0 : ℝ) 1) π
    IsProbabilityMeasure dyadicSpikeInitLaw ∧
      ∀ {r : ℝ}, 1 ≤ r →
        MemLp dyadicSpikeObs (ENNReal.ofReal r) π ∧
        eLpNorm dyadicSpikeObs (ENNReal.ofReal r) π = 0 ∧
        ∫ x, dyadicSpikeObs x ∂π = 0 ∧
        (∀ n : ℕ, 1 ≤ n →
          eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dyadicSpikeObs (ω k) -
            ∫ x, dyadicSpikeObs x ∂π) (ENNReal.ofReal r)
            (markovChainLaw dyadicSpikeInitLaw T) = ⊤) ∧
        ¬ Tendsto (fun n : ℕ ↦
          eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dyadicSpikeObs (ω k) -
            ∫ x, dyadicSpikeObs x ∂π) (ENNReal.ofReal r)
            (markovChainLaw dyadicSpikeInitLaw T)) atTop (𝓝 0) := by
  intro π T
  have hprob : IsProbabilityMeasure dyadicSpikeInitLaw := ⟨by
    rw [dyadicSpikeInitLaw_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      ENNReal.mul_inv_cancel (by simp) (by simp)]⟩
  refine ⟨hprob, fun {r} hr ↦ ?_⟩
  have hval : ∀ m : ℕ, dyadicSpikeObs (dyadicUnitPt m) = (4 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [dyadicSpikeObs_def]
    have hsup : (⨆ k : ℕ, ({dyadicUnitPt k} : Set _).indicator
        (fun _ ↦ ((4 : ℝ≥0∞) ^ (k + 1))) (dyadicUnitPt m)) = (4 : ℝ≥0∞) ^ (m + 1) := by
      refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le m (by simp))
      by_cases hkm : k = m
      · subst hkm; simp
      · rw [indicator_of_notMem]; · exact zero_le
        · simpa [mem_singleton_iff] using fun h ↦ hkm (dyadicUnitPt_injective h.symm)
    rw [hsup]; simp
  have hnn : ∀ x, 0 ≤ dyadicSpikeObs x := fun _ ↦ ENNReal.toReal_nonneg
  have hae0 : dyadicSpikeObs =ᵐ[π] 0 := by
    change ∀ᵐ x ∂π, dyadicSpikeObs x = 0
    rw [ae_iff]
    have hsub : {x : Set.Icc (0 : ℝ) 1 | ¬ dyadicSpikeObs x = 0} ⊆ Set.range dyadicUnitPt := by
      intro x hx
      by_contra hnot
      apply hx
      have h0 : ∀ m : ℕ, ({dyadicUnitPt m} : Set _).indicator
          (fun _ ↦ ((4 : ℝ≥0∞) ^ (m + 1))) x = 0 := fun m ↦
        indicator_of_notMem (fun hm ↦ hnot ⟨m, (mem_singleton_iff.mp hm).symm⟩) _
      simp [dyadicSpikeObs_def, h0]
    refine measure_mono_null hsub ?_
    exact (Set.countable_range dyadicUnitPt).measure_zero π
  have hmem : MemLp dyadicSpikeObs (ENNReal.ofReal r) π := MemLp.zero.ae_eq hae0.symm
  have hnorm0 : eLpNorm dyadicSpikeObs (ENNReal.ofReal r) π = 0 := by
    simpa using eLpNorm_congr_ae hae0
  have hint0 : ∫ x, dyadicSpikeObs x ∂π = 0 := by simpa using integral_congr_ae hae0
  have htop : ∀ n : ℕ, 1 ≤ n →
      eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dyadicSpikeObs (ω k) -
        ∫ x, dyadicSpikeObs x ∂π) (ENNReal.ofReal r)
        (markovChainLaw dyadicSpikeInitLaw T) = ⊤ := fun n hn ↦ by
    rw [hint0]
    simp only [sub_zero]
    rw [eq_top_iff]
    refine le_of_tendsto (x := atTop)
      (f := fun m : ℕ ↦ (n : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (m + 1)) ?_ ?_
    · have hpow_top : Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞) ^ (m + 1)) atTop (𝓝 ⊤) :=
        (tendsto_add_atTop_iff_nat 1).mpr
          (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr (by norm_num))
      simpa [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))] using
        ENNReal.Tendsto.const_mul hpow_top (Or.inr (ENNReal.inv_ne_top.mpr
          (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')))
    · refine Eventually.of_forall fun m ↦ ?_
      have hle_init : ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (dyadicUnitPt m) ≤
          dyadicSpikeInitLaw := by
        rw [dyadicSpikeInitLaw_def]
        exact Measure.le_sum
          (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (dyadicUnitPt k)) m
      have hle_law : ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • markovChainLaw (Measure.dirac (dyadicUnitPt m)) T ≤
          markovChainLaw dyadicSpikeInitLaw T := Measure.le_iff.mpr fun B hB ↦ by
        rw [smul_apply, smul_eq_mul, markovChainLaw_apply_eq_lintegral_dirac T _ hB,
          markovChainLaw_apply_eq_lintegral_dirac T _ hB]
        calc
          ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) *
              ∫⁻ x, markovChainLaw (Measure.dirac x) T B ∂Measure.dirac (dyadicUnitPt m) =
            ∫⁻ x, markovChainLaw (Measure.dirac x) T B ∂
              (((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (dyadicUnitPt m)) := by
            rw [lintegral_smul_measure, smul_eq_mul]
          _ ≤ ∫⁻ x, markovChainLaw (Measure.dirac x) T B ∂dyadicSpikeInitLaw :=
            lintegral_mono' hle_init le_rfl
      have h1 := eLpNorm_mono_measure (p := ENNReal.ofReal r)
        (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dyadicSpikeObs (ω k)) hle_law
      have hc_ne : ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by simp)
      rw [eLpNorm_smul_measure_of_ne_zero hc_ne, smul_eq_mul, one_div, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (zero_le_one.trans hr)] at h1
      have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
      have hc_le_one : ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ≤ 1 :=
        pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr (by norm_num))
      have hc_rpow : ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ≤ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ^ r⁻¹ := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge hc_le_one hr_inv_le
      have hdir := le_eLpNorm_cesaro_dirac_of_nonneg T hn hr measurable_dyadicSpikeObs hnn
        (dyadicUnitPt m)
      rw [hval m, abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat] at hdir
      calc
        (n : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) ^ (m + 1) =
            ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) * ((n : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞) ^ (m + 1)) := by
          rw [mul_left_comm, ← mul_pow]
          congr 2
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ^ r⁻¹ *
            eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dyadicSpikeObs (ω k))
              (ENNReal.ofReal r) (markovChainLaw (Measure.dirac (dyadicUnitPt m)) T) :=
          mul_le_mul' hc_rpow hdir
        _ ≤ _ := h1
  refine ⟨hmem, hnorm0, hint0, htop, fun hc ↦ ?_⟩
  have hc' := (tendsto_add_atTop_iff_nat 1).mpr hc
  have hconst_top : (fun k : ℕ ↦
      eLpNorm (fun ω ↦ ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), dyadicSpikeObs (ω j) - ∫ x, dyadicSpikeObs x ∂π)
        (ENNReal.ofReal r) (markovChainLaw dyadicSpikeInitLaw T)) = fun _ ↦ ⊤ := by
    ext k; exact htop (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  rw [hconst_top] at hc'
  exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc')

end LpRestrictionConcrete

section TVMeasurability

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- When `(T ^ m)` admits a jointly measurable `π`-density `t_m`, the `m`-step pointwise total
variation distance equals `(1 / 2) * ∫ y, |(t_m x y : ℝ) - 1| ∂π` for every `x : 𝓧`. -/
theorem supTVDist_pow_apply_eq_half_integral_abs_of_density {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {m : ℕ} {t_m : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t_m))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      (T ^ m : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t_m x y : ℝ≥0∞) ∂π) (x : 𝓧) :
    supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) π =
      (1 / 2 : ℝ) * ∫ y, |(t_m x y : ℝ) - 1| ∂π := by
  have hTx : (T ^ m : Kernel 𝓧 𝓧) x = π.withDensity (fun y ↦ (t_m x y : ℝ≥0∞)) := by
    ext A hA; rw [hker x A hA, withDensity_apply _ hA]
  have htx_meas : Measurable fun y ↦ (t_m x y : ℝ≥0∞) :=
    ht.of_uncurry_left.coe_nnreal_ennreal
  have htx_int : ∫⁻ y, (t_m x y : ℝ≥0∞) ∂π = 1 :=
    lintegral_density_eq_one_of_isMarkovKernel hker x
  conv_lhs => rw [hTx]; rhs; rw [← withDensity_one (μ := π)]
  rw [supTVDist_withDensity_eq_half_integral_abs htx_meas measurable_one
    (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)
    (Eventually.of_forall fun _ ↦ ENNReal.one_lt_top)
    htx_int (by simp)]
  simp only [Pi.one_apply, ENNReal.coe_toReal, ENNReal.toReal_one]

/-- If `(T ^ m)` admits a jointly measurable `π`-density `t_m`, then
`x ↦ supTVDist ((T ^ m) x) π` is measurable on any measurable space `(𝓧, 𝓑_𝓧)`. -/
theorem measurable_supTVDist_pow_of_density {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {m : ℕ} {t_m : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t_m))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      (T ^ m : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t_m x y : ℝ≥0∞) ∂π) :
    Measurable fun x : 𝓧 ↦ supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) π := by
  have hfun : (fun x : 𝓧 ↦ supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) π) =
      fun x : 𝓧 ↦ (1 / 2 : ℝ) *
        (∫⁻ y, ENNReal.ofReal |(t_m x y : ℝ) - 1| ∂π).toReal := by
    ext x
    rw [supTVDist_pow_apply_eq_half_integral_abs_of_density ht hker x]
    congr 1
    have hg_meas : Measurable fun y ↦ |(t_m x y : ℝ) - 1| :=
      continuous_abs.measurable.comp (ht.of_uncurry_left.coe_nnreal_real.sub measurable_const)
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hg_meas.aestronglyMeasurable
  rw [hfun]
  have hjoint : Measurable fun q : 𝓧 × 𝓧 ↦ ENNReal.ofReal |(t_m q.1 q.2 : ℝ) - 1| :=
    (continuous_abs.measurable.comp (ht.coe_nnreal_real.sub measurable_const)).ennreal_ofReal
  exact measurable_const.mul hjoint.lintegral_prod_right.ennreal_toReal

private theorem abs_measureReal_sub_le_symmDiff {P : Measure 𝓧} [IsFiniteMeasure P]
    {A B : Set 𝓧} : |P.real A - P.real B| ≤ P.real (A ∆ B) := by
  classical
  have hAB : P.real A - P.real B ≤ P.real (A ∆ B) := sub_le_iff_le_add'.mpr <|
    (measureReal_mono (fun x hx ↦ if hxB : x ∈ B then Or.inl hxB else Or.inr ⟨hx, hxB⟩)).trans <|
      (measureReal_union_le B (A \ B)).trans <|
        add_le_add le_rfl (measureReal_mono subset_union_left)
  have hBA : P.real B - P.real A ≤ P.real (A ∆ B) := sub_le_iff_le_add'.mpr <|
    (measureReal_mono (fun x hx ↦ if hxA : x ∈ A then Or.inl hxA else Or.inr ⟨hx, hxA⟩)).trans <|
      (measureReal_union_le A (B \ A)).trans <|
        add_le_add le_rfl (measureReal_mono subset_union_right)
  exact abs_le.mpr ⟨by linarith, hAB⟩

/-- For any generating algebra of sets `𝒜₀` (`IsSetAlgebra 𝒜₀` and `‹MeasurableSpace 𝓧› =
MeasurableSpace.generateFrom 𝒜₀`) and any finite signed measure `h`, `signedSupNorm h` equals the
supremum of `|h A|` over `A ∈ 𝒜₀`. -/
theorem signedSupNorm_eq_sSup_of_isSetAlgebra {𝒜₀ : Set (Set 𝓧)}
    (h𝒜₀ : MeasureTheory.IsSetAlgebra 𝒜₀)
    (hgen : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom 𝒜₀) (h : SignedMeasure 𝓧) :
    signedSupNorm h = sSup ((fun A ↦ |h A|) '' 𝒜₀) := by
  have hsub : 𝒜₀ ⊆ {A : Set 𝓧 | MeasurableSet A} := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hne : ((fun A ↦ |h A|) '' 𝒜₀).Nonempty := ⟨|h ∅|, ∅, h𝒜₀.empty_mem, rfl⟩
  have hbdd : BddAbove ((fun A ↦ |h A|) '' 𝒜₀) :=
    (bddAbove_signedSupNorm_image h).mono (Set.image_mono hsub)
  refine le_antisymm (signedSupNorm_le_iff.mpr fun B hB ↦ ?_)
    (csSup_le_csSup (bddAbove_signedSupNorm_image h) hne (Set.image_mono hsub))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set p := h.toJordanDecomposition.posPart
  set q := h.toJordanDecomposition.negPart
  set ν : Measure 𝓧 := p + q
  obtain ⟨A, hA_mem, hA_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
    h𝒜₀.isSetRing ⟨{Set.univ}, countable_singleton _,
      Set.singleton_subset_iff.mpr h𝒜₀.univ_mem, by simp⟩
    hgen hB (ENNReal.ofReal_pos.mpr hε)
  have hA_meas : MeasurableSet A := hsub hA_mem
  have hν_real : p.real (A ∆ B) + q.real (A ∆ B) ≤ ε := by
    have hle := ENNReal.toReal_le_of_le_ofReal hε.le hA_lt.le
    rwa [add_apply, ENNReal.toReal_add (measure_ne_top p _) (measure_ne_top q _)] at hle
  have hdiff : |h B - h A| ≤ ε := by
    rw [h.apply_eq_posPart_real_sub_negPart_real hB,
      h.apply_eq_posPart_real_sub_negPart_real hA_meas,
      show (p.real B - q.real B) - (p.real A - q.real A) =
        (p.real B - p.real A) - (q.real B - q.real A) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm (p.real B) (p.real A), abs_sub_comm (q.real B) (q.real A)]
    exact (add_le_add abs_measureReal_sub_le_symmDiff abs_measureReal_sub_le_symmDiff).trans
      hν_real
  have hle_sup : |h A| ≤ sSup ((fun C ↦ |h C|) '' 𝒜₀) := le_csSup hbdd ⟨A, hA_mem, rfl⟩
  linarith [abs_sub_abs_le_abs_sub (h B) (h A)]

/-- For any generating algebra of sets `𝒜₀` and finite measures `μ, ν`, `supTVDist μ ν` equals
the supremum of `|μ.real A - ν.real A|` over `A ∈ 𝒜₀`. -/
theorem supTVDist_eq_sSup_of_isSetAlgebra {𝒜₀ : Set (Set 𝓧)}
    (h𝒜₀ : MeasureTheory.IsSetAlgebra 𝒜₀)
    (hgen : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom 𝒜₀)
    (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    supTVDist μ ν = sSup ((fun A ↦ |μ.real A - ν.real A|) '' 𝒜₀) := by
  have hsub : 𝒜₀ ⊆ {A : Set 𝓧 | MeasurableSet A} := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  rw [supTVDist_eq_signedSupNorm_sub, signedSupNorm_eq_sSup_of_isSetAlgebra h𝒜₀ hgen]
  exact congrArg sSup (Set.image_congr fun A hA ↦ by
    rw [Measure.toSignedMeasure_sub_apply (hsub hA)])

/-- For any generating family `G : Set (Set 𝓧)` of `𝓑_𝓧`, `supTVDist μ ν` equals the indexed
supremum of `|μ.real A - ν.real A|` over the Boolean algebra of sets `generateSetAlgebra G`
(which is countable whenever `G` is countable). -/
theorem supTVDist_eq_iSup_generateSetAlgebra {G : Set (Set 𝓧)}
    (hgen : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom G)
    (μ ν : Measure 𝓧) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    supTVDist μ ν = ⨆ A : MeasureTheory.generateSetAlgebra G, |μ.real A.1 - ν.real A.1| := by
  have hgen' : ‹MeasurableSpace 𝓧› =
      MeasurableSpace.generateFrom (MeasureTheory.generateSetAlgebra G) := by
    rw [MeasureTheory.generateFrom_generateSetAlgebra_eq, hgen]
  rw [supTVDist_eq_sSup_of_isSetAlgebra MeasureTheory.isSetAlgebra_generateSetAlgebra hgen',
    sSup_image']

/-- Under countable generation `[MeasurableSpace.CountablyGenerated 𝓧]`, the map
`x ↦ supTVDist ((T ^ m) x) π` is measurable for every step `m : ℕ`. -/
theorem measurable_supTVDist_pow_of_countablyGenerated [MeasurableSpace.CountablyGenerated 𝓧]
    (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (π : Measure 𝓧) [IsProbabilityMeasure π] (m : ℕ) :
    Measurable fun x : 𝓧 ↦ supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) π := by
  set G : Set (Set 𝓧) := MeasurableSpace.countableGeneratingSet 𝓧
  have hgen : ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom G :=
    (MeasurableSpace.generateFrom_countableGeneratingSet (α := 𝓧)).symm
  let _ : Countable (MeasureTheory.generateSetAlgebra G) :=
    Set.countable_coe_iff.mpr
      (MeasureTheory.countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet)
  have hfun : (fun x : 𝓧 ↦ supTVDist ((T ^ m : Kernel 𝓧 𝓧) x) π) =
      fun x : 𝓧 ↦ ⨆ A : MeasureTheory.generateSetAlgebra G,
        |((T ^ m : Kernel 𝓧 𝓧) x).real A.1 - π.real A.1| := by
    ext x; exact supTVDist_eq_iSup_generateSetAlgebra hgen _ _
  rw [hfun]
  refine Measurable.iSup fun A ↦ ?_
  have hA : MeasurableSet A.1 := by
    have hgen' : ‹MeasurableSpace 𝓧› =
        MeasurableSpace.generateFrom (MeasureTheory.generateSetAlgebra G) := by
      rw [MeasureTheory.generateFrom_generateSetAlgebra_eq, hgen]
    exact hgen' ▸ MeasurableSpace.measurableSet_generateFrom A.2
  exact continuous_abs.measurable.comp
    (((T ^ m : Kernel 𝓧 𝓧).measurable_coe hA).ennreal_toReal.sub measurable_const)

end TVMeasurability

end LpRestrictionAndTVMeasurability

/-! ### Applied Ergodic-Average Corollaries with a Reference Measure -/

section AppliedErgodicCorollaries

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Rewriting the target expectation `∫ x, f x ∂(lam.withDensity p)` as `∫ x, f x * p x ∂lam`. -/
theorem integral_withDensity_nnreal_eq_integral_mul {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0}
    (hp : Measurable p) (f : 𝓧 → ℝ) :
    ∫ x, f x ∂(lam.withDensity fun x ↦ (p x : ℝ≥0∞)) = ∫ x, f x * (p x : ℝ) ∂lam := by
  rw [integral_withDensity_eq_integral_smul hp]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [NNReal.smul_def, mul_comm])

/-- Integrability dictionary against `lam.withDensity p`. -/
theorem integrable_withDensity_nnreal_iff {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    {f : 𝓧 → ℝ} :
    Integrable f (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ↔
      Integrable (fun x ↦ f x * (p x : ℝ)) lam := by
  simpa only [ENNReal.coe_toReal] using integrable_withDensity_iff hp.coe_nnreal_ennreal
    (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)

/-- `L^r` membership dictionary against `lam.withDensity p` for `1 ≤ r`. -/
theorem memLp_withDensity_nnreal_iff {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    {f : 𝓧 → ℝ} (hf : Measurable f) {r : ℝ} (hr : 1 ≤ r) :
    MemLp f (ENNReal.ofReal r) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ↔
      Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) lam := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hr0)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le, integrable_withDensity_nnreal_iff hp]
  simp only [Real.norm_eq_abs]

/-- Measure domination `μ ≤ M • (lam.withDensity p)` is equivalent to `μ` admitting a measurable
`lam`-density `m` bounded `lam`-almost everywhere by `M * p`. -/
theorem le_smul_withDensity_iff_exists_density_ae_le {lam μ : Measure 𝓧} [SigmaFinite lam]
    [SigmaFinite μ] {p : 𝓧 → ℝ≥0} (hp : Measurable p) {M : ℝ} (hM : 0 ≤ M) :
    μ ≤ ENNReal.ofReal M • lam.withDensity (fun x ↦ (p x : ℝ≥0∞)) ↔
      ∃ m : 𝓧 → ℝ≥0, Measurable m ∧ μ = lam.withDensity (fun x ↦ (m x : ℝ≥0∞)) ∧
        ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ) := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · have hac : μ ≪ lam := Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ by
      have hwd0 : lam.withDensity (fun x ↦ (p x : ℝ≥0∞)) A = 0 :=
        withDensity_absolutelyContinuous lam _ h0
      exact le_antisymm ((hle A).trans_eq (by simp [hwd0])) zero_le
    set m : 𝓧 → ℝ≥0 := fun x ↦ (μ.rnDeriv lam x).toNNReal
    have hm : Measurable m := (Measure.measurable_rnDeriv μ lam).ennreal_toNNReal
    have hμ_eq : μ = lam.withDensity (fun x ↦ (m x : ℝ≥0∞)) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ lam hac]
      refine withDensity_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ lam] with x hx
      exact (ENNReal.coe_toNNReal hx.ne).symm
    rw [hμ_eq, withDensity_le_smul_withDensity_iff_ae_le hm hp hM] at hle
    exact ⟨m, hm, hμ_eq, hle⟩
  · rintro ⟨m, hm, rfl, hae⟩
    exact (withDensity_le_smul_withDensity_iff_ae_le hm hp hM).mpr hae

/-- General transfer of the almost sure ergodic law of large numbers to a `withDensity` target
measure `lam.withDensity p` from total-variation convergence. -/
theorem ae_tendsto_cesaro_of_tendsto_withDensity (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    (hπ : T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
    (hconv : ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * (p x : ℝ)) lam) :
    ∀ᵐ ω ∂(markovChainLaw μ T),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k))
        atTop (𝓝 (∫ x, f x * (p x : ℝ) ∂lam)) := by
  let _ : IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
    isProbabilityMeasure_withDensity hp_int
  have hpt : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0) :=
    fun x ↦ by
      simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
        hconv (Measure.dirac x) inferInstance
  rw [← integral_withDensity_nnreal_eq_integral_mul hp f]
  exact ae_tendsto_cesaro_markovChainLaw_of_pointwise_tendsto T hπ hpt μ hf
    ((integrable_withDensity_nnreal_iff hp).mpr hi)

/-- General transfer of the bounded `L^r` ergodic law of large numbers (both `eLpNorm` and Bochner
integral) to `lam.withDensity p` from total-variation convergence. -/
theorem tendsto_cesaro_Lp_of_bounded_of_tendsto_withDensity (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    (hπ : T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
    (hconv : ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0))
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {f : 𝓧 → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r) (markovChainLaw μ T)) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r ∂(markovChainLaw μ T)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
    isProbabilityMeasure_withDensity hp_int
  have hpt : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0) :=
    fun x ↦ by
      simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
        hconv (Measure.dirac x) inferInstance
  rw [← integral_withDensity_nnreal_eq_integral_mul hp f]
  exact ⟨tendsto_eLpNorm_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ hpt μ hf hC hr,
    tendsto_integral_rpow_cesaro_markovChainLaw_of_bounded_of_pointwise_tendsto T hπ hpt μ hf hC hr⟩

/-- General transfer of the `M * p`-dominated `L^r` ergodic law of large numbers (both `eLpNorm`
and Bochner integral) to `lam.withDensity p` from total-variation convergence. -/
theorem tendsto_cesaro_Lp_of_dominated_of_tendsto_withDensity (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {lam : Measure 𝓧} [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    (hπ : T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
    (hconv : ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0))
    {m : 𝓧 → ℝ≥0} (hm : Measurable m) {M : ℝ} (hM : 1 ≤ M)
    (hdom : ∀ᵐ x ∂lam, (m x : ℝ) ≤ M * (p x : ℝ)) {r : ℝ} (hr : 1 ≤ r)
    {f : 𝓧 → ℝ} (hf : Measurable f) (hi : Integrable (fun x ↦ |f x| ^ r * (p x : ℝ)) lam) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam) (ENNReal.ofReal r)
      (markovChainLaw (lam.withDensity fun x ↦ (m x : ℝ≥0∞)) T)) atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k) -
      ∫ x, f x * (p x : ℝ) ∂lam| ^ r
      ∂(markovChainLaw (lam.withDensity fun x ↦ (m x : ℝ≥0∞)) T)) atTop (𝓝 0) := by
  set π : Measure 𝓧 := lam.withDensity fun x ↦ (p x : ℝ≥0∞)
  let _ : IsProbabilityMeasure π := isProbabilityMeasure_withDensity hp_int
  have hpt : ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) :=
    fun x ↦ by
      simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
        hconv (Measure.dirac x) inferInstance
  rw [← integral_withDensity_nnreal_eq_integral_mul hp f]
  have hμ : lam.withDensity (fun x ↦ (m x : ℝ≥0∞)) ≤ ENNReal.ofReal M • π :=
    (withDensity_le_smul_withDensity_iff_ae_le hm hp (zero_le_one.trans hM)).mpr hdom
  have hmem : MemLp f (ENNReal.ofReal r) π := (memLp_withDensity_nnreal_iff hp hf hr).mpr hi
  exact ⟨tendsto_eLpNorm_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ hpt hM hμ hr
      hf hmem,
    tendsto_integral_rpow_cesaro_markovChainLaw_of_dominated_of_pointwise_tendsto T hπ hpt hM hμ hr
      hf hmem⟩

end AppliedErgodicCorollaries

end Papers.arxiv_2608_03353
