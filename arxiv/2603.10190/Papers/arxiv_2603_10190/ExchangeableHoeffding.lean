module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Michele Caprio,
   "Hoeffding-Type Concentration Bounds for Exchangeable Random Variables", arXiv:2603.10190
   (v3), https://arxiv.org/abs/2603.10190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2603_10190.AnalyticBounds
public import Papers.arxiv_2603_10190.DeFinettiPrelims

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.DeFinetti.CanonicalMixture
import TauCeti.Probability.DeFinetti.Correspondence
import TauCeti.Probability.Exchangeability.MixedIID.Implications
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

/-!
# Hoeffding-Type Concentration Bounds for Exchangeable Random Variables

Formalization in Lean 4 with standard Lean axioms of the concentration inequalities from Sections 1
and 3 of Nina Maria Gottschling and Michele Caprio, *Hoeffding-Type Concentration Bounds for
Exchangeable Random Variables* (`arXiv:2603.10190v3`):

1. **Sample mean, component mean set, and de Finetti support / essential extrema**
   (`Papers.arxiv_2603_10190.sampleMeanUnit`, `Papers.arxiv_2603_10190.sampleMeanUnitSubset`,
   `Papers.arxiv_2603_10190.unitMean`, `Papers.arxiv_2603_10190.deFinettiComponentMeanSet`,
   `Papers.arxiv_2603_10190.deFinettiSupportSupMean`,
   `Papers.arxiv_2603_10190.deFinettiSupportInfMean`,
   `Papers.arxiv_2603_10190.deFinettiEssSupMean`,
   `Papers.arxiv_2603_10190.deFinettiEssInfMean`):
   the empirical average $\bar{X}_M = \frac{1}{M}\sum_{m=1}^M X_m$, subset empirical average
   $\bar{X}_{\{i_1,\dots,i_M\}}$, component expectation $\mu(q) = \int_{[0,1]} x\,q(\mathrm{d}x)$
   (proved continuous in the weak topology via `continuous_unitMean`), component-mean set
   $\mathcal{M}_\rho$, support extrema $\tilde{\mu}_+$ and $\tilde{\mu}_-$, and equality with the
   essential extrema $\mathrm{esssup}_\rho \mu = \tilde\mu_+$ and
   $\mathrm{essinf}_\rho \mu = \tilde\mu_-$.
2. **de Finetti moment-generating disintegration and exponential tilt inequality**
   (`Papers.arxiv_2603_10190.integral_prod_exp_mul_eq_integral_pow`,
   `Papers.arxiv_2603_10190.hoeffding_exchangeable_tilt_bound`):
   factorization of $\mathbb{E}[\prod_{m=1}^M e^{h X_m}]$ into
   $\int_{P[0,1]} (\mathbb{E}_q(e^{h X_1}))^M\,d\rho(q)$ and the resulting exponential tilt bound.
3. **Main Hoeffding-type concentration bounds for exchangeable random variables**
   (`Papers.arxiv_2603_10190.exchangeable_hoeffding_upper`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_lower`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_two_sided_intro`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_interval`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_not_mem_Icc`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_subset_upper`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_subset_lower`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_essSup_upper`,
   `Papers.arxiv_2603_10190.exchangeable_hoeffding_essInf_lower`):
   upper tail bound $\mathbb{P}(\bar{X}_M - \tilde{\mu}_+ \ge t) \le e^{-2Mt^2}$, lower tail bound
   $\mathbb{P}(\tilde{\mu}_- - \bar{X}_M \ge t) \le e^{-2Mt^2}$, introduction interval bound
   $\mathbb{P}(\bar{X}_M \notin [\tilde{\mu}_- - t, \tilde{\mu}_+ + t]) \le 2 e^{-2Mt^2}$,
   arbitrary-finite-subset extension (Remark 3.3), and essential-extremum equalities.
4. **Recovery of classical Hoeffding's inequality in the i.i.d. specialization**
   (`Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding`,
   `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding_upper`,
   `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding_lower`):
   specialization to i.i.d. random variables (both upper and lower tails) via the Dirac mixing
   measure (Corollary 3.8).

## Main declarations

* `Papers.arxiv_2603_10190.sampleMeanUnit`, `Papers.arxiv_2603_10190.sampleMeanUnitSubset`,
  `Papers.arxiv_2603_10190.unitMean`, `Papers.arxiv_2603_10190.continuous_unitMean`,
  `Papers.arxiv_2603_10190.deFinettiComponentMeanSet`,
  `Papers.arxiv_2603_10190.deFinettiSupportSupMean`,
  `Papers.arxiv_2603_10190.deFinettiSupportInfMean`,
  `Papers.arxiv_2603_10190.deFinettiEssSupMean`,
  `Papers.arxiv_2603_10190.deFinettiEssInfMean`,
  `Papers.arxiv_2603_10190.deFinettiSupportSupMean_eq_deFinettiEssSupMean`,
  `Papers.arxiv_2603_10190.deFinettiSupportInfMean_eq_deFinettiEssInfMean`
* `Papers.arxiv_2603_10190.integral_prod_exp_mul_eq_integral_pow`,
  `Papers.arxiv_2603_10190.hoeffding_exchangeable_tilt_bound`
* `Papers.arxiv_2603_10190.exchangeable_hoeffding_upper`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_lower`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_two_sided_intro`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_interval`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_not_mem_Icc`
* `Papers.arxiv_2603_10190.exchangeable_hoeffding_subset_upper`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_subset_lower`
* `Papers.arxiv_2603_10190.exchangeable_hoeffding_essSup_upper`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_essInf_lower`
* `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding`,
  `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding_upper`,
  `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding_lower`

## Source correspondence

* Section 1 (`\eqref{eq:upbd}`, `arxiv_draft-2.tex`, lines 248–290):
  `Papers.arxiv_2603_10190.sampleMeanUnit`, `Papers.arxiv_2603_10190.deFinettiSupportSupMean`,
  `Papers.arxiv_2603_10190.deFinettiSupportInfMean`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_two_sided_intro`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_interval`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_not_mem_Icc`.
* Section 2 (`\mu_{\mathrm{marg}}`, `\mathcal M_\rho`, `arxiv_draft-2.tex`, lines 307–397):
  `Papers.arxiv_2603_10190.integral_unitMean_deFinettiMeasure`,
  `Papers.arxiv_2603_10190.deFinettiComponentMeanSet`.
* Lemma 3.1 (`\label{lem:exchhoeff}`, `\eqref{eq:upbd1}`, `arxiv_draft-2.tex`, lines 533–560):
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_upper`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_lower`,
  `Papers.arxiv_2603_10190.continuous_unitMean`,
  `Papers.arxiv_2603_10190.deFinettiSupportSupMean_eq_deFinettiEssSupMean`,
  `Papers.arxiv_2603_10190.deFinettiSupportInfMean_eq_deFinettiEssInfMean`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_essSup_upper`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_essInf_lower`.
* Remark 3.3 (`\label{rem:arbitrary-subsets}`, `arxiv_draft-2.tex`, lines 692–720):
  `Papers.arxiv_2603_10190.sampleMeanUnitSubset`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_subset_upper`,
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_subset_lower`.
* Corollary 3.8 (`\label{corr:recover}`, `arxiv_draft-2.tex`, lines 1075–1110):
  `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding`,
  `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding_upper`,
  `Papers.arxiv_2603_10190.hoeffding_iid_of_exchangeable_hoeffding_lower`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10190

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Sample mean, distributional mean, and de Finetti support / essential extrema -/

section DefinitionsAndExtrema

private theorem measurable_unitInterval_symm :
    Measurable (unitInterval.symm : unitInterval → unitInterval) :=
  Measurable.subtype_mk (measurable_const.sub measurable_subtype_coe)

/-- The sample mean `(1 / M) * ∑_{m < M} X m ω` of the first `M` coordinates of a `unitInterval`
process `X : ℕ → Ω → unitInterval`. -/
def sampleMeanUnit {Ω : Type*} (X : ℕ → Ω → unitInterval) (M : ℕ) (ω : Ω) : ℝ :=
  (∑ m ∈ Finset.range M, (X m ω : ℝ)) / (M : ℝ)

/-- Definitional expansion of `sampleMeanUnit`. -/
theorem sampleMeanUnit_def {Ω : Type*} (X : ℕ → Ω → unitInterval) (M : ℕ) :
    sampleMeanUnit X M = fun ω ↦ (∑ m ∈ Finset.range M, (X m ω : ℝ)) / (M : ℝ) := by
  rfl

/-- Pointwise evaluation of `sampleMeanUnit`. -/
@[simp]
theorem sampleMeanUnit_apply {Ω : Type*} (X : ℕ → Ω → unitInterval) (M : ℕ) (ω : Ω) :
    sampleMeanUnit X M ω = (∑ m ∈ Finset.range M, (X m ω : ℝ)) / (M : ℝ) := by
  rfl

/-- The sample mean of `unitInterval`-valued random variables is nonnegative. -/
theorem sampleMeanUnit_nonneg {Ω : Type*} (X : ℕ → Ω → unitInterval) (M : ℕ) (ω : Ω) :
    0 ≤ sampleMeanUnit X M ω := by
  rw [sampleMeanUnit_apply]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ (X m ω).2.1) (Nat.cast_nonneg M)

/-- For `M > 0`, the sample mean of `unitInterval`-valued random variables is at most `1`. -/
theorem sampleMeanUnit_le_one {Ω : Type*} (X : ℕ → Ω → unitInterval) {M : ℕ} (hM : 0 < M)
    (ω : Ω) : sampleMeanUnit X M ω ≤ 1 := by
  rw [sampleMeanUnit_apply, div_le_one (Nat.cast_pos.mpr hM)]
  calc
    ∑ m ∈ Finset.range M, (X m ω : ℝ) ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ (X m ω).2.2
    _ = (M : ℝ) := by simp

/-- Reflection identity: for `M > 0`, the sample mean of `m ↦ ω ↦ unitInterval.symm (X m ω)`
equals `1 - sampleMeanUnit X M ω`. -/
theorem sampleMeanUnit_symm {Ω : Type*} (X : ℕ → Ω → unitInterval) {M : ℕ} (hM : 0 < M)
    (ω : Ω) :
    sampleMeanUnit (fun m ω' ↦ unitInterval.symm (X m ω')) M ω =
      1 - sampleMeanUnit X M ω := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simp only [sampleMeanUnit_apply, unitInterval.coe_symm_eq, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp [hM_ne]

/-- The subset sample mean `(1 / M) * ∑_{j : Fin M} X (idx j) ω` along a finite index selection
`idx : Fin M → ℕ` of a `unitInterval`-valued process `X : ℕ → Ω → unitInterval`. -/
def sampleMeanUnitSubset {Ω : Type*} (X : ℕ → Ω → unitInterval) {M : ℕ} (idx : Fin M → ℕ)
    (ω : Ω) : ℝ :=
  (∑ j : Fin M, (X (idx j) ω : ℝ)) / (M : ℝ)

/-- Definitional expansion of `sampleMeanUnitSubset`. -/
theorem sampleMeanUnitSubset_def {Ω : Type*} (X : ℕ → Ω → unitInterval) {M : ℕ}
    (idx : Fin M → ℕ) :
    sampleMeanUnitSubset X idx = fun ω ↦ (∑ j : Fin M, (X (idx j) ω : ℝ)) / (M : ℝ) := by
  rfl

/-- Pointwise evaluation of `sampleMeanUnitSubset`. -/
@[simp]
theorem sampleMeanUnitSubset_apply {Ω : Type*} (X : ℕ → Ω → unitInterval) {M : ℕ}
    (idx : Fin M → ℕ) (ω : Ω) :
    sampleMeanUnitSubset X idx ω = (∑ j : Fin M, (X (idx j) ω : ℝ)) / (M : ℝ) := by
  rfl

/-- The expectation `∫ x : unitInterval, (x : ℝ) ∂q` of the canonical coordinate on `[0, 1]`
under a probability measure `q : ProbabilityMeasure unitInterval`. -/
def unitMean (q : ProbabilityMeasure unitInterval) : ℝ :=
  ∫ x : unitInterval, (x : ℝ) ∂(q : Measure unitInterval)

/-- Definitional expansion of `unitMean`. -/
theorem unitMean_def (q : ProbabilityMeasure unitInterval) :
    unitMean q = ∫ x : unitInterval, (x : ℝ) ∂(q : Measure unitInterval) := by
  rfl

/-- For every `q : ProbabilityMeasure unitInterval`, `0 ≤ unitMean q`. -/
theorem unitMean_nonneg (q : ProbabilityMeasure unitInterval) : 0 ≤ unitMean q :=
  integral_nonneg fun x ↦ x.2.1

/-- For every `q : ProbabilityMeasure unitInterval`, `unitMean q ≤ 1`. -/
theorem unitMean_le_one (q : ProbabilityMeasure unitInterval) : unitMean q ≤ 1 := by
  rw [unitMean_def]
  have hint : Integrable (fun x : unitInterval ↦ (x : ℝ)) (q : Measure unitInterval) :=
    Integrable.of_mem_Icc 0 1 measurable_subtype_coe.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ x.2)
  calc
    ∫ x : unitInterval, (x : ℝ) ∂(q : Measure unitInterval) ≤
        ∫ _ : unitInterval, (1 : ℝ) ∂(q : Measure unitInterval) :=
      integral_mono hint (integrable_const (1 : ℝ)) fun x ↦ x.2.2
    _ = 1 := by simp

/-- Pushing `q : ProbabilityMeasure unitInterval` forward along `unitInterval.symm` (`x ↦ 1 - x`)
complements its expectation to `1 - unitMean q`. -/
theorem unitMean_map_symm (q : ProbabilityMeasure unitInterval) :
    unitMean (q.map unitInterval.symm) = 1 - unitMean q := by
  rw [unitMean_def, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_unitInterval_symm.aemeasurable
      measurable_subtype_coe.aestronglyMeasurable]
  have hint : Integrable (fun x : unitInterval ↦ (x : ℝ)) (q : Measure unitInterval) :=
    Integrable.of_mem_Icc 0 1 measurable_subtype_coe.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ x.2)
  simp only [unitInterval.coe_symm_eq]
  rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul,
    unitMean_def]

/-- If `X₁ : Ω → unitInterval` is measurable with law `q` under `P`, then `unitMean q` equals
`∫ ω, (X₁ ω : ℝ) ∂P`. -/
theorem unitMean_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ : Ω → unitInterval} (hX₁ : Measurable X₁)
    {q : ProbabilityMeasure unitInterval} (hq : P.map X₁ = (q : Measure unitInterval)) :
    unitMean q = ∫ ω, (X₁ ω : ℝ) ∂P := by
  rw [unitMean_def, ← hq,
    integral_map hX₁.aemeasurable measurable_subtype_coe.aestronglyMeasurable]

/-- The component mean `q ↦ unitMean q` is continuous with respect to the topology of weak
convergence on `ProbabilityMeasure unitInterval`. -/
theorem continuous_unitMean : Continuous unitMean := by
  let f : BoundedContinuousFunction unitInterval ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : unitInterval ↦ (x : ℝ), continuous_subtype_val⟩
  have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have heq : (fun q : ProbabilityMeasure unitInterval ↦ ∫ x : unitInterval, f x ∂q) = unitMean := by
    funext q
    simp only [f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, unitMean_def]
  rwa [heq] at hcont

/-- The support supremum `μ̃₊ = sup_{q ∈ supp(ρ)} E_q[X₁]` of distributional means over the
topological support of a mixing measure `ρ`. -/
def deFinettiSupportSupMean (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) : ℝ :=
  sSup (unitMean '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval)))

/-- Definitional expansion of `deFinettiSupportSupMean`. -/
theorem deFinettiSupportSupMean_def (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportSupMean ρ =
      sSup (unitMean '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))) := by
  rfl

/-- The support infimum `μ̃₋ = inf_{q ∈ supp(ρ)} E_q[X₁]` of distributional means over the
topological support of a mixing measure `ρ`. -/
def deFinettiSupportInfMean (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) : ℝ :=
  sInf (unitMean '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval)))

/-- Definitional expansion of `deFinettiSupportInfMean`. -/
theorem deFinettiSupportInfMean_def (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportInfMean ρ =
      sInf (unitMean '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))) := by
  rfl

/-- The component mean set `M_ρ = {unitMean q | q ∈ supp ρ}` associated with a mixing probability
measure `ρ` on `ProbabilityMeasure unitInterval`. -/
def deFinettiComponentMeanSet (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    Set ℝ :=
  unitMean '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))

/-- Definitional expansion of `deFinettiComponentMeanSet`. -/
theorem deFinettiComponentMeanSet_def
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiComponentMeanSet ρ =
      unitMean '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval)) := by
  rfl

private theorem support_mixingLaw_nonempty
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    (Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))).Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)

private theorem bddAbove_image_unitMean (S : Set (ProbabilityMeasure unitInterval)) :
    BddAbove (unitMean '' S) :=
  ⟨1, by rintro _ ⟨q, _, rfl⟩; exact unitMean_le_one q⟩

private theorem bddBelow_image_unitMean (S : Set (ProbabilityMeasure unitInterval)) :
    BddBelow (unitMean '' S) :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact unitMean_nonneg q⟩

/-- Every `q` in the topological support of `ρ` satisfies
`unitMean q ≤ deFinettiSupportSupMean ρ`. -/
theorem unitMean_le_deFinettiSupportSupMean
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    {q : ProbabilityMeasure unitInterval}
    (hq : q ∈ Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))) :
    unitMean q ≤ deFinettiSupportSupMean ρ :=
  le_csSup (bddAbove_image_unitMean _) ⟨q, hq, rfl⟩

/-- Every `q` in the topological support of `ρ` satisfies
`deFinettiSupportInfMean ρ ≤ unitMean q`. -/
theorem deFinettiSupportInfMean_le_unitMean
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    {q : ProbabilityMeasure unitInterval}
    (hq : q ∈ Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))) :
    deFinettiSupportInfMean ρ ≤ unitMean q :=
  csInf_le (bddBelow_image_unitMean _) ⟨q, hq, rfl⟩

/-- Almost surely under `ρ`, `unitMean q ≤ deFinettiSupportSupMean ρ`. -/
theorem ae_unitMean_le_deFinettiSupportSupMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)),
      unitMean q ≤ deFinettiSupportSupMean ρ := by
  filter_upwards [Measure.support_mem_ae (μ := (ρ : Measure (ProbabilityMeasure unitInterval)))]
    with q hq
  exact unitMean_le_deFinettiSupportSupMean hq

/-- Almost surely under `ρ`, `deFinettiSupportInfMean ρ ≤ unitMean q`. -/
theorem ae_deFinettiSupportInfMean_le_unitMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)),
      deFinettiSupportInfMean ρ ≤ unitMean q := by
  filter_upwards [Measure.support_mem_ae (μ := (ρ : Measure (ProbabilityMeasure unitInterval)))]
    with q hq
  exact deFinettiSupportInfMean_le_unitMean hq

/-- `0 ≤ deFinettiSupportSupMean ρ` for every mixing probability measure `ρ`. -/
theorem deFinettiSupportSupMean_nonneg (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    0 ≤ deFinettiSupportSupMean ρ := by
  obtain ⟨q, hq⟩ := support_mixingLaw_nonempty ρ
  exact (unitMean_nonneg q).trans (unitMean_le_deFinettiSupportSupMean hq)

/-- `deFinettiSupportSupMean ρ ≤ 1` for every mixing probability measure `ρ`. -/
theorem deFinettiSupportSupMean_le_one (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportSupMean ρ ≤ 1 := by
  refine csSup_le ((support_mixingLaw_nonempty ρ).image unitMean) ?_
  rintro _ ⟨q, _, rfl⟩
  exact unitMean_le_one q

/-- `0 ≤ deFinettiSupportInfMean ρ` for every mixing probability measure `ρ`. -/
theorem deFinettiSupportInfMean_nonneg (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    0 ≤ deFinettiSupportInfMean ρ := by
  refine le_csInf ((support_mixingLaw_nonempty ρ).image unitMean) ?_
  rintro _ ⟨q, _, rfl⟩
  exact unitMean_nonneg q

/-- `deFinettiSupportInfMean ρ ≤ 1` for every mixing probability measure `ρ`. -/
theorem deFinettiSupportInfMean_le_one (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportInfMean ρ ≤ 1 := by
  obtain ⟨q, hq⟩ := support_mixingLaw_nonempty ρ
  exact (deFinettiSupportInfMean_le_unitMean hq).trans (unitMean_le_one q)

/-- `deFinettiSupportInfMean ρ ≤ deFinettiSupportSupMean ρ` for every mixing measure `ρ`. -/
theorem deFinettiSupportInfMean_le_deFinettiSupportSupMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportInfMean ρ ≤ deFinettiSupportSupMean ρ := by
  obtain ⟨q, hq⟩ := support_mixingLaw_nonempty ρ
  exact (deFinettiSupportInfMean_le_unitMean hq).trans (unitMean_le_deFinettiSupportSupMean hq)

/-- The component mean set `deFinettiComponentMeanSet ρ` is nonempty. -/
theorem nonempty_deFinettiComponentMeanSet
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    (deFinettiComponentMeanSet ρ).Nonempty :=
  (support_mixingLaw_nonempty ρ).image unitMean

/-- The component mean set `deFinettiComponentMeanSet ρ` is compact as the continuous image of
the closed support of `ρ` inside the compact space `ProbabilityMeasure unitInterval`. -/
theorem compact_deFinettiComponentMeanSet
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    IsCompact (deFinettiComponentMeanSet ρ) :=
  (Measure.isClosed_support.isCompact).image continuous_unitMean

/-- The component mean set `deFinettiComponentMeanSet ρ` is closed in `ℝ`. -/
theorem closed_deFinettiComponentMeanSet
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    IsClosed (deFinettiComponentMeanSet ρ) :=
  (compact_deFinettiComponentMeanSet ρ).isClosed

/-- Every `q` in the support of `ρ` has component mean `unitMean q` in
`deFinettiComponentMeanSet ρ`. -/
theorem unitMean_mem_deFinettiComponentMeanSet
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    {q : ProbabilityMeasure unitInterval}
    (hq : q ∈ Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))) :
    unitMean q ∈ deFinettiComponentMeanSet ρ :=
  ⟨q, hq, rfl⟩

/-- The support infimum `deFinettiSupportInfMean ρ` belongs to `deFinettiComponentMeanSet ρ`. -/
theorem deFinettiSupportInfMean_mem_deFinettiComponentMeanSet
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportInfMean ρ ∈ deFinettiComponentMeanSet ρ :=
  (compact_deFinettiComponentMeanSet ρ).sInf_mem (nonempty_deFinettiComponentMeanSet ρ)

/-- The support supremum `deFinettiSupportSupMean ρ` belongs to `deFinettiComponentMeanSet ρ`. -/
theorem deFinettiSupportSupMean_mem_deFinettiComponentMeanSet
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportSupMean ρ ∈ deFinettiComponentMeanSet ρ :=
  (compact_deFinettiComponentMeanSet ρ).sSup_mem (nonempty_deFinettiComponentMeanSet ρ)

/-- The topological support of a Dirac probability measure `Measure.dirac r` on
`ProbabilityMeasure unitInterval` is `{r}`. -/
theorem support_dirac_probabilityMeasure (r : ProbabilityMeasure unitInterval) :
    Measure.support (Measure.dirac r) = {r} := by
  ext q
  rw [Measure.mem_support_iff_forall]
  by_cases hqr : q = r
  · subst hqr
    simp only [Set.mem_singleton_iff, iff_true]
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one
  · simp only [Set.mem_singleton_iff, hqr, iff_false]
    intro hforall
    have h0 := hforall {r}ᶜ (isOpen_compl_singleton.mem_nhds hqr)
    have hr_meas : MeasurableSet ({r} : Set (ProbabilityMeasure unitInterval)) := by
      let C := TopologicalSpace.countableBasis unitInterval
      let B : Set (Set unitInterval) :=
        Set.range fun F : Finset C ↦ ⋂ s ∈ F, (s : Set unitInterval)
      have hC_sub_B : C ⊆ B := fun s hs ↦ ⟨{⟨s, hs⟩}, by simp⟩
      have hgen :
          (Subtype.instMeasurableSpace : MeasurableSpace unitInterval) =
            MeasurableSpace.generateFrom B := by
        apply le_antisymm
        · rw [BorelSpace.measurable_eq (α := unitInterval),
            borel_eq_generateFrom_of_subbasis
              (TopologicalSpace.eq_generateFrom_countableBasis unitInterval)]
          exact MeasurableSpace.generateFrom_mono hC_sub_B
        · refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨F, rfl⟩
          exact (isOpen_biInter_finset fun s _ ↦
            TopologicalSpace.isOpen_of_mem_countableBasis s.2).measurableSet
      have hpi : IsPiSystem B := by
        rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
        refine ⟨F₁ ∪ F₂, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
        grind
      have heq :
          ({r} : Set (ProbabilityMeasure unitInterval)) =
            ⋂ t ∈ B,
              {q : ProbabilityMeasure unitInterval |
                (q : Measure unitInterval) t = (r : Measure unitInterval) t} := by
        ext q
        simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨by rintro rfl _ _; rfl, fun h ↦ Subtype.ext ?_⟩
        have hq_prob : IsProbabilityMeasure (q : Measure unitInterval) := q.2
        have hfin : IsFiniteMeasure (q : Measure unitInterval) :=
          ⟨hq_prob.measure_univ.symm ▸ ENNReal.one_lt_top⟩
        exact @ext_of_generate_finite unitInterval _
          (q : Measure unitInterval) (r : Measure unitInterval) B hgen hpi hfin h (by simp)
      rw [heq]
      refine MeasurableSet.biInter (Set.countable_range _) fun t ht ↦ ?_
      have ht_meas : MeasurableSet t := by
        rcases ht with ⟨F, rfl⟩
        exact (isOpen_biInter_finset fun s _ ↦
          TopologicalSpace.isOpen_of_mem_countableBasis s.2).measurableSet
      exact (measurableSet_singleton _).preimage
        ((Measure.measurable_coe ht_meas).comp measurable_subtype_coe)
    rw [Measure.dirac_apply' r hr_meas.compl] at h0
    simp at h0

/-- For a Dirac mixing measure at `r`, `deFinettiSupportSupMean` equals `unitMean r`. -/
theorem deFinettiSupportSupMean_dirac (r : ProbabilityMeasure unitInterval) :
    deFinettiSupportSupMean
      (⟨Measure.dirac r, inferInstance⟩ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) =
        unitMean r := by
  change sSup (unitMean '' Measure.support (Measure.dirac r)) = unitMean r
  rw [support_dirac_probabilityMeasure, Set.image_singleton, csSup_singleton]

/-- For a Dirac mixing measure at `r`, `deFinettiSupportInfMean` equals `unitMean r`. -/
theorem deFinettiSupportInfMean_dirac (r : ProbabilityMeasure unitInterval) :
    deFinettiSupportInfMean
      (⟨Measure.dirac r, inferInstance⟩ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) =
        unitMean r := by
  change sInf (unitMean '' Measure.support (Measure.dirac r)) = unitMean r
  rw [support_dirac_probabilityMeasure, Set.image_singleton, csInf_singleton]

/-- The essential supremum `essSup_ρ(E_q[X₁])` of distributional means with respect to `ρ`
(Section 3, Lemma 3.1 discussion, lines 557–560 of Gottschling–Caprio). -/
def deFinettiEssSupMean (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) : ℝ :=
  essSup unitMean (ρ : Measure (ProbabilityMeasure unitInterval))

/-- Definitional expansion of `deFinettiEssSupMean`. -/
theorem deFinettiEssSupMean_def (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiEssSupMean ρ = essSup unitMean (ρ : Measure (ProbabilityMeasure unitInterval)) := by
  rfl

/-- The essential infimum `essInf_ρ(E_q[X₁])` of distributional means with respect to `ρ`
(Section 3, Lemma 3.1 discussion, lines 557–560 of Gottschling–Caprio). -/
def deFinettiEssInfMean (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) : ℝ :=
  essInf unitMean (ρ : Measure (ProbabilityMeasure unitInterval))

/-- Definitional expansion of `deFinettiEssInfMean`. -/
theorem deFinettiEssInfMean_def (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiEssInfMean ρ = essInf unitMean (ρ : Measure (ProbabilityMeasure unitInterval)) := by
  rfl

private theorem isBoundedUnder_le_unitMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    Filter.IsBoundedUnder (· ≤ ·)
      (ae (ρ : Measure (ProbabilityMeasure unitInterval))) unitMean := by
  refine ⟨1, Filter.eventually_map.mpr ?_⟩
  exact Filter.Eventually.of_forall fun q ↦ unitMean_le_one q

private theorem isBoundedUnder_ge_unitMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    Filter.IsBoundedUnder (· ≥ ·)
      (ae (ρ : Measure (ProbabilityMeasure unitInterval))) unitMean := by
  refine ⟨0, Filter.eventually_map.mpr ?_⟩
  exact Filter.Eventually.of_forall fun q ↦ unitMean_nonneg q

/-- Almost surely under `ρ`, `unitMean q ≤ deFinettiEssSupMean ρ`. -/
theorem ae_unitMean_le_deFinettiEssSupMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)),
      unitMean q ≤ deFinettiEssSupMean ρ :=
  ae_le_essSup (isBoundedUnder_le_unitMean ρ)

/-- Almost surely under `ρ`, `deFinettiEssInfMean ρ ≤ unitMean q`. -/
theorem ae_deFinettiEssInfMean_le_unitMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)),
      deFinettiEssInfMean ρ ≤ unitMean q :=
  ae_essInf_le (isBoundedUnder_ge_unitMean ρ)

/-- The essential supremum of distributional means never exceeds the support supremum
(Remark 3.3 of Gottschling–Caprio). -/
theorem deFinettiEssSupMean_le_deFinettiSupportSupMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiEssSupMean ρ ≤ deFinettiSupportSupMean ρ := by
  rw [deFinettiEssSupMean_def, essSup_eq_sInf]
  refine csInf_le ⟨0, ?_⟩ ?_
  · rintro a ha
    rw [Set.mem_ofPred_eq] at ha
    have ha' : ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)), unitMean q ≤ a := by
      rw [ae_iff]
      simpa only [not_le] using ha
    obtain ⟨q, hq⟩ := ha'.exists
    exact (unitMean_nonneg q).trans hq
  · rw [Set.mem_ofPred_eq]
    have hae := ae_iff.mp (ae_unitMean_le_deFinettiSupportSupMean ρ)
    simpa only [not_le] using hae

/-- The support infimum never exceeds the essential infimum of distributional means
(Remark 3.3 of Gottschling–Caprio). -/
theorem deFinettiSupportInfMean_le_deFinettiEssInfMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportInfMean ρ ≤ deFinettiEssInfMean ρ := by
  rw [deFinettiEssInfMean_def, essInf_eq_sSup]
  refine le_csSup ⟨1, ?_⟩ ?_
  · rintro a ha
    rw [Set.mem_ofPred_eq] at ha
    have ha' : ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)), a ≤ unitMean q := by
      rw [ae_iff]
      simpa only [not_le] using ha
    obtain ⟨q, hq⟩ := ha'.exists
    exact hq.trans (unitMean_le_one q)
  · rw [Set.mem_ofPred_eq]
    have hae := ae_iff.mp (ae_deFinettiSupportInfMean_le_unitMean ρ)
    simpa only [not_le] using hae

/-- For every mixing probability measure `ρ` on `ProbabilityMeasure unitInterval`, the support
supremum `deFinettiSupportSupMean ρ` equals the essential supremum `deFinettiEssSupMean ρ`. -/
theorem deFinettiSupportSupMean_eq_deFinettiEssSupMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportSupMean ρ = deFinettiEssSupMean ρ := by
  refine le_antisymm ?_ (deFinettiEssSupMean_le_deFinettiSupportSupMean ρ)
  by_contra! hlt
  obtain ⟨q, hq_supp, hq_eq⟩ := deFinettiSupportSupMean_mem_deFinettiComponentMeanSet ρ
  let U : Set (ProbabilityMeasure unitInterval) :=
    unitMean ⁻¹' Set.Ioi (deFinettiEssSupMean ρ)
  have hU_open : IsOpen U := continuous_unitMean.isOpen_preimage _ isOpen_Ioi
  have hqU : q ∈ U := by
    change deFinettiEssSupMean ρ < unitMean q
    rwa [hq_eq]
  have hpos : 0 < (ρ : Measure (ProbabilityMeasure unitInterval)) U :=
    (Measure.mem_support_iff_forall q).mp hq_supp U (hU_open.mem_nhds hqU)
  have hzero : (ρ : Measure (ProbabilityMeasure unitInterval)) U = 0 := by
    have hU_eq : U = {q | ¬ unitMean q ≤ deFinettiEssSupMean ρ} := by
      ext q
      simp [U, not_le]
    rw [hU_eq]
    exact ae_iff.mp (ae_unitMean_le_deFinettiEssSupMean ρ)
  exact hpos.ne' hzero

/-- For every mixing probability measure `ρ` on `ProbabilityMeasure unitInterval`, the support
infimum `deFinettiSupportInfMean ρ` equals the essential infimum `deFinettiEssInfMean ρ`. -/
theorem deFinettiSupportInfMean_eq_deFinettiEssInfMean
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiSupportInfMean ρ = deFinettiEssInfMean ρ := by
  refine le_antisymm (deFinettiSupportInfMean_le_deFinettiEssInfMean ρ) ?_
  by_contra! hlt
  obtain ⟨q, hq_supp, hq_eq⟩ := deFinettiSupportInfMean_mem_deFinettiComponentMeanSet ρ
  let U : Set (ProbabilityMeasure unitInterval) :=
    unitMean ⁻¹' Set.Iio (deFinettiEssInfMean ρ)
  have hU_open : IsOpen U := continuous_unitMean.isOpen_preimage _ isOpen_Iio
  have hqU : q ∈ U := by
    change unitMean q < deFinettiEssInfMean ρ
    rwa [hq_eq]
  have hpos : 0 < (ρ : Measure (ProbabilityMeasure unitInterval)) U :=
    (Measure.mem_support_iff_forall q).mp hq_supp U (hU_open.mem_nhds hqU)
  have hzero : (ρ : Measure (ProbabilityMeasure unitInterval)) U = 0 := by
    have hU_eq : U = {q | ¬ deFinettiEssInfMean ρ ≤ unitMean q} := by
      ext q
      simp [U, not_le]
    rw [hU_eq]
    exact ae_iff.mp (ae_deFinettiEssInfMean_le_unitMean ρ)
  exact hpos.ne' hzero

end DefinitionsAndExtrema

/-! ### 2. de Finetti exponential moment disintegration and tilt bound -/

section DeFinettiExponentialMoment

private theorem isProbabilityMeasure_bind_of_isProbabilityMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : α → Measure β) [∀ a, IsProbabilityMeasure (κ a)] (hκ : Measurable κ) :
    IsProbabilityMeasure (μ.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  simp

private theorem integral_bind_of_nonneg_bounded {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : α → Measure β) [∀ a, IsProbabilityMeasure (κ a)]
    (hκ : Measurable κ) {f : β → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) {C : ℝ} (hf_le : ∀ y, f y ≤ C) :
    ∫ y, f y ∂(μ.bind κ) = ∫ a, (∫ y, f y ∂κ a) ∂μ := by
  have hbind_prob : IsProbabilityMeasure (μ.bind κ) :=
    isProbabilityMeasure_bind_of_isProbabilityMeasure μ κ hκ
  have hf_int_bind : Integrable f (μ.bind κ) :=
    Integrable.of_mem_Icc 0 C hf_meas.aemeasurable
      (Filter.Eventually.of_forall fun y ↦ ⟨hf_nonneg y, hf_le y⟩)
  have hf_int_each : ∀ a, Integrable f (κ a) := fun a ↦
    Integrable.of_mem_Icc 0 C hf_meas.aemeasurable
      (Filter.Eventually.of_forall fun y ↦ ⟨hf_nonneg y, hf_le y⟩)
  let κKer : ProbabilityTheory.Kernel α β := ⟨κ, hκ⟩
  have hinner_meas : Measurable fun a ↦ ∫⁻ y, ENNReal.ofReal (f y) ∂κ a :=
    (hf_meas.ennreal_ofReal).lintegral_kernel (κ := κKer)
  have hinner_eq : ∀ a, ∫ y, f y ∂κ a = (∫⁻ y, ENNReal.ofReal (f y) ∂κ a).toReal := fun a ↦
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf_nonneg) (hf_int_each a).aestronglyMeasurable
  have hinner_int : Integrable (fun a ↦ ∫ y, f y ∂κ a) μ := by
    have hmeas_real : Measurable fun a ↦ ∫ y, f y ∂κ a := by
      rw [funext hinner_eq]
      exact hinner_meas.ennreal_toReal
    refine Integrable.of_mem_Icc 0 C hmeas_real.aemeasurable
      (Filter.Eventually.of_forall fun a ↦ ?_)
    refine ⟨integral_nonneg hf_nonneg, ?_⟩
    calc
      ∫ y, f y ∂κ a ≤ ∫ _ : β, C ∂κ a :=
        integral_mono (hf_int_each a) (integrable_const C) hf_le
      _ = C := by simp
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hf_nonneg) hf_int_bind.aestronglyMeasurable,
    Measure.lintegral_bind hκ.aemeasurable hf_meas.ennreal_ofReal.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun a ↦ integral_nonneg hf_nonneg)
      hinner_int.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun a ↦ ?_
  rw [hinner_eq a, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top (by simp : (ENNReal.ofReal C) ≠ ⊤) ?_
  calc
    ∫⁻ y, ENNReal.ofReal (f y) ∂κ a ≤ ∫⁻ _ : β, ENNReal.ofReal C ∂κ a :=
      lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hf_le y)
    _ = ENNReal.ofReal C := by simp

/-- If `pathLaw P X = Measure.deFinettiBarycenter ρ`, then for every `M : ℕ`, the `M`-prefix law
`TauCeti.Probability.prefixLaw P X M` equals the `ρ`-mixture of `M`-fold i.i.d. product laws on
`Fin M → unitInterval`. -/
theorem prefixLaw_eq_bind_pi_of_deFinettiBarycenter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → unitInterval} (hX_meas : ∀ n, Measurable (X n))
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    (hpath : TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval)))
    (M : ℕ) :
    TauCeti.Probability.prefixLaw P X M =
      (ρ : Measure (ProbabilityMeasure unitInterval)).bind
        (fun q ↦ (ProbabilityMeasure.pi fun _ : Fin M ↦ q).toMeasure) := by
  have hm_proj : Measurable (TauCeti.Probability.prefixProj unitInterval M) :=
    TauCeti.Probability.measurable_prefixProj M
  have hprefix_map :
      TauCeti.Probability.prefixLaw P X M =
        (TauCeti.Probability.pathLaw P X).map (TauCeti.Probability.prefixProj unitInterval M) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      TauCeti.Probability.pathLaw_def,
      Measure.map_map hm_proj (Measurable.of_eval hX_meas)]
    rfl
  have hpow : Measurable fun q : ProbabilityMeasure unitInterval ↦
      Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval) :=
    TauCeti.MeasureTheory.measurable_infinitePi_const
  rw [hprefix_map, hpath, Measure.deFinettiBarycenter_def,
    Measure.map_bind hpow.aemeasurable hm_proj.aemeasurable]
  congr 1
  funext q
  rw [ProbabilityMeasure.toMeasure_pi]
  exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const q M

/-- **Exponential moment disintegration (`\eqref{eq:apprindependence}`).**
When `pathLaw P X = Measure.deFinettiBarycenter ρ`, the expectation of `∏ m < M, exp (h * X m)`
under `P` equals `∫ q, (∫ x : unitInterval, exp (h * x) ∂q) ^ M ∂ρ`. -/
theorem integral_prod_exp_mul_eq_integral_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n))
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    (hpath : TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval)))
    (M : ℕ) (h : ℝ) :
    ∫ ω, (∏ m ∈ Finset.range M, Real.exp (h * (X m ω : ℝ))) ∂P =
      ∫ q : ProbabilityMeasure unitInterval,
        (∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) ^ M
          ∂(ρ : Measure (ProbabilityMeasure unitInterval)) := by
  have hm_eval : Measurable fun ω (m : Fin M) ↦ X m.val ω :=
    Measurable.of_eval fun m ↦ hX_meas m.val
  let g : (Fin M → unitInterval) → ℝ :=
    fun v ↦ ∏ m : Fin M, Real.exp (h * (v m : ℝ))
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun m _ ↦
      Real.measurable_exp.comp
        (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply m)))
  have hg_nonneg : ∀ v, 0 ≤ g v :=
    fun v ↦ Finset.prod_nonneg fun m _ ↦ (Real.exp_pos _).le
  have hg_le : ∀ v, g v ≤ (Real.exp |h|) ^ M := fun v ↦ by
    dsimp only [g]
    rw [← Real.exp_sum, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    calc
      ∑ m : Fin M, h * (v m : ℝ) ≤ ∑ _m : Fin M, |h| := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        calc
          h * (v m : ℝ) ≤ |h * (v m : ℝ)| := le_abs_self _
          _ = |h| * |(v m : ℝ)| := abs_mul h _
          _ = |h| * (v m : ℝ) := by rw [abs_of_nonneg (v m).2.1]
          _ ≤ |h| * 1 := mul_le_mul_of_nonneg_left (v m).2.2 (abs_nonneg h)
          _ = |h| := mul_one _
      _ = (M : ℝ) * |h| := by simp
  have hpush :
      ∫ ω, (∏ m ∈ Finset.range M, Real.exp (h * (X m ω : ℝ))) ∂P =
        ∫ v : Fin M → unitInterval, g v ∂(TauCeti.Probability.prefixLaw P X M) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      integral_map hm_eval.aemeasurable hg_meas.aestronglyMeasurable]
    congr 1
    funext ω
    dsimp only [g]
    rw [Fin.prod_univ_eq_prod_range (fun m ↦ Real.exp (h * (X m ω : ℝ))) M]
  have hκ : Measurable fun q : ProbabilityMeasure unitInterval ↦
      (ProbabilityMeasure.pi fun _ : Fin M ↦ q).toMeasure :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  rw [hpush, prefixLaw_eq_bind_pi_of_deFinettiBarycenter hX_meas hpath M,
    integral_bind_of_nonneg_bounded (ρ : Measure (ProbabilityMeasure unitInterval))
      (fun q ↦ (ProbabilityMeasure.pi fun _ : Fin M ↦ q).toMeasure)
      hκ hg_meas hg_nonneg hg_le]
  congr 1
  funext q
  rw [ProbabilityMeasure.toMeasure_pi]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin M ↦ (q : Measure unitInterval))
    (fun (_ : Fin M) (x : unitInterval) ↦ Real.exp (h * (x : ℝ)))
  simpa [g, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod

/-- **Exponential tilt upper bound (`\eqref{eq:hoeffdingup}`).**
If `pathLaw P X = Measure.deFinettiBarycenter ρ` and `unitMean q ≤ μ₊` for `ρ`-almost every `q`,
then for every `h > 0` and `t : ℝ`,
`P.real {ω | sampleMeanUnit X M ω - μ₊ ≥ t}` is at most
`exp ((-μ₊ - t) * h * M) * (1 - μ₊ + μ₊ * exp h) ^ M`. -/
theorem hoeffding_exchangeable_tilt_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n))
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    (hpath : TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval)))
    {M : ℕ} (hM : 0 < M) {muPlus : ℝ}
    (hae : ∀ᵐ (q : ProbabilityMeasure unitInterval) ∂(ρ : Measure
      (ProbabilityMeasure unitInterval)), unitMean q ≤ muPlus)
    {t h : ℝ} (hh : 0 < h) :
    P.real {ω | sampleMeanUnit X M ω - muPlus ≥ t} ≤
      Real.exp ((-muPlus - t) * h * (M : ℝ)) * (1 - muPlus + muPlus * Real.exp h) ^ M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let Y : Ω → ℝ := fun ω ↦
    ∑ m ∈ Finset.range M, (X m ω : ℝ) - (M : ℝ) * muPlus - (M : ℝ) * t
  have hY_meas : Measurable Y := by
    have hsum : Measurable fun ω ↦ ∑ m ∈ Finset.range M, (X m ω : ℝ) :=
      Finset.measurable_sum _ fun m _ ↦ measurable_subtype_coe.comp (hX_meas m)
    exact (hsum.sub measurable_const).sub measurable_const
  have hset :
      {ω | sampleMeanUnit X M ω - muPlus ≥ t} = {ω | 0 ≤ Y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleMeanUnit_apply, ge_iff_le, Y]
    rw [le_sub_iff_add_le, le_div_iff₀ hM_pos]
    constructor <;> intro hω <;> linarith
  have hexp_int : Integrable (fun ω ↦ Real.exp (h * Y ω)) P := by
    have hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (-(M : ℝ) * muPlus - (M : ℝ) * t)
        ((M : ℝ) - (M : ℝ) * muPlus - (M : ℝ) * t) := by
      refine Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩
      · have h0 : 0 ≤ ∑ m ∈ Finset.range M, (X m ω : ℝ) :=
          Finset.sum_nonneg fun m _ ↦ (X m ω).2.1
        dsimp only [Y]; linarith
      · have h1 : ∑ m ∈ Finset.range M, (X m ω : ℝ) ≤ (M : ℝ) := by
          calc
            ∑ m ∈ Finset.range M, (X m ω : ℝ) ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ (X m ω).2.2
            _ = (M : ℝ) := by simp
        dsimp only [Y]; linarith
    exact ProbabilityTheory.integrable_exp_mul_of_mem_Icc hY_meas.aemeasurable hY_mem
  have hmarkov : P.real {ω | 0 ≤ Y ω} ≤ ∫ ω, Real.exp (h * Y ω) ∂P :=
    measureReal_nonneg_le_integral_exp_mul hY_meas.aemeasurable hh.le hexp_int
  have hfact :
      (fun ω ↦ Real.exp (h * Y ω)) =
        fun ω ↦ Real.exp (-(M : ℝ) * h * t - (M : ℝ) * h * muPlus) *
          ∏ m ∈ Finset.range M, Real.exp (h * (X m ω : ℝ)) := by
    funext ω
    have h1 := exp_mul_sum_sub_eq (fun m : Fin M ↦ (X m.val ω : ℝ)) h muPlus t
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (X m ω : ℝ)) M,
      Fin.prod_univ_eq_prod_range (fun m ↦ Real.exp (h * (X m ω : ℝ))) M] at h1
    exact h1
  have hint_eq :
      ∫ ω, Real.exp (h * Y ω) ∂P =
        Real.exp (-(M : ℝ) * h * t - (M : ℝ) * h * muPlus) *
          ∫ q : ProbabilityMeasure unitInterval,
            (∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) ^ M
              ∂(ρ : Measure (ProbabilityMeasure unitInterval)) := by
    rw [hfact, integral_const_mul, integral_prod_exp_mul_eq_integral_pow hX_meas hpath M h]
  have hae_pow :
      ∀ᵐ (q : ProbabilityMeasure unitInterval) ∂(ρ : Measure (ProbabilityMeasure unitInterval)),
        (∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) ^ M ≤
          (1 - muPlus + muPlus * Real.exp h) ^ M := by
    filter_upwards [hae] with q hq
    have h1 := integral_exp_mul_le_of_mean_le_unitInterval (q := q) hh.le hq
    have h0 : 0 ≤ ∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval) :=
      integral_nonneg fun x ↦ (Real.exp_pos _).le
    exact pow_le_pow_left₀ h0 h1 M
  have hlhs_int :
      Integrable (fun q : ProbabilityMeasure unitInterval ↦
          (∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) ^ M)
        (ρ : Measure (ProbabilityMeasure unitInterval)) := by
    have hnonneg_exp : ∀ x : unitInterval, 0 ≤ Real.exp (h * (x : ℝ)) :=
      fun _ ↦ (Real.exp_pos _).le
    have hmeas_exp : Measurable fun x : unitInterval ↦ Real.exp (h * (x : ℝ)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_subtype_coe)
    let unitKer : ProbabilityTheory.Kernel (ProbabilityMeasure unitInterval) unitInterval :=
      { toFun := fun q ↦ (q : Measure unitInterval),
        measurable' := measurable_subtype_coe }
    have hmeas_inner :
        Measurable fun q : ProbabilityMeasure unitInterval ↦
          ∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval) := by
      have heq_lint :
          (fun q : ProbabilityMeasure unitInterval ↦
              ∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) =
            fun q : ProbabilityMeasure unitInterval ↦
              (∫⁻ x : unitInterval, ENNReal.ofReal (Real.exp (h * (x : ℝ)))
                ∂(q : Measure unitInterval)).toReal := by
        funext q
        exact integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall hnonneg_exp) hmeas_exp.aestronglyMeasurable
      rw [heq_lint]
      exact (hmeas_exp.ennreal_ofReal.lintegral_kernel (κ := unitKer)).ennreal_toReal
    refine Integrable.of_mem_Icc 0 ((Real.exp h) ^ M) (hmeas_inner.pow_const M).aemeasurable
      (Filter.Eventually.of_forall fun q ↦ ⟨pow_nonneg (integral_nonneg fun _ ↦
        (Real.exp_pos _).le) M, ?_⟩)
    have hq1 := integral_exp_mul_le_of_mean_le_unitInterval (q := q) hh.le (unitMean_le_one q)
    simp only [sub_self, zero_add, one_mul] at hq1
    exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hq1 M
  have hint_le :
      ∫ q : ProbabilityMeasure unitInterval,
          (∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) ^ M
            ∂(ρ : Measure (ProbabilityMeasure unitInterval)) ≤
        (1 - muPlus + muPlus * Real.exp h) ^ M := by
    calc
      ∫ q : ProbabilityMeasure unitInterval,
          (∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂(q : Measure unitInterval)) ^ M
            ∂(ρ : Measure (ProbabilityMeasure unitInterval)) ≤
          ∫ _ : ProbabilityMeasure unitInterval,
            (1 - muPlus + muPlus * Real.exp h) ^ M
              ∂(ρ : Measure (ProbabilityMeasure unitInterval)) :=
        integral_mono_ae hlhs_int (integrable_const _) hae_pow
      _ = (1 - muPlus + muPlus * Real.exp h) ^ M := by
        rw [integral_const, probReal_univ, one_smul]
  rw [hset]
  refine hmarkov.trans ?_
  rw [hint_eq, show -(M : ℝ) * h * t - (M : ℝ) * h * muPlus =
    (-muPlus - t) * h * (M : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le

end DeFinettiExponentialMoment

/-! ### 3. Main Hoeffding-type concentration inequalities for exchangeable random variables -/

section MainTheorems

/-- **Upper Hoeffding-type concentration bound for any `ρ`-a.e. upper mean threshold.**
If `pathLaw P X = Measure.deFinettiBarycenter ρ` and `unitMean q ≤ μ₊` for `ρ`-almost every `q`,
then for all `M > 0` and `t ≥ 0`:
`P.real {ω | sampleMeanUnit X M ω - μ₊ ≥ t} ≤ exp (-2 * M * t ^ 2)`. -/
theorem hoeffding_exchangeable_upper_of_ae_mean_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n))
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    (hpath : TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval)))
    {M : ℕ} (hM : 0 < M) {muPlus : ℝ}
    (hae : ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)), unitMean q ≤ muPlus)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω - muPlus ≥ t} ≤ Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  have hmu_ge_zero : 0 ≤ muPlus := by
    obtain ⟨q, hq⟩ := hae.exists
    exact (unitMean_nonneg q).trans hq
  by_cases ht0 : t = 0
  · subst ht0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases ht_gt : 1 - muPlus < t
  · have hsub : {ω | sampleMeanUnit X M ω - muPlus ≥ t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, ge_iff_le, Set.mem_empty_iff_false, iff_false, not_le]
      have h1 := sampleMeanUnit_le_one X hM ω
      linarith
    rw [hsub, measureReal_empty]
    exact (Real.exp_pos _).le
  have ht_le : t ≤ 1 - muPlus := le_of_not_gt ht_gt
  by_cases hmu0 : muPlus = 0
  · subst hmu0
    have hlt_exp : P.real {ω | sampleMeanUnit X M ω - 0 ≥ t} ≤ Real.exp (-2 * (M : ℝ) * t ^ 2) := by
      have htilt := hoeffding_exchangeable_tilt_bound hX_meas hpath hM hae
        (t := t) (h := 2 * t) (by linarith)
      have heq : Real.exp ((-0 - t) * (2 * t) * (M : ℝ)) * (1 - 0 + 0 * Real.exp (2 * t)) ^ M =
          Real.exp (-2 * (M : ℝ) * t ^ 2) := by
        simp only [neg_zero, zero_sub, sub_zero, zero_mul, add_zero, one_pow, mul_one]
        congr 1
        ring
      rwa [heq] at htilt
    exact hlt_exp
  have hmu_pos : 0 < muPlus := lt_of_le_of_ne hmu_ge_zero (Ne.symm hmu0)
  have hmu_lt_one : muPlus < 1 := by linarith
  have hcore : ∀ s : ℝ, 0 < s → s < 1 - muPlus →
      P.real {ω | sampleMeanUnit X M ω - muPlus ≥ s} ≤ Real.exp (-2 * (M : ℝ) * s ^ 2) := by
    intro s hs0 hs1
    obtain ⟨h₀, hh₀_pos, hh₀_bound⟩ := exists_pos_hoeffding_simpleBound hmu_pos hmu_lt_one hs0 hs1
    have htilt := hoeffding_exchangeable_tilt_bound hX_meas hpath hM hae (t := s) hh₀_pos
    have hbase_nonneg : 0 ≤ Real.exp (-muPlus * h₀ - s * h₀) *
        (1 - muPlus + muPlus * Real.exp h₀) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hexp_ge : 1 ≤ Real.exp h₀ := Real.one_le_exp hh₀_pos.le
      nlinarith
    have hpow := pow_le_pow_left₀ hbase_nonneg hh₀_bound M
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hpow
    have heq1 : (M : ℝ) * (-muPlus * h₀ - s * h₀) = (-muPlus - s) * h₀ * (M : ℝ) := by ring
    have heq2 : (M : ℝ) * (-2 * s ^ 2) = -2 * (M : ℝ) * s ^ 2 := by ring
    rw [heq1, heq2] at hpow
    exact htilt.trans hpow
  by_cases ht_lt : t < 1 - muPlus
  · exact hcore t ht_pos ht_lt
  have ht_eq : t = 1 - muPlus := le_antisymm ht_le (le_of_not_gt ht_lt)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (-2 * (M : ℝ) * s ^ 2)) t := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let s : ℝ := max (t / 2) (t - δ / 2)
  have hs_lt : s < t := max_lt (by linarith) (by linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_lt1 : s < 1 - muPlus := by linarith
  have hdist : dist s t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    have hge : t - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hexp_close : Real.exp (-2 * (M : ℝ) * s ^ 2) ≤ Real.exp (-2 * (M : ℝ) * t ^ 2) + ε := by
    have h1 := Real.dist_eq (Real.exp (-2 * (M : ℝ) * s ^ 2))
      (Real.exp (-2 * (M : ℝ) * t ^ 2)) ▸ hδ hdist
    linarith [(abs_lt.mp h1).2]
  have hmono_prob : P.real {ω | sampleMeanUnit X M ω - muPlus ≥ t} ≤
      P.real {ω | sampleMeanUnit X M ω - muPlus ≥ s} := by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hω ⊢
    linarith
  exact hmono_prob.trans ((hcore s hs_pos hs_lt1).trans hexp_close)

/-- **Lower Hoeffding-type concentration bound for any `ρ`-a.e. lower mean threshold.**
If `pathLaw P X = Measure.deFinettiBarycenter ρ` and `μ₋ ≤ unitMean q` for `ρ`-almost every `q`,
then for all `M > 0` and `t ≥ 0`:
`P.real {ω | μ₋ - sampleMeanUnit X M ω ≥ t} ≤ exp (-2 * M * t ^ 2)`. -/
theorem hoeffding_exchangeable_lower_of_ae_le_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n))
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)}
    (hpath : TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter (ρ : Measure (ProbabilityMeasure unitInterval)))
    {M : ℕ} (hM : 0 < M) {muMinus : ℝ}
    (hae : ∀ᵐ q ∂(ρ : Measure (ProbabilityMeasure unitInterval)), muMinus ≤ unitMean q)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | muMinus - sampleMeanUnit X M ω ≥ t} ≤ Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let Y : ℕ → Ω → unitInterval := fun m ω ↦ unitInterval.symm (X m ω)
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ measurable_unitInterval_symm.comp (hX_meas n)
  let symmProb : ProbabilityMeasure unitInterval → ProbabilityMeasure unitInterval :=
    fun q ↦ q.map unitInterval.symm
  have hsymm_meas : Measurable symmProb :=
    ((Measure.measurable_map unitInterval.symm measurable_unitInterval_symm).comp
      measurable_subtype_coe).subtype_mk
  let ρ' : ProbabilityMeasure (ProbabilityMeasure unitInterval) :=
    ρ.map symmProb
  have hpath_Y : TauCeti.Probability.pathLaw P Y =
      Measure.deFinettiBarycenter (ρ' : Measure (ProbabilityMeasure unitInterval)) := by
    let pathSymm : (ℕ → unitInterval) → (ℕ → unitInterval) :=
      fun x n ↦ unitInterval.symm (x n)
    have hpathSymm_meas : Measurable pathSymm :=
      Measurable.of_eval fun n ↦ measurable_unitInterval_symm.comp (measurable_pi_apply n)
    have h1 : TauCeti.Probability.pathLaw P Y =
        (TauCeti.Probability.pathLaw P X).map pathSymm := by
      rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def,
        Measure.map_map hpathSymm_meas (Measurable.of_eval hX_meas)]
      rfl
    have hpow : Measurable fun q : ProbabilityMeasure unitInterval ↦
        Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval) :=
      TauCeti.MeasureTheory.measurable_infinitePi_const
    rw [h1, hpath, Measure.deFinettiBarycenter_def, Measure.deFinettiBarycenter_def,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_bind hpow.aemeasurable hpathSymm_meas.aemeasurable,
      Measure.bind_map hsymm_meas.aemeasurable hpow.aemeasurable]
    congr 1
    funext q
    have hinj : Function.Injective (id : ℕ → ℕ) := Function.injective_id
    have hmap_inf := TauCeti.MeasureTheory.map_infinitePi_comp_injective
      q hinj measurable_unitInterval_symm
    simpa [pathSymm, symmProb, ProbabilityMeasure.toMeasure_map] using hmap_inf
  have hae_Y : ∀ᵐ q' ∂(ρ' : Measure (ProbabilityMeasure unitInterval)),
      unitMean q' ≤ 1 - muMinus := by
    let unitKer : ProbabilityTheory.Kernel (ProbabilityMeasure unitInterval) unitInterval :=
      { toFun := fun q ↦ (q : Measure unitInterval),
        measurable' := measurable_subtype_coe }
    have hmeas_mean : Measurable unitMean := by
      have heq : unitMean = fun q : ProbabilityMeasure unitInterval ↦
          (∫⁻ x : unitInterval, ENNReal.ofReal (x : ℝ) ∂(q : Measure unitInterval)).toReal := by
        funext q
        exact integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ x.2.1)
          measurable_subtype_coe.aestronglyMeasurable
      rw [heq]
      exact ((measurable_subtype_coe.ennreal_ofReal).lintegral_kernel (κ := unitKer)).ennreal_toReal
    rw [ProbabilityMeasure.toMeasure_map]
    simp only [← Set.mem_Iic]
    rw [ae_map_iff hsymm_meas.aemeasurable (measurableSet_Iic.preimage hmeas_mean)]
    filter_upwards [hae] with q hq
    have hsymm_val : unitMean (symmProb q) = 1 - unitMean q := unitMean_map_symm q
    change unitMean (symmProb q) ≤ 1 - muMinus
    linarith
  have hset :
      {ω | muMinus - sampleMeanUnit X M ω ≥ t} =
        {ω | sampleMeanUnit Y M ω - (1 - muMinus) ≥ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ge_iff_le]
    have hsymm_eq : sampleMeanUnit Y M ω = 1 - sampleMeanUnit X M ω :=
      sampleMeanUnit_symm X hM ω
    rw [hsymm_eq]
    constructor <;> intro hω <;> linarith
  rw [hset]
  exact hoeffding_exchangeable_upper_of_ae_mean_le hY_meas hpath_Y hM hae_Y ht

private theorem pathLaw_eq_deFinettiBarycenter_deFinettiMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter
        ((TauCeti.Probability.deFinettiMeasure P X :
          ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
          Measure (ProbabilityMeasure unitInterval)) := by
  rw [Measure.deFinettiBarycenter_def]
  exact TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_exchangeable
    hX_exch hX_meas

/-- The common marginal expectation `∫ ω, (X 0 ω : ℝ) ∂P` of a measurable exchangeable
`unitInterval`-valued sequence equals the integral of component means `unitMean q` under its
canonical de Finetti mixing measure `TauCeti.Probability.deFinettiMeasure P X`. -/
theorem integral_unitMean_deFinettiMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    ∫ ω, (X 0 ω : ℝ) ∂P =
      ∫ q : ProbabilityMeasure unitInterval, unitMean q
        ∂(TauCeti.Probability.deFinettiMeasure P X : Measure (ProbabilityMeasure unitInterval))
          := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  have hpath := pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch
  have hpref := prefixLaw_eq_bind_pi_of_deFinettiBarycenter hX_meas hpath 1
  have hm_eval : Measurable fun ω (i : Fin 1) ↦ X i.val ω :=
    Measurable.of_eval fun i ↦ hX_meas i.val
  let f : (Fin 1 → unitInterval) → ℝ := fun v ↦ (v 0 : ℝ)
  have hf_meas : Measurable f := measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hf_nonneg : ∀ v, 0 ≤ f v := fun v ↦ (v 0).2.1
  have hf_le : ∀ v, f v ≤ 1 := fun v ↦ (v 0).2.2
  have hpush :
      ∫ ω, (X 0 ω : ℝ) ∂P =
        ∫ v : Fin 1 → unitInterval, f v ∂(TauCeti.Probability.prefixLaw P X 1) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      integral_map hm_eval.aemeasurable hf_meas.aestronglyMeasurable]
    rfl
  have hκ : Measurable fun q : ProbabilityMeasure unitInterval ↦
      (ProbabilityMeasure.pi fun _ : Fin 1 ↦ q).toMeasure :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  rw [hpush, hpref, integral_bind_of_nonneg_bounded
      (ρ : Measure (ProbabilityMeasure unitInterval))
      (fun q ↦ (ProbabilityMeasure.pi fun _ : Fin 1 ↦ q).toMeasure)
      hκ hf_meas hf_nonneg hf_le]
  congr 1
  funext q
  rw [ProbabilityMeasure.toMeasure_pi]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 1 ↦ (q : Measure unitInterval))
    (fun (_ : Fin 1) (x : unitInterval) ↦ (x : ℝ))
  simpa [f, Fin.prod_univ_one, unitMean_def] using hprod

/-- **Main Result — Upper Tail Bound (Lemma 3.1(i), `\eqref{eq:upbd1}`).**
For `M > 0`, an exchangeable `unitInterval`-valued sequence `X : ℕ → Ω → unitInterval` with
measurable coordinates on a probability space `(Ω, P)`, canonical de Finetti mixing measure
`ρ = TauCeti.Probability.deFinettiMeasure P X`, and `t ≥ 0` (in particular `0 < t < 1 - μ̃₊`):
`P.real {ω | sampleMeanUnit X M ω - deFinettiSupportSupMean ρ ≥ t} ≤ exp (-2 * M * t ^ 2)`. -/
theorem exchangeable_hoeffding_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω -
        deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  hoeffding_exchangeable_upper_of_ae_mean_le hX_meas
    (pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch) hM
    (ae_unitMean_le_deFinettiSupportSupMean _) ht

/-- **Main Result — Lower Tail Bound (Lemma 3.1(ii), `\eqref{eq:lwbd1}`).**
For `M > 0`, an exchangeable `unitInterval`-valued sequence `X : ℕ → Ω → unitInterval` with
measurable coordinates on a probability space `(Ω, P)`, canonical de Finetti mixing measure
`ρ = TauCeti.Probability.deFinettiMeasure P X`, and `t ≥ 0` (in particular `0 < t < μ̃₋`):
`P.real {ω | deFinettiSupportInfMean ρ - sampleMeanUnit X M ω ≥ t} ≤ exp (-2 * M * t ^ 2)`. -/
theorem exchangeable_hoeffding_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) -
        sampleMeanUnit X M ω ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  hoeffding_exchangeable_lower_of_ae_le_mean hX_meas
    (pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch) hM
    (ae_deFinettiSupportInfMean_le_unitMean _) ht

/-- **Introduction Tail Bounds (`\eqref{eq:upbd}` and `\eqref{eq:lwbd}`).**
Both one-sided tail probabilities are bounded by `2 * exp (-2 * M * t ^ 2)`. -/
theorem exchangeable_hoeffding_two_sided_intro {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω -
        deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) ≥ t} ≤
      2 * Real.exp (-2 * (M : ℝ) * t ^ 2) ∧
    P.real {ω | deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) -
        sampleMeanUnit X M ω ≥ t} ≤
      2 * Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  have hup := exchangeable_hoeffding_upper hX_meas hX_exch hM ht
  have hlw := exchangeable_hoeffding_lower hX_meas hX_exch hM ht
  have hexp_pos : 0 ≤ Real.exp (-2 * (M : ℝ) * t ^ 2) := (Real.exp_pos _).le
  exact ⟨by linarith, by linarith⟩

/-- **High-probability interval containment around `[μ̃₋, μ̃₊]` (Section 1, line 213).**
The probability that `sampleMeanUnit X M ω` exits `(μ̃₋ - t, μ̃₊ + t)` is at most
`2 * exp (-2 * M * t ^ 2)`. -/
theorem exchangeable_hoeffding_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω ≤
        deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) - t ∨
      deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) + t ≤
        sampleMeanUnit X M ω} ≤
      2 * Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  let A : Set Ω := {ω | deFinettiSupportInfMean ρ - sampleMeanUnit X M ω ≥ t}
  let B : Set Ω := {ω | sampleMeanUnit X M ω - deFinettiSupportSupMean ρ ≥ t}
  have hsub :
      {ω | sampleMeanUnit X M ω ≤ deFinettiSupportInfMean ρ - t ∨
          deFinettiSupportSupMean ρ + t ≤ sampleMeanUnit X M ω} ⊆ A ∪ B := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, ge_iff_le] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc
    P.real {ω | sampleMeanUnit X M ω ≤ deFinettiSupportInfMean ρ - t ∨
          deFinettiSupportSupMean ρ + t ≤ sampleMeanUnit X M ω} ≤ P.real (A ∪ B) :=
      measureReal_mono hsub
    _ ≤ P.real A + P.real B := measureReal_union_le A B
    _ ≤ Real.exp (-2 * (M : ℝ) * t ^ 2) + Real.exp (-2 * (M : ℝ) * t ^ 2) :=
      add_le_add (exchangeable_hoeffding_lower hX_meas hX_exch hM ht)
        (exchangeable_hoeffding_upper hX_meas hX_exch hM ht)
    _ = 2 * Real.exp (-2 * (M : ℝ) * t ^ 2) := by ring

/-- **Introduction interval containment (`\eqref{eq:upbd}`).**
The probability that `sampleMeanUnit X M ω` does not belong to `Set.Icc (μ̃₋ - t) (μ̃₊ + t)` is at
most `2 * exp (-2 * M * t ^ 2)`. -/
theorem exchangeable_hoeffding_not_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω ∉
        Set.Icc (deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) - t)
          (deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) + t)} ≤
      2 * Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  have hsub :
      {ω | sampleMeanUnit X M ω ∉
          Set.Icc (deFinettiSupportInfMean ρ - t) (deFinettiSupportSupMean ρ + t)} ⊆
        {ω | sampleMeanUnit X M ω ≤ deFinettiSupportInfMean ρ - t ∨
          deFinettiSupportSupMean ρ + t ≤ sampleMeanUnit X M ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hω ⊢
    rcases hω with hlt | hgt
    · exact Or.inl hlt.le
    · exact Or.inr hgt.le
  exact (measureReal_mono hsub).trans (exchangeable_hoeffding_interval hX_meas hX_exch hM ht)

/-- For a measurable exchangeable `unitInterval`-valued process `X` on a finite measure space and
any injective finite index selection `idx : Fin M → ℕ`, the subset sample mean
`sampleMeanUnitSubset X idx` has the same distribution as `sampleMeanUnit X M`. -/
theorem identDistrib_sampleMeanUnitSubset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} {idx : Fin M → ℕ} (hidx : Function.Injective idx) :
    ProbabilityTheory.IdentDistrib (sampleMeanUnitSubset X idx) (sampleMeanUnit X M) P P := by
  have hmix : TauCeti.Probability.MixedIID P X :=
    TauCeti.Probability.mixedIID_of_exchangeable hX_exch hX_meas
  have hblock : TauCeti.Probability.blockLaw P X idx = TauCeti.Probability.prefixLaw P X M :=
    hmix.blockLaw_eq_prefixLaw_of_injective hidx
  have hm_idx : Measurable fun ω (j : Fin M) ↦ X (idx j) ω :=
    Measurable.of_eval fun j ↦ hX_meas (idx j)
  have hm_pref : Measurable fun ω (j : Fin M) ↦ X j.val ω :=
    Measurable.of_eval fun j ↦ hX_meas j.val
  let avg : (Fin M → unitInterval) → ℝ := fun v ↦ (∑ j : Fin M, (v j : ℝ)) / (M : ℝ)
  have havg : Measurable avg :=
    (Finset.measurable_sum _ fun j _ ↦
      measurable_subtype_coe.comp (measurable_pi_apply j)).div_const (M : ℝ)
  have hfst : sampleMeanUnitSubset X idx = avg ∘ fun ω (j : Fin M) ↦ X (idx j) ω := by
    funext ω
    simp only [Function.comp_apply, sampleMeanUnitSubset_apply, avg]
  have hsnd : sampleMeanUnit X M = avg ∘ fun ω (j : Fin M) ↦ X j.val ω := by
    funext ω
    simp only [Function.comp_apply, sampleMeanUnit_apply, avg]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (X j ω : ℝ)) M]
  refine ⟨hfst ▸ (havg.comp hm_idx).aemeasurable, hsnd ▸ (havg.comp hm_pref).aemeasurable, ?_⟩
  rw [hfst, hsnd, ← Measure.map_map havg hm_idx, ← Measure.map_map havg hm_pref,
    ← TauCeti.Probability.blockLaw_def P X idx,
    ← TauCeti.Probability.blockLaw_def P X (fun j : Fin M ↦ j.val),
    ← TauCeti.Probability.prefixLaw_def P X M, hblock]

/-- Upper Hoeffding-type concentration bound for the sample mean along any injective finite index
selection `idx : Fin M → ℕ` of an exchangeable `unitInterval`-valued sequence. -/
theorem exchangeable_hoeffding_subset_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {idx : Fin M → ℕ} (hidx : Function.Injective idx)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnitSubset X idx ω -
        deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let c : ℝ := deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X)
  let s : Set ℝ := {y : ℝ | y - c ≥ t}
  have hs : MeasurableSet s := measurableSet_Ici.preimage (measurable_id.sub_const c)
  have hid := (identDistrib_sampleMeanUnitSubset hX_meas hX_exch hidx).measure_mem_eq hs
  have hpre1 :
      {ω | sampleMeanUnitSubset X idx ω - c ≥ t} = (sampleMeanUnitSubset X idx) ⁻¹' s := rfl
  have hpre2 :
      {ω | sampleMeanUnit X M ω - c ≥ t} = (sampleMeanUnit X M) ⁻¹' s := rfl
  rw [measureReal_def, hpre1, hid, ← hpre2, ← measureReal_def]
  exact exchangeable_hoeffding_upper hX_meas hX_exch hM ht

/-- Lower Hoeffding-type concentration bound for the sample mean along any injective finite index
selection `idx : Fin M → ℕ` of an exchangeable `unitInterval`-valued sequence. -/
theorem exchangeable_hoeffding_subset_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {idx : Fin M → ℕ} (hidx : Function.Injective idx)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) -
        sampleMeanUnitSubset X idx ω ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let c : ℝ := deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X)
  let s : Set ℝ := {y : ℝ | c - y ≥ t}
  have hs : MeasurableSet s := measurableSet_Ici.preimage (measurable_const.sub measurable_id)
  have hid := (identDistrib_sampleMeanUnitSubset hX_meas hX_exch hidx).measure_mem_eq hs
  have hpre1 :
      {ω | c - sampleMeanUnitSubset X idx ω ≥ t} = (sampleMeanUnitSubset X idx) ⁻¹' s := rfl
  have hpre2 :
      {ω | c - sampleMeanUnit X M ω ≥ t} = (sampleMeanUnit X M) ⁻¹' s := rfl
  rw [measureReal_def, hpre1, hid, ← hpre2, ← measureReal_def]
  exact exchangeable_hoeffding_lower hX_meas hX_exch hM ht

/-- **Essential-supremum refinement of Lemma 3.1(i) (Section 3, lines 557–560).** -/
theorem exchangeable_hoeffding_essSup_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω -
        deFinettiEssSupMean (TauCeti.Probability.deFinettiMeasure P X) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  hoeffding_exchangeable_upper_of_ae_mean_le hX_meas
    (pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch) hM
    (ae_unitMean_le_deFinettiEssSupMean _) ht

/-- **Essential-infimum refinement of Lemma 3.1(ii) (Section 3, lines 557–560).** -/
theorem exchangeable_hoeffding_essInf_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | deFinettiEssInfMean (TauCeti.Probability.deFinettiMeasure P X) -
        sampleMeanUnit X M ω ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  hoeffding_exchangeable_lower_of_ae_le_mean hX_meas
    (pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch) hM
    (ae_deFinettiEssInfMean_le_unitMean _) ht

/-- **Recovery of Hoeffding's inequality for i.i.d. random variables.**
When `X : ℕ → Ω → unitInterval` is i.i.d. with common law `r`, its de Finetti mixing measure is
the Dirac measure at `r`, so both support extrema equal `∫ ω, (X 0 ω : ℝ) ∂P` and the
exchangeable Hoeffding bounds yield both tails of classical Hoeffding's inequality. -/
theorem hoeffding_iid_of_exchangeable_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hindep : ProbabilityTheory.iIndepFun X P)
    {r : ProbabilityMeasure unitInterval} (hr : ∀ n, P.map (X n) = (r : Measure unitInterval))
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω - (∫ ω', (X 0 ω' : ℝ) ∂P) ≥ t} ≤
        Real.exp (-2 * (M : ℝ) * t ^ 2) ∧
      P.real {ω | (∫ ω', (X 0 ω' : ℝ) ∂P) - sampleMeanUnit X M ω ≥ t} ≤
        Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  have hmix : TauCeti.Probability.MixedIIDWith P X fun _ ↦ r :=
    TauCeti.Probability.MixedIIDWith.of_iIndepFun_map_eq hindep
      (fun n ↦ (hX_meas n).aemeasurable) hr
  have hexch : TauCeti.Probability.Exchangeable P X := hmix.exchangeable
  have hdef : TauCeti.Probability.deFinettiMeasure P X = ⟨Measure.dirac r, inferInstance⟩ :=
    deFinettiMeasure_eq_dirac_of_iid hX_meas hindep hr
  have hsup_eq : deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X) =
      ∫ ω', (X 0 ω' : ℝ) ∂P := by
    rw [hdef, deFinettiSupportSupMean_dirac, unitMean_eq_integral (hX_meas 0) (hr 0)]
  have hinf_eq : deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X) =
      ∫ ω', (X 0 ω' : ℝ) ∂P := by
    rw [hdef, deFinettiSupportInfMean_dirac, unitMean_eq_integral (hX_meas 0) (hr 0)]
  refine ⟨?_, ?_⟩
  · have hup := exchangeable_hoeffding_upper hX_meas hexch hM ht
    rwa [hsup_eq] at hup
  · have hlw := exchangeable_hoeffding_lower hX_meas hexch hM ht
    rwa [hinf_eq] at hlw

/-- **Upper-tail recovery of Hoeffding's inequality for i.i.d. random variables.** -/
theorem hoeffding_iid_of_exchangeable_hoeffding_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hindep : ProbabilityTheory.iIndepFun X P)
    {r : ProbabilityMeasure unitInterval} (hr : ∀ n, P.map (X n) = (r : Measure unitInterval))
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω - (∫ ω', (X 0 ω' : ℝ) ∂P) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  (hoeffding_iid_of_exchangeable_hoeffding hX_meas hindep hr hM ht).1

/-- **Lower-tail recovery of Hoeffding's inequality for i.i.d. random variables.** -/
theorem hoeffding_iid_of_exchangeable_hoeffding_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hindep : ProbabilityTheory.iIndepFun X P)
    {r : ProbabilityMeasure unitInterval} (hr : ∀ n, P.map (X n) = (r : Measure unitInterval))
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∫ ω', (X 0 ω' : ℝ) ∂P) - sampleMeanUnit X M ω ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) :=
  (hoeffding_iid_of_exchangeable_hoeffding hX_meas hindep hr hM ht).2

end MainTheorems

end Papers.arxiv_2603_10190
