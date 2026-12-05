module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851, https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.CancellativePairs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2610_03851.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Uniform Set-Family Laws, Recovering Potentials, and Coefficient Decomposition

This module constructs the canonical uniform independent product probability measure for pairs of
finite set families, proves coordinate-marginal, entropy, swap-symmetry, and deterministic-recovery
identities for recovering pairs, and develops the scalar potential functions, rational weight table,
and binary-entropy coefficient decomposition for Simone Costa's upper bound on recovering pairs
(`arXiv:2610.03851`).

## Main declarations

* `Papers.arxiv_2610_03851.margProb`, `Papers.arxiv_2610_03851.uniformFamilyPMF`,
  `Papers.arxiv_2610_03851.uniformPairMeasure`, `Papers.arxiv_2610_03851.fstSet`,
  `Papers.arxiv_2610_03851.sndSet`, `Papers.arxiv_2610_03851.diffZ`,
  `Papers.arxiv_2610_03851.diffW`: coordinate marginal probabilities and the uniform independent
  pair law on `Finset α × Finset α`.
* `Papers.arxiv_2610_03851.setEnt_univ_eq_shannonEntropyRVTwo_finset`,
  `Papers.arxiv_2610_03851.recoverLeft`, `Papers.arxiv_2610_03851.recoverRight`,
  `Papers.arxiv_2610_03851.condEntropyRVTwo_fstSet_diffZ_eq_zero`,
  `Papers.arxiv_2610_03851.shannonEntropyRVTwo_fstSet_diffZ`: full-ground-set subset-entropy
  bridge and almost-sure recovery of `A` from `A \ B` and `B` from `B \ A`.
* `Papers.arxiv_2610_03851.gEnt`,
  `Papers.arxiv_2610_03851.mutualInfoRVTwo_bernoulli_sdiff_eq_gEnt`,
  `Papers.arxiv_2610_03851.vHat`, `Papers.arxiv_2610_03851.wBound`,
  `Papers.arxiv_2610_03851.fhLog`, `Papers.arxiv_2610_03851.fDirect`: entropy-difference and
  cancellative-pair scalar potential functions.
* `Papers.arxiv_2610_03851.muConst`, `Papers.arxiv_2610_03851.muMinus`,
  `Papers.arxiv_2610_03851.qBound`, `Papers.arxiv_2610_03851.marginalDomain`,
  `Papers.arxiv_2610_03851.costaWeight0`, `Papers.arxiv_2610_03851.costaLambda`,
  `Papers.arxiv_2610_03851.costaTau`, `Papers.arxiv_2610_03851.costaWeight`,
  `Papers.arxiv_2610_03851.gCombined`: target bases, marginal domain, rational weights, and
  combined potential.
* `Papers.arxiv_2610_03851.coeffX`, `Papers.arxiv_2610_03851.coeffY`,
  `Papers.arxiv_2610_03851.coeffP`, `Papers.arxiv_2610_03851.coeffQ`,
  `Papers.arxiv_2610_03851.gCombined_eq_coeff`: nonnegative binary-entropy coefficient
  decomposition of `gCombined`.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 2 (, `\eqref{eq:basic-notation}`): `margProb`, `sum_margProb_eq`,
  `uniformFamilyPMF`, `uniformPairMeasure`, `fstSet`, `sndSet`, `diffZ`, `diffW`,
  `indepFun_fstSet_sndSet`, `shannonEntropyRVTwo_fstSet`, `shannonEntropyRVTwo_sndSet`,
  `shannonEntropyRVTwo_pair_fstSet_sndSet`, `setEnt_univ_eq_shannonEntropyRVTwo_finset`,
  `setEnt_singleton_diffZ`, `setEnt_singleton_diffW`, `recoverLeft`, `recoverRight`,
  `shannonEntropyRVTwo_fstSet_diffZ`, `shannonEntropyRVTwo_sndSet_diffW`.
* Section 3 (, `\eqref{eq:g}`, `\eqref{eq:Vhat}`, `\eqref{eq:W}`,
  `\eqref{eq:F}`): `gEnt`, `gEnt_nonneg`, `mutualInfoRVTwo_bernoulli_sdiff_eq_gEnt`, `vHat`,
  `wBound`, `fhLog`, `fDirect`.
* Section 4 (, `\eqref{eq:mu}`, `\eqref{eq:domain}`, `\eqref{eq:G}`):
  `muConst`, `qBound`, `marginalDomain`, `costaWeight0`, `costaLambda`, `costaTau`,
  `costaWeight`, `gCombined`.
* Appendix A (, `\eqref{eq:coeff-appendix}`, ):
  `muMinus`, `coeffX`, `coeffY`, `coeffP`, `coeffQ`, `gCombined_eq_coeff`, `coeffX_nonneg`,
  `coeffY_nonneg`, `coeffP_nonneg`, `coeffQ_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Finset
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Uniform Independent Set-Family Model -/

section UniformSetFamily

/-- Marginal membership probability `a_i = |{A ∈ 𝒜 : i ∈ A}| / |𝒜|` of coordinate `i` in a finite
set family `𝒜`. -/
def margProb {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) : ℝ :=
  (#(𝒜.filter (i ∈ ·)) : ℝ) / (#𝒜 : ℝ)

/-- Definitional unfolding of `margProb`. -/
theorem margProb_def {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    margProb 𝒜 i = (#(𝒜.filter (i ∈ ·)) : ℝ) / (#𝒜 : ℝ) := by rfl

/-- Nonnegativity `0 ≤ margProb 𝒜 i`. -/
theorem margProb_nonneg {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) (i : α) :
    0 ≤ margProb 𝒜 i := by
  rw [margProb_def]
  positivity

/-- Upper bound `margProb 𝒜 i ≤ 1` for a nonempty family `𝒜`. -/
theorem margProb_le_one {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty)
    (i : α) : margProb 𝒜 i ≤ 1 := by
  have hpos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr h𝒜.card_pos
  rw [margProb_def, div_le_one hpos]
  exact Nat.cast_le.mpr (Finset.card_filter_le 𝒜 (i ∈ ·))

/-- Every coordinate marginal of a nonempty set family lies in `[0, 1]`. -/
theorem margProb_mem_Icc {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty)
    (i : α) : margProb 𝒜 i ∈ Set.Icc 0 1 :=
  ⟨margProb_nonneg 𝒜 i, margProb_le_one h𝒜 i⟩

private lemma sum_card_filter_mem_eq {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    (∑ i : α, (#(𝒜.filter (i ∈ ·)) : ℝ)) = ∑ A ∈ 𝒜, (#A : ℝ) := by
  have h1 : ∀ i : α, (#(𝒜.filter (i ∈ ·)) : ℝ) = ∑ A ∈ 𝒜, if i ∈ A then (1 : ℝ) else 0 :=
    fun i ↦ by simp [Finset.sum_boole]
  have h2 : ∀ A : Finset α, (∑ i : α, if i ∈ A then (1 : ℝ) else 0) = (#A : ℝ) := fun A ↦ by
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (· ∈ A) = A := by ext i; simp
    rw [hfilter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]

/-- Double-counting identity `∑ i, margProb 𝒜 i = (∑ A ∈ 𝒜, |A|) / |𝒜|` for a nonempty family `𝒜`
on a finite ground type `α`. -/
theorem sum_margProb_eq {α : Type*} [Fintype α] [DecidableEq α] {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) :
    ∑ i : α, margProb 𝒜 i = (∑ A ∈ 𝒜, (#A : ℝ)) / (#𝒜 : ℝ) := by
  have hne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
  rw [eq_div_iff hne, Finset.sum_mul]
  have hterm : ∀ i : α, margProb 𝒜 i * (#𝒜 : ℝ) = (#(𝒜.filter (i ∈ ·)) : ℝ) := fun i ↦ by
    rw [margProb_def, div_mul_cancel₀ _ hne]
  simp_rw [hterm]
  exact sum_card_filter_mem_eq 𝒜

/-- Uniform probability mass function on a nonempty finite family `𝒜 : Finset (Finset α)`. -/
def uniformFamilyPMF {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) :
    PMF (Finset α) :=
  PMF.ofFinset (fun A ↦ if A ∈ 𝒜 then (#𝒜 : ℝ≥0∞)⁻¹ else 0) 𝒜
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h𝒜.card_ne_zero)
          (ENNReal.natCast_ne_top _)])
    (fun A hA ↦ by simp [hA])

/-- Definitional unfolding of `uniformFamilyPMF`. -/
theorem uniformFamilyPMF_def {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) :
    uniformFamilyPMF h𝒜 =
      PMF.ofFinset (fun A ↦ if A ∈ 𝒜 then (#𝒜 : ℝ≥0∞)⁻¹ else 0) 𝒜
        (by
          rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h𝒜.card_ne_zero)
              (ENNReal.natCast_ne_top _)])
        (fun A hA ↦ by simp [hA]) := by rfl

@[simp, grind =] theorem uniformFamilyPMF_apply {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (A : Finset α) :
    uniformFamilyPMF h𝒜 A = if A ∈ 𝒜 then (#𝒜 : ℝ≥0∞)⁻¹ else 0 := by rfl

@[simp] theorem support_uniformFamilyPMF {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) :
    (uniformFamilyPMF h𝒜).support = (𝒜 : Set (Finset α)) := by
  ext A
  by_cases hA : A ∈ 𝒜 <;> simp [PMF.mem_support_iff, hA, ENNReal.natCast_ne_top]

/-- Singleton probability of `(uniformFamilyPMF h𝒜).toMeasure` on a finite ground type. -/
theorem uniformFamilyPMF_toMeasure_real_singleton {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (A : Finset α) :
    (uniformFamilyPMF h𝒜).toMeasure.real {A} = if A ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0 := by
  rw [Measure.real,
    (uniformFamilyPMF h𝒜).toMeasure_apply_singleton A (measurableSet_singleton A),
    uniformFamilyPMF_apply]
  split_ifs <;> simp

/-- Real measure of a measurable event under `(uniformFamilyPMF h𝒜).toMeasure`. -/
theorem uniformFamilyPMF_toMeasure_real_apply {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) {S : Set (Finset α)} (hS : MeasurableSet S)
    [DecidablePred (· ∈ S)] :
    (uniformFamilyPMF h𝒜).toMeasure.real S = (#(𝒜.filter (· ∈ S)) : ℝ) / (#𝒜 : ℝ) := by
  rw [Measure.real, uniformFamilyPMF_def, PMF.toMeasure_ofFinset_apply _ _ S hS,
    tsum_eq_sum (s := 𝒜) fun A hA ↦ by simp [Set.indicator_apply, hA]]
  have hsum : (∑ A ∈ 𝒜, S.indicator (fun X ↦ if X ∈ 𝒜 then (#𝒜 : ℝ≥0∞)⁻¹ else 0) A) =
      (#(𝒜.filter (· ∈ S)) : ℝ≥0∞) * (#𝒜 : ℝ≥0∞)⁻¹ := by
    have hcongr : (∑ A ∈ 𝒜, S.indicator (fun X ↦ if X ∈ 𝒜 then (#𝒜 : ℝ≥0∞)⁻¹ else 0) A) =
        ∑ A ∈ 𝒜.filter (· ∈ S), (#𝒜 : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      by_cases hAS : A ∈ S <;> simp [hA, hAS]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

/-- Canonical product probability measure on `Finset α × Finset α` modeling independent uniform
random sets `(A, B) ∈ 𝒜 × ℬ`. -/
def uniformPairMeasure {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) : Measure (Finset α × Finset α) :=
  (uniformFamilyPMF h𝒜).toMeasure.prod (uniformFamilyPMF hℬ).toMeasure

/-- Definitional unfolding of `uniformPairMeasure`. -/
theorem uniformPairMeasure_def {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    uniformPairMeasure h𝒜 hℬ =
      (uniformFamilyPMF h𝒜).toMeasure.prod (uniformFamilyPMF hℬ).toMeasure := by rfl

/-- `uniformPairMeasure h𝒜 hℬ` is a probability measure. -/
instance instIsProbabilityMeasureUniformPairMeasure {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    IsProbabilityMeasure (uniformPairMeasure h𝒜 hℬ) := by
  rw [uniformPairMeasure_def]
  infer_instance

/-- First coordinate random set `A(ω) = ω.1` on `Finset α × Finset α`. -/
def fstSet {α : Type*} (ω : Finset α × Finset α) : Finset α := ω.1

/-- Definitional unfolding of `fstSet`. -/
theorem fstSet_def {α : Type*} : (fstSet : Finset α × Finset α → Finset α) = Prod.fst := by rfl

@[simp, grind =] theorem fstSet_apply {α : Type*} (ω : Finset α × Finset α) :
    fstSet ω = ω.1 := by rfl

/-- Second coordinate random set `B(ω) = ω.2` on `Finset α × Finset α`. -/
def sndSet {α : Type*} (ω : Finset α × Finset α) : Finset α := ω.2

/-- Definitional unfolding of `sndSet`. -/
theorem sndSet_def {α : Type*} : (sndSet : Finset α × Finset α → Finset α) = Prod.snd := by rfl

@[simp, grind =] theorem sndSet_apply {α : Type*} (ω : Finset α × Finset α) :
    sndSet ω = ω.2 := by rfl

/-- First set-difference random variable `Z(ω) = ω.1 \ ω.2` on `Finset α × Finset α`. -/
def diffZ {α : Type*} [DecidableEq α] (ω : Finset α × Finset α) : Finset α := ω.1 \ ω.2

/-- Definitional unfolding of `diffZ`. -/
theorem diffZ_def {α : Type*} [DecidableEq α] (ω : Finset α × Finset α) :
    diffZ ω = ω.1 \ ω.2 := by rfl

@[simp, grind =] theorem diffZ_apply {α : Type*} [DecidableEq α] (A B : Finset α) :
    diffZ (A, B) = A \ B := by rfl

/-- Second set-difference random variable `W(ω) = ω.2 \ ω.1` on `Finset α × Finset α`. -/
def diffW {α : Type*} [DecidableEq α] (ω : Finset α × Finset α) : Finset α := ω.2 \ ω.1

/-- Definitional unfolding of `diffW`. -/
theorem diffW_def {α : Type*} [DecidableEq α] (ω : Finset α × Finset α) :
    diffW ω = ω.2 \ ω.1 := by rfl

@[simp, grind =] theorem diffW_apply {α : Type*} [DecidableEq α] (A B : Finset α) :
    diffW (A, B) = B \ A := by rfl

/-- Measurability of `fstSet` on `Finset α × Finset α`. -/
@[fun_prop] theorem measurable_fstSet {α : Type*} :
    Measurable (fstSet : Finset α × Finset α → Finset α) := by
  rw [fstSet_def]; exact measurable_fst

/-- Measurability of `sndSet` on `Finset α × Finset α`. -/
@[fun_prop] theorem measurable_sndSet {α : Type*} :
    Measurable (sndSet : Finset α × Finset α → Finset α) := by
  rw [sndSet_def]; exact measurable_snd

/-- Measurability of `diffZ` on `Finset α × Finset α`. -/
@[fun_prop] theorem measurable_diffZ {α : Type*} [DecidableEq α] :
    Measurable (diffZ : Finset α × Finset α → Finset α) := by
  have heq : (diffZ : Finset α × Finset α → Finset α) = fun ω ↦ ω.1 \ ω.2 :=
    funext diffZ_def
  rw [heq]
  exact measurable_fst.sdiff_finset measurable_snd

/-- Measurability of `diffW` on `Finset α × Finset α`. -/
@[fun_prop] theorem measurable_diffW {α : Type*} [DecidableEq α] :
    Measurable (diffW : Finset α × Finset α → Finset α) := by
  have heq : (diffW : Finset α × Finset α → Finset α) = fun ω ↦ ω.2 \ ω.1 :=
    funext diffW_def
  rw [heq]
  exact measurable_snd.sdiff_finset measurable_fst

private lemma measurable_decide_mem {α : Type*} [DecidableEq α] (i : α) :
    Measurable (fun S : Finset α ↦ decide (i ∈ S)) := by
  have heq : (fun S : Finset α ↦ decide (i ∈ S)) = fun S ↦ if i ∈ S then true else false := by
    ext S; by_cases h : i ∈ S <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_mem_finset i) measurable_const measurable_const

/-- Coordinate indicators of a measurable random subset are measurable. -/
theorem measurable_setCoord {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {X : Ω → Finset α} (hX : Measurable X) (i : α) : Measurable (setCoord X i) := by
  have heq : setCoord X i = (fun S : Finset α ↦ decide (i ∈ S)) ∘ X := by
    ext ω; rw [setCoord_def]; rfl
  rw [heq]
  exact (measurable_decide_mem i).comp hX

/-- Coordinate indicators of an almost-everywhere measurable random subset are almost-everywhere
measurable. -/
theorem aemeasurable_setCoord {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {X : Ω → Finset α} {P : Measure Ω} (hX : AEMeasurable X P) (i : α) :
    AEMeasurable (setCoord X i) P := by
  have heq : setCoord X i = (fun S : Finset α ↦ decide (i ∈ S)) ∘ X := by
    ext ω; rw [setCoord_def]; rfl
  rw [heq]
  exact (measurable_decide_mem i).comp_aemeasurable hX

private lemma indepFun_fst_snd_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : X × Y → X) ⟂ᵢ[μ.prod ν] (Prod.snd : X × Y → Y) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hst : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (X × Y)) = s ×ˢ t := by rfl
  have hs' : (Prod.fst ⁻¹' s : Set (X × Y)) = s ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  have ht' : (Prod.snd ⁻¹' t : Set (X × Y)) = Set.univ ×ˢ t := by ext ⟨x, y⟩; simp
  rw [hst, hs', ht', Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, mul_one, one_mul]

private lemma measureReal_compl_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [Measure.real, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le (prob_le_one (μ := μ)) ENNReal.one_ne_top,
    ENNReal.toReal_one, ← Measure.real]

/-- Under `uniformPairMeasure h𝒜 hℬ`, the coordinate random sets `fstSet` and `sndSet` are
independent. -/
theorem indepFun_fstSet_sndSet {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    fstSet ⟂ᵢ[uniformPairMeasure h𝒜 hℬ] sndSet := by
  rw [uniformPairMeasure_def, fstSet_def, sndSet_def]
  exact indepFun_fst_snd_prod (uniformFamilyPMF h𝒜).toMeasure (uniformFamilyPMF hℬ).toMeasure

/-- Pushforward of `uniformPairMeasure h𝒜 hℬ` along `fstSet` is
`(uniformFamilyPMF h𝒜).toMeasure`. -/
@[simp] theorem map_fstSet_uniformPairMeasure {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    (uniformPairMeasure h𝒜 hℬ).map fstSet = (uniformFamilyPMF h𝒜).toMeasure := by
  rw [uniformPairMeasure_def, fstSet_def, ← Measure.fst, Measure.fst_prod]

/-- Pushforward of `uniformPairMeasure h𝒜 hℬ` along `sndSet` is
`(uniformFamilyPMF hℬ).toMeasure`. -/
@[simp] theorem map_sndSet_uniformPairMeasure {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    (uniformPairMeasure h𝒜 hℬ).map sndSet = (uniformFamilyPMF hℬ).toMeasure := by
  rw [uniformPairMeasure_def, sndSet_def, ← Measure.snd, Measure.snd_prod]

/-- Point mass of `uniformPairMeasure h𝒜 hℬ` at `(A, B)`. -/
theorem uniformPairMeasure_real_singleton {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (A B : Finset α) :
    (uniformPairMeasure h𝒜 hℬ).real {(A, B)} =
      (if A ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0) * (if B ∈ ℬ then (#ℬ : ℝ)⁻¹ else 0) := by
  rw [uniformPairMeasure_def, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    uniformFamilyPMF_toMeasure_real_singleton, uniformFamilyPMF_toMeasure_real_singleton]

/-- Marginal event probability `P(A = S)` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem uniformPairMeasure_real_fstSet_eq {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (A : Finset α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = A} =
      if A ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0 := by
  have happ := congrArg (fun μ : Measure (Finset α) ↦ μ.real {A})
    (map_fstSet_uniformPairMeasure h𝒜 hℬ)
  rw [Measure.real, Measure.map_apply measurable_fstSet (measurableSet_singleton A),
    ← Measure.real] at happ
  exact happ.trans (uniformFamilyPMF_toMeasure_real_singleton h𝒜 A)

/-- Marginal event probability `P(B = S)` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem uniformPairMeasure_real_sndSet_eq {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (B : Finset α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | sndSet ω = B} =
      if B ∈ ℬ then (#ℬ : ℝ)⁻¹ else 0 := by
  have happ := congrArg (fun μ : Measure (Finset α) ↦ μ.real {B})
    (map_sndSet_uniformPairMeasure h𝒜 hℬ)
  rw [Measure.real, Measure.map_apply measurable_sndSet (measurableSet_singleton B),
    ← Measure.real] at happ
  exact happ.trans (uniformFamilyPMF_toMeasure_real_singleton hℬ B)

/-- Coordinate probability `P(i ∈ A) = margProb 𝒜 i` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem uniformPairMeasure_real_mem_fstSet {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | i ∈ fstSet ω} = margProb 𝒜 i := by
  have happ := congrArg (fun μ : Measure (Finset α) ↦ μ.real {A : Finset α | i ∈ A})
    (map_fstSet_uniformPairMeasure h𝒜 hℬ)
  rw [Measure.real, Measure.map_apply measurable_fstSet (measurableSet_mem_finset i),
    ← Measure.real] at happ
  exact happ.trans (by
    rw [uniformFamilyPMF_toMeasure_real_apply h𝒜 (measurableSet_mem_finset i), margProb_def]
    rfl)

/-- Coordinate probability `P(i ∈ B) = margProb ℬ i` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem uniformPairMeasure_real_mem_sndSet {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | i ∈ sndSet ω} = margProb ℬ i := by
  have happ := congrArg (fun μ : Measure (Finset α) ↦ μ.real {B : Finset α | i ∈ B})
    (map_sndSet_uniformPairMeasure h𝒜 hℬ)
  rw [Measure.real, Measure.map_apply measurable_sndSet (measurableSet_mem_finset i),
    ← Measure.real] at happ
  exact happ.trans (by
    rw [uniformFamilyPMF_toMeasure_real_apply hℬ (measurableSet_mem_finset i), margProb_def]
    rfl)

/-- Coordinate probability `P(i ∈ A \ B) = margProb 𝒜 i * (1 - margProb ℬ i)`. -/
theorem uniformPairMeasure_real_mem_diffZ {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | i ∈ diffZ ω} =
      margProb 𝒜 i * (1 - margProb ℬ i) := by
  have hev : ({ω : Finset α × Finset α | i ∈ diffZ ω} : Set (Finset α × Finset α)) =
      ({A : Finset α | i ∈ A} : Set (Finset α)) ×ˢ ({B : Finset α | i ∉ B} : Set (Finset α)) := by
    ext ⟨A, B⟩
    simp [diffZ_def]
  have hcompl : ({B : Finset α | i ∉ B} : Set (Finset α)) = {B : Finset α | i ∈ B}ᶜ := by rfl
  rw [hev, uniformPairMeasure_def, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, hcompl,
    measureReal_compl_prob _ (measurableSet_mem_finset i),
    uniformFamilyPMF_toMeasure_real_apply h𝒜 (measurableSet_mem_finset i),
    uniformFamilyPMF_toMeasure_real_apply hℬ (measurableSet_mem_finset i), margProb_def,
    margProb_def]
  rfl

/-- Coordinate probability `P(i ∈ B \ A) = margProb ℬ i * (1 - margProb 𝒜 i)`. -/
theorem uniformPairMeasure_real_mem_diffW {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | i ∈ diffW ω} =
      margProb ℬ i * (1 - margProb 𝒜 i) := by
  have hev : ({ω : Finset α × Finset α | i ∈ diffW ω} : Set (Finset α × Finset α)) =
      ({A : Finset α | i ∉ A} : Set (Finset α)) ×ˢ ({B : Finset α | i ∈ B} : Set (Finset α)) := by
    ext ⟨A, B⟩
    simp [diffW_def, and_comm]
  have hcompl : ({A : Finset α | i ∉ A} : Set (Finset α)) = {A : Finset α | i ∈ A}ᶜ := by rfl
  rw [hev, uniformPairMeasure_def, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, hcompl,
    measureReal_compl_prob _ (measurableSet_mem_finset i),
    uniformFamilyPMF_toMeasure_real_apply h𝒜 (measurableSet_mem_finset i),
    uniformFamilyPMF_toMeasure_real_apply hℬ (measurableSet_mem_finset i), margProb_def,
    margProb_def]
  change (1 - margProb 𝒜 i) * margProb ℬ i = margProb ℬ i * (1 - margProb 𝒜 i)
  ring

/-- Measurable bijection `Finset α ≃ᵐ (α → Bool)` identifying subsets of a finite ground type `α`
with their Boolean indicator vectors. -/
def finsetBoolMeasurableEquiv {α : Type*} [Fintype α] [DecidableEq α] :
    Finset α ≃ᵐ (α → Bool) where
  toEquiv :=
    { toFun := fun S i ↦ decide (i ∈ S)
      invFun := fun f ↦ Finset.univ.filter fun i ↦ f i = true
      left_inv := fun S ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; cases h : f i <;> simp [h] }
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- Subset entropy on `Finset.univ` equals `shannonEntropyRVTwo X P` for any
almost-everywhere measurable `X : Ω → Finset α`. -/
theorem setEnt_univ_eq_shannonEntropyRVTwo_finset {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] {X : Ω → Finset α} {P : Measure Ω} (hX : AEMeasurable X P) :
    setEnt X P Finset.univ = shannonEntropyRVTwo X P := by
  rw [setEnt_univ_eq_shannonEntropyRVTwo_setCoord (fun i ↦ aemeasurable_setCoord hX i)]
  have hcomp : (fun ω i ↦ setCoord X i ω) = finsetBoolMeasurableEquiv ∘ X := by
    ext ω i
    rw [setCoord_def]
    rfl
  rw [hcomp, shannonEntropyRVTwo_comp_equiv finsetBoolMeasurableEquiv hX]

/-- Base-2 entropy `H_2(A) = logb 2 |𝒜|` of the uniform first-coordinate set `fstSet`. -/
theorem shannonEntropyRVTwo_fstSet {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    shannonEntropyRVTwo fstSet (uniformPairMeasure h𝒜 hℬ) = Real.logb 2 (#𝒜) := by
  have hne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
  rw [shannonEntropyRVTwo_eq_sum measurable_fstSet.aemeasurable]
  simp_rw [uniformPairMeasure_real_fstSet_eq h𝒜 hℬ]
  have hterm : ∀ A : Finset α,
      -(if A ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0) * Real.logb 2 (if A ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0) =
        if A ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ * Real.logb 2 (#𝒜) else 0 := fun A ↦ by
    split_ifs
    · rw [Real.logb_inv]; ring
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Base-2 entropy `H_2(B) = logb 2 |ℬ|` of the uniform second-coordinate set `sndSet`. -/
theorem shannonEntropyRVTwo_sndSet {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    shannonEntropyRVTwo sndSet (uniformPairMeasure h𝒜 hℬ) = Real.logb 2 (#ℬ) := by
  have hne : (#ℬ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℬ.card_ne_zero
  rw [shannonEntropyRVTwo_eq_sum measurable_sndSet.aemeasurable]
  simp_rw [uniformPairMeasure_real_sndSet_eq h𝒜 hℬ]
  have hterm : ∀ B : Finset α,
      -(if B ∈ ℬ then (#ℬ : ℝ)⁻¹ else 0) * Real.logb 2 (if B ∈ ℬ then (#ℬ : ℝ)⁻¹ else 0) =
        if B ∈ ℬ then (#ℬ : ℝ)⁻¹ * Real.logb 2 (#ℬ) else 0 := fun B ↦ by
    split_ifs
    · rw [Real.logb_inv]; ring
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Joint base-2 entropy `H_2(A, B) = logb 2 (|𝒜| |ℬ|)` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem shannonEntropyRVTwo_pair_fstSet_sndSet {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    shannonEntropyRVTwo (fun ω ↦ (fstSet ω, sndSet ω)) (uniformPairMeasure h𝒜 hℬ) =
      Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
  rw [shannonEntropyRVTwo_prod_eq_add_of_indepFun measurable_fstSet.aemeasurable
      measurable_sndSet.aemeasurable (indepFun_fstSet_sndSet h𝒜 hℬ),
    shannonEntropyRVTwo_fstSet h𝒜 hℬ, shannonEntropyRVTwo_sndSet h𝒜 hℬ,
    ← Real.logb_mul (Nat.cast_ne_zero.mpr h𝒜.card_ne_zero)
      (Nat.cast_ne_zero.mpr hℬ.card_ne_zero)]

/-- Full-ground-set subset entropy `setEnt fstSet P Finset.univ = logb 2 |𝒜|`. -/
theorem setEnt_univ_fstSet {α : Type*} [Fintype α] [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    setEnt fstSet (uniformPairMeasure h𝒜 hℬ) Finset.univ = Real.logb 2 (#𝒜) := by
  rw [setEnt_univ_eq_shannonEntropyRVTwo_finset measurable_fstSet.aemeasurable,
    shannonEntropyRVTwo_fstSet h𝒜 hℬ]

/-- Full-ground-set subset entropy `setEnt sndSet P Finset.univ = logb 2 |ℬ|`. -/
theorem setEnt_univ_sndSet {α : Type*} [Fintype α] [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    setEnt sndSet (uniformPairMeasure h𝒜 hℬ) Finset.univ = Real.logb 2 (#ℬ) := by
  rw [setEnt_univ_eq_shannonEntropyRVTwo_finset measurable_sndSet.aemeasurable,
    shannonEntropyRVTwo_sndSet h𝒜 hℬ]

/-- Singleton subset entropy `H_2(A_{i}) = binEntropyTwo (a_i)`. -/
theorem setEnt_singleton_fstSet {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    setEnt fstSet (uniformPairMeasure h𝒜 hℬ) {i} = binEntropyTwo (margProb 𝒜 i) := by
  rw [setEnt_singleton (aemeasurable_setCoord measurable_fstSet.aemeasurable i),
    uniformPairMeasure_real_mem_fstSet h𝒜 hℬ i]

/-- Singleton subset entropy `H_2(B_{i}) = binEntropyTwo (b_i)`. -/
theorem setEnt_singleton_sndSet {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    setEnt sndSet (uniformPairMeasure h𝒜 hℬ) {i} = binEntropyTwo (margProb ℬ i) := by
  rw [setEnt_singleton (aemeasurable_setCoord measurable_sndSet.aemeasurable i),
    uniformPairMeasure_real_mem_sndSet h𝒜 hℬ i]

/-- Singleton subset entropy `H_2(Z_{i}) = binEntropyTwo (a_i (1 - b_i))`. -/
theorem setEnt_singleton_diffZ {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    setEnt diffZ (uniformPairMeasure h𝒜 hℬ) {i} =
      binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) := by
  rw [setEnt_singleton (aemeasurable_setCoord measurable_diffZ.aemeasurable i),
    uniformPairMeasure_real_mem_diffZ h𝒜 hℬ i]

/-- Singleton subset entropy `H_2(W_{i}) = binEntropyTwo (b_i (1 - a_i))`. -/
theorem setEnt_singleton_diffW {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    setEnt diffW (uniformPairMeasure h𝒜 hℬ) {i} =
      binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) := by
  rw [setEnt_singleton (aemeasurable_setCoord measurable_diffW.aemeasurable i),
    uniformPairMeasure_real_mem_diffW h𝒜 hℬ i]

/-- Pushing `uniformPairMeasure h𝒜 hℬ` forward along `Prod.swap` yields
`uniformPairMeasure hℬ h𝒜`. -/
@[simp] theorem uniformPairMeasure_map_swap {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    (uniformPairMeasure h𝒜 hℬ).map Prod.swap = uniformPairMeasure hℬ h𝒜 := by
  rw [uniformPairMeasure_def, uniformPairMeasure_def, Measure.prod_swap]

@[simp] theorem fstSet_comp_swap {α : Type*} :
    (fstSet : Finset α × Finset α → Finset α) ∘ Prod.swap = sndSet := by
  funext ω; rw [Function.comp_apply, fstSet_apply, Prod.fst_swap, sndSet_apply]

@[simp] theorem sndSet_comp_swap {α : Type*} :
    (sndSet : Finset α × Finset α → Finset α) ∘ Prod.swap = fstSet := by
  funext ω; rw [Function.comp_apply, sndSet_apply, Prod.snd_swap, fstSet_apply]

@[simp] theorem diffZ_comp_swap {α : Type*} [DecidableEq α] :
    (diffZ : Finset α × Finset α → Finset α) ∘ Prod.swap = diffW := by
  funext ω; rw [Function.comp_apply, diffZ_def, diffW_def, Prod.fst_swap, Prod.snd_swap]

@[simp] theorem diffW_comp_swap {α : Type*} [DecidableEq α] :
    (diffW : Finset α × Finset α → Finset α) ∘ Prod.swap = diffZ := by
  funext ω; rw [Function.comp_apply, diffW_def, diffZ_def, Prod.fst_swap, Prod.snd_swap]

/-- Swapping `(𝒜, ℬ)` in `shannonEntropyRVTwo` pulls back along `Prod.swap`. -/
theorem shannonEntropyRVTwo_uniformPairMeasure_swap {α E : Type*} [Finite α] [DecidableEq α]
    [Fintype E] [MeasurableSpace E] {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty)
    (hℬ : ℬ.Nonempty) (X : Finset α × Finset α → E) :
    shannonEntropyRVTwo X (uniformPairMeasure hℬ h𝒜) =
      shannonEntropyRVTwo (X ∘ Prod.swap) (uniformPairMeasure h𝒜 hℬ) := by
  let _inst : Fintype α := Fintype.ofFinite α
  rw [← uniformPairMeasure_map_swap h𝒜 hℬ, shannonEntropyRVTwo_def, shannonEntropyRVTwo_def,
    shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    Measure.map_map Measurable.of_discrete measurable_swap]

/-- Swapping `(𝒜, ℬ)` in `condEntropyRVTwo` pulls back along `Prod.swap`. -/
theorem condEntropyRVTwo_uniformPairMeasure_swap {α E F : Type*} [Finite α] [DecidableEq α]
    [Fintype E] [MeasurableSpace E] [Fintype F] [MeasurableSpace F] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (X : Finset α × Finset α → E)
    (Y : Finset α × Finset α → F) :
    condEntropyRVTwo X Y (uniformPairMeasure hℬ h𝒜) =
      condEntropyRVTwo (X ∘ Prod.swap) (Y ∘ Prod.swap) (uniformPairMeasure h𝒜 hℬ) := by
  let _inst : Fintype α := Fintype.ofFinite α
  rw [← uniformPairMeasure_map_swap h𝒜 hℬ, condEntropyRVTwo_def, condEntropyRVTwo_def,
    condEntropyRVReal_def, condEntropyRVReal_def,
    Measure.map_map Measurable.of_discrete measurable_swap]
  rfl

/-- Swapping `(𝒜, ℬ)` in `setEnt` pulls back along `Prod.swap`. -/
theorem setEnt_uniformPairMeasure_swap {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (X : Finset α × Finset α → Finset α) (J : Finset α) :
    setEnt X (uniformPairMeasure hℬ h𝒜) J =
      setEnt (X ∘ Prod.swap) (uniformPairMeasure h𝒜 hℬ) J := by
  rw [setEnt_eq_shannonEntropyRVTwo_setRestrict, setEnt_eq_shannonEntropyRVTwo_setRestrict,
    shannonEntropyRVTwo_uniformPairMeasure_swap h𝒜 hℬ, setRestrict_comp]

/-- Swapping `(𝒜, ℬ)` in `totalCorr` pulls back along `Prod.swap`. -/
theorem totalCorr_uniformPairMeasure_swap {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (X : Finset α × Finset α → Finset α) (J : Finset α) :
    totalCorr X (uniformPairMeasure hℬ h𝒜) J =
      totalCorr (X ∘ Prod.swap) (uniformPairMeasure h𝒜 hℬ) J := by
  let _inst : Fintype α := Fintype.ofFinite α
  rw [totalCorr_def, totalCorr_def, setEnt_uniformPairMeasure_swap h𝒜 hℬ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← uniformPairMeasure_map_swap h𝒜 hℬ, Measure.real,
    Measure.map_apply measurable_swap MeasurableSet.of_discrete, ← Measure.real]
  rfl

/-- Almost every sample `(A, B)` under `uniformPairMeasure h𝒜 hℬ` belongs to `𝒜 × ℬ`. -/
theorem ae_mem_uniformPairMeasure {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    ∀ᵐ ω ∂(uniformPairMeasure h𝒜 hℬ), ω.1 ∈ 𝒜 ∧ ω.2 ∈ ℬ := by
  let _inst : Fintype α := Fintype.ofFinite α
  have h1 : (uniformFamilyPMF h𝒜).toMeasure (𝒜 : Set (Finset α)) = 1 := by
    rw [PMF.toMeasure_apply_finset, uniformFamilyPMF_def]
    simp only [PMF.ofFinset_apply]
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h𝒜.card_ne_zero) (ENNReal.natCast_ne_top _)]
  have h2 : (uniformFamilyPMF hℬ).toMeasure (ℬ : Set (Finset α)) = 1 := by
    rw [PMF.toMeasure_apply_finset, uniformFamilyPMF_def]
    simp only [PMF.ofFinset_apply]
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hℬ.card_ne_zero) (ENNReal.natCast_ne_top _)]
  have hprod : (uniformPairMeasure h𝒜 hℬ)
      ((𝒜 : Set (Finset α)) ×ˢ (ℬ : Set (Finset α))) = 1 := by
    rw [uniformPairMeasure_def, Measure.prod_prod, h1, h2, mul_one]
  rw [ae_iff]
  have hcompl : {ω : Finset α × Finset α | ¬(ω.1 ∈ 𝒜 ∧ ω.2 ∈ ℬ)} =
      ((𝒜 : Set (Finset α)) ×ˢ (ℬ : Set (Finset α)))ᶜ := by rfl
  rw [hcompl, prob_compl_eq_zero_iff MeasurableSet.of_discrete]
  exact hprod

/-- Deterministic recovery map reconstructing `A ∈ 𝒜` from `S = A \ B` when `(𝒜, ℬ)` is a
recovering pair. -/
def recoverLeft {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (S : Finset α) : Finset α :=
  if h : ∃ A ∈ 𝒜, ∃ B ∈ ℬ, A \ B = S then h.choose else (h𝒜.product hℬ).choose.1

/-- Definitional unfolding of `recoverLeft`. -/
theorem recoverLeft_def {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (S : Finset α) :
    recoverLeft h𝒜 hℬ S =
      if h : ∃ A ∈ 𝒜, ∃ B ∈ ℬ, A \ B = S then h.choose else (h𝒜.product hℬ).choose.1 := by rfl

/-- Measurability of `recoverLeft`. -/
@[fun_prop] theorem measurable_recoverLeft {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    Measurable (recoverLeft h𝒜 hℬ) := by
  let _inst : Fintype α := Fintype.ofFinite α
  exact Measurable.of_discrete

/-- For a recovering pair `(𝒜, ℬ)`, `recoverLeft h𝒜 hℬ (A \ B) = A` for all `A ∈ 𝒜` and `B ∈ ℬ`. -/
theorem recoverLeft_sdiff {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hrec : Finset.IsRecoveringPair 𝒜 ℬ)
    {A B : Finset α} (hA : A ∈ 𝒜) (hB : B ∈ ℬ) :
    recoverLeft h𝒜 hℬ (A \ B) = A := by
  rw [recoverLeft_def]
  split_ifs with hex
  · obtain ⟨hA', B', hB', heq⟩ := hex.choose_spec
    exact hrec.1 hA' hA hB' hB heq
  · exact False.elim (hex ⟨A, hA, B, hB, rfl⟩)

/-- Deterministic recovery map reconstructing `B ∈ ℬ` from `S = B \ A` when `(𝒜, ℬ)` is a
recovering pair. -/
def recoverRight {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (S : Finset α) : Finset α :=
  recoverLeft hℬ h𝒜 S

/-- Definitional unfolding of `recoverRight`. -/
theorem recoverRight_def {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (S : Finset α) :
    recoverRight h𝒜 hℬ S = recoverLeft hℬ h𝒜 S := by rfl

/-- Measurability of `recoverRight`. -/
@[fun_prop] theorem measurable_recoverRight {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    Measurable (recoverRight h𝒜 hℬ) := by
  have heq : recoverRight h𝒜 hℬ = recoverLeft hℬ h𝒜 := funext (recoverRight_def h𝒜 hℬ)
  rw [heq]
  exact measurable_recoverLeft hℬ h𝒜

/-- For a recovering pair `(𝒜, ℬ)`, `recoverRight h𝒜 hℬ (B \ A) = B` for all `A ∈ 𝒜` and `B ∈ ℬ`. -/
theorem recoverRight_sdiff {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hrec : Finset.IsRecoveringPair 𝒜 ℬ)
    {A B : Finset α} (hA : A ∈ 𝒜) (hB : B ∈ ℬ) :
    recoverRight h𝒜 hℬ (B \ A) = B :=
  recoverLeft_sdiff hℬ h𝒜 hrec.symm hB hA

/-- Almost-sure recovery of `fstSet` from `diffZ` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem ae_fstSet_eq_recoverLeft_diffZ {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    ∀ᵐ ω ∂(uniformPairMeasure h𝒜 hℬ), fstSet ω = recoverLeft h𝒜 hℬ (diffZ ω) := by
  filter_upwards [ae_mem_uniformPairMeasure h𝒜 hℬ] with ⟨A, B⟩ ⟨hA, hB⟩
  exact (recoverLeft_sdiff h𝒜 hℬ hrec hA hB).symm

/-- Almost-sure recovery of `sndSet` from `diffW` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem ae_sndSet_eq_recoverRight_diffW {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    ∀ᵐ ω ∂(uniformPairMeasure h𝒜 hℬ), sndSet ω = recoverRight h𝒜 hℬ (diffW ω) := by
  filter_upwards [ae_mem_uniformPairMeasure h𝒜 hℬ] with ⟨A, B⟩ ⟨hA, hB⟩
  exact (recoverRight_sdiff h𝒜 hℬ hrec hA hB).symm

/-- For a recovering pair `(𝒜, ℬ)`, `H_2(A | Z) = 0` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem condEntropyRVTwo_fstSet_diffZ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    condEntropyRVTwo fstSet diffZ (uniformPairMeasure h𝒜 hℬ) = 0 :=
  condEntropyRVTwo_eq_zero_of_determined measurable_fstSet.aemeasurable
    measurable_diffZ.aemeasurable (ae_fstSet_eq_recoverLeft_diffZ h𝒜 hℬ hrec)

/-- For a recovering pair `(𝒜, ℬ)`, `H_2(B | W) = 0` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem condEntropyRVTwo_sndSet_diffW_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    condEntropyRVTwo sndSet diffW (uniformPairMeasure h𝒜 hℬ) = 0 :=
  condEntropyRVTwo_eq_zero_of_determined measurable_sndSet.aemeasurable
    measurable_diffW.aemeasurable (ae_sndSet_eq_recoverRight_diffW h𝒜 hℬ hrec)

/-- For a recovering pair `(𝒜, ℬ)`, `H_2(A, Z) = H_2(Z)` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem shannonEntropyRVTwo_fstSet_diffZ {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    shannonEntropyRVTwo (fun ω ↦ (fstSet ω, diffZ ω)) (uniformPairMeasure h𝒜 hℬ) =
      shannonEntropyRVTwo diffZ (uniformPairMeasure h𝒜 hℬ) := by
  rw [shannonEntropyRVTwo_prod_eq_right measurable_fstSet.aemeasurable
      measurable_diffZ.aemeasurable,
    condEntropyRVTwo_fstSet_diffZ_eq_zero h𝒜 hℬ hrec, add_zero]

/-- For a recovering pair `(𝒜, ℬ)`, `H_2(B, W) = H_2(W)` under `uniformPairMeasure h𝒜 hℬ`. -/
theorem shannonEntropyRVTwo_sndSet_diffW {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    shannonEntropyRVTwo (fun ω ↦ (sndSet ω, diffW ω)) (uniformPairMeasure h𝒜 hℬ) =
      shannonEntropyRVTwo diffW (uniformPairMeasure h𝒜 hℬ) := by
  rw [shannonEntropyRVTwo_prod_eq_right measurable_sndSet.aemeasurable
      measurable_diffW.aemeasurable,
    condEntropyRVTwo_sndSet_diffW_eq_zero h𝒜 hℬ hrec, add_zero]

end UniformSetFamily

/-! ### 2. Scalar Potential Functions, Rational Table, and Coefficient Decomposition -/

section ScalarPotentials

/-- Entropy-difference potential `g(x, y) = h_2(x (1 - y)) - (1 - y) h_2(x)`. -/
def gEnt (x y : ℝ) : ℝ :=
  binEntropyTwo (x * (1 - y)) - (1 - y) * binEntropyTwo x

/-- Definitional unfolding of `gEnt`. -/
theorem gEnt_def (x y : ℝ) :
    gEnt x y = binEntropyTwo (x * (1 - y)) - (1 - y) * binEntropyTwo x := by rfl

@[simp, grind =] theorem gEnt_zero_left (y : ℝ) : gEnt 0 y = 0 := by simp [gEnt_def]

@[simp, grind =] theorem gEnt_zero_right (x : ℝ) : gEnt x 0 = 0 := by simp [gEnt_def]

@[simp, grind =] theorem gEnt_one_right (x : ℝ) : gEnt x 1 = 0 := by simp [gEnt_def]

/-- Nonnegativity `0 ≤ gEnt x y` on `[0, 1]²` by concavity of `binEntropyTwo`. -/
theorem gEnt_nonneg {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ gEnt x y := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ha : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hb : 0 ≤ y := hy.1
  have hab : (1 - y) + y = 1 := sub_add_cancel 1 y
  have hconc := concaveOn_binEntropyTwo.2 hx h0 ha hb hab
  simp only [smul_eq_mul, mul_zero, add_zero, binEntropyTwo_zero] at hconc
  rw [mul_comm (1 - y) x] at hconc
  rw [gEnt_def]
  linarith

private lemma probReal_eq_false {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    P.real {ω | Y ω = false} = 1 - P.real {ω | Y ω = true} := by
  have hf : (P.map Y).real {false} = P.real {ω | Y ω = false} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton false),
      ← Measure.real]
    rfl
  have ht : (P.map Y).real {true} = P.real {ω | Y ω = true} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton true),
      ← Measure.real]
    rfl
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  rw [← hf, ← ht, hcompl, measureReal_compl_prob (P.map Y) (measurableSet_singleton true)]

/-- For independent Boolean random variables `X` and `Y`, conditioning `X && !Y` on `Y` gives
`(1 - P(Y = true)) * binEntropyTwo (P(X = true))`. -/
theorem condEntropyRVTwo_bool_sdiff_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : X ⟂ᵢ[P] Y) :
    condEntropyRVTwo (fun ω ↦ X ω && !Y ω) Y P =
      (1 - P.real {ω | Y ω = true}) * binEntropyTwo (P.real {ω | X ω = true}) := by
  rw [condEntropyRVTwo_fun_of_indepFun hX hY hind (fun a b ↦ a && !b) Measurable.of_discrete,
    Fintype.sum_bool]
  simp only [Bool.not_true, Bool.and_false, shannonEntropyRVTwo_const, mul_zero, Bool.not_false,
    Bool.and_true, zero_add]
  rw [probReal_eq_false hY, shannonEntropyRVTwo_bool_eq_binEntropyTwo hX]

/-- For independent Boolean random variables `X` and `Y`, `I_2(X && !Y; Y) = gEnt p_X p_Y`. -/
theorem mutualInfoRVTwo_bool_sdiff_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : X ⟂ᵢ[P] Y) :
    mutualInfoRVTwo (fun ω ↦ X ω && !Y ω) Y P =
      gEnt (P.real {ω | X ω = true}) (P.real {ω | Y ω = true}) := by
  have hZ : AEMeasurable (fun ω ↦ X ω && !Y ω) P :=
    (Measurable.of_discrete : Measurable fun p : Bool × Bool ↦ p.1 && !p.2).comp_aemeasurable
      (hX.prodMk hY)
  have hpre : ({ω : Ω | (X ω && !Y ω) = true} : Set Ω) =
      (X ⁻¹' {true}) ∩ (Y ⁻¹' {false}) := by
    ext ω; cases X ω <;> cases Y ω <;> simp
  have hprobZ : P.real {ω | (X ω && !Y ω) = true} =
      P.real {ω | X ω = true} * (1 - P.real {ω | Y ω = true}) := by
    rw [hpre, Measure.real,
      hind.measure_inter_preimage_eq_mul {true} {false} (measurableSet_singleton true)
        (measurableSet_singleton false),
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    exact congrArg (P.real (X ⁻¹' {true}) * ·) (probReal_eq_false hY)
  rw [mutualInfoRVTwo_eq_sub hZ hY, shannonEntropyRVTwo_bool_eq_binEntropyTwo hZ, hprobZ,
    condEntropyRVTwo_bool_sdiff_of_indepFun hX hY hind, gEnt_def]

/-- Mutual-information identity `I_2(X(1 - Y); Y) = gEnt x y` for independent Bernoulli variables
on `Bool × Bool` with means `x, y ∈ [0, 1]`. -/
theorem mutualInfoRVTwo_bernoulli_sdiff_eq_gEnt {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) :
    mutualInfoRVTwo (fun p : Bool × Bool ↦ p.1 && !p.2) Prod.snd
      ((bernoulliMeasure true false ⟨x, hx⟩).prod (bernoulliMeasure true false ⟨y, hy⟩)) =
        gEnt x y := by
  set μx := bernoulliMeasure true false ⟨x, hx⟩
  set μy := bernoulliMeasure true false ⟨y, hy⟩
  set P := μx.prod μy
  rw [mutualInfoRVTwo_bool_sdiff_of_indepFun (X := Prod.fst) (Y := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable (indepFun_fst_snd_prod μx μy)]
  have hpx : P.real {p : Bool × Bool | p.1 = true} = x := by
    have hev : ({p : Bool × Bool | p.1 = true} : Set (Bool × Bool)) = {true} ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp
    rw [hev, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real,
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨x, hx⟩ (measurableSet_singleton true) rfl
        (by decide)]
  have hpy : P.real {p : Bool × Bool | p.2 = true} = y := by
    have hev : ({p : Bool × Bool | p.2 = true} : Set (Bool × Bool)) = Set.univ ×ˢ {true} := by
      ext ⟨a, b⟩; simp
    rw [hev, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real,
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨y, hy⟩ (measurableSet_singleton true) rfl
        (by decide)]
  rw [hpx, hpy]

/-- Thresholded recovering-pair potential `V̂_λ(x, y)`. -/
def vHat (lam x y : ℝ) : ℝ :=
  (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x)) +
      (lam - x)⁺ * binEntropyTwo y + (lam - y)⁺ * binEntropyTwo x -
      (x - lam)⁺ * gEnt x y - (y - lam)⁺ * gEnt y x) /
    (1 + lam)

/-- Definitional unfolding of `vHat`. -/
theorem vHat_def (lam x y : ℝ) :
    vHat lam x y =
      (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x)) +
          (lam - x)⁺ * binEntropyTwo y + (lam - y)⁺ * binEntropyTwo x -
          (x - lam)⁺ * gEnt x y - (y - lam)⁺ * gEnt y x) /
        (1 + lam) := by rfl

/-- Clearing the denominator `(1 + lam) * vHat lam x y` when `0 ≤ lam`. -/
theorem one_add_mul_vHat {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    (1 + lam) * vHat lam x y =
      binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x)) +
        (lam - x)⁺ * binEntropyTwo y + (lam - y)⁺ * binEntropyTwo x -
        (x - lam)⁺ * gEnt x y - (y - lam)⁺ * gEnt y x := by
  have hne : 1 + lam ≠ 0 := by linarith
  rw [vHat_def, mul_div_cancel₀ _ hne]

/-- Symmetry `vHat lam x y = vHat lam y x`. -/
theorem vHat_symm (lam x y : ℝ) : vHat lam x y = vHat lam y x := by
  rw [vHat_def, vHat_def]
  ring

/-- Two-parameter integrated recovering-pair potential `W_{λ, τ}(x, y)`. -/
def wBound (lam tau x y : ℝ) : ℝ :=
  ((1 + lam) * vHat lam x y +
      (tau - lam) * (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x))) +
      (1 - x) * binEntropyTwo y * (tau - max lam x)⁺ +
      (1 - y) * binEntropyTwo x * (tau - max lam y)⁺) /
    (1 + 2 * tau - lam)

/-- Definitional unfolding of `wBound`. -/
theorem wBound_def (lam tau x y : ℝ) :
    wBound lam tau x y =
      ((1 + lam) * vHat lam x y +
          (tau - lam) * (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x))) +
          (1 - x) * binEntropyTwo y * (tau - max lam x)⁺ +
          (1 - y) * binEntropyTwo x * (tau - max lam y)⁺) /
        (1 + 2 * tau - lam) := by rfl

/-- Clearing the denominator `(1 + 2 * tau - lam) * wBound lam tau x y` when `0 ≤ lam ≤ tau`. -/
theorem one_add_two_mul_sub_mul_wBound {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : lam ≤ tau)
    (x y : ℝ) :
    (1 + 2 * tau - lam) * wBound lam tau x y =
      (1 + lam) * vHat lam x y +
        (tau - lam) * (binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x))) +
        (1 - x) * binEntropyTwo y * (tau - max lam x)⁺ +
        (1 - y) * binEntropyTwo x * (tau - max lam y)⁺ := by
  have hne : 1 + 2 * tau - lam ≠ 0 := by linarith
  rw [wBound_def, mul_div_cancel₀ _ hne]

/-- Diagonal specialization `wBound lam lam x y = vHat lam x y` when `0 ≤ lam`. -/
theorem wBound_self {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    wBound lam lam x y = vHat lam x y := by
  have hne : 1 + lam ≠ 0 := by linarith
  have hx : (lam - max lam x)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr (le_max_left lam x))
  have hy : (lam - max lam y)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr (le_max_left lam y))
  rw [wBound_def, hx, hy, sub_self, zero_mul, mul_zero, mul_zero, add_zero, add_zero, add_zero,
    show 1 + 2 * lam - lam = 1 + lam by ring, mul_div_cancel_left₀ _ hne]

/-- Symmetry `wBound lam tau x y = wBound lam tau y x`. -/
theorem wBound_symm (lam tau x y : ℝ) : wBound lam tau x y = wBound lam tau y x := by
  rw [wBound_def, wBound_def, vHat_symm lam x y]
  ring

/-- Fang–Huang base-2 exponent `L = logb 2 (9 / 4)`. -/
def fhLog : ℝ := Real.logb 2 (9 / 4)

/-- Definitional unfolding of `fhLog`. -/
theorem fhLog_def : fhLog = Real.logb 2 (9 / 4) := by rfl

/-- Strict positivity `0 < fhLog`. -/
theorem fhLog_pos : 0 < fhLog := by
  rw [fhLog_def, ← Real.logb_one (b := 2)]
  exact (Real.logb_lt_logb_iff one_lt_two zero_lt_one (by norm_num)).mpr (by norm_num)

/-- Direct cancellative-pair potential `F(x, y) = x(1 - y)h_2(x) + y(1 - x)h_2(y) +
h_2(x(1 - y)) + h_2(y(1 - x))`. -/
def fDirect (x y : ℝ) : ℝ :=
  x * (1 - y) * binEntropyTwo x + y * (1 - x) * binEntropyTwo y +
    binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x))

/-- Definitional unfolding of `fDirect`. -/
theorem fDirect_def (x y : ℝ) :
    fDirect x y =
      x * (1 - y) * binEntropyTwo x + y * (1 - x) * binEntropyTwo y +
        binEntropyTwo (x * (1 - y)) + binEntropyTwo (y * (1 - x)) := by rfl

/-- Symmetry `fDirect x y = fDirect y x`. -/
theorem fDirect_symm (x y : ℝ) : fDirect x y = fDirect y x := by
  rw [fDirect_def, fDirect_def]
  ring

/-- Costa's upper-bound base `μ = 223949 / 100000 = 2.23949`. -/
def muConst : ℝ := 223949 / 100000

/-- Definitional unfolding of `muConst`. -/
theorem muConst_def : muConst = 223949 / 100000 := by rfl

/-- `1 < muConst`. -/
theorem one_lt_muConst : 1 < muConst := by
  rw [muConst_def]
  norm_num

/-- Obstruction lower-bound base `μ_- = 11197 / 5000 = 2.2394`. -/
def muMinus : ℝ := 11197 / 5000

/-- Definitional unfolding of `muMinus`. -/
theorem muMinus_def : muMinus = 11197 / 5000 := by rfl

/-- `1 < muMinus`. -/
theorem one_lt_muMinus : 1 < muMinus := by
  rw [muMinus_def]
  norm_num

/-- Normalized cancellative-pair potential `Q(x, y) = (F(x, y) + (2 - x - y) L) / 3`. -/
def qBound (x y : ℝ) : ℝ :=
  (fDirect x y + (2 - x - y) * fhLog) / 3

/-- Definitional unfolding of `qBound`. -/
theorem qBound_def (x y : ℝ) :
    qBound x y = (fDirect x y + (2 - x - y) * fhLog) / 3 := by rfl

/-- Symmetry `qBound x y = qBound y x`. -/
theorem qBound_symm (x y : ℝ) : qBound x y = qBound y x := by
  rw [qBound_def, qBound_def, fDirect_symm x y]
  ring

/-- Coordinate-marginal domain `𝓜_ρ = {(x, y) ∈ [0, 1]² : max(x, 1 - x) max(y, 1 - y) ≤ ρ⁻¹}`. -/
def marginalDomain (rho : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ max p.1 (1 - p.1) * max p.2 (1 - p.2) ≤ rho⁻¹}

/-- Definitional unfolding of `marginalDomain`. -/
theorem marginalDomain_def (rho : ℝ) :
    marginalDomain rho =
      {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        max p.1 (1 - p.1) * max p.2 (1 - p.2) ≤ rho⁻¹} := by rfl

@[simp, grind =] theorem mem_marginalDomain {rho : ℝ} {p : ℝ × ℝ} :
    p ∈ marginalDomain rho ↔
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        max p.1 (1 - p.1) * max p.2 (1 - p.2) ≤ rho⁻¹ := by
  rw [marginalDomain_def]; exact Iff.rfl

/-- Coordinate swap preserves membership in `marginalDomain rho`. -/
theorem swap_mem_marginalDomain {rho : ℝ} {p : ℝ × ℝ} (hp : p ∈ marginalDomain rho) :
    p.swap ∈ marginalDomain rho := by
  rw [mem_marginalDomain] at hp ⊢
  rcases hp with ⟨hx, hy, hprod⟩
  exact ⟨hy, hx, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hprod⟩

/-- Weight `ω_0 = 62269 / 100000` on `qBound` in Costa's convex combination. -/
def costaWeight0 : ℝ := 62269 / 100000

/-- Definitional unfolding of `costaWeight0`. -/
theorem costaWeight0_def : costaWeight0 = 62269 / 100000 := by rfl

/-- Five threshold parameters `λ_1, ..., λ_5` in Costa's convex combination. -/
def costaLambda : Fin 5 → ℝ :=
  ![26789 / 100000, 26789 / 100000, 27593 / 100000, 7 / 25, 26587 / 100000]

/-- Definitional unfolding of `costaLambda`. -/
theorem costaLambda_def :
    costaLambda = ![26789 / 100000, 26789 / 100000, 27593 / 100000, 7 / 25, 26587 / 100000] := by
  rfl

/-- Five upper integration parameters `τ_1, ..., τ_5` in Costa's convex combination. -/
def costaTau : Fin 5 → ℝ :=
  ![33329 / 100000, 34121 / 100000, 38331 / 100000, 35649 / 100000, 7457 / 20000]

/-- Definitional unfolding of `costaTau`. -/
theorem costaTau_def :
    costaTau = ![33329 / 100000, 34121 / 100000, 38331 / 100000, 35649 / 100000, 7457 / 20000] :=
  by rfl

/-- Five weights `ω_1, ..., ω_5` on `wBound` in Costa's convex combination. -/
def costaWeight : Fin 5 → ℝ :=
  ![31 / 4000, 269 / 4000, 2011 / 20000, 6931 / 50000, 3157 / 50000]

/-- Definitional unfolding of `costaWeight`. -/
theorem costaWeight_def :
    costaWeight = ![31 / 4000, 269 / 4000, 2011 / 20000, 6931 / 50000, 3157 / 50000] := by rfl

/-- Positivity `0 < costaWeight0`. -/
theorem costaWeight0_pos : 0 < costaWeight0 := by
  rw [costaWeight0_def]
  norm_num

/-- Positivity `0 < costaWeight j` for every `j : Fin 5`. -/
theorem costaWeight_pos (j : Fin 5) : 0 < costaWeight j := by
  fin_cases j <;> norm_num [costaWeight_def]

/-- Normalization `costaWeight0 + ∑ j : Fin 5, costaWeight j = 1`. -/
theorem costaWeight0_add_sum_costaWeight :
    costaWeight0 + ∑ j : Fin 5, costaWeight j = 1 := by
  rw [Fin.sum_univ_five]
  norm_num [costaWeight0_def, costaWeight_def]

/-- Nonnegativity `0 ≤ costaLambda j` for every `j : Fin 5`. -/
theorem costaLambda_nonneg (j : Fin 5) : 0 ≤ costaLambda j := by
  fin_cases j <;> norm_num [costaLambda_def]

/-- Parameter ordering `costaLambda j ≤ costaTau j` for every `j : Fin 5`. -/
theorem costaLambda_le_costaTau (j : Fin 5) : costaLambda j ≤ costaTau j := by
  fin_cases j <;> norm_num [costaLambda_def, costaTau_def]

/-- Upper bound `costaTau j ≤ 1` for every `j : Fin 5`. -/
theorem costaTau_le_one (j : Fin 5) : costaTau j ≤ 1 := by
  fin_cases j <;> norm_num [costaTau_def]

/-- Combined convex-combination potential
`G(x, y) = ω_0 Q(x, y) + ∑ j, ω_j W_{λ_j, τ_j}(x, y)`. -/
def gCombined (x y : ℝ) : ℝ :=
  costaWeight0 * qBound x y +
    ∑ j : Fin 5, costaWeight j * wBound (costaLambda j) (costaTau j) x y

/-- Definitional unfolding of `gCombined`. -/
theorem gCombined_def (x y : ℝ) :
    gCombined x y =
      costaWeight0 * qBound x y +
        ∑ j : Fin 5, costaWeight j * wBound (costaLambda j) (costaTau j) x y := by rfl

/-- Symmetry `gCombined x y = gCombined y x`. -/
theorem gCombined_symm (x y : ℝ) : gCombined x y = gCombined y x := by
  rw [gCombined_def, gCombined_def, qBound_symm x y]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [wBound_symm]

/-- Coefficient `C_x(x, y)` of `binEntropyTwo x` in the binary-entropy expansion of
`gCombined x y`. -/
def coeffX (x y : ℝ) : ℝ :=
  costaWeight0 * (x * (1 - y)) / 3 +
    ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
      ((costaLambda j - y)⁺ + (x - costaLambda j)⁺ * (1 - y) +
        (1 - y) * (costaTau j - max (costaLambda j) y)⁺)

/-- Definitional unfolding of `coeffX`. -/
theorem coeffX_def (x y : ℝ) :
    coeffX x y =
      costaWeight0 * (x * (1 - y)) / 3 +
        ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
          ((costaLambda j - y)⁺ + (x - costaLambda j)⁺ * (1 - y) +
            (1 - y) * (costaTau j - max (costaLambda j) y)⁺) := by rfl

/-- Coefficient `C_y(x, y)` of `binEntropyTwo y` in the binary-entropy expansion of
`gCombined x y`. -/
def coeffY (x y : ℝ) : ℝ :=
  costaWeight0 * (y * (1 - x)) / 3 +
    ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
      ((costaLambda j - x)⁺ + (y - costaLambda j)⁺ * (1 - x) +
        (1 - x) * (costaTau j - max (costaLambda j) x)⁺)

/-- Definitional unfolding of `coeffY`. -/
theorem coeffY_def (x y : ℝ) :
    coeffY x y =
      costaWeight0 * (y * (1 - x)) / 3 +
        ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
          ((costaLambda j - x)⁺ + (y - costaLambda j)⁺ * (1 - x) +
            (1 - x) * (costaTau j - max (costaLambda j) x)⁺) := by rfl

/-- Coefficient `C_p(x, y)` of `binEntropyTwo (x * (1 - y))` in the binary-entropy expansion of
`gCombined x y`. -/
def coeffP : ℝ → ℝ → ℝ := fun x _ ↦
  costaWeight0 / 3 +
    ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
      (1 - (x - costaLambda j)⁺ + (costaTau j - costaLambda j))

/-- Definitional unfolding of `coeffP`. -/
theorem coeffP_def (x y : ℝ) :
    coeffP x y =
      costaWeight0 / 3 +
        ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
          (1 - (x - costaLambda j)⁺ + (costaTau j - costaLambda j)) := by rfl

/-- Coefficient `C_q(x, y)` of `binEntropyTwo (y * (1 - x))` in the binary-entropy expansion of
`gCombined x y`. -/
def coeffQ : ℝ → ℝ → ℝ := fun _ y ↦
  costaWeight0 / 3 +
    ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
      (1 - (y - costaLambda j)⁺ + (costaTau j - costaLambda j))

/-- Definitional unfolding of `coeffQ`. -/
theorem coeffQ_def (x y : ℝ) :
    coeffQ x y =
      costaWeight0 / 3 +
        ∑ j : Fin 5, (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
          (1 - (y - costaLambda j)⁺ + (costaTau j - costaLambda j)) := by rfl

/-- Symmetry `coeffY x y = coeffX y x`. -/
theorem coeffY_eq_coeffX_swap (x y : ℝ) : coeffY x y = coeffX y x := by rfl

/-- Symmetry `coeffQ x y = coeffP y x`. -/
theorem coeffQ_eq_coeffP_swap (x y : ℝ) : coeffQ x y = coeffP y x := by rfl

/-- Exact decomposition of `gCombined x y` as a linear combination of `binEntropyTwo x`,
`binEntropyTwo y`, `binEntropyTwo (x * (1 - y))`, `binEntropyTwo (y * (1 - x))`, and
`(2 - x - y) * fhLog`. -/
theorem gCombined_eq_coeff (x y : ℝ) :
    gCombined x y =
      coeffX x y * binEntropyTwo x + coeffY x y * binEntropyTwo y +
        coeffP x y * binEntropyTwo (x * (1 - y)) +
        coeffQ x y * binEntropyTwo (y * (1 - x)) +
        (costaWeight0 / 3) * (2 - x - y) * fhLog := by
  have hterm : ∀ j : Fin 5,
      costaWeight j * wBound (costaLambda j) (costaTau j) x y =
        (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
            ((costaLambda j - y)⁺ + (x - costaLambda j)⁺ * (1 - y) +
              (1 - y) * (costaTau j - max (costaLambda j) y)⁺) * binEntropyTwo x +
          (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
            ((costaLambda j - x)⁺ + (y - costaLambda j)⁺ * (1 - x) +
              (1 - x) * (costaTau j - max (costaLambda j) x)⁺) * binEntropyTwo y +
          (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
            (1 - (x - costaLambda j)⁺ + (costaTau j - costaLambda j)) *
            binEntropyTwo (x * (1 - y)) +
          (costaWeight j / (1 + 2 * costaTau j - costaLambda j)) *
            (1 - (y - costaLambda j)⁺ + (costaTau j - costaLambda j)) *
            binEntropyTwo (y * (1 - x)) := fun j ↦ by
    rw [wBound_def, one_add_mul_vHat (costaLambda_nonneg j), gEnt_def, gEnt_def]
    ring
  rw [gCombined_def, qBound_def, fDirect_def, coeffX_def, coeffY_def, coeffP_def, coeffQ_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

private lemma costaDenom_pos (j : Fin 5) : 0 < 1 + 2 * costaTau j - costaLambda j := by
  linarith [costaLambda_nonneg j, costaLambda_le_costaTau j]

/-- Nonnegativity `0 ≤ coeffX x y` for `(x, y) ∈ [0, 1]²`. -/
theorem coeffX_nonneg {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ coeffX x y := by
  have hx0 : 0 ≤ x := hx.1
  have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hw0 : 0 ≤ costaWeight0 := costaWeight0_pos.le
  rw [coeffX_def]
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  have hwj : 0 ≤ costaWeight j := (costaWeight_pos j).le
  have hdj : 0 < 1 + 2 * costaTau j - costaLambda j := costaDenom_pos j
  exact mul_nonneg (div_nonneg hwj hdj.le)
    (add_nonneg (add_nonneg (posPart_nonneg _) (mul_nonneg (posPart_nonneg _) hy1))
      (mul_nonneg hy1 (posPart_nonneg _)))

/-- Nonnegativity `0 ≤ coeffY x y` for `(x, y) ∈ [0, 1]²`. -/
theorem coeffY_nonneg {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ coeffY x y := by
  rw [coeffY_eq_coeffX_swap]
  exact coeffX_nonneg hy hx

/-- Nonnegativity `0 ≤ coeffP x y` for `x ∈ [0, 1]`. -/
theorem coeffP_nonneg {x y : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ coeffP x y := by
  have hw0 : 0 ≤ costaWeight0 := costaWeight0_pos.le
  rw [coeffP_def]
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  have hwj : 0 ≤ costaWeight j := (costaWeight_pos j).le
  have hdj : 0 < 1 + 2 * costaTau j - costaLambda j := costaDenom_pos j
  have hpos_le : (x - costaLambda j)⁺ ≤ 1 := by
    rw [posPart_def]
    exact sup_le (by linarith [hx.2, costaLambda_nonneg j]) zero_le_one
  have hdel : 0 ≤ costaTau j - costaLambda j := sub_nonneg.mpr (costaLambda_le_costaTau j)
  exact mul_nonneg (div_nonneg hwj hdj.le) (by linarith)

/-- Nonnegativity `0 ≤ coeffQ x y` for `y ∈ [0, 1]`. -/
theorem coeffQ_nonneg {x y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ coeffQ x y := by
  rw [coeffQ_eq_coeffP_swap]
  exact coeffP_nonneg hy

end ScalarPotentials

end Papers.arxiv_2610_03851

end
