module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Papers.arxiv_2610_16233.CondMutualInfo
public import Papers.arxiv_2610_16233.WeightedJS

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Preliminaries: Supersample Selectors, Selector CMI, and Exact Weighted-JS Equivalences

This module re-exports `WeightedJS` and `CondMutualInfo` and formalizes the without-replacement
supersample selector protocol, selector conditional mutual information, evaluated-supersample CMI,
the exact equivalence between evaluated selector CMI and weighted Jensen–Shannon divergence between
selected and unselected conditional laws, the membership-inference binary entropy equivalence, and
the supersample sequence specialization of the sparse KL limit for *Learning Rules, Memorizing
Facts: An Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2610_16233.Selector`, `Papers.arxiv_2610_16233.uniformSelectorMeasure`,
  `Papers.arxiv_2610_16233.selectSubtuple`, `Papers.arxiv_2610_16233.selectorDensity`,
  `Papers.arxiv_2610_16233.membershipIndicator`:
  exact `n`-of-`m` without-replacement subset selectors, uniform selector probability measure,
  order-preserving subtuple extraction $z_U$, inclusion density $\rho = n / m$, and coordinate
  membership indicator $I_k = \mathbf{1}\{k \in U\}$.
* `Papers.arxiv_2610_16233.evalVector`, `Papers.arxiv_2610_16233.supersampleMeasure`:
  coordinatewise evaluation vector $f(\tilde{Z})$ and canonical joint supersample-selector-algorithm
  probability measure $P_{\tilde{Z}, U, W}$ built from i.i.d. supersample draws $\mu^{\otimes m}$,
  independent uniform selector $U$, and Markov learning channel $\kappa(z_U, \cdot)$.
* `Papers.arxiv_2610_16233.selectorCMI`, `Papers.arxiv_2610_16233.selectorCMIReal`,
  `Papers.arxiv_2610_16233.evaluatedSelectorCMI`,
  `Papers.arxiv_2610_16233.evaluatedSelectorCMIReal`,
  `Papers.arxiv_2610_16233.evaluatedSelectorCMI_le_selectorCMI`:
  selector conditional mutual information $I(W; U \mid \tilde{Z})$ and evaluated-supersample CMI
  $I(W; I_k \mid f(\tilde{Z}))$ with context-aware data-processing dominance.
* `Papers.arxiv_2610_16233.selectedLaw`, `Papers.arxiv_2610_16233.unselectedLaw`,
  `Papers.arxiv_2610_16233.evaluatedSelectorCMI_eq_lintegral_weightedJSDiv`,
  `Papers.arxiv_2610_16233.evaluatedSelectorCMIReal_eq_integral_weightedJSDivReal`,
  `Papers.arxiv_2610_16233.mutualInfoRV_membership_eq_weightedJSDiv`,
  `Papers.arxiv_2610_16233.mutualInfoRV_membership_toReal_eq_binEntropy_sub`:
  selected and unselected laws $P_k^+, P_k^-$, exact equivalence of evaluated selector CMI with
  expected weighted Jensen–Shannon divergence, and exact membership-inference mutual information
  identity.
* `Papers.arxiv_2610_16233.tendsto_weightedJSDiv_div_selectorDensity`,
  `Papers.arxiv_2610_16233.tendsto_weightedJSDivReal_div_selectorDensity`,
  `Papers.arxiv_2610_16233.tendsto_klDiv_binaryMixtureMeasure_div_selectorDensity`,
  `Papers.arxiv_2610_16233.tendsto_mutualInfoRV_div_selectorDensity`,
  `Papers.arxiv_2610_16233.tendsto_mutualInfoRV_toReal_div_selectorDensity`:
  sparse-density sequence limits ($\rho_t = n_t / N_t \to 0$) of weighted Jensen–Shannon
  divergence, mixture KL divergence, and normalized membership mutual information
  $\frac{I(U_t; T_t)}{\rho_t} = \frac{J_{\rho_t}(P, Q)}{\rho_t} \to D_{\mathrm{KL}}(P \Vert Q)$
  (Lemma 3.1).

## Source correspondence

* `Preliminaries.tex` (Section 2): supersample $\tilde{Z}$, uniform
  selector $U \sim \mathrm{Unif}(\mathcal{U}_{m, n})$, subtuple $S = \tilde{Z}_U$, and selector CMI
  $I(W; U \mid \tilde{Z})$.
* `Preliminaries.tex`, `CMI_framework.tex`, and `Appendix.tex` (Lines 109–125,
  294–352): exact CMI–weighted-JS equivalence, membership-inference binary entropy identity, and
  sparse-density mutual-information and weighted-JS KL limits.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Without-replacement selectors, subtuple extraction, and inclusion probabilities -/

section Selectors

/-- The finite type $\mathcal{U}_{m, n}$ of without-replacement subsets of `Fin m` of exact
cardinality `n`. -/
@[nolint defsWithUnderscore]
abbrev Selector (m n : ℕ) : Type :=
  {s : Finset (Fin m) // s ∈ (Finset.univ : Finset (Fin m)).powersetCard n}

/-- Every `u : Selector m n` has underlying `Finset` cardinality `n`. -/
theorem Selector.card_val {m n : ℕ} (u : Selector m n) : (u : Finset (Fin m)).card = n :=
  (Finset.mem_powersetCard.mp u.2).2

scoped[Papers.arxiv_2610_16233] attribute [simp, grind =] Selector.card_val

/-- When `n ≤ m`, `Selector m n` is nonempty. -/
theorem Selector.nonempty_of_le {m n : ℕ} (hnm : n ≤ m) : Nonempty (Selector m n) := by
  obtain ⟨s, hs⟩ := Finset.powersetCard_nonempty.mpr (by simpa using hnm :
    n ≤ (Finset.univ : Finset (Fin m)).card)
  exact ⟨⟨s, hs⟩⟩

/-- Cardinality of `Selector m n` equals `Nat.choose m n`. -/
theorem Selector.card (m n : ℕ) : Fintype.card (Selector m n) = Nat.choose m n := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `Selector m n` is a standard Borel space (being a finite type with measurable singletons). -/
scoped instance Selector.instStandardBorelSpace (m n : ℕ) :
    StandardBorelSpace (Selector m n) := by
  have : DiscreteMeasurableSpace (Selector m n) := inferInstance
  infer_instance

/-- Uniform probability measure on `Selector m n`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformSelectorMeasure (m n : ℕ) : Measure (Selector m n) :=
  uniformOn (Set.univ : Set (Selector m n))

/-- Definitional unfolding of `uniformSelectorMeasure`. -/
theorem uniformSelectorMeasure_def (m n : ℕ) :
    uniformSelectorMeasure m n = uniformOn (Set.univ : Set (Selector m n)) := by rfl

/-- When `n ≤ m`, `uniformSelectorMeasure m n` is a probability measure. -/
theorem isProbabilityMeasure_uniformSelectorMeasure {m n : ℕ} (hnm : n ≤ m) :
    IsProbabilityMeasure (uniformSelectorMeasure m n) := by
  have : Nonempty (Selector m n) := Selector.nonempty_of_le hnm
  rw [uniformSelectorMeasure_def]
  exact instIsProbabilityMeasure_uniformOn_univ

/-- Mass of each singleton `{u}` under `uniformSelectorMeasure m n` when `n ≤ m`. -/
theorem uniformSelectorMeasure_singleton {m n : ℕ} (u : Selector m n) :
    uniformSelectorMeasure m n {u} = (Nat.choose m n : ℝ≥0∞)⁻¹ := by
  rw [uniformSelectorMeasure_def, uniformOn_univ, Measure.count_singleton, Selector.card, one_div]

/-- Pushforward of `uniformSelectorMeasure m n` under `Subtype.val : Selector m n → Finset (Fin m)`
equals `ProbabilityTheory.uniformSubsetMeasure (Fin m) n`. -/
theorem map_val_uniformSelectorMeasure {m n : ℕ} (hnm : n ≤ m) :
    (uniformSelectorMeasure m n).map Subtype.val = uniformSubsetMeasure (Fin m) n := by
  have : IsProbabilityMeasure (uniformSelectorMeasure m n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnm
  have : IsProbabilityMeasure (uniformSubsetMeasure (Fin m) n) :=
    isProbabilityMeasure_uniformSubsetMeasure (by simpa using hnm)
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton t),
    uniformSubsetMeasure_def,
    show ({t} : Set (Finset (Fin m))) = (({t} : Finset (Finset (Fin m))) : Set (Finset (Fin m)))
      by simp,
    uniformOn_apply_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.coe_singleton]
  by_cases ht : t ∈ (Finset.univ : Finset (Fin m)).powersetCard n
  · have hpre : (Subtype.val ⁻¹' ({t} : Set (Finset (Fin m))) : Set (Selector m n)) =
        {⟨t, ht⟩} := by ext ⟨s', hs'⟩; simp
    have hinter : (Finset.univ : Finset (Fin m)).powersetCard n ∩ {t} = {t} :=
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr ht)
    rw [hpre, hinter, Finset.card_singleton, Nat.cast_one, one_div,
      uniformSelectorMeasure_singleton]
  · have hpre : (Subtype.val ⁻¹' ({t} : Set (Finset (Fin m))) : Set (Selector m n)) = ∅ := by
      ext ⟨s', hs'⟩; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl; exact ht hs'
    have hinter : (Finset.univ : Finset (Fin m)).powersetCard n ∩ {t} = ∅ := by
      ext s'; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨h1, rfl⟩; exact ht h1
    rw [hpre, hinter, measure_empty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Order-preserving subtuple extraction $z_U : \mathrm{Fin}\,n \to \mathcal{Z}$ enumerating the
coordinates of $z : \mathrm{Fin}\,m \to \mathcal{Z}$ in increasing order of `u : Selector m n`. -/
@[nolint defsWithUnderscore]
def selectSubtuple {Z : Type*} {m n : ℕ} (z : Fin m → Z) (u : Selector m n) : Fin n → Z :=
  fun i ↦ z ((u : Finset (Fin m)).orderEmbOfFin u.card_val i)

/-- Definitional unfolding of `selectSubtuple`. -/
theorem selectSubtuple_def {Z : Type*} {m n : ℕ} (z : Fin m → Z) (u : Selector m n) :
    selectSubtuple z u = fun i ↦ z ((u : Finset (Fin m)).orderEmbOfFin u.card_val i) := by rfl

/-- Joint measurability of `(z, u) ↦ selectSubtuple z u`. -/
@[fun_prop]
theorem measurable_selectSubtuple {Z : Type*} [MeasurableSpace Z] {m n : ℕ} :
    Measurable (fun p : (Fin m → Z) × Selector m n ↦ selectSubtuple p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i s hs
  have hpre : (fun p : (Fin m → Z) × Selector m n ↦ selectSubtuple p.1 p.2 i) ⁻¹' s =
      ⋃ u : Selector m n,
        ((fun z : Fin m → Z ↦ selectSubtuple z u i) ⁻¹' s) ×ˢ ({u} : Set (Selector m n)) := by
    ext ⟨z, u⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun u ↦
    ((measurable_pi_apply _ hs).prod (measurableSet_singleton u))

/-- Naturalizing `selectSubtuple` along a post-composition `f : Z → Y`:
`f ∘ selectSubtuple z u = selectSubtuple (f ∘ z) u`. -/
theorem comp_selectSubtuple {Z Y : Type*} {m n : ℕ} (f : Z → Y) (z : Fin m → Z)
    (u : Selector m n) :
    f ∘ selectSubtuple z u = selectSubtuple (f ∘ z) u := by rfl

/-- Selector inclusion density $\rho = n / m \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def selectorDensity (m n : ℕ) : ℝ := (n : ℝ) / (m : ℝ)

/-- Definitional unfolding of `selectorDensity`. -/
theorem selectorDensity_def (m n : ℕ) : selectorDensity m n = (n : ℝ) / (m : ℝ) := by rfl

/-- When `n ≤ m`, `selectorDensity m n ∈ Set.Icc 0 1`. -/
theorem selectorDensity_mem_Icc {m n : ℕ} (hnm : n ≤ m) :
    selectorDensity m n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [selectorDensity_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hnm)⟩

/-- When `1 ≤ n` and `n < m`, `selectorDensity m n ∈ Set.Ioo 0 1`. -/
theorem selectorDensity_mem_Ioo {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    selectorDensity m n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [selectorDensity_def]
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos hn_pos hm, (div_lt_one hm).mpr (Nat.cast_lt.mpr hnm)⟩

/-- Coordinate membership indicator $I_k(U) = \mathrm{decide}(k \in U) \in \mathrm{Bool}$. -/
@[nolint defsWithUnderscore]
def membershipIndicator {m n : ℕ} (k : Fin m) (u : Selector m n) : Bool :=
  decide (k ∈ (u : Finset (Fin m)))

/-- Definitional unfolding of `membershipIndicator`. -/
theorem membershipIndicator_def {m n : ℕ} (k : Fin m) (u : Selector m n) :
    membershipIndicator k u = decide (k ∈ (u : Finset (Fin m))) := by rfl

/-- Measurability of `membershipIndicator k`. -/
@[fun_prop]
theorem measurable_membershipIndicator {m n : ℕ} (k : Fin m) :
    Measurable (membershipIndicator (n := n) k) := by
  have : DiscreteMeasurableSpace (Selector m n) := inferInstance
  exact measurable_of_countable _

/-- Under `uniformSelectorMeasure m n` (`1 ≤ n ≤ m`), the event `{u | k ∈ u.1}` has real probability
`selectorDensity m n = n / m`. -/
theorem uniformSelectorMeasure_real_mem {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (k : Fin m) :
    (uniformSelectorMeasure m n).real {u : Selector m n | k ∈ (u : Finset (Fin m))} =
      selectorDensity m n := by
  have hpre : {u : Selector m n | k ∈ (u : Finset (Fin m))} =
      Subtype.val ⁻¹' {s : Finset (Fin m) | k ∈ s} := rfl
  have hinc := inclusionProb_uniformSubsetMeasure (U := Fin m) hn (by simpa using hnm) k
  rw [inclusionProb_def, Fintype.card_fin] at hinc
  dsimp only [id_eq] at hinc
  rw [hpre, ← map_measureReal_apply measurable_subtype_coe (measurableSet_mem_finset k),
    map_val_uniformSelectorMeasure hnm, hinc, selectorDensity_def]

/-- Under `uniformSelectorMeasure m n` (`n ≤ m`), `membershipIndicator k` has Bernoulli law
`bernoulliProb (selectorDensity m n)`. -/
theorem map_membershipIndicator_uniformSelectorMeasure {m n : ℕ} (hnm : n ≤ m) (k : Fin m) :
    (uniformSelectorMeasure m n).map (membershipIndicator k) =
      bernoulliProb (selectorDensity m n) := by
  have : IsProbabilityMeasure (uniformSelectorMeasure m n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnm
  have : IsProbabilityMeasure ((uniformSelectorMeasure m n).map (membershipIndicator k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_membershipIndicator k).aemeasurable).mpr inferInstance
  rw [measure_bool_eq_bernoulliProb ((uniformSelectorMeasure m n).map (membershipIndicator k)),
    map_measureReal_apply (measurable_membershipIndicator k) (measurableSet_singleton true)]
  congr 1
  have hpre : membershipIndicator (n := n) k ⁻¹' ({true} : Set Bool) =
      {u : Selector m n | k ∈ (u : Finset (Fin m))} := by
    ext u; simp [membershipIndicator_def]
  rw [hpre]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {u : Selector m 0 | k ∈ (u : Finset (Fin m))} = ∅ := by
      ext u; simp [Finset.card_eq_zero.mp u.card_val]
    rw [hemp, measureReal_empty, selectorDensity_def, Nat.cast_zero, zero_div]
  · exact uniformSelectorMeasure_real_mem hn hnm k

/-- Under `uniformSelectorMeasure m n` (`n ≤ m`), the event `{u | membershipIndicator k u = true}`
has measure `ENNReal.ofReal (selectorDensity m n)`. -/
theorem uniformSelectorMeasure_membershipIndicator_true {m n : ℕ} (hnm : n ≤ m) (k : Fin m) :
    uniformSelectorMeasure m n (membershipIndicator k ⁻¹' {true}) =
      ENNReal.ofReal (selectorDensity m n) := by
  rw [← Measure.map_apply (measurable_membershipIndicator k) (measurableSet_singleton true),
    map_membershipIndicator_uniformSelectorMeasure hnm k,
    bernoulliProb_apply_true (selectorDensity_mem_Icc hnm)]

/-- Under `uniformSelectorMeasure m n` (`n ≤ m`), the event `{u | membershipIndicator k u = false}`
has measure `ENNReal.ofReal (1 - selectorDensity m n)`. -/
theorem uniformSelectorMeasure_membershipIndicator_false {m n : ℕ} (hnm : n ≤ m) (k : Fin m) :
    uniformSelectorMeasure m n (membershipIndicator k ⁻¹' {false}) =
      ENNReal.ofReal (1 - selectorDensity m n) := by
  rw [← Measure.map_apply (measurable_membershipIndicator k) (measurableSet_singleton false),
    map_membershipIndicator_uniformSelectorMeasure hnm k,
    bernoulliProb_apply_false (selectorDensity_mem_Icc hnm)]

/-- Under any i.i.d. product measure `Measure.pi (fun _ ↦ μ)`, extracting the subtuple along any
fixed selector `u : Selector m n` yields the i.i.d. product measure `Measure.pi (fun _ ↦ μ)` on
`Fin n → Z`. -/
theorem map_selectSubtuple_pi {Z : Type*} [MeasurableSpace Z] {m n : ℕ}
    (μ : Measure Z) [IsProbabilityMeasure μ] (u : Selector m n) :
    (Measure.pi fun _ : Fin m ↦ μ).map (fun z ↦ selectSubtuple z u) =
      Measure.pi fun _ : Fin n ↦ μ := by
  classical
  let p : Fin m → Prop := (· ∈ (u : Finset (Fin m)))
  have hcard_p : Fintype.card (Subtype p) = n := by
    rw [Fintype.card_of_subtype (u : Finset (Fin m)) (fun _ ↦ Iff.rfl), u.card_val]
  let emb : Fin n ≃ Subtype p := by
    refine Equiv.ofBijective (fun i ↦ ⟨(u : Finset (Fin m)).orderEmbOfFin u.card_val i,
      Finset.orderEmbOfFin_mem _ _ i⟩) ?_
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ((u : Finset (Fin m)).orderEmbOfFin u.card_val).injective
      (Subtype.ext_iff.mp hij), by rw [Fintype.card_fin, hcard_p]⟩
  let e_congr : (Subtype p → Z) ≃ᵐ (Fin n → Z) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Z) emb.symm
  have hdecomp : (fun z : Fin m → Z ↦ selectSubtuple z u) =
      e_congr ∘ Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Z) p) := by
    ext z i
    have heval : e_congr (fun s : Subtype p ↦ z s.1) i = z (emb i).1 := by
      change Equiv.piCongrLeft (fun _ : Fin n ↦ Z) emb.symm (fun s : Subtype p ↦ z s.1) i = _
      have hi : i = emb.symm (emb i) := (emb.symm_apply_apply i).symm
      conv_lhs => rw [hi, Equiv.piCongrLeft_apply_apply]
    exact heval.symm
  have hm1 : Measurable (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Z) p) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Z) p).measurable
  have hm2 : Measurable (Prod.fst : ((i : Subtype p) → Z) × ((i : {j // ¬ p j}) → Z) →
      ((i : Subtype p) → Z)) := measurable_fst
  have hm3 : Measurable e_congr := e_congr.measurable
  rw [hdecomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ μ) p).map_eq,
    Measure.map_fst_prod, measure_univ, one_smul]
  convert (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) emb.symm).map_eq

end Selectors

/-! ### 2. Supersample-selector-algorithm joint law and selector CMI -/

section SupersampleProtocol

variable {Z W E : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace E]

/-- Coordinatewise evaluation vector $f(\tilde{Z}) = (f(\tilde{Z}_1), \dots, f(\tilde{Z}_m))$ on a
supersample $\tilde{z} : \mathrm{Fin}\,m \to Z$. -/
@[nolint defsWithUnderscore]
def evalVector {m : ℕ} (f : Z → E) (z : Fin m → Z) : Fin m → E := fun i ↦ f (z i)

omit [MeasurableSpace Z] [MeasurableSpace E] in
/-- Definitional unfolding of `evalVector`. -/
theorem evalVector_def {m : ℕ} (f : Z → E) (z : Fin m → Z) :
    evalVector f z = fun i ↦ f (z i) := by rfl

omit [MeasurableSpace Z] [MeasurableSpace E] in
/-- Evaluation of `evalVector f z` at coordinate `i`. -/
@[simp, grind =]
theorem evalVector_apply {m : ℕ} (f : Z → E) (z : Fin m → Z) (i : Fin m) :
    evalVector f z i = f (z i) := by rfl

/-- Measurability of `evalVector f` for measurable `f`. -/
@[fun_prop]
theorem measurable_evalVector {m : ℕ} {f : Z → E} (hf : Measurable f) :
    Measurable (evalVector (m := m) f) := by
  rw [measurable_pi_iff]
  exact fun i ↦ hf.comp (measurable_pi_apply i)

/-- Markov kernel $(z, u) \mapsto \kappa(z_u)$ pushing a supersample-selector pair through subtuple
extraction and the learning algorithm channel $\kappa : (\mathrm{Fin}\,n \to Z) \leadsto W$. -/
@[nolint defsWithUnderscore]
noncomputable def supersampleChannel (m : ℕ) {n : ℕ} (κ : Kernel (Fin n → Z) W) :
    Kernel ((Fin m → Z) × Selector m n) W :=
  κ.comap (fun p ↦ selectSubtuple p.1 p.2) measurable_selectSubtuple

/-- Evaluation of `supersampleChannel m κ` at `(z, u)`. -/
@[simp, grind =]
theorem supersampleChannel_apply (m : ℕ) {n : ℕ} (κ : Kernel (Fin n → Z) W)
    (p : (Fin m → Z) × Selector m n) :
    supersampleChannel m κ p = κ (selectSubtuple p.1 p.2) := by rfl

/-- `supersampleChannel m κ` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance isMarkovKernel_supersampleChannel (m : ℕ) {n : ℕ} (κ : Kernel (Fin n → Z) W)
    [IsMarkovKernel κ] : IsMarkovKernel (supersampleChannel m κ) := by
  rw [supersampleChannel]; infer_instance

/-- Canonical joint probability measure $P_{\tilde{Z}, U, W}$ on
$((\mathrm{Fin}\,m \to Z) \times \mathrm{Selector}\,m\,n) \times W$ generated by $\tilde{Z} \sim
\mu^{\otimes m}$, independent $U \sim \mathrm{Unif}(\mathcal{U}_{m, n})$, and $W \mid (\tilde{Z}, U)
\sim \kappa(\tilde{Z}_U)$. -/
@[nolint defsWithUnderscore]
noncomputable def supersampleMeasure (m : ℕ) {n : ℕ} (μ : Measure Z)
    (κ : Kernel (Fin n → Z) W) :
    Measure (((Fin m → Z) × Selector m n) × W) :=
  ((Measure.pi fun _ : Fin m ↦ μ).prod (uniformSelectorMeasure m n)) ⊗ₘ supersampleChannel m κ

/-- Definitional unfolding of `supersampleMeasure`. -/
theorem supersampleMeasure_def (m : ℕ) {n : ℕ} (μ : Measure Z) (κ : Kernel (Fin n → Z) W) :
    supersampleMeasure m μ κ =
      ((Measure.pi fun _ : Fin m ↦ μ).prod (uniformSelectorMeasure m n)) ⊗ₘ
        supersampleChannel m κ := by rfl

/-- When `n ≤ m`, `μ` is a probability measure, and `κ` is a Markov kernel,
`supersampleMeasure m μ κ` is a probability measure. -/
theorem isProbabilityMeasure_supersampleMeasure {m n : ℕ} (hnm : n ≤ m)
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ] :
    IsProbabilityMeasure (supersampleMeasure m μ κ) := by
  have : IsProbabilityMeasure (uniformSelectorMeasure m n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnm
  rw [supersampleMeasure_def]; infer_instance

/-- Marginal distribution of `W` under `supersampleMeasure m μ κ` (`n ≤ m`) equals the
unconditional training-output distribution $\kappa \circ_{\mathrm{m}} \mu^{\otimes n}$. -/
theorem snd_supersampleMeasure {m n : ℕ} (hnm : n ≤ m)
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ] :
    (supersampleMeasure m μ κ).snd = κ ∘ₘ (Measure.pi fun _ : Fin n ↦ μ) := by
  have : IsProbabilityMeasure (uniformSelectorMeasure m n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnm
  rw [supersampleMeasure_def, Measure.snd_compProd]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hsub :
      ((Measure.pi fun _ : Fin m ↦ μ).prod (uniformSelectorMeasure m n)).map
        (fun p ↦ selectSubtuple p.1 p.2) = Measure.pi fun _ : Fin n ↦ μ := by
    ext t ht
    rw [Measure.map_apply measurable_selectSubtuple ht,
      Measure.prod_apply_symm (measurable_selectSubtuple ht)]
    have hconst : ∀ u : Selector m n,
        (Measure.pi fun _ : Fin m ↦ μ)
            ((fun z ↦ (z, u)) ⁻¹'
              ((fun p : (Fin m → Z) × Selector m n ↦ selectSubtuple p.1 p.2) ⁻¹' t)) =
          (Measure.pi fun _ : Fin n ↦ μ) t := fun u ↦ by
      have hmu : Measurable (fun z : Fin m → Z ↦ selectSubtuple z u) :=
        measurable_selectSubtuple.comp (measurable_id.prodMk measurable_const)
      rw [← map_selectSubtuple_pi μ u, Measure.map_apply hmu ht]
      rfl
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  rw [← hsub, lintegral_map (Kernel.measurable_coe κ hs) measurable_selectSubtuple]
  rfl

/-- **Selector conditional mutual information** $I_P(W; U \mid \tilde{Z})$ in `ℝ≥0∞` on an arbitrary
joint probability space `Ω`. -/
@[nolint defsWithUnderscore]
noncomputable def selectorCMI {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} [Nonempty (Selector m n)]
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV W_rv U_rv Z_tilde P

/-- Definitional unfolding of `selectorCMI`. -/
theorem selectorCMI_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} [Nonempty (Selector m n)]
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    selectorCMI W_rv U_rv Z_tilde P = condMutualInfoRV W_rv U_rv Z_tilde P := by rfl

/-- Real-valued selector conditional mutual information `(selectorCMI W_rv U_rv Z_tilde P).toReal`.
-/
@[nolint defsWithUnderscore]
noncomputable def selectorCMIReal {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [Nonempty (Selector m n)] [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (selectorCMI W_rv U_rv Z_tilde P).toReal

/-- Definitional unfolding of `selectorCMIReal`. -/
theorem selectorCMIReal_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} [Nonempty (Selector m n)]
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (P : Measure Ω) [IsFiniteMeasure P] :
    selectorCMIReal W_rv U_rv Z_tilde P = (selectorCMI W_rv U_rv Z_tilde P).toReal := by rfl

/-- Universal combinatorial upper bound $I(W; U \mid \tilde{Z}) \le \log \binom{m}{n}$ in `ℝ≥0∞`. -/
theorem selectorCMI_le_log_choose {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [Nonempty (Selector m n)] [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    selectorCMI W_rv U_rv Z_tilde P ≤ ENNReal.ofReal (Real.log (Nat.choose m n)) := by
  rw [selectorCMI_def, condMutualInfoRV_comm hW hU hZ, ← Selector.card m n]
  exact condMutualInfoRV_fintype_le_log_card hU hW hZ

/-- Real-valued universal combinatorial upper bound $I(W; U \mid \tilde{Z}) \le \log \binom{m}{n}$.
-/
theorem selectorCMIReal_le_log_choose {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [Nonempty (Selector m n)] [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    selectorCMIReal W_rv U_rv Z_tilde P ≤ Real.log (Nat.choose m n) := by
  have hpos : 1 ≤ (Nat.choose m n : ℝ) := by
    rw [← Selector.card m n]; exact Nat.one_le_cast.mpr Fintype.card_pos
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (selectorCMI_le_log_choose hW hU hZ)
  rwa [ENNReal.toReal_ofReal (Real.log_nonneg hpos), ← selectorCMIReal_def] at h

omit [MeasurableSpace Z] in
/-- **Evaluated-supersample coordinate CMI** $I_P(W; I_k \mid f(\tilde{Z}))$ in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def evaluatedSelectorCMI {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (f : Z → E) (k : Fin m) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV W_rv (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `evaluatedSelectorCMI`. -/
theorem evaluatedSelectorCMI_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (f : Z → E) (k : Fin m) (P : Measure Ω) [IsFiniteMeasure P] :
    evaluatedSelectorCMI W_rv U_rv Z_tilde f k P =
      condMutualInfoRV W_rv (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P := by rfl

omit [MeasurableSpace Z] in
/-- Real-valued evaluated-supersample coordinate CMI
`(evaluatedSelectorCMI W_rv U_rv Z_tilde f k P).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def evaluatedSelectorCMIReal {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (f : Z → E) (k : Fin m) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  (evaluatedSelectorCMI W_rv U_rv Z_tilde f k P).toReal

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `evaluatedSelectorCMIReal`. -/
theorem evaluatedSelectorCMIReal_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (U_rv : Ω → Selector m n) (Z_tilde : Ω → (Fin m → Z))
    (f : Z → E) (k : Fin m) (P : Measure Ω) [IsFiniteMeasure P] :
    evaluatedSelectorCMIReal W_rv U_rv Z_tilde f k P =
      (evaluatedSelectorCMI W_rv U_rv Z_tilde f k P).toReal := by rfl

/-- Binary alphabet bound $I_P(W; I_k \mid f(\tilde{Z})) \le \log 2$ in `ℝ≥0∞`. -/
theorem evaluatedSelectorCMI_le_log_two {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {f : Z → E} (hf : Measurable f) (k : Fin m) {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P) :
    evaluatedSelectorCMI W_rv U_rv Z_tilde f k P ≤ ENNReal.ofReal (Real.log 2) := by
  have hI : AEMeasurable (membershipIndicator k ∘ U_rv) P :=
    (measurable_membershipIndicator k).comp_aemeasurable hU
  have hE : AEMeasurable (evalVector f ∘ Z_tilde) P :=
    (measurable_evalVector hf).comp_aemeasurable hZ
  rw [evaluatedSelectorCMI_def, condMutualInfoRV_comm hW hI hE]
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    condMutualInfoRV_fintype_le_log_card hI hW hE

/-- **Data-processing dominance of `selectorCMI` over `evaluatedSelectorCMI`**: whenever `U_rv` is
independent of `Z_tilde`, $I_P(W; I_k \mid f(\tilde{Z})) \le I_P(W; U \mid \tilde{Z})$ for every
measurable evaluation map `f : Z → E` and coordinate `k : Fin m`. -/
theorem evaluatedSelectorCMI_le_selectorCMI {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [Nonempty (Selector m n)] [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {f : Z → E} (hf : Measurable f) (k : Fin m) {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) :
    evaluatedSelectorCMI W_rv U_rv Z_tilde f k P ≤ selectorCMI W_rv U_rv Z_tilde P := by
  have hI : AEMeasurable (membershipIndicator k ∘ U_rv) P :=
    (measurable_membershipIndicator k).comp_aemeasurable hU
  have hE : AEMeasurable (evalVector f ∘ Z_tilde) P :=
    (measurable_evalVector hf).comp_aemeasurable hZ
  have hind_IE : (membershipIndicator k ∘ U_rv) ⟂ᵢ[P] (evalVector f ∘ Z_tilde) :=
    hind.comp (measurable_membershipIndicator k) (measurable_evalVector hf)
  have hmi_I_E : mutualInfoRV (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hI hE).mpr hind_IE
  have hmi_U_Z : mutualInfoRV U_rv Z_tilde P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hU hZ).mpr hind
  calc evaluatedSelectorCMI W_rv U_rv Z_tilde f k P
      = mutualInfoRV (membershipIndicator k ∘ U_rv)
          (fun ω ↦ ((evalVector f ∘ Z_tilde) ω, W_rv ω)) P := by
        rw [evaluatedSelectorCMI_def, condMutualInfoRV_comm hW hI hE,
          mutualInfoRV_prod_right_eq_add_condMutualInfoRV hI hW hE, hmi_I_E, zero_add]
    _ ≤ mutualInfoRV U_rv (fun ω ↦ (Z_tilde ω, W_rv ω)) P :=
        InformationTheory.mutualInfoRV_comp_le (f := membershipIndicator k)
          (g := Prod.map (evalVector f) id) hU (hZ.prodMk hW)
          (measurable_membershipIndicator k) ((measurable_evalVector hf).prodMap measurable_id)
    _ = selectorCMI W_rv U_rv Z_tilde P := by
        rw [mutualInfoRV_prod_right_eq_add_condMutualInfoRV hU hW hZ, hmi_U_Z, zero_add,
          selectorCMI_def, condMutualInfoRV_comm hW hU hZ]

/-- Real-valued data-processing dominance of `selectorCMIReal` over `evaluatedSelectorCMIReal` when
`selectorCMI W_rv U_rv Z_tilde P ≠ ∞` (in particular, unconditionally whenever `n ≤ m`). -/
theorem evaluatedSelectorCMIReal_le_selectorCMIReal {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    [Nonempty (Selector m n)] [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {f : Z → E} (hf : Measurable f) (k : Fin m) {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) :
    evaluatedSelectorCMIReal W_rv U_rv Z_tilde f k P ≤ selectorCMIReal W_rv U_rv Z_tilde P := by
  have htop : selectorCMI W_rv U_rv Z_tilde P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (selectorCMI_le_log_choose hW hU hZ)
  exact ENNReal.toReal_mono htop (evaluatedSelectorCMI_le_selectorCMI hf k hW hU hZ hind)

end SupersampleProtocol

/-! ### 3. Selected/unselected laws, CMI–JS identity, and sparse supersample limits -/

section CMIWeightedJSEquivalence

variable {Ω C W : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace W]

/-- Conditional output law $P^+(c) = P_{W \mid (C, I) = (c, \mathrm{true})}$ when the target
instance is **selected** ($I = \mathrm{true}$), extracted via `ProbabilityTheory.condDistrib`. -/
@[nolint defsWithUnderscore]
noncomputable def selectedLaw [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (I_rv : Ω → Bool) (C_rv : Ω → C)
    (P : Measure Ω) [IsFiniteMeasure P] (c : C) : Measure W :=
  condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P (c, true)

/-- Definitional unfolding of `selectedLaw`. -/
theorem selectedLaw_def [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (I_rv : Ω → Bool) (C_rv : Ω → C)
    (P : Measure Ω) [IsFiniteMeasure P] (c : C) :
    selectedLaw W_rv I_rv C_rv P c =
      condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P (c, true) := by rfl

/-- Conditional output law $P^-(c) = P_{W \mid (C, I) = (c, \mathrm{false})}$ when the target
instance is **unselected** ($I = \mathrm{false}$), extracted via `ProbabilityTheory.condDistrib`. -/
@[nolint defsWithUnderscore]
noncomputable def unselectedLaw [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (I_rv : Ω → Bool) (C_rv : Ω → C)
    (P : Measure Ω) [IsFiniteMeasure P] (c : C) : Measure W :=
  condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P (c, false)

/-- Definitional unfolding of `unselectedLaw`. -/
theorem unselectedLaw_def [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (I_rv : Ω → Bool) (C_rv : Ω → C)
    (P : Measure Ω) [IsFiniteMeasure P] (c : C) :
    unselectedLaw W_rv I_rv C_rv P c =
      condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P (c, false) := by rfl

/-- `selectedLaw W_rv I_rv C_rv P c` is a probability measure for every `c : C`. -/
instance isProbabilityMeasure_selectedLaw [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (I_rv : Ω → Bool) (C_rv : Ω → C)
    (P : Measure Ω) [IsFiniteMeasure P] (c : C) :
    IsProbabilityMeasure (selectedLaw W_rv I_rv C_rv P c) := by
  rw [selectedLaw_def]; infer_instance

/-- `unselectedLaw W_rv I_rv C_rv P c` is a probability measure for every `c : C`. -/
instance isProbabilityMeasure_unselectedLaw [StandardBorelSpace W] [Nonempty W]
    (W_rv : Ω → W) (I_rv : Ω → Bool) (C_rv : Ω → C)
    (P : Measure Ω) [IsFiniteMeasure P] (c : C) :
    IsProbabilityMeasure (unselectedLaw W_rv I_rv C_rv P c) := by
  rw [unselectedLaw_def]; infer_instance

/-- **Unconditional membership-inference mutual information identity**: when `I_rv : Ω → Bool` has
Bernoulli law `bernoulliProb ρ` with `ρ ∈ Set.Icc 0 1`, the mutual information $I_P(W; I)$ equals
the weighted Jensen–Shannon divergence
$J_\rho(P_{W \mid I = \mathrm{true}}, P_{W \mid I = \mathrm{false}})$. -/
theorem mutualInfoRV_membership_eq_weightedJSDiv [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {I_rv : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hW : AEMeasurable W_rv P) (hI : AEMeasurable I_rv P)
    (hlawI : P.map I_rv = bernoulliProb ρ) :
    mutualInfoRV W_rv I_rv P =
      weightedJSDiv ρ (condDistrib W_rv I_rv P true) (condDistrib W_rv I_rv P false) := by
  have : IsProbabilityMeasure (P.map I_rv) :=
    (Measure.isProbabilityMeasure_map_iff hI).mpr inferInstance
  have : IsProbabilityMeasure (P.map W_rv) :=
    (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance
  have hmix : P.map W_rv =
      binaryMixtureMeasure ρ (condDistrib W_rv I_rv P true) (condDistrib W_rv I_rv P false) := by
    have hsnd : (P.map fun ω ↦ (I_rv ω, W_rv ω)).snd = P.map W_rv :=
      Measure.snd_map_prodMk₀ hI hW
    rw [← compProd_map_condDistrib hI hW, Measure.snd_compProd, hlawI] at hsnd
    rw [← hsnd]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool,
      bernoulliProb_apply_true hρ, bernoulliProb_apply_false hρ, binaryMixtureMeasure_apply,
      mul_comm (ENNReal.ofReal ρ), mul_comm (ENNReal.ofReal (1 - ρ))]
  rw [mutualInfoRV_comm hW hI, mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hI hW, Measure.snd_map_prodMk₀ hI hW,
    ← compProd_map_condDistrib hI hW, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right, lintegral_fintype, Fintype.sum_bool,
    hlawI, bernoulliProb_apply_true hρ, bernoulliProb_apply_false hρ,
    Kernel.const_apply, Kernel.const_apply, hmix, weightedJSDiv_def,
    mul_comm _ (ENNReal.ofReal ρ), mul_comm _ (ENNReal.ofReal (1 - ρ))]

/-- **Binary-entropy form of membership-inference mutual information**: when `I_rv : Ω → Bool` has
law `bernoulliProb ρ` (`ρ ∈ Icc 0 1`),
$I_P(W; I) = h(\rho) - \mathbb{E}_W[h(P(I = \mathrm{true} \mid W))]$. -/
theorem mutualInfoRV_membership_toReal_eq_binEntropy_sub [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {I_rv : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hW : AEMeasurable W_rv P) (hI : AEMeasurable I_rv P)
    (hlawI : P.map I_rv = bernoulliProb ρ) :
    (mutualInfoRV W_rv I_rv P).toReal =
      Real.binEntropy ρ -
        ∫ w, Real.binEntropy ((condDistrib I_rv W_rv P w).real {true}) ∂(P.map W_rv) := by
  have : IsProbabilityMeasure (P.map W_rv) :=
    (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance
  have : IsProbabilityMeasure (P.map I_rv) :=
    (Measure.isProbabilityMeasure_map_iff hI).mpr inferInstance
  rcases hρ.1.eq_or_lt with rfl | hρ0
  · have hae0 : ∀ᵐ w ∂(P.map W_rv), (condDistrib I_rv W_rv P w).real {true} = 0 := by
      have h0 : (P.map W_rv ⊗ₘ condDistrib I_rv W_rv P).snd {true} = 0 := by
        rw [compProd_map_condDistrib hW hI, Measure.snd_map_prodMk₀ hW hI, hlawI,
          bernoulliProb_apply_true ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
      rw [Measure.snd_compProd,
        Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
        lintegral_eq_zero_iff (Kernel.measurable_coe _ (measurableSet_singleton true))] at h0
      filter_upwards [h0] with w hw
      have hw' : condDistrib I_rv W_rv P w {true} = 0 := hw
      simp [Measure.real, hw']
    have hzero : mutualInfoRV W_rv I_rv P = 0 := by
      rw [mutualInfoRV_membership_eq_weightedJSDiv ⟨le_rfl, zero_le_one⟩ hW hI hlawI,
        weightedJSDiv_zero_left]
    rw [hzero, ENNReal.toReal_zero, Real.binEntropy_zero, zero_sub,
      integral_congr_ae (hae0.mono fun w hw ↦ by rw [hw, Real.binEntropy_zero]),
      integral_zero, neg_zero]
  rcases hρ.2.eq_or_lt with rfl | hρ1
  · have hae1 : ∀ᵐ w ∂(P.map W_rv), (condDistrib I_rv W_rv P w).real {true} = 1 := by
      have h0 : (P.map W_rv ⊗ₘ condDistrib I_rv W_rv P).snd {false} = 0 := by
        rw [compProd_map_condDistrib hW hI, Measure.snd_map_prodMk₀ hW hI, hlawI,
          bernoulliProb_apply_false ⟨zero_le_one, le_rfl⟩, sub_self, ENNReal.ofReal_zero]
      rw [Measure.snd_compProd,
        Measure.bind_apply (measurableSet_singleton false) (Kernel.aemeasurable _),
        lintegral_eq_zero_iff (Kernel.measurable_coe _ (measurableSet_singleton false))] at h0
      filter_upwards [h0] with w hw
      have hw' : condDistrib I_rv W_rv P w {false} = 0 := hw
      have hprob := prob_add_prob_compl (μ := condDistrib I_rv W_rv P w)
        (measurableSet_singleton true)
      have hcompl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
      rw [hcompl, hw', add_zero] at hprob
      simp [Measure.real, hprob]
    have hzero : mutualInfoRV W_rv I_rv P = 0 := by
      rw [mutualInfoRV_membership_eq_weightedJSDiv ⟨zero_le_one, le_rfl⟩ hW hI hlawI,
        weightedJSDiv_one_left]
    rw [hzero, ENNReal.toReal_zero, Real.binEntropy_one, zero_sub,
      integral_congr_ae (hae1.mono fun w hw ↦ by rw [hw, Real.binEntropy_one]),
      integral_zero, neg_zero]
  -- Strict interior `0 < ρ < 1`
  have hmi_eq : mutualInfoRV W_rv I_rv P =
      ∫⁻ w, klDiv (condDistrib I_rv W_rv P w) (bernoulliProb ρ) ∂(P.map W_rv) := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hW hI,
      Measure.snd_map_prodMk₀ hW hI, ← compProd_map_condDistrib hW hI,
      ← Measure.compProd_const, TauCeti.klDiv_compProd_right, hlawI]
    exact lintegral_congr fun w ↦ by rw [Kernel.const_apply]
  let p_fn : W → ℝ := fun w ↦ (condDistrib I_rv W_rv P w).real {true}
  have hp_meas : Measurable p_fn := by
    dsimp [p_fn]
    exact (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hp_mem (w : W) : p_fn w ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hp_int : Integrable p_fn (P.map W_rv) :=
    Integrable.of_mem_Icc 0 1 hp_meas.aemeasurable (Eventually.of_forall hp_mem)
  have hp_mean : ∫ w, p_fn w ∂(P.map W_rv) = ρ := by
    have h1 : ∫⁻ w, condDistrib I_rv W_rv P w {true} ∂(P.map W_rv) = ENNReal.ofReal ρ := by
      rw [← Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
        ← Measure.snd_compProd, compProd_map_condDistrib hW hI, Measure.snd_map_prodMk₀ hW hI,
        hlawI, bernoulliProb_apply_true hρ]
    have hae_ofReal : (fun w ↦ ENNReal.ofReal (p_fn w)) =
        fun w ↦ condDistrib I_rv W_rv P w {true} := by
      ext w; exact ofReal_measureReal
    rw [← hae_ofReal, ← ofReal_integral_eq_lintegral_ofReal hp_int
      (Eventually.of_forall fun w ↦ (hp_mem w).1)] at h1
    have h1' := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun w ↦ (hp_mem w).1),
      ENNReal.toReal_ofReal hρ0.le] at h1'
  have hbin_int : Integrable (fun w ↦ Real.binEntropy (p_fn w)) (P.map W_rv) := by
    refine Integrable.of_mem_Icc 0 (Real.log 2) ?_ ?_
    · exact (Real.binEntropy_continuous.measurable.comp hp_meas).aemeasurable
    · exact Eventually.of_forall fun w ↦
        ⟨Real.binEntropy_nonneg (hp_mem w).1 (hp_mem w).2, Real.binEntropy_le_log_two⟩
  have hkl_fn (w : W) : klDiv (condDistrib I_rv W_rv P w) (bernoulliProb ρ) =
      ENNReal.ofReal (-Real.binEntropy (p_fn w) - p_fn w * Real.log ρ -
        (1 - p_fn w) * Real.log (1 - ρ)) := by
    rw [measure_bool_eq_bernoulliProb (condDistrib I_rv W_rv P w)]
    change klDiv (bernoulliProb (p_fn w)) (bernoulliProb ρ) = _
    rw [klDiv_bernoulliProb_of_mem_Ioo (hp_mem w) ⟨hρ0, hρ1⟩]
    congr 1
    have h1 : p_fn w * Real.log (p_fn w / ρ) =
        p_fn w * Real.log (p_fn w) - p_fn w * Real.log ρ := by
      rcases (hp_mem w).1.eq_or_lt with h0 | hp0
      · rw [← h0]; simp
      · rw [Real.log_div hp0.ne' hρ0.ne']; ring
    have h2 : (1 - p_fn w) * Real.log ((1 - p_fn w) / (1 - ρ)) =
        (1 - p_fn w) * Real.log (1 - p_fn w) - (1 - p_fn w) * Real.log (1 - ρ) := by
      rcases (hp_mem w).2.eq_or_lt with h1' | hp1
      · rw [h1']; simp
      · rw [Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hρ1).ne']; ring
    rw [h1, h2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    ring
  let g_fn : W → ℝ := fun w ↦
    -Real.binEntropy (p_fn w) - p_fn w * Real.log ρ - (1 - p_fn w) * Real.log (1 - ρ)
  have hg_nn (w : W) : 0 ≤ g_fn w := by
    have hle := ofReal_two_mul_sq_sub_le_binaryKL ⟨p_fn w, hp_mem w⟩ ⟨ρ, hρ⟩
    rw [binaryKL_def, ← bernoulliProb_eq_bernoulliMeasure, ← bernoulliProb_eq_bernoulliMeasure]
      at hle
    change ENNReal.ofReal (2 * (p_fn w - ρ) ^ 2) ≤
      klDiv (bernoulliProb (p_fn w)) (bernoulliProb ρ) at hle
    rw [← measure_bool_eq_bernoulliProb (condDistrib I_rv W_rv P w), hkl_fn w] at hle
    by_contra! hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hpw : p_fn w = ρ := by nlinarith [sq_nonneg (p_fn w - ρ)]
    dsimp [g_fn] at hneg
    rw [hpw, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      at hneg
    linarith
  have hg_int : Integrable g_fn (P.map W_rv) :=
    ((hbin_int.neg).sub (hp_int.mul_const (Real.log ρ))).sub
      (((integrable_const 1).sub hp_int).mul_const (Real.log (1 - ρ)))
  rw [hmi_eq, show (∫⁻ w, klDiv (condDistrib I_rv W_rv P w) (bernoulliProb ρ) ∂(P.map W_rv)) =
    ∫⁻ w, ENNReal.ofReal (g_fn w) ∂(P.map W_rv) from lintegral_congr hkl_fn,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
  have hi1 : Integrable (fun w ↦ -Real.binEntropy (p_fn w) - p_fn w * Real.log ρ) (P.map W_rv) :=
    (hbin_int.neg).sub (hp_int.mul_const (Real.log ρ))
  have hi2 : Integrable (fun w ↦ (1 - p_fn w) * Real.log (1 - ρ)) (P.map W_rv) :=
    ((integrable_const 1).sub hp_int).mul_const (Real.log (1 - ρ))
  have hs1 := integral_sub hi1 hi2
  have hs2 : ∫ w, (-Real.binEntropy (p_fn w) - p_fn w * Real.log ρ) ∂(P.map W_rv) =
      (∫ w, -Real.binEntropy (p_fn w) ∂(P.map W_rv)) -
        ∫ w, p_fn w * Real.log ρ ∂(P.map W_rv) :=
    integral_sub hbin_int.neg (hp_int.mul_const (Real.log ρ))
  have hs3 : ∫ w, (1 - p_fn w) ∂(P.map W_rv) =
      (∫ _, (1 : ℝ) ∂(P.map W_rv)) - ∫ w, p_fn w ∂(P.map W_rv) :=
    integral_sub (integrable_const (1 : ℝ)) hp_int
  change ∫ w, ((-Real.binEntropy (p_fn w) - p_fn w * Real.log ρ) -
      (1 - p_fn w) * Real.log (1 - ρ)) ∂(P.map W_rv) = _
  rw [hs1, hs2, integral_neg, integral_mul_const, integral_mul_const, hs3, integral_const,
    probReal_univ, smul_eq_mul, mul_one, hp_mean,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

/-- **General exact CMI–weighted-JS identity**: whenever `I_rv : Ω → Bool` is independent of the
conditioning variable `C_rv : Ω → C` and has Bernoulli law `bernoulliProb ρ` (`ρ ∈ Set.Icc 0 1`),
the conditional mutual information $I_P(W; I \mid C)$ equals the expected weighted Jensen–Shannon
divergence $\int J_\rho(P^+(c), P^-(c))\,\mathrm{d}P_C(c)$ in `ℝ≥0∞`. -/
theorem condMutualInfoRV_bool_eq_lintegral_weightedJSDiv [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {I_rv : Ω → Bool} {C_rv : Ω → C} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hW : AEMeasurable W_rv P) (hI : AEMeasurable I_rv P) (hC : AEMeasurable C_rv P)
    (hind : I_rv ⟂ᵢ[P] C_rv) (hlawI : P.map I_rv = bernoulliProb ρ) :
    condMutualInfoRV W_rv I_rv C_rv P =
      ∫⁻ c, weightedJSDiv ρ (selectedLaw W_rv I_rv C_rv P c)
        (unselectedLaw W_rv I_rv C_rv P c) ∂(P.map C_rv) := by
  have : IsProbabilityMeasure (P.map C_rv) :=
    (Measure.isProbabilityMeasure_map_iff hC).mpr inferInstance
  have : IsProbabilityMeasure (P.map fun ω ↦ (C_rv ω, I_rv ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hC.prodMk hI)).mpr inferInstance
  have hcondI : condDistrib I_rv C_rv P =ᵐ[P.map C_rv] Kernel.const C (bernoulliProb ρ) :=
    condDistrib_ae_eq_of_measure_eq_compProd hC hI
      (by rw [Measure.compProd_const, hind.symm.map_prod_eq_prod_map_map hC hI, hlawI])
  let κ_pos : Kernel C W :=
    (condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P).comap
      (fun c ↦ (c, true)) (measurable_id.prodMk measurable_const)
  let κ_neg : Kernel C W :=
    (condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P).comap
      (fun c ↦ (c, false)) (measurable_id.prodMk measurable_const)
  let η_mix : Kernel C W := binaryMixtureKernel ρ κ_pos κ_neg
  have hη_apply (c : C) :
      η_mix c = binaryMixtureMeasure ρ (selectedLaw W_rv I_rv C_rv P c)
        (unselectedLaw W_rv I_rv C_rv P c) := rfl
  have : IsMarkovKernel η_mix := isMarkovKernel_binaryMixtureKernel hρ.1 hρ.2 κ_pos κ_neg
  have hcondW : condDistrib W_rv C_rv P =ᵐ[P.map C_rv] η_mix := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hC hW ?_
    have hjoint : P.map (fun ω ↦ ((C_rv ω, I_rv ω), W_rv ω)) =
        ((P.map C_rv).prod (bernoulliProb ρ)) ⊗ₘ
          condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P := by
      rw [← hlawI, ← hind.symm.map_prod_eq_prod_map_map hC hI,
        compProd_map_condDistrib (hC.prodMk hI) hW]
    have hproj : P.map (fun ω ↦ (C_rv ω, W_rv ω)) =
        (P.map fun ω ↦ ((C_rv ω, I_rv ω), W_rv ω)).map (fun p ↦ (p.1.1, p.2)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) ((hC.prodMk hI).prodMk hW)]; rfl
    rw [hproj, hjoint]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs,
      Measure.compProd_apply ((by fun_prop : Measurable _) hs),
      Measure.compProd_apply hs, lintegral_prod _
        (Kernel.measurable_kernel_prodMk_left ((by fun_prop : Measurable _) hs)).aemeasurable]
    refine lintegral_congr fun c ↦ ?_
    rw [lintegral_fintype, Fintype.sum_bool,
      bernoulliProb_apply_true hρ, bernoulliProb_apply_false hρ, hη_apply c,
      binaryMixtureMeasure_apply, selectedLaw_def, unselectedLaw_def,
      mul_comm _ (ENNReal.ofReal ρ), mul_comm _ (ENNReal.ofReal (1 - ρ))]
    rfl
  let e : C × W × Bool ≃ᵐ (C × Bool) × W :=
    ((MeasurableEquiv.refl C).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm
  have hlhs_e : (P.map fun ω ↦ (C_rv ω, W_rv ω, I_rv ω)).map e =
      ((P.map C_rv).prod (bernoulliProb ρ)) ⊗ₘ
        condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (hC.prodMk (hW.prodMk hI)),
      show (e ∘ fun ω ↦ (C_rv ω, W_rv ω, I_rv ω)) = fun ω ↦ ((C_rv ω, I_rv ω), W_rv ω) from rfl,
      ← compProd_map_condDistrib (hC.prodMk hI) hW,
      hind.symm.map_prod_eq_prod_map_map hC hI, hlawI]
  have hrhs_e :
      ((P.map C_rv) ⊗ₘ (condDistrib W_rv C_rv P ×ₖ condDistrib I_rv C_rv P)).map e =
        ((P.map C_rv).prod (bernoulliProb ρ)) ⊗ₘ (η_mix.comap Prod.fst measurable_fst) := by
    have hae_prod : condDistrib W_rv C_rv P ×ₖ condDistrib I_rv C_rv P =ᵐ[P.map C_rv]
        η_mix ×ₖ Kernel.const C (bernoulliProb ρ) := by
      filter_upwards [hcondW, hcondI] with c hWc hIc
      rw [Kernel.prod_apply, Kernel.prod_apply, hWc, hIc]
    rw [Measure.compProd_congr hae_prod]
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
      Measure.compProd_apply hs, lintegral_prod _
        (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
    refine lintegral_congr fun c ↦ ?_
    rw [Kernel.prod_apply, Kernel.const_apply,
      Measure.prod_apply_symm (measurable_prodMk_left (e.measurable hs))]
    refine lintegral_congr fun b ↦ ?_
    rw [Kernel.comap_apply]; rfl
  have hequiv_kl :
      condMutualInfoRV W_rv I_rv C_rv P =
        klDiv (((P.map C_rv).prod (bernoulliProb ρ)) ⊗ₘ
            condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P)
          (((P.map C_rv).prod (bernoulliProb ρ)) ⊗ₘ (η_mix.comap Prod.fst measurable_fst)) := by
    rw [condMutualInfoRV_def, ← hlhs_e, ← hrhs_e]
    refine le_antisymm ?_ ?_
    · have h := klDiv_map_le
        (((P.map fun ω ↦ (C_rv ω, W_rv ω, I_rv ω)).map e))
        (((P.map C_rv) ⊗ₘ (condDistrib W_rv C_rv P ×ₖ condDistrib I_rv C_rv P)).map e)
        e.symm.measurable
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
    · exact klDiv_map_le _ _ e.measurable
  rw [hequiv_kl, TauCeti.klDiv_compProd_right,
    lintegral_prod _ (Kernel.measurable_klDiv _ _).aemeasurable]
  refine lintegral_congr fun c ↦ ?_
  rw [lintegral_fintype, Fintype.sum_bool,
    bernoulliProb_apply_true hρ, bernoulliProb_apply_false hρ,
    Kernel.comap_apply, Kernel.comap_apply, hη_apply c,
    weightedJSDiv_def, selectedLaw_def, unselectedLaw_def,
    mul_comm _ (ENNReal.ofReal ρ), mul_comm _ (ENNReal.ofReal (1 - ρ))]

/-- **Evaluated-supersample CMI–weighted-JS equivalence in `ℝ≥0∞`**: for `n ≤ m` (`ρ = n / m`),
whenever `U_rv` has law `uniformSelectorMeasure m n` and is independent of `Z_tilde`,
$I_P(W; I_k \mid f(\tilde{Z})) = \mathbb{E}_{c \sim f(\tilde{Z})}[J_\rho(P_k^+(c), P_k^-(c))]$. -/
theorem evaluatedSelectorCMI_eq_lintegral_weightedJSDiv {Z E : Type*}
    [MeasurableSpace Z] [MeasurableSpace E] {m n : ℕ} (hnm : n ≤ m)
    [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {f : Z → E} (hf : Measurable f) (k : Fin m) {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure m n) :
    evaluatedSelectorCMI W_rv U_rv Z_tilde f k P =
      ∫⁻ c, weightedJSDiv (selectorDensity m n)
        (selectedLaw W_rv (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P c)
        (unselectedLaw W_rv (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P c)
        ∂(P.map (evalVector f ∘ Z_tilde)) := by
  have hI : AEMeasurable (membershipIndicator k ∘ U_rv) P :=
    (measurable_membershipIndicator k).comp_aemeasurable hU
  have hE : AEMeasurable (evalVector f ∘ Z_tilde) P :=
    (measurable_evalVector hf).comp_aemeasurable hZ
  have hind_IE : (membershipIndicator k ∘ U_rv) ⟂ᵢ[P] (evalVector f ∘ Z_tilde) :=
    hind.comp (measurable_membershipIndicator k) (measurable_evalVector hf)
  have hlawI : P.map (membershipIndicator k ∘ U_rv) = bernoulliProb (selectorDensity m n) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_membershipIndicator k).aemeasurable hU,
      hlawU, map_membershipIndicator_uniformSelectorMeasure hnm k]
  rw [evaluatedSelectorCMI_def]
  exact condMutualInfoRV_bool_eq_lintegral_weightedJSDiv (selectorDensity_mem_Icc hnm)
    hW hI hE hind_IE hlawI

/-- **Real-valued evaluated-supersample CMI–weighted-JS equivalence**: for `n ≤ m` (`ρ = n / m`),
whenever `U_rv` has law `uniformSelectorMeasure m n` and is independent of `Z_tilde`,
$I_P(W; I_k \mid f(\tilde{Z})) = \int J_\rho(P_k^+(c), P_k^-(c))\,\mathrm{d}P_{f(\tilde{Z})}(c)$.
-/
theorem evaluatedSelectorCMIReal_eq_integral_weightedJSDivReal {Z E : Type*}
    [MeasurableSpace Z] [MeasurableSpace E] {m n : ℕ} (hnm : n ≤ m)
    [StandardBorelSpace W] [Nonempty W]
    {W_rv : Ω → W} {U_rv : Ω → Selector m n} {Z_tilde : Ω → (Fin m → Z)}
    {f : Z → E} (hf : Measurable f) (k : Fin m) {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure m n) :
    evaluatedSelectorCMIReal W_rv U_rv Z_tilde f k P =
      ∫ c, weightedJSDivReal (selectorDensity m n)
        (selectedLaw W_rv (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P c)
        (unselectedLaw W_rv (membershipIndicator k ∘ U_rv) (evalVector f ∘ Z_tilde) P c)
        ∂(P.map (evalVector f ∘ Z_tilde)) := by
  set C_rv := evalVector f ∘ Z_tilde
  set I_rv := membershipIndicator k ∘ U_rv
  set ρ := selectorDensity m n
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := selectorDensity_mem_Icc hnm
  have hC : AEMeasurable C_rv P := (measurable_evalVector hf).comp_aemeasurable hZ
  have : IsProbabilityMeasure (P.map C_rv) :=
    (Measure.isProbabilityMeasure_map_iff hC).mpr inferInstance
  let js_enn : (Fin m → E) → ℝ≥0∞ := fun c ↦
    weightedJSDiv ρ (selectedLaw W_rv I_rv C_rv P c) (unselectedLaw W_rv I_rv C_rv P c)
  let js_real : (Fin m → E) → ℝ := fun c ↦
    weightedJSDivReal ρ (selectedLaw W_rv I_rv C_rv P c) (unselectedLaw W_rv I_rv C_rv P c)
  have hjs_meas : Measurable js_enn := by
    dsimp [js_enn]
    simp_rw [weightedJSDiv_def]
    let κ_pos : Kernel (Fin m → E) W :=
      (condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P).comap
        (fun c ↦ (c, true)) (measurable_id.prodMk measurable_const)
    let κ_neg : Kernel (Fin m → E) W :=
      (condDistrib W_rv (fun ω ↦ (C_rv ω, I_rv ω)) P).comap
        (fun c ↦ (c, false)) (measurable_id.prodMk measurable_const)
    let κ_mix : Kernel (Fin m → E) W := binaryMixtureKernel ρ κ_pos κ_neg
    have : IsMarkovKernel κ_mix := isMarkovKernel_binaryMixtureKernel hρ.1 hρ.2 κ_pos κ_neg
    have hm1 : Measurable (fun c ↦ klDiv (κ_pos c) (κ_mix c)) :=
      Kernel.measurable_klDiv κ_pos κ_mix
    have hm2 : Measurable (fun c ↦ klDiv (κ_neg c) (κ_mix c)) :=
      Kernel.measurable_klDiv κ_neg κ_mix
    exact (hm1.const_mul _).add (hm2.const_mul _)
  have hjs_real_meas : Measurable js_real := by
    have : js_real = fun c ↦ (js_enn c).toReal := by ext c; exact weightedJSDivReal_def _ _ _
    rw [this]; exact hjs_meas.ennreal_toReal
  have hjs_int : Integrable js_real (P.map C_rv) :=
    Integrable.of_mem_Icc 0 (Real.binEntropy ρ) hjs_real_meas.aemeasurable
      (Eventually.of_forall fun c ↦
        ⟨weightedJSDivReal_nonneg _ _ _, weightedJSDivReal_le_binEntropy hρ _ _⟩)
  have hofReal_eq : (fun c ↦ ENNReal.ofReal (js_real c)) = js_enn := by
    ext c; exact ofReal_weightedJSDivReal hρ _ _
  rw [evaluatedSelectorCMIReal_def,
    evaluatedSelectorCMI_eq_lintegral_weightedJSDiv hnm hf k hW hU hZ hind hlawU]
  change (∫⁻ c, js_enn c ∂(P.map C_rv)).toReal = ∫ c, js_real c ∂(P.map C_rv)
  rw [← hofReal_eq,
    ← ofReal_integral_eq_lintegral_ofReal hjs_int
      (Eventually.of_forall fun _ ↦ weightedJSDivReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ weightedJSDivReal_nonneg _ _ _)]

/-! ### 4. Sparse-density mutual-information and weighted-JS KL limits (Lemma 3.1) -/

private lemma tendsto_selectorDensity_seq_nhdsGT {N n : ℕ → ℕ}
    (hpos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t ≤ N t)
    (hρ_tend : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hρ_tend, ?_⟩
  filter_upwards [hpos] with t ⟨hn1, hnN⟩
  rw [selectorDensity_def]
  exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

/-- **Supersample sequence sparse KL limit in `ℝ≥0∞`**: for any sequences `N, n : ℕ → ℕ` with
eventually `1 ≤ n_t ≤ N_t` and $\rho_t = n_t / N_t \to 0$,
$\lim_{t \to \infty} J_{\rho_t}(P, Q) / \rho_t = D_{\mathrm{KL}}(P \Vert Q)$ in `ℝ≥0∞`. -/
theorem tendsto_weightedJSDiv_div_selectorDensity {α : Type*} [MeasurableSpace α]
    {N n : ℕ → ℕ} (hpos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t ≤ N t)
    (hρ_tend : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun t ↦ weightedJSDiv (selectorDensity (N t) (n t)) P Q /
        ENNReal.ofReal (selectorDensity (N t) (n t)))
      atTop (𝓝 (klDiv P Q)) :=
  (tendsto_weightedJSDiv_div_ofReal P Q).comp (tendsto_selectorDensity_seq_nhdsGT hpos hρ_tend)

/-- **Real-valued supersample sequence sparse KL limit**: for any sequences `N, n : ℕ → ℕ` with
eventually `1 ≤ n_t ≤ N_t`, $\rho_t = n_t / N_t \to 0$, and `klDiv P Q ≠ ∞`,
$\lim_{t \to \infty} J_{\rho_t}(P, Q) / \rho_t = D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem tendsto_weightedJSDivReal_div_selectorDensity {α : Type*} [MeasurableSpace α]
    {N n : ℕ → ℕ} (hpos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t ≤ N t)
    (hρ_tend : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    Tendsto (fun t ↦ weightedJSDivReal (selectorDensity (N t) (n t)) P Q /
        selectorDensity (N t) (n t))
      atTop (𝓝 (klDiv P Q).toReal) :=
  (tendsto_weightedJSDivReal_div hkl).comp (tendsto_selectorDensity_seq_nhdsGT hpos hρ_tend)

/-- **Supersample sequence vanishing of $D_{\mathrm{KL}}(M_{\rho_t} \Vert Q) / \rho_t$**: for
eventually `1 ≤ n_t ≤ N_t`, $\rho_t = n_t / N_t \to 0$, and `klDiv P Q ≠ ∞`,
$\lim_{t \to \infty} D_{\mathrm{KL}}(M_{\rho_t} \Vert Q) / \rho_t = 0$. -/
theorem tendsto_klDiv_binaryMixtureMeasure_div_selectorDensity {α : Type*} [MeasurableSpace α]
    {N n : ℕ → ℕ} (hpos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t ≤ N t)
    (hρ_tend : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) :
    Tendsto (fun t ↦
        (klDiv (binaryMixtureMeasure (selectorDensity (N t) (n t)) P Q) Q).toReal /
          selectorDensity (N t) (n t))
      atTop (𝓝 0) :=
  (tendsto_toReal_klDiv_binaryMixtureMeasure_div hkl).comp
    (tendsto_selectorDensity_seq_nhdsGT hpos hρ_tend)

/-- **Lemma 3.1 in `ℝ≥0∞`**: under the setting of Lemma 2.1 along any
sparse-density sequence $(N_t, n_t)$ with eventually $1 \le n_t \le N_t$ and
$\rho_t = n_t / N_t \to 0$, if $U_t \sim \mathrm{Bern}(\rho_t)$ with fixed conditional score laws
$\mathrm{Law}(T_t \mid U_t = \mathrm{true}) = P$ and
$\mathrm{Law}(T_t \mid U_t = \mathrm{false}) = Q$, then eventually
$\frac{I(U_t; T_t)}{\rho_t} = \frac{J_{\rho_t}(P, Q)}{\rho_t}$ and
$\lim_{t \to \infty} \frac{I(U_t; T_t)}{\rho_t} = D_{\mathrm{KL}}(P \Vert Q)$ in `ℝ≥0∞` (covering
both finite and `∞` KL divergence). -/
theorem tendsto_mutualInfoRV_div_selectorDensity
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {Ωs : ℕ → Type*} [∀ t, MeasurableSpace (Ωs t)]
    {Ps : ∀ t, Measure (Ωs t)} [∀ t, IsProbabilityMeasure (Ps t)]
    {N n : ℕ → ℕ} (hpos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t ≤ N t)
    (hρ_tend : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {U_rv : ∀ t, Ωs t → Bool} {T_rv : ∀ t, Ωs t → T}
    {P Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hU : ∀ t, AEMeasurable (U_rv t) (Ps t)) (hT : ∀ t, AEMeasurable (T_rv t) (Ps t))
    (hlawU : ∀ᶠ t in atTop, (Ps t).map (U_rv t) = bernoulliProb (selectorDensity (N t) (n t)))
    (hcondP : ∀ᶠ t in atTop, condDistrib (T_rv t) (U_rv t) (Ps t) true = P)
    (hcondQ : ∀ᶠ t in atTop, condDistrib (T_rv t) (U_rv t) (Ps t) false = Q) :
    (∀ᶠ t in atTop,
        mutualInfoRV (U_rv t) (T_rv t) (Ps t) / ENNReal.ofReal (selectorDensity (N t) (n t)) =
          weightedJSDiv (selectorDensity (N t) (n t)) P Q /
            ENNReal.ofReal (selectorDensity (N t) (n t))) ∧
      Tendsto (fun t ↦
          mutualInfoRV (U_rv t) (T_rv t) (Ps t) / ENNReal.ofReal (selectorDensity (N t) (n t)))
        atTop (𝓝 (klDiv P Q)) := by
  have heq : ∀ᶠ t in atTop,
      mutualInfoRV (U_rv t) (T_rv t) (Ps t) =
        weightedJSDiv (selectorDensity (N t) (n t)) P Q := by
    filter_upwards [hpos, hlawU, hcondP, hcondQ] with t ⟨_, hnN⟩ hlaw hP hQ
    rw [mutualInfoRV_comm (hU t) (hT t),
      mutualInfoRV_membership_eq_weightedJSDiv (selectorDensity_mem_Icc hnN) (hT t) (hU t) hlaw,
      hP, hQ]
  have hdiv_eq : ∀ᶠ t in atTop,
      mutualInfoRV (U_rv t) (T_rv t) (Ps t) / ENNReal.ofReal (selectorDensity (N t) (n t)) =
        weightedJSDiv (selectorDensity (N t) (n t)) P Q /
          ENNReal.ofReal (selectorDensity (N t) (n t)) :=
    heq.mono fun t ht ↦ by rw [ht]
  exact ⟨hdiv_eq, (tendsto_weightedJSDiv_div_selectorDensity hpos hρ_tend P Q).congr'
    (hdiv_eq.mono fun _ ht ↦ ht.symm)⟩

/-- **Real-valued Lemma 3.1**: under the setting of
`tendsto_mutualInfoRV_div_selectorDensity` with `klDiv P Q ≠ ∞`, eventually
$\frac{(I(U_t; T_t)).\mathrm{toReal}}{\rho_t} = \frac{J_{\rho_t}(P, Q)}{\rho_t}$ and
$\lim_{t \to \infty} \frac{(I(U_t; T_t)).\mathrm{toReal}}{\rho_t} =
(D_{\mathrm{KL}}(P \Vert Q)).\mathrm{toReal}$. -/
theorem tendsto_mutualInfoRV_toReal_div_selectorDensity
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {Ωs : ℕ → Type*} [∀ t, MeasurableSpace (Ωs t)]
    {Ps : ∀ t, Measure (Ωs t)} [∀ t, IsProbabilityMeasure (Ps t)]
    {N n : ℕ → ℕ} (hpos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t ≤ N t)
    (hρ_tend : Tendsto (fun t ↦ selectorDensity (N t) (n t)) atTop (𝓝 0))
    {U_rv : ∀ t, Ωs t → Bool} {T_rv : ∀ t, Ωs t → T}
    {P Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv P Q ≠ ∞)
    (hU : ∀ t, AEMeasurable (U_rv t) (Ps t)) (hT : ∀ t, AEMeasurable (T_rv t) (Ps t))
    (hlawU : ∀ᶠ t in atTop, (Ps t).map (U_rv t) = bernoulliProb (selectorDensity (N t) (n t)))
    (hcondP : ∀ᶠ t in atTop, condDistrib (T_rv t) (U_rv t) (Ps t) true = P)
    (hcondQ : ∀ᶠ t in atTop, condDistrib (T_rv t) (U_rv t) (Ps t) false = Q) :
    (∀ᶠ t in atTop,
        (mutualInfoRV (U_rv t) (T_rv t) (Ps t)).toReal / selectorDensity (N t) (n t) =
          weightedJSDivReal (selectorDensity (N t) (n t)) P Q / selectorDensity (N t) (n t)) ∧
      Tendsto (fun t ↦
          (mutualInfoRV (U_rv t) (T_rv t) (Ps t)).toReal / selectorDensity (N t) (n t))
        atTop (𝓝 (klDiv P Q).toReal) := by
  have heq : ∀ᶠ t in atTop,
      (mutualInfoRV (U_rv t) (T_rv t) (Ps t)).toReal / selectorDensity (N t) (n t) =
        weightedJSDivReal (selectorDensity (N t) (n t)) P Q / selectorDensity (N t) (n t) := by
    filter_upwards [hpos, hlawU, hcondP, hcondQ] with t ⟨_, hnN⟩ hlaw hP hQ
    rw [mutualInfoRV_comm (hU t) (hT t),
      mutualInfoRV_membership_eq_weightedJSDiv (selectorDensity_mem_Icc hnN) (hT t) (hU t) hlaw,
      hP, hQ, ← weightedJSDivReal_def]
  exact ⟨heq, (tendsto_weightedJSDivReal_div_selectorDensity hpos hρ_tend hkl).congr'
    (heq.mono fun _ ht ↦ ht.symm)⟩

end CMIWeightedJSEquivalence

end Papers.arxiv_2610_16233
