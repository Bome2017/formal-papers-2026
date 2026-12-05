module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Björn and Jana Björn,
   "Quasicontinuity of N^{1,\infty} functions and the Vitali-Carathéodory property on general
   metric spaces", arXiv:2605.22674 (v1), https://arxiv.org/abs/2605.22674v1. Original paper
   copyright (c) 2026 Anders Björn and Jana Björn, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2605_22674.CapacityQuasicontinuity
public import Papers.arxiv_2605_22674.CounterexampleSpaces
public import Papers.arxiv_2605_22674.VitaliCaratheodory

/-!
# Main Theorems on Quasicontinuity of $N^{1,\infty}$ Functions and the Vitali--Carathéodory Property

This module assembles the unified main theorems, implication diagrams, concrete compact and
discrete sharpness examples, and non-atomic continuum sharpness results for Newtonian spaces
$N^{1,\infty}(\mathcal{P})$, the Sobolev $C_\infty$-capacity, (weak) quasicontinuity, and the
Vitali--Carathéodory property on $L^\infty(\mathcal{P})$, following Anders Björn and Jana Björn,
*Quasicontinuity of $N^{1,\infty}$ functions and the Vitali--Carathéodory property on general
metric spaces* (`arXiv:2605.22674v1`).

## Main declarations

- `Papers.arxiv_2605_22674.sobolevInftyCapacity_and_quasicontinuous_properties`: unified summary of
  basic $C_\infty$-capacity and quasicontinuity properties ($C_\infty(G) = 1$ on nonempty open sets
  $G$, continuity of every quasicontinuous function, and the dichotomy $C_\infty(E) \in \{0, 1\}$).
- `Papers.arxiv_2605_22674.quasicontinuity_diagram_implications`,
  `Papers.arxiv_2605_22674.exists_compact_isOuterInftyCapacity_not_quasicontinuous_not_weakly`,
  `Papers.arxiv_2605_22674.exists_compact_weaklyQuasicontinuous_not_outer_not_repr`,
  `Papers.arxiv_2605_22674.exists_compact_all_four_properties_fail`: the general implication diagram
  among properties (A), (B), (F), and (G) together with concrete compact metric measure spaces
  witnessing all negated reverse implications and simultaneous failure of all four properties.
- `Papers.arxiv_2605_22674.vitaliCaratheodory_isOuter_and_quasicontinuity_equiv`,
  `Papers.arxiv_2605_22674.isContinuousDenseInNewtonianInfty_discretePairMeasure`,
  `Papers.arxiv_2605_22674.isContinuousDenseInNewtonianInfty_weightedNatMeasure`,
  `Papers.arxiv_2605_22674.exists_vitaliCaratheodory_all_quasicontinuity_hold`,
  `Papers.arxiv_2605_22674.not_isContinuousDenseInNewtonianInfty_dyadicVCMeasure`,
  `Papers.arxiv_2605_22674.dyadicVC_example_complete`: under the Vitali--Carathéodory property for
  $L^\infty(\mathcal{P})$, outer capacity (B) holds and `(A) ↔ (F) ↔ (G)`, with finite compact and
  countably infinite discrete spaces where all hold alongside the positive-point-mass dyadic space
  where all three quasicontinuity properties and continuous density fail.
- `Papers.arxiv_2605_22674.not_hasVitaliCaratheodoryInfty_completedVolume_real`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_singleton_completedVolume_real`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_completedVolume_real`,
  `Papers.arxiv_2605_22674.not_hasAlmostNoRectifiableCurvesInfty_completedVolume_real`,
  `Papers.arxiv_2605_22674.completedVolume_real_isOuterInftyCapacity_not_vitaliCaratheodory`: on
  $\mathbb{R}$ equipped with the completion of Lebesgue measure, $L^\infty$ fails the
  Vitali--Carathéodory property and nonconstant rectifiable curves are not $L^\infty$-negligible,
  yet every singleton has $C_\infty$-capacity $1$ and $C_\infty$ is an outer capacity,
  establishing sharpness of the almost-no-curves hypothesis.

## Source correspondence

- `\label{prop-Linfty-gen}` (`noteLinfty.tex`, Section 2, lines 696--710):
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_and_quasicontinuous_properties`.
- `\label{thm-qcont-char-Linfty}` (`noteLinfty.tex`, Section 2, lines 678--693) and
  `\label{rmk-1.4}` (`noteLinfty.tex`, Section 3, lines 777--786):
  `Papers.arxiv_2605_22674.quasicontinuity_diagram_implications`,
  `Papers.arxiv_2605_22674.exists_compact_isOuterInftyCapacity_not_quasicontinuous_not_weakly`,
  `Papers.arxiv_2605_22674.exists_compact_weaklyQuasicontinuous_not_outer_not_repr`,
  `Papers.arxiv_2605_22674.exists_compact_all_four_properties_fail`.
- `\label{thm-main}` (`noteLinfty.tex`, Section 1, lines 518--527; proof in Section 3,
  lines 757--775) and `\label{ex-2^{-n}-VC}` (`noteLinfty.tex`, Section 3, lines 790--818):
  `Papers.arxiv_2605_22674.vitaliCaratheodory_isOuter_and_quasicontinuity_equiv`,
  `Papers.arxiv_2605_22674.isContinuousDenseInNewtonianInfty_discretePairMeasure`,
  `Papers.arxiv_2605_22674.isContinuousDenseInNewtonianInfty_weightedNatMeasure`,
  `Papers.arxiv_2605_22674.exists_vitaliCaratheodory_all_quasicontinuity_hold`,
  `Papers.arxiv_2605_22674.not_isContinuousDenseInNewtonianInfty_dyadicVCMeasure`,
  `Papers.arxiv_2605_22674.dyadicVC_example_complete`.
- Sharpness of the $L^\infty$-almost-no-curves assumption in `\label{prop-VC-no-curve}`
  (`noteLinfty.tex`, Section 1, lines 560--576 and 597--598):
  `Papers.arxiv_2605_22674.not_hasVitaliCaratheodoryInfty_completedVolume_real`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_singleton_completedVolume_real`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_completedVolume_real`,
  `Papers.arxiv_2605_22674.not_hasAlmostNoRectifiableCurvesInfty_completedVolume_real`,
  `Papers.arxiv_2605_22674.completedVolume_real_isOuterInftyCapacity_not_vitaliCaratheodory`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_22674

/-! ### Unified basic $C_\infty$-capacity and quasicontinuity properties -/

section BasicCapacityAndQuasicontinuity
variable {P : Type*} [MetricSpace P] [MeasurableSpace P]

/-- For any metric measure space $(P, \mu)$ with a complete, outer-regular measure $\mu$ that is
strictly positive on nonempty open sets:
(i) $C_\infty(G) = 1$ for every nonempty open set $G \subseteq P$;
(ii) every $C_\infty$-quasicontinuous function $u : P \to \mathrm{EReal}$ is continuous; and
(iii) for every set $E \subseteq P$, either $C_\infty(E) = 0$ or $C_\infty(E) = 1$. -/
theorem sobolevInftyCapacity_and_quasicontinuous_properties (μ : Measure P) [μ.IsComplete]
    [μ.OuterRegular] [μ.IsOpenPosMeasure] :
    (∀ G : Set P, IsOpen G → G.Nonempty → sobolevInftyCapacity μ G = 1) ∧
      (∀ u : P → EReal, IsQuasicontinuous μ u → Continuous u) ∧
      (∀ E : Set P, sobolevInftyCapacity μ E = 0 ∨ sobolevInftyCapacity μ E = 1) :=
  ⟨fun _ hGo hne ↦ sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ hGo hne,
    fun _ hu ↦ hu.continuous,
    sobolevInftyCapacity_eq_zero_or_one μ⟩

end BasicCapacityAndQuasicontinuity

/-! ### General implication diagram and compact counterexample spaces -/

section QuasicontinuityDiagram

/-- On any metric measure space $(P, \mu)$ with a complete, outer-regular measure $\mu$ positive on
nonempty open sets, the general implications `(A) → (B)`, `(A) → (F)`, and `(F) → (G)` hold:
if every $u \in N^{1,\infty}(\mathcal{P})$ is quasicontinuous, then $C_\infty$ is an outer capacity
and every $u \in N^{1,\infty}(\mathcal{P})$ has a quasicontinuous representative; and if every
$u \in N^{1,\infty}(\mathcal{P})$ has a quasicontinuous representative, then every
$u \in N^{1,\infty}(\mathcal{P})$ is weakly quasicontinuous. -/
theorem quasicontinuity_diagram_implications {P : Type*} [MetricSpace P] [MeasurableSpace P]
    (μ : Measure P) [μ.IsComplete] [μ.OuterRegular] [μ.IsOpenPosMeasure] :
    (AllNewtonianQuasicontinuous μ → IsOuterInftyCapacity μ) ∧
      (AllNewtonianQuasicontinuous μ → AllNewtonianHaveQuasicontinuousRepr μ) ∧
      (AllNewtonianHaveQuasicontinuousRepr μ → AllNewtonianWeaklyQuasicontinuous μ) :=
  ⟨AllNewtonianQuasicontinuous.isOuterInftyCapacity,
    AllNewtonianQuasicontinuous.allNewtonianHaveQuasicontinuousRepr,
    AllNewtonianHaveQuasicontinuousRepr.allNewtonianWeaklyQuasicontinuous⟩

/-- The compact metric measure space `(DyadicSeqSpace, dyadicVCMeasure)` satisfies all standing
metric-measure assumptions, the Vitali--Carathéodory property for $L^\infty$, and the outer-capacity
property (B), while failing properties (A), (F), and (G); in particular `(B) ⇏ (A)`, `(B) ⇏ (F)`,
and `(B) ⇏ (G)` even when the Vitali--Carathéodory property holds. -/
theorem exists_compact_isOuterInftyCapacity_not_quasicontinuous_not_weakly :
    Nonempty DyadicSeqSpace ∧
      CompactSpace DyadicSeqSpace ∧
      OpensMeasurableSpace DyadicSeqSpace ∧
      dyadicVCMeasure.IsComplete ∧
      dyadicVCMeasure.OuterRegular ∧
      dyadicVCMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls dyadicVCMeasure ∧
      HasVitaliCaratheodoryInfty dyadicVCMeasure ∧
      IsOuterInftyCapacity dyadicVCMeasure ∧
      ¬ AllNewtonianQuasicontinuous dyadicVCMeasure ∧
      ¬ AllNewtonianHaveQuasicontinuousRepr dyadicVCMeasure ∧
      ¬ AllNewtonianWeaklyQuasicontinuous dyadicVCMeasure :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hasVitaliCaratheodoryInfty_dyadicVCMeasure, isOuterInftyCapacity_dyadicVCMeasure,
    not_allNewtonianQuasicontinuous_dyadicVCMeasure,
    not_allNewtonianHaveQuasicontinuousRepr_dyadicVCMeasure,
    not_allNewtonianWeaklyQuasicontinuous_dyadicVCMeasure⟩

/-- The compact metric measure space `(DyadicSeqSpace, puncturedDyadicMeasure)` satisfies all
standing metric-measure assumptions and weak quasicontinuity (G), while failing the
Vitali--Carathéodory property together with outer capacity (B), quasicontinuous representatives (F),
and quasicontinuity (A); in particular `(G) ⇏ (B)`, `(G) ⇏ (F)`, and `(G) ⇏ (A)`. -/
theorem exists_compact_weaklyQuasicontinuous_not_outer_not_repr :
    Nonempty DyadicSeqSpace ∧
      CompactSpace DyadicSeqSpace ∧
      OpensMeasurableSpace DyadicSeqSpace ∧
      puncturedDyadicMeasure.IsComplete ∧
      puncturedDyadicMeasure.OuterRegular ∧
      puncturedDyadicMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls puncturedDyadicMeasure ∧
      ¬ HasVitaliCaratheodoryInfty puncturedDyadicMeasure ∧
      AllNewtonianWeaklyQuasicontinuous puncturedDyadicMeasure ∧
      ¬ IsOuterInftyCapacity puncturedDyadicMeasure ∧
      ¬ AllNewtonianHaveQuasicontinuousRepr puncturedDyadicMeasure ∧
      ¬ AllNewtonianQuasicontinuous puncturedDyadicMeasure :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_hasVitaliCaratheodoryInfty_puncturedDyadicMeasure,
    allNewtonianWeaklyQuasicontinuous_puncturedDyadicMeasure,
    not_isOuterInftyCapacity_puncturedDyadicMeasure,
    not_allNewtonianHaveQuasicontinuousRepr_puncturedDyadicMeasure,
    not_allNewtonianQuasicontinuous_puncturedDyadicMeasure⟩

/-- The compact metric measure space `(TwoLimitDyadicSpace, twoLimitDyadicMeasure)` satisfies all
standing metric-measure assumptions while failing the Vitali--Carathéodory property and all four
properties (A), (B), (F), and (G) simultaneously. -/
theorem exists_compact_all_four_properties_fail :
    Nonempty TwoLimitDyadicSpace ∧
      CompactSpace TwoLimitDyadicSpace ∧
      OpensMeasurableSpace TwoLimitDyadicSpace ∧
      twoLimitDyadicMeasure.IsComplete ∧
      twoLimitDyadicMeasure.OuterRegular ∧
      twoLimitDyadicMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls twoLimitDyadicMeasure ∧
      ¬ HasVitaliCaratheodoryInfty twoLimitDyadicMeasure ∧
      ¬ AllNewtonianQuasicontinuous twoLimitDyadicMeasure ∧
      ¬ IsOuterInftyCapacity twoLimitDyadicMeasure ∧
      ¬ AllNewtonianHaveQuasicontinuousRepr twoLimitDyadicMeasure ∧
      ¬ AllNewtonianWeaklyQuasicontinuous twoLimitDyadicMeasure :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_hasVitaliCaratheodoryInfty_twoLimitDyadicMeasure,
    not_allNewtonianQuasicontinuous_twoLimitDyadicMeasure,
    not_isOuterInftyCapacity_twoLimitDyadicMeasure,
    not_allNewtonianHaveQuasicontinuousRepr_twoLimitDyadicMeasure,
    not_allNewtonianWeaklyQuasicontinuous_twoLimitDyadicMeasure⟩

end QuasicontinuityDiagram

/-! ### Vitali--Carathéodory main theorem, discrete witnesses, and dyadic counterexample -/

section VitaliCaratheodoryMainTheorem

/-- On any metric space $P$ with Borel-measurable open sets and a measure $\mu$ strictly positive on
nonempty open sets, if $L^\infty(\mathcal{P})$ has the Vitali--Carathéodory property, then
$C_\infty$ is an outer capacity (property (B) holds) and the three quasicontinuity properties (A),
(F), and (G) are pairwise equivalent. -/
theorem vitaliCaratheodory_isOuter_and_quasicontinuity_equiv {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] (μ : Measure P) [μ.IsOpenPosMeasure]
    (hvc : HasVitaliCaratheodoryInfty μ) :
    IsOuterInftyCapacity μ ∧
      (AllNewtonianQuasicontinuous μ ↔ AllNewtonianHaveQuasicontinuousRepr μ) ∧
      (AllNewtonianHaveQuasicontinuousRepr μ ↔ AllNewtonianWeaklyQuasicontinuous μ) :=
  ⟨hvc.isOuterInftyCapacity,
    hvc.allNewtonianQuasicontinuous_iff_repr,
    hvc.allNewtonianHaveQuasicontinuousRepr_iff_weakly⟩

/-- Continuous real-valued functions are dense in $N^{1,\infty}$ on the compact discrete space
`(DiscretePairSpace, discretePairMeasure)`. -/
theorem isContinuousDenseInNewtonianInfty_discretePairMeasure :
    IsContinuousDenseInNewtonianInfty discretePairMeasure :=
  (hasAlmostNoRectifiableCurvesInfty_of_countable
    discretePairMeasure).isContinuousDenseInNewtonianInfty_iff_discreteTopology.mpr inferInstance

/-- Continuous real-valued functions are dense in $N^{1,\infty}$ on the countably infinite discrete
space `(WeightedNatSpace, weightedNatMeasure)`. -/
theorem isContinuousDenseInNewtonianInfty_weightedNatMeasure :
    IsContinuousDenseInNewtonianInfty weightedNatMeasure :=
  (hasAlmostNoRectifiableCurvesInfty_of_countable
    weightedNatMeasure).isContinuousDenseInNewtonianInfty_iff_discreteTopology.mpr inferInstance

/-- Both the nontrivial compact finite discrete space `(DiscretePairSpace, discretePairMeasure)` and
the countably infinite discrete space `(WeightedNatSpace, weightedNatMeasure)` satisfy all standing
metric-measure assumptions, the Vitali--Carathéodory property for $L^\infty$, outer capacity (B),
all three quasicontinuity properties (A), (F), and (G), and density of continuous functions in
$N^{1,\infty}$. -/
theorem exists_vitaliCaratheodory_all_quasicontinuity_hold :
    (Nontrivial DiscretePairSpace ∧
      CompactSpace DiscretePairSpace ∧
      DiscreteTopology DiscretePairSpace ∧
      OpensMeasurableSpace DiscretePairSpace ∧
      discretePairMeasure.IsComplete ∧
      discretePairMeasure.OuterRegular ∧
      discretePairMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls discretePairMeasure ∧
      HasVitaliCaratheodoryInfty discretePairMeasure ∧
      IsOuterInftyCapacity discretePairMeasure ∧
      AllNewtonianQuasicontinuous discretePairMeasure ∧
      AllNewtonianHaveQuasicontinuousRepr discretePairMeasure ∧
      AllNewtonianWeaklyQuasicontinuous discretePairMeasure ∧
      IsContinuousDenseInNewtonianInfty discretePairMeasure) ∧
    (Infinite WeightedNatSpace ∧
      DiscreteTopology WeightedNatSpace ∧
      OpensMeasurableSpace WeightedNatSpace ∧
      weightedNatMeasure.IsComplete ∧
      weightedNatMeasure.OuterRegular ∧
      weightedNatMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls weightedNatMeasure ∧
      HasVitaliCaratheodoryInfty weightedNatMeasure ∧
      IsOuterInftyCapacity weightedNatMeasure ∧
      AllNewtonianQuasicontinuous weightedNatMeasure ∧
      AllNewtonianHaveQuasicontinuousRepr weightedNatMeasure ∧
      AllNewtonianWeaklyQuasicontinuous weightedNatMeasure ∧
      IsContinuousDenseInNewtonianInfty weightedNatMeasure) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hasVitaliCaratheodoryInfty_discretePairMeasure,
      isOuterInftyCapacity_discretePairMeasure, allNewtonianQuasicontinuous_discretePairMeasure,
      allNewtonianHaveQuasicontinuousRepr_discretePairMeasure,
      allNewtonianWeaklyQuasicontinuous_discretePairMeasure,
      isContinuousDenseInNewtonianInfty_discretePairMeasure⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hasVitaliCaratheodoryInfty_weightedNatMeasure,
      isOuterInftyCapacity_weightedNatMeasure, allNewtonianQuasicontinuous_weightedNatMeasure,
      allNewtonianHaveQuasicontinuousRepr_weightedNatMeasure,
      allNewtonianWeaklyQuasicontinuous_weightedNatMeasure,
      isContinuousDenseInNewtonianInfty_weightedNatMeasure⟩⟩

/-- Continuous real-valued functions are not dense in $N^{1,\infty}$ on
`(DyadicSeqSpace, dyadicVCMeasure)`, witnessed by the uniform $1 / 2$ approximation gap for
`dyadicZeroIndicator`. -/
theorem not_isContinuousDenseInNewtonianInfty_dyadicVCMeasure :
    ¬ IsContinuousDenseInNewtonianInfty dyadicVCMeasure := by
  intro hdense
  obtain ⟨f, hf_cont, -, hf_lt⟩ :=
    hdense memNewtonianInfty_dyadicZeroIndicator (by norm_num : (0 : ℝ) < 1 / 4)
  have hge := not_continuous_approx_dyadicZeroIndicator f hf_cont
  have hlt : ENNReal.ofReal (1 / 4 : ℝ) < (1 / 2 : ℝ≥0∞) := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by norm_num)
  exact (hf_lt.trans hlt).not_ge hge

/-- Complete summary of the positive-point-mass dyadic space `(DyadicSeqSpace, dyadicVCMeasure)`:
all standing metric-measure assumptions, compactness, the Vitali--Carathéodory property, and outer
capacity (B) hold, whereas $\chi_{\{0\}} \in N^{1,\infty}$ is not weakly quasicontinuous, admits no
quasicontinuous representative, and stays at distance at least $1 / 2$ from every continuous
real-valued function, so properties (A), (F), (G), and density of continuous functions all fail. -/
theorem dyadicVC_example_complete :
    Nonempty DyadicSeqSpace ∧
      CompactSpace DyadicSeqSpace ∧
      OpensMeasurableSpace DyadicSeqSpace ∧
      dyadicVCMeasure.IsComplete ∧
      dyadicVCMeasure.OuterRegular ∧
      dyadicVCMeasure.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls dyadicVCMeasure ∧
      HasVitaliCaratheodoryInfty dyadicVCMeasure ∧
      IsOuterInftyCapacity dyadicVCMeasure ∧
      MemNewtonianInfty dyadicVCMeasure dyadicZeroIndicator ∧
      ¬ IsWeaklyQuasicontinuous dyadicVCMeasure dyadicZeroIndicator ∧
      ¬ (∃ v : DyadicSeqSpace → EReal,
          IsQuasicontinuous dyadicVCMeasure v ∧
            sobolevInftyCapacity dyadicVCMeasure {x | v x ≠ dyadicZeroIndicator x} = 0) ∧
      ¬ AllNewtonianQuasicontinuous dyadicVCMeasure ∧
      ¬ AllNewtonianHaveQuasicontinuousRepr dyadicVCMeasure ∧
      ¬ AllNewtonianWeaklyQuasicontinuous dyadicVCMeasure ∧
      (∀ f : DyadicSeqSpace → ℝ, Continuous f →
        (1 / 2 : ℝ≥0∞) ≤
          newtonianInftyNorm dyadicVCMeasure (fun x ↦ dyadicZeroIndicator x - (f x : EReal))) ∧
      ¬ IsContinuousDenseInNewtonianInfty dyadicVCMeasure :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hasVitaliCaratheodoryInfty_dyadicVCMeasure, isOuterInftyCapacity_dyadicVCMeasure,
    memNewtonianInfty_dyadicZeroIndicator, not_isWeaklyQuasicontinuous_dyadicZeroIndicator,
    not_exists_isQuasicontinuous_repr_dyadicZeroIndicator,
    not_allNewtonianQuasicontinuous_dyadicVCMeasure,
    not_allNewtonianHaveQuasicontinuousRepr_dyadicVCMeasure,
    not_allNewtonianWeaklyQuasicontinuous_dyadicVCMeasure,
    not_continuous_approx_dyadicZeroIndicator,
    not_isContinuousDenseInNewtonianInfty_dyadicVCMeasure⟩

end VitaliCaratheodoryMainTheorem

/-! ### Non-atomic continuum sharpness on $\mathbb{R}$ with completed Lebesgue measure -/

section CompletedVolumeRealSharpness

/-- On `NullMeasurableSpace ℝ (volume : Measure ℝ)` equipped with completed Lebesgue measure
`(volume : Measure ℝ).completion`, the Vitali--Carathéodory property for $L^\infty$ fails because
$\mathbb{R}$ is connected and nontrivial. -/
theorem not_hasVitaliCaratheodoryInfty_completedVolume_real :
    ¬ HasVitaliCaratheodoryInfty (volume : Measure ℝ).completion := by
  have : ConnectedSpace (NullMeasurableSpace ℝ (volume : Measure ℝ)) :=
    (inferInstance : ConnectedSpace ℝ)
  have : Nontrivial (NullMeasurableSpace ℝ (volume : Measure ℝ)) :=
    (inferInstance : Nontrivial ℝ)
  exact not_hasVitaliCaratheodoryInfty_of_connectedSpace (volume : Measure ℝ).completion

/-- On `NullMeasurableSpace ℝ (volume : Measure ℝ)` equipped with completed Lebesgue measure
`(volume : Measure ℝ).completion`, every singleton $\{x_0\}$ has Sobolev $C_\infty$-capacity equal
to $1$. -/
theorem sobolevInftyCapacity_singleton_completedVolume_real
    (x₀ : NullMeasurableSpace ℝ (volume : Measure ℝ)) :
    sobolevInftyCapacity (volume : Measure ℝ).completion {x₀} = 1 := by
  let μℝ := (volume : Measure ℝ).completion
  by_contra hne
  have hlt : sobolevInftyCapacity μℝ {x₀} < 1 :=
    lt_of_le_of_ne (sobolevInftyCapacity_le_one μℝ {x₀}) hne
  obtain ⟨B, hB_borel, _, hμB, hB_top⟩ :=
    exists_borel_null_curveELIntegral_top_of_sobolevInftyCapacity_lt_one hlt
  let a : ℝ := x₀
  let f : ℝ → ℝ := fun t ↦ a + t
  let γ : ℝ → NullMeasurableSpace ℝ (volume : Measure ℝ) := f
  have hf_mono : MonotoneOn f (Icc 0 1) := fun _ _ _ _ hst ↦ by dsimp only [f]; linarith
  have hunit : HasUnitSpeedOn γ (Icc 0 1) := by
    intro s hs t ht
    rw [NNReal.coe_one, one_mul]
    change eVariationOn f (Icc 0 1 ∩ Icc s t) = ENNReal.ofReal (t - s)
    rw [hf_mono.eVariationOn_eq hs ht]
    dsimp only [f]
    ring_nf
  have hvar1 : eVariationOn γ (Icc 0 1) = 1 := by
    simpa [inter_self] using hunit (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hrect : Metric.IsRectifiableCurve γ :=
    ⟨hunit.lipschitzOnWith.continuousOn, by
      rw [BoundedVariationOn, hvar1]; exact ENNReal.one_ne_top⟩
  have h10 : γ 1 ≠ γ 0 := by
    change a + 1 ≠ a + 0
    linarith
  have hnc : IsNonconstRectifiableCurve γ :=
    IsRectifiableCurve.isNonconstRectifiableCurve_of_ne hrect h10
  have htoReal : (eVariationOn γ (Icc 0 1)).toReal = 1 := by simp [hvar1]
  have hv_id : ∀ s ∈ Icc (0 : ℝ) 1, variationOnFromTo γ (Icc 0 1) 0 s = s := fun s hs ↦ by
    simpa using (hasConstantSpeedOnWith_iff_variationOnFromTo_eq.mp hunit).2
      (left_mem_Icc.mpr zero_le_one) hs
  have hnp : EqOn γ (naturalParameterization γ (Icc 0 1) 0) (Icc 0 1) := by
    have hnp' := hrect.eqOn_naturalParameterization (g := γ) fun s hs ↦ by simp [hv_id s hs]
    rwa [htoReal] at hnp'
  have hγ0 : γ 0 ∈ ({x₀} : Set (NullMeasurableSpace ℝ (volume : Measure ℝ))) := by
    change a + 0 = a
    ring
  have htop := hB_top hnc (Or.inl hγ0)
  rw [curveELIntegral_indicator_top hB_borel hrect, htoReal] at htop
  have hsub : Icc (0 : ℝ) 1 ∩ naturalParameterization γ (Icc 0 1) 0 ⁻¹' B ⊆
      (fun s : ℝ ↦ a + s) ⁻¹' (B : Set ℝ) := fun s ⟨hs, hsB⟩ ↦ by
    have hγs : γ s ∈ B := (hnp hs).symm ▸ hsB
    exact hγs
  have hB_vol : (volume : Measure ℝ) (B : Set ℝ) = 0 := hμB
  have hpre_vol : (volume : Measure ℝ) ((fun s : ℝ ↦ a + s) ⁻¹' (B : Set ℝ)) = 0 := by
    rw [measure_preimage_add (volume : Measure ℝ) a (B : Set ℝ), hB_vol]
  have hinter_vol : volume (Icc (0 : ℝ) 1 ∩ naturalParameterization γ (Icc 0 1) 0 ⁻¹' B) = 0 :=
    measure_mono_null hsub hpre_vol
  rw [hinter_vol, mul_zero] at htop
  exact ENNReal.zero_ne_top htop

/-- On `NullMeasurableSpace ℝ (volume : Measure ℝ)` equipped with completed Lebesgue measure
`(volume : Measure ℝ).completion`, the Sobolev capacity $C_\infty$ is an outer capacity (property
(B) holds). -/
theorem isOuterInftyCapacity_completedVolume_real :
    IsOuterInftyCapacity (volume : Measure ℝ).completion :=
  isOuterInftyCapacity_iff_forall_singleton.mpr sobolevInftyCapacity_singleton_completedVolume_real

/-- `NullMeasurableSpace ℝ (volume : Measure ℝ)` equipped with completed Lebesgue measure
`(volume : Measure ℝ).completion` does not have $L^\infty$-almost no nonconstant rectifiable
curves. -/
theorem not_hasAlmostNoRectifiableCurvesInfty_completedVolume_real :
    ¬ HasAlmostNoRectifiableCurvesInfty (volume : Measure ℝ).completion := fun hnc ↦
  not_hasVitaliCaratheodoryInfty_completedVolume_real
    (hnc.hasVitaliCaratheodoryInfty_iff_isOuterInftyCapacity.mpr
      isOuterInftyCapacity_completedVolume_real)

/-- Sharpness summary on `NullMeasurableSpace ℝ (volume : Measure ℝ)` with completed Lebesgue
measure `(volume : Measure ℝ).completion`: all standing metric-measure assumptions hold, nonconstant
rectifiable curves are not $L^\infty$-negligible, and the Vitali--Carathéodory property fails, yet
every singleton has $C_\infty$-capacity $1$ and $C_\infty$ is an outer capacity (so outer capacity
does not imply the Vitali--Carathéodory property without the almost-no-curves hypothesis). -/
theorem completedVolume_real_isOuterInftyCapacity_not_vitaliCaratheodory :
    OpensMeasurableSpace (NullMeasurableSpace ℝ (volume : Measure ℝ)) ∧
      (volume : Measure ℝ).completion.IsComplete ∧
      (volume : Measure ℝ).completion.OuterRegular ∧
      (volume : Measure ℝ).completion.IsOpenPosMeasure ∧
      IsFiniteMeasureOnBalls (volume : Measure ℝ).completion ∧
      ¬ HasAlmostNoRectifiableCurvesInfty (volume : Measure ℝ).completion ∧
      ¬ HasVitaliCaratheodoryInfty (volume : Measure ℝ).completion ∧
      (∀ x₀ : NullMeasurableSpace ℝ (volume : Measure ℝ),
        sobolevInftyCapacity (volume : Measure ℝ).completion {x₀} = 1) ∧
      IsOuterInftyCapacity (volume : Measure ℝ).completion :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasAlmostNoRectifiableCurvesInfty_completedVolume_real,
    not_hasVitaliCaratheodoryInfty_completedVolume_real,
    sobolevInftyCapacity_singleton_completedVolume_real,
    isOuterInftyCapacity_completedVolume_real⟩

end CompletedVolumeRealSharpness

end Papers.arxiv_2605_22674
