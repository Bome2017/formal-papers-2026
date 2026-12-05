module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, Qingyin Ma, John
   Stachurski, "Monotone Mixing and Distribution Dynamics", arXiv:2609.33900,
   https://arxiv.org/abs/2609.33900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.Coupling.OrderedAffinity
public import PaperLib.Probability.Coupling.OrderedVariation
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Order.OrderClosed
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Setup, Weak Monotone Mixing, Straddle Points, and Monotone Mixing Condition

Formalization of the definitions and basic kernel/mixing equivalences from Sections 2, 3, and 4
(`\label{s:setup}`, `\label{s:main}`, `\label{s:mmc}`) of Takashi Kamihigashi, Qingyin Ma, and
John Stachurski, *Monotone Mixing and Distribution Dynamics* (`arXiv:2609.33900`), verified under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.33900».isLowerSet_Iic`, `Papers.«arxiv-2609.33900».isUpperSet_Ici`,
  `Papers.«arxiv-2609.33900».measurableSet_Icc_of_orderClosedTopology`,
  `Papers.«arxiv-2609.33900».kernelPushforward_diracProba`: order-interval measurability and
  iterated kernel pushforward identities on Dirac probability measures.
* `Papers.«arxiv-2609.33900».IsStationary`, `Papers.«arxiv-2609.33900».IsGloballyStable`,
  `Papers.«arxiv-2609.33900».isGloballyStable_iff_tendsto_totalOrderedVariation`: stationary
  distributions and global stability in Kolmogorov order distance (`\label{s:setup}`,
  `\eqref{eq:kol}`).
* `Papers.«arxiv-2609.33900».SatisfiesWMMCAt`, `Papers.«arxiv-2609.33900».SatisfiesWMMC`,
  `Papers.«arxiv-2609.33900».satisfiesWMMC_iff_exists_orderedAffinity_pos`: weak monotone mixing
  condition (`\label{s:main}`, `\eqref{eq:pd}`, `\eqref{eq:alf}`) and its equivalence with
  strictly positive ordered affinity between `P^n ⊤` and `P^n ⊥`.
* `Papers.«arxiv-2609.33900».IsStraddlePoint`, `Papers.«arxiv-2609.33900».SatisfiesMMC`,
  `Papers.«arxiv-2609.33900».satisfiesMMC_iff_exists_isStraddlePoint`: straddle points and the
  monotone mixing condition of Hopenhayn and Prescott (`\label{s:mmc}`, `\eqref{eq:mmc}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2609_33900

/-! ### Order-Interval Measurability and Iterated Kernel Identities -/

section Helpers

/-- Every principal lower interval `Set.Iic x` is a lower set. -/
theorem IsLowerSet.Iic {X : Type*} [Preorder X] (x : X) : IsLowerSet (Set.Iic x) :=
  fun _ _ hxy hx ↦ hxy.trans hx

/-- Every principal upper interval `Set.Ici x` is an upper set. -/
theorem IsUpperSet.Ici {X : Type*} [Preorder X] (x : X) : IsUpperSet (Set.Ici x) :=
  fun _ _ hxy hx ↦ hx.trans hxy

/-- In a Borel space endowed with a closed preorder, every principal lower interval `Set.Iic x`
is measurable. -/
theorem measurableSet_Iic_of_orderClosedTopology
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X] (x : X) :
    MeasurableSet (Set.Iic x) :=
  isClosed_Iic.measurableSet

/-- In a Borel space endowed with a closed preorder, every principal upper interval `Set.Ici x`
is measurable. -/
theorem measurableSet_Ici_of_orderClosedTopology
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X] (x : X) :
    MeasurableSet (Set.Ici x) :=
  isClosed_Ici.measurableSet

/-- In a Borel space endowed with a closed preorder, every closed order interval `Set.Icc a b`
is measurable. -/
theorem measurableSet_Icc_of_orderClosedTopology
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X] (a b : X) :
    MeasurableSet (Set.Icc a b) :=
  isClosed_Icc.measurableSet

/-- Pushing a Dirac probability measure `diracProba x` forward along a Markov kernel `κ`
recovers the kernel evaluation `kernelEval κ x`. -/
theorem kernelPushforward_diracProba_kernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] (x : X) :
    ProbabilityTheory.kernelPushforward κ (MeasureTheory.diracProba x) =
      ProbabilityTheory.kernelEval κ x := by
  ext s _
  rw [ProbabilityTheory.coe_kernelPushforward, ProbabilityTheory.coe_kernelEval]
  simp [MeasureTheory.diracProba, Measure.dirac_bind κ.measurable]

/-- Pushing a Dirac probability measure `diracProba x` forward along the `t`-th iterate `P ^ t`
of a Markov kernel `P` yields `kernelEval (P ^ t) x`. -/
theorem kernelPushforward_diracProba
    {X : Type*} [MeasurableSpace X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P]
    (t : ℕ) (x : X) :
    ProbabilityTheory.kernelPushforward (P ^ t) (MeasureTheory.diracProba x) =
      ProbabilityTheory.kernelEval (P ^ t) x :=
  kernelPushforward_diracProba_kernel (P ^ t) x

/-- At time `t = 0`, `kernelEval (P ^ 0) x` equals `diracProba x`. -/
theorem kernelEval_pow_zero
    {X : Type*} [MeasurableSpace X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P] (x : X) :
    ProbabilityTheory.kernelEval (P ^ 0) x = MeasureTheory.diracProba x := by
  ext s _
  simp [ProbabilityTheory.coe_kernelEval, MeasureTheory.diracProba, pow_zero, Kernel.one_def,
    Kernel.id_apply]

/-- At time `t = 0`, `kernelPushforward (P ^ 0) μ` equals `μ`. -/
theorem kernelPushforward_pow_zero
    {X : Type*} [MeasurableSpace X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P]
    (μ : MeasureTheory.ProbabilityMeasure X) :
    ProbabilityTheory.kernelPushforward (P ^ 0) μ = μ := by
  ext s _
  simp [ProbabilityTheory.coe_kernelPushforward, pow_zero, Kernel.one_def]

/-- Iterated kernel pushforward splits across additive time steps `m + n`. -/
theorem kernelPushforward_pow_add
    {X : Type*} [MeasurableSpace X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P]
    (m n : ℕ) (μ : MeasureTheory.ProbabilityMeasure X) :
    ProbabilityTheory.kernelPushforward (P ^ (m + n)) μ =
      ProbabilityTheory.kernelPushforward (P ^ m)
        (ProbabilityTheory.kernelPushforward (P ^ n) μ) := by
  ext s _
  simp only [ProbabilityTheory.coe_kernelPushforward, pow_add]
  have hbind : ((P ^ m * P ^ n : Kernel X X) ∘ₘ (μ : Measure X)) =
      ((P ^ m : Kernel X X) ∘ₘ ((P ^ n : Kernel X X) ∘ₘ (μ : Measure X))) :=
    (Measure.bind_bind (Kernel.aemeasurable _) (Kernel.aemeasurable _)).symm
  exact congrFun (congrArg DFunLike.coe hbind) s

/-- If `P` is a stochastically monotone Markov kernel and `x ≤ x'`, then `(P ^ t) x` is
stochastically dominated by `(P ^ t) x'`. -/
theorem isStochasticallyDominated_pow_of_le
    {X : Type*} [MeasurableSpace X] [Preorder X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P)
    (t : ℕ) {x x' : X} (hxx' : x ≤ x') :
    ProbabilityTheory.IsStochasticallyDominated ((P ^ t) x) ((P ^ t) x') :=
  (ProbabilityTheory.isStochasticallyMonotoneKernel_iff.1 (hP.pow t)) hxx'

end Helpers

/-! ### Stationary Distributions and Global Stability (Section 2) -/

section Setup

/-- A probability measure `μ` is **stationary** for a kernel `P` if `μ` is invariant under `P`,
i.e., `P ∘ₘ μ = μ`. -/
def IsStationary {X : Type*} [MeasurableSpace X]
    (P : ProbabilityTheory.Kernel X X) (μ : MeasureTheory.ProbabilityMeasure X) : Prop :=
  P.Invariant (μ : MeasureTheory.Measure X)

/-- Definitional unfolding of `IsStationary`. -/
theorem isStationary_def {X : Type*} [MeasurableSpace X]
    (P : ProbabilityTheory.Kernel X X) (μ : MeasureTheory.ProbabilityMeasure X) :
    IsStationary P μ = P.Invariant (μ : MeasureTheory.Measure X) :=
  rfl

/-- Characterization of `IsStationary` in terms of `Kernel.Invariant`. -/
@[simp, grind =]
theorem isStationary_iff {X : Type*} [MeasurableSpace X]
    {P : ProbabilityTheory.Kernel X X} {μ : MeasureTheory.ProbabilityMeasure X} :
    IsStationary P μ ↔ P.Invariant (μ : MeasureTheory.Measure X) :=
  Iff.rfl

/-- If `μ` is stationary for a Markov kernel `P`, then `kernelPushforward P μ = μ`. -/
theorem IsStationary.kernelPushforward_eq {X : Type*} [MeasurableSpace X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    {μ : MeasureTheory.ProbabilityMeasure X} (hμ : IsStationary P μ) :
    ProbabilityTheory.kernelPushforward P μ = μ := by
  ext s _
  simpa only [ProbabilityTheory.coe_kernelPushforward] using
    congrFun (congrArg DFunLike.coe hμ) s

/-- If `μ` is stationary for a Markov kernel `P`, then `kernelPushforward (P ^ t) μ = μ` for
every `t : ℕ`. -/
theorem IsStationary.kernelPushforward_pow_eq {X : Type*} [MeasurableSpace X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    {μ : MeasureTheory.ProbabilityMeasure X} (hμ : IsStationary P μ) (t : ℕ) :
    ProbabilityTheory.kernelPushforward (P ^ t) μ = μ := by
  ext s _
  simpa only [ProbabilityTheory.coe_kernelPushforward] using
    congrFun (congrArg DFunLike.coe (hμ.pow_comp t)) s

/-- A Markov kernel `P` on a preordered measurable space `X` is **globally stable** if it admits
a unique stationary probability measure `μStar` and `kolmogorovOrderDist (μ P^t) μStar → 0` as
`t → ∞` for every initial probability measure `μ`. -/
def IsGloballyStable {X : Type*} [MeasurableSpace X] [Preorder X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P] : Prop :=
  ∃! μStar : MeasureTheory.ProbabilityMeasure X,
    IsStationary P μStar ∧
    ∀ μ : MeasureTheory.ProbabilityMeasure X,
      Filter.Tendsto
        (fun t : ℕ ↦
          ProbabilityTheory.kolmogorovOrderDist
            (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar)
        Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsGloballyStable`. -/
theorem isGloballyStable_def {X : Type*} [MeasurableSpace X] [Preorder X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P] :
    IsGloballyStable P =
      ∃! μStar : MeasureTheory.ProbabilityMeasure X,
        IsStationary P μStar ∧
        ∀ μ : MeasureTheory.ProbabilityMeasure X,
          Filter.Tendsto
            (fun t : ℕ ↦
              ProbabilityTheory.kolmogorovOrderDist
                (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar)
            Filter.atTop (nhds 0) :=
  rfl

/-- On a compact metrizable order-closed poset, `IsGloballyStable P` is equivalent to the
existence of a unique stationary probability measure `μStar` toward which every trajectory
`kernelPushforward (P ^ t) μ` converges in `totalOrderedVariation`. -/
theorem isGloballyStable_iff_tendsto_totalOrderedVariation
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P] :
    IsGloballyStable P ↔
      ∃! μStar : MeasureTheory.ProbabilityMeasure X,
        IsStationary P μStar ∧
        ∀ μ : MeasureTheory.ProbabilityMeasure X,
          Filter.Tendsto
            (fun t : ℕ ↦
              ProbabilityTheory.totalOrderedVariation
                (ProbabilityTheory.kernelPushforward (P ^ t) μ) μStar)
            Filter.atTop (nhds 0) := by
  simp only [IsGloballyStable,
    ProbabilityTheory.tendsto_kolmogorovOrderDist_iff_tendsto_totalOrderedVariation]

end Setup

/-! ### Weak Monotone Mixing Condition (Section 3) -/

section WMMC

/-- A Markov kernel `P` on an order-bounded preordered measurable space satisfies the **weak
monotone mixing condition at horizon `n` and level `ε`** if `0 < ε` and `(P ^ n) ⊤` is
partially stochastically dominated by `(P ^ n) ⊥` at level `ε`. -/
def SatisfiesWMMCAt {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X)
    (n : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ProbabilityTheory.IsPartiallyDominatedAt ((P ^ n) ⊤) ((P ^ n) ⊥) ε

/-- Definitional unfolding of `SatisfiesWMMCAt`. -/
theorem satisfiesWMMCAt_def
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X)
    (n : ℕ) (ε : ℝ) :
    SatisfiesWMMCAt P n ε =
      (0 < ε ∧ ProbabilityTheory.IsPartiallyDominatedAt ((P ^ n) ⊤) ((P ^ n) ⊥) ε) :=
  rfl

/-- Characterization of `SatisfiesWMMCAt`. -/
@[simp, grind =]
theorem satisfiesWMMCAt_iff
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X}
    {n : ℕ} {ε : ℝ} :
    SatisfiesWMMCAt P n ε ↔
      0 < ε ∧ ProbabilityTheory.IsPartiallyDominatedAt ((P ^ n) ⊤) ((P ^ n) ⊥) ε :=
  Iff.rfl

/-- If `SatisfiesWMMCAt P n ε`, then `0 < ε`. -/
theorem SatisfiesWMMCAt.pos
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X}
    {n : ℕ} {ε : ℝ} (h : SatisfiesWMMCAt P n ε) :
    0 < ε :=
  h.1

/-- If `SatisfiesWMMCAt P n ε`, then `ε ≤ 1`. -/
theorem SatisfiesWMMCAt.le_one
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    {n : ℕ} {ε : ℝ} (h : SatisfiesWMMCAt P n ε) :
    ε ≤ 1 :=
  h.2.le_one

/-- Monotonicity of `SatisfiesWMMCAt` in the positive domination level `ε`. -/
theorem SatisfiesWMMCAt.mono_level
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X}
    {n : ℕ} {ε₁ ε₂ : ℝ} (h : SatisfiesWMMCAt P n ε₂) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    SatisfiesWMMCAt P n ε₁ :=
  ⟨hε₁, h.2.mono_level hε⟩

/-- If `SatisfiesWMMCAt P n ε`, then `ε ≤ orderedAffinity (kernelEval (P ^ n) ⊤)
(kernelEval (P ^ n) ⊥)`. -/
theorem SatisfiesWMMCAt.orderedAffinity_ge
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    {n : ℕ} {ε : ℝ} (h : SatisfiesWMMCAt P n ε) :
    ε ≤ ProbabilityTheory.orderedAffinity
      (ProbabilityTheory.kernelEval (P ^ n) ⊤)
      (ProbabilityTheory.kernelEval (P ^ n) ⊥) := by
  refine ProbabilityTheory.orderedAffinity_le_of_isPartiallyDominatedAt ?_
  simpa only [ProbabilityTheory.coe_kernelEval] using h.2

/-- On a compact metrizable order-closed poset with `⊥` and `⊤`, if `P` is stochastically
monotone and `SatisfiesWMMCAt P n ε`, then `ε ≤ orderedAffinity (kernelEval (P ^ n) x)
(kernelEval (P ^ n) x')` uniformly for all `x, x' : X`. -/
theorem SatisfiesWMMCAt.orderedAffinity_kernelEval_ge
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} [ProbabilityTheory.IsMarkovKernel P]
    (hP : ProbabilityTheory.IsStochasticallyMonotoneKernel P)
    {n : ℕ} {ε : ℝ} (h : SatisfiesWMMCAt P n ε) (x x' : X) :
    ε ≤ ProbabilityTheory.orderedAffinity
      (ProbabilityTheory.kernelEval (P ^ n) x)
      (ProbabilityTheory.kernelEval (P ^ n) x') := by
  have hx_top : ProbabilityTheory.IsStochasticallyDominated
      ((ProbabilityTheory.kernelEval (P ^ n) x : MeasureTheory.Measure X))
      ((ProbabilityTheory.kernelEval (P ^ n) ⊤ : MeasureTheory.Measure X)) := by
    simpa only [ProbabilityTheory.coe_kernelEval] using
      isStochasticallyDominated_pow_of_le hP n (le_top : x ≤ ⊤)
  have hbot_x' : ProbabilityTheory.IsStochasticallyDominated
      ((ProbabilityTheory.kernelEval (P ^ n) ⊥ : MeasureTheory.Measure X))
      ((ProbabilityTheory.kernelEval (P ^ n) x' : MeasureTheory.Measure X)) := by
    simpa only [ProbabilityTheory.coe_kernelEval] using
      isStochasticallyDominated_pow_of_le hP n (bot_le : ⊥ ≤ x')
  exact h.orderedAffinity_ge.trans
    (ProbabilityTheory.orderedAffinity_le_of_isStochasticallyDominated hx_top hbot_x')

/-- A Markov kernel `P` on an order-bounded preordered measurable space satisfies the **weak
monotone mixing condition** (WMMC) if there exist `n : ℕ` and `ε > 0` such that `(P ^ n) ⊤`
is partially stochastically dominated by `(P ^ n) ⊥` at level `ε`. -/
def SatisfiesWMMC {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X) : Prop :=
  ∃ (n : ℕ) (ε : ℝ), SatisfiesWMMCAt P n ε

/-- Definitional unfolding of `SatisfiesWMMC`. -/
theorem satisfiesWMMC_def
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X) :
    SatisfiesWMMC P = ∃ (n : ℕ) (ε : ℝ), SatisfiesWMMCAt P n ε :=
  rfl

/-- Characterization of `SatisfiesWMMC`. -/
@[simp, grind =]
theorem satisfiesWMMC_iff
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} :
    SatisfiesWMMC P ↔ ∃ (n : ℕ) (ε : ℝ), SatisfiesWMMCAt P n ε :=
  Iff.rfl

/-- On a compact metrizable order-closed poset with `⊥` and `⊤`, `SatisfiesWMMC P` holds if
and only if `0 < orderedAffinity (kernelEval (P ^ n) ⊤) (kernelEval (P ^ n) ⊥)` for some
`n : ℕ`. -/
theorem satisfiesWMMC_iff_exists_orderedAffinity_pos
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PartialOrder X] [OrderClosedTopology X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P] :
    SatisfiesWMMC P ↔
      ∃ n : ℕ,
        0 < ProbabilityTheory.orderedAffinity
          (ProbabilityTheory.kernelEval (P ^ n) ⊤)
          (ProbabilityTheory.kernelEval (P ^ n) ⊥) := by
  simp only [SatisfiesWMMC, SatisfiesWMMCAt, ProbabilityTheory.orderedAffinity_pos_iff,
    ProbabilityTheory.coe_kernelEval]

end WMMC

/-! ### Straddle Points and Monotone Mixing Condition (Section 4) -/

section MMC

/-- An element `s : X` is a **straddle point** for `(μ, ν)` if `μ [⊥, s] > 0` and
`ν [s, ⊤] > 0`. -/
def IsStraddlePoint {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (μ ν : MeasureTheory.ProbabilityMeasure X) (s : X) : Prop :=
  0 < (μ : MeasureTheory.Measure X) (Set.Icc ⊥ s) ∧
    0 < (ν : MeasureTheory.Measure X) (Set.Icc s ⊤)

/-- Definitional unfolding of `IsStraddlePoint`. -/
theorem isStraddlePoint_def
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (μ ν : MeasureTheory.ProbabilityMeasure X) (s : X) :
    IsStraddlePoint μ ν s =
      (0 < (μ : MeasureTheory.Measure X) (Set.Icc ⊥ s) ∧
        0 < (ν : MeasureTheory.Measure X) (Set.Icc s ⊤)) :=
  rfl

/-- Characterization of `IsStraddlePoint`. -/
@[simp, grind =]
theorem isStraddlePoint_iff
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {μ ν : MeasureTheory.ProbabilityMeasure X} {s : X} :
    IsStraddlePoint μ ν s ↔
      0 < (μ : MeasureTheory.Measure X) (Set.Icc ⊥ s) ∧
        0 < (ν : MeasureTheory.Measure X) (Set.Icc s ⊤) :=
  Iff.rfl

/-- A Markov kernel `P` on an order-bounded preordered measurable space satisfies the
**monotone mixing condition** (MMC) of Hopenhayn and Prescott if there exist `n : ℕ` and
`s : X` such that `(P ^ n) ⊥ [s, ⊤] > 0` and `(P ^ n) ⊤ [⊥, s] > 0`. -/
def SatisfiesMMC {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X) : Prop :=
  ∃ (n : ℕ) (s : X), 0 < (P ^ n) ⊥ (Set.Icc s ⊤) ∧ 0 < (P ^ n) ⊤ (Set.Icc ⊥ s)

/-- Definitional unfolding of `SatisfiesMMC`. -/
theorem satisfiesMMC_def
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X) :
    SatisfiesMMC P =
      ∃ (n : ℕ) (s : X), 0 < (P ^ n) ⊥ (Set.Icc s ⊤) ∧ 0 < (P ^ n) ⊤ (Set.Icc ⊥ s) :=
  rfl

/-- Characterization of `SatisfiesMMC`. -/
@[simp, grind =]
theorem satisfiesMMC_iff
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    {P : ProbabilityTheory.Kernel X X} :
    SatisfiesMMC P ↔
      ∃ (n : ℕ) (s : X), 0 < (P ^ n) ⊥ (Set.Icc s ⊤) ∧ 0 < (P ^ n) ⊤ (Set.Icc ⊥ s) :=
  Iff.rfl

/-- `SatisfiesMMC P` holds if and only if there exist `n : ℕ` and `s : X` such that `s` is a
straddle point for `(kernelEval (P ^ n) ⊤, kernelEval (P ^ n) ⊥)`. -/
theorem satisfiesMMC_iff_exists_isStraddlePoint
    {X : Type*} [MeasurableSpace X] [Preorder X] [OrderBot X] [OrderTop X]
    (P : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel P] :
    SatisfiesMMC P ↔
      ∃ (n : ℕ) (s : X),
        IsStraddlePoint
          (ProbabilityTheory.kernelEval (P ^ n) ⊤)
          (ProbabilityTheory.kernelEval (P ^ n) ⊥) s := by
  simp only [SatisfiesMMC, IsStraddlePoint, ProbabilityTheory.coe_kernelEval]
  exact ⟨fun ⟨n, s, h1, h2⟩ ↦ ⟨n, s, h2, h1⟩, fun ⟨n, s, h1, h2⟩ ↦ ⟨n, s, h2, h1⟩⟩

end MMC

end Papers.arxiv_2609_33900
