module

public import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
public import PaperLib.Optimization.Performative.Sensitivity
public import PaperLib.Optimization.Performative.Stability
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Problem Formulation, Robust Surrogates, and Regularity Definitions (`arXiv:2602.06730v2`)

Foundational problem definitions, coupling-based transport and ambiguity sets, primal DRO solution
concepts, Lagrangian robust surrogates, metric projections, regularity predicates, and
convergence/suboptimality constants for Siyi Wang, Zifan Wang, and Karl H. Johansson,
*Wasserstein Robust Performative Prediction via Lagrangian Relaxation* (`arXiv:2602.06730v2`).

The standard performative prediction notions (`performativeRisk`, `IsPerformativeStable`, and
`decoupledRisk`) and Wasserstein distribution-shift sensitivity (`IsEpsilonSensitive`) reuse the
canonical `PaperLib` definitions `Performative.performativeRisk`,
`Performative.IsPerformativeStableOn`, `Performative.decoupledRisk`, and
`Performative.IsEpsilonSensitive`.

## Main declarations

- **Standard performative prediction**:
  `Papers.arxiv_2602_06730.performativeRisk`,
  `Papers.arxiv_2602_06730.IsPerformativeOptimal`,
  `Papers.arxiv_2602_06730.IsPerformativeStable`, and the strict separation witness
  `Papers.arxiv_2602_06730.exists_performativeStable_not_optimal_and_optimal_not_stable`.
- **Supported probability measures, quadratic transport cost, and primal/Lagrangian DRO**:
  `Papers.arxiv_2602_06730.supportedProbMeasures`,
  `Papers.arxiv_2602_06730.nonempty_of_mem_supportedProbMeasures`,
  `Papers.arxiv_2602_06730.integrable_of_continuousOn_of_mem_supportedProbMeasures`,
  `Papers.arxiv_2602_06730.hasFiniteMoment_one_of_mem_supportedProbMeasures`,
  `Papers.arxiv_2602_06730.sqDistCost`,
  `Papers.arxiv_2602_06730.sqDistCost_le_diam_sq`,
  `Papers.arxiv_2602_06730.abs_sqDistCost_sub_left_le`,
  `Papers.arxiv_2602_06730.abs_sqDistCost_sub_right_le`,
  `Papers.arxiv_2602_06730.realTransportCost`,
  `Papers.arxiv_2602_06730.coupling_compl_prod_eq_zero`,
  `Papers.arxiv_2602_06730.bddBelow_coupling_integral_of_continuousOn`,
  `Papers.arxiv_2602_06730.realTransportCost_self_eq_zero`,
  `Papers.arxiv_2602_06730.ambiguityBall`,
  `Papers.arxiv_2602_06730.center_mem_ambiguityBall`,
  `Papers.arxiv_2602_06730.primalDroRisk`,
  `Papers.arxiv_2602_06730.IsPrimalDroOptimal`,
  `Papers.arxiv_2602_06730.IsPrimalDroStable`,
  `Papers.arxiv_2602_06730.lagrangianDroObj`.
- **Robust surrogate, adversarial perturbation, and equilibrium concepts**:
  `Papers.arxiv_2602_06730.robustSurrogate`,
  `Papers.arxiv_2602_06730.worstCaseSurrogate`,
  `Papers.arxiv_2602_06730.advPerturbation`,
  `Papers.arxiv_2602_06730.advPerturbation_mem_and_isMaxOn`,
  `Papers.arxiv_2602_06730.eq_advPerturbation_of_unique`,
  `Papers.arxiv_2602_06730.decoupledRisk`,
  `Papers.arxiv_2602_06730.IsRobustPerformativeOptimum`,
  `Papers.arxiv_2602_06730.IsRobustPerformativeStable`.
- **Convex metric projection**:
  `Papers.arxiv_2602_06730.projOn`,
  `Papers.arxiv_2602_06730.projOn_mem`,
  `Papers.arxiv_2602_06730.eq_projOn_iff_inner_le_zero`,
  `Papers.arxiv_2602_06730.inner_sub_projOn_le_zero`,
  `Papers.arxiv_2602_06730.projOn_eq_self_iff`,
  `Papers.arxiv_2602_06730.norm_projOn_sub_projOn_le`,
  `Papers.arxiv_2602_06730.projOn_sub_smul_eq_self_iff`.
- **Regularity assumptions, selectors, and explicit rate/suboptimality constants**:
  `Papers.arxiv_2602_06730.IsLossSmoothOn`,
  `Papers.arxiv_2602_06730.IsLossConcaveOn`,
  `Papers.arxiv_2602_06730.IsSurrogateConcaveOn`,
  `Papers.arxiv_2602_06730.IsPenaltyRegularOn`,
  `Papers.arxiv_2602_06730.IsApproxAdvSelector`,
  `Papers.arxiv_2602_06730.integrable_comp_selector_of_continuous`,
  `Papers.arxiv_2602_06730.phiLipThetaTheta`,
  `Papers.arxiv_2602_06730.phiLipThetaXi`,
  `Papers.arxiv_2602_06730.phiLipThetaZeta`,
  `Papers.arxiv_2602_06730.phiLipZetaTheta`,
  `Papers.arxiv_2602_06730.phiLipZetaXi`,
  `Papers.arxiv_2602_06730.surrogateLipThetaTheta`,
  `Papers.arxiv_2602_06730.surrogateLipThetaXi`,
  `Papers.arxiv_2602_06730.surrogateLipXi`,
  `Papers.arxiv_2602_06730.rrmRate`,
  `Papers.arxiv_2602_06730.rrmErrorBound`,
  `Papers.arxiv_2602_06730.rgdSmoothness`,
  `Papers.arxiv_2602_06730.rgdRate`,
  `Papers.arxiv_2602_06730.rgdErrorBound`.

## Source correspondence

Anchored to `{2prelim,3algorithm,3analysis}.tex`:

- `2prelim.tex`: `performativeRisk`, `IsPerformativeOptimal`,
  `IsPerformativeStable`, `exists_performativeStable_not_optimal_and_optimal_not_stable`.
- `2prelim.tex`:
  `supportedProbMeasures`, `realTransportCost`, `ambiguityBall`, `primalDroRisk`,
  `IsPrimalDroOptimal`, `IsPrimalDroStable`.
- `3algorithm.tex` and `3analysis.tex`:
  `lagrangianDroObj`, `sqDistCost`, `robustSurrogate`, `worstCaseSurrogate`, `advPerturbation`,
  `decoupledRisk`, `IsRobustPerformativeOptimum`, `IsRobustPerformativeStable`.
- `3algorithm.tex`: `projOn` and its
  variational, fixed-point, and non-expansiveness properties.
- `3algorithm.tex`
  and `3analysis.tex`: `IsLossSmoothOn`, `IsLossConcaveOn`,
  `IsSurrogateConcaveOn`, `IsPenaltyRegularOn`, `IsApproxAdvSelector`, and the paper constants
  `phiLipThetaTheta` through `rgdErrorBound`.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Standard performative prediction -/

section StandardPerformative

/-- The performative risk $\mathrm{PR}(\theta) = \int l(\theta, \xi) \, \mathrm{d}(P(\theta))(\xi)$
associated with a decision-dependent distribution map `P : E → Measure F` and loss function
`l : E → F → ℝ`. -/
noncomputable def performativeRisk {E F : Type*} [MeasurableSpace F]
    (P : E → Measure F) (l : E → F → ℝ) (θ : E) : ℝ :=
  Performative.performativeRisk P l θ

/-- Definitional unfolding of `performativeRisk`. -/
theorem performativeRisk_def {E F : Type*} [MeasurableSpace F]
    (P : E → Measure F) (l : E → F → ℝ) (θ : E) :
    performativeRisk P l θ = ∫ ξ, l θ ξ ∂(P θ) :=
  Performative.performativeRisk_apply P l θ

/-- Simp evaluation of `performativeRisk` at a parameter `θ`. -/
@[simp, grind =]
theorem performativeRisk_apply {E F : Type*} [MeasurableSpace F]
    (P : E → Measure F) (l : E → F → ℝ) (θ : E) :
    performativeRisk P l θ = ∫ ξ, l θ ξ ∂(P θ) :=
  Performative.performativeRisk_apply P l θ

/-- A decision `θ_po` is performatively optimal on `Θ` if `θ_po ∈ Θ` and `θ_po` minimizes
`performativeRisk P l` over `Θ`. -/
def IsPerformativeOptimal {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (P : E → Measure F) (l : E → F → ℝ) (θ_po : E) : Prop :=
  θ_po ∈ Θ ∧ IsMinOn (performativeRisk P l) Θ θ_po

/-- Definitional unfolding of `IsPerformativeOptimal`. -/
theorem isPerformativeOptimal_def {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (P : E → Measure F) (l : E → F → ℝ) (θ_po : E) :
    IsPerformativeOptimal Θ P l θ_po ↔ θ_po ∈ Θ ∧ IsMinOn (performativeRisk P l) Θ θ_po :=
  Iff.rfl

/-- Characterization of `IsPerformativeOptimal`. -/
@[simp, grind =]
theorem isPerformativeOptimal_iff {E F : Type*} [MeasurableSpace F]
    {Θ : Set E} {P : E → Measure F} {l : E → F → ℝ} {θ_po : E} :
    IsPerformativeOptimal Θ P l θ_po ↔ θ_po ∈ Θ ∧ IsMinOn (performativeRisk P l) Θ θ_po :=
  Iff.rfl

/-- A decision `θ_ps` is performatively stable on `Θ` if `θ_ps ∈ Θ` and `θ_ps` minimizes the
expected loss `θ ↦ ∫ ξ, l θ ξ ∂(P θ_ps)` under the fixed distribution `P θ_ps` it induces. -/
def IsPerformativeStable {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (P : E → Measure F) (l : E → F → ℝ) (θ_ps : E) : Prop :=
  Performative.IsPerformativeStableOn Θ P l θ_ps

/-- Definitional unfolding of `IsPerformativeStable`. -/
theorem isPerformativeStable_def {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (P : E → Measure F) (l : E → F → ℝ) (θ_ps : E) :
    IsPerformativeStable Θ P l θ_ps ↔
      θ_ps ∈ Θ ∧ IsMinOn (fun θ ↦ ∫ ξ, l θ ξ ∂(P θ_ps)) Θ θ_ps := by
  simp [IsPerformativeStable, Performative.isPerformativeStableOn_iff,
    Performative.decoupledRisk_apply]

/-- Characterization of `IsPerformativeStable`. -/
@[simp, grind =]
theorem isPerformativeStable_iff {E F : Type*} [MeasurableSpace F]
    {Θ : Set E} {P : E → Measure F} {l : E → F → ℝ} {θ_ps : E} :
    IsPerformativeStable Θ P l θ_ps ↔
      θ_ps ∈ Θ ∧ IsMinOn (fun θ ↦ ∫ ξ, l θ ξ ∂(P θ_ps)) Θ θ_ps := by
  simp [IsPerformativeStable, Performative.isPerformativeStableOn_iff,
    Performative.decoupledRisk_apply]

/-- **Non-coincidence of performative stability and performative optimality**: there exist a
decision-dependent distribution map `P : ℝ → Measure ℝ`, a smooth convex loss `l : ℝ → ℝ → ℝ`, a
performatively stable point `θ_ps` that is not performatively optimal, and a performatively optimal
point `θ_po` that is not performatively stable. -/
theorem exists_performativeStable_not_optimal_and_optimal_not_stable :
    ∃ (P : ℝ → Measure ℝ) (l : ℝ → ℝ → ℝ) (θ_ps θ_po : ℝ),
      IsPerformativeStable Set.univ P l θ_ps ∧
      ¬ IsPerformativeOptimal Set.univ P l θ_ps ∧
      IsPerformativeOptimal Set.univ P l θ_po ∧
      ¬ IsPerformativeStable Set.univ P l θ_po := by
  refine ⟨fun θ : ℝ ↦ Measure.dirac θ,
    fun θ ξ : ℝ ↦ (θ - (1 / 2 : ℝ) * ξ - 1) ^ 2 + 4 * ξ ^ 2, 2, 2 / 17, ?_, ?_, ?_, ?_⟩
  · rw [isPerformativeStable_iff]
    refine ⟨mem_univ _, isMinOn_iff.mpr fun θ _ ↦ ?_⟩
    simp only [integral_dirac]
    nlinarith [sq_nonneg (θ - 2)]
  · intro hopt
    have hle := isMinOn_iff.mp hopt.2 (2 / 17 : ℝ) (mem_univ _)
    simp only [performativeRisk_apply, integral_dirac] at hle
    norm_num at hle
  · refine ⟨mem_univ _, isMinOn_iff.mpr fun θ _ ↦ ?_⟩
    simp only [performativeRisk_apply, integral_dirac]
    nlinarith [sq_nonneg ((17 : ℝ) * θ - 2)]
  · intro hstab
    rw [isPerformativeStable_iff] at hstab
    have hle := isMinOn_iff.mp hstab.2 (18 / 17 : ℝ) (mem_univ _)
    simp only [integral_dirac] at hle
    norm_num at hle

end StandardPerformative

/-! ### Supported probability distributions and coupling transport -/

section SupportedProbMeasures

/-- The set $\mathcal{D}(\Xi)$ of probability measures on `F` giving zero outer measure to `Ξᶜ`. -/
def supportedProbMeasures {F : Type*} [MeasurableSpace F] (Ξ : Set F) : Set (Measure F) :=
  {μ | IsProbabilityMeasure μ ∧ μ Ξᶜ = 0}

/-- Definitional unfolding of `supportedProbMeasures`. -/
theorem supportedProbMeasures_def {F : Type*} [MeasurableSpace F] (Ξ : Set F) :
    supportedProbMeasures Ξ = {μ | IsProbabilityMeasure μ ∧ μ Ξᶜ = 0} := by
  rfl

/-- Membership characterization for `supportedProbMeasures`. -/
@[simp, grind =]
theorem mem_supportedProbMeasures_iff {F : Type*} [MeasurableSpace F] {Ξ : Set F} {μ : Measure F} :
    μ ∈ supportedProbMeasures Ξ ↔ IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 :=
  Iff.rfl

/-- Every measure in `supportedProbMeasures Ξ` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_supportedProbMeasures {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} {μ : Measure F} (hμ : μ ∈ supportedProbMeasures Ξ) :
    IsProbabilityMeasure μ :=
  hμ.1

/-- Every measure in `supportedProbMeasures Ξ` assigns zero measure to `Ξᶜ`. -/
theorem compl_measure_eq_zero_of_mem_supportedProbMeasures {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} {μ : Measure F} (hμ : μ ∈ supportedProbMeasures Ξ) :
    μ Ξᶜ = 0 :=
  hμ.2

/-- Every measure in `supportedProbMeasures Ξ` is concentrated almost everywhere on `Ξ`. -/
theorem ae_mem_of_mem_supportedProbMeasures {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} {μ : Measure F} (hμ : μ ∈ supportedProbMeasures Ξ) :
    ∀ᵐ ξ ∂μ, ξ ∈ Ξ :=
  mem_ae_iff.mpr hμ.2

/-- If `supportedProbMeasures Ξ` contains a measure `μ`, then `Ξ` is nonempty. -/
theorem nonempty_of_mem_supportedProbMeasures {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} {μ : Measure F} (hμ : μ ∈ supportedProbMeasures Ξ) :
    Ξ.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hzero : μ Set.univ = 0 := by simpa [hne] using hμ.2
  exact one_ne_zero (measure_univ (μ := μ).symm.trans hzero)

/-- For a measurable set `Ξ` and any point `x ∈ Ξ`, the Dirac measure at `x` belongs to
`supportedProbMeasures Ξ`. -/
theorem dirac_mem_supportedProbMeasures {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} (hΞ : MeasurableSet Ξ) {x : F} (hx : x ∈ Ξ) :
    Measure.dirac x ∈ supportedProbMeasures Ξ := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_⟩
  rw [Measure.dirac_apply' x hΞ.compl]
  simp [hx]

/-- Pushing forward a measure `μ ∈ supportedProbMeasures Ξ` along a measurable map `T : F → F`
that maps `Ξ` into `Ξ` yields a measure in `supportedProbMeasures Ξ` when `Ξ` is measurable. -/
theorem map_mem_supportedProbMeasures {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} (hΞ : MeasurableSet Ξ) {T : F → F} (hT : Measurable T)
    (hTΞ : ∀ x ∈ Ξ, T x ∈ Ξ) {μ : Measure F} (hμ : μ ∈ supportedProbMeasures Ξ) :
    μ.map T ∈ supportedProbMeasures Ξ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_apply hT hΞ.compl]
  have hsub : T ⁻¹' Ξᶜ ⊆ Ξᶜ := fun x hx hxΞ ↦ hx (hTΞ x hxΞ)
  exact measure_mono_null hsub hμ.2

/-- Any function `g : F → G` into a normed group that is continuous on a compact measurable set `Ξ`
is Bochner integrable against every `μ ∈ supportedProbMeasures Ξ`. -/
theorem integrable_of_continuousOn_of_mem_supportedProbMeasures' {F G : Type*}
    [MeasurableSpace F] [TopologicalSpace F] [OpensMeasurableSpace F] [NormedAddCommGroup G]
    {Ξ : Set F} {μ : Measure F} {g : F → G}
    (hΞ : IsCompact Ξ) (hΞm : MeasurableSet Ξ) (hg : ContinuousOn g Ξ)
    (hμ : μ ∈ supportedProbMeasures Ξ) :
    Integrable g μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hint : IntegrableOn g Ξ μ := hg.integrableOn_compact' hΞ hΞm
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_of_mem_supportedProbMeasures hμ)]
    at hint

/-- On a Hausdorff space with measurable open sets, any function `g : F → G` into a normed group
that is continuous on a compact set `Ξ` is Bochner integrable against every
`μ ∈ supportedProbMeasures Ξ`. -/
theorem integrable_of_continuousOn_of_mem_supportedProbMeasures {F G : Type*}
    [MeasurableSpace F] [TopologicalSpace F] [OpensMeasurableSpace F] [T2Space F]
    [NormedAddCommGroup G] {Ξ : Set F} {μ : Measure F} {g : F → G}
    (hΞ : IsCompact Ξ) (hg : ContinuousOn g Ξ) (hμ : μ ∈ supportedProbMeasures Ξ) :
    Integrable g μ :=
  integrable_of_continuousOn_of_mem_supportedProbMeasures' hΞ hΞ.isClosed.measurableSet hg hμ

/-- On a Hausdorff space with measurable open sets, any function `g : F → G` into a normed group
that is continuous on a compact set `Ξ` is almost everywhere strongly measurable with respect to
every `μ ∈ supportedProbMeasures Ξ`. -/
theorem aestronglyMeasurable_of_continuousOn_of_mem_supportedProbMeasures {F G : Type*}
    [MeasurableSpace F] [TopologicalSpace F] [OpensMeasurableSpace F] [T2Space F]
    [NormedAddCommGroup G] {Ξ : Set F} {μ : Measure F} {g : F → G}
    (hΞ : IsCompact Ξ) (hg : ContinuousOn g Ξ) (hμ : μ ∈ supportedProbMeasures Ξ) :
    AEStronglyMeasurable g μ :=
  (integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ hg hμ).aestronglyMeasurable

/-- Every measure in `supportedProbMeasures Ξ` on a bounded subset `Ξ` of a pseudometric space has
finite `1`-moment. -/
theorem hasFiniteMoment_one_of_mem_supportedProbMeasures {F : Type*}
    [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {Ξ : Set F} {μ : Measure F} (hΞ : Bornology.IsBounded Ξ)
    (hμ : μ ∈ supportedProbMeasures Ξ) :
    TauCeti.HasFiniteMoment 1 μ := by
  obtain ⟨x₀, _⟩ := nonempty_of_mem_supportedProbMeasures hμ
  have hprob : IsProbabilityMeasure μ := hμ.1
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΞ
    (ae_mem_of_mem_supportedProbMeasures hμ)

end SupportedProbMeasures

section SqDistCost

/-- The squared-norm transportation cost $c(\xi, \zeta) = \|\xi - \zeta\|^2$. -/
def sqDistCost {F : Type*} [SeminormedAddCommGroup F] (ξ ζ : F) : ℝ :=
  ‖ξ - ζ‖ ^ 2

/-- Definitional unfolding of `sqDistCost`. -/
theorem sqDistCost_def {F : Type*} [SeminormedAddCommGroup F] (ξ ζ : F) :
    sqDistCost ξ ζ = ‖ξ - ζ‖ ^ 2 := by
  rfl

/-- Simp evaluation of `sqDistCost`. -/
@[simp, grind =]
theorem sqDistCost_apply {F : Type*} [SeminormedAddCommGroup F] (ξ ζ : F) :
    sqDistCost ξ ζ = ‖ξ - ζ‖ ^ 2 := by
  rfl

/-- `sqDistCost` vanishes on the diagonal. -/
theorem sqDistCost_self {F : Type*} [SeminormedAddCommGroup F] (ξ : F) :
    sqDistCost ξ ξ = 0 := by
  simp

/-- `sqDistCost` is symmetric. -/
theorem sqDistCost_comm {F : Type*} [SeminormedAddCommGroup F] (ξ ζ : F) :
    sqDistCost ξ ζ = sqDistCost ζ ξ := by
  simp only [sqDistCost_apply, norm_sub_rev]

/-- `sqDistCost` is everywhere nonnegative. -/
theorem sqDistCost_nonneg {F : Type*} [SeminormedAddCommGroup F] (ξ ζ : F) :
    0 ≤ sqDistCost ξ ζ :=
  sq_nonneg _

/-- Joint continuity of `sqDistCost` on `F × F`. -/
theorem continuous_sqDistCost {F : Type*} [SeminormedAddCommGroup F] :
    Continuous (fun z : F × F ↦ sqDistCost z.1 z.2) := by
  simp only [sqDistCost_apply]
  exact (continuous_fst.sub continuous_snd).norm.pow 2

/-- On a bounded set `Ξ`, `sqDistCost ξ ζ ≤ Metric.diam Ξ ^ 2` for all `ξ, ζ ∈ Ξ`. -/
theorem sqDistCost_le_diam_sq {F : Type*} [SeminormedAddCommGroup F] {Ξ : Set F}
    (hΞ : Bornology.IsBounded Ξ) {ξ ζ : F} (hξ : ξ ∈ Ξ) (hζ : ζ ∈ Ξ) :
    sqDistCost ξ ζ ≤ Metric.diam Ξ ^ 2 := by
  rw [sqDistCost_apply, ← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hΞ hξ hζ) 2

/-- Lipschitz bound of `sqDistCost` in its first argument on a bounded set `Ξ`:
`|sqDistCost ξ ζ - sqDistCost ξ' ζ| ≤ 2 * Metric.diam Ξ * ‖ξ - ξ'‖`. -/
theorem abs_sqDistCost_sub_left_le {F : Type*} [SeminormedAddCommGroup F] {Ξ : Set F}
    (hΞ : Bornology.IsBounded Ξ) {ξ ξ' ζ : F} (hξ : ξ ∈ Ξ) (hξ' : ξ' ∈ Ξ) (hζ : ζ ∈ Ξ) :
    |sqDistCost ξ ζ - sqDistCost ξ' ζ| ≤ 2 * Metric.diam Ξ * ‖ξ - ξ'‖ := by
  simp only [sqDistCost_apply]
  have hdiff : |‖ξ - ζ‖ - ‖ξ' - ζ‖| ≤ ‖ξ - ξ'‖ := by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (ξ - ζ) (ξ' - ζ)
  have hd₁ : ‖ξ - ζ‖ ≤ Metric.diam Ξ := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΞ hξ hζ
  have hd₂ : ‖ξ' - ζ‖ ≤ Metric.diam Ξ := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΞ hξ' hζ
  have hsum_nonneg : 0 ≤ ‖ξ - ζ‖ + ‖ξ' - ζ‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    |‖ξ - ζ‖ ^ 2 - ‖ξ' - ζ‖ ^ 2|
        = |(‖ξ - ζ‖ - ‖ξ' - ζ‖) * (‖ξ - ζ‖ + ‖ξ' - ζ‖)| := by ring_nf
    _ = |‖ξ - ζ‖ - ‖ξ' - ζ‖| * (‖ξ - ζ‖ + ‖ξ' - ζ‖) := by
        rw [abs_mul, abs_of_nonneg hsum_nonneg]
    _ ≤ ‖ξ - ξ'‖ * (2 * Metric.diam Ξ) :=
        mul_le_mul hdiff (by linarith) hsum_nonneg (norm_nonneg _)
    _ = 2 * Metric.diam Ξ * ‖ξ - ξ'‖ := mul_comm _ _

/-- Lipschitz bound of `sqDistCost` in its second argument on a bounded set `Ξ`:
`|sqDistCost ξ ζ - sqDistCost ξ ζ'| ≤ 2 * Metric.diam Ξ * ‖ζ - ζ'‖`. -/
theorem abs_sqDistCost_sub_right_le {F : Type*} [SeminormedAddCommGroup F] {Ξ : Set F}
    (hΞ : Bornology.IsBounded Ξ) {ξ ζ ζ' : F} (hξ : ξ ∈ Ξ) (hζ : ζ ∈ Ξ) (hζ' : ζ' ∈ Ξ) :
    |sqDistCost ξ ζ - sqDistCost ξ ζ'| ≤ 2 * Metric.diam Ξ * ‖ζ - ζ'‖ := by
  rw [sqDistCost_comm ξ ζ, sqDistCost_comm ξ ζ']
  exact abs_sqDistCost_sub_left_le hΞ hζ hζ' hξ

end SqDistCost

section RealTransportCost

/-- Real-valued Kantorovich optimal transport cost
$\mathrm{W}(P, Q) = \inf_{\pi \in \Gamma(P, Q)} \int c(z_1, z_2) \, \mathrm{d}\pi(z)$. -/
noncomputable def realTransportCost {F : Type*} [MeasurableSpace F]
    (c : F → F → ℝ) (P Q : Measure F) : ℝ :=
  sInf ((fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P Q})

/-- Definitional unfolding of `realTransportCost`. -/
theorem realTransportCost_def {F : Type*} [MeasurableSpace F]
    (c : F → F → ℝ) (P Q : Measure F) :
    realTransportCost c P Q =
      sInf ((fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) ''
        {π | TauCeti.IsCoupling π P Q}) := by
  rfl

/-- Any coupling `π` of `P, Q ∈ supportedProbMeasures Ξ` concentrates almost everywhere on
`Ξ ×ˢ Ξ`. -/
theorem ae_mem_prod_of_isCoupling {F : Type*} [MeasurableSpace F] {Ξ : Set F}
    {P Q : Measure F} {π : Measure (F × F)}
    (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hπ : TauCeti.IsCoupling π P Q) :
    ∀ᵐ z ∂π, z.1 ∈ Ξ ∧ z.2 ∈ Ξ := by
  filter_upwards [
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_of_mem_supportedProbMeasures hP),
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_of_mem_supportedProbMeasures hQ)]
    with z hz₁ hz₂
  exact ⟨hz₁, hz₂⟩

/-- Any coupling `π` of `P, Q ∈ supportedProbMeasures Ξ` is a probability measure assigning zero
outer measure to `(Ξ ×ˢ Ξ)ᶜ` (so `π ∈ supportedProbMeasures (Ξ ×ˢ Ξ)`). -/
theorem coupling_compl_prod_eq_zero {F : Type*} [MeasurableSpace F] {Ξ : Set F}
    {P Q : Measure F} {π : Measure (F × F)}
    (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hπ : TauCeti.IsCoupling π P Q) :
    IsProbabilityMeasure π ∧ π (Ξ ×ˢ Ξ)ᶜ = 0 := by
  have hprobP : IsProbabilityMeasure P := hP.1
  exact ⟨hπ.isProbabilityMeasure, mem_ae_iff.mp (ae_mem_prod_of_isCoupling hP hQ hπ)⟩

/-- Any coupling `π` of `P, Q ∈ supportedProbMeasures Ξ` belongs to
`supportedProbMeasures (Ξ ×ˢ Ξ)`. -/
theorem coupling_mem_supportedProbMeasures_prod {F : Type*} [MeasurableSpace F] {Ξ : Set F}
    {P Q : Measure F} {π : Measure (F × F)}
    (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hπ : TauCeti.IsCoupling π P Q) :
    π ∈ supportedProbMeasures (Ξ ×ˢ Ξ) :=
  coupling_compl_prod_eq_zero hP hQ hπ

/-- On a second-countable Hausdorff space with measurable open sets, a cost continuous on `Ξ ×ˢ Ξ`
for compact `Ξ` is Bochner integrable against every coupling of `P, Q ∈ supportedProbMeasures Ξ`. -/
theorem integrable_coupling_of_continuousOn {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
    [OpensMeasurableSpace F] [T2Space F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F} {π : Measure (F × F)}
    (hΞ : IsCompact Ξ) (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hπ : TauCeti.IsCoupling π P Q) :
    Integrable (fun z : F × F ↦ c z.1 z.2) π :=
  integrable_of_continuousOn_of_mem_supportedProbMeasures (hΞ.prod hΞ) hc
    (coupling_mem_supportedProbMeasures_prod hP hQ hπ)

/-- When `Ξ` is compact, `P, Q ∈ supportedProbMeasures Ξ`, and `c` is continuous on `Ξ ×ˢ Ξ`, the
set of coupling transport integrals is both `Nonempty` (witnessed by `P.prod Q`) and `BddBelow`. -/
theorem bddBelow_coupling_integral_of_continuousOn {F : Type*} [MeasurableSpace F]
    [TopologicalSpace F] {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ)) :
    ((fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P Q}).Nonempty ∧
      BddBelow
        ((fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P Q}) := by
  have hprobP : IsProbabilityMeasure P := hP.1
  have hprobQ : IsProbabilityMeasure Q := hQ.1
  refine ⟨⟨∫ z, c z.1 z.2 ∂(P.prod Q), P.prod Q, TauCeti.isCoupling_prod P Q, rfl⟩, ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hP
  obtain ⟨z₀, _, hmin⟩ := (hΞ.prod hΞ).exists_isMinOn ⟨(ξ₀, ξ₀), hξ₀, hξ₀⟩ hc
  refine ⟨min (c z₀.1 z₀.2) 0, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  by_cases hint : Integrable (fun z : F × F ↦ c z.1 z.2) π
  · have hprobπ : IsProbabilityMeasure π := (coupling_compl_prod_eq_zero hP hQ hπ).1
    have hae : ∀ᵐ z ∂π, min (c z₀.1 z₀.2) 0 ≤ c z.1 z.2 :=
      (ae_mem_prod_of_isCoupling hP hQ hπ).mono fun z hz ↦
        (min_le_left _ _).trans (isMinOn_iff.mp hmin z hz)
    calc
      min (c z₀.1 z₀.2) 0 = ∫ _, min (c z₀.1 z₀.2) 0 ∂π := by
        rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ z, c z.1 z.2 ∂π := integral_mono_ae (integrable_const _) hint hae
  · dsimp only
    rw [integral_undef hint]
    exact min_le_right _ _

/-- Upper bound on `realTransportCost c P Q` by the transport integral of any coupling `π` when
`Ξ` is compact, `P, Q ∈ supportedProbMeasures Ξ`, and `c` is continuous on `Ξ ×ˢ Ξ`. -/
theorem realTransportCost_le_integral_of_isCoupling {F : Type*} [MeasurableSpace F]
    [TopologicalSpace F] {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F} {π : Measure (F × F)}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hπ : TauCeti.IsCoupling π P Q) :
    realTransportCost c P Q ≤ ∫ z, c z.1 z.2 ∂π := by
  rw [realTransportCost_def]
  exact csInf_le (bddBelow_coupling_integral_of_continuousOn hΞ hP hQ hc).2 ⟨π, hπ, rfl⟩

/-- Universal lower-bound characterization of `realTransportCost c P Q` when `Ξ` is compact,
`P, Q ∈ supportedProbMeasures Ξ`, and `c` is continuous on `Ξ ×ˢ Ξ`. -/
theorem le_realTransportCost_iff {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
    {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F} {b : ℝ}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ)) :
    b ≤ realTransportCost c P Q ↔
      ∀ π : Measure (F × F), TauCeti.IsCoupling π P Q → b ≤ ∫ z, c z.1 z.2 ∂π := by
  rw [realTransportCost_def,
    le_csInf_iff (bddBelow_coupling_integral_of_continuousOn hΞ hP hQ hc).2
      (bddBelow_coupling_integral_of_continuousOn hΞ hP hQ hc).1]
  exact ⟨fun h π hπ ↦ h _ ⟨π, hπ, rfl⟩, by rintro h _ ⟨π, hπ, rfl⟩; exact h π hπ⟩

/-- When `c` is nonnegative on `Ξ ×ˢ Ξ` and vanishes on the diagonal of `Ξ`, the self-transport
cost `realTransportCost c P P` of any `P ∈ supportedProbMeasures Ξ` vanishes on a space with
measurable diagonal. -/
theorem realTransportCost_self_eq_zero {F : Type*} [MeasurableSpace F] [MeasurableEq F]
    {Ξ : Set F} {c : F → F → ℝ} {P : Measure F}
    (hP : P ∈ supportedProbMeasures Ξ)
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ)
    (hc_diag : ∀ ξ ∈ Ξ, c ξ ξ = 0) :
    realTransportCost c P P = 0 := by
  rw [realTransportCost_def]
  have hdiag_coup : TauCeti.IsCoupling P.diagonalCoupling P P :=
    Measure.isCoupling_diagonalCoupling P
  have hae_eq : ∀ᵐ z ∂P.diagonalCoupling, z.1 = z.2 := by
    rw [ae_iff]
    have hset : {z : F × F | z.1 ≠ z.2} = (Set.diagonal F)ᶜ := by
      ext z; simp
    rw [hset, Measure.diagonalCoupling_apply P measurableSet_diagonal.compl]
    simp
  have hae_zero : (fun z : F × F ↦ c z.1 z.2) =ᵐ[P.diagonalCoupling] 0 := by
    filter_upwards [ae_mem_prod_of_isCoupling hP hP hdiag_coup, hae_eq] with z hz hzeq
    simp [hzeq, hc_diag z.2 hz.2]
  have hint_zero : ∫ z, c z.1 z.2 ∂P.diagonalCoupling = 0 := integral_eq_zero_of_ae hae_zero
  have hmem : (0 : ℝ) ∈
      (fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P P} :=
    ⟨P.diagonalCoupling, hdiag_coup, hint_zero⟩
  have hlb : ∀ y ∈ (fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P P},
      0 ≤ y := by
    rintro _ ⟨π, hπ, rfl⟩
    exact integral_nonneg_of_ae <|
      (ae_mem_prod_of_isCoupling hP hP hπ).mono fun z hz ↦ hc_nonneg z.1 hz.1 z.2 hz.2
  exact IsLeast.csInf_eq ⟨hmem, hlb⟩

/-- Variant of `realTransportCost_self_eq_zero` assuming joint measurability of `c` instead of
`[MeasurableEq F]`. -/
theorem realTransportCost_self_eq_zero_of_measurable {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} {c : F → F → ℝ} {P : Measure F}
    (hP : P ∈ supportedProbMeasures Ξ)
    (hc_meas : Measurable fun z : F × F ↦ c z.1 z.2)
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ)
    (hc_diag : ∀ ξ ∈ Ξ, c ξ ξ = 0) :
    realTransportCost c P P = 0 := by
  rw [realTransportCost_def]
  have hdiag_coup : TauCeti.IsCoupling P.diagonalCoupling P P :=
    Measure.isCoupling_diagonalCoupling P
  have hint_zero : ∫ z, c z.1 z.2 ∂P.diagonalCoupling = 0 := by
    rw [← (Measure.measurePreserving_diagonal P).map_eq,
      integral_map (Measure.measurePreserving_diagonal P).measurable.aemeasurable
        hc_meas.aestronglyMeasurable]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_of_mem_supportedProbMeasures hP] with x hx
    exact hc_diag x hx
  have hmem : (0 : ℝ) ∈
      (fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P P} :=
    ⟨P.diagonalCoupling, hdiag_coup, hint_zero⟩
  have hlb : ∀ y ∈ (fun π : Measure (F × F) ↦ ∫ z, c z.1 z.2 ∂π) '' {π | TauCeti.IsCoupling π P P},
      0 ≤ y := by
    rintro _ ⟨π, hπ, rfl⟩
    exact integral_nonneg_of_ae <|
      (ae_mem_prod_of_isCoupling hP hP hπ).mono fun z hz ↦ hc_nonneg z.1 hz.1 z.2 hz.2
  exact IsLeast.csInf_eq ⟨hmem, hlb⟩

/-- The Wasserstein ambiguity ball
$\mathcal{B}_\rho(Q) = \{P \in \mathcal{D}(\Xi) : \mathrm{W}(P, Q) \le \rho\}$ of radius `ρ`
centered at `Q`. -/
def ambiguityBall {F : Type*} [MeasurableSpace F]
    (Ξ : Set F) (c : F → F → ℝ) (ρ : ℝ) (Q : Measure F) : Set (Measure F) :=
  {P ∈ supportedProbMeasures Ξ | realTransportCost c P Q ≤ ρ}

/-- Definitional unfolding of `ambiguityBall`. -/
theorem ambiguityBall_def {F : Type*} [MeasurableSpace F]
    (Ξ : Set F) (c : F → F → ℝ) (ρ : ℝ) (Q : Measure F) :
    ambiguityBall Ξ c ρ Q = {P ∈ supportedProbMeasures Ξ | realTransportCost c P Q ≤ ρ} := by
  rfl

/-- Membership characterization for `ambiguityBall`. -/
@[simp, grind =]
theorem mem_ambiguityBall_iff {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} {c : F → F → ℝ} {ρ : ℝ} {Q P : Measure F} :
    P ∈ ambiguityBall Ξ c ρ Q ↔ P ∈ supportedProbMeasures Ξ ∧ realTransportCost c P Q ≤ ρ :=
  Iff.rfl

/-- For `0 ≤ ρ` and a nonnegative cost vanishing on the diagonal of `Ξ`, the center distribution
`Q ∈ supportedProbMeasures Ξ` lies in `ambiguityBall Ξ c ρ Q`. -/
theorem center_mem_ambiguityBall {F : Type*} [MeasurableSpace F] [MeasurableEq F]
    {Ξ : Set F} {c : F → F → ℝ} {ρ : ℝ} {Q : Measure F}
    (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ)
    (hc_diag : ∀ ξ ∈ Ξ, c ξ ξ = 0)
    (hρ : 0 ≤ ρ) :
    Q ∈ ambiguityBall Ξ c ρ Q :=
  ⟨hQ, (realTransportCost_self_eq_zero hQ hc_nonneg hc_diag).trans_le hρ⟩

/-- The primal distributionally robust performative risk
$\sup_{P \in \mathcal{B}_{\rho(\theta)}(\hat{P}(\theta))} \int l(\theta, \xi) \, \mathrm{d}P(\xi)$.
-/
noncomputable def primalDroRisk {E F : Type*} [MeasurableSpace F]
    (Ξ : Set F) (c : F → F → ℝ) (ρ : E → ℝ) (P_hat : E → Measure F) (l : E → F → ℝ)
    (θ : E) : ℝ :=
  sSup ((fun P : Measure F ↦ ∫ ξ, l θ ξ ∂P) '' ambiguityBall Ξ c (ρ θ) (P_hat θ))

/-- Definitional unfolding of `primalDroRisk`. -/
theorem primalDroRisk_def {E F : Type*} [MeasurableSpace F]
    (Ξ : Set F) (c : F → F → ℝ) (ρ : E → ℝ) (P_hat : E → Measure F) (l : E → F → ℝ)
    (θ : E) :
    primalDroRisk Ξ c ρ P_hat l θ =
      sSup ((fun P : Measure F ↦ ∫ ξ, l θ ξ ∂P) '' ambiguityBall Ξ c (ρ θ) (P_hat θ)) := by
  rfl

/-- A decision `θ_po` is distributionally robust performative optimal on `Θ` if `θ_po ∈ Θ` and
minimizes `primalDroRisk Ξ c ρ P_hat l` over `Θ`. -/
def IsPrimalDroOptimal {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (c : F → F → ℝ) (ρ : E → ℝ) (P_hat : E → Measure F)
    (l : E → F → ℝ) (θ_po : E) : Prop :=
  θ_po ∈ Θ ∧ IsMinOn (primalDroRisk Ξ c ρ P_hat l) Θ θ_po

/-- Definitional unfolding of `IsPrimalDroOptimal`. -/
theorem isPrimalDroOptimal_def {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (c : F → F → ℝ) (ρ : E → ℝ) (P_hat : E → Measure F)
    (l : E → F → ℝ) (θ_po : E) :
    IsPrimalDroOptimal Θ Ξ c ρ P_hat l θ_po ↔
      θ_po ∈ Θ ∧ IsMinOn (primalDroRisk Ξ c ρ P_hat l) Θ θ_po :=
  Iff.rfl

/-- Characterization of `IsPrimalDroOptimal`. -/
@[simp, grind =]
theorem isPrimalDroOptimal_iff {E F : Type*} [MeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {c : F → F → ℝ} {ρ : E → ℝ} {P_hat : E → Measure F}
    {l : E → F → ℝ} {θ_po : E} :
    IsPrimalDroOptimal Θ Ξ c ρ P_hat l θ_po ↔
      θ_po ∈ Θ ∧ IsMinOn (primalDroRisk Ξ c ρ P_hat l) Θ θ_po :=
  Iff.rfl

/-- A decision `θ_ps` is a distributionally robust performative stable point on `Θ` for the
primal ambiguity ball if `θ_ps ∈ Θ` and `θ_ps` minimizes the worst-case expected loss over
`ambiguityBall Ξ c (ρ θ_ps) (P_hat θ_ps)` on `Θ`. -/
def IsPrimalDroStable {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (c : F → F → ℝ) (ρ : E → ℝ) (P_hat : E → Measure F)
    (l : E → F → ℝ) (θ_ps : E) : Prop :=
  θ_ps ∈ Θ ∧
    IsMinOn
      (fun θ ↦ sSup ((fun P : Measure F ↦ ∫ ξ, l θ ξ ∂P) ''
        ambiguityBall Ξ c (ρ θ_ps) (P_hat θ_ps)))
      Θ θ_ps

/-- Definitional unfolding of `IsPrimalDroStable`. -/
theorem isPrimalDroStable_def {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (c : F → F → ℝ) (ρ : E → ℝ) (P_hat : E → Measure F)
    (l : E → F → ℝ) (θ_ps : E) :
    IsPrimalDroStable Θ Ξ c ρ P_hat l θ_ps ↔
      θ_ps ∈ Θ ∧
        IsMinOn
          (fun θ ↦ sSup ((fun P : Measure F ↦ ∫ ξ, l θ ξ ∂P) ''
            ambiguityBall Ξ c (ρ θ_ps) (P_hat θ_ps)))
          Θ θ_ps :=
  Iff.rfl

/-- Characterization of `IsPrimalDroStable`. -/
@[simp, grind =]
theorem isPrimalDroStable_iff {E F : Type*} [MeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {c : F → F → ℝ} {ρ : E → ℝ} {P_hat : E → Measure F}
    {l : E → F → ℝ} {θ_ps : E} :
    IsPrimalDroStable Θ Ξ c ρ P_hat l θ_ps ↔
      θ_ps ∈ Θ ∧
        IsMinOn
          (fun θ ↦ sSup ((fun P : Measure F ↦ ∫ ξ, l θ ξ ∂P) ''
            ambiguityBall Ξ c (ρ θ_ps) (P_hat θ_ps)))
          Θ θ_ps :=
  Iff.rfl

/-- The Lagrangian-relaxed distributionally robust performative objective
$\sup_{P \in \mathcal{D}(\Xi)} \left\{\int l(\theta, \xi) \, \mathrm{d}P(\xi)
  - \lambda(\theta)\,\mathrm{W}(P, \hat{P}(\theta))\right\}$. -/
noncomputable def lagrangianDroObj {E F : Type*} [MeasurableSpace F]
    (Ξ : Set F) (c : F → F → ℝ) (lam : E → ℝ) (P_hat : E → Measure F) (l : E → F → ℝ)
    (θ : E) : ℝ :=
  sSup ((fun P : Measure F ↦ (∫ ξ, l θ ξ ∂P) - lam θ * realTransportCost c P (P_hat θ)) ''
    supportedProbMeasures Ξ)

/-- Definitional unfolding of `lagrangianDroObj`. -/
theorem lagrangianDroObj_def {E F : Type*} [MeasurableSpace F]
    (Ξ : Set F) (c : F → F → ℝ) (lam : E → ℝ) (P_hat : E → Measure F) (l : E → F → ℝ)
    (θ : E) :
    lagrangianDroObj Ξ c lam P_hat l θ =
      sSup ((fun P : Measure F ↦ (∫ ξ, l θ ξ ∂P) - lam θ * realTransportCost c P (P_hat θ)) ''
        supportedProbMeasures Ξ) := by
  rfl

end RealTransportCost

/-! ### Robust surrogate, adversarial perturbation, and equilibrium solution concepts -/

section RobustSurrogate

/-- The pointwise robust surrogate $\phi(\theta, \xi, \zeta) = l(\theta, \zeta)
- \lambda(\theta)\,c(\xi, \zeta)$. -/
noncomputable def robustSurrogate {E F : Type*}
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (θ : E) (ξ ζ : F) : ℝ :=
  l θ ζ - lam θ * c ξ ζ

/-- Definitional unfolding of `robustSurrogate`. -/
theorem robustSurrogate_def {E F : Type*}
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (θ : E) (ξ ζ : F) :
    robustSurrogate l lam c θ ξ ζ = l θ ζ - lam θ * c ξ ζ := by
  rfl

/-- Simp evaluation of `robustSurrogate`. -/
@[simp, grind =]
theorem robustSurrogate_apply {E F : Type*}
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (θ : E) (ξ ζ : F) :
    robustSurrogate l lam c θ ξ ζ = l θ ζ - lam θ * c ξ ζ := by
  rfl

/-- The worst-case surrogate $f(\theta, \xi) = \sup_{\zeta \in \Xi} \phi(\theta, \xi, \zeta)$. -/
noncomputable def worstCaseSurrogate {E F : Type*}
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (θ : E) (ξ : F) : ℝ :=
  sSup ((fun ζ ↦ robustSurrogate l lam c θ ξ ζ) '' Ξ)

/-- Definitional unfolding of `worstCaseSurrogate`. -/
theorem worstCaseSurrogate_def {E F : Type*}
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (θ : E) (ξ : F) :
    worstCaseSurrogate l lam c Ξ θ ξ = sSup ((fun ζ ↦ robustSurrogate l lam c θ ξ ζ) '' Ξ) := by
  rfl

/-- An adversarial perturbation $\zeta^\ast(\theta, \xi) \in \arg\max_{\zeta \in \Xi}
\phi(\theta, \xi, \zeta)$, selecting a maximizer on `Ξ` when one exists and defaulting to `0`
otherwise. -/
noncomputable def advPerturbation {E F : Type*} [Zero F]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (θ : E) (ξ : F) : F :=
  @dite F (∃ ζ ∈ Ξ, IsMaxOn (robustSurrogate l lam c θ ξ) Ξ ζ) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `advPerturbation`. -/
theorem advPerturbation_def {E F : Type*} [Zero F]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (θ : E) (ξ : F) :
    advPerturbation l lam c Ξ θ ξ =
      @dite F (∃ ζ ∈ Ξ, IsMaxOn (robustSurrogate l lam c θ ξ) Ξ ζ) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- When `Ξ` is nonempty and compact and `ζ ↦ robustSurrogate l lam c θ ξ ζ` is continuous on `Ξ`,
`advPerturbation l lam c Ξ θ ξ` belongs to `Ξ`, maximizes `robustSurrogate l lam c θ ξ` on `Ξ`, and
attains `worstCaseSurrogate l lam c Ξ θ ξ`. -/
theorem advPerturbation_mem_and_isMaxOn {E F : Type*} [TopologicalSpace F] [Zero F]
    {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ} {Ξ : Set F} {θ : E} {ξ : F}
    (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hcont : ContinuousOn (robustSurrogate l lam c θ ξ) Ξ) :
    advPerturbation l lam c Ξ θ ξ ∈ Ξ ∧
      IsMaxOn (robustSurrogate l lam c θ ξ) Ξ (advPerturbation l lam c Ξ θ ξ) ∧
      worstCaseSurrogate l lam c Ξ θ ξ =
        robustSurrogate l lam c θ ξ (advPerturbation l lam c Ξ θ ξ) := by
  have hex : ∃ ζ ∈ Ξ, IsMaxOn (robustSurrogate l lam c θ ξ) Ξ ζ :=
    hΞ.exists_isMaxOn hΞne hcont
  have hmem : advPerturbation l lam c Ξ θ ξ ∈ Ξ := by
    simp only [advPerturbation_def, hex, ↓reduceDIte]
    exact hex.choose_spec.1
  have hmax : IsMaxOn (robustSurrogate l lam c θ ξ) Ξ (advPerturbation l lam c Ξ θ ξ) := by
    simp only [advPerturbation_def, hex, ↓reduceDIte]
    exact hex.choose_spec.2
  refine ⟨hmem, hmax, ?_⟩
  rw [worstCaseSurrogate_def]
  refine IsGreatest.csSup_eq ⟨⟨_, hmem, rfl⟩, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  exact isMaxOn_iff.mp hmax ζ hζ

/-- Uniqueness characterization of `advPerturbation`: if `robustSurrogate l lam c θ ξ` has a unique
maximizer on `Ξ`, then `ζ = advPerturbation l lam c Ξ θ ξ` if and only if `ζ ∈ Ξ` and `ζ` maximizes
`robustSurrogate l lam c θ ξ` on `Ξ`. -/
theorem eq_advPerturbation_of_unique {E F : Type*} [Zero F]
    {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ} {Ξ : Set F} {θ : E} {ξ ζ : F}
    (huniq : ∃! z, z ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam c θ ξ) Ξ z) :
    ζ = advPerturbation l lam c Ξ θ ξ ↔
      ζ ∈ Ξ ∧ IsMaxOn (robustSurrogate l lam c θ ξ) Ξ ζ := by
  have hex : ∃ z ∈ Ξ, IsMaxOn (robustSurrogate l lam c θ ξ) Ξ z :=
    let ⟨z, hz, _⟩ := huniq
    ⟨z, hz.1, hz.2⟩
  have hadv : advPerturbation l lam c Ξ θ ξ ∈ Ξ ∧
      IsMaxOn (robustSurrogate l lam c θ ξ) Ξ (advPerturbation l lam c Ξ θ ξ) := by
    simp only [advPerturbation_def, hex, ↓reduceDIte]
    exact hex.choose_spec
  exact ⟨fun h ↦ h ▸ hadv, fun hζ ↦ huniq.unique hζ hadv⟩

/-- The decoupled robust performative risk
$\mathrm{DPR}(\theta, \theta') = \int f(\theta', \xi) \, \mathrm{d}(\hat{P}(\theta))(\xi)$. -/
noncomputable def decoupledRisk {E F : Type*} [MeasurableSpace F]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (P_hat : E → Measure F)
    (θ θ' : E) : ℝ :=
  Performative.decoupledRisk P_hat (worstCaseSurrogate l lam c Ξ) θ' θ

/-- Definitional unfolding of `decoupledRisk`. -/
theorem decoupledRisk_def {E F : Type*} [MeasurableSpace F]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (P_hat : E → Measure F)
    (θ θ' : E) :
    decoupledRisk l lam c Ξ P_hat θ θ' = ∫ ξ, worstCaseSurrogate l lam c Ξ θ' ξ ∂(P_hat θ) :=
  Performative.decoupledRisk_apply _ _ _ _

/-- Simp evaluation of `decoupledRisk`. -/
@[simp, grind =]
theorem decoupledRisk_apply {E F : Type*} [MeasurableSpace F]
    (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (Ξ : Set F) (P_hat : E → Measure F)
    (θ θ' : E) :
    decoupledRisk l lam c Ξ P_hat θ θ' = ∫ ξ, worstCaseSurrogate l lam c Ξ θ' ξ ∂(P_hat θ) :=
  Performative.decoupledRisk_apply _ _ _ _

/-- A parameter `θ_o` is a distributionally robust performative optimum on `Θ` if `θ_o ∈ Θ` and
`θ_o` minimizes `θ ↦ decoupledRisk l lam c Ξ P_hat θ θ` over `Θ`. -/
def IsRobustPerformativeOptimum {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (θ_o : E) : Prop :=
  θ_o ∈ Θ ∧ IsMinOn (fun θ ↦ decoupledRisk l lam c Ξ P_hat θ θ) Θ θ_o

/-- Definitional unfolding of `IsRobustPerformativeOptimum`. -/
theorem isRobustPerformativeOptimum_def {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (θ_o : E) :
    IsRobustPerformativeOptimum Θ Ξ l lam c P_hat θ_o ↔
      θ_o ∈ Θ ∧ IsMinOn (fun θ ↦ decoupledRisk l lam c Ξ P_hat θ θ) Θ θ_o :=
  Iff.rfl

/-- Characterization of `IsRobustPerformativeOptimum`. -/
@[simp, grind =]
theorem isRobustPerformativeOptimum_iff {E F : Type*} [MeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ}
    {P_hat : E → Measure F} {θ_o : E} :
    IsRobustPerformativeOptimum Θ Ξ l lam c P_hat θ_o ↔
      θ_o ∈ Θ ∧ IsMinOn (fun θ ↦ decoupledRisk l lam c Ξ P_hat θ θ) Θ θ_o :=
  Iff.rfl

/-- A parameter `θ_s` is a distributionally robust performative stable point on `Θ` if `θ_s ∈ Θ`
and `θ_s` minimizes `θ ↦ decoupledRisk l lam c Ξ P_hat θ_s θ` over `Θ`. -/
def IsRobustPerformativeStable {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (θ_s : E) : Prop :=
  θ_s ∈ Θ ∧ IsMinOn (fun θ ↦ decoupledRisk l lam c Ξ P_hat θ_s θ) Θ θ_s

/-- Definitional unfolding of `IsRobustPerformativeStable`. -/
theorem isRobustPerformativeStable_def {E F : Type*} [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ)
    (P_hat : E → Measure F) (θ_s : E) :
    IsRobustPerformativeStable Θ Ξ l lam c P_hat θ_s ↔
      θ_s ∈ Θ ∧ IsMinOn (fun θ ↦ decoupledRisk l lam c Ξ P_hat θ_s θ) Θ θ_s :=
  Iff.rfl

/-- Characterization of `IsRobustPerformativeStable`. -/
@[simp, grind =]
theorem isRobustPerformativeStable_iff {E F : Type*} [MeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ}
    {P_hat : E → Measure F} {θ_s : E} :
    IsRobustPerformativeStable Θ Ξ l lam c P_hat θ_s ↔
      θ_s ∈ Θ ∧ IsMinOn (fun θ ↦ decoupledRisk l lam c Ξ P_hat θ_s θ) Θ θ_s :=
  Iff.rfl

end RobustSurrogate

/-! ### Convex metric projection -/

section ProjOn

/-- Metric projection $\mathrm{Proj}_\Theta(x)$ onto a subset `Θ` of a normed space, defined via
`Convex.generalizedProj (fun z ↦ ‖z‖) Θ x`. -/
noncomputable def projOn {E : Type*} [NormedAddCommGroup E] (Θ : Set E) (x : E) : E :=
  Convex.generalizedProj (fun z : E ↦ ‖z‖) Θ x

/-- Definitional unfolding of `projOn`. -/
theorem projOn_def {E : Type*} [NormedAddCommGroup E] (Θ : Set E) (x : E) :
    projOn Θ x = Convex.generalizedProj (fun z : E ↦ ‖z‖) Θ x := by
  rfl

section HilbertProjOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Variational inequality characterization of `projOn Θ x` on a nonempty closed convex subset `Θ`
of a complete real inner product space: `p = projOn Θ x` if and only if `p ∈ Θ` and
`⟪x - p, y - p⟫_ℝ ≤ 0` for all `y ∈ Θ`. -/
theorem eq_projOn_iff_inner_le_zero {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) {x p : E} :
    p = projOn Θ x ↔ p ∈ Θ ∧ ∀ y ∈ Θ, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  rw [projOn_def]
  exact Convex.eq_generalizedProj_norm_iff_inner_le_zero hΘne hΘcl hΘconv

/-- On a nonempty closed convex subset `Θ` of a complete real inner product space, `projOn Θ x`
belongs to `Θ`. -/
theorem projOn_mem {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) (x : E) :
    projOn Θ x ∈ Θ :=
  ((eq_projOn_iff_inner_le_zero hΘne hΘcl hΘconv).mp rfl).1

/-- Obtuse-angle variational inequality for `projOn Θ x`: `⟪x - projOn Θ x, y - projOn Θ x⟫_ℝ ≤ 0`
for every `y ∈ Θ`. -/
theorem inner_sub_projOn_le_zero {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) (x : E) :
    ∀ y ∈ Θ, ⟪x - projOn Θ x, y - projOn Θ x⟫_ℝ ≤ 0 :=
  ((eq_projOn_iff_inner_le_zero hΘne hΘcl hΘconv).mp rfl).2

/-- Every point `x ∈ Θ` is fixed by `projOn Θ` when `Θ` is nonempty, closed, and convex. -/
theorem projOn_eq_self_of_mem {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) {x : E} (hx : x ∈ Θ) :
    projOn Θ x = x := by
  symm
  rw [eq_projOn_iff_inner_le_zero hΘne hΘcl hΘconv]
  refine ⟨hx, fun y _ ↦ ?_⟩
  simp

/-- Fixed-point characterization of `projOn Θ`: `projOn Θ x = x` if and only if `x ∈ Θ`. -/
theorem projOn_eq_self_iff {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) {x : E} :
    projOn Θ x = x ↔ x ∈ Θ :=
  ⟨fun h ↦ h ▸ projOn_mem hΘne hΘcl hΘconv x, projOn_eq_self_of_mem hΘne hΘcl hΘconv⟩

/-- **Non-expansiveness of convex metric projection**: on any nonempty closed convex subset `Θ` of
a complete real inner product space, `‖projOn Θ x - projOn Θ y‖ ≤ ‖x - y‖` for all `x, y : E`. -/
theorem norm_projOn_sub_projOn_le {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) (x y : E) :
    ‖projOn Θ x - projOn Θ y‖ ≤ ‖x - y‖ := by
  set px := projOn Θ x
  set py := projOn Θ y
  have hpx : px ∈ Θ := projOn_mem hΘne hΘcl hΘconv x
  have hpy : py ∈ Θ := projOn_mem hΘne hΘcl hΘconv y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 := inner_sub_projOn_le_zero hΘne hΘcl hΘconv x py hpy
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 := inner_sub_projOn_le_zero hΘne hΘcl hΘconv y px hpx
  have h1' : 0 ≤ ⟪x - px, px - py⟫_ℝ := by
    have hneg : py - px = -(px - py) := by abel
    rw [hneg, inner_neg_right] at h1
    linarith
  have hdiff : (x - px) - (y - py) = (x - y) - (px - py) := by abel
  have hsq : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫_ℝ := by
    have hsum : 0 ≤ ⟪(x - px) - (y - py), px - py⟫_ℝ := by
      rw [inner_sub_left]
      linarith
    rw [hdiff, inner_sub_left, real_inner_self_eq_norm_sq] at hsum
    linarith
  have hcs : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    hsq.trans (real_inner_le_norm (x - y) (px - py))
  by_cases hzero : ‖px - py‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    exact le_of_mul_le_mul_right (by linarith [sq ‖px - py‖]) hpos

/-- Projected-gradient fixed-point characterization: for `0 < η` and `θ ∈ Θ`,
`projOn Θ (θ - η • g) = θ` if and only if `0 ≤ ⟪g, y - θ⟫_ℝ` for every `y ∈ Θ`. -/
theorem projOn_sub_smul_eq_self_iff {Θ : Set E} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hΘconv : Convex ℝ Θ) {η : ℝ} (hη : 0 < η) {θ : E} (hθ : θ ∈ Θ) (g : E) :
    projOn Θ (θ - η • g) = θ ↔ ∀ y ∈ Θ, 0 ≤ ⟪g, y - θ⟫_ℝ := by
  rw [eq_comm, eq_projOn_iff_inner_le_zero hΘne hΘcl hΘconv]
  simp only [hθ, true_and, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact forall₂_congr fun _ _ ↦ mul_nonneg_iff_of_pos_left hη

end HilbertProjOn

end ProjOn

/-! ### Regularity predicates and paper constants -/

section LossSmoothOn

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Smoothness and cross-gradient Lipschitz regularity of a loss function `l : E → F → ℝ` on
`Θ ×ˢ Ξ`: `l` is `C¹` on `E × F` and its partial Fréchet gradients `∇_θ l` and `∇_ζ l` satisfy
Lipschitz bounds with nonnegative constants `L_θθ`, `L_θζ`, and `L_ζθ` on `Θ` and `Ξ`. -/
def IsLossSmoothOn (Θ : Set E) (Ξ : Set F) (L_θθ L_θζ L_ζθ : ℝ) (l : E → F → ℝ) : Prop :=
  ContDiff ℝ 1 (fun p : E × F ↦ l p.1 p.2) ∧
    0 ≤ L_θθ ∧ 0 ≤ L_θζ ∧ 0 ≤ L_ζθ ∧
    (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ζ ∈ Ξ,
      ‖gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ'‖ ≤ L_θθ * ‖θ - θ'‖) ∧
    (∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ,
      ‖gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ') θ‖ ≤ L_θζ * ‖ζ - ζ'‖) ∧
    (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ζ ∈ Ξ,
      ‖gradient (fun z ↦ l θ z) ζ - gradient (fun z ↦ l θ' z) ζ‖ ≤ L_ζθ * ‖θ - θ'‖)

/-- Definitional unfolding of `IsLossSmoothOn`. -/
theorem isLossSmoothOn_def (Θ : Set E) (Ξ : Set F) (L_θθ L_θζ L_ζθ : ℝ) (l : E → F → ℝ) :
    IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l ↔
      ContDiff ℝ 1 (fun p : E × F ↦ l p.1 p.2) ∧
        0 ≤ L_θθ ∧ 0 ≤ L_θζ ∧ 0 ≤ L_ζθ ∧
        (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ζ ∈ Ξ,
          ‖gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ'‖ ≤ L_θθ * ‖θ - θ'‖) ∧
        (∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ,
          ‖gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ') θ‖ ≤ L_θζ * ‖ζ - ζ'‖) ∧
        (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ζ ∈ Ξ,
          ‖gradient (fun z ↦ l θ z) ζ - gradient (fun z ↦ l θ' z) ζ‖ ≤ L_ζθ * ‖θ - θ'‖) := Iff.rfl

@[simp, grind =]
theorem isLossSmoothOn_iff {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ} :
    IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l ↔
      ContDiff ℝ 1 (fun p : E × F ↦ l p.1 p.2) ∧
        0 ≤ L_θθ ∧ 0 ≤ L_θζ ∧ 0 ≤ L_ζθ ∧
        (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ζ ∈ Ξ,
          ‖gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ) θ'‖ ≤ L_θθ * ‖θ - θ'‖) ∧
        (∀ θ ∈ Θ, ∀ ζ ∈ Ξ, ∀ ζ' ∈ Ξ,
          ‖gradient (fun x ↦ l x ζ) θ - gradient (fun x ↦ l x ζ') θ‖ ≤ L_θζ * ‖ζ - ζ'‖) ∧
        (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ ζ ∈ Ξ,
          ‖gradient (fun z ↦ l θ z) ζ - gradient (fun z ↦ l θ' z) ζ‖ ≤ L_ζθ * ‖θ - θ'‖) := Iff.rfl

/-- Joint continuity of `p ↦ l p.1 p.2` from `IsLossSmoothOn`. -/
theorem IsLossSmoothOn.continuous {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ} {l : E → F → ℝ}
    (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) :
    Continuous (fun p : E × F ↦ l p.1 p.2) :=
  hl.1.continuous

/-- Partial gradient existence in the first argument `θ` under `IsLossSmoothOn`. -/
theorem IsLossSmoothOn.hasGradientAt_fst {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ}
    {l : E → F → ℝ} (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (θ : E) (ζ : F) :
    HasGradientAt (fun x ↦ l x ζ) (gradient (fun x ↦ l x ζ) θ) θ := by
  have hcd : ContDiff ℝ 1 (fun x : E ↦ l x ζ) :=
    hl.1.comp (contDiff_id.prodMk contDiff_const)
  exact (hcd.differentiable one_ne_zero θ).hasGradientAt

/-- Partial gradient existence in the second argument `ζ` under `IsLossSmoothOn`. -/
theorem IsLossSmoothOn.hasGradientAt_snd {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ}
    {l : E → F → ℝ} (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) (θ : E) (ζ : F) :
    HasGradientAt (fun z ↦ l θ z) (gradient (fun z ↦ l θ z) ζ) ζ := by
  have hcd : ContDiff ℝ 1 (fun z : F ↦ l θ z) :=
    hl.1.comp (contDiff_const.prodMk contDiff_id)
  exact (hcd.differentiable one_ne_zero ζ).hasGradientAt

/-- Joint continuity of the partial gradient `p ↦ gradient (fun x ↦ l x p.2) p.1` on `E × F` under
`IsLossSmoothOn`. -/
theorem IsLossSmoothOn.continuous_gradient_fst {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ}
    {l : E → F → ℝ} (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) :
    Continuous (fun p : E × F ↦ gradient (fun x ↦ l x p.2) p.1) := by
  let L : E × F → ℝ := fun p ↦ l p.1 p.2
  have heq : (fun p : E × F ↦ gradient (fun x ↦ l x p.2) p.1) =
      fun p : E × F ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ L p).comp (ContinuousLinearMap.inl ℝ E F)) := by
    funext p
    have hL : HasFDerivAt L (fderiv ℝ L (p.1, p.2)) (p.1, p.2) :=
      (hl.1.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt
    have hprod : HasFDerivAt (fun x : E ↦ (x, p.2)) (ContinuousLinearMap.inl ℝ E F) p.1 :=
      hasFDerivAt_prodMk_left p.1 p.2
    exact (HasFDerivAt.comp p.1 hL hprod).hasGradientAt.gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((hl.1.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- Joint continuity of the partial gradient `p ↦ gradient (fun z ↦ l p.1 z) p.2` on `E × F` under
`IsLossSmoothOn`. -/
theorem IsLossSmoothOn.continuous_gradient_snd {Θ : Set E} {Ξ : Set F} {L_θθ L_θζ L_ζθ : ℝ}
    {l : E → F → ℝ} (hl : IsLossSmoothOn Θ Ξ L_θθ L_θζ L_ζθ l) :
    Continuous (fun p : E × F ↦ gradient (fun z ↦ l p.1 z) p.2) := by
  let L : E × F → ℝ := fun p ↦ l p.1 p.2
  have heq : (fun p : E × F ↦ gradient (fun z ↦ l p.1 z) p.2) =
      fun p : E × F ↦ (InnerProductSpace.toDual ℝ F).symm
        ((fderiv ℝ L p).comp (ContinuousLinearMap.inr ℝ E F)) := by
    funext p
    have hL : HasFDerivAt L (fderiv ℝ L (p.1, p.2)) (p.1, p.2) :=
      (hl.1.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt
    have hprod : HasFDerivAt (fun z : F ↦ (p.1, z)) (ContinuousLinearMap.inr ℝ E F) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    exact (HasFDerivAt.comp p.2 hL hprod).hasGradientAt.gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ F).symm.continuous.comp
    ((hl.1.continuous_fderiv one_ne_zero).clm_comp continuous_const)

end LossSmoothOn

section LossConcaveOn

/-- Concavity of the loss function `ζ ↦ l θ ζ` on `Ξ` for every parameter `θ ∈ Θ`. -/
def IsLossConcaveOn {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) : Prop :=
  ∀ θ ∈ Θ, ConcaveOn ℝ Ξ (fun ζ ↦ l θ ζ)

/-- Definitional unfolding of `IsLossConcaveOn`. -/
theorem isLossConcaveOn_def {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) :
    IsLossConcaveOn Θ Ξ l ↔ ∀ θ ∈ Θ, ConcaveOn ℝ Ξ (fun ζ ↦ l θ ζ) := Iff.rfl

@[simp, grind =]
theorem isLossConcaveOn_iff {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} :
    IsLossConcaveOn Θ Ξ l ↔ ∀ θ ∈ Θ, ConcaveOn ℝ Ξ (fun ζ ↦ l θ ζ) := Iff.rfl

end LossConcaveOn

section SurrogateConcaveOn

/-- Strong concavity of the robust surrogate in `ζ`: for every fixed `θ ∈ Θ` and `ξ ∈ Ξ`,
`ζ ↦ robustSurrogate l lam c θ ξ ζ` is `μ`-strongly concave on `Ξ` with `0 < μ`. -/
def IsSurrogateConcaveOn {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ θ ∈ Θ, ∀ ξ ∈ Ξ, StrongConcaveOn Ξ μ (robustSurrogate l lam c θ ξ)

/-- Definitional unfolding of `IsSurrogateConcaveOn`. -/
theorem isSurrogateConcaveOn_def {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ) (c : F → F → ℝ) (μ : ℝ) :
    IsSurrogateConcaveOn Θ Ξ l lam c μ ↔
      0 < μ ∧ ∀ θ ∈ Θ, ∀ ξ ∈ Ξ, StrongConcaveOn Ξ μ (robustSurrogate l lam c θ ξ) := Iff.rfl

@[simp, grind =]
theorem isSurrogateConcaveOn_iff {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ} {μ : ℝ} :
    IsSurrogateConcaveOn Θ Ξ l lam c μ ↔
      0 < μ ∧ ∀ θ ∈ Θ, ∀ ξ ∈ Ξ, StrongConcaveOn Ξ μ (robustSurrogate l lam c θ ξ) := Iff.rfl

/-- Strict positivity of the strong-concavity modulus under `IsSurrogateConcaveOn`. -/
theorem IsSurrogateConcaveOn.pos {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ} {μ : ℝ}
    (h : IsSurrogateConcaveOn Θ Ξ l lam c μ) : 0 < μ := h.1

/-- Pointwise strong concavity of `robustSurrogate` in `ζ` on `Ξ` for `θ ∈ Θ` and `ξ ∈ Ξ`. -/
theorem IsSurrogateConcaveOn.strongConcaveOn {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} {lam : E → ℝ} {c : F → F → ℝ} {μ : ℝ}
    (h : IsSurrogateConcaveOn Θ Ξ l lam c μ) {θ : E} (hθ : θ ∈ Θ) {ξ : F} (hξ : ξ ∈ Ξ) :
    StrongConcaveOn Ξ μ (robustSurrogate l lam c θ ξ) :=
  h.2 θ hθ ξ hξ

end SurrogateConcaveOn

section ApproxAdvSelector

/-- Predicate characterizing an `ε_tol`-approximate adversarial perturbation selector
`z : E → F → F`: `0 ≤ ε_tol` and, for every `θ ∈ Θ`, `z θ` maps `Ξ` into `Ξ` within distance
`ε_tol` of `advPerturbation l lam sqDistCost Ξ θ` and is `P_hat θ`-a.e. strongly measurable. -/
def IsApproxAdvSelector {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ)
    (P_hat : E → Measure F) (ε_tol : ℝ) (z : E → F → F) : Prop :=
  0 ≤ ε_tol ∧
    ∀ θ ∈ Θ,
      (∀ ξ ∈ Ξ, z θ ξ ∈ Ξ ∧ ‖z θ ξ - advPerturbation l lam sqDistCost Ξ θ ξ‖ ≤ ε_tol) ∧
      AEStronglyMeasurable (z θ) (P_hat θ)

/-- Definitional unfolding of `IsApproxAdvSelector`. -/
theorem isApproxAdvSelector_def {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    (Θ : Set E) (Ξ : Set F) (l : E → F → ℝ) (lam : E → ℝ)
    (P_hat : E → Measure F) (ε_tol : ℝ) (z : E → F → F) :
    IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z ↔
      0 ≤ ε_tol ∧
        ∀ θ ∈ Θ,
          (∀ ξ ∈ Ξ, z θ ξ ∈ Ξ ∧ ‖z θ ξ - advPerturbation l lam sqDistCost Ξ θ ξ‖ ≤ ε_tol) ∧
          AEStronglyMeasurable (z θ) (P_hat θ) := Iff.rfl

@[simp, grind =]
theorem isApproxAdvSelector_iff {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    {Θ : Set E} {Ξ : Set F} {l : E → F → ℝ} {lam : E → ℝ}
    {P_hat : E → Measure F} {ε_tol : ℝ} {z : E → F → F} :
    IsApproxAdvSelector Θ Ξ l lam P_hat ε_tol z ↔
      0 ≤ ε_tol ∧
        ∀ θ ∈ Θ,
          (∀ ξ ∈ Ξ, z θ ξ ∈ Ξ ∧ ‖z θ ξ - advPerturbation l lam sqDistCost Ξ θ ξ‖ ≤ ε_tol) ∧
          AEStronglyMeasurable (z θ) (P_hat θ) := Iff.rfl

/-- Any continuous function `g : F × F → G` composed with `(ξ, z ξ)` is Bochner integrable against
`μ ∈ supportedProbMeasures Ξ` whenever `Ξ` is compact, `z` maps `Ξ` into `Ξ`, and `z` is
`μ`-a.e. strongly measurable. -/
theorem integrable_comp_selector_of_continuous {F G : Type*}
    [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [SecondCountableTopology F] [NormedAddCommGroup G]
    {Ξ : Set F} {μ : Measure F} {g : F × F → G} {z : F → F}
    (hΞ : IsCompact Ξ) (hμ : μ ∈ supportedProbMeasures Ξ)
    (hg : Continuous g) (hz_mem : ∀ ξ ∈ Ξ, z ξ ∈ Ξ)
    (hz_meas : AEStronglyMeasurable z μ) :
    Integrable (fun ξ ↦ g (ξ, z ξ)) μ := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_mem_supportedProbMeasures hμ
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hμ
  obtain ⟨p₀, _, hp₀_max⟩ := (hΞ.prod hΞ).exists_isMaxOn ⟨(ξ₀, ξ₀), hξ₀, hξ₀⟩ hg.norm.continuousOn
  refine Integrable.of_bound ?_ ‖g p₀‖ ?_
  · exact hg.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hz_meas)
  · filter_upwards [ae_mem_of_mem_supportedProbMeasures hμ] with ξ hξ
    exact isMaxOn_iff.mp hp₀_max (ξ, z ξ) ⟨hξ, hz_mem ξ hξ⟩

end ApproxAdvSelector

section PenaltyRegularOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Boundedness, Lipschitz gradient norm bound, and gradient smoothness of the decision-dependent
Lagrangian penalty function `lam : E → ℝ` on `Θ`. -/
def IsPenaltyRegularOn (Θ : Set E) (lam_min lam_max L_lam H_lam : ℝ) (lam : E → ℝ) : Prop :=
  ContDiff ℝ 1 lam ∧
    0 ≤ lam_min ∧ lam_min ≤ lam_max ∧ 0 ≤ L_lam ∧ 0 ≤ H_lam ∧
    (∀ θ ∈ Θ, lam_min ≤ lam θ ∧ lam θ ≤ lam_max) ∧
    (∀ θ ∈ Θ, ‖gradient lam θ‖ ≤ L_lam) ∧
    (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖gradient lam θ - gradient lam θ'‖ ≤ H_lam * ‖θ - θ'‖)

/-- Definitional unfolding of `IsPenaltyRegularOn`. -/
theorem isPenaltyRegularOn_def (Θ : Set E) (lam_min lam_max L_lam H_lam : ℝ) (lam : E → ℝ) :
    IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam ↔
      ContDiff ℝ 1 lam ∧
        0 ≤ lam_min ∧ lam_min ≤ lam_max ∧ 0 ≤ L_lam ∧ 0 ≤ H_lam ∧
        (∀ θ ∈ Θ, lam_min ≤ lam θ ∧ lam θ ≤ lam_max) ∧
        (∀ θ ∈ Θ, ‖gradient lam θ‖ ≤ L_lam) ∧
        (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖gradient lam θ - gradient lam θ'‖ ≤ H_lam * ‖θ - θ'‖) := Iff.rfl

@[simp, grind =]
theorem isPenaltyRegularOn_iff {Θ : Set E} {lam_min lam_max L_lam H_lam : ℝ} {lam : E → ℝ} :
    IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam ↔
      ContDiff ℝ 1 lam ∧
        0 ≤ lam_min ∧ lam_min ≤ lam_max ∧ 0 ≤ L_lam ∧ 0 ≤ H_lam ∧
        (∀ θ ∈ Θ, lam_min ≤ lam θ ∧ lam θ ≤ lam_max) ∧
        (∀ θ ∈ Θ, ‖gradient lam θ‖ ≤ L_lam) ∧
        (∀ θ ∈ Θ, ∀ θ' ∈ Θ, ‖gradient lam θ - gradient lam θ'‖ ≤ H_lam * ‖θ - θ'‖) := Iff.rfl

/-- Gradient existence for `lam` at every `θ : E` under `IsPenaltyRegularOn`. -/
theorem IsPenaltyRegularOn.hasGradientAt {Θ : Set E} {lam_min lam_max L_lam H_lam : ℝ}
    {lam : E → ℝ} (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) (θ : E) :
    HasGradientAt lam (gradient lam θ) θ :=
  (hlam.1.differentiable one_ne_zero θ).hasGradientAt

/-- Continuity of `gradient lam` on `E` under `IsPenaltyRegularOn`. -/
theorem IsPenaltyRegularOn.continuous_gradient {Θ : Set E} {lam_min lam_max L_lam H_lam : ℝ}
    {lam : E → ℝ} (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) :
    Continuous (gradient lam) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hlam.1.continuous_fderiv one_ne_zero)

/-- Mean-value Lipschitz bound `|lam θ - lam θ'| ≤ L_lam * ‖θ - θ'‖` on a convex set `Θ` under
`IsPenaltyRegularOn`. -/
theorem IsPenaltyRegularOn.norm_sub_le {Θ : Set E} {lam_min lam_max L_lam H_lam : ℝ}
    {lam : E → ℝ} (hlam : IsPenaltyRegularOn Θ lam_min lam_max L_lam H_lam lam) (hΘ : Convex ℝ Θ)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    |lam θ - lam θ'| ≤ L_lam * ‖θ - θ'‖ := by
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun x ↦ InnerProductSpace.toDual ℝ E (gradient lam x)) ?_ ?_ hΘ hθ' hθ
  · intro x _
    exact (hlam.hasGradientAt x).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    rw [(InnerProductSpace.toDual ℝ E).norm_map]
    exact hlam.2.2.2.2.2.2.1 x hx

end PenaltyRegularOn

section PaperConstants

/-- Smoothness constant $L_{\theta\theta}^\phi = L_{\theta\theta} + H_\lambda D_\xi^2$ of
$\nabla_\theta \phi$ in $\theta$. -/
noncomputable def phiLipThetaTheta (L_θθ H_lam D_ξ : ℝ) : ℝ :=
  L_θθ + H_lam * D_ξ ^ 2

/-- Definitional unfolding of `phiLipThetaTheta`. -/
theorem phiLipThetaTheta_def (L_θθ H_lam D_ξ : ℝ) :
    phiLipThetaTheta L_θθ H_lam D_ξ = L_θθ + H_lam * D_ξ ^ 2 := by rfl

@[simp, grind =]
theorem phiLipThetaTheta_apply (L_θθ H_lam D_ξ : ℝ) :
    phiLipThetaTheta L_θθ H_lam D_ξ = L_θθ + H_lam * D_ξ ^ 2 := by rfl

/-- Lipschitz constant $L_{\theta\xi}^\phi = 2 L_\lambda D_\xi$ of $\nabla_\theta \phi$ in $\xi$. -/
noncomputable def phiLipThetaXi (L_lam D_ξ : ℝ) : ℝ :=
  2 * L_lam * D_ξ

/-- Definitional unfolding of `phiLipThetaXi`. -/
theorem phiLipThetaXi_def (L_lam D_ξ : ℝ) :
    phiLipThetaXi L_lam D_ξ = 2 * L_lam * D_ξ := by rfl

@[simp, grind =]
theorem phiLipThetaXi_apply (L_lam D_ξ : ℝ) :
    phiLipThetaXi L_lam D_ξ = 2 * L_lam * D_ξ := by rfl

/-- Lipschitz constant $L_{\theta\zeta}^\phi = L_{\theta\zeta} + 2 L_\lambda D_\xi$ of
$\nabla_\theta \phi$ in $\zeta$. -/
noncomputable def phiLipThetaZeta (L_θζ L_lam D_ξ : ℝ) : ℝ :=
  L_θζ + 2 * L_lam * D_ξ

/-- Definitional unfolding of `phiLipThetaZeta`. -/
theorem phiLipThetaZeta_def (L_θζ L_lam D_ξ : ℝ) :
    phiLipThetaZeta L_θζ L_lam D_ξ = L_θζ + 2 * L_lam * D_ξ := by rfl

@[simp, grind =]
theorem phiLipThetaZeta_apply (L_θζ L_lam D_ξ : ℝ) :
    phiLipThetaZeta L_θζ L_lam D_ξ = L_θζ + 2 * L_lam * D_ξ := by rfl

/-- Lipschitz constant $L_{\zeta\theta}^\phi = L_{\zeta\theta} + 2 D_\xi L_\lambda$ of
$\nabla_\zeta \phi$ in $\theta$. -/
noncomputable def phiLipZetaTheta (L_ζθ L_lam D_ξ : ℝ) : ℝ :=
  L_ζθ + 2 * D_ξ * L_lam

/-- Definitional unfolding of `phiLipZetaTheta`. -/
theorem phiLipZetaTheta_def (L_ζθ L_lam D_ξ : ℝ) :
    phiLipZetaTheta L_ζθ L_lam D_ξ = L_ζθ + 2 * D_ξ * L_lam := by rfl

@[simp, grind =]
theorem phiLipZetaTheta_apply (L_ζθ L_lam D_ξ : ℝ) :
    phiLipZetaTheta L_ζθ L_lam D_ξ = L_ζθ + 2 * D_ξ * L_lam := by rfl

/-- Lipschitz constant $L_{\zeta\xi}^\phi = 2 \lambda_{\max}$ of $\nabla_\zeta \phi$ in $\xi$. -/
noncomputable def phiLipZetaXi (lam_max : ℝ) : ℝ :=
  2 * lam_max

/-- Definitional unfolding of `phiLipZetaXi`. -/
theorem phiLipZetaXi_def (lam_max : ℝ) :
    phiLipZetaXi lam_max = 2 * lam_max := by rfl

@[simp, grind =]
theorem phiLipZetaXi_apply (lam_max : ℝ) :
    phiLipZetaXi lam_max = 2 * lam_max := by rfl

/-- Smoothness constant
$L_{\theta\theta}^f = L_{\theta\theta} + H_\lambda D_\xi^2
  + (L_{\theta\zeta} + 2 D_\xi L_\lambda)(L_{\zeta\theta} + 2 D_\xi L_\lambda) / \mu$
of $\nabla_\theta f$ in $\theta$. -/
noncomputable def surrogateLipThetaTheta (L_θθ H_lam L_θζ L_ζθ L_lam D_ξ μ : ℝ) : ℝ :=
  L_θθ + H_lam * D_ξ ^ 2 + (L_θζ + 2 * D_ξ * L_lam) * (L_ζθ + 2 * D_ξ * L_lam) / μ

/-- Definitional unfolding of `surrogateLipThetaTheta`. -/
theorem surrogateLipThetaTheta_def (L_θθ H_lam L_θζ L_ζθ L_lam D_ξ μ : ℝ) :
    surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam D_ξ μ =
      L_θθ + H_lam * D_ξ ^ 2 + (L_θζ + 2 * D_ξ * L_lam) * (L_ζθ + 2 * D_ξ * L_lam) / μ := by rfl

@[simp, grind =]
theorem surrogateLipThetaTheta_apply (L_θθ H_lam L_θζ L_ζθ L_lam D_ξ μ : ℝ) :
    surrogateLipThetaTheta L_θθ H_lam L_θζ L_ζθ L_lam D_ξ μ =
      L_θθ + H_lam * D_ξ ^ 2 + (L_θζ + 2 * D_ξ * L_lam) * (L_ζθ + 2 * D_ξ * L_lam) / μ := by rfl

/-- Lipschitz constant
$L_{\theta\xi}^f = 2 \lambda_{\max}(L_{\theta\zeta} + 2 L_\lambda D_\xi) / \mu + 2 L_\lambda D_\xi$
of $\nabla_\theta f$ in $\xi$. -/
noncomputable def surrogateLipThetaXi (lam_max L_θζ L_lam D_ξ μ : ℝ) : ℝ :=
  2 * lam_max * (L_θζ + 2 * L_lam * D_ξ) / μ + 2 * L_lam * D_ξ

/-- Definitional unfolding of `surrogateLipThetaXi`. -/
theorem surrogateLipThetaXi_def (lam_max L_θζ L_lam D_ξ μ : ℝ) :
    surrogateLipThetaXi lam_max L_θζ L_lam D_ξ μ =
      2 * lam_max * (L_θζ + 2 * L_lam * D_ξ) / μ + 2 * L_lam * D_ξ := by rfl

@[simp, grind =]
theorem surrogateLipThetaXi_apply (lam_max L_θζ L_lam D_ξ μ : ℝ) :
    surrogateLipThetaXi lam_max L_θζ L_lam D_ξ μ =
      2 * lam_max * (L_θζ + 2 * L_lam * D_ξ) / μ + 2 * L_lam * D_ξ := by rfl

/-- Lipschitz constant
$L_\xi^f = 2 \lambda_{\max}(L_\zeta + 2 \lambda_{\max} D_\xi) / \mu + 2 \lambda_{\max} D_\xi$
of $f(\theta, \xi)$ in $\xi$. -/
noncomputable def surrogateLipXi (lam_max L_ζ D_ξ μ : ℝ) : ℝ :=
  2 * lam_max * (L_ζ + 2 * lam_max * D_ξ) / μ + 2 * lam_max * D_ξ

/-- Definitional unfolding of `surrogateLipXi`. -/
theorem surrogateLipXi_def (lam_max L_ζ D_ξ μ : ℝ) :
    surrogateLipXi lam_max L_ζ D_ξ μ =
      2 * lam_max * (L_ζ + 2 * lam_max * D_ξ) / μ + 2 * lam_max * D_ξ := by rfl

@[simp, grind =]
theorem surrogateLipXi_apply (lam_max L_ζ D_ξ μ : ℝ) :
    surrogateLipXi lam_max L_ζ D_ξ μ =
      2 * lam_max * (L_ζ + 2 * lam_max * D_ξ) / μ + 2 * lam_max * D_ξ := by rfl

/-- Contraction factor
$\kappa_{\mathrm{rm}} = (L_{\theta\xi}^f \varepsilon + L_{\theta\zeta}^\phi L_{\zeta\theta}^\phi /
  \mu) / \gamma$ for distributionally robust repeated risk minimization. -/
noncomputable def rrmRate (L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ : ℝ) : ℝ :=
  (L_θξ_f * ε + L_θζ_φ * L_ζθ_φ / μ) / γ

/-- Definitional unfolding of `rrmRate`. -/
theorem rrmRate_def (L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ : ℝ) :
    rrmRate L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ = (L_θξ_f * ε + L_θζ_φ * L_ζθ_φ / μ) / γ := by rfl

@[simp, grind =]
theorem rrmRate_apply (L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ : ℝ) :
    rrmRate L_θξ_f ε L_θζ_φ L_ζθ_φ μ γ = (L_θξ_f * ε + L_θζ_φ * L_ζθ_φ / μ) / γ := by rfl

/-- One-step inner-maximization error bound
$L_{\theta\zeta}^\phi \varepsilon_{\mathrm{tol}} / \gamma$ for distributionally robust repeated
risk minimization. -/
noncomputable def rrmErrorBound (L_θζ_φ ε_tol γ : ℝ) : ℝ :=
  L_θζ_φ * ε_tol / γ

/-- Definitional unfolding of `rrmErrorBound`. -/
theorem rrmErrorBound_def (L_θζ_φ ε_tol γ : ℝ) :
    rrmErrorBound L_θζ_φ ε_tol γ = L_θζ_φ * ε_tol / γ := by rfl

@[simp, grind =]
theorem rrmErrorBound_apply (L_θζ_φ ε_tol γ : ℝ) :
    rrmErrorBound L_θζ_φ ε_tol γ = L_θζ_φ * ε_tol / γ := by rfl

/-- Effective gradient smoothness constant
$\beta = L_{\theta\theta}^f + \varepsilon L_{\theta\xi}^f$ for distributionally robust repeated
gradient descent. -/
noncomputable def rgdSmoothness (L_θθ_f ε L_θξ_f : ℝ) : ℝ :=
  L_θθ_f + ε * L_θξ_f

/-- Definitional unfolding of `rgdSmoothness`. -/
theorem rgdSmoothness_def (L_θθ_f ε L_θξ_f : ℝ) :
    rgdSmoothness L_θθ_f ε L_θξ_f = L_θθ_f + ε * L_θξ_f := by rfl

@[simp, grind =]
theorem rgdSmoothness_apply (L_θθ_f ε L_θξ_f : ℝ) :
    rgdSmoothness L_θθ_f ε L_θξ_f = L_θθ_f + ε * L_θξ_f := by rfl

/-- Contraction factor
$\kappa_{\mathrm{gd}} = \sqrt{\eta^2 \beta^2 + 2 \eta (\varepsilon L_{\theta\xi}^f - \gamma) + 1}$
for distributionally robust repeated gradient descent. -/
noncomputable def rgdRate (η β ε L_θξ_f γ : ℝ) : ℝ :=
  Real.sqrt (η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1)

/-- Definitional unfolding of `rgdRate`. -/
theorem rgdRate_def (η β ε L_θξ_f γ : ℝ) :
    rgdRate η β ε L_θξ_f γ = Real.sqrt (η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1) := by rfl

@[simp, grind =]
theorem rgdRate_apply (η β ε L_θξ_f γ : ℝ) :
    rgdRate η β ε L_θξ_f γ = Real.sqrt (η ^ 2 * β ^ 2 + 2 * η * (ε * L_θξ_f - γ) + 1) := by rfl

/-- One-step inner-maximization error bound
$\eta L_{\theta\zeta}^\phi \varepsilon_{\mathrm{tol}}$ for distributionally robust repeated gradient
descent. -/
noncomputable def rgdErrorBound (η L_θζ_φ ε_tol : ℝ) : ℝ :=
  η * L_θζ_φ * ε_tol

/-- Definitional unfolding of `rgdErrorBound`. -/
theorem rgdErrorBound_def (η L_θζ_φ ε_tol : ℝ) :
    rgdErrorBound η L_θζ_φ ε_tol = η * L_θζ_φ * ε_tol := by rfl

@[simp, grind =]
theorem rgdErrorBound_apply (η L_θζ_φ ε_tol : ℝ) :
    rgdErrorBound η L_θζ_φ ε_tol = η * L_θζ_φ * ε_tol := by rfl

end PaperConstants

end Papers.arxiv_2602_06730
