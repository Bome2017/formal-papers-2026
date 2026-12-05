module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import PaperLib.Optimization.GameTheory.Kakutani

/-!
# Strategically Robust Wardrop Equilibria: Core Definitions and Ambiguity Sets

This module formalizes Section II-A and the game-theoretic foundations of *Strategically Robust
Aggregative Games* (`arXiv:2604.23669v1`):

1. **Aggregative games and convex game assumptions**: `AggregativeGame`, `IsConvexAggregativeGame`,
   and `IsCompactAggregateSpace`, together with compactness and nonemptiness of the joint action
   space $\mathcal{X} = \mathcal{X}^1 \times \cdots \times \mathcal{X}^N$ and the emergent
   aggregate image $\bar{\mathcal{X}}_\sigma = \sigma(\mathcal{X})$.
2. **Optimal-transport ambiguity sets**: probability measures $\mathcal{P}(\mathcal{X}_\sigma)$
   supported on $\mathcal{X}_\sigma$, the type-$p$ Wasserstein distance $W_p(\mu, \delta_\sigma)$ to
   the nominal Dirac distribution $\delta_\sigma$, its exact single-marginal integral
   representation $W_p(\mu, \delta_\sigma)^p =
   \int_{\mathcal{X}_\sigma} \|\hat\sigma - \sigma\|^p \,\mathrm{d}\mu(\hat\sigma)$,
   and the Wasserstein ambiguity ball $\mathcal{B}_\varepsilon(\delta_\sigma)$.
3. **Pure strategically robust Wardrop equilibria**: expected cost, worst-case expected cost
   $\bar{J}^i(x^i, \sigma)$, `IsStrategicallyRobustWardropEquilibrium`, `IsWardropEquilibrium`,
   the interpolation properties at $\varepsilon = 0$ (recovery of standard Wardrop equilibrium) and
   at large $\varepsilon$ (recovery of worst-case security strategies over $\mathcal{X}_\sigma$),
   and the augmented game $\mathcal{G}_\varepsilon$ of Section II-C.

## Main declarations

- `Papers.arxiv_2604_23669.AggregativeGame`,
  `Papers.arxiv_2604_23669.IsConvexAggregativeGame`,
  `Papers.arxiv_2604_23669.IsCompactAggregateSpace`: $N$-player aggregative games, convex game
  assumptions, and compact aggregate supersets $\mathcal{X}_\sigma$.
- `Papers.arxiv_2604_23669.probMeasuresOn`,
  `Papers.arxiv_2604_23669.wassersteinDistToDirac`,
  `Papers.arxiv_2604_23669.ambiguitySet`: probability distributions on $\mathcal{X}_\sigma$ and
  the Wasserstein ambiguity ball $\mathcal{B}_\varepsilon(\delta_\sigma)$.
- `Papers.arxiv_2604_23669.expectedCost`,
  `Papers.arxiv_2604_23669.worstCaseCost`,
  `Papers.arxiv_2604_23669.IsStrategicallyRobustWardropEquilibrium`,
  `Papers.arxiv_2604_23669.IsWardropEquilibrium`,
  `Papers.arxiv_2604_23669.AggregativeGame.IsSecurityStrategy`: expected cost, worst-case cost,
  pure strategically robust Wardrop equilibrium, standard Wardrop equilibrium, and security
  strategies.
- `Papers.arxiv_2604_23669.dirac_mem_ambiguitySet_of_dist_le`,
  `Papers.arxiv_2604_23669.ambiguitySet_zero_eq_singleton_dirac`,
  `Papers.arxiv_2604_23669.worstCaseCost_zero`,
  `Papers.arxiv_2604_23669.isStrategicallyRobustWardropEquilibrium_zero_iff`,
  `Papers.arxiv_2604_23669.ambiguitySet_eq_probMeasuresOn_of_dist_le`,
  `Papers.arxiv_2604_23669.worstCaseCost_eq_sSup_of_dist_le`,
  `AggregativeGame.isStrategicallyRobustWardropEquilibrium_iff_isSecurityStrategy_of_dist_le`:
  deterministic perturbations and interpolation between standard Wardrop equilibrium
  ($\varepsilon = 0$) and security strategies ($\varepsilon$ exceeding the diameter of
  $\mathcal{X}_\sigma$).
- `Papers.arxiv_2604_23669.dualBound`,
  `Papers.arxiv_2604_23669.augmentedActionSet`,
  `Papers.arxiv_2604_23669.augmentedCost`,
  `Papers.arxiv_2604_23669.augmentedGame`: the finite-dimensional augmented game
  $\mathcal{G}_\varepsilon$.

## Source correspondence

- `chapters/2_theory.tex`, `\label{assumption}` (Assumption 1, lines 8–19):
  `AggregativeGame`, `IsConvexAggregativeGame`.
- `chapters/2_theory.tex`, `\label{assumption_compact}` (Assumption 2, lines 27–33):
  `IsCompactAggregateSpace`, `isCompactAggregateSpace_aggregateImage`.
- `chapters/2_theory.tex`, `\label{sec:strategically_robust_wardrop_equilibrium:definition}`
  (Ambiguity set, lines 35–59): `probMeasuresOn`, `wassersteinDistToDirac`, `ambiguitySet`,
  `mem_ambiguitySet_iff_lintegral_le`, `mem_ambiguitySet_iff_integral_le`,
  `dirac_mem_ambiguitySet_of_dist_le`.
- `chapters/2_theory.tex`, `\label{eq:defintion_sr_2}` (Definition 1 and remarks,
  lines 63–94): `expectedCost`, `worstCaseCost`, `IsStrategicallyRobustWardropEquilibrium`,
  `IsWardropEquilibrium`, `IsSecurityStrategy`, `ambiguitySet_zero_eq_singleton_dirac`,
  `worstCaseCost_zero`, `isStrategicallyRobustWardropEquilibrium_zero_iff`,
  `ambiguitySet_eq_probMeasuresOn_of_dist_le`, `worstCaseCost_eq_sSup_of_dist_le`,
  `isStrategicallyRobustWardropEquilibrium_iff_isSecurityStrategy_of_dist_le`.
- `chapters/2_theory.tex`,
  `\label{eq:equivalent_game_general}` (carrier definitions of $\mathcal{G}_\varepsilon$,
  lines 147–168): `dualBound`, `augmentedActionSet`, `augmentedCost`, `augmentedGame`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_23669

/-! ### 1. Aggregative Games and Convexity / Compactness Assumptions -/

/-- An $N$-player aggregative game $\mathcal{G}(\{\mathcal{X}^i, J^i\}_{i=1}^N, \sigma)$ with
actions and aggregates in a vector space $E$. Each player $i \in \{1, \ldots, N\}$ chooses an
action $x^i \in \mathcal{X}^i \subseteq E$, the aggregate function
$\sigma : E^N \to E$ maps an action profile $x = (x^1, \ldots, x^N)$ to the aggregate
$\sigma(x) \in E$, and player $i$ minimizes the cost $J^i(x^i, \sigma)$. -/
@[ext]
structure AggregativeGame (N : ℕ) (E : Type*) where
  /-- Player $i$'s feasible action set $\mathcal{X}^i \subseteq E$. -/
  actionSet : Fin N → Set E
  /-- The aggregate function $\sigma : E^N \to E$. -/
  aggregate : (Fin N → E) → E
  /-- Player $i$'s cost function $(x^i, \sigma) \mapsto J^i(x^i, \sigma) \in \mathbb{R}$. -/
  cost : Fin N → E → E → ℝ

namespace AggregativeGame

variable {N : ℕ} {E : Type*}

/-- The joint action space $\mathcal{X} := \mathcal{X}^1 \times \cdots \times \mathcal{X}^N$ of an
aggregative game, represented as `{x : Fin N → E | ∀ i, x i ∈ G.actionSet i}`. -/
def jointActionSet (G : AggregativeGame N E) : Set (Fin N → E) :=
  Set.pi Set.univ G.actionSet

lemma jointActionSet_def (G : AggregativeGame N E) :
    G.jointActionSet = Set.pi Set.univ G.actionSet :=
  rfl

@[simp, grind =]
lemma mem_jointActionSet_iff {G : AggregativeGame N E} {x : Fin N → E} :
    x ∈ G.jointActionSet ↔ ∀ i : Fin N, x i ∈ G.actionSet i := by
  simp [jointActionSet]

/-- The emergent aggregate image $\bar{\mathcal{X}}_\sigma := \sigma(\mathcal{X})$ consisting of all
aggregate values $\sigma(x)$ attained by feasible action profiles $x \in \mathcal{X}$. -/
def aggregateImage (G : AggregativeGame N E) : Set E :=
  G.aggregate '' G.jointActionSet

lemma aggregateImage_def (G : AggregativeGame N E) :
    G.aggregateImage = G.aggregate '' G.jointActionSet :=
  rfl

@[simp, grind =]
lemma mem_aggregateImage_iff {G : AggregativeGame N E} {σ : E} :
    σ ∈ G.aggregateImage ↔ ∃ x ∈ G.jointActionSet, G.aggregate x = σ :=
  Iff.rfl

lemma aggregate_mem_aggregateImage {G : AggregativeGame N E} {x : Fin N → E}
    (hx : x ∈ G.jointActionSet) : G.aggregate x ∈ G.aggregateImage :=
  Set.mem_image_of_mem G.aggregate hx

end AggregativeGame

/-- Standing convex game assumptions for an $N$-player aggregative game
$\mathcal{G}(\{\mathcal{X}^i, J^i\}_{i=1}^N, \sigma)$ in a real topological vector space $E$:
1. For each player $i$, $\mathcal{X}^i$ is nonempty, compact, and convex.
2. For each player $i$ and aggregate $\sigma \in E$, $x^i \mapsto J^i(x^i, \sigma)$ is convex on
   $\mathcal{X}^i$.
3. The aggregate map $\sigma$ is continuous on $\mathcal{X}^1 \times \cdots \times \mathcal{X}^N$.
4. For each player $i$, the cost $(x^i, \sigma) \mapsto J^i(x^i, \sigma)$ is jointly continuous. -/
structure IsConvexAggregativeGame {N : ℕ} {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (G : AggregativeGame N E) : Prop where
  /-- Each player's action set $\mathcal{X}^i$ is nonempty. -/
  actionSet_nonempty : ∀ i : Fin N, (G.actionSet i).Nonempty
  /-- Each player's action set $\mathcal{X}^i$ is compact. -/
  actionSet_compact : ∀ i : Fin N, IsCompact (G.actionSet i)
  /-- Each player's action set $\mathcal{X}^i$ is convex. -/
  actionSet_convex : ∀ i : Fin N, Convex ℝ (G.actionSet i)
  /-- For each player $i$ and each $\sigma \in E$, $x^i \mapsto J^i(x^i, \sigma)$ is convex on
  $\mathcal{X}^i$. -/
  cost_convex : ∀ (i : Fin N) (σ : E), ConvexOn ℝ (G.actionSet i) (fun x_i ↦ G.cost i x_i σ)
  /-- The aggregate function $\sigma$ is continuous on $\mathcal{X}$. -/
  aggregate_continuousOn : ContinuousOn G.aggregate G.jointActionSet
  /-- Each player's cost function $(x^i, \sigma) \mapsto J^i(x^i, \sigma)$ is continuous. -/
  cost_continuous : ∀ i : Fin N, Continuous (fun p : E × E ↦ G.cost i p.1 p.2)

namespace IsConvexAggregativeGame

variable {N : ℕ} {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  {G : AggregativeGame N E}

/-- Under `IsConvexAggregativeGame`, the joint action space $\mathcal{X}$ is nonempty. -/
lemma jointActionSet_nonempty (hG : IsConvexAggregativeGame G) :
    G.jointActionSet.Nonempty := by
  classical
  exact ⟨fun i ↦ (hG.actionSet_nonempty i).some,
    fun i _ ↦ (hG.actionSet_nonempty i).some_mem⟩

/-- Under `IsConvexAggregativeGame`, the joint action space $\mathcal{X}$ is compact. -/
lemma jointActionSet_compact (hG : IsConvexAggregativeGame G) :
    IsCompact G.jointActionSet :=
  isCompact_univ_pi hG.actionSet_compact

/-- Under `IsConvexAggregativeGame`, the joint action space $\mathcal{X}$ is convex. -/
lemma jointActionSet_convex (hG : IsConvexAggregativeGame G) :
    Convex ℝ G.jointActionSet :=
  convex_pi fun i _ ↦ hG.actionSet_convex i

/-- Under `IsConvexAggregativeGame`, the emergent aggregate image
$\bar{\mathcal{X}}_\sigma = \sigma(\mathcal{X})$ is nonempty. -/
lemma aggregateImage_nonempty (hG : IsConvexAggregativeGame G) :
    G.aggregateImage.Nonempty :=
  hG.jointActionSet_nonempty.image G.aggregate

/-- Under `IsConvexAggregativeGame`, the emergent aggregate image
$\bar{\mathcal{X}}_\sigma = \sigma(\mathcal{X})$ is compact. -/
lemma aggregateImage_compact (hG : IsConvexAggregativeGame G) :
    IsCompact G.aggregateImage :=
  hG.jointActionSet_compact.image_of_continuousOn hG.aggregate_continuousOn

/-- Continuity of $J^i(x^i, \sigma)$ in its first argument for fixed $\sigma$. -/
lemma continuous_cost_left (hG : IsConvexAggregativeGame G) (i : Fin N) (σ : E) :
    Continuous (fun x_i ↦ G.cost i x_i σ) :=
  (hG.cost_continuous i).comp (continuous_id.prodMk continuous_const)

/-- Continuity of $J^i(x^i, \sigma)$ in its second argument for fixed $x^i$. -/
lemma continuous_cost_right (hG : IsConvexAggregativeGame G) (i : Fin N) (x_i : E) :
    Continuous (fun σ ↦ G.cost i x_i σ) :=
  (hG.cost_continuous i).comp (continuous_const.prodMk continuous_id)

end IsConvexAggregativeGame

/-- Compactness assumption on the aggregate set $\mathcal{X}_\sigma \subseteq E$:
$\mathcal{X}_\sigma$ is compact and contains the image
$\sigma(\mathcal{X}^1 \times \cdots \times \mathcal{X}^N)$ of all feasible action profiles. -/
structure IsCompactAggregateSpace {N : ℕ} {E : Type*} [TopologicalSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) : Prop where
  /-- The set $\mathcal{X}_\sigma$ is compact. -/
  isCompact : IsCompact Xσ
  /-- Every feasible aggregate $\sigma(x)$ for $x \in \mathcal{X}$ lies in $\mathcal{X}_\sigma$. -/
  aggregateImage_subset : G.aggregateImage ⊆ Xσ

namespace IsCompactAggregateSpace

variable {N : ℕ} {E : Type*} [TopologicalSpace E] {G : AggregativeGame N E} {Xσ : Set E}

/-- For any feasible profile $x \in \mathcal{X}$, its aggregate $\sigma(x)$ belongs to
$\mathcal{X}_\sigma$. -/
lemma aggregate_mem (hXσ : IsCompactAggregateSpace G Xσ) {x : Fin N → E}
    (hx : x ∈ G.jointActionSet) : G.aggregate x ∈ Xσ :=
  hXσ.aggregateImage_subset (G.aggregate_mem_aggregateImage hx)

/-- When $\mathcal{G}$ is a convex aggregative game, any set $\mathcal{X}_\sigma$ satisfying
`IsCompactAggregateSpace` is nonempty. -/
lemma nonempty [AddCommMonoid E] [Module ℝ E] (hG : IsConvexAggregativeGame G)
    (hXσ : IsCompactAggregateSpace G Xσ) : Xσ.Nonempty :=
  hG.aggregateImage_nonempty.mono hXσ.aggregateImage_subset

end IsCompactAggregateSpace

/-- When players know the action spaces of all players, the exact aggregate image
$\mathcal{X}_\sigma = \sigma(\mathcal{X}^1 \times \cdots \times \mathcal{X}^N)$ satisfies
`IsCompactAggregateSpace`. -/
theorem isCompactAggregateSpace_aggregateImage {N : ℕ} {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {G : AggregativeGame N E} (hG : IsConvexAggregativeGame G) :
    IsCompactAggregateSpace G G.aggregateImage :=
  ⟨hG.aggregateImage_compact, Subset.rfl⟩

/-! ### 2. Optimal-Transport Ambiguity Sets -/

section AmbiguitySet

variable {E : Type*} [MeasurableSpace E]

/-- The set $\mathcal{P}(\mathcal{X}_\sigma)$ of Borel probability measures on $E$ supported on
$\mathcal{X}_\sigma \subseteq E$ (that is, probability measures $\mu$ with
$\mu(\mathcal{X}_\sigma^{\mathrm{c}}) = 0$). -/
def probMeasuresOn (Xσ : Set E) : Set (Measure E) :=
  {μ : Measure E | IsProbabilityMeasure μ ∧ μ Xσᶜ = 0}

lemma probMeasuresOn_def (Xσ : Set E) :
    probMeasuresOn Xσ = {μ : Measure E | IsProbabilityMeasure μ ∧ μ Xσᶜ = 0} :=
  rfl

@[simp, grind =]
lemma mem_probMeasuresOn_iff {Xσ : Set E} {μ : Measure E} :
    μ ∈ probMeasuresOn Xσ ↔ IsProbabilityMeasure μ ∧ μ Xσᶜ = 0 :=
  Iff.rfl

/-- For any point $\sigma \in \mathcal{X}_\sigma$, the Dirac measure $\delta_\sigma$ belongs to
$\mathcal{P}(\mathcal{X}_\sigma)$. -/
lemma dirac_mem_probMeasuresOn [MeasurableSingletonClass E] {Xσ : Set E} {σ : E} (hσ : σ ∈ Xσ) :
    Measure.dirac σ ∈ probMeasuresOn Xσ := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_⟩
  simp [hσ]

/-- For $\hat\sigma_1, \hat\sigma_2 \in \mathcal{X}_\sigma$ and $\theta \in [0, 1]$, the two-point
convex combination $(1 - \theta)\delta_{\hat\sigma_1} + \theta \delta_{\hat\sigma_2}$ belongs to
$\mathcal{P}(\mathcal{X}_\sigma)$. -/
lemma twoPointDirac_mem_probMeasuresOn [MeasurableSingletonClass E] {Xσ : Set E}
    {σ₁ σ₂ : E} (hσ₁ : σ₁ ∈ Xσ) (hσ₂ : σ₂ ∈ Xσ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ENNReal.ofReal (1 - θ) • Measure.dirac σ₁ + ENNReal.ofReal θ • Measure.dirac σ₂ ∈
      probMeasuresOn Xσ := by
  have h1 : IsProbabilityMeasure (Measure.dirac σ₁) := Measure.dirac.isProbabilityMeasure
  have h2 : IsProbabilityMeasure (Measure.dirac σ₂) := Measure.dirac.isProbabilityMeasure
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hθ₁) hθ₀, sub_add_cancel, ENNReal.ofReal_one]
  · have hcompl₁ : Measure.dirac σ₁ Xσᶜ = 0 := by simp [hσ₁]
    have hcompl₂ : Measure.dirac σ₂ Xσᶜ = 0 := by simp [hσ₂]
    simp [hcompl₁, hcompl₂]

variable [NormedAddCommGroup E]

/-- The type-$p$ extended Wasserstein distance $W_p(\mu, \delta_\sigma)$ between a distribution
$\mu$ and the Dirac distribution $\delta_\sigma$ at $\sigma \in E$. -/
def wassersteinDistToDirac (p : ℝ) (μ : Measure E) (σ : E) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac σ)

lemma wassersteinDistToDirac_def (p : ℝ) (μ : Measure E) (σ : E) :
    wassersteinDistToDirac p μ σ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac σ) :=
  rfl

/-- The Wasserstein ambiguity set
$\mathcal{B}_\varepsilon(\delta_\sigma) := \{\mu \in \mathcal{P}(\mathcal{X}_\sigma) :
W_p(\mu, \delta_\sigma) \le \varepsilon\}$ centered at the nominal Dirac distribution
$\delta_\sigma$. -/
def ambiguitySet (Xσ : Set E) (p ε : ℝ) (σ : E) : Set (Measure E) :=
  {μ ∈ probMeasuresOn Xσ | wassersteinDistToDirac p μ σ ≤ ENNReal.ofReal ε}

lemma ambiguitySet_def (Xσ : Set E) (p ε : ℝ) (σ : E) :
    ambiguitySet Xσ p ε σ =
      {μ ∈ probMeasuresOn Xσ | wassersteinDistToDirac p μ σ ≤ ENNReal.ofReal ε} :=
  rfl

@[simp, grind =]
lemma mem_ambiguitySet_iff {Xσ : Set E} {p ε : ℝ} {σ : E} {μ : Measure E} :
    μ ∈ ambiguitySet Xσ p ε σ ↔
      μ ∈ probMeasuresOn Xσ ∧ wassersteinDistToDirac p μ σ ≤ ENNReal.ofReal ε :=
  Iff.rfl

lemma ambiguitySet_subset_probMeasuresOn (Xσ : Set E) (p ε : ℝ) (σ : E) :
    ambiguitySet Xσ p ε σ ⊆ probMeasuresOn Xσ :=
  fun _ h ↦ h.1

/-- Monotonicity of the ambiguity set $\mathcal{B}_\varepsilon(\delta_\sigma)$ with respect to the
radius $\varepsilon$. -/
lemma ambiguitySet_mono_radius {Xσ : Set E} {p ε₁ ε₂ : ℝ} {σ : E} (hε : ε₁ ≤ ε₂) :
    ambiguitySet Xσ p ε₁ σ ⊆ ambiguitySet Xσ p ε₂ σ :=
  fun _ hμ ↦ ⟨hμ.1, hμ.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- On a second-countable Borel normed space, the Wasserstein distance $W_p(\mu, \delta_\sigma)$ for
any probability measure $\mu$ equals the $L^p(\mu)$ seminorm of
$\hat\sigma \mapsto \mathrm{edist}(\hat\sigma, \sigma)$. -/
theorem wassersteinDistToDirac_eq_eLpNorm [BorelSpace E] [SecondCountableTopology E]
    (p : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] (σ : E) :
    wassersteinDistToDirac p μ σ = eLpNorm (fun σ_hat ↦ edist σ_hat σ) (ENNReal.ofReal p) μ :=
  TauCeti.wassersteinEDist_dirac_right measurable_edist (ENNReal.ofReal p) μ σ

/-- For any $\sigma \in \mathcal{X}_\sigma$ and $\varepsilon \ge 0$, the center Dirac measure
$\delta_\sigma$ belongs to $\mathcal{B}_\varepsilon(\delta_\sigma)$. -/
theorem dirac_mem_ambiguitySet [BorelSpace E] [SecondCountableTopology E]
    {Xσ : Set E} {σ : E} (hσ : σ ∈ Xσ) (p : ℝ) {ε : ℝ} :
    Measure.dirac σ ∈ ambiguitySet Xσ p ε σ := by
  refine ⟨dirac_mem_probMeasuresOn hσ, ?_⟩
  rw [wassersteinDistToDirac_def, TauCeti.wassersteinEDist_self]
  exact zero_le

/-- For any $\sigma \in \mathcal{X}_\sigma$, the ambiguity set
$\mathcal{B}_\varepsilon(\delta_\sigma)$ is nonempty. -/
theorem ambiguitySet_nonempty [BorelSpace E] [SecondCountableTopology E]
    {Xσ : Set E} {σ : E} (hσ : σ ∈ Xσ) (p ε : ℝ) :
    (ambiguitySet Xσ p ε σ).Nonempty :=
  ⟨Measure.dirac σ, dirac_mem_ambiguitySet hσ p⟩

/-- Single-marginal lower Lebesgue integral characterization of membership in the Wasserstein
ambiguity set $\mathcal{B}_\varepsilon(\delta_\sigma)$ for $p \ge 1$ and $\varepsilon \ge 0$:
$W_p(\mu, \delta_\sigma) \le \varepsilon$ if and only if
$\int^- \|\hat\sigma - \sigma\|^p \,\mathrm{d}\mu(\hat\sigma) \le \varepsilon^p$. -/
theorem mem_ambiguitySet_iff_lintegral_le [BorelSpace E] [SecondCountableTopology E]
    {Xσ : Set E} {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) {σ : E} {μ : Measure E} :
    μ ∈ ambiguitySet Xσ p ε σ ↔
      μ ∈ probMeasuresOn Xσ ∧
        ∫⁻ σ_hat, ENNReal.ofReal (‖σ_hat - σ‖ ^ p) ∂μ ≤ ENNReal.ofReal (ε ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun σ_hat : E ↦ edist σ_hat σ) :=
    measurable_id.edist measurable_const
  constructor
  · rintro ⟨hμ, hW⟩
    have : IsProbabilityMeasure μ := hμ.1
    refine ⟨hμ, ?_⟩
    rw [wassersteinDistToDirac_eq_eLpNorm] at hW
    have hrpow : eLpNorm (fun σ_hat ↦ edist σ_hat σ) (ENNReal.ofReal p) μ ^ p ≤
        (ENNReal.ofReal ε) ^ p := ENNReal.rpow_le_rpow hW hp_pos.le
    have heq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) hp0 hptop hmeas.aemeasurable
    rw [ENNReal.toReal_ofReal hp_pos.le] at heq
    rw [heq, ENNReal.ofReal_rpow_of_nonneg hε hp_pos.le] at hrpow
    refine le_trans (le_of_eq (lintegral_congr fun σ_hat ↦ ?_)) hrpow
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  · rintro ⟨hμ, hint⟩
    have : IsProbabilityMeasure μ := hμ.1
    refine ⟨hμ, ?_⟩
    rw [wassersteinDistToDirac_eq_eLpNorm]
    have hlint : ∫⁻ σ_hat, edist σ_hat σ ^ (ENNReal.ofReal p).toReal ∂μ ≤
        (ENNReal.ofReal ε) ^ p := by
      rw [ENNReal.toReal_ofReal hp_pos.le, ENNReal.ofReal_rpow_of_nonneg hε hp_pos.le]
      refine le_trans (le_of_eq (lintegral_congr fun σ_hat ↦ ?_)) hint
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    have heq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) hp0 hptop hmeas.aemeasurable
    rw [← heq, ENNReal.toReal_ofReal hp_pos.le] at hlint
    have hinv := ENNReal.rpow_le_rpow hlint (inv_nonneg.mpr hp_pos.le)
    rwa [ENNReal.rpow_rpow_inv hp_pos.ne', ENNReal.rpow_rpow_inv hp_pos.ne'] at hinv

/-- Every measure $\mu \in \mathcal{P}(\mathcal{X}_\sigma)$ supported on a compact set
$\mathcal{X}_\sigma$ integrates every continuous real-valued function $f : E \to \mathbb{R}$. -/
theorem integrable_of_mem_probMeasuresOn [BorelSpace E] {Xσ : Set E} (hXσ : IsCompact Xσ)
    {μ : Measure E} (hμ : μ ∈ probMeasuresOn Xσ) {f : E → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases Xσ.eq_empty_or_nonempty with rfl | hne
  · exfalso
    have h1 : μ univ = 0 := by simpa using hμ.2
    have h2 : μ univ = 1 := measure_univ
    exact zero_ne_one (h1.symm.trans h2)
  · obtain ⟨x₀, hx₀, hmax⟩ := hXσ.exists_isMaxOn hne (continuous_norm.comp hf).continuousOn
    refine Integrable.of_mem_Icc (-‖f x₀‖) ‖f x₀‖ hf.aemeasurable ?_
    have hae : ∀ᵐ x ∂μ, x ∈ Xσ := ae_iff.mpr hμ.2
    filter_upwards [hae] with x hx
    have hle : ‖f x‖ ≤ ‖f x₀‖ := hmax hx
    rw [Real.norm_eq_abs] at hle
    exact ⟨neg_le_of_abs_le hle, le_of_abs_le hle⟩

/-- On a compact set $\mathcal{X}_\sigma$, a measure $\mu \in \mathcal{P}(\mathcal{X}_\sigma)$
belongs to $\mathcal{B}_\varepsilon(\delta_\sigma)$ (for $p \ge 1$ and $\varepsilon \ge 0$) if and
only if its Bochner integral satisfies
$\int \|\hat\sigma - \sigma\|^p \,\mathrm{d}\mu(\hat\sigma) \le \varepsilon^p$. -/
theorem mem_ambiguitySet_iff_integral_le [BorelSpace E] [SecondCountableTopology E]
    {Xσ : Set E} (hXσ : IsCompact Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) {σ : E}
    {μ : Measure E} :
    μ ∈ ambiguitySet Xσ p ε σ ↔
      μ ∈ probMeasuresOn Xσ ∧ ∫ σ_hat, ‖σ_hat - σ‖ ^ p ∂μ ≤ ε ^ p := by
  rw [mem_ambiguitySet_iff_lintegral_le hp hε]
  refine and_congr_right fun hμ ↦ ?_
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcont : Continuous (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) :=
    (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hint : Integrable (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) μ :=
    integrable_of_mem_probMeasuresOn hXσ hμ hcont
  have hnn : 0 ≤ᵐ[μ] fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p :=
    Eventually.of_forall fun σ_hat ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hε p)]

/-- When $\varepsilon = 0$ and $p \ge 1$, the ambiguity set $\mathcal{B}_0(\delta_\sigma)$ for
$\sigma \in \mathcal{X}_\sigma$ collapses to the singleton $\{\delta_\sigma\}$. -/
theorem ambiguitySet_zero_eq_singleton_dirac [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {Xσ : Set E} {σ : E} (hσ : σ ∈ Xσ) {p : ℝ} (hp : 1 ≤ p) :
    ambiguitySet Xσ p 0 σ = {Measure.dirac σ} := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  ext μ
  simp only [mem_ambiguitySet_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμ, hW⟩
    have : IsProbabilityMeasure μ := hμ.1
    exact (TauCeti.wassersteinEDist_eq_zero_iff hp0 hptop μ (Measure.dirac σ)).mp hW
  · rintro rfl
    exact ⟨dirac_mem_probMeasuresOn hσ, TauCeti.wassersteinEDist_self _ (Measure.dirac σ)⟩

/-- When $\varepsilon$ is at least the maximum distance from $\sigma$ to points of
$\mathcal{X}_\sigma$ (corresponding to the large-radius / $\varepsilon \to +\infty$ limit), the
ambiguity set $\mathcal{B}_\varepsilon(\delta_\sigma)$ contains every probability distribution
$\mu \in \mathcal{P}(\mathcal{X}_\sigma)$. -/
theorem ambiguitySet_eq_probMeasuresOn_of_dist_le [BorelSpace E] [SecondCountableTopology E]
    {Xσ : Set E} (hXσ : IsCompact Xσ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) {σ : E}
    (hdiam : ∀ σ_hat ∈ Xσ, ‖σ_hat - σ‖ ≤ ε) :
    ambiguitySet Xσ p ε σ = probMeasuresOn Xσ := by
  ext μ
  rw [mem_ambiguitySet_iff_integral_le hXσ hp hε]
  refine ⟨fun h ↦ h.1, fun hμ ↦ ⟨hμ, ?_⟩⟩
  have : IsProbabilityMeasure μ := hμ.1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcont : Continuous (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) :=
    (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hint : Integrable (fun σ_hat : E ↦ ‖σ_hat - σ‖ ^ p) μ :=
    integrable_of_mem_probMeasuresOn hXσ hμ hcont
  have hae : ∀ᵐ σ_hat ∂μ, σ_hat ∈ Xσ := ae_iff.mpr hμ.2
  have hbound : ∀ᵐ σ_hat ∂μ, ‖σ_hat - σ‖ ^ p ≤ ε ^ p := by
    filter_upwards [hae] with σ_hat hσ_hat
    exact Real.rpow_le_rpow (norm_nonneg _) (hdiam σ_hat hσ_hat) hp_pos.le
  calc ∫ σ_hat, ‖σ_hat - σ‖ ^ p ∂μ
      ≤ ∫ _, ε ^ p ∂μ := integral_mono_ae hint (integrable_const (ε ^ p)) hbound
    _ = ε ^ p := by simp

/-- Deterministic perturbations $\delta_{\hat\sigma}$ with $\hat\sigma \in \mathcal{X}_\sigma$
and $\|\hat\sigma - \sigma\| \le \varepsilon$ ($p \ge 1$, $\varepsilon \ge 0$) belong to the
Wasserstein ambiguity ball $\mathcal{B}_\varepsilon(\delta_\sigma)$. -/
theorem dirac_mem_ambiguitySet_of_dist_le [BorelSpace E] [SecondCountableTopology E]
    {Xσ : Set E} {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) {σ σ_hat : E}
    (hσ_hat : σ_hat ∈ Xσ) (hdist : ‖σ_hat - σ‖ ≤ ε) :
    Measure.dirac σ_hat ∈ ambiguitySet Xσ p ε σ := by
  rw [mem_ambiguitySet_iff_lintegral_le hp hε]
  refine ⟨dirac_mem_probMeasuresOn hσ_hat, ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmeas : Measurable (fun s : E ↦ ENNReal.ofReal (‖s - σ‖ ^ p)) :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hp_pos.le)).measurable
  rw [lintegral_dirac' _ hmeas]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hdist hp_pos.le)

end AmbiguitySet

/-! ### 3. Pure Strategically Robust Wardrop Equilibrium and Augmented Game -/

section Equilibrium

variable {N : ℕ} {E : Type*}

namespace AggregativeGame

/-- Player $i$'s expected cost $\mathbb{E}^{\hat\sigma \sim \mu}[J^i(x^i, \hat\sigma)]$ under an
aggregate distribution $\mu$. -/
def expectedCost [MeasurableSpace E] (G : AggregativeGame N E) (i : Fin N) (x_i : E)
    (μ : Measure E) : ℝ :=
  ∫ σ_hat, G.cost i x_i σ_hat ∂μ

lemma expectedCost_def [MeasurableSpace E] (G : AggregativeGame N E) (i : Fin N) (x_i : E)
    (μ : Measure E) :
    G.expectedCost i x_i μ = ∫ σ_hat, G.cost i x_i σ_hat ∂μ :=
  rfl

@[simp]
lemma expectedCost_dirac [MeasurableSpace E] [MeasurableSingletonClass E]
    (G : AggregativeGame N E) (i : Fin N) (x_i σ : E) :
    G.expectedCost i x_i (Measure.dirac σ) = G.cost i x_i σ :=
  integral_dirac _ σ

/-- Player $i$'s worst-case expected cost
$\bar{J}^i(x^i, \sigma) := \sup_{\mu \in \mathcal{B}_\varepsilon(\delta_\sigma)}
\mathbb{E}^{\hat\sigma \sim \mu}[J^i(x^i, \hat\sigma)]$ against all aggregate distributions in the
Wasserstein ambiguity set $\mathcal{B}_\varepsilon(\delta_\sigma)$. -/
def worstCaseCost [NormedAddCommGroup E] [MeasurableSpace E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε : ℝ) (i : Fin N) (x_i σ : E) : ℝ :=
  sSup (G.expectedCost i x_i '' ambiguitySet Xσ p ε σ)

lemma worstCaseCost_def [NormedAddCommGroup E] [MeasurableSpace E] (G : AggregativeGame N E)
    (Xσ : Set E) (p ε : ℝ) (i : Fin N) (x_i σ : E) :
    G.worstCaseCost Xσ p ε i x_i σ = sSup (G.expectedCost i x_i '' ambiguitySet Xσ p ε σ) :=
  rfl

/-- Pure strategically robust Wardrop equilibrium of an aggregative game
$\mathcal{G}(\{\mathcal{X}^i, J^i\}_{i=1}^N, \sigma)$ with set $\mathcal{X}_\sigma$, Wasserstein
exponent $p$, and robustness level $\varepsilon \ge 0$: an action profile
$x_W = (x_W^1, \ldots, x_W^N) \in \mathcal{X}^1 \times \cdots \times \mathcal{X}^N$ such that for
all $i \in \{1, \ldots, N\}$,
$x_W^i \in \mathrm{argmin}_{x^i \in \mathcal{X}^i}
\sup_{\mu \in \mathcal{B}_\varepsilon(\delta_{\sigma(x_W)})}
\mathbb{E}^{\hat\sigma \sim \mu}[J^i(x^i, \hat\sigma)]$. -/
def IsStrategicallyRobustWardropEquilibrium [NormedAddCommGroup E] [MeasurableSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (xW : Fin N → E) : Prop :=
  xW ∈ G.jointActionSet ∧
    ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
      G.worstCaseCost Xσ p ε i (xW i) (G.aggregate xW) ≤
        G.worstCaseCost Xσ p ε i x_i (G.aggregate xW)

lemma isStrategicallyRobustWardropEquilibrium_def [NormedAddCommGroup E] [MeasurableSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (xW : Fin N → E) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p ε xW ↔
      xW ∈ G.jointActionSet ∧
        ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
          G.worstCaseCost Xσ p ε i (xW i) (G.aggregate xW) ≤
            G.worstCaseCost Xσ p ε i x_i (G.aggregate xW) :=
  Iff.rfl

/-- Player $i$'s strategically robust best-response correspondence
$r_{\mathrm{sr}}^i(\sigma) := \mathrm{argmin}_{x^i \in \mathcal{X}^i} \bar{J}^i(x^i, \sigma)$. -/
def strategicallyRobustBestResponse [NormedAddCommGroup E] [MeasurableSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) (σ : E) : Set E :=
  {x_i ∈ G.actionSet i |
    ∀ y_i ∈ G.actionSet i, G.worstCaseCost Xσ p ε i x_i σ ≤ G.worstCaseCost Xσ p ε i y_i σ}

lemma strategicallyRobustBestResponse_def [NormedAddCommGroup E] [MeasurableSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) (σ : E) :
    G.strategicallyRobustBestResponse Xσ p ε i σ =
      {x_i ∈ G.actionSet i |
        ∀ y_i ∈ G.actionSet i,
          G.worstCaseCost Xσ p ε i x_i σ ≤ G.worstCaseCost Xσ p ε i y_i σ} :=
  rfl

@[simp, grind =]
lemma mem_strategicallyRobustBestResponse_iff [NormedAddCommGroup E] [MeasurableSpace E]
    {G : AggregativeGame N E} {Xσ : Set E} {p ε : ℝ} {i : Fin N} {σ x_i : E} :
    x_i ∈ G.strategicallyRobustBestResponse Xσ p ε i σ ↔
      x_i ∈ G.actionSet i ∧
        ∀ y_i ∈ G.actionSet i,
          G.worstCaseCost Xσ p ε i x_i σ ≤ G.worstCaseCost Xσ p ε i y_i σ :=
  Iff.rfl

/-- Player $i$'s strategically robust best-response set equals the `GameTheory.argmaxOn`
correspondence of the negated worst-case cost $-\bar{J}^i(\cdot, \sigma)$ on $\mathcal{X}^i$. -/
lemma strategicallyRobustBestResponse_eq_argmaxOn [NormedAddCommGroup E] [MeasurableSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) :
    G.strategicallyRobustBestResponse Xσ p ε i =
      GameTheory.argmaxOn (G.actionSet i) (fun σ x_i ↦ -G.worstCaseCost Xσ p ε i x_i σ) := by
  ext σ x_i
  simp [GameTheory.mem_argmaxOn_iff, neg_le_neg_iff]

/-- Characterization of `IsStrategicallyRobustWardropEquilibrium` via
`strategicallyRobustBestResponse`: $x_W \in \mathcal{X}$ is a pure strategically robust Wardrop
equilibrium if and only if $x_W^i \in r_{\mathrm{sr}}^i(\sigma(x_W))$ for every player $i$. -/
lemma isStrategicallyRobustWardropEquilibrium_iff_mem_strategicallyRobustBestResponse
    [NormedAddCommGroup E] [MeasurableSpace E]
    (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (xW : Fin N → E) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p ε xW ↔
      ∀ i : Fin N, xW i ∈ G.strategicallyRobustBestResponse Xσ p ε i (G.aggregate xW) := by
  simp only [IsStrategicallyRobustWardropEquilibrium, mem_jointActionSet_iff,
    mem_strategicallyRobustBestResponse_iff, forall_and]

/-- Standard (non-robust) pure Wardrop equilibrium of an aggregative game
$\mathcal{G}(\{\mathcal{X}^i, J^i\}_{i=1}^N, \sigma)$: an action profile
$x_W \in \mathcal{X}^1 \times \cdots \times \mathcal{X}^N$ such that for all $i$,
$x_W^i \in \mathrm{argmin}_{x^i \in \mathcal{X}^i} J^i(x^i, \sigma(x_W))$. -/
def IsWardropEquilibrium (G : AggregativeGame N E) (xW : Fin N → E) : Prop :=
  xW ∈ G.jointActionSet ∧
    ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
      G.cost i (xW i) (G.aggregate xW) ≤ G.cost i x_i (G.aggregate xW)

lemma isWardropEquilibrium_def (G : AggregativeGame N E) (xW : Fin N → E) :
    G.IsWardropEquilibrium xW ↔
      xW ∈ G.jointActionSet ∧
        ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
          G.cost i (xW i) (G.aggregate xW) ≤ G.cost i x_i (G.aggregate xW) :=
  Iff.rfl

/-- Security strategy profile with respect to an aggregate set $\mathcal{X}_\sigma$: an action
profile $x_W \in \mathcal{X}$ such that each player $i$ minimizes their deterministic
worst-case cost $\sup_{\hat\sigma \in \mathcal{X}_\sigma} J^i(x^i, \hat\sigma)$ over
$x^i \in \mathcal{X}^i$. -/
def IsSecurityStrategy (G : AggregativeGame N E) (Xσ : Set E) (xW : Fin N → E) : Prop :=
  xW ∈ G.jointActionSet ∧
    ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
      sSup ((G.cost i (xW i)) '' Xσ) ≤ sSup ((G.cost i x_i) '' Xσ)

lemma isSecurityStrategy_def (G : AggregativeGame N E) (Xσ : Set E) (xW : Fin N → E) :
    G.IsSecurityStrategy Xσ xW ↔
      xW ∈ G.jointActionSet ∧
        ∀ i : Fin N, ∀ x_i ∈ G.actionSet i,
          sSup ((G.cost i (xW i)) '' Xσ) ≤ sSup ((G.cost i x_i) '' Xσ) :=
  Iff.rfl

/-- When $\varepsilon = 0$ and $\sigma \in \mathcal{X}_\sigma$ ($p \ge 1$), the worst-case expected
cost $\bar{J}^i(x^i, \sigma)$ reduces to the nominal cost $J^i(x^i, \sigma)$. -/
theorem worstCaseCost_zero [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (G : AggregativeGame N E) {Xσ : Set E} {σ : E} (hσ : σ ∈ Xσ) {p : ℝ} (hp : 1 ≤ p)
    (i : Fin N) (x_i : E) :
    G.worstCaseCost Xσ p 0 i x_i σ = G.cost i x_i σ := by
  rw [worstCaseCost_def, ambiguitySet_zero_eq_singleton_dirac hσ hp, Set.image_singleton,
    csSup_singleton, expectedCost_dirac]

/-- When $\varepsilon = 0$ ($p \ge 1$, $\sigma(\mathcal{X}) \subseteq \mathcal{X}_\sigma$), a pure
strategically robust Wardrop equilibrium coincides with a standard pure Wardrop equilibrium. -/
theorem isStrategicallyRobustWardropEquilibrium_zero_iff [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (G : AggregativeGame N E) {Xσ : Set E}
    (hXσ : G.aggregateImage ⊆ Xσ) {p : ℝ} (hp : 1 ≤ p) (xW : Fin N → E) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p 0 xW ↔ G.IsWardropEquilibrium xW := by
  rw [isStrategicallyRobustWardropEquilibrium_def, isWardropEquilibrium_def]
  refine and_congr_right fun hxW ↦ ?_
  have hσ : G.aggregate xW ∈ Xσ := hXσ (G.aggregate_mem_aggregateImage hxW)
  refine forall_congr' fun i ↦ forall₂_congr fun x_i _ ↦ ?_
  rw [G.worstCaseCost_zero hσ hp, G.worstCaseCost_zero hσ hp]

/-- For any compact $\mathcal{X}_\sigma \subseteq E$ and continuous $J^i(x^i, \cdot)$, the image of
$\mathcal{P}(\mathcal{X}_\sigma)$ under
$\mu \mapsto \mathbb{E}^{\hat\sigma \sim \mu}[J^i(x^i, \hat\sigma)]$
is bounded above by $\sup_{\hat\sigma \in \mathcal{X}_\sigma} J^i(x^i, \hat\sigma)$. -/
theorem expectedCost_le_sSup [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (G : AggregativeGame N E)
    (hG : IsConvexAggregativeGame G) {Xσ : Set E} (hXσ : IsCompact Xσ) (i : Fin N) (x_i : E)
    {μ : Measure E} (hμ : μ ∈ probMeasuresOn Xσ) :
    G.expectedCost i x_i μ ≤ sSup ((G.cost i x_i) '' Xσ) := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases Xσ.eq_empty_or_nonempty with rfl | hne
  · exfalso
    have h1 : μ univ = 0 := by simpa using hμ.2
    have h2 : μ univ = 1 := measure_univ
    exact zero_ne_one (h1.symm.trans h2)
  · have hbdd : BddAbove ((G.cost i x_i) '' Xσ) :=
      (hXσ.image (hG.continuous_cost_right i x_i)).bddAbove
    have hint : Integrable (G.cost i x_i) μ :=
      integrable_of_mem_probMeasuresOn hXσ hμ (hG.continuous_cost_right i x_i)
    have hae : ∀ᵐ σ_hat ∂μ, σ_hat ∈ Xσ := ae_iff.mpr hμ.2
    have hle : ∀ᵐ σ_hat ∂μ, G.cost i x_i σ_hat ≤ sSup ((G.cost i x_i) '' Xσ) := by
      filter_upwards [hae] with σ_hat hσ_hat
      exact le_csSup hbdd (Set.mem_image_of_mem _ hσ_hat)
    calc G.expectedCost i x_i μ
        ≤ ∫ _, sSup ((G.cost i x_i) '' Xσ) ∂μ :=
          integral_mono_ae hint (integrable_const _) hle
      _ = sSup ((G.cost i x_i) '' Xσ) := by simp

/-- When $\varepsilon$ is at least the radius of $\mathcal{X}_\sigma$ around $\sigma$
(corresponding to the large-radius / $\varepsilon \to +\infty$ limit), the worst-case expected cost
$\bar{J}^i(x^i, \sigma)$ equals the deterministic worst-case security cost
$\sup_{\hat\sigma \in \mathcal{X}_\sigma} J^i(x^i, \hat\sigma)$. -/
theorem worstCaseCost_eq_sSup_of_dist_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ_comp : IsCompact Xσ) (hXσ_ne : Xσ.Nonempty) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) {σ : E}
    (hdiam : ∀ σ_hat ∈ Xσ, ‖σ_hat - σ‖ ≤ ε) (i : Fin N) (x_i : E) :
    G.worstCaseCost Xσ p ε i x_i σ = sSup ((G.cost i x_i) '' Xσ) := by
  rw [worstCaseCost_def, ambiguitySet_eq_probMeasuresOn_of_dist_le hXσ_comp hp hε hdiam]
  obtain ⟨σ_max, hσ_max_mem, hσ_max⟩ :=
    hXσ_comp.exists_isMaxOn hXσ_ne (hG.continuous_cost_right i x_i).continuousOn
  have hbdd_Xσ : BddAbove ((G.cost i x_i) '' Xσ) :=
    (hXσ_comp.image (hG.continuous_cost_right i x_i)).bddAbove
  have hne_prob : (G.expectedCost i x_i '' probMeasuresOn Xσ).Nonempty :=
    ⟨G.expectedCost i x_i (Measure.dirac σ_max),
      Set.mem_image_of_mem _ (dirac_mem_probMeasuresOn hσ_max_mem)⟩
  have hbdd_prob : BddAbove (G.expectedCost i x_i '' probMeasuresOn Xσ) := by
    refine ⟨sSup ((G.cost i x_i) '' Xσ), ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact G.expectedCost_le_sSup hG hXσ_comp i x_i hμ
  refine le_antisymm (csSup_le hne_prob ?_) (csSup_le (hXσ_ne.image _) ?_)
  · rintro _ ⟨μ, hμ, rfl⟩
    exact G.expectedCost_le_sSup hG hXσ_comp i x_i hμ
  · rintro _ ⟨σ_hat, hσ_hat, rfl⟩
    rw [← G.expectedCost_dirac i x_i σ_hat]
    exact le_csSup hbdd_prob (Set.mem_image_of_mem _ (dirac_mem_probMeasuresOn hσ_hat))

/-- When $\varepsilon$ exceeds the diameter of the compact aggregate set $\mathcal{X}_\sigma$
(with $\sigma(\mathcal{X}) \subseteq \mathcal{X}_\sigma$, $p \ge 1$), pure strategically robust
Wardrop equilibria coincide with deterministic worst-case security strategies over
$\mathcal{X}_\sigma$. -/
theorem isStrategicallyRobustWardropEquilibrium_iff_isSecurityStrategy_of_dist_le
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ_comp : IsCompact Xσ) (hXσ_ne : Xσ.Nonempty) (hXσ_sub : G.aggregateImage ⊆ Xσ)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    (hdiam : ∀ σ ∈ Xσ, ∀ σ_hat ∈ Xσ, ‖σ_hat - σ‖ ≤ ε) (xW : Fin N → E) :
    G.IsStrategicallyRobustWardropEquilibrium Xσ p ε xW ↔ G.IsSecurityStrategy Xσ xW := by
  rw [isStrategicallyRobustWardropEquilibrium_def, isSecurityStrategy_def]
  refine and_congr_right fun hxW ↦ ?_
  have hσ : G.aggregate xW ∈ Xσ := hXσ_sub (G.aggregate_mem_aggregateImage hxW)
  refine forall_congr' fun i ↦ forall₂_congr fun x_i _ ↦ ?_
  rw [G.worstCaseCost_eq_sSup_of_dist_le hG hXσ_comp hXσ_ne hp hε (hdiam _ hσ),
    G.worstCaseCost_eq_sSup_of_dist_le hG hXσ_comp hXσ_ne hp hε (hdiam _ hσ)]

/-! ### 4. Carrier Definitions for the Augmented Equivalent Game $\mathcal{G}_\varepsilon$ -/

/-- The dual multiplier upper bound
$M^i := 2 \max_{x^i \in \mathcal{X}^i, \sigma \in \mathcal{X}_\sigma}
|J^i(x^i, \sigma)| / \varepsilon^p$
for player $i$ in the augmented game $\mathcal{G}_\varepsilon$. -/
def dualBound (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) : ℝ :=
  2 * sSup ((fun q : E × E ↦ |G.cost i q.1 q.2|) '' (G.actionSet i ×ˢ Xσ)) / (ε ^ p)

lemma dualBound_def (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) :
    G.dualBound Xσ p ε i =
      2 * sSup ((fun q : E × E ↦ |G.cost i q.1 q.2|) '' (G.actionSet i ×ˢ Xσ)) / (ε ^ p) :=
  rfl

/-- Under `IsConvexAggregativeGame` and `IsCompactAggregateSpace`, the dual bound $M^i$ is
nonnegative for $\varepsilon > 0$. -/
lemma dualBound_nonneg [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (G : AggregativeGame N E) (hG : IsConvexAggregativeGame G) {Xσ : Set E}
    (hXσ : IsCompactAggregateSpace G Xσ) (p : ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    0 ≤ G.dualBound Xσ p ε i := by
  rw [dualBound_def]
  obtain ⟨x₀, hx₀⟩ := hG.actionSet_nonempty i
  obtain ⟨σ₀, hσ₀⟩ := hXσ.nonempty hG
  have hcomp : IsCompact (G.actionSet i ×ˢ Xσ) := (hG.actionSet_compact i).prod hXσ.isCompact
  have hcont : Continuous (fun q : E × E ↦ |G.cost i q.1 q.2|) :=
    continuous_abs.comp (hG.cost_continuous i)
  have hbdd : BddAbove ((fun q : E × E ↦ |G.cost i q.1 q.2|) '' (G.actionSet i ×ˢ Xσ)) :=
    (hcomp.image hcont).bddAbove
  have hsup_nonneg :
      0 ≤ sSup ((fun q : E × E ↦ |G.cost i q.1 q.2|) '' (G.actionSet i ×ˢ Xσ)) :=
    le_trans (abs_nonneg (G.cost i x₀ σ₀))
      (le_csSup hbdd (Set.mem_image_of_mem _ (Set.mk_mem_prod hx₀ hσ₀)))
  exact div_nonneg (mul_nonneg zero_le_two hsup_nonneg) (Real.rpow_pos_of_pos hε p).le

/-- Player $i$'s augmented action space
$\tilde{\mathcal{X}}_\varepsilon^i := \mathcal{X}^i \times [0, M^i] \subseteq E \times \mathbb{R}$
in the equivalent convex aggregative game $\mathcal{G}_\varepsilon$. -/
def augmentedActionSet (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) :
    Set (E × ℝ) :=
  G.actionSet i ×ˢ Set.Icc 0 (G.dualBound Xσ p ε i)

lemma augmentedActionSet_def (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) (i : Fin N) :
    G.augmentedActionSet Xσ p ε i = G.actionSet i ×ˢ Set.Icc 0 (G.dualBound Xσ p ε i) :=
  rfl

@[simp, grind =]
lemma mem_augmentedActionSet_iff {G : AggregativeGame N E} {Xσ : Set E} {p ε : ℝ} {i : Fin N}
    {z : E × ℝ} :
    z ∈ G.augmentedActionSet Xσ p ε i ↔
      z.1 ∈ G.actionSet i ∧ z.2 ∈ Set.Icc 0 (G.dualBound Xσ p ε i) :=
  Iff.rfl

/-- Player $i$'s augmented cost function
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma) :=
\sup_{\hat\sigma \in \mathcal{X}_\sigma}
\{J^i(x^i, \hat\sigma) - \lambda^i \|\sigma - \hat\sigma\|^p\}
+ \lambda^i \varepsilon^p$ in the equivalent convex aggregative game $\mathcal{G}_\varepsilon$. -/
def augmentedCost [NormedAddCommGroup E] (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ)
    (i : Fin N) (z : E × ℝ) (σ : E) : ℝ :=
  sSup ((fun σ_hat : E ↦ G.cost i z.1 σ_hat - z.2 * ‖σ - σ_hat‖ ^ p) '' Xσ) + z.2 * (ε ^ p)

lemma augmentedCost_def [NormedAddCommGroup E] (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ)
    (i : Fin N) (z : E × ℝ) (σ : E) :
    G.augmentedCost Xσ p ε i z σ =
      sSup ((fun σ_hat : E ↦ G.cost i z.1 σ_hat - z.2 * ‖σ - σ_hat‖ ^ p) '' Xσ) + z.2 * (ε ^ p) :=
  rfl

/-- The equivalent augmented aggregative game $\mathcal{G}_\varepsilon$ with action spaces
$\tilde{\mathcal{X}}_\varepsilon^i = \mathcal{X}^i \times [0, M^i]$, aggregate map
$\tilde\sigma_\varepsilon((x^1, \lambda^1), \ldots, (x^N, \lambda^N)) = \sigma(x^1, \ldots, x^N)$,
and cost functions $\tilde{J}_\varepsilon^i((x^i, \lambda^i), (\sigma, \mu_\sigma)) =
\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ embedded in $E \times \mathbb{R}$. -/
def augmentedGame [NormedAddCommGroup E] (G : AggregativeGame N E) (Xσ : Set E) (p ε : ℝ) :
    AggregativeGame N (E × ℝ) where
  actionSet := G.augmentedActionSet Xσ p ε
  aggregate := fun z ↦ (G.aggregate (fun i ↦ (z i).1), 0)
  cost := fun i z σ_pair ↦ G.augmentedCost Xσ p ε i z σ_pair.1

@[simp]
lemma augmentedGame_actionSet [NormedAddCommGroup E] (G : AggregativeGame N E) (Xσ : Set E)
    (p ε : ℝ) (i : Fin N) :
    (G.augmentedGame Xσ p ε).actionSet i = G.augmentedActionSet Xσ p ε i :=
  rfl

@[simp]
lemma augmentedGame_aggregate [NormedAddCommGroup E] (G : AggregativeGame N E) (Xσ : Set E)
    (p ε : ℝ) (z : Fin N → E × ℝ) :
    (G.augmentedGame Xσ p ε).aggregate z = (G.aggregate (fun i ↦ (z i).1), 0) :=
  rfl

@[simp]
lemma augmentedGame_cost [NormedAddCommGroup E] (G : AggregativeGame N E) (Xσ : Set E)
    (p ε : ℝ) (i : Fin N) (z σ_pair : E × ℝ) :
    (G.augmentedGame Xσ p ε).cost i z σ_pair = G.augmentedCost Xσ p ε i z σ_pair.1 :=
  rfl

end AggregativeGame

end Equilibrium

end Papers.arxiv_2604_23669

end

end
