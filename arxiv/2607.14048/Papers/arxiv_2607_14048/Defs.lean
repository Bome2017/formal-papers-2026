module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Core Definitions for Discrete-Time SIS Networks and Community Threshold Sets

This module centralizes all paper-level definitions from Hoang Phi Dung and Nguyen Hong Phuc,
*An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`), together with definitional
expansion and `@[simp]` evaluation lemmas so downstream modules never unfold imported defs:

- **Section 2**: `uninfectedNeighborProb`, `uninfectedAdjMatrixProb`,
  `sisStep`, `sisTrajectory`, `NodeState`, `nodalTransitionProb`, `wangSisStep`,
  `effectiveSpreadingRate`, `globalEpidemicThreshold`, `sisLinearMatrix`,
  `DiesOutExponentially`, `PersistsOverTime`, `IsEpidemicThreshold`.
- **Section 3**: `localEpidemicThreshold`, `IsCommunityPartition`,
  `epidemicThresholdTuple`, `sortedEpidemicThresholdSet`.
- **Section 4**: `communityRank`, `communityCard`, `communityInternalEdges`,
  `communityThresholdGap`, `aggregateInfectionQuantity`.

## Main declarations

- **SIS dynamics & Figure 1**: `uninfectedNeighborProb`, `uninfectedNeighborProb_def`,
  `uninfectedAdjMatrixProb`, `uninfectedAdjMatrixProb_def`, `sisStep`, `sisStep_def`,
  `sisTrajectory`, `sisTrajectory_zero`, `sisTrajectory_succ`, `NodeState`,
  `nodalTransitionProb`, `nodalTransitionProb_susceptible_susceptible`,
  `nodalTransitionProb_susceptible_infective`, `nodalTransitionProb_infective_susceptible`,
  `nodalTransitionProb_infective_infective`, `wangSisStep`, `wangSisStep_def`.
- **Epidemic thresholds**: `effectiveSpreadingRate`, `effectiveSpreadingRate_def`,
  `globalEpidemicThreshold`, `globalEpidemicThreshold_def`, `sisLinearMatrix`,
  `sisLinearMatrix_def`, `DiesOutExponentially`, `diesOutExponentially_iff`,
  `PersistsOverTime`, `persistsOverTime_iff`, `IsEpidemicThreshold`, `isEpidemicThreshold_iff`.
- **Community threshold set & Section 4 metrics**: `localEpidemicThreshold`,
  `localEpidemicThreshold_def`, `IsCommunityPartition`, `isCommunityPartition_iff`,
  `IsCommunityPartition.pairwise_disjoint`, `IsCommunityPartition.iUnion_eq_univ`,
  `IsCommunityPartition.nontrivial`, `IsCommunityPartition.connected`,
  `epidemicThresholdTuple`, `epidemicThresholdTuple_def`, `sortedEpidemicThresholdSet`,
  `sortedEpidemicThresholdSet_def`, `communityRank`, `communityRank_def`, `communityCard`,
  `communityCard_def`, `communityInternalEdges`, `communityInternalEdges_def`,
  `communityThresholdGap`, `communityThresholdGap_def`, `aggregateInfectionQuantity`,
  `aggregateInfectionQuantity_def`.

## Source correspondence

Corresponds to definitions in `Dung-Phuc-Eidt2026.tex`:
- `\label{neighborhood-infected}` (lines 171–175): `uninfectedNeighborProb`,
  `uninfectedAdjMatrixProb`.
- `\label{main-model}` & `\label{fig:sis_transition_diagram}` (lines 180–244):
  `sisStep`, `sisTrajectory`, `NodeState`, `nodalTransitionProb`.
- Remark 1(i) (lines 246–251): `wangSisStep`.
- `\label{threshold}` (Definition 1, lines 254–260): `effectiveSpreadingRate`,
  `DiesOutExponentially`, `PersistsOverTime`, `IsEpidemicThreshold`.
- `\label{eigen}` (Definition 2, lines 265–269): `globalEpidemicThreshold`.
- `\label{thresholdprofile}` (Definition 3, lines 272–285): `localEpidemicThreshold`,
  `IsCommunityPartition`, `epidemicThresholdTuple`, `sortedEpidemicThresholdSet`.
- Section 4.2 & 4.3 (lines 398–477): `communityCard`, `communityInternalEdges`,
  `communityThresholdGap`, `communityRank`, `aggregateInfectionQuantity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter Function

/-! ### 1. Discrete-Time SIS Dynamics & Nodal States -/

section SISDefs

variable {V : Type*} [Fintype V]

/-- The probability `∏_{j ∈ N(i)} (1 - β p_j)` that node `i` is not infected by any of its
neighbors in `G` during a single time step given infection probability vector `p : V → ℝ`
and transmission rate `β`. -/
def uninfectedNeighborProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  ∏ j ∈ G.neighborFinset i, (1 - β * p j)

/-- Definitional expansion of `uninfectedNeighborProb`. -/
theorem uninfectedNeighborProb_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (p : V → ℝ) (i : V) :
    uninfectedNeighborProb G β p i = ∏ j ∈ G.neighborFinset i, (1 - β * p j) := by
  rfl

/-- The full-product form `∏_{j ∈ V} (1 - β A_{ij} p_j)` of the probability that node `i`
resists infection from all neighbors, expressed via `G.adjMatrix ℝ`. -/
def uninfectedAdjMatrixProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  ∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j)

/-- Definitional expansion of `uninfectedAdjMatrixProb`. -/
theorem uninfectedAdjMatrixProb_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (p : V → ℝ) (i : V) :
    uninfectedAdjMatrixProb G β p i = ∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j) := by
  rfl

/-- One-step nonlinear discrete-time SIS update (Chakrabarti et al. 2008):
`p_i(t + 1) = 1 - [(1 - p_i(t)) + δ p_i(t)] ∏_{j=1}^n (1 - β A_{ij} p_j(t))`. -/
def sisStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  1 - ((1 - p i) + δ * p i) * uninfectedAdjMatrixProb G β p i

/-- Definitional expansion of `sisStep`. -/
theorem sisStep_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    sisStep G β δ p i =
      1 - ((1 - p i) + δ * p i) * uninfectedAdjMatrixProb G β p i := by
  rfl

/-- Discrete-time SIS infection probability trajectory `t ↦ p(t)` starting from initial vector
`p₀ : V → ℝ`. -/
def sisTrajectory (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => p₀
  | t + 1 => sisStep G β δ (sisTrajectory G β δ p₀ t)

/-- Initial state `t = 0` of `sisTrajectory`. -/
@[simp]
theorem sisTrajectory_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p₀ : V → ℝ) :
    sisTrajectory G β δ p₀ 0 = p₀ := by
  rfl

/-- One-step recurrence `t + 1` of `sisTrajectory`. -/
@[simp]
theorem sisTrajectory_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p₀ : V → ℝ) (t : ℕ) :
    sisTrajectory G β δ p₀ (t + 1) = sisStep G β δ (sisTrajectory G β δ p₀ t) := by
  rfl

/-- The two discrete nodal states in the SIS Markov transition diagram: Susceptible (`S`) and
Infective (`I`). -/
inductive NodeState
  | susceptible
  | infective
  deriving DecidableEq, Repr

/-- One-step nodal state transition probability kernel on `NodeState`:
- `S → S`: `ζ_i(p)` (resisted infection),
- `S → I`: `1 - ζ_i(p)` (infected by neighbor),
- `I → S`: `δ` (cured),
- `I → I`: `1 - δ` (not cured). -/
def nodalTransitionProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) : NodeState → NodeState → ℝ
  | .susceptible, .susceptible => uninfectedAdjMatrixProb G β p i
  | .susceptible, .infective => 1 - uninfectedAdjMatrixProb G β p i
  | .infective, .susceptible => δ
  | .infective, .infective => 1 - δ

@[simp]
theorem nodalTransitionProb_susceptible_susceptible (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    nodalTransitionProb G β δ p i .susceptible .susceptible =
      uninfectedAdjMatrixProb G β p i := by
  rfl

@[simp]
theorem nodalTransitionProb_susceptible_infective (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    nodalTransitionProb G β δ p i .susceptible .infective =
      1 - uninfectedAdjMatrixProb G β p i := by
  rfl

@[simp]
theorem nodalTransitionProb_infective_susceptible (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    nodalTransitionProb G β δ p i .infective .susceptible = δ := by
  rfl

@[simp]
theorem nodalTransitionProb_infective_infective (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    nodalTransitionProb G β δ p i .infective .infective = 1 - δ := by
  rfl

/-- The Wang et al. (2003) discrete-time SIS update, which retains the simultaneous
cure-and-reinfection term `(1 / 2) δ p_i (1 - ζ_i)` omitted by `sisStep`
(Chakrabarti et al. 2008). -/
noncomputable def wangSisStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  1 - ((1 - p i) * uninfectedAdjMatrixProb G β p i +
    δ * p i * uninfectedAdjMatrixProb G β p i +
    (1 / 2 : ℝ) * δ * p i * (1 - uninfectedAdjMatrixProb G β p i))

/-- Definitional expansion of `wangSisStep`. -/
theorem wangSisStep_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    wangSisStep G β δ p i =
      1 - ((1 - p i) * uninfectedAdjMatrixProb G β p i +
        δ * p i * uninfectedAdjMatrixProb G β p i +
        (1 / 2 : ℝ) * δ * p i * (1 - uninfectedAdjMatrixProb G β p i)) := by
  rfl

end SISDefs

/-! ### 2. Global Epidemic Threshold Definitions -/

section GlobalThresholdDefs

variable {V : Type*} [Fintype V]

/-- The effective spreading rate `β / δ` of a homogeneous SIS model. -/
noncomputable def effectiveSpreadingRate (β δ : ℝ) : ℝ :=
  β / δ

/-- Definitional expansion of `effectiveSpreadingRate`. -/
theorem effectiveSpreadingRate_def (β δ : ℝ) :
    effectiveSpreadingRate β δ = β / δ := by
  rfl

/-- The global epidemic threshold `τ = 1 / λ₁(A)` of a finite simple graph `G`, defined via
`SimpleGraph.adjSpectralRadius`. -/
noncomputable def globalEpidemicThreshold (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.adjSpectralRadius)⁻¹

/-- Definitional expansion of `globalEpidemicThreshold`. -/
theorem globalEpidemicThreshold_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    globalEpidemicThreshold G = (G.adjSpectralRadius)⁻¹ := by
  rfl

/-- Linearized discrete-time SIS evolution matrix `M = (1 - δ) I + β A`. -/
noncomputable def sisLinearMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) : Matrix V V ℝ :=
  (1 - δ) • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ

omit [Fintype V] in
/-- Definitional expansion of `sisLinearMatrix`. -/
theorem sisLinearMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) :
    sisLinearMatrix G β δ = (1 - δ) • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ := by
  rfl

/-- Exponential extinction condition: there exist `C > 0` and `r ∈ [0, 1)` such that from every
initial state `p₀ ∈ [0, 1]^V`, every node's infection probability satisfies `p_i(t) ≤ C * r^t`
for all `t : ℕ`. -/
def DiesOutExponentially (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) : Prop :=
  ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
    ∀ (p₀ : V → ℝ), (∀ j, p₀ j ∈ Set.Icc 0 1) →
      ∀ (t : ℕ) (i : V), sisTrajectory G β δ p₀ t i ≤ C * r ^ t

@[simp]
theorem diesOutExponentially_iff (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) :
    DiesOutExponentially G β δ ↔
      ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ (p₀ : V → ℝ), (∀ j, p₀ j ∈ Set.Icc 0 1) →
          ∀ (t : ℕ) (i : V), sisTrajectory G β δ p₀ t i ≤ C * r ^ t := by
  rfl

/-- Epidemic persistence condition: there exists an initial infection state `p₀ ∈ [0, 1]^V`
from which the trajectory does not converge to the disease-free equilibrium `0`. -/
def PersistsOverTime (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) : Prop :=
  ∃ p₀ : V → ℝ, (∀ j, p₀ j ∈ Set.Icc 0 1) ∧
    ¬ Tendsto (fun t ↦ sisTrajectory G β δ p₀ t) atTop (nhds 0)

@[simp]
theorem persistsOverTime_iff (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) :
    PersistsOverTime G β δ ↔
      ∃ p₀ : V → ℝ, (∀ j, p₀ j ∈ Set.Icc 0 1) ∧
        ¬ Tendsto (fun t ↦ sisTrajectory G β δ p₀ t) atTop (nhds 0) := by
  rfl

/-- A positive real number `τ > 0` is an epidemic threshold for the discrete-time SIS system on
`G` if the epidemic dies out exponentially whenever `β / δ < τ` and persists over time whenever
`β / δ > τ`. -/
def IsEpidemicThreshold (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) : Prop :=
  0 < τ ∧
    (∀ β δ : ℝ, 0 ≤ β → β ≤ 1 → 0 < δ → δ ≤ 1 →
      effectiveSpreadingRate β δ < τ → DiesOutExponentially G β δ) ∧
    (∀ β δ : ℝ, 0 ≤ β → β ≤ 1 → 0 < δ → δ ≤ 1 →
      τ < effectiveSpreadingRate β δ → PersistsOverTime G β δ)

@[simp]
theorem isEpidemicThreshold_iff (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    IsEpidemicThreshold G τ ↔
      0 < τ ∧
        (∀ β δ : ℝ, 0 ≤ β → β ≤ 1 → 0 < δ → δ ≤ 1 →
          effectiveSpreadingRate β δ < τ → DiesOutExponentially G β δ) ∧
        (∀ β δ : ℝ, 0 ≤ β → β ≤ 1 → 0 < δ → δ ≤ 1 →
          τ < effectiveSpreadingRate β δ → PersistsOverTime G β δ) := by
  rfl

end GlobalThresholdDefs

/-! ### 3. Community Threshold Set and Metrics -/

section CommunityDefs

variable {V : Type*}

/-- The local epidemic threshold `τ_g = 1 / λ₁(A_g)` of a community `C : Set V`, defined as the
global epidemic threshold of the induced subgraph `G.induce C`. -/
noncomputable def localEpidemicThreshold (G : SimpleGraph V)
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] : ℝ :=
  globalEpidemicThreshold (G.induce C)

/-- Definitional expansion of `localEpidemicThreshold`. -/
theorem localEpidemicThreshold_def (G : SimpleGraph V)
    (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] :
    localEpidemicThreshold G C = globalEpidemicThreshold (G.induce C) := by
  rfl

/-- A partition of `V` into `K` pairwise disjoint, nontrivial, connected communities
`C : Fin K → Set V`. -/
def IsCommunityPartition (G : SimpleGraph V) {K : ℕ} (C : Fin K → Set V) : Prop :=
  Pairwise (Disjoint on C) ∧
    (⋃ g, C g) = Set.univ ∧
    (∀ g, Nontrivial (C g)) ∧
    (∀ g, (G.induce (C g)).Connected)

/-- Characterization of `IsCommunityPartition`. -/
@[simp]
theorem isCommunityPartition_iff (G : SimpleGraph V) {K : ℕ} (C : Fin K → Set V) :
    IsCommunityPartition G C ↔
      Pairwise (Disjoint on C) ∧
        (⋃ g, C g) = Set.univ ∧
        (∀ g, Nontrivial (C g)) ∧
        (∀ g, (G.induce (C g)).Connected) := by
  rfl

/-- Communities in a community partition are pairwise disjoint. -/
theorem IsCommunityPartition.pairwise_disjoint {G : SimpleGraph V} {K : ℕ} {C : Fin K → Set V}
    (hC : IsCommunityPartition G C) :
    Pairwise (Disjoint on C) :=
  hC.1

/-- Communities in a community partition cover the entire vertex set `V`. -/
theorem IsCommunityPartition.iUnion_eq_univ {G : SimpleGraph V} {K : ℕ} {C : Fin K → Set V}
    (hC : IsCommunityPartition G C) :
    (⋃ g, C g) = Set.univ :=
  hC.2.1

/-- Every community in a community partition is nontrivial (`|C_g| ≥ 2`). -/
theorem IsCommunityPartition.nontrivial {G : SimpleGraph V} {K : ℕ} {C : Fin K → Set V}
    (hC : IsCommunityPartition G C) (g : Fin K) :
    Nontrivial (C g) :=
  hC.2.2.1 g

/-- Every community in a community partition induces a connected subgraph of `G`. -/
theorem IsCommunityPartition.connected {G : SimpleGraph V} {K : ℕ} {C : Fin K → Set V}
    (hC : IsCommunityPartition G C) (g : Fin K) :
    (G.induce (C g)).Connected :=
  hC.2.2.2 g

/-- The indexed tuple `g ↦ τ_g` of local epidemic thresholds across communities
`C : Fin K → Set V`. -/
noncomputable def epidemicThresholdTuple (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] :
    Fin K → ℝ :=
  fun g ↦ localEpidemicThreshold G (C g)

/-- Definitional expansion of `epidemicThresholdTuple`. -/
theorem epidemicThresholdTuple_def (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    epidemicThresholdTuple G C g = localEpidemicThreshold G (C g) := by
  rfl

/-- The ordered epidemic threshold set `𝒯_A = (τ_{(1)}, τ_{(2)}, …, τ_{(K)})` obtained by
sorting the community local epidemic thresholds in ascending order via `Tuple.sort`. -/
noncomputable def sortedEpidemicThresholdSet (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] :
    Fin K → ℝ :=
  fun g ↦ epidemicThresholdTuple G C (Tuple.sort (epidemicThresholdTuple G C) g)

/-- Definitional expansion of `sortedEpidemicThresholdSet`. -/
theorem sortedEpidemicThresholdSet_def (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    sortedEpidemicThresholdSet G C g =
      epidemicThresholdTuple G C (Tuple.sort (epidemicThresholdTuple G C) g) := by
  rfl

/-- The 1-based ordinal rank `Rank ∈ {1, …, K}` of community `C_g` when communities are sorted
in ascending order of local epidemic threshold `τ_g`. -/
noncomputable def communityRank (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) : ℕ :=
  ((Tuple.sort (epidemicThresholdTuple G C)).symm g).val + 1

/-- Definitional expansion of `communityRank`. -/
theorem communityRank_def (G : SimpleGraph V)
    {K : ℕ} (C : Fin K → Set V)
    [∀ g, Fintype (C g)] [∀ g, DecidableRel (G.induce (C g)).Adj] (g : Fin K) :
    communityRank G C g = ((Tuple.sort (epidemicThresholdTuple G C)).symm g).val + 1 := by
  rfl

/-- The number of nodes `|C|` in community `C`. -/
def communityCard (C : Set V) [Fintype C] : ℕ :=
  Fintype.card C

/-- Definitional expansion of `communityCard`. -/
theorem communityCard_def (C : Set V) [Fintype C] :
    communityCard C = Fintype.card C := by
  rfl

/-- The number of internal edges `|E(G[C])|` in community `C`, i.e., edges of the induced
subgraph `G.induce C`. -/
def communityInternalEdges (G : SimpleGraph V) (C : Set V)
    [Fintype C] [DecidableRel (G.induce C).Adj] : ℕ :=
  (G.induce C).edgeFinset.card

/-- Definitional expansion of `communityInternalEdges`. -/
theorem communityInternalEdges_def (G : SimpleGraph V) (C : Set V)
    [Fintype C] [DecidableRel (G.induce C).Adj] :
    communityInternalEdges G C = (G.induce C).edgeFinset.card := by
  rfl

/-- The spectral gap `τ_C - τ` between the local epidemic threshold of community `C` and the
global epidemic threshold of `G`. -/
noncomputable def communityThresholdGap [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] : ℝ :=
  localEpidemicThreshold G C - globalEpidemicThreshold G

/-- Definitional expansion of `communityThresholdGap`. -/
theorem communityThresholdGap_def [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Set V) [Fintype C] [DecidableRel (G.induce C).Adj] :
    communityThresholdGap G C = localEpidemicThreshold G C - globalEpidemicThreshold G := by
  rfl

/-- Aggregate infection quantity `Q_C(p) = ∑_{i ∈ C} p_i` within community `C` for a global
infection probability vector `p : V → ℝ`. -/
def aggregateInfectionQuantity (C : Set V) [Fintype C] (p : V → ℝ) : ℝ :=
  ∑ i : C, p i.1

/-- Definitional expansion of `aggregateInfectionQuantity`. -/
theorem aggregateInfectionQuantity_def (C : Set V) [Fintype C] (p : V → ℝ) :
    aggregateInfectionQuantity C p = ∑ i : C, p i.1 := by
  rfl

end CommunityDefs

end Papers.arxiv_2607_14048
