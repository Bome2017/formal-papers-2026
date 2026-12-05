module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao
   Cao, Guannan Zhang, "Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control
   under Load Uncertainty", arXiv:2609.27229 (v1), https://arxiv.org/abs/2609.27229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   equations, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# DC Power Flow, Line Loading, and Active Network Connectivity (`arXiv:2609.27229v1`)

This module formalizes the direct-current (DC) power flow transmission network model, substation
nodal active power injections, system-wide active power balance, line loading ratios, grounded
nodal susceptance matrices, and concrete transmission network instances from *Data-Assimilation-
Assisted Reinforcement Learning for Power Grid Control under Load Uncertainty* (`arXiv:2609.27229`,
version `v1`).

## Main declarations

- **Substation nodal injections and power balance**: `busInjection` (`busInjection_def`,
  `busInjection_eq_sum_filter`, `busInjection_zero`, `sum_busInjection`,
  `busInjection_sub_busInjection_load`, `sum_busInjection_sub_busInjection_load`),
  `IsPowerBalanced` (`isPowerBalanced_def`, `isPowerBalanced_iff`,
  `isPowerBalanced_busInjection_iff`).
- **Oriented transmission grid, active graph, and DC line flows**: `TransmissionGrid`,
  `activeSimpleGraph` (`activeSimpleGraph_adj`, `adj_activeSimpleGraph_of_online`,
  `activeSimpleGraph_mono`), `dcLineFlow` (`dcLineFlow_def`, `dcLineFlow_of_online`,
  `dcLineFlow_of_offline`, `dcLineFlow_zero`, `dcLineFlow_const`, `dcLineFlow_add_const`,
  `dcLineFlow_sub`).
- **Weighted nodal susceptance matrix and grounded DC power flow solvability**: `lineIncidence`,
  `nodalNetOutflow`, `susceptanceMatrix` (`susceptanceMatrix_apply_same`,
  `susceptanceMatrix_apply_of_ne`, `susceptanceMatrix_mulVec_apply`, `isSymm_susceptanceMatrix`,
  `dotProduct_susceptanceMatrix_mulVec`, `posSemidef_susceptanceMatrix`,
  `sum_susceptanceMatrix_mulVec`, `susceptanceMatrix_mulVec_eq_imp_isPowerBalanced`,
  `susceptanceMatrix_mulVec_eq_zero_iff_forall_eq`), `groundedSusceptanceMatrix`,
  `posDef_groundedSusceptanceMatrix_iff_connected`,
  `isUnit_det_groundedSusceptanceMatrix_iff_connected`, `existsUnique_dcPhaseAngle`,
  `dcPhaseAngle` (`dcPhaseAngle_vRef`, `susceptanceMatrix_mulVec_dcPhaseAngle`, `eq_dcPhaseAngle`),
  `dcSolvedLineFlow` (`dcSolvedLineFlow_eq_of_vRef`).
- **Line loading ratios and maximum loading**: `lineLoadingRatio` (`one_lt_lineLoadingRatio_iff`),
  `maxLineLoadingRatio` (`maxLineLoadingRatio_le_iff`, `one_lt_maxLineLoadingRatio_iff`).
- **Concrete instantiated networks**: `triangleGrid`, `triangleInjection`, `triangleOutageOnline`,
  `dcSolvedLineFlow_triangleGrid_allOnline`, `dcSolvedLineFlow_triangleGrid_outage`,
  `triangleGrid_outage_increases_maxLineLoadingRatio`, `customizedGrid36Bus59Line`,
  `connected_customizedGrid36Bus59Line`,
  `posDef_groundedSusceptanceMatrix_customizedGrid36Bus59Line`,
  `isUnit_det_groundedSusceptanceMatrix_customizedGrid36Bus59Line`,
  `existsUnique_dcPhaseAngle_customizedGrid36Bus59Line`.

## Source correspondence

- Section 2 (`\label{sec:grid_control_problem}`): nodal injection (`\label{eq:bus_injection}`:
  `busInjection`, `sum_busInjection`), power balance (`\label{eq:power_balance}`:
  `IsPowerBalanced`, `isPowerBalanced_busInjection_iff`), DC line flow (`\label{eq:dc_line_flow}`:
  `dcLineFlow`, `existsUnique_dcPhaseAngle`, `dcSolvedLineFlow_eq_of_vRef`), line loading and
  outage redistribution (`\label{eq:line_loading_ratio}`, `\label{eq:max_line_loading}`:
  `lineLoadingRatio`, `maxLineLoadingRatio`, `triangleGrid_outage_increases_maxLineLoadingRatio`),
  and load-estimation discrepancy (`busInjection_sub_busInjection_load`,
  `sum_busInjection_sub_busInjection_load`).
- Section 4.1 (`\label{sec:numerical_grid}`): 36-substation, 59-line customized network
  `customizedGrid36Bus59Line` and `existsUnique_dcPhaseAngle_customizedGrid36Bus59Line`.
- Section 5.2: active-network connectivity and grounded DC power flow nonsingularity equivalence
  (`posDef_groundedSusceptanceMatrix_iff_connected`,
  `isUnit_det_groundedSusceptanceMatrix_iff_connected`).
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2609_27229

namespace PowerGrid

/-! ### 1. Substation Nodal Injections and System Power Balance -/

section NodalInjections
variable {V G R D : Type*} [Fintype G] [Fintype R] [Fintype D]

/-- Net active power injection $p_i$ at substation `i`, combining controllable generation
connected to `i`, renewable generation connected to `i`, net storage injection at `i` (with
positive sign corresponding to discharge into the grid), minus load demand connected to `i`. -/
noncomputable def busInjection (genBus : G → V) (renBus : R → V) (loadBus : D → V)
    (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ) (pLoad : D → ℝ) (i : V) : ℝ := by
  classical
  exact (∑ g : G, if genBus g = i then pGen g else 0) +
    (∑ r : R, if renBus r = i then pRen r else 0) + pStorage i -
    (∑ d : D, if loadBus d = i then pLoad d else 0)
/-- Indicator-sum expansion of `busInjection` at substation `i`. -/
theorem busInjection_def [DecidableEq V] (genBus : G → V) (renBus : R → V) (loadBus : D → V)
    (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ) (pLoad : D → ℝ) (i : V) :
    busInjection genBus renBus loadBus pGen pRen pStorage pLoad i =
      (∑ g : G, if genBus g = i then pGen g else 0) +
        (∑ r : R, if renBus r = i then pRen r else 0) + pStorage i -
        (∑ d : D, if loadBus d = i then pLoad d else 0) := by
  unfold busInjection; congr 1
  · congr 1; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
/-- Fiber-filtered sum representation of `busInjection` over devices connected to substation `i`. -/
theorem busInjection_eq_sum_filter [DecidableEq V] (genBus : G → V) (renBus : R → V)
    (loadBus : D → V) (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ) (pLoad : D → ℝ) (i : V) :
    busInjection genBus renBus loadBus pGen pRen pStorage pLoad i =
      (∑ g ∈ Finset.univ.filter (fun g ↦ genBus g = i), pGen g) +
        (∑ r ∈ Finset.univ.filter (fun r ↦ renBus r = i), pRen r) + pStorage i -
        (∑ d ∈ Finset.univ.filter (fun d ↦ loadBus d = i), pLoad d) := by
  rw [busInjection_def]; simp [Finset.sum_filter]
/-- Zero generation, renewable production, storage injection, and load yield zero injection. -/
@[simp, grind =]
theorem busInjection_zero (genBus : G → V) (renBus : R → V) (loadBus : D → V) (i : V) :
    busInjection genBus renBus loadBus 0 0 0 0 i = 0 := by
  classical rw [busInjection_def]; simp
private lemma sum_ite_bus {α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (b : α → V) (f : α → ℝ) :
    (∑ i : V, ∑ a : α, if b a = i then f a else 0) = ∑ a : α, f a := by
  rw [Finset.sum_comm]; simp
/-- Summing `busInjection` across all substations partitions devices by their host substation and
recovers total generation plus total renewable output plus total storage injection minus total
load demand. -/
theorem sum_busInjection [Fintype V] (genBus : G → V) (renBus : R → V) (loadBus : D → V)
    (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ) (pLoad : D → ℝ) :
    ∑ i : V, busInjection genBus renBus loadBus pGen pRen pStorage pLoad i =
      (∑ g : G, pGen g) + (∑ r : R, pRen r) + (∑ i : V, pStorage i) - (∑ d : D, pLoad d) := by
  classical
  simp only [busInjection_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_bus]
/-- Nodal injection discrepancy at substation `i` induced by replacing true load demand `pLoad`
with an estimated load vector `pLoadEst` while holding generation, renewables, and storage fixed. -/
theorem busInjection_sub_busInjection_load [DecidableEq V] (genBus : G → V) (renBus : R → V)
    (loadBus : D → V) (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ)
    (pLoad pLoadEst : D → ℝ) (i : V) :
    busInjection genBus renBus loadBus pGen pRen pStorage pLoad i -
      busInjection genBus renBus loadBus pGen pRen pStorage pLoadEst i =
      ∑ d : D, if loadBus d = i then pLoadEst d - pLoad d else 0 := by
  rw [busInjection_def, busInjection_def]
  have hsub : (∑ d : D, if loadBus d = i then pLoadEst d else 0) -
      (∑ d : D, if loadBus d = i then pLoad d else 0) =
      ∑ d : D, if loadBus d = i then pLoadEst d - pLoad d else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  linarith
/-- System-wide sum of nodal injection discrepancies between true load `pLoad` and estimated load
`pLoadEst`. -/
theorem sum_busInjection_sub_busInjection_load [Fintype V] (genBus : G → V) (renBus : R → V)
    (loadBus : D → V) (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ)
    (pLoad pLoadEst : D → ℝ) :
    ∑ i : V, (busInjection genBus renBus loadBus pGen pRen pStorage pLoad i -
      busInjection genBus renBus loadBus pGen pRen pStorage pLoadEst i) =
      ∑ d : D, (pLoadEst d - pLoad d) := by
  classical simp only [busInjection_sub_busInjection_load, sum_ite_bus]
end NodalInjections

section PowerBalance
variable {V : Type*} [Fintype V]

/-- Full-system active power balance condition $\sum_{i \in \mathcal{V}} p_i = 0$. -/
def IsPowerBalanced (p : V → ℝ) : Prop := ∑ i : V, p i = 0
/-- Definitional expansion of `IsPowerBalanced`. -/
theorem isPowerBalanced_def (p : V → ℝ) : IsPowerBalanced p = (∑ i : V, p i = 0) := rfl
/-- Characterization of `IsPowerBalanced` as vanishing total nodal active power injection. -/
@[simp, grind =]
theorem isPowerBalanced_iff (p : V → ℝ) : IsPowerBalanced p ↔ ∑ i : V, p i = 0 := Iff.rfl

/-- Nodal injections formed via `busInjection` satisfy full-system active power balance if and only
if aggregate controllable generation, renewable production, and net storage injection match
aggregate load demand. -/
theorem isPowerBalanced_busInjection_iff {G R D : Type*} [Fintype G] [Fintype R] [Fintype D]
    (genBus : G → V) (renBus : R → V) (loadBus : D → V)
    (pGen : G → ℝ) (pRen : R → ℝ) (pStorage : V → ℝ) (pLoad : D → ℝ) :
    IsPowerBalanced (busInjection genBus renBus loadBus pGen pRen pStorage pLoad) ↔
      (∑ g : G, pGen g) + (∑ r : R, pRen r) + (∑ i : V, pStorage i) = ∑ d : D, pLoad d := by
  rw [isPowerBalanced_iff, sum_busInjection, sub_eq_zero]
end PowerBalance

/-! ### 2. Oriented Transmission Grid, Active `SimpleGraph`, and DC Line Flows -/

/-- An oriented electric power transmission network on substation type `V` and transmission line
type `L`, recording each line's sending substation, receiving substation, line susceptance $b_\ell$,
and thermal active power limit $\overline{F}_\ell$. -/
@[ext]
structure TransmissionGrid (V L : Type*) where
  /-- Sending (source) substation of each oriented transmission line. -/
  src : L → V
  /-- Receiving (destination) substation of each oriented transmission line. -/
  dst : L → V
  /-- Line susceptance $b_\ell$ of each transmission line. -/
  susceptance : L → ℝ
  /-- Thermal active power limit $\overline{F}_\ell$ of each transmission line. -/
  thermalLimit : L → ℝ

namespace TransmissionGrid

section GraphAndLineFlow
variable {V L : Type*}

/-- Undirected simple graph on `V` induced by online transmission lines connecting distinct
substations. -/
def activeSimpleGraph (net : TransmissionGrid V L) (online : L → Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ ℓ : L, online ℓ = true ∧
    ((net.src ℓ = u ∧ net.dst ℓ = v) ∨ (net.src ℓ = v ∧ net.dst ℓ = u))
  symm := ⟨fun _ _ ⟨hne, ℓ, hon, h⟩ ↦ ⟨hne.symm, ℓ, hon, h.symm⟩⟩
  loopless := ⟨fun _ hv ↦ hv.1 rfl⟩
/-- Adjacency in `activeSimpleGraph` holds iff the substations are distinct and joined by at least
one online line in either orientation. -/
@[simp, grind =]
theorem activeSimpleGraph_adj (net : TransmissionGrid V L) (online : L → Bool) (u v : V) :
    (net.activeSimpleGraph online).Adj u v ↔
      u ≠ v ∧ ∃ ℓ : L, online ℓ = true ∧
        ((net.src ℓ = u ∧ net.dst ℓ = v) ∨ (net.src ℓ = v ∧ net.dst ℓ = u)) := Iff.rfl
/-- An online line with distinct endpoints induces an adjacency in `activeSimpleGraph`. -/
theorem adj_activeSimpleGraph_of_online (net : TransmissionGrid V L) {online : L → Bool} {ℓ : L}
    (hne : net.src ℓ ≠ net.dst ℓ) (hon : online ℓ = true) :
    (net.activeSimpleGraph online).Adj (net.src ℓ) (net.dst ℓ) :=
  ⟨hne, ℓ, hon, Or.inl ⟨rfl, rfl⟩⟩
/-- Bringing additional lines online preserves all existing adjacencies of `activeSimpleGraph`. -/
theorem activeSimpleGraph_mono (net : TransmissionGrid V L) {online₁ online₂ : L → Bool}
    (h : ∀ ℓ : L, online₁ ℓ = true → online₂ ℓ = true) :
    net.activeSimpleGraph online₁ ≤ net.activeSimpleGraph online₂ :=
  fun _ _ ⟨hne, ℓ, hon, hdir⟩ ↦ ⟨hne, ℓ, h ℓ hon, hdir⟩

/-- DC active power flow $F_\ell = b_\ell (\theta_{\mathrm{src}(\ell)} -
\theta_{\mathrm{dst}(\ell)})$ on an online line $\ell$, and $0$ when $\ell$ is offline. -/
def dcLineFlow (net : TransmissionGrid V L) (online : L → Bool) (θ : V → ℝ) (ℓ : L) : ℝ :=
  if online ℓ then net.susceptance ℓ * (θ (net.src ℓ) - θ (net.dst ℓ)) else 0
/-- Definitional expansion of `dcLineFlow`. -/
theorem dcLineFlow_def (net : TransmissionGrid V L) (online : L → Bool) (θ : V → ℝ) (ℓ : L) :
    net.dcLineFlow online θ ℓ =
      if online ℓ then net.susceptance ℓ * (θ (net.src ℓ) - θ (net.dst ℓ)) else 0 := rfl
/-- Active power flow on an online line $\ell$. -/
@[simp, grind =]
theorem dcLineFlow_of_online (net : TransmissionGrid V L) {online : L → Bool} (θ : V → ℝ) {ℓ : L}
    (h : online ℓ = true) :
    net.dcLineFlow online θ ℓ = net.susceptance ℓ * (θ (net.src ℓ) - θ (net.dst ℓ)) := by
  simp [dcLineFlow, h]
/-- Active power flow on an offline line $\ell$ vanishes. -/
@[simp, grind =]
theorem dcLineFlow_of_offline (net : TransmissionGrid V L) {online : L → Bool} (θ : V → ℝ) {ℓ : L}
    (h : online ℓ = false) : net.dcLineFlow online θ ℓ = 0 := by simp [dcLineFlow, h]
/-- Zero phase angles induce zero DC flow on every line. -/
@[simp, grind =]
theorem dcLineFlow_zero (net : TransmissionGrid V L) (online : L → Bool) (ℓ : L) :
    net.dcLineFlow online 0 ℓ = 0 := by simp [dcLineFlow]
/-- Spatially constant phase angles induce zero DC flow on every line. -/
@[simp, grind =]
theorem dcLineFlow_const (net : TransmissionGrid V L) (online : L → Bool) (c : ℝ) (ℓ : L) :
    net.dcLineFlow online (Function.const V c) ℓ = 0 := by simp [dcLineFlow]
/-- Shifting all substation phase angles by a uniform constant $c$ leaves every DC line flow
unchanged. -/
theorem dcLineFlow_add_const (net : TransmissionGrid V L) (online : L → Bool) (θ : V → ℝ)
    (c : ℝ) (ℓ : L) :
    net.dcLineFlow online (fun i ↦ θ i + c) ℓ = net.dcLineFlow online θ ℓ := by
  simp [dcLineFlow, add_sub_add_right_eq_sub]
/-- Linearity of `dcLineFlow` under subtraction of phase angle profiles. -/
theorem dcLineFlow_sub (net : TransmissionGrid V L) (online : L → Bool) (θ₁ θ₂ : V → ℝ) (ℓ : L) :
    net.dcLineFlow online (θ₁ - θ₂) ℓ =
      net.dcLineFlow online θ₁ ℓ - net.dcLineFlow online θ₂ ℓ := by
  by_cases h : online ℓ = true
  · simp only [dcLineFlow, h, ↓reduceIte, Pi.sub_apply]; ring
  · simp [dcLineFlow, h]
end GraphAndLineFlow

/-! ### 3. Weighted Nodal Susceptance Matrix and Grounded DC Power Flow Solvability -/

section SusceptanceMatrix
variable {V L : Type*}

/-- Signed node-line incidence entry of oriented line `ℓ` at substation `i`: `+1` when leaving `i`,
`-1` when entering `i`, and `0` otherwise (including self-loops). -/
noncomputable def lineIncidence (net : TransmissionGrid V L) (ℓ : L) (i : V) : ℝ := by
  classical exact (if net.src ℓ = i then 1 else 0) - (if net.dst ℓ = i then 1 else 0)
/-- Explicit formula for `lineIncidence` given decidable substation equality. -/
theorem lineIncidence_def [DecidableEq V] (net : TransmissionGrid V L) (ℓ : L) (i : V) :
    net.lineIncidence ℓ i =
      (if net.src ℓ = i then 1 else 0) - (if net.dst ℓ = i then 1 else 0) := by
  unfold lineIncidence; congr 1 <;> split_ifs <;> rfl
private lemma sum_lineIncidence_mul [Fintype V] (net : TransmissionGrid V L) (ℓ : L) (θ : V → ℝ) :
    (∑ j : V, net.lineIncidence ℓ j * θ j) = θ (net.src ℓ) - θ (net.dst ℓ) := by
  classical simp [lineIncidence, sub_mul, Finset.sum_sub_distrib]
private lemma sum_lineIncidence [Fintype V] (net : TransmissionGrid V L) (ℓ : L) :
    (∑ i : V, net.lineIncidence ℓ i) = 0 := by
  classical simp [lineIncidence, Finset.sum_sub_distrib]

/-- Net active power outflow at substation `i`, equal to total `dcLineFlow` on lines leaving `i`
minus total `dcLineFlow` on lines entering `i`. -/
noncomputable def nodalNetOutflow [Fintype L] (net : TransmissionGrid V L) (online : L → Bool)
    (θ : V → ℝ) (i : V) : ℝ := by
  classical
  exact (∑ ℓ : L, if net.src ℓ = i then net.dcLineFlow online θ ℓ else 0) -
    (∑ ℓ : L, if net.dst ℓ = i then net.dcLineFlow online θ ℓ else 0)
/-- Indicator-sum expansion of `nodalNetOutflow` at substation `i`. -/
theorem nodalNetOutflow_def [Fintype L] [DecidableEq V] (net : TransmissionGrid V L)
    (online : L → Bool) (θ : V → ℝ) (i : V) :
    net.nodalNetOutflow online θ i =
      (∑ ℓ : L, if net.src ℓ = i then net.dcLineFlow online θ ℓ else 0) -
        (∑ ℓ : L, if net.dst ℓ = i then net.dcLineFlow online θ ℓ else 0) := by
  unfold nodalNetOutflow; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
private lemma nodalNetOutflow_eq_sum_lineIncidence [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (θ : V → ℝ) (i : V) :
    net.nodalNetOutflow online θ i =
      ∑ ℓ : L, net.lineIncidence ℓ i * net.dcLineFlow online θ ℓ := by
  classical
  rw [nodalNetOutflow_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [lineIncidence]; split_ifs <;> ring
/-- Weighted nodal susceptance matrix (active network Laplacian) $B \in \mathbb{R}^{V \times V}$
mapping substation phase angles $\theta$ to nodal net active power outflows $B \theta$. -/
noncomputable def susceptanceMatrix [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    ∑ ℓ : L,
      if online ℓ then net.susceptance ℓ * net.lineIncidence ℓ i * net.lineIncidence ℓ j else 0
/-- Definitional expansion of `susceptanceMatrix`. -/
theorem susceptanceMatrix_def [Fintype L] (net : TransmissionGrid V L) (online : L → Bool) :
    net.susceptanceMatrix online = Matrix.of fun i j ↦
      ∑ ℓ : L, if online ℓ then
        net.susceptance ℓ * net.lineIncidence ℓ i * net.lineIncidence ℓ j else 0 := rfl

/-- Diagonal entry of `susceptanceMatrix`: sum of susceptances of online non-loop lines incident
to substation `i`. -/
theorem susceptanceMatrix_apply_same [Fintype L] [DecidableEq V] (net : TransmissionGrid V L)
    (online : L → Bool) (i : V) :
    net.susceptanceMatrix online i i =
      ∑ ℓ : L, if online ℓ = true ∧
        ((net.src ℓ = i ∧ net.dst ℓ ≠ i) ∨ (net.src ℓ ≠ i ∧ net.dst ℓ = i))
        then net.susceptance ℓ else 0 := by
  simp only [susceptanceMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true
  · simp only [hon, true_and, lineIncidence_def]
    by_cases hs : net.src ℓ = i <;> by_cases hd : net.dst ℓ = i <;> simp [hs, hd]
  · simp [hon]

/-- Off-diagonal entry of `susceptanceMatrix`: negative sum of susceptances of online lines
connecting distinct substations `i` and `j`. -/
theorem susceptanceMatrix_apply_of_ne [Fintype L] [DecidableEq V] (net : TransmissionGrid V L)
    (online : L → Bool) {i j : V} (hij : i ≠ j) :
    net.susceptanceMatrix online i j =
      -∑ ℓ : L, if online ℓ = true ∧
        ((net.src ℓ = i ∧ net.dst ℓ = j) ∨ (net.src ℓ = j ∧ net.dst ℓ = i))
        then net.susceptance ℓ else 0 := by
  simp only [susceptanceMatrix, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true
  · simp only [hon, true_and, lineIncidence_def]
    by_cases hs1 : net.src ℓ = i
    · by_cases hd2 : net.dst ℓ = j
      · simp [hs1, hd2, hij, hij.symm]
      · by_cases hd1 : net.dst ℓ = i <;> simp [hs1, hd1, hd2, hij]
    · by_cases hd1 : net.dst ℓ = i
      · by_cases hs2 : net.src ℓ = j
        · simp [hs2, hd1, hij, hij.symm]
        · simp [hs1, hs2, hd1, hij]
      · simp [hs1, hd1]
  · simp [hon]

/-- Multiplying `susceptanceMatrix` by a phase angle vector `θ` computes `nodalNetOutflow` at
every substation. -/
theorem susceptanceMatrix_mulVec_apply [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (θ : V → ℝ) (i : V) :
    (net.susceptanceMatrix online *ᵥ θ) i = net.nodalNetOutflow online θ i := by
  rw [nodalNetOutflow_eq_sum_lineIncidence]
  simp only [mulVec, dotProduct, susceptanceMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true
  · simp only [hon, ↓reduceIte, dcLineFlow_of_online _ _ hon]
    have hpull :
        (∑ j : V, net.susceptance ℓ * net.lineIncidence ℓ i * net.lineIncidence ℓ j * θ j) =
          net.susceptance ℓ * net.lineIncidence ℓ i * (∑ j : V, net.lineIncidence ℓ j * θ j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_lineIncidence_mul]; ring
  · simp [hon, dcLineFlow]

/-- The nodal susceptance matrix is symmetric. -/
theorem isSymm_susceptanceMatrix [Fintype L] (net : TransmissionGrid V L) (online : L → Bool) :
    (net.susceptanceMatrix online).IsSymm := by
  ext i j
  simp only [transpose_apply, susceptanceMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs
  · ring
  · rfl

/-- Dirichlet energy identity: the quadratic form of `susceptanceMatrix` equals the weighted sum
of squared phase angle differences across all online lines. -/
theorem dotProduct_susceptanceMatrix_mulVec [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (θ : V → ℝ) :
    θ ⬝ᵥ (net.susceptanceMatrix online *ᵥ θ) =
      ∑ ℓ : L, if online ℓ then net.susceptance ℓ * (θ (net.src ℓ) - θ (net.dst ℓ)) ^ 2 else 0 := by
  simp only [dotProduct, susceptanceMatrix_mulVec_apply, nodalNetOutflow_eq_sum_lineIncidence,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true
  · simp only [hon, ↓reduceIte, dcLineFlow_of_online _ _ hon]
    have hpull : (∑ i : V, θ i * (net.lineIncidence ℓ i *
        (net.susceptance ℓ * (θ (net.src ℓ) - θ (net.dst ℓ))))) =
        net.susceptance ℓ * (∑ i : V, net.lineIncidence ℓ i * θ i) *
          (θ (net.src ℓ) - θ (net.dst ℓ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_lineIncidence_mul]; ring
  · simp [hon, dcLineFlow]

/-- When all online lines have nonnegative susceptance, `susceptanceMatrix` is positive
semidefinite. -/
theorem posSemidef_susceptanceMatrix [Finite V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (hb : ∀ ℓ : L, online ℓ = true → 0 ≤ net.susceptance ℓ) :
    (net.susceptanceMatrix online).PosSemidef := by
  have := Fintype.ofFinite V
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
    (net.isSymm_susceptanceMatrix online)) fun θ ↦ ?_
  simp only [star_trivial, dotProduct_susceptanceMatrix_mulVec]
  refine Finset.sum_nonneg fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true
  · simp only [hon, ↓reduceIte]; exact mul_nonneg (hb ℓ hon) (sq_nonneg _)
  · simp [hon]

/-- Conservation of DC power flows: the nodal outflows `susceptanceMatrix *ᵥ θ` always sum to
zero over all substations. -/
@[simp, grind =]
theorem sum_susceptanceMatrix_mulVec [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (θ : V → ℝ) :
    ∑ i : V, (net.susceptanceMatrix online *ᵥ θ) i = 0 := by
  simp only [susceptanceMatrix_mulVec_apply, nodalNetOutflow_eq_sum_lineIncidence]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [← Finset.sum_mul, sum_lineIncidence, zero_mul]

/-- Necessary power-balance condition for DC power flow solvability: if $B \theta = p$, then $p$
satisfies `IsPowerBalanced p`. -/
theorem susceptanceMatrix_mulVec_eq_imp_isPowerBalanced [Fintype V] [Fintype L]
    {net : TransmissionGrid V L} {online : L → Bool} {θ p : V → ℝ}
    (h : net.susceptanceMatrix online *ᵥ θ = p) : IsPowerBalanced p := by
  rw [isPowerBalanced_iff, ← h, sum_susceptanceMatrix_mulVec]

/-- Any spatially constant phase angle profile lies in the kernel of `susceptanceMatrix`. -/
theorem susceptanceMatrix_mulVec_eq_zero_of_forall_eq [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool) {θ : V → ℝ} (hθ : ∀ i j : V, θ i = θ j) :
    net.susceptanceMatrix online *ᵥ θ = 0 := by
  ext i
  rw [Pi.zero_apply, susceptanceMatrix_mulVec_apply, nodalNetOutflow_eq_sum_lineIncidence]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true <;> simp [dcLineFlow, hon, hθ (net.src ℓ) (net.dst ℓ)]

private lemma forall_eq_of_dotProduct_susceptanceMatrix_eq_zero [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool)
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ)
    (hconn : (net.activeSimpleGraph online).Connected) {θ : V → ℝ}
    (hquad : θ ⬝ᵥ (net.susceptanceMatrix online *ᵥ θ) = 0) :
    ∀ i j : V, θ i = θ j := by
  intro i j
  rw [dotProduct_susceptanceMatrix_mulVec] at hquad
  have hterm_nonneg : ∀ ℓ ∈ (Finset.univ : Finset L),
      0 ≤ (if online ℓ then net.susceptance ℓ * (θ (net.src ℓ) - θ (net.dst ℓ)) ^ 2 else 0) := by
    intro ℓ _
    by_cases hon : online ℓ = true
    · simp only [hon, ↓reduceIte]; exact mul_nonneg (hb ℓ hon).le (sq_nonneg _)
    · simp [hon]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hquad
  have hadj_eq : ∀ {u v : V}, (net.activeSimpleGraph online).Adj u v → θ u = θ v := by
    rintro u v ⟨_, ℓ, hon, hdir⟩
    have hℓ := hterm_zero ℓ (Finset.mem_univ ℓ)
    simp only [hon, ↓reduceIte, mul_eq_zero, sq_eq_zero_iff] at hℓ
    have hdiff : θ (net.src ℓ) = θ (net.dst ℓ) :=
      sub_eq_zero.mp (hℓ.resolve_left (hb ℓ hon).ne')
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdiff
    · exact hdiff.symm
  refine (hconn i j).elim fun w ↦ ?_
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq hadj).trans ih

/-- Nullspace characterization on a connected active network with strictly positive online
susceptances: $B \theta = 0$ if and only if $\theta$ is spatially constant across all
substations. -/
theorem susceptanceMatrix_mulVec_eq_zero_iff_forall_eq [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool)
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ)
    (hconn : (net.activeSimpleGraph online).Connected) (θ : V → ℝ) :
    net.susceptanceMatrix online *ᵥ θ = 0 ↔ ∀ i j : V, θ i = θ j := by
  refine ⟨fun hzero ↦ forall_eq_of_dotProduct_susceptanceMatrix_eq_zero net online hb hconn ?_,
    net.susceptanceMatrix_mulVec_eq_zero_of_forall_eq online⟩
  rw [hzero, dotProduct_zero]

/-! ### Grounded Susceptance Matrix and Unique DC Power Flow Solution -/

/-- Grounded (reference-bus reduced) nodal susceptance matrix obtained by fixing reference
substation `vRef` at zero phase angle and restricting `susceptanceMatrix` to
`{v : V // v ≠ vRef}`. -/
noncomputable def groundedSusceptanceMatrix [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) : Matrix {v : V // v ≠ vRef} {v : V // v ≠ vRef} ℝ :=
  (net.susceptanceMatrix online).submatrix Subtype.val Subtype.val
/-- Definitional expansion of `groundedSusceptanceMatrix`. -/
theorem groundedSusceptanceMatrix_def [Fintype L] (net : TransmissionGrid V L) (online : L → Bool)
    (vRef : V) :
    net.groundedSusceptanceMatrix online vRef =
      (net.susceptanceMatrix online).submatrix Subtype.val Subtype.val := rfl
/-- The grounded nodal susceptance matrix is symmetric. -/
theorem isSymm_groundedSusceptanceMatrix [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) :
    (net.groundedSusceptanceMatrix online vRef).IsSymm :=
  (net.isSymm_susceptanceMatrix online).submatrix Subtype.val
/-- When all online lines have nonnegative susceptance, `groundedSusceptanceMatrix` is positive
semidefinite. -/
theorem posSemidef_groundedSusceptanceMatrix [Finite V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) (hb : ∀ ℓ : L, online ℓ = true → 0 ≤ net.susceptance ℓ) :
    (net.groundedSusceptanceMatrix online vRef).PosSemidef :=
  (net.posSemidef_susceptanceMatrix online hb).submatrix Subtype.val

private noncomputable def liftGroundedVec {V : Type*} (vRef : V)
    (x : {v : V // v ≠ vRef} → ℝ) (i : V) : ℝ := by
  classical exact if h : i ≠ vRef then x ⟨i, h⟩ else 0
private lemma liftGroundedVec_vRef {V : Type*} (vRef : V) (x : {v : V // v ≠ vRef} → ℝ) :
    liftGroundedVec vRef x vRef = 0 := by classical simp [liftGroundedVec]
private lemma liftGroundedVec_coe {V : Type*} (vRef : V) (x : {v : V // v ≠ vRef} → ℝ)
    (u : {v : V // v ≠ vRef}) : liftGroundedVec vRef x u.1 = x u := by
  classical simp [liftGroundedVec, u.2]
private lemma sum_subtype_ne_eq_sum_erase [Fintype V] [DecidableEq V] (vRef : V)
    (f : {v : V // v ≠ vRef} → ℝ) (g : V → ℝ) (hfg : ∀ w : {v : V // v ≠ vRef}, f w = g w.1) :
    (∑ w : {v : V // v ≠ vRef}, f w) = ∑ j ∈ Finset.univ.erase vRef, g j :=
  Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) fun w _ ↦ hfg w
private lemma groundedSusceptanceMatrix_mulVec_eq [Fintype V] [DecidableEq V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool) (vRef : V)
    (x : {v : V // v ≠ vRef} → ℝ) (u : {v : V // v ≠ vRef}) :
    (net.groundedSusceptanceMatrix online vRef *ᵥ x) u =
      (net.susceptanceMatrix online *ᵥ liftGroundedVec vRef x) u.1 := by
  simp only [groundedSusceptanceMatrix, mulVec, dotProduct, submatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vRef), liftGroundedVec_vRef, mul_zero, zero_add]
  exact sum_subtype_ne_eq_sum_erase vRef _ _ fun w ↦ by rw [liftGroundedVec_coe]
private lemma dotProduct_groundedSusceptanceMatrix_mulVec [Fintype V] [DecidableEq V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool) (vRef : V)
    (x : {v : V // v ≠ vRef} → ℝ) :
    x ⬝ᵥ (net.groundedSusceptanceMatrix online vRef *ᵥ x) =
      liftGroundedVec vRef x ⬝ᵥ (net.susceptanceMatrix online *ᵥ liftGroundedVec vRef x) := by
  simp only [dotProduct, groundedSusceptanceMatrix_mulVec_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vRef), liftGroundedVec_vRef, zero_mul, zero_add]
  exact sum_subtype_ne_eq_sum_erase vRef _ _ fun w ↦ by rw [liftGroundedVec_coe]

private lemma exists_ne_zero_grounded_mulVec_eq_zero_of_not_connected
    [Fintype V] [DecidableEq V] [Fintype L] (net : TransmissionGrid V L) (online : L → Bool)
    (vRef : V) (hnot : ¬(net.activeSimpleGraph online).Connected) :
    ∃ x : {v : V // v ≠ vRef} → ℝ, x ≠ 0 ∧
      net.groundedSusceptanceMatrix online vRef *ᵥ x = 0 := by
  classical
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnot
  push Not at hnot
  obtain ⟨w₀, hw₀⟩ := hnot vRef
  have hw₀_ne : w₀ ≠ vRef := fun heq ↦ hw₀ (heq ▸ SimpleGraph.Reachable.rfl)
  let x : {v : V // v ≠ vRef} → ℝ := fun u ↦
    if (net.activeSimpleGraph online).Reachable vRef u.1 then 0 else 1
  have hx_ne : x ≠ 0 := fun hzero ↦ by simpa [x, hw₀] using congrFun hzero ⟨w₀, hw₀_ne⟩
  have hlift : ∀ v : V, liftGroundedVec vRef x v =
      if (net.activeSimpleGraph online).Reachable vRef v then 0 else 1 := fun v ↦ by
    by_cases hv : v ≠ vRef
    · exact liftGroundedVec_coe vRef x ⟨v, hv⟩
    · push Not at hv; subst hv; simp [liftGroundedVec_vRef]
  refine ⟨x, hx_ne, ?_⟩
  ext u
  rw [Pi.zero_apply, groundedSusceptanceMatrix_mulVec_eq, susceptanceMatrix_mulVec_apply,
    nodalNetOutflow_eq_sum_lineIncidence]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  by_cases hon : online ℓ = true
  · by_cases hsd : net.src ℓ = net.dst ℓ
    · simp [dcLineFlow_of_online _ _ hon, hsd]
    · have hadj := net.adj_activeSimpleGraph_of_online hsd hon
      have hiff : (net.activeSimpleGraph online).Reachable vRef (net.src ℓ) ↔
          (net.activeSimpleGraph online).Reachable vRef (net.dst ℓ) :=
        ⟨fun hr ↦ hr.trans hadj.reachable, fun hr ↦ hr.trans hadj.symm.reachable⟩
      simp [dcLineFlow_of_online _ _ hon, hlift, hiff]
  · simp [dcLineFlow, hon]

/-- Equivalence between positive definiteness of the grounded susceptance matrix at `vRef` and
connectivity of the active network graph under positive online susceptances. -/
theorem posDef_groundedSusceptanceMatrix_iff_connected [Finite V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool) (vRef : V)
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ) :
    (net.groundedSusceptanceMatrix online vRef).PosDef ↔
      (net.activeSimpleGraph online).Connected := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun hPD ↦ ?_, fun hconn ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, hx_ne, hmul⟩ :=
      exists_ne_zero_grounded_mulVec_eq_zero_of_not_connected net online vRef hnot
    have hpos : 0 < x ⬝ᵥ (net.groundedSusceptanceMatrix online vRef *ᵥ x) := by
      simpa using hPD.dotProduct_mulVec_pos hx_ne
    rw [hmul, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  · refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
      (net.isSymm_groundedSusceptanceMatrix online vRef)) fun x hx ↦ ?_
    simp only [star_trivial, dotProduct_groundedSusceptanceMatrix_mulVec]
    have hPSD := net.posSemidef_susceptanceMatrix online fun ℓ h ↦ (hb ℓ h).le
    have hnonneg : 0 ≤ liftGroundedVec vRef x ⬝ᵥ
        (net.susceptanceMatrix online *ᵥ liftGroundedVec vRef x) := by
      simpa using hPSD.dotProduct_mulVec_nonneg (liftGroundedVec vRef x)
    refine lt_of_le_of_ne' hnonneg fun hzero ↦ hx ?_
    have hconst := forall_eq_of_dotProduct_susceptanceMatrix_eq_zero net online hb hconn hzero
    ext u
    rw [Pi.zero_apply, ← liftGroundedVec_coe vRef x u, hconst u.1 vRef, liftGroundedVec_vRef]

/-- Equivalence between nonsingularity (`IsUnit` determinant) of the grounded susceptance matrix
and connectivity of the active network graph under positive online susceptances. -/
theorem isUnit_det_groundedSusceptanceMatrix_iff_connected [Fintype V] [DecidableEq V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool) (vRef : V)
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ) :
    IsUnit (net.groundedSusceptanceMatrix online vRef).det ↔
      (net.activeSimpleGraph online).Connected := by
  refine ⟨fun hdet ↦ ?_, fun hconn ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, hx_ne, hmul⟩ :=
      exists_ne_zero_grounded_mulVec_eq_zero_of_not_connected net online vRef hnot
    have hinj := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hdet)
    exact hx_ne (hinj (hmul.trans (mulVec_zero _).symm))
  · exact (isUnit_iff_isUnit_det _).mp
      ((net.posDef_groundedSusceptanceMatrix_iff_connected online vRef hb).mpr hconn).isUnit

/-- Unique Grounded DC Power Flow Solvability: on a connected active network with positive online
susceptances, every balanced nodal injection profile `p` admits a unique voltage phase angle vector
`θ` grounded at `θ vRef = 0` solving $B \theta = p$. -/
theorem existsUnique_dcPhaseAngle [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) {p : V → ℝ}
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ)
    (hconn : (net.activeSimpleGraph online).Connected) (hbal : IsPowerBalanced p) :
    ∃! θ : V → ℝ, θ vRef = 0 ∧ net.susceptanceMatrix online *ᵥ θ = p := by
  classical
  have hdet : IsUnit (net.groundedSusceptanceMatrix online vRef).det :=
    (net.isUnit_det_groundedSusceptanceMatrix_iff_connected online vRef hb).mpr hconn
  let θ₀ : V → ℝ := liftGroundedVec vRef
    ((net.groundedSusceptanceMatrix online vRef)⁻¹ *ᵥ fun u ↦ p u.1)
  have hRef₀ : θ₀ vRef = 0 := liftGroundedVec_vRef vRef _
  have hoff : ∀ i : V, i ≠ vRef → (net.susceptanceMatrix online *ᵥ θ₀) i = p i := fun i hi ↦ by
    change (net.susceptanceMatrix online *ᵥ θ₀) (⟨i, hi⟩ : {v : V // v ≠ vRef}).1 = p i
    rw [← groundedSusceptanceMatrix_mulVec_eq, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hB₀ : net.susceptanceMatrix online *ᵥ θ₀ = p := by
    ext i
    rcases eq_or_ne i vRef with rfl | hi
    · have hsumB := net.sum_susceptanceMatrix_mulVec online θ₀
      have hsump : ∑ j : V, p j = 0 := (isPowerBalanced_iff p).mp hbal
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsumB hsump
      have herase : (∑ j ∈ Finset.univ.erase i, (net.susceptanceMatrix online *ᵥ θ₀) j) =
          ∑ j ∈ Finset.univ.erase i, p j :=
        Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj)
      linarith
    · exact hoff i hi
  refine ⟨θ₀, ⟨hRef₀, hB₀⟩, fun θ ⟨hRef, hB⟩ ↦ ?_⟩
  have hdiff : net.susceptanceMatrix online *ᵥ (θ - θ₀) = 0 := by
    rw [mulVec_sub, hB, hB₀, sub_self]
  have hconst := (net.susceptanceMatrix_mulVec_eq_zero_iff_forall_eq online hb hconn _).mp hdiff
  ext i
  have hi := hconst i vRef
  simp only [Pi.sub_apply, hRef, hRef₀, sub_zero] at hi
  exact sub_eq_zero.mp hi

/-- Grounded DC phase angle profile solving the DC power flow equations with reference substation
`vRef` pinned to zero phase angle (returning `0` when no grounded solution exists). -/
noncomputable def dcPhaseAngle [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) (p : V → ℝ) : V → ℝ := by
  classical
  exact if h : ∃ θ : V → ℝ, θ vRef = 0 ∧ net.susceptanceMatrix online *ᵥ θ = p then
    Classical.choose h
  else 0
/-- The grounded DC phase angle at the reference substation `vRef` is zero. -/
@[simp, grind =]
theorem dcPhaseAngle_vRef [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) (p : V → ℝ) :
    net.dcPhaseAngle online vRef p vRef = 0 := by
  unfold dcPhaseAngle; split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl
/-- On a connected active network with positive online susceptances and balanced nodal injections,
`dcPhaseAngle` satisfies the nodal DC power flow system $B \theta = p$. -/
theorem susceptanceMatrix_mulVec_dcPhaseAngle [Fintype V] [Fintype L]
    (net : TransmissionGrid V L) (online : L → Bool) (vRef : V) {p : V → ℝ}
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ)
    (hconn : (net.activeSimpleGraph online).Connected) (hbal : IsPowerBalanced p) :
    net.susceptanceMatrix online *ᵥ net.dcPhaseAngle online vRef p = p := by
  obtain ⟨θ, hθ, _⟩ := net.existsUnique_dcPhaseAngle online vRef hb hconn hbal
  unfold dcPhaseAngle; split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact absurd ⟨θ, hθ⟩ h
/-- Uniqueness of grounded DC phase angles: on a connected active network with positive online
susceptances, any $\theta$ with $\theta(v_{\mathrm{ref}}) = 0$ and $B \theta = p$ equals
`dcPhaseAngle`. -/
theorem eq_dcPhaseAngle [Fintype V] [Fintype L] (net : TransmissionGrid V L) (online : L → Bool)
    (vRef : V) {θ p : V → ℝ} (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ)
    (hconn : (net.activeSimpleGraph online).Connected) (hRef : θ vRef = 0)
    (hB : net.susceptanceMatrix online *ᵥ θ = p) :
    θ = net.dcPhaseAngle online vRef p := by
  have hbal : IsPowerBalanced p := susceptanceMatrix_mulVec_eq_imp_isPowerBalanced hB
  exact (net.existsUnique_dcPhaseAngle online vRef hb hconn hbal).unique ⟨hRef, hB⟩
    ⟨net.dcPhaseAngle_vRef online vRef p,
      net.susceptanceMatrix_mulVec_dcPhaseAngle online vRef hb hconn hbal⟩
/-- Solved DC active power line flows induced by nodal injection vector `p` with reference
substation `vRef`. -/
noncomputable def dcSolvedLineFlow [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) (p : V → ℝ) : L → ℝ :=
  net.dcLineFlow online (net.dcPhaseAngle online vRef p)
/-- Definitional expansion of `dcSolvedLineFlow`. -/
theorem dcSolvedLineFlow_def [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef : V) (p : V → ℝ) :
    net.dcSolvedLineFlow online vRef p =
      net.dcLineFlow online (net.dcPhaseAngle online vRef p) := rfl
/-- Reference-substation invariance of DC line flows: on a connected active network with positive
online susceptances and balanced nodal injections, changing the grounded reference substation from
`vRef₁` to `vRef₂` shifts all phase angles uniformly and leaves every line flow unchanged. -/
theorem dcSolvedLineFlow_eq_of_vRef [Fintype V] [Fintype L] (net : TransmissionGrid V L)
    (online : L → Bool) (vRef₁ vRef₂ : V) {p : V → ℝ}
    (hb : ∀ ℓ : L, online ℓ = true → 0 < net.susceptance ℓ)
    (hconn : (net.activeSimpleGraph online).Connected) (hbal : IsPowerBalanced p) :
    net.dcSolvedLineFlow online vRef₁ p = net.dcSolvedLineFlow online vRef₂ p := by
  let θ₂ := net.dcPhaseAngle online vRef₂ p
  let θshift : V → ℝ := fun i ↦ θ₂ i + (-θ₂ vRef₁)
  have hRef₁ : θshift vRef₁ = 0 := by simp [θshift]
  have hconst_zero : net.susceptanceMatrix online *ᵥ (fun _ : V ↦ -θ₂ vRef₁) = 0 :=
    net.susceptanceMatrix_mulVec_eq_zero_of_forall_eq online fun _ _ ↦ rfl
  have hB₁ : net.susceptanceMatrix online *ᵥ θshift = p := by
    change net.susceptanceMatrix online *ᵥ (θ₂ + fun _ : V ↦ -θ₂ vRef₁) = p
    rw [mulVec_add, hconst_zero, add_zero]
    exact net.susceptanceMatrix_mulVec_dcPhaseAngle online vRef₂ hb hconn hbal
  have heq : θshift = net.dcPhaseAngle online vRef₁ p :=
    net.eq_dcPhaseAngle online vRef₁ hb hconn hRef₁ hB₁
  ext ℓ
  rw [dcSolvedLineFlow_def, dcSolvedLineFlow_def, ← heq]
  exact net.dcLineFlow_add_const online θ₂ (-θ₂ vRef₁) ℓ
end SusceptanceMatrix

/-! ### 4. Line Loading Ratio and Maximum Line Loading -/

section LineLoading
variable {V L : Type*}

/-- Line loading ratio $\rho_\ell = |F_\ell| / \overline{F}_\ell$ comparing active power flow
magnitude to thermal active power limit. -/
noncomputable def lineLoadingRatio (net : TransmissionGrid V L) (flow : L → ℝ) (ℓ : L) : ℝ :=
  |flow ℓ| / net.thermalLimit ℓ
/-- Definitional expansion of `lineLoadingRatio`. -/
theorem lineLoadingRatio_def (net : TransmissionGrid V L) (flow : L → ℝ) (ℓ : L) :
    net.lineLoadingRatio flow ℓ = |flow ℓ| / net.thermalLimit ℓ := rfl
/-- Zero flow yields zero loading ratio on every line. -/
@[simp, grind =]
theorem lineLoadingRatio_zero (net : TransmissionGrid V L) (ℓ : L) :
    net.lineLoadingRatio 0 ℓ = 0 := by simp [lineLoadingRatio]
/-- Reversing line flow direction preserves `lineLoadingRatio`. -/
@[simp, grind =]
theorem lineLoadingRatio_neg (net : TransmissionGrid V L) (flow : L → ℝ) (ℓ : L) :
    net.lineLoadingRatio (-flow) ℓ = net.lineLoadingRatio flow ℓ := by simp [lineLoadingRatio]
/-- Under a positive thermal limit, `lineLoadingRatio` is nonnegative. -/
theorem lineLoadingRatio_nonneg {net : TransmissionGrid V L} (flow : L → ℝ) {ℓ : L}
    (hlim : 0 < net.thermalLimit ℓ) : 0 ≤ net.lineLoadingRatio flow ℓ :=
  div_nonneg (abs_nonneg _) hlim.le
/-- Overload characterization: under a positive thermal limit, a line has loading ratio strictly
greater than $1$ if and only if its active power flow magnitude exceeds its thermal limit. -/
theorem one_lt_lineLoadingRatio_iff {net : TransmissionGrid V L} {flow : L → ℝ} {ℓ : L}
    (hlim : 0 < net.thermalLimit ℓ) :
    1 < net.lineLoadingRatio flow ℓ ↔ net.thermalLimit ℓ < |flow ℓ| := by
  rw [lineLoadingRatio_def, one_lt_div hlim]

/-- Maximum line loading ratio $\rho^{\max} = \max_{\ell \in \mathcal{E}} \rho_\ell$ over a
nonempty finite set of transmission lines. -/
noncomputable def maxLineLoadingRatio [Fintype L] [Nonempty L] (net : TransmissionGrid V L)
    (flow : L → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (net.lineLoadingRatio flow)
/-- Definitional expansion of `maxLineLoadingRatio`. -/
theorem maxLineLoadingRatio_def [Fintype L] [Nonempty L] (net : TransmissionGrid V L)
    (flow : L → ℝ) :
    net.maxLineLoadingRatio flow =
      Finset.univ.sup' Finset.univ_nonempty (net.lineLoadingRatio flow) := rfl
/-- Upper-bound characterization of `maxLineLoadingRatio`. -/
@[simp, grind =]
theorem maxLineLoadingRatio_le_iff [Fintype L] [Nonempty L] (net : TransmissionGrid V L)
    (flow : L → ℝ) (c : ℝ) :
    net.maxLineLoadingRatio flow ≤ c ↔ ∀ ℓ : L, net.lineLoadingRatio flow ℓ ≤ c := by
  simp [maxLineLoadingRatio]
/-- Every individual line loading ratio is bounded above by `maxLineLoadingRatio`. -/
theorem lineLoadingRatio_le_maxLineLoadingRatio [Fintype L] [Nonempty L]
    (net : TransmissionGrid V L) (flow : L → ℝ) (ℓ : L) :
    net.lineLoadingRatio flow ℓ ≤ net.maxLineLoadingRatio flow :=
  Finset.le_sup' (net.lineLoadingRatio flow) (Finset.mem_univ ℓ)
/-- Zero flow yields zero `maxLineLoadingRatio`. -/
@[simp, grind =]
theorem maxLineLoadingRatio_zero [Fintype L] [Nonempty L] (net : TransmissionGrid V L) :
    net.maxLineLoadingRatio 0 = 0 := by
  apply le_antisymm
  · rw [maxLineLoadingRatio_le_iff]; intro ℓ; simp
  · obtain ⟨ℓ₀⟩ := ‹Nonempty L›; simpa using net.lineLoadingRatio_le_maxLineLoadingRatio 0 ℓ₀
/-- The network experiences an overloaded line ($\rho^{\max} > 1$) if and only if at least one
transmission line has loading ratio strictly greater than $1$. -/
theorem one_lt_maxLineLoadingRatio_iff [Fintype L] [Nonempty L] (net : TransmissionGrid V L)
    (flow : L → ℝ) :
    1 < net.maxLineLoadingRatio flow ↔ ∃ ℓ : L, 1 < net.lineLoadingRatio flow ℓ := by
  simp [maxLineLoadingRatio]
end LineLoading
end TransmissionGrid

export TransmissionGrid (
  activeSimpleGraph activeSimpleGraph_adj adj_activeSimpleGraph_of_online activeSimpleGraph_mono
  dcLineFlow dcLineFlow_def dcLineFlow_of_online dcLineFlow_of_offline dcLineFlow_zero
  dcLineFlow_const dcLineFlow_add_const dcLineFlow_sub
  lineIncidence lineIncidence_def nodalNetOutflow nodalNetOutflow_def
  susceptanceMatrix susceptanceMatrix_def susceptanceMatrix_apply_same
  susceptanceMatrix_apply_of_ne susceptanceMatrix_mulVec_apply isSymm_susceptanceMatrix
  dotProduct_susceptanceMatrix_mulVec posSemidef_susceptanceMatrix sum_susceptanceMatrix_mulVec
  susceptanceMatrix_mulVec_eq_imp_isPowerBalanced susceptanceMatrix_mulVec_eq_zero_of_forall_eq
  susceptanceMatrix_mulVec_eq_zero_iff_forall_eq
  groundedSusceptanceMatrix groundedSusceptanceMatrix_def isSymm_groundedSusceptanceMatrix
  posSemidef_groundedSusceptanceMatrix posDef_groundedSusceptanceMatrix_iff_connected
  isUnit_det_groundedSusceptanceMatrix_iff_connected existsUnique_dcPhaseAngle
  dcPhaseAngle dcPhaseAngle_vRef susceptanceMatrix_mulVec_dcPhaseAngle eq_dcPhaseAngle
  dcSolvedLineFlow dcSolvedLineFlow_def dcSolvedLineFlow_eq_of_vRef
  lineLoadingRatio lineLoadingRatio_def lineLoadingRatio_zero lineLoadingRatio_neg
  lineLoadingRatio_nonneg one_lt_lineLoadingRatio_iff maxLineLoadingRatio maxLineLoadingRatio_def
  maxLineLoadingRatio_le_iff lineLoadingRatio_le_maxLineLoadingRatio maxLineLoadingRatio_zero
  one_lt_maxLineLoadingRatio_iff
)

/-! ### 5. Concrete Instantiated Transmission Networks -/

section TriangleNetwork

/-- Concrete 3-substation, 3-line triangle transmission network with unit susceptances and unit
thermal limits: line `0` joins `0 → 1`, line `1` joins `0 → 2`, and line `2` joins `2 → 1`. -/
def triangleGrid : TransmissionGrid (Fin 3) (Fin 3) where
  src := ![0, 0, 2]; dst := ![1, 2, 1]; susceptance := fun _ ↦ 1; thermalLimit := fun _ ↦ 1
/-- Balanced nodal injection vector transferring $1$ unit of active power from substation `0` to
substation `1` across `triangleGrid`. -/
def triangleInjection : Fin 3 → ℝ := ![1, -1, 0]
/-- Post-outage line status on `triangleGrid` after tripping direct line `0` while keeping lines
`1` and `2` online. -/
def triangleOutageOnline : Fin 3 → Bool := ![false, true, true]
/-- Every line of `triangleGrid` has strictly positive susceptance. -/
theorem triangleGrid_susceptance_pos (ℓ : Fin 3) : 0 < triangleGrid.susceptance ℓ := zero_lt_one
/-- Every line of `triangleGrid` has strictly positive thermal limit. -/
theorem triangleGrid_thermalLimit_pos (ℓ : Fin 3) : 0 < triangleGrid.thermalLimit ℓ := zero_lt_one
/-- `triangleInjection` satisfies full-system active power balance. -/
theorem isPowerBalanced_triangleInjection : IsPowerBalanced triangleInjection := by
  rw [isPowerBalanced_iff, Fin.sum_univ_three]; simp [triangleInjection]
/-- With all three lines online, `triangleGrid` is connected. -/
theorem connected_triangleGrid_allOnline :
    (triangleGrid.activeSimpleGraph (fun _ ↦ true)).Connected := by
  refine SimpleGraph.Connected.of_isUniversal (v := (0 : Fin 3)) fun w hw ↦ ?_
  fin_cases w
  · exact absurd rfl hw
  · exact ⟨hw, 0, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hw, 1, rfl, Or.inl ⟨rfl, rfl⟩⟩
/-- After tripping line `0`, `triangleGrid` remains connected via substation `2`. -/
theorem connected_triangleGrid_outage :
    (triangleGrid.activeSimpleGraph triangleOutageOnline).Connected := by
  refine SimpleGraph.Connected.of_isUniversal (v := (2 : Fin 3)) fun w hw ↦ ?_
  fin_cases w
  · exact ⟨hw, 1, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨hw, 2, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd rfl hw

/-- With all three lines online, DC power flow splits `triangleInjection` into $2/3$ on direct line
`0` and $1/3$ along the two-line path `1`, `2`. -/
theorem dcSolvedLineFlow_triangleGrid_allOnline :
    triangleGrid.dcSolvedLineFlow (fun _ ↦ true) 0 triangleInjection =
      ![(2 / 3 : ℝ), 1 / 3, 1 / 3] := by
  let θ₀ : Fin 3 → ℝ := ![0, -(2 / 3 : ℝ), -(1 / 3 : ℝ)]
  have hB : triangleGrid.susceptanceMatrix (fun _ ↦ true) *ᵥ θ₀ = triangleInjection := by
    ext i
    rw [susceptanceMatrix_mulVec_apply, nodalNetOutflow_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> norm_num [triangleGrid, dcLineFlow, θ₀, triangleInjection]
  have hθ : θ₀ = triangleGrid.dcPhaseAngle (fun _ ↦ true) 0 triangleInjection :=
    triangleGrid.eq_dcPhaseAngle (fun _ ↦ true) 0 (fun ℓ _ ↦ triangleGrid_susceptance_pos ℓ)
      connected_triangleGrid_allOnline rfl hB
  rw [dcSolvedLineFlow_def, ← hθ]
  ext ℓ; fin_cases ℓ <;> norm_num [triangleGrid, dcLineFlow, θ₀]

/-- After tripping line `0`, DC power flow redistributes the full $1$ unit of active power onto
lines `1` and `2`. -/
theorem dcSolvedLineFlow_triangleGrid_outage :
    triangleGrid.dcSolvedLineFlow triangleOutageOnline 0 triangleInjection = ![0, 1, 1] := by
  let θ₁ : Fin 3 → ℝ := ![0, -2, -1]
  have hB : triangleGrid.susceptanceMatrix triangleOutageOnline *ᵥ θ₁ = triangleInjection := by
    ext i
    rw [susceptanceMatrix_mulVec_apply, nodalNetOutflow_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;>
      norm_num [triangleGrid, triangleOutageOnline, dcLineFlow, θ₁, triangleInjection]
  have hθ : θ₁ = triangleGrid.dcPhaseAngle triangleOutageOnline 0 triangleInjection :=
    triangleGrid.eq_dcPhaseAngle triangleOutageOnline 0 (fun ℓ _ ↦ triangleGrid_susceptance_pos ℓ)
      connected_triangleGrid_outage rfl hB
  rw [dcSolvedLineFlow_def, ← hθ]
  ext ℓ; fin_cases ℓ <;> norm_num [triangleGrid, triangleOutageOnline, dcLineFlow, θ₁]

/-- Maximum line loading ratio on `triangleGrid` with all lines online equals $2/3$. -/
theorem maxLineLoadingRatio_triangleGrid_allOnline :
    triangleGrid.maxLineLoadingRatio
      (triangleGrid.dcSolvedLineFlow (fun _ ↦ true) 0 triangleInjection) = 2 / 3 := by
  rw [dcSolvedLineFlow_triangleGrid_allOnline]
  apply le_antisymm
  · rw [maxLineLoadingRatio_le_iff]
    intro ℓ; fin_cases ℓ <;> norm_num [lineLoadingRatio, triangleGrid]
  · have h0 := triangleGrid.lineLoadingRatio_le_maxLineLoadingRatio ![(2 / 3 : ℝ), 1 / 3, 1 / 3] 0
    have hval : triangleGrid.lineLoadingRatio ![(2 / 3 : ℝ), 1 / 3, 1 / 3] 0 = 2 / 3 := by
      norm_num [lineLoadingRatio, triangleGrid]
    linarith

/-- Maximum line loading ratio on `triangleGrid` after tripping line `0` equals $1$. -/
theorem maxLineLoadingRatio_triangleGrid_outage :
    triangleGrid.maxLineLoadingRatio
      (triangleGrid.dcSolvedLineFlow triangleOutageOnline 0 triangleInjection) = 1 := by
  rw [dcSolvedLineFlow_triangleGrid_outage]
  apply le_antisymm
  · rw [maxLineLoadingRatio_le_iff]
    intro ℓ; fin_cases ℓ <;> norm_num [lineLoadingRatio, triangleGrid]
  · have h1 := triangleGrid.lineLoadingRatio_le_maxLineLoadingRatio ![(0 : ℝ), 1, 1] 1
    have hval : triangleGrid.lineLoadingRatio ![(0 : ℝ), 1, 1] 1 = 1 := by
      norm_num [lineLoadingRatio, triangleGrid]
    linarith

/-- Tripping line `0` redistributes flow across the remaining lines and strictly increases the
maximum line loading ratio from $2/3$ to $1$. -/
theorem triangleGrid_outage_increases_maxLineLoadingRatio :
    triangleGrid.maxLineLoadingRatio
      (triangleGrid.dcSolvedLineFlow (fun _ ↦ true) 0 triangleInjection) <
      triangleGrid.maxLineLoadingRatio
        (triangleGrid.dcSolvedLineFlow triangleOutageOnline 0 triangleInjection) := by
  rw [maxLineLoadingRatio_triangleGrid_allOnline, maxLineLoadingRatio_triangleGrid_outage]; norm_num

end TriangleNetwork

section Customized36Bus59LineNetwork
/-- Concrete meshed 36-substation, 59-line transmission network matching the customized simulator
dimensions (`36` substations, `59` transmission lines): lines `0..35` form a 36-substation ring and
lines `36..58` provide 23 regional cross-tie lines of span `6`. -/
def customizedGrid36Bus59Line : TransmissionGrid (Fin 36) (Fin 59) where
  src ℓ := if h : ℓ.val < 36 then ⟨ℓ.val, h⟩ else ⟨ℓ.val - 36, by omega⟩
  dst ℓ :=
    if h : ℓ.val < 35 then ⟨ℓ.val + 1, by omega⟩
    else if ℓ.val = 35 then ⟨0, by decide⟩
    else ⟨ℓ.val - 30, by omega⟩
  susceptance ℓ := if ℓ.val < 36 then 10 else 5
  thermalLimit ℓ := if ℓ.val < 36 then 200 else 150
/-- Every transmission line in `customizedGrid36Bus59Line` connects two distinct substations. -/
theorem customizedGrid36Bus59Line_src_ne_dst (ℓ : Fin 59) :
    customizedGrid36Bus59Line.src ℓ ≠ customizedGrid36Bus59Line.dst ℓ := by
  intro heq; have hval := congrArg Fin.val heq
  by_cases h35 : ℓ.val < 35
  · have h36 : ℓ.val < 36 := by omega
    simp [customizedGrid36Bus59Line, h35, h36] at hval
  · by_cases heq35 : ℓ.val = 35
    · simp [customizedGrid36Bus59Line, heq35] at hval
    · have hnot36 : ¬ℓ.val < 36 := by omega
      simp [customizedGrid36Bus59Line, h35, heq35, hnot36] at hval; omega
/-- Every transmission line in `customizedGrid36Bus59Line` has strictly positive susceptance. -/
theorem customizedGrid36Bus59Line_susceptance_pos (ℓ : Fin 59) :
    0 < customizedGrid36Bus59Line.susceptance ℓ := by
  simp only [customizedGrid36Bus59Line]; split_ifs <;> norm_num
/-- Every transmission line in `customizedGrid36Bus59Line` has strictly positive thermal limit. -/
theorem customizedGrid36Bus59Line_thermalLimit_pos (ℓ : Fin 59) :
    0 < customizedGrid36Bus59Line.thermalLimit ℓ := by
  simp only [customizedGrid36Bus59Line]; split_ifs <;> norm_num
/-- With all 59 lines online, `customizedGrid36Bus59Line` is connected. -/
theorem connected_customizedGrid36Bus59Line :
    (customizedGrid36Bus59Line.activeSimpleGraph (fun _ ↦ true)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by decide⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ m ih =>
    have hm35 : m < 35 := by omega
    have hm36 : m < 36 := by omega
    let ℓ : Fin 59 := ⟨m, by omega⟩
    have hsrc : customizedGrid36Bus59Line.src ℓ = ⟨m, hm36⟩ := by
      simp [customizedGrid36Bus59Line, ℓ, hm36]
    have hdst : customizedGrid36Bus59Line.dst ℓ = ⟨m + 1, hk⟩ := by
      simp [customizedGrid36Bus59Line, ℓ, hm35]
    have hadj : (customizedGrid36Bus59Line.activeSimpleGraph (fun _ ↦ true)).Adj
        ⟨m, hm36⟩ ⟨m + 1, hk⟩ := by
      rw [← hsrc, ← hdst]
      exact customizedGrid36Bus59Line.adj_activeSimpleGraph_of_online
        (customizedGrid36Bus59Line_src_ne_dst ℓ) rfl
    exact (ih hm36).trans hadj.reachable
/-- The grounded nodal susceptance matrix of `customizedGrid36Bus59Line` is positive definite at
every reference substation `vRef`. -/
theorem posDef_groundedSusceptanceMatrix_customizedGrid36Bus59Line (vRef : Fin 36) :
    (customizedGrid36Bus59Line.groundedSusceptanceMatrix (fun _ ↦ true) vRef).PosDef :=
  (customizedGrid36Bus59Line.posDef_groundedSusceptanceMatrix_iff_connected (fun _ ↦ true) vRef
    fun ℓ _ ↦ customizedGrid36Bus59Line_susceptance_pos ℓ).mpr connected_customizedGrid36Bus59Line
/-- The grounded nodal susceptance matrix of `customizedGrid36Bus59Line` has unit determinant at
every reference substation `vRef`. -/
theorem isUnit_det_groundedSusceptanceMatrix_customizedGrid36Bus59Line (vRef : Fin 36) :
    IsUnit (customizedGrid36Bus59Line.groundedSusceptanceMatrix (fun _ ↦ true) vRef).det :=
  (customizedGrid36Bus59Line.isUnit_det_groundedSusceptanceMatrix_iff_connected (fun _ ↦ true)
    vRef fun ℓ _ ↦ customizedGrid36Bus59Line_susceptance_pos ℓ).mpr
    connected_customizedGrid36Bus59Line
/-- Every balanced nodal active power injection profile on the 36-substation, 59-line customized
network admits a unique grounded DC phase angle solution. -/
theorem existsUnique_dcPhaseAngle_customizedGrid36Bus59Line (vRef : Fin 36) {p : Fin 36 → ℝ}
    (hbal : IsPowerBalanced p) :
    ∃! θ : Fin 36 → ℝ, θ vRef = 0 ∧
      customizedGrid36Bus59Line.susceptanceMatrix (fun _ ↦ true) *ᵥ θ = p :=
  customizedGrid36Bus59Line.existsUnique_dcPhaseAngle (fun _ ↦ true) vRef
    (fun ℓ _ ↦ customizedGrid36Bus59Line_susceptance_pos ℓ)
    connected_customizedGrid36Bus59Line hbal
end Customized36Bus59LineNetwork
end PowerGrid

end Papers.arxiv_2609_27229
