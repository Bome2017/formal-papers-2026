module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, "Sparse
   In-Network Learning via Shortest-Path Backpropagation and Finite-Rate Gating",
   arXiv:2605.23424 (v1), https://arxiv.org/abs/2605.23424. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# System Model, DAG Latent Evaluation, Risk Functionals, and Training Exchange Bandwidth

This module formalizes Section II (`\label{sec:sys-mod}`, up to Section II-A) and Figure 1
(`\label{fig:system_model_tikz}`, `sys-model.tex`) of `arXiv:2605.23424v1`:

1. **Active neighborhoods and forward/backward communication coupling**:
   active parents $\mathcal{P}_{\mathcal{T}}(v) = \{u \in \mathcal{V} \mid (u, v) \in \mathcal{T}\}$
   (`activeParents`) and active children
   $\mathcal{C}_{\mathcal{T}}(v) = \{w \in \mathcal{V} \mid (v, w) \in \mathcal{T}\}$
   (`activeChildren`) on a canonical `Digraph V`, converse duality between forward activation flow
   and backward error propagation, and simultaneous elimination of forward and backward link
   exchange upon edge removal.
2. **Recursive DAG latent state evaluation (Equation (1))**:
   distributed sensor observations $X_v$ masked to $X_v = \emptyset$ (`none`) on pure relay nodes
   $v \notin \mathcal{J}$ (`nodeObservation`), masked active-parent latent inputs
   $\{Z_u : (u, v) \in \mathcal{T}\}$ (`parentLatents`), existence and uniqueness of the recursive
   latent state $Z_v = f_v(X_v, \{Z_u : (u, v) \in \mathcal{T}\}; W_v)$ on any finite acyclic
   training graph $\mathcal{T}$ (`IsLatentState`, `latentState`, `existsUnique_isLatentState`),
   information-path localization (`latentState_eq_of_forall_reachable`), and the observation
   exclusion theorem proving that any data node $j \in \mathcal{J}$ without a directed path to the
   fusion node $r$ in $\mathcal{T}$ has zero influence on the fusion representation and prediction
   (`latentState_update_eq_of_not_reachable`, `fusionOutput_update_eq_of_not_reachable`).
3. **Backward error propagation on the active computation graph**:
   reverse-DAG recursion for backpropagated error vectors received only from active children
   $\mathcal{C}_{\mathcal{T}}(v)$ (`backwardError`, `backwardError_eq_zero_of_not_reachable`,
   `backwardError_congr_of_adj`), showing that non-active edges transmit no reverse error and nodes
   without a directed path to $r$ in $\mathcal{T}$ receive zero backpropagated error signal.
4. **Population risk and empirical risk with internal stochastic gates (Eq. (2), lines 50–54)**:
   gate-averaged single-sample loss `gateAveragedLoss` (with kernel measurability
   `measurable_gateAveragedLoss_kernel`), population risk
   $\mathsf{R}(W_{\mathcal{T}}) = \mathbb{E}[\ell(\hat{Y}_{\mathcal{T}}, Y)]$ (`populationRisk`),
   empirical risk
   $\mathsf{R}_S(W_{\mathcal{T}}) = \frac{1}{m}\sum_{i=1}^m
   \mathbb{E}[\ell(\hat{y}_{\mathcal{T},i}, y_i)]$ (`empiricalRisk`), `[0, 1]` range preservation,
   and i.i.d. unbiasedness `integral_empiricalRisk_pi`.
5. **Per-epoch training exchange bandwidth (Equation (3))**:
   forward activation exchange `forwardBandwidth`, backward error exchange `backwardBandwidth`,
   total per-epoch training exchange
   $\mathsf{B}_{\mathcal{T}} = 2 s q \sum_{e \in \mathcal{T}} d_e$ (`trainingBandwidth`), full-graph
   exchange $\mathsf{B}_{\mathrm{full}}$ (`fullBandwidth`), pruning monotonicity, exact pruned link
   savings $\mathsf{B}_{\mathrm{full}} - \mathsf{B}_{\mathcal{T}} =
   \mathsf{B}_{\mathcal{E}_{\mathrm{tr}} \setminus \mathcal{T}}$, and equal-width specialization
   $\mathsf{B}_{\mathcal{T}} = 2 s q d |\mathcal{T}|$.

## Main declarations

- `Papers.arxiv_2605_23424.activeParents`, `Papers.arxiv_2605_23424.activeChildren`
- `Papers.arxiv_2605_23424.nodeObservation`, `Papers.arxiv_2605_23424.parentLatents`,
  `Papers.arxiv_2605_23424.IsLatentState`, `Papers.arxiv_2605_23424.latentState`,
  `Papers.arxiv_2605_23424.existsUnique_isLatentState`,
  `Papers.arxiv_2605_23424.latentState_eq_of_forall_reachable`,
  `Papers.arxiv_2605_23424.latentState_update_eq_of_not_reachable`,
  `Papers.arxiv_2605_23424.fusionOutput`,
  `Papers.arxiv_2605_23424.fusionOutput_update_eq_of_not_reachable`
- `Papers.arxiv_2605_23424.backwardError`,
  `Papers.arxiv_2605_23424.backwardError_eq_zero_of_not_reachable`,
  `Papers.arxiv_2605_23424.backwardError_congr_of_adj`
- `Papers.arxiv_2605_23424.gateAveragedLoss`,
  `Papers.arxiv_2605_23424.measurable_gateAveragedLoss_kernel`,
  `Papers.arxiv_2605_23424.populationRisk`,
  `Papers.arxiv_2605_23424.empiricalRisk`,
  `Papers.arxiv_2605_23424.integral_empiricalRisk_pi`
- `Papers.arxiv_2605_23424.forwardBandwidth`, `Papers.arxiv_2605_23424.backwardBandwidth`,
  `Papers.arxiv_2605_23424.trainingBandwidth`, `Papers.arxiv_2605_23424.fullBandwidth`,
  `Papers.arxiv_2605_23424.trainingBandwidth_const_width`

## Source correspondence

- `main_sub.tex`:
  - Section II (`\label{sec:sys-mod}`, lines 41–66) and Figure 1 (`\label{fig:system_model_tikz}`,
    `sys-model.tex`).
  - Equation (1) (`\label{eq:latent}`, line 46): `IsLatentState`, `latentState`,
    `latentState_eq`, `existsUnique_isLatentState`.
  - Equation (2) (risk display, lines 50–53): `gateAveragedLoss`, `populationRisk`,
    `empiricalRisk`, `integral_empiricalRisk_pi`.
  - Equation (3) (`\label{eq:bandwidth}`, line 58): `forwardBandwidth`, `backwardBandwidth`,
    `trainingBandwidth`, `fullBandwidth`, `trainingBandwidth_eq_forward_add_backward`,
    `trainingBandwidth_const_width`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23424

open Finset Function MeasureTheory ProbabilityTheory Relation Set
open scoped BigOperators

/-! ### 1. Active Parents, Active Children, and Edge Pruning Coupling -/

section ActiveNeighborhoods

variable {V : Type*}

/-- The set of active parents
$\mathcal{P}_{\mathcal{T}}(v) = \{u \in \mathcal{V} \mid (u, v) \in \mathcal{T}\}$
sending forward latent activations to node `v` in the training subgraph `T`. -/
def activeParents (T : Digraph V) (v : V) : Set V :=
  T.inNeighborSet v

/-- Definitional unfolding of `activeParents`. -/
theorem activeParents_def (T : Digraph V) (v : V) :
    activeParents T v = T.inNeighborSet v := rfl

/-- Membership in `activeParents T v` is adjacency `T.Adj u v`. -/
@[simp, grind =]
theorem mem_activeParents_iff (T : Digraph V) (u v : V) :
    u ∈ activeParents T v ↔ T.Adj u v := Iff.rfl

/-- The set of active children
$\mathcal{C}_{\mathcal{T}}(v) = \{w \in \mathcal{V} \mid (v, w) \in \mathcal{T}\}$
from which node `v` receives backpropagated error vectors during the backward pass on `T`. -/
def activeChildren (T : Digraph V) (v : V) : Set V :=
  T.outNeighborSet v

/-- Definitional unfolding of `activeChildren`. -/
theorem activeChildren_def (T : Digraph V) (v : V) :
    activeChildren T v = T.outNeighborSet v := rfl

/-- Membership in `activeChildren T v` is adjacency `T.Adj v w`. -/
@[simp, grind =]
theorem mem_activeChildren_iff (T : Digraph V) (v w : V) :
    w ∈ activeChildren T v ↔ T.Adj v w := Iff.rfl

/-- Forward-backward coupling duality: `u` is an active parent of `v` if and only if `v` is an
active child of `u`. Consequently, removing a directed link `(u, v)` simultaneously eliminates the
forward activation `u → v` and the reverse error signal `v → u`. -/
theorem mem_activeParents_iff_mem_activeChildren (T : Digraph V) (u v : V) :
    u ∈ activeParents T v ↔ v ∈ activeChildren T u := Iff.rfl

/-- Reversing the digraph swaps active parents and active children. -/
@[simp, grind =]
theorem activeParents_reverse (T : Digraph V) (v : V) :
    activeParents T.reverse v = activeChildren T v := rfl

/-- Reversing the digraph swaps active children and active parents. -/
@[simp, grind =]
theorem activeChildren_reverse (T : Digraph V) (v : V) :
    activeChildren T.reverse v = activeParents T v := rfl

/-- Pruning a training subgraph shrinks the set of active parents at every node. -/
@[gcongr]
theorem activeParents_mono {T₁ T₂ : Digraph V} (h : T₁ ≤ T₂) (v : V) :
    activeParents T₁ v ⊆ activeParents T₂ v :=
  fun _ hu ↦ h hu

/-- Pruning a training subgraph shrinks the set of active children at every node. -/
@[gcongr]
theorem activeChildren_mono {T₁ T₂ : Digraph V} (h : T₁ ≤ T₂) (v : V) :
    activeChildren T₁ v ⊆ activeChildren T₂ v :=
  fun _ hw ↦ h hw

end ActiveNeighborhoods

/-! ### 2. DAG Latent State Recursion (Equation (1)) and Information-Path Localization -/

section LatentState

variable {V α β γ δ : Type*}

/-- Effective observation $X_v$ at node `v`, equal to `some (X v)` on data-observing nodes
$v \in \mathcal{J}$ and `none` ($X_v = \emptyset$) on pure relay nodes $v \notin \mathcal{J}$. -/
noncomputable def nodeObservation (J : Set V) (X : V → α) (v : V) : Option α := by
  classical exact if v ∈ J then some (X v) else none

/-- Definitional unfolding of `nodeObservation`. -/
theorem nodeObservation_def (J : Set V) [DecidablePred (· ∈ J)] (X : V → α) (v : V) :
    nodeObservation J X v = if v ∈ J then some (X v) else none := by
  unfold nodeObservation; congr

/-- On a data node $v \in \mathcal{J}$, `nodeObservation J X v` is `some (X v)`. -/
@[simp, grind =]
theorem nodeObservation_of_mem {J : Set V} (X : V → α) {v : V} (hv : v ∈ J) :
    nodeObservation J X v = some (X v) := by
  classical simp [nodeObservation, hv]

/-- On a pure relay node $v \notin \mathcal{J}$, `nodeObservation J X v` is `none`
($X_v = \emptyset$). -/
@[simp, grind =]
theorem nodeObservation_of_notMem {J : Set V} (X : V → α) {v : V} (hv : v ∉ J) :
    nodeObservation J X v = none := by
  classical simp [nodeObservation, hv]

/-- The family of incoming parent latent states $\{Z_u : (u, v) \in \mathcal{T}\}$ visible to node
`v` over the active training subgraph `T`, masked to `none` on non-parent nodes
$u \notin \mathcal{P}_{\mathcal{T}}(v)$. -/
noncomputable def parentLatents (T : Digraph V) (Z : V → β) (v : V) : V → Option β := by
  classical exact fun u ↦ if T.Adj u v then some (Z u) else none

/-- Pointwise evaluation of `parentLatents`. -/
theorem parentLatents_apply (T : Digraph V) [DecidableRel T.Adj] (Z : V → β) (v u : V) :
    parentLatents T Z v u = if T.Adj u v then some (Z u) else none := by
  unfold parentLatents; congr

/-- At an active parent $(u, v) \in \mathcal{T}$, `parentLatents T Z v u` exposes `some (Z u)`. -/
@[simp, grind =]
theorem parentLatents_of_adj {T : Digraph V} (Z : V → β) {u v : V} (h : T.Adj u v) :
    parentLatents T Z v u = some (Z u) := by
  classical simp [parentLatents, h]

/-- At a non-parent $(u, v) \notin \mathcal{T}$, `parentLatents T Z v u` is masked to `none`. -/
@[simp, grind =]
theorem parentLatents_of_not_adj {T : Digraph V} (Z : V → β) {u v : V} (h : ¬ T.Adj u v) :
    parentLatents T Z v u = none := by
  classical simp [parentLatents, h]

/-- Two latent profiles that agree on all active parents of `v` induce identical `parentLatents`
at `v`. -/
theorem parentLatents_congr {T : Digraph V} {Z₁ Z₂ : V → β} {v : V}
    (h : ∀ u, T.Adj u v → Z₁ u = Z₂ u) :
    parentLatents T Z₁ v = parentLatents T Z₂ v := by
  classical
  ext u
  by_cases huv : T.Adj u v
  · simp [parentLatents, huv, h u huv]
  · simp [parentLatents, huv]

/-- A distributed neural module assignment $f_v(\cdot; W_v)$ mapping each node $v$, its local
observation $X_v \in \mathrm{Option}\ \alpha$, its active-parent latent messages in
$V \to \mathrm{Option}\ \beta$, and its local parameter $W_v \in \gamma$ to a latent representation
$Z_v \in \beta$. -/
abbrev NodeModule (V α β γ : Type*) : Type _ :=
  V → Option α → (V → Option β) → γ → β

/-- **Equation (1)**: A latent state profile $Z : V \to \beta$ satisfies the
in-network learning recursion on subgraph $\mathcal{T}$ if
$Z_v = f_v(X_v, \{Z_u : (u, v) \in \mathcal{T}\}; W_v)$ at every node $v \in V$. -/
def IsLatentState (T : Digraph V) (J : Set V) (f : NodeModule V α β γ)
    (X : V → α) (W : V → γ) (Z : V → β) : Prop :=
  ∀ v : V, Z v = f v (nodeObservation J X v) (parentLatents T Z v) (W v)

/-- Definitional unfolding of `IsLatentState`. -/
theorem isLatentState_def (T : Digraph V) (J : Set V) (f : NodeModule V α β γ)
    (X : V → α) (W : V → γ) (Z : V → β) :
    IsLatentState T J f X W Z =
      ∀ v : V, Z v = f v (nodeObservation J X v) (parentLatents T Z v) (W v) := rfl

/-- Characterization of `IsLatentState`. -/
@[simp, grind =]
theorem isLatentState_iff {T : Digraph V} {J : Set V} {f : NodeModule V α β γ}
    {X : V → α} {W : V → γ} {Z : V → β} :
    IsLatentState T J f X W Z ↔
      ∀ v : V, Z v = f v (nodeObservation J X v) (parentLatents T Z v) (W v) := Iff.rfl

/-- Well-foundedness of the incoming-arc relation `T.Adj` on any finite acyclic digraph `T`. -/
theorem wellFounded_adj_of_isAcyclic [Finite V] {T : Digraph V} (hT : T.IsAcyclic) :
    WellFounded T.Adj := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hT
  exact Subrelation.wf (fun {u v} huv ↦ hσ huv)
    (InvImage.wf (fun v ↦ (σ v).val) wellFounded_lt)

/-- The canonical recursive latent state profile $Z_v$ on a finite acyclic digraph `T`, defined by
well-founded recursion along the incoming edges of `T` according to Equation (1). -/
noncomputable def latentState [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) (X : V → α) (W : V → γ) : V → β :=
  (wellFounded_adj_of_isAcyclic hT).fix fun v ih ↦
    f v (nodeObservation J X v)
      (by classical exact fun u ↦ if h : T.Adj u v then some (ih u h) else none)
      (W v)

/-- **Equation (1)**: `latentState` satisfies the recursive latent state
equation $Z_v = f_v(X_v, \{Z_u : (u, v) \in \mathcal{T}\}; W_v)$ at every node $v \in V$. -/
theorem latentState_eq [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) (X : V → α) (W : V → γ) (v : V) :
    latentState hT J f X W v =
      f v (nodeObservation J X v) (parentLatents T (latentState hT J f X W) v) (W v) := by
  classical
  conv_lhs => rw [latentState, WellFounded.fix_eq]
  rfl

/-- `latentState` is a valid latent state assignment (`IsLatentState`). -/
theorem isLatentState_latentState [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) (X : V → α) (W : V → γ) :
    IsLatentState T J f X W (latentState hT J f X W) :=
  latentState_eq hT J f X W

/-- Any latent state profile satisfying Equation (1) on a finite acyclic digraph `T` coincides
with `latentState`. -/
theorem IsLatentState.eq_latentState [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    {J : Set V} {f : NodeModule V α β γ} {X : V → α} {W : V → γ} {Z : V → β}
    (hZ : IsLatentState T J f X W Z) :
    Z = latentState hT J f X W := by
  ext v
  refine (wellFounded_adj_of_isAcyclic hT).induction
    (C := fun w ↦ Z w = latentState hT J f X W w) v fun w ih ↦ ?_
  rw [hZ w, latentState_eq hT J f X W w, parentLatents_congr ih]

/-- **Existence and uniqueness of the DAG latent state profile (Equation (1))**: on any finite
acyclic training subgraph `T`, there exists a unique latent
profile $Z : V \to \beta$ satisfying $Z_v = f_v(X_v, \{Z_u : (u, v) \in \mathcal{T}\}; W_v)$ for
all $v \in V$. -/
theorem existsUnique_isLatentState [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) (X : V → α) (W : V → γ) :
    ∃! Z : V → β, IsLatentState T J f X W Z :=
  ⟨latentState hT J f X W, isLatentState_latentState hT J f X W,
    fun _ hZ ↦ hZ.eq_latentState hT⟩

/-- **Information-path localization theorem**: on a finite acyclic training subgraph `T`, the
latent state $Z_v$ at node `v` depends only on the distributed observations $X_j$ of data nodes
$j \in \mathcal{J}$ that have a directed path to `v` in `T` (`ReflTransGen T.Adj j v`). -/
theorem latentState_eq_of_forall_reachable [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) {X₁ X₂ : V → α} (W : V → γ) (v : V)
    (hX : ∀ j ∈ J, ReflTransGen T.Adj j v → X₁ j = X₂ j) :
    latentState hT J f X₁ W v = latentState hT J f X₂ W v := by
  refine (wellFounded_adj_of_isAcyclic hT).induction
    (C := fun w ↦ (∀ j ∈ J, ReflTransGen T.Adj j w → X₁ j = X₂ j) →
      latentState hT J f X₁ W w = latentState hT J f X₂ W w)
    v (fun w ih hwX ↦ ?_) hX
  rw [latentState_eq hT J f X₁ W w, latentState_eq hT J f X₂ W w]
  have hobs : nodeObservation J X₁ w = nodeObservation J X₂ w := by
    by_cases hw : w ∈ J
    · simp [hw, hwX w hw .refl]
    · simp [hw]
  have hpar : parentLatents T (latentState hT J f X₁ W) w =
      parentLatents T (latentState hT J f X₂ W) w :=
    parentLatents_congr fun u huw ↦ ih u huw fun j hj hju ↦ hwX j hj (hju.tail huw)
  rw [hobs, hpar]

/-- **Observation exclusion under missing information path (Section II, lines 64–65)**: if a node
`j` has no directed path to `v` in `T` (`¬ ReflTransGen T.Adj j v`), then modifying the local
observation $X_j$ to any value $x'$ leaves the latent state $Z_v$ unchanged. -/
theorem latentState_update_eq_of_not_reachable [Finite V] [DecidableEq V]
    {T : Digraph V} (hT : T.IsAcyclic) (J : Set V) (f : NodeModule V α β γ)
    (X : V → α) (W : V → γ) {j v : V} (hnot : ¬ ReflTransGen T.Adj j v) (x' : α) :
    latentState hT J f (Function.update X j x') W v = latentState hT J f X W v := by
  refine latentState_eq_of_forall_reachable hT J f W v fun k _ hkv ↦ ?_
  have hkj : k ≠ j := fun hEq ↦ hnot (hEq ▸ hkv)
  exact Function.update_of_ne hkj x' X

/-- The fusion-node output $q_{W_r}(Y \mid \{Z_u : (u, r) \in \mathcal{T}\})$ at the fusion node
`r`, computed from the active incoming latent messages `parentLatents T Z r` and fusion parameter
`W r`. -/
noncomputable def fusionOutput [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) (qOut : (V → Option β) → γ → δ)
    (r : V) (X : V → α) (W : V → γ) : δ :=
  qOut (parentLatents T (latentState hT J f X W) r) (W r)

/-- Definitional unfolding of `fusionOutput`. -/
theorem fusionOutput_def [Finite V] {T : Digraph V} (hT : T.IsAcyclic)
    (J : Set V) (f : NodeModule V α β γ) (qOut : (V → Option β) → γ → δ)
    (r : V) (X : V → α) (W : V → γ) :
    fusionOutput hT J f qOut r X W =
      qOut (parentLatents T (latentState hT J f X W) r) (W r) := rfl

/-- **Fusion-node observation exclusion theorem (Section II, lines 64–65)**: if a data node `j`
has no directed information path to the fusion node `r` in the selected training subgraph `T`, its
observation $X_j$ is completely excluded during inference at `r`. -/
theorem fusionOutput_update_eq_of_not_reachable [Finite V] [DecidableEq V]
    {T : Digraph V} (hT : T.IsAcyclic) (J : Set V) (f : NodeModule V α β γ)
    (qOut : (V → Option β) → γ → δ) {j r : V} (hnot : ¬ ReflTransGen T.Adj j r)
    (X : V → α) (W : V → γ) (x' : α) :
    fusionOutput hT J f qOut r (Function.update X j x') W =
      fusionOutput hT J f qOut r X W := by
  rw [fusionOutput_def, fusionOutput_def]
  congr 1
  refine parentLatents_congr fun u hur ↦ ?_
  exact latentState_update_eq_of_not_reachable hT J f X W (fun hj ↦ hnot (hj.tail hur)) x'

end LatentState

/-! ### 3. Sparse Backward Error Propagation on the Reverse Computation Graph -/

section BackwardPass

variable {V E : Type*}

/-- Well-foundedness of the reverse-arc relation `T.reverse.Adj` on any finite acyclic digraph
`T`. -/
theorem wellFounded_reverse_adj_of_isAcyclic [Finite V] {T : Digraph V} (hT : T.IsAcyclic) :
    WellFounded T.reverse.Adj :=
  wellFounded_adj_of_isAcyclic (Digraph.isAcyclic_reverse_iff.mpr hT)

variable [Fintype V] [AddCommMonoid E]

/-- Recursive backpropagated error vector at node `v` during the backward pass on `T`: the fusion
node `r` injects the root loss gradient `errRoot` plus any child contributions, while every other
node `v ≠ r` aggregates backpropagated error vectors strictly over its active children
$w \in \mathcal{C}_{\mathcal{T}}(v)$ via the local transposed Jacobian maps `backMap v w`. -/
noncomputable def backwardError {T : Digraph V} (hT : T.IsAcyclic)
    (r : V) (errRoot : E) (backMap : V → V → E →+ E) : V → E :=
  (wellFounded_reverse_adj_of_isAcyclic hT).fix fun v ih ↦
    (by classical exact if v = r then errRoot else 0) +
      ∑ w : V, (by classical exact if h : T.Adj v w then backMap v w (ih w h) else 0)

/-- One-step recursive unfolding of `backwardError` over the active children of `v`. -/
theorem backwardError_eq {T : Digraph V} (hT : T.IsAcyclic)
    (r : V) (errRoot : E) (backMap : V → V → E →+ E) (v : V) :
    backwardError hT r errRoot backMap v =
      (by classical exact if v = r then errRoot else 0) +
        ∑ w : V, (by
          classical
          exact if T.Adj v w then backMap v w (backwardError hT r errRoot backMap w) else 0) := by
  classical
  conv_lhs => rw [backwardError, WellFounded.fix_eq]
  rfl

/-- **Sparse backpropagation vanishing theorem (Section II, line 63)**: any node `v` without a
directed path to the fusion node `r` in the active subgraph `T` receives zero backpropagated error
signal (`backwardError hT r errRoot backMap v = 0`). -/
theorem backwardError_eq_zero_of_not_reachable {T : Digraph V} (hT : T.IsAcyclic)
    (r : V) (errRoot : E) (backMap : V → V → E →+ E) {v : V}
    (hnot : ¬ ReflTransGen T.Adj v r) :
    backwardError hT r errRoot backMap v = 0 := by
  classical
  refine (wellFounded_reverse_adj_of_isAcyclic hT).induction
    (C := fun u ↦ ¬ ReflTransGen T.Adj u r → backwardError hT r errRoot backMap u = 0)
    v (fun u ih hu_not ↦ ?_) hnot
  rw [backwardError_eq hT r errRoot backMap u]
  have hur : u ≠ r := fun hEq ↦ hu_not (hEq ▸ .refl)
  simp only [hur, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases huw : T.Adj u w
  · simp only [huw, ↓reduceIte, ih w huw (fun hwr ↦ hu_not (.head huw hwr)), map_zero]
  · simp only [huw, ↓reduceIte]

/-- **Active-edge localization of sparse backpropagation (Section II, line 63)**: if two Jacobian
assignments `backMap₁` and `backMap₂` agree on all active edges `(u, w)` of `T`, they produce
identical backpropagated error vectors at every node; modifying or removing non-active edges has
zero effect on the backward pass. -/
theorem backwardError_congr_of_adj {T : Digraph V} (hT : T.IsAcyclic)
    (r : V) (errRoot : E) {backMap₁ backMap₂ : V → V → E →+ E}
    (hagree : ∀ u w, T.Adj u w → backMap₁ u w = backMap₂ u w) (v : V) :
    backwardError hT r errRoot backMap₁ v = backwardError hT r errRoot backMap₂ v := by
  classical
  refine (wellFounded_reverse_adj_of_isAcyclic hT).induction
    (C := fun u ↦ backwardError hT r errRoot backMap₁ u = backwardError hT r errRoot backMap₂ u)
    v fun u ih ↦ ?_
  rw [backwardError_eq hT r errRoot backMap₁ u, backwardError_eq hT r errRoot backMap₂ u]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases huw : T.Adj u w
  · simp only [huw, ↓reduceIte, hagree u w huw, ih w huw]
  · simp only [huw, ↓reduceIte]

end BackwardPass

/-! ### 4. Population Risk and Empirical Risk with Stochastic Gates (Section II, lines 50–54) -/

section RiskFunctionals

variable {Z W Gate : Type*}

section GateAveraged

variable [MeasurableSpace Gate]

/-- The single-sample expected loss $\mathbb{E}_{T \sim P_g}[\ell(\hat{Y}_{\mathcal{T}}, Y)]$
integrating a bounded loss $\ell(w, t, z) \in [0, 1]$ over an internal stochastic gate distribution
`gateDist w z` on `Gate`. -/
noncomputable def gateAveragedLoss (gateDist : W → Z → Measure Gate)
    (ℓ : W → Gate → Z → ℝ) (w : W) (z : Z) : ℝ :=
  ∫ t, ℓ w t z ∂(gateDist w z)

/-- Definitional unfolding of `gateAveragedLoss`. -/
theorem gateAveragedLoss_def (gateDist : W → Z → Measure Gate)
    (ℓ : W → Gate → Z → ℝ) (w : W) (z : Z) :
    gateAveragedLoss gateDist ℓ w z = ∫ t, ℓ w t z ∂(gateDist w z) := rfl

/-- When the raw point loss $\ell$ is nonnegative, `gateAveragedLoss` is nonnegative. -/
theorem gateAveragedLoss_nonneg {gateDist : W → Z → Measure Gate}
    {ℓ : W → Gate → Z → ℝ} (hℓ : ∀ w t z, 0 ≤ ℓ w t z) (w : W) (z : Z) :
    0 ≤ gateAveragedLoss gateDist ℓ w z :=
  integral_nonneg fun t ↦ hℓ w t z

/-- When the raw point loss satisfies $\ell \le 1$ and the internal gate distribution is a
probability measure, `gateAveragedLoss` is at most `1`. -/
theorem gateAveragedLoss_le_one {gateDist : W → Z → Measure Gate}
    [∀ w z, IsProbabilityMeasure (gateDist w z)]
    {ℓ : W → Gate → Z → ℝ} (hℓ_int : ∀ w z, Integrable (fun t ↦ ℓ w t z) (gateDist w z))
    (hℓ : ∀ w t z, ℓ w t z ≤ 1) (w : W) (z : Z) :
    gateAveragedLoss gateDist ℓ w z ≤ 1 := by
  calc ∫ t, ℓ w t z ∂(gateDist w z)
      ≤ ∫ _ : Gate, (1 : ℝ) ∂(gateDist w z) :=
        integral_mono (hℓ_int w z) (integrable_const 1) (fun t ↦ hℓ w t z)
    _ = 1 := by simp

/-- When the internal stochastic gate is a Markov kernel `κ : Kernel (W × Z) Gate` and the raw loss
`ℓ` is jointly measurable, `gateAveragedLoss` is jointly measurable in `(w, z)`. -/
theorem measurable_gateAveragedLoss_kernel [MeasurableSpace W] [MeasurableSpace Z]
    (κ : Kernel (W × Z) Gate) [IsSFiniteKernel κ]
    {ℓ : W → Gate → Z → ℝ}
    (hℓ_meas : Measurable (fun q : (W × Z) × Gate ↦ ℓ q.1.1 q.2 q.1.2)) :
    Measurable (Function.uncurry (gateAveragedLoss (fun w z ↦ κ (w, z)) ℓ)) := by
  have hsm : StronglyMeasurable (fun q : (W × Z) × Gate ↦ ℓ q.1.1 q.2 q.1.2) :=
    hℓ_meas.stronglyMeasurable
  exact (hsm.integral_kernel_prod_right' (κ := κ)).measurable

/-- When the internal stochastic gate is a Markov kernel `κ : Kernel (W × Z) Gate` and the raw loss
`ℓ` is jointly measurable and `[0, 1]`-bounded, `gateAveragedLoss` is at most `1`. -/
theorem gateAveragedLoss_kernel_le_one [MeasurableSpace W] [MeasurableSpace Z]
    (κ : Kernel (W × Z) Gate) [IsMarkovKernel κ]
    {ℓ : W → Gate → Z → ℝ}
    (hℓ_meas : Measurable (fun q : (W × Z) × Gate ↦ ℓ q.1.1 q.2 q.1.2))
    (hℓ₀ : ∀ w t z, 0 ≤ ℓ w t z) (hℓ₁ : ∀ w t z, ℓ w t z ≤ 1) (w : W) (z : Z) :
    gateAveragedLoss (fun w z ↦ κ (w, z)) ℓ w z ≤ 1 := by
  refine gateAveragedLoss_le_one (fun w' z' ↦ ?_) hℓ₁ w z
  exact Integrable.of_mem_Icc 0 1
    (hℓ_meas.comp ((measurable_const (a := (w', z'))).prodMk measurable_id)).aemeasurable
    (ae_of_all _ fun t ↦ ⟨hℓ₀ w' t z', hℓ₁ w' t z'⟩)

end GateAveraged

section Empirical

/-- **Empirical risk**
$\mathsf{R}_S(W_{\mathcal{T}}) = \frac{1}{m}\sum_{i=1}^m
\mathbb{E}[\ell(\hat{y}_{\mathcal{T},i}, y_i)]$ on an $m$-sample training dataset `s : Fin m → Z`
(Section II, lines 50–54). -/
noncomputable def empiricalRisk {m : ℕ} (L : W → Z → ℝ) (s : Fin m → Z) (w : W) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, L w (s i)

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {m : ℕ} (L : W → Z → ℝ) (s : Fin m → Z) (w : W) :
    empiricalRisk L s w = (1 / (m : ℝ)) * ∑ i : Fin m, L w (s i) := rfl

/-- Nonnegativity of `empiricalRisk` for nonnegative losses. -/
theorem empiricalRisk_nonneg {m : ℕ} {L : W → Z → ℝ} (hL : ∀ w z, 0 ≤ L w z)
    (s : Fin m → Z) (w : W) :
    0 ≤ empiricalRisk L s w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hL w (s i))

/-- Upper bound `empiricalRisk L s w ≤ 1` for `[0, 1]`-bounded losses. -/
theorem empiricalRisk_le_one {m : ℕ} {L : W → Z → ℝ} (hL : ∀ w z, L w z ≤ 1)
    (s : Fin m → Z) (w : W) :
    empiricalRisk L s w ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empiricalRisk]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [empiricalRisk_def, one_div, inv_mul_le_iff₀ hm_pos, mul_one]
    calc ∑ i : Fin m, L w (s i)
        ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hL w (s i)
      _ = m := by simp

end Empirical

section Population

variable [MeasurableSpace Z]

/-- **Population risk** $\mathsf{R}(W_{\mathcal{T}}) = \mathbb{E}[\ell(\hat{Y}_{\mathcal{T}}, Y)]$
of parameter `w` under population data distribution `μ` and gate-averaged loss `L : W → Z → ℝ`
(Section II, lines 50–54). -/
noncomputable def populationRisk (μ : Measure Z) (L : W → Z → ℝ) (w : W) : ℝ :=
  ∫ z, L w z ∂μ

/-- Definitional unfolding of `populationRisk`. -/
theorem populationRisk_def (μ : Measure Z) (L : W → Z → ℝ) (w : W) :
    populationRisk μ L w = ∫ z, L w z ∂μ := rfl

/-- Nonnegativity of `populationRisk` for nonnegative losses. -/
theorem populationRisk_nonneg (μ : Measure Z) {L : W → Z → ℝ}
    (hL : ∀ w z, 0 ≤ L w z) (w : W) :
    0 ≤ populationRisk μ L w :=
  integral_nonneg fun z ↦ hL w z

/-- Upper bound `populationRisk μ L w ≤ 1` for `[0, 1]`-bounded losses under a probability measure
`μ`. -/
theorem populationRisk_le_one (μ : Measure Z) [IsProbabilityMeasure μ] {L : W → Z → ℝ}
    (hL_int : ∀ w, Integrable (L w) μ) (hL : ∀ w z, L w z ≤ 1) (w : W) :
    populationRisk μ L w ≤ 1 := by
  calc ∫ z, L w z ∂μ
      ≤ ∫ _ : Z, (1 : ℝ) ∂μ := integral_mono (hL_int w) (integrable_const 1) (fun z ↦ hL w z)
    _ = 1 := by simp

/-- Under an i.i.d. product sample law `Measure.pi (fun _ : Fin m ↦ μ)` with $m > 0$, the expected
empirical risk of any fixed parameter `w` equals its population risk $\mathsf{R}(w)$. -/
theorem integral_empiricalRisk_pi {m : ℕ} (hm : 0 < m) (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : W → Z → ℝ} (w : W) (hL_int : Integrable (L w) μ) :
    ∫ s : Fin m → Z, empiricalRisk L s w ∂(Measure.pi fun _ : Fin m ↦ μ) =
      populationRisk μ L w := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [empiricalRisk_def]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_comp_eval hL_int)]
  have hcoord : ∀ i : Fin m,
      ∫ s : Fin m → Z, L w (s i) ∂(Measure.pi fun _ : Fin m ↦ μ) = populationRisk μ L w :=
    fun i ↦ integral_comp_eval hL_int.aestronglyMeasurable
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, inv_mul_cancel_left₀ hm_ne]

end Population

end RiskFunctionals

/-! ### 5. Per-Epoch Training Exchange Bandwidth (Equation (3)) -/

section TrainingBandwidth

variable {V : Type*} [Fintype V]

/-- The finite set of directed edges of a digraph `T` on a finite vertex set `V`. -/
noncomputable def activeEdgeFinset (T : Digraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter fun e : V × V ↦ T.Adj e.1 e.2

/-- Membership in `activeEdgeFinset T` is adjacency `T.Adj e.1 e.2`. -/
@[simp, grind =]
theorem mem_activeEdgeFinset_iff (T : Digraph V) (e : V × V) :
    e ∈ activeEdgeFinset T ↔ T.Adj e.1 e.2 := by
  classical simp [activeEdgeFinset]

/-- The cardinality of `activeEdgeFinset T` equals `T.arcCount`. -/
@[simp, grind =]
theorem card_activeEdgeFinset (T : Digraph V) :
    (activeEdgeFinset T).card = T.arcCount := by
  classical rw [activeEdgeFinset, Digraph.arcCount_eq_card_filter]

/-- Monotonicity of `activeEdgeFinset` with respect to subgraph inclusion. -/
@[gcongr]
theorem activeEdgeFinset_mono {T₁ T₂ : Digraph V} (h : T₁ ≤ T₂) :
    activeEdgeFinset T₁ ⊆ activeEdgeFinset T₂ := by
  intro e he
  rw [mem_activeEdgeFinset_iff] at he ⊢
  exact h he

/-- The forward activation exchange $s q \sum_{e \in \mathcal{T}} d_e$ (in bits per epoch) over a
training subgraph `T`, where each scalar uses `s` bits, `q` samples are processed per epoch, and
edge `e` carries `d e` real scalars. -/
noncomputable def forwardBandwidth (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) : ℝ :=
  s * q * ∑ e ∈ activeEdgeFinset T, d e

/-- Definitional unfolding of `forwardBandwidth`. -/
theorem forwardBandwidth_def (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) :
    forwardBandwidth s q d T = s * q * ∑ e ∈ activeEdgeFinset T, d e := rfl

/-- The backward error exchange $s q \sum_{e \in \mathcal{T}} d_e$ (in bits per epoch) over the
reverse links of `T`. -/
noncomputable def backwardBandwidth (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) : ℝ :=
  s * q * ∑ e ∈ activeEdgeFinset T, d e

/-- Definitional unfolding of `backwardBandwidth`. -/
theorem backwardBandwidth_def (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) :
    backwardBandwidth s q d T = s * q * ∑ e ∈ activeEdgeFinset T, d e := rfl

/-- **Equation (3)**: Per-epoch training exchange bandwidth
$\mathsf{B}_{\mathcal{T}} = 2 s q \sum_{e \in \mathcal{T}} d_e$ over training subgraph `T`, where
the factor `2` accounts for forward activations and backward errors. -/
noncomputable def trainingBandwidth (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) : ℝ :=
  2 * s * q * ∑ e ∈ activeEdgeFinset T, d e

/-- Definitional unfolding of `trainingBandwidth`. -/
theorem trainingBandwidth_def (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) :
    trainingBandwidth s q d T = 2 * s * q * ∑ e ∈ activeEdgeFinset T, d e := rfl

/-- **Full training-graph bandwidth**
$\mathsf{B}_{\mathrm{full}} = 2 s q \sum_{e \in \mathcal{E}_{\mathrm{tr}}} d_e$
(Section II, line 61). -/
noncomputable def fullBandwidth (s q : ℝ) (d : V × V → ℝ) (E_tr : Digraph V) : ℝ :=
  trainingBandwidth s q d E_tr

/-- Definitional unfolding of `fullBandwidth`. -/
theorem fullBandwidth_def (s q : ℝ) (d : V × V → ℝ) (E_tr : Digraph V) :
    fullBandwidth s q d E_tr = trainingBandwidth s q d E_tr := rfl

/-- The total per-epoch training exchange $\mathsf{B}_{\mathcal{T}}$ is the sum of the forward
activation exchange and the backward error exchange (Section II, line 61). -/
theorem trainingBandwidth_eq_forward_add_backward (s q : ℝ) (d : V × V → ℝ) (T : Digraph V) :
    trainingBandwidth s q d T = forwardBandwidth s q d T + backwardBandwidth s q d T := by
  rw [trainingBandwidth_def, forwardBandwidth_def, backwardBandwidth_def]
  ring

/-- The empty subgraph `⊥` incurs zero training exchange bandwidth. -/
@[simp, grind =]
theorem trainingBandwidth_bot (s q : ℝ) (d : V × V → ℝ) :
    trainingBandwidth s q d (⊥ : Digraph V) = 0 := by
  have hempty : activeEdgeFinset (⊥ : Digraph V) = ∅ := by
    ext e; simp
  rw [trainingBandwidth_def, hempty, Finset.sum_empty, mul_zero]

/-- Nonnegativity of `trainingBandwidth` when $s \ge 0$, $q \ge 0$, and $d_e \ge 0$. -/
theorem trainingBandwidth_nonneg {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    {d : V × V → ℝ} (hd : ∀ e, 0 ≤ d e) (T : Digraph V) :
    0 ≤ trainingBandwidth s q d T := by
  rw [trainingBandwidth_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs) hq)
    (Finset.sum_nonneg fun e _ ↦ hd e)

/-- Pruning a training subgraph ($\mathcal{T}_1 \le \mathcal{T}_2$) monotonically reduces per-epoch
training exchange bandwidth when $s, q, d_e \ge 0$. -/
theorem trainingBandwidth_mono {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    {d : V × V → ℝ} (hd : ∀ e, 0 ≤ d e) {T₁ T₂ : Digraph V} (h : T₁ ≤ T₂) :
    trainingBandwidth s q d T₁ ≤ trainingBandwidth s q d T₂ := by
  rw [trainingBandwidth_def, trainingBandwidth_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg zero_le_two hs) hq)
  exact Finset.sum_le_sum_of_subset_of_nonneg (activeEdgeFinset_mono h) fun e _ _ ↦ hd e

/-- **Exact pruned communication savings**: for any training subgraph
$\mathcal{T} \le \mathcal{E}_{\mathrm{tr}}$,
$\mathsf{B}_{\mathrm{full}} - \mathsf{B}_{\mathcal{T}} =
\mathsf{B}_{\mathcal{E}_{\mathrm{tr}} \setminus \mathcal{T}}$, quantifying the exact bits per epoch
saved by eliminating non-subgraph edges. -/
theorem fullBandwidth_sub_trainingBandwidth (s q : ℝ) (d : V × V → ℝ)
    {T E_tr : Digraph V} (h : T ≤ E_tr) :
    fullBandwidth s q d E_tr - trainingBandwidth s q d T =
      trainingBandwidth s q d (E_tr \ T) := by
  classical
  rw [fullBandwidth_def, trainingBandwidth_def, trainingBandwidth_def, trainingBandwidth_def,
    ← mul_sub]
  congr 1
  have hsub : activeEdgeFinset T ⊆ activeEdgeFinset E_tr := activeEdgeFinset_mono h
  have hsdiff : activeEdgeFinset (E_tr \ T) = activeEdgeFinset E_tr \ activeEdgeFinset T := by
    ext e
    simp only [Finset.mem_sdiff, mem_activeEdgeFinset_iff]
    rfl
  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]

/-- For equal message widths ($d_e = d_0$ for all edges),
$\mathsf{B}_{\mathcal{T}} = 2 s q d_0 |\mathcal{T}|$. -/
theorem trainingBandwidth_const_width (s q d₀ : ℝ) (T : Digraph V) :
    trainingBandwidth s q (fun _ ↦ d₀) T = 2 * s * q * d₀ * (T.arcCount : ℝ) := by
  rw [trainingBandwidth_def, Finset.sum_const, card_activeEdgeFinset, nsmul_eq_mul]
  ring

end TrainingBandwidth

end Papers.arxiv_2605_23424
