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

public import Papers.arxiv_2605_23424.FiniteRateGeneralization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases

/-!
# Section IV-A 10-Node Synthetic Benchmark and Intended-Domain Non-Vacuity Witnesses

This module formalizes Section IV-A, Figure 2 (`\label{fig:topology}`, `din-topo.tex`), Table I,
and concrete intended-domain instantiations of Proposition 1,
Proposition 2, and Corollary 1 of `arXiv:2605.23424v1`:

1. **Concrete 10-node distributed classification topology (Section IV-A, Figure 2 `din-topo.tex`)**:
   the 10-node network on `Fin 10` (`sensorNodes = {0, 1, 2, 3, 4, 5}`,
   `relayNodes = {6, 7, 8}`, `fusionNode = 9`) with the 27-edge candidate INL training graph
   `candidateTopology` ($\mathcal{E}_{\mathrm{tr}}$) and the 8-edge Dijkstra-pruned shortest-path
   tree `dijkstraTreeTopology` ($\mathcal{T}_D$), verifying edge counts
   (`arcCount_candidateTopology`, `arcCount_dijkstraTreeTopology`), DAG acyclicity
   (`isAcyclic_candidateTopology`, `isAcyclic_dijkstraTreeTopology`), unique next-hop reverse
   out-forest structure (`isOutForest_reverse_dijkstraTreeTopology`), and sensor-to-fusion
   reachability (`sensorNodes_reachable_in_dijkstraTreeTopology`).
2. **Realization of `dijkstraTreeTopology` as the Proposition 1 shortest-path routing union**:
   explicit 2-hop paths `dijkstraSensorPaths` from each sensor $j \in \mathcal{J}$ through relays
   $6$ ($R_1$) and $7$ ($R_2$) to the fusion node $9$ ($F$), proving that
   `routingUnionDigraph candidateTopology sensorNodes fusionNode dijkstraSensorPaths =
   dijkstraTreeTopology`, linking `syntheticEdgeCost` directly to Equation (4) (`edgeCost`) via
   `syntheticEdgeCost_eq_edgeCost`, evaluating reverse-Dijkstra distances on `candidateTopology`
   (`reverseDijkstraDist_candidateTopology_sensor`), and verifying Proposition 1
   (`dijkstraSensorPaths_spt_optimal`).
3. **Table I bandwidth ratio, exchange gain, and bit budgets**:
   active-edge exchange ratio $8/27$ (`synthetic_bandwidth_ratio`), training-exchange gain
   $G_B = 1 - 8/27 = 19/27 \approx 70.4\%$ (`synthetic_trainingExchangeGain`), and exact per-epoch
   bit budgets $622{,}080$ bits ($0.622$ Mbit) for dense INL vs. $184{,}320$ bits ($0.184$ Mbit)
   for Dijkstra-pruned INL at $q = 120$ samples, $s = 32$ bits/scalar, and $d_0 = 3$ scalars/link
   (`synthetic_table_bandwidth_values`).
4. **Intended-domain non-vacuity witnesses**:
   instantiation of the Section II DAG backward error propagation on `dijkstraTreeTopology`
   (`dijkstraTree_unused_relay_zero_backwardError`), and the genuinely non-degenerate binary
   classification witness `exists_nontrivial_sparse_inl_risk_witness` on `diagonalBoolMeasure`
   with non-constant `topologyRateDistortion` ($\mathsf{D}_{\mathcal{T}}(0) = 1/2 > 0 =
   \mathsf{D}_{\mathcal{T}}(3/4)$), strictly positive mutual information
   $I(S; W_{\mathcal{T}}) = \ln 2 > 0$, and positive generalization gap
   ($\mathbb{E}[\mathsf{R}_S] = 1/4 < 1/2 = \mathbb{E}[\mathsf{R}]$) satisfying all hypotheses
   and conclusions of Proposition 2 and Corollary 1 jointly.

## Main declarations

- `Papers.arxiv_2605_23424.sensorNodes`, `Papers.arxiv_2605_23424.relayNodes`,
  `Papers.arxiv_2605_23424.fusionNode`
- `Papers.arxiv_2605_23424.candidateTopology`,
  `Papers.arxiv_2605_23424.dijkstraTreeTopology`,
  `Papers.arxiv_2605_23424.arcCount_candidateTopology`,
  `Papers.arxiv_2605_23424.arcCount_dijkstraTreeTopology`
- `Papers.arxiv_2605_23424.isAcyclic_candidateTopology`,
  `Papers.arxiv_2605_23424.isAcyclic_dijkstraTreeTopology`,
  `Papers.arxiv_2605_23424.isOutForest_reverse_dijkstraTreeTopology`,
  `Papers.arxiv_2605_23424.sensorNodes_reachable_in_dijkstraTreeTopology`
- `Papers.arxiv_2605_23424.dijkstraRelay`,
  `Papers.arxiv_2605_23424.dijkstraSensorPaths`,
  `Papers.arxiv_2605_23424.routingUnionDigraph_dijkstraSensorPaths`,
  `Papers.arxiv_2605_23424.syntheticEdgeCost_eq_edgeCost`,
  `Papers.arxiv_2605_23424.reverseDijkstraDist_candidateTopology_sensor`,
  `Papers.arxiv_2605_23424.dijkstraSensorPaths_spt_optimal`
- `Papers.arxiv_2605_23424.synthetic_bandwidth_ratio`,
  `Papers.arxiv_2605_23424.synthetic_trainingExchangeGain`,
  `Papers.arxiv_2605_23424.synthetic_table_bandwidth_values`
- `Papers.arxiv_2605_23424.dijkstraTree_unused_relay_zero_backwardError`,
  `Papers.arxiv_2605_23424.exists_nontrivial_sparse_inl_risk_witness`

## Source correspondence

- `main_sub.tex`:
  - Section IV-A (lines 174–208), Figure 2 (`\label{fig:topology}`, `din-topo.tex`), and Table I
    (`\label{tab:synthetic_results}`, lines 178–196).
  - Proposition 1, Proposition 2, and Corollary 1 intended-domain instantiations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23424

open MeasureTheory ProbabilityTheory InformationTheory Relation
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 1. Concrete 10-Node Synthetic Distributed-Classification Topology (Section IV-A, Fig. 2) -/

section SyntheticTopology

/-- The 6 sensing nodes $\mathcal{J} = \{0, 1, 2, 3, 4, 5\}$ ($S_1, \dots, S_6$ in Figure 2) of the
Section IV-A distributed classification network on `Fin 10`. -/
def sensorNodes : Finset (Fin 10) :=
  {0, 1, 2, 3, 4, 5}

/-- The 3 relay nodes $\{6, 7, 8\}$ ($R_1, R_2, R_3$ in Figure 2) of the Section IV-A network. -/
def relayNodes : Finset (Fin 10) :=
  {6, 7, 8}

/-- The fusion node $r = 9$ ($F$ in Figure 2) of the Section IV-A network. -/
def fusionNode : Fin 10 :=
  9

/-- The candidate INL training graph $\mathcal{E}_{\mathrm{tr}}$ on `Fin 10` (Section IV-A, line
176 and Figure 2 `din-topo.tex`): every sensor $j \in \{0, \dots, 5\}$ connects to every relay
$k \in \{6, 7, 8\}$ and directly to the fusion node $9$, and every relay $k \in \{6, 7, 8\}$
connects to the fusion node $9$. -/
def candidateTopology : Digraph (Fin 10) where
  Adj u v :=
    (u.val < 6 ∧ 6 ≤ v.val ∧ v.val ≤ 8) ∨
      (u.val < 6 ∧ v.val = 9) ∨
      (6 ≤ u.val ∧ u.val ≤ 8 ∧ v.val = 9)

instance instDecidableRelCandidateTopologyAdj : DecidableRel candidateTopology.Adj :=
  fun u v ↦ by unfold candidateTopology; infer_instance

/-- The Dijkstra-pruned shortest-path tree $\mathcal{T}_D$ on `Fin 10` (Section IV-A, line 176 and
Figure 2 `din-topo.tex` line 49), retaining the 8 active directed edges
$\{(0,6), (1,6), (2,7), (3,6), (4,6), (5,7), (6,9), (7,9)\}$. -/
def dijkstraTreeTopology : Digraph (Fin 10) where
  Adj u v :=
    (u = 0 ∧ v = 6) ∨ (u = 1 ∧ v = 6) ∨ (u = 2 ∧ v = 7) ∨
      (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 7) ∨
      (u = 6 ∧ v = 9) ∨ (u = 7 ∧ v = 9)

instance instDecidableRelDijkstraTreeTopologyAdj : DecidableRel dijkstraTreeTopology.Adj :=
  fun u v ↦ by unfold dijkstraTreeTopology; infer_instance

/-- The sensor set has 6 nodes, the relay set has 3 nodes, and `fusionNode = 9`. -/
theorem card_sensorNodes_and_relayNodes :
    sensorNodes.card = 6 ∧ relayNodes.card = 3 ∧ fusionNode = 9 := by
  decide

/-- **Candidate edge count (Section IV-A, line 176 & Table I)**: the candidate INL graph has
$|\mathcal{E}_{\mathrm{tr}}| = 27$ training-active directed edges. -/
theorem arcCount_candidateTopology :
    candidateTopology.arcCount = 27 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- **Dijkstra SPT edge count (Section IV-A, line 176 & Table I)**: the Dijkstra-pruned topology
retains $|\mathcal{T}_D| = 8$ active directed edges. -/
theorem arcCount_dijkstraTreeTopology :
    dijkstraTreeTopology.arcCount = 8 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- Every retained SPT edge in `dijkstraTreeTopology` is a feasible edge of `candidateTopology`. -/
theorem dijkstraTreeTopology_le_candidateTopology :
    dijkstraTreeTopology ≤ candidateTopology := by
  intro u v
  revert u v
  decide

/-- Every directed edge `(u, v)` in `candidateTopology` is strictly increasing (`u < v`). -/
theorem candidateTopology_lt_of_adj {u v : Fin 10} (h : candidateTopology.Adj u v) :
    u < v := by
  revert h u v
  decide

/-- The candidate INL training graph `candidateTopology` is a directed acyclic graph (DAG). -/
theorem isAcyclic_candidateTopology :
    candidateTopology.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨Equiv.refl (Fin 10), fun u v h ↦ candidateTopology_lt_of_adj h⟩

/-- The Dijkstra-pruned SPT `dijkstraTreeTopology` is a directed acyclic graph (DAG). -/
theorem isAcyclic_dijkstraTreeTopology :
    dijkstraTreeTopology.IsAcyclic :=
  isAcyclic_candidateTopology.anti dijkstraTreeTopology_le_candidateTopology

/-- Every vertex in `dijkstraTreeTopology` has out-degree at most `1` (unique next hop), so
`dijkstraTreeTopology.reverse` is an out-forest (`Digraph.IsOutForest`). -/
theorem isOutForest_reverse_dijkstraTreeTopology :
    dijkstraTreeTopology.reverse.IsOutForest := by
  rw [Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one]
  refine ⟨Digraph.isAcyclic_reverse_iff.mpr isAcyclic_dijkstraTreeTopology, fun v ↦ ?_⟩
  rw [Digraph.inDegree_reverse, Digraph.outDegree_eq_card_filter]
  revert v
  decide

/-- Every sensor node $j \in \{0, 1, 2, 3, 4, 5\}$ has a directed 2-hop information path to the
fusion node $9$ in `dijkstraTreeTopology` (via relay $6$ or relay $7$). -/
theorem sensorNodes_reachable_in_dijkstraTreeTopology :
    ∀ j ∈ sensorNodes, ReflTransGen dijkstraTreeTopology.Adj j fusionNode := by
  intro j hj
  fin_cases hj
  · exact (ReflTransGen.single (by decide : dijkstraTreeTopology.Adj 0 6)).tail (by decide)
  · exact (ReflTransGen.single (by decide : dijkstraTreeTopology.Adj 1 6)).tail (by decide)
  · exact (ReflTransGen.single (by decide : dijkstraTreeTopology.Adj 2 7)).tail (by decide)
  · exact (ReflTransGen.single (by decide : dijkstraTreeTopology.Adj 3 6)).tail (by decide)
  · exact (ReflTransGen.single (by decide : dijkstraTreeTopology.Adj 4 6)).tail (by decide)
  · exact (ReflTransGen.single (by decide : dijkstraTreeTopology.Adj 5 7)).tail (by decide)

/-! ### 2. Realization of `dijkstraTreeTopology` as a Proposition 1 Shortest-Path Routing Union -/

/-- The relay node $k \in \{6, 7\}$ ($R_1$ or $R_2$) assigned by reverse-Dijkstra to sensor $j$ in
Figure 2 (`din-topo.tex`): sensors $2$ and $5$ ($S_3, S_6$) route via relay $7$ ($R_2$), and
sensors $0, 1, 3, 4$ ($S_1, S_2, S_4, S_5$) route via relay $6$ ($R_1$). -/
def dijkstraRelay (j : Fin 10) : Fin 10 :=
  if j = 2 ∨ j = 5 then 7 else 6

/-- Every sensor $j \in \mathcal{J}$ connects to its assigned relay `dijkstraRelay j` in
`dijkstraTreeTopology`. -/
theorem dijkstraTreeTopology_adj_dijkstraRelay {j : Fin 10} (hj : j ∈ sensorNodes) :
    dijkstraTreeTopology.Adj j (dijkstraRelay j) := by
  revert hj j
  decide

/-- Every assigned relay `dijkstraRelay j` connects to `fusionNode` ($9$) in
`dijkstraTreeTopology`. -/
theorem dijkstraTreeTopology_adj_dijkstraRelay_fusion (j : Fin 10) :
    dijkstraTreeTopology.Adj (dijkstraRelay j) fusionNode := by
  revert j
  decide

/-- The 6 concrete 2-hop sensor-to-fusion paths $P_j^D$ (`j → dijkstraRelay j → fusionNode`) in
`candidateTopology` selected by reverse-Dijkstra in Figure 2 (`din-topo.tex`). -/
def dijkstraSensorPaths (j : Fin 10) (hj : j ∈ sensorNodes) :
    TauCeti.ArrowWalk candidateTopology.AdjHom j fusionNode :=
  TauCeti.ArrowWalk.cons
    (TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.nil j : TauCeti.ArrowWalk candidateTopology.AdjHom j j)
      ⟨dijkstraTreeTopology_le_candidateTopology (dijkstraTreeTopology_adj_dijkstraRelay hj)⟩)
    ⟨dijkstraTreeTopology_le_candidateTopology (dijkstraTreeTopology_adj_dijkstraRelay_fusion j)⟩

/-- The union of the 6 reverse-Dijkstra paths `dijkstraSensorPaths` over `sensorNodes` is
identical to the 8-edge pruned topology `dijkstraTreeTopology` ($\mathcal{T}_D =
\bigcup_{j \in \mathcal{J}} P_j^D$). -/
theorem routingUnionDigraph_dijkstraSensorPaths :
    routingUnionDigraph candidateTopology sensorNodes fusionNode dijkstraSensorPaths =
      dijkstraTreeTopology := by
  ext u v
  simp only [routingUnionDigraph_adj, dijkstraSensorPaths, walkSubdigraph_cons, walkSubdigraph_nil,
    Digraph.sup_adj, Digraph.bot_adj, singleArcDigraph_adj, false_or]
  revert u v
  decide

/-- Concrete positive link-cost assignment on `Fin 10 × Fin 10` for which the 8 high-capacity
edges of `dijkstraTreeTopology` have unit cost `1` and all other links have cost `3`. -/
def syntheticEdgeCost (e : Fin 10 × Fin 10) : ℝ :=
  if dijkstraTreeTopology.Adj e.1 e.2 then 1 else 3

/-- Realization of `syntheticEdgeCost` directly via the Equation (4)
inverse-capacity link-cost formula `edgeCost` with positive regularization $\varepsilon = 1/4$,
high capacity $C_e = 3/4$ on retained SPT links, and low capacity $C_e = 1/12$ on pruned links. -/
theorem syntheticEdgeCost_eq_edgeCost (e : Fin 10 × Fin 10) :
    syntheticEdgeCost e =
      edgeCost 1 0 0 1 (1 / 4)
        (fun e' ↦ if dijkstraTreeTopology.Adj e'.1 e'.2 then 3 / 4 else 1 / 12)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) e := by
  unfold syntheticEdgeCost
  rw [edgeCost_def]
  split_ifs <;> norm_num

/-- Every link cost in `syntheticEdgeCost` is nonnegative (`≥ 1 > 0`). -/
theorem syntheticEdgeCost_nonneg (u v : Fin 10) :
    0 ≤ syntheticEdgeCost (u, v) := by
  unfold syntheticEdgeCost
  split_ifs <;> norm_num

private lemma one_le_syntheticEdgeCost (u v : Fin 10) :
    1 ≤ syntheticEdgeCost (u, v) := by
  unfold syntheticEdgeCost
  split_ifs <;> norm_num

private lemma pathEdgeCost_nonneg_synthetic {u v : Fin 10}
    (p : TauCeti.ArrowWalk candidateTopology.AdjHom u v) :
    0 ≤ pathEdgeCost candidateTopology syntheticEdgeCost p := by
  induction p with
  | nil => simp [pathEdgeCost_nil]
  | @cons w z q e ih =>
    rw [pathEdgeCost_cons]
    exact add_nonneg ih (syntheticEdgeCost_nonneg w z)

private lemma walkCost_ge_one_of_ne {u v : Fin 10} (huv : u ≠ v)
    (p : TauCeti.ArrowWalk candidateTopology.AdjHom u v) :
    1 ≤ pathEdgeCost candidateTopology syntheticEdgeCost p := by
  cases p with
  | nil => exact (huv rfl).elim
  | @cons w _ q e =>
    rw [pathEdgeCost_cons]
    have h1 : 0 ≤ pathEdgeCost candidateTopology syntheticEdgeCost q :=
      pathEdgeCost_nonneg_synthetic q
    have h2 : 1 ≤ syntheticEdgeCost (w, v) := one_le_syntheticEdgeCost w v
    linarith

private lemma ne_fusionNode_of_mem_sensorNodes {j : Fin 10} (hj : j ∈ sensorNodes) :
    j ≠ fusionNode := by
  revert hj j
  decide

private lemma not_dijkstraTreeTopology_adj_fusion_of_mem_sensorNodes {j : Fin 10}
    (hj : j ∈ sensorNodes) :
    ¬ dijkstraTreeTopology.Adj j fusionNode := by
  revert hj j
  decide

private lemma two_le_pathEdgeCost_sensor_to_fusion {j : Fin 10} (hj : j ∈ sensorNodes)
    (p : TauCeti.ArrowWalk candidateTopology.AdjHom j fusionNode) :
    2 ≤ pathEdgeCost candidateTopology syntheticEdgeCost p := by
  cases p with
  | nil => exact (ne_fusionNode_of_mem_sensorNodes hj rfl).elim
  | @cons w _ q e =>
    rw [pathEdgeCost_cons]
    by_cases hw : j = w
    · subst hw
      have hcost3 : syntheticEdgeCost (j, fusionNode) = 3 := by
        unfold syntheticEdgeCost
        simp [not_dijkstraTreeTopology_adj_fusion_of_mem_sensorNodes hj]
      have hq : 0 ≤ pathEdgeCost candidateTopology syntheticEdgeCost q :=
        pathEdgeCost_nonneg_synthetic q
      linarith
    · have h1 : 1 ≤ pathEdgeCost candidateTopology syntheticEdgeCost q :=
        walkCost_ge_one_of_ne hw q
      have h2 : 1 ≤ syntheticEdgeCost (w, fusionNode) := one_le_syntheticEdgeCost w fusionNode
      linarith

/-- Each 2-hop path `dijkstraSensorPaths j hj` has path cost `2` under `syntheticEdgeCost` and
attains the exact shortest-path distance `shortestPathDistance candidateTopology syntheticEdgeCost j
fusionNode`. -/
theorem pathEdgeCost_dijkstraSensorPaths (j : Fin 10) (hj : j ∈ sensorNodes) :
    pathEdgeCost candidateTopology syntheticEdgeCost (dijkstraSensorPaths j hj) = 2 ∧
      pathEdgeCost candidateTopology syntheticEdgeCost (dijkstraSensorPaths j hj) =
        shortestPathDistance candidateTopology syntheticEdgeCost j fusionNode := by
  have hcost : pathEdgeCost candidateTopology syntheticEdgeCost (dijkstraSensorPaths j hj) = 2 := by
    rw [dijkstraSensorPaths, pathEdgeCost_cons, pathEdgeCost_cons, pathEdgeCost_nil, zero_add]
    have h1 : syntheticEdgeCost (j, dijkstraRelay j) = 1 := by
      unfold syntheticEdgeCost
      simp [dijkstraTreeTopology_adj_dijkstraRelay hj]
    have h2 : syntheticEdgeCost (dijkstraRelay j, fusionNode) = 1 := by
      unfold syntheticEdgeCost
      simp [dijkstraTreeTopology_adj_dijkstraRelay_fusion j]
    linarith
  refine ⟨hcost, le_antisymm ?_
    (shortestPathDistance_le_pathEdgeCost (fun u v _ ↦ syntheticEdgeCost_nonneg u v)
      (dijkstraSensorPaths j hj))⟩
  obtain ⟨p, hp⟩ := exists_shortest_simplePath (fun u v _ ↦ syntheticEdgeCost_nonneg u v)
    ⟨dijkstraSensorPaths j hj⟩
  rw [hcost, ← hp]
  exact two_le_pathEdgeCost_sensor_to_fusion hj p.1

/-- Reverse-Dijkstra (`Quiver.dijkstraDist` on `candidateTopology.reverse` from `fusionNode`)
computes exact distance `2` for every sensor node `j ∈ sensorNodes` under `syntheticEdgeCost`. -/
theorem reverseDijkstraDist_candidateTopology_sensor (j : Fin 10) (hj : j ∈ sensorNodes) :
    reverseDijkstraDist candidateTopology syntheticEdgeCost fusionNode j = (2 : ℝ) := by
  rw [reverseDijkstraDist_eq_shortestPathDistance (fun u v _ ↦ syntheticEdgeCost_nonneg u v)
    ⟨dijkstraSensorPaths j hj⟩]
  have h := pathEdgeCost_dijkstraSensorPaths j hj
  rw [← h.2, h.1]

/-- **Proposition 1 instantiated on the Section IV-A 10-node topology**: `dijkstraSensorPaths`
minimizes the path-additive routing cost `routingPathCost` over all feasible sensor-to-fusion
routings in `candidateTopology`, with total path-additive cost $6 \times 2 = 12$ and unique-edge
Steiner tree cost $8 \times 1 = 8 \le 12$, while its path union `dijkstraTreeTopology` preserves
directed reachability from every sensor $j \in \mathcal{J}$ to `fusionNode`. -/
theorem dijkstraSensorPaths_spt_optimal :
    routingPathCost candidateTopology syntheticEdgeCost sensorNodes fusionNode
        dijkstraSensorPaths = 12 ∧
      steinerSubgraphCost syntheticEdgeCost dijkstraTreeTopology = 8 ∧
      (∀ P : ∀ j ∈ sensorNodes, TauCeti.ArrowWalk candidateTopology.AdjHom j fusionNode,
        routingPathCost candidateTopology syntheticEdgeCost sensorNodes fusionNode
          dijkstraSensorPaths ≤
          routingPathCost candidateTopology syntheticEdgeCost sensorNodes fusionNode P) ∧
      (∀ j ∈ sensorNodes, ReflTransGen dijkstraTreeTopology.Adj j fusionNode) := by
  have hopt := spt_routing_optimality (G := candidateTopology) (ω := syntheticEdgeCost)
    (fun u v _ ↦ syntheticEdgeCost_nonneg u v) sensorNodes fusionNode dijkstraSensorPaths
    (fun j hj ↦ (pathEdgeCost_dijkstraSensorPaths j hj).2)
  have htot : routingPathCost candidateTopology syntheticEdgeCost sensorNodes fusionNode
      dijkstraSensorPaths = 12 := by
    rw [routingPathCost_def]
    have h2 : ∀ j : {x // x ∈ sensorNodes},
        pathEdgeCost candidateTopology syntheticEdgeCost (dijkstraSensorPaths j.1 j.2) = 2 :=
      fun j ↦ (pathEdgeCost_dijkstraSensorPaths j.1 j.2).1
    simp_rw [h2, Finset.sum_const, Finset.card_attach]
    have hcard : sensorNodes.card = 6 := by decide
    rw [hcard]
    norm_num
  have hsteiner : steinerSubgraphCost syntheticEdgeCost dijkstraTreeTopology = 8 := by
    rw [steinerSubgraphCost_def]
    have h1 : ∀ e ∈ activeEdgeFinset dijkstraTreeTopology, syntheticEdgeCost e = 1 := by
      intro e he
      rw [mem_activeEdgeFinset_iff] at he
      unfold syntheticEdgeCost
      simp [he]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_activeEdgeFinset,
      arcCount_dijkstraTreeTopology]
    norm_num
  refine ⟨htot, hsteiner, fun P ↦ (hopt P).2.1, ?_⟩
  rw [← routingUnionDigraph_dijkstraSensorPaths]
  exact (hopt dijkstraSensorPaths).2.2

/-! ### 3. Table I Bandwidth Ratio, Gain, and Bit Budgets -/

/-- **Synthetic benchmark active-edge bandwidth ratio (Section IV-A, line 208)**: for equal message
widths ($d_0 \neq 0$, $s \neq 0$, $q \neq 0$),
$\frac{\mathsf{B}_{\mathcal{T}_D}}{\mathsf{B}_{\mathrm{full}}} = \frac{8}{27}$ ($\approx 0.296$). -/
theorem synthetic_bandwidth_ratio {s q d₀ : ℝ} (hs : s ≠ 0) (hq : q ≠ 0) (hd₀ : d₀ ≠ 0) :
    trainingBandwidth s q (fun _ ↦ d₀) dijkstraTreeTopology /
        fullBandwidth s q (fun _ ↦ d₀) candidateTopology =
      (8 : ℝ) / 27 := by
  rw [bandwidth_ratio_const_width hs hq hd₀, arcCount_dijkstraTreeTopology,
    arcCount_candidateTopology]
  norm_num

/-- **Synthetic benchmark training-exchange gain (Abstract, Section III-A Eq. (13), and Section
IV-A Fig. 3 caption)**: for equal message widths ($d_0 \neq 0$, $s \neq 0$, $q \neq 0$),
$G_B = 1 - \frac{8}{27} = \frac{19}{27}$ ($\approx 70.37\% \approx 70.4\%$ reduction in active
training exchange). -/
theorem synthetic_trainingExchangeGain {s q d₀ : ℝ} (hs : s ≠ 0) (hq : q ≠ 0) (hd₀ : d₀ ≠ 0) :
    trainingExchangeGain s q (fun _ ↦ d₀) dijkstraTreeTopology candidateTopology =
      (19 : ℝ) / 27 := by
  rw [trainingExchangeGain_const_width hs hq hd₀, arcCount_dijkstraTreeTopology,
    arcCount_candidateTopology]
  norm_num

/-- **Exact Table I per-epoch bit-exchange budgets**: for
$q = 120$ training samples, $s = 32$ bits per scalar, and message width $d_0 = 3$ scalars per link,
dense INL transmits $622{,}080$ bits ($0.62208$ Mbit, rounded to `0.622` Mbit in Table I) per
epoch, whereas Dijkstra-pruned INL transmits $184{,}320$ bits ($0.18432$ Mbit, rounded to `0.184`
Mbit in Table I) per epoch. -/
theorem synthetic_table_bandwidth_values :
    fullBandwidth 32 120 (fun _ ↦ 3) candidateTopology = 622080 ∧
      trainingBandwidth 32 120 (fun _ ↦ 3) dijkstraTreeTopology = 184320 := by
  rw [fullBandwidth_def, trainingBandwidth_const_width, trainingBandwidth_const_width,
    arcCount_candidateTopology, arcCount_dijkstraTreeTopology]
  norm_num

end SyntheticTopology

/-! ### 4. Intended-Domain Non-Vacuity Witnesses for Sections II and III -/

section NonVacuityWitnesses

private lemma not_dijkstraTreeTopology_adj_eight (w : Fin 10) :
    ¬ dijkstraTreeTopology.Adj 8 w := by
  revert w
  decide

/-- **Intended-domain instantiation of Section II backward error propagation on
`dijkstraTreeTopology`**: relay node $8$ ($R_3$ in Figure 2) is pruned by reverse-Dijkstra and has
no directed path to `fusionNode = 9` in `dijkstraTreeTopology`, so its backward error signal
$\delta_8$ vanishes identically for every choice of local transposed Jacobians and root loss
gradient. -/
theorem dijkstraTree_unused_relay_zero_backwardError
    {E : Type*} [AddCommMonoid E]
    (errRoot : E) (backMap : Fin 10 → Fin 10 → E →+ E) :
    backwardError isAcyclic_dijkstraTreeTopology fusionNode errRoot backMap 8 = 0 := by
  refine backwardError_eq_zero_of_not_reachable isAcyclic_dijkstraTreeTopology
    fusionNode errRoot backMap ?_
  intro hreach
  rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨w, h8w, -⟩
  · exact (by decide : (8 : Fin 10) ≠ fusionNode) hEq
  · exact not_dijkstraTreeTopology_adj_eight w h8w

private lemma integral_diagonalBoolMeasure (g : Bool × Bool → ℝ) :
    ∫ p : Bool × Bool, g p ∂diagonalBoolMeasure =
      (1 / 2 : ℝ) * g (false, false) + (1 / 2 : ℝ) * g (true, true) := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def,
    diagonalBoolMeasure_singleton, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_zero, smul_eq_mul, zero_mul,
    add_zero, zero_add]
  ring

private lemma binaryLoss_integral_prob (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * (∫ t : Bool, (if t == false then (0 : ℝ) else 1) ∂ν) +
      (1 / 2 : ℝ) * (∫ t : Bool, (if t == true then (0 : ℝ) else 1) ∂ν) = 1 / 2 := by
  have h1 : ∫ t : Bool, (if t == false then (0 : ℝ) else 1) ∂ν = (ν {true}).toReal := by
    rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
    simp [measureReal_def]
  have h2 : ∫ t : Bool, (if t == true then (0 : ℝ) else 1) ∂ν = (ν {false}).toReal := by
    rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
    simp [measureReal_def]
  rw [h1, h2]
  have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
    ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  have hadd : ν {true} + ν {false} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton false), huniv, measure_univ]
  have htoReal : (ν {true}).toReal + (ν {false}).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _), hadd, ENNReal.toReal_one]
  linarith

/-- **Joint intended-domain non-vacuity witness for Proposition 2 and Corollary 1**:
exhibits a non-degenerate binary classification problem on `Bool × Bool` with uniform diagonal
joint law `diagonalBoolMeasure`, 0–1 classification loss $\ell$, non-constant rate-distortion
function ($\mathsf{D}_{\mathcal{T}}(0) = 1/2 > 0 = \mathsf{D}_{\mathcal{T}}(3/4)$), sample size
$m = 2$, sample-dependent learned parameter $W_{\mathcal{T}}(s) = (s_0)_1$ with strictly positive
mutual information $I(S; W_{\mathcal{T}}) = \ln 2 > 0$, positive generalization gap
($\mathbb{E}[\mathsf{R}_S] = 1/4 < 1/2 = \mathbb{E}[\mathsf{R}]$), and strictly positive gating
rate budget $0 < R_g < C_g$ satisfying all hypotheses and conclusions of
`sparse_inl_population_risk_bound` and `near_saturation_population_risk_bound` jointly. -/
theorem exists_nontrivial_sparse_inl_risk_witness :
    ∃ (μZY : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μZY)
      (ℓ : Bool → Bool → ℝ)
      (yHat_T : Bool → Bool → Bool)
      (yHat_w : Bool → Bool → Bool → Bool)
      (gateKernel : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel gateKernel)
      (ρ : Measure ((Fin 2 → Bool × Bool) × Bool)) (_ : IsProbabilityMeasure ρ)
      (R_g C_g η L_T δ_m : ℝ),
      (∀ yHat y, 0 ≤ ℓ yHat y) ∧ (∀ yHat y, ℓ yHat y ≤ 1) ∧
      ℓ true false ≠ ℓ true true ∧
      Measurable
        (fun q : (Bool × (Bool × Bool)) × Bool ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2) ∧
      ρ.fst = Measure.pi (fun _ : Fin 2 ↦ μZY) ∧
      0 < mutualInfo ρ ∧ mutualInfo ρ ≠ ⊤ ∧
      0 < R_g ∧ R_g < C_g ∧ 0 < C_g - R_g ∧ C_g - R_g ≤ η ∧
      0 ≤ L_T ∧ 0 < δ_m ∧
      topologyRateDistortion μZY ℓ yHat_T 0 = 1 / 2 ∧
      topologyRateDistortion μZY ℓ yHat_T R_g = 0 ∧
      (∀ R₁ ∈ Set.Icc (C_g - η) C_g, ∀ R₂ ∈ Set.Icc (C_g - η) C_g,
        |topologyRateDistortion μZY ℓ yHat_T R₁ - topologyRateDistortion μZY ℓ yHat_T R₂| ≤
          L_T * |R₁ - R₂|) ∧
      ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ = 1 / 4 ∧
      ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ = 1 / 2 ∧
      ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ ≤
        topologyRateDistortion μZY ℓ yHat_T R_g + δ_m ∧
      ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ ≤
        topologyRateDistortion μZY ℓ yHat_T C_g + L_T * η + δ_m +
          Real.sqrt ((2 / (2 : ℝ)) * (mutualInfo ρ).toReal) := by
  let μZY : Measure (Bool × Bool) := diagonalBoolMeasure
  let ℓ : Bool → Bool → ℝ := fun yHat y ↦ if yHat == y then 0 else 1
  let yHat_T : Bool → Bool → Bool := fun _ t ↦ t
  let yHat_w : Bool → Bool → Bool → Bool := fun _ _ t ↦ t
  let gateKernel : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.fst measurable_fst
  let μS : Measure (Fin 2 → Bool × Bool) := Measure.pi (fun _ : Fin 2 ↦ μZY)
  let alg : (Fin 2 → Bool × Bool) → Bool := fun s ↦ (s 0).1
  have halg_meas : Measurable alg := measurable_of_finite _
  let κAlg : Kernel (Fin 2 → Bool × Bool) Bool := Kernel.deterministic alg halg_meas
  let ρ : Measure ((Fin 2 → Bool × Bool) × Bool) := μS ⊗ₘ κAlg
  have hℓ₀ : ∀ yHat y, 0 ≤ ℓ yHat y := fun yHat y ↦ by cases yHat <;> cases y <;> norm_num [ℓ]
  have hℓ₁ : ∀ yHat y, ℓ yHat y ≤ 1 := fun yHat y ↦ by cases yHat <;> cases y <;> norm_num [ℓ]
  have hℓ_ne : ℓ true false ≠ ℓ true true := by norm_num [ℓ]
  have hℓw_meas :
      Measurable
        (fun q : (Bool × (Bool × Bool)) × Bool ↦ ℓ (yHat_w q.1.1 q.1.2.1 q.2) q.1.2.2) :=
    measurable_of_finite _
  have hρ_fst : ρ.fst = μS := Measure.fst_compProd μS κAlg
  -- Compute `mutualInfo ρ = ENNReal.ofReal (Real.log 2) ∈ (0, ∞)`.
  have hρ_map : ρ = μS.map (fun s ↦ (s, alg s)) := by
    change μS ⊗ₘ Kernel.deterministic alg halg_meas = _
    rw [Measure.compProd_deterministic]
  have hI_le : mutualInfo ρ ≤ ENNReal.ofReal (Real.log 2) := by
    have hch : mutualInfo ρ = channelMutualInfo μS κAlg := (channelMutualInfo_def μS κAlg).symm
    rw [hch]
    calc channelMutualInfo μS κAlg
        ≤ ∫⁻ s, klDiv (κAlg s) uniformBoolMeasure ∂μS :=
          channelMutualInfo_le_lintegral_klDiv μS κAlg uniformBoolMeasure
      _ = ∫⁻ _ : Fin 2 → Bool × Bool, ENNReal.ofReal (Real.log 2) ∂μS := by
          refine lintegral_congr fun s ↦ ?_
          rw [Kernel.deterministic_apply, klDiv_dirac_uniformBoolMeasure]
      _ = ENNReal.ofReal (Real.log 2) := by simp
  have hI_ge : ENNReal.ofReal (Real.log 2) ≤ mutualInfo ρ := by
    have hproj_meas : Measurable (fun s : Fin 2 → Bool × Bool ↦ (s 0).1) := measurable_of_finite _
    have hmap_diag : ρ.map (Prod.map (fun s : Fin 2 → Bool × Bool ↦ (s 0).1) id) =
        diagonalBoolMeasure := by
      rw [hρ_map, Measure.map_map (hproj_meas.prodMap measurable_id)
        (measurable_of_finite _)]
      have hcomp : (Prod.map (fun s : Fin 2 → Bool × Bool ↦ (s 0).1) id ∘
          fun s ↦ (s, alg s)) = (fun p : Bool × Bool ↦ (p.1, p.1)) ∘ Function.eval 0 := by
        ext s <;> rfl
      rw [hcomp, ← Measure.map_map (measurable_of_finite _)
        (measurable_of_finite _ : Measurable (Function.eval (0 : Fin 2)))]
      have heval : μS.map (Function.eval (0 : Fin 2)) = μZY :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μZY) 0).map_eq
      rw [heval]
      change diagonalBoolMeasure.map (fun p : Bool × Bool ↦ (p.1, p.1)) = diagonalBoolMeasure
      rw [diagonalBoolMeasure_def,
        Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
      rfl
    rw [← mutualInfo_diagonalBoolMeasure, ← hmap_diag]
    exact mutualInfo_map_prodMap_le ρ hproj_meas measurable_id
  have hI_eq : mutualInfo ρ = ENNReal.ofReal (Real.log 2) := le_antisymm hI_le hI_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hI_pos : 0 < mutualInfo ρ := by
    rw [hI_eq]
    exact ENNReal.ofReal_pos.mpr hlog2_pos
  have hI_ne_top : mutualInfo ρ ≠ ⊤ := by
    rw [hI_eq]
    exact ENNReal.ofReal_ne_top
  -- Exact rate-distortion values: `D_T(0) = 1/2` and `D_T(R) = 0` for all `R ≥ log 2`.
  have hRD_zero : topologyRateDistortion μZY ℓ yHat_T 0 = 1 / 2 := by
    have hconst : ∀ κ ∈ feasibleGateKernels μZY.fst 0,
        expectedGatedLoss μZY ℓ yHat_T κ = 1 / 2 := by
      intro κ hκ
      rcases hκ with ⟨-, hM, hMI⟩
      have hMI0 : channelMutualInfo uniformBoolMeasure κ = 0 := by
        rw [fst_diagonalBoolMeasure] at hMI
        exact le_antisymm (by simpa using hMI) bot_le
      have hae : ∀ᵐ z ∂uniformBoolMeasure, κ z = κ ∘ₘ uniformBoolMeasure :=
        channelMutualInfo_eq_zero_iff_ae_eq.mp hMI0
      have htrue_eq : κ true = κ ∘ₘ uniformBoolMeasure := by
        by_contra hne
        have hnull : uniformBoolMeasure {true} = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) hae
          simp only [Set.mem_singleton_iff] at hz
          subst hz
          exact hne
        rw [uniformBoolMeasure_singleton] at hnull
        exact ENNReal.inv_ne_zero.mpr (by norm_num) hnull
      have hfalse_eq : κ false = κ ∘ₘ uniformBoolMeasure := by
        by_contra hne
        have hnull : uniformBoolMeasure {false} = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) hae
          simp only [Set.mem_singleton_iff] at hz
          subst hz
          exact hne
        rw [uniformBoolMeasure_singleton] at hnull
        exact ENNReal.inv_ne_zero.mpr (by norm_num) hnull
      rw [expectedGatedLoss_def, integral_diagonalBoolMeasure, hfalse_eq, htrue_eq]
      exact binaryLoss_integral_prob (κ ∘ₘ uniformBoolMeasure)
    apply le_antisymm
    · rw [← hconst (Kernel.const Bool uniformBoolMeasure)
        (const_mem_feasibleGateKernels μZY.fst uniformBoolMeasure le_rfl)]
      exact topologyRateDistortion_le_of_mem μZY hℓ₀ yHat_T
        (const_mem_feasibleGateKernels μZY.fst uniformBoolMeasure le_rfl)
    · refine le_csInf ((feasibleGateKernels_nonempty μZY.fst uniformBoolMeasure le_rfl).image _) ?_
      rintro _ ⟨κ, hκ, rfl⟩
      rw [hconst κ hκ]
  have hRD_ge_log2 : ∀ R : ℝ, Real.log 2 ≤ R → topologyRateDistortion μZY ℓ yHat_T R = 0 := by
    intro R hR
    apply le_antisymm _ (topologyRateDistortion_nonneg μZY hℓ₀ yHat_T R)
    have hid_mem : (Kernel.id : Kernel Bool Bool) ∈ feasibleGateKernels μZY.fst R := by
      refine ⟨hlog2_pos.le.trans hR, inferInstance, ?_⟩
      rw [fst_diagonalBoolMeasure, channelMutualInfo_uniformBoolMeasure_id]
      exact ENNReal.ofReal_le_ofReal hR
    calc topologyRateDistortion μZY ℓ yHat_T R
        ≤ expectedGatedLoss μZY ℓ yHat_T (Kernel.id : Kernel Bool Bool) :=
          topologyRateDistortion_le_of_mem μZY hℓ₀ yHat_T hid_mem
      _ = 0 := by
          rw [expectedGatedLoss_def, integral_diagonalBoolMeasure]
          simp [yHat_T, ℓ, Kernel.id_apply]
  have hlog2_le : Real.log 2 ≤ (3 / 4 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hRD_Rg : topologyRateDistortion μZY ℓ yHat_T (3 / 4) = 0 := hRD_ge_log2 (3 / 4) hlog2_le
  have hlip : ∀ R₁ ∈ Set.Icc ((1 : ℝ) - 1 / 4) 1, ∀ R₂ ∈ Set.Icc ((1 : ℝ) - 1 / 4) 1,
      |topologyRateDistortion μZY ℓ yHat_T R₁ - topologyRateDistortion μZY ℓ yHat_T R₂| ≤
        (1 : ℝ) * |R₁ - R₂| := by
    intro R₁ hR₁ R₂ hR₂
    rw [hRD_ge_log2 R₁ (by linarith [hR₁.1]), hRD_ge_log2 R₂ (by linarith [hR₂.1]),
      sub_self, abs_zero, one_mul]
    exact abs_nonneg _
  -- Compute exact expected population risk `1/2` and expected empirical risk `1/4`.
  have hgated_eq : ∀ w p, gatedLoss gateKernel ℓ yHat_w w p = ℓ w p.2 := by
    intro w p
    rw [gatedLoss_def, Kernel.deterministic_apply, integral_dirac]
  have hpop_w : ∀ w : Bool, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) w = 1 / 2 := by
    intro w
    rw [populationRisk_def]
    simp_rw [hgated_eq]
    rw [integral_diagonalBoolMeasure]
    cases w <;> norm_num [ℓ]
  have hpop_int : ∫ p, populationRisk μZY (gatedLoss gateKernel ℓ yHat_w) p.2 ∂ρ = 1 / 2 := by
    simp_rw [hpop_w]
    simp
  have hemp_int : ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ = 1 / 4 := by
    rw [hρ_map, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    have hsplit : ∀ s : Fin 2 → Bool × Bool,
        empiricalRisk (gatedLoss gateKernel ℓ yHat_w) s (alg s) =
          (1 / 2 : ℝ) * (ℓ (s 0).1 (s 0).2 + ℓ (s 0).1 (s 1).2) := by
      intro s
      rw [empiricalRisk_def, Fin.sum_univ_two, hgated_eq, hgated_eq]
      norm_num [alg]
    simp_rw [hsplit]
    rw [integral_const_mul,
      integral_add (Integrable.of_finite) (Integrable.of_finite)]
    have hterm0 : ∫ s : Fin 2 → Bool × Bool, ℓ (s 0).1 (s 0).2 ∂μS = 0 := by
      have heval : μS.map (fun s : Fin 2 → Bool × Bool ↦ s 0) = μZY :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μZY) 0).map_eq
      have hmap0 := integral_map (μ := μS)
        (φ := fun s : Fin 2 → Bool × Bool ↦ s 0) (measurable_of_finite _).aemeasurable
        (f := fun p : Bool × Bool ↦ ℓ p.1 p.2) (measurable_of_finite _).aestronglyMeasurable
      rw [heval] at hmap0
      rw [← hmap0, integral_diagonalBoolMeasure]
      norm_num [ℓ]
    have hterm1 : ∫ s : Fin 2 → Bool × Bool, ℓ (s 0).1 (s 1).2 ∂μS = 1 / 2 := by
      let e2 : (Fin 2 → Bool × Bool) ≃ᵐ (Bool × Bool) × (Bool × Bool) :=
        MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Bool × Bool)
      have hmp : MeasurePreserving e2 μS (μZY.prod μZY) :=
        MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μZY)
      have hmap1 := integral_map (μ := μS) e2.measurable.aemeasurable
        (f := fun q : (Bool × Bool) × (Bool × Bool) ↦ ℓ q.1.1 q.2.2)
        (measurable_of_finite _).aestronglyMeasurable
      rw [hmp.map_eq] at hmap1
      have hcomp1 : ∀ s : Fin 2 → Bool × Bool, ℓ (e2 s).1.1 (e2 s).2.2 = ℓ (s 0).1 (s 1).2 :=
        fun _ ↦ rfl
      simp_rw [hcomp1] at hmap1
      rw [← hmap1, MeasureTheory.integral_prod _ (Integrable.of_finite)]
      have hinner : ∀ p₁ : Bool × Bool, ∫ p₂ : Bool × Bool, ℓ p₁.1 p₂.2 ∂μZY = 1 / 2 := by
        intro p₁
        rw [integral_diagonalBoolMeasure]
        cases p₁.1 <;> norm_num [ℓ]
      simp_rw [hinner]
      simp
    rw [hterm0, hterm1]
    norm_num
  have hemp_le : ∫ p, empiricalRisk (gatedLoss gateKernel ℓ yHat_w) p.1 p.2 ∂ρ ≤
      topologyRateDistortion μZY ℓ yHat_T (3 / 4) + 1 / 4 := by
    rw [hemp_int, hRD_Rg]
    norm_num
  have hsat_bound := near_saturation_population_risk_bound (by decide : 0 < 2) μZY hℓ₀ hℓ₁
    yHat_T yHat_w gateKernel hℓw_meas ρ hρ_fst hI_ne_top
    (R_g := 3 / 4) (C_g := 1) (η := 1 / 4) (L_T := 1) (δ_m := 1 / 4)
    zero_le_one (by norm_num) (by norm_num) hlip hemp_le
  exact ⟨μZY, inferInstance, ℓ, yHat_T, yHat_w, gateKernel, inferInstance, ρ, inferInstance,
    3 / 4, 1, 1 / 4, 1, 1 / 4,
    hℓ₀, hℓ₁, hℓ_ne, hℓw_meas, hρ_fst, hI_pos, hI_ne_top,
    by norm_num, by norm_num, by norm_num, by norm_num, zero_le_one, by norm_num,
    hRD_zero, hRD_Rg, hlip, hemp_int, hpop_int, hemp_le, hsat_bound⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_23424
