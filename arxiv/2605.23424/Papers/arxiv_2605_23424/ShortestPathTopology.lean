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

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Network.MultiCommodity
public import PaperLib.Optimization.Combinatorial.Dijkstra
public import Papers.arxiv_2605_23424.SystemModel

/-!
# Dijkstra-Pruned Shortest-Path Topology, Routing Optimality, and Bandwidth Gain

This module formalizes Section II-A and Section III-A of `arXiv:2605.23424v1`:

1. **Capacity-latency-reliability additive edge cost (Equation (4))**:
   $\omega_e = \alpha \frac{s d_e}{C_e + \varepsilon} + \beta \tau_e + \gamma (1 - \rho_e)$
   (`edgeCost`), nonnegativity under standing network bounds (`edgeCost_nonneg`), and monotonicity
   with respect to link capacity, latency, and reliability.
2. **Path-additive routing cost, reverse-Dijkstra shortest-path duality, and Proposition 1
   (`\label{prop-spt-rout}`, Equations (6)–(7))**:
   additive walk cost `pathEdgeCost`, shortest-path distance $d_\omega(u, v)$
   (`shortestPathDistance`), reverse-graph cost preservation under walk reversal
   (`pathEdgeCost_reverseDigraphWalk`), reverse-graph shortest-path distance duality
   (`shortestPathDistance_reverse_eq`), exact agreement with reverse-Dijkstra from $r$
   (`reverseDijkstraDist`, `reverseDijkstraDist_eq_shortestPathDistance`), path-additive routing
   objective $J(\{P_j\}) = \sum_{j \in \mathcal{J}} \sum_{e \in P_j} \omega_e$ (`routingPathCost`),
   walk subdigraph `walkSubdigraph` and path-union topology
   $\mathcal{T}_D = \bigcup_{j \in \mathcal{J}} P_j^D$ (`routingUnionDigraph`), and Proposition 1
   proving that reverse-Dijkstra shortest paths form a genuine rooted shortest-path tree
   (`(routingUnionDigraph G J r P_D).reverse.IsOutForest`) achieving the minimum path-additive cost
   $\sum_{j \in \mathcal{J}} d_\omega(j, r) \le \sum_{j \in \mathcal{J}} \sum_{e \in P_j} \omega_e$
   over all feasible single-path routings while preserving a directed information path in
   $\mathcal{T}_D$ from every data node $j \in \mathcal{J}$ to the fusion node $r$
   (`spt_routing_optimality`, `exists_spt_routing_optimal`).
3. **Path-additive vs. Steiner-tree subgraph cost comparison (Section II-A, line 106)**:
   unique-edge subgraph cost `steinerSubgraphCost`, the shared-edge subadditivity bound
   $\sum_{e \in \mathcal{T}_D} \omega_e \le \sum_{j \in \mathcal{J}} d_\omega(j, r)$, and an
   explicit counterexample proving that SPT routing need not minimize the directed Steiner-tree
   objective (`exists_spt_not_steiner_optimal`).
4. **Equal-width and heterogeneous bandwidth ratios, training-exchange gain, and SPT unique
   next-hop scheduling (Equation (5) `\label{eq:reduction}`, Equation (13) `\label{eq:gain}`,
   Section III-A)**:
   $\mathsf{B}_{\mathcal{T}_D} / \mathsf{B}_{\mathrm{full}} =
   |\mathcal{T}_D| / |\mathcal{E}_{\mathrm{tr}}|$ (`bandwidth_ratio_const_width`),
   training-exchange gain
   $G_B = 1 - \mathsf{B}_{\mathcal{T}_D} / \mathsf{B}_{\mathrm{full}} =
   1 - |\mathcal{T}_D| / |\mathcal{E}_{\mathrm{tr}}|$ (`trainingExchangeGain`,
   `trainingExchangeGain_const_width`, `trainingExchangeGain_eq_one_sub_sum_div`), and unique
   next-hop forwarding (`existsUnique_nextHop_of_reverse_isOutForest`,
   `subsingleton_arrowWalk_of_reverse_isOutForest`).

## Main declarations

- `Papers.arxiv_2605_23424.edgeCost`, `Papers.arxiv_2605_23424.edgeCost_nonneg`
- `Papers.arxiv_2605_23424.digraphCostAssignment`, `Papers.arxiv_2605_23424.pathEdgeCost`,
  `Papers.arxiv_2605_23424.shortestPathDistance`,
  `Papers.arxiv_2605_23424.shortestPathDistance_reverse_eq`,
  `Papers.arxiv_2605_23424.reverseDijkstraDist`,
  `Papers.arxiv_2605_23424.reverseDijkstraDist_eq_shortestPathDistance`,
  `Papers.arxiv_2605_23424.routingPathCost`,
  `Papers.arxiv_2605_23424.walkSubdigraph`, `Papers.arxiv_2605_23424.routingUnionDigraph`
- `Papers.arxiv_2605_23424.spt_routing_optimality`,
  `Papers.arxiv_2605_23424.exists_spt_routing_optimal`,
  `Papers.arxiv_2605_23424.steinerSubgraphCost`,
  `Papers.arxiv_2605_23424.steinerSubgraphCost_routingUnion_le`,
  `Papers.arxiv_2605_23424.exists_spt_not_steiner_optimal`
- `Papers.arxiv_2605_23424.bandwidth_ratio_const_width`,
  `Papers.arxiv_2605_23424.trainingExchangeGain`,
  `Papers.arxiv_2605_23424.trainingExchangeGain_const_width`,
  `Papers.arxiv_2605_23424.trainingExchangeGain_eq_one_sub_sum_div`,
  `Papers.arxiv_2605_23424.existsUnique_nextHop_of_reverse_isOutForest`,
  `Papers.arxiv_2605_23424.subsingleton_arrowWalk_of_reverse_isOutForest`

## Source correspondence

- `main_sub.tex`:
  - Equation (4) (`\label{eq:edgecost}`, line 71): `edgeCost`, `edgeCost_def`, `edgeCost_nonneg`.
  - Equation (5) (`\label{eq:reduction}`, line 76): `bandwidth_ratio_const_width`.
  - Proposition 1 (`\label{prop-spt-rout}`, Equations (6)–(7), lines 89–106): `reverseDijkstraDist`,
    `reverseDijkstraDist_eq_shortestPathDistance`, `routingPathCost`,
    `routingUnionDigraph`, `spt_routing_optimality`, `exists_spt_routing_optimal`,
    `steinerSubgraphCost_routingUnion_le`, `exists_spt_not_steiner_optimal`.
  - Equation (13) (`\label{eq:gain}`, line 164) & Section III-A (lines 160–170):
    `trainingExchangeGain`, `trainingExchangeGain_const_width`,
    `trainingExchangeGain_eq_one_sub_sum_div`,
    `existsUnique_nextHop_of_reverse_isOutForest`,
    `subsingleton_arrowWalk_of_reverse_isOutForest`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23424

open Finset Function Relation Set
open scoped BigOperators

/-! ### 1. Capacity-Latency-Reliability Additive Edge Cost (Equation (4)) -/

section EdgeCost

variable {V : Type*}

/-- **Equation (4)**: Additive directed edge cost
$\omega_e = \alpha \frac{s d_e}{C_e + \varepsilon} + \beta \tau_e + \gamma (1 - \rho_e)$,
combining link capacity $C_e$ (regularized by $\varepsilon > 0$), message bits $s d_e$, link
latency $\tau_e$, and link reliability $\rho_e \in [0, 1]$ with weights
$\alpha, \beta, \gamma \ge 0$. -/
noncomputable def edgeCost (α β γ s ε : ℝ) (C d τ ρ : V × V → ℝ) (e : V × V) : ℝ :=
  α * (s * d e / (C e + ε)) + β * τ e + γ * (1 - ρ e)

/-- Definitional unfolding of `edgeCost`. -/
theorem edgeCost_def (α β γ s ε : ℝ) (C d τ ρ : V × V → ℝ) (e : V × V) :
    edgeCost α β γ s ε C d τ ρ e =
      α * (s * d e / (C e + ε)) + β * τ e + γ * (1 - ρ e) := rfl

/-- Under standing physical network conditions ($\alpha, \beta, \gamma, s, d_e, \tau_e \ge 0$,
$C_e + \varepsilon > 0$, and $\rho_e \le 1$), the additive edge cost $\omega_e$ in Equation (4) is
nonnegative, discharging the nonnegativity hypothesis of Proposition 1. -/
theorem edgeCost_nonneg {α β γ s ε : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    {C d τ ρ : V × V → ℝ} {e : V × V} (hC : 0 < C e + ε) (hd : 0 ≤ d e) (hτ : 0 ≤ τ e)
    (hρ : ρ e ≤ 1) :
    0 ≤ edgeCost α β γ s ε C d τ ρ e := by
  rw [edgeCost_def]
  have h1 : 0 ≤ α * (s * d e / (C e + ε)) :=
    mul_nonneg hα (div_nonneg (mul_nonneg hs hd) hC.le)
  have h2 : 0 ≤ β * τ e := mul_nonneg hβ hτ
  have h3 : 0 ≤ γ * (1 - ρ e) := mul_nonneg hγ (sub_nonneg.mpr hρ)
  linarith

/-- Higher link reliability $\rho_e$ monotonically reduces the edge cost $\omega_e$ when
$\gamma \ge 0$. -/
theorem edgeCost_le_of_reliability_le {α β γ s ε : ℝ} (hγ : 0 ≤ γ)
    (C d τ : V × V → ℝ) {ρ₁ ρ₂ : V × V → ℝ} {e : V × V} (hρ : ρ₁ e ≤ ρ₂ e) :
    edgeCost α β γ s ε C d τ ρ₂ e ≤ edgeCost α β γ s ε C d τ ρ₁ e := by
  rw [edgeCost_def, edgeCost_def]
  have : γ * (1 - ρ₂ e) ≤ γ * (1 - ρ₁ e) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ
  linarith

/-- Higher link capacity $C_e$ monotonically reduces the edge cost $\omega_e$ when
$\alpha, s, d_e \ge 0$ and $0 < C_1(e) + \varepsilon \le C_2(e) + \varepsilon$. -/
theorem edgeCost_le_of_capacity_le {α β γ s ε : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    {C₁ C₂ : V × V → ℝ} (d τ ρ : V × V → ℝ) {e : V × V}
    (hd : 0 ≤ d e) (hC₁ : 0 < C₁ e + ε) (hC : C₁ e ≤ C₂ e) :
    edgeCost α β γ s ε C₂ d τ ρ e ≤ edgeCost α β γ s ε C₁ d τ ρ e := by
  rw [edgeCost_def, edgeCost_def]
  have hdiv : s * d e / (C₂ e + ε) ≤ s * d e / (C₁ e + ε) :=
    div_le_div_of_nonneg_left (mul_nonneg hs hd) hC₁ (by linarith)
  have hmul : α * (s * d e / (C₂ e + ε)) ≤ α * (s * d e / (C₁ e + ε)) :=
    mul_le_mul_of_nonneg_left hdiv hα
  linarith

end EdgeCost

/-! ### 2. Path-Additive Routing Cost, Reverse-Dijkstra Duality, and Proposition 1 -/

section ShortestPathRouting

variable {V : Type*}

/-- Package an edge-weight function $\omega : V \times V \to \mathbb{R}$ as a `TauCeti.Assignment`
on the adjacency arrows `G.AdjHom` of a digraph `G`. -/
def digraphCostAssignment (G : Digraph V) (ω : V × V → ℝ) : TauCeti.Assignment G.AdjHom ℝ :=
  fun u v _ ↦ ω (u, v)

/-- Pointwise evaluation of `digraphCostAssignment`. -/
@[simp, grind =]
theorem digraphCostAssignment_apply (G : Digraph V) (ω : V × V → ℝ) {u v : V}
    (e : G.AdjHom u v) :
    digraphCostAssignment G ω e = ω (u, v) := rfl

/-- Nonnegativity of `digraphCostAssignment G ω` when $\omega_e \ge 0$ on all edges of `G`. -/
theorem digraphCostAssignment_nonneg {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) :
    0 ≤ digraphCostAssignment G ω :=
  fun u v e ↦ hω u v e.down

/-- The additive cost $\sum_{e \in P} \omega_e$ of a directed walk
`p : TauCeti.ArrowWalk G.AdjHom u v` in `G`. -/
def pathEdgeCost (G : Digraph V) (ω : V × V → ℝ) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) : ℝ :=
  TauCeti.walkCost (digraphCostAssignment G ω) p

/-- Definitional unfolding of `pathEdgeCost`. -/
theorem pathEdgeCost_def (G : Digraph V) (ω : V × V → ℝ) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    pathEdgeCost G ω p = TauCeti.walkCost (digraphCostAssignment G ω) p := rfl

/-- The empty walk at `u` has zero additive edge cost. -/
@[simp, grind =]
theorem pathEdgeCost_nil (G : Digraph V) (ω : V × V → ℝ) (u : V) :
    pathEdgeCost G ω (TauCeti.ArrowWalk.nil u) = 0 := rfl

/-- Extending a directed walk `p` by an edge `e : G.AdjHom w v` adds $\omega_{(w, v)}$ to
`pathEdgeCost`. -/
@[simp, grind =]
theorem pathEdgeCost_cons (G : Digraph V) (ω : V × V → ℝ) {u w v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u w) (e : G.AdjHom w v) :
    pathEdgeCost G ω (p.cons e) = pathEdgeCost G ω p + ω (w, v) := rfl

/-- Concatenating two directed walks adds their additive edge costs. -/
@[simp, grind =]
theorem pathEdgeCost_comp (G : Digraph V) (ω : V × V → ℝ) {u w v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u w) (q : TauCeti.ArrowWalk G.AdjHom w v) :
    pathEdgeCost G ω (p.comp q) = pathEdgeCost G ω p + pathEdgeCost G ω q :=
  TauCeti.walkCost_comp (digraphCostAssignment G ω) p q

/-- Reversing a directed walk `p : TauCeti.ArrowWalk G.AdjHom u v` yields a directed walk from `v`
to `u` in `G.reverse`. -/
def reverseDigraphWalk (G : Digraph V) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → TauCeti.ArrowWalk G.reverse.AdjHom v u
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil u
  | _, @Quiver.Path.cons _ .(_) _ _ y p e =>
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.nil y : TauCeti.ArrowWalk G.reverse.AdjHom y y) ⟨e.down⟩).comp
        (reverseDigraphWalk G p)

/-- Reversing the empty walk at `u` gives the empty walk at `u` in `G.reverse`. -/
@[simp, grind =]
theorem reverseDigraphWalk_nil (G : Digraph V) (u : V) :
    reverseDigraphWalk G (TauCeti.ArrowWalk.nil u) = TauCeti.ArrowWalk.nil u := rfl

/-- Step equation for `reverseDigraphWalk` on `p.cons e`. -/
@[simp, grind =]
theorem reverseDigraphWalk_cons (G : Digraph V) {u x y : V}
    (p : TauCeti.ArrowWalk G.AdjHom u x) (e : G.AdjHom x y) :
    reverseDigraphWalk G (p.cons e) =
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.nil y : TauCeti.ArrowWalk G.reverse.AdjHom y y) ⟨e.down⟩).comp
        (reverseDigraphWalk G p) := rfl

/-- `reverseDigraphWalk` distributes contravariantly over walk concatenation. -/
@[simp, grind =]
theorem reverseDigraphWalk_comp (G : Digraph V) {u w v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u w) (q : TauCeti.ArrowWalk G.AdjHom w v) :
    reverseDigraphWalk G (p.comp q) =
      (reverseDigraphWalk G q).comp (reverseDigraphWalk G p) := by
  induction q with
  | nil =>
    change reverseDigraphWalk G p =
      (TauCeti.ArrowWalk.nil w).comp (reverseDigraphWalk G p)
    exact (@Quiver.Path.nil_comp V ⟨G.reverse.AdjHom⟩ _ _ (reverseDigraphWalk G p)).symm
  | @cons x y q e ih =>
    change reverseDigraphWalk G (TauCeti.ArrowWalk.cons (p.comp q) e) =
      (reverseDigraphWalk G (TauCeti.ArrowWalk.cons q e)).comp (reverseDigraphWalk G p)
    rw [reverseDigraphWalk_cons, ih, reverseDigraphWalk_cons]
    exact (@Quiver.Path.comp_assoc V ⟨G.reverse.AdjHom⟩ _ _ _ _ _ _ _).symm

/-- Reversing a directed walk twice recovers the original walk. -/
@[simp, grind =]
theorem reverseDigraphWalk_reverseDigraphWalk (G : Digraph V) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    reverseDigraphWalk G.reverse (reverseDigraphWalk G p) = p := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    change reverseDigraphWalk G.reverse (reverseDigraphWalk G (TauCeti.ArrowWalk.cons q e)) =
      TauCeti.ArrowWalk.cons q e
    rw [reverseDigraphWalk_cons, reverseDigraphWalk_comp, ih,
      reverseDigraphWalk_cons, reverseDigraphWalk_nil]
    rfl

/-- Reversing a walk from `j` to `r` in `G` preserves its exact additive edge cost under the
transposed edge weights `ω ∘ Prod.swap` on `G.reverse` (Section II-A, line 74: reverse-Dijkstra
from `r`). -/
theorem pathEdgeCost_reverseDigraphWalk (G : Digraph V) (ω : V × V → ℝ) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    pathEdgeCost G.reverse (fun e ↦ ω e.swap) (reverseDigraphWalk G p) =
      pathEdgeCost G ω p := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    change pathEdgeCost G.reverse (fun e ↦ ω e.swap)
      (reverseDigraphWalk G (TauCeti.ArrowWalk.cons q e)) =
      pathEdgeCost G ω (TauCeti.ArrowWalk.cons q e)
    rw [reverseDigraphWalk_cons, pathEdgeCost_comp, ih, pathEdgeCost_cons,
      pathEdgeCost_cons, pathEdgeCost_nil, zero_add]
    exact add_comm _ _

/-- The digraph containing a single directed arc `(a, b)`. -/
def singleArcDigraph (a b : V) : Digraph V where
  Adj x y := x = a ∧ y = b

/-- Adjacency in `singleArcDigraph a b`. -/
@[simp, grind =]
theorem singleArcDigraph_adj (a b x y : V) :
    (singleArcDigraph a b).Adj x y ↔ x = a ∧ y = b := Iff.rfl

/-- The subdigraph of `G` formed by the directed edges traversed by a walk
`p : TauCeti.ArrowWalk G.AdjHom u v`. -/
def walkSubdigraph {G : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.AdjHom u v → Digraph V
  | _, @Quiver.Path.nil _ .(_) _ => ⊥
  | _, @Quiver.Path.cons _ .(_) _ x y p _ => walkSubdigraph p ⊔ singleArcDigraph x y

/-- The empty walk traces the empty subdigraph `⊥`. -/
@[simp, grind =]
theorem walkSubdigraph_nil {G : Digraph V} (u : V) :
    walkSubdigraph (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk G.AdjHom u u) = ⊥ := rfl

/-- Step equation for `walkSubdigraph` on `p.cons e`. -/
@[simp, grind =]
theorem walkSubdigraph_cons {G : Digraph V} {u x y : V}
    (p : TauCeti.ArrowWalk G.AdjHom u x) (e : G.AdjHom x y) :
    walkSubdigraph (p.cons e) = walkSubdigraph p ⊔ singleArcDigraph x y := rfl

/-- The subdigraph traced by any directed walk in `G` is a subdigraph of `G`. -/
theorem walkSubdigraph_le {G : Digraph V} {u v : V} (p : TauCeti.ArrowWalk G.AdjHom u v) :
    walkSubdigraph p ≤ G := by
  induction p with
  | nil => exact bot_le
  | @cons x y q e ih =>
    change walkSubdigraph (TauCeti.ArrowWalk.cons q e) ≤ G
    rw [walkSubdigraph_cons]
    refine sup_le ih ?_
    rintro a b ⟨rfl, rfl⟩
    exact e.down

/-- Every directed walk `p` from `u` to `v` in `G` witnesses directed reachability from `u` to `v`
inside its own subdigraph `walkSubdigraph p`. -/
theorem reflTransGen_walkSubdigraph {G : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    ReflTransGen (walkSubdigraph p).Adj u v := by
  induction p with
  | nil => exact .refl
  | @cons x y q e ih =>
    change ReflTransGen (walkSubdigraph (TauCeti.ArrowWalk.cons q e)).Adj u y
    rw [walkSubdigraph_cons]
    exact (Relation.ReflTransGen.mono (fun a b h ↦ Or.inl h) u x ih).tail (Or.inr ⟨rfl, rfl⟩)

/-- **Path-additive routing objective (Proposition 1, lines 92–94)**:
$J(\{P_j\}) = \sum_{j \in \mathcal{J}} \sum_{e \in P_j} \omega_e$ for a single-path routing family
`P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r` from data nodes $j \in \mathcal{J}$ to the fusion
node `r`. -/
noncomputable def routingPathCost (G : Digraph V) (ω : V × V → ℝ) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) : ℝ :=
  ∑ j ∈ J.attach, pathEdgeCost G ω (P j.1 j.2)

/-- Definitional unfolding of `routingPathCost`. -/
theorem routingPathCost_def (G : Digraph V) (ω : V × V → ℝ) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) :
    routingPathCost G ω J r P = ∑ j ∈ J.attach, pathEdgeCost G ω (P j.1 j.2) := rfl

/-- **Path-union topology $\mathcal{T}_D = \bigcup_{j \in \mathcal{J}} P_j$ (Section II-A, line 74
and Proposition 1)**: the training subdigraph formed by the union of the selected directed paths
from each data node $j \in \mathcal{J}$ to the fusion node `r`. -/
def routingUnionDigraph (G : Digraph V) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) : Digraph V where
  Adj a b := ∃ j, ∃ hj : j ∈ J, (walkSubdigraph (P j hj)).Adj a b

/-- Adjacency characterization for `routingUnionDigraph`. -/
@[simp, grind =]
theorem routingUnionDigraph_adj (G : Digraph V) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) (a b : V) :
    (routingUnionDigraph G J r P).Adj a b ↔
      ∃ j, ∃ hj : j ∈ J, (walkSubdigraph (P j hj)).Adj a b := Iff.rfl

/-- Each selected path `P j hj` is contained in `routingUnionDigraph G J r P`. -/
theorem walkSubdigraph_le_routingUnionDigraph (G : Digraph V) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) {j : V} (hj : j ∈ J) :
    walkSubdigraph (P j hj) ≤ routingUnionDigraph G J r P :=
  fun _ _ h ↦ ⟨j, hj, h⟩

/-- The union of any family of paths in `G` is a subdigraph of `G`. -/
theorem routingUnionDigraph_le (G : Digraph V) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) :
    routingUnionDigraph G J r P ≤ G := by
  rintro a b ⟨j, hj, h⟩
  exact walkSubdigraph_le (P j hj) h

/-- When `G` is acyclic, any path-union topology `routingUnionDigraph G J r P` is acyclic. -/
theorem isAcyclic_routingUnionDigraph {G : Digraph V} (hG : G.IsAcyclic) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) :
    (routingUnionDigraph G J r P).IsAcyclic :=
  hG.anti (routingUnionDigraph_le G J r P)

/-- **Information-path preservation in $\mathcal{T}_D = \bigcup_{j \in \mathcal{J}} P_j$
(Proposition 1, line 100)**: the union subgraph `routingUnionDigraph G J r P` preserves a directed
information path from every data node $j \in \mathcal{J}$ to the fusion node `r`. -/
theorem reachable_in_routingUnionDigraph (G : Digraph V) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) {j : V} (hj : j ∈ J) :
    ReflTransGen (routingUnionDigraph G J r P).Adj j r :=
  Relation.ReflTransGen.mono
    (fun _ _ h ↦ walkSubdigraph_le_routingUnionDigraph G J r P hj h) j r
    (reflTransGen_walkSubdigraph (P j hj))

/-- **Arrow-walk existence in $\mathcal{T}_D = \bigcup_{j \in \mathcal{J}} P_j$**: every data node
$j \in \mathcal{J}$ has a nonempty directed walk to the fusion node `r` inside
`routingUnionDigraph G J r P`. -/
theorem nonempty_arrowWalk_routingUnionDigraph (G : Digraph V) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) {j : V} (hj : j ∈ J) :
    Nonempty (TauCeti.ArrowWalk (routingUnionDigraph G J r P).AdjHom j r) :=
  Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (reachable_in_routingUnionDigraph G J r P hj)

/-- The shortest-path distance $d_\omega(u, v)$ from `u` to `v` in a weighted digraph `(G, ω)`
(defined via `TauCeti.shortestPathCost`). -/
noncomputable def shortestPathDistance (G : Digraph V) (ω : V × V → ℝ) (u v : V) : ℝ :=
  TauCeti.shortestPathCost (digraphCostAssignment G ω) u v

/-- Definitional unfolding of `shortestPathDistance`. -/
theorem shortestPathDistance_def (G : Digraph V) (ω : V × V → ℝ) (u v : V) :
    shortestPathDistance G ω u v =
      TauCeti.shortestPathCost (digraphCostAssignment G ω) u v := rfl

section FiniteShortestPath

variable [Finite V]

/-- When $\omega_e \ge 0$ on `G`, the shortest-path distance $d_\omega(u, v)$ lower-bounds the
additive edge cost of every directed walk from `u` to `v` in `G`. -/
theorem shortestPathDistance_le_pathEdgeCost {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    shortestPathDistance G ω u v ≤ pathEdgeCost G ω p := by
  have hc : 0 ≤ digraphCostAssignment G ω := digraphCostAssignment_nonneg hω
  exact TauCeti.shortestPathCost_le_walkCost hc
    (fun _ _ e ↦ ⟨(TauCeti.ArrowWalk.nil _).cons e⟩)
    (fun _ _ e ↦ TauCeti.shortestPathCost_le_arrow hc e) p

/-- When $\omega_e \ge 0$ on `G` and `r` is reachable from `j`, there exists a simple directed
path $P_j^D$ from `j` to `r` in `G` whose additive cost equals $d_\omega(j, r)$. -/
theorem exists_shortest_simplePath {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) {j r : V}
    (hreach : Nonempty (TauCeti.ArrowWalk G.AdjHom j r)) :
    ∃ p : TauCeti.SimplePath G.AdjHom j r,
      pathEdgeCost G ω p.1 = shortestPathDistance G ω j r := by
  have hc : 0 ≤ digraphCostAssignment G ω := digraphCostAssignment_nonneg hω
  obtain ⟨p, hp⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion hc hreach
  refine ⟨p, WithTop.coe_inj.mp ?_⟩
  rw [pathEdgeCost_def, shortestPathDistance_def, hp,
    TauCeti.coe_shortestPathCost_of_nonempty hc hreach]

/-- **Reverse-graph shortest-path distance duality (Section II-A, line 74)**: running shortest paths
on `G.reverse` from `r` to `j` with transposed edge weights `ω ∘ Prod.swap` yields the exact
shortest-path distance $d_\omega(j, r)$ in `G`. -/
theorem shortestPathDistance_reverse_eq {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) {j r : V}
    (hreach : Nonempty (TauCeti.ArrowWalk G.AdjHom j r)) :
    shortestPathDistance G.reverse (fun e ↦ ω e.swap) r j =
      shortestPathDistance G ω j r := by
  have hω_rev : ∀ u v, G.reverse.Adj u v → 0 ≤ ω (u, v).swap := fun u v huv ↦ hω v u huv
  have hreach_rev : Nonempty (TauCeti.ArrowWalk G.reverse.AdjHom r j) :=
    ⟨reverseDigraphWalk G hreach.some⟩
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_shortest_simplePath hω hreach
    calc shortestPathDistance G.reverse (fun e ↦ ω e.swap) r j
        ≤ pathEdgeCost G.reverse (fun e ↦ ω e.swap) (reverseDigraphWalk G p.1) :=
          shortestPathDistance_le_pathEdgeCost hω_rev (reverseDigraphWalk G p.1)
      _ = pathEdgeCost G ω p.1 := pathEdgeCost_reverseDigraphWalk G ω p.1
      _ = shortestPathDistance G ω j r := hp
  · obtain ⟨q, hq⟩ := exists_shortest_simplePath (ω := fun e ↦ ω e.swap) hω_rev hreach_rev
    calc shortestPathDistance G ω j r
        ≤ pathEdgeCost G ω (reverseDigraphWalk G.reverse q.1) :=
          shortestPathDistance_le_pathEdgeCost hω (reverseDigraphWalk G.reverse q.1)
      _ = pathEdgeCost G.reverse (fun e ↦ ω e.swap) q.1 := by
          have hrev := pathEdgeCost_reverseDigraphWalk G ω (reverseDigraphWalk G.reverse q.1)
          have hinv : reverseDigraphWalk G (reverseDigraphWalk G.reverse q.1) = q.1 :=
            reverseDigraphWalk_reverseDigraphWalk G.reverse q.1
          rw [hinv] at hrev
          exact hrev.symm
      _ = shortestPathDistance G.reverse (fun e ↦ ω e.swap) r j := hq

omit [Finite V] in
/-- The distance computed by running Dijkstra's algorithm (`Quiver.dijkstraDist`) on the reverse
graph `G.reverse` from fusion node `r` with transposed edge weights `ω ∘ Prod.swap`
(Section II-A, line 74). -/
noncomputable def reverseDijkstraDist [Fintype V] (G : Digraph V) (ω : V × V → ℝ) (r j : V) :
    WithTop ℝ := by
  classical
  let _ : Quiver V := ⟨G.reverse.AdjHom⟩
  let _ : ∀ u v : V, Fintype (u ⟶ v) := fun u v ↦ Fintype.ofFinite (G.reverse.AdjHom u v)
  exact Quiver.dijkstraDist (fun {u v} (_ : u ⟶ v) ↦ ω (v, u)) r j

omit [Finite V] in
/-- **Reverse-Dijkstra exactness (Section II-A, line 74 & Proposition 1 proof)**: on any finite
digraph `G` with nonnegative edge costs $\omega_e \ge 0$, running Dijkstra's algorithm on
`G.reverse` from `r` computes the exact shortest-path distance $d_\omega(j, r)$ for every node
`j` that can reach `r`. -/
theorem reverseDijkstraDist_eq_shortestPathDistance [Fintype V] {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) {j r : V}
    (hreach : Nonempty (TauCeti.ArrowWalk G.AdjHom j r)) :
    reverseDijkstraDist G ω r j = (shortestPathDistance G ω j r : WithTop ℝ) := by
  classical
  have hω_rev : ∀ u v, G.reverse.Adj u v → 0 ≤ ω (u, v).swap := fun u v huv ↦ hω v u huv
  have hreach_rev : Nonempty (TauCeti.ArrowWalk G.reverse.AdjHom r j) :=
    ⟨reverseDigraphWalk G hreach.some⟩
  let _ : Quiver V := ⟨G.reverse.AdjHom⟩
  let _ : ∀ u v : V, Fintype (u ⟶ v) := fun u v ↦ Fintype.ofFinite (G.reverse.AdjHom u v)
  let c : ∀ {u v : V}, (u ⟶ v) → ℝ := fun {u v} _ ↦ ω (v, u)
  have hc_nonneg : ∀ ⦃a b : V⦄ (e : a ⟶ b), (0 : ℝ) ≤ c e := fun a b e ↦ hω b a e.down
  have hc_cons : Quiver.IsConservativeWeight c := Quiver.isConservativeWeight_of_nonneg hc_nonneg
  have hwt : ∀ {a b : V} (p : Quiver.Path a b),
      p.addWeight c = pathEdgeCost G.reverse (fun e ↦ ω e.swap) p := by
    intro a b p
    induction p with
    | nil =>
      change (Quiver.Path.nil : Quiver.Path a a).addWeight c =
        pathEdgeCost G.reverse (fun e ↦ ω e.swap) (TauCeti.ArrowWalk.nil a)
      rw [Quiver.Path.addWeight_nil, pathEdgeCost_nil]
    | @cons x y q e ih =>
      rw [Quiver.Path.addWeight_cons, ih]
      change pathEdgeCost G.reverse (fun e ↦ ω e.swap) q + ω (y, x) =
        pathEdgeCost G.reverse (fun e ↦ ω e.swap) (TauCeti.ArrowWalk.cons q e)
      rw [pathEdgeCost_cons]
      rfl
  have hdijk : reverseDijkstraDist G ω r j = Quiver.shortestPathDist c r j := by
    unfold reverseDijkstraDist
    exact Quiver.dijkstraDist_eq_shortestPathDist hc_nonneg r j
  rw [hdijk, ← shortestPathDistance_reverse_eq hω hreach]
  apply le_antisymm
  · obtain ⟨q, hq⟩ := exists_shortest_simplePath (ω := fun e ↦ ω e.swap) hω_rev hreach_rev
    calc Quiver.shortestPathDist c r j
        ≤ ((q.1.addWeight c : ℝ) : WithTop ℝ) := hc_cons.shortestPathDist_le_addWeight q.1
      _ = ((pathEdgeCost G.reverse (fun e ↦ ω e.swap) q.1 : ℝ) : WithTop ℝ) := by rw [hwt]
      _ = (shortestPathDistance G.reverse (fun e ↦ ω e.swap) r j : WithTop ℝ) := by rw [hq]
  · refine hc_cons.le_shortestPathDist_iff.mpr fun p ↦ ?_
    rw [hwt]
    exact WithTop.coe_le_coe.mpr (shortestPathDistance_le_pathEdgeCost hω_rev p)

omit [Finite V] in
/-- Split a directed walk between distinct vertices `u ≠ v` at its first outgoing edge. -/
private lemma arrowWalk_split_first {G : Digraph V} {u v : V} (huv : u ≠ v)
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    ∃ (w : V) (e : G.AdjHom u w) (q : TauCeti.ArrowWalk G.AdjHom w v),
      p = ((TauCeti.ArrowWalk.nil u).cons e).comp q := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  have hcons : ∀ {a b c : V} (s : Quiver.Path a b) (f : b ⟶ c),
      ∃ (w : V) (e₀ : a ⟶ w) (q : Quiver.Path w c),
        s.cons f = (Quiver.Path.nil.cons e₀).comp q := by
    intro a b c s
    induction s generalizing c with
    | nil =>
      intro f
      exact ⟨c, f, Quiver.Path.nil, rfl⟩
    | @cons b' c' s' f' ih =>
      intro f
      obtain ⟨w, e₀, q, hq⟩ := ih f'
      refine ⟨w, e₀, q.cons f, ?_⟩
      change (s'.cons f').cons f = ((Quiver.Path.nil.cons e₀).comp q).cons f
      rw [hq]
  cases p with
  | nil => exact (huv rfl).elim
  | @cons x _ s f => exact hcons s f

omit [Finite V] in
/-- Length of a concatenated walk in `G`. -/
private lemma arrowWalk_length_comp {G : Digraph V} {u w v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u w) (q : TauCeti.ArrowWalk G.AdjHom w v) :
    (p.comp q).length = p.length + q.length := by
  let _ : Quiver V := ⟨G.AdjHom⟩
  exact Quiver.Path.length_comp p q

/-- **Proposition 1 (`\label{prop-spt-rout}`, SPT routing optimality — universal optimality
form)**: Assume $\omega_e \ge 0$ for all $e \in \mathcal{E}$. For any shortest-path family
$\{P_j^D\}_{j \in \mathcal{J}}$ achieving $\sum_{e \in P_j^D} \omega_e = d_\omega(j, r)$ for each
$j \in \mathcal{J}$ and any feasible single-path routing $\{P_j\}_{j \in \mathcal{J}}$ from
$\mathcal{J}$ to `r`,
$$\sum_{j \in \mathcal{J}} \sum_{e \in P_j^D} \omega_e = \sum_{j \in \mathcal{J}} d_\omega(j, r)
  \le \sum_{j \in \mathcal{J}} \sum_{e \in P_j} \omega_e,$$
and $\mathcal{T}_D = \bigcup_{j \in \mathcal{J}} P_j^D$ preserves a directed information path from
every data node $j \in \mathcal{J}$ to the fusion node `r`. -/
theorem spt_routing_optimality {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) (J : Finset V) (r : V)
    (P_D : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r)
    (hP_D : ∀ j (hj : j ∈ J), pathEdgeCost G ω (P_D j hj) = shortestPathDistance G ω j r)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) :
    routingPathCost G ω J r P_D = ∑ j ∈ J, shortestPathDistance G ω j r ∧
      routingPathCost G ω J r P_D ≤ routingPathCost G ω J r P ∧
      ∀ j ∈ J, ReflTransGen (routingUnionDigraph G J r P_D).Adj j r := by
  have hEq : routingPathCost G ω J r P_D = ∑ j ∈ J, shortestPathDistance G ω j r := by
    rw [routingPathCost_def, ← Finset.sum_attach J (fun j ↦ shortestPathDistance G ω j r)]
    exact Finset.sum_congr rfl fun j _ ↦ hP_D j.1 j.2
  refine ⟨hEq, ?_, fun j hj ↦ reachable_in_routingUnionDigraph G J r P_D hj⟩
  rw [routingPathCost_def, routingPathCost_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hP_D j.1 j.2]
  exact shortestPathDistance_le_pathEdgeCost hω (P j.1 j.2)

/-- **Proposition 1 (`\label{prop-spt-rout}`, existence of a coherent shortest-path tree routing
family $\{P_j^D\}_{j \in \mathcal{J}}$)**: Assume $\omega_e \ge 0$ for all $e \in \mathcal{E}$ and
every data node $j \in \mathcal{J}$ can reach the fusion node `r` in `G`. Then there exists a
coherent family of simple directed shortest paths $\{P_j^D\}_{j \in \mathcal{J}}$ from each
$j \in \mathcal{J}$ to `r` such that:
1. each $P_j^D$ is a simple path achieving `pathEdgeCost G ω (P_D j hj) = d_ω(j, r)`,
2. `routingPathCost G ω J r P_D = ∑ j ∈ J, shortestPathDistance G ω j r`,
3. `routingPathCost G ω J r P_D ≤ routingPathCost G ω J r P` for every feasible single-path routing
   `P`,
4. the union topology $\mathcal{T}_D = \bigcup_{j \in \mathcal{J}} P_j^D \le G$ preserves a
   directed path from every data node $j \in \mathcal{J}$ to `r`, and
5. $\mathcal{T}_D^{\mathrm{rev}}$ is a rooted out-forest
   (`(routingUnionDigraph G J r P_D).reverse.IsOutForest`), so $\mathcal{T}_D$ is a genuine
   acyclic shortest-path in-tree with a unique next hop at every active non-fusion node
   (Section II-A line 74 & Section III-A line 169). -/
theorem exists_spt_routing_optimal {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) (J : Finset V) (r : V)
    (hreach : ∀ j ∈ J, Nonempty (TauCeti.ArrowWalk G.AdjHom j r)) :
    ∃ P_D : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r,
      (∀ j (hj : j ∈ J), (P_D j hj).IsPath) ∧
      (∀ j (hj : j ∈ J), pathEdgeCost G ω (P_D j hj) = shortestPathDistance G ω j r) ∧
      routingPathCost G ω J r P_D = ∑ j ∈ J, shortestPathDistance G ω j r ∧
      (∀ P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r,
        routingPathCost G ω J r P_D ≤ routingPathCost G ω J r P) ∧
      routingUnionDigraph G J r P_D ≤ G ∧
      (∀ j ∈ J, ReflTransGen (routingUnionDigraph G J r P_D).Adj j r) ∧
      (routingUnionDigraph G J r P_D).reverse.IsOutForest := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Minimum hop count among shortest walks from `v` to `r` (0 for unreachable `v`).
  have hex_len : ∀ v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom v r) →
      ∃ n : ℕ, ∃ p : TauCeti.ArrowWalk G.AdjHom v r,
        pathEdgeCost G ω p = shortestPathDistance G ω v r ∧ p.length = n := by
    intro v hv
    obtain ⟨p, hp⟩ := exists_shortest_simplePath hω hv
    exact ⟨p.1.length, p.1, hp, rfl⟩
  let minHop : V → ℕ := fun v ↦
    if hv : Nonempty (TauCeti.ArrowWalk G.AdjHom v r) then Nat.find (hex_len v hv) else 0
  have hminHop_eq : ∀ v (hv : Nonempty (TauCeti.ArrowWalk G.AdjHom v r)),
      minHop v = Nat.find (hex_len v hv) := fun v hv ↦ by simp [minHop, hv]
  have hminHop_spec : ∀ v (hv : Nonempty (TauCeti.ArrowWalk G.AdjHom v r)),
      ∃ p : TauCeti.ArrowWalk G.AdjHom v r,
        pathEdgeCost G ω p = shortestPathDistance G ω v r ∧ p.length = minHop v := by
    intro v hv
    rw [hminHop_eq v hv]
    exact Nat.find_spec (hex_len v hv)
  have hminHop_le : ∀ v (hv : Nonempty (TauCeti.ArrowWalk G.AdjHom v r))
      (p : TauCeti.ArrowWalk G.AdjHom v r),
      pathEdgeCost G ω p = shortestPathDistance G ω v r → minHop v ≤ p.length := by
    intro v hv p hp
    rw [hminHop_eq v hv]
    exact Nat.find_min' (hex_len v hv) ⟨p, hp, rfl⟩
  -- Coherent next-hop choice for every reachable vertex `v ≠ r`.
  have hnext_ex : ∀ v : V, Nonempty (TauCeti.ArrowWalk G.AdjHom v r) → v ≠ r →
      ∃ u : V, ∃ e : G.AdjHom v u,
        Nonempty (TauCeti.ArrowWalk G.AdjHom u r) ∧
        ω (v, u) + shortestPathDistance G ω u r = shortestPathDistance G ω v r ∧
        minHop u < minHop v := by
    intro v hv hvr
    obtain ⟨p, hp_cost, hp_len⟩ := hminHop_spec v hv
    obtain ⟨u, e, q, hpeq⟩ := arrowWalk_split_first hvr p
    have hq_reach : Nonempty (TauCeti.ArrowWalk G.AdjHom u r) := ⟨q⟩
    have hp_cost_eq : pathEdgeCost G ω p = ω (v, u) + pathEdgeCost G ω q := by
      rw [hpeq, pathEdgeCost_comp, pathEdgeCost_cons, pathEdgeCost_nil, zero_add]
    have htri : shortestPathDistance G ω v r ≤ ω (v, u) + shortestPathDistance G ω u r := by
      obtain ⟨q', hq'⟩ := exists_shortest_simplePath hω hq_reach
      calc shortestPathDistance G ω v r
          ≤ pathEdgeCost G ω (((TauCeti.ArrowWalk.nil v).cons e).comp q'.1) :=
            shortestPathDistance_le_pathEdgeCost hω _
        _ = ω (v, u) + pathEdgeCost G ω q'.1 := by
            rw [pathEdgeCost_comp, pathEdgeCost_cons, pathEdgeCost_nil, zero_add]
        _ = ω (v, u) + shortestPathDistance G ω u r := by rw [hq']
    have hq_ge : shortestPathDistance G ω u r ≤ pathEdgeCost G ω q :=
      shortestPathDistance_le_pathEdgeCost hω q
    have hq_cost : pathEdgeCost G ω q = shortestPathDistance G ω u r := by linarith
    have hedge_opt : ω (v, u) + shortestPathDistance G ω u r = shortestPathDistance G ω v r := by
      linarith
    have hlen_eq : p.length = 1 + q.length := by
      rw [hpeq, arrowWalk_length_comp]
      rfl
    have hmin_lt : minHop u < minHop v := by
      have hle : minHop u ≤ q.length := hminHop_le u hq_reach q hq_cost
      omega
    exact ⟨u, e, hq_reach, hedge_opt, hmin_lt⟩
  let nextHop : V → V := fun v ↦
    if h : Nonempty (TauCeti.ArrowWalk G.AdjHom v r) ∧ v ≠ r then
      (hnext_ex v h.1 h.2).choose
    else v
  have hnextHop_spec : ∀ v (hv : Nonempty (TauCeti.ArrowWalk G.AdjHom v r)) (hvr : v ≠ r),
      ∃ e : G.AdjHom v (nextHop v),
        Nonempty (TauCeti.ArrowWalk G.AdjHom (nextHop v) r) ∧
        ω (v, nextHop v) + shortestPathDistance G ω (nextHop v) r =
          shortestPathDistance G ω v r ∧
        minHop (nextHop v) < minHop v := by
    intro v hv hvr
    have hEq : nextHop v = (hnext_ex v hv hvr).choose := by
      simp [nextHop, hv, hvr]
    rw [hEq]
    exact (hnext_ex v hv hvr).choose_spec
  -- Functional shortest-path tree subdigraph induced by `nextHop`.
  let sptGraph : Digraph V :=
    { Adj := fun a b ↦
        Nonempty (TauCeti.ArrowWalk G.AdjHom a r) ∧ a ≠ r ∧ b = nextHop a ∧ G.Adj a b }
  have hspt_acyc : sptGraph.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hv
    have hlt : ∀ a b, TransGen sptGraph.Adj a b → minHop b < minHop a := by
      intro a b hab
      induction hab with
      | single h =>
        rcases h with ⟨ha, har, rfl, _⟩
        exact (hnextHop_spec _ ha har).choose_spec.2.2
      | tail _ h ih =>
        rcases h with ⟨hc, hcr, rfl, _⟩
        exact lt_trans (hnextHop_spec _ hc hcr).choose_spec.2.2 ih
    exact lt_irrefl (minHop v) (hlt v v hv)
  have hspt_outForest : sptGraph.reverse.IsOutForest := by
    rw [Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one]
    refine ⟨Digraph.isAcyclic_reverse_iff.mpr hspt_acyc, fun v ↦ ?_⟩
    rw [Digraph.inDegree_reverse, Digraph.outDegree_eq_card_filter]
    have hsub : Finset.univ.filter (fun w ↦ sptGraph.Adj v w) ⊆ {nextHop v} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
      exact hw.2.2.1
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Construct coherent SPT walk from any reachable `v` to `r` by strong induction on `minHop v`.
  have hbuild : ∀ n : ℕ, ∀ v : V, minHop v = n →
      Nonempty (TauCeti.ArrowWalk G.AdjHom v r) →
      ∃ p : TauCeti.ArrowWalk G.AdjHom v r,
        pathEdgeCost G ω p = shortestPathDistance G ω v r ∧
        walkSubdigraph p ≤ sptGraph := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hvn hv
      by_cases hvr : v = r
      · subst hvr
        refine ⟨TauCeti.ArrowWalk.nil v, ?_, bot_le⟩
        have hle : shortestPathDistance G ω v v ≤ 0 := by
          simpa using shortestPathDistance_le_pathEdgeCost hω (TauCeti.ArrowWalk.nil v)
        have hge : 0 ≤ shortestPathDistance G ω v v := by
          obtain ⟨q, hq⟩ := exists_shortest_simplePath hω hv
          rw [← hq]
          have hnonneg : ∀ {a b : V} (s : TauCeti.ArrowWalk G.AdjHom a b),
              0 ≤ pathEdgeCost G ω s := by
            intro a b s
            induction s with
            | nil => simp
            | @cons x y s' e' ihs =>
              rw [pathEdgeCost_cons]
              exact add_nonneg ihs (hω x y e'.down)
          exact hnonneg q.1
        rw [pathEdgeCost_nil]
        linarith
      · obtain ⟨e, hu_reach, hedge_opt, hlt⟩ := hnextHop_spec v hv hvr
        rw [hvn] at hlt
        obtain ⟨q, hq_cost, hq_sub⟩ := ih (minHop (nextHop v)) hlt (nextHop v) rfl hu_reach
        refine ⟨((TauCeti.ArrowWalk.nil v).cons e).comp q, ?_, ?_⟩
        · rw [pathEdgeCost_comp, pathEdgeCost_cons, pathEdgeCost_nil, zero_add, hq_cost, hedge_opt]
        · have hcomp_sub : ∀ {a b c : V} (s₁ : TauCeti.ArrowWalk G.AdjHom a b)
              (s₂ : TauCeti.ArrowWalk G.AdjHom b c),
              walkSubdigraph (s₁.comp s₂) ≤ walkSubdigraph s₁ ⊔ walkSubdigraph s₂ := by
            let _ : Quiver V := ⟨G.AdjHom⟩
            intro a b c s₁ s₂
            induction s₂ with
            | nil => exact le_sup_left
            | @cons x y s' f ihs =>
              change walkSubdigraph ((s₁.comp s').cons f) ≤
                walkSubdigraph s₁ ⊔ walkSubdigraph (s'.cons f)
              rw [walkSubdigraph_cons, walkSubdigraph_cons]
              exact sup_le (ihs.trans (sup_le_sup_left le_sup_left _))
                (le_sup_right.trans le_sup_right)
          refine (hcomp_sub _ q).trans (sup_le ?_ hq_sub)
          rw [walkSubdigraph_cons, walkSubdigraph_nil, bot_sup_eq]
          rintro a b ⟨rfl, rfl⟩
          exact ⟨hv, hvr, rfl, e.down⟩
  have hchoose : ∀ j (hj : j ∈ J),
      ∃ p : TauCeti.ArrowWalk G.AdjHom j r,
        pathEdgeCost G ω p = shortestPathDistance G ω j r ∧
        walkSubdigraph p ≤ sptGraph :=
    fun j hj ↦ hbuild (minHop j) j rfl (hreach j hj)
  choose P_D hP_D_spec using hchoose
  have hunion_le_spt : routingUnionDigraph G J r P_D ≤ sptGraph := by
    rintro a b ⟨j, hj, hab⟩
    exact (hP_D_spec j hj).2 hab
  have hunion_outForest : (routingUnionDigraph G J r P_D).reverse.IsOutForest := by
    rw [Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one]
    have hrev_le : (routingUnionDigraph G J r P_D).reverse ≤ sptGraph.reverse :=
      fun a b h ↦ hunion_le_spt h
    refine ⟨(Digraph.isAcyclic_reverse_iff.mpr hspt_acyc).anti hrev_le, fun v ↦ ?_⟩
    have hdeg_le : (routingUnionDigraph G J r P_D).reverse.inDegree v ≤
        sptGraph.reverse.inDegree v := by
      rw [Digraph.inDegree_reverse, Digraph.inDegree_reverse,
        Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact Finset.card_le_card fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hunion_le_spt hw
    exact hdeg_le.trans
      ((Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one.mp hspt_outForest).2 v)
  have hP_D_isPath : ∀ j (hj : j ∈ J), (P_D j hj).IsPath := by
    intro j hj
    have hsub : walkSubdigraph (P_D j hj) ≤ sptGraph := (hP_D_spec j hj).2
    -- Any walk whose edges lie in an acyclic subdigraph has no repeated vertices.
    have hpath_of_sub : ∀ {a b : V} (p : TauCeti.ArrowWalk G.AdjHom a b),
        walkSubdigraph p ≤ sptGraph → p.IsPath := by
      let _ : Quiver V := ⟨G.AdjHom⟩
      intro a b p hp_sub
      rw [TauCeti.ArrowWalk.isPath_def]
      induction p with
      | nil => exact List.nodup_singleton a
      | @cons x y q f ihq =>
        rw [walkSubdigraph_cons] at hp_sub
        have hq_sub : walkSubdigraph q ≤ sptGraph := le_sup_left.trans hp_sub
        have hf_spt : sptGraph.Adj x y := (le_sup_right.trans hp_sub) ⟨rfl, rfl⟩
        have hq_nodup : (TauCeti.ArrowWalk.vertices q).Nodup := ihq hq_sub
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨hq_nodup, List.nodup_singleton y, fun z hz w hw hzw ↦ ?_⟩
        simp only [List.mem_singleton] at hw
        have hy_mem : y ∈ TauCeti.ArrowWalk.vertices q := hw ▸ hzw ▸ hz
        have hreach_yx : ∀ {u v : V} (s : TauCeti.ArrowWalk G.AdjHom u v),
            walkSubdigraph s ≤ sptGraph → ∀ t ∈ TauCeti.ArrowWalk.vertices s,
              ReflTransGen sptGraph.Adj t v := by
          intro u v s hs t ht
          induction s with
          | nil =>
            simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at ht
            subst ht
            exact .refl
          | @cons x' y' s' e' ihs =>
            rw [walkSubdigraph_cons] at hs
            have hs'_sub : walkSubdigraph s' ≤ sptGraph := le_sup_left.trans hs
            have he'_spt : sptGraph.Adj x' y' := (le_sup_right.trans hs) ⟨rfl, rfl⟩
            rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at ht
            rcases List.mem_append.mp ht with ht' | ht'
            · exact (ihs hs'_sub ht').tail he'_spt
            · simp only [List.mem_singleton] at ht'
              subst ht'
              exact .refl
        have hrt : ReflTransGen sptGraph.Adj y x := hreach_yx q hq_sub y hy_mem
        have htg : TransGen sptGraph.Adj y y := TransGen.tail' hrt hf_spt
        exact (Digraph.isAcyclic_iff.mp hspt_acyc) y htg
    exact hpath_of_sub (P_D j hj) hsub
  refine ⟨P_D, hP_D_isPath, fun j hj ↦ (hP_D_spec j hj).1, ?_, ?_,
    routingUnionDigraph_le G J r P_D,
    fun j hj ↦ reachable_in_routingUnionDigraph G J r P_D hj, hunion_outForest⟩
  · rw [routingPathCost_def, ← Finset.sum_attach J (fun j ↦ shortestPathDistance G ω j r)]
    exact Finset.sum_congr rfl fun j _ ↦ (hP_D_spec j.1 j.2).1
  · intro P
    exact (spt_routing_optimality hω J r P_D (fun j hj ↦ (hP_D_spec j hj).1) P).2.1

end FiniteShortestPath

/-! ### 3. Path-Additive Cost vs. Directed Steiner-Tree Subgraph Cost (Section II-A, line 106) -/

section SteinerComparison

variable [Fintype V]

/-- The unique-edge (Steiner-tree) cost $\sum_{e \in \mathcal{T}} \omega_e$ of a subdigraph `T`,
counting shared edges only once (Section II-A, line 106). -/
noncomputable def steinerSubgraphCost (ω : V × V → ℝ) (T : Digraph V) : ℝ :=
  ∑ e ∈ activeEdgeFinset T, ω e

/-- Definitional unfolding of `steinerSubgraphCost`. -/
theorem steinerSubgraphCost_def (ω : V × V → ℝ) (T : Digraph V) :
    steinerSubgraphCost ω T = ∑ e ∈ activeEdgeFinset T, ω e := rfl

private lemma steinerSubgraphCost_sup_le {ω : V × V → ℝ}
    {T₁ T₂ G : Digraph V} (h₁ : T₁ ≤ G)
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) :
    steinerSubgraphCost ω (T₁ ⊔ T₂) ≤
      steinerSubgraphCost ω T₁ + steinerSubgraphCost ω T₂ := by
  classical
  rw [steinerSubgraphCost_def, steinerSubgraphCost_def, steinerSubgraphCost_def]
  have hunion : activeEdgeFinset (T₁ ⊔ T₂) = activeEdgeFinset T₁ ∪ activeEdgeFinset T₂ := by
    ext e; simp
  rw [hunion]
  have hsum := Finset.sum_union_inter (s₁ := activeEdgeFinset T₁)
    (s₂ := activeEdgeFinset T₂) (f := ω)
  have hinter_nonneg : 0 ≤ ∑ e ∈ activeEdgeFinset T₁ ∩ activeEdgeFinset T₂, ω e :=
    Finset.sum_nonneg fun e he ↦ by
      rcases Finset.mem_inter.mp he with ⟨he₁, _⟩
      exact hω e.1 e.2 (h₁ ((mem_activeEdgeFinset_iff T₁ e).mp he₁))
  linarith

private lemma steinerSubgraphCost_singleArc_eq (ω : V × V → ℝ) (a b : V) :
    steinerSubgraphCost ω (singleArcDigraph a b) = ω (a, b) := by
  classical
  rw [steinerSubgraphCost_def]
  have hset : activeEdgeFinset (singleArcDigraph a b) = {(a, b)} := by
    ext ⟨x, y⟩; simp
  rw [hset, Finset.sum_singleton]

/-- For a single walk `p` in `G` with nonnegative edge costs, the unique-edge subgraph cost of
`walkSubdigraph p` is at most the additive walk cost `pathEdgeCost G ω p`. -/
theorem steinerSubgraphCost_walkSubdigraph_le {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    steinerSubgraphCost ω (walkSubdigraph p) ≤ pathEdgeCost G ω p := by
  induction p with
  | nil =>
    have hempty : activeEdgeFinset (⊥ : Digraph V) = ∅ := by ext e; simp
    change steinerSubgraphCost ω (⊥ : Digraph V) ≤ 0
    simp [steinerSubgraphCost_def, hempty]
  | @cons x y q e ih =>
    change steinerSubgraphCost ω (walkSubdigraph (TauCeti.ArrowWalk.cons q e)) ≤
      pathEdgeCost G ω (TauCeti.ArrowWalk.cons q e)
    rw [walkSubdigraph_cons, pathEdgeCost_cons]
    calc steinerSubgraphCost ω (walkSubdigraph q ⊔ singleArcDigraph x y)
        ≤ steinerSubgraphCost ω (walkSubdigraph q) +
            steinerSubgraphCost ω (singleArcDigraph x y) :=
          steinerSubgraphCost_sup_le (walkSubdigraph_le q) hω
      _ = steinerSubgraphCost ω (walkSubdigraph q) + ω (x, y) := by
          rw [steinerSubgraphCost_singleArc_eq]
      _ ≤ pathEdgeCost G ω q + ω (x, y) := by linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ S, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ S.biUnion t, f a ≤ ∑ i ∈ S, ∑ a ∈ t i, f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have hsum := Finset.sum_union_inter (s₁ := t j) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ a ∈ t j ∩ s.biUnion t, f a :=
      Finset.sum_nonneg fun a ha ↦
        hf j (Finset.mem_insert_self j s) a (Finset.mem_inter.mp ha).1
    have hih : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a :=
      ih fun i hi a ha ↦ hf i (Finset.mem_insert_of_mem hi) a ha
    linarith

/-- **Shared-edge subadditivity (Section II-A, line 106)**: because shared edges in
$\mathcal{T} = \bigcup_{j \in \mathcal{J}} P_j$ are counted once in `steinerSubgraphCost` and once
per source path in `routingPathCost`, the Steiner subgraph cost is always bounded above by the
path-additive routing cost $J(\{P_j\})$. -/
theorem steinerSubgraphCost_routingUnion_le {G : Digraph V} {ω : V × V → ℝ}
    (hω : ∀ u v, G.Adj u v → 0 ≤ ω (u, v)) (J : Finset V) (r : V)
    (P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r) :
    steinerSubgraphCost ω (routingUnionDigraph G J r P) ≤ routingPathCost G ω J r P := by
  classical
  rw [steinerSubgraphCost_def, routingPathCost_def]
  have hbiUnion : activeEdgeFinset (routingUnionDigraph G J r P) =
      J.attach.biUnion (fun j ↦ activeEdgeFinset (walkSubdigraph (P j.1 j.2))) := by
    ext e
    simp only [mem_activeEdgeFinset_iff, routingUnionDigraph_adj, Finset.mem_biUnion,
      Finset.mem_attach, true_and, Subtype.exists]
  rw [hbiUnion]
  calc ∑ e ∈ J.attach.biUnion (fun j ↦ activeEdgeFinset (walkSubdigraph (P j.1 j.2))), ω e
      ≤ ∑ j ∈ J.attach, ∑ e ∈ activeEdgeFinset (walkSubdigraph (P j.1 j.2)), ω e := by
        refine sum_biUnion_le_of_nonneg J.attach
          (fun j ↦ activeEdgeFinset (walkSubdigraph (P j.1 j.2))) ω fun j _ e he ↦ ?_
        exact hω e.1 e.2 (walkSubdigraph_le (P j.1 j.2) ((mem_activeEdgeFinset_iff _ e).mp he))
    _ ≤ ∑ j ∈ J.attach, pathEdgeCost G ω (P j.1 j.2) :=
        Finset.sum_le_sum fun j _ ↦ steinerSubgraphCost_walkSubdigraph_le hω (P j.1 j.2)

/-- **Non-optimality of SPT for the directed Steiner-tree objective (Section II-A, line 106)**:
there exists a finite acyclic network with positive edge weights where an SPT-optimal routing
`P_D` strictly minimizes the path-additive cost $J(\{P_j\})$ (`6 < 7`) while a shared-relay
routing `P_S` achieves a strictly smaller unique-edge Steiner subgraph cost (`11/2 < 6`). -/
theorem exists_spt_not_steiner_optimal :
    ∃ (G : Digraph (Fin 4)) (ω : Fin 4 × Fin 4 → ℝ) (J : Finset (Fin 4)) (r : Fin 4)
      (P_D P_S : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r),
      G.IsAcyclic ∧
      (∀ u v, G.Adj u v → 0 ≤ ω (u, v)) ∧
      (∀ P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j r,
        routingPathCost G ω J r P_D ≤ routingPathCost G ω J r P) ∧
      routingPathCost G ω J r P_D < routingPathCost G ω J r P_S ∧
      steinerSubgraphCost ω (routingUnionDigraph G J r P_S) <
        steinerSubgraphCost ω (routingUnionDigraph G J r P_D) := by
  classical
  let G : Digraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨
        (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) }
  let ω : Fin 4 × Fin 4 → ℝ := fun e ↦
    if e = (0, 3) ∨ e = (1, 3) then 3
    else if e = (0, 2) ∨ e = (1, 2) then 2
    else if e = (2, 3) then 3 / 2
    else 0
  let J : Finset (Fin 4) := {0, 1}
  have hG_acyc : G.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_equiv_fin]
    refine ⟨Equiv.refl (Fin 4), fun u v h ↦ ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hω_nonneg : ∀ u v, G.Adj u v → 0 ≤ ω (u, v) := by
    intro u v _
    dsimp only [ω]
    split_ifs <;> norm_num
  have h03 : G.Adj 0 3 := Or.inl ⟨rfl, rfl⟩
  have h13 : G.Adj 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : G.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h23 : G.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  let P_D : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j 3 := fun j hj ↦
    if h0 : j = 0 then h0 ▸ (TauCeti.ArrowWalk.nil 0).cons ⟨h03⟩
    else
      have h1 : j = 1 := by
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
        exact hj.resolve_left h0
      h1 ▸ (TauCeti.ArrowWalk.nil 1).cons ⟨h13⟩
  let P_S : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j 3 := fun j hj ↦
    if h0 : j = 0 then
      h0 ▸ ((TauCeti.ArrowWalk.nil 0).cons ⟨h02⟩).cons ⟨h23⟩
    else
      have h1 : j = 1 := by
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
        exact hj.resolve_left h0
      h1 ▸ ((TauCeti.ArrowWalk.nil 1).cons ⟨h12⟩).cons ⟨h23⟩
  have hPD_cost_0 : pathEdgeCost G ω (P_D 0 (by simp [J])) = 3 := by
    simp [P_D, ω]
  have hPD_cost_1 : pathEdgeCost G ω (P_D 1 (by simp [J])) = 3 := by
    simp [P_D, ω]
  have hPS_cost_0 : pathEdgeCost G ω (P_S 0 (by simp [J])) = 7 / 2 := by
    simp [P_S, ω]; norm_num
  have hPS_cost_1 : pathEdgeCost G ω (P_S 1 (by simp [J])) = 7 / 2 := by
    simp [P_S, ω]; norm_num
  have hwalk_nonneg : ∀ {a b : Fin 4} (s : TauCeti.ArrowWalk G.AdjHom a b),
      0 ≤ pathEdgeCost G ω s := by
    intro a b s
    induction s with
    | nil => simp
    | @cons x y s' e' ih =>
      rw [pathEdgeCost_cons]
      exact add_nonneg ih (hω_nonneg x y e'.down)
  have hwalk_ge : ∀ j ∈ J, ∀ p : TauCeti.ArrowWalk G.AdjHom j 3, 3 ≤ pathEdgeCost G ω p := by
    intro j hj p
    have hj_ne3 : j ≠ 3 := by
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> decide
    cases p with
    | nil => exact (hj_ne3 rfl).elim
    | @cons w _ q e =>
      rw [pathEdgeCost_cons]
      have he : G.Adj w 3 := e.down
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h23'⟩ | ⟨_, h23'⟩ | ⟨rfl, _⟩
      · have hq0 := hwalk_nonneg q
        have : ω (0, 3) = 3 := by simp [ω]
        linarith
      · have hq0 := hwalk_nonneg q
        have : ω (1, 3) = 3 := by simp [ω]
        linarith
      · exact absurd h23' (by decide)
      · exact absurd h23' (by decide)
      · have hj_ne2 : j ≠ 2 := by
          simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> decide
        cases q with
        | nil => exact (hj_ne2 rfl).elim
        | @cons x _ q' e' =>
          rw [pathEdgeCost_cons]
          have hq'0 := hwalk_nonneg q'
          have he' : G.Adj x 2 := e'.down
          have hω23 : ω (2, 3) = 3 / 2 := by simp [ω]
          rcases he' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · have : ω (0, 2) = 2 := by simp [ω]
            linarith
          · have : ω (1, 2) = 2 := by simp [ω]
            linarith
          · exact absurd h (by decide)
  have hPD_opt : ∀ P : ∀ j ∈ J, TauCeti.ArrowWalk G.AdjHom j 3,
      routingPathCost G ω J 3 P_D ≤ routingPathCost G ω J 3 P := by
    intro P
    rw [routingPathCost_def, routingPathCost_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := j.2
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h0 | h1
    · have hEq : pathEdgeCost G ω (P_D j.1 j.2) = 3 := by
        cases j with | mk v hv => dsimp at h0; subst h0; exact hPD_cost_0
      rw [hEq]
      exact hwalk_ge j.1 j.2 (P j.1 j.2)
    · have hEq : pathEdgeCost G ω (P_D j.1 j.2) = 3 := by
        cases j with | mk v hv => dsimp at h1; subst h1; exact hPD_cost_1
      rw [hEq]
      exact hwalk_ge j.1 j.2 (P j.1 j.2)
  have hJ_PD : routingPathCost G ω J 3 P_D = 6 := by
    rw [routingPathCost_def]
    have hattach : (J.attach : Finset {x // x ∈ J}) =
        {⟨0, by simp [J]⟩, ⟨1, by simp [J]⟩} := by
      ext ⟨x, hx⟩
      simp [J, eq_comm]
    rw [hattach, Finset.sum_pair (by decide), hPD_cost_0, hPD_cost_1]
    norm_num
  have hJ_PS : routingPathCost G ω J 3 P_S = 7 := by
    rw [routingPathCost_def]
    have hattach : (J.attach : Finset {x // x ∈ J}) =
        {⟨0, by simp [J]⟩, ⟨1, by simp [J]⟩} := by
      ext ⟨x, hx⟩
      simp [J, eq_comm]
    rw [hattach, Finset.sum_pair (by decide), hPS_cost_0, hPS_cost_1]
    norm_num
  have hSt_PD : steinerSubgraphCost ω (routingUnionDigraph G J 3 P_D) = 6 := by
    rw [steinerSubgraphCost_def]
    have hed : activeEdgeFinset (routingUnionDigraph G J 3 P_D) = {(0, 3), (1, 3)} := by
      ext ⟨a, b⟩
      simp only [mem_activeEdgeFinset_iff, routingUnionDigraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨j, hj, hab⟩
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Or.inl (by simpa [P_D] using hab)
        · exact Or.inr (by simpa [P_D] using hab)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, by simp [J], by simp [P_D]⟩
        · exact ⟨1, by simp [J], by simp [P_D]⟩
    rw [hed, Finset.sum_pair (by decide)]
    simp [ω]
    norm_num
  have hSt_PS : steinerSubgraphCost ω (routingUnionDigraph G J 3 P_S) = 11 / 2 := by
    rw [steinerSubgraphCost_def]
    have hed : activeEdgeFinset (routingUnionDigraph G J 3 P_S) =
        {(0, 2), (1, 2), (2, 3)} := by
      ext ⟨a, b⟩
      simp only [mem_activeEdgeFinset_iff, routingUnionDigraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨j, hj, hab⟩
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · have hab' : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by simpa [P_S] using hab
          rcases hab' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · have hab' : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by simpa [P_S] using hab
          rcases hab' with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, by simp [J], by simp [P_S]⟩
        · exact ⟨1, by simp [J], by simp [P_S]⟩
        · exact ⟨0, by simp [J], by simp [P_S]⟩
    rw [hed, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [ω]
    norm_num
  exact ⟨G, ω, J, 3, P_D, P_S, hG_acyc, hω_nonneg, hPD_opt, by linarith, by linarith⟩

end SteinerComparison

end ShortestPathRouting

/-! ### 4. Bandwidth Reduction Ratio (Eq. (5)), Exchange Gain (Eq. (13)), and SPT Next-Hop -/

section CommunicationScaling

variable {V : Type*}

/-- **Unique next-hop forwarding in a rooted in-forest / SPT (Section III-A, line 169)**: when
`T.reverse` is an out-forest (`T.reverse.IsOutForest`), every active non-fusion node with an
outgoing link in `T` has a unique next hop `∃! w, T.Adj v w`. -/
theorem existsUnique_nextHop_of_reverse_isOutForest {T : Digraph V} (hT : T.reverse.IsOutForest)
    {v : V} (hact : ∃ w, T.Adj v w) :
    ∃! w : V, T.Adj v w := by
  obtain ⟨w, hvw⟩ := hact
  exact ⟨w, hvw, fun w' hvw' ↦ hT.eq_of_adj_right hvw' hvw⟩

/-- **Unique forwarding path in a rooted in-forest / SPT (Section III-A, line 169)**: when
`T.reverse` is an out-forest, there is at most one directed path between any node `u` and the
fusion node `v` in `T`. -/
theorem subsingleton_arrowWalk_of_reverse_isOutForest {T : Digraph V} (hT : T.reverse.IsOutForest)
    (u v : V) :
    Subsingleton (TauCeti.ArrowWalk T.AdjHom u v) := by
  refine ⟨fun p q ↦ ?_⟩
  have hrev : reverseDigraphWalk T p = reverseDigraphWalk T q :=
    hT.eq_of_arrowWalk (reverseDigraphWalk T p) (reverseDigraphWalk T q)
  have hrev2 := congrArg (reverseDigraphWalk T.reverse) hrev
  simpa using hrev2

variable [Fintype V]

/-- **Equation (5)**: For equal message widths ($d_e = d_0 \neq 0$, with
$s \neq 0$ and $q \neq 0$), the ratio of per-epoch training exchange on $\mathcal{T}_D$ to the full
training graph $\mathcal{E}_{\mathrm{tr}}$ equals the active-edge count ratio
$\frac{\mathsf{B}_{\mathcal{T}_D}}{\mathsf{B}_{\mathrm{full}}} =
\frac{|\mathcal{T}_D|}{|\mathcal{E}_{\mathrm{tr}}|}$. -/
theorem bandwidth_ratio_const_width {s q d₀ : ℝ} (hs : s ≠ 0) (hq : q ≠ 0) (hd₀ : d₀ ≠ 0)
    (T_D E_tr : Digraph V) :
    trainingBandwidth s q (fun _ ↦ d₀) T_D / fullBandwidth s q (fun _ ↦ d₀) E_tr =
      (T_D.arcCount : ℝ) / (E_tr.arcCount : ℝ) := by
  rw [fullBandwidth_def, trainingBandwidth_const_width, trainingBandwidth_const_width]
  have hcoef : 2 * s * q * d₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs) hq) hd₀
  exact mul_div_mul_left (T_D.arcCount : ℝ) (E_tr.arcCount : ℝ) hcoef

/-- For general heterogeneous message widths $d_e$ (with $s \neq 0$ and $q \neq 0$), the bandwidth
ratio simplifies to
$\frac{\sum_{e \in \mathcal{T}_D} d_e}{\sum_{e \in \mathcal{E}_{\mathrm{tr}}} d_e}$. -/
theorem bandwidth_ratio_eq_sum_div {s q : ℝ} (hs : s ≠ 0) (hq : q ≠ 0)
    (d : V × V → ℝ) (T_D E_tr : Digraph V) :
    trainingBandwidth s q d T_D / fullBandwidth s q d E_tr =
      (∑ e ∈ activeEdgeFinset T_D, d e) / (∑ e ∈ activeEdgeFinset E_tr, d e) := by
  rw [fullBandwidth_def, trainingBandwidth_def, trainingBandwidth_def]
  have hcoef : 2 * s * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs) hq
  exact mul_div_mul_left _ _ hcoef

/-- **Equation (13)**: The training-exchange gain
$G_B = 1 - \frac{\mathsf{B}_{\mathcal{T}_D}}{\mathsf{B}_{\mathrm{full}}}$ achieved by pruning the
full training graph $\mathcal{E}_{\mathrm{tr}}$ to $\mathcal{T}_D$. -/
noncomputable def trainingExchangeGain (s q : ℝ) (d : V × V → ℝ) (T_D E_tr : Digraph V) : ℝ :=
  1 - trainingBandwidth s q d T_D / fullBandwidth s q d E_tr

/-- Definitional unfolding of `trainingExchangeGain`. -/
theorem trainingExchangeGain_def (s q : ℝ) (d : V × V → ℝ) (T_D E_tr : Digraph V) :
    trainingExchangeGain s q d T_D E_tr =
      1 - trainingBandwidth s q d T_D / fullBandwidth s q d E_tr := rfl

/-- **Equation (13) (`\label{eq:gain}`, equal message widths)**: When all active links use the same
message width $d_0 \neq 0$ (with $s \neq 0, q \neq 0$),
$G_B = 1 - \frac{\mathsf{B}_{\mathcal{T}_D}}{\mathsf{B}_{\mathrm{full}}} =
1 - \frac{|\mathcal{T}_D|}{|\mathcal{E}_{\mathrm{tr}}|}$. -/
theorem trainingExchangeGain_const_width {s q d₀ : ℝ} (hs : s ≠ 0) (hq : q ≠ 0) (hd₀ : d₀ ≠ 0)
    (T_D E_tr : Digraph V) :
    trainingExchangeGain s q (fun _ ↦ d₀) T_D E_tr =
      1 - (T_D.arcCount : ℝ) / (E_tr.arcCount : ℝ) := by
  rw [trainingExchangeGain_def, bandwidth_ratio_const_width hs hq hd₀]

/-- **Equation (13) (`\label{eq:gain}`, heterogeneous message widths, Section III-A line 167)**:
When message widths $d_e$ differ across edges (with $s \neq 0, q \neq 0$),
$G_B = 1 - \frac{\sum_{e \in \mathcal{T}_D} d_e}{\sum_{e \in \mathcal{E}_{\mathrm{tr}}} d_e}$. -/
theorem trainingExchangeGain_eq_one_sub_sum_div {s q : ℝ} (hs : s ≠ 0) (hq : q ≠ 0)
    (d : V × V → ℝ) (T_D E_tr : Digraph V) :
    trainingExchangeGain s q d T_D E_tr =
      1 - (∑ e ∈ activeEdgeFinset T_D, d e) / (∑ e ∈ activeEdgeFinset E_tr, d e) := by
  rw [trainingExchangeGain_def, bandwidth_ratio_eq_sum_div hs hq]

/-- For a pruned subgraph $\mathcal{T}_D \le \mathcal{E}_{\mathrm{tr}}$ with
$\mathsf{B}_{\mathrm{full}} \neq 0$, the training-exchange gain equals
$\frac{\mathsf{B}_{\mathcal{E}_{\mathrm{tr}} \setminus \mathcal{T}_D}}{\mathsf{B}_{\mathrm{full}}}$.
-/
theorem trainingExchangeGain_eq_pruned_div {s q : ℝ} (d : V × V → ℝ)
    {T_D E_tr : Digraph V} (hsub : T_D ≤ E_tr)
    (hfull : fullBandwidth s q d E_tr ≠ 0) :
    trainingExchangeGain s q d T_D E_tr =
      trainingBandwidth s q d (E_tr \ T_D) / fullBandwidth s q d E_tr := by
  rw [trainingExchangeGain_def, one_sub_div hfull, fullBandwidth_sub_trainingBandwidth s q d hsub]

end CommunicationScaling

end Papers.arxiv_2605_23424
