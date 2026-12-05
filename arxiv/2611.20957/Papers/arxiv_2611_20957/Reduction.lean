module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Julian Golak, Arne Schulz,
   "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds", arXiv:2611.20957,
   https://arxiv.org/abs/2611.20957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_20957.Formulation

import Mathlib.Tactic

/-!
# Graph Size Reduction (`Alg:GR`, $q$-Truss Peeling, and Reduction Witnesses)

This module formalizes Section 2.2 ("Reduction of graph size") of Aida Abiad, Julian Golak,
and Arne Schulz, "Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds"
(`arXiv:2611.20957v1`), together with the concrete examples in Figure 1 (`fig:E1`) and the
bridge non-inducedness example.

Specifically, it provides:
1. **$q$-Truss subgraphs (`\label{prop:peeling}`)**: `Arxiv261120957.IsQTrussSubgraph` and
   `Arxiv261120957.qTruss` (the supremum of all $q$-truss subgraphs), showing that `qTruss G q`
   is itself a $q$-truss subgraph and therefore the unique largest one, that common-neighbor
   bounds on non-isolated subgraphs imply the vertex degree bound, and that every $G$-clique of
   size at least $q$ is preserved in `qTruss G q`.
2. **Algorithm `Alg:GR` peeling transitions, termination, and order-independence**:
   `Arxiv261120957.PeelingStep`, `Arxiv261120957.IsPeelingTerminal`,
   `Arxiv261120957.algGRStep`, `Arxiv261120957.algGRRun`, and the decreasing measure
   `Arxiv261120957.peelingMeasure`, proving termination in at most $|V| + |E|$ steps, invariance
   of every $q$-truss subgraph and $q$-clique along arbitrary peeling sequences, order-independent
   convergence to `qTruss G q`, antitonicity `qTruss G q' ≤ qTruss G q` for $q \le q'$, and the
   $q = 1$ remark (`main.tex:197`).
3. **Concrete witnesses (`fig:E1` and bridge non-inducedness)**:
   - `Arxiv261120957.figE1Graph` and `Arxiv261120957.figE1Y`: clique number $3$, LP-optimality
     of `figE1Y` with value $4$ at $q = 4$, violation of $y_3 + y_4 \le 1$, explicit $6$-step
     vertex-peeling trace to $\bot$, and `qTruss figE1Graph 4 = ⊥`.
   - `Arxiv261120957.twoTrianglesBridge`: at $q = 3$, `qTruss twoTrianglesBridge 3` keeps all
     $6$ vertices, deletes the bridge `{2, 3}`, is non-induced, and validates $y_2 + y_3 \le 1$
     on the reduced graph despite `{2, 3}` being a $2$-clique in `twoTrianglesBridge`.

## Main declarations

* **Truss subgraphs**: `Arxiv261120957.IsQTrussSubgraph`, `Arxiv261120957.isQTrussSubgraph_def`,
  `Arxiv261120957.isQTrussSubgraph_iff`, `Arxiv261120957.qTruss`, `Arxiv261120957.qTruss_def`,
  `Arxiv261120957.isQTrussSubgraph_qTruss`, `Arxiv261120957.le_qTruss_of_isQTrussSubgraph`,
  `Arxiv261120957.isQTrussSubgraph_of_commonNeighbors`,
  `Arxiv261120957.cliqueSubgraph`, `Arxiv261120957.isQTrussSubgraph_cliqueSubgraph`,
  `Arxiv261120957.cliqueSubgraph_le_qTruss`, `Arxiv261120957.isNClique_qTruss_spanningCoe`.
* **Peeling algorithm (`Alg:GR`)**: `Arxiv261120957.PeelingStep`,
  `Arxiv261120957.IsPeelingTerminal`, `Arxiv261120957.isPeelingTerminal_iff_isQTrussSubgraph`,
  `Arxiv261120957.peelingMeasure`, `Arxiv261120957.peelingMeasure_le`,
  `Arxiv261120957.peelingMeasure_lt_of_peelingStep`, `Arxiv261120957.algGRStep`,
  `Arxiv261120957.algGRRun`, `Arxiv261120957.exists_peelingTerminal_of_le`,
  `Arxiv261120957.le_of_reflTransGen_peelingStep`,
  `Arxiv261120957.qTruss_le_of_reflTransGen`,
  `Arxiv261120957.eq_qTruss_of_reflTransGen_of_terminal`,
  `Arxiv261120957.algGRRun_top_eq_qTruss`, `Arxiv261120957.qTruss_anti`,
  `Arxiv261120957.exists_isNClique_one_of_nonempty`.
* **Concrete witnesses**: `Arxiv261120957.figE1Graph`, `Arxiv261120957.figE1Y`,
  `Arxiv261120957.figE1Graph_cliqueNum`, `Arxiv261120957.figE1Y_lp_optimal`,
  `Arxiv261120957.figE1Y_anticlique_violation`, `Arxiv261120957.figE1_peeling_trace`,
  `Arxiv261120957.qTruss_figE1Graph_four`, `Arxiv261120957.twoTrianglesBridge`,
  `Arxiv261120957.twoTrianglesBridge_qTruss_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.20957v1`), Section 2.2:

* Algorithm 1 (`\label{Alg:GR}`) and `\label{prop:peeling}`: `Arxiv261120957.IsQTrussSubgraph`,
  `Arxiv261120957.qTruss`, `Arxiv261120957.PeelingStep`, `Arxiv261120957.algGRStep`,
  `Arxiv261120957.algGRRun`, `Arxiv261120957.eq_qTruss_of_reflTransGen_of_terminal`,
  `Arxiv261120957.cliqueSubgraph_le_qTruss`.
* Non-isolated $q$-truss degree remark (`main.tex:233-234`):
  `Arxiv261120957.isQTrussSubgraph_of_commonNeighbors`.
* Monotonicity $H_{q'} \subseteq H_q$ (`main.tex:235`): `Arxiv261120957.qTruss_anti`.
* Case $q = 1$ (`main.tex:197`): `Arxiv261120957.exists_isNClique_one_of_nonempty`.
* Figure 1 (`\label{fig:E1}`) and `main.tex:331-332`: `Arxiv261120957.figE1Graph`,
  `Arxiv261120957.figE1Y`, `Arxiv261120957.figE1Graph_cliqueNum`,
  `Arxiv261120957.figE1Y_lp_optimal`, `Arxiv261120957.figE1Y_anticlique_violation`,
  `Arxiv261120957.figE1_peeling_trace`, `Arxiv261120957.qTruss_figE1Graph_four`.
* Bridge non-inducedness example (`main.tex:282-286`): `Arxiv261120957.twoTrianglesBridge`,
  `Arxiv261120957.twoTrianglesBridge_qTruss_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Arxiv261120957

/-! ### 1. $q$-Truss Subgraphs and Unique Largest $q$-Truss -/

section QTruss

variable {U : Type*} [Fintype U]

/-- A subgraph `J` of `G` is a $q$-truss subgraph when every vertex in `J.verts` has degree at
least `q - 1` in `J` and every adjacent pair in `J` has at least `q - 2` common neighbors in
`J`. -/
def IsQTrussSubgraph (G : SimpleGraph U) (q : ℕ) (J : G.Subgraph) : Prop := by
  classical
  exact (∀ i ∈ J.verts, q - 1 ≤ J.degree i) ∧
    (∀ i j : U, J.Adj i j → q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard)

/-- Definitional unfolding of `Arxiv261120957.IsQTrussSubgraph`. -/
theorem isQTrussSubgraph_def (G : SimpleGraph U) (q : ℕ) (J : G.Subgraph) :
    IsQTrussSubgraph G q J =
      (by
        classical
        exact (∀ i ∈ J.verts, q - 1 ≤ J.degree i) ∧
          (∀ i j : U, J.Adj i j → q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard)) :=
  rfl

/-- Characterization of `Arxiv261120957.IsQTrussSubgraph` in terms of `Set.ncard` of neighbor
sets, avoiding explicit `Fintype` instances on `J.neighborSet`. -/
theorem isQTrussSubgraph_iff {G : SimpleGraph U} {q : ℕ} {J : G.Subgraph} :
    IsQTrussSubgraph G q J ↔
      (∀ i ∈ J.verts, q - 1 ≤ (J.neighborSet i).ncard) ∧
        (∀ i j : U, J.Adj i j → q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard) := by
  classical
  simp only [isQTrussSubgraph_def, Set.ncard_eq_toFinset_card',
    SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree]

/-- Degree-based characterization of `Arxiv261120957.IsQTrussSubgraph` when neighbor-set
fintype instances are given. -/
theorem isQTrussSubgraph_iff_degree {G : SimpleGraph U} {q : ℕ} {J : G.Subgraph}
    [∀ i : U, Fintype (J.neighborSet i)] :
    IsQTrussSubgraph G q J ↔
      (∀ i ∈ J.verts, q - 1 ≤ J.degree i) ∧
        (∀ i j : U, J.Adj i j → q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard) := by
  rw [isQTrussSubgraph_iff]
  refine and_congr (forall₂_congr fun i _ ↦ ?_) Iff.rfl
  rw [Set.ncard_eq_toFinset_card', SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree]

/-- The empty subgraph `⊥` is vacuously a $q$-truss subgraph for every `q`. -/
theorem isQTrussSubgraph_bot (G : SimpleGraph U) (q : ℕ) :
    IsQTrussSubgraph G q (⊥ : G.Subgraph) :=
  isQTrussSubgraph_iff.mpr ⟨fun _ hi ↦ by simp at hi, fun _ _ hadj ↦ by simp at hadj⟩

/-- The $q$-truss of `G`: the supremum of all $q$-truss subgraphs of `G`. -/
def qTruss (G : SimpleGraph U) (q : ℕ) : G.Subgraph :=
  sSup {J : G.Subgraph | IsQTrussSubgraph G q J}

/-- Definitional unfolding of `Arxiv261120957.qTruss`. -/
theorem qTruss_def (G : SimpleGraph U) (q : ℕ) :
    qTruss G q = sSup {J : G.Subgraph | IsQTrussSubgraph G q J} := rfl

/-- Any subgraph `J` satisfying `IsQTrussSubgraph G q J` is contained in `qTruss G q`. -/
theorem le_qTruss_of_isQTrussSubgraph {G : SimpleGraph U} {q : ℕ} {J : G.Subgraph}
    (hJ : IsQTrussSubgraph G q J) : J ≤ qTruss G q :=
  le_sSup hJ

/-- `qTruss G q` is itself a $q$-truss subgraph, hence the unique largest $q$-truss subgraph
of `G`. -/
theorem isQTrussSubgraph_qTruss (G : SimpleGraph U) (q : ℕ) :
    IsQTrussSubgraph G q (qTruss G q) := by
  rw [isQTrussSubgraph_iff]
  refine ⟨fun i hi ↦ ?_, fun i j hadj ↦ ?_⟩
  · rw [qTruss_def, SimpleGraph.Subgraph.verts_sSup] at hi
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hi
    rcases hi with ⟨J, hJ, hiJ⟩
    have hle : J ≤ qTruss G q := le_qTruss_of_isQTrussSubgraph hJ
    have hdegJ : q - 1 ≤ (J.neighborSet i).ncard := (isQTrussSubgraph_iff.mp hJ).1 i hiJ
    exact hdegJ.trans (Set.ncard_le_ncard
      (SimpleGraph.Subgraph.neighborSet_subset_of_subgraph hle i) (Set.toFinite _))
  · rw [qTruss_def, SimpleGraph.Subgraph.sSup_adj] at hadj
    rcases hadj with ⟨J, hJ, hadjJ⟩
    have hle : J ≤ qTruss G q := le_qTruss_of_isQTrussSubgraph hJ
    have hcnJ : q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard :=
      (isQTrussSubgraph_iff.mp hJ).2 i j hadjJ
    have hsub : J.neighborSet i ∩ J.neighborSet j ⊆
        (qTruss G q).neighborSet i ∩ (qTruss G q).neighborSet j :=
      Set.inter_subset_inter (SimpleGraph.Subgraph.neighborSet_subset_of_subgraph hle i)
        (SimpleGraph.Subgraph.neighborSet_subset_of_subgraph hle j)
    exact hcnJ.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- Remark (`main.tex:233-234`): for `q ≥ 2`, if `J` has no isolated vertices and every edge of
`J` has at least `q - 2` common neighbors in `J`, then every vertex of `J` has degree at least
`q - 1` in `J`, so `J` is a $q$-truss subgraph. -/
theorem isQTrussSubgraph_of_commonNeighbors {G : SimpleGraph U} {q : ℕ} (hq : 2 ≤ q)
    {J : G.Subgraph} (hnoiso : ∀ i ∈ J.verts, ∃ j, J.Adj i j)
    (hcn : ∀ i j : U, J.Adj i j → q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard) :
    IsQTrussSubgraph G q J := by
  rw [isQTrussSubgraph_iff]
  refine ⟨fun i hi ↦ ?_, hcn⟩
  obtain ⟨j, hij⟩ := hnoiso i hi
  have hj_mem : j ∈ J.neighborSet i := hij
  have hj_not_inter : j ∉ J.neighborSet i ∩ J.neighborSet j :=
    fun hmem ↦ J.loopless.irrefl j hmem.2
  have hsub : insert j (J.neighborSet i ∩ J.neighborSet j) ⊆ J.neighborSet i :=
    Set.insert_subset_iff.mpr ⟨hj_mem, Set.inter_subset_left⟩
  have hle : (J.neighborSet i ∩ J.neighborSet j).ncard + 1 ≤ (J.neighborSet i).ncard := by
    rw [← Set.ncard_insert_of_notMem hj_not_inter (Set.toFinite _)]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have h1 : q - 2 + 1 = q - 1 := by omega
  exact h1 ▸ (Nat.add_le_add_right (hcn i j hij) 1).trans hle

/-- The induced subgraph of `G` on a finset `C` viewed as a `G.Subgraph`. -/
def cliqueSubgraph {V : Type*} (G : SimpleGraph V) (C : Finset V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce (C : Set V)

omit [Fintype U] in
/-- Definitional unfolding of `Arxiv261120957.cliqueSubgraph`. -/
theorem cliqueSubgraph_def (G : SimpleGraph U) (C : Finset U) :
    cliqueSubgraph G C = (⊤ : G.Subgraph).induce (C : Set U) := rfl

omit [Fintype U] in
/-- Vertex set of `Arxiv261120957.cliqueSubgraph`. -/
@[simp, grind =]
theorem cliqueSubgraph_verts (G : SimpleGraph U) (C : Finset U) :
    (cliqueSubgraph G C).verts = (C : Set U) := rfl

omit [Fintype U] in
/-- Adjacency characterization for `Arxiv261120957.cliqueSubgraph`. -/
@[simp, grind =]
theorem cliqueSubgraph_adj (G : SimpleGraph U) (C : Finset U) (u v : U) :
    (cliqueSubgraph G C).Adj u v ↔ u ∈ C ∧ v ∈ C ∧ G.Adj u v := by
  simp [cliqueSubgraph_def]

/-- Every clique `C` of `G` of size at least `q` (`q ≥ 2`) induces a $q$-truss subgraph. -/
theorem isQTrussSubgraph_cliqueSubgraph {G : SimpleGraph U} {q : ℕ} (hq : 2 ≤ q)
    {C : Finset U} (hC : G.IsClique (C : Set U)) (hcard : q ≤ C.card) :
    IsQTrussSubgraph G q (cliqueSubgraph G C) := by
  classical
  rw [isQTrussSubgraph_iff]
  refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_⟩
  · have hiC : i ∈ C := by simpa using hi
    have hnb : (cliqueSubgraph G C).neighborSet i = ((C.erase i : Finset U) : Set U) := by
      ext k
      simp only [SimpleGraph.Subgraph.mem_neighborSet, cliqueSubgraph_adj, Finset.mem_coe,
        Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨_, hk, hik⟩ ↦ ⟨hik.ne.symm, hk⟩, fun ⟨hki, hk⟩ ↦ ?_⟩
      exact ⟨hiC, hk, hC (Finset.mem_coe.mpr hiC) (Finset.mem_coe.mpr hk) (Ne.symm hki)⟩
    rw [hnb, Set.ncard_coe_finset, Finset.card_erase_of_mem hiC]
    omega
  · rw [cliqueSubgraph_adj] at hij
    rcases hij with ⟨hiC, hjC, hij_adj⟩
    have hnb : (cliqueSubgraph G C).neighborSet i ∩ (cliqueSubgraph G C).neighborSet j =
        (((C.erase i).erase j : Finset U) : Set U) := by
      ext k
      simp only [Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet, cliqueSubgraph_adj,
        Finset.mem_coe, Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨⟨_, hk, hik⟩, ⟨_, _, hjk⟩⟩ ↦ ?_, ?_⟩
      · exact ⟨hjk.ne.symm, hik.ne.symm, hk⟩
      · rintro ⟨hkj, hki, hk⟩
        exact ⟨⟨hiC, hk, hC (Finset.mem_coe.mpr hiC) (Finset.mem_coe.mpr hk) (Ne.symm hki)⟩,
          ⟨hjC, hk, hC (Finset.mem_coe.mpr hjC) (Finset.mem_coe.mpr hk) (Ne.symm hkj)⟩⟩
    have hj_erase : j ∈ C.erase i := Finset.mem_erase.mpr ⟨hij_adj.ne.symm, hjC⟩
    rw [hnb, Set.ncard_coe_finset, Finset.card_erase_of_mem hj_erase,
      Finset.card_erase_of_mem hiC]
    omega

/-- Every clique `C` of `G` of size at least `q` (`q ≥ 2`) has its clique subgraph contained in
`qTruss G q`. -/
theorem cliqueSubgraph_le_qTruss {G : SimpleGraph U} {q : ℕ} (hq : 2 ≤ q)
    {C : Finset U} (hC : G.IsClique (C : Set U)) (hcard : q ≤ C.card) :
    cliqueSubgraph G C ≤ qTruss G q :=
  le_qTruss_of_isQTrussSubgraph (isQTrussSubgraph_cliqueSubgraph hq hC hcard)

/-- Every `q`-clique `C` of `G` (`q ≥ 2`) remains a `q`-clique in `(qTruss G q).spanningCoe`
and embeds into `(qTruss G q).verts`. -/
theorem isNClique_qTruss_spanningCoe {G : SimpleGraph U} {q : ℕ} (hq : 2 ≤ q)
    {C : Finset U} (hC : G.IsNClique q C) :
    (C : Set U) ⊆ (qTruss G q).verts ∧ (qTruss G q).spanningCoe.IsNClique q C := by
  have hle := cliqueSubgraph_le_qTruss hq hC.isClique hC.card_eq.ge
  refine ⟨hle.1, fun u hu v hv huv ↦ ?_, hC.card_eq⟩
  exact hle.2 (cliqueSubgraph_adj G C u v |>.mpr
    ⟨Finset.mem_coe.mp hu, Finset.mem_coe.mp hv, hC.isClique hu hv huv⟩)

end QTruss

/-! ### 2. Algorithm `Alg:GR` Peeling Transition, Termination, and Uniqueness -/

section Peeling

variable {U : Type*} [Fintype U]

/-- One deletion step of Algorithm `Alg:GR`: either delete a vertex `i ∈ H.verts` with degree
strictly below `q - 1`, or delete an edge `s(i, j)` of `H` with fewer than `q - 2` common
neighbors in `H`. -/
inductive PeelingStep (G : SimpleGraph U) (q : ℕ) : G.Subgraph → G.Subgraph → Prop
  | delVert (H : G.Subgraph) (i : U) (hi : i ∈ H.verts)
      (hdeg : (by classical exact H.degree i) < q - 1) :
      PeelingStep G q H (H.deleteVerts {i})
  | delEdge (H : G.Subgraph) (i j : U) (hadj : H.Adj i j)
      (hcn : (H.neighborSet i ∩ H.neighborSet j).ncard < q - 2) :
      PeelingStep G q H (H.deleteEdges {s(i, j)})

/-- Convenience constructor for `PeelingStep.delVert` using an explicit `Fintype` instance on
`H.neighborSet i`. -/
theorem PeelingStep.delVert' {G : SimpleGraph U} {q : ℕ} (H : G.Subgraph) (i : U)
    (hi : i ∈ H.verts) [Fintype (H.neighborSet i)] (hdeg : H.degree i < q - 1) :
    PeelingStep G q H (H.deleteVerts {i}) := by
  refine PeelingStep.delVert H i hi ?_
  classical
  convert hdeg

/-- A subgraph `H` is terminal for `PeelingStep G q` when no vertex or edge deletion rule
applies to `H`. -/
def IsPeelingTerminal (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) : Prop :=
  ¬ ∃ H', PeelingStep G q H H'

/-- Definitional unfolding of `Arxiv261120957.IsPeelingTerminal`. -/
theorem isPeelingTerminal_def (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) :
    IsPeelingTerminal G q H = ¬ ∃ H', PeelingStep G q H H' := rfl

/-- Terminal subgraphs of `PeelingStep G q` are precisely the $q$-truss subgraphs of `G`. -/
theorem isPeelingTerminal_iff_isQTrussSubgraph {G : SimpleGraph U} {q : ℕ} {H : G.Subgraph} :
    IsPeelingTerminal G q H ↔ IsQTrussSubgraph G q H := by
  classical
  rw [isPeelingTerminal_def, isQTrussSubgraph_iff]
  constructor
  · intro hterm
    refine ⟨fun i hi ↦ ?_, fun i j hadj ↦ ?_⟩
    · by_contra! hlt
      rw [Set.ncard_eq_toFinset_card',
        SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree] at hlt
      exact hterm ⟨H.deleteVerts {i}, PeelingStep.delVert' H i hi hlt⟩
    · by_contra! hlt
      exact hterm ⟨H.deleteEdges {s(i, j)}, PeelingStep.delEdge H i j hadj hlt⟩
  · rintro ⟨hdeg, hcn⟩ ⟨H', hstep⟩
    cases hstep with
    | delVert i hi hlt =>
      have h1 := hdeg i hi
      rw [Set.ncard_eq_toFinset_card',
        SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree] at h1
      have h2 : H.degree i < q - 1 := by convert hlt
      omega
    | delEdge i j hadj hlt =>
      have h1 := hcn i j hadj
      omega

/-- Termination measure `|V(H)| + |E(H)|` for Algorithm `Alg:GR`. -/
noncomputable def peelingMeasure {G : SimpleGraph U} (H : G.Subgraph) : ℕ :=
  H.verts.ncard + H.edgeSet.ncard

omit [Fintype U] in
/-- Definitional unfolding of `Arxiv261120957.peelingMeasure`. -/
theorem peelingMeasure_def {G : SimpleGraph U} (H : G.Subgraph) :
    peelingMeasure H = H.verts.ncard + H.edgeSet.ncard := rfl

/-- The peeling measure of any subgraph of `G` is at most `|V| + |E|`. -/
theorem peelingMeasure_le {G : SimpleGraph U} [DecidableRel G.Adj] (H : G.Subgraph) :
    peelingMeasure H ≤ Fintype.card U + G.edgeFinset.card := by
  rw [peelingMeasure_def]
  have hv : H.verts.ncard ≤ Fintype.card U := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ H.verts) (Set.toFinite _)
  have he : H.edgeSet.ncard ≤ G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)
  exact Nat.add_le_add hv he

/-- Every `PeelingStep` strictly decreases `peelingMeasure`. -/
theorem peelingMeasure_lt_of_peelingStep {G : SimpleGraph U} {q : ℕ} {H H' : G.Subgraph}
    (hstep : PeelingStep G q H H') : peelingMeasure H' < peelingMeasure H := by
  rw [peelingMeasure_def, peelingMeasure_def]
  cases hstep with
  | delVert i hi _ =>
    have hv_ssub : (H.deleteVerts {i}).verts ⊂ H.verts := by
      refine ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩
      have hmem := hsub hi
      simp at hmem
    have hv_lt : (H.deleteVerts {i}).verts.ncard < H.verts.ncard :=
      Set.ncard_lt_ncard hv_ssub (Set.toFinite _)
    have he_sub : (H.deleteVerts {i}).edgeSet ⊆ H.edgeSet :=
      SimpleGraph.Subgraph.edgeSet_mono SimpleGraph.Subgraph.deleteVerts_le
    have he_le : (H.deleteVerts {i}).edgeSet.ncard ≤ H.edgeSet.ncard :=
      Set.ncard_le_ncard he_sub (Set.toFinite _)
    omega
  | delEdge i j hadj _ =>
    have hv_eq : (H.deleteEdges {s(i, j)}).verts = H.verts := rfl
    have he_ssub : (H.deleteEdges {s(i, j)}).edgeSet ⊂ H.edgeSet := by
      refine ⟨SimpleGraph.Subgraph.edgeSet_mono (SimpleGraph.Subgraph.deleteEdges_le _),
        fun hsub ↦ ?_⟩
      have hmem : s(i, j) ∈ (H.deleteEdges {s(i, j)}).edgeSet :=
        hsub (SimpleGraph.Subgraph.mem_edgeSet.mpr hadj)
      simp at hmem
    have he_lt : (H.deleteEdges {s(i, j)}).edgeSet.ncard < H.edgeSet.ncard :=
      Set.ncard_lt_ncard he_ssub (Set.toFinite _)
    rw [hv_eq]
    omega

/-- Deterministic transition function implementing one iteration of Algorithm `Alg:GR`
(lines 4–9): delete a vertex of degree `< q - 1` if one exists, otherwise delete an edge with
`< q - 2` common neighbors if one exists, otherwise return `H`. -/
noncomputable def algGRStep (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) : G.Subgraph := by
  classical
  exact if h : ∃ i ∈ H.verts, H.degree i < q - 1 then
    H.deleteVerts {h.choose}
  else if h' :
      ∃ p : U × U, H.Adj p.1 p.2 ∧ (H.neighborSet p.1 ∩ H.neighborSet p.2).ncard < q - 2 then
    H.deleteEdges {s(h'.choose.1, h'.choose.2)}
  else H

/-- If `H` is not peeling-terminal, then `algGRStep G q H` performs a valid `PeelingStep`. -/
theorem peelingStep_algGRStep_of_not_terminal {G : SimpleGraph U} {q : ℕ} {H : G.Subgraph}
    (hnt : ¬ IsPeelingTerminal G q H) : PeelingStep G q H (algGRStep G q H) := by
  classical
  unfold algGRStep
  by_cases hv : ∃ i ∈ H.verts, H.degree i < q - 1
  · rw [dite_eq_left_of_eq_true (eq_true hv)]
    exact PeelingStep.delVert' H hv.choose hv.choose_spec.1 hv.choose_spec.2
  · rw [dite_eq_right_of_eq_false (eq_false hv)]
    have he : ∃ p : U × U,
        H.Adj p.1 p.2 ∧ (H.neighborSet p.1 ∩ H.neighborSet p.2).ncard < q - 2 := by
      by_contra! hno
      apply hnt
      rw [isPeelingTerminal_iff_isQTrussSubgraph, isQTrussSubgraph_iff]
      refine ⟨fun i hi ↦ ?_, fun i j hij ↦ hno ⟨i, j⟩ hij⟩
      by_contra! hlt
      rw [Set.ncard_eq_toFinset_card',
        SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree] at hlt
      exact hv ⟨i, hi, hlt⟩
    rw [dite_eq_left_of_eq_true (eq_true he)]
    exact PeelingStep.delEdge H he.choose.1 he.choose.2 he.choose_spec.1 he.choose_spec.2

/-- If `H` is peeling-terminal, then `algGRStep G q H = H`. -/
theorem algGRStep_eq_self_of_terminal {G : SimpleGraph U} {q : ℕ} {H : G.Subgraph}
    (hterm : IsPeelingTerminal G q H) : algGRStep G q H = H := by
  classical
  have htruss := (isPeelingTerminal_iff_isQTrussSubgraph.mp hterm)
  rw [isQTrussSubgraph_iff] at htruss
  unfold algGRStep
  have hv : ¬ ∃ i ∈ H.verts, H.degree i < q - 1 := by
    rintro ⟨i, hi, hlt⟩
    have h1 := htruss.1 i hi
    rw [Set.ncard_eq_toFinset_card',
      SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree] at h1
    omega
  have he : ¬ ∃ p : U × U,
      H.Adj p.1 p.2 ∧ (H.neighborSet p.1 ∩ H.neighborSet p.2).ncard < q - 2 := by
    rintro ⟨⟨i, j⟩, hij, hlt⟩
    have h1 := htruss.2 i j hij
    dsimp only at hlt
    omega
  rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false he)]

/-- Well-founded recursive execution of Algorithm `Alg:GR` starting from a subgraph `H`. -/
noncomputable def algGRRun (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) : G.Subgraph := by
  classical
  exact if h : IsPeelingTerminal G q H then H else algGRRun G q (algGRStep G q H)
termination_by peelingMeasure H
decreasing_by
  exact peelingMeasure_lt_of_peelingStep (peelingStep_algGRStep_of_not_terminal h)

/-- `algGRRun G q H` always produces a peeling-terminal subgraph. -/
theorem algGRRun_isPeelingTerminal (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) :
    IsPeelingTerminal G q (algGRRun G q H) := by
  classical
  unfold algGRRun
  split_ifs with h
  · exact h
  · exact algGRRun_isPeelingTerminal G q (algGRStep G q H)
termination_by peelingMeasure H
decreasing_by
  exact peelingMeasure_lt_of_peelingStep (peelingStep_algGRStep_of_not_terminal h)

/-- `algGRRun G q H` is reached from `H` by a finite sequence of `PeelingStep` transitions. -/
theorem reflTransGen_peelingStep_algGRRun (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) :
    Relation.ReflTransGen (PeelingStep G q) H (algGRRun G q H) := by
  classical
  unfold algGRRun
  split_ifs with h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.head (peelingStep_algGRStep_of_not_terminal h)
      (reflTransGen_peelingStep_algGRRun G q (algGRStep G q H))
termination_by peelingMeasure H
decreasing_by
  exact peelingMeasure_lt_of_peelingStep (peelingStep_algGRStep_of_not_terminal h)

/-- Termination bound for `Alg:GR`: from any subgraph `H`, iterating `algGRStep` reaches a
peeling-terminal subgraph in at most `peelingMeasure H ≤ |V| + |E|` steps. -/
theorem exists_peelingTerminal_of_le (G : SimpleGraph U) (q : ℕ) (H : G.Subgraph) :
    ∃ n ≤ peelingMeasure H,
      IsPeelingTerminal G q ((algGRStep G q)^[n] H) ∧
        Relation.ReflTransGen (PeelingStep G q) H ((algGRStep G q)^[n] H) := by
  suffices h : ∀ m : ℕ, ∀ H : G.Subgraph, peelingMeasure H ≤ m →
      ∃ n ≤ peelingMeasure H,
        IsPeelingTerminal G q ((algGRStep G q)^[n] H) ∧
          Relation.ReflTransGen (PeelingStep G q) H ((algGRStep G q)^[n] H) from
    h (peelingMeasure H) H le_rfl
  intro m
  induction m with
  | zero =>
    intro H hm
    by_cases hterm : IsPeelingTerminal G q H
    · exact ⟨0, Nat.zero_le _, hterm, Relation.ReflTransGen.refl⟩
    · have hlt := peelingMeasure_lt_of_peelingStep (peelingStep_algGRStep_of_not_terminal hterm)
      omega
  | succ m ih =>
    intro H hm
    by_cases hterm : IsPeelingTerminal G q H
    · exact ⟨0, Nat.zero_le _, hterm, Relation.ReflTransGen.refl⟩
    · have hstep := peelingStep_algGRStep_of_not_terminal hterm
      have hlt := peelingMeasure_lt_of_peelingStep hstep
      obtain ⟨n, hn, hterm', hrtc⟩ := ih (algGRStep G q H) (by omega)
      refine ⟨n + 1, by omega, ?_, ?_⟩
      · simpa [Function.iterate_succ_apply] using hterm'
      · simpa [Function.iterate_succ_apply] using Relation.ReflTransGen.head hstep hrtc

/-- A single `PeelingStep` never removes any vertex or edge of a $q$-truss subgraph `J ≤ H`. -/
theorem le_of_peelingStep {G : SimpleGraph U} {q : ℕ} {J H H' : G.Subgraph}
    (hJ : IsQTrussSubgraph G q J) (hle : J ≤ H) (hstep : PeelingStep G q H H') : J ≤ H' := by
  classical
  cases hstep with
  | delVert i hi hlt =>
    have hi_not : i ∉ J.verts := by
      intro hiJ
      have hdegJ : q - 1 ≤ J.degree i := (isQTrussSubgraph_iff_degree.mp hJ).1 i hiJ
      have hdeg_le : J.degree i ≤ H.degree i := SimpleGraph.Subgraph.degree_le' J H hle i
      have hlt' : H.degree i < q - 1 := by convert hlt
      omega
    refine ⟨fun u hu ↦ ⟨hle.1 hu, fun hui ↦ hi_not (hui ▸ hu)⟩, fun u v huv ↦ ?_⟩
    rw [SimpleGraph.Subgraph.deleteVerts_adj]
    exact ⟨hle.1 (J.edge_vert huv), fun hui ↦ hi_not (hui ▸ J.edge_vert huv),
      hle.1 (J.edge_vert huv.symm), fun hvi ↦ hi_not (hvi ▸ J.edge_vert huv.symm), hle.2 huv⟩
  | delEdge i j hadj hlt =>
    have hnot_adj : ¬ J.Adj i j := by
      intro hij
      have hcnJ : q - 2 ≤ (J.neighborSet i ∩ J.neighborSet j).ncard :=
        (isQTrussSubgraph_iff.mp hJ).2 i j hij
      have hsub : J.neighborSet i ∩ J.neighborSet j ⊆ H.neighborSet i ∩ H.neighborSet j :=
        Set.inter_subset_inter (SimpleGraph.Subgraph.neighborSet_subset_of_subgraph hle i)
          (SimpleGraph.Subgraph.neighborSet_subset_of_subgraph hle j)
      have hcn_le : (J.neighborSet i ∩ J.neighborSet j).ncard ≤
          (H.neighborSet i ∩ H.neighborSet j).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    refine ⟨hle.1, fun u v huv ↦ ?_⟩
    rw [SimpleGraph.Subgraph.deleteEdges_adj]
    refine ⟨hle.2 huv, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_adj huv
    · exact hnot_adj huv.symm

/-- Any sequence of `PeelingStep` transitions preserves every $q$-truss subgraph `J ≤ H`. -/
theorem le_of_reflTransGen_peelingStep {G : SimpleGraph U} {q : ℕ} {J H H' : G.Subgraph}
    (hJ : IsQTrussSubgraph G q J) (hle : J ≤ H)
    (hrtc : Relation.ReflTransGen (PeelingStep G q) H H') : J ≤ H' := by
  induction hrtc with
  | refl => exact hle
  | tail _ hstep ih => exact le_of_peelingStep hJ ih hstep

/-- Every valid peeling sequence from `⊤` preserves `qTruss G q`. -/
theorem qTruss_le_of_reflTransGen {G : SimpleGraph U} {q : ℕ} {H' : G.Subgraph}
    (hrtc : Relation.ReflTransGen (PeelingStep G q) ⊤ H') : qTruss G q ≤ H' :=
  le_of_reflTransGen_peelingStep (isQTrussSubgraph_qTruss G q) le_top hrtc

/-- Every valid peeling sequence from `⊤` (`q ≥ 2`) preserves every clique `C` of `G` with
`q ≤ C.card`. -/
theorem cliqueSubgraph_le_of_reflTransGen {G : SimpleGraph U} {q : ℕ} (hq : 2 ≤ q)
    {C : Finset U} (hC : G.IsClique (C : Set U)) (hcard : q ≤ C.card) {H' : G.Subgraph}
    (hrtc : Relation.ReflTransGen (PeelingStep G q) ⊤ H') : cliqueSubgraph G C ≤ H' :=
  (cliqueSubgraph_le_qTruss hq hC hcard).trans (qTruss_le_of_reflTransGen hrtc)

/-- **Validity, order-independence, and uniqueness (`\label{prop:peeling}`)**: any peeling-terminal
subgraph `H'` reachable from `⊤` by `PeelingStep` transitions is equal to `qTruss G q`. -/
theorem eq_qTruss_of_reflTransGen_of_terminal {G : SimpleGraph U} {q : ℕ} {H' : G.Subgraph}
    (hrtc : Relation.ReflTransGen (PeelingStep G q) ⊤ H') (hterm : IsPeelingTerminal G q H') :
    H' = qTruss G q :=
  le_antisymm
    (le_qTruss_of_isQTrussSubgraph (isPeelingTerminal_iff_isQTrussSubgraph.mp hterm))
    (qTruss_le_of_reflTransGen hrtc)

/-- Running Algorithm `Alg:GR` from `⊤` produces `qTruss G q`. -/
theorem algGRRun_top_eq_qTruss (G : SimpleGraph U) (q : ℕ) :
    algGRRun G q (⊤ : G.Subgraph) = qTruss G q :=
  eq_qTruss_of_reflTransGen_of_terminal (reflTransGen_peelingStep_algGRRun G q ⊤)
    (algGRRun_isPeelingTerminal G q ⊤)

/-- Antitonicity in the target clique size (`main.tex:235`): for `q ≤ q'` (in particular for
`2 ≤ q ≤ q'`), `qTruss G q' ≤ qTruss G q`. -/
theorem qTruss_anti {G : SimpleGraph U} {q q' : ℕ} (hqq : q ≤ q') :
    qTruss G q' ≤ qTruss G q := by
  apply le_qTruss_of_isQTrussSubgraph
  have htruss := (isQTrussSubgraph_iff.mp (isQTrussSubgraph_qTruss G q'))
  rw [isQTrussSubgraph_iff]
  refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_⟩
  · exact le_trans (Nat.sub_le_sub_right hqq 1) (htruss.1 i hi)
  · exact le_trans (Nat.sub_le_sub_right hqq 2) (htruss.2 i j hij)

end Peeling

section NonemptyRemark

/-- Remark (`main.tex:197`): when `q = 1`, no reduction is needed because every nonempty graph
contains a one-vertex clique. -/
theorem exists_isNClique_one_of_nonempty {U : Type*} [Nonempty U] (G : SimpleGraph U) :
    ∃ C : Finset U, G.IsNClique 1 C :=
  let ⟨u⟩ := ‹Nonempty U›
  ⟨{u}, by simp⟩

end NonemptyRemark

/-! ### 3. Concrete Witnesses (`fig:E1` and Bridge Non-Inducedness) -/

section ConcreteWitnesses

private lemma delVert_ncard {U : Type*} [Fintype U] {G : SimpleGraph U} {q : ℕ}
    (H : G.Subgraph) (i : U) (hi : i ∈ H.verts) (hdeg : (H.neighborSet i).ncard < q - 1) :
    PeelingStep G q H (H.deleteVerts {i}) := by
  classical
  rw [Set.ncard_eq_toFinset_card',
    SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree] at hdeg
  exact PeelingStep.delVert' H i hi hdeg

/-- Decidable Boolean adjacency predicate for the Figure 1 (`\label{fig:E1}`) witness graph. -/
def figE1AdjBool (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) ||
  (u == 1 && v == 4) || (u == 4 && v == 1) ||
  (u == 2 && v == 4) || (u == 4 && v == 2) ||
  (u == 0 && v == 5) || (u == 5 && v == 0) ||
  (u == 2 && v == 5) || (u == 5 && v == 2)

/-- The 6-vertex graph of Figure 1 (`\label{fig:E1}`), with 0-indexed vertices `0..5`
representing vertices `1..6`: central triangle `0-1-2` and degree-2 caps `3 ~ {0,1}`,
`4 ~ {1,2}`, `5 ~ {0,2}`. -/
def figE1Graph : SimpleGraph (Fin 6) where
  Adj u v := figE1AdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFigE1GraphAdj : DecidableRel figE1Graph.Adj :=
  fun u v ↦ Bool.decEq (figE1AdjBool u v) true

/-- The fractional LP solution displayed in Figure 1 (`\label{fig:E1}`), ordered `0..5` for
vertices `1..6`: `(32/33, 28/33, 28/33, 20/33, 4/33, 20/33)`. -/
noncomputable def figE1Y : Fin 6 → ℝ :=
  ![32 / 33, 28 / 33, 28 / 33, 20 / 33, 4 / 33, 20 / 33]

/-- `figE1Graph` has clique number `3`: `{0, 1, 2}` is a `3`-clique and `figE1Graph` is
`4`-clique-free. -/
theorem figE1Graph_cliqueNum :
    figE1Graph.IsNClique 3 {0, 1, 2} ∧ figE1Graph.CliqueFree 4 ∧ figE1Graph.cliqueNum = 3 := by
  have htri : figE1Graph.IsNClique 3 {0, 1, 2} := by
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | decide
  have hfree : figE1Graph.CliqueFree 4 := by
    intro S hS
    rcases hS with ⟨hcl, hcard⟩
    have h4 : ∀ a b c d : Fin 6,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          ¬ (figE1Graph.Adj a b ∧ figE1Graph.Adj a c ∧ figE1Graph.Adj a d ∧
              figE1Graph.Adj b c ∧ figE1Graph.Adj b d ∧ figE1Graph.Adj c d) := by
      decide
    have hle : 4 ≤ S.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hS1 : 3 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have hS2 : 2 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    have hS3 : 1 ≤ (((S.erase a).erase b).erase c).card := by
      rw [Finset.card_erase_of_mem hc]; omega
    obtain ⟨d, hd⟩ :=
      Finset.card_pos.mp (by omega : 0 < (((S.erase a).erase b).erase c).card)
    simp only [Finset.mem_erase, ne_eq] at hb hc hd
    exact h4 a b c d (Ne.symm hb.1) (Ne.symm hc.2.1) (Ne.symm hd.2.2.1)
      (Ne.symm hc.1) (Ne.symm hd.2.1) (Ne.symm hd.1)
      ⟨hcl ha hb.2 (Ne.symm hb.1), hcl ha hc.2.2 (Ne.symm hc.2.1),
        hcl ha hd.2.2.2 (Ne.symm hd.2.2.1), hcl hb.2 hc.2.2 (Ne.symm hc.1),
        hcl hb.2 hd.2.2.2 (Ne.symm hd.2.1), hcl hc.2.2 hd.2.2.2 (Ne.symm hd.1)⟩
  have hω : figE1Graph.cliqueNum = 3 := by
    apply le_antisymm
    · by_contra! hgt
      obtain ⟨C, hC⟩ := figE1Graph.exists_isNClique_cliqueNum
      have h4 : 4 ≤ C.card := by rw [hC.card_eq]; omega
      obtain ⟨t, htC, ht4⟩ := Finset.exists_subset_card_eq h4
      exact hfree t ⟨hC.isClique.subset (Finset.coe_subset.mpr htC), ht4⟩
    · exact htri.card_eq ▸ htri.isClique.card_le_cliqueNum
  exact ⟨htri, hfree, hω⟩

/-- The fractional solution `(figE1Y, 1)` is LP-feasible and LP-optimal with objective value `4`
at `q = 4` (`fig:E1`). -/
theorem figE1Y_lp_optimal :
    FixedSizeLPFeasible figE1Graph 4 figE1Y 1 ∧
      fixedSizeObj figE1Y = 4 ∧
      (∀ y z, FixedSizeLPFeasible figE1Graph 4 y z → fixedSizeObj y ≤ 4) := by
  refine ⟨⟨fun i ↦ ?_, ?_, fun i ↦ ?_, ⟨zero_le_one, le_rfl⟩⟩, ?_,
    fun y z hyz ↦ ?_⟩
  · have hnb : ∀ j : Fin 6, (figE1Graph.neighborFinset j).sum figE1Y =
        ∑ k : Fin 6, if figE1Graph.Adj j k then figE1Y k else 0 := fun j ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [hnb i]
    fin_cases i <;> simp only [figE1Y, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, figE1Graph, figE1AdjBool] <;> norm_num
  · simp only [figE1Y, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · fin_cases i <;> simp only [figE1Y] <;> norm_num
  · simp only [fixedSizeObj_def, figE1Y, Fin.sum_univ_six, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [fixedSizeObj_def, hyz.2.1]
    have hz1 : z ≤ 1 := hyz.2.2.2.2
    norm_num
    nlinarith

/-- In Figure 1 (`main.tex:331-332`), vertices `3` and `4` (0-indexed `2` and `3`) are nonadjacent
and satisfy `figE1Y 2 + figE1Y 3 > 1`. -/
theorem figE1Y_anticlique_violation :
    ¬ figE1Graph.Adj 2 3 ∧ (1 : ℝ) < figE1Y 2 + figE1Y 3 := by
  refine ⟨by decide, ?_⟩
  simp only [figE1Y, Matrix.cons_val]
  norm_num

/-- Explicit 6-step vertex-peeling trace on `figE1Graph` at `q = 4`: vertices `3, 4, 5` (1-based
`4, 5, 6`) have degree `2 < 3` and are deleted first; the remaining triangle `{0, 1, 2}` then has
degree `2 < 3` at each vertex and peels to `⊥`. -/
theorem figE1_peeling_trace :
    Relation.ReflTransGen (PeelingStep figE1Graph 4) ⊤ ⊥ := by
  let H₀ : figE1Graph.Subgraph := ⊤
  let H₁ : figE1Graph.Subgraph := H₀.deleteVerts {3}
  let H₂ : figE1Graph.Subgraph := H₁.deleteVerts {4}
  let H₃ : figE1Graph.Subgraph := H₂.deleteVerts {5}
  let H₄ : figE1Graph.Subgraph := H₃.deleteVerts {0}
  let H₅ : figE1Graph.Subgraph := H₄.deleteVerts {1}
  let H₆ : figE1Graph.Subgraph := H₅.deleteVerts {2}
  have h01 : PeelingStep figE1Graph 4 H₀ H₁ := by
    refine delVert_ncard H₀ 3 (by simp [H₀]) ?_
    have hset : H₀.neighborSet 3 = {0, 1} := by
      ext x
      simp only [SimpleGraph.Subgraph.mem_neighborSet, H₀, SimpleGraph.Subgraph.top_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases x <;> decide
    rw [hset, Set.ncard_pair (by decide)]
    decide
  have h12 : PeelingStep figE1Graph 4 H₁ H₂ := by
    refine delVert_ncard H₁ 4 (by simp [H₁, H₀]) ?_
    have hset : H₁.neighborSet 4 = {1, 2} := by
      ext x
      simp only [SimpleGraph.Subgraph.mem_neighborSet, H₁, H₀,
        SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.verts_top,
        SimpleGraph.Subgraph.top_adj, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_insert_iff]
      fin_cases x <;> decide
    rw [hset, Set.ncard_pair (by decide)]
    decide
  have h23 : PeelingStep figE1Graph 4 H₂ H₃ := by
    refine delVert_ncard H₂ 5 (by simp [H₂, H₁, H₀]) ?_
    have hset : H₂.neighborSet 5 = {0, 2} := by
      ext x
      simp only [SimpleGraph.Subgraph.mem_neighborSet, H₂, H₁, H₀,
        SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.deleteVerts_verts,
        SimpleGraph.Subgraph.verts_top, SimpleGraph.Subgraph.top_adj, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_insert_iff]
      fin_cases x <;> decide
    rw [hset, Set.ncard_pair (by decide)]
    decide
  have h34 : PeelingStep figE1Graph 4 H₃ H₄ := by
    refine delVert_ncard H₃ 0 (by simp [H₃, H₂, H₁, H₀]) ?_
    have hset : H₃.neighborSet 0 = {1, 2} := by
      ext x
      simp only [SimpleGraph.Subgraph.mem_neighborSet, H₃, H₂, H₁, H₀,
        SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.deleteVerts_verts,
        SimpleGraph.Subgraph.verts_top, SimpleGraph.Subgraph.top_adj, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_insert_iff]
      fin_cases x <;> decide
    rw [hset, Set.ncard_pair (by decide)]
    decide
  have h45 : PeelingStep figE1Graph 4 H₄ H₅ := by
    refine delVert_ncard H₄ 1 (by simp [H₄, H₃, H₂, H₁, H₀]) ?_
    have hset : H₄.neighborSet 1 = {2} := by
      ext x
      simp only [SimpleGraph.Subgraph.mem_neighborSet, H₄, H₃, H₂, H₁, H₀,
        SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.deleteVerts_verts,
        SimpleGraph.Subgraph.verts_top, SimpleGraph.Subgraph.top_adj, Set.mem_sdiff,
        Set.mem_singleton_iff]
      fin_cases x <;> decide
    rw [hset, Set.ncard_singleton]
    decide
  have h56 : PeelingStep figE1Graph 4 H₅ H₆ := by
    refine delVert_ncard H₅ 2 (by simp [H₅, H₄, H₃, H₂, H₁, H₀]) ?_
    have hset : H₅.neighborSet 2 = ∅ := by
      ext x
      simp only [SimpleGraph.Subgraph.mem_neighborSet, H₅, H₄, H₃, H₂, H₁, H₀,
        SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.deleteVerts_verts,
        SimpleGraph.Subgraph.verts_top, SimpleGraph.Subgraph.top_adj, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      fin_cases x <;> decide
    rw [hset, Set.ncard_empty]
    decide
  have hbot : H₆ = ⊥ := by
    ext x y
    · fin_cases x <;> simp [H₆, H₅, H₄, H₃, H₂, H₁, H₀]
    · fin_cases x <;> fin_cases y <;> simp [H₆, H₅, H₄, H₃, H₂, H₁, H₀]
  rw [← hbot]
  exact Relation.ReflTransGen.head h01
    (Relation.ReflTransGen.head h12
      (Relation.ReflTransGen.head h23
        (Relation.ReflTransGen.head h34
          (Relation.ReflTransGen.head h45
            (Relation.ReflTransGen.head h56 Relation.ReflTransGen.refl)))))

/-- For `figE1Graph` at `q = 4`, `qTruss figE1Graph 4 = ⊥`. -/
theorem qTruss_figE1Graph_four : qTruss figE1Graph 4 = ⊥ :=
  (eq_qTruss_of_reflTransGen_of_terminal figE1_peeling_trace
    (isPeelingTerminal_iff_isQTrussSubgraph.mpr (isQTrussSubgraph_bot figE1Graph 4))).symm

/-- Decidable Boolean adjacency predicate for the two-triangles-with-bridge witness graph. -/
def twoTrianglesBridgeBool (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) ||
  (u == 3 && v == 5) || (u == 5 && v == 3) ||
  (u == 2 && v == 3) || (u == 3 && v == 2)

/-- Two disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the bridge `{2, 3}`
(`main.tex:285-286`). -/
def twoTrianglesBridge : SimpleGraph (Fin 6) where
  Adj u v := twoTrianglesBridgeBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelTwoTrianglesBridgeAdj : DecidableRel twoTrianglesBridge.Adj :=
  fun u v ↦ Bool.decEq (twoTrianglesBridgeBool u v) true

/-- Bridge non-inducedness witness (`main.tex:282-286`): at `q = 3`, `qTruss twoTrianglesBridge 3`
retains all 6 vertices, deletes the bridge `{2, 3}`, is not an induced subgraph, `{2, 3}` is a
`2`-clique in `twoTrianglesBridge`, and `y 2 + y 3 ≤ 1` is valid for every mixed-binary
feasible solution on the reduced graph `(qTruss twoTrianglesBridge 3).spanningCoe`. -/
theorem twoTrianglesBridge_qTruss_witness :
    let H₃ := qTruss twoTrianglesBridge 3
    H₃.verts = Set.univ ∧
      ¬ H₃.Adj 2 3 ∧
      ¬ H₃.IsInduced ∧
      twoTrianglesBridge.IsNClique 2 {2, 3} ∧
      (∀ (y : Fin 6 → ℝ) (z : ℝ),
        (by classical exact FixedSizeIntFeasible H₃.spanningCoe 3 y z) →
          y 2 + y 3 ≤ 1) := by
  let T : twoTrianglesBridge.Subgraph := (⊤ : twoTrianglesBridge.Subgraph).deleteEdges {s(2, 3)}
  have hstep : PeelingStep twoTrianglesBridge 3 ⊤ T := by
    refine PeelingStep.delEdge ⊤ 2 3 (SimpleGraph.Subgraph.top_adj.mpr (by decide)) ?_
    have hcn : (⊤ : twoTrianglesBridge.Subgraph).neighborSet 2 ∩
        (⊤ : twoTrianglesBridge.Subgraph).neighborSet 3 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
        SimpleGraph.Subgraph.top_adj, Set.mem_empty_iff_false, iff_false]
      fin_cases x <;> decide
    rw [hcn, Set.ncard_empty]
    decide
  have hT_truss : IsQTrussSubgraph twoTrianglesBridge 3 T := by
    rw [isQTrussSubgraph_iff]
    refine ⟨fun i _ ↦ ?_, fun i j hij ↦ ?_⟩
    · have hpair : ∀ (a b : Fin 6), a ≠ b → ({a, b} : Set (Fin 6)) ⊆ T.neighborSet i →
          2 ≤ (T.neighborSet i).ncard := fun a b hab hsub ↦ by
        have h2 : ({a, b} : Set (Fin 6)).ncard = 2 := Set.ncard_pair hab
        exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      fin_cases i
      · refine hpair 1 2 (by decide) fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          simp only [T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff] <;> decide
      · refine hpair 0 2 (by decide) fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          simp only [T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff] <;> decide
      · refine hpair 0 1 (by decide) fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          simp only [T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff] <;> decide
      · refine hpair 4 5 (by decide) fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          simp only [T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff] <;> decide
      · refine hpair 3 5 (by decide) fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          simp only [T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff] <;> decide
      · refine hpair 3 4 (by decide) fun x hx ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          simp only [T, SimpleGraph.Subgraph.mem_neighborSet,
            SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
            Set.mem_singleton_iff, Sym2.eq_iff] <;> decide
    · simp only [T, SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
        Set.mem_singleton_iff, Sym2.eq_iff] at hij
      have hne1 : ∃ k : Fin 6, k ∈ T.neighborSet i ∩ T.neighborSet j := by
        fin_cases i <;> fin_cases j <;>
          first
          | exact False.elim (by revert hij; decide)
          | exact ⟨0, by simp only [T, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
              SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]; decide⟩
          | exact ⟨1, by simp only [T, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
              SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]; decide⟩
          | exact ⟨2, by simp only [T, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
              SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]; decide⟩
          | exact ⟨3, by simp only [T, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
              SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]; decide⟩
          | exact ⟨4, by simp only [T, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
              SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]; decide⟩
          | exact ⟨5, by simp only [T, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet,
              SimpleGraph.Subgraph.deleteEdges_adj, SimpleGraph.Subgraph.top_adj,
              Set.mem_singleton_iff, Sym2.eq_iff]; decide⟩
      exact (Set.ncard_pos (Set.toFinite _)).mpr hne1
  have hT_eq : qTruss twoTrianglesBridge 3 = T :=
    (eq_qTruss_of_reflTransGen_of_terminal (Relation.ReflTransGen.single hstep)
      (isPeelingTerminal_iff_isQTrussSubgraph.mpr hT_truss)).symm
  dsimp only
  rw [hT_eq]
  refine ⟨rfl, ?_, ?_, ?_, fun y z hfeas ↦ ?_⟩
  · simp [T]
  · intro hind
    have h23 : T.Adj 2 3 := hind (Set.mem_univ 2) (Set.mem_univ 3) (by decide)
    simp [T] at h23
  · refine ⟨fun u hu v hv huv ↦ ?_, by decide⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · decide
    · decide
    · exact absurd rfl huv
  · classical
    have hfeas' : FixedSizeIntFeasible T.spanningCoe 3 y z := by convert hfeas
    rw [fixedSizeIntFeasible_iff (by omega : 1 ≤ 3)] at hfeas'
    rcases hfeas' with ⟨rfl, _⟩ | ⟨C, hC, rfl, _⟩
    · norm_num
    · have hnot_both : ¬ ((2 : Fin 6) ∈ C ∧ (3 : Fin 6) ∈ C) := by
        rintro ⟨h2, h3⟩
        have hadj : T.spanningCoe.Adj 2 3 :=
          hC.isClique (Finset.mem_coe.mpr h2) (Finset.mem_coe.mpr h3) (by decide)
        simp [T] at hadj
      by_cases h2 : (2 : Fin 6) ∈ C <;> by_cases h3 : (3 : Fin 6) ∈ C
      · exact absurd ⟨h2, h3⟩ hnot_both
      · simp [h2, h3]
      · simp [h2, h3]
      · simp [h2, h3]

end ConcreteWitnesses

end Arxiv261120957
