module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2608_14839.TreeFlow

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# The $(\mu, \nu)$-Tree Polytope, Extreme Points, and Fibers

This module defines the $(\mu, \nu)$-tree polytope
$\mathcal{K}(\mu, \nu) = \mathrm{conv}\{\mathsf{k}[T] : T \in \mathcal{T}(G)\}$
in $\mathbb{R}^{E'}$,
proves that it is a finite-dimensional convex polytope of $(\mu, \nu)$-feasible flows, establishes
linear injectivity of the bi-oriented incidence operator on oriented forests, and proves the
complete characterization of the vertices (extreme points), forest supports, and tree fibers of
$\mathcal{K}(\mu, \nu)$.

## Main declarations

- `Papers.arxiv_2608_14839.flowPolytope`: the $(\mu, \nu)$-tree polytope $\mathcal{K}(\mu, \nu)$.
- `Papers.arxiv_2608_14839.nonempty_spanningTree`,
  `Papers.arxiv_2608_14839.isPolytope_flowPolytope`,
  `Papers.arxiv_2608_14839.nonempty_flowPolytope`,
  `Papers.arxiv_2608_14839.isFeasibleFlow_of_mem_flowPolytope`,
  `Papers.arxiv_2608_14839.sum_ge_graphTransportDist_of_mem_flowPolytope`: spanning-tree
  existence, polytope structure, feasibility, and transport lower bound on $\mathcal{K}(\mu, \nu)$.
- `Papers.arxiv_2608_14839.IsOrientedForest`,
  `Papers.arxiv_2608_14839.eq_zero_of_biOrientedIncidence_eq_zero_of_isOrientedForest`:
  injectivity of $B$ restricted to any oriented forest.
- `Papers.arxiv_2608_14839.canonicalTreeFlow_mem_extremePoints`,
  `Papers.arxiv_2608_14839.extremePoints_flowPolytope_eq_range`: bijection between extreme
  points of $\mathcal{K}(\mu, \nu)$ and embedded spanning tree flows.
- `Papers.arxiv_2608_14839.flowSupportEdges`,
  `Papers.arxiv_2608_14839.isAcyclic_flowSupportEdges_of_mem_extremePoints`,
  `Papers.arxiv_2608_14839.fiber_canonicalTreeFlow_eq`: acyclicity of vertex supports and
  characterization of fibers $\mathsf{k}^{-1}[K] = \{S \in \mathcal{T}(G) : F \subseteq S\}$.

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839`):
  - `\label{def:flow-polytope}`: `flowPolytope`, `isPolytope_flowPolytope`, `nonempty_flowPolytope`.
  - `\label{prop:vertices-of-polytope}`(i): `canonicalTreeFlow_mem_extremePoints`.
  - `\label{prop:vertices-of-polytope}`(ii): `extremePoints_flowPolytope_eq_range`,
    `flowSupportEdges`, `isAcyclic_flowSupportEdges_of_mem_extremePoints`,
    `fiber_canonicalTreeFlow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Convex Filter MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

/-! ### 1. Definition and Basic Properties of the $(\mu, \nu)$-Tree Polytope -/

section SpanningTreeExistence

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- Every finite connected simple graph admits at least one spanning tree. -/
theorem nonempty_spanningTree (hconn : G.Connected) : Nonempty (SpanningTree G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨H, hHle, hHtree⟩ := hconn.exists_spanning_tree
  have hST : G.IsSpanningTree H.edgeFinset := by
    have hcoe : (H.edgeFinset : Set (Sym2 V)) = H.edgeSet := H.coe_edgeFinset
    rw [SimpleGraph.isSpanningTree_iff, hcoe, H.fromEdgeSet_edgeSet]
    exact ⟨edgeSet_mono hHle, hHtree⟩
  exact ⟨⟨H.edgeFinset, hST⟩⟩

end SpanningTreeExistence

section FlowPolytopeDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The **$(\mu, \nu)$-tree polytope** `K(μ, ν) := conv {k[T] : T ∈ T(G)}` in `G.Dart → ℝ`. -/
noncomputable def flowPolytope (μ ν : V → ℝ) : Set (G.Dart → ℝ) :=
  convexHull ℝ (Set.range (canonicalTreeFlow G μ ν))

/-- Definitional equation for `flowPolytope`. -/
theorem flowPolytope_def (μ ν : V → ℝ) :
    flowPolytope G μ ν = convexHull ℝ (Set.range (canonicalTreeFlow G μ ν)) :=
  rfl

/-- Membership characterization for `flowPolytope`. -/
@[simp]
theorem mem_flowPolytope_iff (μ ν : V → ℝ) (K : G.Dart → ℝ) :
    K ∈ flowPolytope G μ ν ↔ K ∈ convexHull ℝ (Set.range (canonicalTreeFlow G μ ν)) :=
  Iff.rfl

/-- Every canonical spanning-tree flow `canonicalTreeFlow G μ ν T` belongs to
`flowPolytope G μ ν`. -/
theorem canonicalTreeFlow_mem_flowPolytope (μ ν : V → ℝ) (T : SpanningTree G) :
    canonicalTreeFlow G μ ν T ∈ flowPolytope G μ ν :=
  subset_convexHull ℝ _ ⟨T, rfl⟩

/-- `flowPolytope G μ ν` is convex. -/
theorem convex_flowPolytope (μ ν : V → ℝ) : Convex ℝ (flowPolytope G μ ν) :=
  convex_convexHull ℝ _

/-- `flowPolytope G μ ν` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_flowPolytope (μ ν : V → ℝ) : IsPolytope (flowPolytope G μ ν) := by
  classical
  have : Finite (SpanningTree G) := Subtype.finite
  let _ : Fintype (SpanningTree G) := Fintype.ofFinite (SpanningTree G)
  refine ⟨Finset.univ.image (canonicalTreeFlow G μ ν), ?_⟩
  rw [flowPolytope_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- When `G` is connected, `flowPolytope G μ ν` is nonempty. -/
theorem nonempty_flowPolytope (hconn : G.Connected) (μ ν : V → ℝ) :
    (flowPolytope G μ ν).Nonempty := by
  obtain ⟨T⟩ := nonempty_spanningTree G hconn
  exact ⟨canonicalTreeFlow G μ ν T, canonicalTreeFlow_mem_flowPolytope G μ ν T⟩

/-- Every point in `flowPolytope G μ ν` is a `(μ, ν)`-feasible flow on `G`. -/
theorem isFeasibleFlow_of_mem_flowPolytope {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) {K : G.Dart → ℝ}
    (hK : K ∈ flowPolytope G μ ν) :
    IsFeasibleFlow G μ ν K := by
  have hconv : Convex ℝ {J : G.Dart → ℝ | IsFeasibleFlow G μ ν J} := by
    intro J₁ hJ₁ J₂ hJ₂ a b ha hb hab
    refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hJ₁.nonneg e)) (mul_nonneg hb (hJ₂.nonneg e)), ?_⟩
    rw [map_add, map_smul, map_smul, hJ₁.incidence_eq, hJ₂.incidence_eq, ← add_smul, hab, one_smul]
  refine convexHull_min ?_ hconv hK
  rintro _ ⟨T, rfl⟩
  exact isFeasibleFlow_canonicalTreeFlow G hμ hν T

/-- Every point `K ∈ flowPolytope G μ ν` satisfies `G.graphTransportDist μ ν ≤ ∑ e, K e`. -/
theorem sum_ge_graphTransportDist_of_mem_flowPolytope [Fintype G.Dart] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) {K : G.Dart → ℝ}
    (hK : K ∈ flowPolytope G μ ν) :
    G.graphTransportDist μ ν ≤ ∑ e : G.Dart, K e :=
  graphTransportDist_le_sum_of_isFeasibleFlow G hconn hμ hν
    (isFeasibleFlow_of_mem_flowPolytope G hμ hν hK)

end FlowPolytopeDefs

/-! ### 2. Oriented Forests and Injectivity of Incidence -/

section OrientedForests

variable {V : Type*} (G : SimpleGraph V)

/-- A finite set of darts `D : Finset G.Dart` is an **oriented forest** if it never contains both
orientations of an edge (`d ∈ D → d.symm ∉ D`) and its underlying undirected edge set is acyclic. -/
def IsOrientedForest (D : Finset G.Dart) : Prop := by
  classical
  exact (∀ d ∈ D, d.symm ∉ D) ∧
    (fromEdgeSet ((D.image (fun d ↦ s(d.fst, d.snd)) : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic

/-- Definitional equation for `IsOrientedForest`. -/
theorem isOrientedForest_def [DecidableEq V] (D : Finset G.Dart) :
    IsOrientedForest G D =
      ((∀ d ∈ D, d.symm ∉ D) ∧
        (fromEdgeSet
          ((D.image (fun d ↦ s(d.fst, d.snd)) : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic) := by
  classical
  unfold IsOrientedForest
  congr!

/-- Erasing a dart from an oriented forest leaves an oriented forest. -/
theorem IsOrientedForest.erase [DecidableEq G.Dart] {D : Finset G.Dart}
    (hD : IsOrientedForest G D) (d₀ : G.Dart) :
    IsOrientedForest G (D.erase d₀) := by
  classical
  refine ⟨fun d hd hsym ↦ hD.1 d (Finset.mem_of_mem_erase hd) (Finset.mem_of_mem_erase hsym), ?_⟩
  refine hD.2.anti (fromEdgeSet_mono ?_)
  intro e he
  simp only [Finset.mem_coe, Finset.mem_image] at he ⊢
  obtain ⟨d, hd, rfl⟩ := he
  exact ⟨d, Finset.mem_of_mem_erase hd, rfl⟩

private lemma exists_unique_incident_dart_of_isOrientedForest_nonempty [Finite V]
    {D : Finset G.Dart} (hD : IsOrientedForest G D) (hDne : D.Nonempty) :
    ∃ (v : V) (d₀ : G.Dart), d₀ ∈ D ∧ (d₀.fst = v ∨ d₀.snd = v) ∧
      ∀ d ∈ D, d ≠ d₀ → d.fst ≠ v ∧ d.snd ≠ v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let F : Finset (Sym2 V) := D.image (fun d ↦ s(d.fst, d.snd))
  let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  have hF_sub : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simp only [F, Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨d, _, rfl⟩ := he
    exact G.mem_edgeSet.mpr d.adj
  have hedgeH : H.edgeSet = (F : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hF_sub he)
  obtain ⟨d₁, hd₁⟩ := hDne
  have hadj₁ : H.Adj d₁.fst d₁.snd := by
    rw [← mem_edgeSet, hedgeH]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d₁, hd₁, rfl⟩)
  let C := H.connectedComponentMk d₁.fst
  let HC : SimpleGraph C.supp := H.induce C.supp
  have hHC_conn : HC.Connected := by
    have : Nonempty C.supp := ⟨⟨d₁.fst, rfl⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hreach : H.Reachable x.1 y.1 :=
      (ConnectedComponent.exact x.2).trans (ConnectedComponent.exact y.2).symm
    obtain ⟨p⟩ := hreach
    refine ⟨p.induce C.supp fun z hz ↦ ?_⟩
    exact ConnectedComponent.eq.mpr
      ((p.takeUntil z hz).reachable.symm.trans (ConnectedComponent.exact x.2))
  have hHC_tree : HC.IsTree := ⟨hHC_conn, hD.2.induce C.supp⟩
  have hHC_nontriv : Nontrivial C.supp := by
    have hd1_in : d₁.fst ∈ C.supp := rfl
    have hd2_in : d₁.snd ∈ C.supp := ConnectedComponent.eq.mpr hadj₁.reachable.symm
    refine ⟨⟨⟨d₁.fst, hd1_in⟩, ⟨d₁.snd, hd2_in⟩, ?_⟩⟩
    intro h
    exact G.ne_of_adj d₁.adj (congrArg Subtype.val h)
  obtain ⟨u, hu_deg⟩ := hHC_tree.exists_vert_degree_one_of_nontrivial
  have hH_deg : H.degree u.1 = 1 := by
    rw [← hu_deg]
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun w hw ↦ ⟨w, ConnectedComponent.eq.mpr
        (((H.mem_neighborFinset u.1 w).mp hw).reachable.symm.trans
          (ConnectedComponent.exact u.2))⟩)
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw)
      (fun w₁ _ w₂ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨w.1, (H.mem_neighborFinset u.1 w.1).2 hw, Subtype.ext rfl⟩)
  obtain ⟨w, huw, hw_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hH_deg
  have huw_mem : s(u.1, w) ∈ F := by
    have hmem : s(u.1, w) ∈ H.edgeSet := H.mem_edgeSet.mpr huw
    rw [hedgeH] at hmem
    exact Finset.mem_coe.mp hmem
  obtain ⟨d₀, hd₀D, hd₀_edge⟩ := Finset.mem_image.mp huw_mem
  refine ⟨u.1, d₀, hd₀D, ?_, fun d hd hne ↦ ?_⟩
  · have hmem_u : u.1 ∈ s(d₀.fst, d₀.snd) := hd₀_edge.symm ▸ Sym2.mem_mk_left u.1 w
    exact (Sym2.mem_iff.mp hmem_u).imp Eq.symm Eq.symm
  · constructor
    · intro hfst
      have hadj_d : H.Adj u.1 d.snd := by
        rw [← hfst, ← mem_edgeSet, hedgeH]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
      have hsnd_eq : d.snd = w := hw_uniq d.snd hadj_d
      have hsame_edge : s(d.fst, d.snd) = s(d₀.fst, d₀.snd) := by
        rw [hfst, hsnd_eq, hd₀_edge]
      rcases Sym2.eq_iff.mp hsame_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Dart.ext d d₀ (Prod.ext h1 h2))
      · exact hD.1 d hd (by
          have hsym : d.symm = d₀ := Dart.ext d.symm d₀ (Prod.ext h2 h1)
          rwa [hsym])
    · intro hsnd
      have hadj_d : H.Adj u.1 d.fst := by
        rw [← hsnd, ← mem_edgeSet, hedgeH]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, Sym2.eq_swap⟩)
      have hfst_eq : d.fst = w := hw_uniq d.fst hadj_d
      have hsame_edge : s(d.fst, d.snd) = s(d₀.fst, d₀.snd) := by
        rw [hfst_eq, hsnd, Sym2.eq_swap, hd₀_edge]
      rcases Sym2.eq_iff.mp hsame_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Dart.ext d d₀ (Prod.ext h1 h2))
      · exact hD.1 d hd (by
          have hsym : d.symm = d₀ := Dart.ext d.symm d₀ (Prod.ext h2 h1)
          rwa [hsym])

/-- **Injectivity on oriented forests (`\label{prop:vertices-of-polytope}` proof)**: if `D` is an
oriented forest of darts in `G` and `J : G.Dart → ℝ` vanishes outside `D` with
`biOrientedIncidence G J = 0`, then `J = 0`. -/
theorem eq_zero_of_biOrientedIncidence_eq_zero_of_isOrientedForest [Fintype V] :
    ∀ (n : ℕ) {D : Finset G.Dart}, D.card = n → IsOrientedForest G D →
      ∀ {J : G.Dart → ℝ}, (∀ d : G.Dart, d ∉ D → J d = 0) →
        biOrientedIncidence G J = 0 → J = 0
  | 0, D, hcard, _, J, hsupp, _ => by
    have hDempty : D = ∅ := Finset.card_eq_zero.mp hcard
    ext d
    exact hsupp d (by simp [hDempty])
  | n + 1, D, hcard, hD, J, hsupp, hBJ => by
    classical
    let _ : Fintype G.Dart := finDart G
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, d₀, hd₀D, hv_inc, hv_uniq⟩ :=
      exists_unique_incident_dart_of_isOrientedForest_nonempty G hD hDne
    have hv_eq : biOrientedIncidence G J v = 0 := congrFun hBJ v
    rw [biOrientedIncidence_apply] at hv_eq
    have hsum_single :
        (∑ e : G.Dart, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) * J e) =
          (if d₀.fst = v then (1 : ℝ) else if d₀.snd = v then -1 else 0) * J d₀ := by
      refine Finset.sum_eq_single d₀ (fun e _ he ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ d₀)))
      by_cases heD : e ∈ D
      · obtain ⟨h1, h2⟩ := hv_uniq e heD he
        simp [h1, h2]
      · simp [hsupp e heD]
    rw [hsum_single] at hv_eq
    have hd₀_ne : d₀.fst ≠ d₀.snd := G.ne_of_adj d₀.adj
    have hcoeff_ne : (if d₀.fst = v then (1 : ℝ) else if d₀.snd = v then -1 else 0) ≠ 0 := by
      rcases hv_inc with h1 | h2
      · simp [h1]
      · have h1 : d₀.fst ≠ v := fun h ↦ hd₀_ne (h.trans h2.symm)
        simp [h1, h2]
    have hJd₀ : J d₀ = 0 := (mul_eq_zero.mp hv_eq).resolve_left hcoeff_ne
    have hcard' : (D.erase d₀).card = n := by
      rw [Finset.card_erase_of_mem hd₀D, hcard]; rfl
    refine eq_zero_of_biOrientedIncidence_eq_zero_of_isOrientedForest n hcard' (hD.erase G d₀)
      (fun d hd ↦ ?_) hBJ
    by_cases hdd₀ : d = d₀
    · exact hdd₀ ▸ hJd₀
    · exact hsupp d (fun hdD ↦ hd (Finset.mem_erase.mpr ⟨hdd₀, hdD⟩))

end OrientedForests

/-! ### 3. Extreme Points, Forest Supports, and Fibers -/

section VerticesAndFibers

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The set of undirected edges `s(x, y) ∈ G.edgeSet` carrying strictly positive flow in at least
one orientation of `K : G.Dart → ℝ`. -/
noncomputable def flowSupportEdges (K : G.Dart → ℝ) : Finset (Sym2 V) := by
  classical
  let _ : Fintype G.Dart := finDart G
  exact (Finset.univ.filter (fun e : G.Dart ↦ 0 < K e)).image (fun e ↦ s(e.fst, e.snd))

/-- Definitional equation for `flowSupportEdges`. -/
theorem flowSupportEdges_def [DecidableEq V] [Fintype G.Dart] (K : G.Dart → ℝ)
    [DecidablePred (fun e : G.Dart ↦ 0 < K e)] :
    flowSupportEdges G K =
      (Finset.univ.filter (fun e : G.Dart ↦ 0 < K e)).image (fun e ↦ s(e.fst, e.snd)) := by
  classical
  unfold flowSupportEdges
  congr!

/-- Membership characterization for `flowSupportEdges`. -/
@[simp, grind =]
theorem mem_flowSupportEdges_iff {K : G.Dart → ℝ} {e : Sym2 V} :
    e ∈ flowSupportEdges G K ↔ ∃ d : G.Dart, 0 < K d ∧ s(d.fst, d.snd) = e := by
  classical
  let _ : Fintype G.Dart := finDart G
  simp [flowSupportEdges_def]

/-- For a canonical tree flow `canonicalTreeFlow G μ ν T`, its support edges are contained in
`T.1`. -/
theorem flowSupportEdges_canonicalTreeFlow_subset (μ ν : V → ℝ) (T : SpanningTree G) :
    flowSupportEdges G (canonicalTreeFlow G μ ν T) ⊆ T.1 := by
  intro e he
  obtain ⟨d, hdpos, rfl⟩ := (mem_flowSupportEdges_iff G).mp he
  by_contra hn
  rw [canonicalTreeFlow_apply_of_notMem G hn] at hdpos
  exact lt_irrefl 0 hdpos

/-- **Vertices of the tree polytope (`\label{prop:vertices-of-polytope}`(i))**: every canonical
spanning-tree flow `canonicalTreeFlow G μ ν T` is an extreme point of `flowPolytope G μ ν`. -/
theorem canonicalTreeFlow_mem_extremePoints {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T : SpanningTree G) :
    canonicalTreeFlow G μ ν T ∈ (flowPolytope G μ ν).extremePoints ℝ := by
  classical
  let _ : Fintype G.Dart := finDart G
  refine ⟨canonicalTreeFlow_mem_flowPolytope G μ ν T, ?_⟩
  intro K₁ hK₁ K₂ hK₂ hopen
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  have hK₁_feas := isFeasibleFlow_of_mem_flowPolytope G hμ hν hK₁
  have hK₂_feas := isFeasibleFlow_of_mem_flowPolytope G hμ hν hK₂
  let K := canonicalTreeFlow G μ ν T
  let D : Finset G.Dart := Finset.univ.filter (fun e : G.Dart ↦ 0 < K e)
  have hD_forest : IsOrientedForest G D := by
    refine ⟨fun d hd hsym ↦ ?_, ?_⟩
    · have hdpos : 0 < canonicalTreeFlow G μ ν T d := (Finset.mem_filter.mp hd).2
      have hsympos : 0 < canonicalTreeFlow G μ ν T d.symm := (Finset.mem_filter.mp hsym).2
      have hdT : s(d.fst, d.snd) ∈ T.1 := by
        by_contra hn
        rw [canonicalTreeFlow_apply_of_notMem G hn] at hdpos
        exact lt_irrefl 0 hdpos
      have hdiff := canonicalTreeFlow_sub_symm G hμ hν T d hdT
      have hadd := canonicalTreeFlow_add_symm G hμ hν T d hdT
      rcases le_total 0 (∑ z ∈ (treeGraph G T).edgeSide d.fst d.snd, (μ z - ν z)) with hs | hs
      · rw [abs_of_nonneg hs] at hadd; linarith
      · rw [abs_of_nonpos hs] at hadd; linarith
    · refine (isTree_treeGraph G T).isAcyclic.anti (fromEdgeSet_mono ?_)
      intro e he
      have he_mem : e ∈ flowSupportEdges G K := Finset.mem_coe.mp he
      exact Finset.mem_coe.mpr (flowSupportEdges_canonicalTreeFlow_subset G μ ν T he_mem)
  have hsupp_diff : ∀ d : G.Dart, d ∉ D → (K₁ - K₂) d = 0 := by
    intro d hd
    have hKd_le : K d ≤ 0 :=
      not_lt.mp fun hpos ↦ hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hpos⟩)
    have hKd0 : K d = 0 := le_antisymm hKd_le (canonicalTreeFlow_nonneg G μ ν T d)
    have hval : a * K₁ d + b * K₂ d = 0 := by
      simpa [K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hKd0] using congrFun hcomb d
    have hK₁0 : K₁ d = 0 := by nlinarith [hK₁_feas.nonneg d, hK₂_feas.nonneg d]
    have hK₂0 : K₂ d = 0 := by nlinarith [hK₁_feas.nonneg d, hK₂_feas.nonneg d]
    simp [hK₁0, hK₂0]
  have hB_diff : biOrientedIncidence G (K₁ - K₂) = 0 := by
    rw [map_sub, hK₁_feas.incidence_eq, hK₂_feas.incidence_eq, sub_self]
  have hdiff0 : K₁ - K₂ = 0 :=
    eq_zero_of_biOrientedIncidence_eq_zero_of_isOrientedForest G
      D.card rfl hD_forest hsupp_diff hB_diff
  have hK₁K₂ : K₁ = K₂ := sub_eq_zero.mp hdiff0
  rw [← hcomb, ← hK₁K₂, ← add_smul, hab, one_smul]

/-- **Complete vertex characterization**: the extreme points
of `flowPolytope G μ ν` are precisely the canonical spanning-tree flows
`Set.range (canonicalTreeFlow G μ ν)`. -/
theorem extremePoints_flowPolytope_eq_range {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    (flowPolytope G μ ν).extremePoints ℝ = Set.range (canonicalTreeFlow G μ ν) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨T, rfl⟩
  exact canonicalTreeFlow_mem_extremePoints G hμ hν T

/-- **Forest support of vertices (`\label{prop:vertices-of-polytope}`(ii))**: for every vertex
`K ∈ (flowPolytope G μ ν).extremePoints ℝ`, its edge support `flowSupportEdges G K` forms an
acyclic subgraph (forest) of `G`. -/
theorem isAcyclic_flowSupportEdges_of_mem_extremePoints {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) {K : G.Dart → ℝ}
    (hK : K ∈ (flowPolytope G μ ν).extremePoints ℝ) :
    (fromEdgeSet (flowSupportEdges G K : Set (Sym2 V))).IsAcyclic := by
  rw [extremePoints_flowPolytope_eq_range G hμ hν] at hK
  obtain ⟨T, rfl⟩ := hK
  exact (isTree_treeGraph G T).isAcyclic.anti
    (fromEdgeSet_mono (Finset.coe_subset.mpr (flowSupportEdges_canonicalTreeFlow_subset G μ ν T)))

/-- **Fiber characterization (`\label{prop:vertices-of-polytope}`(ii))**: for any spanning tree `T`,
another spanning tree `S` has the same canonical flow
`canonicalTreeFlow G μ ν S = canonicalTreeFlow G μ ν T` if and only if `S` contains
`flowSupportEdges G (canonicalTreeFlow G μ ν T)`. -/
theorem fiber_canonicalTreeFlow_eq {μ ν : V → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (T S : SpanningTree G) :
    canonicalTreeFlow G μ ν S = canonicalTreeFlow G μ ν T ↔
      flowSupportEdges G (canonicalTreeFlow G μ ν T) ⊆ S.1 := by
  refine ⟨fun heq ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← heq]
    exact flowSupportEdges_canonicalTreeFlow_subset G μ ν S
  · refine (eq_canonicalTreeFlow_of_isFeasibleFlow_of_support_subset G
      (isFeasibleFlow_canonicalTreeFlow G hμ hν T)
      (fun e hnz ↦ hsub ((mem_flowSupportEdges_iff G).mpr
        ⟨e, lt_of_le_of_ne (canonicalTreeFlow_nonneg G μ ν T e) (Ne.symm hnz), rfl⟩))
      (fun e ↦ ?_)).symm
    by_cases heT : s(e.fst, e.snd) ∈ T.1
    · have hdiff := canonicalTreeFlow_sub_symm G hμ hν T e heT
      have hadd := canonicalTreeFlow_add_symm G hμ hν T e heT
      rcases le_total 0 (∑ z ∈ (treeGraph G T).edgeSide e.fst e.snd, (μ z - ν z)) with hs | hs
      · rw [abs_of_nonneg hs] at hadd
        right; linarith
      · rw [abs_of_nonpos hs] at hadd
        left; linarith
    · left
      exact canonicalTreeFlow_apply_of_notMem G heT

end VerticesAndFibers

end Papers.arxiv_2608_14839
