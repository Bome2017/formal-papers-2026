module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.Defs

/-!
# Edge Cuts, Edge-Connectivity, and Bipartite Cut Structures

Foundational definitions and structural lemmas for hypergraph edge boundaries, edge cuts,
edge-connectivity, minimum incidence degree, bipartite edge-cut decompositions, cross-side
neighbors, cross-neighbor graphs, and common-neighbor counts.

## Main declarations

- `Papers.arxiv_2608_06029.edgeBoundary`, `Papers.arxiv_2608_06029.IsEdgeCut`,
  `Papers.arxiv_2608_06029.isEdgeCut_edgeBoundary`,
  `Papers.arxiv_2608_06029.IsEdgeCut.not_isConnected_deleteEdges`,
  `Papers.arxiv_2608_06029.exists_edgeBoundary_subset_of_not_isConnected_deleteEdges`,
  `Papers.arxiv_2608_06029.exists_edgeBoundary_eq_of_minimal`: edge boundaries, bipartite
  edge cuts, and boundary/deletion correspondence.
- `Papers.arxiv_2608_06029.edgeConnectivity`,
  `Papers.arxiv_2608_06029.edgeConnectivity_eq_zero_of_subsingleton`,
  `Papers.arxiv_2608_06029.exists_min_edgeBoundary`,
  `Papers.arxiv_2608_06029.coe_edgeConnectivity_eq_sInf_encard`,
  `Papers.arxiv_2608_06029.le_edgeConnectivity_iff_deleteEdges_isConnected`,
  `Papers.arxiv_2608_06029.edgeConnectivity_le_degree`,
  `Papers.arxiv_2608_06029.edgeConnectivity_le_minDegree`: hypergraph edge-connectivity,
  cut-deletion characterization, and minimum-degree upper bound.
- `Papers.arxiv_2608_06029.IsBipartiteWRT`,
  `Papers.arxiv_2608_06029.IsBipartiteStarCenterLeft`,
  `Papers.arxiv_2608_06029.IsBipartiteStarWRT`: bipartite and bipartite-star cut structures.
- `Papers.arxiv_2608_06029.crossSideNeighbors`,
  `Papers.arxiv_2608_06029.graphCrossSideNeighbors`,
  `Papers.arxiv_2608_06029.crossNeighborGraph`,
  `Papers.arxiv_2608_06029.ncard_graphCrossSideNeighbors`,
  `Papers.arxiv_2608_06029.ncard_graphCrossSideNeighbors_crossNeighborGraph`,
  `Papers.arxiv_2608_06029.image_val_crossNeighborGraph_crossSideNeighbors`,
  `Papers.arxiv_2608_06029.ncard_graphCrossSideNeighbors_crossNeighborGraph_eq`,
  `Papers.arxiv_2608_06029.commonNeighborCount`: cross-side neighbors, cross-neighbor
  bipartite graph, degree-sum cardinality identity, and common-neighbor counts.

## Source correspondence

- `\label{sec:edge-cuts}` (`arXiv:2608.06029`): Section 2.3 edge cuts and
  bipartite cut structure.
- `\label{eq:edge-boundary}`, `\label{eq:trivial-upper}`:
  `edgeBoundary`, `IsEdgeCut`, `edgeConnectivity`,
  `coe_edgeConnectivity_eq_sInf_encard`, `le_edgeConnectivity_iff_deleteEdges_isConnected`,
  `edgeConnectivity_le_minDegree`.
- `\label{eq:sxy-crossgraph}`, `\label{eq:S_xyHH_S_xyB(HH)}`: `IsBipartiteWRT`,
  `IsBipartiteStarCenterLeft`, `IsBipartiteStarWRT`, `crossSideNeighbors`, `crossNeighborGraph`,
  `graphCrossSideNeighbors`, `ncard_graphCrossSideNeighbors`,
  `image_val_crossNeighborGraph_crossSideNeighbors`,
  `ncard_graphCrossSideNeighbors_crossNeighborGraph_eq`, `commonNeighborCount`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2608_06029

section EdgeCuts

variable {V W : Type*}

/-- The *edge boundary* `\partial_{\mathcal{H}}(S)` of a vertex subset `S`: hyperedges in `E(H)`
that intersect both `S` and `V(H) \ S`. -/
def edgeBoundary (H : Hypergraph V) (S : Set V) : Set (Set V) :=
  {e ∈ E(H) | (e ∩ S).Nonempty ∧ (e ∩ (V(H) \ S)).Nonempty}

/-- Definitional unfolding of `edgeBoundary`. -/
lemma edgeBoundary_def (H : Hypergraph V) (S : Set V) :
    edgeBoundary H S = {e ∈ E(H) | (e ∩ S).Nonempty ∧ (e ∩ (V(H) \ S)).Nonempty} := rfl

/-- Membership characterization for `edgeBoundary`. -/
@[simp, grind =]
theorem mem_edgeBoundary_iff {H : Hypergraph V} {S : Set V} {e : Set V} :
    e ∈ edgeBoundary H S ↔
      e ∈ E(H) ∧ (e ∩ S).Nonempty ∧ (e ∩ (V(H) \ S)).Nonempty := Iff.rfl

/-- `edgeBoundary H S` is a subset of `E(H)`. -/
theorem edgeBoundary_subset_edgeSet (H : Hypergraph V) (S : Set V) :
    edgeBoundary H S ⊆ E(H) := fun _ he ↦ he.1

/-- Symmetry of the edge boundary under taking vertex-set complement `V(H) \ S`. -/
theorem edgeBoundary_sdiff_self (H : Hypergraph V) {S : Set V} (hS : S ⊆ V(H)) :
    edgeBoundary H (V(H) \ S) = edgeBoundary H S := by
  ext e
  simp only [mem_edgeBoundary_iff]
  constructor
  · rintro ⟨he, ⟨x, hxe, hxV, hxS⟩, ⟨y, hye, hyV, hynot⟩⟩
    have hyS : y ∈ S := by
      by_contra h
      exact hynot ⟨hyV, h⟩
    exact ⟨he, ⟨y, hye, hyS⟩, ⟨x, hxe, hxV, hxS⟩⟩
  · rintro ⟨he, ⟨x, hxe, hxS⟩, ⟨y, hye, hyV, hyS⟩⟩
    exact ⟨he, ⟨y, hye, hyV, hyS⟩, ⟨x, hxe, hS hxS, fun h ↦ h.2 hxS⟩⟩

/-- The edge boundary of `{x}` is a subset of `H.incEdges x`. -/
theorem edgeBoundary_singleton_subset_incEdges (H : Hypergraph V) (x : V) :
    edgeBoundary H {x} ⊆ H.incEdges x := fun _ he ↦ by
  obtain ⟨heE, ⟨y, hye, hyx⟩, _⟩ := he
  rw [Set.mem_singleton_iff] at hyx
  exact ⟨heE, hyx ▸ hye⟩

/-- When every hyperedge containing `x` has cardinality at least `2`, the edge boundary of `{x}`
coincides with `H.incEdges x`. -/
theorem edgeBoundary_singleton_eq_incEdges {H : Hypergraph V} (hFL : IsFiniteLoopless H)
    (x : V) : edgeBoundary H {x} = H.incEdges x := by
  refine Set.Subset.antisymm (edgeBoundary_singleton_subset_incEdges H x) ?_
  rintro e ⟨heE, hxe⟩
  have h2 := hFL.two_le_ncard heE
  have hpos : 0 < (e \ {x}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hxe]; omega
  obtain ⟨y, hye, hyx⟩ := (Set.ncard_pos (hFL.finite_of_mem heE).sdiff).mp hpos
  refine ⟨heE, ⟨x, hxe, rfl⟩, ⟨y, hye, H.mem_vertexSet_of_mem_edgeSet heE hye, ?_⟩⟩
  simpa using hyx

/-- `F` is an *edge cut* of `H` if `F = edgeBoundary H X` for some nonempty proper subset
`X ⊂ V(H)`. -/
def IsEdgeCut (H : Hypergraph V) (F : Set (Set V)) : Prop :=
  ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧ F = edgeBoundary H X

/-- Definitional unfolding of `IsEdgeCut`. -/
lemma isEdgeCut_def (H : Hypergraph V) (F : Set (Set V)) :
    IsEdgeCut H F ↔
      ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧ F = edgeBoundary H X := Iff.rfl

/-- For any nontrivial vertex subset `X ⊂ V(H)` (`X.Nonempty`, `(V(H) \ X).Nonempty`), its
edge boundary `edgeBoundary H X` is an edge cut of `H`. -/
theorem isEdgeCut_edgeBoundary {H : Hypergraph V} {X : Set V} (hXV : X ⊆ V(H))
    (hX : X.Nonempty) (hXc : (V(H) \ X).Nonempty) :
    IsEdgeCut H (edgeBoundary H X) :=
  ⟨X, hXV, hX, hXc, rfl⟩

/-- Every edge cut of `H` is a subset of `E(H)`. -/
theorem IsEdgeCut.subset_edgeSet {H : Hypergraph V} {F : Set (Set V)} (hcut : IsEdgeCut H F) :
    F ⊆ E(H) := by
  obtain ⟨X, _, _, _, rfl⟩ := hcut
  exact edgeBoundary_subset_edgeSet H X

/-- Deleting an edge cut `F` leaves a hypergraph that is not connected. -/
theorem IsEdgeCut.not_isConnected_deleteEdges {H : Hypergraph V} {F : Set (Set V)}
    (hcut : IsEdgeCut H F) : ¬ (H.deleteEdges F).IsConnected := by
  obtain ⟨X, hXV, ⟨x, hxX⟩, ⟨y, hyV, hyX⟩, rfl⟩ := hcut
  intro hc
  have hreach := (hc.2 (by simpa using hXV hxX) (by simpa using hyV)).2.2
  have key : ∀ {u v : V}, Relation.ReflTransGen (H.deleteEdges (edgeBoundary H X)).Adj u v →
      u ∈ X → v ∈ X := by
    intro u v hr huX
    induction hr with
    | refl => exact huX
    | @tail w z _ hadj ih =>
      obtain ⟨e, ⟨heE, heB⟩, hwe, hze⟩ := hadj
      have hwX : w ∈ X := ih
      by_contra hzX
      exact heB ⟨heE, ⟨w, hwe, hwX⟩, ⟨z, hze, H.mem_vertexSet_of_mem_edgeSet heE hze, hzX⟩⟩
  exact hyX (key hreach hxX)

/-- A hypergraph with `H.IsConnected` and a nontrivial vertex partition `(X, V(H) \ X)` has a
nonempty edge boundary `edgeBoundary H X`. -/
theorem edgeBoundary_nonempty_of_isConnected {H : Hypergraph V} (hc : H.IsConnected)
    {X : Set V} (hXV : X ⊆ V(H)) (hX : X.Nonempty) (hXc : (V(H) \ X).Nonempty) :
    (edgeBoundary H X).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hnc := (isEdgeCut_edgeBoundary hXV hX hXc).not_isConnected_deleteEdges
  rw [hemp, Hypergraph.deleteEdges_empty] at hnc
  exact hnc hc

/-- If `H` is connected and deleting `R` disconnects `H`, then `R` contains the edge
boundary `edgeBoundary H X` of some nonempty proper subset `X ⊂ V(H)`. -/
theorem exists_edgeBoundary_subset_of_not_isConnected_deleteEdges {H : Hypergraph V}
    (hc : H.IsConnected) {R : Set (Set V)}
    (hnc : ¬ (H.deleteEdges R).IsConnected) :
    ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧ edgeBoundary H X ⊆ R := by
  obtain ⟨x₀, hx₀⟩ := hc.1
  let H' := H.deleteEdges R
  have hx₀' : x₀ ∈ V(H') := by simpa [H'] using hx₀
  let X : Set V := {y | H'.VertReachable x₀ y}
  have hXV : X ⊆ V(H) := fun y hy ↦ by
    have : y ∈ V(H') := hy.2.1
    simpa [H'] using this
  have hX : X.Nonempty := ⟨x₀, Hypergraph.VertReachable.refl hx₀'⟩
  have hXc : (V(H) \ X).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    apply hnc
    refine ⟨⟨x₀, hx₀'⟩, fun {u} hu {v} hv ↦ ?_⟩
    have huX : u ∈ X := hemp (by simpa [H'] using hu)
    have hvX : v ∈ X := hemp (by simpa [H'] using hv)
    exact huX.symm.trans hvX
  refine ⟨X, hXV, hX, hXc, fun e he ↦ ?_⟩
  obtain ⟨heE, ⟨u, hue, huX⟩, ⟨v, hve, _, hvX⟩⟩ := he
  by_contra heR
  have hadj : H'.Adj u v := ⟨e, ⟨heE, heR⟩, hue, hve⟩
  exact hvX (huX.trans (Hypergraph.VertReachable.of_adj hadj))

/-- When `R` is inclusion-minimal among sets whose deletion disconnects a connected hypergraph `H`,
`R = edgeBoundary H X` for some nonempty proper `X ⊂ V(H)` (in particular, `IsEdgeCut H R`). -/
theorem exists_edgeBoundary_eq_of_minimal {H : Hypergraph V} (hc : H.IsConnected)
    {R : Set (Set V)} (hnc : ¬ (H.deleteEdges R).IsConnected)
    (hmin : ∀ R' ⊆ R, ¬ (H.deleteEdges R').IsConnected → R' = R) :
    ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧ edgeBoundary H X = R := by
  obtain ⟨X, hXV, hX, hXc, hsub⟩ :=
    exists_edgeBoundary_subset_of_not_isConnected_deleteEdges hc hnc
  exact ⟨X, hXV, hX, hXc,
    hmin _ hsub (isEdgeCut_edgeBoundary hXV hX hXc).not_isConnected_deleteEdges⟩

/-- The *edge-connectivity* `\lambda(\mathcal{H})` of a hypergraph `H`: the minimum cardinality of
a finite edge boundary `\partial_{\mathcal{H}}(X)` over nonempty proper subsets `X ⊂ V(H)`
(equals `0` when `V(H)` is a subsingleton). -/
noncomputable def edgeConnectivity (H : Hypergraph V) : ℕ :=
  sInf {n : ℕ | ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧
    (edgeBoundary H X).Finite ∧ (edgeBoundary H X).ncard = n}

/-- Definitional unfolding of `edgeConnectivity`. -/
lemma edgeConnectivity_def (H : Hypergraph V) :
    edgeConnectivity H =
      sInf {n : ℕ | ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧
        (edgeBoundary H X).Finite ∧ (edgeBoundary H X).ncard = n} := rfl

/-- On a hypergraph with at most one vertex (`V(H).Subsingleton`), `edgeConnectivity H = 0`. -/
theorem edgeConnectivity_eq_zero_of_subsingleton {H : Hypergraph V} (hV : V(H).Subsingleton) :
    edgeConnectivity H = 0 := by
  have hemp : {n : ℕ | ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧
      (edgeBoundary H X).Finite ∧ (edgeBoundary H X).ncard = n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro X hXV ⟨x, hxX⟩ ⟨y, hyV, hyX⟩ _ _
    exact hyX (hV hyV (hXV hxX) ▸ hxX)
  rw [edgeConnectivity_def, hemp, Nat.sInf_empty]

private lemma exists_sdiff_singleton_nonempty_of_two_le_encard {s : Set V}
    (h2 : 2 ≤ s.encard) : ∃ x ∈ s, (s \ {x}).Nonempty := by
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at h2
  obtain ⟨x, hx⟩ := hne
  have hdiff : (s \ {x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle := (Set.encard_le_encard hemp).trans (Set.encard_singleton x).le
    exact absurd (h2.trans hle) (by norm_num)
  exact ⟨x, hx, hdiff⟩

private lemma exists_mem_finite_edgeBoundary_ncard_set {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (h2 : 2 ≤ V(H).encard) :
    {n : ℕ | ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧
      (edgeBoundary H X).Finite ∧ (edgeBoundary H X).ncard = n}.Nonempty := by
  obtain ⟨x, hxV, hxDiff⟩ := exists_sdiff_singleton_nonempty_of_two_le_encard h2
  have hfin : (edgeBoundary H {x}).Finite :=
    (hLF.finite_incEdges x).subset (edgeBoundary_singleton_subset_incEdges H x)
  exact ⟨(edgeBoundary H {x}).ncard, {x}, Set.singleton_subset_iff.mpr hxV,
    Set.singleton_nonempty x, hxDiff, hfin, rfl⟩

/-- When `H` is locally finite with at least `2` vertices, the minimum in `edgeConnectivity H`
is attained by a finite edge boundary `\partial_{\mathcal{H}}(X)`. -/
theorem exists_min_edgeBoundary {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (h2 : 2 ≤ V(H).encard) :
    ∃ X ⊆ V(H), X.Nonempty ∧ (V(H) \ X).Nonempty ∧
      (edgeBoundary H X).Finite ∧ (edgeBoundary H X).ncard = edgeConnectivity H :=
  Nat.sInf_mem (exists_mem_finite_edgeBoundary_ncard_set hLF h2)

/-- For a locally finite hypergraph with at least `2` vertices, `(edgeConnectivity H : ℕ∞)`
equals the `ℕ∞`-infimum of `(edgeBoundary H X).encard` over all nonempty proper subsets
`X ⊂ V(H)`. -/
theorem coe_edgeConnectivity_eq_sInf_encard {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (h2 : 2 ≤ V(H).encard) :
    (edgeConnectivity H : ℕ∞) =
      sInf ((fun X ↦ (edgeBoundary H X).encard) ''
        {X : Set V | X ⊆ V(H) ∧ X.Nonempty ∧ (V(H) \ X).Nonempty}) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨X, ⟨hXV, hX, hXc⟩, rfl⟩
    dsimp only
    by_cases hfin : (edgeBoundary H X).Finite
    · rw [hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hfin]
      exact Nat.cast_le.mpr (Nat.sInf_le ⟨X, hXV, hX, hXc, hfin, rfl⟩)
    · have hinf : (edgeBoundary H X).Infinite := hfin
      rw [hinf.encard_eq]
      exact le_top
  · obtain ⟨X, hXV, hX, hXc, hfin, hnc⟩ := exists_min_edgeBoundary hLF h2
    have hmem : ((edgeConnectivity H : ℕ∞)) ∈
        (fun X ↦ (edgeBoundary H X).encard) ''
          {X : Set V | X ⊆ V(H) ∧ X.Nonempty ∧ (V(H) \ X).Nonempty} := by
      refine ⟨X, ⟨hXV, hX, hXc⟩, ?_⟩
      dsimp only
      rw [hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hfin, hnc]
    exact sInf_le hmem

/-- `edgeConnectivity H ≤ (edgeBoundary H X).ncard` for every nonempty proper subset `X ⊂ V(H)`
with finite edge boundary. -/
theorem edgeConnectivity_le_ncard_edgeBoundary {H : Hypergraph V} {X : Set V} (hXV : X ⊆ V(H))
    (hX : X.Nonempty) (hXc : (V(H) \ X).Nonempty) (hfin : (edgeBoundary H X).Finite) :
    edgeConnectivity H ≤ (edgeBoundary H X).ncard :=
  Nat.sInf_le ⟨X, hXV, hX, hXc, hfin, rfl⟩

/-- Characterization of `k ≤ edgeConnectivity H` for a connected locally finite hypergraph with at
least `2` vertices: every finite hyperedge subset `F ⊆ E(H)` with `F.ncard < k` leaves
`H.deleteEdges F` connected. -/
theorem le_edgeConnectivity_iff_deleteEdges_isConnected {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hc : H.IsConnected) (h2 : 2 ≤ V(H).encard) (k : ℕ) :
    k ≤ edgeConnectivity H ↔
      ∀ F ⊆ E(H), F.Finite → F.ncard < k → (H.deleteEdges F).IsConnected := by
  constructor
  · intro hk F _ hFfin hFcard
    by_contra hnc
    obtain ⟨X, hXV, hX, hXc, hsub⟩ :=
      exists_edgeBoundary_subset_of_not_isConnected_deleteEdges hc hnc
    have hBfin : (edgeBoundary H X).Finite := hFfin.subset hsub
    have hle1 : edgeConnectivity H ≤ (edgeBoundary H X).ncard :=
      edgeConnectivity_le_ncard_edgeBoundary hXV hX hXc hBfin
    have hle2 : (edgeBoundary H X).ncard ≤ F.ncard := Set.ncard_le_ncard hsub hFfin
    omega
  · intro hconn
    obtain ⟨X, hXV, hX, hXc, hfin, hcard⟩ := exists_min_edgeBoundary hLF h2
    have hnc := (isEdgeCut_edgeBoundary hXV hX hXc).not_isConnected_deleteEdges
    by_contra hlt
    rw [not_le] at hlt
    exact hnc (hconn (edgeBoundary H X) (edgeBoundary_subset_edgeSet H X) hfin (hcard ▸ hlt))

/-- For a locally finite hypergraph with at least `2` vertices, `edgeConnectivity H ≤ H.degree x`
for every `x ∈ V(H)`. -/
theorem edgeConnectivity_le_degree {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (h2 : 2 ≤ V(H).encard) {x : V} (hx : x ∈ V(H)) :
    edgeConnectivity H ≤ H.degree x := by
  have hXc : (V(H) \ {x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle := (Set.encard_le_encard hemp).trans (Set.encard_singleton x).le
    exact absurd (h2.trans hle) (by norm_num)
  have hfinInc := hLF.finite_incEdges x
  have hsub := edgeBoundary_singleton_subset_incEdges H x
  have hfinB : (edgeBoundary H {x}).Finite := hfinInc.subset hsub
  calc
    edgeConnectivity H ≤ (edgeBoundary H {x}).ncard :=
      edgeConnectivity_le_ncard_edgeBoundary (Set.singleton_subset_iff.mpr hx)
        (Set.singleton_nonempty x) hXc hfinB
    _ ≤ (H.incEdges x).ncard := Set.ncard_le_ncard hsub hfinInc
    _ = H.degree x := (H.degree_def x).symm

/-- On any locally finite hypergraph, `edgeConnectivity H ≤ H.minDegree`. -/
theorem edgeConnectivity_le_minDegree {H : Hypergraph V} (hLF : IsLocallyFinite H) :
    edgeConnectivity H ≤ H.minDegree := by
  by_cases hsub : V(H).Subsingleton
  · rw [edgeConnectivity_eq_zero_of_subsingleton hsub]
    exact Nat.zero_le _
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    have h2 : 2 ≤ V(H).encard := by
      rw [← Set.encard_pair hab]
      exact Set.encard_le_encard (Set.pair_subset ha hb)
    have hneImg : (H.degree '' V(H)).Nonempty := ⟨H.degree a, a, ha, rfl⟩
    obtain ⟨y, hyV, hydeg⟩ := Nat.sInf_mem hneImg
    rw [Hypergraph.minDegree_def, ← hydeg]
    exact edgeConnectivity_le_degree hLF h2 hyV

/-- A hypergraph `H` is *bipartite with respect to `(A, B)`* if `A` and `B` partition `V(H)`
into two nonempty subsets and every hyperedge of `H` intersects both `A` and `B`. -/
def IsBipartiteWRT (H : Hypergraph V) (A B : Set V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = V(H) ∧
    ∀ e ∈ E(H), (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty

/-- Definitional unfolding of `IsBipartiteWRT`. -/
lemma isBipartiteWRT_def (H : Hypergraph V) (A B : Set V) :
    IsBipartiteWRT H A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = V(H) ∧
        ∀ e ∈ E(H), (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty := Iff.rfl

/-- Symmetry of `IsBipartiteWRT`. -/
theorem IsBipartiteWRT.symm {H : Hypergraph V} {A B : Set V} (h : IsBipartiteWRT H A B) :
    IsBipartiteWRT H B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, (Set.union_comm B A).trans h.2.2.2.1,
    fun e he ↦ ⟨(h.2.2.2.2 e he).2, (h.2.2.2.2 e he).1⟩⟩

/-- When `H` is bipartite with respect to `(A, B)`, `V(H) \ A = B`. -/
theorem IsBipartiteWRT.sdiff_left {H : Hypergraph V} {A B : Set V} (h : IsBipartiteWRT H A B) :
    V(H) \ A = B := by
  ext x
  rw [← h.2.2.2.1]
  refine ⟨fun ⟨hx, hnxA⟩ ↦ hx.elim (fun hA ↦ False.elim (hnxA hA)) id,
    fun hxB ↦ ⟨Or.inr hxB, fun hxA ↦ Set.disjoint_left.mp h.2.2.1 hxA hxB⟩⟩

/-- When `H` is bipartite with respect to `(A, B)`, `edgeBoundary H A = E(H)`. -/
theorem IsBipartiteWRT.edgeBoundary_eq_edgeSet {H : Hypergraph V} {A B : Set V}
    (h : IsBipartiteWRT H A B) : edgeBoundary H A = E(H) := by
  refine Set.Subset.antisymm (edgeBoundary_subset_edgeSet H A) fun e he ↦ ?_
  rw [mem_edgeBoundary_iff, h.sdiff_left]
  exact ⟨he, h.2.2.2.2 e he⟩

/-- In a hypergraph bipartite with respect to `(A, B)`, if `e ∈ E(H)` and `e ∩ A = {x}`, then
`e \ {x} ⊆ B`. -/
theorem IsBipartiteWRT.sdiff_singleton_subset_right {H : Hypergraph V} {A B : Set V}
    (h : IsBipartiteWRT H A B) {x : V} {e : Set V} (he : e ∈ E(H)) (hA : e ∩ A = {x}) :
    e \ {x} ⊆ B := fun y ⟨hye, hyx⟩ ↦ by
  have hyV : y ∈ A ∪ B := h.2.2.2.1 ▸ H.mem_vertexSet_of_mem_edgeSet he hye
  rcases hyV with hyA | hyB
  · have : y ∈ ({x} : Set V) := hA ▸ ⟨hye, hyA⟩
    exact False.elim (hyx this)
  · exact hyB

/-- A hypergraph `H` is a *bipartite star with center on the left* with respect to `(A, B)` if
`H` is bipartite with respect to `(A, B)` and `A = {u}` for some vertex `u`. -/
def IsBipartiteStarCenterLeft (H : Hypergraph V) (A B : Set V) : Prop :=
  IsBipartiteWRT H A B ∧ ∃ u, A = {u}

/-- Definitional unfolding of `IsBipartiteStarCenterLeft`. -/
lemma isBipartiteStarCenterLeft_def (H : Hypergraph V) (A B : Set V) :
    IsBipartiteStarCenterLeft H A B ↔ IsBipartiteWRT H A B ∧ ∃ u, A = {u} := Iff.rfl

/-- A hypergraph `H` is a *bipartite star* with respect to `(A, B)` if it is bipartite with
respect to `(A, B)` and at least one side is a singleton. -/
def IsBipartiteStarWRT (H : Hypergraph V) (A B : Set V) : Prop :=
  IsBipartiteWRT H A B ∧ (A.Subsingleton ∨ B.Subsingleton)

/-- Definitional unfolding of `IsBipartiteStarWRT`. -/
lemma isBipartiteStarWRT_def (H : Hypergraph V) (A B : Set V) :
    IsBipartiteStarWRT H A B ↔ IsBipartiteWRT H A B ∧ (A.Subsingleton ∨ B.Subsingleton) := Iff.rfl

/-- `IsBipartiteStarWRT` is equivalent to having either `IsBipartiteStarCenterLeft H A B` or
`IsBipartiteStarCenterLeft H B A`. -/
theorem isBipartiteStarWRT_iff_centerLeft_or_centerRight {H : Hypergraph V} {A B : Set V} :
    IsBipartiteStarWRT H A B ↔
      IsBipartiteStarCenterLeft H A B ∨ IsBipartiteStarCenterLeft H B A := by
  constructor
  · rintro ⟨hbip, hA | hB⟩
    · obtain ⟨u, hu⟩ := hbip.1
      exact Or.inl ⟨hbip, u,
        Set.Subset.antisymm (fun x hx ↦ hA hx hu) (Set.singleton_subset_iff.mpr hu)⟩
    · obtain ⟨v, hv⟩ := hbip.2.1
      exact Or.inr ⟨hbip.symm, v,
        Set.Subset.antisymm (fun x hx ↦ hB hx hv) (Set.singleton_subset_iff.mpr hv)⟩
  · rintro (⟨hbip, u, rfl⟩ | ⟨hbip, v, rfl⟩)
    · exact ⟨hbip, Or.inl Set.subsingleton_singleton⟩
    · exact ⟨hbip.symm, Or.inr Set.subsingleton_singleton⟩

/-- The *cross-side neighbors* `S_{xy}^{\mathcal{H}}` of `(x, y)` in a hypergraph with respect
to `(X, Y)`:
`(H.neighborSet x ∩ (Y \ {y})) ∪ (H.neighborSet y ∩ (X \ {x}))`. -/
def crossSideNeighbors (H : Hypergraph V) (X Y : Set V) (x y : V) : Set V :=
  (H.neighborSet x ∩ (Y \ {y})) ∪ (H.neighborSet y ∩ (X \ {x}))

/-- Definitional unfolding of `crossSideNeighbors`. -/
lemma crossSideNeighbors_def (H : Hypergraph V) (X Y : Set V) (x y : V) :
    crossSideNeighbors H X Y x y =
      (H.neighborSet x ∩ (Y \ {y})) ∪ (H.neighborSet y ∩ (X \ {x})) := rfl

/-- Membership characterization for `crossSideNeighbors`. -/
@[simp, grind =]
theorem mem_crossSideNeighbors_iff {H : Hypergraph V} {X Y : Set V} {x y z : V} :
    z ∈ crossSideNeighbors H X Y x y ↔
      (HAdj H x z ∧ z ∈ Y ∧ z ≠ y) ∨ (HAdj H y z ∧ z ∈ X ∧ z ≠ x) := by
  simp only [crossSideNeighbors_def, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, mem_neighborSet_iff_hAdj]

/-- Symmetry of `crossSideNeighbors`: `S_{xy}^{\mathcal{H}} = S_{yx}^{\mathcal{H}}`. -/
theorem crossSideNeighbors_symm (H : Hypergraph V) (X Y : Set V) (x y : V) :
    crossSideNeighbors H X Y x y = crossSideNeighbors H Y X y x :=
  Set.union_comm _ _

/-- The *graph-level cross-side neighbors* `S_{xy}^G` of `(x, y)` in a simple graph `G` with
respect to `(X, Y)`:
`(G.neighborSet x ∩ (Y \ {y})) ∪ (G.neighborSet y ∩ (X \ {x}))`. -/
def graphCrossSideNeighbors (G : SimpleGraph W) (X Y : Set W) (x y : W) : Set W :=
  (G.neighborSet x ∩ (Y \ {y})) ∪ (G.neighborSet y ∩ (X \ {x}))

/-- Definitional unfolding of `graphCrossSideNeighbors`. -/
lemma graphCrossSideNeighbors_def (G : SimpleGraph W) (X Y : Set W) (x y : W) :
    graphCrossSideNeighbors G X Y x y =
      (G.neighborSet x ∩ (Y \ {y})) ∪ (G.neighborSet y ∩ (X \ {x})) := rfl

/-- Membership characterization for `graphCrossSideNeighbors`. -/
@[simp, grind =]
theorem mem_graphCrossSideNeighbors_iff {G : SimpleGraph W} {X Y : Set W} {x y z : W} :
    z ∈ graphCrossSideNeighbors G X Y x y ↔
      (G.Adj x z ∧ z ∈ Y ∧ z ≠ y) ∨ (G.Adj y z ∧ z ∈ X ∧ z ≠ x) := by
  simp only [graphCrossSideNeighbors_def, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
    Set.mem_singleton_iff, SimpleGraph.mem_neighborSet]

/-- Symmetry of `graphCrossSideNeighbors`. -/
theorem graphCrossSideNeighbors_symm (G : SimpleGraph W) (X Y : Set W) (x y : W) :
    graphCrossSideNeighbors G X Y x y = graphCrossSideNeighbors G Y X y x :=
  Set.union_comm _ _

/-- The *cross-neighbor graph* `B(\mathcal{H})` on `V(H)` with respect to `(X, Y)`: two vertices
`u, v ∈ V(H)` are adjacent iff they lie on opposite sides of `(X, Y)` and are strictly adjacent
in `H`. -/
def crossNeighborGraph (H : Hypergraph V) (X Y : Set V) : SimpleGraph V(H) :=
  SimpleGraph.fromRel fun u v ↦
    ((u.1 ∈ X ∧ v.1 ∈ Y) ∨ (v.1 ∈ X ∧ u.1 ∈ Y)) ∧ HAdj H u.1 v.1

/-- Definitional unfolding of `crossNeighborGraph`. -/
lemma crossNeighborGraph_def (H : Hypergraph V) (X Y : Set V) :
    crossNeighborGraph H X Y =
      SimpleGraph.fromRel (fun u v : V(H) ↦
        ((u.1 ∈ X ∧ v.1 ∈ Y) ∨ (v.1 ∈ X ∧ u.1 ∈ Y)) ∧ HAdj H u.1 v.1) := rfl

/-- Adjacency characterization for `crossNeighborGraph`. -/
@[simp, grind =]
theorem crossNeighborGraph_adj {H : Hypergraph V} {X Y : Set V} {u v : V(H)} :
    (crossNeighborGraph H X Y).Adj u v ↔
      ((u.1 ∈ X ∧ v.1 ∈ Y) ∨ (v.1 ∈ X ∧ u.1 ∈ Y)) ∧ HAdj H u.1 v.1 := by
  rw [crossNeighborGraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨hside, hadj⟩ | ⟨hside, hadj⟩⟩
    · exact ⟨hside, hadj⟩
    · exact ⟨hside.symm, hadj.symm⟩
  · rintro ⟨hside, hadj⟩
    exact ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), Or.inl ⟨hside, hadj⟩⟩

/-- Local finiteness of `crossNeighborGraph H X Y` when `H` is locally finite with finite
loopless hyperedges. -/
@[instance_reducible]
noncomputable def crossNeighborGraphLocallyFinite {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (X Y : Set V) : (crossNeighborGraph H X Y).LocallyFinite :=
  fun u ↦ by
    have hsub : (crossNeighborGraph H X Y).neighborSet u ⊆ (twoSection H).neighborSet u :=
      fun _ hv ↦ (crossNeighborGraph_adj.mp hv).2
    let _ := twoSectionLocallyFinite hLF hFL u
    exact ((Set.toFinite ((twoSection H).neighborSet u)).subset hsub).fintype

/-- Pushing `Subtype.val` onto `graphCrossSideNeighbors (crossNeighborGraph H X Y) A' B' x y`
with `A' = {u | u.1 ∈ X}` and `B' = {v | v.1 ∈ Y}` recovers `crossSideNeighbors H X Y x.1 y.1`
whenever `x.1 ∈ X` and `y.1 ∈ Y`. -/
theorem image_val_crossNeighborGraph_crossSideNeighbors {H : Hypergraph V} {X Y : Set V}
    {x y : V(H)} (hx : x.1 ∈ X) (hy : y.1 ∈ Y) :
    Subtype.val '' graphCrossSideNeighbors (crossNeighborGraph H X Y)
        {u | u.1 ∈ X} {v | v.1 ∈ Y} x y =
      crossSideNeighbors H X Y x.1 y.1 := by
  ext z
  simp only [Set.mem_image, mem_graphCrossSideNeighbors_iff, crossNeighborGraph_adj,
    Set.mem_ofPred_eq, Subtype.exists, mem_crossSideNeighbors_iff]
  constructor
  · rintro ⟨w, _, (⟨⟨_, hwx⟩, hwY, hwy⟩ | ⟨⟨_, hwy⟩, hwX, hwx⟩), rfl⟩
    · exact Or.inl ⟨hwx, hwY, fun h ↦ hwy (Subtype.ext h)⟩
    · exact Or.inr ⟨hwy, hwX, fun h ↦ hwx (Subtype.ext h)⟩
  · rintro (⟨hxz, hzY, hzy⟩ | ⟨hyz, hzX, hzx⟩)
    · refine ⟨z, hxz.mem_right,
        Or.inl ⟨⟨Or.inl ⟨hx, hzY⟩, hxz⟩, hzY, fun h ↦ hzy (congrArg Subtype.val h)⟩, rfl⟩
    · refine ⟨z, hyz.mem_right,
        Or.inr ⟨⟨Or.inr ⟨hzX, hy⟩, hyz⟩, hzX, fun h ↦ hzx (congrArg Subtype.val h)⟩, rfl⟩

/-- Equal cardinalities of `S_{xy}^{B(\mathcal{H})}` and `S_{xy}^{\mathcal{H}}` when
`x.1 ∈ X` and `y.1 ∈ Y`. -/
theorem ncard_graphCrossSideNeighbors_crossNeighborGraph_eq {H : Hypergraph V} {X Y : Set V}
    {x y : V(H)} (hx : x.1 ∈ X) (hy : y.1 ∈ Y) :
    (graphCrossSideNeighbors (crossNeighborGraph H X Y)
        {u | u.1 ∈ X} {v | v.1 ∈ Y} x y).ncard =
      (crossSideNeighbors H X Y x.1 y.1).ncard := by
  rw [← image_val_crossNeighborGraph_crossSideNeighbors hx hy,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Cardinality of `S_{xy}^G` for any simple graph `G` locally finite at `x` and `y`. -/
theorem ncard_graphCrossSideNeighbors_of_fintype {G : SimpleGraph W}
    {X Y : Set W} (hdisj : Disjoint X Y) {x y : W}
    [Fintype (G.neighborSet x)] [Fintype (G.neighborSet y)]
    (hxy : G.Adj x y) (hxN : G.neighborSet x ⊆ Y) (hyN : G.neighborSet y ⊆ X) :
    (graphCrossSideNeighbors G X Y x y).ncard = G.degree x + G.degree y - 2 := by
  have hfinX : (G.neighborSet x).Finite := Set.toFinite _
  have hfinY : (G.neighborSet y).Finite := Set.toFinite _
  have h1 : G.neighborSet x ∩ (Y \ {y}) = G.neighborSet x \ {y} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hwx, _, hwy⟩ ↦ ⟨hwx, hwy⟩, fun ⟨hwx, hwy⟩ ↦ ⟨hwx, hxN hwx, hwy⟩⟩
  have h2 : G.neighborSet y ∩ (X \ {x}) = G.neighborSet y \ {x} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hwy, _, hwx⟩ ↦ ⟨hwy, hwx⟩, fun ⟨hwy, hwx⟩ ↦ ⟨hwy, hyN hwy, hwx⟩⟩
  have hd : Disjoint (G.neighborSet x ∩ (Y \ {y})) (G.neighborSet y ∩ (X \ {x})) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ Set.disjoint_left.mp hdisj hz2.2.1 hz1.2.1
  have hyN' : y ∈ G.neighborSet x := (G.mem_neighborSet x y).mpr hxy
  have hxN' : x ∈ G.neighborSet y := (G.mem_neighborSet y x).mpr hxy.symm
  have hdegX : (G.neighborSet x).ncard = G.degree x := by
    rw [← G.card_neighborSet_eq_degree, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hdegY : (G.neighborSet y).ncard = G.degree y := by
    rw [← G.card_neighborSet_eq_degree, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hc1 : (G.neighborSet x \ {y}).ncard = G.degree x - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hyN', hdegX]
  have hc2 : (G.neighborSet y \ {x}).ncard = G.degree y - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hxN', hdegY]
  have hd1 : 1 ≤ G.degree x := hdegX ▸ (Set.ncard_pos hfinX).mpr ⟨y, hyN'⟩
  have hd2 : 1 ≤ G.degree y := hdegY ▸ (Set.ncard_pos hfinY).mpr ⟨x, hxN'⟩
  rw [graphCrossSideNeighbors_def,
    Set.ncard_union_eq hd (hfinX.inter_of_left _) (hfinY.inter_of_left _),
    h1, h2, hc1, hc2]
  omega

/-- For a locally finite simple graph `G` with disjoint sides `(X, Y)`, `G.Adj x y`,
`G.neighborSet x ⊆ Y`, and `G.neighborSet y ⊆ X`,
`|S_{xy}^G| = G.degree x + G.degree y - 2`. -/
theorem ncard_graphCrossSideNeighbors {G : SimpleGraph W} [G.LocallyFinite]
    {X Y : Set W} (hdisj : Disjoint X Y) {x y : W}
    (hxy : G.Adj x y) (hxN : G.neighborSet x ⊆ Y) (hyN : G.neighborSet y ⊆ X) :
    (graphCrossSideNeighbors G X Y x y).ncard = G.degree x + G.degree y - 2 :=
  ncard_graphCrossSideNeighbors_of_fintype hdisj hxy hxN hyN

/-- Specialized `|S_{xy}^{B(\mathcal{H})}| = d_x^{B(\mathcal{H})} + d_y^{B(\mathcal{H})} - 2`
identity on `crossNeighborGraph H X Y`. -/
theorem ncard_graphCrossSideNeighbors_crossNeighborGraph {H : Hypergraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) {x y : V(H)} (hx : x.1 ∈ X) (hy : y.1 ∈ Y)
    (hxy : (crossNeighborGraph H X Y).Adj x y)
    [Fintype ((crossNeighborGraph H X Y).neighborSet x)]
    [Fintype ((crossNeighborGraph H X Y).neighborSet y)] :
    (graphCrossSideNeighbors (crossNeighborGraph H X Y)
        {u | u.1 ∈ X} {v | v.1 ∈ Y} x y).ncard =
      (crossNeighborGraph H X Y).degree x + (crossNeighborGraph H X Y).degree y - 2 := by
  have hdisj' : Disjoint {u : V(H) | u.1 ∈ X} {v : V(H) | v.1 ∈ Y} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj h1 h2
  have hxN : (crossNeighborGraph H X Y).neighborSet x ⊆ {v : V(H) | v.1 ∈ Y} := fun w hw ↦ by
    rcases (crossNeighborGraph_adj.mp hw).1 with ⟨_, hwY⟩ | ⟨hwX, hxY⟩
    · exact hwY
    · exact False.elim (Set.disjoint_left.mp hdisj hx hxY)
  have hyN : (crossNeighborGraph H X Y).neighborSet y ⊆ {u : V(H) | u.1 ∈ X} := fun w hw ↦ by
    rcases (crossNeighborGraph_adj.mp hw).1 with ⟨hyX, _⟩ | ⟨hwX, _⟩
    · exact False.elim (Set.disjoint_left.mp hdisj hyX hy)
    · exact hwX
  exact ncard_graphCrossSideNeighbors_of_fintype hdisj' hxy hxN hyN

/-- Specialized identity on `crossSideNeighbors H X Y x.1 y.1` in terms of `crossNeighborGraph`
degrees. -/
theorem ncard_crossSideNeighbors_eq_crossNeighborGraph_degree_sub_two {H : Hypergraph V}
    {X Y : Set V} (hdisj : Disjoint X Y) {x y : V(H)} (hx : x.1 ∈ X) (hy : y.1 ∈ Y)
    (hxy : (crossNeighborGraph H X Y).Adj x y)
    [Fintype ((crossNeighborGraph H X Y).neighborSet x)]
    [Fintype ((crossNeighborGraph H X Y).neighborSet y)] :
    (crossSideNeighbors H X Y x.1 y.1).ncard =
      (crossNeighborGraph H X Y).degree x + (crossNeighborGraph H X Y).degree y - 2 := by
  rw [← ncard_graphCrossSideNeighbors_crossNeighborGraph_eq hx hy]
  exact ncard_graphCrossSideNeighbors_crossNeighborGraph hdisj hx hy hxy

/-- When `H` is locally finite with finite loopless hyperedges, `crossSideNeighbors H X Y x y`
is finite. -/
theorem finite_crossSideNeighbors {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (X Y : Set V) (x y : V) :
    (crossSideNeighbors H X Y x y).Finite :=
  ((finite_neighborSet_of_isLocallyFinite hLF hFL x).inter_of_left _).union
    ((finite_neighborSet_of_isLocallyFinite hLF hFL y).inter_of_left _)

/-- The *common-neighbor count* `|N(x) ∩ N(y)|` of vertices `x` and `y` in `H`. -/
noncomputable def commonNeighborCount (H : Hypergraph V) (x y : V) : ℕ :=
  (H.neighborSet x ∩ H.neighborSet y).ncard

/-- Definitional unfolding of `commonNeighborCount`. -/
lemma commonNeighborCount_def (H : Hypergraph V) (x y : V) :
    commonNeighborCount H x y = (H.neighborSet x ∩ H.neighborSet y).ncard := rfl

/-- Symmetry of `commonNeighborCount`. -/
theorem commonNeighborCount_comm (H : Hypergraph V) (x y : V) :
    commonNeighborCount H x y = commonNeighborCount H y x := by
  simp only [commonNeighborCount_def, Set.inter_comm]

end EdgeCuts

end Papers.arxiv_2608_06029
