module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.UpperBound3Budget

/-!
# Length-3 Upper Bound: Connectors, Component Dichotomy, and Bundle Assignments

This file formalizes the structural decomposition of Section 5.4 of Chukhin, Kulikov, Mihajlin,
and Smal (`arXiv:2608.20018`):
* Connectors `D.connectors`, the set of all zero-budget bundles `D.allBundles`, and weak-component
  trail partitioning `D.compTrails E'`.
* The cut dichotomy showing that every connector-free weak component of `𝒢(S)` is either a single
  isolated loop or a single bundle with its assigned loops (covered by one trail in `ℳ`), while
  every bundle in a connector component shares a `𝒢`-vertex with some connector.
* Endpoint and internal bundle assignments (`D.endpointBundlesAt P`, `D.internalBundlesAt P`,
  `D.bundlePosAt P ⊆ D.freePos P`) and single-trail absorption of endpoint bundles into their
  assigned connector in `ℳ`.

## Main definitions

* `ThreeGreedyDecomp.connectors`, `allBundles`, `compTrails`: connectors, bundles, and weak
  component trail partition.
* `ThreeGreedyDecomp.IsEndpointBundle`, `TouchesConnector`, `endpointOwner`, `internalTarget`,
  `endpointBundlesAt`, `internalBundlesAt`, `bundlePosAt`: endpoint and internal bundle assignments.

## Main results

* `ThreeGreedyDecomp.connector_free_component_single_M_trail`: every connector-free weak component
  of `𝒢(S)` is covered by a single trail in `ℳ`.
* `ThreeGreedyDecomp.bundlePosAt_subset_freePos`: every internally assigned bundle occupies a
  distinct free internal position of its connector.
* `ThreeGreedyDecomp.connector_with_endpointBundles_single_M_trail`: each connector together with
  its endpoint bundles and their assigned loops is covered by a single trail in `ℳ`.

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Section 5.4.
-/

namespace Papers.arxiv_2608_20018

public section

variable {α : Type*} [DecidableEq α] {S : Finset (List α)} {g : List α}

/-! ### Connectors, bundles, and weak-component dichotomy -/

/-- The connectors in `D.cStar`: trails that are open or have positive budget `δ_P > 0`. -/
noncomputable def ThreeGreedyDecomp.connectors (D : ThreeGreedyDecomp S g) :
    Finset (List (List α)) := by
  classical
  exact D.cStar.filter fun P ↦ (deBruijnSubgraph 3 S).IsOpenTrail P ∨ 0 < D.budget P

theorem ThreeGreedyDecomp.mem_connectors_iff (D : ThreeGreedyDecomp S g) {P : List (List α)} :
    P ∈ D.connectors ↔
      P ∈ D.cStar ∧ ((deBruijnSubgraph 3 S).IsOpenTrail P ∨ 0 < D.budget P) := by
  classical simp [ThreeGreedyDecomp.connectors]

/-- The finset of all unordered letter pairs `p` (`|p| = 2`) with nonempty zero-budget bundle. -/
noncomputable def ThreeGreedyDecomp.allBundles (D : ThreeGreedyDecomp S g) : Finset (Finset α) := by
  classical
  exact (D.cStar.filter fun P ↦
    (deBruijnSubgraph 3 S).IsClosedTrail P ∧ D.budget P = 0).image (trailLetters D.a₀)

theorem ThreeGreedyDecomp.mem_allBundles_iff (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {p : Finset α} :
    p ∈ D.allBundles ↔ p.card = 2 ∧ (D.bundle p).Nonempty := by
  classical
  simp only [ThreeGreedyDecomp.allBundles, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨P, ⟨hPc, hcl, hδ⟩, rfl⟩
    obtain ⟨_, h0, _, hlet⟩ := zero_delta_shape hS D hPc hcl hδ
    have hne : trailLetter D.a₀ P 0 ≠ trailLetter D.a₀ P 1 := (mem_transitions_iff.mp h0).2
    refine ⟨by rw [hlet, Finset.card_pair hne], ⟨P, D.mem_bundle_iff.mpr ⟨hPc, hcl, hδ, rfl⟩⟩⟩
  · rintro ⟨_, ⟨P, hP⟩⟩
    obtain ⟨hPc, hcl, hδ, hlet⟩ := D.mem_bundle_iff.mp hP
    exact ⟨P, ⟨hPc, hcl, hδ⟩, hlet⟩

/-- Every `P ∈ D.cStar` is either a connector or belongs to a unique bundle `p ∈ D.allBundles`. -/
theorem ThreeGreedyDecomp.cStar_mem_connectors_or_bundle (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {P : List (List α)} (hP : P ∈ D.cStar) :
    P ∈ D.connectors ∨ ∃ p ∈ D.allBundles, P ∈ D.bundle p := by
  by_cases hconn : P ∈ D.connectors
  · exact Or.inl hconn
  · right
    have hPtr := D.isTrail_of_mem_C (D.mem_cStar_iff.mp hP).1
    have hne : P ≠ [] := ((deBruijnSubgraph 3 S).isTrail_iff.mp hPtr).1
    have hnot : ¬ ((deBruijnSubgraph 3 S).IsOpenTrail P ∨ 0 < D.budget P) :=
      fun h ↦ hconn (D.mem_connectors_iff.mpr ⟨hP, h⟩)
    push Not at hnot
    have hcl : (deBruijnSubgraph 3 S).IsClosedTrail P := by
      by_contra hnc
      exact hnot.1 (((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail hne).mpr hnc)
    have hδ : D.budget P = 0 := Nat.eq_zero_of_le_zero hnot.2
    have hPb : P ∈ D.bundle (trailLetters D.a₀ P) := D.mem_bundle_iff.mpr ⟨hP, hcl, hδ, rfl⟩
    obtain ⟨_, h0, _, hlet⟩ := zero_delta_shape hS D hP hcl hδ
    have hcard : (trailLetters D.a₀ P).card = 2 := by
      rw [hlet, Finset.card_pair (mem_transitions_iff.mp h0).2]
    exact ⟨trailLetters D.a₀ P, (D.mem_allBundles_iff hS).mpr ⟨hcard, ⟨P, hPb⟩⟩, hPb⟩

/-- Distinct bundles have disjoint edge sets (together with their assigned loops). -/
theorem ThreeGreedyDecomp.disjoint_bundle_union_loops (D : ThreeGreedyDecomp S g)
    {p₁ p₂ : Finset α} (hne : p₁ ≠ p₂) :
    Disjoint (D.bundle p₁ ∪ D.bundleLoops p₁) (D.bundle p₂ ∪ D.bundleLoops p₂) := by
  rw [Finset.disjoint_left]
  intro Q h1 h2
  rcases Finset.mem_union.mp h1 with h1b | h1l <;> rcases Finset.mem_union.mp h2 with h2b | h2l
  · exact hne ((D.mem_bundle_iff.mp h1b).2.2.2.symm.trans (D.mem_bundle_iff.mp h2b).2.2.2)
  · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp h2l
    exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_bundle_iff.mp h1b).1
      (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)
  · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp h1l
    exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_bundle_iff.mp h2b).1
      (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)
  · obtain ⟨R₁, hR₁, hL₁⟩ := D.mem_bundleLoops_iff.mp h1l
    obtain ⟨R₂, hR₂, hL₂⟩ := D.mem_bundleLoops_iff.mp h2l
    have hReq : R₁ = R₂ :=
      (D.mem_assignedLoopsAt_iff.mp hL₁).2.symm.trans (D.mem_assignedLoopsAt_iff.mp hL₂).2
    exact hne ((D.mem_bundle_iff.mp hR₁).2.2.2.symm.trans
      (hReq ▸ (D.mem_bundle_iff.mp hR₂).2.2.2))

/-- Trails in `D.C` whose edges all lie in a weak component `E'` of `𝒢(S)`. -/
noncomputable def ThreeGreedyDecomp.compTrails (D : ThreeGreedyDecomp S g)
    (E' : Finset (List α)) : Finset (List (List α)) := by
  classical
  exact D.C.filter fun P ↦ ∀ e ∈ P, e ∈ E'

theorem ThreeGreedyDecomp.mem_compTrails_iff (D : ThreeGreedyDecomp S g)
    {E' : Finset (List α)} {P : List (List α)} :
    P ∈ D.compTrails E' ↔ P ∈ D.C ∧ ∀ e ∈ P, e ∈ E' := by
  classical simp [ThreeGreedyDecomp.compTrails]

/-- If a trail `P ∈ D.C` has any vertex in a weak component `E'`, then `P ∈ D.compTrails E'`. -/
theorem ThreeGreedyDecomp.mem_compTrails_of_vertex_mem (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {E' : Finset (List α)}
    (hE' : E' ∈ (deBruijnSubgraph 3 S).weakComponentEdgeSets)
    {P : List (List α)} (hP : P ∈ D.C) {v : List α}
    (hvP : v ∈ trailVertexSet D.a₀ P)
    (hvE : v ∈ ((deBruijnSubgraph 3 S).restrict E').vertices) :
    P ∈ D.compTrails E' := by
  set G := deBruijnSubgraph 3 S
  have hPtr := D.isTrail_of_mem_C hP
  obtain ⟨e₀, he₀P, hst₀⟩ := (mem_trailVertexSet_iff_exists_edge hS hPtr).mp hvP
  obtain ⟨e₁, he₁E, hst₁⟩ := (G.restrict E').mem_vertices_iff.mp hvE
  simp only [FinMultidigraph.restrict_edges, FinMultidigraph.restrict_src,
    FinMultidigraph.restrict_tgt] at he₁E hst₁
  obtain ⟨e₂, _, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
  have he₀G : e₀ ∈ G.edges := (G.isTrail_iff.mp hPtr).2.2.1 e₀ he₀P
  have he₁G : e₁ ∈ G.edges := (G.mem_componentEdges_iff.mp he₁E).1
  have hr₂₁ : G.WeakReach (G.src e₂) (G.src e₁) := (G.mem_componentEdges_iff.mp he₁E).2
  have hr₁v : G.WeakReach (G.src e₁) v := by
    rcases hst₁ with rfl | rfl
    · exact G.weakReach_refl _
    · exact G.weakReach_src_tgt he₁G
  have hr₀v : G.WeakReach (G.src e₀) v := by
    rcases hst₀ with rfl | rfl
    · exact G.weakReach_refl _
    · exact G.weakReach_src_tgt he₀G
  refine D.mem_compTrails_iff.mpr ⟨hP, fun e heP ↦ G.mem_componentEdges_iff.mpr
    ⟨(G.isTrail_iff.mp hPtr).2.2.1 e heP, ?_⟩⟩
  have hr₀e : G.WeakReach (G.src e₀) (G.src e) := G.weakReach_of_mem_isTrail hPtr he₀P heP
  exact G.weakReach_trans (G.weakReach_trans hr₂₁ hr₁v)
    (G.weakReach_trans (G.weakReach_symm hr₀v) hr₀e)

/-- Every vertex of a trail `P ∈ D.compTrails E'` is an active vertex of `𝒢(S).restrict E'`. -/
theorem ThreeGreedyDecomp.trailVertexSet_subset_comp_vertices (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {E' : Finset (List α)} {P : List (List α)}
    (hP : P ∈ D.compTrails E') :
    trailVertexSet D.a₀ P ⊆ ((deBruijnSubgraph 3 S).restrict E').vertices := by
  intro v hv
  obtain ⟨hPC, hPE⟩ := D.mem_compTrails_iff.mp hP
  obtain ⟨e, heP, hst⟩ := (mem_trailVertexSet_iff_exists_edge hS (D.isTrail_of_mem_C hPC)).mp hv
  rw [((deBruijnSubgraph 3 S).restrict E').mem_vertices_iff]
  exact ⟨e, by simp [hPE e heP], by simpa using hst⟩

/-- Every edge of `𝒢(S)` in a weak component `E'` belongs to some trail in `D.compTrails E'`. -/
theorem ThreeGreedyDecomp.exists_mem_compTrails_of_mem_edge (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {E' : Finset (List α)}
    (hE' : E' ∈ (deBruijnSubgraph 3 S).weakComponentEdgeSets)
    {e : List α} (he : e ∈ E') : ∃ P ∈ D.compTrails E', e ∈ P := by
  set G := deBruijnSubgraph 3 S
  have hcov := G.isTrailCover_iff.mp (G.isMaximalTrailCover_iff.mp D.maxTrailCover).1
  obtain ⟨P, hPC, heP⟩ := hcov.2.2 e ((G.mem_weakComponentEdgeSets_nonempty hE').2 he)
  have hvP : G.src e ∈ trailVertexSet D.a₀ P :=
    (mem_trailVertexSet_iff_exists_edge hS (D.isTrail_of_mem_C hPC)).mpr ⟨e, heP, Or.inl rfl⟩
  have hvE : G.src e ∈ (G.restrict E').vertices :=
    (G.restrict E').mem_vertices_iff.mpr ⟨e, by simp [he], Or.inl (by simp)⟩
  exact ⟨P, D.mem_compTrails_of_vertex_mem hS hE' hPC hvP hvE, heP⟩

/-- Cut lemma on `bundleVertices p`: any trail `Q ∈ D.C` outside `D.bundle p ∪ D.bundleLoops p`
that shares a `𝒢`-vertex with `D.bundleVertices p` MUST be a connector. -/
theorem ThreeGreedyDecomp.mem_connectors_of_vertex_mem_bundleVertices (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {p : Finset α} {Q : List (List α)}
    (hQC : Q ∈ D.C) (hQnot : Q ∉ D.bundle p ∪ D.bundleLoops p) {v : List α}
    (hvQ : v ∈ trailVertexSet D.a₀ Q) (hvB : v ∈ D.bundleVertices p) :
    Q ∈ D.connectors := by
  have hnotB : Q ∉ D.bundle p := fun h ↦ hQnot (Finset.mem_union_left _ h)
  have hnotL : Q ∉ D.bundleLoops p := fun h ↦ hQnot (Finset.mem_union_right _ h)
  have hQ_union : Q ∈ D.cStar ∪ D.loops := D.cStar_union_loops ▸ hQC
  rcases Finset.mem_union.mp hQ_union with hQc | hQl
  · rcases D.cStar_mem_connectors_or_bundle hS hQc with hconn | ⟨p', _, hQp'⟩
    · exact hconn
    · exfalso
      have hne : p ≠ p' := fun heq ↦ hnotB (heq ▸ hQp')
      have hvB' : v ∈ D.bundleVertices p' := D.mem_bundleVertices_iff.mpr ⟨Q, hQp', hvQ⟩
      exact Finset.disjoint_left.mp (D.bundle_vertexSet_disjoint hS hne) hvB hvB'
  · exfalso
    obtain ⟨c, hc⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C hQC)).mp
      (D.mem_loops_iff.mp hQl).2
    have hvc : v = [c, c] := by
      obtain ⟨e, heQ, hst⟩ :=
        (mem_trailVertexSet_iff_exists_edge hS (D.isTrail_of_mem_C hQC)).mp hvQ
      rw [hc, List.mem_singleton] at heQ; subst heQ
      simp only [deBruijnSubgraph_src, deBruijnSubgraph_tgt] at hst
      rcases hst with rfl | rfl <;> rfl
    subst hvc
    obtain ⟨P, hPb, hvP⟩ := D.mem_bundleVertices_iff.mp hvB
    obtain ⟨hPc, hcl, hδ, _⟩ := D.mem_bundle_iff.mp hPb
    have hLass : [[c, c, c]] ∈ D.assignedLoopsAt P :=
      (zero_delta_vertex_structure hS D hPc hcl hδ).2.2.2.2 c hvP
    exact hnotL (D.mem_bundleLoops_iff.mpr ⟨P, hPb, hc ▸ hLass⟩)

/-- All trails in `D.bundle p ∪ D.bundleLoops p` lie in the same weak component `E'`. -/
theorem ThreeGreedyDecomp.bundle_union_loops_subset_compTrails (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {E' : Finset (List α)}
    (hE' : E' ∈ (deBruijnSubgraph 3 S).weakComponentEdgeSets)
    {p : Finset α} (hp : p ∈ D.allBundles)
    {P₀ : List (List α)} (hP₀b : P₀ ∈ D.bundle p) (hP₀c : P₀ ∈ D.compTrails E') :
    D.bundle p ∪ D.bundleLoops p ⊆ D.compTrails E' := by
  obtain ⟨hp_card, _⟩ := (D.mem_allBundles_iff hS).mp hp
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hp_card
  have hQ_visits_ab : ∀ Q ∈ D.bundle {a, b}, [a, b] ∈ trailVertexSet D.a₀ Q := by
    intro Q hQb
    obtain ⟨hQc, hcl, hδ, _⟩ := D.mem_bundle_iff.mp hQb
    have hvs := zero_delta_vertex_structure hS D hQc hcl hδ
    rcases (D.bundle_card_le_two (a := a) (b := b) hS).2 Q hQb with ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [trailVertex_eq] at hr; simp only [List.cons.injEq, and_true] at hr
      simpa [hr.1, hr.2] using hvs.2.1
    · rw [trailVertex_eq] at hr; simp only [List.cons.injEq, and_true] at hr
      simpa [hr.1, hr.2] using hvs.2.2.1
  have hab_E' : [a, b] ∈ ((deBruijnSubgraph 3 S).restrict E').vertices :=
    D.trailVertexSet_subset_comp_vertices hS hP₀c (hQ_visits_ab P₀ hP₀b)
  have hB_sub : D.bundle {a, b} ⊆ D.compTrails E' := fun Q hQb ↦
    D.mem_compTrails_of_vertex_mem hS hE' (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQb).1).1
      (hQ_visits_ab Q hQb) hab_E'
  intro Q hQ
  rcases Finset.mem_union.mp hQ with hQb | hQl
  · exact hB_sub hQb
  · obtain ⟨P, hPb, hLP⟩ := D.mem_bundleLoops_iff.mp hQl
    obtain ⟨hLni, hLP_eq⟩ := D.mem_assignedLoopsAt_iff.mp hLP
    have hspec := D.assignTarget_spec hLni
    have hLC : Q ∈ D.C := (D.mem_loops_iff.mp (D.nonIsoLoops_subset_loops hLni)).1
    have hvQ : trailVertex D.a₀ Q 0 ∈ trailVertexSet D.a₀ Q :=
      mem_trailVertexSet_iff.mpr ⟨0, Nat.zero_le _, rfl⟩
    have hvP : trailVertex D.a₀ Q 0 ∈ trailVertexSet D.a₀ P := by
      rw [← hspec.2.2.2, hLP_eq]
      exact mem_trailVertexSet_iff.mpr
        ⟨(D.assignTarget Q).2, le_of_lt (hLP_eq ▸ hspec.2.2.1), rfl⟩
    exact D.mem_compTrails_of_vertex_mem hS hE' hLC hvQ
      (D.trailVertexSet_subset_comp_vertices hS (hB_sub hPb) hvP)

/-- Core cut step: if a bundle `p` has a trail in `E'` and `E'` also contains a trail `R` outside
`D.bundle p ∪ D.bundleLoops p`, then some connector in `E'` shares a `𝒢`-vertex with `p`. -/
theorem ThreeGreedyDecomp.exists_connector_sharing_vertex (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {E' : Finset (List α)}
    (hE' : E' ∈ (deBruijnSubgraph 3 S).weakComponentEdgeSets)
    {p : Finset α} (_hp : p ∈ D.allBundles)
    {P₀ : List (List α)} (hP₀b : P₀ ∈ D.bundle p) (hP₀c : P₀ ∈ D.compTrails E')
    {R : List (List α)} (hRc : R ∈ D.compTrails E')
    (hRnot : R ∉ D.bundle p ∪ D.bundleLoops p) :
    ∃ P ∈ D.connectors, P ∈ D.compTrails E' ∧
      ∃ v, v ∈ trailVertexSet D.a₀ P ∧ v ∈ D.bundleVertices p := by
  set G := deBruijnSubgraph 3 S
  have hconn := G.isWeaklyConnected_restrict_component hE'
  have hP₀tr := D.isTrail_of_mem_C (D.mem_compTrails_iff.mp hP₀c).1
  obtain ⟨e₁, he₁P⟩ := List.exists_mem_of_ne_nil P₀ (G.isTrail_iff.mp hP₀tr).1
  have hu_B : G.src e₁ ∈ D.bundleVertices p := D.mem_bundleVertices_iff.mpr ⟨P₀, hP₀b,
    (mem_trailVertexSet_iff_exists_edge hS hP₀tr).mpr ⟨e₁, he₁P, Or.inl rfl⟩⟩
  have hu_E : G.src e₁ ∈ (G.restrict E').vertices :=
    (G.restrict E').mem_vertices_iff.mpr
      ⟨e₁, by simp [(D.mem_compTrails_iff.mp hP₀c).2 e₁ he₁P], Or.inl (by simp)⟩
  have hRtr := D.isTrail_of_mem_C (D.mem_compTrails_iff.mp hRc).1
  obtain ⟨e₂, he₂R⟩ := List.exists_mem_of_ne_nil R (G.isTrail_iff.mp hRtr).1
  have hv_R : G.src e₂ ∈ trailVertexSet D.a₀ R :=
    (mem_trailVertexSet_iff_exists_edge hS hRtr).mpr ⟨e₂, he₂R, Or.inl rfl⟩
  have hv_E : G.src e₂ ∈ (G.restrict E').vertices :=
    (G.restrict E').mem_vertices_iff.mpr
      ⟨e₂, by simp [(D.mem_compTrails_iff.mp hRc).2 e₂ he₂R], Or.inl (by simp)⟩
  by_cases hv_B : G.src e₂ ∈ D.bundleVertices p
  · exact ⟨R, D.mem_connectors_of_vertex_mem_bundleVertices hS (D.mem_compTrails_iff.mp hRc).1
      hRnot hv_R hv_B, hRc, G.src e₂, hv_R, hv_B⟩
  · have hreach := ((G.restrict E').isWeaklyConnected_iff.mp hconn).2 _ hu_E _ hv_E
    obtain ⟨e, heE, hcross⟩ := (G.restrict E').exists_edge_crossing_of_weakReach hreach hu_B hv_B
    simp only [FinMultidigraph.restrict_edges, FinMultidigraph.restrict_src,
      FinMultidigraph.restrict_tgt] at heE hcross
    obtain ⟨Q, hQc, heQ⟩ := D.exists_mem_compTrails_of_mem_edge hS hE' heE
    have hQC : Q ∈ D.C := (D.mem_compTrails_iff.mp hQc).1
    have hQtr := D.isTrail_of_mem_C hQC
    have hQnot : Q ∉ D.bundle p ∪ D.bundleLoops p := by
      intro hQin
      rcases Finset.mem_union.mp hQin with hQb | hQl
      · have hs : G.src e ∈ D.bundleVertices p := D.mem_bundleVertices_iff.mpr ⟨Q, hQb,
          (mem_trailVertexSet_iff_exists_edge hS hQtr).mpr ⟨e, heQ, Or.inl rfl⟩⟩
        have ht : G.tgt e ∈ D.bundleVertices p := D.mem_bundleVertices_iff.mpr ⟨Q, hQb,
          (mem_trailVertexSet_iff_exists_edge hS hQtr).mpr ⟨e, heQ, Or.inr rfl⟩⟩
        rcases hcross with ⟨_, hnt⟩ | ⟨hns, _⟩
        · exact hnt ht
        · exact hns hs
      · obtain ⟨_, _, hLP⟩ := D.mem_bundleLoops_iff.mp hQl
        obtain ⟨hLni, _⟩ := D.mem_assignedLoopsAt_iff.mp hLP
        obtain ⟨c, hc⟩ := (isLoop_iff_exists_triple hS hQtr).mp
          (D.mem_loops_iff.mp (D.nonIsoLoops_subset_loops hLni)).2
        rw [hc, List.mem_singleton] at heQ; subst heQ
        simp only [G, deBruijnSubgraph_src, deBruijnSubgraph_tgt] at hcross
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 h1
        · exact h1 h2
    rcases hcross with ⟨hs, _⟩ | ⟨_, ht⟩
    · have hvQ : G.src e ∈ trailVertexSet D.a₀ Q :=
        (mem_trailVertexSet_iff_exists_edge hS hQtr).mpr ⟨e, heQ, Or.inl rfl⟩
      exact ⟨Q, D.mem_connectors_of_vertex_mem_bundleVertices hS hQC hQnot hvQ hs,
        hQc, G.src e, hvQ, hs⟩
    · have hvQ : G.tgt e ∈ trailVertexSet D.a₀ Q :=
        (mem_trailVertexSet_iff_exists_edge hS hQtr).mpr ⟨e, heQ, Or.inr rfl⟩
      exact ⟨Q, D.mem_connectors_of_vertex_mem_bundleVertices hS hQC hQnot hvQ ht,
        hQc, G.tgt e, hvQ, ht⟩

/-- Every connector-free weak component `E'` of `𝒢(S)` has its trails `D.compTrails E'` covered
by a single trail in `D.M`. -/
theorem ThreeGreedyDecomp.connector_free_component_single_M_trail (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {E' : Finset (List α)}
    (hE' : E' ∈ (deBruijnSubgraph 3 S).weakComponentEdgeSets)
    (hno : ∀ P ∈ D.connectors, P ∉ D.compTrails E') :
    ∃ T : List (List (List α)), D.M.IsTrail T ∧ T.toFinset = D.compTrails E' := by
  set G := deBruijnSubgraph 3 S
  obtain ⟨e₀, he₀⟩ := (G.mem_weakComponentEdgeSets_nonempty hE').1
  obtain ⟨P₀, hP₀c, _⟩ := D.exists_mem_compTrails_of_mem_edge hS hE' he₀
  have hP₀C : P₀ ∈ D.C := (D.mem_compTrails_iff.mp hP₀c).1
  by_cases hiso : P₀ ∈ D.isoLoops
  · obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C hP₀C)).mp
      (D.mem_loops_iff.mp (D.mem_isoLoops_iff.mp hiso).1).2
    have hcomp := D.isoLoop_componentEdges hS hiso ha
    have hE'_eq : E' = {[a, a, a]} := by
      have haE : [a, a, a] ∈ E' := (D.mem_compTrails_iff.mp hP₀c).2 [a, a, a] (by simp [ha])
      obtain ⟨e₂, _, rfl⟩ := G.mem_weakComponentEdgeSets_iff.mp hE'
      have hreach := (G.mem_componentEdges_iff.mp haE).2
      rw [G.componentEdges_eq_of_weakReach hreach]
      simpa [G, deBruijnSubgraph_src] using hcomp
    refine ⟨[P₀], D.M.isTrail_singleton (by rw [D.M_edges]; exact hP₀C), ?_⟩
    ext Q
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
    constructor
    · rintro rfl; exact hP₀c
    · intro hQc
      have hQC := (D.mem_compTrails_iff.mp hQc).1
      obtain ⟨e, heQ⟩ := List.exists_mem_of_ne_nil Q (G.isTrail_iff.mp (D.isTrail_of_mem_C hQC)).1
      have he_eq : e = [a, a, a] :=
        Finset.mem_singleton.mp (hE'_eq ▸ (D.mem_compTrails_iff.mp hQc).2 e heQ)
      subst he_eq
      by_contra hne
      have hcov := G.isTrailCover_iff.mp (G.isMaximalTrailCover_iff.mp D.maxTrailCover).1
      exact hcov.2.1 Q hQC P₀ hP₀C hne heQ (by simp [ha])
  · have hex_b : ∃ p ∈ D.allBundles, ∃ P₁ ∈ D.bundle p, P₁ ∈ D.compTrails E' := by
      rcases Finset.mem_union.mp (D.cStar_union_loops ▸ hP₀C) with hP₀star | hP₀loop
      · rcases D.cStar_mem_connectors_or_bundle hS hP₀star with hconn | ⟨p, hp, hP₀b⟩
        · exact absurd hP₀c (hno P₀ hconn)
        · exact ⟨p, hp, P₀, hP₀b, hP₀c⟩
      · have hni : P₀ ∈ D.nonIsoLoops := D.mem_nonIsoLoops_iff.mpr (by
          by_contra h; exact hiso (D.mem_isoLoops_iff.mpr ⟨hP₀loop, h⟩))
        have hspec := D.assignTarget_spec hni
        set P₁ := (D.assignTarget P₀).1
        have hP₁C : P₁ ∈ D.C := (D.mem_cStar_iff.mp hspec.1).1
        have hv0 : trailVertex D.a₀ P₀ 0 ∈ (G.restrict E').vertices :=
          D.trailVertexSet_subset_comp_vertices hS hP₀c
            (mem_trailVertexSet_iff.mpr ⟨0, Nat.zero_le _, rfl⟩)
        have hv1 : trailVertex D.a₀ P₀ 0 ∈ trailVertexSet D.a₀ P₁ := by
          rw [← hspec.2.2.2]
          exact mem_trailVertexSet_iff.mpr ⟨(D.assignTarget P₀).2, le_of_lt hspec.2.2.1, rfl⟩
        have hP₁c : P₁ ∈ D.compTrails E' :=
          D.mem_compTrails_of_vertex_mem hS hE' hP₁C hv1 hv0
        rcases D.cStar_mem_connectors_or_bundle hS hspec.1 with hconn | ⟨p, hp, hP₁b⟩
        · exact absurd hP₁c (hno P₁ hconn)
        · exact ⟨p, hp, P₁, hP₁b, hP₁c⟩
    obtain ⟨p, hp, P₁, hP₁b, hP₁c⟩ := hex_b
    have hsub := D.bundle_union_loops_subset_compTrails hS hE' hp hP₁b hP₁c
    have heq_comp : D.compTrails E' = D.bundle p ∪ D.bundleLoops p := by
      refine Finset.Subset.antisymm (fun R hRc ↦ ?_) hsub
      by_contra hRnot
      obtain ⟨P, hPconn, hPc, _⟩ := D.exists_connector_sharing_vertex hS hE' hp hP₁b hP₁c hRc hRnot
      exact hno P hPconn hPc
    obtain ⟨hp_card, hne⟩ := (D.mem_allBundles_iff hS).mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp_card
    obtain ⟨T, hTtr, hTfin, _⟩ := D.bundle_exists_single_M_trail hS hab hne
    exact ⟨T, hTtr, hTfin.trans heq_comp.symm⟩

/-! ### Endpoint and internal bundle assignments -/

/-- Whether a bundle `p` shares an endpoint (`P_0` or `P_{e(P)}`) with some connector `P`. -/
def ThreeGreedyDecomp.IsEndpointBundle (D : ThreeGreedyDecomp S g) (p : Finset α) : Prop :=
  ∃ P ∈ D.connectors,
    trailVertex D.a₀ P 0 ∈ D.bundleVertices p ∨
      trailVertex D.a₀ P P.length ∈ D.bundleVertices p

theorem ThreeGreedyDecomp.isEndpointBundle_iff (D : ThreeGreedyDecomp S g) {p : Finset α} :
    D.IsEndpointBundle p ↔
      ∃ P ∈ D.connectors,
        trailVertex D.a₀ P 0 ∈ D.bundleVertices p ∨
          trailVertex D.a₀ P P.length ∈ D.bundleVertices p := Iff.rfl

/-- Whether a bundle `p` shares ANY `𝒢`-vertex with some connector `P`. -/
def ThreeGreedyDecomp.TouchesConnector (D : ThreeGreedyDecomp S g) (p : Finset α) : Prop :=
  ∃ P ∈ D.connectors, ∃ i ≤ P.length, trailVertex D.a₀ P i ∈ D.bundleVertices p

theorem ThreeGreedyDecomp.touchesConnector_iff (D : ThreeGreedyDecomp S g) {p : Finset α} :
    D.TouchesConnector p ↔
      ∃ P ∈ D.connectors, ∃ i ≤ P.length, trailVertex D.a₀ P i ∈ D.bundleVertices p := Iff.rfl

/-- A bundle `p` sharing a `𝒢`-vertex with a connector but NO endpoint has an internal visit on
some connector. -/
theorem ThreeGreedyDecomp.exists_internal_of_touches_not_endpoint (D : ThreeGreedyDecomp S g)
    {p : Finset α} (ht : D.TouchesConnector p) (hne : ¬ D.IsEndpointBundle p) :
    ∃ P ∈ D.connectors, ∃ i, 0 < i ∧ i < P.length ∧ trailVertex D.a₀ P i ∈ D.bundleVertices p := by
  obtain ⟨P, hP, i, hi, hv⟩ := ht
  have hi0 : i ≠ 0 := fun h ↦ hne ⟨P, hP, Or.inl (h ▸ hv)⟩
  have hiL : i ≠ P.length := fun h ↦ hne ⟨P, hP, Or.inr (h ▸ hv)⟩
  exact ⟨P, hP, i, by omega, by omega, hv⟩

/-- Chosen connector owning an endpoint bundle `p`. -/
noncomputable def ThreeGreedyDecomp.endpointOwner (D : ThreeGreedyDecomp S g)
    (p : Finset α) : List (List α) := by
  classical
  exact if h : D.IsEndpointBundle p then Classical.choose h else []

theorem ThreeGreedyDecomp.endpointOwner_spec (D : ThreeGreedyDecomp S g) {p : Finset α}
    (h : D.IsEndpointBundle p) :
    D.endpointOwner p ∈ D.connectors ∧
      (trailVertex D.a₀ (D.endpointOwner p) 0 ∈ D.bundleVertices p ∨
        trailVertex D.a₀ (D.endpointOwner p) (D.endpointOwner p).length ∈ D.bundleVertices p) := by
  classical
  simp only [ThreeGreedyDecomp.endpointOwner, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Chosen `(P, i)` receiving an internal bundle `p`. -/
noncomputable def ThreeGreedyDecomp.internalTarget (D : ThreeGreedyDecomp S g)
    (p : Finset α) : List (List α) × ℕ := by
  classical
  exact if h : D.TouchesConnector p ∧ ¬ D.IsEndpointBundle p then
    let hex := D.exists_internal_of_touches_not_endpoint h.1 h.2
    let P := Classical.choose hex
    let hP := Classical.choose_spec hex
    let i := Classical.choose hP.2
    (P, i)
  else ([], 0)

theorem ThreeGreedyDecomp.internalTarget_spec (D : ThreeGreedyDecomp S g) {p : Finset α}
    (ht : D.TouchesConnector p) (hne : ¬ D.IsEndpointBundle p) :
    (D.internalTarget p).1 ∈ D.connectors ∧
      0 < (D.internalTarget p).2 ∧
      (D.internalTarget p).2 < (D.internalTarget p).1.length ∧
      trailVertex D.a₀ (D.internalTarget p).1 (D.internalTarget p).2 ∈ D.bundleVertices p := by
  classical
  have h : D.TouchesConnector p ∧ ¬ D.IsEndpointBundle p := ⟨ht, hne⟩
  unfold ThreeGreedyDecomp.internalTarget
  simp only [h]
  have hex := D.exists_internal_of_touches_not_endpoint ht hne
  exact ⟨(Classical.choose_spec hex).1, Classical.choose_spec (Classical.choose_spec hex).2⟩

/-- Endpoint bundles assigned to connector `P`. -/
noncomputable def ThreeGreedyDecomp.endpointBundlesAt (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset (Finset α) := by
  classical
  exact D.allBundles.filter fun p ↦ D.IsEndpointBundle p ∧ D.endpointOwner p = P

theorem ThreeGreedyDecomp.mem_endpointBundlesAt_iff (D : ThreeGreedyDecomp S g)
    {P : List (List α)} {p : Finset α} :
    p ∈ D.endpointBundlesAt P ↔
      p ∈ D.allBundles ∧ D.IsEndpointBundle p ∧ D.endpointOwner p = P := by
  classical simp [ThreeGreedyDecomp.endpointBundlesAt]

/-- Internal bundles assigned to connector `P`. -/
noncomputable def ThreeGreedyDecomp.internalBundlesAt (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset (Finset α) := by
  classical
  exact D.allBundles.filter fun p ↦
    D.TouchesConnector p ∧ ¬ D.IsEndpointBundle p ∧ (D.internalTarget p).1 = P

theorem ThreeGreedyDecomp.mem_internalBundlesAt_iff (D : ThreeGreedyDecomp S g)
    {P : List (List α)} {p : Finset α} :
    p ∈ D.internalBundlesAt P ↔
      p ∈ D.allBundles ∧ D.TouchesConnector p ∧ ¬ D.IsEndpointBundle p ∧
        (D.internalTarget p).1 = P := by
  classical simp [ThreeGreedyDecomp.internalBundlesAt]

/-- The set `B_P` of internal positions of connector `P` assigned to internal bundles. -/
noncomputable def ThreeGreedyDecomp.bundlePosAt (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset ℕ :=
  (D.internalBundlesAt P).image fun p ↦ (D.internalTarget p).2

theorem ThreeGreedyDecomp.mem_bundlePosAt_iff (D : ThreeGreedyDecomp S g)
    {P : List (List α)} {i : ℕ} :
    i ∈ D.bundlePosAt P ↔ ∃ p ∈ D.internalBundlesAt P, (D.internalTarget p).2 = i := by
  simp [ThreeGreedyDecomp.bundlePosAt]

theorem ThreeGreedyDecomp.bundlePosAt_subset_freePos (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {P : List (List α)} (hP : P ∈ D.connectors) :
    D.bundlePosAt P ⊆ D.freePos P := by
  classical
  intro i hi
  obtain ⟨p, hp, rfl⟩ := D.mem_bundlePosAt_iff.mp hi
  obtain ⟨_, ht, hne, htargetP⟩ := D.mem_internalBundlesAt_iff.mp hp
  have hspec := D.internalTarget_spec ht hne
  rw [D.mem_freePos_iff]
  refine ⟨hspec.2.1, htargetP ▸ hspec.2.2.1, ?_⟩
  intro hused
  obtain ⟨L, hL, hiL⟩ := D.mem_usedPos_iff.mp hused
  obtain ⟨hLni, hLP⟩ := D.mem_assignedLoopsAt_iff.mp hL
  have hLspec := D.assignTarget_spec hLni
  have hLloops := D.nonIsoLoops_subset_loops hLni
  obtain ⟨c, hc⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
    (D.mem_loops_iff.mp hLloops).1)).mp (D.mem_loops_iff.mp hLloops).2
  have hvL : trailVertex D.a₀ L 0 = [c, c] := by
    rw [hc]
    exact trailVertex_singleton_triple hS
      (hc ▸ D.isTrail_of_mem_C (D.mem_loops_iff.mp hLloops).1)
  have hvP : trailVertex D.a₀ P (D.internalTarget p).2 = [c, c] := by
    rw [← hiL, ← hLP, hLspec.2.2.2, hvL]
  have hccB : [c, c] ∈ D.bundleVertices p := by
    rw [← hvP, ← htargetP]; exact hspec.2.2.2
  obtain ⟨Q, hQb, hccQ⟩ := D.mem_bundleVertices_iff.mp hccB
  obtain ⟨hQc, hQcl, hQδ, _⟩ := D.mem_bundle_iff.mp hQb
  have hLQ : [[c, c, c]] ∈ D.assignedLoopsAt Q :=
    (zero_delta_vertex_structure hS D hQc hQcl hQδ).2.2.2.2 c hccQ
  have hPQ : P = Q := hLP.symm.trans (D.mem_assignedLoopsAt_iff.mp (hc ▸ hLQ)).2
  subst hPQ
  have hnot_open : ¬ (deBruijnSubgraph 3 S).IsOpenTrail P :=
    fun ho ↦ ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
      ((deBruijnSubgraph 3 S).isTrail_iff.mp (D.isTrail_of_mem_C (D.mem_cStar_iff.mp hQc).1)).1).mp
      ho hQcl
  rcases (D.mem_connectors_iff.mp hP).2 with ho | hpos
  · exact hnot_open ho
  · omega

theorem ThreeGreedyDecomp.card_bundlePosAt (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : (D.bundlePosAt P).card = (D.internalBundlesAt P).card := by
  classical
  unfold ThreeGreedyDecomp.bundlePosAt
  rw [Finset.card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  obtain ⟨_, ht₁, hne₁, hP₁⟩ := D.mem_internalBundlesAt_iff.mp hp₁
  obtain ⟨_, ht₂, hne₂, hP₂⟩ := D.mem_internalBundlesAt_iff.mp hp₂
  by_contra hne
  have hv1 := (D.internalTarget_spec ht₁ hne₁).2.2.2
  have hv2 := (D.internalTarget_spec ht₂ hne₂).2.2.2
  rw [hP₁] at hv1; rw [hP₂, ← heq] at hv2
  exact Finset.disjoint_left.mp (D.bundle_vertexSet_disjoint hS hne) hv1 hv2

/-- Endpoint bundle structure: if a bundle `p ∈ D.allBundles` contains an endpoint `v` (`P_0` or
`P_{e(P)}`) of a connector `P`, then `v = [a, b]` with `a ≠ b`, `p = {a, b}`, and `D.bundle p`
consists of a single trail `Q` rooted at `[b, a]`. -/
theorem ThreeGreedyDecomp.endpoint_bundle_singleton_root (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {p : Finset α} (hp : p ∈ D.allBundles)
    {P : List (List α)} (hP : P ∈ D.connectors) {i : ℕ} (hi : i = 0 ∨ i = P.length)
    (hv : trailVertex D.a₀ P i ∈ D.bundleVertices p) :
    let a := trailLetter D.a₀ P i
    let b := trailLetter D.a₀ P (i + 1)
    a ≠ b ∧ p = {a, b} ∧
      ∃ Q, D.bundle p = {Q} ∧ trailVertex D.a₀ Q 0 = [b, a] := by
  classical
  have hPC : P ∈ D.C := (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
  have hPtr := D.isTrail_of_mem_C hPC
  have hmax := ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).2
  obtain ⟨Q₀, hQ₀b, hvQ₀⟩ := D.mem_bundleVertices_iff.mp hv
  obtain ⟨hQ₀c, hQ₀cl, hQ₀δ, hQ₀let⟩ := D.mem_bundle_iff.mp hQ₀b
  obtain ⟨_, _, _, hQ₀v, hQ₀loop⟩ := zero_delta_vertex_structure hS D hQ₀c hQ₀cl hQ₀δ
  have hnot_const : trailLetter D.a₀ P i ≠ trailLetter D.a₀ P (i + 1) := by
    intro heq
    set c := trailLetter D.a₀ P i
    have hcc : [c, c] ∈ trailVertexSet D.a₀ Q₀ := by
      rw [trailVertex_eq, ← heq] at hvQ₀; exact hvQ₀
    have hLass := hQ₀loop c hcc
    have hLloops := D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hLass).1
    have hLC : [[c, c, c]] ∈ D.C := (D.mem_loops_iff.mp hLloops).1
    have hLneP : [[c, c, c]] ≠ P := fun h ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
      (D.mem_connectors_iff.mp hP).1 (h ▸ hLloops)
    have hvP : trailVertex D.a₀ P i = [c, c] := by rw [trailVertex_eq, ← heq]
    have hLtr := D.isTrail_of_mem_C hLC
    have hLst : (deBruijnSubgraph 3 S).IsTrailStart [[c, c, c]] [c, c] :=
      (isTrailStart_iff_trailVertex (a₀ := D.a₀) hS hLtr).mpr (trailVertex_singleton_triple hS hLtr)
    have hLen : (deBruijnSubgraph 3 S).IsTrailEnd [[c, c, c]] [c, c] :=
      (isTrailEnd_iff_trailVertex (a₀ := D.a₀) hS hLtr).mpr (by
        rw [← (isClosedTrail_iff_trailVertex (a₀ := D.a₀) hS hLtr).mp
          (D.mem_loops_iff.mp hLloops).2.1]
        exact trailVertex_singleton_triple hS hLtr)
    rcases hi with rfl | rfl
    · exact hmax [[c, c, c]] hLC P hPC hLneP [c, c] hLen
        ((isTrailStart_iff_trailVertex hS hPtr).mpr hvP)
    · exact hmax P hPC [[c, c, c]] hLC hLneP.symm [c, c]
        ((isTrailEnd_iff_trailVertex hS hPtr).mpr hvP) hLst
  set a := trailLetter D.a₀ P i
  set b := trailLetter D.a₀ P (i + 1)
  have hp_eq : p = {a, b} := by
    obtain ⟨_, _, _, hlet01⟩ := zero_delta_shape hS D hQ₀c hQ₀cl hQ₀δ
    have hp01 : p = {trailLetter D.a₀ Q₀ 0, trailLetter D.a₀ Q₀ 1} := hQ₀let.symm.trans hlet01
    rcases hQ₀v _ hvQ₀ with h | h | h | h <;>
      rw [trailVertex_eq] at h <;> simp only [List.cons.injEq, and_true] at h
    · rw [hp01, ← h.1, ← h.2]
    · rw [hp01, ← h.1, ← h.2, Finset.pair_comm]
    · exact absurd (h.1.trans h.2.symm) hnot_const
    · exact absurd (h.1.trans h.2.symm) hnot_const
  have hno_ab : ∀ Q ∈ D.bundle p, trailVertex D.a₀ Q 0 ≠ [a, b] := by
    intro Q hQb hQr
    obtain ⟨hQc, hQcl, hQδ, _⟩ := D.mem_bundle_iff.mp hQb
    have hQC : Q ∈ D.C := (D.mem_cStar_iff.mp hQc).1
    have hQtr := D.isTrail_of_mem_C hQC
    have hQneP : Q ≠ P := by
      intro heq; subst heq
      rcases (D.mem_connectors_iff.mp hP).2 with ho | hpos
      · exact ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
          ((deBruijnSubgraph 3 S).isTrail_iff.mp hPtr).1).mp ho hQcl
      · omega
    have hvP : trailVertex D.a₀ P i = [a, b] := trailVertex_eq D.a₀ P i
    rcases hi with rfl | rfl
    · exact hQneP (D.root_injOn_closed hS hQC hPC hQcl (hQr.trans hvP.symm))
    · exact hmax P hPC Q hQC hQneP.symm [a, b]
        ((isTrailEnd_iff_trailVertex hS hPtr).mpr hvP)
        ((isTrailStart_iff_trailVertex hS hQtr).mpr hQr)
  have hba_all : ∀ Q ∈ D.bundle p, trailVertex D.a₀ Q 0 = [b, a] := by
    intro Q hQb
    have hQb' : Q ∈ D.bundle {a, b} := hp_eq ▸ hQb
    rcases (D.bundle_card_le_two (a := a) (b := b) hS).2 Q hQb' with ⟨hr, _⟩ | ⟨hr, _⟩
    · exact absurd hr (hno_ab Q hQb)
    · exact hr
  have hcard1 : (D.bundle p).card = 1 := by
    have hle1 : (D.bundle p).card ≤ 1 := Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 ↦
      D.root_injOn_closed hS (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp h1).1).1
        (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp h2).1).1 (D.mem_bundle_iff.mp h1).2.1
        ((hba_all Q₁ h1).trans (hba_all Q₂ h2).symm)
    exact le_antisymm hle1 (Finset.card_pos.mpr ((D.mem_allBundles_iff hS).mp hp).2)
  obtain ⟨Q, hQeq⟩ := Finset.card_eq_one.mp hcard1
  exact ⟨hnot_const, hp_eq, Q, hQeq, hba_all Q (hQeq ▸ Finset.mem_singleton_self Q)⟩

/-- Combining a connector `P` with all endpoint bundles in `D.endpointBundlesAt P` (and their
assigned loops) into a single trail in `D.M`. -/
theorem ThreeGreedyDecomp.connector_with_endpointBundles_single_M_trail (hS : IsKInstance 3 S)
    (D : ThreeGreedyDecomp S g) {P : List (List α)} (hP : P ∈ D.connectors) :
    ∃ T : List (List (List α)),
      D.M.IsTrail T ∧
      T.toFinset = {P} ∪ (D.endpointBundlesAt P).biUnion
        (fun p ↦ D.bundle p ∪ D.bundleLoops p) := by
  classical
  have hPC : P ∈ D.C := (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
  have hPtr := D.isTrail_of_mem_C hPC
  have hP_M : P ∈ D.M.edges := by rw [D.M_edges]; exact hPC
  let Sstart := (D.endpointBundlesAt P).filter fun p ↦ trailVertex D.a₀ P 0 ∈ D.bundleVertices p
  let Send := (D.endpointBundlesAt P).filter fun p ↦
    trailVertex D.a₀ P P.length ∈ D.bundleVertices p ∧ p ∉ Sstart
  have hSstart_le1 : Sstart.card ≤ 1 := Finset.card_le_one.mpr fun p₁ h1 p₂ h2 ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (D.bundle_vertexSet_disjoint hS hne)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hSend_le1 : Send.card ≤ 1 := Finset.card_le_one.mpr fun p₁ h1 p₂ h2 ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (D.bundle_vertexSet_disjoint hS hne)
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hS_union : Sstart ∪ Send = D.endpointBundlesAt P := by
    ext p
    simp only [Sstart, Send, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _, _⟩) <;> exact h
    · intro hp
      obtain ⟨_, hEnd, hOwn⟩ := D.mem_endpointBundlesAt_iff.mp hp
      have hspec := D.endpointOwner_spec hEnd
      rw [hOwn] at hspec
      by_cases h0 : trailVertex D.a₀ P 0 ∈ D.bundleVertices p
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr ⟨hp, hspec.2.resolve_left h0, fun hc ↦ h0 hc.2⟩
  have hP_not_bundle : ∀ p, P ∉ D.bundle p ∪ D.bundleLoops p := by
    intro p hPin
    rcases Finset.mem_union.mp hPin with hPb | hPl
    · obtain ⟨_, hcl, hδ, _⟩ := D.mem_bundle_iff.mp hPb
      rcases (D.mem_connectors_iff.mp hP).2 with ho | hpos
      · exact ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
          ((deBruijnSubgraph 3 S).isTrail_iff.mp hPtr).1).mp ho hcl
      · omega
    · obtain ⟨_, _, hLP⟩ := D.mem_bundleLoops_iff.mp hPl
      exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_connectors_iff.mp hP).1
        (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hLP).1)
  -- Step 1: prepend optional `Sstart` bundle trail to `[P]`
  have hstep1 : ∃ T₁ : List (List (List α)),
      D.M.IsTrail T₁ ∧ D.M.IsTrailEnd T₁ (D.M.tgt P) ∧
      T₁.toFinset = {P} ∪ Sstart.biUnion (fun p ↦ D.bundle p ∪ D.bundleLoops p) := by
    by_cases hne : Sstart.Nonempty
    · obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.mp
        (le_antisymm hSstart_le1 (Finset.card_pos.mpr hne))
      have hp₁_mem : p₁ ∈ Sstart := hp₁_eq ▸ Finset.mem_singleton_self p₁
      obtain ⟨hp₁_end, hp₁_v0⟩ := Finset.mem_filter.mp hp₁_mem
      have hp₁_all : p₁ ∈ D.allBundles := (D.mem_endpointBundlesAt_iff.mp hp₁_end).1
      obtain ⟨hab, hp₁_pair, Q₁, hQ₁_eq, hQ₁_r⟩ :=
        D.endpoint_bundle_singleton_root hS hp₁_all hP (Or.inl rfl) hp₁_v0
      obtain ⟨Ts, hTs_tr, hTs_fin, hTs_se⟩ :=
        D.bundle_exists_single_M_trail hS hab (hp₁_pair ▸ ((D.mem_allBundles_iff hS).mp hp₁_all).2)
      have hTs_end : D.M.IsTrailEnd Ts (D.M.src P) := by
        rw [D.M_src_eq_letter hS hPtr]
        exact (hTs_se Q₁ (hp₁_pair ▸ hQ₁_eq) hQ₁_r).2
      have hdisj : Ts.Disjoint [P] := by
        intro x hx1 hx2; rw [List.mem_singleton] at hx2; subst hx2
        exact hP_not_bundle p₁ (hp₁_pair ▸ hTs_fin ▸ List.mem_toFinset.mpr hx1)
      refine ⟨Ts ++ [P],
        D.M.isTrail_append hTs_tr (D.M.isTrail_singleton hP_M) hdisj hTs_end
          (D.M.isTrailStart_iff.mpr ⟨P, rfl, rfl⟩),
        D.M.isTrailEnd_append (List.cons_ne_nil _ _) (D.M.isTrailEnd_iff.mpr ⟨P, rfl, rfl⟩), ?_⟩
      rw [List.toFinset_append, hTs_fin, ← hp₁_pair, hp₁_eq, Finset.singleton_biUnion]
      simp [Finset.union_comm]
    · have hSempty : Sstart = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨[P], D.M.isTrail_singleton hP_M, D.M.isTrailEnd_iff.mpr ⟨P, rfl, rfl⟩, ?_⟩
      simp [hSempty]
  -- Step 2: append optional `Send` bundle trail to `T₁`
  obtain ⟨T₁, hT₁_tr, hT₁_end, hT₁_fin⟩ := hstep1
  by_cases hne2 : Send.Nonempty
  · obtain ⟨p₂, hp₂_eq⟩ := Finset.card_eq_one.mp
      (le_antisymm hSend_le1 (Finset.card_pos.mpr hne2))
    have hp₂_mem : p₂ ∈ Send := hp₂_eq ▸ Finset.mem_singleton_self p₂
    obtain ⟨hp₂_end, hp₂_vL, hp₂_notS⟩ := Finset.mem_filter.mp hp₂_mem
    have hp₂_all : p₂ ∈ D.allBundles := (D.mem_endpointBundlesAt_iff.mp hp₂_end).1
    obtain ⟨hab, hp₂_pair, Q₂, hQ₂_eq, hQ₂_r⟩ :=
      D.endpoint_bundle_singleton_root hS hp₂_all hP (Or.inr rfl) hp₂_vL
    obtain ⟨Te, hTe_tr, hTe_fin, hTe_se⟩ :=
      D.bundle_exists_single_M_trail hS hab (hp₂_pair ▸ ((D.mem_allBundles_iff hS).mp hp₂_all).2)
    have hTe_start : D.M.IsTrailStart Te (D.M.tgt P) := by
      rw [D.M_tgt_eq_letter hS hPtr]
      exact (hTe_se Q₂ (hp₂_pair ▸ hQ₂_eq) hQ₂_r).1
    have hdisj : T₁.Disjoint Te := by
      intro x hx1 hx2
      have hx1' := hT₁_fin ▸ List.mem_toFinset.mpr hx1
      have hx2' : x ∈ D.bundle p₂ ∪ D.bundleLoops p₂ :=
        hp₂_pair ▸ hTe_fin ▸ List.mem_toFinset.mpr hx2
      rcases Finset.mem_union.mp hx1' with hxP | hxS
      · rw [Finset.mem_singleton] at hxP; subst hxP
        exact hP_not_bundle p₂ hx2'
      · obtain ⟨p₁, hp₁, hxp₁⟩ := Finset.mem_biUnion.mp hxS
        have hp_ne : p₁ ≠ p₂ := fun heq ↦ hp₂_notS (heq ▸ hp₁)
        exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hp_ne) hxp₁ hx2'
    refine ⟨T₁ ++ Te, D.M.isTrail_append hT₁_tr hTe_tr hdisj hT₁_end hTe_start, ?_⟩
    rw [List.toFinset_append, hT₁_fin, hTe_fin, ← hp₂_pair, ← hS_union, hp₂_eq,
      Finset.union_biUnion, Finset.singleton_biUnion, Finset.union_assoc]
  · have hS2empty : Send = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne2
    refine ⟨T₁, hT₁_tr, ?_⟩
    rw [hT₁_fin, ← hS_union, hS2empty, Finset.union_empty]

end

end Papers.arxiv_2608_20018
