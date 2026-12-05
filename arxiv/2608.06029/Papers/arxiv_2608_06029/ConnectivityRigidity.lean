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

public import Papers.arxiv_2608_06029.Idleness
public import Papers.arxiv_2608_06029.CutInequality

/-!
# Nonnegative Curvature and Edge-Connectivity Rigidity of Uniform Linear Hypergraphs

Completes the ORCHID random-walk model comparisons and sign equivalences, establishes the simple
graph cut curvature bounds (general cut bound and star cut bound) and their `r`-uniform linear
hypergraph edge-cut counterparts, proves the main edge-connectivity rigidity theorem
`edgeConnectivity H = H.minDegree` for locally finite connected `r`-uniform linear hypergraphs
(`3 ≤ r`, `E(H).Nonempty`) with nonnegative Lin--Lu--Yau curvature together with its lazy
Ollivier--Ricci walk reformulations, and exhibits the Fano plane Steiner triple system on `Fin 7`
as a non-degenerate positively curved witness.

## Main declarations

- `Papers.arxiv_2608_06029.codegree_eq_one_of_isLinear`,
  `Papers.arxiv_2608_06029.finsum_incEdges_ncard_sub_one_eq_ncard_neighborSet`,
  `Papers.arxiv_2608_06029.weStepProb_eq_enStepProb_of_isLinear`,
  `Papers.arxiv_2608_06029.lazyWEMeasure_eq_lazyENMeasure_of_isLinear`,
  `Papers.arxiv_2608_06029.walkOllivierRicci_we_eq_en_of_isLinear`,
  `Papers.arxiv_2608_06029.walkLinLuYau_we_eq_en_of_isLinear`: coincidence of the weighted-edges
  (WE) and equal-nodes (EN) random walks and curvatures on linear hypergraphs.
- `Papers.arxiv_2608_06029.walkLinLuYau_nonneg_iff_walkOllivierRicci_nonneg`,
  `Papers.arxiv_2608_06029.walkLinLuYau_pos_iff_walkOllivierRicci_pos`,
  `Papers.arxiv_2608_06029.hasNonnegLLYCurvature_iff_walkOllivierRicci_nonneg`: sign equivalences
  between Lin--Lu--Yau curvature and `α`-lazy Ollivier--Ricci curvature on `[1 / 2, 1)`.
- `Papers.arxiv_2608_06029.graphCrossSubgraph`,
  `Papers.arxiv_2608_06029.linLuYauRicci_cut_le`,
  `Papers.arxiv_2608_06029.linLuYauRicci_star_cut_le`: general and star edge-cut upper bounds on
  `SimpleGraph.linLuYauRicci` via explicit `1`-Lipschitz Kantorovich potentials.
- `Papers.arxiv_2608_06029.linLuYauCurvature_edgeCut_le`,
  `Papers.arxiv_2608_06029.isLeaf_and_hAdj_of_star_edgeCut`,
  `Papers.arxiv_2608_06029.linLuYauCurvature_edgeCut_star_le`: general and bipartite-star
  hypergraph edge-cut Lin--Lu--Yau curvature estimates on `r`-uniform linear hypergraphs.
- `Papers.arxiv_2608_06029.edgeConnectivity_eq_minDegree_of_hasNonnegLLYCurvature`,
  `Papers.arxiv_2608_06029.edgeConnectivity_eq_minDegree_of_walkOllivierRicci_nonneg`,
  `Papers.arxiv_2608_06029.edgeConnectivity_eq_minDegree_of_ollivierRicci_nonneg`: main
  edge-connectivity rigidity theorem and ORCHID lazy-walk curvature reformulations.
- `Papers.arxiv_2608_06029.fanoFinset`, `Papers.arxiv_2608_06029.fanoHypergraph`,
  `Papers.arxiv_2608_06029.fanoHypergraph_hasPosLLYCurvature`,
  `Papers.arxiv_2608_06029.fanoHypergraph_edgeConnectivity_eq_three`,
  `Papers.arxiv_2608_06029.exists_fano_connectivity_rigidity_witness`: Fano plane `3`-uniform
  linear Steiner triple system on `Fin 7` satisfying all hypotheses of the main rigidity theorem
  with `linLuYauCurvature = 7 / 6` and `edgeConnectivity = minDegree = 3`.

## Source correspondence

- `\label{subsec:other-walks}` (`arXiv:2608.06029`): Section 3.4 WE/EN linear walk
  coincidence, curvature sign equivalences on `[1 / 2, 1)`, and ORCHID walk reformulations of the
  main connectivity theorem (`weStepProb_eq_enStepProb_of_isLinear`,
  `lazyWEMeasure_eq_lazyENMeasure_of_isLinear`, `walkOllivierRicci_we_eq_en_of_isLinear`,
  `walkLinLuYau_we_eq_en_of_isLinear`, `walkLinLuYau_nonneg_iff_walkOllivierRicci_nonneg`,
  `walkLinLuYau_pos_iff_walkOllivierRicci_pos`,
  `hasNonnegLLYCurvature_iff_walkOllivierRicci_nonneg`,
  `edgeConnectivity_eq_minDegree_of_walkOllivierRicci_nonneg`).
- `\label{sec:connectivity}`, `\label{eq:estimate-kLLY-star}`: Section 5.1 graph and
  hypergraph cut curvature estimates (`linLuYauRicci_cut_le`, `linLuYauRicci_star_cut_le`,
  `linLuYauCurvature_edgeCut_le`, `isLeaf_and_hAdj_of_star_edgeCut`,
  `linLuYauCurvature_edgeCut_star_le`).
- `\label{thm:linear-main}`,
  `\label{eq:alpha-star-bound}`: Section 5.2 proof of edge-connectivity rigidity
  (`edgeConnectivity_eq_minDegree_of_hasNonnegLLYCurvature`) and Fano plane witness
  (`fanoHypergraph`, `exists_fano_connectivity_rigidity_witness`).

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators Finset Hypergraph

namespace Papers.arxiv_2608_06029

/-! ### 1. Linear ORCHID Walk Identities and Curvature Sign Equivalences -/

section LinearORCHIDAndSign

variable {V : Type*}

/-- In a linear hypergraph, any two strictly adjacent vertices have codegree `1`. -/
theorem codegree_eq_one_of_isLinear {H : Hypergraph V} (hlin : H.IsLinear) {x y : V}
    (hxy : HAdj H x y) : codegree H x y = 1 := by
  obtain ⟨e, he, huniq⟩ := hxy.existsUnique_edge_of_isLinear hlin
  have hset : {f ∈ E(H) | x ∈ f ∧ y ∈ f} = {e} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hf ↦ huniq f hf, fun hf ↦ hf ▸ he⟩
  rw [codegree_def, hset, Set.ncard_singleton]

/-- In a locally finite loopless linear hypergraph, the sum of `|e| - 1` over all hyperedges
incident with `x` equals the open-neighborhood cardinality `(H.neighborSet x).ncard`. -/
theorem finsum_incEdges_ncard_sub_one_eq_ncard_neighborSet {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hlin : H.IsLinear) (x : V) :
    (∑ᶠ e ∈ H.incEdges x, ((e.ncard - 1 : ℕ) : ℝ)) = ((H.neighborSet x).ncard : ℝ) := by
  classical
  have hfinE : (H.incEdges x).Finite := hLF.finite_incEdges x
  have hfinN : (H.neighborSet x).Finite := finite_neighborSet_of_isLocallyFinite hLF hFL x
  let E₀ : Finset (Set V) := hfinE.toFinset
  let N₀ : Finset V := hfinN.toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinE]
  have hrow : ∀ e ∈ E₀,
      ((e.ncard - 1 : ℕ) : ℝ) = ∑ z ∈ N₀, if z ∈ e then (1 : ℝ) else 0 := fun e he ↦ by
    obtain ⟨heE, hxe⟩ := (Set.Finite.mem_toFinset hfinE).mp he
    have hfilt : N₀.filter (fun z ↦ z ∈ e) =
        ((hFL.finite_of_mem heE).sdiff (t := {x})).toFinset := by
      ext z
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj,
        hAdj_def, Hypergraph.Adj, Set.mem_sdiff, Set.mem_singleton_iff, N₀]
      exact ⟨fun ⟨⟨hxz, _⟩, hze⟩ ↦ ⟨hze, hxz.symm⟩,
        fun ⟨hze, hzx⟩ ↦ ⟨⟨Ne.symm hzx, e, heE, hxe, hze⟩, hze⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ (hFL.finite_of_mem heE).sdiff,
      Set.ncard_sdiff_singleton_of_mem hxe]
  have hcol : ∀ z ∈ N₀, (∑ e ∈ E₀, if z ∈ e then (1 : ℝ) else 0) = 1 := fun z hz ↦ by
    have hadj : HAdj H x z :=
      mem_neighborSet_iff_hAdj.mp ((Set.Finite.mem_toFinset hfinN).mp hz)
    obtain ⟨e, ⟨heE, hxe, hze⟩, huniq⟩ := hadj.existsUnique_edge_of_isLinear hlin
    have hfilt : E₀.filter (fun f ↦ z ∈ f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Hypergraph.mem_incEdges_iff,
        Finset.mem_singleton, E₀]
      exact ⟨fun ⟨⟨hfE, hxf⟩, hzf⟩ ↦ huniq f ⟨hfE, hxf, hzf⟩,
        fun hfe ↦ hfe ▸ ⟨⟨heE, hxe⟩, hze⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm, Finset.sum_congr rfl hcol,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfinN]

/-- On any locally finite loopless linear hypergraph, the weighted-edges transition probability
`weStepProb` coincides with the equal-nodes transition probability `enStepProb`. -/
theorem weStepProb_eq_enStepProb_of_isLinear {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (hlin : H.IsLinear) (x z : V) :
    weStepProb H x z = enStepProb H x z := by
  classical
  rw [weStepProb_def, enStepProb_def]
  dsimp only
  by_cases hadj : HAdj H x z
  · rw [ite_eq_left hadj, ite_eq_left hadj, codegree_eq_one_of_isLinear hlin hadj,
      finsum_incEdges_ncard_sub_one_eq_ncard_neighborSet hLF hFL hlin x, Nat.cast_one, one_div]
  · rw [ite_eq_right hadj, ite_eq_right hadj]

/-- On any locally finite loopless linear hypergraph, the `α`-lazy weighted-edges measure
`lazyWEMeasure` coincides with the `α`-lazy equal-nodes measure `lazyENMeasure`. -/
theorem lazyWEMeasure_eq_lazyENMeasure_of_isLinear {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (hlin : H.IsLinear) (α : ℝ) (x : V) :
    lazyWEMeasure H α x = lazyENMeasure H α x := by
  have hP : weStepProb H x = enStepProb H x :=
    funext fun z ↦ weStepProb_eq_enStepProb_of_isLinear hLF hFL hlin x z
  simp [lazyWEMeasure_def, lazyENMeasure_def, lazyWalkMeasure_def, lazyStepWeight_def, hP]

/-- On any locally finite loopless linear hypergraph, the WE and EN `α`-lazy Ollivier--Ricci
curvatures coincide. -/
theorem walkOllivierRicci_we_eq_en_of_isLinear {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (hlin : H.IsLinear) (α : ℝ) (x y : V) :
    walkOllivierRicci H (weStepProb H) α x y = walkOllivierRicci H (enStepProb H) α x y := by
  rw [walkOllivierRicci_def, walkOllivierRicci_def, ← lazyWEMeasure_def, ← lazyWEMeasure_def,
    ← lazyENMeasure_def, ← lazyENMeasure_def,
    lazyWEMeasure_eq_lazyENMeasure_of_isLinear hLF hFL hlin α x,
    lazyWEMeasure_eq_lazyENMeasure_of_isLinear hLF hFL hlin α y]

/-- On any locally finite loopless linear hypergraph, the WE and EN Lin--Lu--Yau curvatures
coincide. -/
theorem walkLinLuYau_we_eq_en_of_isLinear {H : Hypergraph V} (hLF : IsLocallyFinite H)
    (hFL : IsFiniteLoopless H) (hlin : H.IsLinear) (x y : V) :
    walkLinLuYau H (weStepProb H) x y = walkLinLuYau H (enStepProb H) x y := by
  rw [walkLinLuYau_def, walkLinLuYau_def]
  congr 1
  ext α
  rw [walkOllivierRicci_we_eq_en_of_isLinear hLF hFL hlin α x y]

/-- For any neighbor-supported step kernel `P`, strictly adjacent pair `HAdj H x y`, and idleness
`α ∈ Set.Ico (1 / 2) 1`, `walkLinLuYau H P x y` is nonnegative if and only if
`walkOllivierRicci H P α x y` is nonnegative. -/
theorem walkLinLuYau_nonneg_iff_walkOllivierRicci_nonneg {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 ≤ walkLinLuYau H P x y ↔ 0 ≤ walkOllivierRicci H P α x y := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [walkLinLuYau_eq_div_one_sub hLF hFL hP hxy hα]
  exact ⟨fun h ↦ by have hm := mul_nonneg h h1α.le; rwa [div_mul_cancel₀ _ h1α.ne'] at hm,
    fun h ↦ div_nonneg h h1α.le⟩

/-- For any neighbor-supported step kernel `P`, strictly adjacent pair `HAdj H x y`, and idleness
`α ∈ Set.Ico (1 / 2) 1`, `walkLinLuYau H P x y` is strictly positive if and only if
`walkOllivierRicci H P α x y` is strictly positive. -/
theorem walkLinLuYau_pos_iff_walkOllivierRicci_pos {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 < walkLinLuYau H P x y ↔ 0 < walkOllivierRicci H P α x y := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [walkLinLuYau_eq_div_one_sub hLF hFL hP hxy hα]
  exact ⟨fun h ↦ by have hm := mul_pos h h1α; rwa [div_mul_cancel₀ _ h1α.ne'] at hm,
    fun h ↦ div_pos h h1α⟩

end LinearORCHIDAndSign

/-! ### 2. Simple-Graph Cut Curvature Estimates -/

section GraphCutCurvature

variable {W : Type*}

/-- The *cross-edge subgraph* of a simple graph `G` with respect to vertex sets `(X, Y)`: two
vertices are adjacent iff they lie on opposite sides of `(X, Y)` and are adjacent in `G`. -/
@[expose]
def graphCrossSubgraph (G : SimpleGraph W) (X Y : Set W) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v ↦ ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)) ∧ G.Adj u v

/-- Definitional unfolding of `graphCrossSubgraph`. -/
lemma graphCrossSubgraph_def (G : SimpleGraph W) (X Y : Set W) :
    graphCrossSubgraph G X Y =
      SimpleGraph.fromRel (fun u v ↦ ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)) ∧ G.Adj u v) := rfl

/-- Adjacency characterization for `graphCrossSubgraph`. -/
@[simp, grind =]
theorem graphCrossSubgraph_adj {G : SimpleGraph W} {X Y : Set W} {u v : W} :
    (graphCrossSubgraph G X Y).Adj u v ↔
      ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)) ∧ G.Adj u v := by
  rw [graphCrossSubgraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨hside, hadj⟩ | ⟨hside, hadj⟩⟩
    · exact ⟨hside, hadj⟩
    · exact ⟨hside.symm, hadj.symm⟩
  · rintro ⟨hside, hadj⟩
    exact ⟨hadj.ne, Or.inl ⟨hside, hadj⟩⟩

/-- Symmetry of `graphCrossSubgraph` under swapping `X` and `Y`. -/
theorem graphCrossSubgraph_symm (G : SimpleGraph W) (X Y : Set W) :
    graphCrossSubgraph G X Y = graphCrossSubgraph G Y X := by
  ext u v
  simp only [graphCrossSubgraph_adj]
  tauto

/-- When `x ∈ X` and `y ∈ Y`, `graphCrossSideNeighbors` in `graphCrossSubgraph G X Y` coincides
with `graphCrossSideNeighbors G X Y x y`. -/
theorem graphCrossSideNeighbors_graphCrossSubgraph_eq (G : SimpleGraph W) {X Y : Set W}
    {x y : W} (hx : x ∈ X) (hy : y ∈ Y) :
    graphCrossSideNeighbors (graphCrossSubgraph G X Y) X Y x y =
      graphCrossSideNeighbors G X Y x y := by
  ext z
  simp only [mem_graphCrossSideNeighbors_iff, graphCrossSubgraph_adj]
  constructor
  · rintro (⟨⟨_, hxz⟩, hzY, hzy⟩ | ⟨⟨_, hyz⟩, hzX, hzx⟩)
    · exact Or.inl ⟨hxz, hzY, hzy⟩
    · exact Or.inr ⟨hyz, hzX, hzx⟩
  · rintro (⟨hxz, hzY, hzy⟩ | ⟨hyz, hzX, hzx⟩)
    · exact Or.inl ⟨⟨Or.inl ⟨hx, hzY⟩, hxz⟩, hzY, hzy⟩
    · exact Or.inr ⟨⟨Or.inr ⟨hzX, hy⟩, hyz⟩, hzX, hzx⟩

private lemma linLuYauRicci_symm (G : SimpleGraph W) [G.LocallyFinite] (x y : W) :
    G.linLuYauRicci x y = G.linLuYauRicci y x := by
  have hlap_neg : ∀ (f : W → ℝ) (v : W),
      G.rwDriftLaplacian (fun z ↦ -f z) v = -G.rwDriftLaplacian f v := fun f v ↦ by
    rw [SimpleGraph.rwDriftLaplacian_def, SimpleGraph.rwDriftLaplacian_def]
    have hsum : ∑ w ∈ G.neighborFinset v, (-f w - -f v) =
        -(∑ w ∈ G.neighborFinset v, (f w - f v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsum, mul_neg]
  rw [SimpleGraph.linLuYauRicci_def, SimpleGraph.linLuYauRicci_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hlip, hf1, rfl⟩
    refine ⟨fun z ↦ -f z, fun u v huv ↦ ?_, by linarith, ?_⟩
    · dsimp only
      have habs : |-f u - -f v| = |f u - f v| := by rw [← abs_neg]; congr 1; ring
      rw [habs]
      exact hlip u v huv
    · rw [hlap_neg, hlap_neg]
      ring
  · rintro ⟨f, hlip, hf1, rfl⟩
    refine ⟨fun z ↦ -f z, fun u v huv ↦ ?_, by linarith, ?_⟩
    · dsimp only
      have habs : |-f u - -f v| = |f u - f v| := by rw [← abs_neg]; congr 1; ring
      rw [habs]
      exact hlip u v huv
    · rw [hlap_neg, hlap_neg]
      ring

private lemma linLuYauRicci_le_of_lipschitz (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) (f : W → ℝ)
    (hlip : ∀ u v, G.Adj u v → |f u - f v| ≤ 1) (hf1 : f x - f y = 1) :
    G.linLuYauRicci x y ≤ G.rwDriftLaplacian f y - G.rwDriftLaplacian f x := by
  rw [SimpleGraph.linLuYauRicci_def]
  refine csInf_le ⟨-2, ?_⟩ ⟨f, hlip, hf1, rfl⟩
  rintro _ ⟨g, hglip, _, rfl⟩
  have hdx : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (G.degree_pos_of_adj hxy)
  have hdy : (0 : ℝ) < (G.degree y : ℝ) := Nat.cast_pos.mpr (G.degree_pos_of_adj hxy.symm)
  have hgx : G.rwDriftLaplacian g x ≤ 1 := by
    rw [SimpleGraph.rwDriftLaplacian_def]
    have hsum : ∑ w ∈ G.neighborFinset x, (g w - g x) ≤ (G.degree x : ℝ) := by
      calc
        ∑ w ∈ G.neighborFinset x, (g w - g x)
          ≤ ∑ _ ∈ G.neighborFinset x, (1 : ℝ) := Finset.sum_le_sum fun w hw ↦ by
            have hadj := (G.mem_neighborFinset x w).mp hw
            exact (abs_le.mp (by rw [abs_sub_comm]; exact hglip x w hadj)).2
        _ = (G.degree x : ℝ) := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    exact (inv_mul_le_iff₀ hdx).mpr (by linarith)
  have hgy : -1 ≤ G.rwDriftLaplacian g y := by
    rw [SimpleGraph.rwDriftLaplacian_def]
    have hsum : -(G.degree y : ℝ) ≤ ∑ w ∈ G.neighborFinset y, (g w - g y) := by
      calc
        -(G.degree y : ℝ)
          = ∑ _ ∈ G.neighborFinset y, (-1 : ℝ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_neg_one]
        _ ≤ ∑ w ∈ G.neighborFinset y, (g w - g y) := Finset.sum_le_sum fun w hw ↦ by
            have hadj := (G.mem_neighborFinset y w).mp hw
            exact (abs_le.mp (by rw [abs_sub_comm]; exact hglip y w hadj)).1
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hdy.le)
    rwa [mul_neg, inv_mul_cancel₀ hdy.ne'] at hmul
  linarith

private lemma mul_degree_sub_rwDriftLaplacian (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) (f : W → ℝ) :
    (G.degree x : ℝ) * (G.degree y : ℝ) * (G.rwDriftLaplacian f y - G.rwDriftLaplacian f x) =
      (G.degree x : ℝ) * (∑ w ∈ G.neighborFinset y, (f w - f y)) -
        (G.degree y : ℝ) * (∑ w ∈ G.neighborFinset x, (f w - f x)) := by
  have hdx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.degree_pos_of_adj hxy).ne'
  have hdy : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.degree_pos_of_adj hxy.symm).ne'
  rw [SimpleGraph.rwDriftLaplacian_def, SimpleGraph.rwDriftLaplacian_def]
  field_simp [hdx, hdy]

private lemma sum_ite_one_zero {s : Finset W} (p : W → Prop) [DecidablePred p] :
    (∑ w ∈ s, if p w then (1 : ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma linLuYauRicci_cut_le_of_deg_le (G : SimpleGraph W) [G.LocallyFinite]
    {X Y V₀ : Set W} (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ)
    {x y : W} (hx : x ∈ X) (hy : y ∈ Y) (hxy : G.Adj x y) (hV₀ : V₀.Finite)
    (hcross : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v → u ∈ V₀ ∧ v ∈ V₀)
    (hdeg_le : G.degree y ≤ G.degree x) :
    (G.degree x : ℝ) * (G.degree y : ℝ) * G.linLuYauRicci x y ≤
      (G.degree x : ℝ) * ((V₀.ncard : ℝ) +
        2 * ((graphCrossSideNeighbors G X Y x y).ncard : ℝ)) +
      2 * (G.degree y : ℝ) - 2 * (G.degree x : ℝ) * (G.degree y : ℝ) := by
  classical
  have hmemY_iff : ∀ w : W, w ∈ Y ↔ w ∉ X := fun w ↦
    ⟨fun hwY hwX ↦ Set.disjoint_left.mp hdisj hwX hwY, fun hnwX ↦ by
      have hw : w ∈ X ∪ Y := hcov ▸ Set.mem_univ w
      exact hw.resolve_left hnwX⟩
  obtain ⟨hxV₀, hyV₀⟩ := hcross x hx y hy hxy
  let X₀ : Set W := X ∩ V₀
  let Y₀ : Set W := Y ∩ V₀
  let f : W → ℝ := fun w ↦
    if w ∈ X then (if w ∈ V₀ then 1 else 2) else (if w ∈ V₀ then 0 else -1)
  have hfx : f x = 1 := by simp [f, hx, hxV₀]
  have hfy : f y = 0 := by simp [f, (hmemY_iff y).mp hy, hyV₀]
  have hf1 : f x - f y = 1 := by rw [hfx, hfy]; norm_num
  have hlip : ∀ u v, G.Adj u v → |f u - f v| ≤ 1 := fun u v huv ↦ by
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · dsimp only [f]
      rw [ite_eq_left huX, ite_eq_left hvX]
      split_ifs <;> norm_num
    · have hvY : v ∈ Y := (hmemY_iff v).mpr hvX
      obtain ⟨hu0, hv0⟩ := hcross u huX v hvY huv
      simp [f, huX, hvX, hu0, hv0]
    · have huY : u ∈ Y := (hmemY_iff u).mpr huX
      obtain ⟨hv0, hu0⟩ := hcross v hvX u huY huv.symm
      simp [f, huX, hvX, hu0, hv0]
    · dsimp only [f]
      rw [ite_eq_right huX, ite_eq_right hvX]
      split_ifs <;> norm_num
  have hcurv := linLuYauRicci_le_of_lipschitz G hxy f hlip hf1
  have hdx_pos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (G.degree_pos_of_adj hxy)
  have hdy_pos : (0 : ℝ) < (G.degree y : ℝ) := Nat.cast_pos.mpr (G.degree_pos_of_adj hxy.symm)
  have hmul_curv : (G.degree x : ℝ) * (G.degree y : ℝ) * G.linLuYauRicci x y ≤
      (G.degree x : ℝ) * (∑ w ∈ G.neighborFinset y, (f w - f y)) -
        (G.degree y : ℝ) * (∑ w ∈ G.neighborFinset x, (f w - f x)) := by
    rw [← mul_degree_sub_rwDriftLaplacian G hxy f]
    exact mul_le_mul_of_nonneg_left hcurv (mul_pos hdx_pos hdy_pos).le
  let Nx := G.neighborFinset x
  let Ny := G.neighborFinset y
  let Ay := Nx.filter (fun w ↦ w ∈ Y)
  let A₁ := Nx.filter (fun w ↦ w ∈ Y ∧ w ≠ y)
  let A₂ := Nx.filter (fun w ↦ w ∈ X ∧ w ∈ V₀)
  have hNx_pt : ∀ w ∈ Nx, f w - f x =
      1 - 2 * (if w ∈ Y then (1 : ℝ) else 0) -
        (if w ∈ X ∧ w ∈ V₀ then (1 : ℝ) else 0) := fun w hw ↦ by
    have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    rw [hfx]
    by_cases hwX : w ∈ X
    · have hnwY : w ∉ Y := fun h ↦ Set.disjoint_left.mp hdisj hwX h
      by_cases hw0 : w ∈ V₀
      · simp [f, hwX, hnwY, hw0]
      · simp [f, hwX, hnwY, hw0]; norm_num
    · have hwY : w ∈ Y := (hmemY_iff w).mpr hwX
      have hw0 : w ∈ V₀ := (hcross x hx w hwY hadj).2
      simp [f, hwX, hwY, hw0]
      norm_num
  have hAy_card : Ay.card = A₁.card + 1 := by
    have hyAy : y ∈ Ay := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩
    have herase : Ay.erase y = A₁ := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_filter, Ay, A₁]
      tauto
    rw [← herase, Finset.card_erase_of_mem hyAy]
    have hpos : 1 ≤ Ay.card := Finset.card_pos.mpr ⟨y, hyAy⟩
    omega
  have hSx : ∑ w ∈ Nx, (f w - f x) =
      (G.degree x : ℝ) - 2 - 2 * (A₁.card : ℝ) - (A₂.card : ℝ) := by
    rw [Finset.sum_congr rfl hNx_pt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, show Nx.card = G.degree x from G.card_neighborFinset_eq_degree x,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_ite_one_zero, sum_ite_one_zero]
    have hAy_r : (Ay.card : ℝ) = (A₁.card : ℝ) + 1 := by exact_mod_cast hAy_card
    dsimp only [Ay, A₂] at hAy_r ⊢
    linarith
  let Bx := Ny.filter (fun w ↦ w ∈ X)
  let B₁ := Ny.filter (fun w ↦ w ∈ X ∧ w ≠ x)
  let B₂ := Ny.filter (fun w ↦ w ∈ Y ∧ w ∈ V₀)
  have hNy_pt : ∀ w ∈ Ny, f w - f y =
      2 * (if w ∈ X then (1 : ℝ) else 0) +
        (if w ∈ Y ∧ w ∈ V₀ then (1 : ℝ) else 0) - 1 := fun w hw ↦ by
    have hadj : G.Adj y w := (G.mem_neighborFinset y w).mp hw
    rw [hfy, sub_zero]
    by_cases hwX : w ∈ X
    · have hnwY : w ∉ Y := fun h ↦ Set.disjoint_left.mp hdisj hwX h
      have hw0 : w ∈ V₀ := (hcross w hwX y hy hadj.symm).1
      simp [f, hwX, hnwY, hw0]
      norm_num
    · have hwY : w ∈ Y := (hmemY_iff w).mpr hwX
      by_cases hw0 : w ∈ V₀ <;> simp [f, hwX, hwY, hw0]
  have hBx_card : Bx.card = B₁.card + 1 := by
    have hxBx : x ∈ Bx := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hx⟩
    have herase : Bx.erase x = B₁ := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_filter, Bx, B₁]
      tauto
    rw [← herase, Finset.card_erase_of_mem hxBx]
    have hpos : 1 ≤ Bx.card := Finset.card_pos.mpr ⟨x, hxBx⟩
    omega
  have hSy : ∑ w ∈ Ny, (f w - f y) =
      2 + 2 * (B₁.card : ℝ) + (B₂.card : ℝ) - (G.degree y : ℝ) := by
    rw [Finset.sum_congr rfl hNy_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, show Ny.card = G.degree y from G.card_neighborFinset_eq_degree y,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_ite_one_zero, sum_ite_one_zero]
    have hBx_r : (Bx.card : ℝ) = (B₁.card : ℝ) + 1 := by exact_mod_cast hBx_card
    dsimp only [Bx, B₂] at hBx_r ⊢
    linarith
  have hS_cross : A₁.card + B₁.card = (graphCrossSideNeighbors G X Y x y).ncard := by
    have hdAB : Disjoint A₁ B₁ := Finset.disjoint_left.mpr fun w hwA hwB ↦
      Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hwB).2.1 (Finset.mem_filter.mp hwA).2.1
    have hcoe : ((A₁ ∪ B₁ : Finset W) : Set W) = graphCrossSideNeighbors G X Y x y := by
      ext w
      simp [A₁, B₁, Nx, Ny, mem_graphCrossSideNeighbors_iff]
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdAB]
  have hA2_le : A₂.card + 1 ≤ X₀.ncard := by
    have hX₀_fin : X₀.Finite := hV₀.inter_of_right X
    have hxX₀ : x ∈ X₀ := ⟨hx, hxV₀⟩
    have hsub : (A₂ : Set W) ⊆ X₀ \ {x} := fun w hw ↦ by
      obtain ⟨hwNx, hwX, hw0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      exact ⟨⟨hwX, hw0⟩, Set.mem_singleton_iff.not.mpr ((G.mem_neighborFinset x w).mp hwNx).ne'⟩
    have hle := Set.ncard_le_ncard hsub hX₀_fin.sdiff
    rw [Set.ncard_coe_finset, Set.ncard_sdiff_singleton_of_mem hxX₀] at hle
    have hpos : 1 ≤ X₀.ncard := (Set.ncard_pos hX₀_fin).mpr ⟨x, hxX₀⟩
    omega
  have hB2_le : B₂.card + 1 ≤ Y₀.ncard := by
    have hY₀_fin : Y₀.Finite := hV₀.inter_of_right Y
    have hyY₀ : y ∈ Y₀ := ⟨hy, hyV₀⟩
    have hsub : (B₂ : Set W) ⊆ Y₀ \ {y} := fun w hw ↦ by
      obtain ⟨hwNy, hwY, hw0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      exact ⟨⟨hwY, hw0⟩, Set.mem_singleton_iff.not.mpr ((G.mem_neighborFinset y w).mp hwNy).ne'⟩
    have hle := Set.ncard_le_ncard hsub hY₀_fin.sdiff
    rw [Set.ncard_coe_finset, Set.ncard_sdiff_singleton_of_mem hyY₀] at hle
    have hpos : 1 ≤ Y₀.ncard := (Set.ncard_pos hY₀_fin).mpr ⟨y, hyY₀⟩
    omega
  have hXY_card : X₀.ncard + Y₀.ncard = V₀.ncard := by
    have hd0 : Disjoint X₀ Y₀ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj h1.1 h2.1
    have hu0 : X₀ ∪ Y₀ = V₀ := by
      dsimp only [X₀, Y₀]
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [← Set.ncard_union_eq hd0 (hV₀.inter_of_right X) (hV₀.inter_of_right Y), hu0]
  have hAB2 : (A₂.card : ℝ) + (B₂.card : ℝ) + 2 ≤ (V₀.ncard : ℝ) := by
    have hnat : A₂.card + B₂.card + 2 ≤ V₀.ncard := by omega
    exact_mod_cast hnat
  have hS_cross_r : (A₁.card : ℝ) + (B₁.card : ℝ) =
      ((graphCrossSideNeighbors G X Y x y).ncard : ℝ) := by exact_mod_cast hS_cross
  have hdeg_le_r : (G.degree y : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast hdeg_le
  have hA_nonneg : (0 : ℝ) ≤ 2 * (A₁.card : ℝ) + (A₂.card : ℝ) := by positivity
  rw [hSy, hSx] at hmul_curv
  nlinarith

/-- **General edge-cut Lin--Lu--Yau curvature bound on simple graphs.** Let `(X, Y)` partition a
locally finite simple graph `G`, let `G.Adj x y` with `x ∈ X` and `y ∈ Y`, and let `V₀` be a
finite vertex set containing both endpoints of every cross-edge between `X` and `Y`. With
`G₀ := graphCrossSubgraph G X Y`, one has
`d_x d_y κ_LLY(x, y) ≤ max(d_x, d_y) (|V₀| + 2 |S_{xy}^{G₀}|) + 2 min(d_x, d_y) - 2 d_x d_y`. -/
theorem linLuYauRicci_cut_le (G : SimpleGraph W) [G.LocallyFinite]
    {X Y V₀ : Set W} (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ)
    {x y : W} (hx : x ∈ X) (hy : y ∈ Y) (hxy : G.Adj x y) (hV₀ : V₀.Finite)
    (hcross : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v → u ∈ V₀ ∧ v ∈ V₀) :
    (G.degree x : ℝ) * (G.degree y : ℝ) * G.linLuYauRicci x y ≤
      max (G.degree x : ℝ) (G.degree y : ℝ) *
        ((V₀.ncard : ℝ) +
          2 * ((graphCrossSideNeighbors (graphCrossSubgraph G X Y) X Y x y).ncard : ℝ)) +
      2 * min (G.degree x : ℝ) (G.degree y : ℝ) -
      2 * (G.degree x : ℝ) * (G.degree y : ℝ) := by
  rw [graphCrossSideNeighbors_graphCrossSubgraph_eq G hx hy]
  rcases le_total (G.degree y) (G.degree x) with hle | hle
  · have hle_r : (G.degree y : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast hle
    rw [max_eq_left hle_r, min_eq_right hle_r]
    exact linLuYauRicci_cut_le_of_deg_le G hdisj hcov hx hy hxy hV₀ hcross hle
  · have hle_r : (G.degree x : ℝ) ≤ (G.degree y : ℝ) := by exact_mod_cast hle
    have hcross' : ∀ u ∈ Y, ∀ v ∈ X, G.Adj u v → u ∈ V₀ ∧ v ∈ V₀ := fun u hu v hv huv ↦
      (hcross v hv u hu huv.symm).symm
    have hsym := linLuYauRicci_cut_le_of_deg_le G hdisj.symm
      ((Set.union_comm Y X).trans hcov) hy hx hxy.symm hV₀ hcross' hle
    rw [linLuYauRicci_symm G y x, ← graphCrossSideNeighbors_symm G X Y x y] at hsym
    rw [max_eq_right hle_r, min_eq_left hle_r]
    linarith

/-- **Star edge-cut Lin--Lu--Yau curvature bound on simple graphs.** Let `(X, Y)` partition a
locally finite simple graph `G`, let `G.Adj x y` with `x ∈ X` and `y ∈ Y`, and suppose every
cross-edge between `X` and `Y` has `X`-endpoint `x`. With `G₀ := graphCrossSubgraph G X Y`,
`d_x d_y κ_LLY(x, y) ≤ d_x (|N(x) ∩ N(y)| + 2 - d_y) + d_y (2 |S_{xy}^{G₀}| + 2 - d_x)`. -/
theorem linLuYauRicci_star_cut_le (G : SimpleGraph W) [G.LocallyFinite]
    {X Y : Set W} (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ)
    {x y : W} (hx : x ∈ X) (hy : y ∈ Y) (hxy : G.Adj x y)
    (hstar : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v → u = x) :
    (G.degree x : ℝ) * (G.degree y : ℝ) * G.linLuYauRicci x y ≤
      (G.degree x : ℝ) * (((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) + 2 -
        (G.degree y : ℝ)) +
      (G.degree y : ℝ) *
        (2 * ((graphCrossSideNeighbors (graphCrossSubgraph G X Y) X Y x y).ncard : ℝ) + 2 -
          (G.degree x : ℝ)) := by
  classical
  rw [graphCrossSideNeighbors_graphCrossSubgraph_eq G hx hy]
  have hmemY_iff : ∀ w : W, w ∈ Y ↔ w ∉ X := fun w ↦
    ⟨fun hwY hwX ↦ Set.disjoint_left.mp hdisj hwX hwY, fun hnwX ↦ by
      have hw : w ∈ X ∪ Y := hcov ▸ Set.mem_univ w
      exact hw.resolve_left hnwX⟩
  let f : W → ℝ := fun w ↦
    if w ∈ X then (if w = x then 1 else 2) else (if G.Adj x w then 0 else -1)
  have hfx : f x = 1 := by simp [f, hx]
  have hfy : f y = 0 := by simp [f, (hmemY_iff y).mp hy, hxy]
  have hf1 : f x - f y = 1 := by rw [hfx, hfy]; norm_num
  have hlip : ∀ u v, G.Adj u v → |f u - f v| ≤ 1 := fun u v huv ↦ by
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · dsimp only [f]
      rw [ite_eq_left huX, ite_eq_left hvX]
      split_ifs <;> norm_num
    · have hvY : v ∈ Y := (hmemY_iff v).mpr hvX
      have hux : u = x := hstar u huX v hvY huv
      subst hux
      simp [f, huX, hvX, huv]
    · have huY : u ∈ Y := (hmemY_iff u).mpr huX
      have hvx : v = x := hstar v hvX u huY huv.symm
      subst hvx
      simp [f, huX, hvX, huv.symm]
    · dsimp only [f]
      rw [ite_eq_right huX, ite_eq_right hvX]
      split_ifs <;> norm_num
  have hcurv := linLuYauRicci_le_of_lipschitz G hxy f hlip hf1
  have hdx_pos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (G.degree_pos_of_adj hxy)
  have hdy_pos : (0 : ℝ) < (G.degree y : ℝ) := Nat.cast_pos.mpr (G.degree_pos_of_adj hxy.symm)
  have hmul_curv : (G.degree x : ℝ) * (G.degree y : ℝ) * G.linLuYauRicci x y ≤
      (G.degree x : ℝ) * (∑ w ∈ G.neighborFinset y, (f w - f y)) -
        (G.degree y : ℝ) * (∑ w ∈ G.neighborFinset x, (f w - f x)) := by
    rw [← mul_degree_sub_rwDriftLaplacian G hxy f]
    exact mul_le_mul_of_nonneg_left hcurv (mul_pos hdx_pos hdy_pos).le
  let Nx := G.neighborFinset x
  let Py := Nx.filter (fun w ↦ w ∈ Y)
  have hNx_pt : ∀ w ∈ Nx, f w - f x = 1 - 2 * (if w ∈ Y then (1 : ℝ) else 0) := fun w hw ↦ by
    have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    rw [hfx]
    by_cases hwX : w ∈ X
    · have hnwY : w ∉ Y := fun h ↦ Set.disjoint_left.mp hdisj hwX h
      simp [f, hwX, hnwY, hadj.ne']
      norm_num
    · have hwY : w ∈ Y := (hmemY_iff w).mpr hwX
      simp [f, hwX, hwY, hadj]
      norm_num
  have hNx_sum : ∑ w ∈ Nx, (f w - f x) =
      (G.degree x : ℝ) - 2 * ((graphCrossSideNeighbors G X Y x y).ncard : ℝ) - 2 := by
    have hyPy : y ∈ Py := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩
    have hS_eq : ((Py.erase y : Finset W) : Set W) = graphCrossSideNeighbors G X Y x y := by
      ext w
      simp only [Finset.coe_erase, Finset.mem_coe, Finset.mem_filter, Set.mem_sdiff,
        Set.mem_singleton_iff, mem_graphCrossSideNeighbors_iff, Py, Nx, G.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hxw, hwY⟩, hwy⟩
        exact Or.inl ⟨hxw, hwY, hwy⟩
      · rintro (⟨hxw, hwY, hwy⟩ | ⟨hyw, hwX, hwx⟩)
        · exact ⟨⟨hxw, hwY⟩, hwy⟩
        · exact False.elim (hwx (hstar w hwX y hy hyw.symm))
    have hPy_card : Py.card = (graphCrossSideNeighbors G X Y x y).ncard + 1 := by
      rw [← hS_eq, Set.ncard_coe_finset, Finset.card_erase_of_mem hyPy]
      have hpos : 1 ≤ Py.card := Finset.card_pos.mpr ⟨y, hyPy⟩
      omega
    rw [Finset.sum_congr rfl hNx_pt, Finset.sum_sub_distrib, Finset.sum_const,
      show Nx.card = G.degree x from G.card_neighborFinset_eq_degree x, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, sum_ite_one_zero]
    have hPy_r : (Py.card : ℝ) = ((graphCrossSideNeighbors G X Y x y).ncard : ℝ) + 1 :=
      by exact_mod_cast hPy_card
    dsimp only [Py] at hPy_r ⊢
    linarith
  let Ny := G.neighborFinset y
  let Q₁ := Ny.filter (fun w ↦ G.Adj x w)
  have hNy_pt : ∀ w ∈ Ny, f w - f y =
      2 * (if w = x then (1 : ℝ) else 0) + (if G.Adj x w then (1 : ℝ) else 0) - 1 :=
    fun w hw ↦ by
      have hadj : G.Adj y w := (G.mem_neighborFinset y w).mp hw
      rw [hfy, sub_zero]
      by_cases hwx : w = x
      · subst hwx
        simp [hfx]
        norm_num
      · have hnwX : w ∉ X := fun hwX ↦ hwx (hstar w hwX y hy hadj.symm)
        by_cases ha : G.Adj x w <;> simp [f, hwx, hnwX, ha]
  have hNy_sum : ∑ w ∈ Ny, (f w - f y) =
      ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) + 2 - (G.degree y : ℝ) := by
    have hfx_eq : Ny.filter (fun w ↦ w = x) = {x} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton, Ny, G.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hxy.symm, h⟩⟩
    have hQ1_eq : (Q₁ : Set W) = G.neighborSet x ∩ G.neighborSet y := by
      ext w
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
        Q₁, Ny, G.mem_neighborFinset]
      exact and_comm
    have hQ1_card : Q₁.card = (G.neighborSet x ∩ G.neighborSet y).ncard := by
      rw [← hQ1_eq, Set.ncard_coe_finset]
    rw [Finset.sum_congr rfl hNy_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, show Ny.card = G.degree y from G.card_neighborFinset_eq_degree y,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_ite_one_zero, sum_ite_one_zero, hfx_eq,
      Finset.card_singleton]
    have hQ1_r : ((Ny.filter (G.Adj x)).card : ℝ) =
        ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) := by exact_mod_cast hQ1_card
    rw [Nat.cast_one, hQ1_r]
    ring
  rw [hNy_sum, hNx_sum] at hmul_curv
  linarith

end GraphCutCurvature

/-! ### 3. Hypergraph Edge-Cut Curvature Estimates -/

section HypergraphCutCurvature

variable {V : Type*}

private lemma hAdj_edgeInduce_edgeBoundary_iff {H : Hypergraph V} {X : Set V} {u v : V}
    (huX : u ∈ X) (hvY : v ∈ V(H) \ X) :
    HAdj (H.edgeInduce (edgeBoundary H X)) u v ↔ HAdj H u v := by
  have hsub : edgeBoundary H X ⊆ E(H) := edgeBoundary_subset_edgeSet H X
  have hE : E(H.edgeInduce (edgeBoundary H X)) = edgeBoundary H X :=
    (H.edgeInduce_eq_of_subset hsub).2
  constructor
  · rintro ⟨hne, e, he, hue, hve⟩
    exact ⟨hne, e, hsub (hE ▸ he), hue, hve⟩
  · rintro ⟨hne, e, he, hue, hve⟩
    have heB : e ∈ edgeBoundary H X := ⟨he, ⟨u, hue, huX⟩, ⟨v, hve, hvY⟩⟩
    exact ⟨hne, e, hE.symm ▸ heB, hue, hve⟩

private lemma image_val_twoSection_crossSideNeighbors_eq {H : Hypergraph V} {X : Set V}
    {x y : V} (hx : x ∈ X ∩ V(H.edgeInduce (edgeBoundary H X)))
    (hy : y ∈ (V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H X))) :
    let H₀ := H.edgeInduce (edgeBoundary H X)
    let hxV : x ∈ V(H) := (H.isSubhypergraph_edgeInduce _).1 hx.2
    let hyV : y ∈ V(H) := (H.isSubhypergraph_edgeInduce _).1 hy.2
    Subtype.val '' graphCrossSideNeighbors
        (graphCrossSubgraph (twoSection H) {u : V(H) | u.1 ∈ X} {u : V(H) | u.1 ∈ V(H) \ X})
        {u : V(H) | u.1 ∈ X} {u : V(H) | u.1 ∈ V(H) \ X} ⟨x, hxV⟩ ⟨y, hyV⟩ =
      crossSideNeighbors H₀ (X ∩ V(H₀)) ((V(H) \ X) ∩ V(H₀)) x y := by
  dsimp only
  have hxV : x ∈ V(H) := (H.isSubhypergraph_edgeInduce _).1 hx.2
  have hyV : y ∈ V(H) := (H.isSubhypergraph_edgeInduce _).1 hy.2
  rw [graphCrossSideNeighbors_graphCrossSubgraph_eq (twoSection H)
    (show (⟨x, hxV⟩ : V(H)) ∈ {u : V(H) | u.1 ∈ X} from hx.1)
    (show (⟨y, hyV⟩ : V(H)) ∈ {u : V(H) | u.1 ∈ V(H) \ X} from hy.1)]
  ext z
  simp only [Set.mem_image, mem_graphCrossSideNeighbors_iff, twoSection_adj, Set.mem_ofPred_eq,
    Subtype.exists, mem_crossSideNeighbors_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨w, _, (⟨hxw, hwY, hwy⟩ | ⟨hyw, hwX, hwx⟩), rfl⟩
    · have hxw₀ := (hAdj_edgeInduce_edgeBoundary_iff hx.1 hwY).mpr hxw
      exact Or.inl ⟨hxw₀, ⟨hwY, hxw₀.mem_right⟩, fun h ↦ hwy (Subtype.ext h)⟩
    · have hwy₀ := (hAdj_edgeInduce_edgeBoundary_iff hwX hy.1).mpr hyw.symm
      exact Or.inr ⟨hwy₀.symm, ⟨hwX, hwy₀.mem_left⟩, fun h ↦ hwx (Subtype.ext h)⟩
  · rintro (⟨hxz₀, ⟨hzY, _⟩, hzy⟩ | ⟨hyz₀, ⟨hzX, _⟩, hzx⟩)
    · have hxz := (hAdj_edgeInduce_edgeBoundary_iff hx.1 hzY).mp hxz₀
      exact ⟨z, hzY.1, Or.inl ⟨hxz, hzY, fun h ↦ hzy (congrArg Subtype.val h)⟩, rfl⟩
    · have hzy := (hAdj_edgeInduce_edgeBoundary_iff hzX hy.1).mp hyz₀.symm
      exact ⟨z, hzy.mem_left, Or.inr ⟨hzy.symm, hzX, fun h ↦ hzx (congrArg Subtype.val h)⟩, rfl⟩

/-- **General hypergraph edge-cut Lin--Lu--Yau curvature bound.** Let `H` be a locally finite
`r`-uniform linear hypergraph (`3 ≤ r`), let `E₀ := edgeBoundary H X` be a finite edge boundary,
and let `H₀ := H.edgeInduce E₀`, `X₀ := X ∩ V(H₀)`, `Y₀ := (V(H) \ X) ∩ V(H₀)`. For every
`x ∈ X₀` and `y ∈ Y₀` with `HAdj H₀ x y`,
`(r - 1) d_x d_y κ_LLY(x, y) ≤ max(d_x, d_y)(|V(H₀)| + 2|S_{xy}^{H₀}|) + 2 min(d_x, d_y)
  - 2(r - 1) d_x d_y`. -/
theorem linLuYauCurvature_edgeCut_le {H : Hypergraph V} {r : ℕ} {X : Set V} {x y : V}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hr : 3 ≤ r) (hlin : H.IsLinear)
    (hE₀_fin : (edgeBoundary H X).Finite)
    (hx : x ∈ X ∩ V(H.edgeInduce (edgeBoundary H X)))
    (hy : y ∈ (V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H X)))
    (hxy : HAdj (H.edgeInduce (edgeBoundary H X)) x y) :
    let H₀ := H.edgeInduce (edgeBoundary H X)
    let X₀ := X ∩ V(H₀)
    let Y₀ := (V(H) \ X) ∩ V(H₀)
    ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) * linLuYauCurvature H x y ≤
      max (H.degree x : ℝ) (H.degree y : ℝ) *
        ((H₀.order : ℝ) + 2 * ((crossSideNeighbors H₀ X₀ Y₀ x y).ncard : ℝ)) +
      2 * min (H.degree x : ℝ) (H.degree y : ℝ) -
      2 * ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) := by
  dsimp only
  let H₀ := H.edgeInduce (edgeBoundary H X)
  have hr2 : 2 ≤ r := by omega
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu hr2
  let _ := twoSectionLocallyFinite hLF hFL
  have hadjH : HAdj H x y := (hAdj_edgeInduce_edgeBoundary_iff hx.1 hy.1).mp hxy
  have hxV : x ∈ V(H) := hadjH.mem_left
  have hyV : y ∈ V(H) := hadjH.mem_right
  let x' : V(H) := ⟨x, hxV⟩
  let y' : V(H) := ⟨y, hyV⟩
  let X' : Set V(H) := {u | u.1 ∈ X}
  let Y' : Set V(H) := {u | u.1 ∈ V(H) \ X}
  let V₀' : Set V(H) := {u | u.1 ∈ V(H₀)}
  have hdisj' : Disjoint X' Y' := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hcov' : X' ∪ Y' = Set.univ := Set.eq_univ_of_forall fun u ↦ by
    by_cases huX : u.1 ∈ X
    · exact Or.inl huX
    · exact Or.inr ⟨u.2, huX⟩
  have hsubE : edgeBoundary H X ⊆ E(H) := edgeBoundary_subset_edgeSet H X
  have hVH₀_eq : V(H₀) = ⋃₀ edgeBoundary H X := (H.edgeInduce_eq_of_subset hsubE).1
  have hVH₀_fin : V(H₀).Finite := by
    rw [hVH₀_eq]
    exact hE₀_fin.sUnion fun e he ↦ hu.finite_of_mem he.1
  have himg_V₀ : Subtype.val '' V₀' = V(H₀) := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, V₀']
    exact ⟨fun ⟨w, _, hw, hzw⟩ ↦ hzw ▸ hw,
      fun hz ↦ ⟨z, (H.isSubhypergraph_edgeInduce _).1 hz, hz, rfl⟩⟩
  have hV₀'_fin : V₀'.Finite :=
    Set.Finite.of_finite_image (himg_V₀.symm ▸ hVH₀_fin) Subtype.val_injective.injOn
  have hV₀'_card : V₀'.ncard = H₀.order := by
    rw [Hypergraph.order_def, ← himg_V₀, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcross' : ∀ u ∈ X', ∀ v ∈ Y', (twoSection H).Adj u v → u ∈ V₀' ∧ v ∈ V₀' :=
    fun u huX v hvY huv ↦ by
      have huv₀ := (hAdj_edgeInduce_edgeBoundary_iff (u := u.1) (v := v.1) huX hvY).mpr
        (twoSection_adj.mp huv)
      exact ⟨huv₀.mem_left, huv₀.mem_right⟩
  have hbound := linLuYauRicci_cut_le (twoSection H) hdisj' hcov'
    (show x' ∈ X' from hx.1) (show y' ∈ Y' from hy.1) (twoSection_adj.mpr hadjH) hV₀'_fin hcross'
  have hS_card : (graphCrossSideNeighbors (graphCrossSubgraph (twoSection H) X' Y') X' Y'
      x' y').ncard = (crossSideNeighbors H₀ (X ∩ V(H₀)) ((V(H) \ X) ∩ V(H₀)) x y).ncard := by
    rw [← image_val_twoSection_crossSideNeighbors_eq hx hy,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdx : ((twoSection H).degree x' : ℝ) = ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) := by
    exact_mod_cast twoSection_degree_eq_mul hLF hu hlin x'
  have hdy : ((twoSection H).degree y' : ℝ) = ((r - 1 : ℕ) : ℝ) * (H.degree y : ℝ) := by
    exact_mod_cast twoSection_degree_eq_mul hLF hu hlin y'
  have hcurv_eq : linLuYauCurvature H x y = (twoSection H).linLuYauRicci x' y' :=
    linLuYauCurvature_eq_twoSection_of_isUniform_isLinear hLF hu hlin hadjH
  rw [hdx, hdy, hV₀'_card, hS_card, ← hcurv_eq, ← mul_max_of_nonneg _ _ hr1_pos.le,
    ← mul_min_of_nonneg _ _ hr1_pos.le] at hbound
  exact le_of_mul_le_mul_left (by linarith) hr1_pos

/-- In a linear hypergraph `H`, when the `X`-side of `H₀ := H.edgeInduce (edgeBoundary H X)` is a
singleton `X ∩ V(H₀) = {x}`, every vertex `y ∈ (V(H) \ X) ∩ V(H₀)` is a leaf of `H₀` and satisfies
`HAdj H₀ x y`. -/
theorem isLeaf_and_hAdj_of_star_edgeCut {H : Hypergraph V} {X : Set V} {x y : V}
    (hlin : H.IsLinear)
    (hX₀ : X ∩ V(H.edgeInduce (edgeBoundary H X)) = {x})
    (hy : y ∈ (V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H X))) :
    IsLeaf (H.edgeInduce (edgeBoundary H X)) y ∧ HAdj (H.edgeInduce (edgeBoundary H X)) x y := by
  let H₀ := H.edgeInduce (edgeBoundary H X)
  have hsubE : edgeBoundary H X ⊆ E(H) := edgeBoundary_subset_edgeSet H X
  have hVH₀ : V(H₀) = ⋃₀ edgeBoundary H X := (H.edgeInduce_eq_of_subset hsubE).1
  have hEH₀ : E(H₀) = edgeBoundary H X := (H.edgeInduce_eq_of_subset hsubE).2
  have hxX₀ : x ∈ X ∩ V(H₀) := by
    change x ∈ X ∩ V(H.edgeInduce (edgeBoundary H X))
    rw [hX₀]
    exact Set.mem_singleton x
  have hxy_ne : x ≠ y := fun h ↦ hy.1.2 (h ▸ hxX₀.1)
  have hx_mem_all : ∀ f ∈ edgeBoundary H X, x ∈ f := fun f hf ↦ by
    obtain ⟨w, hwf, hwX⟩ := hf.2.1
    have hwV₀ : w ∈ V(H.edgeInduce (edgeBoundary H X)) :=
      hVH₀ ▸ Set.mem_sUnion.mpr ⟨f, hf, hwf⟩
    have hwx : w = x := Set.mem_singleton_iff.mp (hX₀ ▸ ⟨hwX, hwV₀⟩)
    exact hwx ▸ hwf
  obtain ⟨e, heB, hye⟩ := Set.mem_sUnion.mp (hVH₀ ▸ hy.2)
  have hxe : x ∈ e := hx_mem_all e heB
  have hadj₀ : HAdj H₀ x y := ⟨hxy_ne, e, hEH₀.symm ▸ heB, hxe, hye⟩
  have hinc : H₀.incEdges y = {e} := by
    ext f
    simp only [Hypergraph.mem_incEdges_iff, hEH₀, Set.mem_singleton_iff]
    refine ⟨fun ⟨hfB, hyf⟩ ↦ ?_, fun hfe ↦ hfe ▸ ⟨heB, hye⟩⟩
    have hxf : x ∈ f := hx_mem_all f hfB
    by_contra hfe
    exact hxy_ne (hlin.inter_subsingleton hfB.1 heB.1 hfe ⟨hxf, hxe⟩ ⟨hyf, hye⟩)
  refine ⟨⟨hy.2, ?_⟩, hadj₀⟩
  rw [Hypergraph.degree_def, hinc, Set.ncard_singleton]

/-- **Star hypergraph edge-cut Lin--Lu--Yau curvature bound.** Let `H` be a locally finite
`r`-uniform linear hypergraph (`3 ≤ r`), let `E₀ := edgeBoundary H X`, `H₀ := H.edgeInduce E₀`,
`X₀ := X ∩ V(H₀)`, and `Y₀ := (V(H) \ X) ∩ V(H₀)`. If `X₀ = {x}` and `y ∈ Y₀`, then
`(r - 1) d_x d_y κ_LLY(x, y) ≤ d_x (commonNeighborCount H x y + 2 - (r - 1) d_y)
  + d_y (2 |S_{xy}^{H₀}| + 2 - (r - 1) d_x)`. -/
theorem linLuYauCurvature_edgeCut_star_le {H : Hypergraph V} {r : ℕ} {X : Set V} {x y : V}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hr : 3 ≤ r) (hlin : H.IsLinear)
    (hX₀ : X ∩ V(H.edgeInduce (edgeBoundary H X)) = {x})
    (hy : y ∈ (V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H X))) :
    let H₀ := H.edgeInduce (edgeBoundary H X)
    let X₀ := X ∩ V(H₀)
    let Y₀ := (V(H) \ X) ∩ V(H₀)
    ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) * linLuYauCurvature H x y ≤
      (H.degree x : ℝ) *
        ((commonNeighborCount H x y : ℝ) + 2 - ((r - 1 : ℕ) : ℝ) * (H.degree y : ℝ)) +
      (H.degree y : ℝ) *
        (2 * ((crossSideNeighbors H₀ X₀ Y₀ x y).ncard : ℝ) + 2 -
          ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ)) := by
  dsimp only
  let H₀ := H.edgeInduce (edgeBoundary H X)
  have hx : x ∈ X ∩ V(H.edgeInduce (edgeBoundary H X)) := by
    rw [hX₀]; exact Set.mem_singleton x
  obtain ⟨_, hadj₀⟩ := isLeaf_and_hAdj_of_star_edgeCut hlin hX₀ hy
  have hadjH : HAdj H x y := (hAdj_edgeInduce_edgeBoundary_iff hx.1 hy.1).mp hadj₀
  have hr2 : 2 ≤ r := by omega
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu hr2
  let _ := twoSectionLocallyFinite hLF hFL
  let x' : V(H) := ⟨x, hadjH.mem_left⟩
  let y' : V(H) := ⟨y, hadjH.mem_right⟩
  let X' : Set V(H) := {u | u.1 ∈ X}
  let Y' : Set V(H) := {u | u.1 ∈ V(H) \ X}
  have hdisj' : Disjoint X' Y' := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hcov' : X' ∪ Y' = Set.univ := Set.eq_univ_of_forall fun u ↦ by
    by_cases huX : u.1 ∈ X
    · exact Or.inl huX
    · exact Or.inr ⟨u.2, huX⟩
  have hstar' : ∀ u ∈ X', ∀ v ∈ Y', (twoSection H).Adj u v → u = x' := fun u huX v hvY huv ↦ by
    have huv₀ := (hAdj_edgeInduce_edgeBoundary_iff (u := u.1) (v := v.1) huX hvY).mpr
      (twoSection_adj.mp huv)
    have huX₀ : u.1 ∈ X ∩ V(H.edgeInduce (edgeBoundary H X)) := ⟨huX, huv₀.mem_left⟩
    exact Subtype.ext (Set.mem_singleton_iff.mp (hX₀ ▸ huX₀))
  have hbound := linLuYauRicci_star_cut_le (twoSection H) hdisj' hcov'
    (show x' ∈ X' from hx.1) (show y' ∈ Y' from hy.1) (twoSection_adj.mpr hadjH) hstar'
  have hS_card : (graphCrossSideNeighbors (graphCrossSubgraph (twoSection H) X' Y') X' Y'
      x' y').ncard = (crossSideNeighbors H₀ (X ∩ V(H₀)) ((V(H) \ X) ∩ V(H₀)) x y).ncard := by
    rw [← image_val_twoSection_crossSideNeighbors_eq hx hy,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcomm_card : ((twoSection H).neighborSet x' ∩ (twoSection H).neighborSet y').ncard =
      commonNeighborCount H x y := by
    rw [commonNeighborCount_def, ← image_val_twoSection_neighborSet x',
      ← image_val_twoSection_neighborSet y', ← Set.image_inter Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdx : ((twoSection H).degree x' : ℝ) = ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) := by
    exact_mod_cast twoSection_degree_eq_mul hLF hu hlin x'
  have hdy : ((twoSection H).degree y' : ℝ) = ((r - 1 : ℕ) : ℝ) * (H.degree y : ℝ) := by
    exact_mod_cast twoSection_degree_eq_mul hLF hu hlin y'
  have hcurv_eq : linLuYauCurvature H x y = (twoSection H).linLuYauRicci x' y' :=
    linLuYauCurvature_eq_twoSection_of_isUniform_isLinear hLF hu hlin hadjH
  rw [hdx, hdy, hcomm_card, hS_card, ← hcurv_eq] at hbound
  exact le_of_mul_le_mul_left (by linarith) hr1_pos

end HypergraphCutCurvature

/-! ### 4. Edge-Connectivity Rigidity and ORCHID Walk Reformulations -/

section ConnectivityRigidity

variable {V : Type*}

private lemma minDegree_le_degree_of_mem {H : Hypergraph V} {z : V} (hz : z ∈ V(H)) :
    H.minDegree ≤ H.degree z := by
  rw [Hypergraph.minDegree_def]
  exact Nat.sInf_le ⟨z, hz, rfl⟩

private lemma isBipartiteWRT_edgeInduce_edgeBoundary {H : Hypergraph V} {X : Set V}
    (hXV : X ⊆ V(H)) (hE₀_ne : (edgeBoundary H X).Nonempty) :
    let H₀ := H.edgeInduce (edgeBoundary H X)
    IsBipartiteWRT H₀ (X ∩ V(H₀)) ((V(H) \ X) ∩ V(H₀)) := by
  dsimp only
  classical
  let H₀ := H.edgeInduce (edgeBoundary H X)
  have hsubE : edgeBoundary H X ⊆ E(H) := edgeBoundary_subset_edgeSet H X
  have hVH₀ : V(H₀) = ⋃₀ edgeBoundary H X := (H.edgeInduce_eq_of_subset hsubE).1
  have hEH₀ : E(H₀) = edgeBoundary H X := (H.edgeInduce_eq_of_subset hsubE).2
  obtain ⟨e₀, he₀⟩ := hE₀_ne
  obtain ⟨a, hae₀, haX⟩ := he₀.2.1
  obtain ⟨b, hbe₀, hbY⟩ := he₀.2.2
  have haV₀ : a ∈ V(H₀) := hVH₀ ▸ Set.mem_sUnion.mpr ⟨e₀, he₀, hae₀⟩
  have hbV₀ : b ∈ V(H₀) := hVH₀ ▸ Set.mem_sUnion.mpr ⟨e₀, he₀, hbe₀⟩
  have hunion_XV : X ∪ (V(H) \ X) = V(H) := by
    ext z
    simp only [Set.mem_union, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hz ↦ hXV hz) And.left,
      fun hz ↦ if h : z ∈ X then Or.inl h else Or.inr ⟨hz, h⟩⟩
  refine ⟨⟨a, haX, haV₀⟩, ⟨b, hbY, hbV₀⟩,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1, ?_, ?_⟩
  · rw [← Set.union_inter_distrib_right, hunion_XV]
    exact Set.inter_eq_self_of_subset_right (H.isSubhypergraph_edgeInduce _).1
  · intro e he
    have heB : e ∈ edgeBoundary H X := hEH₀ ▸ he
    have he_sub : e ⊆ V(H₀) := fun z hz ↦ hVH₀ ▸ Set.mem_sUnion.mpr ⟨e, heB, hz⟩
    obtain ⟨u, hue, huX⟩ := heB.2.1
    obtain ⟨v, hve, hvY⟩ := heB.2.2
    exact ⟨⟨u, hue, huX, he_sub hue⟩, ⟨v, hve, hvY, he_sub hve⟩⟩

private lemma minDegree_le_of_star_center_left {H : Hypergraph V} {r : ℕ} {X : Set V}
    (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear) (hr : 3 ≤ r)
    (hcurv : HasNonnegLLYCurvature H) (hXV : X ⊆ V(H)) (hE₀_fin : (edgeBoundary H X).Finite)
    (hE₀_ne : (edgeBoundary H X).Nonempty)
    (hm : (edgeBoundary H X).ncard = edgeConnectivity H)
    (hstarL : IsBipartiteStarCenterLeft (H.edgeInduce (edgeBoundary H X))
      (X ∩ V(H.edgeInduce (edgeBoundary H X)))
      ((V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H X)))) :
    H.minDegree ≤ edgeConnectivity H := by
  let E₀ := edgeBoundary H X
  let H₀ := H.edgeInduce E₀
  let X₀ := X ∩ V(H₀)
  let Y₀ := (V(H) \ X) ∩ V(H₀)
  let m := edgeConnectivity H
  have hr2 : 2 ≤ r := by omega
  have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu hr2
  have hsubE : E₀ ⊆ E(H) := edgeBoundary_subset_edgeSet H X
  have hVH₀ : V(H₀) = ⋃₀ E₀ := (H.edgeInduce_eq_of_subset hsubE).1
  have hEH₀ : E(H₀) = E₀ := (H.edgeInduce_eq_of_subset hsubE).2
  have hV₀_fin : V(H₀).Finite := by
    rw [hVH₀]
    exact hE₀_fin.sUnion fun e he ↦ hu.finite_of_mem he.1
  have hu₀ : H₀.IsUniform r := fun e he ↦ hu e (hsubE (hEH₀ ▸ he))
  have hlin₀ : H₀.IsLinear := hlin.edgeInduce E₀
  have hsize₀ : H₀.size = m := by rw [Hypergraph.size_def, hEH₀, hm]
  have hY₀_card : Y₀.ncard = m * (r - 1) := by
    rw [IsBipartiteStarCenterLeft.ncard_right_eq_size_mul hstarL hV₀_fin hu₀ hlin₀, hsize₀]
  have hstarL_copy := hstarL
  obtain ⟨hbip₀, x, hX₀⟩ := hstarL_copy
  have hxX₀ : x ∈ X ∩ V(H.edgeInduce (edgeBoundary H X)) := by
    rw [hX₀]; exact Set.mem_singleton x
  have hxX : x ∈ X := hxX₀.1
  have hxV : x ∈ V(H) := hXV hxX
  obtain ⟨y, hyY₀⟩ := hbip₀.2.1
  have hyY : y ∈ V(H) \ X := hyY₀.1
  have hyV : y ∈ V(H) := hyY.1
  obtain ⟨hadj₀, hS_card⟩ :=
    IsBipartiteStarCenterLeft.ncard_crossSideNeighbors_eq hstarL hX₀ hyY₀ hV₀_fin hu₀ hlin₀
  rw [hsize₀] at hS_card
  by_cases hX_sdiff : (X \ {x}).Nonempty
  · have hE₀_sub_inc : E₀ ⊆ H.incEdges x := fun e he ↦ by
      obtain ⟨w, hwe, hwX⟩ := he.2.1
      have hwV₀ : w ∈ V(H.edgeInduce (edgeBoundary H X)) :=
        hVH₀ ▸ Set.mem_sUnion.mpr ⟨e, he, hwe⟩
      have hwx : w = x := Set.mem_singleton_iff.mp (hX₀ ▸ ⟨hwX, hwV₀⟩)
      exact ⟨he.1, hwx ▸ hwe⟩
    have hB_sdiff : edgeBoundary H (X \ {x}) = H.incEdges x \ E₀ := by
      ext e
      simp only [mem_edgeBoundary_iff, Set.mem_sdiff, Hypergraph.mem_incEdges_iff]
      constructor
      · rintro ⟨heE, ⟨u, hue, huX, hux⟩, ⟨v, hve, hvV, hvn⟩⟩
        have he_not_E₀ : e ∉ E₀ := fun heB ↦ by
          have huV₀ : u ∈ V(H.edgeInduce (edgeBoundary H X)) :=
            hVH₀ ▸ Set.mem_sUnion.mpr ⟨e, heB, hue⟩
          have hux' : u = x := Set.mem_singleton_iff.mp (hX₀ ▸ ⟨huX, huV₀⟩)
          exact hux (Set.mem_singleton_iff.mpr hux')
        have hvX : v ∈ X := by
          by_contra hnvX
          exact he_not_E₀ ⟨heE, ⟨u, hue, huX⟩, ⟨v, hve, hvV, hnvX⟩⟩
        have hvx : v = x := by
          by_contra hne
          exact hvn ⟨hvX, Set.mem_singleton_iff.not.mpr hne⟩
        exact ⟨⟨heE, hvx ▸ hve⟩, he_not_E₀⟩
      · rintro ⟨⟨heE, hxe⟩, he_not_E₀⟩
        have h2 := hFL.two_le_ncard heE
        obtain ⟨u, hue, hux⟩ := (Set.ncard_pos (hFL.finite_of_mem heE).sdiff).mp
          (by rw [Set.ncard_sdiff_singleton_of_mem hxe]; omega)
        have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet heE hue
        have huX : u ∈ X := by
          by_contra hnuX
          exact he_not_E₀ ⟨heE, ⟨x, hxe, hxX⟩, ⟨u, hue, huV, hnuX⟩⟩
        exact ⟨heE, ⟨u, hue, huX, hux⟩, ⟨x, hxe, hxV, fun h ↦ h.2 (Set.mem_singleton x)⟩⟩
    have hXc_ne : (V(H) \ (X \ {x})).Nonempty := ⟨x, hxV, fun h ↦ h.2 (Set.mem_singleton x)⟩
    have hfin_inc : (H.incEdges x).Finite := hLF.finite_incEdges x
    have hB_fin : (edgeBoundary H (X \ {x})).Finite := hB_sdiff ▸ hfin_inc.sdiff
    have hm_le_sdiff : m ≤ H.degree x - m := by
      have hle := edgeConnectivity_le_ncard_edgeBoundary (Set.sdiff_subset.trans hXV)
        hX_sdiff hXc_ne hB_fin
      rwa [hB_sdiff, Set.ncard_sdiff hE₀_sub_inc hE₀_fin, ← Hypergraph.degree_def, hm] at hle
    have hm_le_deg : m ≤ H.degree x := by
      dsimp only [m]
      rw [← hm, Hypergraph.degree_def]
      exact Set.ncard_le_ncard hE₀_sub_inc hfin_inc
    have h2m_le : 2 * m ≤ H.degree x := by omega
    have hcomm_le : commonNeighborCount H x y ≤ m * (r - 1) - 1 := by
      have hsub_comm : H.neighborSet x ∩ H.neighborSet y ⊆ Y₀ \ {y} := fun w ⟨hxw, hyw⟩ ↦ by
        have hxz : HAdj H x w := mem_neighborSet_iff_hAdj.mp hxw
        have hyz : HAdj H y w := mem_neighborSet_iff_hAdj.mp hyw
        have hwV : w ∈ V(H) := hxz.mem_right
        have hnwX : w ∉ X := fun hwX ↦ by
          have hwy₀ := (hAdj_edgeInduce_edgeBoundary_iff hwX hyY).mpr hyz.symm
          have hwx : w = x := Set.mem_singleton_iff.mp (hX₀ ▸ ⟨hwX, hwy₀.mem_left⟩)
          exact hxz.ne hwx.symm
        have hwY : w ∈ V(H) \ X := ⟨hwV, hnwX⟩
        have hxw₀ := (hAdj_edgeInduce_edgeBoundary_iff hxX hwY).mpr hxz
        exact ⟨⟨hwY, hxw₀.mem_right⟩, hyz.ne.symm⟩
      have hY₀_fin : Y₀.Finite := hV₀_fin.inter_of_right _
      calc
        commonNeighborCount H x y
          ≤ (Y₀ \ {y}).ncard := Set.ncard_le_ncard hsub_comm hY₀_fin.sdiff
        _ = Y₀.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyY₀
        _ = m * (r - 1) - 1 := by rw [hY₀_card]
    have hadjH : HAdj H x y := (hAdj_edgeInduce_edgeBoundary_iff hxX hyY).mp hadj₀
    have hnn : 0 ≤ linLuYauCurvature H x y := hcurv x y hadjH
    have hstar_est := linLuYauCurvature_edgeCut_star_le hLF hu hr hlin hX₀ hyY₀
    dsimp only at hstar_est
    have hm_pos : 1 ≤ m := by
      dsimp only [m]; rw [← hm]; exact (Set.ncard_pos hE₀_fin).mpr hE₀_ne
    have hmr_ge : 1 ≤ m * (r - 1) := by
      have : 2 ≤ r - 1 := by omega
      nlinarith
    have hS_r : ((crossSideNeighbors H₀ X₀ Y₀ x y).ncard : ℝ) =
        (m : ℝ) * ((r - 1 : ℕ) : ℝ) - 1 := by
      rw [hS_card, Nat.cast_sub hmr_ge, Nat.cast_mul, Nat.cast_one]
    have hcomm_r : (commonNeighborCount H x y : ℝ) ≤ (m : ℝ) * ((r - 1 : ℕ) : ℝ) - 1 := by
      have hc : (commonNeighborCount H x y : ℝ) ≤ ((m * (r - 1) - 1 : ℕ) : ℝ) :=
        by exact_mod_cast hcomm_le
      rwa [Nat.cast_sub hmr_ge, Nat.cast_mul, Nat.cast_one] at hc
    have h2m_r : 2 * (m : ℝ) ≤ (H.degree x : ℝ) := by exact_mod_cast h2m_le
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hadjH.degree_pos_left hLF)
    have hdy_nonneg : (0 : ℝ) ≤ (H.degree y : ℝ) := Nat.cast_nonneg _
    have hr1_ge2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      have : 2 ≤ r - 1 := by omega
      exact_mod_cast this
    have hlhs_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) *
        linLuYauCurvature H x y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hdx_pos.le) hdy_nonneg) hnn
    have hterm2_nonpos : (H.degree y : ℝ) *
        (2 * ((crossSideNeighbors H₀ X₀ Y₀ x y).ncard : ℝ) + 2 -
          ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ)) ≤ 0 := by
      rw [hS_r]
      have hneg : 2 * ((m : ℝ) * ((r - 1 : ℕ) : ℝ) - 1) + 2 -
          ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) =
          ((r - 1 : ℕ) : ℝ) * (2 * (m : ℝ) - (H.degree x : ℝ)) := by ring
      rw [hneg]
      exact mul_nonpos_of_nonneg_of_nonpos hdy_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    have hprod_pos : 0 ≤ (H.degree x : ℝ) *
        ((commonNeighborCount H x y : ℝ) + 2 - ((r - 1 : ℕ) : ℝ) * (H.degree y : ℝ)) := by
      linarith
    have hfactor_nn : 0 ≤ (commonNeighborCount H x y : ℝ) + 2 -
        ((r - 1 : ℕ) : ℝ) * (H.degree y : ℝ) := by
      by_contra hlt
      push Not at hlt
      linarith [mul_neg_of_pos_of_neg hdx_pos hlt]
    have hdy_bound_r : ((r - 1 : ℕ) : ℝ) * (H.degree y : ℝ) ≤
        (m : ℝ) * ((r - 1 : ℕ) : ℝ) + 1 := by linarith
    have hdy_bound : (r - 1) * H.degree y ≤ m * (r - 1) + 1 := by exact_mod_cast hdy_bound_r
    have hdy_le_m : H.degree y ≤ m := by
      by_contra hgt
      have hge : m + 1 ≤ H.degree y := by omega
      have hmul : (r - 1) * (m + 1) ≤ (r - 1) * H.degree y := Nat.mul_le_mul_left (r - 1) hge
      have : 2 ≤ r - 1 := by omega
      nlinarith
    exact (minDegree_le_degree_of_mem hyV).trans hdy_le_m
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hX_sdiff
    have hX_eq : X = {x} := Set.Subset.antisymm hX_sdiff (Set.singleton_subset_iff.mpr hxX)
    have hE₀_eq : edgeBoundary H X = H.incEdges x := by
      rw [hX_eq, edgeBoundary_singleton_eq_incEdges hFL x]
    have hm_eq : m = H.degree x := by
      dsimp only [m]
      rw [← hm, hE₀_eq, Hypergraph.degree_def]
    dsimp only [m] at hm_eq ⊢
    rw [hm_eq]
    exact minDegree_le_degree_of_mem hxV

/-- **Edge-connectivity rigidity for `r`-uniform linear hypergraphs with nonnegative Lin--Lu--Yau
curvature.** Every locally finite connected `r`-uniform linear hypergraph (`3 ≤ r`) with at least
one hyperedge and nonnegative Lin--Lu--Yau curvature satisfies
`edgeConnectivity H = H.minDegree`. -/
theorem edgeConnectivity_eq_minDegree_of_hasNonnegLLYCurvature {V : Type*}
    {H : Hypergraph V} {r : ℕ} (hLF : IsLocallyFinite H) (hc : H.IsConnected)
    (hu : H.IsUniform r) (hlin : H.IsLinear) (hr : 3 ≤ r) (hE : E(H).Nonempty)
    (hcurv : HasNonnegLLYCurvature H) :
    edgeConnectivity H = H.minDegree := by
  refine le_antisymm (edgeConnectivity_le_minDegree hLF) ?_
  obtain ⟨e₀, he₀⟩ := hE
  have he₀_card : e₀.ncard = r := hu.ncard_eq he₀
  have hn_sub : ¬ e₀.Subsingleton := fun hsub ↦ by
    rcases e₀.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at he₀_card; omega
    · have heq : e₀ = {x} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hx) (Set.singleton_subset_iff.mpr hx)
      rw [heq, Set.ncard_singleton] at he₀_card
      omega
  obtain ⟨a, hae₀, b, hbe₀, hab⟩ := Set.not_subsingleton_iff.mp hn_sub
  have h2 : 2 ≤ V(H).encard := by
    rw [← Set.encard_pair hab]
    exact Set.encard_le_encard (Set.pair_subset (H.mem_vertexSet_of_mem_edgeSet he₀ hae₀)
      (H.mem_vertexSet_of_mem_edgeSet he₀ hbe₀))
  obtain ⟨X, hXV, hX, hY, hE₀_fin, hm⟩ := exists_min_edgeBoundary hLF h2
  have hE₀_ne : (edgeBoundary H X).Nonempty :=
    edgeBoundary_nonempty_of_isConnected hc hXV hX hY
  let E₀ := edgeBoundary H X
  let H₀ := H.edgeInduce E₀
  let X₀ := X ∩ V(H₀)
  let Y₀ := (V(H) \ X) ∩ V(H₀)
  let m := edgeConnectivity H
  have hbip₀ : IsBipartiteWRT H₀ X₀ Y₀ := isBipartiteWRT_edgeInduce_edgeBoundary hXV hE₀_ne
  by_cases hstar : IsBipartiteStarWRT H₀ X₀ Y₀
  · rcases isBipartiteStarWRT_iff_centerLeft_or_centerRight.mp hstar with hL | hR
    · exact minDegree_le_of_star_center_left hLF hu hlin hr hcurv hXV hE₀_fin hE₀_ne hm hL
    · have hEB_symm : edgeBoundary H (V(H) \ X) = E₀ := edgeBoundary_sdiff_self H hXV
      have hsdiff_sdiff : V(H) \ (V(H) \ X) = X := by
        ext z
        simp only [Set.mem_sdiff]
        exact ⟨fun ⟨hzV, hnn⟩ ↦ by by_contra hnx; exact hnn ⟨hzV, hnx⟩,
          fun hzX ↦ ⟨hXV hzX, fun h ↦ h.2 hzX⟩⟩
      have hYV : V(H) \ X ⊆ V(H) := Set.sdiff_subset
      have hE₀_fin' : (edgeBoundary H (V(H) \ X)).Finite := hEB_symm.symm ▸ hE₀_fin
      have hE₀_ne' : (edgeBoundary H (V(H) \ X)).Nonempty := hEB_symm.symm ▸ hE₀_ne
      have hm' : (edgeBoundary H (V(H) \ X)).ncard = edgeConnectivity H := hEB_symm.symm ▸ hm
      have hR' : IsBipartiteStarCenterLeft (H.edgeInduce (edgeBoundary H (V(H) \ X)))
          ((V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H (V(H) \ X))))
          ((V(H) \ (V(H) \ X)) ∩ V(H.edgeInduce (edgeBoundary H (V(H) \ X)))) := by
        simpa only [hEB_symm, hsdiff_sdiff] using hR
      exact minDegree_le_of_star_center_left hLF hu hlin hr hcurv hYV hE₀_fin' hE₀_ne' hm' hR'
  · have hsubE : E₀ ⊆ E(H) := edgeBoundary_subset_edgeSet H X
    have hVH₀ : V(H₀) = ⋃₀ E₀ := (H.edgeInduce_eq_of_subset hsubE).1
    have hEH₀ : E(H₀) = E₀ := (H.edgeInduce_eq_of_subset hsubE).2
    have hV₀_fin : V(H₀).Finite := by
      rw [hVH₀]
      exact hE₀_fin.sUnion fun e he ↦ hu.finite_of_mem he.1
    have hu₀ : H₀.IsUniform r := fun e he ↦ hu e (hsubE (hEH₀ ▸ he))
    have hlin₀ : H₀.IsLinear := hlin.edgeInduce E₀
    have hsize₀ : H₀.size = m := by rw [Hypergraph.size_def, hEH₀, hm]
    obtain ⟨x, hxX₀, y, hyY₀, hadj₀, hS_lt⟩ :=
      exists_crossSideNeighbors_lt hV₀_fin hu₀ hr hlin₀ hbip₀ hstar
    rw [hsize₀] at hS_lt
    have hadjH : HAdj H x y := (hAdj_edgeInduce_edgeBoundary_iff hxX₀.1 hyY₀.1).mp hadj₀
    have hnn : 0 ≤ linLuYauCurvature H x y := hcurv x y hadjH
    have hcut_est := linLuYauCurvature_edgeCut_le hLF hu hr hlin hE₀_fin hxX₀ hyY₀ hadj₀
    dsimp only at hcut_est
    have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hVS_lt : (H₀.order : ℝ) + 2 * ((crossSideNeighbors H₀ X₀ Y₀ x y).ncard : ℝ) <
        2 * ((m : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) - 2 := by
      rw [hr1_eq]
      linarith
    let D : ℝ := max (H.degree x : ℝ) (H.degree y : ℝ)
    let d : ℝ := min (H.degree x : ℝ) (H.degree y : ℝ)
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hadjH.degree_pos_left hLF)
    have hdy_pos : (0 : ℝ) < (H.degree y : ℝ) := Nat.cast_pos.mpr (hadjH.symm.degree_pos_left hLF)
    have hD_pos : 0 < D := lt_max_of_lt_left hdx_pos
    have hd_le_D : d ≤ D := min_le_max
    have hmul_Dd : (H.degree x : ℝ) * (H.degree y : ℝ) = D * d := by
      dsimp only [D, d]
      rcases le_total (H.degree x : ℝ) (H.degree y : ℝ) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, mul_comm]
      · rw [max_eq_left hle, min_eq_right hle]
    have hmul_2r : 2 * ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) =
        2 * ((r - 1 : ℕ) : ℝ) * (D * d) := by
      rw [mul_assoc (2 * ((r - 1 : ℕ) : ℝ)), hmul_Dd]
    have hmin_le_d : (H.minDegree : ℝ) ≤ d := by
      dsimp only [d]
      refine le_min ?_ ?_
      · exact_mod_cast minDegree_le_degree_of_mem hadjH.mem_left
      · exact_mod_cast minDegree_le_degree_of_mem hadjH.mem_right
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlhs_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) *
        linLuYauCurvature H x y :=
      mul_nonneg (mul_nonneg (mul_nonneg hr1_pos.le hdx_pos.le) hdy_pos.le) hnn
    have hstrict1 : 0 < D * (2 * ((m : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) - 2) + 2 * d -
        2 * ((r - 1 : ℕ) : ℝ) * (D * d) := by
      have hmul_lt := mul_lt_mul_of_pos_left hVS_lt hD_pos
      have hcut' : ((r - 1 : ℕ) : ℝ) * (H.degree x : ℝ) * (H.degree y : ℝ) *
          linLuYauCurvature H x y ≤
          D * ((H₀.order : ℝ) + 2 * ((crossSideNeighbors H₀ X₀ Y₀ x y).ncard : ℝ)) + 2 * d -
            2 * ((r - 1 : ℕ) : ℝ) * (D * d) := by
        change _ ≤ max (H.degree x : ℝ) (H.degree y : ℝ) *
            ((H.edgeInduce (edgeBoundary H X)).order +
              2 * ((crossSideNeighbors (H.edgeInduce (edgeBoundary H X))
                (X ∩ V(H.edgeInduce (edgeBoundary H X)))
                ((V(H) \ X) ∩ V(H.edgeInduce (edgeBoundary H X))) x y).ncard : ℝ)) +
          2 * min (H.degree x : ℝ) (H.degree y : ℝ) - 2 * ((r - 1 : ℕ) : ℝ) * (D * d)
        linarith [hcut_est, hmul_2r]
      linarith
    have hident : D * (2 * ((m : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) - 2) + 2 * d -
        2 * ((r - 1 : ℕ) : ℝ) * (D * d) =
        2 * ((r - 1 : ℕ) : ℝ) * D * ((m : ℝ) + 1 - d) + 2 * (d - D) := by ring
    have hcoeff_pos : 0 < 2 * ((r - 1 : ℕ) : ℝ) * D := by positivity
    have hstrict2 : 0 < 2 * ((r - 1 : ℕ) : ℝ) * D * ((m : ℝ) + 1 - (H.minDegree : ℝ)) := by
      have hmono : 2 * ((r - 1 : ℕ) : ℝ) * D * ((m : ℝ) + 1 - d) ≤
          2 * ((r - 1 : ℕ) : ℝ) * D * ((m : ℝ) + 1 - (H.minDegree : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff_pos.le
      linarith
    have hpos_gap : 0 < (m : ℝ) + 1 - (H.minDegree : ℝ) := by
      by_contra hle0
      push Not at hle0
      linarith [mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hle0]
    have hlt_nat : H.minDegree < m + 1 :=
      by exact_mod_cast (by linarith : (H.minDegree : ℝ) < m + 1)
    omega

/-- On a locally finite `r`-uniform linear hypergraph, for each ORCHID kernel
`P ∈ {enStepProb H, eeStepProb H, weStepProb H}` and idleness `α ∈ Set.Ico (1 / 2) 1`,
`HasNonnegLLYCurvature H` is equivalent to `∀ x y, HAdj H x y → 0 ≤ walkOllivierRicci H P α x y`. -/
theorem hasNonnegLLYCurvature_iff_walkOllivierRicci_nonneg {H : Hypergraph V} {r : ℕ}
    {P : V → V → ℝ} {α : ℝ} (hLF : IsLocallyFinite H) (hu : H.IsUniform r) (hlin : H.IsLinear)
    (hP : P ∈ ({enStepProb H, eeStepProb H, weStepProb H} : Set (V → V → ℝ)))
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    HasNonnegLLYCurvature H ↔ ∀ x y, HAdj H x y → 0 ≤ walkOllivierRicci H P α x y := by
  rw [hasNonnegLLYCurvature_def]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_right fun hxy ↦ ?_
  have hr2 : 2 ≤ r := hxy.two_le_of_isUniform hu
  have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu hr2
  have hP_ee : walkOllivierRicci H P α x y = ollivierRicci H α x y := by
    rcases hP with rfl | rfl | rfl
    · exact walkOllivierRicci_en_eq_ee_of_isUniform_isLinear hLF hu hlin α x y
    · rfl
    · exact walkOllivierRicci_we_eq_ee_of_isUniform hLF hu α x y
  rw [hP_ee, ollivierRicci_def]
  change 0 ≤ walkLinLuYau H (eeStepProb H) x y ↔
    0 ≤ walkOllivierRicci H (eeStepProb H) α x y
  exact walkLinLuYau_nonneg_iff_walkOllivierRicci_nonneg hLF hFL
    (isNeighborStepKernel_eeStepProb hLF hFL) hxy hα

/-- **ORCHID lazy-walk sufficiency for edge-connectivity rigidity.** On a locally finite connected
`r`-uniform linear hypergraph (`3 ≤ r`, `E(H).Nonempty`), if
`∀ x y, HAdj H x y → 0 ≤ walkOllivierRicci H P α x y` holds for some
`P ∈ {enStepProb H, eeStepProb H, weStepProb H}` and `α ∈ Set.Ico 0 1`, then
`edgeConnectivity H = H.minDegree`. -/
theorem edgeConnectivity_eq_minDegree_of_walkOllivierRicci_nonneg {H : Hypergraph V} {r : ℕ}
    {P : V → V → ℝ} {α : ℝ} (hLF : IsLocallyFinite H) (hc : H.IsConnected)
    (hu : H.IsUniform r) (hlin : H.IsLinear) (hr : 3 ≤ r) (hE : E(H).Nonempty)
    (hP : P ∈ ({enStepProb H, eeStepProb H, weStepProb H} : Set (V → V → ℝ)))
    (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcurv : ∀ x y, HAdj H x y → 0 ≤ walkOllivierRicci H P α x y) :
    edgeConnectivity H = H.minDegree := by
  refine edgeConnectivity_eq_minDegree_of_hasNonnegLLYCurvature hLF hc hu hlin hr hE ?_
  intro x y hxy
  have hFL : IsFiniteLoopless H := isFiniteLoopless_of_isUniform hu (by omega)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdiv_nn : 0 ≤ walkOllivierRicci H P α x y / (1 - α) := div_nonneg (hcurv x y hxy) h1α.le
  rcases hP with rfl | rfl | rfl
  · have hge := walkLinLuYau_ge_div_one_sub hLF hFL (isNeighborStepKernel_enStepProb hLF hFL)
      hxy hα
    rw [walkLinLuYau_en_eq_ee_of_isUniform_isLinear hLF hu hlin x y] at hge
    exact hdiv_nn.trans hge
  · have hge := walkLinLuYau_ge_div_one_sub hLF hFL (isNeighborStepKernel_eeStepProb hLF hFL)
      hxy hα
    exact hdiv_nn.trans hge
  · have hge := walkLinLuYau_ge_div_one_sub hLF hFL (isNeighborStepKernel_weStepProb hLF hFL)
      hxy hα
    rw [walkLinLuYau_we_eq_ee_of_isUniform hLF hu x y] at hge
    exact hdiv_nn.trans hge

/-- Specialization of `edgeConnectivity_eq_minDegree_of_walkOllivierRicci_nonneg` to the default
equal-edges `α`-lazy Ollivier--Ricci curvature `ollivierRicci H α` for any `α ∈ Set.Ico 0 1`. -/
theorem edgeConnectivity_eq_minDegree_of_ollivierRicci_nonneg {H : Hypergraph V} {r : ℕ}
    {α : ℝ} (hLF : IsLocallyFinite H) (hc : H.IsConnected) (hu : H.IsUniform r)
    (hlin : H.IsLinear) (hr : 3 ≤ r) (hE : E(H).Nonempty) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcurv : ∀ x y, HAdj H x y → 0 ≤ ollivierRicci H α x y) :
    edgeConnectivity H = H.minDegree :=
  edgeConnectivity_eq_minDegree_of_walkOllivierRicci_nonneg hLF hc hu hlin hr hE
    (Or.inr (Or.inl rfl)) hα hcurv

end ConnectivityRigidity

/-! ### 5. Non-Degenerate Intended-Domain Witness: The Fano Plane Steiner Triple System -/

section FanoWitness

/-- The `i`-th cyclic line `{i, i + 1, i + 3}` (`i : Fin 7`) of the Fano plane Steiner triple
system on `Fin 7`, realizing the `7` blocks
`{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}`. -/
@[expose]
def fanoFinset (i : Fin 7) : Finset (Fin 7) :=
  {i, i + 1, i + 3}

/-- Definitional unfolding of `fanoFinset`. -/
lemma fanoFinset_def (i : Fin 7) : fanoFinset i = {i, i + 1, i + 3} := rfl

private lemma fanoFinset_card (i : Fin 7) : (fanoFinset i).card = 3 := by
  fin_cases i <;> decide

private lemma fanoFinset_injective : Function.Injective fanoFinset := by
  intro i j h
  revert i j h
  decide

private lemma fanoFinset_coe_injective :
    Function.Injective (fun i : Fin 7 ↦ (fanoFinset i : Set (Fin 7))) :=
  Finset.coe_injective.comp fanoFinset_injective

private lemma fanoFinset_linear_dec :
    ∀ i j : Fin 7, i ≠ j → ∀ a b : Fin 7,
      a ∈ fanoFinset i → a ∈ fanoFinset j → b ∈ fanoFinset i → b ∈ fanoFinset j → a = b := by
  decide

private lemma fanoFinset_exists_pair_dec :
    ∀ x y : Fin 7, x ≠ y → ∃ i : Fin 7, x ∈ fanoFinset i ∧ y ∈ fanoFinset i := by
  decide

private lemma fanoFinset_inc_card_dec (x : Fin 7) :
    (Finset.univ.filter (fun i : Fin 7 ↦ x ∈ fanoFinset i)).card = 3 := by
  fin_cases x <;> decide

/-- The Fano plane hypergraph on `Fin 7` with vertex set `Set.univ` and the `7` cyclic blocks
`{i, i + 1, i + 3}` (`i : Fin 7`). -/
@[expose]
def fanoHypergraph : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := Set.range fun i : Fin 7 ↦ (fanoFinset i : Set (Fin 7))
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional vertex set of `fanoHypergraph`. -/
@[simp, grind =]
theorem fanoHypergraph_vertexSet : V(fanoHypergraph) = Set.univ := rfl

/-- Definitional hyperedge set of `fanoHypergraph`. -/
theorem fanoHypergraph_edgeSet :
    E(fanoHypergraph) = Set.range (fun i : Fin 7 ↦ (fanoFinset i : Set (Fin 7))) := rfl

/-- `fanoHypergraph` is locally finite. -/
theorem fanoHypergraph_isLocallyFinite : IsLocallyFinite fanoHypergraph :=
  isLocallyFinite_of_finite_vertexSet (Set.toFinite _)

/-- `fanoHypergraph` has nonempty hyperedge set (`7` hyperedges). -/
theorem fanoHypergraph_edgeSet_nonempty : E(fanoHypergraph).Nonempty :=
  ⟨(fanoFinset 0 : Set (Fin 7)), 0, rfl⟩

/-- `fanoHypergraph` is `3`-uniform. -/
theorem fanoHypergraph_isUniform : fanoHypergraph.IsUniform 3 := by
  rintro e ⟨i, rfl⟩
  exact ⟨(fanoFinset i).finite_toSet,
    (Set.ncard_coe_finset (fanoFinset i)).trans (fanoFinset_card i)⟩

/-- `fanoHypergraph` is linear: every two distinct lines meet in at most one point. -/
theorem fanoHypergraph_isLinear : fanoHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne a ⟨hai, haj⟩ b ⟨hbi, hbj⟩
  have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
  exact fanoFinset_linear_dec i j hij a b hai haj hbi hbj

/-- Two vertices of `fanoHypergraph` are strictly adjacent iff they are distinct. -/
@[simp, grind =]
theorem fanoHypergraph_hAdj_iff {x y : Fin 7} :
    HAdj fanoHypergraph x y ↔ x ≠ y := by
  refine ⟨HAdj.ne, fun hne ↦ ⟨hne, ?_⟩⟩
  obtain ⟨i, hxi, hyi⟩ := fanoFinset_exists_pair_dec x y hne
  exact ⟨(fanoFinset i : Set (Fin 7)), ⟨i, rfl⟩, hxi, hyi⟩

/-- `fanoHypergraph` is connected. -/
theorem fanoHypergraph_isConnected : fanoHypergraph.IsConnected := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun {u} _ {v} _ ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact Hypergraph.VertReachable.refl (Set.mem_univ u)
  · exact (fanoHypergraph_hAdj_iff.mpr hne).vertReachable

/-- The `2`-section of `fanoHypergraph` is the complete graph `⊤` on `V(fanoHypergraph)`. -/
theorem twoSection_fanoHypergraph_eq_top : twoSection fanoHypergraph = ⊤ := by
  ext u v
  rw [twoSection_adj, fanoHypergraph_hAdj_iff, SimpleGraph.top_adj, ne_eq, ne_eq, Subtype.ext_iff]

private lemma linLuYauRicci_congr {W : Type*} {G₁ G₂ : SimpleGraph W}
    [inst₁ : G₁.LocallyFinite] [inst₂ : G₂.LocallyFinite] (h : G₁ = G₂) (u v : W) :
    G₁.linLuYauRicci u v = G₂.linLuYauRicci u v := by
  subst h
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

/-- Every pair of distinct vertices `x ≠ y` in `fanoHypergraph` has exact Lin--Lu--Yau curvature
`7 / 6`. -/
theorem fanoHypergraph_linLuYauCurvature_eq {x y : Fin 7} (hne : x ≠ y) :
    linLuYauCurvature fanoHypergraph x y = 7 / 6 := by
  have hadj : HAdj fanoHypergraph x y := fanoHypergraph_hAdj_iff.mpr hne
  have hFL := isFiniteLoopless_of_isUniform fanoHypergraph_isUniform (by decide : 2 ≤ 3)
  let _ := twoSectionLocallyFinite fanoHypergraph_isLocallyFinite hFL
  let _ : Fintype V(fanoHypergraph) := Fintype.ofFinite V(fanoHypergraph)
  have hcard : Fintype.card V(fanoHypergraph) = 7 := by
    rw [Fintype.card_eq_nat_card, fanoHypergraph_vertexSet, Nat.card_coe_set_eq,
      Set.ncard_univ, Nat.card_fin]
  rw [linLuYauCurvature_eq_twoSection_of_isUniform_isLinear fanoHypergraph_isLocallyFinite
      fanoHypergraph_isUniform fanoHypergraph_isLinear hadj,
    linLuYauRicci_congr twoSection_fanoHypergraph_eq_top,
    SimpleGraph.linLuYauRicci_top (by omega : 2 ≤ Fintype.card V(fanoHypergraph))
      (fun h ↦ hne (congrArg Subtype.val h)),
    hcard]
  norm_num

/-- `fanoHypergraph` has strictly positive Lin--Lu--Yau curvature (`7 / 6 > 0` on every adjacent
pair). -/
theorem fanoHypergraph_hasPosLLYCurvature : HasPosLLYCurvature fanoHypergraph := by
  intro x y hxy
  rw [fanoHypergraph_linLuYauCurvature_eq hxy.ne]
  norm_num

/-- Every vertex of `fanoHypergraph` has incidence degree `3`. -/
theorem fanoHypergraph_degree_eq_three (x : Fin 7) : fanoHypergraph.degree x = 3 := by
  let S : Finset (Fin 7) := Finset.univ.filter (fun i : Fin 7 ↦ x ∈ fanoFinset i)
  have hinc : fanoHypergraph.incEdges x =
      (fun i : Fin 7 ↦ (fanoFinset i : Set (Fin 7))) '' (S : Set (Fin 7)) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, fanoHypergraph_edgeSet, Set.mem_range, Set.mem_image,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨⟨i, rfl⟩, hxi⟩
      exact ⟨i, hxi, rfl⟩
    · rintro ⟨i, hxi, rfl⟩
      exact ⟨⟨i, rfl⟩, hxi⟩
  rw [Hypergraph.degree_def, hinc, Set.ncard_image_of_injective _ fanoFinset_coe_injective,
    Set.ncard_coe_finset, fanoFinset_inc_card_dec x]

/-- `fanoHypergraph` has minimum incidence degree `3`. -/
@[simp]
theorem fanoHypergraph_minDegree_eq_three : fanoHypergraph.minDegree = 3 := by
  have himg : fanoHypergraph.degree '' V(fanoHypergraph) = {3} := by
    ext d
    simp only [Set.mem_image, fanoHypergraph_vertexSet, Set.mem_univ, true_and,
      fanoHypergraph_degree_eq_three, Set.mem_singleton_iff, exists_const]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [Hypergraph.minDegree_def, himg, csInf_singleton]

/-- `fanoHypergraph` has edge-connectivity `3`. -/
@[simp]
theorem fanoHypergraph_edgeConnectivity_eq_three : edgeConnectivity fanoHypergraph = 3 := by
  rw [edgeConnectivity_eq_minDegree_of_hasNonnegLLYCurvature fanoHypergraph_isLocallyFinite
    fanoHypergraph_isConnected fanoHypergraph_isUniform fanoHypergraph_isLinear (le_refl 3)
    fanoHypergraph_edgeSet_nonempty fanoHypergraph_hasPosLLYCurvature.hasNonnegLLYCurvature,
    fanoHypergraph_minDegree_eq_three]

/-- Non-degenerate intended-domain witness for
`edgeConnectivity_eq_minDegree_of_hasNonnegLLYCurvature`: the Fano plane on `Fin 7` is locally
finite, connected, `3`-uniform, linear, nonempty, and strictly positively curved with
`edgeConnectivity = minDegree = 3`. -/
theorem exists_fano_connectivity_rigidity_witness :
    ∃ H : Hypergraph (Fin 7),
      IsLocallyFinite H ∧ H.IsConnected ∧ H.IsUniform 3 ∧ H.IsLinear ∧ E(H).Nonempty ∧
      HasPosLLYCurvature H ∧ HasNonnegLLYCurvature H ∧
      H.minDegree = 3 ∧ edgeConnectivity H = 3 :=
  ⟨fanoHypergraph, fanoHypergraph_isLocallyFinite, fanoHypergraph_isConnected,
    fanoHypergraph_isUniform, fanoHypergraph_isLinear, fanoHypergraph_edgeSet_nonempty,
    fanoHypergraph_hasPosLLYCurvature, fanoHypergraph_hasPosLLYCurvature.hasNonnegLLYCurvature,
    fanoHypergraph_minDegree_eq_three, fanoHypergraph_edgeConnectivity_eq_three⟩

end FanoWitness

end Papers.arxiv_2608_06029
