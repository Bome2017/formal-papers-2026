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


public import Papers.arxiv_2608_06029.HypergraphIdleness

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Simple-Graph Hypergraph Embedding and Lin--Lu--Yau Bridge

Embeds any locally finite simple graph `G` as a `2`-uniform hypergraph `simpleGraphToHypergraph G`,
identifies its lazy Ollivier--Ricci curvature and `α ↑ 1` Lin--Lu--Yau limit `graphLazyLinLuYau`
with `SimpleGraph.linLuYauRicci`, and deduces concavity and `3`-piece piecewise affinity of
`α ↦ graphLazyOllivierRicci G α x y`.

## Main declarations

- `Papers.arxiv_2608_06029.simpleGraphToHypergraph`: `2`-uniform hypergraph on non-isolated
  vertices of a simple graph `G`.
- `Papers.arxiv_2608_06029.graphLazyOllivierRicci_eq_ollivierRicci_simpleGraphToHypergraph`:
  agreement of `α`-lazy Ollivier--Ricci curvatures on `G` and `simpleGraphToHypergraph G`.
- `Papers.arxiv_2608_06029.graphLazyLinLuYau_eq_linLuYauRicci`: exact equality between the
  `α ↑ 1` limit `graphLazyLinLuYau G x y` and `SimpleGraph.linLuYauRicci G x y`.
- `Papers.arxiv_2608_06029.graphLazyOllivierRicci_isPiecewiseAffineOnIcc_three`: concavity and
  `3`-piece piecewise affinity of `α ↦ graphLazyOllivierRicci G α x y` on `[0, 1]`.

## Source correspondence

- `\\label{thm:piecewise linear property for graphs}` (concavity and `3`-piece structure):
  `graphLazyOllivierRicci_isPiecewiseAffineOnIcc_three`.
- `\\label{eq:LLY}` (graph specialization): `graphLazyLinLuYau_eq_linLuYauRicci`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Hypergraph ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2608_06029
section GraphBourneEtAl

variable {W : Type*}

/-- 2-uniform hypergraph representation of a simple graph `G` on non-isolated vertices. -/
def simpleGraphToHypergraph (G : SimpleGraph W) : Hypergraph W where
  vertexSet := {x : W | ∃ y, G.Adj x y}
  edgeSet := {e : Set W | ∃ x y : W, G.Adj x y ∧ e = {x, y}}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨x, y, hxy, rfl⟩ z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzy
    · exact ⟨y, hxy⟩
    · rw [Set.mem_singleton_iff] at hzy; subst hzy; exact ⟨x, hxy.symm⟩

/-- `simpleGraphToHypergraph G` is locally finite when `G` is locally finite. -/
theorem simpleGraphToHypergraph_isLocallyFinite (G : SimpleGraph W) [G.LocallyFinite] :
    IsLocallyFinite (simpleGraphToHypergraph G) := fun x _ ↦ by
  have hsub : (simpleGraphToHypergraph G).incEdges x ⊆
      (fun y : W ↦ ({x, y} : Set W)) '' (G.neighborSet x) := by
    rintro e ⟨⟨u, v, huv, rfl⟩, hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxv
    · exact ⟨v, huv, rfl⟩
    · rw [Set.mem_singleton_iff] at hxv; subst hxv
      refine ⟨u, huv.symm, Set.pair_comm x u⟩
  exact ((Set.toFinite (G.neighborSet x)).image _).subset hsub

/-- `simpleGraphToHypergraph G` is finite-edged and loopless. -/
theorem simpleGraphToHypergraph_isFiniteLoopless (G : SimpleGraph W) :
    IsFiniteLoopless (simpleGraphToHypergraph G) := by
  rintro e ⟨x, y, hxy, rfl⟩
  exact ⟨Set.toFinite _, by rw [Set.ncard_pair hxy.ne]⟩

/-- Adjacency in `simpleGraphToHypergraph G` coincides with `G.Adj`. -/
theorem simpleGraphToHypergraph_hAdj_iff (G : SimpleGraph W) {x y : W} :
    HAdj (simpleGraphToHypergraph G) x y ↔ G.Adj x y := by
  constructor
  · rintro ⟨hne, e, ⟨u, v, huv, rfl⟩, hx, hy⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxv <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyw
    · exact False.elim (hne rfl)
    · rw [Set.mem_singleton_iff] at hyw; subst hyw; exact huv
    · rw [Set.mem_singleton_iff] at hxv; subst hxv; exact huv.symm
    · rw [Set.mem_singleton_iff] at hxv hyw; subst hxv; subst hyw; exact False.elim (hne rfl)
  · intro hxy
    exact ⟨hxy.ne, {x, y}, ⟨x, y, hxy, rfl⟩, Set.mem_insert _ _,
      Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

/-- Vertex incidence degree in `simpleGraphToHypergraph G` equals `G.degree`. -/
theorem simpleGraphToHypergraph_degree_eq (G : SimpleGraph W) [G.LocallyFinite] (x : W) :
    (simpleGraphToHypergraph G).degree x = G.degree x := by
  classical
  have himg : (simpleGraphToHypergraph G).incEdges x =
      (fun y : W ↦ ({x, y} : Set W)) '' (G.neighborSet x) := by
    ext e
    constructor
    · rintro ⟨⟨u, v, huv, rfl⟩, hx⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxv
      · exact ⟨v, huv, rfl⟩
      · rw [Set.mem_singleton_iff] at hxv; subst hxv
        exact ⟨u, huv.symm, Set.pair_comm x u⟩
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨⟨x, y, hxy, rfl⟩, Set.mem_insert _ _⟩
  have hinj : Set.InjOn (fun y : W ↦ ({x, y} : Set W)) (G.neighborSet x) := by
    intro y hy z hz heq
    have hmem : z ∈ ({x, y} : Set W) := by
      have : z ∈ ({x, z} : Set W) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
      dsimp only at heq
      rw [heq]
      exact this
    rcases Set.mem_insert_iff.mp hmem with hzx | hzy
    · exact False.elim ((hz : G.Adj x z).ne hzx.symm)
    · exact (Set.mem_singleton_iff.mp hzy).symm
  rw [Hypergraph.degree_def, himg, hinj.ncard_image, ← G.card_neighborFinset_eq_degree,
    ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

/-- Equal-edges step probability on `simpleGraphToHypergraph G` equals `(G.degree x)⁻¹` on
neighbors. -/
theorem simpleGraphToHypergraph_eeStepProb_eq (G : SimpleGraph W) [G.LocallyFinite]
    (x z : W) :
    eeStepProb (simpleGraphToHypergraph G) x z =
      let _ := Classical.propDecidable
      if G.Adj x z then (G.degree x : ℝ)⁻¹ else 0 := by
  classical
  rw [eeStepProb_def]
  dsimp only
  by_cases hadj : G.Adj x z
  · have hadjH : HAdj (simpleGraphToHypergraph G) x z :=
      (simpleGraphToHypergraph_hAdj_iff G).mpr hadj
    rw [ite_eq_left hadjH, ite_eq_left hadj, simpleGraphToHypergraph_degree_eq G x]
    have hset : {e ∈ E(simpleGraphToHypergraph G) | x ∈ e ∧ z ∈ e} = {({x, z} : Set W)} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨u, v, huv, rfl⟩, hx, hz⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hxv <;>
          rcases Set.mem_insert_iff.mp hz with rfl | hzv
        · exact False.elim (hadj.ne rfl)
        · rw [Set.mem_singleton_iff] at hzv; subst hzv; rfl
        · rw [Set.mem_singleton_iff] at hxv; subst hxv; exact Set.pair_comm z x
        · rw [Set.mem_singleton_iff] at hxv hzv; subst hxv; subst hzv
          exact False.elim (hadj.ne rfl)
      · rintro rfl
        exact ⟨⟨x, z, hadj, rfl⟩, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    rw [hset, finsum_mem_singleton, Set.ncard_pair hadj.ne]
    norm_num
  · have hadjH : ¬ HAdj (simpleGraphToHypergraph G) x z := by
      rwa [simpleGraphToHypergraph_hAdj_iff G]
    rw [ite_eq_right hadjH, ite_eq_right hadj]

private noncomputable def mapToSimpleGraphMetric (G : SimpleGraph W) :
    HypergraphMetric (simpleGraphToHypergraph G) → SimpleGraph.WithGraphMetric G :=
  fun z ↦ SimpleGraph.toGraphMetric G (ofHypergraphMetric (simpleGraphToHypergraph G) z).1

/-- Hyperpath `edist` on `simpleGraphToHypergraph G` coincides with `G.edist`. -/
theorem simpleGraphToHypergraph_edist_eq (G : SimpleGraph W)
    {u v : W} (hu : u ∈ V(simpleGraphToHypergraph G)) (hv : v ∈ V(simpleGraphToHypergraph G)) :
    (simpleGraphToHypergraph G).edist u v = G.edist u v := by
  let H := simpleGraphToHypergraph G
  rw [H.edist_eq_primalGraph_induce_edist ⟨u, hu⟩ ⟨v, hv⟩]
  have heq : ∀ {a b : W} {ha : a ∈ V(H)} {hb : b ∈ V(H)}
      (p : (H.primalGraph.induce V(H)).Walk ⟨a, ha⟩ ⟨b, hb⟩),
      ∃ q : G.Walk a b, q.length = p.length := by
    intro a b ha hb p
    have walk_map : ∀ {x' y' : V(H)} (p' : (H.primalGraph.induce V(H)).Walk x' y'),
        ∃ q : G.Walk x'.1 y'.1, q.length = p'.length := by
      intro x' y' p'
      induction p' with
      | nil => exact ⟨.nil, rfl⟩
      | @cons a' b' c' hab p'' ih =>
        obtain ⟨q, hq⟩ := ih
        have habG : G.Adj a'.1 b'.1 := (simpleGraphToHypergraph_hAdj_iff G).mp hab
        exact ⟨.cons habG q, by simp [hq]⟩
    exact walk_map p
  have heq2 : ∀ {a b : W} (ha : a ∈ V(H)) (q : G.Walk a b),
      ∃ hb : b ∈ V(H), ∃ p : (H.primalGraph.induce V(H)).Walk ⟨a, ha⟩ ⟨b, hb⟩,
        p.length = q.length := by
    intro a b ha q
    induction q with
    | nil => exact ⟨ha, .nil, rfl⟩
    | @cons a' b' c' hab _ ih =>
      have hb' : b' ∈ V(H) := ⟨a', hab.symm⟩
      obtain ⟨hc', p, hp⟩ := ih hb'
      have habH : (H.primalGraph.induce V(H)).Adj ⟨a', ha⟩ ⟨b', hb'⟩ :=
        (simpleGraphToHypergraph_hAdj_iff G).mpr hab
      exact ⟨hc', .cons habH p, by simp [hp]⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q ↦ ?_
    obtain ⟨hv', p, hp⟩ := heq2 hu q
    exact (SimpleGraph.edist_le p).trans_eq (by simp [hp])
  · refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := heq p
    exact (SimpleGraph.edist_le q).trans_eq (by simp [hq])

private lemma edist_mapToSimpleGraphMetric (G : SimpleGraph W)
    (z w : HypergraphMetric (simpleGraphToHypergraph G)) :
    edist (mapToSimpleGraphMetric G z) (mapToSimpleGraphMetric G w) = edist z w := by
  rw [mapToSimpleGraphMetric, mapToSimpleGraphMetric, SimpleGraph.edist_withGraphMetric,
    SimpleGraph.ofGraphMetric_toGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
    ← toHypergraphMetric_ofHypergraphMetric (simpleGraphToHypergraph G) z,
    ← toHypergraphMetric_ofHypergraphMetric (simpleGraphToHypergraph G) w,
    edist_toHypergraphMetric]
  simp only [ofHypergraphMetric_toHypergraphMetric]
  congr 1
  exact (simpleGraphToHypergraph_edist_eq G
    (ofHypergraphMetric (simpleGraphToHypergraph G) z).2
    (ofHypergraphMetric (simpleGraphToHypergraph G) w).2).symm

/-- Finite-support decomposition of a discrete measure vanishing outside a `Finset`. -/
theorem measure_eq_sum_singletons_of_compl_finset {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (S : Finset α) (hS : μ (S : Set α)ᶜ = 0)
    (t : Set α) :
    let _ := Classical.propDecidable
    μ t = ∑ s ∈ S, (if s ∈ t then μ {s} else 0) := by
  classical
  have ht_eq : μ t = μ (t ∩ S) := by
    have hu : t = (t ∩ S) ∪ (t \ S) := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe, Set.mem_sdiff]; tauto
    have hsub_sdiff : t \ (S : Set α) ⊆ (S : Set α)ᶜ := fun _ h ↦ h.2
    have hts0 : μ (t \ S) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub_sdiff).trans_eq hS)
    have hdisj : Disjoint (t ∩ (S : Set α)) (t \ S) :=
      Set.disjoint_iff_inter_eq_empty.mpr (by ext z; simp)
    calc μ t = μ ((t ∩ S) ∪ (t \ S)) := by rw [← hu]
      _ = μ (t ∩ S) + μ (t \ S) := measure_union hdisj MeasurableSet.of_discrete
      _ = μ (t ∩ S) := by rw [hts0, add_zero]
  rw [ht_eq]
  have hbi : t ∩ S = ⋃ s ∈ S, (if s ∈ t then ({s} : Set α) else ∅) := by
    ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hzt, hzS⟩; exact ⟨z, hzS, by simp [hzt]⟩
    · rintro ⟨s, hsS, hzs⟩
      by_cases hst : s ∈ t
      · rw [ite_eq_left hst, Set.mem_singleton_iff] at hzs; subst hzs; exact ⟨hst, hsS⟩
      · rw [ite_eq_right hst] at hzs; exact False.elim hzs
  rw [hbi, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hst : s ∈ t
    · rw [ite_eq_left hst, ite_eq_left hst]
    · rw [ite_eq_right hst, ite_eq_right hst, measure_empty]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
    · rw [ite_eq_left ha, ite_eq_left hb]
      exact Set.disjoint_singleton.mpr hab
    · rw [ite_eq_left ha, ite_eq_right hb]
      exact Set.disjoint_empty _
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact Set.empty_disjoint _
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact Set.empty_disjoint _
  · intro _ _; exact MeasurableSet.of_discrete

private lemma map_lazyEEMeasure_simpleGraphToHypergraph (G : SimpleGraph W) [G.LocallyFinite]
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : W} (hx : ∃ y, G.Adj x y) :
    (lazyEEMeasure (simpleGraphToHypergraph G) α x).map (mapToSimpleGraphMetric G) =
      graphLazyMeasure G α x := by
  classical
  have hLF := simpleGraphToHypergraph_isLocallyFinite G
  have hFL := simpleGraphToHypergraph_isFiniteLoopless G
  have hP := isNeighborStepKernel_eeStepProb hLF hFL
  have hdeg : 0 < G.degree x := let ⟨y, hxy⟩ := hx; G.degree_pos_of_adj hxy
  have hniso : ¬ (simpleGraphToHypergraph G).IsIsolated x := by
    obtain ⟨y, hxy⟩ := hx
    exact ((simpleGraphToHypergraph_hAdj_iff G).mpr hxy).not_isIsolated_left
  have _ := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα hx hniso
  let μ₁ := (lazyEEMeasure (simpleGraphToHypergraph G) α x).map (mapToSimpleGraphMetric G)
  let μ₂ := graphLazyMeasure G α x
  have hsingleton : ∀ z : W,
      μ₁ {SimpleGraph.toGraphMetric G z} = μ₂ {SimpleGraph.toGraphMetric G z} := fun z ↦ by
      dsimp only [μ₁, μ₂]
      rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _),
        graphLazyMeasure_singleton G hα hdeg z]
      by_cases hz : z ∈ V(simpleGraphToHypergraph G)
      · have hpre : mapToSimpleGraphMetric G ⁻¹' {SimpleGraph.toGraphMetric G z} =
            {toHypergraphMetric (simpleGraphToHypergraph G) ⟨z, hz⟩} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_singleton_iff, mapToSimpleGraphMetric]
          constructor
          · intro hw
            have h1 : (ofHypergraphMetric (simpleGraphToHypergraph G) w).1 = z :=
              (SimpleGraph.toGraphMetric G).injective hw
            apply (ofHypergraphMetric (simpleGraphToHypergraph G)).injective
            exact Subtype.ext h1
          · intro hw
            subst hw
            simp
        rw [hpre, lazyEEMeasure_def, lazyWalkMeasure_singleton, lazyStepWeight_def,
          simpleGraphToHypergraph_eeStepProb_eq]
        dsimp only
        by_cases hzx : z = x
        · simp [hzx]
        · by_cases hadj : G.Adj x z
          · simp [hzx, hadj, div_eq_mul_inv]
          · simp [hzx, hadj]
      · have hpre : mapToSimpleGraphMetric G ⁻¹' {SimpleGraph.toGraphMetric G z} = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            mapToSimpleGraphMetric]
          intro hw
          have h1 : (ofHypergraphMetric (simpleGraphToHypergraph G) w).1 = z :=
            (SimpleGraph.toGraphMetric G).injective hw
          exact hz (h1 ▸ (ofHypergraphMetric (simpleGraphToHypergraph G) w).2)
        have hzx : z ≠ x := fun h ↦ hz (h ▸ hx)
        have hadj : ¬ G.Adj x z := fun h ↦ hz ⟨x, h.symm⟩
        rw [hpre, measure_empty]
        dsimp only
        rw [ite_eq_right hzx, ite_eq_right hadj, ENNReal.ofReal_zero]
  let S : Finset (SimpleGraph.WithGraphMetric G) :=
    (insert x (G.neighborFinset x)).image (SimpleGraph.toGraphMetric G)
  have hsupp₁ : μ₁ (S : Set (SimpleGraph.WithGraphMetric G))ᶜ = 0 := by
    dsimp only [μ₁]
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.compl (Finset.measurableSet _))]
    have hsub : lazyEEMeasure (simpleGraphToHypergraph G) α x
        (mapToSimpleGraphMetric G ⁻¹' (S : Set (SimpleGraph.WithGraphMetric G))ᶜ) ≤
        lazyEEMeasure (simpleGraphToHypergraph G) α x
          (toHypergraphMetric (simpleGraphToHypergraph G) ''
            (closedBallFinset hLF hFL ⟨x, hx⟩ : Set V(simpleGraphToHypergraph G)))ᶜ := by
      refine measure_mono fun w hw ⟨u, hu, huw⟩ ↦ hw ?_
      rw [← huw]
      change SimpleGraph.toGraphMetric G u.1 ∈ S
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u.1, ?_, rfl⟩)
      rcases (mem_closedBallFinset_iff hLF hFL ⟨x, hx⟩ u).mp hu with hux | hxu
      · rw [hux]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset x u.1).mpr
          ((simpleGraphToHypergraph_hAdj_iff G).mp hxu))
    have hzero : lazyEEMeasure (simpleGraphToHypergraph G) α x
        (toHypergraphMetric (simpleGraphToHypergraph G) ''
          (closedBallFinset hLF hFL ⟨x, hx⟩ : Set V(simpleGraphToHypergraph G)))ᶜ = 0 := by
      obtain ⟨hnn, hsupp, _⟩ := hP x hx hniso
      obtain ⟨B, _, _, hmemB, hmeas⟩ := lazyWalkMeasure_eq_finset_sum hLF hFL hsupp α hx
      have happly : ∀ (s : Finset V(simpleGraphToHypergraph G))
          (μ : V(simpleGraphToHypergraph G) →
            Measure (HypergraphMetric (simpleGraphToHypergraph G)))
          (t : Set (HypergraphMetric (simpleGraphToHypergraph G))),
          (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
        intro s μ t; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [lazyEEMeasure_def, hmeas, happly]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h0 : lazyStepWeight (eeStepProb (simpleGraphToHypergraph G)) α x z.1 = 0
      · simp [h0]
      · have hz_cb : z ∈ closedBallFinset hLF hFL ⟨x, hx⟩ := by
          by_cases hzx : z.1 = x
          · exact (mem_closedBallFinset_iff hLF hFL ⟨x, hx⟩ z).mpr (Or.inl (Subtype.ext hzx))
          · rw [lazyStepWeight_def] at h0; dsimp only at h0; rw [ite_eq_right hzx] at h0
            exact (mem_closedBallFinset_iff hLF hFL ⟨x, hx⟩ z).mpr
              (Or.inr (hsupp z.1 (right_ne_zero_of_mul h0)))
        have hmem_im : toHypergraphMetric (simpleGraphToHypergraph G) z ∈
            toHypergraphMetric (simpleGraphToHypergraph G) ''
              (closedBallFinset hLF hFL ⟨x, hx⟩ : Set V(simpleGraphToHypergraph G)) :=
          ⟨z, hz_cb, rfl⟩
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem_im), mul_zero]
    exact nonpos_iff_eq_zero.mp (hsub.trans_eq hzero)
  have hsupp₂ : μ₂ (S : Set (SimpleGraph.WithGraphMetric G))ᶜ = 0 := by
    dsimp only [μ₂]
    rw [graphLazyMeasure_def, SimpleGraph.neighborUniformMeasure_def]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hxS : SimpleGraph.toGraphMetric G x ∈ S :=
      Finset.mem_image.mpr ⟨x, Finset.mem_insert_self _ _, rfl⟩
    have hdir : Measure.dirac (SimpleGraph.toGraphMetric G x)
        (S : Set (SimpleGraph.WithGraphMetric G))ᶜ = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr hxS))]
    have hsum : (∑ w ∈ G.neighborFinset x, Measure.dirac (SimpleGraph.toGraphMetric G w))
        (S : Set (SimpleGraph.WithGraphMetric G))ᶜ = 0 := by
      have happly : ∀ s : Finset W, ∀ μ : W → Measure (SimpleGraph.WithGraphMetric G),
          ∀ t : Set (SimpleGraph.WithGraphMetric G), (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
        intro s μ t; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [happly]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hwS : SimpleGraph.toGraphMetric G w ∈ S :=
        Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem hw, rfl⟩
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr hwS))]
    rw [hdir, hsum]
    simp
  ext t _
  rw [measure_eq_sum_singletons_of_compl_finset μ₁ S hsupp₁ t,
    measure_eq_sum_singletons_of_compl_finset μ₂ S hsupp₂ t]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
  by_cases hmem : SimpleGraph.toGraphMetric G z ∈ t
  · rw [ite_eq_left hmem, ite_eq_left hmem, hsingleton z]
  · rw [ite_eq_right hmem, ite_eq_right hmem]

/-- `graphLazyOllivierRicci G α x y` equals `ollivierRicci (simpleGraphToHypergraph G) α x y`. -/
theorem graphLazyOllivierRicci_eq_ollivierRicci_simpleGraphToHypergraph
    (G : SimpleGraph W) [G.LocallyFinite] {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {x y : W} (hxy : G.Adj x y) :
    graphLazyOllivierRicci G α x y = ollivierRicci (simpleGraphToHypergraph G) α x y := by
  have hW : TauCeti.wassersteinEDist 1 (graphLazyMeasure G α x) (graphLazyMeasure G α y) =
      wassersteinEDist1 (simpleGraphToHypergraph G)
        (lazyEEMeasure (simpleGraphToHypergraph G) α x)
        (lazyEEMeasure (simpleGraphToHypergraph G) α y) := by
    have hm : MeasurableEmbedding (mapToSimpleGraphMetric G) :=
      { injective := fun a b hab ↦ by
          apply (ofHypergraphMetric (simpleGraphToHypergraph G)).injective
          exact Subtype.ext ((SimpleGraph.toGraphMetric G).injective hab)
        measurable := Measurable.of_discrete
        measurableSet_image' := fun _ _ ↦ MeasurableSet.of_discrete }
    have hiso : Isometry (mapToSimpleGraphMetric G) := fun a b ↦ edist_mapToSimpleGraphMetric G a b
    rw [← map_lazyEEMeasure_simpleGraphToHypergraph G hα ⟨y, hxy⟩,
      ← map_lazyEEMeasure_simpleGraphToHypergraph G hα ⟨x, hxy.symm⟩,
      TauCeti.wassersteinEDist_map_eq hm hiso, wassersteinEDist1_def]
  have hxyH := (simpleGraphToHypergraph_hAdj_iff G).mpr hxy
  rw [graphLazyOllivierRicci_def, ollivierRicci_of_hAdj α hxyH, wassersteinDist1_def, hW,
    SimpleGraph.dist_eq_one_iff_adj.mpr hxy, Nat.cast_one, div_one]

/-- For any locally finite simple graph `G` and adjacent vertices `G.Adj x y`, `graphLazyLinLuYau`
equals `SimpleGraph.linLuYauRicci`. -/
theorem graphLazyLinLuYau_eq_linLuYauRicci (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) :
    graphLazyLinLuYau G x y = G.linLuYauRicci x y := by
  classical
  have hLF := simpleGraphToHypergraph_isLocallyFinite G
  have hFL := simpleGraphToHypergraph_isFiniteLoopless G
  have hP := isNeighborStepKernel_eeStepProb hLF hFL
  have hxyH := (simpleGraphToHypergraph_hAdj_iff G).mpr hxy
  have hlim_eq : graphLazyLinLuYau G x y = linLuYauCurvature (simpleGraphToHypergraph G) x y := by
    have htend : Tendsto (fun α : ℝ ↦ ollivierRicci (simpleGraphToHypergraph G) α x y / (1 - α))
        (nhdsWithin 1 (Set.Iio 1))
        (𝓝 (linLuYauCurvature (simpleGraphToHypergraph G) x y)) := by
      have hev : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
          ollivierRicci (simpleGraphToHypergraph G) α x y / (1 - α) =
            linLuYauCurvature (simpleGraphToHypergraph G) x y := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with α hα
        exact (linLuYauCurvature_eq_div_one_sub hLF hFL hxyH ⟨hα.1.le, hα.2⟩).symm
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hev2 : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
        graphLazyOllivierRicci G α x y / (1 - α) =
          ollivierRicci (simpleGraphToHypergraph G) α x y / (1 - α) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with α hα
      rw [graphLazyOllivierRicci_eq_ollivierRicci_simpleGraphToHypergraph G
        ⟨hα.1.le, hα.2.le⟩ hxy]
    rw [graphLazyLinLuYau_def]
    exact (htend.congr' (hev2.mono fun _ h ↦ h.symm)).limUnder_eq
  rw [hlim_eq, linLuYauCurvature_eq_div_one_sub hLF hFL hxyH (⟨by norm_num, by norm_num⟩ :
    (2 / 3 : ℝ) ∈ Set.Ico (1 / 2) 1),
    ollivierRicci_of_hAdj (2 / 3) hxyH]
  have hmul3 : (1 - wassersteinDist1 (simpleGraphToHypergraph G)
      (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) x)
      (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) y)) / (1 - 2 / 3) =
      3 * (1 - wassersteinDist1 (simpleGraphToHypergraph G)
        (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) x)
        (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) y)) := by ring
  rw [hmul3]
  have hglap : ∀ (f : W → ℝ) (v : W), 0 < G.degree v →
      G.rwDriftLaplacian f v = (G.degree v : ℝ)⁻¹ * (∑ w ∈ G.neighborFinset v, f w) - f v :=
    fun f v hv ↦ by
      rw [SimpleGraph.rwDriftLaplacian_def, Finset.sum_sub_distrib, Finset.sum_const,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hv.ne'), one_mul]
  have hf_sum : ∀ (u : W) (_ : u ∈ V(simpleGraphToHypergraph G)) (f : W → ℝ),
      (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) u w *
        (if hw : w ∈ V(simpleGraphToHypergraph G) then f w else 0)) =
        (G.degree u : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset u, f z := fun u _ f ↦ by
    have hsub : Function.support (fun w ↦ eeStepProb (simpleGraphToHypergraph G) u w *
        (if hw : w ∈ V(simpleGraphToHypergraph G) then f w else 0)) ⊆
        (G.neighborFinset u : Set W) := fun w hw ↦ by
      rw [Function.mem_support] at hw
      have hne := left_ne_zero_of_mul hw
      rw [simpleGraphToHypergraph_eeStepProb_eq] at hne
      by_cases hadj : G.Adj u w
      · exact Finset.mem_coe.mpr ((G.mem_neighborFinset u w).mpr hadj)
      · rw [ite_eq_right hadj] at hne; exact False.elim (hne rfl)
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hadj : G.Adj u z := (G.mem_neighborFinset u z).mp hz
    have hzV : z ∈ V(simpleGraphToHypergraph G) := ⟨u, hadj.symm⟩
    rw [simpleGraphToHypergraph_eeStepProb_eq, ite_eq_left hadj, dite_eq_left hzV]
  have h23 : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : {r : ℝ | ∃ f : W → ℝ, (∀ u v, G.Adj u v → |f u - f v| ≤ 1) ∧ f x - f y = 1 ∧
      r = G.rwDriftLaplacian f y - G.rwDriftLaplacian f x}.Nonempty := by
    let f : W → ℝ := fun w ↦ if w = x then 1 else 0
    refine ⟨G.rwDriftLaplacian f y - G.rwDriftLaplacian f x, f, fun u v _ ↦ by
      dsimp only [f]; split_ifs <;> norm_num, by simp [f, hxy.ne.symm], rfl⟩
  rw [SimpleGraph.linLuYauRicci_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨f, hlip, hf1, rfl⟩
    let g : V(simpleGraphToHypergraph G) → ℝ := fun u ↦ f u.1
    have hglip : IsOneLipschitz (simpleGraphToHypergraph G) g := fun a b hab ↦
      hlip a.1 b.1 ((simpleGraphToHypergraph_hAdj_iff G).mp hab)
    have hle := integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxyH h23 hglip
    rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxyH h23 g,
      ← lazyEEMeasure_def, ← lazyEEMeasure_def] at hle
    dsimp only at hle
    have hsub_x := hf_sum x ⟨y, hxy⟩ f
    have hsub_y := hf_sum y ⟨x, hxy.symm⟩ f
    have hx_g : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
        (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
        (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, f z := hsub_x
    have hy_g : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
        (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
        (G.degree y : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, f z := hsub_y
    have hgxy : g ⟨x, ⟨y, hxy⟩⟩ - g ⟨y, ⟨x, hxy.symm⟩⟩ = 1 := hf1
    rw [hx_g, hy_g, hgxy] at hle
    rw [hglap f x (G.degree_pos_of_adj hxy), hglap f y (G.degree_pos_of_adj hxy.symm)]
    linarith
  · obtain ⟨g, hg⟩ := exists_isOptimalPotential hLF hFL hxyH h23
    have hg1 : g ⟨x, ⟨y, hxy⟩⟩ - g ⟨y, ⟨x, hxy.symm⟩⟩ = 1 :=
      optimalPotential_sub_eq_one_of_half_lt hLF hFL hP hxyH (α := 2 / 3)
        (by norm_num) (by norm_num) (by simpa [lazyEEMeasure_def] using hg)
    let f : W → ℝ := fun w ↦ if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0
    have hlip : ∀ u v, G.Adj u v → |f u - f v| ≤ 1 := fun u v huv ↦ by
      have hu : u ∈ V(simpleGraphToHypergraph G) := ⟨v, huv⟩
      have hv : v ∈ V(simpleGraphToHypergraph G) := ⟨u, huv.symm⟩
      dsimp only [f]
      rw [dite_eq_left hu, dite_eq_left hv]
      exact (isOneLipschitz_def _ g).mp ((isOptimalPotential_def _ _ _ _).mp hg).1
        ⟨u, hu⟩ ⟨v, hv⟩ ((simpleGraphToHypergraph_hAdj_iff G).mpr huv)
    have hf1 : f x - f y = 1 := by
      dsimp only [f]
      rw [dite_eq_left ⟨y, hxy⟩, dite_eq_left ⟨x, hxy.symm⟩]
      exact hg1
    have hbdd : BddBelow {r : ℝ | ∃ f : W → ℝ, (∀ u v, G.Adj u v → |f u - f v| ≤ 1) ∧
        f x - f y = 1 ∧ r = G.rwDriftLaplacian f y - G.rwDriftLaplacian f x} := by
      refine ⟨-2, ?_⟩
      rintro r ⟨f', hlip', hf1', rfl⟩
      have h1 : |G.rwDriftLaplacian f' y| ≤ 1 := by
        rw [hglap f' y (G.degree_pos_of_adj hxy.symm)]
        have hpos : (0 : ℝ) < G.degree y := Nat.cast_pos.2 (G.degree_pos_of_adj hxy.symm)
        have hsum : ∑ z ∈ G.neighborFinset y, (f' z - f' y) =
            (∑ z ∈ G.neighborFinset y, f' z) - (G.degree y : ℝ) * f' y := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
            nsmul_eq_mul]
        have havg : (G.degree y : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, f' z - f' y =
            (G.degree y : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, (f' z - f' y) := by
          rw [hsum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        rw [havg, abs_mul, abs_inv, abs_of_pos hpos]
        calc (G.degree y : ℝ)⁻¹ * |∑ z ∈ G.neighborFinset y, (f' z - f' y)|
            ≤ (G.degree y : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, |f' z - f' y| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (G.degree y : ℝ)⁻¹ * ∑ _z ∈ G.neighborFinset y, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦
                hlip' z y ((G.mem_neighborFinset y z).mp hz).symm) (by positivity)
          _ = 1 := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ hpos.ne']
      have h2 : |G.rwDriftLaplacian f' x| ≤ 1 := by
        rw [hglap f' x (G.degree_pos_of_adj hxy)]
        have hpos : (0 : ℝ) < G.degree x := Nat.cast_pos.2 (G.degree_pos_of_adj hxy)
        have hsum : ∑ z ∈ G.neighborFinset x, (f' z - f' x) =
            (∑ z ∈ G.neighborFinset x, f' z) - (G.degree x : ℝ) * f' x := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
            nsmul_eq_mul]
        have havg : (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, f' z - f' x =
            (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, (f' z - f' x) := by
          rw [hsum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        rw [havg, abs_mul, abs_inv, abs_of_pos hpos]
        calc (G.degree x : ℝ)⁻¹ * |∑ z ∈ G.neighborFinset x, (f' z - f' x)|
            ≤ (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, |f' z - f' x| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (G.degree x : ℝ)⁻¹ * ∑ _z ∈ G.neighborFinset x, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz ↦
                hlip' z x ((G.mem_neighborFinset x z).mp hz).symm) (by positivity)
          _ = 1 := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ hpos.ne']
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    have hcs := csInf_le hbdd ⟨f, hlip, hf1, rfl⟩
    have hW_val := ((isOptimalPotential_def _ _ _ _).mp hg).2
    rw [lazyEEMeasure_def, lazyEEMeasure_def,
      integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxyH h23 g,
      ← lazyEEMeasure_def, ← lazyEEMeasure_def] at hW_val
    have hf_sub_x : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
        (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
        (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, f z := by
      refine Eq.trans ?_ (hf_sum x ⟨y, hxy⟩ f)
      congr 1; ext w
      dsimp only [f]
      by_cases hw : w ∈ V(simpleGraphToHypergraph G)
      · rw [dite_eq_left hw, dite_eq_left hw]
      · rw [dite_eq_right hw, dite_eq_right hw]
    have hf_sub_y : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
        (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
        (G.degree y : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, f z := by
      refine Eq.trans ?_ (hf_sum y ⟨x, hxy.symm⟩ f)
      congr 1; ext w
      dsimp only [f]
      by_cases hw : w ∈ V(simpleGraphToHypergraph G)
      · rw [dite_eq_left hw, dite_eq_left hw]
      · rw [dite_eq_right hw, dite_eq_right hw]
    dsimp only at hW_val
    change (2 / 3 : ℝ) * (g ⟨x, ⟨y, hxy⟩⟩ - g ⟨y, ⟨x, hxy.symm⟩⟩) + (1 - 2 / 3) *
        ((∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
          (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) -
         (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
          (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0))) =
      wassersteinDist1 (simpleGraphToHypergraph G)
        (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) x)
        (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) y) at hW_val
    rw [hf_sub_x, hf_sub_y, hg1] at hW_val
    rw [hglap f x (G.degree_pos_of_adj hxy), hglap f y (G.degree_pos_of_adj hxy.symm)] at hcs
    have hdiv_eq : 3 * (1 - wassersteinDist1 (simpleGraphToHypergraph G)
        (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) x)
        (lazyEEMeasure (simpleGraphToHypergraph G) (2 / 3) y)) =
        ((G.degree y : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, f z - f y) -
          ((G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, f z - f x) := by
      rw [← hW_val]; linarith [hf1]
    linarith

/-- For a locally finite simple graph `G` and adjacent vertices `G.Adj x y`,
`α ↦ graphLazyOllivierRicci G α x y` is concave and piecewise affine on `[0, 1]` with at most `3`
affine pieces (Bourne et al., 2018). -/
theorem graphLazyOllivierRicci_isPiecewiseAffineOnIcc_three (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun α ↦ graphLazyOllivierRicci G α x y) ∧
    IsPiecewiseAffineOnIcc 3 0 1 (fun α ↦ graphLazyOllivierRicci G α x y) := by
  have hLF := simpleGraphToHypergraph_isLocallyFinite G
  have hFL := simpleGraphToHypergraph_isFiniteLoopless G
  have hxyH := (simpleGraphToHypergraph_hAdj_iff G).mpr hxy
  obtain ⟨hconc, hpa⟩ := isPiecewiseAffineOnIcc_three_ollivierRicci hLF hFL hxyH
  have heq : Set.EqOn (fun α ↦ ollivierRicci (simpleGraphToHypergraph G) α x y)
      (fun α ↦ graphLazyOllivierRicci G α x y) (Set.Icc 0 1) := fun α hα ↦
    (graphLazyOllivierRicci_eq_ollivierRicci_simpleGraphToHypergraph G hα hxy).symm
  refine ⟨hconc.congr heq, ?_⟩
  obtain ⟨t, ht0, ht3, hmono, haff⟩ := hpa
  refine ⟨t, ht0, ht3, hmono, fun i ↦ ?_⟩
  obtain ⟨m, c, hmc⟩ := haff i
  refine ⟨m, c, fun α hα ↦ ?_⟩
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : (t 0 : ℝ) ≤ t i.castSucc := hmono (Fin.zero_le _)
    have h3 : t i.succ ≤ t (Fin.last 3) := hmono (Fin.le_last _)
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  dsimp only
  rw [graphLazyOllivierRicci_eq_ollivierRicci_simpleGraphToHypergraph G hα01 hxy]
  exact hmc α hα

end GraphBourneEtAl

end Papers.arxiv_2608_06029
