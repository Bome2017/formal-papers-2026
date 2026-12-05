module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29918.Model
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Normal-Cone and Polyhedral Geometry for Model Extraction

Polyhedral and normal-cone foundations specialized to irredundant compact full-dimensional
polytopes `IsIrredundantCompactPolytope P`:

- **Vertex normal cones (`normalConeVertex`)**: full dimensionality, equivalence between topological
  interior and unique optimality (`mem_interior_normalConeVertex_iff`), closure of the interior,
  pointedness (`normalConeVertex_inter_neg_eq_singleton_zero`), and disjointness of interiors for
  distinct vertices.
- **Polycone and facet-ray representations**: polyhedral cone formula
  `normalConeVertex P.carrier w = polycone {r_i : i ∈ I_w}` (`normalConeVertex_eq_polycone`),
  facet-incident normal-cone intersection $\bigcap_{w \in \mathcal{C}_i} \mathrm{cone}(w) =
  \mathbb{R}_+ r_i$ (`iInter_normalConeVertex_facetVertices`), spanning of active inward normals
  at every vertex (`span_inwardNormal_activeFacets_eq_top`), and nonvanishing initialization sums.
- **Polytope constants & neighbor boundary decomposition**: positivity of minimum vertex separation
  $\ell_e$ (`minVertexDist`), polytope vertex diameter $L_e$ (`maxVertexDiam`), and boundary
  separation margin $\eta_S$ (`etaS`), together with neighbor covering of cone boundaries
  (`frontier_normalConeVertex_subset_biUnion_neighborVertices`) and pointed-cone boundary angle
  bounds (`exists_frontier_normalConeVertex_angle_lt_pi_div_two`).

## Main declarations

- `mem_interior_normalConeVertex_iff`, `wStar_eq_of_mem_interior_normalConeVertex`,
  `closure_interior_normalConeVertex`, `normalConeVertex_inter_neg_eq_singleton_zero`
- `facet_eq_optSet_inwardNormal`, `iInter_normalConeVertex_facetVertices`,
  `normalConeVertex_eq_polycone`, `span_inwardNormal_activeFacets_eq_top`
- `minVertexDist`, `maxVertexDiam`, `etaS`, `neighborVertices_nonempty`,
  `frontier_normalConeVertex_subset_biUnion_neighborVertices`

## Source correspondence

- `sec/app-proof.tex` (L41–L46, L136–L153).
- `sec/app.tex` (L181–L209, L123).

## Formalization notes

None.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2610_29918

section InteriorAndSalience

variable {n m : ℕ} {P : LinearPolytope n m}

private lemma vectorSpan_eq_top_of_interior_nonempty_local
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : (interior K).Nonempty) :
    vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]
  intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ K := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hsub

theorem vectorSpan_carrier_eq_top (hP : IsIrredundantCompactPolytope P) :
    vectorSpan ℝ P.carrier = ⊤ :=
  vectorSpan_eq_top_of_interior_nonempty_local hP.interior_nonempty

theorem affineSpan_carrier_eq_top (hP : IsIrredundantCompactPolytope P) :
    affineSpan ℝ P.carrier = ⊤ := by
  obtain ⟨p, hp⟩ := hP.interior_nonempty
  refine (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨p, subset_affineSpan ℝ P.carrier (interior_subset hp)⟩).mp ?_
  rw [direction_affineSpan]
  exact vectorSpan_carrier_eq_top hP

theorem finrank_vectorSpan_carrier (hP : IsIrredundantCompactPolytope P) :
    Module.finrank ℝ (vectorSpan ℝ P.carrier) = n := by
  rw [vectorSpan_carrier_eq_top hP, finrank_top, finrank_euclideanSpace_fin]

theorem two_le_card_vertices (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n) :
    2 ≤ hP.vertices.card := by
  by_contra hlt
  have hle : hP.vertices.card ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
  have hsub : (hP.vertices : Set (EuclideanSpace ℝ (Fin n))).Subsingleton :=
    Finset.card_le_one.mp hle
  have hconv_sub : P.carrier.Subsingleton := by
    rw [hP.carrier_eq_convexHull_vertices]
    rcases hsub.eq_empty_or_singleton with hempty | ⟨v, hv⟩
    · simp [hempty]
    · simp [hv]
  have hdim0 : Module.finrank ℝ (vectorSpan ℝ P.carrier) = 0 :=
    (Convex.affineDim_eq_zero_iff_subsingleton).mpr hconv_sub
  rw [finrank_vectorSpan_carrier hP] at hdim0
  omega

theorem exists_ne_vertex (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∃ v ∈ hP.vertices, v ≠ w := by
  have hcard : 1 < hP.vertices.card := lt_of_lt_of_le (by norm_num) (two_le_card_vertices hP hn)
  obtain ⟨v, hv, hne⟩ := Finset.exists_mem_ne hcard w
  exact ⟨v, hv, hne⟩

theorem isFace_singleton_vertex (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    Convex.IsFace P.carrier {w} := by
  rw [hP.isPolytope.isFace_iff_isExtreme (convex_singleton w), isExtreme_singleton]
  exact hP.mem_vertices_iff.mp hw

theorem vectorSpan_normalCone_singleton_eq_top (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    vectorSpan ℝ (Convex.normalCone P.carrier {w}) = ⊤ := by
  rw [hP.isPolytope.vectorSpan_normalCone_eq_orthogonal_vectorSpan
    (isFace_singleton_vertex hP hw) (singleton_nonempty w), vectorSpan_singleton,
    Submodule.bot_orthogonal_eq_top]

theorem affineSpan_normalCone_singleton_eq_top (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    affineSpan ℝ (Convex.normalCone P.carrier {w}) = ⊤ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Convex.normalCone P.carrier {w} :=
    Convex.zero_mem_normalCone (singleton_subset_iff.mpr (hP.vertices_subset_carrier hw))
  refine (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨0, subset_affineSpan ℝ _ h0⟩).mp ?_
  rw [direction_affineSpan]
  exact vectorSpan_normalCone_singleton_eq_top hP hw

private lemma vectorSpan_neg_eq (S : Set (EuclideanSpace ℝ (Fin n))) :
    vectorSpan ℝ (-S) = vectorSpan ℝ S := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hmem : -b -ᵥ -a ∈ vectorSpan ℝ S :=
      vsub_mem_vectorSpan ℝ (Set.mem_neg.mp hb) (Set.mem_neg.mp ha)
    simpa [vsub_eq_sub, sub_eq_add_neg, add_comm] using hmem
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : -a ∈ -S := by simpa using ha
    have hb' : -b ∈ -S := by simpa using hb
    have hmem : -b -ᵥ -a ∈ vectorSpan ℝ (-S) := vsub_mem_vectorSpan ℝ hb' ha'
    simpa [vsub_eq_sub, sub_eq_add_neg, add_comm] using hmem

theorem vectorSpan_normalConeVertex_eq_top (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    vectorSpan ℝ (normalConeVertex P.carrier w) = ⊤ := by
  rw [normalConeVertex_def, vectorSpan_neg_eq]
  exact vectorSpan_normalCone_singleton_eq_top hP hw

theorem finrank_vectorSpan_normalConeVertex (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    Module.finrank ℝ (vectorSpan ℝ (normalConeVertex P.carrier w)) = n := by
  rw [vectorSpan_normalConeVertex_eq_top hP hw, finrank_top, finrank_euclideanSpace_fin]

theorem affineSpan_normalConeVertex_eq_top (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    affineSpan ℝ (normalConeVertex P.carrier w) = ⊤ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ normalConeVertex P.carrier w := by
    rw [mem_normalConeVertex_iff, optSet_zero]
    exact hP.vertices_subset_carrier hw
  refine (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨0, subset_affineSpan ℝ _ h0⟩).mp ?_
  rw [direction_affineSpan]
  exact vectorSpan_normalConeVertex_eq_top hP hw

theorem intrinsicInterior_normalConeVertex_eq_interior (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    intrinsicInterior ℝ (normalConeVertex P.carrier w) =
      interior (normalConeVertex P.carrier w) := by
  ext c
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
  rw [affineSpan_normalConeVertex_eq_top hP hw]
  simp only [AffineSubspace.mem_top, forall_true_left, true_and]
  exact ⟨fun h ↦ h, fun h ↦ h⟩

private lemma mem_interior_neg_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} :
    c ∈ interior (-S) ↔ -c ∈ interior S := by
  constructor
  · intro hc
    obtain ⟨U, hU_sub, hU_open, hcU⟩ := mem_interior.mp hc
    refine mem_interior.mpr ⟨-U, ?_, hU_open.preimage continuous_neg,
      Set.mem_neg.mpr (by simpa using hcU)⟩
    intro x hx
    simpa using hU_sub (Set.mem_neg.mp hx)
  · intro hc
    obtain ⟨V, hV_sub, hV_open, hcV⟩ := mem_interior.mp hc
    refine mem_interior.mpr ⟨-V, ?_, hV_open.preimage continuous_neg, Set.mem_neg.mpr hcV⟩
    intro x hx
    exact Set.mem_neg.mpr (hV_sub (Set.mem_neg.mp hx))

/-- Interior membership in a vertex normal cone characterizes unique optimality
(`sec/app-proof.tex:45`). -/
theorem mem_interior_normalConeVertex_iff (hP : IsIrredundantCompactPolytope P)
    {w c : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    c ∈ interior (normalConeVertex P.carrier w) ↔ optSet P.carrier c = {w} := by
  have hneg : c ∈ interior (normalConeVertex P.carrier w) ↔
      -c ∈ intrinsicInterior ℝ (Convex.normalCone P.carrier {w}) := by
    rw [normalConeVertex_def, mem_interior_neg_iff,
      TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds,
      affineSpan_normalCone_singleton_eq_top hP hw]
    simp only [AffineSubspace.mem_top, forall_true_left, true_and]
    exact ⟨fun h ↦ h, fun h ↦ h⟩
  rw [hneg, hP.isPolytope.mem_intrinsicInterior_normalCone_iff
    (isFace_singleton_vertex hP hw) (singleton_nonempty w), optSet_def, eq_comm]

/-- A vertex selector returns `w` whenever the cost lies in
`interior (normalConeVertex P.carrier w)`. -/
theorem wStar_eq_of_mem_interior_normalConeVertex (hP : IsIrredundantCompactPolytope P)
    {w c : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices)
    (hc : c ∈ interior (normalConeVertex P.carrier w))
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) :
    wStar c = w := by
  have hopt : wStar c ∈ optSet P.carrier c := ((isOptimalVertexSelector_iff.mp hwStar) c).1
  rw [(mem_interior_normalConeVertex_iff hP hw).mp hc] at hopt
  exact mem_singleton_iff.mp hopt

/-- Each vertex normal cone equals the closure of its topological interior
(`sec/app-proof.tex:50`). -/
theorem closure_interior_normalConeVertex (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    closure (interior (normalConeVertex P.carrier w)) = normalConeVertex P.carrier w := by
  rw [← intrinsicInterior_normalConeVertex_eq_interior hP hw]
  exact Convex.closure_intrinsicInterior_eq_of_isClosed
    (normalConeVertex_convex P.carrier w) (normalConeVertex_isClosed P.carrier w)

theorem interior_normalConeVertex_nonempty (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    (interior (normalConeVertex P.carrier w)).Nonempty := by
  rw [← intrinsicInterior_normalConeVertex_eq_interior hP hw]
  have hne : (normalConeVertex P.carrier w).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_normalConeVertex_iff, optSet_zero]
    exact hP.vertices_subset_carrier hw
  exact hne.intrinsicInterior (normalConeVertex_convex P.carrier w)

theorem disjoint_interior_normalConeVertex (hP : IsIrredundantCompactPolytope P)
    {v w : EuclideanSpace ℝ (Fin n)} (hv : v ∈ hP.vertices) (hw : w ∈ hP.vertices)
    (hvw : v ≠ w) :
    Disjoint (interior (normalConeVertex P.carrier v))
      (interior (normalConeVertex P.carrier w)) := by
  rw [Set.disjoint_left]
  intro c hcv hcw
  have h1 := (mem_interior_normalConeVertex_iff hP hv).mp hcv
  have h2 := (mem_interior_normalConeVertex_iff hP hw).mp hcw
  have hv_mem : v ∈ ({w} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← h2, h1]
    exact mem_singleton v
  exact hvw (mem_singleton_iff.mp hv_mem)

/-- Pointedness of vertex normal cones: $\mathrm{cone}(w) \cap (-\mathrm{cone}(w)) = \{0\}$. -/
theorem normalConeVertex_inter_neg_eq_singleton_zero (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    normalConeVertex P.carrier w ∩ -normalConeVertex P.carrier w = {0} := by
  have hsal := Convex.normalCone_inter_neg_eq_singleton_zero hP.interior_nonempty
    (singleton_subset_iff.mpr (hP.vertices_subset_carrier hw)) (singleton_nonempty w)
  ext x
  simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff, normalConeVertex_def] at hsal ⊢
  have hx := Set.ext_iff.mp hsal (-x)
  simpa [neg_eq_zero, and_comm] using hx

theorem add_smul_mem_interior_normalConeVertex_of_mem_interior
    (hP : IsIrredundantCompactPolytope P) {w c b : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ hP.vertices) (hc : c ∈ interior (normalConeVertex P.carrier w))
    (hb : b ∈ normalConeVertex P.carrier w) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    α • c + β • b ∈ interior (normalConeVertex P.carrier w) := by
  rw [mem_interior_normalConeVertex_iff hP hw] at hc ⊢
  rw [mem_normalConeVertex_iff, mem_optSet_iff] at hb
  have hc_mem : w ∈ optSet P.carrier c := by rw [hc]; exact mem_singleton w
  rw [mem_optSet_iff] at hc_mem
  ext y
  rw [mem_optSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hyP, hmin⟩ ↦ ?_, ?_⟩
  · by_contra hyw
    have hlt_c : ⟪c, w⟫_ℝ < ⟪c, y⟫_ℝ := by
      refine lt_of_le_of_ne (hc_mem.2 y hyP) fun heq ↦ hyw ?_
      have hyopt : y ∈ optSet P.carrier c := by
        rw [mem_optSet_iff]
        refine ⟨hyP, fun z hzP ↦ heq ▸ hc_mem.2 z hzP⟩
      rw [hc, mem_singleton_iff] at hyopt
      exact hyopt
    have hle_b : ⟪b, w⟫_ℝ ≤ ⟪b, y⟫_ℝ := hb.2 y hyP
    have hlt_sum : ⟪α • c + β • b, w⟫_ℝ < ⟪α • c + β • b, y⟫_ℝ := by
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      nlinarith
    have hle_sum := hmin w (hP.vertices_subset_carrier hw)
    linarith
  · rintro rfl
    refine ⟨hP.vertices_subset_carrier hw, fun z hzP ↦ ?_⟩
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    exact add_le_add (mul_le_mul_of_nonneg_left (hc_mem.2 z hzP) hα.le)
      (mul_le_mul_of_nonneg_left (hb.2 z hzP) hβ)

end InteriorAndSalience

section FacetsAndPolycone

variable {n m : ℕ} {P : LinearPolytope n m}

theorem unitOutwardNormal_mem_normalCone_facet (hP : IsIrredundantCompactPolytope P) (i : Fin m) :
    ((‖P.rowVec i‖)⁻¹ • P.rowVec i) ∈ Convex.normalCone P.carrier (P.facet i) := by
  rw [Convex.mem_normalCone_iff_forall (P.facet_subset_carrier i)]
  intro x hx y hy
  rw [LinearPolytope.mem_facet_iff] at hx
  rw [LinearPolytope.mem_carrier_iff] at hy
  have hnorm_pos : 0 < ‖P.rowVec i‖ := norm_pos_iff.mpr (hP.row_ne_zero i)
  have hx' : ⟪x, P.rowVec i⟫_ℝ = P.b i := by rw [real_inner_comm]; exact hx.2
  have hy' : ⟪y, P.rowVec i⟫_ℝ ≤ P.b i := by rw [real_inner_comm]; exact hy i
  rw [real_inner_smul_right, real_inner_smul_right, hx']
  exact mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hnorm_pos.le)

theorem norm_unitOutwardNormal (hP : IsIrredundantCompactPolytope P) (i : Fin m) :
    ‖(‖P.rowVec i‖)⁻¹ • P.rowVec i‖ = 1 := by
  have hnorm_pos : 0 < ‖P.rowVec i‖ := norm_pos_iff.mpr (hP.row_ne_zero i)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']

/-- Facet `i` coincides with the optimal face $W^\star(r_i)$ at its inward normal. -/
theorem facet_eq_optSet_inwardNormal (hP : IsIrredundantCompactPolytope P) (i : Fin m) :
    P.facet i = optSet P.carrier (P.inwardNormal i) := by
  have hfac := hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet hP.interior_nonempty
    (hP.isFacet_facet i) (norm_unitOutwardNormal hP i) (unitOutwardNormal_mem_normalCone_facet hP i)
  rw [optSet_def, P.inwardNormal_def, neg_smul, neg_neg]
  exact hfac.1

theorem facetVertices_nonempty (hP : IsIrredundantCompactPolytope P) (i : Fin m) :
    (facetVertices hP i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hface := (hP.isFacet_facet i).isFace
  have hconv := hface.eq_convexHull_extremePoints hP.isPolytope
  have hinter : P.carrier.extremePoints ℝ ∩ P.facet i = (facetVertices hP i : Set _) := by
    ext w
    simp only [mem_inter_iff, Finset.mem_coe, mem_facetVertices_iff, hP.mem_vertices_iff,
      LinearPolytope.mem_facet_iff, mem_activeFacets_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, extremePoints_subset h1, h2⟩⟩
  rw [hinter, h, Finset.coe_empty, convexHull_empty] at hconv
  exact absurd hconv (Set.Nonempty.ne_empty (hP.isFacet_facet i).nonempty)

theorem normalCone_facet_eq_ray (hP : IsIrredundantCompactPolytope P) (i : Fin m) :
    -Convex.normalCone P.carrier (P.facet i) =
      {v : EuclideanSpace ℝ (Fin n) | ∃ r : ℝ, 0 ≤ r ∧ v = r • P.inwardNormal i} := by
  have hfac := hP.isPolytope.normalCone_eq_ray_and_supportFaceSet_of_isFacet hP.interior_nonempty
    (hP.isFacet_facet i) (norm_unitOutwardNormal hP i) (unitOutwardNormal_mem_normalCone_facet hP i)
  ext v
  simp only [Set.mem_neg, hfac.2, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hneg⟩
    refine ⟨r, hr, ?_⟩
    rw [P.inwardNormal_def, neg_smul, smul_neg, ← hneg, neg_neg]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [P.inwardNormal_def, neg_smul, smul_neg, neg_neg]

/-- Intersection of vertex normal cones along facet `i` equals the ray $\mathbb{R}_+ r_i$. -/
theorem iInter_normalConeVertex_facetVertices (hP : IsIrredundantCompactPolytope P) (i : Fin m) :
    (⋂ w ∈ facetVertices hP i, normalConeVertex P.carrier w) =
      {c : EuclideanSpace ℝ (Fin n) | ∃ α : ℝ, 0 ≤ α ∧ c = α • P.inwardNormal i} := by
  have hconv := (hP.isFacet_facet i).isFace.eq_convexHull_extremePoints hP.isPolytope
  have hinter : P.carrier.extremePoints ℝ ∩ P.facet i =
      (facetVertices hP i : Set (EuclideanSpace ℝ (Fin n))) := by
    ext w
    simp only [mem_inter_iff, Finset.mem_coe, mem_facetVertices_iff, hP.mem_vertices_iff,
      LinearPolytope.mem_facet_iff, mem_activeFacets_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, extremePoints_subset h1, h2⟩⟩
  rw [← normalCone_facet_eq_ray hP i]
  ext c
  simp only [mem_iInter, mem_normalConeVertex_iff, Set.mem_neg, Convex.mem_normalCone_iff,
    optSet_def]
  constructor
  · intro hc
    rw [hconv, hinter]
    exact convexHull_min (fun w hw ↦ hc w (Finset.mem_coe.mp hw))
      (Convex.convex_supportFaceSet P.convex_carrier (-c))
  · intro hsub w hw
    apply hsub
    rw [hconv, hinter]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)

theorem inwardNormal_mem_normalConeVertex {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ P.carrier)
    {i : Fin m} (hi : i ∈ activeFacets P w) :
    P.inwardNormal i ∈ normalConeVertex P.carrier w := by
  rw [mem_normalConeVertex_iff, mem_optSet_iff]
  rw [mem_activeFacets_iff] at hi
  refine ⟨hw, fun y hy ↦ ?_⟩
  rw [P.mem_carrier_iff] at hy
  rw [P.inner_inwardNormal_eq, P.inner_inwardNormal_eq, hi]
  exact mul_le_mul_of_nonpos_left (hy i) (neg_nonpos.mpr (inv_nonneg.mpr (norm_nonneg _)))

/-- Polyhedral cone representation of $\mathrm{cone}(w)$ via active inward facet normals. -/
theorem normalConeVertex_eq_polycone (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ P.carrier) {c : EuclideanSpace ℝ (Fin n)} :
    c ∈ normalConeVertex P.carrier w ↔
      ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ activeFacets P w, μ i = 0) ∧
        c = ∑ i : Fin m, μ i • P.inwardNormal i := by
  constructor
  · intro hc
    rw [mem_normalConeVertex_iff, mem_optSet_iff] at hc
    let I := activeFacets P w
    let A_I : Matrix I (Fin n) ℝ := fun i j ↦ -P.rowVec i.1 j
    have hfeas : ∃ d : Fin n → ℝ,
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible A_I 0 d := by
      refine ⟨0, fun i ↦ ?_⟩
      simp
    have hbound : ∀ d : Fin n → ℝ,
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible A_I 0 d →
        (0 : ℝ) ≤ c.ofLp ⬝ᵥ d := by
      intro d hd
      let dE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
      have hdI : ∀ i ∈ I, ⟪P.rowVec i, dE⟫_ℝ ≤ 0 := fun i hi ↦ by
        have hdi := hd ⟨i, hi⟩
        have hmul : (A_I *ᵥ d) ⟨i, hi⟩ = -⟪P.rowVec i, dE⟫_ℝ := by
          simp [A_I, Matrix.mulVec, dotProduct, dE, PiLp.inner_apply, mul_comm]
        rw [hmul, Pi.zero_apply] at hdi
        linarith
      let J := Finset.univ.filter (fun j : Fin m ↦ j ∉ I)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j ∈ J, ⟪P.rowVec j, w + t • dE⟫_ℝ < P.b j := by
        have hall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J, ⟪P.rowVec j, w + t • dE⟫_ℝ < P.b j := by
          refine (Filter.eventually_all_finset J).mpr fun j hj ↦ ?_
          have hj_not : j ∉ I := (Finset.mem_filter.mp hj).2
          have hj_lt : ⟪P.rowVec j, w⟫_ℝ < P.b j := by
            rw [P.mem_carrier_iff] at hw
            refine lt_of_le_of_ne (hw j) fun heq ↦ hj_not ?_
            exact mem_activeFacets_iff.mpr heq
          have hcont : Continuous fun t : ℝ ↦ ⟪P.rowVec j, w + t • dE⟫_ℝ :=
            continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
          exact (hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const
            (by simpa using hj_lt)
        exact hall.filter_mono (nhdsWithin_le_nhds)
      obtain ⟨t, ht_pos, ht_lt⟩ :=
        (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hev).exists
      have hw_t : w + t • dE ∈ P.carrier := by
        rw [P.mem_carrier_iff]
        intro j
        by_cases hj : j ∈ I
        · have hj_eq : ⟪P.rowVec j, w⟫_ℝ = P.b j := mem_activeFacets_iff.mp hj
          rw [inner_add_right, real_inner_smul_right, hj_eq]
          nlinarith [ht_pos.le, hdI j hj]
        · exact (ht_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).le
      have hopt := hc.2 (w + t • dE) hw_t
      rw [inner_add_right, real_inner_smul_right] at hopt
      have hnonneg : 0 ≤ t * ⟪c, dE⟫_ℝ := by linarith
      have hd_nonneg : 0 ≤ ⟪c, dE⟫_ℝ :=
        nonneg_of_mul_nonneg_right hnonneg (mem_Ioi.mp ht_pos)
      simpa [dE, PiLp.inner_apply, dotProduct, mul_comm] using hd_nonneg
    obtain ⟨y, hy, -⟩ :=
      (LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible hfeas).mp
        hbound
    refine ⟨fun i ↦ if hi : i ∈ I then y ⟨i, hi⟩ * ‖P.rowVec i‖ else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceDIte]
        exact mul_nonneg (hy.nonneg ⟨i, hi⟩) (norm_nonneg _)
      · simp only [hi, ↓reduceDIte, le_rfl]
    · intro i hi
      change i ∉ I at hi
      simp only [hi, ↓reduceDIte]
    · ext k
      have hy_eq := congrFun hy.transpose_mulVec_eq k
      have hsum_apply : ∀ (s : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin n)),
          (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ha, ih]
      rw [hsum_apply, ← hy_eq]
      have hcoe : (A_Iᵀ *ᵥ y) k =
          ∑ i : I, (y i * ‖P.rowVec i.1‖) * P.inwardNormal i.1 k := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnorm : ‖P.rowVec i.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hP.row_ne_zero i.1)
        change (-P.rowVec i.1 k) * y i = _
        rw [P.inwardNormal_def]
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp
      rw [hcoe]
      have hsub : ∑ i ∈ I, (if hi : i ∈ I then y ⟨i, hi⟩ * ‖P.rowVec i‖ else 0) *
            P.inwardNormal i k =
          ∑ i : Fin m, ((if hi : i ∈ I then y ⟨i, hi⟩ * ‖P.rowVec i‖ else 0) •
            P.inwardNormal i) k := by
        calc
          ∑ i ∈ I, (if hi : i ∈ I then y ⟨i, hi⟩ * ‖P.rowVec i‖ else 0) *
              P.inwardNormal i k =
            ∑ i ∈ I, ((if hi : i ∈ I then y ⟨i, hi⟩ * ‖P.rowVec i‖ else 0) •
              P.inwardNormal i) k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [PiLp.smul_apply, smul_eq_mul]
          _ = ∑ i : Fin m, ((if hi : i ∈ I then y ⟨i, hi⟩ * ‖P.rowVec i‖ else 0) •
              P.inwardNormal i) k := by
            refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
            simp only [hi, ↓reduceDIte, zero_smul, PiLp.zero_apply]
      rw [← hsub, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [i.2, ↓reduceDIte]
  · rintro ⟨μ, hμ_nn, hμ_supp, rfl⟩
    rw [mem_normalConeVertex_iff, mem_optSet_iff]
    refine ⟨hw, fun y hy ↦ ?_⟩
    simp only [sum_inner, real_inner_smul_left]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ activeFacets P w
    · have hri := inwardNormal_mem_normalConeVertex hw hi
      rw [mem_normalConeVertex_iff, mem_optSet_iff] at hri
      exact mul_le_mul_of_nonneg_left (hri.2 y hy) (hμ_nn i)
    · simp [hμ_supp i hi]

/-- Active inward facet normals at any vertex `w` span $\mathbb{R}^n$ (`sec/app.tex:200`). -/
theorem span_inwardNormal_activeFacets_eq_top (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    Submodule.span ℝ (P.inwardNormal '' (activeFacets P w : Set (Fin m))) = ⊤ := by
  have hsub : normalConeVertex P.carrier w ⊆
      (Submodule.span ℝ (P.inwardNormal '' (activeFacets P w : Set (Fin m))) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    intro c hc
    obtain ⟨μ, _, hμ_supp, rfl⟩ :=
      (normalConeVertex_eq_polycone hP (hP.vertices_subset_carrier hw)).mp hc
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ activeFacets P w
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
    · simp [hμ_supp i hi]
  have hvspan : vectorSpan ℝ (normalConeVertex P.carrier w) ≤
      Submodule.span ℝ (P.inwardNormal '' (activeFacets P w : Set (Fin m))) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (hsub ha) (hsub hb)
  rw [vectorSpan_normalConeVertex_eq_top hP hw] at hvspan
  exact top_le_iff.mp hvspan

theorem activeFacets_nonempty (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    (activeFacets P w).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hspan := span_inwardNormal_activeFacets_eq_top hP hw
  rw [h, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hspan
  have hdim : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) =
      Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
    congrArg (fun M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ M) hspan
  simp only [finrank_bot, finrank_top, finrank_euclideanSpace_fin] at hdim
  omega

theorem sum_pos_inwardNormal_mem_interior (hP : IsIrredundantCompactPolytope P)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) {μ : Fin m → ℝ}
    (hpos : ∀ i ∈ activeFacets P w, 0 < μ i) (hsupp : ∀ i ∉ activeFacets P w, μ i = 0) :
    ∑ i : Fin m, μ i • P.inwardNormal i ∈ interior (normalConeVertex P.carrier w) := by
  rw [mem_interior_normalConeVertex_iff hP hw]
  set c := ∑ i : Fin m, μ i • P.inwardNormal i
  have hc_cone : c ∈ normalConeVertex P.carrier w :=
    (normalConeVertex_eq_polycone hP (hP.vertices_subset_carrier hw)).mpr
      ⟨μ, fun i ↦ if hi : i ∈ activeFacets P w then (hpos i hi).le else by simp [hsupp i hi],
        hsupp, rfl⟩
  rw [mem_normalConeVertex_iff, mem_optSet_iff] at hc_cone
  ext y
  rw [mem_optSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hyP, hmin⟩ ↦ ?_, ?_⟩
  · have heq : ⟪c, y - w⟫_ℝ = 0 := by
      have h1 := hc_cone.2 y hyP
      have h2 := hmin w (hP.vertices_subset_carrier hw)
      rw [inner_sub_right]
      linarith
    have hsum_eq : ⟪c, y - w⟫_ℝ = ∑ i : Fin m, μ i * ⟪P.inwardNormal i, y - w⟫_ℝ := by
      dsimp only [c]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    have hsum0 : ∑ i ∈ activeFacets P w, μ i * ⟪P.inwardNormal i, y - w⟫_ℝ = 0 := by
      rw [← heq, hsum_eq]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hsupp i hi]
    have hterm_nn : ∀ i ∈ activeFacets P w, 0 ≤ μ i * ⟪P.inwardNormal i, y - w⟫_ℝ := by
      intro i hi
      have hri := inwardNormal_mem_normalConeVertex (hP.vertices_subset_carrier hw) hi
      rw [mem_normalConeVertex_iff, mem_optSet_iff] at hri
      have hdiff : 0 ≤ ⟪P.inwardNormal i, y - w⟫_ℝ := by
        rw [inner_sub_right]
        linarith [hri.2 y hyP]
      exact mul_nonneg (hpos i hi).le hdiff
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have horth : ∀ i ∈ activeFacets P w, ⟪P.inwardNormal i, y - w⟫_ℝ = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (hzero i hi)).resolve_left (hpos i hi).ne'
    have hall : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, y - w⟫_ℝ = 0 := by
      intro u
      have hu : u ∈ Submodule.span ℝ (P.inwardNormal '' (activeFacets P w : Set (Fin m))) := by
        rw [span_inwardNormal_activeFacets_eq_top hP hw]
        trivial
      refine Submodule.span_induction (p := fun v _ ↦ ⟪v, y - w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, hi, rfl⟩
        exact horth i (Finset.mem_coe.mp hi)
      · simp
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha
        rw [real_inner_smul_left, ha, mul_zero]
    have hself := hall (y - w)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
    exact hself
  · rintro rfl
    exact hc_cone

/-- Sum of active inward normals at any vertex `w` is nonzero (`sec/app.tex:123`). -/
theorem sum_inwardNormal_activeFacets_ne_zero (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    ∑ i ∈ activeFacets P w, P.inwardNormal i ≠ 0 := by
  intro h0
  let μ : Fin m → ℝ := fun i ↦ if i ∈ activeFacets P w then 1 else 0
  have hint := sum_pos_inwardNormal_mem_interior hP hw (μ := μ)
    (fun i hi ↦ by simp only [μ, hi, ↓reduceIte]; exact zero_lt_one)
    (fun i hi ↦ by simp only [μ, hi, ↓reduceIte])
  have heq0 : ∑ i : Fin m, μ i • P.inwardNormal i = 0 := by
    calc
      ∑ i : Fin m, μ i • P.inwardNormal i =
          ∑ i ∈ activeFacets P w, μ i • P.inwardNormal i := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          simp only [μ, hi, ↓reduceIte, zero_smul]
      _ = ∑ i ∈ activeFacets P w, P.inwardNormal i := by
        refine Finset.sum_congr rfl fun i hi ↦ by simp only [μ, hi, ↓reduceIte, one_smul]
      _ = 0 := h0
  rw [heq0, mem_interior_normalConeVertex_iff hP hw, optSet_zero] at hint
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  have hv_mem : v ∈ ({w} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hint]
    exact hP.vertices_subset_carrier hv
  exact hvw (mem_singleton_iff.mp hv_mem)

theorem sum_rowVec_activeFacets_ne_zero (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    ∑ i ∈ activeFacets P w, P.rowVec i ≠ 0 := by
  intro h0
  let μ : Fin m → ℝ := fun i ↦ if i ∈ activeFacets P w then ‖P.rowVec i‖ else 0
  have hint := sum_pos_inwardNormal_mem_interior hP hw (μ := μ)
    (fun i hi ↦ by simp only [μ, hi, ↓reduceIte]; exact norm_pos_iff.mpr (hP.row_ne_zero i))
    (fun i hi ↦ by simp only [μ, hi, ↓reduceIte])
  have heq0 : ∑ i : Fin m, μ i • P.inwardNormal i = 0 := by
    calc
      ∑ i : Fin m, μ i • P.inwardNormal i =
          ∑ i ∈ activeFacets P w, μ i • P.inwardNormal i := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          simp only [μ, hi, ↓reduceIte, zero_smul]
      _ = ∑ i ∈ activeFacets P w, (-P.rowVec i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnorm : ‖P.rowVec i‖ ≠ 0 := norm_ne_zero_iff.mpr (hP.row_ne_zero i)
        simp only [μ, hi, ↓reduceIte, P.inwardNormal_def, neg_smul, smul_neg, smul_smul,
          mul_inv_cancel₀ hnorm, one_smul]
      _ = -(∑ i ∈ activeFacets P w, P.rowVec i) := by rw [Finset.sum_neg_distrib]
      _ = 0 := by rw [h0, neg_zero]
  rw [heq0, mem_interior_normalConeVertex_iff hP hw, optSet_zero] at hint
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  have hv_mem : v ∈ ({w} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hint]
    exact hP.vertices_subset_carrier hv
  exact hvw (mem_singleton_iff.mp hv_mem)

end FacetsAndPolycone

section PolytopeConstantsAndNeighbors

variable {n m : ℕ} {P : LinearPolytope n m}

/-- Minimum pairwise distance $\ell_e = \min_{u \neq v \in V} \|u - v\|$ between distinct
vertices of `P`. -/
noncomputable def minVertexDist (hP : IsIrredundantCompactPolytope P) : ℝ :=
  sInf {δ : ℝ | ∃ u ∈ hP.vertices, ∃ v ∈ hP.vertices, u ≠ v ∧ δ = ‖u - v‖}

theorem minVertexDist_def (hP : IsIrredundantCompactPolytope P) :
    minVertexDist hP =
      sInf {δ : ℝ | ∃ u ∈ hP.vertices, ∃ v ∈ hP.vertices, u ≠ v ∧ δ = ‖u - v‖} := (rfl)

theorem minVertexDist_pos (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n) :
    0 < minVertexDist hP := by
  classical
  let S_pairs := (hP.vertices ×ˢ hP.vertices).filter (fun p ↦ p.1 ≠ p.2)
  obtain ⟨w, hw⟩ := hP.vertices_nonempty
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  have hSne : S_pairs.Nonempty := ⟨(v, w), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hvw⟩⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image S_pairs (fun p ↦ ‖p.1 - p.2‖) hSne
  have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
  have hmem : ‖p₀.1 - p₀.2‖ ∈
      {δ : ℝ | ∃ u ∈ hP.vertices, ∃ v ∈ hP.vertices, u ≠ v ∧ δ = ‖u - v‖} := by
    have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1
    exact ⟨p₀.1, hprod.1, p₀.2, hprod.2, hp₀_ne, rfl⟩
  have hle : ‖p₀.1 - p₀.2‖ ≤ minVertexDist hP := by
    rw [minVertexDist_def]
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    exact hp₀_min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩)
  exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hp₀_ne)) hle

theorem minVertexDist_le_norm_sub (hP : IsIrredundantCompactPolytope P)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ hP.vertices) (hv : v ∈ hP.vertices) (huv : u ≠ v) :
    minVertexDist hP ≤ ‖u - v‖ := by
  rw [minVertexDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _⟩
    ⟨u, hu, v, hv, huv, rfl⟩

/-- Vertex diameter $L_e = \max_{u, v \in V} \|u - v\|$ of `P`. -/
noncomputable def maxVertexDiam (hP : IsIrredundantCompactPolytope P) : ℝ :=
  sSup {δ : ℝ | ∃ u ∈ hP.vertices, ∃ v ∈ hP.vertices, δ = ‖u - v‖}

theorem maxVertexDiam_def (hP : IsIrredundantCompactPolytope P) :
    maxVertexDiam hP =
      sSup {δ : ℝ | ∃ u ∈ hP.vertices, ∃ v ∈ hP.vertices, δ = ‖u - v‖} := (rfl)

theorem norm_sub_le_maxVertexDiam (hP : IsIrredundantCompactPolytope P)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ hP.vertices) (hv : v ∈ hP.vertices) :
    ‖u - v‖ ≤ maxVertexDiam hP := by
  classical
  let S_pairs := hP.vertices ×ˢ hP.vertices
  have hSne : S_pairs.Nonempty := ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image S_pairs (fun p ↦ ‖p.1 - p.2‖) hSne
  have hbdd : BddAbove {δ : ℝ | ∃ u ∈ hP.vertices, ∃ v ∈ hP.vertices, δ = ‖u - v‖} := by
    refine ⟨‖p₀.1 - p₀.2‖, ?_⟩
    rintro _ ⟨u', hu', v', hv', rfl⟩
    exact hp₀_max (u', v') (Finset.mem_product.mpr ⟨hu', hv'⟩)
  rw [maxVertexDiam_def]
  exact le_csSup hbdd ⟨u, hu, v, hv, rfl⟩

theorem maxVertexDiam_pos (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n) :
    0 < maxVertexDiam hP := by
  obtain ⟨w, hw⟩ := hP.vertices_nonempty
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hvw))
    (norm_sub_le_maxVertexDiam hP hv hw)

/-- Boundary separation constant $\eta_S = \min_{w \in V} \min_{v \in V \setminus \{w\}}
\sum_{\ell \in I_w} r_\ell^\top (v - w)$ (`sec/app.tex:198`). -/
noncomputable def etaS (hP : IsIrredundantCompactPolytope P) : ℝ :=
  sInf {η : ℝ | ∃ w ∈ hP.vertices, ∃ v ∈ hP.vertices, v ≠ w ∧
    η = ∑ i ∈ activeFacets P w, ⟪P.inwardNormal i, v - w⟫_ℝ}

theorem etaS_def (hP : IsIrredundantCompactPolytope P) :
    etaS hP = sInf {η : ℝ | ∃ w ∈ hP.vertices, ∃ v ∈ hP.vertices, v ≠ w ∧
      η = ∑ i ∈ activeFacets P w, ⟪P.inwardNormal i, v - w⟫_ℝ} := (rfl)

theorem sum_activeFacets_inwardNormal_inner_pos (hP : IsIrredundantCompactPolytope P)
    {w v : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) (hv : v ∈ hP.vertices) (hvw : v ≠ w) :
    0 < ∑ i ∈ activeFacets P w, ⟪P.inwardNormal i, v - w⟫_ℝ := by
  have hterm_nn : ∀ i ∈ activeFacets P w, 0 ≤ ⟪P.inwardNormal i, v - w⟫_ℝ := by
    intro i hi
    have hri := inwardNormal_mem_normalConeVertex (hP.vertices_subset_carrier hw) hi
    rw [mem_normalConeVertex_iff, mem_optSet_iff] at hri
    rw [inner_sub_right]
    linarith [hri.2 v (hP.vertices_subset_carrier hv)]
  refine lt_of_le_of_ne (Finset.sum_nonneg hterm_nn) fun h0 ↦ ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h0.symm
  have hall : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, v - w⟫_ℝ = 0 := by
    intro u
    have hu : u ∈ Submodule.span ℝ (P.inwardNormal '' (activeFacets P w : Set (Fin m))) := by
      rw [span_inwardNormal_activeFacets_eq_top hP hw]
      trivial
    refine Submodule.span_induction (p := fun z _ ↦ ⟪z, v - w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, hi, rfl⟩
      exact hzero i (Finset.mem_coe.mp hi)
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro r a _ ha
      rw [real_inner_smul_left, ha, mul_zero]
  have hself := hall (v - w)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  exact hvw hself

theorem etaS_pos (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n) : 0 < etaS hP := by
  classical
  let S_pairs := (hP.vertices ×ˢ hP.vertices).filter (fun p ↦ p.1 ≠ p.2)
  obtain ⟨w, hw⟩ := hP.vertices_nonempty
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  have hSne : S_pairs.Nonempty := ⟨(v, w), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hvw⟩⟩
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ ∑ i ∈ activeFacets P p.2, ⟪P.inwardNormal i, p.1 - p.2⟫_ℝ
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image S_pairs f hSne
  have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
  have hp₀_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1
  have hmem : f p₀ ∈ {η : ℝ | ∃ w ∈ hP.vertices, ∃ v ∈ hP.vertices, v ≠ w ∧
      η = ∑ i ∈ activeFacets P w, ⟪P.inwardNormal i, v - w⟫_ℝ} :=
    ⟨p₀.2, hp₀_prod.2, p₀.1, hp₀_prod.1, hp₀_ne, rfl⟩
  have hle : f p₀ ≤ etaS hP := by
    rw [etaS_def]
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro _ ⟨w', hw', v', hv', hne', rfl⟩
    exact hp₀_min (v', w') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv', hw'⟩, hne'⟩)
  exact lt_of_lt_of_le (sum_activeFacets_inwardNormal_inner_pos hP hp₀_prod.2 hp₀_prod.1 hp₀_ne) hle

theorem etaS_le_sum_activeFacets (hP : IsIrredundantCompactPolytope P)
    {w v : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) (hv : v ∈ hP.vertices) (hvw : v ≠ w) :
    etaS hP ≤ ∑ i ∈ activeFacets P w, ⟪P.inwardNormal i, v - w⟫_ℝ := by
  rw [etaS_def]
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, v, hv, hvw, rfl⟩
  rintro _ ⟨w', hw', v', hv', hne', rfl⟩
  exact (sum_activeFacets_inwardNormal_inner_pos hP hw' hv' hne').le

private lemma exists_edge_subset_of_mem_face (hP : IsIrredundantCompactPolytope P)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : Convex.IsFace P.carrier F)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) (hwF : w ∈ F)
    (hdimF : 1 ≤ Convex.affineDim F) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), Convex.IsKFace P.carrier 1 E ∧ w ∈ E ∧ E ⊆ F := by
  have hF_poly : Convex.IsPolytope F := hP.isPolytope.of_isFace hF
  have hFw_face : Convex.IsFace F {w} := by
    rw [hF_poly.isFace_iff_isExtreme (convex_singleton w), isExtreme_singleton]
    have hwe := hP.mem_vertices_iff.mp hw
    rw [hF.extremePoints_eq]
    exact ⟨hwe, hwF⟩
  have hFw_kface : Convex.IsKFace F 0 {w} := ⟨hFw_face, singleton_nonempty w, by simp⟩
  obtain ⟨E, hwE, hEF⟩ := Convex.exists_isKFace_succ_of_isKFace hF_poly hFw_kface (by omega)
  exact ⟨E, ⟨hF.trans hP.isPolytope hEF.1, hEF.2⟩, hwE (mem_singleton w), hEF.1.subset⟩

private lemma exists_neighbor_of_mem_edge (hP : IsIrredundantCompactPolytope P)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : Convex.IsKFace P.carrier 1 E)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) (hwE : w ∈ E) :
    ∃ v ∈ neighborVertices hP w,
      normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w =
        -Convex.normalCone P.carrier E := by
  have hE_conv := hE.1.eq_convexHull_extremePoints hP.isPolytope
  have hex : ∃ v ∈ P.carrier.extremePoints ℝ ∩ E, v ≠ w := by
    by_contra hall
    push Not at hall
    have hsub_w : P.carrier.extremePoints ℝ ∩ E ⊆ {w} :=
      fun z hz ↦ mem_singleton_iff.mpr (hall z hz)
    have hE_sub : E ⊆ {w} := by
      rw [hE_conv]
      exact convexHull_min hsub_w (convex_singleton w)
    have hdim0 : Convex.affineDim E = 0 :=
      (Convex.affineDim_eq_zero_iff_subsingleton).mpr
        (subsingleton_singleton.anti hE_sub)
    have hdim1 := hE.2.2
    omega
  obtain ⟨v, ⟨hv_ext, hvE⟩, hvw⟩ := hex
  have hv_vert : v ∈ hP.vertices := hP.mem_vertices_iff.mpr hv_ext
  have hvspan_le : vectorSpan ℝ {v, w} ≤ vectorSpan ℝ E :=
    vectorSpan_mono ℝ (fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact hvE
      · exact hwE)
  have hdim_vw_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ {v, w}) := by
    have hdiff : v - w ∈ vectorSpan ℝ {v, w} :=
      vsub_mem_vectorSpan ℝ (mem_insert v {w}) (mem_insert_of_mem v (mem_singleton w))
    have hsub_le : Submodule.span ℝ {v - w} ≤ vectorSpan ℝ {v, w} :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr hdiff)
    have hrank := Submodule.finrank_mono hsub_le
    rwa [finrank_span_singleton (sub_ne_zero.mpr hvw)] at hrank
  have hdim_E : Module.finrank ℝ (vectorSpan ℝ E) = 1 := hE.2.2
  have hvspan_eq : vectorSpan ℝ {v, w} = vectorSpan ℝ E :=
    Submodule.eq_of_le_of_finrank_eq hvspan_le (by
      have hle := Submodule.finrank_mono hvspan_le
      omega)
  have hcone_eq : Convex.normalCone P.carrier {v} ∩ Convex.normalCone P.carrier {w} =
      Convex.normalCone P.carrier E := by
    ext z
    simp only [mem_inter_iff, Convex.mem_normalCone_iff_forall (singleton_subset_iff.mpr
      (hP.vertices_subset_carrier hv_vert)), Convex.mem_normalCone_iff_forall
      (singleton_subset_iff.mpr (hP.vertices_subset_carrier hw)),
      Convex.mem_normalCone_iff_forall hE.1.subset, mem_singleton_iff, forall_eq]
    refine ⟨fun ⟨hzv, hzw⟩ y hyE ↦ ?_, fun hzE ↦ ⟨hzE v hvE, hzE w hwE⟩⟩
    have hy_span : y - w ∈ vectorSpan ℝ {v, w} := by
      rw [hvspan_eq]
      exact vsub_mem_vectorSpan ℝ hyE hwE
    have hconst : ⟪y - w, z⟫_ℝ = 0 := by
      have hvw0 : ⟪v - w, z⟫_ℝ = 0 := by
        rw [inner_sub_left]
        linarith [hzv w (hP.vertices_subset_carrier hw), hzw v (hP.vertices_subset_carrier hv_vert)]
      have horth_vw : vectorSpan ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin n))) ≤
          Submodule.span ℝ {v - w} := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        dsimp only
        simp only [mem_insert_iff, mem_singleton_iff] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb, vsub_eq_sub]
        · simp
        · exact Submodule.subset_span (Set.mem_singleton (v - w))
        · rw [show w - v = -(v - w) by abel]
          exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton (v - w)))
        · simp
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (horth_vw hy_span)
      rw [← hr, real_inner_smul_left, hvw0, mul_zero]
    rw [inner_sub_left] at hconst
    intro q hqP
    linarith [hzw q hqP]
  have hinter_eq : normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w =
      -Convex.normalCone P.carrier E := by
    rw [normalConeVertex_def, normalConeVertex_def, ← hcone_eq]
    ext z
    simp [Set.mem_neg]
  have hdim_inter : Module.finrank ℝ
      (vectorSpan ℝ (normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w)) + 1 = n := by
    rw [hinter_eq, vectorSpan_neg_eq]
    have hcomp := hP.isPolytope.finrank_vectorSpan_normalCone hE.1 hE.2.1
    rw [hdim_E, finrank_euclideanSpace_fin] at hcomp
    exact hcomp
  exact ⟨v, (mem_neighborVertices_iff hP).mpr ⟨hv_vert, hdim_inter⟩, hinter_eq⟩

/-- Every vertex of a positive-dimensional irredundant compact polytope has a neighbor vertex. -/
theorem neighborVertices_nonempty (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    (neighborVertices hP w).Nonempty := by
  have hdim_P : 1 ≤ Convex.affineDim P.carrier := by
    rw [Convex.affineDim_def, finrank_vectorSpan_carrier hP]
    exact hn
  obtain ⟨E, hE, hwE, -⟩ := exists_edge_subset_of_mem_face hP
    (Convex.isFace_self P.carrier) hw (hP.vertices_subset_carrier hw) hdim_P
  obtain ⟨v, hv, -⟩ := exists_neighbor_of_mem_edge hP hE hw hwE
  exact ⟨v, hv⟩

/-- Boundary points of $\mathrm{cone}(w)$ lie in the normal cone of some neighboring vertex
(`sec/app-proof.tex:136-138`). -/
theorem frontier_normalConeVertex_subset_biUnion_neighborVertices
    (hP : IsIrredundantCompactPolytope P) {w u : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ hP.vertices) (hu_cone : u ∈ normalConeVertex P.carrier w)
    (hu_nint : u ∉ interior (normalConeVertex P.carrier w)) :
    ∃ v ∈ neighborVertices hP w, u ∈ normalConeVertex P.carrier v := by
  let F := optSet P.carrier u
  have hF_face : Convex.IsFace P.carrier F := by
    dsimp only [F]
    rw [optSet_def]
    exact Convex.isFace_supportFaceSet P.carrier (-u)
  have hwF : w ∈ F := (mem_normalConeVertex_iff).mp hu_cone
  have hF_ne_w : F ≠ {w} := by
    intro hEq
    exact hu_nint ((mem_interior_normalConeVertex_iff hP hw).mpr hEq)
  have hF_nsub : ¬ F.Subsingleton := by
    intro hsub
    exact hF_ne_w (Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (hsub hx hwF))
      (singleton_subset_iff.mpr hwF))
  have hdim_F : 1 ≤ Convex.affineDim F := by
    have hne0 : Convex.affineDim F ≠ 0 := by
      intro h0
      rw [Convex.affineDim_eq_zero_iff_subsingleton] at h0
      exact hF_nsub h0
    omega
  obtain ⟨E, hE, hwE, hEF⟩ := exists_edge_subset_of_mem_face hP hF_face hw hwF hdim_F
  obtain ⟨v, hv, hinter_eq⟩ := exists_neighbor_of_mem_edge hP hE hw hwE
  have hu_inter : u ∈ normalConeVertex P.carrier v ∩ normalConeVertex P.carrier w := by
    rw [hinter_eq, Set.mem_neg, Convex.mem_normalCone_iff, ← optSet_def]
    exact hEF
  exact ⟨v, hv, hu_inter.1⟩

/-- Every nonzero cost `c ∈ cone(w)` has a nonzero boundary ray `b` at angle `< π/2` ($n \ge 2$). -/
theorem exists_frontier_normalConeVertex_angle_lt_pi_div_two
    (hP : IsIrredundantCompactPolytope P) (hn2 : 2 ≤ n)
    {w c : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices)
    (hc : c ∈ normalConeVertex P.carrier w) (hc0 : c ≠ 0) :
    ∃ b ∈ frontier (normalConeVertex P.carrier w),
      b ≠ 0 ∧ InnerProductGeometry.angle c b < Real.pi / 2 := by
  have hdim_perp : 1 ≤ Module.finrank ℝ (Submodule.span ℝ ({c} : Set _))ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({c} : Set _))
    rw [finrank_span_singleton hc0, finrank_euclideanSpace_fin] at hadd
    omega
  have hperp_ne : (Submodule.span ℝ ({c} : Set _))ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_perp
    omega
  obtain ⟨z0, hz0_mem, hz0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
  have hz0_orth : ⟪c, z0⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz0_mem
  have hnot_both : ¬ (z0 ∈ normalConeVertex P.carrier w ∧ -z0 ∈ normalConeVertex P.carrier w) := by
    rintro ⟨hzp, hzn⟩
    have hmem : z0 ∈ normalConeVertex P.carrier w ∩ -normalConeVertex P.carrier w :=
      ⟨hzp, by simpa using hzn⟩
    rw [normalConeVertex_inter_neg_eq_singleton_zero hP hw, mem_singleton_iff] at hmem
    exact hz0_ne hmem
  obtain ⟨z, hz_ne, hz_orth, hz_not⟩ :
      ∃ z : EuclideanSpace ℝ (Fin n), z ≠ 0 ∧ ⟪c, z⟫_ℝ = 0 ∧
        z ∉ normalConeVertex P.carrier w := by
    by_cases h1 : z0 ∈ normalConeVertex P.carrier w
    · exact ⟨-z0, neg_ne_zero.mpr hz0_ne, by simp [hz0_orth], fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
    · exact ⟨z0, hz0_ne, hz0_orth, h1⟩
  let S_t : Set ℝ := {t : ℝ | 0 ≤ t ∧ c + t • z ∈ normalConeVertex P.carrier w}
  have h0S : (0 : ℝ) ∈ S_t := ⟨le_rfl, by simpa using hc⟩
  have hS_bdd : BddAbove S_t := by
    by_contra hnb
    rw [bddAbove_def] at hnb
    push Not at hnb
    have hseq : ∀ k : ℕ, ∃ t ∈ S_t, (k : ℝ) + 1 < t := fun k ↦ hnb ((k : ℝ) + 1)
    choose t htS htk using hseq
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ lt_of_le_of_lt (by positivity) (htk k)
    have hdiv_mem : ∀ k : ℕ, (t k)⁻¹ • c + z ∈ normalConeVertex P.carrier w := by
      intro k
      have hsmul := smul_mem_normalConeVertex (inv_pos.mpr (ht_pos k)).le (htS k).2
      rwa [smul_add, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul] at hsmul
    have htend : Tendsto (fun k : ℕ ↦ (t k)⁻¹ • c + z) atTop (𝓝 ((0 : ℝ) • c + z)) := by
      have hinv : Tendsto (fun k : ℕ ↦ (t k)⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        exact tendsto_atTop_mono (fun k ↦ (htk k).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (hinv.smul tendsto_const_nhds).add tendsto_const_nhds
    rw [zero_smul, zero_add] at htend
    exact hz_not ((normalConeVertex_isClosed P.carrier w).mem_of_tendsto htend
      (Filter.Eventually.of_forall hdiv_mem))
  let t₀ := sSup S_t
  let b := c + t₀ • z
  have hb_cone : b ∈ normalConeVertex P.carrier w := by
    have hcont : Continuous (fun t : ℝ ↦ c + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hS_closed : IsClosed S_t :=
      isClosed_Ici.inter ((normalConeVertex_isClosed P.carrier w).preimage hcont)
    exact (hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd).2
  have hb_nint : b ∉ interior (normalConeVertex P.carrier w) := by
    intro hb_int
    have hcont : Continuous (fun t : ℝ ↦ c + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ c + t • z) (𝓝 t₀) (𝓝 b) := hcont.continuousAt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior b hb_int
    have ht_mem : ∃ t : ℝ, t₀ < t ∧ c + t • z ∈ normalConeVertex P.carrier w := by
      let ε := δ / (2 * (‖z‖ + 1))
      have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
      refine ⟨t₀ + ε, by linarith, interior_subset (hδ_ball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm, show c + (t₀ + ε) • z - b = ε • z by
        simp only [b]; rw [add_smul]; abel]
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖z‖ + 1))]
      nlinarith [norm_nonneg z]
    obtain ⟨t, ht_gt, ht_cone⟩ := ht_mem
    have ht₀_nn : 0 ≤ t₀ := le_csSup hS_bdd h0S
    have hlt := lt_of_lt_of_le ht_gt (le_csSup hS_bdd ⟨by linarith, ht_cone⟩)
    exact lt_irrefl t₀ hlt
  have hb_fr : b ∈ frontier (normalConeVertex P.carrier w) := by
    rw [frontier_eq_closure_inter_closure, (normalConeVertex_isClosed P.carrier w).closure_eq]
    refine ⟨hb_cone, ?_⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    by_contra hnone
    rw [not_nonempty_iff_eq_empty] at hnone
    have hsub : U ⊆ normalConeVertex P.carrier w := by
      intro x hxU
      by_contra hnot
      have hx_mem : x ∈ U ∩ (normalConeVertex P.carrier w)ᶜ := ⟨hxU, hnot⟩
      rw [hnone] at hx_mem
      exact hx_mem
    exact hb_nint (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU hsub))
  have hinner_cb : 0 < ⟪c, b⟫_ℝ := by
    simp only [b, inner_add_right, real_inner_smul_right, hz_orth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hc0)
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, inner_zero_right] at hinner_cb
    exact lt_irrefl 0 hinner_cb
  have hlt_pi2 : InnerProductGeometry.angle c b < Real.pi / 2 := by
    rw [← not_le, ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
    exact not_le_of_gt hinner_cb
  exact ⟨b, hb_fr, hb0, hlt_pi2⟩

end PolytopeConstantsAndNeighbors

end Papers.arxiv_2610_29918
