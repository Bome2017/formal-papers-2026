module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.PolytopeJoswig
public import Papers.arxiv_2604_04097.PolytopeHoltKlee

/-!
# Polytope Realizability and Holt–Klee Admissibility

This module formalizes linear realizability of grid orientations via compact simple $H$-polytopes
combinatorially equivalent to products of simplices, the proof that every realizable orientation is
an admissible USO, non-realizability of the double twist $\mathrm{DT}$, and the concrete
realizable $2 \times 3$ witness from Section 1 (lines 64–67, 94–96) and Figure 1 of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 1, lines 64–67, 94–96 & Figure 1: `vertexEquivOfCombEquiv`,
  `realizedGridOrientation`, `IsRealizableGridOrientation`,
  `isAdmissibleUSO_of_isRealizableGridOrientation`, `not_isRealizableGridOrientation_doubleTwist`,
  `exists_isRealizableGridOrientation_dtSubgrid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix
/-! ### 3. Linear realizability and Holt–Klee admissibility -/

/-- Vertex bijection between `simplexGrid n` and `P.vertices` induced by a combinatorial
equivalence `φ` between `prodSimplexCombPolytope n` and `combPolytopeOfGeom P`. -/
noncomputable def vertexEquivOfCombEquiv {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    {F : Type*} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P)) :
    (simplexGrid n).verts ≃ P.vertices :=
  let mid : {σ : Finset (Σ i : Fin h, Fin (n i + 1)) //
        σ ∈ (GeomHPolytope.prodSimplex n).geomNerve ∧ σ.card = ∑ i, n i} ≃
      {τ : Finset F // τ ∈ P.geomNerve ∧ τ.card = d} :=
    { toFun := fun σ ↦ ⟨σ.1.map φ.facetEquiv.toEmbedding,
        (φ.map_mem_nerve_iff (σ := σ.1)).mpr σ.2.1,
        by rw [Finset.card_map, σ.2.2, ← dim_prodSimplexCombPolytope n, φ.dim_eq,
          dim_combPolytopeOfGeom]⟩
      invFun := fun τ ↦ ⟨τ.1.map φ.facetEquiv.symm.toEmbedding,
        by
          have hmem : (τ.1.map φ.facetEquiv.symm.toEmbedding).map φ.facetEquiv.toEmbedding = τ.1 :=
            by ext y; simp
          exact (φ.map_mem_nerve_iff).mp (hmem.symm ▸ τ.2.1),
        by rw [Finset.card_map, τ.2.2, ← dim_combPolytopeOfGeom P, ← φ.dim_eq,
          dim_prodSimplexCombPolytope]⟩
      left_inv := fun σ ↦ Subtype.ext <| by
        ext x; simp [-CombPolytope.CombEquiv.coe_facetEquiv]
      right_inv := fun τ ↦ Subtype.ext <| by ext y; simp }
  ((prodSimplexVertexEquiv n hn).trans
    (vertexActiveEquiv (GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn))).trans
    (mid.trans (vertexActiveEquiv hP).symm)

lemma activeFacets_vertexEquivOfCombEquiv {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    {F : Type*} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    (x : (simplexGrid n).verts) :
    P.activeFacets (vertexEquivOfCombEquiv n hn hP φ x).1 =
      (prodSimplexVertexFacets n x).map φ.facetEquiv.toEmbedding := by
  have hact_prod :
      (GeomHPolytope.prodSimplex n).activeFacets (prodSimplexVertexEquiv n hn x).1 =
        prodSimplexVertexFacets n x :=
    congrArg Subtype.val
      ((vertexActiveEquiv
        (GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn)).apply_symm_apply _)
  have hact_P :
      P.activeFacets (vertexEquivOfCombEquiv n hn hP φ x).1 =
        ((GeomHPolytope.prodSimplex n).activeFacets
          (prodSimplexVertexEquiv n hn x).1).map φ.facetEquiv.toEmbedding :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  rw [hact_P, hact_prod]

lemma vertexEquivOfCombEquiv_adj_iff {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    {F : Type*} [Fintype F] [DecidableEq F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    (u v : (simplexGrid n).verts) :
    GridAdj u.1 v.1 ↔
      (polytopeSkeleton P).Adj
        (vertexEquivOfCombEquiv n hn hP φ u) (vertexEquivOfCombEquiv n hn hP φ v) := by
  rw [prodSimplexVertexEquiv_adj_iff n hn u v, polytopeSkeleton_adj, polytopeSkeleton_adj]
  set u₀ := prodSimplexVertexEquiv n hn u; set v₀ := prodSimplexVertexEquiv n hn v
  have hact_u : P.activeFacets (vertexEquivOfCombEquiv n hn hP φ u).1 =
      ((GeomHPolytope.prodSimplex n).activeFacets u₀.1).map φ.facetEquiv.toEmbedding :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  have hact_v : P.activeFacets (vertexEquivOfCombEquiv n hn hP φ v).1 =
      ((GeomHPolytope.prodSimplex n).activeFacets v₀.1).map φ.facetEquiv.toEmbedding :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  have hd : d = ∑ i, n i := φ.dim_eq.symm
  rw [hact_u, hact_v, ← Finset.map_inter, Finset.card_map]
  exact and_congr
    ⟨fun hne hEq ↦ hne (congrArg (prodSimplexVertexEquiv n hn)
        ((vertexEquivOfCombEquiv n hn hP φ).injective hEq)),
      fun hne hEq ↦ hne (congrArg (vertexEquivOfCombEquiv n hn hP φ)
        ((prodSimplexVertexEquiv n hn).injective hEq))⟩
    (by rw [hd])

lemma vertexEquivOfCombEquiv_mem_faceSet_iff {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    {F : Type*} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    {σ : Finset (Σ i : Fin h, Fin (n i + 1))}
    (hσ : σ ∈ (GeomHPolytope.prodSimplex n).geomNerve) (u : (simplexGrid n).verts) :
    u.1 ∈ (faceSubgrid n σ hσ).verts ↔
      (vertexEquivOfCombEquiv n hn hP φ u).1 ∈ P.faceSet (σ.map φ.facetEquiv.toEmbedding) := by
  have hu₀_carr := (GeomHPolytope.mem_vertices_iff.mp (prodSimplexVertexEquiv n hn u).2).1
  have hu_carr := (GeomHPolytope.mem_vertices_iff.mp (vertexEquivOfCombEquiv n hn hP φ u).2).1
  rw [prodSimplexVertexEquiv_mem_faceSet_iff n hn hσ u,
    ← GeomHPolytope.subset_activeFacets_iff_mem_faceSet hu₀_carr,
    ← GeomHPolytope.subset_activeFacets_iff_mem_faceSet hu_carr]
  have hact : P.activeFacets (vertexEquivOfCombEquiv n hn hP φ u).1 =
      ((GeomHPolytope.prodSimplex n).activeFacets (prodSimplexVertexEquiv n hn u).1).map
        φ.facetEquiv.toEmbedding :=
    congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
  rw [hact, Finset.map_subset_map]

/-- The grid orientation on `Fin h → ℕ` induced on `simplexGrid n` by a linear objective `c` on a
compact simple $H$-polytope `P` combinatorially equivalent to $\prod_{i < h} \Delta^{n_i}$
(Section 1, lines 64–67). -/
noncomputable def realizedGridOrientation {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i)
    {F : Type*} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    (c : Fin d → ℝ) (hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1) :
    GridOrientation h where
  arc u v :=
    if hmem : u ∈ (simplexGrid n).verts ∧ v ∈ (simplexGrid n).verts then
      GridAdj u v ∧
        c ⬝ᵥ (vertexEquivOfCombEquiv n hn hP φ ⟨u, hmem.1⟩).1 <
          c ⬝ᵥ (vertexEquivOfCombEquiv n hn hP φ ⟨v, hmem.2⟩).1
    else
      ∃ i : Fin h, AdjInDim i u v ∧ u i < v i
  arc_gridAdj {u v} harc := by
    split_ifs at harc with hmem
    · exact harc.1
    · rcases harc with ⟨i, hi, _⟩; exact ⟨i, hi⟩
  arc_asymm {u v} h1 h2 := by
    by_cases hmem1 : u ∈ (simplexGrid n).verts ∧ v ∈ (simplexGrid n).verts
    · have hmem2 : v ∈ (simplexGrid n).verts ∧ u ∈ (simplexGrid n).verts := ⟨hmem1.2, hmem1.1⟩
      rw [dite_eq_left hmem1] at h1; rw [dite_eq_left hmem2] at h2
      exact lt_asymm h1.2 h2.2
    · have hmem2 : ¬(v ∈ (simplexGrid n).verts ∧ u ∈ (simplexGrid n).verts) :=
        fun h ↦ hmem1 ⟨h.2, h.1⟩
      rw [dite_eq_right hmem1] at h1; rw [dite_eq_right hmem2] at h2
      rcases h1 with ⟨i, hi, hlt1⟩; rcases h2 with ⟨j, hj, hlt2⟩
      obtain rfl := hi.eq_of_adjInDim hj.symm; exact lt_asymm hlt1 hlt2
  arc_total {u v} hadj := by
    by_cases hmem : u ∈ (simplexGrid n).verts ∧ v ∈ (simplexGrid n).verts
    · have hmem' : v ∈ (simplexGrid n).verts ∧ u ∈ (simplexGrid n).verts := ⟨hmem.2, hmem.1⟩
      rw [dite_eq_left hmem, dite_eq_left hmem']
      have hne : vertexEquivOfCombEquiv n hn hP φ ⟨u, hmem.1⟩ ≠
          vertexEquivOfCombEquiv n hn hP φ ⟨v, hmem.2⟩ :=
        fun hEq ↦ hadj.ne (congrArg Subtype.val ((vertexEquivOfCombEquiv n hn hP φ).injective hEq))
      rcases lt_or_gt_of_ne (hc _ _ hne) with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨hadj.symm, hgt⟩
    · have hmem' : ¬(v ∈ (simplexGrid n).verts ∧ u ∈ (simplexGrid n).verts) :=
        fun h ↦ hmem ⟨h.2, h.1⟩
      rw [dite_eq_right hmem, dite_eq_right hmem']
      rcases hadj with ⟨i, hi⟩
      rcases lt_or_gt_of_ne hi.1 with hlt | hgt
      · exact Or.inl ⟨i, hi, hlt⟩
      · exact Or.inr ⟨i, hi.symm, hgt⟩

/-- A grid orientation `(O, S₀)` is polytope-realizable if it is isomorphic to the linear
orientation of a compact simple $H$-polytope combinatorially equivalent to a product of
simplices (Section 1, lines 64–67, 94–96). -/
def IsRealizableGridOrientation {h : ℕ} (O : GridOrientation h) (S₀ : Subgrid h) : Prop :=
  ∃ (n : Fin h → ℕ) (hn : ∀ i, 0 < n i) (F : Type) (_ : Fintype F) (_ : DecidableEq F)
    (d : ℕ) (P : GeomHPolytope F d) (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    (c : Fin d → ℝ) (hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1),
    IsGridIso O S₀ (realizedGridOrientation n hn hP φ c hc) (simplexGrid n)

/-- Every polytope-realizable grid orientation is an admissible unique sink orientation
(Section 1, lines 66–67). -/
theorem isAdmissibleUSO_of_isRealizableGridOrientation {h : ℕ}
    {O : GridOrientation h} {S₀ : Subgrid h} (hR : IsRealizableGridOrientation O S₀) :
    IsAdmissibleUSO O S₀ := by
  classical
  rcases hR with ⟨n, hn, F, _, _, d, P, hP, φ, c, hc, ⟨eIso⟩⟩
  refine eIso.isAdmissibleUSO_iff.mpr ?_
  set O_r := realizedGridOrientation n hn hP φ c hc
  set ve := vertexEquivOfCombEquiv n hn hP φ
  have hO_arc : ∀ {u v : (simplexGrid n).verts},
      O_r.arc u.1 v.1 ↔ GridAdj u.1 v.1 ∧ c ⬝ᵥ (ve u).1 < c ⬝ᵥ (ve v).1 := fun {u v} ↦ by
    change (if hmem : u.1 ∈ (simplexGrid n).verts ∧ v.1 ∈ (simplexGrid n).verts then _ else _) ↔ _
    rw [dite_eq_left ⟨u.2, v.2⟩]
  have hA : IsAcyclicIn O_r (simplexGrid n) := fun v hv hcyc ↦ by
    have hlt : ∀ {a b : Fin h → ℕ}, Relation.TransGen
        (fun x y ↦ x ∈ (simplexGrid n).verts ∧ y ∈ (simplexGrid n).verts ∧ O_r.arc x y) a b →
        ∀ (ha : a ∈ (simplexGrid n).verts) (hb : b ∈ (simplexGrid n).verts),
        c ⬝ᵥ (ve ⟨a, ha⟩).1 < c ⬝ᵥ (ve ⟨b, hb⟩).1 := fun hr ↦ by
      induction hr with
      | single h1 => intro ha hb; exact (hO_arc.mp h1.2.2).2
      | tail _ h2 ih => intro ha hb; exact lt_trans (ih ha h2.1) (hO_arc.mp h2.2.2).2
    exact lt_irrefl _ (hlt hcyc hv hv)
  have hUSO : IsUSO O_r (simplexGrid n) := by
    refine isUSO_of_isAcyclicIn_of_subsingleton_sink hA fun S hS u v hu hv ↦ ?_
    obtain ⟨⟨σ, hσ⟩, hSeq⟩ := (faceSubgridEquiv n).surjective ⟨S, hS⟩
    have hSeq' : faceSubgrid n σ hσ = S := congrArg Subtype.val hSeq
    let τ := σ.map φ.facetEquiv.toEmbedding
    have hu' : u ∈ (faceSubgrid n σ hσ).verts := hSeq' ▸ hu.1
    have hv' : v ∈ (faceSubgrid n σ hσ).verts := hSeq' ▸ hv.1
    let u₀ : (simplexGrid n).verts := ⟨u, Subgrid.verts_mono hS hu.1⟩
    let v₀ : (simplexGrid n).verts := ⟨v, Subgrid.verts_mono hS hv.1⟩
    have hu_face : (ve u₀).1 ∈ P.faceSet τ :=
      (vertexEquivOfCombEquiv_mem_faceSet_iff n hn hP φ hσ u₀).mp hu'
    have hv_face : (ve v₀).1 ∈ P.faceSet τ :=
      (vertexEquivOfCombEquiv_mem_faceSet_iff n hn hP φ hσ v₀).mp hv'
    have hmax_of_sink : ∀ {x₀ : (simplexGrid n).verts}, IsSinkIn O_r S x₀.1 →
        (ve x₀).1 ∈ P.faceSet τ → ∀ y ∈ P.faceSet τ, c ⬝ᵥ y ≤ c ⬝ᵥ (ve x₀).1 :=
      fun {x₀} hx hx_face ↦ by
        by_contra! hex; obtain ⟨y, hyτ, hlt⟩ := hex
        obtain ⟨w', hw'τ, hadj, hlt'⟩ := exists_adj_dotProduct_lt hP (ve x₀) hx_face c fun hall ↦
          not_le_of_gt hlt (hall y hyτ)
        let w₀ := ve.symm w'
        have hve_w₀ : ve w₀ = w' := ve.apply_symm_apply w'
        have hw₀_face : w₀.1 ∈ (faceSubgrid n σ hσ).verts :=
          (vertexEquivOfCombEquiv_mem_faceSet_iff n hn hP φ hσ w₀).mpr (hve_w₀.symm ▸ hw'τ)
        have hadj_g : GridAdj x₀.1 w₀.1 :=
          (vertexEquivOfCombEquiv_adj_iff n hn hP φ x₀ w₀).mpr (hve_w₀.symm ▸ hadj)
        have harc_xw : O_r.arc x₀.1 w₀.1 := hO_arc.mpr ⟨hadj_g, hve_w₀.symm ▸ hlt'⟩
        exact O_r.arc_asymm harc_xw (hx.2 w₀.1 (hSeq' ▸ hw₀_face) hadj_g)
    have hmax_u := hmax_of_sink hu hu_face
    have hmax_v := hmax_of_sink hv hv_face
    by_contra huv
    have hne_ve : ve u₀ ≠ ve v₀ := fun hEq ↦ huv (congrArg Subtype.val (ve.injective hEq))
    rcases lt_or_gt_of_ne (hc _ _ hne_ve) with hlt | hgt
    · linarith [hmax_u _ hv_face]
    · linarith [hmax_v _ hu_face]
  refine ⟨hUSO, fun S hS ↦ ?_⟩
  obtain ⟨⟨σ, hσ⟩, hSeq⟩ := (faceSubgridEquiv n).surjective ⟨S, hS⟩
  have hSeq' : faceSubgrid n σ hσ = S := congrArg Subtype.val hSeq
  let τ := σ.map φ.facetEquiv.toEmbedding
  have hτ : τ ∈ P.geomNerve := (φ.map_mem_nerve_iff (σ := σ)).mpr hσ
  obtain ⟨s, t, hs_src, ht_snk, paths, hpaths_inj, hpaths_isPath, hpaths_disj⟩ :=
    linearPolytopeOrientation_hasHoltKlee P hP c hc hτ
  let backVert : {u : P.vertices // u.1 ∈ P.faceSet τ} → (simplexGrid n).verts :=
    fun u ↦ ve.symm u.1
  have hve_back : ∀ u : {u : P.vertices // u.1 ∈ P.faceSet τ}, ve (backVert u) = u.1 :=
    fun u ↦ ve.apply_symm_apply u.1
  have hback_mem : ∀ u : {u : P.vertices // u.1 ∈ P.faceSet τ}, (backVert u).1 ∈ S.verts :=
    fun u ↦ hSeq' ▸ (vertexEquivOfCombEquiv_mem_faceSet_iff n hn hP φ hσ (backVert u)).mpr
      ((hve_back u).symm ▸ u.2)
  have hback_inj : Function.Injective fun u : {u : P.vertices // u.1 ∈ P.faceSet τ} ↦
      (backVert u).1 := fun u₁ u₂ hEq ↦ Subtype.ext (ve.symm.injective (Subtype.ext hEq))
  have hdim_eq : d - τ.card = S.polytopeDim := by
    rw [← hSeq', faceSubgrid_polytopeDim, Finset.card_map, ← dim_prodSimplexCombPolytope n,
      φ.dim_eq, dim_combPolytopeOfGeom]
  let idxEquiv : Fin S.polytopeDim ≃ Fin (d - τ.card) := finCongr hdim_eq.symm
  let toDirPath (i : Fin S.polytopeDim) : DirPath O_r S (backVert s).1 (backVert t).1 :=
    let p := paths (idxEquiv i)
    { support := p.vertices.map fun u ↦ (backVert u).1
      nodup := ((TauCeti.ArrowWalk.isPath_def p).mp (hpaths_isPath (idxEquiv i))).map hback_inj
      head? := by rw [List.head?_map, @Quiver.Path.vertices_head? _ ⟨_⟩ _ _ p, Option.map_some]
      getLast? := by rw [List.getLast?_map, p.vertices_getLast?, Option.map_some]
      subset_verts := fun _ hw ↦ by
        rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact hback_mem u
      isChain := isChain_map_of_forall (fun _ _ ↦ trivial)
        (fun u v _ _ ⟨hq⟩ ↦ hO_arc.mpr ⟨(vertexEquivOfCombEquiv_adj_iff n hn hP φ
            (backVert u) (backVert v)).mpr (by rw [hve_back u, hve_back v]; exact hq.down.1),
          by rw [hve_back u, hve_back v]; exact hq.down.2⟩)
        (p.isChain_vertices) }
  refine ⟨(backVert s).1, (backVert t).1, ?_, ?_, toDirPath, ?_, ?_⟩
  · refine ⟨hback_mem s, fun w hw hadj ↦ ?_⟩
    let w₀ : (simplexGrid n).verts := ⟨w, Subgrid.verts_mono hS hw⟩
    have hw_face : (ve w₀).1 ∈ P.faceSet τ :=
      (vertexEquivOfCombEquiv_mem_faceSet_iff n hn hP φ hσ w₀).mp (hSeq' ▸ hw)
    have hadj_p : (polytopeSkeleton P).Adj s.1 (ve w₀) :=
      (hve_back s) ▸ (vertexEquivOfCombEquiv_adj_iff n hn hP φ (backVert s) w₀).mp hadj
    have harc_p := hs_src.2 (ve w₀) hw_face hadj_p
    exact (@hO_arc (backVert s) w₀).mpr ⟨hadj, by rw [hve_back s]; exact harc_p.2⟩
  · refine ⟨hback_mem t, fun w hw hadj ↦ ?_⟩
    let w₀ : (simplexGrid n).verts := ⟨w, Subgrid.verts_mono hS hw⟩
    have hw_face : (ve w₀).1 ∈ P.faceSet τ :=
      (vertexEquivOfCombEquiv_mem_faceSet_iff n hn hP φ hσ w₀).mp (hSeq' ▸ hw)
    have hadj_p : (polytopeSkeleton P).Adj t.1 (ve w₀) :=
      (hve_back t) ▸ (vertexEquivOfCombEquiv_adj_iff n hn hP φ (backVert t) w₀).mp hadj
    have harc_p := ht_snk.2 (ve w₀) hw_face hadj_p
    exact (@hO_arc w₀ (backVert t)).mpr ⟨hadj.symm, by rw [hve_back t]; exact harc_p.2⟩
  · intro i j hEq
    have hsup : (toDirPath i).support = (toDirPath j).support := congrArg DirPath.support hEq
    have hvert : (paths (idxEquiv i)).vertices = (paths (idxEquiv j)).vertices :=
      List.map_injective_iff.mpr hback_inj hsup
    exact idxEquiv.injective (hpaths_inj (TauCeti.ArrowWalk.vertices_injective hvert))
  · intro i j hij v hvi hvj
    rcases List.mem_map.mp hvi with ⟨u₁, hu₁, rfl⟩
    rcases List.mem_map.mp hvj with ⟨u₂, hu₂, hEq⟩
    obtain rfl := hback_inj hEq.symm
    rcases (TauCeti.ArrowWalk.internallyDisjoint_def).mp
        (hpaths_disj (idxEquiv.injective.ne hij)) u₁ hu₁ hu₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Non-realizability of the double twist $\mathrm{DT}$** (Section 1, lines 85–96): the double
twist `doubleTwist` on `dtSubgrid` is not polytope-realizable. -/
theorem not_isRealizableGridOrientation_doubleTwist :
    ¬IsRealizableGridOrientation doubleTwist dtSubgrid :=
  fun hR ↦ not_isAdmissibleUSO_doubleTwist (isAdmissibleUSO_of_isRealizableGridOrientation hR)

/-- **Concrete realizable $2 \times 3$ grid orientation on `dtSubgrid` via Figure 1**: the
triangular prism $\Delta_1 \times \Delta_2$ (`fig1Delta1xDelta2`) with generic linear objective
$(1, 2, 5)$ induces a polytope-realizable grid orientation on `dtSubgrid`. -/
theorem exists_isRealizableGridOrientation_dtSubgrid :
    ∃ O : GridOrientation 2, IsRealizableGridOrientation O dtSubgrid := by
  let n : Fin 2 → ℕ := ![1, 2]
  have hn : ∀ i : Fin 2, 0 < n i := fun i ↦ by fin_cases i <;> decide
  have hgrid : dtSubgrid = simplexGrid n := by
    ext i x
    fin_cases i <;>
      simp [dtSubgrid_blocks_zero, dtSubgrid_blocks_one, simplexGrid_blocks, n] <;> omega
  let P := GeomHPolytope.prodSimplex n
  have hP : P.IsCompactSimpleHPolytope := GeomHPolytope.isCompactSimpleHPolytope_prodSimplex n hn
  let φ := CombPolytope.CombEquiv.refl (prodSimplexCombPolytope n)
  let c : Fin (∑ i : Fin 2, n i) → ℝ := (GeomHPolytope.prodSimplexCoord n).symm fun i ↦
    match i with
    | ⟨0, _⟩ => fun _ ↦ (1 : ℝ)
    | ⟨1, _⟩ => fun j ↦ if j.1 = 0 then (2 : ℝ) else 5
  let pt (x : (simplexGrid n).verts) : Fin (∑ i : Fin 2, n i) → ℝ :=
    (GeomHPolytope.prodSimplexCoord n).symm fun i j ↦ if x.1 i = j.1 then (1 : ℝ) else 0
  have hpt_face : ∀ x : (simplexGrid n).verts, pt x ∈ P.faceSet (prodSimplexVertexFacets n x) := by
    intro x
    refine GeomHPolytope.mem_faceSet_iff.mpr
      ⟨GeomHPolytope.mem_carrier_iff.mpr fun ⟨i, r⟩ ↦ ?_, fun ⟨i, r⟩ hf ↦ ?_⟩
    · rw [GeomHPolytope.prodSimplex_dotProduct, GeomHPolytope.prodSimplex_bound,
        (GeomHPolytope.prodSimplexCoord n).apply_symm_apply]
      cases r using Fin.lastCases with
      | last =>
        simp only [GeomHPolytope.stdSimplex_normal_last, GeomHPolytope.stdSimplex_bound_last,
          dotProduct, one_mul]
        by_cases hlt : x.1 i < n i
        · have heq1 : (∑ j : Fin (n i), if x.1 i = j.1 then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨x.1 i, hlt⟩]
            · simp
            · intro j _ hne; have : x.1 i ≠ j.1 := fun h ↦ hne (Fin.ext h.symm); simp [this]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          linarith
        · have heq0 : (∑ j : Fin (n i), if x.1 i = j.1 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hne : x.1 i ≠ j.1 := by omega
              simp [hne]
          linarith
      | cast j =>
        simp only [GeomHPolytope.stdSimplex_normal_castSucc,
          GeomHPolytope.stdSimplex_bound_castSucc,
          dotProduct, Pi.neg_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]; split_ifs <;> norm_num
        · intro b _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [GeomHPolytope.prodSimplex_dotProduct, GeomHPolytope.prodSimplex_bound,
        (GeomHPolytope.prodSimplexCoord n).apply_symm_apply]
      have hne_val : r.1 ≠ x.1 i := (Finset.mem_filter.mp hf).2
      cases r using Fin.lastCases with
      | last =>
        simp only [GeomHPolytope.stdSimplex_normal_last, GeomHPolytope.stdSimplex_bound_last,
          dotProduct, one_mul]
        have hlt_x : x.1 i < n i + 1 :=
          Finset.mem_range.mp (simplexGrid_blocks n i ▸ Subgrid.mem_verts.mp x.2 i)
        have hlt : x.1 i < n i := by simp only [Fin.val_last] at hne_val; omega
        rw [Finset.sum_eq_single ⟨x.1 i, hlt⟩]
        · simp
        · intro j _ hne; have : x.1 i ≠ j.1 := fun h ↦ hne (Fin.ext h.symm); simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      | cast j =>
        simp only [GeomHPolytope.stdSimplex_normal_castSucc,
          GeomHPolytope.stdSimplex_bound_castSucc,
          dotProduct, Pi.neg_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single j]
        · simp only [Fin.val_castSucc] at hne_val; simp [hne_val.symm]
        · intro b _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
  have hve_eq : ∀ x : (simplexGrid n).verts, (prodSimplexVertexEquiv n hn x).1 = pt x := fun x ↦ by
    obtain ⟨hptv, hptact⟩ :=
      hP.mem_vertices_of_card_eq (hpt_face x) (card_prodSimplexVertexFacets n x)
    have hact_ve : P.activeFacets (prodSimplexVertexEquiv n hn x).1 =
        prodSimplexVertexFacets n x :=
      congrArg Subtype.val ((vertexActiveEquiv hP).apply_symm_apply _)
    have hEq_v : prodSimplexVertexEquiv n hn x = ⟨pt x, hptv⟩ :=
      (vertexActiveEquiv hP).injective (Subtype.ext (hact_ve.trans hptact.symm))
    exact congrArg Subtype.val hEq_v
  have hc_pt : ∀ x : (simplexGrid n).verts, c ⬝ᵥ pt x =
      (if x.1 0 = 0 then (1 : ℝ) else 0) + 2 * (if x.1 1 = 0 then 1 else 0) +
        5 * (if x.1 1 = 1 then 1 else 0) := fun x ↦ by
    rw [dotProduct]
    rw [← Fintype.sum_equiv finSigmaFinEquiv
      (fun p : (i : Fin 2) × Fin (n i) ↦ c (finSigmaFinEquiv p) * pt x (finSigmaFinEquiv p))
      (fun k ↦ c k * pt x k) (fun _ ↦ rfl)]
    simp only [Fintype.sum_sigma, Fin.sum_univ_two]
    have hc_app : ∀ i j, c (finSigmaFinEquiv ⟨i, j⟩) =
        GeomHPolytope.prodSimplexCoord n c i j := fun i j ↦
      (GeomHPolytope.prodSimplexCoord_apply n c i j).symm
    have hpt_app : ∀ i j, pt x (finSigmaFinEquiv ⟨i, j⟩) =
        GeomHPolytope.prodSimplexCoord n (pt x) i j := fun i j ↦
      (GeomHPolytope.prodSimplexCoord_apply n (pt x) i j).symm
    simp only [hc_app, hpt_app, c, pt, (GeomHPolytope.prodSimplexCoord n).apply_symm_apply]
    have h0 : (∑ j : Fin (n 0), (1 : ℝ) * (if x.1 0 = j.1 then (1 : ℝ) else 0)) =
        if x.1 0 = 0 then (1 : ℝ) else 0 := by
      change (∑ j : Fin 1, (1 : ℝ) * (if x.1 0 = j.1 then (1 : ℝ) else 0)) = _
      simp
    have h1 : (∑ j : Fin (n 1), (if j.1 = 0 then (2 : ℝ) else 5) *
        (if x.1 1 = j.1 then (1 : ℝ) else 0)) =
        2 * (if x.1 1 = 0 then (1 : ℝ) else 0) + 5 * (if x.1 1 = 1 then (1 : ℝ) else 0) := by
      change (∑ j : Fin 2, (if j.1 = 0 then (2 : ℝ) else 5) *
        (if x.1 1 = j.1 then (1 : ℝ) else 0)) = _
      rw [Fin.sum_univ_two]; simp
    rw [h0, h1, add_assoc]
  have hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1 := fun u v huv ↦ by
    let x := (prodSimplexVertexEquiv n hn).symm u
    let y := (prodSimplexVertexEquiv n hn).symm v
    have hxy : x ≠ y := fun hEq ↦ huv ((prodSimplexVertexEquiv n hn).symm.injective hEq)
    have hu_eq : u.1 = pt x := by
      have h1 := hve_eq x
      change ((prodSimplexVertexEquiv n hn) ((prodSimplexVertexEquiv n hn).symm u)).1 = pt x at h1
      rwa [(prodSimplexVertexEquiv n hn).apply_symm_apply] at h1
    have hv_eq : v.1 = pt y := by
      have h1 := hve_eq y
      change ((prodSimplexVertexEquiv n hn) ((prodSimplexVertexEquiv n hn).symm v)).1 = pt y at h1
      rwa [(prodSimplexVertexEquiv n hn).apply_symm_apply] at h1
    rw [hu_eq, hv_eq, hc_pt x, hc_pt y]
    have hx0 : x.1 0 = 0 ∨ x.1 0 = 1 := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp x.2 0)
      dsimp [n] at this; omega
    have hy0 : y.1 0 = 0 ∨ y.1 0 = 1 := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp y.2 0)
      dsimp [n] at this; omega
    have hx1 : x.1 1 = 0 ∨ x.1 1 = 1 ∨ x.1 1 = 2 := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp x.2 1)
      dsimp [n] at this; omega
    have hy1 : y.1 1 = 0 ∨ y.1 1 = 1 ∨ y.1 1 = 2 := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp y.2 1)
      dsimp [n] at this; omega
    have hcoord : x.1 0 ≠ y.1 0 ∨ x.1 1 ≠ y.1 1 := by
      by_contra! hall
      exact hxy (Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2]))
    rcases hx0 with h1 | h1 <;> rcases hx1 with h2 | h2 | h2 <;>
      rcases hy0 with h3 | h3 <;> rcases hy1 with h4 | h4 | h4 <;>
      simp_all <;> norm_num
  exact ⟨realizedGridOrientation n hn hP φ c hc,
    n, hn, _, inferInstance, inferInstance, _, P, hP, φ, c, hc,
    hgrid ▸ IsGridIso.refl (realizedGridOrientation n hn hP φ c hc) (simplexGrid n)⟩


end Papers.arxiv_2604_04097
