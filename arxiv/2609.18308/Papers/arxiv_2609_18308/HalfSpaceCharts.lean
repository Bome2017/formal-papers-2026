module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.DegreeReflection
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.ContinuousOn
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Half-Space Boundary Charts and Interior Open Embeddings

This module isolates the chart-invariance and interior open-embedding lemmas for topological
manifolds modeled on `EuclideanHalfSpace (m + 1)` (without assuming smoothness of transition
maps), used in the proof of Prokhorova's covering theorem.

## Main declarations

- `Papers.arxiv_2609_18308.mem_boundary_euclideanHalfSpace_iff_of_chart`: boundary points in any
  `EuclideanHalfSpace (m + 1)` chart are characterized by vanishing zeroth coordinate.
- `Papers.arxiv_2609_18308.isOpen_compl_boundary_euclideanHalfSpace`: the manifold interior is
  open.
- `Papers.arxiv_2609_18308.isOpenEmbedding_of_euc_openEmbedding`,
  `Papers.arxiv_2609_18308.exists_openEmbedding_of_interior`,
  `Papers.arxiv_2609_18308.notMem_boundary_of_exists_openEmbedding`: local interior open
  embeddings and interior preservation.

## Source correspondence

Corresponds to the chart-level topological manifold boundary and interior arguments in Section 2,
Theorem (`\label{thm: Prokhorova}`, lines 145–154) of
`cas-sc-sample.tex` (`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Filter Metric Module Set TopologicalSpace Topology
open scoped Manifold

/-- In any topological manifold modeled on `EuclideanHalfSpace (m + 1)` (without smoothness on the
atlas), every chart around `z` reads boundary membership by vanishing zeroth coordinate. -/
theorem mem_boundary_euclideanHalfSpace_iff_of_chart {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1))) {z : M} (hz : z ∈ e.source) :
    z ∈ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary M ↔ (e z).1 0 = 0 := by
  let ez := chartAt (EuclideanHalfSpace (m + 1)) z
  have hbdry_z : z ∈ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary M ↔
      (ez z).1 0 = 0 := by
    rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (ez z).1 0 ↔ (ez z).1 0 = 0
    exact eq_comm
  rw [hbdry_z]
  have hpos_iff : 0 < (e z).1 0 ↔ 0 < (ez z).1 0 := by
    have hdir : ∀ (e₁ e₂ : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1))),
        z ∈ e₁.source → z ∈ e₂.source → 0 < (e₁ z).1 0 → 0 < (e₂ z).1 0 := by
      intro e₁ e₂ hz₁ hz₂ hpos
      let φ := e₁.symm.trans e₂
      obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp φ.open_source
      let V : Set (Euc (m + 1)) := O ∩ {u : Euc (m + 1) | 0 < u 0}
      have hV_open : IsOpen V :=
        hO_open.inter (isOpen_lt continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0))
      have he₁_src : e₁ z ∈ φ.source :=
        ⟨e₁.map_source hz₁, show e₁.symm (e₁ z) ∈ e₂.source by rwa [e₁.left_inv hz₁]⟩
      have he₁_O : (e₁ z).1 ∈ O := by
        change e₁ z ∈ Subtype.val ⁻¹' O
        rwa [hO_eq]
      have he₁_V : (e₁ z).1 ∈ V := ⟨he₁_O, hpos⟩
      let hfun : Euc (m + 1) → Euc (m + 1) := fun u ↦
        if hu : 0 ≤ u 0 then (φ ⟨u, hu⟩).1 else 0
      have hcont : ContinuousOn hfun V := by
        have hV_sub_H : ∀ u ∈ V, 0 ≤ u 0 := fun _ hu ↦ le_of_lt hu.2
        let j : V → EuclideanHalfSpace (m + 1) := fun u ↦ ⟨u.1, hV_sub_H u.1 u.2⟩
        have hj_cont : Continuous j := continuous_subtype_val.subtype_mk _
        have hj_mem : ∀ u : V, j u ∈ φ.source := fun u ↦ hO_eq ▸ u.2.1
        have hcomp : Continuous fun u : V ↦ (φ (j u)).1 :=
          continuous_subtype_val.comp (φ.continuousOn.comp_continuous hj_cont hj_mem)
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcomp.congr fun u ↦ ?_
        dsimp only [Set.domRestrict_apply, hfun, j]
        rw [dite_eq_left (hV_sub_H u.1 u.2)]
      have hinj : Set.InjOn hfun V := by
        intro u hu v hv heq
        have hu0 : 0 ≤ u 0 := le_of_lt hu.2
        have hv0 : 0 ≤ v 0 := le_of_lt hv.2
        have hu_src : (⟨u, hu0⟩ : EuclideanHalfSpace (m + 1)) ∈ φ.source := hO_eq ▸ hu.1
        have hv_src : (⟨v, hv0⟩ : EuclideanHalfSpace (m + 1)) ∈ φ.source := hO_eq ▸ hv.1
        have h1 : hfun u = (φ ⟨u, hu0⟩).1 := dite_eq_left hu0
        have h2 : hfun v = (φ ⟨v, hv0⟩).1 := dite_eq_left hv0
        have hφ_eq : φ ⟨u, hu0⟩ = φ ⟨v, hv0⟩ := Subtype.ext (h1.symm.trans (heq.trans h2))
        exact congrArg Subtype.val (φ.injOn hu_src hv_src hφ_eq)
      have himg_open : IsOpen (hfun '' V) :=
        hV_open.image_of_continuousOn_of_injOn (E := Euc (m + 1)) (F := Euc (m + 1))
          hcont hinj rfl
      have himg_sub : hfun '' V ⊆ {w : Euc (m + 1) | 0 ≤ w 0} := by
        rintro _ ⟨u, hu, rfl⟩
        have hu0 : 0 ≤ u 0 := le_of_lt hu.2
        dsimp only [hfun]
        rw [dite_eq_left hu0]
        exact (φ ⟨u, hu0⟩).2
      have hval_mem : (e₂ z).1 ∈ hfun '' V := by
        refine ⟨(e₁ z).1, he₁_V, ?_⟩
        dsimp only [hfun]
        rw [dite_eq_left hpos.le, Subtype.coe_eta]
        change (e₂ (e₁.symm (e₁ z))).1 = (e₂ z).1
        rw [e₁.left_inv hz₁]
      have hint_sub : interior {w : Euc (m + 1) | 0 ≤ w 0} = {w : Euc (m + 1) | 0 < w 0} := by
        rw [← range_modelWithCornersEuclideanHalfSpace (m + 1),
          interior_range_modelWithCornersEuclideanHalfSpace]
      have hmem_int := interior_maximal himg_sub himg_open hval_mem
      rwa [hint_sub] at hmem_int
    exact ⟨hdir e ez hz (mem_chart_source _ z), hdir ez e (mem_chart_source _ z) hz⟩
  have he1 : 0 ≤ (e z).1 0 := (e z).2
  have he2 : 0 ≤ (ez z).1 0 := (ez z).2
  constructor <;> intro h
  · by_contra hne
    have hpos := hpos_iff.mp (lt_of_le_of_ne he1 (Ne.symm hne))
    exact hpos.ne' h
  · by_contra hne
    have hpos := hpos_iff.mpr (lt_of_le_of_ne he2 (Ne.symm hne))
    exact hpos.ne' h

/-- In any topological manifold modeled on `EuclideanHalfSpace (m + 1)`, the complement of the
boundary is open. -/
theorem isOpen_compl_boundary_euclideanHalfSpace {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] :
    IsOpen (Set.univ \ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let e := chartAt (EuclideanHalfSpace (m + 1)) x
  have hx_src : x ∈ e.source := mem_chart_source _ x
  have hx_pos : 0 < (e x).1 0 := by
    have hge : 0 ≤ (e x).1 0 := (e x).2
    have hne : (e x).1 0 ≠ 0 := fun h0 ↦
      hx.2 ((mem_boundary_euclideanHalfSpace_iff_of_chart e hx_src).mpr h0)
    exact lt_of_le_of_ne hge hne.symm
  let U := e.source ∩ e ⁻¹' {y : EuclideanHalfSpace (m + 1) | 0 < y.1 0}
  have hU_open : IsOpen U :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0).comp continuous_subtype_val))
  refine Filter.mem_of_superset (hU_open.mem_nhds ⟨hx_src, hx_pos⟩) fun z hz ↦ ?_
  refine ⟨Set.mem_univ z, fun hz_bdry ↦ ?_⟩
  have h0 := (mem_boundary_euclideanHalfSpace_iff_of_chart e hz.1).mp hz_bdry
  exact hz.2.ne' h0

/-- Lift an open embedding of a Euclidean chart model `G : B → Euc (m + 1)` back to an open
embedding of `f : X → Y` on a manifold neighborhood of `x`. -/
theorem isOpenEmbedding_of_euc_openEmbedding {m : ℕ}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_cont : Continuous f)
    (eX : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)))
    (eY : OpenPartialHomeomorph Y (EuclideanHalfSpace (m + 1)))
    {x : X} (hxX : x ∈ eX.source) (hfxY : f x ∈ eY.source)
    {B : Set (Euc (m + 1))} (hB_open : IsOpen B) (hxB : (eX x).1 ∈ B)
    {G : Euc (m + 1) → Euc (m + 1)} (hG_emb : IsOpenEmbedding (B.domRestrict G))
    (hB_tgt : ∀ u ∈ B, ∀ hu : 0 ≤ u 0, (⟨u, hu⟩ : EuclideanHalfSpace (m + 1)) ∈ eX.target ∧
      f (eX.symm ⟨u, hu⟩) ∈ eY.source ∧ (eY (f (eX.symm ⟨u, hu⟩))).1 = G u)
    (hG_half : ∀ u ∈ B, 0 ≤ G u 0 → 0 ≤ u 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding (U.domRestrict f) := by
  obtain ⟨O_Y, hO_Y_open, hO_Y_eq⟩ := isOpen_induced_iff.mp eY.open_target
  have hG_img_open : IsOpen (G '' B) := by
    rw [← Set.range_domRestrict G B]
    exact hG_emb.isOpen_range
  let V_Euc : Set (Euc (m + 1)) := (G '' B) ∩ O_Y
  have hV_Euc_open : IsOpen V_Euc := hG_img_open.inter hO_Y_open
  let B' : Set (Euc (m + 1)) := B ∩ G ⁻¹' V_Euc
  have hB'_open : IsOpen B' := by
    have hpre_eq : Subtype.val '' ((B.domRestrict G) ⁻¹' V_Euc) = B' := by
      ext u
      simp [B', and_comm]
    rw [← hpre_eq]
    exact hB_open.isOpenMap_subtype_val _ (hV_Euc_open.preimage hG_emb.continuous)
  have hx_tgt := hB_tgt (eX x).1 hxB (eX x).2
  have hG_x : G (eX x).1 = (eY (f x)).1 := by
    have heq : eX.symm ⟨(eX x).1, (eX x).2⟩ = x := by
      rw [Subtype.coe_eta]
      exact eX.left_inv hxX
    rw [← hx_tgt.2.2, heq]
  have hxB' : (eX x).1 ∈ B' := by
    refine ⟨hxB, ⟨(eX x).1, hxB, rfl⟩, ?_⟩
    rw [hG_x]
    change (eY (f x)) ∈ Subtype.val ⁻¹' O_Y
    rw [hO_Y_eq]
    exact eY.map_source hfxY
  let U' : Set X := eX.source ∩ eX ⁻¹' (Subtype.val ⁻¹' B')
  let V' : Set Y := eY.source ∩ eY ⁻¹' (Subtype.val ⁻¹' V_Euc)
  have hU'_open : IsOpen U' :=
    eX.isOpen_inter_preimage (hB'_open.preimage continuous_subtype_val)
  have hV'_open : IsOpen V' :=
    eY.isOpen_inter_preimage (hV_Euc_open.preimage continuous_subtype_val)
  have hxU' : x ∈ U' := ⟨hxX, hxB'⟩
  have hmaps_UV : ∀ z ∈ U', f z ∈ V' := by
    intro z hz
    have hzt := hB_tgt (eX z).1 hz.2.1 (eX z).2
    have hleft : eX.symm ⟨(eX z).1, (eX z).2⟩ = z := by
      rw [Subtype.coe_eta]
      exact eX.left_inv hz.1
    have hfz_src : f z ∈ eY.source := hleft ▸ hzt.2.1
    have hfz_val : (eY (f z)).1 = G (eX z).1 := by
      rw [← hzt.2.2, hleft]
    refine ⟨hfz_src, ?_⟩
    change (eY (f z)).1 ∈ V_Euc
    rw [hfz_val]
    exact hz.2.2
  have : Nonempty B := ⟨⟨(eX x).1, hxB⟩⟩
  let eG := hG_emb.toOpenPartialHomeomorph (B.domRestrict G)
  have hV_sub_range : V_Euc ⊆ Set.range (B.domRestrict G) := by
    rw [Set.range_domRestrict]
    exact inter_subset_left
  let invVal : V' → EuclideanHalfSpace (m + 1) := fun y ↦
    let u := eG.symm (eY y.1).1
    have hu_eq : G u.1 = (eY y.1).1 :=
      eG.right_inv (by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact hV_sub_range y.2.2)
    have hu0 : 0 ≤ u.1 0 := hG_half u.1 u.2 (by rw [hu_eq]; exact (eY y.1).2)
    ⟨u.1, hu0⟩
  have hinvVal_tgt : ∀ y : V', invVal y ∈ eX.target := fun y ↦
    let u := eG.symm (eY y.1).1
    have hu_eq : G u.1 = (eY y.1).1 :=
      eG.right_inv (by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact hV_sub_range y.2.2)
    (hB_tgt u.1 u.2 (hG_half u.1 u.2 (by rw [hu_eq]; exact (eY y.1).2))).1
  have hinv_mem : ∀ y : V', eX.symm (invVal y) ∈ U' := by
    intro y
    refine ⟨eX.map_target (hinvVal_tgt y), ?_⟩
    have heX_eq : (eX (eX.symm (invVal y))).1 = (invVal y).1 := by
      rw [eX.right_inv (hinvVal_tgt y)]
    let u := eG.symm (eY y.1).1
    have hu_eq : G u.1 = (eY y.1).1 :=
      eG.right_inv (by
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact hV_sub_range y.2.2)
    change (eX (eX.symm (invVal y))).1 ∈ B'
    rw [heX_eq]
    refine ⟨u.2, ?_⟩
    change G u.1 ∈ V_Euc
    rw [hu_eq]
    exact y.2.2
  have hinvVal_cont : Continuous invVal := by
    have h_eY_cont : Continuous (fun y : V' ↦ (eY y.1).1) :=
      continuous_subtype_val.comp (eY.continuousOn.comp_continuous continuous_subtype_val
        fun y ↦ y.2.1)
    have h_eG_cont : Continuous (fun y : V' ↦ eG.symm (eY y.1).1) := by
      refine eG.continuousOn_symm.comp_continuous h_eY_cont fun y ↦ ?_
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hV_sub_range y.2.2
    exact (continuous_subtype_val.comp h_eG_cont).subtype_mk _
  let φ : U' ≃ₜ V' :=
    { toFun := fun z ↦ ⟨f z.1, hmaps_UV z.1 z.2⟩
      invFun := fun y ↦ ⟨eX.symm (invVal y), hinv_mem y⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hzt := hB_tgt (eX z.1).1 z.2.2.1 (eX z.1).2
        have hleft : eX.symm ⟨(eX z.1).1, (eX z.1).2⟩ = z.1 := by
          rw [Subtype.coe_eta]
          exact eX.left_inv z.2.1
        have hfz_val : (eY (f z.1)).1 = (B.domRestrict G) ⟨(eX z.1).1, z.2.2.1⟩ := by
          change (eY (f z.1)).1 = G (eX z.1).1
          rw [← hzt.2.2, hleft]
        have hu_eq : eG.symm (eY (f z.1)).1 = ⟨(eX z.1).1, z.2.2.1⟩ := by
          rw [hfz_val]
          exact eG.left_inv (by
            rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
            exact Set.mem_univ (⟨(eX z.1).1, z.2.2.1⟩ : B))
        have hinv_eq : invVal ⟨f z.1, hmaps_UV z.1 z.2⟩ = eX z.1 := by
          apply Subtype.ext
          change (eG.symm (eY (f z.1)).1).1 = (eX z.1).1
          rw [hu_eq]
        change eX.symm (invVal ⟨f z.1, hmaps_UV z.1 z.2⟩) = z.1
        rw [hinv_eq, eX.left_inv z.2.1]
      right_inv := fun y ↦ by
        apply Subtype.ext
        let u := eG.symm (eY y.1).1
        have hu_eq : G u.1 = (eY y.1).1 :=
          eG.right_inv (by
            rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
            exact hV_sub_range y.2.2)
        have hu0 : 0 ≤ u.1 0 := hG_half u.1 u.2 (by rw [hu_eq]; exact (eY y.1).2)
        have hzt := hB_tgt u.1 u.2 hu0
        have heY_eq : eY (f (eX.symm (invVal y))) = eY y.1 := by
          apply Subtype.ext
          change (eY (f (eX.symm ⟨u.1, hu0⟩))).1 = (eY y.1).1
          rw [hzt.2.2, hu_eq]
        exact eY.injOn hzt.2.1 y.2.1 heY_eq
      continuous_toFun := (hf_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (eX.continuousOn_symm.comp_continuous hinvVal_cont hinvVal_tgt).subtype_mk _ }
  have hcomp : U'.domRestrict f = Subtype.val ∘ φ := rfl
  refine ⟨U', hU'_open, hxU', ?_⟩
  rw [hcomp]
  exact hV'_open.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding

/-- A continuous map locally injective on the interior `X \ ∂X` of a `EuclideanHalfSpace (m + 1)`
manifold restricts to an open embedding around each interior point. -/
theorem exists_openEmbedding_of_interior {m : ℕ}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) Y]
    {f : X → Y} (hf_cont : Continuous f)
    (hf_inj_int : IsLocallyInjective
      ((Set.univ \ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X).domRestrict f))
    {x : X} (hx_nint : x ∉ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding (U.domRestrict f) := by
  let bdryX := (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X
  let intX : Set X := Set.univ \ bdryX
  let eX := chartAt (EuclideanHalfSpace (m + 1)) x
  let eY := chartAt (EuclideanHalfSpace (m + 1)) (f x)
  have hxX : x ∈ eX.source := mem_chart_source _ x
  have hfxY : f x ∈ eY.source := mem_chart_source _ (f x)
  have hx_pos : 0 < (eX x).1 0 := by
    have hge : 0 ≤ (eX x).1 0 := (eX x).2
    have hne : (eX x).1 0 ≠ 0 := fun h0 ↦
      hx_nint ((mem_boundary_euclideanHalfSpace_iff_of_chart eX hxX).mpr h0)
    exact lt_of_le_of_ne hge hne.symm
  have hx_int : x ∈ intX := ⟨Set.mem_univ x, hx_nint⟩
  obtain ⟨W₀_sub, hW₀_open, hxW₀, hW₀_inj⟩ := hf_inj_int ⟨x, hx_int⟩
  obtain ⟨W₀, hW₀_amb, hW₀_eq⟩ := isOpen_induced_iff.mp hW₀_open
  have hx_W₀ : x ∈ W₀ := by
    change (⟨x, hx_int⟩ : intX) ∈ Subtype.val ⁻¹' W₀
    rwa [hW₀_eq]
  let W : Set X := W₀ ∩ intX
  have hW_open : IsOpen W := hW₀_amb.inter isOpen_compl_boundary_euclideanHalfSpace
  have hxW : x ∈ W := ⟨hx_W₀, hx_int⟩
  have hW_inj : Set.InjOn f W := by
    intro a ha b hb hab
    have ha_sub : (⟨a, ha.2⟩ : intX) ∈ W₀_sub := hW₀_eq ▸ ha.1
    have hb_sub : (⟨b, hb.2⟩ : intX) ∈ W₀_sub := hW₀_eq ▸ hb.1
    exact congrArg Subtype.val (hW₀_inj ha_sub hb_sub hab)
  let T : Set (EuclideanHalfSpace (m + 1)) := eX.target ∩ eX.symm ⁻¹' (W ∩ f ⁻¹' eY.source)
  have hT_open : IsOpen T :=
    eX.isOpen_inter_preimage_symm (hW_open.inter (eY.open_source.preimage hf_cont))
  have hxT : eX x ∈ T :=
    ⟨eX.map_source hxX, show eX.symm (eX x) ∈ W ∩ f ⁻¹' eY.source by
      rw [eX.left_inv hxX]; exact ⟨hxW, hfxY⟩⟩
  obtain ⟨O_X, hO_X_open, hO_X_eq⟩ := isOpen_induced_iff.mp hT_open
  let O : Set (Euc (m + 1)) := O_X ∩ {u : Euc (m + 1) | 0 < u 0}
  have hO_open : IsOpen O :=
    hO_X_open.inter (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0))
  have hxO : (eX x).1 ∈ O := by
    refine ⟨?_, hx_pos⟩
    change eX x ∈ Subtype.val ⁻¹' O_X
    rwa [hO_X_eq]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO_open (eX x).1 hxO
  let B : Set (Euc (m + 1)) := Metric.ball (eX x).1 r
  let G : Euc (m + 1) → Euc (m + 1) := fun u ↦
    if hu : 0 ≤ u 0 then (eY (f (eX.symm ⟨u, hu⟩))).1 else 0
  have hB_tgt : ∀ u ∈ B, ∀ hu : 0 ≤ u 0, (⟨u, hu⟩ : EuclideanHalfSpace (m + 1)) ∈ eX.target ∧
      f (eX.symm ⟨u, hu⟩) ∈ eY.source ∧ (eY (f (eX.symm ⟨u, hu⟩))).1 = G u := by
    intro u hu hu_ge
    have hu_T : (⟨u, hu_ge⟩ : EuclideanHalfSpace (m + 1)) ∈ T := hO_X_eq ▸ (hr_sub hu).1
    have hG_eq : G u = (eY (f (eX.symm ⟨u, hu_ge⟩))).1 := dite_eq_left hu_ge
    exact ⟨hu_T.1, hu_T.2.2, hG_eq.symm⟩
  have hG_cont : ContinuousOn G B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : B → EuclideanHalfSpace (m + 1) := fun u ↦ ⟨u.1, (hr_sub u.2).2.le⟩
    have hj_cont : Continuous j := continuous_subtype_val.subtype_mk _
    have hj_tgt : ∀ u : B, j u ∈ eX.target := fun u ↦ (hB_tgt u.1 u.2 (hr_sub u.2).2.le).1
    have hcomp : Continuous fun u : B ↦ (eY (f (eX.symm (j u)))).1 :=
      continuous_subtype_val.comp (eY.continuousOn.comp_continuous
        (hf_cont.comp (eX.continuousOn_symm.comp_continuous hj_cont hj_tgt))
        fun u ↦ (hB_tgt u.1 u.2 (hr_sub u.2).2.le).2.1)
    exact hcomp.congr fun u ↦ by
      dsimp only [Set.domRestrict_apply, G, j]
      have hu0 : 0 ≤ u.1 0 := le_of_lt (show 0 < u.1 0 from (hr_sub u.2).2)
      rw [dite_eq_left hu0]
  have hG_inj : Set.InjOn G B := by
    intro u hu v hv heq
    have hu0 : 0 ≤ u 0 := (hr_sub hu).2.le
    have hv0 : 0 ≤ v 0 := (hr_sub hv).2.le
    have huT : (⟨u, hu0⟩ : EuclideanHalfSpace (m + 1)) ∈ T := hO_X_eq ▸ (hr_sub hu).1
    have hvT : (⟨v, hv0⟩ : EuclideanHalfSpace (m + 1)) ∈ T := hO_X_eq ▸ (hr_sub hv).1
    dsimp only [G] at heq
    rw [dite_eq_left hu0, dite_eq_left hv0] at heq
    have heY_eq : eY (f (eX.symm ⟨u, hu0⟩)) = eY (f (eX.symm ⟨v, hv0⟩)) := Subtype.ext heq
    have hf_eq : f (eX.symm ⟨u, hu0⟩) = f (eX.symm ⟨v, hv0⟩) :=
      eY.injOn huT.2.2 hvT.2.2 heY_eq
    have hx_eq : eX.symm ⟨u, hu0⟩ = eX.symm ⟨v, hv0⟩ := hW_inj huT.2.1 hvT.2.1 hf_eq
    have hp_eq : (⟨u, hu0⟩ : EuclideanHalfSpace (m + 1)) = ⟨v, hv0⟩ :=
      eX.symm.injOn huT.1 hvT.1 hx_eq
    exact congrArg Subtype.val hp_eq
  have hG_emb : IsOpenEmbedding (B.domRestrict G) :=
    Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      (E := Euc (m + 1)) (F := Euc (m + 1)) hG_cont hG_inj rfl
  exact isOpenEmbedding_of_euc_openEmbedding hf_cont eX eY hxX hfxY Metric.isOpen_ball
    (Metric.mem_ball_self hr_pos) hG_emb hB_tgt (fun _ hu _ ↦ (hr_sub hu).2.le)

/-- By Invariance of Domain, if `f` restricts to an open embedding around an interior point `z`,
then `f z` lies in the interior `Y \ ∂Y`. -/
theorem notMem_boundary_of_exists_openEmbedding {m : ℕ}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) Y]
    {f : X → Y} (hf_cont : Continuous f) {z : X}
    (hz_nint : z ∉ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X)
    (hemb : ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ IsOpenEmbedding (U.domRestrict f)) :
    f z ∉ (modelWithCornersEuclideanHalfSpace (m + 1)).boundary Y := by
  obtain ⟨U, hU_open, hzU, hU_emb⟩ := hemb
  let bdryX := (modelWithCornersEuclideanHalfSpace (m + 1)).boundary X
  let eX := chartAt (EuclideanHalfSpace (m + 1)) z
  let eY := chartAt (EuclideanHalfSpace (m + 1)) (f z)
  have hzX : z ∈ eX.source := mem_chart_source _ z
  have hfxY : f z ∈ eY.source := mem_chart_source _ (f z)
  let S : Set X := U ∩ eX.source ∩ f ⁻¹' eY.source ∩ (Set.univ \ bdryX)
  have hS_open : IsOpen S :=
    ((hU_open.inter eX.open_source).inter (eY.open_source.preimage hf_cont)).inter
      isOpen_compl_boundary_euclideanHalfSpace
  have hzS : z ∈ S := ⟨⟨⟨hzU, hzX⟩, hfxY⟩, Set.mem_univ z, hz_nint⟩
  have hS_sub_src : S ⊆ eX.source := fun _ h ↦ h.1.1.2
  have himg_open : IsOpen (eX '' S) := eX.isOpen_image_of_subset_source hS_open hS_sub_src
  obtain ⟨A, hA_open, hA_eq⟩ := isOpen_induced_iff.mp himg_open
  let O : Set (Euc (m + 1)) := A ∩ {u : Euc (m + 1) | 0 < u 0}
  have hO_open : IsOpen O :=
    hA_open.inter (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0))
  have hO_mem : ∀ u ∈ O, ∀ hu : 0 ≤ u 0,
      (⟨u, hu⟩ : EuclideanHalfSpace (m + 1)) ∈ eX '' S := fun u hu _hu_ge ↦ by
    rw [← hA_eq]
    exact hu.1
  let hfun : Euc (m + 1) → Euc (m + 1) := fun u ↦
    if hu : 0 ≤ u 0 then (eY (f (eX.symm ⟨u, hu⟩))).1 else 0
  have hh_cont : ContinuousOn hfun O := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : O → EuclideanHalfSpace (m + 1) := fun u ↦ ⟨u.1, (u.2.2 : 0 < u.1 0).le⟩
    have hj_cont : Continuous j := continuous_subtype_val.subtype_mk _
    have hj_tgt : ∀ u : O, j u ∈ eX.target := fun u ↦ by
      obtain ⟨w, hwS, hwe⟩ := hO_mem u.1 u.2 (u.2.2 : 0 < u.1 0).le
      dsimp only [j]
      rw [← hwe]
      exact eX.map_source hwS.1.1.2
    have hcomp : Continuous fun u : O ↦ (eY (f (eX.symm (j u)))).1 := by
      refine continuous_subtype_val.comp (eY.continuousOn.comp_continuous
        (hf_cont.comp (eX.continuousOn_symm.comp_continuous hj_cont hj_tgt)) fun u ↦ ?_)
      obtain ⟨w, hwS, hwe⟩ := hO_mem u.1 u.2 (u.2.2 : 0 < u.1 0).le
      dsimp only [j]
      rw [← hwe, eX.left_inv hwS.1.1.2]
      exact hwS.1.2
    exact hcomp.congr fun u ↦ by
      dsimp only [Set.domRestrict_apply, hfun, j]
      have hu0 : 0 ≤ u.1 0 := le_of_lt (show 0 < u.1 0 from u.2.2)
      rw [dite_eq_left hu0]
  have hh_inj : Set.InjOn hfun O := by
    intro u hu v hv heq
    have hu0 : 0 < u 0 := hu.2
    have hv0 : 0 < v 0 := hv.2
    dsimp only [hfun] at heq
    rw [dite_eq_left hu0.le, dite_eq_left hv0.le] at heq
    obtain ⟨w₁, hw₁S, hw₁e⟩ := hO_mem u hu hu.2.le
    obtain ⟨w₂, hw₂S, hw₂e⟩ := hO_mem v hv hv.2.le
    have hw₁_tgt : (⟨u, hu.2.le⟩ : EuclideanHalfSpace (m + 1)) ∈ eX.target :=
      hw₁e ▸ eX.map_source hw₁S.1.1.2
    have hw₂_tgt : (⟨v, hv.2.le⟩ : EuclideanHalfSpace (m + 1)) ∈ eX.target :=
      hw₂e ▸ eX.map_source hw₂S.1.1.2
    have hfz₁ : f (eX.symm ⟨u, hu.2.le⟩) ∈ eY.source := by
      rw [← hw₁e, eX.left_inv hw₁S.1.1.2]
      exact hw₁S.1.2
    have hfz₂ : f (eX.symm ⟨v, hv.2.le⟩) ∈ eY.source := by
      rw [← hw₂e, eX.left_inv hw₂S.1.1.2]
      exact hw₂S.1.2
    have hf_eq : f (eX.symm ⟨u, hu.2.le⟩) = f (eX.symm ⟨v, hv.2.le⟩) :=
      eY.injOn hfz₁ hfz₂ (Subtype.ext heq)
    have hx_eq : eX.symm ⟨u, hu.2.le⟩ = eX.symm ⟨v, hv.2.le⟩ := by
      have hw₁_eq : eX.symm ⟨u, hu.2.le⟩ = w₁ := by rw [← hw₁e, eX.left_inv hw₁S.1.1.2]
      have hw₂_eq : eX.symm ⟨v, hv.2.le⟩ = w₂ := by rw [← hw₂e, eX.left_inv hw₂S.1.1.2]
      rw [hw₁_eq, hw₂_eq]
      have hU_eq : U.domRestrict f ⟨w₁, hw₁S.1.1.1⟩ = U.domRestrict f ⟨w₂, hw₂S.1.1.1⟩ := by
        simpa [Set.domRestrict_apply, hw₁_eq, hw₂_eq] using hf_eq
      exact congrArg Subtype.val (hU_emb.injective hU_eq)
    exact congrArg Subtype.val (eX.symm.injOn hw₁_tgt hw₂_tgt hx_eq)
  have h_img_open : IsOpen (hfun '' O) :=
    hO_open.image_of_continuousOn_of_injOn (E := Euc (m + 1)) (F := Euc (m + 1))
      hh_cont hh_inj rfl
  have h_img_sub : hfun '' O ⊆ {w : Euc (m + 1) | 0 ≤ w 0} := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only [hfun]
    rw [dite_eq_left hu.2.le]
    exact (eY _).2
  have hz_pos : 0 < (eX z).1 0 := by
    have hne : (eX z).1 0 ≠ 0 := fun h0 ↦
      hz_nint ((mem_boundary_euclideanHalfSpace_iff_of_chart eX hzX).mpr h0)
    exact lt_of_le_of_ne (eX z).2 hne.symm
  have hzO : (eX z).1 ∈ O := by
    refine ⟨?_, hz_pos⟩
    change eX z ∈ Subtype.val ⁻¹' A
    rw [hA_eq]
    exact ⟨z, hzS, rfl⟩
  have hfz_mem : (eY (f z)).1 ∈ hfun '' O := by
    refine ⟨(eX z).1, hzO, ?_⟩
    dsimp only [hfun]
    rw [dite_eq_left hz_pos.le, Subtype.coe_eta, eX.left_inv hzX]
  have h_mem_int := interior_maximal h_img_sub h_img_open hfz_mem
  rw [interior_halfSpace] at h_mem_int
  intro hbdry_Y
  have h0 := (mem_boundary_euclideanHalfSpace_iff_of_chart eY hfxY).mp hbdry_Y
  exact (h_mem_int : 0 < (eY (f z)).1 0).ne' h0

end Papers.arxiv_2609_18308
