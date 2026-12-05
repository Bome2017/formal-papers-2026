module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.AposterioriEfficiency

/-!
# Face Bubble Helpers and Cell Pairing Bounds

Shared Lagrange face-bubble extensions, simplex facet diameter bounds, cell-level
integration-by-parts identities, and Cauchy–Schwarz pairing bounds for Section 4 efficiency.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section FaceBubbleHelpers

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
/-- Definitional equation for the global diffusion contrast ratio `χ_K = k_{max} / k_{min}`. -/
theorem ReactionDiffusionData.chiK_def (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl

omit [NeZero d] in
/-- Under `IsFaceToFaceMesh`, any point in `T.closedInterior ∩ T'.closedInterior` has zero
barycentric coordinate at every vertex of `T` outside `Set.range T'.points`. -/
theorem barycentricCoord_eq_zero_of_not_mem_range (hface : IsFaceToFaceMesh mesh)
    {T T' : MeshSimplex[d]} (hT : T ∈ mesh) (hT' : T' ∈ mesh)
    {j : Fin (d + 1)} {x : Euc[d]} (hxT : x ∈ T.closedInterior) (hxT' : x ∈ T'.closedInterior)
    (hv : T.points j ∉ Set.range T'.points) :
    barycentricCoord T j x = 0 := by
  have hx_hull : x ∈ convexHull ℝ (Set.range T.points ∩ Set.range T'.points) :=
    (hface hT hT') ▸ ⟨hxT, hxT'⟩
  have hsub : Set.range T.points ∩ Set.range T'.points ⊆
      {y : Euc[d] | barycentricCoord T j y = 0} := by
    rintro y ⟨⟨k, rfl⟩, hy'⟩
    have hkj : k ≠ j := fun h ↦ hv (h ▸ hy')
    simp [barycentricCoord_apply_vertex, hkj.symm]
  have hconv : Convex ℝ {y : Euc[d] | barycentricCoord T j y = 0} := by
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    change barycentricCoord T j (a • y₁ + b • y₂) = 0
    have haff := Finset.univ.map_affineCombination ![y₁, y₂] ![a, b] (by simp [hab])
      (barycentricCoord T j)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab]),
      Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab])] at haff
    change barycentricCoord T j y₁ = 0 at hy₁
    change barycentricCoord T j y₂ = 0 at hy₂
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply, hy₁, hy₂, smul_zero, add_zero] at haff
    exact haff
  exact convexHull_min hsub hconv hx_hull

omit [NeZero d] in
private lemma openSimplexFace_subset_simplexFace' (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    openSimplexFace T i ⊆ simplexFace T i := fun x hx ↦
  ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr
    fun j ↦ if hj : j = i then hj ▸ hx.1.ge else (hx.2 j hj).le, hx.1⟩

private lemma openSimplexFace_nonempty' (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (openSimplexFace T i).Nonempty := by
  refine ⟨crFaceBarycenter T i, ?_, fun j hj ↦ ?_⟩
  · rw [barycentricCoord_apply_crFaceBarycenter, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · rw [barycentricCoord_apply_crFaceBarycenter, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))

omit [NeZero d] in
private lemma simplexFace_eq_convexHull_erase' (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexFace T i = convexHull ℝ (T.points '' (Finset.univ.erase i : Set (Fin (d + 1)))) := by
  apply le_antisymm
  · intro y hy
    have hy_repr := barycentricCoord_repr T y
    have hy_nn := (mem_closedInterior_iff_barycentricCoord_nonneg T y).mp hy.1
    have hy_sum := sum_barycentricCoord T y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy.2, zero_add] at hy_sum
    rw [← hy_repr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hy.2, zero_smul, zero_add]
    have hcm := (Finset.univ.erase i).centerMass_mem_convexHull
      (s := T.points '' (Finset.univ.erase i : Set (Fin (d + 1))))
      (fun j _ ↦ hy_nn j) (by linarith) (z := T.points)
      (fun j hj ↦ ⟨j, hj, rfl⟩)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hy_sum] at hcm
    exact hcm
  · refine convexHull_min ?_
      ((T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _).inter ?_)
    · rintro y ⟨j, hj, rfl⟩
      exact mem_simplexFace_vertex_of_ne T (Finset.mem_erase.mp hj).1
    · intro y₁ hy₁ y₂ hy₂ a b _ _ hab
      change barycentricCoord T i (a • y₁ + b • y₂) = 0
      have haff := Finset.univ.map_affineCombination ![y₁, y₂] ![a, b] (by simp [hab])
        (barycentricCoord T i)
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab]),
        Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab])] at haff
      change barycentricCoord T i y₁ = 0 at hy₁
      change barycentricCoord T i y₂ = 0 at hy₂
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Function.comp_apply, hy₁, hy₂, smul_zero, add_zero] at haff
      exact haff

private lemma exists_simplexFace_eq_of_mem_openSimplexFace'
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {T T' : MeshSimplex[d]} (hT : T ∈ mesh) (hT' : T' ∈ mesh) (hne : T' ≠ T)
    {i : Fin (d + 1)} {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace T i)
    (hx₀' : x₀ ∈ T'.closedInterior) :
    ∃ i' : Fin (d + 1), simplexFace T i = simplexFace T' i' := by
  have hx₀_T : x₀ ∈ T.closedInterior := (openSimplexFace_subset_simplexFace' T i hx₀).1
  have hvert : ∀ j : Fin (d + 1), j ≠ i → T.points j ∈ Set.range T'.points :=
    fun j hj ↦ by
      by_contra hnot
      exact (hx₀.2 j hj).ne'
        (barycentricCoord_eq_zero_of_not_mem_range hface hT hT' hx₀_T hx₀' hnot)
  have hi_not : T.points i ∉ Set.range T'.points := by
    intro hi_mem
    have hsub_range : Set.range T.points ⊆ Set.range T'.points := by
      rintro y ⟨j, rfl⟩
      by_cases hj : j = i
      · exact hj ▸ hi_mem
      · exact hvert j hj
    have hsub_closed : T.closedInterior ⊆ T'.closedInterior := by
      rw [← T.convexHull_eq_closedInterior, ← T'.convexHull_eq_closedInterior]
      exact convexHull_mono hsub_range
    obtain ⟨z, hz⟩ := nonempty_interior_closedInterior T
    exact Set.disjoint_left.mp (hmesh.disjoint_interior hT hT' hne.symm) hz
      (interior_mono hsub_closed hz)
  choose f hf using fun j : {k : Fin (d + 1) // k ≠ i} ↦ hvert j.1 j.2
  have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext <|
    T.independent.injective ((hf a).symm.trans (by rw [hab, hf b]))
  let S : Finset (Fin (d + 1)) := Finset.univ.image f
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ hf_inj]
    change Fintype.card { k : Fin (d + 1) // k ≠ i } = d
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hc1 : Fintype.card { x : Fin (d + 1) // x = i } = 1 := Fintype.card_unique
    omega
  have hS_ne : S ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h; rw [hS_card, Finset.card_fin] at this; omega
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (d + 1), i' ∉ S := by
    by_contra hall; push Not at hall; exact hS_ne (Finset.eq_univ_iff_forall.mpr hall)
  have hi'_not : T'.points i' ∉ Set.range T.points := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · exact hi_not ⟨i', hji ▸ hj.symm⟩
    · exact hi' (Finset.mem_image.mpr ⟨⟨j, hji⟩, Finset.mem_univ _,
        T'.independent.injective ((hf ⟨j, hji⟩).trans hj)⟩)
  have hrange_eq : Set.range T.points ∩ Set.range T'.points =
      T.points '' (Finset.univ.erase i : Set (Fin (d + 1))) := by
    ext y; constructor
    · rintro ⟨⟨j, rfl⟩, hy'⟩
      exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hi_not (h ▸ hy'), Finset.mem_univ _⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hvert j (Finset.mem_erase.mp hj).1⟩
  have hrange_eq' : Set.range T.points ∩ Set.range T'.points =
      T'.points '' (Finset.univ.erase i' : Set (Fin (d + 1))) := by
    ext y; constructor
    · rintro ⟨hy, ⟨k, rfl⟩⟩
      exact ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hi'_not (h ▸ hy), Finset.mem_univ _⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hkS : k ∈ S := by
        have hSc : (Finset.univ.erase i').card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_fin]; omega
        have hsub : S ⊆ Finset.univ.erase i' := fun m hm ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hi' (h ▸ hm), Finset.mem_univ m⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hSc])).symm ▸ hk
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hkS
      exact ⟨⟨a.1, by rw [← ha, hf a]⟩, ⟨k, rfl⟩⟩
  refine ⟨i', ?_⟩
  rw [simplexFace_eq_convexHull_erase' T i, ← hrange_eq, hrange_eq',
    ← simplexFace_eq_convexHull_erase' T' i']

omit [NeZero d] in
/-- Under `IsFaceToFaceMesh`, if `T'` does not contain all facet vertices of `(T, i)`, then
`simplexFaceBubble T i` vanishes on `T.closedInterior ∩ T'.closedInterior`. -/
theorem simplexFaceBubble_eq_zero_of_not_all_face_vertices
    (hface : IsFaceToFaceMesh mesh) {T T' : MeshSimplex[d]} (hT : T ∈ mesh) (hT' : T' ∈ mesh)
    (i : Fin (d + 1))
    (hnot_sub : ¬ (T.points '' (Finset.univ.erase i : Set (Fin (d + 1))) ⊆ Set.range T'.points))
    {x : Euc[d]} (hxT : x ∈ T.closedInterior) (hxT' : x ∈ T'.closedInterior) :
    simplexFaceBubble T i x = 0 := by
  rw [Set.not_subset] at hnot_sub
  obtain ⟨v, ⟨j, hj, rfl⟩, hv⟩ := hnot_sub
  rw [simplexFaceBubble_apply, Finset.prod_eq_zero hj]
  exact barycentricCoord_eq_zero_of_not_mem_range hface hT hT' hxT hxT' hv

/-- An element `T' ∈ mesh` distinct from `F.1` and `(hmesh.interiorPartner F).1` cannot contain
all vertices of the interior facet `F`. -/
theorem interiorPartner_not_all_face_vertices (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh)
    {T' : MeshSimplex[d]} (hT' : T' ∈ mesh) (hne1 : T' ≠ F.1)
    (hne2 : T' ≠ (hmesh.interiorPartner F).1) :
    ¬ (F.1.points '' (Finset.univ.erase F.2 : Set (Fin (d + 1))) ⊆ Set.range T'.points) := by
  intro hsub
  obtain ⟨x, hx⟩ := openSimplexFace_nonempty' F.1 F.2
  have hx_clT' : x ∈ T'.closedInterior := by
    have hhull :
        x ∈ convexHull ℝ (F.1.points '' (Finset.univ.erase F.2 : Set (Fin (d + 1)))) := by
      rw [← simplexFace_eq_convexHull_erase']
      exact openSimplexFace_subset_simplexFace' F.1 F.2 hx
    exact (T'.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _).convexHull_subset_iff.mpr
      (hsub.trans (T'.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _)) hhull
  obtain ⟨j, hj⟩ := exists_simplexFace_eq_of_mem_openSimplexFace' hmesh hface
    (mem_interiorMeshFacets_iff.mp hF).1 hT' hne1 hx hx_clT'
  have hTj_int : (T', j) ∈ interiorMeshFacets Ω mesh := by
    rw [mem_interiorMeshFacets_iff]
    exact ⟨hT', fun hsub' ↦ (mem_interiorMeshFacets_iff.mp hF).2 (hj ▸ hsub')⟩
  have hnorm : simplexOutwardNormal T' j = -simplexOutwardNormal F.1 F.2 :=
    simplexOutwardNormal_eq_neg_of_simplexFace_eq
      (hmesh.disjoint_interior hT' (mem_interiorMeshFacets_iff.mp hF).1 hne1) hj.symm
  have heq := (hmesh.existsUnique_interiorPartner hF).unique
    (hmesh.interiorPartner_spec hF) ⟨hTj_int, hj, hnorm⟩
  exact hne2 (congrArg Prod.fst heq).symm

/-- An element `T' ∈ mesh` distinct from `b.1` cannot contain all vertices of the boundary
facet `b`. -/
theorem boundaryFacet_not_all_face_vertices (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh)
    {b : MeshSimplex[d] × Fin (d + 1)} (hb : b ∈ boundaryMeshFacets Ω mesh)
    {T' : MeshSimplex[d]} (hT' : T' ∈ mesh) (hne : T' ≠ b.1) :
    ¬ (b.1.points '' (Finset.univ.erase b.2 : Set (Fin (d + 1))) ⊆ Set.range T'.points) := by
  intro hsub
  obtain ⟨x, hx⟩ := openSimplexFace_nonempty' b.1 b.2
  have hx_clT' : x ∈ T'.closedInterior := by
    have hhull :
        x ∈ convexHull ℝ (b.1.points '' (Finset.univ.erase b.2 : Set (Fin (d + 1)))) := by
      rw [← simplexFace_eq_convexHull_erase']
      exact openSimplexFace_subset_simplexFace' b.1 b.2 hx
    exact (T'.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _).convexHull_subset_iff.mpr
      (hsub.trans (T'.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _)) hhull
  exact Set.disjoint_left.mp
    (disjoint_closedInterior_openSimplexFace_of_mem_boundary hmesh hface
      (mem_boundaryMeshFacets_iff.mp hb).1 hT' hne hb) hx_clT' hx

/-- An interior face-bubble extension supported on `F.1 ∪ (hmesh.interiorPartner F).1` belongs
to `lagrangeSimplexSubmodule Ω mesh (d + k)`. -/
theorem interiorFaceBubble_mem_lagrange (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh)
    {k : ℕ} {r : Euc[d] → ℝ} (hr : r ∈ Module.polyFunSubmodule Euc[d] k) :
    let F' := hmesh.interiorPartner F
    let ψ : Euc[d] → ℝ := fun x ↦
      @ite ℝ (x ∈ F.1.closedInterior) (Classical.propDecidable _)
        (simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x)
        (@ite ℝ (x ∈ F'.1.closedInterior) (Classical.propDecidable _)
          (simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x) 0)
    ψ ∈ lagrangeSimplexSubmodule Ω mesh (d + k) := by
  classical
  let F' := hmesh.interiorPartner F
  have hF' := (hmesh.interiorPartner_spec hF).1
  have hT1 : F.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hF).1
  have hT2 : F'.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hF').1
  have hfeq : simplexFace F.1 F.2 = simplexFace F'.1 F'.2 := (hmesh.interiorPartner_spec hF).2.1
  have hTne : F.1 ≠ F'.1 := fun h ↦ interiorPartner_fst_ne hmesh hF h.symm
  let g1 : Euc[d] → ℝ := fun x ↦ simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x
  let g2 : Euc[d] → ℝ :=
    fun x ↦ simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x
  have hg1_mem : g1 ∈ Module.polyFunSubmodule Euc[d] (d + k) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule F.1 F.2)
      (faceNormalExtend_mem_polyFunSubmodule F.1 F.2 hr)
  have hg2_mem : g2 ∈ Module.polyFunSubmodule Euc[d] (d + k) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule F'.1 F'.2)
      (faceNormalExtend_mem_polyFunSubmodule F'.1 F'.2 hr)
  have hg1_cont : Continuous g1 :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg1_mem).1.continuous
  have hg2_cont : Continuous g2 :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg2_mem).1.continuous
  have hag_12 : ∀ x ∈ F.1.closedInterior ∩ F'.1.closedInterior, g1 x = g2 x :=
    fun x ⟨hx1, hx2⟩ ↦ by
      have hnot_v : F.1.points F.2 ∉ Set.range F'.1.points := by
        intro hmem
        have hsub1 : Set.range F.1.points ⊆ Set.range F'.1.points := by
          intro v ⟨j, hj⟩
          rw [← hj]
          by_cases hj' : j = F.2
          · subst hj'; exact hmem
          · have : F.1.points j ∈
                F.1.points '' (Finset.univ.erase F.2 : Set (Fin (d + 1))) :=
              ⟨j, Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩, rfl⟩
            rw [image_erase_points_eq_of_simplexFace_eq hfeq] at this
            obtain ⟨m, _, hm⟩ := this; exact ⟨m, hm⟩
        have hsub_cl : F.1.closedInterior ⊆ F'.1.closedInterior := by
          rw [← F.1.convexHull_eq_closedInterior]
          exact (F'.1.convexHull_eq_closedInterior ▸
            convex_convexHull ℝ _).convexHull_subset_iff.mpr
              (hsub1.trans (F'.1.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _))
        obtain ⟨y, hy⟩ := nonempty_interior_closedInterior F.1
        exact Set.disjoint_left.mp (hmesh.disjoint_interior hT1 hT2 hTne) hy
          (interior_mono hsub_cl hy)
      have hxf : x ∈ simplexFace F.1 F.2 :=
        ⟨hx1, barycentricCoord_eq_zero_of_not_mem_range hface hT1 hT2 hx1 hx2 hnot_v⟩
      dsimp only [g1, g2]
      rw [simplexFaceBubble_eq_of_simplexFace_eq hfeq hxf,
        faceNormalExtend_eqOn_simplexFace F.1 F.2 r hxf,
        faceNormalExtend_eqOn_simplexFace F'.1 F'.2 r (hfeq ▸ hxf)]
  let ψ : Euc[d] → ℝ := fun x ↦
    if x ∈ F.1.closedInterior then g1 x else if x ∈ F'.1.closedInterior then g2 x else 0
  have hg_zero : ∀ (S : MeshSimplex[d]) (i : Fin (d + 1)) (g : Euc[d] → ℝ),
      (∀ y, g y = simplexFaceBubble S i y * faceNormalExtend S i r y) →
      ∀ {x}, x ∈ S.closedInterior → x ∉ interior S.closedInterior →
      x ∉ openSimplexFace S i → g x = 0 := fun S i g hg {x} hxS hni hnf ↦ by
    have hfr : x ∈ frontier S.closedInterior :=
      ⟨(isClosed_closedInterior S).closure_eq.symm ▸ hxS, hni⟩
    rw [frontier_closedInterior_eq_iUnion_simplexFace S, Set.mem_iUnion] at hfr
    obtain ⟨j, hxj⟩ := hfr
    by_cases hj : j = i
    · subst hj
      have hex : ∃ m ≠ j, barycentricCoord S m x = 0 := by
        by_contra hall; push Not at hall
        exact hnf ⟨hxj.2, fun m hm ↦ lt_of_le_of_ne
          ((mem_closedInterior_iff_barycentricCoord_nonneg S x).mp hxS m)
          (Ne.symm (hall m hm))⟩
      obtain ⟨m, hm, hbm⟩ := hex
      rw [hg, simplexFaceBubble_apply,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩) hbm, zero_mul]
    · rw [hg, simplexFaceBubble_eq_zero_of_mem_simplexFace_of_ne hj hxj, zero_mul]
  have hcont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx_out : x ∉ F.1.closedInterior ∪ F'.1.closedInterior
    · have hopen : IsOpen ((F.1.closedInterior ∪ F'.1.closedInterior)ᶜ) :=
        ((isClosed_closedInterior F.1).union (isClosed_closedInterior F'.1)).isOpen_compl
      have hev : ψ =ᶠ[𝓝 x] 0 := Filter.Eventually.mono (hopen.mem_nhds hx_out) fun y hy ↦ by
        simp only [Set.mem_union, not_or] at hy
        dsimp only [ψ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy.2]
        rfl
      exact continuousAt_const.congr hev.symm
    rw [not_not] at hx_out
    by_cases hx_i1 : x ∈ interior F.1.closedInterior
    · have hev : ψ =ᶠ[𝓝 x] g1 := Filter.Eventually.mono (isOpen_interior.mem_nhds hx_i1)
        fun y hy ↦ by
          dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (interior_subset hy) h]
      exact hg1_cont.continuousAt.congr hev.symm
    by_cases hx_i2 : x ∈ interior F'.1.closedInterior
    · have hev : ψ =ᶠ[𝓝 x] g2 := Filter.Eventually.mono (isOpen_interior.mem_nhds hx_i2)
        fun y hy ↦ by
          have hy1 : y ∉ F.1.closedInterior := fun hmem ↦ by
            have hdisj := (hmesh.disjoint_interior hT1 hT2 hTne).closure_left isOpen_interior
            rw [closure_interior_closedInterior F.1] at hdisj
            exact Set.disjoint_left.mp hdisj hmem hy
          dsimp only [ψ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy1,
            ite_eq_left_iff.mpr fun h ↦ absurd (interior_subset hy) h]
      exact hg2_cont.continuousAt.congr hev.symm
    by_cases hx_of1 : x ∈ openSimplexFace F.1 F.2
    · have hx_of2 : x ∈ openSimplexFace F'.1 F'.2 := by
        have hxf2 : x ∈ simplexFace F'.1 F'.2 :=
          hfeq ▸ openSimplexFace_subset_simplexFace' F.1 F.2 hx_of1
        have hfb : 0 < simplexFaceBubble F.1 F.2 x :=
          simplexFaceBubble_pos_of_mem_openSimplexFace hx_of1
        rw [simplexFaceBubble_eq_of_simplexFace_eq hfeq (hfeq ▸ hxf2),
          simplexFaceBubble_apply] at hfb
        refine ⟨hxf2.2, fun j hj ↦ lt_of_le_of_ne
          ((mem_closedInterior_iff_barycentricCoord_nonneg F'.1 x).mp hxf2.1 j) fun h0 ↦
            hfb.ne' (Finset.prod_eq_zero
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0.symm)⟩
      obtain ⟨δ₁, hδ₁, -, hc₁⟩ := exists_ball_halfSpace_openSimplexFace F.1 F.2 hx_of1
      obtain ⟨δ₂, hδ₂, -, hc₂⟩ := exists_ball_halfSpace_openSimplexFace F'.1 F'.2 hx_of2
      have hneg := simplexOutwardNormal_eq_neg_of_simplexFace_eq
        (hmesh.disjoint_interior hT1 hT2 hTne) hfeq
      have hball_sub :
          Metric.ball x (min δ₁ δ₂) ⊆ F.1.closedInterior ∪ F'.1.closedInterior :=
        fun z hz ↦ by
          rcases le_or_gt ⟪z, simplexOutwardNormal F.1 F.2⟫
              ⟪x, simplexOutwardNormal F.1 F.2⟫ with hle | hgt
          · exact Or.inl (hc₁ z (Metric.ball_subset_ball (min_le_left _ _) hz) hle)
          · exact Or.inr (hc₂ z (Metric.ball_subset_ball (min_le_right _ _) hz) (by
              rw [show simplexOutwardNormal F'.1 F'.2 = -simplexOutwardNormal F.1 F.2 by
                rw [← neg_neg (simplexOutwardNormal F'.1 F'.2), ← hneg],
                inner_neg_right, inner_neg_right]; linarith))
      have hcon12 : ContinuousOn ψ (F.1.closedInterior ∪ F'.1.closedInterior) := by
        refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedInterior F.1)
          (isClosed_closedInterior F'.1)
        · exact hg1_cont.continuousOn.congr fun y hy ↦ by
            dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
        · exact hg2_cont.continuousOn.congr fun y hy ↦ by
            dsimp only [ψ]
            by_cases hy1 : y ∈ F.1.closedInterior
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]; exact hag_12 y ⟨hy1, hy⟩
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy1,
                ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      exact (hcon12.continuousWithinAt hx_out).continuousAt
        (Filter.mem_of_superset (Metric.ball_mem_nhds x (lt_min hδ₁ hδ₂)) hball_sub)
    · have hof_eq : x ∉ openSimplexFace F'.1 F'.2 := fun hof2 ↦ by
        have hxf1 : x ∈ simplexFace F.1 F.2 :=
          hfeq.symm ▸ openSimplexFace_subset_simplexFace' F'.1 F'.2 hof2
        have hfb : 0 < simplexFaceBubble F'.1 F'.2 x :=
          simplexFaceBubble_pos_of_mem_openSimplexFace hof2
        rw [← simplexFaceBubble_eq_of_simplexFace_eq hfeq hxf1, simplexFaceBubble_apply] at hfb
        exact hx_of1 ⟨hxf1.2, fun j hj ↦ lt_of_le_of_ne
          ((mem_closedInterior_iff_barycentricCoord_nonneg F.1 x).mp hxf1.1 j) fun h0 ↦
            hfb.ne' (Finset.prod_eq_zero
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0.symm)⟩
      by_cases hx1 : x ∈ F.1.closedInterior
      · have hg1_0 : g1 x = 0 := hg_zero F.1 F.2 g1 (fun _ ↦ rfl) hx1 hx_i1 hx_of1
        have hψx : ψ x = 0 := by
          dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, hg1_0]
        by_cases hx2 : x ∈ F'.1.closedInterior
        · have hg2_0 : g2 x = 0 := hg_zero F'.1 F'.2 g2 (fun _ ↦ rfl) hx2 hx_i2 hof_eq
          rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hg1_cont.continuousAt ε hε
          obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hg2_cont.continuousAt ε hε
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy ↦ ?_⟩
          rw [hψx, dist_zero_right]
          dsimp only [ψ]; split_ifs
          · simpa [hg1_0] using h1 (lt_of_lt_of_le hy (min_le_left _ _))
          · simpa [hg2_0] using h2 (lt_of_lt_of_le hy (min_le_right _ _))
          · simpa using hε
        · have hopen2 : IsOpen (F'.1.closedInteriorᶜ) :=
            (isClosed_closedInterior F'.1).isOpen_compl
          rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hg1_cont.continuousAt ε hε
          obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.mp hopen2 x hx2
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy ↦ ?_⟩
          have hy2 : y ∉ F'.1.closedInterior := h2 (lt_of_lt_of_le hy (min_le_right _ _))
          rw [hψx, dist_zero_right]
          dsimp only [ψ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy2]
          split_ifs
          · simpa [hg1_0] using h1 (lt_of_lt_of_le hy (min_le_left _ _))
          · simpa using hε
      · have hx2 : x ∈ F'.1.closedInterior := hx_out.resolve_left hx1
        have hg2_0 : g2 x = 0 := hg_zero F'.1 F'.2 g2 (fun _ ↦ rfl) hx2 hx_i2 hof_eq
        have hψx : ψ x = 0 := by
          dsimp only [ψ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
            ite_eq_left_iff.mpr fun h ↦ absurd hx2 h, hg2_0]
        have hopen1 : IsOpen (F.1.closedInteriorᶜ) := (isClosed_closedInterior F.1).isOpen_compl
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.mp hopen1 x hx1
        obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hg2_cont.continuousAt ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy ↦ ?_⟩
        have hy1 : y ∉ F.1.closedInterior := h1 (lt_of_lt_of_le hy (min_le_left _ _))
        rw [hψx, dist_zero_right]
        dsimp only [ψ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy1]
        split_ifs
        · simpa [hg2_0] using h2 (lt_of_lt_of_le hy (min_le_right _ _))
        · simpa using hε
  rw [mem_lagrangeSimplexSubmodule_iff]
  refine ⟨hcont.continuousOn, fun T hT ↦ ?_⟩
  by_cases h1 : T = F.1
  · subst h1
    exact ⟨g1, hg1_mem, fun _ hx ↦ by
      dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]⟩
  by_cases h2 : T = F'.1
  · subst h2
    refine ⟨g2, hg2_mem, fun x hx ↦ ?_⟩
    dsimp only [ψ]
    by_cases hx1 : x ∈ F.1.closedInterior
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
      exact hag_12 x ⟨hx1, hx⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
  have hnot_v1 := interiorPartner_not_all_face_vertices hmesh hface hF hT h1 h2
  have hnot_v2 := interiorPartner_not_all_face_vertices hmesh hface hF' hT h2
    (by rw [hmesh.interiorPartner_interiorPartner hF]; exact h1)
  dsimp only [ψ]
  change (if x ∈ F.1.closedInterior then g1 x
    else if x ∈ F'.1.closedInterior then g2 x else 0) = 0
  by_cases hx1 : x ∈ F.1.closedInterior
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
    change simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x = 0
    rw [simplexFaceBubble_eq_zero_of_not_all_face_vertices hface hT1 hT F.2
      hnot_v1 hx1 hx, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
    by_cases hx2 : x ∈ F'.1.closedInterior
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
      change simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x = 0
      rw [simplexFaceBubble_eq_zero_of_not_all_face_vertices hface hT2 hT F'.2
        hnot_v2 hx2 hx, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2]

/-- A Neumann boundary face-bubble extension supported on `b.1` belongs to
`lagrangeSimplexSubmodule Ω mesh (d + k)`. -/
theorem neumannFaceBubble_mem_lagrange (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh)
    {b : MeshSimplex[d] × Fin (d + 1)} (hb : b ∈ boundaryMeshFacets Ω mesh)
    {k : ℕ} {r : Euc[d] → ℝ} (hr : r ∈ Module.polyFunSubmodule Euc[d] k) :
    Set.indicator b.1.closedInterior
        (fun x ↦ simplexFaceBubble b.1 b.2 x * faceNormalExtend b.1 b.2 r x) ∈
      lagrangeSimplexSubmodule Ω mesh (d + k) := by
  classical
  have hTb : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp hb).1
  let g : Euc[d] → ℝ := fun x ↦ simplexFaceBubble b.1 b.2 x * faceNormalExtend b.1 b.2 r x
  have hg_mem : g ∈ Module.polyFunSubmodule Euc[d] (d + k) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule b.1 b.2)
      (faceNormalExtend_mem_polyFunSubmodule b.1 b.2 hr)
  have hg_cont : Continuous g :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg_mem).1.continuous
  have hg_other : ∀ {T' : MeshSimplex[d]}, T' ∈ mesh → T' ≠ b.1 →
      ∀ x ∈ b.1.closedInterior ∩ T'.closedInterior, g x = 0 :=
    fun hT' hne x ⟨hx1, hx2⟩ ↦ by
      dsimp only [g]
      rw [simplexFaceBubble_eq_zero_of_not_all_face_vertices hface hTb hT' b.2
        (boundaryFacet_not_all_face_vertices hmesh hface hb hT' hne) hx1 hx2, zero_mul]
  let rest : Set Euc[d] := ⋃ T' ∈ mesh.erase b.1, T'.closedInterior
  have hcl_cov : closure Ω = b.1.closedInterior ∪ rest := by
    rw [← hmesh.iUnion_closedInterior]
    ext x; simp only [Set.mem_iUnion, Set.mem_union, rest, Finset.mem_erase]
    constructor
    · rintro ⟨T, hT, hx⟩
      by_cases hEq : T = b.1
      · exact Or.inl (hEq ▸ hx)
      · exact Or.inr ⟨T, ⟨hEq, hT⟩, hx⟩
    · rintro (hx | ⟨T, ⟨_, hT⟩, hx⟩)
      · exact ⟨b.1, hTb, hx⟩
      · exact ⟨T, hT, hx⟩
  have hrest_closed : IsClosed rest :=
    isClosed_biUnion_finset fun T' _ ↦ isClosed_closedInterior T'
  have hcont_on : ContinuousOn (Set.indicator b.1.closedInterior g) (closure Ω) := by
    rw [hcl_cov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedInterior b.1) hrest_closed
    · exact hg_cont.continuousOn.congr fun _ hx ↦ Set.indicator_of_mem hx g
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
      simp only [rest, Set.mem_iUnion, Finset.mem_erase] at hx
      obtain ⟨T', ⟨hne, hT'⟩, hxT'⟩ := hx
      by_cases hxb : x ∈ b.1.closedInterior
      · exact (Set.indicator_of_mem hxb g).trans (hg_other hT' hne x ⟨hxb, hxT'⟩)
      · exact Set.indicator_of_notMem hxb g
  rw [mem_lagrangeSimplexSubmodule_iff]
  refine ⟨hcont_on, fun T hT ↦ ?_⟩
  by_cases hEq : T = b.1
  · subst hEq; exact ⟨g, hg_mem, fun _ hx ↦ Set.indicator_of_mem hx g⟩
  · refine ⟨0, Submodule.zero_mem _, fun x hxT ↦ ?_⟩
    by_cases hxb : x ∈ b.1.closedInterior
    · exact (Set.indicator_of_mem hxb g).trans (hg_other hT hEq x ⟨hxb, hxT⟩)
    · exact Set.indicator_of_notMem hxb g

/-- Shared cell-value, cell-gradient, and facet-trace extraction for a conforming FE function
whose local polynomial representative on each cell `S` is `r S`. -/
theorem scalarFEToW1p_cell_test_eq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (φ_fe : ConformingScalarFE hmesh k) (r : {S // S ∈ mesh} → Euc[d] → ℝ)
    (hr_mem : ∀ S : {S // S ∈ mesh}, r S ∈ Module.polyFunSubmodule Euc[d] k)
    (hr_eq : ∀ S : {S // S ∈ mesh}, EqOn (φ_fe : Euc[d] → ℝ) (r S) S.1.closedInterior) :
    (∀ S : {S // S ∈ mesh},
      (TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh φ_fe)).cell S) :
          Euc[d] → ℝ) =ᵐ[volume.restrict (interior S.1.closedInterior)] r S) ∧
    (∀ S : {S // S ∈ mesh},
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh φ_fe)).cell S) :
          Euc[d] → Euc[d]) =ᵐ[volume.restrict (interior S.1.closedInterior)] gradient (r S)) ∧
    (∀ S : {S // S ∈ mesh}, ∀ i : Fin (d + 1),
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh φ_fe)).facetTrace S i =ᵐ[
        (μHE[d - 1]).restrict (simplexFace S.1 i)] (φ_fe : Euc[d] → ℝ)) := by
  let φ := scalarFEToW1p hmesh φ_fe
  refine ⟨fun S ↦ ?_, fun S ↦ ?_, fun S i ↦ ?_⟩
  · have h1 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell S) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior S.1.closedInterior)] (TauCeti.W1p.value φ : Euc[d] → ℝ) := by
      change (TauCeti.W1p.value (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh S.2) φ) :
          Euc[d] → ℝ) =ᵐ[volume.restrict (interior S.1.closedInterior)]
        (TauCeti.W1p.value φ : Euc[d] → ℝ)
      rw [← coe_simplexOpen S.1]
      exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh S.2) φ
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
      (value_scalarFEToW1p_ae hmesh φ_fe)
    filter_upwards [h1, h2, ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx2 hxS
    exact hx1.trans (hx2.trans (hr_eq S (interior_subset hxS)))
  · have h1 : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell S) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior S.1.closedInterior)]
        (TauCeti.W1p.gradient φ : Euc[d] → Euc[d]) := by
      change (TauCeti.W1p.gradient (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh S.2) φ) :
          Euc[d] → Euc[d]) =ᵐ[volume.restrict (interior S.1.closedInterior)]
        (TauCeti.W1p.gradient φ : Euc[d] → Euc[d])
      rw [← coe_simplexOpen S.1]
      exact TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh S.2) φ
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
      (gradient_scalarFEToW1p_ae hmesh φ_fe)
    have hpg : piecewiseGrad (ConformingFE.toSubmoduleLM φ_fe) =ᵐ[
        volume.restrict S.1.closedInterior]
        gradient (localPolyRep S.2 (ConformingFE.toSubmoduleLM φ_fe) : Euc[d] → ℝ) :=
      hmesh.piecewiseGrad_ae_eq_on_closedInterior S.2 _
    have hpg' := ae_mono (Measure.restrict_mono interior_subset le_rfl) hpg
    have hloc : localPolyRep S.2 (ConformingFE.toSubmoduleLM φ_fe) = ⟨r S, hr_mem S⟩ :=
      localPolyRep_eq_of_eqOn S.2 (hr_eq S)
    filter_upwards [h1, h2, hpg'] with x hx1 hx2 hx3
    rw [hx1, hx2]
    change piecewiseGrad (ConformingFE.toSubmoduleLM φ_fe) x = _
    rw [hx3, hloc]
  · rw [← BrokenH1Fun.measure_facet_eq S.1 i]
    refine TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
      (isBounded_simplexOpen S.1) i ((ConformingFE.toSubmoduleLM φ_fe).2.1.mono (by
        rw [← interior_closedInterior_eq_openPolyhedron, closure_interior_closedInterior]
        exact hmesh.closedInterior_subset_closure S.2)) ?_
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh S.2) φ
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
      (value_scalarFEToW1p_ae hmesh φ_fe)
    rw [interior_closedInterior_eq_openPolyhedron] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    change TauCeti.W1p.value (TauCeti.W1p.restrictL _ φ) x = φ_fe x
    rw [hx1, hx2]

omit [NeZero d] in
/-- Polynomial functions on `Euc[d]` are continuous together with their gradients. -/
theorem polyFun_cont_and_grad_cont {k : ℕ} {g : Euc[d] → ℝ}
    (hg : g ∈ Module.polyFunSubmodule Euc[d] k) :
    Continuous g ∧ Continuous (gradient g) :=
  ⟨(differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg).1.continuous,
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg).2⟩

/-- For `d ≥ 2`, twice the inradius of a simplex never exceeds the diameter of any facet. -/
theorem two_mul_simplexInradius_le_faceDiam (hd : 2 ≤ d)
    (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    2 * simplexInradius T ≤ faceDiam (T, i) := by
  let c := simplexIncenter T
  let ρ := simplexInradius T
  let g := affineGrad (barycentricCoord T i)
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({g} : Set Euc[d])) ≤ 1 := by
    by_cases hg0 : g = 0
    · rw [hg0, Set.singleton_zero, Submodule.span_zero, finrank_bot]; exact zero_le_one
    · simp [finrank_span_singleton hg0]
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ ({g} : Set Euc[d])) +
      Module.finrank ℝ (Submodule.span ℝ ({g} : Set Euc[d]))ᗮ = Module.finrank ℝ Euc[d] :=
    (Submodule.span ℝ ({g} : Set Euc[d])).finrank_add_finrank_orthogonal
  have hfin_euc : Module.finrank ℝ Euc[d] = d := finrank_euclideanSpace_fin
  have horth_pos : 0 < Module.finrank ℝ (Submodule.span ℝ ({g} : Set Euc[d]))ᗮ := by omega
  have : Nontrivial (Submodule.span ℝ ({g} : Set Euc[d]))ᗮ :=
    Module.nontrivial_of_finrank_pos horth_pos
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : (Submodule.span ℝ ({g} : Set Euc[d]))ᗮ)
  have hu₀_val_ne : (u₀ : Euc[d]) ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  let u : Euc[d] := ‖(u₀ : Euc[d])‖⁻¹ • (u₀ : Euc[d])
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_val_ne)]
  have hu_orth : ⟪g, u⟫ = 0 := by
    have hmem : (u₀ : Euc[d]) ∈ (Submodule.span ℝ ({g} : Set Euc[d]))ᗮ := u₀.2
    have hg_mem : g ∈ Submodule.span ℝ ({g} : Set Euc[d]) := Submodule.subset_span rfl
    have h0 : ⟪g, (u₀ : Euc[d])⟫ = 0 := hmem g hg_mem
    dsimp only [u]; rw [inner_smul_right, h0, mul_zero]
  let x₁ : Euc[d] := c + ρ • u
  let x₂ : Euc[d] := c - ρ • u
  have hρ_pos : 0 < ρ := simplexInradius_pos T
  have hx₁_mem : x₁ ∈ T.closedInterior :=
    closedBall_simplexIncenter_subset_closedInterior T (by
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le, hu_norm, mul_one])
  have hx₂_mem : x₂ ∈ T.closedInterior :=
    closedBall_simplexIncenter_subset_closedInterior T (by
      rw [Metric.mem_closedBall, dist_self_sub_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le, hu_norm, mul_one])
  have hc_pos : ∀ j : Fin (d + 1), 0 < barycentricCoord T j c := fun j ↦ by
    have h := barycentricCoord_apply_simplexIncenter T j
    change barycentricCoord T j c = ρ * ‖affineGrad (barycentricCoord T j)‖ at h
    rw [h]
    exact mul_pos hρ_pos (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T j))
  let t : ℝ := barycentricCoord T i c
  have ht_pos : 0 < t := hc_pos i
  have ht_lt1 : t < 1 := by
    let j : Fin (d + 1) := if i = 0 then ⟨1, by omega⟩ else 0
    have hij : j ≠ i := by
      by_cases hi0 : i = 0
      · subst hi0; simp [j, Fin.ext_iff]
      · simp [j, hi0, Ne.symm hi0]
    have hsum1 : ∑ m : Fin (d + 1), barycentricCoord T m c = 1 :=
      sum_barycentricCoord T c
    have hle : barycentricCoord T i c + barycentricCoord T j c ≤ 1 := by
      rw [← hsum1]
      have := Finset.add_sum_erase Finset.univ (fun m ↦ barycentricCoord T m c)
        (Finset.mem_univ i)
      have hterm : barycentricCoord T j c ≤
          ∑ m ∈ Finset.univ.erase i, barycentricCoord T m c :=
        Finset.single_le_sum (fun m _ ↦ (hc_pos m).le)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
      linarith
    linarith [hc_pos j]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have h1t_le1 : 1 - t ≤ 1 := sub_le_self 1 ht_pos.le
  have hbx₁ : barycentricCoord T i x₁ = t := by
    have h := inner_affineGrad_sub (barycentricCoord T i) x₁ c
    have hx1c : c - x₁ = -(ρ • u) := by dsimp only [x₁]; abel
    rw [hx1c, inner_neg_right, inner_smul_right, hu_orth, mul_zero, neg_zero] at h
    linarith
  have hbx₂ : barycentricCoord T i x₂ = t := by
    have h := inner_affineGrad_sub (barycentricCoord T i) x₂ c
    have hx2c : c - x₂ = ρ • u := by dsimp only [x₂]; abel
    rw [hx2c, inner_smul_right, hu_orth, mul_zero] at h
    linarith
  let α : ℝ := (1 - t)⁻¹
  have hα_ge1 : 1 ≤ α := one_le_inv₀ h1t_pos |>.mpr h1t_le1
  let y₁ : Euc[d] := AffineMap.lineMap (T.points i) x₁ α
  let y₂ : Euc[d] := AffineMap.lineMap (T.points i) x₂ α
  have hline : ∀ (j : Fin (d + 1)) (x : Euc[d]),
      barycentricCoord T j (AffineMap.lineMap (T.points i) x α) =
        (1 - α) * barycentricCoord T j (T.points i) + α * barycentricCoord T j x := by
    intro j x
    rw [AffineMap.lineMap_apply_module]
    have haff := Finset.univ.map_affineCombination ![T.points i, x] ![1 - α, α]
      (by simp) (barycentricCoord T j)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp),
      Finset.affineCombination_eq_linear_combination _ _ _ (by simp)] at haff
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply, smul_eq_mul] at haff
    exact haff
  have hy_mem : ∀ {x}, x ∈ T.closedInterior → barycentricCoord T i x = t →
      AffineMap.lineMap (T.points i) x α ∈ simplexFace T i := fun {x} hx hbx ↦ by
    have hb_nonneg : ∀ j : Fin (d + 1),
        0 ≤ barycentricCoord T j (AffineMap.lineMap (T.points i) x α) := fun j ↦ by
      rw [hline j x, barycentricCoord_apply_vertex]
      by_cases hji : j = i
      · subst hji; simp only [ite_true, mul_one, hbx]
        have : (1 - α) + α * t = 0 := by
          dsimp only [α]
          rw [show (1 - (1 - t)⁻¹) + (1 - t)⁻¹ * t = 1 - (1 - t)⁻¹ * (1 - t) by ring,
            inv_mul_cancel₀ h1t_pos.ne', sub_self]
        exact this.ge
      · simp only [hji, ite_false, mul_zero, zero_add]
        exact mul_nonneg (inv_nonneg.mpr h1t_pos.le)
          ((mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx j)
    refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr hb_nonneg, ?_⟩
    change barycentricCoord T i (AffineMap.lineMap (T.points i) x α) = 0
    rw [hline i x, barycentricCoord_apply_vertex]
    simp only [ite_true, mul_one, hbx]
    dsimp only [α]
    rw [show (1 - (1 - t)⁻¹) + (1 - t)⁻¹ * t = 1 - (1 - t)⁻¹ * (1 - t) by ring,
      inv_mul_cancel₀ h1t_pos.ne', sub_self]
  have hy₁_mem : y₁ ∈ simplexFace T i := hy_mem hx₁_mem hbx₁
  have hy₂_mem : y₂ ∈ simplexFace T i := hy_mem hx₂_mem hbx₂
  have hdist : dist y₁ y₂ = α * (2 * ρ) := by
    rw [dist_eq_norm]
    have hdiff : y₁ - y₂ = α • ((2 * ρ) • u) := by
      dsimp only [y₁, y₂, x₁, x₂]
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le),
      Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
  calc 2 * ρ
      ≤ α * (2 * ρ) := le_mul_of_one_le_left (by positivity) hα_ge1
    _ = dist y₁ y₂ := hdist.symm
    _ ≤ Metric.diam (simplexFace T i) :=
        Metric.dist_le_diam_of_mem (isCompact_simplexFace T i).isBounded hy₁_mem hy₂_mem

/-- Under shape regularity `IsShapeRegularSimplex T σ` (`d ≥ 2`),
`cellDiam T ≤ (σ / 2) * faceDiam (T, i)`. -/
theorem cellDiam_le_shapeReg_faceDiam (hd : 2 ≤ d) {T : MeshSimplex[d]} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1)) :
    cellDiam T ≤ (σ / 2) * faceDiam (T, i) := by
  have h1 : cellDiam T ≤ σ * simplexInradius T := hσ
  have h2 := two_mul_simplexInradius_le_faceDiam hd T i
  have hσ_nn : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  calc cellDiam T ≤ σ * simplexInradius T := h1
    _ = (σ / 2) * (2 * simplexInradius T) := by ring
    _ ≤ (σ / 2) * faceDiam (T, i) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Shared cell-level DG integration-by-parts identity for a bubble test function supported on
a single facet `(T, i)` (vanishing on all other facets `j ≠ i`). -/
theorem cell_brokenDG_ibp_single_face {hmesh : IsConformingMesh Ω mesh σ Q}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (i : Fin (d + 1)) {k : ℕ} {g : Euc[d] → ℝ}
    (hg_mem : g ∈ Module.polyFunSubmodule Euc[d] k)
    (φ : TauCeti.W1p volume (simplexOpen T.1) 2)
    (hφ_val : (TauCeti.W1p.value φ : Euc[d] → ℝ)
      =ᵐ[volume.restrict (interior T.1.closedInterior)] g)
    (hφ_grad : (TauCeti.W1p.gradient φ : Euc[d] → Euc[d])
      =ᵐ[volume.restrict (interior T.1.closedInterior)] gradient g)
    (hφ_tr_i : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) i φ =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)] g)
    (hφ_tr_ne : ∀ j ≠ i, TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) j φ =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 j)] 0) :
    ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * g x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
            gradient g x⟫ =
      (∫ x in T.1.closedInterior,
        (data.μ * (v.cellPoly T : Euc[d] → ℝ) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) * g x) +
      ∫ x in simplexFace T.1 i,
        ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫ * g x ∂μHE[d - 1] := by
  obtain ⟨hg_cont, hgg_cont⟩ := polyFun_cont_and_grad_cont hg_mem
  have hv_val : (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (interior T.1.closedInterior)] (v.cellPoly T : Euc[d] → ℝ) :=
    ae_mono (Measure.restrict_mono (coe_simplexOpen T.1).symm.subset le_rfl)
      (value_brokenDGToBrokenH1_ae v T)
  have hv_grad :
      (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → Euc[d])
        =ᵐ[volume.restrict (interior T.1.closedInterior)] v.cellGrad T :=
    ae_mono (Measure.restrict_mono (coe_simplexOpen T.1).symm.subset le_rfl)
      (gradient_brokenDGToBrokenH1_ae v T)
  have hi1_cl : IntegrableOn (fun x ↦ data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * g x))
      T.1.closedInterior :=
    integrableOn_closedInterior_continuous (continuous_const.mul ((dg_poly_cont v T).mul hg_cont))
  have hi2_int : IntegrableOn (fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), gradient g x⟫)
      (interior T.1.closedInterior) :=
    (integrableOn_closedInterior_continuous
      (((data.cellK T.1).continuous.comp (dg_grad_cont v T)).inner hgg_cont)).mono_set
      interior_subset
  have h1 : ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * g x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
            gradient g x⟫ =
      (∫ x in interior T.1.closedInterior, data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * g x)) +
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (v.cellGrad T x), gradient g x⟫ := by
    have hcongr : ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * g x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
              gradient g x⟫ =
        ∫ x in interior T.1.closedInterior,
          data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * g x) +
            ⟪data.cellK T.1 (v.cellGrad T x), gradient g x⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val, hv_grad] with x hxv hxg; rw [hxv, hxg]
    rw [hcongr, integral_add (hi1_cl.mono_set interior_subset) hi2_int]
  have hgrad_ibp : ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (v.cellGrad T x), gradient g x⟫ =
      -(∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * g x) +
        ∫ x in simplexFace T.1 i,
          ⟪data.cellK T.1 (v.cellGrad T x),
            simplexOutwardNormal T.1 i⟫ * g x ∂μHE[d - 1] := by
    have hcongr : ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (v.cellGrad T x), gradient g x⟫ =
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (v.cellGrad T x), TauCeti.W1p.gradient φ x⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_grad] with x hx; rw [hx]
    rw [hcongr, setIntegral_cell_inner_K_grad_brokenDG data v T φ]
    congr 1
    · rw [neg_inj]
      have hvol_l := MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
        (f := fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * TauCeti.W1p.value φ x)
      have hvol_r := MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
        (f := fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * g x)
      rw [← hvol_l, ← hvol_r]
      refine integral_congr_ae ?_
      filter_upwards [hφ_val] with x hx; rw [hx]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest0 : ∑ j ∈ Finset.univ.erase i, ∫ x in simplexFace T.1 j,
          ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 j⟫ *
            TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) j φ x ∂μHE[d - 1] = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ integral_eq_zero_of_ae ?_
        filter_upwards [hφ_tr_ne j (Finset.mem_erase.mp hj).1] with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      rw [hrest0, add_zero]
      refine integral_congr_ae ?_
      filter_upwards [hφ_tr_i] with x hx; rw [hx]
  have hmu_eq : ∫ x in interior T.1.closedInterior,
        data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * g x) =
      ∫ x in T.1.closedInterior, data.μ * (v.cellPoly T : Euc[d] → ℝ) x * g x := by
    rw [MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hi_div_cl : IntegrableOn
      (fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * g x) T.1.closedInterior :=
    integrableOn_closedInterior_continuous
      (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T)).1.continuous).mul hg_cont)
  have hi_mu_cl : IntegrableOn (fun x ↦ data.μ * (v.cellPoly T : Euc[d] → ℝ) x * g x)
      T.1.closedInterior :=
    integrableOn_closedInterior_continuous
      ((continuous_const.mul (dg_poly_cont v T)).mul hg_cont)
  rw [h1, hgrad_ibp, hmu_eq, ← add_assoc, ← sub_eq_add_neg, ← integral_sub hi_mu_cl hi_div_cl]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

private lemma alpha3_weight_bound {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (T' : {S // S ∈ mesh}) (F : MeshSimplex[d] × Fin (d + 1))
    (hTF : cellDiam T.1 ≤ (σ / 2) * faceDiam F) (hFT' : faceDiam F ≤ cellDiam T'.1) :
    alpha3Cell data T.1 * (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 +
        Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1) +
        Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) ≤
      (2 * Real.sqrt (σ / 2) + 1) *
        (Real.sqrt (data.chiK hmesh) +
          Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω) := by
  have hkminT : 0 < data.kMinCell T.1 := data.hkMin_pos T.1 T.2
  have hkminT' : 0 < data.kMinCell T'.1 := data.hkMin_pos T'.1 T'.2
  have hkminG : 0 < data.kMin hmesh := data.kMin_pos hmesh
  have hkmaxT' : 0 < data.kMaxCell T'.1 := hkminT'.trans_le (data.kMinCell_le_kMaxCell T'.2)
  have hdiamT : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
  have hdiamT' : 0 < cellDiam T'.1 := diam_closedInterior_pos T'.1
  have hσ_nn : 0 ≤ σ := by
    linarith [two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex T.2)]
  have ha3_le : alpha3Cell data T.1 ≤ Real.sqrt (cellDiam T.1 / data.kMinCell T.1) := by
    change min _ _ ≤ _; exact min_le_left _ _
  have ha3_nn : 0 ≤ alpha3Cell data T.1 := by
    change 0 ≤ min _ _
    exact le_min (Real.sqrt_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have ha1_pos : 0 < alpha1Cell data T'.1 := by
    change 0 < min _ _
    exact lt_min (div_pos hdiamT' (Real.sqrt_pos.mpr hkminT'))
      (one_div_pos.mpr (Real.sqrt_pos.mpr data.hμ))
  have ha1_inv : (alpha1Cell data T'.1)⁻¹ ≤
      Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1 + Real.sqrt data.μ := by
    rw [inv_le_iff_one_le_mul₀ ha1_pos]
    change 1 ≤ (Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1 + Real.sqrt data.μ) *
      min (cellDiam T'.1 / Real.sqrt (data.kMinCell T'.1)) (1 / Real.sqrt data.μ)
    rcases le_total (cellDiam T'.1 / Real.sqrt (data.kMinCell T'.1)) (1 / Real.sqrt data.μ) with
        hle | hge
    · rw [min_eq_left hle]
      calc (1 : ℝ) = (Real.sqrt (data.kMinCell T'.1) * cellDiam T'.1) /
            (Real.sqrt (data.kMinCell T'.1) * cellDiam T'.1) :=
          (div_self (mul_pos (Real.sqrt_pos.mpr hkminT') hdiamT').ne').symm
        _ = (Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1) *
            (cellDiam T'.1 / Real.sqrt (data.kMinCell T'.1)) := by
          rw [div_mul_div_comm, mul_comm (cellDiam T'.1) (Real.sqrt (data.kMinCell T'.1))]
        _ ≤ (Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1 + Real.sqrt data.μ) *
              (cellDiam T'.1 / Real.sqrt (data.kMinCell T'.1)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
              (by positivity)
    · rw [min_eq_right hge]
      calc (1 : ℝ) = Real.sqrt data.μ * (1 / Real.sqrt data.μ) :=
          (mul_one_div_cancel (Real.sqrt_pos.mpr data.hμ).ne').symm
        _ ≤ (Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1 + Real.sqrt data.μ) *
              (1 / Real.sqrt data.μ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
              (by positivity)
  have hTT' : cellDiam T.1 ≤ (σ / 2) * cellDiam T'.1 :=
    hTF.trans (mul_le_mul_of_nonneg_left hFT' (by positivity))
  have hchi_def : data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl
  have hchi1 : Real.sqrt (data.kMinCell T'.1 / data.kMinCell T.1) ≤
      Real.sqrt (data.chiK hmesh) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : data.kMinCell T'.1 ≤ data.kMax hmesh :=
      (data.kMinCell_le_kMaxCell T'.2).trans (data.cell_le_kMax hmesh T'.2)
    rw [hchi_def]
    exact div_le_div₀ (hkminT'.le.trans h1) h1 hkminG (data.kMin_le_cell hmesh T.2)
  have hchi2 : Real.sqrt (data.kMaxCell T'.1 / data.kMinCell T.1) ≤
      Real.sqrt (data.chiK hmesh) := by
    refine Real.sqrt_le_sqrt ?_
    rw [hchi_def]
    exact div_le_div₀ (data.cell_le_kMax hmesh T'.2 |>.trans' hkmaxT'.le)
      (data.cell_le_kMax hmesh T'.2) hkminG (data.kMin_le_cell hmesh T.2)
  have hmu_term : alpha3Cell data T.1 * (Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) ≤
      Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω := by
    have h1 := cellDiam_le_diam_domain hmesh T.2
    have h2 := cellDiam_le_diam_domain hmesh T'.2
    calc alpha3Cell data T.1 * (Real.sqrt data.μ * Real.sqrt (cellDiam T'.1))
        ≤ Real.sqrt (cellDiam T.1 / data.kMinCell T.1) *
            (Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) :=
          mul_le_mul_of_nonneg_right ha3_le (by positivity)
      _ = Real.sqrt (data.μ / data.kMinCell T.1) *
            (Real.sqrt (cellDiam T.1) * Real.sqrt (cellDiam T'.1)) := by
          rw [Real.sqrt_div hdiamT.le, Real.sqrt_div data.hμ.le]; ring
      _ ≤ Real.sqrt (data.μ / data.kMin hmesh) *
            (Real.sqrt (Metric.diam Ω) * Real.sqrt (Metric.diam Ω)) := by
          have hmu_le : data.μ / data.kMinCell T.1 ≤ data.μ / data.kMin hmesh :=
            div_le_div_of_nonneg_left data.hμ.le hkminG (data.kMin_le_cell hmesh T.2)
          gcongr
      _ = Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω := by
          rw [Real.mul_self_sqrt (hdiamT.le.trans h1)]
  have hdiam_ratio : Real.sqrt (cellDiam T.1 / cellDiam T'.1) ≤ Real.sqrt (σ / 2) :=
    Real.sqrt_le_sqrt ((div_le_iff₀ hdiamT').mpr hTT')
  have hterm1 : alpha3Cell data T.1 * (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1) ≤
      Real.sqrt (σ / 2) * Real.sqrt (data.chiK hmesh) +
        Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω := by
    calc alpha3Cell data T.1 * (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1)
        = alpha3Cell data T.1 * (Real.sqrt (cellDiam T'.1) * (alpha1Cell data T'.1)⁻¹) := by
          rw [div_eq_mul_inv]
      _ ≤ alpha3Cell data T.1 * (Real.sqrt (cellDiam T'.1) *
            (Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1 + Real.sqrt data.μ)) := by
          gcongr
      _ = alpha3Cell data T.1 * (Real.sqrt (data.kMinCell T'.1) / Real.sqrt (cellDiam T'.1)) +
            alpha3Cell data T.1 * (Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) := by
          have hsq : cellDiam T'.1 = Real.sqrt (cellDiam T'.1) * Real.sqrt (cellDiam T'.1) :=
            (Real.mul_self_sqrt hdiamT'.le).symm
          calc alpha3Cell data T.1 * (Real.sqrt (cellDiam T'.1) *
                (Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1 + Real.sqrt data.μ))
              = alpha3Cell data T.1 *
                  (Real.sqrt (cellDiam T'.1) * Real.sqrt (data.kMinCell T'.1) / cellDiam T'.1) +
                alpha3Cell data T.1 * (Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) := by ring
            _ = _ := by
                congr 2; conv_lhs => rhs; rw [hsq]
                rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hdiamT').ne']
      _ ≤ Real.sqrt (cellDiam T.1 / data.kMinCell T.1) *
            (Real.sqrt (data.kMinCell T'.1) / Real.sqrt (cellDiam T'.1)) +
          Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω := by gcongr
      _ = Real.sqrt (cellDiam T.1 / cellDiam T'.1) *
            Real.sqrt (data.kMinCell T'.1 / data.kMinCell T.1) +
          Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω := by
          rw [Real.sqrt_div hdiamT.le, Real.sqrt_div hdiamT.le,
            Real.sqrt_div hkminT'.le]; ring
      _ ≤ Real.sqrt (σ / 2) * Real.sqrt (data.chiK hmesh) +
            Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω := by gcongr
  have hterm2 : alpha3Cell data T.1 *
        (Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1)) ≤
      Real.sqrt (σ / 2) * Real.sqrt (data.chiK hmesh) := by
    calc alpha3Cell data T.1 * (Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1))
        ≤ Real.sqrt (cellDiam T.1 / data.kMinCell T.1) *
            (Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1)) := by gcongr
      _ = Real.sqrt (cellDiam T.1 / cellDiam T'.1) *
            Real.sqrt (data.kMaxCell T'.1 / data.kMinCell T.1) := by
          rw [Real.sqrt_div hdiamT.le, Real.sqrt_div hdiamT.le,
            Real.sqrt_div hkmaxT'.le]; ring
      _ ≤ Real.sqrt (σ / 2) * Real.sqrt (data.chiK hmesh) := by gcongr
  have h2σ : 2 ≤ σ := two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex T.2)
  have hsqrt_sig : 1 ≤ Real.sqrt (σ / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hM_nn : 0 ≤ Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω :=
    mul_nonneg (Real.sqrt_nonneg _) Metric.diam_nonneg
  have hM_le : 2 * (Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω) ≤
      (2 * Real.sqrt (σ / 2) + 1) *
        (Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω) :=
    mul_le_mul_of_nonneg_right (by linarith) hM_nn
  have hK_le : 2 * Real.sqrt (σ / 2) * Real.sqrt (data.chiK hmesh) ≤
      (2 * Real.sqrt (σ / 2) + 1) * Real.sqrt (data.chiK hmesh) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  rw [mul_add, mul_add]
  linarith [hterm1, hterm2, hmu_term, hM_le, hK_le]

/-- Cellwise pairing bound for a face-bubble extension `g = b_{T',i'} E_{T',i'}(r)` against
the PDE error and element residual on `T'`. -/
lemma cell_faceBubble_pairing_le {p : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v : BrokenDGSpace hmesh p) (err : BrokenH1Fun hmesh)
    (T : {S // S ∈ mesh}) (T' : {S // S ∈ mesh}) (F : MeshSimplex[d] × Fin (d + 1))
    (hTF : cellDiam T.1 ≤ (σ / 2) * faceDiam F) (hFT' : faceDiam F ≤ cellDiam T'.1)
    {C_f C_r : ℝ} (hCf_pos : 0 < C_f) (hCr_pos : 0 < C_r)
    (hf_bd : ∀ {S : MeshSimplex[d]}, S ∈ mesh → ∀ (i : Fin (d + 1)) (r : Euc[d] → ℝ),
      r ∈ Module.polyFunSubmodule Euc[d] p →
      Real.sqrt (∫ x in S.closedInterior,
          (simplexFaceBubble S i x * faceNormalExtend S i r x) ^ 2) +
        cellDiam S * Real.sqrt (∫ x in S.closedInterior,
          ‖gradient (fun y ↦ simplexFaceBubble S i y * faceNormalExtend S i r y) x‖ ^ 2) ≤
      C_f * Real.sqrt (cellDiam S) *
        Real.sqrt (∫ x in simplexFace S i, (r x) ^ 2 ∂μHE[d - 1]))
    (hr_bd : alpha1Cell data T'.1 ^ 2 *
        ∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2 ≤
      C_r * (data.kMaxCell T'.1 / data.kMinCell T'.1) * cellEnergyNormSq data hmesh T' err +
        C_r * dataOscCellSq data hmesh p T')
    (i' : Fin (d + 1)) {r : Euc[d] → ℝ} (hr : r ∈ Module.polyFunSubmodule Euc[d] p) :
    let g := fun x ↦ simplexFaceBubble T'.1 i' x * faceNormalExtend T'.1 i' r x
    alpha3Cell data T.1 *
        |(∫ x in interior T'.1.closedInterior,
            data.μ * (TauCeti.W1p.value (err.cell T') x * g x) +
              ⟪data.cellK T'.1 (TauCeti.W1p.gradient (err.cell T') x), gradient g x⟫) -
          ∫ x in T'.1.closedInterior, cellResidual data v T' x * g x| ≤
      C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
        ((2 * Real.sqrt (σ / 2) + 1) *
          (Real.sqrt (data.chiK hmesh) +
            Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
        Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') *
        Real.sqrt (∫ x in simplexFace T'.1 i', (r x) ^ 2 ∂μHE[d - 1]) := by
  intro g
  have hg_mem : g ∈ Module.polyFunSubmodule Euc[d] (d + p) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule T'.1 i')
      (faceNormalExtend_mem_polyFunSubmodule T'.1 i' hr)
  obtain ⟨hg_cont, hgg_cont⟩ := polyFun_cont_and_grad_cont hg_mem
  have hg_memlp : MemLp g 2 (volume.restrict T'.1.closedInterior) :=
    memLp_closedInterior_continuous hg_cont
  have hgg_memlp : MemLp (gradient g) 2 (volume.restrict T'.1.closedInterior) :=
    memLp_closedInterior_continuous hgg_cont
  have hcs_e := abs_cellEnergyInner_le data hmesh T' err hg_memlp hgg_memlp
  have hf_T' : MemLp data.f 2 (volume.restrict T'.1.closedInterior) := by
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T'.1)]
    exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T'.2) le_rfl)
  have hres_mem : MemLp (cellResidual data v T') 2 (volume.restrict T'.1.closedInterior) :=
    (hf_T'.add (memLp_closedInterior_continuous
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (cellDivKGrad_mem_polyFunSubmodule (data.cellK T'.1) v T')).1.continuous)).sub
      ((memLp_closedInterior_continuous (dg_poly_cont v T')).const_mul _)
  have hcs_r := abs_setIntegral_mul_le_sqrt' hres_mem.integrable_sq hg_memlp.integrable_sq
    (hres_mem.integrable_mul hg_memlp)
  have hbulk := hf_bd T'.2 i' r hr
  have hdiam_pos : 0 < cellDiam T'.1 := diam_closedInterior_pos T'.1
  let R_norm := Real.sqrt (∫ x in simplexFace T'.1 i', (r x) ^ 2 ∂μHE[d - 1])
  have hR_nn : 0 ≤ R_norm := Real.sqrt_nonneg _
  have hL2_bd : Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) ≤
      C_f * Real.sqrt (cellDiam T'.1) * R_norm :=
    (le_add_of_nonneg_right (mul_nonneg hdiam_pos.le (Real.sqrt_nonneg _))).trans hbulk
  have hgrad_bd : Real.sqrt (∫ x in T'.1.closedInterior, ‖gradient g x‖ ^ 2) ≤
      C_f / Real.sqrt (cellDiam T'.1) * R_norm := by
    have h1 : cellDiam T'.1 * Real.sqrt (∫ x in T'.1.closedInterior, ‖gradient g x‖ ^ 2) ≤
        C_f * Real.sqrt (cellDiam T'.1) * R_norm :=
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hbulk
    rw [← le_div_iff₀' hdiam_pos] at h1
    refine h1.trans_eq ?_
    have hsq : cellDiam T'.1 = Real.sqrt (cellDiam T'.1) * Real.sqrt (cellDiam T'.1) :=
      (Real.mul_self_sqrt hdiam_pos.le).symm
    calc C_f * Real.sqrt (cellDiam T'.1) * R_norm / cellDiam T'.1
        = C_f * ((Real.sqrt (cellDiam T'.1) * R_norm) /
            (Real.sqrt (cellDiam T'.1) * Real.sqrt (cellDiam T'.1))) := by
          rw [← hsq]; ring
      _ = C_f * (R_norm / Real.sqrt (cellDiam T'.1)) := by
          rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hdiam_pos).ne']
      _ = C_f / Real.sqrt (cellDiam T'.1) * R_norm := by ring
  have ha1_pos : 0 < alpha1Cell data T'.1 := by
    change 0 < min _ _
    exact lt_min (div_pos hdiam_pos (Real.sqrt_pos.mpr (data.hkMin_pos T'.1 T'.2)))
      (one_div_pos.mpr (Real.sqrt_pos.mpr data.hμ))
  have hres_sqrt : alpha1Cell data T'.1 *
        Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2) ≤
      Real.sqrt C_r * Real.sqrt (data.chiK hmesh) *
        Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') := by
    have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
    have hratio_le : data.kMaxCell T'.1 / data.kMinCell T'.1 ≤ data.chiK hmesh := by
      change data.kMaxCell T'.1 / data.kMinCell T'.1 ≤ data.kMax hmesh / data.kMin hmesh
      exact div_le_div₀
        ((data.hkMin_pos T'.1 T'.2).le.trans (data.kMinCell_le_kMaxCell T'.2) |>.trans
          (data.cell_le_kMax hmesh T'.2))
        (data.cell_le_kMax hmesh T'.2) (data.kMin_pos hmesh) (data.kMin_le_cell hmesh T'.2)
    have hr_bd' : alpha1Cell data T'.1 ^ 2 *
          ∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2 ≤
        C_r * data.chiK hmesh *
          (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') := by
      refine hr_bd.trans ?_
      have he_nn := cellEnergyNormSq_nonneg data hmesh T' err
      have ho_nn := dataOscCellSq_nonneg data hmesh p T'
      calc C_r * (data.kMaxCell T'.1 / data.kMinCell T'.1) * cellEnergyNormSq data hmesh T' err +
            C_r * dataOscCellSq data hmesh p T'
          ≤ C_r * data.chiK hmesh * cellEnergyNormSq data hmesh T' err +
              C_r * data.chiK hmesh * dataOscCellSq data hmesh p T' := by
            gcongr; exact le_mul_of_one_le_right hCr_pos.le hchi_ge1
        _ = _ := by ring
    have hsq := Real.sqrt_le_sqrt hr_bd'
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha1_pos.le,
      Real.sqrt_mul (mul_nonneg hCr_pos.le (by positivity)),
      Real.sqrt_mul hCr_pos.le] at hsq
    exact hsq
  have hres_bd : Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2) *
        Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) ≤
      (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1) * (C_f * R_norm) *
        (Real.sqrt C_r * Real.sqrt (data.chiK hmesh) *
          Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T')) := by
    calc Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2) *
          Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2)
        ≤ Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2) *
            (C_f * Real.sqrt (cellDiam T'.1) * R_norm) := by gcongr
      _ = (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1) * (C_f * R_norm) *
            (alpha1Cell data T'.1 *
              Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2)) := by
          rw [mul_assoc (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1),
            mul_comm (C_f * R_norm) (alpha1Cell data T'.1 * _),
            ← mul_assoc (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1),
            ← mul_assoc (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1),
            div_mul_cancel₀ _ ha1_pos.ne']
          ring
      _ ≤ _ := by gcongr
  have he_le_sum : Real.sqrt (cellEnergyNormSq data hmesh T' err) ≤
      Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (dataOscCellSq_nonneg data hmesh p T'))
  have ha3_nn : 0 ≤ alpha3Cell data T.1 := by
    change 0 ≤ min _ _
    exact le_min (Real.sqrt_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hw := alpha3_weight_bound data hmesh T T' F hTF hFT'
  have hchi_ge1 : 1 ≤ Real.sqrt (data.chiK hmesh) :=
    Real.one_le_sqrt.mpr (data.one_le_chiK hmesh)
  have htot : |(∫ x in interior T'.1.closedInterior,
        data.μ * (TauCeti.W1p.value (err.cell T') x * g x) +
          ⟪data.cellK T'.1 (TauCeti.W1p.gradient (err.cell T') x), gradient g x⟫) -
      ∫ x in T'.1.closedInterior, cellResidual data v T' x * g x| ≤
      C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
        (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 +
          Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1) +
          Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) *
        Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') *
        R_norm := by
    let E_norm := Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T')
    let W := Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 +
      Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1) +
      Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)
    have hE_nn : 0 ≤ E_norm := Real.sqrt_nonneg _
    have h1_part : Real.sqrt (cellEnergyNormSq data hmesh T' err) *
          (Real.sqrt data.μ * Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) +
            Real.sqrt (data.kMaxCell T'.1) *
              Real.sqrt (∫ x in T'.1.closedInterior, ‖gradient g x‖ ^ 2)) ≤
        C_f * 1 * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm := by
      have hterm_e : Real.sqrt data.μ * (C_f * Real.sqrt (cellDiam T'.1) * R_norm) +
            Real.sqrt (data.kMaxCell T'.1) * (C_f / Real.sqrt (cellDiam T'.1) * R_norm) ≤
          C_f * W * R_norm := by
        have ha1_nn : 0 ≤ Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 :=
          div_nonneg (Real.sqrt_nonneg _) ha1_pos.le
        have h_eq : Real.sqrt data.μ * (C_f * Real.sqrt (cellDiam T'.1) * R_norm) +
              Real.sqrt (data.kMaxCell T'.1) * (C_f / Real.sqrt (cellDiam T'.1) * R_norm) =
            C_f * (Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1) +
              Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) * R_norm := by ring
        rw [h_eq]
        dsimp only [W]
        gcongr
        linarith
      calc Real.sqrt (cellEnergyNormSq data hmesh T' err) *
            (Real.sqrt data.μ * Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) +
              Real.sqrt (data.kMaxCell T'.1) *
                Real.sqrt (∫ x in T'.1.closedInterior, ‖gradient g x‖ ^ 2))
          ≤ E_norm * (Real.sqrt data.μ * (C_f * Real.sqrt (cellDiam T'.1) * R_norm) +
              Real.sqrt (data.kMaxCell T'.1) * (C_f / Real.sqrt (cellDiam T'.1) * R_norm)) := by
            gcongr
        _ ≤ E_norm * (C_f * W * R_norm) := mul_le_mul_of_nonneg_left hterm_e hE_nn
        _ = C_f * W * E_norm * R_norm := by ring
        _ ≤ C_f * 1 * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm := by
            rw [mul_one]
            refine le_mul_of_one_le_left ?_ hchi_ge1 |>.trans_eq (by ring)
            have hW_nn : 0 ≤ W := by
              dsimp only [W]
              exact add_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) ha1_pos.le)
                (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
                (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            positivity
    have h2_part : Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2) *
          Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) ≤
        C_f * Real.sqrt C_r * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm := by
      have ha1_le : Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 ≤ W := by
        dsimp only [W]
        linarith [div_nonneg (Real.sqrt_nonneg (data.kMaxCell T'.1))
          (Real.sqrt_nonneg (cellDiam T'.1)),
          mul_nonneg (Real.sqrt_nonneg data.μ) (Real.sqrt_nonneg (cellDiam T'.1))]
      refine hres_bd.trans ?_
      calc (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1) * (C_f * R_norm) *
            (Real.sqrt C_r * Real.sqrt (data.chiK hmesh) * E_norm)
          ≤ W * (C_f * R_norm) * (Real.sqrt C_r * Real.sqrt (data.chiK hmesh) * E_norm) := by
            gcongr
        _ = C_f * Real.sqrt C_r * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm := by ring
    let I1 : ℝ := ∫ x in interior T'.1.closedInterior,
      data.μ * (TauCeti.W1p.value (err.cell T') x * g x) +
        ⟪data.cellK T'.1 (TauCeti.W1p.gradient (err.cell T') x), gradient g x⟫
    let I2 : ℝ := ∫ x in T'.1.closedInterior, cellResidual data v T' x * g x
    change |I1 - I2| ≤ _
    calc |I1 - I2| ≤ |I1| + |I2| := abs_sub I1 I2
      _ ≤ Real.sqrt (cellEnergyNormSq data hmesh T' err) *
              (Real.sqrt data.μ * Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) +
                Real.sqrt (data.kMaxCell T'.1) *
                  Real.sqrt (∫ x in T'.1.closedInterior, ‖gradient g x‖ ^ 2)) +
            Real.sqrt (∫ x in T'.1.closedInterior, cellResidual data v T' x ^ 2) *
              Real.sqrt (∫ x in T'.1.closedInterior, g x ^ 2) := add_le_add hcs_e hcs_r
      _ ≤ C_f * 1 * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm +
            C_f * Real.sqrt C_r * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm :=
          add_le_add h1_part h2_part
      _ = C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) * W * E_norm * R_norm := by ring
  calc alpha3Cell data T.1 *
        |(∫ x in interior T'.1.closedInterior,
            data.μ * (TauCeti.W1p.value (err.cell T') x * g x) +
              ⟪data.cellK T'.1 (TauCeti.W1p.gradient (err.cell T') x), gradient g x⟫) -
          ∫ x in T'.1.closedInterior, cellResidual data v T' x * g x|
      ≤ alpha3Cell data T.1 * (C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
          (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 +
            Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1) +
            Real.sqrt data.μ * Real.sqrt (cellDiam T'.1)) *
          Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') *
          R_norm) := mul_le_mul_of_nonneg_left htot ha3_nn
    _ = C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
          (alpha3Cell data T.1 *
            (Real.sqrt (cellDiam T'.1) / alpha1Cell data T'.1 +
              Real.sqrt (data.kMaxCell T'.1) / Real.sqrt (cellDiam T'.1) +
              Real.sqrt data.μ * Real.sqrt (cellDiam T'.1))) *
          Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') *
          R_norm := by ring
    _ ≤ C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
          ((2 * Real.sqrt (σ / 2) + 1) *
            (Real.sqrt (data.chiK hmesh) +
              Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
          Real.sqrt (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') *
          R_norm := by
        gcongr
    _ = _ := by ring

end FaceBubbleHelpers

end Papers.arxiv_2611_13588
