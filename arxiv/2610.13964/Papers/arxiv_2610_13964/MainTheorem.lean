module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjiang Jiang, "A 0.41275 lower bound for
   the three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConstantWidth.Basic
public import PaperLib.Geometry.Convex.ConstantWidth.Completion
public import Papers.arxiv_2610_13964.Constants
public import Papers.arxiv_2610_13964.EdgeAngles
public import Papers.arxiv_2610_13964.EdgeWedges
public import Papers.arxiv_2610_13964.RadialIntermediate
public import Papers.arxiv_2610_13964.SharpDeficit
public import Papers.arxiv_2610_13964.TetrahedronAndFaces

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Near-Jung Geometric Estimate and Main Blaschke--Lebesgue Lower Bound (`arXiv:2610.13964`)

Assembly of the complete analytic proof of the $0.41275\,w^3$ lower bound for the
three-dimensional Blaschke--Lebesgue problem from Yunjiang Jiang,
*A $0.41275$ lower bound for the three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, Sections 1, 2, 6.5, and
Proof of `thm:main`).

## Main declarations

- **Near-Jung geometric estimate (`thm:geometric`)**:
  `Papers.«arxiv-2610.13964».nearJung_geometric_estimate`,
  `Papers.«arxiv-2610.13964».volume_gt_target_of_RZero_le_circumradius`.
- **Unit-width and arbitrary-width Blaschke--Lebesgue lower bounds
  (`thm:main`, `\eqref{eq:main}`)**:
  `Papers.«arxiv-2610.13964».volume_gt_target_of_hasConstantWidth_one`,
  `Papers.«arxiv-2610.13964».volume_gt_blaschke_lebesgue_bound`,
  `Papers.«arxiv-2610.13964».volume_ge_blaschke_lebesgue_bound`.
- **Minimum constant-width volume function `m_3(w)` (Section 1)**:
  `Papers.«arxiv-2610.13964».infVolumeConstantWidth`,
  `Papers.«arxiv-2610.13964».infVolumeConstantWidth_def`,
  `Papers.«arxiv-2610.13964».infVolumeConstantWidth_scaling`,
  `Papers.«arxiv-2610.13964».infVolumeConstantWidth_ge`.

## Source correspondence

Source: `Blaschke_Lebesgue_ANALYTIC_FINAL.tex`:
- Section 1 (lines 46--49, 85--89): `infVolumeConstantWidth`, `infVolumeConstantWidth_scaling`,
  `infVolumeConstantWidth_ge`.
- Theorem `thm:geometric` (lines 175--180, assembled at line 520):
  `nearJung_geometric_estimate`.
- Section 6.5 (lines 969--997, `\eqref{eq:near-jung-final}`):
  `volume_gt_target_of_RZero_le_circumradius`.
- Theorem `thm:main` (lines 79--84, `\eqref{eq:main}`, proved at lines 998--1000):
  `volume_gt_target_of_hasConstantWidth_one`, `volume_gt_blaschke_lebesgue_bound`,
  `volume_ge_blaschke_lebesgue_bound`.

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Near-Jung Geometric Estimate (`thm:geometric`) -/

private lemma volume_real_union_of_disjoint {A B : Set E3}
    (hB : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤) (hdisj : Disjoint A B) :
    volume.real (A ∪ B) = volume.real A + volume.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def, measure_union hdisj hB,
    ENNReal.toReal_add hA_fin hB_fin]

/-- **Near-Jung geometric estimate (`thm:geometric`)**: if a width-one convex body `K ⊆ ℝ³` has
minimal circumradius `R ≥ 0.609` centered at the origin and `T` is a balanced contact tetrahedron
of `K` with total squared-edge deficit `D ≤ 0.06`, then `nearJungBound D ≤ volume.real K`. -/
theorem nearJung_geometric_estimate {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (hc : Metric.circumcenter K.nonempty K.isCompact.isBounded = 0)
    (hR : (609 / 1000 : ℝ) ≤ Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded))
    (T : Affine.Simplex ℝ E3 3) (lam : Fin 4 → ℝ)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • T.points i = 0)
    (hsph : ∀ i, ‖T.points i‖ = Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded))
    (hverts : ∀ i, T.points i ∈ (K : Set E3))
    (hD : totalDeficit T.points ≤ 6 / 100) :
    nearJungBound (totalDeficit T.points) ≤ volume.real (K : Set E3) := by
  let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  let R := Metric.circumradius (K : Set E3) c
  have hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1 := fun i j ↦ by
    rw [← dist_eq_norm, ← hw.diam_coe]
    exact Metric.dist_le_diam_of_mem K.isCompact.isBounded (hverts i) (hverts j)
  have hsub_ball : (K : Set E3) ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, ← hc, dist_comm]
    exact Metric.dist_le_circumradius K.isBounded hz c
  have hK_meas : MeasurableSet (K : Set E3) := K.isCompact.isClosed.measurableSet
  have hK_fin : volume (K : Set E3) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  let S_tet : Set E3 := interior (T.closedInterior : Set E3)
  let S_face : Fin 4 → Set E3 := fun k ↦ faceOpenRegion T R k
  let S_edge : Fin 4 → Fin 4 → Set E3 := fun i j ↦ (K : Set E3) ∩ edgeWedgeOpen T i j
  have hS_tet_sub : S_tet ⊆ (K : Set E3) := by
    refine interior_subset.trans ?_
    rw [← T.closedSimplex_eq_closedInterior]
    exact K.convex.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hverts)
  have hS_face_sub : ∀ k : Fin 4, S_face k ⊆ (K : Set E3) :=
    fun k ↦ faceOpenRegion_subset hw hsub_ball hverts hsph k
  have hS_edge_sub : ∀ i j : Fin 4, S_edge i j ⊆ (K : Set E3) := fun _ _ ↦ inter_subset_left
  have hS_tet_m : MeasurableSet S_tet := isOpen_interior.measurableSet
  have hS_face_m : ∀ k : Fin 4, MeasurableSet (S_face k) :=
    fun k ↦ measurableSet_faceOpenRegion T R k
  have hS_edge_m : ∀ i j : Fin 4, MeasurableSet (S_edge i j) :=
    fun i j ↦ hK_meas.inter (measurableSet_edgeWedgeOpen T i j)
  have hfin : ∀ {U : Set E3}, U ⊆ (K : Set E3) → volume U ≠ ⊤ :=
    fun hU ↦ ((measure_mono hU).trans_lt K.isCompact.measure_lt_top).ne
  obtain ⟨hdisj_tf, hdisj_te, hdisj_ff, hdisj_fe, hdisj_ee⟩ := regions_pairwise_disjoint T R
  let U_face : Set E3 := (S_face 0 ∪ S_face 1) ∪ (S_face 2 ∪ S_face 3)
  let U_edge : Set E3 :=
    ((S_edge 0 1 ∪ S_edge 0 2) ∪ S_edge 0 3) ∪ ((S_edge 1 2 ∪ S_edge 1 3) ∪ S_edge 2 3)
  have hUf_m : MeasurableSet U_face :=
    ((hS_face_m 0).union (hS_face_m 1)).union ((hS_face_m 2).union (hS_face_m 3))
  have hUf_sub : U_face ⊆ (K : Set E3) :=
    union_subset (union_subset (hS_face_sub 0) (hS_face_sub 1))
      (union_subset (hS_face_sub 2) (hS_face_sub 3))
  have hUf_vol : volume.real U_face =
      volume.real (S_face 0) + volume.real (S_face 1) +
        volume.real (S_face 2) + volume.real (S_face 3) := by
    have h01 := volume_real_union_of_disjoint (hS_face_m 1)
      (hfin (hS_face_sub 0)) (hfin (hS_face_sub 1)) (hdisj_ff 0 1 (by decide))
    have h23 := volume_real_union_of_disjoint (hS_face_m 3)
      (hfin (hS_face_sub 2)) (hfin (hS_face_sub 3)) (hdisj_ff 2 3 (by decide))
    have h0123 := volume_real_union_of_disjoint
      ((hS_face_m 2).union (hS_face_m 3))
      (hfin (union_subset (hS_face_sub 0) (hS_face_sub 1)))
      (hfin (union_subset (hS_face_sub 2) (hS_face_sub 3)))
      (Disjoint.union_left
        (Disjoint.union_right (hdisj_ff 0 2 (by decide)) (hdisj_ff 0 3 (by decide)))
        (Disjoint.union_right (hdisj_ff 1 2 (by decide)) (hdisj_ff 1 3 (by decide))))
    dsimp only [U_face]; linarith
  have hde : ∀ {i₁ j₁ i₂ j₂ : Fin 4}, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      Disjoint (S_edge i₁ j₁) (S_edge i₂ j₂) :=
    fun {i₁ j₁ i₂ j₂} h1 h2 hne ↦
      (hdisj_ee i₁ j₁ i₂ j₂ h1 h2 hne).mono inter_subset_right inter_subset_right
  have hUe_m : MeasurableSet U_edge :=
    (((hS_edge_m 0 1).union (hS_edge_m 0 2)).union (hS_edge_m 0 3)).union
      (((hS_edge_m 1 2).union (hS_edge_m 1 3)).union (hS_edge_m 2 3))
  have hUe_sub : U_edge ⊆ (K : Set E3) :=
    union_subset
      (union_subset (union_subset (hS_edge_sub 0 1) (hS_edge_sub 0 2)) (hS_edge_sub 0 3))
      (union_subset (union_subset (hS_edge_sub 1 2) (hS_edge_sub 1 3)) (hS_edge_sub 2 3))
  have hUe_vol : volume.real U_edge =
      volume.real (S_edge 0 1) + volume.real (S_edge 0 2) + volume.real (S_edge 0 3) +
        volume.real (S_edge 1 2) + volume.real (S_edge 1 3) + volume.real (S_edge 2 3) := by
    have he1 := volume_real_union_of_disjoint (hS_edge_m 0 2)
      (hfin (hS_edge_sub 0 1)) (hfin (hS_edge_sub 0 2))
      (hde (by decide) (by decide) (by decide))
    have he2 := volume_real_union_of_disjoint
      (hS_edge_m 0 3)
      (hfin (union_subset (hS_edge_sub 0 1) (hS_edge_sub 0 2))) (hfin (hS_edge_sub 0 3))
      (Disjoint.union_left
        (hde (by decide) (by decide) (by decide))
        (hde (by decide) (by decide) (by decide)))
    have he3 := volume_real_union_of_disjoint (hS_edge_m 1 3)
      (hfin (hS_edge_sub 1 2)) (hfin (hS_edge_sub 1 3))
      (hde (by decide) (by decide) (by decide))
    have he4 := volume_real_union_of_disjoint
      (hS_edge_m 2 3)
      (hfin (union_subset (hS_edge_sub 1 2) (hS_edge_sub 1 3))) (hfin (hS_edge_sub 2 3))
      (Disjoint.union_left
        (hde (by decide) (by decide) (by decide))
        (hde (by decide) (by decide) (by decide)))
    have he5 := volume_real_union_of_disjoint
      (((hS_edge_m 1 2).union (hS_edge_m 1 3)).union (hS_edge_m 2 3))
      (hfin (union_subset (union_subset (hS_edge_sub 0 1) (hS_edge_sub 0 2)) (hS_edge_sub 0 3)))
      (hfin (union_subset (union_subset (hS_edge_sub 1 2) (hS_edge_sub 1 3)) (hS_edge_sub 2 3)))
      (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_right
            (Disjoint.union_right (hde (by decide) (by decide) (by decide))
              (hde (by decide) (by decide) (by decide)))
            (hde (by decide) (by decide) (by decide)))
          (Disjoint.union_right
            (Disjoint.union_right (hde (by decide) (by decide) (by decide))
              (hde (by decide) (by decide) (by decide)))
            (hde (by decide) (by decide) (by decide))))
        (Disjoint.union_right
          (Disjoint.union_right (hde (by decide) (by decide) (by decide))
            (hde (by decide) (by decide) (by decide)))
          (hde (by decide) (by decide) (by decide))))
    dsimp only [U_edge]; linarith
  have hdisj_tet_Uf : Disjoint S_tet U_face :=
    Disjoint.union_right
      (Disjoint.union_right (hdisj_tf 0) (hdisj_tf 1))
      (Disjoint.union_right (hdisj_tf 2) (hdisj_tf 3))
  have hdisj_tet_Ue : Disjoint S_tet U_edge :=
    Disjoint.union_right
      (Disjoint.union_right
        (Disjoint.union_right ((hdisj_te 0 1).mono_right inter_subset_right)
          ((hdisj_te 0 2).mono_right inter_subset_right))
        ((hdisj_te 0 3).mono_right inter_subset_right))
      (Disjoint.union_right
        (Disjoint.union_right ((hdisj_te 1 2).mono_right inter_subset_right)
          ((hdisj_te 1 3).mono_right inter_subset_right))
        ((hdisj_te 2 3).mono_right inter_subset_right))
  have hdisj_Uf_Ue : Disjoint U_face U_edge := by
    have hfk : ∀ k : Fin 4, Disjoint (S_face k) U_edge := fun k ↦
      Disjoint.union_right
        (Disjoint.union_right
          (Disjoint.union_right ((hdisj_fe k 0 1).mono_right inter_subset_right)
            ((hdisj_fe k 0 2).mono_right inter_subset_right))
          ((hdisj_fe k 0 3).mono_right inter_subset_right))
        (Disjoint.union_right
          (Disjoint.union_right ((hdisj_fe k 1 2).mono_right inter_subset_right)
            ((hdisj_fe k 1 3).mono_right inter_subset_right))
          ((hdisj_fe k 2 3).mono_right inter_subset_right))
    exact Disjoint.union_left
      (Disjoint.union_left (hfk 0) (hfk 1))
      (Disjoint.union_left (hfk 2) (hfk 3))
  have htot_le :
      volume.real S_tet +
        (volume.real (S_face 0) + volume.real (S_face 1) +
          volume.real (S_face 2) + volume.real (S_face 3)) +
        (volume.real (S_edge 0 1) + volume.real (S_edge 0 2) + volume.real (S_edge 0 3) +
          volume.real (S_edge 1 2) + volume.real (S_edge 1 3) + volume.real (S_edge 2 3)) ≤
      volume.real (K : Set E3) := by
    have h1 := volume_real_union_of_disjoint hUf_m
      (hfin hS_tet_sub) (hfin hUf_sub) hdisj_tet_Uf
    have h2 := volume_real_union_of_disjoint hUe_m
      (hfin (union_subset hS_tet_sub hUf_sub)) (hfin hUe_sub)
      (Disjoint.union_left hdisj_tet_Ue hdisj_Uf_Ue)
    have hsub_all : (S_tet ∪ U_face) ∪ U_edge ⊆ (K : Set E3) :=
      union_subset (union_subset hS_tet_sub hUf_sub) hUe_sub
    have hmono : volume.real ((S_tet ∪ U_face) ∪ U_edge) ≤ volume.real (K : Set E3) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono hK_fin (measure_mono hsub_all)
    linarith
  have htf := tetrahedron_and_faces_volume_ge hsph hdiam hlam_pos hlam_sum hbal hR hD
  rw [Fin.sum_univ_four] at htf
  have hesp := edge_spindles_volume_ge T hdiam hD
  have hew := edge_wedges_total_volume_ge hw T hsph hdiam hD hverts
  rw [nearJungBound_eq_rpow]
  linarith

/-! ### 2. Near-Jung Volume Bound (`R ≥ R_0`) and Main Theorem (`thm:main`) -/

private lemma circumradius_translateBody_add (v c : E3) (K : ConvexBody E3) :
    Metric.circumradius (translateBody v K : Set E3) (v + c) =
      Metric.circumradius (K : Set E3) c := by
  refine le_antisymm ?_ ?_
  · refine Metric.circumradius_le (translateBody v K).nonempty fun z hz ↦ ?_
    have hz' : z - v ∈ (K : Set E3) := mem_translateBody.mp hz
    have hd : dist (v + c) z = dist c (z - v) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    rw [hd]
    exact Metric.dist_le_circumradius K.isBounded hz' c
  · refine Metric.circumradius_le K.nonempty fun y hy ↦ ?_
    have hy' : (v + y) - v ∈ (K : Set E3) := by rwa [add_sub_cancel_left]
    have hyK : v + y ∈ (translateBody v K : Set E3) := mem_translateBody.mpr hy'
    have hd : dist c y = dist (v + c) (v + y) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    rw [hd]
    exact Metric.dist_le_circumradius (translateBody v K).isBounded hyK (v + c)

private lemma circumcenter_translateBody (v : E3) (K : ConvexBody E3) :
    Metric.circumcenter (translateBody v K).nonempty (translateBody v K).isCompact.isBounded =
      v + Metric.circumcenter K.nonempty K.isCompact.isBounded := by
  let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  refine (Metric.eq_circumcenter_of_isCircumcenter
    (translateBody v K).nonempty (translateBody v K).isCompact.isBounded
    (Metric.isCircumcenter_iff.mpr fun c' ↦ ?_)).symm
  rw [circumradius_translateBody_add]
  have h1 : Metric.circumradius (K : Set E3) c ≤ Metric.circumradius (K : Set E3) (-v + c') :=
    (Metric.isCircumcenter_iff.mp
      (Metric.isCircumcenter_circumcenter K.nonempty K.isCompact.isBounded)) (-v + c')
  have h2 : Metric.circumradius (K : Set E3) (-v + c') =
      Metric.circumradius (translateBody v K : Set E3) c' := by
    rw [← circumradius_translateBody_add v (-v + c') K, add_neg_cancel_left]
  exact h1.trans_eq h2

private lemma circumradius_translateBody (v : E3) (K : ConvexBody E3) :
    Metric.circumradius (translateBody v K : Set E3)
      (Metric.circumcenter (translateBody v K).nonempty (translateBody v K).isCompact.isBounded) =
    Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded) := by
  rw [circumcenter_translateBody, circumradius_translateBody_add]

private lemma exists_origin_centered_contact_simplex
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (hR : RZero ≤ Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded)) :
    ∃ (c : E3) (T : Affine.Simplex ℝ E3 3) (lam : Fin 4 → ℝ),
      Metric.circumcenter (translateBody (-c) K).nonempty
        (translateBody (-c) K).isCompact.isBounded = 0 ∧
      RZero ≤ Metric.circumradius (translateBody (-c) K : Set E3)
        (Metric.circumcenter (translateBody (-c) K).nonempty
          (translateBody (-c) K).isCompact.isBounded) ∧
      (∀ i, 0 < lam i) ∧
      (∀ i, lam i ≤ 1 - 2 * Metric.circumradius (translateBody (-c) K : Set E3)
        (Metric.circumcenter (translateBody (-c) K).nonempty
          (translateBody (-c) K).isCompact.isBounded) ^ 2) ∧
      ∑ i, lam i = 1 ∧
      ∑ i, lam i • T.points i = 0 ∧
      (∀ i, ‖T.points i‖ = Metric.circumradius (translateBody (-c) K : Set E3)
        (Metric.circumcenter (translateBody (-c) K).nonempty
          (translateBody (-c) K).isCompact.isBounded)) ∧
      (∀ i, T.points i ∈ (translateBody (-c) K : Set E3)) := by
  obtain ⟨c, hc_def⟩ : ∃ c, c = Metric.circumcenter K.nonempty K.isCompact.isBounded := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = Metric.circumradius (K : Set E3) c := ⟨_, rfl⟩
  have hR_ge : RZero ≤ R := by rwa [hR_def, hc_def]
  have hR_609 : (609 / 1000 : ℝ) ≤ R := le_trans sixZeroNine_le_RZero hR_ge
  have hR_sq_gt' : 1 ^ 2 / 3 < Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded) ^ 2 := by
    rw [← hc_def, ← hR_def]; nlinarith
  obtain ⟨x, lam, haff, hx, hlam_pos, hlam_sum, hbal, _, hlam_le⟩ :=
    hw.exists_balanced_circumcenterContactSet_fin_three zero_lt_one hR_sq_gt'
  have hx' : ∀ i, x i ∈ Metric.circumcenterContactSet (K : Set E3) c := by
    intro i; rw [hc_def]; exact hx i
  have hbal_c : ∑ i, lam i • (x i - c) = 0 := by rwa [hc_def]
  let T : Affine.Simplex ℝ E3 3 :=
    ⟨fun i ↦ (-c) + x i,
      haff.map' (AffineEquiv.constVAdd ℝ E3 (-c)).toAffineMap
        (AffineEquiv.constVAdd ℝ E3 (-c)).injective⟩
  have hc'_eq : Metric.circumcenter (translateBody (-c) K).nonempty
      (translateBody (-c) K).isCompact.isBounded = 0 := by
    rw [circumcenter_translateBody, ← hc_def, neg_add_cancel]
  have hR'_eq : Metric.circumradius (translateBody (-c) K : Set E3)
      (Metric.circumcenter (translateBody (-c) K).nonempty
        (translateBody (-c) K).isCompact.isBounded) = R := by
    rw [circumradius_translateBody, ← hc_def, ← hR_def]
  refine ⟨c, T, lam, hc'_eq, ?_, hlam_pos, ?_, hlam_sum, ?_, ?_, ?_⟩
  · rw [hR'_eq]; exact hR_ge
  · intro i
    have hli := hlam_le i
    rw [← hc_def, ← hR_def, one_pow, div_one] at hli
    rwa [hR'_eq]
  · have hbal_eq : ∑ i : Fin 4, lam i • x i = c := by
      have h0 : ∑ i : Fin 4, lam i • (x i - c) =
          (∑ i : Fin 4, lam i • x i) - (∑ i : Fin 4, lam i) • c := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hbal_c, hlam_sum, one_smul] at h0
      exact sub_eq_zero.mp h0.symm
    have h1 : ∑ i : Fin 4, lam i • ((-c) + x i) =
        (∑ i : Fin 4, lam i) • (-c) + ∑ i : Fin 4, lam i • x i := by
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.sum_smul]
    dsimp [T]
    rw [h1, hlam_sum, one_smul, hbal_eq, neg_add_cancel]
  · intro i
    rw [hR'_eq]
    have hx_dist : dist c (x i) = R := by
      rw [hR_def]; exact (Metric.mem_circumcenterContactSet.mp (hx' i)).2
    have hpt : T.points i = -(c - x i) := by dsimp [T]; abel
    rw [hpt, norm_neg, ← dist_eq_norm, hx_dist]
  · intro i
    refine mem_translateBody.mpr ?_
    have hxi : x i ∈ (K : Set E3) := (Metric.mem_circumcenterContactSet.mp (hx' i)).1
    have hpt : T.points i - (-c) = x i := by dsimp [T]; abel
    rwa [hpt]

private lemma volume_gt_target_of_origin_centered
    {K' : ConvexBody E3} (hw' : K'.HasConstantWidth 1)
    (hc'_eq : Metric.circumcenter K'.nonempty K'.isCompact.isBounded = 0)
    (R : ℝ)
    (hR'_eq : Metric.circumradius (K' : Set E3)
      (Metric.circumcenter K'.nonempty K'.isCompact.isBounded) = R)
    (hR_ge : RZero ≤ R)
    (T : Affine.Simplex ℝ E3 3) (lam : Fin 4 → ℝ)
    (hlam_pos : ∀ i, 0 < lam i)
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2)
    (hlam_sum : ∑ i, lam i = 1)
    (hbal' : ∑ i, lam i • T.points i = 0)
    (hsph_R : ∀ i, ‖T.points i‖ = R)
    (hverts' : ∀ i, T.points i ∈ (K' : Set E3)) :
    (1651 / 4000 : ℝ) < volume.real (K' : Set E3) := by
  have hdiam' : ∀ i j, ‖T.points i - T.points j‖ ≤ 1 := fun i j ↦ by
    rw [← dist_eq_norm, ← hw'.diam_coe]
    exact Metric.dist_le_diam_of_mem K'.isCompact.isBounded (hverts' i) (hverts' j)
  have hsph_0 : ∀ i, ‖T.points i - (0 : E3)‖ = R := fun i ↦ by
    rw [sub_zero]; exact hsph_R i
  have hbal_0 : ∑ i, lam i • (T.points i - (0 : E3)) = 0 := by
    simp only [sub_zero]; exact hbal'
  have hD_le_D0 : totalDeficit T.points ≤ DZero :=
    totalDeficit_le_DZero hsph_0 hdiam' hlam_le hlam_sum hbal_0 hR_ge
  have hD_le_06 : totalDeficit T.points ≤ 6 / 100 := hD_le_D0.trans DZero_lt.le
  have hD_nn : 0 ≤ totalDeficit T.points := totalDeficit_nonneg hdiam'
  have hmono : nearJungBound DZero ≤ nearJungBound (totalDeficit T.points) :=
    nearJungBound_antitoneOn ⟨hD_nn, hD_le_06⟩ ⟨DZero_pos.le, DZero_lt.le⟩ hD_le_D0
  have hR'_609 : (609 / 1000 : ℝ) ≤ Metric.circumradius (K' : Set E3)
      (Metric.circumcenter K'.nonempty K'.isCompact.isBounded) := by
    rw [hR'_eq]; exact le_trans sixZeroNine_le_RZero hR_ge
  have hsph' : ∀ i, ‖T.points i‖ = Metric.circumradius (K' : Set E3)
      (Metric.circumcenter K'.nonempty K'.isCompact.isBounded) := by
    intro i; rw [hR'_eq]; exact hsph_R i
  have hgeom : nearJungBound (totalDeficit T.points) ≤ volume.real (K' : Set E3) :=
    nearJung_geometric_estimate hw' hc'_eq hR'_609
      T lam hlam_pos hlam_sum hbal' hsph' hverts' hD_le_06
  exact lt_of_lt_of_le nearJungBound_DZero_gt_target (le_trans hmono hgeom)

/-- **Near-Jung circumradius volume lower bound (`\eqref{eq:near-jung-final}`)**: every convex
body `K ⊆ ℝ³` of constant width `1` with minimal circumradius `RZero ≤ R` (`0.610388 ≤ R`)
satisfies `1651 / 4000 < volume.real K`. -/
theorem volume_gt_target_of_RZero_le_circumradius
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (hR : RZero ≤ Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded)) :
    (1651 / 4000 : ℝ) < volume.real (K : Set E3) := by
  obtain ⟨c, T, lam, hc'_eq, hR'_ge, hlam_pos, hlam_le, hlam_sum, hbal', hsph', hverts'⟩ :=
    exists_origin_centered_contact_simplex hw hR
  rw [← volume_real_translateBody (-c) K]
  exact volume_gt_target_of_origin_centered (hasConstantWidth_translateBody hw)
    hc'_eq _ rfl hR'_ge T lam hlam_pos hlam_le hlam_sum hbal' hsph' hverts'

/-- **Unit-width Blaschke--Lebesgue lower bound**: every convex body `K ⊆ ℝ³` of constant
width `1` satisfies `1651 / 4000 < volume.real K`. -/
theorem volume_gt_target_of_hasConstantWidth_one
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) :
    (1651 / 4000 : ℝ) < volume.real (K : Set E3) := by
  rcases le_or_gt
      (Metric.circumradius (K : Set E3)
        (Metric.circumcenter K.nonempty K.isCompact.isBounded))
      RZero with hle | hgt
  · exact volume_gt_target_of_circumradius_le_RZero hw hle
  · exact volume_gt_target_of_RZero_le_circumradius hw hgt.le

private lemma volume_real_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E3) :
    volume.real ((c • K : ConvexBody E3) : Set E3) = c ^ 3 * volume.real (K : Set E3) := by
  have hcoe : ((c • K : ConvexBody E3) : Set E3) = c • (K : Set E3) := rfl
  rw [hcoe, Measure.real_def, Measure.real_def, Measure.addHaar_smul volume c (K : Set E3),
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hc 3),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc 3)]

/-- **Strict main theorem (`thm:main`, `\eqref{eq:main}`)**: every convex body `K ⊆ ℝ³` of
constant width `w > 0` satisfies `(1651 / 4000) * w ^ 3 < volume.real K`. -/
theorem volume_gt_blaschke_lebesgue_bound {K : ConvexBody E3} {w : ℝ}
    (hw0 : 0 < w) (hw : K.HasConstantWidth w) :
    (1651 / 4000 : ℝ) * w ^ 3 < volume.real (K : Set E3) := by
  have hw_inv_nonneg : 0 ≤ w⁻¹ := inv_nonneg.mpr hw0.le
  have hK1 : (w⁻¹ • K).HasConstantWidth 1 := by
    have h := PaperLib.ConvexBody.HasConstantWidth.smul_of_nonneg hw hw_inv_nonneg
    rwa [inv_mul_cancel₀ hw0.ne'] at h
  have h1 := volume_gt_target_of_hasConstantWidth_one hK1
  rw [volume_real_smul_of_nonneg hw_inv_nonneg K] at h1
  have hw3_pos : 0 < w ^ 3 := pow_pos hw0 3
  have hmul := mul_lt_mul_of_pos_right h1 hw3_pos
  have hcancel : (w⁻¹ ^ 3 * volume.real (K : Set E3)) * w ^ 3 = volume.real (K : Set E3) := by
    calc (w⁻¹ ^ 3 * volume.real (K : Set E3)) * w ^ 3
        = (w⁻¹ * w) ^ 3 * volume.real (K : Set E3) := by ring
      _ = 1 ^ 3 * volume.real (K : Set E3) := by rw [inv_mul_cancel₀ hw0.ne']
      _ = volume.real (K : Set E3) := by ring
  rwa [hcancel] at hmul

/-- **Main theorem (`thm:main`, `\eqref{eq:main}`)**: every convex body `K ⊆ ℝ³` of constant
width `w > 0` satisfies `(1651 / 4000) * w ^ 3 ≤ volume.real K`. -/
theorem volume_ge_blaschke_lebesgue_bound {K : ConvexBody E3} {w : ℝ}
    (hw0 : 0 < w) (hw : K.HasConstantWidth w) :
    (1651 / 4000 : ℝ) * w ^ 3 ≤ volume.real (K : Set E3) :=
  (volume_gt_blaschke_lebesgue_bound hw0 hw).le

/-! ### 3. Minimum Constant-Width Volume Function `m_3(w)` (Section 1) -/

/-- The minimum volume `m_3(w) = inf { Vol(K) : K ⊆ ℝ³ is a convex body of constant width w }`
among three-dimensional convex bodies of constant width `w` (Section 1). -/
noncomputable def infVolumeConstantWidth (w : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth w ∧ volume.real (K : Set E3) = v }

/-- Definitional unfolding of `infVolumeConstantWidth`. -/
theorem infVolumeConstantWidth_def (w : ℝ) :
    infVolumeConstantWidth w =
      sInf { v : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth w ∧ volume.real (K : Set E3) = v } :=
  rfl

/-- Homogeneity `m_3(w) = w^3 m_3(1)` for `w ≥ 0` (Section 1). -/
theorem infVolumeConstantWidth_scaling {w : ℝ} (hw : 0 ≤ w) :
    infVolumeConstantWidth w = w ^ 3 * infVolumeConstantWidth 1 := by
  rcases eq_or_lt_of_le hw with rfl | hw0
  · simp only [zero_pow (by decide : 3 ≠ 0), zero_mul]
    rw [infVolumeConstantWidth_def]
    have hset :
        { v : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth 0 ∧ volume.real (K : Set E3) = v } =
          {0} := by
      ext v
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨K, hK0, rfl⟩
        have hdiam : Metric.diam (K : Set E3) = 0 := hK0.diam_coe
        obtain ⟨x₀, hx₀⟩ := K.nonempty
        have hsub : (K : Set E3) ⊆ {x₀} := fun x hx ↦ by
          rw [mem_singleton_iff, ← dist_eq_zero]
          exact le_antisymm (hdiam ▸ Metric.dist_le_diam_of_mem K.isCompact.isBounded hx hx₀)
            dist_nonneg
        rw [measureReal_def]
        have hvol0 : volume (K : Set E3) = 0 :=
          measure_mono_null hsub (measure_singleton x₀)
        simp [hvol0]
      · rintro rfl
        have hball0 : (ConvexBody.closedBall (0 : E3) 0 le_rfl).HasConstantWidth 0 := by
          have h : (ConvexBody.closedBall (0 : E3) 0 le_rfl).HasConstantWidth (2 * 0) :=
            ConvexBody.hasConstantWidth_closedBall (0 : E3) le_rfl
          rwa [mul_zero] at h
        exact ⟨ConvexBody.closedBall (0 : E3) 0 le_rfl, hball0, by simp [measureReal_def]⟩
    rw [hset, csInf_singleton]
  · rw [infVolumeConstantWidth_def, infVolumeConstantWidth_def]
    have hset :
        { v : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth w ∧ volume.real (K : Set E3) = v } =
          (fun u : ℝ ↦ w ^ 3 * u) ''
            { u : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth 1 ∧
              volume.real (K : Set E3) = u } := by
      ext v
      simp only [mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨K, hKw, rfl⟩
        refine ⟨volume.real ((w⁻¹ • K : ConvexBody E3) : Set E3),
          ⟨w⁻¹ • K, ?_, rfl⟩, ?_⟩
        · have h := PaperLib.ConvexBody.HasConstantWidth.smul_of_nonneg hKw
            (inv_nonneg.mpr hw0.le)
          rwa [inv_mul_cancel₀ hw0.ne'] at h
        · rw [volume_real_smul_of_nonneg (inv_nonneg.mpr hw0.le) K]
          calc w ^ 3 * (w⁻¹ ^ 3 * volume.real (K : Set E3))
              = (w * w⁻¹) ^ 3 * volume.real (K : Set E3) := by ring
            _ = 1 ^ 3 * volume.real (K : Set E3) := by rw [mul_inv_cancel₀ hw0.ne']
            _ = volume.real (K : Set E3) := by ring
      · rintro ⟨u, ⟨K, hK1, rfl⟩, rfl⟩
        refine ⟨w • K, ?_, ?_⟩
        · simpa using PaperLib.ConvexBody.HasConstantWidth.smul_of_nonneg hK1 hw0.le
        · exact volume_real_smul_of_nonneg hw0.le K
    rw [hset]
    have hmono : Monotone (fun u : ℝ ↦ w ^ 3 * u) :=
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h (pow_nonneg hw0.le 3)
    have hball1 :
        (ConvexBody.closedBall (0 : E3) (1 / 2) (by norm_num)).HasConstantWidth 1 := by
      have h : (ConvexBody.closedBall (0 : E3) (1 / 2) (by norm_num)).HasConstantWidth
          (2 * (1 / 2)) :=
        ConvexBody.hasConstantWidth_closedBall (0 : E3) (by norm_num)
      rwa [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h
    have hne : { u : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth 1 ∧
        volume.real (K : Set E3) = u }.Nonempty :=
      ⟨volume.real ((ConvexBody.closedBall (0 : E3) (1 / 2) (by norm_num) :
        ConvexBody E3) : Set E3), ConvexBody.closedBall (0 : E3) (1 / 2) (by norm_num), hball1, rfl⟩
    have hbdd : BddBelow { u : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth 1 ∧
        volume.real (K : Set E3) = u } :=
      ⟨0, by rintro _ ⟨K, _, rfl⟩; exact measureReal_nonneg⟩
    exact (Monotone.map_csInf_of_continuousAt
      (continuous_const.mul continuous_id).continuousAt hmono hne hbdd).symm

/-- **Infimum volume lower bound (`Section 1`, `\eqref{eq:main}`)**: for every `w > 0`,
`0.41275 * w ^ 3 ≤ m_3(w)`. -/
theorem infVolumeConstantWidth_ge {w : ℝ} (hw : 0 < w) :
    (1651 / 4000 : ℝ) * w ^ 3 ≤ infVolumeConstantWidth w := by
  rw [infVolumeConstantWidth_def]
  have hball_w :
      (ConvexBody.closedBall (0 : E3) (w / 2) (by positivity)).HasConstantWidth w := by
    have h : (ConvexBody.closedBall (0 : E3) (w / 2) (by positivity)).HasConstantWidth
        (2 * (w / 2)) :=
      ConvexBody.hasConstantWidth_closedBall (0 : E3) (by positivity)
    rwa [show 2 * (w / 2) = w by ring] at h
  have hne : { v : ℝ | ∃ K : ConvexBody E3, K.HasConstantWidth w ∧
      volume.real (K : Set E3) = v }.Nonempty :=
    ⟨volume.real ((ConvexBody.closedBall (0 : E3) (w / 2) (by positivity) :
      ConvexBody E3) : Set E3),
      ConvexBody.closedBall (0 : E3) (w / 2) (by positivity), hball_w, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨K, hKw, rfl⟩
  exact volume_ge_blaschke_lebesgue_bound hw hKw

end Papers.arxiv_2610_13964
