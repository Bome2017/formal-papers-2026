module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19877.CutCellMesh

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Concrete 4-Cell Diagonal Cut-Cell Mesh Witness

Constructs `cutSquare4Mesh`, a concrete 4-cell, 13-face polygonal cut-cell mesh on the 2D domain
`cutSquareDomain = (0, 2)² ∩ {x₀ + x₁ < 9/4}` obtained from a `2 × 2` unit Cartesian grid cut by
an oblique reflecting wall `x₀ + x₁ = 9/4`, and establishes exact cell areas, background cell
areas, face lengths, normal orientations, and diameter bounds.

## Main declarations

* `Papers.arxiv_2601_19877.gridPt`, `Papers.arxiv_2601_19877.cutSquareDomain`,
  `Papers.arxiv_2601_19877.smallCellIdx`, `Papers.arxiv_2601_19877.cutSquare4Mesh`
* `Papers.arxiv_2601_19877.cutSquare4Mesh_bgMeasure`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_cellMeasure_zero`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_cellMeasure_one`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_cellMeasure_two`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_cellMeasure_three`
* `Papers.arxiv_2601_19877.cutSquare4Mesh_intFaces`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_extFaces`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_cellFaces_three`,
  `Papers.arxiv_2601_19877.cutSquare4Mesh_faceCount_three`,
  `Papers.arxiv_2601_19877.diam_cell_three_sq_le`

## Source correspondence

* `main.tex`:
  concrete cut-cell mesh witness with small cut cell (`α = 1/32 < 1/2`) incident to both internal
  faces and a diagonal reflecting boundary face.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Planar Geometry, Segment Length, and Area Helpers -/

/-- Point `(a, b)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def gridPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- First coordinate of `gridPt a b`. -/
@[simp] theorem gridPt_apply_zero (a b : ℝ) : gridPt a b 0 = a := by rfl

/-- Second coordinate of `gridPt a b`. -/
@[simp] theorem gridPt_apply_one (a b : ℝ) : gridPt a b 1 = b := by rfl

private lemma inner_gridPt (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪x, gridPt a b⟫ = x 0 * a + x 1 * b := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]; ring

private lemma norm_gridPt_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖gridPt a b‖ = 1 := by
  have hsq : ‖gridPt a b‖ ^ 2 = 1 := by
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (gridPt a b)]

private lemma dist_gridPt (a₁ b₁ a₂ b₂ : ℝ) :
    dist (gridPt a₁ b₁) (gridPt a₂ b₂) = Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma gridPt_ne_of_zero_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    gridPt a₁ b₁ ≠ gridPt a₂ b₂ :=
  fun heq ↦ h (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq)

private lemma gridPt_ne_of_one_ne {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) :
    gridPt a₁ b₁ ≠ gridPt a₂ b₂ :=
  fun heq ↦ h (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq)

private lemma gridPt_ne_of_or {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    gridPt a₁ b₁ ≠ gridPt a₂ b₂ :=
  h.elim gridPt_ne_of_zero_ne gridPt_ne_of_one_ne

private lemma forall_fin3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin4 (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin5 (P : Fin 5 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mem_segment_gridPt_graph_iff {a b α β : ℝ} (hab : a ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segment ℝ (gridPt a (α * a + β)) (gridPt b (α * b + β)) ↔
      x 1 = α * x 0 + β ∧ a ≤ x 0 ∧ x 0 ≤ b := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨by simp; ring, by simp; nlinarith, by simp; nlinarith⟩
  · rintro ⟨hx1, hx0a, hx0b⟩
    by_cases heq : a = b
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      subst heq
      have hx0 : x 0 = a := le_antisymm hx0b hx0a
      ext k; fin_cases k <;> simp [hx0, hx1]
    · have hpos : 0 < b - a := sub_pos.2 (lt_of_le_of_ne hab heq)
      have h0 : ((x 0 - a) / (b - a)) * (b - a) = x 0 - a := div_mul_cancel₀ _ hpos.ne'
      refine ⟨(x 0 - a) / (b - a), ⟨div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).2 (by linarith)⟩, ?_⟩
      ext k; fin_cases k
      · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, gridPt_apply_zero,
          smul_eq_mul]
        calc (1 - (x 0 - a) / (b - a)) * a + (x 0 - a) / (b - a) * b
            = a + ((x 0 - a) / (b - a)) * (b - a) := by ring
          _ = x 0 := by rw [h0]; ring
      · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, gridPt_apply_one,
          smul_eq_mul, hx1]
        calc (1 - (x 0 - a) / (b - a)) * (α * a + β) + (x 0 - a) / (b - a) * (α * b + β)
            = α * (a + ((x 0 - a) / (b - a)) * (b - a)) + β := by ring
          _ = α * x 0 + β := by rw [h0]; ring

private lemma mem_segment_horiz_iff {a b c : ℝ} (hab : a ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segment ℝ (gridPt a c) (gridPt b c) ↔ x 1 = c ∧ a ≤ x 0 ∧ x 0 ≤ b := by
  simpa using mem_segment_gridPt_graph_iff (α := 0) (β := c) hab x

private def coordSwapMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := gridPt (x 1) (x 0)
  map_add' x y := by ext k; fin_cases k <;> simp
  map_smul' r x := by ext k; fin_cases k <;> simp

private lemma coordSwapMap_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    coordSwapMap (coordSwapMap x) = x := by
  ext k; fin_cases k <;> simp [coordSwapMap]

private lemma coordSwapMap_gridPt (a b : ℝ) : coordSwapMap (gridPt a b) = gridPt b a := by
  ext k; fin_cases k <;> simp [coordSwapMap]

private lemma mem_segment_vert_iff {c a b : ℝ} (hab : a ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segment ℝ (gridPt c a) (gridPt c b) ↔ x 0 = c ∧ a ≤ x 1 ∧ x 1 ≤ b := by
  have hswap : x ∈ segment ℝ (gridPt c a) (gridPt c b) ↔
      coordSwapMap x ∈ segment ℝ (gridPt a c) (gridPt b c) := by
    simp only [segment_eq_image, mem_image]
    refine ⟨fun ⟨t, ht, heq⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, heq⟩ ↦ ⟨t, ht, ?_⟩⟩
    · simpa [map_add, map_smul, coordSwapMap_gridPt] using congrArg coordSwapMap heq
    · simpa [map_add, map_smul, coordSwapMap_gridPt, coordSwapMap_involutive] using
        congrArg coordSwapMap heq
  rw [hswap, mem_segment_horiz_iff hab]
  simp [coordSwapMap]

private lemma mem_segment_diag_iff {a b s : ℝ} (hab : a ≤ b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segment ℝ (gridPt a (s - a)) (gridPt b (s - b)) ↔ x 0 + x 1 = s ∧ a ≤ x 0 ∧ x 0 ≤ b := by
  have h := mem_segment_gridPt_graph_iff (α := -1) (β := s) hab x
  have ha : (-1 : ℝ) * a + s = s - a := by ring
  have hb : (-1 : ℝ) * b + s = s - b := by ring
  rw [ha, hb] at h
  exact h.trans ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, h2, h3⟩⟩

private lemma mem_segment_diag_eq_iff {a b a' b' s : ℝ} (hab : a ≤ b)
    (ha' : s - a = a') (hb' : s - b = b') (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segment ℝ (gridPt a a') (gridPt b b') ↔ x 0 + x 1 = s ∧ a ≤ x 0 ∧ x 0 ≤ b := by
  subst ha'; subst hb'
  exact mem_segment_diag_iff hab x

private lemma real_euclideanHausdorffMeasure_segment (p q : EuclideanSpace ℝ (Fin 2)) :
    (μHE[1]).real (segment ℝ p q) = dist p q := by
  rw [Measure.real, MeasureTheory.Measure.euclideanHausdorffMeasure_one,
    MeasureTheory.hausdorffMeasure_segment, dist_edist]

private lemma euclideanHausdorffMeasure_segment_pos {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) : 0 < μHE[1] (segment ℝ p q) := by
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one,
    MeasureTheory.hausdorffMeasure_segment]
  exact edist_pos.2 hpq

private lemma euclideanHausdorffMeasure_subsingleton_eq_zero
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Subsingleton) :
    μHE[1] S = 0 := by
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
  rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact measure_empty
  · rw [← segment_same ℝ x, MeasureTheory.hausdorffMeasure_segment, edist_self]

private lemma volume_hyperplane_eq_zero (n : EuclideanSpace ℝ (Fin 2)) (hn : n ≠ 0) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | ⟪x, n⟫ = c} = 0 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | ⟪x, n⟫ = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
          real_inner_smul_left, inner_sub_left] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  have hne : H ≠ ⊤ := fun htop ↦ by
    have h1 : ((c + 1) / ‖n‖ ^ 2) • n ∈ H := by rw [htop]; trivial
    change ⟪((c + 1) / ‖n‖ ^ 2) • n, n⟫ = c at h1
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hn))] at h1
    linarith
  exact Measure.addHaar_affineSubspace volume H hne

private lemma continuous_coordSum :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1 :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous.add (EuclideanSpace.proj (1 : Fin 2)).continuous

private lemma volume_diag_inter_eq_zero (S : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    volume (S ∩ {x | x 0 + x 1 = s}) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (volume_hyperplane_eq_zero (gridPt 1 1)
      (fun h0 ↦ (one_ne_zero (α := ℝ))
        (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0)) s)
  simp only [mem_ofPred_eq, inner_gridPt, mul_one]
  exact hx.2

private def box2D (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d}

private lemma isOpen_box2D (a b c d : ℝ) : IsOpen (box2D a b c d) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h : IsOpen (({x : EuclideanSpace ℝ (Fin 2) | a < x 0} ∩ {x | x 0 < b}) ∩
      ({x | c < x 1} ∩ {x | x 1 < d})) :=
    ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))
  convert h using 1
  ext x; simp [box2D, and_assoc]

private lemma isBounded_box2D (a b c d : ℝ) : Bornology.IsBounded (box2D a b c d) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨|a| + |b| + |c| + |d| + 1, fun x hx ↦ ?_⟩
  simp only [box2D, mem_ofPred_eq] at hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h0 : |x 0| ≤ |a| + |b| := abs_le.2
    ⟨by linarith [hx.1, neg_abs_le a, abs_nonneg b],
     by linarith [hx.2.1, le_abs_self b, abs_nonneg a]⟩
  have h1 : |x 1| ≤ |c| + |d| := abs_le.2
    ⟨by linarith [hx.2.2.1, neg_abs_le c, abs_nonneg d],
     by linarith [hx.2.2.2, le_abs_self d, abs_nonneg c]⟩
  have h0sq : x 0 ^ 2 ≤ (|a| + |b|) ^ 2 := by
    nlinarith [(abs_le.1 h0).1, (abs_le.1 h0).2, abs_nonneg a, abs_nonneg b]
  have h1sq : x 1 ^ 2 ≤ (|c| + |d|) ^ 2 := by
    nlinarith [(abs_le.1 h1).1, (abs_le.1 h1).2, abs_nonneg c, abs_nonneg d]
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ (|a| + |b| + |c| + |d| + 1) ^ 2 := by
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma volume_box2D {a b c d : ℝ} (hab : a ≤ b) :
    volume (box2D a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hemp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hpre : box2D a b c d = e ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext x
    simp only [box2D, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioo, e,
      MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]
    tauto
  rw [hpre, hemp.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.ofReal_mul (sub_nonneg.2 hab)]

private lemma volume_box2D_pos {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    0 < volume (box2D a b c d) := by
  rw [volume_box2D hab.le]
  exact ENNReal.ofReal_pos.2 (mul_pos (sub_pos.2 hab) (sub_pos.2 hcd))

private noncomputable def diagSwapLinearIsometry :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := gridPt (-x 1) (-x 0)
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp
  invFun x := gridPt (-x 1) (-x 0)
  left_inv x := by ext k; fin_cases k <;> simp
  right_inv x := by ext k; fin_cases k <;> simp
  norm_map' x := by
    dsimp
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, gridPt_apply_zero, gridPt_apply_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    ring_nf

private lemma volume_box2D_diag_half (a b δ : ℝ) (hδ : 0 < δ) :
    volume.real (box2D a (a + δ) b (b + δ) ∩ {x | x 0 + x 1 < a + b + δ}) = δ ^ 2 / 2 ∧
    volume.real (box2D a (a + δ) b (b + δ) ∩ {x | a + b + δ < x 0 + x 1}) = δ ^ 2 / 2 := by
  let s := a + b + δ
  let S := box2D a (a + δ) b (b + δ)
  let S_lt := S ∩ {x | x 0 + x 1 < s}
  let S_gt := S ∩ {x | s < x 0 + x 1}
  let S_eq := S ∩ {x | x 0 + x 1 = s}
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ diagSwapLinearIsometry x + gridPt s s
  have hT_mp : MeasurePreserving T volume volume :=
    (measurePreserving_add_right volume (gridPt s s)).comp diagSwapLinearIsometry.measurePreserving
  have hT_pre : T ⁻¹' S_lt = S_gt := by
    ext x
    simp only [S_lt, S_gt, S, box2D, mem_preimage, mem_inter_iff, mem_ofPred_eq, T,
      PiLp.add_apply, diagSwapLinearIsometry, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, gridPt_apply_zero, gridPt_apply_one, s]
    constructor <;> intro h <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      linarith [h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2]
  have hS_lt_meas : MeasurableSet S_lt :=
    (isOpen_box2D _ _ _ _).measurableSet.inter
      (isOpen_lt continuous_coordSum continuous_const).measurableSet
  have hS_gt_meas : MeasurableSet S_gt :=
    (isOpen_box2D _ _ _ _).measurableSet.inter
      (isOpen_lt continuous_const continuous_coordSum).measurableSet
  have hS_eq_meas : MeasurableSet S_eq :=
    (isOpen_box2D _ _ _ _).measurableSet.inter
      (isClosed_eq continuous_coordSum continuous_const).measurableSet
  have hvol_eq : volume S_gt = volume S_lt := by
    rw [← hT_pre, hT_mp.measure_preimage hS_lt_meas.nullMeasurableSet]
  have hunion : S = S_lt ∪ (S_gt ∪ S_eq) := by
    ext x
    simp only [S_lt, S_gt, S_eq, mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    rcases lt_trichotomy (x 0 + x 1) s with hlt | heq | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr (Or.inr ⟨hx, heq⟩)
    · exact Or.inr (Or.inl ⟨hx, hgt⟩)
  have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [S_lt, S_gt, S_eq, mem_union, mem_inter_iff, mem_ofPred_eq] at hx1 hx2
      rcases hx2 with hx2 | hx2 <;> linarith [hx1.2, hx2.2]
  have hdisj2 : Disjoint S_gt S_eq :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [S_gt, S_eq, mem_inter_iff, mem_ofPred_eq] at hx1 hx2; linarith [hx1.2, hx2.2]
  have htot : volume S = 2 * volume S_lt := by
    rw [hunion, measure_union hdisj1 (hS_gt_meas.union hS_eq_meas),
      measure_union hdisj2 hS_eq_meas, volume_diag_inter_eq_zero S s, add_zero, hvol_eq, two_mul]
  have hS_vol : volume S = ENNReal.ofReal (δ * δ) := by
    dsimp [S]; rw [volume_box2D (by linarith)]; ring_nf
  have hreal : δ * δ = 2 * (volume S_lt).toReal := by
    have h1 := congrArg ENNReal.toReal htot
    rwa [hS_vol, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] at h1
  exact ⟨by dsimp [Measure.real]; linarith [sq δ],
    by dsimp [Measure.real]; rw [hvol_eq]; linarith [sq δ]⟩

/-! ### 2. Domain `cutSquareDomain` and 4-Cell Mesh `cutSquare4Mesh` -/

/-- The 2D polygonal domain `(0, 2)² ∩ {x₀ + x₁ < 9/4}` cut by an oblique reflecting wall. -/
def cutSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ x 0 + x 1 < 9 / 4}

/-- Membership in `cutSquareDomain`. -/
@[simp] theorem mem_cutSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cutSquareDomain ↔ 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 2 ∧ x 0 + x 1 < 9 / 4 :=
  Iff.rfl

/-- Index `3 : Fin 4` of the small triangular cut cell `(1, 2)² ∩ {x₀ + x₁ < 9/4}` of area
`1/32`. -/
@[expose] def smallCellIdx : Fin 4 := 3

/-- `smallCellIdx` equals cell index `3`. -/
@[simp] theorem smallCellIdx_eq : smallCellIdx = 3 := rfl

private def nDiag : EuclideanSpace ℝ (Fin 2) :=
  gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2)

private def cDiag : ℝ := (9 / 4) / Real.sqrt 2

private lemma inner_nDiag_lt_cDiag_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, nDiag⟫ < cDiag ↔ x 0 + x 1 < 9 / 4 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp only [nDiag, cDiag, inner_gridPt]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_right h hs
    have h1 : (x 0 * (1 / Real.sqrt 2) + x 1 * (1 / Real.sqrt 2)) * Real.sqrt 2 = x 0 + x 1 := by
      field_simp
    have h2 : (9 / 4) / Real.sqrt 2 * Real.sqrt 2 = 9 / 4 := div_mul_cancel₀ _ hs.ne'
    linarith
  · have hdiv := div_lt_div_of_pos_right h hs
    have h1 : (x 0 + x 1) / Real.sqrt 2 =
        x 0 * (1 / Real.sqrt 2) + x 1 * (1 / Real.sqrt 2) := by ring
    linarith

private lemma inner_nDiag_eq_cDiag_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, nDiag⟫ = cDiag ↔ x 0 + x 1 = 9 / 4 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp only [nDiag, cDiag, inner_gridPt]
  constructor <;> intro h
  · have hmul := congrArg (· * Real.sqrt 2) h
    have h1 : (x 0 * (1 / Real.sqrt 2) + x 1 * (1 / Real.sqrt 2)) * Real.sqrt 2 = x 0 + x 1 := by
      field_simp
    have h2 : (9 / 4) / Real.sqrt 2 * Real.sqrt 2 = 9 / 4 := div_mul_cancel₀ _ hs.ne'
    linarith
  · calc x 0 * (1 / Real.sqrt 2) + x 1 * (1 / Real.sqrt 2)
        = (x 0 + x 1) / Real.sqrt 2 := by ring
      _ = (9 / 4) / Real.sqrt 2 := by rw [h]

private lemma inner_nDiag_le_cDiag_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, nDiag⟫ ≤ cDiag ↔ x 0 + x 1 ≤ 9 / 4 := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, inner_nDiag_lt_cDiag_iff, inner_nDiag_eq_cDiag_iff]

private def meshCell : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => box2D 0 1 0 1
  | 1 => box2D 1 2 0 1 ∩ {x | x 0 + x 1 < 9 / 4}
  | 2 => box2D 0 1 1 2 ∩ {x | x 0 + x 1 < 9 / 4}
  | 3 => {x | 1 < x 0 ∧ 1 < x 1 ∧ x 0 + x 1 < 9 / 4}

private lemma meshCell_three_eq_box_inter :
    meshCell 3 = box2D 1 (5 / 4) 1 (5 / 4) ∩ {x | x 0 + x 1 < 9 / 4} := by
  ext x
  simp only [meshCell, box2D, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by linarith, h2, by linarith⟩, h3⟩,
    fun ⟨⟨h1, _, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private def polyNormals4 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![gridPt (-1) 0, gridPt 1 0, gridPt 0 (-1), gridPt 0 1]

private def polyNormals5 : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![gridPt (-1) 0, gridPt 1 0, gridPt 0 (-1), gridPt 0 1, nDiag]

private def polyNormals3 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![gridPt (-1) 0, gridPt 0 (-1), nDiag]

private def polyConsts0 : Fin 4 → ℝ := ![0, 1, 0, 1]
private def polyConsts1 : Fin 5 → ℝ := ![-1, 2, 0, 1, cDiag]
private def polyConsts2 : Fin 5 → ℝ := ![0, 1, -1, 2, cDiag]
private def polyConsts3 : Fin 3 → ℝ := ![-1, -1, cDiag]
private def polyConstsDom : Fin 5 → ℝ := ![0, 2, 0, 2, cDiag]

private lemma norm_polyNormals4 (i : Fin 4) : ‖polyNormals4 i‖ = 1 := by
  fin_cases i <;> exact norm_gridPt_eq_one (by norm_num)

private lemma norm_polyNormals5 (i : Fin 5) : ‖polyNormals5 i‖ = 1 := by
  fin_cases i <;> exact norm_gridPt_eq_one (by norm_num)

private lemma norm_polyNormals3 (i : Fin 3) : ‖polyNormals3 i‖ = 1 := by
  fin_cases i <;> exact norm_gridPt_eq_one (by norm_num)

private lemma pairwise_polyNormals4 : Pairwise fun i j ↦ polyNormals4 i ≠ polyNormals4 j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals first
    | exact gridPt_ne_of_zero_ne (by dsimp [polyNormals4]; linarith)
    | exact gridPt_ne_of_one_ne (by dsimp [polyNormals4]; linarith)

private lemma pairwise_polyNormals5 : Pairwise fun i j ↦ polyNormals5 i ≠ polyNormals5 j := by
  have hs : 0 < 1 / Real.sqrt 2 := by positivity
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals first
    | exact gridPt_ne_of_zero_ne (by dsimp [polyNormals5, nDiag]; linarith)
    | exact gridPt_ne_of_one_ne (by dsimp [polyNormals5, nDiag]; linarith)

private lemma pairwise_polyNormals3 : Pairwise fun i j ↦ polyNormals3 i ≠ polyNormals3 j := by
  have hs : 0 < 1 / Real.sqrt 2 := by positivity
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals exact gridPt_ne_of_zero_ne (by dsimp [polyNormals3, nDiag]; linarith)

private lemma meshCell_zero_eq_poly :
    meshCell 0 = openPolyhedron polyNormals4 polyConsts0 := by
  ext x; rw [mem_openPolyhedron_iff, forall_fin4]
  dsimp [polyNormals4, polyConsts0]
  simp only [meshCell, box2D, inner_gridPt, mem_ofPred_eq]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma meshCell_one_eq_poly :
    meshCell 1 = openPolyhedron polyNormals5 polyConsts1 := by
  ext x; rw [mem_openPolyhedron_iff, forall_fin5]
  dsimp [polyNormals5, polyConsts1]
  simp only [meshCell, box2D, mem_inter_iff, inner_gridPt, inner_nDiag_lt_cDiag_iff, mem_ofPred_eq]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, h5⟩⟩

private lemma meshCell_two_eq_poly :
    meshCell 2 = openPolyhedron polyNormals5 polyConsts2 := by
  ext x; rw [mem_openPolyhedron_iff, forall_fin5]
  dsimp [polyNormals5, polyConsts2]
  simp only [meshCell, box2D, mem_inter_iff, inner_gridPt, inner_nDiag_lt_cDiag_iff, mem_ofPred_eq]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, h5⟩⟩

private lemma meshCell_three_eq_poly :
    meshCell 3 = openPolyhedron polyNormals3 polyConsts3 := by
  ext x; rw [mem_openPolyhedron_iff, forall_fin3]
  dsimp [polyNormals3, polyConsts3]
  simp only [meshCell, inner_gridPt, inner_nDiag_lt_cDiag_iff, mem_ofPred_eq]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma cutSquareDomain_eq_poly :
    cutSquareDomain = openPolyhedron polyNormals5 polyConstsDom := by
  ext x; rw [mem_openPolyhedron_iff, forall_fin5]
  dsimp [polyNormals5, polyConstsDom]
  simp only [cutSquareDomain, inner_gridPt, inner_nDiag_lt_cDiag_iff, mem_ofPred_eq]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma isOpen_meshCell (E : Fin 4) : IsOpen (meshCell E) := by
  fin_cases E
  · change IsOpen (meshCell 0); rw [meshCell_zero_eq_poly]; exact isOpen_openPolyhedron _ _
  · change IsOpen (meshCell 1); rw [meshCell_one_eq_poly]; exact isOpen_openPolyhedron _ _
  · change IsOpen (meshCell 2); rw [meshCell_two_eq_poly]; exact isOpen_openPolyhedron _ _
  · change IsOpen (meshCell 3); rw [meshCell_three_eq_poly]; exact isOpen_openPolyhedron _ _

private lemma meshCell_nonempty (E : Fin 4) : (meshCell E).Nonempty := by
  fin_cases E
  · exact ⟨gridPt (1 / 2) (1 / 2), by simp [meshCell, box2D]; norm_num⟩
  · exact ⟨gridPt (5 / 4) (1 / 2), by simp [meshCell, box2D]; norm_num⟩
  · exact ⟨gridPt (1 / 2) (5 / 4), by simp [meshCell, box2D]; norm_num⟩
  · exact ⟨gridPt (17 / 16) (17 / 16), by simp [meshCell]; norm_num⟩

private lemma closure_meshCell_zero :
    closure (meshCell 0) = {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  rw [meshCell_zero_eq_poly,
    closure_openPolyhedron_eq_closedPolyhedron (meshCell_zero_eq_poly ▸ meshCell_nonempty 0)]
  ext x; rw [mem_closedPolyhedron_iff, forall_fin4]; dsimp [polyNormals4, polyConsts0]
  simp only [inner_gridPt]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma closure_meshCell_one :
    closure (meshCell 1) =
      {x | 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 ≤ 9 / 4} := by
  rw [meshCell_one_eq_poly,
    closure_openPolyhedron_eq_closedPolyhedron (meshCell_one_eq_poly ▸ meshCell_nonempty 1)]
  ext x; rw [mem_closedPolyhedron_iff, forall_fin5]; dsimp [polyNormals5, polyConsts1]
  simp only [inner_gridPt, inner_nDiag_le_cDiag_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma closure_meshCell_two :
    closure (meshCell 2) =
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 + x 1 ≤ 9 / 4} := by
  rw [meshCell_two_eq_poly,
    closure_openPolyhedron_eq_closedPolyhedron (meshCell_two_eq_poly ▸ meshCell_nonempty 2)]
  ext x; rw [mem_closedPolyhedron_iff, forall_fin5]; dsimp [polyNormals5, polyConsts2]
  simp only [inner_gridPt, inner_nDiag_le_cDiag_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma closure_meshCell_three :
    closure (meshCell 3) = {x | 1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 0 + x 1 ≤ 9 / 4} := by
  rw [meshCell_three_eq_poly,
    closure_openPolyhedron_eq_closedPolyhedron (meshCell_three_eq_poly ▸ meshCell_nonempty 3)]
  ext x; rw [mem_closedPolyhedron_iff, forall_fin3]; dsimp [polyNormals3, polyConsts3]
  simp only [inner_gridPt, inner_nDiag_le_cDiag_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma closure_cutSquareDomain :
    closure cutSquareDomain =
      {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 + x 1 ≤ 9 / 4} := by
  have hne : (openPolyhedron polyNormals5 polyConstsDom).Nonempty := by
    rw [← cutSquareDomain_eq_poly]
    exact ⟨gridPt (1 / 2) (1 / 2), by simp [cutSquareDomain]; norm_num⟩
  rw [cutSquareDomain_eq_poly, closure_openPolyhedron_eq_closedPolyhedron hne]
  ext x; rw [mem_closedPolyhedron_iff, forall_fin5]; dsimp [polyNormals5, polyConstsDom]
  simp only [inner_gridPt, inner_nDiag_le_cDiag_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private def meshFace : Fin 13 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => segment ℝ (gridPt 1 0) (gridPt 1 1)
  | 1 => segment ℝ (gridPt 0 1) (gridPt 1 1)
  | 2 => segment ℝ (gridPt 1 1) (gridPt (5 / 4) 1)
  | 3 => segment ℝ (gridPt 1 1) (gridPt 1 (5 / 4))
  | 4 => segment ℝ (gridPt 0 0) (gridPt 1 0)
  | 5 => segment ℝ (gridPt 0 0) (gridPt 0 1)
  | 6 => segment ℝ (gridPt 1 0) (gridPt 2 0)
  | 7 => segment ℝ (gridPt 2 0) (gridPt 2 (1 / 4))
  | 8 => segment ℝ (gridPt (5 / 4) 1) (gridPt 2 (1 / 4))
  | 9 => segment ℝ (gridPt 0 1) (gridPt 0 2)
  | 10 => segment ℝ (gridPt 0 2) (gridPt (1 / 4) 2)
  | 11 => segment ℝ (gridPt (1 / 4) 2) (gridPt 1 (5 / 4))
  | 12 => segment ℝ (gridPt 1 (5 / 4)) (gridPt (5 / 4) 1)

private lemma mem_meshFace_0 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 0 ↔ x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := mem_segment_vert_iff (by norm_num) x
private lemma mem_meshFace_1 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 1 ↔ x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 := mem_segment_horiz_iff (by norm_num) x
private lemma mem_meshFace_2 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 2 ↔ x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 5 / 4 := mem_segment_horiz_iff (by norm_num) x
private lemma mem_meshFace_3 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 3 ↔ x 0 = 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 5 / 4 := mem_segment_vert_iff (by norm_num) x
private lemma mem_meshFace_4 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 4 ↔ x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 := mem_segment_horiz_iff (by norm_num) x
private lemma mem_meshFace_5 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 5 ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := mem_segment_vert_iff (by norm_num) x
private lemma mem_meshFace_6 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 6 ↔ x 1 = 0 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2 := mem_segment_horiz_iff (by norm_num) x
private lemma mem_meshFace_7 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 7 ↔ x 0 = 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 4 := mem_segment_vert_iff (by norm_num) x
private lemma mem_meshFace_8 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 8 ↔ x 0 + x 1 = 9 / 4 ∧ 5 / 4 ≤ x 0 ∧ x 0 ≤ 2 :=
  mem_segment_diag_eq_iff (by norm_num) (by norm_num) (by norm_num) x
private lemma mem_meshFace_9 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 9 ↔ x 0 = 0 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 := mem_segment_vert_iff (by norm_num) x
private lemma mem_meshFace_10 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 10 ↔ x 1 = 2 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 / 4 := mem_segment_horiz_iff (by norm_num) x
private lemma mem_meshFace_11 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 11 ↔ x 0 + x 1 = 9 / 4 ∧ 1 / 4 ≤ x 0 ∧ x 0 ≤ 1 :=
  mem_segment_diag_eq_iff (by norm_num) (by norm_num) (by norm_num) x
private lemma mem_meshFace_12 (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ meshFace 12 ↔ x 0 + x 1 = 9 / 4 ∧ 1 ≤ x 0 ∧ x 0 ≤ 5 / 4 :=
  mem_segment_diag_eq_iff (by norm_num) (by norm_num) (by norm_num) x

private lemma meshFace_bounds (γ : Fin 13) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ meshFace γ) :
    0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 + x 1 ≤ 9 / 4 := by
  fin_cases γ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    mem_meshFace_0, mem_meshFace_1, mem_meshFace_2, mem_meshFace_3, mem_meshFace_4,
    mem_meshFace_5, mem_meshFace_6, mem_meshFace_7, mem_meshFace_8, mem_meshFace_9,
    mem_meshFace_10, mem_meshFace_11, mem_meshFace_12] at hx <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def meshFaceNormal : Fin 13 → EuclideanSpace ℝ (Fin 2) :=
  ![gridPt 1 0, gridPt 0 1, gridPt 0 1, gridPt 1 0, gridPt 0 (-1), gridPt (-1) 0,
    gridPt 0 (-1), gridPt 1 0, nDiag, gridPt (-1) 0, gridPt 0 1, nDiag, nDiag]

private def meshCellFaces : Fin 4 → Finset (Fin 13)
  | 0 => {0, 1, 4, 5}
  | 1 => {0, 2, 6, 7, 8}
  | 2 => {1, 3, 9, 10, 11}
  | 3 => {2, 3, 12}

private def meshOutNormal (E : Fin 4) (γ : Fin 13) : EuclideanSpace ℝ (Fin 2) :=
  if (E = 1 ∧ γ = 0) ∨ (E = 2 ∧ γ = 1) ∨ (E = 3 ∧ γ = 2) ∨ (E = 3 ∧ γ = 3) then
    -meshFaceNormal γ
  else
    meshFaceNormal γ

private lemma subsingleton_inter_of_lin {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ ≠ a₂ * b₁)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₁ : ∀ x ∈ S₁, a₁ * x 0 + b₁ * x 1 = c₁)
    (hS₂ : ∀ x ∈ S₂, a₂ * x 0 + b₂ * x 1 = c₂) :
    (S₁ ∩ S₂).Subsingleton := fun x hx y hy ↦ by
  have hx1 := hS₁ x hx.1; have hx2 := hS₂ x hx.2
  have hy1 := hS₁ y hy.1; have hy2 := hS₂ y hy.2
  ext k; fin_cases k
  · have h0 : (a₁ * b₂ - a₂ * b₁) * (x 0 - y 0) = 0 := by
      linear_combination b₂ * (hx1 - hy1) - b₁ * (hx2 - hy2)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hdet))
  · have h1 : (a₁ * b₂ - a₂ * b₁) * (x 1 - y 1) = 0 := by
      linear_combination a₁ * (hx2 - hy2) - a₂ * (hx1 - hy1)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hdet))

private def faceLinCoeff : Fin 13 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 1) | 1 => (0, 1, 1) | 2 => (0, 1, 1) | 3 => (1, 0, 1)
  | 4 => (0, 1, 0) | 5 => (1, 0, 0) | 6 => (0, 1, 0) | 7 => (1, 0, 2)
  | 8 => (1, 1, 9 / 4) | 9 => (1, 0, 0) | 10 => (0, 1, 2)
  | 11 => (1, 1, 9 / 4) | 12 => (1, 1, 9 / 4)

private lemma meshFace_lin (γ : Fin 13) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ meshFace γ) :
    (faceLinCoeff γ).1 * x 0 + (faceLinCoeff γ).2.1 * x 1 = (faceLinCoeff γ).2.2 := by
  fin_cases γ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    mem_meshFace_0, mem_meshFace_1, mem_meshFace_2, mem_meshFace_3, mem_meshFace_4,
    mem_meshFace_5, mem_meshFace_6, mem_meshFace_7, mem_meshFace_8, mem_meshFace_9,
    mem_meshFace_10, mem_meshFace_11, mem_meshFace_12, faceLinCoeff] at hx ⊢ <;> linarith

private lemma meshFace_same_dir_subsingleton {γ γ' : Fin 13} (hne : γ ≠ γ')
    (hdir : (faceLinCoeff γ).1 * (faceLinCoeff γ').2.1 =
      (faceLinCoeff γ').1 * (faceLinCoeff γ).2.1) :
    (meshFace γ ∩ meshFace γ').Subsingleton := by
  fin_cases γ <;> fin_cases γ' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, faceLinCoeff] at hne hdir
  all_goals try exact absurd rfl hne
  all_goals try (exfalso; linarith)
  all_goals
    intro x hx y hy
    have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mem_meshFace_0, mem_meshFace_1, mem_meshFace_2, mem_meshFace_3, mem_meshFace_4,
      mem_meshFace_5, mem_meshFace_6, mem_meshFace_7, mem_meshFace_8, mem_meshFace_9,
      mem_meshFace_10, mem_meshFace_11, mem_meshFace_12] at hx1 hx2 hy1 hy2
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

private lemma meshFace_pairwise_null :
    Pairwise fun γ γ' : Fin 13 ↦ μHE[1] (meshFace γ ∩ meshFace γ') = 0 := by
  intro γ γ' hne
  apply euclideanHausdorffMeasure_subsingleton_eq_zero
  by_cases hdet :
      (faceLinCoeff γ).1 * (faceLinCoeff γ').2.1 ≠ (faceLinCoeff γ').1 * (faceLinCoeff γ).2.1
  · exact subsingleton_inter_of_lin hdet
      (fun x hx ↦ meshFace_lin γ hx) (fun x hx ↦ meshFace_lin γ' hx)
  · push Not at hdet
    exact meshFace_same_dir_subsingleton hne hdet

private lemma frontier_meshCell_eq (E : Fin 4) :
    frontier (meshCell E) = ⋃ γ ∈ meshCellFaces E, meshFace γ := by
  ext x
  rw [frontier_eq_closure_inter_closure, (isOpen_meshCell E).isClosed_compl.closure_eq]
  fin_cases E
  · simp only [Fin.zero_eta]; rw [closure_meshCell_zero]
    simp only [meshCellFaces, meshCell, box2D, Finset.mem_insert, Finset.mem_singleton,
      mem_iUnion, exists_prop, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      by_cases hx0_1 : x 0 = 1
      · exact ⟨0, Or.inl rfl, (mem_meshFace_0 x).2 ⟨hx0_1, h3, h4⟩⟩
      · by_cases hx1_1 : x 1 = 1
        · exact ⟨1, Or.inr (Or.inl rfl), (mem_meshFace_1 x).2 ⟨hx1_1, h1, h2⟩⟩
        · by_cases hx1_0 : x 1 = 0
          · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), (mem_meshFace_4 x).2 ⟨hx1_0, h1, h2⟩⟩
          · have hx0_0 : x 0 = 0 := by
              by_contra h0
              exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm h0), lt_of_le_of_ne h2 hx0_1,
                lt_of_le_of_ne h3 (Ne.symm hx1_0), lt_of_le_of_ne h4 hx1_1⟩
            exact ⟨5, Or.inr (Or.inr (Or.inr rfl)), (mem_meshFace_5 x).2 ⟨hx0_0, h3, h4⟩⟩
    · rintro ⟨γ, rfl | rfl | rfl | rfl, hc⟩ <;>
        simp only [mem_meshFace_0, mem_meshFace_1, mem_meshFace_4, mem_meshFace_5] at hc <;>
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h ↦ by linarith⟩
  · simp only [Fin.mk_one]; rw [closure_meshCell_one]
    simp only [meshCellFaces, meshCell, box2D, Finset.mem_insert, Finset.mem_singleton,
      mem_iUnion, exists_prop, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hnot⟩
      by_cases hx0_1 : x 0 = 1
      · exact ⟨0, Or.inl rfl, (mem_meshFace_0 x).2 ⟨hx0_1, h3, h4⟩⟩
      · by_cases hx1_1 : x 1 = 1
        · exact ⟨2, Or.inr (Or.inl rfl), (mem_meshFace_2 x).2 ⟨hx1_1, h1, by linarith⟩⟩
        · by_cases hx1_0 : x 1 = 0
          · exact ⟨6, Or.inr (Or.inr (Or.inl rfl)), (mem_meshFace_6 x).2 ⟨hx1_0, h1, h2⟩⟩
          · by_cases hx0_2 : x 0 = 2
            · exact ⟨7, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                (mem_meshFace_7 x).2 ⟨hx0_2, h3, by linarith⟩⟩
            · have hsum : x 0 + x 1 = 9 / 4 := by
                by_contra hs
                exact hnot ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx0_1), lt_of_le_of_ne h2 hx0_2,
                  lt_of_le_of_ne h3 (Ne.symm hx1_0), lt_of_le_of_ne h4 hx1_1⟩,
                  lt_of_le_of_ne h5 hs⟩
              exact ⟨8, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
                (mem_meshFace_8 x).2 ⟨hsum, by linarith, h2⟩⟩
    · rintro ⟨γ, rfl | rfl | rfl | rfl | rfl, hc⟩ <;>
        simp only [mem_meshFace_0, mem_meshFace_2, mem_meshFace_6, mem_meshFace_7,
          mem_meshFace_8] at hc <;>
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
          fun ⟨⟨_, _, _, _⟩, _⟩ ↦ by linarith⟩
  · simp only [Fin.reduceFinMk]; rw [closure_meshCell_two]
    simp only [meshCellFaces, meshCell, box2D, Finset.mem_insert, Finset.mem_singleton,
      mem_iUnion, exists_prop, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hnot⟩
      by_cases hx1_1 : x 1 = 1
      · exact ⟨1, Or.inl rfl, (mem_meshFace_1 x).2 ⟨hx1_1, h1, h2⟩⟩
      · by_cases hx0_1 : x 0 = 1
        · exact ⟨3, Or.inr (Or.inl rfl), (mem_meshFace_3 x).2 ⟨hx0_1, h3, by linarith⟩⟩
        · by_cases hx0_0 : x 0 = 0
          · exact ⟨9, Or.inr (Or.inr (Or.inl rfl)), (mem_meshFace_9 x).2 ⟨hx0_0, h3, h4⟩⟩
          · by_cases hx1_2 : x 1 = 2
            · exact ⟨10, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                (mem_meshFace_10 x).2 ⟨hx1_2, h1, by linarith⟩⟩
            · have hsum : x 0 + x 1 = 9 / 4 := by
                by_contra hs
                exact hnot ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx0_0), lt_of_le_of_ne h2 hx0_1,
                  lt_of_le_of_ne h3 (Ne.symm hx1_1), lt_of_le_of_ne h4 hx1_2⟩,
                  lt_of_le_of_ne h5 hs⟩
              exact ⟨11, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
                (mem_meshFace_11 x).2 ⟨hsum, by linarith, h2⟩⟩
    · rintro ⟨γ, rfl | rfl | rfl | rfl | rfl, hc⟩ <;>
        simp only [mem_meshFace_1, mem_meshFace_3, mem_meshFace_9, mem_meshFace_10,
          mem_meshFace_11] at hc <;>
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
          fun ⟨⟨_, _, _, _⟩, _⟩ ↦ by linarith⟩
  · simp only [Fin.reduceFinMk]; rw [closure_meshCell_three]
    simp only [meshCellFaces, meshCell, Finset.mem_insert, Finset.mem_singleton,
      mem_iUnion, exists_prop, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
      by_cases hx1_1 : x 1 = 1
      · exact ⟨2, Or.inl rfl, (mem_meshFace_2 x).2 ⟨hx1_1, h1, by linarith⟩⟩
      · by_cases hx0_1 : x 0 = 1
        · exact ⟨3, Or.inr (Or.inl rfl), (mem_meshFace_3 x).2 ⟨hx0_1, h2, by linarith⟩⟩
        · have hsum : x 0 + x 1 = 9 / 4 := by
            by_contra hs
            exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm hx0_1), lt_of_le_of_ne h2 (Ne.symm hx1_1),
              lt_of_le_of_ne h3 hs⟩
          exact ⟨12, Or.inr (Or.inr rfl), (mem_meshFace_12 x).2 ⟨hsum, h1, by linarith⟩⟩
    · rintro ⟨γ, rfl | rfl | rfl, hc⟩ <;>
        simp only [mem_meshFace_2, mem_meshFace_3, mem_meshFace_12] at hc <;>
        refine ⟨⟨by linarith, by linarith, by linarith⟩, fun ⟨_, _, _⟩ ↦ by linarith⟩

private lemma meshOutNormal_strict_outward (E : Fin 4) (γ : Fin 13) (hγ : γ ∈ meshCellFaces E)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ meshCell E)
    (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ meshFace γ) :
    0 < ⟪y - x, meshOutNormal E γ⟫ := by
  fin_cases E <;> fin_cases γ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hγ hx hy ⊢
  all_goals try (exfalso; revert hγ; decide)
  all_goals
    simp only [meshCell, box2D, mem_inter_iff, mem_ofPred_eq] at hx
    simp only [mem_meshFace_0, mem_meshFace_1, mem_meshFace_2, mem_meshFace_3, mem_meshFace_4,
      mem_meshFace_5, mem_meshFace_6, mem_meshFace_7, mem_meshFace_8, mem_meshFace_9,
      mem_meshFace_10, mem_meshFace_11, mem_meshFace_12] at hy
    dsimp only [meshOutNormal]
    split_ifs with hneg
  all_goals try (exfalso; revert hneg; decide)
  all_goals dsimp [meshFaceNormal]
  all_goals first
    | (rw [inner_neg_right, inner_sub_left, inner_gridPt, inner_gridPt]; linarith)
    | (rw [inner_sub_left]
       have h1 : ⟪y, nDiag⟫ = cDiag := (inner_nDiag_eq_cDiag_iff y).2 hy.1
       have h2 : ⟪x, nDiag⟫ < cDiag := (inner_nDiag_lt_cDiag_iff x).2 hx.2
       linarith)
    | (rw [inner_sub_left]
       have h1 : ⟪y, nDiag⟫ = cDiag := (inner_nDiag_eq_cDiag_iff y).2 hy.1
       have h2 : ⟪x, nDiag⟫ < cDiag := (inner_nDiag_lt_cDiag_iff x).2 hx.2.2
       linarith)
    | (rw [inner_sub_left, inner_gridPt, inner_gridPt]; linarith)

/-- Concrete 4-cell, 13-face polygonal cut-cell mesh on `cutSquareDomain` obtained from a
`2 × 2` Cartesian grid of unit cells cut by the oblique reflecting wall `x₀ + x₁ = 9/4`. -/
@[expose, instance_reducible] def cutSquare4Mesh : CutCellMesh cutSquareDomain where
  Cell := Fin 4
  Face := Fin 13
  cellFintype := inferInstance
  faceFintype := inferInstance
  cellNonempty := ⟨0⟩
  omega_isOpen := by rw [cutSquareDomain_eq_poly]; exact isOpen_openPolyhedron _ _
  cell
    | 0 => {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
    | 1 => {x | 1 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1} ∩ {x | x 0 + x 1 < 9 / 4}
    | 2 => {x | 0 < x 0 ∧ x 0 < 1 ∧ 1 < x 1 ∧ x 1 < 2} ∩ {x | x 0 + x 1 < 9 / 4}
    | 3 => {x | 1 < x 0 ∧ 1 < x 1 ∧ x 0 + x 1 < 9 / 4}
  bgCell
    | 0 => {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
    | 1 => {x | 1 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1}
    | 2 => {x | 0 < x 0 ∧ x 0 < 1 ∧ 1 < x 1 ∧ x 1 < 2}
    | 3 => {x | 1 < x 0 ∧ x 0 < 2 ∧ 1 < x 1 ∧ x 1 < 2}
  bgCell_isBounded E := by fin_cases E <;> exact isBounded_box2D _ _ _ _
  bgCell_measurableSet E := by fin_cases E <;> exact (isOpen_box2D _ _ _ _).measurableSet
  bgCell_measure_pos E := by fin_cases E <;> exact volume_box2D_pos (by norm_num) (by norm_num)
  cell_subset_bgCell E := by
    fin_cases E
    · exact Subset.rfl
    · exact inter_subset_left
    · exact inter_subset_left
    · exact fun x ⟨h0, h1, hsum⟩ ↦ ⟨h0, by linarith, h1, by linarith⟩
  cell_nonempty E := by
    fin_cases E
    · exact meshCell_nonempty 0
    · exact meshCell_nonempty 1
    · exact meshCell_nonempty 2
    · exact meshCell_nonempty 3
  cell_isBounded E := by
    fin_cases E
    · exact isBounded_box2D 0 1 0 1
    · exact (isBounded_box2D 1 2 0 1).subset inter_subset_left
    · exact (isBounded_box2D 0 1 1 2).subset inter_subset_left
    · change Bornology.IsBounded (meshCell 3)
      rw [meshCell_three_eq_box_inter]
      exact (isBounded_box2D _ _ _ _).subset inter_subset_left
  cell_polyhedral E := by
    fin_cases E
    · exact ⟨Fin 4, inferInstance, polyNormals4, polyConsts0,
        norm_polyNormals4, pairwise_polyNormals4, meshCell_zero_eq_poly⟩
    · exact ⟨Fin 5, inferInstance, polyNormals5, polyConsts1,
        norm_polyNormals5, pairwise_polyNormals5, meshCell_one_eq_poly⟩
    · exact ⟨Fin 5, inferInstance, polyNormals5, polyConsts2,
        norm_polyNormals5, pairwise_polyNormals5, meshCell_two_eq_poly⟩
    · exact ⟨Fin 3, inferInstance, polyNormals3, polyConsts3,
        norm_polyNormals3, pairwise_polyNormals3, meshCell_three_eq_poly⟩
  cell_subset E x hx := by
    fin_cases E
    · rcases hx with ⟨h0a, h0b, h1a, h1b⟩
      exact ⟨h0a, by linarith, h1a, by linarith, by linarith⟩
    · rcases hx with ⟨⟨h0a, h0b, h1a, h1b⟩, hsum⟩
      exact ⟨by linarith, h0b, h1a, by linarith, hsum⟩
    · rcases hx with ⟨⟨h0a, h0b, h1a, h1b⟩, hsum⟩
      exact ⟨h0a, by linarith, by linarith, h1b, hsum⟩
    · rcases hx with ⟨h0a, h1a, hsum⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, hsum⟩
  cell_pairwise_disjoint := by
    intro E₁ E₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    fin_cases E₁ <;> fin_cases E₂ <;> simp at hne <;>
      simp only [mem_inter_iff, mem_ofPred_eq] at hx₁ hx₂ <;> linarith
  iUnion_closure_cell := by
    ext x; rw [mem_iUnion, closure_cutSquareDomain]
    constructor
    · rintro ⟨E, hEx⟩
      fin_cases E
      · change x ∈ closure (meshCell 0) at hEx; rw [closure_meshCell_zero] at hEx
        rcases hEx with ⟨h0a, h0b, h1a, h1b⟩
        exact ⟨h0a, by linarith, h1a, by linarith, by linarith⟩
      · change x ∈ closure (meshCell 1) at hEx; rw [closure_meshCell_one] at hEx
        rcases hEx with ⟨h0a, h0b, h1a, h1b, hsum⟩
        exact ⟨by linarith, h0b, h1a, by linarith, hsum⟩
      · change x ∈ closure (meshCell 2) at hEx; rw [closure_meshCell_two] at hEx
        rcases hEx with ⟨h0a, h0b, h1a, h1b, hsum⟩
        exact ⟨h0a, by linarith, by linarith, h1b, hsum⟩
      · change x ∈ closure (meshCell 3) at hEx; rw [closure_meshCell_three] at hEx
        rcases hEx with ⟨h0a, h1a, hsum⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, hsum⟩
    · rintro ⟨hx0a, hx0b, hx1a, hx1b, hsum⟩
      rcases le_total (x 0) 1 with h0 | h0 <;> rcases le_total (x 1) 1 with h1 | h1
      · exact ⟨0, closure_meshCell_zero.symm.subset ⟨hx0a, h0, hx1a, h1⟩⟩
      · exact ⟨2, closure_meshCell_two.symm.subset ⟨hx0a, h0, h1, hx1b, hsum⟩⟩
      · exact ⟨1, closure_meshCell_one.symm.subset ⟨h0, hx0b, hx1a, h1, hsum⟩⟩
      · exact ⟨3, closure_meshCell_three.symm.subset ⟨h0, h1, hsum⟩⟩
  face
    | 0 => segment ℝ (gridPt 1 0) (gridPt 1 1)
    | 1 => segment ℝ (gridPt 0 1) (gridPt 1 1)
    | 2 => segment ℝ (gridPt 1 1) (gridPt (5 / 4) 1)
    | 3 => segment ℝ (gridPt 1 1) (gridPt 1 (5 / 4))
    | 4 => segment ℝ (gridPt 0 0) (gridPt 1 0)
    | 5 => segment ℝ (gridPt 0 0) (gridPt 0 1)
    | 6 => segment ℝ (gridPt 1 0) (gridPt 2 0)
    | 7 => segment ℝ (gridPt 2 0) (gridPt 2 (1 / 4))
    | 8 => segment ℝ (gridPt (5 / 4) 1) (gridPt 2 (1 / 4))
    | 9 => segment ℝ (gridPt 0 1) (gridPt 0 2)
    | 10 => segment ℝ (gridPt 0 2) (gridPt (1 / 4) 2)
    | 11 => segment ℝ (gridPt (1 / 4) 2) (gridPt 1 (5 / 4))
    | 12 => segment ℝ (gridPt 1 (5 / 4)) (gridPt (5 / 4) 1)
  faceNormal :=
    ![gridPt 1 0, gridPt 0 1, gridPt 0 1, gridPt 1 0, gridPt 0 (-1), gridPt (-1) 0,
      gridPt 0 (-1), gridPt 1 0, gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2), gridPt (-1) 0,
      gridPt 0 1, gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2),
      gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2)]
  faceOffset :=
    ![1, 1, 1, 1, 0, 0, 0, 2, (9 / 4) / Real.sqrt 2, 0, 2,
      (9 / 4) / Real.sqrt 2, (9 / 4) / Real.sqrt 2]
  faceNormal_norm γ := by fin_cases γ <;> exact norm_gridPt_eq_one (by norm_num)
  face_subset_hyperplane γ x hx := by
    have hx' : x ∈ meshFace γ := by fin_cases γ <;> exact hx
    have hlin := meshFace_lin γ hx'
    fin_cases γ <;> dsimp [faceLinCoeff] at hlin ⊢
    all_goals first
      | (change ⟪x, nDiag⟫ = cDiag; rw [inner_nDiag_eq_cDiag_iff]; linarith)
      | (rw [inner_gridPt]; linarith)
  face_isClosed γ := by fin_cases γ <;> exact (TauCeti.isCompact_segment ℝ _ _).isClosed
  face_isBounded γ := by fin_cases γ <;> exact (TauCeti.isCompact_segment ℝ _ _).isBounded
  face_hausdorff_pos γ := by
    fin_cases γ <;> exact euclideanHausdorffMeasure_segment_pos (gridPt_ne_of_or (by norm_num))
  face_pairwise_null := by exact meshFace_pairwise_null
  cellFaces
    | 0 => {0, 1, 4, 5}
    | 1 => {0, 2, 6, 7, 8}
    | 2 => {1, 3, 9, 10, 11}
    | 3 => {2, 3, 12}
  frontier_cell_eq E := by exact frontier_meshCell_eq E
  iUnion_cellFaces := by
    ext γ; simp only [mem_iUnion, Finset.mem_coe, mem_univ, iff_true]; fin_cases γ <;> decide
  outNormal E γ :=
    if (E = 1 ∧ γ = 0) ∨ (E = 2 ∧ γ = 1) ∨ (E = 3 ∧ γ = 2) ∨ (E = 3 ∧ γ = 3) then
      -(![gridPt 1 0, gridPt 0 1, gridPt 0 1, gridPt 1 0, gridPt 0 (-1), gridPt (-1) 0,
        gridPt 0 (-1), gridPt 1 0, gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2), gridPt (-1) 0,
        gridPt 0 1, gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2),
        gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2)] γ)
    else
      ![gridPt 1 0, gridPt 0 1, gridPt 0 1, gridPt 1 0, gridPt 0 (-1), gridPt (-1) 0,
        gridPt 0 (-1), gridPt 1 0, gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2), gridPt (-1) 0,
        gridPt 0 1, gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2),
        gridPt (1 / Real.sqrt 2) (1 / Real.sqrt 2)] γ
  outNormal_norm E γ _ := by
    split_ifs
    · rw [norm_neg]; fin_cases γ <;> exact norm_gridPt_eq_one (by norm_num)
    · fin_cases γ <;> exact norm_gridPt_eq_one (by norm_num)
  outNormal_parallel E γ _ := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  outNormal_strict_outward E γ hγ x hx y hy := by
    exact meshOutNormal_strict_outward E γ (by fin_cases E <;> exact hγ)
      x (by fin_cases E <;> exact hx) y (by fin_cases γ <;> exact hy)
  intFaces := {0, 1, 2, 3}
  extFaces := {4, 5, 6, 7, 8, 9, 10, 11, 12}
  disjoint_int_ext := by decide
  faces_partition := by ext γ; fin_cases γ <;> decide
  intFaces_spec γ hγ := by
    fin_cases γ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hγ ⊢
    all_goals try (exfalso; revert hγ; decide)
    · refine ⟨0, 1, by decide, fun E ↦ by fin_cases E <;> decide, ?_⟩
      ext x; change x ∈ closure (meshCell 0) ∩ closure (meshCell 1) ↔ x ∈ meshFace 0
      rw [closure_meshCell_zero, closure_meshCell_one, mem_meshFace_0]
      exact ⟨fun ⟨⟨h0a, h0b, h1a, h1b⟩, ⟨h1c, _, _, _, _⟩⟩ ↦ ⟨by linarith, h1a, h1b⟩,
        fun ⟨hx0, h1a, h1b⟩ ↦ ⟨⟨by linarith, by linarith, h1a, h1b⟩,
          ⟨by linarith, by linarith, h1a, h1b, by linarith⟩⟩⟩
    · refine ⟨0, 2, by decide, fun E ↦ by fin_cases E <;> decide, ?_⟩
      ext x; change x ∈ closure (meshCell 0) ∩ closure (meshCell 2) ↔ x ∈ meshFace 1
      rw [closure_meshCell_zero, closure_meshCell_two, mem_meshFace_1]
      exact ⟨fun ⟨⟨h0a, h0b, h1a, h1b⟩, ⟨_, _, h1c, _, _⟩⟩ ↦ ⟨by linarith, h0a, h0b⟩,
        fun ⟨hx1, h0a, h0b⟩ ↦ ⟨⟨h0a, h0b, by linarith, by linarith⟩,
          ⟨h0a, h0b, by linarith, by linarith, by linarith⟩⟩⟩
    · refine ⟨1, 3, by decide, fun E ↦ by fin_cases E <;> decide, ?_⟩
      ext x; change x ∈ closure (meshCell 1) ∩ closure (meshCell 3) ↔ x ∈ meshFace 2
      rw [closure_meshCell_one, closure_meshCell_three, mem_meshFace_2]
      exact ⟨fun ⟨⟨h0a, _, _, h1b, hsum⟩, ⟨_, h1c, _⟩⟩ ↦ ⟨by linarith, h0a, by linarith⟩,
        fun ⟨hx1, h0a, h0b⟩ ↦ ⟨⟨h0a, by linarith, by linarith, by linarith, by linarith⟩,
          ⟨h0a, by linarith, by linarith⟩⟩⟩
    · refine ⟨2, 3, by decide, fun E ↦ by fin_cases E <;> decide, ?_⟩
      ext x; change x ∈ closure (meshCell 2) ∩ closure (meshCell 3) ↔ x ∈ meshFace 3
      rw [closure_meshCell_two, closure_meshCell_three, mem_meshFace_3]
      exact ⟨fun ⟨⟨_, h0b, h1a, _, hsum⟩, ⟨h0c, _, _⟩⟩ ↦ ⟨by linarith, h1a, by linarith⟩,
        fun ⟨hx0, h1a, h1b⟩ ↦ ⟨⟨by linarith, by linarith, h1a, by linarith, by linarith⟩,
          ⟨by linarith, h1a, by linarith⟩⟩⟩
  extFaces_spec γ hγ := by
    have hopenDom : IsOpen cutSquareDomain := by
      rw [cutSquareDomain_eq_poly]; exact isOpen_openPolyhedron _ _
    refine ⟨?_, fun x hx ↦ ?_⟩
    · fin_cases γ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hγ ⊢
      all_goals try (exfalso; revert hγ; decide)
      all_goals first
        | exact ⟨0, by decide, fun E hE ↦ by fin_cases E <;> revert hE <;> decide⟩
        | exact ⟨1, by decide, fun E hE ↦ by fin_cases E <;> revert hE <;> decide⟩
        | exact ⟨2, by decide, fun E hE ↦ by fin_cases E <;> revert hE <;> decide⟩
        | exact ⟨3, by decide, fun E hE ↦ by fin_cases E <;> revert hE <;> decide⟩
    · have hx' : x ∈ meshFace γ := by fin_cases γ <;> exact hx
      have hb := meshFace_bounds γ hx'
      have hlin := meshFace_lin γ hx'
      rw [frontier_eq_closure_inter_closure, closure_cutSquareDomain,
        hopenDom.isClosed_compl.closure_eq]
      refine ⟨hb, fun ⟨h0a, h0b, h1a, h1b, hsum⟩ ↦ ?_⟩
      fin_cases γ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, faceLinCoeff] at hγ hlin <;>
        first | (exfalso; revert hγ; decide) | linarith
  leftCell
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 0
  rightCell
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | _ => 1
  leftCell_ne_rightCell γ hγ := by fin_cases γ <;> revert hγ <;> decide
  leftCell_mem_cellFaces γ hγ := by fin_cases γ <;> revert hγ <;> decide
  rightCell_mem_cellFaces γ hγ := by fin_cases γ <;> revert hγ <;> decide
  intFace_normal_eq γ hγ := by
    split_ifs with hneg
    · exfalso; revert hγ hneg; fin_cases γ <;> decide
    · rfl
  extFace_normal_eq γ hγ E _ := by
    split_ifs with hneg
    · exfalso; revert hγ hneg; fin_cases γ <;> fin_cases E <;> decide
    · rfl

/-- Numeral notation on `cutSquare4Mesh.Cell = Fin 4`. -/
instance instOfNatCutSquareCell (n : ℕ) : OfNat cutSquare4Mesh.Cell n :=
  inferInstanceAs (OfNat (Fin 4) n)

/-- Numeral notation on `cutSquare4Mesh.Face = Fin 13`. -/
instance instOfNatCutSquareFace (n : ℕ) : OfNat cutSquare4Mesh.Face n :=
  inferInstanceAs (OfNat (Fin 13) n)

/-- Decidable equality on `cutSquare4Mesh.Cell = Fin 4`. -/
instance instDecidableEqCutSquareCell : DecidableEq cutSquare4Mesh.Cell :=
  inferInstanceAs (DecidableEq (Fin 4))

/-- Decidable equality on `cutSquare4Mesh.Face = Fin 13`. -/
instance instDecidableEqCutSquareFace : DecidableEq cutSquare4Mesh.Face :=
  inferInstanceAs (DecidableEq (Fin 13))

/-! ### 3. Public Mesh Incidence, Cell, Face, Area, and Diameter API -/

/-- Internal faces of `cutSquare4Mesh` are `{0, 1, 2, 3}`. -/
@[simp] theorem cutSquare4Mesh_intFaces : cutSquare4Mesh.intFaces = {0, 1, 2, 3} := rfl

/-- Boundary faces of `cutSquare4Mesh` are `{4, 5, 6, 7, 8, 9, 10, 11, 12}`. -/
@[simp] theorem cutSquare4Mesh_extFaces :
    cutSquare4Mesh.extFaces = {4, 5, 6, 7, 8, 9, 10, 11, 12} := rfl

/-- Cell `0` has face finset `{0, 1, 4, 5}`. -/
@[simp] theorem cutSquare4Mesh_cellFaces_zero : cutSquare4Mesh.cellFaces 0 = {0, 1, 4, 5} := rfl

/-- Cell `1` has face finset `{0, 2, 6, 7, 8}`. -/
@[simp] theorem cutSquare4Mesh_cellFaces_one : cutSquare4Mesh.cellFaces 1 = {0, 2, 6, 7, 8} := rfl

/-- Cell `2` has face finset `{1, 3, 9, 10, 11}`. -/
@[simp] theorem cutSquare4Mesh_cellFaces_two :
    cutSquare4Mesh.cellFaces 2 = {1, 3, 9, 10, 11} := rfl

/-- The small cell `3` (`smallCellIdx`) has face finset `{2, 3, 12}`. -/
@[simp] theorem cutSquare4Mesh_cellFaces_three : cutSquare4Mesh.cellFaces 3 = {2, 3, 12} := rfl

/-- Left cell of internal face `0` is `0`. -/
@[simp] theorem cutSquare4Mesh_leftCell_zero : cutSquare4Mesh.leftCell 0 = 0 := rfl

/-- Left cell of internal face `1` is `0`. -/
@[simp] theorem cutSquare4Mesh_leftCell_one : cutSquare4Mesh.leftCell 1 = 0 := rfl

/-- Left cell of internal face `2` is `1`. -/
@[simp] theorem cutSquare4Mesh_leftCell_two : cutSquare4Mesh.leftCell 2 = 1 := rfl

/-- Left cell of internal face `3` is `2`. -/
@[simp] theorem cutSquare4Mesh_leftCell_three : cutSquare4Mesh.leftCell 3 = 2 := rfl

/-- Right cell of internal face `0` is `1`. -/
@[simp] theorem cutSquare4Mesh_rightCell_zero : cutSquare4Mesh.rightCell 0 = 1 := rfl

/-- Right cell of internal face `1` is `2`. -/
@[simp] theorem cutSquare4Mesh_rightCell_one : cutSquare4Mesh.rightCell 1 = 2 := rfl

/-- Right cell of internal face `2` is `3`. -/
@[simp] theorem cutSquare4Mesh_rightCell_two : cutSquare4Mesh.rightCell 2 = 3 := rfl

/-- Right cell of internal face `3` is `3`. -/
@[simp] theorem cutSquare4Mesh_rightCell_three : cutSquare4Mesh.rightCell 3 = 3 := rfl

/-- Cell `0` of `cutSquare4Mesh` is the open unit square `(0, 1)²`. -/
theorem cutSquare4Mesh_cell_zero_eq :
    cutSquare4Mesh.cell 0 = {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := rfl

/-- Membership in cell `0` of `cutSquare4Mesh`. -/
@[simp] theorem cutSquare4Mesh_cell_zero_mem (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cutSquare4Mesh.cell 0 ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := Iff.rfl

/-- Cell `3` (`smallCellIdx`) of `cutSquare4Mesh` is `{x | 1 < x₀ ∧ 1 < x₁ ∧ x₀ + x₁ < 9/4}`. -/
theorem cutSquare4Mesh_cell_three_eq :
    cutSquare4Mesh.cell 3 = {x | 1 < x 0 ∧ 1 < x 1 ∧ x 0 + x 1 < 9 / 4} := rfl

/-- Membership in the small triangular cut cell `3` of `cutSquare4Mesh`. -/
@[simp] theorem cutSquare4Mesh_cell_three_mem (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cutSquare4Mesh.cell 3 ↔ 1 < x 0 ∧ 1 < x 1 ∧ x 0 + x 1 < 9 / 4 := Iff.rfl

/-- Face `0` of `cutSquare4Mesh` is the vertical segment from `(1, 0)` to `(1, 1)`. -/
@[simp] theorem cutSquare4Mesh_face_zero :
    cutSquare4Mesh.face 0 = segment ℝ (gridPt 1 0) (gridPt 1 1) := rfl

/-- Face `1` of `cutSquare4Mesh` is the horizontal segment from `(0, 1)` to `(1, 1)`. -/
@[simp] theorem cutSquare4Mesh_face_one :
    cutSquare4Mesh.face 1 = segment ℝ (gridPt 0 1) (gridPt 1 1) := rfl

/-- Face `2` of `cutSquare4Mesh` is the horizontal segment from `(1, 1)` to `(5/4, 1)`. -/
@[simp] theorem cutSquare4Mesh_face_two :
    cutSquare4Mesh.face 2 = segment ℝ (gridPt 1 1) (gridPt (5 / 4) 1) := rfl

/-- Face `3` of `cutSquare4Mesh` is the vertical segment from `(1, 1)` to `(1, 5/4)`. -/
@[simp] theorem cutSquare4Mesh_face_three :
    cutSquare4Mesh.face 3 = segment ℝ (gridPt 1 1) (gridPt 1 (5 / 4)) := rfl

/-- Face `12` of `cutSquare4Mesh` is the diagonal segment from `(1, 5/4)` to `(5/4, 1)`. -/
@[simp] theorem cutSquare4Mesh_face_twelve :
    cutSquare4Mesh.face 12 = segment ℝ (gridPt 1 (5 / 4)) (gridPt (5 / 4) 1) := rfl

/-- Canonical unit normal of internal face `0` is `(1, 0)`. -/
@[simp] theorem cutSquare4Mesh_faceNormal_zero : cutSquare4Mesh.faceNormal 0 = gridPt 1 0 := rfl

/-- Canonical unit normal of internal face `1` is `(0, 1)`. -/
@[simp] theorem cutSquare4Mesh_faceNormal_one : cutSquare4Mesh.faceNormal 1 = gridPt 0 1 := rfl

/-- Canonical unit normal of internal face `2` is `(0, 1)`. -/
@[simp] theorem cutSquare4Mesh_faceNormal_two : cutSquare4Mesh.faceNormal 2 = gridPt 0 1 := rfl

/-- Canonical unit normal of internal face `3` is `(1, 0)`. -/
@[simp] theorem cutSquare4Mesh_faceNormal_three : cutSquare4Mesh.faceNormal 3 = gridPt 1 0 := rfl

/-- Outward unit normal of cell `3` on face `2` is `(0, -1)`. -/
@[simp] theorem cutSquare4Mesh_outNormal_three_two :
    cutSquare4Mesh.outNormal 3 2 = gridPt 0 (-1) := by
  ext k; fin_cases k <;> simp [cutSquare4Mesh]

/-- Outward unit normal of cell `3` on face `3` is `(-1, 0)`. -/
@[simp] theorem cutSquare4Mesh_outNormal_three_three :
    cutSquare4Mesh.outNormal 3 3 = gridPt (-1) 0 := by
  ext k; fin_cases k <;> simp [cutSquare4Mesh]

/-- Each background cell of `cutSquare4Mesh` is a unit square of area `1`. -/
@[simp] theorem cutSquare4Mesh_bgMeasure (E : Fin 4) : cutSquare4Mesh.bgMeasure E = 1 := by
  rw [CutCellMesh.bgMeasure_def, Measure.real]
  fin_cases E <;>
    change (volume (box2D _ _ _ _)).toReal = 1 <;>
    rw [volume_box2D (by norm_num), ENNReal.toReal_ofReal (by norm_num)] <;>
    norm_num

/-- Cell `0` (`(0, 1)²`) is uncut and has exact area `1`. -/
@[simp] theorem cutSquare4Mesh_cellMeasure_zero : cutSquare4Mesh.cellMeasure 0 = 1 := by
  rw [CutCellMesh.cellMeasure_def, Measure.real]
  change (volume (box2D 0 1 0 1)).toReal = 1
  rw [volume_box2D (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma cellMeasure_one_or_two_aux (a b a' b' : ℝ)
    (ha' : a' = a + 1 / 4) (hb' : b' = b + 1 / 4) (hab : a + b = 1) :
    volume.real (box2D a (a + 1) b (b + 1) ∩ {x | x 0 + x 1 < 9 / 4}) = 23 / 32 := by
  have hsplit := (volume_box2D_diag_half a' b' (3 / 4) (by norm_num)).2
  have hs_eq : a' + b' + 3 / 4 = 9 / 4 := by linarith
  rw [hs_eq] at hsplit; norm_num at hsplit
  let B := box2D a (a + 1) b (b + 1)
  let C := B ∩ {x | x 0 + x 1 < 9 / 4}
  let R := box2D a' (a' + 3 / 4) b' (b' + 3 / 4) ∩ {x | 9 / 4 < x 0 + x 1}
  let N := B ∩ {x | x 0 + x 1 = 9 / 4}
  have hB_eq : B = C ∪ (R ∪ N) := by
    ext x; simp only [B, C, R, N, box2D, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx0a, hx0b, hx1a, hx1b⟩
      rcases lt_trichotomy (x 0 + x 1) (9 / 4) with hlt | heq | hgt
      · exact Or.inl ⟨⟨hx0a, hx0b, hx1a, hx1b⟩, hlt⟩
      · exact Or.inr (Or.inr ⟨⟨hx0a, hx0b, hx1a, hx1b⟩, heq⟩)
      · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, hgt⟩)
    · rintro (⟨hx, _⟩ | ⟨⟨hr0a, hr0b, hr1a, hr1b⟩, _⟩ | ⟨hx, _⟩)
      · exact hx
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · exact hx
  have hdisj1 : Disjoint C (R ∪ N) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [C, R, N, mem_union, mem_inter_iff, mem_ofPred_eq] at hx1 hx2
      rcases hx2 with hx2 | hx2 <;> linarith [hx1.2, hx2.2]
  have hdisj2 : Disjoint R N :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [R, N, mem_inter_iff, mem_ofPred_eq] at hx1 hx2; linarith [hx1.2, hx2.2]
  have hR_meas : MeasurableSet R :=
    (isOpen_box2D _ _ _ _).measurableSet.inter
      (isOpen_lt continuous_const continuous_coordSum).measurableSet
  have hN_meas : MeasurableSet N :=
    (isOpen_box2D _ _ _ _).measurableSet.inter
      (isClosed_eq continuous_coordSum continuous_const).measurableSet
  have hvol : volume B = volume C + volume R := by
    rw [hB_eq, measure_union hdisj1 (hR_meas.union hN_meas),
      measure_union hdisj2 hN_meas, volume_diag_inter_eq_zero B (9 / 4), add_zero]
  have hB_vol : volume B = ENNReal.ofReal 1 := by
    dsimp [B]; rw [volume_box2D (by linarith)]; ring_nf
  have hC_lt_top : volume C < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (hB_vol ▸ ENNReal.ofReal_lt_top)
  have hR_lt_top : volume R < ⊤ :=
    (measure_mono inter_subset_left).trans_lt
      (by rw [volume_box2D (by linarith)]; exact ENNReal.ofReal_lt_top)
  have hreal : (volume B).toReal = (volume C).toReal + (volume R).toReal := by
    rw [hvol, ENNReal.toReal_add hC_lt_top.ne hR_lt_top.ne]
  have hB_real : (volume B).toReal = 1 := by rw [hB_vol, ENNReal.toReal_ofReal zero_le_one]
  dsimp [Measure.real, R] at hsplit hreal ⊢
  linarith

/-- Cell `1` (`(1, 2) × (0, 1) ∩ {x₀ + x₁ < 9/4}`) has exact area `23/32`. -/
@[simp] theorem cutSquare4Mesh_cellMeasure_one : cutSquare4Mesh.cellMeasure 1 = 23 / 32 := by
  rw [CutCellMesh.cellMeasure_def]
  have h := cellMeasure_one_or_two_aux 1 0 (5 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- Cell `2` (`(0, 1) × (1, 2) ∩ {x₀ + x₁ < 9/4}`) has exact area `23/32`. -/
@[simp] theorem cutSquare4Mesh_cellMeasure_two : cutSquare4Mesh.cellMeasure 2 = 23 / 32 := by
  rw [CutCellMesh.cellMeasure_def]
  have h := cellMeasure_one_or_two_aux 0 1 (1 / 4) (5 / 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- The small triangular cut cell `3` (`(1, 2)² ∩ {x₀ + x₁ < 9/4}`) has exact area `1/32`. -/
@[simp] theorem cutSquare4Mesh_cellMeasure_three : cutSquare4Mesh.cellMeasure 3 = 1 / 32 := by
  rw [CutCellMesh.cellMeasure_def]
  change volume.real (meshCell 3) = 1 / 32
  rw [meshCell_three_eq_box_inter]
  have h := (volume_box2D_diag_half 1 1 (1 / 4) (by norm_num)).1
  norm_num at h ⊢; exact h

/-- The small cell `3` (`smallCellIdx`) has `3` faces. -/
@[simp] theorem cutSquare4Mesh_faceCount_three : cutSquare4Mesh.faceCount 3 = 3 := by
  rw [CutCellMesh.faceCount_def, cutSquare4Mesh_cellFaces_three]; decide

/-- Face `2` is an internal face separating cells `1` and `3`. -/
theorem cutSquare4Mesh_face_two_int :
    (2 : Fin 13) ∈ cutSquare4Mesh.intFaces ∧
      cutSquare4Mesh.leftCell 2 = 1 ∧ cutSquare4Mesh.rightCell 2 = 3 :=
  ⟨by decide, rfl, rfl⟩

/-- Face `3` is an internal face separating cells `2` and `3`. -/
theorem cutSquare4Mesh_face_three_int :
    (3 : Fin 13) ∈ cutSquare4Mesh.intFaces ∧
      cutSquare4Mesh.leftCell 3 = 2 ∧ cutSquare4Mesh.rightCell 3 = 3 :=
  ⟨by decide, rfl, rfl⟩

/-- Face `12` is a boundary reflecting-wall face belonging to cell `3`. -/
theorem cutSquare4Mesh_face_twelve_ext :
    (12 : Fin 13) ∈ cutSquare4Mesh.extFaces ∧ (12 : Fin 13) ∈ cutSquare4Mesh.cellFaces 3 :=
  ⟨by decide, by decide⟩

/-- Internal face `0` separating cells `0` and `1` has exact 1D length `1`. -/
@[simp] theorem cutSquare4Mesh_faceMeasure_zero : cutSquare4Mesh.faceMeasure 0 = 1 := by
  rw [CutCellMesh.faceMeasure_def, cutSquare4Mesh_face_zero,
    real_euclideanHausdorffMeasure_segment, dist_gridPt]
  norm_num

/-- Internal face `1` separating cells `0` and `2` has exact 1D length `1`. -/
@[simp] theorem cutSquare4Mesh_faceMeasure_one : cutSquare4Mesh.faceMeasure 1 = 1 := by
  rw [CutCellMesh.faceMeasure_def, cutSquare4Mesh_face_one,
    real_euclideanHausdorffMeasure_segment, dist_gridPt]
  norm_num

/-- Internal face `2` of cell `3` has exact 1D length `1/4`. -/
@[simp] theorem cutSquare4Mesh_faceMeasure_two : cutSquare4Mesh.faceMeasure 2 = 1 / 4 := by
  rw [CutCellMesh.faceMeasure_def, cutSquare4Mesh_face_two,
    real_euclideanHausdorffMeasure_segment, dist_gridPt]
  have h : ((1 : ℝ) - 5 / 4) ^ 2 + (1 - 1) ^ 2 = (1 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Internal face `3` of cell `3` has exact 1D length `1/4`. -/
@[simp] theorem cutSquare4Mesh_faceMeasure_three : cutSquare4Mesh.faceMeasure 3 = 1 / 4 := by
  rw [CutCellMesh.faceMeasure_def, cutSquare4Mesh_face_three,
    real_euclideanHausdorffMeasure_segment, dist_gridPt]
  have h : ((1 : ℝ) - 1) ^ 2 + (1 - 5 / 4) ^ 2 = (1 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Diagonal boundary face `12` of cell `3` has exact 1D length `√2 / 4`. -/
@[simp] theorem cutSquare4Mesh_faceMeasure_twelve :
    cutSquare4Mesh.faceMeasure 12 = Real.sqrt 2 / 4 := by
  rw [CutCellMesh.faceMeasure_def, cutSquare4Mesh_face_twelve,
    real_euclideanHausdorffMeasure_segment, dist_gridPt]
  have h : ((1 : ℝ) - 5 / 4) ^ 2 + (5 / 4 - 1) ^ 2 = 2 * (1 / 4) ^ 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring

/-- Unit normal of diagonal boundary face `12` of cell `3` is `(1/√2, 1/√2)`. -/
theorem cutSquare4Mesh_faceNormal_twelve :
    cutSquare4Mesh.faceNormal 12 =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / Real.sqrt 2, 1 / Real.sqrt 2] ∧
    cutSquare4Mesh.outNormal 3 12 =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / Real.sqrt 2, 1 / Real.sqrt 2] ∧
    cutSquare4Mesh.faceOffset 12 = (9 / 4) / Real.sqrt 2 :=
  ⟨rfl, by simp [cutSquare4Mesh, gridPt], rfl⟩

/-- Squared Euclidean diameter bound `diam(E₃)² ≤ 4 |E₃|` on the small triangular cut cell `3`. -/
theorem diam_cell_three_sq_le :
    Metric.diam (cutSquare4Mesh.cell 3) ^ 2 ≤ 4 * cutSquare4Mesh.cellMeasure 3 := by
  rw [cutSquare4Mesh_cellMeasure_three]
  have hsub : cutSquare4Mesh.cell 3 ⊆ closedBall (gridPt (9 / 8) (9 / 8)) (Real.sqrt 2 / 8) := by
    intro x hx
    rcases (cutSquare4Mesh_cell_three_mem x).1 hx with ⟨hx0, hx1, hsum⟩
    have hx_eq : x = gridPt (x 0) (x 1) := by ext k; fin_cases k <;> simp
    rw [mem_closedBall, hx_eq, dist_gridPt]
    have h0 : (x 0 - 9 / 8) ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith
    have h1 : (x 1 - 9 / 8) ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith
    have hsq : (x 0 - 9 / 8) ^ 2 + (x 1 - 9 / 8) ^ 2 ≤ (Real.sqrt 2 / 8) ^ 2 := by
      calc (x 0 - 9 / 8) ^ 2 + (x 1 - 9 / 8) ^ 2
          ≤ (1 / 8) ^ 2 + (1 / 8) ^ 2 := add_le_add h0 h1
        _ = 2 / 64 := by norm_num
        _ = (Real.sqrt 2) ^ 2 / 64 := by rw [Real.sq_sqrt (by norm_num)]
        _ = (Real.sqrt 2 / 8) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hdiam : Metric.diam (cutSquare4Mesh.cell 3) ≤ 2 * (Real.sqrt 2 / 8) :=
    (Metric.diam_mono hsub isBounded_closedBall).trans (Metric.diam_closedBall (by positivity))
  have hnn : 0 ≤ Metric.diam (cutSquare4Mesh.cell 3) := Metric.diam_nonneg
  calc Metric.diam (cutSquare4Mesh.cell 3) ^ 2
      ≤ (2 * (Real.sqrt 2 / 8)) ^ 2 := by nlinarith
    _ = 4 * (Real.sqrt 2) ^ 2 / 64 := by ring
    _ = 4 * 2 / 64 := by rw [Real.sq_sqrt (by norm_num)]
    _ = 4 * (1 / 32) := by norm_num

end Papers.arxiv_2601_19877
