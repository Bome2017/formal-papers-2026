module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Average Chord Lengths
   in a Triangle", arXiv:2609.11370 (v1), https://arxiv.org/abs/2609.11370. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11370.Defs
public import Papers.arxiv_2609_11370.TriangleGeometry
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Steiner Symmetrization of Planar Triangles

This module formalizes Lemma `lem:symm` and centroid preservation under Steiner symmetrization from
Sections 5 and 7 of Stanley Rabinowitz, *Average Chord Lengths in a Triangle*
(`arXiv:2609.11370v1`), under standard Lean axioms.

## Main declarations

* `unitBC`, `normalBC`, `footBC`, `symmTriangleA`, `symmTriangleB`, `symmTriangleC`: explicit
  Steiner symmetrizations $T^*$ about the line through $P$ perpendicular to each side.
* `vadd_interior_symmTriangleA`, `vadd_closedInterior_symmTriangleA_eq_closure`: identification with
  `TauCeti.steinerSymmetrization` and its closure.
* `symmTriangleA_isIsosceles`, `sideA_symmTriangleA`, `altA_symmTriangleA`, `area_symmTriangleA`,
  `mem_closedInterior_symmTriangleA`, `mem_interior_symmTriangleA`, `perim_symmTriangleA_le`,
  `perim_symmTriangleA_eq_iff`, `potentialIntegral_symmTriangleA_ge`,
  `potentialIntegral_symmTriangleA_eq_iff` (plus `symmTriangleB`/`symmTriangleC` variants):
  Lemma `lem:symm` perimeter and potential comparisons with equality characterizations.
* `centroidPt_symmTriangleA_of_eq`: invariance of the centroid $G$ (Section 7).

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Section 5 (`lem:symm`) and Section 7 (centroid preservation).
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped ENNReal EuclideanGeometry Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2609_11370

/-! ### Section 1: Orthonormal Frame Along a Sideline and Symmetrized Triangle -/

section SymmTriangleDef

private def rot90 (v : Plane) : Plane := !₂[-v 1, v 0]
private lemma norm_rot90 (v : Plane) : ‖rot90 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; simp [rot90, Fin.sum_univ_two]; ring
private lemma inner_self_rot90 (v : Plane) : ⟪v, rot90 v⟫ = 0 := by
  simp [PiLp.inner_apply, rot90, Fin.sum_univ_two]; ring

private lemma frame_decomp {u n : Plane} (hu : ‖u‖ = 1) (hn : n = rot90 u ∨ n = -rot90 u)
    (v : Plane) : v = ⟪v, u⟫ • u + ⟪v, n⟫ • n := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [Fin.sum_univ_two] using h
  have hrot : v = ⟪v, u⟫ • u + ⟪v, rot90 u⟫ • rot90 u := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, rot90, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    · calc v 0 = v 0 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2, mul_one]
        _ = (u 0 * v 0 + u 1 * v 1) * u 0 + (-u 1 * v 0 + u 0 * v 1) * -u 1 := by ring
    · calc v 1 = v 1 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2, mul_one]
        _ = (u 0 * v 0 + u 1 * v 1) * u 1 + (-u 1 * v 0 + u 0 * v 1) * u 0 := by ring
  rcases hn with rfl | rfl
  · exact hrot
  · simp only [inner_neg_right, neg_smul, smul_neg, neg_neg]; exact hrot

/-- Unit direction vector along sideline $BC$ from $B$ to $C$. -/
def unitBC (T : PlaneTriangle) : Plane := (sideA T)⁻¹ • (vertC T - vertB T)

theorem unitBC_def (T : PlaneTriangle) :
    unitBC T = (sideA T)⁻¹ • (vertC T - vertB T) := by unfold unitBC; rfl

theorem norm_unitBC (T : PlaneTriangle) : ‖unitBC T‖ = 1 := by
  rw [unitBC_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sideA_pos T).le),
    ← dist_eq_norm_sub', ← sideA_def, inv_mul_cancel₀ (sideA_pos T).ne']

/-- Unit normal vector to $BC$ pointing into the half-plane containing vertex $A$. -/
def normalBC (T : PlaneTriangle) : Plane :=
  if 0 ≤ ⟪vertA T - vertB T, rot90 (unitBC T)⟫ then rot90 (unitBC T) else -rot90 (unitBC T)

private lemma normalBC_eq_or_neg (T : PlaneTriangle) :
    normalBC T = rot90 (unitBC T) ∨ normalBC T = -rot90 (unitBC T) := by
  unfold normalBC; split_ifs <;> simp

theorem norm_normalBC (T : PlaneTriangle) : ‖normalBC T‖ = 1 := by
  rcases normalBC_eq_or_neg T with h | h
  · rw [h, norm_rot90, norm_unitBC]
  · rw [h, norm_neg, norm_rot90, norm_unitBC]

theorem inner_unitBC_normalBC (T : PlaneTriangle) : ⟪unitBC T, normalBC T⟫ = 0 := by
  rcases normalBC_eq_or_neg T with h | h
  · rw [h, inner_self_rot90]
  · rw [h, inner_neg_right, inner_self_rot90, neg_zero]

theorem inner_normalBC_unitBC (T : PlaneTriangle) : ⟪normalBC T, unitBC T⟫ = 0 := by
  rw [real_inner_comm, inner_unitBC_normalBC]

private lemma mem_orthogonal_normalBC (T : PlaneTriangle) : normalBC T ∈ (ℝ ∙ unitBC T)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact inner_unitBC_normalBC T

theorem inner_vertA_sub_vertB_normalBC (T : PlaneTriangle) :
    ⟪vertA T - vertB T, normalBC T⟫ = altA T := by
  have hnonneg : 0 ≤ ⟪vertA T - vertB T, normalBC T⟫ := by
    unfold normalBC; split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  let F := T.altitudeFoot 0
  have hF_vsub : F -ᵥ vertB T ∈ vectorSpan ℝ (T.points '' ({0}ᶜ : Set (Fin 3))) := by
    rw [vertB_def]
    exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (T.altitudeFoot_mem_affineSpan_image_compl 0)
      (T.mem_affineSpan_image_iff.2 (by decide : (1 : Fin 3) ∈ ({0}ᶜ : Set (Fin 3))))
  have hcompl : (T.points '' ({0}ᶜ : Set (Fin 3))) = {vertB T, vertC T} := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff, vertB_def, vertC_def]
    exact ⟨fun ⟨i, hi, he⟩ ↦ by fin_cases i <;> simp_all,
      fun h ↦ h.elim (fun e ↦ ⟨1, by decide, e.symm⟩) (fun e ↦ ⟨2, by decide, e.symm⟩)⟩
  rw [hcompl, vectorSpan_pair, Submodule.mem_span_singleton] at hF_vsub
  obtain ⟨t, ht⟩ := hF_vsub
  have hFB : F - vertB T = (-t * sideA T) • unitBC T := by
    rw [← vsub_eq_sub, ← ht, vsub_eq_sub, unitBC_def, smul_smul,
      show vertB T - vertC T = -(vertC T - vertB T) by abel, smul_neg, ← neg_smul,
      mul_assoc, mul_inv_cancel₀ (sideA_pos T).ne', mul_one]
  have hortho_F : ⟪unitBC T, vertA T - F⟫ = 0 := by
    have h1 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (by decide : (0 : Fin 3) ≠ 1)
    have h2 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (by decide : (0 : Fin 3) ≠ 2)
    simp only [← vertA_def, ← vertB_def, ← vertC_def, vsub_eq_sub] at h1 h2
    rw [unitBC_def, show vertC T - vertB T = (vertC T - F) - (vertB T - F) by abel,
      real_inner_smul_left, inner_sub_left, h1, h2, sub_zero, mul_zero]
  have hAF_decomp : vertA T - F = ⟪vertA T - F, normalBC T⟫ • normalBC T := by
    conv_lhs => rw [frame_decomp (norm_unitBC T) (normalBC_eq_or_neg T) (vertA T - F)]
    rw [real_inner_comm, hortho_F, zero_smul, zero_add]
  have hinner_eq : ⟪vertA T - vertB T, normalBC T⟫ = ⟪vertA T - F, normalBC T⟫ := by
    rw [show vertA T - vertB T = (vertA T - F) + (F - vertB T) by abel,
      inner_add_left, hFB, real_inner_smul_left, inner_unitBC_normalBC, mul_zero, add_zero]
  have hnorm : ‖vertA T - F‖ = ⟪vertA T - F, normalBC T⟫ := by
    conv_lhs => rw [hAF_decomp]
    rw [norm_smul, norm_normalBC, mul_one, Real.norm_of_nonneg (hinner_eq ▸ hnonneg)]
  rw [hinner_eq, ← hnorm, altA_def, Simplex.height, vertA_def, dist_eq_norm_sub]

/-- Orthogonal projection (foot) of $P$ onto sideline $BC$. -/
def footBC (T : PlaneTriangle) (P : Plane) : Plane :=
  vertB T + ⟪P - vertB T, unitBC T⟫ • unitBC T

theorem footBC_def (T : PlaneTriangle) (P : Plane) :
    footBC T P = vertB T + ⟪P - vertB T, unitBC T⟫ • unitBC T := by unfold footBC; rfl

private lemma symmTriangleA_independent (T : PlaneTriangle) (P : Plane) :
    AffineIndependent ℝ
      ![footBC T P + altA T • normalBC T,
        footBC T P - (sideA T / 2) • unitBC T,
        footBC T P + (sideA T / 2) • unitBC T] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (1 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) = {⟨0, by decide⟩, ⟨2, by decide⟩} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)] at hg
  change g ⟨0, by decide⟩ • ((footBC T P + altA T • normalBC T) -
      (footBC T P - (sideA T / 2) • unitBC T)) +
    g ⟨2, by decide⟩ • ((footBC T P + (sideA T / 2) • unitBC T) -
      (footBC T P - (sideA T / 2) • unitBC T)) = 0 at hg
  have hv0 : (footBC T P + altA T • normalBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
      (sideA T / 2) • unitBC T + altA T • normalBC T := by abel
  have hv2 : (footBC T P + (sideA T / 2) • unitBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
      sideA T • unitBC T := by
    rw [show (footBC T P + (sideA T / 2) • unitBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        (sideA T / 2) • unitBC T + (sideA T / 2) • unitBC T by abel,
      ← add_smul, show sideA T / 2 + sideA T / 2 = sideA T by ring]
  rw [hv0, hv2] at hg
  have hg0 : g ⟨0, by decide⟩ = 0 := by
    have hinner := congrArg (fun v : Plane ↦ ⟪v, normalBC T⟫) hg
    simp only [inner_add_left, real_inner_smul_left, inner_unitBC_normalBC, mul_zero, zero_add,
      add_zero, real_inner_self_eq_norm_sq, norm_normalBC, one_pow, mul_one,
      inner_zero_left] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (altA_pos T).ne'
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    rw [hg0, zero_smul, zero_add, smul_smul] at hg
    have hnorm := congrArg norm hg
    simp only [norm_smul, norm_unitBC, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero,
      mul_eq_zero] at hnorm
    exact hnorm.resolve_right (sideA_pos T).ne'
  rintro ⟨i, hi⟩; fin_cases i
  · exact hg0
  · exact absurd rfl hi
  · exact hg2

/-- Steiner symmetrization $T^*$ of $T$ about the line through $P$ perpendicular to side $BC$. -/
def symmTriangleA (T : PlaneTriangle) (P : Plane) : PlaneTriangle where
  points := ![footBC T P + altA T • normalBC T,
    footBC T P - (sideA T / 2) • unitBC T,
    footBC T P + (sideA T / 2) • unitBC T]
  independent := symmTriangleA_independent T P

theorem vertA_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    vertA (symmTriangleA T P) = footBC T P + altA T • normalBC T := by rw [vertA_def]; rfl

theorem vertB_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    vertB (symmTriangleA T P) = footBC T P - (sideA T / 2) • unitBC T := by rw [vertB_def]; rfl

theorem vertC_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    vertC (symmTriangleA T P) = footBC T P + (sideA T / 2) • unitBC T := by rw [vertC_def]; rfl

private def cycle3 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unit direction vector along sideline $CA$ from $C$ to $A$. -/
def unitCA (T : PlaneTriangle) : Plane := (sideB T)⁻¹ • (vertA T - vertC T)

/-- Unit direction vector along sideline $AB$ from $A$ to $B$. -/
def unitAB (T : PlaneTriangle) : Plane := (sideC T)⁻¹ • (vertB T - vertA T)

theorem unitCA_def (T : PlaneTriangle) :
    unitCA T = (sideB T)⁻¹ • (vertA T - vertC T) := by unfold unitCA; rfl

theorem unitAB_def (T : PlaneTriangle) :
    unitAB T = (sideC T)⁻¹ • (vertB T - vertA T) := by unfold unitAB; rfl

private lemma sideA_reindex_cycle3_symm (T : PlaneTriangle) :
    sideA (T.reindex cycle3.symm) = sideB T := by
  rw [sideA_def, sideB_def, vertB_def, vertC_def, vertC_def, vertA_def]; rfl

private lemma sideB_reindex_cycle3_symm (T : PlaneTriangle) :
    sideB (T.reindex cycle3.symm) = sideC T := by
  rw [sideB_def, sideC_def, vertC_def, vertA_def, vertA_def, vertB_def]; rfl

private lemma sideC_reindex_cycle3_symm (T : PlaneTriangle) :
    sideC (T.reindex cycle3.symm) = sideA T := by
  rw [sideC_def, sideA_def, vertA_def, vertB_def, vertB_def, vertC_def]; rfl

private lemma unitBC_reindex_cycle3_symm (T : PlaneTriangle) :
    unitBC (T.reindex cycle3.symm) = unitCA T := by
  simp only [unitBC_def, unitCA_def, sideA_reindex_cycle3_symm, vertA_def, vertB_def, vertC_def]
  rfl

private lemma sideA_reindex_cycle3 (T : PlaneTriangle) :
    sideA (T.reindex cycle3) = sideC T := by
  rw [sideA_def, sideC_def, vertB_def, vertC_def, vertA_def, vertB_def]; rfl

private lemma sideB_reindex_cycle3 (T : PlaneTriangle) :
    sideB (T.reindex cycle3) = sideA T := by
  rw [sideB_def, sideA_def, vertC_def, vertA_def, vertB_def, vertC_def]; rfl

private lemma sideC_reindex_cycle3 (T : PlaneTriangle) :
    sideC (T.reindex cycle3) = sideB T := by
  rw [sideC_def, sideB_def, vertA_def, vertB_def, vertC_def, vertA_def]; rfl

private lemma unitBC_reindex_cycle3 (T : PlaneTriangle) :
    unitBC (T.reindex cycle3) = unitAB T := by
  simp only [unitBC_def, unitAB_def, sideA_reindex_cycle3, vertA_def, vertB_def, vertC_def]
  rfl

/-- Steiner symmetrization of $T$ about the line through $P$ perpendicular to side $CA$. -/
def symmTriangleB (T : PlaneTriangle) (P : Plane) : PlaneTriangle :=
  (symmTriangleA (T.reindex cycle3.symm) P).reindex cycle3

/-- Steiner symmetrization of $T$ about the line through $P$ perpendicular to side $AB$. -/
def symmTriangleC (T : PlaneTriangle) (P : Plane) : PlaneTriangle :=
  (symmTriangleA (T.reindex cycle3) P).reindex cycle3.symm

end SymmTriangleDef

/-! ### Section 2: Frame Coordinates, Interior Membership, and `TauCeti.steinerSymmetrization` -/

section FrameCoordinates

private lemma vertC_sub_vertB (T : PlaneTriangle) : vertC T - vertB T = sideA T • unitBC T := by
  rw [unitBC_def, smul_smul, mul_inv_cancel₀ (sideA_pos T).ne', one_smul]

private lemma vertA_sub_vertB (T : PlaneTriangle) :
    vertA T - vertB T = ⟪vertA T - vertB T, unitBC T⟫ • unitBC T + altA T • normalBC T := by
  rw [← inner_vertA_sub_vertB_normalBC T]
  exact frame_decomp (norm_unitBC T) (normalBC_eq_or_neg T) (vertA T - vertB T)

private lemma midpoint_vertB_vertC (T : PlaneTriangle) :
    midpoint ℝ (vertB T) (vertC T) = vertB T + (sideA T / 2) • unitBC T := by
  rw [midpoint_eq_smul_add, invOf_eq_inv,
    show vertC T = vertB T + sideA T • unitBC T by rw [← vertC_sub_vertB]; abel]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_vertA_sub_midpoint_unitBC (T : PlaneTriangle) :
    ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ =
      ⟪vertA T - vertB T, unitBC T⟫ - sideA T / 2 := by
  have h : vertA T - midpoint ℝ (vertB T) (vertC T) =
      (vertA T - vertB T) - (sideA T / 2) • unitBC T := by rw [midpoint_vertB_vertC]; abel
  rw [h, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitBC,
    one_pow, mul_one]

private lemma p_sub_footBC (T : PlaneTriangle) (P : Plane) :
    P - footBC T P = ⟪P - vertB T, normalBC T⟫ • normalBC T := by
  rw [footBC_def]
  have hdecomp := frame_decomp (norm_unitBC T) (normalBC_eq_or_neg T) (P - vertB T)
  calc P - (vertB T + ⟪P - vertB T, unitBC T⟫ • unitBC T)
    _ = (P - vertB T) - ⟪P - vertB T, unitBC T⟫ • unitBC T := by abel
    _ = (⟪P - vertB T, unitBC T⟫ • unitBC T + ⟪P - vertB T, normalBC T⟫ • normalBC T) -
          ⟪P - vertB T, unitBC T⟫ • unitBC T := by rw [← hdecomp]
    _ = ⟪P - vertB T, normalBC T⟫ • normalBC T := by abel

private lemma vertB_sub_footBC (T : PlaneTriangle) (P : Plane) :
    vertB T - footBC T P = (-⟪P - vertB T, unitBC T⟫) • unitBC T := by
  rw [footBC_def, neg_smul]; abel

private lemma vertC_sub_footBC (T : PlaneTriangle) (P : Plane) :
    vertC T - footBC T P = (-⟪P - vertB T, unitBC T⟫ + sideA T) • unitBC T := by
  calc vertC T - footBC T P
    _ = (vertC T - vertB T) + (vertB T - footBC T P) := by abel
    _ = (-⟪P - vertB T, unitBC T⟫ + sideA T) • unitBC T := by
        rw [vertC_sub_vertB, vertB_sub_footBC, ← add_smul, add_comm]

private lemma vertA_sub_footBC (T : PlaneTriangle) (P : Plane) :
    vertA T - footBC T P =
      (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) • unitBC T +
        altA T • normalBC T := by
  calc vertA T - footBC T P
    _ = (vertA T - vertB T) + (vertB T - footBC T P) := by abel
    _ = (⟪vertA T - vertB T, unitBC T⟫ • unitBC T + altA T • normalBC T) +
          (-⟪P - vertB T, unitBC T⟫) • unitBC T := by
        conv_lhs => rw [vertA_sub_vertB, vertB_sub_footBC]
    _ = (⟪vertA T - vertB T, unitBC T⟫ • unitBC T + (-⟪P - vertB T, unitBC T⟫) • unitBC T) +
          altA T • normalBC T := by abel
    _ = (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) • unitBC T +
          altA T • normalBC T := by rw [← add_smul, ← sub_eq_add_neg]

private lemma frame_mem_setInterior_iff (I : Set ℝ) {T : PlaneTriangle} {F₀ : Plane}
    {α β γ x y : ℝ} (hγβ : γ - β = sideA T)
    (hA : vertA T = F₀ + α • unitBC T + altA T • normalBC T)
    (hB : vertB T = F₀ + β • unitBC T) (hC : vertC T = F₀ + γ • unitBC T) :
    F₀ + x • unitBC T + y • normalBC T ∈ T.setInterior I ↔
      y / altA T ∈ I ∧
        ((1 - y / altA T) * γ + (y / altA T) * α - x) / sideA T ∈ I ∧
        (x - ((1 - y / altA T) * β + (y / altA T) * α)) / sideA T ∈ I := by
  have ha_ne : sideA T ≠ 0 := (sideA_pos T).ne'
  have hh_ne : altA T ≠ 0 := (altA_pos T).ne'
  let w0 := y / altA T
  let w1 := ((1 - y / altA T) * γ + (y / altA T) * α - x) / sideA T
  let w2 := (x - ((1 - y / altA T) * β + (y / altA T) * α)) / sideA T
  have hwsum : ∑ i : Fin 3, ![w0, w1, w2] i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    dsimp only [w0, w1, w2]; rw [add_assoc, ← add_div]
    have hnum : ((1 - y / altA T) * γ + y / altA T * α - x) +
        (x - ((1 - y / altA T) * β + y / altA T * α)) = (1 - y / altA T) * sideA T := by
      rw [← hγβ]; ring
    rw [hnum, mul_div_cancel_right₀ _ ha_ne, add_sub_cancel]
  have hwcomb : Finset.univ.affineCombination ℝ T.points ![w0, w1, w2] =
      F₀ + x • unitBC T + y • normalBC T := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum F₀,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ← vertA_def, ← vertB_def, ← vertC_def, hA, hB, hC, vsub_eq_sub, vadd_eq_add]
    have hvec :
        w0 • (F₀ + α • unitBC T + altA T • normalBC T - F₀) +
          w1 • (F₀ + β • unitBC T - F₀) + w2 • (F₀ + γ • unitBC T - F₀) =
        (w0 * α + w1 * β + w2 * γ) • unitBC T + (w0 * altA T) • normalBC T := by
      have h1 : F₀ + α • unitBC T + altA T • normalBC T - F₀ =
          α • unitBC T + altA T • normalBC T := by abel
      have h2 : F₀ + β • unitBC T - F₀ = β • unitBC T := by abel
      have h3 : F₀ + γ • unitBC T - F₀ = γ • unitBC T := by abel
      rw [h1, h2, h3, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]
      abel
    rw [hvec]
    have hu_coeff : w0 * α + w1 * β + w2 * γ = x := by
      dsimp only [w0, w1, w2]; field_simp; rw [← hγβ]; ring
    rw [hu_coeff, show w0 * altA T = y from div_mul_cancel₀ y hh_ne]; abel
  rw [← hwcomb, T.affineCombination_mem_setInterior_iff hwsum]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma frame_mem_interior_iff {T : PlaneTriangle} {F₀ : Plane} {α β γ x y : ℝ}
    (hγβ : γ - β = sideA T) (hA : vertA T = F₀ + α • unitBC T + altA T • normalBC T)
    (hB : vertB T = F₀ + β • unitBC T) (hC : vertC T = F₀ + γ • unitBC T) :
    F₀ + x • unitBC T + y • normalBC T ∈ T.interior ↔
      (0 < y ∧ y < altA T) ∧
        ((1 - y / altA T) * β + (y / altA T) * α < x ∧
          x < (1 - y / altA T) * γ + (y / altA T) * α) := by
  have ha := sideA_pos T; have hh := altA_pos T
  change _ ∈ T.setInterior (Ioo 0 1) ↔ _
  rw [frame_mem_setInterior_iff (Ioo 0 1) hγβ hA hB hC]
  simp only [mem_Ioo, div_pos_iff_of_pos_right hh, div_pos_iff_of_pos_right ha, div_lt_one hh,
    div_lt_one ha, sub_pos]
  constructor
  · rintro ⟨hy, ⟨h1, _⟩, ⟨h2, _⟩⟩; exact ⟨hy, by linarith, by linarith⟩
  · rintro ⟨⟨hy0, hyh⟩, hLx, hxR⟩
    have hsum1 : ((1 - y / altA T) * γ + (y / altA T) * α - x) +
        (x - ((1 - y / altA T) * β + (y / altA T) * α)) = (1 - y / altA T) * sideA T := by
      rw [← hγβ]; ring
    have h1s : 1 - y / altA T < 1 := sub_lt_self _ (div_pos hy0 hh)
    exact ⟨⟨hy0, hyh⟩, ⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩

private lemma frame_mem_closedInterior_iff {T : PlaneTriangle} {F₀ : Plane} {α β γ x y : ℝ}
    (hγβ : γ - β = sideA T) (hA : vertA T = F₀ + α • unitBC T + altA T • normalBC T)
    (hB : vertB T = F₀ + β • unitBC T) (hC : vertC T = F₀ + γ • unitBC T) :
    F₀ + x • unitBC T + y • normalBC T ∈ T.closedInterior ↔
      (0 ≤ y ∧ y ≤ altA T) ∧
        ((1 - y / altA T) * β + (y / altA T) * α ≤ x ∧
          x ≤ (1 - y / altA T) * γ + (y / altA T) * α) := by
  have ha := sideA_pos T; have hh := altA_pos T
  change _ ∈ T.setInterior (Icc 0 1) ↔ _
  rw [frame_mem_setInterior_iff (Icc 0 1) hγβ hA hB hC]
  simp only [mem_Icc, div_nonneg_iff, div_le_one hh, div_le_one ha, sub_nonneg]
  constructor
  · rintro ⟨⟨hy0, hyh⟩, ⟨h1, _⟩, ⟨h2, _⟩⟩
    exact ⟨⟨(hy0.resolve_right (fun h ↦ by linarith)).1, hyh⟩,
      by linarith [(h2.resolve_right (fun h ↦ by linarith)).1],
      by linarith [(h1.resolve_right (fun h ↦ by linarith)).1]⟩
  · rintro ⟨⟨hy0, hyh⟩, hLx, hxR⟩
    have hsum1 : ((1 - y / altA T) * γ + (y / altA T) * α - x) +
        (x - ((1 - y / altA T) * β + (y / altA T) * α)) = (1 - y / altA T) * sideA T := by
      rw [← hγβ]; ring
    have h1s : 1 - y / altA T ≤ 1 := sub_le_self _ (div_nonneg hy0 hh.le)
    exact ⟨⟨Or.inl ⟨hy0, hh.le⟩, hyh⟩, ⟨Or.inl ⟨by linarith, ha.le⟩, by nlinarith⟩,
      ⟨Or.inl ⟨by linarith, ha.le⟩, by nlinarith⟩⟩

/-- Invariance of base length $a = BC$ under Steiner symmetrization along $BC$. -/
theorem sideA_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    sideA (symmTriangleA T P) = sideA T := by
  rw [sideA_def, vertB_symmTriangleA, vertC_symmTriangleA, dist_eq_norm_sub']
  have hsub :
      (footBC T P + (sideA T / 2) • unitBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        sideA T • unitBC T := by
    have h1 : (footBC T P + (sideA T / 2) • unitBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        (sideA T / 2) • unitBC T + (sideA T / 2) • unitBC T := by abel
    rw [h1, ← add_smul, show sideA T / 2 + sideA T / 2 = sideA T by ring]
  rw [hsub, norm_smul, norm_unitBC, mul_one, Real.norm_of_nonneg (sideA_pos T).le]

private lemma norm_smul_unitBC_add_smul_normalBC (T : PlaneTriangle) (x y : ℝ) :
    ‖x • unitBC T + y • normalBC T‖ = Real.sqrt (y ^ 2 + x ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, norm_unitBC,
    norm_normalBC, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
    inner_unitBC_normalBC, mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]
  ring_nf

private lemma sideB_symmTriangleA_eq_sqrt (T : PlaneTriangle) (P : Plane) :
    sideB (symmTriangleA T P) = Real.sqrt (altA T ^ 2 + (sideA T / 2) ^ 2) := by
  rw [sideB_def, vertC_symmTriangleA, vertA_symmTriangleA, dist_eq_norm_sub']
  have hsub :
      (footBC T P + altA T • normalBC T) - (footBC T P + (sideA T / 2) • unitBC T) =
        (-(sideA T / 2)) • unitBC T + altA T • normalBC T := by rw [neg_smul]; abel
  rw [hsub, norm_smul_unitBC_add_smul_normalBC, neg_sq]

private lemma sideC_symmTriangleA_eq_sqrt (T : PlaneTriangle) (P : Plane) :
    sideC (symmTriangleA T P) = Real.sqrt (altA T ^ 2 + (sideA T / 2) ^ 2) := by
  rw [sideC_def, vertA_symmTriangleA, vertB_symmTriangleA, dist_eq_norm_sub]
  have hsub :
      (footBC T P + altA T • normalBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        (sideA T / 2) • unitBC T + altA T • normalBC T := by abel
  rw [hsub, norm_smul_unitBC_add_smul_normalBC]

/-- Lemma `lem:symm` (isosceles property): `symmTriangleA T P` is isosceles with $b^* = c^*$. -/
theorem symmTriangleA_isIsosceles (T : PlaneTriangle) (P : Plane) :
    sideB (symmTriangleA T P) = sideC (symmTriangleA T P) := by
  rw [sideB_symmTriangleA_eq_sqrt, sideC_symmTriangleA_eq_sqrt]

/-- Lemma `lem:symm` (area preservation): $\Delta(T^*) = \Delta(T)$. -/
theorem area_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    area (symmTriangleA T P) = area T := by
  have hsq : Real.sqrt (altA T ^ 2 + (sideA T / 2) ^ 2) ^ 2 = altA T ^ 2 + (sideA T / 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hheron := area_sq_eq_heron (symmTriangleA T P)
  rw [semiperim_def, perim_def, sideA_symmTriangleA, sideB_symmTriangleA_eq_sqrt,
    sideC_symmTriangleA_eq_sqrt] at hheron
  have harea_sq : area (symmTriangleA T P) ^ 2 = (sideA T * altA T / 2) ^ 2 := by
    calc area (symmTriangleA T P) ^ 2
      _ = (sideA T / 2) ^ 2 *
            (Real.sqrt (altA T ^ 2 + (sideA T / 2) ^ 2) ^ 2 - (sideA T / 2) ^ 2) := by linarith
      _ = (sideA T * altA T / 2) ^ 2 := by rw [hsq]; ring
  have harea1 : area (symmTriangleA T P) = sideA T * altA T / 2 :=
    (sq_eq_sq₀ (area_pos _).le (by positivity [sideA_pos T, altA_pos T])).mp harea_sq
  linarith [two_mul_area_eq_sideA_mul_altA T]

/-- Lemma `lem:symm` (altitude preservation): $h_a(T^*) = h_a(T)$. -/
theorem altA_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    altA (symmTriangleA T P) = altA T := by
  have h1 := two_mul_area_eq_sideA_mul_altA (symmTriangleA T P)
  have h2 := two_mul_area_eq_sideA_mul_altA T
  rw [area_symmTriangleA, sideA_symmTriangleA] at h1
  exact mul_left_cancel₀ (sideA_pos T).ne' (h1.symm.trans h2)

private lemma unitBC_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    unitBC (symmTriangleA T P) = unitBC T := by
  rw [unitBC_def, sideA_symmTriangleA, vertB_symmTriangleA, vertC_symmTriangleA]
  have hsub :
      (footBC T P + (sideA T / 2) • unitBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        sideA T • unitBC T := by
    have h1 : (footBC T P + (sideA T / 2) • unitBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        (sideA T / 2) • unitBC T + (sideA T / 2) • unitBC T := by abel
    rw [h1, ← add_smul, show sideA T / 2 + sideA T / 2 = sideA T by ring]
  rw [hsub, smul_smul, inv_mul_cancel₀ (sideA_pos T).ne', one_smul]

private lemma normalBC_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    normalBC (symmTriangleA T P) = normalBC T := by
  unfold normalBC
  rw [unitBC_symmTriangleA, vertA_symmTriangleA, vertB_symmTriangleA]
  have hsub :
      (footBC T P + altA T • normalBC T) - (footBC T P - (sideA T / 2) • unitBC T) =
        (sideA T / 2) • unitBC T + altA T • normalBC T := by abel
  rcases normalBC_eq_or_neg T with h | h
  · have hpos : 0 ≤ ⟪(sideA T / 2) • unitBC T + altA T • normalBC T, rot90 (unitBC T)⟫ := by
      rw [← h, inner_add_left, real_inner_smul_left, inner_unitBC_normalBC, mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normalBC, one_pow, mul_one]
      exact (altA_pos T).le
    rw [hsub, ite_eq_left_iff.mpr (fun hn ↦ absurd hpos hn)]
    exact h.symm
  · have hneg : ¬ 0 ≤ ⟪(sideA T / 2) • unitBC T + altA T • normalBC T, rot90 (unitBC T)⟫ := by
      have hrot : rot90 (unitBC T) = -normalBC T := by rw [h, neg_neg]
      rw [hrot, inner_neg_right, inner_add_left, real_inner_smul_left, inner_unitBC_normalBC,
        mul_zero, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normalBC,
        one_pow, mul_one]
      linarith [altA_pos T]
    rw [hsub, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hneg)]
    exact h.symm

private lemma mem_interior_T_iff_frame (T : PlaneTriangle) (P : Plane) (x y : ℝ) :
    footBC T P + x • unitBC T + y • normalBC T ∈ T.interior ↔
      (0 < y ∧ y < altA T) ∧
        ((1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫) +
            (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) < x ∧
          x < (1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫ + sideA T) +
            (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫)) := by
  refine frame_mem_interior_iff (by ring) ?_ ?_ ?_
  · calc vertA T = footBC T P + (vertA T - footBC T P) := by abel
      _ = footBC T P + (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) • unitBC T +
            altA T • normalBC T := by rw [vertA_sub_footBC]; abel
  · calc vertB T = footBC T P + (vertB T - footBC T P) := by abel
      _ = footBC T P + (-⟪P - vertB T, unitBC T⟫) • unitBC T := by rw [vertB_sub_footBC]
  · calc vertC T = footBC T P + (vertC T - footBC T P) := by abel
      _ = footBC T P + (-⟪P - vertB T, unitBC T⟫ + sideA T) • unitBC T := by rw [vertC_sub_footBC]

private lemma mem_closedInterior_T_iff_frame (T : PlaneTriangle) (P : Plane) (x y : ℝ) :
    footBC T P + x • unitBC T + y • normalBC T ∈ T.closedInterior ↔
      (0 ≤ y ∧ y ≤ altA T) ∧
        ((1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫) +
            (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) ≤ x ∧
          x ≤ (1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫ + sideA T) +
            (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫)) := by
  refine frame_mem_closedInterior_iff (by ring) ?_ ?_ ?_
  · calc vertA T = footBC T P + (vertA T - footBC T P) := by abel
      _ = footBC T P + (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) • unitBC T +
            altA T • normalBC T := by rw [vertA_sub_footBC]; abel
  · calc vertB T = footBC T P + (vertB T - footBC T P) := by abel
      _ = footBC T P + (-⟪P - vertB T, unitBC T⟫) • unitBC T := by rw [vertB_sub_footBC]
  · calc vertC T = footBC T P + (vertC T - footBC T P) := by abel
      _ = footBC T P + (-⟪P - vertB T, unitBC T⟫ + sideA T) • unitBC T := by rw [vertC_sub_footBC]

private lemma mem_interior_symmTriangleA_iff_frame (T : PlaneTriangle) (P : Plane) (x y : ℝ) :
    footBC T P + x • unitBC T + y • normalBC T ∈ (symmTriangleA T P).interior ↔
      (0 < y ∧ y < altA T) ∧ |x| < (1 - y / altA T) * (sideA T / 2) := by
  have hiff := frame_mem_interior_iff (T := symmTriangleA T P) (F₀ := footBC T P)
    (α := 0) (β := -(sideA T / 2)) (γ := sideA T / 2) (x := x) (y := y)
    (by rw [sideA_symmTriangleA]; ring)
    (by rw [vertA_symmTriangleA, unitBC_symmTriangleA, normalBC_symmTriangleA, altA_symmTriangleA,
      zero_smul, add_zero])
    (by rw [vertB_symmTriangleA, unitBC_symmTriangleA, neg_smul, sub_eq_add_neg])
    (by rw [vertC_symmTriangleA, unitBC_symmTriangleA])
  rw [unitBC_symmTriangleA, normalBC_symmTriangleA, altA_symmTriangleA] at hiff
  rw [hiff]; simp only [mul_zero, add_zero, mul_neg, abs_lt]

private lemma mem_closedInterior_symmTriangleA_iff_frame (T : PlaneTriangle) (P : Plane) (x y : ℝ) :
    footBC T P + x • unitBC T + y • normalBC T ∈ (symmTriangleA T P).closedInterior ↔
      (0 ≤ y ∧ y ≤ altA T) ∧ |x| ≤ (1 - y / altA T) * (sideA T / 2) := by
  have hiff := frame_mem_closedInterior_iff (T := symmTriangleA T P) (F₀ := footBC T P)
    (α := 0) (β := -(sideA T / 2)) (γ := sideA T / 2) (x := x) (y := y)
    (by rw [sideA_symmTriangleA]; ring)
    (by rw [vertA_symmTriangleA, unitBC_symmTriangleA, normalBC_symmTriangleA, altA_symmTriangleA,
      zero_smul, add_zero])
    (by rw [vertB_symmTriangleA, unitBC_symmTriangleA, neg_smul, sub_eq_add_neg])
    (by rw [vertC_symmTriangleA, unitBC_symmTriangleA])
  rw [unitBC_symmTriangleA, normalBC_symmTriangleA, altA_symmTriangleA] at hiff
  rw [hiff]; simp only [mul_zero, add_zero, mul_neg, abs_le]

/-- Exact identification of the translated open interior of `symmTriangleA T P` with
`TauCeti.steinerSymmetrization`. -/
theorem vadd_interior_symmTriangleA (T : PlaneTriangle) (P : Plane) :
    (-P) +ᵥ (symmTriangleA T P).interior =
      TauCeti.steinerSymmetrization (unitBC T) (norm_unitBC T) ((-P) +ᵥ T.interior) := by
  ext Z
  rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, TauCeti.mem_steinerSymmetrization_iff]
  set x : ℝ := ⟪Z, unitBC T⟫
  set y : ℝ := ⟪P - vertB T, normalBC T⟫ + ⟪Z, normalBC T⟫
  have hPZ : P + Z = footBC T P + x • unitBC T + y • normalBC T := by
    have hZ := frame_decomp (norm_unitBC T) (normalBC_eq_or_neg T) Z
    calc P + Z = footBC T P + (P - footBC T P) + Z := by abel
      _ = footBC T P + ⟪P - vertB T, normalBC T⟫ • normalBC T +
            (⟪Z, unitBC T⟫ • unitBC T + ⟪Z, normalBC T⟫ • normalBC T) := by
          rw [p_sub_footBC]; conv_lhs => rw [hZ]
      _ = footBC T P + x • unitBC T + y • normalBC T := by dsimp only [x, y]; rw [add_smul]; abel
  have hsec : {t : ℝ | Z + t • unitBC T ∈ (-P) +ᵥ T.interior} =
      {t : ℝ | footBC T P + (x + t) • unitBC T + y • normalBC T ∈ T.interior} := by
    ext t; simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    have hpt : P + (Z + t • unitBC T) = footBC T P + (x + t) • unitBC T + y • normalBC T := by
      calc P + (Z + t • unitBC T) = (P + Z) + t • unitBC T := by abel
        _ = footBC T P + x • unitBC T + y • normalBC T + t • unitBC T := by rw [hPZ]
        _ = footBC T P + (x • unitBC T + t • unitBC T) + y • normalBC T := by abel
        _ = footBC T P + (x + t) • unitBC T + y • normalBC T := by rw [← add_smul]
    rw [hpt]
  rw [hPZ, hsec, mem_interior_symmTriangleA_iff_frame]
  simp_rw [mem_interior_T_iff_frame]
  by_cases hy : 0 < y ∧ y < altA T
  · have hpos_len : 0 < (1 - y / altA T) * sideA T :=
      mul_pos (sub_pos.mpr ((div_lt_one (altA_pos T)).mpr hy.2)) (sideA_pos T)
    set L : ℝ := (1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫) +
      (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫)
    set R : ℝ := (1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫ + sideA T) +
      (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫)
    have hRL : R - L = (1 - y / altA T) * sideA T := by dsimp only [L, R]; ring
    have hset : {t : ℝ | (0 < y ∧ y < altA T) ∧ L < x + t ∧ x + t < R} = Ioo (L - x) (R - x) := by
      ext t; simp only [mem_ofPred_eq, hy, true_and, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have hhalf : ((1 - y / altA T) * sideA T) / 2 = (1 - y / altA T) * (sideA T / 2) := by ring
    have hdiv2 : ENNReal.ofReal ((1 - y / altA T) * sideA T) / 2 =
        ENNReal.ofReal ((1 - y / altA T) * (sideA T / 2)) := by
      rw [← hhalf, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hpos : 0 < (1 - y / altA T) * (sideA T / 2) :=
      mul_pos (sub_pos.mpr ((div_lt_one (altA_pos T)).mpr hy.2)) (by linarith [sideA_pos T])
    rw [hset, Real.volume_Ioo, sub_sub_sub_cancel_right, hRL, hdiv2, Metric.mem_eball,
      edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hpos,
      real_inner_comm Z (unitBC T)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩
  · have hemp : {t : ℝ | (0 < y ∧ y < altA T) ∧
        (1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫) +
          (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) < x + t ∧
        x + t < (1 - y / altA T) * (-⟪P - vertB T, unitBC T⟫ + sideA T) +
          (y / altA T) * (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫)} = ∅ := by
      ext t; simp [hy]
    rw [hemp, measure_empty, ENNReal.zero_div, Metric.eball_zero, mem_empty_iff_false, iff_false]
    exact fun h ↦ hy h.1

private lemma interior_basis_eq_interior (T : PlaneTriangle) :
    let b : AffineBasis (Fin 3) ℝ Plane :=
      ⟨T.points, T.independent, T.affineSpan_eq_top finrank_euclideanSpace_fin⟩
    interior (convexHull ℝ (Set.range b)) = T.interior := by
  intro b; ext x; rw [b.interior_convexHull]; simp only [mem_ofPred_eq]
  have hb_pts : (b : Fin 3 → Plane) = T.points := rfl
  constructor
  · intro hx
    have hsum : ∑ i, b.coord i x = 1 := b.sum_coord_apply_eq_one x
    have hcomb := b.affineCombination_coord_eq_self x
    rw [hb_pts] at hcomb; rw [← hcomb, T.affineCombination_mem_interior_iff hsum]
    intro i; refine ⟨hx i, ?_⟩; rw [← hsum]
    obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
    exact Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) (hx j)
      (fun k _ _ ↦ (hx k).le)
  · rintro ⟨w, hw, hw01, rfl⟩ i
    have h1 := b.coord_apply_combination_of_mem (Finset.mem_univ i) hw
    rw [hb_pts] at h1; rw [h1]; exact (hw01 i).1

private lemma isOpen_interior_triangle (T : PlaneTriangle) : IsOpen T.interior := by
  rw [← interior_basis_eq_interior T]; exact isOpen_interior

private lemma closure_interior_eq_closedInterior (T : PlaneTriangle) :
    closure T.interior = T.closedInterior := by
  refine Subset.antisymm
    (closure_minimal T.interior_subset_closedInterior T.isCompact_closedInterior.isClosed)
    fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨T.points, T.independent, T.affineSpan_eq_top finrank_euclideanSpace_fin⟩
  have hb_pts : (b : Fin 3 → Plane) = T.points := rfl
  let w : Fin 3 → ℝ := fun i ↦ b.coord i x
  have hw : ∑ i, w i = 1 := b.sum_coord_apply_eq_one x
  have hx_comb : Finset.univ.affineCombination ℝ T.points w = x := by
    have h1 := b.affineCombination_coord_eq_self x; rwa [hb_pts] at h1
  have hw_icc : ∀ i, w i ∈ Icc (0 : ℝ) 1 :=
    (T.affineCombination_mem_setInterior_iff hw).mp
      (by change x ∈ T.setInterior (Icc 0 1) at hx; rwa [hx_comb])
  let D := ‖x - centroidPt T‖ + 1
  let t : ℝ := min (1 / 2) (ε / (2 * D))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  let w' : Fin 3 → ℝ := fun i ↦ (1 - t) * w i + t * (1 / 3)
  have hw'_sum : ∑ i : Fin 3, w' i = 1 := by
    simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hw, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨Finset.univ.affineCombination ℝ T.points w',
    (T.affineCombination_mem_interior_iff hw'_sum).mpr fun i ↦ ?_, ?_⟩
  · obtain ⟨hwi0, hwi1⟩ := hw_icc i
    have h1 : 0 ≤ (1 - t) * w i := mul_nonneg (by linarith) hwi0
    have h2 : (1 - t) * w i ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hwi1 (by linarith)
    exact ⟨by dsimp only [w']; linarith, by dsimp only [w']; linarith⟩
  · have hcomb : Finset.univ.affineCombination ℝ T.points w' = (1 - t) • x + t • centroidPt T := by
      rw [← hx_comb,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw'_sum
          (0 : Plane),
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw (0 : Plane),
        centroidPt_def, Simplex.centroid_eq_affineCombination,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
          (by simp [Finset.card_univ]) (0 : Plane)]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
        w', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hdiff : x - ((1 - t) • x + t • centroidPt T) = t • (x - centroidPt T) := by
      rw [sub_smul, one_smul]
      exact (by abel : x - (x - t • x + t • centroidPt T) = t • x - t • centroidPt T).trans
        (smul_sub t x (centroidPt T)).symm
    rw [hcomb, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
    have hD : ‖x - centroidPt T‖ ≤ D := by dsimp only [D]; linarith
    have hD0 : 0 < D := by dsimp only [D]; positivity
    have htD : t * D ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le).trans_eq (by field_simp)
    nlinarith

/-- Exact identification of the translated closed interior of `symmTriangleA T P` with the
closure of `TauCeti.steinerSymmetrization`. -/
theorem vadd_closedInterior_symmTriangleA_eq_closure (T : PlaneTriangle) (P : Plane) :
    (-P) +ᵥ (symmTriangleA T P).closedInterior =
      closure (TauCeti.steinerSymmetrization (unitBC T) (norm_unitBC T) ((-P) +ᵥ T.interior)) := by
  rw [← vadd_interior_symmTriangleA, ← closure_interior_eq_closedInterior (symmTriangleA T P)]
  ext x; simp only [mem_vadd_set, vadd_eq_add, Metric.mem_closure_iff, dist_eq_norm]
  constructor
  · rintro ⟨y, hy, rfl⟩ ε hε
    obtain ⟨z, hz, hzy⟩ := hy ε hε
    exact ⟨-P + z, ⟨z, hz, rfl⟩, by rw [show -P + y - (-P + z) = y - z by abel]; exact hzy⟩
  · intro h
    refine ⟨P + x, fun ε hε ↦ ?_, by abel⟩
    obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := h ε hε
    exact ⟨z, hz, by rw [show P + x - z = x - (-P + z) by abel]; exact hw⟩

/-- Closed containment under Steiner symmetrization: $P \in T \implies P \in T^*$. -/
theorem mem_closedInterior_symmTriangleA (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) : P ∈ (symmTriangleA T P).closedInterior := by
  have hP' : P = footBC T P + (0 : ℝ) • unitBC T + ⟪P - vertB T, normalBC T⟫ • normalBC T := by
    rw [zero_smul, add_zero, ← p_sub_footBC]; abel
  rw [hP', mem_closedInterior_T_iff_frame] at hP
  (conv_rhs => rw [hP']); rw [mem_closedInterior_symmTriangleA_iff_frame, abs_zero]
  exact ⟨hP.1, mul_nonneg (sub_nonneg.mpr ((div_le_one (altA_pos T)).mpr hP.1.2))
    (by linarith [sideA_pos T])⟩

/-- Open containment under Steiner symmetrization: $P \in \mathrm{int}(T)$ implies
$P \in \mathrm{int}(T^*)$. -/
theorem mem_interior_symmTriangleA (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.interior) : P ∈ (symmTriangleA T P).interior := by
  have hP' : P = footBC T P + (0 : ℝ) • unitBC T + ⟪P - vertB T, normalBC T⟫ • normalBC T := by
    rw [zero_smul, add_zero, ← p_sub_footBC]; abel
  rw [hP', mem_interior_T_iff_frame] at hP
  (conv_rhs => rw [hP']); rw [mem_interior_symmTriangleA_iff_frame, abs_zero]
  exact ⟨hP.1, mul_pos (sub_pos.mpr ((div_lt_one (altA_pos T)).mpr hP.1.2))
    (by linarith [sideA_pos T])⟩

end FrameCoordinates

/-! ### Section 3: Perimeter Decrease and Equality Characterization -/

section PerimeterInequality

private lemma sideB_eq_sqrt_apex_offset (T : PlaneTriangle) :
    sideB T = Real.sqrt (altA T ^ 2 +
      (⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ - sideA T / 2) ^ 2) := by
  have hAC : vertA T - vertC T =
      (⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ - sideA T / 2) • unitBC T +
        altA T • normalBC T := by
    rw [inner_vertA_sub_midpoint_unitBC]
    calc vertA T - vertC T = (vertA T - vertB T) - (vertC T - vertB T) := by abel
      _ = (⟪vertA T - vertB T, unitBC T⟫ • unitBC T + altA T • normalBC T) -
            ((sideA T / 2) • unitBC T + (sideA T / 2) • unitBC T) := by
          conv_lhs => rw [vertA_sub_vertB, vertC_sub_vertB,
            show sideA T = sideA T / 2 + sideA T / 2 by ring, add_smul]
      _ = (⟪vertA T - vertB T, unitBC T⟫ - sideA T / 2 - sideA T / 2) • unitBC T +
            altA T • normalBC T := by rw [sub_smul, sub_smul]; abel
  rw [sideB_def, dist_eq_norm_sub', hAC, norm_smul_unitBC_add_smul_normalBC]

private lemma sideC_eq_sqrt_apex_offset (T : PlaneTriangle) :
    sideC T = Real.sqrt (altA T ^ 2 +
      (⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ + sideA T / 2) ^ 2) := by
  have hδ := inner_vertA_sub_midpoint_unitBC T
  rw [sideC_def, dist_eq_norm_sub, vertA_sub_vertB,
    show ⟪vertA T - vertB T, unitBC T⟫ =
      ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ + sideA T / 2 by linarith,
    norm_smul_unitBC_add_smul_normalBC]

private lemma sqrt_symm_perimeter_le_and_eq_iff {h a δ : ℝ} (hh : 0 < h) :
    2 * Real.sqrt (h ^ 2 + (a / 2) ^ 2) ≤
      Real.sqrt (h ^ 2 + (δ - a / 2) ^ 2) + Real.sqrt (h ^ 2 + (δ + a / 2) ^ 2) ∧
      (2 * Real.sqrt (h ^ 2 + (a / 2) ^ 2) =
        Real.sqrt (h ^ 2 + (δ - a / 2) ^ 2) + Real.sqrt (h ^ 2 + (δ + a / 2) ^ 2) ↔ δ = 0) := by
  set s0 := Real.sqrt (h ^ 2 + (a / 2) ^ 2)
  set b := Real.sqrt (h ^ 2 + (δ - a / 2) ^ 2)
  set c := Real.sqrt (h ^ 2 + (δ + a / 2) ^ 2)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hs0_sq : s0 ^ 2 = h ^ 2 + (a / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = h ^ 2 + (δ - a / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hc_sq : c ^ 2 = h ^ 2 + (δ + a / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hbc_sq : (b * c) ^ 2 = (s0 ^ 2 - δ ^ 2) ^ 2 + 4 * h ^ 2 * δ ^ 2 := by
    calc (b * c) ^ 2 = b ^ 2 * c ^ 2 := by ring
      _ = (h ^ 2 + (δ - a / 2) ^ 2) * (h ^ 2 + (δ + a / 2) ^ 2) := by rw [hb_sq, hc_sq]
      _ = (s0 ^ 2 - δ ^ 2) ^ 2 + 4 * h ^ 2 * δ ^ 2 := by rw [hs0_sq]; ring
  have hmid_le : s0 ^ 2 - δ ^ 2 ≤ b * c := by
    rcases le_or_gt (s0 ^ 2 - δ ^ 2) 0 with hneg | hpos
    · exact hneg.trans (mul_pos hb_pos hc_pos).le
    · exact (sq_le_sq₀ hpos.le (mul_pos hb_pos hc_pos).le).mp
        (by nlinarith [sq_nonneg h, sq_nonneg δ])
  have hsq_le : (2 * s0) ^ 2 ≤ (b + c) ^ 2 := by
    have : 4 * s0 ^ 2 = 2 * s0 ^ 2 + 2 * δ ^ 2 + 2 * (s0 ^ 2 - δ ^ 2) := by ring
    nlinarith [hb_sq, hc_sq, hs0_sq]
  refine ⟨(sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le, ⟨fun heq ↦ ?_, fun hδ ↦ ?_⟩⟩
  · have hsq_eq : (2 * s0) ^ 2 = (b + c) ^ 2 := congrArg (· ^ 2) heq
    have hbc_eq : s0 ^ 2 - δ ^ 2 = b * c := by
      have : 4 * s0 ^ 2 = b ^ 2 + c ^ 2 + 2 * (b * c) := by linarith
      nlinarith [hb_sq, hc_sq, hs0_sq]
    have h4 : 4 * h ^ 2 * δ ^ 2 = 0 := by
      have hsq' : (b * c) ^ 2 = (s0 ^ 2 - δ ^ 2) ^ 2 := congrArg (· ^ 2) hbc_eq.symm
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (by positivity))
  · dsimp only [s0, b, c]; rw [hδ]; ring_nf

/-- Steiner symmetrization does not increase perimeter: $p(T^*) \le p(T)$. -/
theorem perim_symmTriangleA_le (T : PlaneTriangle) (P : Plane) :
    perim (symmTriangleA T P) ≤ perim T := by
  rw [perim_def, perim_def, sideA_symmTriangleA, sideB_symmTriangleA_eq_sqrt,
    sideC_symmTriangleA_eq_sqrt, sideB_eq_sqrt_apex_offset, sideC_eq_sqrt_apex_offset]
  linarith [(sqrt_symm_perimeter_le_and_eq_iff (altA_pos T)
    (a := sideA T) (δ := ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫)).1]

/-- Steiner symmetrization preserves perimeter if and only if $b = c$:
$p(T^*) = p(T) \iff b = c$. -/
theorem perim_symmTriangleA_eq_iff (T : PlaneTriangle) (P : Plane) :
    perim (symmTriangleA T P) = perim T ↔ sideB T = sideC T := by
  rw [perim_def, perim_def, sideA_symmTriangleA, sideB_symmTriangleA_eq_sqrt,
    sideC_symmTriangleA_eq_sqrt, sideB_eq_sqrt_apex_offset, sideC_eq_sqrt_apex_offset]
  have hiff := (sqrt_symm_perimeter_le_and_eq_iff (altA_pos T)
    (a := sideA T) (δ := ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫)).2
  constructor
  · intro heq; rw [hiff.mp (by linarith)]; ring_nf
  · intro hbc
    have hsq := congrArg (· ^ 2) hbc
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hprod : 2 * sideA T * ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 := by
      linarith
    have hδ : ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (by positivity [sideA_pos T])
    linarith [hiff.mpr hδ]

end PerimeterInequality

/-! ### Section 4: Electrostatic Potential Increase and Equality Characterization -/

section PotentialInequality

private lemma volume_closedInterior_sdiff_interior_eq_zero (T : PlaneTriangle) :
    volume (T.closedInterior \ T.interior) = 0 := by
  rw [T.closedInterior_sdiff_interior, measure_iUnion_null_iff]
  intro i
  refine measure_mono_null (T.faceOpposite i).closedInterior_subset_affineSpan ?_
  have hlt : Module.finrank ℝ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction <
      Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin, direction_affineSpan]
    exact lt_of_le_of_lt
      (finrank_vectorSpan_range_le ℝ (T.faceOpposite i).points (n := 1) (by simp)) (by simp)
  refine Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_
  rw [htop, AffineSubspace.direction_top, finrank_top] at hlt
  exact lt_irrefl _ hlt

private lemma integrableOn_norm_inv_compact {K : Set Plane} (hK : IsCompact K) :
    IntegrableOn (fun z : Plane ↦ ‖z‖⁻¹) K volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  set R' : ℝ := max R 1
  have hsub : K ⊆ ball (0 : Plane) (R' + 1) := by
    intro y hy; rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.mp (hR hy), le_max_left R 1]
  have hball : IntegrableOn (fun y : Plane ↦ ‖y‖⁻¹) (ball (0 : Plane) (R' + 1)) volume := by
    have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
      (f := fun r : ℝ ↦ r⁻¹) (c := (0 : Plane)) (r := R' + 1)
    simp only [sub_zero, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hiff
    rw [hiff]
    exact (integrableOn_const (by simp : volume (Ioo (0 : ℝ) (R' + 1)) ≠ ⊤)).congr_fun
      (fun _ hy ↦ (mul_inv_cancel₀ hy.1.ne').symm) measurableSet_Ioo
  exact hball.mono_set hsub

private lemma measurableSet_vadd_interior (T : PlaneTriangle) (P : Plane) :
    MeasurableSet ((-P) +ᵥ T.interior) := by
  have : (-P) +ᵥ T.interior = (Homeomorph.vaddConst (-P)) '' T.interior := by
    ext z; simp only [mem_vadd_set, Homeomorph.vaddConst_apply, vadd_eq_add, mem_image]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, by rwa [add_comm] at h⟩,
      fun ⟨w, hw, h⟩ ↦ ⟨w, hw, by rwa [add_comm] at h⟩⟩
  rw [this]
  exact (Homeomorph.vaddConst (-P)).measurableEmbedding.measurableSet_image.mpr
    (isOpen_interior_triangle T).measurableSet

private lemma potentialIntegral_eq_lintegral_vadd_interior (T : PlaneTriangle) (P : Plane) :
    ENNReal.ofReal (potentialIntegral T P) =
      ∫⁻ z in (-P) +ᵥ T.interior, ENNReal.ofReal ‖z‖⁻¹ := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior
  let U : Set Plane := (-P) +ᵥ T.interior
  have hK : IsCompact K := T.isCompact_closedInterior.vadd (-P)
  have hU_meas : MeasurableSet U := measurableSet_vadd_interior T P
  have hsub : U ⊆ K := vadd_set_mono T.interior_subset_closedInterior
  have hint_U : IntegrableOn (fun z : Plane ↦ ‖z‖⁻¹) U volume :=
    (integrableOn_norm_inv_compact hK).mono_set hsub
  have hpot : potentialIntegral T P = ∫ z in K, ‖z‖⁻¹ := by
    rw [potentialIntegral_def]
    have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure Plane) (-P)
    have hemb : MeasurableEmbedding (fun X : Plane ↦ (-P) + X) :=
      (Homeomorph.addLeft (-P)).measurableEmbedding
    have hpre : (fun X : Plane ↦ (-P) + X) ⁻¹' K = T.closedInterior := by
      ext X; simp only [mem_preimage, K, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨Y, hY, hYX⟩ ↦ by rwa [add_left_cancel hYX.symm], fun hX ↦ ⟨X, hX, rfl⟩⟩
    rw [← hmp.setIntegral_preimage_emb hemb (fun z : Plane ↦ ‖z‖⁻¹) K, hpre]
    refine setIntegral_congr_fun T.measurableSet_closedInterior fun X _ ↦ ?_
    congr 1; abel_nf
  have hdiff : K \ U = (-P) +ᵥ (T.closedInterior \ T.interior) := by
    ext z; simp only [mem_sdiff, K, U, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨⟨X, hX, h1⟩, h2⟩ ↦ ⟨X, ⟨hX, fun hXi ↦ h2 ⟨X, hXi, h1⟩⟩, h1⟩,
      fun ⟨X, ⟨hX, hXi⟩, h1⟩ ↦ ⟨⟨X, hX, h1⟩, fun ⟨Y, hYi, h2⟩ ↦
        hXi (by rwa [add_left_cancel (h1.trans h2.symm)])⟩⟩
  have hae_KU : K =ᵐ[volume] U := ae_eq_set.mpr
    ⟨by rw [hdiff, MeasureTheory.measure_vadd, volume_closedInterior_sdiff_interior_eq_zero],
     measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  rw [hpot, setIntegral_congr_set hae_KU,
    ofReal_integral_eq_lintegral_ofReal hint_U
      (Filter.Eventually.of_forall fun z ↦ inv_nonneg.mpr (norm_nonneg z))]

private lemma inv_sqrt_add_sq_interval_le_and_eq_iff {r m ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    (∫ t in Ioo (m - ρ) (m + ρ), (Real.sqrt (r ^ 2 + t ^ 2))⁻¹) ≤
      (∫ t in Ioo (-ρ) ρ, (Real.sqrt (r ^ 2 + t ^ 2))⁻¹) ∧
      ((∫ t in Ioo (m - ρ) (m + ρ), (Real.sqrt (r ^ 2 + t ^ 2))⁻¹) =
        (∫ t in Ioo (-ρ) ρ, (Real.sqrt (r ^ 2 + t ^ 2))⁻¹) ↔ m = 0) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (r ^ 2 + t ^ 2))⁻¹
  let c0 : ℝ := g ρ
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).inv₀
      (fun t ↦ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hr2 (sq_nonneg t))).ne')
  let S1 : Set ℝ := Ioo (m - ρ) (m + ρ)
  let S2 : Set ℝ := Ioo (-ρ) ρ
  have hi1 : Integrable (S1.indicator (fun t ↦ g t - c0)) volume :=
    ((hg_cont.sub continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hi2 : Integrable (S2.indicator (fun t ↦ g t - c0)) volume :=
    ((hg_cont.sub continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hcmp_gt {t : ℝ} (ht : |t| < ρ) : c0 < g t := by
    have : t ^ 2 < ρ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hρ])
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  have hcmp_lt {t : ℝ} (ht : ρ < |t|) : g t < c0 := by
    have : ρ ^ 2 < t ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hρ])
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  have hpt : S1.indicator (fun t ↦ g t - c0) ≤ S2.indicator (fun t ↦ g t - c0) := by
    intro t; by_cases h1 : t ∈ S1 <;> by_cases h2 : t ∈ S2
    · simp [h1, h2]
    · simp only [indicator_of_mem h1, indicator_of_notMem h2]
      have habs : ρ ≤ |t| := by
        simp only [S2, mem_Ioo, not_and_or, not_lt] at h2
        rcases h2 with h | h
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h)
      rcases eq_or_lt_of_le habs with heq | hlt
      · have hsq : t ^ 2 = ρ ^ 2 := by rw [← sq_abs, heq]
        simp [g, c0, hsq]
      · exact sub_nonpos.mpr (hcmp_lt hlt).le
    · simp only [indicator_of_notMem h1, indicator_of_mem h2]
      exact sub_nonneg.mpr (hcmp_gt (abs_lt.mpr h2)).le
    · simp [h1, h2]
  have heval1 : (∫ t, S1.indicator (fun t ↦ g t - c0) t) = (∫ t in S1, g t) - (2 * ρ) * c0 := by
    rw [integral_indicator measurableSet_Ioo, integral_sub
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Ioo, show (m + ρ) - (m - ρ) = 2 * ρ by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have heval2 : (∫ t, S2.indicator (fun t ↦ g t - c0) t) = (∫ t in S2, g t) - (2 * ρ) * c0 := by
    rw [integral_indicator measurableSet_Ioo, integral_sub
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Ioo, show ρ - (-ρ) = 2 * ρ by ring, ENNReal.toReal_ofReal (by positivity)]
  have hineq := integral_mono hi1 hi2 hpt
  rw [heval1, heval2] at hineq
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hm ↦ by simp [hm]⟩⟩
  have hae := (integral_eq_iff_of_ae_le hi1 hi2 (Filter.Eventually.of_forall hpt)).mp
    (by rw [heval1, heval2, heq])
  have hset_ae : S1 =ᵐ[volume] S2 := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hae, volume.ae_ne ρ, volume.ae_ne (-ρ)] with t ht htr htnr
    have hne : g t - c0 ≠ 0 := by
      intro hz
      have hsqrt := inv_inj.mp (sub_eq_zero.mp hz)
      have hadd : r ^ 2 + t ^ 2 = r ^ 2 + ρ ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + t ^ 2), hsqrt, Real.sq_sqrt (by positivity)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : t ^ 2 = ρ ^ 2) with rfl | rfl
      · exact htr rfl
      · exact htnr rfl
    constructor
    · intro h1; by_contra h2
      simp only [indicator_of_mem h1, indicator_of_notMem h2] at ht; exact hne ht
    · intro h2; by_contra h1
      simp only [indicator_of_notMem h1, indicator_of_mem h2] at ht; exact hne ht.symm
  by_contra hm_ne
  rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt
  · have hsub : Ioo (max (-ρ) (m + ρ)) ρ ⊆ S2 \ S1 := fun t ht ↦ by
      simp only [mem_Ioo, max_lt_iff] at ht
      exact ⟨⟨ht.1.1, ht.2⟩, fun h1 ↦ by linarith [h1.2]⟩
    have hvol_pos : 0 < volume (Ioo (max (-ρ) (m + ρ)) ρ) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (by linarith) (by linarith)))
    exact hvol_pos.ne' (measure_mono_null hsub
      (measure_mono_null subset_union_right (measure_symmDiff_eq_zero_iff.mpr hset_ae)))
  · have hsub : Ioo (-ρ) (min ρ (m - ρ)) ⊆ S2 \ S1 := fun t ht ↦ by
      simp only [mem_Ioo, lt_min_iff] at ht
      exact ⟨⟨ht.1, ht.2.1⟩, fun h1 ↦ by linarith [h1.1]⟩
    have hvol_pos : 0 < volume (Ioo (-ρ) (min ρ (m - ρ))) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min (by linarith) (by linarith)))
    exact hvol_pos.ne' (measure_mono_null hsub
      (measure_mono_null subset_union_right (measure_symmDiff_eq_zero_iff.mpr hset_ae)))

private lemma line_potential_eq_ofReal (u : Plane) (hu : ‖u‖ = 1) (y : (ℝ ∙ u)ᗮ) (hy0 : y ≠ 0)
    (W : Set Plane) (a b : ℝ) (hsec : {t : ℝ | (y : Plane) + t • u ∈ W} = Ioo a b) :
    (∫⁻ t : ℝ, W.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)) =
      ENNReal.ofReal (∫ t in Ioo a b, (Real.sqrt (‖y‖ ^ 2 + t ^ 2))⁻¹) := by
  have hr2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
  have heq : (fun t : ℝ ↦ W.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)) =
      {t : ℝ | (y : Plane) + t • u ∈ W}.indicator
        (fun t ↦ ENNReal.ofReal (Real.sqrt (‖y‖ ^ 2 + t ^ 2))⁻¹) := by
    ext t; by_cases ht : (y : Plane) + t • u ∈ W
    · have hnorm : ‖(y : Plane) + t • u‖ = Real.sqrt (‖y‖ ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), TauCeti.norm_add_smul_sq u hu y t]
      simp [ht, hnorm]
    · simp [ht]
  rw [heq, hsec, lintegral_indicator measurableSet_Ioo]
  refine (ofReal_integral_eq_lintegral_ofReal ?_
    (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))).symm
  have hcont : Continuous fun t : ℝ ↦ (Real.sqrt (‖y‖ ^ 2 + t ^ 2))⁻¹ :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).inv₀
      (fun t ↦ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hr2 (sq_nonneg t))).ne')
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma measurePreserving_smul_normalBC (T : PlaneTriangle) :
    MeasurePreserving
      (fun c : ℝ ↦ (⟨c • normalBC T, Submodule.smul_mem _ c (mem_orthogonal_normalBC T)⟩ :
        (ℝ ∙ unitBC T)ᗮ)) volume volume := by
  let u := unitBC T; let n := normalBC T
  let e : ℝ ≃ₗ[ℝ] (ℝ ∙ u)ᗮ :=
    { toFun := fun c ↦ ⟨c • n, Submodule.smul_mem _ c (mem_orthogonal_normalBC T)⟩
      invFun := fun y ↦ ⟪(y : Plane), n⟫
      map_add' := fun a b ↦ Subtype.ext (add_smul a b n)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b n)
      left_inv := fun c ↦ by simp [n, real_inner_smul_left, norm_normalBC]
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy_u : ⟪(y : Plane), u⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
        conv_rhs => rw [frame_decomp (norm_unitBC T) (normalBC_eq_or_neg T) (y : Plane)]
        rw [hy_u, zero_smul, zero_add] }
  let L : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ := LinearIsometryEquiv.ofBounds e
    (fun c ↦ by simp [e, norm_smul, n, norm_normalBC])
    (fun y ↦ by
      have hy : (y : Plane) = ⟪(y : Plane), n⟫ • n := by
        have hy_u : ⟪(y : Plane), u⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
        conv_lhs => rw [frame_decomp (norm_unitBC T) (normalBC_eq_or_neg T) (y : Plane)]
        rw [hy_u, zero_smul, zero_add]
      have hnorm : ‖y‖ = |⟪(y : Plane), n⟫| := by
        calc ‖y‖ = ‖(y : Plane)‖ := rfl
          _ = ‖⟪(y : Plane), n⟫ • n‖ := congrArg norm hy
          _ = |⟪(y : Plane), n⟫| := by simp [norm_smul, n, norm_normalBC]
      simp [e, hnorm])
  exact L.measurePreserving

private lemma exists_two_mem_Ioo_of_ae {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hae : ∀ᵐ c : ℝ ∂volume, c ∈ Ioo a b → P c) :
    ∃ c1 c2, c1 ∈ Ioo a b ∧ c2 ∈ Ioo a b ∧ c1 ≠ c2 ∧ P c1 ∧ P c2 := by
  have hI : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨c1, hc1, hP1⟩ : ∃ c1 ∈ Ioo a b, P c1 := by
    by_contra hnot; push Not at hnot
    exact hI.ne' (measure_mono_null
      (fun c hc ↦ by simp only [mem_ofPred_eq, not_imp]; exact ⟨hc, hnot c hc⟩)
      (ae_iff.mp hae))
  have hI2 : 0 < volume (Ioo a b \ {c1}) := by
    rw [measure_sdiff_null (measure_singleton c1)]; exact hI
  obtain ⟨c2, hc2, hP2⟩ : ∃ c2 ∈ Ioo a b \ {c1}, P c2 := by
    by_contra hnot; push Not at hnot
    exact hI2.ne' (measure_mono_null
      (fun c hc ↦ by simp only [mem_ofPred_eq, not_imp]; exact ⟨hc.1, hnot c hc⟩) (ae_iff.mp hae))
  exact ⟨c1, c2, hc1, hc2.1, fun h ↦ hc2.2 (mem_singleton_iff.mpr h.symm), hP1, hP2⟩

private lemma lintegral_line_eq_zero_of_empty {u : Plane} {y : (ℝ ∙ u)ᗮ} {W : Set Plane}
    (hemp : {t : ℝ | (y : Plane) + t • u ∈ W} = ∅) :
    (∫⁻ t : ℝ, W.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)) = 0 := by
  have : (fun t : ℝ ↦ W.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)) =
      fun _ ↦ 0 := by
    ext t; have ht : (y : Plane) + t • u ∉ W := by
      change t ∉ {t : ℝ | (y : Plane) + t • u ∈ W}; rw [hemp]; simp
    simp [ht]
  rw [this, lintegral_zero]

private lemma potentialIntegral_symmTriangleA_le_and_eq_iff {T : PlaneTriangle} {P : Plane}
    (hP : P ∈ T.closedInterior) :
    potentialIntegral T P ≤ potentialIntegral (symmTriangleA T P) P ∧
      (potentialIntegral (symmTriangleA T P) P = potentialIntegral T P ↔
        sideB T = sideC T ∧ ⟪P - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0) := by
  let u := unitBC T; let hu := norm_unitBC T; let n := normalBC T
  let U : Set Plane := (-P) +ᵥ T.interior
  let U' : Set Plane := (-P) +ᵥ (symmTriangleA T P).interior
  have hU_meas : NullMeasurableSet U volume := (measurableSet_vadd_interior T P).nullMeasurableSet
  have hU'_eq : U' = TauCeti.steinerSymmetrization u hu U := vadd_interior_symmTriangleA T P
  have hU'_meas : NullMeasurableSet U' volume := by
    rw [hU'_eq]; exact TauCeti.nullMeasurableSet_steinerSymmetrization u hu hU_meas
  let m (W : Set Plane) (y : (ℝ ∙ u)ᗮ) : ℝ≥0∞ :=
    ∫⁻ t : ℝ, W.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)
  have hg (W : Set Plane) (hW : NullMeasurableSet W volume) :
      AEMeasurable (W.indicator fun z : Plane ↦ ENNReal.ofReal ‖z‖⁻¹) volume :=
    (continuous_norm.measurable.inv.ennreal_ofReal).aemeasurable.indicator₀ hW
  have hmeas (W : Set Plane) (hW : NullMeasurableSet W volume) : AEMeasurable (m W) volume :=
    TauCeti.aemeasurable_lintegral_line u hu (hg W hW)
  have hformula (W : Set Plane) (hW : NullMeasurableSet W volume) :
      (∫⁻ z in W, ENNReal.ofReal ‖z‖⁻¹) = ∫⁻ y, m W y := by
    rw [← lintegral_indicator₀ hW]
    exact TauCeti.lintegral_eq_lintegral_lintegral_line u hu (hg W hW)
  have hpotU : ENNReal.ofReal (potentialIntegral T P) = ∫⁻ y, m U y := by
    rw [potentialIntegral_eq_lintegral_vadd_interior, hformula U hU_meas]
  have hpotU' : ENNReal.ofReal (potentialIntegral (symmTriangleA T P) P) = ∫⁻ y, m U' y := by
    rw [potentialIntegral_eq_lintegral_vadd_interior, hformula U' hU'_meas]
  have hpotU_ne_top : (∫⁻ y, m U y) ≠ ∞ := by rw [← hpotU]; exact ENNReal.ofReal_ne_top
  have h_ae_ne_zero : ∀ᵐ y : (ℝ ∙ u)ᗮ ∂volume, y ≠ 0 := by
    rw [ae_iff]; push Not; rw [Set.ofPred_eq_eq_singleton]
    have hpre :
        (fun c : ℝ ↦ (⟨c • n, Submodule.smul_mem _ c (mem_orthogonal_normalBC T)⟩ :
          (ℝ ∙ u)ᗮ)) ⁻¹' ({0} : Set (ℝ ∙ u)ᗮ) = ({0} : Set ℝ) := by
      ext c; simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, Submodule.coe_zero,
        smul_eq_zero]
      exact ⟨fun h ↦ h.resolve_right (by intro h0; have := norm_normalBC T; simp [n, h0] at this),
        fun h ↦ Or.inl h⟩
    rw [← (measurePreserving_smul_normalBC T).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet, hpre]
    exact measure_singleton 0
  set yP : ℝ := ⟪P - vertB T, n⟫
  set xB : ℝ := -⟪P - vertB T, u⟫
  set xA : ℝ := ⟪vertA T - vertB T, u⟫ - ⟪P - vertB T, u⟫
  have hyP_bounds : 0 ≤ yP ∧ yP ≤ altA T := by
    have hP' : P = footBC T P + (0 : ℝ) • unitBC T + yP • normalBC T := by
      rw [zero_smul, add_zero, ← p_sub_footBC]; abel
    rw [hP'] at hP
    exact (mem_closedInterior_T_iff_frame T P 0 yP |>.mp hP).1
  have hcomp : ∀ᵐ y : (ℝ ∙ u)ᗮ ∂volume,
      m U y ≤ m U' y ∧
        (m U y = m U' y ↔
          (0 < yP + ⟪(y : Plane), n⟫ ∧ yP + ⟪(y : Plane), n⟫ < altA T →
            (1 - (yP + ⟪(y : Plane), n⟫) / altA T) * (xB + sideA T / 2) +
              ((yP + ⟪(y : Plane), n⟫) / altA T) * xA = 0)) := by
    filter_upwards [h_ae_ne_zero] with y hy0
    have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_decomp : (y : Plane) = ⟪(y : Plane), n⟫ • n := by
      have hy_u : ⟪(y : Plane), u⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      conv_lhs => rw [frame_decomp hu (normalBC_eq_or_neg T) (y : Plane)]
      rw [hy_u, zero_smul, zero_add]
    set s : ℝ := yP + ⟪(y : Plane), n⟫
    have hPy : P + (y : Plane) = footBC T P + s • n := by
      calc P + (y : Plane) = footBC T P + (P - footBC T P) + (y : Plane) := by abel
        _ = footBC T P + ⟪P - vertB T, n⟫ • n + ⟪(y : Plane), n⟫ • n := by
            rw [p_sub_footBC]; conv_lhs => rw [hy_decomp]
        _ = footBC T P + s • n := by dsimp only [s, yP, n]; rw [add_smul]; abel
    have hsecU : {t : ℝ | (y : Plane) + t • u ∈ U} =
        {t : ℝ | footBC T P + t • unitBC T + s • normalBC T ∈ T.interior} := by
      ext t; simp only [U, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      have hpt : P + ((y : Plane) + t • u) = footBC T P + t • unitBC T + s • normalBC T := by
        calc P + ((y : Plane) + t • u) = (P + (y : Plane)) + t • u := by abel
          _ = footBC T P + t • unitBC T + s • normalBC T := by rw [hPy]; dsimp only [u, n]; abel
      rw [hpt]
    have hsecU' : {t : ℝ | (y : Plane) + t • u ∈ U'} =
        {t : ℝ | footBC T P + t • unitBC T + s • normalBC T ∈ (symmTriangleA T P).interior} := by
      ext t; simp only [U', mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
      have hpt : P + ((y : Plane) + t • u) = footBC T P + t • unitBC T + s • normalBC T := by
        calc P + ((y : Plane) + t • u) = (P + (y : Plane)) + t • u := by abel
          _ = footBC T P + t • unitBC T + s • normalBC T := by rw [hPy]; dsimp only [u, n]; abel
      rw [hpt]
    by_cases hs : 0 < s ∧ s < altA T
    · set ρ : ℝ := (1 - s / altA T) * (sideA T / 2)
      set mid : ℝ := (1 - s / altA T) * (xB + sideA T / 2) + (s / altA T) * xA
      have hρ_pos : 0 < ρ := mul_pos (sub_pos.mpr ((div_lt_one (altA_pos T)).mpr hs.2))
        (by linarith [sideA_pos T])
      have hSU_eq : {t : ℝ | (y : Plane) + t • u ∈ U} = Ioo (mid - ρ) (mid + ρ) := by
        rw [hsecU]; ext t; simp only [mem_ofPred_eq]; rw [mem_interior_T_iff_frame]
        simp only [hs, true_and, mem_Ioo]
        dsimp only [mid, ρ, xB, xA, u]
        constructor <;> intro h <;> constructor <;> linarith
      have hSU'_eq : {t : ℝ | (y : Plane) + t • u ∈ U'} = Ioo (-ρ) ρ := by
        rw [hsecU']; ext t; simp only [mem_ofPred_eq]; rw [mem_interior_symmTriangleA_iff_frame]
        simp only [hs, true_and, mem_Ioo, abs_lt]; dsimp only [ρ]; rfl
      have hmU := line_potential_eq_ofReal u hu y hy0 U (mid - ρ) (mid + ρ) hSU_eq
      have hmU' := line_potential_eq_ofReal u hu y hy0 U' (-ρ) ρ hSU'_eq
      have h1d := inv_sqrt_add_sq_interval_le_and_eq_iff hr_pos hρ_pos (m := mid)
      change ∫⁻ t : ℝ, U.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u) ≤
          ∫⁻ t : ℝ, U'.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u) ∧
        ((∫⁻ t : ℝ, U.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)) =
          (∫⁻ t : ℝ, U'.indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹) ((y : Plane) + t • u)) ↔
            0 < s ∧ s < altA T → mid = 0)
      rw [hmU, hmU']
      refine ⟨ENNReal.ofReal_le_ofReal h1d.1, ?_⟩
      rw [ENNReal.ofReal_eq_ofReal_iff
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)),
        h1d.2]
      exact ⟨fun h _ ↦ h, fun h ↦ h hs⟩
    · have hempU : {t : ℝ | (y : Plane) + t • u ∈ U} = ∅ := by
        rw [hsecU]; ext t; simp only [mem_ofPred_eq]; rw [mem_interior_T_iff_frame]; simp [hs]
      have hempU' : {t : ℝ | (y : Plane) + t • u ∈ U'} = ∅ := by
        rw [hsecU']; ext t; simp only [mem_ofPred_eq]; rw [mem_interior_symmTriangleA_iff_frame]
        simp [hs]
      dsimp only [m]
      rw [lintegral_line_eq_zero_of_empty hempU, lintegral_line_eq_zero_of_empty hempU']
      exact ⟨le_rfl, ⟨fun _ h ↦ absurd h hs, fun _ ↦ rfl⟩⟩
  have hle_lint := lintegral_mono_ae (hcomp.mono fun _ h ↦ h.1)
  rw [← hpotU, ← hpotU'] at hle_lint
  have hpot'_nonneg : 0 ≤ potentialIntegral (symmTriangleA T P) P := by
    rw [potentialIntegral_def]
    exact setIntegral_nonneg (symmTriangleA T P).measurableSet_closedInterior
      fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hle : potentialIntegral T P ≤ potentialIntegral (symmTriangleA T P) P :=
    (ENNReal.ofReal_le_ofReal_iff hpot'_nonneg).mp hle_lint
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨hbc, hmidP⟩ ↦ ?_⟩⟩
  · have hlint_eq : (∫⁻ y, m U y) = ∫⁻ y, m U' y := by rw [← hpotU, ← hpotU', heq]
    have hae_m := (lintegral_eq_iff_ae_eq_of_ae_le hpotU_ne_top (hmeas U' hU'_meas)
      (hcomp.mono fun _ h ↦ h.1)).mp hlint_eq
    have hae_lin : ∀ᵐ y : (ℝ ∙ u)ᗮ ∂volume,
        0 < yP + ⟪(y : Plane), n⟫ ∧ yP + ⟪(y : Plane), n⟫ < altA T →
          (1 - (yP + ⟪(y : Plane), n⟫) / altA T) * (xB + sideA T / 2) +
            ((yP + ⟪(y : Plane), n⟫) / altA T) * xA = 0 := by
      filter_upwards [hae_m, hcomp] with y hy hc; exact hc.2.mp hy
    have hae_c : ∀ᵐ c : ℝ ∂volume, c ∈ Ioo (-yP) (altA T - yP) →
        (1 - (yP + c) / altA T) * (xB + sideA T / 2) + ((yP + c) / altA T) * xA = 0 := by
      filter_upwards [(measurePreserving_smul_normalBC T).quasiMeasurePreserving.ae hae_lin]
        with c hc hmem
      have hinner : ⟪c • normalBC T, n⟫ = c := by simp [n, real_inner_smul_left, norm_normalBC]
      rw [hinner] at hc
      exact hc ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    obtain ⟨c1, c2, _, _, hc12, hc1_eq, hc2_eq⟩ :=
      exists_two_mem_Ioo_of_ae (by linarith [hyP_bounds.1, hyP_bounds.2, altA_pos T]) hae_c
    have hdiff_eq : (c2 - c1) / altA T * (xA - (xB + sideA T / 2)) = 0 := by
      have hh_ne := (altA_pos T).ne'
      have hring :
          ((1 - (yP + c2) / altA T) * (xB + sideA T / 2) + ((yP + c2) / altA T) * xA) -
          ((1 - (yP + c1) / altA T) * (xB + sideA T / 2) + ((yP + c1) / altA T) * xA) =
            (c2 - c1) / altA T * (xA - (xB + sideA T / 2)) := by field_simp; ring
      linarith
    have hxA_eq : xA = xB + sideA T / 2 := by
      have hne : (c2 - c1) / altA T ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hc12.symm) (altA_pos T).ne'
      linarith [(mul_eq_zero.mp hdiff_eq).resolve_left hne]
    have hxB_eq : xB + sideA T / 2 = 0 := by rw [hxA_eq] at hc1_eq; linarith
    have hPmid : ⟪P - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 := by
      have h1 : P - midpoint ℝ (vertB T) (vertC T) = (P - vertB T) - (sideA T / 2) • unitBC T := by
        rw [midpoint_vertB_vertC]; abel
      rw [h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitBC,
        one_pow, mul_one]
      dsimp only [xB, u] at hxB_eq; linarith
    have hδ : ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 := by
      rw [inner_vertA_sub_midpoint_unitBC]
      dsimp only [xA, xB, u] at hxA_eq hxB_eq; linarith
    refine ⟨?_, hPmid⟩
    rw [sideB_eq_sqrt_apex_offset, sideC_eq_sqrt_apex_offset, hδ]; ring_nf
  · have hxB0 : ⟪P - vertB T, unitBC T⟫ = sideA T / 2 := by
      have h1 : P - midpoint ℝ (vertB T) (vertC T) = (P - vertB T) - (sideA T / 2) • unitBC T := by
        rw [midpoint_vertB_vertC]; abel
      rw [h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitBC,
        one_pow, mul_one] at hmidP
      linarith
    have hδ0 : ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 := by
      have hsq := congrArg (· ^ 2) hbc
      rw [sideB_eq_sqrt_apex_offset, sideC_eq_sqrt_apex_offset, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)] at hsq
      have hprod : 2 * sideA T * ⟪vertA T - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 := by
        linarith
      exact (mul_eq_zero.mp hprod).resolve_left (by positivity [sideA_pos T])
    have hxA0 : ⟪vertA T - vertB T, unitBC T⟫ = sideA T / 2 := by
      linarith [inner_vertA_sub_midpoint_unitBC T]
    have hTsymm : symmTriangleA T P = T := by
      refine Affine.Simplex.ext fun i ↦ ?_
      fin_cases i
      · change (symmTriangleA T P).points 0 = T.points 0
        rw [← vertA_def, ← vertA_def, vertA_symmTriangleA]
        calc footBC T P + altA T • normalBC T
          _ = (footBC T P + (vertA T - footBC T P)) -
                (⟪vertA T - vertB T, unitBC T⟫ - ⟪P - vertB T, unitBC T⟫) • unitBC T := by
              rw [vertA_sub_footBC]; abel
          _ = vertA T := by rw [hxA0, hxB0, sub_self, zero_smul]; abel
      · change (symmTriangleA T P).points 1 = T.points 1
        rw [← vertB_def, ← vertB_def, vertB_symmTriangleA, footBC_def, hxB0,
          sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, sub_self, add_zero]
      · change (symmTriangleA T P).points 2 = T.points 2
        rw [← vertC_def, ← vertC_def, vertC_symmTriangleA, footBC_def, hxB0,
          add_assoc, ← add_smul, show sideA T / 2 + sideA T / 2 = sideA T by ring,
          ← vertC_sub_vertB]
        abel
    rw [hTsymm]

/-- Steiner symmetrization does not decrease the electrostatic potential at $P$: for $P \in T$,
$\int_T \|X - P\|^{-1}\,dA(X) \le \int_{T^*} \|X - P\|^{-1}\,dA(X)$. -/
theorem potentialIntegral_symmTriangleA_ge (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral T P ≤ potentialIntegral (symmTriangleA T P) P :=
  (potentialIntegral_symmTriangleA_le_and_eq_iff hP).1

/-- For $P \in T$, Steiner symmetrization preserves the electrostatic potential at $P$ if and
only if $AB = AC$ and $P$ lies on the perpendicular bisector of $BC$. -/
theorem potentialIntegral_symmTriangleA_eq_iff (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral (symmTriangleA T P) P = potentialIntegral T P ↔
      sideB T = sideC T ∧ ⟪P - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0 :=
  (potentialIntegral_symmTriangleA_le_and_eq_iff hP).2

end PotentialInequality

/-! ### Section 5: Cyclic Symmetrizations Along Sides $CA$ and $AB$ -/

section CyclicSymmetrizations

private lemma perim_reindex_cycle3_symm (T : PlaneTriangle) :
    perim (T.reindex cycle3.symm) = perim T := by
  rw [perim_def, perim_def, sideA_reindex_cycle3_symm, sideB_reindex_cycle3_symm,
    sideC_reindex_cycle3_symm]; ring

private lemma perim_reindex_cycle3 (T : PlaneTriangle) :
    perim (T.reindex cycle3) = perim T := by
  rw [perim_def, perim_def, sideA_reindex_cycle3, sideB_reindex_cycle3, sideC_reindex_cycle3]; ring

private lemma potentialIntegral_reindex (T : PlaneTriangle) (e : Fin 3 ≃ Fin 3) (P : Plane) :
    potentialIntegral (T.reindex e) P = potentialIntegral T P := by
  rw [potentialIntegral_def, potentialIntegral_def, Simplex.closedInterior_reindex]

theorem mem_closedInterior_symmTriangleB (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) : P ∈ (symmTriangleB T P).closedInterior := by
  rw [symmTriangleB, Simplex.closedInterior_reindex]
  exact mem_closedInterior_symmTriangleA (T.reindex cycle3.symm) P
    (by rwa [Simplex.closedInterior_reindex])

theorem mem_interior_symmTriangleB (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.interior) : P ∈ (symmTriangleB T P).interior := by
  rw [symmTriangleB, Simplex.interior_reindex]
  exact mem_interior_symmTriangleA (T.reindex cycle3.symm) P (by rwa [Simplex.interior_reindex])

theorem perim_symmTriangleB_le (T : PlaneTriangle) (P : Plane) :
    perim (symmTriangleB T P) ≤ perim T := by
  rw [symmTriangleB, perim_reindex_cycle3, ← perim_reindex_cycle3_symm T]
  exact perim_symmTriangleA_le (T.reindex cycle3.symm) P

theorem perim_symmTriangleB_eq_iff (T : PlaneTriangle) (P : Plane) :
    perim (symmTriangleB T P) = perim T ↔ sideC T = sideA T := by
  rw [symmTriangleB, perim_reindex_cycle3, ← perim_reindex_cycle3_symm T,
    perim_symmTriangleA_eq_iff, sideB_reindex_cycle3_symm, sideC_reindex_cycle3_symm]

theorem potentialIntegral_symmTriangleB_ge (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral T P ≤ potentialIntegral (symmTriangleB T P) P := by
  rw [symmTriangleB, potentialIntegral_reindex, ← potentialIntegral_reindex T cycle3.symm P]
  exact potentialIntegral_symmTriangleA_ge (T.reindex cycle3.symm) P
    (by rwa [Simplex.closedInterior_reindex])

theorem potentialIntegral_symmTriangleB_eq_iff (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral (symmTriangleB T P) P = potentialIntegral T P ↔
      sideC T = sideA T ∧ ⟪P - midpoint ℝ (vertC T) (vertA T), unitCA T⟫ = 0 := by
  rw [symmTriangleB, potentialIntegral_reindex, ← potentialIntegral_reindex T cycle3.symm P,
    potentialIntegral_symmTriangleA_eq_iff _ _ (by rwa [Simplex.closedInterior_reindex]),
    sideB_reindex_cycle3_symm, sideC_reindex_cycle3_symm, unitBC_reindex_cycle3_symm]
  simp only [vertA_def, vertB_def, vertC_def]; rfl

theorem mem_closedInterior_symmTriangleC (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) : P ∈ (symmTriangleC T P).closedInterior := by
  rw [symmTriangleC, Simplex.closedInterior_reindex]
  exact mem_closedInterior_symmTriangleA (T.reindex cycle3) P
    (by rwa [Simplex.closedInterior_reindex])

theorem mem_interior_symmTriangleC (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.interior) : P ∈ (symmTriangleC T P).interior := by
  rw [symmTriangleC, Simplex.interior_reindex]
  exact mem_interior_symmTriangleA (T.reindex cycle3) P (by rwa [Simplex.interior_reindex])

theorem perim_symmTriangleC_le (T : PlaneTriangle) (P : Plane) :
    perim (symmTriangleC T P) ≤ perim T := by
  rw [symmTriangleC, perim_reindex_cycle3_symm, ← perim_reindex_cycle3 T]
  exact perim_symmTriangleA_le (T.reindex cycle3) P

theorem perim_symmTriangleC_eq_iff (T : PlaneTriangle) (P : Plane) :
    perim (symmTriangleC T P) = perim T ↔ sideA T = sideB T := by
  rw [symmTriangleC, perim_reindex_cycle3_symm, ← perim_reindex_cycle3 T,
    perim_symmTriangleA_eq_iff, sideB_reindex_cycle3, sideC_reindex_cycle3]

theorem potentialIntegral_symmTriangleC_ge (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral T P ≤ potentialIntegral (symmTriangleC T P) P := by
  rw [symmTriangleC, potentialIntegral_reindex, ← potentialIntegral_reindex T cycle3 P]
  exact potentialIntegral_symmTriangleA_ge (T.reindex cycle3) P
    (by rwa [Simplex.closedInterior_reindex])

theorem potentialIntegral_symmTriangleC_eq_iff (T : PlaneTriangle) (P : Plane)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral (symmTriangleC T P) P = potentialIntegral T P ↔
      sideA T = sideB T ∧ ⟪P - midpoint ℝ (vertA T) (vertB T), unitAB T⟫ = 0 := by
  rw [symmTriangleC, potentialIntegral_reindex, ← potentialIntegral_reindex T cycle3 P,
    potentialIntegral_symmTriangleA_eq_iff _ _ (by rwa [Simplex.closedInterior_reindex]),
    sideB_reindex_cycle3, sideC_reindex_cycle3, unitBC_reindex_cycle3]
  simp only [vertA_def, vertB_def, vertC_def]; rfl

end CyclicSymmetrizations

/-! ### Centroid Invariance Under Steiner Symmetrization -/

section CentroidPreservation

/-- Steiner symmetrization about the line through the centroid $G$ perpendicular to $BC$
preserves the centroid. -/
theorem centroidPt_symmTriangleA_of_eq (T : PlaneTriangle) (P : Plane)
    (hP : P = centroidPt T) : centroidPt (symmTriangleA T P) = centroidPt T := by
  subst hP
  have hG_vec : centroidPt T - vertB T =
      (3 : ℝ)⁻¹ • ((vertA T - vertB T) + (vertC T - vertB T)) := by
    rw [centroidPt_def, ← vsub_eq_sub, T.centroid_vsub_eq (vertB T), Fin.sum_univ_three]
    simp only [← vertA_def, ← vertB_def, ← vertC_def, vsub_self, vsub_eq_sub]; norm_num
  have hG_coords : centroidPt T = footBC T (centroidPt T) + (altA T / 3) • normalBC T := by
    have hinner_n : ⟪centroidPt T - vertB T, normalBC T⟫ = altA T / 3 := by
      rw [hG_vec, vertA_sub_vertB, vertC_sub_vertB, real_inner_smul_left, inner_add_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_unitBC_normalBC, real_inner_self_eq_norm_sq, norm_normalBC, one_pow]; ring
    calc centroidPt T = footBC T (centroidPt T) + (centroidPt T - footBC T (centroidPt T)) := by
          abel
      _ = footBC T (centroidPt T) + (altA T / 3) • normalBC T := by rw [p_sub_footBC, hinner_n]
  have hG_symm : centroidPt (symmTriangleA T (centroidPt T)) =
      footBC T (centroidPt T) + (altA T / 3) • normalBC T := by
    have hv := (symmTriangleA T (centroidPt T)).centroid_vsub_eq (footBC T (centroidPt T))
    rw [← centroidPt_def, Fin.sum_univ_three] at hv
    simp only [← vertA_def, ← vertB_def, ← vertC_def, vertA_symmTriangleA, vertB_symmTriangleA,
      vertC_symmTriangleA, vsub_eq_sub] at hv
    have hsum : (footBC T (centroidPt T) + altA T • normalBC T - footBC T (centroidPt T)) +
        (footBC T (centroidPt T) - (sideA T / 2) • unitBC T - footBC T (centroidPt T)) +
        (footBC T (centroidPt T) + (sideA T / 2) • unitBC T - footBC T (centroidPt T)) =
        altA T • normalBC T := by abel
    rw [hsum, smul_smul] at hv
    calc centroidPt (symmTriangleA T (centroidPt T))
      _ = footBC T (centroidPt T) +
            (centroidPt (symmTriangleA T (centroidPt T)) - footBC T (centroidPt T)) := by abel
      _ = footBC T (centroidPt T) + (altA T / 3) • normalBC T := by rw [hv]; ring_nf
  rw [hG_symm, ← hG_coords]

/-- Steiner symmetrization about $CA$ through $G$ preserves the centroid. -/
theorem centroidPt_symmTriangleB_of_eq (T : PlaneTriangle) (P : Plane)
    (hP : P = centroidPt T) : centroidPt (symmTriangleB T P) = centroidPt T := by
  rw [symmTriangleB, centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def,
    centroidPt_symmTriangleA_of_eq (T.reindex cycle3.symm) P
      (by rwa [centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def]),
    centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def]

/-- Steiner symmetrization about $AB$ through $G$ preserves the centroid. -/
theorem centroidPt_symmTriangleC_of_eq (T : PlaneTriangle) (P : Plane)
    (hP : P = centroidPt T) : centroidPt (symmTriangleC T P) = centroidPt T := by
  rw [symmTriangleC, centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def,
    centroidPt_symmTriangleA_of_eq (T.reindex cycle3) P
      (by rwa [centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def]),
    centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def]

end CentroidPreservation

end Papers.arxiv_2609_11370
