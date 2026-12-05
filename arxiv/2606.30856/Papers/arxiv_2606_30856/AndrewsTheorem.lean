module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.SortedFacetNormals

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Andrews' Theorem for Vertices, Towers, and `k`-Faces

This module completes the proof of Andrews' theorem (`\label{thm:volume-vertex}`,
`\label{thm:volume-tower}`, and the `k`-face bound in Section 3) following Konyagin--Sevast'yanov as
presented by Travis Dillon (`arXiv:2606.30856v1`, Sections 2--3).

## Main Declarations

* `andrewsVertexConst` and `andrews_vertex_bound`: for any full-dimensional lattice polytope
  `P ⊆ EuclideanSpace ℝ (Fin d)`, `vertexCount P ≤ andrewsVertexConst d * Vol(P)^((d - 1)/(d + 1))`.
* `andrewsTowerConst` and `andrews_tower_bound`: for any full-dimensional lattice polytope
  `P ⊆ EuclideanSpace ℝ (Fin d)`, `towerCount d P ≤ andrewsTowerConst d * Vol(P)^((d - 1)/(d + 1))`.
* `andrews_kFace_bound`: for any `k ≤ d`, the number of `k`-faces of `P` is at most
  `andrewsTowerConst d * Vol(P)^((d - 1)/(d + 1))`.
-/

@[expose] public section

namespace Papers.arxiv_2606_30856

open scoped EuclideanGeometry ENNReal Pointwise
open Convex MeasureTheory

/-! ### 1. Elementary discrete integral inequalities -/

section DiscreteIntegralBounds

private lemma sum_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) ^ (-α) ≤
      (1 / (1 - α)) * (m : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  have hterm : ∀ j : ℕ, (1 - α) * ((j + 1 : ℕ) : ℝ) ^ (-α) ≤
      ((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α) := by
    intro j
    have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le hj1.le hj
      (add_sub_cancel α 1)
    have hmul : ((j + 1 : ℕ) : ℝ) ^ α *
        ((1 - α) * ((j + 1 : ℕ) : ℝ) ^ (-α) + (j : ℝ) ^ (1 - α)) ≤
        ((j + 1 : ℕ) : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ (1 - α) := by
      calc ((j + 1 : ℕ) : ℝ) ^ α *
            ((1 - α) * ((j + 1 : ℕ) : ℝ) ^ (-α) + (j : ℝ) ^ (1 - α))
          = (1 - α) * (((j + 1 : ℕ) : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ (-α)) +
              ((j + 1 : ℕ) : ℝ) ^ α * (j : ℝ) ^ (1 - α) := by ring
        _ ≤ (1 - α) * (1 : ℝ) + (α * ((j + 1 : ℕ) : ℝ) + (1 - α) * (j : ℝ)) := by
              rw [← Real.rpow_add hj1, add_neg_cancel, Real.rpow_zero]
              exact add_le_add_right hamgm _
        _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        _ = ((j + 1 : ℕ) : ℝ) ^ α * ((j + 1 : ℕ) : ℝ) ^ (1 - α) := by
              rw [← Real.rpow_add hj1, add_sub_cancel, Real.rpow_one]
    have hle := le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hj1 α)
    linarith
  have hsum : (1 - α) * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (1 - α) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range m, (1 - α) * ((j + 1 : ℕ) : ℝ) ^ (-α)
        ≤ ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℝ) ^ (1 - α) - ((0 : ℕ) : ℝ) ^ (1 - α) :=
          Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - α)) m
      _ = (m : ℝ) ^ (1 - α) := by rw [Nat.cast_zero, Real.zero_rpow h1α.ne', sub_zero]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h1α, mul_comm]
  exact hsum

private lemma rpow_three_halves_le_sum_sqrt (m : ℕ) :
    (2 / 3 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2) ≤
      ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hterm : ∀ j : ℕ,
      (2 / 3 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) - (j : ℝ) ^ ((3 : ℝ) / 2)) ≤
        ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    intro j
    rcases j with _ | j
    · norm_num
    · set x : ℝ := (j : ℝ) + 1
      set y : ℝ := (j : ℝ) + 2
      have hx1 : 1 ≤ x := by
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hyx : y = x + 1 := by dsimp only [x, y]; ring
      have hcast1 : ((j + 1 : ℕ) : ℝ) = x := by push_cast; ring
      have hcast2 : ((j + 1 + 1 : ℕ) : ℝ) = y := by push_cast; ring
      have h32_y : y ^ ((3 : ℝ) / 2) = y * y ^ ((1 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one]
      have h32_x : x ^ ((3 : ℝ) / 2) = x * x ^ ((1 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one]
      have hsq : ((x - 1 / 2) * y ^ ((1 : ℝ) / 2)) ^ 2 ≤ (x * x ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2,
          ← Real.rpow_natCast (y ^ ((1 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
        norm_num
        rw [hyx]
        have hcub : (x - 1 / 2) ^ 2 * (x + 1) ≤ x ^ 2 * x := by
          linarith [show x ^ 2 * x - (x - 1 / 2) ^ 2 * (x + 1) = (3 / 4) * x - 1 / 4 by ring]
        linarith
      have hsqrt_le : (x - 1 / 2) * y ^ ((1 : ℝ) / 2) ≤ x ^ ((3 : ℝ) / 2) := by
        rw [h32_x]
        have hlhs_nn : 0 ≤ (x - 1 / 2) * y ^ ((1 : ℝ) / 2) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
        have hrhs_nn : 0 ≤ x * x ^ ((1 : ℝ) / 2) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
        nlinarith
      rw [hyx] at hsqrt_le
      rw [hcast1, hcast2, h32_y, hyx]
      linarith
  calc (2 / 3 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2)
      = (2 / 3 : ℝ) * ((m : ℝ) ^ ((3 : ℝ) / 2) - ((0 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Nat.cast_zero, Real.zero_rpow (by norm_num), sub_zero]
    _ = ∑ j ∈ Finset.range m,
          (2 / 3 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) - (j : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ ((3 : ℝ) / 2)) m]
    _ ≤ ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm j

end DiscreteIntegralBounds

/-! ### 2. Andrews' theorem (`thm:volume-vertex`, `thm:volume-tower`, and `k`-faces) -/

section AndrewsTheorem

/-- Auxiliary dimensional constant for `d = 2`. -/
noncomputable def andrewsTwoConst : ℝ :=
  ((3 / 2 : ℝ) *
    ((2 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
    reverseIsoperimetricConst 2) ^ ((2 : ℝ) / 3)

/-- Inductive constant step for `d ≥ 3` (`Section 2.2`). -/
noncomputable def andrewsStepConst (d : ℕ) (C_prev : ℝ) : ℝ :=
  (C_prev *
    ((Nat.factorial d : ℝ) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
        (((d : ℝ) - 2) / (d : ℝ) ^ 2) *
    (reverseIsoperimetricConst d) ^ (((d : ℝ) - 2) / (d : ℝ)) *
    ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ ((2 : ℝ) / (d : ℝ))) ^
      ((d : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) - 2)))

/-- Explicit dimensional constant `c_d` in Andrews' vertex bound (`\label{thm:volume-vertex}`). -/
noncomputable def andrewsVertexConst : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 2 * andrewsTwoConst
  | d + 3 => andrewsStepConst (d + 3) (andrewsVertexConst (d + 2))

/-- Explicit dimensional constant `C_d` in Andrews' tower bound (`\label{thm:volume-tower}`). -/
noncomputable def andrewsTowerConst : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 4 * andrewsTwoConst
  | d + 3 => ((d + 3 : ℕ) : ℝ) * andrewsStepConst (d + 3) (andrewsTowerConst (d + 2))

private lemma volume_real_unitBall_pos (d : ℕ) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def]
  have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

private lemma reverseIsoperimetricConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < reverseIsoperimetricConst d := by
  rw [reverseIsoperimetricConst_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hvolB_pos := volume_real_unitBall_pos d
  positivity

private lemma andrewsTwoConst_pos : 0 < andrewsTwoConst := by
  dsimp only [andrewsTwoConst]
  have hvolB_pos := volume_real_unitBall_pos 2
  have hiso := reverseIsoperimetricConst_pos (by omega : 1 ≤ 2)
  positivity

private lemma andrewsStepConst_pos {d : ℕ} (hd : 3 ≤ d) {C_prev : ℝ} (hC : 0 < C_prev) :
    0 < andrewsStepConst d C_prev := by
  dsimp only [andrewsStepConst]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hvolB_pos := volume_real_unitBall_pos d
  have hiso := reverseIsoperimetricConst_pos (by omega : 1 ≤ d)
  positivity

/-- Positivity of `andrewsVertexConst d` for every `d : ℕ`. -/
theorem andrewsVertexConst_pos (d : ℕ) : 0 < andrewsVertexConst d := by
  match d with
  | 0 => simp [andrewsVertexConst]
  | 1 => simp [andrewsVertexConst]
  | 2 => simp only [andrewsVertexConst]; linarith [andrewsTwoConst_pos]
  | d + 3 =>
    simp only [andrewsVertexConst]
    exact andrewsStepConst_pos (by omega) (andrewsVertexConst_pos (d + 2))

/-- Positivity of `andrewsTowerConst d` for every `d : ℕ`. -/
theorem andrewsTowerConst_pos (d : ℕ) : 0 < andrewsTowerConst d := by
  match d with
  | 0 => simp [andrewsTowerConst]
  | 1 => simp [andrewsTowerConst]
  | 2 => simp only [andrewsTowerConst]; linarith [andrewsTwoConst_pos]
  | d + 3 =>
    simp only [andrewsTowerConst]
    exact mul_pos (by positivity) (andrewsStepConst_pos (by omega) (andrewsTowerConst_pos (d + 2)))

private lemma vertexCount_le_two_of_fin_one {P : Set (EuclideanSpace ℝ (Fin 1))}
    (hP : IsPolytope P) : vertexCount P ≤ 2 := by
  classical
  by_cases hemp : P = ∅
  · simp [vertexCount_def, hemp]
  have hne : P.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
  let Vfin : Finset (EuclideanSpace ℝ (Fin 1)) := hP.extremePoints_finite.toFinset
  have hVne : Vfin.Nonempty := by
    have hv_pos := vertexCount_pos_of_nonempty hP hne
    rw [vertexCount_def, ← Set.Finite.coe_toFinset hP.extremePoints_finite,
      Set.ncard_coe_finset] at hv_pos
    exact Finset.card_pos.mp hv_pos
  let coord : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hcoord_inj : Function.Injective coord := fun x y hxy ↦ by
    ext i; fin_cases i; exact hxy
  obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := Finset.exists_min_image Vfin coord hVne
  obtain ⟨xmax, hxmax_mem, hxmax_ge⟩ := Finset.exists_max_image Vfin coord hVne
  have hsub : Vfin ⊆ ({xmin, xmax} : Finset (EuclideanSpace ℝ (Fin 1))) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : v = xmin
    · exact Or.inl h1
    · by_cases h2 : v = xmax
      · exact Or.inr h2
      · exfalso
        have hlt1 : coord xmin < coord v :=
          lt_of_le_of_ne (hxmin_le v hv) fun heq ↦ h1 (hcoord_inj heq).symm
        have hlt2 : coord v < coord xmax :=
          lt_of_le_of_ne (hxmax_ge v hv) fun heq ↦ h2 (hcoord_inj heq)
        have hv_ext : v ∈ P.extremePoints ℝ := (Set.Finite.mem_toFinset _).mp hv
        have hxmin_P : xmin ∈ P := extremePoints_subset ((Set.Finite.mem_toFinset _).mp hxmin_mem)
        have hxmax_P : xmax ∈ P := extremePoints_subset ((Set.Finite.mem_toFinset _).mp hxmax_mem)
        have hden : 0 < coord xmax - coord xmin := by linarith
        let a : ℝ := (coord xmax - coord v) / (coord xmax - coord xmin)
        let b : ℝ := (coord v - coord xmin) / (coord xmax - coord xmin)
        have ha : 0 < a := div_pos (by linarith) hden
        have hb : 0 < b := div_pos (by linarith) hden
        have hab : a + b = 1 := by
          dsimp [a, b]
          rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
        have hcomb : a • xmin + b • xmax = v := by
          ext i; fin_cases i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b]
          change ((coord xmax - coord v) / (coord xmax - coord xmin)) * coord xmin +
            ((coord v - coord xmin) / (coord xmax - coord xmin)) * coord xmax = coord v
          field_simp [hden.ne']; ring
        exact h1 (hv_ext.2 hxmin_P hxmax_P ⟨a, b, ha, hb, hab, hcomb⟩).symm
  rw [vertexCount_def, ← Set.Finite.coe_toFinset hP.extremePoints_finite, Set.ncard_coe_finset]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma towerCount_le_two_of_fin_one {P : Set (EuclideanSpace ℝ (Fin 1))}
    (hP : IsPolytope P) : towerCount 1 P ≤ 2 := by
  by_cases hdim : affineDim P = 1
  · rw [towerCount_eq_sum_facets hP hdim]
    let vertFin : Finset (EuclideanSpace ℝ (Fin 1)) := hP.extremePoints_finite.toFinset
    let sing : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun v ↦ {v}
    have hsub : facetsFinset hP ⊆ vertFin.image sing := by
      intro F hF
      have hfac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF
      have hF0 : affineDim F = 0 := by
        have := IsFacet.affineDim_add_one hfac; omega
      obtain ⟨v, hv⟩ := hfac.2.1
      have hFeq : F = {v} := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr hv)
        have hvsub : x -ᵥ v ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx hv
        have hbot : vectorSpan ℝ F = ⊥ :=
          Submodule.finrank_eq_zero.mp (by rw [← affineDim_def, hF0])
        rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hvsub
        exact hvsub
      rw [hFeq, Finset.mem_image]
      refine ⟨v, (Set.Finite.mem_toFinset _).mpr ?_, rfl⟩
      have hfac_sing : IsFacet P {v} := hFeq ▸ hfac
      exact isExtreme_singleton.mp
        ((hP.isFace_iff_isExtreme (hfac_sing.1.convex hP.convex)).mp hfac_sing.1)
    have hsum : ∑ F ∈ facetsFinset hP, towerCount 0 F ≤
        ∑ F ∈ vertFin.image sing, towerCount 0 F :=
      Finset.sum_le_sum_of_subset hsub
    have hcard_le : (vertFin.image sing).card ≤ 2 := by
      refine (Finset.card_image_le).trans ?_
      have hv := vertexCount_le_two_of_fin_one hP
      rwa [vertexCount_def, ← Set.Finite.coe_toFinset hP.extremePoints_finite,
        Set.ncard_coe_finset] at hv
    calc ∑ F ∈ facetsFinset hP, towerCount 0 F
        ≤ ∑ F ∈ vertFin.image sing, towerCount 0 F := hsum
      _ = ∑ _F ∈ vertFin.image sing, 1 := by
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hF
          have h1 : ({v} : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := Set.singleton_nonempty v
          have h0 : affineDim ({v} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := affineDim_singleton v
          have hsing : {G : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) | IsTower 0 {v} G} =
              {fun _ ↦ {v}} := by
            ext G
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            refine ⟨fun hG ↦ funext fun j ↦ ?_, fun hG ↦ ?_⟩
            · fin_cases j
              exact hG.top_eq (convex_singleton v) h0
            · subst hG
              refine ⟨fun j ↦ ?_, fun j ↦ j.elim0⟩
              fin_cases j
              exact ⟨isFace_self _, h1, h0⟩
          rw [towerCount_def, hsing, Set.ncard_singleton]
      _ = (vertFin.image sing).card := by simp
      _ ≤ 2 := hcard_le
  · have hemp : {G : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) | IsTower 1 P G} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hG
      apply hdim
      have h1 := (hG.1 (Fin.last 1)).2.2
      simp only [Fin.val_last] at h1
      have hle : affineDim (G (Fin.last 1)) ≤ affineDim P :=
        Submodule.finrank_mono (vectorSpan_mono ℝ (hG.1 (Fin.last 1)).1.subset)
      have hP_le : affineDim P ≤ 1 := by
        rw [affineDim_def]
        exact (Submodule.finrank_le _).trans (by simp)
      omega
    rw [towerCount_def, hemp, Set.ncard_empty]
    exact Nat.zero_le 2

private lemma two_step_bound {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolytope P) (hdim : affineDim P = 2)
    (M_P : ℕ) (M_F : Set (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (α : ℝ) (hα : 0 < α)
    (hM_sum : ∀ (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (S : SortedFacetSetup 2 P hP A),
      (M_P : ℝ) ≤ α *
        ∑ i ∈ Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val), (M_F (S.F i) : ℝ))
    (hM_le : ∀ F ∈ facetsFinset hP.isPolytope, M_F F ≤ 2) :
    (M_P : ℝ) ≤ (α * 2 * andrewsTwoConst) *
      (volume.real P) ^ (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) := by
  classical
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, affineDim_def, vectorSpan_empty, finrank_bot] at hdim
    omega
  have hPint := nonempty_interior_of_affineDim_eq hP.isPolytope.convex hPne hdim
  obtain ⟨A, hdet, hiso⟩ :=
    exists_volumePreserving_surfaceArea_le (by omega : 1 ≤ 2) hP.isPolytope.convex
      hP.isPolytope.isCompact hPint
  obtain ⟨S⟩ := exists_sorted_facet_setup (by omega : 1 ≤ 2) hP hdim A hdet
  let tailIdx : Finset (Fin S.k) := Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val)
  let m' : ℕ := tailIdx.card
  have hm'_eq : m' = S.k - S.r := by
    have hbij : Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val) =
        (Finset.univ : Finset (Fin (S.k - S.r))).image
          (fun j : Fin (S.k - S.r) ↦ (⟨S.r + j.val, by omega⟩ : Fin S.k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi ↦ ⟨⟨i.val - S.r, by omega⟩, Fin.ext (by simp; omega)⟩, ?_⟩
      rintro ⟨j, rfl⟩; simp
    dsimp only [m', tailIdx]
    rw [hbij, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
      have := congrArg Fin.val h; exact Fin.ext (by simpa using this)), Finset.card_fin]
  have hMP_le : (M_P : ℝ) ≤ α * 2 * (m' : ℝ) := by
    calc (M_P : ℝ) ≤ α * ∑ i ∈ tailIdx, (M_F (S.F i) : ℝ) := hM_sum A S
      _ ≤ α * ∑ _i ∈ tailIdx, (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hα.le
          exact_mod_cast hM_le (S.F i) (S.hF_mem i)
      _ = α * 2 * (m' : ℝ) := by simp [m']; ring
  by_cases hm0 : m' = 0
  · rw [hm0, Nat.cast_zero, mul_zero] at hMP_le
    have := andrewsTwoConst_pos
    exact hMP_le.trans (by positivity)
  have hm_pos : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr hm0
  have hr_lt : S.r < S.k := by omega
  have hr_ge1 : 1 ≤ S.r := S.hr_ge_of_lt hr_lt
  let cBall : ℝ := (Nat.factorial 2 : ℝ) *
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hcBall_pos : 0 < cBall := by
    dsimp only [cBall]
    have hvolB_pos := volume_real_unitBall_pos 2
    positivity
  let idxOf : Fin m' → Fin S.k := fun j ↦
    ⟨S.r + j.val, by
      have hlt : j.val < m' := j.isLt
      have hlt' : j.val < S.k - S.r := hm'_eq ▸ hlt
      omega⟩
  have hterm_bound : ∀ j : Fin m',
      ((j.val + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / cBall ^ ((1 : ℝ) / 2) ≤
        (μHE[1] (A '' S.F (idxOf j))).toReal := by
    intro j
    let i : Fin S.k := idxOf j
    have hlow := norm_invAdjoint_ordered_ge_of_span_top (by omega : 1 ≤ 2) i.2 A hdet
      S.h S.hh_inj S.hh_lat S.hh_ne S.hh_mono (S.hr_span_top i (by simp [i, idxOf]))
    have hFt_ne : (S.F_tilde i).Nonempty := by
      have hv_pos : 0 < vertexCount (S.F_tilde i) := by
        rw [S.hFt_vert i]
        have hF_fac := (mem_facetsFinset_iff hP.isPolytope).mp (S.hF_mem i)
        exact vertexCount_pos_of_nonempty (hP.isPolytope.of_isFace hF_fac.1) hF_fac.2.1
      rw [vertexCount_def] at hv_pos
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hv_pos.ne'
      exact ⟨v, extremePoints_subset hv⟩
    have hvol_ft := volume_latticePolytope_ge_inv_factorial (S.hFt_lat i) hFt_ne (S.hFt_dim i)
    have hratio := S.hFt_vol i
    have hnorm_pos : 0 < ‖invAdjoint A (S.h i)‖ :=
      norm_pos_iff.mpr fun h0 ↦ S.hh_ne i ((invAdjoint A).injective (by simpa using h0))
    have hnorm_le_area : ‖invAdjoint A (S.h i)‖ ≤ (μHE[1] (A '' S.F i)).toReal := by
      have h1 : (1 : ℝ) ≤ (μHE[1] (A '' S.F i)).toReal / ‖invAdjoint A (S.h i)‖ := by
        rw [hratio]; simpa using hvol_ft
      rwa [one_le_div hnorm_pos] at h1
    have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ ((i.val + 2 - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by simp [i, idxOf]; omega : j.val + 1 ≤ i.val + 2 - 2)
    calc ((j.val + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / cBall ^ ((1 : ℝ) / 2)
        = (((j.val + 1 : ℕ) : ℝ) / cBall) ^ ((1 : ℝ) / 2) :=
            (Real.div_rpow (Nat.cast_nonneg _) hcBall_pos.le _).symm
      _ ≤ (((i.val + 2 - 2 : ℕ) : ℝ) / cBall) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right hj_le hcBall_pos.le) (by positivity)
      _ ≤ ‖invAdjoint A (S.h i)‖ := hlow
      _ ≤ (μHE[1] (A '' S.F i)).toReal := hnorm_le_area
  have hsum_areas : ∑ j : Fin m', (μHE[1] (A '' S.F (idxOf j))).toReal ≤
      (μHE[1] (frontier (A '' P))).toReal := by
    have hAP : IsPolytope (A '' P) := image_linearEquiv_isPolytope A hP.isPolytope
    have hAdim : affineDim (A '' P) = 2 :=
      (affineDim_image_affineEquiv A.toAffineEquiv P).trans hdim
    let emb : Fin m' → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ A '' S.F (idxOf j)
    have hemb_inj : Set.InjOn emb Set.univ := by
      intro j₁ _ j₂ _ heq
      have hFeq : S.F (idxOf j₁) = S.F (idxOf j₂) :=
        Set.image_injective.mpr A.injective heq
      have hidx := S.hF_bij.1 (Subtype.ext hFeq)
      have hval := congrArg Fin.val hidx
      simp only [idxOf] at hval
      exact Fin.ext (by omega)
    have hemb_mem : ∀ j ∈ (Finset.univ : Finset (Fin m')), emb j ∈ facetsFinset hAP := fun j _ ↦
      (mem_facetsFinset_iff hAP).mpr
        (image_linearEquiv_isFacet A ((mem_facetsFinset_iff hP.isPolytope).mp (S.hF_mem _)))
    calc ∑ j : Fin m', (μHE[1] (A '' S.F (idxOf j))).toReal
        ≤ ∑ G ∈ facetsFinset hAP, (μHE[1] G).toReal :=
            Finset.sum_le_sum_of_injOn emb (by simpa using hemb_inj)
              (Finset.image_subset_iff.mpr hemb_mem) (fun _ _ ↦ le_rfl)
              (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      _ ≤ (μHE[1] (frontier (A '' P))).toReal :=
            sum_facets_hausdorffMeasure_le_frontier hAP hAdim
  have hchain : ((2 / 3 : ℝ) / cBall ^ ((1 : ℝ) / 2)) * (m' : ℝ) ^ ((3 : ℝ) / 2) ≤
      reverseIsoperimetricConst 2 * (volume.real P) ^ ((1 : ℝ) / 2) := by
    calc ((2 / 3 : ℝ) / cBall ^ ((1 : ℝ) / 2)) * (m' : ℝ) ^ ((3 : ℝ) / 2)
        = ((2 / 3 : ℝ) * (m' : ℝ) ^ ((3 : ℝ) / 2)) / cBall ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) /
            cBall ^ ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_right (rpow_three_halves_le_sum_sqrt m') (by positivity)
      _ = ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / cBall ^ ((1 : ℝ) / 2) :=
            Finset.sum_div _ _ _
      _ = ∑ j : Fin m', ((j.val + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / cBall ^ ((1 : ℝ) / 2) :=
            (Fin.sum_univ_eq_sum_range _ m').symm
      _ ≤ ∑ j : Fin m', (μHE[1] (A '' S.F (idxOf j))).toReal :=
            Finset.sum_le_sum fun j _ ↦ hterm_bound j
      _ ≤ (μHE[1] (frontier (A '' P))).toReal := hsum_areas
      _ ≤ reverseIsoperimetricConst 2 * (volume.real (A '' P)) ^ (((2 : ℝ) - 1) / 2) := hiso
      _ = reverseIsoperimetricConst 2 * (volume.real P) ^ ((1 : ℝ) / 2) := by
            rw [volume_real_image_linearEquiv_of_abs_det_eq_one A hdet P]; norm_num
  have hmul_c : (m' : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((3 / 2 : ℝ) * cBall ^ ((1 : ℝ) / 2) * reverseIsoperimetricConst 2) *
        (volume.real P) ^ ((1 : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hchain
      (show (0 : ℝ) ≤ (3 / 2 : ℝ) * cBall ^ ((1 : ℝ) / 2) by positivity)
    have hcancel : ((3 / 2 : ℝ) * cBall ^ ((1 : ℝ) / 2)) *
        (((2 / 3 : ℝ) / cBall ^ ((1 : ℝ) / 2)) * (m' : ℝ) ^ ((3 : ℝ) / 2)) =
        (m' : ℝ) ^ ((3 : ℝ) / 2) := by
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hcBall_pos ((1 : ℝ) / 2))]
    linarith [hcancel]
  have hm'_rpow : (m' : ℝ) ≤
      andrewsTwoConst * (volume.real P) ^ (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) := by
    have hiso_pos := reverseIsoperimetricConst_pos (by omega : 1 ≤ 2)
    have hpow := Real.rpow_le_rpow (by positivity) hmul_c (show (0 : ℝ) ≤ (2 : ℝ) / 3 by norm_num)
    rw [← Real.rpow_mul (Nat.cast_nonneg m'),
      show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity)] at hpow
    convert hpow using 3
    · dsimp only [andrewsTwoConst, cBall]; norm_num
    · norm_num
  calc (M_P : ℝ) ≤ α * 2 * (m' : ℝ) := hMP_le
    _ ≤ α * 2 * (andrewsTwoConst * (volume.real P) ^ (((2 : ℝ) - 1) / ((2 : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hm'_rpow (by positivity)
    _ = (α * 2 * andrewsTwoConst) * (volume.real P) ^ (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) := by ring

private lemma ge_three_step_bound {d : ℕ} (hd : 3 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsLatticePolytope P) (hdim : affineDim P = d)
    (M_P : ℕ) (M_F : Set (EuclideanSpace ℝ (Fin d)) → ℕ)
    (α C_prev : ℝ) (hα : 0 < α) (hC_prev : 0 < C_prev)
    (hM_sum : ∀ (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (S : SortedFacetSetup d P hP A),
      (M_P : ℝ) ≤ α *
        ∑ i ∈ Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val), (M_F (S.F i) : ℝ))
    (hM_pos : ∀ F ∈ facetsFinset hP.isPolytope, 1 ≤ M_F F)
    (hM_ind : ∀ (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (S : SortedFacetSetup d P hP A) (i : Fin S.k),
      (M_F (S.F i) : ℝ) ≤ C_prev *
        (volume.real (S.F_tilde i)) ^ ((((d - 1 : ℕ) : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) + 1))) :
    (M_P : ℝ) ≤ (α * andrewsStepConst d C_prev) *
      (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
  classical
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, affineDim_def, vectorSpan_empty, finrank_bot] at hdim
    omega
  have hPint := nonempty_interior_of_affineDim_eq hP.isPolytope.convex hPne hdim
  obtain ⟨A, hdet, hiso⟩ :=
    exists_volumePreserving_surfaceArea_le (by omega : 1 ≤ d) hP.isPolytope.convex
      hP.isPolytope.isCompact hPint
  obtain ⟨S⟩ := exists_sorted_facet_setup (by omega : 1 ≤ d) hP hdim A hdet
  let tailIdx : Finset (Fin S.k) := Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val)
  let m' : ℕ := tailIdx.card
  let Shat : ℝ := ∑ i ∈ tailIdx, (M_F (S.F i) : ℝ)
  have hMP_le : (M_P : ℝ) ≤ α * Shat := hM_sum A S
  by_cases hm0 : m' = 0
  · have hemp : tailIdx = ∅ := Finset.card_eq_zero.mp hm0
    have hS0 : Shat = 0 := by simp [Shat, hemp]
    rw [hS0, mul_zero] at hMP_le
    have hstep_pos := andrewsStepConst_pos hd hC_prev
    exact hMP_le.trans (by positivity)
  have hm_pos : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr hm0
  have hm'_eq : m' = S.k - S.r := by
    have hbij : Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val) =
        (Finset.univ : Finset (Fin (S.k - S.r))).image
          (fun j : Fin (S.k - S.r) ↦ (⟨S.r + j.val, by omega⟩ : Fin S.k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi ↦ ⟨⟨i.val - S.r, by omega⟩, Fin.ext (by simp; omega)⟩, ?_⟩
      rintro ⟨j, rfl⟩; simp
    dsimp only [m', tailIdx]
    rw [hbij, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
      have := congrArg Fin.val h; exact Fin.ext (by simpa using this)), Finset.card_fin]
  have hr_lt : S.r < S.k := by omega
  have hr_ge : d - 1 ≤ S.r := S.hr_ge_of_lt hr_lt
  have hm'_le_Shat : (m' : ℝ) ≤ Shat := by
    calc (m' : ℝ) = ∑ _i ∈ tailIdx, (1 : ℝ) := by simp [m']
      _ ≤ ∑ i ∈ tailIdx, (M_F (S.F i) : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact_mod_cast hM_pos (S.F i) (S.hF_mem i)
  have hShat_pos : 0 < Shat := lt_of_lt_of_le (by positivity) hm'_le_Shat
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdm2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let p : ℝ := (d : ℝ) / ((d : ℝ) - 2)
  let q : ℝ := (d : ℝ) / 2
  have hp_pos : 0 < p := div_pos hd_pos hdm2_pos
  have hq_pos : 0 < q := div_pos hd_pos zero_lt_two
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [p]; rw [one_lt_div hdm2_pos]; linarith
    · dsimp only [p, q]; field_simp [hd_pos.ne', hdm2_pos.ne']; ring
  let cBall : ℝ := (Nat.factorial d : ℝ) *
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hcBall_pos : 0 < cBall := by
    dsimp only [cBall]
    have hvolB_pos := volume_real_unitBall_pos d
    positivity
  let a : Fin S.k → ℝ := fun i ↦
    (M_F (S.F i) : ℝ) * (((i.val + 2 - d : ℕ) : ℝ) / cBall) ^ (((d : ℝ) - 2) / (d : ℝ) ^ 2)
  let b : Fin S.k → ℝ := fun i ↦
    (((i.val + 2 - d : ℕ) : ℝ) / cBall) ^ (-(((d : ℝ) - 2) / (d : ℝ) ^ 2))
  have ha_nn : ∀ i ∈ tailIdx, 0 ≤ a i := fun i _ ↦ by positivity
  have hb_nn : ∀ i ∈ tailIdx, 0 ≤ b i := fun i _ ↦ by positivity
  have hab_prod : ∀ i ∈ tailIdx, a i * b i = (M_F (S.F i) : ℝ) := by
    intro i hi
    have hi_ge : S.r ≤ i.val := (Finset.mem_filter.mp hi).2
    have hbase_pos : 0 < ((i.val + 2 - d : ℕ) : ℝ) / cBall := by
      have h1 : 1 ≤ i.val + 2 - d := by omega
      positivity
    dsimp only [a, b]
    rw [mul_assoc, ← Real.rpow_add hbase_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have ha_pow : ∀ i ∈ tailIdx,
      a i ^ p ≤ C_prev ^ p * (μHE[d - 1] (A '' S.F i)).toReal := by
    intro i hi
    have hi_ge : S.r ≤ i.val := (Finset.mem_filter.mp hi).2
    have hbase_pos : 0 < ((i.val + 2 - d : ℕ) : ℝ) / cBall := by
      have h1 : 1 ≤ i.val + 2 - d := by omega
      positivity
    have hind_i := hM_ind A S i
    have hexp_ind : (((d - 1 : ℕ) : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) + 1) =
        ((d : ℝ) - 2) / (d : ℝ) := by
      obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [hk]
      push_cast
      ring
    rw [hexp_ind, ← S.hFt_vol i] at hind_i
    have hnorm_pos : 0 < ‖invAdjoint A (S.h i)‖ :=
      norm_pos_iff.mpr fun h0 ↦ S.hh_ne i ((invAdjoint A).injective (by simpa using h0))
    have hpow_ind : (M_F (S.F i) : ℝ) ^ p ≤
        C_prev ^ p * ((μHE[d - 1] (A '' S.F i)).toReal / ‖invAdjoint A (S.h i)‖) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hind_i hp_pos.le
      rw [Real.mul_rpow hC_prev.le (by positivity),
        ← Real.rpow_mul (by positivity),
        show (((d : ℝ) - 2) / (d : ℝ)) * p = 1 by
          dsimp only [p]; field_simp [hd_pos.ne', hdm2_pos.ne'],
        Real.rpow_one] at h1
      exact h1
    have hnorm_low := norm_invAdjoint_ordered_ge_of_span_top (by omega : 1 ≤ d) i.2 A hdet
      S.h S.hh_inj S.hh_lat S.hh_ne S.hh_mono (S.hr_span_top i hi_ge)
    have ha_eq : a i ^ p = (M_F (S.F i) : ℝ) ^ p *
        (((i.val + 2 - d : ℕ) : ℝ) / cBall) ^ ((1 : ℝ) / d) := by
      dsimp only [a]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul hbase_pos.le]
      congr 2
      dsimp only [p]
      field_simp [hd_pos.ne', hdm2_pos.ne']
    rw [ha_eq]
    calc (M_F (S.F i) : ℝ) ^ p * (((i.val + 2 - d : ℕ) : ℝ) / cBall) ^ ((1 : ℝ) / d)
        ≤ (C_prev ^ p * ((μHE[d - 1] (A '' S.F i)).toReal / ‖invAdjoint A (S.h i)‖)) *
            ‖invAdjoint A (S.h i)‖ :=
          mul_le_mul hpow_ind hnorm_low (by positivity) (by positivity)
      _ = C_prev ^ p * (μHE[d - 1] (A '' S.F i)).toReal := by
          field_simp [hnorm_pos.ne']
  have hsum_facets : ∑ i ∈ tailIdx, (μHE[d - 1] (A '' S.F i)).toReal ≤
      (μHE[d - 1] (frontier (A '' P))).toReal := by
    have hAP : IsPolytope (A '' P) := image_linearEquiv_isPolytope A hP.isPolytope
    have hAdim : affineDim (A '' P) = d :=
      (affineDim_image_affineEquiv A.toAffineEquiv P).trans hdim
    obtain ⟨m, hm_eq⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    subst hm_eq
    simp only [Nat.add_sub_cancel]
    let emb : Fin S.k → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun i ↦ A '' S.F i
    have hemb_inj : Set.InjOn emb tailIdx := fun i₁ _ i₂ _ heq ↦
      S.hF_bij.1 (Subtype.ext (Set.image_injective.mpr A.injective heq))
    have hemb_mem : ∀ i ∈ tailIdx, emb i ∈ facetsFinset hAP := fun i _ ↦
      (mem_facetsFinset_iff hAP).mpr
        (image_linearEquiv_isFacet A ((mem_facetsFinset_iff hP.isPolytope).mp (S.hF_mem i)))
    calc ∑ i ∈ tailIdx, (μHE[m] (A '' S.F i)).toReal
        ≤ ∑ G ∈ facetsFinset hAP, (μHE[m] G).toReal :=
            Finset.sum_le_sum_of_injOn emb hemb_inj
              (Finset.image_subset_iff.mpr hemb_mem) (fun _ _ ↦ le_rfl)
              (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      _ ≤ (μHE[m] (frontier (A '' P))).toReal :=
            sum_facets_hausdorffMeasure_le_frontier hAP hAdim
  let αTail : ℝ := ((d : ℝ) - 2) / (2 * (d : ℝ))
  have hαTail_pos : 0 < αTail := by dsimp only [αTail]; positivity
  have hαTail_lt : αTail < 1 := by
    dsimp only [αTail]; rw [div_lt_one (by positivity)]; linarith
  have hb_sum : ∑ i ∈ tailIdx, b i ^ q ≤
      cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
        ((2 * (d : ℝ)) / ((d : ℝ) + 2)) * Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) := by
    let idxOf : Fin m' → Fin S.k := fun j ↦
      ⟨S.r + j.val, by
        have hlt : j.val < m' := j.isLt
        have hlt' : j.val < S.k - S.r := hm'_eq ▸ hlt
        omega⟩
    have hbij : tailIdx = (Finset.univ : Finset (Fin m')).image idxOf := by
      ext i
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi ↦ ⟨⟨i.val - S.r, by rw [hm'_eq]; omega⟩, Fin.ext (by simp [idxOf]; omega)⟩, ?_⟩
      rintro ⟨j, rfl⟩; simp [idxOf]
    have hsum_re : ∑ i ∈ tailIdx, b i ^ q = ∑ j : Fin m', b (idxOf j) ^ q := by
      rw [hbij, Finset.sum_image]
      intro j₁ _ j₂ _ heq
      have := congrArg Fin.val heq
      simp only [idxOf] at this
      exact Fin.ext (by omega)
    have hterm_b : ∀ j : Fin m',
        b (idxOf j) ^ q ≤
          cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) * ((j.val + 1 : ℕ) : ℝ) ^ (-αTail) := by
      intro j
      let i : Fin S.k := idxOf j
      have hbase_pos : 0 < ((i.val + 2 - d : ℕ) : ℝ) / cBall := by
        have h1 : 1 ≤ i.val + 2 - d := by simp [i, idxOf]; omega
        positivity
      have hbq : b i ^ q = (((i.val + 2 - d : ℕ) : ℝ) / cBall) ^ (-αTail) := by
        dsimp only [b, q, αTail]
        rw [← Real.rpow_mul hbase_pos.le]
        congr 1
        field_simp [hd_pos.ne']
      rw [hbq, Real.div_rpow (by positivity) hcBall_pos.le,
        Real.rpow_neg (by positivity), Real.rpow_neg hcBall_pos.le,
        div_inv_eq_mul, mul_comm, ← Real.rpow_neg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      exact_mod_cast (by simp [i, idxOf]; omega : j.val + 1 ≤ i.val + 2 - d)
    have hint := sum_rpow_neg_le hαTail_pos hαTail_lt m'
    have h1mα : 1 - αTail = ((d : ℝ) + 2) / (2 * (d : ℝ)) := by
      dsimp only [αTail]; field_simp [hd_pos.ne']; ring
    rw [h1mα, one_div_div] at hint
    have hm_pow_le : (m' : ℝ) ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) ≤
        Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m') hm'_le_Shat (by positivity)
    calc ∑ i ∈ tailIdx, b i ^ q
        = ∑ j : Fin m', b (idxOf j) ^ q := hsum_re
      _ ≤ ∑ j : Fin m',
            cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) * ((j.val + 1 : ℕ) : ℝ) ^ (-αTail) :=
          Finset.sum_le_sum fun j _ ↦ hterm_b j
      _ = cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
            ∑ j : Fin m', ((j.val + 1 : ℕ) : ℝ) ^ (-αTail) :=
          (Finset.mul_sum _ _ _).symm
      _ = cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
            ∑ j ∈ Finset.range m', ((j + 1 : ℕ) : ℝ) ^ (-αTail) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-αTail)) m']
      _ ≤ cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
            (((2 * (d : ℝ)) / ((d : ℝ) + 2)) * (m' : ℝ) ^ (((d : ℝ) + 2) / (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
            (((2 * (d : ℝ)) / ((d : ℝ) + 2)) * Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm_pow_le (by positivity)) (by positivity)
      _ = cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
            ((2 * (d : ℝ)) / ((d : ℝ) + 2)) * Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) := by ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg tailIdx hpq ha_nn hb_nn
  have hShat_eq : ∑ i ∈ tailIdx, a i * b i = Shat := Finset.sum_congr rfl hab_prod
  rw [hShat_eq] at hholder
  have hfac1 : (∑ i ∈ tailIdx, a i ^ p) ^ (1 / p) ≤
      C_prev * (μHE[d - 1] (frontier (A '' P))).toReal ^ (((d : ℝ) - 2) / (d : ℝ)) := by
    have hsum_a : ∑ i ∈ tailIdx, a i ^ p ≤
        C_prev ^ p * (μHE[d - 1] (frontier (A '' P))).toReal := by
      calc ∑ i ∈ tailIdx, a i ^ p
          ≤ ∑ i ∈ tailIdx, C_prev ^ p * (μHE[d - 1] (A '' S.F i)).toReal :=
            Finset.sum_le_sum ha_pow
        _ = C_prev ^ p * ∑ i ∈ tailIdx, (μHE[d - 1] (A '' S.F i)).toReal :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_prev ^ p * (μHE[d - 1] (frontier (A '' P))).toReal :=
            mul_le_mul_of_nonneg_left hsum_facets (by positivity)
    have h1p : 1 / p = ((d : ℝ) - 2) / (d : ℝ) := by
      dsimp only [p]; rw [one_div_div]
    calc (∑ i ∈ tailIdx, a i ^ p) ^ (1 / p)
        ≤ (C_prev ^ p * (μHE[d - 1] (frontier (A '' P))).toReal) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha_nn i hi) _)
            hsum_a (by positivity)
      _ = (C_prev ^ p) ^ (1 / p) * (μHE[d - 1] (frontier (A '' P))).toReal ^ (1 / p) :=
          Real.mul_rpow (by positivity) ENNReal.toReal_nonneg
      _ = C_prev * (μHE[d - 1] (frontier (A '' P))).toReal ^ (((d : ℝ) - 2) / (d : ℝ)) := by
          rw [← Real.rpow_mul hC_prev.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one, h1p]
  have hfac2 : (∑ i ∈ tailIdx, b i ^ q) ^ (1 / q) ≤
      cBall ^ (((d : ℝ) - 2) / (d : ℝ) ^ 2) *
        ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ ((2 : ℝ) / (d : ℝ)) *
        Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2) := by
    have h1q : 1 / q = (2 : ℝ) / (d : ℝ) := by
      dsimp only [q]; rw [one_div_div]
    calc (∑ i ∈ tailIdx, b i ^ q) ^ (1 / q)
        ≤ (cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) *
            ((2 * (d : ℝ)) / ((d : ℝ) + 2)) * Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ)))) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hb_nn i hi) _)
            hb_sum (by positivity)
      _ = (cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ))) * ((2 * (d : ℝ)) / ((d : ℝ) + 2))) ^ (1 / q) *
            (Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ)))) ^ (1 / q) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (cBall ^ (((d : ℝ) - 2) / (2 * (d : ℝ)))) ^ (1 / q) *
            ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ (1 / q) *
            (Shat ^ (((d : ℝ) + 2) / (2 * (d : ℝ)))) ^ (1 / q) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = cBall ^ (((d : ℝ) - 2) / (d : ℝ) ^ 2) *
            ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ ((2 : ℝ) / (d : ℝ)) *
            Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2) := by
          have hexp1 : (((d : ℝ) - 2) / (2 * (d : ℝ))) * ((2 : ℝ) / (d : ℝ)) =
              ((d : ℝ) - 2) / (d : ℝ) ^ 2 := by
            field_simp [hd_pos.ne']
          have hexp2 : (((d : ℝ) + 2) / (2 * (d : ℝ))) * ((2 : ℝ) / (d : ℝ)) =
              ((d : ℝ) + 2) / (d : ℝ) ^ 2 := by
            field_simp [hd_pos.ne']
          rw [← Real.rpow_mul hcBall_pos.le, ← Real.rpow_mul hShat_pos.le, h1q, hexp1, hexp2]
  have hiso_pow : (μHE[d - 1] (frontier (A '' P))).toReal ^ (((d : ℝ) - 2) / (d : ℝ)) ≤
      (reverseIsoperimetricConst d) ^ (((d : ℝ) - 2) / (d : ℝ)) *
        (volume.real P) ^ ((((d : ℝ) - 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2) := by
    have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hiso
      (by positivity : 0 ≤ ((d : ℝ) - 2) / (d : ℝ))
    rw [volume_real_image_linearEquiv_of_abs_det_eq_one A hdet P] at h1
    rw [Real.mul_rpow (reverseIsoperimetricConst_pos (by omega : 1 ≤ d)).le (by positivity),
      ← Real.rpow_mul (by positivity)] at h1
    convert h1 using 3
    ring
  let K : ℝ := C_prev * cBall ^ (((d : ℝ) - 2) / (d : ℝ) ^ 2) *
    (reverseIsoperimetricConst d) ^ (((d : ℝ) - 2) / (d : ℝ)) *
    ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ ((2 : ℝ) / (d : ℝ))
  have hK_pos : 0 < K := by
    dsimp only [K]
    have := reverseIsoperimetricConst_pos (by omega : 1 ≤ d)
    positivity
  have hShat_comb : Shat ≤ K * (volume.real P) ^ ((((d : ℝ) - 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2) *
      Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2) := by
    calc Shat ≤ (∑ i ∈ tailIdx, a i ^ p) ^ (1 / p) * (∑ i ∈ tailIdx, b i ^ q) ^ (1 / q) := hholder
      _ ≤ (C_prev * (μHE[d - 1] (frontier (A '' P))).toReal ^ (((d : ℝ) - 2) / (d : ℝ))) *
            (cBall ^ (((d : ℝ) - 2) / (d : ℝ) ^ 2) *
              ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ ((2 : ℝ) / (d : ℝ)) *
              Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2)) :=
          mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      _ ≤ (C_prev * ((reverseIsoperimetricConst d) ^ (((d : ℝ) - 2) / (d : ℝ)) *
              (volume.real P) ^ ((((d : ℝ) - 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2))) *
            (cBall ^ (((d : ℝ) - 2) / (d : ℝ) ^ 2) *
              ((2 * (d : ℝ)) / ((d : ℝ) + 2)) ^ ((2 : ℝ) / (d : ℝ)) *
              Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hiso_pow hC_prev.le) (by positivity)
      _ = K * (volume.real P) ^ ((((d : ℝ) - 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2) *
            Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2) := by
          dsimp only [K]; ring
  let expRem : ℝ := (((d : ℝ) + 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2
  have hexpRem_pos : 0 < expRem := by dsimp only [expRem]; positivity
  have hShat_split : Shat = Shat ^ expRem * Shat ^ (((d : ℝ) + 2) / (d : ℝ) ^ 2) := by
    rw [← Real.rpow_add hShat_pos]
    have heq1 : expRem + ((d : ℝ) + 2) / (d : ℝ) ^ 2 = 1 := by
      dsimp only [expRem]; field_simp [hd_pos.ne']; ring
    rw [heq1, Real.rpow_one]
  conv_lhs at hShat_comb => rw [hShat_split]
  have hShat_rem : Shat ^ expRem ≤
      K * (volume.real P) ^ ((((d : ℝ) - 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2) :=
    le_of_mul_le_mul_right hShat_comb (Real.rpow_pos_of_pos hShat_pos _)
  let expFin : ℝ := (d : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) - 2))
  have hexpFin_pos : 0 < expFin := by dsimp only [expFin]; positivity
  have hShat_final : Shat ≤ andrewsStepConst d C_prev *
      (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
    have hpow := Real.rpow_le_rpow (by positivity) hShat_rem hexpFin_pos.le
    rw [← Real.rpow_mul hShat_pos.le,
      show expRem * expFin = 1 by
        dsimp only [expRem, expFin]; field_simp [hd_pos.ne', hdm2_pos.ne'],
      Real.rpow_one, Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_mul measureReal_nonneg] at hpow
    have hstep_eq : K ^ expFin = andrewsStepConst d C_prev := rfl
    have hvol_exp : ((((d : ℝ) - 1) * ((d : ℝ) - 2)) / (d : ℝ) ^ 2) * expFin =
        ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
      dsimp only [expFin]; field_simp [hd_pos.ne', hdm2_pos.ne']
    rw [hstep_eq, hvol_exp] at hpow
    exact hpow
  calc (M_P : ℝ) ≤ α * Shat := hMP_le
    _ ≤ α * (andrewsStepConst d C_prev * (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hShat_final hα.le
    _ = (α * andrewsStepConst d C_prev) * (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
        ring

/-- Andrews' vertex theorem (`\label{thm:volume-vertex}`): for every `d : ℕ` and every
`d`-dimensional lattice polytope `P ⊆ EuclideanSpace ℝ (Fin d)`,
`vertexCount P ≤ andrewsVertexConst d * Vol(P)^((d - 1)/(d + 1))`. -/
theorem andrews_vertex_bound : ∀ (d : ℕ) {P : Set (EuclideanSpace ℝ (Fin d))}
    (_hP : IsLatticePolytope P) (_hdim : affineDim P = d),
    (vertexCount P : ℝ) ≤ andrewsVertexConst d *
      (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1))
  | 0, P, _hP, _hdim => by
    classical
    by_cases hemp : P = ∅
    · simp [vertexCount_def, hemp]
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hP_univ : P = Set.univ := Set.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim x x₀ ▸ hx₀⟩
    have hv_le : vertexCount P ≤ 1 := by
      rw [vertexCount_def, hP_univ]
      have hcard : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))).ncard ≤ 1 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp
      exact (Set.ncard_le_ncard extremePoints_subset Set.finite_univ).trans hcard
    have hvol_one : volume.real P = 1 := by
      rw [hP_univ, measureReal_def]
      have hpre : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) =
          (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm ⁻¹' Set.univ := by ext x; simp
      have hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
      rw [hpre, hvp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      simp [MeasureTheory.volume_pi]
    simp only [andrewsVertexConst, hvol_one, Real.one_rpow, mul_one]
    exact_mod_cast hv_le
  | 1, P, hP, _hdim => by
    have hv := vertexCount_le_two_of_fin_one hP.isPolytope
    simp only [andrewsVertexConst, Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    exact_mod_cast hv
  | 2, P, hP, hdim => by
    have hres := two_step_bound hP hdim (vertexCount P) vertexCount 1 zero_lt_one
      (fun A S ↦ by
        rw [one_mul]
        exact_mod_cast restricted_vertex_sum_after_linearEquiv (by omega : 1 ≤ 2) hP hdim A S)
      (fun F hF ↦ by
        obtain ⟨S0⟩ := exists_sorted_facet_setup (by omega : 1 ≤ 2) hP hdim
          (LinearEquiv.refl ℝ _) (by simp)
        obtain ⟨i, hi⟩ := S0.hF_bij.2 ⟨F, hF⟩
        have hFi : S0.F i = F := congrArg Subtype.val hi
        rw [← hFi, ← S0.hFt_vert i]
        exact vertexCount_le_two_of_fin_one (S0.hFt_lat i).isPolytope)
    have hconst : (1 : ℝ) * 2 * andrewsTwoConst = andrewsVertexConst 2 := by
      simp only [andrewsVertexConst]; ring
    rwa [hconst] at hres
  | d + 3, P, hP, hdim => by
    have hres := ge_three_step_bound (by omega : 3 ≤ d + 3) hP hdim (vertexCount P) vertexCount
      1 (andrewsVertexConst (d + 2)) zero_lt_one (andrewsVertexConst_pos (d + 2))
      (fun A S ↦ by
        rw [one_mul]
        exact_mod_cast restricted_vertex_sum_after_linearEquiv (by omega : 1 ≤ d + 3) hP hdim A S)
      (fun F hF ↦ by
        have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP.isPolytope).mp hF
        exact vertexCount_pos_of_nonempty (hP.isPolytope.of_isFace hF_fac.1) hF_fac.2.1)
      (fun A S i ↦ by
        rw [← S.hFt_vert i]
        exact andrews_vertex_bound (d + 2) (S.hFt_lat i) (S.hFt_dim i))
    have hconst : (1 : ℝ) * andrewsStepConst (d + 3) (andrewsVertexConst (d + 2)) =
        andrewsVertexConst (d + 3) := by
      simp only [andrewsVertexConst]; ring
    rwa [hconst] at hres

/-- Andrews' tower theorem (`\label{thm:volume-tower}`): for every `d : ℕ` and every
`d`-dimensional lattice polytope `P ⊆ EuclideanSpace ℝ (Fin d)`,
`towerCount d P ≤ andrewsTowerConst d * Vol(P)^((d - 1)/(d + 1))`. -/
theorem andrews_tower_bound : ∀ (d : ℕ) {P : Set (EuclideanSpace ℝ (Fin d))}
    (_hP : IsLatticePolytope P) (_hdim : affineDim P = d),
    (towerCount d P : ℝ) ≤ andrewsTowerConst d *
      (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1))
  | 0, P, _hP, _hdim => by
    classical
    by_cases hemp : P = ∅
    · have hempT : {G : Fin 1 → Set (EuclideanSpace ℝ (Fin 0)) | IsTower 0 P G} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hG
        obtain ⟨x, hx⟩ := (hG.1 0).2.1
        have hxP : x ∈ P := (hG.1 0).1.subset hx
        rw [hemp] at hxP
        exact hxP
      have hpos := andrewsTowerConst_pos 0
      rw [towerCount_def, hempT, Set.ncard_empty, Nat.cast_zero]
      positivity
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hP_univ : P = Set.univ := Set.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim x x₀ ▸ hx₀⟩
    have ht_le : towerCount 0 P ≤ 1 := by
      rw [towerCount_def]
      have hsub : {G : Fin 1 → Set (EuclideanSpace ℝ (Fin 0)) | IsTower 0 P G} ⊆ {fun _ ↦ P} := by
        intro G hG
        simp only [Set.mem_singleton_iff]
        ext j; fin_cases j
        obtain ⟨x, hx⟩ := (hG.1 0).2.1
        rw [hP_univ]
        exact ⟨fun _ ↦ trivial, fun _ ↦ by convert hx; ext i; exact i.elim0⟩
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    have hvol_one : volume.real P = 1 := by
      rw [hP_univ, measureReal_def]
      have hpre : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) =
          (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm ⁻¹' Set.univ := by ext x; simp
      have hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
      rw [hpre, hvp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      simp [MeasureTheory.volume_pi]
    simp only [andrewsTowerConst, hvol_one, Real.one_rpow, mul_one]
    exact_mod_cast ht_le
  | 1, P, hP, _hdim => by
    have ht := towerCount_le_two_of_fin_one hP.isPolytope
    simp only [andrewsTowerConst, Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    exact_mod_cast ht
  | 2, P, hP, hdim => by
    have hres := two_step_bound hP hdim (towerCount 2 P) (towerCount 1) 2 zero_lt_two
      (fun A S ↦ by
        exact_mod_cast restricted_tower_sum_after_linearEquiv (by omega : 1 ≤ 2) hP hdim A S)
      (fun F hF ↦ by
        obtain ⟨S0⟩ := exists_sorted_facet_setup (by omega : 1 ≤ 2) hP hdim
          (LinearEquiv.refl ℝ _) (by simp)
        obtain ⟨i, hi⟩ := S0.hF_bij.2 ⟨F, hF⟩
        have hFi : S0.F i = F := congrArg Subtype.val hi
        rw [← hFi, ← S0.hFt_tower i]
        exact towerCount_le_two_of_fin_one (S0.hFt_lat i).isPolytope)
    have hconst : (2 : ℝ) * 2 * andrewsTwoConst = andrewsTowerConst 2 := by
      simp only [andrewsTowerConst]; ring
    rwa [hconst] at hres
  | d + 3, P, hP, hdim => by
    have hres := ge_three_step_bound (by omega : 3 ≤ d + 3) hP hdim (towerCount (d + 3) P)
      (towerCount (d + 2)) ((d + 3 : ℕ) : ℝ) (andrewsTowerConst (d + 2))
      (by positivity) (andrewsTowerConst_pos (d + 2))
      (fun A S ↦ by
        exact_mod_cast restricted_tower_sum_after_linearEquiv (by omega : 1 ≤ d + 3) hP hdim A S)
      (fun F hF ↦ by
        have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP.isPolytope).mp hF
        have hF_dim : affineDim F = d + 2 := by
          have := IsFacet.affineDim_add_one hF_fac; omega
        have hk0 := kFaceCount_le_towerCount (hP.isPolytope.of_isFace hF_fac.1) hF_dim
          (Nat.zero_le (d + 2))
        have hv_pos := vertexCount_pos_of_nonempty (hP.isPolytope.of_isFace hF_fac.1) hF_fac.2.1
        have h0_eq : kFaceCount F 0 = vertexCount F := by
          rw [kFaceCount_def,
            faceCount_zero_eq_card_extremePoints (hP.isPolytope.of_isFace hF_fac.1),
            vertexCount_def, Nat.card_coe_set_eq]
        omega)
      (fun A S i ↦ by
        have ht_eq : towerCount (d + 2) (S.F i) = towerCount (d + 2) (S.F_tilde i) := by
          simpa using (S.hFt_tower i).symm
        rw [ht_eq]
        exact andrews_tower_bound (d + 2) (S.hFt_lat i) (S.hFt_dim i))
    have hconst : ((d + 3 : ℕ) : ℝ) * andrewsStepConst (d + 3) (andrewsTowerConst (d + 2)) =
        andrewsTowerConst (d + 3) := by
      simp only [andrewsTowerConst]
    rwa [hconst] at hres

/-- Andrews' `k`-face bound (Section 3, Theorem line 205): for every `k ≤ d` and every
`d`-dimensional lattice polytope `P ⊆ EuclideanSpace ℝ (Fin d)`,
`kFaceCount P k ≤ andrewsTowerConst d * Vol(P)^((d - 1)/(d + 1))`. -/
theorem andrews_kFace_bound {d k : ℕ} (hk : k ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsLatticePolytope P) (hdim : affineDim P = d) :
    (kFaceCount P k : ℝ) ≤ andrewsTowerConst d *
      (volume.real P) ^ (((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
  have hk_le : (kFaceCount P k : ℝ) ≤ (towerCount d P : ℝ) := by
    exact_mod_cast kFaceCount_le_towerCount hP.isPolytope hdim hk
  exact hk_le.trans (andrews_tower_bound d hP hdim)

end AndrewsTheorem

end Papers.arxiv_2606_30856
