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
public import Papers.arxiv_2609_11370.RadialAndGeneral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Point of Maximum Average Chord (Abraham–Kovač Characterization)

This module formalizes Section 6 of Stanley Rabinowitz, *Average Chord Lengths in a
Triangle* (`arXiv:2609.11370v1`), under standard Lean axioms.

## Main declarations

* `isMaxOn_avgChordLen_iff_isMaxOn_potentialIntegral`: equivalence between maximizing the
  average chord length $M_T(P)$ and maximizing the electrostatic potential
  $\int_T \|X - P\|^{-1}\,dA(X)$ on the interior of $T$.
* `isMaxOn_avgChordLen_iff`: Abraham–Kovač characterization of the interior maximizer via
  equal edge-weighted logarithmic potentials.
* `exists_isMaxOn_avgChordLen_interior`: existence of an interior point maximizing $M_T(P)$.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Section 6.
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped ENNReal EuclideanGeometry Pointwise Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_11370
private lemma isCompact_vadd_closedInterior (T : PlaneTriangle) (P : Plane) :
    IsCompact ((-P) +ᵥ T.closedInterior) := T.isCompact_closedInterior.vadd (-P)

private lemma integrableOn_norm_rpow_compact {K : Set Plane} (hK : IsCompact K) {q : ℝ}
    (hq : 0 < q) : IntegrableOn (fun y : Plane ↦ ‖y‖ ^ (q - 2)) K volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  set R' : ℝ := max R 1; have hR' : 0 < R' + 1 := by positivity
  have hsub : K ⊆ ball (0 : Plane) (R' + 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp (hR hy), le_max_left R 1]
  have hball : IntegrableOn (fun y : Plane ↦ ‖y‖ ^ (q - 2)) (ball (0 : Plane) (R' + 1)) volume := by
    have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
      (f := fun r : ℝ ↦ r ^ (q - 2)) (c := (0 : Plane)) (r := R' + 1)
    simp only [sub_zero, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hiff
    rw [hiff]
    have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (q - 1)) (Ioo (0 : ℝ) (R' + 1)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR'.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R' + 1)
          (r := q - 1) (by linarith))
    refine hint1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    calc r ^ (q - 1) = r ^ ((1 : ℝ) + (q - 2)) := by ring_nf
      _ = r * r ^ (q - 2) := by rw [Real.rpow_add hr.1 1 (q - 2), Real.rpow_one]
  exact hball.mono_set hsub

private lemma setIntegral_vadd_eq (S : Set Plane) (hS : MeasurableSet S) (P : Plane)
    (f : Plane → ℝ) :
    (∫ z in (-P) +ᵥ S, f z) = ∫ X in S, f (X - P) := by
  have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure Plane) (-P)
  have hpre : (fun X : Plane ↦ (-P) + X) ⁻¹' ((-P) +ᵥ S) = S := by
    ext X; simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨Y, hY, hYX⟩ ↦ by rwa [add_left_cancel hYX.symm], fun hX ↦ ⟨X, hX, rfl⟩⟩
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.addLeft (-P)).measurableEmbedding f ((-P) +ᵥ S),
    hpre]
  exact setIntegral_congr_fun hS fun X _ ↦ by congr 1; abel_nf

private lemma affineCombination_fin3_eq (p : Fin 3 → Plane) (w : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ p w = w 0 • p 0 + w 1 • p 1 + w 2 • p 2 := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]

private lemma volume_closedInterior_sdiff_interior_eq_zero (T : PlaneTriangle) :
    volume (T.closedInterior \ T.interior) = 0 := by
  rw [T.closedInterior_sdiff_interior, measure_iUnion_null_iff]; intro i
  refine measure_mono_null (T.faceOpposite i).closedInterior_subset_affineSpan ?_
  have hlt : Module.finrank ℝ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction <
      Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin, direction_affineSpan]
    exact lt_of_le_of_lt
      (finrank_vectorSpan_range_le ℝ (T.faceOpposite i).points (n := 1) (by simp)) (by simp)
  refine Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_
  rw [htop, AffineSubspace.direction_top, finrank_top] at hlt; exact lt_irrefl _ hlt

private lemma isOpen_interior_triangle (T : PlaneTriangle) : IsOpen T.interior :=
  interior_closedInterior_eq_interior T ▸ isOpen_interior

private def det2 (u w : Plane) : ℝ := u 0 * w 1 - u 1 * w 0

private lemma cramer_weights_unique {a b c : ℝ} {Xp Ap Bp Cp : Plane}
    (hdet : det2 (Bp - Ap) (Cp - Ap) ≠ 0)
    (hsum : a + b + c = 1) (hcomb : a • Ap + b • Bp + c • Cp = Xp) :
    det2 (Bp - Xp) (Cp - Xp) / det2 (Bp - Ap) (Cp - Ap) = a ∧
      det2 (Cp - Xp) (Ap - Xp) / det2 (Bp - Ap) (Cp - Ap) = b ∧
      det2 (Ap - Xp) (Bp - Xp) / det2 (Bp - Ap) (Cp - Ap) = c := by
  refine ⟨div_eq_of_eq_mul hdet ?_, div_eq_of_eq_mul hdet ?_, div_eq_of_eq_mul hdet ?_⟩ <;>
    simp only [det2, ← hcomb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [show a = 1 - b - c by linarith]; ring
  · rw [show b = 1 - a - c by linarith]; ring
  · rw [show c = 1 - a - b by linarith]; ring

private lemma not_collinear_iff_det2_ne_zero (A B C : Plane) :
    ¬Collinear ℝ ({A, B, C} : Set Plane) ↔ det2 (B - A) (C - A) ≠ 0 := by
  constructor
  · intro hcol hdet; apply hcol
    have hAB : B - A ≠ 0 :=
      fun h0 ↦ hcol (by have : B = A := sub_eq_zero.mp h0; simp [this, collinear_pair])
    rw [show ({A, B, C} : Set Plane) = insert C {A, B} by ext x; simp; tauto]
    refine collinear_insert_of_mem_affineSpan_pair ?_
    have hd : (B - A) 0 * (C - A) 1 = (B - A) 1 * (C - A) 0 := sub_eq_zero.mp hdet
    have hline {r : ℝ} (hr0 : r * (B - A) 0 = (C - A) 0) (hr1 : r * (B - A) 1 = (C - A) 1) :
        C ∈ affineSpan ℝ ({A, B} : Set Plane) := by
      have hC : C = r • (B - A) + A := by
        ext i; fin_cases i <;>
          [change C 0 = r * (B - A) 0 + A 0; change C 1 = r * (B - A) 1 + A 1] <;>
          linarith [show (C - A) 0 = C 0 - A 0 from rfl, show (C - A) 1 = C 1 - A 1 from rfl]
      rw [hC, ← vsub_eq_sub, ← vadd_eq_add]; exact AffineMap.lineMap_mem_affineSpan_pair _ A B
    by_cases hu0 : (B - A) 0 = 0
    · have hu1 : (B - A) 1 ≠ 0 := fun h1 ↦ hAB (by ext i; fin_cases i <;> simp [hu0, h1])
      have hw0 : (C - A) 0 = 0 := by
        rw [hu0, zero_mul, zero_eq_mul] at hd; exact hd.resolve_left hu1
      exact hline (by rw [hu0, mul_zero, hw0]) (div_mul_cancel₀ _ hu1)
    · exact hline (div_mul_cancel₀ _ hu0)
        (by rw [div_mul_eq_mul_div, mul_comm ((C - A) 0), ← hd, mul_div_cancel_left₀ _ hu0])
  · intro hdet hcol; apply hdet
    obtain ⟨v, hpv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set Plane))).mp hcol
    obtain ⟨tB, htB⟩ := hpv B (by simp); obtain ⟨tC, htC⟩ := hpv C (by simp)
    simp only [det2, PiLp.sub_apply, htB, htC, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring

/-! ### Section 1: Point of Maximum Average Chord (Abraham–Kovač Characterization) -/

section MaximumAverageChordPoint

/-- Section 6 equivalence: for an interior point $P \in T$, $M_T(P)$ is maximized on the
interior of $T$ if and only if the electrostatic potential $\int_T \|X - P\|^{-1}\,dA(X)$ is
maximized on the interior of $T$. -/
theorem isMaxOn_avgChordLen_iff_isMaxOn_potentialIntegral (T : PlaneTriangle)
    {P : Plane} (hP : P ∈ T.interior) :
    IsMaxOn (avgChordLen T) T.interior P ↔ IsMaxOn (potentialIntegral T) T.interior P := by
  have heq {Q : Plane} (hQ : Q ∈ T.interior) :=
    pi_mul_avgChordLen_eq_potentialIntegral T (T.interior_subset_closedInterior hQ)
  constructor <;> intro hmax Q hQ
  · change potentialIntegral T Q ≤ potentialIntegral T P
    rw [← heq hQ, ← heq hP]; exact mul_le_mul_of_nonneg_left (hmax hQ) Real.pi_pos.le
  · have hle : potentialIntegral T Q ≤ potentialIntegral T P := hmax hQ
    change avgChordLen T Q ≤ avgChordLen T P
    rw [← heq hQ, ← heq hP] at hle; exact le_of_mul_le_mul_left hle Real.pi_pos

private def rot90 (v : Plane) : Plane := !₂[-v 1, v 0]

private lemma norm_sub_sq_coords (a b : Plane) :
    ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]; simp [sq]

private lemma unit_det2_smul_add_eq_rot90_sub {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h1 : 1 + ⟪u, w⟫ ≠ 0) :
    (det2 u w / (1 + ⟪u, w⟫)) • (u + w) = rot90 u - rot90 w := by
  have hsq (z : Plane) (hz : ‖z‖ = 1) : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have h := norm_sub_sq_coords z 0
    rw [sub_zero, hz, one_pow] at h
    simp only [PiLp.zero_apply, sub_zero] at h
    exact h.symm
  have hu2 := hsq u hu; have hw2 := hsq w hw
  have h1' : 1 + (w 0 * u 0 + w 1 * u 1) ≠ 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using h1
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      smul_eq_mul, det2, rot90, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] <;>
    rw [div_mul_eq_mul_div, div_eq_iff h1']
  · linear_combination w 1 * hu2 - u 1 * hw2
  · linear_combination -w 0 * hu2 + u 0 * hw2

private lemma dist_lt_dist_add_dist_of_det2_ne_zero {Y Z P : Plane}
    (hdet : det2 (Y - P) (Z - P) ≠ 0) : dist Y Z < dist P Y + dist P Z := by
  have hPY : P ≠ Y := fun h ↦ hdet (by simp [h, det2])
  have hPZ : P ≠ Z := fun h ↦ hdet (by simp [h, det2])
  have hsq : dist Y Z ^ 2 < (dist P Y + dist P Z) ^ 2 := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub]
    have hP0 : 0 < dist P Y := dist_pos.mpr hPY; have hP1 : 0 < dist P Z := dist_pos.mpr hPZ
    have hdet2 : 0 < det2 (Y - P) (Z - P) ^ 2 := sq_pos_of_ne_zero hdet
    have hprod_lt : ((Y 0 - P 0) * (Z 0 - P 0) + (Y 1 - P 1) * (Z 1 - P 1)) ^ 2 <
        (dist P Y * dist P Z) ^ 2 := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, mul_pow, norm_sub_sq_coords, norm_sub_sq_coords]
      simp only [det2, PiLp.sub_apply] at hdet2; linarith
    have hneg_inner_lt : -((Y 0 - P 0) * (Z 0 - P 0) + (Y 1 - P 1) * (Z 1 - P 1)) <
        dist P Y * dist P Z := by
      rcases le_or_gt 0 ((Y 0 - P 0) * (Z 0 - P 0) + (Y 1 - P 1) * (Z 1 - P 1)) with hge | hlt
      · linarith [mul_pos hP0 hP1]
      · have hsq' : (-((Y 0 - P 0) * (Z 0 - P 0) + (Y 1 - P 1) * (Z 1 - P 1))) ^ 2 <
            (dist P Y * dist P Z) ^ 2 := by simpa only [neg_sq] using hprod_lt
        exact (sq_lt_sq₀ (neg_nonneg.mpr hlt.le) (mul_pos hP0 hP1).le).mp hsq'
    have h2 : -2 * ((Y 0 - P 0) * (Z 0 - P 0) + (Y 1 - P 1) * (Z 1 - P 1)) <
        2 * ‖P - Y‖ * ‖P - Z‖ := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub] at hneg_inner_lt
      linarith [show 2 * ‖P - Y‖ * ‖P - Z‖ = 2 * (‖P - Y‖ * ‖P - Z‖) by ring]
    have hsq_id : (Y 0 - Z 0) ^ 2 + (Y 1 - Z 1) ^ 2 =
        ((P 0 - Y 0) ^ 2 + (P 1 - Y 1) ^ 2) + ((P 0 - Z 0) ^ 2 + (P 1 - Z 1) ^ 2) +
          -2 * ((Y 0 - P 0) * (Z 0 - P 0) + (Y 1 - P 1) * (Z 1 - P 1)) := by ring
    rw [norm_sub_sq_coords Y Z, add_sq, norm_sub_sq_coords P Y, norm_sub_sq_coords P Z, hsq_id]
    linarith
  exact (sq_lt_sq₀ dist_nonneg (by positivity)).mp hsq

private def triSign (T : PlaneTriangle) : ℝ :=
  if 0 ≤ det2 (vertB T - vertA T) (vertC T - vertA T) then 1 else -1

private lemma triSign_sq (T : PlaneTriangle) : triSign T ^ 2 = 1 := by
  unfold triSign; split_ifs <;> norm_num

private lemma triSign_ne_zero (T : PlaneTriangle) : triSign T ≠ 0 := by
  unfold triSign; split_ifs <;> norm_num

private lemma det2_verts_ne_zero (T : PlaneTriangle) :
    det2 (vertB T - vertA T) (vertC T - vertA T) ≠ 0 := by
  rw [← not_collinear_iff_det2_ne_zero, vertA_def, vertB_def, vertC_def]
  exact (affineIndependent_iff_not_collinear_of_ne
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)).mp T.independent

private lemma triSign_mul_det2_eq_two_mul_area (T : PlaneTriangle) :
    triSign T * det2 (vertB T - vertA T) (vertC T - vertA T) = 2 * area T := by
  have hsq : (2 * area T) ^ 2 = det2 (vertB T - vertA T) (vertC T - vertA T) ^ 2 := by
    have hh := area_sq_eq_heron T; rw [semiperim_def, perim_def] at hh
    have hnorm : 4 * sideB T ^ 2 * sideC T ^ 2 - (sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2) ^ 2 =
        4 * det2 (vertB T - vertA T) (vertC T - vertA T) ^ 2 := by
      rw [sideA_def, sideB_def, sideC_def, dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub,
        norm_sub_sq_coords, norm_sub_sq_coords, norm_sub_sq_coords]
      simp only [det2, PiLp.sub_apply]; ring
    linarith [show 16 * ((sideA T + sideB T + sideC T) / 2 *
        ((sideA T + sideB T + sideC T) / 2 - sideA T) *
        ((sideA T + sideB T + sideC T) / 2 - sideB T) *
        ((sideA T + sideB T + sideC T) / 2 - sideC T)) =
      4 * sideB T ^ 2 * sideC T ^ 2 - (sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2) ^ 2 by ring]
  have habs : |det2 (vertB T - vertA T) (vertC T - vertA T)| = 2 * area T :=
    (sq_eq_sq₀ (abs_nonneg _) (by positivity [area_pos T])).mp ((sq_abs _).trans hsq.symm)
  rw [← habs]; unfold triSign; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

private lemma distSide_eq_det2_of_mem_interior (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.interior) :
    (0 < distSideA T P ∧ distSideA T P = (triSign T / sideA T) * det2 (vertB T - P) (vertC T - P)) ∧
    (0 < distSideB T P ∧ distSideB T P = (triSign T / sideB T) * det2 (vertC T - P) (vertA T - P)) ∧
    (0 < distSideC T P ∧
      distSideC T P = (triSign T / sideC T) * det2 (vertA T - P) (vertB T - P)) := by
  rcases hP with ⟨w, hw, hw01, rfl⟩
  set Q := Finset.univ.affineCombination ℝ T.points w
  have hcomb : w 0 • vertA T + w 1 • vertB T + w 2 • vertC T = Q := by
    dsimp only [Q]; rw [affineCombination_fin3_eq _ _ hw, vertA_def, vertB_def, vertC_def]
  obtain ⟨hw0, hw1, hw2⟩ :=
    cramer_weights_unique (det2_verts_ne_zero T) (by simpa [Fin.sum_univ_three] using hw) hcomb
  have hd0 : distSideA T Q = w 0 * altA T := by
    rw [distSideA_def, T.signedInfDist_affineCombination 0 hw, ← dist_eq_norm_vsub,
      ← Simplex.altitudeFoot, ← Simplex.height, ← altA_def,
      abs_of_pos (mul_pos (hw01 0).1 (altA_pos T))]
  have hd1 : distSideB T Q = w 1 * altB T := by
    rw [distSideB_def, T.signedInfDist_affineCombination 1 hw, ← dist_eq_norm_vsub,
      ← Simplex.altitudeFoot, ← Simplex.height, ← altB_def,
      abs_of_pos (mul_pos (hw01 1).1 (altB_pos T))]
  have hd2 : distSideC T Q = w 2 * altC T := by
    rw [distSideC_def, T.signedInfDist_affineCombination 2 hw, ← dist_eq_norm_vsub,
      ← Simplex.altitudeFoot, ← Simplex.height, ← altC_def,
      abs_of_pos (mul_pos (hw01 2).1 (altC_pos T))]
  have halt {s h : ℝ} (hs : 0 < s) (hsh : 2 * area T = s * h) : h = 2 * area T / s :=
    eq_div_of_mul_eq hs.ne' (by linarith)
  have harea := triSign_mul_det2_eq_two_mul_area T; have hdet := det2_verts_ne_zero T
  refine ⟨⟨by rw [hd0]; exact mul_pos (hw01 0).1 (altA_pos T), ?_⟩,
    ⟨by rw [hd1]; exact mul_pos (hw01 1).1 (altB_pos T), ?_⟩,
    ⟨by rw [hd2]; exact mul_pos (hw01 2).1 (altC_pos T), ?_⟩⟩
  · rw [hd0, ← hw0, halt (sideA_pos T) (two_mul_area_eq_sideA_mul_altA T), ← harea]
    field_simp [(sideA_pos T).ne', hdet]
  · rw [hd1, ← hw1, halt (sideB_pos T) (two_mul_area_eq_sideB_mul_altB T), ← harea]
    field_simp [(sideB_pos T).ne', hdet]
  · rw [hd2, ← hw2, halt (sideC_pos T) (two_mul_area_eq_sideC_mul_altC T), ← harea]
    field_simp [(sideC_pos T).ne', hdet]

private def inNormalA (T : PlaneTriangle) : Plane :=
  (triSign T / sideA T) • rot90 (vertC T - vertB T)
private def inNormalB (T : PlaneTriangle) : Plane :=
  (triSign T / sideB T) • rot90 (vertA T - vertC T)
private def inNormalC (T : PlaneTriangle) : Plane :=
  (triSign T / sideC T) • rot90 (vertB T - vertA T)

private lemma side_smul_inNormal_sum (T : PlaneTriangle) :
    sideA T • inNormalA T + sideB T • inNormalB T + sideC T • inNormalC T = 0 := by
  simp only [inNormalA, inNormalB, inNormalC, smul_smul,
    mul_div_cancel₀ _ (sideA_pos T).ne', mul_div_cancel₀ _ (sideB_pos T).ne',
    mul_div_cancel₀ _ (sideC_pos T).ne', ← smul_add]
  have h0 : rot90 (vertC T - vertB T) + rot90 (vertA T - vertC T) +
      rot90 (vertB T - vertA T) = 0 := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply,
        rot90, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rw [h0, smul_zero]

private lemma det2_inNormalA_inNormalB_ne_zero (T : PlaneTriangle) :
    det2 (inNormalA T) (inNormalB T) ≠ 0 := by
  have h1 : det2 (inNormalA T) (inNormalB T) =
      (triSign T / sideA T) * (triSign T / sideB T) *
        det2 (vertB T - vertA T) (vertC T - vertA T) := by
    simp only [inNormalA, inNormalB, det2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      rot90, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [h1]; exact mul_ne_zero (mul_ne_zero (div_ne_zero (triSign_ne_zero T) (sideA_pos T).ne')
    (div_ne_zero (triSign_ne_zero T) (sideB_pos T).ne')) (det2_verts_ne_zero T)

private lemma hasFDerivAt_det2_sub (Y Z P : Plane) :
    HasFDerivAt (fun Q : Plane ↦ det2 (Y - Q) (Z - Q)) (innerSL ℝ (rot90 (Z - Y))) P := by
  have haff : (fun Q : Plane ↦ det2 (Y - Q) (Z - Q)) =
      fun Q : Plane ↦ det2 Y Z + (innerSL ℝ (rot90 (Z - Y))) Q := by
    ext Q; simp only [det2, PiLp.sub_apply, innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, rot90, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]; ring
  rw [haff]; exact ((innerSL ℝ (rot90 (Z - Y))).hasFDerivAt).const_add (det2 Y Z)

private def edgeLog (s : ℝ) (Y Z P : Plane) : ℝ :=
  Real.log ((dist P Y + dist P Z + s) / (dist P Y + dist P Z - s))

private lemma hasFDerivAt_edgeLog {s : ℝ} {Y Z P : Plane} (hs : 0 < s)
    (hlt : s < dist P Y + dist P Z) (hPY : P ≠ Y) (hPZ : P ≠ Z) :
    HasFDerivAt (edgeLog s Y Z)
      (innerSL ℝ ((-2 * s / ((dist P Y + dist P Z) ^ 2 - s ^ 2)) •
        (‖P - Y‖⁻¹ • (P - Y) + ‖P - Z‖⁻¹ • (P - Z)))) P := by
  have hdist (W : Plane) (hPW : P ≠ W) :
      HasFDerivAt (fun Q : Plane ↦ dist Q W) (innerSL ℝ (‖P - W‖⁻¹ • (P - W))) P := by
    rw [show (fun Q : Plane ↦ dist Q W) = fun Q : Plane ↦ ‖Q - W‖ from
      funext (dist_eq_norm_sub · W)]
    refine ((TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hPW)).comp P
      ((hasFDerivAt_id P).sub_const W)).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have hS : HasFDerivAt (fun Q : Plane ↦ dist Q Y + dist Q Z)
      (innerSL ℝ (‖P - Y‖⁻¹ • (P - Y) + ‖P - Z‖⁻¹ • (P - Z))) P := by
    refine ((hdist Y hPY).add (hdist Z hPZ)).congr_fderiv ?_; ext v; simp [innerSL_apply_apply]
  have heq : edgeLog s Y Z =ᶠ[𝓝 P]
      fun Q ↦ Real.log (dist Q Y + dist Q Z + s) - Real.log (dist Q Y + dist Q Z - s) := by
    have hopen : IsOpen {Q : Plane | 0 < dist Q Y + dist Q Z - s} :=
      isOpen_lt continuous_const (((continuous_id.dist continuous_const).add
        (continuous_id.dist continuous_const)).sub continuous_const)
    filter_upwards [hopen.mem_nhds (sub_pos.mpr hlt)] with Q hQ
    exact Real.log_div (by linarith) hQ.ne'
  refine (((hS.add_const s).log (by linarith)).sub
    ((hS.sub_const s).log (by linarith))).congr_of_eventuallyEq heq |>.congr_fderiv ?_
  ext v; simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_left,
    starRingEnd_apply, star_trivial]
  have h1 : dist P Y + dist P Z + s ≠ 0 := by linarith
  have h2 : dist P Y + dist P Z - s ≠ 0 := by linarith
  have h3 : (dist P Y + dist P Z) ^ 2 - s ^ 2 ≠ 0 := by nlinarith
  field_simp; ring

private lemma triangle_ineq_interior_verts (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    (sideA T < dist P (vertB T) + dist P (vertC T) ∧ P ≠ vertB T ∧ P ≠ vertC T) ∧
    (sideB T < dist P (vertC T) + dist P (vertA T) ∧ P ≠ vertC T ∧ P ≠ vertA T) ∧
    (sideC T < dist P (vertA T) + dist P (vertB T) ∧ P ≠ vertA T ∧ P ≠ vertB T) := by
  have h1 {Y Z : Plane} (hd : det2 (Y - P) (Z - P) ≠ 0) :
      dist Y Z < dist P Y + dist P Z ∧ P ≠ Y ∧ P ≠ Z :=
    ⟨dist_lt_dist_add_dist_of_det2_ne_zero hd,
     fun h ↦ hd (by simp [h, det2]), fun h ↦ hd (by simp [h, det2])⟩
  obtain ⟨⟨_, hdA⟩, ⟨_, hdB⟩, ⟨_, hdC⟩⟩ := distSide_eq_det2_of_mem_interior T hP
  have hdA_ne : det2 (vertB T - P) (vertC T - P) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hdA; linarith
  have hdB_ne : det2 (vertC T - P) (vertA T - P) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hdB; linarith
  have hdC_ne : det2 (vertA T - P) (vertB T - P) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hdC; linarith
  exact ⟨by rw [sideA_def]; exact h1 hdA_ne,
    by rw [sideB_def]; exact h1 hdB_ne, by rw [sideC_def]; exact h1 hdC_ne⟩

private lemma det2_smul_edgeLog_grad_eq_rot90_sub {s : ℝ} {Y Z P : Plane} (hs : s = dist Y Z)
    (hlt : s < dist P Y + dist P Z) (hPY : P ≠ Y) (hPZ : P ≠ Z) :
    (det2 (Y - P) (Z - P)) •
      ((-2 * s / ((dist P Y + dist P Z) ^ 2 - s ^ 2)) •
        (‖P - Y‖⁻¹ • (P - Y) + ‖P - Z‖⁻¹ • (P - Z))) =
      -s • (rot90 (‖P - Y‖⁻¹ • (P - Y)) - rot90 (‖P - Z‖⁻¹ • (P - Z))) := by
  let u := ‖P - Y‖⁻¹ • (P - Y); let w := ‖P - Z‖⁻¹ • (P - Z)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPY))]
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPZ))]
  have hrY : 0 < ‖P - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPY)
  have hrZ : 0 < ‖P - Z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPZ)
  have hS_sq : (dist P Y + dist P Z) ^ 2 - s ^ 2 = 2 * ‖P - Y‖ * ‖P - Z‖ * (1 + ⟪u, w⟫) := by
    rw [hs, dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub,
      show ‖Y - Z‖ ^ 2 = ‖(P - Z) - (P - Y)‖ ^ 2 by congr 1; abel_nf, norm_sub_sq_real]
    simp only [u, w, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm (P - Y) (P - Z)]
    field_simp [hrY.ne', hrZ.ne']; ring
  have h1_pos : 0 < 1 + ⟪u, w⟫ := by
    have hs0 : 0 ≤ s := hs ▸ dist_nonneg
    have hpos : 0 < (dist P Y + dist P Z) ^ 2 - s ^ 2 := by nlinarith
    rw [hS_sq] at hpos; exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos
  have hdet_uw : det2 (Y - P) (Z - P) = ‖P - Y‖ * ‖P - Z‖ * det2 u w := by
    simp only [u, w, det2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hrY.ne', hrZ.ne']; ring
  rw [smul_smul, hdet_uw, hS_sq,
    show ‖P - Y‖ * ‖P - Z‖ * det2 u w *
      (-2 * s / (2 * ‖P - Y‖ * ‖P - Z‖ * (1 + ⟪u, w⟫))) = -s * (det2 u w / (1 + ⟪u, w⟫)) by
      field_simp [hrY.ne', hrZ.ne', h1_pos.ne'],
    mul_smul, unit_det2_smul_add_eq_rot90_sub hu hw h1_pos.ne']

private lemma hasFDerivAt_pi_mul_avgChordLen (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    HasFDerivAt (fun Q ↦ Real.pi * avgChordLen T Q)
      (innerSL ℝ (edgeLog (sideA T) (vertB T) (vertC T) P • inNormalA T +
        edgeLog (sideB T) (vertC T) (vertA T) P • inNormalB T +
        edgeLog (sideC T) (vertA T) (vertB T) P • inNormalC T)) P := by
  obtain ⟨⟨hltA, hPB, hPC⟩, ⟨hltB, _, hPA⟩, ⟨hltC, _, _⟩⟩ := triangle_ineq_interior_verts T hP
  have hface {Y Z : Plane} {s : ℝ} (hs : s = dist Y Z) (hs_pos : 0 < s)
      (hlt : s < dist P Y + dist P Z) (hPY : P ≠ Y) (hPZ : P ≠ Z) :
      HasFDerivAt (fun Q ↦ ((triSign T / s) * det2 (Y - Q) (Z - Q)) * edgeLog s Y Z Q)
        (innerSL ℝ (edgeLog s Y Z P • ((triSign T / s) • rot90 (Z - Y)) -
          triSign T • (rot90 (‖P - Y‖⁻¹ • (P - Y)) - rot90 (‖P - Z‖⁻¹ • (P - Z))))) P := by
    refine (((hasFDerivAt_det2_sub Y Z P).const_mul (triSign T / s)).mul
      (hasFDerivAt_edgeLog hs_pos hlt hPY hPZ)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left,
      inner_smul_left, starRingEnd_apply, star_trivial]
    have hvec : ((triSign T / s) * det2 (Y - P) (Z - P)) •
          ((-2 * s / ((dist P Y + dist P Z) ^ 2 - s ^ 2)) •
            (‖P - Y‖⁻¹ • (P - Y) + ‖P - Z‖⁻¹ • (P - Z))) =
        -triSign T • (rot90 (‖P - Y‖⁻¹ • (P - Y)) - rot90 (‖P - Z‖⁻¹ • (P - Z))) := by
      rw [mul_smul, det2_smul_edgeLog_grad_eq_rot90_sub hs hlt hPY hPZ, smul_smul,
        mul_neg, div_mul_cancel₀ _ hs_pos.ne', neg_smul]
    have hinner := congrArg (fun w : Plane ↦ ⟪w, v⟫) hvec
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial] at hinner; linarith
  have heq : (fun Q ↦ Real.pi * avgChordLen T Q) =ᶠ[𝓝 P]
      fun Q ↦ ((triSign T / sideA T) * det2 (vertB T - Q) (vertC T - Q)) *
          edgeLog (sideA T) (vertB T) (vertC T) Q +
        ((triSign T / sideB T) * det2 (vertC T - Q) (vertA T - Q)) *
          edgeLog (sideB T) (vertC T) (vertA T) Q +
        ((triSign T / sideC T) * det2 (vertA T - Q) (vertB T - Q)) *
          edgeLog (sideC T) (vertA T) (vertB T) Q := by
    filter_upwards [(isOpen_interior_triangle T).mem_nhds hP] with Q hQ
    obtain ⟨⟨_, hdA⟩, ⟨_, hdB⟩, ⟨_, hdC⟩⟩ := distSide_eq_det2_of_mem_interior T hQ
    rw [avgChordLen_eq_sum_log T hQ, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul,
      hdA, hdB, hdC, edgeLog, edgeLog, edgeLog]
  refine ((((hface (sideA_def T) (sideA_pos T) hltA hPB hPC).add
    (hface (sideB_def T) (sideB_pos T) hltB hPC hPA)).add
    (hface (sideC_def T) (sideC_pos T) hltC hPA hPB)).congr_of_eventuallyEq heq).congr_fderiv ?_
  ext v; simp only [add_apply, innerSL_apply_apply, inNormalA, inNormalB, inNormalC,
    inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring

private lemma det2_cross_identity (w1 w2 z v : Plane) :
    ⟪rot90 w1, v⟫ * det2 z w2 + ⟪rot90 w2, v⟫ * det2 w1 z = det2 w1 w2 * ⟪rot90 z, v⟫ := by
  simp only [det2, rot90, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring

private lemma quad_form_nonpos_of_mem_interior (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.interior) (v : Plane) :
    ⟪(-2 * sideA T / ((dist P (vertB T) + dist P (vertC T)) ^ 2 - sideA T ^ 2)) •
      (‖P - vertB T‖⁻¹ • (P - vertB T) + ‖P - vertC T‖⁻¹ • (P - vertC T)), v⟫ *
      ⟪inNormalA T, v⟫ +
    ⟪(-2 * sideB T / ((dist P (vertC T) + dist P (vertA T)) ^ 2 - sideB T ^ 2)) •
      (‖P - vertC T‖⁻¹ • (P - vertC T) + ‖P - vertA T‖⁻¹ • (P - vertA T)), v⟫ *
      ⟪inNormalB T, v⟫ +
    ⟪(-2 * sideC T / ((dist P (vertA T) + dist P (vertB T)) ^ 2 - sideC T ^ 2)) •
      (‖P - vertA T‖⁻¹ • (P - vertA T) + ‖P - vertB T‖⁻¹ • (P - vertB T)), v⟫ *
      ⟪inNormalC T, v⟫ ≤ 0 := by
  obtain ⟨⟨hltA, hPB, hPC⟩, ⟨hltB, _, hPA⟩, ⟨hltC, _, _⟩⟩ := triangle_ineq_interior_verts T hP
  obtain ⟨⟨hdA_pos, hdA⟩, ⟨hdB_pos, hdB⟩, ⟨hdC_pos, hdC⟩⟩ := distSide_eq_det2_of_mem_interior T hP
  let uA := ‖P - vertA T‖⁻¹ • (P - vertA T); let uB := ‖P - vertB T‖⁻¹ • (P - vertB T)
  let uC := ‖P - vertC T‖⁻¹ • (P - vertC T)
  have hterm {Y Z : Plane} {s d : ℝ} (hs : s = dist Y Z) (hs_pos : 0 < s) (hd_pos : 0 < d)
      (hd_eq : d = (triSign T / s) * det2 (Y - P) (Z - P))
      (hlt : s < dist P Y + dist P Z) (hPY : P ≠ Y) (hPZ : P ≠ Z) :
      ⟪(-2 * s / ((dist P Y + dist P Z) ^ 2 - s ^ 2)) •
        (‖P - Y‖⁻¹ • (P - Y) + ‖P - Z‖⁻¹ • (P - Z)), v⟫ =
      -(triSign T / d) * ⟪rot90 (‖P - Y‖⁻¹ • (P - Y)) - rot90 (‖P - Z‖⁻¹ • (P - Z)), v⟫ := by
    have hdet_ne : det2 (Y - P) (Z - P) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd_eq; linarith
    have hvec := congrArg ((triSign T / (s * d)) • ·)
      (det2_smul_edgeLog_grad_eq_rot90_sub hs hlt hPY hPZ)
    conv_lhs at hvec => rw [smul_smul]
    conv_rhs at hvec => rw [smul_smul]
    rw [show (triSign T / (s * d)) * det2 (Y - P) (Z - P) = 1 by
      rw [hd_eq]; field_simp [hs_pos.ne', hdet_ne, triSign_ne_zero T], one_smul] at hvec
    have hinner := congrArg (fun w : Plane ↦ ⟪w, v⟫) hvec
    simp only [inner_smul_left, starRingEnd_apply, star_trivial] at hinner
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hinner]
    field_simp [hs_pos.ne', hd_pos.ne']
  rw [hterm (sideA_def T) (sideA_pos T) hdA_pos hdA hltA hPB hPC,
    hterm (sideB_def T) (sideB_pos T) hdB_pos hdB hltB hPC hPA,
    hterm (sideC_def T) (sideC_pos T) hdC_pos hdC hltC hPA hPB]
  have hcyc :
      -(triSign T / distSideA T P) * ⟪rot90 uB - rot90 uC, v⟫ * ⟪inNormalA T, v⟫ +
      -(triSign T / distSideB T P) * ⟪rot90 uC - rot90 uA, v⟫ * ⟪inNormalB T, v⟫ +
      -(triSign T / distSideC T P) * ⟪rot90 uA - rot90 uB, v⟫ * ⟪inNormalC T, v⟫ =
      ⟪rot90 uA, v⟫ * (triSign T *
        (⟪inNormalB T, v⟫ / distSideB T P - ⟪inNormalC T, v⟫ / distSideC T P)) +
      ⟪rot90 uB, v⟫ * (triSign T *
        (⟪inNormalC T, v⟫ / distSideC T P - ⟪inNormalA T, v⟫ / distSideA T P)) +
      ⟪rot90 uC, v⟫ * (triSign T *
        (⟪inNormalA T, v⟫ / distSideA T P - ⟪inNormalB T, v⟫ / distSideB T P)) := by
    simp only [inner_sub_left]; ring
  have hcoeff {V W X : Plane} {s1 s2 d1 d2 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
      (hd1 : 0 < d1) (hd2 : 0 < d2) (hPX : P ≠ X)
      (hd1_eq : d1 = (triSign T / s1) * det2 (X - P) (W - P))
      (hd2_eq : d2 = (triSign T / s2) * det2 (V - P) (X - P))
      (hdet_eq : det2 (V - X) (W - X) = -det2 (vertB T - vertA T) (vertC T - vertA T)) :
      triSign T * (⟪(triSign T / s2) • rot90 (X - V), v⟫ / d2 -
          ⟪(triSign T / s1) • rot90 (W - X), v⟫ / d1) =
      -((2 * area T * ‖P - X‖) / (s1 * s2 * d1 * d2) *
        ⟪rot90 (‖P - X‖⁻¹ • (P - X)), v⟫) := by
    have hrX : ‖P - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPX)
    have hdet1 : det2 (X - P) (W - P) = -det2 (P - X) (W - X) := by simp [det2]; ring
    have hdet2 : det2 (V - P) (X - P) = -det2 (V - X) (P - X) := by simp [det2]; ring
    have hrot_neg : rot90 (X - V) = -rot90 (V - X) := by ext i; fin_cases i <;> simp [rot90]
    have hrot_smul : rot90 (‖P - X‖⁻¹ • (P - X)) = ‖P - X‖⁻¹ • rot90 (P - X) := by
      ext i; fin_cases i <;> simp [rot90]; ring
    rw [div_sub_div _ _ hd2.ne' hd1.ne', mul_div_assoc', hd1_eq, hd2_eq, hdet1, hdet2,
      hrot_neg, hrot_smul]
    simp only [inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial]
    have hid := det2_cross_identity (V - X) (W - X) (P - X) v
    have hsq := triSign_sq T
    have harea : triSign T * det2 (V - X) (W - X) = -(2 * area T) := by
      rw [hdet_eq, mul_neg, triSign_mul_det2_eq_two_mul_area]
    have hnum : triSign T *
        (triSign T / s2 * -⟪rot90 (V - X), v⟫ * (triSign T / s1 * -det2 (P - X) (W - X)) -
          triSign T / s2 * -det2 (V - X) (P - X) * (triSign T / s1 * ⟪rot90 (W - X), v⟫)) =
        -((2 * area T * ‖P - X‖) / (s1 * s2) * (‖P - X‖⁻¹ * ⟪rot90 (P - X), v⟫)) := by
      calc _ = (triSign T ^ 2 * triSign T) / (s1 * s2) *
            (⟪rot90 (V - X), v⟫ * det2 (P - X) (W - X) +
              ⟪rot90 (W - X), v⟫ * det2 (V - X) (P - X)) := by ring
        _ = ((triSign T * det2 (V - X) (W - X)) * (‖P - X‖ * ‖P - X‖⁻¹)) / (s1 * s2) *
              ⟪rot90 (P - X), v⟫ := by rw [hsq, hid, mul_inv_cancel₀ hrX, mul_one]; ring
        _ = -((2 * area T * ‖P - X‖) / (s1 * s2) * (‖P - X‖⁻¹ * ⟪rot90 (P - X), v⟫)) := by
            rw [harea]; ring
    rw [hnum]; field_simp [hs1.ne', hs2.ne', hd1.ne', hd2.ne']
  change -(triSign T / distSideA T P) * ⟪rot90 uB - rot90 uC, v⟫ * ⟪inNormalA T, v⟫ +
    -(triSign T / distSideB T P) * ⟪rot90 uC - rot90 uA, v⟫ * ⟪inNormalB T, v⟫ +
    -(triSign T / distSideC T P) * ⟪rot90 uA - rot90 uB, v⟫ * ⟪inNormalC T, v⟫ ≤ 0
  rw [hcyc]; simp only [inNormalA, inNormalB, inNormalC]
  rw [hcoeff (sideC_pos T) (sideB_pos T) hdC_pos hdB_pos hPA hdC hdB (by simp [det2]; ring),
    hcoeff (sideA_pos T) (sideC_pos T) hdA_pos hdC_pos hPB hdA hdC (by simp [det2]; ring),
    hcoeff (sideB_pos T) (sideA_pos T) hdB_pos hdA_pos hPC hdB hdA (by simp [det2]; ring)]
  have hnonpos {c x : ℝ} (hc : 0 ≤ c) : x * -(c * x) ≤ 0 := by
    rw [show x * -(c * x) = -(c * x ^ 2) by ring]
    exact neg_nonpos.mpr (mul_nonneg hc (sq_nonneg x))
  have harea_pos := area_pos T; have hsa_pos := sideA_pos T
  have hsb_pos := sideB_pos T; have hsc_pos := sideC_pos T
  exact add_nonpos (add_nonpos (hnonpos (by positivity)) (hnonpos (by positivity)))
    (hnonpos (by positivity))

private lemma avgChordLen_le_of_fderiv_eq_zero (T : PlaneTriangle) {P Q : Plane}
    (hP : P ∈ T.interior) (hQ : Q ∈ T.interior)
    (hgrad : edgeLog (sideA T) (vertB T) (vertC T) P • inNormalA T +
      edgeLog (sideB T) (vertC T) (vertA T) P • inNormalB T +
      edgeLog (sideC T) (vertA T) (vertB T) P • inNormalC T = 0) :
    avgChordLen T Q ≤ avgChordLen T P := by
  have hconv : Convex ℝ T.interior := by
    rw [← interior_closedInterior_eq_interior T, ← T.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _).interior
  let v : Plane := Q - P; let γ : ℝ → Plane := fun t ↦ P + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T.interior := fun t ht ↦ by
    have heq : γ t = (1 - t) • P + t • Q := by dsimp [γ, v]; rw [sub_smul, smul_sub, one_smul]; abel
    rw [heq]; exact hconv hP hQ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add P
  let φ : ℝ → ℝ := fun t ↦ Real.pi * avgChordLen T (γ t)
  let φ' : ℝ → ℝ := fun t ↦
    edgeLog (sideA T) (vertB T) (vertC T) (γ t) * ⟪inNormalA T, v⟫ +
    edgeLog (sideB T) (vertC T) (vertA T) (γ t) * ⟪inNormalB T, v⟫ +
    edgeLog (sideC T) (vertA T) (vertB T) (γ t) * ⟪inNormalC T, v⟫
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    ((hasFDerivAt_pi_mul_avgChordLen T (hγ_mem t ht)).comp_hasDerivAt t
      (hγ_deriv t)).congr_deriv (by simp [φ'])
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt φ' d t ∧ d ≤ 0 := fun t ht ↦ by
    obtain ⟨⟨hltA, hPB, hPC⟩, ⟨hltB, _, hPA⟩, ⟨hltC, _, _⟩⟩ :=
      triangle_ineq_interior_verts T (hγ_mem t ht)
    have hd {Y Z : Plane} {s : ℝ} (hs : 0 < s) (hlt : s < dist (γ t) Y + dist (γ t) Z)
        (hPY : γ t ≠ Y) (hPZ : γ t ≠ Z) (n : Plane) :=
      ((hasFDerivAt_edgeLog hs hlt hPY hPZ).comp_hasDerivAt t (hγ_deriv t)).mul_const ⟪n, v⟫
    exact ⟨_, ((hd (sideA_pos T) hltA hPB hPC (inNormalA T)).add
      (hd (sideB_pos T) hltB hPC hPA (inNormalB T))).add
      (hd (sideC_pos T) hltC hPA hPB (inNormalC T)), by
      simp only [innerSL_apply_apply]
      linarith [quad_form_nonpos_of_mem_interior T (hγ_mem t ht) v]⟩
  have hantitone : AntitoneOn φ' (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hφ'_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hφ'_deriv t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hφ'_deriv t (interior_subset ht)).choose_spec.1.deriv]
        exact (hφ'_deriv t (interior_subset ht)).choose_spec.2)
  have hφ'0 : φ' 0 = 0 := by
    have hinner := congrArg (fun w : Plane ↦ ⟪w, v⟫) hgrad
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_zero_left] at hinner
    simpa [φ', γ] using hinner
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (Ioo_subset_Icc_self ht))
  have hc_le : φ' c ≤ 0 := by
    rw [← hφ'0]; exact hantitone ⟨le_rfl, zero_le_one⟩ ⟨hc.1.le, hc.2.le⟩ hc.1.le
  have hφ1_le : φ 1 ≤ φ 0 := by rw [sub_zero, div_one] at hslope; linarith
  have hγ1 : γ 1 = Q := by simp [γ, v]
  have hγ0 : γ 0 = P := by simp [γ]
  dsimp only [φ] at hφ1_le; rw [hγ1, hγ0] at hφ1_le; exact le_of_mul_le_mul_left hφ1_le Real.pi_pos

/-- Section 6 characterization (Abraham–Kovač): an interior point $P \in T$ maximizes the
average chord length $M_T(P)$ on the interior of $T$ if and only if
$\frac{1}{a}\log\frac{PB+PC+a}{PB+PC-a}
 = \frac{1}{b}\log\frac{PC+PA+b}{PC+PA-b}
 = \frac{1}{c}\log\frac{PA+PB+c}{PA+PB-c}$. -/
theorem isMaxOn_avgChordLen_iff (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    IsMaxOn (avgChordLen T) T.interior P ↔
      (sideA T)⁻¹ * Real.log
        ((dist P (vertB T) + dist P (vertC T) + sideA T) /
          (dist P (vertB T) + dist P (vertC T) - sideA T)) =
      (sideB T)⁻¹ * Real.log
        ((dist P (vertC T) + dist P (vertA T) + sideB T) /
          (dist P (vertC T) + dist P (vertA T) - sideB T)) ∧
      (sideB T)⁻¹ * Real.log
        ((dist P (vertC T) + dist P (vertA T) + sideB T) /
          (dist P (vertC T) + dist P (vertA T) - sideB T)) =
      (sideC T)⁻¹ * Real.log
        ((dist P (vertA T) + dist P (vertB T) + sideC T) /
          (dist P (vertA T) + dist P (vertB T) - sideC T)) := by
  let LA := edgeLog (sideA T) (vertB T) (vertC T) P
  let LB := edgeLog (sideB T) (vertC T) (vertA T) P
  let LC := edgeLog (sideC T) (vertA T) (vertB T) P
  have hgrad_iff :
      LA • inNormalA T + LB • inNormalB T + LC • inNormalC T = 0 ↔
        (sideA T)⁻¹ * LA = (sideB T)⁻¹ * LB ∧ (sideB T)⁻¹ * LB = (sideC T)⁻¹ * LC := by
    have hsum := side_smul_inNormal_sum T; have hc_ne : sideC T ≠ 0 := (sideC_pos T).ne'
    have hmod :
        sideC T • (LA • inNormalA T + LB • inNormalB T + LC • inNormalC T) -
          LC • (sideA T • inNormalA T + sideB T • inNormalB T + sideC T • inNormalC T) =
        (sideC T * LA - LC * sideA T) • inNormalA T +
          (sideC T * LB - LC * sideB T) • inNormalB T := by module
    rw [hsum, smul_zero, sub_zero] at hmod
    have hdiv_iff {s L : ℝ} (hs : 0 < s) :
        sideC T * L - LC * s = 0 ↔ s⁻¹ * L = (sideC T)⁻¹ * LC := by
      constructor <;> intro h
      · have h1 : sideC T * L = LC * s := sub_eq_zero.mp h; field_simp [hs.ne', hc_ne]; linarith
      · have h1 : L = s * ((sideC T)⁻¹ * LC) := by
          rw [← h, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        rw [h1]; field_simp [hc_ne]; ring
    constructor
    · intro h0; rw [h0, smul_zero] at hmod
      have hdet := det2_inNormalA_inNormalB_ne_zero T
      have h0_coord := congrArg (fun w : Plane ↦ w 0) hmod
      have h1_coord := congrArg (fun w : Plane ↦ w 1) hmod
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0_coord h1_coord
      simp only [det2] at hdet
      have hcA : sideC T * LA - LC * sideA T = 0 := mul_right_cancel₀ hdet
        (by linear_combination -(inNormalB T 1 * h0_coord - inNormalB T 0 * h1_coord))
      have hcB : sideC T * LB - LC * sideB T = 0 := mul_right_cancel₀ hdet
        (by linear_combination -(-inNormalA T 1 * h0_coord + inNormalA T 0 * h1_coord))
      have hAC := (hdiv_iff (sideA_pos T)).mp hcA; have hBC := (hdiv_iff (sideB_pos T)).mp hcB
      exact ⟨hAC.trans hBC.symm, hBC⟩
    · rintro ⟨hAB, hBC⟩
      rw [(hdiv_iff (sideA_pos T)).mpr (hAB.trans hBC), (hdiv_iff (sideB_pos T)).mpr hBC,
        zero_smul, zero_smul, add_zero] at hmod
      exact (smul_eq_zero.mp hmod).resolve_left hc_ne
  change IsMaxOn (avgChordLen T) T.interior P ↔
    (sideA T)⁻¹ * LA = (sideB T)⁻¹ * LB ∧ (sideB T)⁻¹ * LB = (sideC T)⁻¹ * LC
  rw [← hgrad_iff]
  constructor
  · intro hmax
    have hloc : IsLocalMax (fun Q ↦ Real.pi * avgChordLen T Q) P :=
      Filter.eventually_of_mem ((isOpen_interior_triangle T).mem_nhds hP) fun Q hQ ↦
        mul_le_mul_of_nonneg_left (hmax hQ) Real.pi_pos.le
    have h0 := congrArg (fun L : Plane →L[ℝ] ℝ ↦
      L (LA • inNormalA T + LB • inNormalB T + LC • inNormalC T))
      (hloc.hasFDerivAt_eq_zero (hasFDerivAt_pi_mul_avgChordLen T hP))
    simp only [LA, LB, LC, innerSL_apply_apply, zero_apply, inner_self_eq_zero] at h0; exact h0
  · intro hgrad _ hQ; exact avgChordLen_le_of_fderiv_eq_zero T hP hQ hgrad

private lemma continuous_potentialIntegral (T : PlaneTriangle) :
    Continuous (potentialIntegral T) := by
  refine continuous_iff_seqContinuous.mpr fun u P huv ↦ ?_
  obtain ⟨R, hR⟩ := T.isCompact_closedInterior.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (huv.eventually (Metric.ball_mem_nhds P zero_lt_one))
  let K (Q : Plane) : Set Plane := (-Q) +ᵥ T.closedInterior
  let B : Set Plane := closedBall (0 : Plane) (max R 0 + ‖P‖ + 2)
  have hB_int : IntegrableOn (fun y : Plane ↦ ‖y‖⁻¹) B volume :=
    (integrableOn_norm_rpow_compact (isCompact_closedBall _ _) zero_lt_one).congr_fun
      (fun y _ ↦ by
        dsimp only; rw [show (1 : ℝ) - 2 = (-1 : ℝ) by norm_num]; exact Real.rpow_neg_one ‖y‖)
      measurableSet_closedBall
  let bnd : Plane → ℝ := B.indicator fun y ↦ ‖y‖⁻¹
  let G : ℕ → Plane → ℝ := fun n ↦ (K (u n)).indicator fun y ↦ ‖y‖⁻¹
  let G₀ : Plane → ℝ := (K P).indicator fun y ↦ ‖y‖⁻¹
  have hpot_eq (Q : Plane) : potentialIntegral T Q = ∫ y, (K Q).indicator (fun y ↦ ‖y‖⁻¹) y := by
    rw [potentialIntegral_def, ← setIntegral_vadd_eq T.closedInterior
      T.isCompact_closedInterior.isClosed.measurableSet Q (fun y ↦ ‖y‖⁻¹),
      integral_indicator (isCompact_vadd_closedInterior T Q).isClosed.measurableSet]
  have hG_ae : ∀ᵐ y ∂volume, Filter.Tendsto (fun n ↦ G n y) Filter.atTop (𝓝 (G₀ y)) := by
    have hae_bd : ∀ᵐ y ∂volume, y ∉ (-P) +ᵥ (T.closedInterior \ T.interior) := by
      rw [ae_iff]; push Not; change volume ((-P) +ᵥ (T.closedInterior \ T.interior)) = 0
      rw [MeasureTheory.measure_vadd]; exact volume_closedInterior_sdiff_interior_eq_zero T
    filter_upwards [hae_bd] with y hy
    have hmem_iff (Q : Plane) : y ∈ K Q ↔ y + Q ∈ T.closedInterior := by
      simp only [K, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨X, hX, h⟩ ↦ by rwa [← h, neg_add_cancel_comm], fun h ↦ ⟨y + Q, h, by abel⟩⟩
    by_cases hy0 : y ∈ K P
    · have hy_in : y + P ∈ T.interior := by
        by_contra hnot
        exact hy ⟨y + P, ⟨(hmem_iff P).mp hy0, hnot⟩, by simp only [vadd_eq_add]; abel_nf⟩
      have hev : ∀ᶠ n in Filter.atTop, y ∈ K (u n) :=
        ((tendsto_const_nhds.add huv).eventually ((isOpen_interior_triangle T).mem_nhds hy_in)).mono
          fun n hn ↦ (hmem_iff (u n)).mpr (T.interior_subset_closedInterior hn)
      dsimp only [G₀]; rw [indicator_of_mem hy0]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
    · have hy_out : y + P ∈ T.closedInteriorᶜ := fun h ↦ hy0 ((hmem_iff P).mpr h)
      have hev : ∀ᶠ n in Filter.atTop, y ∉ K (u n) :=
        ((tendsto_const_nhds.add huv).eventually
          (T.isCompact_closedInterior.isClosed.isOpen_compl.mem_nhds hy_out)).mono
          fun n hn hm ↦ hn ((hmem_iff (u n)).mp hm)
      dsimp only [G₀]; rw [indicator_of_notMem hy0]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_notMem hn _).symm)
  have hlim : Filter.Tendsto (fun n ↦ ∫ y, G n y) Filter.atTop (𝓝 (∫ y, G₀ y)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bnd
      (fun n ↦ (continuous_norm.measurable.inv.aestronglyMeasurable).indicator
        (isCompact_vadd_closedInterior T (u (n + N))).isClosed.measurableSet)
      (hB_int.integrable_indicator measurableSet_closedBall)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        dsimp only [G, bnd]
        by_cases hy : y ∈ K (u (n + N))
        · have hyB : y ∈ B := by
            rcases hy with ⟨X, hX, rfl⟩; simp only [B, mem_closedBall_zero_iff, vadd_eq_add]
            have hXR := mem_closedBall_zero_iff.mp (hR hX)
            have huP : ‖u (n + N) - P‖ < 1 := mem_ball_iff_norm.mp (hN _ (Nat.le_add_left N n))
            have h1 : ‖-u (n + N) + X‖ ≤ ‖X‖ + ‖P‖ + ‖u (n + N) - P‖ := by
              calc ‖-u (n + N) + X‖ = ‖X - P - (u (n + N) - P)‖ := by congr 1; abel
                _ ≤ ‖X - P‖ + ‖u (n + N) - P‖ := norm_sub_le _ _
                _ ≤ ‖X‖ + ‖P‖ + ‖u (n + N) - P‖ := by linarith [norm_sub_le X P]
            linarith [le_max_left R 0]
          rw [indicator_of_mem hy, indicator_of_mem hyB,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
        · rw [indicator_of_notMem hy, norm_zero]
          exact indicator_nonneg (fun z _ ↦ inv_nonneg.mpr (norm_nonneg z)) y)
      (by filter_upwards [hG_ae] with y hy; exact hy.comp (Filter.tendsto_add_atTop_nat N))
  rw [Function.comp_def, hpot_eq P]; exact hlim.congr fun n ↦ (hpot_eq (u n)).symm

private lemma convex_comb_mem_interior_of_mem_closedInterior (T : PlaneTriangle) {P₀ : Plane}
    (hP₀ : P₀ ∈ T.closedInterior) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • P₀ + t • centroidPt T ∈ T.interior := by
  rcases hP₀ with ⟨w₀, hw₀, hw₀01, hP₀_comb⟩
  rcases centroidPt_mem_interior T with ⟨wG, hwG, hwG01, hG_comb⟩
  have hsum : ∑ m : Fin 3, ((1 - t) * w₀ m + t * wG m) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₀, hwG]; ring
  refine ⟨fun m ↦ (1 - t) * w₀ m + t * wG m, hsum, fun m ↦ ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_pos ht0 (hwG01 m).1, mul_nonneg (sub_nonneg.mpr ht1) (hw₀01 m).1]
  · have h1 := mul_le_mul_of_nonneg_left (hw₀01 m).2 (sub_nonneg.mpr ht1)
    have h2 := mul_lt_mul_of_pos_left (hwG01 m).2 ht0; linarith
  · rw [← hP₀_comb, ← hG_comb, affineCombination_fin3_eq _ _ hw₀,
      affineCombination_fin3_eq _ _ hwG, affineCombination_fin3_eq _ _ hsum]
    simp only [add_smul, smul_add, smul_smul]; abel

private lemma edgeLog_term_tendsto (T : PlaneTriangle) {P₀ Y Z n : Plane} {w s : ℝ}
    (hw_nonneg : 0 ≤ w) (hs : s = dist Y Z) (hs_pos : 0 < s)
    (hn_G : 0 < ⟪n, centroidPt T - Y⟫)
    (hn_eq : ∀ Q : Plane, ⟪n, Q - Y⟫ = (triSign T / s) * det2 (Y - Q) (Z - Q))
    (hw_det : det2 (Y - P₀) (Z - P₀) = w * det2 (vertB T - vertA T) (vertC T - vertA T))
    (hw0_imp : w = 0 → dist P₀ Y + dist P₀ Z = s ∧ ⟪n, P₀ - Y⟫ = 0) :
    (w = 0 → Filter.Tendsto
      (fun t : ℝ ↦ edgeLog s Y Z ((1 - t) • P₀ + t • centroidPt T) * ⟪n, centroidPt T - P₀⟫)
      (𝓝[>] (0 : ℝ)) Filter.atTop) ∧
    (w ≠ 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |edgeLog s Y Z ((1 - t) • P₀ + t • centroidPt T) * ⟪n, centroidPt T - P₀⟫| ≤ C) := by
  let G := centroidPt T; let v := G - P₀; let γ : ℝ → Plane := fun t ↦ (1 - t) • P₀ + t • G
  have hγ_tendsto : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 P₀) := by
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa [γ] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hS_cont : Continuous (fun Q : Plane ↦ dist Q Y + dist Q Z) :=
    (continuous_id.dist continuous_const).add (continuous_id.dist continuous_const)
  constructor
  · intro hw0; obtain ⟨hdist_sum_P₀, hn_P₀⟩ := hw0_imp hw0
    have hnv_pos : 0 < ⟪n, v⟫ := by
      have hv : v = (G - Y) - (P₀ - Y) := by dsimp only [v]; abel
      rw [hv, inner_sub_right]; linarith
    have hS_lim : Filter.Tendsto (fun t : ℝ ↦ dist (γ t) Y + dist (γ t) Z - s)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Filter.Tendsto (fun t : ℝ ↦ dist (γ t) Y + dist (γ t) Z - s)
          (𝓝[>] (0 : ℝ)) (𝓝 (dist P₀ Y + dist P₀ Z - s)) :=
        (by fun_prop : Continuous fun Q : Plane ↦ dist Q Y + dist Q Z - s).continuousAt.tendsto.comp
          hγ_tendsto
      rwa [sub_eq_zero.mpr hdist_sum_P₀] at h
    have hS_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < dist (γ t) Y + dist (γ t) Z - s := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hd_pos : 0 < ⟪n, γ t - Y⟫ := by
        have h1 : γ t - Y = (1 - t) • (P₀ - Y) + t • (G - Y) := by dsimp only [γ]; module
        rw [h1, inner_add_right, inner_smul_right, inner_smul_right]; nlinarith [ht.1]
      rw [hn_eq] at hd_pos
      have hlt : s < dist (γ t) Y + dist (γ t) Z :=
        hs ▸ dist_lt_dist_add_dist_of_det2_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hd_pos; exact lt_irrefl 0 hd_pos
      linarith
    have hnum_lim : Filter.Tendsto (fun t : ℝ ↦ dist (γ t) Y + dist (γ t) Z + s)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * s)) := by
      have h : Filter.Tendsto (fun t : ℝ ↦ dist (γ t) Y + dist (γ t) Z + s)
          (𝓝[>] (0 : ℝ)) (𝓝 (dist P₀ Y + dist P₀ Z + s)) :=
        (hS_cont.add_const s).continuousAt.tendsto.comp hγ_tendsto
      rwa [show dist P₀ Y + dist P₀ Z + s = 2 * s by linarith] at h
    have hquot := Filter.Tendsto.pos_mul_atTop (by positivity : 0 < 2 * s) hnum_lim
      (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hS_lim, hS_pos⟩))
    rw [show (fun t : ℝ ↦ edgeLog s Y Z (γ t) * ⟪n, v⟫) =
      fun t : ℝ ↦ ⟪n, v⟫ * edgeLog s Y Z (γ t) by ext t; ring]
    exact Filter.Tendsto.const_mul_atTop hnv_pos (Real.tendsto_log_atTop.comp hquot)
  · intro hw_ne; have hw_pos : 0 < w := lt_of_le_of_ne hw_nonneg (Ne.symm hw_ne)
    have hn_P₀_pos : 0 < ⟪n, P₀ - Y⟫ := by
      rw [hn_eq, hw_det,
        show (triSign T / s) * (w * det2 (vertB T - vertA T) (vertC T - vertA T)) =
          w * ((triSign T * det2 (vertB T - vertA T) (vertC T - vertA T)) / s) by ring,
        triSign_mul_det2_eq_two_mul_area]
      exact mul_pos hw_pos (div_pos (by positivity [area_pos T]) hs_pos)
    have hlt_P₀ : s < dist P₀ Y + dist P₀ Z := by
      rw [hs]; exact dist_lt_dist_add_dist_of_det2_ne_zero fun h0 ↦ by
        rw [hn_eq, h0, mul_zero] at hn_P₀_pos; exact lt_irrefl 0 hn_P₀_pos
    have hq_cont : ContinuousAt
        (fun Q : Plane ↦ (dist Q Y + dist Q Z + s) / (dist Q Y + dist Q Z - s)) P₀ :=
      ((hS_cont.add_const s).continuousAt).div
        ((hS_cont.sub (continuous_const (y := s))).continuousAt) (by linarith)
    have hquot_pos : 0 < (dist P₀ Y + dist P₀ Z + s) / (dist P₀ Y + dist P₀ Z - s) :=
      div_pos (by linarith) (by linarith)
    have hlog_cont : ContinuousAt (edgeLog s Y Z) P₀ :=
      ContinuousAt.comp (g := Real.log)
        (f := fun Q : Plane ↦ (dist Q Y + dist Q Z + s) / (dist Q Y + dist Q Z - s))
        (Real.continuousAt_log hquot_pos.ne') hq_cont
    let L₀ := edgeLog s Y Z P₀ * ⟪n, v⟫
    refine ⟨|L₀| + 1, ?_⟩
    filter_upwards [((hlog_cont.mul continuousAt_const).tendsto.comp hγ_tendsto).eventually
      (Metric.ball_mem_nhds L₀ zero_lt_one)] with t ht
    change |edgeLog s Y Z (γ t) * ⟪n, v⟫ - L₀| < 1 at ht
    linarith [abs_sub_abs_le_abs_sub (edgeLog s Y Z (γ t) * ⟪n, v⟫) L₀]

private lemma edgeLog_tendsto_atTop_of_distSide_eq_zero (T : PlaneTriangle) {P₀ : Plane}
    (hP₀ : P₀ ∈ T.closedInterior) (hP₀_not : P₀ ∉ T.interior) :
    Filter.Tendsto
      (fun t : ℝ ↦
        edgeLog (sideA T) (vertB T) (vertC T) ((1 - t) • P₀ + t • centroidPt T) *
          ⟪inNormalA T, centroidPt T - P₀⟫ +
        edgeLog (sideB T) (vertC T) (vertA T) ((1 - t) • P₀ + t • centroidPt T) *
          ⟪inNormalB T, centroidPt T - P₀⟫ +
        edgeLog (sideC T) (vertA T) (vertB T) ((1 - t) • P₀ + t • centroidPt T) *
          ⟪inNormalC T, centroidPt T - P₀⟫)
      (𝓝[>] (0 : ℝ)) Filter.atTop := by
  let G := centroidPt T; let v := G - P₀; let γ : ℝ → Plane := fun t ↦ (1 - t) • P₀ + t • G
  rcases hP₀ with ⟨w₀, hw₀, hw₀01, hP₀_comb⟩
  have hP₀_comb' : P₀ = w₀ 0 • vertA T + w₀ 1 • vertB T + w₀ 2 • vertC T := by
    rw [← hP₀_comb, affineCombination_fin3_eq _ _ hw₀, vertA_def, vertB_def, vertC_def]
  have hwsum3 : w₀ 0 + w₀ 1 + w₀ 2 = 1 := by simpa [Fin.sum_univ_three] using hw₀
  obtain ⟨hw₀0_det, hw₀1_det, hw₀2_det⟩ :=
    cramer_weights_unique (det2_verts_ne_zero T) hwsum3 hP₀_comb'.symm
  have hsome_zero : ∃ i : Fin 3, w₀ i = 0 := by
    by_contra hall; push Not at hall
    apply hP₀_not; refine ⟨w₀, hw₀, fun i ↦ ⟨?_, ?_⟩, hP₀_comb⟩
    · exact lt_of_le_of_ne (hw₀01 i).1 (Ne.symm (hall i))
    · rw [← hw₀]; obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
      exact Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
        (lt_of_le_of_ne (hw₀01 j).1 (Ne.symm (hall j))) (fun k _ _ ↦ (hw₀01 k).1)
  have hpair {a b s : ℝ} {Y Z n : Plane} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (hs : s = dist Y Z) (hn_Z : ⟪n, Z - Y⟫ = 0) (hP₀ : P₀ = a • Y + b • Z) :
      dist P₀ Y + dist P₀ Z = s ∧ ⟪n, P₀ - Y⟫ = 0 := by
    have hsubY : P₀ - Y = b • (Z - Y) := by
      calc P₀ - Y = (a • Y + b • Z) - (a + b) • Y := by rw [hP₀, hab, one_smul]
        _ = b • (Z - Y) := by module
    have hsubZ : P₀ - Z = a • (Y - Z) := by
      calc P₀ - Z = (a • Y + b • Z) - (a + b) • Z := by rw [hP₀, hab, one_smul]
        _ = a • (Y - Z) := by module
    refine ⟨?_, by rw [hsubY, inner_smul_right, hn_Z, mul_zero]⟩
    rw [hs, dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, hsubY, hsubZ, norm_smul,
      norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha, norm_sub_rev Z Y, ← add_mul,
      add_comm b a, hab, one_mul]
  have hn_eq (n : Plane) (s : ℝ) (Y Z : Plane) (hn_def : n = (triSign T / s) • rot90 (Z - Y))
      (Q : Plane) : ⟪n, Q - Y⟫ = (triSign T / s) * det2 (Y - Q) (Z - Q) := by
    rw [hn_def]; simp only [det2, rot90, PiLp.inner_apply, PiLp.smul_apply, PiLp.sub_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; ring
  obtain ⟨⟨hpA_G, hdA_G⟩, ⟨hpB_G, hdB_G⟩, ⟨hpC_G, hdC_G⟩⟩ :=
    distSide_eq_det2_of_mem_interior T (centroidPt_mem_interior T)
  have hA := edgeLog_term_tendsto T (hw₀01 0).1 (sideA_def T) (sideA_pos T)
    (by rw [hn_eq (inNormalA T) (sideA T) (vertB T) (vertC T) rfl, ← hdA_G]; exact hpA_G)
    (hn_eq (inNormalA T) (sideA T) (vertB T) (vertC T) rfl)
    ((div_eq_iff (det2_verts_ne_zero T)).mp hw₀0_det)
    (fun h0 ↦ hpair (hw₀01 1).1 (hw₀01 2).1 (by linarith) (sideA_def T)
      (by rw [hn_eq (inNormalA T) (sideA T) (vertB T) (vertC T) rfl]; simp [det2])
      (by rw [hP₀_comb', h0]; module))
  have hB := edgeLog_term_tendsto T (hw₀01 1).1 (sideB_def T) (sideB_pos T)
    (by rw [hn_eq (inNormalB T) (sideB T) (vertC T) (vertA T) rfl, ← hdB_G]; exact hpB_G)
    (hn_eq (inNormalB T) (sideB T) (vertC T) (vertA T) rfl)
    ((div_eq_iff (det2_verts_ne_zero T)).mp hw₀1_det)
    (fun h0 ↦ hpair (hw₀01 2).1 (hw₀01 0).1 (by linarith) (sideB_def T)
      (by rw [hn_eq (inNormalB T) (sideB T) (vertC T) (vertA T) rfl]; simp [det2])
      (by rw [hP₀_comb', h0]; module))
  have hC := edgeLog_term_tendsto T (hw₀01 2).1 (sideC_def T) (sideC_pos T)
    (by rw [hn_eq (inNormalC T) (sideC T) (vertA T) (vertB T) rfl, ← hdC_G]; exact hpC_G)
    (hn_eq (inNormalC T) (sideC T) (vertA T) (vertB T) rfl)
    ((div_eq_iff (det2_verts_ne_zero T)).mp hw₀2_det)
    (fun h0 ↦ hpair (hw₀01 0).1 (hw₀01 1).1 (by linarith) (sideC_def T)
      (by rw [hn_eq (inNormalC T) (sideC T) (vertA T) (vertB T) rfl]; simp [det2])
      (by rw [hP₀_comb', h0]; module))
  have hterm_or {w s : ℝ} {Y Z n : Plane}
      (h : (w = 0 → Filter.Tendsto (fun t ↦ edgeLog s Y Z (γ t) * ⟪n, v⟫) (𝓝[>] 0) Filter.atTop) ∧
        (w ≠ 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝[>] 0, |edgeLog s Y Z (γ t) * ⟪n, v⟫| ≤ C)) :
      ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), C ≤ edgeLog s Y Z (γ t) * ⟪n, v⟫ := by
    by_cases hw : w = 0
    · exact ⟨0, (h.1 hw).eventually (Filter.eventually_ge_atTop 0)⟩
    · obtain ⟨C, hC⟩ := h.2 hw; exact ⟨-C, hC.mono fun t ht ↦ neg_le_of_abs_le ht⟩
  have hsum_top {f₁ f₂ f₃ : ℝ → ℝ} (h1 : Filter.Tendsto f₁ (𝓝[>] (0 : ℝ)) Filter.atTop)
      (h2 : ∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), C ≤ f₂ t) (h3 : ∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), C ≤ f₃ t) :
      Filter.Tendsto (fun t ↦ f₁ t + f₂ t + f₃ t) (𝓝[>] (0 : ℝ)) Filter.atTop := by
    obtain ⟨C₂, hC₂⟩ := h2; obtain ⟨C₃, hC₃⟩ := h3
    rw [Filter.tendsto_atTop] at h1 ⊢; intro b
    filter_upwards [h1 (b - C₂ - C₃), hC₂, hC₃] with t ht1 ht2 ht3; linarith
  obtain ⟨i₀, hi₀⟩ := hsome_zero
  fin_cases i₀
  · exact hsum_top (hA.1 hi₀) (hterm_or hB) (hterm_or hC)
  · have h := hsum_top (hB.1 hi₀) (hterm_or hA) (hterm_or hC)
    rw [Filter.tendsto_atTop] at h ⊢; intro b; filter_upwards [h b] with t ht; linarith
  · have h := hsum_top (hC.1 hi₀) (hterm_or hA) (hterm_or hB)
    rw [Filter.tendsto_atTop] at h ⊢; intro b; filter_upwards [h b] with t ht; linarith

/-- Section 6 existence: every planar triangle $T$ has an interior point $P \in T$ that
maximizes the average chord length $M_T(P)$ on the interior of $T$. -/
theorem exists_isMaxOn_avgChordLen_interior (T : PlaneTriangle) :
    ∃ P ∈ T.interior, IsMaxOn (avgChordLen T) T.interior P := by
  obtain ⟨P₀, hP₀_cl, hP₀_max⟩ := T.isCompact_closedInterior.exists_isMaxOn
    ⟨centroidPt T, centroidPt_mem_closedInterior T⟩ (continuous_potentialIntegral T).continuousOn
  have hP₀_in : P₀ ∈ T.interior := by
    by_contra hP₀_not
    obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((edgeLog_tendsto_atTop_of_distSide_eq_zero T hP₀_cl hP₀_not).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))))
    set δ' : ℝ := min δ 1; have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
    let G := centroidPt T; let γ : ℝ → Plane := fun t ↦ (1 - t) • P₀ + t • G
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_in : ∀ t ∈ Ioc (0 : ℝ) δ', γ t ∈ T.interior := fun t ht ↦
      convex_comb_mem_interior_of_mem_closedInterior T hP₀_cl ht.1 (ht.2.trans (min_le_right δ 1))
    let ψ : ℝ → ℝ := fun t ↦ potentialIntegral T (γ t)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (G - P₀) t := fun t ↦ by
      have heq : γ = fun s : ℝ ↦ P₀ + s • (G - P₀) := by
        ext s; dsimp only [γ]; rw [sub_smul, smul_sub, one_smul]; abel_nf
      rw [heq]; simpa using ((hasDerivAt_id t).smul_const (G - P₀)).const_add P₀
    have hψ_deriv : ∀ t ∈ Ioc (0 : ℝ) δ',
        HasDerivAt ψ
          (edgeLog (sideA T) (vertB T) (vertC T) (γ t) * ⟪inNormalA T, G - P₀⟫ +
            edgeLog (sideB T) (vertC T) (vertA T) (γ t) * ⟪inNormalB T, G - P₀⟫ +
            edgeLog (sideC T) (vertA T) (vertB T) (γ t) * ⟪inNormalC T, G - P₀⟫) t := fun t ht ↦ by
      have heq : ψ =ᶠ[𝓝 t] fun s ↦ Real.pi * avgChordLen T (γ s) :=
        ((hγ_cont.continuousAt.tendsto).eventually
          ((isOpen_interior_triangle T).mem_nhds (hγ_in t ht))).mono fun s hs ↦
          (pi_mul_avgChordLen_eq_potentialIntegral T (T.interior_subset_closedInterior hs)).symm
      refine ((hasFDerivAt_pi_mul_avgChordLen T (hγ_in t ht)).comp_hasDerivAt t
        (hγ_deriv t)).congr_of_eventuallyEq heq |>.congr_deriv ?_
      simp
    have hψ_mono : StrictMonoOn ψ (Icc 0 δ') := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ')
        ((continuous_potentialIntegral T).comp hγ_cont).continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hψ_deriv t ⟨ht.1, ht.2.le⟩).deriv]
      refine hδ_mem ?_ ht.1
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left δ 1)
    have hlt : ψ 0 < ψ δ' := hψ_mono ⟨le_rfl, hδ'_pos.le⟩ ⟨hδ'_pos.le, le_rfl⟩ hδ'_pos
    have hγ0 : γ 0 = P₀ := by simp [γ]
    dsimp only [ψ] at hlt; rw [hγ0] at hlt
    have hmax_δ' : potentialIntegral T (γ δ') ≤ potentialIntegral T P₀ :=
      hP₀_max (T.interior_subset_closedInterior (hγ_in δ' ⟨hδ'_pos, le_rfl⟩))
    linarith
  refine ⟨P₀, hP₀_in, ?_⟩
  rw [isMaxOn_avgChordLen_iff_isMaxOn_potentialIntegral T hP₀_in]
  exact fun Q hQ ↦ hP₀_max (T.interior_subset_closedInterior hQ)

end MaximumAverageChordPoint

end Papers.arxiv_2609_11370
