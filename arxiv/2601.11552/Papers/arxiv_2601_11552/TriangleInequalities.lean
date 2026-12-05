module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.Defs

import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Fundamental Triangle Inequalities and Geometric Utilities (`arXiv:2601.11552`)

Geometric triangle inequalities and segment-crossing utilities in general real inner-product affine
spaces (without finite-dimensionality assumptions) supporting both the classical and generalized
Fagnano optimization proofs of Triloki Nath and Manohar Choudhary, *Minimal Perimeter Triangle in
Nonconvex Quadrangle: Generalized Fagnano Problem*
(`FNC_Final_Draft.tex`).

## Main declarations

* **Obtuse-angle side comparisons, equality characterization, and segment-crossing reduction**:
  `Papers.arxiv_2601_11552.dist_lt_of_inner_nonpos`, `dist_lt_of_inner_neg`,
  `dist_eq_add_dist_iff_wbtw`, `trianglePerimeter_le_of_wbtw`,
  `trianglePerimeter_lt_of_wbtw_not_wbtw`, `trianglePerimeter_lt_of_wbtw_not_collinear`,
  `exists_wbtw_affine_eq`.
* **Fact 1 (extending sides of an acute triangle)**: `fact_one_extend_side_dist_le`,
  `fact_one_extend_side_dist_lt`.
* **Fact 2 (monotone perimeter under interior/convex-hull point replacement)**:
  `mem_vsub_convexHull_triple_iff`, `fact_two_barycentric_perimeter_le`,
  `fact_two_barycentric_perimeter_lt`, `fact_two_interior_perimeter_le`,
  `fact_two_interior_perimeter_lt`, `fact_two_closedInterior_perimeter_le`,
  `fact_two_closedInterior_perimeter_lt`, `fact_two_triangle_interior_perimeter_lt`,
  `fact_two_wbtw_perimeter_le`, `fact_two_wbtw_perimeter_lt`,
  `fact_two_convexHull_perimeter_le`, `fact_two_convexHull_perimeter_lt`.

## Source correspondence

Formalizes the triangle-inequality prerequisites of
`FNC_Final_Draft.tex` (Section 4):
* Fact 1: `fact_one_extend_side_dist_le`,
  `fact_one_extend_side_dist_lt`.
* Fact 2: `fact_two_interior_perimeter_le`,
  `fact_two_interior_perimeter_lt`, `fact_two_closedInterior_perimeter_le`,
  `fact_two_closedInterior_perimeter_lt`, `fact_two_triangle_interior_perimeter_lt`,
  `fact_two_wbtw_perimeter_le`, `fact_two_wbtw_perimeter_lt`,
  `fact_two_convexHull_perimeter_le`, `fact_two_convexHull_perimeter_lt`.
* Obtuse-angle side inequalities and segment-crossing perimeter bounds used in Cases 3, 5.2, 5.3,
  and 5.4 of Theorem `\label{maintheorem}`: `dist_lt_of_inner_nonpos`, `dist_lt_of_inner_neg`,
  `trianglePerimeter_lt_of_wbtw_not_wbtw`, `trianglePerimeter_lt_of_wbtw_not_collinear`,
  `exists_wbtw_affine_eq`.

## Formalization Notes

See [`README.md#formalization-notes`](../../README.md#formalization-notes) for the proof-step note
on Fact 2 (Section 4,
line 232) and `Witnesses.lean` for `fact2_proof_largest_side_counterexample`.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

section TriangleInequalities

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Obtuse-Angle Side Inequalities and Triangle-Inequality Equality -/

private lemma dist_sq_eq_sub_inner_add_dist_sq (X Y Z : P) :
    dist X Z ^ 2 = dist X Y ^ 2 - 2 * ⟪X -ᵥ Y, Z -ᵥ Y⟫ + dist Z Y ^ 2 := by
  have hsub : X -ᵥ Z = (X -ᵥ Y) - (Z -ᵥ Y) := (vsub_sub_vsub_cancel_right X Z Y).symm
  rw [dist_eq_norm_vsub V X Z, dist_eq_norm_vsub V X Y, dist_eq_norm_vsub V Z Y,
    hsub, norm_sub_sq_real]

/-- If `⟪X -ᵥ Y, Z -ᵥ Y⟫ ≤ 0` and `Z ≠ Y`, then `dist X Y < dist X Z`. -/
theorem dist_lt_of_inner_nonpos {X Y Z : P} (h : ⟪X -ᵥ Y, Z -ᵥ Y⟫ ≤ 0) (hZY : Z ≠ Y) :
    dist X Y < dist X Z := by
  have hpos : 0 < dist Z Y ^ 2 := sq_pos_of_pos (dist_pos.mpr hZY)
  have hsq : dist X Y ^ 2 < dist X Z ^ 2 := by
    rw [dist_sq_eq_sub_inner_add_dist_sq X Y Z]
    linarith
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- If `⟪X -ᵥ Y, Z -ᵥ Y⟫ < 0`, then `dist X Y < dist X Z`. -/
theorem dist_lt_of_inner_neg {X Y Z : P} (h : ⟪X -ᵥ Y, Z -ᵥ Y⟫ < 0) :
    dist X Y < dist X Z := by
  have hZY : Z ≠ Y := by rintro rfl; simp at h
  exact dist_lt_of_inner_nonpos h.le hZY

/-- In a real inner-product affine space, `dist X Z = dist X Y + dist Y Z` holds if and only if
`Y` lies weakly between `X` and `Z`. -/
theorem dist_eq_add_dist_iff_wbtw {X Y Z : P} :
    dist X Z = dist X Y + dist Y Z ↔ Wbtw ℝ X Y Z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.dist_add_dist.symm⟩
  by_cases hXY : X = Y
  · subst hXY; exact wbtw_self_left ℝ X Z
  by_cases hZY : Z = Y
  · subst hZY; exact wbtw_self_right ℝ X Z
  rw [dist_comm Y Z, dist_eq_add_dist_iff_angle_eq_pi hXY hZY, angle_eq_pi_iff_sbtw] at h
  exact h.wbtw

private lemma dist_lt_add_dist_iff_not_wbtw {X Y Z : P} :
    dist X Z < dist X Y + dist Y Z ↔ ¬ Wbtw ℝ X Y Z := by
  rw [← dist_eq_add_dist_iff_wbtw]
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (dist_triangle X Y Z) hne⟩

private lemma dist_lt_add_dist_of_not_collinear {X Y Z : P}
    (h : ¬ Collinear ℝ ({X, Y, Z} : Set P)) :
    dist X Z < dist X Y + dist Y Z :=
  dist_lt_add_dist_iff_not_wbtw.mpr fun hw ↦ h hw.collinear

/-! ### Segment-Crossing and Perimeter Reduction Utilities -/

/-- If `S` lies weakly between `X` and `Z`, then
`trianglePerimeter X Y S ≤ trianglePerimeter X Y Z`. -/
theorem trianglePerimeter_le_of_wbtw {X Y Z S : P} (h : Wbtw ℝ X S Z) :
    trianglePerimeter X Y S ≤ trianglePerimeter X Y Z := by
  have hXZ : dist X Z = dist X S + dist S Z := h.dist_add_dist.symm
  have hYS : dist Y S ≤ dist Y Z + dist Z S := dist_triangle Y Z S
  rw [trianglePerimeter_def, trianglePerimeter_def, dist_comm S X, dist_comm Z X, hXZ]
  linarith [dist_comm Z S]

/-- If `S` lies weakly between `X` and `Z` and `¬ Wbtw ℝ S Z Y`, then
`trianglePerimeter X Y S < trianglePerimeter X Y Z`. -/
theorem trianglePerimeter_lt_of_wbtw_not_wbtw {X Y Z S : P} (hXSZ : Wbtw ℝ X S Z)
    (hSZY : ¬ Wbtw ℝ S Z Y) :
    trianglePerimeter X Y S < trianglePerimeter X Y Z := by
  have hXZ : dist X Z = dist X S + dist S Z := hXSZ.dist_add_dist.symm
  have hYS : dist Y S < dist Y Z + dist Z S := by
    rw [dist_comm Y S, dist_comm Z S, dist_comm Y Z, add_comm]
    exact dist_lt_add_dist_iff_not_wbtw.mpr hSZY
  rw [trianglePerimeter_def, trianglePerimeter_def, dist_comm S X, dist_comm Z X, hXZ]
  linarith [dist_comm Z S]

/-- If `S` lies weakly between `X` and `Z` with `S ≠ Z` and `(X, Y, Z)` are non-collinear, then
`trianglePerimeter X Y S < trianglePerimeter X Y Z`. -/
theorem trianglePerimeter_lt_of_wbtw_not_collinear {X Y Z S : P} (hXSZ : Wbtw ℝ X S Z)
    (hSZ : S ≠ Z) (hcol : ¬ Collinear ℝ ({X, Y, Z} : Set P)) :
    trianglePerimeter X Y S < trianglePerimeter X Y Z := by
  refine trianglePerimeter_lt_of_wbtw_not_wbtw hXSZ fun hSZY ↦ hcol ?_
  have hXmem : X ∈ line[ℝ, S, Z] := by
    rw [Set.pair_comm]
    exact hXSZ.left_mem_affineSpan_of_right_ne hSZ.symm
  have hYmem : Y ∈ line[ℝ, S, Z] := hSZY.right_mem_affineSpan_of_left_ne hSZ
  exact collinear_triple_of_mem_affineSpan_pair hXmem hYmem (right_mem_affineSpan_pair ℝ S Z)

/-- Intermediate-value existence along a segment for a real affine functional: if `f X ≤ c` and
`c ≤ f Z`, there exists `S` weakly between `X` and `Z` with `f S = c`. -/
theorem exists_wbtw_affine_eq (f : P →ᵃ[ℝ] ℝ) {X Z : P} {c : ℝ}
    (hX : f X ≤ c) (hZ : c ≤ f Z) :
    ∃ S : P, Wbtw ℝ X S Z ∧ f S = c := by
  rcases eq_or_lt_of_le (hX.trans hZ) with hXZ | hXZ
  · exact ⟨X, wbtw_self_left ℝ X Z, le_antisymm hX (hXZ ▸ hZ)⟩
  · have hden : 0 < f Z - f X := sub_pos.mpr hXZ
    let t : ℝ := (c - f X) / (f Z - f X)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hX) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hZ (f X))
    refine ⟨AffineMap.lineMap X Z t, ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hden.ne', sub_add_cancel]

/-! ### Fact 1: Extending Two Sides of an Acute Triangle -/

private lemma exists_nonneg_vsub_of_wbtw_ne {A M X : P} (h : Wbtw ℝ A M X) (hAM : A ≠ M) :
    ∃ p : ℝ, 0 ≤ p ∧ X -ᵥ A = (1 + p) • (M -ᵥ A) ∧ (X ≠ M ↔ 0 < p) := by
  obtain ⟨t, ⟨ht0, ht1⟩, hline⟩ := h
  have ht_ne : t ≠ 0 := by
    rintro rfl
    simp only [AffineMap.lineMap_apply_zero] at hline
    exact hAM hline
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 ht_ne.symm
  have hMA : M -ᵥ A = t • (X -ᵥ A) := by
    rw [← hline, AffineMap.lineMap_apply, vadd_vsub]
  have hXA : X -ᵥ A = (1 + (t⁻¹ - 1)) • (M -ᵥ A) := by
    rw [add_sub_cancel, hMA, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  have hp0 : 0 ≤ t⁻¹ - 1 := by linarith [(one_le_inv₀ ht_pos).mpr ht1]
  refine ⟨t⁻¹ - 1, hp0, hXA, ?_⟩
  constructor
  · intro hXM
    refine lt_of_le_of_ne hp0 fun hp ↦ hXM ?_
    apply vsub_left_cancel (p := A)
    rw [hXA, ← hp, add_zero, one_smul]
  · intro hp hXM
    subst hXM
    have hzero : (t⁻¹ - 1) • (X -ᵥ A) = 0 := by
      have h1 := hXA
      rw [add_smul, one_smul, eq_comm, add_eq_left] at h1
      exact h1
    rcases smul_eq_zero.mp hzero with h1 | h2
    · linarith
    · exact hAM (vsub_eq_zero_iff_eq.mp h2).symm

private lemma fact_one_dist_sq_eq {A M N X Y : P} {p q : ℝ}
    (hXp : X -ᵥ A = (1 + p) • (M -ᵥ A)) (hYq : Y -ᵥ A = (1 + q) • (N -ᵥ A)) :
    dist X Y ^ 2 = dist M N ^ 2 +
      2 * (q * ⟪A -ᵥ N, M -ᵥ N⟫ + p * ⟪A -ᵥ M, N -ᵥ M⟫) +
      ‖q • (N -ᵥ A) - p • (M -ᵥ A)‖ ^ 2 := by
  have hYX : Y -ᵥ X = (N -ᵥ M) + (q • (N -ᵥ A) - p • (M -ᵥ A)) := by
    rw [← vsub_sub_vsub_cancel_right Y X A, hYq, hXp,
      show N -ᵥ M = (N -ᵥ A) - (M -ᵥ A) from (vsub_sub_vsub_cancel_right N M A).symm]
    module
  have hinner1 : ⟪N -ᵥ M, N -ᵥ A⟫ = ⟪A -ᵥ N, M -ᵥ N⟫ := by
    rw [← neg_vsub_eq_vsub_rev M N, ← neg_vsub_eq_vsub_rev A N, inner_neg_neg, real_inner_comm]
  have hinner2 : -⟪N -ᵥ M, M -ᵥ A⟫ = ⟪A -ᵥ M, N -ᵥ M⟫ := by
    rw [← neg_vsub_eq_vsub_rev A M, inner_neg_right, neg_neg, real_inner_comm]
  rw [dist_comm X Y, dist_eq_norm_vsub V Y X, dist_comm M N, dist_eq_norm_vsub V N M,
    hYX, norm_add_sq_real, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    hinner1, show q * ⟪A -ᵥ N, M -ᵥ N⟫ - p * ⟪N -ᵥ M, M -ᵥ A⟫ =
      q * ⟪A -ᵥ N, M -ᵥ N⟫ + p * ⟪A -ᵥ M, N -ᵥ M⟫ by rw [← hinner2]; ring]

/-- **Fact 1** (non-strict): extending sides `AM` to `AX` and `AN` to `AY` of an acute triangle
`(A, M, N)` satisfies `dist M N ≤ dist X Y`. -/
theorem fact_one_extend_side_dist_le {A M N X Y : P} (h : IsAcuteTriangle A M N)
    (hX : Wbtw ℝ A M X) (hY : Wbtw ℝ A N Y) :
    dist M N ≤ dist X Y := by
  obtain ⟨p, hp0, hXp, _⟩ := exists_nonneg_vsub_of_wbtw_ne hX h.ne_ab
  obtain ⟨q, hq0, hYq, _⟩ := exists_nonneg_vsub_of_wbtw_ne hY h.ne_ca.symm
  obtain ⟨_, hM_pos, hN_pos⟩ := isAcuteTriangle_iff_inner_pos.mp h
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [fact_one_dist_sq_eq hXp hYq]
  have hterm1 : 0 ≤ q * ⟪A -ᵥ N, M -ᵥ N⟫ + p * ⟪A -ᵥ M, N -ᵥ M⟫ := by positivity
  have hterm2 : 0 ≤ ‖q • (N -ᵥ A) - p • (M -ᵥ A)‖ ^ 2 := sq_nonneg _
  linarith

/-- **Fact 1** (strict): extending sides `AM` to `AX` and `AN` to `AY` of an acute triangle
`(A, M, N)` with `X ≠ M ∨ Y ≠ N` satisfies `dist M N < dist X Y`. -/
theorem fact_one_extend_side_dist_lt {A M N X Y : P} (h : IsAcuteTriangle A M N)
    (hX : Wbtw ℝ A M X) (hY : Wbtw ℝ A N Y) (hne : X ≠ M ∨ Y ≠ N) :
    dist M N < dist X Y := by
  obtain ⟨p, hp0, hXp, hXM⟩ := exists_nonneg_vsub_of_wbtw_ne hX h.ne_ab
  obtain ⟨q, hq0, hYq, hYN⟩ := exists_nonneg_vsub_of_wbtw_ne hY h.ne_ca.symm
  obtain ⟨_, hM_pos, hN_pos⟩ := isAcuteTriangle_iff_inner_pos.mp h
  have hpos : 0 < q * ⟪A -ᵥ N, M -ᵥ N⟫ + p * ⟪A -ᵥ M, N -ᵥ M⟫ := by
    rcases hne with hxm | hyn
    · have hp_pos : 0 < p := hXM.mp hxm
      have h1 : 0 ≤ q * ⟪A -ᵥ N, M -ᵥ N⟫ := mul_nonneg hq0 hN_pos.le
      have h2 : 0 < p * ⟪A -ᵥ M, N -ᵥ M⟫ := mul_pos hp_pos hM_pos
      linarith
    · have hq_pos : 0 < q := hYN.mp hyn
      have h1 : 0 < q * ⟪A -ᵥ N, M -ᵥ N⟫ := mul_pos hq_pos hN_pos
      have h2 : 0 ≤ p * ⟪A -ᵥ M, N -ᵥ M⟫ := mul_nonneg hp0 hM_pos.le
      linarith
  have hsq : dist M N ^ 2 < dist X Y ^ 2 := by
    rw [fact_one_dist_sq_eq hXp hYq]
    linarith [sq_nonneg ‖q • (N -ᵥ A) - p • (M -ᵥ A)‖]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hsq

/-! ### Fact 2: Monotonicity of Perimeter Under Interior Point Replacement -/

/-- A point `E` satisfies `E -ᵥ A ∈ convexHull ℝ ({0, B -ᵥ A, C -ᵥ A} : Set V)` if and only if
`E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A)` for nonnegative weights `wA, wB, wC` summing to `1`. -/
theorem mem_vsub_convexHull_triple_iff {A B C E : P} :
    E -ᵥ A ∈ convexHull ℝ ({(0 : V), B -ᵥ A, C -ᵥ A} : Set V) ↔
      ∃ wA wB wC : ℝ, 0 ≤ wA ∧ 0 ≤ wB ∧ 0 ≤ wC ∧ wA + wB + wC = 1 ∧
        E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A) := by
  constructor
  · intro hE
    let T : Set V :=
      {v : V | ∃ wA wB wC : ℝ, 0 ≤ wA ∧ 0 ≤ wB ∧ 0 ≤ wC ∧ wA + wB + wC = 1 ∧
        v = wB • (B -ᵥ A) + wC • (C -ᵥ A)}
    have hsub : ({(0 : V), B -ᵥ A, C -ᵥ A} : Set V) ⊆ T := by
      intro v hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hconv : Convex ℝ T := by
      rintro u ⟨uA, uB, uC, huA, huB, huC, husum, rfl⟩
        v ⟨vA, vB, vC, hvA, hvB, hvC, hvsum, rfl⟩ a b ha hb hab
      refine ⟨a * uA + b * vA, a * uB + b * vB, a * uC + b * vC,
        add_nonneg (mul_nonneg ha huA) (mul_nonneg hb hvA),
        add_nonneg (mul_nonneg ha huB) (mul_nonneg hb hvB),
        add_nonneg (mul_nonneg ha huC) (mul_nonneg hb hvC), ?_, ?_⟩
      · linear_combination a * husum + b * hvsum + hab
      · module
    exact convexHull_min hsub hconv hE
  · rintro ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩
    refine mem_convexHull_of_exists_fintype ![wA, wB, wC] ![0, B -ᵥ A, C -ᵥ A]
      (fun i ↦ by fin_cases i <;> assumption) ?_ (fun i ↦ by fin_cases i <;> simp) ?_
    · rw [Fin.sum_univ_three]; exact hsum
    · rw [Fin.sum_univ_three]
      simp [hcomb]

private lemma dist_add_dist_le_barycentric {A B C E : P} {wA wB wC : ℝ}
    (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) (hwC : 0 ≤ wC) (hsum : wA + wB + wC = 1)
    (hE : E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A)) :
    dist E B + dist E C ≤ wA * (dist A B + dist A C) + (wB + wC) * dist B C := by
  have hEB_vec : E -ᵥ B = wA • (A -ᵥ B) + wC • (C -ᵥ B) := by
    rw [← vsub_sub_vsub_cancel_right E B A, hE,
      show A -ᵥ B = -(B -ᵥ A) from (neg_vsub_eq_vsub_rev B A).symm,
      show C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) from (vsub_sub_vsub_cancel_right C B A).symm,
      show wB = 1 - wA - wC by linarith]
    module
  have hEC_vec : E -ᵥ C = wA • (A -ᵥ C) + wB • (B -ᵥ C) := by
    rw [← vsub_sub_vsub_cancel_right E C A, hE,
      show A -ᵥ C = -(C -ᵥ A) from (neg_vsub_eq_vsub_rev C A).symm,
      show B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) from (vsub_sub_vsub_cancel_right B C A).symm,
      show wC = 1 - wA - wB by linarith]
    module
  have hEB : dist E B ≤ wA * dist A B + wC * dist B C := by
    rw [dist_eq_norm_vsub V E B, dist_eq_norm_vsub V A B, dist_comm B C, dist_eq_norm_vsub V C B,
      hEB_vec]
    calc
      ‖wA • (A -ᵥ B) + wC • (C -ᵥ B)‖
          ≤ ‖wA • (A -ᵥ B)‖ + ‖wC • (C -ᵥ B)‖ := norm_add_le _ _
      _ = wA * ‖A -ᵥ B‖ + wC * ‖C -ᵥ B‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hwA, Real.norm_of_nonneg hwC]
  have hEC : dist E C ≤ wA * dist A C + wB * dist B C := by
    rw [dist_eq_norm_vsub V E C, dist_eq_norm_vsub V A C, dist_eq_norm_vsub V B C, hEC_vec]
    calc
      ‖wA • (A -ᵥ C) + wB • (B -ᵥ C)‖
          ≤ ‖wA • (A -ᵥ C)‖ + ‖wB • (B -ᵥ C)‖ := norm_add_le _ _
      _ = wA * ‖A -ᵥ C‖ + wB * ‖B -ᵥ C‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hwA, Real.norm_of_nonneg hwB]
  linarith

/-- **Fact 2** (barycentric, non-strict): for any nonnegative barycentric combination `E` of
`(A, B, C)`, `trianglePerimeter E B C ≤ trianglePerimeter A B C`. -/
theorem fact_two_barycentric_perimeter_le {A B C E : P} {wA wB wC : ℝ}
    (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) (hwC : 0 ≤ wC) (hsum : wA + wB + wC = 1)
    (hE : E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A)) :
    trianglePerimeter E B C ≤ trianglePerimeter A B C := by
  have hsum_dist := dist_add_dist_le_barycentric hwA hwB hwC hsum hE
  have htri : dist B C ≤ dist A B + dist A C := by
    rw [dist_comm A B]
    exact dist_triangle B A C
  have hmul : (wB + wC) * dist B C ≤ (wB + wC) * (dist A B + dist A C) :=
    mul_le_mul_of_nonneg_left htri (add_nonneg hwB hwC)
  have hABAC : dist E B + dist E C ≤ dist A B + dist A C := by
    calc
      dist E B + dist E C ≤ wA * (dist A B + dist A C) + (wB + wC) * dist B C := hsum_dist
      _ ≤ wA * (dist A B + dist A C) + (wB + wC) * (dist A B + dist A C) := by linarith
      _ = (wA + wB + wC) * (dist A B + dist A C) := by ring
      _ = dist A B + dist A C := by rw [hsum, one_mul]
  rw [trianglePerimeter_def, trianglePerimeter_def, dist_comm C E, dist_comm C A]
  linarith

/-- **Fact 2** (barycentric, strict): for any nonnegative barycentric combination `E ≠ A` of
non-collinear points `(A, B, C)`, `trianglePerimeter E B C < trianglePerimeter A B C`. -/
theorem fact_two_barycentric_perimeter_lt {A B C E : P} {wA wB wC : ℝ}
    (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) (hwC : 0 ≤ wC) (hsum : wA + wB + wC = 1)
    (hE : E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A))
    (hcol : ¬ Collinear ℝ ({A, B, C} : Set P)) (hEA : E ≠ A) :
    trianglePerimeter E B C < trianglePerimeter A B C := by
  have hsum_dist := dist_add_dist_le_barycentric hwA hwB hwC hsum hE
  have hwBC_pos : 0 < wB + wC := by
    refine lt_of_le_of_ne (add_nonneg hwB hwC) fun hzero ↦ hEA ?_
    have hwB0 : wB = 0 := by linarith
    have hwC0 : wC = 0 := by linarith
    apply vsub_left_cancel (p := A)
    simp [hE, hwB0, hwC0]
  have htri : dist B C < dist A B + dist A C := by
    rw [dist_comm A B]
    refine dist_lt_add_dist_of_not_collinear ?_
    rw [show ({B, A, C} : Set P) = {A, B, C} from Set.insert_comm B A {C}]
    exact hcol
  have hmul : (wB + wC) * dist B C < (wB + wC) * (dist A B + dist A C) :=
    mul_lt_mul_of_pos_left htri hwBC_pos
  have hABAC : dist E B + dist E C < dist A B + dist A C := by
    calc
      dist E B + dist E C ≤ wA * (dist A B + dist A C) + (wB + wC) * dist B C := hsum_dist
      _ < wA * (dist A B + dist A C) + (wB + wC) * (dist A B + dist A C) := by linarith
      _ = (wA + wB + wC) * (dist A B + dist A C) := by ring
      _ = dist A B + dist A C := by rw [hsum, one_mul]
  rw [trianglePerimeter_def, trianglePerimeter_def, dist_comm C E, dist_comm C A]
  linarith

/-- **Fact 2** (affine convex hull, non-strict): if `E` lies in the convex hull of `{A, B, C}`
(expressed in the tangent vector space at `A`), then
`trianglePerimeter E B C ≤ trianglePerimeter A B C`. -/
theorem fact_two_interior_perimeter_le {A B C E : P}
    (hE : E -ᵥ A ∈ convexHull ℝ ({(0 : V), B -ᵥ A, C -ᵥ A} : Set V)) :
    trianglePerimeter E B C ≤ trianglePerimeter A B C := by
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩ := mem_vsub_convexHull_triple_iff.mp hE
  exact fact_two_barycentric_perimeter_le hwA hwB hwC hsum hcomb

/-- **Fact 2** (affine convex hull, strict): if `E ≠ A` lies in the convex hull of
non-collinear points `{A, B, C}`, then `trianglePerimeter E B C < trianglePerimeter A B C`. -/
theorem fact_two_interior_perimeter_lt {A B C E : P}
    (hE : E -ᵥ A ∈ convexHull ℝ ({(0 : V), B -ᵥ A, C -ᵥ A} : Set V))
    (hcol : ¬ Collinear ℝ ({A, B, C} : Set P)) (hEA : E ≠ A) :
    trianglePerimeter E B C < trianglePerimeter A B C := by
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩ := mem_vsub_convexHull_triple_iff.mp hE
  exact fact_two_barycentric_perimeter_lt hwA hwB hwC hsum hcomb hcol hEA

private lemma exists_barycentric_of_mem_closedInterior {A B C E : P}
    {h : AffineIndependent ℝ ![A, B, C]} (hE : E ∈ (triangleOfPoints h).closedInterior) :
    ∃ wA wB wC : ℝ, 0 ≤ wA ∧ 0 ≤ wB ∧ 0 ≤ wC ∧ wA + wB + wC = 1 ∧
      E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A) := by
  obtain ⟨w, hwsum, hwIcc, hcomb⟩ := hE
  refine ⟨w 0, w 1, w 2, (hwIcc 0).1, (hwIcc 1).1, (hwIcc 2).1, ?_, ?_⟩
  · rw [Fin.sum_univ_three] at hwsum; exact hwsum
  · rw [← hcomb, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwsum A,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp

/-- **Fact 2** (simplex closed interior, non-strict): if `E ∈ (triangleOfPoints h).closedInterior`,
then `trianglePerimeter E B C ≤ trianglePerimeter A B C`. -/
theorem fact_two_closedInterior_perimeter_le {A B C E : P}
    {h : AffineIndependent ℝ ![A, B, C]} (hE : E ∈ (triangleOfPoints h).closedInterior) :
    trianglePerimeter E B C ≤ trianglePerimeter A B C := by
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩ := exists_barycentric_of_mem_closedInterior hE
  exact fact_two_barycentric_perimeter_le hwA hwB hwC hsum hcomb

/-- **Fact 2** (simplex closed interior, strict): if `E ∈ (triangleOfPoints h).closedInterior` and
`E ≠ A`, then `trianglePerimeter E B C < trianglePerimeter A B C`. -/
theorem fact_two_closedInterior_perimeter_lt {A B C E : P}
    {h : AffineIndependent ℝ ![A, B, C]} (hE : E ∈ (triangleOfPoints h).closedInterior)
    (hEA : E ≠ A) :
    trianglePerimeter E B C < trianglePerimeter A B C := by
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩ := exists_barycentric_of_mem_closedInterior hE
  exact fact_two_barycentric_perimeter_lt hwA hwB hwC hsum hcomb
    ((affineIndependent_iff_not_collinear_set (k := ℝ)).mp h) hEA

/-- **Fact 2** (simplex open interior): if `E ∈ (triangleOfPoints h).interior`, then
`trianglePerimeter E B C < trianglePerimeter A B C`. -/
theorem fact_two_triangle_interior_perimeter_lt {A B C E : P}
    {h : AffineIndependent ℝ ![A, B, C]} (hE : E ∈ (triangleOfPoints h).interior) :
    trianglePerimeter E B C < trianglePerimeter A B C := by
  have hEA : E ≠ A := by
    rintro rfl
    exact (triangleOfPoints h).point_notMem_interior 0 (by simpa using hE)
  exact fact_two_closedInterior_perimeter_lt
    ((triangleOfPoints h).interior_subset_closedInterior hE) hEA

private lemma exists_barycentric_of_wbtw {A B C M E : P}
    (hBMC : Wbtw ℝ B M C) (hAEM : Wbtw ℝ A E M) :
    ∃ wA wB wC : ℝ, 0 ≤ wA ∧ 0 ≤ wB ∧ 0 ≤ wC ∧ wA + wB + wC = 1 ∧
      E -ᵥ A = wB • (B -ᵥ A) + wC • (C -ᵥ A) := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hBMC
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hAEM
  refine ⟨1 - s, s * (1 - t), s * t, sub_nonneg.mpr hs1, mul_nonneg hs0 (sub_nonneg.mpr ht1),
    mul_nonneg hs0 ht0, by ring, ?_⟩
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right C B A]
  module

/-- **Fact 2** (ray-segment form, non-strict): if `Wbtw ℝ B M C` and `Wbtw ℝ A E M`, then
`trianglePerimeter E B C ≤ trianglePerimeter A B C`. -/
theorem fact_two_wbtw_perimeter_le {A B C M E : P}
    (hBMC : Wbtw ℝ B M C) (hAEM : Wbtw ℝ A E M) :
    trianglePerimeter E B C ≤ trianglePerimeter A B C := by
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩ := exists_barycentric_of_wbtw hBMC hAEM
  exact fact_two_barycentric_perimeter_le hwA hwB hwC hsum hcomb

/-- **Fact 2** (ray-segment form, strict): if `Wbtw ℝ B M C`, `Wbtw ℝ A E M`,
`¬ Collinear ℝ ({A, B, C} : Set P)`, and `E ≠ A`, then
`trianglePerimeter E B C < trianglePerimeter A B C`. -/
theorem fact_two_wbtw_perimeter_lt {A B C M E : P}
    (hBMC : Wbtw ℝ B M C) (hAEM : Wbtw ℝ A E M)
    (hcol : ¬ Collinear ℝ ({A, B, C} : Set P)) (hEA : E ≠ A) :
    trianglePerimeter E B C < trianglePerimeter A B C := by
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩ := exists_barycentric_of_wbtw hBMC hAEM
  exact fact_two_barycentric_perimeter_lt hwA hwB hwC hsum hcomb hcol hEA

end TriangleInequalities

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma vsub_mem_convexHull_of_mem_convexHull {A B C E : V}
    (hE : E ∈ convexHull ℝ ({A, B, C} : Set V)) :
    E -ᵥ A ∈ convexHull ℝ ({(0 : V), B -ᵥ A, C -ᵥ A} : Set V) := by
  let f : V →ᵃ[ℝ] V := AffineEquiv.constVAdd ℝ V (-A)
  have himg : f '' ({A, B, C} : Set V) = {(0 : V), B -ᵥ A, C -ᵥ A} := by
    simp [Set.image_insert_eq, f, vsub_eq_sub, sub_eq_add_neg, add_comm]
  rw [← himg, ← AffineMap.image_convexHull]
  exact ⟨E, hE, by simp [f, vsub_eq_sub, sub_eq_add_neg, add_comm]⟩

/-- **Fact 2** (vector-space convex hull, non-strict): if `E ∈ convexHull ℝ ({A, B, C} : Set V)`,
then `trianglePerimeter E B C ≤ trianglePerimeter A B C`. -/
theorem fact_two_convexHull_perimeter_le {A B C E : V}
    (hE : E ∈ convexHull ℝ ({A, B, C} : Set V)) :
    trianglePerimeter E B C ≤ trianglePerimeter A B C :=
  fact_two_interior_perimeter_le (vsub_mem_convexHull_of_mem_convexHull hE)

/-- **Fact 2** (vector-space convex hull, strict): if `E ∈ convexHull ℝ ({A, B, C} : Set V)`,
`¬ Collinear ℝ ({A, B, C} : Set V)`, and `E ≠ A`, then
`trianglePerimeter E B C < trianglePerimeter A B C`. -/
theorem fact_two_convexHull_perimeter_lt {A B C E : V}
    (hE : E ∈ convexHull ℝ ({A, B, C} : Set V))
    (hcol : ¬ Collinear ℝ ({A, B, C} : Set V)) (hEA : E ≠ A) :
    trianglePerimeter E B C < trianglePerimeter A B C :=
  fact_two_interior_perimeter_lt (vsub_mem_convexHull_of_mem_convexHull hE) hcol hEA

end VectorSpace

end Papers.arxiv_2601_11552
