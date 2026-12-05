/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Hu and Yumo Liu,
   "A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles",
   arXiv:2609.00583 (v1), https://arxiv.org/abs/2609.00583.
   Original paper copyright (c) 2026 Gary Hu and Yumo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_00583.Parallelogram
public import Papers.arxiv_2609_00583.VoronoiTiling

/-!
# The Hu--Liu 21-Coloring and Unit-Product Parallelogram Avoidance (`arXiv:2609.00583v1`)

This module constructs under standard Lean axioms (`arXiv:2609.00583v1`, Sections 1--2) the
Hu--Liu $21$-coloring of $\mathbb{C}$ and $\mathbb{R}^2$, proves the separation lemma for the
scaled sublattice translates $\frac{5}{6}(\alpha L + 4H_0)$ against the circle $|w| = 2$, and
deduces the absence of monochromatic parallelograms of unit adjacent side-length product (and
hence monochromatic unit-area or prescribed-area rectangles).

## Main declarations

* `Papers.arxiv_2609_00583.huLiuColorClass`,
  `Papers.arxiv_2609_00583.huLiuComplexColoring`,
  `Papers.arxiv_2609_00583.iUnion_huLiuColorClass`,
  `Papers.arxiv_2609_00583.pairwise_disjoint_huLiuColorClass`,
  `Papers.arxiv_2609_00583.huLiuPlaneColoring`,
  `Papers.arxiv_2609_00583.huLiuPlaneColorClass`:
  the $21$-coloring of $\mathbb{C}$ and its pullback to `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2609_00583.scaled_four_voronoi_subset_ball_two`,
  `Papers.arxiv_2609_00583.infDist_huLiuAlpha_four_voronoi`,
  `Papers.arxiv_2609_00583.infDist_mul_four_voronoi_of_norm_eq_one`,
  `Papers.arxiv_2609_00583.five_div_two_le_infDist_mul_four_voronoi`,
  `Papers.arxiv_2609_00583.twenty_five_div_twelve_le_infDist_zero_scaled`,
  `Papers.arxiv_2609_00583.disjoint_scaled_alphaSublattice_add_four_voronoi_sphere_two`,
  `Papers.arxiv_2609_00583.disjoint_scaled_huLiuAlpha_smul_add_four_voronoi_sphere_two`:
  metric separation of $\frac{5}{6}(\alpha L + 4H_0)$ from the circle $|w| = 2$.
* `Papers.arxiv_2609_00583.altSqSum_mem_of_isMonochromaticQuad_huLiuComplexColoring`,
  `Papers.arxiv_2609_00583.not_isMonochromaticQuad_huLiuComplexColoring`,
  `Papers.arxiv_2609_00583.not_isMonochromaticQuad_huLiuPlaneColoring`,
  `Papers.arxiv_2609_00583.exists_twentyOne_coloring_plane_no_unit_product_parallelogram`,
  `Papers.arxiv_2609_00583.exists_twentyOne_partition_plane_no_unit_product_parallelogram`,
  `Papers.arxiv_2609_00583.not_isMonochromaticQuad_huLiuPlaneColoring_of_unit_area_rectangle`,
  `Papers.arxiv_2609_00583.exists_twentyOne_coloring_plane_no_unit_area_rectangle`,
  `Papers.arxiv_2609_00583.exists_twentyOne_coloring_plane_no_area_rectangle`:
  absence of monochromatic unit-product parallelograms and prescribed-area rectangles.

## Source correspondence

* `main.tex` (`arXiv:2609.00583v1`):
  - Introduction (`\label{thm:main}`, lines 45, 47--52):
    `Papers.arxiv_2609_00583.exists_twentyOne_coloring_plane_no_unit_product_parallelogram`,
    `Papers.arxiv_2609_00583.exists_twentyOne_partition_plane_no_unit_product_parallelogram`,
    `Papers.arxiv_2609_00583.not_isMonochromaticQuad_huLiuPlaneColoring_of_unit_area_rectangle`,
    `Papers.arxiv_2609_00583.exists_twentyOne_coloring_plane_no_unit_area_rectangle`,
    `Papers.arxiv_2609_00583.exists_twentyOne_coloring_plane_no_area_rectangle`.
  - Section 2 (lines 68--73): `Papers.arxiv_2609_00583.huLiuColorClass`,
    `Papers.arxiv_2609_00583.iUnion_huLiuColorClass`,
    `Papers.arxiv_2609_00583.pairwise_disjoint_huLiuColorClass`,
    `Papers.arxiv_2609_00583.huLiuComplexColoring`,
    `Papers.arxiv_2609_00583.huLiuPlaneColoring`,
    `Papers.arxiv_2609_00583.huLiuPlaneColorClass`.
  - Section 2 (`\label{lem:separation}`, lines 77--90):
    `Papers.arxiv_2609_00583.scaled_four_voronoi_subset_ball_two`,
    `Papers.arxiv_2609_00583.infDist_huLiuAlpha_four_voronoi`,
    `Papers.arxiv_2609_00583.infDist_mul_four_voronoi_of_norm_eq_one`,
    `Papers.arxiv_2609_00583.five_div_two_le_infDist_mul_four_voronoi`,
    `Papers.arxiv_2609_00583.twenty_five_div_twelve_le_infDist_zero_scaled`,
    `Papers.arxiv_2609_00583.disjoint_scaled_alphaSublattice_add_four_voronoi_sphere_two`,
    `Papers.arxiv_2609_00583.disjoint_scaled_huLiuAlpha_smul_add_four_voronoi_sphere_two`.
  - Section 2 (proof of `\label{thm:main}`, lines 92--95):
    `Papers.arxiv_2609_00583.altSqSum_mem_of_isMonochromaticQuad_huLiuComplexColoring`,
    `Papers.arxiv_2609_00583.not_isMonochromaticQuad_huLiuComplexColoring`,
    `Papers.arxiv_2609_00583.not_isMonochromaticQuad_huLiuPlaneColoring`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Function

namespace Papers.arxiv_2609_00583

/-! ### The Hu--Liu 21-coloring on `ℂ` -/

/-- The `j`-th color class of the Hu--Liu $21$-coloring on $\mathbb{C}$: points `z` whose square
`z ^ 2` falls in a $(5/6)$-scaled translate of `halfOpenVoronoiCell` at `p + q * sixthRoot` with
`(p - 4 * q) % 21 = j`. -/
noncomputable def huLiuColorClass (j : Fin 21) : Set ℂ :=
  {z : ℂ | ∃ p q : ℤ, (p - 4 * q) % 21 = (j.val : ℤ) ∧
    z ^ 2 ∈ (5 / 6 : ℝ) • (((p : ℂ) + (q : ℂ) * sixthRoot) +ᵥ halfOpenVoronoiCell)}

/-- Definitional unfolding of `huLiuColorClass`. -/
theorem huLiuColorClass_def (j : Fin 21) :
    huLiuColorClass j =
      {z : ℂ | ∃ p q : ℤ, (p - 4 * q) % 21 = (j.val : ℤ) ∧
        z ^ 2 ∈ (5 / 6 : ℝ) • (((p : ℂ) + (q : ℂ) * sixthRoot) +ᵥ halfOpenVoronoiCell)} :=
  rfl

/-- The $21$ color classes `huLiuColorClass` cover $\mathbb{C}$. -/
theorem iUnion_huLiuColorClass : (⋃ j : Fin 21, huLiuColorClass j) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨pq, hpq, -⟩ := existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)
  have hnonneg : 0 ≤ (pq.1 - 4 * pq.2) % 21 := Int.emod_nonneg _ (by omega)
  have hlt : (pq.1 - 4 * pq.2) % 21 < 21 := Int.emod_lt_of_pos _ (by omega)
  refine ⟨⟨((pq.1 - 4 * pq.2) % 21).toNat, by omega⟩, ?_⟩
  rw [huLiuColorClass_def]
  exact ⟨pq.1, pq.2, by simp [Int.toNat_of_nonneg hnonneg], hpq⟩

/-- Distinct color classes of `huLiuColorClass` are pairwise disjoint. -/
theorem pairwise_disjoint_huLiuColorClass : Pairwise (Disjoint on huLiuColorClass) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [huLiuColorClass_def] at hz₁ hz₂
  rcases hz₁ with ⟨p₁, q₁, hmod₁, hcell₁⟩
  rcases hz₂ with ⟨p₂, q₂, hmod₂, hcell₂⟩
  obtain ⟨pq₀, _, huniq⟩ := existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)
  have h1 := huniq (p₁, q₁) hcell₁
  have h2 := huniq (p₂, q₂) hcell₂
  obtain ⟨hp, hq⟩ := Prod.mk.inj (h1.trans h2.symm)
  have hval : (j₁.val : ℤ) = (j₂.val : ℤ) := by
    rw [← hmod₁, ← hmod₂, hp, hq]
  exact hne (Fin.ext (Int.natCast_inj.mp hval))

/-- The Hu--Liu $21$-coloring function `ℂ → Fin 21`, assigning to `z` the residue `(p - 4 * q) % 21`
of the unique scaled half-open Voronoi cell containing `z ^ 2`. -/
noncomputable def huLiuComplexColoring (z : ℂ) : Fin 21 :=
  let pq := (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose
  ⟨((pq.1 - 4 * pq.2) % 21).toNat, by
    have hnonneg : 0 ≤ (pq.1 - 4 * pq.2) % 21 := Int.emod_nonneg _ (by omega)
    have hlt : (pq.1 - 4 * pq.2) % 21 < 21 := Int.emod_lt_of_pos _ (by omega)
    exact (Int.toNat_lt hnonneg).mpr hlt⟩

/-- Definitional unfolding of `huLiuComplexColoring`. -/
theorem huLiuComplexColoring_def (z : ℂ) :
    huLiuComplexColoring z =
      let pq := (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose
      ⟨((pq.1 - 4 * pq.2) % 21).toNat, by
        have hnonneg : 0 ≤ (pq.1 - 4 * pq.2) % 21 := Int.emod_nonneg _ (by omega)
        have hlt : (pq.1 - 4 * pq.2) % 21 < 21 := Int.emod_lt_of_pos _ (by omega)
        exact (Int.toNat_lt hnonneg).mpr hlt⟩ :=
  rfl

@[simp, grind =]
theorem mem_huLiuColorClass_iff {j : Fin 21} {z : ℂ} :
    z ∈ huLiuColorClass j ↔ huLiuComplexColoring z = j := by
  set pq := (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose
  have hpq : z ^ 2 ∈
      (5 / 6 : ℝ) • (((pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot) +ᵥ halfOpenVoronoiCell) :=
    (existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)).exists.choose_spec
  have hnonneg : 0 ≤ (pq.1 - 4 * pq.2) % 21 := Int.emod_nonneg _ (by omega)
  have hval_eq : ((huLiuComplexColoring z).val : ℤ) = (pq.1 - 4 * pq.2) % 21 :=
    Int.toNat_of_nonneg hnonneg
  constructor
  · intro hz
    rw [huLiuColorClass_def] at hz
    rcases hz with ⟨p, q, hmod, hcell⟩
    obtain ⟨pq₀, _, huniq⟩ := existsUnique_scaled_vadd_halfOpenVoronoiCell (z ^ 2)
    have h1 := huniq (p, q) hcell
    have h2 := huniq pq hpq
    have hp : p = pq.1 := congr_arg Prod.fst (h1.trans h2.symm)
    have hq : q = pq.2 := congr_arg Prod.snd (h1.trans h2.symm)
    have hj_val : ((huLiuComplexColoring z).val : ℤ) = (j.val : ℤ) := by
      rw [hval_eq, ← hp, ← hq, hmod]
    exact Fin.ext (Int.natCast_inj.mp hj_val)
  · intro hj
    rw [huLiuColorClass_def]
    refine ⟨pq.1, pq.2, ?_, hpq⟩
    rw [← hval_eq, hj]

/-- Each color class `huLiuColorClass j` is the fiber `huLiuComplexColoring ⁻¹' {j}`. -/
theorem huLiuColorClass_eq_preimage (j : Fin 21) :
    huLiuColorClass j = huLiuComplexColoring ⁻¹' {j} := by
  ext z
  simp

/-! ### Separation lemma -/

/-- The central scaled hexagon $\frac{5}{6}(4H_0)$ lies inside the open disk $|w| < 2$. -/
theorem scaled_four_voronoi_subset_ball_two :
    (5 / 6 : ℝ) • ((4 : ℝ) • triangularVoronoiCell) ⊆ Metric.ball (0 : ℂ) 2 := by
  intro w hw
  rcases Set.mem_smul_set.mp hw with ⟨v, hv, rfl⟩
  rcases Set.mem_smul_set.mp hv with ⟨z, hz, rfl⟩
  have hnorm_z : ‖z‖ ≤ 1 / Real.sqrt 3 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using triangularVoronoiCell_subset_closedBall hz
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hsq : (5 : ℝ) < 3 * Real.sqrt 3 := by
    have hsq27 : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg z]
  have hbound : (10 / 3 : ℝ) * (1 / Real.sqrt 3) < 2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hdist : dist ((5 / 6 : ℝ) • ((4 : ℝ) • z)) 0 = (10 / 3 : ℝ) * ‖z‖ := by
    rw [dist_zero_right, smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [Metric.mem_ball, hdist]
  exact (mul_le_mul_of_nonneg_left hnorm_z (by norm_num)).trans_lt hbound

/-- The Euclidean distance from `huLiuAlpha` to $4 H_0$ is exactly $5 / 2$. -/
theorem infDist_huLiuAlpha_four_voronoi :
    Metric.infDist huLiuAlpha ((4 : ℝ) • triangularVoronoiCell) = 5 / 2 := by
  have hne : ((4 : ℝ) • triangularVoronoiCell).Nonempty :=
    ⟨0, Set.mem_smul_set.mpr ⟨0, zero_mem_triangularVoronoiCell, smul_zero _⟩⟩
  refine le_antisymm ?_ ?_
  · let w₀ : ℂ := ((3 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * sixthRoot
    have hw₀_mem : w₀ ∈ (4 : ℝ) • triangularVoronoiCell := by
      rw [mem_four_smul_triangularVoronoiCell_coord_iff]
      norm_num
    have hw₀_eq : w₀ = 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
      dsimp only [w₀]
      rw [sixthRoot_eq]
      push_cast
      ring
    have hdist : dist huLiuAlpha w₀ = 5 / 2 := by
      rw [dist_eq_norm, huLiuAlpha_def, sixthRoot_eq, hw₀_eq]
      have hsub :
          (4 + (1 / 2 + (Real.sqrt 3 / 2) * Complex.I)) -
            (2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I) = ((5 / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsub, Complex.norm_of_nonneg (by norm_num)]
    exact (Metric.infDist_le_dist_of_mem hw₀_mem).trans_eq hdist
  · rw [Metric.le_infDist hne]
    intro w hw
    rcases Set.mem_smul_set.mp hw with ⟨z, hz, rfl⟩
    have hdist01 : dist z 0 ≤ dist z 1 :=
      mem_triangularVoronoiCell_iff.mp hz 1 one_mem_triangularLattice
    have hsq : dist z 0 ^ 2 ≤ dist z 1 ^ 2 := pow_le_pow_left₀ dist_nonneg hdist01 2
    have hsq0 : dist z 0 ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [dist_zero_right, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq1 : dist z 1 ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      ring
    have hzre : z.re ≤ 1 / 2 := by linarith
    have hwre : ((4 : ℝ) • z).re ≤ 2 := by
      rw [Complex.real_smul]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    have hre : 5 / 2 ≤ (huLiuAlpha - (4 : ℝ) • z).re := by
      rw [Complex.sub_re, huLiuAlpha_re]
      linarith
    calc
      5 / 2 ≤ |(huLiuAlpha - (4 : ℝ) • z).re| := hre.trans (le_abs_self _)
      _ ≤ ‖huLiuAlpha - (4 : ℝ) • z‖ := Complex.abs_re_le_norm _
      _ = dist huLiuAlpha ((4 : ℝ) • z) := (dist_eq_norm _ _).symm

/-- For every unit element $h \in L$ ($\|h\| = 1$), the distance from `huLiuAlpha * h` to $4 H_0$ is
$5 / 2$. -/
theorem infDist_mul_four_voronoi_of_norm_eq_one {h : ℂ}
    (hh : h ∈ triangularLattice) (hnorm : ‖h‖ = 1) :
    Metric.infDist (huLiuAlpha * h) ((4 : ℝ) • triangularVoronoiCell) = 5 / 2 := by
  have hiso : Isometry (fun z : ℂ ↦ h * z) := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hnorm, one_mul]
  have himg : (fun z : ℂ ↦ h * z) '' ((4 : ℝ) • triangularVoronoiCell) =
      (4 : ℝ) • triangularVoronoiCell := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
      refine Set.mem_smul_set.mpr ⟨h * u,
        (mul_mem_triangularVoronoiCell_iff_of_norm_eq_one hh hnorm).mpr hu, ?_⟩
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    · intro hx
      rcases Set.mem_smul_set.mp hx with ⟨u, hu, rfl⟩
      have hne : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
      have hinv : h⁻¹ * u ∈ triangularVoronoiCell := by
        rw [← mul_mem_triangularVoronoiCell_iff_of_norm_eq_one hh hnorm]
        simpa [← mul_assoc, mul_inv_cancel₀ hne] using hu
      refine ⟨(4 : ℝ) • (h⁻¹ * u), Set.mem_smul_set.mpr ⟨h⁻¹ * u, hinv, rfl⟩, ?_⟩
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      calc
        h * ((4 : ℂ) * (h⁻¹ * u)) = 4 * ((h * h⁻¹) * u) := by ring
        _ = 4 * u := by rw [mul_inv_cancel₀ hne, one_mul]
  calc
    Metric.infDist (huLiuAlpha * h) ((4 : ℝ) • triangularVoronoiCell)
        = Metric.infDist (h * huLiuAlpha)
            ((fun z : ℂ ↦ h * z) '' ((4 : ℝ) • triangularVoronoiCell)) := by
          rw [mul_comm, himg]
    _ = Metric.infDist huLiuAlpha ((4 : ℝ) • triangularVoronoiCell) := Metric.infDist_image hiso
    _ = 5 / 2 := infDist_huLiuAlpha_four_voronoi

private lemma five_div_two_lt_infDist_mul_four_voronoi_of_sqrt_three_le {h : ℂ}
    (hh : Real.sqrt 3 ≤ ‖h‖) :
    5 / 2 < Metric.infDist (huLiuAlpha * h) ((4 : ℝ) • triangularVoronoiCell) := by
  have hne : ((4 : ℝ) • triangularVoronoiCell).Nonempty :=
    ⟨0, Set.mem_smul_set.mpr ⟨0, zero_mem_triangularVoronoiCell, smul_zero _⟩⟩
  have h7 : 7 < Real.sqrt 63 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : 3 / 2 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4div : 4 / Real.sqrt 3 < 8 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgap : 5 / 2 < Real.sqrt 63 - 4 / Real.sqrt 3 := by linarith
  have hle : Real.sqrt 63 - 4 / Real.sqrt 3 ≤
      Metric.infDist (huLiuAlpha * h) ((4 : ℝ) • triangularVoronoiCell) := by
    rw [Metric.le_infDist hne]
    intro w hw
    rcases Set.mem_smul_set.mp hw with ⟨z, hz, rfl⟩
    have hnorm_z : ‖z‖ ≤ 1 / Real.sqrt 3 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        triangularVoronoiCell_subset_closedBall hz
    have hnorm_w : ‖(4 : ℝ) • z‖ ≤ 4 / Real.sqrt 3 := by
      calc
        ‖(4 : ℝ) • z‖ = 4 * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 4 * (1 / Real.sqrt 3) := mul_le_mul_of_nonneg_left hnorm_z (by norm_num)
        _ = 4 / Real.sqrt 3 := by ring
    have hnorm_ah : Real.sqrt 63 ≤ ‖huLiuAlpha * h‖ := by
      rw [norm_mul, norm_huLiuAlpha]
      have hmul : Real.sqrt 21 * Real.sqrt 3 = Real.sqrt 63 := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      calc
        Real.sqrt 63 = Real.sqrt 21 * Real.sqrt 3 := hmul.symm
        _ ≤ Real.sqrt 21 * ‖h‖ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
    have hrev : ‖huLiuAlpha * h‖ - ‖(4 : ℝ) • z‖ ≤ dist (huLiuAlpha * h) ((4 : ℝ) • z) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith
  exact hgap.trans_le hle

/-- Every nonzero element $h \in L$ satisfies $5 / 2 \le d(\alpha h, 4H_0)$. -/
theorem five_div_two_le_infDist_mul_four_voronoi {h : ℂ}
    (hh : h ∈ triangularLattice) (hne : h ≠ 0) :
    5 / 2 ≤ Metric.infDist (huLiuAlpha * h) ((4 : ℝ) • triangularVoronoiCell) := by
  rcases norm_eq_one_or_sqrt_three_le_of_mem_triangularLattice hh hne with h1 | h3
  · exact (infDist_mul_four_voronoi_of_norm_eq_one hh h1).ge
  · exact (five_div_two_lt_infDist_mul_four_voronoi_of_sqrt_three_le h3).le

/-- Every nonzero element $h \in L$ satisfies $25 / 12 \le d(0, \frac{5}{6}(\alpha h + 4H_0))$. -/
theorem twenty_five_div_twelve_le_infDist_zero_scaled {h : ℂ}
    (hh : h ∈ triangularLattice) (hne : h ≠ 0) :
    25 / 12 ≤ Metric.infDist (0 : ℂ)
      ((5 / 6 : ℝ) • ((huLiuAlpha * h) +ᵥ ((4 : ℝ) • triangularVoronoiCell))) := by
  have hne_set :
      ((5 / 6 : ℝ) • ((huLiuAlpha * h) +ᵥ ((4 : ℝ) • triangularVoronoiCell))).Nonempty := by
    refine ⟨(5 / 6 : ℝ) • (huLiuAlpha * h + 0), Set.mem_smul_set.mpr ⟨huLiuAlpha * h + 0, ?_, rfl⟩⟩
    exact Set.mem_vadd_set.mpr ⟨0, Set.mem_smul_set.mpr ⟨0, zero_mem_triangularVoronoiCell,
      smul_zero _⟩, rfl⟩
  rw [Metric.le_infDist hne_set]
  intro y hy
  rcases Set.mem_smul_set.mp hy with ⟨u, hu, rfl⟩
  rcases Set.mem_vadd_set.mp hu with ⟨w, hw, rfl⟩
  rcases Set.mem_smul_set.mp hw with ⟨z, hz, rfl⟩
  have hneg : (4 : ℝ) • (-z) ∈ (4 : ℝ) • triangularVoronoiCell :=
    Set.mem_smul_set.mpr ⟨-z, neg_mem_triangularVoronoiCell_iff.mpr hz, rfl⟩
  have hdist_neg : 5 / 2 ≤ dist (huLiuAlpha * h) ((4 : ℝ) • (-z)) :=
    (five_div_two_le_infDist_mul_four_voronoi hh hne).trans (Metric.infDist_le_dist_of_mem hneg)
  have hdist_eq : dist (0 : ℂ) ((5 / 6 : ℝ) • (huLiuAlpha * h +ᵥ (4 : ℝ) • z)) =
      (5 / 6 : ℝ) * dist (huLiuAlpha * h) ((4 : ℝ) • (-z)) := by
    rw [dist_zero_left, dist_eq_norm, norm_smul, Real.norm_of_nonneg (by norm_num), vadd_eq_add]
    congr 1
    simp only [smul_neg]
    rw [sub_neg_eq_add]
  rw [hdist_eq]
  linarith

/-- Separation of $\frac{5}{6}(\alpha L + 4H_0)$ from the circle $|w| = 2$. -/
theorem disjoint_scaled_alphaSublattice_add_four_voronoi_sphere_two :
    Disjoint ((5 / 6 : ℝ) • ((alphaSublattice : Set ℂ) + (4 : ℝ) • triangularVoronoiCell))
      (Metric.sphere (0 : ℂ) 2) := by
  rw [Set.disjoint_left]
  intro w hw hsphere
  rw [Metric.mem_sphere, dist_zero_right] at hsphere
  rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
  rcases Set.mem_add.mp hu with ⟨a, ha, v, hv, rfl⟩
  obtain ⟨h, hh, rfl⟩ := mem_alphaSublattice_iff.mp ha
  by_cases hzero : h = 0
  · subst hzero
    rw [mul_zero, zero_add] at hsphere
    have hball : (5 / 6 : ℝ) • v ∈ Metric.ball (0 : ℂ) 2 :=
      scaled_four_voronoi_subset_ball_two (Set.mem_smul_set.mpr ⟨v, hv, rfl⟩)
    rw [Metric.mem_ball, dist_zero_right] at hball
    linarith
  · have hmem : (5 / 6 : ℝ) • (huLiuAlpha * h + v) ∈
        (5 / 6 : ℝ) • ((huLiuAlpha * h) +ᵥ ((4 : ℝ) • triangularVoronoiCell)) :=
      Set.mem_smul_set.mpr ⟨huLiuAlpha * h + v, Set.mem_vadd_set.mpr ⟨v, hv, rfl⟩, rfl⟩
    have hinf : 25 / 12 ≤ dist (0 : ℂ) ((5 / 6 : ℝ) • (huLiuAlpha * h + v)) :=
      (twenty_five_div_twelve_le_infDist_zero_scaled hh hzero).trans
        (Metric.infDist_le_dist_of_mem hmem)
    rw [dist_zero_left] at hinf
    linarith

/-- Equivalent formulation of separation using `huLiuAlpha • (triangularLattice : Set ℂ)`. -/
theorem disjoint_scaled_huLiuAlpha_smul_add_four_voronoi_sphere_two :
    Disjoint
      ((5 / 6 : ℝ) • (huLiuAlpha • (triangularLattice : Set ℂ) + (4 : ℝ) • triangularVoronoiCell))
      (Metric.sphere (0 : ℂ) 2) := by
  have heq : huLiuAlpha • (triangularLattice : Set ℂ) = (alphaSublattice : Set ℂ) := by
    ext z
    simp only [Set.mem_smul_set, smul_eq_mul, SetLike.mem_coe, mem_alphaSublattice_iff]
    exact ⟨fun ⟨h, hh, hz⟩ ↦ ⟨h, hh, hz.symm⟩, fun ⟨h, hh, hz⟩ ↦ ⟨h, hh, hz.symm⟩⟩
  rw [heq]
  exact disjoint_scaled_alphaSublattice_add_four_voronoi_sphere_two

/-! ### Main theorem and rectangle corollaries -/

private lemma exists_scaled_lattice_voronoi_of_color {z : ℂ} {j : Fin 21}
    (hz : huLiuComplexColoring z = j) :
    ∃ p q : ℤ, (p - 4 * q) % 21 = (j.val : ℤ) ∧
      ∃ e ∈ triangularVoronoiCell,
        z ^ 2 = (5 / 6 : ℝ) • (((p : ℂ) + (q : ℂ) * sixthRoot) + e) := by
  have hmem : z ∈ huLiuColorClass j := mem_huLiuColorClass_iff.mpr hz
  rw [huLiuColorClass_def] at hmem
  rcases hmem with ⟨p, q, hmod, hw⟩
  rcases Set.mem_smul_set.mp hw with ⟨u, hu, heq⟩
  rcases Set.mem_vadd_set.mp hu with ⟨e, he, rfl⟩
  exact ⟨p, q, hmod, e, halfOpenVoronoiCell_subset_triangularVoronoiCell he, heq.symm⟩

/-- For any monochromatic quadruple `(zA, zB, zC, zD)` under `huLiuComplexColoring`,
its alternating square sum belongs to $\frac{5}{6}(\alpha L + 4H_0)$. -/
theorem altSqSum_mem_of_isMonochromaticQuad_huLiuComplexColoring {zA zB zC zD : ℂ}
    (hmono : IsMonochromaticQuad huLiuComplexColoring zA zB zC zD) :
    altSqSum zA zB zC zD ∈
      (5 / 6 : ℝ) • ((alphaSublattice : Set ℂ) + (4 : ℝ) • triangularVoronoiCell) := by
  obtain ⟨j, hA, hB, hC, hD⟩ :=
    (isMonochromaticQuad_iff_exists_color huLiuComplexColoring zA zB zC zD).mp hmono
  obtain ⟨pA, qA, hmA, eA, heA, hzA⟩ := exists_scaled_lattice_voronoi_of_color hA
  obtain ⟨pB, qB, hmB, eB, heB, hzB⟩ := exists_scaled_lattice_voronoi_of_color hB
  obtain ⟨pC, qC, hmC, eC, heC, hzC⟩ := exists_scaled_lattice_voronoi_of_color hC
  obtain ⟨pD, qD, hmD, eD, heD, hzD⟩ := exists_scaled_lattice_voronoi_of_color hD
  let lam : ℂ := ((pA - pB + pC - pD : ℤ) : ℂ) + ((qA - qB + qC - qD : ℤ) : ℂ) * sixthRoot
  have hlam : lam ∈ alphaSublattice := by
    rw [add_mul_sixthRoot_mem_alphaSublattice_iff_emod]
    have hcongr : ((pA - pB + pC - pD) - 4 * (qA - qB + qC - qD)) =
        (pA - 4 * qA) - (pB - 4 * qB) + (pC - 4 * qC) - (pD - 4 * qD) := by ring
    rw [hcongr]
    omega
  have he : eA - eB + eC - eD ∈ (4 : ℝ) • triangularVoronoiCell :=
    alt_sum_mem_four_smul_triangularVoronoiCell heA heB heC heD
  have halt : altSqSum zA zB zC zD = (5 / 6 : ℝ) • (lam + (eA - eB + eC - eD)) := by
    rw [altSqSum_def, hzA, hzB, hzC, hzD]
    simp only [Complex.real_smul, lam]
    push_cast
    ring
  rw [halt]
  exact Set.mem_smul_set.mpr ⟨lam + (eA - eB + eC - eD), Set.add_mem_add hlam he, rfl⟩

/-- No parallelogram in $\mathbb{C}$ whose adjacent side lengths have product $1$ is monochromatic
under `huLiuComplexColoring`. -/
theorem not_isMonochromaticQuad_huLiuComplexColoring {zA zB zC zD : ℂ}
    (hP : IsParallelogram zA zB zC zD)
    (hprod : dist zA zB * dist zA zD = 1) :
    ¬ IsMonochromaticQuad huLiuComplexColoring zA zB zC zD := by
  intro hmono
  have hmem := altSqSum_mem_of_isMonochromaticQuad_huLiuComplexColoring hmono
  have hsphere : altSqSum zA zB zC zD ∈ Metric.sphere (0 : ℂ) 2 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hP.norm_altSqSum_eq_two_iff.mpr hprod
  exact disjoint_scaled_alphaSublattice_add_four_voronoi_sphere_two.le_bot ⟨hmem, hsphere⟩

/-! ### Hu--Liu 21-coloring of the Euclidean plane and main theorem -/

/-- The Hu--Liu $21$-coloring of `EuclideanSpace ℝ (Fin 2)`, defined by pulling back
`huLiuComplexColoring` along `planeLinearIsometryEquiv`. -/
noncomputable def huLiuPlaneColoring (x : EuclideanSpace ℝ (Fin 2)) : Fin 21 :=
  huLiuComplexColoring (planeLinearIsometryEquiv x)

/-- Definitional unfolding of `huLiuPlaneColoring`. -/
theorem huLiuPlaneColoring_def :
    huLiuPlaneColoring =
      fun x ↦ huLiuComplexColoring (planeLinearIsometryEquiv x) :=
  rfl

@[simp, grind =]
theorem huLiuPlaneColoring_apply (x : EuclideanSpace ℝ (Fin 2)) :
    huLiuPlaneColoring x = huLiuComplexColoring (planeLinearIsometryEquiv x) :=
  rfl

/-- The `j`-th color class of `huLiuPlaneColoring` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def huLiuPlaneColorClass (j : Fin 21) : Set (EuclideanSpace ℝ (Fin 2)) :=
  huLiuPlaneColoring ⁻¹' {j}

/-- Definitional unfolding of `huLiuPlaneColorClass`. -/
theorem huLiuPlaneColorClass_def (j : Fin 21) :
    huLiuPlaneColorClass j = huLiuPlaneColoring ⁻¹' {j} :=
  rfl

@[simp, grind =]
theorem mem_huLiuPlaneColorClass_iff {j : Fin 21} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ huLiuPlaneColorClass j ↔ huLiuPlaneColoring x = j :=
  Iff.rfl

/-- The $21$ planar color classes `huLiuPlaneColorClass` cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem iUnion_huLiuPlaneColorClass : (⋃ j : Fin 21, huLiuPlaneColorClass j) = Set.univ := by
  ext x
  simp

/-- Distinct planar color classes `huLiuPlaneColorClass` are pairwise disjoint. -/
theorem pairwise_disjoint_huLiuPlaneColorClass : Pairwise (Disjoint on huLiuPlaneColorClass) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_huLiuPlaneColorClass_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- No parallelogram in `EuclideanSpace ℝ (Fin 2)` with adjacent side-length product $1$ is
monochromatic under `huLiuPlaneColoring`. -/
theorem not_isMonochromaticQuad_huLiuPlaneColoring {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : IsParallelogram A B C D) (hprod : dist A B * dist A D = 1) :
    ¬ IsMonochromaticQuad huLiuPlaneColoring A B C D := by
  have hcomp : huLiuPlaneColoring =
      huLiuComplexColoring ∘ planeLinearIsometryEquiv := rfl
  rw [hcomp, isMonochromaticQuad_comp]
  have hPc : IsParallelogram (planeLinearIsometryEquiv A)
      (planeLinearIsometryEquiv B) (planeLinearIsometryEquiv C)
      (planeLinearIsometryEquiv D) :=
    (isParallelogram_planeLinearIsometryEquiv_iff A B C D).mpr hP
  have hprodc : dist (planeLinearIsometryEquiv A) (planeLinearIsometryEquiv B) *
      dist (planeLinearIsometryEquiv A) (planeLinearIsometryEquiv D) = 1 := by
    rw [dist_planeLinearIsometryEquiv, dist_planeLinearIsometryEquiv]
    exact hprod
  exact not_isMonochromaticQuad_huLiuComplexColoring hPc hprodc

/-- There exists a $21$-coloring of `EuclideanSpace ℝ (Fin 2)` containing no monochromatic
parallelogram whose adjacent side lengths have product $1$. -/
theorem exists_twentyOne_coloring_plane_no_unit_product_parallelogram :
    ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 21,
      ∀ A B C D : EuclideanSpace ℝ (Fin 2),
        IsParallelogram A B C D → dist A B * dist A D = 1 → ¬ IsMonochromaticQuad c A B C D :=
  ⟨huLiuPlaneColoring, fun _ _ _ _ hP hprod ↦ not_isMonochromaticQuad_huLiuPlaneColoring hP hprod⟩

/-- Partition formulation: there exist $21$ pairwise disjoint sets covering
`EuclideanSpace ℝ (Fin 2)` none of which contains all four vertices of a parallelogram with
adjacent side-length product $1$. -/
theorem exists_twentyOne_partition_plane_no_unit_product_parallelogram :
    ∃ C : Fin 21 → Set (EuclideanSpace ℝ (Fin 2)),
      (⋃ j, C j) = Set.univ ∧ Pairwise (Disjoint on C) ∧
        ∀ j A B C' D, A ∈ C j → B ∈ C j → C' ∈ C j → D ∈ C j →
          IsParallelogram A B C' D → dist A B * dist A D ≠ 1 := by
  refine ⟨huLiuPlaneColorClass, iUnion_huLiuPlaneColorClass, pairwise_disjoint_huLiuPlaneColorClass,
    fun j A B C' D hA hB hC hD hP hprod ↦ ?_⟩
  rw [mem_huLiuPlaneColorClass_iff] at hA hB hC hD
  have hmono : IsMonochromaticQuad huLiuPlaneColoring A B C' D :=
    (isMonochromaticQuad_iff_exists_color huLiuPlaneColoring A B C' D).mpr ⟨j, hA, hB, hC, hD⟩
  exact not_isMonochromaticQuad_huLiuPlaneColoring hP hprod hmono

/-- No unit-area rectangle in `EuclideanSpace ℝ (Fin 2)` is monochromatic under
`huLiuPlaneColoring`. -/
theorem not_isMonochromaticQuad_huLiuPlaneColoring_of_unit_area_rectangle
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hR : IsRectangle A B C D)
    (harea : (MeasureTheory.volume (parallelogramRegion A B D)).toReal = 1) :
    ¬ IsMonochromaticQuad huLiuPlaneColoring A B C D := by
  have hprod : dist A B * dist A D = 1 := by
    rw [← hR.volume_parallelogramRegion_eq_mul_dist]
    exact harea
  exact not_isMonochromaticQuad_huLiuPlaneColoring hR.isParallelogram hprod

/-- There exists a $21$-coloring of `EuclideanSpace ℝ (Fin 2)` with no monochromatic rectangle of
unit Lebesgue area. -/
theorem exists_twentyOne_coloring_plane_no_unit_area_rectangle :
    ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 21,
      ∀ A B C D : EuclideanSpace ℝ (Fin 2),
        IsRectangle A B C D →
        (MeasureTheory.volume (parallelogramRegion A B D)).toReal = 1 →
        ¬ IsMonochromaticQuad c A B C D :=
  ⟨huLiuPlaneColoring, fun _ _ _ _ hR harea ↦
    not_isMonochromaticQuad_huLiuPlaneColoring_of_unit_area_rectangle hR harea⟩

/-- For any positive real `area`, there exists a $21$-coloring of `EuclideanSpace ℝ (Fin 2)` with
no monochromatic rectangle of Lebesgue area `area`. -/
theorem exists_twentyOne_coloring_plane_no_area_rectangle {area : ℝ} (harea : 0 < area) :
    ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 21,
      ∀ A B C D : EuclideanSpace ℝ (Fin 2),
        IsRectangle A B C D →
        (MeasureTheory.volume (parallelogramRegion A B D)).toReal = area →
        ¬ IsMonochromaticQuad c A B C D := by
  let s : ℝ := 1 / Real.sqrt area
  have hs_pos : 0 < s := by positivity
  refine ⟨fun x ↦ huLiuPlaneColoring (s • x), fun A B C D hR hvol hmono ↦ ?_⟩
  have hmono' : IsMonochromaticQuad huLiuPlaneColoring (s • A) (s • B) (s • C) (s • D) :=
    (isMonochromaticQuad_comp huLiuPlaneColoring (s • ·) A B C D).mp hmono
  have hprod : dist (s • A) (s • B) * dist (s • A) (s • D) = 1 := by
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hs_pos.le]
    have hmul : dist A B * dist A D = area := by
      rw [← hR.volume_parallelogramRegion_eq_mul_dist]
      exact hvol
    calc
      (s * dist A B) * (s * dist A D) = s ^ 2 * (dist A B * dist A D) := by ring
      _ = (1 / Real.sqrt area) ^ 2 * area := by rw [hmul]
      _ = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt harea.le]
        field_simp
  exact not_isMonochromaticQuad_huLiuPlaneColoring (hR.isParallelogram.smul s) hprod hmono'

end Papers.arxiv_2609_00583
