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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2609_00583.TriangularLattice

/-!
# Hexagonal Voronoi Cell of the Triangular Lattice (`arXiv:2609.00583v1`)

This module develops the metric Voronoi cell $H_0$ of $0$ in the triangular lattice
$L = \mathbb{Z} + \mathbb{Z}\omega$ (`arXiv:2609.00583v1`, proved under standard Lean axioms),
establishing its regular-hexagon coordinate inequalities, circumradius $1/\sqrt{3}$, inradius
$1/2$, compactness, convexity, central symmetry, unit-rotation invariance, alternating four-point
sum in $4H_0$, and boundary-line containment.

## Main declarations

* `Papers.arxiv_2609_00583.triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.mem_triangularVoronoiCell_coord_iff`,
  `Papers.arxiv_2609_00583.mem_four_smul_triangularVoronoiCell_coord_iff`,
  `Papers.arxiv_2609_00583.triangularVoronoiCell_subset_closedBall`,
  `Papers.arxiv_2609_00583.closedBall_subset_triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.isClosed_triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.isCompact_triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.convex_triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.mul_mem_triangularVoronoiCell_iff_of_norm_eq_one`,
  `Papers.arxiv_2609_00583.alt_sum_mem_four_smul_triangularVoronoiCell`,
  `Papers.arxiv_2609_00583.frontier_triangularVoronoiCell_subset`,
  `Papers.arxiv_2609_00583.frontier_triangularVoronoiCell_subset_re_im`.

## Source correspondence

* `main.tex` (`arXiv:2609.00583v1`):
  - Section 2 (line 66): `Papers.arxiv_2609_00583.triangularVoronoiCell`,
    `Papers.arxiv_2609_00583.closedBall_subset_triangularVoronoiCell`,
    `Papers.arxiv_2609_00583.triangularVoronoiCell_subset_closedBall`.
  - Lemma `\label{lem:separation}` proof (line 87):
    `Papers.arxiv_2609_00583.mul_mem_triangularVoronoiCell_iff_of_norm_eq_one`.
  - Theorem `\label{thm:main}` proof (line 93):
    `Papers.arxiv_2609_00583.alt_sum_mem_four_smul_triangularVoronoiCell`.
  - Proposition `\label{prop:sharp}` proof (line 106):
    `Papers.arxiv_2609_00583.mem_four_smul_triangularVoronoiCell_coord_iff`.
  - Section 3 Remark 1 (line 127):
    `Papers.arxiv_2609_00583.frontier_triangularVoronoiCell_subset`,
    `Papers.arxiv_2609_00583.frontier_triangularVoronoiCell_subset_re_im`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_00583

/-! ### Hexagonal Voronoi cell $H_0$ -/

/-- The Voronoi cell $H_0$ of $0$ in the triangular lattice $L$. -/
noncomputable def triangularVoronoiCell : Set ℂ :=
  {z : ℂ | ∀ lam ∈ triangularLattice, dist z 0 ≤ dist z lam}

/-- Definitional unfolding of `triangularVoronoiCell`. -/
theorem triangularVoronoiCell_def :
    triangularVoronoiCell = {z : ℂ | ∀ lam ∈ triangularLattice, dist z 0 ≤ dist z lam} := rfl

/-- Membership characterization of `triangularVoronoiCell`. -/
theorem mem_triangularVoronoiCell_iff {z : ℂ} :
    z ∈ triangularVoronoiCell ↔ ∀ lam ∈ triangularLattice, dist z 0 ≤ dist z lam :=
  Iff.rfl

@[simp]
theorem zero_mem_triangularVoronoiCell : (0 : ℂ) ∈ triangularVoronoiCell :=
  fun _ _ ↦ by simp

/-- The Voronoi cell $H_0$ is nonempty. -/
theorem triangularVoronoiCell_nonempty : triangularVoronoiCell.Nonempty :=
  ⟨0, zero_mem_triangularVoronoiCell⟩

/-- Difference of squared Euclidean distances from $x + y\omega$ to $u + v\omega$ and to $0$. -/
theorem sq_dist_add_mul_sixthRoot (x y u v : ℝ) :
    dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((u : ℂ) + (v : ℂ) * sixthRoot) ^ 2 -
        dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 =
      (u ^ 2 + u * v + v ^ 2) - (u * (2 * x + y) + v * (x + 2 * y)) := by
  have hsub : ((x : ℂ) + (y : ℂ) * sixthRoot) - ((u : ℂ) + (v : ℂ) * sixthRoot) =
      ((x - u : ℝ) : ℂ) + ((y - v : ℝ) : ℂ) * sixthRoot := by
    push_cast; ring
  rw [dist_eq_norm, dist_zero_right, hsub, norm_sq_add_mul_sixthRoot (x - u) (y - v),
    norm_sq_add_mul_sixthRoot x y]
  ring

/-- Circumradius bound from hexagonal coordinate inequalities. -/
theorem norm_le_inv_sqrt_three_of_coord_le {x y : ℝ}
    (h1 : |2 * x + y| ≤ 1) (h2 : |x + 2 * y| ≤ 1) (h3 : |y - x| ≤ 1) :
    ‖(x : ℂ) + (y : ℂ) * sixthRoot‖ ≤ 1 / Real.sqrt 3 := by
  set a : ℝ := 2 * x + y
  set b : ℝ := x + 2 * y
  set c : ℝ := y - x
  have hba : b = a + c := by simp only [a, b, c]; ring
  have ha2 : a ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  have hb2 : b ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg b]
  have hc2 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg c]
  have hsum : a ^ 2 + a * c + c ^ 2 ≤ 1 := by
    by_cases hac : 0 ≤ a * c
    · have hsq_le : a ^ 2 + a * c + c ^ 2 ≤ (a + c) ^ 2 := by linarith
      rw [← hba] at hsq_le
      exact hsq_le.trans hb2
    · have hprod : (a * b) * (c * b) ≤ 0 := by
        have hac_lt : a * c < 0 := not_le.mp hac
        have heq : (a * b) * (c * b) = (a * c) * b ^ 2 := by ring
        rw [heq]
        exact mul_nonpos_of_nonpos_of_nonneg hac_lt.le (sq_nonneg b)
      rcases mul_nonpos_iff.mp hprod with ⟨hab, hcb⟩ | ⟨hab, hcb⟩
      · have hsplit : a ^ 2 + a * c + c ^ 2 = a ^ 2 + c * b := by rw [hba]; ring
        linarith
      · have hsplit : a ^ 2 + a * c + c ^ 2 = c ^ 2 + a * b := by rw [hba]; ring
        linarith
  have h6 : 6 * (x ^ 2 + x * y + y ^ 2) = 2 * (a ^ 2 + a * c + c ^ 2) := by
    simp only [a, c]; ring
  have hnorm_sq : ‖(x : ℂ) + (y : ℂ) * sixthRoot‖ ^ 2 ≤ 1 / 3 := by
    rw [norm_sq_add_mul_sixthRoot]
    linarith
  have hsqrt : Real.sqrt (‖(x : ℂ) + (y : ℂ) * sixthRoot‖ ^ 2) ≤ Real.sqrt (1 / 3) :=
    Real.sqrt_le_sqrt hnorm_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt
  exact hsqrt

/-- Any point within radius $1/\sqrt{3}$ of $0$ is strictly closer to $0$ than to any point of
norm at least $\sqrt{3}$. -/
theorem dist_lt_of_norm_le_and_sqrt_three_le {z lam : ℂ}
    (hz : ‖z‖ ≤ 1 / Real.sqrt 3) (hlam : Real.sqrt 3 ≤ ‖lam‖) :
    dist z 0 < dist z lam := by
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hgap : 1 / Real.sqrt 3 < Real.sqrt 3 - 1 / Real.sqrt 3 := by
    rw [lt_sub_iff_add_lt, ← two_mul, mul_one_div, div_lt_iff₀ hsqrt3, hsq3]
    norm_num
  have hrev : ‖lam‖ - ‖z‖ ≤ dist z lam := by
    rw [dist_eq_norm, norm_sub_rev]
    exact norm_sub_norm_le lam z
  rw [dist_zero_right]
  linarith

/-- Lattice-coordinate characterization of the hexagonal Voronoi cell $H_0$:
$x + y\omega \in H_0 \iff |2x + y| \le 1 \wedge |x + 2y| \le 1 \wedge |y - x| \le 1$. -/
theorem mem_triangularVoronoiCell_coord_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * sixthRoot ∈ triangularVoronoiCell ↔
      |2 * x + y| ≤ 1 ∧ |x + 2 * y| ≤ 1 ∧ |y - x| ≤ 1 := by
  constructor
  · intro hz
    have hmem : ∀ p q : ℤ,
        0 ≤ ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) -
          ((p : ℝ) * (2 * x + y) + (q : ℝ) * (x + 2 * y)) := by
      intro p q
      have hdist := hz ((p : ℂ) + (q : ℂ) * sixthRoot) (mem_triangularLattice_iff.mpr ⟨p, q, rfl⟩)
      have hsq : dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 ≤
          dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdist 2
      have hdiff : dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 -
          dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 =
          ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) -
            ((p : ℝ) * (2 * x + y) + (q : ℝ) * (x + 2 * y)) := by
        simpa using sq_dist_add_mul_sixthRoot x y (p : ℝ) (q : ℝ)
      linarith
    have h10 := hmem 1 0
    have hm10 := hmem (-1) 0
    have h01 := hmem 0 1
    have h0m1 := hmem 0 (-1)
    have h1m1 := hmem 1 (-1)
    have hm11 := hmem (-1) 1
    norm_num at h10 hm10 h01 h0m1 h1m1 hm11
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2, h3⟩ lam hlam
    by_cases hzero : lam = 0
    · simp [hzero]
    · rcases norm_eq_one_or_sqrt_three_le_of_mem_triangularLattice hlam hzero with hunit | hlarge
      · obtain ⟨p, q, rfl⟩ := mem_triangularLattice_iff.mp hlam
        have h1' := abs_le.mp h1
        have h2' := abs_le.mp h2
        have h3' := abs_le.mp h3
        have hdiff_nonneg : 0 ≤ dist ((x : ℂ) + (y : ℂ) * sixthRoot)
            ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 -
            dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 := by
          have hdiff := sq_dist_add_mul_sixthRoot x y (p : ℝ) (q : ℝ)
          push_cast at hdiff
          rw [hdiff]
          rcases unit_mem_triangularLattice_coords hunit with
            h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num <;> linarith
        have hsq_le : dist ((x : ℂ) + (y : ℂ) * sixthRoot) 0 ^ 2 ≤
            dist ((x : ℂ) + (y : ℂ) * sixthRoot) ((p : ℂ) + (q : ℂ) * sixthRoot) ^ 2 := by
          linarith
        exact le_of_sq_le_sq hsq_le dist_nonneg
      · exact (dist_lt_of_norm_le_and_sqrt_three_le
          (norm_le_inv_sqrt_three_of_coord_le h1 h2 h3) hlarge).le

/-- Lattice-coordinate characterization of the scaled cell $4 H_0$. -/
theorem mem_four_smul_triangularVoronoiCell_coord_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * sixthRoot ∈ (4 : ℝ) • triangularVoronoiCell ↔
      |2 * x + y| ≤ 4 ∧ |x + 2 * y| ≤ 4 ∧ |y - x| ≤ 4 := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ h4]
  have hsmul : (4 : ℝ)⁻¹ • ((x : ℂ) + (y : ℂ) * sixthRoot) =
      ((x / 4 : ℝ) : ℂ) + ((y / 4 : ℝ) : ℂ) * sixthRoot := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hsmul, mem_triangularVoronoiCell_coord_iff]
  have hdiv : ∀ t : ℝ, |t / 4| ≤ 1 ↔ |t| ≤ 4 := fun t ↦ by
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num, div_le_one (by norm_num)]
  have hdiv1 : 2 * (x / 4) + y / 4 = (2 * x + y) / 4 := by ring
  have hdiv2 : x / 4 + 2 * (y / 4) = (x + 2 * y) / 4 := by ring
  have hdiv3 : y / 4 - x / 4 = (y - x) / 4 := by ring
  rw [hdiv1, hdiv2, hdiv3, hdiv, hdiv, hdiv]

/-- Circumradius bound: $H_0$ is contained in the closed ball of radius $1/\sqrt{3}$ centered at
$0$. -/
theorem triangularVoronoiCell_subset_closedBall :
    triangularVoronoiCell ⊆ Metric.closedBall 0 (1 / Real.sqrt 3) := by
  intro z hz
  have hz_eq := triangularCoordEquiv_symm_eq z
  rw [← hz_eq] at hz
  obtain ⟨h1, h2, h3⟩ := (mem_triangularVoronoiCell_coord_iff _ _).mp hz
  rw [Metric.mem_closedBall, dist_zero_right, ← hz_eq]
  exact norm_le_inv_sqrt_three_of_coord_le h1 h2 h3

/-- The circumradius vertex $(1 + \omega) / 3$ belongs to $H_0$. -/
theorem one_add_sixthRoot_div_three_mem_triangularVoronoiCell :
    (1 + sixthRoot) / 3 ∈ triangularVoronoiCell := by
  have heq : (1 + sixthRoot) / 3 = ((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * sixthRoot := by
    push_cast; ring
  rw [heq, mem_triangularVoronoiCell_coord_iff]
  norm_num

/-- The vertex $(1 + \omega) / 3$ achieves the circumradius $1 / \sqrt{3}$. -/
theorem norm_one_add_sixthRoot_div_three : ‖(1 + sixthRoot) / 3‖ = 1 / Real.sqrt 3 := by
  have heq : (1 + sixthRoot) / 3 = ((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * sixthRoot := by
    push_cast; ring
  rw [heq]
  have hsq : ‖((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * sixthRoot‖ ^ 2 = 1 / 3 := by
    rw [norm_sq_add_mul_sixthRoot]
    norm_num
  have hsqrt := congr_arg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num), Real.sqrt_one] at hsqrt
  exact hsqrt

/-- Inradius bound: the closed ball of radius $1/2$ centered at $0$ is contained in $H_0$. -/
theorem closedBall_subset_triangularVoronoiCell :
    Metric.closedBall 0 (1 / 2) ⊆ triangularVoronoiCell := by
  intro z hz lam hlam
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hzero : lam = 0
  · simp [hzero]
  · have hnorm_ge : 1 ≤ ‖lam‖ := by
      rcases norm_eq_one_or_sqrt_three_le_of_mem_triangularLattice hlam hzero with h1 | h3
      · linarith
      · have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact h13.trans h3
    have hrev : ‖lam‖ - ‖z‖ ≤ dist z lam := by
      rw [dist_eq_norm, norm_sub_rev]
      exact norm_sub_norm_le lam z
    rw [dist_zero_right]
    linarith

/-- The Voronoi cell $H_0$ is closed in $\mathbb{C}$. -/
theorem isClosed_triangularVoronoiCell : IsClosed triangularVoronoiCell := by
  have heq : triangularVoronoiCell =
      ⋂ lam ∈ triangularLattice, {z : ℂ | dist z 0 ≤ dist z lam} := by
    ext z
    simp [mem_triangularVoronoiCell_iff]
  rw [heq]
  refine isClosed_biInter fun lam _ ↦ ?_
  exact isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- The point $1/2$ lies on the boundary of $H_0$, witnessing sharpness of the inradius $1/2$. -/
theorem one_half_mem_frontier_triangularVoronoiCell :
    (1 / 2 : ℂ) ∈ frontier triangularVoronoiCell := by
  rw [frontier_eq_closure_inter_closure, isClosed_triangularVoronoiCell.closure_eq]
  refine ⟨closedBall_subset_triangularVoronoiCell (by simp), ?_⟩
  rw [mem_closure_iff]
  intro U hU hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU (1 / 2 : ℂ) hmem
  refine ⟨((1 / 2 + r / 2 : ℝ) : ℂ), hr_sub ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ((1 / 2 + r / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) = ((r / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [Set.mem_compl_iff]
    intro hcell
    have hcoord : (((1 / 2 + r / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * sixthRoot) ∈
        triangularVoronoiCell := by
      simpa using hcell
    have h1 := ((mem_triangularVoronoiCell_coord_iff _ _).mp hcoord).1
    rw [add_zero, abs_of_nonneg (by linarith)] at h1
    linarith

/-- The Voronoi cell $H_0$ is compact in $\mathbb{C}$. -/
theorem isCompact_triangularVoronoiCell : IsCompact triangularVoronoiCell :=
  Metric.isCompact_of_isClosed_isBounded isClosed_triangularVoronoiCell
    (Metric.isBounded_closedBall.subset triangularVoronoiCell_subset_closedBall)

/-- The Voronoi cell $H_0$ is convex over $\mathbb{R}$. -/
theorem convex_triangularVoronoiCell : Convex ℝ triangularVoronoiCell := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hz₁_eq := triangularCoordEquiv_symm_eq z₁
  have hz₂_eq := triangularCoordEquiv_symm_eq z₂
  set x₁ := (triangularCoordEquiv.symm z₁).1
  set y₁ := (triangularCoordEquiv.symm z₁).2
  set x₂ := (triangularCoordEquiv.symm z₂).1
  set y₂ := (triangularCoordEquiv.symm z₂).2
  obtain ⟨ha1, ha2, ha3⟩ := (mem_triangularVoronoiCell_coord_iff x₁ y₁).mp (hz₁_eq ▸ hz₁)
  obtain ⟨hb1, hb2, hb3⟩ := (mem_triangularVoronoiCell_coord_iff x₂ y₂).mp (hz₂_eq ▸ hz₂)
  have hcomb : a • z₁ + b • z₂ =
      ((a * x₁ + b * x₂ : ℝ) : ℂ) + ((a * y₁ + b * y₂ : ℝ) : ℂ) * sixthRoot := by
    rw [← hz₁_eq, ← hz₂_eq, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [hcomb, mem_triangularVoronoiCell_coord_iff]
  have hbound : ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 → |u₂| ≤ 1 → |a * u₁ + b * u₂| ≤ 1 := by
    intro u₁ u₂ hu₁ hu₂
    calc
      |a * u₁ + b * u₂| ≤ |a * u₁| + |b * u₂| := abs_add_le _ _
      _ = a * |u₁| + b * |u₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · convert hbound (2 * x₁ + y₁) (2 * x₂ + y₂) ha1 hb1 using 2; ring
  · convert hbound (x₁ + 2 * y₁) (x₂ + 2 * y₂) ha2 hb2 using 2; ring
  · convert hbound (y₁ - x₁) (y₂ - x₂) ha3 hb3 using 2; ring

@[simp]
theorem neg_mem_triangularVoronoiCell_iff {z : ℂ} :
    -z ∈ triangularVoronoiCell ↔ z ∈ triangularVoronoiCell := by
  have hdist : ∀ a b : ℂ, dist (-a) (-b) = dist a b := fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
  simp only [mem_triangularVoronoiCell_iff]
  constructor
  · intro hz lam hlam
    calc
      dist z 0 = dist (-z) 0 := by simp
      _ ≤ dist (-z) (-lam) := hz (-lam) (AddSubgroup.neg_mem _ hlam)
      _ = dist z lam := hdist z lam
  · intro hz lam hlam
    calc
      dist (-z) 0 = dist z 0 := by simp
      _ ≤ dist z (-lam) := hz (-lam) (AddSubgroup.neg_mem _ hlam)
      _ = dist (-z) lam := by rw [← hdist z (-lam), neg_neg]

@[simp]
theorem neg_triangularVoronoiCell : -triangularVoronoiCell = triangularVoronoiCell := by
  ext z
  simp [Set.mem_neg]

/-- Rotation invariance of $H_0$: multiplication by any unit $h \in L$ ($\|h\| = 1$) preserves
$H_0$. -/
theorem mul_mem_triangularVoronoiCell_iff_of_norm_eq_one {h z : ℂ}
    (hh : h ∈ triangularLattice) (hnorm : ‖h‖ = 1) :
    h * z ∈ triangularVoronoiCell ↔ z ∈ triangularVoronoiCell := by
  have hdist : ∀ a b : ℂ, dist (h * a) (h * b) = dist a b := fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hnorm, one_mul]
  constructor
  · intro hz lam hlam
    have h1 := hz (h * lam) (mul_mem_triangularLattice hh hlam)
    rwa [← mul_zero h, hdist z 0, hdist z lam] at h1
  · intro hz lam hlam
    have hne : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    have hlam' : h⁻¹ * lam ∈ triangularLattice :=
      mul_mem_triangularLattice (inv_mem_triangularLattice_of_norm_eq_one hh hnorm) hlam
    have h1 := hz (h⁻¹ * lam) hlam'
    have hmul : h * (h⁻¹ * lam) = lam := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [← hdist z 0, ← hdist z (h⁻¹ * lam), mul_zero, hmul] at h1
    exact h1

/-- Alternating sum of four points in $H_0$ belongs to $4H_0$. -/
theorem alt_sum_mem_four_smul_triangularVoronoiCell {eA eB eC eD : ℂ}
    (hA : eA ∈ triangularVoronoiCell) (hB : eB ∈ triangularVoronoiCell)
    (hC : eC ∈ triangularVoronoiCell) (hD : eD ∈ triangularVoronoiCell) :
    eA - eB + eC - eD ∈ (4 : ℝ) • triangularVoronoiCell := by
  have hnegB : -eB ∈ triangularVoronoiCell := neg_mem_triangularVoronoiCell_iff.mpr hB
  have hnegD : -eD ∈ triangularVoronoiCell := neg_mem_triangularVoronoiCell_iff.mpr hD
  have hAB : (1 / 2 : ℝ) • eA + (1 / 2 : ℝ) • (-eB) ∈ triangularVoronoiCell :=
    convex_triangularVoronoiCell hA hnegB (by norm_num) (by norm_num) (by norm_num)
  have hCD : (1 / 2 : ℝ) • eC + (1 / 2 : ℝ) • (-eD) ∈ triangularVoronoiCell :=
    convex_triangularVoronoiCell hC hnegD (by norm_num) (by norm_num) (by norm_num)
  have havg : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • eA + (1 / 2 : ℝ) • (-eB)) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • eC + (1 / 2 : ℝ) • (-eD)) ∈ triangularVoronoiCell :=
    convex_triangularVoronoiCell hAB hCD (by norm_num) (by norm_num) (by norm_num)
  refine Set.mem_smul_set.mpr ⟨_, havg, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  ring

private noncomputable def voronoiCoord1 (z : ℂ) : ℝ :=
  2 * (triangularCoordEquiv.symm z).1 + (triangularCoordEquiv.symm z).2

private noncomputable def voronoiCoord2 (z : ℂ) : ℝ :=
  (triangularCoordEquiv.symm z).1 + 2 * (triangularCoordEquiv.symm z).2

private noncomputable def voronoiCoord3 (z : ℂ) : ℝ :=
  (triangularCoordEquiv.symm z).2 - (triangularCoordEquiv.symm z).1

private lemma continuous_triangularCoordEquiv_symm :
    Continuous (triangularCoordEquiv.symm : ℂ → ℝ × ℝ) := by
  have heq : (triangularCoordEquiv.symm : ℂ → ℝ × ℝ) =
      fun z ↦ (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3) := rfl
  rw [heq]
  exact (Complex.continuous_re.sub (Complex.continuous_im.div_const _)).prodMk
    ((continuous_const.mul Complex.continuous_im).div_const _)

private lemma continuous_voronoiCoord1 : Continuous voronoiCoord1 :=
  (continuous_const.mul (continuous_fst.comp continuous_triangularCoordEquiv_symm)).add
    (continuous_snd.comp continuous_triangularCoordEquiv_symm)

private lemma continuous_voronoiCoord2 : Continuous voronoiCoord2 :=
  (continuous_fst.comp continuous_triangularCoordEquiv_symm).add
    (continuous_const.mul (continuous_snd.comp continuous_triangularCoordEquiv_symm))

private lemma continuous_voronoiCoord3 : Continuous voronoiCoord3 :=
  (continuous_snd.comp continuous_triangularCoordEquiv_symm).sub
    (continuous_fst.comp continuous_triangularCoordEquiv_symm)

/-- Boundary containment for $H_0$: every boundary point lies on one of the six bounding lines
$|2x + y| = 1$, $|x + 2y| = 1$, or $|y - x| = 1$. -/
theorem frontier_triangularVoronoiCell_subset :
    frontier triangularVoronoiCell ⊆
      {z : ℂ |
        |2 * (triangularCoordEquiv.symm z).1 + (triangularCoordEquiv.symm z).2| = 1 ∨
        |(triangularCoordEquiv.symm z).1 + 2 * (triangularCoordEquiv.symm z).2| = 1 ∨
        |(triangularCoordEquiv.symm z).2 - (triangularCoordEquiv.symm z).1| = 1} := by
  intro z hz
  change z ∈ closure triangularVoronoiCell \ interior triangularVoronoiCell at hz
  rw [isClosed_triangularVoronoiCell.closure_eq] at hz
  have hz_cell : z ∈ triangularVoronoiCell := hz.1
  have hz_not_int : z ∉ interior triangularVoronoiCell := hz.2
  have hz_eq := triangularCoordEquiv_symm_eq z
  obtain ⟨h1, h2, h3⟩ := (mem_triangularVoronoiCell_coord_iff _ _).mp (hz_eq ▸ hz_cell)
  by_contra hnone
  change ¬ (|voronoiCoord1 z| = 1 ∨ |voronoiCoord2 z| = 1 ∨ |voronoiCoord3 z| = 1) at hnone
  push Not at hnone
  rcases hnone with ⟨hne1, hne2, hne3⟩
  have hlt1 : |voronoiCoord1 z| < 1 := lt_of_le_of_ne h1 hne1
  have hlt2 : |voronoiCoord2 z| < 1 := lt_of_le_of_ne h2 hne2
  have hlt3 : |voronoiCoord3 z| < 1 := lt_of_le_of_ne h3 hne3
  set U : Set ℂ :=
    {w : ℂ | |voronoiCoord1 w| < 1 ∧ |voronoiCoord2 w| < 1 ∧ |voronoiCoord3 w| < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_voronoiCoord1.abs continuous_const).inter
      ((isOpen_lt continuous_voronoiCoord2.abs continuous_const).inter
        (isOpen_lt continuous_voronoiCoord3.abs continuous_const))
  have hU_sub : U ⊆ triangularVoronoiCell := by
    intro w hw
    have hw_eq := triangularCoordEquiv_symm_eq w
    rw [← hw_eq, mem_triangularVoronoiCell_coord_iff]
    exact ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  exact hz_not_int (mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hlt1, hlt2, hlt3⟩⟩)

/-- Cartesian boundary containment for $H_0$: every boundary point lies on one of the six
Euclidean lines $|2\,\mathrm{Re}(z)| = 1$, $|\mathrm{Re}(z) + \sqrt{3}\,\mathrm{Im}(z)| = 1$, or
$|\sqrt{3}\,\mathrm{Im}(z) - \mathrm{Re}(z)| = 1$. -/
theorem frontier_triangularVoronoiCell_subset_re_im :
    frontier triangularVoronoiCell ⊆
      {z : ℂ |
        |2 * z.re| = 1 ∨ |z.re + Real.sqrt 3 * z.im| = 1 ∨
        |Real.sqrt 3 * z.im - z.re| = 1} := by
  intro z hz
  have hcoord := frontier_triangularVoronoiCell_subset hz
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have heq1 : 2 * (triangularCoordEquiv.symm z).1 + (triangularCoordEquiv.symm z).2 =
      2 * z.re := by
    rw [triangularCoordEquiv_symm_apply]; dsimp; ring
  have heq2 : (triangularCoordEquiv.symm z).1 + 2 * (triangularCoordEquiv.symm z).2 =
      z.re + Real.sqrt 3 * z.im := by
    rw [triangularCoordEquiv_symm_apply]; dsimp; field_simp
    calc
      z.re * Real.sqrt 3 - z.im + z.im * 2 ^ 2 = Real.sqrt 3 * z.re + 3 * z.im := by ring
      _ = Real.sqrt 3 * (z.re + z.im * Real.sqrt 3) := by
        rw [mul_add, mul_left_comm, hsq3]; ring
  have heq3 : (triangularCoordEquiv.symm z).2 - (triangularCoordEquiv.symm z).1 =
      Real.sqrt 3 * z.im - z.re := by
    rw [triangularCoordEquiv_symm_apply]; dsimp; field_simp
    calc
      2 * z.im - (Real.sqrt 3 * z.re - z.im) = 3 * z.im - Real.sqrt 3 * z.re := by ring
      _ = Real.sqrt 3 * (z.im * Real.sqrt 3 - z.re) := by
        rw [mul_sub, mul_left_comm, hsq3]; ring
  change |2 * (triangularCoordEquiv.symm z).1 + (triangularCoordEquiv.symm z).2| = 1 ∨
      |(triangularCoordEquiv.symm z).1 + 2 * (triangularCoordEquiv.symm z).2| = 1 ∨
      |(triangularCoordEquiv.symm z).2 - (triangularCoordEquiv.symm z).1| = 1 at hcoord
  rwa [heq1, heq2, heq3] at hcoord

end Papers.arxiv_2609_00583
