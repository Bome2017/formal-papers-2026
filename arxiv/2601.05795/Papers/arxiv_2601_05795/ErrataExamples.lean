module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kurnosenko, "Apollonius problem in
   terms of oriented circles", arXiv:2601.05795, https://arxiv.org/abs/2601.05795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05795.Defs
public import Papers.arxiv_2601_05795.ThreeLinesAndRadicalCenter
public import Papers.arxiv_2601_05795.IsogonalApollonius

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Verified Counterexamples for Source Discrepancies in Oriented Apollonius Theory

Concrete `EuclideanGeometry.OrientedCircle` and `CurvatureElement` witnesses verifying the six
compiled-source discrepancies in Alexey Kurnosenko, *"Apollonius problem in terms of oriented
circles"* (`arXiv:2601.05795v1`), proved under standard Lean axioms. Every witness satisfies all
standing geometric and algebraic hypotheses of the corresponding section while proving both the
true value and its strict inequality with the printed formula.

## Main declarations

* `Papers.arxiv_2601_05795.errata_radicalCenter_two_axes_line`: a non-degenerate triple
  (`Δ₄ ≠ 0`) of two proper circles and one straight line `C₂ = xAxis` whose two radical axes
  sharing `C₂` both coincide as point sets with `xAxis`, sharing infinitely many points distinct
  from `radicalCenter`, whereas intersecting all three radical axes uniquely yields
  `radicalCenter`.
* `Papers.arxiv_2601_05795.errata_threeLines_triangle_area_factor`: a non-concurrent, pairwise
  non-parallel `3-4-5` right triangle of oriented lines `ofLinePointAngle pᵢ τᵢ` whose actual area
  is `3/2 = Δ₁² / (8 |sin(τ₂ - τ₁) sin(τ₃ - τ₂) sin(τ₁ - τ₃)|)`, whereas the denominator `4` gives
  `3 ≠ 3/2`.
* `Papers.arxiv_2601_05795.errata_isogonal_elliptic_chord_distance`: a non-degenerate elliptic
  isogonal pencil (`Δ₄ ≠ 0`, `U > 0`, `G > 0`, `U - 4 Q₁ Q₂ Q₃ > 0`) whose two distinct common
  points `p₁ ≠ p₂` lie at squared distance `dist p₁ p₂ ^ 2 = 4 (U - 4 Q₁ Q₂ Q₃) / G = (4 F)² ≠
  (2 F)²` where `F² = (U - 4 Q₁ Q₂ Q₃) / (4 G)`.
* `Papers.arxiv_2601_05795.errata_appendix_intersecting_angle_swap`: an intersecting-line and
  proper-circle triple `(C₁, C₂, C₃)` with `0 < Q₁ < 1`, `C₃.a ≠ 0`, and `U ≠ 0` showing that
  `2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ - α) ≠ 1 - (1 + k₃ l₃) cos(τ₃ + α)` and
  `2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ + α) ≠ 1 - (1 + k₃ l₃) cos(τ₃ - α)`.
* `Papers.arxiv_2601_05795.errata_appendix_parallel_lines_tripleU_div_four`: concrete parallel
  tangent (`τ₂ = τ₁`, `l₁ ≠ l₂`) and counter-parallel counter-tangent (`τ₂ = τ₁ + π`,
  `l₁ + l₂ ≠ 0`) line pairs with a proper circle (`k₃ ≠ 0`) showing
  `tripleU = k₃² (l₁ ∓ l₂)² / 4 ≠ k₃² (l₁ ∓ l₂)²`.
* `Papers.arxiv_2601_05795.errata_useful_formula1_tangent_angle_sign`: concrete internally
  tangent proper circles `C₁, C₂` (`IsTangent C₁ C₂`, `C₁.a ≠ C₂.a`) showing that the negated
  tangent-angle signs `(cos τ, sin τ)` fail to reconstruct `C₁` or `C₂` (and reverse the common
  directed tangent line), whereas negating both signs reconstructs `C₁` and `C₂`.

## Source correspondence and errata

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  1. Lines 1121–1123: defines the radical center for triples containing lines as the intersection
     point of *any two* radical axes; fails when the shared element `C₂` is a straight line
     (`errata_radicalCenter_two_axes_line`).
  2. Line 1394: prints `S = Δ₁² / (4 |sin Ψ₁ sin Ψ₂ sin Ψ₃|)` instead of
     `S = Δ₁² / (8 |sin Ψ₁ sin Ψ₂ sin Ψ₃|)` (`errata_threeLines_triangle_area_factor`).
  3. Lines 2047–2052: states that `2 F` is the distance between the two common points of the
     elliptic isogonal pencil with `F² = (U - 4 Q₁ Q₂ Q₃) / (4 G)`; actual distance is `4 F`
     (`errata_isogonal_elliptic_chord_distance`).
  4. Lines 2422–2423: swaps `cos(τ₃ + α)` and `cos(τ₃ - α)` between `2 Q₂` and `2 Q₃`
     (`errata_appendix_intersecting_angle_swap`).
  5. Lines 2483–2487: prints `U = k₃² (l₁ ± l₂)²` instead of `U = k₃² (l₁ ± l₂)² / 4`
     (`errata_appendix_parallel_lines_tripleU_div_four`).
  6. Lines 2773–2774: prints negated signs for `cos τ` and `sin τ` of the common line element of
     two tangent circles (`errata_useful_formula1_tangent_angle_sign`).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### 1. Radical Center of Two Proper Circles and One Straight Line -/

/-- For the non-degenerate triple `(unitCircle, xAxis, C₃)` with `C₃` the unit circle centered at
`(1, 0)` (`Δ₄ = -1 ≠ 0` and all three pairwise `radAxisNormSq` equal to `1 > 0`), both
`radicalAxis C₁ C₂` and `radicalAxis C₂ C₃` coincide as sets with `xAxis` and contain `0 ≠
radicalCenter C₁ C₂ C₃ = (1/2, 0)`, whereas intersecting all three radical axes uniquely
determines `radicalCenter C₁ C₂ C₃`. -/
theorem errata_radicalCenter_two_axes_line :
    let C₁ := unitCircle
    let C₂ := xAxis
    let C₃ := mkCoeffs 1 (-1) 0 0 (by norm_num)
    have h12 : 0 < radAxisNormSq C₁ C₂ := by
      rw [radAxisNormSq_def, inversiveInvariant_def, unitCircle_a, unitCircle_b, unitCircle_c,
        unitCircle_d, xAxis_a, xAxis_b, xAxis_c, xAxis_d]
      norm_num
    have h23 : 0 < radAxisNormSq C₂ C₃ := by
      rw [radAxisNormSq_def, inversiveInvariant_def, xAxis_a, xAxis_b, xAxis_c, xAxis_d,
        mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
      norm_num
    have h31 : 0 < radAxisNormSq C₃ C₁ := by
      rw [radAxisNormSq_def, inversiveInvariant_def, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c,
        mkCoeffs_d, unitCircle_a, unitCircle_b, unitCircle_c, unitCircle_d]
      norm_num
    C₁.a ≠ 0 ∧ C₂.a = 0 ∧ C₃.a ≠ 0 ∧ delta4 C₁ C₂ C₃ ≠ 0 ∧
      (radicalAxis C₁ C₂ h12 : Set (EuclideanSpace ℝ (Fin 2))) = xAxis ∧
      (radicalAxis C₂ C₃ h23 : Set (EuclideanSpace ℝ (Fin 2))) = xAxis ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ radicalAxis C₁ C₂ h12 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ radicalAxis C₂ C₃ h23 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ≠ radicalCenter C₁ C₂ C₃ ∧
      ∀ p : EuclideanSpace ℝ (Fin 2),
        (p ∈ radicalAxis C₁ C₂ h12 ∧ p ∈ radicalAxis C₂ C₃ h23 ∧ p ∈ radicalAxis C₃ C₁ h31) ↔
          p = radicalCenter C₁ C₂ C₃ := by
  intro C₁ C₂ C₃ h12 h23 h31
  have hd4 : delta4 C₁ C₂ C₃ ≠ 0 := by
    dsimp only [C₁, C₂, C₃]
    rw [delta4_eq, unitCircle_a, unitCircle_b, unitCircle_c, xAxis_a, xAxis_b, xAxis_c,
      mkCoeffs_a, mkCoeffs_b, mkCoeffs_c]
    norm_num
  have hset12 : (radicalAxis C₁ C₂ h12 : Set (EuclideanSpace ℝ (Fin 2))) = xAxis := by
    ext p
    simp only [Set.mem_ofPred_eq, eval_radicalAxis]
    dsimp only [C₁, C₂]
    rw [unitCircle_a, xAxis_a, one_mul, zero_mul, sub_zero, div_eq_zero_iff]
    have hsq : Real.sqrt (radAxisNormSq unitCircle xAxis) ≠ 0 := (Real.sqrt_pos.mpr h12).ne'
    simp [hsq]
  have hset23 : (radicalAxis C₂ C₃ h23 : Set (EuclideanSpace ℝ (Fin 2))) = xAxis := by
    ext p
    simp only [Set.mem_ofPred_eq, eval_radicalAxis]
    dsimp only [C₂, C₃]
    rw [xAxis_a, mkCoeffs_a, zero_mul, one_mul, zero_sub, neg_div, neg_eq_zero, div_eq_zero_iff]
    have hsq : Real.sqrt (radAxisNormSq xAxis (mkCoeffs 1 (-1) 0 0 (by norm_num))) ≠ 0 :=
      (Real.sqrt_pos.mpr h23).ne'
    simp [hsq]
  have h0_x : (0 : EuclideanSpace ℝ (Fin 2)) ∈ xAxis := by
    rw [mem_iff_eval_eq_zero, eval_def, xAxis_a, xAxis_b, xAxis_c, xAxis_d]
    simp
  have h0_12 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ radicalAxis C₁ C₂ h12 := by
    rw [← mem_coe_iff, hset12, mem_coe_iff]; exact h0_x
  have h0_23 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ radicalAxis C₂ C₃ h23 := by
    rw [← mem_coe_iff, hset23, mem_coe_iff]; exact h0_x
  have h0_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ radicalCenter C₁ C₂ C₃ := by
    intro heq
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) heq
    simp only [PiLp.zero_apply, radicalCenter_apply_zero] at h0
    dsimp only [C₁, C₂, C₃] at h0
    rw [delta2_eq, delta4_eq, unitCircle_a, unitCircle_b, unitCircle_c, unitCircle_d, xAxis_a,
      xAxis_b, xAxis_c, xAxis_d, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d] at h0
    norm_num at h0
  refine ⟨by simp [C₁, unitCircle_a], by simp [C₂, xAxis_a], by simp [C₃, mkCoeffs_a], hd4,
    hset12, hset23, h0_12, h0_23, h0_ne, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨hp12, hp23, hp31⟩
    exact eq_radicalCenter_of_mem_three_radicalAxes hd4 h12 h23 h31 hp12 hp23 hp31
  · rintro rfl
    exact ⟨radicalCenter_mem_radicalAxis_fst_snd hd4 h12,
      radicalCenter_mem_radicalAxis_snd_thd hd4 h23,
      radicalCenter_mem_radicalAxis_thd_fst hd4 h31⟩

/-! ### 2. Triangle Area Denominator Factor for Three Straight Lines -/

/-- For the `3-4-5` right triangle bounded by `C₁ = ofLinePointAngle 0 0` (`y = 0`),
`C₂ = ofLinePointAngle 0 (π / 2)` (`x = 0`), and `C₃ = ofLinePointAngle (2, 0) τ₃` (`3x + 4y = 6`,
with `cos τ₃ = -4/5`, `sin τ₃ = 3/5`), the three lines satisfy `Δ_{bc} ≠ 0` and `Δ₁ ≠ 0`
(pairwise non-parallel and non-concurrent), and the triangle area is
`3/2 = Δ₁² / (8 |sin(τ₂ - τ₁) sin(τ₃ - τ₂) sin(τ₁ - τ₃)|)`, whereas replacing `8` by `4` yields
`3 ≠ 3/2`. -/
theorem errata_threeLines_triangle_area_factor :
    let τ₁ : ℝ := 0
    let τ₂ : ℝ := Real.pi / 2
    let τ₃ : ℝ := Complex.arg ⟨-4 / 5, 3 / 5⟩
    let C₁ := ofLinePointAngle 0 τ₁
    let C₂ := ofLinePointAngle 0 τ₂
    let C₃ := ofLinePointAngle (WithLp.toLp 2 ![2, 0]) τ₃
    let A₁ := lineInter C₂ C₃
    let A₂ := lineInter C₃ C₁
    let A₃ := lineInter C₁ C₂
    let S := |(A₂ 0 - A₁ 0) * (A₃ 1 - A₁ 1) - (A₂ 1 - A₁ 1) * (A₃ 0 - A₁ 0)| / 2
    deltaBC C₁ C₂ C₃ ≠ 0 ∧ delta1 C₁ C₂ C₃ ≠ 0 ∧
      Real.sin (τ₂ - τ₁) ≠ 0 ∧ Real.sin (τ₃ - τ₂) ≠ 0 ∧ Real.sin (τ₁ - τ₃) ≠ 0 ∧
      S = 3 / 2 ∧
      delta1 C₁ C₂ C₃ ^ 2 /
          (8 * |Real.sin (τ₂ - τ₁) * Real.sin (τ₃ - τ₂) * Real.sin (τ₁ - τ₃)|) = S ∧
      delta1 C₁ C₂ C₃ ^ 2 /
          (4 * |Real.sin (τ₂ - τ₁) * Real.sin (τ₃ - τ₂) * Real.sin (τ₁ - τ₃)|) = 3 ∧
      delta1 C₁ C₂ C₃ ^ 2 /
          (4 * |Real.sin (τ₂ - τ₁) * Real.sin (τ₃ - τ₂) * Real.sin (τ₁ - τ₃)|) ≠ S := by
  intro τ₁ τ₂ τ₃ C₁ C₂ C₃ A₁ A₂ A₃ S
  let z : ℂ := ⟨-4 / 5, 3 / 5⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [z]
    norm_num
  have hcos3 : Real.cos τ₃ = -4 / 5 := by
    have h := Complex.norm_mul_cos_arg z
    rw [hz, one_mul] at h
    simpa [z, τ₃] using h
  have hsin3 : Real.sin τ₃ = 3 / 5 := by
    have h := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at h
    simpa [z, τ₃] using h
  have hψ1 : Real.sin (τ₂ - τ₁) = 1 := by
    dsimp only [τ₁, τ₂]; rw [sub_zero, Real.sin_pi_div_two]
  have hψ2 : Real.sin (τ₃ - τ₂) = 4 / 5 := by
    dsimp only [τ₂]
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos3]
    ring
  have hψ3 : Real.sin (τ₁ - τ₃) = -3 / 5 := by
    dsimp only [τ₁]; rw [zero_sub, Real.sin_neg, hsin3]; ring
  have hC1 : C₁ = mkCoeffs 0 0 (-1) 0 (by norm_num) := by
    dsimp only [C₁, τ₁]
    apply ext_coeffs
    · rw [ofLinePointAngle_a, mkCoeffs_a]
    · rw [ofLinePointAngle_b, mkCoeffs_b, Real.sin_zero]
    · rw [ofLinePointAngle_c, mkCoeffs_c, Real.cos_zero]
    · rw [ofLinePointAngle_d, mkCoeffs_d]; simp
  have hC2 : C₂ = mkCoeffs 0 1 0 0 (by norm_num) := by
    dsimp only [C₂, τ₂]
    apply ext_coeffs
    · rw [ofLinePointAngle_a, mkCoeffs_a]
    · rw [ofLinePointAngle_b, mkCoeffs_b, Real.sin_pi_div_two]
    · rw [ofLinePointAngle_c, mkCoeffs_c, Real.cos_pi_div_two]; ring
    · rw [ofLinePointAngle_d, mkCoeffs_d]; simp
  have hC3 : C₃ = mkCoeffs 0 (3 / 5) (4 / 5) (-12 / 5) (by norm_num) := by
    dsimp only [C₃]
    apply ext_coeffs
    · rw [ofLinePointAngle_a, mkCoeffs_a]
    · rw [ofLinePointAngle_b, mkCoeffs_b, hsin3]
    · rw [ofLinePointAngle_c, mkCoeffs_c, hcos3]; ring
    · rw [ofLinePointAngle_d, mkCoeffs_d, hsin3, hcos3]; simp; ring
  have hd1_val : delta1 C₁ C₂ C₃ = 12 / 5 := by
    rw [hC1, hC2, hC3, delta1_eq]
    simp only [mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    norm_num
  have hbc_val : deltaBC C₁ C₂ C₃ = 6 / 5 := by
    rw [hC1, hC2, hC3, deltaBC_eq]
    simp only [mkCoeffs_b, mkCoeffs_c]
    norm_num
  have hS_val : S = 3 / 2 := by
    dsimp only [S, A₁, A₂, A₃]
    rw [hC1, hC2, hC3]
    simp only [lineInter_apply_zero, lineInter_apply_one, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    norm_num
  rw [hd1_val, hbc_val, hψ1, hψ2, hψ3, hS_val]
  norm_num

/-! ### 3. Elliptic Isogonal Pencil Chord Distance -/

/-- For the non-degenerate elliptic-pencil triple `(C₁, C₂, C₃)` with `C₁ = unitCircle`,
`C₂ = (2, -1, 0, 0)`, and `C₃ = (1, 0, -2, 3)`, one has `Δ₄ = 2 ≠ 0`, `U = 1 > 0`, `G = 1 > 0`,
`U - 4 Q₁ Q₂ Q₃ = 1 > 0`, `F = 1/2` where `F = √((U - 4 Q₁ Q₂ Q₃) / (4 G))`, a genuine inhabited
isogonal circle (`c₀ = 0`), and two distinct common points `p₁ ≠ p₂` of the isogonal pencil with
`dist p₁ p₂ ^ 2 = 4 = (4 * F) ^ 2 ≠ (2 * F) ^ 2` (`dist p₁ p₂ = 4 * F ≠ 2 * F`). -/
theorem errata_isogonal_elliptic_chord_distance :
    let C₁ := unitCircle
    let C₂ := mkCoeffs 2 (-1) 0 0 (by norm_num)
    let C₃ := mkCoeffs 1 0 (-2) 3 (by norm_num)
    let F := Real.sqrt ((tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
      (4 * tripleG C₁ C₂ C₃))
    delta4 C₁ C₂ C₃ ≠ 0 ∧ 0 < tripleU C₁ C₂ C₃ ∧ 0 < tripleG C₁ C₂ C₃ ∧
      0 < tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ ∧
      F ^ 2 = (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
        (4 * tripleG C₁ C₂ C₃) ∧
      (∃ C₀ : OrientedCircle, IsIsogonal C₀ C₁ C₂ C₃ 0) ∧
      ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
        p₁ ≠ p₂ ∧ similarityAxisEval C₁ C₂ C₃ p₁ = 0 ∧ similarityAxisEval C₁ C₂ C₃ p₂ = 0 ∧
        (∀ (C₀ : OrientedCircle) (c₀ : ℝ), IsIsogonal C₀ C₁ C₂ C₃ c₀ → p₁ ∈ C₀ ∧ p₂ ∈ C₀) ∧
        dist p₁ p₂ ^ 2 = (4 * F) ^ 2 ∧ dist p₁ p₂ ^ 2 ≠ (2 * F) ^ 2 ∧
        dist p₁ p₂ = 4 * F ∧ dist p₁ p₂ ≠ 2 * F := by
  intro C₁ C₂ C₃ F
  have hQ1 : inversiveInvariant C₁ C₂ = 0 := by
    dsimp only [C₁, C₂]
    rw [inversiveInvariant_def, unitCircle_a, unitCircle_b, unitCircle_c, unitCircle_d,
      mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    norm_num
  have hQ2 : inversiveInvariant C₂ C₃ = 2 := by
    dsimp only [C₂, C₃]
    rw [inversiveInvariant_def, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d,
      mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    norm_num
  have hQ3 : inversiveInvariant C₃ C₁ = 1 := by
    dsimp only [C₃, C₁]
    rw [inversiveInvariant_def, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d,
      unitCircle_a, unitCircle_b, unitCircle_c, unitCircle_d]
    norm_num
  have hd4 : delta4 C₁ C₂ C₃ = 2 := by
    dsimp only [C₁, C₂, C₃]
    rw [delta4_eq, unitCircle_a, unitCircle_b, unitCircle_c, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c,
      mkCoeffs_a, mkCoeffs_b, mkCoeffs_c]
    norm_num
  have hU : tripleU C₁ C₂ C₃ = 1 := by
    rw [tripleU_def, hQ1, hQ2, hQ3]; norm_num
  have hG : tripleG C₁ C₂ C₃ = 1 := by
    rw [tripleG_def, hQ1, hQ2, hQ3]
    dsimp only [C₁, C₂, C₃]
    rw [unitCircle_a, mkCoeffs_a, mkCoeffs_a]
    norm_num
  have hF : F = 1 / 2 := by
    dsimp only [F]
    rw [hU, hQ1, hQ2, hQ3, hG]
    rw [show (1 - 4 * 0 * 2 * 1) / (4 * 1 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hpos : 0 < tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ := by
    rw [hU, hQ1]; norm_num
  have hGne : tripleG C₁ C₂ C₃ ≠ 0 := by rw [hG]; norm_num
  obtain ⟨p₁, p₂, hne, hs1, hs2, hd_sq, hall⟩ := isogonal_elliptic_common_points hGne hpos
  have hd_sq4 : dist p₁ p₂ ^ 2 = 4 := by
    rw [hd_sq, hU, hQ1, hG]; norm_num
  have hd_val : dist p₁ p₂ = 2 := by
    nlinarith [dist_nonneg (x := p₁) (y := p₂)]
  have hexC0 : ∃ C₀ : OrientedCircle, IsIsogonal C₀ C₁ C₂ C₃ 0 := by
    refine ⟨mkCoeffs 1 (-1) (-1) 1 (by norm_num), ?_⟩
    rw [isIsogonal_iff]
    dsimp only [C₁, C₂, C₃]
    simp only [inversiveInvariant_def, unitCircle_a, unitCircle_b, unitCircle_c, unitCircle_d,
      mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    norm_num
  refine ⟨by rw [hd4]; norm_num, by rw [hU]; norm_num, by rw [hG]; norm_num, hpos, ?_, hexC0,
    p₁, p₂, hne, hs1, hs2, hall, ?_, ?_, ?_, ?_⟩
  · rw [hF, hU, hQ1, hG]; norm_num
  · rw [hd_sq4, hF]; norm_num
  · rw [hd_sq4, hF]; norm_num
  · rw [hd_val, hF]; norm_num
  · rw [hd_val, hF]; norm_num

/-! ### 4. Appendix Intersecting-Line Configuration Angle-Sign Swap -/

/-- For the intersecting lines `C₁ = ofLinePointAngle 0 (-α)` and `C₂ = ofLinePointAngle 0 α`
together with `C₃ = ({-l₃ sin τ₃, l₃ cos τ₃, τ₃, k₃}).toOrientedCircle` at `α = π / 4`,
`τ₃ = π / 4`, `l₃ = 1`, `k₃ = 1` (satisfying `0 < Q₁ < 1`, `C₃.a ≠ 0`, and `U ≠ 0`),
`2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ - α) = -1 ≠ 1 = 1 - (1 + k₃ l₃) cos(τ₃ + α)` and
`2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ + α) = 1 ≠ -1 = 1 - (1 + k₃ l₃) cos(τ₃ - α)`. -/
theorem errata_appendix_intersecting_angle_swap :
    let α : ℝ := Real.pi / 4
    let τ₃ : ℝ := Real.pi / 4
    let l₃ : ℝ := 1
    let k₃ : ℝ := 1
    let C₁ := ofLinePointAngle 0 (-α)
    let C₂ := ofLinePointAngle 0 α
    let C₃ := (CurvatureElement.mk
      (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃ k₃).toOrientedCircle
    0 < inversiveInvariant C₁ C₂ ∧ inversiveInvariant C₁ C₂ < 1 ∧
      C₃.a ≠ 0 ∧ tripleU C₁ C₂ C₃ ≠ 0 ∧
      2 * inversiveInvariant C₂ C₃ = 1 - (1 + k₃ * l₃) * Real.cos (τ₃ - α) ∧
      2 * inversiveInvariant C₂ C₃ ≠ 1 - (1 + k₃ * l₃) * Real.cos (τ₃ + α) ∧
      2 * inversiveInvariant C₃ C₁ = 1 - (1 + k₃ * l₃) * Real.cos (τ₃ + α) ∧
      2 * inversiveInvariant C₃ C₁ ≠ 1 - (1 + k₃ * l₃) * Real.cos (τ₃ - α) := by
  intro α τ₃ l₃ k₃ C₁ C₂ C₃
  have hQ1 : inversiveInvariant C₁ C₂ = 1 / 2 := by
    dsimp only [C₁, C₂, α]
    rw [inversiveInvariant_ofLinePointAngle]
    have hsub : Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 := by ring
    rw [hsub, Real.cos_pi_div_two]
    norm_num
  have h2Q2 : 2 * inversiveInvariant C₂ C₃ = -1 := by
    dsimp only [C₂, C₃, α, τ₃, l₃, k₃]
    rw [inversiveInvariant_def, ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c,
      ofLinePointAngle_d, CurvatureElement.toOrientedCircle_a,
      CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
      CurvatureElement.toOrientedCircle_d]
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h2Q3 : 2 * inversiveInvariant C₃ C₁ = 1 := by
    dsimp only [C₃, C₁, α, τ₃, l₃, k₃]
    rw [inversiveInvariant_def, ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c,
      ofLinePointAngle_d, CurvatureElement.toOrientedCircle_a,
      CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
      CurvatureElement.toOrientedCircle_d]
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg,
      Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hQ2 : inversiveInvariant C₂ C₃ = -1 / 2 := by linarith
  have hQ3 : inversiveInvariant C₃ C₁ = 1 / 2 := by linarith
  have hU : tripleU C₁ C₂ C₃ = 3 / 4 := by
    rw [tripleU_def, hQ1, hQ2, hQ3]; norm_num
  have hcos_sub : Real.cos (τ₃ - α) = 1 := by
    dsimp only [τ₃, α]; rw [sub_self, Real.cos_zero]
  have hcos_add : Real.cos (τ₃ + α) = 0 := by
    dsimp only [τ₃, α]
    have hadd : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    rw [hadd, Real.cos_pi_div_two]
  have ha3 : C₃.a = 1 := by
    dsimp only [C₃, k₃]; rw [CurvatureElement.toOrientedCircle_a]
  rw [hQ1, ha3, hU, h2Q2, h2Q3, hcos_sub, hcos_add]
  dsimp only [k₃, l₃]
  norm_num

/-! ### 5. Appendix Parallel and Counter-Parallel Lines `U` Missing Factor `1/4` -/

/-- For distinct parallel tangent lines `C₁, C₂` (`τ₁ = τ₂ = 0`, `l₁ = 0 ≠ 1 = l₂`) and
counter-parallel counter-tangent line `C₂'` (`τ₂' = π`, `l₂ = 1`, `l₁ + l₂ ≠ 0`) paired with the
proper circle `C₃` of curvature `k₃ = 1 ≠ 0`, `tripleU C₁ C₂ C₃ = k₃² (l₁ - l₂)² / 4 = 1/4 ≠ 1 =
k₃² (l₁ - l₂)²` and `tripleU C₁ C₂' C₃ = k₃² (l₁ + l₂)² / 4 = 1/4 ≠ 1 = k₃² (l₁ + l₂)²`. -/
theorem errata_appendix_parallel_lines_tripleU_div_four :
    let τ₁ : ℝ := 0
    let l₁ : ℝ := 0
    let l₂ : ℝ := 1
    let τ₃ : ℝ := 0
    let l₃ : ℝ := 0
    let k₃ : ℝ := 1
    let C₁ := (CurvatureElement.mk
      (WithLp.toLp 2 ![-l₁ * Real.sin τ₁, l₁ * Real.cos τ₁]) τ₁ 0).toOrientedCircle
    let C₂ := (CurvatureElement.mk
      (WithLp.toLp 2 ![-l₂ * Real.sin τ₁, l₂ * Real.cos τ₁]) τ₁ 0).toOrientedCircle
    let C₂' := (CurvatureElement.mk
      (WithLp.toLp 2 ![-l₂ * Real.sin (τ₁ + Real.pi), l₂ * Real.cos (τ₁ + Real.pi)])
      (τ₁ + Real.pi) 0).toOrientedCircle
    let C₃ := (CurvatureElement.mk
      (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃ k₃).toOrientedCircle
    IsTangent C₁ C₂ ∧ C₁ ≠ C₂ ∧ IsCounterTangent C₁ C₂' ∧ C₁ ≠ -C₂' ∧
      C₁.a = 0 ∧ C₂.a = 0 ∧ C₂'.a = 0 ∧ C₃.a = k₃ ∧ k₃ ≠ 0 ∧
      tripleU C₁ C₂ C₃ = k₃ ^ 2 * (l₁ - l₂) ^ 2 / 4 ∧
      tripleU C₁ C₂ C₃ ≠ k₃ ^ 2 * (l₁ - l₂) ^ 2 ∧
      tripleU C₁ C₂' C₃ = k₃ ^ 2 * (l₁ + l₂) ^ 2 / 4 ∧
      tripleU C₁ C₂' C₃ ≠ k₃ ^ 2 * (l₁ + l₂) ^ 2 := by
  intro τ₁ l₁ l₂ τ₃ l₃ k₃ C₁ C₂ C₂' C₃
  have hC1 : C₁ = mkCoeffs 0 0 (-1) 0 (by norm_num) := by
    dsimp only [C₁, τ₁, l₁]
    apply ext_coeffs <;>
      simp [CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
        CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d,
        mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
  have hC2 : C₂ = mkCoeffs 0 0 (-1) 2 (by norm_num) := by
    dsimp only [C₂, τ₁, l₂]
    apply ext_coeffs <;>
      simp [CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
        CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d,
        mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
  have hC2' : C₂' = mkCoeffs 0 0 1 2 (by norm_num) := by
    dsimp only [C₂', τ₁, l₂]
    apply ext_coeffs <;>
      simp [CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
        CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d,
        mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
  have hC3 : C₃ = mkCoeffs 1 0 (-1) 0 (by norm_num) := by
    dsimp only [C₃, τ₃, l₃, k₃]
    apply ext_coeffs <;>
      simp [CurvatureElement.toOrientedCircle_a, CurvatureElement.toOrientedCircle_b,
        CurvatureElement.toOrientedCircle_c, CurvatureElement.toOrientedCircle_d,
        mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
  have hne12 : C₁ ≠ C₂ := by
    intro heq
    have hd := congrArg OrientedCircle.d heq
    rw [hC1, hC2, mkCoeffs_d, mkCoeffs_d] at hd
    norm_num at hd
  have hne12' : C₁ ≠ -C₂' := by
    intro heq
    have hd := congrArg OrientedCircle.d heq
    rw [hC1, hC2', neg_d, mkCoeffs_d, mkCoeffs_d] at hd
    norm_num at hd
  rw [hC1, hC2, hC2', hC3] at *
  simp only [isTangent_iff, isCounterTangent_iff, tripleU_def, inversiveInvariant_def,
    mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
  dsimp only [k₃, l₁, l₂]
  refine ⟨by norm_num, hne12, by norm_num, hne12', ?_⟩
  norm_num

/-! ### 6. Common Line Element Tangent-Angle Sign Error -/

/-- For the internally tangent proper circles `C₁ = unitCircle` (`a₁ = 1`, center `(0, 0)`) and
`C₂ = (2, -1, 0, 0)` (`a₂ = 2`, center `(1/2, 0)`), tangent at `p = (1, 0)`, the angle
`τ_paper = -π / 2` satisfies `(cos τ_paper, sin τ_paper) = ((a₂ c₁ - a₁ c₂)/(a₂ - a₁),
(a₁ b₂ - a₂ b₁)/(a₂ - a₁)) = (0, -1)` yet reverses the common tangent line (`ofLinePointAngle p
τ_paper = -ofLinePointAngle p τ_corr`, counter-tangent rather than tangent to `C₁, C₂`), fails to
reconstruct `C₁` or `C₂` via `(CurvatureElement.mk p τ_paper Cᵢ.a).toOrientedCircle ≠ Cᵢ`, and
satisfies `(CurvatureElement.mk p τ_paper (-C₁.a)).toOrientedCircle = -C₁ ≠ C₁`, whereas the
negated angle `τ_corr = π / 2` satisfies `(cos τ_corr, sin τ_corr) = ((a₁ c₂ - a₂ c₁)/(a₂ - a₁),
(a₂ b₁ - a₁ b₂)/(a₂ - a₁)) = (0, 1)` and reconstructs both `C₁` and `C₂`. -/
theorem errata_useful_formula1_tangent_angle_sign :
    let C₁ := unitCircle
    let C₂ := mkCoeffs 2 (-1) 0 0 (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(C₁.b - C₂.b) / (C₂.a - C₁.a), (C₁.c - C₂.c) / (C₂.a - C₁.a)]
    let τ_paper : ℝ := -Real.pi / 2
    let τ_corr : ℝ := Real.pi / 2
    IsTangent C₁ C₂ ∧ C₁.a ≠ 0 ∧ C₂.a ≠ 0 ∧ C₁.a ≠ C₂.a ∧ p ∈ C₁ ∧ p ∈ C₂ ∧
      Real.cos τ_paper = (C₂.a * C₁.c - C₁.a * C₂.c) / (C₂.a - C₁.a) ∧
      Real.sin τ_paper = (C₁.a * C₂.b - C₂.a * C₁.b) / (C₂.a - C₁.a) ∧
      (CurvatureElement.mk p τ_paper C₁.a).toOrientedCircle ≠ C₁ ∧
      (CurvatureElement.mk p τ_paper C₂.a).toOrientedCircle ≠ C₂ ∧
      (CurvatureElement.mk p τ_paper (-C₁.a)).toOrientedCircle = -C₁ ∧
      ofLinePointAngle p τ_paper = -ofLinePointAngle p τ_corr ∧
      ¬ IsTangent (ofLinePointAngle p τ_paper) C₁ ∧
      Real.cos τ_corr = (C₁.a * C₂.c - C₂.a * C₁.c) / (C₂.a - C₁.a) ∧
      Real.sin τ_corr = (C₂.a * C₁.b - C₁.a * C₂.b) / (C₂.a - C₁.a) ∧
      (CurvatureElement.mk p τ_corr C₁.a).toOrientedCircle = C₁ ∧
      (CurvatureElement.mk p τ_corr C₂.a).toOrientedCircle = C₂ ∧
      IsTangent (ofLinePointAngle p τ_corr) C₁ ∧
      IsTangent (ofLinePointAngle p τ_corr) C₂ := by
  intro C₁ C₂ p τ_paper τ_corr
  have hp0 : p 0 = 1 := by
    dsimp only [p, C₁, C₂]
    simp only [Matrix.cons_val_zero, unitCircle_a, unitCircle_b, mkCoeffs_a, mkCoeffs_b]
    norm_num
  have hp1 : p 1 = 0 := by
    dsimp only [p, C₁, C₂]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, unitCircle_a, unitCircle_c,
      mkCoeffs_a, mkCoeffs_c]
    norm_num
  have hpnorm : ‖p‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, hp0, hp1]
  have hcos_p : Real.cos τ_paper = 0 := by
    dsimp only [τ_paper]
    have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [hneg, Real.cos_neg, Real.cos_pi_div_two]
  have hsin_p : Real.sin τ_paper = -1 := by
    dsimp only [τ_paper]
    have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [hneg, Real.sin_neg, Real.sin_pi_div_two]
  have hcos_c : Real.cos τ_corr = 0 := by
    dsimp only [τ_corr]; exact Real.cos_pi_div_two
  have hsin_c : Real.sin τ_corr = 1 := by
    dsimp only [τ_corr]; exact Real.sin_pi_div_two
  have htan : IsTangent C₁ C₂ := by
    dsimp only [C₁, C₂]
    rw [isTangent_iff, inversiveInvariant_def, unitCircle_a, unitCircle_b, unitCircle_c,
      unitCircle_d, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    norm_num
  have hp_mem1 : p ∈ C₁ := by
    dsimp only [C₁]
    rw [mem_iff_eval_eq_zero, eval_def, hpnorm, hp0, hp1, unitCircle_a, unitCircle_b,
      unitCircle_c, unitCircle_d]
    norm_num
  have hp_mem2 : p ∈ C₂ := by
    dsimp only [C₂]
    rw [mem_iff_eval_eq_zero, eval_def, hpnorm, hp0, hp1, mkCoeffs_a, mkCoeffs_b,
      mkCoeffs_c, mkCoeffs_d]
    norm_num
  have hne_p1 : (CurvatureElement.mk p τ_paper C₁.a).toOrientedCircle ≠ C₁ := by
    intro heq
    have hb := congrArg OrientedCircle.b heq
    rw [CurvatureElement.toOrientedCircle_b, hp0, hsin_p] at hb
    dsimp only [C₁] at hb
    rw [unitCircle_a, unitCircle_b] at hb
    norm_num at hb
  have hne_p2 : (CurvatureElement.mk p τ_paper C₂.a).toOrientedCircle ≠ C₂ := by
    intro heq
    have hb := congrArg OrientedCircle.b heq
    rw [CurvatureElement.toOrientedCircle_b, hp0, hsin_p] at hb
    dsimp only [C₂] at hb
    rw [mkCoeffs_a, mkCoeffs_b] at hb
    norm_num at hb
  have heq_neg1 : (CurvatureElement.mk p τ_paper (-C₁.a)).toOrientedCircle = -C₁ := by
    dsimp only [C₁]
    apply ext_coeffs
    · rw [CurvatureElement.toOrientedCircle_a, neg_a]
    · rw [CurvatureElement.toOrientedCircle_b, neg_b, hp0, hsin_p, unitCircle_a, unitCircle_b]
      norm_num
    · rw [CurvatureElement.toOrientedCircle_c, neg_c, hp1, hcos_p, unitCircle_a, unitCircle_c]
      norm_num
    · rw [CurvatureElement.toOrientedCircle_d, neg_d, hp0, hp1, hsin_p, hcos_p, unitCircle_a,
        unitCircle_d]
      norm_num
  have hline_neg : ofLinePointAngle p τ_paper = -ofLinePointAngle p τ_corr := by
    apply ext_coeffs
    · rw [ofLinePointAngle_a, neg_a, ofLinePointAngle_a, neg_zero]
    · rw [ofLinePointAngle_b, neg_b, ofLinePointAngle_b, hsin_p, hsin_c]
    · rw [ofLinePointAngle_c, neg_c, ofLinePointAngle_c, hcos_p, hcos_c]; ring
    · rw [ofLinePointAngle_d, neg_d, ofLinePointAngle_d, hsin_p, hcos_p, hsin_c, hcos_c]; ring
  have heq_c1 : (CurvatureElement.mk p τ_corr C₁.a).toOrientedCircle = C₁ := by
    dsimp only [C₁]
    apply ext_coeffs
    · rw [CurvatureElement.toOrientedCircle_a]
    · rw [CurvatureElement.toOrientedCircle_b, hp0, hsin_c, unitCircle_a, unitCircle_b]; norm_num
    · rw [CurvatureElement.toOrientedCircle_c, hp1, hcos_c, unitCircle_a, unitCircle_c]; norm_num
    · rw [CurvatureElement.toOrientedCircle_d, hp0, hp1, hsin_c, hcos_c, unitCircle_a,
        unitCircle_d]
      norm_num
  have heq_c2 : (CurvatureElement.mk p τ_corr C₂.a).toOrientedCircle = C₂ := by
    dsimp only [C₂]
    apply ext_coeffs
    · rw [CurvatureElement.toOrientedCircle_a]
    · rw [CurvatureElement.toOrientedCircle_b, hp0, hsin_c, mkCoeffs_a, mkCoeffs_b]; norm_num
    · rw [CurvatureElement.toOrientedCircle_c, hp1, hcos_c, mkCoeffs_a, mkCoeffs_c]; norm_num
    · rw [CurvatureElement.toOrientedCircle_d, hp0, hp1, hsin_c, hcos_c, mkCoeffs_a, mkCoeffs_d]
      norm_num
  have hline_tan1 : IsTangent (ofLinePointAngle p τ_corr) C₁ := by
    dsimp only [C₁]
    rw [isTangent_iff, inversiveInvariant_def, ofLinePointAngle_a, ofLinePointAngle_b,
      ofLinePointAngle_c, ofLinePointAngle_d, hp0, hp1, hsin_c, hcos_c, unitCircle_a,
      unitCircle_b, unitCircle_c, unitCircle_d]
    norm_num
  have hline_tan2 : IsTangent (ofLinePointAngle p τ_corr) C₂ := by
    dsimp only [C₂]
    rw [isTangent_iff, inversiveInvariant_def, ofLinePointAngle_a, ofLinePointAngle_b,
      ofLinePointAngle_c, ofLinePointAngle_d, hp0, hp1, hsin_c, hcos_c, mkCoeffs_a, mkCoeffs_b,
      mkCoeffs_c, mkCoeffs_d]
    norm_num
  have hline_not_tan1 : ¬ IsTangent (ofLinePointAngle p τ_paper) C₁ := by
    rw [hline_neg, isTangent_iff, inversiveInvariant_neg_left, isTangent_iff.mp hline_tan1]
    norm_num
  refine ⟨htan, ?_, ?_, ?_, hp_mem1, hp_mem2, ?_, ?_, hne_p1, hne_p2, heq_neg1, hline_neg,
    hline_not_tan1, ?_, ?_, heq_c1, heq_c2, hline_tan1, hline_tan2⟩
  · dsimp only [C₁]; rw [unitCircle_a]; norm_num
  · dsimp only [C₂]; rw [mkCoeffs_a]; norm_num
  · dsimp only [C₁, C₂]; rw [unitCircle_a, mkCoeffs_a]; norm_num
  · dsimp only [C₁, C₂]; rw [hcos_p, unitCircle_a, unitCircle_c, mkCoeffs_a, mkCoeffs_c]; norm_num
  · dsimp only [C₁, C₂]; rw [hsin_p, unitCircle_a, unitCircle_b, mkCoeffs_a, mkCoeffs_b]; norm_num
  · dsimp only [C₁, C₂]; rw [hcos_c, unitCircle_a, unitCircle_c, mkCoeffs_a, mkCoeffs_c]; norm_num
  · dsimp only [C₁, C₂]; rw [hsin_c, unitCircle_a, unitCircle_b, mkCoeffs_a, mkCoeffs_b]; norm_num

end Papers.arxiv_2601_05795
