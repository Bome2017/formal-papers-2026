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
public import Papers.arxiv_2601_05795.ApolloniusGeneral

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degenerate (`U = 0`), Point-Circle, and Descartes Configurations

Formalization of the degenerate `U = 0` Apollonius configurations (single-common-point `OnePT`
solver, coinciding/reversed circles, concentric circles and hyperbolic pencils, parallel and
counter-parallel lines and parabolic pencils, concurrent lines and elliptic pencils), point-circle
specialization, and Descartes' three-circles theorem from Alexey Kurnosenko,
*"Apollonius problem in terms of oriented circles"* (`arXiv:2601.05795v1`), proved under standard
Lean axioms.

## Main declarations

* Single-common-point (`OnePT`) configuration: `mem_radicalCenter_of_onePt`,
  `existsUnique_common_point_of_onePt`, `onePtSolution`, `isTangent_onePtSolution`,
  `tripleW_pos_of_onePt_tripleV_eq_zero`, `not_apollonius_of_onePt_tripleV_eq_zero`,
  `onePt_apollonius_iff`.
* Coincident, concentric, parallel/parabolic, and concurrent/elliptic pencils:
  `not_isTangent_of_eq_neg`, `apollonius_of_eq_fst_snd`, `not_apollonius_of_concentric`,
  `not_apollonius_of_invertIn_concentric`, `apollonius_equally_directed_lines`,
  `not_apollonius_parallel_lines_of_counter`, `apollonius_invertIn_equally_directed_lines`,
  `not_apollonius_invertIn_parallel_lines_of_counter`, `not_apollonius_concurrent_lines`,
  `not_apollonius_two_common_points`.
* Point-circle specialization (`isTangent_toOrientedCircle_iff`, `pointCircle_apollonius_iff`)
  and Descartes' three-circles theorem (`descartes_invariants`, `descartes_three_circles`,
  `descartes_reversed_double_solution`).

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  - Degenerate `U = 0` classification and `\eqref{OnePT}` solver: lines 1566–1714.
  - Point-circle specialization: lines 1717–1731.
  - Descartes' three-circles theorem `\eqref{DesCartes}` and reversed double root:
    lines 1736–1770.
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### Section 3: Degenerate `U = 0` Classification and `OnePT` Solver -/

section DegenerateUZero

/-- If `delta4 C₁ C₂ C₃ ≠ 0`, not all three circles can be straight lines. -/
theorem not_all_lines_of_delta4_ne_zero {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) : C₁.a ≠ 0 ∨ C₂.a ≠ 0 ∨ C₃.a ≠ 0 := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2, h3⟩
  apply hd4; rw [delta4_eq, h1, h2, h3]; ring

/-- In the single-common-point (`OnePT`) configuration (`tripleU = 0` and `delta4 ≠ 0`),
`radicalCenter C₁ C₂ C₃` lies on all three circles. -/
theorem mem_radicalCenter_of_onePt {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    radicalCenter C₁ C₂ C₃ ∈ C₁ ∧ radicalCenter C₁ C₂ C₃ ∈ C₂ ∧
      radicalCenter C₁ C₂ C₃ ∈ C₃ := by
  simp only [mem_iff_eval_eq_zero, eval_radicalCenter_fst hd4, eval_radicalCenter_snd hd4,
    eval_radicalCenter_thd hd4, hU, mul_zero, zero_div, and_self]

/-- Whenever `delta4 C₁ C₂ C₃ ≠ 0`, any point common to `C₁, C₂, C₃` equals
`radicalCenter C₁ C₂ C₃`. -/
theorem eq_radicalCenter_of_mem_all {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp₁ : p ∈ C₁) (hp₂ : p ∈ C₂) (hp₃ : p ∈ C₃) :
    p = radicalCenter C₁ C₂ C₃ := by
  rw [mem_iff_eval_eq_zero, eval_def] at hp₁ hp₂ hp₃
  have hx : p 0 * delta4 C₁ C₂ C₃ = -delta2 C₁ C₂ C₃ := by
    rw [delta4_eq, delta2_eq]
    linear_combination
      -((C₂.a * C₃.c - C₃.a * C₂.c) / 2) * hp₁ +
        ((C₁.a * C₃.c - C₃.a * C₁.c) / 2) * hp₂ -
        ((C₁.a * C₂.c - C₂.a * C₁.c) / 2) * hp₃
  have hy : p 1 * delta4 C₁ C₂ C₃ = -delta3 C₁ C₂ C₃ := by
    rw [delta4_eq, delta3_eq]
    linear_combination
      ((C₂.a * C₃.b - C₃.a * C₂.b) / 2) * hp₁ -
        ((C₁.a * C₃.b - C₃.a * C₁.b) / 2) * hp₂ +
        ((C₁.a * C₂.b - C₂.a * C₁.b) / 2) * hp₃
  ext i; fin_cases i
  · change p 0 = radicalCenter C₁ C₂ C₃ 0
    rw [radicalCenter_apply_zero]; field_simp [hd4]; linarith [hx]
  · change p 1 = radicalCenter C₁ C₂ C₃ 1
    rw [radicalCenter_apply_one]; field_simp [hd4]; linarith [hy]

/-- In the `OnePT` configuration (`tripleU = 0` and `delta4 ≠ 0`), `radicalCenter C₁ C₂ C₃` is
the unique point common to `C₁, C₂, C₃`. -/
theorem existsUnique_common_point_of_onePt {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ ∧ p ∈ C₃ :=
  ⟨radicalCenter C₁ C₂ C₃, mem_radicalCenter_of_onePt hU hd4,
    fun _ ⟨h1, h2, h3⟩ => eq_radicalCenter_of_mem_all hd4 h1 h2 h3⟩

private lemma delta4_row_comb_fst (C₁ C₂ C₃ : OrientedCircle) :
    C₁.a * deltaBC C₁ C₂ C₃ - C₁.b * deltaAC C₁ C₂ C₃ + C₁.c * deltaAB C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ := by rw [deltaBC_eq, deltaAC_eq, deltaAB_eq, delta4_eq]; ring

private lemma delta4_row_comb_snd (C₁ C₂ C₃ : OrientedCircle) :
    C₂.a * deltaBC C₁ C₂ C₃ - C₂.b * deltaAC C₁ C₂ C₃ + C₂.c * deltaAB C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ := by rw [deltaBC_eq, deltaAC_eq, deltaAB_eq, delta4_eq]; ring

private lemma delta4_row_comb_thd (C₁ C₂ C₃ : OrientedCircle) :
    C₃.a * deltaBC C₁ C₂ C₃ - C₃.b * deltaAC C₁ C₂ C₃ + C₃.c * deltaAB C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ := by rw [deltaBC_eq, deltaAC_eq, deltaAB_eq, delta4_eq]; ring

/-- Converse Cramer syzygy: when `delta4 C₁ C₂ C₃ ≠ 0`, any circle `C₀` satisfying the three
Cramer equations for `(C₀.b, C₀.c, C₀.d)` is tangent to `C₁, C₂, C₃`. -/
private lemma sys3_of_cramer {C₀ C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hb : C₀.b * delta4 C₁ C₂ C₃ = C₀.a * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃)
    (hc : C₀.c * delta4 C₁ C₂ C₃ = C₀.a * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃)
    (hd : C₀.d * delta4 C₁ C₂ C₃ = C₀.a * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) :
    IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ := by
  rw [sys3_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hd4
    linear_combination 2 * C₁.b * hb + 2 * C₁.c * hc - C₁.a * hd -
      C₀.a * delta_row_syzygy_fst C₁ C₂ C₃ + 2 * delta4_row_comb_fst C₁ C₂ C₃
  · apply mul_right_cancel₀ hd4
    linear_combination 2 * C₂.b * hb + 2 * C₂.c * hc - C₂.a * hd -
      C₀.a * delta_row_syzygy_snd C₁ C₂ C₃ + 2 * delta4_row_comb_snd C₁ C₂ C₃
  · apply mul_right_cancel₀ hd4
    linear_combination 2 * C₃.b * hb + 2 * C₃.c * hc - C₃.a * hd -
      C₀.a * delta_row_syzygy_thd C₁ C₂ C₃ + 2 * delta4_row_comb_thd C₁ C₂ C₃

/-- Normalization identity `b₀² + c₀² - a₀ d₀ = 1` for the `OnePT` Apollonius solver. -/
theorem onePtSolution_norm {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    let a₀ := tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃)
    ((a₀ * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃) / delta4 C₁ C₂ C₃) ^ 2 +
      ((a₀ * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃) / delta4 C₁ C₂ C₃) ^ 2 -
      a₀ * ((a₀ * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) / delta4 C₁ C₂ C₃) = 1 := by
  intro a₀
  have hquad : delta2 C₁ C₂ C₃ ^ 2 + delta3 C₁ C₂ C₃ ^ 2 -
      delta1 C₁ C₂ C₃ * delta4 C₁ C₂ C₃ = 0 := by
    linarith [four_mul_tripleU_eq_deltas C₁ C₂ C₃, hU]
  have hWG : tripleW C₁ C₂ C₃ + triplePPerp C₁ C₂ C₃ = tripleG C₁ C₂ C₃ := by
    rw [tripleW_def, triplePPerp_def, tripleG_def]; ring
  have hconst : deltaAC C₁ C₂ C₃ ^ 2 + deltaAB C₁ C₂ C₃ ^ 2 - delta4 C₁ C₂ C₃ ^ 2 =
      4 * tripleW C₁ C₂ C₃ := by
    linear_combination
      -4 * tripleG_eq_deltas C₁ C₂ C₃ + four_mul_triplePPerp_eq_delta4_sq C₁ C₂ C₃ - 4 * hWG
  have hV_comb : tripleV C₁ C₂ C₃ * deltaBC C₁ C₂ C₃ -
      tripleVb C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ + tripleVc C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ =
      (tripleU C₁ C₂ C₃ - 4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
        inversiveInvariant C₃ C₁) * delta4 C₁ C₂ C₃ := by
    simp only [tripleV_def, tripleVb_def, tripleVc_def, tripleWeight_def]
    set Q₁ := inversiveInvariant C₁ C₂
    set Q₂ := inversiveInvariant C₂ C₃
    set Q₃ := inversiveInvariant C₃ C₁
    set w₂ := Q₂ * (Q₂ - Q₃ - Q₁)
    set w₃ := Q₃ * (Q₃ - Q₁ - Q₂)
    set w₁ := Q₁ * (Q₁ - Q₂ - Q₃)
    have hw : w₂ + w₃ + w₁ = tripleU C₁ C₂ C₃ - 4 * Q₁ * Q₂ * Q₃ := by
      dsimp only [w₂, w₃, w₁]; rw [tripleU_def]; ring
    linear_combination w₂ * delta4_row_comb_fst C₁ C₂ C₃ +
      w₃ * delta4_row_comb_snd C₁ C₂ C₃ + w₁ * delta4_row_comb_thd C₁ C₂ C₃ +
      delta4 C₁ C₂ C₃ * hw
  have hlinV : tripleV C₁ C₂ C₃ *
      (-2 * delta2 C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ + 2 * delta3 C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ +
        2 * delta4 C₁ C₂ C₃ * deltaBC C₁ C₂ C₃) = -8 * tripleV C₁ C₂ C₃ ^ 2 := by
    have hbV := tripleBV_b C₁ C₂ C₃
    have hcV := tripleBV_c C₁ C₂ C₃
    have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃
    rw [hU] at hbV hcV hVW hV_comb
    linear_combination
      -2 * deltaAC C₁ C₂ C₃ * hbV + 2 * deltaAB C₁ C₂ C₃ * hcV +
        2 * delta4 C₁ C₂ C₃ * hV_comb + 8 * hVW
  have hlin : -2 * delta2 C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ +
      2 * delta3 C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ +
      2 * delta4 C₁ C₂ C₃ * deltaBC C₁ C₂ C₃ = -8 * tripleV C₁ C₂ C₃ :=
    mul_left_cancel₀ hV (by linear_combination hlinV)
  have hnum :
      (a₀ * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃) ^ 2 +
        (a₀ * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃) ^ 2 -
        a₀ * delta4 C₁ C₂ C₃ * (a₀ * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) -
        delta4 C₁ C₂ C₃ ^ 2 = 0 := by
    have ha0 : 2 * tripleV C₁ C₂ C₃ * a₀ = tripleW C₁ C₂ C₃ := by
      dsimp only [a₀]; field_simp [hV]
    linear_combination a₀ ^ 2 * hquad + a₀ * hlin + hconst - 4 * ha0
  field_simp [hd4]
  linarith [hnum]

/-- Unique Apollonius circle in the `OnePT` configuration (`tripleU = 0`, `delta4 ≠ 0`) when
`tripleV ≠ 0`. -/
def onePtSolution (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ = 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) : OrientedCircle :=
  let a₀ := tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃)
  mkCoeffs a₀ ((a₀ * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃) / delta4 C₁ C₂ C₃)
    ((a₀ * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃) / delta4 C₁ C₂ C₃)
    ((a₀ * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) / delta4 C₁ C₂ C₃)
    (onePtSolution_norm hU hd4 hV)

theorem onePtSolution_def (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ = 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    onePtSolution C₁ C₂ C₃ hU hd4 hV =
      let a₀ := tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃)
      mkCoeffs a₀ ((a₀ * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃) / delta4 C₁ C₂ C₃)
        ((a₀ * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃) / delta4 C₁ C₂ C₃)
        ((a₀ * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) / delta4 C₁ C₂ C₃)
        (onePtSolution_norm hU hd4 hV) := by rfl

@[simp, grind =]
theorem onePtSolution_a (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ = 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    (onePtSolution C₁ C₂ C₃ hU hd4 hV).a = tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃) :=
  mkCoeffs_a ..

@[simp, grind =]
theorem onePtSolution_b (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ = 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    (onePtSolution C₁ C₂ C₃ hU hd4 hV).b =
      (tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃) * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃) /
        delta4 C₁ C₂ C₃ :=
  mkCoeffs_b ..

@[simp, grind =]
theorem onePtSolution_c (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ = 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    (onePtSolution C₁ C₂ C₃ hU hd4 hV).c =
      (tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃) * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃) /
        delta4 C₁ C₂ C₃ :=
  mkCoeffs_c ..

@[simp, grind =]
theorem onePtSolution_d (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ = 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    (onePtSolution C₁ C₂ C₃ hU hd4 hV).d =
      (tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃) * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) /
        delta4 C₁ C₂ C₃ :=
  mkCoeffs_d ..

/-- Radical-center coordinate form of `onePtSolution.b` and `onePtSolution.c`
(`-a₀ X̄ - Δ_{ac}/Δ₄` and `-a₀ Ȳ + Δ_{ab}/Δ₄`). -/
theorem onePtSolution_bc_eq_radicalCenter (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    let sol := onePtSolution C₁ C₂ C₃ hU hd4 hV
    sol.b = -sol.a * radicalCenter C₁ C₂ C₃ 0 - deltaAC C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ∧
    sol.c = -sol.a * radicalCenter C₁ C₂ C₃ 1 + deltaAB C₁ C₂ C₃ / delta4 C₁ C₂ C₃ := by
  intro sol; dsimp only [sol]
  exact ⟨by rw [onePtSolution_a, onePtSolution_b, radicalCenter_apply_zero]; ring,
    by rw [onePtSolution_a, onePtSolution_c, radicalCenter_apply_one]; ring⟩

/-- Proper-circle normalization form of `onePtSolution.d` (`(b₀² + c₀² - 1) / a₀`) when
`a₀ ≠ 0`. -/
theorem onePtSolution_d_eq_of_a_ne_zero {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0)
    (ha : (onePtSolution C₁ C₂ C₃ hU hd4 hV).a ≠ 0) :
    let sol := onePtSolution C₁ C₂ C₃ hU hd4 hV
    sol.d = (sol.b ^ 2 + sol.c ^ 2 - 1) / sol.a := by
  intro sol
  exact eq_div_of_mul_eq ha (by dsimp only [sol]; linarith [sol.norm_eq])

/-- `onePtSolution` is tangent to `C₁, C₂, C₃`. -/
theorem isTangent_onePtSolution (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ ≠ 0) :
    let sol := onePtSolution C₁ C₂ C₃ hU hd4 hV
    IsTangent sol C₁ ∧ IsTangent sol C₂ ∧ IsTangent sol C₃ := by
  dsimp only
  apply sys3_of_cramer hd4
  · rw [onePtSolution_a, onePtSolution_b, div_mul_cancel₀ _ hd4]
  · rw [onePtSolution_a, onePtSolution_c, div_mul_cancel₀ _ hd4]
  · rw [onePtSolution_a, onePtSolution_d, div_mul_cancel₀ _ hd4]

private lemma tripleW_pos_of_onePt_q12_zero {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hq1 : inversiveInvariant C₁ C₂ = 0) : 0 < tripleW C₁ C₂ C₃ := by
  have hU_eq := tripleU_def C₁ C₂ C₃
  rw [hq1, hU] at hU_eq
  have hq_sq : (inversiveInvariant C₂ C₃ - inversiveInvariant C₃ C₁) ^ 2 = 0 := by
    linarith [hU_eq]
  have hq23 : inversiveInvariant C₃ C₁ = inversiveInvariant C₂ C₃ := by
    linarith [sq_eq_zero_iff.mp hq_sq]
  have hP := four_mul_triplePPerp_eq_delta4_sq C₁ C₂ C₃
  rw [triplePPerp_def, hq1, hq23] at hP
  have hP_fac :
      4 * ((C₁.a - C₂.a) ^ 2 * inversiveInvariant C₂ C₃ * (1 - inversiveInvariant C₂ C₃)) =
        delta4 C₁ C₂ C₃ ^ 2 := by linear_combination hP
  have hd4_sq : delta4 C₁ C₂ C₃ ^ 2 ≠ 0 := pow_ne_zero 2 hd4
  have hprod_ne :
      (C₁.a - C₂.a) ^ 2 * inversiveInvariant C₂ C₃ * (1 - inversiveInvariant C₂ C₃) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hP_fac; exact hd4_sq hP_fac.symm
  have ha_ne : (C₁.a - C₂.a) ^ 2 ≠ 0 := fun hz => hprod_ne (by rw [hz, zero_mul, zero_mul])
  have hq2_ne : inversiveInvariant C₂ C₃ ≠ 0 := fun hz =>
    hprod_ne (by rw [hz, mul_zero, zero_mul])
  have hW : tripleW C₁ C₂ C₃ = inversiveInvariant C₂ C₃ ^ 2 * (C₁.a - C₂.a) ^ 2 := by
    rw [tripleW_def, hq1, hq23]; ring
  rw [hW]
  exact mul_pos (sq_pos_of_ne_zero hq2_ne) (lt_of_le_of_ne (sq_nonneg _) ha_ne.symm)

/-- In the `OnePT` configuration (`tripleU = 0`, `delta4 ≠ 0`), if `tripleV = 0` then
`0 < tripleW`. -/
theorem tripleW_pos_of_onePt_tripleV_eq_zero {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ = 0) :
    0 < tripleW C₁ C₂ C₃ := by
  have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃
  rw [hU, hV] at hVW
  have hqqq : inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ C₁ = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hd4)
  rcases mul_eq_zero.mp hqqq with hq12 | hq3
  · rcases mul_eq_zero.mp hq12 with hq1 | hq2
    · exact tripleW_pos_of_onePt_q12_zero hU hd4 hq1
    · rw [← tripleW_cycle]
      exact tripleW_pos_of_onePt_q12_zero (by rwa [tripleU_cycle]) (by rwa [delta4_cycle]) hq2
  · rw [← tripleW_cycle, ← tripleW_cycle]
    exact tripleW_pos_of_onePt_q12_zero (by rwa [tripleU_cycle, tripleU_cycle])
      (by rwa [delta4_cycle, delta4_cycle]) hq3

/-- When `tripleU = 0`, `delta4 ≠ 0`, and `tripleV = 0`, no oriented Apollonius circle exists. -/
theorem not_apollonius_of_onePt_tripleV_eq_zero {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ = 0)
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) := by
  rintro ⟨h1, h2, h3⟩
  have heq := eqUVW_of_sys3 h1 h2 h3
  rw [hU, hV] at heq
  linarith [tripleW_pos_of_onePt_tripleV_eq_zero hU hd4 hV]

/-- Complete characterization of Apollonius solutions in the `OnePT` configuration
(`tripleU = 0` and `delta4 ≠ 0`): a solution exists iff `tripleV ≠ 0`, in which case it is
uniquely given by `onePtSolution`. -/
theorem onePt_apollonius_iff {C₀ C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ ↔
      ∃ hV : tripleV C₁ C₂ C₃ ≠ 0, C₀ = onePtSolution C₁ C₂ C₃ hU hd4 hV := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hV : tripleV C₁ C₂ C₃ = 0
    · exact False.elim (not_apollonius_of_onePt_tripleV_eq_zero hU hd4 hV C₀ ⟨h1, h2, h3⟩)
    · refine ⟨hV, ?_⟩
      have heq := eqUVW_of_sys3 h1 h2 h3
      rw [hU, zero_mul, zero_sub] at heq
      have ha : C₀.a = tripleW C₁ C₂ C₃ / (2 * tripleV C₁ C₂ C₃) := by field_simp [hV]; linarith
      obtain ⟨hb, hc, hd⟩ := solveLin_div_of_sys3 hd4 h1 h2 h3
      exact ext_coeffs (by rw [onePtSolution_a, ha]) (by rw [onePtSolution_b, ← ha, hb])
        (by rw [onePtSolution_c, ← ha, hc]) (by rw [onePtSolution_d, ← ha, hd])
  · rintro ⟨hV, rfl⟩
    exact isTangent_onePtSolution C₁ C₂ C₃ hU hd4 hV

/-- If two given circles are reversals of each other (`C₁ = -C₂`), no circle can be tangent to
both (any circle tangent to `C₁` is counter-tangent to `C₂`). -/
theorem not_isTangent_of_eq_neg {C₀ C₁ C₂ : OrientedCircle} (hrev : C₁ = -C₂) :
    ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂) := by
  rintro ⟨h1, h2⟩
  rw [hrev, isTangent_iff, inversiveInvariant_neg_right, isTangent_iff.mp h2] at h1
  norm_num at h1

/-- If two given circles coincide (`C₁ = C₂`), the three-circle tangency problem reduces to the
two-circle tangency family for `(C₁, C₃)`. -/
theorem apollonius_of_eq_fst_snd {C₀ C₁ C₂ C₃ : OrientedCircle} (heq : C₁ = C₂) :
    (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔
      (IsTangent C₀ C₁ ∧ IsTangent C₀ C₃) := by
  subst heq; tauto

/-- Three pairwise distinct concentric proper circles admit no common tangent oriented circle. -/
theorem not_apollonius_of_concentric {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (ha₃ : C₃.a ≠ 0)
    (hc₁₂ : C₁.center = C₂.center) (hc₂₃ : C₂.center = C₃.center)
    (hne₁₂ : C₁ ≠ C₂) (hne₂₃ : C₂ ≠ C₃) (hne₃₁ : C₃ ≠ C₁)
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) := by
  rintro ⟨h1, h2, h3⟩
  set A := -2 * C₁.center 0 * C₀.b - 2 * C₁.center 1 * C₀.c - C₀.d -
    C₀.a * (C₁.center 0 ^ 2 + C₁.center 1 ^ 2)
  have hquad : ∀ {C : OrientedCircle}, C.a ≠ 0 → C.center = C₁.center → IsTangent C₀ C →
      A * C.a ^ 2 - 2 * C.a + C₀.a = 0 := by
    intro C ha hc hT
    have hC := ofCenterCurvature_eq_self ha
    have hb : C.b = -C.a * C₁.center 0 := by
      have := congr_arg OrientedCircle.b hC; rw [ofCenterCurvature_b, hc] at this; exact this.symm
    have hcc : C.c = -C.a * C₁.center 1 := by
      have := congr_arg OrientedCircle.c hC; rw [ofCenterCurvature_c, hc] at this; exact this.symm
    have hd : C.d = C.a * (C₁.center 0 ^ 2 + C₁.center 1 ^ 2) - 1 / C.a := by
      have := congr_arg OrientedCircle.d hC; rw [ofCenterCurvature_d, hc] at this; exact this.symm
    have hlin := (isTangent_iff_linear C₀ C).mp hT
    rw [hb, hcc, hd] at hlin
    dsimp only [A]
    field_simp [ha] at hlin ⊢
    linarith
  have hq1 := hquad ha₁ rfl h1
  have hq2 := hquad ha₂ hc₁₂.symm h2
  have hq3 := hquad ha₃ (hc₁₂.trans hc₂₃).symm h3
  have ha12 : C₁.a ≠ C₂.a := fun heq => hne₁₂ <| by
    rw [← ofCenterCurvature_eq_self ha₁, ← ofCenterCurvature_eq_self ha₂]; simp only [hc₁₂, heq]
  have ha23 : C₂.a ≠ C₃.a := fun heq => hne₂₃ <| by
    rw [← ofCenterCurvature_eq_self ha₂, ← ofCenterCurvature_eq_self ha₃]; simp only [hc₂₃, heq]
  have ha31 : C₃.a ≠ C₁.a := fun heq => hne₃₁ <| by
    rw [← ofCenterCurvature_eq_self ha₃, ← ofCenterCurvature_eq_self ha₁]
    simp only [hc₁₂, hc₂₃, heq]
  have hd12 : A * (C₁.a + C₂.a) - 2 = 0 :=
    (mul_eq_zero.mp (show (C₁.a - C₂.a) * (A * (C₁.a + C₂.a) - 2) = 0 by
      linear_combination hq1 - hq2)).resolve_left (sub_ne_zero.mpr ha12)
  have hd23 : A * (C₂.a + C₃.a) - 2 = 0 :=
    (mul_eq_zero.mp (show (C₂.a - C₃.a) * (A * (C₂.a + C₃.a) - 2) = 0 by
      linear_combination hq2 - hq3)).resolve_left (sub_ne_zero.mpr ha23)
  have hA0 : A = 0 :=
    (mul_eq_zero.mp (show A * (C₁.a - C₃.a) = 0 by
      linear_combination hd12 - hd23)).resolve_right (sub_ne_zero.mpr ha31.symm)
  rw [hA0, zero_mul] at hd12
  linarith

/-- Inverse image of three pairwise distinct concentric circles (hyperbolic pencil) admits no
oriented Apollonius solution. -/
theorem not_apollonius_of_invertIn_concentric (Cstar : OrientedCircle)
    {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (ha₃ : C₃.a ≠ 0)
    (hc₁₂ : C₁.center = C₂.center) (hc₂₃ : C₂.center = C₃.center)
    (hne₁₂ : C₁ ≠ C₂) (hne₂₃ : C₂ ≠ C₃) (hne₃₁ : C₃ ≠ C₁)
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ (invertIn Cstar C₁) ∧ IsTangent C₀ (invertIn Cstar C₂) ∧
      IsTangent C₀ (invertIn Cstar C₃)) := by
  rintro ⟨h1, h2, h3⟩
  apply not_apollonius_of_concentric ha₁ ha₂ ha₃ hc₁₂ hc₂₃ hne₁₂ hne₂₃ hne₃₁
    (invertIn Cstar C₀)
  refine ⟨?_, ?_, ?_⟩
  · rw [isTangent_iff, ← inversiveInvariant_invertIn Cstar, invertIn_invertIn]
    exact isTangent_iff.mp h1
  · rw [isTangent_iff, ← inversiveInvariant_invertIn Cstar, invertIn_invertIn]
    exact isTangent_iff.mp h2
  · rw [isTangent_iff, ← inversiveInvariant_invertIn Cstar, invertIn_invertIn]
    exact isTangent_iff.mp h3

private lemma eq_zero_of_add_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)),
   sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y))⟩

private lemma line_same_normal_of_isTangent {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (hT : IsTangent C₁ C₂) :
    C₁.b = C₂.b ∧ C₁.c = C₂.c := by
  have hn₁ := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at hn₁
  have hn₂ := C₂.norm_eq; rw [ha₂, zero_mul, sub_zero] at hn₂
  have h2 := two_mul_inversiveInvariant_of_lines ha₁ ha₂
  rw [isTangent_iff.mp hT, mul_zero] at h2
  obtain ⟨hb, hc⟩ := eq_zero_of_add_sq_eq_zero
    (show (C₁.b - C₂.b) ^ 2 + (C₁.c - C₂.c) ^ 2 = 0 by linear_combination hn₁ + hn₂ - 2 * h2)
  exact ⟨sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩

/-- Three equally directed parallel lines (not all coinciding) have as Apollonius solutions
precisely the family of equally directed parallel lines. -/
theorem apollonius_equally_directed_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0)
    (h12 : IsTangent C₁ C₂) (h23 : IsTangent C₂ C₃) (hne12 : C₁ ≠ C₂)
    (C₀ : OrientedCircle) :
    (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔
      (C₀.a = 0 ∧ C₀.b = C₁.b ∧ C₀.c = C₁.c) := by
  obtain ⟨hb12, hc12⟩ := line_same_normal_of_isTangent ha₁ ha₂ h12
  obtain ⟨hb23, hc23⟩ := line_same_normal_of_isTangent ha₂ ha₃ h23
  constructor
  · rintro ⟨ht1, ht2, -⟩
    have hd_ne : C₁.d ≠ C₂.d := fun hd => hne12 (ext_coeffs (ha₁.trans ha₂.symm) hb12 hc12 hd)
    have hl1 := (isTangent_iff_linear C₀ C₁).mp ht1
    have hl2 := (isTangent_iff_linear C₀ C₂).mp ht2
    rw [ha₁, zero_mul] at hl1; rw [ha₂, zero_mul, ← hb12, ← hc12] at hl2
    have ha0 : C₀.a = 0 :=
      (mul_eq_zero.mp (show C₀.a * (C₁.d - C₂.d) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hd_ne)
    obtain ⟨hb0, hc0⟩ := line_same_normal_of_isTangent ha0 ha₁ ht1
    exact ⟨ha0, hb0, hc0⟩
  · rintro ⟨ha0, hb0, hc0⟩
    have hn1 := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at hn1
    rw [sys3_iff, ha₁, ha₂, ha₃, ha0, hb0, hc0, ← hb23, ← hc23, ← hb12, ← hc12]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Three pairwise distinct lines that are pairwise parallel or counter-parallel, with at least
one counter-parallel pair, admit no Apollonius solution. -/
theorem not_apollonius_parallel_lines_of_counter {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0)
    (hne₁₂ : C₁ ≠ C₂) (hne₂₃ : C₂ ≠ C₃) (hne₃₁ : C₃ ≠ C₁)
    (hp₁₂ : IsTangent C₁ C₂ ∨ IsCounterTangent C₁ C₂)
    (hp₂₃ : IsTangent C₂ C₃ ∨ IsCounterTangent C₂ C₃)
    (hp₃₁ : IsTangent C₃ C₁ ∨ IsCounterTangent C₃ C₁)
    (hnot_all : ¬ (IsTangent C₁ C₂ ∧ IsTangent C₂ C₃ ∧ IsTangent C₃ C₁))
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) := by
  rintro ⟨ht1, ht2, ht3⟩
  have hnorm_opp : ∀ {X Y : OrientedCircle}, X.a = 0 → Y.a = 0 → IsCounterTangent X Y →
      X.b = -Y.b ∧ X.c = -Y.c := by
    intro X Y hXa hYa hCT
    have hT : IsTangent X (-Y) := (isCounterTangent_iff_isTangent_neg_right X Y).mp hCT
    obtain ⟨hb, hc⟩ := line_same_normal_of_isTangent hXa (by simp [hYa]) hT
    exact ⟨by simpa using hb, by simpa using hc⟩
  have hsame_kill : ∀ {X Y Z : OrientedCircle},
      X.a = 0 → Y.a = 0 → Z.a = 0 → X ≠ Y → IsTangent X Y → IsCounterTangent X Z →
      IsTangent C₀ X → IsTangent C₀ Y → IsTangent C₀ Z → False := by
    intro X Y Z hXa hYa hZa hXY hTXY hCXZ h0X h0Y h0Z
    obtain ⟨hbXY, hcXY⟩ := line_same_normal_of_isTangent hXa hYa hTXY
    obtain ⟨hbXZ, hcXZ⟩ := hnorm_opp hXa hZa hCXZ
    have hdXY : X.d ≠ Y.d := fun hd => hXY (ext_coeffs (hXa.trans hYa.symm) hbXY hcXY hd)
    have hlX := (isTangent_iff_linear C₀ X).mp h0X
    have hlY := (isTangent_iff_linear C₀ Y).mp h0Y
    rw [hXa, zero_mul] at hlX; rw [hYa, zero_mul, ← hbXY, ← hcXY] at hlY
    have ha0 : C₀.a = 0 :=
      (mul_eq_zero.mp (show C₀.a * (X.d - Y.d) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hdXY)
    obtain ⟨hb0, hc0⟩ := line_same_normal_of_isTangent ha0 hXa h0X
    have hlZ := (isTangent_iff_linear C₀ Z).mp h0Z
    have hnZ := Z.norm_eq; rw [hZa, zero_mul, sub_zero] at hnZ
    rw [hZa, ha0, hb0, hc0, hbXZ, hcXZ] at hlZ
    linarith
  rcases hp₁₂ with hT12 | hC12
  · rcases hp₂₃ with hT23 | hC23
    · rcases hp₃₁ with hT31 | hC31
      · exact hnot_all ⟨hT12, hT23, hT31⟩
      · exact hsame_kill ha₁ ha₂ ha₃ hne₁₂ hT12 ((isCounterTangent_comm C₃ C₁).mp hC31)
          ht1 ht2 ht3
    · exact hsame_kill ha₂ ha₁ ha₃ hne₁₂.symm ((isTangent_comm C₁ C₂).mp hT12) hC23
        ht2 ht1 ht3
  · rcases hp₂₃ with hT23 | hC23
    · exact hsame_kill ha₂ ha₃ ha₁ hne₂₃ hT23 ((isCounterTangent_comm C₁ C₂).mp hC12)
        ht2 ht3 ht1
    · obtain ⟨hb12, hc12⟩ := hnorm_opp ha₁ ha₂ hC12
      obtain ⟨hb23, hc23⟩ := hnorm_opp ha₂ ha₃ hC23
      have hT31 : IsTangent C₃ C₁ := by
        rw [isTangent_iff]
        have h2 := two_mul_inversiveInvariant_of_lines ha₃ ha₁
        have hn3 := C₃.norm_eq; rw [ha₃, zero_mul, sub_zero] at hn3
        rw [hb12, hc12, hb23, hc23] at h2; linarith
      exact hsame_kill ha₃ ha₁ ha₂ hne₃₁ hT31 ((isCounterTangent_comm C₂ C₃).mp hC23)
        ht3 ht1 ht2

/-- Inverse image of three equally directed distinct parallel lines (parabolic pencil with
`Q₁ = Q₂ = Q₃ = 0`): the Apollonius solutions are precisely the compatibly oriented circles of
the parabolic pencil spanned by `invertIn Cstar C₁` and `invertIn Cstar C₂`. -/
theorem apollonius_invertIn_equally_directed_lines (Cstar : OrientedCircle)
    {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0)
    (h12 : IsTangent C₁ C₂) (h23 : IsTangent C₂ C₃) (hne12 : C₁ ≠ C₂)
    (C₀ : OrientedCircle) :
    (IsTangent C₀ (invertIn Cstar C₁) ∧ IsTangent C₀ (invertIn Cstar C₂) ∧
      IsTangent C₀ (invertIn Cstar C₃)) ↔
      ∃ (w₁ w₂ : ℝ)
        (hw : w₁ ^ 2 + w₂ ^ 2 +
          2 * w₁ * w₂ * (1 - 2 * inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂)) = 1),
        w₁ + w₂ = 1 ∧ C₀ = linComb (invertIn Cstar C₁) (invertIn Cstar C₂) w₁ w₂ hw := by
  have hQ12 : inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂) = 0 := by
    rw [inversiveInvariant_invertIn]; exact isTangent_iff.mp h12
  have hQ23 : inversiveInvariant (invertIn Cstar C₂) (invertIn Cstar C₃) = 0 := by
    rw [inversiveInvariant_invertIn]; exact isTangent_iff.mp h23
  have hQ31 : inversiveInvariant (invertIn Cstar C₃) (invertIn Cstar C₁) = 0 := by
    obtain ⟨hb12, hc12⟩ := line_same_normal_of_isTangent ha₁ ha₂ h12
    obtain ⟨hb23, hc23⟩ := line_same_normal_of_isTangent ha₂ ha₃ h23
    rw [inversiveInvariant_invertIn, inversiveInvariant_def, ha₃, ha₁, ← hb23, ← hc23,
      ← hb12, ← hc12]
    have hn1 := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at hn1
    linarith
  have hQ21 : inversiveInvariant (invertIn Cstar C₂) (invertIn Cstar C₁) = 0 := by
    rw [inversiveInvariant_comm]; exact hQ12
  have hQ32 : inversiveInvariant (invertIn Cstar C₃) (invertIn Cstar C₂) = 0 := by
    rw [inversiveInvariant_comm]; exact hQ23
  constructor
  · rintro ⟨ht1, ht2, ht3⟩
    have hL : IsTangent (invertIn Cstar C₀) C₁ ∧ IsTangent (invertIn Cstar C₀) C₂ ∧
        IsTangent (invertIn Cstar C₀) C₃ := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [isTangent_iff, ← inversiveInvariant_invertIn Cstar, invertIn_invertIn]
         exact isTangent_iff.mp (by assumption))
    obtain ⟨hLa, hLb, hLc⟩ := (apollonius_equally_directed_lines ha₁ ha₂ ha₃ h12 h23 hne12
      (invertIn Cstar C₀)).mp hL
    obtain ⟨hb12, hc12⟩ := line_same_normal_of_isTangent ha₁ ha₂ h12
    have hd_ne : C₁.d - C₂.d ≠ 0 :=
      sub_ne_zero.mpr (fun hd => hne12 (ext_coeffs (ha₁.trans ha₂.symm) hb12 hc12 hd))
    set w₁ := ((invertIn Cstar C₀).d - C₂.d) / (C₁.d - C₂.d)
    set w₂ := (C₁.d - (invertIn Cstar C₀).d) / (C₁.d - C₂.d)
    have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hd_ne]; ring
    have hw : w₁ ^ 2 + w₂ ^ 2 + 2 * w₁ * w₂ *
        (1 - 2 * inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂)) = 1 := by
      rw [hQ12]; linear_combination (w₁ + w₂ + 1) * hsum
    have ha : w₁ * C₁.a + w₂ * C₂.a = (invertIn Cstar C₀).a := by
      rw [ha₁, ha₂, hLa]; ring
    have hb : w₁ * C₁.b + w₂ * C₂.b = (invertIn Cstar C₀).b := by
      rw [hLb, ← hb12]; linear_combination C₁.b * hsum
    have hc : w₁ * C₁.c + w₂ * C₂.c = (invertIn Cstar C₀).c := by
      rw [hLc, ← hc12]; linear_combination C₁.c * hsum
    have hd : w₁ * C₁.d + w₂ * C₂.d = (invertIn Cstar C₀).d := by
      dsimp [w₁, w₂]; field_simp [hd_ne]; ring
    have hq_lin : 1 - 2 * inversiveInvariant (invertIn Cstar C₀) Cstar =
        w₁ * (1 - 2 * inversiveInvariant C₁ Cstar) +
        w₂ * (1 - 2 * inversiveInvariant C₂ Cstar) := by
      simp only [inversiveInvariant_def, ← ha, ← hb, ← hc, ← hd]
      linarith [hsum]
    refine ⟨w₁, w₂, hw, hsum, ?_⟩
    rw [← invertIn_invertIn Cstar C₀]
    apply ext_coeffs
    · rw [invertIn_a Cstar (invertIn Cstar C₀), linComb_a, invertIn_a Cstar C₁,
        invertIn_a Cstar C₂, hq_lin]; linarith
    · rw [invertIn_b Cstar (invertIn Cstar C₀), linComb_b, invertIn_b Cstar C₁,
        invertIn_b Cstar C₂, hq_lin]; linarith
    · rw [invertIn_c Cstar (invertIn Cstar C₀), linComb_c, invertIn_c Cstar C₁,
        invertIn_c Cstar C₂, hq_lin]; linarith
    · rw [invertIn_d Cstar (invertIn Cstar C₀), linComb_d, invertIn_d Cstar C₁,
        invertIn_d Cstar C₂, hq_lin]; linarith
  · rintro ⟨w₁, w₂, hw, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hlin := one_sub_two_mul_inversiveInvariant_linComb (invertIn Cstar C₁)
        (invertIn Cstar C₁) (invertIn Cstar C₂) w₁ w₂ hw
      rw [inversiveInvariant_self, hQ12] at hlin
      rw [isTangent_iff, inversiveInvariant_comm]; linarith
    · have hlin := one_sub_two_mul_inversiveInvariant_linComb (invertIn Cstar C₂)
        (invertIn Cstar C₁) (invertIn Cstar C₂) w₁ w₂ hw
      rw [hQ21, inversiveInvariant_self] at hlin
      rw [isTangent_iff, inversiveInvariant_comm]; linarith
    · have hlin := one_sub_two_mul_inversiveInvariant_linComb (invertIn Cstar C₃)
        (invertIn Cstar C₁) (invertIn Cstar C₂) w₁ w₂ hw
      rw [hQ31, hQ32] at hlin
      rw [isTangent_iff, inversiveInvariant_comm]; linarith

/-- Inverse image of three pairwise distinct (counter-)parallel lines with at least one
counter-parallel pair (parabolic pencil): no Apollonius solution exists. -/
theorem not_apollonius_invertIn_parallel_lines_of_counter (Cstar : OrientedCircle)
    {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0)
    (hne₁₂ : C₁ ≠ C₂) (hne₂₃ : C₂ ≠ C₃) (hne₃₁ : C₃ ≠ C₁)
    (hp₁₂ : IsTangent C₁ C₂ ∨ IsCounterTangent C₁ C₂)
    (hp₂₃ : IsTangent C₂ C₃ ∨ IsCounterTangent C₂ C₃)
    (hp₃₁ : IsTangent C₃ C₁ ∨ IsCounterTangent C₃ C₁)
    (hnot_all : ¬ (IsTangent C₁ C₂ ∧ IsTangent C₂ C₃ ∧ IsTangent C₃ C₁))
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ (invertIn Cstar C₁) ∧ IsTangent C₀ (invertIn Cstar C₂) ∧
      IsTangent C₀ (invertIn Cstar C₃)) := by
  rintro ⟨h1, h2, h3⟩
  apply not_apollonius_parallel_lines_of_counter ha₁ ha₂ ha₃ hne₁₂ hne₂₃ hne₃₁
    hp₁₂ hp₂₃ hp₃₁ hnot_all (invertIn Cstar C₀)
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [isTangent_iff, ← inversiveInvariant_invertIn Cstar, invertIn_invertIn]
     exact isTangent_iff.mp (by assumption))

private lemma deltaBC_sq_eq_of_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) :
    deltaBC C₁ C₂ C₃ ^ 2 =
      16 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ := by
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![C₁.b, C₁.c, 1], ![C₂.b, C₂.c, 1], ![C₃.b, C₃.c, 1]]
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-C₁.b, -C₁.c, 1], ![-C₂.b, -C₂.c, 1], ![-C₃.b, -C₃.c, 1]]
  have hdB₁ : B₁.det = deltaBC C₁ C₂ C₃ := by
    rw [Matrix.det_fin_three, deltaBC_eq]; simp [B₁]; ring
  have hdB₂ : B₂.det = deltaBC C₁ C₂ C₃ := by
    rw [Matrix.det_fin_three, deltaBC_eq]; simp [B₂]; ring
  have hn1 := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at hn1
  have hn2 := C₂.norm_eq; rw [ha₂, zero_mul, sub_zero] at hn2
  have hn3 := C₃.norm_eq; rw [ha₃, zero_mul, sub_zero] at hn3
  have hq12 := two_mul_inversiveInvariant_of_lines ha₁ ha₂
  have hq23 := two_mul_inversiveInvariant_of_lines ha₂ ha₃
  have hq31 := two_mul_inversiveInvariant_of_lines ha₃ ha₁
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 2 * inversiveInvariant C₁ C₂, 2 * inversiveInvariant C₃ C₁],
                ![2 * inversiveInvariant C₁ C₂, 0, 2 * inversiveInvariant C₂ C₃],
                ![2 * inversiveInvariant C₃ C₁, 2 * inversiveInvariant C₂ C₃, 0]]
  have hprod : B₁ * B₂.transpose = G := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₁, B₂, G, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hdetG : G.det =
      16 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ := by
    rw [Matrix.det_fin_three]; simp [G]; ring
  calc
    deltaBC C₁ C₂ C₃ ^ 2 = B₁.det * B₂.transpose.det := by
      rw [Matrix.det_transpose, hdB₁, hdB₂]; ring
    _ = (B₁ * B₂.transpose).det := (Matrix.det_mul B₁ B₂.transpose).symm
    _ = 16 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
          inversiveInvariant C₃ C₁ := by rw [hprod, hdetG]

/-- Three pairwise distinct lines concurrent at a common point `p₀` admit no oriented Apollonius
solution. -/
theorem not_apollonius_concurrent_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0)
    (hne₁₂ : C₁ ≠ C₂) (hne₂₃ : C₂ ≠ C₃) (hne₃₁ : C₃ ≠ C₁)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₀ ∈ C₁) (hp₂ : p₀ ∈ C₂) (hp₃ : p₀ ∈ C₃)
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) := by
  rintro ⟨ht1, ht2, ht3⟩
  rw [mem_iff_eval_eq_zero, eval_def, ha₁, zero_mul, zero_add] at hp₁
  rw [mem_iff_eval_eq_zero, eval_def, ha₂, zero_mul, zero_add] at hp₂
  rw [mem_iff_eval_eq_zero, eval_def, ha₃, zero_mul, zero_add] at hp₃
  have hl1 := (isTangent_iff_linear C₀ C₁).mp ht1
  have hl2 := (isTangent_iff_linear C₀ C₂).mp ht2
  have hl3 := (isTangent_iff_linear C₀ C₃).mp ht3
  rw [ha₁, zero_mul] at hl1; rw [ha₂, zero_mul] at hl2; rw [ha₃, zero_mul] at hl3
  let u := C₀.b + C₀.a * p₀ 0
  let v := C₀.c + C₀.a * p₀ 1
  have hu1 : C₁.b * u + C₁.c * v = 1 := by
    dsimp only [u, v]; linear_combination (hl1 + C₀.a * hp₁) / 2
  have hu2 : C₂.b * u + C₂.c * v = 1 := by
    dsimp only [u, v]; linear_combination (hl2 + C₀.a * hp₂) / 2
  have hu3 : C₃.b * u + C₃.c * v = 1 := by
    dsimp only [u, v]; linear_combination (hl3 + C₀.a * hp₃) / 2
  have hdBC_zero : deltaBC C₁ C₂ C₃ = 0 := by
    rw [deltaBC_eq]
    linear_combination
      -(C₂.b * C₃.c - C₃.b * C₂.c) * hu1 -
        (C₃.b * C₁.c - C₁.b * C₃.c) * hu2 -
        (C₁.b * C₂.c - C₂.b * C₁.c) * hu3
  have hq_pos : ∀ {X Y : OrientedCircle}, X.a = 0 → Y.a = 0 → X ≠ Y →
      2 * (X.b * p₀ 0 + X.c * p₀ 1) + X.d = 0 →
      2 * (Y.b * p₀ 0 + Y.c * p₀ 1) + Y.d = 0 →
      0 < inversiveInvariant X Y := by
    intro X Y hXa hYa hXY hpX hpY
    have hnX := X.norm_eq; rw [hXa, zero_mul, sub_zero] at hnX
    have hnY := Y.norm_eq; rw [hYa, zero_mul, sub_zero] at hnY
    have h4q : 4 * inversiveInvariant X Y = (X.b - Y.b) ^ 2 + (X.c - Y.c) ^ 2 := by
      linear_combination 2 * two_mul_inversiveInvariant_of_lines hXa hYa - hnX - hnY
    have hnot : ¬ (X.b = Y.b ∧ X.c = Y.c) := by
      rintro ⟨hb, hc⟩; apply hXY
      apply ext_coeffs (hXa.trans hYa.symm) hb hc
      rw [hb, hc] at hpX; linarith
    have hpos : 0 < (X.b - Y.b) ^ 2 + (X.c - Y.c) ^ 2 := by
      by_contra hle
      obtain ⟨hb, hc⟩ := eq_zero_of_add_sq_eq_zero (le_antisymm (not_lt.mp hle) (by positivity))
      exact hnot ⟨sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩
    linarith
  have h12 := hq_pos ha₁ ha₂ hne₁₂ hp₁ hp₂
  have h23 := hq_pos ha₂ ha₃ hne₂₃ hp₂ hp₃
  have h31 := hq_pos ha₃ ha₁ hne₃₁ hp₃ hp₁
  have hsq := deltaBC_sq_eq_of_lines ha₁ ha₂ ha₃
  rw [hdBC_zero, zero_pow two_ne_zero] at hsq
  have hpos_rhs : 0 < 16 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ C₁ := by positivity
  linarith

/-- Three pairwise distinct oriented circles sharing two distinct common points `p₁ ≠ p₂`
(elliptic pencil) admit no oriented Apollonius solution. -/
theorem not_apollonius_two_common_points {C₁ C₂ C₃ : OrientedCircle}
    (hne₁₂ : C₁ ≠ C₂) (hne₂₃ : C₂ ≠ C₃) (hne₃₁ : C₃ ≠ C₁)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂)
    (h1₁ : p₁ ∈ C₁) (h2₁ : p₁ ∈ C₂) (h3₁ : p₁ ∈ C₃)
    (h1₂ : p₂ ∈ C₁) (h2₂ : p₂ ∈ C₂) (h3₂ : p₂ ∈ C₃)
    (C₀ : OrientedCircle) :
    ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) := by
  rintro ⟨ht1, ht2, ht3⟩
  let Cstar := ofCenterCurvature p₁ 1 one_ne_zero
  have hcs_a : Cstar.a = 1 := ofCenterCurvature_a p₁ one_ne_zero
  have hcs_ne : Cstar.a ≠ 0 := by rw [hcs_a]; exact one_ne_zero
  have hcs_c : Cstar.center = p₁ := ofCenterCurvature_center p₁ one_ne_zero
  let L₁ := invertIn Cstar C₁; let L₂ := invertIn Cstar C₂; let L₃ := invertIn Cstar C₃
  have ha₁ : L₁.a = 0 := (invertIn_a_eq_zero_iff hcs_ne C₁).mpr (hcs_c.symm ▸ h1₁)
  have ha₂ : L₂.a = 0 := (invertIn_a_eq_zero_iff hcs_ne C₂).mpr (hcs_c.symm ▸ h2₁)
  have ha₃ : L₃.a = 0 := (invertIn_a_eq_zero_iff hcs_ne C₃).mpr (hcs_c.symm ▸ h3₁)
  have hinj : ∀ {X Y : OrientedCircle}, invertIn Cstar X = invertIn Cstar Y → X = Y := by
    intro X Y heq; have := congr_arg (invertIn Cstar) heq
    rwa [invertIn_invertIn, invertIn_invertIn] at this
  let q₀ := inversion Cstar.center |Cstar.a|⁻¹ p₂
  have hq_ne : q₀ ≠ Cstar.center := by
    dsimp only [q₀]; rw [hcs_c, hcs_a, abs_one, inv_one, inversion_def]
    simp only [vadd_eq_add, vsub_eq_sub]
    intro heq
    have hsmul : (1 / dist p₂ p₁) ^ 2 • (p₂ - p₁) = 0 := by simpa using congr_arg (· - p₁) heq
    have hd_ne : dist p₂ p₁ ≠ 0 := dist_ne_zero.mpr hp.symm
    have hc_ne : (1 / dist p₂ p₁) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero one_ne_zero hd_ne)
    exact hp.symm (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hc_ne))
  have hinv_q : inversion Cstar.center |Cstar.a|⁻¹ q₀ = p₂ :=
    EuclideanGeometry.inversion_inversion Cstar.center (inv_ne_zero (abs_ne_zero.mpr hcs_ne)) p₂
  have hq₁ : q₀ ∈ L₁ := (mem_invertIn_iff_inversion hcs_ne C₁ hq_ne).mpr (hinv_q.symm ▸ h1₂)
  have hq₂ : q₀ ∈ L₂ := (mem_invertIn_iff_inversion hcs_ne C₂ hq_ne).mpr (hinv_q.symm ▸ h2₂)
  have hq₃ : q₀ ∈ L₃ := (mem_invertIn_iff_inversion hcs_ne C₃ hq_ne).mpr (hinv_q.symm ▸ h3₂)
  apply not_apollonius_concurrent_lines ha₁ ha₂ ha₃ (mt hinj hne₁₂) (mt hinj hne₂₃)
    (mt hinj hne₃₁) hq₁ hq₂ hq₃ (invertIn Cstar C₀)
  refine ⟨?_, ?_, ?_⟩
  · rw [isTangent_iff, inversiveInvariant_invertIn]; exact isTangent_iff.mp ht1
  · rw [isTangent_iff, inversiveInvariant_invertIn]; exact isTangent_iff.mp ht2
  · rw [isTangent_iff, inversiveInvariant_invertIn]; exact isTangent_iff.mp ht3

end DegenerateUZero

/-! ### Section 4: Point-Circle Specialization -/

section PointCircle

/-- Tangency condition between a curvature element `⟨p, τ₀, a₀⟩` through a prescribed point `p`
and a given oriented circle `Cᵢ`. -/
theorem isTangent_toOrientedCircle_iff (p : EuclideanSpace ℝ (Fin 2)) (τ₀ a₀ : ℝ)
    (Cᵢ : OrientedCircle) :
    IsTangent (CurvatureElement.mk p τ₀ a₀).toOrientedCircle Cᵢ ↔
      a₀ * Cᵢ.eval p + 2 * Real.cos τ₀ * (Cᵢ.a * p 1 + Cᵢ.c) -
        2 * Real.sin τ₀ * (Cᵢ.a * p 0 + Cᵢ.b) + 2 = 0 := by
  have hpnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [isTangent_iff, inversiveInvariant_def, CurvatureElement.toOrientedCircle_a,
    CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
    CurvatureElement.toOrientedCircle_d, eval_def, hpnorm]
  simp only
  have hid :
      (2 + a₀ * Cᵢ.d + Cᵢ.a * (a₀ * (p 0 ^ 2 + p 1 ^ 2) - 2 * p 0 * Real.sin τ₀ +
        2 * p 1 * Real.cos τ₀) -
        2 * ((-a₀ * p 0 + Real.sin τ₀) * Cᵢ.b + (-a₀ * p 1 - Real.cos τ₀) * Cᵢ.c)) / 4 =
      (a₀ * (Cᵢ.a * (p 0 ^ 2 + p 1 ^ 2) + 2 * (Cᵢ.b * p 0 + Cᵢ.c * p 1) + Cᵢ.d) +
        2 * Real.cos τ₀ * (Cᵢ.a * p 1 + Cᵢ.c) -
        2 * Real.sin τ₀ * (Cᵢ.a * p 0 + Cᵢ.b) + 2) / 4 := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Two-circle point-circle Apollonius system for `C₀ = (CurvatureElement.mk p τ₀ a₀)`. -/
theorem pointCircle_apollonius_iff (p : EuclideanSpace ℝ (Fin 2)) (τ₀ a₀ : ℝ)
    (C₁ C₂ : OrientedCircle) :
    (IsTangent (CurvatureElement.mk p τ₀ a₀).toOrientedCircle C₁ ∧
      IsTangent (CurvatureElement.mk p τ₀ a₀).toOrientedCircle C₂) ↔
      (a₀ * C₁.eval p + 2 * Real.cos τ₀ * (C₁.a * p 1 + C₁.c) -
        2 * Real.sin τ₀ * (C₁.a * p 0 + C₁.b) + 2 = 0 ∧
      a₀ * C₂.eval p + 2 * Real.cos τ₀ * (C₂.a * p 1 + C₂.c) -
        2 * Real.sin τ₀ * (C₂.a * p 0 + C₂.b) + 2 = 0) := by
  rw [isTangent_toOrientedCircle_iff, isTangent_toOrientedCircle_iff]

end PointCircle

/-! ### Section 5: Descartes' Three-Circles Theorem -/

section Descartes

/-- Invariants of three pairwise counter-tangent oriented circles (`Q₁ = Q₂ = Q₃ = 1`). -/
theorem descartes_invariants {C₁ C₂ C₃ : OrientedCircle}
    (h12 : IsCounterTangent C₁ C₂) (h23 : IsCounterTangent C₂ C₃)
    (h31 : IsCounterTangent C₃ C₁) :
    tripleU C₁ C₂ C₃ = 1 ∧
    tripleV C₁ C₂ C₃ = -(C₁.a + C₂.a + C₃.a) ∧
    delta4 C₁ C₂ C₃ ^ 2 = 4 * (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a) ∧
    0 ≤ C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a ∧
    |delta4 C₁ C₂ C₃| = 2 * Real.sqrt (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a) := by
  have hq1 := isCounterTangent_iff.mp h12
  have hq2 := isCounterTangent_iff.mp h23
  have hq3 := isCounterTangent_iff.mp h31
  have hU : tripleU C₁ C₂ C₃ = 1 := by rw [tripleU_def, hq1, hq2, hq3]; norm_num
  have hV : tripleV C₁ C₂ C₃ = -(C₁.a + C₂.a + C₃.a) := by
    rw [tripleV_def, tripleWeight_def, tripleWeight_def, tripleWeight_def, hq1, hq2, hq3]; ring
  have hW : tripleW C₁ C₂ C₃ =
      C₁.a ^ 2 + C₂.a ^ 2 + C₃.a ^ 2 - 2 * (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a) := by
    rw [tripleW_def, hq1, hq2, hq3]; ring
  have hd4_sq : delta4 C₁ C₂ C₃ ^ 2 = 4 * (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a) := by
    have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃
    rw [hU, hV, hW, hq1, hq2, hq3] at hVW
    linarith
  have hnonneg : 0 ≤ C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a := by
    nlinarith [sq_nonneg (delta4 C₁ C₂ C₃), hd4_sq]
  have habs : |delta4 C₁ C₂ C₃| = 2 * Real.sqrt (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a) := by
    rw [← Real.sqrt_sq_eq_abs, hd4_sq, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hU, hV, hd4_sq, hnonneg, habs⟩

/-- Oriented Descartes' three-circles theorem: three pairwise counter-tangent oriented circles
admit two distinct oriented Apollonius solutions whose curvatures equal
`-(a₁ + a₂ + a₃) ± 2 √(a₁ a₂ + a₂ a₃ + a₃ a₁) = V ± |Δ₄|`. -/
theorem descartes_three_circles {C₁ C₂ C₃ : OrientedCircle}
    (h12 : IsCounterTangent C₁ C₂) (h23 : IsCounterTangent C₂ C₃)
    (h31 : IsCounterTangent C₃ C₁) :
    (∃ solPos solNeg : OrientedCircle, solPos ≠ solNeg ∧
      ∀ C₀ : OrientedCircle,
        (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔ C₀ = solPos ∨ C₀ = solNeg) ∧
    ∀ C₀ : OrientedCircle, IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ →
      (C₀.a = tripleV C₁ C₂ C₃ + |delta4 C₁ C₂ C₃| ∨
        C₀.a = tripleV C₁ C₂ C₃ - |delta4 C₁ C₂ C₃|) ∧
      (C₀.a = -(C₁.a + C₂.a + C₃.a) + 2 * Real.sqrt (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a) ∨
        C₀.a = -(C₁.a + C₂.a + C₃.a) -
          2 * Real.sqrt (C₁.a * C₂.a + C₂.a * C₃.a + C₃.a * C₁.a)) := by
  obtain ⟨hU, hV, -, -, habs⟩ := descartes_invariants h12 h23 h31
  have hU_ne : tripleU C₁ C₂ C₃ ≠ 0 := by rw [hU]; exact one_ne_zero
  have hQ_eq : inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ C₁ = 1 := by
    rw [isCounterTangent_iff.mp h12, isCounterTangent_iff.mp h23, isCounterTangent_iff.mp h31]
    norm_num
  have hQ_pos : 0 < inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ C₁ := by rw [hQ_eq]; exact zero_lt_one
  obtain ⟨hne, hiff⟩ := apollonius_general_two_of_pos hU_ne hQ_pos
  refine ⟨⟨_, _, hne, hiff⟩, fun C₀ hT => ?_⟩
  have hbranch : C₀.a = tripleV C₁ C₂ C₃ + delta4 C₁ C₂ C₃ ∨
      C₀.a = tripleV C₁ C₂ C₃ - delta4 C₁ C₂ C₃ := by
    rcases (hiff C₀).mp hT with rfl | rfl
    · left; rw [apolloniusGeneralSolution_a, hQ_eq, Real.sqrt_one, hU]; ring
    · right; rw [apolloniusGeneralSolution_a, hQ_eq, Real.sqrt_one, hU]; ring
  have habs_or : C₀.a = tripleV C₁ C₂ C₃ + |delta4 C₁ C₂ C₃| ∨
      C₀.a = tripleV C₁ C₂ C₃ - |delta4 C₁ C₂ C₃| := by
    rcases le_or_gt 0 (delta4 C₁ C₂ C₃) with hge | hlt
    · rw [abs_of_nonneg hge]; exact hbranch
    · rw [abs_of_neg hlt]; rcases hbranch with h | h
      · right; linarith
      · left; linarith
  refine ⟨habs_or, ?_⟩
  rw [← hV, ← habs]
  exact habs_or

/-- Reversing one circle in a pairwise counter-tangent triple `(C₁, C₂, C₃)` produces a degenerate
double-root configuration `(-C₁, C₂, C₃)` whose unique Apollonius solution is `-C₁` itself. -/
theorem descartes_reversed_double_solution {C₁ C₂ C₃ : OrientedCircle}
    (h12 : IsCounterTangent C₁ C₂) (h23 : IsCounterTangent C₂ C₃)
    (h31 : IsCounterTangent C₃ C₁) :
    inversiveInvariant (-C₁) C₂ = 0 ∧
    inversiveInvariant C₂ C₃ = 1 ∧
    inversiveInvariant C₃ (-C₁) = 0 ∧
    tripleU (-C₁) C₂ C₃ = 1 ∧
    ∀ C₀ : OrientedCircle,
      (IsTangent C₀ (-C₁) ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔ C₀ = -C₁ := by
  have hq1' : inversiveInvariant (-C₁) C₂ = 0 := by
    rw [inversiveInvariant_neg_left, isCounterTangent_iff.mp h12, sub_self]
  have hq2' : inversiveInvariant C₂ C₃ = 1 := isCounterTangent_iff.mp h23
  have hq3' : inversiveInvariant C₃ (-C₁) = 0 := by
    rw [inversiveInvariant_neg_right, isCounterTangent_iff.mp h31, sub_self]
  have hU' : tripleU (-C₁) C₂ C₃ = 1 := by
    rw [tripleU_neg_fst]; exact (descartes_invariants h12 h23 h31).1
  have hU_ne : tripleU (-C₁) C₂ C₃ ≠ 0 := by rw [hU']; exact one_ne_zero
  have hQ0 : inversiveInvariant (-C₁) C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ (-C₁) = 0 := by rw [hq1', zero_mul, zero_mul]
  obtain ⟨-, huniq⟩ := apollonius_general_unique_of_zero hU_ne hQ0
  have hself : IsTangent (-C₁) (-C₁) ∧ IsTangent (-C₁) C₂ ∧ IsTangent (-C₁) C₃ :=
    ⟨isTangent_self (-C₁), (isCounterTangent_iff_isTangent_neg_left C₁ C₂).mp h12,
      (isTangent_comm C₃ (-C₁)).mp ((isCounterTangent_iff_isTangent_neg_right C₃ C₁).mp h31)⟩
  have hsol_eq : -C₁ = apolloniusGeneralSolution (-C₁) C₂ C₃ hU_ne (le_of_eq hQ0.symm) 1
      (Or.inl rfl) := (huniq (-C₁)).mp hself
  refine ⟨hq1', hq2', hq3', hU', fun C₀ => ?_⟩
  rw [huniq C₀, ← hsol_eq]

end Descartes

end Papers.arxiv_2601_05795
