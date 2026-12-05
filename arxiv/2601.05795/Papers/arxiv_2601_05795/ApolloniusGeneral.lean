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

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linear Tangency System and General (`U ≠ 0`) Apollonius Solver

Formalization of the linear tangency system, Cramer relations, unconditional curvature
quadratic, and complete non-degenerate (`U ≠ 0`) solution of the oriented Apollonius problem from
Alexey Kurnosenko, *"Apollonius problem in terms of oriented circles"* (`arXiv:2601.05795v1`),
covering the removable `Δ₄ = 0` singularity, 8-configuration reversal duality, and classical
signed-radius `PM` elimination under standard Lean axioms.

## Main declarations

* Tangency linear system and curvature quadratic: `isTangent_iff_linear`, `sys3_iff`,
  `solveLin_of_sys3`, `solveLin_div_of_sys3`, `eqUVW_of_sys3`.
* Non-degenerate (`U ≠ 0`) Apollonius solver and classification: `apolloniusGeneralSolution`,
  `isTangent_apolloniusGeneralSolution`, `apollonius_general_iff`,
  `apollonius_general_empty_of_neg`, `apollonius_general_unique_of_zero`,
  `apollonius_general_two_of_pos`, reversal duality (`apollonius_eight_configurations`), and
  classical signed-radius elimination (`pm_system_elimination`).

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  - Classical signed-radius system `\eqref{PM}` and elimination: lines 610–612, 1545–1554.
  - Linear tangency system `\eqref{sys3}`, Cramer solution `\eqref{SolveLin}`, quadratic
    `\eqref{eqUVW}`, removable `0/0` singularity, and general solution `\eqref{abcd0}`:
    lines 1281–1332, 1420–1542.
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### Section 1: Tangency Linear System, Cramer Identities, and Curvature Quadratic -/

section LinearSystem

/-- Linear coefficient form of oriented tangency `IsTangent C₀ Cᵢ`. -/
theorem isTangent_iff_linear (C₀ Cᵢ : OrientedCircle) :
    IsTangent C₀ Cᵢ ↔
      2 * Cᵢ.b * C₀.b + 2 * Cᵢ.c * C₀.c - Cᵢ.a * C₀.d - C₀.a * Cᵢ.d = 2 := by
  rw [isTangent_iff, inversiveInvariant_def]
  constructor <;> intro h <;> linarith

/-- The three-circle tangency condition is equivalent to the linear system of three equations
in `(C₀.a, C₀.b, C₀.c, C₀.d)`. -/
theorem sys3_iff (C₀ C₁ C₂ C₃ : OrientedCircle) :
    IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ ↔
      2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.a * C₀.d - C₀.a * C₁.d = 2 ∧
      2 * C₂.b * C₀.b + 2 * C₂.c * C₀.c - C₂.a * C₀.d - C₀.a * C₂.d = 2 ∧
      2 * C₃.b * C₀.b + 2 * C₃.c * C₀.c - C₃.a * C₀.d - C₀.a * C₃.d = 2 := by
  simp only [isTangent_iff_linear]

/-- Division-free Cramer relations expressing `(C₀.b, C₀.c, C₀.d) * Δ₄` in terms of `C₀.a`
whenever `C₀` is tangent to `C₁, C₂, C₃`. -/
theorem solveLin_of_sys3 {C₀ C₁ C₂ C₃ : OrientedCircle}
    (h1 : IsTangent C₀ C₁) (h2 : IsTangent C₀ C₂) (h3 : IsTangent C₀ C₃) :
    C₀.b * delta4 C₁ C₂ C₃ = C₀.a * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ ∧
    C₀.c * delta4 C₁ C₂ C₃ = C₀.a * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ ∧
    C₀.d * delta4 C₁ C₂ C₃ = C₀.a * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ := by
  rw [isTangent_iff_linear] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [delta4_eq, delta2_eq, deltaAC_eq]
    linear_combination
      -((C₂.a * C₃.c - C₃.a * C₂.c) / 2) * h1 +
        ((C₁.a * C₃.c - C₃.a * C₁.c) / 2) * h2 -
        ((C₁.a * C₂.c - C₂.a * C₁.c) / 2) * h3
  · rw [delta4_eq, delta3_eq, deltaAB_eq]
    linear_combination
      ((C₂.a * C₃.b - C₃.a * C₂.b) / 2) * h1 -
        ((C₁.a * C₃.b - C₃.a * C₁.b) / 2) * h2 +
        ((C₁.a * C₂.b - C₂.a * C₁.b) / 2) * h3
  · rw [delta4_eq, delta1_eq, deltaBC_eq]
    linear_combination
      -(C₂.b * C₃.c - C₃.b * C₂.c) * h1 +
        (C₁.b * C₃.c - C₃.b * C₁.c) * h2 -
        (C₁.b * C₂.c - C₂.b * C₁.c) * h3

/-- Divided Cramer relations for `(C₀.b, C₀.c, C₀.d)` when `delta4 C₁ C₂ C₃ ≠ 0`. -/
theorem solveLin_div_of_sys3 {C₀ C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (h1 : IsTangent C₀ C₁) (h2 : IsTangent C₀ C₂) (h3 : IsTangent C₀ C₃) :
    C₀.b = (C₀.a * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃) / delta4 C₁ C₂ C₃ ∧
    C₀.c = (C₀.a * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃) / delta4 C₁ C₂ C₃ ∧
    C₀.d = (C₀.a * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃) / delta4 C₁ C₂ C₃ := by
  obtain ⟨hb, hc, hd⟩ := solveLin_of_sys3 h1 h2 h3
  exact ⟨eq_div_of_mul_eq hd4 hb, eq_div_of_mul_eq hd4 hc, eq_div_of_mul_eq hd4 hd⟩

private lemma det_of_fin_four'
    (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℝ) :
    (Matrix.of ![![r00, r01, r02, r03], ![r10, r11, r12, r13],
                 ![r20, r21, r22, r23], ![r30, r31, r32, r33]]).det =
      r00 * (r11 * (r22 * r33 - r23 * r32) - r12 * (r21 * r33 - r23 * r31) +
             r13 * (r21 * r32 - r22 * r31)) -
      r01 * (r10 * (r22 * r33 - r23 * r32) - r12 * (r20 * r33 - r23 * r30) +
             r13 * (r20 * r32 - r22 * r30)) +
      r02 * (r10 * (r21 * r33 - r23 * r31) - r11 * (r20 * r33 - r23 * r30) +
             r13 * (r20 * r31 - r21 * r30)) -
      r03 * (r10 * (r21 * r32 - r22 * r31) - r11 * (r20 * r32 - r22 * r30) +
             r12 * (r20 * r31 - r21 * r30)) := by
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl; have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl; have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl; have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl; have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl; have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl; have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row _ 0]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31,
    hs32, hv0, hv1, hv2, hv3]
  norm_num; ring

private def lorentzPair (X Y : OrientedCircle) : ℝ :=
  X.b * Y.b + X.c * Y.c - (X.a * Y.d + Y.a * X.d) / 2

private lemma lorentzPair_self (C : OrientedCircle) : lorentzPair C C = 1 := by
  simp only [lorentzPair]; linarith [C.norm_eq]

private lemma lorentzPair_eq_inv (X Y : OrientedCircle) :
    lorentzPair X Y = 1 - 2 * inversiveInvariant X Y := by
  simp only [lorentzPair, inversiveInvariant_def]; ring

private lemma lorentzPair_comm (X Y : OrientedCircle) : lorentzPair X Y = lorentzPair Y X := by
  simp only [lorentzPair]; ring

private lemma lorentzPair_of_isTangent {X Y : OrientedCircle} (h : IsTangent Y X) :
    lorentzPair X Y = 1 := by
  rw [lorentzPair_comm, lorentzPair_eq_inv, isTangent_iff.mp h]; ring

private def vRow5 (C : OrientedCircle) : Fin 5 → ℝ :=
  ![(C.a + C.d) / 2, C.b, C.c, (C.a - C.d) / 2, 0]

private def eaRow5 : Fin 5 → ℝ := ![-1, 0, 0, 1, 0]

private lemma vRow5_j5_mul (X Y : OrientedCircle) :
    ∑ k : Fin 5, vRow5 X k * (Matrix.diagonal ![-1, 1, 1, 1, (0 : ℝ)] k k) * vRow5 Y k =
      lorentzPair X Y := by simp [Fin.sum_univ_five, vRow5, lorentzPair]; ring

private lemma vRow5_j5_ea (X : OrientedCircle) :
    ∑ k : Fin 5, vRow5 X k * (Matrix.diagonal ![-1, 1, 1, 1, (0 : ℝ)] k k) * eaRow5 k = X.a := by
  simp [Fin.sum_univ_five, vRow5, eaRow5]; ring

private lemma ea_j5_vRow5 (X : OrientedCircle) :
    ∑ k : Fin 5, eaRow5 k * (Matrix.diagonal ![-1, 1, 1, 1, (0 : ℝ)] k k) * vRow5 X k = X.a := by
  simp [Fin.sum_univ_five, vRow5, eaRow5]; ring

private lemma ea_j5_ea :
    ∑ k : Fin 5, eaRow5 k * (Matrix.diagonal ![-1, 1, 1, 1, (0 : ℝ)] k k) * eaRow5 k = 0 := by
  simp [Fin.sum_univ_five, eaRow5]

/-- Unconditional curvature quadratic: any oriented circle `C₀` tangent to `C₁, C₂, C₃` satisfies
`U a₀² - 2 V a₀ + W = 0` (holding without restriction even when `Δ₄ = 0` or `U = 0`). -/
theorem eqUVW_of_sys3 {C₀ C₁ C₂ C₃ : OrientedCircle}
    (h1 : IsTangent C₀ C₁) (h2 : IsTangent C₀ C₂) (h3 : IsTangent C₀ C₃) :
    tripleU C₁ C₂ C₃ * C₀.a ^ 2 - 2 * tripleV C₁ C₂ C₃ * C₀.a + tripleW C₁ C₂ C₃ = 0 := by
  let V5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![vRow5 C₁, vRow5 C₂, vRow5 C₃, vRow5 C₀, eaRow5]
  let J5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![-1, 1, 1, 1, 0]
  let Q₁ := inversiveInvariant C₁ C₂; let Q₂ := inversiveInvariant C₂ C₃
  let Q₃ := inversiveInvariant C₃ C₁
  let G5 : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![1,          1 - 2 * Q₁, 1 - 2 * Q₃, 1,    C₁.a],
                ![1 - 2 * Q₁, 1,          1 - 2 * Q₂, 1,    C₂.a],
                ![1 - 2 * Q₃, 1 - 2 * Q₂, 1,          1,    C₃.a],
                ![1,          1,          1,          1,    C₀.a],
                ![C₁.a,       C₂.a,       C₃.a,       C₀.a, 0]]
  have h01 := lorentzPair_of_isTangent h1; have h02 := lorentzPair_of_isTangent h2
  have h03 := lorentzPair_of_isTangent h3
  have h12 : lorentzPair C₁ C₂ = 1 - 2 * Q₁ := lorentzPair_eq_inv C₁ C₂
  have h23 : lorentzPair C₂ C₃ = 1 - 2 * Q₂ := lorentzPair_eq_inv C₂ C₃
  have h31 : lorentzPair C₃ C₁ = 1 - 2 * Q₃ := lorentzPair_eq_inv C₃ C₁
  have hprod : G5 = V5 * J5 * V5.transpose := by
    have hij (i j : Fin 5) : (V5 * J5 * V5.transpose) i j =
        ∑ k : Fin 5, V5 i k * (Matrix.diagonal ![-1, 1, 1, 1, (0 : ℝ)] k k) * V5 j k := by
      rw [Matrix.mul_apply]; congr 1; ext k; simp [Matrix.mul_apply, J5, Matrix.diagonal]
    ext i j; rw [hij]
    have h21 : lorentzPair C₂ C₁ = 1 - 2 * Q₁ := (lorentzPair_comm C₂ C₁).trans h12
    have h32 : lorentzPair C₃ C₂ = 1 - 2 * Q₂ := (lorentzPair_comm C₃ C₂).trans h23
    have h13 : lorentzPair C₁ C₃ = 1 - 2 * Q₃ := (lorentzPair_comm C₁ C₃).trans h31
    have h10 : lorentzPair C₀ C₁ = 1 := (lorentzPair_comm C₀ C₁).trans h01
    have h20 : lorentzPair C₀ C₂ = 1 := (lorentzPair_comm C₀ C₂).trans h02
    have h30 : lorentzPair C₀ C₃ = 1 := (lorentzPair_comm C₀ C₃).trans h03
    fin_cases i <;> fin_cases j <;> dsimp [G5, V5] <;>
      simp only [vRow5_j5_mul, vRow5_j5_ea, ea_j5_vRow5, ea_j5_ea, lorentzPair_self,
        h01, h02, h03, h10, h20, h30, h12, h21, h23, h32, h31, h13] <;> rfl
  have hdet0 : G5.det = 0 := by
    rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]; simp [Fin.prod_univ_five]
  have hdet_eval : G5.det = 4 * (tripleU C₁ C₂ C₃ * C₀.a ^ 2 -
      2 * tripleV C₁ C₂ C₃ * C₀.a + tripleW C₁ C₂ C₃) := by
    rw [Matrix.det_succ_row G5 4]
    have hv : ∀ j : Fin 5, (-1 : ℝ) ^ ((4 : Fin 5) + j : ℕ) = (-1 : ℝ) ^ (j : ℕ) := by
      intro j; fin_cases j <;> norm_num
    simp only [Fin.sum_univ_five, Fin.isValue, hv]
    have h40 : G5 4 0 = C₁.a := rfl; have h41 : G5 4 1 = C₂.a := rfl
    have h42 : G5 4 2 = C₃.a := rfl; have h43 : G5 4 3 = C₀.a := rfl; have h44 : G5 4 4 = 0 := rfl
    rw [h40, h41, h42, h43, h44]
    have hsub0 : (G5.submatrix (4 : Fin 5).succAbove (0 : Fin 5).succAbove).det =
        4 * Q₂ * (Q₁ * C₀.a + Q₃ * C₀.a - Q₂ * C₀.a - Q₁ * C₃.a - Q₃ * C₂.a + Q₂ * C₁.a) := by
      have hm : G5.submatrix (4 : Fin 5).succAbove (0 : Fin 5).succAbove =
          Matrix.of ![![1 - 2 * Q₁, 1 - 2 * Q₃, 1, C₁.a],
                      ![1,          1 - 2 * Q₂, 1, C₂.a],
                      ![1 - 2 * Q₂, 1,          1, C₃.a],
                      ![1,          1,          1, C₀.a]] := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hm, det_of_fin_four']; ring
    have hsub1 : (G5.submatrix (4 : Fin 5).succAbove (1 : Fin 5).succAbove).det =
        -4 * Q₃ * (Q₂ * C₀.a + Q₁ * C₀.a - Q₃ * C₀.a - Q₂ * C₁.a - Q₁ * C₃.a + Q₃ * C₂.a) := by
      have hm : G5.submatrix (4 : Fin 5).succAbove (1 : Fin 5).succAbove =
          Matrix.of ![![1,          1 - 2 * Q₃, 1, C₁.a],
                      ![1 - 2 * Q₁, 1 - 2 * Q₂, 1, C₂.a],
                      ![1 - 2 * Q₃, 1,          1, C₃.a],
                      ![1,          1,          1, C₀.a]] := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hm, det_of_fin_four']; ring
    have hsub2 : (G5.submatrix (4 : Fin 5).succAbove (2 : Fin 5).succAbove).det =
        4 * Q₁ * (Q₃ * C₀.a + Q₂ * C₀.a - Q₁ * C₀.a - Q₃ * C₂.a - Q₂ * C₁.a + Q₁ * C₃.a) := by
      have hm : G5.submatrix (4 : Fin 5).succAbove (2 : Fin 5).succAbove =
          Matrix.of ![![1,          1 - 2 * Q₁, 1, C₁.a],
                      ![1 - 2 * Q₁, 1,          1, C₂.a],
                      ![1 - 2 * Q₃, 1 - 2 * Q₂, 1, C₃.a],
                      ![1,          1,          1, C₀.a]] := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hm, det_of_fin_four']; ring
    have hsub3 : (G5.submatrix (4 : Fin 5).succAbove (3 : Fin 5).succAbove).det =
        4 * (tripleV C₁ C₂ C₃ - tripleU C₁ C₂ C₃ * C₀.a) := by
      have hm : G5.submatrix (4 : Fin 5).succAbove (3 : Fin 5).succAbove =
          Matrix.of ![![1,          1 - 2 * Q₁, 1 - 2 * Q₃, C₁.a],
                      ![1 - 2 * Q₁, 1,          1 - 2 * Q₂, C₂.a],
                      ![1 - 2 * Q₃, 1 - 2 * Q₂, 1,          C₃.a],
                      ![1,          1,          1,          C₀.a]] := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hm, det_of_fin_four', tripleU_def, tripleV_def]
      simp only [tripleWeight_def, Q₁, Q₂, Q₃]; ring
    rw [hsub0, hsub1, hsub2, hsub3, tripleU_def, tripleV_def, tripleW_def]
    simp only [tripleWeight_def, Q₁, Q₂, Q₃]; norm_num; ring
  linarith

end LinearSystem

/-! ### Section 2: General `U ≠ 0` Solver, Solution Count, Reversal Duality, and `PM` System -/

section GeneralSolver

/-- Normalization identity `b₀² + c₀² - a₀ d₀ = 1` for the general Apollonius solver. -/
theorem apolloniusGeneralSolution_norm {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let rt := Real.sqrt
      (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    ((tripleVb C₁ C₂ C₃ + s * delta2 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃) ^ 2 +
      ((tripleVc C₁ C₂ C₃ + s * delta3 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃) ^ 2 -
      ((tripleV C₁ C₂ C₃ + s * delta4 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃) *
        ((tripleVd C₁ C₂ C₃ + s * delta1 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃) = 1 := by
  intro rt
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrt2 : rt ^ 2 =
      inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ :=
    Real.sq_sqrt hQ
  have hnorm := tripleV_norm_eq C₁ C₂ C₃; have horth := tripleV_lorentz_delta C₁ C₂ C₃
  have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃
  have hnum :
      (tripleVb C₁ C₂ C₃ + s * delta2 C₁ C₂ C₃ * rt) ^ 2 +
        (tripleVc C₁ C₂ C₃ + s * delta3 C₁ C₂ C₃ * rt) ^ 2 -
        (tripleV C₁ C₂ C₃ + s * delta4 C₁ C₂ C₃ * rt) *
          (tripleVd C₁ C₂ C₃ + s * delta1 C₁ C₂ C₃ * rt) =
      tripleU C₁ C₂ C₃ ^ 2 := by
    calc
      (tripleVb C₁ C₂ C₃ + s * delta2 C₁ C₂ C₃ * rt) ^ 2 +
          (tripleVc C₁ C₂ C₃ + s * delta3 C₁ C₂ C₃ * rt) ^ 2 -
          (tripleV C₁ C₂ C₃ + s * delta4 C₁ C₂ C₃ * rt) *
            (tripleVd C₁ C₂ C₃ + s * delta1 C₁ C₂ C₃ * rt)
        = (tripleVb C₁ C₂ C₃ ^ 2 + tripleVc C₁ C₂ C₃ ^ 2 -
            tripleV C₁ C₂ C₃ * tripleVd C₁ C₂ C₃) +
          2 * s * rt * (tripleVb C₁ C₂ C₃ * delta2 C₁ C₂ C₃ +
            tripleVc C₁ C₂ C₃ * delta3 C₁ C₂ C₃ -
            (tripleV C₁ C₂ C₃ * delta1 C₁ C₂ C₃ +
              tripleVd C₁ C₂ C₃ * delta4 C₁ C₂ C₃) / 2) +
          s ^ 2 * rt ^ 2 * (delta2 C₁ C₂ C₃ ^ 2 + delta3 C₁ C₂ C₃ ^ 2 -
            delta1 C₁ C₂ C₃ * delta4 C₁ C₂ C₃) := by ring
      _ = tripleU C₁ C₂ C₃ ^ 2 := by rw [hnorm, horth, hs2, hrt2, ← h4U]; ring
  field_simp [hU]; linarith [hnum]

/-- Explicit general Apollonius circle for `(C₁, C₂, C₃)` when `tripleU C₁ C₂ C₃ ≠ 0` and
`0 ≤ Q₁ * Q₂ * Q₃`, indexed by branch sign `s ∈ {1, -1}` (well-defined with no `0/0`
indeterminacy even when `delta4 C₁ C₂ C₃ = 0`). -/
def apolloniusGeneralSolution (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) : OrientedCircle :=
  let rt := Real.sqrt
    (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
  mkCoeffs
    ((tripleV C₁ C₂ C₃ + s * delta4 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
    ((tripleVb C₁ C₂ C₃ + s * delta2 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
    ((tripleVc C₁ C₂ C₃ + s * delta3 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
    ((tripleVd C₁ C₂ C₃ + s * delta1 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
    (apolloniusGeneralSolution_norm hU hQ s hs)

theorem apolloniusGeneralSolution_def (C₁ C₂ C₃ : OrientedCircle) (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs =
      let rt := Real.sqrt
        (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
      mkCoeffs
        ((tripleV C₁ C₂ C₃ + s * delta4 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
        ((tripleVb C₁ C₂ C₃ + s * delta2 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
        ((tripleVc C₁ C₂ C₃ + s * delta3 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
        ((tripleVd C₁ C₂ C₃ + s * delta1 C₁ C₂ C₃ * rt) / tripleU C₁ C₂ C₃)
        (apolloniusGeneralSolution_norm hU hQ s hs) := by rfl

@[simp, grind =] theorem apolloniusGeneralSolution_a (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs).a =
      (tripleV C₁ C₂ C₃ + s * delta4 C₁ C₂ C₃ *
        Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
          inversiveInvariant C₃ C₁)) / tripleU C₁ C₂ C₃ := mkCoeffs_a ..

@[simp, grind =] theorem apolloniusGeneralSolution_b (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs).b =
      (tripleVb C₁ C₂ C₃ + s * delta2 C₁ C₂ C₃ *
        Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
          inversiveInvariant C₃ C₁)) / tripleU C₁ C₂ C₃ := mkCoeffs_b ..

@[simp, grind =] theorem apolloniusGeneralSolution_c (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs).c =
      (tripleVc C₁ C₂ C₃ + s * delta3 C₁ C₂ C₃ *
        Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
          inversiveInvariant C₃ C₁)) / tripleU C₁ C₂ C₃ := mkCoeffs_c ..

@[simp, grind =] theorem apolloniusGeneralSolution_d (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs).d =
      (tripleVd C₁ C₂ C₃ + s * delta1 C₁ C₂ C₃ *
        Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
          inversiveInvariant C₃ C₁)) / tripleU C₁ C₂ C₃ := mkCoeffs_d ..

/-- Every `apolloniusGeneralSolution` is tangent to `C₁`, `C₂`, and `C₃`. -/
theorem isTangent_apolloniusGeneralSolution (C₁ C₂ C₃ : OrientedCircle)
    (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let sol := apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs
    IsTangent sol C₁ ∧ IsTangent sol C₂ ∧ IsTangent sol C₃ := by
  dsimp only; rw [sys3_iff]
  simp only [apolloniusGeneralSolution_a, apolloniusGeneralSolution_b,
    apolloniusGeneralSolution_c, apolloniusGeneralSolution_d]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hU]; linear_combination tripleV_pairing_fst C₁ C₂ C₃ -
      s * Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
        inversiveInvariant C₃ C₁) * delta_row_syzygy_fst C₁ C₂ C₃
  · field_simp [hU]; linear_combination tripleV_pairing_snd C₁ C₂ C₃ -
      s * Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
        inversiveInvariant C₃ C₁) * delta_row_syzygy_snd C₁ C₂ C₃
  · field_simp [hU]; linear_combination tripleV_pairing_thd C₁ C₂ C₃ -
      s * Real.sqrt (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
        inversiveInvariant C₃ C₁) * delta_row_syzygy_thd C₁ C₂ C₃

/-- Any homogeneous solution `(R_a, R_b, R_c, R_d)` of `2 bᵢ R_b + 2 cᵢ R_c - aᵢ R_d - dᵢ R_a = 0`
for `i = 1, 2, 3` is proportional to `(Δ₄, Δ₂, Δ₃, Δ₁)` with factor `L / (4 U)`. -/
private lemma hom_sys3_proportional {C₁ C₂ C₃ : OrientedCircle} {Ra Rb Rc Rd : ℝ}
    (he1 : 2 * C₁.b * Rb + 2 * C₁.c * Rc - C₁.a * Rd - C₁.d * Ra = 0)
    (he2 : 2 * C₂.b * Rb + 2 * C₂.c * Rc - C₂.a * Rd - C₂.d * Ra = 0)
    (he3 : 2 * C₃.b * Rb + 2 * C₃.c * Rc - C₃.a * Rd - C₃.d * Ra = 0) :
    let L := Rb * delta2 C₁ C₂ C₃ + Rc * delta3 C₁ C₂ C₃ -
      (Ra * delta1 C₁ C₂ C₃ + Rd * delta4 C₁ C₂ C₃) / 2
    4 * tripleU C₁ C₂ C₃ * Ra = L * delta4 C₁ C₂ C₃ ∧
    4 * tripleU C₁ C₂ C₃ * Rb = L * delta2 C₁ C₂ C₃ ∧
    4 * tripleU C₁ C₂ C₃ * Rc = L * delta3 C₁ C₂ C₃ ∧
    4 * tripleU C₁ C₂ C₃ * Rd = L * delta1 C₁ C₂ C₃ := by
  intro L
  have hm_ab : Rb * delta4 C₁ C₂ C₃ = Ra * delta2 C₁ C₂ C₃ := by
    rw [delta4_eq, delta2_eq]; linear_combination -((C₂.a * C₃.c - C₃.a * C₂.c) / 2) * he1 +
      ((C₁.a * C₃.c - C₃.a * C₁.c) / 2) * he2 - ((C₁.a * C₂.c - C₂.a * C₁.c) / 2) * he3
  have hm_ac : Rc * delta4 C₁ C₂ C₃ = Ra * delta3 C₁ C₂ C₃ := by
    rw [delta4_eq, delta3_eq]; linear_combination ((C₂.a * C₃.b - C₃.a * C₂.b) / 2) * he1 -
      ((C₁.a * C₃.b - C₃.a * C₁.b) / 2) * he2 + ((C₁.a * C₂.b - C₂.a * C₁.b) / 2) * he3
  have hm_ad : Rd * delta4 C₁ C₂ C₃ = Ra * delta1 C₁ C₂ C₃ := by
    rw [delta4_eq, delta1_eq]; linear_combination -(C₂.b * C₃.c - C₃.b * C₂.c) * he1 +
      (C₁.b * C₃.c - C₃.b * C₁.c) * he2 - (C₁.b * C₂.c - C₂.b * C₁.c) * he3
  have hm_bc : Rb * delta3 C₁ C₂ C₃ = Rc * delta2 C₁ C₂ C₃ := by
    rw [delta2_eq, delta3_eq]; linear_combination -((C₂.a * C₃.d - C₃.a * C₂.d) / 4) * he1 +
      ((C₁.a * C₃.d - C₃.a * C₁.d) / 4) * he2 - ((C₁.a * C₂.d - C₂.a * C₁.d) / 4) * he3
  have hm_bd : Rb * delta1 C₁ C₂ C₃ = Rd * delta2 C₁ C₂ C₃ := by
    rw [delta1_eq, delta2_eq]; linear_combination -((C₂.c * C₃.d - C₃.c * C₂.d) / 2) * he1 +
      ((C₁.c * C₃.d - C₃.c * C₁.d) / 2) * he2 - ((C₁.c * C₂.d - C₂.c * C₁.d) / 2) * he3
  have hm_cd : Rc * delta1 C₁ C₂ C₃ = Rd * delta3 C₁ C₂ C₃ := by
    rw [delta1_eq, delta3_eq]; linear_combination ((C₂.b * C₃.d - C₃.b * C₂.d) / 2) * he1 -
      ((C₁.b * C₃.d - C₃.b * C₁.d) / 2) * he2 + ((C₁.b * C₂.d - C₂.b * C₁.d) / 2) * he3
  have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃
  dsimp only [L]; refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination Ra * h4U - delta2 C₁ C₂ C₃ * hm_ab - delta3 C₁ C₂ C₃ * hm_ac +
      (delta4 C₁ C₂ C₃ / 2) * hm_ad
  · linear_combination Rb * h4U + delta3 C₁ C₂ C₃ * hm_bc - (delta1 C₁ C₂ C₃ / 2) * hm_ab -
      (delta4 C₁ C₂ C₃ / 2) * hm_bd
  · linear_combination Rc * h4U - delta2 C₁ C₂ C₃ * hm_bc - (delta1 C₁ C₂ C₃ / 2) * hm_ac -
      (delta4 C₁ C₂ C₃ / 2) * hm_cd
  · linear_combination Rd * h4U - delta2 C₁ C₂ C₃ * hm_bd - delta3 C₁ C₂ C₃ * hm_cd -
      (delta1 C₁ C₂ C₃ / 2) * hm_ad

/-- Complete characterization of oriented Apollonius solutions when `tripleU C₁ C₂ C₃ ≠ 0`. -/
theorem apollonius_general_iff {C₀ C₁ C₂ C₃ : OrientedCircle} (hU : tripleU C₁ C₂ C₃ ≠ 0) :
    IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ ↔
      ∃ (hQ : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁)
        (s : ℝ) (hs : s = 1 ∨ s = -1),
        C₀ = apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hs1, hs2, hs3⟩ := (sys3_iff C₀ C₁ C₂ C₃).mp ⟨h1, h2, h3⟩
    let U := tripleU C₁ C₂ C₃
    let Ra := U * C₀.a - tripleV C₁ C₂ C₃; let Rb := U * C₀.b - tripleVb C₁ C₂ C₃
    let Rc := U * C₀.c - tripleVc C₁ C₂ C₃; let Rd := U * C₀.d - tripleVd C₁ C₂ C₃
    have he1 : 2 * C₁.b * Rb + 2 * C₁.c * Rc - C₁.a * Rd - C₁.d * Ra = 0 := by
      dsimp only [Ra, Rb, Rc, Rd, U]; linear_combination U * hs1 - tripleV_pairing_fst C₁ C₂ C₃
    have he2 : 2 * C₂.b * Rb + 2 * C₂.c * Rc - C₂.a * Rd - C₂.d * Ra = 0 := by
      dsimp only [Ra, Rb, Rc, Rd, U]; linear_combination U * hs2 - tripleV_pairing_snd C₁ C₂ C₃
    have he3 : 2 * C₃.b * Rb + 2 * C₃.c * Rc - C₃.a * Rd - C₃.d * Ra = 0 := by
      dsimp only [Ra, Rb, Rc, Rd, U]; linear_combination U * hs3 - tripleV_pairing_thd C₁ C₂ C₃
    obtain ⟨hRa, hRb, hRc, hRd⟩ := hom_sys3_proportional he1 he2 he3
    set L := Rb * delta2 C₁ C₂ C₃ + Rc * delta3 C₁ C₂ C₃ -
      (Ra * delta1 C₁ C₂ C₃ + Rd * delta4 C₁ C₂ C₃) / 2
    let t := L / (4 * U)
    have h4U_ne : 4 * U ≠ 0 := mul_ne_zero (by norm_num) hU
    have hRa' : Ra = t * delta4 C₁ C₂ C₃ := by dsimp only [t, U]; field_simp [hU]; linarith [hRa]
    have hRb' : Rb = t * delta2 C₁ C₂ C₃ := by dsimp only [t, U]; field_simp [hU]; linarith [hRb]
    have hRc' : Rc = t * delta3 C₁ C₂ C₃ := by dsimp only [t, U]; field_simp [hU]; linarith [hRc]
    have hRd' : Rd = t * delta1 C₁ C₂ C₃ := by dsimp only [t, U]; field_simp [hU]; linarith [hRd]
    set Q₁ := inversiveInvariant C₁ C₂; set Q₂ := inversiveInvariant C₂ C₃
    set Q₃ := inversiveInvariant C₃ C₁
    have hC0_V : 2 * C₀.b * tripleVb C₁ C₂ C₃ + 2 * C₀.c * tripleVc C₁ C₂ C₃ -
        C₀.a * tripleVd C₁ C₂ C₃ - C₀.d * tripleV C₁ C₂ C₃ = 2 * (U - 4 * Q₁ * Q₂ * Q₃) := by
      simp only [tripleV_def, tripleVb_def, tripleVc_def, tripleVd_def, tripleWeight_def]
      set w₂ := Q₂ * (Q₂ - Q₃ - Q₁); set w₃ := Q₃ * (Q₃ - Q₁ - Q₂)
      set w₁ := Q₁ * (Q₁ - Q₂ - Q₃)
      have hw : w₂ + w₃ + w₁ = U - 4 * Q₁ * Q₂ * Q₃ := by
        dsimp only [w₂, w₃, w₁, U]; rw [tripleU_def]; ring
      linear_combination w₂ * hs1 + w₃ * hs2 + w₁ * hs3 + 2 * hw
    have hR_norm : Rb ^ 2 + Rc ^ 2 - Ra * Rd = 4 * U * (Q₁ * Q₂ * Q₃) := by
      dsimp only [Ra, Rb, Rc, Rd]
      linear_combination U ^ 2 * C₀.norm_eq - U * hC0_V + tripleV_norm_eq C₁ C₂ C₃
    have hR_norm2 : Rb ^ 2 + Rc ^ 2 - Ra * Rd = 4 * U * t ^ 2 := by
      rw [hRa', hRb', hRc', hRd']
      linear_combination t ^ 2 * (four_mul_tripleU_eq_deltas C₁ C₂ C₃).symm
    have ht2 : t ^ 2 = Q₁ * Q₂ * Q₃ := mul_left_cancel₀ h4U_ne (by linarith)
    have hQ : 0 ≤ Q₁ * Q₂ * Q₃ := by rw [← ht2]; positivity
    have ht_abs : t = Real.sqrt (Q₁ * Q₂ * Q₃) ∨ t = -Real.sqrt (Q₁ * Q₂ * Q₃) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [ht2, Real.sq_sqrt hQ])
    obtain ⟨s, hs, hts⟩ : ∃ s, (s = 1 ∨ s = -1) ∧ t = s * Real.sqrt (Q₁ * Q₂ * Q₃) := by
      rcases ht_abs with h | h
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨-1, Or.inr rfl, by simp [h]⟩
    rw [hts] at hRa' hRb' hRc' hRd'
    dsimp only [Ra, Rb, Rc, Rd, U, Q₁, Q₂, Q₃] at hRa' hRb' hRc' hRd'
    refine ⟨hQ, s, hs, ext_coeffs ?_ ?_ ?_ ?_⟩
    · rw [apolloniusGeneralSolution_a]; field_simp [hU]; linarith [hRa']
    · rw [apolloniusGeneralSolution_b]; field_simp [hU]; linarith [hRb']
    · rw [apolloniusGeneralSolution_c]; field_simp [hU]; linarith [hRc']
    · rw [apolloniusGeneralSolution_d]; field_simp [hU]; linarith [hRd']
  · rintro ⟨hQ, s, hs, rfl⟩
    exact isTangent_apolloniusGeneralSolution C₁ C₂ C₃ hU hQ s hs

/-- When `tripleU C₁ C₂ C₃ ≠ 0` and `Q₁ * Q₂ * Q₃ < 0`, no oriented Apollonius circle exists. -/
theorem apollonius_general_empty_of_neg {C₁ C₂ C₃ : OrientedCircle} (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ < 0)
    (C₀ : OrientedCircle) : ¬ (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) := by
  intro h; obtain ⟨hQ', -, -, -⟩ := (apollonius_general_iff hU).mp h; linarith

/-- When `tripleU C₁ C₂ C₃ ≠ 0` and `Q₁ * Q₂ * Q₃ = 0`, the `s = 1` and `s = -1` branches coincide
and give the unique oriented Apollonius circle. -/
theorem apollonius_general_unique_of_zero {C₁ C₂ C₃ : OrientedCircle} (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ = 0) :
    let hQ0 :
      0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ :=
      le_of_eq hQ.symm
    apolloniusGeneralSolution C₁ C₂ C₃ hU hQ0 1 (Or.inl rfl) =
      apolloniusGeneralSolution C₁ C₂ C₃ hU hQ0 (-1) (Or.inr rfl) ∧
    ∀ C₀ : OrientedCircle,
      (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔
        C₀ = apolloniusGeneralSolution C₁ C₂ C₃ hU hQ0 1 (Or.inl rfl) := by
  intro hQ0
  have heq_branch : ∀ (hQ' : 0 ≤ inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ C₁) (s : ℝ) (hs : s = 1 ∨ s = -1),
      apolloniusGeneralSolution C₁ C₂ C₃ hU hQ' s hs =
        apolloniusGeneralSolution C₁ C₂ C₃ hU hQ0 1 (Or.inl rfl) := by
    intro hQ' s hs; apply ext_coeffs <;>
      simp [apolloniusGeneralSolution_a, apolloniusGeneralSolution_b,
        apolloniusGeneralSolution_c, apolloniusGeneralSolution_d, hQ]
  refine ⟨(heq_branch hQ0 (-1) (Or.inr rfl)).symm, fun C₀ => ?_⟩
  rw [apollonius_general_iff hU]
  exact ⟨fun ⟨hQ', s, hs, hC⟩ => hC.trans (heq_branch hQ' s hs),
    fun hC => ⟨hQ0, 1, Or.inl rfl, hC⟩⟩

/-- When `tripleU C₁ C₂ C₃ ≠ 0` and `0 < Q₁ * Q₂ * Q₃`, the `s = 1` and `s = -1` branches yield
two distinct oriented Apollonius circles exhausting all solutions. -/
theorem apollonius_general_two_of_pos {C₁ C₂ C₃ : OrientedCircle} (hU : tripleU C₁ C₂ C₃ ≠ 0)
    (hQ : 0 < inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) :
    let solPos := apolloniusGeneralSolution C₁ C₂ C₃ hU hQ.le 1 (Or.inl rfl)
    let solNeg := apolloniusGeneralSolution C₁ C₂ C₃ hU hQ.le (-1) (Or.inr rfl)
    solPos ≠ solNeg ∧
    ∀ C₀ : OrientedCircle,
      (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔ C₀ = solPos ∨ C₀ = solNeg := by
  intro solPos solNeg
  refine ⟨?_, fun C₀ => ?_⟩
  · intro heq
    have hrt : 0 < Real.sqrt
        (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) :=
      Real.sqrt_pos.mpr hQ
    have ha := congr_arg OrientedCircle.a heq; have hb := congr_arg OrientedCircle.b heq
    have hc := congr_arg OrientedCircle.c heq
    simp only [solPos, solNeg, apolloniusGeneralSolution_a, apolloniusGeneralSolution_b,
      apolloniusGeneralSolution_c, div_left_inj₀ hU] at ha hb hc
    have hd4 : delta4 C₁ C₂ C₃ = 0 := by nlinarith
    have hd2 : delta2 C₁ C₂ C₃ = 0 := by nlinarith
    have hd3 : delta3 C₁ C₂ C₃ = 0 := by nlinarith
    have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃
    rw [hd4, hd2, hd3] at h4U; exact hU (by linarith)
  · rw [apollonius_general_iff hU]
    constructor
    · rintro ⟨_, s, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hQ.le, 1, Or.inl rfl, rfl⟩
      · exact ⟨hQ.le, -1, Or.inr rfl, rfl⟩

/-- Oriented tangency is preserved under simultaneous reversal of both circles. -/
theorem isTangent_neg_neg (C₁ C₂ : OrientedCircle) :
    IsTangent (-C₁) (-C₂) ↔ IsTangent C₁ C₂ := by simp [isTangent_iff]

/-- Reversing two given circles produces the negations of the solutions obtained by reversing the
remaining single circle. -/
theorem apollonius_neg_two_iff_neg_one (C₀ C₁ C₂ C₃ : OrientedCircle) :
    (IsTangent C₀ (-C₁) ∧ IsTangent C₀ (-C₂) ∧ IsTangent C₀ C₃) ↔
      (IsTangent (-C₀) C₁ ∧ IsTangent (-C₀) C₂ ∧ IsTangent (-C₀) (-C₃)) := by
  rw [← isTangent_neg_neg C₀ (-C₁), ← isTangent_neg_neg C₀ (-C₂), ← isTangent_neg_neg C₀ C₃,
    neg_neg, neg_neg]

/-- List of four invariant products controlling the non-oriented Apollonius solution count across
the four independent single-circle reversal classes. -/
def apolloniusFourProducts (C₁ C₂ C₃ : OrientedCircle) : List ℝ :=
  let Q₁ := inversiveInvariant C₁ C₂; let Q₂ := inversiveInvariant C₂ C₃
  let Q₃ := inversiveInvariant C₃ C₁
  [Q₁ * Q₂ * Q₃, (1 - Q₁) * Q₂ * (1 - Q₃), (1 - Q₁) * (1 - Q₂) * Q₃, Q₁ * (1 - Q₂) * (1 - Q₃)]

theorem apolloniusFourProducts_def (C₁ C₂ C₃ : OrientedCircle) :
    apolloniusFourProducts C₁ C₂ C₃ =
      [inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁,
       (1 - inversiveInvariant C₁ C₂) * inversiveInvariant C₂ C₃ *
         (1 - inversiveInvariant C₃ C₁),
       (1 - inversiveInvariant C₁ C₂) * (1 - inversiveInvariant C₂ C₃) *
         inversiveInvariant C₃ C₁,
       inversiveInvariant C₁ C₂ * (1 - inversiveInvariant C₂ C₃) *
         (1 - inversiveInvariant C₃ C₁)] := by rfl

/-- The four entries of `apolloniusFourProducts` equal the triple invariant products of
`(C₁, C₂, C₃)`, `(-C₁, C₂, C₃)`, `(C₁, -C₂, C₃)`, and `(C₁, C₂, -C₃)`, and every circle `C₀`
that is tangent or counter-tangent to each of `C₁, C₂, C₃` has `C₀` or `-C₀` as an oriented
Apollonius solution of one of these four triples. -/
theorem apollonius_eight_configurations (C₀ C₁ C₂ C₃ : OrientedCircle) :
    apolloniusFourProducts C₁ C₂ C₃ =
      [inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁,
       inversiveInvariant (-C₁) C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ (-C₁),
       inversiveInvariant C₁ (-C₂) * inversiveInvariant (-C₂) C₃ * inversiveInvariant C₃ C₁,
       inversiveInvariant C₁ C₂ * inversiveInvariant C₂ (-C₃) * inversiveInvariant (-C₃) C₁] ∧
    (((IsTangent C₀ C₁ ∨ IsCounterTangent C₀ C₁) ∧
      (IsTangent C₀ C₂ ∨ IsCounterTangent C₀ C₂) ∧
      (IsTangent C₀ C₃ ∨ IsCounterTangent C₀ C₃)) ↔
      (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ∨
      (IsTangent (-C₀) C₁ ∧ IsTangent (-C₀) C₂ ∧ IsTangent (-C₀) C₃) ∨
      (IsTangent C₀ (-C₁) ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ∨
      (IsTangent (-C₀) (-C₁) ∧ IsTangent (-C₀) C₂ ∧ IsTangent (-C₀) C₃) ∨
      (IsTangent C₀ C₁ ∧ IsTangent C₀ (-C₂) ∧ IsTangent C₀ C₃) ∨
      (IsTangent (-C₀) C₁ ∧ IsTangent (-C₀) (-C₂) ∧ IsTangent (-C₀) C₃) ∨
      (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ (-C₃)) ∨
      (IsTangent (-C₀) C₁ ∧ IsTangent (-C₀) C₂ ∧ IsTangent (-C₀) (-C₃))) := by
  refine ⟨by simp [apolloniusFourProducts_def], ?_⟩
  simp only [isCounterTangent_iff_isTangent_neg_right, ← isTangent_neg_neg C₀, neg_neg]; tauto

/-- For proper circles (`C₀.a ≠ 0` and `Cᵢ.a ≠ 0`), oriented tangency `IsTangent C₀ Cᵢ` is
equivalent to the signed-radius distance equation `(f₀ - fᵢ)² + (g₀ - gᵢ)² - (1/a₀ - 1/aᵢ)² = 0`.
-/
theorem isTangent_iff_signed_radius_dist {C₀ Cᵢ : OrientedCircle}
    (ha₀ : C₀.a ≠ 0) (haᵢ : Cᵢ.a ≠ 0) :
    IsTangent C₀ Cᵢ ↔
      (C₀.center 0 - Cᵢ.center 0) ^ 2 + (C₀.center 1 - Cᵢ.center 1) ^ 2 -
        (1 / C₀.a - 1 / Cᵢ.a) ^ 2 = 0 := by
  rw [isTangent_iff_linear, center_apply_zero, center_apply_one, center_apply_zero,
    center_apply_one]
  have hident :
      C₀.a ^ 2 * Cᵢ.a ^ 2 *
        ((-(C₀.b / C₀.a) - -(Cᵢ.b / Cᵢ.a)) ^ 2 + (-(C₀.c / C₀.a) - -(Cᵢ.c / Cᵢ.a)) ^ 2 -
          (1 / C₀.a - 1 / Cᵢ.a) ^ 2) =
      C₀.a ^ 2 * (Cᵢ.b ^ 2 + Cᵢ.c ^ 2 - Cᵢ.a * Cᵢ.d - 1) +
        Cᵢ.a ^ 2 * (C₀.b ^ 2 + C₀.c ^ 2 - C₀.a * C₀.d - 1) -
        C₀.a * Cᵢ.a * (2 * Cᵢ.b * C₀.b + 2 * Cᵢ.c * C₀.c - Cᵢ.a * C₀.d - C₀.a * Cᵢ.d - 2) := by
    field_simp [ha₀, haᵢ]; ring
  rw [Cᵢ.norm_eq, C₀.norm_eq] at hident
  have hmul : C₀.a * Cᵢ.a ≠ 0 := mul_ne_zero ha₀ haᵢ
  have hsq : C₀.a ^ 2 * Cᵢ.a ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha₀) (pow_ne_zero 2 haᵢ)
  constructor
  · intro h; apply mul_left_cancel₀ hsq; rw [hident, h]; ring
  · intro h; rw [h, mul_zero] at hident
    have h0 : 2 * Cᵢ.b * C₀.b + 2 * Cᵢ.c * C₀.c - Cᵢ.a * C₀.d - C₀.a * Cᵢ.d - 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hmul
    linarith

/-- Eliminating `(f₀, g₀)` from the signed-radius system
`(f₀ - fᵢ)² + (g₀ - gᵢ)² - (1/a₀ - 1/aᵢ)² = 0` (`i = 1, 2, 3`) yields the curvature quadratic
`U a₀² - 2 V a₀ + W = 0`. -/
theorem pm_system_elimination {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (ha₃ : C₃.a ≠ 0) {f₀ g₀ a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (h1 : (f₀ - C₁.center 0) ^ 2 + (g₀ - C₁.center 1) ^ 2 - (1 / a₀ - 1 / C₁.a) ^ 2 = 0)
    (h2 : (f₀ - C₂.center 0) ^ 2 + (g₀ - C₂.center 1) ^ 2 - (1 / a₀ - 1 / C₂.a) ^ 2 = 0)
    (h3 : (f₀ - C₃.center 0) ^ 2 + (g₀ - C₃.center 1) ^ 2 - (1 / a₀ - 1 / C₃.a) ^ 2 = 0) :
    tripleU C₁ C₂ C₃ * a₀ ^ 2 - 2 * tripleV C₁ C₂ C₃ * a₀ + tripleW C₁ C₂ C₃ = 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f₀, g₀]
  let C₀ := ofCenterCurvature p₀ a₀ ha₀
  have hC0a : C₀.a = a₀ := ofCenterCurvature_a p₀ ha₀
  have hC0c : C₀.center = p₀ := ofCenterCurvature_center p₀ ha₀
  have hp0 : C₀.center 0 = f₀ := by rw [hC0c]; rfl
  have hp1 : C₀.center 1 = g₀ := by rw [hC0c]; rfl
  have ht1 : IsTangent C₀ C₁ :=
    (isTangent_iff_signed_radius_dist (hC0a.symm ▸ ha₀) ha₁).mpr (by rwa [hp0, hp1, hC0a])
  have ht2 : IsTangent C₀ C₂ :=
    (isTangent_iff_signed_radius_dist (hC0a.symm ▸ ha₀) ha₂).mpr (by rwa [hp0, hp1, hC0a])
  have ht3 : IsTangent C₀ C₃ :=
    (isTangent_iff_signed_radius_dist (hC0a.symm ▸ ha₀) ha₃).mpr (by rwa [hp0, hp1, hC0a])
  rw [← hC0a]; exact eqUVW_of_sys3 ht1 ht2 ht3

end GeneralSolver

end Papers.arxiv_2601_05795
