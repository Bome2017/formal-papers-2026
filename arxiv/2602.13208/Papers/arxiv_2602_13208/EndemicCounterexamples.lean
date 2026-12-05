module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.EndemicStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Endemic Eigenvalue Counterexamples and Theorem 7 Formula Errata

Constructs explicit positive-rate counterexamples to the claimed endemic eigenvalues
$\chi_1, \dots, \chi_6$ and quadratic coefficients $C, D$ in Section 5.3 of Yurtoğlu et al.
(`arXiv:2602.13208v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.13208».thm7QuadC`, `Papers.«arxiv-2602.13208».thm7QuadD`:
  printed linear and constant coefficients in the Section 5.3 endemic characteristic quadratic.
- `Papers.«arxiv-2602.13208».thm7WitnessRates`, `Papers.«arxiv-2602.13208».thm7WitnessPoint`:
  explicit positive-rate witness at $\alpha = 1/2$, $u = 0$ with exact interior endemic
  equilibrium $(60, 20, 5, 4, 18, 1, 1, 1)$.
- `Papers.«arxiv-2602.13208».thm7_proof_formulas_errata`:
  verifies $R_0 > 1$, $R_{0,r} > 1$, $D < 0$, exact block characteristic polynomials, failure of
  $-k_1, \dots, -k_5$ to be eigenvalues, and Hurwitz/ABC stability of `thm7WitnessPoint`.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 5.3
  (Theorem 7, lines 1366–1438).

## Formalization notes

- Section 5.3 (Theorem 7, lines 1374–1429): the printed Jacobian omits $1/N_h$ and $1/N_r$
  quotient derivatives, and the claimed eigenvalues $\chi_1, \dots, \chi_6$ and quadratic
  coefficients $C, D$ neither factor $\det(\lambda I - J_{E_*})$ nor satisfy $D > 0$; see
  `thm7_proof_formulas_errata`.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Polynomial Set
open scoped NNReal Topology

private lemma charpoly_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.charpoly =
      ∑ i : Fin 4, (-1 : ℝ[X]) ^ (i : ℕ) * Matrix.charmatrix M i 0 *
        ((Matrix.charmatrix M).submatrix i.succAbove Fin.succ).det := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero]

private lemma charpoly_fin_four_literal
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℝ) :
    (!![a00, a01, a02, a03;
        a10, a11, a12, a13;
        a20, a21, a22, a23;
        a30, a31, a32, a33] : Matrix (Fin 4) (Fin 4) ℝ).charpoly =
      X ^ 4 -
        C (a00 + a11 + a22 + a33) * X ^ 3 +
        C ((a00 * a11 - a01 * a10) + (a00 * a22 - a02 * a20) + (a00 * a33 - a03 * a30) +
          (a11 * a22 - a12 * a21) + (a11 * a33 - a13 * a31) + (a22 * a33 - a23 * a32)) * X ^ 2 -
        C ((a00 * a11 * a22 + a01 * a12 * a20 + a02 * a10 * a21 -
            a02 * a11 * a20 - a01 * a10 * a22 - a00 * a12 * a21) +
          (a00 * a11 * a33 + a01 * a13 * a30 + a03 * a10 * a31 -
            a03 * a11 * a30 - a01 * a10 * a33 - a00 * a13 * a31) +
          (a00 * a22 * a33 + a02 * a23 * a30 + a03 * a20 * a32 -
            a03 * a22 * a30 - a02 * a20 * a33 - a00 * a23 * a32) +
          (a11 * a22 * a33 + a12 * a23 * a31 + a13 * a21 * a32 -
            a13 * a22 * a31 - a12 * a21 * a33 - a11 * a23 * a32)) * X +
        C (a00 * (a11 * a22 * a33 + a12 * a23 * a31 + a13 * a21 * a32 -
            a13 * a22 * a31 - a12 * a21 * a33 - a11 * a23 * a32) -
          a10 * (a01 * a22 * a33 + a02 * a23 * a31 + a03 * a21 * a32 -
            a03 * a22 * a31 - a02 * a21 * a33 - a01 * a23 * a32) +
          a20 * (a01 * a12 * a33 + a02 * a13 * a31 + a03 * a11 * a32 -
            a03 * a12 * a31 - a02 * a11 * a33 - a01 * a13 * a32) -
          a30 * (a01 * a12 * a23 + a02 * a13 * a21 + a03 * a11 * a22 -
            a03 * a12 * a21 - a02 * a11 * a23 - a01 * a13 * a22)) := by
  rw [charpoly_fin_four_eq, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma isHurwitzStable_linear_factor {c : ℝ} (hc : 0 < c) :
    ∀ z : ℂ, aeval z (X + C c) = 0 → z.re < 0 := by
  intro z hz
  simp only [map_add, aeval_X, aeval_C] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  simpa using hc

private lemma isHurwitzStable_mul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (P Q : ℝ[X]) (hchar : M.charpoly = P * Q) :
    M.IsHurwitzStable ↔
      (∀ z : ℂ, aeval z P = 0 → z.re < 0) ∧ (∀ z : ℂ, aeval z Q = 0 → z.re < 0) := by
  rw [Matrix.isHurwitzStable_iff]
  simp only [hchar, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hP, hQ⟩ z hz ↦ hz.elim (hP z) (hQ z)⟩

private lemma rpow_half_sq {q : ℝ} (hq : 0 ≤ q) : (q ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

/-- Printed linear coefficient $C$ in the endemic characteristic quadratic of Section 5.3. -/
noncomputable def thm7QuadC (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  p.μh ^ α + p.μr ^ α +
    (p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / totalHuman xStar +
    p.β3 ^ α * ir xStar / totalRodent xStar + u 0

/-- Printed constant coefficient $D$ in the endemic characteristic quadratic of Section 5.3. -/
noncomputable def thm7QuadD (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  let Nh := totalHuman xStar
  let Nr := totalRodent xStar
  p.μh ^ α * p.μr ^ α +
    ((p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar) / Nh) * p.μr ^ α +
    p.β3 ^ α * ir xStar * p.μh ^ α / Nr +
    p.β2 ^ α * p.β3 ^ α * ih xStar * ir xStar / (Nh * Nr) +
    p.β1 ^ α * p.β3 ^ α * ir xStar ^ 2 / (Nh * Nr) -
    p.α1 ^ α * p.β2 ^ α * sh xStar / Nh -
    p.α3 ^ α * p.β3 ^ α * sr xStar / Nr +
    p.μr ^ α * u 0 +
    p.β3 ^ α * ir xStar * u 0 / Nr

/-- Positive-rate witness at $\alpha = 1/2$, $u = 0$ admitting an exact interior endemic
equilibrium $(60, 20, 5, 4, 18, 1, 1, 1)$ with $R_0 = 4487 / 2880 > 1$ and $R_{0,r} = 3 > 1$. -/
noncomputable def thm7WitnessRates : MonkeypoxRates :=
  { θh := 116 ^ 2, θr := 4 ^ 2, β1 := (649 / 48) ^ 2, β2 := (4487 / 240) ^ 2, β3 := 9 ^ 2,
    α1 := 1, α2 := 1, α3 := 2 ^ 2, φ := 1, τ := 2 ^ 2, γ := 2 ^ 2,
    μh := 1, μr := 1, δh := 1, δr := 1 }

/-- Positivity of `thm7WitnessRates`. -/
theorem thm7WitnessRates_isPositive : thm7WitnessRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; dsimp [thm7WitnessRates]; norm_num

/-- Exact interior endemic equilibrium point $(60, 20, 5, 4, 18, 1, 1, 1)$ for `thm7WitnessRates`
at $\alpha = 1/2$ and $u = 0$ (corresponding to $\phi_h = 1$, $\phi_r = 3$). -/
noncomputable def thm7WitnessPoint : EuclideanSpace ℝ (Fin 8) :=
  repairedEndemicPoint thm7WitnessRates (1 / 2) 0 1 3

/-- Counterexample refuting the printed endemic eigenvalues $\chi_1, \dots, \chi_6$ and quadratic
coefficients $C, D$ in Section 5.3: at `thm7WitnessRates` ($\alpha = 1/2, u = 0$) and the exact
interior endemic equilibrium `thm7WitnessPoint`, $R_0 > 1$ and $R_{0,r} > 1$ hold, yet:
1. $D = -3631 / 428 < 0$ (failing $D > 0$);
2. the true and literal characteristic polynomials have the exact rational factorizations below,
   and none of $-k_1, -k_2, -k_3, -k_4, -k_5$ is a root of either characteristic polynomial;
3. `jacobianEndemic` is Hurwitz-stable and `thm7WitnessPoint` is locally asymptotically stable
   for every $B > 0$. -/
theorem thm7_proof_formulas_errata :
    let p := thm7WitnessRates
    let α : ℝ := 1 / 2
    let xStar := thm7WitnessPoint
    p.IsPositive ∧
      xStar ∈ positiveInteriorRegion ∧
      controlledDrift p α 0 xStar = 0 ∧
      1 < R0 p α 0 ∧
      1 < R0Rodent p α ∧
      thm7QuadD p α 0 xStar < 0 ∧
      (rodentBlockEndemic p α xStar).charpoly =
        X ^ 3 + C 9 * X ^ 2 + C 20 * X + C 16 ∧
      (humanReducedBlockEndemic p α 0 xStar).charpoly =
        (X + C 7) * (X ^ 3 + C 7 * X ^ 2 + C (4929 / 428) * X + C (3579 / 428)) ∧
      (humanCoreEndemicLiteral p α 0 xStar).charpoly =
        X ^ 4 + C 14 * X ^ 3 + C (25901 / 428) * X ^ 2 + C (19281 / 214) * X + C (27213 / 428) ∧
      (rodentBlockEndemicLiteral p α xStar).charpoly =
        X ^ 3 + C 9 * X ^ 2 + C 20 * X + C 18 ∧
      (∀ r ∈ ({-k1 p α, -k2 p α 0, -k3 p α, -k4 p α, -k5 p α} : Finset ℝ),
        (jacobianEndemic p α 0 xStar).charpoly.eval r ≠ 0 ∧
          (jacobianEndemicLiteral p α 0 xStar).charpoly.eval r ≠ 0) ∧
      (jacobianEndemic p α 0 xStar).IsHurwitzStable ∧
      ∀ B > 0, IsLocallyAsymptoticallyStableABC α B (controlledDrift p α 0) xStar := by
  dsimp only
  have hp := thm7WitnessRates_isPositive
  have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow _
  have h4 : (2 ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 2 := rpow_half_sq (by norm_num)
  have h16 : (4 ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 4 := rpow_half_sq (by norm_num)
  have h81 : (9 ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 9 := rpow_half_sq (by norm_num)
  have h116 : (116 ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 116 := rpow_half_sq (by norm_num)
  have hβ1 : ((649 / 48) ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 649 / 48 := rpow_half_sq (by norm_num)
  have hβ2 : ((4487 / 240) ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 4487 / 240 := rpow_half_sq (by norm_num)
  have hk1 : k1 thm7WitnessRates (1 / 2) = 3 := by
    rw [k1_apply]; dsimp [thm7WitnessRates]; rw [h1]; norm_num
  have hk2 : k2 thm7WitnessRates (1 / 2) 0 = 4 := by
    rw [k2_apply]; dsimp [thm7WitnessRates]; rw [h1, h4]; norm_num
  have hk3 : k3 thm7WitnessRates (1 / 2) = 5 := by
    rw [k3_apply]; dsimp [thm7WitnessRates]; rw [h1, h4]; norm_num
  have hk4 : k4 thm7WitnessRates (1 / 2) = 3 := by
    rw [k4_apply]; dsimp [thm7WitnessRates]; rw [h1, h4]; norm_num
  have hk5 : k5 thm7WitnessRates (1 / 2) = 2 := by
    rw [k5_apply]; dsimp [thm7WitnessRates]; rw [h1]; norm_num
  have hD : endemicDenom thm7WitnessRates (1 / 2) 0 1 = 116 := by
    rw [endemicDenom_apply, hk1, hk2, hk3]; dsimp [thm7WitnessRates]; rw [h1]; norm_num
  have hsh : sh thm7WitnessPoint = 60 := by
    dsimp only [thm7WitnessPoint]; rw [sh_repairedEndemicPoint, hk1, hk2, hk3, hD]
    dsimp [thm7WitnessRates]; rw [h116]; norm_num
  have heh : eh thm7WitnessPoint = 20 := by
    dsimp only [thm7WitnessPoint]; rw [eh_repairedEndemicPoint, hk2, hk3, hD]
    dsimp [thm7WitnessRates]; rw [h116]; norm_num
  have hih : ih thm7WitnessPoint = 5 := by
    dsimp only [thm7WitnessPoint]; rw [ih_repairedEndemicPoint, hk3, hD]
    dsimp [thm7WitnessRates]; rw [h1, h116]; norm_num
  have hqh : qh thm7WitnessPoint = 4 := by
    dsimp only [thm7WitnessPoint]; rw [qh_repairedEndemicPoint, hk2, hD]
    dsimp [thm7WitnessRates]; rw [h1, h116]; norm_num
  have hrh : rh thm7WitnessPoint = 18 := by
    dsimp only [thm7WitnessPoint]; rw [rh_repairedEndemicPoint, hk1, hk2, hk3, hD]
    dsimp [thm7WitnessRates]; rw [h1, h4, h116]; norm_num
  have hsr : sr thm7WitnessPoint = 1 := by
    dsimp only [thm7WitnessPoint]; rw [sr_repairedEndemicPoint]
    dsimp [thm7WitnessRates]; rw [h1, h16]; norm_num
  have her : er thm7WitnessPoint = 1 := by
    dsimp only [thm7WitnessPoint]; rw [er_repairedEndemicPoint, hk4]
    dsimp [thm7WitnessRates]; rw [h1, h16]; norm_num
  have hir : ir thm7WitnessPoint = 1 := by
    dsimp only [thm7WitnessPoint]; rw [ir_repairedEndemicPoint, hk4, hk5]
    dsimp [thm7WitnessRates]; rw [h1, h4, h16]; norm_num
  have hNh : totalHuman thm7WitnessPoint = 107 := by
    rw [totalHuman_apply, hsh, heh, hih, hqh, hrh]; norm_num
  have hNr : totalRodent thm7WitnessPoint = 3 := by
    rw [totalRodent_apply, hsr, her, hir]; norm_num
  have hint : thm7WitnessPoint ∈ positiveInteriorRegion :=
    repairedEndemicPoint_mem_positiveInteriorRegion hp (1 / 2) le_rfl le_rfl le_rfl
      zero_lt_one (by norm_num)
  have heq : controlledDrift thm7WitnessRates (1 / 2) 0 thm7WitnessPoint = 0 := by
    refine controlledDrift_repairedEndemicPoint hp (1 / 2) le_rfl le_rfl le_rfl
      zero_le_one (by norm_num) ?_ ?_
    · change 1 * totalHuman thm7WitnessPoint =
        thm7WitnessRates.β1 ^ (1 / 2 : ℝ) * ir thm7WitnessPoint +
          thm7WitnessRates.β2 ^ (1 / 2 : ℝ) * ih thm7WitnessPoint
      rw [hNh, hir, hih]; dsimp [thm7WitnessRates]; rw [hβ1, hβ2]; norm_num
    · change 3 * totalRodent thm7WitnessPoint =
        thm7WitnessRates.β3 ^ (1 / 2 : ℝ) * ir thm7WitnessPoint
      rw [hNr, hir]; dsimp [thm7WitnessRates]; rw [h81]; norm_num
  have hR0 : 1 < R0 thm7WitnessRates (1 / 2) 0 := by
    rw [R0_apply, hk1, hk2]; dsimp [thm7WitnessRates]; rw [h1, hβ2]; norm_num
  have hR0r : 1 < R0Rodent thm7WitnessRates (1 / 2) := by
    rw [R0Rodent_apply, hk4, hk5]; dsimp [thm7WitnessRates]; rw [h4, h81]; norm_num
  have hquadD : thm7QuadD thm7WitnessRates (1 / 2) 0 thm7WitnessPoint < 0 := by
    dsimp only [thm7QuadD]
    rw [hNh, hNr, hsh, hih, hsr, hir]
    dsimp [thm7WitnessRates]
    rw [h1, h4, h81, hβ1, hβ2]
    norm_num
  have hrod_char : (rodentBlockEndemic thm7WitnessRates (1 / 2) thm7WitnessPoint).charpoly =
      X ^ 3 + C 9 * X ^ 2 + C 20 * X + C 16 := by
    rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
    simp only [rodentBlockEndemic_apply, hNr, hsr, hir, hk4, hk5,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp [thm7WitnessRates]
    rw [h1, h4, h81]
    norm_num
  have hhum_red_mat :
      humanReducedBlockEndemic thm7WitnessRates (1 / 2) 0 thm7WitnessPoint =
        !![-154 / 107, 2820 / 11449, -250969 / 45796, -4991 / 11449;
          1, -381 / 107, 4247 / 428, -60 / 107;
          0, 1, -4, 0;
          0, 1, 0, -5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [humanReducedBlockEndemic_apply, hNh, hsh, hih, hir, hk1, hk2, hk3,
        Matrix.of_apply] <;>
      dsimp [thm7WitnessRates] <;>
      simp only [h1, h4, hβ1, hβ2] <;>
      norm_num
  have hhum_red_char :
      (humanReducedBlockEndemic thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).charpoly =
        (X + C 7) * (X ^ 3 + C 7 * X ^ 2 + C (4929 / 428) * X + C (3579 / 428)) := by
    rw [hhum_red_mat, charpoly_fin_four_literal]
    calc _ =
          X ^ 4 + (C (7 : ℝ) + C 7) * X ^ 3 + (C 7 * C 7 + C (4929 / 428)) * X ^ 2 +
            (C 7 * C (4929 / 428) + C (3579 / 428)) * X + C 7 * C (3579 / 428) := by
          simp only [← map_add, ← map_mul]; norm_num
      _ = _ := by ring
  have hhum_lit_mat :
      humanCoreEndemicLiteral thm7WitnessRates (1 / 2) 0 thm7WitnessPoint =
        !![-2, 0, -4487 / 428, 1;
          1, -3, 4487 / 428, 0;
          0, 1, -4, 0;
          0, 1, 0, -5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [humanCoreEndemicLiteral_apply, hNh, hsh, hih, hir, hk1, hk2, hk3,
        Matrix.of_apply] <;>
      dsimp [thm7WitnessRates] <;>
      simp only [h1, hβ1, hβ2] <;>
      norm_num
  have hhum_lit_char :
      (humanCoreEndemicLiteral thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).charpoly =
        X ^ 4 + C 14 * X ^ 3 + C (25901 / 428) * X ^ 2 + C (19281 / 214) * X +
          C (27213 / 428) := by
    rw [hhum_lit_mat, charpoly_fin_four_literal]
    norm_num
  have hrod_lit_char :
      (rodentBlockEndemicLiteral thm7WitnessRates (1 / 2) thm7WitnessPoint).charpoly =
        X ^ 3 + C 9 * X ^ 2 + C 20 * X + C 18 := by
    rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
    simp only [rodentBlockEndemicLiteral_apply, hNr, hsr, hir, hk4, hk5,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp [thm7WitnessRates]
    rw [h1, h4, h81]
    norm_num
  have htrue_full :
      (jacobianEndemic thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).charpoly =
        (X + C 1) *
          ((X + C 7) * (X ^ 3 + C 7 * X ^ 2 + C (4929 / 428) * X + C (3579 / 428))) *
          (X ^ 3 + C 9 * X ^ 2 + C 20 * X + C 16) := by
    rw [charpoly_jacobianEndemic, charpoly_humanBlockEndemic_of_u0_zero _ _ rfl,
      hhum_red_char, hrod_char]
    have hμh1 : thm7WitnessRates.μh ^ (1 / 2 : ℝ) = 1 := by
      dsimp [thm7WitnessRates]; exact h1
    rw [hμh1]
  have hlit_full :
      (jacobianEndemicLiteral thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).charpoly =
        (X + C 1) *
          (X ^ 4 + C 14 * X ^ 3 + C (25901 / 428) * X ^ 2 + C (19281 / 214) * X +
            C (27213 / 428)) *
          (X ^ 3 + C 9 * X ^ 2 + C 20 * X + C 18) := by
    rw [charpoly_jacobianEndemicLiteral _ _ rfl, hhum_lit_char, hrod_lit_char]
    have hμh1 : thm7WitnessRates.μh ^ (1 / 2 : ℝ) = 1 := by
      dsimp [thm7WitnessRates]; exact h1
    rw [hμh1]
  have hroots : ∀ r ∈ ({-k1 thm7WitnessRates (1 / 2), -k2 thm7WitnessRates (1 / 2) 0,
      -k3 thm7WitnessRates (1 / 2), -k4 thm7WitnessRates (1 / 2),
      -k5 thm7WitnessRates (1 / 2)} : Finset ℝ),
      (jacobianEndemic thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).charpoly.eval r ≠ 0 ∧
        (jacobianEndemicLiteral thm7WitnessRates (1 / 2) 0
          thm7WitnessPoint).charpoly.eval r ≠ 0 := by
    rw [hk1, hk2, hk3, hk4, hk5, htrue_full, hlit_full]
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]; norm_num)
  have hhum_stab :
      (humanReducedBlockEndemic thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).IsHurwitzStable := by
    rw [isHurwitzStable_mul_iff _ _ _ hhum_red_char]
    refine ⟨isHurwitzStable_linear_factor (by norm_num), fun z hz ↦ ?_⟩
    exact (Polynomial.forall_re_neg_of_aeval_cubic_iff 7 (4929 / 428) (3579 / 428)).mpr
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ z hz
  have hfull_stab :
      (jacobianEndemic thm7WitnessRates (1 / 2) 0 thm7WitnessPoint).IsHurwitzStable :=
    isHurwitzStable_jacobianEndemic_of_equilibrium hp (1 / 2) le_rfl le_rfl le_rfl hint heq
  exact ⟨hp, hint, heq, hR0, hR0r, hquadD, hrod_char, hhum_red_char, hhum_lit_char,
    hrod_lit_char, hroots, hfull_stab, fun B hB ↦
      endemic_locallyAsymptoticallyStable_of_equilibrium hp (by norm_num) (by norm_num)
        hB le_rfl le_rfl le_rfl hint heq⟩

end Papers.arxiv_2602_13208
