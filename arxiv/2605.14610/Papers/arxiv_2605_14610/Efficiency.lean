module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Zabolotnii, "Parametrically Adaptive
   Transition Polynomial: a Signed-Parity Continuous-alpha Extension of Kunchenko Stochastic
   Polynomials", arXiv:2605.14610 (v5), https://arxiv.org/abs/2605.14610v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14610.CorrelantMatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closed-Form Efficiency Coefficient $g_2(\alpha)$ and Classical PMM Benchmarks

Formalization of the classical integer-power PMM efficiency benchmarks (§2.3), the PATP $S = 2$
centered correlant matrix $\mathbf{F}_2(\alpha)$, score derivative under the expectation,
closed-form variance reduction coefficient $g_2(\alpha)$ (§4.2, Theorem 4.1), and boundary
specializations at $\alpha = 1$, $\alpha = 0$, and $\alpha = 1/2$ of `arXiv:2605.14610v5`.

## Main declarations

- `Papers.arxiv_2605_14610.classicalPMM2CorrelantMatrix`,
  `Papers.arxiv_2605_14610.classicalPMM2G2`,
  `Papers.arxiv_2605_14610.classicalPMM2G2_eq_varianceReductionCoeff`,
  `Papers.arxiv_2605_14610.classicalPMM2G2_eq_standardized`,
  `Papers.arxiv_2605_14610.classicalSymmetricPMM3G3`,
  `Papers.arxiv_2605_14610.classicalSymmetricPMM3G3_eq_varianceReductionCoeff`.
- `Papers.arxiv_2605_14610.patp2CorrelantMatrix`, `Papers.arxiv_2605_14610.patp2Body`,
  `Papers.arxiv_2605_14610.patp2CorrelantMatrix_posDef_of_body_pos`,
  `Papers.arxiv_2605_14610.hasDerivAt_expectation_patpBasisTwo`,
  `Papers.arxiv_2605_14610.g2ClosedForm`,
  `Papers.arxiv_2605_14610.g2ClosedForm_eq_varianceReductionCoeff`,
  `Papers.arxiv_2605_14610.g2ClosedForm_pos_and_le_one`,
  `Papers.arxiv_2605_14610.patp2_efficiency_theorem`,
  `Papers.arxiv_2605_14610.g2ClosedForm_eq_one_iff`,
  `Papers.arxiv_2605_14610.optimalWeights_patp2_snd_eq_zero_iff`,
  `Papers.arxiv_2605_14610.g2ClosedForm_eq_one_iff_optimalWeights_snd_eq_zero`,
  `Papers.arxiv_2605_14610.stein_identity_patpBasisTwo_iff`.
- `Papers.arxiv_2605_14610.g2ClosedForm_one`, `Papers.arxiv_2605_14610.g2ClosedForm_one_symm`,
  `Papers.arxiv_2605_14610.g2ClosedForm_zero`,
  `Papers.arxiv_2605_14610.g2ClosedForm_half_num_den_eq_zero`.

## Source correspondence

- `sec2_background.tex`:
  - `\label{eq:F2-matrix}`–`\label{eq:g2-standardized}`: `classicalPMM2CorrelantMatrix`,
    `classicalPMM2G2`, `classicalPMM2G2_eq_varianceReductionCoeff`,
    `classicalPMM2G2_eq_standardized`, `classicalSymmetricPMM3G3`,
    `classicalSymmetricPMM3G3_eq_varianceReductionCoeff`.
- `sec4_efficiency.tex`:
  - `\label{thm:g2-conditions}`, `\label{eq:F11-patp}`–`\label{eq:g2-alpha}`:
    `patp2CorrelantMatrix`, `patp2Body`, `patp2CorrelantMatrix_posDef_of_body_pos`,
    `hasDerivAt_expectation_patpBasisTwo`, `g2ClosedForm`,
    `g2ClosedForm_eq_varianceReductionCoeff`, `g2ClosedForm_pos_and_le_one`,
    `patp2_efficiency_theorem`, `g2ClosedForm_eq_one_iff`.
  - `\label{eq:g2-symmetric}`: `g2ClosedForm_one`, `g2ClosedForm_one_symm`, `g2ClosedForm_zero`.
  - `\label{eq:stein-condition}`: `optimalWeights_patp2_snd_eq_zero_iff`,
    `g2ClosedForm_eq_one_iff_optimalWeights_snd_eq_zero`, `stein_identity_patpBasisTwo_iff`.
  - `\label{eq:det-degenerate}` (§4.3): `g2ClosedForm_half_num_den_eq_zero`.

## Formalization notes

None in this module (see `DegeneracyAndSolver.lean` and `Papers/arxiv_2605_14610/README.md`
for the $\alpha \to 1/2$ second-order L'Hôpital limit).
-/

@[expose] public section

namespace Papers.arxiv_2605_14610

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

/-! ### Helper for $2 \times 2$ matrix construction and inversion -/

/-- Explicit $2 \times 2$ real matrix from its four entries. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

/-- Definitional entry of `mat2`. -/
theorem mat2_apply (a b c d : ℝ) (i j : Fin 2) :
    mat2 a b c d i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := rfl

@[simp]
theorem det_mat2 (a b c d : ℝ) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two, mat2_apply]

/-- Explicit $2 \times 2$ nonsingular inverse formula. -/
theorem inv_mat2 {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (mat2 a b c d)⁻¹ = (a * d - b * c)⁻¹ • mat2 d (-b) (-c) a := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
      mat2_apply, smul_eq_mul]
  · calc
      a * ((a * d - b * c)⁻¹ * d) + b * ((a * d - b * c)⁻¹ * -c)
          = (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet
  · ring
  · ring
  · calc
      c * ((a * d - b * c)⁻¹ * -b) + d * ((a * d - b * c)⁻¹ * a)
          = (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet

/-! ### Classical integer-power PMM-2 and symmetric PMM-3 efficiency -/

/-- Classical integer-power PMM-2 matrix of centered correlants
$\mathbf{F}_2 = \begin{pmatrix} c_2 & c_3 \\ c_3 & c_4 + 2c_2^2 \end{pmatrix}$. -/
def classicalPMM2CorrelantMatrix (c₂ c₃ c₄ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 c₂ c₃ c₃ (c₄ + 2 * c₂ ^ 2)

/-- Definitional unfolding of `classicalPMM2CorrelantMatrix`. -/
theorem classicalPMM2CorrelantMatrix_def (c₂ c₃ c₄ : ℝ) :
    classicalPMM2CorrelantMatrix c₂ c₃ c₄ = mat2 c₂ c₃ c₃ (c₄ + 2 * c₂ ^ 2) := rfl

/-- Classical PMM-2 score-derivative vector $\vec b = (1, 0)^\top$. -/
def classicalPMM2ScoreVec : Fin 2 → ℝ :=
  ![1, 0]

/-- Definitional unfolding of `classicalPMM2ScoreVec`. -/
theorem classicalPMM2ScoreVec_def : classicalPMM2ScoreVec = ![1, 0] := rfl

/-- Determinant $\Delta_2 = c_2(c_4 + 2c_2^2) - c_3^2$ of the classical PMM-2 correlant matrix. -/
def classicalPMM2Body (c₂ c₃ c₄ : ℝ) : ℝ :=
  c₂ * (c₄ + 2 * c₂ ^ 2) - c₃ ^ 2

/-- Definitional unfolding of `classicalPMM2Body`. -/
theorem classicalPMM2Body_def (c₂ c₃ c₄ : ℝ) :
    classicalPMM2Body c₂ c₃ c₄ = c₂ * (c₄ + 2 * c₂ ^ 2) - c₃ ^ 2 := rfl

@[simp]
theorem det_classicalPMM2CorrelantMatrix (c₂ c₃ c₄ : ℝ) :
    (classicalPMM2CorrelantMatrix c₂ c₃ c₄).det = classicalPMM2Body c₂ c₃ c₄ := by
  simp [classicalPMM2CorrelantMatrix, classicalPMM2Body, sq]

/-- Identification of `correlantMatrix` for the integer-power basis $\varphi_1(\xi) = \xi$,
$\varphi_2(\xi) = \xi^2$ on a centered random variable. -/
theorem correlantMatrix_integer2_eq {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    let c₂ := ∫ ω, X ω ^ 2 ∂μ
    let c₃ := ∫ ω, X ω ^ 3 ∂μ
    let c₄ := (∫ ω, X ω ^ 4 ∂μ) - 3 * c₂ ^ 2
    correlantMatrix (![fun x ↦ x, fun x ↦ x ^ 2]) X μ = classicalPMM2CorrelantMatrix c₂ c₃ c₄ := by
  intro c₂ c₃ c₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [correlantMatrix_apply, classicalPMM2CorrelantMatrix, mat2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, hmean,
      zero_mul, mul_zero, sub_zero]
  · have hpow : (fun ω ↦ X ω * X ω) = fun ω ↦ X ω ^ 2 := by ext ω; ring
    rw [hpow]
  · have hpow : (fun ω ↦ X ω * X ω ^ 2) = fun ω ↦ X ω ^ 3 := by ext ω; ring
    rw [hpow]
  · have hpow : (fun ω ↦ X ω ^ 2 * X ω) = fun ω ↦ X ω ^ 3 := by ext ω; ring
    rw [hpow]
  · have hpow : (fun ω ↦ X ω ^ 2 * X ω ^ 2) = fun ω ↦ X ω ^ 4 := by ext ω; ring
    rw [hpow]
    dsimp only [c₄, c₂]
    ring

/-- Closed-form variance reduction coefficient $g_2 = 1 - \frac{c_3^2}{c_2(c_4 + 2c_2^2)}$ of
classical integer-power PMM-2. -/
noncomputable def classicalPMM2G2 (c₂ c₃ c₄ : ℝ) : ℝ :=
  1 - c₃ ^ 2 / (c₂ * (c₄ + 2 * c₂ ^ 2))

/-- Definitional unfolding of `classicalPMM2G2`. -/
theorem classicalPMM2G2_def (c₂ c₃ c₄ : ℝ) :
    classicalPMM2G2 c₂ c₃ c₄ = 1 - c₃ ^ 2 / (c₂ * (c₄ + 2 * c₂ ^ 2)) := rfl

/-- Derivation of the classical PMM-2 variance reduction coefficient
$g_2 = 1 - c_3^2 / (c_2(c_4 + 2c_2^2))$ from the normal-equation quadratic form. -/
theorem classicalPMM2G2_eq_varianceReductionCoeff {c₂ c₃ c₄ : ℝ}
    (hc₂ : c₂ ≠ 0) (hk : c₄ + 2 * c₂ ^ 2 ≠ 0) (hΔ : classicalPMM2Body c₂ c₃ c₄ ≠ 0) :
    varianceReductionCoeff c₂ (classicalPMM2CorrelantMatrix c₂ c₃ c₄) classicalPMM2ScoreVec =
      classicalPMM2G2 c₂ c₃ c₄ := by
  have hdet : c₂ * (c₄ + 2 * c₂ ^ 2) - c₃ * c₃ ≠ 0 := by
    rw [← sq]
    exact hΔ
  have hinv := inv_mat2 hdet
  rw [varianceReductionCoeff_def, classicalPMM2G2_def, classicalPMM2CorrelantMatrix_def,
    classicalPMM2ScoreVec_def, hinv]
  have hquad :
      (![(1 : ℝ), 0] ⬝ᵥ (((c₂ * (c₄ + 2 * c₂ ^ 2) - c₃ * c₃)⁻¹ •
        mat2 (c₄ + 2 * c₂ ^ 2) (-c₃) (-c₃) c₂) *ᵥ ![1, 0])) =
      (c₄ + 2 * c₂ ^ 2) / (c₂ * (c₄ + 2 * c₂ ^ 2) - c₃ ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, mat2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  rw [hquad, ← mul_div_assoc, inv_div, sub_div, div_self (mul_ne_zero hc₂ hk)]

/-- Canonical standardized-cumulant form $g_2 = 1 - \frac{\gamma_3^2}{2 + \gamma_4}$. -/
theorem classicalPMM2G2_eq_standardized {c₂ c₃ c₄ : ℝ} (hc₂ : 0 < c₂) (hk : 2 + c₄ / c₂ ^ 2 ≠ 0) :
    let γ₃ := c₃ / c₂ ^ ((3 : ℝ) / 2)
    let γ₄ := c₄ / c₂ ^ 2
    classicalPMM2G2 c₂ c₃ c₄ = 1 - γ₃ ^ 2 / (2 + γ₄) := by
  intro γ₃ γ₄
  have hsq : (c₂ ^ ((3 : ℝ) / 2)) ^ 2 = c₂ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc₂.le]
    norm_num
  have hdenom : c₄ + 2 * c₂ ^ 2 ≠ 0 := by
    intro h0
    apply hk
    have : c₄ = -(2 * c₂ ^ 2) := by linarith
    rw [this]
    field_simp [hc₂.ne']
    ring
  rw [classicalPMM2G2_def]
  dsimp only [γ₃, γ₄]
  rw [div_pow, hsq]
  have hprod : c₂ * (c₄ + 2 * c₂ ^ 2) ≠ 0 := mul_ne_zero hc₂.ne' hdenom
  field_simp [hc₂.ne', hdenom, hprod, hk]
  ring

/-- Classical symmetric PMM-3 correlant matrix ($\gamma_3 = \gamma_5 = 0$) in terms of
variance $c_2$ and standardized cumulants $\gamma_4, \gamma_6$. -/
def classicalSymmetricPMM3CorrelantMatrix (c₂ γ₄ γ₆ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then c₂ else if j = 1 then 0 else (γ₄ + 3) * c₂ ^ 2
    else if i = 1 then
      if j = 1 then (γ₄ + 2) * c₂ ^ 2 else 0
    else
      if j = 0 then (γ₄ + 3) * c₂ ^ 2
      else if j = 1 then 0
      else (γ₆ + 15 * γ₄ + 15) * c₂ ^ 3

/-- Definitional entry of `classicalSymmetricPMM3CorrelantMatrix`. -/
theorem classicalSymmetricPMM3CorrelantMatrix_apply (c₂ γ₄ γ₆ : ℝ) (i j : Fin 3) :
    classicalSymmetricPMM3CorrelantMatrix c₂ γ₄ γ₆ i j =
      if i = 0 then
        if j = 0 then c₂ else if j = 1 then 0 else (γ₄ + 3) * c₂ ^ 2
      else if i = 1 then
        if j = 1 then (γ₄ + 2) * c₂ ^ 2 else 0
      else
        if j = 0 then (γ₄ + 3) * c₂ ^ 2
        else if j = 1 then 0
        else (γ₆ + 15 * γ₄ + 15) * c₂ ^ 3 := rfl

/-- Closed-form variance reduction coefficient
$g_3 = 1 - \frac{\gamma_4^2}{6 + 9\gamma_4 + \gamma_6}$ for symmetric PMM-3. -/
noncomputable def classicalSymmetricPMM3G3 (γ₄ γ₆ : ℝ) : ℝ :=
  1 - γ₄ ^ 2 / (6 + 9 * γ₄ + γ₆)

/-- Definitional unfolding of `classicalSymmetricPMM3G3`. -/
theorem classicalSymmetricPMM3G3_def (γ₄ γ₆ : ℝ) :
    classicalSymmetricPMM3G3 γ₄ γ₆ = 1 - γ₄ ^ 2 / (6 + 9 * γ₄ + γ₆) := rfl

/-- Verification of $g_3 = 1 - \frac{\gamma_4^2}{6 + 9\gamma_4 + \gamma_6}$ from the $3 \times 3$
normal equations $\mathbf{F}_3 \vec h^* = \vec b$ with $\vec b = (1, 0, 3 c_2)^\top$. -/
theorem classicalSymmetricPMM3G3_eq_varianceReductionCoeff {c₂ γ₄ γ₆ : ℝ}
    (hc₂ : c₂ ≠ 0) (hγ₄ : γ₄ + 2 ≠ 0)
    (hden : 6 + 9 * γ₄ + γ₆ ≠ 0) (hΔ : 6 + 9 * γ₄ + γ₆ - γ₄ ^ 2 ≠ 0) :
    varianceReductionCoeff c₂ (classicalSymmetricPMM3CorrelantMatrix c₂ γ₄ γ₆) ![1, 0, 3 * c₂] =
      classicalSymmetricPMM3G3 γ₄ γ₆ := by
  let F := classicalSymmetricPMM3CorrelantMatrix c₂ γ₄ γ₆
  let b : Fin 3 → ℝ := ![1, 0, 3 * c₂]
  let h : Fin 3 → ℝ :=
    ![(6 + 12 * γ₄ + γ₆) / (c₂ * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2)),
      0,
      -γ₄ / (c₂ ^ 2 * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2))]
  have hFh : F *ᵥ h = b := by
    ext i
    fin_cases i
    · simp only [F, b, h, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
      dsimp only [classicalSymmetricPMM3CorrelantMatrix_apply]
      norm_num
      calc
        c₂ * ((6 + 12 * γ₄ + γ₆) / (c₂ * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2))) +
            (γ₄ + 3) * c₂ ^ 2 * (-γ₄ / (c₂ ^ 2 * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2)))
            = (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2) / (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
              field_simp [hc₂]
              ring
        _ = 1 := div_self hΔ
    · simp only [F, b, h, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
      dsimp only [classicalSymmetricPMM3CorrelantMatrix_apply]
      norm_num
    · simp only [F, b, h, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
      dsimp only [classicalSymmetricPMM3CorrelantMatrix_apply]
      norm_num
      calc
        (γ₄ + 3) * c₂ ^ 2 * ((6 + 12 * γ₄ + γ₆) / (c₂ * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2))) +
            (γ₆ + 15 * γ₄ + 15) * c₂ ^ 3 * (-γ₄ / (c₂ ^ 2 * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2)))
            = 3 * c₂ * ((6 + 9 * γ₄ + γ₆ - γ₄ ^ 2) / (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
              field_simp [hc₂]
              ring
        _ = 3 * c₂ := by rw [div_self hΔ, mul_one]
  have hFdet : IsUnit F.det := by
    rw [isUnit_iff_ne_zero]
    have hdet_eq : F.det = c₂ ^ 6 * (γ₄ + 2) * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2) := by
      dsimp only [F]
      simp only [Matrix.det_fin_three, classicalSymmetricPMM3CorrelantMatrix_apply,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
      ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hc₂) hγ₄) hΔ
  have hinv_b : F⁻¹ *ᵥ b = h := by
    rw [← hFh, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hFdet, Matrix.one_mulVec]
  rw [varianceReductionCoeff_def, classicalSymmetricPMM3G3_def]
  change (c₂ * (b ⬝ᵥ (F⁻¹ *ᵥ b)))⁻¹ = 1 - γ₄ ^ 2 / (6 + 9 * γ₄ + γ₆)
  rw [hinv_b]
  have hquad : b ⬝ᵥ h = (6 + 9 * γ₄ + γ₆) / (c₂ * (6 + 9 * γ₄ + γ₆ - γ₄ ^ 2)) := by
    simp only [b, h, dotProduct, Fin.sum_univ_three, Fin.isValue]
    norm_num
    field_simp [hc₂, hΔ]
    ring
  rw [hquad]
  field_simp [hc₂, hden, hΔ]

/-! ### PATP $S = 2$ correlant matrix, score derivative, and closed-form $g_2(\alpha)$ -/

section PATP2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Degree-$2$ PATP matrix of centered correlants
$\mathbf{F}_2(\alpha) =
\begin{pmatrix} c_2 & \nu_{p+1} \\ \nu_{p+1} & \nu_{2p} - \sigma_p^2 \end{pmatrix}$
with $p = p_2(\alpha)$. -/
noncomputable def patp2CorrelantMatrix (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let p := patpExponent 2 α
  mat2 (fracAbsMoment X 2 μ) (fracAbsMoment X (p + 1) μ)
    (fracAbsMoment X (p + 1) μ) (fracAbsMoment X (2 * p) μ - (fracSignedMoment X p μ) ^ 2)

/-- Definitional unfolding of `patp2CorrelantMatrix`. -/
theorem patp2CorrelantMatrix_def (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    patp2CorrelantMatrix X μ α =
      let p := patpExponent 2 α
      mat2 (fracAbsMoment X 2 μ) (fracAbsMoment X (p + 1) μ)
        (fracAbsMoment X (p + 1) μ) (fracAbsMoment X (2 * p) μ - (fracSignedMoment X p μ) ^ 2) :=
  rfl

/-- Determinant $\Delta_2(\alpha) = c_2(\nu_{2p} - \sigma_p^2) - \nu_{p+1}^2$ of
$\mathbf{F}_2(\alpha)$. -/
noncomputable def patp2Body (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) : ℝ :=
  let p := patpExponent 2 α
  fracAbsMoment X 2 μ * (fracAbsMoment X (2 * p) μ - (fracSignedMoment X p μ) ^ 2) -
    (fracAbsMoment X (p + 1) μ) ^ 2

/-- Definitional unfolding of `patp2Body`. -/
theorem patp2Body_def (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    patp2Body X μ α =
      let p := patpExponent 2 α
      fracAbsMoment X 2 μ * (fracAbsMoment X (2 * p) μ - (fracSignedMoment X p μ) ^ 2) -
        (fracAbsMoment X (p + 1) μ) ^ 2 := rfl

@[simp]
theorem det_patp2CorrelantMatrix (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    (patp2CorrelantMatrix X μ α).det = patp2Body X μ α := by
  simp [patp2CorrelantMatrix, patp2Body, sq]

/-- Positivity of $c_2 = \nu_2$ and positive definiteness of $\mathbf{F}_2(\alpha)$ from strict
positivity of $\Delta_2(\alpha) = c_2(\nu_{2p} - \sigma_p^2) - \nu_{p+1}^2 > 0$. -/
theorem patp2CorrelantMatrix_posDef_of_body_pos (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α) :
    0 < fracAbsMoment X 2 μ ∧ (patp2CorrelantMatrix X μ α).PosDef := by
  set p := patpExponent 2 α
  set c₂ := fracAbsMoment X 2 μ
  set νp := fracAbsMoment X (p + 1) μ
  set ν2p := fracAbsMoment X (2 * p) μ
  set σp := fracSignedMoment X p μ
  have hc₂_nonneg : 0 ≤ c₂ := fracAbsMoment_nonneg X 2 μ
  have hc₂_ne : c₂ ≠ 0 := by
    intro hc0
    have hΔ' : 0 < c₂ * (ν2p - σp ^ 2) - νp ^ 2 := hΔ
    rw [hc0, zero_mul, zero_sub] at hΔ'
    linarith [sq_nonneg νp]
  have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂_nonneg hc₂_ne.symm
  refine ⟨hc₂_pos, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, patp2CorrelantMatrix_def, mat2_apply]
  · intro h hh
    simp only [star_trivial]
    have hquad : h ⬝ᵥ (patp2CorrelantMatrix X μ α *ᵥ h) =
        c₂ * (h 0 + νp / c₂ * h 1) ^ 2 + (patp2Body X μ α / c₂) * h 1 ^ 2 := by
      have hmat : h ⬝ᵥ (patp2CorrelantMatrix X μ α *ᵥ h) =
          c₂ * h 0 ^ 2 + 2 * νp * h 0 * h 1 + (ν2p - σp ^ 2) * h 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, patp2CorrelantMatrix_def, mat2_apply,
          Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]
        change h 0 * (c₂ * h 0 + νp * h 1) + h 1 * (νp * h 0 + (ν2p - σp ^ 2) * h 1) = _
        ring
      have hbody : patp2Body X μ α = c₂ * (ν2p - σp ^ 2) - νp ^ 2 := rfl
      rw [hmat, hbody]
      field_simp [hc₂_ne]
      ring
    rw [hquad]
    have h1 : 0 ≤ c₂ * (h 0 + νp / c₂ * h 1) ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg _)
    have h2 : 0 ≤ patp2Body X μ α / c₂ * h 1 ^ 2 :=
      mul_nonneg (div_pos hΔ hc₂_pos).le (sq_nonneg _)
    by_cases hh1 : h 1 = 0
    · have hh0 : h 0 ≠ 0 := by
        intro hh0
        apply hh
        ext i
        fin_cases i
        · exact hh0
        · exact hh1
      have hpos1 : 0 < c₂ * (h 0 + νp / c₂ * h 1) ^ 2 := by
        rw [hh1, mul_zero, add_zero]
        exact mul_pos hc₂_pos (sq_pos_of_ne_zero hh0)
      linarith
    · have hpos2 : 0 < patp2Body X μ α / c₂ * h 1 ^ 2 :=
        mul_pos (div_pos hΔ hc₂_pos) (sq_pos_of_ne_zero hh1)
      linarith

/-- Identification of the $S = 2$ PATP centered correlant matrix with `patp2CorrelantMatrix`
for a centered residual variable ($\mathbb{E}[\xi] = 0$). -/
theorem correlantMatrix_patp2_eq_patp2CorrelantMatrix (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    correlantMatrix (fun i : Fin 2 ↦ patpBasis (i.1 + 1) α) X μ =
      patp2CorrelantMatrix X μ α := by
  set p := patpExponent 2 α
  have hp_pos : 0 < p := patpExponent_two_pos α
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp1_ne : p ≠ -1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [correlantMatrix_apply, patp2CorrelantMatrix, mat2_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_add,
      Nat.reduceAdd, patpBasis_one_index, one_ne_zero, ↓reduceIte, hmean,
      zero_mul, mul_zero, sub_zero]
  · have hsq : (fun ω ↦ X ω * X ω) = fun ω ↦ |X ω| ^ (2 : ℝ) := by
      ext ω; rw [← sq, Real.rpow_two, sq_abs]
    rw [hsq, fracAbsMoment_def]
  · have hmul : (fun ω ↦ X ω * patpBasis 2 α (X ω)) =
        fun ω ↦ |X ω| ^ (patpExponent 2 α + 1) := by
      ext ω
      rw [patpBasis_of_two_le (le_refl 2)]
      exact mul_fracPowerOdd hp1_ne (X ω)
    rw [hmul, fracAbsMoment_def]
  · have hmul : (fun ω ↦ patpBasis 2 α (X ω) * X ω) =
        fun ω ↦ |X ω| ^ (patpExponent 2 α + 1) := by
      ext ω
      rw [patpBasis_of_two_le (le_refl 2), mul_comm]
      exact mul_fracPowerOdd hp1_ne (X ω)
    rw [hmul, fracAbsMoment_def]
  · have hsq : (fun ω ↦ patpBasis 2 α (X ω) * patpBasis 2 α (X ω)) =
        fun ω ↦ |X ω| ^ (2 * patpExponent 2 α) := by
      ext ω
      rw [patpBasis_of_two_le (le_refl 2), ← sq]
      exact sq_fracPowerOdd hp_ne (X ω)
    have hbas : (fun ω ↦ patpBasis 2 α (X ω)) =
        fun ω ↦ fracPowerOdd (patpExponent 2 α) (X ω) := by
      ext ω; exact patpBasis_of_two_le (le_refl 2) α (X ω)
    rw [hsq, hbas, fracAbsMoment_def, fracSignedMoment_def, sq]
    simp_rw [fracPowerOdd_def]

/-- For $p > 1$, `fracPowerOdd p` is differentiable everywhere on $\mathbb{R}$, including at $0$,
with derivative $p |x|^{p - 1}$. -/
theorem hasDerivAt_fracPowerOdd_of_one_lt {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fracPowerOdd p) (p * |x| ^ (p - 1)) x := by
  by_cases hx : x = 0
  · subst hx
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    simp only [abs_zero, Real.zero_rpow hp1.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : slope (fracPowerOdd p) 0 = fun t : ℝ ↦ |t| ^ (p - 1) := by
      ext t
      by_cases ht : t = 0
      · simp [ht, Real.zero_rpow hp1.ne']
      · simp only [slope_def_field, sub_zero, fracPowerOdd_def, Real.sign_zero, zero_mul]
        have habs_pos : 0 < |t| := abs_pos.mpr ht
        have hsign : Real.sign t * |t| = t := by
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
          · exact (ht rfl).elim
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
        calc
          Real.sign t * |t| ^ p / t
              = Real.sign t * (|t| ^ (p - 1) * |t| ^ (1 : ℝ)) / t := by
                rw [← Real.rpow_add habs_pos, sub_add_cancel]
          _ = |t| ^ (p - 1) * (Real.sign t * |t|) / t := by
                rw [Real.rpow_one]; ring
          _ = |t| ^ (p - 1) := by
                rw [hsign, mul_div_cancel_right₀ _ ht]
    rw [hslope]
    have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using
        ((continuous_abs.tendsto (0 : ℝ)).rpow_const (Or.inr hp1.le))
    exact ht0.mono_left nhdsWithin_le_nhds
  · exact hasDerivAt_fracPowerOdd p hx

private lemma fracPowerOdd_of_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    fracPowerOdd p x = x ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow hp.ne']
  · rw [fracPowerOdd_def, Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma fracPowerOdd_of_nonpos {p x : ℝ} (hp : 0 < p) (hx : x ≤ 0) :
    fracPowerOdd p x = -((-x) ^ p) := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · simp [Real.zero_rpow hp.ne']
  · rw [fracPowerOdd_def, Real.sign_of_neg hneg, abs_of_neg hneg]
    ring

private lemma monotone_fracPowerOdd {p : ℝ} (hp : 0 < p) : Monotone (fracPowerOdd p) := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · rw [fracPowerOdd_of_nonpos hp ha, fracPowerOdd_of_nonpos hp hb, neg_le_neg_iff]
    exact Real.rpow_le_rpow (neg_nonneg.mpr hb) (neg_le_neg hab) hp.le
  · rw [fracPowerOdd_of_nonpos hp ha, fracPowerOdd_of_nonneg hp hb.le]
    exact le_trans (neg_nonpos.mpr (Real.rpow_nonneg (neg_nonneg.mpr ha) p))
      (Real.rpow_nonneg hb.le p)
  · linarith
  · rw [fracPowerOdd_of_nonneg hp ha.le, fracPowerOdd_of_nonneg hp hb.le]
    exact Real.rpow_le_rpow ha.le hab hp.le

private lemma abs_fracPowerOdd {p : ℝ} (hp : p ≠ 0) (x : ℝ) : |fracPowerOdd p x| = |x| ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [fracPowerOdd_def, Real.sign_of_neg hx, neg_one_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
  · simp [Real.zero_rpow hp]
  · rw [fracPowerOdd_def, Real.sign_of_pos hx, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]

private lemma continuous_fracPowerOdd {p : ℝ} (hp : 0 < p) : Continuous (fracPowerOdd p) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, fracPowerOdd_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun y : ℝ ↦ ‖fracPowerOdd p y‖) = fun y ↦ |y| ^ p := by
      ext y
      rw [Real.norm_eq_abs, abs_fracPowerOdd hp.ne' y]
    rw [hnorm]
    simpa [Real.zero_rpow hp.ne'] using
      ((continuous_abs.tendsto (0 : ℝ)).rpow_const (Or.inr hp.le))
  · exact (hasDerivAt_fracPowerOdd p hx).continuousAt

private lemma tendsto_sub_nhdsWithin_ne (a : ℝ) :
    Tendsto (fun h : ℝ ↦ a - h) (𝓝[≠] 0) (𝓝[≠] a) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun h : ℝ ↦ a - h) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    intro heq
    apply hh
    have h' : a - h = a := heq
    linarith

private lemma tendsto_fracPowerOdd_diffQuot {p y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun h : ℝ ↦ (fracPowerOdd p y - fracPowerOdd p (y - h)) / h)
      (𝓝[≠] 0) (𝓝 (p * |y| ^ (p - 1))) := by
  have hsl : Tendsto (slope (fracPowerOdd p) y) (𝓝[≠] y) (𝓝 (p * |y| ^ (p - 1))) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_fracPowerOdd p hy)
  refine (hsl.comp (tendsto_sub_nhdsWithin_ne y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  simp only [Function.comp_apply, slope_def_field]
  rw [show y - h - y = -h by ring]
  field_simp [hh]
  ring

private lemma tendsto_integral_abs_sub_fracPowerOdd_diffQuot {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    Tendsto (fun h : ℝ ↦ ∫ y in Icc (-ε) ε,
        |(fracPowerOdd p y - fracPowerOdd p (y - h)) / h - p * |y| ^ (p - 1)| ∂volume)
      (𝓝[≠] 0) (𝓝 0) := by
  let Q : ℝ → ℝ → ℝ := fun h y ↦ (fracPowerOdd p y - fracPowerOdd p (y - h)) / h
  let g : ℝ → ℝ := fun y ↦ p * |y| ^ (p - 1)
  let μ_ε : Measure ℝ := volume.restrict (Icc (-ε) ε)
  have hmono := monotone_fracPowerOdd hp
  have hcont := continuous_fracPowerOdd hp
  have hQ_nonneg : ∀ h y : ℝ, 0 ≤ Q h y := by
    intro h y
    rcases lt_trichotomy h 0 with hh | rfl | hh
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmono (by linarith))) hh.le
    · simp [Q]
    · exact div_nonneg (sub_nonneg.mpr (hmono (by linarith))) hh.le
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y :=
    fun y ↦ mul_nonneg hp.le (Real.rpow_nonneg (abs_nonneg y) _)
  have hQ_cont : ∀ h : ℝ, Continuous (Q h) := fun h ↦
    (hcont.sub (hcont.comp (continuous_id.sub continuous_const))).div_const h
  have hQ_int : ∀ h : ℝ, Integrable (Q h) μ_ε := fun h ↦
    (hQ_cont h).integrableOn_Icc.integrable
  have hg_meas : Measurable g :=
    (measurable_id.norm.pow_const (p - 1)).const_mul p
  have hvol_rpow : IntegrableOn (fun y : ℝ ↦ |y| ^ (p - 1)) (Icc (-ε) ε) volume := by
    refine (integrableOn_rpow_abs_sub_one_of_bounded_density
      (μ := volume) hε zero_le_one hp ?_).1
    simp [ENNReal.ofReal_one]
  have hg_int : Integrable g μ_ε := hvol_rpow.const_mul p
  have hg_val : ∫ y, g y ∂μ_ε = 2 * ε ^ p := by
    have hIoc_int : IntegrableOn (fun y : ℝ ↦ |y| ^ (p - 1)) (Ioc (-ε) ε) volume :=
      hvol_rpow.congr_set_ae Ioc_ae_eq_Icc
    have hunion : Ioc (-ε) ε = Ioc (-ε) 0 ∪ Ioc 0 ε :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) hε.le).symm
    have hdisj : Disjoint (Ioc (-ε) 0) (Ioc 0 ε) := Set.Ioc_disjoint_Ioc_of_le (le_refl 0)
    have habs_val : ∫ y in Icc (-ε) ε, |y| ^ (p - 1) ∂volume = 2 / p * ε ^ p := by
      rw [integral_Icc_eq_integral_Ioc, hunion, setIntegral_union hdisj measurableSet_Ioc
        (hIoc_int.mono_set (Ioc_subset_Ioc_right hε.le))
        (hIoc_int.mono_set (Ioc_subset_Ioc_left (by linarith)))]
      have hp1 : p - 1 + 1 = p := sub_add_cancel p 1
      have hright : ∫ x in Ioc 0 ε, |x| ^ (p - 1) ∂volume = ε ^ p / p := by
        have hc : ∫ x in Ioc 0 ε, |x| ^ (p - 1) ∂volume = ∫ x in Ioc 0 ε, x ^ (p - 1) ∂volume :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_pos hx.1]
        rw [hc, ← intervalIntegral.integral_of_le hε.le,
          integral_rpow (Or.inl (by linarith : -1 < p - 1)), hp1, Real.zero_rpow hp.ne', sub_zero]
      have hleft : ∫ x in Ioc (-ε) 0, |x| ^ (p - 1) ∂volume = ε ^ p / p := by
        have hc : ∫ x in Ioc (-ε) 0, |x| ^ (p - 1) ∂volume =
            ∫ x in Ioc (-ε) 0, (-x) ^ (p - 1) ∂volume :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_nonpos hx.2]
        rw [hc, ← intervalIntegral.integral_of_le (by linarith : -ε ≤ 0),
          intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x ^ (p - 1)), neg_zero, neg_neg,
          integral_rpow (Or.inl (by linarith : -1 < p - 1)), hp1, Real.zero_rpow hp.ne', sub_zero]
      rw [hleft, hright]
      ring
    dsimp only [μ_ε, g]
    rw [integral_const_mul, habs_val]
    field_simp [hp.ne']
  have hQ_tendsto_int : Tendsto (fun h : ℝ ↦ ∫ y, Q h y ∂μ_ε) (𝓝[≠] 0) (𝓝 (∫ y, g y ∂μ_ε)) := by
    let H : ℝ → ℝ := fun t ↦ ∫ u in (-ε)..t, fracPowerOdd p u
    have hH_right : HasDerivAt H (fracPowerOdd p ε) ε :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-ε) ε)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 ε)) hcont.continuousAt
    have hH_left : HasDerivAt H (fracPowerOdd p (-ε)) (-ε) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-ε) (-ε))
        (hcont.stronglyMeasurableAtFilter volume (𝓝 (-ε))) hcont.continuousAt
    have hR_lim : Tendsto (fun h : ℝ ↦ (H ε - H (ε - h)) / h)
        (𝓝[≠] 0) (𝓝 (fracPowerOdd p ε)) := by
      have hsl := hasDerivAt_iff_tendsto_slope.mp hH_right
      refine (hsl.comp (tendsto_sub_nhdsWithin_ne ε)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [Function.comp_apply, slope_def_field]
      rw [show ε - h - ε = -h by ring]
      field_simp [hh]
      ring
    have hL_lim : Tendsto (fun h : ℝ ↦ (H (-ε - h) - H (-ε)) / h)
        (𝓝[≠] 0) (𝓝 (-fracPowerOdd p (-ε))) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hH_left).neg
      refine (hsl.comp (tendsto_sub_nhdsWithin_ne (-ε))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [Function.comp_apply, slope_def_field]
      rw [show -ε - h - -ε = -h by ring]
      field_simp [hh]
    have hsum_lim : Tendsto (fun h : ℝ ↦ (H ε - H (ε - h)) / h + (H (-ε - h) - H (-ε)) / h)
        (𝓝[≠] 0) (𝓝 (∫ y, g y ∂μ_ε)) := by
      have heq_val : fracPowerOdd p ε + -fracPowerOdd p (-ε) = ∫ y, g y ∂μ_ε := by
        rw [hg_val, fracPowerOdd_neg, neg_neg, fracPowerOdd_of_nonneg hp hε.le]
        ring
      rw [← heq_val]
      exact hR_lim.add hL_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    dsimp only [μ_ε]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
    have hi1 : IntervalIntegrable (fracPowerOdd p) volume (-ε) ε := hcont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y ↦ fracPowerOdd p (y - h)) volume (-ε) ε :=
      (hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have hQ_eq_ii : ∫ y in (-ε)..ε, Q h y =
        ((∫ y in (-ε)..ε, fracPowerOdd p y) - ∫ y in (-ε)..ε, fracPowerOdd p (y - h)) / h := by
      simp_rw [Q, div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hi1 hi2]
    rw [hQ_eq_ii, intervalIntegral.integral_comp_sub_right (fracPowerOdd p) h]
    have hadj : H (-ε - h) + ∫ y in (-ε - h)..(ε - h), fracPowerOdd p y = H (ε - h) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hH_neg : H (-ε) = 0 := intervalIntegral.integral_same
    have hdiff : H ε - ∫ y in (-ε - h)..(ε - h), fracPowerOdd p y =
        (H ε - H (ε - h)) + (H (-ε - h) - H (-ε)) := by
      dsimp only [H] at hadj hH_neg ⊢
      linarith
    rw [hdiff, add_div]
  have hae_ne : ∀ᵐ y ∂μ_ε, y ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp [measure_singleton]
  have hmin_lim :
      Tendsto (fun h : ℝ ↦ ∫ y, min (Q h y) (g y) ∂μ_ε) (𝓝[≠] 0) (𝓝 (∫ y, g y ∂μ_ε)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg_int ?_
    · filter_upwards with h
      exact ((hQ_cont h).measurable.min hg_meas).aestronglyMeasurable
    · filter_upwards with h
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hQ_nonneg h y) (hg_nonneg y))]
      exact min_le_right _ _
    · filter_upwards [hae_ne] with y hy
      have h1 := (tendsto_fracPowerOdd_diffQuot (p := p) hy).min (tendsto_const_nhds (x := g y))
      simpa only [g, min_self] using h1
  have hmin_int : ∀ h : ℝ, Integrable (fun y ↦ min (Q h y) (g y)) μ_ε := fun h ↦
    hg_int.mono' ((hQ_cont h).measurable.min hg_meas).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hQ_nonneg h y) (hg_nonneg y))]
        exact min_le_right _ _)
  have hfin_lim :
      Tendsto (fun h : ℝ ↦ (∫ y, Q h y ∂μ_ε) + (∫ y, g y ∂μ_ε) - 2 * ∫ y, min (Q h y) (g y) ∂μ_ε)
        (𝓝[≠] 0) (𝓝 0) := by
    have heq : 𝓝 (0 : ℝ) = 𝓝 ((∫ y, g y ∂μ_ε) + (∫ y, g y ∂μ_ε) - 2 * ∫ y, g y ∂μ_ε) := by
      congr 1
      ring
    rw [heq]
    exact (hQ_tendsto_int.add tendsto_const_nhds).sub (tendsto_const_nhds.mul hmin_lim)
  refine hfin_lim.congr fun h ↦ ?_
  have h_abs_eq : (fun y ↦ |Q h y - g y|) = fun y ↦ Q h y + g y - 2 * min (Q h y) (g y) := by
    ext y
    rcases le_total (Q h y) (g y) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
  have h1 : Integrable (fun y ↦ Q h y + g y) μ_ε := (hQ_int h).add hg_int
  have h2 : Integrable (fun y ↦ 2 * min (Q h y) (g y)) μ_ε := (hmin_int h).const_mul 2
  change (∫ y, Q h y ∂μ_ε) + (∫ y, g y ∂μ_ε) - 2 * ∫ y, min (Q h y) (g y) ∂μ_ε =
    ∫ y, |Q h y - g y| ∂μ_ε
  rw [h_abs_eq, integral_sub h1 h2, integral_add (hQ_int h) hg_int,
    integral_const_mul (2 : ℝ) (fun y ↦ min (Q h y) (g y))]

private lemma hasDerivAt_expectation_patpBasisTwo_zero_of_measurable
    (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hY : Measurable Y) (α : ℝ) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hdom : (μ.map Y).restrict (Icc (-ε) ε) ≤ ENNReal.ofReal M • volume.restrict (Icc (-ε) ε))
    (hint₀ : Integrable (fun ω ↦ patpBasis 2 α (Y ω)) μ)
    (hνm : Integrable (fun ω ↦ |Y ω| ^ (patpExponent 2 α - 1)) μ) :
    HasDerivAt (fun h ↦ ∫ ω, patpBasis 2 α (Y ω - h) ∂μ)
      (-(patpExponent 2 α * fracAbsMoment Y (patpExponent 2 α - 1) μ)) 0 := by
  set p := patpExponent 2 α
  have hp : 0 < p := patpExponent_two_pos α
  have hbas_eq : (fun h ↦ ∫ ω, patpBasis 2 α (Y ω - h) ∂μ) =
      fun h ↦ ∫ ω, fracPowerOdd p (Y ω - h) ∂μ := rfl
  rw [hbas_eq]
  have hint₀' : Integrable (fun ω ↦ fracPowerOdd p (Y ω)) μ := by
    simpa only [patpBasis_of_two_le (le_refl 2)] using hint₀
  have hY_p_int : Integrable (fun ω ↦ |Y ω| ^ p) μ := by
    have heq : (fun ω ↦ ‖fracPowerOdd p (Y ω)‖) = fun ω ↦ |Y ω| ^ p := by
      ext ω
      rw [Real.norm_eq_abs, abs_fracPowerOdd hp.ne']
    simpa only [heq] using hint₀'.norm
  have h_int_ball : ∀ {h : ℝ}, |h| < ε / 2 → Integrable (fun ω ↦ fracPowerOdd p (Y ω - h)) μ := by
    intro h hh
    let bound : Ω → ℝ := fun ω ↦ ((3 / 2) * ε) ^ p + (3 / 2) ^ p * |Y ω| ^ p
    have hbound_int : Integrable bound μ :=
      (integrable_const (((3 / 2) * ε) ^ p)).add (hY_p_int.const_mul ((3 / 2) ^ p))
    refine hbound_int.mono'
      (((measurable_fracPowerOdd p).comp (hY.sub_const h)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_fracPowerOdd hp.ne']
    by_cases hnear : |Y ω| ≤ ε
    · have hle : |Y ω - h| ≤ (3 / 2) * ε := by
        have htri : |Y ω - h| ≤ |Y ω| + |h| := abs_sub (Y ω) h
        linarith
      have hrpow := Real.rpow_le_rpow (abs_nonneg _) hle hp.le
      have hpos2 : 0 ≤ (3 / 2 : ℝ) ^ p * |Y ω| ^ p :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
      linarith
    · have hfar : ε < |Y ω| := lt_of_not_ge hnear
      have hle : |Y ω - h| ≤ (3 / 2) * |Y ω| := by
        have htri : |Y ω - h| ≤ |Y ω| + |h| := abs_sub (Y ω) h
        linarith
      have hrpow : |Y ω - h| ^ p ≤ ((3 / 2) * |Y ω|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hle hp.le
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hrpow
      have hpos1 : 0 ≤ ((3 / 2) * ε) ^ p := Real.rpow_nonneg (by linarith) _
      linarith
  let Q : ℝ → ℝ → ℝ := fun h y ↦ (fracPowerOdd p y - fracPowerOdd p (y - h)) / h
  let g : ℝ → ℝ := fun y ↦ p * |y| ^ (p - 1)
  let S_near : Set Ω := Y ⁻¹' Icc (-ε) ε
  let S_far : Set Ω := S_nearᶜ
  have hS_near_meas : MeasurableSet S_near := measurableSet_Icc.preimage hY
  have hS_far_meas : MeasurableSet S_far := hS_near_meas.compl
  have hg_int : Integrable (fun ω ↦ g (Y ω)) μ := hνm.const_mul p
  have h_near_lim :
      Tendsto (fun h : ℝ ↦ ∫ ω in S_near, (Q h (Y ω) - g (Y ω)) ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    have hle_near : ∀ h : ℝ, ‖∫ ω in S_near, (Q h (Y ω) - g (Y ω)) ∂μ‖ ≤
        M * ∫ y in Icc (-ε) ε, |Q h y - g y| ∂volume := by
      intro h
      have hnorm : ‖∫ ω in S_near, (Q h (Y ω) - g (Y ω)) ∂μ‖ ≤
          ∫ ω in S_near, |Q h (Y ω) - g (Y ω)| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ.restrict S_near)
            (fun ω ↦ Q h (Y ω) - g (Y ω))
      have hmeas_diff : Measurable (fun y : ℝ ↦ |Q h y - g y|) := by
        have hQ_m : Measurable (Q h) :=
          ((measurable_fracPowerOdd p).sub
            ((measurable_fracPowerOdd p).comp (measurable_id.sub_const h))).div_const h
        have hg_m : Measurable g := (measurable_id.norm.pow_const (p - 1)).const_mul p
        exact (hQ_m.sub hg_m).norm
      have hmap : ∫ ω in S_near, |Q h (Y ω) - g (Y ω)| ∂μ =
          ∫ y in Icc (-ε) ε, |Q h y - g y| ∂(μ.map Y) :=
        (setIntegral_map measurableSet_Icc hmeas_diff.aestronglyMeasurable hY.aemeasurable).symm
      have hQ_cont : Continuous (Q h) :=
        ((continuous_fracPowerOdd hp).sub
          ((continuous_fracPowerOdd hp).comp (continuous_id.sub continuous_const))).div_const h
      have hvol_rpow : IntegrableOn (fun y : ℝ ↦ |y| ^ (p - 1)) (Icc (-ε) ε) volume := by
        refine (integrableOn_rpow_abs_sub_one_of_bounded_density
          (μ := volume) hε zero_le_one hp ?_).1
        simp [ENNReal.ofReal_one]
      have hdiff_int : Integrable (fun y ↦ |Q h y - g y|)
          (ENNReal.ofReal M • volume.restrict (Icc (-ε) ε)) := by
        have h1 : IntegrableOn (fun y ↦ Q h y - g y) (Icc (-ε) ε) volume :=
          hQ_cont.integrableOn_Icc.sub (hvol_rpow.const_mul p)
        exact h1.norm.smul_measure ENNReal.ofReal_ne_top
      have hmono_int := integral_mono_measure hdom
        (ae_of_all _ fun y ↦ abs_nonneg (Q h y - g y)) hdiff_int
      rw [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at hmono_int
      linarith
    have hmul0 : Tendsto (fun h : ℝ ↦ M * ∫ y in Icc (-ε) ε, |Q h y - g y| ∂volume)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := M)).mul (tendsto_integral_abs_sub_fracPowerOdd_diffQuot hp hε)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
      (fun h ↦ norm_nonneg _) hle_near
  have h_far_lim :
      Tendsto (fun h : ℝ ↦ ∫ ω in S_far, (Q h (Y ω) - g (Y ω)) ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    let C : ℝ := p * max ((3 / 2 : ℝ) ^ (p - 1)) ((2⁻¹ : ℝ) ^ (p - 1))
    let B : Ω → ℝ := fun ω ↦ (C + p) * |Y ω| ^ (p - 1)
    have hB_int : Integrable B (μ.restrict S_far) := hνm.integrableOn.const_mul (C + p)
    have hlim0 : Tendsto (fun h : ℝ ↦ ∫ ω in S_far, (Q h (Y ω) - g (Y ω)) ∂μ)
        (𝓝[≠] 0) (𝓝 (∫ _ in S_far, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
      · filter_upwards with h
        have hQ_m : Measurable (Q h) :=
          ((measurable_fracPowerOdd p).sub
            ((measurable_fracPowerOdd p).comp (measurable_id.sub_const h))).div_const h
        have hg_m : Measurable g := (measurable_id.norm.pow_const (p - 1)).const_mul p
        exact ((hQ_m.sub hg_m).comp hY).aestronglyMeasurable
      · have hball : Metric.ball (0 : ℝ) (ε / 2) ∈ 𝓝[≠] (0 : ℝ) :=
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (half_pos hε))
        filter_upwards [hball, self_mem_nhdsWithin] with h hh_ball (hh0 : h ≠ 0)
        filter_upwards [ae_restrict_mem hS_far_meas] with ω hω
        have hY_far : ε < |Y ω| := by
          have hnot : ¬ (-ε ≤ Y ω ∧ Y ω ≤ ε) := hω
          rcases lt_or_ge (Y ω) (-ε) with hlt | hge
          · rw [abs_of_neg (by linarith)]; linarith
          · have hgt : ε < Y ω := not_le.mp fun hle ↦ hnot ⟨hge, hle⟩
            rw [abs_of_pos (by linarith)]; linarith
        let ψ : ℝ → ℝ := fun t ↦ fracPowerOdd p (Y ω - t)
        have hψ_deriv : ∀ t ∈ Metric.ball (0 : ℝ) (ε / 2),
            HasDerivAt ψ (-(p * |Y ω - t| ^ (p - 1))) t := by
          intro t ht
          have ht_abs : |t| < ε / 2 := by simpa [Real.dist_eq] using ht
          have hlow : |Y ω| / 2 < |Y ω - t| := by
            have htri : |Y ω| ≤ |Y ω - t| + |t| := by
              simpa [sub_add_cancel] using abs_add_le (Y ω - t) t
            linarith
          have hne0 : Y ω - t ≠ 0 := abs_pos.mp (by linarith [abs_nonneg (Y ω)])
          have hsub : HasDerivAt (fun s : ℝ ↦ Y ω - s) (-1) t := (hasDerivAt_id' t).const_sub (Y ω)
          refine ((hasDerivAt_fracPowerOdd p hne0).comp t hsub).congr_deriv ?_
          ring
        have hψ_diff : ∀ t ∈ Metric.ball (0 : ℝ) (ε / 2), DifferentiableAt ℝ ψ t :=
          fun t ht ↦ (hψ_deriv t ht).differentiableAt
        have hψ_bound : ∀ t ∈ Metric.ball (0 : ℝ) (ε / 2),
            ‖deriv ψ t‖ ≤ C * |Y ω| ^ (p - 1) := by
          intro t ht
          have ht_abs : |t| < ε / 2 := by simpa [Real.dist_eq] using ht
          have hlow : |Y ω| / 2 ≤ |Y ω - t| := by
            have htri : |Y ω| ≤ |Y ω - t| + |t| := by
              simpa [sub_add_cancel] using abs_add_le (Y ω - t) t
            linarith
          have hupp : |Y ω - t| ≤ (3 / 2) * |Y ω| := by
            have htri : |Y ω - t| ≤ |Y ω| + |t| := abs_sub (Y ω) t
            linarith
          have hYpos : 0 < |Y ω| := by linarith
          have hrpow_le : |Y ω - t| ^ (p - 1) ≤
              max ((3 / 2 : ℝ) ^ (p - 1)) ((2⁻¹ : ℝ) ^ (p - 1)) * |Y ω| ^ (p - 1) := by
            rcases le_total 0 (p - 1) with hp1 | hp1
            · calc
                |Y ω - t| ^ (p - 1) ≤ ((3 / 2) * |Y ω|) ^ (p - 1) :=
                  Real.rpow_le_rpow (abs_nonneg _) hupp hp1
                _ = (3 / 2 : ℝ) ^ (p - 1) * |Y ω| ^ (p - 1) :=
                  Real.mul_rpow (by norm_num) hYpos.le
                _ ≤ max ((3 / 2 : ℝ) ^ (p - 1)) ((2⁻¹ : ℝ) ^ (p - 1)) * |Y ω| ^ (p - 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hYpos.le _)
            · calc
                |Y ω - t| ^ (p - 1) ≤ (2⁻¹ * |Y ω|) ^ (p - 1) := by
                  rw [show (2⁻¹ : ℝ) * |Y ω| = |Y ω| / 2 by ring]
                  exact Real.rpow_le_rpow_of_nonpos (by linarith) hlow hp1
                _ = (2⁻¹ : ℝ) ^ (p - 1) * |Y ω| ^ (p - 1) :=
                  Real.mul_rpow (by norm_num) hYpos.le
                _ ≤ max ((3 / 2 : ℝ) ^ (p - 1)) ((2⁻¹ : ℝ) ^ (p - 1)) * |Y ω| ^ (p - 1) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hYpos.le _)
          rw [(hψ_deriv t ht).deriv, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (abs_nonneg _) _))]
          dsimp only [C]
          calc
            p * |Y ω - t| ^ (p - 1) ≤
                p * (max ((3 / 2 : ℝ) ^ (p - 1)) ((2⁻¹ : ℝ) ^ (p - 1)) * |Y ω| ^ (p - 1)) :=
              mul_le_mul_of_nonneg_left hrpow_le hp.le
            _ = C * |Y ω| ^ (p - 1) := by ring
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hψ_diff hψ_bound
          (convex_ball 0 (ε / 2)) (Metric.mem_ball_self (half_pos hε)) hh_ball
        have hQ_le : |Q h (Y ω)| ≤ C * |Y ω| ^ (p - 1) := by
          have hQ_eq : |Q h (Y ω)| = ‖ψ h - ψ 0‖ / |h| := by
            simp only [Q, ψ, sub_zero, Real.norm_eq_abs, abs_div, abs_sub_comm]
          rw [hQ_eq, div_le_iff₀ (abs_pos.mpr hh0)]
          simpa [Real.norm_eq_abs] using hmvt
        have hg_le : |g (Y ω)| ≤ p * |Y ω| ^ (p - 1) := by
          dsimp only [g]
          rw [abs_of_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (abs_nonneg _) _))]
        calc
          ‖Q h (Y ω) - g (Y ω)‖ = |Q h (Y ω) - g (Y ω)| := Real.norm_eq_abs _
          _ ≤ |Q h (Y ω)| + |g (Y ω)| := abs_sub _ _
          _ ≤ C * |Y ω| ^ (p - 1) + p * |Y ω| ^ (p - 1) := add_le_add hQ_le hg_le
          _ = B ω := by dsimp only [B]; ring
      · filter_upwards [ae_restrict_mem hS_far_meas] with ω hω
        have hY_ne : Y ω ≠ 0 := by
          intro h0
          apply hω
          change Y ω ∈ Icc (-ε) ε
          rw [h0]
          exact ⟨by linarith, hε.le⟩
        simpa only [g, sub_self] using
          (tendsto_fracPowerOdd_diffQuot (p := p) hY_ne).sub (tendsto_const_nhds (x := g (Y ω)))
    simpa only [integral_zero] using hlim0
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsum0 : Tendsto
      (fun h : ℝ ↦ (∫ ω in S_near, (Q h (Y ω) - g (Y ω)) ∂μ) +
        ∫ ω in S_far, (Q h (Y ω) - g (Y ω)) ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [add_zero] using h_near_lim.add h_far_lim
  have hnorm_sum := hsum0.neg.norm
  rw [neg_zero, norm_zero] at hnorm_sum
  refine hnorm_sum.congr' ?_
  have hball : Metric.ball (0 : ℝ) (ε / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (half_pos hε))
  filter_upwards [hball, self_mem_nhdsWithin] with h hh_ball (hh0 : h ≠ 0)
  have hh_abs : |h| < ε / 2 := by simpa [Real.dist_eq] using hh_ball
  have h_h_int := h_int_ball hh_abs
  have hQ_int_μ : Integrable (fun ω ↦ Q h (Y ω)) μ := by
    have hsub : (fun ω ↦ Q h (Y ω)) =
        fun ω ↦ h⁻¹ * (fracPowerOdd p (Y ω) - fracPowerOdd p (Y ω - h)) := by
      ext ω; simp [Q, div_eq_inv_mul]
    rw [hsub]
    exact (hint₀'.sub h_h_int).const_mul h⁻¹
  have hsplit := integral_add_compl (f := fun ω ↦ Q h (Y ω) - g (Y ω))
    hS_near_meas (hQ_int_μ.sub hg_int)
  dsimp only [S_far]
  rw [hsplit]
  have hslope_eq : slope (fun t ↦ ∫ ω, fracPowerOdd p (Y ω - t) ∂μ) 0 h -
      -(p * fracAbsMoment Y (p - 1) μ) = -∫ ω, (Q h (Y ω) - g (Y ω)) ∂μ := by
    simp only [slope_def_field, sub_zero]
    rw [div_eq_inv_mul, ← integral_sub h_h_int hint₀', ← integral_const_mul,
      fracAbsMoment_def, ← integral_const_mul, sub_neg_eq_add]
    have hfg : (fun ω ↦ h⁻¹ * (fracPowerOdd p (Y ω - h) - fracPowerOdd p (Y ω)) + g (Y ω)) =
        fun ω ↦ -(Q h (Y ω) - g (Y ω)) := by
      ext ω
      simp only [Q, g]
      field_simp [hh0]
      ring
    have h_int_left : Integrable (fun ω ↦ h⁻¹ * (fracPowerOdd p (Y ω - h) - fracPowerOdd p (Y ω)))
        μ := (h_h_int.sub hint₀').const_mul h⁻¹
    rw [← integral_add h_int_left hg_int, hfg, integral_neg]
  rw [hslope_eq]

/-- Differentiation under the expectation $\partial_\theta \mathbb{E}[\varphi_2(X - \theta; \alpha)]
= -p_2(\alpha)\,\nu_{p_2(\alpha)-1}(X - \theta_0)$ at $\theta = \theta_0$, valid for all
$p_2(\alpha) > 0$ (including $p_2(\alpha) < 1$ in the fractal regime) under bounded-density
regularity near $\theta_0$. -/
theorem hasDerivAt_expectation_patpBasisTwo (X : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (α θ₀ : ℝ)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hdom : (μ.map X).restrict (Icc (θ₀ - ε) (θ₀ + ε)) ≤
      ENNReal.ofReal M • volume.restrict (Icc (θ₀ - ε) (θ₀ + ε)))
    (hint₀ : Integrable (fun ω ↦ patpBasis 2 α (X ω - θ₀)) μ)
    (hνm : Integrable (fun ω ↦ |X ω - θ₀| ^ (patpExponent 2 α - 1)) μ) :
    HasDerivAt (fun θ ↦ ∫ ω, patpBasis 2 α (X ω - θ) ∂μ)
      (-(patpExponent 2 α * fracAbsMoment (fun ω ↦ X ω - θ₀) (patpExponent 2 α - 1) μ)) θ₀ := by
  let X' : Ω → ℝ := hX.mk X
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hXX' : X =ᵐ[μ] X' := hX.ae_eq_mk
  let Y : Ω → ℝ := fun ω ↦ X' ω - θ₀
  have hY_meas : Measurable Y := hX'_meas.sub_const θ₀
  have hT_meas : Measurable (fun x : ℝ ↦ x - θ₀) := measurable_id.sub_const θ₀
  have hpre : (fun x : ℝ ↦ x - θ₀) ⁻¹' Icc (-ε) ε = Icc (θ₀ - ε) (θ₀ + ε) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hdom_Y : (μ.map Y).restrict (Icc (-ε) ε) ≤
      ENNReal.ofReal M • volume.restrict (Icc (-ε) ε) := by
    have hY_eq : Y = (fun x : ℝ ↦ x - θ₀) ∘ X' := rfl
    rw [hY_eq, ← Measure.map_map hT_meas hX'_meas, Measure.map_congr hXX'.symm]
    have hmono := Measure.map_mono hdom hT_meas
    rw [Measure.map_smul (ENNReal.ofReal M) hT_meas.aemeasurable, ← hpre,
      ← Measure.restrict_map (μ := μ.map X) hT_meas measurableSet_Icc,
      ← Measure.restrict_map (μ := volume) hT_meas measurableSet_Icc,
      (measurePreserving_sub_right volume θ₀).map_eq] at hmono
    exact hmono
  have hint₀_Y : Integrable (fun ω ↦ patpBasis 2 α (Y ω)) μ :=
    hint₀.congr (hXX'.mono fun ω hω ↦ by dsimp only [Y]; rw [hω])
  have hνm_Y : Integrable (fun ω ↦ |Y ω| ^ (patpExponent 2 α - 1)) μ :=
    hνm.congr (hXX'.mono fun ω hω ↦ by dsimp only [Y]; rw [hω])
  have h0 := hasDerivAt_expectation_patpBasisTwo_zero_of_measurable Y μ hY_meas α hε hM
    hdom_Y hint₀_Y hνm_Y
  have h0' : HasDerivAt (fun h ↦ ∫ ω, patpBasis 2 α (Y ω - h) ∂μ)
      (-(patpExponent 2 α * fracAbsMoment Y (patpExponent 2 α - 1) μ)) (θ₀ - θ₀) := by
    simpa only [sub_self] using h0
  have hshift : HasDerivAt (fun θ : ℝ ↦ θ - θ₀) 1 θ₀ := (hasDerivAt_id' θ₀).sub_const θ₀
  have hcomp : HasDerivAt ((fun h ↦ ∫ ω, patpBasis 2 α (Y ω - h) ∂μ) ∘ (fun θ ↦ θ - θ₀))
      (-(patpExponent 2 α * fracAbsMoment Y (patpExponent 2 α - 1) μ)) θ₀ := by
    simpa only [mul_one] using HasDerivAt.comp θ₀ (h := fun θ : ℝ ↦ θ - θ₀) h0' hshift
  have hcongr_fn : (fun θ ↦ ∫ ω, patpBasis 2 α (X ω - θ) ∂μ) =
      (fun h ↦ ∫ ω, patpBasis 2 α (Y ω - h) ∂μ) ∘ (fun θ ↦ θ - θ₀) := by
    ext θ
    refine integral_congr_ae (hXX'.mono fun ω hω ↦ ?_)
    dsimp only [Function.comp_apply, Y]
    rw [hω]
    ring_nf
  have hcongr_mom : fracAbsMoment (fun ω ↦ X ω - θ₀) (patpExponent 2 α - 1) μ =
      fracAbsMoment Y (patpExponent 2 α - 1) μ := by
    refine integral_congr_ae (hXX'.mono fun ω hω ↦ ?_)
    dsimp only [Y]
    rw [hω]
  rw [hcongr_fn, hcongr_mom]
  exact hcomp

/-- Unconditional differentiation under the expectation for $p_2(\alpha) > 1$ (including the
signed-parity integer-power regime $\alpha = 1$, where $p_2(1) = 2$), requiring no point-mass
avoidance hypothesis. -/
theorem hasDerivAt_expectation_patpBasisTwo_of_one_lt (X : Ω → ℝ) (μ : Measure Ω)
    (hX : AEMeasurable X μ) {α : ℝ} (hp1 : 1 < patpExponent 2 α) (θ₀ : ℝ)
    {s : Set ℝ} (hs : s ∈ 𝓝 θ₀) {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ θ ∈ s, patpExponent 2 α * |X ω - θ| ^ (patpExponent 2 α - 1) ≤ bound ω)
    (hint₀ : Integrable (fun ω ↦ patpBasis 2 α (X ω - θ₀)) μ) :
    HasDerivAt (fun θ ↦ ∫ ω, patpBasis 2 α (X ω - θ) ∂μ)
      (-(patpExponent 2 α * fracAbsMoment (fun ω ↦ X ω - θ₀) (patpExponent 2 α - 1) μ)) θ₀ := by
  set p := patpExponent 2 α
  have hp_pos : 0 < p := patpExponent_two_pos α
  have hmeas_F : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun ω ↦ patpBasis 2 α (X ω - θ)) μ := by
    filter_upwards with θ
    exact ((measurable_patpBasis 2 α).comp_aemeasurable (hX.sub_const θ)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun ω ↦ -(p * |X ω - θ₀| ^ (p - 1))) μ := by
    have hm : AEMeasurable (fun ω ↦ -(p * |X ω - θ₀| ^ (p - 1))) μ :=
      (((hX.sub_const θ₀).norm.pow_const (p - 1)).const_mul p).neg
    exact hm.aestronglyMeasurable
  have hbound' : ∀ᵐ ω ∂μ, ∀ θ ∈ s, ‖-(p * |X ω - θ| ^ (p - 1))‖ ≤ bound ω := by
    filter_upwards [hdom] with ω hω θ hθ
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (abs_nonneg _) _))]
    exact hω θ hθ
  have hdiff : ∀ᵐ ω ∂μ, ∀ θ ∈ s,
      HasDerivAt (fun t ↦ patpBasis 2 α (X ω - t)) (-(p * |X ω - θ| ^ (p - 1))) θ := by
    refine ae_of_all _ fun ω θ _ ↦ ?_
    simp only [patpBasis_of_two_le (le_refl 2)]
    have hsub : HasDerivAt (fun t : ℝ ↦ X ω - t) (-1) θ := (hasDerivAt_id' θ).const_sub (X ω)
    have hcomp := (hasDerivAt_fracPowerOdd_of_one_lt hp1 (X ω - θ)).comp θ hsub
    refine hcomp.congr_deriv ?_
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas_F hint₀ hmeas_F'
    hbound' hbound_int hdiff).2
  refine hmain.congr_deriv ?_
  rw [integral_neg, integral_const_mul]
  rfl

/-- Sign-normalized score-derivative vector
$\vec b(\alpha) = (1, p\,\nu_{p-1})^\top$ for $S = 2$. -/
noncomputable def patp2ScoreDerivVec (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) : Fin 2 → ℝ :=
  let p := patpExponent 2 α
  ![1, p * fracAbsMoment X (p - 1) μ]

/-- Definitional unfolding of `patp2ScoreDerivVec`. -/
theorem patp2ScoreDerivVec_def (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    patp2ScoreDerivVec X μ α =
      ![1, patpExponent 2 α * fracAbsMoment X (patpExponent 2 α - 1) μ] :=
  rfl

/-- Closed-form variance reduction coefficient $g_2(\alpha)$ for $S = 2$:
$$g_2(\alpha) = \frac{c_2(\nu_{2p} - \sigma_p^2) - \nu_{p+1}^2}
  {c_2\bigl[(\nu_{2p} - \sigma_p^2) - 2p\,\nu_{p+1}\,\nu_{p-1} + p^2 c_2 \nu_{p-1}^2\bigr]},
  \qquad p = p_2(\alpha).$$ -/
noncomputable def g2ClosedForm (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) : ℝ :=
  let p := patpExponent 2 α
  let c₂ := fracAbsMoment X 2 μ
  let νm := fracAbsMoment X (p - 1) μ
  let νp := fracAbsMoment X (p + 1) μ
  let ν2p := fracAbsMoment X (2 * p) μ
  let σp := fracSignedMoment X p μ
  (c₂ * (ν2p - σp ^ 2) - νp ^ 2) /
    (c₂ * ((ν2p - σp ^ 2) - 2 * p * νp * νm + p ^ 2 * c₂ * νm ^ 2))

/-- Definitional unfolding of `g2ClosedForm`. -/
theorem g2ClosedForm_def (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    g2ClosedForm X μ α =
      (fracAbsMoment X 2 μ *
          (fracAbsMoment X (2 * patpExponent 2 α) μ -
            fracSignedMoment X (patpExponent 2 α) μ ^ 2) -
        fracAbsMoment X (patpExponent 2 α + 1) μ ^ 2) /
      (fracAbsMoment X 2 μ *
        ((fracAbsMoment X (2 * patpExponent 2 α) μ -
            fracSignedMoment X (patpExponent 2 α) μ ^ 2) -
          2 * patpExponent 2 α * fracAbsMoment X (patpExponent 2 α + 1) μ *
            fracAbsMoment X (patpExponent 2 α - 1) μ +
          patpExponent 2 α ^ 2 * fracAbsMoment X 2 μ *
            fracAbsMoment X (patpExponent 2 α - 1) μ ^ 2)) := rfl

/-- Exact algebraic identity between the denominator $D(\alpha)$ and numerator
$N(\alpha) = \Delta_2(\alpha)$ of $g_2(\alpha)$:
$$D(\alpha) - N(\alpha) = (\nu_{p+1} - p\,c_2\,\nu_{p-1})^2 \ge 0.$$ -/
theorem g2ClosedForm_den_sub_num (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    (fracAbsMoment X 2 μ *
        ((fracAbsMoment X (2 * patpExponent 2 α) μ -
            fracSignedMoment X (patpExponent 2 α) μ ^ 2) -
          2 * patpExponent 2 α * fracAbsMoment X (patpExponent 2 α + 1) μ *
            fracAbsMoment X (patpExponent 2 α - 1) μ +
          patpExponent 2 α ^ 2 * fracAbsMoment X 2 μ *
            fracAbsMoment X (patpExponent 2 α - 1) μ ^ 2)) -
      (fracAbsMoment X 2 μ *
          (fracAbsMoment X (2 * patpExponent 2 α) μ -
            fracSignedMoment X (patpExponent 2 α) μ ^ 2) -
        fracAbsMoment X (patpExponent 2 α + 1) μ ^ 2) =
      (fracAbsMoment X (patpExponent 2 α + 1) μ -
        patpExponent 2 α * fracAbsMoment X 2 μ *
          fracAbsMoment X (patpExponent 2 α - 1) μ) ^ 2 := by
  ring

private lemma g2ClosedForm_den_pos (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α) :
    0 < fracAbsMoment X 2 μ *
      ((fracAbsMoment X (2 * patpExponent 2 α) μ -
          fracSignedMoment X (patpExponent 2 α) μ ^ 2) -
        2 * patpExponent 2 α * fracAbsMoment X (patpExponent 2 α + 1) μ *
          fracAbsMoment X (patpExponent 2 α - 1) μ +
        patpExponent 2 α ^ 2 * fracAbsMoment X 2 μ *
          fracAbsMoment X (patpExponent 2 α - 1) μ ^ 2) := by
  have hΔ' : 0 < fracAbsMoment X 2 μ *
      (fracAbsMoment X (2 * patpExponent 2 α) μ -
        fracSignedMoment X (patpExponent 2 α) μ ^ 2) -
      fracAbsMoment X (patpExponent 2 α + 1) μ ^ 2 := hΔ
  have hdiff := g2ClosedForm_den_sub_num X μ α
  have hsq : 0 ≤ (fracAbsMoment X (patpExponent 2 α + 1) μ -
      patpExponent 2 α * fracAbsMoment X 2 μ * fracAbsMoment X (patpExponent 2 α - 1) μ) ^ 2 :=
    sq_nonneg _
  linarith

/-- Whenever $\Delta_2(\alpha) > 0$, the normal-equation variance reduction coefficient
$\bigl(c_2\,\vec b(\alpha)^\top \mathbf{F}_2(\alpha)^{-1}\vec b(\alpha)\bigr)^{-1}$ equals
`g2ClosedForm X μ α`. -/
theorem g2ClosedForm_eq_varianceReductionCoeff (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α) :
    varianceReductionCoeff (fracAbsMoment X 2 μ) (patp2CorrelantMatrix X μ α)
      (patp2ScoreDerivVec X μ α) = g2ClosedForm X μ α := by
  have hden_pos := g2ClosedForm_den_pos X μ α hΔ
  set p := patpExponent 2 α
  set c₂ := fracAbsMoment X 2 μ
  set νm := fracAbsMoment X (p - 1) μ
  set νp := fracAbsMoment X (p + 1) μ
  set ν2p := fracAbsMoment X (2 * p) μ
  set σp := fracSignedMoment X p μ
  have hΔ' : 0 < c₂ * (ν2p - σp ^ 2) - νp ^ 2 := hΔ
  have hdet : c₂ * (ν2p - σp ^ 2) - νp * νp ≠ 0 := by
    rw [← sq]
    exact hΔ'.ne'
  have hinv := inv_mat2 hdet
  rw [varianceReductionCoeff_def, g2ClosedForm_def, patp2CorrelantMatrix_def,
    patp2ScoreDerivVec_def]
  dsimp only [p, c₂, νm, νp, ν2p, σp] at hinv ⊢
  rw [hinv]
  have hquad :
      (![(1 : ℝ), p * νm] ⬝ᵥ
        (((c₂ * (ν2p - σp ^ 2) - νp * νp)⁻¹ •
          mat2 (ν2p - σp ^ 2) (-νp) (-νp) c₂) *ᵥ ![1, p * νm])) =
      ((ν2p - σp ^ 2) - 2 * p * νp * νm + p ^ 2 * c₂ * νm ^ 2) /
        (c₂ * (ν2p - σp ^ 2) - νp ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, mat2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  rw [hquad]
  have hΔ_ne : c₂ * (ν2p - σp ^ 2) - νp ^ 2 ≠ 0 := hΔ'.ne'
  field_simp [hΔ_ne, hden_pos.ne']
  ring

/-- Efficiency bounds $0 < g_2(\alpha) \le 1$ whenever $\Delta_2(\alpha) > 0$. -/
theorem g2ClosedForm_pos_and_le_one (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α) :
    0 < g2ClosedForm X μ α ∧ g2ClosedForm X μ α ≤ 1 := by
  have hden_pos := g2ClosedForm_den_pos X μ α hΔ
  have hdiff := g2ClosedForm_den_sub_num X μ α
  rw [g2ClosedForm_def]
  refine ⟨div_pos hΔ hden_pos, (div_le_one hden_pos).mpr ?_⟩
  nlinarith [sq_nonneg (fracAbsMoment X (patpExponent 2 α + 1) μ -
    patpExponent 2 α * fracAbsMoment X 2 μ * fracAbsMoment X (patpExponent 2 α - 1) μ)]

/-- **Theorem 4.1**: for a centered residual ($\mathbb{E}[X] = 0$)
with $\Delta_2(\alpha) > 0$, the $S = 2$ PATP correlant matrix is positive definite, the general
variance reduction coefficient equals the closed-form $g_2(\alpha)$, and
$0 < g_2(\alpha) \le 1$. -/
theorem patp2_efficiency_theorem (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hΔ : 0 < patp2Body X μ α) :
    (correlantMatrix (fun i : Fin 2 ↦ patpBasis (i.1 + 1) α) X μ).PosDef ∧
      varianceReductionCoeff (fracAbsMoment X 2 μ)
        (correlantMatrix (fun i : Fin 2 ↦ patpBasis (i.1 + 1) α) X μ)
        (patp2ScoreDerivVec X μ α) = g2ClosedForm X μ α ∧
      0 < g2ClosedForm X μ α ∧ g2ClosedForm X μ α ≤ 1 := by
  have hF := correlantMatrix_patp2_eq_patp2CorrelantMatrix X μ α hmean
  refine ⟨?_, ?_, g2ClosedForm_pos_and_le_one X μ α hΔ⟩
  · rw [hF]
    exact (patp2CorrelantMatrix_posDef_of_body_pos X μ α hΔ).2
  · rw [hF]
    exact g2ClosedForm_eq_varianceReductionCoeff X μ α hΔ

/-- Exact characterization of $g_2(\alpha) = 1$ (no gain over OLS): when $\Delta_2(\alpha) > 0$,
$g_2(\alpha) = 1 \iff \nu_{p+1} = p\,c_2\,\nu_{p-1}$. -/
theorem g2ClosedForm_eq_one_iff (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α) :
    g2ClosedForm X μ α = 1 ↔
      fracAbsMoment X (patpExponent 2 α + 1) μ =
        patpExponent 2 α * fracAbsMoment X 2 μ * fracAbsMoment X (patpExponent 2 α - 1) μ := by
  have hden_pos := g2ClosedForm_den_pos X μ α hΔ
  have hdiff := g2ClosedForm_den_sub_num X μ α
  rw [g2ClosedForm_def, div_eq_one_iff_eq hden_pos.ne']
  constructor
  · intro heq
    have hsq0 : (fracAbsMoment X (patpExponent 2 α + 1) μ -
        patpExponent 2 α * fracAbsMoment X 2 μ *
          fracAbsMoment X (patpExponent 2 α - 1) μ) ^ 2 = 0 := by
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hrel
    have hsq0 : (fracAbsMoment X (patpExponent 2 α + 1) μ -
        patpExponent 2 α * fracAbsMoment X 2 μ *
          fracAbsMoment X (patpExponent 2 α - 1) μ) ^ 2 = 0 := by
      rw [hrel, sub_self, sq, zero_mul]
    linarith

/-- Vanishing of the second optimal PATP-2 weight: when
$\Delta_2(\alpha) > 0$, $h_2^* = 0$ if and only if $F_{11} b_2 = F_{12} b_1$. -/
theorem optimalWeights_patp2_snd_eq_zero_iff (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α) :
    optimalWeights (patp2CorrelantMatrix X μ α) (patp2ScoreDerivVec X μ α) 1 = 0 ↔
      patp2CorrelantMatrix X μ α 0 0 * patp2ScoreDerivVec X μ α 1 =
        patp2CorrelantMatrix X μ α 0 1 * patp2ScoreDerivVec X μ α 0 := by
  set p := patpExponent 2 α
  set c₂ := fracAbsMoment X 2 μ
  set νp := fracAbsMoment X (p + 1) μ
  set ν2p := fracAbsMoment X (2 * p) μ
  set σp := fracSignedMoment X p μ
  have hΔ' : 0 < c₂ * (ν2p - σp ^ 2) - νp ^ 2 := hΔ
  have hdet : c₂ * (ν2p - σp ^ 2) - νp * νp ≠ 0 := by
    rw [← sq]
    exact hΔ'.ne'
  have hinv := inv_mat2 hdet
  rw [optimalWeights_def, patp2CorrelantMatrix_def]
  dsimp only [p, c₂, νp, ν2p, σp] at hinv ⊢
  rw [hinv]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, mat2_apply, Fin.sum_univ_two,
    Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul]
  have hinv_ne : (c₂ * (ν2p - σp ^ 2) - νp * νp)⁻¹ ≠ 0 := inv_ne_zero hdet
  have hlhs :
      (c₂ * (ν2p - σp ^ 2) - νp * νp)⁻¹ * -νp * patp2ScoreDerivVec X μ α 0 +
          (c₂ * (ν2p - σp ^ 2) - νp * νp)⁻¹ * c₂ * patp2ScoreDerivVec X μ α 1 =
        (c₂ * (ν2p - σp ^ 2) - νp * νp)⁻¹ *
          (c₂ * patp2ScoreDerivVec X μ α 1 - νp * patp2ScoreDerivVec X μ α 0) := by
    ring
  rw [hlhs, mul_eq_zero, or_iff_right hinv_ne, sub_eq_zero]

/-- Equivalence between no variance gain ($g_2(\alpha) = 1$) and vanishing of the second optimal
PATP-2 weight ($h_2^* = 0$). -/
theorem g2ClosedForm_eq_one_iff_optimalWeights_snd_eq_zero (X : Ω → ℝ) (μ : Measure Ω)
    (α : ℝ) (hΔ : 0 < patp2Body X μ α) :
    g2ClosedForm X μ α = 1 ↔
      optimalWeights (patp2CorrelantMatrix X μ α) (patp2ScoreDerivVec X μ α) 1 = 0 := by
  rw [g2ClosedForm_eq_one_iff X μ α hΔ, optimalWeights_patp2_snd_eq_zero_iff X μ α hΔ,
    patp2CorrelantMatrix_def, patp2ScoreDerivVec_def]
  simp only [mat2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, one_ne_zero, ↓reduceIte, mul_one]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [← h]
    ring

/-- Identification of the no-gain moment equation $\nu_{p+1} = p\,c_2\,\nu_{p-1}$ with Stein's
identity $\mathbb{E}[\xi\,\varphi_2(\xi; \alpha)] = c_2\,\mathbb{E}[\varphi_2'(\xi; \alpha)]$. -/
theorem stein_identity_patpBasisTwo_iff (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ) :
    fracAbsMoment X (patpExponent 2 α + 1) μ =
      patpExponent 2 α * fracAbsMoment X 2 μ * fracAbsMoment X (patpExponent 2 α - 1) μ ↔
    ∫ ω, X ω * patpBasis 2 α (X ω) ∂μ =
      fracAbsMoment X 2 μ * ∫ ω, patpExponent 2 α * |X ω| ^ (patpExponent 2 α - 1) ∂μ := by
  have hp_pos : 0 < patpExponent 2 α := patpExponent_two_pos α
  have hp1_ne : patpExponent 2 α ≠ -1 := by linarith
  have hmul : (fun ω ↦ X ω * patpBasis 2 α (X ω)) =
      fun ω ↦ |X ω| ^ (patpExponent 2 α + 1) := by
    ext ω
    rw [patpBasis_of_two_le (le_refl 2)]
    exact mul_fracPowerOdd hp1_ne (X ω)
  rw [hmul, ← fracAbsMoment_def, integral_const_mul, ← fracAbsMoment_def]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [h]
    ring

/-! ### Boundary regimes ($\alpha = 1$, $\alpha = 0$, and degeneracy at $\alpha = 1/2$) -/

/-- Specialization of $g_2(\alpha)$ to the signed-parity integer-power endpoint $\alpha = 1$
($p_2(1) = 2$). -/
theorem g2ClosedForm_one (X : Ω → ℝ) (μ : Measure Ω) :
    let c₂ := fracAbsMoment X 2 μ
    let ν₁ := fracAbsMoment X 1 μ
    let ν₃ := fracAbsMoment X 3 μ
    let ν₄ := fracAbsMoment X 4 μ
    let σ₂ := fracSignedMoment X 2 μ
    g2ClosedForm X μ 1 =
      (c₂ * (ν₄ - σ₂ ^ 2) - ν₃ ^ 2) /
        (c₂ * ((ν₄ - σ₂ ^ 2) - 4 * ν₃ * ν₁ + 4 * c₂ * ν₁ ^ 2)) := by
  rw [g2ClosedForm_def]
  have hp : patpExponent 2 1 = 2 := patpExponent_one (by norm_num)
  simp only [hp]
  norm_num

/-- Symmetric signed-parity endpoint formula:
$$g_2(1; \text{symmetric}) =
\frac{c_2 \nu_4 - \nu_3^2}{c_2(\nu_4 - 4 \nu_3 \nu_1 + 4 c_2 \nu_1^2)}.$$ -/
theorem g2ClosedForm_one_symm (X : Ω → ℝ) (μ : Measure Ω) (hsymm : fracSignedMoment X 2 μ = 0) :
    let c₂ := fracAbsMoment X 2 μ
    let ν₁ := fracAbsMoment X 1 μ
    let ν₃ := fracAbsMoment X 3 μ
    let ν₄ := fracAbsMoment X 4 μ
    g2ClosedForm X μ 1 =
      (c₂ * ν₄ - ν₃ ^ 2) / (c₂ * (ν₄ - 4 * ν₃ * ν₁ + 4 * c₂ * ν₁ ^ 2)) := by
  rw [g2ClosedForm_one]
  simp only [hsymm]
  ring

/-- Specialization of $g_2(\alpha)$ to the fractal endpoint $\alpha = 0$ ($p_2(0) = 1/2$):
only fractional orders $-1/2$, $1$, and $3/2$ appear alongside $c_2$. -/
theorem g2ClosedForm_zero (X : Ω → ℝ) (μ : Measure Ω) :
    let c₂ := fracAbsMoment X 2 μ
    let νm := fracAbsMoment X (-(1 : ℝ) / 2) μ
    let ν₁ := fracAbsMoment X 1 μ
    let ν₃₂ := fracAbsMoment X ((3 : ℝ) / 2) μ
    let σ₁₂ := fracSignedMoment X ((1 : ℝ) / 2) μ
    g2ClosedForm X μ 0 =
      (c₂ * (ν₁ - σ₁₂ ^ 2) - ν₃₂ ^ 2) /
        (c₂ * ((ν₁ - σ₁₂ ^ 2) - ν₃₂ * νm + (1 / 4) * c₂ * νm ^ 2)) := by
  rw [g2ClosedForm_def]
  have hp : patpExponent 2 0 = 1 / 2 := patpExponent_zero (by norm_num)
  simp only [hp]
  norm_num

/-- Degeneracy at $\alpha = 1/2$: at $\alpha = 1/2$ ($p_2(1/2) = 1$), both the numerator
$\Delta_2(1/2)$ and the denominator of `g2ClosedForm` vanish ($0/0$). -/
theorem g2ClosedForm_half_num_den_eq_zero (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmean : ∫ ω, X ω ∂μ = 0) :
    patp2Body X μ (1 / 2) = 0 ∧
      fracAbsMoment X 2 μ *
        ((fracAbsMoment X (2 * patpExponent 2 (1 / 2)) μ -
            fracSignedMoment X (patpExponent 2 (1 / 2)) μ ^ 2) -
          2 * patpExponent 2 (1 / 2) * fracAbsMoment X (patpExponent 2 (1 / 2) + 1) μ *
            fracAbsMoment X (patpExponent 2 (1 / 2) - 1) μ +
          patpExponent 2 (1 / 2) ^ 2 * fracAbsMoment X 2 μ *
            fracAbsMoment X (patpExponent 2 (1 / 2) - 1) μ ^ 2) = 0 := by
  have hp : patpExponent 2 (1 / 2) = 1 := patpExponent_half (by norm_num)
  have hν₀ : fracAbsMoment X 0 μ = 1 := fracAbsMoment_zero X μ
  have hσ₁ : fracSignedMoment X 1 μ = 0 := fracSignedMoment_one_eq_zero hmean
  rw [patp2Body_def]
  dsimp only
  simp only [hp, sub_self, one_add_one_eq_two, mul_one, hν₀, hσ₁]
  constructor <;> ring

end PATP2

end Papers.arxiv_2605_14610
