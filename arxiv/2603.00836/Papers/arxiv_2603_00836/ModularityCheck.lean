module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a conjecture due
   to Kanade related to Nahm sums", arXiv:2603.00836, https://arxiv.org/abs/2603.00836. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00836.WeightNineteen
public import PaperLib.NumberTheory.QSeries.NahmSeries
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Modularity Check for the Weight-$19$ Realizations (`arXiv:2603.00836v3`, Section 5)

This module formalizes the exact algebraic, spectral, summability, and central-charge results of
Section 5 (`\label{sec:qseries}`, `main.tex`) of Cetin
Hakimoglu-Brown, *On a conjecture due to Kanade related to Nahm sums*, proved under standard Lean
axioms:

* Equivalence `isNeumannZagierSolution_iff_exponentSolution` between Mizuno's Neumann–Zagier
  system and the reflected rank-$2$ exponent system (`\eqref{eq:exponentsys}`).
* First realization $(B_1, D_1)$ (`\eqref{eq:B1}`, $D_1 = \mathrm{diag}(1, 19)$):
  $B_1 D_1 = \frac{1}{5}\begin{pmatrix} 2 & 19 \\ 19 & 38 \end{pmatrix}$ is symmetric with
  $\det(B_1 D_1) = -57/5 < 0$, hence indefinite (both via explicit Rayleigh witnesses and via
  opposite-sign real eigenvalues) and not positive definite; nevertheless every entry of $B_1 D_1$
  is positive, its quadratic form is nonnegative on the summation cone $\mathbb{R}_{\ge 0}^2$, the
  associated Nahm series converges for every $q \in (0, 1)$, $(j, \alpha)$ solves the attached
  Neumann–Zagier system, and the effective central charge is $12$.
* Second realization $(B_2, D_2)$ (`\eqref{eq:D2}`, `\eqref{eq:B2sym}`,
  $D_2 = \mathrm{diag}(3, 19)$):
  $B_2 D_2 = \begin{pmatrix} 24 & 57 \\ 57 & 152 \end{pmatrix}$ is symmetric with
  $\det(B_2 D_2) = 399 > 0$, hence positive definite; its associated Nahm series converges for
  every $q \in (0, 1)$, $(\beta, \alpha)$ solves Mizuno's Neumann–Zagier system, and the effective
  central charge is $13 / 3$.

## Main declarations

* `Papers.arxiv_2603_00836.isNeumannZagierSolution_iff_exponentSolution`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_eq`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_isSymm`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_isHermitian`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_det`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_trace`
* `Papers.arxiv_2603_00836.not_weight19_B1_mul_D1_posDef`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_indefinite`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_entries_pos`
* `Papers.arxiv_2603_00836.weight19_B1_mul_D1_quad_nonneg_on_cone`
* `Papers.arxiv_2603_00836.weight19_B1_nahmSeries_summable`
* `Papers.arxiv_2603_00836.weight19_B1_nz_reflected`
* `Papers.arxiv_2603_00836.weight19_B1_centralCharge`
* `Papers.arxiv_2603_00836.weight19_B2_mul_D2_eq`
* `Papers.arxiv_2603_00836.weight19_B2_mul_D2_det`
* `Papers.arxiv_2603_00836.weight19_B2_mul_D2_isSymm`
* `Papers.arxiv_2603_00836.weight19_B2_mul_D2_isHermitian`
* `Papers.arxiv_2603_00836.weight19_B2_mul_D2_posDef`
* `Papers.arxiv_2603_00836.weight19_B2_mul_D2_eigenvalues_pos`
* `Papers.arxiv_2603_00836.weight19_B2_nahmSeries_summable`
* `Papers.arxiv_2603_00836.weight19_B2_nz_system`
* `Papers.arxiv_2603_00836.weight19_B2_nz_solution`
* `Papers.arxiv_2603_00836.weight19_B2_centralCharge`
-/

public section

namespace Papers.arxiv_2603_00836

open Matrix Real

/-! ### Reflection Equivalence Between Neumann–Zagier and Exponent Systems -/

/-- Mizuno's Neumann–Zagier system at $(w_0, w_1)$ is equivalent to the rank-$2$ exponent system
`\eqref{eq:exponentsys}` at the reflected pair $(1 - w_0, 1 - w_1)$ (Section 5). -/
theorem isNeumannZagierSolution_iff_exponentSolution (u a M m d w₀ w₁ : ℝ) :
    IsNeumannZagierSolution u a M m d w₀ w₁ ↔
      IsRankTwoExponentSolution u a M m d (1 - w₀) (1 - w₁) := by
  simp only [isNeumannZagierSolution_iff, isRankTwoExponentSolution_iff, Set.mem_Ioo,
    sub_sub_cancel]
  constructor
  · rintro ⟨⟨hw0_pos, hw0_lt⟩, ⟨hw1_pos, hw1_lt⟩, h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h0, h1⟩
  · rintro ⟨⟨hw0_pos, hw0_lt⟩, ⟨hw1_pos, hw1_lt⟩, h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h0, h1⟩

/-! ### First Realization $(B_1, D_1)$ (Section 5, `\eqref{eq:B1}`) -/

/-- Explicit evaluation $B_1 D_1 = \frac{1}{5} \begin{pmatrix} 2 & 19 \\ 19 & 38 \end{pmatrix}$
(Section 5). -/
theorem weight19_B1_mul_D1_eq :
    weight19MatrixB₁ * weight19SymmetrizerD₁ =
      (1 / 5 : ℝ) • Matrix.of ![![2, 19], ![19, 38]] := by
  rw [weight19MatrixB₁_def, weight19SymmetrizerD₁_def,
    rankTwoExponentMatrix_mul_symmetrizerDiag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Symmetry of $B_1 D_1$ (Section 5). -/
theorem weight19_B1_mul_D1_isSymm :
    (weight19MatrixB₁ * weight19SymmetrizerD₁).IsSymm := by
  rw [weight19MatrixB₁_def, weight19SymmetrizerD₁_def]
  exact rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm 5 2 1 19 2

/-- Hermitian symmetry of the real symmetric matrix $B_1 D_1$ (Section 5). -/
theorem weight19_B1_mul_D1_isHermitian :
    (weight19MatrixB₁ * weight19SymmetrizerD₁).IsHermitian :=
  weight19_B1_mul_D1_isSymm

/-- Determinant $\det(B_1 D_1) = -\frac{57}{5}$ (Section 5). -/
theorem weight19_B1_mul_D1_det :
    (weight19MatrixB₁ * weight19SymmetrizerD₁).det = -(57 / 5 : ℝ) := by
  rw [weight19_B1_mul_D1_eq, Matrix.det_fin_two]
  norm_num

/-- Trace $\mathrm{tr}(B_1 D_1) = 8$ (Section 5). -/
theorem weight19_B1_mul_D1_trace :
    (weight19MatrixB₁ * weight19SymmetrizerD₁).trace = 8 := by
  rw [weight19_B1_mul_D1_eq, Matrix.trace_fin_two]
  norm_num

/-- Explicit quadratic form evaluation for $B_1 D_1$:
$x^{\mathsf{T}} (B_1 D_1) x = \frac{1}{5}(2 x_0^2 + 38 x_0 x_1 + 38 x_1^2)$. -/
private theorem weight19_B1_mul_D1_quad_eq (x : Fin 2 → ℝ) :
    star x ⬝ᵥ ((weight19MatrixB₁ * weight19SymmetrizerD₁) *ᵥ x) =
      (1 / 5 : ℝ) * (2 * x 0 ^ 2 + 38 * x 0 * x 1 + 38 * x 1 ^ 2) := by
  rw [weight19_B1_mul_D1_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul]
  ring

/-- The symmetrized matrix $B_1 D_1$ is indefinite (Section 5): it takes strictly positive value
at $(1, 0)$ and strictly negative value at $(19, -2)$, and its real spectrum contains both a
strictly positive eigenvalue and a strictly negative eigenvalue. -/
theorem weight19_B1_mul_D1_indefinite :
    (0 < star (![(1 : ℝ), 0]) ⬝ᵥ ((weight19MatrixB₁ * weight19SymmetrizerD₁) *ᵥ ![1, 0])) ∧
    (star (![(19 : ℝ), -2]) ⬝ᵥ ((weight19MatrixB₁ * weight19SymmetrizerD₁) *ᵥ ![19, -2]) < 0) ∧
    (∃ i j : Fin 2,
      0 < weight19_B1_mul_D1_isHermitian.eigenvalues i ∧
      weight19_B1_mul_D1_isHermitian.eigenvalues j < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [weight19_B1_mul_D1_quad_eq]
    norm_num
  · rw [weight19_B1_mul_D1_quad_eq]
    norm_num
  · have hprod :
        weight19_B1_mul_D1_isHermitian.eigenvalues 0 *
          weight19_B1_mul_D1_isHermitian.eigenvalues 1 = -(57 / 5 : ℝ) := by
      have hdet := weight19_B1_mul_D1_isHermitian.det_eq_prod_eigenvalues
      rw [Fin.prod_univ_two] at hdet
      simpa [RCLike.ofReal_real_eq_id] using hdet.symm.trans weight19_B1_mul_D1_det
    have hneg :
        weight19_B1_mul_D1_isHermitian.eigenvalues 0 *
          weight19_B1_mul_D1_isHermitian.eigenvalues 1 < 0 := by
      linarith
    rcases mul_neg_iff.mp hneg with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨0, 1, h0, h1⟩
    · exact ⟨1, 0, h1, h0⟩

/-- The symmetrized matrix $B_1 D_1$ is not positive definite (Section 5). -/
theorem not_weight19_B1_mul_D1_posDef :
    ¬ (weight19MatrixB₁ * weight19SymmetrizerD₁).PosDef := by
  intro hpd
  have hv : (![(19 : ℝ), -2]) ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num at h
  have hpos :
      0 < star (![(19 : ℝ), -2]) ⬝ᵥ ((weight19MatrixB₁ * weight19SymmetrizerD₁) *ᵥ ![19, -2]) :=
    hpd.dotProduct_mulVec_pos hv
  linarith [weight19_B1_mul_D1_indefinite.2.1]

/-- Every entry of $B_1 D_1$ is strictly positive (Section 5). -/
theorem weight19_B1_mul_D1_entries_pos :
    ∀ i j : Fin 2, 0 < (weight19MatrixB₁ * weight19SymmetrizerD₁) i j := by
  rw [weight19_B1_mul_D1_eq]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The quadratic form of $B_1 D_1$ is nonnegative on the nonnegative quadrant
$\mathbb{R}_{\ge 0}^2$ (Section 5). -/
theorem weight19_B1_mul_D1_quad_nonneg_on_cone (x : Fin 2 → ℝ) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    0 ≤ star x ⬝ᵥ ((weight19MatrixB₁ * weight19SymmetrizerD₁) *ᵥ x) := by
  rw [weight19_B1_mul_D1_quad_eq]
  positivity

/-- Positivity of the finite $q$-Pochhammer product denominator appearing in `QSeries.nahmTerm`. -/
private theorem qPochhammer_prod_pos {k : ℕ} {J : Fin k → ℕ} (hJ : ∀ i, 0 < J i)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : Fin k → ℕ) :
    0 < ∏ i : Fin k, TauCeti.qPochhammer (q ^ J i) (q ^ J i) (n i) := by
  refine Finset.prod_pos fun i _ ↦ ?_
  have hqJ0 : 0 ≤ q ^ J i := pow_nonneg hq0.le _
  have hqJ1 : q ^ J i < 1 := pow_lt_one₀ hq0.le hq1 (hJ i).ne'
  exact lt_of_lt_of_le (QSeries.qPochhammerInf_pos hqJ0 hqJ1 hqJ0 hqJ1)
    (QSeries.qPochhammerInf_le_qPochhammer hqJ0 hqJ1 hqJ0 hqJ1 (n i))

/-- Despite the indefiniteness of $B_1 D_1$, its associated Nahm series with $J = (1, 19)$
converges for every $q \in (0, 1)$, linear term $B$, and constant shift $C$ (Section 5). -/
theorem weight19_B1_nahmSeries_summable (B : Fin 2 → ℝ) (C : ℝ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (QSeries.nahmTerm (weight19MatrixB₁ * weight19SymmetrizerD₁) B C ![1, 19] q) := by
  let Adiag : Matrix (Fin 2) (Fin 2) ℝ := QSeries.rankTwoQuadMatrix (1 / 5 : ℝ) 0 (19 / 5 : ℝ)
  have hAdiag_pd : Adiag.PosDef :=
    QSeries.rankTwoQuadMatrix_posDef (by norm_num) (by norm_num)
  have hJ : ∀ i : Fin 2, 0 < (![1, 19] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i <;> norm_num
  have hdom : Summable (QSeries.nahmTerm Adiag B C ![1, 19] q) :=
    QSeries.summable_nahmTerm hAdiag_pd B C hJ hq0 hq1
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · exact (QSeries.nahmTerm_pos _ B C hJ hq0 hq1 n).le
  · rw [QSeries.nahmTerm_def, QSeries.nahmTerm_def]
    refine div_le_div_of_nonneg_right ?_ (qPochhammer_prod_pos hJ hq0 hq1 n).le
    refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ?_
    rw [QSeries.nahmExponent_def, QSeries.nahmExponent_def, weight19_B1_mul_D1_eq]
    have hdiff :
        (1 / 2 : ℝ) *
            (∑ i : Fin 2, ∑ j : Fin 2,
              (n i : ℝ) * ((1 / 5 : ℝ) • Matrix.of ![![(2 : ℝ), 19], ![19, 38]]) i j *
                (n j : ℝ)) -
          (1 / 2 : ℝ) *
            (∑ i : Fin 2, ∑ j : Fin 2, (n i : ℝ) * Adiag i j * (n j : ℝ)) =
          (19 / 5 : ℝ) * (n 0 : ℝ) * (n 1 : ℝ) := by
      simp only [Adiag, QSeries.rankTwoQuadMatrix_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      ring
    have hnn : 0 ≤ (19 / 5 : ℝ) * (n 0 : ℝ) * (n 1 : ℝ) := by positivity
    linarith

/-- The pair $(j, \alpha)$ solves Mizuno's Neumann–Zagier system attached to $(B_1, D_1)$
(Section 5). -/
theorem weight19_B1_nz_reflected :
    IsNeumannZagierSolution 5 2 1 19 2 kanadeJ kanadeAlpha :=
  (isNeumannZagierSolution_iff_exponentSolution 5 2 1 19 2 kanadeJ kanadeAlpha).mpr
    weight19_B1_solution

/-- Effective central charge for the first realization $(B_1, D_1)$:
$\frac{6}{\pi^2}\bigl(19\,\mathrm{L}(j) + \mathrm{L}(\alpha)\bigr) = 12$ (Section 5). -/
theorem weight19_B1_centralCharge :
    effectiveCentralCharge 19 1 kanadeJ kanadeAlpha = 12 := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [effectiveCentralCharge_def, one_mul, weight19_identity]
  field_simp [hpi]
  ring

/-! ### Second Realization $(B_2, D_2)$ (Section 5, `\eqref{eq:D2}`, `\eqref{eq:B2sym}`) -/

/-- Explicit evaluation $B_2 D_2 = \begin{pmatrix} 24 & 57 \\ 57 & 152 \end{pmatrix}$
(`\eqref{eq:B2sym}`). -/
theorem weight19_B2_mul_D2_eq :
    weight19MatrixB₂ * weight19SymmetrizerD₂ = Matrix.of ![![24, 57], ![57, 152]] := by
  rw [weight19MatrixB₂_def, weight19SymmetrizerD₂_def,
    rankTwoExponentMatrix_mul_symmetrizerDiag_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Determinant $\det(B_2 D_2) = 399$ (`\eqref{eq:B2sym}`). -/
theorem weight19_B2_mul_D2_det :
    (weight19MatrixB₂ * weight19SymmetrizerD₂).det = 399 := by
  rw [weight19_B2_mul_D2_eq, Matrix.det_fin_two]
  norm_num

/-- Symmetry of $B_2 D_2$ (`\eqref{eq:B2sym}`). -/
theorem weight19_B2_mul_D2_isSymm :
    (weight19MatrixB₂ * weight19SymmetrizerD₂).IsSymm := by
  rw [weight19MatrixB₂_def, weight19SymmetrizerD₂_def]
  exact rankTwoExponentMatrix_mul_symmetrizerDiag_isSymm 1 8 3 19 8

/-- Hermitian symmetry of the real symmetric matrix $B_2 D_2$ (`\eqref{eq:B2sym}`). -/
theorem weight19_B2_mul_D2_isHermitian :
    (weight19MatrixB₂ * weight19SymmetrizerD₂).IsHermitian :=
  weight19_B2_mul_D2_isSymm

/-- Positive definiteness of $B_2 D_2 = \begin{pmatrix} 24 & 57 \\ 57 & 152 \end{pmatrix}$
(`\eqref{eq:B2sym}`). -/
theorem weight19_B2_mul_D2_posDef :
    (weight19MatrixB₂ * weight19SymmetrizerD₂).PosDef := by
  have hmat :
      weight19MatrixB₂ * weight19SymmetrizerD₂ = QSeries.rankTwoQuadMatrix 12 57 76 := by
    rw [weight19_B2_mul_D2_eq, QSeries.rankTwoQuadMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hmat]
  exact QSeries.rankTwoQuadMatrix_posDef (by norm_num) (by norm_num)

/-- Every real eigenvalue of the symmetric positive-definite matrix $B_2 D_2$ is strictly
positive (`\eqref{eq:B2sym}`). -/
theorem weight19_B2_mul_D2_eigenvalues_pos :
    ∀ i : Fin 2, 0 < weight19_B2_mul_D2_isHermitian.eigenvalues i := by
  have hprod :
      weight19_B2_mul_D2_isHermitian.eigenvalues 0 *
        weight19_B2_mul_D2_isHermitian.eigenvalues 1 = 399 := by
    have hdet := weight19_B2_mul_D2_isHermitian.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at hdet
    simpa [RCLike.ofReal_real_eq_id] using hdet.symm.trans weight19_B2_mul_D2_det
  have hsum :
      weight19_B2_mul_D2_isHermitian.eigenvalues 0 +
        weight19_B2_mul_D2_isHermitian.eigenvalues 1 = 176 := by
    have htr := weight19_B2_mul_D2_isHermitian.trace_eq_sum_eigenvalues
    rw [Fin.sum_univ_two] at htr
    have htr_val : (weight19MatrixB₂ * weight19SymmetrizerD₂).trace = 176 := by
      rw [weight19_B2_mul_D2_eq, Matrix.trace_fin_two]
      norm_num
    simpa [RCLike.ofReal_real_eq_id] using htr.symm.trans htr_val
  have hpos :
      0 < weight19_B2_mul_D2_isHermitian.eigenvalues 0 *
        weight19_B2_mul_D2_isHermitian.eigenvalues 1 := by
    linarith
  rcases mul_pos_iff.mp hpos with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · intro i
    fin_cases i
    · exact h0
    · exact h1
  · linarith

/-- The Nahm series attached to the positive-definite realization $(B_2, D_2)$ with
$J = (3, 19)$ converges for every $q \in (0, 1)$, linear term $B$, and constant shift $C$
(Section 5). -/
theorem weight19_B2_nahmSeries_summable (B : Fin 2 → ℝ) (C : ℝ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (QSeries.nahmTerm (weight19MatrixB₂ * weight19SymmetrizerD₂) B C ![3, 19] q) := by
  have hJ : ∀ i : Fin 2, 0 < (![3, 19] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i <;> norm_num
  exact QSeries.summable_nahmTerm weight19_B2_mul_D2_posDef B C hJ hq0 hq1

/-- Explicit Neumann–Zagier equations for the second realization $(B_2, D_2)$ (Section 5):
$\beta = (1 - \beta)^8 (1 - \alpha)^3$ and $\alpha = (1 - \beta)^{19} (1 - \alpha)^8$. -/
theorem weight19_B2_nz_system :
    kanadeBeta = (1 - kanadeBeta) ^ 8 * (1 - kanadeAlpha) ^ 3 ∧
      kanadeAlpha = (1 - kanadeBeta) ^ 19 * (1 - kanadeAlpha) ^ 8 := by
  simpa only [sub_sub_cancel] using weight19_B2_system

/-- The pair $(\beta, \alpha)$ solves Mizuno's Neumann–Zagier system attached to $(B_2, D_2)$:
$w_0 = (1 - w_0)^8 (1 - w_1)^3$ and $w_1 = (1 - w_0)^{19} (1 - w_1)^8$ (Section 5). -/
theorem weight19_B2_nz_solution :
    IsNeumannZagierSolution 1 8 3 19 8 kanadeBeta kanadeAlpha :=
  (isNeumannZagierSolution_iff_exponentSolution 1 8 3 19 8 kanadeBeta kanadeAlpha).mpr
    weight19_B2_solution

/-- Effective central charge for the second realization $(B_2, D_2)$:
$\frac{6}{\pi^2}\bigl(19\,\mathrm{L}(\beta) + 3\,\mathrm{L}(\alpha)\bigr) = \frac{13}{3}$
(Section 5). -/
theorem weight19_B2_centralCharge :
    effectiveCentralCharge 19 3 kanadeBeta kanadeAlpha = 13 / 3 := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [effectiveCentralCharge_def, weight19_second_identity]
  field_simp [hpi]
  ring

end Papers.arxiv_2603_00836
