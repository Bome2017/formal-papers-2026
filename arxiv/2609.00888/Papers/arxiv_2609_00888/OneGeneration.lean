module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact One-Generation Type-I Seesaw Benchmark

This module formalizes the exact two-by-two one-generation type-I seesaw benchmark under
standard Lean axioms:

- the symmetric Majorana mass matrix, its signed algebraic eigenvalues, its positive Takagi
  masses, its real orthogonal diagonalization, and its complex unitary Takagi diagonalization;
- the small-mixing asymptotic expansions of the light and heavy Majorana masses together with
  the kinetic-improved dimension-five-plus-six mass approximation and explicit remainder bounds;
- the anomalous and normal sterile embedding self-energies, the first-order moment recurrences,
  and the exact active--active anomalous component of the full Euclidean propagator.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open Matrix

/-! ## Mass Matrix, Takagi Masses, and Diagonalization -/

/-- The real symmetric two-by-two one-generation type-I seesaw mass matrix
`![![0, m_D], ![m_D, M]]`. -/
def oneGenMassMatrix (m_D M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, m_D], ![m_D, M]]

@[simp]
theorem oneGenMassMatrix_zero_zero (m_D M : ℝ) : oneGenMassMatrix m_D M 0 0 = 0 := rfl

@[simp]
theorem oneGenMassMatrix_zero_one (m_D M : ℝ) : oneGenMassMatrix m_D M 0 1 = m_D := rfl

@[simp]
theorem oneGenMassMatrix_one_zero (m_D M : ℝ) : oneGenMassMatrix m_D M 1 0 = m_D := rfl

@[simp]
theorem oneGenMassMatrix_one_one (m_D M : ℝ) : oneGenMassMatrix m_D M 1 1 = M := rfl

@[simp]
theorem oneGenMassMatrix_transpose (m_D M : ℝ) :
    (oneGenMassMatrix m_D M)ᵀ = oneGenMassMatrix m_D M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The exact light positive Takagi mass `(√(M^2 + 4 m_D^2) - M) / 2`. -/
def oneGenLightMass (m_D M : ℝ) : ℝ :=
  (Real.sqrt (M ^ 2 + 4 * m_D ^ 2) - M) / 2

/-- The exact heavy positive Takagi mass `(√(M^2 + 4 m_D^2) + M) / 2`. -/
def oneGenHeavyMass (m_D M : ℝ) : ℝ :=
  (Real.sqrt (M ^ 2 + 4 * m_D ^ 2) + M) / 2

/-- The negative signed algebraic eigenvalue `(M - √(M^2 + 4 m_D^2)) / 2`. -/
def oneGenSignedNegEigenvalue (m_D M : ℝ) : ℝ :=
  (M - Real.sqrt (M ^ 2 + 4 * m_D ^ 2)) / 2

private lemma oneGen_sqrt_gt_right {m_D M : ℝ} (hm : 0 < m_D) (hM : 0 < M) :
    M < Real.sqrt (M ^ 2 + 4 * m_D ^ 2) := by
  conv_lhs => rw [← Real.sqrt_sq hM.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg M) (by nlinarith)

theorem oneGenLightMass_pos {m_D M : ℝ} (hm : 0 < m_D) (hM : 0 < M) :
    0 < oneGenLightMass m_D M := by
  unfold oneGenLightMass
  linarith [oneGen_sqrt_gt_right hm hM]

theorem oneGenHeavyMass_pos {m_D M : ℝ} (hm : 0 < m_D) (hM : 0 < M) :
    0 < oneGenHeavyMass m_D M := by
  unfold oneGenHeavyMass
  linarith [oneGen_sqrt_gt_right hm hM]

theorem oneGenSignedNegEigenvalue_neg {m_D M : ℝ} (hm : 0 < m_D) (hM : 0 < M) :
    oneGenSignedNegEigenvalue m_D M < 0 := by
  unfold oneGenSignedNegEigenvalue
  linarith [oneGen_sqrt_gt_right hm hM]

theorem oneGenLightMass_eq_neg_signedNegEigenvalue (m_D M : ℝ) :
    oneGenLightMass m_D M = -oneGenSignedNegEigenvalue m_D M := by
  unfold oneGenLightMass oneGenSignedNegEigenvalue
  ring

theorem oneGenLightMass_mul_heavyMass (m_D M : ℝ) :
    oneGenLightMass m_D M * oneGenHeavyMass m_D M = m_D ^ 2 := by
  unfold oneGenLightMass oneGenHeavyMass
  have hnonneg : 0 ≤ M ^ 2 + 4 * m_D ^ 2 := by positivity
  have hsq : Real.sqrt (M ^ 2 + 4 * m_D ^ 2) ^ 2 = M ^ 2 + 4 * m_D ^ 2 :=
    Real.sq_sqrt hnonneg
  calc
    (Real.sqrt (M ^ 2 + 4 * m_D ^ 2) - M) / 2 *
        ((Real.sqrt (M ^ 2 + 4 * m_D ^ 2) + M) / 2)
      = (Real.sqrt (M ^ 2 + 4 * m_D ^ 2) ^ 2 - M ^ 2) / 4 := by ring
    _ = ((M ^ 2 + 4 * m_D ^ 2) - M ^ 2) / 4 := by rw [hsq]
    _ = m_D ^ 2 := by ring

theorem oneGenHeavyMass_sub_lightMass (m_D M : ℝ) :
    oneGenHeavyMass m_D M - oneGenLightMass m_D M = M := by
  unfold oneGenHeavyMass oneGenLightMass
  ring

theorem oneGenLightMass_sq_add_mul (m_D M : ℝ) :
    oneGenLightMass m_D M ^ 2 + M * oneGenLightMass m_D M = m_D ^ 2 := by
  have hprod := oneGenLightMass_mul_heavyMass m_D M
  have hdiff := oneGenHeavyMass_sub_lightMass m_D M
  linear_combination hprod - oneGenLightMass m_D M * hdiff

theorem oneGenHeavyMass_sq_sub_mul (m_D M : ℝ) :
    oneGenHeavyMass m_D M ^ 2 - M * oneGenHeavyMass m_D M = m_D ^ 2 := by
  have hprod := oneGenLightMass_mul_heavyMass m_D M
  have hdiff := oneGenHeavyMass_sub_lightMass m_D M
  linear_combination hprod + oneGenHeavyMass m_D M * hdiff

/-- Explicit real orthogonal matrix diagonalizing `oneGenMassMatrix m_D M` to its signed
algebraic eigenvalues `(λ_-, λ_+)`. -/
def oneGenOrthogonalMatrix (m_D M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let h := oneGenHeavyMass m_D M
  let n := Real.sqrt (h ^ 2 + m_D ^ 2)
  n⁻¹ • Matrix.of ![![h, m_D], ![-m_D, h]]

private lemma oneGenNormSq_pos {m_D M : ℝ} (hm : 0 < m_D) :
    0 < oneGenHeavyMass m_D M ^ 2 + m_D ^ 2 := by
  positivity

theorem oneGenOrthogonalMatrix_transpose_mul_self {m_D M : ℝ} (hm : 0 < m_D) :
    (oneGenOrthogonalMatrix m_D M)ᵀ * oneGenOrthogonalMatrix m_D M = 1 := by
  have hpos := oneGenNormSq_pos (M := M) hm
  have hnsq : Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 =
      oneGenHeavyMass m_D M ^ 2 + m_D ^ 2 := Real.sq_sqrt hpos.le
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Matrix.one_apply_eq]
    calc
      _ = (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) /
            Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hnsq]; exact div_self hpos.ne'
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Matrix.one_apply_eq]
    calc
      _ = (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) /
            Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hnsq]; exact div_self hpos.ne'

theorem oneGenOrthogonalMatrix_mul_transpose_self {m_D M : ℝ} (hm : 0 < m_D) :
    oneGenOrthogonalMatrix m_D M * (oneGenOrthogonalMatrix m_D M)ᵀ = 1 :=
  mul_eq_one_comm.mp (oneGenOrthogonalMatrix_transpose_mul_self hm)

theorem oneGenOrthogonalMatrix_diag {m_D M : ℝ} (hm : 0 < m_D) :
    (oneGenOrthogonalMatrix m_D M)ᵀ * oneGenMassMatrix m_D M * oneGenOrthogonalMatrix m_D M =
      Matrix.diagonal ![oneGenSignedNegEigenvalue m_D M, oneGenHeavyMass m_D M] := by
  have hpos := oneGenNormSq_pos (M := M) hm
  have hnsq : Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 =
      oneGenHeavyMass m_D M ^ 2 + m_D ^ 2 := Real.sq_sqrt hpos.le
  have hquad := oneGenHeavyMass_sq_sub_mul m_D M
  have hneg : oneGenSignedNegEigenvalue m_D M = M - oneGenHeavyMass m_D M := by
    have h1 := oneGenLightMass_eq_neg_signedNegEigenvalue m_D M
    have h2 := oneGenHeavyMass_sub_lightMass m_D M
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, oneGenMassMatrix, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.diagonal_apply_eq]
    rw [hneg]
    have hnum : (oneGenHeavyMass m_D M * 0 + -m_D * m_D) * oneGenHeavyMass m_D M +
        (oneGenHeavyMass m_D M * m_D + -m_D * M) * (-m_D) =
        (M - oneGenHeavyMass m_D M) * (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) := by
      linear_combination oneGenHeavyMass m_D M * hquad
    calc
      _ = ((oneGenHeavyMass m_D M * 0 + -m_D * m_D) * oneGenHeavyMass m_D M +
            (oneGenHeavyMass m_D M * m_D + -m_D * M) * (-m_D)) /
            Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 := by ring
      _ = ((M - oneGenHeavyMass m_D M) * (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2)) /
            (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) := by rw [hnum, hnsq]
      _ = M - oneGenHeavyMass m_D M := mul_div_cancel_right₀ _ hpos.ne'
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, oneGenMassMatrix, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true]
    have hnum : (oneGenHeavyMass m_D M * 0 + -m_D * m_D) * m_D +
        (oneGenHeavyMass m_D M * m_D + -m_D * M) * oneGenHeavyMass m_D M = 0 := by
      linear_combination m_D * hquad
    calc
      _ = ((oneGenHeavyMass m_D M * 0 + -m_D * m_D) * m_D +
            (oneGenHeavyMass m_D M * m_D + -m_D * M) * oneGenHeavyMass m_D M) /
            Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 := by ring
      _ = 0 := by rw [hnum]; simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, oneGenMassMatrix, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero, not_false_eq_true]
    have hnum : (m_D * 0 + oneGenHeavyMass m_D M * m_D) * oneGenHeavyMass m_D M +
        (m_D * m_D + oneGenHeavyMass m_D M * M) * (-m_D) = 0 := by
      linear_combination m_D * hquad
    calc
      _ = ((m_D * 0 + oneGenHeavyMass m_D M * m_D) * oneGenHeavyMass m_D M +
            (m_D * m_D + oneGenHeavyMass m_D M * M) * (-m_D)) /
            Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 := by ring
      _ = 0 := by rw [hnum]; simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, oneGenOrthogonalMatrix, oneGenMassMatrix, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.diagonal_apply_eq]
    have hnum : (m_D * 0 + oneGenHeavyMass m_D M * m_D) * m_D +
        (m_D * m_D + oneGenHeavyMass m_D M * M) * oneGenHeavyMass m_D M =
        oneGenHeavyMass m_D M * (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) := by
      linear_combination -oneGenHeavyMass m_D M * hquad
    calc
      _ = ((m_D * 0 + oneGenHeavyMass m_D M * m_D) * m_D +
            (m_D * m_D + oneGenHeavyMass m_D M * M) * oneGenHeavyMass m_D M) /
            Real.sqrt (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) ^ 2 := by ring
      _ = (oneGenHeavyMass m_D M * (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2)) /
            (oneGenHeavyMass m_D M ^ 2 + m_D ^ 2) := by rw [hnum, hnsq]
      _ = oneGenHeavyMass m_D M := mul_div_cancel_right₀ _ hpos.ne'

/-- Complex unitary Takagi matrix obtained from `oneGenOrthogonalMatrix` via a phase rotation
`diag(i, 1)` on the negative-eigenvalue state. -/
def oneGenTakagiMatrix (m_D M : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (oneGenOrthogonalMatrix m_D M).map Complex.ofReal * Matrix.diagonal ![Complex.I, 1]

private lemma oneGenOrthogonalMap_mem_unitaryGroup {m_D M : ℝ} (hm : 0 < m_D) :
    (oneGenOrthogonalMatrix m_D M).map Complex.ofReal ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have horth := oneGenOrthogonalMatrix_mul_transpose_self (M := M) hm
  ext i j
  have hij := congr_arg Complex.ofReal (congr_fun (congr_fun horth i) j)
  simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_zero, Matrix.one_apply, apply_ite Complex.ofReal] using hij

private lemma diagI1_mem_unitaryGroup :
    (Matrix.diagonal ![Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem oneGenTakagiMatrix_mem_unitaryGroup {m_D M : ℝ} (hm : 0 < m_D) :
    oneGenTakagiMatrix m_D M ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (oneGenOrthogonalMap_mem_unitaryGroup hm) diagI1_mem_unitaryGroup

theorem oneGenTakagiMatrix_diag {m_D M : ℝ} (hm : 0 < m_D) :
    (oneGenTakagiMatrix m_D M)ᵀ * (oneGenMassMatrix m_D M).map Complex.ofReal *
        oneGenTakagiMatrix m_D M =
      Matrix.diagonal ![(oneGenLightMass m_D M : ℂ), (oneGenHeavyMass m_D M : ℂ)] := by
  have hdiag : ((oneGenOrthogonalMatrix m_D M).map Complex.ofReal)ᵀ *
      (oneGenMassMatrix m_D M).map Complex.ofReal *
      (oneGenOrthogonalMatrix m_D M).map Complex.ofReal =
      Matrix.diagonal ![(oneGenSignedNegEigenvalue m_D M : ℂ),
        (oneGenHeavyMass m_D M : ℂ)] := by
    have hreal := oneGenOrthogonalMatrix_diag (M := M) hm
    ext i j
    have hij := congr_arg Complex.ofReal (congr_fun (congr_fun hreal i) j)
    fin_cases i <;> fin_cases j <;>
      simpa only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_two,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using hij
  have hcalc : (oneGenTakagiMatrix m_D M)ᵀ * (oneGenMassMatrix m_D M).map Complex.ofReal *
      oneGenTakagiMatrix m_D M =
      (Matrix.diagonal ![Complex.I, 1])ᵀ *
        (((oneGenOrthogonalMatrix m_D M).map Complex.ofReal)ᵀ *
          (oneGenMassMatrix m_D M).map Complex.ofReal *
          (oneGenOrthogonalMatrix m_D M).map Complex.ofReal) *
        Matrix.diagonal ![Complex.I, 1] := by
    simp only [oneGenTakagiMatrix, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hcalc, hdiag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      oneGenLightMass_eq_neg_signedNegEigenvalue, Complex.ofReal_neg]
  calc
    Complex.I * (oneGenSignedNegEigenvalue m_D M : ℂ) * Complex.I
      = (Complex.I * Complex.I) * (oneGenSignedNegEigenvalue m_D M : ℂ) := by ring
    _ = -(oneGenSignedNegEigenvalue m_D M : ℂ) := by rw [Complex.I_mul_I]; ring

/-! ## Asymptotic Expansions and Kinetic-Improved `d = 5 + 6` Mass -/

/-- The kinetic-improved dimension-five-plus-six light mass approximation
`(m_D^2 / M) / (1 + m_D^2 / M^2)`. -/
def oneGenKinImproved (m_D M : ℝ) : ℝ :=
  (m_D ^ 2 / M) / (1 + m_D ^ 2 / M ^ 2)

theorem oneGenKinImproved_series {m_D M : ℝ} (hM : 0 < M) :
    let r := m_D / M
    oneGenKinImproved m_D M - M * (r ^ 2 - r ^ 4 + r ^ 6) = -(M * r ^ 8) / (1 + r ^ 2) := by
  dsimp only
  have hM0 : M ≠ 0 := hM.ne'
  have hden : 1 + (m_D / M) ^ 2 ≠ 0 := by positivity
  unfold oneGenKinImproved
  have hrew : m_D ^ 2 / M ^ 2 = (m_D / M) ^ 2 := by ring
  have hnum : m_D ^ 2 / M = M * (m_D / M) ^ 2 := by field_simp
  rw [hrew, hnum]
  field_simp [hden]
  ring

private lemma oneGenLightMass_unit_form {m_D M : ℝ} (hM : 0 < M) :
    oneGenLightMass m_D M = M * ((Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2) := by
  unfold oneGenLightMass
  have hM0 : M ≠ 0 := hM.ne'
  have hsq : M ^ 2 + 4 * m_D ^ 2 = M ^ 2 * (1 + 4 * (m_D / M) ^ 2) := by
    field_simp
  rw [hsq, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  ring

private lemma oneGenHeavyMass_unit_form {m_D M : ℝ} (hM : 0 < M) :
    oneGenHeavyMass m_D M = M * ((Real.sqrt (1 + 4 * (m_D / M) ^ 2) + 1) / 2) := by
  unfold oneGenHeavyMass
  have hM0 : M ≠ 0 := hM.ne'
  have hsq : M ^ 2 + 4 * m_D ^ 2 = M ^ 2 * (1 + 4 * (m_D / M) ^ 2) := by
    field_simp
  rw [hsq, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  ring

private lemma sqrt_one_add_four_x_ge_one {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.sqrt (1 + 4 * x) := by
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma sqrt_one_add_four_x_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + 4 * x) ≤ 1 + 2 * x := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + 2 * x)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma light_series_x_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (Real.sqrt (1 + 4 * x) - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4) ∧
      (x ≤ 1 / 2 →
        (Real.sqrt (1 + 4 * x) - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4) ≤ 14 * x ^ 5) ∧
      (1 / 2 < x →
        (Real.sqrt (1 + 4 * x) - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4) ≤ 14 * x ^ 5) := by
  set s := Real.sqrt (1 + 4 * x)
  have hs1 : 1 ≤ s := sqrt_one_add_four_x_ge_one hx
  have hs2 : s ≤ 1 + 2 * x := sqrt_one_add_four_x_le hx
  have hssq : s ^ 2 = 1 + 4 * x := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hxhalf : x ≤ 1 / 2
    · set p := 1 + 2 * x - 2 * x ^ 2 + 4 * x ^ 3 - 10 * x ^ 4
      have hp : 7 / 8 ≤ p := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hx3 : 0 ≤ x ^ 3 := by positivity
        have hx4 : x ^ 4 ≤ (1 / 2) ^ 3 * x := by nlinarith
        nlinarith
      have hdiff_id : (s - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4) =
          (s ^ 2 - p ^ 2) / (2 * (s + p)) := by
        have hne : 2 * (s + p) ≠ 0 := by linarith
        field_simp [hne]
        dsimp only [p]
        ring
      have hnum_id : s ^ 2 - p ^ 2 =
          4 * x ^ 5 * (14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3) := by
        rw [hssq]
        dsimp only [p]
        ring
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hx3 : 0 ≤ x ^ 3 := by positivity
      have hpoly_lo : 0 ≤ 14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3 := by nlinarith
      rw [hdiff_id, hnum_id]
      exact div_nonneg (mul_nonneg (by positivity) hpoly_lo) (by linarith)
    · push Not at hxhalf
      have hx2 : 1 / 4 < x ^ 2 := by nlinarith
      have hx3 : 1 / 8 < x ^ 3 := by nlinarith
      have hx4 : 1 / 16 < x ^ 4 := by nlinarith
      nlinarith
  · intro hxhalf
    set p := 1 + 2 * x - 2 * x ^ 2 + 4 * x ^ 3 - 10 * x ^ 4
    have hdiff_id : (s - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4) =
        (s ^ 2 - p ^ 2) / (2 * (s + p)) := by
      have hp : 7 / 8 ≤ p := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hx3 : 0 ≤ x ^ 3 := by positivity
        have hx4 : x ^ 4 ≤ (1 / 2) ^ 3 * x := by nlinarith
        nlinarith
      have hne : 2 * (s + p) ≠ 0 := by linarith
      field_simp [hne]
      dsimp only [p]
      ring
    have hnum_id : s ^ 2 - p ^ 2 =
        4 * x ^ 5 * (14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3) := by
      rw [hssq]
      dsimp only [p]
      ring
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3 : 0 ≤ x ^ 3 := by positivity
    have hx5 : 0 ≤ x ^ 5 := by positivity
    by_cases hxquarter : x ≤ 1 / 4
    · have hp1 : 1 ≤ p := by
        have hx4 : x ^ 4 ≤ (1 / 4) ^ 3 * x := by nlinarith
        nlinarith
      have hden_pos : 0 < 2 * (s + p) := by linarith
      have hpoly_hi : 14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3 ≤ 14 := by nlinarith
      have hnum_hi : 4 * x ^ 5 * (14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3) ≤ 4 * x ^ 5 * 14 :=
        mul_le_mul_of_nonneg_left hpoly_hi (by positivity)
      have hden_mul : 14 * x ^ 5 * 4 ≤ 14 * x ^ 5 * (2 * (s + p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hdiff_id, hnum_id, div_le_iff₀ hden_pos]
      linarith
    · push Not at hxquarter
      have hp : 7 / 8 ≤ p := by
        have hx4 : x ^ 4 ≤ (1 / 2) ^ 3 * x := by nlinarith
        nlinarith
      have hden_pos : 0 < 2 * (s + p) := by linarith
      have hpoly_hi : 14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3 ≤ 13 := by nlinarith
      have hnum_hi : 4 * x ^ 5 * (14 - 14 * x + 20 * x ^ 2 - 25 * x ^ 3) ≤ 4 * x ^ 5 * 13 :=
        mul_le_mul_of_nonneg_left hpoly_hi (by positivity)
      have hden_mul : 14 * x ^ 5 * (15 / 4) ≤ 14 * x ^ 5 * (2 * (s + p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hdiff_id, hnum_id, div_le_iff₀ hden_pos]
      linarith
  · intro hxhalf
    have hx2 : 1 / 4 < x ^ 2 := by nlinarith
    have hx3 : 1 / 8 < x ^ 3 := by nlinarith
    have hx4 : 1 / 16 < x ^ 4 := by nlinarith
    have hx5 : 0 < x ^ 5 := by positivity
    nlinarith

theorem oneGenLightMass_series_bound {m_D M : ℝ} (hm : 0 ≤ m_D) (hM : 0 < M) :
    let r := m_D / M
    |oneGenLightMass m_D M - M * (r ^ 2 - r ^ 4 + 2 * r ^ 6 - 5 * r ^ 8)| ≤
      14 * M * r ^ 10 := by
  dsimp only
  have hr : 0 ≤ m_D / M := div_nonneg hm hM.le
  have hunit :
      |(Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
        ((m_D / M) ^ 2 - (m_D / M) ^ 4 + 2 * (m_D / M) ^ 6 - 5 * (m_D / M) ^ 8)| ≤
      14 * (m_D / M) ^ 10 := by
    have ⟨hlo, hhi1, hhi2⟩ := light_series_x_bound (sq_nonneg (m_D / M))
    have hhi : (Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
        ((m_D / M) ^ 2 - (m_D / M) ^ 4 + 2 * (m_D / M) ^ 6 - 5 * (m_D / M) ^ 8) ≤
        14 * (m_D / M) ^ 10 := by
      have hp4 : (m_D / M) ^ 4 = ((m_D / M) ^ 2) ^ 2 := by ring
      have hp6 : (m_D / M) ^ 6 = ((m_D / M) ^ 2) ^ 3 := by ring
      have hp8 : (m_D / M) ^ 8 = ((m_D / M) ^ 2) ^ 4 := by ring
      have hp10 : (m_D / M) ^ 10 = ((m_D / M) ^ 2) ^ 5 := by ring
      rw [hp4, hp6, hp8, hp10]
      by_cases h : (m_D / M) ^ 2 ≤ 1 / 2
      · exact hhi1 h
      · exact hhi2 (not_le.mp h)
    have hlo' : -(14 * (m_D / M) ^ 10) ≤
        (Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
          ((m_D / M) ^ 2 - (m_D / M) ^ 4 + 2 * (m_D / M) ^ 6 - 5 * (m_D / M) ^ 8) := by
      have hp4 : (m_D / M) ^ 4 = ((m_D / M) ^ 2) ^ 2 := by ring
      have hp6 : (m_D / M) ^ 6 = ((m_D / M) ^ 2) ^ 3 := by ring
      have hp8 : (m_D / M) ^ 8 = ((m_D / M) ^ 2) ^ 4 := by ring
      rw [hp4, hp6, hp8]
      have h10 : 0 ≤ 14 * (m_D / M) ^ 10 := by positivity
      linarith
    exact abs_le.mpr ⟨hlo', hhi⟩
  rw [oneGenLightMass_unit_form hM, ← mul_sub, abs_mul, abs_of_pos hM]
  calc
    M * |(Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
        ((m_D / M) ^ 2 - (m_D / M) ^ 4 + 2 * (m_D / M) ^ 6 - 5 * (m_D / M) ^ 8)|
      ≤ M * (14 * (m_D / M) ^ 10) := mul_le_mul_of_nonneg_left hunit hM.le
    _ = 14 * M * (m_D / M) ^ 10 := by ring

private lemma heavy_series_x_bound {x : ℝ} (hx : 0 ≤ x) :
    |(Real.sqrt (1 + 4 * x) + 1) / 2 - (1 + x - x ^ 2 + 2 * x ^ 3)| ≤ 5 * x ^ 4 := by
  set s := Real.sqrt (1 + 4 * x)
  have hs1 : 1 ≤ s := sqrt_one_add_four_x_ge_one hx
  have hs2 : s ≤ 1 + 2 * x := sqrt_one_add_four_x_le hx
  have hssq : s ^ 2 = 1 + 4 * x := Real.sq_sqrt (by linarith)
  by_cases hxone : x ≤ 1
  · set p := 1 + 2 * x - 2 * x ^ 2 + 4 * x ^ 3
    have hp : 1 ≤ p := by
      have hx3 : 0 ≤ x ^ 3 := by positivity
      nlinarith
    have hdiff_id : (s + 1) / 2 - (1 + x - x ^ 2 + 2 * x ^ 3) =
        (s ^ 2 - p ^ 2) / (2 * (s + p)) := by
      have hne : 2 * (s + p) ≠ 0 := by linarith
      field_simp [hne]
      dsimp only [p]
      ring
    have hnum_id : s ^ 2 - p ^ 2 = 4 * x ^ 4 * (-5 + 4 * x - 4 * x ^ 2) := by
      rw [hssq]
      dsimp only [p]
      ring
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hquad_lo : -5 ≤ -5 + 4 * x - 4 * x ^ 2 := by nlinarith
    have hquad_hi : -5 + 4 * x - 4 * x ^ 2 ≤ 0 := by nlinarith
    have hnum_lo : 4 * x ^ 4 * (-5) ≤ 4 * x ^ 4 * (-5 + 4 * x - 4 * x ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_lo (by positivity)
    have hnum_nonpos : 4 * x ^ 4 * (-5 + 4 * x - 4 * x ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad_hi
    rw [hdiff_id, hnum_id, abs_le]
    have hden_pos : 0 < 2 * (s + p) := by linarith
    constructor
    · rw [le_div_iff₀ hden_pos]
      nlinarith
    · rw [div_le_iff₀ hden_pos]
      nlinarith
  · push Not at hxone
    have hx2 : 1 < x ^ 2 := by nlinarith
    have hx3 : x ^ 2 < x ^ 3 := by nlinarith
    have hx4 : x ^ 3 < x ^ 4 := by nlinarith
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

theorem oneGenHeavyMass_series_bound {m_D M : ℝ} (hm : 0 ≤ m_D) (hM : 0 < M) :
    let r := m_D / M
    |oneGenHeavyMass m_D M - M * (1 + r ^ 2 - r ^ 4 + 2 * r ^ 6)| ≤ 5 * M * r ^ 8 := by
  dsimp only
  have hr : 0 ≤ m_D / M := div_nonneg hm hM.le
  have hunit :
      |(Real.sqrt (1 + 4 * (m_D / M) ^ 2) + 1) / 2 -
        (1 + (m_D / M) ^ 2 - (m_D / M) ^ 4 + 2 * (m_D / M) ^ 6)| ≤
      5 * (m_D / M) ^ 8 := by
    have h := heavy_series_x_bound (sq_nonneg (m_D / M))
    have hp4 : (m_D / M) ^ 4 = ((m_D / M) ^ 2) ^ 2 := by ring
    have hp6 : (m_D / M) ^ 6 = ((m_D / M) ^ 2) ^ 3 := by ring
    have hp8 : (m_D / M) ^ 8 = ((m_D / M) ^ 2) ^ 4 := by ring
    simpa only [hp4, hp6, hp8] using h
  rw [oneGenHeavyMass_unit_form hM, ← mul_sub, abs_mul, abs_of_pos hM]
  calc
    M * |(Real.sqrt (1 + 4 * (m_D / M) ^ 2) + 1) / 2 -
        (1 + (m_D / M) ^ 2 - (m_D / M) ^ 4 + 2 * (m_D / M) ^ 6)|
      ≤ M * (5 * (m_D / M) ^ 8) := mul_le_mul_of_nonneg_left hunit hM.le
    _ = 5 * M * (m_D / M) ^ 8 := by ring

private lemma light_sub_kinImproved_x_bound {x : ℝ} (hx : 0 ≤ x) :
    |(Real.sqrt (1 + 4 * x) - 1) / 2 - x / (1 + x) - x ^ 3| ≤ 6 * x ^ 4 := by
  set s := Real.sqrt (1 + 4 * x)
  have hs1 : 1 ≤ s := sqrt_one_add_four_x_ge_one hx
  have hs2 : s ≤ 1 + 2 * x := sqrt_one_add_four_x_le hx
  have h1x : 0 < 1 + x := by linarith
  by_cases hxhalf : x ≤ 1 / 2
  · have ⟨hlow8, hhigh8_fn, _⟩ := light_series_x_bound hx
    have hhigh8 : (s - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4) ≤ 14 * x ^ 5 :=
      hhigh8_fn hxhalf
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hx5_bound : 14 * x ^ 5 ≤ 7 * x ^ 4 := by nlinarith
    have hsplit : (s - 1) / 2 - x / (1 + x) - x ^ 3 =
        ((s - 1) / 2 - (x - x ^ 2 + 2 * x ^ 3 - 5 * x ^ 4)) +
          (x ^ 4 / (1 + x) - 5 * x ^ 4) := by
      have hne : 1 + x ≠ 0 := h1x.ne'
      field_simp [hne]
      ring
    have hfrac_hi : x ^ 4 / (1 + x) ≤ x ^ 4 := div_le_self hx4 (by linarith)
    have hfrac_lo : 0 ≤ x ^ 4 / (1 + x) := div_nonneg hx4 h1x.le
    rw [hsplit]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hxhalf
    have hfrac_hi : x / (1 + x) ≤ x := div_le_self hx (by linarith)
    have hfrac_lo : 0 ≤ x / (1 + x) := div_nonneg hx h1x.le
    rw [abs_le]
    constructor
    · by_cases hxone : x ≤ 1
      · have hs_lo : 1 + 2 * x - 2 * x ^ 2 ≤ s := by
          have hnonneg : 0 ≤ 1 + 2 * x - 2 * x ^ 2 := by nlinarith
          have hsq_le : (1 + 2 * x - 2 * x ^ 2) ^ 2 ≤ 1 + 4 * x := by
            have hid : (1 + 2 * x - 2 * x ^ 2) ^ 2 =
                (1 + 4 * x) - 4 * x ^ 3 * (2 - x) := by ring
            have hterm : 0 ≤ 4 * x ^ 3 * (2 - x) :=
              mul_nonneg (by positivity) (by linarith)
            linarith
          rw [← Real.sqrt_sq hnonneg]
          exact Real.sqrt_le_sqrt hsq_le
        have hx2 : 1 / 4 < x ^ 2 := by nlinarith
        have hx3 : 1 / 8 < x ^ 3 := by nlinarith
        nlinarith
      · push Not at hxone
        have hx2 : 1 < x ^ 2 := by nlinarith
        have hx3 : x ^ 2 < x ^ 3 := by nlinarith
        have hx4 : x ^ 3 < x ^ 4 := by nlinarith
        nlinarith
    · by_cases hxone : x ≤ 1
      · have hx2 : 1 / 4 < x ^ 2 := by nlinarith
        have hx3 : 1 / 8 < x ^ 3 := by nlinarith
        nlinarith
      · push Not at hxone
        have hx2 : 1 < x ^ 2 := by nlinarith
        have hx3 : x ^ 2 < x ^ 3 := by nlinarith
        nlinarith

theorem oneGenLightMass_sub_kinImproved {m_D M : ℝ} (hm : 0 ≤ m_D) (hM : 0 < M) :
    let r := m_D / M
    |oneGenLightMass m_D M - oneGenKinImproved m_D M - M * r ^ 6| ≤ 6 * M * r ^ 8 := by
  dsimp only
  have hr : 0 ≤ m_D / M := div_nonneg hm hM.le
  have hM0 : M ≠ 0 := hM.ne'
  have hkin : oneGenKinImproved m_D M = M * ((m_D / M) ^ 2 / (1 + (m_D / M) ^ 2)) := by
    unfold oneGenKinImproved
    have hrew : m_D ^ 2 / M ^ 2 = (m_D / M) ^ 2 := by ring
    have hnum : m_D ^ 2 / M = M * (m_D / M) ^ 2 := by field_simp
    rw [hrew, hnum]
    ring
  have hunit :
      |(Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
        (m_D / M) ^ 2 / (1 + (m_D / M) ^ 2) - (m_D / M) ^ 6| ≤
      6 * (m_D / M) ^ 8 := by
    have h := light_sub_kinImproved_x_bound (sq_nonneg (m_D / M))
    have hp6 : (m_D / M) ^ 6 = ((m_D / M) ^ 2) ^ 3 := by ring
    have hp8 : (m_D / M) ^ 8 = ((m_D / M) ^ 2) ^ 4 := by ring
    simpa only [hp6, hp8] using h
  rw [oneGenLightMass_unit_form hM, hkin]
  have hfactor : M * ((Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2) -
      M * ((m_D / M) ^ 2 / (1 + (m_D / M) ^ 2)) - M * (m_D / M) ^ 6 =
      M * ((Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
        (m_D / M) ^ 2 / (1 + (m_D / M) ^ 2) - (m_D / M) ^ 6) := by ring
  rw [hfactor, abs_mul, abs_of_pos hM]
  calc
    M * |(Real.sqrt (1 + 4 * (m_D / M) ^ 2) - 1) / 2 -
        (m_D / M) ^ 2 / (1 + (m_D / M) ^ 2) - (m_D / M) ^ 6|
      ≤ M * (6 * (m_D / M) ^ 8) := mul_le_mul_of_nonneg_left hunit hM.le
    _ = 6 * M * (m_D / M) ^ 8 := by ring

/-! ## Embedding Self-Energies, Moments, and Full Active Propagator -/

/-- The one-generation anomalous sterile embedding self-energy `-m_D^2 M / (Q^2 + M^2)`. -/
def oneGenAnomalousSelfEnergy (m_D M Qsq : ℝ) : ℝ :=
  -(m_D ^ 2 * M / (Qsq + M ^ 2))

/-- The scalar factor `m_D^2 / (Q^2 + M^2)` of the one-generation normal embedding
self-energy. -/
def oneGenNormalSelfEnergyFactor (m_D M Qsq : ℝ) : ℝ :=
  m_D ^ 2 / (Qsq + M ^ 2)

@[simp]
theorem oneGenAnomalousSelfEnergy_zero {m_D M : ℝ} (hM : M ≠ 0) :
    oneGenAnomalousSelfEnergy m_D M 0 = -(m_D ^ 2 / M) := by
  unfold oneGenAnomalousSelfEnergy
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp [hM, hM2]
  ring

/-- The `n`-th one-generation anomalous moment `y^2 / M^(2n + 1)`. -/
def oneGenMomentA (y M : ℂ) (n : ℕ) : ℂ :=
  y ^ 2 / M ^ (2 * n + 1)

/-- The `n`-th one-generation normal moment `‖y‖^2 / M^(2n + 2)`. -/
def oneGenMomentB (y : ℂ) (M : ℝ) (n : ℕ) : ℝ :=
  Complex.normSq y / M ^ (2 * n + 2)

theorem oneGenMomentA_succ (y M : ℂ) (n : ℕ) :
    oneGenMomentA y M (n + 1) = M⁻¹ ^ 2 * oneGenMomentA y M n := by
  unfold oneGenMomentA
  have hexp : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  rw [hexp, pow_add, pow_two]
  ring

theorem oneGenMomentB_succ (y : ℂ) (M : ℝ) (n : ℕ) :
    oneGenMomentB y M (n + 1) = M⁻¹ ^ 2 * oneGenMomentB y M n := by
  unfold oneGenMomentB
  have hexp : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
  rw [hexp, pow_add, pow_two]
  ring

/-- The active--active anomalous entry `[M (Q^2 I + M^2)^(-1)]_{0,0}` of the full
two-by-two Euclidean propagator equals `-m_D^2 M / ((Q^2 + m_ℓ^2)(Q^2 + m_h^2))`. -/
theorem oneGen_full_propagator_apply₁₁ {m_D M Qsq : ℝ} (hm : 0 < m_D) (hQ : 0 ≤ Qsq) :
    ((oneGenMassMatrix m_D M) *
        ((Qsq : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (oneGenMassMatrix m_D M) ^ 2)⁻¹) 0 0 =
      -(m_D ^ 2 * M /
        ((Qsq + (oneGenLightMass m_D M) ^ 2) * (Qsq + (oneGenHeavyMass m_D M) ^ 2))) := by
  set mℓ := oneGenLightMass m_D M
  set mh := oneGenHeavyMass m_D M
  have hprod : mℓ * mh = m_D ^ 2 := oneGenLightMass_mul_heavyMass m_D M
  have hdiff : mh - mℓ = M := oneGenHeavyMass_sub_lightMass m_D M
  have hmℓ_ne : mℓ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    nlinarith
  have hmh_ne : mh ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    nlinarith
  have hmℓ_sq : 0 < mℓ ^ 2 := sq_pos_of_ne_zero hmℓ_ne
  have hmh_sq : 0 < mh ^ 2 := sq_pos_of_ne_zero hmh_ne
  have hdet_pos : 0 < (Qsq + mℓ ^ 2) * (Qsq + mh ^ 2) :=
    mul_pos (by linarith) (by linarith)
  set det := (Qsq + mℓ ^ 2) * (Qsq + mh ^ 2)
  have hdet_eq : det = (Qsq + m_D ^ 2) * (Qsq + m_D ^ 2 + M ^ 2) - (m_D * M) ^ 2 := by
    have hsumsq : mℓ ^ 2 + mh ^ 2 = 2 * m_D ^ 2 + M ^ 2 := by
      linear_combination (mh - mℓ + M) * hdiff + 2 * hprod
    have hprodsq : mℓ ^ 2 * mh ^ 2 = m_D ^ 4 := by
      calc
        mℓ ^ 2 * mh ^ 2 = (mℓ * mh) ^ 2 := by ring
        _ = (m_D ^ 2) ^ 2 := by rw [hprod]
        _ = m_D ^ 4 := by ring
    calc
      det = Qsq ^ 2 + (mℓ ^ 2 + mh ^ 2) * Qsq + mℓ ^ 2 * mh ^ 2 := by
        dsimp only [det]; ring
      _ = Qsq ^ 2 + (2 * m_D ^ 2 + M ^ 2) * Qsq + m_D ^ 4 := by
        rw [hsumsq, hprodsq]
      _ = (Qsq + m_D ^ 2) * (Qsq + m_D ^ 2 + M ^ 2) - (m_D * M) ^ 2 := by ring
  set K := (Qsq : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (oneGenMassMatrix m_D M) ^ 2
  set adj : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Qsq + m_D ^ 2 + M ^ 2, -(m_D * M)], ![-(m_D * M), Qsq + m_D ^ 2]]
  have hK_adj : K * adj = det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, K, adj, oneGenMassMatrix, sq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
        smul_eq_mul]
      rw [hdet_eq]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, K, adj, oneGenMassMatrix, sq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
        smul_eq_mul]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, K, adj, oneGenMassMatrix, sq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
        smul_eq_mul]
      ring
    · simp only [Fin.mk_one, Fin.isValue, K, adj, oneGenMassMatrix, sq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
        smul_eq_mul]
      rw [hdet_eq]; ring
  have hK_inv : K⁻¹ = det⁻¹ • adj := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hK_adj, smul_smul, inv_mul_cancel₀ hdet_pos.ne', one_smul]
  rw [hK_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hentry : (oneGenMassMatrix m_D M * adj) 0 0 = -(m_D ^ 2 * M) := by
    simp only [oneGenMassMatrix, adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hentry]
  ring

end Papers.arxiv_2609_00888
