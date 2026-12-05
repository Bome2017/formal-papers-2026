module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "Notes on some
   inequalities, resulting uncertainty relations and correlations", arXiv:2604.12410 (v3),
   https://arxiv.org/abs/2604.12410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12410.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies in `arXiv:2604.12410v3`

This module formalizes genuine-carrier counterexamples and sharp repairs for the mathematical
discrepancies identified in `urba-16-06-2025-1c4.tex`
(`arXiv:2604.12410v3`):

1. **Section 2, Eq. (`\label{J3b}`, line 251)**: The text prints
   $\|\psi_1\|^2 + \|\psi_1\|^2 \ge \frac{1}{2}\|\psi_1 + \psi_2\|^2$ instead of
   $\|\psi_1\|^2 + \|\psi_2\|^2 \ge \frac{1}{2}\|\psi_1 + \psi_2\|^2$.
2. **Section 3, Eq. (`\label{Lu2b}`)**: The weakened Lupu–Schwarz Heisenberg–Robertson
   uncertainty inequality is stated with constant $\frac{1}{6}$ instead of $\frac{1}{12}$
   (arising from substituting $|\mathcal{C}_\phi(A_i, A_j)| \ge \frac{1}{2}|\langle[A_i, A_j]
   \rangle_\phi|$ without squaring $\frac{1}{2}$ to $\frac{1}{4}$). We construct a concrete
   counterexample using three pairwise non-commuting symmetric Pauli observables on
   `QubitSpace 1` (`pauliXOp 0`, `pauliYOp 0`, `pauliXOp 0 + pauliZOp 0`) in the normalized
   computational basis state $|0\rangle$, giving LHS $= 1 < 4/3 =$ RHS.
3. **Section 6 (prose claim following Theorem 2)**: The text asserts that an intelligent state
   for $(A_1, A_2)$ among three non-commuting observables $(A_1, A_2, A_3)$ is automatically
   $(A_1 A_2 A_3)$-entangled (Definition 2). In dimension $\ge 3$, an intelligent state for
   $(A_1, A_2)$ can satisfy $r_\phi(A_1, A_3) = r_\phi(A_2, A_3) = 0$. We construct an explicit
   three-dimensional witness on `EuclideanSpace ℂ (Fin 3)` and prove the sharp repair under the
   additional hypothesis `IsABEntangled A₁ A₃ φ`.

## Main declarations

- `Papers.arxiv_2604_12410.erratum_norm_sq_sum_two_self`
- `Papers.arxiv_2604_12410.erratum_weak_lupu_schwarz_hr_factor_one_sixth`
- `Papers.arxiv_2604_12410.erratum_intelligent_not_implies_abc_entangled`
- `Papers.arxiv_2604_12410.isABCEntangled_of_isIntelligentState_of_isABEntangled`

## Source correspondence

- `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`),
  Section 2 (`\label{J3b}`, line 251), Section 3 (`\label{Lu2b}`), and Section 6 (prose claim
  following Theorem 2). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_12410

open scoped InnerProductSpace Matrix
open QuantumInformation

section Line248Typo

/-- Counterexample to the literal inequality printed in Section 2 (`\label{J3b}`, line 251)
of `arXiv:2604.12410v3`: `‖ψ₁‖^2 + ‖ψ₁‖^2 ≥ 1 / 2 * ‖ψ₁ + ψ₂‖^2` fails in
`EuclideanSpace ℂ (Fin 2)` for `ψ₁ = 0` and `ψ₂ = EuclideanSpace.single 0 1` (`0 < 1 / 2`). -/
theorem erratum_norm_sq_sum_two_self :
    ∃ ψ₁ ψ₂ : EuclideanSpace ℂ (Fin 2),
      ‖ψ₁‖ ^ 2 + ‖ψ₁‖ ^ 2 < (1 / 2 : ℝ) * ‖ψ₁ + ψ₂‖ ^ 2 := by
  refine ⟨0, EuclideanSpace.single 0 (1 : ℂ), ?_⟩
  simp

end Line248Typo

section EqLu2bCounterexample

private noncomputable def ketFalse : QubitSpace 1 :=
  ket (fun _ : Fin 1 ↦ false)

private noncomputable def ketTrue : QubitSpace 1 :=
  ket (fun _ : Fin 1 ↦ true)

private lemma ketFalse_ne_ketTrue : ketFalse ≠ ketTrue := by
  intro h
  have h0 := congr_arg (fun v : QubitSpace 1 ↦ v.ofLp (fun _ : Fin 1 ↦ false)) h
  simp only [ketFalse, ketTrue, ket_apply, ↓reduceIte] at h0
  split_ifs at h0 with hf
  · have hf0 := congr_fun hf 0
    simp at hf0
  · exact one_ne_zero h0

private lemma bitFlip_zero_const_false :
    bitFlip (0 : Fin 1) (fun _ : Fin 1 ↦ false) = (fun _ : Fin 1 ↦ true) := by
  ext i
  fin_cases i
  simp

private lemma bitFlip_zero_const_true :
    bitFlip (0 : Fin 1) (fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ false) := by
  ext i
  fin_cases i
  simp

private lemma inner_ketFalse_ketFalse : ⟪ketFalse, ketFalse⟫_ℂ = 1 :=
  inner_ket_self _

private lemma inner_ketTrue_ketTrue : ⟪ketTrue, ketTrue⟫_ℂ = 1 :=
  inner_ket_self _

private lemma inner_ketFalse_ketTrue : ⟪ketFalse, ketTrue⟫_ℂ = 0 := by
  refine inner_ket_of_ne ?_
  intro h
  exact ketFalse_ne_ketTrue (by rw [ketFalse, ketTrue, h])

private lemma inner_ketTrue_ketFalse : ⟪ketTrue, ketFalse⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_ketFalse_ketTrue, map_zero]

private lemma pauliXOp_ketFalse : pauliXOp (0 : Fin 1) ketFalse = ketTrue := by
  rw [ketFalse, pauliXOp_ket, bitFlip_zero_const_false, ketTrue]

private lemma pauliXOp_ketTrue : pauliXOp (0 : Fin 1) ketTrue = ketFalse := by
  rw [ketTrue, pauliXOp_ket, bitFlip_zero_const_true, ketFalse]

private lemma pauliYOp_ketFalse :
    pauliYOp (0 : Fin 1) ketFalse = Complex.I • ketTrue := by
  rw [ketFalse, pauliYOp_ket, bitFlip_zero_const_false, bitSpin_false, Complex.ofReal_one,
    mul_one, ketTrue]

private lemma pauliYOp_ketTrue :
    pauliYOp (0 : Fin 1) ketTrue = (-Complex.I) • ketFalse := by
  rw [ketTrue, pauliYOp_ket, bitFlip_zero_const_true, bitSpin_true, Complex.ofReal_neg,
    Complex.ofReal_one, mul_neg, mul_one, ketFalse]

private lemma pauliZOp_ketFalse : pauliZOp (0 : Fin 1) ketFalse = ketFalse := by
  rw [ketFalse, pauliZOp_ket, bitSpin_false, Complex.ofReal_one, one_smul]

private lemma pauliZOp_ketTrue : pauliZOp (0 : Fin 1) ketTrue = -ketTrue := by
  rw [ketTrue, pauliZOp_ket, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- Counterexample to the constant `1 / 6` in `\label{Lu2b}` (Section 3 of
`arXiv:2604.12410v3`) on `QubitSpace 1`: taking normalized state `φ = |0⟩` and the three
pairwise non-commuting symmetric observables `A₁ = X₀`, `A₂ = Y₀`, `A₃ = X₀ + Z₀`, all three
observables have unit variance (`1`) in `φ`, while the right-hand side with factor `1 / 6` equals
`4 / 3 > 1`. -/
theorem erratum_weak_lupu_schwarz_hr_factor_one_sixth :
    ∃ (φ : QubitSpace 1) (A₁ A₂ A₃ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1),
      IsNormalizedState φ ∧ A₁.IsSymmetric ∧ A₂.IsSymmetric ∧ A₃.IsSymmetric ∧
        commutatorOp A₁ A₂ ≠ 0 ∧ commutatorOp A₂ A₃ ≠ 0 ∧ commutatorOp A₁ A₃ ≠ 0 ∧
        0 < stdDev A₁ φ ∧ 0 < stdDev A₂ φ ∧ 0 < stdDev A₃ φ ∧
        variance A₁ φ * variance A₂ φ * variance A₃ φ <
          (1 / 6 : ℝ) *
            (variance A₁ φ * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ ^ 2 +
              variance A₂ φ * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ ^ 2 +
              variance A₃ φ * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ ^ 2) := by
  let φ : QubitSpace 1 := ketFalse
  let A₁ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliXOp (0 : Fin 1)
  let A₂ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliYOp (0 : Fin 1)
  let A₃ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliXOp (0 : Fin 1) + pauliZOp (0 : Fin 1)
  have hc12 : ⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ = 2 * Complex.I := by
    rw [commutatorOp_apply]
    change ⟪ketFalse, pauliXOp 0 (pauliYOp 0 ketFalse) - pauliYOp 0 (pauliXOp 0 ketFalse)⟫_ℂ =
      2 * Complex.I
    rw [pauliYOp_ketFalse, map_smul, pauliXOp_ketTrue, pauliXOp_ketFalse, pauliYOp_ketTrue,
      inner_sub_right, inner_smul_right, inner_smul_right, inner_ketFalse_ketFalse]
    ring
  have hc23 : ⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ = -2 * Complex.I := by
    rw [commutatorOp_apply]
    change ⟪ketFalse, pauliYOp 0 (pauliXOp 0 ketFalse + pauliZOp 0 ketFalse) -
      (pauliXOp 0 (pauliYOp 0 ketFalse) + pauliZOp 0 (pauliYOp 0 ketFalse))⟫_ℂ =
      -2 * Complex.I
    rw [pauliXOp_ketFalse, pauliZOp_ketFalse, map_add, pauliYOp_ketTrue, pauliYOp_ketFalse,
      map_smul, map_smul, pauliXOp_ketTrue, pauliZOp_ketTrue, inner_sub_right, inner_add_right,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_neg_right, inner_ketFalse_ketFalse, inner_ketFalse_ketTrue]
    ring
  have hc13 : ⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ = 0 := by
    rw [commutatorOp_apply]
    change ⟪ketFalse, pauliXOp 0 (pauliXOp 0 ketFalse + pauliZOp 0 ketFalse) -
      (pauliXOp 0 (pauliXOp 0 ketFalse) + pauliZOp 0 (pauliXOp 0 ketFalse))⟫_ℂ = 0
    rw [pauliXOp_ketFalse, pauliZOp_ketFalse, map_add, pauliXOp_ketTrue, pauliXOp_ketFalse,
      pauliZOp_ketTrue, inner_sub_right, inner_add_right, inner_add_right, inner_neg_right,
      inner_ketFalse_ketFalse, inner_ketFalse_ketTrue]
    ring
  have hexp1 : expectationValue A₁ φ = 0 := by
    rw [expectationValue_apply]
    change (⟪ketFalse, pauliXOp 0 ketFalse⟫_ℂ).re = 0
    rw [pauliXOp_ketFalse, inner_ketFalse_ketTrue, Complex.zero_re]
  have hexp2 : expectationValue A₂ φ = 0 := by
    rw [expectationValue_apply]
    change (⟪ketFalse, pauliYOp 0 ketFalse⟫_ℂ).re = 0
    rw [pauliYOp_ketFalse, inner_smul_right, inner_ketFalse_ketTrue, mul_zero, Complex.zero_re]
  have hA₃φ : A₃ φ = ketTrue + ketFalse := by
    change pauliXOp 0 ketFalse + pauliZOp 0 ketFalse = ketTrue + ketFalse
    rw [pauliXOp_ketFalse, pauliZOp_ketFalse]
  have hexp3 : expectationValue A₃ φ = 1 := by
    rw [expectationValue_apply, hA₃φ, show φ = ketFalse from rfl, inner_add_right,
      inner_ketFalse_ketTrue, inner_ketFalse_ketFalse, zero_add, Complex.one_re]
  have hd1 : deviationOp A₁ φ φ = ketTrue := by
    rw [deviationOp_apply, hexp1, Complex.ofReal_zero, zero_smul, sub_zero]
    exact pauliXOp_ketFalse
  have hd2 : deviationOp A₂ φ φ = Complex.I • ketTrue := by
    rw [deviationOp_apply, hexp2, Complex.ofReal_zero, zero_smul, sub_zero]
    exact pauliYOp_ketFalse
  have hd3 : deviationOp A₃ φ φ = ketTrue := by
    rw [deviationOp_apply, hexp3, Complex.ofReal_one, one_smul, hA₃φ,
      show φ = ketFalse from rfl, add_sub_cancel_right]
  refine ⟨φ, A₁, A₂, A₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isNormalizedState_ket _
  · exact isSymmetric_pauliXOp 0
  · exact isSymmetric_pauliYOp 0
  · exact (isSymmetric_pauliXOp 0).add (isSymmetric_pauliZOp 0)
  · intro h
    have hval := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ ⟪φ, T φ⟫_ℂ) h
    rw [hc12, LinearMap.zero_apply, inner_zero_right] at hval
    norm_num [Complex.ext_iff] at hval
  · intro h
    have hval := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ ⟪φ, T φ⟫_ℂ) h
    rw [hc23, LinearMap.zero_apply, inner_zero_right] at hval
    norm_num [Complex.ext_iff] at hval
  · intro h
    have hval := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ ⟪ketTrue, T φ⟫_ℂ) h
    have hkt : ⟪ketTrue, commutatorOp A₁ A₃ φ⟫_ℂ = 2 := by
      rw [commutatorOp_apply]
      change ⟪ketTrue, pauliXOp 0 (pauliXOp 0 ketFalse + pauliZOp 0 ketFalse) -
        (pauliXOp 0 (pauliXOp 0 ketFalse) + pauliZOp 0 (pauliXOp 0 ketFalse))⟫_ℂ = 2
      rw [pauliXOp_ketFalse, pauliZOp_ketFalse, map_add, pauliXOp_ketTrue, pauliXOp_ketFalse,
        pauliZOp_ketTrue, inner_sub_right, inner_add_right, inner_add_right, inner_neg_right,
        inner_ketTrue_ketFalse, inner_ketTrue_ketTrue]
      ring
    rw [hkt, LinearMap.zero_apply, inner_zero_right] at hval
    norm_num at hval
  · rw [stdDev_apply, hd1, ketTrue, norm_ket]
    exact zero_lt_one
  · rw [stdDev_apply, hd2, norm_smul, Complex.norm_I, one_mul, ketTrue, norm_ket]
    exact zero_lt_one
  · rw [stdDev_apply, hd3, ketTrue, norm_ket]
    exact zero_lt_one
  · have hv1 : variance A₁ φ = 1 := by
      rw [variance_apply, hd1, ketTrue, norm_ket, one_pow]
    have hv2 : variance A₂ φ = 1 := by
      rw [variance_apply, hd2, norm_smul, Complex.norm_I, one_mul, ketTrue, norm_ket, one_pow]
    have hv3 : variance A₃ φ = 1 := by
      rw [variance_apply, hd3, ketTrue, norm_ket, one_pow]
    rw [hv1, hv2, hv3, hc12, hc23, hc13]
    have hn12 : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    have hn23 : ‖(-2 * Complex.I : ℂ)‖ = 2 := by simp
    rw [hn12, hn23, norm_zero]
    norm_num

end EqLu2bCounterexample

section Line776Counterexample

private noncomputable def mat1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0

private noncomputable def mat2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | _, _ => 0

private noncomputable def mat3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 2 => 1
    | 1, 1 => 2
    | 2, 0 => 1
    | _, _ => 0

private lemma mat1_isHermitian : mat1.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat1]

private lemma mat2_isHermitian : mat2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat3_isHermitian : mat3.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat3]

/-- Counterexample to the prose claim following Theorem 2 (Section 6) of `arXiv:2604.12410v3`:
in dimension $3$,
there exist a normalized state $\phi$ and three pairwise non-commuting symmetric observables
$A_1, A_2, A_3$ with positive standard deviations such that $\phi$ is an intelligent state for
$(A_1, A_2)$ ($r_\phi(A_1, A_2) = 1$), yet $\mathcal{C}_\phi(A_1, A_3) = \mathcal{C}_\phi(A_2,
A_3) = 0$ and $\phi$ is not $(A_1 A_2 A_3)$-entangled. -/
theorem erratum_intelligent_not_implies_abc_entangled :
    ∃ (φ : EuclideanSpace ℂ (Fin 3))
      (A₁ A₂ A₃ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)),
      IsNormalizedState φ ∧ A₁.IsSymmetric ∧ A₂.IsSymmetric ∧ A₃.IsSymmetric ∧
        commutatorOp A₁ A₂ ≠ 0 ∧ commutatorOp A₂ A₃ ≠ 0 ∧ commutatorOp A₁ A₃ ≠ 0 ∧
        0 < stdDev A₁ φ ∧ 0 < stdDev A₂ φ ∧ 0 < stdDev A₃ φ ∧
        IsIntelligentState A₁ A₂ φ ∧ quantumPearson A₁ A₂ φ = 1 ∧
        ¬ IsABCEntangled A₁ A₂ A₃ φ := by
  let φ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let A₁ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := mat1.toEuclideanLin
  let A₂ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := mat2.toEuclideanLin
  let A₃ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := mat3.toEuclideanLin
  have hA₁φ : A₁ φ = e1 := by
    ext i
    fin_cases i <;> simp [A₁, φ, e1, mat1, Matrix.toLpLin_apply, Function.swap]
  have hA₂φ : A₂ φ = Complex.I • e1 := by
    ext i
    fin_cases i <;> simp [A₂, φ, e1, mat2, Matrix.toLpLin_apply, Function.swap]
  have hA₃φ : A₃ φ = e2 := by
    ext i
    fin_cases i <;> simp [A₃, φ, e2, mat3, Matrix.toLpLin_apply, Function.swap]
  have he01 : ⟪φ, e1⟫_ℂ = 0 := by simp [φ, e1, EuclideanSpace.inner_single_left]
  have he02 : ⟪φ, e2⟫_ℂ = 0 := by simp [φ, e2, EuclideanSpace.inner_single_left]
  have he12 : ⟪e1, e2⟫_ℂ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have hexp1 : expectationValue A₁ φ = 0 := by
    rw [expectationValue_apply, hA₁φ, he01, Complex.zero_re]
  have hexp2 : expectationValue A₂ φ = 0 := by
    rw [expectationValue_apply, hA₂φ, inner_smul_right, he01, mul_zero, Complex.zero_re]
  have hexp3 : expectationValue A₃ φ = 0 := by
    rw [expectationValue_apply, hA₃φ, he02, Complex.zero_re]
  have hd1 : deviationOp A₁ φ φ = e1 := by
    rw [deviationOp_apply, hexp1, Complex.ofReal_zero, zero_smul, sub_zero, hA₁φ]
  have hd2 : deviationOp A₂ φ φ = Complex.I • e1 := by
    rw [deviationOp_apply, hexp2, Complex.ofReal_zero, zero_smul, sub_zero, hA₂φ]
  have hd3 : deviationOp A₃ φ φ = e2 := by
    rw [deviationOp_apply, hexp3, Complex.ofReal_zero, zero_smul, sub_zero, hA₃φ]
  refine ⟨φ, A₁, A₂, A₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [isNormalizedState_iff, φ]
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr mat1_isHermitian
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr mat2_isHermitian
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr mat3_isHermitian
  · intro h
    have hv := congr_arg (fun T ↦ (T φ).ofLp 0) h
    have hA₂e1 : (A₂ e1).ofLp 0 = -Complex.I := by
      simp [A₂, e1, mat2, Matrix.toLpLin_apply, Function.swap]
    have hA₁e1 : (A₁ e1).ofLp 0 = 1 := by
      simp [A₁, e1, mat1, Matrix.toLpLin_apply, Function.swap]
    simp only [commutatorOp_apply, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply,
      PiLp.sub_apply, hA₁φ, hA₂φ, map_smul, PiLp.smul_apply, smul_eq_mul, hA₂e1, hA₁e1] at hv
    norm_num [Complex.ext_iff] at hv
  · intro h
    have hv := congr_arg (fun T ↦ (T φ).ofLp 1) h
    have hA₂e2 : (A₂ e2).ofLp 1 = 0 := by
      simp [A₂, e2, mat2, Matrix.toLpLin_apply, Function.swap]
    have hA₃e1 : (A₃ e1).ofLp 1 = 2 := by
      simp [A₃, e1, mat3, Matrix.toLpLin_apply, Function.swap]
    simp only [commutatorOp_apply, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply,
      PiLp.sub_apply, hA₂φ, hA₃φ, map_smul, PiLp.smul_apply, smul_eq_mul, hA₂e2, hA₃e1] at hv
    norm_num [Complex.ext_iff] at hv
  · intro h
    have hv := congr_arg (fun T ↦ (T φ).ofLp 1) h
    have hA₁e2 : (A₁ e2).ofLp 1 = 0 := by
      simp [A₁, e2, mat1, Matrix.toLpLin_apply, Function.swap]
    have hA₃e1 : (A₃ e1).ofLp 1 = 2 := by
      simp [A₃, e1, mat3, Matrix.toLpLin_apply, Function.swap]
    simp only [commutatorOp_apply, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply,
      PiLp.sub_apply, hA₁φ, hA₃φ, hA₁e2, hA₃e1] at hv
    norm_num at hv
  · rw [stdDev_apply, hd1]
    simp [e1]
  · rw [stdDev_apply, hd2]
    simp [e1]
  · rw [stdDev_apply, hd3]
    simp [e2]
  · rw [isIntelligentState_iff]
    refine ⟨-Complex.I, ?_⟩
    rw [hd1, hd2, smul_smul]
    simp
  · have hs1 : stdDev A₁ φ = 1 := by simp [stdDev_apply, hd1, e1]
    have hs2 : stdDev A₂ φ = 1 := by
      rw [stdDev_apply, hd2, norm_smul, Complex.norm_I, one_mul, ← hd1, ← stdDev_apply, hs1]
    have hc12 : ‖complexCovariance A₁ A₂ φ‖ = 1 := by
      simp [complexCovariance_apply, hd1, hd2, inner_smul_right, e1]
    rw [quantumPearson_apply, hs1, hs2, hc12]
    norm_num
  · intro hABC
    rw [isABCEntangled_iff, isABEntangled_iff, isABEntangled_iff] at hABC
    have hC13 : complexCovariance A₁ A₃ φ = 0 := by
      rw [complexCovariance_apply, hd1, hd3, he12]
    exact hABC.2.1 hC13

/-- Sharp repair for the prose claim following Theorem 2 of `arXiv:2604.12410v3`: if $\phi$ has
positive standard
deviations for $A_1, A_2$, is an intelligent state for $(A_1, A_2)$, and is $(A_1 A_3)$-
entangled, then it is $(A_1 A_2 A_3)$-entangled. -/
theorem isABCEntangled_of_isIntelligentState_of_isABEntangled
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ)
    (hint : IsIntelligentState A₁ A₂ φ) (hent13 : IsABEntangled A₁ A₃ φ) :
    IsABCEntangled A₁ A₂ A₃ φ := by
  have hr12 : quantumPearson A₁ A₂ φ = 1 :=
    (quantumPearson_eq_one_iff_isIntelligentState h₁ h₂).mpr hint
  have hC12 : complexCovariance A₁ A₂ φ ≠ 0 := by
    intro h0
    have hr0 : quantumPearson A₁ A₂ φ = 0 := (quantumPearson_eq_zero_iff h₁ h₂).mpr h0
    linarith
  have hent12 : IsABEntangled A₁ A₂ φ := (isABEntangled_iff A₁ A₂ φ).mpr hC12
  obtain ⟨z, hz⟩ := (isIntelligentState_iff A₁ A₂ φ).mp hint
  have hC23 : complexCovariance A₂ A₃ φ ≠ 0 := by
    intro h0
    have h13 : complexCovariance A₁ A₃ φ = 0 := by
      rw [complexCovariance_apply, hz, inner_smul_left]
      have h0' : ⟪deviationOp A₂ φ φ, deviationOp A₃ φ φ⟫_ℂ = 0 := by
        simpa [complexCovariance_apply] using h0
      rw [h0', mul_zero]
    exact (isABEntangled_iff A₁ A₃ φ).mp hent13 h13
  exact (isABCEntangled_iff A₁ A₂ A₃ φ).mpr ⟨hent12, hent13, (isABEntangled_iff A₂ A₃ φ).mpr hC23⟩

end Line776Counterexample

end Papers.arxiv_2604_12410
