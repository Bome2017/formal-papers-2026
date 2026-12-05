module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "Noncommutative Cauchy Bound and Noncommutative Montel Bound for Roots of
Polynomials", arXiv:2606.19355v1, https://arxiv.org/abs/2606.19355v1. Original paper copyright (c)
2026 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2606_19355.CauchyBounds
public import Papers.arxiv_2606_19355.MontelBounds

import Mathlib.Tactic.Positivity

/-!
# Counterexamples and Noncommutative Witnesses

Counterexamples for the two discrepancies noted in `README.md` (`## Formalization Notes`) for
Section 2 of K. Mahesh Krishna, *Noncommutative Cauchy Bound and Noncommutative Montel Bound for
Roots of Polynomials* (`CAUCHY.tex`, `arXiv:2606.19355v1`), together with non-vacuity and
hypothesis-sharpness witnesses in `Matrix (Fin 2) (Fin 2) ℂ` equipped with the L²-operator
C*-algebra norm (`Matrix.Norms.L2Operator`):

* **Corollary 2.7 counterexample**:
  `Papers.arxiv_2606_19355.CStarAlgebra.mixed_right_cauchy_counterexample` refutes the printed
  mixed-order polynomial `p(z) = a₀ + a₁ z + ⋯ + z^{n-1} a_{n-1} + z^n a_n` at `n = 2` in `M₂(ℂ)`
  using the self-adjoint root `u = diag(4, 0)` and invertible unipotent `a₂` (`det = 1`), where
  `‖u‖ = 4` violates `‖u‖ < 1 + max (‖a₀ * a₂⁻¹‖, ‖a₁ * a₂⁻¹‖) = 2`.
* **Corollary 2.9 counterexample**:
  `Papers.arxiv_2606_19355.NormedRing.strict_montel_corollary_counterexample` refutes the printed
  strict inequality `‖u‖ < max {1, ∑_{j=0}^{n-1} ‖a_n⁻¹ a_j‖}` at `n = 2` in `M₂(ℂ)` using the
  self-adjoint root `u = diag(2, 0)` of `z² - u z = 0`, where `‖u‖ = 2 = max {1, 0 + ‖-u‖}`.
* **Intended-domain non-vacuity and sharpness witnesses**:
  - `Papers.arxiv_2606_19355.CStarAlgebra.normal_nonSelfAdjoint_right_cauchy_witness`: genuinely
    noncommutative non-scalar normal (and non-self-adjoint) root in `M₂(ℂ)` satisfying the right
    C*-algebra Cauchy upper bound (Corollary 2.7).
  - `Papers.arxiv_2606_19355.CStarAlgebra.selfAdjoint_left_cauchy_montel_witness`: invertible
    self-adjoint non-scalar root in `M₂(ℂ)` jointly satisfying left Cauchy/Montel upper and lower
    bounds (Corollary 2.2, Theorem 2.3, Corollary 2.11, and Theorem 2.12).

## Main declarations

* `Papers.arxiv_2606_19355.CStarAlgebra.mixed_right_cauchy_counterexample`
* `Papers.arxiv_2606_19355.NormedRing.strict_montel_corollary_counterexample`
* `Papers.arxiv_2606_19355.CStarAlgebra.normal_nonSelfAdjoint_right_cauchy_witness`
* `Papers.arxiv_2606_19355.CStarAlgebra.selfAdjoint_left_cauchy_montel_witness`

## Source correspondence

* `CAUCHY.tex` (`arXiv:2606.19355v1`), Section 2 (Corollaries 2.7 and 2.9; joint witnesses for
  Corollaries 2.2, 2.7, 2.11 and Theorems 2.3, 2.12).
-/

@[expose] public section

namespace Papers.arxiv_2606_19355

open Finset

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace CStarAlgebra

section CounterexampleOne

private def matrixE01 (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then c else 0

private lemma norm_matrixE01 (c : ℂ) : ‖matrixE01 c‖ = ‖c‖ := by
  have hmul : (matrixE01 c)ᴴ * matrixE01 c = Matrix.diagonal ![0, star c * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixE01, Matrix.mul_apply]
  have hsq : ‖matrixE01 c‖ * ‖matrixE01 c‖ = ‖c‖ * ‖c‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (matrixE01 c), hmul, Matrix.l2_opNorm_diagonal,
      Pi.norm_def]
    simp [Fin.univ_succ]
  nlinarith [norm_nonneg (matrixE01 c), norm_nonneg c]

private lemma norm_diagonal_two (x y : ℂ) :
    ‖(Matrix.diagonal ![x, y] : Matrix (Fin 2) (Fin 2) ℂ)‖ = max ‖x‖ ‖y‖ := by
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  simp [Fin.univ_succ, NNReal.coe_max]

/-- **Corollary 2.7 counterexample (`CAUCHY.tex`, Section 2, Corollary 2.7).**
In the unital C*-algebra `M₂(ℂ)` (under the L²-operator norm), there exist a self-adjoint (hence
normal) element `u` and degree-`2` coefficients `a₀, a₁, a₂` with `a₂` invertible such that
`a₀ + a₁ * u + u ^ 2 * a₂ = 0`, yet `‖u‖ ≥ 1 + max (‖a₀ * a₂⁻¹‖) (‖a₁ * a₂⁻¹‖)` (`4 ≥ 2`),
refuting the printed mixed-order polynomial `a₀ + a₁ z + ⋯ + z^{n-1} a_{n-1} + z^n a_n` in
Corollary 2.7. -/
theorem mixed_right_cauchy_counterexample :
    ∃ (u : Matrix (Fin 2) (Fin 2) ℂ) (a : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
      (a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      a 2 = a2 ∧ IsSelfAdjoint u ∧ IsStarNormal u ∧
        a 0 + a 1 * u + u ^ 2 * a 2 = 0 ∧
        ¬ (‖u‖ < 1 + (((range 2).sup fun j ↦ ‖a j * ((a2⁻¹ : _ˣ) : _)‖₊ : ℝ≥0) : ℝ)) := by
  let u : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 0]
  let a2Val : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then 4
      else if i = 1 ∧ j = 1 then 1
      else 0
  let a2Inv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then (-4 : ℂ)
      else if i = 1 ∧ j = 1 then 1
      else 0
  have hmul1 : a2Val * a2Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a2Val, a2Inv, Matrix.mul_apply]
  have hmul2 : a2Inv * a2Val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a2Val, a2Inv, Matrix.mul_apply]
  let a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨a2Val, a2Inv, hmul1, hmul2⟩
  let a1 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (-4 : ℂ)
      else if i = 0 ∧ j = 1 then (-1 : ℂ)
      else 0
  let a : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    match j with
    | 0 => 0
    | 1 => a1
    | 2 => a2Val
    | _ => 0
  have hsa : IsSelfAdjoint u := by
    rw [isSelfAdjoint_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u]
  have hroot : a 0 + a 1 * u + u ^ 2 * a 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, a1, u, a2Val, sq, Matrix.mul_apply]
  have ha1_mul : a 1 * ((a2⁻¹ : _ˣ) : _) = matrixE01 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, a1, a2, a2Inv, matrixE01, Matrix.mul_apply]
  have ha0_mul : a 0 * ((a2⁻¹ : _ˣ) : _) = 0 := by simp [a]
  have hnorm_u : ‖u‖ = 4 := by
    rw [show u = Matrix.diagonal ![4, 0] from rfl, norm_diagonal_two]
    norm_num
  have hsup_eq : (((range 2).sup fun j ↦ ‖a j * ((a2⁻¹ : _ˣ) : _)‖₊ : ℝ≥0) : ℝ) = 1 := by
    have hnn1 : ‖a 1 * ((a2⁻¹ : _ˣ) : _)‖₊ = 1 := by
      apply NNReal.coe_injective
      rw [coe_nnNorm, ha1_mul, norm_matrixE01, norm_neg, norm_one, NNReal.coe_one]
    have hnn0 : ‖a 0 * ((a2⁻¹ : _ˣ) : _)‖₊ = 0 := by rw [ha0_mul, nnNorm_zero]
    have hrange2 : range 2 = {0, 1} := by decide
    rw [hrange2, Finset.sup_insert, Finset.sup_singleton, hnn0, hnn1]
    simp
  refine ⟨u, a, a2, rfl, hsa, hsa.isStarNormal, hroot, ?_⟩
  rw [hnorm_u, hsup_eq]
  norm_num

end CounterexampleOne

section NonVacuityWitnesses

/-- **Normal non-self-adjoint intended-domain witness (`M₂(ℂ)`, Section 2).**
Exhibits a non-scalar normal, non-self-adjoint matrix `u = diag(2i, 3)` in `M₂(ℂ)` solving
`a₀ + u a₁ + u² a₂ = 0` with invertible non-scalar `a₂`, jointly witnessing the repaired
right-coefficient C*-algebra Cauchy upper bound
(`norm_lt_one_add_sup_mul_inv_of_isStarNormal_right`) and confirming that the C*-algebra
hypotheses hold beyond scalar or self-adjoint matrices. -/
theorem normal_nonSelfAdjoint_right_cauchy_witness :
    ∃ (u : Matrix (Fin 2) (Fin 2) ℂ) (a : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
      (a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      a 2 = a2 ∧ IsStarNormal u ∧ ¬ IsSelfAdjoint u ∧
        (∀ c : ℂ, u ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ∑ j ∈ range 3, u ^ j * a j = 0 ∧
        ‖u‖ < 1 + (((range 2).sup fun j ↦ ‖a j * ((a2⁻¹ : _ˣ) : _)‖₊ : ℝ≥0) : ℝ) := by
  let u : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 * Complex.I, 3]
  let a2Val : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  let a2Inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2⁻¹]
  have hmul1 : a2Val * a2Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a2Val, a2Inv, Matrix.mul_apply]
  have hmul2 : a2Inv * a2Val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a2Val, a2Inv, Matrix.mul_apply]
  let a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨a2Val, a2Inv, hmul1, hmul2⟩
  let a1 : Matrix (Fin 2) (Fin 2) ℂ := -u * a2Val
  let a : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    match j with
    | 0 => 0
    | 1 => a1
    | 2 => a2Val
    | _ => 0
  have hnorm_u : IsStarNormal u := by
    rw [isStarNormal_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply] <;> ring
  have hnot_sa : ¬ IsSelfAdjoint u := by
    intro hsa
    have h00 : uᴴ 0 0 = u 0 0 := congrFun (congrFun hsa 0) 0
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, u] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  have hnot_scalar : ∀ c : ℂ, u ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    have h00 : u 0 0 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := congrFun (congrFun hc 0) 0
    have h11 : u 1 1 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 := congrFun (congrFun hc 1) 1
    simp only [u, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    have hc1 : (3 : ℂ) = 2 * Complex.I := h11.trans h00.symm
    have him := congrArg Complex.im hc1
    norm_num at him
  have hroot : ∑ j ∈ range 3, u ^ j * a j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, a1, u, a2Val, sq]
    norm_num
  have hbound :=
    (norm_lt_one_add_sup_mul_inv_of_isStarNormal_right a a2 rfl hnorm_u hroot).1
  exact ⟨u, a, a2, rfl, hnorm_u, hnot_sa, hnot_scalar, hroot, hbound⟩

/-- **Joint intended-domain witness (`M₂(ℂ)`, Section 2).**
Exhibits an invertible non-scalar self-adjoint root `u = diag(2, 3)` of `a₀ + a₁ z + a₂ z² = 0`
in `M₂(ℂ)` with invertible `a₀` and `a₂`, jointly inhabiting the noncommutative Cauchy upper and
lower bounds and the noncommutative Montel upper and lower bounds simultaneously. -/
theorem selfAdjoint_left_cauchy_montel_witness :
    ∃ (u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (a : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
      (a0 a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      a 0 = a0 ∧ a 2 = a2 ∧ IsSelfAdjoint (u : Matrix (Fin 2) (Fin 2) ℂ) ∧
        (∀ c : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ∑ j ∈ range 3, a j * ((u : Matrix (Fin 2) (Fin 2) ℂ) ^ j) = 0 ∧
        ‖(u : Matrix (Fin 2) (Fin 2) ℂ)‖ <
          1 + (((range 2).sup fun j ↦ ‖((a2⁻¹ : _ˣ) : _) * a j‖₊ : ℝ≥0) : ℝ) ∧
        1 / (1 + (((Ico 1 3).sup fun j ↦ ‖((a0⁻¹ : _ˣ) : _) * a j‖₊ : ℝ≥0) : ℝ)) <
          1 / ‖((u⁻¹ : _ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ∧
        1 / max 1 (∑ j ∈ Ico 1 3, ‖((a0⁻¹ : _ˣ) : _) * a j‖) ≤
          ‖(u : Matrix (Fin 2) (Fin 2) ℂ)‖ ∧
        1 / ‖((u⁻¹ : _ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
          max 1 (∑ j ∈ range 2, ‖((a2⁻¹ : _ˣ) : _) * a j‖) := by
  let uVal : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  let uInv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2⁻¹, 3⁻¹]
  have humul1 : uVal * uInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uVal, uInv, Matrix.mul_apply]
  have humul2 : uInv * uVal = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uVal, uInv, Matrix.mul_apply]
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨uVal, uInv, humul1, humul2⟩
  let a0 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨Matrix.diagonal ![2, 3], Matrix.diagonal ![2⁻¹, 3⁻¹],
    humul1, humul2⟩
  let a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
  let a : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    match j with
    | 0 => a0
    | 1 => -Matrix.diagonal ![3, 4]
    | 2 => a2
    | _ => 0
  have hsa : IsSelfAdjoint (u : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isSelfAdjoint_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u, uVal]
  have hnot_scalar : ∀ c : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) ≠
      c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    have h00 : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := congrFun (congrFun hc 0) 0
    have h11 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 := congrFun (congrFun hc 1) 1
    simp only [u, uVal, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    have hc1 : (2 : ℂ) = 3 := h00.trans h11.symm
    norm_num at hc1
  have hroot : ∑ j ∈ range 3, a j * ((u : Matrix (Fin 2) (Fin 2) ℂ) ^ j) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, a0, a2, u, uVal, sq] <;> norm_num
  have hpow : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) ^ 2‖ = ‖(u : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 :=
    CFC.norm_pow ℂ (u : Matrix (Fin 2) (Fin 2) ℂ) 2 two_ne_zero hsa.isStarNormal
  have hsainv : IsSelfAdjoint ((u⁻¹ : _ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isSelfAdjoint_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u, uInv]
  have hpowinv : ‖((u⁻¹ : _ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ^ 2‖ =
      ‖((u⁻¹ : _ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 :=
    CFC.norm_pow ℂ ((u⁻¹ : _ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 2 two_ne_zero hsainv.isStarNormal
  refine ⟨u, a, a0, a2, rfl, rfl, hsa, hnot_scalar, hroot, ?_, ?_, ?_, ?_⟩
  · exact (NormedRing.norm_lt_one_add_sup_mul_inv_of_left a a2 rfl hroot hpow).1
  · exact (NormedRing.cauchy_lower_bound_of_left a a0 rfl u hroot hpowinv).1
  · exact (NormedRing.montel_lower_bound_of_left a a0 rfl u hroot).1
  · exact (NormedRing.one_div_norm_inv_le_max_one_sum_mul_inv_of_left a a2 rfl u hroot).1

end NonVacuityWitnesses

end CStarAlgebra

namespace NormedRing

section CounterexampleTwo

private lemma norm_diagonal_two_nr (x y : ℂ) :
    ‖(Matrix.diagonal ![x, y] : Matrix (Fin 2) (Fin 2) ℂ)‖ = max ‖x‖ ‖y‖ := by
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  simp [Fin.univ_succ, NNReal.coe_max]

/-- **Corollary 2.9 counterexample (`CAUCHY.tex`, Section 2, Corollary 2.9).**
In the unital Banach/C*-algebra `M₂(ℂ)` (under the L²-operator norm), the non-scalar self-adjoint
root `u = diag(2, 0)` of `a₀ + a₁ z + a₂ z² = z² - u z` with `a₂ = 1` satisfies `‖u ^ 2‖ = ‖u‖ ^ 2`,
yet `‖u‖ = 2 = max 1 (‖a₂⁻¹ * a₀‖ + ‖a₂⁻¹ * a₁‖)`, refuting the strict `<` inequality printed in
Corollary 2.9. -/
theorem strict_montel_corollary_counterexample :
    ∃ (u : Matrix (Fin 2) (Fin 2) ℂ) (a : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
      (a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      a 2 = a2 ∧ IsSelfAdjoint u ∧
        (∀ c : ℂ, u ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ∑ j ∈ range 3, a j * u ^ j = 0 ∧ ‖u ^ 2‖ = ‖u‖ ^ 2 ∧
        ¬ (‖u‖ < max 1 (∑ j ∈ range 2, ‖((a2⁻¹ : _ˣ) : _) * a j‖)) ∧
        ‖u‖ ≤ max 1 (∑ j ∈ range 2, ‖((a2⁻¹ : _ˣ) : _) * a j‖) := by
  let u : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 0]
  let a2 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
  let a : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    match j with
    | 0 => 0
    | 1 => -u
    | 2 => 1
    | _ => 0
  have hsa : IsSelfAdjoint u := by
    rw [isSelfAdjoint_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u]
  have hnot_scalar : ∀ c : ℂ, u ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    have h00 : u 0 0 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := congrFun (congrFun hc 0) 0
    have h11 : u 1 1 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 := congrFun (congrFun hc 1) 1
    simp only [u, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    have hc1 : (2 : ℂ) = 0 := h00.trans h11.symm
    norm_num at hc1
  have hroot : ∑ j ∈ range 3, a j * u ^ j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp [a, sq, u]
  have hpow : ‖u ^ 2‖ = ‖u‖ ^ 2 := by
    have hsq : u ^ 2 = Matrix.diagonal ![4, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, sq, Matrix.mul_apply]
      norm_num
    have hnorm_u : ‖u‖ = 2 := by
      rw [show u = Matrix.diagonal ![2, 0] from rfl, norm_diagonal_two_nr]
      norm_num
    rw [hsq, norm_diagonal_two_nr, hnorm_u]
    norm_num
  have hnorm_u : ‖u‖ = 2 := by
    rw [show u = Matrix.diagonal ![2, 0] from rfl, norm_diagonal_two_nr]
    norm_num
  have hsum_eq : ∑ j ∈ range 2, ‖((a2⁻¹ : _ˣ) : _) * a j‖ = 2 := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp [a, a2, hnorm_u]
  refine ⟨u, a, a2, rfl, hsa, hnot_scalar, hroot, hpow, ?_, ?_⟩
  · rw [hnorm_u, hsum_eq]
    norm_num
  · exact (norm_le_max_one_sum_mul_inv_of_left a a2 rfl hroot hpow).1

end CounterexampleTwo

end NormedRing

end Papers.arxiv_2606_19355
