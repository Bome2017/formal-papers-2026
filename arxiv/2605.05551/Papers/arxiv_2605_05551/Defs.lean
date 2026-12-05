module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Li, Lingsheng Meng, "The double
   splitting iteration method for solving the large indefinite least squares problem",
   arXiv:2605.05551 (v1), https://arxiv.org/abs/2605.05551v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.Order.Star.Real

/-!
# Indefinite Least Squares and Double Splitting Definitions

This module formalizes the indefinite least squares (ILS) problem, its normal equation, and the
double splitting (DS) two-step stationary iteration scheme together with its augmented block
formulation from Li and Meng (`arXiv:2605.05551v1`, Sections 1 and 2).

## Main declarations

- `Papers.arxiv_2605_05551.ilsSignature`: the signature matrix $J = \mathrm{diag}(I_p, -I_q)$.
- `Papers.arxiv_2605_05551.ilsMatrix`, `Papers.arxiv_2605_05551.ilsRhs`: the partitioned matrix
  $A = [A_1; A_2]$ and right-hand side $b = [b_1; b_2]$.
- `Papers.arxiv_2605_05551.ilsObjective`: the indefinite quadratic form
  $(b - A x)^T J (b - A x)$.
- `Papers.arxiv_2605_05551.dsP`, `Papers.arxiv_2605_05551.dsR`, `Papers.arxiv_2605_05551.dsS`:
  the double splitting matrices $P = \alpha I + A_1^T A_1$, $R = A_2^T A_2$, and $S = \alpha I$.
- `Papers.arxiv_2605_05551.dsStep`, `Papers.arxiv_2605_05551.dsIterate`: the two-step double
  splitting iteration scheme.
- `Papers.arxiv_2605_05551.dsIterMatrix`, `Papers.arxiv_2605_05551.augVec`,
  `Papers.arxiv_2605_05551.dsAugRhs`: the augmented $2n \times 2n$ block iteration operator $W$
  and block recurrence equivalence.

## Source correspondence

- `DS_Iteration.tex` (`arXiv:2605.05551v1`), Equations (1.1), (1.2), (2.1), (2.2), (2.3), (2.4),
  Remark 2.1, and Algorithm 2.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_05551

open Matrix

private lemma posSemidef_transpose_mul_self_real
    {m k : Type*} [Fintype m] [Finite k] (M : Matrix m k ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self M

/-! ### Indefinite least squares problem and normal equations -/

section ILSDefs

variable {p q n : Type*}

/-- The indefinite signature matrix $J = \mathrm{diag}(I_p, -I_q)$ on $p \oplus q$. -/
def ilsSignature [DecidableEq p] [DecidableEq q] : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks (1 : Matrix p p ℝ) 0 0 (-1 : Matrix q q ℝ)

/-- Unfolding lemma for `ilsSignature`. -/
theorem ilsSignature_def [DecidableEq p] [DecidableEq q] :
    (ilsSignature : Matrix (p ⊕ q) (p ⊕ q) ℝ) =
      Matrix.fromBlocks (1 : Matrix p p ℝ) 0 0 (-1 : Matrix q q ℝ) := rfl

@[simp]
theorem ilsSignature_apply_inl_inl [DecidableEq p] [DecidableEq q] (i j : p) :
    (ilsSignature : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Sum.inl i) (Sum.inl j) =
      (1 : Matrix p p ℝ) i j := rfl

@[simp]
theorem ilsSignature_apply_inl_inr [DecidableEq p] [DecidableEq q] (i : p) (j : q) :
    (ilsSignature : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp]
theorem ilsSignature_apply_inr_inl [DecidableEq p] [DecidableEq q] (i : q) (j : p) :
    (ilsSignature : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp]
theorem ilsSignature_apply_inr_inr [DecidableEq p] [DecidableEq q] (i j : q) :
    (ilsSignature : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Sum.inr i) (Sum.inr j) =
      (-1 : Matrix q q ℝ) i j := rfl

/-- The signature matrix $J = \mathrm{diag}(I_p, -I_q)$ is symmetric. -/
theorem isSymm_ilsSignature [DecidableEq p] [DecidableEq q] :
    (ilsSignature : Matrix (p ⊕ q) (p ⊕ q) ℝ).IsSymm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, eq_comm]

/-- The partitioned coefficient matrix $A = [A_1; A_2] \in \mathbb{R}^{(p \oplus q) \times n}$. -/
def ilsMatrix (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) : Matrix (p ⊕ q) n ℝ :=
  Matrix.of (Sum.elim A₁ A₂)

/-- Unfolding lemma for `ilsMatrix`. -/
theorem ilsMatrix_def (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    ilsMatrix A₁ A₂ = Matrix.of (Sum.elim A₁ A₂) := rfl

@[simp]
theorem ilsMatrix_apply_inl (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (i : p) (j : n) :
    ilsMatrix A₁ A₂ (Sum.inl i) j = A₁ i j := rfl

@[simp]
theorem ilsMatrix_apply_inr (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (i : q) (j : n) :
    ilsMatrix A₁ A₂ (Sum.inr i) j = A₂ i j := rfl

/-- The partitioned right-hand side vector $b = [b_1; b_2] \in \mathbb{R}^{p \oplus q}$. -/
def ilsRhs (b₁ : p → ℝ) (b₂ : q → ℝ) : p ⊕ q → ℝ :=
  Sum.elim b₁ b₂

/-- Unfolding lemma for `ilsRhs`. -/
theorem ilsRhs_def (b₁ : p → ℝ) (b₂ : q → ℝ) :
    ilsRhs b₁ b₂ = Sum.elim b₁ b₂ := rfl

@[simp]
theorem ilsRhs_apply_inl (b₁ : p → ℝ) (b₂ : q → ℝ) (i : p) :
    ilsRhs b₁ b₂ (Sum.inl i) = b₁ i := rfl

@[simp]
theorem ilsRhs_apply_inr (b₁ : p → ℝ) (b₂ : q → ℝ) (i : q) :
    ilsRhs b₁ b₂ (Sum.inr i) = b₂ i := rfl

/-- The normal matrix $A^T J A$ decomposes as $A_1^T A_1 - A_2^T A_2$. -/
theorem ilsMatrix_transpose_mul_signature_mul
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    (ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂ = A₁ᵀ * A₁ - A₂ᵀ * A₂ := by
  ext i j
  simp [ilsMatrix, ilsSignature, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
    sub_eq_add_neg]
  rfl

/-- The normal equation right-hand side $A^T J b$ decomposes as $A_1^T b_1 - A_2^T b_2$. -/
theorem ilsMatrix_transpose_mul_signature_mulVec
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) :
    (ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂) = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  ext i
  simp [ilsMatrix, ilsSignature, ilsRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply, sub_eq_add_neg]
  rfl

/-- When $A^T J A$ is positive definite, $A_1^T A_1$ is automatically positive definite since
$A_1^T A_1 = A^T J A + A_2^T A_2$ and $A_2^T A_2$ is positive semidefinite. -/
theorem posDef_transpose_mul_of_posDef_normal
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Finite n]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef) :
    (A₁ᵀ * A₁).PosDef := by
  have heq : A₁ᵀ * A₁ = (ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂ + A₂ᵀ * A₂ := by
    rw [ilsMatrix_transpose_mul_signature_mul]; abel
  rw [heq]
  exact hSPD.add_posSemidef (posSemidef_transpose_mul_self_real A₂)

/-- The indefinite least squares (ILS) quadratic objective $(b - A x)^T J (b - A x)$. -/
def ilsObjective [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix (p ⊕ q) n ℝ) (J : Matrix (p ⊕ q) (p ⊕ q) ℝ) (b : p ⊕ q → ℝ) (x : n → ℝ) : ℝ :=
  (b - A *ᵥ x) ⬝ᵥ (J *ᵥ (b - A *ᵥ x))

/-- Unfolding lemma for `ilsObjective`. -/
theorem ilsObjective_def [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix (p ⊕ q) n ℝ) (J : Matrix (p ⊕ q) (p ⊕ q) ℝ) (b : p ⊕ q → ℝ) (x : n → ℝ) :
    ilsObjective A J b x = (b - A *ᵥ x) ⬝ᵥ (J *ᵥ (b - A *ᵥ x)) := rfl

private lemma dotProduct_mulVec_eq_transpose_mulVec
    {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) (u : m → ℝ) (v : k → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic expansion of the ILS objective around a solution $x_*$ of the normal equation
$A^T J A x_* = A^T J b$:
$(b - A x)^T J (b - A x) = (b - A x_*)^T J (b - A x_*) + (x - x_*)^T (A^T J A) (x - x_*)$. -/
theorem ilsObjective_sub_eq_quadForm [Fintype p] [Fintype q] [Fintype n]
    {A : Matrix (p ⊕ q) n ℝ} {J : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hJ : J.IsSymm)
    {b : p ⊕ q → ℝ} {x_star : n → ℝ}
    (hnorm : (Aᵀ * J * A) *ᵥ x_star = Aᵀ *ᵥ (J *ᵥ b)) (x : n → ℝ) :
    ilsObjective A J b x =
      ilsObjective A J b x_star + (x - x_star) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x_star)) := by
  have hdiff : b - A *ᵥ x = (b - A *ᵥ x_star) - A *ᵥ (x - x_star) := by
    rw [mulVec_sub]; abel
  have hsymm_term :
      (b - A *ᵥ x_star) ⬝ᵥ (J *ᵥ (A *ᵥ (x - x_star))) =
        (A *ᵥ (x - x_star)) ⬝ᵥ (J *ᵥ (b - A *ᵥ x_star)) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, hJ.eq, dotProduct_comm]
  have horth : (A *ᵥ (x - x_star)) ⬝ᵥ (J *ᵥ (b - A *ᵥ x_star)) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec, mulVec_mulVec, mulVec_sub,
      mulVec_mulVec, hnorm, ← mulVec_mulVec, sub_self, zero_dotProduct]
  have hquad :
      (A *ᵥ (x - x_star)) ⬝ᵥ (J *ᵥ (A *ᵥ (x - x_star))) =
        (x - x_star) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x_star)) := by
    rw [dotProduct_comm, dotProduct_mulVec_eq_transpose_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, dotProduct_comm]
  rw [ilsObjective_def, ilsObjective_def, hdiff, sub_dotProduct, mulVec_sub, dotProduct_sub,
    dotProduct_sub, hsymm_term, horth, hquad]
  ring

/-- **Global optimality of the normal equation**: when $J$ is symmetric and $A^T J A$ is
symmetric positive definite, any solution $x_*$ of $A^T J A x_* = A^T J b$ is a global minimizer
of the ILS problem (1.1), and uniquely achieves the minimum. -/
theorem isLeast_ilsObjective_of_normalEq [Fintype p] [Fintype q] [Fintype n]
    {A : Matrix (p ⊕ q) n ℝ} {J : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hJ : J.IsSymm)
    (hSPD : (Aᵀ * J * A).PosDef) {b : p ⊕ q → ℝ} {x_star : n → ℝ}
    (hnorm : (Aᵀ * J * A) *ᵥ x_star = Aᵀ *ᵥ (J *ᵥ b)) :
    IsLeast (Set.range (ilsObjective A J b)) (ilsObjective A J b x_star) := by
  refine ⟨⟨x_star, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [ilsObjective_sub_eq_quadForm hJ hnorm x]
  rcases eq_or_ne (x - x_star) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < (x - x_star) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x_star)) := by
      simpa using hSPD.re_dotProduct_pos hne
    linarith

/-- Characterization of global minimizers of the ILS problem (1.1): when $J$ is symmetric and
$A^T J A$ is positive definite, $x$ minimizes $(b - A x)^T J (b - A x)$ if and only if
$x = (A^T J A)^{-1} (A^T J b)$. -/
theorem ilsObjective_eq_min_iff [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    {A : Matrix (p ⊕ q) n ℝ} {J : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hJ : J.IsSymm)
    (hSPD : (Aᵀ * J * A).PosDef) (b : p ⊕ q → ℝ) (x : n → ℝ) :
    ilsObjective A J b x =
        ilsObjective A J b ((Aᵀ * J * A)⁻¹ *ᵥ (Aᵀ *ᵥ (J *ᵥ b))) ↔
      x = (Aᵀ * J * A)⁻¹ *ᵥ (Aᵀ *ᵥ (J *ᵥ b)) := by
  set x_star : n → ℝ := (Aᵀ * J * A)⁻¹ *ᵥ (Aᵀ *ᵥ (J *ᵥ b))
  have hnorm : (Aᵀ * J * A) *ᵥ x_star = Aᵀ *ᵥ (J *ᵥ b) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hSPD.isUnit),
      one_mulVec]
  rw [ilsObjective_sub_eq_quadForm hJ hnorm x]
  refine ⟨fun heq ↦ ?_, fun hx ↦ by subst hx; simp⟩
  have hq0 : (x - x_star) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x_star)) = 0 := by linarith
  by_contra hne
  have hsub : x - x_star ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (x - x_star) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x_star)) := by
    simpa using hSPD.re_dotProduct_pos hsub
  linarith

end ILSDefs

/-! ### Double splitting matrices and two-step iteration scheme -/

section DoubleSplittingMatrices

variable {p q n : Type*}

/-- The first double splitting matrix $P = \alpha I + A_1^T A_1$ (Equation (2.2)). -/
def dsP [Fintype p] [DecidableEq n] (A₁ : Matrix p n ℝ) (α : ℝ) : Matrix n n ℝ :=
  α • (1 : Matrix n n ℝ) + A₁ᵀ * A₁

/-- Unfolding lemma for `dsP`. -/
theorem dsP_def [Fintype p] [DecidableEq n] (A₁ : Matrix p n ℝ) (α : ℝ) :
    dsP A₁ α = α • (1 : Matrix n n ℝ) + A₁ᵀ * A₁ := rfl

/-- The second double splitting matrix $R = A_2^T A_2$ (Equation (2.2)). -/
def dsR [Fintype q] (A₂ : Matrix q n ℝ) : Matrix n n ℝ :=
  A₂ᵀ * A₂

/-- Unfolding lemma for `dsR`. -/
theorem dsR_def [Fintype q] (A₂ : Matrix q n ℝ) :
    dsR A₂ = A₂ᵀ * A₂ := rfl

/-- The third double splitting matrix $S = \alpha I$ (Equation (2.2)). -/
def dsS [DecidableEq n] (α : ℝ) : Matrix n n ℝ :=
  α • (1 : Matrix n n ℝ)

/-- Unfolding lemma for `dsS`. -/
theorem dsS_def [DecidableEq n] (α : ℝ) :
    dsS (n := n) α = α • (1 : Matrix n n ℝ) := rfl

/-- For every $\alpha > 0$ and every matrix $A_1$, $P = \alpha I + A_1^T A_1$ is symmetric
positive definite. -/
theorem posDef_dsP [Fintype p] [Finite n] [DecidableEq n] (A₁ : Matrix p n ℝ) {α : ℝ}
    (hα : 0 < α) : (dsP A₁ α).PosDef := by
  rw [dsP_def]
  exact (Matrix.PosDef.one.smul hα).add_posSemidef (posSemidef_transpose_mul_self_real A₁)

/-- For every $\alpha > 0$, $P = \alpha I + A_1^T A_1$ is invertible. -/
theorem isUnit_dsP [Fintype p] [Fintype n] [DecidableEq n] (A₁ : Matrix p n ℝ) {α : ℝ}
    (hα : 0 < α) : IsUnit (dsP A₁ α) :=
  (posDef_dsP A₁ hα).isUnit

/-- The matrix $R = A_2^T A_2$ is symmetric. -/
theorem isSymm_dsR [Fintype q] (A₂ : Matrix q n ℝ) : (dsR A₂).IsSymm := by
  ext i j
  simp [dsR, Matrix.mul_apply, mul_comm]

/-- The matrix $R = A_2^T A_2$ is symmetric positive semidefinite. -/
theorem posSemidef_dsR [Fintype q] [Finite n] (A₂ : Matrix q n ℝ) : (dsR A₂).PosSemidef :=
  posSemidef_transpose_mul_self_real A₂

/-- The matrix $S = \alpha I$ is symmetric. -/
theorem isSymm_dsS [DecidableEq n] (α : ℝ) : (dsS (n := n) α).IsSymm := by
  rw [dsS_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- For every $\alpha > 0$, $S = \alpha I$ is symmetric positive definite. -/
theorem posDef_dsS [DecidableEq n] {α : ℝ} (hα : 0 < α) :
    (dsS (n := n) α).PosDef := by
  rw [dsS_def]
  exact Matrix.PosDef.one.smul hα

/-- **Double splitting identity (Equation (2.1))**: $P - R - S = A^T J A$. -/
theorem dsP_sub_dsR_sub_dsS
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (α : ℝ) :
    dsP A₁ α - dsR A₂ - dsS α =
      (ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂ := by
  rw [dsP_def, dsR_def, dsS_def, ilsMatrix_transpose_mul_signature_mul]
  abel

/-- Remark 2.1 matrix identity: $P + S = 2\alpha I + A_1^T A_1$. -/
theorem dsP_add_dsS_eq [Fintype p] [DecidableEq n] (A₁ : Matrix p n ℝ) (α : ℝ) :
    dsP A₁ α + dsS α = (2 * α) • (1 : Matrix n n ℝ) + A₁ᵀ * A₁ := by
  rw [dsP_def, dsS_def, two_mul, add_smul]
  abel

/-- Remark 2.1 positive definiteness: $P + S$ is symmetric positive definite for all
$\alpha > 0$. -/
theorem posDef_dsP_add_dsS [Fintype p] [Finite n] [DecidableEq n] (A₁ : Matrix p n ℝ) {α : ℝ}
    (hα : 0 < α) : (dsP A₁ α + dsS α).PosDef := by
  rw [dsP_add_dsS_eq]
  exact (Matrix.PosDef.one.smul (by linarith)).add_posSemidef
    (posSemidef_transpose_mul_self_real A₁)

/-- Remark 2.1 matrix identity: $A^T J A + 2 R = A_1^T A_1 + A_2^T A_2$. -/
theorem normalMatrix_add_two_smul_dsR_eq
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    (ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂ + (2 : ℝ) • dsR A₂ =
      A₁ᵀ * A₁ + A₂ᵀ * A₂ := by
  rw [ilsMatrix_transpose_mul_signature_mul, dsR_def, two_smul]
  abel

/-- Remark 2.1 positive definiteness: $A^T J A + 2 R$ is symmetric positive definite whenever
$A^T J A$ is symmetric positive definite. -/
theorem posDef_normalMatrix_add_two_smul_dsR
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Finite n]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef) :
    ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂ + (2 : ℝ) • dsR A₂).PosDef := by
  rw [normalMatrix_add_two_smul_dsR_eq]
  exact (posDef_transpose_mul_of_posDef_normal hSPD).add_posSemidef
    (posSemidef_transpose_mul_self_real A₂)

end DoubleSplittingMatrices

section DoubleSplittingIteration

variable {p q n : Type*}

/-- One two-step update of the double splitting (DS) iteration (Equation (2.3) and Algorithm 2.1):
$x^{k+1} = P^{-1} R x^k + P^{-1} S x^{k-1} + P^{-1} A^T J b$. -/
noncomputable def dsStep
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (u v : n → ℝ) : n → ℝ :=
  ((dsP A₁ α)⁻¹ * dsR A₂) *ᵥ u + ((dsP A₁ α)⁻¹ * dsS α) *ᵥ v +
    (dsP A₁ α)⁻¹ *ᵥ ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂))

/-- Unfolding lemma for `dsStep`. -/
theorem dsStep_def
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (u v : n → ℝ) :
    dsStep A₁ A₂ b₁ b₂ α u v =
      ((dsP A₁ α)⁻¹ * dsR A₂) *ᵥ u + ((dsP A₁ α)⁻¹ * dsS α) *ᵥ v +
        (dsP A₁ α)⁻¹ *ᵥ ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂)) := rfl

/-- The sequence $x^0, x^1, x^2, \dots$ generated by the two-step DS iteration (Equation (2.3)). -/
noncomputable def dsIterate
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (x₀ x₁ : n → ℝ) : ℕ → (n → ℝ)
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
      dsStep A₁ A₂ b₁ b₂ α
        (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1))
        (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k)

@[simp]
theorem dsIterate_zero
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (x₀ x₁ : n → ℝ) :
    dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ 0 = x₀ := rfl

@[simp]
theorem dsIterate_one
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (x₀ x₁ : n → ℝ) :
    dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ 1 = x₁ := rfl

@[simp]
theorem dsIterate_succ_succ
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (x₀ x₁ : n → ℝ) (k : ℕ) :
    dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 2) =
      dsStep A₁ A₂ b₁ b₂ α
        (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1))
        (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k) := rfl

/-- The augmented $2n \times 2n$ block iteration matrix $W = \begin{bmatrix} P^{-1} R & P^{-1} S \\
I & 0 \end{bmatrix}$ (Equation (2.4)). -/
noncomputable def dsIterMatrix
    [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (α : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks ((dsP A₁ α)⁻¹ * dsR A₂) ((dsP A₁ α)⁻¹ * dsS α) 1 0

/-- Unfolding lemma for `dsIterMatrix`. -/
theorem dsIterMatrix_def
    [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (α : ℝ) :
    dsIterMatrix A₁ A₂ α =
      Matrix.fromBlocks ((dsP A₁ α)⁻¹ * dsR A₂) ((dsP A₁ α)⁻¹ * dsS α) 1 0 := rfl

/-- Augmented state vector $[u; v] \in \mathbb{R}^{n \oplus n}$. -/
def augVec (u v : n → ℝ) : n ⊕ n → ℝ :=
  Sum.elim u v

/-- Unfolding lemma for `augVec`. -/
theorem augVec_def (u v : n → ℝ) : augVec u v = Sum.elim u v := rfl

@[simp]
theorem augVec_apply_inl (u v : n → ℝ) (i : n) : augVec u v (Sum.inl i) = u i := rfl

@[simp]
theorem augVec_apply_inr (u v : n → ℝ) (i : n) : augVec u v (Sum.inr i) = v i := rfl

/-- Augmented right-hand side $[P^{-1} A^T J b; 0] \in \mathbb{R}^{n \oplus n}$ (Equation (2.4)). -/
noncomputable def dsAugRhs
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ) :
    n ⊕ n → ℝ :=
  Sum.elim ((dsP A₁ α)⁻¹ *ᵥ ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂))) 0

/-- Unfolding lemma for `dsAugRhs`. -/
theorem dsAugRhs_def
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ) :
    dsAugRhs A₁ A₂ b₁ b₂ α =
      Sum.elim ((dsP A₁ α)⁻¹ *ᵥ ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂))) 0 := rfl

@[simp]
theorem dsAugRhs_apply_inl
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ) (i : n) :
    dsAugRhs A₁ A₂ b₁ b₂ α (Sum.inl i) =
      ((dsP A₁ α)⁻¹ *ᵥ ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂))) i := rfl

@[simp]
theorem dsAugRhs_apply_inr
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ) (i : n) :
    dsAugRhs A₁ A₂ b₁ b₂ α (Sum.inr i) = 0 := rfl

/-- Action of the augmented iteration matrix $W$ on an augmented vector $[u; v]$. -/
theorem dsIterMatrix_mulVec_augVec
    [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (α : ℝ) (u v : n → ℝ) :
    dsIterMatrix A₁ A₂ α *ᵥ augVec u v =
      augVec (((dsP A₁ α)⁻¹ * dsR A₂) *ᵥ u + ((dsP A₁ α)⁻¹ * dsS α) *ᵥ v) u := by
  ext i
  rcases i with i | i
  · simp [dsIterMatrix, augVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [dsIterMatrix, augVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- **Equivalence of the two-step DS scheme (2.3) and augmented block recurrence (2.4)**:
$[x^{k+2}; x^{k+1}] = W [x^{k+1}; x^k] + [P^{-1} A^T J b; 0]$ for every $k \ge 0$. -/
theorem augVec_dsIterate_succ_eq
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (α : ℝ)
    (x₀ x₁ : n → ℝ) (k : ℕ) :
    augVec
      (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 2))
      (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1)) =
    dsIterMatrix A₁ A₂ α *ᵥ
      augVec
        (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1))
        (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k) +
      dsAugRhs A₁ A₂ b₁ b₂ α := by
  ext i
  rcases i with i | i <;>
    simp [dsIterMatrix_mulVec_augVec, dsStep_def, dsAugRhs_def]

/-- Fixed-point property of $[x_*; x_*]$ for the augmented DS operator when $x_*$ solves the
normal equation $A^T J A x_* = A^T J b$ and $P$ is invertible. -/
theorem dsIterMatrix_mulVec_augVec_add_dsAugRhs_fixed
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {b₁ : p → ℝ} {b₂ : q → ℝ} {α : ℝ}
    (hP : IsUnit (dsP A₁ α)) {x_star : n → ℝ}
    (hnorm : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂) *ᵥ x_star =
      (ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂)) :
    dsIterMatrix A₁ A₂ α *ᵥ augVec x_star x_star + dsAugRhs A₁ A₂ b₁ b₂ α =
      augVec x_star x_star := by
  have hstep : dsStep A₁ A₂ b₁ b₂ α x_star x_star = x_star := by
    rw [dsStep_def, ← hnorm, ← dsP_sub_dsR_sub_dsS A₁ A₂ α, sub_mulVec, sub_mulVec,
      mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP), one_mulVec]
    abel
  ext i
  rcases i with i | i
  · have hi := congr_fun hstep i
    simpa [dsIterMatrix_mulVec_augVec, dsStep_def, dsAugRhs_def] using hi
  · simp [dsIterMatrix_mulVec_augVec, dsAugRhs_def]

/-- **Augmented error propagation**: for every $k \ge 0$, the augmented error vector
$[x^{k+1} - x_*; x^k - x_*]$ equals $W^k [x^1 - x_*; x^0 - x_*]$. -/
theorem augVec_dsIterate_sub_eq_pow_mulVec
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {b₁ : p → ℝ} {b₂ : q → ℝ} {α : ℝ}
    (hP : IsUnit (dsP A₁ α)) {x_star : n → ℝ}
    (hnorm : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂) *ᵥ x_star =
      (ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂))
    (x₀ x₁ : n → ℝ) (k : ℕ) :
    augVec
      (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1) - x_star)
      (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k - x_star) =
    (dsIterMatrix A₁ A₂ α ^ k) *ᵥ augVec (x₁ - x_star) (x₀ - x_star) := by
  have haug_sub : ∀ u v : n → ℝ, augVec (u - x_star) (v - x_star) =
      augVec u v - augVec x_star x_star := fun u v ↦ by
    ext i; rcases i with i | i <;> rfl
  induction k with
  | zero =>
    simp [haug_sub]
  | succ k ih =>
    rw [haug_sub, augVec_dsIterate_succ_eq]
    have hfix := dsIterMatrix_mulVec_augVec_add_dsAugRhs_fixed hP hnorm
    have hdiff :
        dsIterMatrix A₁ A₂ α *ᵥ
          augVec (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1)) (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k) +
          dsAugRhs A₁ A₂ b₁ b₂ α - augVec x_star x_star =
        dsIterMatrix A₁ A₂ α *ᵥ
          (augVec (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ (k + 1)) (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k) -
            augVec x_star x_star) := by
      conv_lhs => rw [← hfix]
      rw [mulVec_sub]
      abel
    rw [hdiff, ← haug_sub, ih, mulVec_mulVec, pow_succ']

end DoubleSplittingIteration

end Papers.arxiv_2605_05551
