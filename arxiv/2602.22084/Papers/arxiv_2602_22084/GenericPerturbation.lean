module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_22084.AsymptoticAndEigenvectorBounds

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Generic Matrix Perturbations Outside the Isospectral Tangent Space

This module formalizes Section 4 of Francesco Hrobat and Yuji Nakatsukasa,
*Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices* (`arXiv:2602.22084`),
extending `Papers.arxiv-2602.22084.AsymptoticAndEigenvectorBounds` to arbitrary perturbations `E`
without requiring `∀ j, E j j = 0`:

1. **Orthogonal decomposition**: `E = offDiagPart E + Matrix.diagPart E` with
   `D B - B D = offDiagPart E` and Frobenius orthogonality
   `trace ((offDiagPart E)ᴴ * Matrix.diagPart E) = 0`.
2. **Generic residual identities**: exact zeroth-, first-, and second-order residual equations and
   `lam - d i - t * E i i = t * (E *ᵥ r_i^{(0)}) i`.
3. **Non-asymptotic bounds**: eigenvector residual bounds, quadratic shift bound on
   `‖lam - d i - t * E i i‖`, and explicit cubic remainder bounds.
4. **Generic shifted branch and asymptotic expansions**: reduction of `D + t • E` to
   `diagonal (fun j ↦ d j + t * E j j) + t • offDiagPart E` and `O((t * ‖E‖)^3)` expansions at
   `𝓝 0` for both the shifted branch and any normalized eigenpair curve.

## Main declarations

- `offDiagPart`, `offDiagPart_add_diagPart`, `offDiagPart_diag`,
  `canonicalCommutatorPartner_offDiagPart`,
  `diagonal_mul_canonicalCommutatorPartner_sub_offDiagPart`,
  `trace_conjTranspose_offDiagPart_mul_diagPart`, `norm_diagPart_le`, `norm_offDiagPart_le`.
- `genEigResidual2`, `genEigResidual2_eq_eigResidual2_of_diag_zero`,
  `eigenvalue_sub_add_mul_diag_eq`, `diagonal_sub_mulVec_eigResidual0_gener`,
  `diagonal_sub_mulVec_eigResidual1_gener`, `diagonal_sub_mulVec_genEigResidual2`.
- `norm_eigResidual0_le_gener`, `norm_eigResidual1_le_gener`, `eigenvalue_sub_gener_le`,
  `norm_genEigResidual2_le_gener`, `norm_genEigResidual2_cubic_le_gener`,
  `eigenvalue_cubic_remainder_eq_gener`, `norm_eigenvalue_cubic_remainder_le_gener`.
- `genEigBranchRightVec`, `genEigBranchVal`, `genEigBranchLeftVec`,
  `genEigBranchRightVec_apply_self`, `genEigBranchLeftVec_apply_self`,
  `genEigBranchRightVec_mulVec`, `genEigBranchLeftVec_mulVec`, `norm_genEigBranchVal_sub_le`,
  `isBigO_genEigResidual2_gener`, `isBigO_eigBranchVal_cubic_remainder_gener`,
  `isBigO_genEigResidual2_genEigBranchRightVec`, `isBigO_genEigBranchVal_cubic_remainder`.

## Source correspondence

- Section `\label{sec:gener}` (`main.tex`, lines 752–780):
  lines 754–763 (orthogonal decomposition), lines 764–771 (generic residual identities), and
  lines 774–778 (non-asymptotic bounds and asymptotic expansions).

## Formalization Notes

1. In Section 4 of `arXiv:2602.22084` (`main.tex`, line 767), the zeroth-order residual identity
   prints `(D - \lambda_i I) r_i^{(0)}(t) = \Delta(t) r_i^{(0)}(t) + t E r_i^{(0)}(t) +`
   `t (E - E(i,i)I) e_i`, omitting `\Pi_i` on `E r_i^{(0)}(t)` and inverting the signs on both `t`
   terms. The exact identity proved in `diagonal_sub_mulVec_eigResidual0_gener` is
   `(D - d_i I) r_i^{(0)}(t) = (\lambda - d_i) r_i^{(0)}(t) - t \Pi_i[E r_i^{(0)}(t)] -`
   `t (E - E(i,i)I) e_i`, consistent with line 768.
2. In Section 4 of `arXiv:2602.22084` (`main.tex`, line 775), the second-order eigenvector
   expansion prints `+ t^2 E(i,i) (D - \lambda_i I)^{-1} B(:, i)` instead of
   `- t^2 E(i,i) (D - \lambda_i I)^{-1} B(:, i)`, conflicting with the `(E - E(i,i)I)` factor in
   line 769. We define `genEigResidual2` with the corrected `- t^2 E(i,i) (D - d_i I)^+ B(:, i)`
   sign matching line 769 and prove that this residual is `O((t * ‖E‖)^3)` as `t → 0`.
-/

public section

namespace Papers.arxiv_2602_22084

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology ComplexOrder NNReal

/-! ### 1. Orthogonal Decomposition into Tangent-Space and Diagonal Parts -/

section OrthogonalDecomposition

/-- Off-diagonal part `E - diag(E)` of a square matrix `E`. -/
@[expose] def offDiagPart {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n] (E : Matrix n n 𝕜) :
    Matrix n n 𝕜 := Matrix.of fun i j ↦ if i = j then 0 else E i j

/-- Definitional unfolding of `offDiagPart`. -/
theorem offDiagPart_def {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n] (E : Matrix n n 𝕜) :
    offDiagPart E = Matrix.of fun i j ↦ if i = j then 0 else E i j := rfl

/-- Entrywise evaluation of `offDiagPart`. -/
@[simp, grind =] theorem offDiagPart_apply {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n]
    (E : Matrix n n 𝕜) (i j : n) : offDiagPart E i j = if i = j then 0 else E i j := rfl

/-- Additive decomposition `offDiagPart E + Matrix.diagPart E = E`. -/
theorem offDiagPart_add_diagPart {n 𝕜 : Type*} [AddZeroClass 𝕜] [DecidableEq n]
    (E : Matrix n n 𝕜) : offDiagPart E + Matrix.diagPart E = E := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Every diagonal entry of `offDiagPart E` vanishes. -/
theorem offDiagPart_diag {n 𝕜 : Type*} [Zero 𝕜] [DecidableEq n] (E : Matrix n n 𝕜) (i : n) :
    offDiagPart E i i = 0 := by simp

/-- The canonical commutator partner depends only on the off-diagonal part of `E`. -/
theorem canonicalCommutatorPartner_offDiagPart {n 𝕜 : Type*} [Field 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) :
    canonicalCommutatorPartner d (offDiagPart E) = canonicalCommutatorPartner d E := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- For pairwise distinct `d`, `B = canonicalCommutatorPartner d E` solves
`diagonal d * B - B * diagonal d = offDiagPart E`. -/
theorem diagonal_mul_canonicalCommutatorPartner_sub_offDiagPart {n 𝕜 : Type*} [Field 𝕜]
    [Fintype n] [DecidableEq n] {d : n → 𝕜} (hd : Pairwise (fun i j ↦ d i ≠ d j))
    (E : Matrix n n 𝕜) :
    Matrix.diagonal d * canonicalCommutatorPartner d E -
        canonicalCommutatorPartner d E * Matrix.diagonal d = offDiagPart E := by
  rw [← canonicalCommutatorPartner_offDiagPart d E]
  exact (diagonal_mul_canonicalCommutatorPartner_sub hd (offDiagPart_diag E)).symm

/-- Frobenius orthogonality `trace ((offDiagPart E)ᴴ * Matrix.diagPart E) = 0`. -/
theorem trace_conjTranspose_offDiagPart_mul_diagPart {n 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [Fintype n] [DecidableEq n] (E : Matrix n n 𝕜) :
    Matrix.trace ((offDiagPart E)ᴴ * Matrix.diagPart E) = 0 := by
  change ∑ i : n, ((offDiagPart E)ᴴ * Matrix.diagPart E) i i = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by by_cases hij : j = i <;> simp [hij]

/-- The `ℓ²` operator norm of `Matrix.diagPart E` is bounded by `‖E‖`. -/
theorem norm_diagPart_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (E : Matrix n n 𝕜) : ‖Matrix.diagPart E‖ ≤ ‖E‖ := by
  rw [Matrix.diagPart_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg E)).mpr fun j ↦
    Matrix.norm_apply_le_l2_opNorm E j j

/-- The `ℓ²` operator norm of `offDiagPart E` is at most `2 * ‖E‖`. -/
theorem norm_offDiagPart_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (E : Matrix n n 𝕜) : ‖offDiagPart E‖ ≤ 2 * ‖E‖ := by
  rw [eq_sub_of_add_eq (offDiagPart_add_diagPart E)]
  linarith [norm_sub_le E (Matrix.diagPart E), norm_diagPart_le E]

private lemma norm_sub_diag_smul_one_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (E : Matrix n n 𝕜) (i : n) : ‖E - E i i • (1 : Matrix n n 𝕜)‖ ≤ 2 * ‖E‖ := by
  have h1 : ‖E i i • (1 : Matrix n n 𝕜)‖ ≤ ‖E‖ := by
    rw [norm_smul]; exact (mul_le_mul (Matrix.norm_apply_le_l2_opNorm E i i)
      Matrix.l2_opNorm_one_le (norm_nonneg _) (norm_nonneg E)).trans_eq (mul_one _)
  linarith [norm_sub_le E (E i i • (1 : Matrix n n 𝕜))]

private lemma diagonal_add_smul_eq_shifted_add_offDiag {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (d : n → 𝕜) (E : Matrix n n 𝕜) (t : ℝ) :
    Matrix.diagonal d + (t : 𝕜) • E =
      Matrix.diagonal (fun j ↦ d j + (t : 𝕜) * E j j) + (t : 𝕜) • offDiagPart E := by
  ext a b; by_cases hab : a = b <;> simp [hab, RCLike.real_smul_eq_coe_mul]

end OrthogonalDecomposition

/-! ### 2. Generic Eigenvector Residual Identities -/

section GenericResidualIdentities

private lemma diagonal_sub_smul_one {n 𝕜 : Type*} [Ring 𝕜] [DecidableEq n] (d : n → 𝕜) (i : n) :
    Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) = Matrix.diagonal (fun j ↦ d j - d i) := by
  ext a b; by_cases hab : a = b <;> simp [hab]

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Second-order right eigenvector residual for a generic perturbation `E`:
`r_i^{(2)}(t) = x(t) - e_i + t • B(:, i) - t^2 • (D - d i • 1)^+ ((E - E(i,i) I) B(:, i))`. -/
@[expose] noncomputable def genEigResidual2 (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (x : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  eigResidual1 d E i t x -
    ((t : 𝕜) ^ 2) • WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
      ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ (colVec (canonicalCommutatorPartner d E) i).ofLp))

/-- Definitional unfolding of `genEigResidual2`. -/
theorem genEigResidual2_def (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (x : EuclideanSpace 𝕜 n) :
    genEigResidual2 d E i t x = eigResidual1 d E i t x -
      ((t : 𝕜) ^ 2) • WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
        ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ
          (colVec (canonicalCommutatorPartner d E) i).ofLp)) := rfl

/-- Entrywise evaluation of `genEigResidual2`. -/
@[simp, grind =] theorem genEigResidual2_apply (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (x : EuclideanSpace 𝕜 n) (j : n) :
    genEigResidual2 d E i t x j = eigResidual1 d E i t x j -
      (t : 𝕜) ^ 2 * ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
        ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ
          (colVec (canonicalCommutatorPartner d E) i).ofLp)) j := rfl

/-- When `E i i = 0`, `genEigResidual2` coincides with `eigResidual2`. -/
theorem genEigResidual2_eq_eigResidual2_of_diag_zero (d : n → 𝕜) {E : Matrix n n 𝕜} {i : n}
    (hEii : E i i = 0) (t : ℝ) (x : EuclideanSpace 𝕜 n) :
    genEigResidual2 d E i t x = eigResidual2 d E i t x := by
  rw [genEigResidual2_def, eigResidual2_def, hEii, zero_smul, sub_zero]

private lemma genEigResidual2_self (d : n → 𝕜) (E : Matrix n n 𝕜) {i : n} (t : ℝ)
    {x : EuclideanSpace 𝕜 n} (hx : x i = 1) : genEigResidual2 d E i t x i = 0 := by
  rw [genEigResidual2_apply, diagonal_sub_smul_one, pinv_diagonal]
  simp [hx, Matrix.mulVec_diagonal]

private lemma pinv_diagonal_sub_mulVec_diagonal_sub_aux {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {i : n} {v : EuclideanSpace 𝕜 n} (hv : v i = 0) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ
        ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ v.ofLp)) = v := by
  rw [diagonal_sub_smul_one, pinv_diagonal]; ext j; simp only [Matrix.mulVec_diagonal]
  by_cases hj : j = i
  · subst hj; simp [hv]
  · rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hd hj)), one_mul]

/-- Exact shifted eigenvalue identity `lam - d i - t * E i i = t * (E *ᵥ r_i^{(0)}) i` for any
normalized eigenpair `(lam, x)` of `D + t • E` with `x i = 1`. -/
theorem eigenvalue_sub_add_mul_diag_eq {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜}
    {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    lam - d i - (t : 𝕜) * E i i = (t : 𝕜) * (E *ᵥ (eigResidual0 i x).ofLp) i := by
  have hi := congrFun hx_eq i; have h0i : (eigResidual0 i x).ofLp i = 0 := by simp [hx_norm]
  rw [show x.ofLp = Pi.single i 1 + (eigResidual0 i x).ofLp by
    ext j; simp [eigResidual0_apply]] at hi
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    Pi.single_eq_same, h0i] at hi
  linear_combination -hi

/-- Zeroth-order generic residual identity:
`(D - d i • 1) *ᵥ r_i^{(0)} = (lam - d i) • r_i^{(0)} - t • Π_i[E r_i^{(0)}] -`
`t • (E - E i i • 1) e_i`. -/
theorem diagonal_sub_mulVec_eigResidual0_gener {d : n → 𝕜} {E : Matrix n n 𝕜} {i : n} {t : ℝ}
    {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ (eigResidual0 i x).ofLp) =
      (lam - d i) • eigResidual0 i x -
        (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp)) -
        (t : 𝕜) • WithLp.toLp 2 ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ Pi.single i 1) := by
  ext j; have hj := congrFun hx_eq j
  rw [show x.ofLp = Pi.single i 1 + (eigResidual0 i x).ofLp by
    ext a; simp [eigResidual0_apply]] at hj
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply] at hj
  simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
    orthProjComplement_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  by_cases hji : j = i
  · subst hji; simp [hx_norm]
  · rw [Matrix.diagonal_apply_ne d hji] at hj
    simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hji, zero_add, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hji, mul_zero, sub_zero] at hj ⊢
    linear_combination hj

/-- First-order generic residual identity:
`(D - d i • 1) *ᵥ r_i^{(1)} = (lam - d i) • r_i^{(0)} - t • Π_i[E r_i^{(0)}]`. -/
theorem diagonal_sub_mulVec_eigResidual1_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
        (eigResidual1 d E i t x).ofLp) =
      (lam - d i) • eigResidual0 i x -
        (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp)) := by
  have hr0 := diagonal_sub_mulVec_eigResidual0_gener hx_norm hx_eq
  have hB : WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
      (colVec (canonicalCommutatorPartner d E) i).ofLp) =
      WithLp.toLp 2 ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ Pi.single i 1) := by
    ext j; simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, colVec_apply,
      canonicalCommutatorPartner_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne hj, mul_zero, sub_zero]
      rw [← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr (hd hj))]
  have hr1_split : (eigResidual1 d E i t x).ofLp =
      (eigResidual0 i x).ofLp + (t : 𝕜) • (colVec (canonicalCommutatorPartner d E) i).ofLp := by
    rw [eigResidual1_def]; rfl
  rw [hr1_split, Matrix.mulVec_add, Matrix.mulVec_smul]; ext j
  have h0j := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hr0
  have hBj := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hB
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply] at h0j hBj ⊢
  linear_combination h0j + (t : 𝕜) * hBj

/-- Second-order generic residual identity:
`(D - d i • 1) *ᵥ genEigResidual2 d E i t x = (lam - d i - t * E i i) • r_i^{(0)} -`
`t • Π_i[(E - E i i • 1) r_i^{(1)}]`. -/
theorem diagonal_sub_mulVec_genEigResidual2 {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
        (genEigResidual2 d E i t x).ofLp) =
      (lam - d i - (t : 𝕜) * E i i) • eigResidual0 i x -
        (t : 𝕜) • orthProjComplement i
          (WithLp.toLp 2 ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ (eigResidual1 d E i t x).ofLp)) := by
  have hr1 := diagonal_sub_mulVec_eigResidual1_gener hd hx_norm hx_eq
  set B := canonicalCommutatorPartner d E; set E' : Matrix n n 𝕜 := E - E i i • (1 : Matrix n n 𝕜)
  set u : EuclideanSpace 𝕜 n := WithLp.toLp 2
    ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ (E' *ᵥ (colVec B i).ofLp))
  have hu_eq : WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ u.ofLp) =
      orthProjComplement i (WithLp.toLp 2 (E' *ᵥ (colVec B i).ofLp)) := by
    ext j; simp only [u, diagonal_sub_smul_one, pinv_diagonal, Matrix.mulVec_diagonal,
      orthProjComplement_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hd hj)), one_mul]
  have hr1_E' : E' *ᵥ (eigResidual1 d E i t x).ofLp =
      E' *ᵥ (eigResidual0 i x).ofLp + (t : 𝕜) • (E' *ᵥ (colVec B i).ofLp) := by
    rw [show (eigResidual1 d E i t x).ofLp = (eigResidual0 i x).ofLp + (t : 𝕜) • (colVec B i).ofLp
      by rw [eigResidual1_def]; rfl, Matrix.mulVec_add, Matrix.mulVec_smul]
  change WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ
      ((eigResidual1 d E i t x).ofLp - ((t : 𝕜) ^ 2) • u.ofLp)) = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; ext j
  have h1j := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hr1
  have huj := congrArg (fun z : EuclideanSpace 𝕜 n ↦ z j) hu_eq
  have hEj := congrFun hr1_E' j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply,
    PiLp.smul_apply, orthProjComplement_apply] at h1j huj hEj ⊢
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte, show eigResidual0 j x j = 0 by simp [hx_norm]] at h1j huj ⊢
    linear_combination h1j - (t : 𝕜) ^ 2 * huj
  · simp only [hj, ↓reduceIte] at h1j huj ⊢
    rw [hEj, show (E' *ᵥ (eigResidual0 i x).ofLp) j = (E *ᵥ (eigResidual0 i x).ofLp) j -
      E i i * eigResidual0 i x j by simp [E', Matrix.sub_mulVec, Matrix.smul_mulVec]]
    linear_combination h1j - (t : 𝕜) ^ 2 * huj

end GenericResidualIdentities

/-! ### 3. Non-Asymptotic Eigenvector and Eigenvalue Bounds for Generic Perturbations -/

section GenericNonAsymptoticBounds

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma norm_smul_sub_smul_orthProj_le_aux (M : Matrix n n 𝕜) (i : n) (t : ℝ) (delta : 𝕜)
    (u w : EuclideanSpace 𝕜 n) :
    ‖delta • u - (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (M *ᵥ w.ofLp))‖ ≤
      ‖delta‖ * ‖u‖ + |t| * ‖M‖ * ‖w‖ := by
  have h2 : ‖(t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (M *ᵥ w.ofLp))‖ ≤ |t| * ‖M‖ * ‖w‖ := by
    rw [norm_smul, RCLike.norm_ofReal]
    exact (mul_le_mul_of_nonneg_left
      ((norm_orthProjComplement_le i _).trans (M.l2_opNorm_mulVec w)) (abs_nonneg t)).trans_eq
      (mul_assoc _ _ _).symm
  exact (norm_sub_le _ _).trans (add_le_add (norm_smul _ _).le h2)

/-- Exact cubic eigenvalue remainder identity for a generic perturbation `E`:
`lam - (d i + t * E i i + t^2 * B(i, :) E(:, i)) =`
`t^2 * ⟪rowVec B i, E r_i^{(0)}⟫_𝕜 - t * (lam - d i) * ⟪rowVec B i, r_i^{(0)}⟫_𝕜`. -/
theorem eigenvalue_cubic_remainder_eq_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp) :
    let B := canonicalCommutatorPartner d E
    lam - (d i + (t : 𝕜) * E i i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜) =
      (t : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp)⟫_𝕜 -
        (t : 𝕜) * (lam - d i) * ⟪rowVec B i, eigResidual0 i x⟫_𝕜 := by
  dsimp only; set B := canonicalCommutatorPartner d E; set r0 := eigResidual0 i x
  have hshift := eigenvalue_sub_add_mul_diag_eq hx_norm hx_eq
  have hEr0 : (E *ᵥ r0.ofLp) i = - ⟪rowVec B i,
      WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp)⟫_𝕜 := by
    have hcomm := diagonal_mul_canonicalCommutatorPartner_sub_offDiagPart hd E
    suffices h : ⟪rowVec B i,
        WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp)⟫_𝕜 =
        - (E *ᵥ r0.ofLp) i by rw [h, neg_neg]
    simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, ← RCLike.star_def, star_star,
      Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [r0, hx_norm]
    · have hEj := congrFun (congrFun hcomm i) j
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, offDiagPart_apply,
        Ne.symm hj, ↓reduceIte] at hEj; rw [← hEj]; ring
  have hproj : ∀ z : EuclideanSpace 𝕜 n, ⟪rowVec B i, orthProjComplement i z⟫_𝕜 =
      ⟪rowVec B i, z⟫_𝕜 := fun z ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, orthProjComplement_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj, B]
  have hBE' : ⟪rowVec B i, WithLp.toLp 2 ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ Pi.single i 1)⟫_𝕜 =
      ⟪rowVec B i, colVec E i⟫_𝕜 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, colVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j = i <;> simp [hj, B, Matrix.mulVec_single]
  rw [hEr0, diagonal_sub_mulVec_eigResidual0_gener hx_norm hx_eq, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_smul_right, hproj, hBE'] at hshift
  linear_combination hshift

variable [Nontrivial n]

private lemma norm_sub_le_of_normalized_eigenpair_gener {d : n → 𝕜} (E : Matrix n n 𝕜) {i : n}
    {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) : ‖lam - d i‖ ≤ |t| * ‖E‖ :=
  norm_sub_le_of_eigenpair E (fun h0 ↦ by rw [h0] at hx_norm; simp at hx_norm) hx_eq hlam

private lemma denom_gener_pos_and_le {eta delta at_ normE : ℝ} (heta : 0 < eta)
    (hgap_lt : 2 * at_ * normE < eta) (hdelta : delta ≤ at_ * normE) :
    0 < 1 - 2 * at_ * (normE / eta) ∧
      1 - 2 * at_ * (normE / eta) ≤ 1 - (delta + at_ * normE) / eta := by
  have heq : 2 * at_ * (normE / eta) = (2 * at_ * normE) / eta := by ring
  have hdiv := div_le_div_of_nonneg_right (by linarith : delta + at_ * normE ≤ 2 * at_ * normE)
    heta.le
  rw [heq]; exact ⟨by rw [sub_pos, div_lt_one heta]; exact hgap_lt, by linarith⟩

private lemma half_le_one_sub_two_mul_gener {eta at_ normE : ℝ} (heta : 0 < eta)
    (h4 : 4 * at_ * normE ≤ eta) : (1 : ℝ) / 2 ≤ 1 - 2 * at_ * (normE / eta) := by
  have h1 : (2 * at_ * normE) / eta ≤ 1 / 2 := by rw [div_le_div_iff₀ heta zero_lt_two]; linarith
  linarith [show 2 * at_ * (normE / eta) = (2 * at_ * normE) / eta from by ring]

private lemma norm_eigResidual0_le_sharp_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hdom : ‖lam - d i‖ + |t| * ‖E‖ < eigGap d i) :
    ‖eigResidual0 i x‖ ≤ (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖) /
      (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) := by
  have hgap := eigGap_pos hd i
  set r0 := eigResidual0 i x; set B := canonicalCommutatorPartner d E
  set P := (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv
  set z : EuclideanSpace 𝕜 n :=
    (lam - d i) • r0 - (t : 𝕜) • orthProjComplement i (WithLp.toLp 2 (E *ᵥ r0.ofLp))
  have hPe : WithLp.toLp 2 (P *ᵥ ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ Pi.single i 1)) =
      colVec B i := by
    rw [← (canonicalCommutatorPartner_col_eq_pinv d E i).symm.trans (colVec_def B i).symm]; ext j
    simp only [P, diagonal_sub_smul_one, pinv_diagonal, Matrix.mulVec_diagonal, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i <;> simp [hj]
  have hr0_pinv : r0 = WithLp.toLp 2 (P *ᵥ z.ofLp) - (t : 𝕜) • colVec B i := by
    have h1 := pinv_diagonal_sub_mulVec_diagonal_sub_aux hd (i := i) (v := r0)
      (by simp [r0, hx_norm])
    have hsplit : (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ r0.ofLp =
        z.ofLp - (t : 𝕜) • ((E - E i i • (1 : Matrix n n 𝕜)) *ᵥ Pi.single i 1) :=
      congrArg WithLp.ofLp (diagonal_sub_mulVec_eigResidual0_gener hx_norm hx_eq)
    rw [← h1, hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hPe]; rfl
  have hPz : ‖WithLp.toLp 2 (P *ᵥ z.ofLp)‖ ≤ ((‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) * ‖r0‖ :=
    (norm_pinv_diagonal_sub_mulVec_le hgap z).trans
      ((div_le_div_of_nonneg_right (norm_smul_sub_smul_orthProj_le_aux E i t (lam - d i) r0 r0)
        hgap.le).trans_eq (by ring))
  have hr0_le : ‖r0‖ ≤ ((‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) * ‖r0‖ + |t| * ‖colVec B i‖ := by
    nth_rw 1 [hr0_pinv]
    exact (norm_sub_le _ _).trans (add_le_add hPz (by rw [norm_smul, RCLike.norm_ofReal]))
  set u := 1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i
  exact (le_div_iff₀' (by rw [sub_pos, div_lt_one hgap]; exact hdom)).mpr (by
    linarith [show u * ‖r0‖ = ‖r0‖ - ((‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) * ‖r0‖ from by
      dsimp only [u]; ring])

private lemma norm_eigResidual1_le_sharp_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hdom : ‖lam - d i‖ + |t| * ‖E‖ < eigGap d i) :
    ‖eigResidual1 d E i t x‖ ≤
      (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
        (eigGap d i * (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i)) := by
  have hgap := eigGap_pos hd i; set r0 := eigResidual0 i x; set r1 := eigResidual1 d E i t x
  have h1 : eigGap d i * ‖r1‖ ≤ (‖lam - d i‖ + |t| * ‖E‖) * ‖r0‖ := by
    have hlow := eigGap_mul_norm_le_norm_diagonal_sub d (i := i) (v := r1) (by simp [r1, hx_norm])
    rw [diagonal_sub_mulVec_eigResidual1_gener hd hx_norm hx_eq] at hlow
    linarith [norm_smul_sub_smul_orthProj_le_aux E i t (lam - d i) r0 r0]
  rw [div_mul_eq_div_div, div_right_comm]
  exact (le_div_iff₀' hgap).mpr ((h1.trans (mul_le_mul_of_nonneg_left
    (norm_eigResidual0_le_sharp_gener hd hx_norm hx_eq hdom) (by positivity))).trans_eq (by ring))

/-- Non-asymptotic bounds on `‖r_i^{(0)}(t)‖` for a generic perturbation `E`. -/
theorem norm_eigResidual0_le_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖eigResidual0 i x‖ ≤
        (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) ∧
      (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) ≤
        (|t| * (‖E‖ / eigGap d i)) / (1 - 2 * |t| * (‖E‖ / eigGap d i)) := by
  have hgap := eigGap_pos hd i
  have hdelta := norm_sub_le_of_normalized_eigenpair_gener E hx_norm hx_eq hlam
  obtain ⟨hden_pos, hden_le⟩ := denom_gener_pos_and_le hgap hgap_lt hdelta
  exact ⟨norm_eigResidual0_le_sharp_gener hd hx_norm hx_eq (by linarith),
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_colVec_canonicalCommutatorPartner_le hd E i) (abs_nonneg t))
      hden_pos hden_le⟩

/-- Non-asymptotic bounds on `‖r_i^{(1)}(t)‖` for a generic perturbation `E`. -/
theorem norm_eigResidual1_le_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖eigResidual1 d E i t x‖ ≤
        (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (eigGap d i * (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i)) ∧
      (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (eigGap d i * (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i)) ≤
        (2 * (|t| * (‖E‖ / eigGap d i)) ^ 2) / (1 - 2 * |t| * (‖E‖ / eigGap d i)) := by
  have hgap := eigGap_pos hd i
  have hdelta := norm_sub_le_of_normalized_eigenpair_gener E hx_norm hx_eq hlam
  obtain ⟨hden_pos, hden_le⟩ := denom_gener_pos_and_le hgap hgap_lt hdelta
  refine ⟨norm_eigResidual1_le_sharp_gener hd hx_norm hx_eq (by linarith), ?_⟩
  have hnum_le : (|t| * (‖lam - d i‖ + |t| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖) /
      eigGap d i ≤ 2 * (|t| * (‖E‖ / eigGap d i)) ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith : ‖lam - d i‖ + |t| * ‖E‖ ≤ 2 * |t| * ‖E‖) (abs_nonneg t))
      (norm_colVec_canonicalCommutatorPartner_le hd E i) (norm_nonneg _) (by positivity))
      hgap.le).trans_eq (by ring)
  rw [← div_div]; exact div_le_div₀ (by positivity) hnum_le hden_pos hden_le

/-- Non-asymptotic quadratic eigenvalue shift bound on `‖lam - d i - t * E i i‖` for a generic
perturbation `E`. -/
theorem eigenvalue_sub_gener_le {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖lam - d i - (t : 𝕜) * E i i‖ ≤
        (|t| ^ 2 * ‖E‖ * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) ∧
      (|t| ^ 2 * ‖E‖ * ‖colVec (canonicalCommutatorPartner d E) i‖) /
          (1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i) ≤
        (|t| ^ 2 * ‖E‖ * (‖E‖ / eigGap d i)) / (1 - 2 * |t| * (‖E‖ / eigGap d i)) := by
  obtain ⟨hr0_sharp, hr0_rho⟩ := norm_eigResidual0_le_gener hd hx_norm hx_eq hgap_lt hlam
  have hstep : ‖lam - d i - (t : 𝕜) * E i i‖ ≤ |t| * ‖E‖ * ‖eigResidual0 i x‖ := by
    rw [eigenvalue_sub_add_mul_diag_eq hx_norm hx_eq, norm_mul, RCLike.norm_ofReal]
    exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (WithLp.toLp 2 (E *ᵥ
      (eigResidual0 i x).ofLp)) i).trans (E.l2_opNorm_mulVec _)) (abs_nonneg t)).trans_eq
      (mul_assoc _ _ _).symm
  have hnn : 0 ≤ |t| * ‖E‖ := by positivity
  exact ⟨hstep.trans ((mul_le_mul_of_nonneg_left hr0_sharp hnn).trans_eq (by ring)),
    ((mul_le_mul_of_nonneg_left hr0_rho hnn).trans_eq (by ring)).trans_eq' (by ring)⟩

/-- Non-asymptotic bounds on `‖genEigResidual2 d E i t x‖` for a generic perturbation `E`. -/
theorem norm_genEigResidual2_le_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap_lt : 2 * |t| * ‖E‖ < eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖genEigResidual2 d E i t x‖ ≤
        (‖lam - d i - (t : 𝕜) * E i i‖ *
            (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖ / eigGap d i) +
          (|t| ^ 2 * (‖lam - d i‖ + |t| * ‖E‖) * ‖E - E i i • (1 : Matrix n n 𝕜)‖ *
            ‖colVec (canonicalCommutatorPartner d E) i‖) / eigGap d i ^ 2) *
          (1 / (1 - 2 * |t| * ‖E‖ / eigGap d i)) ∧
      (‖lam - d i - (t : 𝕜) * E i i‖ *
            (|t| * ‖colVec (canonicalCommutatorPartner d E) i‖ / eigGap d i) +
          (|t| ^ 2 * (‖lam - d i‖ + |t| * ‖E‖) * ‖E - E i i • (1 : Matrix n n 𝕜)‖ *
            ‖colVec (canonicalCommutatorPartner d E) i‖) / eigGap d i ^ 2) *
          (1 / (1 - 2 * |t| * ‖E‖ / eigGap d i)) ≤
        (|t| * (‖lam - d i - (t : 𝕜) * E i i‖ / eigGap d i) * (‖E‖ / eigGap d i) +
          4 * (|t| * (‖E‖ / eigGap d i)) ^ 3) *
          (1 / (1 - 2 * |t| * (‖E‖ / eigGap d i))) := by
  have hgap := eigGap_pos hd i
  have hdelta := norm_sub_le_of_normalized_eigenpair_gener E hx_norm hx_eq hlam
  obtain ⟨hv_pos', hvu'⟩ := denom_gener_pos_and_le hgap hgap_lt hdelta
  set r0 := eigResidual0 i x; set r1 := eigResidual1 d E i t x
  set r2 := genEigResidual2 d E i t x; set B := canonicalCommutatorPartner d E
  set E' : Matrix n n 𝕜 := E - E i i • (1 : Matrix n n 𝕜); set dS := ‖lam - d i - (t : 𝕜) * E i i‖
  have hr2_step : ‖r2‖ ≤ (dS / eigGap d i) * ‖r0‖ + (|t| * ‖E'‖ / eigGap d i) * ‖r1‖ := by
    have hlow := eigGap_mul_norm_le_norm_diagonal_sub d (genEigResidual2_self d E t hx_norm)
    rw [diagonal_sub_mulVec_genEigResidual2 hd hx_norm hx_eq] at hlow
    have hdiv := (le_div_iff₀' hgap).mpr
      (hlow.trans (norm_smul_sub_smul_orthProj_le_aux E' i t (lam - d i - (t : 𝕜) * E i i) r0 r1))
    exact hdiv.trans_eq (by ring)
  set u := 1 - (‖lam - d i‖ + |t| * ‖E‖) / eigGap d i; set v := 1 - 2 * |t| * ‖E‖ / eigGap d i
  have hv_eq : v = 1 - 2 * |t| * (‖E‖ / eigGap d i) := by dsimp only [v]; ring
  have hv_pos : 0 < v := hv_eq ▸ hv_pos'
  have hmid : ‖r2‖ ≤ (dS * (|t| * ‖colVec B i‖ / eigGap d i) +
      (|t| ^ 2 * (‖lam - d i‖ + |t| * ‖E‖) * ‖E'‖ * ‖colVec B i‖) / eigGap d i ^ 2) * (1 / v) := by
    have ha := mul_le_mul_of_nonneg_left (norm_eigResidual0_le_sharp_gener hd hx_norm hx_eq
      (by linarith)) (by positivity : 0 ≤ dS / eigGap d i)
    have hb := mul_le_mul_of_nonneg_left (norm_eigResidual1_le_sharp_gener hd hx_norm hx_eq
      (by linarith)) (by positivity : 0 ≤ |t| * ‖E'‖ / eigGap d i)
    have hstep1 : ‖r2‖ ≤ (dS * (|t| * ‖colVec B i‖ / eigGap d i) +
        (|t| ^ 2 * (‖lam - d i‖ + |t| * ‖E‖) * ‖E'‖ * ‖colVec B i‖) / eigGap d i ^ 2) * (1 / u) :=
      (hr2_step.trans (add_le_add ha hb)).trans_eq (by simp only [u, B]; field_simp [hgap.ne'])
    exact hstep1.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hv_pos
      (hv_eq ▸ hvu')) (by positivity))
  refine ⟨hmid, ?_⟩
  have hB := norm_colVec_canonicalCommutatorPartner_le hd E i
  have ht1 : dS * (|t| * ‖colVec B i‖ / eigGap d i) ≤
      |t| * (dS / eigGap d i) * (‖E‖ / eigGap d i) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (abs_nonneg t)) hgap.le) (norm_nonneg _)).trans_eq (by ring)
  have ht2 : (|t| ^ 2 * (‖lam - d i‖ + |t| * ‖E‖) * ‖E'‖ * ‖colVec B i‖) / eigGap d i ^ 2 ≤
      4 * (|t| * (‖E‖ / eigGap d i)) ^ 3 := by
    have hnum1 := mul_le_mul (by linarith : ‖lam - d i‖ + |t| * ‖E‖ ≤ 2 * |t| * ‖E‖)
      (norm_sub_diag_smul_one_le E i) (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_left hnum1 (sq_nonneg |t|))
      hB (norm_nonneg _) (by positivity)).trans_eq' (by ring)) (sq_nonneg (eigGap d i))).trans_eq
      (by ring)
  rw [← hv_eq]; exact mul_le_mul_of_nonneg_right (add_le_add ht1 ht2) (by positivity)

/-- Explicit non-asymptotic cubic bound on `‖genEigResidual2 d E i t x‖` under
`4 * |t| * ‖E‖ ≤ eigGap d i` and `‖lam - d i‖ ≤ eigGap d i / 2`. -/
theorem norm_genEigResidual2_cubic_le_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap4 : 4 * |t| * ‖E‖ ≤ eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    ‖genEigResidual2 d E i t x‖ ≤ (12 / eigGap d i ^ 3) * (|t| * ‖E‖) ^ 3 := by
  have hgap := eigGap_pos hd i
  have hgap2 : 2 * |t| * ‖E‖ < eigGap d i := by linarith [show 0 ≤ |t| * ‖E‖ by positivity]
  have hden := half_le_one_sub_two_mul_gener hgap hgap4
  have hinv : 1 / (1 - 2 * |t| * (‖E‖ / eigGap d i)) ≤ 2 := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden
  obtain ⟨hshift1, hshift2⟩ := eigenvalue_sub_gener_le hd hx_norm hx_eq hgap2 hlam
  obtain ⟨hr2_1, hr2_2⟩ := norm_genEigResidual2_le_gener hd hx_norm hx_eq hgap2 hlam
  set rho := ‖E‖ / eigGap d i
  have hshift_le : ‖lam - d i - (t : 𝕜) * E i i‖ / eigGap d i ≤ 2 * (|t| * rho) ^ 2 := by
    have hdiv : (|t| ^ 2 * ‖E‖ * rho) / (1 - 2 * |t| * rho) ≤ 2 * (|t| * rho) ^ 2 * eigGap d i :=
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ |t| ^ 2 * ‖E‖ * rho)
        (by norm_num : (0 : ℝ) < 1 / 2) hden).trans_eq (by simp only [rho]; field_simp [hgap.ne'])
    exact (div_le_iff₀ hgap).mpr (by linarith)
  have hnum : |t| * (‖lam - d i - (t : 𝕜) * E i i‖ / eigGap d i) * rho + 4 * (|t| * rho) ^ 3 ≤
      6 * (|t| * rho) ^ 3 := by
    have h2 : |t| * (‖lam - d i - (t : 𝕜) * E i i‖ / eigGap d i) * rho ≤ 2 * (|t| * rho) ^ 3 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift_le (abs_nonneg t))
        (by positivity : 0 ≤ rho)).trans_eq (by ring)
    linarith
  exact (hr2_1.trans hr2_2).trans ((mul_le_mul hnum hinv (by positivity) (by positivity)).trans_eq
    (by simp only [rho]; ring))

/-- Explicit non-asymptotic cubic remainder bound for `d i + t * E i i + t^2 * B(i, :) E(:, i)`
under `4 * |t| * ‖E‖ ≤ eigGap d i` and `‖lam - d i‖ ≤ eigGap d i / 2`. -/
theorem norm_eigenvalue_cubic_remainder_le_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} {i : n} {t : ℝ} {lam : 𝕜} {x : EuclideanSpace 𝕜 n} (hx_norm : x i = 1)
    (hx_eq : (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ x.ofLp = lam • x.ofLp)
    (hgap4 : 4 * |t| * ‖E‖ ≤ eigGap d i) (hlam : ‖lam - d i‖ ≤ eigGap d i / 2) :
    let B := canonicalCommutatorPartner d E
    ‖lam - (d i + (t : 𝕜) * E i i + (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜)‖ ≤
      (4 / eigGap d i ^ 2) * (|t| * ‖E‖) ^ 3 := by
  dsimp only; have hgap := eigGap_pos hd i
  have hgap2 : 2 * |t| * ‖E‖ < eigGap d i := by linarith [show 0 ≤ |t| * ‖E‖ by positivity]
  have hdelta := norm_sub_le_of_normalized_eigenpair_gener E hx_norm hx_eq hlam
  obtain ⟨hr0_1, hr0_2⟩ := norm_eigResidual0_le_gener hd hx_norm hx_eq hgap2 hlam
  have hr0_le : ‖eigResidual0 i x‖ ≤ 2 * |t| * ‖E‖ / eigGap d i :=
    (hr0_1.trans hr0_2).trans ((div_le_div_of_nonneg_left
      (by positivity : 0 ≤ |t| * (‖E‖ / eigGap d i)) (by norm_num : (0 : ℝ) < 1 / 2)
      (half_le_one_sub_two_mul_gener hgap hgap4)).trans_eq (by ring))
  set B := canonicalCommutatorPartner d E
  have hB_le := norm_rowVec_canonicalCommutatorPartner_le hd E i
  rw [eigenvalue_cubic_remainder_eq_gener hd hx_norm hx_eq]
  have ht1 : ‖(t : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp)⟫_𝕜‖ ≤
      (2 / eigGap d i ^ 2) * (|t| * ‖E‖) ^ 3 := by
    rw [norm_mul, norm_pow, RCLike.norm_ofReal]
    have hcs := (norm_inner_le_norm (𝕜 := 𝕜) (rowVec B i)
      (WithLp.toLp 2 (E *ᵥ (eigResidual0 i x).ofLp))).trans
      (mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec (eigResidual0 i x)) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hB_le
      (mul_le_mul_of_nonneg_left hr0_le (norm_nonneg E)) (by positivity) (by positivity)))
      (sq_nonneg |t|)).trans_eq (by ring)
  have ht2 : ‖(t : 𝕜) * (lam - d i) * ⟪rowVec B i, eigResidual0 i x⟫_𝕜‖ ≤
      (2 / eigGap d i ^ 2) * (|t| * ‖E‖) ^ 3 := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdelta (abs_nonneg t))
      ((norm_inner_le_norm (𝕜 := 𝕜) _ _).trans (mul_le_mul hB_le hr0_le (norm_nonneg _)
        (by positivity))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

end GenericNonAsymptoticBounds

/-! ### 4. Generic Shifted Eigenpair Branch and Asymptotic Expansions -/

section GenericBranchAndAsymptotics

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]

/-- Perturbed right eigenvector branch of `D + t • E` obtained by absorbing
`t • Matrix.diagPart E` into `D`. -/
@[expose] noncomputable def genEigBranchRightVec (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    EuclideanSpace 𝕜 n := eigBranchRightVec (fun j ↦ d j + (t : 𝕜) * E j j) (offDiagPart E) i t

/-- Definitional unfolding of `genEigBranchRightVec`. -/
theorem genEigBranchRightVec_def (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    genEigBranchRightVec d E i t =
      eigBranchRightVec (fun j ↦ d j + (t : 𝕜) * E j j) (offDiagPart E) i t := rfl

/-- Perturbed eigenvalue branch of `D + t • E` obtained by absorbing `t • Matrix.diagPart E`
into `D`. -/
@[expose] noncomputable def genEigBranchVal (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) : 𝕜 :=
  eigBranchVal (fun j ↦ d j + (t : 𝕜) * E j j) (offDiagPart E) i t

/-- Definitional unfolding of `genEigBranchVal`. -/
theorem genEigBranchVal_def (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    genEigBranchVal d E i t =
      eigBranchVal (fun j ↦ d j + (t : 𝕜) * E j j) (offDiagPart E) i t := rfl

/-- Perturbed left eigenvector branch of `D + t • E` obtained by absorbing `t • Matrix.diagPart E`
into `D`. -/
@[expose] noncomputable def genEigBranchLeftVec (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    EuclideanSpace 𝕜 n := eigBranchLeftVec (fun j ↦ d j + (t : 𝕜) * E j j) (offDiagPart E) i t

/-- Definitional unfolding of `genEigBranchLeftVec`. -/
theorem genEigBranchLeftVec_def (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    genEigBranchLeftVec d E i t =
      eigBranchLeftVec (fun j ↦ d j + (t : 𝕜) * E j j) (offDiagPart E) i t := rfl

/-- Normalization `(genEigBranchRightVec d E i t) i = 1`. -/
@[simp, grind =] theorem genEigBranchRightVec_apply_self (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n)
    (t : ℝ) : genEigBranchRightVec d E i t i = 1 := eigBranchRightVec_apply_self _ _ i t

/-- Normalization `(genEigBranchLeftVec d E i t) i = 1`. -/
@[simp, grind =] theorem genEigBranchLeftVec_apply_self (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n)
    (t : ℝ) : genEigBranchLeftVec d E i t i = 1 := eigBranchLeftVec_apply_self _ _ i t

/-- At `t = 0`, `genEigBranchRightVec d E i 0` is the `i`-th standard basis vector `e_i`. -/
@[simp] theorem genEigBranchRightVec_zero (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    genEigBranchRightVec d E i 0 = WithLp.toLp 2 (Pi.single i 1) :=
  eigBranchRightVec_zero _ _ i

/-- At `t = 0`, `genEigBranchLeftVec d E i 0` is the `i`-th standard basis vector `e_i`. -/
@[simp] theorem genEigBranchLeftVec_zero (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    genEigBranchLeftVec d E i 0 = WithLp.toLp 2 (Pi.single i 1) :=
  eigBranchLeftVec_zero _ _ i

/-- At `t = 0`, `genEigBranchVal d E i 0 = d i`. -/
@[simp] theorem genEigBranchVal_zero (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    genEigBranchVal d E i 0 = d i := by rw [genEigBranchVal_def, eigBranchVal_zero]; simp

/-- Spectral gap lower bound `eigGap d i - 2 * |t| * ‖E‖ ≤ eigGap (fun j ↦ d j + t * E j j) i`. -/
theorem eigGap_shiftedDiag_ge (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ) :
    eigGap d i - 2 * |t| * ‖E‖ ≤ eigGap (fun j ↦ d j + (t : 𝕜) * E j j) i := by
  conv_rhs => rw [eigGap_def]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  have hgap_le := eigGap_le_norm_sub d (Finset.mem_erase.mp hj).1
  have hpert : ‖(t : 𝕜) * (E i i - E j j)‖ ≤ 2 * |t| * ‖E‖ := by
    rw [norm_mul, RCLike.norm_ofReal]
    have hEij : ‖E i i - E j j‖ ≤ 2 * ‖E‖ := by
      linarith [norm_sub_le (E i i) (E j j), Matrix.norm_apply_le_l2_opNorm E i i,
        Matrix.norm_apply_le_l2_opNorm E j j]
    exact (mul_le_mul_of_nonneg_left hEij (abs_nonneg t)).trans_eq (by ring)
  have htri : ‖d i - d j‖ ≤
      ‖(d i + (t : 𝕜) * E i i) - (d j + (t : 𝕜) * E j j)‖ + ‖(t : 𝕜) * (E i i - E j j)‖ := by
    rw [show d i - d j = ((d i + (t : 𝕜) * E i i) - (d j + (t : 𝕜) * E j j)) -
      (t : 𝕜) * (E i i - E j j) by ring]; exact norm_sub_le _ _
  linarith

/-- Whenever `2 * |t| * ‖E‖ < eigGap d j` for every `j`, the shifted diagonal
`j ↦ d j + t * E j j` has pairwise distinct entries. -/
theorem pairwise_shiftedDiag_of_lt_eigGap {d : n → 𝕜} (E : Matrix n n 𝕜) {t : ℝ}
    (hgap : ∀ j : n, 2 * |t| * ‖E‖ < eigGap d j) :
    Pairwise (fun a b ↦ d a + (t : 𝕜) * E a a ≠ d b + (t : 𝕜) * E b b) := fun a b hab ↦ by
  have hpos : 0 < eigGap (fun j ↦ d j + (t : 𝕜) * E j j) a := by
    linarith [hgap a, eigGap_shiftedDiag_ge d E a t]
  exact sub_ne_zero.mp (norm_pos_iff.mp
    (hpos.trans_le (eigGap_le_norm_sub (fun j ↦ d j + (t : 𝕜) * E j j) hab.symm)))

private lemma shifted_contraction_lt (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (ht : 8 * |t| * ‖E‖ < eigGap d i) :
    3 * |t| * ‖offDiagPart E‖ < eigGap (fun j ↦ d j + (t : 𝕜) * E j j) i := by
  have h1 : 3 * |t| * ‖offDiagPart E‖ ≤ 6 * |t| * ‖E‖ :=
    (mul_le_mul_of_nonneg_left (norm_offDiagPart_le E) (by positivity)).trans_eq (by ring)
  linarith [eigGap_shiftedDiag_ge d E i t]

/-- Right eigenvector equation `(D + t • E) *ᵥ genEigBranchRightVec d E i t =`
`genEigBranchVal d E i t • genEigBranchRightVec d E i t` for distinct shifted diagonal and
`8 * |t| * ‖E‖ < eigGap d i`. -/
theorem genEigBranchRightVec_mulVec {d : n → 𝕜} (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (hdt : Pairwise (fun a b ↦ d a + (t : 𝕜) * E a a ≠ d b + (t : 𝕜) * E b b))
    (ht : 8 * |t| * ‖E‖ < eigGap d i) :
    (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ (genEigBranchRightVec d E i t).ofLp =
      (genEigBranchVal d E i t) • (genEigBranchRightVec d E i t).ofLp := by
  rw [diagonal_add_smul_eq_shifted_add_offDiag, genEigBranchRightVec_def, genEigBranchVal_def]
  exact eigBranchRightVec_mulVec hdt (offDiagPart_diag E) i (shifted_contraction_lt d E i ht)

/-- Left eigenvector equation `(D + t • E)ᴴ *ᵥ genEigBranchLeftVec d E i t =`
`star (genEigBranchVal d E i t) • genEigBranchLeftVec d E i t` for distinct shifted diagonal and
`8 * |t| * ‖E‖ < eigGap d i`. -/
theorem genEigBranchLeftVec_mulVec {d : n → 𝕜} (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (hdt : Pairwise (fun a b ↦ d a + (t : 𝕜) * E a a ≠ d b + (t : 𝕜) * E b b))
    (ht : 8 * |t| * ‖E‖ < eigGap d i) :
    (Matrix.diagonal d + (t : 𝕜) • E)ᴴ *ᵥ (genEigBranchLeftVec d E i t).ofLp =
      star (genEigBranchVal d E i t) • (genEigBranchLeftVec d E i t).ofLp := by
  rw [diagonal_add_smul_eq_shifted_add_offDiag, genEigBranchLeftVec_def, genEigBranchVal_def]
  exact eigBranchLeftVec_mulVec hdt (offDiagPart_diag E) i (shifted_contraction_lt d E i ht)

/-- Bauer–Fike bound `‖genEigBranchVal d E i t - d i‖ ≤ |t| * ‖E‖` for distinct shifted diagonal
and `8 * |t| * ‖E‖ < eigGap d i`. -/
theorem norm_genEigBranchVal_sub_le {d : n → 𝕜} (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (hdt : Pairwise (fun a b ↦ d a + (t : 𝕜) * E a a ≠ d b + (t : 𝕜) * E b b))
    (ht : 8 * |t| * ‖E‖ < eigGap d i) :
    ‖genEigBranchVal d E i t - d i‖ ≤ |t| * ‖E‖ := by
  have hshift' : ‖genEigBranchVal d E i t - (d i + (t : 𝕜) * E i i)‖ ≤ 2 * |t| * ‖E‖ :=
    (norm_eigBranchVal_sub_le hdt (offDiagPart_diag E) i (shifted_contraction_lt d E i ht)).trans
      ((mul_le_mul_of_nonneg_left (norm_offDiagPart_le E) (abs_nonneg t)).trans_eq (by ring))
  have hdiag_le : ‖(t : 𝕜) * E i i‖ ≤ |t| * ‖E‖ := by
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm E i i) (abs_nonneg t)
  have h3 : ‖genEigBranchVal d E i t - d i‖ ≤ 3 * |t| * ‖E‖ := by
    rw [show genEigBranchVal d E i t - d i =
      (genEigBranchVal d E i t - (d i + (t : 𝕜) * E i i)) + (t : 𝕜) * E i i by ring]
    linarith [norm_add_le (genEigBranchVal d E i t - (d i + (t : 𝕜) * E i i)) ((t : 𝕜) * E i i)]
  exact norm_sub_le_of_normalized_eigenpair_gener E (genEigBranchRightVec_apply_self d E i t)
    (genEigBranchRightVec_mulVec E i hdt ht) (by linarith [show 0 ≤ |t| * ‖E‖ by positivity])

private lemma eventually_small_and_half_gap {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {lam : ℝ → 𝕜}
    (hlam : (fun t : ℝ ↦ lam t - d i) =O[𝓝 0] fun t : ℝ ↦ t * ‖E‖) :
    ∀ᶠ t : ℝ in 𝓝 0, 4 * |t| * ‖E‖ ≤ eigGap d i ∧ ‖lam t - d i‖ ≤ eigGap d i / 2 := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hlam; have hgap := eigGap_pos hd i
  have h1 : IsOpen {t : ℝ | 4 * |t| * ‖E‖ < eigGap d i} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {t : ℝ | max C 0 * (|t| * ‖E‖) < eigGap d i / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hC, h1.mem_nhds (by simpa using hgap),
    h2.mem_nhds (by simpa using half_pos hgap)] with t htC ht1 ht2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg E)] at htC
  exact ⟨ht1.le, (htC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))).trans
    ht2.le⟩

private lemma eventually_shifted_branch_valid {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) :
    ∀ᶠ t : ℝ in 𝓝 0,
      Pairwise (fun a b ↦ d a + (t : 𝕜) * E a a ≠ d b + (t : 𝕜) * E b b) ∧
        8 * |t| * ‖E‖ < eigGap d i := by
  set minGap : ℝ := Finset.univ.inf' Finset.univ_nonempty (eigGap d)
  have hmin_pos : 0 < minGap := (Finset.lt_inf'_iff _).mpr fun j _ ↦ eigGap_pos hd j
  have h_open : IsOpen {t : ℝ | 8 * |t| * ‖E‖ < minGap} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [h_open.mem_nhds (by simpa using hmin_pos)] with t ht
  have hnn : 0 ≤ |t| * ‖E‖ := by positivity
  exact ⟨pairwise_shiftedDiag_of_lt_eigGap E fun j ↦
      by linarith [Finset.inf'_le (eigGap d) (Finset.mem_univ j)],
    by linarith [Finset.inf'_le (eigGap d) (Finset.mem_univ i)]⟩

private lemma isBigO_genEigBranchVal_sub {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) :
    (fun t : ℝ ↦ genEigBranchVal d E i t - d i) =O[𝓝 0] fun t : ℝ ↦ t * ‖E‖ := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_shifted_branch_valid hd E i] with t ht
  rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg E)]
  exact norm_genEigBranchVal_sub_le E i ht.1 ht.2

/-- Second-order generic eigenvector expansion `genEigResidual2 d E i t (x t) = O((t * ‖E‖)^3)`
as `t → 0` for any normalized eigenpair curve `(lam, x)` with `lam t - d i = O(t * ‖E‖)`. -/
theorem isBigO_genEigResidual2_gener {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {lam : ℝ → 𝕜} {x : ℝ → EuclideanSpace 𝕜 n}
    (hx_norm : ∀ᶠ t : ℝ in 𝓝 0, x t i = 1)
    (hx_eq : ∀ᶠ t : ℝ in 𝓝 0,
      (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ (x t).ofLp = lam t • (x t).ofLp)
    (hlam : (fun t : ℝ ↦ lam t - d i) =O[𝓝 0] fun t : ℝ ↦ t * ‖E‖) :
    (fun t : ℝ ↦ genEigResidual2 d E i t (x t)) =O[𝓝 0] fun t : ℝ ↦ (t * ‖E‖) ^ 3 := by
  refine Asymptotics.isBigO_iff.mpr ⟨12 / eigGap d i ^ 3, ?_⟩
  filter_upwards [hx_norm, hx_eq, eventually_small_and_half_gap hd E i hlam] with t hxn hxe hsm
  have hle := norm_genEigResidual2_cubic_le_gener hd hxn hxe hsm.1 hsm.2
  rwa [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (norm_nonneg E)]

/-- Generic eigenvalue expansion
`lam t = d i + t * E i i + t^2 * B(i, :) E(:, i) + O((t * ‖E‖)^3)` as `t → 0` for any
normalized eigenpair curve `(lam, x)` with `lam t - d i = O(t * ‖E‖)`. -/
theorem isBigO_eigBranchVal_cubic_remainder_gener {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (E : Matrix n n 𝕜) (i : n)
    {lam : ℝ → 𝕜} {x : ℝ → EuclideanSpace 𝕜 n}
    (hx_norm : ∀ᶠ t : ℝ in 𝓝 0, x t i = 1)
    (hx_eq : ∀ᶠ t : ℝ in 𝓝 0,
      (Matrix.diagonal d + (t : 𝕜) • E) *ᵥ (x t).ofLp = lam t • (x t).ofLp)
    (hlam : (fun t : ℝ ↦ lam t - d i) =O[𝓝 0] fun t : ℝ ↦ t * ‖E‖) :
    (fun t : ℝ ↦ lam t - (d i + (t : 𝕜) * E i i +
        (t : 𝕜) ^ 2 * ⟪rowVec (canonicalCommutatorPartner d E) i, colVec E i⟫_𝕜)) =O[𝓝 0]
      fun t : ℝ ↦ (t * ‖E‖) ^ 3 := by
  refine Asymptotics.isBigO_iff.mpr ⟨4 / eigGap d i ^ 2, ?_⟩
  filter_upwards [hx_norm, hx_eq, eventually_small_and_half_gap hd E i hlam] with t hxn hxe hsm
  have hle := norm_eigenvalue_cubic_remainder_le_gener hd hxn hxe hsm.1 hsm.2
  rwa [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (norm_nonneg E)]

/-- Second-order generic eigenvector expansion for the shifted branch `genEigBranchRightVec`:
`genEigResidual2 d E i t (genEigBranchRightVec d E i t) = O((t * ‖E‖)^3)` as `t → 0`. -/
theorem isBigO_genEigResidual2_genEigBranchRightVec {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (E : Matrix n n 𝕜) (i : n) :
    (fun t : ℝ ↦ genEigResidual2 d E i t (genEigBranchRightVec d E i t)) =O[𝓝 0]
      fun t : ℝ ↦ (t * ‖E‖) ^ 3 :=
  isBigO_genEigResidual2_gener hd E i
    (Filter.Eventually.of_forall fun t ↦ genEigBranchRightVec_apply_self d E i t)
    ((eventually_shifted_branch_valid hd E i).mono fun _ ht ↦
      genEigBranchRightVec_mulVec E i ht.1 ht.2)
    (isBigO_genEigBranchVal_sub hd E i)

/-- Cubic asymptotic eigenvalue expansion for the shifted branch `genEigBranchVal`:
`genEigBranchVal d E i t = d i + t * E i i + t^2 * B(i, :) E(:, i) + O((t * ‖E‖)^3)` as
`t → 0`. -/
theorem isBigO_genEigBranchVal_cubic_remainder {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (E : Matrix n n 𝕜) (i : n) :
    (fun t : ℝ ↦ genEigBranchVal d E i t - (d i + (t : 𝕜) * E i i +
        (t : 𝕜) ^ 2 * ⟪rowVec (canonicalCommutatorPartner d E) i, colVec E i⟫_𝕜)) =O[𝓝 0]
      fun t : ℝ ↦ (t * ‖E‖) ^ 3 :=
  isBigO_eigBranchVal_cubic_remainder_gener hd E i
    (Filter.Eventually.of_forall fun t ↦ genEigBranchRightVec_apply_self d E i t)
    ((eventually_shifted_branch_valid hd E i).mono fun _ ht ↦
      genEigBranchRightVec_mulVec E i ht.1 ht.2)
    (isBigO_genEigBranchVal_sub hd E i)

end GenericBranchAndAsymptotics

end Papers.arxiv_2602_22084
