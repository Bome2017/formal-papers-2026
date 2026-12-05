module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Optimal Item-Selection Criteria for Partitioned Ability Spaces

This module formalizes the Fisher-information-based item-selection criteria for multidimensional
computerized adaptive testing (MCAT) with intentional and nuisance ability dimensions, together
with verification of the regularity conditions for weighted A-optimality and rank-one matrix
identities for optimal design mixtures.

1. **Partitioned ability space (`Fin d_I ⊕ Fin d_N`)**: orthogonal decomposition
   `intentionalPart`, `nuisancePart`, `norm_sq_eq_add_parts`, and diagonal weight matrices
   `weightDiag`, `weightSqDiag` supporting all `d_I, d_N : ℕ` (including `d_N = 0`).
2. **Unified selection criteria**: `phiQ`, `phiCriterion`, `weightedAOptCriterion`,
   `dOptCriterion`, `aOptCriterion`, `asOptCriterion`, `dsOptCriterion`, block trace identities,
   and the small-weight limit `δ → 0⁺`.
3. **Regularity verification for weighted A-optimality**: convexity on the positive-definite cone,
   constant Fréchet derivative on symmetric matrices with continuous first and second Fréchet
   derivatives, Loewner monotonicity, exact condition-number bounds on `weightSqDiag`, and
   eigenvalue coercivity.
4. **Rank-one updates, strict convexity, and optimal mixtures**: Sherman–Morrison rank-1 update,
   exact one-step drop formula, algebraic tangent inequality, strict convexity of
   `M ↦ weightedAOptCriterion δ M⁻¹`, existence and uniqueness of the optimal mixture matrix
   `M_star` over spanning positive-semidefinite families, and a `2 × 2` (`1 + 1`) benchmark witness.

## Main declarations

- `Papers.«arxiv-2608.00201».intentionalPart`, `Papers.«arxiv-2608.00201».nuisancePart`,
  `Papers.«arxiv-2608.00201».norm_sq_eq_add_parts`, `Papers.«arxiv-2608.00201».weightDiag`,
  `Papers.«arxiv-2608.00201».weightSqDiag`.
- `Papers.«arxiv-2608.00201».phiQ`, `Papers.«arxiv-2608.00201».phiCriterion`,
  `Papers.«arxiv-2608.00201».weightedAOptCriterion`, `Papers.«arxiv-2608.00201».dOptCriterion`,
  `Papers.«arxiv-2608.00201».aOptCriterion`, `Papers.«arxiv-2608.00201».asOptCriterion`,
  `Papers.«arxiv-2608.00201».dsOptCriterion`, `Papers.«arxiv-2608.00201».phiCriterion_zero`,
  `Papers.«arxiv-2608.00201».weightedAOptCriterion_eq_trace_blocks`,
  `Papers.«arxiv-2608.00201».weightedAOptCriterion_eq_trace_mul`,
  `Papers.«arxiv-2608.00201».weightedAOptCriterion_eq_trace_sq`,
  `Papers.«arxiv-2608.00201».tendsto_phiCriterion_zero_right`.
- `Papers.«arxiv-2608.00201».weightedAOpt_convexOn_posDef`,
`Papers.«arxiv-2608.00201».weightedAOpt_hasFDerivAt`,
  `Papers.«arxiv-2608.00201».weightedAOpt_fderiv_eq`,
  `Papers.«arxiv-2608.00201».weightedAOpt_hasFDerivAt_fderiv`,
  `Papers.«arxiv-2608.00201».continuousOn_fderiv_weightedAOpt`,
  `Papers.«arxiv-2608.00201».continuousOn_fderiv_fderiv_weightedAOpt`,
  `Papers.«arxiv-2608.00201».weightedAOpt_monotone`,
  `Papers.«arxiv-2608.00201».conditionNumber_weightSqDiag_le`,
  `Papers.«arxiv-2608.00201».weightedAOpt_coercive`.
- `Papers.«arxiv-2608.00201».PosDef.add_vecMulVec`, `Papers.«arxiv-2608.00201».inv_add_vecMulVec`,
  `Papers.«arxiv-2608.00201».weightedAOpt_inv_sub_rankOne`,
  `Papers.«arxiv-2608.00201».weightedAOpt_inv_tangent_ineq`,
  `Papers.«arxiv-2608.00201».strictConvexOn_weightedAOpt_inv`,
  `Papers.«arxiv-2608.00201».existsUnique_optimalInfoMatrix_of_spanning`,
  `Papers.«arxiv-2608.00201».weightedAOpt_benchmark_one_one`.

## Source correspondence

- `main.tex`:
  - `\label{sub:itemselection}` (`\label{e:decomp}`, `\label{e:d-optimal}`, `\label{e:a-optimal}`,
    `\label{e:selection}`, `\label{e:wa-optimal}`, `\label{e:as-optimal}`, `\label{e:ds-optimal}`):
    partitioned space, `phiQ`, `phiCriterion`, and specialized optimality criteria.
  - `\label{c:c5}` and `\label{lemma:lemma1}`: convexity, Fréchet derivatives, Loewner
    monotonicity, condition number bound, and coercivity of `weightedAOptCriterion δ`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Topology
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2608_00201


/-! ### 1. Partitioned Ability Space and Weight Matrices -/

section PartitionedAbility

variable {d_I d_N : ℕ}

/-- Projection of a partitioned ability vector onto its `d_I` intentional dimensions. -/
def intentionalPart (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : EuclideanSpace ℝ (Fin d_I) :=
  WithLp.toLp 2 (fun i ↦ θ (Sum.inl i))

theorem intentionalPart_def (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    intentionalPart θ = WithLp.toLp 2 (fun i ↦ θ (Sum.inl i)) := rfl

@[simp, grind =]
theorem intentionalPart_apply (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (i : Fin d_I) :
    intentionalPart θ i = θ (Sum.inl i) := rfl

@[simp] theorem intentionalPart_zero :
    intentionalPart (0 : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) = 0 := by ext i; simp

@[simp] theorem intentionalPart_add (θ₁ θ₂ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    intentionalPart (θ₁ + θ₂) = intentionalPart θ₁ + intentionalPart θ₂ := by ext i; simp

@[simp] theorem intentionalPart_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    intentionalPart (c • θ) = c • intentionalPart θ := by ext i; simp

/-- Projection of a partitioned ability vector onto its `d_N` nuisance dimensions. -/
def nuisancePart (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : EuclideanSpace ℝ (Fin d_N) :=
  WithLp.toLp 2 (fun j ↦ θ (Sum.inr j))

theorem nuisancePart_def (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    nuisancePart θ = WithLp.toLp 2 (fun j ↦ θ (Sum.inr j)) := rfl

@[simp, grind =]
theorem nuisancePart_apply (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (j : Fin d_N) :
    nuisancePart θ j = θ (Sum.inr j) := rfl

@[simp] theorem nuisancePart_zero :
    nuisancePart (0 : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) = 0 := by ext j; simp

@[simp] theorem nuisancePart_add (θ₁ θ₂ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    nuisancePart (θ₁ + θ₂) = nuisancePart θ₁ + nuisancePart θ₂ := by ext j; simp

@[simp] theorem nuisancePart_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    nuisancePart (c • θ) = c • nuisancePart θ := by ext j; simp

/-- Orthogonal Pythagorean decomposition of squared Euclidean norm into intentional and nuisance
parts for all `d_I, d_N : ℕ` (including `d_N = 0`). -/
theorem norm_sq_eq_add_parts (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    ‖θ‖ ^ 2 = ‖intentionalPart θ‖ ^ 2 + ‖nuisancePart θ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs,
    intentionalPart_apply, nuisancePart_apply]

end PartitionedAbility

section WeightMatrices

/-- Diagonal weight matrix `W_δ = diag(1, ..., 1, √δ, ..., √δ)` on `Fin d_I ⊕ Fin d_N`. -/
def weightDiag (d_I d_N : ℕ) (δ : ℝ) : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ Real.sqrt δ))

theorem weightDiag_def (d_I d_N : ℕ) (δ : ℝ) :
    weightDiag d_I d_N δ =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ Real.sqrt δ)) := rfl

@[simp, grind =]
theorem weightDiag_apply (d_I d_N : ℕ) (δ : ℝ) (i j : Fin d_I ⊕ Fin d_N) :
    weightDiag d_I d_N δ i j =
      if i = j then Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ Real.sqrt δ) i else 0 := by
  simp [weightDiag_def, Matrix.diagonal_apply]

@[simp] theorem weightDiag_toBlocks₁₁ (d_I d_N : ℕ) (δ : ℝ) :
    (weightDiag d_I d_N δ).toBlocks₁₁ = 1 := by
  rw [weightDiag_def, Matrix.toBlocks₁₁_diagonal]; rfl

@[simp] theorem weightDiag_toBlocks₁₂ (d_I d_N : ℕ) (δ : ℝ) :
    (weightDiag d_I d_N δ).toBlocks₁₂ = 0 := by rw [weightDiag_def, Matrix.toBlocks₁₂_diagonal]

@[simp] theorem weightDiag_toBlocks₂₁ (d_I d_N : ℕ) (δ : ℝ) :
    (weightDiag d_I d_N δ).toBlocks₂₁ = 0 := by rw [weightDiag_def, Matrix.toBlocks₂₁_diagonal]

@[simp] theorem weightDiag_toBlocks₂₂ (d_I d_N : ℕ) (δ : ℝ) :
    (weightDiag d_I d_N δ).toBlocks₂₂ = Real.sqrt δ • 1 := by
  rw [weightDiag_def, Matrix.toBlocks₂₂_diagonal]
  ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]

@[simp] theorem weightDiag_one (d_I d_N : ℕ) : weightDiag d_I d_N 1 = 1 := by
  rw [weightDiag_def, Real.sqrt_one]
  ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]

/-- Squared diagonal weight matrix `W_δ^2 = diag(1, ..., 1, δ, ..., δ)` on `Fin d_I ⊕ Fin d_N`. -/
def weightSqDiag (d_I d_N : ℕ) (δ : ℝ) : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ))

theorem weightSqDiag_def (d_I d_N : ℕ) (δ : ℝ) :
    weightSqDiag d_I d_N δ = Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ)) := rfl

@[simp, grind =]
theorem weightSqDiag_apply (d_I d_N : ℕ) (δ : ℝ) (i j : Fin d_I ⊕ Fin d_N) :
    weightSqDiag d_I d_N δ i j =
      if i = j then Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i else 0 := by
  simp [weightSqDiag_def, Matrix.diagonal_apply]

@[simp] theorem weightSqDiag_toBlocks₁₁ (d_I d_N : ℕ) (δ : ℝ) :
    (weightSqDiag d_I d_N δ).toBlocks₁₁ = 1 := by
  rw [weightSqDiag_def, Matrix.toBlocks₁₁_diagonal]; rfl

@[simp] theorem weightSqDiag_toBlocks₁₂ (d_I d_N : ℕ) (δ : ℝ) :
    (weightSqDiag d_I d_N δ).toBlocks₁₂ = 0 := by rw [weightSqDiag_def, Matrix.toBlocks₁₂_diagonal]

@[simp] theorem weightSqDiag_toBlocks₂₁ (d_I d_N : ℕ) (δ : ℝ) :
    (weightSqDiag d_I d_N δ).toBlocks₂₁ = 0 := by rw [weightSqDiag_def, Matrix.toBlocks₂₁_diagonal]

@[simp] theorem weightSqDiag_toBlocks₂₂ (d_I d_N : ℕ) (δ : ℝ) :
    (weightSqDiag d_I d_N δ).toBlocks₂₂ = δ • 1 := by
  rw [weightSqDiag_def, Matrix.toBlocks₂₂_diagonal]
  ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]

@[simp] theorem weightSqDiag_one (d_I d_N : ℕ) : weightSqDiag d_I d_N 1 = 1 := by
  rw [weightSqDiag_def]; ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]

/-- Squaring `weightDiag d_I d_N δ` recovers `weightSqDiag d_I d_N δ` for `0 ≤ δ`. -/
theorem weightDiag_mul_weightDiag {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    weightDiag d_I d_N δ * weightDiag d_I d_N δ = weightSqDiag d_I d_N δ := by
  rw [weightDiag_def, weightSqDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; cases i <;> simp [Real.mul_self_sqrt hδ]

/-- The diagonal weight matrix `weightDiag d_I d_N δ` is real symmetric (`IsHermitian`). -/
theorem weightDiag_isHermitian (d_I d_N : ℕ) (δ : ℝ) : (weightDiag d_I d_N δ).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- The squared diagonal weight matrix `weightSqDiag d_I d_N δ` is real symmetric
(`IsHermitian`). -/
theorem weightSqDiag_isHermitian (d_I d_N : ℕ) (δ : ℝ) :
    (weightSqDiag d_I d_N δ).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- `weightDiag d_I d_N δ` is positive semidefinite for every `δ : ℝ` (via `Real.sqrt_nonneg`). -/
theorem weightDiag_posSemidef {d_I d_N : ℕ} (δ : ℝ) : (weightDiag d_I d_N δ).PosSemidef := by
  rw [weightDiag_def, Matrix.posSemidef_diagonal_iff]
  intro i; cases i <;> simp [Real.sqrt_nonneg]

/-- `weightDiag d_I d_N δ` is positive definite for `0 < δ`. -/
theorem weightDiag_posDef {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (weightDiag d_I d_N δ).PosDef := by
  rw [weightDiag_def, Matrix.posDef_diagonal_iff]
  intro i; cases i <;> simp [Real.sqrt_pos.mpr hδ]

/-- `weightSqDiag d_I d_N δ` is positive semidefinite for `0 ≤ δ`. -/
theorem weightSqDiag_posSemidef {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (weightSqDiag d_I d_N δ).PosSemidef := by
  rw [weightSqDiag_def, Matrix.posSemidef_diagonal_iff]
  intro i; cases i <;> simp [hδ]

/-- `weightSqDiag d_I d_N δ` is positive definite for `0 < δ`. -/
theorem weightSqDiag_posDef {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (weightSqDiag d_I d_N δ).PosDef := by
  rw [weightSqDiag_def, Matrix.posDef_diagonal_iff]
  intro i; cases i <;> simp [hδ]

/-- Explicit diagonal inverse of `weightSqDiag d_I d_N δ` for `δ ≠ 0`. -/
theorem inv_weightSqDiag {d_I d_N : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    (weightSqDiag d_I d_N δ)⁻¹ = Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ⁻¹)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [weightSqDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; cases i <;> simp [hδ]

/-- Weighted Euclidean squared norm `‖θ_I‖^2 + δ * ‖θ_N‖^2` expressed as the quadratic form of
`weightSqDiag d_I d_N δ`. -/
theorem norm_sq_add_smul_parts_eq_inner_weightSqDiag {d_I d_N : ℕ} (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    ‖intentionalPart θ‖ ^ 2 + δ * ‖nuisancePart θ‖ ^ 2 =
      ⟪θ, (weightSqDiag d_I d_N δ).toEuclideanLin θ⟫_ℝ := by
  have hinner : ⟪θ, (weightSqDiag d_I d_N δ).toEuclideanLin θ⟫_ℝ =
      θ.ofLp ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ θ.ofLp) := by
    simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      Matrix.inner_toEuclideanCLM (weightSqDiag d_I d_N δ) θ θ
  rw [hinner]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, intentionalPart_apply,
    nuisancePart_apply, weightSqDiag_def, Matrix.mulVec_diagonal, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

end WeightMatrices

/-! ### 2. Unified Selection Criteria and Block Trace Identities -/

section SelectionCriteria

/-- Kiefer's `φ_q` optimality functional: `log det M` for `q = 0` and `(tr(M ^ q)) ^ (1 / q)`
for `q ≠ 0` (using the continuous functional calculus real power `CFC.rpow`). -/
def phiQ {κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℝ) (M : Matrix κ κ ℝ) : ℝ :=
  if q = 0 then Real.log M.det else (Matrix.trace (CFC.rpow M q)) ^ (1 / q)

theorem phiQ_def {κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℝ) (M : Matrix κ κ ℝ) :
    phiQ q M = if q = 0 then Real.log M.det else (Matrix.trace (CFC.rpow M q)) ^ (1 / q) := rfl

@[simp, grind =]
theorem phiQ_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) :
    phiQ 0 M = Real.log M.det := by simp [phiQ_def]

theorem phiQ_of_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {q : ℝ} (hq : q ≠ 0)
    (M : Matrix κ κ ℝ) :
    phiQ q M = (Matrix.trace (CFC.rpow M q)) ^ (1 / q) := by simp [phiQ_def, hq]

@[simp, grind =]
theorem phiQ_one {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosSemidef) : phiQ 1 M = M.trace := by
  rw [phiQ_of_ne_zero one_ne_zero, CFC.rpow_eq_pow, CFC.rpow_one M hM.nonneg, div_one,
    Real.rpow_one]

/-- Spectral eigenvalue representation of `phiQ q M` for `q ≠ 0` and positive-semidefinite `M`.
-/
theorem phiQ_eq_sum_eigenvalues_rpow {κ : Type*} [Fintype κ] [DecidableEq κ] {q : ℝ}
    (hq : q ≠ 0) {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    phiQ q M = (∑ i : κ, (hM.isHermitian.eigenvalues i) ^ q) ^ (1 / q) := by
  rw [phiQ_of_ne_zero hq, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hM.nonneg,
    hM.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]

/-- Unified partitioned selection criterion
`Φ_{q, δ}(S) = (1 - δ) * φ_q(S_II) + δ * φ_q(S)`. -/
def phiCriterion {d_I d_N : ℕ} (q δ : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) : ℝ :=
  (1 - δ) * phiQ q S.toBlocks₁₁ + δ * phiQ q S

theorem phiCriterion_def {d_I d_N : ℕ} (q δ : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    phiCriterion q δ S = (1 - δ) * phiQ q S.toBlocks₁₁ + δ * phiQ q S := rfl

@[simp, grind =]
theorem phiCriterion_zero {d_I d_N : ℕ} (δ : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    phiCriterion 0 δ S = (1 - δ) * Real.log S.toBlocks₁₁.det + δ * Real.log S.det := by
  simp [phiCriterion_def]

@[simp, grind =]
theorem phiCriterion_zero_right {d_I d_N : ℕ} (q : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    phiCriterion q 0 S = phiQ q S.toBlocks₁₁ := by simp [phiCriterion_def]

@[simp, grind =]
theorem phiCriterion_one_right {d_I d_N : ℕ} (q : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    phiCriterion q 1 S = phiQ q S := by simp [phiCriterion_def]

/-- Weighted A-optimality criterion `Φ_{1, δ}(S)`. -/
def weightedAOptCriterion {d_I d_N : ℕ} (δ : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) : ℝ :=
  phiCriterion 1 δ S

theorem weightedAOptCriterion_def {d_I d_N : ℕ} (δ : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    weightedAOptCriterion δ S = phiCriterion 1 δ S := rfl

@[simp, grind =]
theorem weightedAOptCriterion_zero {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    weightedAOptCriterion 0 S = phiQ 1 S.toBlocks₁₁ := by simp [weightedAOptCriterion_def]

@[simp, grind =]
theorem weightedAOptCriterion_one {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    weightedAOptCriterion 1 S = phiQ 1 S := by simp [weightedAOptCriterion_def]

/-- D-optimality determinant criterion `det(S)`. -/
def dOptCriterion {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) : ℝ := S.det

theorem dOptCriterion_def {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) :
    dOptCriterion S = S.det := rfl

@[simp, grind =]
theorem dOptCriterion_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    dOptCriterion (1 : Matrix κ κ ℝ) = 1 := by simp [dOptCriterion_def]

/-- A-optimality trace criterion `tr(S)`. -/
def aOptCriterion {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) : ℝ := S.trace

theorem aOptCriterion_def {κ : Type*} [Fintype κ] (S : Matrix κ κ ℝ) :
    aOptCriterion S = S.trace := rfl

@[simp, grind =]
theorem aOptCriterion_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    aOptCriterion (1 : Matrix κ κ ℝ) = Fintype.card κ := by simp [aOptCriterion_def]

/-- `A_s`-optimality criterion `tr(S_II)` targeting intentional dimensions. -/
def asOptCriterion {d_I d_N : ℕ} (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) : ℝ :=
  S.toBlocks₁₁.trace

theorem asOptCriterion_def {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    asOptCriterion S = S.toBlocks₁₁.trace := rfl

@[simp, grind =]
theorem asOptCriterion_one (d_I d_N : ℕ) :
    asOptCriterion (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) = d_I := by
  have h1 : (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  simp [asOptCriterion_def, h1]

/-- `D_s`-optimality criterion `det(S_II)` targeting intentional dimensions. -/
def dsOptCriterion {d_I d_N : ℕ} (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) : ℝ :=
  S.toBlocks₁₁.det

theorem dsOptCriterion_def {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    dsOptCriterion S = S.toBlocks₁₁.det := rfl

@[simp, grind =]
theorem dsOptCriterion_one (d_I d_N : ℕ) :
    dsOptCriterion (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) = 1 := by
  have h1 : (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  simp [dsOptCriterion_def, h1]

/-- At `q = 0` and `δ = 1`, `phiCriterion` equals `Real.log (dOptCriterion S)`. -/
theorem phiCriterion_zero_one {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    phiCriterion 0 1 S = Real.log (dOptCriterion S) := by simp [dOptCriterion_def]

/-- At `q = 0` and `δ = 0`, `phiCriterion` equals `Real.log (dsOptCriterion S)`. -/
theorem phiCriterion_zero_zero {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    phiCriterion 0 0 S = Real.log (dsOptCriterion S) := by simp [dsOptCriterion_def]

/-- On positive-definite matrices, `dOptCriterion` and `phiCriterion 0 1` define the same
order. -/
theorem dOptCriterion_le_iff_phiCriterion_zero_one {d_I d_N : ℕ}
    {S₁ S₂ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    dOptCriterion S₁ ≤ dOptCriterion S₂ ↔ phiCriterion 0 1 S₁ ≤ phiCriterion 0 1 S₂ := by
  rw [phiCriterion_zero_one, phiCriterion_zero_one, dOptCriterion_def, dOptCriterion_def,
    Real.log_le_log_iff h₁.det_pos h₂.det_pos]

/-- On positive-definite matrices, `dsOptCriterion` and `phiCriterion 0 0` define the same
order. -/
theorem dsOptCriterion_le_iff_phiCriterion_zero_zero {d_I d_N : ℕ}
    {S₁ S₂ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    dsOptCriterion S₁ ≤ dsOptCriterion S₂ ↔ phiCriterion 0 0 S₁ ≤ phiCriterion 0 0 S₂ := by
  have h₁' : S₁.toBlocks₁₁.PosDef := h₁.submatrix Sum.inl_injective
  have h₂' : S₂.toBlocks₁₁.PosDef := h₂.submatrix Sum.inl_injective
  rw [phiCriterion_zero_zero, phiCriterion_zero_zero, dsOptCriterion_def, dsOptCriterion_def,
    Real.log_le_log_iff h₁'.det_pos h₂'.det_pos]

/-- At `δ = 1`, `weightedAOptCriterion` coincides with `aOptCriterion` on positive-semidefinite
matrices. -/
theorem weightedAOptCriterion_one_eq_aOptCriterion {d_I d_N : ℕ}
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    weightedAOptCriterion 1 S = aOptCriterion S := by
  rw [weightedAOptCriterion_one, phiQ_one hS, aOptCriterion_def]

/-- At `δ = 0`, `weightedAOptCriterion` coincides with `asOptCriterion` on positive-semidefinite
matrices. -/
theorem weightedAOptCriterion_zero_eq_asOptCriterion {d_I d_N : ℕ}
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    weightedAOptCriterion 0 S = asOptCriterion S := by
  rw [weightedAOptCriterion_zero, phiQ_one hS.toBlocks₁₁, asOptCriterion_def]

private lemma trace_eq_trace_blocks {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    S.trace = S.toBlocks₁₁.trace + S.toBlocks₂₂.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

/-- Block trace decomposition `Φ_{1, δ}(S) = tr(S_II) + δ * tr(S_NN)` for positive-semidefinite
matrices. -/
theorem weightedAOptCriterion_eq_trace_blocks {d_I d_N : ℕ} (δ : ℝ)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    weightedAOptCriterion δ S = S.toBlocks₁₁.trace + δ * S.toBlocks₂₂.trace := by
  rw [weightedAOptCriterion_def, phiCriterion_def, phiQ_one hS.toBlocks₁₁, phiQ_one hS,
    trace_eq_trace_blocks]
  ring

/-- Weighted trace formula `Φ_{1, δ}(S) = tr(W_δ^2 * S)` for positive-semidefinite matrices. -/
theorem weightedAOptCriterion_eq_trace_mul {d_I d_N : ℕ} (δ : ℝ)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    weightedAOptCriterion δ S = (weightSqDiag d_I d_N δ * S).trace := by
  rw [weightedAOptCriterion_eq_trace_blocks δ hS]
  simp only [weightSqDiag_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum,
    Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply]

/-- Symmetric sandwich trace formula `Φ_{1, δ}(S) = tr(W_δ * S * W_δ)` for `0 ≤ δ` and
positive-semidefinite `S`. -/
theorem weightedAOptCriterion_eq_trace_sq {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    weightedAOptCriterion δ S = (weightDiag d_I d_N δ * S * weightDiag d_I d_N δ).trace := by
  rw [weightedAOptCriterion_eq_trace_mul δ hS, Matrix.trace_mul_cycle,
    weightDiag_mul_weightDiag hδ]

/-- Endpoint limit `Φ_{q, δ}(S) → φ_q(S_II)` as `δ → 0⁺`. -/
theorem tendsto_phiCriterion_zero_right {d_I d_N : ℕ} (q : ℝ)
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    Tendsto (fun δ ↦ phiCriterion q δ S) (𝓝[>] 0) (𝓝 (phiQ q S.toBlocks₁₁)) := by
  have hcont : Continuous fun δ : ℝ ↦ phiCriterion q δ S := by
    simp only [phiCriterion_def]; fun_prop
  simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

/-- Endpoint limit `Φ_{1, δ}(S) → A_s(S)` as `δ → 0⁺` for positive-semidefinite `S`. -/
theorem tendsto_weightedAOptCriterion_zero_right {d_I d_N : ℕ}
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    Tendsto (fun δ ↦ weightedAOptCriterion δ S) (𝓝[>] 0) (𝓝 (asOptCriterion S)) := by
  simpa [weightedAOptCriterion_def, phiQ_one hS.toBlocks₁₁, asOptCriterion_def] using
    tendsto_phiCriterion_zero_right 1 S

/-- Endpoint limit `Φ_{0, δ}(S) → log D_s(S)` as `δ → 0⁺`. -/
theorem tendsto_phiCriterion_zero_zero_right {d_I d_N : ℕ}
    (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    Tendsto (fun δ ↦ phiCriterion 0 δ S) (𝓝[>] 0) (𝓝 (Real.log (dsOptCriterion S))) := by
  simpa [phiQ_zero, dsOptCriterion_def] using tendsto_phiCriterion_zero_right 0 S

end SelectionCriteria

/-! ### 3. Regularity Verification for Weighted A-Optimality (Condition B.5) -/

section RegularityB5

private lemma convex_setOfPred_posSemidef {ι : Type*} :
    Convex ℝ {A : Matrix ι ι ℝ | A.PosSemidef} :=
  fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)

/-- Weighted A-optimality is convex (in fact affine) on the positive-semidefinite cone. -/
theorem weightedAOpt_convexOn_posSemidef {d_I d_N : ℕ} (δ : ℝ) :
    ConvexOn ℝ {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | S.PosSemidef}
      (weightedAOptCriterion δ) := by
  refine ⟨convex_setOfPred_posSemidef, fun S₁ h₁ S₂ h₂ a b ha hb _ ↦ ?_⟩
  have hcomb : (a • S₁ + b • S₂).PosSemidef := (h₁.smul ha).add (h₂.smul hb)
  rw [weightedAOptCriterion_eq_trace_mul δ hcomb, weightedAOptCriterion_eq_trace_mul δ h₁,
    weightedAOptCriterion_eq_trace_mul δ h₂, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Weighted A-optimality is convex on the positive-definite cone `{S | S.PosDef}`. -/
theorem weightedAOpt_convexOn_posDef {d_I d_N : ℕ} (δ : ℝ) :
    ConvexOn ℝ {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | S.PosDef}
      (weightedAOptCriterion δ) :=
  ⟨TauCeti.convex_setOfPred_posDef, fun _ h₁ _ h₂ _ _ ha hb hab ↦
    (weightedAOpt_convexOn_posSemidef δ).2 h₁.posSemidef h₂.posSemidef ha hb hab⟩

/-- Ambient continuous linear functional `H ↦ tr(W_δ^2 * H)` giving the derivative of
`weightedAOptCriterion δ`. -/
def weightedAOptAmbientDerivCLM (d_I d_N : ℕ) (δ : ℝ) :
    Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ →L[ℝ] ℝ where
  toFun H := (weightSqDiag d_I d_N δ * H).trace
  map_add' H₁ H₂ := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c H := by simp
  cont := by unfold Matrix.trace; fun_prop

@[simp, grind =]
theorem weightedAOptAmbientDerivCLM_apply (d_I d_N : ℕ) (δ : ℝ)
    (H : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    weightedAOptAmbientDerivCLM d_I d_N δ H = (weightSqDiag d_I d_N δ * H).trace := rfl

/-- Constant Fréchet derivative functional `H ↦ tr(W_δ^2 * H)` restricted to symmetric matrices
`selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)`. -/
def weightedAOptDerivCLM (d_I d_N : ℕ) (δ : ℝ) :
    selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) →L[ℝ] ℝ where
  toFun H := (weightSqDiag d_I d_N δ * (H : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)).trace
  map_add' H₁ H₂ := by simp [Matrix.mul_add]
  map_smul' c H := by simp
  cont := (weightedAOptAmbientDerivCLM d_I d_N δ).continuous.comp continuous_subtype_val

@[simp, grind =]
theorem weightedAOptDerivCLM_apply (d_I d_N : ℕ) (δ : ℝ)
    (H : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)) :
    weightedAOptDerivCLM d_I d_N δ H =
      (weightSqDiag d_I d_N δ * (H : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)).trace :=
  rfl

/-- Explicit Fréchet derivative of `weightedAOptCriterion δ` on the open cone of positive-definite
symmetric matrices in `selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)`. -/
theorem weightedAOpt_hasFDerivAt {d_I d_N : ℕ} (δ : ℝ)
    {S : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)}
    (hS : (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
        weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ))
      (weightedAOptDerivCLM d_I d_N δ) S := by
  have hmem :
      {X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) |
        (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} ∈ 𝓝 S :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hS
  refine (weightedAOptDerivCLM d_I d_N δ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with X hX
  exact weightedAOptCriterion_eq_trace_mul δ hX.posSemidef

/-- Evaluation of `fderiv ℝ` of `weightedAOptCriterion δ` on the positive-definite symmetric
cone. -/
theorem weightedAOpt_fderiv_eq {d_I d_N : ℕ} (δ : ℝ)
    {S : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)}
    (hS : (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef) :
    fderiv ℝ
      (fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
        weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)) S =
      weightedAOptDerivCLM d_I d_N δ :=
  (weightedAOpt_hasFDerivAt δ hS).fderiv

/-- The second Fréchet derivative of `weightedAOptCriterion δ` on the positive-definite symmetric
cone vanishes identically. -/
theorem weightedAOpt_hasFDerivAt_fderiv {d_I d_N : ℕ} (δ : ℝ)
    {S : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)}
    (hS : (S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef) :
    HasFDerivAt
      (fderiv ℝ
        (fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
          weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)))
      (0 : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) →L[ℝ]
        (selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) →L[ℝ] ℝ)) S := by
  have hmem :
      {X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) |
        (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} ∈ 𝓝 S :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds hS
  refine (hasFDerivAt_const (weightedAOptDerivCLM d_I d_N δ) S).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with X hX
  exact weightedAOpt_fderiv_eq δ hX

/-- Continuity of the first Fréchet derivative on `{S : selfAdjoint _ | S.PosDef}`. -/
theorem continuousOn_fderiv_weightedAOpt {d_I d_N : ℕ} (δ : ℝ) :
    ContinuousOn
      (fderiv ℝ
        (fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
          weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)))
      {X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) |
        (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} :=
  continuousOn_const.congr fun _ hX ↦ weightedAOpt_fderiv_eq δ hX

/-- Continuity of the second Fréchet derivative on `{S : selfAdjoint _ | S.PosDef}`. -/
theorem continuousOn_fderiv_fderiv_weightedAOpt {d_I d_N : ℕ} (δ : ℝ) :
    ContinuousOn
      (fderiv ℝ (fderiv ℝ
        (fun X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
          weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ))))
      {X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) |
        (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} :=
  continuousOn_const.congr fun _ hX ↦ (weightedAOpt_hasFDerivAt_fderiv δ hX).fderiv

/-- Within-cone Fréchet derivative of `weightedAOptCriterion δ` on `{M | M.PosDef}` in the ambient
matrix space. -/
theorem weightedAOpt_hasFDerivWithinAt {d_I d_N : ℕ} (δ : ℝ)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosDef) :
    HasFDerivWithinAt (weightedAOptCriterion δ) (weightedAOptAmbientDerivCLM d_I d_N δ)
      {M : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | M.PosDef} S :=
  (weightedAOptAmbientDerivCLM d_I d_N δ).hasFDerivWithinAt.congr
    (fun _ hM ↦ weightedAOptCriterion_eq_trace_mul δ hM.posSemidef)
    (weightedAOptCriterion_eq_trace_mul δ hS.posSemidef)

/-- Directional derivative of `t ↦ weightedAOptCriterion δ (S + t • H)` at `t = 0` for
positive-definite `S` and symmetric `H`. -/
theorem weightedAOpt_hasDerivAt_add_smul {d_I d_N : ℕ} (δ : ℝ)
    {S H : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosDef)
    (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ weightedAOptCriterion δ (S + t • H))
      ((weightSqDiag d_I d_N δ * H).trace) 0 := by
  let Ss : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :=
    ⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩
  let Hs : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :=
    ⟨H, isHermitian_iff_isSelfAdjoint.mp hH⟩
  have hpath : HasDerivAt (fun t : ℝ ↦ Ss + t • Hs) Hs 0 :=
    HasDerivAt.const_add Ss
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const Hs)
  have hS0 : ((Ss + (0 : ℝ) • Hs : selfAdjoint _) :
      Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef := by
    simpa [Ss] using hS
  exact ((weightedAOpt_hasFDerivAt δ hS0).comp_hasDerivAt 0 hpath).congr_deriv rfl

/-- Loewner monotonicity of `weightedAOptCriterion δ` for `0 ≤ δ` (in particular `0 ≤ δ ≤ 1`):
if `S₁.PosSemidef` and `S₁ ≤ S₂`, then `weightedAOptCriterion δ S₁ ≤ weightedAOptCriterion δ S₂`. -/
theorem weightedAOpt_monotone {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {S₁ S₂ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hS₁ : S₁.PosSemidef) (hle : S₁ ≤ S₂) :
    weightedAOptCriterion δ S₁ ≤ weightedAOptCriterion δ S₂ := by
  have hdiff : (S₂ - S₁).PosSemidef := Matrix.le_iff.mp hle
  have hS₂ : S₂.PosSemidef := by simpa only [add_sub_cancel] using hS₁.add hdiff
  rw [weightedAOptCriterion_eq_trace_blocks δ hS₁, weightedAOptCriterion_eq_trace_blocks δ hS₂]
  have h11 : 0 ≤ (S₂ - S₁).toBlocks₁₁.trace := hdiff.toBlocks₁₁.trace_nonneg
  have h22 : 0 ≤ (S₂ - S₁).toBlocks₂₂.trace := hdiff.toBlocks₂₂.trace_nonneg
  have hdiff11 : (S₂ - S₁).toBlocks₁₁.trace = S₂.toBlocks₁₁.trace - S₁.toBlocks₁₁.trace := by
    simp [Matrix.trace, Matrix.toBlocks₁₁]
  have hdiff22 : (S₂ - S₁).toBlocks₂₂.trace = S₂.toBlocks₂₂.trace - S₁.toBlocks₂₂.trace := by
    simp [Matrix.trace, Matrix.toBlocks₂₂]
  rw [hdiff11] at h11; rw [hdiff22] at h22
  nlinarith

/-- `weightedAOptCriterion δ` is `MonotoneOn` the positive-definite cone for `0 ≤ δ`. -/
theorem weightedAOpt_monotoneOn_posDef {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    MonotoneOn (weightedAOptCriterion δ)
      {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | S.PosDef} :=
  fun _ h₁ _ _ hle ↦ weightedAOpt_monotone hδ h₁.posSemidef hle

private lemma conditionNumber_eq_norm_mul_norm_inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) : TauCeti.conditionNumber A = ‖A‖ * ‖A⁻¹‖ := by
  rw [TauCeti.conditionNumber_def, Matrix.nonsing_inv_eq_ringInverse]

private lemma norm_sumElim_one_of_pos {d_I d_N : ℕ} (hdI : 0 < d_I) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : ‖Sum.elim (fun _ : Fin d_I ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ r)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · cases i <;> simp [Real.norm_of_nonneg hr0, hr1]
  · simpa using norm_le_pi_norm (Sum.elim (fun _ : Fin d_I ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ r))
      (Sum.inl ⟨0, hdI⟩)

private lemma norm_sumElim_of_le {d_I d_N : ℕ} (hdN : 0 < d_N) {r : ℝ} (hr : 1 ≤ r) :
    ‖Sum.elim (fun _ : Fin d_I ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ r)‖ = r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr0).mpr fun i ↦ ?_) ?_
  · cases i <;> simp [hr, Real.norm_of_nonneg hr0]
  · simpa [Real.norm_of_nonneg hr0] using norm_le_pi_norm
      (Sum.elim (fun _ : Fin d_I ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ r)) (Sum.inr ⟨0, hdN⟩)

/-- Exact condition number `κ(W_δ^2) = 1 / δ` when `0 < d_I`, `0 < d_N`, and `0 < δ ≤ 1`. -/
theorem conditionNumber_weightSqDiag_eq_div {d_I d_N : ℕ} (hdI : 0 < d_I) (hdN : 0 < d_N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    TauCeti.conditionNumber (weightSqDiag d_I d_N δ) = 1 / δ := by
  rw [conditionNumber_eq_norm_mul_norm_inv, inv_weightSqDiag hδ0.ne', weightSqDiag_def,
    Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal,
    norm_sumElim_one_of_pos hdI hδ0.le hδ1,
    norm_sumElim_of_le hdN ((one_le_inv₀ hδ0).mpr hδ1), one_mul, one_div]

/-- When `d_N = 0` and `0 < d_I`, `W_δ^2 = I`, so its condition number is `1`. -/
theorem conditionNumber_weightSqDiag_zero_right {d_I : ℕ} (hdI : 0 < d_I) (δ : ℝ) :
    TauCeti.conditionNumber (weightSqDiag d_I 0 δ) = 1 := by
  have h1 : weightSqDiag d_I 0 δ = 1 := by
    ext i j
    rcases i with i | i <;> [rcases j with j | j; exact i.elim0]
    · simp [Matrix.one_apply]
    · exact j.elim0
  have _ : Nonempty (Fin d_I ⊕ Fin 0) := ⟨Sum.inl ⟨0, hdI⟩⟩
  rw [h1, TauCeti.conditionNumber_one]

/-- When `d_I = 0`, `0 < d_N`, and `δ ≠ 0`, `W_δ^2 = δ I`, so its condition number is `1`. -/
theorem conditionNumber_weightSqDiag_zero_left {d_N : ℕ} (hdN : 0 < d_N) {δ : ℝ}
    (hδ : δ ≠ 0) :
    TauCeti.conditionNumber (weightSqDiag 0 d_N δ) = 1 := by
  rw [conditionNumber_eq_norm_mul_norm_inv, inv_weightSqDiag hδ, weightSqDiag_def,
    Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
  have hn1 : ‖Sum.elim (fun _ : Fin 0 ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ δ)‖ = |δ| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg δ)).mpr fun i ↦ ?_) ?_
    · rcases i with i | i; exacts [i.elim0, by simp]
    · simpa using norm_le_pi_norm (Sum.elim (fun _ : Fin 0 ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ δ))
        (Sum.inr ⟨0, hdN⟩)
  have hn2 : ‖Sum.elim (fun _ : Fin 0 ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ δ⁻¹)‖ = |δ|⁻¹ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (abs_nonneg δ))).mpr fun i ↦ ?_)
      ?_
    · rcases i with i | i; exacts [i.elim0, by simp]
    · simpa using norm_le_pi_norm (Sum.elim (fun _ : Fin 0 ↦ (1 : ℝ)) (fun _ : Fin d_N ↦ δ⁻¹))
        (Sum.inr ⟨0, hdN⟩)
  rw [hn1, hn2, mul_inv_cancel₀ (abs_ne_zero.mpr hδ)]

/-- Uniform finite condition-number bound `κ(W_δ^2) ≤ δ⁻¹` valid for all `d_I, d_N : ℕ` and
`0 < δ ≤ 1` (covering both `0 < d_N` and `d_N = 0`). -/
theorem conditionNumber_weightSqDiag_le (d_I d_N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    TauCeti.conditionNumber (weightSqDiag d_I d_N δ) ≤ δ⁻¹ := by
  have h1_le_inv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  rcases Nat.eq_zero_or_pos d_I with rfl | hdI
  · rcases Nat.eq_zero_or_pos d_N with rfl | hdN
    · have h0 : weightSqDiag 0 0 δ = 0 := by ext i; cases i <;> exact ‹Fin 0›.elim0
      rw [h0, TauCeti.conditionNumber_def, norm_zero, zero_mul]; positivity
    · rw [conditionNumber_weightSqDiag_zero_left hdN hδ0.ne']; exact h1_le_inv
  · rcases Nat.eq_zero_or_pos d_N with rfl | hdN
    · rw [conditionNumber_weightSqDiag_zero_right hdI δ]; exact h1_le_inv
    · rw [conditionNumber_weightSqDiag_eq_div hdI hdN hδ0 hδ1, one_div]

/-- Trace coercivity lower bound `δ * tr(S) ≤ Φ_{1, δ}(S)` for `δ ≤ 1` and `S.PosSemidef`. -/
theorem delta_mul_trace_le_weightedAOptCriterion {d_I d_N : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosSemidef) :
    δ * S.trace ≤ weightedAOptCriterion δ S := by
  rw [weightedAOptCriterion_eq_trace_blocks δ hS, trace_eq_trace_blocks, mul_add]
  have h11 : 0 ≤ S.toBlocks₁₁.trace := hS.toBlocks₁₁.trace_nonneg
  nlinarith

/-- Eigenvalue coercivity of `weightedAOptCriterion`: for `0 ≤ δ ≤ 1` and positive-definite `S` on
a nonempty partitioned space, `δ * λ_max(S) ≤ Φ_{1, δ}(S)`. -/
theorem weightedAOpt_coercive {d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosDef) :
    δ * hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ weightedAOptCriterion δ S := by
  have hlam_le_tr : hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ S.trace := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d_I ⊕ Fin d_N)))
    have htr : S.trace = ∑ i : Fin d_I ⊕ Fin d_N, hS.isHermitian.eigenvalues i := by
      simpa using hS.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, ← e.sum_comp]
    calc hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        = hS.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
          simp [Matrix.IsHermitian.eigenvalues, e]
      _ ≤ ∑ k, hS.isHermitian.eigenvalues (e k) :=
          Finset.single_le_sum (fun k _ ↦ hS.posSemidef.eigenvalues_nonneg (e k))
            (Finset.mem_univ _)
  exact (mul_le_mul_of_nonneg_left hlam_le_tr hδ0).trans
    (delta_mul_trace_le_weightedAOptCriterion hδ1 hS.posSemidef)

/-- Operator-norm form of coercivity: `δ * ‖S‖ ≤ Φ_{1, δ}(S)` for `0 ≤ δ ≤ 1` and `S.PosDef`. -/
theorem weightedAOpt_coercive_l2OpNorm {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hS : S.PosDef) :
    δ * ‖S‖ ≤ weightedAOptCriterion δ S := by
  rcases isEmpty_or_nonempty (Fin d_I ⊕ Fin d_N) with _ | _
  · have h0 : S = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, mul_zero]
    rw [weightedAOptCriterion_eq_trace_mul δ Matrix.PosSemidef.zero]; simp
  · rw [hS.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    exact weightedAOpt_coercive hδ0 hδ1 hS

/-- As `‖S‖ → +∞` (`λ_max(S) → +∞`) along positive-definite matrices with `0 < δ ≤ 1`,
`Φ_{1, δ}(S) → +∞`. -/
theorem tendsto_weightedAOpt_atTop_of_tendsto_l2OpNorm {α : Type*} {l : Filter α}
    {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {f : α → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hpd : ∀ᶠ x in l, (f x).PosDef) (hlim : Tendsto (fun x ↦ ‖f x‖) l atTop) :
    Tendsto (fun x ↦ weightedAOptCriterion δ (f x)) l atTop :=
  tendsto_atTop_mono' l (hpd.mono fun _ hx ↦ weightedAOpt_coercive_l2OpNorm hδ0.le hδ1 hx)
    (hlim.const_mul_atTop hδ0)

/-- Eigenvalue form of `tendsto_weightedAOpt_atTop_of_tendsto_l2OpNorm`. -/
theorem tendsto_weightedAOpt_atTop_of_tendsto_eigenvalues₀ {α : Type*} {l : Filter α}
    {d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {f : α → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hpd : ∀ x, (f x).PosDef)
    (hlim : Tendsto (fun x ↦ (hpd x).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) l atTop) :
    Tendsto (fun x ↦ weightedAOptCriterion δ (f x)) l atTop :=
  tendsto_atTop_mono (fun x ↦ weightedAOpt_coercive hδ0.le hδ1 (hpd x))
    (hlim.const_mul_atTop hδ0)

end RegularityB5

/-! ### 4. Sherman–Morrison Rank-1 Updates, Strict Convexity, and Optimal Mixtures -/

section RankOneAndConvexity

section ShermanMorrisonPosDef

/-- Adding a rank-one outer product `v vᵀ` preserves positive definiteness. -/
theorem PosDef.add_vecMulVec {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) : (A + Matrix.vecMulVec v v).PosDef :=
  hA.add_posSemidef (by simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v)

end ShermanMorrisonPosDef

section ShermanMorrison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity of the Sherman–Morrison scalar denominator `1 + v ⬝ᵥ (A⁻¹ *ᵥ v)` for positive
definite `A`. -/
theorem one_add_dotProduct_inv_mulVec_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    0 < 1 + v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    simpa [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
  linarith

/-- **Sherman–Morrison rank-1 inverse update** for a real positive-definite matrix `A`:
`(A + v vᵀ)⁻¹ = A⁻¹ - (1 + vᵀ A⁻¹ v)⁻¹ • (A⁻¹ v)(A⁻¹ v)ᵀ`. -/
theorem inv_add_vecMulVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    (A + Matrix.vecMulVec v v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ v))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v) := by
  have hd : IsUnit (1 + v ⬝ᵥ (A⁻¹ *ᵥ v)) :=
    isUnit_iff_ne_zero.mpr (one_add_dotProduct_inv_mulVec_pos hA v).ne'
  have hsm := Matrix.inv_add_vecMulVec A hA.isUnit v v hd
  have hsym : (A⁻¹)ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hrow : v ᵥ* A⁻¹ = A⁻¹ *ᵥ v := by rw [← Matrix.mulVec_transpose, hsym]
  rwa [Ring.inverse_eq_inv', hrow] at hsm

end ShermanMorrison

private lemma trace_mul_vecMulVec_real {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (M * Matrix.vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- **Exact one-step drop formula** under a rank-one information update:
`Φ_{1, δ}(A⁻¹) - Φ_{1, δ}((A + v vᵀ)⁻¹) = ((A⁻¹ v)ᵀ W_δ^2 (A⁻¹ v)) / (1 + vᵀ A⁻¹ v)`. -/
theorem weightedAOpt_inv_sub_rankOne {d_I d_N : ℕ} (δ : ℝ)
    {A : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hA : A.PosDef)
    (v : Fin d_I ⊕ Fin d_N → ℝ) :
    weightedAOptCriterion δ A⁻¹ - weightedAOptCriterion δ (A + Matrix.vecMulVec v v)⁻¹ =
      ((A⁻¹ *ᵥ v) ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ (A⁻¹ *ᵥ v))) / (1 + v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  have hAv : (A + Matrix.vecMulVec v v).PosDef := PosDef.add_vecMulVec hA v
  rw [weightedAOptCriterion_eq_trace_mul δ hA.inv.posSemidef,
    weightedAOptCriterion_eq_trace_mul δ hAv.inv.posSemidef,
    ← Matrix.trace_sub, ← Matrix.mul_sub, inv_add_vecMulVec hA v, sub_sub_cancel,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec_real, div_eq_inv_mul]

private lemma trace_weightSqDiag_mul_nonneg {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {P : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hP : P.PosSemidef) :
    0 ≤ (weightSqDiag d_I d_N δ * P).trace := by
  have heq : (weightSqDiag d_I d_N δ * P).trace =
      P.toBlocks₁₁.trace + δ * P.toBlocks₂₂.trace := by
    simp only [weightSqDiag_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply]
  rw [heq]
  exact add_nonneg hP.toBlocks₁₁.trace_nonneg (mul_nonneg hδ hP.toBlocks₂₂.trace_nonneg)

private lemma trace_weightSqDiag_mul_pos {d_I d_N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {P : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hP : P.PosSemidef) (hP0 : P ≠ 0) :
    0 < (weightSqDiag d_I d_N δ * P).trace := by
  have htr_pos : 0 < P.trace :=
    lt_of_le_of_ne hP.trace_nonneg fun h ↦ hP0 (hP.trace_eq_zero_iff.mp h.symm)
  have hm_pos : 0 < min (1 : ℝ) δ := lt_min zero_lt_one hδ
  have hle : min (1 : ℝ) δ * P.trace ≤ (weightSqDiag d_I d_N δ * P).trace := by
    simp only [weightSqDiag_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ hP.diag_nonneg
    cases i <;> simp
  exact lt_of_lt_of_le (mul_pos hm_pos htr_pos) hle

private lemma inv_sub_inv_mul_mul_inv_sub_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (B⁻¹ - M⁻¹) * M * (B⁻¹ - M⁻¹) = B⁻¹ * M * B⁻¹ - 2 • B⁻¹ + M⁻¹ := by
  let _ : Invertible M := hM.isUnit.invertible
  calc (B⁻¹ - M⁻¹) * M * (B⁻¹ - M⁻¹)
      = (B⁻¹ * M - M⁻¹ * M) * (B⁻¹ - M⁻¹) := by rw [Matrix.sub_mul]
    _ = (B⁻¹ * M - 1) * (B⁻¹ - M⁻¹) := by rw [Matrix.inv_mul_of_invertible]
    _ = (B⁻¹ * M - 1) * B⁻¹ - (B⁻¹ * M - 1) * M⁻¹ := by rw [Matrix.mul_sub]
    _ = (B⁻¹ * M * B⁻¹ - B⁻¹) - (B⁻¹ * (M * M⁻¹) - M⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = B⁻¹ * M * B⁻¹ - B⁻¹ - (B⁻¹ - M⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = B⁻¹ * M * B⁻¹ - 2 • B⁻¹ + M⁻¹ := by rw [two_smul]; abel

private lemma weightedAOpt_inv_tangent_gap {d_I d_N : ℕ} (δ : ℝ)
    {B M : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hB : B.PosDef) (hM : M.PosDef) :
    ((weightSqDiag d_I d_N δ * (B⁻¹ * M * B⁻¹)).trace - (weightSqDiag d_I d_N δ * B⁻¹).trace) -
        (weightedAOptCriterion δ B⁻¹ - weightedAOptCriterion δ M⁻¹) =
      (weightSqDiag d_I d_N δ * ((B⁻¹ - M⁻¹) * M * (B⁻¹ - M⁻¹))).trace := by
  rw [weightedAOptCriterion_eq_trace_mul δ hB.inv.posSemidef,
    weightedAOptCriterion_eq_trace_mul δ hM.inv.posSemidef,
    inv_sub_inv_mul_mul_inv_sub_inv B hM]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, two_smul]
  ring

/-- **Algebraic tangent inequality** for `M ↦ weightedAOptCriterion δ M⁻¹`:
for positive-definite `B, M` and `0 ≤ δ`,
`Φ_{1, δ}(B⁻¹) - Φ_{1, δ}(M⁻¹) ≤ tr(W_δ^2 B⁻¹ M B⁻¹) - tr(W_δ^2 B⁻¹)`. -/
theorem weightedAOpt_inv_tangent_ineq {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    {B M : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hB : B.PosDef) (hM : M.PosDef) :
    weightedAOptCriterion δ B⁻¹ - weightedAOptCriterion δ M⁻¹ ≤
      (weightSqDiag d_I d_N δ * (B⁻¹ * M * B⁻¹)).trace -
        (weightSqDiag d_I d_N δ * B⁻¹).trace := by
  have hE_herm : (B⁻¹ - M⁻¹).IsHermitian := hB.inv.isHermitian.sub hM.inv.isHermitian
  have hP_psd : ((B⁻¹ - M⁻¹) * M * (B⁻¹ - M⁻¹)).PosSemidef := by
    simpa only [hE_herm.eq] using hM.posSemidef.conjTranspose_mul_mul_same (B⁻¹ - M⁻¹)
  have hgap := weightedAOpt_inv_tangent_gap δ hB hM
  linarith [trace_weightSqDiag_mul_nonneg hδ0 hP_psd]

/-- Strict algebraic tangent inequality for distinct positive-definite matrices `B ≠ M` and
`0 < δ`. -/
theorem weightedAOpt_inv_tangent_ineq_lt {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {B M : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hB : B.PosDef) (hM : M.PosDef)
    (hne : B ≠ M) :
    weightedAOptCriterion δ B⁻¹ - weightedAOptCriterion δ M⁻¹ <
      (weightSqDiag d_I d_N δ * (B⁻¹ * M * B⁻¹)).trace -
        (weightSqDiag d_I d_N δ * B⁻¹).trace := by
  set E := B⁻¹ - M⁻¹
  have hE_herm : E.IsHermitian := hB.inv.isHermitian.sub hM.inv.isHermitian
  have hP_psd : (E * M * E).PosSemidef := by
    simpa only [hE_herm.eq] using hM.posSemidef.conjTranspose_mul_mul_same E
  have hE_ne : E ≠ 0 := by
    intro h0
    have hinv : B⁻¹ = M⁻¹ := sub_eq_zero.mp h0
    let _ : Invertible B := hB.isUnit.invertible
    let _ : Invertible M := hM.isUnit.invertible
    exact hne (by rw [← Matrix.inv_inv_of_invertible B, hinv, Matrix.inv_inv_of_invertible M])
  have hP_ne : E * M * E ≠ 0 := by
    intro h0; apply hE_ne; ext i j
    have hEj : E *ᵥ (Pi.single j 1) = 0 := by
      by_contra hv
      have hpos := hM.dotProduct_mulVec_pos hv
      have hquad : star (E *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ M *ᵥ (E *ᵥ Pi.single j 1) = 0 := by
        have hEt : Eᵀ = E := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hE_herm.eq
        calc star (E *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ M *ᵥ (E *ᵥ Pi.single j 1)
            = (Pi.single j (1 : ℝ) ᵥ* Eᵀ) ⬝ᵥ (M *ᵥ (E *ᵥ Pi.single j 1)) := by
              rw [star_trivial, ← Matrix.vecMul_transpose]
          _ = Pi.single j (1 : ℝ) ⬝ᵥ (E *ᵥ (M *ᵥ (E *ᵥ Pi.single j 1))) := by
              rw [hEt, ← Matrix.dotProduct_mulVec]
          _ = Pi.single j (1 : ℝ) ⬝ᵥ ((E * M * E) *ᵥ Pi.single j 1) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]
      linarith
    simpa [Matrix.mulVec_single] using congrFun hEj i
  have hgap := weightedAOpt_inv_tangent_gap δ hB hM
  linarith [trace_weightSqDiag_mul_pos hδ0 hP_psd hP_ne]

private lemma convex_combo_ne_left {ι : Type*} {A B : Matrix ι ι ℝ} (hne : A ≠ B)
    {a b : ℝ} (hb : 0 < b) (hab : a + b = 1) : a • A + b • B ≠ A := by
  intro h
  have hdiff : b • (B - A) = 0 := by
    have h1 : a • A + b • B - (a + b) • A = 0 := by rw [hab, one_smul]; exact sub_eq_zero.mpr h
    calc b • (B - A) = a • A + b • B - (a + b) • A := by module
      _ = 0 := h1
  rcases smul_eq_zero.mp hdiff with hb0 | hBA
  · exact hb.ne' hb0
  · exact hne (sub_eq_zero.mp hBA).symm

/-- **Strict convexity of `M ↦ weightedAOptCriterion δ M⁻¹`** on `{M | M.PosDef}` for `0 < δ`
(in particular `0 < δ ≤ 1`, valid for all `d_I, d_N : ℕ`). -/
theorem strictConvexOn_weightedAOpt_inv {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) :
    StrictConvexOn ℝ {M : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | M.PosDef}
      (fun M ↦ weightedAOptCriterion δ M⁻¹) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB hne a b ha hb hab ↦ ?_⟩
  set M := a • A + b • B
  have hM : M.PosDef := (hA.smul ha).add (hB.smul hb)
  have hMA : M ≠ A := convex_combo_ne_left hne hb hab
  have hMB : M ≠ B := by
    change a • A + b • B ≠ B; rw [add_comm]
    exact convex_combo_ne_left hne.symm ha (add_comm a b ▸ hab)
  have hltA := mul_lt_mul_of_pos_left (weightedAOpt_inv_tangent_ineq_lt hδ0 hM hA hMA) ha
  have hltB := mul_lt_mul_of_pos_left (weightedAOpt_inv_tangent_ineq_lt hδ0 hM hB hMB) hb
  have hlin : a * ((weightSqDiag d_I d_N δ * (M⁻¹ * A * M⁻¹)).trace -
        (weightSqDiag d_I d_N δ * M⁻¹).trace) +
      b * ((weightSqDiag d_I d_N δ * (M⁻¹ * B * M⁻¹)).trace -
        (weightSqDiag d_I d_N δ * M⁻¹).trace) = 0 := by
    let _ : Invertible M := hM.isUnit.invertible
    have hcombo : a • (M⁻¹ * A * M⁻¹) + b • (M⁻¹ * B * M⁻¹) = M⁻¹ := by
      calc a • (M⁻¹ * A * M⁻¹) + b • (M⁻¹ * B * M⁻¹)
          = M⁻¹ * (a • A + b • B) * M⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = M⁻¹ * M * M⁻¹ := rfl
        _ = M⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    calc a * ((weightSqDiag d_I d_N δ * (M⁻¹ * A * M⁻¹)).trace -
          (weightSqDiag d_I d_N δ * M⁻¹).trace) +
        b * ((weightSqDiag d_I d_N δ * (M⁻¹ * B * M⁻¹)).trace -
          (weightSqDiag d_I d_N δ * M⁻¹).trace)
        = (weightSqDiag d_I d_N δ * (a • (M⁻¹ * A * M⁻¹) + b • (M⁻¹ * B * M⁻¹))).trace -
          (a + b) * (weightSqDiag d_I d_N δ * M⁻¹).trace := by
            simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
              smul_eq_mul]
            ring
      _ = 0 := by rw [hcombo, hab, one_mul, sub_self]
  have hsum : a * weightedAOptCriterion δ M⁻¹ + b * weightedAOptCriterion δ M⁻¹ =
      weightedAOptCriterion δ M⁻¹ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- Every convex combination of positive-semidefinite matrices lies in the positive-semidefinite
cone. -/
theorem posSemidef_of_mem_convexHull_posSemidef {ι : Type*} {M : ℕ}
    (mat : Fin M → Matrix ι ι ℝ) (hpsd : ∀ a, (mat a).PosSemidef)
    {A : Matrix ι ι ℝ} (hA : A ∈ convexHull ℝ (Set.range mat)) : A.PosSemidef := by
  have hsub : convexHull ℝ (Set.range mat) ⊆ {B : Matrix ι ι ℝ | B.PosSemidef} :=
    convexHull_min (Set.range_subset_iff.mpr hpsd) convex_setOfPred_posSemidef
  exact hsub hA

private lemma smul_one_le_of_l2_opNorm_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {B : ℝ} (hB : 0 < B) (hnorm : ‖A⁻¹‖ ≤ B) :
    B⁻¹ • (1 : Matrix ι ι ℝ) ≤ A := by
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.sub (Matrix.PosDef.one.smul hBinv).isHermitian) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · let hAh := hA.isHermitian
    let U : Matrix ι ι ℝ := ↑hAh.eigenvectorUnitary
    have heig_ge : ∀ i, B⁻¹ ≤ hAh.eigenvalues i := fun i ↦ by
      have hi_pos : 0 < hAh.eigenvalues i := hA.eigenvalues_pos i
      let u : EuclideanSpace ℝ ι := hAh.eigenvectorBasis i
      have hu_norm : ‖u‖ = 1 := hAh.eigenvectorBasis.norm_eq_one i
      have hAu : A *ᵥ u.ofLp = hAh.eigenvalues i • u.ofLp := hAh.mulVec_eigenvectorBasis i
      have hAinvu : A⁻¹ *ᵥ u.ofLp = (hAh.eigenvalues i)⁻¹ • u.ofLp := by
        let _ : Invertible A := hA.isUnit.invertible
        have h1 := congrArg (A⁻¹ *ᵥ ·) hAu
        rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
          Matrix.mulVec_smul] at h1
        simpa [smul_smul, inv_mul_cancel₀ hi_pos.ne'] using
          (congrArg ((hAh.eigenvalues i)⁻¹ • ·) h1).symm
      have hnorm_inv_u : (hAh.eigenvalues i)⁻¹ ≤ ‖A⁻¹‖ := by
        have hle1 : ‖(EuclideanSpace.equiv ι ℝ).symm (A⁻¹ *ᵥ u.ofLp)‖ ≤ ‖A⁻¹‖ * ‖u‖ :=
          A⁻¹.l2_opNorm_mulVec u
        have hnorm_smul :
            ‖(EuclideanSpace.equiv ι ℝ).symm ((hAh.eigenvalues i)⁻¹ • u.ofLp)‖ =
              (hAh.eigenvalues i)⁻¹ := by
          change ‖(hAh.eigenvalues i)⁻¹ • u‖ = (hAh.eigenvalues i)⁻¹
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hi_pos.le)]
        rw [hAinvu, hnorm_smul, hu_norm, mul_one] at hle1; exact hle1
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hi_pos) (hnorm_inv_u.trans hnorm)
    have hdiag : A - B⁻¹ • (1 : Matrix ι ι ℝ) =
        U * Matrix.diagonal (fun i ↦ hAh.eigenvalues i - B⁻¹) * Uᴴ := by
      have h1 : (1 : Matrix ι ι ℝ) = U * 1 * Uᴴ := by
        rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
        exact (Unitary.coe_mul_star_self hAh.eigenvectorUnitary).symm
      have hsub_diag :
          Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) - B⁻¹ • (1 : Matrix ι ι ℝ) =
            Matrix.diagonal (fun i ↦ hAh.eigenvalues i - B⁻¹) := by
        ext i j; cases eq_or_ne i j with
        | inl hij => subst hij; simp
        | inr hij => simp [hij]
      have hU_star : star (hAh.eigenvectorUnitary : Matrix ι ι ℝ) = Uᴴ := by
        rw [← Matrix.star_eq_conjTranspose]
      calc A - B⁻¹ • (1 : Matrix ι ι ℝ)
          = U * Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) * Uᴴ - B⁻¹ • (U * 1 * Uᴴ) := by
            conv_lhs => lhs; rw [hAh.spectral_theorem, Unitary.conjStarAlgAut_apply]
            conv_lhs => rhs; rw [h1]
            rw [hU_star]
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) - B⁻¹ • 1) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun i ↦ hAh.eigenvalues i - B⁻¹) * Uᴴ := by rw [hsub_diag]
    have hspec_sub : (A - B⁻¹ • (1 : Matrix ι ι ℝ)).PosSemidef := by
      rw [hdiag]
      exact (Matrix.PosSemidef.diagonal fun i ↦
        sub_nonneg.mpr (heig_ge i)).mul_mul_conjTranspose_same U
    have hquad := hspec_sub.dotProduct_mulVec_nonneg x
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad

/-- **Existence and uniqueness of the optimal information matrix** minimizing
`M ↦ weightedAOptCriterion δ M⁻¹` over `{M ∈ convexHull ℝ (Set.range mat) | M.PosDef}`,
for any spanning family `mat : Fin M → Matrix _ _ ℝ` with `(∑ a, mat a).PosDef` and `0 < δ ≤ 1`
(the individual summands `mat a` need not be positive semidefinite for this result, while
`posSemidef_of_mem_convexHull_posSemidef` establishes positive semidefiniteness on the hull when
`∀ a, (mat a).PosSemidef`). -/
theorem existsUnique_optimalInfoMatrix_of_spanning {d_I d_N M : ℕ}
    [Nonempty (Fin d_I ⊕ Fin d_N)]
    (mat : Fin M → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)
    (hspan : (∑ a, mat a).PosDef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃! M_star, M_star ∈ convexHull ℝ (Set.range mat) ∧ M_star.PosDef ∧
      IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        {A ∈ convexHull ℝ (Set.range mat) | A.PosDef} M_star := by
  have hM_ne : M ≠ 0 := by
    rintro rfl
    have hzero : (∑ a : Fin 0, mat a) = 0 := Finset.sum_empty
    rw [hzero] at hspan
    obtain ⟨i₀⟩ := ‹Nonempty (Fin d_I ⊕ Fin d_N)›
    have h0 : 0 < (0 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) i₀ i₀ := hspan.diag_pos
    simp at h0
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM_ne)
  set K : Set (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) := convexHull ℝ (Set.range mat)
  let M₀ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := (M : ℝ)⁻¹ • ∑ a, mat a
  have hM₀_mem : M₀ ∈ K := by
    rw [show M₀ = ∑ a : Fin M, (M : ℝ)⁻¹ • mat a by simp [M₀, Finset.smul_sum]]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hM_pos.le)
      (by simp [Finset.card_univ, hM_pos.ne']) (fun a _ ↦ subset_convexHull ℝ _ ⟨a, rfl⟩)
  have hM₀_pd : M₀.PosDef := hspan.smul (inv_pos.mpr hM_pos)
  set c₀ : ℝ := weightedAOptCriterion δ M₀⁻¹
  have hc₀_pos : 0 < c₀ := by
    have htr_pos : 0 < M₀⁻¹.trace := hM₀_pd.inv.trace_pos
    have hm_pos : 0 < min (1 : ℝ) δ := lt_min zero_lt_one hδ0
    have hle : min (1 : ℝ) δ * M₀⁻¹.trace ≤ c₀ := by
      rw [show c₀ = (weightSqDiag d_I d_N δ * M₀⁻¹).trace from
        weightedAOptCriterion_eq_trace_mul δ hM₀_pd.inv.posSemidef]
      simp only [weightSqDiag_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ?_ hM₀_pd.inv.posSemidef.diag_nonneg
      cases i <;> simp
    exact lt_of_lt_of_le (mul_pos hm_pos htr_pos) hle
  set eps : ℝ := δ / c₀
  have heps_pos : 0 < eps := div_pos hδ0 hc₀_pos
  let K₁ : Set (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :=
    K ∩ {A | eps • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ A}
  have hK_cpt : IsCompact K := (Set.finite_range mat).isCompact_convexHull ℝ
  have hK₁_cpt : IsCompact K₁ := hK_cpt.inter_right (isClosed_le continuous_const continuous_id)
  have h_le_of_obj_le : ∀ {A : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ},
      A.PosDef → weightedAOptCriterion δ A⁻¹ ≤ c₀ →
      eps • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ A := by
    intro A hA hobj
    have hnorm_le : ‖A⁻¹‖ ≤ c₀ / δ :=
      (le_div_iff₀' hδ0).mpr ((weightedAOpt_coercive_l2OpNorm hδ0.le hδ1 hA.inv).trans hobj)
    simpa only [eps, inv_div] using
      smul_one_le_of_l2_opNorm_inv_le hA (div_pos hc₀_pos hδ0) hnorm_le
  have hM₀_mem_K₁ : M₀ ∈ K₁ := ⟨hM₀_mem, h_le_of_obj_le hM₀_pd le_rfl⟩
  have hK₁_pd : ∀ A ∈ K₁, A.PosDef := fun A ⟨_, hAle⟩ ↦ by
    have heps1 : (eps • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)).PosDef :=
      Matrix.PosDef.one.smul heps_pos
    simpa only [add_sub_cancel] using heps1.add_posSemidef (Matrix.le_iff.mp hAle)
  have hcont_K₁ : ContinuousOn (fun A ↦ weightedAOptCriterion δ A⁻¹) K₁ := by
    have heq : Set.EqOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        (fun A ↦ (weightSqDiag d_I d_N δ * A⁻¹).trace) K₁ := fun A hA ↦
      weightedAOptCriterion_eq_trace_mul δ (hK₁_pd A hA).inv.posSemidef
    refine ContinuousOn.congr ?_ heq
    intro A hA
    have hdet : A.det ≠ 0 := (hK₁_pd A hA).det_pos.ne'
    have hinv : ContinuousAt (fun X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ ↦ X⁻¹) A :=
      continuousAt_matrix_inv A (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
    have htr : Continuous (fun X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ ↦
        (weightSqDiag d_I d_N δ * X).trace) := by unfold Matrix.trace; fun_prop
    exact (htr.continuousAt.comp hinv).continuousWithinAt
  obtain ⟨M_star, hM_star_mem, hM_star_min⟩ := hK₁_cpt.exists_isMinOn ⟨M₀, hM₀_mem_K₁⟩ hcont_K₁
  have hM_star_pd : M_star.PosDef := hK₁_pd M_star hM_star_mem
  have hM_star_opt : IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
      {A ∈ K | A.PosDef} M_star := by
    intro B ⟨hBK, hBpd⟩
    by_cases hBc : weightedAOptCriterion δ B⁻¹ ≤ c₀
    · exact hM_star_min ⟨hBK, h_le_of_obj_le hBpd hBc⟩
    · push Not at hBc; exact (hM_star_min hM₀_mem_K₁).trans hBc.le
  refine ⟨M_star, ⟨hM_star_mem.1, hM_star_pd, hM_star_opt⟩, ?_⟩
  intro B ⟨hBK, hBpd, hBopt⟩
  by_contra hne
  let hm : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • M_star
  have hhm_K : hm ∈ K :=
    (convex_convexHull ℝ _) hBK hM_star_mem.1 (by norm_num) (by norm_num) (by norm_num)
  have hhm_pd : hm.PosDef := (hBpd.smul (by norm_num)).add (hM_star_pd.smul (by norm_num))
  have hlt := (strictConvexOn_weightedAOpt_inv hδ0).2 hBpd hM_star_pd hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : weightedAOptCriterion δ B⁻¹ ≤ weightedAOptCriterion δ hm⁻¹ := hBopt ⟨hhm_K, hhm_pd⟩
  have h2 : weightedAOptCriterion δ M_star⁻¹ ≤ weightedAOptCriterion δ B⁻¹ :=
    hM_star_opt ⟨hBK, hBpd⟩
  have h3 : weightedAOptCriterion δ B⁻¹ ≤ weightedAOptCriterion δ M_star⁻¹ :=
    hBopt ⟨hM_star_mem.1, hM_star_pd⟩
  simp only [smul_eq_mul] at hlt
  change weightedAOptCriterion δ ((1 / 2 : ℝ) • B + (1 / 2 : ℝ) • M_star)⁻¹ < _ at hlt
  linarith

/-- **Concrete `2 × 2` (`1 + 1`) benchmark witness**: for the two orthogonal rank-one information
matrices `e_I e_Iᵀ` and `e_N e_Nᵀ` (neither positive definite on its own) and `δ = 1 / 4`, the
unique optimal mixture matrix in `convexHull ℝ (Set.range mat)` is `diag(2 / 3, 1 / 3)`, achieving
the minimum weighted A-optimality value `9 / 4`. -/
theorem weightedAOpt_benchmark_one_one :
    let mat : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      ![Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0,
        Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    let M_star : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      (2 / 3 : ℝ) • mat 0 + (1 / 3 : ℝ) • mat 1
    (∀ a, (mat a).PosSemidef) ∧ (¬ (mat 0).PosDef) ∧ (¬ (mat 1).PosDef) ∧
      (∑ a, mat a).PosDef ∧
      M_star ∈ convexHull ℝ (Set.range mat) ∧ M_star.PosDef ∧
      weightedAOptCriterion (1 / 4 : ℝ) M_star⁻¹ = 9 / 4 ∧
      IsMinOn (fun A ↦ weightedAOptCriterion (1 / 4 : ℝ) A⁻¹)
        {A ∈ convexHull ℝ (Set.range mat) | A.PosDef} M_star := by
  dsimp only
  let mat : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    ![Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0,
      Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)]
  let M_star : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    (2 / 3 : ℝ) • mat 0 + (1 / 3 : ℝ) • mat 1
  have hmat_diag : ∀ a, mat a = Matrix.diagonal (if a = 0 then Sum.elim 1 0 else Sum.elim 0 1) := by
    intro a; fin_cases a <;> ext i j <;> rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [mat]
  have hpsd : ∀ a, (mat a).PosSemidef := fun a ↦ by
    rw [hmat_diag a, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases a <;> cases i <;> norm_num
  have hnpd0 : ¬ (mat 0).PosDef := by
    rw [hmat_diag 0, Matrix.posDef_diagonal_iff]; push Not
    exact ⟨Sum.inr 0, by simp⟩
  have hnpd1 : ¬ (mat 1).PosDef := by
    rw [hmat_diag 1, Matrix.posDef_diagonal_iff]; push Not
    exact ⟨Sum.inl 0, by simp⟩
  have hsum_one : ∑ a, mat a = 1 := by
    rw [Fin.sum_univ_two]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [mat]
  have hspan : (∑ a, mat a).PosDef := hsum_one ▸ Matrix.PosDef.one
  have hM_star_mem : M_star ∈ convexHull ℝ (Set.range mat) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_range_self 0))
      (subset_convexHull ℝ _ (Set.mem_range_self 1)) (by norm_num) (by norm_num) (by norm_num)
  have hM_star_diag : M_star = Matrix.diagonal (Sum.elim (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [M_star, mat]
  have hM_star_pd : M_star.PosDef := by
    rw [hM_star_diag, Matrix.posDef_diagonal_iff]; intro i; cases i <;> norm_num
  have hM_star_inv : M_star⁻¹ = Matrix.diagonal (Sum.elim (fun _ ↦ 3 / 2) (fun _ ↦ 3)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM_star_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; cases i <;> norm_num
  have hM_star_val : weightedAOptCriterion (1 / 4 : ℝ) M_star⁻¹ = 9 / 4 := by
    rw [weightedAOptCriterion_eq_trace_mul _ hM_star_pd.inv.posSemidef, hM_star_inv]
    simp [weightSqDiag_def, Matrix.trace, Fintype.sum_sum_type]; norm_num
  have hmin : IsMinOn (fun A ↦ weightedAOptCriterion (1 / 4 : ℝ) A⁻¹)
      {A ∈ convexHull ℝ (Set.range mat) | A.PosDef} M_star := by
    rintro A ⟨hAK, hApd⟩
    rw [mem_convexHull_iff_exists_fintype (R := ℝ)] at hAK
    obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ := hAK
    have hform : ∀ k, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
        z k = Matrix.diagonal (Sum.elim (fun _ ↦ t) (fun _ ↦ 1 - t)) := fun k ↦ by
      obtain ⟨a, ha⟩ := hz k
      rw [← ha]
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
          rw [hmat_diag 0]; ext i j; cases i <;> cases j <;> simp [Matrix.diagonal_apply]⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
          rw [hmat_diag 1]; ext i j; cases i <;> cases j <;> simp [Matrix.diagonal_apply]⟩
    choose t ht01 hzk using hform
    set p : ℝ := ∑ k, w k * t k
    have hA_eq : (∑ k, w k • z k) = Matrix.diagonal (Sum.elim (fun _ ↦ p) (fun _ ↦ 1 - p)) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum_k : ∀ a b, (∑ k, w k * z k a b) =
          ∑ k, w k * Matrix.diagonal (Sum.elim (fun _ ↦ t k) (fun _ ↦ 1 - t k)) a b :=
        fun a b ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hzk k]
      have hsum_1m : (∑ k, w k * (1 - t k)) = 1 - p := by
        simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hw1]
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [hsum_k, hsum_1m, p]
    have hp_pos : 0 < p := by
      rw [hA_eq, Matrix.posDef_diagonal_iff] at hApd; exact hApd (Sum.inl 0)
    have h1p_pos : 0 < 1 - p := by
      rw [hA_eq, Matrix.posDef_diagonal_iff] at hApd; exact hApd (Sum.inr 0)
    have hA_inv : (∑ k, w k • z k)⁻¹ =
        Matrix.diagonal (Sum.elim (fun _ ↦ p⁻¹) (fun _ ↦ (1 - p)⁻¹)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hA_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; cases i <;> simp [hp_pos.ne', h1p_pos.ne']
    have hA_val : weightedAOptCriterion (1 / 4 : ℝ) (∑ k, w k • z k)⁻¹ =
        p⁻¹ + (1 / 4 : ℝ) * (1 - p)⁻¹ := by
      rw [weightedAOptCriterion_eq_trace_mul _ hApd.inv.posSemidef, hA_inv]
      simp [weightSqDiag_def, Matrix.trace, Fintype.sum_sum_type]
    change weightedAOptCriterion (1 / 4 : ℝ) M_star⁻¹ ≤
      weightedAOptCriterion (1 / 4 : ℝ) (∑ k, w k • z k)⁻¹
    rw [hM_star_val, hA_val]
    have hsq : 0 ≤ (3 * p - 2) ^ 2 / (4 * p * (1 - p)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : p⁻¹ + (1 / 4 : ℝ) * (1 - p)⁻¹ - 9 / 4 = (3 * p - 2) ^ 2 / (4 * p * (1 - p)) := by
      field_simp [hp_pos.ne', h1p_pos.ne']; ring
    linarith
  exact ⟨hpsd, hnpd0, hnpd1, hspan, hM_star_mem, hM_star_pd, hM_star_val, hmin⟩

end RankOneAndConvexity

end Papers.arxiv_2608_00201
