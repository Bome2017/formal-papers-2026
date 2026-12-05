module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence
public import Papers.arxiv_2609_11960.MatrixReduction

import Mathlib.Algebra.Order.Star.Real

/-!
# Regularized Solutions, Operator Tikhonov Bridge, and Error Estimates

Formalizes the Tikhonov-regularized finite-dimensional Gram system, operator-level bridge,
noise-free and noisy-data convergence rates, and dual/Hilbert Tikhonov equations from Section 6
(`lines 554–691`) of M. Thamban Nair,
*A Finite Data Based Regularization in a Normed Linear Space Setting*
(`FDR.tex`, `arXiv:2609.11960`):

1. **Damped Gram matrix, regularized coefficients, and regularized solution**: defines
   `Papers.arxiv_2609_11960.dampedGramMatrix` (`A + λ I`), proves positive definiteness
   (`dampedGramMatrix_posDef`) and invertibility (`isUnit_dampedGramMatrix`) for nonnegative
   weights `w` and `0 < lam`, defines `Papers.arxiv_2609_11960.regCoeff` (`u_λ`) and
   `Papers.arxiv_2609_11960.regSol` (`f_λ`), and characterizes `regCoeff` as the unique solution
   to `dampedGramMatrix φ h w lam *ᵥ u = rhsVec φ h w ξ`.
2. **Design operator and Tikhonov bridge**: defines the bounded linear design operator
   `Papers.arxiv_2609_11960.designOp` (`EuclideanSpace ℝ (Fin k) →L[ℝ] WeightedEuclideanSpace hw`),
   computes its Hilbert adjoint (`designOp_adjoint_apply`) and normal operator
   (`designOp_adjoint_comp_designOp`, `designOp_tikhonovNormalOp`), and identifies
   `(designOp φ h hw).tikhonovOp` with `regCoeff` (`designOp_tikhonovOp_eq_regCoeff`), yielding
   exact operator identities for the bias `exactCoeff - regCoeff` and noise propagation
   `regCoeff ξ - regCoeff ξtilde`.
3. **Noise-free error estimates**: establishes the Cauchy–Schwarz synthesis bound
   `norm_sum_smul_le_sqrt_sum_sq_mul_norm`, the `O(lam)` bias bounds
   `norm_exactCoeff_sub_regCoeff_le` and `norm_generalizedSol_sub_regSol_le`, and the
   corresponding `=O[𝓝[>] (0 : ℝ)] id` and `Tendsto` convergence statements.
4. **Noisy-data error estimates**: bounds `‖f_λ - \tilde{f}_λ‖` (`norm_regSol_sub_noisyRegSol_le`)
   and `‖u_λ - \tilde{u}_λ‖` (`norm_regCoeff_sub_noisyRegCoeff_le`) via the universal Tikhonov
   noise-amplification bound, proves the two-term error estimates
   `norm_exactCoeff_sub_noisyRegCoeff_le` and `norm_generalizedSol_sub_noisyRegSol_le`, and
   derives the `O(δ ^ (2 / 3 : ℝ))` rates for `lam = δ ^ (2 / 3 : ℝ)`.
5. **Dual and Hilbert Tikhonov equations**: proves that `regSol` satisfies the dual regularized
   normal equation `regSol_dual_tikhonov_eq` in `StrongDual ℝ X`, and in a complete real inner
   product space under the Riesz identification `ψ j = toDual ℝ X (h j)` reduces it to
   `regSol_hilbert_tikhonov_eq` and `regSol_eq_tikhonovOp_of_riesz`.
6. **Non-vacuity witness**: exhibits `exists_regularizationEstimates_witness_finTwo` on
   `EuclideanSpace ℝ (Fin 2)` with `n = 2`, `k = 1`, `w = ![2, 3]`, and noisy `ξtilde`.

## Main declarations

* `Papers.arxiv_2609_11960.dampedGramMatrix`, `Papers.arxiv_2609_11960.dampedGramMatrix_def`,
  `Papers.arxiv_2609_11960.dampedGramMatrix_apply`,
  `Papers.arxiv_2609_11960.dampedGramMatrix_mulVec`,
  `Papers.arxiv_2609_11960.dampedGramMatrix_posDef`,
  `Papers.arxiv_2609_11960.isUnit_dampedGramMatrix`,
  `Papers.arxiv_2609_11960.dampedGramMatrix_mulVec_inv_mulVec`.
* `Papers.arxiv_2609_11960.regCoeff`, `Papers.arxiv_2609_11960.regCoeff_def`,
  `Papers.arxiv_2609_11960.dampedGramMatrix_mulVec_regCoeff`,
  `Papers.arxiv_2609_11960.eq_regCoeff_iff_dampedGramMatrix_mulVec_eq`,
  `Papers.arxiv_2609_11960.existsUnique_regCoeff`.
* `Papers.arxiv_2609_11960.regSol`, `Papers.arxiv_2609_11960.regSol_def`,
  `Papers.arxiv_2609_11960.regSol_mem_span`, `Papers.arxiv_2609_11960.psi_regSol_eq_regCoeff`.
* `Papers.arxiv_2609_11960.designOp`, `Papers.arxiv_2609_11960.designOp_def`,
  `Papers.arxiv_2609_11960.designOp_apply`, `Papers.arxiv_2609_11960.designOp_adjoint_apply`,
  `Papers.arxiv_2609_11960.designOp_adjoint_comp_designOp`,
  `Papers.arxiv_2609_11960.designOp_tikhonovNormalOp`,
  `Papers.arxiv_2609_11960.designOp_tikhonovOp_eq_regCoeff`,
  `Papers.arxiv_2609_11960.toLp_exactCoeff_sub_regCoeff_eq`,
  `Papers.arxiv_2609_11960.toLp_regCoeff_sub_noisyRegCoeff_eq`.
* `Papers.arxiv_2609_11960.norm_sum_smul_le_sqrt_sum_sq_mul_norm`,
  `Papers.arxiv_2609_11960.norm_exactCoeff_sub_regCoeff_le`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_regSol_le_coeff`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_regSol_le`,
  `Papers.arxiv_2609_11960.isBigO_exactCoeff_sub_regCoeff`,
  `Papers.arxiv_2609_11960.isBigO_generalizedSol_sub_regSol`,
  `Papers.arxiv_2609_11960.tendsto_exactCoeff_sub_regCoeff`,
  `Papers.arxiv_2609_11960.tendsto_generalizedSol_sub_regSol`.
* `Papers.arxiv_2609_11960.norm_regSol_sub_noisyRegSol_le`,
  `Papers.arxiv_2609_11960.norm_regCoeff_sub_noisyRegCoeff_le`,
  `Papers.arxiv_2609_11960.norm_exactCoeff_sub_noisyRegCoeff_le`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_noisyRegSol_le`,
  `Papers.arxiv_2609_11960.norm_exactCoeff_sub_noisyRegCoeff_rpow`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_noisyRegSol_rpow`.
* `Papers.arxiv_2609_11960.regSol_dual_tikhonov_eq`,
  `Papers.arxiv_2609_11960.regSol_hilbert_tikhonov_eq`,
  `Papers.arxiv_2609_11960.regSol_eq_tikhonovOp_of_riesz`.
* `Papers.arxiv_2609_11960.exists_regularizationEstimates_witness_finTwo`.

## Source correspondence

* `FDR.tex`, Section 6, Equations `\label{matrix-2}`, and `\label{reg-sol-noise}` (`lines
  556–563`, `603–609`):
  `Papers.arxiv_2609_11960.dampedGramMatrix`, `Papers.arxiv_2609_11960.dampedGramMatrix_posDef`,
  `Papers.arxiv_2609_11960.isUnit_dampedGramMatrix`, `Papers.arxiv_2609_11960.regCoeff`,
  `Papers.arxiv_2609_11960.regSol`.
* `FDR.tex`, Section 6.1, Theorem `\label{Th-error-noise-free}` and
  Equations `\label{error-1}`, `\label{error-2}` (`lines 570–598`):
  `Papers.arxiv_2609_11960.norm_sum_smul_le_sqrt_sum_sq_mul_norm`,
  `Papers.arxiv_2609_11960.norm_exactCoeff_sub_regCoeff_le`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_regSol_le_coeff`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_regSol_le`,
  `Papers.arxiv_2609_11960.isBigO_exactCoeff_sub_regCoeff`,
  `Papers.arxiv_2609_11960.isBigO_generalizedSol_sub_regSol`,
  `Papers.arxiv_2609_11960.tendsto_exactCoeff_sub_regCoeff`,
  `Papers.arxiv_2609_11960.tendsto_generalizedSol_sub_regSol`.
* `FDR.tex`, Section 6.2, Equations `\label{error-noise-1}`, Theorem
  `\label{error-noise}`, and Equations `\label{error-3}`, `\label{error-5}`
  (`lines 601–677`):
  `Papers.arxiv_2609_11960.designOp`, `Papers.arxiv_2609_11960.designOp_adjoint_apply`,
  `Papers.arxiv_2609_11960.designOp_adjoint_comp_designOp`,
  `Papers.arxiv_2609_11960.designOp_tikhonovNormalOp`,
  `Papers.arxiv_2609_11960.designOp_tikhonovOp_eq_regCoeff`,
  `Papers.arxiv_2609_11960.toLp_regCoeff_sub_noisyRegCoeff_eq`,
  `Papers.arxiv_2609_11960.norm_regSol_sub_noisyRegSol_le`,
  `Papers.arxiv_2609_11960.norm_regCoeff_sub_noisyRegCoeff_le`,
  `Papers.arxiv_2609_11960.norm_exactCoeff_sub_noisyRegCoeff_le`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_noisyRegSol_le`,
  `Papers.arxiv_2609_11960.norm_exactCoeff_sub_noisyRegCoeff_rpow`,
  `Papers.arxiv_2609_11960.norm_generalizedSol_sub_noisyRegSol_rpow`.
* `FDR.tex`, Section 6.2, Remark 6.4 (`lines 680–687`):
  `Papers.arxiv_2609_11960.regSol_dual_tikhonov_eq`,
  `Papers.arxiv_2609_11960.regSol_hilbert_tikhonov_eq`,
  `Papers.arxiv_2609_11960.regSol_eq_tikhonovOp_of_riesz`.

## Formalization Notes

None. (Formalization notes: line 606 prints `\tilde v \in \R^n` for the `k`-tuple
`\tilde v \in \R^k`; in the proof of `\label{error-noise}` (`lines 671–672`),
`norm_generalizedSol_sub_noisyRegSol_le` applies Cauchy–Schwarz directly to
`f† - \tilde{f}_λ = ∑ j, (u†_j - \tilde{u}_{λ,j}) • h j`; Remark 6.4 (`lines 684–686`) identifies
`ψ_1, …, ψ_k` with an orthonormal basis of `X₀` via the explicit Riesz hypothesis
`∀ j, ψ j = InnerProductSpace.toDual ℝ X (h j)`.)
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix Asymptotics

namespace Papers.arxiv_2609_11960

section DampedGramAndRegularizedSol

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The damped Gram matrix `A + λ I` associated with functionals `φ`, primal tuple `h`,
weights `w`, and regularization parameter `lam`. -/
def dampedGramMatrix {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (lam : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  gramMatrix φ h w + lam • (1 : Matrix (Fin k) (Fin k) ℝ)

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.dampedGramMatrix`. -/
lemma dampedGramMatrix_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (lam : ℝ) :
    dampedGramMatrix φ h w lam = gramMatrix φ h w + lam • (1 : Matrix (Fin k) (Fin k) ℝ) :=
  rfl

/-- Entrywise evaluation formula for `Papers.arxiv_2609_11960.dampedGramMatrix`. -/
@[simp, grind =]
lemma dampedGramMatrix_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (lam : ℝ) (ℓ j : Fin k) :
    dampedGramMatrix φ h w lam ℓ j =
      gramMatrix φ h w ℓ j + if ℓ = j then lam else 0 := by
  rw [dampedGramMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- Matrix-vector action of `Papers.arxiv_2609_11960.dampedGramMatrix`:
`dampedGramMatrix φ h w lam *ᵥ u = gramMatrix φ h w *ᵥ u + lam • u`. -/
theorem dampedGramMatrix_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (lam : ℝ) (u : Fin k → ℝ) :
    dampedGramMatrix φ h w lam *ᵥ u = gramMatrix φ h w *ᵥ u + lam • u := by
  rw [dampedGramMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Symmetry of `Papers.arxiv_2609_11960.dampedGramMatrix`:
`(dampedGramMatrix φ h w lam)ᵀ = dampedGramMatrix φ h w lam`. -/
theorem dampedGramMatrix_transpose {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (lam : ℝ) :
    (dampedGramMatrix φ h w lam)ᵀ = dampedGramMatrix φ h w lam := by
  rw [dampedGramMatrix_def, Matrix.transpose_add, gramMatrix_transpose, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- For nonnegative weights `w` and `0 < lam`, `dampedGramMatrix φ h w lam` is positive
definite. -/
theorem dampedGramMatrix_posDef {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {lam : ℝ} (hlam : 0 < lam) :
    (dampedGramMatrix φ h w lam).PosDef := by
  rw [dampedGramMatrix_def]
  exact Matrix.PosDef.posSemidef_add (gramMatrix_posSemidef φ h hw)
    (Matrix.PosDef.smul Matrix.PosDef.one hlam)

/-- For nonnegative weights `w` and `0 < lam`, `dampedGramMatrix φ h w lam` is invertible
(`IsUnit`). -/
theorem isUnit_dampedGramMatrix {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (dampedGramMatrix φ h w lam) :=
  (dampedGramMatrix_posDef φ h hw hlam).isUnit

/-- Left inverse action `dampedGramMatrix φ h w lam *ᵥ ((dampedGramMatrix φ h w lam)⁻¹ *ᵥ b) = b`
for nonnegative weights `w` and `0 < lam`. -/
theorem dampedGramMatrix_mulVec_inv_mulVec {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {lam : ℝ} (hlam : 0 < lam) (b : Fin k → ℝ) :
    dampedGramMatrix φ h w lam *ᵥ ((dampedGramMatrix φ h w lam)⁻¹ *ᵥ b) = b := by
  have hdet : IsUnit (dampedGramMatrix φ h w lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dampedGramMatrix φ h hw hlam)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Regularized coefficient vector `u_λ = (A + λ I)⁻¹ v` solving `(A + λ I) u = rhsVec φ h w ξ`
for both noise-free (`ξ`) and noisy (`ξtilde`) data. -/
def regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) (lam : ℝ) : Fin k → ℝ :=
  (dampedGramMatrix φ h w lam)⁻¹ *ᵥ rhsVec φ h w ξ

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.regCoeff`. -/
lemma regCoeff_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) (lam : ℝ) :
    regCoeff φ h w ξ lam = (dampedGramMatrix φ h w lam)⁻¹ *ᵥ rhsVec φ h w ξ :=
  rfl

/-- `regCoeff φ h w ξ lam` solves
`dampedGramMatrix φ h w lam *ᵥ regCoeff φ h w ξ lam = rhsVec φ h w ξ`. -/
theorem dampedGramMatrix_mulVec_regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    dampedGramMatrix φ h w lam *ᵥ regCoeff φ h w ξ lam = rhsVec φ h w ξ :=
  dampedGramMatrix_mulVec_inv_mulVec φ h hw hlam (rhsVec φ h w ξ)

/-- Characterization `u = regCoeff φ h w ξ lam ↔ dampedGramMatrix φ h w lam *ᵥ u = rhsVec φ h w ξ`
for nonnegative weights `w` and `0 < lam`. -/
theorem eq_regCoeff_iff_dampedGramMatrix_mulVec_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (ξ : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (u : Fin k → ℝ) :
    u = regCoeff φ h w ξ lam ↔ dampedGramMatrix φ h w lam *ᵥ u = rhsVec φ h w ξ := by
  constructor
  · rintro rfl
    exact dampedGramMatrix_mulVec_regCoeff φ h hw ξ hlam
  · intro heq
    have hdet : IsUnit (dampedGramMatrix φ h w lam).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dampedGramMatrix φ h hw hlam)
    rw [regCoeff_def, ← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]

/-- Existence and uniqueness of a solution `u : Fin k → ℝ` to
`dampedGramMatrix φ h w lam *ᵥ u = rhsVec φ h w ξ`. -/
theorem existsUnique_regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! u : Fin k → ℝ, dampedGramMatrix φ h w lam *ᵥ u = rhsVec φ h w ξ :=
  ⟨regCoeff φ h w ξ lam, dampedGramMatrix_mulVec_regCoeff φ h hw ξ hlam, fun u hu ↦
    (eq_regCoeff_iff_dampedGramMatrix_mulVec_eq φ h hw ξ hlam u).mpr hu⟩

/-- The regularized approximation `f_λ = ∑ j, regCoeff φ h w ξ lam j • h j` in `X₀` for
either noise-free data `ξ` or noisy data `ξtilde`. -/
def regSol {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) (lam : ℝ) : X :=
  ∑ j : Fin k, regCoeff φ h w ξ lam j • h j

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.regSol`. -/
lemma regSol_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w : Fin n → ℝ) (ξ : Fin n → ℝ) (lam : ℝ) :
    regSol φ h w ξ lam = ∑ j : Fin k, regCoeff φ h w ξ lam j • h j :=
  rfl

/-- `regSol φ h w ξ lam` belongs to `Submodule.span ℝ (Set.range h)`. -/
theorem regSol_mem_span {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    (w ξ : Fin n → ℝ) (lam : ℝ) :
    regSol φ h w ξ lam ∈ Submodule.span ℝ (Set.range h) := by
  rw [regSol_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (regCoeff φ h w ξ lam j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Under biorthogonality `ψ i (h j) = δ_{ij}`, evaluating `ψ ℓ` at `regSol φ h w ξ lam`
recovers coordinate `regCoeff φ h w ξ lam ℓ`. -/
theorem psi_regSol_eq_regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (w ξ : Fin n → ℝ) (lam : ℝ) (ℓ : Fin k) :
    ψ ℓ (regSol φ h w ξ lam) = regCoeff φ h w ξ lam ℓ := by
  rw [regSol_def, map_sum]
  simp only [map_smul, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

end DampedGramAndRegularizedSol

section DesignOpAndTikhonovBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The bounded linear design operator
`B : EuclideanSpace ℝ (Fin k) →L[ℝ] WeightedEuclideanSpace hw` sending `x` to
`designMatrix φ h *ᵥ x.ofLp` in `WeightedEuclideanSpace hw`. -/
def designOp {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] WeightedEuclideanSpace hw :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        InnerEuclideanSpace.toCore (weightedInnerCore hw) (designMatrix φ h *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        ext i
        simp [Matrix.mulVec_smul] }

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.designOp`. -/
lemma designOp_def {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    designOp φ h hw =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦
            InnerEuclideanSpace.toCore (weightedInnerCore hw) (designMatrix φ h *ᵥ x.ofLp)
          map_add' := fun x y ↦ by
            ext i
            simp [Matrix.mulVec_add]
          map_smul' := fun r x ↦ by
            ext i
            simp [Matrix.mulVec_smul] } :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_11960.designOp`. -/
@[simp, grind =]
lemma designOp_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ (Fin k)) :
    designOp φ h hw x =
      InnerEuclideanSpace.toCore (weightedInnerCore hw) (designMatrix φ h *ᵥ x.ofLp) :=
  rfl

/-- The Hilbert adjoint of `designOp φ h hw` sends `y : WeightedEuclideanSpace hw` to
`WithLp.toLp 2 (rhsVec φ h w y.ofCore)`. -/
theorem designOp_adjoint_apply {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (y : WeightedEuclideanSpace hw) :
    (designOp φ h hw).adjoint y = WithLp.toLp 2 (rhsVec φ h w y.ofCore) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, designOp_apply,
    weightedInner_toCore_designMatrix_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

/-- The normal composition `(designOp φ h hw).adjoint ∘ (designOp φ h hw)` acts on coordinates as
multiplication by `gramMatrix φ h w`. -/
theorem designOp_adjoint_comp_designOp {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ (Fin k)) :
    ((designOp φ h hw).adjoint ((designOp φ h hw) x)).ofLp = gramMatrix φ h w *ᵥ x.ofLp := by
  rw [designOp_adjoint_apply, designOp_apply, InnerEuclideanSpace.ofCore_toCore,
    rhsVec_designMatrix_mulVec]

/-- The Tikhonov normal operator `(designOp φ h hw).tikhonovNormalOp lam` acts on coordinates as
multiplication by `dampedGramMatrix φ h w lam`. -/
theorem designOp_tikhonovNormalOp {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (lam : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ((designOp φ h hw).tikhonovNormalOp lam x).ofLp = dampedGramMatrix φ h w lam *ᵥ x.ofLp := by
  rw [ContinuousLinearMap.tikhonovNormalOp_apply]
  change ((designOp φ h hw).adjoint ((designOp φ h hw) x)).ofLp + lam • x.ofLp =
    dampedGramMatrix φ h w lam *ᵥ x.ofLp
  rw [designOp_adjoint_comp_designOp, dampedGramMatrix_mulVec]

/-- `(designOp φ h hw).tikhonovOp hlam` applied to
`InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ` yields `WithLp.toLp 2 (regCoeff φ h w ξ lam)`.
-/
theorem designOp_tikhonovOp_eq_regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X) (h : Fin k → X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (designOp φ h hw).tikhonovOp hlam (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
      WithLp.toLp 2 (regCoeff φ h w ξ lam) := by
  symm
  refine ((designOp φ h hw).eq_tikhonovOp_iff_normal_eq hlam
    (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ)
    (WithLp.toLp 2 (regCoeff φ h w ξ lam))).mpr ?_
  ext ℓ
  have hleft := congrFun
    (designOp_tikhonovNormalOp φ h hw lam (WithLp.toLp 2 (regCoeff φ h w ξ lam))) ℓ
  have hright := congrFun (congrArg WithLp.ofLp
    (designOp_adjoint_apply φ h hw (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ))) ℓ
  rw [hleft, dampedGramMatrix_mulVec_regCoeff φ h (fun i ↦ (hw i).le) ξ hlam]
  exact hright.symm

/-- Exact Tikhonov bias identity in `EuclideanSpace ℝ (Fin k)`:
`WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)` equals
`lam • (designOp φ h hw).tikhonovOp hlam (designOp φ h hw (WithLp.toLp 2 (sourceCoeff φ h w ξ)))`.
-/
theorem toLp_exactCoeff_sub_regCoeff_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam) =
      lam • (designOp φ h hw).tikhonovOp hlam
        (designOp φ h hw (WithLp.toLp 2 (sourceCoeff φ h w ξ))) := by
  let T := designOp φ h hw
  let u_dag : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (exactCoeff φ h w ξ)
  let w_vec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (sourceCoeff φ h w ξ)
  have hu_reg : T.tikhonovOp hlam (T u_dag) = WithLp.toLp 2 (regCoeff φ h w ξ lam) := by
    rw [← designOp_tikhonovOp_eq_regCoeff φ h hw ξ hlam]
    simp only [ContinuousLinearMap.tikhonovOp_apply]
    congr 1
    ext ℓ
    have hL := congrFun (designOp_adjoint_comp_designOp φ h hw u_dag) ℓ
    have hR := congrFun (congrArg WithLp.ofLp
      (designOp_adjoint_apply φ h hw (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ))) ℓ
    change (T.adjoint (T u_dag)).ofLp ℓ =
      (T.adjoint (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ)).ofLp ℓ
    rw [hL, gramMatrix_mulVec_exactCoeff φ h hw hbiorth hsub ξ]
    exact hR.symm
  have hu_src : T.adjoint (T w_vec) = u_dag := by
    ext ℓ
    have hL := congrFun (designOp_adjoint_comp_designOp φ h hw w_vec) ℓ
    change (T.adjoint (T w_vec)).ofLp ℓ = exactCoeff φ h w ξ ℓ
    rw [hL, gramMatrix_mulVec_sourceCoeff φ h hw hbiorth hsub ξ]
  have hsub_eq : WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam) =
      u_dag - T.tikhonovOp hlam (T u_dag) := by
    rw [hu_reg]
    rfl
  rw [hsub_eq, T.sub_tikhonovOp_apply_eq hlam u_dag, ← hu_src,
    ← ContinuousLinearMap.tikhonovOp_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rfl

/-- Exact noise-propagation identity in `EuclideanSpace ℝ (Fin k)`:
`WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam)` equals
`(designOp φ h hw).tikhonovOp hlam` applied to
`InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)`. -/
theorem toLp_regCoeff_sub_noisyRegCoeff_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ξ ξtilde : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam) =
      (designOp φ h hw).tikhonovOp hlam
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)) := by
  have hsplit : WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam) =
      WithLp.toLp 2 (regCoeff φ h w ξ lam) - WithLp.toLp 2 (regCoeff φ h w ξtilde lam) := rfl
  rw [hsplit, ← designOp_tikhonovOp_eq_regCoeff φ h hw ξ hlam,
    ← designOp_tikhonovOp_eq_regCoeff φ h hw ξtilde hlam, ← map_sub,
    ← InnerEuclideanSpace.toCore_sub]

end DesignOpAndTikhonovBridge

section NoiseFreeEstimates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Cauchy–Schwarz synthesis inequality:
`‖∑ j : Fin k, c j • h j‖ ≤ Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) * ‖WithLp.toLp 2 c‖`. -/
theorem norm_sum_smul_le_sqrt_sum_sq_mul_norm {k : ℕ} (h : Fin k → X) (c : Fin k → ℝ) :
    ‖∑ j : Fin k, c j • h j‖ ≤ Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) * ‖WithLp.toLp 2 c‖ := by
  have htri : ‖∑ j : Fin k, c j • h j‖ ≤ ∑ j : Fin k, ‖h j‖ * |c j| := by
    calc
      ‖∑ j : Fin k, c j • h j‖ ≤ ∑ j : Fin k, ‖c j • h j‖ := norm_sum_le _ _
      _ = ∑ j : Fin k, ‖h j‖ * |c j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j ↦ ‖h j‖) (fun j ↦ |c j|)
  have hnorm_sq : ∑ j : Fin k, |c j| ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq_abs]
  rw [hnorm_sq] at hcs
  have hle_sqrt : ∑ j : Fin k, ‖h j‖ * |c j| ≤
      Real.sqrt ((∑ j : Fin k, ‖h j‖ ^ 2) * ‖WithLp.toLp 2 c‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hle_sqrt
  exact htri.trans hle_sqrt

/-- Noise-free coefficient error bound:
`‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)‖` is at most
`lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖`. -/
theorem norm_exactCoeff_sub_regCoeff_le {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)‖ ≤
      lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ := by
  rw [toLp_exactCoeff_sub_regCoeff_eq φ h hw hbiorth hsub ξ hlam, norm_smul, Real.norm_eq_abs,
    abs_of_pos hlam]
  exact mul_le_mul_of_nonneg_left
    ((designOp φ h hw).norm_tikhonovOp_apply_self_le hlam (WithLp.toLp 2 (sourceCoeff φ h w ξ)))
    hlam.le

/-- Solution-to-coefficient error transfer bound:
`‖generalizedSol ... - regSol ...‖` is at most
`Real.sqrt (∑ j, ‖h j‖ ^ 2) * ‖WithLp.toLp 2 (exactCoeff ... - regCoeff ...)‖`. -/
theorem norm_generalizedSol_sub_regSol_le_coeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) (lam : ℝ) :
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ lam‖ ≤
      Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
        ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)‖ := by
  rw [← sum_exactCoeff_smul_eq_generalizedSol φ hw ψ h hbiorth hspan ξ, regSol_def,
    ← Finset.sum_sub_distrib]
  have hdiff : ∑ j : Fin k, (exactCoeff φ h w ξ j • h j - regCoeff φ h w ξ lam j • h j) =
      ∑ j : Fin k, (exactCoeff φ h w ξ j - regCoeff φ h w ξ lam j) • h j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  rw [hdiff]
  exact norm_sum_smul_le_sqrt_sum_sq_mul_norm h (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)

/-- Noise-free generalized solution error bound:
`‖generalizedSol ... - regSol ...‖` is at most
`lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j, ‖h j‖ ^ 2)`. -/
theorem norm_generalizedSol_sub_regSol_le {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ lam‖ ≤
      lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) := by
  calc
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ lam‖
        ≤ Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
            ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)‖ :=
          norm_generalizedSol_sub_regSol_le_coeff φ hw ψ h hbiorth hspan ξ lam
    _ ≤ Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
          (lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖) := by
        gcongr
        exact norm_exactCoeff_sub_regCoeff_le φ h hw hbiorth hspan.le ξ hlam
    _ = lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) := by
        ring

/-- Linear asymptotic rate `‖u† - u_λ‖ = O(λ)` as `λ → 0⁺`. -/
theorem isBigO_exactCoeff_sub_regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    (fun lam : ℝ ↦ WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam))
      =O[𝓝[>] (0 : ℝ)] id := by
  refine Asymptotics.isBigO_iff.mpr ⟨‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < lam := hlam
  calc
    ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam)‖
        ≤ lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ :=
          norm_exactCoeff_sub_regCoeff_le φ h hw hbiorth hsub ξ hpos
    _ = ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * ‖(id lam : ℝ)‖ := by
        rw [id_eq, Real.norm_eq_abs, abs_of_pos hpos, mul_comm]

/-- Linear asymptotic rate `‖f† - f_λ‖ = O(λ)` as `λ → 0⁺`. -/
theorem isBigO_generalizedSol_sub_regSol {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    (fun lam : ℝ ↦
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ lam)
      =O[𝓝[>] (0 : ℝ)] id := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < lam := hlam
  calc
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ lam‖
        ≤ lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) :=
          norm_generalizedSol_sub_regSol_le φ hw ψ h hbiorth hspan ξ hpos
    _ = (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2)) *
          ‖(id lam : ℝ)‖ := by
        rw [id_eq, Real.norm_eq_abs, abs_of_pos hpos]
        ring

/-- Convergence of the coefficient error `u† - u_λ → 0` as `λ → 0⁺`. -/
theorem tendsto_exactCoeff_sub_regCoeff {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    Tendsto (fun lam : ℝ ↦ WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isBigO_exactCoeff_sub_regCoeff φ h hw hbiorth hsub ξ).trans_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

/-- Convergence of the regularized solution error `f† - f_λ → 0` as `λ → 0⁺`. -/
theorem tendsto_generalizedSol_sub_regSol {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) :
    Tendsto
      (fun lam : ℝ ↦
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ lam)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isBigO_generalizedSol_sub_regSol φ hw ψ h hbiorth hspan ξ).trans_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

end NoiseFreeEstimates

section NoisyEstimates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Noisy perturbation transfer bound:
`‖regSol φ h w ξ lam - regSol φ h w ξtilde lam‖` is at most
`Real.sqrt (∑ j, ‖h j‖ ^ 2) * ‖WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam)‖`.
-/
theorem norm_regSol_sub_noisyRegSol_le {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) (w ξ ξtilde : Fin n → ℝ) (lam : ℝ) :
    ‖regSol φ h w ξ lam - regSol φ h w ξtilde lam‖ ≤
      Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
        ‖WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam)‖ := by
  rw [regSol_def, regSol_def, ← Finset.sum_sub_distrib]
  have hdiff : ∑ j : Fin k, (regCoeff φ h w ξ lam j • h j - regCoeff φ h w ξtilde lam j • h j) =
      ∑ j : Fin k, (regCoeff φ h w ξ lam j - regCoeff φ h w ξtilde lam j) • h j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  rw [hdiff]
  exact norm_sum_smul_le_sqrt_sum_sq_mul_norm h (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam)

/-- Noisy coefficient perturbation bound via the universal Tikhonov norm bound:
`‖WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam)‖` is at most
`‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ / (2 * Real.sqrt lam)`. -/
theorem norm_regCoeff_sub_noisyRegCoeff_le {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ξ ξtilde : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam)‖ ≤
      ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ / (2 * Real.sqrt lam) := by
  rw [toLp_regCoeff_sub_noisyRegCoeff_eq φ h hw ξ ξtilde hlam, ← inv_mul_eq_div]
  exact (designOp φ h hw).norm_tikhonovOp_apply_le hlam
    (InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde))

/-- Total coefficient error bound under noisy data `ξtilde`:
`‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde lam)‖` is at most
`lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + ‖toCore ... (ξ - ξtilde)‖ / (2 * Real.sqrt lam)`.
-/
theorem norm_exactCoeff_sub_noisyRegCoeff_le {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ ξtilde : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde lam)‖ ≤
      lam * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ +
        ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ / (2 * Real.sqrt lam) := by
  have hsplit : WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde lam) =
      WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ lam) +
        WithLp.toLp 2 (regCoeff φ h w ξ lam - regCoeff φ h w ξtilde lam) := by
    ext j
    simp
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_exactCoeff_sub_regCoeff_le φ h hw hbiorth hsub ξ hlam)
      (norm_regCoeff_sub_noisyRegCoeff_le φ h hw ξ ξtilde hlam))

/-- Total solution error bound under noisy data `ξtilde`:
`‖generalizedSol ... - regSol φ h w ξtilde lam‖` is at most
`Real.sqrt (∑ j, ‖h j‖ ^ 2) * ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde lam)‖`.
-/
theorem norm_generalizedSol_sub_noisyRegSol_le {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ ξtilde : Fin n → ℝ) (lam : ℝ) :
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξtilde lam‖ ≤
      Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
        ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde lam)‖ := by
  rw [← sum_exactCoeff_smul_eq_generalizedSol φ hw ψ h hbiorth hspan ξ, regSol_def,
    ← Finset.sum_sub_distrib]
  have hdiff : ∑ j : Fin k, (exactCoeff φ h w ξ j • h j - regCoeff φ h w ξtilde lam j • h j) =
      ∑ j : Fin k, (exactCoeff φ h w ξ j - regCoeff φ h w ξtilde lam j) • h j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  rw [hdiff]
  exact norm_sum_smul_le_sqrt_sum_sq_mul_norm h (exactCoeff φ h w ξ - regCoeff φ h w ξtilde lam)

private lemma rpow_two_thirds_div_two_sqrt {δ : ℝ} (hδ : 0 < δ) :
    δ / (2 * Real.sqrt (δ ^ (2 / 3 : ℝ))) = (1 / 2 : ℝ) * δ ^ (2 / 3 : ℝ) := by
  have hsqrt : Real.sqrt (δ ^ (2 / 3 : ℝ)) = δ ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
    norm_num
  have hdiv : δ / δ ^ (1 / 3 : ℝ) = δ ^ (2 / 3 : ℝ) := by
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one δ]
    rw [← Real.rpow_sub hδ]
    norm_num
  rw [hsqrt]
  calc
    δ / (2 * δ ^ (1 / 3 : ℝ)) = (1 / 2 : ℝ) * (δ / δ ^ (1 / 3 : ℝ)) := by ring
    _ = (1 / 2 : ℝ) * δ ^ (2 / 3 : ℝ) := by rw [hdiv]

/-- Order-optimal coefficient error estimate `O(δ ^ (2 / 3 : ℝ))` under noise level
`‖toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ δ` (`0 < δ`) with parameter choice
`lam = δ ^ (2 / 3 : ℝ)`. -/
theorem norm_exactCoeff_sub_noisyRegCoeff_rpow {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {ψ : Fin k → StrongDual ℝ X} (h : Fin k → X) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ))
    (ξ ξtilde : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hnoise : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ δ) :
    ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde (δ ^ (2 / 3 : ℝ)))‖ ≤
      (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) * δ ^ (2 / 3 : ℝ) := by
  have hlam : 0 < δ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt (δ ^ (2 / 3 : ℝ)) := by positivity
  calc
    ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde (δ ^ (2 / 3 : ℝ)))‖
        ≤ δ ^ (2 / 3 : ℝ) * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ +
            ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ /
              (2 * Real.sqrt (δ ^ (2 / 3 : ℝ))) :=
          norm_exactCoeff_sub_noisyRegCoeff_le φ h hw hbiorth hsub ξ ξtilde hlam
    _ ≤ δ ^ (2 / 3 : ℝ) * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ +
          δ / (2 * Real.sqrt (δ ^ (2 / 3 : ℝ))) := by gcongr
    _ = δ ^ (2 / 3 : ℝ) * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ +
          (1 / 2 : ℝ) * δ ^ (2 / 3 : ℝ) := by rw [rpow_two_thirds_div_two_sqrt hδ]
    _ = (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) * δ ^ (2 / 3 : ℝ) := by ring

/-- Order-optimal generalized-solution error estimate `O(δ ^ (2 / 3 : ℝ))` under noise level
`‖toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ δ` (`0 < δ`) with parameter choice
`lam = δ ^ (2 / 3 : ℝ)`. -/
theorem norm_generalizedSol_sub_noisyRegSol_rpow {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ ξtilde : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hnoise : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ δ) :
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) -
        regSol φ h w ξtilde (δ ^ (2 / 3 : ℝ))‖ ≤
      (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) *
        Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) * δ ^ (2 / 3 : ℝ) := by
  calc
    ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) -
        regSol φ h w ξtilde (δ ^ (2 / 3 : ℝ))‖
        ≤ Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
            ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde (δ ^ (2 / 3 : ℝ)))‖ :=
          norm_generalizedSol_sub_noisyRegSol_le φ hw ψ h hbiorth hspan ξ ξtilde (δ ^ (2 / 3 : ℝ))
    _ ≤ Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) *
          ((‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) * δ ^ (2 / 3 : ℝ)) := by
        gcongr
        exact norm_exactCoeff_sub_noisyRegCoeff_rpow φ h hw hbiorth hspan.le ξ ξtilde hδ hnoise
    _ = (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) *
          Real.sqrt (∑ j : Fin k, ‖h j‖ ^ 2) * δ ^ (2 / 3 : ℝ) := by ring

end NoisyEstimates

section DualAndHilbertTikhonov

section NormedDual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Dual Tikhonov regularized normal equation satisfied by `regSol φ h w ξ lam` (for either
noise-free `ξ` or noisy `ξtilde`):
`normalDualOp φ (weightedInnerCore hw) f_λ + lam • ∑ j, ψ j f_λ • ψ j` equals
`phiAdjoint φ (weightedInnerCore hw) (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ)`. -/
theorem regSol_dual_tikhonov_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ lam) +
        lam • ∑ j : Fin k, ψ j (regSol φ h w ξ lam) • ψ j =
      phiAdjoint φ (weightedInnerCore hw)
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  ext f
  let γ := regCoeff φ h w ξ lam
  have hreg_apply : ∀ j : Fin k, ψ j (regSol φ h w ξ lam) = γ j :=
    psi_regSol_eq_regCoeff φ ψ h hbiorth w ξ lam
  have hnorm_Q :
      normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ lam) f =
        ∑ ℓ : Fin k, ψ ℓ f * (gramMatrix φ h w *ᵥ γ) ℓ := by
    calc
      normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ lam) f
          = ⟪phiOp φ (weightedInnerCore hw) f,
              phiOp φ (weightedInnerCore hw) (regSol φ h w ξ lam)⟫_ℝ :=
            normalDualOp_apply_apply _ _ _ _
      _ = ⟪phiOp φ (weightedInnerCore hw) (projQ ψ h f),
              phiOp φ (weightedInnerCore hw) (regSol φ h w ξ lam)⟫_ℝ := by
            rw [phiOp_projQ φ (weightedInnerCore hw) ψ h hbiorth hspan f]
      _ = normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ lam) (projQ ψ h f) :=
            (normalDualOp_apply_apply _ _ _ _).symm
      _ = ∑ ℓ : Fin k, ψ ℓ f *
            normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ lam) (h ℓ) := by
            simp only [projQ_apply, map_sum, map_smul, smul_eq_mul]
      _ = ∑ ℓ : Fin k, ψ ℓ f * (gramMatrix φ h w *ᵥ γ) ℓ := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [regSol_def, normalDualOp_sum_smul_apply]
  have hpen :
      (lam • ∑ j : Fin k, ψ j (regSol φ h w ξ lam) • ψ j) f =
        ∑ ℓ : Fin k, ψ ℓ f * (lam * γ ℓ) := by
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      hreg_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  have hrhs_Q :
      phiAdjoint φ (weightedInnerCore hw)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) f =
        ∑ ℓ : Fin k, ψ ℓ f * rhsVec φ h w ξ ℓ := by
    calc
      phiAdjoint φ (weightedInnerCore hw)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) f
          = ⟪phiOp φ (weightedInnerCore hw) f,
              InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ⟫_ℝ :=
            phiAdjoint_apply_apply _ _ _ _
      _ = ⟪phiOp φ (weightedInnerCore hw) (projQ ψ h f),
              InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ⟫_ℝ := by
            rw [phiOp_projQ φ (weightedInnerCore hw) ψ h hbiorth hspan f]
      _ = phiAdjoint φ (weightedInnerCore hw)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) (projQ ψ h f) :=
            (phiAdjoint_apply_apply _ _ _ _).symm
      _ = ∑ ℓ : Fin k, ψ ℓ f *
            phiAdjoint φ (weightedInnerCore hw)
              (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) (h ℓ) := by
            simp only [projQ_apply, map_sum, map_smul, smul_eq_mul]
      _ = ∑ ℓ : Fin k, ψ ℓ f * rhsVec φ h w ξ ℓ := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [phiAdjoint_toCore_apply]
  rw [add_apply, hnorm_Q, hpen, hrhs_Q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hdamp := congrFun (dampedGramMatrix_mulVec_regCoeff φ h (fun i ↦ (hw i).le) ξ hlam) ℓ
  rw [dampedGramMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdamp
  change ψ ℓ f * (gramMatrix φ h w *ᵥ γ) ℓ + ψ ℓ f * (lam * γ ℓ) = ψ ℓ f * rhsVec φ h w ξ ℓ
  rw [← mul_add, hdamp]

end NormedDual

section HilbertSpecialization

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma toDual_phiOp_adjoint_eq_phiAdjoint {n : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (y : WeightedEuclideanSpace hw) :
    InnerProductSpace.toDual ℝ X ((phiOp φ (weightedInnerCore hw)).adjoint y) =
      phiAdjoint φ (weightedInnerCore hw) y := by
  ext f
  rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm, phiAdjoint_apply_apply]

/-- In a complete real inner product space `X`, when `ψ j = InnerProductSpace.toDual ℝ X (h j)`
for all `j`, `regSol φ h w ξ lam` satisfies the Hilbert-space Tikhonov normal equation
`Φ^* (Φ f_λ) + lam • f_λ = Φ^* ξ`. -/
theorem regSol_hilbert_tikhonov_eq {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (h_riesz : ∀ j, ψ j = InnerProductSpace.toDual ℝ X (h j))
    (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (phiOp φ (weightedInnerCore hw)).adjoint
        (phiOp φ (weightedInnerCore hw) (regSol φ h w ξ lam)) +
        lam • regSol φ h w ξ lam =
      (phiOp φ (weightedInnerCore hw)).adjoint
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  have hdual := regSol_dual_tikhonov_eq φ hw ψ h hbiorth hspan ξ hlam
  have hpen : ∑ j : Fin k, ψ j (regSol φ h w ξ lam) • ψ j =
      InnerProductSpace.toDual ℝ X (regSol φ h w ξ lam) := by
    have hcoeff : ∀ j : Fin k, ψ j (regSol φ h w ξ lam) = regCoeff φ h w ξ lam j :=
      psi_regSol_eq_regCoeff φ ψ h hbiorth w ξ lam
    simp_rw [hcoeff, h_riesz, ← map_smul, ← map_sum]
    rfl
  rw [normalDualOp_apply, ← toDual_phiOp_adjoint_eq_phiAdjoint φ hw,
    ← toDual_phiOp_adjoint_eq_phiAdjoint φ hw, hpen, ← map_smul, ← map_add] at hdual
  exact (InnerProductSpace.toDual ℝ X).injective hdual

/-- In a complete real inner product space `X`, when `ψ j = InnerProductSpace.toDual ℝ X (h j)`
for all `j`, `regSol φ h w ξ lam` coincides with `(phiOp φ (weightedInnerCore hw)).tikhonovOp hlam`.
-/
theorem regSol_eq_tikhonovOp_of_riesz {n k : ℕ} (φ : Fin n → StrongDual ℝ X)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (h_riesz : ∀ j, ψ j = InnerProductSpace.toDual ℝ X (h j))
    (ξ : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    regSol φ h w ξ lam =
      (phiOp φ (weightedInnerCore hw)).tikhonovOp hlam
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  refine ((phiOp φ (weightedInnerCore hw)).eq_tikhonovOp_iff_normal_eq hlam _ _).mpr ?_
  rw [ContinuousLinearMap.tikhonovNormalOp_apply]
  exact regSol_hilbert_tikhonov_eq φ hw ψ h hbiorth hspan h_riesz ξ hlam

end HilbertSpecialization

end DualAndHilbertTikhonov

section Witness

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `k = 1`, `w = ![2, 3]`)
with noise-free datum `ξ = ![1, 4]` and noisy datum `ξtilde = ![17 / 16, 4]` (`δ = 1 / 8`),
exhibiting explicit `regCoeff` and `regSol` values, the noise-free and noisy bounds, the
`δ ^ (2 / 3 : ℝ)` parameter-choice estimate, the dual Tikhonov equation
`regSol_dual_tikhonov_eq`, and the Hilbert identification `regSol_eq_tikhonovOp_of_riesz`. -/
theorem exists_regularizationEstimates_witness_finTwo :
    ∃ (φ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (h : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i)
      (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
      (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
      (ξ ξtilde : Fin 2 → ℝ),
      ξtilde ≠ ξ ∧
      regCoeff φ h w ξ 1 0 = 7 / 3 ∧
      regSol φ h w ξ 1 = (7 / 3 : ℝ) • h 0 ∧
      regCoeff φ h w ξtilde 1 0 = 113 / 48 ∧
      regSol φ h w ξtilde 1 = (113 / 48 : ℝ) • h 0 ∧
      ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξ 1)‖ ≤
        1 * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ ∧
      ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) - regSol φ h w ξ 1‖ ≤
        1 * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ * Real.sqrt (∑ j : Fin 1, ‖h j‖ ^ 2) ∧
      ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde 1)‖ ≤
        1 * ‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ +
          ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ /
            (2 * Real.sqrt 1) ∧
      ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ (1 / 8 : ℝ) ∧
      ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde ((1 / 8 : ℝ) ^ (2 / 3 : ℝ)))‖ ≤
        (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) * (1 / 8 : ℝ) ^ (2 / 3 : ℝ) ∧
      ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) -
          regSol φ h w ξtilde ((1 / 8 : ℝ) ^ (2 / 3 : ℝ))‖ ≤
        (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) *
          Real.sqrt (∑ j : Fin 1, ‖h j‖ ^ 2) * (1 / 8 : ℝ) ^ (2 / 3 : ℝ) ∧
      normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξtilde 1) +
          (1 : ℝ) • ∑ j : Fin 1, ψ j (regSol φ h w ξtilde 1) • ψ j =
        phiAdjoint φ (weightedInnerCore hw)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξtilde) ∧
      regSol φ h w ξtilde 1 =
        (phiOp φ (weightedInnerCore hw)).tikhonovOp one_pos
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξtilde) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.toDual ℝ _ e₀
  let φ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ f₀
  let ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ f₀
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let w : Fin 2 → ℝ := ![2, 3]
  let ξ : Fin 2 → ℝ := ![1, 4]
  let ξtilde : Fin 2 → ℝ := ![17 / 16, 4]
  have he₀_apply : ∀ x : EuclideanSpace ℝ (Fin 2), f₀ x = x 0 := fun x ↦ by
    simp [f₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hw : ∀ i, 0 < w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  have hbiorth : ∀ i j : Fin 1, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [ψ, h, he₀_apply, e₀]
  have hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) := by
    have hr : Set.range ψ = Set.range φ := by
      ext g
      simp [ψ, φ]
    rw [hr]
  have h_riesz : ∀ j : Fin 1, ψ j = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (h j) :=
    fun _ ↦ rfl
  have hne : ξtilde ≠ ξ := fun heq ↦ by
    have h0 := congrFun heq 0
    simp [ξtilde, ξ] at h0
    norm_num at h0
  have hdamp : dampedGramMatrix φ h w 1 0 0 = 6 := by
    simp only [dampedGramMatrix_apply, gramMatrix_apply, ↓reduceIte, φ, h, he₀_apply, e₀,
      Fin.sum_univ_two, w]
    norm_num
  have hrhs_xi : rhsVec φ h w ξ 0 = 14 := by
    simp only [rhsVec_apply, φ, h, he₀_apply, e₀, Fin.sum_univ_two, w, ξ]
    norm_num
  have hrhs_tilde : rhsVec φ h w ξtilde 0 = 113 / 8 := by
    simp only [rhsVec_apply, φ, h, he₀_apply, e₀, Fin.sum_univ_two, w, ξtilde]
    norm_num
  have hreg_xi : regCoeff φ h w ξ 1 = fun _ ↦ (7 / 3 : ℝ) := by
    symm
    refine (eq_regCoeff_iff_dampedGramMatrix_mulVec_eq φ h (fun i ↦ (hw i).le) ξ one_pos _).mpr ?_
    ext ℓ
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    subst hℓ
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hdamp, hrhs_xi]
    norm_num
  have hreg_tilde : regCoeff φ h w ξtilde 1 = fun _ ↦ (113 / 48 : ℝ) := by
    symm
    refine (eq_regCoeff_iff_dampedGramMatrix_mulVec_eq φ h (fun i ↦ (hw i).le) ξtilde
      one_pos _).mpr ?_
    ext ℓ
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    subst hℓ
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hdamp, hrhs_tilde]
    norm_num
  have hsol_xi : regSol φ h w ξ 1 = (7 / 3 : ℝ) • h 0 := by
    rw [regSol_def]
    simp [Finset.univ_unique, hreg_xi]
  have hsol_tilde : regSol φ h w ξtilde 1 = (113 / 48 : ℝ) • h 0 := by
    rw [regSol_def]
    simp [Finset.univ_unique, hreg_tilde]
  have hnoise : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ (1 / 8 : ℝ) := by
    have hsq : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ^ 2 ≤
        (1 / 8 : ℝ) ^ 2 := by
      rw [weightedNorm_sq_eq hw]
      simp only [InnerEuclideanSpace.ofCore_toCore, Pi.sub_apply, Fin.sum_univ_two, w, ξ, ξtilde]
      norm_num
    nlinarith [norm_nonneg (InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde))]
  have hδ : (0 : ℝ) < 1 / 8 := by norm_num
  exact ⟨φ, ψ, h, w, hw, hbiorth, hspan, ξ, ξtilde, hne,
    congrFun hreg_xi 0, hsol_xi, congrFun hreg_tilde 0, hsol_tilde,
    norm_exactCoeff_sub_regCoeff_le φ h hw hbiorth hspan.le ξ one_pos,
    norm_generalizedSol_sub_regSol_le φ hw ψ h hbiorth hspan ξ one_pos,
    norm_exactCoeff_sub_noisyRegCoeff_le φ h hw hbiorth hspan.le ξ ξtilde one_pos,
    hnoise,
    norm_exactCoeff_sub_noisyRegCoeff_rpow φ h hw hbiorth hspan.le ξ ξtilde hδ hnoise,
    norm_generalizedSol_sub_noisyRegSol_rpow φ hw ψ h hbiorth hspan ξ ξtilde hδ hnoise,
    regSol_dual_tikhonov_eq φ hw ψ h hbiorth hspan ξtilde one_pos,
    regSol_eq_tikhonovOp_of_riesz φ hw ψ h hbiorth hspan h_riesz ξtilde one_pos⟩

end Witness

end Papers.arxiv_2609_11960
