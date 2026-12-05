module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.DiscreteOperators
public import Papers.arxiv_2609_33406.Schemes1D

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Two-Dimensional Weighted SYM L1-ADI Scheme and Unconditional Convergence

Formalizes Section 3.3 (*Convergence of the 2D case*) of Dakang Cen, Caixia Ou, Seakweng Vong, and
Zhibo Wang, *Some new numerical schemes for delay sub-diffusion equations via the idea of symmetry*,
`arXiv:2609.33406v1`:

1. Spatial operators (`negSecondDiffXCLM`, `negSecondDiffYCLM`, `mixedSecondDiffCLM`), mixed-term
   positivity, and 2D domain Poincaré bound (`norm_le_domain_mul_discreteGrad2DCLM`).
2. ADI parameter `adiMu`, history sum `adiHistory`, and `O(N⁻¹)` step bounds.
3. 2D schemes (`num-scheme-2`..`4`), ADI factorization (`symL1ADIStep_iff_factored`), solvability
   (`exists_isSymL1ADIScheme2D`), and `error-system-2`.
4. Step energy inequality, unconditional convergence (`Theorem thm-conv-ADI`), and concrete witness.

## Formalization Notes

- `v_h^0 = 0`, `V_h^0 = 0`, `\bar v_h^0 = 0` denote physical time `t = 0 = t_{2N}`.
- In `num-scheme-2`, `num-scheme-3`, and `error-system-2`, `\mathcal{R}_v^n = ∂_t^β v^n -
  \bar∂_t^β v^n` yields `-R_v^n + R_s^n`.
- Factored ADI displays `\partial_t^\beta U_h^n` for `\bar∂_t^β U_h^n`; `error-system-2` omits
  subscript `h` on `\Delta`; `thm-conv-ADI` writes `\nabla_h \mathcal{R}_1^n` for `\nabla_h
  \mathcal{R}_2^n`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Kronecker Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. 2D Second-Difference Operators and Mixed-Difference Positivity -/

section SpatialOperators2D

/-- Matrix of `-δ_x^2` on `Fin m₁ × Fin m₂`: `(dirichletLaplacian1D m₁ h₁) ⊗ₖ 1`. -/
noncomputable def negSecondDiffXMatrix (m₁ m₂ : ℕ) (h₁ : ℝ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)

theorem negSecondDiffXMatrix_def (m₁ m₂ : ℕ) (h₁ : ℝ) : negSecondDiffXMatrix m₁ m₂ h₁ =
    (Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) := by rfl

@[simp, grind =]
theorem negSecondDiffXMatrix_apply (m₁ m₂ : ℕ) (h₁ : ℝ) (p q : Fin m₁ × Fin m₂) :
    negSecondDiffXMatrix m₁ m₂ h₁ p q =
      if p.2 = q.2 then Matrix.dirichletLaplacian1D m₁ h₁ p.1 q.1 else 0 := by
  rw [negSecondDiffXMatrix_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Matrix of `-δ_y^2` on `Fin m₁ × Fin m₂`: `1 ⊗ₖ (dirichletLaplacian1D m₂ h₂)`. -/
noncomputable def negSecondDiffYMatrix (m₁ m₂ : ℕ) (h₂ : ℝ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ (Matrix.dirichletLaplacian1D m₂ h₂)

theorem negSecondDiffYMatrix_def (m₁ m₂ : ℕ) (h₂ : ℝ) : negSecondDiffYMatrix m₁ m₂ h₂ =
    (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ (Matrix.dirichletLaplacian1D m₂ h₂) := by rfl

@[simp, grind =]
theorem negSecondDiffYMatrix_apply (m₁ m₂ : ℕ) (h₂ : ℝ) (p q : Fin m₁ × Fin m₂) :
    negSecondDiffYMatrix m₁ m₂ h₂ p q =
      if p.1 = q.1 then Matrix.dirichletLaplacian1D m₂ h₂ p.2 q.2 else 0 := by
  rw [negSecondDiffYMatrix_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Matrix of `δ_x^2 δ_y^2 = (-δ_x^2)(-δ_y^2)` on `Fin m₁ × Fin m₂`. -/
noncomputable def mixedSecondDiffMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ (Matrix.dirichletLaplacian1D m₂ h₂)

theorem mixedSecondDiffMatrix_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) : mixedSecondDiffMatrix m₁ m₂ h₁ h₂ =
    (Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ (Matrix.dirichletLaplacian1D m₂ h₂) := by rfl

@[simp, grind =]
theorem mixedSecondDiffMatrix_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (p q : Fin m₁ × Fin m₂) :
    mixedSecondDiffMatrix m₁ m₂ h₁ h₂ p q =
      Matrix.dirichletLaplacian1D m₁ h₁ p.1 q.1 * Matrix.dirichletLaplacian1D m₂ h₂ p.2 q.2 := by
  rw [mixedSecondDiffMatrix_def, Matrix.kronecker_apply]

/-- Decomposition `-δ_x^2 + (-δ_y^2) = -Δ_h` at the matrix level. -/
theorem negSecondDiffXMatrix_add_negSecondDiffYMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    negSecondDiffXMatrix m₁ m₂ h₁ + negSecondDiffYMatrix m₁ m₂ h₂ =
      dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ := by
  rw [negSecondDiffXMatrix_def, negSecondDiffYMatrix_def, dirichletLaplacian2DMatrix_def,
    Matrix.kroneckerSum_def]

/-- Composition `(-δ_x^2)(-δ_y^2) = δ_x^2 δ_y^2` at the matrix level. -/
theorem negSecondDiffXMatrix_mul_negSecondDiffYMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    negSecondDiffXMatrix m₁ m₂ h₁ * negSecondDiffYMatrix m₁ m₂ h₂ =
      mixedSecondDiffMatrix m₁ m₂ h₁ h₂ := by
  rw [negSecondDiffXMatrix_def, negSecondDiffYMatrix_def, mixedSecondDiffMatrix_def,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Commutativity `(-δ_y^2)(-δ_x^2) = δ_x^2 δ_y^2` at the matrix level. -/
theorem negSecondDiffYMatrix_mul_negSecondDiffXMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    negSecondDiffYMatrix m₁ m₂ h₂ * negSecondDiffXMatrix m₁ m₂ h₁ =
      mixedSecondDiffMatrix m₁ m₂ h₁ h₂ := by
  rw [negSecondDiffXMatrix_def, negSecondDiffYMatrix_def, mixedSecondDiffMatrix_def,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Symmetry of `negSecondDiffXMatrix`. -/
theorem isSymm_negSecondDiffXMatrix (m₁ m₂ : ℕ) (h₁ : ℝ) :
    (negSecondDiffXMatrix m₁ m₂ h₁).IsSymm :=
  negSecondDiffXMatrix_def m₁ m₂ h₁ ▸
    (Matrix.isSymm_dirichletLaplacian1D m₁ h₁).kronecker Matrix.isSymm_one

/-- Symmetry of `negSecondDiffYMatrix`. -/
theorem isSymm_negSecondDiffYMatrix (m₁ m₂ : ℕ) (h₂ : ℝ) :
    (negSecondDiffYMatrix m₁ m₂ h₂).IsSymm :=
  negSecondDiffYMatrix_def m₁ m₂ h₂ ▸
    Matrix.isSymm_one.kronecker (Matrix.isSymm_dirichletLaplacian1D m₂ h₂)

/-- Symmetry of `mixedSecondDiffMatrix`. -/
theorem isSymm_mixedSecondDiffMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    (mixedSecondDiffMatrix m₁ m₂ h₁ h₂).IsSymm :=
  mixedSecondDiffMatrix_def m₁ m₂ h₁ h₂ ▸
    (Matrix.isSymm_dirichletLaplacian1D m₁ h₁).kronecker (Matrix.isSymm_dirichletLaplacian1D m₂ h₂)

/-- Positive semidefiniteness of `negSecondDiffXMatrix` when `h₁ ≠ 0`. -/
theorem dotProduct_negSecondDiffXMatrix_mulVec_nonneg (m₁ m₂ : ℕ) {h₁ : ℝ} (hh₁ : h₁ ≠ 0)
    (u : Fin m₁ × Fin m₂ → ℝ) : 0 ≤ dotProduct u (negSecondDiffXMatrix m₁ m₂ h₁ *ᵥ u) := by
  rw [negSecondDiffXMatrix_def, ← Matrix.kroneckerSum_zero_right,
    Matrix.dotProduct_kroneckerSum_mulVec]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by simpa only [star_trivial] using
    (Matrix.posDef_dirichletLaplacian1D m₁ hh₁).posSemidef.dotProduct_mulVec_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ by simp)

/-- Positive semidefiniteness of `negSecondDiffYMatrix` when `h₂ ≠ 0`. -/
theorem dotProduct_negSecondDiffYMatrix_mulVec_nonneg (m₁ m₂ : ℕ) {h₂ : ℝ} (hh₂ : h₂ ≠ 0)
    (u : Fin m₁ × Fin m₂ → ℝ) : 0 ≤ dotProduct u (negSecondDiffYMatrix m₁ m₂ h₂ *ᵥ u) := by
  have hs := Matrix.star_dotProduct_one_kronecker_mulVec (Matrix.dirichletLaplacian1D m₂ h₂) u
  simp only [star_trivial] at hs; rw [negSecondDiffYMatrix_def, hs]
  exact Finset.sum_nonneg fun _ _ ↦ by simpa only [star_trivial] using
    (Matrix.posDef_dirichletLaplacian1D m₂ hh₂).posSemidef.dotProduct_mulVec_nonneg _

/-- Bounded linear operator `-δ_x^2` on `DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)`. -/
noncomputable def negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
  (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
    Matrix.mulVecLin (negSecondDiffXMatrix m₁ m₂ h₁) ∘ₗ
    DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap

theorem negSecondDiffXCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    negSecondDiffXCLM m₁ m₂ h₁ h₂ = (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
      Matrix.mulVecLin (negSecondDiffXMatrix m₁ m₂ h₁) ∘ₗ
      DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem negSecondDiffXCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    negSecondDiffXCLM m₁ m₂ h₁ h₂ u p = (negSecondDiffXMatrix m₁ m₂ h₁ *ᵥ u) p := by rfl

/-- Bounded linear operator `-δ_y^2` on `DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)`. -/
noncomputable def negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
  (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
    Matrix.mulVecLin (negSecondDiffYMatrix m₁ m₂ h₂) ∘ₗ
    DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap

theorem negSecondDiffYCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    negSecondDiffYCLM m₁ m₂ h₁ h₂ = (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
      Matrix.mulVecLin (negSecondDiffYMatrix m₁ m₂ h₂) ∘ₗ
      DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem negSecondDiffYCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    negSecondDiffYCLM m₁ m₂ h₁ h₂ u p = (negSecondDiffYMatrix m₁ m₂ h₂ *ᵥ u) p := by rfl

/-- Bounded linear operator `δ_x^2 δ_y^2 = (-δ_x^2)(-δ_y^2)` on `DiscreteL2Space`. -/
noncomputable def mixedSecondDiffCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
  (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
    Matrix.mulVecLin (mixedSecondDiffMatrix m₁ m₂ h₁ h₂) ∘ₗ
    DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap

theorem mixedSecondDiffCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    mixedSecondDiffCLM m₁ m₂ h₁ h₂ = (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
      Matrix.mulVecLin (mixedSecondDiffMatrix m₁ m₂ h₁ h₂) ∘ₗ
      DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem mixedSecondDiffCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    mixedSecondDiffCLM m₁ m₂ h₁ h₂ u p = (mixedSecondDiffMatrix m₁ m₂ h₁ h₂ *ᵥ u) p := by rfl

/-- Splitting `-Δ_h u = -δ_x^2 u + (-δ_y^2 u)` on `DiscreteL2Space`. -/
theorem negSecondDiffXCLM_add_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    negSecondDiffXCLM m₁ m₂ h₁ h₂ u + negSecondDiffYCLM m₁ m₂ h₁ h₂ u =
      dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u := by
  ext p; rw [DiscreteL2Space.add_apply, negSecondDiffXCLM_apply, negSecondDiffYCLM_apply,
    dirichletLaplacian2DCLM_apply, ← negSecondDiffXMatrix_add_negSecondDiffYMatrix,
    Matrix.add_mulVec, Pi.add_apply]

private lemma comp_of_mulVec {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {A B : Matrix ι ι ℝ} {T S R : DiscreteL2Space ι w →L[ℝ] DiscreteL2Space ι w}
    (hT : ∀ u i, T u i = (A *ᵥ u) i) (hS : ∀ u i, S u i = (B *ᵥ u) i)
    (hR : ∀ u i, R u i = ((A * B) *ᵥ u) i) (u : DiscreteL2Space ι w) : T (S u) = R u := by
  ext i; rw [hT, hR, show (⇑(S u) : ι → ℝ) = B *ᵥ u from funext (hS u), Matrix.mulVec_mulVec]

/-- Composition `negSecondDiffXCLM (negSecondDiffYCLM u) = mixedSecondDiffCLM u`. -/
theorem negSecondDiffXCLM_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    negSecondDiffXCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u) =
      mixedSecondDiffCLM m₁ m₂ h₁ h₂ u :=
  comp_of_mulVec (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [mixedSecondDiffCLM_apply, negSecondDiffXMatrix_mul_negSecondDiffYMatrix]) u

/-- Composition `negSecondDiffYCLM (negSecondDiffXCLM u) = mixedSecondDiffCLM u`. -/
theorem negSecondDiffYCLM_negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    negSecondDiffYCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u) =
      mixedSecondDiffCLM m₁ m₂ h₁ h₂ u :=
  comp_of_mulVec (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [mixedSecondDiffCLM_apply, negSecondDiffYMatrix_mul_negSecondDiffXMatrix]) u

private lemma isSelfAdjoint_of_symmMatrix {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {T : DiscreteL2Space ι w →L[ℝ] DiscreteL2Space ι w}
    (hT : ∀ u i, T u i = (A *ᵥ u) i) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  rw [DiscreteL2Space.inner_eq_dotProduct, DiscreteL2Space.inner_eq_dotProduct]; congr 1
  rw [show (⇑(T u) : ι → ℝ) = A *ᵥ u from funext (hT u),
    show (⇑(T v) : ι → ℝ) = A *ᵥ v from funext (hT v), dotProduct_comm (A *ᵥ u) v,
    Matrix.dotProduct_mulVec]; conv_lhs => rw [← hA.eq]
  rw [Matrix.vecMul_transpose, dotProduct_comm (A *ᵥ v) u]

/-- Self-adjointness of `negSecondDiffXCLM`. -/
theorem isSelfAdjoint_negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (negSecondDiffXCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symmMatrix (isSymm_negSecondDiffXMatrix m₁ m₂ h₁)
    (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)

/-- Self-adjointness of `negSecondDiffYCLM`. -/
theorem isSelfAdjoint_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (negSecondDiffYCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symmMatrix (isSymm_negSecondDiffYMatrix m₁ m₂ h₂)
    (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)

private lemma inner_self_nonneg_of_matrix {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {A : Matrix ι ι ℝ} {T : DiscreteL2Space ι w →L[ℝ] DiscreteL2Space ι w}
    (hT : ∀ u i, T u i = (A *ᵥ u) i) (hA : ∀ x : ι → ℝ, 0 ≤ dotProduct x (A *ᵥ x))
    (u : DiscreteL2Space ι w) : 0 ≤ ⟪T u, u⟫ := by
  rw [DiscreteL2Space.inner_eq_dotProduct, show (⇑(T u) : ι → ℝ) = A *ᵥ u from funext (hT u),
    dotProduct_comm]; exact mul_nonneg (Fact.out : 0 < w).le (hA u)

/-- Nonnegativity of `⟪negSecondDiffXCLM u, u⟫`. -/
theorem inner_negSecondDiffXCLM_self_nonneg (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    0 ≤ ⟪negSecondDiffXCLM m₁ m₂ h₁ h₂ u, u⟫ :=
  inner_self_nonneg_of_matrix (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)
    (dotProduct_negSecondDiffXMatrix_mulVec_nonneg m₁ m₂
      (left_ne_zero_of_mul (Fact.out : 0 < h₁ * h₂).ne')) u

/-- Nonnegativity of `⟪negSecondDiffYCLM u, u⟫`. -/
theorem inner_negSecondDiffYCLM_self_nonneg (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    0 ≤ ⟪negSecondDiffYCLM m₁ m₂ h₁ h₂ u, u⟫ :=
  inner_self_nonneg_of_matrix (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)
    (dotProduct_negSecondDiffYMatrix_mulVec_nonneg m₁ m₂
      (right_ne_zero_of_mul (Fact.out : 0 < h₁ * h₂).ne')) u

/-- Exact decomposition of `⟪discreteGrad2DCLM (mixedSecondDiffCLM u), discreteGrad2DCLM u⟫`. -/
theorem inner_discreteGrad2DCLM_mixedSecondDiffCLM_eq (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ⟪discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u),
        discreteGrad2DCLM m₁ m₂ h₁ h₂ u⟫ =
      ⟪negSecondDiffYCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u),
          negSecondDiffXCLM m₁ m₂ h₁ h₂ u⟫ +
        ⟪negSecondDiffXCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u),
          negSecondDiffYCLM m₁ m₂ h₁ h₂ u⟫ := by
  have hsx : ⟪negSecondDiffXCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u), u⟫ =
      ⟪mixedSecondDiffCLM m₁ m₂ h₁ h₂ u, negSecondDiffXCLM m₁ m₂ h₁ h₂ u⟫ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_negSecondDiffXCLM m₁ m₂ h₁ h₂)) _ _
  have hsy : ⟪negSecondDiffYCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u), u⟫ =
      ⟪mixedSecondDiffCLM m₁ m₂ h₁ h₂ u, negSecondDiffYCLM m₁ m₂ h₁ h₂ u⟫ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_negSecondDiffYCLM m₁ m₂ h₁ h₂)) _ _
  rw [← inner_dirichletLaplacian2DCLM_eq_inner_grad, ← negSecondDiffXCLM_add_negSecondDiffYCLM,
    inner_add_left]
  exact congrArg₂ (· + ·) (by rw [hsx, negSecondDiffYCLM_negSecondDiffXCLM])
    (by rw [hsy, negSecondDiffXCLM_negSecondDiffYCLM])

/-- **Mixed fourth-difference positivity**:
`0 ≤ ⟪discreteGrad2DCLM (mixedSecondDiffCLM u), discreteGrad2DCLM u⟫`. -/
theorem inner_discreteGrad2DCLM_mixedSecondDiffCLM_nonneg (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    [Fact (0 < h₁ * h₂)] (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    0 ≤ ⟪discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u),
      discreteGrad2DCLM m₁ m₂ h₁ h₂ u⟫ := by
  rw [inner_discreteGrad2DCLM_mixedSecondDiffCLM_eq]
  exact add_nonneg (inner_negSecondDiffYCLM_self_nonneg m₁ m₂ h₁ h₂ _)
    (inner_negSecondDiffXCLM_self_nonneg m₁ m₂ h₁ h₂ _)

/-- Mesh-independent 2D discrete Poincaré bound on `[0, L₁] × [0, L₂]`. -/
theorem norm_le_domain_mul_discreteGrad2DCLM {m₁ m₂ : ℕ} {h₁ h₂ L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)]
    (hmh₁ : ((m₁ : ℝ) + 1) * h₁ ≤ L₁) (hmh₂ : ((m₂ : ℝ) + 1) * h₂ ≤ L₂)
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖u‖ ≤ (min L₁ L₂ / 2) * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖ := by
  have hsin_lb : ∀ (m : ℕ) {h L : ℝ}, 0 < h → 0 < L → ((m : ℝ) + 1) * h ≤ L →
      4 / L ^ 2 ≤ (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 := by
    intro m h L hh hL hmh; let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
    have hθ_pi2 : θ ≤ Real.pi / 2 := by
      dsimp [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]
    have hj := Real.mul_le_sin (by dsimp [θ]; positivity) hθ_pi2
    have hsin : 1 / ((m : ℝ) + 1) ≤ Real.sin θ := by
      have : (2 / Real.pi) * θ = 1 / ((m : ℝ) + 1) := by dsimp [θ]; field_simp [Real.pi_ne_zero]
      linarith
    have h2 : 2 / L ≤ (2 / h) * Real.sin θ :=
      (div_le_div_of_nonneg_left two_pos.le (by positivity) hmh).trans
        ((le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left hsin (by positivity)))
    linarith [pow_le_pow_left₀ (div_pos two_pos hL).le h2 2, show (2 / L) ^ 2 = 4 / L ^ 2 by ring,
      show ((2 / h) * Real.sin θ) ^ 2 = (4 / h ^ 2) * Real.sin θ ^ 2 by ring]
  have hmin_pos : 0 < min L₁ L₂ := lt_min hL₁ hL₂
  have hmin_le : 4 / (min L₁ L₂) ^ 2 ≤
      (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2 := by
    rcases le_total L₁ L₂ with h | h
    · rw [min_eq_left h]
      exact (hsin_lb m₁ hh₁ hL₁ hmh₁).trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right h]
      exact (hsin_lb m₂ hh₂ hL₂ hmh₂).trans (le_add_of_nonneg_left (by positivity))
  have hsqrt : 2 / min L₁ L₂ ≤
      Real.sqrt ((4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2) := by
    rw [← Real.sqrt_sq (div_pos two_pos hmin_pos).le]
    exact Real.sqrt_le_sqrt (by linarith [show (2 / min L₁ L₂) ^ 2 = 4 / (min L₁ L₂) ^ 2 by ring])
  exact ((le_div_iff₀' (div_pos two_pos hmin_pos)).mpr ((mul_le_mul_of_nonneg_right hsqrt
    (norm_nonneg u)).trans (norm_le_discreteGrad2DCLM m₁ m₂ h₁ h₂ hh₁ hh₂ u))).trans_eq
    (by field_simp)

end SpatialOperators2D

/-! ### 2. ADI Step Parameter `adiMu`, History Sums, and Step-Size Bounds -/

section ADIStepAndHistory

/-- Weighted ADI coupling parameter `μ_n = (A_0^{(n)})⁻¹ = Γ(2 - β) ρ_n ^ β`. -/
noncomputable def adiMu (t : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ := (l1MeshWeight t β n n)⁻¹

theorem adiMu_def (t : ℕ → ℝ) (β : ℝ) : adiMu t β = fun n ↦ (l1MeshWeight t β n n)⁻¹ := by rfl

@[simp, grind =]
theorem adiMu_apply (t : ℕ → ℝ) (β : ℝ) (n : ℕ) : adiMu t β n = (l1MeshWeight t β n n)⁻¹ := by rfl

/-- Exact closed form `adiMu t β n = Γ(2 - β) * l1Step t n ^ β`. -/
theorem adiMu_eq_gamma_mul_l1Step_rpow {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {N n : ℕ}
    (ht : StrictMonoOn t (Ici (2 * N))) (hn : 2 * N + 1 ≤ n) :
    adiMu t β n = Real.Gamma (2 - β) * l1Step t n ^ β := by
  rw [adiMu_apply, ← l1CompKernelP_self t β (by omega : 2 * N < n)]
  exact l1CompKernelP_eq_of_eq hβ1 ht hn

/-- Positivity of `adiMu t β n`. -/
theorem adiMu_pos {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {N n : ℕ}
    (ht : StrictMonoOn t (Ici (2 * N))) (hn : 2 * N + 1 ≤ n) : 0 < adiMu t β n :=
  inv_pos.mpr (l1MeshWeight_pos hβ1 ht (by omega) le_rfl)

/-- Cancellation identity `A_0^{(n)} * μ_n = 1`. -/
theorem l1MeshWeight_self_mul_adiMu {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {N n : ℕ}
    (ht : StrictMonoOn t (Ici (2 * N))) (hn : 2 * N + 1 ≤ n) :
    l1MeshWeight t β n n * adiMu t β n = 1 :=
  mul_inv_cancel₀ (l1MeshWeight_pos hβ1 ht (by omega) le_rfl).ne'

/-- Global `O(N⁻¹)` step bound `l1Step (symGradedNode τ γ N) k ≤ γ * τ * N⁻¹`. -/
theorem symGradedStep_le_gamma_tau_div_N {τ γ : ℝ} {N k : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hN : 1 ≤ N) (hk : 2 * N + 1 ≤ k) : l1Step (symGradedNode τ γ N) k ≤ γ * τ * (N : ℝ)⁻¹ := by
  have hγ0 : 0 < γ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set l := (k - 1) / (2 * N) with hl
  have hk1 : 2 * l * N + 1 ≤ k := by
    have := Nat.div_mul_le_self (k - 1) (2 * N)
    rw [← hl, show l * (2 * N) = 2 * l * N by ring] at this; omega
  have hk2 : k ≤ 2 * (l + 1) * N := by
    have := Nat.lt_div_mul_add (by omega : 0 < 2 * N) (a := k - 1)
    rw [← hl, show l * (2 * N) + 2 * N = 2 * (l + 1) * N by ring] at this; omega
  have htk_nn : 0 ≤ symGradedNode τ γ N k - ((l : ℝ) - 1) * τ := by
    have hlt := strictMono_symGradedNode hτ hγ0 hN (by omega : 2 * l * N < k)
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' l] at hlt; linarith
  have htk_le : symGradedNode τ γ N k - ((l : ℝ) - 1) * τ ≤ τ := by
    have hle := (strictMono_symGradedNode hτ hγ0 hN).monotone hk2
    rw [symGradedNode_two_mul_mul τ hN hγ0.ne' (l + 1)] at hle; push_cast at hle; linarith
  have hrho : symGradedRho τ γ N ≤ τ * (N : ℝ) ^ (-γ) := by rw [symGradedRho_def]; gcongr; linarith
  have hr1 : symGradedRho τ γ N ^ (1 / γ) ≤ τ ^ (1 / γ) * (N : ℝ)⁻¹ :=
    (Real.rpow_le_rpow (symGradedRho_pos hτ hN).le hrho (by positivity)).trans_eq (by
      rw [Real.mul_rpow hτ.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
        show -γ * (1 / γ) = -1 by field_simp [hγ0.ne'], Real.rpow_neg_one])
  have hr2 := Real.rpow_le_rpow htk_nn htk_le (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ))
  exact (symGradedStep_le hτ hγ hN ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    hk1 hk2).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hr2
      (by positivity) (by positivity)).trans_eq (by
      rw [show γ * (τ ^ (1 / γ) * (N : ℝ)⁻¹) * τ ^ (1 - 1 / γ) =
          γ * (τ ^ (1 / γ) * τ ^ (1 - 1 / γ)) * (N : ℝ)⁻¹ by ring,
        ← Real.rpow_add hτ, show 1 / γ + (1 - 1 / γ) = 1 by ring, Real.rpow_one]))

/-- Uniform bound `μ_n ≤ Γ(2 - β) * (γ * τ) ^ β * N ^ (-β)` over `symGradedNode`. -/
theorem adiMu_symGraded_le {τ γ β : ℝ} {N n : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hN : 1 ≤ N) (hn : 2 * N + 1 ≤ n) :
    adiMu (symGradedNode τ γ N) β n ≤ Real.Gamma (2 - β) * (γ * τ) ^ β * (N : ℝ) ^ (-β) := by
  have hγ0 : 0 < γ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
  rw [adiMu_eq_gamma_mul_l1Step_rpow hβ1 ht hn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.Gamma_pos_of_pos (by linarith)).le
  exact (Real.rpow_le_rpow (l1Step_pos ht (by omega : 2 * N < n)).le
    (symGradedStep_le_gamma_tau_div_N hτ hγ hN hn) hβ0).trans_eq (by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN_pos.le,
      Real.rpow_neg hN_pos.le])

/-- Cubic bound `μ_n ^ 3 ≤ (Γ(2 - β) * (γ * τ) ^ β) ^ 3 * N ^ (-((3 / 2) * α))`. -/
theorem adiMu_cube_symGraded_le {τ γ α β : ℝ} {N n : ℕ} (hτ : 0 < τ) (hγ : 1 ≤ γ)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : β = α / 2) (hN : 1 ≤ N) (hn : 2 * N + 1 ≤ n) :
    adiMu (symGradedNode τ γ N) β n ^ 3 ≤
      (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3 * (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine (pow_le_pow_left₀ (adiMu_pos (by rw [hβ]; linarith)
    (strictMonoOn_symGradedNode_Ici hτ (by linarith) hN (2 * N)) hn).le
    (adiMu_symGraded_le hτ hγ (by rw [hβ]; linarith) (by rw [hβ]; linarith) hN hn) 3).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-β)) 3, ← Real.rpow_mul hN_pos.le, hβ]
  congr 2; ring

/-- Discrete L1 history sum `(W_{his})^{n-1}` in `\bar∂_t^β W^n`. -/
noncomputable def adiHistory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) (N : ℕ) (w : ℕ → E) (n : ℕ) : E :=
  (∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), (l1MeshWeight t β n (k +
    1) - l1MeshWeight t β n k) • w k) +
    l1MeshWeight t β n (2 * N + 1) • w (2 * N)

theorem adiHistory_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) (N : ℕ) (w : ℕ → E) : adiHistory t β N w = fun n ↦
      (∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), (l1MeshWeight t β n (k +
        1) - l1MeshWeight t β n k) • w k) +
        l1MeshWeight t β n (2 * N + 1) • w (2 * N) := by rfl

@[simp, grind =]
theorem adiHistory_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) (N : ℕ) (w : ℕ → E) (n : ℕ) : adiHistory t β N w n =
      (∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), (l1MeshWeight t β n (k +
        1) - l1MeshWeight t β n k) • w k) +
        l1MeshWeight t β n (2 * N + 1) • w (2 * N) := by rfl

/-- Exact history-sum identity `\bar∂_t^β w^n = A_0^{(n)} w^n - (w_{his})^{n-1}`. -/
theorem l1CaputoDiff_eq_smul_sub_adiHistory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) {N n : ℕ} (hn : 2 * N + 1 ≤ n) (w : ℕ → E) :
    l1CaputoDiff t β (2 * N) w n = l1MeshWeight t β n n • w n - adiHistory t β N w n := by
  let A := l1MeshWeight t β n
  have hsplit : l1CaputoDiff t β (2 * N) w n = (∑ k ∈ Finset.Icc (2 * N + 1) n, A k • w k) -
      ∑ k ∈ Finset.Icc (2 * N + 1) n, A k • w (k - 1) := by
    rw [l1CaputoDiff_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_sub ..
  have hfirst : ∑ k ∈ Finset.Icc (2 * N + 1) n, A k • w k =
      A n • w n + ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), A k • w k := by
    rw [show Finset.Icc (2 * N + 1) n = insert n (Finset.Icc (2 * N + 1) (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
  have hshift : ∑ k ∈ Finset.Icc (2 * N + 1) n, A k • w (k - 1) =
      A (2 * N + 1) • w (2 * N) + ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), A (k + 1) • w k := by
    have hbij : ∑ k ∈ Finset.Icc (2 * N + 1) n, A k • w (k - 1) =
        ∑ k ∈ Finset.Icc (2 * N) (n - 1), A (k + 1) • w k :=
      Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hk₁ _ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by simp⟩)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega)])
    rw [hbij, show Finset.Icc (2 * N) (n - 1) = insert (2 * N) (Finset.Icc (2 * N + 1) (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
  have hdiff : ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), (A (k + 1) - A k) • w k =
      (∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), A (k + 1) • w k) -
        ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), A k • w k := by
    simp only [sub_smul, Finset.sum_sub_distrib]
  rw [hsplit, hfirst, hshift, adiHistory_apply]; dsimp only [A] at hdiff ⊢; rw [hdiff]; abel

end ADIStepAndHistory

/-! ### 3. 2D Schemes, ADI Factorization, Existence, and Error System -/

section SchemesAndADIFactorization

/-- Exact semi-discrete 2D L1-SFOR equations (`num-scheme-2`). -/
structure IsExactSymL1Scheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (a₀ f R_u R_v R_s u_h v_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v_h n +
      dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u_h n) + u_h (n - 2 * N) = f n - R_v n + R_s n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    v_h n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) u_h n + R_u n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u_h n = a₀ n
  v_init : v_h (2 * N) = 0

/-- ADI-modified exact 2D L1-SFOR equations (`num-scheme-3`). -/
structure IsModifiedSymL1Scheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (a₀ f R_1 R_2 u_h v_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v_h n +
      dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u_h n) + u_h (n - 2 * N) = f n + R_1 n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    v_h n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) u_h n +
      (adiMu (symGradedNode τ γ N) β n ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n) + R_2 n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u_h n = a₀ n
  v_init : v_h (2 * N) = 0

/-- 2D weighted SYM L1-ADI numerical scheme (`num-scheme-4`). -/
structure IsSymL1ADIScheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (a₀ f U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) V n +
      dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (U n) + U (n - 2 * N) = f n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    V n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) U n +
      (adiMu (symGradedNode τ γ N) β n ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), U n = a₀ n
  v_init : V (2 * N) = 0

/-- Derivation of `num-scheme-2` (`IsExactSymL1Scheme2D`) from an exact 2D SFOR PDE solution. -/
theorem exactSymL1Scheme2D_of_pde {m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    {τ γ β : ℝ} {K N : ℕ} (hγ : γ ≠ 0) (hN : 1 ≤ N) [Fact (0 < h₁ * h₂)]
    {u v : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    {a₀ f R_s : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)} (hv0 : v 0 = 0)
    (hu_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u (symGradedNode τ γ N n) = a₀ n)
    (hv_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      v (symGradedNode τ γ N n) = caputoDeriv β 0 u (symGradedNode τ γ N n))
    (hpde : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 v (symGradedNode τ γ N n) +
        dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u (symGradedNode τ γ N n)) +
        u (symGradedNode τ γ N n - τ) = f n + R_s n) :
    IsExactSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f
      (fun n ↦ l1CaputoError τ γ β N n u) (fun n ↦ l1CaputoError τ γ β N n v) R_s
      (fun n ↦ u (symGradedNode τ γ N n)) (fun n ↦ v (symGradedNode τ γ N n)) := by
  let t := symGradedNode τ γ N
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, hu_hist, ?_⟩
  · have hdelay : u (t (n - 2 * N)) = u (t n - τ) := by
      dsimp [t]; rw [symGradedNode_sub_two_mul τ hN hγ (by have := (Finset.mem_Icc.mp hn).1; omega)]
    rw [hdelay, l1CaputoError_def]; ext p
    have h1 := congrArg (fun x ↦ x p) (hpde n hn)
    simp only [t, DiscreteL2Space.add_apply, DiscreteL2Space.sub_apply] at h1 ⊢; linarith
  · rw [hv_eq n hn, l1CaputoError_def]; abel
  · rw [symGradedNode_two_mul τ hN hγ, hv0]

/-- Rewriting `num-scheme-2` into `num-scheme-3` (`IsModifiedSymL1Scheme2D`). -/
theorem modifiedSymL1Scheme2D_of_exact (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {τ γ β : ℝ} {K N : ℕ}
    {a₀ f R_u R_v R_s u_h v_h : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (h : IsExactSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f R_u R_v R_s u_h v_h) :
    IsModifiedSymL1Scheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f (fun n ↦ -R_v n + R_s n)
      (fun n ↦ R_u n - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n)) u_h v_h :=
  ⟨fun n hn ↦ by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h.v_eq n hn,
    fun n hn ↦ by rw [h.u_eq n hn]; abel, h.u_hist, h.v_init⟩

/-- Matrix product factorization of the two 1D ADI factors into a Kronecker product. -/
theorem adi_matrix_kronecker_eq (m₁ m₂ : ℕ) (h₁ h₂ a μ : ℝ) :
    (a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
        μ • negSecondDiffXMatrix m₁ m₂ h₁) *
      (a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
        μ • negSecondDiffYMatrix m₁ m₂ h₂) =
      (a • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ
        (a • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) + μ • Matrix.dirichletLaplacian1D m₂ h₂) := by
  have hx : a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
      μ • negSecondDiffXMatrix m₁ m₂ h₁ =
      (a • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ 1 := by
    rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker,
      Matrix.one_kronecker_one, negSecondDiffXMatrix_def]
  have hy : a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
      μ • negSecondDiffYMatrix m₁ m₂ h₂ =
      1 ⊗ₖ (a • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) + μ • Matrix.dirichletLaplacian1D m₂ h₂) := by
    rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, negSecondDiffYMatrix_def]
  rw [hx, hy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Expansion of the factored ADI matrix when `a * μ = 1`. -/
theorem adi_matrix_expansion (m₁ m₂ : ℕ) (h₁ h₂ a μ : ℝ) (hμ : a * μ = 1) :
    (a • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) + μ • Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ
        (a • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) + μ • Matrix.dirichletLaplacian1D m₂ h₂) =
      (a ^ 2) • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
        dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ + (μ ^ 2) • mixedSecondDiffMatrix m₁ m₂ h₁ h₂ := by
  have hμα : μ * a = 1 := by linarith
  rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul, smul_smul, smul_smul, smul_smul, hμ, hμα,
    one_smul, one_smul, ← sq, ← sq, ← negSecondDiffXMatrix_def, ← negSecondDiffYMatrix_def,
    ← mixedSecondDiffMatrix_def, ← negSecondDiffXMatrix_add_negSecondDiffYMatrix]
  abel

/-- Equivalence between `IsSymL1ADIScheme2D` (`num-scheme-4`) and the factored ADI system. -/
theorem symL1ADIStep_iff_factored (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {N n : ℕ} (ht : StrictMonoOn t (Ici (2 * N)))
    (hn : 2 * N + 1 ≤ n) (f U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    let a := l1MeshWeight t β n n; let μ := adiMu t β n
    (l1CaputoDiff t β (2 * N) V n + dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (U n) +
        U (n - 2 * N) = f n ∧
      V n = l1CaputoDiff t β (2 * N) U n + (μ ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) ↔
    (((a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
          μ • negSecondDiffXMatrix m₁ m₂ h₁) *
        (a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
          μ • negSecondDiffYMatrix m₁ m₂ h₂)) *ᵥ (U n) =
        ⇑(adiHistory t β N V n - U (n - 2 * N) + f n + a • adiHistory t β N U n) ∧
      V n = l1CaputoDiff t β (2 * N) U n + (μ ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) := by
  intro a μ
  have haμ : a * μ = 1 := l1MeshWeight_self_mul_adiMu hβ1 ht hn
  have hmul_lhs : (((a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
        μ • negSecondDiffXMatrix m₁ m₂ h₁) *
      (a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
        μ • negSecondDiffYMatrix m₁ m₂ h₂)) *ᵥ (U n)) =
      ⇑((a ^ 2) • U n + dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (U n) +
        (μ ^ 2) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) := by
    ext p
    rw [(adi_matrix_kronecker_eq m₁ m₂ h₁ h₂ a μ).trans (adi_matrix_expansion m₁ m₂ h₁ h₂ a μ haμ),
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, DiscreteL2Space.add_apply,
      DiscreteL2Space.smul_apply, dirichletLaplacian2DCLM_apply, mixedSecondDiffCLM_apply]
  have hV_his := l1CaputoDiff_eq_smul_sub_adiHistory t β hn V
  have hU_his := l1CaputoDiff_eq_smul_sub_adiHistory t β hn U
  have h_a_mu3 : a * μ ^ 3 = μ ^ 2 := by rw [pow_succ', ← mul_assoc, haμ, one_mul]
  have h_haV : V n = l1CaputoDiff t β (2 * N) U n +
      (μ ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n) →
      a • V n = (a ^ 2) • U n + (μ ^ 2) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n) -
        a • adiHistory t β N U n := fun hu_eq ↦ by
    rw [hu_eq, hU_his, smul_add, smul_sub, smul_smul, smul_smul, ← sq, h_a_mu3]; abel
  constructor
  · rintro ⟨hv_eq, hu_eq⟩; refine ⟨?_, hu_eq⟩
    rw [hV_his, h_haV hu_eq] at hv_eq; rw [hmul_lhs]; congr 1; rw [← hv_eq]; abel
  · rintro ⟨hf_eq, hu_eq⟩; refine ⟨?_, hu_eq⟩
    rw [hmul_lhs] at hf_eq; have hf_vec := DFunLike.coe_injective hf_eq
    rw [hV_his, h_haV hu_eq]
    calc (a ^ 2) • U n + (μ ^ 2) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n) -
          a • adiHistory t β N U n - adiHistory t β N V n +
          dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (U n) + U (n - 2 * N)
        = ((a ^ 2) • U n + dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (U n) +
            (μ ^ 2) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n)) -
          a • adiHistory t β N U n - adiHistory t β N V n + U (n - 2 * N) := by abel
      _ = f n := by rw [hf_vec]; abel

private lemma l1CaputoDiff_split_last {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) {N n : ℕ} (hn : 2 * N + 1 ≤ n) (w : ℕ → E) :
    l1CaputoDiff t β (2 * N) w n = l1MeshWeight t β n n • (w n - w (n - 1)) +
      ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), l1MeshWeight t β n k • (w k - w (k - 1)) := by
  rw [l1CaputoDiff_def, show Finset.Icc (2 * N + 1) n = insert n (Finset.Icc (2 * N + 1) (n - 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]

private noncomputable def symL1ADIStepPair (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (a₀ f : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) ×
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)
  | n => if hn : n ≤ 2 * N then (a₀ n, 0) else
      let t := symGradedNode τ γ N; let a := l1MeshWeight t β n n; let μ := a⁻¹
      let histU := (∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        (l1MeshWeight t β n (k.1 + 1) - l1MeshWeight t β n k.1) •
          (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f k.1).1) +
        l1MeshWeight t β n (2 * N + 1) • (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (2 * N)).1
      let histV := (∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        (l1MeshWeight t β n (k.1 + 1) - l1MeshWeight t β n k.1) •
          (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f k.1).2) +
        l1MeshWeight t β n (2 * N + 1) • (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (2 * N)).2
      let rhs := histV - (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (n - 2 * N)).1 +
        f n + a • histU
      let Mx := Matrix.diagonal (fun _ ↦ a) + μ • Matrix.dirichletLaplacian1D m₁ h₁
      let My := Matrix.diagonal (fun _ ↦ a) + μ • Matrix.dirichletLaplacian1D m₂ h₂
      let Un : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := ⟨(Mx⁻¹ ⊗ₖ My⁻¹) *ᵥ rhs⟩
      let tailU := ∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach, l1MeshWeight t β n k.1 •
        ((symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f k.1).1 -
          (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (k.1 - 1)).1)
      (Un, a • (Un - (symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f (n - 1)).1) + tailU +
        (μ ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ Un)
termination_by n => n
decreasing_by all_goals (try have := (Finset.mem_Icc.mp k.2).2); omega

/-- **Unconditional existence of a solution to the 2D weighted SYM L1-ADI scheme (`num-scheme-4`)**
for all `N ≥ 1`. -/
theorem exists_isSymL1ADIScheme2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {τ γ β : ℝ} (K : ℕ) {N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hN : 1 ≤ N)
    (a₀ f : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ∃ U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂),
      IsSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f U V := by
  let P := symL1ADIStepPair m₁ m₂ h₁ h₂ τ γ β N hN a₀ f
  let U : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun n ↦ (P n).1
  let V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := fun n ↦ (P n).2
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hstep : ∀ n : ℕ, 2 * N + 1 ≤ n →
      l1CaputoDiff (symGradedNode τ γ N) β (2 * N) V n +
          dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (U n) + U (n - 2 * N) = f n ∧
        V n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) U n +
          (adiMu (symGradedNode τ γ N) β n ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n) := by
    intro n hn; have hn_not : ¬ n ≤ 2 * N := by omega
    let t := symGradedNode τ γ N; let a := l1MeshWeight t β n n; let μ := adiMu t β n
    have ha_pos : 0 < a := l1MeshWeight_pos hβ1 ht (by omega) le_rfl
    have hμ_pos : 0 < μ := adiMu_pos hβ1 ht hn
    let Mx := a • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) + μ • Matrix.dirichletLaplacian1D m₁ h₁
    let My := a • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) + μ • Matrix.dirichletLaplacian1D m₂ h₂
    have hMx : Matrix.diagonal (fun _ ↦ a) + μ • Matrix.dirichletLaplacian1D m₁ h₁ = Mx := by
      simp [Mx, Matrix.smul_one_eq_diagonal]
    have hMy : Matrix.diagonal (fun _ ↦ a) + μ • Matrix.dirichletLaplacian1D m₂ h₂ = My := by
      simp [My, Matrix.smul_one_eq_diagonal]
    let rhs := adiHistory t β N V n - U (n - 2 * N) + f n + a • adiHistory t β N U n
    let Un_def : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := ⟨(Mx⁻¹ ⊗ₖ My⁻¹) *ᵥ rhs⟩
    let tailU := ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), l1MeshWeight t β n k • (U k - U (k - 1))
    have hP_unfold : P n = (Un_def, a • (Un_def - U (n - 1)) + tailU +
        (μ ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ Un_def) := by
      dsimp only [P]; conv_lhs => rw [symL1ADIStepPair]; simp only [hn_not, ↓reduceDIte]
      have hhU := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ (l1MeshWeight t β n (k + 1) - l1MeshWeight t β n k) • U k)
      have hhV := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ (l1MeshWeight t β n (k + 1) - l1MeshWeight t β n k) • V k)
      have htU := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ l1MeshWeight t β n k • (U k - U (k - 1)))
      dsimp only [rhs, Un_def, tailU]; rw [adiHistory_apply, adiHistory_apply]
      simp only [U, V, P, t, a, μ, adiMu_apply] at hhU hhV htU hMx hMy ⊢
      rw [hMx, hMy, hhU, hhV, htU]
    have hUn : U n = Un_def := congrArg Prod.fst hP_unfold
    have hVn : V n = a • (U n - U (n - 1)) + tailU +
        (μ ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (U n) := hUn ▸ congrArg Prod.snd hP_unfold
    have hMx_pd : Mx.PosDef := hMx ▸ (Matrix.PosDef.diagonal fun _ ↦ ha_pos).add
      ((Matrix.posDef_dirichletLaplacian1D m₁
        (left_ne_zero_of_mul (Fact.out : 0 < h₁ * h₂).ne')).smul hμ_pos)
    have hMy_pd : My.PosDef := hMy ▸ (Matrix.PosDef.diagonal fun _ ↦ ha_pos).add
      ((Matrix.posDef_dirichletLaplacian1D m₂
        (right_ne_zero_of_mul (Fact.out : 0 < h₁ * h₂).ne')).smul hμ_pos)
    have hsolve : ((a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
          μ • negSecondDiffXMatrix m₁ m₂ h₁) *
        (a • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) +
          μ • negSecondDiffYMatrix m₁ m₂ h₂)) *ᵥ (U n) = ⇑rhs := by
      rw [adi_matrix_kronecker_eq, hUn]; change (Mx ⊗ₖ My) *ᵥ ((Mx⁻¹ ⊗ₖ My⁻¹) *ᵥ rhs) = ⇑rhs
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
        Matrix.mul_nonsing_inv Mx ((Matrix.isUnit_iff_isUnit_det Mx).mp hMx_pd.isUnit),
        Matrix.mul_nonsing_inv My ((Matrix.isUnit_iff_isUnit_det My).mp hMy_pd.isUnit),
        Matrix.one_kronecker_one, Matrix.one_mulVec]
    exact (symL1ADIStep_iff_factored m₁ m₂ h₁ h₂ hβ1 ht hn f U V).mpr
      ⟨hsolve, by rw [hVn, l1CaputoDiff_split_last t β hn U]⟩
  refine ⟨U, V, fun n hn ↦ (hstep n (Finset.mem_Icc.mp hn).1).1,
    fun n hn ↦ (hstep n (Finset.mem_Icc.mp hn).1).2, fun n hn ↦ ?_, ?_⟩
  · dsimp only [U, P]; rw [symL1ADIStepPair]; simp only [(Finset.mem_Icc.mp hn).2, ↓reduceDIte]
  · dsimp only [V, P]; rw [symL1ADIStepPair]; simp only [le_rfl, ↓reduceDIte]

/-- **2D SYM L1-ADI error system (`error-system-2`)** for `eU` and `eV`. -/
structure IsSymL1ErrorSystem2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (τ γ β : ℝ) (K N : ℕ)
    (R_1 R_2 eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : Prop where
  v_err : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    l1CaputoDiff (symGradedNode τ γ N) β (2 * N) eV n +
      dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (eU n) + eU (n - 2 * N) = R_1 n
  u_err : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    eV n = l1CaputoDiff (symGradedNode τ γ N) β (2 * N) eU n +
      (adiMu (symGradedNode τ γ N) β n ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (eU n) + R_2 n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), eU n = 0
  v_init : eV (2 * N) = 0

/-- **Derivation of `error-system-2` from exact 2D SFOR PDE and `num-scheme-4`**. -/
theorem symL1ADI_2D_error_system_of_scheme {m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    {τ γ β : ℝ} {K N : ℕ} (hγ : γ ≠ 0) (hN : 1 ≤ N) [Fact (0 < h₁ * h₂)]
    {u v : ℝ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    {a₀ f R_s U V : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)} (hv0 : v 0 = 0)
    (hu_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u (symGradedNode τ γ N n) = a₀ n)
    (hv_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      v (symGradedNode τ γ N n) = caputoDeriv β 0 u (symGradedNode τ γ N n))
    (hpde : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 v (symGradedNode τ γ N n) +
        dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u (symGradedNode τ γ N n)) +
        u (symGradedNode τ γ N n - τ) = f n + R_s n)
    (hscheme : IsSymL1ADIScheme2D m₁ m₂ h₁ h₂ τ γ β K N a₀ f U V) :
    IsSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun n ↦ -l1CaputoError τ γ β N n v + R_s n)
      (fun n ↦ l1CaputoError τ γ β N n u - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u (symGradedNode τ γ N n)))
      (fun n ↦ u (symGradedNode τ γ N n) - U n) (fun n ↦ v (symGradedNode τ γ N n) - V n) := by
  let t := symGradedNode τ γ N
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · have hdelay : u (t (n - 2 * N)) = u (t n - τ) := by
      dsimp [t]; rw [symGradedNode_sub_two_mul τ hN hγ (by have := (Finset.mem_Icc.mp hn).1; omega)]
    change l1CaputoDiff t β (2 * N) ((fun k ↦ v (t k)) - V) n +
        dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u (t n) - U n) +
        (u (t (n - 2 * N)) - U (n - 2 * N)) = -l1CaputoError τ γ β N n v + R_s n
    rw [l1CaputoDiff_sub, map_sub, hdelay, l1CaputoError_def]; ext p
    have h1 := congrArg (fun x ↦ x p) (hpde n hn)
    have h2 := congrArg (fun x ↦ x p) (hscheme.v_eq n hn)
    simp only [t, DiscreteL2Space.add_apply, DiscreteL2Space.sub_apply,
      DiscreteL2Space.neg_apply] at h1 h2 ⊢; linarith
  · change v (t n) - V n = l1CaputoDiff t β (2 * N) ((fun k ↦ u (t k)) - U) n +
      (adiMu t β n ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u (t n) - U n) +
      (l1CaputoError τ γ β N n u - (adiMu t β n ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u (t n)))
    rw [l1CaputoDiff_sub, map_sub, smul_sub, hv_eq n hn, hscheme.u_eq n hn, l1CaputoError_def]
    dsimp [t]; abel
  · rw [hu_hist n hn, hscheme.u_hist n hn, sub_self]
  · rw [symGradedNode_two_mul τ hN hγ, hv0, hscheme.v_init, sub_self]

end SchemesAndADIFactorization

/-! ### 4. Step Energy Inequality and Unconditional Convergence (`Theorem thm-conv-ADI`) -/

section UnconditionalConvergence2D

private lemma clm_l1CaputoDiff_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (D : E₁ →L[ℝ] E₂) (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (u : ℕ → E₁) (n : ℕ) :
    D (l1CaputoDiff t β n₀ u n) = l1CaputoDiff t β n₀ (fun k ↦ D (u k)) n := by
  simp only [l1CaputoDiff_def, map_sum, map_smul, map_sub]

/-- **2D ADI step energy inequality** (`Theorem thm-conv-ADI`). -/
theorem symL1ADI_2D_step_energy_ineq {m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    {τ γ β : ℝ} {K N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hN : 1 ≤ N) [Fact (0 < h₁ * h₂)]
    {R_1 R_2 eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (herr : IsSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N R_1 R_2 eU eV)
    {n : ℕ} (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    (1 / 2 : ℝ) * l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ ‖eV k‖ ^ 2 + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (eU k)‖ ^ 2) n ≤
      (‖R_1 n‖ + ‖eU (n - 2 * N)‖ + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (R_2 n)‖) *
        (‖eV n‖ + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (eU n)‖) := by
  let t := symGradedNode τ γ N; let D := discreteGrad2DCLM m₁ m₂ h₁ h₂
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hu_eq := congrArg D (herr.u_err n hn)
  rw [map_add, map_add, map_smul, clm_l1CaputoDiff_eq D t β (2 * N) eU n] at hu_eq
  have h1 : ⟪l1CaputoDiff t β (2 * N) eV n, eV n⟫ + ⟪D (eU n), D (eV n)⟫ + ⟪eU (n - 2 * N), eV n⟫ =
      ⟪R_1 n, eV n⟫ := by
    rw [← inner_dirichletLaplacian2DCLM_eq_inner_grad m₁ m₂ h₁ h₂ (eU n) (eV n), ← inner_add_left,
      ← inner_add_left, herr.v_err n hn]
  have h2 : ⟪D (eU n), D (eV n)⟫ = ⟪l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) n, D (eU n)⟫ +
      adiMu t β n ^ 3 * ⟪D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (eU n)), D (eU n)⟫ +
      ⟪D (R_2 n), D (eU n)⟫ := by
    rw [real_inner_comm (D (eV n)) (D (eU n)), hu_eq, inner_add_left, inner_add_left,
      real_inner_smul_left]
  have hmu_nn : 0 ≤ adiMu t β n ^ 3 * ⟪D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (eU n)), D (eU n)⟫ :=
    mul_nonneg (pow_nonneg (adiMu_pos hβ1 ht (Finset.mem_Icc.mp hn).1).le 3)
      (inner_discreteGrad2DCLM_mixedSecondDiffCLM_nonneg m₁ m₂ h₁ h₂ (eU n))
  have hid : ⟪l1CaputoDiff t β (2 * N) eV n, eV n⟫ +
      ⟪l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) n, D (eU n)⟫ ≤
      ⟪R_1 n - eU (n - 2 * N), eV n⟫ + ⟪-D (R_2 n), D (eU n)⟫ := by
    rw [inner_sub_left, inner_neg_left]; linarith
  have hcoer_v := inner_l1CaputoDiff_self_ge_discreteL2 hτ hγ hβ0 hβ1 hN eV n
  have hcoer_u := inner_l1CaputoDiff_self_ge_discreteL2 hτ hγ hβ0 hβ1 hN (fun k ↦ D (eU k)) n
  have hadd_diff := l1CaputoDiff_add t β (2 * N) (fun k ↦ ‖eV k‖ ^ 2) (fun k ↦ ‖D (eU k)‖ ^ 2) n
  have hcs1 : ⟪R_1 n - eU (n - 2 * N), eV n⟫ ≤ (‖R_1 n‖ + ‖eU (n - 2 * N)‖) * ‖eV n‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
  have hcs2 : ⟪-D (R_2 n), D (eU n)⟫ ≤ ‖D (R_2 n)‖ * ‖D (eU n)‖ := by
    simpa [norm_neg] using real_inner_le_norm (-D (R_2 n)) (D (eU n))
  have hprod : (‖R_1 n‖ + ‖eU (n - 2 * N)‖) * ‖eV n‖ + ‖D (R_2 n)‖ * ‖D (eU n)‖ ≤
      (‖R_1 n‖ + ‖eU (n - 2 * N)‖ + ‖D (R_2 n)‖) * (‖eV n‖ + ‖D (eU n)‖) := by
    have : 0 ≤ ‖R_1 n‖ + ‖eU (n - 2 * N)‖ := by positivity
    nlinarith [norm_nonneg (D (R_2 n)), norm_nonneg (eV n), norm_nonneg (D (eU n))]
  change (1 / 2 : ℝ) * l1CaputoDiff t β (2 * N)
      ((fun k ↦ ‖eV k‖ ^ 2) + fun k ↦ ‖D (eU k)‖ ^ 2) n ≤ _
  dsimp only [t, D] at hadd_diff hcoer_v hcoer_u hid hcs1 hcs2 hprod ⊢; linarith

private lemma l1_gronwall_coupled_sq_zero {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Ici n₀)) (hn : n₀ < n) (u v g : ℕ → ℝ)
    (hu0 : u n₀ = 0) (hv0 : v n₀ = 0) (hg_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ g j)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤ (u j + v j) * g j) :
    u n + v n ≤ 2 * (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
      fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j := by
  let w : ℕ → ℝ := fun k ↦ u k + v k
  let F : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * g j
  let S : ℝ := (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ F
  obtain ⟨m, hm_mem, hm_max⟩ :=
    (Finset.Icc n₀ n).exists_max_image w ⟨n, Finset.mem_Icc.mpr ⟨hn.le, le_rfl⟩⟩
  have hwn_le := hm_max n (Finset.mem_Icc.mpr ⟨hn.le, le_rfl⟩)
  rcases le_or_gt (w m) 0 with hwm0 | hwm_pos
  · have hS_nn : 0 ≤ S := (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (l1CompKernelP_nonneg hβ0 hβ1 ht) (hg_nn j hj)).trans
      (Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    dsimp only [w] at hwn_le; linarith
  · have hm_gt : n₀ < m := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm_mem).1 with rfl | hgt
      · dsimp only [w] at hwm_pos; linarith [hu0, hv0]
      · exact hgt
    have hker := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hm_gt.le (fun k ↦ u k ^ 2 + v k ^ 2)
    rw [show u n₀ ^ 2 + v n₀ ^ 2 = 0 by simp [hu0, hv0], sub_zero] at hker
    have hsum_le : u m ^ 2 + v m ^ 2 ≤ w m * F m := by
      rw [← hker, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_in : j ∈ Finset.Icc (n₀ + 1) n := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hm_mem).2⟩
      have hwj := hm_max j (Finset.mem_Icc.mpr
        ⟨Nat.le_of_succ_le (Finset.mem_Icc.mp hj_in).1, (Finset.mem_Icc.mp hj_in).2⟩)
      have hP_nn := l1CompKernelP_nonneg hβ0 hβ1 ht (n := m) (j := j)
      calc l1CompKernelP t β n₀ m j * l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j
          ≤ l1CompKernelP t β n₀ m j * (w j * g j) :=
            mul_le_mul_of_nonneg_left (hineq j hj_in) hP_nn
        _ ≤ l1CompKernelP t β n₀ m j * (w m * g j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwj (hg_nn j hj_in)) hP_nn
        _ = w m * (l1CompKernelP t β n₀ m j * g j) := by ring
    have hFm_le : F m ≤ S :=
      Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hm_gt, (Finset.mem_Icc.mp hm_mem).2⟩)
    have hsq_lb : (1 / 2 : ℝ) * w m ^ 2 ≤ u m ^ 2 + v m ^ 2 := by
      dsimp only [w]; nlinarith [sq_nonneg (u m - v m)]
    have hwm_le : w m ≤ 2 * S := by nlinarith [mul_le_mul_of_nonneg_left hFm_le hwm_pos.le]
    dsimp only [w] at hwn_le; linarith

private lemma affine_iterate_nonneg {A₀ q : ℝ} (hA₀ : 0 ≤ A₀) (hq : 0 ≤ q) (ℓ : ℕ) :
    0 ≤ (fun x ↦ A₀ + q * x)^[ℓ] 0 := by
  induction ℓ with | zero => simp | succ ℓ _ => rw [Function.iterate_succ_apply']; positivity

private lemma sum_l1CompKernelP_symGraded_le {τ γ β : ℝ} {K N k : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 1 ≤ N)
    (hk : k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j ≤
      ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β) := by
  have hk_mem := Finset.mem_Icc.mp hk
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hsum := sum_l1CompKernelP_le hβ0 hβ1 ht (by omega : 2 * N ≤ k)
  have htK : symGradedNode τ γ N (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
  have htk_nn : 0 ≤ symGradedNode τ γ N k - symGradedNode τ γ N (2 * N) :=
    sub_nonneg.mpr (ht.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega))
  have htk_le : symGradedNode τ γ N k - symGradedNode τ γ N (2 * N) ≤ (K : ℝ) * τ := by
    rw [symGradedNode_two_mul τ hN hγ.ne', sub_zero, ← htK]
    exact ht.monotoneOn (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hk_mem.2
  exact hsum.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow htk_nn htk_le hβ0.le)
    (Real.Gamma_pos_of_pos (by linarith)).le)

private lemma sum_l1CompKernelP_mul_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ k : ℕ} (ht : StrictMonoOn t (Ici n₀)) {M_P A : ℝ}
    (hP : ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j ≤ M_P)
    (f0 : ℕ → ℝ) (hf : ∀ j ∈ Finset.Icc (n₀ + 1) k, f0 j ≤ A) (hA : 0 ≤ A) :
    ∑ j ∈ Finset.Icc (n₀ + 1) k, l1CompKernelP t β n₀ k j * f0 j ≤ M_P * A :=
  (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hf j hj)
    (l1CompKernelP_nonneg hβ0 hβ1 ht)).trans
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hP hA)

/-- Explicit mesh-independent convergence constant for `Theorem thm-conv-ADI`. -/
noncomputable def symL1ConvConst2D (τ γ α : ℝ) (K : ℕ) (L₁ L₂ C_u C_v C_s C_mix : ℝ) : ℝ :=
  let β := α / 2; let M_P := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  let C_μ := (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3
  (fun x ↦ 4 * max (C_v + C_u + M_P * C_μ * C_mix) (M_P * C_s) + (2 * min L₁ L₂ * M_P) * x)^[K] 0

theorem symL1ConvConst2D_def (τ γ α : ℝ) (K : ℕ) (L₁ L₂ C_u C_v C_s C_mix : ℝ) :
    symL1ConvConst2D τ γ α K L₁ L₂ C_u C_v C_s C_mix =
      let β := α / 2; let M_P := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
      let C_μ := (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3
      (fun x ↦ 4 * max (C_v + C_u + M_P * C_μ * C_mix) (M_P * C_s) +
        (2 * min L₁ L₂ * M_P) * x)^[K] 0 := by rfl

private lemma symL1ADI_2D_step_gronwall {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)]
    {τ γ β : ℝ} {K N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hN : 1 ≤ N)
    {R_u R_v R_s u_h eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (herr : IsSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun n ↦ -R_v n + R_s n)
      (fun n ↦ R_u n - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n)) eU eV)
    {n : ℕ} (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    let t := symGradedNode τ γ N; let D := discreteGrad2DCLM m₁ m₂ h₁ h₂
    let g : ℕ → ℝ := fun j ↦ 2 * (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖ +
      adiMu t β j ^ 3 * ‖D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖)
    ‖eV n‖ + ‖D (eU n)‖ ≤ 2 * (Finset.Icc (2 * N + 1) n).sup'
      ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, le_rfl⟩⟩
      (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * g j) := by
  intro t D g; have hn_mem := Finset.mem_Icc.mp hn
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  refine l1_gronwall_coupled_sq_zero hβ0 hβ1 ht hn_mem.1 (fun k ↦ ‖eV k‖) (fun k ↦ ‖D (eU k)‖)
    g (by rw [herr.v_init, norm_zero])
    (by rw [herr.u_hist (2 * N) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), map_zero, norm_zero])
    (fun j hj ↦ by
      have hmu := (adiMu_pos hβ1 ht (Finset.mem_Icc.mp hj).1).le; dsimp [g]; positivity)
    fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hst := symL1ADI_2D_step_energy_ineq hτ hγ hβ0 hβ1 hN herr
    (Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans hn_mem.2⟩)
  have hR1 : ‖-R_v j + R_s j‖ ≤ ‖R_v j‖ + ‖R_s j‖ := by
    simpa [norm_neg] using norm_add_le (-R_v j) (R_s j)
  have hR2 : ‖D (R_u j - (adiMu t β j ^ 3) • mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖ ≤
      ‖D (R_u j)‖ + adiMu t β j ^ 3 * ‖D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖ := by
    rw [map_sub, map_smul]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (adiMu_pos hβ1 ht hj_mem.1).le 3)])
  dsimp only [t, D, g] at hst hR1 hR2 ⊢
  have hbd : ‖-R_v j + R_s j‖ + ‖eU (j - 2 * N)‖ +
      ‖D (R_u j - (adiMu (symGradedNode τ γ N) β j ^ 3) •
        mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖ ≤
      ‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖ +
        adiMu (symGradedNode τ γ N) β j ^ 3 *
          ‖D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ ‖eV j‖ + ‖D (eU j)‖)
  linarith

/-- **Unconditional convergence of the 2D weighted SYM L1-ADI scheme (`Theorem thm-conv-ADI`)**:
proved unconditionally for all `N ≥ 1` across `2 * N + 1 ≤ n ≤ 2 * (K + 1) * N`. -/
theorem symL1ADI_2D_unconditional_convergence {m₁ m₂ : ℕ} {h₁ h₂ L₁ L₂ : ℝ}
    {τ γ α β C_u C_v C_s C_mix : ℝ} {K N : ℕ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)]
    (hmh₁ : ((m₁ : ℝ) + 1) * h₁ ≤ L₁) (hmh₂ : ((m₂ : ℝ) + 1) * h₂ ≤ L₂)
    (hτ : 0 < τ) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hβ : β = α / 2)
    (hN : 1 ≤ N) (hCs : 0 ≤ C_s)
    {R_u R_v R_s u_h eU eV : ℕ → DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (herr : IsSymL1ErrorSystem2D m₁ m₂ h₁ h₂ τ γ β K N (fun n ↦ -R_v n + R_s n)
      (fun n ↦ R_u n - (adiMu (symGradedNode τ γ N) β n ^ 3) •
        mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h n)) eU eV)
    (hRu : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (R_u j)‖ ≤ C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)))
    (hRv : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
        ‖R_v j‖ ≤ C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)))
    (hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * (h₁ ^ 2 + h₂ ^ 2))
    (hMix : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖ ≤ C_mix) :
    ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖eV n‖ + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (eU n)‖ ≤
        symL1ConvConst2D τ γ α K L₁ L₂ C_u C_v C_s C_mix *
          ((N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α)) + h₁ ^ 2 + h₂ ^ 2) := by
  by_cases hK0 : K = 0
  · subst hK0; intro n hn; have := Finset.mem_Icc.mp hn; omega
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  have hγ0 : 0 < γ := by linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  let t := symGradedNode τ γ N; let D := discreteGrad2DCLM m₁ m₂ h₁ h₂
  let M_P : ℝ := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  let C_μ : ℝ := (Real.Gamma (2 - β) * (γ * τ) ^ β) ^ 3
  let M1 : ℝ := max (C_v + C_u + M_P * C_μ * C_mix) (M_P * C_s)
  let stepF : ℝ → ℝ := fun x ↦ 4 * M1 + (2 * min L₁ L₂ * M_P) * x
  let p0 : ℝ := (N : ℝ) ^ (-min (γ * β) ((3 / 2 : ℝ) * α))
  let E_err : ℝ := p0 + h₁ ^ 2 + h₂ ^ 2
  have hG : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hMP_nn : 0 ≤ M_P := by dsimp [M_P]; positivity
  have hCμ_nn : 0 ≤ C_μ := by dsimp [C_μ]; positivity
  have hA₀_nn : 0 ≤ 4 * M1 := mul_nonneg (by norm_num) (le_max_of_le_right (mul_nonneg hMP_nn hCs))
  have hq_nn : 0 ≤ 2 * min L₁ L₂ * M_P :=
    mul_nonneg (mul_nonneg two_pos.le (lt_min hL₁ hL₂).le) hMP_nn
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0_nn : 0 ≤ p0 := Real.rpow_nonneg hN_pos.le _
  have hE_nn : 0 ≤ E_err := by dsimp [E_err]; positivity
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
  have h2N1 : 2 * N + 1 ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
    Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith⟩
  have hCu_nn : 0 ≤ C_u := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hN_pos _)).mp
    ((Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht)
      (norm_nonneg _)).trans (hRu (2 * N + 1) h2N1))
  have hCv_nn : 0 ≤ C_v := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hN_pos _)).mp
    ((Finset.sum_nonneg fun _ _ ↦ mul_nonneg (l1CompKernelP_nonneg hβ0.le hβ1 ht)
      (norm_nonneg _)).trans (hRv (2 * N + 1) h2N1))
  have hCmix_nn : 0 ≤ C_mix := (norm_nonneg _).trans (hMix (2 * N + 1) h2N1)
  have h4terms : C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)) + M_P * (C_s * (h₁ ^ 2 + h₂ ^ 2)) +
      C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)) +
      M_P * (C_μ * (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) * C_mix) ≤ M1 * E_err := by
    have hexp1 : (N : ℝ) ^ (-min (γ * β) (2 - β)) ≤ p0 := Real.rpow_le_rpow_of_exponent_le hN_ge1
      (neg_le_neg (le_min (min_le_left _ _) ((min_le_right _ _).trans (by rw [hβ]; linarith))))
    have hexp2 : (N : ℝ) ^ (-min (γ * α) (2 - β)) ≤ p0 := Real.rpow_le_rpow_of_exponent_le hN_ge1
      (neg_le_neg (le_min
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by rw [hβ]; linarith) hγ0.le))
        ((min_le_right _ _).trans (by rw [hβ]; linarith))))
    have hexp3 : (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) ≤ p0 :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (min_le_right _ _))
    have h1 := mul_le_mul_of_nonneg_left hexp1 hCv_nn
    have h2 := mul_le_mul_of_nonneg_left hexp2 hCu_nn
    have h3 := mul_le_mul_of_nonneg_left hexp3 (by positivity : 0 ≤ M_P * C_μ * C_mix)
    calc C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)) + M_P * (C_s * (h₁ ^ 2 + h₂ ^ 2)) +
          C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)) +
          M_P * (C_μ * (N : ℝ) ^ (-((3 / 2 : ℝ) * α)) * C_mix)
        ≤ (C_v + C_u + M_P * C_μ * C_mix) * p0 + (M_P * C_s) * (h₁ ^ 2 + h₂ ^ 2) := by linarith
      _ ≤ M1 * p0 + M1 * (h₁ ^ 2 + h₂ ^ 2) := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = M1 * E_err := by dsimp only [E_err]; ring
  let g : ℕ → ℝ := fun j ↦ 2 * (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖ +
    adiMu t β j ^ 3 * ‖D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖)
  have hblock : ∀ ℓ : ℕ, ℓ ≤ K → ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (ℓ + 1) * N),
      ‖eV n‖ + ‖D (eU n)‖ ≤ stepF^[ℓ] 0 * E_err := by
    intro ℓ; induction ℓ with
    | zero => intro _ n hn; have := Finset.mem_Icc.mp hn; omega
    | succ ℓ ih =>
      intro hℓK n hn; have hn_mem := Finset.mem_Icc.mp hn
      have hn_all : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
        Finset.mem_Icc.mpr ⟨hn_mem.1, hn_mem.2.trans (by nlinarith)⟩
      have hih := ih (Nat.le_of_succ_le hℓK)
      have hB_nn : 0 ≤ stepF^[ℓ] 0 := affine_iterate_nonneg hA₀_nn hq_nn ℓ
      refine (symL1ADI_2D_step_gronwall hτ hγ0 hβ0.le hβ1 hN herr hn_all).trans ?_
      have hsup_le : (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn_mem.1, le_rfl⟩⟩
            (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * g j) ≤
          2 * (M1 * E_err + M_P * ((min L₁ L₂ / 2) * (stepF^[ℓ] 0 * E_err))) := by
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hk_mem := Finset.mem_Icc.mp hk
        have hk_all : k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
          Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (hn_mem.2.trans (by nlinarith))⟩
        have hP_sum := sum_l1CompKernelP_symGraded_le hτ hγ0 hβ0 hβ1 hN hk_all
        let P : ℕ → ℝ := l1CompKernelP t β (2 * N) k
        have hsum_Rs := sum_l1CompKernelP_mul_le hβ0.le hβ1 ht hP_sum (fun j ↦ ‖R_s j‖)
          (fun j hj ↦ hRs j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk_all).2⟩)) (by positivity)
        have hsum_mix := sum_l1CompKernelP_mul_le hβ0.le hβ1 ht hP_sum
          (fun j ↦ adiMu t β j ^ 3 * ‖D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖)
          (fun j hj ↦ mul_le_mul
            (adiMu_cube_symGraded_le hτ hγ hα0 hα1 hβ hN (Finset.mem_Icc.mp hj).1)
            (hMix j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
              (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk_all).2⟩))
            (norm_nonneg _) (by positivity)) (by positivity)
        have hsum_del := sum_l1CompKernelP_mul_le hβ0.le hβ1 ht hP_sum (fun j ↦ ‖eU (j - 2 * N)‖)
          (A := (min L₁ L₂ / 2) * (stepF^[ℓ] 0 * E_err)) (fun j hj ↦ by
            have hj_mem := Finset.mem_Icc.mp hj
            rcases le_or_gt j (4 * N) with hj4 | hj4
            · rw [herr.u_hist (j - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), norm_zero]
              exact mul_nonneg (div_nonneg (lt_min hL₁ hL₂).le two_pos.le) (mul_nonneg hB_nn hE_nn)
            · have hk_hi : k ≤ 2 * (ℓ + 1) * N + 2 * N := by
                have := hk_mem.2.trans hn_mem.2; linarith
              have hgrad := (le_add_of_nonneg_left (norm_nonneg _)).trans
                (hih (j - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              exact (norm_le_domain_mul_discreteGrad2DCLM hL₁ hL₂ hh₁ hh₂ hmh₁ hmh₂
                (eU (j - 2 * N))).trans (mul_le_mul_of_nonneg_left hgrad
                  (div_nonneg (lt_min hL₁ hL₂).le two_pos.le)))
          (mul_nonneg (div_nonneg (lt_min hL₁ hL₂).le two_pos.le) (mul_nonneg hB_nn hE_nn))
        have hsplit : ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * g j =
            2 * ((∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_v j‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_s j‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖eU (j - 2 * N)‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖D (R_u j)‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j *
                (adiMu t β j ^ 3 * ‖D (mixedSecondDiffCLM m₁ m₂ h₁ h₂ (u_h j))‖))) := by
          simp_rw [g, mul_left_comm (P _) 2, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          ring
        have hRv_k := hRv k hk_all; have hRu_k := hRu k hk_all
        change ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * g j ≤ _; rw [hsplit]
        dsimp only [P, t, D] at hsum_Rs hsum_mix hsum_del hRv_k hRu_k ⊢; linarith
      calc 2 * (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn_mem.1, le_rfl⟩⟩
            (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k, l1CompKernelP t β (2 * N) k j * g j)
          ≤ 2 * (2 * (M1 * E_err + M_P * ((min L₁ L₂ / 2) * (stepF^[ℓ] 0 * E_err)))) :=
            by linarith [hsup_le]
        _ = (4 * M1 + (2 * min L₁ L₂ * M_P) * stepF^[ℓ] 0) * E_err := by ring
        _ = stepF^[ℓ + 1] 0 * E_err := by rw [Function.iterate_succ_apply']
  intro n hn; simpa only [symL1ConvConst2D_def, ← hβ] using hblock K le_rfl n hn

end UnconditionalConvergence2D

/-! ### 5. Concrete Non-Degenerate 2D ADI Witness -/

section ConcreteWitness2D

private lemma caputoDeriv_quad_smul_2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (φ : E) :
    caputoDeriv (1 / 4 : ℝ) 0 (fun t : ℝ ↦ ((t - 0) ^ (2 : ℝ)) • φ) x =
      ((2 / Real.Gamma (11 / 4)) * x ^ (7 / 4 : ℝ)) • φ ∧
    caputoDeriv (1 / 4 : ℝ) 0
        (fun t : ℝ ↦ ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) • φ) x =
      ((2 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ)) • φ := by
  let S : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ
  have hS_app : ∀ r : ℝ, S r = r • φ := fun r ↦ by simp [S]
  have hS1 := (clm_caputoDeriv_eq S (β := 1 / 4) (T := 1) (s := x) (by norm_num)
    (u := fun t : ℝ ↦ (t - 0) ^ (2 : ℝ))
    ((Real.contDiff_rpow_const_of_le (p := 2) (n := 1) (by norm_num)).comp
      (contDiff_id.sub contDiff_const)).contDiffOn ⟨hx0.le, hx1⟩).symm
  have hS2 := (clm_caputoDeriv_eq S (β := 1 / 4) (T := 1) (s := x) (by norm_num)
    (u := fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ))
    (contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num))).contDiffOn
    ⟨hx0.le, hx1⟩).symm
  simp only [hS_app] at hS1 hS2
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hc1 : caputoDeriv (1 / 4 : ℝ) 0 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) x =
      (2 / Real.Gamma (11 / 4)) * x ^ (7 / 4 : ℝ) := by
    rw [caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx0, hG3]; norm_num
  have hc2 : caputoDeriv (1 / 4 : ℝ) 0
      (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) x =
      (2 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ) := by
    rw [show (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) =
        ((2 / Real.Gamma (11 / 4)) • fun t : ℝ ↦ (t - 0) ^ (7 / 4 : ℝ)) from by ext t; simp,
      ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
      caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx0]
    have hG : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [sub_zero, smul_eq_mul]; norm_num; field_simp [hG]
  exact ⟨hS1.trans (hc1 ▸ rfl), hS2.trans (hc2 ▸ rfl)⟩

/-- **Concrete 2D ADI inhabitation, mixed-term positivity, and convergence witness**
(`m₁ = m₂ = 1`, `N = 1`, `K = 2`, `h₁ = h₂ = π / 2`, `γ = 2`, `α = 1 / 2`, `β = 1 / 4`,
`τ = 1 / 2`). -/
theorem symL1ADI_2D_concrete_witness :
    let h₁ : ℝ := Real.pi / 2; let h₂ : ℝ := Real.pi / 2
    let hfact : Fact (0 < h₁ * h₂) := ⟨by dsimp [h₁, h₂]; positivity⟩
    let t := symGradedNode (1 / 2) 2 1
    let φ : DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) := ⟨fun _ ↦ 1⟩
    let u : ℝ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) := fun s ↦ ((s - 0) ^ (2 : ℝ)) • φ
    let v : ℝ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) :=
      fun s ↦ ((2 / Real.Gamma (11 / 4)) * s ^ (7 / 4 : ℝ)) • φ
    let f_pde : ℕ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂) :=
      fun n ↦ ((2 / Real.Gamma (5 / 2)) * (t n) ^ (3 / 2 : ℝ)) • φ +
        dirichletLaplacian2DCLM 1 1 h₁ h₂ (u (t n)) + u (t n - 1 / 2)
    0 < ‖v (t 6)‖ ∧ 0 < ‖discreteGrad2DCLM 1 1 h₁ h₂ (u (t 6))‖ ∧
    0 < ⟪discreteGrad2DCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ φ),
        discreteGrad2DCLM 1 1 h₁ h₂ φ⟫ ∧
    ∃ U V : ℕ → DiscreteL2Space (Fin 1 × Fin 1) (h₁ * h₂),
      ∃ C_u C_v C_mix : ℝ, 0 ≤ C_u ∧ 0 ≤ C_v ∧ 0 ≤ C_mix ∧
      IsSymL1ADIScheme2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1 (fun n ↦ u (t n)) f_pde U V ∧
      IsSymL1ErrorSystem2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1
        (fun n ↦ -l1CaputoError (1 / 2) 2 (1 / 4) 1 n v)
        (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n u -
          (adiMu t (1 / 4) n ^ 3) • mixedSecondDiffCLM 1 1 h₁ h₂ (u (t n)))
        (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) ∧
      (∀ n ∈ Finset.Icc 3 6, ‖v (t n) - V n‖ + ‖discreteGrad2DCLM 1 1 h₁ h₂ (u (t n) - U n)‖ ≤
        symL1ConvConst2D (1 / 2) 2 (1 / 2) 2 Real.pi Real.pi C_u C_v 0 C_mix *
          ((1 : ℝ) ^ (-min (2 * (1 / 4 : ℝ)) ((3 / 2 : ℝ) * (1 / 2))) + h₁ ^ 2 + h₂ ^ 2)) := by
  intro h₁ h₂ hfact t φ u v f_pde
  have hh₁ : 0 < h₁ := by dsimp [h₁]; positivity
  have hh₂ : 0 < h₂ := by dsimp [h₂]; positivity
  have ht2 : t 2 = 0 := by
    simpa [t] using symGradedNode_two_mul (1 / 2) (γ := 2) (N := 1) le_rfl (by norm_num)
  have ht6 : t 6 = 1 := by
    have h := symGradedNode_two_mul_mul (1 / 2) (γ := 2) (N := 1) le_rfl (by norm_num) 3
    dsimp [t]; linarith
  have hφ_norm : ‖φ‖ = Real.sqrt (h₁ * h₂) := by
    have hsq : ‖φ‖ ^ 2 = h₁ * h₂ := by rw [DiscreteL2Space.norm_sq_eq_sum]; simp [φ]
    rw [← Real.sqrt_sq (norm_nonneg φ), hsq]
  have hv6_pos : 0 < ‖v (t 6)‖ := by
    rw [ht6]; dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm]
    exact mul_pos (mul_pos (div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num))) (by norm_num))
      (Real.sqrt_pos.mpr Fact.out)
  have hDu6_pos : 0 < ‖discreteGrad2DCLM 1 1 h₁ h₂ (u (t 6))‖ := by
    have hpoinc := norm_le_domain_mul_discreteGrad2DCLM (m₁ := 1) (m₂ := 1) (h₁ := h₁) (h₂ := h₂)
      (L₁ := Real.pi) (L₂ := Real.pi) Real.pi_pos Real.pi_pos hh₁ hh₂
      (by dsimp [h₁]; linarith) (by dsimp [h₂]; linarith) (u (t 6))
    rw [min_self] at hpoinc
    have hu6_pos : 0 < ‖u (t 6)‖ := by
      rw [ht6]; dsimp only [u]; rw [sub_zero, Real.one_rpow, one_smul, hφ_norm]
      exact Real.sqrt_pos.mpr Fact.out
    nlinarith [Real.pi_pos]
  have hmix_pos : 0 < ⟪discreteGrad2DCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ φ),
      discreteGrad2DCLM 1 1 h₁ h₂ φ⟫ := by
    rw [inner_discreteGrad2DCLM_mixedSecondDiffCLM_eq]
    have hval : ⟪negSecondDiffYCLM 1 1 h₁ h₂ (negSecondDiffXCLM 1 1 h₁ h₂ φ),
          negSecondDiffXCLM 1 1 h₁ h₂ φ⟫ +
        ⟪negSecondDiffXCLM 1 1 h₁ h₂ (negSecondDiffYCLM 1 1 h₁ h₂ φ),
          negSecondDiffYCLM 1 1 h₁ h₂ φ⟫ =
        h₁ * h₂ * ((2 / h₁ ^ 2) ^ 2 * (2 / h₂ ^ 2) + (2 / h₂ ^ 2) ^ 2 * (2 / h₁ ^ 2)) := by
      simp only [DiscreteL2Space.inner_eq_dotProduct, negSecondDiffXCLM_apply,
        negSecondDiffYCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
        Matrix.mulVec, negSecondDiffXMatrix_apply, negSecondDiffYMatrix_apply,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, Fin.isValue, Fin.val_zero,
        φ]
      norm_num; ring
    rw [hval]
    exact mul_pos Fact.out (add_pos
      (mul_pos (sq_pos_of_pos (div_pos two_pos (sq_pos_of_pos hh₁)))
        (div_pos two_pos (sq_pos_of_pos hh₂)))
      (mul_pos (sq_pos_of_pos (div_pos two_pos (sq_pos_of_pos hh₂)))
        (div_pos two_pos (sq_pos_of_pos hh₁))))
  obtain ⟨U, V, hsch⟩ := exists_isSymL1ADIScheme2D 1 1 h₁ h₂ 2 (τ := 1 / 2) (γ := 2)
    (β := 1 / 4) (N := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (fun n ↦ u (t n)) f_pde
  have ht_mono : StrictMono t := strictMono_symGradedNode (by norm_num) (by norm_num) le_rfl
  have hv0 : v 0 = 0 := by dsimp [v]; rw [Real.zero_rpow (by norm_num), mul_zero, zero_smul]
  have ht_bds : ∀ n ∈ Finset.Icc 3 6, 0 < t n ∧ t n ≤ 1 := fun n hn ↦
    ⟨by rw [← ht2]; exact ht_mono (by have := (Finset.mem_Icc.mp hn).1; omega),
      by rw [← ht6]; exact ht_mono.monotone (Finset.mem_Icc.mp hn).2⟩
  have herr0 := symL1ADI_2D_error_system_of_scheme (m₁ := 1) (m₂ := 1) (h₁ := h₁) (h₂ := h₂)
    (τ := 1 / 2) (γ := 2) (β := 1 / 4) (K := 2) (N := 1) (R_s := 0) (by norm_num) le_rfl hv0
    (fun _ _ ↦ rfl) (fun n hn ↦ (caputoDeriv_quad_smul_2D (ht_bds n hn).1 (ht_bds n hn).2 φ).1.symm)
    (fun n hn ↦ by
      rw [(caputoDeriv_quad_smul_2D (ht_bds n hn).1 (ht_bds n hn).2 φ).2]
      dsimp only [f_pde]; rw [Pi.zero_apply, add_zero])
    hsch
  let f_u : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 3 k, l1CompKernelP t (1 / 4) 2 k j *
    ‖discreteGrad2DCLM 1 1 h₁ h₂ (l1CaputoError (1 / 2) 2 (1 / 4) 1 j u)‖
  let f_v : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 3 k,
    l1CompKernelP t (1 / 4) 2 k j * ‖l1CaputoError (1 / 2) 2 (1 / 4) 1 j v‖
  let f_mix : ℕ → ℝ := fun j ↦
    ‖discreteGrad2DCLM 1 1 h₁ h₂ (mixedSecondDiffCLM 1 1 h₁ h₂ (u (t j)))‖
  let C_u : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_u
  let C_v : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_v
  let C_mix : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_mix
  have ht_Ici := strictMonoOn_symGradedNode_Ici (τ := 1 / 2) (γ := 2) (N := 1)
    (by norm_num) (by norm_num) le_rfl 2
  have hCu_nn : 0 ≤ C_u := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (l1CompKernelP_nonneg (β := 1 / 4) (by norm_num) (by norm_num) ht_Ici)
    (norm_nonneg _)).trans (Finset.le_sup' f_u (by decide : 3 ∈ Finset.Icc 3 6))
  have hCv_nn : 0 ≤ C_v := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (l1CompKernelP_nonneg (β := 1 / 4) (by norm_num) (by norm_num) ht_Ici)
    (norm_nonneg _)).trans (Finset.le_sup' f_v (by decide : 3 ∈ Finset.Icc 3 6))
  have hCmix_nn : 0 ≤ C_mix :=
    (norm_nonneg _).trans (Finset.le_sup' f_mix (by decide : 3 ∈ Finset.Icc 3 6))
  have hconv := symL1ADI_2D_unconditional_convergence (m₁ := 1) (m₂ := 1) (h₁ := h₁) (h₂ := h₂)
    (L₁ := Real.pi) (L₂ := Real.pi) (τ := 1 / 2) (γ := 2) (α := 1 / 2) (β := 1 / 4)
    (K := 2) (N := 1) (C_u := C_u) (C_v := C_v) (C_s := 0) (C_mix := C_mix) (R_s := 0)
    Real.pi_pos Real.pi_pos hh₁ hh₂ (by dsimp [h₁]; linarith) (by dsimp [h₂]; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl herr0
    (fun k hk ↦ calc
      f_u k ≤ C_u := Finset.le_sup' f_u (hk : k ∈ Finset.Icc 3 6)
      _ = C_u * ((1 : ℕ) : ℝ) ^ (-min (2 * (1 / 2 : ℝ)) (2 - 1 / 4)) := by
        rw [Nat.cast_one, Real.one_rpow, mul_one])
    (fun k hk ↦ calc
      f_v k ≤ C_v := Finset.le_sup' f_v (hk : k ∈ Finset.Icc 3 6)
      _ = C_v * ((1 : ℕ) : ℝ) ^ (-min (2 * (1 / 4 : ℝ)) (2 - 1 / 4)) := by
        rw [Nat.cast_one, Real.one_rpow, mul_one])
    (fun _ _ ↦ by simp) (fun j hj ↦ Finset.le_sup' f_mix (hj : j ∈ Finset.Icc 3 6))
  have herr : IsSymL1ErrorSystem2D 1 1 h₁ h₂ (1 / 2) 2 (1 / 4) 2 1
      (fun n ↦ -l1CaputoError (1 / 2) 2 (1 / 4) 1 n v)
      (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n u -
        (adiMu t (1 / 4) n ^ 3) • mixedSecondDiffCLM 1 1 h₁ h₂ (u (t n)))
      (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) := by
    simpa only [Pi.zero_apply, add_zero] using herr0
  refine ⟨hv6_pos, hDu6_pos, hmix_pos, U, V, C_u, C_v, C_mix, hCu_nn, hCv_nn, hCmix_nn,
    hsch, herr, fun n hn ↦ ?_⟩
  simpa only [Nat.cast_one] using hconv n (hn : n ∈ Finset.Icc (2 * 1 + 1) (2 * (2 + 1) * 1))

end ConcreteWitness2D

end Papers.arxiv_2609_33406
