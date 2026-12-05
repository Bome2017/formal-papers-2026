module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.SPADMMMatrix

/-!
# Reduced Box-Constrained Objective and Gradient for SP-ADMM

Formalization of the reduced box set `spBoxSet`, reduced design matrix `spDesignMatrix = A * S`,
reduced objective `spObj`, gradient `spGrad`, and quadratic expansion (`\eqref{eq:sp-problem}`) in
Section 3.3 of Victory C. Obieke and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning
Derivative Operators from Noisy Data for Maxwell's Equations* (`arXiv:2601.01902v7`), under
standard Lean axioms. Over-relaxed SP-ADMM updates (`SPADMMUpdate`) and the equivalence/uniqueness
bridge to `\eqref{eq:full-qP}` (`SPADMM`) build directly on these definitions.

## Main definitions

* `spBoxSet`: reduced box set $[-M, M]^R$ (`\eqref{eq:sp-problem}`).
* `spDesignMatrix`, `spObj`, `spGrad`: reduced design matrix $A_S = A S$, reduced objective, and
  gradient (`\eqref{eq:sp-problem}`).

## Main results

* `mem_spBoxSet`, `spDesignMatrix_mulVec`, and `spObj_add_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_add_self_expand {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PrivateHelpers

/-! ### Reduced Box Set and Quadratic Objective (`\eqref{eq:sp-problem}`) -/

section ReducedQP

/-- Reduced box-constraint set `[-M, M]^R` for positive-side coefficients
(`\eqref{eq:sp-problem}`). -/
def spBoxSet (R : ℕ) (M : ℝ) : Set (Fin R → ℝ) := {a | ∀ j : Fin R, -M ≤ a j ∧ a j ≤ M}

/-- Membership characterization for `spBoxSet`. -/
@[grind =] theorem mem_spBoxSet {R : ℕ} {M : ℝ} {a : Fin R → ℝ} :
    a ∈ spBoxSet R M ↔ ∀ j : Fin R, -M ≤ a j ∧ a j ≤ M := by rfl

variable {m : Type*} {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)

/-- Reduced design matrix `A_S = A * S` (`\eqref{eq:sp-problem}`, Algorithm 1). -/
def spDesignMatrix : Matrix m (Fin R) ℝ := A * skewParamMat R

/-- Definitional formula for `spDesignMatrix`. -/
theorem spDesignMatrix_def : spDesignMatrix A = A * skewParamMat R := by rfl

/-- Action of `spDesignMatrix A` on `a : Fin R → ℝ`. -/
@[simp, grind =] theorem spDesignMatrix_mulVec (a : Fin R → ℝ) :
    spDesignMatrix A *ᵥ a = A *ᵥ (skewParamMat R *ᵥ a) := by
  rw [spDesignMatrix_def, Matrix.mulVec_mulVec]

variable [Fintype m] (b : m → ℝ)

/-- Reduced least-squares objective `\frac{1}{2} ‖A_S a - b‖_2^2 + \frac{\lambda}{2} ‖a‖_2^2`
(`\eqref{eq:sp-problem}`). -/
noncomputable def spObj (lam : ℝ) (a : Fin R → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((spDesignMatrix A *ᵥ a - b) ⬝ᵥ (spDesignMatrix A *ᵥ a - b)) +
    (lam / 2 : ℝ) * (a ⬝ᵥ a)

/-- Pointwise evaluation of `spObj`. -/
@[simp, grind =] theorem spObj_apply (lam : ℝ) (a : Fin R → ℝ) :
    spObj A b lam a =
      (1 / 2 : ℝ) * ((spDesignMatrix A *ᵥ a - b) ⬝ᵥ (spDesignMatrix A *ᵥ a - b)) +
        (lam / 2 : ℝ) * (a ⬝ᵥ a) := by rfl

/-- Gradient of `spObj A b lam`: `∇ f_S(a) = A_Sᵀ (A_S a - b) + λ a`. -/
noncomputable def spGrad (lam : ℝ) (a : Fin R → ℝ) : Fin R → ℝ :=
  (spDesignMatrix A)ᵀ *ᵥ (spDesignMatrix A *ᵥ a - b) + lam • a

/-- Definitional formula for `spGrad`. -/
theorem spGrad_def (lam : ℝ) (a : Fin R → ℝ) :
    spGrad A b lam a = (spDesignMatrix A)ᵀ *ᵥ (spDesignMatrix A *ᵥ a - b) + lam • a := by rfl

/-- Pointwise evaluation of `spGrad`. -/
@[simp, grind =] theorem spGrad_apply (lam : ℝ) (a : Fin R → ℝ) (j : Fin R) :
    spGrad A b lam a j =
      ((spDesignMatrix A)ᵀ *ᵥ (spDesignMatrix A *ᵥ a - b)) j + lam * a j := by rfl

/-- Exact second-order quadratic expansion of `spObj A b lam` around `a`. -/
theorem spObj_add_eq (lam : ℝ) (a v : Fin R → ℝ) :
    spObj A b lam (a + v) = spObj A b lam a + spGrad A b lam a ⬝ᵥ v +
      (1 / 2 : ℝ) * ((spDesignMatrix A *ᵥ v) ⬝ᵥ (spDesignMatrix A *ᵥ v)) +
      (lam / 2 : ℝ) * (v ⬝ᵥ v) := by
  have hres : spDesignMatrix A *ᵥ (a + v) - b =
      (spDesignMatrix A *ᵥ a - b) + spDesignMatrix A *ᵥ v := by
    rw [Matrix.mulVec_add]; ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hdot : (spDesignMatrix A *ᵥ a - b) ⬝ᵥ (spDesignMatrix A *ᵥ v) =
      ((spDesignMatrix A)ᵀ *ᵥ (spDesignMatrix A *ᵥ a - b)) ⬝ᵥ v :=
    (dotProduct_transpose_mulVec (spDesignMatrix A) (spDesignMatrix A *ᵥ a - b) v).symm
  rw [spObj_apply, spObj_apply, hres, dotProduct_add_self_expand, dotProduct_add_self_expand,
    hdot, spGrad_def, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

end ReducedQP

end Papers.arxiv_2601_01902
