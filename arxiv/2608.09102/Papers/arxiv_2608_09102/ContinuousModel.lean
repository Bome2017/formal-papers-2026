module

/- Source paper attribution (adapted work):
   Adapted from: Changjian Xie, "Efficient Multigrid Methods for Semi-implicit
   Landau-Lifshitz Schemes in Micromagnetic Simulations", arXiv:2608.09102 (v1),
   https://arxiv.org/abs/2608.09102v1. Copyright (c) 2026 Changjian Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Landau–Lifshitz–Gilbert Governing Equations, Conservation Laws, and Helical Wave

Under standard Lean axioms, this module formalizes Section 2.0 of `arXiv:2608.09102v1`: the
pointwise 3D Landau–Lifshitz precession and Gilbert damping algebra (including its matrix
representation via `TauCeti.crossProductMatrix`), the spatial vector Laplacian and exchange energy
on `EuclideanSpace ℝ (Fin d)`, the undamped, damped, and full micromagnetic LLG PDE predicates,
unit-length conservation, exchange energy conservation and dissipation, an unconditional exact
non-constant 1D helical spin-wave solution (`Papers.arxiv_2608_09102.helicalWave1D`), and the full
LLG
source field, stray field, and Permalloy dimensionless parameters.

## Main declarations

- **Pointwise LL algebra**: `Papers.arxiv_2608_09102.llPrecession`,
  `Papers.arxiv_2608_09102.llDamping`,
  `Papers.arxiv_2608_09102.llRhs`, orthogonality to `m` and `h`, damping energy-dissipation sign,
  `Papers.arxiv_2608_09102.cross_cross_eq`, componentwise formulas `llDamping_apply_zero/one/two`,
  `llPrecession_eq_neg_crossProductMatrix_mulVec`,
  `llDamping_eq_neg_smul_sq_crossProductMatrix_mulVec`, and
  `Papers.arxiv_2608_09102.posSemidef_neg_sq_crossProductMatrix`.
- **Spatial operators & PDEs**: `Papers.arxiv_2608_09102.partialDeriv`,
  `Papers.arxiv_2608_09102.gradSq`,
  `Papers.arxiv_2608_09102.vecLaplacian`, `Papers.arxiv_2608_09102.exchangeEnergy`,
  `Papers.arxiv_2608_09102.IsUndampedLLSolution`, `Papers.arxiv_2608_09102.IsDampedLLSolution`,
  `Papers.arxiv_2608_09102.IsFullLLGSolution`.
- **Conservation & dissipation laws**: `Papers.arxiv_2608_09102.dotProduct_self_const_of_llRhs`,
  `Papers.arxiv_2608_09102.dotProduct_self_const_of_undampedLL`,
  `Papers.arxiv_2608_09102.dotProduct_self_const_of_dampedLL`,
  `Papers.arxiv_2608_09102.dotProduct_self_const_of_fullLLG`,
  `Papers.arxiv_2608_09102.hasDerivAt_exchangeEnergy_undampedLL`,
  `Papers.arxiv_2608_09102.exchangeEnergy_const_of_undampedLL`,
  `Papers.arxiv_2608_09102.deriv_exchangeEnergy_dampedLL`,
  `Papers.arxiv_2608_09102.deriv_exchangeEnergy_dampedLL_nonpos`.
- **Exact 1D helical spin wave**: `Papers.arxiv_2608_09102.helicalWave1D`,
  `Papers.arxiv_2608_09102.dotProduct_self_helicalWave1D`,
  `Papers.arxiv_2608_09102.vecLaplacian_helicalWave1D`,
  `Papers.arxiv_2608_09102.isUndampedLLSolution_helicalWave1D`,
  `Papers.arxiv_2608_09102.gradSq_helicalWave1D`,
  `Papers.arxiv_2608_09102.hasDerivAt_exchangeEnergy_helicalWave1D`,
  `Papers.arxiv_2608_09102.helicalWave1D_nonconstant`.
- **Full LLG source, stray field & Permalloy constants**:
  `Papers.arxiv_2608_09102.anisotropyField`,
  `Papers.arxiv_2608_09102.llgSourceField`, `Papers.arxiv_2608_09102.strayPotential`,
  `Papers.arxiv_2608_09102.strayField`,
  `Papers.arxiv_2608_09102.exchangeParam`, `Papers.arxiv_2608_09102.anisotropyParam`,
  `Papers.arxiv_2608_09102.permalloyCex`, `Papers.arxiv_2608_09102.permalloyKu`,
  `Papers.arxiv_2608_09102.permalloyMs`,
  and positivity lemmas.

## Source correspondence

From `draft1_simulation_v1.tex` (`arXiv:2608.09102v1`):
- Section 2, `\label{eq:LL_undamped}`: `llPrecession`,
  `IsUndampedLLSolution`, `dotProduct_self_const_of_undampedLL`,
  `hasDerivAt_exchangeEnergy_undampedLL`, `exchangeEnergy_const_of_undampedLL`,
  `isUndampedLLSolution_helicalWave1D`.
- Section 2, `\label{eq:LL_damped}`: `llDamping`, `llRhs`, `IsDampedLLSolution`,
  `dotProduct_self_const_of_dampedLL`, `deriv_exchangeEnergy_dampedLL`,
  `deriv_exchangeEnergy_dampedLL_nonpos`.
- Section 2, exchange energy $E(\boldsymbol{m}) = \frac12\int_\Omega |\nabla\boldsymbol{m}|^2\,dx$:
  `partialDeriv`, `gradSq`, `vecLaplacian`, `exchangeEnergy`.
- Section 2, `\label{eq:stray_field}`:
  `IsFullLLGSolution`, `anisotropyField`, `llgSourceField`, `strayPotential`, `strayField`,
  `exchangeParam`, `anisotropyParam`, `permalloyCex`, `permalloyKu`, `permalloyMs`.
- Section 2.1, componentwise semi-implicit BDF1 expansion: `cross_cross_eq`,
  `llDamping_apply_zero`, `llDamping_apply_one`, `llDamping_apply_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09102

open MeasureTheory Matrix
open scoped Matrix

/-! ### Pointwise 3D Landau–Lifshitz precession and Gilbert damping algebra -/

section PointwiseAlgebra

/-- The gyromagnetic precession torque $-\boldsymbol{m} \times \boldsymbol{h}$ in $\mathbb{R}^3$. -/
def llPrecession (m h : Fin 3 → ℝ) : Fin 3 → ℝ := -(m ⨯₃ h)

theorem llPrecession_def (m h : Fin 3 → ℝ) : llPrecession m h = -(m ⨯₃ h) := rfl

@[simp, grind =] theorem llPrecession_apply_zero (m h : Fin 3 → ℝ) :
    llPrecession m h 0 = -(m 1 * h 2 - m 2 * h 1) := rfl

@[simp, grind =] theorem llPrecession_apply_one (m h : Fin 3 → ℝ) :
    llPrecession m h 1 = -(m 2 * h 0 - m 0 * h 2) := rfl

@[simp, grind =] theorem llPrecession_apply_two (m h : Fin 3 → ℝ) :
    llPrecession m h 2 = -(m 0 * h 1 - m 1 * h 0) := rfl

/-- The Gilbert damping torque
$-\alpha\,\boldsymbol{m} \times (\boldsymbol{m} \times \boldsymbol{h})$ in $\mathbb{R}^3$. -/
def llDamping (α : ℝ) (m h : Fin 3 → ℝ) : Fin 3 → ℝ := -α • (m ⨯₃ (m ⨯₃ h))

theorem llDamping_def (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h = -α • (m ⨯₃ (m ⨯₃ h)) := rfl

/-- Full Landau–Lifshitz right-hand side:
$-\boldsymbol{m} \times \boldsymbol{h}
  - \alpha\,\boldsymbol{m} \times (\boldsymbol{m} \times \boldsymbol{h})$. -/
def llRhs (α : ℝ) (m h : Fin 3 → ℝ) : Fin 3 → ℝ := llPrecession m h + llDamping α m h

theorem llRhs_def (α : ℝ) (m h : Fin 3 → ℝ) :
    llRhs α m h = llPrecession m h + llDamping α m h := rfl

@[simp] theorem llDamping_zero_left (m h : Fin 3 → ℝ) : llDamping 0 m h = 0 := by
  simp [llDamping_def]

@[simp] theorem llRhs_zero_left (m h : Fin 3 → ℝ) : llRhs 0 m h = llPrecession m h := by
  simp [llRhs_def]

/-- Vector triple-product identity
$\boldsymbol{m} \times (\boldsymbol{m} \times \boldsymbol{h})
  = (\boldsymbol{m} \cdot \boldsymbol{h})\boldsymbol{m}
  - (\boldsymbol{m} \cdot \boldsymbol{m})\boldsymbol{h}$. -/
theorem cross_cross_eq (m h : Fin 3 → ℝ) :
    m ⨯₃ (m ⨯₃ h) = (dotProduct m h) • m - (dotProduct m m) • h := by
  ext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Component `0` of `m ⨯₃ (m ⨯₃ h)`, matching the componentwise semi-implicit BDF1 expansion. -/
theorem cross_cross_apply_zero (m h : Fin 3 → ℝ) :
    (m ⨯₃ (m ⨯₃ h)) 0 = -(m 1 ^ 2 + m 2 ^ 2) * h 0 + m 0 * m 1 * h 1 + m 0 * m 2 * h 2 := by
  simp [cross_apply]
  ring

/-- Component `1` of `m ⨯₃ (m ⨯₃ h)`, matching the componentwise semi-implicit BDF1 expansion. -/
theorem cross_cross_apply_one (m h : Fin 3 → ℝ) :
    (m ⨯₃ (m ⨯₃ h)) 1 = m 0 * m 1 * h 0 - (m 0 ^ 2 + m 2 ^ 2) * h 1 + m 1 * m 2 * h 2 := by
  simp [cross_apply]
  ring

/-- Component `2` of `m ⨯₃ (m ⨯₃ h)`, matching the componentwise semi-implicit BDF1 expansion. -/
theorem cross_cross_apply_two (m h : Fin 3 → ℝ) :
    (m ⨯₃ (m ⨯₃ h)) 2 = m 0 * m 2 * h 0 + m 1 * m 2 * h 1 - (m 0 ^ 2 + m 1 ^ 2) * h 2 := by
  simp [cross_apply]
  ring

/-- Component `0` of Gilbert damping `llDamping α m h`. -/
theorem llDamping_apply_zero (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h 0 =
      -α * (-(m 1 ^ 2 + m 2 ^ 2) * h 0 + m 0 * m 1 * h 1 + m 0 * m 2 * h 2) := by
  rw [llDamping_def, Pi.smul_apply, smul_eq_mul, cross_cross_apply_zero]

/-- Component `1` of Gilbert damping `llDamping α m h`. -/
theorem llDamping_apply_one (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h 1 =
      -α * (m 0 * m 1 * h 0 - (m 0 ^ 2 + m 2 ^ 2) * h 1 + m 1 * m 2 * h 2) := by
  rw [llDamping_def, Pi.smul_apply, smul_eq_mul, cross_cross_apply_one]

/-- Component `2` of Gilbert damping `llDamping α m h`. -/
theorem llDamping_apply_two (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h 2 =
      -α * (m 0 * m 2 * h 0 + m 1 * m 2 * h 1 - (m 0 ^ 2 + m 1 ^ 2) * h 2) := by
  rw [llDamping_def, Pi.smul_apply, smul_eq_mul, cross_cross_apply_two]

/-- Precession torque is orthogonal to $\boldsymbol{m}$. -/
@[simp] theorem dotProduct_llPrecession_self (m h : Fin 3 → ℝ) :
    dotProduct m (llPrecession m h) = 0 := by
  rw [llPrecession_def, dotProduct_neg, dot_self_cross, neg_zero]

/-- Gilbert damping torque is orthogonal to $\boldsymbol{m}$. -/
@[simp] theorem dotProduct_llDamping_self (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct m (llDamping α m h) = 0 := by
  rw [llDamping_def, dotProduct_smul, dot_self_cross, smul_zero]

/-- The full Landau–Lifshitz torque is orthogonal to $\boldsymbol{m}$. -/
@[simp] theorem dotProduct_llRhs_self (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct m (llRhs α m h) = 0 := by
  rw [llRhs_def, dotProduct_add, dotProduct_llPrecession_self, dotProduct_llDamping_self, add_zero]

/-- Precession torque is orthogonal to the effective field $\boldsymbol{h}$. -/
@[simp] theorem dotProduct_field_llPrecession (m h : Fin 3 → ℝ) :
    dotProduct h (llPrecession m h) = 0 := by
  rw [llPrecession_def, dotProduct_neg, dot_cross_self, neg_zero]

/-- Energy dissipation pairing identity:
$\boldsymbol{h} \cdot \big(-\alpha\,\boldsymbol{m} \times
  (\boldsymbol{m} \times \boldsymbol{h})\big)
  = \alpha\,|\boldsymbol{m} \times \boldsymbol{h}|^2$. -/
theorem dotProduct_field_llDamping (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct h (llDamping α m h) = α * dotProduct (m ⨯₃ h) (m ⨯₃ h) := by
  rw [llDamping_def, dotProduct_smul, smul_eq_mul, dotProduct, Fin.sum_univ_three,
    cross_cross_apply_zero, cross_cross_apply_one, cross_cross_apply_two,
    dotProduct, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- For non-negative damping $\alpha \ge 0$, Gilbert damping has non-negative pairing with
$\boldsymbol{h}$. -/
theorem dotProduct_field_llDamping_nonneg {α : ℝ} (hα : 0 ≤ α) (m h : Fin 3 → ℝ) :
    0 ≤ dotProduct h (llDamping α m h) := by
  rw [dotProduct_field_llDamping]
  rw [dotProduct, Fin.sum_univ_three]
  refine mul_nonneg hα ?_
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Effective-field pairing with the full Landau–Lifshitz torque reduces to the damping term. -/
theorem dotProduct_field_llRhs (α : ℝ) (m h : Fin 3 → ℝ) :
    dotProduct h (llRhs α m h) = α * dotProduct (m ⨯₃ h) (m ⨯₃ h) := by
  rw [llRhs_def, dotProduct_add, dotProduct_field_llPrecession, zero_add,
    dotProduct_field_llDamping]

/-- Matrix representation of precession via the hat matrix `TauCeti.crossProductMatrix ℝ m`. -/
theorem llPrecession_eq_neg_crossProductMatrix_mulVec (m h : Fin 3 → ℝ) :
    llPrecession m h = -(TauCeti.crossProductMatrix ℝ m *ᵥ h) := by
  rw [llPrecession_def, TauCeti.crossProductMatrix_mulVec]

/-- Matrix representation of Gilbert damping via the squared hat matrix
`TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m`. -/
theorem llDamping_eq_neg_smul_sq_crossProductMatrix_mulVec (α : ℝ) (m h : Fin 3 → ℝ) :
    llDamping α m h =
      -α • ((TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m) *ᵥ h) := by
  rw [llDamping_def, ← mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec]

/-- The matrix $-\widehat{\boldsymbol{m}}^2$ is symmetric. -/
theorem isHermitian_neg_sq_crossProductMatrix (m : Fin 3 → ℝ) :
    (-(TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
    Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg]

/-- The matrix $-\widehat{\boldsymbol{m}}^2$ is positive semidefinite over $\mathbb{R}$, with
quadratic form $\boldsymbol{v}^\top (-\widehat{\boldsymbol{m}}^2)\boldsymbol{v}
= |\boldsymbol{m} \times \boldsymbol{v}|^2 \ge 0$. -/
theorem posSemidef_neg_sq_crossProductMatrix (m : Fin 3 → ℝ) :
    (-(TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_neg_sq_crossProductMatrix m, fun v ↦ ?_⟩
  have hq : dotProduct (star v)
      ((-(TauCeti.crossProductMatrix ℝ m * TauCeti.crossProductMatrix ℝ m)) *ᵥ v) =
      dotProduct (m ⨯₃ v) (m ⨯₃ v) := by
    have h1 := dotProduct_field_llDamping 1 m v
    rw [one_mul, llDamping_eq_neg_smul_sq_crossProductMatrix_mulVec] at h1
    simpa only [star_trivial, neg_mulVec, neg_smul, one_smul] using h1
  rw [hq, dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

end PointwiseAlgebra

/-! ### Spatial derivatives, vector Laplacian, exchange energy, and PDE definitions -/

section SpatialOperatorsAndPDE

variable {d : ℕ}

/-- The `k`-th coordinate partial derivative of a scalar field on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialDeriv (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k 1)

theorem partialDeriv_def (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialDeriv k f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

@[simp, grind =] theorem partialDeriv_apply (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k f x = fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

/-- Squared Frobenius norm $|\nabla \boldsymbol{m}(x)|^2 = \sum_{c=0}^2 \sum_{k=0}^{d-1}
(\partial_k m_c(x))^2$ of the spatial gradient of a magnetization field. -/
noncomputable def gradSq (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ c : Fin 3, ∑ k : Fin d, (partialDeriv k (fun y ↦ m y c) x) ^ 2

theorem gradSq_def (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradSq m x = ∑ c : Fin 3, ∑ k : Fin d, (partialDeriv k (fun y ↦ m y c) x) ^ 2 := rfl

/-- Non-negativity of the pointwise gradient energy density $|\nabla \boldsymbol{m}(x)|^2$. -/
theorem gradSq_nonneg (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gradSq m x := by
  rw [gradSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Componentwise spatial Laplacian
$(\Delta \boldsymbol{m})(x)_c = \sum_{k=0}^{d-1} \partial_k^2 m_c(x)$. -/
noncomputable def vecLaplacian (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin 3) : ℝ :=
  ∑ k : Fin d, partialDeriv k (partialDeriv k (fun y ↦ m y c)) x

theorem vecLaplacian_def (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin 3) :
    vecLaplacian m x c = ∑ k : Fin d, partialDeriv k (partialDeriv k (fun y ↦ m y c)) x := rfl

/-- Total micromagnetic exchange energy
$E(\boldsymbol{m}) = \frac{1}{2}\int_\Omega |\nabla \boldsymbol{m}(x)|^2\,dx$. -/
noncomputable def exchangeEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, gradSq m x

theorem exchangeEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    exchangeEnergy Ω m = (1 / 2 : ℝ) * ∫ x in Ω, gradSq m x := rfl

/-- The exchange energy of any magnetization field is non-negative. -/
theorem exchangeEnergy_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : 0 ≤ exchangeEnergy Ω m := by
  rw [exchangeEnergy_def]
  have hint : 0 ≤ ∫ x in Ω, gradSq m x :=
    MeasureTheory.integral_nonneg fun x ↦ gradSq_nonneg m x
  positivity

/-- Solution predicate for the undamped Landau–Lifshitz equation
$\partial_t \boldsymbol{m} = -\boldsymbol{m} \times \Delta \boldsymbol{m}$
on $\Omega \times [0, T]$. -/
def IsUndampedLLSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ m s x) (llPrecession (m t x) (vecLaplacian (m t) x)) t

theorem isUndampedLLSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsUndampedLLSolution Ω T m ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ m s x) (llPrecession (m t x) (vecLaplacian (m t) x)) t := Iff.rfl

/-- Solution predicate for the damped Landau–Lifshitz equation
$\partial_t \boldsymbol{m} = -\boldsymbol{m} \times \Delta \boldsymbol{m}
  - \alpha\,\boldsymbol{m} \times (\boldsymbol{m} \times \Delta \boldsymbol{m})$
on $\Omega \times [0, T]$. -/
def IsDampedLLSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (T α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ m s x) (llRhs α (m t x) (vecLaplacian (m t) x)) t

theorem isDampedLLSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (T α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsDampedLLSolution Ω T α m ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ m s x) (llRhs α (m t x) (vecLaplacian (m t) x)) t := Iff.rfl

/-- Undamped Landau–Lifshitz is the $\alpha = 0$ specialization of the damped equation. -/
theorem isUndampedLLSolution_iff_isDampedLLSolution_zero (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsUndampedLLSolution Ω T m ↔ IsDampedLLSolution Ω T 0 m := by
  simp only [isUndampedLLSolution_iff, isDampedLLSolution_iff, llRhs_zero_left]

/-- Solution predicate for the full nondimensionalized LLG equation
$\boldsymbol{m}_t = -\boldsymbol{m} \times (\epsilon \Delta \boldsymbol{m} + \boldsymbol{f})
  - \alpha\,\boldsymbol{m} \times
    (\boldsymbol{m} \times (\epsilon \Delta \boldsymbol{m} + \boldsymbol{f}))$
on $\Omega \times [0, T]$. -/
def IsFullLLGSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (T ε α : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ m s x)
      (llRhs α (m t x) (ε • vecLaplacian (m t) x + f t x)) t

theorem isFullLLGSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (T ε α : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) :
    IsFullLLGSolution Ω T ε α f m ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ m s x)
          (llRhs α (m t x) (ε • vecLaplacian (m t) x + f t x)) t := Iff.rfl

end SpatialOperatorsAndPDE

/-! ### Unit-length conservation and exchange energy conservation / dissipation -/

section ConservationLaws

private lemma hasDerivAt_dotProduct_self_of_hasDerivAt {m : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hm : HasDerivAt m v t) :
    HasDerivAt (fun s ↦ dotProduct (m s) (m s)) (2 * dotProduct (m t) v) t := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s ↦ m s i) (v i) t :=
    fun i ↦ (hasDerivAt_pi.mp hm) i
  have hsq : ∀ i : Fin 3, HasDerivAt (fun s ↦ m s i * m s i) (2 * (m t i * v i)) t := fun i ↦ by
    have hmul := (hc i).mul (hc i)
    convert hmul using 1
    ring
  have hsum : HasDerivAt (fun s ↦ m s 0 * m s 0 + m s 1 * m s 1 + m s 2 * m s 2)
      (2 * (m t 0 * v 0) + 2 * (m t 1 * v 1) + 2 * (m t 2 * v 2)) t :=
    ((hsq 0).add (hsq 1)).add (hsq 2)
  have hfun : (fun s ↦ dotProduct (m s) (m s)) =
      fun s ↦ m s 0 * m s 0 + m s 1 * m s 1 + m s 2 * m s 2 :=
    funext fun s ↦ by rw [dotProduct, Fin.sum_univ_three]
  rw [hfun]
  convert hsum using 1
  rw [dotProduct, Fin.sum_univ_three]
  ring

private lemma const_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc 0 T, g t = g 0 := by
  have hdiff : DifferentiableOn ℝ g (Set.Icc 0 T) :=
    fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt
  have hf' : ∀ t ∈ Set.Icc 0 T, fderivWithin ℝ g (Set.Icc 0 T) t = 0 := by
    intro t ht
    have hderiv_eq : HasDerivWithinAt g 0 (Set.Icc 0 T) t := (hg t ht).hasDerivWithinAt
    by_cases huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t
    · rw [hderiv_eq.hasFDerivWithinAt.fderivWithin huniq]
      ext
      simp
    · rw [uniqueDiffWithinAt_iff_accPt] at huniq
      exact fderivWithin_zero_of_not_accPt huniq
  intro t ht
  exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hdiff hf' ht ⟨le_rfl, hT⟩

/-- **Pointwise unit-length conservation**: any trajectory `m : ℝ → Fin 3 → ℝ` satisfying
`m'(t) = llRhs α (m t) (h t)` on `[0, T]` (for arbitrary damping `α` and effective field `h`)
conserves `dotProduct (m t) (m t)` identically on `[0, T]`. -/
theorem dotProduct_self_const_of_llRhs {T α : ℝ} (hT : 0 ≤ T)
    {m h : ℝ → Fin 3 → ℝ}
    (hm : ∀ t ∈ Set.Icc 0 T, HasDerivAt m (llRhs α (m t) (h t)) t) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t) (m t) = dotProduct (m 0) (m 0) := by
  refine const_on_Icc_of_hasDerivAt_zero hT fun t ht ↦ ?_
  have h1 := hasDerivAt_dotProduct_self_of_hasDerivAt (hm t ht)
  rwa [dotProduct_llRhs_self, mul_zero] at h1

/-- Every solution of the undamped Landau–Lifshitz equation conserves pointwise length on
`[0, T]`. -/
theorem dotProduct_self_const_of_undampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hT : 0 ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsUndampedLLSolution Ω T m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t x) (m t x) = dotProduct (m 0 x) (m 0 x) := by
  refine dotProduct_self_const_of_llRhs (α := 0) hT (h := fun s ↦ vecLaplacian (m s) x) ?_
  intro t ht
  rw [llRhs_zero_left]
  exact hm x hx t ht

/-- Every solution of the damped Landau–Lifshitz equation conserves pointwise length on `[0, T]`. -/
theorem dotProduct_self_const_of_dampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T α : ℝ}
    (hT : 0 ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsDampedLLSolution Ω T α m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t x) (m t x) = dotProduct (m 0 x) (m 0 x) :=
  dotProduct_self_const_of_llRhs hT (h := fun s ↦ vecLaplacian (m s) x) (hm x hx)

/-- Every solution of the full micromagnetic LLG equation conserves pointwise length on `[0, T]`. -/
theorem dotProduct_self_const_of_fullLLG {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T ε α : ℝ}
    (hT : 0 ≤ T) {f m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsFullLLGSolution Ω T ε α f m) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ t ∈ Set.Icc 0 T, dotProduct (m t x) (m t x) = dotProduct (m 0 x) (m 0 x) :=
  dotProduct_self_const_of_llRhs hT (h := fun s ↦ ε • vecLaplacian (m s) x + f s x) (hm x hx)

/-- **Exchange energy conservation (instantaneous form)**: under Green's first identity for the
exchange energy, every undamped Landau–Lifshitz solution has vanishing energy time derivative
$\frac{d}{dt} E(\boldsymbol{m}(t)) = 0$. -/
theorem hasDerivAt_exchangeEnergy_undampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T t : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsUndampedLLSolution Ω T m) (ht : t ∈ Set.Icc 0 T)
    (hGreen : HasDerivAt (fun s ↦ exchangeEnergy Ω (m s))
      (-∫ x in Ω, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t)) t) :
    HasDerivAt (fun s ↦ exchangeEnergy Ω (m s)) 0 t := by
  have hint : ∫ x in Ω, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [(hm x hx t ht).deriv, dotProduct_field_llPrecession]
  rwa [hint, neg_zero] at hGreen

/-- **Exchange energy conservation on `[0, T]`**: if Green's first identity holds at every
$t \in [0, T]$ along an undamped Landau–Lifshitz solution, then $E(\boldsymbol{m}(t)) =
E(\boldsymbol{m}(0))$ for all $t \in [0, T]$. -/
theorem exchangeEnergy_const_of_undampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hT : 0 ≤ T) {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsUndampedLLSolution Ω T m)
    (hGreen : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ exchangeEnergy Ω (m s))
      (-∫ x in Ω, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t)) t) :
    ∀ t ∈ Set.Icc 0 T, exchangeEnergy Ω (m t) = exchangeEnergy Ω (m 0) :=
  const_on_Icc_of_hasDerivAt_zero hT fun t ht ↦
    hasDerivAt_exchangeEnergy_undampedLL hm ht (hGreen t ht)

/-- **Exchange energy dissipation identity**: under Green's first identity for a damped
Landau–Lifshitz solution on a measurable domain $\Omega$,
$\frac{d}{dt} E(\boldsymbol{m}(t)) = -\alpha \int_\Omega
  |\boldsymbol{m}(t, x) \times \Delta \boldsymbol{m}(t, x)|^2\,dx$. -/
theorem deriv_exchangeEnergy_dampedLL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {T α t : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsDampedLLSolution Ω T α m) (ht : t ∈ Set.Icc 0 T)
    (hGreen : HasDerivAt (fun s ↦ exchangeEnergy Ω (m s))
      (-∫ x in Ω, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t)) t) :
    deriv (fun s ↦ exchangeEnergy Ω (m s)) t =
      -α * ∫ x in Ω,
        dotProduct (m t x ⨯₃ vecLaplacian (m t) x) (m t x ⨯₃ vecLaplacian (m t) x) := by
  have heq : ∫ x in Ω, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t) =
      ∫ x in Ω, α * dotProduct (m t x ⨯₃ vecLaplacian (m t) x)
        (m t x ⨯₃ vecLaplacian (m t) x) := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [(hm x hx t ht).deriv, dotProduct_field_llRhs]
  rw [hGreen.deriv, heq, integral_const_mul, neg_mul]

/-- **Exchange energy monotonicity**: for $\alpha \ge 0$, the damped Landau–Lifshitz equation on a
measurable domain $\Omega$ is energy-dissipative ($\frac{d}{dt} E(\boldsymbol{m}(t)) \le 0$). -/
theorem deriv_exchangeEnergy_dampedLL_nonpos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {T α t : ℝ} (hα : 0 ≤ α)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ}
    (hm : IsDampedLLSolution Ω T α m) (ht : t ∈ Set.Icc 0 T)
    (hGreen : HasDerivAt (fun s ↦ exchangeEnergy Ω (m s))
      (-∫ x in Ω, dotProduct (vecLaplacian (m t) x) (deriv (fun s ↦ m s x) t)) t) :
    deriv (fun s ↦ exchangeEnergy Ω (m s)) t ≤ 0 := by
  rw [deriv_exchangeEnergy_dampedLL hΩ hm ht hGreen]
  have hint : 0 ≤ ∫ x in Ω,
      dotProduct (m t x ⨯₃ vecLaplacian (m t) x) (m t x ⨯₃ vecLaplacian (m t) x) := by
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    rw [dotProduct, Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  nlinarith

end ConservationLaws

/-! ### Unconditional exact 1D helical spin-wave solution -/

section HelicalWave1D

/-- Exact 1D helical spin wave on `EuclideanSpace ℝ (Fin 1)`:
$\boldsymbol{m}(t, x) = (\cos(k x_0 + k^2 \cos\theta \cdot t)\sin\theta,\,
  \sin(k x_0 + k^2 \cos\theta \cdot t)\sin\theta,\, \cos\theta)$. -/
noncomputable def helicalWave1D (k θ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  ![Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
    Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
    Real.cos θ]

theorem helicalWave1D_def (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x =
      ![Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        Real.cos θ] := rfl

@[simp, grind =] theorem helicalWave1D_zero (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x 0 =
      Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := rfl

@[simp, grind =] theorem helicalWave1D_one (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x 1 =
      Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := rfl

@[simp, grind =] theorem helicalWave1D_two (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    helicalWave1D k θ t x 2 = Real.cos θ := rfl

/-- `helicalWave1D` has unit Euclidean length everywhere in space and time. -/
@[simp] theorem dotProduct_self_helicalWave1D (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dotProduct (helicalWave1D k θ t x) (helicalWave1D k θ t x) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, helicalWave1D_zero, helicalWave1D_one,
    helicalWave1D_two]
  have h1 := Real.cos_sq_add_sin_sq (k * x 0 + k ^ 2 * Real.cos θ * t)
  have h2 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma partialDeriv_coord0_linear (k c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ k * y 0 + c)
      (k • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  simpa only [smul_eq_mul] using (hproj.const_mul k).add_const c

private lemma partialDeriv_cos_affine (k c a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (k * y 0 + c) * a) x =
      -(k * Real.sin (k * x 0 + c) * a) := by
  have hlin := partialDeriv_coord0_linear k c x
  have hcos : HasDerivAt Real.cos (-Real.sin (k * x 0 + c)) (k * x 0 + c) :=
    Real.hasDerivAt_cos (k * x 0 + c)
  have hcomp : HasFDerivAt (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ k * y 0 + c)
      ((-Real.sin (k * x 0 + c)) •
        (k • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) x :=
    hcos.comp_hasFDerivAt x hlin
  have hmul := hcomp.mul_const a
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (k * y 0 + c) * a) =
      fun y ↦ (Real.cos ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ k * z 0 + c) y * a := rfl
  rw [hfun, partialDeriv_apply, hmul.fderiv]
  simp only [smul_apply, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul]
  ring

private lemma partialDeriv_sin_affine (k c a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (k * y 0 + c) * a) x =
      k * Real.cos (k * x 0 + c) * a := by
  have hlin := partialDeriv_coord0_linear k c x
  have hsin : HasDerivAt Real.sin (Real.cos (k * x 0 + c)) (k * x 0 + c) :=
    Real.hasDerivAt_sin (k * x 0 + c)
  have hcomp : HasFDerivAt (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ k * y 0 + c)
      ((Real.cos (k * x 0 + c)) •
        (k • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) x :=
    hsin.comp_hasFDerivAt x hlin
  have hmul := hcomp.mul_const a
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (k * y 0 + c) * a) =
      fun y ↦ (Real.sin ∘ fun z : EuclideanSpace ℝ (Fin 1) ↦ k * z 0 + c) y * a := rfl
  rw [hfun, partialDeriv_apply, hmul.fderiv]
  simp only [smul_apply, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul]
  ring

private lemma partialDeriv_helicalWave1D_zero (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 0) x =
      -(k * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ) :=
  partialDeriv_cos_affine k (k ^ 2 * Real.cos θ * t) (Real.sin θ) x

private lemma partialDeriv_helicalWave1D_one (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 1) x =
      k * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ :=
  partialDeriv_sin_affine k (k ^ 2 * Real.cos θ * t) (Real.sin θ) x

private lemma partialDeriv_helicalWave1D_two (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 2) x = 0 := by
  simp only [helicalWave1D_two, partialDeriv_apply, fderiv_const_apply, zero_apply]

/-- Exact spatial vector Laplacian of the 1D helical spin wave `helicalWave1D`. -/
theorem vecLaplacian_helicalWave1D (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    vecLaplacian (helicalWave1D k θ t) x =
      ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
        0] := by
  ext c
  match c with
  | 0 =>
    rw [vecLaplacian_def, Fin.sum_univ_one]
    have hfun : (fun y ↦ partialDeriv 0 (fun z ↦ helicalWave1D k θ t z 0) y) =
        fun y ↦ Real.sin (k * y 0 + k ^ 2 * Real.cos θ * t) * (-(k * Real.sin θ)) :=
      funext fun y ↦ by rw [partialDeriv_helicalWave1D_zero]; ring
    change partialDeriv 0 (partialDeriv 0 fun y ↦ helicalWave1D k θ t y 0) x =
      -k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ
    rw [show partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 0) = _ from hfun,
      partialDeriv_sin_affine]
    ring
  | 1 =>
    rw [vecLaplacian_def, Fin.sum_univ_one]
    have hfun : (fun y ↦ partialDeriv 0 (fun z ↦ helicalWave1D k θ t z 1) y) =
        fun y ↦ Real.cos (k * y 0 + k ^ 2 * Real.cos θ * t) * (k * Real.sin θ) :=
      funext fun y ↦ by rw [partialDeriv_helicalWave1D_one]; ring
    change partialDeriv 0 (partialDeriv 0 fun y ↦ helicalWave1D k θ t y 1) x =
      -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ
    rw [show partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 1) = _ from hfun,
      partialDeriv_cos_affine]
    ring
  | 2 =>
    rw [vecLaplacian_def, Fin.sum_univ_one]
    have hfun : (fun y ↦ partialDeriv 0 (fun z ↦ helicalWave1D k θ t z 2) y) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ partialDeriv_helicalWave1D_two k θ t y
    change partialDeriv 0 (partialDeriv 0 fun y ↦ helicalWave1D k θ t y 2) x = 0
    rw [show partialDeriv 0 (fun y ↦ helicalWave1D k θ t y 2) = _ from hfun,
      partialDeriv_apply, fderiv_const_apply, zero_apply]

/-- Unconditional verification that `helicalWave1D k θ` is an exact smooth solution of the
undamped Landau–Lifshitz equation $\partial_t \boldsymbol{m} = -\boldsymbol{m} \times \Delta
\boldsymbol{m}$ on every domain $\Omega \subset \mathbb{R}^1$ and every time horizon $T$. -/
theorem isUndampedLLSolution_helicalWave1D (k θ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) (T : ℝ) :
    IsUndampedLLSolution Ω T (helicalWave1D k θ) := by
  intro x _ t _
  have hphase : HasDerivAt (fun s ↦ k * x 0 + k ^ 2 * Real.cos θ * s)
      (k ^ 2 * Real.cos θ) t := by
    simpa using ((hasDerivAt_id t).const_mul (k ^ 2 * Real.cos θ)).const_add (k * x 0)
  have h0 : HasDerivAt (fun s ↦ helicalWave1D k θ s x 0)
      (-(k ^ 2 * Real.cos θ) * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ) t := by
    have hc := (Real.hasDerivAt_cos (k * x 0 + k ^ 2 * Real.cos θ * t)).comp t hphase
    have hc' := hc.mul_const (Real.sin θ)
    have heq : (fun s ↦ helicalWave1D k θ s x 0) =
        fun s ↦ (Real.cos ∘ fun u ↦ k * x 0 + k ^ 2 * Real.cos θ * u) s * Real.sin θ := rfl
    rw [heq]
    convert hc' using 1
    ring
  have h1 : HasDerivAt (fun s ↦ helicalWave1D k θ s x 1)
      (k ^ 2 * Real.cos θ * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ) t := by
    have hs := (Real.hasDerivAt_sin (k * x 0 + k ^ 2 * Real.cos θ * t)).comp t hphase
    have hs' := hs.mul_const (Real.sin θ)
    have heq : (fun s ↦ helicalWave1D k θ s x 1) =
        fun s ↦ (Real.sin ∘ fun u ↦ k * x 0 + k ^ 2 * Real.cos θ * u) s * Real.sin θ := rfl
    rw [heq]
    convert hs' using 1
    ring
  have h2 : HasDerivAt (fun s ↦ helicalWave1D k θ s x 2) 0 t :=
    hasDerivAt_const t (Real.cos θ)
  refine hasDerivAt_pi.mpr fun c ↦ ?_
  rw [vecLaplacian_helicalWave1D]
  match c with
  | 0 =>
    have hv0 : llPrecession (helicalWave1D k θ t x)
        ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
          -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ, 0] 0 =
        -(k ^ 2 * Real.cos θ) * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := by
      simp only [llPrecession_apply_zero, helicalWave1D_one, helicalWave1D_two,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      ring
    rw [hv0]
    exact h0
  | 1 =>
    have hv1 : llPrecession (helicalWave1D k θ t x)
        ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
          -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ, 0] 1 =
        k ^ 2 * Real.cos θ * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ := by
      simp only [llPrecession_apply_one, helicalWave1D_zero, helicalWave1D_two,
        Matrix.cons_val_zero, Matrix.cons_val]
      ring
    rw [hv1]
    exact h1
  | 2 =>
    have hv2 : llPrecession (helicalWave1D k θ t x)
        ![-k ^ 2 * Real.cos (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ,
          -k ^ 2 * Real.sin (k * x 0 + k ^ 2 * Real.cos θ * t) * Real.sin θ, 0] 2 = 0 := by
      simp only [llPrecession_apply_two, helicalWave1D_zero, helicalWave1D_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hv2]
    exact h2

/-- Pointwise gradient energy density of `helicalWave1D k θ`: constant in both space and time,
equal to $k^2 \sin^2 \theta$. -/
theorem gradSq_helicalWave1D (k θ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradSq (helicalWave1D k θ t) x = k ^ 2 * Real.sin θ ^ 2 := by
  rw [gradSq_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_one, partialDeriv_helicalWave1D_zero, partialDeriv_helicalWave1D_one,
    partialDeriv_helicalWave1D_two]
  have htrig := Real.cos_sq_add_sin_sq (k * x 0 + k ^ 2 * Real.cos θ * t)
  nlinarith

/-- Unconditional exchange energy conservation for `helicalWave1D k θ` on any domain $\Omega$:
$E(\boldsymbol{m}(t))$ is independent of $t$ and has zero time derivative everywhere. -/
theorem exchangeEnergy_helicalWave1D_eq (k θ t s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    exchangeEnergy Ω (helicalWave1D k θ t) = exchangeEnergy Ω (helicalWave1D k θ s) := by
  simp only [exchangeEnergy_def, gradSq_helicalWave1D]

theorem hasDerivAt_exchangeEnergy_helicalWave1D (k θ t : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    HasDerivAt (fun s ↦ exchangeEnergy Ω (helicalWave1D k θ s)) 0 t := by
  have hconst : (fun s ↦ exchangeEnergy Ω (helicalWave1D k θ s)) =
      fun _ ↦ exchangeEnergy Ω (helicalWave1D k θ 0) :=
    funext fun s ↦ exchangeEnergy_helicalWave1D_eq k θ s 0 Ω
  rw [hconst]
  exact hasDerivAt_const t _

/-- Non-constancy witness for `helicalWave1D`: at $k = \pi$, $\theta = \pi / 2$, $t = 0$, the
helical wave takes opposite values at $x = 0$ and $x = e_0$, showing `IsUndampedLLSolution` is
inhabited by a genuinely non-constant smooth unit-length solution. -/
theorem helicalWave1D_nonconstant :
    helicalWave1D Real.pi (Real.pi / 2) 0 0 ≠
      helicalWave1D Real.pi (Real.pi / 2) 0 (EuclideanSpace.single 0 1) := by
  intro h
  have h0 := congrFun h 0
  simp only [helicalWave1D_zero, PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_true, mul_zero, mul_one, add_zero, Real.cos_zero, Real.cos_pi, Real.sin_pi_div_two] at h0
  linarith

end HelicalWave1D

/-! ### Full LLG source term, stray field, and Permalloy dimensionless parameters -/

section FullLLGAndParameters

/-- Uniaxial anisotropy field $-q(m_2 \boldsymbol{e}_2 + m_3 \boldsymbol{e}_3)$ (1-indexed
components $m_2, m_3$, i.e. 0-indexed `m 1, m 2`), matching `\label{eq:source_f}`. -/
def anisotropyField (q : ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, -(q * m 1), -(q * m 2)]

theorem anisotropyField_def (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m = ![0, -(q * m 1), -(q * m 2)] := rfl

@[simp, grind =] theorem anisotropyField_zero (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m 0 = 0 := rfl

@[simp, grind =] theorem anisotropyField_one (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m 1 = -(q * m 1) := rfl

@[simp, grind =] theorem anisotropyField_two (q : ℝ) (m : Fin 3 → ℝ) :
    anisotropyField q m 2 = -(q * m 2) := rfl

/-- Full LLG source term $\boldsymbol{f} = -q(m_2\boldsymbol{e}_2 + m_3\boldsymbol{e}_3) +
\boldsymbol{h}_s + \boldsymbol{h}_e$. -/
def llgSourceField (q : ℝ) (m hs he : Fin 3 → ℝ) : Fin 3 → ℝ :=
  anisotropyField q m + hs + he

theorem llgSourceField_def (q : ℝ) (m hs he : Fin 3 → ℝ) :
    llgSourceField q m hs he = anisotropyField q m + hs + he := rfl

/-- Scalar magnetostatic potential
$u_s(x) = \frac{1}{4\pi} \int_\Omega \nabla_y \!\left(\frac{1}{|x - y|}\right) \cdot
\boldsymbol{m}(y)\,dy$, whose gradient is the stray field `\label{eq:stray_field}`. -/
noncomputable def strayPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖x - z‖)⁻¹) y) (m y)

theorem strayPotential_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayPotential Ω m x =
      (4 * Real.pi)⁻¹ *
        ∫ y in Ω, dotProduct (fun k : Fin 3 ↦ partialDeriv k (fun z ↦ (‖x - z‖)⁻¹) y) (m y) :=
  rfl

/-- Magnetostatic stray (demagnetizing) field
$\boldsymbol{h}_s(x) = \frac{1}{4\pi}\nabla_x \int_\Omega
  \nabla_y \!\left(\frac{1}{|x - y|}\right) \cdot \boldsymbol{m}(y)\,dy$. -/
noncomputable def strayField (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun k ↦ partialDeriv k (strayPotential Ω m) x

theorem strayField_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strayField Ω m x = fun k ↦ partialDeriv k (strayPotential Ω m) x := rfl

@[simp, grind =] theorem strayField_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    strayField Ω m x k = partialDeriv k (strayPotential Ω m) x := rfl

/-- Dimensionless exchange parameter $\epsilon = C_{\mathrm{ex}} / (\mu_0 M_s^2 L^2)$. -/
noncomputable def exchangeParam (Cex μ0 Ms L : ℝ) : ℝ := Cex / (μ0 * Ms ^ 2 * L ^ 2)

theorem exchangeParam_def (Cex μ0 Ms L : ℝ) :
    exchangeParam Cex μ0 Ms L = Cex / (μ0 * Ms ^ 2 * L ^ 2) := rfl

/-- Dimensionless anisotropy parameter $q = K_u / (\mu_0 M_s^2)$. -/
noncomputable def anisotropyParam (Ku μ0 Ms : ℝ) : ℝ := Ku / (μ0 * Ms ^ 2)

theorem anisotropyParam_def (Ku μ0 Ms : ℝ) :
    anisotropyParam Ku μ0 Ms = Ku / (μ0 * Ms ^ 2) := rfl

/-- Positivity of `exchangeParam` for positive physical parameters. -/
theorem exchangeParam_pos {Cex μ0 Ms L : ℝ} (hC : 0 < Cex) (hμ : 0 < μ0)
    (hM : 0 < Ms) (hL : 0 < L) : 0 < exchangeParam Cex μ0 Ms L := by
  rw [exchangeParam_def]
  positivity

/-- Positivity of `anisotropyParam` for positive physical parameters. -/
theorem anisotropyParam_pos {Ku μ0 Ms : ℝ} (hK : 0 < Ku) (hμ : 0 < μ0) (hM : 0 < Ms) :
    0 < anisotropyParam Ku μ0 Ms := by
  rw [anisotropyParam_def]
  positivity

/-- Typical Permalloy exchange constant $C_{\mathrm{ex}} = 1.3 \times 10^{-11}\,\mathrm{J/m}$. -/
noncomputable def permalloyCex : ℝ := (13 / 10 : ℝ) * (10 : ℝ) ^ (-11 : ℤ)

/-- Typical Permalloy uniaxial anisotropy constant $K_u = 100\,\mathrm{J/m^3}$. -/
def permalloyKu : ℝ := 100

/-- Typical Permalloy saturation magnetization $M_s = 8.0 \times 10^5\,\mathrm{A/m}$. -/
def permalloyMs : ℝ := 8 * 10 ^ 5

/-- Positivity of `permalloyCex`. -/
theorem permalloyCex_pos : 0 < permalloyCex := by
  rw [permalloyCex]
  positivity

/-- Positivity of `permalloyKu`. -/
theorem permalloyKu_pos : 0 < permalloyKu := by
  rw [permalloyKu]
  norm_num

/-- Positivity of `permalloyMs`. -/
theorem permalloyMs_pos : 0 < permalloyMs := by
  rw [permalloyMs]
  norm_num

end FullLLGAndParameters

end Papers.arxiv_2608_09102
