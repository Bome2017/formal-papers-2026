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

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Papers.arxiv_2609_33406.SFOR

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 1D and 2D Discrete Finite-Difference Operators and SFOR Stability Specializations

Constructs the 1D and 2D discrete gradient and Dirichlet Laplacian operators on
`NumericalAnalysis.DiscreteL2Space` from Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang,
*Some new numerical schemes for delay sub-diffusion equations via the idea of symmetry*,
`arXiv:2609.33406`, proves their discrete Green's identities (summation by parts), specializes the
continuous-in-time SFOR coupled-system energy stability estimates to 1D and 2D spatial grids, and
verifies a concrete non-degenerate 1D coupled-PDE witness.

## Main declarations

- `Papers.«arxiv-2609.33406».discreteGrad1DCLM`,
  `Papers.«arxiv-2609.33406».dirichletLaplacian1DCLM`,
  `Papers.«arxiv-2609.33406».inner_dirichletLaplacian1DCLM_eq_inner_grad`: 1D discrete gradient
  and Dirichlet Laplacian operators on `NumericalAnalysis.DiscreteL2Space` with Green's identity.
- `Papers.«arxiv-2609.33406».discreteGrad2DCLM`,
  `Papers.«arxiv-2609.33406».inner_dirichletLaplacian2DCLM_eq_inner_grad`: 2D discrete gradient
  operator and Green's identity with `NumericalAnalysis.dirichletLaplacian2DCLM`.
- `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_1D`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_1D_sup`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_2D`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_2D_sup`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_1D_witness`: 1D/2D coupled-system stability
  specializations and non-degenerate 1D coupled-PDE inhabitation witness.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 2.2 stability and Section 3.1
  1D/2D spatial finite-difference inner products, gradients, and Laplacians).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

section DiscreteOperators

/-- First-order 1D finite-difference discrete gradient operator
`DiscreteL2Space (Fin m) h →L[ℝ] DiscreteL2Space (Fin (m + 1)) h`, mapping `u` to
`h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u)`. -/
noncomputable def discreteGrad1DCLM (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    NumericalAnalysis.DiscreteL2Space (Fin m) h →L[ℝ]
      NumericalAnalysis.DiscreteL2Space (Fin (m + 1)) h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u)⟩
      map_add' := fun u v ↦ by
        ext j
        change h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (⇑u + ⇑v)) j =
          h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j +
            h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ v) j
        rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        ext j
        change h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (r • ⇑u)) j =
          r * (h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j)
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring }

/-- Definitional unfolding of `discreteGrad1DCLM`. -/
theorem discreteGrad1DCLM_def (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    discreteGrad1DCLM m h =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ ⟨h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u)⟩
          map_add' := fun u v ↦ by
            ext j
            change h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (⇑u + ⇑v)) j =
              h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j +
                h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ v) j
            rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
          map_smul' := fun r u ↦ by
            ext j
            change h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ (r • ⇑u)) j =
              r * (h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j)
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            ring } :=
  rfl

/-- Component formula for `discreteGrad1DCLM`. -/
@[simp, grind =]
theorem discreteGrad1DCLM_apply (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) (j : Fin (m + 1)) :
    discreteGrad1DCLM m h u j = h⁻¹ * ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) j :=
  rfl

/-- 1D finite-difference Dirichlet Laplacian operator on `DiscreteL2Space (Fin m) h`,
defined by `u ↦ Matrix.dirichletLaplacian1D m h *ᵥ u`. -/
noncomputable def dirichletLaplacian1DCLM (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    NumericalAnalysis.DiscreteL2Space (Fin m) h →L[ℝ]
      NumericalAnalysis.DiscreteL2Space (Fin m) h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨Matrix.dirichletLaplacian1D m h *ᵥ u⟩
      map_add' := fun u v ↦ by
        ext i
        change (Matrix.dirichletLaplacian1D m h *ᵥ (⇑u + ⇑v)) i =
          (Matrix.dirichletLaplacian1D m h *ᵥ u) i +
            (Matrix.dirichletLaplacian1D m h *ᵥ v) i
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r u ↦ by
        ext i
        change (Matrix.dirichletLaplacian1D m h *ᵥ (r • ⇑u)) i =
          r * (Matrix.dirichletLaplacian1D m h *ᵥ u) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

/-- Definitional unfolding of `dirichletLaplacian1DCLM`. -/
theorem dirichletLaplacian1DCLM_def (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    dirichletLaplacian1DCLM m h =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ ⟨Matrix.dirichletLaplacian1D m h *ᵥ u⟩
          map_add' := fun u v ↦ by
            ext i
            change (Matrix.dirichletLaplacian1D m h *ᵥ (⇑u + ⇑v)) i =
              (Matrix.dirichletLaplacian1D m h *ᵥ u) i +
                (Matrix.dirichletLaplacian1D m h *ᵥ v) i
            rw [Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun r u ↦ by
            ext i
            change (Matrix.dirichletLaplacian1D m h *ᵥ (r • ⇑u)) i =
              r * (Matrix.dirichletLaplacian1D m h *ᵥ u) i
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] } :=
  rfl

/-- Component formula for `dirichletLaplacian1DCLM`. -/
@[simp, grind =]
theorem dirichletLaplacian1DCLM_apply (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) (i : Fin m) :
    dirichletLaplacian1DCLM m h u i = (Matrix.dirichletLaplacian1D m h *ᵥ u) i :=
  rfl

private lemma dotProduct_dirichletLaplacian1D_mulVec (m : ℕ) (h : ℝ) (x y : Fin m → ℝ) :
    dotProduct (Matrix.dirichletLaplacian1D m h *ᵥ x) y =
      dotProduct (h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ x))
        (h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ y)) := by
  let R := Matrix.diffBidiagMatrix m
  calc dotProduct (Matrix.dirichletLaplacian1D m h *ᵥ x) y
      = (1 / h ^ 2) * dotProduct (Matrix.poissonTridiag m *ᵥ x) y := by
        rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    _ = (1 / h ^ 2) * dotProduct (R *ᵥ (Rᵀ *ᵥ x)) y := by
        rw [← Matrix.diffBidiagMatrix_mul_transpose m, ← Matrix.mulVec_mulVec]
    _ = (1 / h ^ 2) * dotProduct (Rᵀ *ᵥ x) (Rᵀ *ᵥ y) := by
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec R (Rᵀ *ᵥ x) y]
    _ = dotProduct (h⁻¹ • (Rᵀ *ᵥ x)) (h⁻¹ • (Rᵀ *ᵥ y)) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, one_div, sq, mul_inv]
        ring

/-- **1D discrete Green's identity** (summation by parts):
`⟪dirichletLaplacian1DCLM m h u, v⟫ = ⟪discreteGrad1DCLM m h u, discreteGrad1DCLM m h v⟫`. -/
theorem inner_dirichletLaplacian1DCLM_eq_inner_grad (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u v : NumericalAnalysis.DiscreteL2Space (Fin m) h) :
    ⟪dirichletLaplacian1DCLM m h u, v⟫ =
      ⟪discreteGrad1DCLM m h u, discreteGrad1DCLM m h v⟫ := by
  rw [NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct,
    NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct]
  congr 1
  have hL : (⇑(dirichletLaplacian1DCLM m h u) : Fin m → ℝ) =
      Matrix.dirichletLaplacian1D m h *ᵥ u := funext fun i ↦ dirichletLaplacian1DCLM_apply m h u i
  have hDu : (⇑(discreteGrad1DCLM m h u) : Fin (m + 1) → ℝ) =
      h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ u) := funext fun j ↦ discreteGrad1DCLM_apply m h u j
  have hDv : (⇑(discreteGrad1DCLM m h v) : Fin (m + 1) → ℝ) =
      h⁻¹ • ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ v) := funext fun j ↦ discreteGrad1DCLM_apply m h v j
  rw [hL, hDu, hDv]
  exact dotProduct_dirichletLaplacian1D_mulVec m h u v

/-- First-order 2D finite-difference discrete gradient operator
`DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
DiscreteL2Space ((Fin (m₁ + 1) × Fin m₂) ⊕ (Fin m₁ × Fin (m₂ + 1))) (h₁ * h₂)`,
splitting into x-differences on `Sum.inl` and y-differences on `Sum.inr`. -/
noncomputable def discreteGrad2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      NumericalAnalysis.DiscreteL2Space
        ((Fin (m₁ + 1) × Fin m₂) ⊕ (Fin m₁ × Fin (m₂ + 1))) (h₁ * h₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ⟨Sum.elim
          (fun q : Fin (m₁ + 1) × Fin m₂ ↦
            h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1)
          (fun q : Fin m₁ × Fin (m₂ + 1) ↦
            h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2)⟩
      map_add' := fun u v ↦ by
        ext p
        cases p with
        | inl q =>
          change h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ
              ((fun i₁ ↦ u (i₁, q.2)) + (fun i₁ ↦ v (i₁, q.2)))) q.1 =
            h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1 +
              h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ v (i₁, q.2))) q.1
          rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
        | inr q =>
          change h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ
              ((fun i₂ ↦ u (q.1, i₂)) + (fun i₂ ↦ v (q.1, i₂)))) q.2 =
            h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2 +
              h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ v (q.1, i₂))) q.2
          rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        ext p
        cases p with
        | inl q =>
          change h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ
              (r • (fun i₁ ↦ u (i₁, q.2)))) q.1 =
            r * (h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1)
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          ring
        | inr q =>
          change h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ
              (r • (fun i₂ ↦ u (q.1, i₂)))) q.2 =
            r * (h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2)
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          ring }

/-- Definitional unfolding of `discreteGrad2DCLM`. -/
theorem discreteGrad2DCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    discreteGrad2DCLM m₁ m₂ h₁ h₂ =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦
            ⟨Sum.elim
              (fun q : Fin (m₁ + 1) × Fin m₂ ↦
                h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1)
              (fun q : Fin m₁ × Fin (m₂ + 1) ↦
                h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2)⟩
          map_add' := fun u v ↦ by
            ext p
            cases p with
            | inl q =>
              change h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ
                  ((fun i₁ ↦ u (i₁, q.2)) + (fun i₁ ↦ v (i₁, q.2)))) q.1 =
                h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1 +
                  h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ v (i₁, q.2))) q.1
              rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
            | inr q =>
              change h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ
                  ((fun i₂ ↦ u (q.1, i₂)) + (fun i₂ ↦ v (q.1, i₂)))) q.2 =
                h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2 +
                  h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ v (q.1, i₂))) q.2
              rw [Matrix.mulVec_add, Pi.add_apply, mul_add]
          map_smul' := fun r u ↦ by
            ext p
            cases p with
            | inl q =>
              change h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ
                  (r • (fun i₁ ↦ u (i₁, q.2)))) q.1 =
                r * (h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1)
              rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              ring
            | inr q =>
              change h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ
                  (r • (fun i₂ ↦ u (q.1, i₂)))) q.2 =
                r * (h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2)
              rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              ring } :=
  rfl

/-- Component formula for `discreteGrad2DCLM`. -/
@[simp, grind =]
theorem discreteGrad2DCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
    (p : (Fin (m₁ + 1) × Fin m₂) ⊕ (Fin m₁ × Fin (m₂ + 1))) :
    discreteGrad2DCLM m₁ m₂ h₁ h₂ u p =
      Sum.elim
        (fun q : Fin (m₁ + 1) × Fin m₂ ↦
          h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, q.2))) q.1)
        (fun q : Fin m₁ × Fin (m₂ + 1) ↦
          h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (q.1, i₂))) q.2) p :=
  rfl

/-- X-difference component of `discreteGrad2DCLM`. -/
theorem discreteGrad2DCLM_apply_inl (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
    (j₁ : Fin (m₁ + 1)) (i₂ : Fin m₂) :
    discreteGrad2DCLM m₁ m₂ h₁ h₂ u (Sum.inl (j₁, i₂)) =
      h₁⁻¹ * ((Matrix.diffBidiagMatrix m₁)ᵀ *ᵥ (fun i₁ ↦ u (i₁, i₂))) j₁ :=
  rfl

/-- Y-difference component of `discreteGrad2DCLM`. -/
theorem discreteGrad2DCLM_apply_inr (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
    (i₁ : Fin m₁) (j₂ : Fin (m₂ + 1)) :
    discreteGrad2DCLM m₁ m₂ h₁ h₂ u (Sum.inr (i₁, j₂)) =
      h₂⁻¹ * ((Matrix.diffBidiagMatrix m₂)ᵀ *ᵥ (fun i₂ ↦ u (i₁, i₂))) j₂ :=
  rfl

private lemma dotProduct_kroneckerSum_mulVec_left {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (u v : m × n → R) :
    dotProduct (Matrix.kroneckerSum A B *ᵥ u) v =
      (∑ i₂ : n, dotProduct (A *ᵥ fun i₁ ↦ u (i₁, i₂)) (fun i₁ ↦ v (i₁, i₂))) +
        (∑ i₁ : m, dotProduct (B *ᵥ fun i₂ ↦ u (i₁, i₂)) (fun i₂ ↦ v (i₁, i₂))) := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.kroneckerSum_mulVec_apply, add_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- **2D discrete Green's identity** (summation by parts):
`⟪NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u, v⟫ =
⟪discreteGrad2DCLM m₁ m₂ h₁ h₂ u, discreteGrad2DCLM m₁ m₂ h₁ h₂ v⟫`. -/
theorem inner_dirichletLaplacian2DCLM_eq_inner_grad (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u v : NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ⟪NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u, v⟫ =
      ⟪discreteGrad2DCLM m₁ m₂ h₁ h₂ u, discreteGrad2DCLM m₁ m₂ h₁ h₂ v⟫ := by
  rw [NumericalAnalysis.DiscreteL2Space.inner_eq_sum,
    NumericalAnalysis.DiscreteL2Space.inner_eq_sum]
  congr 1
  have hL :
      (∑ p : Fin m₁ × Fin m₂,
          NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u p * v p) =
        dotProduct (NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) v := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [NumericalAnalysis.dirichletLaplacian2DCLM_apply]
  rw [hL, NumericalAnalysis.dirichletLaplacian2DMatrix_def, dotProduct_kroneckerSum_mulVec_left,
    Fintype.sum_sum_type]
  have hx :
      (∑ i₂ : Fin m₂,
          dotProduct (Matrix.dirichletLaplacian1D m₁ h₁ *ᵥ fun i₁ ↦ u (i₁, i₂))
            (fun i₁ ↦ v (i₁, i₂))) =
        ∑ q : Fin (m₁ + 1) × Fin m₂,
          discreteGrad2DCLM m₁ m₂ h₁ h₂ u (Sum.inl q) *
            discreteGrad2DCLM m₁ m₂ h₁ h₂ v (Sum.inl q) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [dotProduct_dirichletLaplacian1D_mulVec]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp
  have hy :
      (∑ i₁ : Fin m₁,
          dotProduct (Matrix.dirichletLaplacian1D m₂ h₂ *ᵥ fun i₂ ↦ u (i₁, i₂))
            (fun i₂ ↦ v (i₁, i₂))) =
        ∑ q : Fin m₁ × Fin (m₂ + 1),
          discreteGrad2DCLM m₁ m₂ h₁ h₂ u (Sum.inr q) *
            discreteGrad2DCLM m₁ m₂ h₁ h₂ v (Sum.inr q) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [dotProduct_dirichletLaplacian1D_mulVec]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp
  rw [hx, hy]

/-- 1D finite-difference specialization of `sfor_coupled_system_energy_stability`. -/
theorem sfor_coupled_system_energy_stability_1D (m : ℕ) (h : ℝ) [Fact (0 < h)]
    {β T t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v u_delay f : ℝ → NumericalAnalysis.DiscreteL2Space (Fin m) h}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu_delay : ContinuousOn u_delay (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 v s + dirichletLaplacian1DCLM m h (u s) + u_delay s = f s)
    (ht : t ∈ Icc 0 T) :
    ‖v t‖ ^ 2 + ‖discreteGrad1DCLM m h (u t)‖ ^ 2 ≤
      ‖discreteGrad1DCLM m h (u 0)‖ ^ 2 + (2 / Real.Gamma β) *
        ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (‖f s - u_delay s‖ * ‖v s‖) :=
  sfor_coupled_system_energy_stability (discreteGrad1DCLM m h) (dirichletLaplacian1DCLM m h)
    (inner_dirichletLaplacian1DCLM_eq_inner_grad m h)
    hβ0 hβ1 hu hv hu_delay hf hv0 hv_eq hpde ht

/-- 1D finite-difference specialization of `sfor_coupled_system_energy_stability_sup`. -/
theorem sfor_coupled_system_energy_stability_1D_sup (m : ℕ) (h : ℝ) [Fact (0 < h)]
    {β T M_d M_f : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hMd : 0 ≤ M_d) (hMf : 0 ≤ M_f)
    {u v u_delay f : ℝ → NumericalAnalysis.DiscreteL2Space (Fin m) h}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu_delay : ContinuousOn u_delay (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 v s + dirichletLaplacian1DCLM m h (u s) + u_delay s = f s)
    (hu_delay_bd : ∀ s ∈ Icc 0 T, ‖u_delay s‖ ≤ M_d)
    (hf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M_f) :
    ∀ t ∈ Icc 0 T,
      ‖v t‖ + ‖discreteGrad1DCLM m h (u t)‖ ≤
        Real.sqrt 2 * ‖discreteGrad1DCLM m h (u 0)‖ +
          (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f) :=
  sfor_coupled_system_energy_stability_sup (discreteGrad1DCLM m h) (dirichletLaplacian1DCLM m h)
    (inner_dirichletLaplacian1DCLM_eq_inner_grad m h)
    hβ0 hβ1 hT hMd hMf hu hv hu_delay hf hv0 hv_eq hpde hu_delay_bd hf_bd

/-- 2D finite-difference specialization of `sfor_coupled_system_energy_stability`. -/
theorem sfor_coupled_system_energy_stability_2D (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {β T t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v u_delay f : ℝ → NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu_delay : ContinuousOn u_delay (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 v s +
        NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u s) + u_delay s = f s)
    (ht : t ∈ Icc 0 T) :
    ‖v t‖ ^ 2 + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (u t)‖ ^ 2 ≤
      ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (u 0)‖ ^ 2 + (2 / Real.Gamma β) *
        ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (‖f s - u_delay s‖ * ‖v s‖) :=
  sfor_coupled_system_energy_stability (discreteGrad2DCLM m₁ m₂ h₁ h₂)
    (NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂)
    (inner_dirichletLaplacian2DCLM_eq_inner_grad m₁ m₂ h₁ h₂)
    hβ0 hβ1 hu hv hu_delay hf hv0 hv_eq hpde ht

/-- 2D finite-difference specialization of `sfor_coupled_system_energy_stability_sup`. -/
theorem sfor_coupled_system_energy_stability_2D_sup (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    {β T M_d M_f : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hMd : 0 ≤ M_d) (hMf : 0 ≤ M_f)
    {u v u_delay f : ℝ → NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu_delay : ContinuousOn u_delay (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T,
      caputoDeriv β 0 v s +
        NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ (u s) + u_delay s = f s)
    (hu_delay_bd : ∀ s ∈ Icc 0 T, ‖u_delay s‖ ≤ M_d)
    (hf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M_f) :
    ∀ t ∈ Icc 0 T,
      ‖v t‖ + ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (u t)‖ ≤
        Real.sqrt 2 * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ (u 0)‖ +
          (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f) :=
  sfor_coupled_system_energy_stability_sup (discreteGrad2DCLM m₁ m₂ h₁ h₂)
    (NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂)
    (inner_dirichletLaplacian2DCLM_eq_inner_grad m₁ m₂ h₁ h₂)
    hβ0 hβ1 hT hMd hMf hu hv hu_delay hf hv0 hv_eq hpde hu_delay_bd hf_bd

private lemma caputoDeriv_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {β a x : ℝ} {g : ℝ → ℝ} (hg : ∀ r ∈ Ioo a x, DifferentiableAt ℝ g r)
    (c : E) :
    caputoDeriv β a (fun t ↦ g t • c) x = caputoDeriv β a g x • c := by
  rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hcongr :
      (∫ r in Ioo a x, ((x - r) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) •
          deriv (fun t ↦ g t • c) r) =
        ∫ r in Ioo a x, (((x - r) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * deriv g r) • c := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hd : deriv (fun t ↦ g t • c) r = deriv g r • c :=
      ((hg r hr).hasDerivAt.smul_const c).deriv
    rw [hd, smul_smul]
  rw [hcongr, integral_smul_const]
  rfl

/-- Concrete non-degenerate coupled-PDE inhabitation witness in 1D (`m = 2`, `h = 1/3`,
`α = 1/2`, `β = α / 2 = 1/4`, `u(t) = t^2 • φ` with non-constant vector `φ = ![1, 0]`):
verifies all PDE hypotheses simultaneously, strict positivity `0 < ‖D (u 1)‖` and `0 < ‖v 1‖`,
and the non-trivial stability bound at `t = 1`. -/
theorem sfor_coupled_system_1D_witness :
    let hfact : Fact (0 < (1 / 3 : ℝ)) := ⟨by norm_num⟩
    let D := discreteGrad1DCLM 2 (1 / 3)
    let L := dirichletLaplacian1DCLM 2 (1 / 3)
    let φ : NumericalAnalysis.DiscreteL2Space (Fin 2) (1 / 3) := ⟨![1, 0]⟩
    let u : ℝ → NumericalAnalysis.DiscreteL2Space (Fin 2) (1 / 3) := fun t ↦ (t ^ 2) • φ
    let v : ℝ → NumericalAnalysis.DiscreteL2Space (Fin 2) (1 / 3) :=
      fun t ↦ ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) • φ
    let u_delay : ℝ → NumericalAnalysis.DiscreteL2Space (Fin 2) (1 / 3) :=
      fun t ↦ u (t - 1 / 2)
    let f : ℝ → NumericalAnalysis.DiscreteL2Space (Fin 2) (1 / 3) :=
      fun t ↦ ((2 / Real.Gamma (5 / 2)) * t ^ (3 / 2 : ℝ)) • φ + L (u t) + u_delay t
    (φ 0 ≠ φ 1) ∧
      ContDiffOn ℝ 1 u (Icc 0 1) ∧
      ContDiffOn ℝ 1 v (Icc 0 1) ∧
      ContinuousOn u_delay (Icc 0 1) ∧
      ContinuousOn f (Icc 0 1) ∧
      v 0 = 0 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, v s = caputoDeriv ((1 / 2 : ℝ) / 2) 0 u s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        caputoDeriv ((1 / 2 : ℝ) / 2) 0 v s + L (u s) + u_delay s = f s) ∧
      0 < ‖D (u 1)‖ ∧
      0 < ‖v 1‖ ∧
      ‖v 1‖ ^ 2 + ‖D (u 1)‖ ^ 2 ≤
        ‖D (u 0)‖ ^ 2 + (2 / Real.Gamma ((1 / 2 : ℝ) / 2)) *
          ∫ s in Ioo (0 : ℝ) 1,
            (1 - s) ^ ((1 / 2 : ℝ) / 2 - 1) * (‖f s - u_delay s‖ * ‖v s‖) := by
  intro hfact D L φ u v u_delay f
  have hφ_ne : φ 0 ≠ φ 1 := by
    simp [φ]
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 1) :=
    ((contDiff_id.pow 2).smul contDiff_const).contDiffOn
  have hv_cd : ContDiffOn ℝ 1 v (Icc 0 1) :=
    ((contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num))).smul
      contDiff_const).contDiffOn
  have hu_delay_cont : ContinuousOn u_delay (Icc 0 1) :=
    (((continuous_id.sub continuous_const).pow 2).smul continuous_const).continuousOn
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have h1 : Continuous fun t : ℝ ↦ ((2 / Real.Gamma (5 / 2)) * t ^ (3 / 2 : ℝ)) • φ :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).smul
        continuous_const
    have h2 : Continuous fun t : ℝ ↦ L (u t) := L.continuous.comp
      ((continuous_id.pow 2).smul continuous_const)
    have h3 : Continuous u_delay :=
      ((continuous_id.sub continuous_const).pow 2).smul continuous_const
    exact ((h1.add h2).add h3).continuousOn
  have hv0 : v 0 = 0 := by
    dsimp [v]
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_smul]
  have hv_eq : ∀ s ∈ Ioo (0 : ℝ) 1, v s = caputoDeriv ((1 / 2 : ℝ) / 2) 0 u s := by
    intro s hs
    have hu_diff : ∀ r ∈ Ioo (0 : ℝ) s, DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2) r := fun r _ ↦
      differentiableAt_id.pow 2
    rw [show u = fun t : ℝ ↦ (t ^ 2) • φ from rfl, caputoDeriv_smul_const hu_diff φ]
    have hcongr : caputoDeriv ((1 / 2 : ℝ) / 2) 0 (fun t : ℝ ↦ t ^ 2) s =
        caputoDeriv ((1 / 2 : ℝ) / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) s := by
      rw [caputoDeriv_def, caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun r hr ↦ ?_
      have hev : (fun t : ℝ ↦ t ^ 2) =ᶠ[𝓝 r] (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hr.1] with t ht
        simp
      exact hev.deriv_eq
    rw [hcongr, caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs.1]
    have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [hG3]
    simp only [sub_zero,
      show (2 : ℝ) + 1 - (1 / 2 : ℝ) / 2 = 11 / 4 by norm_num,
      show (2 : ℝ) - (1 / 2 : ℝ) / 2 = 7 / 4 by norm_num]
    rfl
  have hpde : ∀ s ∈ Ioo (0 : ℝ) 1,
      caputoDeriv ((1 / 2 : ℝ) / 2) 0 v s + L (u s) + u_delay s = f s := by
    intro s hs
    have hv_diff : ∀ r ∈ Ioo (0 : ℝ) s,
        DifferentiableAt ℝ (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) r :=
      fun r hr ↦
        (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).differentiableAt.const_mul _
    have hcap_v :
        caputoDeriv ((1 / 2 : ℝ) / 2) 0 v s =
          ((2 / Real.Gamma (5 / 2)) * s ^ (3 / 2 : ℝ)) • φ := by
      rw [show v = fun t : ℝ ↦ ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) • φ from rfl,
        caputoDeriv_smul_const hv_diff φ,
        show (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) =
          ((2 / Real.Gamma (11 / 4)) • fun t : ℝ ↦ (t - 0) ^ (7 / 4 : ℝ)) from by
            ext t; simp,
        ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
        caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs.1]
      have hG114 : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      simp only [sub_zero, smul_eq_mul,
        show (7 / 4 : ℝ) + 1 = 11 / 4 by norm_num,
        show (11 / 4 : ℝ) - (1 / 2 : ℝ) / 2 = 5 / 2 by norm_num,
        show (7 / 4 : ℝ) - (1 / 2 : ℝ) / 2 = 3 / 2 by norm_num]
      congr 1
      field_simp [hG114]
    rw [hcap_v]
  have hDu1_pos : 0 < ‖D (u 1)‖ := by
    rw [norm_pos_iff]
    intro h0
    have hval := congrArg (fun x ↦ x 0) h0
    dsimp [D, u] at hval
    rw [one_pow, one_smul] at hval
    have hmv : ((Matrix.diffBidiagMatrix 2)ᵀ *ᵥ ⇑φ) 0 = 1 := by
      simp [Matrix.mulVec, dotProduct, Matrix.diffBidiagMatrix_apply, φ]
    rw [hmv] at hval
    norm_num at hval
  have hv1_pos : 0 < ‖v 1‖ := by
    rw [norm_pos_iff]
    intro h0
    have hval := congrArg (fun x ↦ x 0) h0
    dsimp [v] at hval
    rw [Real.one_rpow, mul_one] at hval
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [hφ0, mul_one] at hval
    have hpos : (0 : ℝ) < 2 / Real.Gamma (11 / 4) :=
      div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num))
    linarith
  have hstab := sfor_coupled_system_energy_stability_1D 2 (1 / 3)
    (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / 2) (by norm_num : (1 / 2 : ℝ) / 2 < 1)
    hu_cd hv_cd hu_delay_cont hf_cont hv0 hv_eq hpde ⟨zero_le_one, le_rfl⟩
  exact ⟨hφ_ne, hu_cd, hv_cd, hu_delay_cont, hf_cont, hv0, hv_eq, hpde,
    hDu1_pos, hv1_pos, hstab⟩

end DiscreteOperators

end Papers.arxiv_2609_33406
