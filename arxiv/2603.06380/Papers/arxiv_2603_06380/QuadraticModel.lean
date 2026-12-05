module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, "Kinetic-based regularization: Learning spatial
derivatives and PDE applications", arXiv:2603.06380, https://arxiv.org/abs/2603.06380v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_06380/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Quadratic Field Model and Spatial Derivatives (`arXiv:2603.06380`)

Formalization of the local quadratic polynomial field representation used in kinetic-based
regularization (KBR), its exact `C^∞` regularity, Fréchet derivatives, gradient, coordinatewise
first and second partial derivatives, scalar Laplacian traces (including the Kronecker-delta
summation identities), and the 1D and 2D specializations (`arXiv:2603.06380`, Section 2 and
Appendix A.3).

## Main declarations

* `Papers.arxiv_2603_06380.quadraticField`, `Papers.arxiv_2603_06380.quadraticField_def`,
  `Papers.arxiv_2603_06380.quadraticField_zero`,
  `Papers.arxiv_2603_06380.quadraticField_eq_dotProduct`,
  `Papers.arxiv_2603_06380.contDiff_quadraticField`,
  `Papers.arxiv_2603_06380.differentiable_quadraticField`: the general `D`-dimensional quadratic
  field `a + inner ℝ b x + ∑ γ, ∑ κ, C γ κ * x γ * x κ` on `EuclideanSpace ℝ (Fin D)`, evaluation
  at `0`, quadratic form identity `a + inner ℝ b x + dotProduct x.ofLp (C *ᵥ x.ofLp)`, `C^∞`
  smoothness (`ContDiff ℝ ⊤`), and differentiability.
* `Papers.arxiv_2603_06380.hasFDerivAt_quadraticField`,
  `Papers.arxiv_2603_06380.gradient_quadraticField`,
  `Papers.arxiv_2603_06380.gradient_quadraticField_of_isSymm`,
  `Papers.arxiv_2603_06380.gradient_quadraticField_apply`,
  `Papers.arxiv_2603_06380.hasDerivAt_quadraticField_coord`,
  `Papers.arxiv_2603_06380.kronecker_firstPartial_identity`,
  `Papers.arxiv_2603_06380.kronecker_firstPartial_einstein_identity`,
  `Papers.arxiv_2603_06380.firstPartial_quadraticField_eq_kronecker`,
  `Papers.arxiv_2603_06380.firstPartial_quadraticField_eq_einstein_kronecker`: Fréchet
  derivative and gradient `b + (C + Cᵀ) x` (simplifying to `b + 2 C x` when `C` is symmetric),
  directional coordinate derivatives, and Kronecker-delta summation forms of the first partial
  derivatives.
* `Papers.arxiv_2603_06380.hasFDerivAt_gradient_quadraticField`,
  `Papers.arxiv_2603_06380.fderiv_gradient_quadraticField`,
  `Papers.arxiv_2603_06380.fderiv_gradient_quadraticField_of_isSymm`,
  `Papers.arxiv_2603_06380.fderiv_gradient_quadraticField_of_isSymm_apply`,
  `Papers.arxiv_2603_06380.secondPartial_quadraticField`,
  `Papers.arxiv_2603_06380.secondPartial_quadraticField_of_isSymm`,
  `Papers.arxiv_2603_06380.kronecker_secondPartial_identity`,
  `Papers.arxiv_2603_06380.secondPartial_quadraticField_eq_kronecker`,
  `Papers.arxiv_2603_06380.laplacian_quadraticField`,
  `Papers.arxiv_2603_06380.laplacian_quadraticField_eq_kronecker`: Fréchet derivative of the
  gradient map, mixed second partial derivatives `C β α + C α β` (simplifying to `2 * C α β`
  when `C` is symmetric), Kronecker-delta summation identity, and scalar Laplacian trace
  `2 * Matrix.trace C` (with its Kronecker-delta summation form).
* `Papers.arxiv_2603_06380.quadratic1D`, `Papers.arxiv_2603_06380.quadratic1D_def`,
  `Papers.arxiv_2603_06380.quadratic1D_zero`,
  `Papers.arxiv_2603_06380.quadratic1D_eq_quadraticField`,
  `Papers.arxiv_2603_06380.contDiff_quadratic1D`,
  `Papers.arxiv_2603_06380.hasDerivAt_quadratic1D`,
  `Papers.arxiv_2603_06380.deriv_quadratic1D`,
  `Papers.arxiv_2603_06380.hasDerivAt_deriv_quadratic1D`,
  `Papers.arxiv_2603_06380.deriv_deriv_quadratic1D`:
  1D specialization `a + b * x + c * x ^ 2` with first derivative `b + 2 * c * x` and second
  derivative `2 * c`.
* `Papers.arxiv_2603_06380.quadratic2D`, `Papers.arxiv_2603_06380.quadratic2D_def`,
  `Papers.arxiv_2603_06380.quadratic2D_zero`, `Papers.arxiv_2603_06380.quadratic2DVec`,
  `Papers.arxiv_2603_06380.quadratic2DMatrix`,
  `Papers.arxiv_2603_06380.isSymm_quadratic2DMatrix`,
  `Papers.arxiv_2603_06380.quadratic2D_eq_quadraticField`,
  `Papers.arxiv_2603_06380.contDiff_quadratic2D`,
  `Papers.arxiv_2603_06380.gradient_quadratic2D`,
  `Papers.arxiv_2603_06380.gradient_quadratic2D_coord_zero`,
  `Papers.arxiv_2603_06380.gradient_quadratic2D_coord_one`,
  `Papers.arxiv_2603_06380.secondPartial_quadratic2D`,
  `Papers.arxiv_2603_06380.secondPartial_quadratic2D_zero_zero`,
  `Papers.arxiv_2603_06380.secondPartial_quadratic2D_zero_one`,
  `Papers.arxiv_2603_06380.secondPartial_quadratic2D_one_zero`,
  `Papers.arxiv_2603_06380.secondPartial_quadratic2D_one_one`,
  `Papers.arxiv_2603_06380.laplacian_quadratic2D`,
  `Papers.arxiv_2603_06380.laplacian_quadratic2D_eq_two_mul_trace`,
  `Papers.arxiv_2603_06380.quadratic2D_nondegenerate_witness`: 2D specialization, matrix embedding
  via `Matrix.of`, gradient `b + 2 C x`, Hessian entries `2 * c₁₁`, `2 * c₁₂`, `2 * c₂₂`, scalar
  Laplacian trace `2 * (c₁₁ + c₂₂)` (`= 2 * Matrix.trace C`), and a concrete non-degenerate 2D
  witness.

## Source correspondence

* `iclr2026_conference.tex`:
  - Section 2 (`\label{eq:general}`, line 85): `Papers.arxiv_2603_06380.quadraticField`,
    `Papers.arxiv_2603_06380.quadraticField_eq_dotProduct`.
  - Section 2 (`\label{eq:1stder}`, lines 90–92):
    `Papers.arxiv_2603_06380.hasFDerivAt_quadraticField`,
    `Papers.arxiv_2603_06380.gradient_quadraticField`,
    `Papers.arxiv_2603_06380.hasDerivAt_quadraticField_coord`,
    `Papers.arxiv_2603_06380.kronecker_firstPartial_identity`,
    `Papers.arxiv_2603_06380.kronecker_firstPartial_einstein_identity`,
    `Papers.arxiv_2603_06380.firstPartial_quadraticField_eq_kronecker`,
    `Papers.arxiv_2603_06380.firstPartial_quadraticField_eq_einstein_kronecker`,
    `Papers.arxiv_2603_06380.secondPartial_quadraticField`,
    `Papers.arxiv_2603_06380.kronecker_secondPartial_identity`,
    `Papers.arxiv_2603_06380.laplacian_quadraticField`,
    `Papers.arxiv_2603_06380.laplacian_quadraticField_eq_kronecker`.
  - Section 2 (line 92, 1D formulas): `Papers.arxiv_2603_06380.quadratic1D`,
    `Papers.arxiv_2603_06380.deriv_quadratic1D`,
    `Papers.arxiv_2603_06380.deriv_deriv_quadratic1D`.
  - Appendix A.3 (lines 590–615, 2D formulation): `Papers.arxiv_2603_06380.quadratic2D`,
    `Papers.arxiv_2603_06380.quadratic2DVec`, `Papers.arxiv_2603_06380.quadratic2DMatrix`,
    `Papers.arxiv_2603_06380.quadratic2D_eq_quadraticField`,
    `Papers.arxiv_2603_06380.gradient_quadratic2D`,
    `Papers.arxiv_2603_06380.secondPartial_quadratic2D`,
    `Papers.arxiv_2603_06380.laplacian_quadratic2D`,
    `Papers.arxiv_2603_06380.laplacian_quadratic2D_eq_two_mul_trace`.

## Formalization notes

None (symmetric-matrix and Hessian-notation conventions are made explicit in the signatures).
-/

@[expose] public section

namespace Papers.arxiv_2603_06380

open scoped InnerProductSpace Matrix

section GeneralDimension

/-- Local `D`-dimensional quadratic field `a + ⟨b, x⟩ + ∑ γ, ∑ κ, C γ κ * x γ * x κ` on
`EuclideanSpace ℝ (Fin D)`. -/
noncomputable def quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  a + inner ℝ b x + ∑ γ : Fin D, ∑ κ : Fin D, C γ κ * x γ * x κ

/-- Definitional unfolding of `quadraticField`. -/
theorem quadraticField_def {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    quadraticField a b C x =
      a + inner ℝ b x + ∑ γ : Fin D, ∑ κ : Fin D, C γ κ * x γ * x κ :=
  rfl

/-- Evaluating a quadratic field at the origin yields the constant term `a`. -/
@[simp, grind =]
theorem quadraticField_zero {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) :
    quadraticField a b C 0 = a := by
  simp [quadraticField_def]

/-- Quadratic form representation of `quadraticField a b C` via `dotProduct`:
`quadraticField a b C x = a + inner ℝ b x + dotProduct x.ofLp (C *ᵥ x.ofLp)`. -/
theorem quadraticField_eq_dotProduct {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    quadraticField a b C x = a + inner ℝ b x + dotProduct x.ofLp (C *ᵥ x.ofLp) := by
  rw [quadraticField_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
  ring

/-- Every `D`-dimensional quadratic field `quadraticField a b C` is `C^∞`-smooth (`ContDiff ℝ ⊤`).
-/
theorem contDiff_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) :
    ContDiff ℝ ⊤ (quadraticField a b C) := by
  rw [show quadraticField a b C = fun x : EuclideanSpace ℝ (Fin D) ↦
      a + inner ℝ b x + ∑ γ : Fin D, ∑ κ : Fin D, C γ κ * x γ * x κ from
    funext (quadraticField_def a b C)]
  refine ((contDiff_const (c := a)).add (contDiff_const.inner ℝ contDiff_id)).add ?_
  refine ContDiff.sum fun γ _ ↦ ContDiff.sum fun κ _ ↦ ?_
  exact ((contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := γ))).mul
    (contDiff_piLp_apply (p := 2) (i := κ)))

/-- Every `D`-dimensional quadratic field `quadraticField a b C` is everywhere Fréchet
differentiable. -/
theorem differentiable_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) :
    Differentiable ℝ (quadraticField a b C) :=
  (contDiff_quadraticField a b C).differentiable (by simp)

/-- Fréchet derivative of `quadraticField a b C` at `x`, represented via `innerSL ℝ` with the
vector `b + (C + Cᵀ) *ᵥ x`. -/
theorem hasFDerivAt_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (quadraticField a b C)
      (innerSL ℝ (b + WithLp.toLp 2 ((C + Cᵀ) *ᵥ x.ofLp))) x := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ a + inner ℝ b y)
      (innerSL ℝ b) x := by
    simpa using (hasFDerivAt_const a x).fun_add ((innerSL ℝ b).hasFDerivAt)
  have hquad : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin D) ↦ ∑ γ : Fin D, ∑ κ : Fin D, C γ κ * y γ * y κ)
      (∑ γ : Fin D, ∑ κ : Fin D,
        ((C γ κ * x γ) • EuclideanSpace.proj (𝕜 := ℝ) κ +
          x κ • (C γ κ • EuclideanSpace.proj (𝕜 := ℝ) γ))) x := by
    refine HasFDerivAt.fun_sum fun γ _ ↦ HasFDerivAt.fun_sum fun κ _ ↦ ?_
    have hγ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ C γ κ * y γ)
        (C γ κ • EuclideanSpace.proj (𝕜 := ℝ) γ) x :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x γ).const_mul (C γ κ)
    have hκ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y κ)
        (EuclideanSpace.proj (𝕜 := ℝ) κ) x :=
      PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x κ
    exact hγ.fun_mul hκ
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦
    (a + inner ℝ b y) + ∑ γ : Fin D, ∑ κ : Fin D, C γ κ * y γ * y κ) _ x
  convert hlin.fun_add hquad using 1
  ext v
  simp only [add_apply, innerSL_apply_apply, inner_add_left, sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply, dotProduct, add_mul,
    Finset.sum_add_distrib]
  rw [add_left_cancel_iff]
  have hswap : (∑ γ : Fin D, ∑ κ : Fin D, C γ κ * x γ * v κ) =
      ∑ α : Fin D, ∑ j : Fin D, v α * (C j α * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsecond : (∑ γ : Fin D, ∑ κ : Fin D, x κ * (C γ κ * v γ)) =
      ∑ α : Fin D, ∑ j : Fin D, v α * (C α j * x j) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap, hsecond]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  exact add_comm _ _

/-- Gradient of `quadraticField a b C` at `x`: `b + (C + Cᵀ) *ᵥ x`. -/
theorem gradient_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    gradient (quadraticField a b C) x = b + WithLp.toLp 2 ((C + Cᵀ) *ᵥ x.ofLp) := by
  have hg : HasGradientAt (quadraticField a b C)
      (b + WithLp.toLp 2 ((C + Cᵀ) *ᵥ x.ofLp)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hasFDerivAt_quadraticField a b C x
  exact hg.gradient

/-- When `C` is symmetric, the gradient of `quadraticField a b C` at `x` simplifies to
`b + 2 • (C *ᵥ x)`. -/
theorem gradient_quadraticField_of_isSymm {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    {C : Matrix (Fin D) (Fin D) ℝ} (hC : C.IsSymm) (x : EuclideanSpace ℝ (Fin D)) :
    gradient (quadraticField a b C) x = b + (2 : ℝ) • WithLp.toLp 2 (C *ᵥ x.ofLp) := by
  rw [gradient_quadraticField, hC.eq, Matrix.add_mulVec, ← two_smul ℝ (C *ᵥ x.ofLp)]
  rfl

/-- Coordinate `α` of the gradient of `quadraticField a b C` at `x`. -/
theorem gradient_quadraticField_apply {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    gradient (quadraticField a b C) x α =
      b α + ∑ γ : Fin D, C γ α * x γ + ∑ κ : Fin D, C α κ * x κ := by
  rw [gradient_quadraticField]
  simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply,
    add_mul, Finset.sum_add_distrib]
  ring

/-- Directional derivative of `quadraticField a b C` along the `α`-th standard basis vector
`EuclideanSpace.single α 1`. -/
theorem hasDerivAt_quadraticField_coord {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    HasDerivAt (fun t : ℝ ↦ quadraticField a b C (x + t • EuclideanSpace.single α 1))
      (b α + ∑ γ : Fin D, C γ α * x γ + ∑ κ : Fin D, C α κ * x κ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single α (1 : ℝ))
      (EuclideanSpace.single α (1 : ℝ)) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ))).const_add x
  have hf : HasFDerivAt (quadraticField a b C)
      (innerSL ℝ (b + WithLp.toLp 2 ((C + Cᵀ) *ᵥ x.ofLp)))
      (x + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) := by
    simpa using hasFDerivAt_quadraticField a b C x
  have hcomp := hf.comp_hasDerivAt (0 : ℝ) hline
  have hval : innerSL ℝ (b + WithLp.toLp 2 ((C + Cᵀ) *ᵥ x.ofLp))
      (EuclideanSpace.single α (1 : ℝ)) =
      b α + ∑ γ : Fin D, C γ α * x γ + ∑ κ : Fin D, C α κ * x κ := by
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      PiLp.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply,
      add_mul, Finset.sum_add_distrib]
    ring
  rw [← hval]
  exact hcomp

/-- Kronecker-delta summation identity for the first partial derivative of a quadratic field:
`b α + ∑ γ, C γ α * x γ + ∑ κ, C α κ * x κ` equals the double Kronecker contraction
`(∑ γ, b α * δ_{αγ}) + ∑ γ, ∑ κ, (C γ κ * x γ * δ_{ακ} + C γ κ * x κ * δ_{αγ})`. -/
theorem kronecker_firstPartial_identity {D : ℕ} (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    b α + ∑ γ : Fin D, C γ α * x γ + ∑ κ : Fin D, C α κ * x κ =
      (∑ γ : Fin D, b α * (if α = γ then 1 else 0)) +
        ∑ γ : Fin D, ∑ κ : Fin D,
          (C γ κ * x γ * (if α = κ then 1 else 0) +
            C γ κ * x κ * (if α = γ then 1 else 0)) := by
  have h1 : (∑ γ : Fin D, b α * (if α = γ then (1 : ℝ) else 0)) = b α := by
    simp [mul_ite]
  have h2 : (∑ γ : Fin D, ∑ κ : Fin D, C γ κ * x γ * (if α = κ then (1 : ℝ) else 0)) =
      ∑ γ : Fin D, C γ α * x γ := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp [mul_ite]
  have h3 : (∑ γ : Fin D, ∑ κ : Fin D, C γ κ * x κ * (if α = γ then (1 : ℝ) else 0)) =
      ∑ κ : Fin D, C α κ * x κ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    simp [mul_ite]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, add_assoc]

/-- Einstein-index Kronecker-delta summation identity for the first partial derivative of a
quadratic field: `b α + ∑ γ, C γ α * x γ + ∑ κ, C α κ * x κ` equals
`(∑ γ, b γ * δ_{αγ}) + ∑ γ, ∑ κ, (C γ κ * x γ * δ_{ακ} + C γ κ * x κ * δ_{αγ})`. -/
theorem kronecker_firstPartial_einstein_identity {D : ℕ} (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    b α + ∑ γ : Fin D, C γ α * x γ + ∑ κ : Fin D, C α κ * x κ =
      (∑ γ : Fin D, b γ * (if α = γ then 1 else 0)) +
        ∑ γ : Fin D, ∑ κ : Fin D,
          (C γ κ * x γ * (if α = κ then 1 else 0) +
            C γ κ * x κ * (if α = γ then 1 else 0)) := by
  have hb : (∑ γ : Fin D, b γ * (if α = γ then (1 : ℝ) else 0)) =
      ∑ γ : Fin D, b α * (if α = γ then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    split_ifs with h
    · subst h; rfl
    · simp
  rw [hb]
  exact kronecker_firstPartial_identity b C x α

/-- The `α`-th gradient component of `quadraticField a b C` expressed in Kronecker-delta form. -/
theorem firstPartial_quadraticField_eq_kronecker {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (C : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    gradient (quadraticField a b C) x α =
      (∑ γ : Fin D, b α * (if α = γ then 1 else 0)) +
        ∑ γ : Fin D, ∑ κ : Fin D,
          (C γ κ * x γ * (if α = κ then 1 else 0) +
            C γ κ * x κ * (if α = γ then 1 else 0)) := by
  rw [gradient_quadraticField_apply, kronecker_firstPartial_identity]

/-- The `α`-th gradient component of `quadraticField a b C` expressed in Einstein-index
Kronecker-delta form. -/
theorem firstPartial_quadraticField_eq_einstein_kronecker {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (C : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    gradient (quadraticField a b C) x α =
      (∑ γ : Fin D, b γ * (if α = γ then 1 else 0)) +
        ∑ γ : Fin D, ∑ κ : Fin D,
          (C γ κ * x γ * (if α = κ then 1 else 0) +
            C γ κ * x κ * (if α = γ then 1 else 0)) := by
  rw [gradient_quadraticField_apply, kronecker_firstPartial_einstein_identity]

/-- Fréchet derivative of the gradient map `gradient (quadraticField a b C)` at `x`. -/
theorem hasFDerivAt_gradient_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (gradient (quadraticField a b C))
      (Matrix.toLpLin 2 2 (C + Cᵀ)).toContinuousLinearMap x := by
  have hgrad : gradient (quadraticField a b C) =
      fun y ↦ b + (Matrix.toLpLin 2 2 (C + Cᵀ)).toContinuousLinearMap y := by
    ext y i
    rw [gradient_quadraticField]
    rfl
  rw [hgrad]
  simpa using (hasFDerivAt_const b x).fun_add
    ((Matrix.toLpLin 2 2 (C + Cᵀ)).toContinuousLinearMap.hasFDerivAt)

/-- Value of the Fréchet derivative of `gradient (quadraticField a b C)` at `x`. -/
theorem fderiv_gradient_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (gradient (quadraticField a b C)) x =
      (Matrix.toLpLin 2 2 (C + Cᵀ)).toContinuousLinearMap :=
  (hasFDerivAt_gradient_quadraticField a b C x).fderiv

/-- When `C` is symmetric, the Fréchet derivative of `gradient (quadraticField a b C)` at `x` is
`2 • (Matrix.toLpLin 2 2 C).toContinuousLinearMap`. -/
theorem fderiv_gradient_quadraticField_of_isSymm {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) {C : Matrix (Fin D) (Fin D) ℝ} (hC : C.IsSymm)
    (x : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (gradient (quadraticField a b C)) x =
      (2 : ℝ) • (Matrix.toLpLin 2 2 C).toContinuousLinearMap := by
  rw [fderiv_gradient_quadraticField, hC.eq, ← two_smul ℝ C, map_smul]
  ext v i
  simp

/-- Pointwise evaluation of `fderiv ℝ (gradient (quadraticField a b C)) x v` for symmetric `C`:
`2 • WithLp.toLp 2 (C *ᵥ v.ofLp)`. -/
theorem fderiv_gradient_quadraticField_of_isSymm_apply {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) {C : Matrix (Fin D) (Fin D) ℝ} (hC : C.IsSymm)
    (x v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (gradient (quadraticField a b C)) x v = (2 : ℝ) • WithLp.toLp 2 (C *ᵥ v.ofLp) := by
  rw [fderiv_gradient_quadraticField_of_isSymm a b hC x]
  rfl

/-- Second partial derivative of `quadraticField a b C` in directions `(α, β)` equals
`C β α + C α β`. -/
theorem secondPartial_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) (α β : Fin D) :
    fderiv ℝ (fun y ↦ gradient (quadraticField a b C) y α) x (EuclideanSpace.single β 1) =
      C β α + C α β := by
  have hcomp : HasFDerivAt (fun y ↦ gradient (quadraticField a b C) y α)
      ((EuclideanSpace.proj (𝕜 := ℝ) α).comp
        (Matrix.toLpLin 2 2 (C + Cᵀ)).toContinuousLinearMap) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gradient (quadraticField a b C) x) α).comp x
      (hasFDerivAt_gradient_quadraticField a b C x)
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.add_apply, Matrix.transpose_apply, PiLp.ofLp_single]
  simp [Pi.single_apply, add_comm]

/-- When `C` is symmetric, the `(α, β)` second partial derivative of `quadraticField a b C` equals
`2 * C α β`. -/
theorem secondPartial_quadraticField_of_isSymm {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) {C : Matrix (Fin D) (Fin D) ℝ} (hC : C.IsSymm)
    (x : EuclideanSpace ℝ (Fin D)) (α β : Fin D) :
    fderiv ℝ (fun y ↦ gradient (quadraticField a b C) y α) x (EuclideanSpace.single β 1) =
      2 * C α β := by
  rw [secondPartial_quadraticField, hC.apply α β, two_mul]

/-- Kronecker-delta summation identity for the second partial derivative of a quadratic field:
`C β α + C α β` equals
`∑ γ, ∑ κ, (C γ κ * δ_{βγ} * δ_{ακ} + C γ κ * δ_{βκ} * δ_{αγ})`. -/
theorem kronecker_secondPartial_identity {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (α β : Fin D) :
    C β α + C α β =
      ∑ γ : Fin D, ∑ κ : Fin D,
        (C γ κ * (if β = γ then 1 else 0) * (if α = κ then 1 else 0) +
          C γ κ * (if β = κ then 1 else 0) * (if α = γ then 1 else 0)) := by
  have h1 : (∑ γ : Fin D, ∑ κ : Fin D,
      C γ κ * (if β = γ then (1 : ℝ) else 0) * (if α = κ then (1 : ℝ) else 0)) = C β α := by
    simp [mul_ite]
  have h2 : (∑ γ : Fin D, ∑ κ : Fin D,
      C γ κ * (if β = κ then (1 : ℝ) else 0) * (if α = γ then (1 : ℝ) else 0)) = C α β := by
    simp [mul_ite]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2]

/-- The `(α, β)` second partial derivative of `quadraticField a b C` expressed in Kronecker-delta
summation form. -/
theorem secondPartial_quadraticField_eq_kronecker {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (C : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α β : Fin D) :
    fderiv ℝ (fun y ↦ gradient (quadraticField a b C) y α) x (EuclideanSpace.single β 1) =
      ∑ γ : Fin D, ∑ κ : Fin D,
        (C γ κ * (if β = γ then 1 else 0) * (if α = κ then 1 else 0) +
          C γ κ * (if β = κ then 1 else 0) * (if α = γ then 1 else 0)) := by
  rw [secondPartial_quadraticField, kronecker_secondPartial_identity]

/-- Trace of the `D × D` Hessian matrix (scalar Laplacian) of `quadraticField a b C` at `x`:
`2 * Matrix.trace C`. -/
theorem laplacian_quadraticField {D : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin D))
    (C : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    Matrix.trace (Matrix.of fun α β : Fin D ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦
          gradient (quadraticField a b C) y α) x (EuclideanSpace.single β 1)) =
      2 * Matrix.trace C := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply, secondPartial_quadraticField, ← two_mul,
    ← Finset.mul_sum]
  rfl

/-- Trace of the `D × D` Hessian matrix (scalar Laplacian) of `quadraticField a b C` at `x`
expressed in Kronecker-delta summation form. -/
theorem laplacian_quadraticField_eq_kronecker {D : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin D)) (C : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    Matrix.trace (Matrix.of fun α β : Fin D ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦
          gradient (quadraticField a b C) y α) x (EuclideanSpace.single β 1)) =
      ∑ α : Fin D, ∑ γ : Fin D, ∑ κ : Fin D,
        (C γ κ * (if α = γ then 1 else 0) * (if α = κ then 1 else 0) +
          C γ κ * (if α = κ then 1 else 0) * (if α = γ then 1 else 0)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply, secondPartial_quadraticField_eq_kronecker]

end GeneralDimension

section OneDimension

/-- One-dimensional quadratic polynomial `a + b * x + c * x ^ 2`. -/
def quadratic1D (a b c x : ℝ) : ℝ :=
  a + b * x + c * x ^ 2

/-- Definitional unfolding of `quadratic1D`. -/
theorem quadratic1D_def (a b c x : ℝ) :
    quadratic1D a b c x = a + b * x + c * x ^ 2 :=
  rfl

/-- Evaluating `quadratic1D a b c` at `0` yields `a`. -/
@[simp, grind =]
theorem quadratic1D_zero (a b c : ℝ) : quadratic1D a b c 0 = a := by
  simp [quadratic1D_def]

/-- Identification of `quadratic1D` with the `D = 1` case of `quadraticField`. -/
theorem quadratic1D_eq_quadraticField (a b c x : ℝ) :
    quadratic1D a b c x =
      quadraticField a (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))
        (Matrix.of fun _ _ : Fin 1 ↦ c) (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
  rw [quadratic1D_def, quadraticField_def, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, Fin.sum_univ_one, Matrix.of_apply]
  ring

/-- `quadratic1D a b c` is `C^∞`-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_quadratic1D (a b c : ℝ) : ContDiff ℝ ⊤ (quadratic1D a b c) := by
  rw [show quadratic1D a b c = fun x : ℝ ↦ a + b * x + c * x ^ 2 from
    funext (quadratic1D_def a b c)]
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2))

/-- First derivative relation for `quadratic1D`: `HasDerivAt (quadratic1D a b c) (b + 2 * c * x) x`.
-/
theorem hasDerivAt_quadratic1D (a b c x : ℝ) :
    HasDerivAt (quadratic1D a b c) (b + 2 * c * x) x := by
  change HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2) (b + 2 * c * x) x
  rw [show b + 2 * c * x = (0 + b * 1) + c * ((2 : ℕ) * x ^ (2 - 1) * 1) by ring]
  exact ((hasDerivAt_const x a).fun_add ((hasDerivAt_id x).const_mul b)).fun_add
    (((hasDerivAt_id x).fun_pow 2).const_mul c)

/-- First derivative of `quadratic1D a b c` at `x` equals `b + 2 * c * x`. -/
theorem deriv_quadratic1D (a b c x : ℝ) : deriv (quadratic1D a b c) x = b + 2 * c * x :=
  (hasDerivAt_quadratic1D a b c x).deriv

/-- Derivative relation for `deriv (quadratic1D a b c)`: `HasDerivAt` equal to `2 * c`. -/
theorem hasDerivAt_deriv_quadratic1D (a b c x : ℝ) :
    HasDerivAt (deriv (quadratic1D a b c)) (2 * c) x := by
  have hfn : deriv (quadratic1D a b c) = fun t : ℝ ↦ b + 2 * c * t :=
    funext (deriv_quadratic1D a b c)
  rw [hfn]
  simpa using (hasDerivAt_const x b).fun_add ((hasDerivAt_id x).const_mul (2 * c))

/-- Second derivative of `quadratic1D a b c` at `x` equals `2 * c`. -/
theorem deriv_deriv_quadratic1D (a b c x : ℝ) :
    deriv (deriv (quadratic1D a b c)) x = 2 * c :=
  (hasDerivAt_deriv_quadratic1D a b c x).deriv

end OneDimension

section TwoDimensions

/-- Two-dimensional quadratic polynomial
`a + b₁ * x 0 + b₂ * x 1 + c₁₁ * (x 0) ^ 2 + 2 * c₁₂ * x 0 * x 1 + c₂₂ * (x 1) ^ 2`. -/
def quadratic2D (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  a + b₁ * x 0 + b₂ * x 1 + c₁₁ * (x 0) ^ 2 + 2 * c₁₂ * x 0 * x 1 + c₂₂ * (x 1) ^ 2

/-- Definitional unfolding of `quadratic2D`. -/
theorem quadratic2D_def (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x : Fin 2 → ℝ) :
    quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ x =
      a + b₁ * x 0 + b₂ * x 1 + c₁₁ * (x 0) ^ 2 + 2 * c₁₂ * x 0 * x 1 + c₂₂ * (x 1) ^ 2 :=
  rfl

/-- Evaluating `quadratic2D` at `0` yields `a`. -/
@[simp, grind =]
theorem quadratic2D_zero (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ 0 = a := by
  simp [quadratic2D_def]

/-- Linear coefficient vector `[b₁, b₂]` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadratic2DVec (b₁ b₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then b₁ else b₂)

/-- Definitional unfolding of `quadratic2DVec`. -/
theorem quadratic2DVec_def (b₁ b₂ : ℝ) :
    quadratic2DVec b₁ b₂ = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then b₁ else b₂) :=
  rfl

/-- Zeroth coordinate of `quadratic2DVec b₁ b₂`. -/
@[simp, grind =]
theorem quadratic2DVec_apply_zero (b₁ b₂ : ℝ) : quadratic2DVec b₁ b₂ 0 = b₁ := by
  simp [quadratic2DVec_def]

/-- First coordinate of `quadratic2DVec b₁ b₂`. -/
@[simp, grind =]
theorem quadratic2DVec_apply_one (b₁ b₂ : ℝ) : quadratic2DVec b₁ b₂ 1 = b₂ := by
  simp [quadratic2DVec_def]

/-- Symmetric `2 × 2` coefficient matrix `[[c₁₁, c₁₂], [c₁₂, c₂₂]]` constructed via `Matrix.of`.
-/
def quadratic2DMatrix (c₁₁ c₁₂ c₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then c₁₁ else c₁₂) else (if j = 0 then c₁₂ else c₂₂)

/-- Definitional unfolding of `quadratic2DMatrix`. -/
theorem quadratic2DMatrix_def (c₁₁ c₁₂ c₂₂ : ℝ) :
    quadratic2DMatrix c₁₁ c₁₂ c₂₂ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then c₁₁ else c₁₂) else (if j = 0 then c₁₂ else c₂₂) :=
  rfl

/-- `(0, 0)` entry of `quadratic2DMatrix c₁₁ c₁₂ c₂₂`. -/
@[simp, grind =]
theorem quadratic2DMatrix_apply_zero_zero (c₁₁ c₁₂ c₂₂ : ℝ) :
    quadratic2DMatrix c₁₁ c₁₂ c₂₂ 0 0 = c₁₁ := by
  simp [quadratic2DMatrix_def]

/-- `(0, 1)` entry of `quadratic2DMatrix c₁₁ c₁₂ c₂₂`. -/
@[simp, grind =]
theorem quadratic2DMatrix_apply_zero_one (c₁₁ c₁₂ c₂₂ : ℝ) :
    quadratic2DMatrix c₁₁ c₁₂ c₂₂ 0 1 = c₁₂ := by
  simp [quadratic2DMatrix_def]

/-- `(1, 0)` entry of `quadratic2DMatrix c₁₁ c₁₂ c₂₂`. -/
@[simp, grind =]
theorem quadratic2DMatrix_apply_one_zero (c₁₁ c₁₂ c₂₂ : ℝ) :
    quadratic2DMatrix c₁₁ c₁₂ c₂₂ 1 0 = c₁₂ := by
  simp [quadratic2DMatrix_def]

/-- `(1, 1)` entry of `quadratic2DMatrix c₁₁ c₁₂ c₂₂`. -/
@[simp, grind =]
theorem quadratic2DMatrix_apply_one_one (c₁₁ c₁₂ c₂₂ : ℝ) :
    quadratic2DMatrix c₁₁ c₁₂ c₂₂ 1 1 = c₂₂ := by
  simp [quadratic2DMatrix_def]

/-- `quadratic2DMatrix c₁₁ c₁₂ c₂₂` is symmetric. -/
theorem isSymm_quadratic2DMatrix (c₁₁ c₁₂ c₂₂ : ℝ) :
    (quadratic2DMatrix c₁₁ c₁₂ c₂₂).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Identification of `quadratic2D` with the `D = 2` case of `quadraticField` using `Matrix.of`.
-/
theorem quadratic2D_eq_quadraticField (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x : Fin 2 → ℝ) :
    quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ x =
      quadraticField a (quadratic2DVec b₁ b₂) (quadratic2DMatrix c₁₁ c₁₂ c₂₂)
        (WithLp.toLp 2 x) := by
  rw [quadratic2D_def, quadraticField_def, quadratic2DVec_def, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, quadratic2DMatrix_apply_zero_zero,
    quadratic2DMatrix_apply_zero_one, quadratic2DMatrix_apply_one_zero,
    quadratic2DMatrix_apply_one_one]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  ring

private lemma quadratic2D_fun_eq_quadraticField (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) =
      quadraticField a (quadratic2DVec b₁ b₂) (quadratic2DMatrix c₁₁ c₁₂ c₂₂) := by
  ext y
  exact quadratic2D_eq_quadraticField a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp

/-- `quadratic2D` lifted to `EuclideanSpace ℝ (Fin 2)` is `C^∞`-smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_quadratic2D (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) := by
  rw [quadratic2D_fun_eq_quadraticField]
  exact contDiff_quadraticField a (quadratic2DVec b₁ b₂) (quadratic2DMatrix c₁₁ c₁₂ c₂₂)

/-- Gradient of the 2D quadratic model at `x`: `b + 2 • (C *ᵥ x)`. -/
theorem gradient_quadratic2D (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) x =
      quadratic2DVec b₁ b₂ +
        (2 : ℝ) • WithLp.toLp 2 (quadratic2DMatrix c₁₁ c₁₂ c₂₂ *ᵥ x.ofLp) := by
  rw [quadratic2D_fun_eq_quadraticField]
  exact gradient_quadraticField_of_isSymm a (quadratic2DVec b₁ b₂)
    (isSymm_quadratic2DMatrix c₁₁ c₁₂ c₂₂) x

/-- Zeroth coordinate of the gradient of `quadratic2D`: `b₁ + 2 * (c₁₁ * x 0 + c₁₂ * x 1)`. -/
theorem gradient_quadratic2D_coord_zero (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) x 0 =
      b₁ + 2 * (c₁₁ * x 0 + c₁₂ * x 1) := by
  rw [gradient_quadratic2D]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, quadratic2DVec_apply_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, quadratic2DMatrix_apply_zero_zero,
    quadratic2DMatrix_apply_zero_one]

/-- First coordinate of the gradient of `quadratic2D`: `b₂ + 2 * (c₁₂ * x 0 + c₂₂ * x 1)`. -/
theorem gradient_quadratic2D_coord_one (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ y.ofLp) x 1 =
      b₂ + 2 * (c₁₂ * x 0 + c₂₂ * x 1) := by
  rw [gradient_quadratic2D]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, quadratic2DVec_apply_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, quadratic2DMatrix_apply_one_zero,
    quadratic2DMatrix_apply_one_one]

/-- Second partial derivative of the 2D quadratic model at `x` in directions `(α, β)` equals
`2 * quadratic2DMatrix c₁₁ c₁₂ c₂₂ α β`. -/
theorem secondPartial_quadratic2D (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y α) x (EuclideanSpace.single β 1) =
      2 * quadratic2DMatrix c₁₁ c₁₂ c₂₂ α β := by
  rw [quadratic2D_fun_eq_quadraticField]
  exact secondPartial_quadraticField_of_isSymm a (quadratic2DVec b₁ b₂)
    (isSymm_quadratic2DMatrix c₁₁ c₁₂ c₂₂) x α β

/-- `(0, 0)` Hessian entry of `quadratic2D`: `2 * c₁₁`. -/
theorem secondPartial_quadratic2D_zero_zero (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y 0) x (EuclideanSpace.single 0 1) =
      2 * c₁₁ := by
  rw [secondPartial_quadratic2D, quadratic2DMatrix_apply_zero_zero]

/-- `(0, 1)` Hessian entry of `quadratic2D`: `2 * c₁₂`. -/
theorem secondPartial_quadratic2D_zero_one (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y 0) x (EuclideanSpace.single 1 1) =
      2 * c₁₂ := by
  rw [secondPartial_quadratic2D, quadratic2DMatrix_apply_zero_one]

/-- `(1, 0)` Hessian entry of `quadratic2D`: `2 * c₁₂`. -/
theorem secondPartial_quadratic2D_one_zero (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y 1) x (EuclideanSpace.single 0 1) =
      2 * c₁₂ := by
  rw [secondPartial_quadratic2D, quadratic2DMatrix_apply_one_zero]

/-- `(1, 1)` Hessian entry of `quadratic2D`: `2 * c₂₂`. -/
theorem secondPartial_quadratic2D_one_one (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y 1) x (EuclideanSpace.single 1 1) =
      2 * c₂₂ := by
  rw [secondPartial_quadratic2D, quadratic2DMatrix_apply_one_one]

/-- Trace of the `2 × 2` Hessian (scalar Laplacian) of `quadratic2D` at `x`:
`2 * (c₁₁ + c₂₂)`. -/
theorem laplacian_quadratic2D (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (Matrix.of fun α β : Fin 2 ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
            quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y α) x (EuclideanSpace.single β 1)) =
      2 * (c₁₁ + c₂₂) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply, Fin.sum_univ_two,
    secondPartial_quadratic2D_zero_zero, secondPartial_quadratic2D_one_one]
  ring

/-- Trace of the `2 × 2` Hessian (scalar Laplacian) of `quadratic2D` at `x` expressed as
`2 * Matrix.trace (quadratic2DMatrix c₁₁ c₁₂ c₂₂)`. -/
theorem laplacian_quadratic2D_eq_two_mul_trace (a b₁ b₂ c₁₁ c₁₂ c₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (Matrix.of fun α β : Fin 2 ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
            quadratic2D a b₁ b₂ c₁₁ c₁₂ c₂₂ z.ofLp) y α) x (EuclideanSpace.single β 1)) =
      2 * Matrix.trace (quadratic2DMatrix c₁₁ c₁₂ c₂₂) := by
  rw [laplacian_quadratic2D, Matrix.trace]
  simp only [Matrix.diag, Fin.sum_univ_two, quadratic2DMatrix_apply_zero_zero,
    quadratic2DMatrix_apply_one_one]

/-- Concrete non-degenerate 2D quadratic model witness verifying the field value, gradient
components, and Hessian entries `(2 * c₁₁, 2 * c₁₂, 2 * c₂₂)` at `(7, -1)`. -/
theorem quadratic2D_nondegenerate_witness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 7 else -1)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ quadratic2D 1 2 (-3) 4 5 (-6) y.ofLp
    φ x = 138 ∧
      gradient φ x 0 = 48 ∧
      gradient φ x 1 = 79 ∧
      fderiv ℝ (fun y ↦ gradient φ y 0) x (EuclideanSpace.single 0 1) = 8 ∧
      fderiv ℝ (fun y ↦ gradient φ y 0) x (EuclideanSpace.single 1 1) = 10 ∧
      fderiv ℝ (fun y ↦ gradient φ y 1) x (EuclideanSpace.single 0 1) = 10 ∧
      fderiv ℝ (fun y ↦ gradient φ y 1) x (EuclideanSpace.single 1 1) = -12 := by
  intro x φ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [φ, x]
    rw [quadratic2D_def]
    norm_num
  · rw [gradient_quadratic2D_coord_zero]
    dsimp [x]
    norm_num
  · rw [gradient_quadratic2D_coord_one]
    dsimp [x]
    norm_num
  · rw [secondPartial_quadratic2D_zero_zero]
    norm_num
  · rw [secondPartial_quadratic2D_zero_one]
    norm_num
  · rw [secondPartial_quadratic2D_one_zero]
    norm_num
  · rw [secondPartial_quadratic2D_one_one]
    norm_num

end TwoDimensions

end Papers.arxiv_2603_06380
