module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuum Companion Conservation Laws and Fixed Planar 2D–3C Reduction

This module formalizes the continuum determinant and density companion conservation laws of the
Boscheri-reduced Godunov–Peshkov–Romenski (GPR) distortion PDE and the fixed planar 2D–3C
block-diagonal state reduction for `arXiv:2610.34755` in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_34755.partialSpace`, `Papers.arxiv_2610_34755.spatialDiv`,
  `Papers.arxiv_2610_34755.DistortionPDEAt`,
  `Papers.arxiv_2610_34755.continuous_companion_det`,
  `Papers.arxiv_2610_34755.continuous_companion_density`: continuum GPR distortion PDE predicate
  and exact determinant and recovered-density companion conservation laws.
* `Papers.arxiv_2610_34755.planarDistortionEmbed`,
  `Papers.arxiv_2610_34755.det_planarDistortionEmbed`,
  `Papers.arxiv_2610_34755.cofactor_planarDistortionEmbed`,
  `Papers.arxiv_2610_34755.planarVecEmbed`,
  `Papers.arxiv_2610_34755.PlanarReducedGPRState`,
  `Papers.arxiv_2610_34755.planar_A33_evolution`: planar 2D–3C distortion and vector embeddings,
  ten-component planar reduced state space, and decoupled out-of-plane advection-relaxation law.

## Source correspondence

* Section 2.3 (`\label{eq:J-planar-A}`–`\label{eq:A33}`): `planarDistortionEmbed`,
  `det_planarDistortionEmbed`, `cofactor_planarDistortionEmbed`, `cofactor_fin2_00`..`11`,
  `frobeniusInner_cofactor_planarDistortionEmbed`, `planarVecEmbed`, `PlanarReducedGPRState`,
  `PlanarReducedGPRState.toReduced`, `planar_A33_evolution`.
* Section 3.1.1 (`\label{sec:Boscheri-reduction}`,
  `\label{eq:gpr}`–`\label{eq:continuous-companion}`):
  `partialSpace`, `spatialDiv`, `DistortionPDEAt`, `continuous_companion_det`,
  `continuous_companion_density`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix

/-! ### 1. Continuous Companion Conservation Law -/

section ContinuousCompanion

/-- Coordinate partial derivative `∂_{x_m} f(x)` of a scalar function `f : (Fin 3 → ℝ) → ℝ` along
Cartesian axis `m`. -/
noncomputable def partialSpace (m : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun ξ ↦ f (Function.update x m ξ)) (x m)

/-- Definitional equation for `partialSpace`. -/
theorem partialSpace_def (m : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    partialSpace m f x = deriv (fun ξ ↦ f (Function.update x m ξ)) (x m) := rfl

/-- Spatial divergence `∇ · F(x) = ∑_{m : Fin 3} ∂_{x_m} F_m(x)` of a three-component vector field
`F : (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
noncomputable def spatialDiv (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ m : Fin 3, partialSpace m (fun y ↦ F y m) x

/-- Definitional equation for `spatialDiv`. -/
theorem spatialDiv_def (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    spatialDiv F x = ∑ m : Fin 3, partialSpace m (fun y ↦ F y m) x := rfl

/-- Pointwise PDE residual of the reduced GPR distortion equation
`∂_t A_{ik} + ∂_{x_k}(A_{im} v_m) + ∑_m v_m (∂_{x_m} A_{ik} - ∂_{x_k} A_{im}) = S_{A,ik}` at
`(t, x)`. -/
def DistortionPDEAt (A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SA : Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Prop :=
  (∀ i k : Fin 3, DifferentiableAt ℝ (fun τ ↦ A τ x i k) t) ∧
  (∀ m i k : Fin 3, DifferentiableAt ℝ (fun ξ ↦ A t (Function.update x m ξ) i k) (x m)) ∧
  (∀ m l : Fin 3, DifferentiableAt ℝ (fun ξ ↦ v t (Function.update x m ξ) l) (x m)) ∧
  ∀ i k : Fin 3,
    deriv (fun τ ↦ A τ x i k) t +
      partialSpace k (fun y ↦ ∑ m : Fin 3, A t y i m * v t y m) x +
      (∑ m : Fin 3, v t x m *
        (partialSpace m (fun y ↦ A t y i k) x - partialSpace k (fun y ↦ A t y i m) x)) =
      SA i k

/-- Definitional characterization of `DistortionPDEAt`. -/
theorem distortionPDEAt_iff (A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (SA : Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    DistortionPDEAt A v SA t x ↔
      (∀ i k : Fin 3, DifferentiableAt ℝ (fun τ ↦ A τ x i k) t) ∧
      (∀ m i k : Fin 3, DifferentiableAt ℝ (fun ξ ↦ A t (Function.update x m ξ) i k) (x m)) ∧
      (∀ m l : Fin 3, DifferentiableAt ℝ (fun ξ ↦ v t (Function.update x m ξ) l) (x m)) ∧
      ∀ i k : Fin 3,
        deriv (fun τ ↦ A τ x i k) t +
          partialSpace k (fun y ↦ ∑ m : Fin 3, A t y i m * v t y m) x +
          (∑ m : Fin 3, v t x m *
            (partialSpace m (fun y ↦ A t y i k) x - partialSpace k (fun y ↦ A t y i m) x)) =
          SA i k := Iff.rfl

/-- **Continuous determinant companion law.** If `(A, v)` satisfies the GPR distortion PDE at
`(t, x)` with an isochoric source `w : S_A = 0`, then `g(t, x) = \det(A(t, x))` satisfies the
exact conservation law `∂_t g + ∑_m ∂_{x_m}(g v_m) = 0` at `(t, x)`. -/
theorem continuous_companion_det {A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SA : Matrix (Fin 3) (Fin 3) ℝ}
    {t : ℝ} {x : Fin 3 → ℝ}
    (hpde : DistortionPDEAt A v SA t x)
    (hiso : frobeniusInner (A t x).cofactor SA = 0) :
    deriv (fun τ ↦ (A τ x).det) t +
      spatialDiv (fun y m ↦ (A t y).det * v t y m) x = 0 := by
  rcases hpde with ⟨hAt, hAx, hvx, heq⟩
  let At' : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i k ↦ deriv (fun τ ↦ A τ x i k) t
  let Ax' : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun m ↦ Matrix.of fun i k ↦ partialSpace m (fun y ↦ A t y i k) x
  let V' : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun m k ↦ partialSpace k (fun y ↦ v t y m) x
  have hdet_t : deriv (fun τ ↦ (A τ x).det) t =
      frobeniusInner (A t x).cofactor At' :=
    (hasDerivAt_det fun i k ↦ (hAt i k).hasDerivAt).deriv
  have hflux_k : ∀ i k : Fin 3,
      partialSpace k (fun y ↦ ∑ m : Fin 3, A t y i m * v t y m) x =
        ∑ m : Fin 3, (Ax' k i m * v t x m + A t x i m * V' m k) := by
    intro i k
    have hterm : ∀ m : Fin 3,
        HasDerivAt (fun ξ ↦ A t (Function.update x k ξ) i m * v t (Function.update x k ξ) m)
          (Ax' k i m * v t x m + A t x i m * V' m k) (x k) := by
      intro m
      have h1 := (hAx k i m).hasDerivAt
      have h2 := (hvx k m).hasDerivAt
      have hmul := h1.mul h2
      rw [Function.update_eq_self] at hmul
      exact hmul
    exact (HasDerivAt.fun_sum fun m _ ↦ hterm m).deriv
  have hquasilin : At' + (∑ m : Fin 3, v t x m • Ax' m) + A t x * V' = SA := by
    ext i k
    have hik := heq i k
    rw [hflux_k i k] at hik
    simp only [At', Ax', V', Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, partialSpace] at hik ⊢
    simp only [Fin.sum_univ_three] at hik ⊢
    linarith
  have hdiv : spatialDiv (fun y m ↦ (A t y).det * v t y m) x =
      ∑ m : Fin 3, (frobeniusInner (A t x).cofactor (Ax' m) * v t x m +
        (A t x).det * V' m m) := by
    rw [spatialDiv]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdet_xm : HasDerivAt (fun ξ ↦ (A t (Function.update x m ξ)).det)
        (frobeniusInner (A t x).cofactor (Ax' m)) (x m) := by
      have h0 := hasDerivAt_det (A := fun ξ ↦ A t (Function.update x m ξ))
        (A' := Ax' m) (t₀ := x m) (fun i k ↦ (hAx m i k).hasDerivAt)
      rw [Function.update_eq_self] at h0
      exact h0
    have hprod : HasDerivAt
        (fun ξ ↦ (A t (Function.update x m ξ)).det * v t (Function.update x m ξ) m)
        (frobeniusInner (A t x).cofactor (Ax' m) * v t x m + (A t x).det * V' m m) (x m) := by
      have hm := (hvx m m).hasDerivAt
      have h1 := hdet_xm.mul hm
      rw [Function.update_eq_self] at h1
      exact h1
    exact hprod.deriv
  have hcontr := congrArg (frobeniusInner (A t x).cofactor) hquasilin
  rw [hiso, frobeniusInner_add_right, frobeniusInner_add_right,
    frobeniusInner_cofactor_mul (A t x) V'] at hcontr
  have hsum_smul : frobeniusInner (A t x).cofactor (∑ m : Fin 3, v t x m • Ax' m) =
      ∑ m : Fin 3, v t x m * frobeniusInner (A t x).cofactor (Ax' m) := by
    simp only [Fin.sum_univ_three, frobeniusInner_add_right, frobeniusInner_smul_right]
  rw [hdet_t, hdiv]
  rw [hsum_smul] at hcontr
  simp only [Fin.sum_univ_three, Matrix.trace, Matrix.diag_apply] at hcontr ⊢
  linarith

/-- **Continuous density companion law.** Under the hypotheses of `continuous_companion_det`, the
algebraically recovered mass density `ρ(t, x) = ρ₀ \det(A(t, x))` satisfies the mass conservation
law `∂_t ρ + ∑_m ∂_{x_m}(ρ v_m) = 0` at `(t, x)`. -/
theorem continuous_companion_density (ρ₀ : ℝ)
    {A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {SA : Matrix (Fin 3) (Fin 3) ℝ}
    {t : ℝ} {x : Fin 3 → ℝ}
    (hpde : DistortionPDEAt A v SA t x)
    (hiso : frobeniusInner (A t x).cofactor SA = 0) :
    deriv (fun τ ↦ ρ₀ * (A τ x).det) t +
      spatialDiv (fun y m ↦ (ρ₀ * (A t y).det) * v t y m) x = 0 := by
  have hcomp := continuous_companion_det hpde hiso
  have ht : deriv (fun τ ↦ ρ₀ * (A τ x).det) t = ρ₀ * deriv (fun τ ↦ (A τ x).det) t :=
    deriv_const_mul_field ρ₀
  have hx : spatialDiv (fun y m ↦ (ρ₀ * (A t y).det) * v t y m) x =
      ρ₀ * spatialDiv (fun y m ↦ (A t y).det * v t y m) x := by
    rw [spatialDiv, spatialDiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [partialSpace, mul_assoc]
    exact deriv_const_mul_field ρ₀
  rw [ht, hx, ← mul_add, hcomp, mul_zero]

end ContinuousCompanion

/-! ### 2. Fixed Planar 2D–3C Convention -/

section Planar2D3C

/-- Block-diagonal `3 × 3` distortion embedding
`\mathrm{diag}(A_\parallel, a_3) ∈ ℝ^{3 × 3}` of an in-plane `2 × 2` block `A_\parallel` and
out-of-plane stretch `a_3 = A_{33}`. -/
def planarDistortionEmbed (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![APar 0 0, APar 0 1, 0], ![APar 1 0, APar 1 1, 0], ![0, 0, a₃]]

/-- Definitional equation for `planarDistortionEmbed`. -/
theorem planarDistortionEmbed_def (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ =
      Matrix.of ![![APar 0 0, APar 0 1, 0], ![APar 1 0, APar 1 1, 0], ![0, 0, a₃]] := rfl

@[simp, grind =] theorem planarDistortionEmbed_00 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 0 0 = APar 0 0 := rfl
@[simp, grind =] theorem planarDistortionEmbed_01 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 0 1 = APar 0 1 := rfl
@[simp, grind =] theorem planarDistortionEmbed_02 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 0 2 = 0 := rfl
@[simp, grind =] theorem planarDistortionEmbed_10 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 1 0 = APar 1 0 := rfl
@[simp, grind =] theorem planarDistortionEmbed_11 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 1 1 = APar 1 1 := rfl
@[simp, grind =] theorem planarDistortionEmbed_12 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 1 2 = 0 := rfl
@[simp, grind =] theorem planarDistortionEmbed_20 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 2 0 = 0 := rfl
@[simp, grind =] theorem planarDistortionEmbed_21 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 2 1 = 0 := rfl
@[simp, grind =] theorem planarDistortionEmbed_22 (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed APar a₃ 2 2 = a₃ := rfl

/-- Additivity of `planarDistortionEmbed`. -/
@[simp]
theorem planarDistortionEmbed_add (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (a₁ a₂ : ℝ) :
    planarDistortionEmbed (A₁ + A₂) (a₁ + a₂) =
      planarDistortionEmbed A₁ a₁ + planarDistortionEmbed A₂ a₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar homogeneity of `planarDistortionEmbed`. -/
@[simp]
theorem planarDistortionEmbed_smul (c : ℝ) (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    planarDistortionEmbed (c • APar) (c * a₃) = c • planarDistortionEmbed APar a₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Zero preservation for `planarDistortionEmbed`. -/
@[simp]
theorem planarDistortionEmbed_zero : planarDistortionEmbed 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Identity preservation `planarDistortionEmbed 1 1 = 1`. -/
@[simp]
theorem planarDistortionEmbed_one : planarDistortionEmbed 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `(0, 0)` cofactor entry `(\mathrm{cof}_2 C)_{00} = C_{11}` of a `2 × 2` matrix. -/
theorem cofactor_fin2_00 (C : Matrix (Fin 2) (Fin 2) ℝ) : C.cofactor 0 0 = C 1 1 := by
  rw [Matrix.cofactor_apply, Matrix.adjugate_fin_two]
  rfl

/-- Explicit `(0, 1)` cofactor entry `(\mathrm{cof}_2 C)_{01} = -C_{10}` of a `2 × 2` matrix. -/
theorem cofactor_fin2_01 (C : Matrix (Fin 2) (Fin 2) ℝ) : C.cofactor 0 1 = -C 1 0 := by
  rw [Matrix.cofactor_apply, Matrix.adjugate_fin_two]
  rfl

/-- Explicit `(1, 0)` cofactor entry `(\mathrm{cof}_2 C)_{10} = -C_{01}` of a `2 × 2` matrix. -/
theorem cofactor_fin2_10 (C : Matrix (Fin 2) (Fin 2) ℝ) : C.cofactor 1 0 = -C 0 1 := by
  rw [Matrix.cofactor_apply, Matrix.adjugate_fin_two]
  rfl

/-- Explicit `(1, 1)` cofactor entry `(\mathrm{cof}_2 C)_{11} = C_{00}` of a `2 × 2` matrix. -/
theorem cofactor_fin2_11 (C : Matrix (Fin 2) (Fin 2) ℝ) : C.cofactor 1 1 = C 0 0 := by
  rw [Matrix.cofactor_apply, Matrix.adjugate_fin_two]
  rfl

/-- Planar 2D–3C determinant formula `\det(\mathrm{diag}(A_\parallel, a_3)) = a_3 \det A_\parallel`.
-/
@[simp]
theorem det_planarDistortionEmbed (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    (planarDistortionEmbed APar a₃).det = a₃ * APar.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [planarDistortionEmbed_00, planarDistortionEmbed_01, planarDistortionEmbed_02,
    planarDistortionEmbed_10, planarDistortionEmbed_11, planarDistortionEmbed_12,
    planarDistortionEmbed_20, planarDistortionEmbed_21, planarDistortionEmbed_22]
  ring

/-- Planar 2D–3C cofactor formula
`\mathrm{cof}(\mathrm{diag}(A_\parallel, a_3)) =
\mathrm{diag}(a_3 \mathrm{cof}_2(A_\parallel), \det A_\parallel)`. -/
theorem cofactor_planarDistortionEmbed (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    (planarDistortionEmbed APar a₃).cofactor =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det := by
  ext i j
  rw [Matrix.cofactor_apply, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j
  · change (planarDistortionEmbed APar a₃ 1 1 * planarDistortionEmbed APar a₃ 2 2 -
        planarDistortionEmbed APar a₃ 1 2 * planarDistortionEmbed APar a₃ 2 1) =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 0 0
    rw [planarDistortionEmbed_00, Matrix.smul_apply, smul_eq_mul, cofactor_fin2_00]
    simp; ring
  · change -(planarDistortionEmbed APar a₃ 1 0 * planarDistortionEmbed APar a₃ 2 2) +
        planarDistortionEmbed APar a₃ 1 2 * planarDistortionEmbed APar a₃ 2 0 =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 0 1
    rw [planarDistortionEmbed_01, Matrix.smul_apply, smul_eq_mul, cofactor_fin2_01]
    simp; ring
  · change (planarDistortionEmbed APar a₃ 1 0 * planarDistortionEmbed APar a₃ 2 1 -
        planarDistortionEmbed APar a₃ 1 1 * planarDistortionEmbed APar a₃ 2 0) =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 0 2
    simp
  · change -(planarDistortionEmbed APar a₃ 0 1 * planarDistortionEmbed APar a₃ 2 2) +
        planarDistortionEmbed APar a₃ 0 2 * planarDistortionEmbed APar a₃ 2 1 =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 1 0
    rw [planarDistortionEmbed_10, Matrix.smul_apply, smul_eq_mul, cofactor_fin2_10]
    simp; ring
  · change (planarDistortionEmbed APar a₃ 0 0 * planarDistortionEmbed APar a₃ 2 2 -
        planarDistortionEmbed APar a₃ 0 2 * planarDistortionEmbed APar a₃ 2 0) =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 1 1
    rw [planarDistortionEmbed_11, Matrix.smul_apply, smul_eq_mul, cofactor_fin2_11]
    simp; ring
  · change -(planarDistortionEmbed APar a₃ 0 0 * planarDistortionEmbed APar a₃ 2 1) +
        planarDistortionEmbed APar a₃ 0 1 * planarDistortionEmbed APar a₃ 2 0 =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 1 2
    simp
  · change (planarDistortionEmbed APar a₃ 0 1 * planarDistortionEmbed APar a₃ 1 2 -
        planarDistortionEmbed APar a₃ 0 2 * planarDistortionEmbed APar a₃ 1 1) =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 2 0
    simp
  · change -(planarDistortionEmbed APar a₃ 0 0 * planarDistortionEmbed APar a₃ 1 2) +
        planarDistortionEmbed APar a₃ 0 2 * planarDistortionEmbed APar a₃ 1 0 =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 2 1
    simp
  · change (planarDistortionEmbed APar a₃ 0 0 * planarDistortionEmbed APar a₃ 1 1 -
        planarDistortionEmbed APar a₃ 0 1 * planarDistortionEmbed APar a₃ 1 0) =
      planarDistortionEmbed (a₃ • APar.cofactor) APar.det 2 2
    simp [Matrix.det_fin_two]

/-- Planar 2D–3C cofactor contraction `w : A = 3 (a_3 \det A_\parallel)`. -/
theorem frobeniusInner_cofactor_planarDistortionEmbed (APar : Matrix (Fin 2) (Fin 2) ℝ) (a₃ : ℝ) :
    frobeniusInner (planarDistortionEmbed APar a₃).cofactor (planarDistortionEmbed APar a₃) =
      3 * (a₃ * APar.det) := by
  rw [frobeniusInner_cofactor_self, det_planarDistortionEmbed]

/-- Embedding `(u_1, u_2) ↦ (u_1, u_2, 0)` of a planar two-component vector into `ℝ^3`. -/
def planarVecEmbed (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![u 0, u 1, 0]

/-- Definitional equation for `planarVecEmbed`. -/
theorem planarVecEmbed_def (u : Fin 2 → ℝ) : planarVecEmbed u = ![u 0, u 1, 0] := rfl

@[simp, grind =] theorem planarVecEmbed_0 (u : Fin 2 → ℝ) : planarVecEmbed u 0 = u 0 := rfl
@[simp, grind =] theorem planarVecEmbed_1 (u : Fin 2 → ℝ) : planarVecEmbed u 1 = u 1 := rfl
@[simp, grind =] theorem planarVecEmbed_2 (u : Fin 2 → ℝ) : planarVecEmbed u 2 = 0 := rfl

@[simp]
theorem planarVecEmbed_add (u v : Fin 2 → ℝ) :
    planarVecEmbed (u + v) = planarVecEmbed u + planarVecEmbed v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem planarVecEmbed_smul (c : ℝ) (u : Fin 2 → ℝ) :
    planarVecEmbed (c • u) = c • planarVecEmbed u := by
  ext i; fin_cases i <;> simp

@[simp]
theorem planarVecEmbed_zero : planarVecEmbed 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Ten-component planar 2D–3C reduced GPR state
`U^{\mathrm{2D-3C}} = (m_1, m_2, \mathcal{E}, A_{11}, A_{12}, A_{21}, A_{22}, A_{33}, J_1, J_2)^T`.
-/
@[ext]
structure PlanarReducedGPRState where
  /-- In-plane momentum density `(m_1, m_2) ∈ ℝ^2`. -/
  mPar : Fin 2 → ℝ
  /-- Total energy density `\mathcal{E} ∈ ℝ`. -/
  totalEnergy : ℝ
  /-- In-plane `2 × 2` distortion block `A_\parallel`. -/
  APar : Matrix (Fin 2) (Fin 2) ℝ
  /-- Out-of-plane stretch component `a_3 = A_{33}`. -/
  a₃ : ℝ
  /-- In-plane thermal impulse `(J_1, J_2) ∈ ℝ^2`. -/
  JPar : Fin 2 → ℝ

namespace PlanarReducedGPRState

/-- Zero planar reduced state. -/
instance : Zero PlanarReducedGPRState := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- Componentwise addition on `PlanarReducedGPRState`. -/
instance : Add PlanarReducedGPRState :=
  ⟨fun U V ↦ ⟨U.mPar + V.mPar, U.totalEnergy + V.totalEnergy, U.APar + V.APar,
    U.a₃ + V.a₃, U.JPar + V.JPar⟩⟩

/-- Componentwise negation on `PlanarReducedGPRState`. -/
instance : Neg PlanarReducedGPRState :=
  ⟨fun U ↦ ⟨-U.mPar, -U.totalEnergy, -U.APar, -U.a₃, -U.JPar⟩⟩

/-- Componentwise subtraction on `PlanarReducedGPRState`. -/
instance : Sub PlanarReducedGPRState :=
  ⟨fun U V ↦ ⟨U.mPar - V.mPar, U.totalEnergy - V.totalEnergy, U.APar - V.APar,
    U.a₃ - V.a₃, U.JPar - V.JPar⟩⟩

/-- Natural-number scalar multiplication on `PlanarReducedGPRState`. -/
instance : SMul ℕ PlanarReducedGPRState :=
  ⟨fun n U ↦ ⟨n • U.mPar, n • U.totalEnergy, n • U.APar, n • U.a₃, n • U.JPar⟩⟩

/-- Integer scalar multiplication on `PlanarReducedGPRState`. -/
instance : SMul ℤ PlanarReducedGPRState :=
  ⟨fun z U ↦ ⟨z • U.mPar, z • U.totalEnergy, z • U.APar, z • U.a₃, z • U.JPar⟩⟩

/-- Real scalar multiplication on `PlanarReducedGPRState`. -/
instance : SMul ℝ PlanarReducedGPRState :=
  ⟨fun c U ↦ ⟨c • U.mPar, c * U.totalEnergy, c • U.APar, c * U.a₃, c • U.JPar⟩⟩

@[simp, grind =] theorem zero_mPar : (0 : PlanarReducedGPRState).mPar = 0 := rfl
@[simp, grind =] theorem zero_totalEnergy : (0 : PlanarReducedGPRState).totalEnergy = 0 := rfl
@[simp, grind =] theorem zero_APar : (0 : PlanarReducedGPRState).APar = 0 := rfl
@[simp, grind =] theorem zero_a3 : (0 : PlanarReducedGPRState).a₃ = 0 := rfl
@[simp, grind =] theorem zero_JPar : (0 : PlanarReducedGPRState).JPar = 0 := rfl
@[simp, grind =] theorem add_mPar (U V : PlanarReducedGPRState) :
    (U + V).mPar = U.mPar + V.mPar := rfl
@[simp, grind =] theorem add_totalEnergy (U V : PlanarReducedGPRState) :
    (U + V).totalEnergy = U.totalEnergy + V.totalEnergy := rfl
@[simp, grind =] theorem add_APar (U V : PlanarReducedGPRState) :
    (U + V).APar = U.APar + V.APar := rfl
@[simp, grind =] theorem add_a3 (U V : PlanarReducedGPRState) :
    (U + V).a₃ = U.a₃ + V.a₃ := rfl
@[simp, grind =] theorem add_JPar (U V : PlanarReducedGPRState) :
    (U + V).JPar = U.JPar + V.JPar := rfl
@[simp, grind =] theorem neg_mPar (U : PlanarReducedGPRState) : (-U).mPar = -U.mPar := rfl
@[simp, grind =] theorem neg_totalEnergy (U : PlanarReducedGPRState) :
    (-U).totalEnergy = -U.totalEnergy := rfl
@[simp, grind =] theorem neg_APar (U : PlanarReducedGPRState) : (-U).APar = -U.APar := rfl
@[simp, grind =] theorem neg_a3 (U : PlanarReducedGPRState) : (-U).a₃ = -U.a₃ := rfl
@[simp, grind =] theorem neg_JPar (U : PlanarReducedGPRState) : (-U).JPar = -U.JPar := rfl
@[simp, grind =] theorem sub_mPar (U V : PlanarReducedGPRState) :
    (U - V).mPar = U.mPar - V.mPar := rfl
@[simp, grind =] theorem sub_totalEnergy (U V : PlanarReducedGPRState) :
    (U - V).totalEnergy = U.totalEnergy - V.totalEnergy := rfl
@[simp, grind =] theorem sub_APar (U V : PlanarReducedGPRState) :
    (U - V).APar = U.APar - V.APar := rfl
@[simp, grind =] theorem sub_a3 (U V : PlanarReducedGPRState) :
    (U - V).a₃ = U.a₃ - V.a₃ := rfl
@[simp, grind =] theorem sub_JPar (U V : PlanarReducedGPRState) :
    (U - V).JPar = U.JPar - V.JPar := rfl
@[simp, grind =] theorem smul_mPar (c : ℝ) (U : PlanarReducedGPRState) :
    (c • U).mPar = c • U.mPar := rfl
@[simp, grind =] theorem smul_totalEnergy (c : ℝ) (U : PlanarReducedGPRState) :
    (c • U).totalEnergy = c * U.totalEnergy := rfl
@[simp, grind =] theorem smul_APar (c : ℝ) (U : PlanarReducedGPRState) :
    (c • U).APar = c • U.APar := rfl
@[simp, grind =] theorem smul_a3 (c : ℝ) (U : PlanarReducedGPRState) :
    (c • U).a₃ = c * U.a₃ := rfl
@[simp, grind =] theorem smul_JPar (c : ℝ) (U : PlanarReducedGPRState) :
    (c • U).JPar = c • U.JPar := rfl
@[simp, grind =] theorem nsmul_mPar (n : ℕ) (U : PlanarReducedGPRState) :
    (n • U).mPar = n • U.mPar := rfl
@[simp, grind =] theorem nsmul_totalEnergy (n : ℕ) (U : PlanarReducedGPRState) :
    (n • U).totalEnergy = n • U.totalEnergy := rfl
@[simp, grind =] theorem nsmul_APar (n : ℕ) (U : PlanarReducedGPRState) :
    (n • U).APar = n • U.APar := rfl
@[simp, grind =] theorem nsmul_a3 (n : ℕ) (U : PlanarReducedGPRState) :
    (n • U).a₃ = n • U.a₃ := rfl
@[simp, grind =] theorem nsmul_JPar (n : ℕ) (U : PlanarReducedGPRState) :
    (n • U).JPar = n • U.JPar := rfl
@[simp, grind =] theorem zsmul_mPar (z : ℤ) (U : PlanarReducedGPRState) :
    (z • U).mPar = z • U.mPar := rfl
@[simp, grind =] theorem zsmul_totalEnergy (z : ℤ) (U : PlanarReducedGPRState) :
    (z • U).totalEnergy = z • U.totalEnergy := rfl
@[simp, grind =] theorem zsmul_APar (z : ℤ) (U : PlanarReducedGPRState) :
    (z • U).APar = z • U.APar := rfl
@[simp, grind =] theorem zsmul_a3 (z : ℤ) (U : PlanarReducedGPRState) :
    (z • U).a₃ = z • U.a₃ := rfl
@[simp, grind =] theorem zsmul_JPar (z : ℤ) (U : PlanarReducedGPRState) :
    (z • U).JPar = z • U.JPar := rfl

/-- Abelian group structure on `PlanarReducedGPRState`. -/
instance : AddCommGroup PlanarReducedGPRState where
  add_assoc U V W := by ext <;> simp [add_assoc]
  zero_add U := by ext <;> simp
  add_zero U := by ext <;> simp
  nsmul n U := n • U
  nsmul_zero U := by ext <;> simp
  nsmul_succ n U := by
    ext <;> simp only [add_mPar, add_totalEnergy, add_APar, add_a3, add_JPar,
      nsmul_mPar, nsmul_totalEnergy, nsmul_APar, nsmul_a3, nsmul_JPar, add_nsmul, one_nsmul]
  zsmul z U := z • U
  zsmul_zero' U := by ext <;> simp
  zsmul_succ' n U := by
    ext <;> simp only [add_mPar, add_totalEnergy, add_APar, add_a3, add_JPar, zsmul_mPar,
      zsmul_totalEnergy, zsmul_APar, zsmul_a3, zsmul_JPar, Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n U := by
    ext <;> simp only [neg_mPar, neg_totalEnergy, neg_APar, neg_a3, neg_JPar, zsmul_mPar,
      zsmul_totalEnergy, zsmul_APar, zsmul_a3, zsmul_JPar, Int.negSucc_eq, neg_zsmul,
      Nat.cast_succ, add_zsmul, one_zsmul]
  neg_add_cancel U := by ext <;> simp
  sub_eq_add_neg U V := by ext <;> simp [sub_eq_add_neg]
  add_comm U V := by ext <;> simp [add_comm]

/-- Real vector space structure on `PlanarReducedGPRState`. -/
instance : Module ℝ PlanarReducedGPRState where
  one_smul U := by ext <;> simp
  mul_smul a b U := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a U V := by ext <;> simp [mul_add]
  add_smul a b U := by ext <;> simp [add_mul]
  zero_smul U := by ext <;> simp

/-- Linear block-diagonal embedding `PlanarReducedGPRState →ₗ[ℝ] ReducedGPRState` into the full
three-dimensional reduced GPR state space. -/
def toReduced : PlanarReducedGPRState →ₗ[ℝ] ReducedGPRState where
  toFun U :=
    { Y := ⟨planarVecEmbed U.mPar, U.totalEnergy⟩
      A := planarDistortionEmbed U.APar U.a₃
      J := planarVecEmbed U.JPar }
  map_add' U V := by ext <;> simp [planarVecEmbed_add, planarDistortionEmbed_add]
  map_smul' c U := by ext <;> simp [planarVecEmbed_smul, planarDistortionEmbed_smul]

@[simp, grind =] theorem toReduced_A (U : PlanarReducedGPRState) :
    (toReduced U).A = planarDistortionEmbed U.APar U.a₃ := rfl
@[simp, grind =] theorem toReduced_m (U : PlanarReducedGPRState) :
    (toReduced U).Y.m = planarVecEmbed U.mPar := rfl
@[simp, grind =] theorem toReduced_totalEnergy (U : PlanarReducedGPRState) :
    (toReduced U).Y.totalEnergy = U.totalEnergy := rfl
@[simp, grind =] theorem toReduced_J (U : PlanarReducedGPRState) :
    (toReduced U).J = planarVecEmbed U.JPar := rfl

/-- Injectivity of the planar 2D–3C embedding `PlanarReducedGPRState.toReduced`. -/
theorem toReduced_injective : Function.Injective toReduced := by
  intro U V h
  have hm := congrArg (fun W ↦ W.Y.m) h
  have hE := congrArg (fun W ↦ W.Y.totalEnergy) h
  have hA := congrArg (fun W ↦ W.A) h
  have hJ := congrArg (fun W ↦ W.J) h
  ext i j
  · fin_cases i <;> [exact congrFun hm 0; exact congrFun hm 1]
  · exact hE
  · fin_cases i <;> fin_cases j
    · exact congrArg (fun M ↦ M 0 0) hA
    · exact congrArg (fun M ↦ M 0 1) hA
    · exact congrArg (fun M ↦ M 1 0) hA
    · exact congrArg (fun M ↦ M 1 1) hA
  · exact congrArg (fun M ↦ M 2 2) hA
  · fin_cases i <;> [exact congrFun hJ 0; exact congrFun hJ 1]

/-- Under the planar 2D–3C embedding, the recovered determinant is `a₃ * \det A_\parallel`. -/
theorem recoveredDet_toReduced (U : PlanarReducedGPRState) :
    recoveredDet (toReduced U) = U.a₃ * U.APar.det :=
  det_planarDistortionEmbed U.APar U.a₃

end PlanarReducedGPRState

/-- Under the planar 2D–3C restrictions `A(t, y) = \mathrm{diag}(A_\parallel(t, y), a_3(t, y))`,
`v_3 = 0`, and `∂_z a_3 = 0`, the `(3, 3)` component of the full 3D distortion PDE reduces to pure
advection with relaxation `∂_t a_3 + v_1 ∂_x a_3 + v_2 ∂_y a_3 = S_{A,33}`. -/
theorem planar_A33_evolution {APar : ℝ → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {a₃ : ℝ → (Fin 3 → ℝ) → ℝ} {vPar : ℝ → (Fin 3 → ℝ) → (Fin 2 → ℝ)}
    {SA : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hpde : DistortionPDEAt (fun τ y ↦ planarDistortionEmbed (APar τ y) (a₃ τ y))
      (fun τ y ↦ planarVecEmbed (vPar τ y)) SA t x) :
    deriv (fun τ ↦ a₃ τ x) t +
      vPar t x 0 * partialSpace 0 (fun y ↦ a₃ t y) x +
      vPar t x 1 * partialSpace 1 (fun y ↦ a₃ t y) x = SA 2 2 := by
  have h22 := hpde.2.2.2 2 2
  have hflux0 : partialSpace 2 (fun y ↦ ∑ m : Fin 3,
      planarDistortionEmbed (APar t y) (a₃ t y) 2 m * planarVecEmbed (vPar t y) m) x = 0 := by
    have hzero : (fun ξ ↦ ∑ m : Fin 3,
        planarDistortionEmbed (APar t (Function.update x 2 ξ))
          (a₃ t (Function.update x 2 ξ)) 2 m *
          planarVecEmbed (vPar t (Function.update x 2 ξ)) m) = fun _ ↦ 0 := by
      ext ξ
      simp [Fin.sum_univ_three]
    change deriv (fun ξ ↦ ∑ m : Fin 3,
        planarDistortionEmbed (APar t (Function.update x 2 ξ))
          (a₃ t (Function.update x 2 ξ)) 2 m *
          planarVecEmbed (vPar t (Function.update x 2 ξ)) m) (x 2) = 0
    rw [hzero, deriv_const]
  have hm0 : partialSpace 2 (fun y ↦ planarDistortionEmbed (APar t y) (a₃ t y) 2 0) x = 0 := by
    simp [partialSpace]
  have hm1 : partialSpace 2 (fun y ↦ planarDistortionEmbed (APar t y) (a₃ t y) 2 1) x = 0 := by
    simp [partialSpace]
  rw [hflux0, Fin.sum_univ_three] at h22
  simp only [planarDistortionEmbed_22, planarVecEmbed_0, planarVecEmbed_1, planarVecEmbed_2,
    hm0, hm1, sub_zero, sub_self, mul_zero, add_zero] at h22
  linarith

end Planar2D3C

end Papers.arxiv_2610_34755
