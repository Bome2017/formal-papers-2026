module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Gryazin, Ron Gonzales, Xiaoye Sherry
   Li, "High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and
   Eigenvector-Based Preconditioning", arXiv:2602.07711, https://arxiv.org/abs/2602.07711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07711.Discretization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Analytical 3D Test Problem, Error Metrics, and Single-Inclusion Scattering Setup

This module formalizes the analytical constructions and error metrics of Section 5 of
`arXiv:2602.07711` under standard Lean axioms:
- The 3D separable analytic test solution $u(x,y,z) = \phi(x)\phi(y)\phi(z)$ with
  $\phi(x) = e^{i k_0 (x - a)} + e^{-i k_0 (x - b)} - 2$ (lines 584–592), proving that it
  satisfies the exact Sommerfeld boundary condition $\partial_n u - i k_0 u = 0$ on all six faces
  of $[a, b]^3$ and computing its closed-form Helmholtz source term
  $f = \nabla^2 u + k_0^2 u$.
- The five relative/absolute $\ell^2$ and $\ell^\infty$ residual and error metrics
  (`rel-res`, `relmax-res`, `L_2-err`, `max-err`, `relmax-err`; lines 594–601).
- The spherical inclusion wavenumber profile $k^2(\mathbf{x})$, source term
  $f = -(k^2 - k_0^2) u_0$, boundary background property $k^2|_{\partial \Omega} = k_0^2$, and
  staggered grid coordinates (lines 778–791).

## Main declarations

- `separableWave1D`, `separableWave3D`
- `separableWave1D_sommerfeld_left`, `separableWave1D_sommerfeld_right`,
  `separableWave3D_sommerfeld_bc_all_faces`, `separableWave3D_helmholtz_pde`
- `relRes`, `relMaxRes`, `relL2Err`, `maxErr`, `relMaxErr`
- `inclusionWavenumberSq`, `incidentPlaneWave`, `inclusionSourceTerm`,
  `inclusionWavenumberSq_eq_background_of_z_le_half`, `staggeredGrid3D`

## Source correspondence

- `LinAlgebra_2025_Revised_UNmarked.tex`:
  - Section 5.1 (lines 584–592): `separableWave1D`, `separableWave3D`,
    `separableWave3D_sommerfeld_bc_all_faces`, `separableWave3D_helmholtz_pde`.
  - Section 5.1 (lines 594–601): `relRes`, `relMaxRes`, `relL2Err`, `maxErr`, `relMaxErr`.
  - Section 5.1.4, Eq. and lines 778–791: `inclusionWavenumberSq`,
    `incidentPlaneWave`, `inclusionSourceTerm`, `inclusionWavenumberSq_eq_background_of_z_le_half`,
    `staggeredGrid3D`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07711

open scoped Matrix

/-- One-dimensional factor $\phi(x) = e^{i k_0 (x - a)} + e^{-i k_0 (x - b)} - 2$ of the
separable 3D test solution (line 590). -/
def separableWave1D (k₀ a b x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k₀ : ℂ) * ((x : ℂ) - (a : ℂ))) +
    Complex.exp (-Complex.I * (k₀ : ℂ) * ((x : ℂ) - (b : ℂ))) - 2

/-- Separable three-dimensional analytic test solution $u(x,y,z) = \phi(x)\phi(y)\phi(z)$
(line 586). -/
def separableWave3D (k₀ a b x y z : ℝ) : ℂ :=
  separableWave1D k₀ a b x * separableWave1D k₀ a b y * separableWave1D k₀ a b z

private lemma hasDerivAt_ofReal_id (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  rw [hasDerivAt_iff_tendsto]
  have hzero :
      (fun y : ℝ ↦ ‖y - x‖⁻¹ * ‖((y : ℂ) - (x : ℂ)) - (y - x) • (1 : ℂ)‖) = fun _ ↦ 0 := by
    ext y
    have hsub : ((y : ℂ) - (x : ℂ)) - (y - x) • (1 : ℂ) = 0 := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hsub, norm_zero, mul_zero]
  rw [hzero]
  exact tendsto_const_nhds

/-- First derivative of $\phi(x)$: $\phi'(x) = i k_0 (e^{i k_0 (x - a)} - e^{-i k_0 (x - b)})$. -/
theorem hasDerivAt_separableWave1D (k₀ a b x : ℝ) :
    HasDerivAt (separableWave1D k₀ a b)
      (Complex.I * (k₀ : ℂ) *
        (Complex.exp (Complex.I * (k₀ : ℂ) * ((x : ℂ) - (a : ℂ))) -
          Complex.exp (-Complex.I * (k₀ : ℂ) * ((x : ℂ) - (b : ℂ))))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k₀ : ℂ) * ((t : ℂ) - (a : ℂ)))
      (Complex.I * (k₀ : ℂ)) x := by
    simpa using ((hasDerivAt_ofReal_id x).sub_const (a : ℂ)).const_mul (Complex.I * (k₀ : ℂ))
  have h2 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (k₀ : ℂ) * ((t : ℂ) - (b : ℂ)))
      (-Complex.I * (k₀ : ℂ)) x := by
    simpa using ((hasDerivAt_ofReal_id x).sub_const (b : ℂ)).const_mul (-Complex.I * (k₀ : ℂ))
  have he1 := (Complex.hasDerivAt_exp _).comp x h1
  have he2 := (Complex.hasDerivAt_exp _).comp x h2
  have hsum := (he1.add he2).sub_const (2 : ℂ)
  convert hsum using 1
  · ext t; simp [separableWave1D]
  · ring

/-- Second derivative of $\phi(x)$:
$\phi''(x) = -k_0^2 (e^{i k_0 (x - a)} + e^{-i k_0 (x - b)})$. -/
theorem hasDerivAt_deriv_separableWave1D (k₀ a b x : ℝ) :
    HasDerivAt (deriv (separableWave1D k₀ a b))
      (-((k₀ : ℂ) ^ 2) *
        (Complex.exp (Complex.I * (k₀ : ℂ) * ((x : ℂ) - (a : ℂ))) +
          Complex.exp (-Complex.I * (k₀ : ℂ) * ((x : ℂ) - (b : ℂ))))) x := by
  have hderiv_eq : deriv (separableWave1D k₀ a b) = fun t : ℝ ↦
      Complex.I * (k₀ : ℂ) *
        (Complex.exp (Complex.I * (k₀ : ℂ) * ((t : ℂ) - (a : ℂ))) -
          Complex.exp (-Complex.I * (k₀ : ℂ) * ((t : ℂ) - (b : ℂ)))) := by
    ext t
    exact (hasDerivAt_separableWave1D k₀ a b t).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k₀ : ℂ) * ((t : ℂ) - (a : ℂ)))
      (Complex.I * (k₀ : ℂ)) x := by
    simpa using ((hasDerivAt_ofReal_id x).sub_const (a : ℂ)).const_mul (Complex.I * (k₀ : ℂ))
  have h2 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (k₀ : ℂ) * ((t : ℂ) - (b : ℂ)))
      (-Complex.I * (k₀ : ℂ)) x := by
    simpa using ((hasDerivAt_ofReal_id x).sub_const (b : ℂ)).const_mul (-Complex.I * (k₀ : ℂ))
  have he1 := (Complex.hasDerivAt_exp _).comp x h1
  have he2 := (Complex.hasDerivAt_exp _).comp x h2
  have hfull := (he1.sub he2).const_mul (Complex.I * (k₀ : ℂ))
  convert hfull using 1
  · ext t; simp
  · have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -((k₀ : ℂ) ^ 2) *
          (Complex.exp (Complex.I * (k₀ : ℂ) * ((x : ℂ) - (a : ℂ))) +
            Complex.exp (-Complex.I * (k₀ : ℂ) * ((x : ℂ) - (b : ℂ))))
        = (Complex.I * Complex.I) * (k₀ : ℂ) ^ 2 *
            (Complex.exp (Complex.I * (k₀ : ℂ) * ((x : ℂ) - (a : ℂ))) +
              Complex.exp (-Complex.I * (k₀ : ℂ) * ((x : ℂ) - (b : ℂ)))) := by rw [hI2]; ring
      _ = Complex.I * (k₀ : ℂ) *
            (Complex.exp (Complex.I * (k₀ : ℂ) * ((x : ℂ) - (a : ℂ))) * (Complex.I * (k₀ : ℂ)) -
              Complex.exp (-Complex.I * (k₀ : ℂ) * ((x : ℂ) - (b : ℂ))) *
                (-Complex.I * (k₀ : ℂ))) := by ring

/-- One-dimensional Helmholtz ODE identity $\phi''(x) + k_0^2 \phi(x) = -2 k_0^2$. -/
theorem secondDeriv_add_sq_mul_separableWave1D (k₀ a b x : ℝ) :
    deriv (deriv (separableWave1D k₀ a b)) x + ((k₀ : ℂ) ^ 2) * separableWave1D k₀ a b x =
      -2 * (k₀ : ℂ) ^ 2 := by
  rw [(hasDerivAt_deriv_separableWave1D k₀ a b x).deriv]
  simp only [separableWave1D]
  ring

/-- Left-endpoint Sommerfeld boundary condition $-\phi'(a) - i k_0 \phi(a) = 0$. -/
theorem separableWave1D_sommerfeld_left (k₀ a b : ℝ) :
    -deriv (separableWave1D k₀ a b) a - Complex.I * (k₀ : ℂ) * separableWave1D k₀ a b a = 0 := by
  rw [(hasDerivAt_separableWave1D k₀ a b a).deriv]
  simp only [separableWave1D, sub_self, mul_zero, Complex.exp_zero]
  ring

/-- Right-endpoint Sommerfeld boundary condition $\phi'(b) - i k_0 \phi(b) = 0$. -/
theorem separableWave1D_sommerfeld_right (k₀ a b : ℝ) :
    deriv (separableWave1D k₀ a b) b - Complex.I * (k₀ : ℂ) * separableWave1D k₀ a b b = 0 := by
  rw [(hasDerivAt_separableWave1D k₀ a b b).deriv]
  simp only [separableWave1D, sub_self, mul_zero, Complex.exp_zero]
  ring

/-- **Exact Sommerfeld radiation boundary conditions on all six faces**:
$u(x,y,z) = \phi(x)\phi(y)\phi(z)$ satisfies $\partial_n u - i k_0 u = 0$ on $x = a$, $x = b$,
$y = a$, $y = b$, $z = a$, and $z = b$. -/
theorem separableWave3D_sommerfeld_bc_all_faces (k₀ a b x y z : ℝ) :
    (-deriv (fun t ↦ separableWave3D k₀ a b t y z) a -
        Complex.I * (k₀ : ℂ) * separableWave3D k₀ a b a y z = 0) ∧
    (deriv (fun t ↦ separableWave3D k₀ a b t y z) b -
        Complex.I * (k₀ : ℂ) * separableWave3D k₀ a b b y z = 0) ∧
    (-deriv (fun t ↦ separableWave3D k₀ a b x t z) a -
        Complex.I * (k₀ : ℂ) * separableWave3D k₀ a b x a z = 0) ∧
    (deriv (fun t ↦ separableWave3D k₀ a b x t z) b -
        Complex.I * (k₀ : ℂ) * separableWave3D k₀ a b x b z = 0) ∧
    (-deriv (fun t ↦ separableWave3D k₀ a b x y t) a -
        Complex.I * (k₀ : ℂ) * separableWave3D k₀ a b x y a = 0) ∧
    (deriv (fun t ↦ separableWave3D k₀ a b x y t) b -
        Complex.I * (k₀ : ℂ) * separableWave3D k₀ a b x y b = 0) := by
  have hx : ∀ t : ℝ, deriv (fun s ↦ separableWave3D k₀ a b s y z) t =
      deriv (separableWave1D k₀ a b) t *
        (separableWave1D k₀ a b y * separableWave1D k₀ a b z) := by
    intro t
    have hfun : (fun s ↦ separableWave3D k₀ a b s y z) =
        fun s ↦ separableWave1D k₀ a b s *
          (separableWave1D k₀ a b y * separableWave1D k₀ a b z) := by
      ext s; simp only [separableWave3D]; ring
    rw [hfun, ((hasDerivAt_separableWave1D k₀ a b t).mul_const _).deriv,
      (hasDerivAt_separableWave1D k₀ a b t).deriv]
  have hy : ∀ t : ℝ, deriv (fun s ↦ separableWave3D k₀ a b x s z) t =
      deriv (separableWave1D k₀ a b) t *
        (separableWave1D k₀ a b x * separableWave1D k₀ a b z) := by
    intro t
    have hfun : (fun s ↦ separableWave3D k₀ a b x s z) =
        fun s ↦ separableWave1D k₀ a b s *
          (separableWave1D k₀ a b x * separableWave1D k₀ a b z) := by
      ext s; simp only [separableWave3D]; ring
    rw [hfun, ((hasDerivAt_separableWave1D k₀ a b t).mul_const _).deriv,
      (hasDerivAt_separableWave1D k₀ a b t).deriv]
  have hz : ∀ t : ℝ, deriv (fun s ↦ separableWave3D k₀ a b x y s) t =
      deriv (separableWave1D k₀ a b) t *
        (separableWave1D k₀ a b x * separableWave1D k₀ a b y) := by
    intro t
    have hfun : (fun s ↦ separableWave3D k₀ a b x y s) =
        fun s ↦ separableWave1D k₀ a b s *
          (separableWave1D k₀ a b x * separableWave1D k₀ a b y) := by
      ext s; simp only [separableWave3D]; ring
    rw [hfun, ((hasDerivAt_separableWave1D k₀ a b t).mul_const _).deriv,
      (hasDerivAt_separableWave1D k₀ a b t).deriv]
  have hl := separableWave1D_sommerfeld_left k₀ a b
  have hr := separableWave1D_sommerfeld_right k₀ a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx a]; simp only [separableWave3D]; linear_combination
      (separableWave1D k₀ a b y * separableWave1D k₀ a b z) * hl
  · rw [hx b]; simp only [separableWave3D]; linear_combination
      (separableWave1D k₀ a b y * separableWave1D k₀ a b z) * hr
  · rw [hy a]; simp only [separableWave3D]; linear_combination
      (separableWave1D k₀ a b x * separableWave1D k₀ a b z) * hl
  · rw [hy b]; simp only [separableWave3D]; linear_combination
      (separableWave1D k₀ a b x * separableWave1D k₀ a b z) * hr
  · rw [hz a]; simp only [separableWave3D]; linear_combination
      (separableWave1D k₀ a b x * separableWave1D k₀ a b y) * hl
  · rw [hz b]; simp only [separableWave3D]; linear_combination
      (separableWave1D k₀ a b x * separableWave1D k₀ a b y) * hr

/-- **Closed-form Helmholtz PDE identity for the 3D test solution**:
$\nabla^2 u + k_0^2 u = -2 k_0^2 (\phi(y)\phi(z) + \phi(x)\phi(z) + \phi(x)\phi(y) +
\phi(x)\phi(y)\phi(z))$. -/
theorem separableWave3D_helmholtz_pde (k₀ a b x y z : ℝ) :
    let uxx := deriv (deriv (fun s ↦ separableWave3D k₀ a b s y z)) x
    let uyy := deriv (deriv (fun s ↦ separableWave3D k₀ a b x s z)) y
    let uzz := deriv (deriv (fun s ↦ separableWave3D k₀ a b x y s)) z
    uxx + uyy + uzz + ((k₀ : ℂ) ^ 2) * separableWave3D k₀ a b x y z =
      -2 * (k₀ : ℂ) ^ 2 *
        (separableWave1D k₀ a b y * separableWave1D k₀ a b z +
          separableWave1D k₀ a b x * separableWave1D k₀ a b z +
          separableWave1D k₀ a b x * separableWave1D k₀ a b y +
          separableWave3D k₀ a b x y z) := by
  intro uxx uyy uzz
  have huxx : uxx = deriv (deriv (separableWave1D k₀ a b)) x *
      (separableWave1D k₀ a b y * separableWave1D k₀ a b z) := by
    dsimp [uxx]
    have h1 : deriv (fun s ↦ separableWave3D k₀ a b s y z) =
        fun t ↦ deriv (separableWave1D k₀ a b) t *
          (separableWave1D k₀ a b y * separableWave1D k₀ a b z) := by
      ext t
      have hfun : (fun s ↦ separableWave3D k₀ a b s y z) =
          fun s ↦ separableWave1D k₀ a b s *
            (separableWave1D k₀ a b y * separableWave1D k₀ a b z) := by
        ext s; simp only [separableWave3D]; ring
      rw [hfun, ((hasDerivAt_separableWave1D k₀ a b t).mul_const _).deriv,
        (hasDerivAt_separableWave1D k₀ a b t).deriv]
    rw [h1, ((hasDerivAt_deriv_separableWave1D k₀ a b x).mul_const _).deriv,
      (hasDerivAt_deriv_separableWave1D k₀ a b x).deriv]
  have huyy : uyy = deriv (deriv (separableWave1D k₀ a b)) y *
      (separableWave1D k₀ a b x * separableWave1D k₀ a b z) := by
    dsimp [uyy]
    have h1 : deriv (fun s ↦ separableWave3D k₀ a b x s z) =
        fun t ↦ deriv (separableWave1D k₀ a b) t *
          (separableWave1D k₀ a b x * separableWave1D k₀ a b z) := by
      ext t
      have hfun : (fun s ↦ separableWave3D k₀ a b x s z) =
          fun s ↦ separableWave1D k₀ a b s *
            (separableWave1D k₀ a b x * separableWave1D k₀ a b z) := by
        ext s; simp only [separableWave3D]; ring
      rw [hfun, ((hasDerivAt_separableWave1D k₀ a b t).mul_const _).deriv,
        (hasDerivAt_separableWave1D k₀ a b t).deriv]
    rw [h1, ((hasDerivAt_deriv_separableWave1D k₀ a b y).mul_const _).deriv,
      (hasDerivAt_deriv_separableWave1D k₀ a b y).deriv]
  have huzz : uzz = deriv (deriv (separableWave1D k₀ a b)) z *
      (separableWave1D k₀ a b x * separableWave1D k₀ a b y) := by
    dsimp [uzz]
    have h1 : deriv (fun s ↦ separableWave3D k₀ a b x y s) =
        fun t ↦ deriv (separableWave1D k₀ a b) t *
          (separableWave1D k₀ a b x * separableWave1D k₀ a b y) := by
      ext t
      have hfun : (fun s ↦ separableWave3D k₀ a b x y s) =
          fun s ↦ separableWave1D k₀ a b s *
            (separableWave1D k₀ a b x * separableWave1D k₀ a b y) := by
        ext s; simp only [separableWave3D]; ring
      rw [hfun, ((hasDerivAt_separableWave1D k₀ a b t).mul_const _).deriv,
        (hasDerivAt_separableWave1D k₀ a b t).deriv]
    rw [h1, ((hasDerivAt_deriv_separableWave1D k₀ a b z).mul_const _).deriv,
      (hasDerivAt_deriv_separableWave1D k₀ a b z).deriv]
  have hox := secondDeriv_add_sq_mul_separableWave1D k₀ a b x
  have hoy := secondDeriv_add_sq_mul_separableWave1D k₀ a b y
  have hoz := secondDeriv_add_sq_mul_separableWave1D k₀ a b z
  rw [huxx, huyy, huzz]
  simp only [separableWave3D]
  linear_combination
    (separableWave1D k₀ a b y * separableWave1D k₀ a b z) * hox +
    (separableWave1D k₀ a b x * separableWave1D k₀ a b z) * hoy +
    (separableWave1D k₀ a b x * separableWave1D k₀ a b y) * hoz

/-- Relative $\ell^2$ residual `rel-res` $= \|A U - F\|_2 / \|A U^0 - F\|_2$ (line 596). -/
def relRes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (F U₀ U : EuclideanSpace ℂ ι) : ℝ :=
  ‖A.toEuclideanLin U - F‖ / ‖A.toEuclideanLin U₀ - F‖

/-- Relative maximum residual `relmax-res` $= \|A U - F\|_\infty / \|A U^0 - F\|_\infty$
(line 597). -/
def relMaxRes {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (F U₀ U : PiLp ⊤ (fun _ : ι ↦ ℂ)) : ℝ :=
  ‖WithLp.toLp ⊤ (A *ᵥ WithLp.ofLp U) - F‖ /
    ‖WithLp.toLp ⊤ (A *ᵥ WithLp.ofLp U₀) - F‖

/-- Relative $\ell^2$ error `L_2-err` $= \|u - U\|_2 / \|u\|_2$ (line 598). -/
def relL2Err {ι : Type*} [Fintype ι]
    (u U : EuclideanSpace ℂ ι) : ℝ :=
  ‖u - U‖ / ‖u‖

/-- Maximum absolute error `max-err` $= \|u - U\|_\infty$ (line 599). -/
def maxErr {ι : Type*} [Fintype ι]
    (u U : PiLp ⊤ (fun _ : ι ↦ ℂ)) : ℝ :=
  ‖u - U‖

/-- Relative maximum error `relmax-err` $= \|u - U\|_\infty / \|u\|_\infty$ (line 600). -/
def relMaxErr {ι : Type*} [Fintype ι]
    (u U : PiLp ⊤ (fun _ : ι ↦ ℂ)) : ℝ :=
  ‖u - U‖ / ‖u‖

/-- If $A U = F$, then `relRes A F U₀ U = 0`. -/
theorem relRes_eq_zero_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (F U₀ U : EuclideanSpace ℂ ι) (h : A.toEuclideanLin U = F) :
    relRes A F U₀ U = 0 := by
  simp [relRes, h]

/-- Nonnegativity of all five error and residual metrics. -/
theorem error_metrics_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (F2 U₀2 U2 : EuclideanSpace ℂ ι)
    (FInf U₀Inf UInf uInf : PiLp ⊤ (fun _ : ι ↦ ℂ)) :
    0 ≤ relRes A F2 U₀2 U2 ∧
      0 ≤ relMaxRes A FInf U₀Inf UInf ∧
      0 ≤ relL2Err U₀2 U2 ∧
      0 ≤ maxErr uInf UInf ∧
      0 ≤ relMaxErr uInf UInf := by
  refine ⟨by dsimp [relRes]; positivity, by dsimp [relMaxRes]; positivity,
    by dsimp [relL2Err]; positivity, by dsimp [maxErr]; positivity,
    by dsimp [relMaxErr]; positivity⟩

/-- Spherical inclusion wavenumber squared $k^2(x,y,z)$ (`\label{Inc_cf}`, lines 780–786):
$1050 + 2.26 i$ inside the ball of radius $r_1 = 0.1$ centered at $(0.5, 0.5, 0.7)$, and
background value $439.2$ outside. -/
def inclusionWavenumberSq (x y z : ℝ) : ℂ :=
  if (x - 0.5) ^ 2 + (y - 0.5) ^ 2 + (z - 0.7) ^ 2 ≤ (0.1 : ℝ) ^ 2 then
    1050 + 2.26 * Complex.I
  else
    439.2

/-- Incident plane wave $u_0(z) = e^{i k_0 z}$ (line 788). -/
def incidentPlaneWave (k₀ z : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k₀ : ℂ) * (z : ℂ))

/-- Scattering source term $f(x,y,z) = -(k^2(x,y,z) - k_0^2) u_0(z)$ (line 788). -/
def inclusionSourceTerm (k₀ x y z : ℝ) : ℂ :=
  -(inclusionWavenumberSq x y z - ((k₀ ^ 2 : ℝ) : ℂ)) * incidentPlaneWave k₀ z

/-- **Subdomain localization of the inclusion**: for
$z \le 0.5$ (in particular on the lower half $\Omega \cap \{z \le 0.5\}$ and on the boundary
$\partial [0,1]^3$), $(x - 0.5)^2 + (y - 0.5)^2 + (z - 0.7)^2 \ge 0.04 > 0.01 = r_1^2$, so
$k^2(x,y,z) = 439.2$ and $f(x,y,z) = 0$ when $k_0^2 = 439.2$. -/
theorem inclusionWavenumberSq_eq_background_of_z_le_half {x y z : ℝ} (hz : z ≤ 0.5) :
    inclusionWavenumberSq x y z = 439.2 ∧
      (∀ k₀ : ℝ, k₀ ^ 2 = 439.2 → inclusionSourceTerm k₀ x y z = 0) := by
  have hgt : (0.1 : ℝ) ^ 2 < (x - 0.5) ^ 2 + (y - 0.5) ^ 2 + (z - 0.7) ^ 2 := by
    have hx : 0 ≤ (x - 0.5) ^ 2 := sq_nonneg _
    have hy : 0 ≤ (y - 0.5) ^ 2 := sq_nonneg _
    have hzsq : (0.2 : ℝ) ^ 2 ≤ (z - 0.7) ^ 2 := by nlinarith
    nlinarith
  have hk : inclusionWavenumberSq x y z = 439.2 := by
    simp [inclusionWavenumberSq, not_le.mpr hgt]
  refine ⟨hk, fun k₀ hk₀ ↦ ?_⟩
  simp [inclusionSourceTerm, hk, hk₀]

/-- Staggered grid on $[0, 1]^3$ with step $h_\nu = 1 / N_\nu$ and cell-centered coordinates
$\nu_j = h_\nu / 2 + j h_\nu$ for $j = 0, \dots, N_\nu - 1$ (line 790). -/
def staggeredGrid3D (N_x N_y N_z : ℕ) (hNx : 2 ≤ N_x) (hNy : 2 ≤ N_y) (hNz : 2 ≤ N_z) :
    Grid3D where
  lxL := (1 : ℝ) / (2 * (N_x : ℝ))
  lxR := 1 - (1 : ℝ) / (2 * (N_x : ℝ))
  lyL := (1 : ℝ) / (2 * (N_y : ℝ))
  lyR := 1 - (1 : ℝ) / (2 * (N_y : ℝ))
  lzL := (1 : ℝ) / (2 * (N_z : ℝ))
  lzR := 1 - (1 : ℝ) / (2 * (N_z : ℝ))
  nx := N_x
  ny := N_y
  nz := N_z
  hnx := hNx
  hny := hNy
  hnz := hNz
  hlx := by
    have hNxR : (2 : ℝ) ≤ N_x := by exact_mod_cast hNx
    rw [lt_sub_iff_add_lt]
    have hsum : (1 : ℝ) / (2 * (N_x : ℝ)) + (1 : ℝ) / (2 * (N_x : ℝ)) = 1 / (N_x : ℝ) := by ring
    rw [hsum, div_lt_one (by positivity)]
    linarith
  hly := by
    have hNyR : (2 : ℝ) ≤ N_y := by exact_mod_cast hNy
    rw [lt_sub_iff_add_lt]
    have hsum : (1 : ℝ) / (2 * (N_y : ℝ)) + (1 : ℝ) / (2 * (N_y : ℝ)) = 1 / (N_y : ℝ) := by ring
    rw [hsum, div_lt_one (by positivity)]
    linarith
  hlz := by
    have hNzR : (2 : ℝ) ≤ N_z := by exact_mod_cast hNz
    rw [lt_sub_iff_add_lt]
    have hsum : (1 : ℝ) / (2 * (N_z : ℝ)) + (1 : ℝ) / (2 * (N_z : ℝ)) = 1 / (N_z : ℝ) := by ring
    rw [hsum, div_lt_one (by positivity)]
    linarith

/-- For $N_x \ge 2$, the $x$-step of `staggeredGrid3D` equals $1 / N_x$ and the $i$-th coordinate
equals $h_x / 2 + i h_x$. -/
theorem staggeredGrid3D_hx_and_coordX {N_x N_y N_z : ℕ}
    (hNx : 2 ≤ N_x) (hNy : 2 ≤ N_y) (hNz : 2 ≤ N_z) (i : Fin N_x) :
    let G := staggeredGrid3D N_x N_y N_z hNx hNy hNz
    G.hx = 1 / (N_x : ℝ) ∧ G.coordX i = (1 / (N_x : ℝ)) / 2 + (i.1 : ℝ) * (1 / (N_x : ℝ)) := by
  intro G
  have hNx_ne : (N_x : ℝ) ≠ 0 := by positivity
  have hNx1_ne : (N_x : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N_x := by exact_mod_cast hNx
    linarith
  have hhx : G.hx = 1 / (N_x : ℝ) := by
    rw [Grid3D.hx_def]
    dsimp [G, staggeredGrid3D]
    field_simp
    ring
  refine ⟨hhx, ?_⟩
  rw [Grid3D.coordX_def, hhx]
  dsimp [G, staggeredGrid3D]
  push_cast
  ring

end Papers.arxiv_2602_07711
