module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
   Wang, S. Y. Lou, "Painleve solitons of AKNS system and irrational algebraic solitons of NLS
   equations", arXiv:2602.04498 (v3), https://arxiv.org/abs/2602.04498. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ZeroCurvature
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Ring

/-!
# Core Definitions for Painlevé Solitons of the AKNS System and NLS Equations

This module defines the fundamental partial differential equations, ordinary differential equations,
Lax pair matrices, auxiliary field equations, and reduction systems studied in Man Jia, Xia-Zhi
Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y. Lou, *Painlevé solitons of AKNS system and irrational
algebraic solitons of NLS equations* (`arXiv:2602.04498v3`).

## Main declarations
- `Papers.«arxiv-2602.04498».IsNLSSolutionAt`: the nonlinear Schrödinger equation (`eq:nls`).
- `Papers.«arxiv-2602.04498».IsSignedNLSSolutionAt`: focusing/defocusing NLS with sign parameter
  `s` (`p_t + (1/2) b i p_{xx} - i s |p|^2 p = 0`), specializing to `IsNLSSolutionAt` at `s = 1`.
- `Papers.«arxiv-2602.04498».IsAKNSSolutionAt`: the AKNS system (`eq:AKNS`).
- `Papers.«arxiv-2602.04498».aknsLaxU`, `Papers.«arxiv-2602.04498».aknsLaxV`,
  `Papers.«arxiv-2602.04498».IsAKNSLaxPairAt`: the `2 × 2` AKNS Lax pair (`eq:Lax`–`eq:Lat`).
- `Papers.«arxiv-2602.04498».IsAuxFieldAt`: the auxiliary field equations (`eq:fx`–`eq:ft`).
- `Papers.«arxiv-2602.04498».IsPainleveIVAt`: the Painlevé IV ODE (`eq:piv`).
- `Papers.«arxiv-2602.04498».IsEllipticReductionAt`: Case 1 elliptic reduction ODEs (`eq:Hx`).
- `Papers.«arxiv-2602.04498».IsPainleveIVReductionAt`: Case 2 Painlevé IV reduction ODEs (`eq:F`).
- `Papers.«arxiv-2602.04498».IsParabolicCylinderAt`: Weber's parabolic cylinder ODE (`cylinder`).
- `Papers.«arxiv-2602.04498».isAKNSSolutionAt_conj_iff_isNLSSolutionAt`: equivalence between the
  `q = p^*` reduction of AKNS and the NLS equation.

## Source correspondence
- `eq:nls` (`NLSE.tex:49-52`): `IsNLSSolutionAt`.
- `eq:piv` (`NLSE.tex:62-65`): `IsPainleveIVAt`.
- `eq:AKNS` (`NLSE.tex:76-79`): `IsAKNSSolutionAt`.
- `eq:Lax`–`eq:Lat` (`NLSE.tex:81-88`): `aknsLaxU`, `aknsLaxV`, `IsAKNSLaxPairAt`.
- `eq:fx`–`eq:ft` (`NLSE.tex:90-93`): `IsAuxFieldAt`.
- `eq:Hx` (`NLSE.tex:165-169`): `IsEllipticReductionAt` (with `v3`'s `F₁`).
- `eq:F` (`NLSE.tex:182-187`): `IsPainleveIVReductionAt` (with `F₁ = F_{2η}` of `v3`'s `F₂`).
- `cylinder` (`NLSE.tex:231-234`): `IsParabolicCylinderAt`.

## Formalization notes
See `## Formalization Notes` in `Papers/arxiv-2602.04498/README.md` for discrepancies in
downstream reductions and explicit formulas; all definitions in this module match the source
equations verbatim except that `IsPainleveIVReductionAt` uses the `b = ±1`-consistent prefactor
`I * b` in `K_η` (agreeing with `√(-b)` when `b = 1`).
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Matrix

/-- Partial derivative with respect to the first (spatial) real variable `x`. -/
noncomputable def dx (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ f y t) x

/-- Partial derivative with respect to the second (temporal) real variable `t`. -/
noncomputable def dt (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ f x s) t

/-- Second spatial partial derivative `∂²f/∂x²`. -/
noncomputable def dxx (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ dx f y t) x

theorem dx_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dx f x t = deriv (fun y ↦ f y t) x := by rfl

theorem dt_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dt f x t = deriv (fun s ↦ f x s) t := by rfl

theorem dxx_def (f : ℝ → ℝ → ℂ) (x t : ℝ) : dxx f x t = deriv (fun y ↦ dx f y t) x := by rfl

/-- Exponential ratio identity `tanh z = (e^{2z} - 1) / (e^{2z} + 1)`. -/
theorem tanh_eq_exp_ratio {z : ℂ} (h : Complex.exp (2 * z) + 1 ≠ 0) :
    Complex.tanh z = (Complex.exp (2 * z) - 1) / (Complex.exp (2 * z) + 1) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh]
  have hne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have h2 : Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by
    rw [two_mul, Complex.exp_add]
  have hneg : Complex.exp (-z) = (Complex.exp z)⁻¹ := Complex.exp_neg z
  have hcosh : Complex.exp z + Complex.exp (-z) ≠ 0 := by
    intro h0
    apply h
    rw [h2]
    have hmul := congrArg (· * Complex.exp z) h0
    simp only [add_mul, hneg, inv_mul_cancel₀ hne, zero_mul] at hmul
    exact hmul
  rw [h2] at h ⊢
  rw [hneg] at hcosh ⊢
  field_simp [hne, hcosh, h]

/-- Predicate that `p` satisfies the signed nonlinear Schrödinger equation
`p_t + (1/2) b i p_{xx} - i s |p|^2 p = 0` at `(x, t)` with `HasDerivAt` regularity. -/
def IsSignedNLSSolutionAt (b s : ℝ) (p : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  ∃ pt px pxx : ℂ,
    HasDerivAt (fun y ↦ p y t) px x ∧
    HasDerivAt (fun y ↦ dx p y t) pxx x ∧
    HasDerivAt (fun r ↦ p x r) pt t ∧
    pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx - I * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t = 0

/-- Predicate that `p` satisfies the nonlinear Schrödinger equation
`p_t + (1/2) b i p_{xx} - i |p|^2 p = 0` at `(x, t)`. -/
def IsNLSSolutionAt (b : ℝ) (p : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  IsSignedNLSSolutionAt b 1 p x t

theorem isSignedNLSSolutionAt_def (b s : ℝ) (p : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsSignedNLSSolutionAt b s p x t =
      ∃ pt px pxx : ℂ,
        HasDerivAt (fun y ↦ p y t) px x ∧
        HasDerivAt (fun y ↦ dx p y t) pxx x ∧
        HasDerivAt (fun r ↦ p x r) pt t ∧
        pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx -
          I * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t = 0 := by
  rfl

theorem isNLSSolutionAt_def (b : ℝ) (p : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsNLSSolutionAt b p x t = IsSignedNLSSolutionAt b 1 p x t := by rfl

@[simp]
theorem isNLSSolutionAt_iff (b : ℝ) (p : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsNLSSolutionAt b p x t ↔
      ∃ pt px pxx : ℂ,
        HasDerivAt (fun y ↦ p y t) px x ∧
        HasDerivAt (fun y ↦ dx p y t) pxx x ∧
        HasDerivAt (fun r ↦ p x r) pt t ∧
        pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx - I * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t = 0 := by
  simp only [isNLSSolutionAt_def, isSignedNLSSolutionAt_def, ofReal_one, mul_one]

/-- Transfer `IsSignedNLSSolutionAt` across functions agreeing on a neighborhood of `(x, t)`. -/
theorem IsSignedNLSSolutionAt.congr_of_eventuallyEq {b s : ℝ} {p p' : ℝ → ℝ → ℂ} {x t : ℝ}
    (hp : IsSignedNLSSolutionAt b s p x t)
    (hx : (fun y ↦ p y t) =ᶠ[nhds x] (fun y ↦ p' y t))
    (ht : (fun r ↦ p x r) =ᶠ[nhds t] (fun r ↦ p' x r))
    (hdx : (fun y ↦ dx p y t) =ᶠ[nhds x] (fun y ↦ dx p' y t)) :
    IsSignedNLSSolutionAt b s p' x t := by
  rcases hp with ⟨pt, px, pxx, hpx, hpxx, hpt, heq⟩
  have hval : p x t = p' x t := hx.self_of_nhds
  refine ⟨pt, px, pxx, hpx.congr_of_eventuallyEq hx.symm,
    hpxx.congr_of_eventuallyEq hdx.symm, hpt.congr_of_eventuallyEq ht.symm, ?_⟩
  simpa only [hval] using heq

/-- Transfer `IsNLSSolutionAt` across functions agreeing on a neighborhood of `(x, t)`. -/
theorem IsNLSSolutionAt.congr_of_eventuallyEq {b : ℝ} {p p' : ℝ → ℝ → ℂ} {x t : ℝ}
    (hp : IsNLSSolutionAt b p x t)
    (hx : (fun y ↦ p y t) =ᶠ[nhds x] (fun y ↦ p' y t))
    (ht : (fun r ↦ p x r) =ᶠ[nhds t] (fun r ↦ p' x r))
    (hdx : (fun y ↦ dx p y t) =ᶠ[nhds x] (fun y ↦ dx p' y t)) :
    IsNLSSolutionAt b p' x t :=
  IsSignedNLSSolutionAt.congr_of_eventuallyEq hp hx ht hdx

/-- Predicate that `(p, q)` satisfies the AKNS system
`p_t + (1/2) b i p_{xx} - i p^2 q = 0` and `q_t - (1/2) b i q_{xx} + i q^2 p = 0` at `(x, t)`. -/
def IsAKNSSolutionAt (b : ℂ) (p q : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  ∃ pt px pxx qt qx qxx : ℂ,
    HasDerivAt (fun y ↦ p y t) px x ∧
    HasDerivAt (fun y ↦ dx p y t) pxx x ∧
    HasDerivAt (fun r ↦ p x r) pt t ∧
    HasDerivAt (fun y ↦ q y t) qx x ∧
    HasDerivAt (fun y ↦ dx q y t) qxx x ∧
    HasDerivAt (fun r ↦ q x r) qt t ∧
    pt + (1 / 2 : ℂ) * b * I * pxx - I * p x t ^ 2 * q x t = 0 ∧
    qt - (1 / 2 : ℂ) * b * I * qxx + I * q x t ^ 2 * p x t = 0

theorem isAKNSSolutionAt_def (b : ℂ) (p q : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsAKNSSolutionAt b p q x t =
      ∃ pt px pxx qt qx qxx : ℂ,
        HasDerivAt (fun y ↦ p y t) px x ∧
        HasDerivAt (fun y ↦ dx p y t) pxx x ∧
        HasDerivAt (fun r ↦ p x r) pt t ∧
        HasDerivAt (fun y ↦ q y t) qx x ∧
        HasDerivAt (fun y ↦ dx q y t) qxx x ∧
        HasDerivAt (fun r ↦ q x r) qt t ∧
        pt + (1 / 2 : ℂ) * b * I * pxx - I * p x t ^ 2 * q x t = 0 ∧
        qt - (1 / 2 : ℂ) * b * I * qxx + I * q x t ^ 2 * p x t = 0 := by
  rfl

/-- Spatial Lax matrix `U` of the AKNS Lax pair (`eq:Lax`). -/
def aknsLaxU (sb lam : ℂ) (p q : ℝ → ℝ → ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo (-I * lam) (I * sb * q x t) (-I * sb * p x t) (I * lam)

theorem aknsLaxU_def (sb lam : ℂ) (p q : ℝ → ℝ → ℂ) (x t : ℝ) :
    aknsLaxU sb lam p q x t =
      matrixTwo (-I * lam) (I * sb * q x t) (-I * sb * p x t) (I * lam) := by rfl

/-- Temporal Lax matrix `V` of the AKNS Lax pair (`eq:Lat`), using `b^{3/2} = b * sb`. -/
noncomputable def aknsLaxV (b sb lam : ℂ) (p q px qx : ℝ → ℝ → ℂ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let b32 := b * sb
  matrixTwo
    (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t))
    (-(1 / 2 : ℂ) * (qx x t - 2 * I * q x t * lam) * b32)
    (-(1 / 2 : ℂ) * I * (2 * p x t * lam - I * px x t) * b32)
    ((1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t))

theorem aknsLaxV_def (b sb lam : ℂ) (p q px qx : ℝ → ℝ → ℂ) (x t : ℝ) :
    aknsLaxV b sb lam p q px qx x t =
      matrixTwo
        (-(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t))
        (-(1 / 2 : ℂ) * (qx x t - 2 * I * q x t * lam) * (b * sb))
        (-(1 / 2 : ℂ) * I * (2 * p x t * lam - I * px x t) * (b * sb))
        ((1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t)) := by rfl

/-- Predicate that `(φ, ψ)` satisfies the AKNS Lax pair (`eq:Lax`–`eq:Lat`) at `(x, t)`. -/
def IsAKNSLaxPairAt (b sb lam : ℂ) (p q phi psi : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  ∃ phix psix phit psit px qx : ℂ,
    HasDerivAt (fun y ↦ p y t) px x ∧
    HasDerivAt (fun y ↦ q y t) qx x ∧
    HasDerivAt (fun y ↦ phi y t) phix x ∧
    HasDerivAt (fun y ↦ psi y t) psix x ∧
    HasDerivAt (fun r ↦ phi x r) phit t ∧
    HasDerivAt (fun r ↦ psi x r) psit t ∧
    phix = I * (-lam * phi x t + sb * q x t * psi x t) ∧
    psix = I * (-sb * p x t * phi x t + lam * psi x t) ∧
    phit = -(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) * phi x t -
      (1 / 2 : ℂ) * (qx - 2 * I * q x t * lam) * (b * sb) * psi x t ∧
    psit = -(1 / 2 : ℂ) * I * (2 * p x t * lam - I * px) * (b * sb) * phi x t +
      (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) * psi x t

theorem isAKNSLaxPairAt_def (b sb lam : ℂ) (p q phi psi : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsAKNSLaxPairAt b sb lam p q phi psi x t =
      ∃ phix psix phit psit px qx : ℂ,
        HasDerivAt (fun y ↦ p y t) px x ∧
        HasDerivAt (fun y ↦ q y t) qx x ∧
        HasDerivAt (fun y ↦ phi y t) phix x ∧
        HasDerivAt (fun y ↦ psi y t) psix x ∧
        HasDerivAt (fun r ↦ phi x r) phit t ∧
        HasDerivAt (fun r ↦ psi x r) psit t ∧
        phix = I * (-lam * phi x t + sb * q x t * psi x t) ∧
        psix = I * (-sb * p x t * phi x t + lam * psi x t) ∧
        phit = -(1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) * phi x t -
          (1 / 2 : ℂ) * (qx - 2 * I * q x t * lam) * (b * sb) * psi x t ∧
        psit = -(1 / 2 : ℂ) * I * (2 * p x t * lam - I * px) * (b * sb) * phi x t +
          (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 + p x t * q x t) * psi x t := by
  rfl

/-- Predicate that the auxiliary field `f` satisfies (`eq:fx`–`eq:ft`) at `(x, t)`. -/
def IsAuxFieldAt (b sb lam : ℂ) (p q phi psi f : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  ∃ fx ft : ℂ,
    HasDerivAt (fun y ↦ f y t) fx x ∧
    HasDerivAt (fun r ↦ f x r) ft t ∧
    fx = phi x t * psi x t ∧
    ft = -(1 / 2 : ℂ) * (b * sb) *
      (p x t * phi x t ^ 2 + q x t * psi x t ^ 2 - 4 * (b * sb) * lam * phi x t * psi x t)

theorem isAuxFieldAt_def (b sb lam : ℂ) (p q phi psi f : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsAuxFieldAt b sb lam p q phi psi f x t =
      ∃ fx ft : ℂ,
        HasDerivAt (fun y ↦ f y t) fx x ∧
        HasDerivAt (fun r ↦ f x r) ft t ∧
        fx = phi x t * psi x t ∧
        ft = -(1 / 2 : ℂ) * (b * sb) *
          (p x t * phi x t ^ 2 + q x t * psi x t ^ 2 -
            4 * (b * sb) * lam * phi x t * psi x t) := by
  rfl

/-- Predicate that a holomorphic/differentiable function `w : ℂ → ℂ` satisfies the Painlevé IV
equation `w'' = (w')² / (2 w) + (3/2) w³ + 4 z w² + 2 (z² - α) w + β / w` at `z` with `w z ≠ 0`. -/
def IsPainleveIVAt (α β : ℂ) (w : ℂ → ℂ) (z : ℂ) : Prop :=
  w z ≠ 0 ∧
  ∃ w' w'' : ℂ,
    HasDerivAt w w' z ∧
    HasDerivAt (deriv w) w'' z ∧
    w'' = w' ^ 2 / (2 * w z) + (3 / 2 : ℂ) * w z ^ 3 + 4 * z * w z ^ 2 +
      2 * (z ^ 2 - α) * w z + β / w z

theorem isPainleveIVAt_def (α β : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    IsPainleveIVAt α β w z =
      (w z ≠ 0 ∧
        ∃ w' w'' : ℂ,
          HasDerivAt w w' z ∧
          HasDerivAt (deriv w) w'' z ∧
          w'' = w' ^ 2 / (2 * w z) + (3 / 2 : ℂ) * w z ^ 3 + 4 * z * w z ^ 2 +
            2 * (z ^ 2 - α) * w z + β / w z) := by
  rfl

/-- Case 1 elliptic reduction ODEs (`eq:Hx`) for `(F, K, H)` at `ξ`. -/
def IsEllipticReductionAt (b x₀ A c₁ lam phi₀ : ℂ) (F K H : ℝ → ℂ) (ξ : ℝ) : Prop :=
  H ξ ≠ 0 ∧
  ∃ H' : ℂ,
    HasDerivAt F (H ξ) ξ ∧
    HasDerivAt K (2 * I * (lam - b * x₀) + 2 * I * b * x₀ / H ξ) ξ ∧
    HasDerivAt H H' ξ ∧
    H' ^ 2 = 4 * A ^ 2 * H ξ ^ 4 + c₁ * H ξ ^ 3 +
      4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * H ξ ^ 2 +
      8 * x₀ * (x₀ - 2 * b * lam) * H ξ - 4 * x₀ ^ 2

theorem isEllipticReductionAt_def (b x₀ A c₁ lam phi₀ : ℂ) (F K H : ℝ → ℂ) (ξ : ℝ) :
    IsEllipticReductionAt b x₀ A c₁ lam phi₀ F K H ξ =
      (H ξ ≠ 0 ∧
        ∃ H' : ℂ,
          HasDerivAt F (H ξ) ξ ∧
          HasDerivAt K (2 * I * (lam - b * x₀) + 2 * I * b * x₀ / H ξ) ξ ∧
          HasDerivAt H H' ξ ∧
          H' ^ 2 = 4 * A ^ 2 * H ξ ^ 4 + c₁ * H ξ ^ 3 +
            4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * H ξ ^ 2 +
            8 * x₀ * (x₀ - 2 * b * lam) * H ξ - 4 * x₀ ^ 2) := by
  rfl

/-- Case 2 Painlevé IV `F`-equation (`eq:F`) for a function `F₁ = F_η : ℂ → ℂ` at `η`. -/
def IsFEqnAt (b A phi₀ : ℂ) (F₁ : ℂ → ℂ) (η : ℂ) : Prop :=
  F₁ η ≠ 0 ∧
  ∃ F₂ F₃ : ℂ,
    HasDerivAt F₁ F₂ η ∧
    HasDerivAt (deriv F₁) F₃ η ∧
    F₁ η * F₃ = 2 * A ^ 2 * F₁ η ^ 4 -
      (1 / 2 : ℂ) * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
      4 * η * F₁ η + (3 / 2 : ℂ) * F₂ ^ 2 + 6

theorem isFEqnAt_def (b A phi₀ : ℂ) (F₁ : ℂ → ℂ) (η : ℂ) :
    IsFEqnAt b A phi₀ F₁ η =
      (F₁ η ≠ 0 ∧
        ∃ F₂ F₃ : ℂ,
          HasDerivAt F₁ F₂ η ∧
          HasDerivAt (deriv F₁) F₃ η ∧
          F₁ η * F₃ = 2 * A ^ 2 * F₁ η ^ 4 -
            (1 / 2 : ℂ) * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
            4 * η * F₁ η + (3 / 2 : ℂ) * F₂ ^ 2 + 6) := by
  rfl

/-- Real-variable version of the Case 2 Painlevé IV reduction ODEs (`eq:F`) for `(F₁, K)` at `η`,
with `K_η = i b (η/2 - F₁⁻¹)`. -/
def IsPainleveIVReductionAt (b A phi₀ : ℂ) (F₁ K : ℝ → ℂ) (η : ℝ) : Prop :=
  F₁ η ≠ 0 ∧
  ∃ F₂ F₃ : ℂ,
    HasDerivAt K (I * b * ((η : ℂ) / 2 - (F₁ η)⁻¹)) η ∧
    HasDerivAt F₁ F₂ η ∧
    HasDerivAt (deriv F₁) F₃ η ∧
    F₁ η * F₃ = 2 * A ^ 2 * F₁ η ^ 4 -
      (1 / 2 : ℂ) * I * (I * (η : ℂ) ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
      4 * (η : ℂ) * F₁ η + (3 / 2 : ℂ) * F₂ ^ 2 + 6

theorem isPainleveIVReductionAt_def (b A phi₀ : ℂ) (F₁ K : ℝ → ℂ) (η : ℝ) :
    IsPainleveIVReductionAt b A phi₀ F₁ K η =
      (F₁ η ≠ 0 ∧
        ∃ F₂ F₃ : ℂ,
          HasDerivAt K (I * b * ((η : ℂ) / 2 - (F₁ η)⁻¹)) η ∧
          HasDerivAt F₁ F₂ η ∧
          HasDerivAt (deriv F₁) F₃ η ∧
          F₁ η * F₃ = 2 * A ^ 2 * F₁ η ^ 4 -
            (1 / 2 : ℂ) * I * (I * (η : ℂ) ^ 2 - 2 * b - 2 * b * phi₀) * F₁ η ^ 2 -
            4 * (η : ℂ) * F₁ η + (3 / 2 : ℂ) * F₂ ^ 2 + 6) := by
  rfl

/-- Weber's parabolic cylinder ODE `u''(ζ) = (ζ² / 4 - ν - 1/2) u(ζ)` (`cylinder`). -/
def IsParabolicCylinderAt (ν : ℂ) (u : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ u' u'' : ℂ,
    HasDerivAt u u' ζ ∧
    HasDerivAt (deriv u) u'' ζ ∧
    u'' = ((1 / 4 : ℂ) * ζ ^ 2 - ν - 1 / 2) * u ζ

theorem isParabolicCylinderAt_def (ν : ℂ) (u : ℂ → ℂ) (ζ : ℂ) :
    IsParabolicCylinderAt ν u ζ =
      ∃ u' u'' : ℂ,
        HasDerivAt u u' ζ ∧
        HasDerivAt (deriv u) u'' ζ ∧
        u'' = ((1 / 4 : ℂ) * ζ ^ 2 - ν - 1 / 2) * u ζ := by
  rfl

private theorem hasDerivAt_conj_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ starRingEnd ℂ (f y)) (starRingEnd ℂ f') x := by
  have hclm := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using hclm

private theorem deriv_conj_real (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hasDerivAt_conj_real hf.hasDerivAt).deriv
  · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (f y)) x := by
      intro hc
      apply hf
      have h2 := (hasDerivAt_conj_real hc.hasDerivAt).differentiableAt
      simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using h2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hcf, map_zero]

private theorem mul_conj_eq_ofReal_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- For real `b` and `s`, setting `q = s * p^*` reduces the AKNS system (`eq:AKNS`) to the
signed NLS equation `p_t + (1/2) b i p_{xx} - i s |p|^2 p = 0`. -/
theorem isAKNSSolutionAt_scale_conj_iff_isSignedNLSSolutionAt (b s : ℝ) (p : ℝ → ℝ → ℂ)
    (x t : ℝ) :
    IsAKNSSolutionAt (b : ℂ) p (fun y r ↦ (s : ℂ) * starRingEnd ℂ (p y r)) x t ↔
      IsSignedNLSSolutionAt b s p x t := by
  rw [isAKNSSolutionAt_def, isSignedNLSSolutionAt_def]
  constructor
  · rintro ⟨pt, px, pxx, qt, qx, qxx, hpx, hpxx, hpt, -, -, -, hp_eq, -⟩
    refine ⟨pt, px, pxx, hpx, hpxx, hpt, ?_⟩
    have hnorm : p x t ^ 2 * ((s : ℂ) * starRingEnd ℂ (p x t)) =
        (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t := by
      rw [← mul_conj_eq_ofReal_norm_sq]
      ring
    calc
      pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx - I * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t
          = pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx -
              I * p x t ^ 2 * ((s : ℂ) * starRingEnd ℂ (p x t)) := by
            linear_combination I * hnorm
      _ = 0 := hp_eq
  · rintro ⟨pt, px, pxx, hpx, hpxx, hpt, hp_eq⟩
    let q : ℝ → ℝ → ℂ := fun y r ↦ (s : ℂ) * starRingEnd ℂ (p y r)
    have hqx : HasDerivAt (fun y ↦ q y t) ((s : ℂ) * starRingEnd ℂ px) x :=
      (hasDerivAt_conj_real hpx).const_mul (s : ℂ)
    have hqt : HasDerivAt (fun r ↦ q x r) ((s : ℂ) * starRingEnd ℂ pt) t :=
      (hasDerivAt_conj_real hpt).const_mul (s : ℂ)
    have hdx_q : (fun y ↦ dx q y t) = (fun y ↦ (s : ℂ) * starRingEnd ℂ (dx p y t)) := by
      funext y
      simp only [dx_def, q, deriv_const_mul_field', deriv_conj_real]
    have hqxx : HasDerivAt (fun y ↦ dx q y t) ((s : ℂ) * starRingEnd ℂ pxx) x := by
      rw [hdx_q]
      exact (hasDerivAt_conj_real hpxx).const_mul (s : ℂ)
    refine ⟨pt, px, pxx, (s : ℂ) * starRingEnd ℂ pt, (s : ℂ) * starRingEnd ℂ px,
      (s : ℂ) * starRingEnd ℂ pxx, hpx, hpxx, hpt, hqx, hqxx, hqt, ?_, ?_⟩
    · have hnorm : p x t ^ 2 * q x t = (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t := by
        dsimp only [q]
        rw [← mul_conj_eq_ofReal_norm_sq]
        ring
      calc
        pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx - I * p x t ^ 2 * q x t
            = pt + (1 / 2 : ℂ) * (b : ℂ) * I * pxx -
                I * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t := by
              linear_combination -I * hnorm
        _ = 0 := hp_eq
    · have hconj_eq := congrArg (starRingEnd ℂ) hp_eq
      simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_zero] at hconj_eq
      have hq2p : q x t ^ 2 * p x t =
          (s : ℂ) * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (p x t) := by
        dsimp only [q]
        rw [← mul_conj_eq_ofReal_norm_sq]
        ring
      have hscaled := congrArg ((s : ℂ) * ·) hconj_eq
      simp only [mul_zero] at hscaled
      calc
        (s : ℂ) * starRingEnd ℂ pt - (1 / 2 : ℂ) * (b : ℂ) * I * ((s : ℂ) * starRingEnd ℂ pxx) +
            I * q x t ^ 2 * p x t
            = (s : ℂ) * (starRingEnd ℂ pt + 1 / 2 * (b : ℂ) * -I * starRingEnd ℂ pxx -
                -I * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (p x t)) := by
              have hq2p' : I * q x t ^ 2 * p x t =
                  I * ((s : ℂ) * (s : ℂ) * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (p x t)) := by
                linear_combination I * hq2p
              rw [hq2p']
              ring
        _ = 0 := hscaled

/-- For real `b`, the complex-conjugate reduction `q = p^*` reduces the AKNS system (`eq:AKNS`)
to the NLS equation (`eq:nls`). -/
theorem isAKNSSolutionAt_conj_iff_isNLSSolutionAt (b : ℝ) (p : ℝ → ℝ → ℂ) (x t : ℝ) :
    IsAKNSSolutionAt (b : ℂ) p (fun y r ↦ starRingEnd ℂ (p y r)) x t ↔
      IsNLSSolutionAt b p x t := by
  have h := isAKNSSolutionAt_scale_conj_iff_isSignedNLSSolutionAt b 1 p x t
  simpa only [ofReal_one, one_mul, isNLSSolutionAt_def] using h

end Papers.arxiv_2602_04498

end
