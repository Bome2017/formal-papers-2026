module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Core Definitions and Algebraic Identities for the Three-Charge Maxwell Problem

This module sets up the coordinate parameters, three-charge electrostatic potential, nondegenerate
equilibrium points, and auxiliary polynomials `QPoly`, `RPoly`, `qBoundPoly`, `RTildePoly`, and
`RHatPoly` for the three-charge Maxwell problem in `ℝⁿ` (`n ≥ 2`), and establishes the exact
algebraic identity relating `QPoly` to `(1 + 2α) ξ₁ ξ₂ ξ₃` as well as the Bernstein--Kushnirenko
degree reduction `RPoly - qBoundPoly * QPoly = f * g * RHatPoly`.

## Main declarations

* `ChargeParams`, `IsAdmissible`, `IsNondegComplex`: normalized parameter tuple
  `(a, b, ζ₁, ζ₂, α)` over a ring, real admissibility (`b ≠ 0`, `ζ₁, ζ₂, α > 0`), and complex
  nondegeneracy.
* `quadrantInterval`, `quadrant`: open quadrants `I × J` with `I, J ∈ {(0, ∞), (-∞, 0)}`.
* `chargeDomain`, `potential`, `IsEquilibrium`, `IsNondegEquilibrium`, `normPos`, `normCharge`:
  configuration complement `ℝⁿ \ {x₁, x₂, x₃}`, potential `V_α(x) = ∑ i, ζᵢ ‖x - xᵢ‖^(-2α)`,
  nondegenerate critical points, and normalized planar positions and weights.
* `xi1Poly`, `xi2Poly`, `xi3Poly`, `piPoly`, `sigmaPoly`, `QPoly`, `RPoly`, `Q1Poly`, `BHatPoly`,
  `qBoundPoly`, `RTildePoly`, `RHatPoly`: bivariate polynomials over any commutative ring `K`.
* `GNS_identity`: exact polynomial identity
  `QPoly θ + C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ =`
  `C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ`.
* `RTildePoly_eq`, `RTildePoly_eq_mul_RHatPoly`, `totalDegree_QPoly_le`,
  `QPoly_support_sum_ge_two`, `QPoly_support_mem_NP`, `totalDegree_RHatPoly_le`,
  `degreeOf_zero_RHatPoly_le`, `degreeOf_one_RHatPoly_le`: exact BKK reduction, Newton-polygon
  containment, and degree bounds (`deg QPoly ≤ 6`, `deg RHatPoly ≤ 7`, bidegree `≤ (4, 4)`).
* `xi1Eval`, `xi2Eval`, `xi3Eval`, `piEval`, `sigmaEval`, `QEval`, `REval`, `QGrad`: real
  evaluations and coercivity bounds on `ℝ²`.

## Source correspondence

* Section `\label{sec:introduction}` (`\eqref{eq:potential}`): `chargeDomain`, `potential`,
  `IsEquilibrium`, `IsNondegEquilibrium`, `normPos`, `normCharge`.
* Section `\label{sec:reduction}` (`\eqref{eq:xi1}`--`\eqref{eq:def-R}`): `ChargeParams`,
  `IsAdmissible`, `xi1Poly`, `xi2Poly`, `xi3Poly`, `piPoly`, `sigmaPoly`, `QPoly`, `RPoly`,
  `QPoly_support_sum_ge_two`, `QPoly_support_mem_NP`, `qBoundPoly`, `RTildePoly`, `RHatPoly`.
* Section `\label{sec:oval}` (`\eqref{eq:GNS-identity}`): `Q1Poly`, `GNS_identity`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2607_28785

/-! ### 1. Coordinate parameters and open quadrants -/

/-- Normalized coordinate parameters `(a, b, ζ₁, ζ₂, α)` for three point charges placed at
`(0, 0)`, `(1, 0)`, and `(a, b)` with weights `ζ₁, ζ₂, 1` and exponent `α`. -/
@[ext]
structure ChargeParams (K : Type*) where
  /-- First coordinate of the third charge `(a, b)`. -/
  a : K
  /-- Second coordinate of the third charge `(a, b)`. -/
  b : K
  /-- Weight of the first charge at `(0, 0)`. -/
  zeta1 : K
  /-- Weight of the second charge at `(1, 0)`. -/
  zeta2 : K
  /-- Potential decay exponent `α > 0`. -/
  alpha : K

namespace ChargeParams

/-- Map `ChargeParams` along a ring homomorphism `φ : K →+* L`. -/
def map {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (θ : ChargeParams K) : ChargeParams L where
  a := φ θ.a
  b := φ θ.b
  zeta1 := φ θ.zeta1
  zeta2 := φ θ.zeta2
  alpha := φ θ.alpha

@[simp, grind =]
theorem map_a {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (θ : ChargeParams K) : (θ.map φ).a = φ θ.a := rfl

@[simp, grind =]
theorem map_b {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (θ : ChargeParams K) : (θ.map φ).b = φ θ.b := rfl

@[simp, grind =]
theorem map_zeta1 {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (θ : ChargeParams K) : (θ.map φ).zeta1 = φ θ.zeta1 := rfl

@[simp, grind =]
theorem map_zeta2 {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (θ : ChargeParams K) : (θ.map φ).zeta2 = φ θ.zeta2 := rfl

@[simp, grind =]
theorem map_alpha {K L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (θ : ChargeParams K) : (θ.map φ).alpha = φ θ.alpha := rfl

/-- Embed real parameters into complex parameters. -/
noncomputable def toComplex (θ : ChargeParams ℝ) : ChargeParams ℂ :=
  θ.map (algebraMap ℝ ℂ)

theorem toComplex_def (θ : ChargeParams ℝ) :
    θ.toComplex = θ.map (algebraMap ℝ ℂ) := rfl

@[simp, grind =]
theorem toComplex_a (θ : ChargeParams ℝ) : θ.toComplex.a = (θ.a : ℂ) := rfl

@[simp, grind =]
theorem toComplex_b (θ : ChargeParams ℝ) : θ.toComplex.b = (θ.b : ℂ) := rfl

@[simp, grind =]
theorem toComplex_zeta1 (θ : ChargeParams ℝ) : θ.toComplex.zeta1 = (θ.zeta1 : ℂ) := rfl

@[simp, grind =]
theorem toComplex_zeta2 (θ : ChargeParams ℝ) : θ.toComplex.zeta2 = (θ.zeta2 : ℂ) := rfl

@[simp, grind =]
theorem toComplex_alpha (θ : ChargeParams ℝ) : θ.toComplex.alpha = (θ.alpha : ℂ) := rfl

/-- Convert `ChargeParams K` to a 5-tuple `Fin 5 → K` for multivariate evaluation. -/
def toVec {K : Type*} (θ : ChargeParams K) : Fin 5 → K :=
  ![θ.a, θ.b, θ.zeta1, θ.zeta2, θ.alpha]

@[simp, grind =]
theorem toVec_zero {K : Type*} (θ : ChargeParams K) : θ.toVec 0 = θ.a := rfl

@[simp, grind =]
theorem toVec_one {K : Type*} (θ : ChargeParams K) : θ.toVec 1 = θ.b := rfl

@[simp, grind =]
theorem toVec_two {K : Type*} (θ : ChargeParams K) : θ.toVec 2 = θ.zeta1 := rfl

@[simp, grind =]
theorem toVec_three {K : Type*} (θ : ChargeParams K) : θ.toVec 3 = θ.zeta2 := rfl

@[simp, grind =]
theorem toVec_four {K : Type*} (θ : ChargeParams K) : θ.toVec 4 = θ.alpha := rfl

end ChargeParams

/-- Real admissibility condition for normalized noncollinear three-charge configurations:
`b ≠ 0`, `ζ₁ > 0`, `ζ₂ > 0`, and `α > 0`. -/
def IsAdmissible (θ : ChargeParams ℝ) : Prop :=
  θ.b ≠ 0 ∧ 0 < θ.zeta1 ∧ 0 < θ.zeta2 ∧ 0 < θ.alpha

@[simp, grind =]
theorem isAdmissible_iff (θ : ChargeParams ℝ) :
    IsAdmissible θ ↔ θ.b ≠ 0 ∧ 0 < θ.zeta1 ∧ 0 < θ.zeta2 ∧ 0 < θ.alpha := Iff.rfl

/-- Complex nondegeneracy condition on parameters `(a, b, ζ₁, ζ₂, α) ∈ ℂ⁵` ensuring all
denominators and conjugate common zeros of `ξ₁, ξ₂, ξ₃` are well-defined and distinct. -/
def IsNondegComplex (θ : ChargeParams ℂ) : Prop :=
  θ.b ≠ 0 ∧ θ.zeta1 ≠ 0 ∧ θ.zeta2 ≠ 0 ∧ θ.alpha ≠ 0 ∧
    θ.alpha + 1 ≠ 0 ∧ 2 * θ.alpha + 1 ≠ 0 ∧
    (θ.a - 1) ^ 2 + θ.b ^ 2 ≠ 0 ∧ θ.a ^ 2 + θ.b ^ 2 ≠ 0

@[simp, grind =]
theorem isNondegComplex_iff (θ : ChargeParams ℂ) :
    IsNondegComplex θ ↔
      θ.b ≠ 0 ∧ θ.zeta1 ≠ 0 ∧ θ.zeta2 ≠ 0 ∧ θ.alpha ≠ 0 ∧
        θ.alpha + 1 ≠ 0 ∧ 2 * θ.alpha + 1 ≠ 0 ∧
        (θ.a - 1) ^ 2 + θ.b ^ 2 ≠ 0 ∧ θ.a ^ 2 + θ.b ^ 2 ≠ 0 := Iff.rfl

/-- Every admissible real parameter tuple satisfies `IsNondegComplex` after complexification. -/
theorem IsAdmissible.isNondegComplex {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    IsNondegComplex θ.toComplex := by
  rcases hθ with ⟨hb, hz1, hz2, ha⟩
  have hb2 : 0 < θ.b ^ 2 := sq_pos_of_ne_zero hb
  refine ⟨Complex.ofReal_ne_zero.mpr hb, Complex.ofReal_ne_zero.mpr hz1.ne',
    Complex.ofReal_ne_zero.mpr hz2.ne', Complex.ofReal_ne_zero.mpr ha.ne', ?_, ?_, ?_, ?_⟩
  · simpa [← Complex.ofReal_one, ← Complex.ofReal_add] using
      Complex.ofReal_ne_zero.mpr (by linarith : θ.alpha + 1 ≠ 0)
  · simpa [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr (by linarith : 2 * θ.alpha + 1 ≠ 0)
  · simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_add] using
      Complex.ofReal_ne_zero.mpr (by nlinarith : (θ.a - 1) ^ 2 + θ.b ^ 2 ≠ 0)
  · simpa [← Complex.ofReal_pow, ← Complex.ofReal_add] using
      Complex.ofReal_ne_zero.mpr (by nlinarith : θ.a ^ 2 + θ.b ^ 2 ≠ 0)

/-- Open half-line `(0, ∞)` (when `pos = true`) or `(-∞, 0)` (when `pos = false`). -/
def quadrantInterval (pos : Bool) : Set ℝ :=
  if pos then Set.Ioi 0 else Set.Iio 0

@[simp, grind =]
theorem mem_quadrantInterval_true {x : ℝ} : x ∈ quadrantInterval true ↔ 0 < x := by
  simp [quadrantInterval]

@[simp, grind =]
theorem mem_quadrantInterval_false {x : ℝ} : x ∈ quadrantInterval false ↔ x < 0 := by
  simp [quadrantInterval]

theorem isOpen_quadrantInterval (pos : Bool) : IsOpen (quadrantInterval pos) := by
  cases pos <;> simp [quadrantInterval, isOpen_Ioi, isOpen_Iio]

theorem ne_zero_of_mem_quadrantInterval {pos : Bool} {x : ℝ} (hx : x ∈ quadrantInterval pos) :
    x ≠ 0 := by
  cases pos <;> simp at hx <;> linarith

/-- Open quadrant `I × J ⊆ ℝ²` indexed by `s₁, s₂ : Bool`. -/
def quadrant (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  quadrantInterval s₁ ×ˢ quadrantInterval s₂

@[simp, grind =]
theorem mem_quadrant_iff {s₁ s₂ : Bool} {p : ℝ × ℝ} :
    p ∈ quadrant s₁ s₂ ↔ p.1 ∈ quadrantInterval s₁ ∧ p.2 ∈ quadrantInterval s₂ := Iff.rfl

theorem isOpen_quadrant (s₁ s₂ : Bool) : IsOpen (quadrant s₁ s₂) :=
  (isOpen_quadrantInterval s₁).prod (isOpen_quadrantInterval s₂)

theorem fst_ne_zero_of_mem_quadrant {s₁ s₂ : Bool} {p : ℝ × ℝ} (hp : p ∈ quadrant s₁ s₂) :
    p.1 ≠ 0 :=
  ne_zero_of_mem_quadrantInterval hp.1

theorem snd_ne_zero_of_mem_quadrant {s₁ s₂ : Bool} {p : ℝ × ℝ} (hp : p ∈ quadrant s₁ s₂) :
    p.2 ≠ 0 :=
  ne_zero_of_mem_quadrantInterval hp.2

/-! ### 2. Three-charge electrostatic potential and nondegenerate equilibria -/

/-- Configuration domain `ℝⁿ \ {pos 0, pos 1, pos 2}` where the three-charge potential is
defined and smooth. -/
def chargeDomain {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin 3, x ≠ pos i}

@[simp, grind =]
theorem mem_chargeDomain_iff {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ chargeDomain pos ↔ ∀ i : Fin 3, x ≠ pos i := Iff.rfl

theorem isOpen_chargeDomain {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    IsOpen (chargeDomain pos) := by
  have heq : chargeDomain pos = (Set.range pos)ᶜ := by
    ext x
    simp [chargeDomain, eq_comm]
  rw [heq]
  exact (Set.finite_range pos).isClosed.isOpen_compl

/-- Three-charge Riesz/Coulomb potential `V_α(x) = ∑ i, ζᵢ (‖x - xᵢ‖²)^(-α)` on `ℝⁿ`. -/
noncomputable def potential {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin 3, charge i * (‖x - pos i‖ ^ 2) ^ (-α)

theorem potential_def {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    potential pos charge α x = ∑ i : Fin 3, charge i * (‖x - pos i‖ ^ 2) ^ (-α) := rfl

/-- An equilibrium (critical) point of the three-charge potential in `chargeDomain pos`. -/
def IsEquilibrium {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ chargeDomain pos ∧ gradient (potential pos charge α) x = 0

@[simp, grind =]
theorem isEquilibrium_iff {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium pos charge α x ↔
      x ∈ chargeDomain pos ∧ gradient (potential pos charge α) x = 0 := Iff.rfl

/-- A nondegenerate equilibrium point of the three-charge potential: an equilibrium point `x` at
which the Hessian operator `fderiv ℝ (gradient V_α) x` is injective (equivalently bijective). -/
def IsNondegEquilibrium {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsEquilibrium pos charge α x ∧
    Function.Injective (fderiv ℝ (gradient (potential pos charge α)) x)

@[simp, grind =]
theorem isNondegEquilibrium_iff {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsNondegEquilibrium pos charge α x ↔
      IsEquilibrium pos charge α x ∧
        Function.Injective (fderiv ℝ (gradient (potential pos charge α)) x) := Iff.rfl

/-- Normalized planar positions `(0, 0)`, `(1, 0)`, and `(θ.a, θ.b)` in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def normPos (θ : ChargeParams ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![θ.a, θ.b]]

/-- Defining formula for `normPos`. -/
theorem normPos_def (θ : ChargeParams ℝ) :
    normPos θ =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![θ.a, θ.b]] := rfl

/-- First normalized planar position `(0, 0)`. -/
@[simp, grind =]
theorem normPos_zero (θ : ChargeParams ℝ) : normPos θ 0 = WithLp.toLp 2 ![0, 0] := rfl

/-- Second normalized planar position `(1, 0)`. -/
@[simp, grind =]
theorem normPos_one (θ : ChargeParams ℝ) : normPos θ 1 = WithLp.toLp 2 ![1, 0] := rfl

/-- Third normalized planar position `(θ.a, θ.b)`. -/
@[simp, grind =]
theorem normPos_two (θ : ChargeParams ℝ) : normPos θ 2 = WithLp.toLp 2 ![θ.a, θ.b] := rfl

/-- Normalized planar charge weights `(θ.zeta1, θ.zeta2, 1)`. -/
def normCharge (θ : ChargeParams ℝ) : Fin 3 → ℝ :=
  ![θ.zeta1, θ.zeta2, 1]

/-- Defining formula for `normCharge`. -/
theorem normCharge_def (θ : ChargeParams ℝ) :
    normCharge θ = ![θ.zeta1, θ.zeta2, 1] := rfl

/-- First normalized charge weight `θ.zeta1`. -/
@[simp, grind =]
theorem normCharge_zero (θ : ChargeParams ℝ) : normCharge θ 0 = θ.zeta1 := rfl

/-- Second normalized charge weight `θ.zeta2`. -/
@[simp, grind =]
theorem normCharge_one (θ : ChargeParams ℝ) : normCharge θ 1 = θ.zeta2 := rfl

/-- Third normalized charge weight `1`. -/
@[simp, grind =]
theorem normCharge_two (θ : ChargeParams ℝ) : normCharge θ 2 = 1 := rfl

/-! ### 3. Auxiliary polynomials `ξ₁, ξ₂, ξ₃, π, σ, Q, R` and algebraic identities -/

section Polynomials

variable {K : Type*} [CommRing K]

/-- Quadratic polynomial `ξ₁(f, g) = (a g + ζ₂ f)² + b² g²`. -/
noncomputable def xi1Poly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  (C θ.a * X 1 + C θ.zeta2 * X 0) ^ 2 + C (θ.b ^ 2) * X 1 ^ 2

theorem xi1Poly_def (θ : ChargeParams K) :
    xi1Poly θ = (C θ.a * X 1 + C θ.zeta2 * X 0) ^ 2 + C (θ.b ^ 2) * X 1 ^ 2 := rfl

/-- Quadratic polynomial `ξ₂(g) = ((a - 1) g - ζ₁)² + b² g²`. -/
noncomputable def xi2Poly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  ((C θ.a - 1) * X 1 - C θ.zeta1) ^ 2 + C (θ.b ^ 2) * X 1 ^ 2

theorem xi2Poly_def (θ : ChargeParams K) :
    xi2Poly θ = ((C θ.a - 1) * X 1 - C θ.zeta1) ^ 2 + C (θ.b ^ 2) * X 1 ^ 2 := rfl

/-- Quadratic polynomial `ξ₃(f) = ((a - 1) ζ₂ f + a ζ₁)² + b² (ζ₂ f + ζ₁)²`. -/
noncomputable def xi3Poly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  ((C θ.a - 1) * C θ.zeta2 * X 0 + C (θ.a * θ.zeta1)) ^ 2 +
    C (θ.b ^ 2) * (C θ.zeta2 * X 0 + C θ.zeta1) ^ 2

theorem xi3Poly_def (θ : ChargeParams K) :
    xi3Poly θ = ((C θ.a - 1) * C θ.zeta2 * X 0 + C (θ.a * θ.zeta1)) ^ 2 +
      C (θ.b ^ 2) * (C θ.zeta2 * X 0 + C θ.zeta1) ^ 2 := rfl

/-- Separated numerator polynomial `π(f) = (α + 1) f ξ₃'(f) - ξ₃(f)`. -/
noncomputable def piPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  C (θ.alpha + 1) * X 0 * pderiv 0 (xi3Poly θ) - xi3Poly θ

theorem piPoly_def (θ : ChargeParams K) :
    piPoly θ = C (θ.alpha + 1) * X 0 * pderiv 0 (xi3Poly θ) - xi3Poly θ := rfl

/-- Separated numerator polynomial `σ(g) = (α + 1) g ξ₂'(g) - ξ₂(g)`. -/
noncomputable def sigmaPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  C (θ.alpha + 1) * X 1 * pderiv 1 (xi2Poly θ) - xi2Poly θ

theorem sigmaPoly_def (θ : ChargeParams K) :
    sigmaPoly θ = C (θ.alpha + 1) * X 1 * pderiv 1 (xi2Poly θ) - xi2Poly θ := rfl

/-- Cleared contact polynomial `QPoly` (`(α + 1)² Q` in the paper). -/
noncomputable def QPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  (xi1Poly θ - C (θ.alpha + 1) * X 0 * pderiv 0 (xi1Poly θ)) * (-sigmaPoly θ) * xi3Poly θ -
    C (θ.alpha + 1) * (pderiv 1 (xi2Poly θ) * xi1Poly θ - xi2Poly θ * pderiv 1 (xi1Poly θ)) *
      X 1 * piPoly θ

theorem QPoly_def (θ : ChargeParams K) :
    QPoly θ =
      (xi1Poly θ - C (θ.alpha + 1) * X 0 * pderiv 0 (xi1Poly θ)) * (-sigmaPoly θ) * xi3Poly θ -
        C (θ.alpha + 1) * (pderiv 1 (xi2Poly θ) * xi1Poly θ - xi2Poly θ * pderiv 1 (xi1Poly θ)) *
          X 1 * piPoly θ := rfl

/-- Cleared second contact polynomial `RPoly` (`(α + 1)³ R` in the paper). -/
noncomputable def RPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  X 0 * pderiv 0 (QPoly θ) * (-sigmaPoly θ) * xi3Poly θ -
    X 1 * pderiv 1 (QPoly θ) * piPoly θ * xi2Poly θ

theorem RPoly_def (θ : ChargeParams K) :
    RPoly θ =
      X 0 * pderiv 0 (QPoly θ) * (-sigmaPoly θ) * xi3Poly θ -
        X 1 * pderiv 1 (QPoly θ) * piPoly θ * xi2Poly θ := rfl

/-- Explicit 7-term remainder polynomial `Q₁(f, g)` in
`QPoly + (1 + 2α) ξ₁ ξ₂ ξ₃ = (α + 1)² f g Q₁`. -/
noncomputable def Q1Poly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  let r0 := θ.a ^ 2 + θ.b ^ 2
  let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
  C (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2) *
    (C (r0 * θ.zeta1 ^ 2) * X 1 +
     C (r0 * θ.zeta1) * X 1 ^ 2 +
     C (θ.zeta1 ^ 2 * θ.zeta2) * X 0 +
     C ((r0 + r1 + 1) * θ.zeta1 * θ.zeta2) * X 0 * X 1 +
     C (r1 * θ.zeta2) * X 0 * X 1 ^ 2 +
     C (θ.zeta1 * θ.zeta2 ^ 2) * X 0 ^ 2 +
     C (r1 * θ.zeta2 ^ 2) * X 0 ^ 2 * X 1)

theorem Q1Poly_def (θ : ChargeParams K) :
    Q1Poly θ =
      let r0 := θ.a ^ 2 + θ.b ^ 2
      let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
      C (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2) *
        (C (r0 * θ.zeta1 ^ 2) * X 1 +
         C (r0 * θ.zeta1) * X 1 ^ 2 +
         C (θ.zeta1 ^ 2 * θ.zeta2) * X 0 +
         C ((r0 + r1 + 1) * θ.zeta1 * θ.zeta2) * X 0 * X 1 +
         C (r1 * θ.zeta2) * X 0 * X 1 ^ 2 +
         C (θ.zeta1 * θ.zeta2 ^ 2) * X 0 ^ 2 +
         C (r1 * θ.zeta2 ^ 2) * X 0 ^ 2 * X 1) := rfl

/-- Helper: `pderiv 0 (xi1Poly θ)`. -/
@[simp, grind =]
theorem pderiv_zero_xi1Poly (θ : ChargeParams K) :
    pderiv 0 (xi1Poly θ) = 2 * C θ.zeta2 * (C θ.a * X 1 + C θ.zeta2 * X 0) := by
  simp only [xi1Poly, map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne one_ne_zero, Nat.reduceSub, pow_one]
  ring

/-- Helper: `pderiv 1 (xi1Poly θ)`. -/
@[simp, grind =]
theorem pderiv_one_xi1Poly (θ : ChargeParams K) :
    pderiv 1 (xi1Poly θ) =
      2 * C θ.a * (C θ.a * X 1 + C θ.zeta2 * X 0) + 2 * C (θ.b ^ 2) * X 1 := by
  simp only [xi1Poly, map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne zero_ne_one, Nat.reduceSub, pow_one]
  ring

/-- Helper: `pderiv 0 (xi2Poly θ)`. -/
@[simp, grind =]
theorem pderiv_zero_xi2Poly (θ : ChargeParams K) : pderiv 0 (xi2Poly θ) = 0 := by
  simp only [xi2Poly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C,
    pderiv_one, pderiv_X_of_ne one_ne_zero, zero_mul, mul_zero, add_zero, sub_zero]

/-- Helper: `pderiv 1 (xi2Poly θ)`. -/
@[simp, grind =]
theorem pderiv_one_xi2Poly (θ : ChargeParams K) :
    pderiv 1 (xi2Poly θ) =
      2 * (C θ.a - 1) * ((C θ.a - 1) * X 1 - C θ.zeta1) + 2 * C (θ.b ^ 2) * X 1 := by
  simp only [xi2Poly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C,
    pderiv_one, pderiv_X_self, Nat.reduceSub, pow_one]
  ring

/-- Helper: `pderiv 0 (xi3Poly θ)`. -/
@[simp, grind =]
theorem pderiv_zero_xi3Poly (θ : ChargeParams K) :
    pderiv 0 (xi3Poly θ) =
      2 * (C θ.a - 1) * C θ.zeta2 * ((C θ.a - 1) * C θ.zeta2 * X 0 + C (θ.a * θ.zeta1)) +
        2 * C (θ.b ^ 2) * C θ.zeta2 * (C θ.zeta2 * X 0 + C θ.zeta1) := by
  simp only [xi3Poly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C,
    pderiv_one, pderiv_X_self, Nat.reduceSub, pow_one]
  ring

/-- Helper: `pderiv 1 (xi3Poly θ)`. -/
@[simp, grind =]
theorem pderiv_one_xi3Poly (θ : ChargeParams K) : pderiv 1 (xi3Poly θ) = 0 := by
  simp only [xi3Poly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C,
    pderiv_one, pderiv_X_of_ne zero_ne_one, zero_mul, mul_zero, add_zero, sub_zero]

private theorem xi1Poly_expanded (θ : ChargeParams K) :
    xi1Poly θ = C (θ.zeta2 ^ 2) * X 0 ^ 2 + C (2 * θ.a * θ.zeta2) * X 0 * X 1 +
      C (θ.a ^ 2 + θ.b ^ 2) * X 1 ^ 2 := by
  rw [xi1Poly_def]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem xi2Poly_expanded (θ : ChargeParams K) :
    xi2Poly θ = C ((θ.a - 1) ^ 2 + θ.b ^ 2) * X 1 ^ 2 +
      C (-2 * (θ.a - 1) * θ.zeta1) * X 1 + C (θ.zeta1 ^ 2) := by
  rw [xi2Poly_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

private theorem xi3Poly_expanded (θ : ChargeParams K) :
    xi3Poly θ = C (((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) * X 0 ^ 2 +
      C (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) * X 0 +
      C ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) := by
  rw [xi3Poly_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- **GNS Identity**:
`QPoly θ + (1 + 2α) ξ₁(f, g) ξ₂(g) ξ₃(f) = (α + 1)² f g Q₁(f, g)`. -/
theorem GNS_identity (θ : ChargeParams K) :
    QPoly θ + C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ =
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
  rw [QPoly_def, piPoly_def, sigmaPoly_def]
  simp only [pderiv_zero_xi1Poly, pderiv_one_xi1Poly, pderiv_one_xi2Poly, pderiv_zero_xi3Poly]
  rw [xi1Poly_expanded, xi2Poly_expanded, xi3Poly_expanded, Q1Poly_def]
  dsimp only
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

/-- Bidegree-`(2, 2)` multiplier polynomial `q_bound` used in the Bernstein--Kushnirenko
reduction `R̃ = R - q_bound Q`. -/
noncomputable def qBoundPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  let A := ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2
  let B := 2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2
  let C0 := (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2
  let Ah := (θ.a - 1) ^ 2 + θ.b ^ 2
  let Bh := -2 * (θ.a - 1) * θ.zeta1
  let Ch := θ.zeta1 ^ 2
  C (2 * C0 * Ch) +
    C (3 * B * Ch) * X 0 +
    C (4 * A * Ch) * X 0 ^ 2 +
    C (3 * C0 * Bh) * X 1 -
    C ((6 * θ.alpha + 1) * A * Bh) * X 0 ^ 2 * X 1 +
    C (4 * C0 * Ah) * X 1 ^ 2 -
    C ((6 * θ.alpha + 1) * B * Ah) * X 0 * X 1 ^ 2 -
    C ((12 * θ.alpha + 6) * A * Ah) * X 0 ^ 2 * X 1 ^ 2

theorem qBoundPoly_def (θ : ChargeParams K) :
    qBoundPoly θ =
      let A := ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2
      let B := 2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2
      let C0 := (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2
      let Ah := (θ.a - 1) ^ 2 + θ.b ^ 2
      let Bh := -2 * (θ.a - 1) * θ.zeta1
      let Ch := θ.zeta1 ^ 2
      C (2 * C0 * Ch) +
        C (3 * B * Ch) * X 0 +
        C (4 * A * Ch) * X 0 ^ 2 +
        C (3 * C0 * Bh) * X 1 -
        C ((6 * θ.alpha + 1) * A * Bh) * X 0 ^ 2 * X 1 +
        C (4 * C0 * Ah) * X 1 ^ 2 -
        C ((6 * θ.alpha + 1) * B * Ah) * X 0 * X 1 ^ 2 -
        C ((12 * θ.alpha + 6) * A * Ah) * X 0 ^ 2 * X 1 ^ 2 := rfl

/-- Reduced polynomial `R̃ = RPoly - qBoundPoly * QPoly`. -/
noncomputable def RTildePoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  RPoly θ - qBoundPoly θ * QPoly θ

theorem RTildePoly_eq (θ : ChargeParams K) :
    RTildePoly θ = RPoly θ - qBoundPoly θ * QPoly θ := rfl

/-- Explicit degree-3 helper polynomial `B_hat(f, g)` factoring the leading part of `RTildePoly`
as `- (1 + 2α) f g ξ₂(g) ξ₃(f) B_hat(f, g)`. -/
noncomputable def BHatPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  let r0 := θ.a ^ 2 + θ.b ^ 2
  let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
  let al1 := θ.alpha + 1
  let c01 := -4 * al1 * θ.b ^ 2 * r0 * θ.zeta1 ^ 3 * θ.zeta2
  let c10 := -4 * al1 * θ.b ^ 2 * θ.zeta1 ^ 3 * θ.zeta2 ^ 2
  let c12 := -4 * al1 * θ.b ^ 2 * r1 * θ.zeta1 * θ.zeta2 ^ 2
  let c21 := -4 * al1 * θ.b ^ 2 * r1 * θ.zeta1 * θ.zeta2 ^ 3
  let k20 := θ.a * (3 * θ.alpha - 1) * r1 - 4 * θ.alpha * θ.b ^ 2
  let c20 := 4 * θ.zeta1 ^ 2 * θ.zeta2 ^ 3 * k20
  let c02 := 4 * θ.zeta1 ^ 2 * θ.zeta2 * r0 * k20
  let c11 := -8 * θ.zeta1 ^ 2 * θ.zeta2 ^ 2 *
    (θ.a ^ 2 * (1 - 3 * θ.alpha) * r1 +
      θ.b ^ 2 * (r1 + θ.alpha * (θ.a ^ 2 + 2 * θ.a + 1 + θ.b ^ 2)))
  C c01 * X 1 + C c02 * X 1 ^ 2 + C c10 * X 0 + C c11 * X 0 * X 1 +
    C c12 * X 0 * X 1 ^ 2 + C c20 * X 0 ^ 2 + C c21 * X 0 ^ 2 * X 1

theorem BHatPoly_def (θ : ChargeParams K) :
    BHatPoly θ =
      let r0 := θ.a ^ 2 + θ.b ^ 2
      let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
      let al1 := θ.alpha + 1
      let c01 := -4 * al1 * θ.b ^ 2 * r0 * θ.zeta1 ^ 3 * θ.zeta2
      let c10 := -4 * al1 * θ.b ^ 2 * θ.zeta1 ^ 3 * θ.zeta2 ^ 2
      let c12 := -4 * al1 * θ.b ^ 2 * r1 * θ.zeta1 * θ.zeta2 ^ 2
      let c21 := -4 * al1 * θ.b ^ 2 * r1 * θ.zeta1 * θ.zeta2 ^ 3
      let k20 := θ.a * (3 * θ.alpha - 1) * r1 - 4 * θ.alpha * θ.b ^ 2
      let c20 := 4 * θ.zeta1 ^ 2 * θ.zeta2 ^ 3 * k20
      let c02 := 4 * θ.zeta1 ^ 2 * θ.zeta2 * r0 * k20
      let c11 := -8 * θ.zeta1 ^ 2 * θ.zeta2 ^ 2 *
        (θ.a ^ 2 * (1 - 3 * θ.alpha) * r1 +
          θ.b ^ 2 * (r1 + θ.alpha * (θ.a ^ 2 + 2 * θ.a + 1 + θ.b ^ 2)))
      C c01 * X 1 + C c02 * X 1 ^ 2 + C c10 * X 0 + C c11 * X 0 * X 1 +
        C c12 * X 0 * X 1 ^ 2 + C c20 * X 0 ^ 2 + C c21 * X 0 ^ 2 * X 1 := rfl

/-- Explicit quotient polynomial `R̂(f, g)` of total degree `≤ 7` and bidegree `≤ (4, 4)`
satisfying `RTildePoly θ = f * g * RHatPoly θ`. -/
noncomputable def RHatPoly (θ : ChargeParams K) : MvPolynomial (Fin 2) K :=
  -C (1 + 2 * θ.alpha) * xi2Poly θ * xi3Poly θ * BHatPoly θ +
    C ((θ.alpha + 1) ^ 2) *
      ((Q1Poly θ + X 0 * pderiv 0 (Q1Poly θ)) * (-sigmaPoly θ) * xi3Poly θ -
       (Q1Poly θ + X 1 * pderiv 1 (Q1Poly θ)) * piPoly θ * xi2Poly θ -
       qBoundPoly θ * Q1Poly θ)

theorem RHatPoly_def (θ : ChargeParams K) :
    RHatPoly θ =
      -C (1 + 2 * θ.alpha) * xi2Poly θ * xi3Poly θ * BHatPoly θ +
        C ((θ.alpha + 1) ^ 2) *
          ((Q1Poly θ + X 0 * pderiv 0 (Q1Poly θ)) * (-sigmaPoly θ) * xi3Poly θ -
           (Q1Poly θ + X 1 * pderiv 1 (Q1Poly θ)) * piPoly θ * xi2Poly θ -
           qBoundPoly θ * Q1Poly θ) := rfl

/-- Partial derivative `∂_f Q₁(f, g)`. -/
theorem pderiv_zero_Q1Poly (θ : ChargeParams K) :
    pderiv 0 (Q1Poly θ) =
      let r0 := θ.a ^ 2 + θ.b ^ 2
      let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
      C (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2) *
        (C (θ.zeta1 ^ 2 * θ.zeta2) +
         C ((r0 + r1 + 1) * θ.zeta1 * θ.zeta2) * X 1 +
         C (r1 * θ.zeta2) * X 1 ^ 2 +
         2 * C (θ.zeta1 * θ.zeta2 ^ 2) * X 0 +
         2 * C (r1 * θ.zeta2 ^ 2) * X 0 * X 1) := by
  simp only [Q1Poly, map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne one_ne_zero, Nat.reduceSub, pow_one]
  ring

/-- Partial derivative `∂_g Q₁(f, g)`. -/
theorem pderiv_one_Q1Poly (θ : ChargeParams K) :
    pderiv 1 (Q1Poly θ) =
      let r0 := θ.a ^ 2 + θ.b ^ 2
      let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
      C (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2) *
        (C (r0 * θ.zeta1 ^ 2) +
         2 * C (r0 * θ.zeta1) * X 1 +
         C ((r0 + r1 + 1) * θ.zeta1 * θ.zeta2) * X 0 +
         2 * C (r1 * θ.zeta2) * X 0 * X 1 +
         C (r1 * θ.zeta2 ^ 2) * X 0 ^ 2) := by
  simp only [Q1Poly, map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne zero_ne_one, Nat.reduceSub, pow_one]
  ring

/-- Partial derivative `∂_f Q(f, g)`. -/
theorem pderiv_zero_QPoly (θ : ChargeParams K) :
    pderiv 0 (QPoly θ) =
      -C (1 + 2 * θ.alpha) * (pderiv 0 (xi1Poly θ) * xi2Poly θ * xi3Poly θ +
        xi1Poly θ * xi2Poly θ * pderiv 0 (xi3Poly θ)) +
      C ((θ.alpha + 1) ^ 2) * X 1 * (Q1Poly θ + X 0 * pderiv 0 (Q1Poly θ)) := by
  have h1 : QPoly θ = -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
    linear_combination GNS_identity θ
  rw [h1]
  simp only [map_add, map_neg, pderiv_mul, pderiv_C, pderiv_zero_xi2Poly, pderiv_X_self,
    pderiv_X_of_ne one_ne_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  ring

/-- Partial derivative `∂_g Q(f, g)`. -/
theorem pderiv_one_QPoly (θ : ChargeParams K) :
    pderiv 1 (QPoly θ) =
      -C (1 + 2 * θ.alpha) * (pderiv 1 (xi1Poly θ) * xi2Poly θ * xi3Poly θ +
        xi1Poly θ * pderiv 1 (xi2Poly θ) * xi3Poly θ) +
      C ((θ.alpha + 1) ^ 2) * X 0 * (Q1Poly θ + X 1 * pderiv 1 (Q1Poly θ)) := by
  have h1 : QPoly θ = -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
    linear_combination GNS_identity θ
  rw [h1]
  simp only [map_add, map_neg, pderiv_mul, pderiv_C, pderiv_one_xi3Poly, pderiv_X_self,
    pderiv_X_of_ne zero_ne_one, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  ring

private theorem piPoly_expanded (θ : ChargeParams K) :
    piPoly θ = C ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) * X 0 ^ 2 +
      C (θ.alpha * 2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) * X 0 -
      C ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) := by
  rw [piPoly_def, xi3Poly_expanded]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self, Nat.reduceSub, pow_one]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

private theorem sigmaPoly_expanded (θ : ChargeParams K) :
    sigmaPoly θ = C ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2)) * X 1 ^ 2 +
      C (θ.alpha * (-2 * (θ.a - 1) * θ.zeta1)) * X 1 - C (θ.zeta1 ^ 2) := by
  rw [sigmaPoly_def, xi2Poly_expanded]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self, Nat.reduceSub, pow_one]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

private theorem bhat_factor_identity (θ : ChargeParams K) :
    X 0 * pderiv 0 (xi1Poly θ) * (-sigmaPoly θ) * xi3Poly θ +
      X 0 * xi1Poly θ * (-sigmaPoly θ) * pderiv 0 (xi3Poly θ) -
      X 1 * pderiv 1 (xi1Poly θ) * piPoly θ * xi2Poly θ -
      X 1 * xi1Poly θ * piPoly θ * pderiv 1 (xi2Poly θ) -
      qBoundPoly θ * xi1Poly θ =
      X 0 * X 1 * BHatPoly θ := by
  rw [xi1Poly_expanded, xi2Poly_expanded, xi3Poly_expanded, piPoly_expanded, sigmaPoly_expanded,
    qBoundPoly_def]
  dsimp [BHatPoly]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
    pderiv_X_of_ne zero_ne_one, pderiv_X_of_ne one_ne_zero, Nat.reduceSub, pow_one]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

/-- **Bernstein--Kushnirenko Divisibility Identity**:
`RTildePoly θ = f * g * RHatPoly θ` identically over any commutative ring `K`. -/
theorem RTildePoly_eq_mul_RHatPoly (θ : ChargeParams K) :
    RTildePoly θ = X 0 * X 1 * RHatPoly θ := by
  have hQ : QPoly θ = -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
    linear_combination GNS_identity θ
  rw [RTildePoly_eq, RPoly_def, pderiv_zero_QPoly, pderiv_one_QPoly, RHatPoly_def, hQ]
  have hB := bhat_factor_identity θ
  linear_combination -C (1 + 2 * θ.alpha) * xi2Poly θ * xi3Poly θ * hB

/-! ### 4. Total degree and coordinate degree bounds -/

private theorem totalDegree_neg_eq (p : MvPolynomial (Fin 2) K) :
    (-p).totalDegree = p.totalDegree := by
  have hs : (-p).support = p.support := by ext m; simp
  rw [totalDegree, totalDegree, hs]

private theorem degreeOf_neg_eq (p : MvPolynomial (Fin 2) K) (j : Fin 2) :
    (-p).degreeOf j = p.degreeOf j := by
  have hs : (-p).support = p.support := by ext m; simp
  rw [degreeOf_eq_sup, degreeOf_eq_sup, hs]

private theorem totalDegree_sub_le (p q : MvPolynomial (Fin 2) K) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add p (-q)).trans_eq (by rw [totalDegree_neg_eq])

private theorem degreeOf_sub_le (p q : MvPolynomial (Fin 2) K) (j : Fin 2) :
    (p - q).degreeOf j ≤ max (p.degreeOf j) (q.degreeOf j) := by
  rw [sub_eq_add_neg]
  exact (degreeOf_add_le j p (-q)).trans_eq (by rw [degreeOf_neg_eq])

private theorem totalDegree_C_mul_le (c : K) (p : MvPolynomial (Fin 2) K) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul (C c) p).trans (by simp)

private theorem totalDegree_X_le_one (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

/-- Total degree of `pderiv i P` is at most `P.totalDegree - 1`. -/
theorem totalDegree_pderiv_le (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  change m.sum (fun _ e ↦ e) ≤ P.totalDegree - 1
  omega

/-- Partial degree of `pderiv i P` in variable `j` drops by `1` when `i = j`. -/
theorem degreeOf_pderiv_le (i j : Fin 2) (P : MvPolynomial (Fin 2) K) :
    (pderiv i P).degreeOf j ≤ if i = j then P.degreeOf j - 1 else P.degreeOf j := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := le_degreeOf_of_mem_support j hmem
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hle
  split_ifs with hij
  · subst hij; simp at hle; omega
  · have hne : i ≠ j := hij
    simp [hne] at hle; omega

private theorem totalDegree_C_mul_X_pow_le (c : K) (i : Fin 2) (k d : ℕ) (hk : k ≤ d) :
    (C c * (X i : MvPolynomial (Fin 2) K) ^ k).totalDegree ≤ d := by
  refine (totalDegree_C_mul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  have hx := Nat.mul_le_mul_left k (totalDegree_X_le_one (K := K) i); omega

private theorem totalDegree_C_mul_X0_X1_le (c : K) (a b d : ℕ) (hd : a + b ≤ d) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) ^ a * (X 1 : MvPolynomial (Fin 2) K) ^ b).totalDegree ≤
      d := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_C_mul_X_pow_le c 0 a a le_rfl
  have h2 := totalDegree_C_mul_X_pow_le (1 : K) 1 b b le_rfl
  rw [map_one, one_mul] at h2; omega

private theorem totalDegree_C_mul_X_le (c : K) (i : Fin 2) (d : ℕ) (hd : 1 ≤ d) :
    (C c * (X i : MvPolynomial (Fin 2) K)).totalDegree ≤ d := by
  simpa only [pow_one] using totalDegree_C_mul_X_pow_le c i 1 d hd

private theorem totalDegree_C_mul_X0_mul_X1_le (c : K) (d : ℕ) (hd : 2 ≤ d) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) * (X 1 : MvPolynomial (Fin 2) K)).totalDegree ≤ d := by
  simpa only [pow_one] using totalDegree_C_mul_X0_X1_le c 1 1 d hd

private theorem totalDegree_C_mul_X0_sq_mul_X1_le (c : K) (d : ℕ) (hd : 3 ≤ d) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) ^ 2 * (X 1 : MvPolynomial (Fin 2) K)).totalDegree ≤
      d := by
  simpa only [pow_one] using totalDegree_C_mul_X0_X1_le c 2 1 d hd

private theorem totalDegree_C_mul_X0_mul_X1_sq_le (c : K) (d : ℕ) (hd : 3 ≤ d) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) * (X 1 : MvPolynomial (Fin 2) K) ^ 2).totalDegree ≤
      d := by
  simpa only [pow_one] using totalDegree_C_mul_X0_X1_le c 1 2 d hd

private theorem degreeOf_X_le_one (i j : Fin 2) :
    (X i : MvPolynomial (Fin 2) K).degreeOf j ≤ if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hnt : Nontrivial K
    · simp
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have h0 : (X i : MvPolynomial (Fin 2) K) = 0 := Subsingleton.elim _ _
      simp [h0]
  · simp [hij, degreeOf_X_of_ne (Ne.symm hij)]

private theorem degreeOf_C_mul_X_pow_le (c : K) (i j : Fin 2) (k : ℕ) :
    (C c * (X i : MvPolynomial (Fin 2) K) ^ k).degreeOf j ≤ if i = j then k else 0 := by
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
  have hx := Nat.mul_le_mul_left k (degreeOf_X_le_one (K := K) i j)
  split_ifs with h
  · subst h; simp only [↓reduceIte, mul_one] at hx; exact hx
  · simp only [h, ↓reduceIte, mul_zero] at hx; exact hx

private theorem degreeOf_C_mul_X_pow_le_two (c : K) (i j : Fin 2) (k : ℕ) (hk : k ≤ 2) :
    (C c * (X i : MvPolynomial (Fin 2) K) ^ k).degreeOf j ≤ 2 := by
  refine (degreeOf_C_mul_X_pow_le c i j k).trans ?_; split_ifs <;> omega

private theorem degreeOf_C_mul_X0_X1_le_two (c : K) (j : Fin 2) (a b : ℕ) (ha : a ≤ 2)
    (hb : b ≤ 2) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) ^ a * (X 1 : MvPolynomial (Fin 2) K) ^ b).degreeOf j ≤
      2 := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  have h1 := degreeOf_C_mul_X_pow_le c 0 j a
  have h2 := degreeOf_C_mul_X_pow_le (1 : K) 1 j b; rw [map_one, one_mul] at h2
  fin_cases j <;> simp at h1 h2 ⊢ <;> omega

private theorem degreeOf_C_mul_X_le_two (c : K) (i j : Fin 2) :
    (C c * (X i : MvPolynomial (Fin 2) K)).degreeOf j ≤ 2 := by
  simpa only [pow_one] using degreeOf_C_mul_X_pow_le_two c i j 1 (by omega)

private theorem degreeOf_C_mul_X0_mul_X1_le_two (c : K) (j : Fin 2) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) * (X 1 : MvPolynomial (Fin 2) K)).degreeOf j ≤ 2 := by
  simpa only [pow_one] using degreeOf_C_mul_X0_X1_le_two c j 1 1 (by omega) (by omega)

private theorem degreeOf_C_mul_X0_sq_mul_X1_le_two (c : K) (j : Fin 2) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) ^ 2 * (X 1 : MvPolynomial (Fin 2) K)).degreeOf j ≤ 2 := by
  simpa only [pow_one] using degreeOf_C_mul_X0_X1_le_two c j 2 1 le_rfl (by omega)

private theorem degreeOf_C_mul_X0_mul_X1_sq_le_two (c : K) (j : Fin 2) :
    (C c * (X 0 : MvPolynomial (Fin 2) K) * (X 1 : MvPolynomial (Fin 2) K) ^ 2).degreeOf j ≤ 2 := by
  simpa only [pow_one] using degreeOf_C_mul_X0_X1_le_two c j 1 2 (by omega) le_rfl

private theorem totalDegree_xi1Poly_le (θ : ChargeParams K) : (xi1Poly θ).totalDegree ≤ 2 := by
  rw [xi1Poly_expanded]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact totalDegree_C_mul_X_pow_le _ 0 2 2 le_rfl
  · exact totalDegree_C_mul_X0_mul_X1_le _ 2 le_rfl
  · exact totalDegree_C_mul_X_pow_le _ 1 2 2 le_rfl

private theorem totalDegree_xi2Poly_le (θ : ChargeParams K) : (xi2Poly θ).totalDegree ≤ 2 := by
  rw [xi2Poly_expanded]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact totalDegree_C_mul_X_pow_le _ 1 2 2 le_rfl
  · exact totalDegree_C_mul_X_le _ 1 2 (by omega)
  · exact (totalDegree_C _).trans_le (by omega)

private theorem totalDegree_xi3Poly_le (θ : ChargeParams K) : (xi3Poly θ).totalDegree ≤ 2 := by
  rw [xi3Poly_expanded]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact totalDegree_C_mul_X_pow_le _ 0 2 2 le_rfl
  · exact totalDegree_C_mul_X_le _ 0 2 (by omega)
  · exact (totalDegree_C _).trans_le (by omega)

private theorem degreeOf_zero_xi2Poly (θ : ChargeParams K) : (xi2Poly θ).degreeOf 0 = 0 := by
  rw [xi2Poly_expanded]
  have h1 := degreeOf_C_mul_X_pow_le ((θ.a - 1) ^ 2 + θ.b ^ 2) 1 (0 : Fin 2) 2
  have h2 := degreeOf_C_mul_X_pow_le (-2 * (θ.a - 1) * θ.zeta1) 1 (0 : Fin 2) 1
  simp only [one_ne_zero, ↓reduceIte, pow_one] at h1 h2
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le (0 : Fin 2) _ _).trans
    (max_le ((degreeOf_add_le (0 : Fin 2) _ _).trans (max_le h1 h2))
      (degreeOf_C (θ.zeta1 ^ 2) (0 : Fin 2)).le))

private theorem degreeOf_one_xi3Poly (θ : ChargeParams K) : (xi3Poly θ).degreeOf 1 = 0 := by
  rw [xi3Poly_expanded]
  have h1 := degreeOf_C_mul_X_pow_le (((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) 0 (1 : Fin 2) 2
  have h2 := degreeOf_C_mul_X_pow_le
    (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) 0 (1 : Fin 2) 1
  simp only [zero_ne_one, ↓reduceIte, pow_one] at h1 h2
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le (1 : Fin 2) _ _).trans
    (max_le ((degreeOf_add_le (1 : Fin 2) _ _).trans (max_le h1 h2))
      (degreeOf_C ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) (1 : Fin 2)).le))

private theorem totalDegree_piPoly_le (θ : ChargeParams K) : (piPoly θ).totalDegree ≤ 2 := by
  rw [piPoly_expanded]
  refine (totalDegree_sub_le _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact totalDegree_C_mul_X_pow_le _ 0 2 2 le_rfl
  · exact totalDegree_C_mul_X_le _ 0 2 (by omega)
  · exact (totalDegree_C _).trans_le (by omega)

private theorem totalDegree_sigmaPoly_le (θ : ChargeParams K) : (sigmaPoly θ).totalDegree ≤ 2 := by
  rw [sigmaPoly_expanded]
  refine (totalDegree_sub_le _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact totalDegree_C_mul_X_pow_le _ 1 2 2 le_rfl
  · exact totalDegree_C_mul_X_le _ 1 2 (by omega)
  · exact (totalDegree_C _).trans_le (by omega)

private theorem degreeOf_zero_sigmaPoly (θ : ChargeParams K) : (sigmaPoly θ).degreeOf 0 = 0 := by
  rw [sigmaPoly_expanded]
  have h1 := degreeOf_C_mul_X_pow_le
    ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2)) 1 (0 : Fin 2) 2
  have h2 := degreeOf_C_mul_X_pow_le (θ.alpha * (-2 * (θ.a - 1) * θ.zeta1)) 1 (0 : Fin 2) 1
  simp only [one_ne_zero, ↓reduceIte, pow_one] at h1 h2
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ (0 : Fin 2)).trans
    (max_le ((degreeOf_add_le (0 : Fin 2) _ _).trans (max_le h1 h2))
      (degreeOf_C (θ.zeta1 ^ 2) (0 : Fin 2)).le))

private theorem degreeOf_one_piPoly (θ : ChargeParams K) : (piPoly θ).degreeOf 1 = 0 := by
  rw [piPoly_expanded]
  have h1 := degreeOf_C_mul_X_pow_le
    ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) 0 (1 : Fin 2) 2
  have h2 := degreeOf_C_mul_X_pow_le
    (θ.alpha * 2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) 0 (1 : Fin 2) 1
  simp only [zero_ne_one, ↓reduceIte, pow_one] at h1 h2
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ (1 : Fin 2)).trans
    (max_le ((degreeOf_add_le (1 : Fin 2) _ _).trans (max_le h1 h2))
      (degreeOf_C ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) (1 : Fin 2)).le))

private theorem totalDegree_Q1Poly_le (θ : ChargeParams K) : (Q1Poly θ).totalDegree ≤ 3 := by
  rw [Q1Poly_def]; dsimp only
  refine (totalDegree_C_mul_le _ _).trans ?_
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X0_sq_mul_X1_le _ 3 le_rfl))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_pow_le _ 0 2 3 (by omega)))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X0_mul_X1_sq_le _ 3 le_rfl))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X0_mul_X1_le _ 3 (by omega)))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_le _ 0 3 (by omega)))
  exact (totalDegree_add _ _).trans (max_le
    (totalDegree_C_mul_X_le _ 1 3 (by omega)) (totalDegree_C_mul_X_pow_le _ 1 2 3 (by omega)))

/-- Total degree bound: `(QPoly θ).totalDegree ≤ 6` over any commutative ring `K`. -/
theorem totalDegree_QPoly_le (θ : ChargeParams K) : (QPoly θ).totalDegree ≤ 6 := by
  have hQ : QPoly θ = -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
    linear_combination GNS_identity θ
  rw [hQ]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    refine add_le_add ((totalDegree_mul _ _).trans ?_) (totalDegree_xi3Poly_le θ)
    refine add_le_add ?_ (totalDegree_xi2Poly_le θ)
    rw [← map_neg]
    exact (totalDegree_C_mul_le _ _).trans (totalDegree_xi1Poly_le θ)
  · refine (totalDegree_mul _ _).trans ?_
    have hpre := totalDegree_C_mul_X0_mul_X1_le ((θ.alpha + 1) ^ 2) 2 le_rfl
    exact (add_le_add hpre (totalDegree_Q1Poly_le θ)).trans (by omega)

private theorem degreeOf_Q1Poly_le (θ : ChargeParams K) (j : Fin 2) :
    (Q1Poly θ).degreeOf j ≤ 2 := by
  rw [Q1Poly_def]; dsimp only
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X0_sq_mul_X1_le_two _ j))
  refine (degreeOf_add_le _ _ _).trans
    (max_le ?_ (degreeOf_C_mul_X_pow_le_two _ 0 j 2 (by omega)))
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X0_mul_X1_sq_le_two _ j))
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X0_mul_X1_le_two _ j))
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X_le_two _ 0 j))
  exact (degreeOf_add_le _ _ _).trans
    (max_le (degreeOf_C_mul_X_le_two _ 1 j) (degreeOf_C_mul_X_pow_le_two _ 1 j 2 (by omega)))

/-- Degree in `f = X 0` of `QPoly θ` is at most `4`. -/
theorem degreeOf_zero_QPoly_le (θ : ChargeParams K) : (QPoly θ).degreeOf 0 ≤ 4 := by
  have hQ : QPoly θ = -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
    linear_combination GNS_identity θ
  rw [hQ]
  refine (degreeOf_add_le (0 : Fin 2) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (0 : Fin 2) _ _).trans ?_
    refine add_le_add ((degreeOf_mul_le (0 : Fin 2) _ _).trans ?_)
      ((degreeOf_le_totalDegree _ _).trans (totalDegree_xi3Poly_le θ))
    have hxi2 : (xi2Poly θ).degreeOf (0 : Fin 2) = 0 := degreeOf_zero_xi2Poly θ
    refine add_le_add ?_ hxi2.le
    rw [← map_neg]
    exact (degreeOf_C_mul_le (xi1Poly θ) (0 : Fin 2) (-(1 + 2 * θ.alpha))).trans
      ((degreeOf_le_totalDegree (xi1Poly θ) (0 : Fin 2)).trans (totalDegree_xi1Poly_le θ))
  · refine (degreeOf_mul_le (0 : Fin 2) _ _).trans ?_
    exact add_le_add (degreeOf_C_mul_X0_mul_X1_le_two _ 0) (degreeOf_Q1Poly_le θ 0)

/-- Degree in `g = X 1` of `QPoly θ` is at most `4`. -/
theorem degreeOf_one_QPoly_le (θ : ChargeParams K) : (QPoly θ).degreeOf 1 ≤ 4 := by
  have hQ : QPoly θ = -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
      C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
    linear_combination GNS_identity θ
  rw [hQ]
  refine (degreeOf_add_le (1 : Fin 2) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
    have hxi3 : (xi3Poly θ).degreeOf (1 : Fin 2) = 0 := degreeOf_one_xi3Poly θ
    refine add_le_add ((degreeOf_mul_le (1 : Fin 2) _ _).trans ?_) hxi3.le
    refine add_le_add ?_
      ((degreeOf_le_totalDegree _ _).trans (totalDegree_xi2Poly_le θ))
    rw [← map_neg]
    exact (degreeOf_C_mul_le (xi1Poly θ) (1 : Fin 2) (-(1 + 2 * θ.alpha))).trans
      ((degreeOf_le_totalDegree (xi1Poly θ) (1 : Fin 2)).trans (totalDegree_xi1Poly_le θ))
  · refine (degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
    exact add_le_add (degreeOf_C_mul_X0_mul_X1_le_two _ 1) (degreeOf_Q1Poly_le θ 1)

/-- Lower Newton-polygon bound for `QPoly θ`: every monomial `(m 0, m 1)` in `(QPoly θ).support`
satisfies `2 ≤ m 0 + m 1`. -/
theorem QPoly_support_sum_ge_two (θ : ChargeParams K) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (QPoly θ).support) : 2 ≤ m 0 + m 1 := by
  by_contra hlt
  push Not at hlt
  have h0 : (QPoly θ).coeff m = 0 := by
    have h1 : QPoly θ =
        -C (1 + 2 * θ.alpha) * xi1Poly θ * xi2Poly θ * xi3Poly θ +
          C ((θ.alpha + 1) ^ 2) * X 0 * X 1 * Q1Poly θ := by
      linear_combination GNS_identity θ
    have hm01 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases hm01 with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
    · have hm_eq : m = 0 := by ext k; fin_cases k <;> simp [h0, h1']
      subst hm_eq
      rw [← constantCoeff_eq, ← eval_zero, h1]
      simp [xi1Poly_def]
    · have hm_eq : m = Finsupp.single 0 1 := by ext k; fin_cases k <;> simp [h0, h1']
      subst hm_eq
      have hp : (QPoly θ).coeff (Finsupp.single 0 1) = eval 0 (pderiv 0 (QPoly θ)) := by
        rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp
      rw [hp, pderiv_zero_QPoly]; simp [xi1Poly_def]
    · have hm_eq : m = Finsupp.single 1 1 := by ext k; fin_cases k <;> simp [h0, h1']
      subst hm_eq
      have hp : (QPoly θ).coeff (Finsupp.single 1 1) = eval 0 (pderiv 1 (QPoly θ)) := by
        rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp
      rw [hp, pderiv_one_QPoly]; simp [xi1Poly_def]
  exact mem_support_iff.mp hm h0

/-- Complete Newton-polygon containment for `QPoly θ`: every `(p, q) = (m 0, m 1)` in
`(QPoly θ).support` satisfies `2 ≤ p + q ≤ 6` and `p, q ≤ 4`. -/
theorem QPoly_support_mem_NP (θ : ChargeParams K) {m : Fin 2 →₀ ℕ} (hm : m ∈ (QPoly θ).support) :
    2 ≤ m 0 + m 1 ∧ m 0 + m 1 ≤ 6 ∧ m 0 ≤ 4 ∧ m 1 ≤ 4 := by
  have htot := le_totalDegree hm
  have hsum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hd0 := le_degreeOf_of_mem_support 0 hm
  have hd1 := le_degreeOf_of_mem_support 1 hm
  exact ⟨QPoly_support_sum_ge_two θ hm, hsum ▸ htot.trans (totalDegree_QPoly_le θ),
    hd0.trans (degreeOf_zero_QPoly_le θ), hd1.trans (degreeOf_one_QPoly_le θ)⟩

private theorem totalDegree_BHatPoly_le (θ : ChargeParams K) : (BHatPoly θ).totalDegree ≤ 3 := by
  dsimp [BHatPoly]
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X0_sq_mul_X1_le _ 3 le_rfl))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_pow_le _ 0 2 3 (by omega)))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X0_mul_X1_sq_le _ 3 le_rfl))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X0_mul_X1_le _ 3 (by omega)))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_le _ 0 3 (by omega)))
  exact (totalDegree_add _ _).trans (max_le
    (totalDegree_C_mul_X_le _ 1 3 (by omega)) (totalDegree_C_mul_X_pow_le _ 1 2 3 (by omega)))

private theorem degreeOf_BHatPoly_le (θ : ChargeParams K) (j : Fin 2) :
    (BHatPoly θ).degreeOf j ≤ 2 := by
  dsimp [BHatPoly]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X0_sq_mul_X1_le_two _ j))
  refine (degreeOf_add_le _ _ _).trans
    (max_le ?_ (degreeOf_C_mul_X_pow_le_two _ 0 j 2 (by omega)))
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X0_mul_X1_sq_le_two _ j))
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X0_mul_X1_le_two _ j))
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X_le_two _ 0 j))
  exact (degreeOf_add_le _ _ _).trans
    (max_le (degreeOf_C_mul_X_le_two _ 1 j) (degreeOf_C_mul_X_pow_le_two _ 1 j 2 (by omega)))

private theorem totalDegree_qBoundPoly_le (θ : ChargeParams K) :
    (qBoundPoly θ).totalDegree ≤ 4 := by
  rw [qBoundPoly_def]; dsimp only
  refine (totalDegree_sub_le _ _).trans
    (max_le ?_ (totalDegree_C_mul_X0_X1_le _ 2 2 4 le_rfl))
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_pow_le _ 1 2 4 (by omega)))
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_le _ 1 4 (by omega)))
      refine (totalDegree_add _ _).trans
        (max_le ?_ (totalDegree_C_mul_X_pow_le _ 0 2 4 (by omega)))
      refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_le _ 0 4 (by omega)))
      exact (totalDegree_C _).trans_le (by omega)
    · exact totalDegree_C_mul_X0_sq_mul_X1_le _ 4 (by omega)
  · exact totalDegree_C_mul_X0_mul_X1_sq_le _ 4 (by omega)

private theorem degreeOf_qBoundPoly_le (θ : ChargeParams K) (j : Fin 2) :
    (qBoundPoly θ).degreeOf j ≤ 2 := by
  rw [qBoundPoly_def]; dsimp only
  refine (degreeOf_sub_le _ _ _).trans
    (max_le ?_ (degreeOf_C_mul_X0_X1_le_two _ j 2 2 le_rfl le_rfl))
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_add_le _ _ _).trans
      (max_le ?_ (degreeOf_C_mul_X_pow_le_two _ 1 j 2 (by omega)))
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X_le_two _ 1 j))
      refine (degreeOf_add_le _ _ _).trans
        (max_le ?_ (degreeOf_C_mul_X_pow_le_two _ 0 j 2 (by omega)))
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ (degreeOf_C_mul_X_le_two _ 0 j))
      exact (degreeOf_C _ j).le.trans (by omega)
    · exact degreeOf_C_mul_X0_sq_mul_X1_le_two _ j
  · exact degreeOf_C_mul_X0_mul_X1_sq_le_two _ j

private theorem totalDegree_X_mul_pderiv_le (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    (X i * pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases hp : pderiv i P = 0
  · simp [hp]
  · refine (totalDegree_mul _ _).trans ?_
    have hd := totalDegree_pderiv_le i P
    have hpos : 1 ≤ P.totalDegree := by
      by_contra hlt
      push Not at hlt
      have h0 : P.totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C.mp h0] at hp
      exact hp pderiv_C
    have hx := totalDegree_X_le_one (K := K) i
    omega

private theorem degreeOf_X_mul_pderiv_le (i j : Fin 2) (P : MvPolynomial (Fin 2) K) :
    (X i * pderiv i P).degreeOf j ≤ P.degreeOf j := by
  by_cases hp : pderiv i P = 0
  · simp [hp]
  · refine (degreeOf_mul_le _ _ _).trans ?_
    have hx := degreeOf_X_le_one (K := K) i j
    have hd := degreeOf_pderiv_le i j P
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hx hd
      have hpos : 1 ≤ P.degreeOf i := by
        by_contra hlt
        push Not at hlt
        have h0 : P.degreeOf i = 0 := by omega
        have hnot : i ∉ P.vars := by
          intro hmem
          obtain ⟨m, hm1, hm2⟩ := (mem_vars_iff_mem_support _).mp hmem
          have hle := le_degreeOf_of_mem_support i hm1
          have hposm : 0 < m i := Finsupp.mem_support_iff.mp hm2 |> Nat.pos_of_ne_zero
          omega
        exact hp (pderiv_eq_zero_of_notMem_vars hnot)
      omega
    · simp only [hij, ↓reduceIte] at hx hd
      omega

/-- Total degree bound: `(RHatPoly θ).totalDegree ≤ 7` over any commutative ring `K`. -/
theorem totalDegree_RHatPoly_le (θ : ChargeParams K) : (RHatPoly θ).totalDegree ≤ 7 := by
  rw [RHatPoly_def]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    refine add_le_add ((totalDegree_mul _ _).trans ?_) (totalDegree_BHatPoly_le θ)
    refine add_le_add ?_ (totalDegree_xi3Poly_le θ)
    rw [← map_neg]
    exact (totalDegree_C_mul_le _ _).trans (totalDegree_xi2Poly_le θ)
  · refine (totalDegree_C_mul_le _ _).trans ?_
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine add_le_add ((totalDegree_mul _ _).trans ?_) (totalDegree_xi3Poly_le θ)
        have hq : (Q1Poly θ + X 0 * pderiv 0 (Q1Poly θ)).totalDegree ≤ 3 :=
          (totalDegree_add _ _).trans
            (max_le (totalDegree_Q1Poly_le θ)
              ((totalDegree_X_mul_pderiv_le 0 (Q1Poly θ)).trans (totalDegree_Q1Poly_le θ)))
        have hs : (-sigmaPoly θ).totalDegree ≤ 2 := by
          rw [totalDegree_neg_eq]
          exact totalDegree_sigmaPoly_le θ
        omega
      · refine (totalDegree_mul _ _).trans ?_
        refine add_le_add ((totalDegree_mul _ _).trans ?_) (totalDegree_xi2Poly_le θ)
        have hq : (Q1Poly θ + X 1 * pderiv 1 (Q1Poly θ)).totalDegree ≤ 3 :=
          (totalDegree_add _ _).trans
            (max_le (totalDegree_Q1Poly_le θ)
              ((totalDegree_X_mul_pderiv_le 1 (Q1Poly θ)).trans (totalDegree_Q1Poly_le θ)))
        have hp := totalDegree_piPoly_le θ
        omega
    · refine (totalDegree_mul _ _).trans ?_
      exact add_le_add (totalDegree_qBoundPoly_le θ) (totalDegree_Q1Poly_le θ)

/-- Degree in `f = X 0` of `RHatPoly θ` is at most `4`. -/
theorem degreeOf_zero_RHatPoly_le (θ : ChargeParams K) : (RHatPoly θ).degreeOf 0 ≤ 4 := by
  rw [RHatPoly_def]
  refine (degreeOf_add_le (0 : Fin 2) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (0 : Fin 2) _ _).trans ?_
    refine add_le_add ((degreeOf_mul_le (0 : Fin 2) _ _).trans ?_) (degreeOf_BHatPoly_le θ 0)
    refine add_le_add ?_ ((degreeOf_le_totalDegree _ _).trans (totalDegree_xi3Poly_le θ))
    rw [← map_neg]
    have h0 := (degreeOf_C_mul_le (xi2Poly θ) (0 : Fin 2) (-(1 + 2 * θ.alpha))).trans_eq
      (degreeOf_zero_xi2Poly θ)
    omega
  · refine (degreeOf_C_mul_le _ (0 : Fin 2) _).trans ?_
    refine (degreeOf_sub_le _ _ (0 : Fin 2)).trans (max_le ?_ ?_)
    · refine (degreeOf_sub_le _ _ (0 : Fin 2)).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le (0 : Fin 2) _ _).trans ?_
        refine add_le_add ((degreeOf_mul_le (0 : Fin 2) _ _).trans ?_)
          ((degreeOf_le_totalDegree _ _).trans (totalDegree_xi3Poly_le θ))
        have hq : (Q1Poly θ + X 0 * pderiv 0 (Q1Poly θ)).degreeOf (0 : Fin 2) ≤ 2 :=
          (degreeOf_add_le (0 : Fin 2) (Q1Poly θ) (X 0 * pderiv 0 (Q1Poly θ))).trans
            (max_le (degreeOf_Q1Poly_le θ 0)
              ((degreeOf_X_mul_pderiv_le 0 0 (Q1Poly θ)).trans (degreeOf_Q1Poly_le θ 0)))
        have hs : (-sigmaPoly θ).degreeOf (0 : Fin 2) = 0 := by
          rw [degreeOf_neg_eq, degreeOf_zero_sigmaPoly θ]
        omega
      · refine (degreeOf_mul_le (0 : Fin 2) _ _).trans ?_
        have hxi2 : (xi2Poly θ).degreeOf (0 : Fin 2) = 0 := degreeOf_zero_xi2Poly θ
        refine add_le_add ((degreeOf_mul_le (0 : Fin 2) _ _).trans ?_) hxi2.le
        have hq : (Q1Poly θ + X 1 * pderiv 1 (Q1Poly θ)).degreeOf (0 : Fin 2) ≤ 2 :=
          (degreeOf_add_le (0 : Fin 2) (Q1Poly θ) (X 1 * pderiv 1 (Q1Poly θ))).trans
            (max_le (degreeOf_Q1Poly_le θ 0)
              ((degreeOf_X_mul_pderiv_le 1 0 (Q1Poly θ)).trans (degreeOf_Q1Poly_le θ 0)))
        have hp := (degreeOf_le_totalDegree (piPoly θ) (0 : Fin 2)).trans
          (totalDegree_piPoly_le θ)
        omega
    · refine (degreeOf_mul_le (0 : Fin 2) _ _).trans ?_
      exact add_le_add (degreeOf_qBoundPoly_le θ 0) (degreeOf_Q1Poly_le θ 0)

/-- Degree in `g = X 1` of `RHatPoly θ` is at most `4`. -/
theorem degreeOf_one_RHatPoly_le (θ : ChargeParams K) : (RHatPoly θ).degreeOf 1 ≤ 4 := by
  rw [RHatPoly_def]
  refine (degreeOf_add_le (1 : Fin 2) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
    refine add_le_add ((degreeOf_mul_le (1 : Fin 2) _ _).trans ?_) (degreeOf_BHatPoly_le θ 1)
    have hxi3 : (xi3Poly θ).degreeOf (1 : Fin 2) = 0 := degreeOf_one_xi3Poly θ
    refine add_le_add ?_ hxi3.le
    rw [← map_neg]
    have hx2 := (degreeOf_le_totalDegree (xi2Poly θ) (1 : Fin 2)).trans (totalDegree_xi2Poly_le θ)
    have hneg := (degreeOf_C_mul_le (xi2Poly θ) (1 : Fin 2) (-(1 + 2 * θ.alpha))).trans hx2
    omega
  · refine (degreeOf_C_mul_le _ (1 : Fin 2) _).trans ?_
    refine (degreeOf_sub_le _ _ (1 : Fin 2)).trans (max_le ?_ ?_)
    · refine (degreeOf_sub_le _ _ (1 : Fin 2)).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
        have hxi3 : (xi3Poly θ).degreeOf (1 : Fin 2) = 0 := degreeOf_one_xi3Poly θ
        refine add_le_add ((degreeOf_mul_le (1 : Fin 2) _ _).trans ?_) hxi3.le
        have hq : (Q1Poly θ + X 0 * pderiv 0 (Q1Poly θ)).degreeOf (1 : Fin 2) ≤ 2 :=
          (degreeOf_add_le (1 : Fin 2) (Q1Poly θ) (X 0 * pderiv 0 (Q1Poly θ))).trans
            (max_le (degreeOf_Q1Poly_le θ 1)
              ((degreeOf_X_mul_pderiv_le 0 1 (Q1Poly θ)).trans (degreeOf_Q1Poly_le θ 1)))
        have hs : (-sigmaPoly θ).degreeOf (1 : Fin 2) ≤ 2 := by
          rw [degreeOf_neg_eq]
          exact (degreeOf_le_totalDegree (sigmaPoly θ) (1 : Fin 2)).trans
            (totalDegree_sigmaPoly_le θ)
        omega
      · refine (degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
        refine add_le_add ((degreeOf_mul_le (1 : Fin 2) _ _).trans ?_)
          ((degreeOf_le_totalDegree _ _).trans (totalDegree_xi2Poly_le θ))
        have hq : (Q1Poly θ + X 1 * pderiv 1 (Q1Poly θ)).degreeOf (1 : Fin 2) ≤ 2 :=
          (degreeOf_add_le (1 : Fin 2) (Q1Poly θ) (X 1 * pderiv 1 (Q1Poly θ))).trans
            (max_le (degreeOf_Q1Poly_le θ 1)
              ((degreeOf_X_mul_pderiv_le 1 1 (Q1Poly θ)).trans (degreeOf_Q1Poly_le θ 1)))
        have hp : (piPoly θ).degreeOf (1 : Fin 2) = 0 := degreeOf_one_piPoly θ
        omega
    · refine (degreeOf_mul_le (1 : Fin 2) _ _).trans ?_
      exact add_le_add (degreeOf_qBoundPoly_le θ 1) (degreeOf_Q1Poly_le θ 1)

end Polynomials

/-! ### 5. Real evaluation functions and positivity / coercivity bounds -/

section RealEval

/-- Evaluation of `ξ₁(f, g) = (a g + ζ₂ f)² + b² g²` on `ℝ²`. -/
def xi1Eval (θ : ChargeParams ℝ) (f g : ℝ) : ℝ :=
  (θ.a * g + θ.zeta2 * f) ^ 2 + θ.b ^ 2 * g ^ 2

@[simp, grind =]
theorem xi1Eval_def (θ : ChargeParams ℝ) (f g : ℝ) :
    xi1Eval θ f g = (θ.a * g + θ.zeta2 * f) ^ 2 + θ.b ^ 2 * g ^ 2 := rfl

/-- Evaluation of `ξ₂(g) = ((a - 1) g - ζ₁)² + b² g²` on `ℝ`. -/
def xi2Eval (θ : ChargeParams ℝ) (g : ℝ) : ℝ :=
  ((θ.a - 1) * g - θ.zeta1) ^ 2 + θ.b ^ 2 * g ^ 2

@[simp, grind =]
theorem xi2Eval_def (θ : ChargeParams ℝ) (g : ℝ) :
    xi2Eval θ g = ((θ.a - 1) * g - θ.zeta1) ^ 2 + θ.b ^ 2 * g ^ 2 := rfl

/-- Evaluation of `ξ₃(f) = ((a - 1) ζ₂ f + a ζ₁)² + b² (ζ₂ f + ζ₁)²` on `ℝ`. -/
def xi3Eval (θ : ChargeParams ℝ) (f : ℝ) : ℝ :=
  ((θ.a - 1) * θ.zeta2 * f + θ.a * θ.zeta1) ^ 2 + θ.b ^ 2 * (θ.zeta2 * f + θ.zeta1) ^ 2

@[simp, grind =]
theorem xi3Eval_def (θ : ChargeParams ℝ) (f : ℝ) :
    xi3Eval θ f =
      ((θ.a - 1) * θ.zeta2 * f + θ.a * θ.zeta1) ^ 2 + θ.b ^ 2 * (θ.zeta2 * f + θ.zeta1) ^ 2 := rfl

/-- Evaluation of `π(f)` on `ℝ`. -/
def piEval (θ : ChargeParams ℝ) (f : ℝ) : ℝ :=
  (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f ^ 2 +
    θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) * f -
    (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2

theorem piEval_def (θ : ChargeParams ℝ) (f : ℝ) :
    piEval θ f =
      (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f ^ 2 +
        θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) * f -
        (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2 := rfl

/-- Evaluation of `σ(g)` on `ℝ`. -/
def sigmaEval (θ : ChargeParams ℝ) (g : ℝ) : ℝ :=
  (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * g ^ 2 +
    θ.alpha * (-2 * (θ.a - 1) * θ.zeta1) * g -
    θ.zeta1 ^ 2

theorem sigmaEval_def (θ : ChargeParams ℝ) (g : ℝ) :
    sigmaEval θ g =
      (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * g ^ 2 +
        θ.alpha * (-2 * (θ.a - 1) * θ.zeta1) * g -
        θ.zeta1 ^ 2 := rfl

/-- Real evaluation of `QPoly θ` at `z : ℝ × ℝ`. -/
noncomputable def QEval (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] (QPoly θ)

theorem QEval_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    QEval θ z = MvPolynomial.eval ![z.1, z.2] (QPoly θ) := rfl

/-- Real evaluation of `RPoly θ` at `z : ℝ × ℝ`. -/
noncomputable def REval (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] (RPoly θ)

theorem REval_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    REval θ z = MvPolynomial.eval ![z.1, z.2] (RPoly θ) := rfl

/-- Real partial-derivative pair `(∂_f QPoly, ∂_g QPoly)` at `z : ℝ × ℝ`. -/
noncomputable def QGrad (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ)),
   MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ)))

theorem QGrad_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    QGrad θ z =
      (MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ)),
       MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ))) := rfl

@[simp, grind =]
theorem eval_xi1Poly (θ : ChargeParams ℝ) (f g : ℝ) :
    MvPolynomial.eval ![f, g] (xi1Poly θ) = xi1Eval θ f g := by
  simp [xi1Poly_def, xi1Eval_def]

@[simp, grind =]
theorem eval_xi2Poly (θ : ChargeParams ℝ) (f g : ℝ) :
    MvPolynomial.eval ![f, g] (xi2Poly θ) = xi2Eval θ g := by
  simp [xi2Poly_def, xi2Eval_def]

@[simp, grind =]
theorem eval_xi3Poly (θ : ChargeParams ℝ) (f g : ℝ) :
    MvPolynomial.eval ![f, g] (xi3Poly θ) = xi3Eval θ f := by
  simp [xi3Poly_def, xi3Eval_def]

@[simp, grind =]
theorem eval_piPoly (θ : ChargeParams ℝ) (f g : ℝ) :
    MvPolynomial.eval ![f, g] (piPoly θ) = piEval θ f := by
  simp [piPoly_def, xi3Poly_def, piEval]
  ring

@[simp, grind =]
theorem eval_sigmaPoly (θ : ChargeParams ℝ) (f g : ℝ) :
    MvPolynomial.eval ![f, g] (sigmaPoly θ) = sigmaEval θ g := by
  simp [sigmaPoly_def, xi2Poly_def, sigmaEval]
  ring

private theorem quad_pos_coercive {A B C : ℝ} (hA : 0 < A) (hdisc : B ^ 2 < 4 * A * C) :
    ∃ c > 0, ∀ x : ℝ, c * (1 + x ^ 2) ≤ A * x ^ 2 + B * x + C := by
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hC : 0 < C := by nlinarith
  set Δ : ℝ := 4 * A * C - B ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr hdisc
  set c : ℝ := min (A / 2) (Δ / (4 * (A + C)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  have hc1 : c ≤ A / 2 := min_le_left _ _
  have hc2 : c * (4 * (A + C)) ≤ Δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hAc : 0 < A - c := by linarith
  have hsq : 0 ≤ (2 * (A - c) * x + B) ^ 2 := sq_nonneg _
  have hid : 4 * (A - c) * (A * x ^ 2 + B * x + C - c * (1 + x ^ 2)) =
      (2 * (A - c) * x + B) ^ 2 + (Δ - 4 * c * (A + C) + 4 * c ^ 2) := by
    dsimp [Δ]; ring
  have hnonneg : 0 ≤ 4 * (A - c) * (A * x ^ 2 + B * x + C - c * (1 + x ^ 2)) := by
    nlinarith [sq_nonneg c]
  have hdiff : 0 ≤ A * x ^ 2 + B * x + C - c * (1 + x ^ 2) :=
    nonneg_of_mul_nonneg_right hnonneg (by positivity)
  linarith

/-- Coercivity lower bound `c₁ (f² + g²) ≤ ξ₁(f, g)` for admissible parameters. -/
theorem exists_pos_mul_le_xi1Eval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ c > 0, ∀ f g : ℝ, c * (f ^ 2 + g ^ 2) ≤ xi1Eval θ f g := by
  rcases hθ with ⟨hb, _, hz2, _⟩
  have hA : 0 < θ.zeta2 ^ 2 := sq_pos_of_ne_zero hz2.ne'
  have hdisc : (2 * θ.a * θ.zeta2) ^ 2 < 4 * θ.zeta2 ^ 2 * (θ.a ^ 2 + θ.b ^ 2) := by
    have hb2 : 0 < θ.b ^ 2 := sq_pos_of_ne_zero hb
    have hdiff : 4 * θ.zeta2 ^ 2 * (θ.a ^ 2 + θ.b ^ 2) - (2 * θ.a * θ.zeta2) ^ 2 =
        4 * θ.b ^ 2 * θ.zeta2 ^ 2 := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hb2) hA]
  obtain ⟨c0, hc0, hle⟩ := quad_pos_coercive hA hdisc
  refine ⟨min c0 (θ.zeta2 ^ 2), lt_min hc0 hA, fun f g ↦ ?_⟩
  rcases eq_or_ne g 0 with rfl | hg
  · have hmin : min c0 (θ.zeta2 ^ 2) ≤ θ.zeta2 ^ 2 := min_le_right _ _
    have hmul : min c0 (θ.zeta2 ^ 2) * f ^ 2 ≤ θ.zeta2 ^ 2 * f ^ 2 :=
      mul_le_mul_of_nonneg_right hmin (sq_nonneg f)
    simpa [xi1Eval_def, mul_pow] using hmul
  · have hfg := hle (f / g)
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
    have hmul := mul_le_mul_of_nonneg_right hfg hg2.le
    have hid1 : c0 * (1 + (f / g) ^ 2) * g ^ 2 = c0 * (f ^ 2 + g ^ 2) := by
      field_simp [hg]; ring
    have hid2 : (θ.zeta2 ^ 2 * (f / g) ^ 2 + 2 * θ.a * θ.zeta2 * (f / g) +
        (θ.a ^ 2 + θ.b ^ 2)) * g ^ 2 = xi1Eval θ f g := by
      rw [xi1Eval_def]; field_simp [hg]; ring
    rw [hid1, hid2] at hmul
    have hmin : min c0 (θ.zeta2 ^ 2) ≤ c0 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hmin (by positivity)).trans hmul

/-- Coercivity lower bound `c₂ (1 + g²) ≤ ξ₂(g)` for admissible parameters. -/
theorem exists_pos_mul_le_xi2Eval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ c > 0, ∀ g : ℝ, c * (1 + g ^ 2) ≤ xi2Eval θ g := by
  rcases hθ with ⟨hb, hz1, _, _⟩
  have hb2 : 0 < θ.b ^ 2 := sq_pos_of_ne_zero hb
  have hz12 : 0 < θ.zeta1 ^ 2 := sq_pos_of_ne_zero hz1.ne'
  have hA : 0 < (θ.a - 1) ^ 2 + θ.b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hb2
  have hdisc : (-2 * (θ.a - 1) * θ.zeta1) ^ 2 < 4 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2 := by
    have hdiff : 4 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2 -
        (-2 * (θ.a - 1) * θ.zeta1) ^ 2 = 4 * θ.b ^ 2 * θ.zeta1 ^ 2 := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hb2) hz12]
  obtain ⟨c, hc, hle⟩ := quad_pos_coercive hA hdisc
  refine ⟨c, hc, fun g ↦ ?_⟩
  have hid : ((θ.a - 1) ^ 2 + θ.b ^ 2) * g ^ 2 + (-2 * (θ.a - 1) * θ.zeta1) * g +
      θ.zeta1 ^ 2 = xi2Eval θ g := by
    rw [xi2Eval_def]; ring
  exact hid ▸ hle g

/-- Coercivity lower bound `c₃ (1 + f²) ≤ ξ₃(f)` for admissible parameters. -/
theorem exists_pos_mul_le_xi3Eval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ c > 0, ∀ f : ℝ, c * (1 + f ^ 2) ≤ xi3Eval θ f := by
  rcases hθ with ⟨hb, hz1, hz2, _⟩
  have hb2 : 0 < θ.b ^ 2 := sq_pos_of_ne_zero hb
  have hz12 : 0 < θ.zeta1 ^ 2 := sq_pos_of_ne_zero hz1.ne'
  have hz22 : 0 < θ.zeta2 ^ 2 := sq_pos_of_ne_zero hz2.ne'
  have hA : 0 < ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 :=
    mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hb2) hz22
  have hdisc : (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) ^ 2 <
      4 * (((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) * ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) := by
    have hdiff : 4 * (((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) *
        ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) -
        (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) ^ 2 =
        4 * θ.b ^ 2 * θ.zeta1 ^ 2 * θ.zeta2 ^ 2 := by ring
    have hpos : 0 < 4 * θ.b ^ 2 * θ.zeta1 ^ 2 * θ.zeta2 ^ 2 := by positivity
    linarith
  obtain ⟨c, hc, hle⟩ := quad_pos_coercive hA hdisc
  refine ⟨c, hc, fun f ↦ ?_⟩
  have hid : ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f ^ 2 +
      (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) * f +
      (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2 = xi3Eval θ f := by
    rw [xi3Eval_def]; ring
  exact hid ▸ hle f

theorem xi1Eval_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {f g : ℝ}
    (hfg : f ≠ 0 ∨ g ≠ 0) : 0 < xi1Eval θ f g := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi1Eval hθ
  have hsq : 0 < f ^ 2 + g ^ 2 := by
    rcases hfg with hf | hg
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg g)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg f) (sq_pos_of_ne_zero hg)
  exact lt_of_lt_of_le (mul_pos hc hsq) (hle f g)

theorem xi2Eval_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (g : ℝ) :
    0 < xi2Eval θ g := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi2Eval hθ
  exact lt_of_lt_of_le (mul_pos hc (by positivity)) (hle g)

theorem xi3Eval_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (f : ℝ) :
    0 < xi3Eval θ f := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi3Eval hθ
  exact lt_of_lt_of_le (mul_pos hc (by positivity)) (hle f)

end RealEval

end Papers.arxiv_2607_28785

end
