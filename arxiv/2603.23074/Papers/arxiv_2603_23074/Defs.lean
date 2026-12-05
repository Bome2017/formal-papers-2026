module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, David Levin, Pep Mulet, Juan
   Ruiz-Álvarez, Dionisio F. Yáñez, "Data-dependent approximation through RBF",
   arXiv:2603.23074, https://arxiv.org/abs/2603.23074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Data-Dependent RBF Approximation

Core definitions and foundational evaluation lemmas for the data-dependent radial basis function
(RBF) interpolation framework of Kuruc, Levin, Mulet, Ruiz-Álvarez, and Yáñez (`arXiv:2603.23074`).

## Main declarations

- `rbfMatrix`, `rbfInterpolant`: classical RBF interpolation matrix and interpolant (Section 1).
- `posPart`, `gaussianProfile`, `imqProfile`, `maternC2Profile`, `maternC4Profile`,
  `wendlandC2Profile`, `wendlandC4Profile`: positive cutoff and standard RBF profiles (Table 1
  and Section 2).
- `kroneckerDelta`, `smoothnessIndicatorFilter`, `adaptiveShapeParam`,
  `adaptiveRbfInterpolant`, `nailFreeRbfInterpolant`: Kronecker delta, rounded exponential
  smoothness indicator filter $\psi$, adaptive shape parameters $\tilde{\varepsilon}_i$, and
  data-dependent interpolants (Section 2).
- `colModifiedMatrix`, `blockLowerTriMatrix`, `linftyCondNumber`: column-modified interpolation
  matrix, block lower-triangular reordered system matrix, and $\infty$-norm condition number
  (Sections 3 and 4).
- `unifIndicator1D`, `unifIndicator2D`, `localFillScale`, `scatteredIndicator`,
  `monomialBasis1D`, `laplacianRhs1D`, `monomialBasis2D`, `laplacianRhs2D`: uniform and
  mesh-free polynomial-reproducing smoothness indicators (Section 5).

## Source correspondence

- `arXiv:2603.23074`: Section 1 (Table 1), Section 2, Section 3 (Lemma 3.1, Proposition 3.2),
  Section 4, Section 5, and Section 6.
-/

namespace Papers.arxiv_2603_23074

@[expose] public section

/-! ### Classical RBF Interpolation and Standard Kernels -/

/-- Classical RBF interpolation matrix `A_{i,j} = φ (ε * ‖x i - x j‖)` (Section 1). -/
def rbfMatrix {ι E : Type*} [SeminormedAddCommGroup E] (φ : ℝ → ℝ) (ε : ℝ) (x : ι → E) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ φ (ε * ‖x i - x j‖)

@[simp]
theorem rbfMatrix_apply {ι E : Type*} [SeminormedAddCommGroup E] (φ : ℝ → ℝ) (ε : ℝ)
    (x : ι → E) (i j : ι) :
    rbfMatrix φ ε x i j = φ (ε * ‖x i - x j‖) :=
  rfl

/-- Classical RBF interpolant `s(z) = ∑ i, lam i * φ (ε * ‖z - x i‖)` (Section 1). -/
def rbfInterpolant {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) (x : ι → E) (lam : ι → ℝ) (z : E) : ℝ :=
  ∑ i : ι, lam i * φ (ε * ‖z - x i‖)

theorem rbfInterpolant_def {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) (x : ι → E) (lam : ι → ℝ) (z : E) :
    rbfInterpolant φ ε x lam z = ∑ i : ι, lam i * φ (ε * ‖z - x i‖) :=
  rfl

/-- Positive cutoff function `(x)_+ = max x 0` (Section 2). -/
def posPart (x : ℝ) : ℝ :=
  max x 0

theorem posPart_def (x : ℝ) : posPart x = max x 0 :=
  rfl

@[simp]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_left hx

@[simp]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_right hx

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

/-- Gaussian radial basis profile `φ_G(r) = exp (-r^2)` (Table 1). -/
noncomputable def gaussianProfile (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2)

theorem gaussianProfile_def (r : ℝ) : gaussianProfile r = Real.exp (-r ^ 2) :=
  rfl

@[simp]
theorem gaussianProfile_zero : gaussianProfile 0 = 1 := by
  simp [gaussianProfile]

theorem gaussianProfile_mul_norm_eq {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (x y : E) :
    gaussianProfile (ε * ‖x - y‖) = RadialBasis.gaussianKernel (ε ^ 2) x y := by
  rw [gaussianProfile, RadialBasis.gaussianKernel_def]
  ring_nf

/-- Inverse multiquadric radial basis profile `φ_IMQ(r) = (1 + r^2)^(-1/2)` (Table 1). -/
noncomputable def imqProfile (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(1 / 2 : ℝ))

theorem imqProfile_def (r : ℝ) : imqProfile r = (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) :=
  rfl

theorem imqProfile_eq_inv_sqrt (r : ℝ) : imqProfile r = (Real.sqrt (1 + r ^ 2))⁻¹ := by
  rw [imqProfile, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]

@[simp]
theorem imqProfile_zero : imqProfile 0 = 1 := by
  simp [imqProfile]

/-- Matérn `C^2` radial basis profile `φ_M2(r) = exp (-r) * (1 + r)` (Table 1). -/
noncomputable def maternC2Profile (r : ℝ) : ℝ :=
  Real.exp (-r) * (1 + r)

theorem maternC2Profile_def (r : ℝ) : maternC2Profile r = Real.exp (-r) * (1 + r) :=
  rfl

@[simp]
theorem maternC2Profile_zero : maternC2Profile 0 = 1 := by
  simp [maternC2Profile]

/-- Matérn `C^4` radial basis profile `φ_M4(r) = exp (-r) * (3 + 3 * r + r^2)` (Table 1). -/
noncomputable def maternC4Profile (r : ℝ) : ℝ :=
  Real.exp (-r) * (3 + 3 * r + r ^ 2)

theorem maternC4Profile_def (r : ℝ) :
    maternC4Profile r = Real.exp (-r) * (3 + 3 * r + r ^ 2) :=
  rfl

@[simp]
theorem maternC4Profile_zero : maternC4Profile 0 = 3 := by
  simp [maternC4Profile]

/-- Wendland `C^2` compactly supported radial basis profile `φ_W2(r) = (1 - r)_+^4 * (4 * r + 1)`
(Table 1). -/
def wendlandC2Profile (r : ℝ) : ℝ :=
  (posPart (1 - r)) ^ 4 * (4 * r + 1)

theorem wendlandC2Profile_def (r : ℝ) :
    wendlandC2Profile r = (posPart (1 - r)) ^ 4 * (4 * r + 1) :=
  rfl

@[simp]
theorem wendlandC2Profile_zero : wendlandC2Profile 0 = 1 := by
  simp [wendlandC2Profile]

theorem wendlandC2Profile_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandC2Profile r = 0 := by
  have h1 : 1 - r ≤ 0 := sub_nonpos.mpr hr
  simp [wendlandC2Profile, posPart_of_nonpos h1]

/-- Wendland `C^4` compactly supported radial basis profile
`φ_W4(r) = (1 - r)_+^6 * (35 * r^2 + 18 * r + 3)` (Table 1). -/
def wendlandC4Profile (r : ℝ) : ℝ :=
  (posPart (1 - r)) ^ 6 * (35 * r ^ 2 + 18 * r + 3)

theorem wendlandC4Profile_def (r : ℝ) :
    wendlandC4Profile r = (posPart (1 - r)) ^ 6 * (35 * r ^ 2 + 18 * r + 3) :=
  rfl

@[simp]
theorem wendlandC4Profile_zero : wendlandC4Profile 0 = 3 := by
  simp [wendlandC4Profile]

theorem wendlandC4Profile_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandC4Profile r = 0 := by
  have h1 : 1 - r ≤ 0 := sub_nonpos.mpr hr
  simp [wendlandC4Profile, posPart_of_nonpos h1]

/-! ### Data-Dependent Shape Parameter and Interpolants -/

/-- Kronecker delta indicator `δ(x) = 1` if `x = 0`, and `0` otherwise (Section 2). -/
noncomputable def kroneckerDelta (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

theorem kroneckerDelta_def (x : ℝ) : kroneckerDelta x = if x = 0 then 1 else 0 :=
  rfl

@[simp]
theorem kroneckerDelta_zero : kroneckerDelta 0 = 1 := by
  simp [kroneckerDelta]

@[simp]
theorem kroneckerDelta_of_ne_zero {x : ℝ} (hx : x ≠ 0) : kroneckerDelta x = 0 := by
  simp [kroneckerDelta, hx]

/-- Rounded exponential filter `ψ(x) = round (exp (-(C * x)^t))` (Section 2). -/
noncomputable def smoothnessIndicatorFilter (C t x : ℝ) : ℤ :=
  round (Real.exp (-(C * x) ^ t))

theorem smoothnessIndicatorFilter_def (C t x : ℝ) :
    smoothnessIndicatorFilter C t x = round (Real.exp (-(C * x) ^ t)) :=
  rfl

/-- Adaptive point-dependent shape parameter `ε̃_i = ε / (c + ψ(I_i))` (Section 2). -/
noncomputable def adaptiveShapeParam (ε c C t I : ℝ) : ℝ :=
  ε / (c + (smoothnessIndicatorFilter C t I : ℝ))

theorem adaptiveShapeParam_def (ε c C t I : ℝ) :
    adaptiveShapeParam ε c C t I = ε / (c + (smoothnessIndicatorFilter C t I : ℝ)) :=
  rfl

/-- Data-dependent RBF interpolant with adaptive shape parameters
`s̃(z) = ∑ i, lam i * φ (ε̃_i * ‖z - x i‖)` (Section 2). -/
noncomputable def adaptiveRbfInterpolant {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam : ι → ℝ) (z : E) : ℝ :=
  ∑ i : ι, lam i * φ (adaptiveShapeParam ε c C t (I i) * ‖z - x i‖)

theorem adaptiveRbfInterpolant_def {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam : ι → ℝ) (z : E) :
    adaptiveRbfInterpolant φ ε c C t I x lam z =
      ∑ i : ι, lam i * φ (adaptiveShapeParam ε c C t (I i) * ‖z - x i‖) :=
  rfl

/-- Nail-eliminated data-dependent RBF interpolant
`s̃_{f,X}(z) = ∑ i, lam i * ψ(I_i) * φ (ε̃_i * ‖z - x i‖)` (Section 2). -/
noncomputable def nailFreeRbfInterpolant {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam : ι → ℝ) (z : E) : ℝ :=
  ∑ i : ι, lam i * (smoothnessIndicatorFilter C t (I i) : ℝ) *
    φ (adaptiveShapeParam ε c C t (I i) * ‖z - x i‖)

theorem nailFreeRbfInterpolant_def {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε c C t : ℝ) (I : ι → ℝ) (x : ι → E) (lam : ι → ℝ) (z : E) :
    nailFreeRbfInterpolant φ ε c C t I x lam z =
      ∑ i : ι, lam i * (smoothnessIndicatorFilter C t (I i) : ℝ) *
        φ (adaptiveShapeParam ε c C t (I i) * ‖z - x i‖) :=
  rfl

/-! ### Column-Modified Matrices, Block Structure, and Conditioning -/

/-- Matrix obtained from `A` by replacing each column `j ∈ S` with `diagVal j` on the diagonal
and `0` off the diagonal (Lemma 3.1 and Proposition 3.2). -/
def colModifiedMatrix {n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix n n R) (S : Finset n) (diagVal : n → R) : Matrix n n R :=
  Matrix.of fun i j ↦ if j ∈ S then (if i = j then diagVal j else 0) else A i j

@[simp]
theorem colModifiedMatrix_apply_not_mem {n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix n n R) (S : Finset n) (diagVal : n → R) (i : n) {j : n} (hj : j ∉ S) :
    colModifiedMatrix A S diagVal i j = A i j := by
  simp [colModifiedMatrix, hj]

@[simp]
theorem colModifiedMatrix_apply_mem_diag {n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix n n R) (S : Finset n) (diagVal : n → R) {j : n} (hj : j ∈ S) :
    colModifiedMatrix A S diagVal j j = diagVal j := by
  simp [colModifiedMatrix, hj]

@[simp]
theorem colModifiedMatrix_apply_mem_offDiag {n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix n n R) (S : Finset n) (diagVal : n → R) {i j : n} (hj : j ∈ S) (hij : i ≠ j) :
    colModifiedMatrix A S diagVal i j = 0 := by
  simp [colModifiedMatrix, hj, hij]

/-- Block lower-triangular reordered system matrix `M = [[A_tilde, 0], [C, I]]` (Section 4). -/
def blockLowerTriMatrix {m k R : Type*} [DecidableEq k] [Zero R] [One R]
    (A_tilde : Matrix m m R) (C : Matrix k m R) : Matrix (m ⊕ k) (m ⊕ k) R :=
  Matrix.fromBlocks A_tilde 0 C 1

theorem blockLowerTriMatrix_def {m k R : Type*} [DecidableEq k] [Zero R] [One R]
    (A_tilde : Matrix m m R) (C : Matrix k m R) :
    blockLowerTriMatrix A_tilde C = Matrix.fromBlocks A_tilde 0 C 1 :=
  rfl

/-! ### Smoothness Indicators in One and Several Dimensions -/

/-- Uniform 1D smoothness indicator `β = (f(x + h) - 2 f(x) + f(x - h))^2` (Section 5). -/
def unifIndicator1D (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - 2 * f x + f (x - h)) ^ 2

theorem unifIndicator1D_def (f : ℝ → ℝ) (x h : ℝ) :
    unifIndicator1D f x h = (f (x + h) - 2 * f x + f (x - h)) ^ 2 :=
  rfl

/-- Uniform 2D smoothness indicator using the 5-point stencil Laplacian squared (Section 5). -/
def unifIndicator2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (h : ℝ) : ℝ :=
  (f (p.1 + h, p.2) + f (p.1 - h, p.2) + f (p.1, p.2 + h) + f (p.1, p.2 - h) - 4 * f p) ^ 2

theorem unifIndicator2D_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (h : ℝ) :
    unifIndicator2D f p h =
      (f (p.1 + h, p.2) + f (p.1 - h, p.2) + f (p.1, p.2 + h) + f (p.1, p.2 - h) - 4 * f p) ^ 2 :=
  rfl

/-- Local fill-scale `h_loc(x_0) = (1 / (K - 1)) * ∑ j, ‖x_j - x_0‖` for a stencil of `K` points
(Section 5). -/
noncomputable def localFillScale {E : Type*} [SeminormedAddCommGroup E]
    (K : ℕ) (x₀ : E) (stencil : Fin K → E) : ℝ :=
  (1 / ((K : ℝ) - 1)) * ∑ j : Fin K, ‖stencil j - x₀‖

theorem localFillScale_def {E : Type*} [SeminormedAddCommGroup E]
    (K : ℕ) (x₀ : E) (stencil : Fin K → E) :
    localFillScale K x₀ stencil = (1 / ((K : ℝ) - 1)) * ∑ j : Fin K, ‖stencil j - x₀‖ :=
  rfl

/-- Scattered smoothness indicator `I[u] = h_loc(x_0)^4 * (∑ j, w_j u(x_j))^2` (Section 5). -/
noncomputable def scatteredIndicator {E : Type*} [SeminormedAddCommGroup E]
    (K : ℕ) (x₀ : E) (stencil : Fin K → E) (w : Fin K → ℝ) (u : E → ℝ) : ℝ :=
  localFillScale K x₀ stencil ^ 4 * (∑ j : Fin K, w j * u (stencil j)) ^ 2

theorem scatteredIndicator_def {E : Type*} [SeminormedAddCommGroup E]
    (K : ℕ) (x₀ : E) (stencil : Fin K → E) (w : Fin K → ℝ) (u : E → ℝ) :
    scatteredIndicator K x₀ stencil w u =
      localFillScale K x₀ stencil ^ 4 * (∑ j : Fin K, w j * u (stencil j)) ^ 2 :=
  rfl

/-- Univariate quadratic monomial basis `{1, x - x₀, (x - x₀)^2}` centered at `x₀`
(Section 5). -/
def monomialBasis1D (x₀ x : ℝ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => x - x₀
  | 2 => (x - x₀) ^ 2

/-- Second-derivative moments `(0, 0, 2)^⊤` of `monomialBasis1D` at `x₀` (Section 5). -/
def laplacianRhs1D : Fin 3 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 2

/-- Bivariate quadratic monomial basis
`{1, x - x₀, y - y₀, (x - x₀)^2, (x - x₀)(y - y₀), (y - y₀)^2}` centered at `(x₀, y₀)`
(Section 5). -/
def monomialBasis2D (p₀ p : ℝ × ℝ) : Fin 6 → ℝ
  | 0 => 1
  | 1 => p.1 - p₀.1
  | 2 => p.2 - p₀.2
  | 3 => (p.1 - p₀.1) ^ 2
  | 4 => (p.1 - p₀.1) * (p.2 - p₀.2)
  | 5 => (p.2 - p₀.2) ^ 2

/-- Laplacian moments `(0, 0, 0, 2, 0, 2)^⊤` of `monomialBasis2D` at `(x₀, y₀)` (Section 5). -/
def laplacianRhs2D : Fin 6 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 2

/-! ### Benchmark Test Functions from Section 6 -/

/-- Smooth univariate benchmark function `f(x) = 1 + sin (π * x)` (Section 6.1). -/
noncomputable def smoothTestFn1D (x : ℝ) : ℝ :=
  1 + Real.sin (Real.pi * x)

theorem smoothTestFn1D_def (x : ℝ) : smoothTestFn1D x = 1 + Real.sin (Real.pi * x) :=
  rfl

/-- Piecewise-smooth univariate benchmark function `g` with jump at `2/3` (Section 6.2). -/
noncomputable def jumpTestFn1D (x : ℝ) : ℝ :=
  if x ≤ 2 / 3 then Real.sin (Real.pi * x) else 1 - Real.sin (Real.pi * x)

theorem jumpTestFn1D_def (x : ℝ) :
    jumpTestFn1D x = if x ≤ 2 / 3 then Real.sin (Real.pi * x) else 1 - Real.sin (Real.pi * x) :=
  rfl

/-- Smooth bivariate Franke benchmark function (Section 6.3). -/
noncomputable def frankeFn (p : ℝ × ℝ) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 2) ^ 2 + (9 * p.2 - 2) ^ 2)) +
    (3 / 4 : ℝ) * Real.exp (-(1 / 49 : ℝ) * (9 * p.1 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p.2 + 1)) +
    (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 7) ^ 2 + (9 * p.2 - 3) ^ 2)) -
    (1 / 5 : ℝ) * Real.exp (-(9 * p.1 - 4) ^ 2 - (9 * p.2 - 7) ^ 2)

theorem frankeFn_def (p : ℝ × ℝ) :
    frankeFn p =
      (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 2) ^ 2 + (9 * p.2 - 2) ^ 2)) +
        (3 / 4 : ℝ) *
          Real.exp (-(1 / 49 : ℝ) * (9 * p.1 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p.2 + 1)) +
        (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 7) ^ 2 + (9 * p.2 - 3) ^ 2)) -
        (1 / 5 : ℝ) * Real.exp (-(9 * p.1 - 4) ^ 2 - (9 * p.2 - 7) ^ 2) :=
  rfl

/-- Discontinuous bivariate Franke benchmark function with jump across circle `x^2 + y^2 = 0.3^2`
(Section 6.3). -/
noncomputable def jumpFrankeFn (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ^ 2 + p.2 ^ 2 - (3 / 10 : ℝ) ^ 2 then 2 + frankeFn p else -1 + frankeFn p

theorem jumpFrankeFn_def (p : ℝ × ℝ) :
    jumpFrankeFn p =
      if 0 ≤ p.1 ^ 2 + p.2 ^ 2 - (3 / 10 : ℝ) ^ 2 then 2 + frankeFn p else -1 + frankeFn p :=
  rfl

end

end Papers.arxiv_2603_23074
